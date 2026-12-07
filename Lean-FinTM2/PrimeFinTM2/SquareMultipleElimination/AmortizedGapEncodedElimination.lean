import PrimeMTM.AmortizedElimination
import PrimeFinTM2.TapeSubroutines.StrippedCounter
import PrimeFinTM2.TapeSubroutines.MergeSort
import PrimeFinTM2.TapeSubroutines.BinaryArithmetic
import PrimeFinTM2.TapeSubroutines.SmallPrimeSieve

/-!
# Amortized Gap-Encoded Odd-Square Elimination on `Turing.FinTM2`
(Section 6.2: Lemma 11 & Proposition 2, Eq. (6.3), including restricted `a ≥ A`)

Formalizes:
1. **Pure Specification & Disjointness (`oddSquarePrimesIn`, `elimOddSquaresFrom`):**
   - Exact ascending sorted list of all odd-square-prime multiples `a^2 * p ∈ [X, X')` with
     `Odd a`, `A ≤ a`, and `p ∈ P` (`p > 0`).
   - Pairwise disjointness and strict monotonicity via `PrimeMTM.odd_square_prime_unique`.
   - Direct bit-length bounds connecting `gapStreamBits` to `PrimeMTM.jensen_gap_stream_bound`
     (Eq. (6.1)) and `PrimeMTM.double_jensen_runs_bound` (Proposition 2).
2. **Amortized Borrow-Counter Two-Stream Gap Merger (`tmMergeTwoGapStreams`, Lemma 11):**
   - `StackProg`-backed `FinTM2` machine merging two gap-encoded ascending streams `s₁, s₂`
     in amortized `O(gapStreamBits s₁ + gapStreamBits s₂ + 1)` bit operations (NO `|X| * m` factor!)
     and `O(gapStreamBits s₁ + gapStreamBits s₂ + 1)` space, certified via `borrow_case1_nat` and
     `borrow_case2_nat` (`PrimeMTM.amortized_borrow_case1_bound`, `amortized_borrow_case2_bound`).
3. **Linear-Pass Multi-Run Tree Merger (`tmMergeGapPairs`, `tmMergeGapRuns`, `tmFoldMergeGapStreams`):**
   - Bottom-up tree merge of `k` gap-encoded streams in `≤ Nat.log 2 (k + 1) + 2` passes, with
     Double-Jensen pass-cost bounds.
4. **Amortized Range Scanner (`tmScanRangeGaps`) & Full Dyadic Elimination
   (`tmEliminateOddSquaresFrom`, `tmEliminateOddSquares`):**
   - Reuses `tmBorrowCounterSeq` and `tmCarryCounterSeq` (`StrippedCounter.lean`) to scan gap-encoded prime
     prefixes in amortized `O(|α| + |β| + gapStreamBits P_r + 1)` time.
   - Splits `A ≤ a ≤ √X'` at `bCut = max A ⌊X'^(1/4)⌋` into dyadic bands `A_r` (with shrinking
     gap-encoded prime prefixes `P_r`, `tmStreamBit`, and `tmMergeGapRuns`, folded in decreasing order of
     `r`) plus the large-multiplier regime `A_0` (sorted via `tmMergeSortNat`), matching
     Proposition 2 (Eq. (6.3)) and its restricted `a ≥ A` variant for Theorem 1's recursion.
-/

open Turing Computability StateTransition PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.Repair

/-! ## Section 1: Pure Specification, Disjointness, & Jensen / Double-Jensen Bounds -/

/-! ### 1.1 Gap-Encoded Stream Algebra & Bit-Length Bounds -/

/-- Gap-encode an ascending list `[x₀, x₁, …]` as `x₀ :: (x₁ - x₀) :: …`. -/
def gapEncode : List ℕ → List ℕ
  | [] => []
  | x :: xs => x :: gapEncodeAux x xs

/-- Total stripped bit-length of a gap-encoded stream `L` (each entry `x` uses `|x| + 1` bits). -/
def gapStreamBits (L : List ℕ) : ℕ :=
  (L.map (fun x => (scNatEnc x).length + 1)).sum

lemma gapStreamBits_nil : gapStreamBits [] = 0 := rfl

lemma gapStreamBits_cons (x : ℕ) (xs : List ℕ) :
    gapStreamBits (x :: xs) = (scNatEnc x).length + 1 + gapStreamBits xs := rfl

lemma gapStreamBits_append (xs ys : List ℕ) :
    gapStreamBits (xs ++ ys) = gapStreamBits xs + gapStreamBits ys := by
  simp [gapStreamBits]

lemma length_le_gapStreamBits (L : List ℕ) : L.length ≤ gapStreamBits L := by
  induction L with
  | nil => simp [gapStreamBits]
  | cons x xs ih => rw [gapStreamBits_cons]; simp; omega

lemma natListEnc_length_eq (L : List ℕ) : (natListEnc L).length = 2 * gapStreamBits L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [natListEnc, listBitEnc_length, List.map_cons, List.sum_cons, gapStreamBits_cons]
    have hxs : (List.map (fun y => 2 * (encodingNatBool.encode y).length + 2) xs).sum =
        (natListEnc xs).length := by simp [natListEnc, listBitEnc_length]
    rw [hxs, ih]
    change 2 * (scNatEnc x).length + 2 + 2 * gapStreamBits xs = _
    omega

lemma gapDecodeAux_length (prev : ℕ) (gs : List ℕ) : (gapDecodeAux prev gs).length = gs.length := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih => simp [gapDecodeAux, ih]

lemma gapDecode_length (L : List ℕ) : (gapDecode L).length = L.length := by
  cases L with
  | nil => rfl
  | cons x gs => simp [gapDecode, gapDecodeAux_length]

lemma gapDecodeAux_ge (prev : ℕ) (gs : List ℕ) :
    ∀ x ∈ gapDecodeAux prev gs, prev ≤ x := by
  induction gs generalizing prev with
  | nil => intro x hx; cases hx
  | cons g gs ih =>
    intro x hx
    simp only [gapDecodeAux, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · omega
    · exact le_trans (Nat.le_add_right prev g) (ih (prev + g) x hx')

lemma gapDecodeAux_pairwise_le (prev : ℕ) (gs : List ℕ) :
    (gapDecodeAux prev gs).Pairwise (· ≤ ·) := by
  induction gs generalizing prev with
  | nil => simp [gapDecodeAux]
  | cons g gs ih =>
    simp only [gapDecodeAux, List.pairwise_cons]
    exact ⟨gapDecodeAux_ge (prev + g) gs, ih (prev + g)⟩

/-- Every decoded gap stream is nondecreasing (`Pairwise (· ≤ ·)`). -/
theorem gapDecode_pairwise_le (L : List ℕ) : (gapDecode L).Pairwise (· ≤ ·) := by
  cases L with
  | nil => simp [gapDecode]
  | cons x gs =>
    simp only [gapDecode, List.pairwise_cons]
    exact ⟨gapDecodeAux_ge x gs, gapDecodeAux_pairwise_le x gs⟩

lemma gapDecodeAux_gt (prev : ℕ) (gs : List ℕ) (hpos : ∀ g ∈ gs, 0 < g) :
    ∀ x ∈ gapDecodeAux prev gs, prev < x := by
  induction gs generalizing prev with
  | nil => intro x hx; cases hx
  | cons g gs ih =>
    intro x hx
    have hg : 0 < g := hpos g (by simp)
    simp only [gapDecodeAux, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · omega
    · exact lt_of_lt_of_le (by omega : prev < prev + g)
        (gapDecodeAux_ge (prev + g) gs x hx')

/-- If every tail gap is positive, `gapDecode (x₀ :: gs)` is strictly increasing. -/
theorem gapDecode_pairwise_lt {x₀ : ℕ} {gs : List ℕ} (hpos : ∀ g ∈ gs, 0 < g) :
    (gapDecode (x₀ :: gs)).Pairwise (· < ·) := by
  simp only [gapDecode, List.pairwise_cons]
  refine ⟨gapDecodeAux_gt x₀ gs hpos, ?_⟩
  induction gs generalizing x₀ with
  | nil => simp [gapDecodeAux]
  | cons g gs ih =>
    simp only [gapDecodeAux, List.pairwise_cons]
    have htail : ∀ y ∈ gs, 0 < y := fun y hy => hpos y (by simp [hy])
    exact ⟨gapDecodeAux_gt (x₀ + g) gs htail, ih htail⟩

lemma gapDecodeAux_gapEncodeAux_le :
    ∀ (prev : ℕ) (xs : List ℕ), xs.Pairwise (· ≤ ·) → (∀ x ∈ xs, prev ≤ x) →
      gapDecodeAux prev (gapEncodeAux prev xs) = xs
  | _, [], _, _ => rfl
  | prev, x :: xs, hpw, hle => by
    have hpx : prev ≤ x := hle x (by simp)
    have hadd : prev + (x - prev) = x := Nat.add_sub_cancel' hpx
    simp only [gapEncodeAux, gapDecodeAux, hadd]
    congr 1
    exact gapDecodeAux_gapEncodeAux_le x xs (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1

/-- Exact round-trip `gapDecode (gapEncode L) = L` for any nondecreasing list `L`. -/
theorem gapDecode_gapEncode {L : List ℕ} (h : L.Pairwise (· ≤ ·)) :
    gapDecode (gapEncode L) = L := by
  cases L with
  | nil => rfl
  | cons x xs =>
    simp only [gapEncode, gapDecode]
    congr 1
    exact gapDecodeAux_gapEncodeAux_le x xs (List.pairwise_cons.mp h).2 (List.pairwise_cons.mp h).1

lemma gapDecodeAux_last_eq_add_sum (prev : ℕ) (gs : List ℕ) :
    ∀ x ∈ gapDecodeAux prev gs, x ≤ prev + gs.sum := by
  induction gs generalizing prev with
  | nil => intro x hx; cases hx
  | cons g gs ih =>
    intro x hx
    simp only [gapDecodeAux, List.mem_cons, List.sum_cons] at hx ⊢
    rcases hx with rfl | hx'
    · omega
    · have h := ih (prev + g) x hx'
      omega

lemma gapDecodeAux_sum_mem (prev : ℕ) (gs : List ℕ) :
    prev + gs.sum ∈ prev :: gapDecodeAux prev gs := by
  induction gs generalizing prev with
  | nil => simp [gapDecodeAux]
  | cons g gs ih =>
    simp only [gapDecodeAux, List.sum_cons, List.mem_cons]
    right
    simpa [Nat.add_assoc] using ih (prev + g)

lemma gapDecode_sum_le_span {x₀ : ℕ} {gs : List ℕ} {X X' : ℕ}
    (hmem : ∀ x ∈ gapDecode (x₀ :: gs), X ≤ x ∧ x < X') :
    gs.sum ≤ X' - X := by
  have hx0 : X ≤ x₀ := (hmem x₀ (by simp [gapDecode])).1
  have hlast_mem : x₀ + gs.sum ∈ gapDecode (x₀ :: gs) := gapDecodeAux_sum_mem x₀ gs
  have hlast : x₀ + gs.sum < X' := (hmem _ hlast_mem).2
  omega

lemma scNatEnc_length_real_le_log2 (g : ℕ) :
    ((scNatEnc g).length : ℝ) ≤ Real.log ((g : ℝ) + 1) / Real.log 2 + 1 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hg : g = 0
  · subst hg
    have h0 : (scNatEnc 0).length = 0 := rfl
    rw [h0]; simp
  · have hne : scNatEnc g ≠ [] := by
      intro h; exact hg (natEnc_eq_nil_iff.mp h)
    have hpow := ge_two_pow_of_isStripped (isStripped_natEnc g) hne
    rw [bitsVal_natEnc] at hpow
    have hpos_len : 1 ≤ (scNatEnc g).length := by
      cases h : scNatEnc g with
      | nil => exact absurd h hne
      | cons _ _ => simp
    have hpow_r : (2 : ℝ) ^ ((scNatEnc g).length - 1) ≤ (g : ℝ) + 1 := by
      have : ((2 ^ ((scNatEnc g).length - 1) : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast hpow
      push_cast at this
      linarith
    have hlog := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog
    have hdiv : (((scNatEnc g).length - 1 : ℕ) : ℝ) ≤ Real.log ((g : ℝ) + 1) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; exact hlog
    have hcast : (((scNatEnc g).length - 1 : ℕ) : ℝ) = ((scNatEnc g).length : ℝ) - 1 := by
      rw [Nat.cast_sub hpos_len, Nat.cast_one]
    linarith

private lemma list_sum_eq_fin_sum {α : Type} (f : α → ℝ) (l : List α) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    have hsucc : ∑ i : Fin (x :: xs).length, f ((x :: xs).get i) =
        f ((x :: xs).get ⟨0, by simp⟩) + ∑ i : Fin xs.length, f ((x :: xs).get i.succ) :=
      Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => f ((x :: xs).get i))
    rw [hsucc, ← ih]
    rfl

private lemma list_nat_sum_cast (l : List ℕ) :
    (l.map (fun n : ℕ => (n : ℝ))).sum = (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ih]

/-- **Single-Stream Jensen Bit-Length Bound (Section 6.2, Eq. (6.1)):**
Directly connects `gapStreamBits` on `FinTM2` to `PrimeMTM.jensen_gap_stream_bound`! -/
theorem gapStreamBits_le_jensen {x₀ : ℕ} {gs : List ℕ} {X X' : ℕ}
    (hgs : gs ≠ []) (hmem : ∀ x ∈ gapDecode (x₀ :: gs), X ≤ x ∧ x < X') :
    (gapStreamBits (x₀ :: gs) : ℝ) ≤
      ((scNatEnc x₀).length + 1 : ℝ) +
      (gs.length : ℝ) * (Real.log (((X' - X : ℕ) : ℝ) / (gs.length : ℝ) + 1) / Real.log 2 + 2) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_nat : gs.sum ≤ X' - X := gapDecode_sum_le_span hmem
  have hlen_pos : 0 < gs.length := List.length_pos_iff.mpr hgs
  let s : Finset (Fin gs.length) := Finset.univ
  have hs : s.Nonempty := ⟨⟨0, hlen_pos⟩, Finset.mem_univ _⟩
  let δ : Fin gs.length → ℝ := fun i => (gs.get i : ℝ)
  have hδ_nonneg : ∀ i ∈ s, 0 ≤ δ i := fun i _ => Nat.cast_nonneg _
  have hsum_eq : ∑ i ∈ s, δ i = (gs.sum : ℝ) := by
    change ∑ i : Fin gs.length, (gs.get i : ℝ) = (gs.sum : ℝ)
    rw [list_sum_eq_fin_sum (fun n : ℕ => (n : ℝ)) gs, list_nat_sum_cast]
  have hsum_le : ∑ i ∈ s, δ i ≤ ((X' - X : ℕ) : ℝ) := by
    rw [hsum_eq]; exact_mod_cast hsum_nat
  have hj := PrimeMTM.jensen_gap_stream_bound hs δ hδ_nonneg hsum_le
  have hscard : s.card = gs.length := by simp [s]
  rw [hscard] at hj
  have hbits_eq : (gapStreamBits gs : ℝ) = ∑ i ∈ s, (((scNatEnc (gs.get i)).length : ℝ) + 1) := by
    change ((gs.map (fun x => (scNatEnc x).length + 1)).sum : ℝ) = _
    rw [← list_nat_sum_cast, List.map_map, ← list_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hpt : ∑ i ∈ s, (((scNatEnc (gs.get i)).length : ℝ) + 1) ≤
      (∑ i ∈ s, Real.log (δ i + 1)) / Real.log 2 + 2 * (gs.length : ℝ) := by
    have hstep : ∑ i ∈ s, (((scNatEnc (gs.get i)).length : ℝ) + 1) ≤
        ∑ i ∈ s, (Real.log (δ i + 1) / Real.log 2 + 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := scNatEnc_length_real_le_log2 (gs.get i)
      dsimp only [δ]; linarith
    have hrhs : ∑ i ∈ s, (Real.log (δ i + 1) / Real.log 2 + 2) =
        (∑ i ∈ s, Real.log (δ i + 1)) / Real.log 2 + 2 * (gs.length : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, hscard, nsmul_eq_mul]
      ring
    linarith
  have hdiv : (∑ i ∈ s, Real.log (δ i + 1)) / Real.log 2 ≤
      (gs.length : ℝ) * Real.log (((X' - X : ℕ) : ℝ) / (gs.length : ℝ) + 1) / Real.log 2 :=
    div_le_div_of_nonneg_right hj hlog2_pos.le
  rw [gapStreamBits_cons]
  push_cast
  have hmul_div : (gs.length : ℝ) * (Real.log (((X' - X : ℕ) : ℝ) / (gs.length : ℝ) + 1) / Real.log 2 + 2) =
      (gs.length : ℝ) * Real.log (((X' - X : ℕ) : ℝ) / (gs.length : ℝ) + 1) / Real.log 2 +
      2 * (gs.length : ℝ) := by ring
  linarith

/-- **Double-Jensen Multi-Run Bit-Length Bound (Proposition 2):**
Directly connects combined `gapStreamBits` across `k` nonempty gap streams inside `[X, X')`
to `PrimeMTM.double_jensen_runs_bound`! -/
theorem double_jensen_gapStreams_bound {rs : List (List ℕ)} {X X' : ℕ} {t₀ : ℝ}
    (hrs : rs ≠ []) (hX : X < X')
    (hne : ∀ r ∈ rs, r ≠ [])
    (hmem : ∀ r ∈ rs, ∀ x ∈ gapDecode r, X ≤ x ∧ x < X')
    (hMt : ((rs.map List.length).sum : ℝ) ≤ t₀) :
    ((rs.map gapStreamBits).sum : ℝ) ≤
      (rs.length : ℝ) * (((scNatEnc X').length : ℝ) + 3) +
      t₀ * (Real.log ((rs.length : ℝ) * ((X' - X : ℕ) : ℝ) / t₀ + 1) / Real.log 2 + 2) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos : (0 : ℝ) < ((X' - X : ℕ) : ℝ) := by exact_mod_cast (show 0 < X' - X by omega)
  have hlen_pos : 0 < rs.length := List.length_pos_iff.mpr hrs
  let s : Finset (Fin rs.length) := Finset.univ
  have hs : s.Nonempty := ⟨⟨0, hlen_pos⟩, Finset.mem_univ _⟩
  let n : Fin rs.length → ℝ := fun j => ((rs.get j).length : ℝ)
  have hn_pos : ∀ j ∈ s, 0 < n j := fun j _ => by
    have h1 : 0 < (rs.get j).length := List.length_pos_iff.mpr (hne _ (List.get_mem rs j))
    exact Nat.cast_pos.mpr h1
  have hsum_n : ∑ j ∈ s, n j = ((rs.map List.length).sum : ℝ) := by
    change ∑ j : Fin rs.length, ((rs.get j).length : ℝ) = _
    rw [list_sum_eq_fin_sum (fun r : List ℕ => (r.length : ℝ)) rs, ← list_nat_sum_cast, List.map_map]
    rfl
  have hdj := PrimeMTM.double_jensen_runs_bound (t₀ := t₀) hs n hn_pos hΔ_pos (by rw [hsum_n]; exact hMt)
  have hscard : s.card = rs.length := by simp [s]
  rw [hscard] at hdj
  have hsum_bits : ((rs.map gapStreamBits).sum : ℝ) = ∑ j ∈ s, (gapStreamBits (rs.get j) : ℝ) := by
    rw [← list_nat_sum_cast, List.map_map, ← list_sum_eq_fin_sum]
    rfl
  have hpt : ∀ j ∈ s, (gapStreamBits (rs.get j) : ℝ) ≤
      (((scNatEnc X').length : ℝ) + 3) +
      n j * Real.log (((X' - X : ℕ) : ℝ) / n j + 1) / Real.log 2 + 2 * n j := by
    intro j _
    have hrmem := hmem (rs.get j) (List.get_mem rs j)
    have hrne := hne (rs.get j) (List.get_mem rs j)
    cases hr : rs.get j with
    | nil => exact absurd hr hrne
    | cons x₀ gs =>
      have hrmem' : ∀ x ∈ gapDecode (x₀ :: gs), X ≤ x ∧ x < X' := by
        intro x hx; exact hrmem x (by rw [hr]; exact hx)
      have hx0_lt : x₀ < X' := (hrmem' x₀ (by simp [gapDecode])).2
      have hx0_len : ((scNatEnc x₀).length : ℝ) ≤ ((scNatEnc X').length : ℝ) := by
        exact_mod_cast scNatEnc_length_mono hx0_lt.le
      have hnj_eq : n j = (gs.length : ℝ) + 1 := by
        dsimp only [n]; rw [hr]; simp
      cases hgs : gs with
      | nil =>
        have hgb : (gapStreamBits [x₀] : ℝ) = ((scNatEnc x₀).length : ℝ) + 1 := by
          simp [gapStreamBits]
        have hnj_pos : 0 < n j := hn_pos j (Finset.mem_univ j)
        have harg_ge : (1 : ℝ) ≤ ((X' - X : ℕ) : ℝ) / n j + 1 := by
          have : (0 : ℝ) ≤ ((X' - X : ℕ) : ℝ) / n j := div_nonneg hΔ_pos.le hnj_pos.le
          linarith
        have hlog_nn : 0 ≤ Real.log (((X' - X : ℕ) : ℝ) / n j + 1) := Real.log_nonneg harg_ge
        have hdiv_nn : 0 ≤ n j * Real.log (((X' - X : ℕ) : ℝ) / n j + 1) / Real.log 2 :=
          div_nonneg (mul_nonneg hnj_pos.le hlog_nn) hlog2_pos.le
        rw [hgb]; linarith
      | cons g₀ gs' =>
        have hgs_ne : gs ≠ [] := by rw [hgs]; simp
        have hj1 := gapStreamBits_le_jensen hgs_ne hrmem'
        have hgs_pos : (0 : ℝ) < (gs.length : ℝ) :=
          Nat.cast_pos.mpr (List.length_pos_iff.mpr hgs_ne)
        have hmono := (PrimeMTM.t_mul_log_strictMono hΔ_pos).monotoneOn
          hgs_pos (by linarith : (0 : ℝ) < n j) (by linarith : (gs.length : ℝ) ≤ n j)
        have hdiv_mono : (gs.length : ℝ) * Real.log (((X' - X : ℕ) : ℝ) / (gs.length : ℝ) + 1) / Real.log 2 ≤
            n j * Real.log (((X' - X : ℕ) : ℝ) / n j + 1) / Real.log 2 :=
          div_le_div_of_nonneg_right hmono hlog2_pos.le
        have hrew : (gs.length : ℝ) * (Real.log (((X' - X : ℕ) : ℝ) / (gs.length : ℝ) + 1) / Real.log 2 + 2) =
            (gs.length : ℝ) * Real.log (((X' - X : ℕ) : ℝ) / (gs.length : ℝ) + 1) / Real.log 2 +
            2 * (gs.length : ℝ) := by ring
        rw [← hgs]; linarith
  have hsum_pt := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hscard, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.mul_sum, hsum_n] at hsum_pt
  have hdiv_dj : (∑ j ∈ s, n j * Real.log (((X' - X : ℕ) : ℝ) / n j + 1)) / Real.log 2 ≤
      t₀ * Real.log ((rs.length : ℝ) * ((X' - X : ℕ) : ℝ) / t₀ + 1) / Real.log 2 :=
    div_le_div_of_nonneg_right hdj hlog2_pos.le
  rw [hsum_bits]
  have hrew2 : t₀ * (Real.log ((rs.length : ℝ) * ((X' - X : ℕ) : ℝ) / t₀ + 1) / Real.log 2 + 2) =
      t₀ * Real.log ((rs.length : ℝ) * ((X' - X : ℕ) : ℝ) / t₀ + 1) / Real.log 2 + 2 * t₀ := by ring
  linarith

/-! ### 1.2 Pure Odd-Square-Prime Specification & Unique-Factorization Disjointness -/

/-- Ceiling division `⌈n / d⌉ = (n + d - 1) / d` (exact for `d > 0`). -/
def ceilDiv (n d : ℕ) : ℕ := (n + d - 1) / d

lemma ceilDiv_le_iff {n d p : ℕ} (hd : 0 < d) : ceilDiv n d ≤ p ↔ n ≤ d * p := by
  unfold ceilDiv
  constructor
  · intro h
    have hmul : (n + d - 1) / d * d ≤ p * d := Nat.mul_le_mul_right d h
    have hdiv := Nat.div_add_mod (n + d - 1) d
    have hmod : (n + d - 1) % d < d := Nat.mod_lt _ hd
    have hcomm1 : d * ((n + d - 1) / d) = (n + d - 1) / d * d := Nat.mul_comm _ _
    have hcomm2 : d * p = p * d := Nat.mul_comm d p
    omega
  · intro h
    rw [Nat.div_le_iff_le_mul_add_pred hd]
    have hcomm : p * d = d * p := Nat.mul_comm p d
    omega

lemma lt_ceilDiv_iff {n d p : ℕ} (hd : 0 < d) : p < ceilDiv n d ↔ d * p < n := by
  have h := ceilDiv_le_iff (n := n) (d := d) (p := p) hd
  omega

/-- Exact interval equivalence `0 < p ∧ X ≤ d * p < X' ↔ max 1 ⌈X/d⌉ ≤ p < ⌈X'/d⌉` for `d > 0`. -/
theorem mem_Ico_mul_iff {d X X' p : ℕ} (hd : 0 < d) :
    (0 < p ∧ X ≤ d * p ∧ d * p < X') ↔ (max 1 (ceilDiv X d) ≤ p ∧ p < ceilDiv X' d) := by
  rw [← ceilDiv_le_iff hd, ← lt_ceilDiv_iff hd]
  omega

/-- Ceiling integer square root `⌈√n⌉`. -/
def ceilSqrt (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  if s * s = n then s else s + 1

lemma ceilSqrt_le_iff (n a : ℕ) : ceilSqrt n ≤ a ↔ n ≤ a * a := by
  unfold ceilSqrt
  dsimp only
  have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  split_ifs with heq
  · constructor
    · intro h; rw [← heq]; exact Nat.mul_le_mul h h
    · intro h
      by_contra hlt'
      push Not at hlt'
      have : a * a < Nat.sqrt n * Nat.sqrt n := Nat.mul_lt_mul_of_lt_of_lt hlt' hlt'
      omega
  · have hstrict : Nat.sqrt n * Nat.sqrt n < n := lt_of_le_of_ne hle heq
    constructor
    · intro h
      have h1 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_le_mul h h
      omega
    · intro h
      by_contra hlt'
      push Not at hlt'
      have hle' : a ≤ Nat.sqrt n := by omega
      have : a * a ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hle' hle'
      omega

/-- Smallest odd natural number `≥ A`. -/
def oddStart (A : ℕ) : ℕ := if A % 2 = 1 then A else A + 1

lemma oddStart_odd (A : ℕ) : Odd (oddStart A) := by
  unfold oddStart
  split_ifs with h
  · exact ⟨A / 2, by omega⟩
  · exact ⟨A / 2, by omega⟩

lemma oddStart_ge (A : ℕ) : A ≤ oddStart A := by
  unfold oddStart; split_ifs <;> omega

lemma oddStart_pos (A : ℕ) : 0 < oddStart A := by
  unfold oddStart; split_ifs <;> omega

lemma oddStart_le_of_odd {A a : ℕ} (ha : Odd a) (hAa : A ≤ a) : oddStart A ≤ a := by
  rcases ha with ⟨k, rfl⟩
  unfold oddStart; split_ifs <;> omega

/-- All odd integers in `[lo, hi]` in ascending order (assuming `lo` is odd). -/
def oddRangeAux (lo hi : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => if lo ≤ hi then lo :: oddRangeAux (lo + 2) hi k else []

/-- All odd integers in `[A, B]` in ascending order. -/
def oddRange (A B : ℕ) : List ℕ :=
  let a₀ := oddStart A
  if a₀ ≤ B then oddRangeAux a₀ B ((B - a₀) / 2 + 1) else []

lemma mem_oddRangeAux {lo hi k a : ℕ} (hlo : Odd lo) (hk : hi < lo + 2 * k) :
    a ∈ oddRangeAux lo hi k ↔ Odd a ∧ lo ≤ a ∧ a ≤ hi := by
  induction k generalizing lo with
  | zero => simp [oddRangeAux]; omega
  | succ k ih =>
    unfold oddRangeAux
    split_ifs with hle
    · simp only [List.mem_cons]
      have hlo2 : Odd (lo + 2) := by rcases hlo with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
      rw [ih hlo2 (by omega)]
      constructor
      · rintro (rfl | ⟨ha, h1, h2⟩)
        · exact ⟨hlo, le_rfl, hle⟩
        · exact ⟨ha, by omega, h2⟩
      · rintro ⟨ha, h1, h2⟩
        by_cases heq : a = lo
        · exact Or.inl heq
        · right
          rcases hlo with ⟨m, rfl⟩
          rcases ha with ⟨r, rfl⟩
          exact ⟨⟨r, rfl⟩, by omega, h2⟩
    · simp only [List.not_mem_nil, false_iff]
      intro ⟨_, h1, h2⟩; omega

lemma oddRangeAux_pairwise_lt (lo hi k : ℕ) : (oddRangeAux lo hi k).Pairwise (· < ·) := by
  induction k generalizing lo with
  | zero => simp [oddRangeAux]
  | succ k ih =>
    unfold oddRangeAux
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih (lo + 2)⟩
      have hge : ∀ (m l : ℕ), ∀ y ∈ oddRangeAux l hi m, l ≤ y := by
        intro m
        induction m with
        | zero => intro l y hy; cases hy
        | succ m ihm =>
          intro l y hy
          unfold oddRangeAux at hy
          split_ifs at hy with h
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact le_rfl
            · exact le_trans (by omega) (ihm (l + 2) y hy')
          · cases hy
      have := hge k (lo + 2) x hx
      omega
    · simp

theorem mem_oddRange {A B a : ℕ} : a ∈ oddRange A B ↔ Odd a ∧ A ≤ a ∧ a ≤ B := by
  unfold oddRange
  dsimp only
  split_ifs with hle
  · rw [mem_oddRangeAux (oddStart_odd A) (by omega)]
    constructor
    · rintro ⟨ha, h1, h2⟩; exact ⟨ha, le_trans (oddStart_ge A) h1, h2⟩
    · rintro ⟨ha, h1, h2⟩; exact ⟨ha, oddStart_le_of_odd ha h1, h2⟩
  · simp only [List.not_mem_nil, false_iff]
    intro ⟨ha, h1, h2⟩
    have := oddStart_le_of_odd ha h1
    omega

theorem oddRange_pairwise_lt (A B : ℕ) : (oddRange A B).Pairwise (· < ·) := by
  unfold oddRange; dsimp only
  split_ifs
  · exact oddRangeAux_pairwise_lt _ _ _
  · simp

theorem oddRange_nodup (A B : ℕ) : (oddRange A B).Nodup :=
  (oddRange_pairwise_lt A B).imp ne_of_lt

/-- All odd multipliers `a ≥ A` with `a ≤ √X'`. -/
def oddMultipliers (A X' : ℕ) : List ℕ := oddRange A (Nat.sqrt X')

/-- Single square-multiple run `R_a = {a^2 * p ∈ [X, X') | p ∈ P, p > 0}`. -/
def runFor (a X X' : ℕ) (P : List ℕ) : List ℕ :=
  (P.filter (fun p => decide (0 < p ∧ X ≤ a ^ 2 * p ∧ a ^ 2 * p < X'))).map (fun p => a ^ 2 * p)

/-- **Pure Specification (`oddSquarePrimesIn`):**
Exact ascending sorted list of all `a^2 * p ∈ [X, X')` with `Odd a`, `A ≤ a`, and `p ∈ P` (`p > 0`). -/
def oddSquarePrimesIn (A X X' : ℕ) (P : List ℕ) : List ℕ :=
  mergeSortNat ((oddMultipliers A X').flatMap (fun a => runFor a X X' P))

theorem oddSquarePrimesIn_sorted (A X X' : ℕ) (P : List ℕ) :
    (oddSquarePrimesIn A X X' P).Pairwise (· ≤ ·) :=
  mergeSortNat_sorted _

theorem mem_oddSquarePrimesIn {A X X' : ℕ} {P : List ℕ} {m : ℕ} :
    m ∈ oddSquarePrimesIn A X X' P ↔
      ∃ a p, Odd a ∧ A ≤ a ∧ p ∈ P ∧ 0 < p ∧ X ≤ m ∧ m < X' ∧ m = a ^ 2 * p := by
  unfold oddSquarePrimesIn
  rw [(mergeSortNat_perm _).mem_iff, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hm⟩
    rw [oddMultipliers, mem_oddRange] at ha
    simp only [runFor, List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
    rcases hm with ⟨p, ⟨hpP, hp0, hX, hX'⟩, rfl⟩
    exact ⟨a, p, ha.1, ha.2.1, hpP, hp0, hX, hX', rfl⟩
  · rintro ⟨a, p, haOdd, hAa, hpP, hp0, hX, hX', rfl⟩
    have haSq : a * a ≤ X' := by
      have hsq : a ^ 2 = a * a := sq a
      have h1 : a * a * 1 ≤ a * a * p := Nat.mul_le_mul_left _ hp0
      rw [hsq] at hX'
      omega
    have ha_le : a ≤ Nat.sqrt X' := Nat.le_sqrt.mpr haSq
    refine ⟨a, mem_oddRange.mpr ⟨haOdd, hAa, ha_le⟩, ?_⟩
    simp only [runFor, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨p, ⟨hpP, hp0, hX, hX'⟩, rfl⟩

/-- **Unique-Factorization Disjointness & Strict Monotonicity:**
When `P` consists of distinct primes (`P.Nodup` and `∀ p ∈ P, p.Prime`), all runs `runFor a X X' P`
are pairwise disjoint and `oddSquarePrimesIn A X X' P` is strictly increasing (`Pairwise (· < ·)`). -/
theorem oddSquarePrimesIn_pairwise_lt {A X X' : ℕ} {P : List ℕ}
    (hNodup : P.Nodup) (hPrime : ∀ p ∈ P, p.Prime) :
    (oddSquarePrimesIn A X X' P).Pairwise (· < ·) := by
  have hflat_nodup : ((oddMultipliers A X').flatMap (fun a => runFor a X X' P)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [oddMultipliers, mem_oddRange] at ha
      have ha_pos : 0 < a := by rcases ha.1 with ⟨k, rfl⟩; omega
      have hsq_pos : 0 < a ^ 2 := pow_pos ha_pos 2
      exact (hNodup.filter _).map (fun p₁ p₂ heq => Nat.eq_of_mul_eq_mul_left hsq_pos heq)
    · refine (oddRange_nodup A (Nat.sqrt X')).imp_of_mem fun {a₁ a₂} ha₁ ha₂ hne => ?_
      change List.Disjoint (runFor a₁ X X' P) (runFor a₂ X X' P)
      rw [List.disjoint_left]
      intro m hm₁ hm₂
      simp only [runFor, List.mem_map, List.mem_filter, decide_eq_true_eq] at hm₁ hm₂
      rcases hm₁ with ⟨p₁, ⟨hp₁P, _, _, _⟩, rfl⟩
      rcases hm₂ with ⟨p₂, ⟨hp₂P, _, _, _⟩, heq⟩
      rw [oddMultipliers, mem_oddRange] at ha₁ ha₂
      have h1 : 0 < a₁ := by rcases ha₁.1 with ⟨k, rfl⟩; omega
      have h2 : 0 < a₂ := by rcases ha₂.1 with ⟨k, rfl⟩; omega
      exact hne (PrimeMTM.odd_square_prime_unique h1 h2 (hPrime p₁ hp₁P) (hPrime p₂ hp₂P) heq.symm).1
  have hnd : (oddSquarePrimesIn A X X' P).Nodup :=
    (mergeSortNat_perm _).nodup_iff.mpr hflat_nodup
  have haux : ∀ {L : List ℕ}, L.Pairwise (· ≤ ·) → L.Nodup → L.Pairwise (· < ·) := by
    intro L hle hnu
    induction L with
    | nil => simp
    | cons x xs ih =>
      rcases List.pairwise_cons.mp hle with ⟨hx, hxs⟩
      rcases List.nodup_cons.mp hnu with ⟨hxnot, hxsnu⟩
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hxs hxsnu⟩
      have hne : x ≠ y := fun h => hxnot (h ▸ hy)
      have hxy := hx y hy
      omega
  exact haux (oddSquarePrimesIn_sorted A X X' P) hnd

/-! ### 1.3 Pure Two-Stream & Multi-Run Gap Merge Specifications -/

/-- Standard ascending merge of two sorted `List ℕ`. -/
def mergeNat : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if x ≤ y then x :: mergeNat xs (y :: ys)
      else y :: mergeNat (x :: xs) ys
termination_by xs ys => xs.length + ys.length

theorem mergeNat_perm : ∀ xs ys : List ℕ, (mergeNat xs ys).Perm (xs ++ ys)
  | [], ys => by simp [mergeNat]
  | x :: xs, [] => by simp [mergeNat]
  | x :: xs, y :: ys => by
    unfold mergeNat
    split_ifs with h
    · exact (mergeNat_perm xs (y :: ys)).cons x
    · exact ((mergeNat_perm (x :: xs) ys).cons y).trans
        (by simpa using (List.perm_middle (a := y) (l₁ := x :: xs) (l₂ := ys)).symm)
termination_by xs ys => xs.length + ys.length

theorem mergeNat_pairwise_le : ∀ {xs ys : List ℕ},
    xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) → (mergeNat xs ys).Pairwise (· ≤ ·)
  | [], ys, _, hy => by simpa [mergeNat] using hy
  | x :: xs, [], hx, _ => by simpa [mergeNat] using hx
  | x :: xs, y :: ys, hx, hy => by
    rcases List.pairwise_cons.mp hx with ⟨hx0, hxs⟩
    rcases List.pairwise_cons.mp hy with ⟨hy0, hys⟩
    unfold mergeNat
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, mergeNat_pairwise_le hxs (List.pairwise_cons.mpr ⟨hy0, hys⟩)⟩
      rcases List.mem_append.mp ((mergeNat_perm xs (y :: ys)).mem_iff.mp hz) with hz1 | hz2
      · exact hx0 z hz1
      · rcases List.mem_cons.mp hz2 with rfl | hz2'
        · exact hxy
        · exact le_trans hxy (hy0 z hz2')
    · have hyx : y ≤ x := by omega
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, mergeNat_pairwise_le (List.pairwise_cons.mpr ⟨hx0, hxs⟩) hys⟩
      rcases List.mem_append.mp ((mergeNat_perm (x :: xs) ys).mem_iff.mp hz) with hz1 | hz2
      · rcases List.mem_cons.mp hz1 with rfl | hz1'
        · exact hyx
        · exact le_trans hyx (hx0 z hz1')
      · exact hy0 z hz2
termination_by xs ys => xs.length + ys.length

/-- Uniqueness of nondecreasing permutations of a `List ℕ`. -/
theorem eq_of_perm_pairwise_le : ∀ {xs ys : List ℕ},
    xs.Perm ys → xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) → xs = ys
  | [], ys, hp, _, _ => (List.perm_nil.mp hp.symm).symm
  | x :: xs, [], hp, _, _ => absurd hp (by simp)
  | x :: xs, y :: ys, hp, hx, hy => by
    rcases List.pairwise_cons.mp hx with ⟨hx0, hxs⟩
    rcases List.pairwise_cons.mp hy with ⟨hy0, hys⟩
    have hxy : x ≤ y := by
      have hmem : y ∈ x :: xs := hp.mem_iff.mpr List.mem_cons_self
      rcases List.mem_cons.mp hmem with rfl | hy'
      · exact le_rfl
      · exact hx0 y hy'
    have hyx : y ≤ x := by
      have hmem : x ∈ y :: ys := hp.symm.mem_iff.mpr List.mem_cons_self
      rcases List.mem_cons.mp hmem with rfl | hx'
      · exact le_rfl
      · exact hy0 x hx'
    have heq : x = y := le_antisymm hxy hyx
    subst heq
    congr 1
    exact eq_of_perm_pairwise_le hp.cons_inv hxs hys

/-- Inner borrow-counter merge loop (Lemma 11):
- `win = false`: stream 1 holds current head `cur`, stream 2's next element is `cur + D`;
- `win = true`: stream 2 holds current head `cur`, stream 1's next element is `cur + D`. -/
def mergeGapLoop : Bool → ℕ → List ℕ → List ℕ → List ℕ
  | false, D, [], gs₂ => D :: gs₂
  | false, D, δ :: rest₁, gs₂ =>
      if δ ≤ D then δ :: mergeGapLoop false (D - δ) rest₁ gs₂
      else D :: mergeGapLoop true (δ - D) rest₁ gs₂
  | true, D, gs₁, [] => D :: gs₁
  | true, D, gs₁, δ :: rest₂ =>
      if δ ≤ D then δ :: mergeGapLoop true (D - δ) gs₁ rest₂
      else D :: mergeGapLoop false (δ - D) gs₁ rest₂
termination_by _ _ gs₁ gs₂ => gs₁.length + gs₂.length

/-- **Lemma 11 Pure Specification (`mergeTwoGapStreams`):**
Merges two gap-encoded ascending streams into a single gap-encoded ascending stream. -/
def mergeTwoGapStreams : List ℕ → List ℕ → List ℕ
  | [], s₂ => s₂
  | s₁, [] => s₁
  | x₀ :: gs₁, y₀ :: gs₂ =>
      if x₀ ≤ y₀ then x₀ :: mergeGapLoop false (y₀ - x₀) gs₁ gs₂
      else y₀ :: mergeGapLoop true (x₀ - y₀) gs₁ gs₂

lemma gapDecodeAux_mergeGapLoop_perm : ∀ (win : Bool) (cur D : ℕ) (gs₁ gs₂ : List ℕ),
    (gapDecodeAux cur (mergeGapLoop win D gs₁ gs₂)).Perm
      (if win = false then
        gapDecodeAux cur gs₁ ++ (cur + D) :: gapDecodeAux (cur + D) gs₂
      else
        (cur + D) :: gapDecodeAux (cur + D) gs₁ ++ gapDecodeAux cur gs₂)
  | false, cur, D, [], gs₂ => by
    simp [mergeGapLoop, gapDecodeAux]
  | false, cur, D, δ :: rest₁, gs₂ => by
    simp only [mergeGapLoop, ↓reduceIte]
    split_ifs with hle
    · simp only [gapDecodeAux, List.cons_append]
      have ih := gapDecodeAux_mergeGapLoop_perm false (cur + δ) (D - δ) rest₁ gs₂
      have hadd : cur + δ + (D - δ) = cur + D := by omega
      simp only [↓reduceIte, hadd] at ih
      exact ih.cons (cur + δ)
    · simp only [gapDecodeAux]
      have ih := gapDecodeAux_mergeGapLoop_perm true (cur + D) (δ - D) rest₁ gs₂
      have hadd : cur + D + (δ - D) = cur + δ := by omega
      simp only [Bool.true_eq_false, ↓reduceIte, hadd] at ih
      have h1 : ((cur + D) :: gapDecodeAux (cur + D) (mergeGapLoop true (δ - D) rest₁ gs₂)).Perm
          ((cur + D) :: (((cur + δ) :: gapDecodeAux (cur + δ) rest₁) ++ gapDecodeAux (cur + D) gs₂)) :=
        ih.cons (cur + D)
      have h2 : ((cur + D) :: (((cur + δ) :: gapDecodeAux (cur + δ) rest₁) ++ gapDecodeAux (cur + D) gs₂)).Perm
          (((cur + δ) :: gapDecodeAux (cur + δ) rest₁) ++ (cur + D) :: gapDecodeAux (cur + D) gs₂) := by
        simpa using (List.perm_middle (a := cur + D)
          (l₁ := (cur + δ) :: gapDecodeAux (cur + δ) rest₁)
          (l₂ := gapDecodeAux (cur + D) gs₂)).symm
      exact h1.trans h2
  | true, cur, D, gs₁, [] => by
    simp [mergeGapLoop, gapDecodeAux]
  | true, cur, D, gs₁, δ :: rest₂ => by
    simp only [mergeGapLoop, Bool.true_eq_false, ↓reduceIte]
    split_ifs with hle
    · simp only [gapDecodeAux]
      have ih := gapDecodeAux_mergeGapLoop_perm true (cur + δ) (D - δ) gs₁ rest₂
      have hadd : cur + δ + (D - δ) = cur + D := by omega
      simp only [Bool.true_eq_false, ↓reduceIte, hadd] at ih
      have h1 : ((cur + δ) :: gapDecodeAux (cur + δ) (mergeGapLoop true (D - δ) gs₁ rest₂)).Perm
          ((cur + δ) :: (((cur + D) :: gapDecodeAux (cur + D) gs₁) ++ gapDecodeAux (cur + δ) rest₂)) :=
        ih.cons (cur + δ)
      have h2 : ((cur + δ) :: (((cur + D) :: gapDecodeAux (cur + D) gs₁) ++ gapDecodeAux (cur + δ) rest₂)).Perm
          (((cur + D) :: gapDecodeAux (cur + D) gs₁) ++ (cur + δ) :: gapDecodeAux (cur + δ) rest₂) := by
        simpa using (List.perm_middle (a := cur + δ)
          (l₁ := (cur + D) :: gapDecodeAux (cur + D) gs₁)
          (l₂ := gapDecodeAux (cur + δ) rest₂)).symm
      exact h1.trans h2
    · simp only [gapDecodeAux, List.cons_append]
      have ih := gapDecodeAux_mergeGapLoop_perm false (cur + D) (δ - D) gs₁ rest₂
      have hadd : cur + D + (δ - D) = cur + δ := by omega
      simp only [↓reduceIte, hadd] at ih
      exact ih.cons (cur + D)
termination_by _ _ _ gs₁ gs₂ => gs₁.length + gs₂.length

/-- Exact permutation correctness of `mergeTwoGapStreams`. -/
theorem gapDecode_mergeTwoGapStreams_perm (s₁ s₂ : List ℕ) :
    (gapDecode (mergeTwoGapStreams s₁ s₂)).Perm (gapDecode s₁ ++ gapDecode s₂) := by
  cases s₁ with
  | nil => simp [mergeTwoGapStreams, gapDecode]
  | cons x₀ gs₁ =>
    cases s₂ with
    | nil => simp [mergeTwoGapStreams, gapDecode]
    | cons y₀ gs₂ =>
      simp only [mergeTwoGapStreams]
      split_ifs with hle
      · simp only [gapDecode, List.cons_append]
        have h := gapDecodeAux_mergeGapLoop_perm false x₀ (y₀ - x₀) gs₁ gs₂
        have hadd : x₀ + (y₀ - x₀) = y₀ := by omega
        simp only [↓reduceIte, hadd] at h
        exact h.cons x₀
      · simp only [gapDecode]
        have h := gapDecodeAux_mergeGapLoop_perm true y₀ (x₀ - y₀) gs₁ gs₂
        have hadd : y₀ + (x₀ - y₀) = x₀ := by omega
        simp only [Bool.true_eq_false, ↓reduceIte, hadd] at h
        have h1 := h.cons y₀
        have h2 : (y₀ :: ((x₀ :: gapDecodeAux x₀ gs₁) ++ gapDecodeAux y₀ gs₂)).Perm
            ((x₀ :: gapDecodeAux x₀ gs₁) ++ y₀ :: gapDecodeAux y₀ gs₂) := by
          simpa using (List.perm_middle (a := y₀) (l₁ := x₀ :: gapDecodeAux x₀ gs₁)
            (l₂ := gapDecodeAux y₀ gs₂)).symm
        exact h1.trans h2

/-- Exact merge equality: `gapDecode (mergeTwoGapStreams s₁ s₂) = mergeNat (gapDecode s₁) (gapDecode s₂)`. -/
theorem gapDecode_mergeTwoGapStreams (s₁ s₂ : List ℕ) :
    gapDecode (mergeTwoGapStreams s₁ s₂) = mergeNat (gapDecode s₁) (gapDecode s₂) :=
  eq_of_perm_pairwise_le
    ((gapDecode_mergeTwoGapStreams_perm s₁ s₂).trans (mergeNat_perm _ _).symm)
    (gapDecode_pairwise_le _)
    (mergeNat_pairwise_le (gapDecode_pairwise_le s₁) (gapDecode_pairwise_le s₂))

/-- Length preservation of `mergeTwoGapStreams`. -/
theorem mergeTwoGapStreams_length (s₁ s₂ : List ℕ) :
    (mergeTwoGapStreams s₁ s₂).length = s₁.length + s₂.length := by
  have h := (gapDecode_mergeTwoGapStreams_perm s₁ s₂).length_eq
  simpa [gapDecode_length] using h

/-- Single pairwise merge pass on a list of gap-encoded streams. -/
def mergeGapPairs : List (List ℕ) → List (List ℕ)
  | [] => []
  | [r] => [r]
  | r₁ :: r₂ :: rs => mergeTwoGapStreams r₁ r₂ :: mergeGapPairs rs

lemma mergeGapPairs_length : ∀ rs : List (List ℕ),
    (mergeGapPairs rs).length = (rs.length + 1) / 2
  | [] => rfl
  | [_] => by simp [mergeGapPairs]
  | _ :: _ :: rs => by
    simp only [mergeGapPairs, List.length_cons, mergeGapPairs_length rs]
    omega

lemma mergeGapPairs_flatten_perm : ∀ rs : List (List ℕ),
    ((mergeGapPairs rs).map gapDecode).flatten.Perm (rs.map gapDecode).flatten
  | [] => List.Perm.refl []
  | [r] => by simp [mergeGapPairs]
  | r₁ :: r₂ :: rs => by
    simp only [mergeGapPairs, List.map_cons, List.flatten_cons, ← List.append_assoc]
    exact (gapDecode_mergeTwoGapStreams_perm r₁ r₂).append (mergeGapPairs_flatten_perm rs)

/-- Bottom-up tree merge of a list of gap-encoded streams in `⌈log₂ k⌉` passes. -/
def mergeGapRuns : List (List ℕ) → List ℕ
  | [] => []
  | [r] => r
  | r₁ :: r₂ :: rs => mergeGapRuns (mergeGapPairs (r₁ :: r₂ :: rs))
termination_by rs => rs.length
decreasing_by rw [mergeGapPairs_length]; simp; omega

/-- Number of passes of `mergeGapRuns` (always `≥ 1`, bounded by `Nat.log 2 (rs.length + 1) + 2`). -/
def mergeGapPasses : List (List ℕ) → ℕ
  | [] => 1
  | [_] => 1
  | r₁ :: r₂ :: rs => 1 + mergeGapPasses (mergeGapPairs (r₁ :: r₂ :: rs))
termination_by rs => rs.length
decreasing_by rw [mergeGapPairs_length]; simp; omega

theorem mergeGapPasses_le_log (rs : List (List ℕ)) :
    mergeGapPasses rs ≤ Nat.log 2 (rs.length + 1) + 2 := by
  have heq : ∀ l : List (List ℕ), mergeGapPasses l = Nat.clog 2 (max 1 l.length) + 1 := by
    intro l
    induction hlen : l.length using Nat.strong_induction_on generalizing l with
    | h n ih =>
      cases l with
      | nil => subst hlen; simp [mergeGapPasses]
      | cons r₁ rest =>
        cases rest with
        | nil => subst hlen; simp [mergeGapPasses]
        | cons r₂ tail =>
          have hsub : (mergeGapPairs (r₁ :: r₂ :: tail)).length < n := by
            rw [mergeGapPairs_length]; simp only [List.length_cons] at hlen ⊢; omega
          have hih := ih _ hsub (mergeGapPairs (r₁ :: r₂ :: tail)) rfl
          rw [mergeGapPasses, hih, mergeGapPairs_length, ← hlen]
          simp only [List.length_cons]
          have hmax1 : max 1 (tail.length + 1 + 1) = tail.length + 2 := by omega
          have hmax2 : max 1 ((tail.length + 1 + 1 + 1) / 2) = (tail.length + 3) / 2 := by omega
          rw [hmax1, hmax2]
          have hclog := Nat.clog_of_one_lt (b := 2) (n := tail.length + 2) (by omega) (by omega)
          have hdiv : (tail.length + 2 + 2 - 1) / 2 = (tail.length + 3) / 2 := by omega
          rw [hdiv] at hclog
          omega
  rw [heq]
  have h1 : Nat.clog 2 (max 1 rs.length) ≤ Nat.log 2 (max 1 rs.length) + 1 := by
    by_cases h0 : rs.length ≤ 1
    · have : max 1 rs.length = 1 := by omega
      rw [this]; simp
    · exact Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_pow_succ_log_self (by omega) _))
  have h2 : Nat.log 2 (max 1 rs.length) ≤ Nat.log 2 (rs.length + 1) :=
    Nat.log_mono_right (by omega)
  omega

theorem gapDecode_mergeGapRuns_perm : ∀ rs : List (List ℕ),
    (gapDecode (mergeGapRuns rs)).Perm (rs.map gapDecode).flatten
  | [] => by simp [mergeGapRuns, gapDecode]
  | [r] => by simp [mergeGapRuns]
  | r₁ :: r₂ :: rs => by
    rw [mergeGapRuns]
    exact (gapDecode_mergeGapRuns_perm (mergeGapPairs (r₁ :: r₂ :: rs))).trans
      (mergeGapPairs_flatten_perm (r₁ :: r₂ :: rs))
termination_by rs => rs.length
decreasing_by rw [mergeGapPairs_length]; simp; omega

theorem gapDecode_mergeGapRuns (rs : List (List ℕ)) :
    gapDecode (mergeGapRuns rs) = mergeSortNat (rs.map gapDecode).flatten :=
  eq_of_perm_pairwise_le
    ((gapDecode_mergeGapRuns_perm rs).trans (mergeSortNat_perm _).symm)
    (gapDecode_pairwise_le _)
    (mergeSortNat_sorted _)

/-! ### 1.4 Pure Range Scanner (`scanRangeGaps`) & Full Dyadic-Band Elimination (`elimOddSquaresFrom`) -/

/-- Phase 2 of lockstep slicing: keep all gaps whose `bβ` bit is `true`. -/
def slicePhase2 : List Bool → List ℕ → List ℕ
  | true :: bβ, g :: gs => g :: slicePhase2 bβ gs
  | _, _ => []

/-- Lockstep slicing of a gap list `P` using borrow-counter comparison bits `bα, bβ`. -/
def sliceByBitsAux (prefRev : List ℕ) : List Bool → List Bool → List ℕ → List ℕ × List ℕ
  | true :: bα, true :: bβ, g :: gs => sliceByBitsAux (g :: prefRev) bα bβ gs
  | _, true :: bβ, g :: gs => ((g :: prefRev).reverse, slicePhase2 bβ gs)
  | _, _, _ => ([], [])

/-- Amortized borrow/carry range scanner extracting all `p ∈ gapDecode P_gaps` in `[α, β)` in
gap-encoded form! -/
def scanRangeGaps (α β : ℕ) (P_gaps : List ℕ) : List ℕ :=
  let bα := if α = 0 then [] else (counterFold (α - 1, P_gaps)).2
  let bβ := if β = 0 then [] else (counterFold (β - 1, P_gaps)).2
  let res := sliceByBitsAux [] bα bβ P_gaps
  if res.1.isEmpty then [] else carryFold (0, res.1) :: res.2

private lemma slicePhase2_eq_filter :
    ∀ (prev D : ℕ) (gs : List ℕ),
      gapDecodeAux prev (slicePhase2 (counterFoldAux D gs).2 gs) =
        (gapDecodeAux prev gs).filter (fun p => decide (p ≤ prev + D))
  | _, _, [] => by simp [counterFoldAux, slicePhase2, gapDecodeAux]
  | prev, D, g :: gs => by
    simp only [counterFoldAux, borrowStep, gapDecodeAux, List.filter_cons]
    by_cases hg : g ≤ D
    · simp only [hg, ↓reduceIte, slicePhase2, gapDecodeAux,
        show decide (prev + g ≤ prev + D) = true from decide_eq_true (by omega)]
      congr 1
      have hadd : prev + g + (D - g) = prev + D := by omega
      simpa [hadd] using slicePhase2_eq_filter (prev + g) (D - g) gs
    · simp only [hg, ↓reduceIte, slicePhase2, gapDecodeAux,
        show decide (prev + g ≤ prev + D) = false from decide_eq_false (by omega),
        Bool.false_eq_true]
      symm
      rw [List.filter_eq_nil_iff]
      intro x hx
      have hge := gapDecodeAux_ge (prev + g) gs x hx
      simp only [decide_eq_true_eq]; omega

private lemma sliceByBitsAux_spec :
    ∀ (gs prefRev : List ℕ) (prev : ℕ), prefRev.reverse.foldl (· + ·) 0 = prev →
      ∀ (α β : ℕ), (prev < α ∨ α = 0) → (prev < β ∨ β = 0) →
      let bα := if α = 0 then [] else (counterFoldAux (α - 1 - prev) gs).2
      let bβ := if β = 0 then [] else (counterFoldAux (β - 1 - prev) gs).2
      let res := sliceByBitsAux prefRev bα bβ gs
      gapDecode (if res.1.isEmpty then [] else carryFold (0, res.1) :: res.2) =
        (gapDecodeAux prev gs).filter (fun p => decide (α ≤ p ∧ p < β))
  | [], prefRev, prev, _, α, β, _, _ => by
    have hαnil : (if α = 0 then [] else (counterFoldAux (α - 1 - prev) []).2) = [] := by
      split_ifs <;> rfl
    have hβnil : (if β = 0 then [] else (counterFoldAux (β - 1 - prev) []).2) = [] := by
      split_ifs <;> rfl
    simp [hαnil, hβnil, sliceByBitsAux, gapDecode, gapDecodeAux]
  | g :: gs, prefRev, prev, hpref, α, β, hα, hβ => by
    have hfold_g : (g :: prefRev).reverse.foldl (· + ·) 0 = prev + g := by
      rw [List.reverse_cons, List.foldl_append, hpref]; rfl
    by_cases hβ0 : β = 0
    · subst hβ0
      simp only [↓reduceIte, gapDecodeAux]
      have hnil : sliceByBitsAux prefRev
          (if α = 0 then [] else (counterFoldAux (α - 1 - prev) (g :: gs)).2) [] (g :: gs) = ([], []) := by
        cases (if α = 0 then [] else (counterFoldAux (α - 1 - prev) (g :: gs)).2) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
      rw [hnil]; simp [gapDecode]
    · have hprev_lt_β : prev < β := hβ.resolve_right hβ0
      by_cases hgβ : g ≤ β - 1 - prev
      · have hβhead : (if β = 0 then [] else (counterFoldAux (β - 1 - prev) (g :: gs)).2) =
            true :: (counterFoldAux (β - 1 - (prev + g)) gs).2 := by
          simp only [hβ0, ↓reduceIte, counterFoldAux, borrowStep, hgβ]
          have hsub : β - 1 - prev - g = β - 1 - (prev + g) := by omega
          rw [hsub]
        have hpg_lt_β : prev + g < β := by omega
        by_cases hα0 : α = 0
        · subst hα0
          dsimp only
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hβhead]
          have hne : (g :: prefRev).reverse.isEmpty = false := by simp
          simp only [sliceByBitsAux, hne, Bool.false_eq_true, ↓reduceIte, gapDecode, gapDecodeAux,
            List.filter_cons, carryFold, hfold_g,
            show decide (0 ≤ prev + g ∧ prev + g < β) = true from decide_eq_true (by omega)]
          congr 1
          rw [slicePhase2_eq_filter (prev + g) (β - 1 - (prev + g)) gs]
          refine List.filter_congr fun x _ => ?_
          have hadd : prev + g + (β - 1 - (prev + g)) = β - 1 := by omega
          rw [hadd, decide_eq_decide]; omega
        · have hprev_lt_α : prev < α := hα.resolve_right hα0
          by_cases hgα : g ≤ α - 1 - prev
          · have hαhead : (if α = 0 then [] else (counterFoldAux (α - 1 - prev) (g :: gs)).2) =
                true :: (counterFoldAux (α - 1 - (prev + g)) gs).2 := by
              simp only [hα0, ↓reduceIte, counterFoldAux, borrowStep, hgα]
              have hsub : α - 1 - prev - g = α - 1 - (prev + g) := by omega
              rw [hsub]
            dsimp only
            rw [hαhead, hβhead]
            simp only [sliceByBitsAux, gapDecodeAux, List.filter_cons,
              show decide (α ≤ prev + g ∧ prev + g < β) = false from decide_eq_false (by omega),
              Bool.false_eq_true, ↓reduceIte]
            have ih := sliceByBitsAux_spec gs (g :: prefRev) (prev + g) hfold_g α β
              (Or.inl (by omega)) (Or.inl hpg_lt_β)
            simpa [hα0, hβ0] using ih
          · have hαhead : (if α = 0 then [] else (counterFoldAux (α - 1 - prev) (g :: gs)).2) =
                false :: (counterFoldAux (g - (α - 1 - prev)) gs).2 := by
              simp only [hα0, ↓reduceIte, counterFoldAux, borrowStep, hgα]
            dsimp only
            rw [hαhead, hβhead]
            have hne : (g :: prefRev).reverse.isEmpty = false := by simp
            simp only [sliceByBitsAux, hne, Bool.false_eq_true, ↓reduceIte, gapDecode, gapDecodeAux,
              List.filter_cons, carryFold, hfold_g,
              show decide (α ≤ prev + g ∧ prev + g < β) = true from decide_eq_true (by omega)]
            congr 1
            rw [slicePhase2_eq_filter (prev + g) (β - 1 - (prev + g)) gs]
            refine List.filter_congr fun x hx => ?_
            have hge := gapDecodeAux_ge (prev + g) gs x hx
            have hadd : prev + g + (β - 1 - (prev + g)) = β - 1 := by omega
            rw [hadd, decide_eq_decide]; omega
      · have hβhead : (if β = 0 then [] else (counterFoldAux (β - 1 - prev) (g :: gs)).2) =
            false :: (counterFoldAux (g - (β - 1 - prev)) gs).2 := by
          simp only [hβ0, ↓reduceIte, counterFoldAux, borrowStep, hgβ]
        have hlhs : sliceByBitsAux prefRev
            (if α = 0 then [] else (counterFoldAux (α - 1 - prev) (g :: gs)).2)
            (false :: (counterFoldAux (g - (β - 1 - prev)) gs).2) (g :: gs) = ([], []) := by
          cases (if α = 0 then [] else (counterFoldAux (α - 1 - prev) (g :: gs)).2) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
        dsimp only
        rw [hβhead, hlhs]
        simp only [List.isEmpty_nil, ↓reduceIte, gapDecode, gapDecodeAux, List.filter_cons,
          show decide (α ≤ prev + g ∧ prev + g < β) = false from decide_eq_false (by omega),
          Bool.false_eq_true]
        symm
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hge := gapDecodeAux_ge (prev + g) gs x hx
        simp only [decide_eq_true_eq]; omega

/-- **Exact Range-Scanning Correctness:**
For ALL `α β : ℕ` and ALL gap streams `P_gaps : List ℕ`,
`gapDecode (scanRangeGaps α β P_gaps) = (gapDecode P_gaps).filter (fun p => decide (α ≤ p ∧ p < β))`. -/
theorem gapDecode_scanRangeGaps (α β : ℕ) (P_gaps : List ℕ) :
    gapDecode (scanRangeGaps α β P_gaps) =
      (gapDecode P_gaps).filter (fun p => decide (α ≤ p ∧ p < β)) := by
  have h := sliceByBitsAux_spec P_gaps [] 0 rfl α β
    (by omega) (by omega)
  have hdec : gapDecodeAux 0 P_gaps = gapDecode P_gaps := by
    cases P_gaps with
    | nil => rfl
    | cons p₀ gs => simp [gapDecodeAux, gapDecode]
  simpa [scanRangeGaps, counterFold, hdec] using h

lemma gapDecode_scale (c : ℕ) (gs : List ℕ) :
    gapDecode (gs.map (c * ·)) = (gapDecode gs).map (c * ·) := by
  have haux : ∀ (prev : ℕ) (l : List ℕ),
      gapDecodeAux (c * prev) (l.map (c * ·)) = (gapDecodeAux prev l).map (c * ·) := by
    intro prev l
    induction l generalizing prev with
    | nil => rfl
    | cons g rest ih =>
      simp only [List.map_cons, gapDecodeAux, ← Nat.mul_add]
      congr 1; exact ih (prev + g)
  cases gs with
  | nil => rfl
  | cons p₀ rest =>
    simp only [List.map_cons, gapDecode]
    congr 1; exact haux p₀ rest

/-- Single-run gap-encoded extraction: `a^2 * p ∈ [X, X')` with `p ∈ gapDecode P_gaps, p > 0`. -/
def extractRunGaps (a X X' : ℕ) (P_gaps : List ℕ) : List ℕ :=
  if a = 0 then []
  else
    let c := a * a
    (scanRangeGaps (max 1 (ceilDiv X c)) (ceilDiv X' c) P_gaps).map (c * ·)

theorem gapDecode_extractRunGaps {a X X' : ℕ} (ha : 0 < a) (P_gaps : List ℕ) :
    gapDecode (extractRunGaps a X X' P_gaps) = runFor a X X' (gapDecode P_gaps) := by
  have ha0 : a ≠ 0 := Nat.ne_of_gt ha
  have hc_pos : 0 < a * a := Nat.mul_pos ha ha
  simp only [extractRunGaps, ha0, ↓reduceIte, gapDecode_scale, gapDecode_scanRangeGaps, runFor]
  have hsq : a ^ 2 = a * a := sq a
  simp only [hsq]
  congr 1
  refine List.filter_congr fun p _ => ?_
  rw [decide_eq_decide]
  exact (mem_Ico_mul_iff (d := a * a) (X := X) (X' := X') (p := p) hc_pos).symm

/-- Extract all runs in a band `oddRange lo hi` using the band's gap-encoded prime prefix `P_r`. -/
def extractBandRuns (lo hi X X' : ℕ) (P_r : List ℕ) : List (List ℕ) :=
  (oddRange lo hi).map (fun a => extractRunGaps a X X' P_r)

/-- Dyadic-band elimination loop (producing band streams `[G_{r_max}, …, G_0]` in decreasing order
of `r`, shrinking the gap-encoded prime prefix `P_r` at each band!). -/
def dyadicBandStreamsAux (lo bCut X X' : ℕ) (P_r : List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | fuel + 1 =>
      if lo = 0 ∨ bCut < lo then []
      else
        let hi := min (2 * lo - 1) bCut
        let G_r := mergeGapRuns (extractBandRuns lo hi X X' P_r)
        let lo' := 2 * lo
        if bCut < lo' then [G_r]
        else
          let P' := scanRangeGaps 0 (ceilDiv X' (lo' * lo')) P_r
          dyadicBandStreamsAux lo' bCut X X' P' fuel ++ [G_r]

/-- Large-multiplier multiples (`bCut < a ≤ √X'`) for a single prime `p`. -/
def largeMultsForPrime (bCut X X' p : ℕ) : List ℕ :=
  if p = 0 ∨ X' = 0 then []
  else
    let aLo := max (bCut + 1) (ceilSqrt (ceilDiv X p))
    let aHi := Nat.sqrt ((X' - 1) / p)
    (oddRange aLo aHi).map (fun a => a * a * p)

/-- **Full Proposition 2 Pure Algorithm (`elimOddSquaresFrom`):**
Splits odd `a ∈ [A, √X']` at `bCut = max (oddStart A) ⌊X'^(1/4)⌋` into:
1. Dyadic bands `A_r` (`oddStart A ≤ a ≤ min bCut √X'`) with shrinking prefixes `P_r`,
   merged per band via `mergeGapRuns` and folded in decreasing order of `r` via `mergeTwoGapStreams`.
2. Large multipliers `A_0` (`bCut < a ≤ √X'`) generated by scanning `P_large`, sorting via
   `mergeSortNat`, and gap-encoding via `gapEncode`.
3. Final amortized two-stream merge via `mergeTwoGapStreams`. -/
def elimOddSquaresFrom (A X X' : ℕ) (P_gaps : List ℕ) : List ℕ :=
  let aStart := oddStart A
  let sqRoot := Nat.sqrt X'
  let bCut := max aStart (Nat.sqrt sqRoot)
  let smallHi := min bCut sqRoot
  let P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P_gaps
  let bandStreams := dyadicBandStreamsAux aStart smallHi X X' P_0 (Nat.log 2 (smallHi + 1) + 2)
  let M_small := bandStreams.foldl mergeTwoGapStreams []
  let M_large :=
    if sqRoot ≤ bCut then []
    else
      let P_large := scanRangeGaps 0 (ceilDiv X' (bCut * bCut)) P_0
      let raw := (gapDecode P_large).flatMap (largeMultsForPrime bCut X X')
      gapEncode (mergeSortNat raw)
  mergeTwoGapStreams M_small M_large

/-- Theorem 2 specialization (`A = 3`). -/
def elimOddSquares (X X' : ℕ) (P_gaps : List ℕ) : List ℕ :=
  elimOddSquaresFrom 3 X X' P_gaps

private lemma oddRange_append_split {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    (oddRange a b).Perm (oddRange a m ++ oddRange (m + 1) b) := by
  refine (List.perm_ext_iff_of_nodup (oddRange_nodup a b) ?_).mpr fun x => ?_
  · rw [List.nodup_append]
    refine ⟨oddRange_nodup a m, oddRange_nodup (m + 1) b, fun x hx y hy heq => ?_⟩
    subst heq
    rw [mem_oddRange] at hx hy; omega
  · simp only [List.mem_append, mem_oddRange]
    constructor
    · intro ⟨ho, h1, h2⟩
      by_cases hxm : x ≤ m
      · exact Or.inl ⟨ho, h1, hxm⟩
      · exact Or.inr ⟨ho, by omega, h2⟩
    · rintro (⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩) <;> exact ⟨ho, by omega, by omega⟩

private lemma foldl_mergeTwoGapStreams_perm (acc : List ℕ) (gs : List (List ℕ)) :
    (gapDecode (gs.foldl mergeTwoGapStreams acc)).Perm
      (gapDecode acc ++ (gs.map gapDecode).flatten) := by
  induction gs generalizing acc with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons, ← List.append_assoc]
    exact (ih (mergeTwoGapStreams acc g)).trans
      ((gapDecode_mergeTwoGapStreams_perm acc g).append_right _)

private lemma ceilDiv_anti_right {X' d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hle : d₁ ≤ d₂) :
    ceilDiv X' d₂ ≤ ceilDiv X' d₁ := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hle
  have hbase : X' ≤ d₁ * ceilDiv X' d₁ := (ceilDiv_le_iff hd₁).mp le_rfl
  exact (ceilDiv_le_iff hd₂).mpr (le_trans hbase (Nat.mul_le_mul_right _ hle))

private lemma dyadicBandStreamsAux_perm :
    ∀ (fuel lo bCut X X' : ℕ) (P_r : List ℕ) (P_full : List ℕ),
      0 < lo →
      lo ≤ bCut →
      bCut < lo * 2 ^ fuel →
      gapDecode P_r = (gapDecode P_full).filter (fun p => decide (0 ≤ p ∧ p < ceilDiv X' (lo * lo))) →
      ((dyadicBandStreamsAux lo bCut X X' P_r fuel).map gapDecode).flatten.Perm
        ((oddRange lo bCut).flatMap (fun a => runFor a X X' (gapDecode P_full)))
  | 0, lo, bCut, _, _, _, _, _, hle, hlt, _ => by
    simp only [pow_zero, mul_one] at hlt; omega
  | fuel + 1, lo, bCut, X, X', P_r, P_full, hlo, hle, hlt, hPr => by
    have hcond : ¬ (lo = 0 ∨ bCut < lo) := by omega
    simp only [dyadicBandStreamsAux, hcond, ↓reduceIte]
    have hband_perm : (gapDecode (mergeGapRuns (extractBandRuns lo (min (2 * lo - 1) bCut) X X' P_r))).Perm
        ((oddRange lo (min (2 * lo - 1) bCut)).flatMap (fun a => runFor a X X' (gapDecode P_full))) := by
      refine (gapDecode_mergeGapRuns_perm _).trans ?_
      have hmap : (extractBandRuns lo (min (2 * lo - 1) bCut) X X' P_r).map gapDecode =
          (oddRange lo (min (2 * lo - 1) bCut)).map (fun a => runFor a X X' (gapDecode P_full)) := by
        unfold extractBandRuns
        rw [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        rw [mem_oddRange] at ha
        have ha_pos : 0 < a := by omega
        have hceil : ceilDiv X' (a * a) ≤ ceilDiv X' (lo * lo) :=
          ceilDiv_anti_right (Nat.mul_pos hlo hlo) (Nat.mul_le_mul ha.2.1 ha.2.1)
        have hrun := gapDecode_extractRunGaps (X := X) (X' := X') ha_pos P_r
        rw [hPr] at hrun
        simp only [Function.comp_apply, hrun, runFor]
        rw [List.filter_filter]
        congr 1
        refine List.filter_congr fun p _ => ?_
        have hsq : a ^ 2 = a * a := sq a
        simp only [hsq]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · intro ⟨h1, _⟩; exact h1
        · intro h1
          refine ⟨h1, Nat.zero_le p, ?_⟩
          have hltp : p < ceilDiv X' (a * a) := (lt_ceilDiv_iff (Nat.mul_pos ha_pos ha_pos)).mpr h1.2.2
          omega
      rw [hmap]
      exact List.Perm.refl _
    by_cases hdone : bCut < 2 * lo
    · simp only [hdone, ↓reduceIte, List.map_singleton, List.flatten_singleton]
      have hmin : min (2 * lo - 1) bCut = bCut := by omega
      rw [hmin] at hband_perm ⊢
      exact hband_perm
    · simp only [hdone, ↓reduceIte, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton]
      have hmin : min (2 * lo - 1) bCut = 2 * lo - 1 := by omega
      rw [hmin] at hband_perm ⊢
      have hPr' : gapDecode (scanRangeGaps 0 (ceilDiv X' (2 * lo * (2 * lo))) P_r) =
          (gapDecode P_full).filter (fun p => decide (0 ≤ p ∧ p < ceilDiv X' (2 * lo * (2 * lo)))) := by
        rw [gapDecode_scanRangeGaps, hPr, List.filter_filter]
        refine List.filter_congr fun p _ => ?_
        have hceil : ceilDiv X' (2 * lo * (2 * lo)) ≤ ceilDiv X' (lo * lo) :=
          ceilDiv_anti_right (Nat.mul_pos hlo hlo) (by nlinarith)
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hpow : 2 * lo * 2 ^ fuel = lo * 2 ^ (fuel + 1) := by rw [pow_succ]; ring
      have ih := dyadicBandStreamsAux_perm fuel (2 * lo) bCut X X'
        (scanRangeGaps 0 (ceilDiv X' (2 * lo * (2 * lo))) P_r) P_full
        (by omega) (by omega) (by omega) hPr'
      have hsplit := oddRange_append_split (a := lo) (m := 2 * lo - 1) (b := bCut) (by omega) (by omega)
      have hadd1 : 2 * lo - 1 + 1 = 2 * lo := by omega
      rw [hadd1] at hsplit
      have hcomb : (((dyadicBandStreamsAux (2 * lo) bCut X X'
            (scanRangeGaps 0 (ceilDiv X' (2 * lo * (2 * lo))) P_r) fuel).map gapDecode).flatten ++
          gapDecode (mergeGapRuns (extractBandRuns lo (2 * lo - 1) X X' P_r))).Perm
          ((oddRange (2 * lo) bCut).flatMap (fun a => runFor a X X' (gapDecode P_full)) ++
           (oddRange lo (2 * lo - 1)).flatMap (fun a => runFor a X X' (gapDecode P_full))) :=
        ih.append hband_perm
      refine hcomb.trans (List.perm_append_comm.trans ?_)
      rw [← List.flatMap_append]
      exact hsplit.symm.flatMap (fun _ _ => List.Perm.refl _)

private lemma flatMap_swap_perm {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → List γ) :
    (xs.flatMap (fun x => ys.flatMap (f x))).Perm (ys.flatMap (fun y => xs.flatMap (fun x => f x y))) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    have hstep : (ys.flatMap (f x) ++ ys.flatMap (fun y => xs.flatMap (fun x' => f x' y))).Perm
        (ys.flatMap (fun y => f x y ++ xs.flatMap (fun x' => f x' y))) := by
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons]
        have h2 : (f x y ++ (ys.flatMap (f x) ++ xs.flatMap (fun x' => f x' y)) ++
            ys.flatMap (fun y' => xs.flatMap (fun x' => f x' y'))).Perm
            (f x y ++ (xs.flatMap (fun x' => f x' y) ++ ys.flatMap (f x)) ++
            ys.flatMap (fun y' => xs.flatMap (fun x' => f x' y'))) :=
          ((List.perm_append_comm (l₁ := ys.flatMap (f x)) (l₂ := xs.flatMap (fun x' => f x' y))).append_left _).append_right _
        have h3 : ((f x y ++ ys.flatMap (f x)) ++
            (xs.flatMap (fun x' => f x' y) ++ ys.flatMap (fun y' => xs.flatMap (fun x' => f x' y')))) =
            (f x y ++ (ys.flatMap (f x) ++ xs.flatMap (fun x' => f x' y)) ++
            ys.flatMap (fun y' => xs.flatMap (fun x' => f x' y'))) := by
          simp [List.append_assoc]
        rw [h3]
        refine h2.trans ?_
        simp only [List.append_assoc]
        exact List.Perm.append_left _ (List.Perm.append_left _ ihy)
    exact (List.Perm.append_left _ ih).trans hstep

/-- **Exactness of Proposition 2 (`elimOddSquaresFrom`):**
Unconditionally for ALL `A X X' : ℕ` and ALL gap-encoded streams `P_gaps : List ℕ`,
`gapDecode (elimOddSquaresFrom A X X' P_gaps) = oddSquarePrimesIn A X X' (gapDecode P_gaps)`! -/
theorem gapDecode_elimOddSquaresFrom (A X X' : ℕ) (P_gaps : List ℕ) :
    gapDecode (elimOddSquaresFrom A X X' P_gaps) = oddSquarePrimesIn A X X' (gapDecode P_gaps) := by
  apply eq_of_perm_pairwise_le _ (gapDecode_pairwise_le _) (oddSquarePrimesIn_sorted A X X' _)
  unfold elimOddSquaresFrom oddSquarePrimesIn
  dsimp only
  set aStart := oddStart A
  set sqRoot := Nat.sqrt X'
  set bCut := max aStart (Nat.sqrt sqRoot)
  set smallHi := min bCut sqRoot
  set P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P_gaps
  have haStart_pos : 0 < aStart := oddStart_pos A
  have hP0_eq : gapDecode P_0 =
      (gapDecode P_gaps).filter (fun p => decide (0 ≤ p ∧ p < ceilDiv X' (aStart * aStart))) :=
    gapDecode_scanRangeGaps 0 _ P_gaps
  have hsmall_perm : (gapDecode ((dyadicBandStreamsAux aStart smallHi X X' P_0
      (Nat.log 2 (smallHi + 1) + 2)).foldl mergeTwoGapStreams [])).Perm
      ((oddRange aStart smallHi).flatMap (fun a => runFor a X X' (gapDecode P_gaps))) := by
    refine (foldl_mergeTwoGapStreams_perm [] _).trans ?_
    simp only [gapDecode, List.nil_append]
    by_cases hle : aStart ≤ smallHi
    · have hlt : smallHi < aStart * 2 ^ (Nat.log 2 (smallHi + 1) + 2) := by
        have h1 : smallHi + 1 < 2 ^ (Nat.log 2 (smallHi + 1) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (smallHi + 1)
        have h2 : 2 ^ (Nat.log 2 (smallHi + 1) + 1) ≤ 2 ^ (Nat.log 2 (smallHi + 1) + 2) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 1 * 2 ^ (Nat.log 2 (smallHi + 1) + 2) ≤ aStart * 2 ^ (Nat.log 2 (smallHi + 1) + 2) :=
          Nat.mul_le_mul_right _ haStart_pos
        omega
      exact dyadicBandStreamsAux_perm _ aStart smallHi X X' P_0 P_gaps haStart_pos hle hlt hP0_eq
    · have hcond : aStart = 0 ∨ smallHi < aStart := Or.inr (by omega)
      simp only [dyadicBandStreamsAux, hcond, ↓reduceIte, List.map_nil, List.flatten_nil]
      have hnil : oddRange aStart smallHi = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro a ha; rw [mem_oddRange] at ha; omega
      rw [hnil]; simp
  have hlarge_perm :
      (gapDecode (if sqRoot ≤ bCut then []
        else gapEncode (mergeSortNat ((gapDecode (scanRangeGaps 0 (ceilDiv X' (bCut * bCut)) P_0)).flatMap
          (largeMultsForPrime bCut X X'))))).Perm
      ((oddRange (bCut + 1) sqRoot).flatMap (fun a => runFor a X X' (gapDecode P_gaps))) := by
    by_cases hle : sqRoot ≤ bCut
    · simp only [hle, ↓reduceIte, gapDecode]
      have hnil : oddRange (bCut + 1) sqRoot = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro a ha; rw [mem_oddRange] at ha; omega
      rw [hnil]; simp
    · simp only [hle, ↓reduceIte]
      rw [gapDecode_gapEncode (mergeSortNat_sorted _)]
      refine (mergeSortNat_perm _).trans ?_
      set P_large := scanRangeGaps 0 (ceilDiv X' (bCut * bCut)) P_0
      have hPlarge_eq : gapDecode P_large =
          (gapDecode P_gaps).filter (fun p => decide (0 ≤ p ∧ p < ceilDiv X' (bCut * bCut))) := by
        rw [gapDecode_scanRangeGaps, hP0_eq, List.filter_filter]
        refine List.filter_congr fun p _ => ?_
        have hbCut_ge : aStart ≤ bCut := le_max_left _ _
        have hceil : ceilDiv X' (bCut * bCut) ≤ ceilDiv X' (aStart * aStart) :=
          ceilDiv_anti_right (Nat.mul_pos haStart_pos haStart_pos) (Nat.mul_le_mul hbCut_ge hbCut_ge)
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      let cell : ℕ → ℕ → List ℕ := fun p a =>
        if 0 < p ∧ X ≤ a * a * p ∧ a * a * p < X' then [a * a * p] else []
      have h_lhs_eq : (gapDecode P_large).flatMap (largeMultsForPrime bCut X X') =
          (gapDecode P_gaps).flatMap (fun p => (oddRange (bCut + 1) sqRoot).flatMap (cell p)) := by
        rw [hPlarge_eq]
        have hfilt_flat : ∀ (l : List ℕ),
            (l.filter (fun p => decide (0 ≤ p ∧ p < ceilDiv X' (bCut * bCut)))).flatMap
              (largeMultsForPrime bCut X X') =
            l.flatMap (fun p => (oddRange (bCut + 1) sqRoot).flatMap (cell p)) := by
          intro l
          induction l with
          | nil => rfl
          | cons p ps ih =>
            simp only [List.filter_cons, List.flatMap_cons]
            by_cases hpB : 0 ≤ p ∧ p < ceilDiv X' (bCut * bCut)
            · simp only [decide_eq_true hpB, ↓reduceIte, List.flatMap_cons, ih]
              congr 1
              unfold largeMultsForPrime
              by_cases hp0 : p = 0 ∨ X' = 0
              · simp only [hp0, ↓reduceIte]
                symm; rw [List.flatMap_eq_nil_iff]
                intro a _; dsimp only [cell]; split_ifs with h <;> [omega; rfl]
              · simp only [hp0, ↓reduceIte]
                push Not at hp0
                have hfilt_odd :
                    ((oddRange (bCut + 1) sqRoot).filter
                      (fun a => decide (0 < p ∧ X ≤ a * a * p ∧ a * a * p < X'))).map
                      (fun a => a * a * p) =
                    (oddRange (bCut + 1) sqRoot).flatMap (cell p) := by
                  clear ih
                  induction oddRange (bCut + 1) sqRoot with
                  | nil => rfl
                  | cons a as iha =>
                    simp only [List.filter_cons, List.flatMap_cons]
                    by_cases hc : 0 < p ∧ X ≤ a * a * p ∧ a * a * p < X'
                    · simp only [decide_eq_true hc, ↓reduceIte, List.map_cons, iha]
                      dsimp only [cell]; simp [hc]
                    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, iha]
                      dsimp only [cell]; simp [hc]
                rw [← hfilt_odd]
                congr 1
                have heq_range : oddRange (max (bCut + 1) (ceilSqrt (ceilDiv X p))) (Nat.sqrt ((X' - 1) / p)) =
                    (oddRange (bCut + 1) sqRoot).filter (fun a => decide (0 < p ∧ X ≤ a * a * p ∧ a * a * p < X')) := by
                  apply eq_of_perm_pairwise_le
                  · refine (List.perm_ext_iff_of_nodup (oddRange_nodup _ _)
                      ((oddRange_nodup _ _).filter _)).mpr fun a => ?_
                    simp only [mem_oddRange, List.mem_filter, decide_eq_true_eq]
                    have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0.1
                    have hlo_iff : ceilSqrt (ceilDiv X p) ≤ a ↔ X ≤ a * a * p := by
                      rw [ceilSqrt_le_iff, ceilDiv_le_iff hp_pos, Nat.mul_comm p (a * a)]
                    have hhi_iff : a ≤ Nat.sqrt ((X' - 1) / p) ↔ a * a * p < X' := by
                      rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hp_pos]; omega
                    have hhi_le_sq : Nat.sqrt ((X' - 1) / p) ≤ sqRoot :=
                      Nat.sqrt_le_sqrt (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
                    constructor
                    · intro ⟨hodd, h1, h2⟩
                      exact ⟨⟨hodd, le_trans (le_max_left _ _) h1, le_trans h2 hhi_le_sq⟩,
                        hp_pos, hlo_iff.mp (le_trans (le_max_right _ _) h1), hhi_iff.mp h2⟩
                    · intro ⟨⟨hodd, h1, _⟩, _, hX, hX'⟩
                      exact ⟨hodd, max_le h1 (hlo_iff.mpr hX), hhi_iff.mpr hX'⟩
                  · exact (oddRange_pairwise_lt _ _).imp le_of_lt
                  · exact ((oddRange_pairwise_lt _ _).imp le_of_lt).filter _
                exact heq_range
            · simp only [decide_eq_false hpB, Bool.false_eq_true, ↓reduceIte, ih]
              have hnil : (oddRange (bCut + 1) sqRoot).flatMap (cell p) = [] := by
                rw [List.flatMap_eq_nil_iff]
                intro a ha
                rw [mem_oddRange] at ha
                dsimp only [cell]
                split_ifs with hc
                · exfalso
                  have hbCut_pos : 0 < bCut := lt_of_lt_of_le haStart_pos (le_max_left _ _)
                  have hge : bCut * bCut ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
                  have hlt_X' : bCut * bCut * p < X' :=
                    lt_of_le_of_lt (Nat.mul_le_mul_right p hge) hc.2.2
                  have hlt_ceil : p < ceilDiv X' (bCut * bCut) :=
                    (lt_ceilDiv_iff (Nat.mul_pos hbCut_pos hbCut_pos)).mpr hlt_X'
                  exact hpB ⟨Nat.zero_le p, hlt_ceil⟩
                · rfl
              rw [hnil, List.nil_append]
        exact hfilt_flat (gapDecode P_gaps)
      have h_rhs_eq : (oddRange (bCut + 1) sqRoot).flatMap (fun a => runFor a X X' (gapDecode P_gaps)) =
          (oddRange (bCut + 1) sqRoot).flatMap (fun a => (gapDecode P_gaps).flatMap (fun p => cell p a)) := by
        refine List.flatMap_congr fun a _ => ?_
        unfold runFor
        have hsq : a ^ 2 = a * a := sq a
        simp only [hsq]
        induction gapDecode P_gaps with
        | nil => rfl
        | cons p ps ihp =>
          simp only [List.filter_cons, List.flatMap_cons]
          by_cases hc : 0 < p ∧ X ≤ a * a * p ∧ a * a * p < X'
          · simp only [decide_eq_true hc, ↓reduceIte, List.map_cons, ihp]
            dsimp only [cell]; simp [hc]
          · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, ihp]
            dsimp only [cell]; simp [hc]
      rw [h_lhs_eq, h_rhs_eq]
      exact flatMap_swap_perm (gapDecode P_gaps) (oddRange (bCut + 1) sqRoot) cell
  refine (gapDecode_mergeTwoGapStreams_perm _ _).trans ?_
  refine (hsmall_perm.append hlarge_perm).trans ?_
  rw [← List.flatMap_append]
  have hrange_eq : oddMultipliers A X' = oddRange aStart sqRoot := by
    unfold oddMultipliers
    apply eq_of_perm_pairwise_le
    · refine (List.perm_ext_iff_of_nodup (oddRange_nodup A sqRoot) (oddRange_nodup aStart sqRoot)).mpr fun a => ?_
      simp only [mem_oddRange]
      constructor
      · intro ⟨ho, h1, h2⟩; exact ⟨ho, oddStart_le_of_odd ho h1, h2⟩
      · intro ⟨ho, h1, h2⟩; exact ⟨ho, le_trans (oddStart_ge A) h1, h2⟩
    · exact (oddRange_pairwise_lt _ _).imp le_of_lt
    · exact (oddRange_pairwise_lt _ _).imp le_of_lt
  rw [hrange_eq]
  have hpart : (oddRange aStart smallHi ++ oddRange (bCut + 1) sqRoot).Perm (oddRange aStart sqRoot) := by
    by_cases hle : bCut ≤ sqRoot
    · have hmin : smallHi = bCut := min_eq_left hle
      rw [hmin]
      exact (oddRange_append_split (le_max_left _ _) hle).symm
    · have hmin : smallHi = sqRoot := min_eq_right (by omega)
      have hnil : oddRange (bCut + 1) sqRoot = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro a ha; rw [mem_oddRange] at ha; omega
      rw [hmin, hnil, List.append_nil]
  exact (hpart.flatMap (fun _ _ => List.Perm.refl _)).trans (mergeSortNat_perm _).symm

/-! ## Section 2: Amortized Borrow-Counter Two-Stream Gap Merger (`tmMergeTwoGapStreams`, Lemma 11) -/

/-! ### 2.1 Zero-Workspace Linear-Time Stack Reverser (`tmRevBoolList`) -/

private inductive RevBoolK | kIn | kOut deriving DecidableEq

private instance : Fintype RevBoolK where
  elems := {.kIn, .kOut}
  complete x := by cases x <;> simp

/-- Zero-workspace linear-time stack reverser `TM2Spec (fun a => (e a).reverse) e id`. -/
noncomputable def tmRevBoolList {α : Type} (e : α → List Bool) :
    TM2Spec (fun a => (e a).reverse) e _root_.id := by
  let sl : Slot (Option Bool) Bool :=
    ⟨fun x => x, fun _ y => y, fun _ _ => rfl, fun _ _ _ => rfl⟩
  let prog : Prog Unit (fun _ : RevBoolK => Bool) (Option Bool) :=
    transferMapStackProg RevBoolK.kIn RevBoolK.kOut _root_.id sl
  refine TM2Spec.of_stackProg
    (K := RevBoolK) (Γ := fun _ => Bool) (σ := Option Bool) (P := Unit)
    (fun a => (e a).reverse) e _root_.id
    .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => transferMapStackProg_noPush _ _ _ (by decide) _ _)
    (fun _ => transferMapStackProg_noPop _ _ _ (by decide) _ _)
    (fun a => 2 * (e a).length + 2) 0 (fun _ => 0) (fun a => ?_)
  let s0 : Store (fun _ : RevBoolK => Bool) (Option Bool) :=
    initStore RevBoolK.kIn none (((e a).reverse).map (Equiv.refl Bool))
  have hws0 : storeWorkSpace RevBoolK.kIn RevBoolK.kOut s0 = 0 := by
    unfold storeWorkSpace
    have hf : (Finset.univ.filter (fun k : RevBoolK => k ≠ RevBoolK.kIn ∧ k ≠ RevBoolK.kOut)) = ∅ := by
      ext k; cases k <;> simp
    rw [hf, Finset.sum_empty]
  have hr := transferMapStackProg_spec (k₀ := RevBoolK.kIn) (k₁ := RevBoolK.kOut) (body := fun _ => prog)
    RevBoolK.kIn RevBoolK.kOut (by decide) _root_.id sl s0
  have hl : (s0.stk RevBoolK.kIn).length = (e a).length := by simp [s0, initStore]
  simp only [or_true, ↓reduceIte, add_zero, hws0, hl] at hr
  refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
  funext k; cases k <;> simp [s0, initStore, Function.update]

lemma tmRevBoolList_timeOf {α : Type} (e : α → List Bool) (a : α) :
    (tmRevBoolList e).timeOf a = 2 * (e a).length + 4 := rfl

lemma tmRevBoolList_spaceOf {α : Type} (e : α → List Bool) (a : α) :
    (tmRevBoolList e).spaceOf a = 2 * (e a).length + 1 := by
  change 0 + 0 + 1 + (e a).reverse.length + (e a).length = _
  rw [List.length_reverse]; omega

/-! ### 2.2 Amortized Borrow-Counter Two-Stream Gap Merger (`tmMergeTwoGapStreams`) -/

private inductive MergeK
  | kIn | kS1 | kD | kRev | kDelta | kDSave | kDeltaSave | kOut
  deriving DecidableEq

private instance : Fintype MergeK where
  elems := {.kIn, .kS1, .kD, .kRev, .kDelta, .kDSave, .kDeltaSave, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def mergeΓ : MergeK → Type := fun _ => Bool

/-- Register `(slot, flag, borrow, underflow, aux, win)` for `mergeGapRevProg`. -/
private abbrev Mergeσ := Option Bool × Bool × Bool × Bool × Bool × Bool

private def mInitσ (w : Bool) : Mergeσ := (none, false, false, false, false, w)

private def mSl : Slot Mergeσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private def mkMStk (sIn sS1 sD sRev sDelta sDSave sDeltaSave sOut : List Bool) :
    ∀ k : MergeK, List (mergeΓ k)
  | .kIn => sIn
  | .kS1 => sS1
  | .kD => sD
  | .kRev => sRev
  | .kDelta => sDelta
  | .kDSave => sDSave
  | .kDeltaSave => sDeltaSave
  | .kOut => sOut

private lemma mWorkSpace (v : Mergeσ) (sIn sS1 sD sRev sDelta sDSave sDeltaSave sOut : List Bool) :
    storeWorkSpace MergeK.kIn MergeK.kOut
      (⟨v, mkMStk sIn sS1 sD sRev sDelta sDSave sDeltaSave sOut⟩ : Store mergeΓ Mergeσ) =
      sS1.length + sD.length + sRev.length + sDelta.length + sDSave.length + sDeltaSave.length := by
  have hfilt : (Finset.univ.filter (fun k : MergeK => k ≠ MergeK.kIn ∧ k ≠ MergeK.kOut)) =
      {.kS1, .kD, .kRev, .kDelta, .kDSave, .kDeltaSave} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [mkMStk]
  omega

/-- Pop one doubled-bit pair from `src` (`.kIn` or `.kS1`) into `.kRev`, preserving `win`. -/
private def mPopPairAct (src : MergeK) : Action mergeΓ Mergeσ :=
  .pop src (fun v o => (v.1, v.2.1, false, false, o.getD true, v.2.2.2.2.2))
    (.pop src (fun v o => (o, !v.2.2.2.2.1, false, false, v.2.2.2.2.1, v.2.2.2.2.2))
      (.branch (fun v => v.2.1)
        (.push .kRev (fun v => v.1.getD false)
          (.load (fun v => (none, true, false, false, false, v.2.2.2.2.2)) .done))
        (.load (fun v => mInitσ v.2.2.2.2.2) .done)))

private def mReadDoubledFrom (src : MergeK) : Prog Unit mergeΓ Mergeσ :=
  .seq (.act (.load (fun v => (none, true, false, false, false, v.2.2.2.2.2)) .done))
       (.loop (fun v => v.2.1) (.act (mPopPairAct src)))

/-- Emit `l` on `src` onto `.kOut` as `(doubleBits l ++ [true, false]).reverse`, preserving `v.2`. -/
private def mEmitRevFrom (src : MergeK) : Prog Unit mergeΓ Mergeσ :=
  .seq (.act (.pop src mSl.set .done))
    (.seq (.loop (fun v => v.1.isSome)
      (.act (.push .kOut (fun _ => false)
        (.push .kOut (fun v => v.1.getD false)
          (.pop src mSl.set .done)))))
      (.act (.push .kOut (fun _ => true)
        (.push .kOut (fun _ => false) .done))))

/-- Emit `l` on `.kD` onto `.kOut` as `(doubleBits l ++ [true, false]).reverse` AND push `l.reverse`
onto `.kDSave`, preserving `win`. -/
private def mEmitAndSaveD : Prog Unit mergeΓ Mergeσ :=
  .seq (.act (.pop .kD mSl.set .done))
    (.seq (.loop (fun v => v.1.isSome)
      (.act (.push .kOut (fun _ => false)
        (.push .kOut (fun v => v.1.getD false)
          (.push .kDSave (fun v => v.1.getD false)
            (.pop .kD mSl.set .done))))))
      (.act (.push .kOut (fun _ => true)
        (.push .kOut (fun _ => false)
          (.load (fun v => mInitσ v.2.2.2.2.2) .done)))))

/-- One step of Phase 1 (trial subtraction of `kDelta` from `kD`, preserving `win`). -/
private def mTrialStepAct : Action mergeΓ Mergeσ :=
  .pop .kDelta (fun v o => (v.1, v.2.1, v.2.2.1, v.2.2.2.1, o.getD false, v.2.2.2.2.2))
    (.push .kDeltaSave (fun v => v.2.2.2.2.1)
      (.pop .kD (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2))
        (.branch (fun v => v.1.isSome)
          (.push .kDSave (fun v => v.1.getD false)
            (.push .kRev (fun v => subDiff (v.1.getD false) v.2.2.2.2.1 v.2.2.1)
              (.load (fun v => (none, true, subBorrow (v.1.getD false) v.2.2.2.2.1 v.2.2.1, false, false, v.2.2.2.2.2))
                (.peek .kDelta (fun v o => (none, o.isSome, v.2.2.1, false, false, v.2.2.2.2.2)) .done))))
          (.load (fun v => (none, false, false, true, false, v.2.2.2.2.2)) .done))))

private def mTrialProg : Prog Unit mergeΓ Mergeσ :=
  .seq (.act (.peek .kDelta (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done))
    (.seq (.loop (fun v => v.2.1) (.act mTrialStepAct))
      (.act (.peek .kD (fun v o => (none, false, v.2.2.1, v.2.2.2.1 || (v.2.2.1 && o.isNone), false, v.2.2.2.2.2)) .done)))

private def mBorrowPropAct : Action mergeΓ Mergeσ :=
  .pop .kD (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2))
    (.push .kRev (fun v => !(v.1.getD true))
      (.load (fun v => (none, false, !(v.1.getD true), false, false, v.2.2.2.2.2)) .done))

private def mStripRevProg : Prog Unit mergeΓ Mergeσ :=
  .seq (.act (.peek .kRev (fun v o => (none, o == some false, false, false, false, v.2.2.2.2.2)) .done))
    (.loop (fun v => v.2.1)
      (.act (.pop .kRev (fun v _ => v)
        (.peek .kRev (fun v o => (none, o == some false, false, false, false, v.2.2.2.2.2)) .done))))

private def mRevSubAct : Action mergeΓ Mergeσ :=
  .pop .kDelta (fun v o => (v.1, v.2.1, v.2.2.1, v.2.2.2.1, o.getD false, v.2.2.2.2.2))
    (.pop .kD (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2))
      (.push .kRev (fun v => subDiff v.2.2.2.2.1 (v.1.getD false) v.2.2.1)
        (.load (fun v => (none, true, subBorrow v.2.2.2.2.1 (v.1.getD false) v.2.2.1, false, false, v.2.2.2.2.2))
          (.peek .kDelta (fun v o => (none, o.isSome, v.2.2.1, false, false, v.2.2.2.2.2)) .done))))

private def mRevSubProg : Prog Unit mergeΓ Mergeσ :=
  .seq (.act (.peek .kDelta (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done))
    (.loop (fun v => v.2.1) (.act mRevSubAct))

/-- Case 1 (`δ ≤ D`): emit `δ` onto `kOut`, clear `kDSave`, propagate borrow, strip MSB zeros if
`kD = []`, rewind `kRev → kD`, keep `win` unchanged. -/
private def mCase1Prog : Prog Unit mergeΓ Mergeσ :=
  .seq (transferMapStackProg MergeK.kDeltaSave MergeK.kDelta _root_.id mSl)
    (.seq (mEmitRevFrom MergeK.kDelta)
      (.seq (clearStackProg MergeK.kDSave mSl)
        (.seq (.loop (fun v => v.2.2.1) (.act mBorrowPropAct))
          (.seq (.act (.peek .kD (fun v o => (none, o.isNone, false, false, false, v.2.2.2.2.2)) .done))
            (.seq (.cond (fun v => v.2.1) mStripRevProg (.act .done))
              (.seq (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl)
                (.act (.load (fun v => mInitσ v.2.2.2.2.2) .done))))))))

/-- Case 2 (`δ > D`): clear `kRev`, restore `D`, emit `D` onto `kOut` while saving `D`, compute
`δ - D`, strip MSB zeros, rewind `kRev → kD`, and FLIP `win`! -/
private def mCase2Prog : Prog Unit mergeΓ Mergeσ :=
  .seq (clearStackProg MergeK.kRev mSl)
    (.seq (transferMapStackProg MergeK.kDSave MergeK.kD _root_.id mSl)
      (.seq mEmitAndSaveD
        (.seq (transferMapStackProg MergeK.kDSave MergeK.kD _root_.id mSl)
          (.seq (transferMapStackProg MergeK.kDeltaSave MergeK.kDelta _root_.id mSl)
            (.seq mRevSubProg
              (.seq mStripRevProg
                (.seq (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl)
                  (.act (.load (fun v => mInitσ (!v.2.2.2.2.2)) .done)))))))))

private def mOneStepProg : Prog Unit mergeΓ Mergeσ :=
  .seq mTrialProg (.cond (fun v => v.2.2.2.1) mCase2Prog mCase1Prog)

private def mPeekActiveProg : Prog Unit mergeΓ Mergeσ :=
  .cond (fun v => v.2.2.2.2.2)
    (.act (.peek .kIn (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done))
    (.act (.peek .kS1 (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done))

private def mMergeLoopProg : Prog Unit mergeΓ Mergeσ :=
  .seq mPeekActiveProg
    (.loop (fun v => v.2.1)
      (.seq (.cond (fun v => v.2.2.2.2.2) (mReadDoubledFrom .kIn) (mReadDoubledFrom .kS1))
        (.seq (transferMapStackProg MergeK.kRev MergeK.kDelta _root_.id mSl)
          (.seq mOneStepProg mPeekActiveProg))))

/-- Full `StackProg` for `tmMergeTwoGapStreamsRev` (Lemma 11). -/
private def mergeGapRevProg : Prog Unit mergeΓ Mergeσ :=
  -- 1. Unpack `s₁` from `kIn` (`pairBitEnc natListEnc natListEnc (s₁, s₂)`) onto `kS1`
  .seq (mReadDoubledFrom .kIn)
    (.seq (transferMapStackProg MergeK.kRev MergeK.kS1 _root_.id mSl)
      -- 2. Handle empty `s₁` or empty `s₂`, else initialize with `mOneStepProg` and loop
      (.seq (.act (.peek .kS1 (fun _ o => (none, o.isSome, false, false, false, false)) .done))
        (.cond (fun v => v.2.1)
          (.seq (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false, false, false)) .done))
            (.cond (fun v => v.2.1)
              -- Both nonempty: pop `x₀` into `kDelta`, `y₀` into `kD`, run `mOneStepProg`, loop, flush
              (.seq (mReadDoubledFrom .kS1)
                (.seq (transferMapStackProg MergeK.kRev MergeK.kDelta _root_.id mSl)
                  (.seq (mReadDoubledFrom .kIn)
                    (.seq (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl)
                      (.seq mOneStepProg
                        (.seq mMergeLoopProg
                          (.seq (mEmitRevFrom MergeK.kD)
                            (.seq (.cond (fun v => v.2.2.2.2.2)
                                (transferMapStackProg MergeK.kS1 MergeK.kOut _root_.id mSl)
                                (transferMapStackProg MergeK.kIn MergeK.kOut _root_.id mSl))
                              (.act (.load (fun _ => mInitσ false) .done))))))))))
              -- `s₂ = []`: emit `s₁` reversed onto `kOut`
              (.seq (transferMapStackProg MergeK.kS1 MergeK.kOut _root_.id mSl)
                (.act (.load (fun _ => mInitσ false) .done)))))
          -- `s₁ = []`: emit `s₂` reversed onto `kOut`
          (.seq (transferMapStackProg MergeK.kIn MergeK.kOut _root_.id mSl)
            (.act (.load (fun _ => mInitσ false) .done))))))

private lemma mReadDoubledFrom_noPush (src : MergeK) : (mReadDoubledFrom src).noPush .kIn :=
  ⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩

private lemma mReadDoubledFrom_noPop (src : MergeK) (h : src ≠ .kOut) :
    (mReadDoubledFrom src).noPop .kOut :=
  ⟨trivial, ⟨h, ⟨h, ⟨trivial, trivial⟩⟩⟩⟩

private lemma mEmitRevFrom_noPush (src : MergeK) : (mEmitRevFrom src).noPush .kIn :=
  ⟨trivial, ⟨⟨by decide, ⟨by decide, trivial⟩⟩, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩

private lemma mEmitRevFrom_noPop (src : MergeK) (h : src ≠ .kOut) :
    (mEmitRevFrom src).noPop .kOut :=
  ⟨⟨h, trivial⟩, ⟨⟨h, trivial⟩, trivial⟩⟩

private lemma mergeGapRevProg_noPush : mergeGapRevProg.noPush .kIn := by
  refine ⟨mReadDoubledFrom_noPush _,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨trivial,
    ⟨⟨trivial,
      ⟨⟨mReadDoubledFrom_noPush _,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨mReadDoubledFrom_noPush _,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨⟨⟨trivial, ⟨⟨by decide, ⟨⟨by decide, ⟨by decide, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩,
          ⟨⟨clearStackProg_noPush _ _ _,
            ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
            ⟨⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩,
            ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
            ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
            ⟨⟨trivial, ⟨by decide, trivial⟩⟩,
            ⟨⟨trivial, trivial⟩,
            ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩,
           ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
            ⟨mEmitRevFrom_noPush _,
            ⟨clearStackProg_noPush _ _ _,
            ⟨⟨by decide, trivial⟩,
            ⟨trivial,
            ⟨⟨⟨trivial, trivial⟩, trivial⟩,
            ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩,
        ⟨⟨⟨trivial, trivial⟩,
          ⟨⟨mReadDoubledFrom_noPush _, mReadDoubledFrom_noPush _⟩,
          ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
          ⟨⟨⟨trivial, ⟨⟨by decide, ⟨⟨by decide, ⟨by decide, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩,
            ⟨⟨clearStackProg_noPush _ _ _,
              ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
              ⟨⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩,
              ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
              ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
              ⟨⟨trivial, ⟨by decide, trivial⟩⟩,
              ⟨⟨trivial, trivial⟩,
              ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩,
             ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
              ⟨mEmitRevFrom_noPush _,
              ⟨clearStackProg_noPush _ _ _,
              ⟨⟨by decide, trivial⟩,
              ⟨trivial,
              ⟨⟨⟨trivial, trivial⟩, trivial⟩,
              ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩,
           ⟨trivial, trivial⟩⟩⟩⟩⟩,
        ⟨mEmitRevFrom_noPush _,
        ⟨⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
          transferMapStackProg_noPush _ _ _ (by decide) _ _⟩,
         trivial⟩⟩⟩⟩⟩⟩⟩⟩,
       ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩,
     ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩

private lemma mergeGapRevProg_noPop : mergeGapRevProg.noPop .kOut := by
  refine ⟨mReadDoubledFrom_noPop _ (by decide),
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨trivial,
    ⟨⟨trivial,
      ⟨⟨mReadDoubledFrom_noPop _ (by decide),
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨mReadDoubledFrom_noPop _ (by decide),
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨⟨⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩, trivial⟩⟩,
          ⟨⟨clearStackProg_noPop _ _ (by decide) _,
            ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
            ⟨⟨⟨by decide, trivial⟩, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
            ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
            ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
            ⟨⟨trivial, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
            ⟨⟨trivial, ⟨by decide, trivial⟩⟩,
            ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩,
           ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
            ⟨mEmitRevFrom_noPop _ (by decide),
            ⟨clearStackProg_noPop _ _ (by decide) _,
            ⟨⟨by decide, trivial⟩,
            ⟨trivial,
            ⟨⟨⟨trivial, ⟨by decide, trivial⟩⟩, trivial⟩,
            ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩,
        ⟨⟨⟨trivial, trivial⟩,
          ⟨⟨mReadDoubledFrom_noPop _ (by decide), mReadDoubledFrom_noPop _ (by decide)⟩,
          ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
          ⟨⟨⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩, trivial⟩⟩,
            ⟨⟨clearStackProg_noPop _ _ (by decide) _,
              ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
              ⟨⟨⟨by decide, trivial⟩, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
              ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
              ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
              ⟨⟨trivial, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
              ⟨⟨trivial, ⟨by decide, trivial⟩⟩,
              ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩,
             ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
              ⟨mEmitRevFrom_noPop _ (by decide),
              ⟨clearStackProg_noPop _ _ (by decide) _,
              ⟨⟨by decide, trivial⟩,
              ⟨trivial,
              ⟨⟨⟨trivial, ⟨by decide, trivial⟩⟩, trivial⟩,
              ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩,
           ⟨trivial, trivial⟩⟩⟩⟩⟩,
        ⟨mEmitRevFrom_noPop _ (by decide),
        ⟨⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
          transferMapStackProg_noPop _ _ _ (by decide) _ _⟩,
         trivial⟩⟩⟩⟩⟩⟩⟩⟩,
       ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩,
     ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩

/-! ### 2.3 Phase Specifications & Amortized Potential Proof for `tmMergeTwoGapStreams` -/

private lemma rev_doubleBits_append (l : List Bool) (acc : List Bool) :
    (doubleBits l ++ [true, false]).reverse ++ acc =
      false :: true :: (doubleBits l).reverse ++ acc := by
  simp [List.reverse_append]

private lemma mReadDoubledFrom_kIn_spec (body : Unit → Prog Unit mergeΓ Mergeσ)
    (v0 : Mergeσ) (l rest sS1 sD sDelta sDSave sDeltaSave sOut : List Bool) (B : ℕ)
    (hB : sS1.length + sD.length + l.length + sDelta.length + sDSave.length + sDeltaSave.length ≤ B) :
    RunsWithin MergeK.kIn MergeK.kOut body (mReadDoubledFrom .kIn)
      ⟨v0, mkMStk (doubleBits l ++ [true, false] ++ rest) sS1 sD [] sDelta sDSave sDeltaSave sOut⟩
      (2 * l.length + 4) 0 B
      ⟨mInitσ v0.2.2.2.2.2, mkMStk rest sS1 sD l.reverse sDelta sDSave sDeltaSave sOut⟩ := by
  let w := v0.2.2.2.2.2
  have hloop : ∀ (xs acc : List Bool),
      sS1.length + sD.length + (xs.length + acc.length) + sDelta.length + sDSave.length + sDeltaSave.length ≤ B →
      RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.1) (.act (mPopPairAct .kIn)))
        ⟨(none, true, false, false, false, w),
          mkMStk (doubleBits xs ++ [true, false] ++ rest) sS1 sD acc sDelta sDSave sDeltaSave sOut⟩
        (2 * xs.length + 3) 0 B
        ⟨mInitσ w, mkMStk rest sS1 sD (xs.reverse ++ acc) sDelta sDSave sDeltaSave sOut⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hB'
      let stIn : Store mergeΓ Mergeσ := ⟨(none, true, false, false, false, w),
        mkMStk ([true, false] ++ rest) sS1 sD acc sDelta sDSave sDeltaSave sOut⟩
      let stOut : Store mergeΓ Mergeσ := ⟨mInitσ w,
        mkMStk rest sS1 sD acc sDelta sDSave sDeltaSave sOut⟩
      have hstep : (mPopPairAct .kIn).run stIn = stOut := by
        dsimp only [mPopPairAct, Action.run, stIn]
        simp only [mkMStk, List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMStk, Function.update]
      have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act (mPopPairAct .kIn)) stIn 1 0 B stOut := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, mWorkSpace]; simp at hB' ⊢; omega)
      have r2 : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.1) (.act (mPopPairAct .kIn)))
          stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [mWorkSpace]; simp at hB' ⊢; omega)
      simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro acc hB'
      let stIn : Store mergeΓ Mergeσ := ⟨(none, true, false, false, false, w),
        mkMStk (false :: b :: (doubleBits bs ++ [true, false] ++ rest)) sS1 sD acc sDelta sDSave sDeltaSave sOut⟩
      let stNext : Store mergeΓ Mergeσ := ⟨(none, true, false, false, false, w),
        mkMStk (doubleBits bs ++ [true, false] ++ rest) sS1 sD (b :: acc) sDelta sDSave sDeltaSave sOut⟩
      have hstep : (mPopPairAct .kIn).run stIn = stNext := by
        dsimp only [mPopPairAct, Action.run, stIn]
        simp only [mkMStk, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMStk, Function.update]
      have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act (mPopPairAct .kIn)) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, mWorkSpace]; simp at hB' ⊢; omega)
      have rRest := ih (b :: acc) (by simp at hB' ⊢; omega)
      have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s0 : Store mergeΓ Mergeσ :=
    ⟨v0, mkMStk (doubleBits l ++ [true, false] ++ rest) sS1 sD [] sDelta sDSave sDeltaSave sOut⟩
  let s1 : Store mergeΓ Mergeσ :=
    ⟨(none, true, false, false, false, w),
      mkMStk (doubleBits l ++ [true, false] ++ rest) sS1 sD [] sDelta sDSave sDeltaSave sOut⟩
  have r0 : RunsWithin MergeK.kIn MergeK.kOut body
      (.act (.load (fun v => (none, true, false, false, false, v.2.2.2.2.2)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [mWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s0]; rw [mWorkSpace]; simp; omega)
  have rL := hloop l [] (by simp; omega)
  exact (r0.seq (by simpa [s1] using rL)).mono (by omega) (by simp) (by simp)

private lemma mReadDoubledFrom_kS1_spec (body : Unit → Prog Unit mergeΓ Mergeσ)
    (v0 : Mergeσ) (sIn l rest sD sDelta sDSave sDeltaSave sOut : List Bool) (B : ℕ)
    (hB : (2 * l.length + 2 + rest.length) + sD.length + sDelta.length + sDSave.length + sDeltaSave.length ≤ B) :
    RunsWithin MergeK.kIn MergeK.kOut body (mReadDoubledFrom .kS1)
      ⟨v0, mkMStk sIn (doubleBits l ++ [true, false] ++ rest) sD [] sDelta sDSave sDeltaSave sOut⟩
      (2 * l.length + 4) 0 B
      ⟨mInitσ v0.2.2.2.2.2, mkMStk sIn rest sD l.reverse sDelta sDSave sDeltaSave sOut⟩ := by
  let w := v0.2.2.2.2.2
  have hloop : ∀ (xs acc : List Bool),
      (2 * xs.length + 2 + rest.length) + sD.length + acc.length + sDelta.length + sDSave.length + sDeltaSave.length ≤ B →
      RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.1) (.act (mPopPairAct .kS1)))
        ⟨(none, true, false, false, false, w),
          mkMStk sIn (doubleBits xs ++ [true, false] ++ rest) sD acc sDelta sDSave sDeltaSave sOut⟩
        (2 * xs.length + 3) 0 B
        ⟨mInitσ w, mkMStk sIn rest sD (xs.reverse ++ acc) sDelta sDSave sDeltaSave sOut⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hB'
      let stIn : Store mergeΓ Mergeσ := ⟨(none, true, false, false, false, w),
        mkMStk sIn ([true, false] ++ rest) sD acc sDelta sDSave sDeltaSave sOut⟩
      let stOut : Store mergeΓ Mergeσ := ⟨mInitσ w,
        mkMStk sIn rest sD acc sDelta sDSave sDeltaSave sOut⟩
      have hstep : (mPopPairAct .kS1).run stIn = stOut := by
        dsimp only [mPopPairAct, Action.run, stIn]
        simp only [mkMStk, List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMStk, Function.update]
      have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act (mPopPairAct .kS1)) stIn 1 0 B stOut := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, mWorkSpace]; simp at hB' ⊢; omega)
      have r2 : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.1) (.act (mPopPairAct .kS1)))
          stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [mWorkSpace]; simp at hB' ⊢; omega)
      simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro acc hB'
      let stIn : Store mergeΓ Mergeσ := ⟨(none, true, false, false, false, w),
        mkMStk sIn (false :: b :: (doubleBits bs ++ [true, false] ++ rest)) sD acc sDelta sDSave sDeltaSave sOut⟩
      let stNext : Store mergeΓ Mergeσ := ⟨(none, true, false, false, false, w),
        mkMStk sIn (doubleBits bs ++ [true, false] ++ rest) sD (b :: acc) sDelta sDSave sDeltaSave sOut⟩
      have hstep : (mPopPairAct .kS1).run stIn = stNext := by
        dsimp only [mPopPairAct, Action.run, stIn]
        simp only [mkMStk, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMStk, Function.update]
      have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act (mPopPairAct .kS1)) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp [doubleBits_length] at hB' ⊢; omega)
          (by rw [hstep, mWorkSpace]; simp [doubleBits_length] at hB' ⊢; omega)
      have rRest := ih (b :: acc) (by simp at hB' ⊢; omega)
      have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s0 : Store mergeΓ Mergeσ :=
    ⟨v0, mkMStk sIn (doubleBits l ++ [true, false] ++ rest) sD [] sDelta sDSave sDeltaSave sOut⟩
  let s1 : Store mergeΓ Mergeσ :=
    ⟨(none, true, false, false, false, w),
      mkMStk sIn (doubleBits l ++ [true, false] ++ rest) sD [] sDelta sDSave sDeltaSave sOut⟩
  have r0 : RunsWithin MergeK.kIn MergeK.kOut body
      (.act (.load (fun v => (none, true, false, false, false, v.2.2.2.2.2)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [mWorkSpace]; simp [doubleBits_length]; omega)
      (by dsimp only [Action.run, s0]; rw [mWorkSpace]; simp [doubleBits_length]; omega)
  have rL := hloop l [] (by simp; omega)
  exact (r0.seq (by simpa [s1] using rL)).mono (by omega) (by simp) (by simp)

private lemma mEmitRevFrom_spec (body : Unit → Prog Unit mergeΓ Mergeσ)
    (src : MergeK) (hsrcOut : src ≠ .kOut)
    (st : Store mergeΓ Mergeσ) (B : ℕ) (hB : storeWorkSpace MergeK.kIn MergeK.kOut st ≤ B) :
    RunsWithin MergeK.kIn MergeK.kOut body (mEmitRevFrom src) st
      (2 * (st.stk src).length + 3) 0 B
      ⟨(none, st.var.2),
        Function.update (Function.update st.stk src []) .kOut
          ((doubleBits (st.stk src) ++ [true, false]).reverse ++ st.stk .kOut)⟩ := by
  let l := st.stk src
  let stepAct : Action mergeΓ Mergeσ :=
    .push .kOut (fun _ => false) (.push .kOut (fun v => v.1.getD false) (.pop src mSl.set .done))
  have hws_sub : ∀ (v : Mergeσ) (rem : List Bool) (out' : List Bool),
      rem.length ≤ l.length →
      storeWorkSpace MergeK.kIn MergeK.kOut
        ⟨v, Function.update (Function.update st.stk src rem) .kOut out'⟩ ≤ B := by
    intro v rem out' hrem
    let st1 : Store mergeΓ Mergeσ := ⟨v, Function.update st.stk src rem⟩
    have h1 : storeWorkSpace MergeK.kIn MergeK.kOut st1 ≤ storeWorkSpace MergeK.kIn MergeK.kOut st :=
      storeWorkSpace_update_of_le st v src rem hrem
    have h2 : storeWorkSpace MergeK.kIn MergeK.kOut ⟨v, Function.update st1.stk .kOut out'⟩ =
        storeWorkSpace MergeK.kIn MergeK.kOut st1 := storeWorkSpace_update_k1 st1 v out'
    change storeWorkSpace MergeK.kIn MergeK.kOut ⟨v, Function.update st1.stk .kOut out'⟩ ≤ B
    rw [h2]; omega
  have hloop : ∀ (xs : List Bool) (outAcc : List Bool),
      xs.length ≤ l.length →
      RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.1.isSome) (.act stepAct))
        ⟨(xs.head?, st.var.2), Function.update (Function.update st.stk src xs.tail) .kOut outAcc⟩
        (2 * xs.length + 1) 0 B
        ⟨(none, st.var.2), Function.update (Function.update st.stk src []) .kOut ((doubleBits xs).reverse ++ outAcc)⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro outAcc _
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (hws_sub _ [] outAcc (Nat.zero_le _))
    | cons b bs ih =>
      intro outAcc hlen
      let stIn : Store mergeΓ Mergeσ :=
        ⟨(some b, st.var.2), Function.update (Function.update st.stk src bs) .kOut outAcc⟩
      let stNext : Store mergeΓ Mergeσ :=
        ⟨(bs.head?, st.var.2), Function.update (Function.update st.stk src bs.tail) .kOut (b :: false :: outAcc)⟩
      have hrun : stepAct.run stIn = stNext := by
        dsimp only [stepAct, Action.run, stIn]
        rw [Function.update_of_ne hsrcOut, Function.update_of_ne hsrcOut, Function.update_of_ne hsrcOut,
          Function.update_self]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k
        by_cases hk1 : k = .kOut
        · subst hk1; simp [Function.update, Ne.symm hsrcOut]
        · by_cases hk2 : k = src
          · subst hk2; simp [Function.update, hsrcOut]
          · simp [Function.update, hk1, hk2]
      have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act stepAct) stIn 1 0 B stNext := by
        rw [← hrun]
        exact RunsWithin.act_le _ stIn (hws_sub _ bs outAcc (by simp at hlen; omega))
          (by rw [hrun]; exact hws_sub _ bs.tail _ (by simp at hlen ⊢; omega))
      have rRest := ih (b :: false :: outAcc) (by simp at hlen; omega)
      have happ : (doubleBits bs).reverse ++ (b :: false :: outAcc) =
          (doubleBits (b :: bs)).reverse ++ outAcc := by
        simp [doubleBits, List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [stIn] using (RunsWithin.loop_true (f := fun v => v.1.isSome) rfl r1 rRest).mono
        (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let st1 : Store mergeΓ Mergeσ :=
    ⟨(l.head?, st.var.2), Function.update (Function.update st.stk src l.tail) .kOut (st.stk .kOut)⟩
  have hst1 : (Action.pop src mSl.set .done).run st = st1 := by
    dsimp only [Action.run, mSl]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k
    by_cases hk : k = .kOut
    · subst hk; simp [Function.update, Ne.symm hsrcOut]
    · simp [Function.update, hk, l]
  have r0 : RunsWithin MergeK.kIn MergeK.kOut body (.act (.pop src mSl.set .done)) st 1 0 B st1 := by
    rw [← hst1]
    exact RunsWithin.act_le _ st hB (by rw [hst1]; exact hws_sub _ l.tail _ (by simp))
  have rL := hloop l (st.stk .kOut) le_rfl
  let st2 : Store mergeΓ Mergeσ :=
    ⟨(none, st.var.2), Function.update (Function.update st.stk src []) .kOut ((doubleBits l).reverse ++ st.stk .kOut)⟩
  let st3 : Store mergeΓ Mergeσ :=
    ⟨(none, st.var.2),
      Function.update (Function.update st.stk src []) .kOut
        ((doubleBits l ++ [true, false]).reverse ++ st.stk .kOut)⟩
  have hst3 : (Action.push MergeK.kOut (fun _ => true)
      (.push .kOut (fun _ => false) .done)).run st2 = st3 := by
    dsimp only [Action.run, st2, st3]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k
    by_cases hk : k = .kOut
    · subst hk; simp [Function.update]
    · simp [Function.update, hk]
  have rE : RunsWithin MergeK.kIn MergeK.kOut body
      (.act (.push .kOut (fun _ => true) (.push .kOut (fun _ => false) .done))) st2 1 0 B st3 := by
    rw [← hst3]
    exact RunsWithin.act_le _ st2 (hws_sub _ [] _ (Nat.zero_le _))
      (by rw [hst3]; exact hws_sub _ [] _ (Nat.zero_le _))
  exact (r0.seq (rL.seq rE)).mono (by dsimp only [l]; omega) (by simp) (by simp)

private lemma mEmitAndSaveD_spec (body : Unit → Prog Unit mergeΓ Mergeσ)
    (v0 : Mergeσ) (sIn sS1 l sRev sDelta sDeltaSave sOut : List Bool) (B : ℕ)
    (hB : sS1.length + l.length + sRev.length + sDelta.length + sDeltaSave.length ≤ B) :
    RunsWithin MergeK.kIn MergeK.kOut body mEmitAndSaveD
      ⟨v0, mkMStk sIn sS1 l sRev sDelta [] sDeltaSave sOut⟩
      (2 * l.length + 3) 0 B
      ⟨mInitσ v0.2.2.2.2.2,
        mkMStk sIn sS1 [] sRev sDelta l.reverse sDeltaSave
          ((doubleBits l ++ [true, false]).reverse ++ sOut)⟩ := by
  let stepAct : Action mergeΓ Mergeσ :=
    .push .kOut (fun _ => false)
      (.push .kOut (fun v => v.1.getD false)
        (.push .kDSave (fun v => v.1.getD false)
          (.pop .kD mSl.set .done)))
  have hloop : ∀ (xs accSave outAcc : List Bool),
      sS1.length + (xs.length + accSave.length) + sRev.length + sDelta.length + sDeltaSave.length ≤ B →
      RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.1.isSome) (.act stepAct))
        ⟨(xs.head?, v0.2), mkMStk sIn sS1 xs.tail sRev sDelta accSave sDeltaSave outAcc⟩
        (2 * xs.length + 1) 0 B
        ⟨(none, v0.2), mkMStk sIn sS1 [] sRev sDelta (xs.reverse ++ accSave) sDeltaSave
          ((doubleBits xs).reverse ++ outAcc)⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro accSave outAcc hB'
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [mWorkSpace]; simp at hB' ⊢; omega)
    | cons b bs ih =>
      intro accSave outAcc hB'
      let stIn : Store mergeΓ Mergeσ :=
        ⟨(some b, v0.2), mkMStk sIn sS1 bs sRev sDelta accSave sDeltaSave outAcc⟩
      let stNext : Store mergeΓ Mergeσ :=
        ⟨(bs.head?, v0.2), mkMStk sIn sS1 bs.tail sRev sDelta (b :: accSave) sDeltaSave (b :: false :: outAcc)⟩
      have hrun : stepAct.run stIn = stNext := by
        dsimp only [stepAct, Action.run, stIn, mSl]
        simp only [mkMStk, Option.getD_some,
          Function.update_of_ne (by decide : MergeK.kD ≠ MergeK.kDSave),
          Function.update_of_ne (by decide : MergeK.kD ≠ MergeK.kOut)]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMStk, Function.update]
      have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act stepAct) stIn 1 0 B stNext := by
        rw [← hrun]
        exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hrun, mWorkSpace]; simp at hB' ⊢; cases bs <;> simp at hB' ⊢ <;> omega)
      have rRest := ih (b :: accSave) (b :: false :: outAcc) (by simp at hB' ⊢; omega)
      have h1 : bs.reverse ++ (b :: accSave) = (b :: bs).reverse ++ accSave := by
        simp [List.reverse_cons, List.append_assoc]
      have h2 : (doubleBits bs).reverse ++ (b :: false :: outAcc) =
          (doubleBits (b :: bs)).reverse ++ outAcc := by
        simp [doubleBits, List.reverse_cons, List.append_assoc]
      rw [h1, h2] at rRest
      simpa [stIn] using (RunsWithin.loop_true (f := fun v => v.1.isSome) rfl r1 rRest).mono
        (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s0 : Store mergeΓ Mergeσ := ⟨v0, mkMStk sIn sS1 l sRev sDelta [] sDeltaSave sOut⟩
  let s1 : Store mergeΓ Mergeσ := ⟨(l.head?, v0.2), mkMStk sIn sS1 l.tail sRev sDelta [] sDeltaSave sOut⟩
  have hs1 : (Action.pop MergeK.kD mSl.set .done).run s0 = s1 := by
    dsimp only [Action.run, mSl, s0, s1]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkMStk, Function.update]
  have r0 : RunsWithin MergeK.kIn MergeK.kOut body (.act (.pop .kD mSl.set .done)) s0 1 0 B s1 := by
    rw [← hs1]
    exact RunsWithin.act_le _ s0 (by rw [mWorkSpace]; simp; omega)
      (by rw [hs1, mWorkSpace]; simp; cases l <;> simp at hB ⊢ <;> omega)
  have rL := hloop l [] sOut (by simp; omega)
  let s2 : Store mergeΓ Mergeσ :=
    ⟨(none, v0.2), mkMStk sIn sS1 [] sRev sDelta l.reverse sDeltaSave ((doubleBits l).reverse ++ sOut)⟩
  let s3 : Store mergeΓ Mergeσ :=
    ⟨mInitσ v0.2.2.2.2.2,
      mkMStk sIn sS1 [] sRev sDelta l.reverse sDeltaSave ((doubleBits l ++ [true, false]).reverse ++ sOut)⟩
  have hs3 : (Action.push MergeK.kOut (fun _ => true)
      (.push .kOut (fun _ => false) (.load (fun v => mInitσ v.2.2.2.2.2) .done))).run s2 = s3 := by
    dsimp only [Action.run, s2, s3]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkMStk, Function.update]
  have rE : RunsWithin MergeK.kIn MergeK.kOut body
      (.act (.push .kOut (fun _ => true)
        (.push .kOut (fun _ => false) (.load (fun v => mInitσ v.2.2.2.2.2) .done)))) s2 1 0 B s3 := by
    rw [← hs3]
    exact RunsWithin.act_le _ s2 (by rw [mWorkSpace]; simp; omega)
      (by rw [hs3, mWorkSpace]; simp; omega)
  have rL' : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.1.isSome) (.act stepAct))
      s1 (2 * l.length + 1) 0 B s2 := by simpa [s1, s2] using rL
  exact (r0.seq (rL'.seq rE)).mono (by omega) (by simp) (by simp)

private lemma mStripRev_spec (body : Unit → Prog Unit mergeΓ Mergeσ)
    (v0 : Mergeσ) (sIn sS1 sD sDelta sDSave sDeltaSave sOut : List Bool)
    (u : ℕ) (rest : List Bool) (hrest : rest.head? ≠ some false)
    (B : ℕ) (hB : sS1.length + sD.length + (u + rest.length) + sDelta.length + sDSave.length + sDeltaSave.length ≤ B) :
    RunsWithin MergeK.kIn MergeK.kOut body mStripRevProg
      ⟨v0, mkMStk sIn sS1 sD (List.replicate u false ++ rest) sDelta sDSave sDeltaSave sOut⟩
      (2 * u + 2) 0 B
      ⟨mInitσ v0.2.2.2.2.2, mkMStk sIn sS1 sD rest sDelta sDSave sDeltaSave sOut⟩ := by
  let w := v0.2.2.2.2.2
  have hrest_beq : (rest.head? == some false) = false := by
    cases h : rest.head? with
    | none => rfl
    | some b => cases b with | false => exact absurd h hrest | true => rfl
  let stepAct : Action mergeΓ Mergeσ :=
    .pop .kRev (fun v _ => v) (.peek .kRev (fun v o => (none, o == some false, false, false, false, v.2.2.2.2.2)) .done)
  have hloop : ∀ k : ℕ, k ≤ u →
      RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.1) (.act stepAct))
        ⟨(none, ((List.replicate k false ++ rest).head? == some false), false, false, false, w),
          mkMStk sIn sS1 sD (List.replicate k false ++ rest) sDelta sDSave sDeltaSave sOut⟩
        (2 * k + 1) 0 B
        ⟨mInitσ w, mkMStk sIn sS1 sD rest sDelta sDSave sDeltaSave sOut⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [hrest_beq, mInitσ] using
        (RunsWithin.loop_false (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
          (f := fun v => v.2.1) (p := .act stepAct)
          (s := ⟨mInitσ w, mkMStk sIn sS1 sD rest sDelta sDSave sDeltaSave sOut⟩) rfl).mono
          le_rfl le_rfl (by rw [mWorkSpace]; omega)
    | succ k ih =>
      intro hku
      let stIn : Store mergeΓ Mergeσ :=
        ⟨(none, true, false, false, false, w),
          mkMStk sIn sS1 sD (false :: (List.replicate k false ++ rest)) sDelta sDSave sDeltaSave sOut⟩
      let stNext : Store mergeΓ Mergeσ :=
        ⟨(none, ((List.replicate k false ++ rest).head? == some false), false, false, false, w),
          mkMStk sIn sS1 sD (List.replicate k false ++ rest) sDelta sDSave sDeltaSave sOut⟩
      have hstep : stepAct.run stIn = stNext := by
        dsimp only [stepAct, Action.run, stIn]
        simp only [mkMStk, List.tail_cons, Function.update_self]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [mkMStk, Function.update]
      have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act stepAct) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp; omega)
          (by rw [hstep, mWorkSpace]; simp; omega)
      simpa [List.replicate_succ, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 (ih (by omega))).mono
          (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s0 : Store mergeΓ Mergeσ :=
    ⟨v0, mkMStk sIn sS1 sD (List.replicate u false ++ rest) sDelta sDSave sDeltaSave sOut⟩
  let s1 : Store mergeΓ Mergeσ :=
    ⟨(none, ((List.replicate u false ++ rest).head? == some false), false, false, false, w),
      mkMStk sIn sS1 sD (List.replicate u false ++ rest) sDelta sDSave sDeltaSave sOut⟩
  have r0 : RunsWithin MergeK.kIn MergeK.kOut body
      (.act (.peek .kRev (fun v o => (none, o == some false, false, false, false, v.2.2.2.2.2)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [mWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s0]; rw [mWorkSpace]; simp; omega)
  exact (r0.seq (hloop u le_rfl)).mono (by omega) (by simp) (by simp)

private lemma mBorrowProp_spec (body : Unit → Prog Unit mergeΓ Mergeσ)
    (w : Bool) (sIn sS1 accRev tail sOut : List Bool) (k : ℕ) (B : ℕ)
    (hB : sS1.length + (k + 1 + tail.length) + accRev.length ≤ B) :
    RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.2.1) (.act mBorrowPropAct))
      ⟨(none, false, true, false, false, w),
        mkMStk sIn sS1 (List.replicate k false ++ (true :: tail)) accRev [] [] [] sOut⟩
      (2 * (k + 1) + 1) 0 B
      ⟨mInitσ w,
        mkMStk sIn sS1 tail (false :: List.replicate k true ++ accRev) [] [] [] sOut⟩ := by
  induction k generalizing accRev with
  | zero =>
    let stIn : Store mergeΓ Mergeσ :=
      ⟨(none, false, true, false, false, w), mkMStk sIn sS1 (true :: tail) accRev [] [] [] sOut⟩
    let stOut : Store mergeΓ Mergeσ :=
      ⟨mInitσ w, mkMStk sIn sS1 tail (false :: accRev) [] [] [] sOut⟩
    have hstep : mBorrowPropAct.run stIn = stOut := by
      dsimp only [mBorrowPropAct, Action.run, stIn]
      simp only [mkMStk, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_true]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; cases j <;> simp [mkMStk, Function.update]
    have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act mBorrowPropAct) stIn 1 0 B stOut := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp at hB ⊢; omega)
        (by rw [hstep, mWorkSpace]; simp at hB ⊢; omega)
    have r2 : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.2.1) (.act mBorrowPropAct)) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [mWorkSpace]; simp at hB ⊢; omega)
    simpa [stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono
      (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  | succ k ih =>
    let stIn : Store mergeΓ Mergeσ :=
      ⟨(none, false, true, false, false, w),
        mkMStk sIn sS1 (false :: (List.replicate k false ++ (true :: tail))) accRev [] [] [] sOut⟩
    let stNext : Store mergeΓ Mergeσ :=
      ⟨(none, false, true, false, false, w),
        mkMStk sIn sS1 (List.replicate k false ++ (true :: tail)) (true :: accRev) [] [] [] sOut⟩
    have hstep : mBorrowPropAct.run stIn = stNext := by
      dsimp only [mBorrowPropAct, Action.run, stIn]
      simp only [mkMStk, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; cases j <;> simp [mkMStk, Function.update]
    have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act mBorrowPropAct) stIn 1 0 B stNext := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp at hB ⊢; omega)
        (by rw [hstep, mWorkSpace]; simp at hB ⊢; omega)
    have rRest := ih (true :: accRev) (by simp at hB ⊢; omega)
    have happ : (false :: List.replicate k true) ++ (true :: accRev) =
        (false :: List.replicate (k + 1) true) ++ accRev := by
      simp [List.replicate_succ', List.append_assoc]
    rw [happ] at rRest
    simpa [List.replicate_succ, List.cons_append, stIn] using
      (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
        (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

private lemma mTrialLoop_ge (body : Unit → Prog Unit mergeΓ Mergeσ)
    (w : Bool) (sIn sS1 sOut : List Bool)
    (δ D_lo D_hi accRev accDSave accDeltaSave : List Bool) (b : Bool)
    (hlen : D_lo.length = δ.length) (B : ℕ)
    (hB : sS1.length + (D_lo.length + D_hi.length) + accRev.length + δ.length +
      accDSave.length + accDeltaSave.length + δ.length ≤ B) :
    ∃ (diff : List Bool) (b' : Bool),
      diff.length = δ.length ∧
      bitsVal D_lo + 2 ^ δ.length * (if b' then 1 else 0) =
        bitsVal δ + (if b then 1 else 0) + bitsVal diff ∧
      RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.1) (.act mTrialStepAct))
        ⟨(none, δ.head?.isSome, b, false, false, w),
          mkMStk sIn sS1 (D_lo ++ D_hi) accRev δ accDSave accDeltaSave sOut⟩
        (2 * δ.length + 1) 0 B
        ⟨(none, false, b', false, false, w),
          mkMStk sIn sS1 D_hi (diff.reverse ++ accRev) [] (D_lo.reverse ++ accDSave)
            (δ.reverse ++ accDeltaSave) sOut⟩ := by
  induction δ generalizing D_lo accRev accDSave accDeltaSave b with
  | nil =>
    cases D_lo with
    | nil =>
      refine ⟨[], b, rfl, by simp [bitsVal], ?_⟩
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [mWorkSpace]; simp at hB ⊢; omega)
    | cons _ _ => simp at hlen
  | cons bδ bs ih =>
    cases D_lo with
    | nil => simp at hlen
    | cons bd ds =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      let db := subDiff bd bδ b
      let b1 := subBorrow bd bδ b
      let stIn : Store mergeΓ Mergeσ :=
        ⟨(none, true, b, false, false, w),
          mkMStk sIn sS1 (bd :: (ds ++ D_hi)) accRev (bδ :: bs) accDSave accDeltaSave sOut⟩
      let stNext : Store mergeΓ Mergeσ :=
        ⟨(none, bs.head?.isSome, b1, false, false, w),
          mkMStk sIn sS1 (ds ++ D_hi) (db :: accRev) bs (bd :: accDSave) (bδ :: accDeltaSave) sOut⟩
      have hstep : mTrialStepAct.run stIn = stNext := by
        dsimp only [mTrialStepAct, Action.run, stIn]
        simp only [mkMStk, List.head?_cons, List.tail_cons, Option.getD_some,
          Function.update_self, Function.update_of_ne (by decide : MergeK.kDeltaSave ≠ MergeK.kDelta),
          Function.update_of_ne (by decide : MergeK.kD ≠ MergeK.kDeltaSave),
          Function.update_of_ne (by decide : MergeK.kD ≠ MergeK.kDelta),
          Function.update_of_ne (by decide : MergeK.kDelta ≠ MergeK.kRev),
          Function.update_of_ne (by decide : MergeK.kDelta ≠ MergeK.kDSave),
          Function.update_of_ne (by decide : MergeK.kDelta ≠ MergeK.kD),
          Function.update_of_ne (by decide : MergeK.kDelta ≠ MergeK.kDeltaSave),
          Option.isSome_some]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMStk, Function.update, db]
      have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act mTrialStepAct) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp at hB ⊢; omega)
          (by rw [hstep, mWorkSpace]; simp at hB ⊢; omega)
      rcases ih ds (db :: accRev) (bd :: accDSave) (bδ :: accDeltaSave) b1 hlen
          (by simp at hB ⊢; omega) with ⟨diff', b', hdiff_len, hval, rRest⟩
      refine ⟨db :: diff', b', by simp [hdiff_len], ?_, ?_⟩
      · have hbit := sub_bit_exact bd bδ b
        simp only [bitsVal, List.length_cons, pow_succ]
        dsimp only [db, b1] at hbit hval ⊢; linarith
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

private lemma mTrialLoop_lt (body : Unit → Prog Unit mergeΓ Mergeσ)
    (w : Bool) (sIn sS1 sOut : List Bool)
    (D δ_lo : List Bool) (bδ : Bool) (δ_hi accRev accDSave accDeltaSave : List Bool) (b : Bool)
    (hlen : δ_lo.length = D.length) (B : ℕ)
    (hB : sS1.length + D.length + accRev.length + (δ_lo.length + 1 + δ_hi.length) +
      accDSave.length + accDeltaSave.length + D.length ≤ B) :
    ∃ (diff : List Bool),
      diff.length = D.length ∧
      RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.1) (.act mTrialStepAct))
        ⟨(none, true, b, false, false, w),
          mkMStk sIn sS1 D accRev (δ_lo ++ (bδ :: δ_hi)) accDSave accDeltaSave sOut⟩
        (2 * D.length + 3) 0 B
        ⟨(none, false, false, true, false, w),
          mkMStk sIn sS1 [] (diff.reverse ++ accRev) δ_hi (D.reverse ++ accDSave)
            ((δ_lo ++ [bδ]).reverse ++ accDeltaSave) sOut⟩ := by
  induction D generalizing δ_lo accRev accDSave accDeltaSave b with
  | nil =>
    cases δ_lo with
    | nil =>
      let stIn : Store mergeΓ Mergeσ :=
        ⟨(none, true, b, false, false, w), mkMStk sIn sS1 [] accRev (bδ :: δ_hi) accDSave accDeltaSave sOut⟩
      let stOut : Store mergeΓ Mergeσ :=
        ⟨(none, false, false, true, false, w), mkMStk sIn sS1 [] accRev δ_hi accDSave (bδ :: accDeltaSave) sOut⟩
      have hstep : mTrialStepAct.run stIn = stOut := by
        dsimp only [mTrialStepAct, Action.run, stIn]
        simp only [mkMStk, List.head?_cons, List.tail_cons, Option.getD_some,
          Function.update_of_ne (by decide : MergeK.kD ≠ MergeK.kDeltaSave),
          Function.update_of_ne (by decide : MergeK.kD ≠ MergeK.kDelta),
          List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMStk, Function.update]
      have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act mTrialStepAct) stIn 1 0 B stOut := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp at hB ⊢; omega)
          (by rw [hstep, mWorkSpace]; simp at hB ⊢; omega)
      have r2 : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.1) (.act mTrialStepAct)) stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [mWorkSpace]; simp at hB ⊢; omega)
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
      let stIn : Store mergeΓ Mergeσ :=
        ⟨(none, true, b, false, false, w),
          mkMStk sIn sS1 (bd :: ds) accRev (bδ0 :: (bs ++ (bδ :: δ_hi))) accDSave accDeltaSave sOut⟩
      let stNext : Store mergeΓ Mergeσ :=
        ⟨(none, true, b1, false, false, w),
          mkMStk sIn sS1 ds (db :: accRev) (bs ++ (bδ :: δ_hi)) (bd :: accDSave) (bδ0 :: accDeltaSave) sOut⟩
      have hhead_ne : (bs ++ (bδ :: δ_hi)).head?.isSome = true := by cases bs <;> simp
      have hstep : mTrialStepAct.run stIn = stNext := by
        dsimp only [mTrialStepAct, Action.run, stIn]
        simp only [mkMStk, List.head?_cons, List.tail_cons, Option.getD_some,
          Function.update_of_ne (by decide : MergeK.kD ≠ MergeK.kDeltaSave),
          Function.update_of_ne (by decide : MergeK.kD ≠ MergeK.kDelta),
          Function.update_of_ne (by decide : MergeK.kDelta ≠ MergeK.kRev),
          Function.update_of_ne (by decide : MergeK.kDelta ≠ MergeK.kDSave),
          Function.update_of_ne (by decide : MergeK.kDelta ≠ MergeK.kD),
          Function.update_of_ne (by decide : MergeK.kDelta ≠ MergeK.kDeltaSave),
          Function.update_self, Option.isSome_some, hhead_ne]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMStk, Function.update, db]
      have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act mTrialStepAct) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp at hB ⊢; omega)
          (by rw [hstep, mWorkSpace]; simp at hB ⊢; omega)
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

private lemma mRevSubLoop_spec (body : Unit → Prog Unit mergeΓ Mergeσ)
    (w : Bool) (sIn sS1 sOut : List Bool)
    (δ D accRev : List Bool) (b : Bool) (hlen : D.length ≤ δ.length) (B : ℕ)
    (hB : sS1.length + D.length + accRev.length + δ.length ≤ B) :
    ∃ (diff : List Bool) (b' : Bool),
      diff.length = δ.length ∧
      bitsVal δ + 2 ^ δ.length * (if b' then 1 else 0) =
        bitsVal D + (if b then 1 else 0) + bitsVal diff ∧
      RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.1) (.act mRevSubAct))
        ⟨(none, δ.head?.isSome, b, false, false, w),
          mkMStk sIn sS1 D accRev δ [] [] sOut⟩
        (2 * δ.length + 1) 0 B
        ⟨(none, false, b', false, false, w),
          mkMStk sIn sS1 [] (diff.reverse ++ accRev) [] [] [] sOut⟩ := by
  induction δ generalizing D accRev b with
  | nil =>
    cases D with
    | nil =>
      refine ⟨[], b, rfl, by simp [bitsVal], ?_⟩
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [mWorkSpace]; simp at hB ⊢; omega)
    | cons _ _ => simp at hlen
  | cons bδ bs ih =>
    let bd := D.head?.getD false
    let dtail := D.tail
    let db := subDiff bδ bd b
    let b1 := subBorrow bδ bd b
    let stIn : Store mergeΓ Mergeσ :=
      ⟨(none, true, b, false, false, w), mkMStk sIn sS1 D accRev (bδ :: bs) [] [] sOut⟩
    let stNext : Store mergeΓ Mergeσ :=
      ⟨(none, bs.head?.isSome, b1, false, false, w), mkMStk sIn sS1 dtail (db :: accRev) bs [] [] sOut⟩
    have hstep : mRevSubAct.run stIn = stNext := by
      dsimp only [mRevSubAct, Action.run, stIn]
      simp only [mkMStk, List.head?_cons, List.tail_cons, Option.getD_some,
        Function.update_of_ne (by decide : MergeK.kD ≠ MergeK.kDelta),
        Function.update_of_ne (by decide : MergeK.kDelta ≠ MergeK.kRev),
        Function.update_of_ne (by decide : MergeK.kDelta ≠ MergeK.kD),
        Function.update_self]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [mkMStk, Function.update, bd, dtail, db]
    have hdtail_len : dtail.length ≤ bs.length := by
      cases D with | nil => simp [dtail] | cons _ _ => simp [dtail] at hlen ⊢; omega
    have r1 : RunsWithin MergeK.kIn MergeK.kOut body (.act mRevSubAct) stIn 1 0 B stNext := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn (by rw [mWorkSpace]; simp at hB ⊢; omega)
        (by rw [hstep, mWorkSpace]; simp at hB ⊢; cases D <;> simp [dtail] at hB ⊢ <;> omega)
    rcases ih dtail (db :: accRev) b1 hdtail_len
        (by cases D <;> simp [dtail] at hB ⊢ <;> omega) with ⟨diff', b', hdiff_len, hval, rRest⟩
    refine ⟨db :: diff', b', by simp [hdiff_len], ?_, ?_⟩
    · have hbit := sub_bit_exact bδ bd b
      have hDval : bitsVal D = (if bd then 1 else 0) + 2 * bitsVal dtail := by
        cases hD : D with | nil => simp [bd, dtail, hD, bitsVal] | cons _ _ => simp [bd, dtail, hD, bitsVal]
      simp only [bitsVal, List.length_cons, pow_succ]
      rw [hDval]; dsimp only [db, b1] at hbit hval ⊢; linarith
    · have hr1 : diff'.reverse ++ (db :: accRev) = (db :: diff').reverse ++ accRev := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hr1] at rRest
      simpa [stIn] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
        (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

/-- Emitted gap for one merge step: `δ` if `δ ≤ D`, else `D`. -/
private def mEmitVal (D δ : ℕ) : ℕ := if δ ≤ D then δ else D

/-- Next winning-stream flag for one merge step: `w` if `δ ≤ D`, else `!w`. -/
private def mNextWin (w : Bool) (D δ : ℕ) : Bool := if δ ≤ D then w else !w

/-- **Amortized Single Merge Step (`mOneStep_amortized`, Lemma 11):**
Executes `mOneStepProg` on `(D, δ)` with potential `borrowPot 28 D`, emitting `min D δ` onto `kOut`,
updating `D ↦ |D - δ|` and `win`, and certifying via `borrow_case1_nat` / `borrow_case2_nat`
(`PrimeMTM.amortized_borrow_case1_bound` & `amortized_borrow_case2_bound`) that:
`stepT + (4 * |δ| + 16) + borrowPot 28 D' ≤ borrowPot 28 D + 112 * (|δ| + 1)`! -/
private lemma mOneStep_amortized (body : Unit → Prog Unit mergeΓ Mergeσ)
    (w : Bool) (sIn sS1 sOut : List Bool) (D δ : ℕ) (B : ℕ)
    (hB : sS1.length + 3 * max (scNatEnc D).length (scNatEnc δ).length ≤ B) :
    ∃ stepT : ℕ,
      stepT + (4 * (scNatEnc δ).length + 16) + borrowPot 28 (borrowStep D δ).2 ≤
        borrowPot 28 D + 112 * ((scNatEnc δ).length + 1) ∧
      RunsWithin MergeK.kIn MergeK.kOut body mOneStepProg
        ⟨mInitσ w, mkMStk sIn sS1 (scNatEnc D) [] (scNatEnc δ) [] [] sOut⟩
        stepT 0 B
        ⟨mInitσ (mNextWin w D δ),
          mkMStk sIn sS1 (scNatEnc (borrowStep D δ).2) [] [] [] []
            ((doubleBits (scNatEnc (mEmitVal D δ)) ++ [true, false]).reverse ++ sOut)⟩ := by
  set lD := scNatEnc D
  set lδ := scNatEnc δ
  have hD_str : isStripped lD := isStripped_natEnc D
  have hδ_str : isStripped lδ := isStripped_natEnc δ
  have hD_val : bitsVal lD = D := bitsVal_natEnc D
  have hδ_val : bitsVal lδ = δ := bitsVal_natEnc δ
  -- Shared Case 2 runner once `kD = []`, `kDSave = lD.reverse`, `kDeltaSave.reverse ++ remDelta = lδ`
  have runCase2 : ∀ (v1 : Mergeσ) (revInit remDelta deltaSave : List Bool),
      v1.2.2.2.2.2 = w → D < δ → lD.length ≤ lδ.length →
      revInit.length ≤ lδ.length →
      deltaSave.reverse ++ remDelta = lδ →
      RunsWithin MergeK.kIn MergeK.kOut body mCase2Prog
        ⟨v1, mkMStk sIn sS1 [] revInit remDelta lD.reverse deltaSave sOut⟩
        (16 * lδ.length + 22) 0 B
        ⟨mInitσ (!w),
          mkMStk sIn sS1 (scNatEnc (δ - D)) [] [] [] []
            ((doubleBits lD ++ [true, false]).reverse ++ sOut)⟩ := by
    intro v1 revInit remDelta deltaSave hvw hlt hDlen hrev hdsplit
    have hdlens : deltaSave.length + remDelta.length = lδ.length := by
      have := congrArg List.length hdsplit; simp at this; omega
    let c0 : Store mergeΓ Mergeσ := ⟨v1, mkMStk sIn sS1 [] revInit remDelta lD.reverse deltaSave sOut⟩
    let c1 : Store mergeΓ Mergeσ := ⟨(none, v1.2), mkMStk sIn sS1 [] [] remDelta lD.reverse deltaSave sOut⟩
    have r1 : RunsWithin MergeK.kIn MergeK.kOut body (clearStackProg MergeK.kRev mSl) c0 (2 * revInit.length + 2) 0 B c1 := by
      have hr := clearStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body) MergeK.kRev mSl c0
      have hws : storeWorkSpace MergeK.kIn MergeK.kOut c0 ≤ B := by rw [mWorkSpace]; simp; omega
      have hl : (c0.stk MergeK.kRev).length = revInit.length := rfl
      rw [hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [c0, mkMStk, Function.update]
    let c2 : Store mergeΓ Mergeσ := ⟨(none, v1.2), mkMStk sIn sS1 lD [] remDelta [] deltaSave sOut⟩
    have r2 : RunsWithin MergeK.kIn MergeK.kOut body
        (transferMapStackProg MergeK.kDSave MergeK.kD _root_.id mSl) c1 (2 * lD.length + 2) 0 B c2 := by
      have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
        MergeK.kDSave MergeK.kD (by decide) _root_.id mSl c1
      have hcond : (MergeK.kDSave ≠ MergeK.kIn ∧ MergeK.kDSave ≠ MergeK.kOut) ∨
          MergeK.kD = MergeK.kIn ∨ MergeK.kD = MergeK.kOut := .inl (by decide)
      have hws : storeWorkSpace MergeK.kIn MergeK.kOut c1 ≤ B := by rw [mWorkSpace]; simp; omega
      have hl : (c1.stk MergeK.kDSave).length = lD.length := by simp [c1, mkMStk]
      simp only [hcond, ↓reduceIte, add_zero, hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [c1, mkMStk, Function.update]
    let c3 : Store mergeΓ Mergeσ :=
      ⟨mInitσ w, mkMStk sIn sS1 [] [] remDelta lD.reverse deltaSave
        ((doubleBits lD ++ [true, false]).reverse ++ sOut)⟩
    have r3 : RunsWithin MergeK.kIn MergeK.kOut body mEmitAndSaveD c2 (2 * lD.length + 3) 0 B c3 := by
      have hr := mEmitAndSaveD_spec body (none, v1.2) sIn sS1 lD [] remDelta deltaSave sOut B (by simp; omega)
      simpa [c2, c3, hvw] using hr
    let c4 : Store mergeΓ Mergeσ :=
      ⟨mInitσ w, mkMStk sIn sS1 lD [] remDelta [] deltaSave
        ((doubleBits lD ++ [true, false]).reverse ++ sOut)⟩
    have r4 : RunsWithin MergeK.kIn MergeK.kOut body
        (transferMapStackProg MergeK.kDSave MergeK.kD _root_.id mSl) c3 (2 * lD.length + 2) 0 B c4 := by
      have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
        MergeK.kDSave MergeK.kD (by decide) _root_.id mSl c3
      have hcond : (MergeK.kDSave ≠ MergeK.kIn ∧ MergeK.kDSave ≠ MergeK.kOut) ∨
          MergeK.kD = MergeK.kIn ∨ MergeK.kD = MergeK.kOut := .inl (by decide)
      have hws : storeWorkSpace MergeK.kIn MergeK.kOut c3 ≤ B := by rw [mWorkSpace]; simp; omega
      have hl : (c3.stk MergeK.kDSave).length = lD.length := by simp [c3, mkMStk]
      simp only [hcond, ↓reduceIte, add_zero, hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [c3, mkMStk, Function.update]
    let c5 : Store mergeΓ Mergeσ :=
      ⟨mInitσ w, mkMStk sIn sS1 lD [] lδ [] []
        ((doubleBits lD ++ [true, false]).reverse ++ sOut)⟩
    have r5 : RunsWithin MergeK.kIn MergeK.kOut body
        (transferMapStackProg MergeK.kDeltaSave MergeK.kDelta _root_.id mSl) c4 (2 * deltaSave.length + 2) 0 B c5 := by
      have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
        MergeK.kDeltaSave MergeK.kDelta (by decide) _root_.id mSl c4
      have hcond : (MergeK.kDeltaSave ≠ MergeK.kIn ∧ MergeK.kDeltaSave ≠ MergeK.kOut) ∨
          MergeK.kDelta = MergeK.kIn ∨ MergeK.kDelta = MergeK.kOut := .inl (by decide)
      have hws : storeWorkSpace MergeK.kIn MergeK.kOut c4 ≤ B := by rw [mWorkSpace]; simp; omega
      have hl : (c4.stk MergeK.kDeltaSave).length = deltaSave.length := rfl
      simp only [hcond, ↓reduceIte, add_zero, hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [c4, mkMStk, Function.update, hdsplit]
    -- `mRevSubProg`
    let c5' : Store mergeΓ Mergeσ :=
      ⟨(none, lδ.head?.isSome, false, false, false, w),
        mkMStk sIn sS1 lD [] lδ [] [] ((doubleBits lD ++ [true, false]).reverse ++ sOut)⟩
    have r6a : RunsWithin MergeK.kIn MergeK.kOut body
        (.act (.peek .kDelta (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done))
        c5 1 0 B c5' :=
      RunsWithin.act_le _ c5 (by rw [mWorkSpace]; simp; omega)
        (by dsimp only [Action.run, c5]; rw [mWorkSpace]; simp; omega)
    rcases mRevSubLoop_spec body w sIn sS1 ((doubleBits lD ++ [true, false]).reverse ++ sOut)
        lδ lD [] false hDlen B (by simp; omega) with ⟨diff, b', hdiff_len, hdiff_val, r6b⟩
    simp only [List.append_nil, Bool.false_eq_true, ↓reduceIte, add_zero] at r6b hdiff_val
    have hb'_false : b' = false := by
      cases hb' : b' with
      | false => rfl
      | true =>
        rw [hb'] at hdiff_val; simp only [↓reduceIte, mul_one] at hdiff_val
        have hDlt : D < 2 ^ lδ.length := lt_trans hlt (hδ_val ▸ bitsVal_lt_two_pow lδ)
        have hdiff_lt : bitsVal diff < 2 ^ lδ.length := hdiff_len ▸ bitsVal_lt_two_pow diff
        omega
    subst hb'_false
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, hδ_val, hD_val] at hdiff_val
    have hdiff_eq : bitsVal diff = δ - D := by omega
    -- `mStripRevProg`
    rcases stripRev_length_add diff.reverse with ⟨u, hu⟩
    have hstrip_eq : (stripRev diff.reverse).reverse = scNatEnc (δ - D) := by
      have h1 := stripRev_reverse_eq_natEnc diff.reverse
      simpa [hdiff_eq] using h1
    have hstrip_head : (stripRev diff.reverse).head? ≠ some false := by
      cases h : stripRev diff.reverse with
      | nil => simp
      | cons b bs =>
        cases b with
        | false =>
          have hs := isStripped_stripRev diff.reverse
          rw [h] at hs; simp [isStripped] at hs
        | true => simp
    have hu_len : u + (stripRev diff.reverse).length = lδ.length := by
      have := congrArg List.length hu; simp [hdiff_len] at this; omega
    let c6 : Store mergeΓ Mergeσ :=
      ⟨(none, false, false, false, false, w),
        mkMStk sIn sS1 [] diff.reverse [] [] [] ((doubleBits lD ++ [true, false]).reverse ++ sOut)⟩
    let c7 : Store mergeΓ Mergeσ :=
      ⟨mInitσ w,
        mkMStk sIn sS1 [] (stripRev diff.reverse) [] [] [] ((doubleBits lD ++ [true, false]).reverse ++ sOut)⟩
    have r7 : RunsWithin MergeK.kIn MergeK.kOut body mStripRevProg c6 (2 * u + 2) 0 B c7 := by
      have hr := mStripRev_spec body (none, false, false, false, false, w) sIn sS1 [] [] [] []
        ((doubleBits lD ++ [true, false]).reverse ++ sOut) u (stripRev diff.reverse) hstrip_head B (by simp; omega)
      simpa [c6, c7, ← hu] using hr
    let c8 : Store mergeΓ Mergeσ :=
      ⟨mInitσ w,
        mkMStk sIn sS1 (scNatEnc (δ - D)) [] [] [] [] ((doubleBits lD ++ [true, false]).reverse ++ sOut)⟩
    have r8 : RunsWithin MergeK.kIn MergeK.kOut body
        (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl) c7
        (2 * (stripRev diff.reverse).length + 2) 0 B c8 := by
      have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
        MergeK.kRev MergeK.kD (by decide) _root_.id mSl c7
      have hcond : (MergeK.kRev ≠ MergeK.kIn ∧ MergeK.kRev ≠ MergeK.kOut) ∨
          MergeK.kD = MergeK.kIn ∨ MergeK.kD = MergeK.kOut := .inl (by decide)
      have hws : storeWorkSpace MergeK.kIn MergeK.kOut c7 ≤ B := by rw [mWorkSpace]; simp; omega
      have hl : (c7.stk MergeK.kRev).length = (stripRev diff.reverse).length := rfl
      simp only [hcond, ↓reduceIte, add_zero, hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [c7, mkMStk, Function.update, hstrip_eq]
    let c9 : Store mergeΓ Mergeσ :=
      ⟨mInitσ (!w),
        mkMStk sIn sS1 (scNatEnc (δ - D)) [] [] [] [] ((doubleBits lD ++ [true, false]).reverse ++ sOut)⟩
    have hsub_len : (scNatEnc (δ - D)).length ≤ lδ.length := scNatEnc_length_mono (Nat.sub_le δ D)
    have r9 : RunsWithin MergeK.kIn MergeK.kOut body
        (.act (.load (fun v => mInitσ (!v.2.2.2.2.2)) .done)) c8 1 0 B c9 :=
      RunsWithin.act_le _ c8 (by rw [mWorkSpace]; simp; omega)
        (by dsimp only [Action.run, c8]; rw [mWorkSpace]; simp; omega)
    have rAll := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq ((r6a.seq r6b).seq (r7.seq (r8.seq r9)))))))
    exact rAll.mono (by omega) (by simp) (by simp)
  by_cases hlen : lδ.length ≤ lD.length
  · set D_lo := lD.take lδ.length
    set D_hi := lD.drop lδ.length
    have hD_split : lD = D_lo ++ D_hi := (List.take_append_drop lδ.length lD).symm
    have hDlo_len : D_lo.length = lδ.length := by simp [D_lo, hlen]
    have hDhi_len : D_lo.length + D_hi.length = lD.length := by
      have := congrArg List.length hD_split; rw [List.length_append] at this; omega
    let s0 : Store mergeΓ Mergeσ := ⟨mInitσ w, mkMStk sIn sS1 lD [] lδ [] [] sOut⟩
    let s1 : Store mergeΓ Mergeσ :=
      ⟨(none, lδ.head?.isSome, false, false, false, w), mkMStk sIn sS1 (D_lo ++ D_hi) [] lδ [] [] sOut⟩
    have rP1a : RunsWithin MergeK.kIn MergeK.kOut body
        (.act (.peek .kDelta (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done)) s0 1 0 B s1 := by
      have hrun : (Action.peek MergeK.kDelta (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done).run s0 = s1 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [s0, mkMStk, hD_split]
      rw [← hrun]
      exact RunsWithin.act_le _ s0 (by rw [mWorkSpace]; simp; omega) (by rw [hrun, mWorkSpace]; simp; omega)
    rcases mTrialLoop_ge body w sIn sS1 sOut lδ D_lo D_hi [] [] [] false hDlo_len B
        (by simp; omega) with ⟨diff, b1, hdiff_len, hdiff_val, rP1b⟩
    simp only [List.append_nil] at rP1b
    let uf : Bool := b1 && D_hi.head?.isNone
    let s2 : Store mergeΓ Mergeσ :=
      ⟨(none, false, b1, false, false, w), mkMStk sIn sS1 D_hi diff.reverse [] D_lo.reverse lδ.reverse sOut⟩
    let s3 : Store mergeΓ Mergeσ :=
      ⟨(none, false, b1, uf, false, w), mkMStk sIn sS1 D_hi diff.reverse [] D_lo.reverse lδ.reverse sOut⟩
    have rP1c : RunsWithin MergeK.kIn MergeK.kOut body
        (.act (.peek .kD (fun v o => (none, false, v.2.2.1, v.2.2.2.1 || (v.2.2.1 && o.isNone), false, v.2.2.2.2.2)) .done))
        s2 1 0 B s3 := by
      have hrun : (Action.peek MergeK.kD
          (fun v o => (none, false, v.2.2.1, v.2.2.2.1 || (v.2.2.1 && o.isNone), false, v.2.2.2.2.2)) .done).run s2 = s3 := by
        simp [Action.run, s2, s3, mkMStk, uf]
      rw [← hrun]
      exact RunsWithin.act_le _ s2 (by rw [mWorkSpace]; simp [hdiff_len]; omega)
        (by rw [hrun, mWorkSpace]; simp [hdiff_len]; omega)
    have rTrial : RunsWithin MergeK.kIn MergeK.kOut body mTrialProg s0 (2 * lδ.length + 3) 0 B s3 :=
      (rP1a.seq (rP1b.seq rP1c)).mono (by omega) (by simp) (by simp)
    cases huf : uf with
    | false =>
      -- CASE 1: `δ ≤ D`
      have hδleD : δ ≤ D := by
        have hDval_split : D = bitsVal D_lo + 2 ^ lδ.length * bitsVal D_hi := by
          rw [← hD_val, hD_split, bitsVal_append, hDlo_len]
        cases hb1 : b1 with
        | false =>
          simp only [hb1, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hdiff_val; omega
        | true =>
          have hDhi_ne : D_hi ≠ [] := by intro hnil; simp [uf, hb1, hnil] at huf
          have hDhi_pos : 0 < bitsVal D_hi :=
            bitsVal_pos_of_isStripped (isStripped_drop lD lδ.length hD_str) hDhi_ne
          have hδlt : δ < 2 ^ lδ.length := hδ_val ▸ bitsVal_lt_two_pow lδ
          have : 2 ^ lδ.length ≤ 2 ^ lδ.length * bitsVal D_hi := Nat.le_mul_of_pos_right _ hDhi_pos
          omega
      have hstep_eq : borrowStep D δ = (true, D - δ) := by simp [borrowStep, hδleD]
      have hemit_eq : mEmitVal D δ = δ := by simp [mEmitVal, hδleD]
      have hwin_eq : mNextWin w D δ = w := by simp [mNextWin, hδleD]
      -- Move `kDeltaSave → kDelta`
      let s4 : Store mergeΓ Mergeσ :=
        ⟨(none, false, b1, false, false, w), mkMStk sIn sS1 D_hi diff.reverse lδ D_lo.reverse [] sOut⟩
      have rc1 : RunsWithin MergeK.kIn MergeK.kOut body
          (transferMapStackProg MergeK.kDeltaSave MergeK.kDelta _root_.id mSl) s3 (2 * lδ.length + 2) 0 B s4 := by
        have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
          MergeK.kDeltaSave MergeK.kDelta (by decide) _root_.id mSl s3
        have hcond : (MergeK.kDeltaSave ≠ MergeK.kIn ∧ MergeK.kDeltaSave ≠ MergeK.kOut) ∨
            MergeK.kDelta = MergeK.kIn ∨ MergeK.kDelta = MergeK.kOut := .inl (by decide)
        have hws : storeWorkSpace MergeK.kIn MergeK.kOut s3 ≤ B := by rw [mWorkSpace]; simp [hdiff_len]; omega
        have hl : (s3.stk MergeK.kDeltaSave).length = lδ.length := by simp [s3, mkMStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨by simp [s3, mSl, huf], ?_⟩)
        funext k; cases k <;> simp [s3, mkMStk, Function.update]
      -- Emit `kDelta` (`δ`) onto `kOut`, preserving `b1` (`borrow`) and `w` (`win`)
      let sOut1 := (doubleBits lδ ++ [true, false]).reverse ++ sOut
      let s5 : Store mergeΓ Mergeσ :=
        ⟨(none, false, b1, false, false, w), mkMStk sIn sS1 D_hi diff.reverse [] D_lo.reverse [] sOut1⟩
      have rc2 : RunsWithin MergeK.kIn MergeK.kOut body (mEmitRevFrom MergeK.kDelta) s4 (2 * lδ.length + 3) 0 B s5 := by
        have hr := mEmitRevFrom_spec body MergeK.kDelta (by decide) s4 B
          (by rw [mWorkSpace]; simp [hdiff_len]; omega)
        have hl : (s4.stk MergeK.kDelta).length = lδ.length := rfl
        rw [hl] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s4, sOut1, mkMStk, Function.update]
      -- Clear `kDSave`
      let s6 : Store mergeΓ Mergeσ :=
        ⟨(none, false, b1, false, false, w), mkMStk sIn sS1 D_hi diff.reverse [] [] [] sOut1⟩
      have rc3 : RunsWithin MergeK.kIn MergeK.kOut body (clearStackProg MergeK.kDSave mSl) s5 (2 * lδ.length + 2) 0 B s6 := by
        have hr := clearStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
          MergeK.kDSave mSl s5
        have hl : (s5.stk MergeK.kDSave).length = lδ.length := by simp [s5, mkMStk, hDlo_len]
        have hws : storeWorkSpace MergeK.kIn MergeK.kOut s5 ≤ B := by rw [mWorkSpace]; simp [hdiff_len]; omega
        rw [hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s5, mkMStk, Function.update]
      -- Borrow propagation + conditional MSB strip + rewind `kRev → kD`
      -- Split on `b1` (borrow out of lowest `|δ|` bits)
      cases hb1 : b1 with
      | false =>
        -- `t = 0`: no borrow propagation!
        have rProp : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.2.1) (.act mBorrowPropAct))
            s6 1 0 B ⟨mInitσ w, mkMStk sIn sS1 D_hi diff.reverse [] [] [] sOut1⟩ := by
          simpa [s6, hb1, mInitσ] using
            (RunsWithin.loop_false (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
              (f := fun v => v.2.2.1) (p := .act mBorrowPropAct)
              (s := ⟨mInitσ w, mkMStk sIn sS1 D_hi diff.reverse [] [] [] sOut1⟩) rfl).mono
              le_rfl le_rfl (by rw [mWorkSpace]; simp [hdiff_len]; omega)
        have hDval_split : D = bitsVal D_lo + 2 ^ lδ.length * bitsVal D_hi := by
          rw [← hD_val, hD_split, bitsVal_append, hDlo_len]
        rw [hb1] at hdiff_val; simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, hδ_val] at hdiff_val
        have hdiff_tail_val : bitsVal (diff ++ D_hi) = D - δ := by
          rw [bitsVal_append, hdiff_len]; omega
        cases hDhi : D_hi with
        | nil =>
          -- `kD = []`: strip MSB zeros from `diff.reverse`
          rcases stripRev_length_add diff.reverse with ⟨u, hu⟩
          have hstrip_eq : (stripRev diff.reverse).reverse = scNatEnc (D - δ) := by
            have h1 := stripRev_reverse_eq_natEnc diff.reverse
            rw [hDhi, List.append_nil] at hdiff_tail_val
            simpa [hdiff_tail_val] using h1
          have hstrip_head : (stripRev diff.reverse).head? ≠ some false := by
            cases h : stripRev diff.reverse with
            | nil => simp
            | cons b _ =>
              cases b with
              | false => have hs := isStripped_stripRev diff.reverse; rw [h] at hs; simp [isStripped] at hs
              | true => simp
          have hu_len : u + (stripRev diff.reverse).length = lδ.length := by
            have := congrArg List.length hu; simp [hdiff_len] at this; omega
          let s7 : Store mergeΓ Mergeσ :=
            ⟨(none, true, false, false, false, w), mkMStk sIn sS1 [] diff.reverse [] [] [] sOut1⟩
          have rPk : RunsWithin MergeK.kIn MergeK.kOut body
              (.act (.peek .kD (fun v o => (none, o.isNone, false, false, false, v.2.2.2.2.2)) .done))
              ⟨mInitσ w, mkMStk sIn sS1 [] diff.reverse [] [] [] sOut1⟩ 1 0 B s7 :=
            RunsWithin.act_le _ _ (by rw [mWorkSpace]; simp [hdiff_len]; omega)
              (by dsimp only [Action.run]; rw [mWorkSpace]; simp [hdiff_len]; omega)
          let s8 : Store mergeΓ Mergeσ :=
            ⟨mInitσ w, mkMStk sIn sS1 [] (stripRev diff.reverse) [] [] [] sOut1⟩
          have rSt : RunsWithin MergeK.kIn MergeK.kOut body mStripRevProg s7 (2 * u + 2) 0 B s8 := by
            have hr := mStripRev_spec body (none, true, false, false, false, w) sIn sS1 [] [] [] [] sOut1
              u (stripRev diff.reverse) hstrip_head B (by simp; omega)
            simpa [s7, s8, ← hu] using hr
          have rCd := RunsWithin.cond_true (f := fun v => v.2.1) (q := .act .done) rfl rSt
          let s9 : Store mergeΓ Mergeσ :=
            ⟨mInitσ w, mkMStk sIn sS1 (scNatEnc (D - δ)) [] [] [] [] sOut1⟩
          have rRw : RunsWithin MergeK.kIn MergeK.kOut body
              (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl) s8
              (2 * (stripRev diff.reverse).length + 2) 0 B s9 := by
            have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
              MergeK.kRev MergeK.kD (by decide) _root_.id mSl s8
            have hcond : (MergeK.kRev ≠ MergeK.kIn ∧ MergeK.kRev ≠ MergeK.kOut) ∨
                MergeK.kD = MergeK.kIn ∨ MergeK.kD = MergeK.kOut := .inl (by decide)
            have hws : storeWorkSpace MergeK.kIn MergeK.kOut s8 ≤ B := by rw [mWorkSpace]; simp; omega
            have hl : (s8.stk MergeK.kRev).length = (stripRev diff.reverse).length := rfl
            simp only [hcond, ↓reduceIte, add_zero, hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [s8, mkMStk, Function.update, hstrip_eq]
          have hsub_len : (scNatEnc (D - δ)).length ≤ lD.length := scNatEnc_length_mono (Nat.sub_le D δ)
          have rLd : RunsWithin MergeK.kIn MergeK.kOut body
              (.act (.load (fun v => mInitσ v.2.2.2.2.2) .done)) s9 1 0 B s9 :=
            RunsWithin.act_le _ s9 (by rw [mWorkSpace]; simp; omega)
              (by dsimp only [Action.run, s9]; rw [mWorkSpace]; simp; omega)
          have rProp' : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.2.1) (.act mBorrowPropAct))
              s6 1 0 B ⟨mInitσ w, mkMStk sIn sS1 [] diff.reverse [] [] [] sOut1⟩ := by
            simpa [hDhi] using rProp
          have rC1 := rc1.seq (rc2.seq (rc3.seq (rProp'.seq (rPk.seq (rCd.seq (rRw.seq rLd))))))
          have rCond := RunsWithin.cond_false (f := fun v => v.2.2.2.1) (p := mCase2Prog) (by simp [s3, huf]) rC1
          have hL' : (scNatEnc (D - δ)).length + u ≤ lD.length := by
            have := congrArg List.length hstrip_eq; simp at this; omega
          have hz' : zeroCount (scNatEnc (D - δ)) + 0 ≤ zeroCount lD + lδ.length + 2 := by
            have h1 := zeroCount_le_length (scNatEnc (D - δ))
            have := congrArg List.length hstrip_eq; simp at this; omega
          have hpot := borrow_case1_nat (C₁ := 28) (b_δ := lδ.length) (t := 0) (u := u)
            (D := D) (D' := D - δ) (steps := 14 * lδ.length + 2 * u) (by omega) (by omega) hz' hL'
          refine ⟨(2 * lδ.length + 3) + ((2 * lδ.length + 2) + ((2 * lδ.length + 3) +
              ((2 * lδ.length + 2) + (1 + (1 + ((2 * u + 2 + 1) + ((2 * (stripRev diff.reverse).length + 2) + 1))))))) + 1,
            ?_, ?_⟩
          · rw [hstep_eq]; dsimp only; omega
          · rw [hstep_eq, hemit_eq, hwin_eq]
            exact (rTrial.seq rCond).mono (by omega) (by simp) (by simp)
        | cons dhd dtl =>
          -- `kD ≠ []`: already stripped, skip `mStripRevProg`!
          have hDhi_ne : dhd :: dtl ≠ [] := by simp
          have hDhi_str : isStripped (dhd :: dtl) := by rw [← hDhi]; exact isStripped_drop lD lδ.length hD_str
          have hres_eq : diff ++ (dhd :: dtl) = scNatEnc (D - δ) :=
            eq_natEnc_of_isStripped (isStripped_append_of_ne_nil diff (dhd :: dtl) hDhi_ne hDhi_str)
              (by simpa [hDhi] using hdiff_tail_val)
          have hcons_len : lδ.length + (dhd :: dtl).length = lD.length := by
            rw [← hDhi]; omega
          let s7 : Store mergeΓ Mergeσ :=
            ⟨mInitσ w, mkMStk sIn sS1 (dhd :: dtl) diff.reverse [] [] [] sOut1⟩
          have rPk : RunsWithin MergeK.kIn MergeK.kOut body
              (.act (.peek .kD (fun v o => (none, o.isNone, false, false, false, v.2.2.2.2.2)) .done))
              ⟨mInitσ w, mkMStk sIn sS1 (dhd :: dtl) diff.reverse [] [] [] sOut1⟩ 1 0 B s7 :=
            RunsWithin.act_le _ _ (by rw [mWorkSpace]; simp only [List.length_nil, List.length_reverse, hdiff_len]; omega)
              (by dsimp only [Action.run]; rw [mWorkSpace]; simp only [List.length_nil, List.length_reverse, hdiff_len]; omega)
          have rDone : RunsWithin MergeK.kIn MergeK.kOut body (.act .done) s7 1 0 B s7 :=
            RunsWithin.act_le _ s7 (by rw [mWorkSpace]; simp only [List.length_nil, List.length_reverse, hdiff_len]; omega)
              (by dsimp only [Action.run]; rw [mWorkSpace]; simp only [List.length_nil, List.length_reverse, hdiff_len]; omega)
          have rCd := RunsWithin.cond_false (f := fun v => v.2.1) (p := mStripRevProg) rfl rDone
          let s9 : Store mergeΓ Mergeσ :=
            ⟨mInitσ w, mkMStk sIn sS1 (scNatEnc (D - δ)) [] [] [] [] sOut1⟩
          have rRw : RunsWithin MergeK.kIn MergeK.kOut body
              (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl) s7 (2 * lδ.length + 2) 0 B s9 := by
            have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
              MergeK.kRev MergeK.kD (by decide) _root_.id mSl s7
            have hcond : (MergeK.kRev ≠ MergeK.kIn ∧ MergeK.kRev ≠ MergeK.kOut) ∨
                MergeK.kD = MergeK.kIn ∨ MergeK.kD = MergeK.kOut := .inl (by decide)
            have hws : storeWorkSpace MergeK.kIn MergeK.kOut s7 ≤ B := by
              rw [mWorkSpace]; simp only [List.length_nil, List.length_reverse, hdiff_len]; omega
            have hl : (s7.stk MergeK.kRev).length = lδ.length := by simp [s7, mkMStk, hdiff_len]
            simp only [hcond, ↓reduceIte, add_zero, hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [s7, mkMStk, Function.update, hres_eq]
          have hsub_len : (scNatEnc (D - δ)).length ≤ lD.length := scNatEnc_length_mono (Nat.sub_le D δ)
          have rLd : RunsWithin MergeK.kIn MergeK.kOut body
              (.act (.load (fun v => mInitσ v.2.2.2.2.2) .done)) s9 1 0 B s9 :=
            RunsWithin.act_le _ s9 (by rw [mWorkSpace]; simp; omega)
              (by dsimp only [Action.run, s9]; rw [mWorkSpace]; simp; omega)
          have rProp' : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.2.1) (.act mBorrowPropAct))
              s6 1 0 B ⟨mInitσ w, mkMStk sIn sS1 (dhd :: dtl) diff.reverse [] [] [] sOut1⟩ := by
            simpa [hDhi] using rProp
          have rC1 := rc1.seq (rc2.seq (rc3.seq (rProp'.seq (rPk.seq (rCd.seq (rRw.seq rLd))))))
          have rCond := RunsWithin.cond_false (f := fun v => v.2.2.2.1) (p := mCase2Prog) (by simp [s3, huf]) rC1
          have hL' : (scNatEnc (D - δ)).length + 0 ≤ lD.length := by
            rw [← hres_eq, List.length_append, hdiff_len]; omega
          have hz' : zeroCount (scNatEnc (D - δ)) + 0 ≤ zeroCount lD + lδ.length + 2 := by
            rw [← hres_eq, zeroCount_append]
            have hz1 : zeroCount diff ≤ lδ.length := hdiff_len ▸ zeroCount_le_length diff
            have hz2 : zeroCount (dhd :: dtl) ≤ zeroCount lD := by
              rw [← hDhi, hD_split, zeroCount_append]; omega
            omega
          have hpot := borrow_case1_nat (C₁ := 28) (b_δ := lδ.length) (t := 0) (u := 0)
            (D := D) (D' := D - δ) (steps := 14 * lδ.length) (by omega) (by omega) hz' hL'
          refine ⟨(2 * lδ.length + 3) + ((2 * lδ.length + 2) + ((2 * lδ.length + 3) +
              ((2 * lδ.length + 2) + (1 + (1 + (2 + ((2 * lδ.length + 2) + 1))))))) + 1, ?_, ?_⟩
          · rw [hstep_eq]; dsimp only; omega
          · rw [hstep_eq, hemit_eq, hwin_eq]
            exact (rTrial.seq rCond).mono (by omega) (by simp) (by simp)
      | true =>
        -- `b1 = true`, `D_hi ≠ []`: borrow chain visits `t = k + 1` bits of `D_hi`!
        have hDhi_ne : D_hi ≠ [] := by intro hnil; simp [uf, hb1, hnil] at huf
        have hDhi_str : isStripped D_hi := isStripped_drop lD lδ.length hD_str
        rcases exists_first_true_of_isStripped hDhi_str hDhi_ne with ⟨k, tail, hDhi_eq⟩
        have hDhi_len_eq : k + 1 + tail.length = D_hi.length := by
          have := congrArg List.length hDhi_eq; simp at this; omega
        have rProp : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.2.1) (.act mBorrowPropAct))
            s6 (2 * (k + 1) + 1) 0 B
            ⟨mInitσ w, mkMStk sIn sS1 tail (false :: List.replicate k true ++ diff.reverse) [] [] [] sOut1⟩ := by
          have hr := mBorrowProp_spec body w sIn sS1 diff.reverse tail sOut1 k B (by simp [hdiff_len]; omega)
          simpa [s6, hb1, hDhi_eq] using hr
        have hDval_split : D = bitsVal D_lo + 2 ^ lδ.length * bitsVal D_hi := by
          rw [← hD_val, hD_split, bitsVal_append, hDlo_len]
        have hDhi_val_sub : bitsVal D_hi = 1 + bitsVal (List.replicate k true ++ (false :: tail)) := by
          rw [hDhi_eq, bitsVal_append, bitsVal_append, bitsVal_replicate_false, zero_add]
          simp only [bitsVal, ↓reduceIte, Bool.false_eq_true, zero_add, List.length_replicate]
          have ht := bitsVal_replicate_true k
          have hmul : 2 ^ k * (1 + 2 * bitsVal tail) = 2 ^ k + 2 ^ k * (2 * bitsVal tail) := by ring
          omega
        rw [hb1] at hdiff_val; simp only [↓reduceIte, mul_one, Bool.false_eq_true, add_zero, hδ_val] at hdiff_val
        have hnew_val : bitsVal ((diff ++ List.replicate k true ++ [false]) ++ tail) = D - δ := by
          have hassoc : (diff ++ List.replicate k true ++ [false]) ++ tail =
              diff ++ (List.replicate k true ++ (false :: tail)) := by simp [List.append_assoc]
          rw [hassoc, bitsVal_append, hdiff_len]
          have hmul : 2 ^ lδ.length * (1 + bitsVal (List.replicate k true ++ (false :: tail))) =
              2 ^ lδ.length + 2 ^ lδ.length * bitsVal (List.replicate k true ++ (false :: tail)) := by ring
          rw [hDhi_val_sub, hmul] at hDval_split
          omega
        have hrev_eq : (diff ++ List.replicate k true ++ [false]).reverse =
            false :: List.replicate k true ++ diff.reverse := by
          simp [List.reverse_append, List.append_assoc]
        have hz_Dhi : zeroCount D_hi = k + zeroCount tail := by
          rw [hDhi_eq, zeroCount_append, zeroCount, List.count_replicate_self]
          simp [zeroCount]
        cases htail : tail with
        | nil =>
          set revBits := false :: List.replicate k true ++ diff.reverse
          rcases stripRev_length_add revBits with ⟨u, hu⟩
          have hstrip_eq : (stripRev revBits).reverse = scNatEnc (D - δ) := by
            have h1 := stripRev_reverse_eq_natEnc revBits
            have hval' : bitsVal revBits.reverse = D - δ := by
              rw [← hrev_eq, List.reverse_reverse]
              simpa [htail] using hnew_val
            simpa [hval'] using h1
          have hstrip_head : (stripRev revBits).head? ≠ some false := by
            cases h : stripRev revBits with
            | nil => simp
            | cons b _ =>
              cases b with
              | false => have hs := isStripped_stripRev revBits; rw [h] at hs; simp [isStripped] at hs
              | true => simp
          have hrev_len : revBits.length = lδ.length + k + 1 := by
            simp [revBits, hdiff_len]; omega
          have hu_len : u + (stripRev revBits).length = lδ.length + k + 1 := by
            have := congrArg List.length hu; simp [hrev_len] at this; omega
          let s7 : Store mergeΓ Mergeσ :=
            ⟨(none, true, false, false, false, w), mkMStk sIn sS1 [] revBits [] [] [] sOut1⟩
          have rPk : RunsWithin MergeK.kIn MergeK.kOut body
              (.act (.peek .kD (fun v o => (none, o.isNone, false, false, false, v.2.2.2.2.2)) .done))
              ⟨mInitσ w, mkMStk sIn sS1 [] revBits [] [] [] sOut1⟩ 1 0 B s7 :=
            RunsWithin.act_le _ _ (by rw [mWorkSpace]; simp [hrev_len]; omega)
              (by dsimp only [Action.run]; rw [mWorkSpace]; simp [hrev_len]; omega)
          let s8 : Store mergeΓ Mergeσ :=
            ⟨mInitσ w, mkMStk sIn sS1 [] (stripRev revBits) [] [] [] sOut1⟩
          have rSt : RunsWithin MergeK.kIn MergeK.kOut body mStripRevProg s7 (2 * u + 2) 0 B s8 := by
            have hr := mStripRev_spec body (none, true, false, false, false, w) sIn sS1 [] [] [] [] sOut1
              u (stripRev revBits) hstrip_head B (by simp; omega)
            simpa [s7, s8, ← hu] using hr
          have rCd := RunsWithin.cond_true (f := fun v => v.2.1) (q := .act .done) rfl rSt
          let s9 : Store mergeΓ Mergeσ :=
            ⟨mInitσ w, mkMStk sIn sS1 (scNatEnc (D - δ)) [] [] [] [] sOut1⟩
          have rRw : RunsWithin MergeK.kIn MergeK.kOut body
              (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl) s8
              (2 * (stripRev revBits).length + 2) 0 B s9 := by
            have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
              MergeK.kRev MergeK.kD (by decide) _root_.id mSl s8
            have hcond : (MergeK.kRev ≠ MergeK.kIn ∧ MergeK.kRev ≠ MergeK.kOut) ∨
                MergeK.kD = MergeK.kIn ∨ MergeK.kD = MergeK.kOut := .inl (by decide)
            have hws : storeWorkSpace MergeK.kIn MergeK.kOut s8 ≤ B := by rw [mWorkSpace]; simp; omega
            have hl : (s8.stk MergeK.kRev).length = (stripRev revBits).length := rfl
            simp only [hcond, ↓reduceIte, add_zero, hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [s8, mkMStk, Function.update, hstrip_eq]
          have hsub_len : (scNatEnc (D - δ)).length ≤ lD.length := scNatEnc_length_mono (Nat.sub_le D δ)
          have rLd : RunsWithin MergeK.kIn MergeK.kOut body
              (.act (.load (fun v => mInitσ v.2.2.2.2.2) .done)) s9 1 0 B s9 :=
            RunsWithin.act_le _ s9 (by rw [mWorkSpace]; simp; omega)
              (by dsimp only [Action.run, s9]; rw [mWorkSpace]; simp; omega)
          have rProp' : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.2.1) (.act mBorrowPropAct))
              s6 (2 * (k + 1) + 1) 0 B ⟨mInitσ w, mkMStk sIn sS1 [] revBits [] [] [] sOut1⟩ := by
            simpa [htail, revBits] using rProp
          have rC1 := rc1.seq (rc2.seq (rc3.seq (rProp'.seq (rPk.seq (rCd.seq (rRw.seq rLd))))))
          have rCond := RunsWithin.cond_false (f := fun v => v.2.2.2.1) (p := mCase2Prog) (by simp [s3, huf]) rC1
          have hL' : (scNatEnc (D - δ)).length + u ≤ lD.length := by
            have := congrArg List.length hstrip_eq; simp at this; rw [htail] at hDhi_len_eq; simp at hDhi_len_eq; omega
          have hz' : zeroCount (scNatEnc (D - δ)) + (k + 1) ≤ zeroCount lD + lδ.length + 2 := by
            have hz_rev : zeroCount (stripRev revBits) ≤ zeroCount revBits := by
              conv_rhs => rw [hu]
              rw [zeroCount_append]; omega
            have hz_rev_eq : zeroCount revBits = 1 + zeroCount diff := by
              have h1 : revBits = [false] ++ List.replicate k true ++ diff.reverse := rfl
              rw [h1, zeroCount_append, zeroCount_append, zeroCount_reverse]
              have h2 : zeroCount [false] = 1 := rfl
              have h3 : zeroCount (List.replicate k true) = 0 := by simp [zeroCount, List.count_replicate]
              omega
            have hz_diff : zeroCount diff ≤ lδ.length := hdiff_len ▸ zeroCount_le_length diff
            have hz_D : k ≤ zeroCount lD := by rw [hD_split, zeroCount_append, hz_Dhi]; omega
            rw [← hstrip_eq, zeroCount_reverse]
            omega
          have hpot := borrow_case1_nat (C₁ := 28) (b_δ := lδ.length) (t := k + 1) (u := u)
            (D := D) (D' := D - δ) (steps := 14 * lδ.length + 4 * (k + 1) + 2 * u) (by omega) (by omega) hz' hL'
          refine ⟨(2 * lδ.length + 3) + ((2 * lδ.length + 2) + ((2 * lδ.length + 3) +
              ((2 * lδ.length + 2) + ((2 * (k + 1) + 1) + (1 + ((2 * u + 2 + 1) +
                ((2 * (stripRev revBits).length + 2) + 1))))))) + 1, ?_, ?_⟩
          · rw [hstep_eq]; dsimp only; omega
          · rw [hstep_eq, hemit_eq, hwin_eq]
            exact (rTrial.seq rCond).mono (by omega) (by simp) (by simp)
        | cons thd ttl =>
          have htail_str : isStripped (thd :: ttl) := by
            have h1 : isStripped (D_hi.drop (k + 1)) := isStripped_drop D_hi (k + 1) hDhi_str
            rw [hDhi_eq, List.drop_append] at h1
            have hrep : (List.replicate k false).drop (k + 1) = [] := by
              rw [List.drop_eq_nil_iff]; simp
            rw [hrep, List.nil_append, List.length_replicate, show k + 1 - k = 1 by omega,
              List.drop_succ_cons, List.drop_zero, htail] at h1
            exact h1
          have hres_eq : (diff ++ List.replicate k true ++ [false]) ++ (thd :: ttl) = scNatEnc (D - δ) :=
            eq_natEnc_of_isStripped (isStripped_append_of_ne_nil _ (thd :: ttl) (by simp) htail_str)
              (by simpa [htail] using hnew_val)
          set revBits := false :: List.replicate k true ++ diff.reverse
          have hrev_len : revBits.length = lδ.length + k + 1 := by simp [revBits, hdiff_len]; omega
          have htail_len_eq : k + 1 + (thd :: ttl).length = D_hi.length := by rw [← htail]; exact hDhi_len_eq
          let s7 : Store mergeΓ Mergeσ :=
            ⟨mInitσ w, mkMStk sIn sS1 (thd :: ttl) revBits [] [] [] sOut1⟩
          have rPk : RunsWithin MergeK.kIn MergeK.kOut body
              (.act (.peek .kD (fun v o => (none, o.isNone, false, false, false, v.2.2.2.2.2)) .done))
              ⟨mInitσ w, mkMStk sIn sS1 (thd :: ttl) revBits [] [] [] sOut1⟩ 1 0 B s7 :=
            RunsWithin.act_le _ _ (by rw [mWorkSpace]; simp only [List.length_nil, hrev_len]; omega)
              (by dsimp only [Action.run]; rw [mWorkSpace]; simp only [List.length_nil, hrev_len]; omega)
          have rDone : RunsWithin MergeK.kIn MergeK.kOut body (.act .done) s7 1 0 B s7 :=
            RunsWithin.act_le _ s7 (by rw [mWorkSpace]; simp only [List.length_nil, hrev_len]; omega)
              (by dsimp only [Action.run]; rw [mWorkSpace]; simp only [List.length_nil, hrev_len]; omega)
          have rCd := RunsWithin.cond_false (f := fun v => v.2.1) (p := mStripRevProg) rfl rDone
          let s9 : Store mergeΓ Mergeσ :=
            ⟨mInitσ w, mkMStk sIn sS1 (scNatEnc (D - δ)) [] [] [] [] sOut1⟩
          have rRw : RunsWithin MergeK.kIn MergeK.kOut body
              (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl) s7 (2 * revBits.length + 2) 0 B s9 := by
            have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
              MergeK.kRev MergeK.kD (by decide) _root_.id mSl s7
            have hcond : (MergeK.kRev ≠ MergeK.kIn ∧ MergeK.kRev ≠ MergeK.kOut) ∨
                MergeK.kD = MergeK.kIn ∨ MergeK.kD = MergeK.kOut := .inl (by decide)
            have hws : storeWorkSpace MergeK.kIn MergeK.kOut s7 ≤ B := by
              rw [mWorkSpace]; simp only [List.length_nil, hrev_len]; omega
            have hl : (s7.stk MergeK.kRev).length = revBits.length := rfl
            simp only [hcond, ↓reduceIte, add_zero, hl] at hr
            have hrev_rev : revBits.reverse ++ (thd :: ttl) = scNatEnc (D - δ) := by
              rw [← hrev_eq, List.reverse_reverse, hres_eq]
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [s7, mkMStk, Function.update, hrev_rev]
          have hsub_len : (scNatEnc (D - δ)).length ≤ lD.length := scNatEnc_length_mono (Nat.sub_le D δ)
          have rLd : RunsWithin MergeK.kIn MergeK.kOut body
              (.act (.load (fun v => mInitσ v.2.2.2.2.2) .done)) s9 1 0 B s9 :=
            RunsWithin.act_le _ s9 (by rw [mWorkSpace]; simp; omega)
              (by dsimp only [Action.run, s9]; rw [mWorkSpace]; simp; omega)
          have rProp' : RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.2.1) (.act mBorrowPropAct))
              s6 (2 * (k + 1) + 1) 0 B ⟨mInitσ w, mkMStk sIn sS1 (thd :: ttl) revBits [] [] [] sOut1⟩ := by
            simpa [htail, revBits] using rProp
          have rC1 := rc1.seq (rc2.seq (rc3.seq (rProp'.seq (rPk.seq (rCd.seq (rRw.seq rLd))))))
          have rCond := RunsWithin.cond_false (f := fun v => v.2.2.2.1) (p := mCase2Prog) (by simp [s3, huf]) rC1
          have hL' : (scNatEnc (D - δ)).length + 0 ≤ lD.length := by
            rw [← hres_eq]; simp [hdiff_len]; rw [htail] at hDhi_len_eq; simp at hDhi_len_eq; omega
          have hz' : zeroCount (scNatEnc (D - δ)) + (k + 1) ≤ zeroCount lD + lδ.length + 2 := by
            rw [← hres_eq, zeroCount_append, zeroCount_append, zeroCount_append]
            have hz1 : zeroCount diff ≤ lδ.length := hdiff_len ▸ zeroCount_le_length diff
            have hz2 : zeroCount (List.replicate k true) = 0 := by simp [zeroCount, List.count_replicate]
            have hz3 : zeroCount [false] = 1 := rfl
            have hz4 : k + zeroCount (thd :: ttl) ≤ zeroCount lD := by
              rw [hD_split, zeroCount_append, hz_Dhi, htail]; omega
            omega
          have hpot := borrow_case1_nat (C₁ := 28) (b_δ := lδ.length) (t := k + 1) (u := 0)
            (D := D) (D' := D - δ) (steps := 14 * lδ.length + 4 * (k + 1)) (by omega) (by omega) hz' hL'
          refine ⟨(2 * lδ.length + 3) + ((2 * lδ.length + 2) + ((2 * lδ.length + 3) +
              ((2 * lδ.length + 2) + ((2 * (k + 1) + 1) + (1 + (2 + ((2 * revBits.length + 2) + 1))))))) + 1, ?_, ?_⟩
          · rw [hstep_eq]; dsimp only; omega
          · rw [hstep_eq, hemit_eq, hwin_eq]
            exact (rTrial.seq rCond).mono (by omega) (by simp) (by simp)
    | true =>
      have hb1 : b1 = true := by cases b1 <;> simp [uf] at huf ⊢
      have hDhi : D_hi = [] := by
        cases hDhi' : D_hi with | nil => rfl | cons _ _ => simp [uf, hb1, hDhi'] at huf
      have hDlt : D < δ := by
        have hDeq : D = bitsVal D_lo := by rw [← hD_val, hD_split, hDhi, List.append_nil]
        rw [hb1] at hdiff_val; simp only [↓reduceIte, mul_one, Bool.false_eq_true, add_zero, hδ_val] at hdiff_val
        have hdiff_lt : bitsVal diff < 2 ^ lδ.length := hdiff_len ▸ bitsVal_lt_two_pow diff
        omega
      have hDlo_eq : D_lo = lD := by rw [hD_split, hDhi, List.append_nil]
      have hstep_eq : borrowStep D δ = (false, δ - D) := by simp [borrowStep, show ¬ (δ ≤ D) by omega]
      have hemit_eq : mEmitVal D δ = D := by simp [mEmitVal, show ¬ (δ ≤ D) by omega]
      have hwin_eq : mNextWin w D δ = !w := by simp [mNextWin, show ¬ (δ ≤ D) by omega]
      have rC2 := runCase2 (none, false, b1, uf, false, w) diff.reverse [] lδ.reverse rfl hDlt
        (by rw [← hDlo_eq]; exact le_of_eq hDlo_len) (by simp [hdiff_len]) (by simp)
      have rC2' : RunsWithin MergeK.kIn MergeK.kOut body mCase2Prog s3 (16 * lδ.length + 22) 0 B
          ⟨mInitσ (!w), mkMStk sIn sS1 (scNatEnc (δ - D)) [] [] [] []
            ((doubleBits lD ++ [true, false]).reverse ++ sOut)⟩ := by
        simpa [s3, hDhi, hDlo_eq] using rC2
      have rCond := RunsWithin.cond_true (f := fun v => v.2.2.2.1) (q := mCase1Prog) (by simp [s3, huf]) rC2'
      refine ⟨(2 * lδ.length + 3) + (16 * lδ.length + 22) + 1, ?_, ?_⟩
      · have hpot := borrow_case2_nat (C₁ := 28) (b_δ := lδ.length) (D := D) (D' := δ - D)
          (steps := 22 * lδ.length) (by omega) (by omega) (scNatEnc_length_mono (Nat.sub_le δ D))
        rw [hstep_eq]; dsimp only; omega
      · rw [hstep_eq, hemit_eq, hwin_eq]
        exact (rTrial.seq rCond).mono (by omega) (by simp) (by simp)
  · -- CASE 2b: `|D| < |δ|`, so `D < δ` immediately!
    push Not at hlen
    have hDlt : D < δ := by
      have h1 : D < 2 ^ lD.length := hD_val ▸ bitsVal_lt_two_pow lD
      have hne : lδ ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have h2 : 2 ^ (lδ.length - 1) ≤ δ := hδ_val ▸ ge_two_pow_of_isStripped hδ_str hne
      have hpow : 2 ^ lD.length ≤ 2 ^ (lδ.length - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hstep_eq : borrowStep D δ = (false, δ - D) := by simp [borrowStep, show ¬ (δ ≤ D) by omega]
    have hemit_eq : mEmitVal D δ = D := by simp [mEmitVal, show ¬ (δ ≤ D) by omega]
    have hwin_eq : mNextWin w D δ = !w := by simp [mNextWin, show ¬ (δ ≤ D) by omega]
    set δ_lo := lδ.take lD.length
    have hdrop_ne : lδ.drop lD.length ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    cases hdrop : lδ.drop lD.length with
    | nil => exact absurd hdrop hdrop_ne
    | cons bδ δ_hi =>
      have hδ_split : lδ = δ_lo ++ (bδ :: δ_hi) := by
        rw [← hdrop]; exact (List.take_append_drop lD.length lδ).symm
      have hδlo_len : δ_lo.length = lD.length := by simp [δ_lo, hlen.le]
      have hδhi_len : δ_lo.length + 1 + δ_hi.length = lδ.length := by
        have := congrArg List.length hδ_split; simp at this; omega
      let s0 : Store mergeΓ Mergeσ := ⟨mInitσ w, mkMStk sIn sS1 lD [] lδ [] [] sOut⟩
      let s1 : Store mergeΓ Mergeσ :=
        ⟨(none, true, false, false, false, w), mkMStk sIn sS1 lD [] (δ_lo ++ (bδ :: δ_hi)) [] [] sOut⟩
      have hhead_δ : lδ.head?.isSome = true := by
        cases h : lδ with
        | nil => simp [h] at hlen
        | cons _ _ => rfl
      have rP1a : RunsWithin MergeK.kIn MergeK.kOut body
          (.act (.peek .kDelta (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done)) s0 1 0 B s1 := by
        have hrun : (Action.peek MergeK.kDelta (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done).run s0 = s1 := by
          refine (Store.mk.injEq ..).mpr ⟨by simp [s0, mkMStk, mInitσ, hhead_δ], ?_⟩
          funext k; cases k <;> simp [s0, mkMStk, hδ_split]
        rw [← hrun]
        exact RunsWithin.act_le _ s0 (by rw [mWorkSpace]; simp; omega) (by rw [hrun, mWorkSpace]; simp; omega)
      rcases mTrialLoop_lt body w sIn sS1 sOut lD δ_lo bδ δ_hi [] [] [] false hδlo_len B
          (by simp; omega) with ⟨diff, hdiff_len, rP1b⟩
      simp only [List.append_nil] at rP1b
      let s2 : Store mergeΓ Mergeσ :=
        ⟨(none, false, false, true, false, w),
          mkMStk sIn sS1 [] diff.reverse δ_hi lD.reverse (δ_lo ++ [bδ]).reverse sOut⟩
      have rP1c : RunsWithin MergeK.kIn MergeK.kOut body
          (.act (.peek .kD (fun v o => (none, false, v.2.2.1, v.2.2.2.1 || (v.2.2.1 && o.isNone), false, v.2.2.2.2.2)) .done))
          s2 1 0 B s2 :=
        RunsWithin.act_le _ s2 (by rw [mWorkSpace]; simp [hdiff_len]; omega)
          (by dsimp only [Action.run, s2]; rw [mWorkSpace]; simp [hdiff_len]; omega)
      have rTrial : RunsWithin MergeK.kIn MergeK.kOut body mTrialProg s0 (2 * lD.length + 5) 0 B s2 :=
        (rP1a.seq (rP1b.seq rP1c)).mono (by omega) (by simp) (by simp)
      have rC2 := runCase2 (none, false, false, true, false, w) diff.reverse δ_hi (δ_lo ++ [bδ]).reverse
        rfl hDlt hlen.le (by simp [hdiff_len]; omega)
        (by rw [List.reverse_reverse, List.append_assoc, List.singleton_append, ← hδ_split])
      have rCond := RunsWithin.cond_true (f := fun v => v.2.2.2.1) (q := mCase1Prog) rfl rC2
      refine ⟨(2 * lD.length + 5) + (16 * lδ.length + 22) + 1, ?_, ?_⟩
      · have hpot := borrow_case2_nat (C₁ := 28) (b_δ := lδ.length) (D := D) (D' := δ - D)
          (steps := 22 * lδ.length) (by omega) (by omega) (scNatEnc_length_mono (Nat.sub_le δ D))
        rw [hstep_eq]; dsimp only; omega
      · rw [hstep_eq, hemit_eq, hwin_eq]
        exact (rTrial.seq rCond).mono (by omega) (by simp) (by simp)

private lemma mPeekActive_spec (body : Unit → Prog Unit mergeΓ Mergeσ)
    (w : Bool) (sIn sS1 sD sOut : List Bool) (B : ℕ)
    (hB : sS1.length + sD.length ≤ B) :
    RunsWithin MergeK.kIn MergeK.kOut body mPeekActiveProg
      ⟨mInitσ w, mkMStk sIn sS1 sD [] [] [] [] sOut⟩ 2 0 B
      ⟨(none, (if w then sIn else sS1).head?.isSome, false, false, false, w),
        mkMStk sIn sS1 sD [] [] [] [] sOut⟩ := by
  let st0 : Store mergeΓ Mergeσ := ⟨mInitσ w, mkMStk sIn sS1 sD [] [] [] [] sOut⟩
  cases w with
  | false =>
    have r1 : RunsWithin MergeK.kIn MergeK.kOut body
        (.act (.peek .kS1 (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done))
        st0 1 0 B ⟨(none, sS1.head?.isSome, false, false, false, false), mkMStk sIn sS1 sD [] [] [] [] sOut⟩ :=
      RunsWithin.act_le _ st0 (by rw [mWorkSpace]; simp; omega)
        (by dsimp only [Action.run, st0]; rw [mWorkSpace]; simp; omega)
    exact (RunsWithin.cond_false (f := fun v => v.2.2.2.2.2) rfl r1).mono le_rfl le_rfl le_rfl
  | true =>
    have r1 : RunsWithin MergeK.kIn MergeK.kOut body
        (.act (.peek .kIn (fun v o => (none, o.isSome, false, false, false, v.2.2.2.2.2)) .done))
        st0 1 0 B ⟨(none, sIn.head?.isSome, false, false, false, true), mkMStk sIn sS1 sD [] [] [] [] sOut⟩ :=
      RunsWithin.act_le _ st0 (by rw [mWorkSpace]; simp; omega)
        (by dsimp only [Action.run, st0]; rw [mWorkSpace]; simp; omega)
    exact (RunsWithin.cond_true (f := fun v => v.2.2.2.2.2) rfl r1).mono le_rfl le_rfl le_rfl

private lemma natListEnc_head?_isSome (L : List ℕ) :
    (natListEnc L).head?.isSome = !L.isEmpty := by
  cases L with
  | nil => rfl
  | cons x xs =>
    simp only [natListEnc, listBitEnc, List.isEmpty_cons, Bool.not_false]
    cases encodingNatBool.encode x <;> simp [doubleBits]

private def mMergeLoopBody : Prog Unit mergeΓ Mergeσ :=
  .seq (.cond (fun v => v.2.2.2.2.2) (mReadDoubledFrom .kIn) (mReadDoubledFrom .kS1))
    (.seq (transferMapStackProg MergeK.kRev MergeK.kDelta _root_.id mSl)
      (.seq mOneStepProg mPeekActiveProg))

/-- Pure trace of `(emitted, winFin, DFin, rem₁, rem₂)` produced by `mMergeLoopProg` before the
final flush of `DFin` and the losing stream. -/
private def mLoopTrace : Bool → ℕ → List ℕ → List ℕ → List ℕ × Bool × ℕ × List ℕ × List ℕ
  | false, D, [], gs₂ => ([], false, D, [], gs₂)
  | false, D, δ :: rest₁, gs₂ =>
      let res := mLoopTrace (mNextWin false D δ) (borrowStep D δ).2 rest₁ gs₂
      (mEmitVal D δ :: res.1, res.2)
  | true, D, gs₁, [] => ([], true, D, gs₁, [])
  | true, D, gs₁, δ :: rest₂ =>
      let res := mLoopTrace (mNextWin true D δ) (borrowStep D δ).2 gs₁ rest₂
      (mEmitVal D δ :: res.1, res.2)
termination_by _ _ gs₁ gs₂ => gs₁.length + gs₂.length

private lemma mLoopTrace_eq_mergeGapLoop : ∀ (w : Bool) (D : ℕ) (gs₁ gs₂ : List ℕ),
    let r := mLoopTrace w D gs₁ gs₂
    (if r.2.1 then r.2.2.2.2 = [] else r.2.2.2.1 = []) ∧
    r.1 ++ r.2.2.1 :: (if r.2.1 then r.2.2.2.1 else r.2.2.2.2) = mergeGapLoop w D gs₁ gs₂ ∧
    gapStreamBits r.2.2.2.1 + gapStreamBits r.2.2.2.2 ≤ gapStreamBits gs₁ + gapStreamBits gs₂
  | false, D, [], gs₂ => by simp [mLoopTrace, mergeGapLoop]
  | false, D, δ :: rest₁, gs₂ => by
    have ih := mLoopTrace_eq_mergeGapLoop (mNextWin false D δ) (borrowStep D δ).2 rest₁ gs₂
    dsimp only at ih ⊢
    rw [mLoopTrace, mergeGapLoop]
    dsimp only [mNextWin, borrowStep, mEmitVal] at ih ⊢
    by_cases hle : δ ≤ D
    · simp only [hle, ↓reduceIte] at ih ⊢
      exact ⟨ih.1, by rw [List.cons_append, ih.2.1], by rw [gapStreamBits_cons]; omega⟩
    · simp only [hle, ↓reduceIte, Bool.not_false] at ih ⊢
      exact ⟨ih.1, by rw [List.cons_append, ih.2.1], by rw [gapStreamBits_cons]; omega⟩
  | true, D, gs₁, [] => by simp [mLoopTrace, mergeGapLoop]
  | true, D, gs₁, δ :: rest₂ => by
    have ih := mLoopTrace_eq_mergeGapLoop (mNextWin true D δ) (borrowStep D δ).2 gs₁ rest₂
    dsimp only at ih ⊢
    rw [mLoopTrace, mergeGapLoop]
    dsimp only [mNextWin, borrowStep, mEmitVal] at ih ⊢
    by_cases hle : δ ≤ D
    · simp only [hle, ↓reduceIte] at ih ⊢
      exact ⟨ih.1, by rw [List.cons_append, ih.2.1], by rw [gapStreamBits_cons]; omega⟩
    · simp only [hle, ↓reduceIte, Bool.not_true] at ih ⊢
      exact ⟨ih.1, by rw [List.cons_append, ih.2.1], by rw [gapStreamBits_cons]; omega⟩
termination_by _ _ gs₁ gs₂ => gs₁.length + gs₂.length

private lemma mMergeLoopInner_amortized (body : Unit → Prog Unit mergeΓ Mergeσ) :
    ∀ (n : ℕ) (w : Bool) (D : ℕ) (gs₁ gs₂ : List ℕ) (sOut : List Bool) (B : ℕ),
      gs₁.length + gs₂.length = n →
      (natListEnc gs₁).length + 3 * ((scNatEnc D).length + gapStreamBits gs₁ + gapStreamBits gs₂) ≤ B →
      let r := mLoopTrace w D gs₁ gs₂
      ∃ loopT : ℕ,
        loopT + borrowPot 28 r.2.2.1 ≤
          borrowPot 28 D + 112 * (gapStreamBits gs₁ + gapStreamBits gs₂) + 1 ∧
        RunsWithin MergeK.kIn MergeK.kOut body (.loop (fun v => v.2.1) mMergeLoopBody)
          ⟨(none, (if w then natListEnc gs₂ else natListEnc gs₁).head?.isSome, false, false, false, w),
            mkMStk (natListEnc gs₂) (natListEnc gs₁) (scNatEnc D) [] [] [] [] sOut⟩
          loopT 0 B
          ⟨mInitσ r.2.1,
            mkMStk (natListEnc r.2.2.2.2) (natListEnc r.2.2.2.1) (scNatEnc r.2.2.1) [] [] [] []
              ((natListEnc r.1).reverse ++ sOut)⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w D gs₁ gs₂ sOut B hlen hB
    cases w with
    | false =>
      cases gs₁ with
      | nil =>
        refine ⟨1, by rw [mLoopTrace]; dsimp only; omega, ?_⟩
        simpa [mLoopTrace, natListEnc, listBitEnc, mInitσ] using
          (RunsWithin.loop_false (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
            (f := fun v => v.2.1) (p := mMergeLoopBody)
            (s := ⟨mInitσ false, mkMStk (natListEnc gs₂) [] (scNatEnc D) [] [] [] [] sOut⟩) rfl).mono
            le_rfl le_rfl (by rw [mWorkSpace]; simp at hB ⊢; omega)
      | cons δ rest₁ =>
        have hhead : (natListEnc (δ :: rest₁)).head?.isSome = true := by
          rw [natListEnc_head?_isSome]; rfl
        have hsplit1 : natListEnc (δ :: rest₁) = doubleBits (scNatEnc δ) ++ [true, false] ++ natListEnc rest₁ := by
          simp [natListEnc, listBitEnc, scNatEnc, List.append_assoc]
        have hlen_split : (natListEnc (δ :: rest₁)).length =
            2 * (scNatEnc δ).length + 2 + (natListEnc rest₁).length := by
          rw [hsplit1]; simp [doubleBits_length]; omega
        let stIn : Store mergeΓ Mergeσ :=
          ⟨(none, true, false, false, false, false),
            mkMStk (natListEnc gs₂) (natListEnc (δ :: rest₁)) (scNatEnc D) [] [] [] [] sOut⟩
        let st1 : Store mergeΓ Mergeσ :=
          ⟨mInitσ false, mkMStk (natListEnc gs₂) (natListEnc rest₁) (scNatEnc D) (scNatEnc δ).reverse [] [] [] sOut⟩
        have rRd0 : RunsWithin MergeK.kIn MergeK.kOut body (mReadDoubledFrom .kS1) stIn
            (2 * (scNatEnc δ).length + 4) 0 B st1 := by
          have hr := mReadDoubledFrom_kS1_spec body (none, true, false, false, false, false)
            (natListEnc gs₂) (scNatEnc δ) (natListEnc rest₁) (scNatEnc D) [] [] [] sOut B
            (by simp; omega)
          simpa [stIn, st1, hsplit1] using hr
        have rRd := RunsWithin.cond_false (f := fun v => v.2.2.2.2.2) (p := mReadDoubledFrom .kIn) rfl rRd0
        let st2 : Store mergeΓ Mergeσ :=
          ⟨mInitσ false, mkMStk (natListEnc gs₂) (natListEnc rest₁) (scNatEnc D) [] (scNatEnc δ) [] [] sOut⟩
        have rMv : RunsWithin MergeK.kIn MergeK.kOut body
            (transferMapStackProg MergeK.kRev MergeK.kDelta _root_.id mSl) st1
            (2 * (scNatEnc δ).length + 2) 0 B st2 := by
          have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
            MergeK.kRev MergeK.kDelta (by decide) _root_.id mSl st1
          have hcond : (MergeK.kRev ≠ MergeK.kIn ∧ MergeK.kRev ≠ MergeK.kOut) ∨
              MergeK.kDelta = MergeK.kIn ∨ MergeK.kDelta = MergeK.kOut := .inl (by decide)
          have hws : storeWorkSpace MergeK.kIn MergeK.kOut st1 ≤ B := by rw [mWorkSpace]; simp; omega
          have hl : (st1.stk MergeK.kRev).length = (scNatEnc δ).length := by simp [st1, mkMStk]
          simp only [hcond, ↓reduceIte, add_zero, hl] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st1, mkMStk, Function.update]
        have hgs_cons : gapStreamBits (δ :: rest₁) = (scNatEnc δ).length + 1 + gapStreamBits rest₁ := rfl
        rcases mOneStep_amortized body false (natListEnc gs₂) (natListEnc rest₁) sOut D δ B
            (by omega) with ⟨stepT, ham, rStep⟩
        set D' := (borrowStep D δ).2
        set w' := mNextWin false D δ
        set em := mEmitVal D δ
        let sOut' := (doubleBits (scNatEnc em) ++ [true, false]).reverse ++ sOut
        have hD'_len : (scNatEnc D').length ≤ max (scNatEnc D).length (scNatEnc δ).length :=
          borrowStep_len_le D δ
        have rPk := mPeekActive_spec body w' (natListEnc gs₂) (natListEnc rest₁) (scNatEnc D') sOut' B (by omega)
        rcases ih (rest₁.length + gs₂.length) (by simp at hlen; omega) w' D' rest₁ gs₂ sOut' B rfl
            (by omega) with ⟨restT, hrest_am, rRest⟩
        have rBody := rRd.seq (rMv.seq (rStep.seq rPk))
        have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl rBody rRest
        have hout_eq : (natListEnc (mLoopTrace w' D' rest₁ gs₂).1).reverse ++ sOut' =
            (natListEnc (em :: (mLoopTrace w' D' rest₁ gs₂).1)).reverse ++ sOut := by
          simp [sOut', natListEnc, listBitEnc, scNatEnc, List.reverse_append, List.append_assoc]
        rw [hout_eq] at rAll
        have htr_unfold : mLoopTrace false D (δ :: rest₁) gs₂ =
            (em :: (mLoopTrace w' D' rest₁ gs₂).1, (mLoopTrace w' D' rest₁ gs₂).2) := by
          conv_lhs => rw [mLoopTrace]
        refine ⟨(2 * (scNatEnc δ).length + 4 + 1) + ((2 * (scNatEnc δ).length + 2) + (stepT + 2)) + restT + 1,
          ?_, ?_⟩
        · rw [htr_unfold]; dsimp only; omega
        · rw [htr_unfold]; dsimp only
          have rAll' := rAll.mono (D' := 0) (S' := B) le_rfl (by simp)
            (max_le (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl))) le_rfl)
          simpa [stIn, hhead, mMergeLoopBody] using rAll'
    | true =>
      cases gs₂ with
      | nil =>
        refine ⟨1, by rw [mLoopTrace]; dsimp only; omega, ?_⟩
        simpa [mLoopTrace, natListEnc, listBitEnc, mInitσ] using
          (RunsWithin.loop_false (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
            (f := fun v => v.2.1) (p := mMergeLoopBody)
            (s := ⟨mInitσ true, mkMStk [] (natListEnc gs₁) (scNatEnc D) [] [] [] [] sOut⟩) rfl).mono
            le_rfl le_rfl (by rw [mWorkSpace]; simp at hB ⊢; omega)
      | cons δ rest₂ =>
        have hhead : (natListEnc (δ :: rest₂)).head?.isSome = true := by
          rw [natListEnc_head?_isSome]; rfl
        have hsplit2 : natListEnc (δ :: rest₂) = doubleBits (scNatEnc δ) ++ [true, false] ++ natListEnc rest₂ := by
          simp [natListEnc, listBitEnc, scNatEnc, List.append_assoc]
        let stIn : Store mergeΓ Mergeσ :=
          ⟨(none, true, false, false, false, true),
            mkMStk (natListEnc (δ :: rest₂)) (natListEnc gs₁) (scNatEnc D) [] [] [] [] sOut⟩
        let st1 : Store mergeΓ Mergeσ :=
          ⟨mInitσ true, mkMStk (natListEnc rest₂) (natListEnc gs₁) (scNatEnc D) (scNatEnc δ).reverse [] [] [] sOut⟩
        have hgs_cons : gapStreamBits (δ :: rest₂) = (scNatEnc δ).length + 1 + gapStreamBits rest₂ := rfl
        have rRd0 : RunsWithin MergeK.kIn MergeK.kOut body (mReadDoubledFrom .kIn) stIn
            (2 * (scNatEnc δ).length + 4) 0 B st1 := by
          have hr := mReadDoubledFrom_kIn_spec body (none, true, false, false, false, true)
            (scNatEnc δ) (natListEnc rest₂) (natListEnc gs₁) (scNatEnc D) [] [] [] sOut B
            (by simp; omega)
          simpa [stIn, st1, hsplit2] using hr
        have rRd := RunsWithin.cond_true (f := fun v => v.2.2.2.2.2) (q := mReadDoubledFrom .kS1) rfl rRd0
        let st2 : Store mergeΓ Mergeσ :=
          ⟨mInitσ true, mkMStk (natListEnc rest₂) (natListEnc gs₁) (scNatEnc D) [] (scNatEnc δ) [] [] sOut⟩
        have rMv : RunsWithin MergeK.kIn MergeK.kOut body
            (transferMapStackProg MergeK.kRev MergeK.kDelta _root_.id mSl) st1
            (2 * (scNatEnc δ).length + 2) 0 B st2 := by
          have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := body)
            MergeK.kRev MergeK.kDelta (by decide) _root_.id mSl st1
          have hcond : (MergeK.kRev ≠ MergeK.kIn ∧ MergeK.kRev ≠ MergeK.kOut) ∨
              MergeK.kDelta = MergeK.kIn ∨ MergeK.kDelta = MergeK.kOut := .inl (by decide)
          have hws : storeWorkSpace MergeK.kIn MergeK.kOut st1 ≤ B := by rw [mWorkSpace]; simp; omega
          have hl : (st1.stk MergeK.kRev).length = (scNatEnc δ).length := by simp [st1, mkMStk]
          simp only [hcond, ↓reduceIte, add_zero, hl] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st1, mkMStk, Function.update]
        rcases mOneStep_amortized body true (natListEnc rest₂) (natListEnc gs₁) sOut D δ B
            (by omega) with ⟨stepT, ham, rStep⟩
        set D' := (borrowStep D δ).2
        set w' := mNextWin true D δ
        set em := mEmitVal D δ
        let sOut' := (doubleBits (scNatEnc em) ++ [true, false]).reverse ++ sOut
        have hD'_len : (scNatEnc D').length ≤ max (scNatEnc D).length (scNatEnc δ).length :=
          borrowStep_len_le D δ
        have rPk := mPeekActive_spec body w' (natListEnc rest₂) (natListEnc gs₁) (scNatEnc D') sOut' B (by omega)
        rcases ih (gs₁.length + rest₂.length) (by simp at hlen; omega) w' D' gs₁ rest₂ sOut' B rfl
            (by omega) with ⟨restT, hrest_am, rRest⟩
        have rBody := rRd.seq (rMv.seq (rStep.seq rPk))
        have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl rBody rRest
        have hout_eq : (natListEnc (mLoopTrace w' D' gs₁ rest₂).1).reverse ++ sOut' =
            (natListEnc (em :: (mLoopTrace w' D' gs₁ rest₂).1)).reverse ++ sOut := by
          simp [sOut', natListEnc, listBitEnc, scNatEnc, List.reverse_append, List.append_assoc]
        rw [hout_eq] at rAll
        have htr_unfold : mLoopTrace true D gs₁ (δ :: rest₂) =
            (em :: (mLoopTrace w' D' gs₁ rest₂).1, (mLoopTrace w' D' gs₁ rest₂).2) := by
          conv_lhs => rw [mLoopTrace]
        refine ⟨(2 * (scNatEnc δ).length + 4 + 1) + ((2 * (scNatEnc δ).length + 2) + (stepT + 2)) + restT + 1,
          ?_, ?_⟩
        · rw [htr_unfold]; dsimp only; omega
        · rw [htr_unfold]; dsimp only
          have rAll' := rAll.mono (D' := 0) (S' := B) le_rfl (by simp)
            (max_le (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl))) le_rfl)
          simpa [stIn, hhead, mMergeLoopBody] using rAll'

/-- Complete `RunsWithin` certificate for `mergeGapRevProg` (Lemma 11):
time `≤ 124 * (gapStreamBits s₁ + gapStreamBits s₂) + 40`, working space `≤ 6 * (gapStreamBits s₁ + gapStreamBits s₂)`. -/
theorem mergeGapRevProg_runsWithin (s₁ s₂ : List ℕ) :
    RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg) mergeGapRevProg
      (initStore MergeK.kIn (mInitσ false) ((pairBitEnc natListEnc natListEnc (s₁, s₂)).map (Equiv.refl Bool)))
      (124 * (gapStreamBits s₁ + gapStreamBits s₂) + 40) 0
      (6 * (gapStreamBits s₁ + gapStreamBits s₂))
      (haltStore MergeK.kOut (mInitσ false) (((natListEnc (mergeTwoGapStreams s₁ s₂)).reverse).map (Equiv.refl Bool))) := by
  set B := 6 * (gapStreamBits s₁ + gapStreamBits s₂)
  have hlen1 : (natListEnc s₁).length = 2 * gapStreamBits s₁ := natListEnc_length_eq s₁
  have hlen2 : (natListEnc s₂).length = 2 * gapStreamBits s₂ := natListEnc_length_eq s₂
  let st0 : Store mergeΓ Mergeσ :=
    ⟨mInitσ false, mkMStk (doubleBits (natListEnc s₁) ++ [true, false] ++ natListEnc s₂) [] [] [] [] [] [] []⟩
  have hst0 : initStore MergeK.kIn (mInitσ false)
      ((pairBitEnc natListEnc natListEnc (s₁, s₂)).map (Equiv.refl Bool)) = st0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkMStk, pairBitEnc]
  let st1 : Store mergeΓ Mergeσ :=
    ⟨mInitσ false, mkMStk (natListEnc s₂) [] [] (natListEnc s₁).reverse [] [] [] []⟩
  have rU1 : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg) (mReadDoubledFrom .kIn)
      st0 (2 * (natListEnc s₁).length + 4) 0 B st1 :=
    mReadDoubledFrom_kIn_spec (fun _ => mergeGapRevProg) (mInitσ false)
      (natListEnc s₁) (natListEnc s₂) [] [] [] [] [] [] B (by simp [B, hlen1]; omega)
  let st2 : Store mergeΓ Mergeσ :=
    ⟨mInitσ false, mkMStk (natListEnc s₂) (natListEnc s₁) [] [] [] [] [] []⟩
  have rU2 : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
      (transferMapStackProg MergeK.kRev MergeK.kS1 _root_.id mSl) st1 (2 * (natListEnc s₁).length + 2) 0 B st2 := by
    have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := fun _ => mergeGapRevProg)
      MergeK.kRev MergeK.kS1 (by decide) _root_.id mSl st1
    have hcond : (MergeK.kRev ≠ MergeK.kIn ∧ MergeK.kRev ≠ MergeK.kOut) ∨
        MergeK.kS1 = MergeK.kIn ∨ MergeK.kS1 = MergeK.kOut := .inl (by decide)
    have hws : storeWorkSpace MergeK.kIn MergeK.kOut st1 ≤ B := by rw [mWorkSpace]; simp [B, hlen1]; omega
    have hl : (st1.stk MergeK.kRev).length = (natListEnc s₁).length := by simp [st1, mkMStk]
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [st1, mkMStk, Function.update]
  let st3 : Store mergeΓ Mergeσ :=
    ⟨(none, (natListEnc s₁).head?.isSome, false, false, false, false),
      mkMStk (natListEnc s₂) (natListEnc s₁) [] [] [] [] [] []⟩
  have rPk1 : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
      (.act (.peek .kS1 (fun _ o => (none, o.isSome, false, false, false, false)) .done)) st2 1 0 B st3 :=
    RunsWithin.act_le _ st2 (by rw [mWorkSpace]; simp [B, hlen1]; omega)
      (by dsimp only [Action.run, st2]; rw [mWorkSpace]; simp [B, hlen1]; omega)
  have hHalt : ∀ L : List ℕ,
      ⟨mInitσ false, mkMStk [] [] [] [] [] [] [] (natListEnc L).reverse⟩ =
      haltStore MergeK.kOut (mInitσ false) (((natListEnc L).reverse).map (Equiv.refl Bool)) := by
    intro L; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkMStk]
  cases s₁ with
  | nil =>
    have hst3 : st3 = ⟨mInitσ false, mkMStk (natListEnc s₂) [] [] [] [] [] [] []⟩ := rfl
    let stEnd : Store mergeΓ Mergeσ := ⟨mInitσ false, mkMStk [] [] [] [] [] [] [] (natListEnc s₂).reverse⟩
    have rTr : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
        (transferMapStackProg MergeK.kIn MergeK.kOut _root_.id mSl) st3 (2 * (natListEnc s₂).length + 2) 0 B stEnd := by
      have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := fun _ => mergeGapRevProg)
        MergeK.kIn MergeK.kOut (by decide) _root_.id mSl st3
      have hcond : (MergeK.kIn ≠ MergeK.kIn ∧ MergeK.kIn ≠ MergeK.kOut) ∨
          MergeK.kOut = MergeK.kIn ∨ MergeK.kOut = MergeK.kOut := .inr (.inr rfl)
      have hws : storeWorkSpace MergeK.kIn MergeK.kOut st3 ≤ B := by rw [mWorkSpace]; simp [natListEnc, listBitEnc]
      have hl : (st3.stk MergeK.kIn).length = (natListEnc s₂).length := rfl
      simp only [hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨by simp [st3, mSl, mInitσ, natListEnc, listBitEnc], ?_⟩)
      funext k; cases k <;> simp [st3, mkMStk, Function.update, natListEnc, listBitEnc]
    have rLd : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
        (.act (.load (fun _ => mInitσ false) .done)) stEnd 1 0 B stEnd :=
      RunsWithin.act_le _ stEnd (by rw [mWorkSpace]; simp) (by dsimp only [Action.run, stEnd]; rw [mWorkSpace]; simp)
    have rCd := RunsWithin.cond_false (f := fun v => v.2.1)
      (p := .seq (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false, false, false)) .done))
        (.cond (fun v => v.2.1)
          (.seq (mReadDoubledFrom .kS1)
            (.seq (transferMapStackProg MergeK.kRev MergeK.kDelta _root_.id mSl)
              (.seq (mReadDoubledFrom .kIn)
                (.seq (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl)
                  (.seq mOneStepProg
                    (.seq mMergeLoopProg
                      (.seq (mEmitRevFrom MergeK.kD)
                        (.seq (.cond (fun v => v.2.2.2.2.2)
                            (transferMapStackProg MergeK.kS1 MergeK.kOut _root_.id mSl)
                            (transferMapStackProg MergeK.kIn MergeK.kOut _root_.id mSl))
                          (.act (.load (fun _ => mInitσ false) .done))))))))))
          (.seq (transferMapStackProg MergeK.kS1 MergeK.kOut _root_.id mSl)
            (.act (.load (fun _ => mInitσ false) .done)))))
      (by simp [st3, natListEnc, listBitEnc]) (rTr.seq rLd)
    rw [hst0, ← hHalt (mergeTwoGapStreams [] s₂)]
    exact (rU1.seq (rU2.seq (rPk1.seq rCd))).mono (by simp [hlen1, hlen2]; omega) (by simp) (by simp)
  | cons x₀ gs₁ =>
    have hhead1 : (natListEnc (x₀ :: gs₁)).head?.isSome = true := by rw [natListEnc_head?_isSome]; rfl
    let st4 : Store mergeΓ Mergeσ :=
      ⟨(none, (natListEnc s₂).head?.isSome, false, false, false, false),
        mkMStk (natListEnc s₂) (natListEnc (x₀ :: gs₁)) [] [] [] [] [] []⟩
    have rPk2 : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
        (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false, false, false)) .done)) st3 1 0 B st4 :=
      RunsWithin.act_le _ st3 (by rw [mWorkSpace]; simp [B, hlen1]; omega)
        (by dsimp only [Action.run, st3]; rw [mWorkSpace]; simp [B, hlen1]; omega)
    cases s₂ with
    | nil =>
      let stEnd : Store mergeΓ Mergeσ :=
        ⟨mInitσ false, mkMStk [] [] [] [] [] [] [] (natListEnc (x₀ :: gs₁)).reverse⟩
      have rTr : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
          (transferMapStackProg MergeK.kS1 MergeK.kOut _root_.id mSl) st4
          (2 * (natListEnc (x₀ :: gs₁)).length + 2) 0 B stEnd := by
        have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := fun _ => mergeGapRevProg)
          MergeK.kS1 MergeK.kOut (by decide) _root_.id mSl st4
        have hcond : (MergeK.kS1 ≠ MergeK.kIn ∧ MergeK.kS1 ≠ MergeK.kOut) ∨
            MergeK.kOut = MergeK.kIn ∨ MergeK.kOut = MergeK.kOut := .inl (by decide)
        have hws : storeWorkSpace MergeK.kIn MergeK.kOut st4 ≤ B := by rw [mWorkSpace]; simp [B, hlen1]; omega
        have hl : (st4.stk MergeK.kS1).length = (natListEnc (x₀ :: gs₁)).length := rfl
        simp only [hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨by simp [st4, mSl, mInitσ, natListEnc, listBitEnc], ?_⟩)
        funext k; cases k <;> simp [st4, mkMStk, Function.update, natListEnc, listBitEnc]
      have rLd : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
          (.act (.load (fun _ => mInitσ false) .done)) stEnd 1 0 B stEnd :=
        RunsWithin.act_le _ stEnd (by rw [mWorkSpace]; simp) (by dsimp only [Action.run, stEnd]; rw [mWorkSpace]; simp)
      have rCd2 := RunsWithin.cond_false (f := fun v => v.2.1)
        (p := .seq (mReadDoubledFrom .kS1)
          (.seq (transferMapStackProg MergeK.kRev MergeK.kDelta _root_.id mSl)
            (.seq (mReadDoubledFrom .kIn)
              (.seq (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl)
                (.seq mOneStepProg
                  (.seq mMergeLoopProg
                    (.seq (mEmitRevFrom MergeK.kD)
                      (.seq (.cond (fun v => v.2.2.2.2.2)
                          (transferMapStackProg MergeK.kS1 MergeK.kOut _root_.id mSl)
                          (transferMapStackProg MergeK.kIn MergeK.kOut _root_.id mSl))
                        (.act (.load (fun _ => mInitσ false) .done))))))))))
        (by simp [st4, natListEnc, listBitEnc]) (rTr.seq rLd)
      have rCd1 := RunsWithin.cond_true (f := fun v => v.2.1)
        (q := .seq (transferMapStackProg MergeK.kIn MergeK.kOut _root_.id mSl)
          (.act (.load (fun _ => mInitσ false) .done)))
        (by simp [st3, hhead1]) (rPk2.seq rCd2)
      rw [hst0, ← hHalt (mergeTwoGapStreams (x₀ :: gs₁) [])]
      exact (rU1.seq (rU2.seq (rPk1.seq rCd1))).mono (by simp [hlen1]; omega) (by simp) (by simp)
    | cons y₀ gs₂ =>
      have hhead2 : (natListEnc (y₀ :: gs₂)).head?.isSome = true := by rw [natListEnc_head?_isSome]; rfl
      have hsp1 : natListEnc (x₀ :: gs₁) = doubleBits (scNatEnc x₀) ++ [true, false] ++ natListEnc gs₁ := by
        simp [natListEnc, listBitEnc, scNatEnc, List.append_assoc]
      have hsp2 : natListEnc (y₀ :: gs₂) = doubleBits (scNatEnc y₀) ++ [true, false] ++ natListEnc gs₂ := by
        simp [natListEnc, listBitEnc, scNatEnc, List.append_assoc]
      have hgb1 : gapStreamBits (x₀ :: gs₁) = (scNatEnc x₀).length + 1 + gapStreamBits gs₁ := rfl
      have hgb2 : gapStreamBits (y₀ :: gs₂) = (scNatEnc y₀).length + 1 + gapStreamBits gs₂ := rfl
      have hlen1' : (natListEnc gs₁).length = 2 * gapStreamBits gs₁ := natListEnc_length_eq gs₁
      -- 1. Read `x₀` from `kS1 → kRev → kDelta`
      let st5 : Store mergeΓ Mergeσ :=
        ⟨mInitσ false, mkMStk (natListEnc (y₀ :: gs₂)) (natListEnc gs₁) [] (scNatEnc x₀).reverse [] [] [] []⟩
      have rX1 : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg) (mReadDoubledFrom .kS1) st4
          (2 * (scNatEnc x₀).length + 4) 0 B st5 := by
        have hr := mReadDoubledFrom_kS1_spec (fun _ => mergeGapRevProg)
          (none, (natListEnc (y₀ :: gs₂)).head?.isSome, false, false, false, false)
          (natListEnc (y₀ :: gs₂)) (scNatEnc x₀) (natListEnc gs₁) [] [] [] [] [] B (by simp [B, hlen1', hgb1]; omega)
        simpa [st4, st5, hsp1] using hr
      let st6 : Store mergeΓ Mergeσ :=
        ⟨mInitσ false, mkMStk (natListEnc (y₀ :: gs₂)) (natListEnc gs₁) [] [] (scNatEnc x₀) [] [] []⟩
      have rX2 : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
          (transferMapStackProg MergeK.kRev MergeK.kDelta _root_.id mSl) st5
          (2 * (scNatEnc x₀).length + 2) 0 B st6 := by
        have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := fun _ => mergeGapRevProg)
          MergeK.kRev MergeK.kDelta (by decide) _root_.id mSl st5
        have hcond : (MergeK.kRev ≠ MergeK.kIn ∧ MergeK.kRev ≠ MergeK.kOut) ∨
            MergeK.kDelta = MergeK.kIn ∨ MergeK.kDelta = MergeK.kOut := .inl (by decide)
        have hws : storeWorkSpace MergeK.kIn MergeK.kOut st5 ≤ B := by rw [mWorkSpace]; simp [B, hlen1', hgb1]; omega
        have hl : (st5.stk MergeK.kRev).length = (scNatEnc x₀).length := by simp [st5, mkMStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st5, mkMStk, Function.update]
      -- 2. Read `y₀` from `kIn → kRev → kD`
      let st7 : Store mergeΓ Mergeσ :=
        ⟨mInitσ false, mkMStk (natListEnc gs₂) (natListEnc gs₁) [] (scNatEnc y₀).reverse (scNatEnc x₀) [] [] []⟩
      have rY1 : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg) (mReadDoubledFrom .kIn) st6
          (2 * (scNatEnc y₀).length + 4) 0 B st7 := by
        have hr := mReadDoubledFrom_kIn_spec (fun _ => mergeGapRevProg) (mInitσ false)
          (scNatEnc y₀) (natListEnc gs₂) (natListEnc gs₁) [] (scNatEnc x₀) [] [] [] B
          (by simp [B, hlen1', hgb1, hgb2]; omega)
        simpa [st6, st7, hsp2, mInitσ] using hr
      let st8 : Store mergeΓ Mergeσ :=
        ⟨mInitσ false, mkMStk (natListEnc gs₂) (natListEnc gs₁) (scNatEnc y₀) [] (scNatEnc x₀) [] [] []⟩
      have rY2 : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
          (transferMapStackProg MergeK.kRev MergeK.kD _root_.id mSl) st7
          (2 * (scNatEnc y₀).length + 2) 0 B st8 := by
        have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := fun _ => mergeGapRevProg)
          MergeK.kRev MergeK.kD (by decide) _root_.id mSl st7
        have hcond : (MergeK.kRev ≠ MergeK.kIn ∧ MergeK.kRev ≠ MergeK.kOut) ∨
            MergeK.kD = MergeK.kIn ∨ MergeK.kD = MergeK.kOut := .inl (by decide)
        have hws : storeWorkSpace MergeK.kIn MergeK.kOut st7 ≤ B := by
          rw [mWorkSpace]; simp [B, hlen1', hgb1, hgb2]; omega
        have hl : (st7.stk MergeK.kRev).length = (scNatEnc y₀).length := by simp [st7, mkMStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st7, mkMStk, Function.update]
      -- 3. Initial `mOneStepProg` on `(D = y₀, δ = x₀)`
      rcases mOneStep_amortized (fun _ => mergeGapRevProg) false (natListEnc gs₂) (natListEnc gs₁) [] y₀ x₀ B
          (by simp [B, hlen1', hgb1, hgb2]; omega) with ⟨stepT0, ham0, rStep0⟩
      set D0 := (borrowStep y₀ x₀).2
      set w0 := mNextWin false y₀ x₀
      set em0 := mEmitVal y₀ x₀
      let sOut0 := (doubleBits (scNatEnc em0) ++ [true, false]).reverse ++ []
      have hD0_len : (scNatEnc D0).length ≤ max (scNatEnc y₀).length (scNatEnc x₀).length :=
        borrowStep_len_le y₀ x₀
      -- 4. `mMergeLoopProg`
      have rPkL := mPeekActive_spec (fun _ => mergeGapRevProg) w0 (natListEnc gs₂) (natListEnc gs₁)
        (scNatEnc D0) sOut0 B (by simp [B, hlen1', hgb1, hgb2]; omega)
      rcases mMergeLoopInner_amortized (fun _ => mergeGapRevProg) (gs₁.length + gs₂.length) w0 D0 gs₁ gs₂ sOut0 B
          rfl (by simp [B, hlen1', hgb1, hgb2]; omega) with ⟨loopT, hloop_am, rLoop⟩
      set tr := mLoopTrace w0 D0 gs₁ gs₂
      have htr := mLoopTrace_eq_mergeGapLoop w0 D0 gs₁ gs₂
      dsimp only [tr] at htr
      -- 5. Final emit `D_fin` + transfer losing stream + reset `mInitσ false`
      let stAfterLoop : Store mergeΓ Mergeσ :=
        ⟨mInitσ tr.2.1, mkMStk (natListEnc tr.2.2.2.2) (natListEnc tr.2.2.2.1) (scNatEnc tr.2.2.1) [] [] [] []
          ((natListEnc tr.1).reverse ++ sOut0)⟩
      let sOutFin1 := (doubleBits (scNatEnc tr.2.2.1) ++ [true, false]).reverse ++ ((natListEnc tr.1).reverse ++ sOut0)
      let stAfterEm : Store mergeΓ Mergeσ :=
        ⟨mInitσ tr.2.1, mkMStk (natListEnc tr.2.2.2.2) (natListEnc tr.2.2.2.1) [] [] [] [] [] sOutFin1⟩
      have hws_afterLoop : storeWorkSpace MergeK.kIn MergeK.kOut stAfterLoop ≤ B :=
        rLoop.end_le_space
      have rEmFin : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg) (mEmitRevFrom MergeK.kD)
          stAfterLoop (2 * (scNatEnc tr.2.2.1).length + 3) 0 B stAfterEm := by
        have hr := mEmitRevFrom_spec (fun _ => mergeGapRevProg) MergeK.kD (by decide) stAfterLoop B hws_afterLoop
        have hl : (stAfterLoop.stk MergeK.kD).length = (scNatEnc tr.2.2.1).length := rfl
        rw [hl] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [stAfterLoop, sOutFin1, mkMStk, Function.update]
      let remLose := if tr.2.1 then tr.2.2.2.1 else tr.2.2.2.2
      let stAfterTr : Store mergeΓ Mergeσ :=
        ⟨mInitσ tr.2.1, mkMStk [] [] [] [] [] [] [] ((natListEnc remLose).reverse ++ sOutFin1)⟩
      have rFlush : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
          (.cond (fun v => v.2.2.2.2.2)
            (transferMapStackProg MergeK.kS1 MergeK.kOut _root_.id mSl)
            (transferMapStackProg MergeK.kIn MergeK.kOut _root_.id mSl))
          stAfterEm (2 * (natListEnc remLose).length + 3) 0 B stAfterTr := by
        cases hw : tr.2.1 with
        | false =>
          have hrem1 : tr.2.2.2.1 = [] := by simpa [tr, hw] using htr.1
          have hrl : remLose = tr.2.2.2.2 := by simp [remLose, hw]
          have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := fun _ => mergeGapRevProg)
            MergeK.kIn MergeK.kOut (by decide) _root_.id mSl stAfterEm
          have hcond : (MergeK.kIn ≠ MergeK.kIn ∧ MergeK.kIn ≠ MergeK.kOut) ∨
              MergeK.kOut = MergeK.kIn ∨ MergeK.kOut = MergeK.kOut := .inr (.inr rfl)
          have hws : storeWorkSpace MergeK.kIn MergeK.kOut stAfterEm ≤ B := by
            rw [mWorkSpace]; simp [hrem1, natListEnc, listBitEnc]
          have hl : (stAfterEm.stk MergeK.kIn).length = (natListEnc remLose).length := by simp [stAfterEm, mkMStk, hrl]
          simp only [hl] at hr
          have rT : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
              (transferMapStackProg MergeK.kIn MergeK.kOut _root_.id mSl) stAfterEm
              (2 * (natListEnc remLose).length + 2) 0 B stAfterTr := by
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [stAfterEm, mkMStk, Function.update, hrem1, hrl, natListEnc, listBitEnc]
          exact RunsWithin.cond_false (f := fun v => v.2.2.2.2.2) (by simp [stAfterEm, mInitσ, hw]) rT
        | true =>
          have hrem2 : tr.2.2.2.2 = [] := by simpa [tr, hw] using htr.1
          have hrl : remLose = tr.2.2.2.1 := by simp [remLose, hw]
          have hr := transferMapStackProg_spec (k₀ := MergeK.kIn) (k₁ := MergeK.kOut) (body := fun _ => mergeGapRevProg)
            MergeK.kS1 MergeK.kOut (by decide) _root_.id mSl stAfterEm
          have hcond : (MergeK.kS1 ≠ MergeK.kIn ∧ MergeK.kS1 ≠ MergeK.kOut) ∨
              MergeK.kOut = MergeK.kIn ∨ MergeK.kOut = MergeK.kOut := .inl (by decide)
          have hws : storeWorkSpace MergeK.kIn MergeK.kOut stAfterEm ≤ B := rEmFin.end_le_space
          have hl : (stAfterEm.stk MergeK.kS1).length = (natListEnc remLose).length := by simp [stAfterEm, mkMStk, hrl]
          simp only [hl] at hr
          have rT : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
              (transferMapStackProg MergeK.kS1 MergeK.kOut _root_.id mSl) stAfterEm
              (2 * (natListEnc remLose).length + 2) 0 B stAfterTr := by
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [stAfterEm, mkMStk, Function.update, hrem2, hrl, natListEnc, listBitEnc]
          exact RunsWithin.cond_true (f := fun v => v.2.2.2.2.2) (by simp [stAfterEm, mInitσ, hw]) rT
      let stEnd : Store mergeΓ Mergeσ :=
        ⟨mInitσ false, mkMStk [] [] [] [] [] [] [] ((natListEnc remLose).reverse ++ sOutFin1)⟩
      have rLd : RunsWithin MergeK.kIn MergeK.kOut (fun _ => mergeGapRevProg)
          (.act (.load (fun _ => mInitσ false) .done)) stAfterTr 1 0 B stEnd :=
        RunsWithin.act_le _ stAfterTr (by rw [mWorkSpace]; simp) (by dsimp only [Action.run, stAfterTr]; rw [mWorkSpace]; simp)
      have hout_final : (natListEnc remLose).reverse ++ sOutFin1 =
          (natListEnc (mergeTwoGapStreams (x₀ :: gs₁) (y₀ :: gs₂))).reverse := by
        have hmerge_eq : em0 :: (tr.1 ++ tr.2.2.1 :: remLose) = mergeTwoGapStreams (x₀ :: gs₁) (y₀ :: gs₂) := by
          have hloop_eq : tr.1 ++ tr.2.2.1 :: remLose = mergeGapLoop w0 D0 gs₁ gs₂ := htr.2.1
          rw [hloop_eq]
          simp only [mergeTwoGapStreams, em0, w0, D0, mEmitVal, mNextWin, borrowStep]
          split_ifs with hxy <;> rfl
        rw [← hmerge_eq]
        simp [sOutFin1, sOut0, natListEnc, listBitEnc, listBitEnc_append, scNatEnc,
          List.reverse_append, List.append_assoc]
      have hpot_y0 : borrowPot 28 y₀ ≤ 56 * (scNatEnc y₀).length := by
        have := borrowPot_le 28 y₀; omega
      have hpot_fin : 2 * (scNatEnc tr.2.2.1).length ≤ borrowPot 28 tr.2.2.1 := by
        unfold borrowPot; omega
      have hrem_bits : (natListEnc remLose).length ≤ 2 * (gapStreamBits gs₁ + gapStreamBits gs₂) := by
        rw [natListEnc_length_eq]
        have hle : gapStreamBits tr.2.2.2.1 + gapStreamBits tr.2.2.2.2 ≤ gapStreamBits gs₁ + gapStreamBits gs₂ := htr.2.2
        dsimp only [remLose]
        split_ifs <;> omega
      have rBoth := rX1.seq (rX2.seq (rY1.seq (rY2.seq (rStep0.seq ((rPkL.seq rLoop).seq (rEmFin.seq (rFlush.seq rLd)))))))
      have rCd2 := RunsWithin.cond_true (f := fun v => v.2.1)
        (q := .seq (transferMapStackProg MergeK.kS1 MergeK.kOut _root_.id mSl)
          (.act (.load (fun _ => mInitσ false) .done)))
        (by simp [st4, hhead2]) rBoth
      have rCd1 := RunsWithin.cond_true (f := fun v => v.2.1)
        (q := .seq (transferMapStackProg MergeK.kIn MergeK.kOut _root_.id mSl)
          (.act (.load (fun _ => mInitσ false) .done)))
        (by simp [st3, hhead1]) (rPk2.seq rCd2)
      have rFull := rU1.seq (rU2.seq (rPk1.seq rCd1))
      rw [hst0, ← hHalt (mergeTwoGapStreams (x₀ :: gs₁) (y₀ :: gs₂))]
      have hstEnd_eq : stEnd = ⟨mInitσ false, mkMStk [] [] [] [] [] [] []
          (natListEnc (mergeTwoGapStreams (x₀ :: gs₁) (y₀ :: gs₂))).reverse⟩ := by
        simp only [stEnd, hout_final]
      rw [hstEnd_eq] at rFull
      exact rFull.mono (by omega) (by simp) (by simp)

/-- Reversed-output amortized borrow-counter two-stream gap merger (Lemma 11). -/
noncomputable def tmMergeTwoGapStreamsRev :
    TM2Spec (pairBitEnc natListEnc natListEnc) (fun L => (natListEnc L).reverse)
      (fun p => mergeTwoGapStreams p.1 p.2) :=
  TM2Spec.of_stackProg
    (K := MergeK) (Γ := mergeΓ) (σ := Mergeσ) (P := Unit)
    (pairBitEnc natListEnc natListEnc) (fun L => (natListEnc L).reverse)
    (fun p => mergeTwoGapStreams p.1 p.2)
    .kIn .kOut (mInitσ false) (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => mergeGapRevProg) ()
    (fun _ => mergeGapRevProg_noPush)
    (fun _ => mergeGapRevProg_noPop)
    (fun p => 124 * (gapStreamBits p.1 + gapStreamBits p.2) + 40)
    0
    (fun p => 6 * (gapStreamBits p.1 + gapStreamBits p.2))
    (fun p => mergeGapRevProg_runsWithin p.1 p.2)

/-- **Lemma 11 Machine (`tmMergeTwoGapStreams`):**
Merges two gap-encoded ascending streams `(s₁, s₂)` on `Turing.FinTM2` in amortized
`O(gapStreamBits s₁ + gapStreamBits s₂ + 1)` bit operations (NO `|X| * m` factor!) and
`O(gapStreamBits s₁ + gapStreamBits s₂ + 1)` space! -/
noncomputable def tmMergeTwoGapStreams :
    TM2Spec (pairBitEnc natListEnc natListEnc) natListEnc
      (fun p => mergeTwoGapStreams p.1 p.2) :=
  TM2Spec.comp tmMergeTwoGapStreamsRev (tmRevBoolList natListEnc)

lemma gapStreamBits_mergeTwoGapStreams_le (s₁ s₂ : List ℕ) :
    gapStreamBits (mergeTwoGapStreams s₁ s₂) ≤ 2 * (gapStreamBits s₁ + gapStreamBits s₂) := by
  have haux : ∀ (n : ℕ) (w : Bool) (D : ℕ) (gs₁ gs₂ : List ℕ),
      gs₁.length + gs₂.length = n →
      gapStreamBits (mergeGapLoop w D gs₁ gs₂) ≤ (scNatEnc D).length + 1 + 2 * (gapStreamBits gs₁ + gapStreamBits gs₂) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w D gs₁ gs₂ hlen
      cases w with
      | false =>
        cases gs₁ with
        | nil => simp [mergeGapLoop, gapStreamBits_cons, gapStreamBits_nil]; omega
        | cons δ rest₁ =>
          simp only [mergeGapLoop]
          split_ifs with hle
          · rw [gapStreamBits_cons, gapStreamBits_cons]
            have hrec := ih (rest₁.length + gs₂.length) (by simp at hlen; omega) false (D - δ) rest₁ gs₂ rfl
            have hD' : (scNatEnc (D - δ)).length ≤ (scNatEnc D).length := scNatEnc_length_mono (Nat.sub_le D δ)
            omega
          · rw [gapStreamBits_cons, gapStreamBits_cons]
            have hrec := ih (rest₁.length + gs₂.length) (by simp at hlen; omega) true (δ - D) rest₁ gs₂ rfl
            have hD' : (scNatEnc (δ - D)).length ≤ (scNatEnc δ).length := scNatEnc_length_mono (Nat.sub_le δ D)
            omega
      | true =>
        cases gs₂ with
        | nil => simp [mergeGapLoop, gapStreamBits_cons, gapStreamBits_nil]; omega
        | cons δ rest₂ =>
          simp only [mergeGapLoop]
          split_ifs with hle
          · rw [gapStreamBits_cons, gapStreamBits_cons]
            have hrec := ih (gs₁.length + rest₂.length) (by simp at hlen; omega) true (D - δ) gs₁ rest₂ rfl
            have hD' : (scNatEnc (D - δ)).length ≤ (scNatEnc D).length := scNatEnc_length_mono (Nat.sub_le D δ)
            omega
          · rw [gapStreamBits_cons, gapStreamBits_cons]
            have hrec := ih (gs₁.length + rest₂.length) (by simp at hlen; omega) false (δ - D) gs₁ rest₂ rfl
            have hD' : (scNatEnc (δ - D)).length ≤ (scNatEnc δ).length := scNatEnc_length_mono (Nat.sub_le δ D)
            omega
  cases s₁ with
  | nil => simp [mergeTwoGapStreams, gapStreamBits_nil]; omega
  | cons x₀ gs₁ =>
    cases s₂ with
    | nil => simp [mergeTwoGapStreams, gapStreamBits_nil]; omega
    | cons y₀ gs₂ =>
      simp only [mergeTwoGapStreams]
      split_ifs with hle
      · rw [gapStreamBits_cons, gapStreamBits_cons, gapStreamBits_cons]
        have h1 := haux (gs₁.length + gs₂.length) false (y₀ - x₀) gs₁ gs₂ rfl
        have hD : (scNatEnc (y₀ - x₀)).length ≤ (scNatEnc y₀).length := scNatEnc_length_mono (Nat.sub_le y₀ x₀)
        omega
      · rw [gapStreamBits_cons, gapStreamBits_cons, gapStreamBits_cons]
        have h1 := haux (gs₁.length + gs₂.length) true (x₀ - y₀) gs₁ gs₂ rfl
        have hD : (scNatEnc (x₀ - y₀)).length ≤ (scNatEnc x₀).length := scNatEnc_length_mono (Nat.sub_le x₀ y₀)
        omega

/-- **Lemma 11 Amortized Time Bound on `FinTM2`:**
`tmMergeTwoGapStreams.timeOf (s₁, s₂) ≤ 340 * (gapStreamBits s₁ + gapStreamBits s₂ + 1)` —
strictly linear in combined gap-stream bit length with NO `|X| * m` factor! -/
theorem tmMergeTwoGapStreams_timeOf_le (s₁ s₂ : List ℕ) :
    tmMergeTwoGapStreams.timeOf (s₁, s₂) ≤
      340 * (gapStreamBits s₁ + gapStreamBits s₂ + 1) := by
  have hcomp := tm2Spec_comp_timeOf tmMergeTwoGapStreamsRev (tmRevBoolList natListEnc) (s₁, s₂)
  change tmMergeTwoGapStreams.timeOf (s₁, s₂) = _ at hcomp
  rw [hcomp]
  dsimp only [id_eq]
  have h1 : tmMergeTwoGapStreamsRev.timeOf (s₁, s₂) = 124 * (gapStreamBits s₁ + gapStreamBits s₂) + 42 := rfl
  have h2 : (tmRevBoolList natListEnc).timeOf (mergeTwoGapStreams s₁ s₂) =
      2 * (natListEnc (mergeTwoGapStreams s₁ s₂)).length + 4 := rfl
  have hin : (pairBitEnc natListEnc natListEnc (s₁, s₂)).length =
      4 * gapStreamBits s₁ + 2 + 2 * gapStreamBits s₂ := by
    rw [pairBitEnc_length]; dsimp only
    rw [natListEnc_length_eq, natListEnc_length_eq]; omega
  have hout : (natListEnc (mergeTwoGapStreams s₁ s₂)).length ≤ 4 * (gapStreamBits s₁ + gapStreamBits s₂) := by
    rw [natListEnc_length_eq]; have := gapStreamBits_mergeTwoGapStreams_le s₁ s₂; omega
  rw [h1, h2, hin, List.length_reverse]
  omega

/-- **Lemma 11 Space Bound on `FinTM2`:**
`tmMergeTwoGapStreams.spaceOf (s₁, s₂) ≤ 44 * (gapStreamBits s₁ + gapStreamBits s₂ + 1)`. -/
theorem tmMergeTwoGapStreams_spaceOf_le (s₁ s₂ : List ℕ) :
    tmMergeTwoGapStreams.spaceOf (s₁, s₂) ≤
      44 * (gapStreamBits s₁ + gapStreamBits s₂ + 1) := by
  have hcomp := tm2Spec_comp_spaceOf_le tmMergeTwoGapStreamsRev (tmRevBoolList natListEnc) (s₁, s₂)
  dsimp only [id_eq] at hcomp
  have hin : (pairBitEnc natListEnc natListEnc (s₁, s₂)).length =
      4 * gapStreamBits s₁ + 2 + 2 * gapStreamBits s₂ := by
    rw [pairBitEnc_length]; dsimp only
    rw [natListEnc_length_eq, natListEnc_length_eq]; omega
  have hout : (natListEnc (mergeTwoGapStreams s₁ s₂)).length ≤ 4 * (gapStreamBits s₁ + gapStreamBits s₂) := by
    rw [natListEnc_length_eq]; have := gapStreamBits_mergeTwoGapStreams_le s₁ s₂; omega
  have h1 : tmMergeTwoGapStreamsRev.spaceOf (s₁, s₂) ≤ 14 * (gapStreamBits s₁ + gapStreamBits s₂) + 3 := by
    change 6 * (gapStreamBits s₁ + gapStreamBits s₂) + 0 + 1 +
      (pairBitEnc natListEnc natListEnc (s₁, s₂)).length +
      (natListEnc (mergeTwoGapStreams s₁ s₂)).reverse.length ≤ _
    rw [hin, List.length_reverse]; omega
  have h2 : (tmRevBoolList natListEnc).spaceOf (mergeTwoGapStreams s₁ s₂) ≤
      8 * (gapStreamBits s₁ + gapStreamBits s₂) + 1 := by
    rw [tmRevBoolList_spaceOf]; omega
  rw [hin, List.length_reverse] at hcomp
  change (TM2Spec.comp tmMergeTwoGapStreamsRev (tmRevBoolList natListEnc)).spaceOf (s₁, s₂) ≤ _
  omega

/-! ## Section 3: Linear-Pass `FamK` Combinators & Multi-Run Gap Tree Merge (`tmMergeGapRuns`) -/

/-! ### 3.1 Reusable `FamK` Double-Block Helpers -/

section FamBoolHelpers

variable {HostK P : Type} [DecidableEq HostK] [Fintype HostK]
variable {subs : Unit → FinTM2}

/-- Host register `(opt, flag, tag)` for `FamK`-based linear-pass streaming machines. -/
private abbrev FamHostσ := Option Bool × Bool × Bool

private def fhInit : FamHostσ := (none, false, false)

private def fhSl : Slot FamHostσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

/-- Unpack `doubleBits l ++ [true, false]` from host stack `.inl src` onto host stack `.inl dst`
as `l.reverse ++ dst₀` inside any `FamK HostK subs` machine. -/
private def famDecodeDoubleProg (src dst : HostK) :
    Prog P (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
  let stepAct : Action (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
    .pop (.inl src) (fun v o => ((v.1.1, v.1.2.1, o.getD true), v.2))
      (.pop (.inl src) (fun v o => ((o, !v.1.2.2, v.1.2.2), v.2))
        (.branch (fun v => v.1.2.1)
          (.push (.inl dst) (fun v => v.1.1.getD false)
            (.load (fun v => ((none, true, false), v.2)) .done))
          (.load (fun v => (fhInit, v.2)) .done)))
  .seq (.act (.load (fun v => ((none, true, false), v.2)) .done))
       (.loop (fun v => v.1.2.1) (.act stepAct))

omit [DecidableEq HostK] [Fintype HostK] in
private lemma famDecodeDoubleProg_noPush (src dst k : HostK) (hne : dst ≠ k) :
    (famDecodeDoubleProg (P := P) (subs := subs) src dst).noPush (.inl k) :=
  ⟨trivial, ⟨⟨by intro h; exact hne (Sum.inl.inj h), trivial⟩, trivial⟩⟩

omit [DecidableEq HostK] [Fintype HostK] in
private lemma famDecodeDoubleProg_noPop (src dst k : HostK) (hne : src ≠ k) :
    (famDecodeDoubleProg (P := P) (subs := subs) src dst).noPop (.inl k) :=
  ⟨trivial, ⟨by intro h; exact hne (Sum.inl.inj h),
    ⟨by intro h; exact hne (Sum.inl.inj h), ⟨trivial, trivial⟩⟩⟩⟩

private lemma famDecodeDoubleProg_spec {k₀ k₁ : HostK}
    {body : P → Prog P (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs)}
    (src dst : HostK) (hne : src ≠ dst)
    (v0 : FamHostσ) (hostStk : ∀ _k : HostK, List Bool)
    (subStk : ∀ i : Unit, ∀ j : (subs i).K, List ((subs i).Γ j))
    (l rest : List Bool) (hsrc : hostStk src = doubleBits l ++ [true, false] ++ rest)
    (B : ℕ)
    (hB : storeWorkSpace (.inl k₀) (.inl k₁)
        (⟨(v0, none), combineFamStk subs hostStk subStk⟩ : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs)) +
        l.length ≤ B) :
    RunsWithin (.inl k₀) (.inl k₁) body (famDecodeDoubleProg (subs := subs) src dst)
      ⟨(v0, none), combineFamStk subs hostStk subStk⟩ (2 * l.length + 4) 0 B
      ⟨(fhInit, none), combineFamStk subs
        (Function.update (Function.update hostStk src rest) dst (l.reverse ++ hostStk dst)) subStk⟩ := by
  let _ := (subs ()).kDecidableEq
  let _ := (subs ()).kFin
  let stepAct : Action (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
    .pop (.inl src) (fun v o => ((v.1.1, v.1.2.1, o.getD true), v.2))
      (.pop (.inl src) (fun v o => ((o, !v.1.2.2, v.1.2.2), v.2))
        (.branch (fun v => v.1.2.1)
          (.push (.inl dst) (fun v => v.1.1.getD false)
            (.load (fun v => ((none, true, false), v.2)) .done))
          (.load (fun v => (fhInit, v.2)) .done)))
  let s0 : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(v0, none), combineFamStk subs hostStk subStk⟩
  have hws_upd : ∀ (v : FamHostσ) (rem acc : List Bool),
      rem.length ≤ (doubleBits l ++ [true, false]).length → acc.length ≤ l.length →
      storeWorkSpace (.inl k₀) (.inl k₁)
        (⟨(v, none), combineFamStk subs
          (Function.update (Function.update hostStk src (rem ++ rest)) dst (acc ++ hostStk dst)) subStk⟩ :
          Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs)) ≤ B := by
    intro v rem acc hrem hacc
    have hsrclen : (hostStk src).length = (doubleBits l ++ [true, false]).length + rest.length := by
      rw [hsrc, List.length_append]
    let st1 : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(v, none), Function.update s0.stk (.inl src) (rem ++ rest)⟩
    have hw1 : storeWorkSpace (.inl k₀) (.inl k₁) st1 ≤ storeWorkSpace (.inl k₀) (.inl k₁) s0 :=
      storeWorkSpace_update_of_le s0 (v, none) (.inl src) (rem ++ rest) (by
        change (rem ++ rest).length ≤ (hostStk src).length; rw [List.length_append, hsrclen]; omega)
    have hstk_eq : combineFamStk subs
        (Function.update (Function.update hostStk src (rem ++ rest)) dst (acc ++ hostStk dst)) subStk =
        Function.update st1.stk (.inl dst) (acc ++ hostStk dst) := by
      funext k
      cases k with
      | inr p => simp [combineFamStk, st1, s0, Function.update]
      | inl j =>
        by_cases hjd : j = dst
        · subst hjd; simp [combineFamStk, Function.update]
        · by_cases hjs : j = src
          · subst hjs; simp [combineFamStk, st1, Function.update, hne]
          · simp [combineFamStk, st1, s0, Function.update, hjd, hjs]
    rw [hstk_eq]
    by_cases hdst0 : dst = k₀
    · subst hdst0; rw [storeWorkSpace_update_k0]; dsimp only [s0] at hw1 hB; omega
    · by_cases hdst1 : dst = k₁
      · subst hdst1; rw [storeWorkSpace_update_k1]; dsimp only [s0] at hw1 hB; omega
      · have hw2 := storeWorkSpace_update_work (k₀ := .inl k₀) (k₁ := .inl k₁) st1 (v, none)
          (k := .inl dst) (by intro h; exact hdst0 (Sum.inl.inj h)) (by intro h; exact hdst1 (Sum.inl.inj h))
          (acc ++ hostStk dst)
        have hst1_dst : st1.stk (.inl dst) = hostStk dst := by
          simp [st1, s0, combineFamStk, Function.update, Ne.symm hne]
        rw [hst1_dst, List.length_append] at hw2
        dsimp only [s0] at hw1 hB
        omega
  have hloop : ∀ (xs acc : List Bool),
      xs.length + acc.length = l.length →
      RunsWithin (.inl k₀) (.inl k₁) body (.loop (fun v => v.1.2.1) (.act stepAct))
        ⟨((none, true, false), none), combineFamStk subs
          (Function.update (Function.update hostStk src (doubleBits xs ++ [true, false] ++ rest))
            dst (acc ++ hostStk dst)) subStk⟩
        (2 * xs.length + 3) 0 B
        ⟨(fhInit, none), combineFamStk subs
          (Function.update (Function.update hostStk src rest)
            dst ((xs.reverse ++ acc) ++ hostStk dst)) subStk⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hsum
      let stIn : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((none, true, false), none), combineFamStk subs
          (Function.update (Function.update hostStk src ([true, false] ++ rest)) dst (acc ++ hostStk dst)) subStk⟩
      let stOut : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (Function.update (Function.update hostStk src rest) dst (acc ++ hostStk dst)) subStk⟩
      have hrun : stepAct.run stIn = stOut := by
        dsimp only [stepAct, Action.run, stIn]
        simp only [combineFamStk, Function.update_of_ne hne, Function.update_self,
          List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k with
        | inr p => simp [combineFamStk, Function.update]
        | inl j =>
          by_cases hjd : j = dst
          · subst hjd; simp [combineFamStk, Function.update, Ne.symm hne]
          · by_cases hjs : j = src
            · subst hjs; simp [combineFamStk, Function.update, hne]
            · simp [combineFamStk, Function.update, hjd, hjs]
      have hw1 := hws_upd (none, true, false) [true, false] acc (by simp [doubleBits_length]) (by simp at hsum; omega)
      have hw2 : storeWorkSpace (.inl k₀) (.inl k₁) stOut ≤ B := by
        simpa [stOut] using hws_upd fhInit [] acc (by simp) (by simp at hsum; omega)
      have r1 : RunsWithin (.inl k₀) (.inl k₁) body (.act stepAct) stIn 1 0 B stOut := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn hw1 (by rw [hrun]; exact hw2)
      have r2 : RunsWithin (.inl k₀) (.inl k₁) body (.loop (fun v => v.1.2.1) (.act stepAct)) stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl hw2
      simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.1.2.1) rfl r1 r2).mono
        (by simp) (by simp) (by simp)
    | cons b bs ih =>
      intro acc hsum
      let stIn : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((none, true, false), none), combineFamStk subs
          (Function.update (Function.update hostStk src (false :: b :: (doubleBits bs ++ [true, false] ++ rest)))
            dst (acc ++ hostStk dst)) subStk⟩
      let stNext : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((none, true, false), none), combineFamStk subs
          (Function.update (Function.update hostStk src (doubleBits bs ++ [true, false] ++ rest))
            dst ((b :: acc) ++ hostStk dst)) subStk⟩
      have hrun : stepAct.run stIn = stNext := by
        dsimp only [stepAct, Action.run, stIn]
        simp only [combineFamStk, Function.update_of_ne hne, Function.update_self,
          List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k with
        | inr p => simp [combineFamStk, Function.update]
        | inl j =>
          by_cases hjd : j = dst
          · subst hjd; simp [combineFamStk, Function.update, Ne.symm hne]
          · by_cases hjs : j = src
            · subst hjs; simp [combineFamStk, Function.update, hne]
            · simp [combineFamStk, Function.update, hjd, hjs]
      have hw1 : storeWorkSpace (.inl k₀) (.inl k₁) stIn ≤ B := by
        have h := hws_upd (none, true, false) (doubleBits (b :: bs) ++ [true, false]) acc
          (by simp [doubleBits_length] at hsum ⊢; omega) (by simp at hsum; omega)
        simpa [doubleBits, List.cons_append, List.append_assoc, stIn] using h
      have hw2 : storeWorkSpace (.inl k₀) (.inl k₁) stNext ≤ B :=
        hws_upd (none, true, false) (doubleBits bs ++ [true, false]) (b :: acc)
          (by simp [doubleBits_length] at hsum ⊢; omega) (by simp only [List.length_cons] at hsum ⊢; omega)
      have r1 : RunsWithin (.inl k₀) (.inl k₁) body (.act stepAct) stIn 1 0 B stNext := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn hw1 (by rw [hrun]; exact hw2)
      have rRest := ih (b :: acc) (by simp at hsum ⊢; omega)
      have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, List.append_assoc, stIn] using
        (RunsWithin.loop_true (f := fun v => v.1.2.1) rfl r1 rRest).mono (by omega) (by simp) (by simp)
  let s1 : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨((none, true, false), none), combineFamStk subs hostStk subStk⟩
  have r0 : RunsWithin (.inl k₀) (.inl k₁) body (.act (.load (fun v => ((none, true, false), v.2)) .done))
      s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by dsimp only [s0]; omega)
      (by
        have heq : storeWorkSpace (.inl k₀) (.inl k₁) s1 = storeWorkSpace (.inl k₀) (.inl k₁) s0 :=
          storeWorkSpace_withVar s0 ((none, true, false), none)
        change storeWorkSpace (.inl k₀) (.inl k₁) s1 ≤ B
        rw [heq]; dsimp only [s0]; omega)
  have hs1_eq : s1 = ⟨((none, true, false), none), combineFamStk subs
      (Function.update (Function.update hostStk src (doubleBits l ++ [true, false] ++ rest)) dst ([] ++ hostStk dst)) subStk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k with
    | inr p => rfl
    | inl j =>
      by_cases hjd : j = dst
      · subst hjd; simp [combineFamStk, Function.update]
      · by_cases hjs : j = src
        · subst hjs; simp [combineFamStk, Function.update, hne, hsrc]
        · simp [combineFamStk, Function.update, hjd, hjs]
  have rL := hloop l [] (by simp)
  rw [← hs1_eq] at rL
  exact (r0.seq (by simpa using rL)).mono (by omega) (by simp) (by simp)

/-- Pop `l` from ANY `FamK` stack `src` (mapping `f : Γ src → Bool`) and push
`(doubleBits (l.map f) ++ [true, false]).reverse` onto host output stack `.inl dst`. -/
private def famEmitDoubleRevProg (src : FamK HostK subs) (dst : HostK)
    (f : FamΓ (fun _ : HostK => Bool) subs src → Bool) :
    Prog P (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
  .seq (.act (.pop src (fun v o => ((o.map f, v.1.2), v.2)) .done))
    (.seq (.loop (fun v => v.1.1.isSome)
      (.act (.push (.inl dst) (fun _ => false)
        (.push (.inl dst) (fun v => v.1.1.getD false)
          (.pop src (fun v o => ((o.map f, v.1.2), v.2)) .done)))))
      (.act (.push (.inl dst) (fun _ => true)
        (.push (.inl dst) (fun _ => false)
          (.load (fun v => (fhInit, v.2)) .done)))))

omit [DecidableEq HostK] [Fintype HostK] in
private lemma famEmitDoubleRevProg_noPush (src : FamK HostK subs) (dst k : HostK)
    (f : FamΓ (fun _ : HostK => Bool) subs src → Bool) (hne : dst ≠ k) :
    (famEmitDoubleRevProg (P := P) (subs := subs) src dst f).noPush (.inl k) := by
  have h : (Sum.inl dst : FamK HostK subs) ≠ .inl k := fun h => hne (Sum.inl.inj h)
  exact ⟨trivial, ⟨⟨h, ⟨h, trivial⟩⟩, ⟨h, ⟨h, trivial⟩⟩⟩⟩

omit [DecidableEq HostK] [Fintype HostK] in
private lemma famEmitDoubleRevProg_noPop (src : FamK HostK subs) (dst k : HostK)
    (f : FamΓ (fun _ : HostK => Bool) subs src → Bool) (hne : src ≠ .inl k) :
    (famEmitDoubleRevProg (P := P) (subs := subs) src dst f).noPop (.inl k) :=
  ⟨⟨hne, trivial⟩, ⟨⟨hne, trivial⟩, trivial⟩⟩

private lemma famEmitDoubleRevProg_spec {k₀ k₁ : HostK}
    {body : P → Prog P (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs)}
    (src : FamK HostK subs) (hneOut : src ≠ .inl k₁)
    (f : FamΓ (fun _ : HostK => Bool) subs src → Bool)
    (st : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs)) (B : ℕ)
    (hB : storeWorkSpace (.inl k₀) (.inl k₁) st ≤ B) :
    RunsWithin (.inl k₀) (.inl k₁) body (famEmitDoubleRevProg (subs := subs) src k₁ f) st
      (2 * (st.stk src).length + 3) 0 B
      ⟨(fhInit, st.var.2),
        Function.update (Function.update st.stk src []) (.inl k₁)
          ((doubleBits ((st.stk src).map f) ++ [true, false]).reverse ++ st.stk (.inl k₁))⟩ := by
  let _ := (subs ()).kDecidableEq
  let _ := (subs ()).kFin
  let l := st.stk src
  let stepAct : Action (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
    .push (.inl k₁) (fun _ => false)
      (.push (.inl k₁) (fun v => v.1.1.getD false)
        (.pop src (fun v o => ((o.map f, v.1.2), v.2)) .done))
  have hws_sub : ∀ (v : Famσ FamHostσ subs) (rem : List (FamΓ (fun _ : HostK => Bool) subs src)) (out' : List Bool),
      rem.length ≤ l.length →
      storeWorkSpace (.inl k₀) (.inl k₁)
        ⟨v, Function.update (Function.update st.stk src rem) (.inl k₁) out'⟩ ≤ B := by
    intro v rem out' hrem
    let st1 : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨v, Function.update st.stk src rem⟩
    have h1 := storeWorkSpace_update_of_le (k₀ := .inl k₀) (k₁ := .inl k₁) st v src rem hrem
    have h2 := storeWorkSpace_update_k1 (k₀ := (Sum.inl k₀ : FamK HostK subs)) (k₁ := (Sum.inl k₁ : FamK HostK subs)) st1 v out'
    change storeWorkSpace (.inl k₀) (.inl k₁) ⟨v, Function.update st1.stk (.inl k₁) out'⟩ ≤ B
    rw [h2]; dsimp only [st1]; omega
  have hloop : ∀ (xs : List (FamΓ (fun _ : HostK => Bool) subs src)) (outAcc : List Bool),
      xs.length ≤ l.length →
      RunsWithin (.inl k₀) (.inl k₁) body (.loop (fun v => v.1.1.isSome) (.act stepAct))
        ⟨((xs.head?.map f, st.var.1.2), st.var.2),
          Function.update (Function.update st.stk src xs.tail) (.inl k₁) outAcc⟩
        (2 * xs.length + 1) 0 B
        ⟨((none, st.var.1.2), st.var.2),
          Function.update (Function.update st.stk src []) (.inl k₁) ((doubleBits (xs.map f)).reverse ++ outAcc)⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro outAcc _
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (hws_sub _ [] outAcc (Nat.zero_le _))
    | cons a as ih =>
      intro outAcc hlen
      let stIn : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((some (f a), st.var.1.2), st.var.2),
          Function.update (Function.update st.stk src as) (.inl k₁) outAcc⟩
      let stNext : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((as.head?.map f, st.var.1.2), st.var.2),
          Function.update (Function.update st.stk src as.tail) (.inl k₁) (f a :: false :: outAcc)⟩
      have hrun : stepAct.run stIn = stNext := by
        dsimp only [stepAct, Action.run, stIn]
        rw [Function.update_of_ne hneOut, Function.update_of_ne hneOut, Function.update_of_ne hneOut,
          Function.update_self]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k
        by_cases hk1 : k = .inl k₁
        · subst hk1; simp [Function.update, Ne.symm hneOut]
        · by_cases hk2 : k = src
          · subst hk2; simp [Function.update, hneOut]
          · simp [Function.update, hk1, hk2]
      have r1 : RunsWithin (.inl k₀) (.inl k₁) body (.act stepAct) stIn 1 0 B stNext := by
        rw [← hrun]
        exact RunsWithin.act_le _ stIn (hws_sub _ as outAcc (by simp at hlen; omega))
          (by rw [hrun]; exact hws_sub _ as.tail _ (by simp at hlen ⊢; omega))
      have rRest := ih (f a :: false :: outAcc) (by simp at hlen; omega)
      have happ : (doubleBits (as.map f)).reverse ++ (f a :: false :: outAcc) =
          (doubleBits ((a :: as).map f)).reverse ++ outAcc := by
        simp [doubleBits, List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [stIn] using (RunsWithin.loop_true (f := fun v => v.1.1.isSome) rfl r1 rRest).mono
        (by simp; omega) (by simp) (by simp)
  let st1 : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨((l.head?.map f, st.var.1.2), st.var.2),
      Function.update (Function.update st.stk src l.tail) (.inl k₁) (st.stk (.inl k₁))⟩
  have hst1 : (Action.pop src (fun v o => ((o.map f, v.1.2), v.2)) .done).run st = st1 := by
    dsimp only [Action.run]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k
    by_cases hk : k = .inl k₁
    · subst hk; simp [Function.update, Ne.symm hneOut]
    · simp [Function.update, hk, l]
  have r0 : RunsWithin (.inl k₀) (.inl k₁) body
      (.act (.pop src (fun v o => ((o.map f, v.1.2), v.2)) .done)) st 1 0 B st1 := by
    rw [← hst1]; exact RunsWithin.act_le _ st hB (by rw [hst1]; exact hws_sub _ l.tail _ (by simp))
  have rL := hloop l (st.stk (.inl k₁)) le_rfl
  let st2 : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨((none, st.var.1.2), st.var.2),
      Function.update (Function.update st.stk src []) (.inl k₁) ((doubleBits (l.map f)).reverse ++ st.stk (.inl k₁))⟩
  let st3 : Store (FamΓ (fun _ : HostK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(fhInit, st.var.2),
      Function.update (Function.update st.stk src []) (.inl k₁)
        ((doubleBits (l.map f) ++ [true, false]).reverse ++ st.stk (.inl k₁))⟩
  have hst3 : (Action.push (.inl k₁) (fun _ => true)
      (.push (.inl k₁) (fun _ => false) (.load (fun v => (fhInit, v.2)) .done))).run st2 = st3 := by
    dsimp only [Action.run, st2, st3]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k
    by_cases hk : k = .inl k₁
    · subst hk; simp [Function.update]
    · simp [Function.update, hk]
  have rE : RunsWithin (.inl k₀) (.inl k₁) body
      (.act (.push (.inl k₁) (fun _ => true)
        (.push (.inl k₁) (fun _ => false) (.load (fun v => (fhInit, v.2)) .done)))) st2 1 0 B st3 := by
    rw [← hst3]
    exact RunsWithin.act_le _ st2 (hws_sub _ [] _ (Nat.zero_le _))
      (by rw [hst3]; exact hws_sub _ [] _ (Nat.zero_le _))
  exact (r0.seq (rL.seq rE)).mono (by dsimp only [l]; omega) (by simp) (by simp)

end FamBoolHelpers

/-! ### 3.2 Linear-Pass Pairwise Gap Merger (`tmMergeGapPairs`) & Tree Merger (`tmMergeGapRuns`) -/

private inductive PairMergeK | kIn | kTmp1 | kTmp2 | kOut deriving DecidableEq

private instance : Fintype PairMergeK where
  elems := {.kIn, .kTmp1, .kTmp2, .kOut}
  complete x := by cases x <;> simp

private lemma pmWorkSpace (subs : Unit → FinTM2) (v : Famσ FamHostσ subs)
    (sIn sT1 sT2 sOut : List Bool)
    (subStk : ∀ i : Unit, ∀ j : (subs i).K, List ((subs i).Γ j)) :
    let _ := (subs ()).kDecidableEq
    let _ := (subs ()).kFin
    storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut)
      (⟨v, combineFamStk subs (fun k => match k with
        | .kIn => sIn | .kTmp1 => sT1 | .kTmp2 => sT2 | .kOut => sOut) subStk⟩ :
        Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs)) =
      sT1.length + sT2.length + totalSubSpace (subs ()) (subStk ()) := by
  let _ := (subs ()).kDecidableEq
  let _ := (subs ()).kFin
  have h1 := storeWorkSpace_combineFam (K := PairMergeK) (Γ := fun _ => Bool) (σ := FamHostσ)
    subs PairMergeK.kIn PairMergeK.kOut v
    (fun k => match k with | .kIn => sIn | .kTmp1 => sT1 | .kTmp2 => sT2 | .kOut => sOut) subStk
  have hf : (Finset.univ.filter (fun k : PairMergeK => k ≠ PairMergeK.kIn ∧ k ≠ PairMergeK.kOut)) =
      {.kTmp1, .kTmp2} := by ext k; cases k <;> simp
  have h2 : storeWorkSpace PairMergeK.kIn PairMergeK.kOut
      (⟨v.1, fun k => match k with | .kIn => sIn | .kTmp1 => sT1 | .kTmp2 => sT2 | .kOut => sOut⟩ :
        Store (fun _ : PairMergeK => Bool) FamHostσ) = sT1.length + sT2.length := by
    unfold storeWorkSpace; rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]
  have h3 : totalFamSpace subs subStk = totalSubSpace (subs ()) (subStk ()) := by
    unfold totalFamSpace; simp
  rw [h1, h2, h3]

/-- Total gap-stream bits across a list of gap streams (counting `+ 1` per run). -/
def runsGapBits (rs : List (List ℕ)) : ℕ :=
  (rs.map (fun r => gapStreamBits r + 1)).sum

lemma runsGapBits_nil : runsGapBits [] = 0 := rfl

lemma runsGapBits_cons (r : List ℕ) (rs : List (List ℕ)) :
    runsGapBits (r :: rs) = gapStreamBits r + 1 + runsGapBits rs := rfl

lemma listBitEnc_natListEnc_length (rs : List (List ℕ)) :
    (listBitEnc natListEnc rs).length = 4 * (rs.map gapStreamBits).sum + 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [listBitEnc, List.length_append, doubleBits_length, natListEnc_length_eq,
      List.length_cons, List.length_nil, List.map_cons, List.sum_cons, ih]
    omega

lemma listBitEnc_natListEnc_length_le (rs : List (List ℕ)) :
    (listBitEnc natListEnc rs).length ≤ 4 * runsGapBits rs := by
  induction rs with
  | nil => simp [listBitEnc, runsGapBits]
  | cons r rest ih =>
    rw [listBitEnc_natListEnc_length] at ih ⊢
    simp only [runsGapBits_cons, List.map_cons, List.sum_cons, List.length_cons]
    omega

lemma runsGapBits_mergeGapPairs_le : ∀ rs : List (List ℕ),
    runsGapBits (mergeGapPairs rs) ≤ 2 * runsGapBits rs
  | [] => by simp [mergeGapPairs, runsGapBits]
  | [r] => by simp [mergeGapPairs, runsGapBits]
  | r₁ :: r₂ :: rs => by
    simp only [mergeGapPairs, runsGapBits_cons]
    have h1 := gapStreamBits_mergeTwoGapStreams_le r₁ r₂
    have h2 := runsGapBits_mergeGapPairs_le rs
    omega

/-- Reversed-output linear-pass pairwise gap merger (`tmMergeGapPairsRev`). -/
private noncomputable def tmMergeGapPairsRev :
    TM2Spec (listBitEnc natListEnc) (fun L => (listBitEnc natListEnc L).reverse) mergeGapPairs := by
  let M := tmMergeTwoGapStreams
  let subs : Unit → FinTM2 := fun _ => M.tm
  let _ := M.tm.kDecidableEq
  let _ := M.tm.kFin
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp1)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp2)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kOut)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inr ⟨(), M.tm.k₀⟩)) :=
    ⟨M.inputAlphabet.symm false⟩
  let slT1 : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp1)) :=
    fhSl.liftFamEquiv (Equiv.refl Bool)
  let slT2 : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp2)) :=
    fhSl.liftFamEquiv (Equiv.refl Bool)
  let dblToSubProg : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (.act (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done))
      (.loop (fun v => v.1.1.isSome)
        (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun v => M.inputAlphabet.symm (v.1.1.getD false))
          (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
            (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done)))))
  let loopBody : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (famDecodeDoubleProg (subs := subs) .kIn .kTmp1)
      (.seq (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done))
        (.seq (.cond (fun v => v.1.2.1)
          (.seq (famDecodeDoubleProg (subs := subs) .kIn .kTmp2)
            (.seq (transferMapStackProg (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slT2)
              (.seq (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
                  (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done)))
                (.seq dblToSubProg
                  (.seq (runFamilyProg subs ())
                    (famEmitDoubleRevProg (subs := subs) (.inr ⟨(), M.tm.k₁⟩) .kOut M.outputAlphabet))))))
          (.seq (transferMapStackProg (.inl PairMergeK.kTmp1) (.inl PairMergeK.kTmp2) _root_.id slT1)
            (famEmitDoubleRevProg (subs := subs) (.inl .kTmp2) .kOut _root_.id)))
          (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done))))
  let prog : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done))
      (.seq (.loop (fun v => v.1.2.1) loopBody)
        (.act (.load (fun v => (fhInit, v.2)) .done)))
  refine TM2Spec.of_stackProg
    (K := FamK PairMergeK subs) (Γ := FamΓ (fun _ : PairMergeK => Bool) subs)
    (σ := Famσ FamHostσ subs) (P := Unit)
    (listBitEnc natListEnc) (fun L => (listBitEnc natListEnc L).reverse) mergeGapPairs
    (.inl .kIn) (.inl .kOut) (fhInit, none) (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ =>
      ⟨trivial,
      ⟨⟨famDecodeDoubleProg_noPush (subs := subs) _ _ _ (by decide),
        ⟨trivial,
        ⟨⟨⟨famDecodeDoubleProg_noPush (subs := subs) _ _ _ (by decide),
          ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
          ⟨⟨by simp, ⟨by simp, trivial⟩⟩,
          ⟨⟨trivial, ⟨by simp, ⟨by simp, trivial⟩⟩⟩,
          ⟨runFamilyProg_noPush subs () PairMergeK.kIn,
           famEmitDoubleRevProg_noPush (subs := subs) _ _ _ _ (by decide)⟩⟩⟩⟩⟩,
         ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
          famEmitDoubleRevProg_noPush (subs := subs) _ _ _ _ (by decide)⟩⟩,
         trivial⟩⟩⟩,
       trivial⟩⟩)
    (fun _ =>
      ⟨trivial,
      ⟨⟨famDecodeDoubleProg_noPop (subs := subs) _ _ _ (by decide),
        ⟨trivial,
        ⟨⟨⟨famDecodeDoubleProg_noPop (subs := subs) _ _ _ (by decide),
          ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
          ⟨trivial,
          ⟨⟨⟨by simp, trivial⟩, ⟨by simp, trivial⟩⟩,
          ⟨runFamilyProg_noPop subs () PairMergeK.kOut,
           famEmitDoubleRevProg_noPop (subs := subs) _ _ _ _ (by simp)⟩⟩⟩⟩⟩,
         ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
          famEmitDoubleRevProg_noPop (subs := subs) _ _ _ _ (by simp)⟩⟩,
         trivial⟩⟩⟩,
       trivial⟩⟩)
    (fun rs => 800 * runsGapBits rs + 20)
    0
    (fun rs => 60 * runsGapBits rs + 60)
    (fun rs => ?_)
  set B := 60 * runsGapBits rs + 60
  have htot_halt : ∀ l : List (M.tm.Γ M.tm.k₁), totalSubSpace M.tm (haltList M.tm l).stk = l.length := by
    intro l; unfold totalSubSpace haltList
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.tm.k₁)]
    have hz : ∑ j ∈ Finset.univ.erase M.tm.k₁,
        (@dite (List (M.tm.Γ j)) (j = M.tm.k₁) (M.tm.kDecidableEq j M.tm.k₁)
          (fun h => by rw [h]; exact l) (fun _ => [])).length = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hz, add_zero]; simp
  have htot_init : ∀ l : List (M.tm.Γ M.tm.k₀), totalSubSpace M.tm (initList M.tm l).stk = l.length := by
    intro l; unfold totalSubSpace initList
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.tm.k₀)]
    have hz : ∑ j ∈ Finset.univ.erase M.tm.k₀,
        (@dite (List (M.tm.Γ j)) (j = M.tm.k₀) (M.tm.kDecidableEq j M.tm.k₀)
          (fun h => by rw [h]; exact l) (fun _ => [])).length = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hz, add_zero]; simp
  -- Spec for `dblToSubProg`
  have hdbl_spec : ∀ (sIn sOut l1 l2 : List Bool),
      2 * l1.length + l2.length ≤ B →
      RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog) dblToSubProg
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => sIn | .kTmp1 => l1.reverse | .kTmp2 => [] | .kOut => sOut)
          (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
        (2 * l1.length + 2) 0 B
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => [] | .kOut => sOut)
          (Function.update (emptyFamStk subs) ()
            (initList M.tm ((doubleBits l1 ++ l2).map M.inputAlphabet.invFun)).stk)⟩ := by
    intro sIn sOut l1 l2 hBl
    let stepA : Action (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      .push (.inr ⟨(), M.tm.k₀⟩) (fun v => M.inputAlphabet.symm (v.1.1.getD false))
        (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
          (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done))
    have hloop : ∀ (xs acc : List Bool),
        2 * xs.length + acc.length ≤ 2 * l1.length + l2.length →
        RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (.loop (fun v => v.1.1.isSome) (.act stepA))
          ⟨((xs.head?, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => xs.tail | .kTmp2 => [] | .kOut => sOut)
            (Function.update (emptyFamStk subs) () (initList M.tm (acc.map M.inputAlphabet.invFun)).stk)⟩
          (2 * xs.length + 1) 0 B
          ⟨(fhInit, none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => [] | .kOut => sOut)
            (Function.update (emptyFamStk subs) ()
              (initList M.tm ((doubleBits xs.reverse ++ acc).map M.inputAlphabet.invFun)).stk)⟩ := by
      intro xs
      induction xs with
      | nil =>
        intro acc hle
        exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl
          (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp; omega)
      | cons b bs ih =>
        intro acc hle
        let stA : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨((some b, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => bs | .kTmp2 => [] | .kOut => sOut)
            (Function.update (emptyFamStk subs) () (initList M.tm (acc.map M.inputAlphabet.invFun)).stk)⟩
        let stB : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨((bs.head?, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => bs.tail | .kTmp2 => [] | .kOut => sOut)
            (Function.update (emptyFamStk subs) ()
              (initList M.tm ((false :: b :: acc).map M.inputAlphabet.invFun)).stk)⟩
        have hrun : stepA.run stA = stB := by
          dsimp only [stepA, Action.run, stA]
          have hne1 : (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by simp
          rw [Function.update_of_ne hne1, Function.update_of_ne hne1]
          simp only [combineFamStk, Option.getD_some]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | inl j => cases j <;> simp [combineFamStk, Function.update]
          | inr p =>
            rcases p with ⟨⟨⟩, j⟩
            by_cases hj : j = M.tm.k₀
            · subst hj; simp [combineFamStk, Function.update, initList]
            · simp [combineFamStk, Function.update, hj, initList]
        have r1 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog) (.act stepA) stA 1 0 B stB := by
          rw [← hrun]
          exact RunsWithin.act_le _ stA
            (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp at hle ⊢; omega)
            (by rw [hrun, pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; cases bs <;> simp at hle ⊢ <;> omega)
        have rRest := ih (false :: b :: acc) (by simp at hle ⊢; omega)
        have happ : doubleBits bs.reverse ++ (false :: b :: acc) = doubleBits (b :: bs).reverse ++ acc := by
          simp [List.reverse_cons, doubleBits_append, doubleBits, List.append_assoc]
        rw [happ] at rRest
        simpa [stA] using (RunsWithin.loop_true (f := fun v => v.1.1.isSome) rfl r1 rRest).mono
          (by simp; omega) (by simp) (by simp)
    let st0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => sIn | .kTmp1 => l1.reverse | .kTmp2 => [] | .kOut => sOut)
        (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
    let st1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨((l1.reverse.head?, false, false), none), combineFamStk subs
        (fun k => match k with | .kIn => sIn | .kTmp1 => l1.reverse.tail | .kTmp2 => [] | .kOut => sOut)
        (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
    have hst1 : (Action.pop (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs)
        (fun v o => ((o, v.1.2), v.2)) .done).run st0 = st1 := by
      dsimp only [Action.run, st0, st1, fhInit]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k with
      | inl j => cases j <;> simp [combineFamStk, Function.update]
      | inr p => simp [combineFamStk, Function.update]
    have r0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.act (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done)) st0 1 0 B st1 := by
      rw [← hst1]
      exact RunsWithin.act_le _ st0
        (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp; omega)
        (by rw [hst1, pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp; omega)
    have rL := hloop l1.reverse l2 (by simp)
    simpa [dblToSubProg, stepA, st0, List.reverse_reverse] using (r0.seq rL).mono (by simp; omega) (by simp) (by simp)
  -- Main loop induction over `xs : List (List ℕ)`
  have hmain : ∀ (xs : List (List ℕ)) (outAcc : List Bool),
      runsGapBits xs ≤ runsGapBits rs →
      RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.loop (fun v => v.1.2.1) loopBody)
        ⟨((none, (listBitEnc natListEnc xs).head?.isSome, false), none),
          combineFamStk subs
            (fun k => match k with | .kIn => listBitEnc natListEnc xs | .kTmp1 => [] | .kTmp2 => [] | .kOut => outAcc)
            (emptyFamStk subs)⟩
        (800 * runsGapBits xs + 1) 0 B
        ⟨(fhInit, none),
          combineFamStk subs
            (fun k => match k with
              | .kIn => [] | .kTmp1 => [] | .kTmp2 => []
              | .kOut => (listBitEnc natListEnc (mergeGapPairs xs)).reverse ++ outAcc)
            (emptyFamStk subs)⟩ := by
    intro xs
    induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
    | h n ih =>
      intro outAcc hle
      cases xs with
      | nil =>
        simpa [listBitEnc, mergeGapPairs, runsGapBits, fhInit] using
          (RunsWithin.loop_false (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
            (body := fun _ => prog) (f := fun v => v.1.2.1) (p := loopBody)
            (s := ⟨(fhInit, none), combineFamStk subs
              (fun k => match k with | .kIn => [] | .kTmp1 => [] | .kTmp2 => [] | .kOut => outAcc)
              (emptyFamStk subs)⟩) rfl).mono (by simp) le_rfl (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace])
      | cons r₁ rest =>
        have hhead1 : (listBitEnc natListEnc (r₁ :: rest)).head?.isSome = true := by
          simp only [listBitEnc]; cases natListEnc r₁ <;> simp [doubleBits]
        have hlen_r1 : (natListEnc r₁).length = 2 * gapStreamBits r₁ := natListEnc_length_eq r₁
        let stIn : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨((none, true, false), none), combineFamStk subs
            (fun k => match k with | .kIn => listBitEnc natListEnc (r₁ :: rest) | .kTmp1 => [] | .kTmp2 => [] | .kOut => outAcc)
            (emptyFamStk subs)⟩
        let st1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨(fhInit, none), combineFamStk subs
            (fun k => match k with | .kIn => listBitEnc natListEnc rest | .kTmp1 => (natListEnc r₁).reverse | .kTmp2 => [] | .kOut => outAcc)
            (emptyFamStk subs)⟩
        have rDec1 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
            (famDecodeDoubleProg (subs := subs) .kIn .kTmp1) stIn (2 * (natListEnc r₁).length + 4) 0 B st1 := by
          have hr := famDecodeDoubleProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut) (body := fun _ => prog)
            (subs := subs) .kIn .kTmp1 (by decide) (none, true, false)
            (fun k => match k with | .kIn => listBitEnc natListEnc (r₁ :: rest) | .kTmp1 => [] | .kTmp2 => [] | .kOut => outAcc)
            (emptyFamStk subs) (natListEnc r₁) (listBitEnc natListEnc rest) rfl B
            (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B, runsGapBits_cons] at hle ⊢; omega)
          refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k with
          | inr p => rfl
          | inl j => cases j <;> simp [combineFamStk, Function.update]
        let st2 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨((none, (listBitEnc natListEnc rest).head?.isSome, false), none), combineFamStk subs
            (fun k => match k with | .kIn => listBitEnc natListEnc rest | .kTmp1 => (natListEnc r₁).reverse | .kTmp2 => [] | .kOut => outAcc)
            (emptyFamStk subs)⟩
        have rPk1 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
            (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) st1 1 0 B st2 :=
          RunsWithin.act_le _ st1 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B, runsGapBits_cons] at hle ⊢; omega)
            (by dsimp only [Action.run, st1]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B, runsGapBits_cons] at hle ⊢; omega)
        cases rest with
        | nil =>
          -- Odd last run `[r₁]`: reverse `kTmp1 → kTmp2` and emit onto `kOut`
          let st3 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
            ⟨(fhInit, none), combineFamStk subs
              (fun k => match k with | .kIn => [] | .kTmp1 => [] | .kTmp2 => natListEnc r₁ | .kOut => outAcc)
              (emptyFamStk subs)⟩
          have rRev : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              (transferMapStackProg (.inl PairMergeK.kTmp1) (.inl PairMergeK.kTmp2) _root_.id slT1)
              st2 (2 * (natListEnc r₁).length + 2) 0 B st3 := by
            have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
              (body := fun _ => prog) (.inl PairMergeK.kTmp1) (.inl PairMergeK.kTmp2) (by decide) _root_.id slT1 st2
            have hcond : ((Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) ≠ .inl .kIn ∧
                (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) ≠ .inl .kOut) ∨
                (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) = .inl .kIn ∨
                (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) = .inl .kOut := .inl ⟨by decide, by decide⟩
            have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st2 ≤ B := by
              rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B, runsGapBits_cons] at hle ⊢; omega
            have hl : (st2.stk (.inl .kTmp1)).length = (natListEnc r₁).length := by simp [st2, combineFamStk]
            simp only [hcond, ↓reduceIte, add_zero, hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k with
            | inr p => simp [st2, combineFamStk, Function.update]
            | inl j => cases j <;> simp [st2, combineFamStk, Function.update, listBitEnc]
          let out1 := (doubleBits (natListEnc r₁) ++ [true, false]).reverse ++ outAcc
          let st4 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
            ⟨(fhInit, none), combineFamStk subs
              (fun k => match k with | .kIn => [] | .kTmp1 => [] | .kTmp2 => [] | .kOut => out1)
              (emptyFamStk subs)⟩
          have rEm : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              (famEmitDoubleRevProg (subs := subs) (.inl .kTmp2) .kOut _root_.id)
              st3 (2 * (natListEnc r₁).length + 3) 0 B st4 := by
            have hr := famEmitDoubleRevProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut)
              (body := fun _ => prog) (subs := subs) (.inl .kTmp2) (by decide) _root_.id st3 B
              (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B, runsGapBits_cons] at hle ⊢; omega)
            have hl : (st3.stk (.inl .kTmp2)).length = (natListEnc r₁).length := rfl
            rw [hl] at hr
            refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k with
            | inr p => simp [st3, combineFamStk, Function.update]
            | inl j => cases j <;> simp [st3, out1, combineFamStk, Function.update]
          have rCd := RunsWithin.cond_false (f := fun v => v.1.2.1)
            (p := .seq (famDecodeDoubleProg (subs := subs) .kIn .kTmp2)
              (.seq (transferMapStackProg (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slT2)
              (.seq (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
                            (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done)))
              (.seq dblToSubProg
              (.seq (runFamilyProg subs ())
                    (famEmitDoubleRevProg (subs := subs) (.inr ⟨(), M.tm.k₁⟩) .kOut M.outputAlphabet))))))
            (by simp [st2, listBitEnc]) (rRev.seq rEm)
          have rPk2 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) st4 1 0 B st4 :=
            RunsWithin.act_le _ st4 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace])
              (by dsimp only [Action.run, st4]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace])
          have rDone : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              (.loop (fun v => v.1.2.1) loopBody) st4 1 0 B st4 :=
            (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace])
          have rAll := RunsWithin.loop_true (f := fun v => v.1.2.1) rfl (rDec1.seq (rPk1.seq (rCd.seq rPk2))) rDone
          have hout : out1 = (listBitEnc natListEnc (mergeGapPairs [r₁])).reverse ++ outAcc := by
            simp [out1, mergeGapPairs, listBitEnc]
          dsimp only [st4] at rAll
          rw [hout] at rAll
          simpa [loopBody, stIn, hhead1] using rAll.mono (by simp [runsGapBits_cons, runsGapBits_nil]; omega) (by simp) (by simp)
        | cons r₂ tail =>
          -- Pair `(r₁, r₂)`: unpack `r₂`, build `(r₁, r₂)` on `M.k₀`, run `M`, emit `M.k₁` onto `kOut`, recurse!
          have hhead2 : (listBitEnc natListEnc (r₂ :: tail)).head?.isSome = true := by
            simp only [listBitEnc]; cases natListEnc r₂ <;> simp [doubleBits]
          have hlen_r2 : (natListEnc r₂).length = 2 * gapStreamBits r₂ := natListEnc_length_eq r₂
          have hgb_cons : runsGapBits (r₁ :: r₂ :: tail) =
              gapStreamBits r₁ + 1 + (gapStreamBits r₂ + 1 + runsGapBits tail) := rfl
          let st3 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
            ⟨(fhInit, none), combineFamStk subs
              (fun k => match k with
                | .kIn => listBitEnc natListEnc tail | .kTmp1 => (natListEnc r₁).reverse
                | .kTmp2 => (natListEnc r₂).reverse | .kOut => outAcc)
              (emptyFamStk subs)⟩
          have rDec2 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              (famDecodeDoubleProg (subs := subs) .kIn .kTmp2) st2 (2 * (natListEnc r₂).length + 4) 0 B st3 := by
            have hr := famDecodeDoubleProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut) (body := fun _ => prog)
              (subs := subs) .kIn .kTmp2 (by decide) (none, (listBitEnc natListEnc (r₂ :: tail)).head?.isSome, false)
              (fun k => match k with | .kIn => listBitEnc natListEnc (r₂ :: tail) | .kTmp1 => (natListEnc r₁).reverse | .kTmp2 => [] | .kOut => outAcc)
              (emptyFamStk subs) (natListEnc r₂) (listBitEnc natListEnc tail) rfl B
              (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B] at hle ⊢; omega)
            refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k with
            | inr p => rfl
            | inl j => cases j <;> simp [combineFamStk, Function.update]
          let st4 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
            ⟨(fhInit, none), combineFamStk subs
              (fun k => match k with
                | .kIn => listBitEnc natListEnc tail | .kTmp1 => (natListEnc r₁).reverse | .kTmp2 => [] | .kOut => outAcc)
              (Function.update (emptyFamStk subs) () (initList M.tm ((natListEnc r₂).map M.inputAlphabet.invFun)).stk)⟩
          have rMv2 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              (transferMapStackProg (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slT2)
              st3 (2 * (natListEnc r₂).length + 2) 0 B st4 := by
            have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
              (body := fun _ => prog) (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) (by simp)
              M.inputAlphabet.invFun slT2 st3
            have hcond : ((Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kIn ∧
                (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kOut) ∨
                (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) = .inl .kIn ∨
                (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) = .inl .kOut := .inl ⟨by decide, by decide⟩
            have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st3 ≤ B := by
              rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B] at hle ⊢; omega
            have hl : (st3.stk (.inl .kTmp2)).length = (natListEnc r₂).length := by simp [st3, combineFamStk]
            simp only [hcond, ↓reduceIte, add_zero, hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k with
            | inl j => cases j <;> simp [st3, combineFamStk, Function.update]
            | inr p =>
              rcases p with ⟨⟨⟩, j⟩
              by_cases hj : j = M.tm.k₀
              · subst hj; simp [st3, combineFamStk, Function.update, initList, emptyFamStk]
              · simp [st3, combineFamStk, Function.update, initList, emptyFamStk, hj]
          let st5 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
            ⟨(fhInit, none), combineFamStk subs
              (fun k => match k with
                | .kIn => listBitEnc natListEnc tail | .kTmp1 => (natListEnc r₁).reverse | .kTmp2 => [] | .kOut => outAcc)
              (Function.update (emptyFamStk subs) () (initList M.tm (([true, false] ++ natListEnc r₂).map M.inputAlphabet.invFun)).stk)⟩
          have rSep : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
                (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done))) st4 1 0 B st5 := by
            have hrun : (Action.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
                (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done)).run st4 = st5 := by
              dsimp only [Action.run, st4, st5]
              refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
              funext k; cases k with
              | inl j => simp [combineFamStk, Function.update]
              | inr p =>
                rcases p with ⟨⟨⟩, j⟩
                by_cases hj : j = M.tm.k₀
                · subst hj; simp [combineFamStk, Function.update, initList]
                · simp [combineFamStk, Function.update, initList, hj]
            rw [← hrun]
            exact RunsWithin.act_le _ st4
              (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [B] at hle ⊢; omega)
              (by rw [hrun, pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [B] at hle ⊢; omega)
          let st6 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
            ⟨(fhInit, none), combineFamStk subs
              (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => [] | .kTmp2 => [] | .kOut => outAcc)
              (Function.update (emptyFamStk subs) ()
                (initList M.tm ((pairBitEnc natListEnc natListEnc (r₁, r₂)).map M.inputAlphabet.invFun)).stk)⟩
          have rDbl : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              dblToSubProg st5 (2 * (natListEnc r₁).length + 2) 0 B st6 := by
            have hr := hdbl_spec (listBitEnc natListEnc tail) outAcc (natListEnc r₁) ([true, false] ++ natListEnc r₂)
              (by simp [B] at hle ⊢; omega)
            simpa [st5, st6, pairBitEnc, List.append_assoc] using hr
          let merged := mergeTwoGapStreams r₁ r₂
          rcases M.runs (r₁, r₂) with ⟨hM, hspM⟩
          have hMtime := tmMergeTwoGapStreams_timeOf_le r₁ r₂
          have hMspace := tmMergeTwoGapStreams_spaceOf_le r₁ r₂
          have hmlen : (natListEnc merged).length ≤ 4 * (gapStreamBits r₁ + gapStreamBits r₂) := by
            rw [natListEnc_length_eq]; have := gapStreamBits_mergeTwoGapStreams_le r₁ r₂; dsimp only [merged]; omega
          let st7 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
            ⟨(fhInit, none), combineFamStk subs
              (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => [] | .kTmp2 => [] | .kOut => outAcc)
              (Function.update (emptyFamStk subs) ()
                (haltList M.tm ((natListEnc merged).map M.outputAlphabet.invFun)).stk)⟩
          have rRun : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              (runFamilyProg subs ()) st6 (2 * M.timeOf (r₁, r₂) + 2) 0 B st7 := by
            have hr := runFamilyProg_spec (K := PairMergeK) (Γ := fun _ => Bool) (σ := FamHostσ)
              subs () PairMergeK.kIn PairMergeK.kOut (fun _ => prog) fhInit
              (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => [] | .kTmp2 => [] | .kOut => outAcc)
              hM (fun i hi c hc => hspM i hi c hc)
            have hws0 : storeWorkSpace PairMergeK.kIn PairMergeK.kOut
                (⟨fhInit, fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => [] | .kTmp2 => [] | .kOut => outAcc⟩ :
                  Store (fun _ : PairMergeK => Bool) FamHostσ) = 0 := by
              have hf : (Finset.univ.filter (fun k : PairMergeK => k ≠ PairMergeK.kIn ∧ k ≠ PairMergeK.kOut)) =
                  {.kTmp1, .kTmp2} := by ext k; cases k <;> simp
              unfold storeWorkSpace; rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
            rw [hws0, zero_add] at hr
            exact hr.mono le_rfl le_rfl (by dsimp only [B, M] at hMspace hle ⊢; omega)
          let out1 := (doubleBits (natListEnc merged) ++ [true, false]).reverse ++ outAcc
          let st8 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
            ⟨(fhInit, none), combineFamStk subs
              (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => [] | .kTmp2 => [] | .kOut => out1)
              (emptyFamStk subs)⟩
          have rEm : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              (famEmitDoubleRevProg (subs := subs) (.inr ⟨(), M.tm.k₁⟩) .kOut M.outputAlphabet)
              st7 (2 * (natListEnc merged).length + 3) 0 B st8 := by
            have hr := famEmitDoubleRevProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut)
              (body := fun _ => prog) (subs := subs) (.inr ⟨(), M.tm.k₁⟩) (by simp) M.outputAlphabet st7 B
              (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_halt]; simp [B] at hle ⊢; omega)
            have hl : (st7.stk (.inr ⟨(), M.tm.k₁⟩)).length = (natListEnc merged).length := by
              simp [st7, combineFamStk, Function.update, haltList]
            have hmap : ((st7.stk (.inr ⟨(), M.tm.k₁⟩)).map M.outputAlphabet) = natListEnc merged := by
              simp [st7, combineFamStk, Function.update, haltList, List.map_map]
            rw [hl, hmap] at hr
            refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k with
            | inl j => cases j <;> simp [st7, out1, combineFamStk, Function.update]
            | inr p =>
              rcases p with ⟨⟨⟩, j⟩
              by_cases hj : j = M.tm.k₁
              · subst hj; simp [combineFamStk, Function.update, emptyFamStk]
              · simp [st7, combineFamStk, Function.update, haltList, emptyFamStk, hj]
          have rCd := RunsWithin.cond_true (f := fun v => v.1.2.1)
            (q := .seq (transferMapStackProg (.inl PairMergeK.kTmp1) (.inl PairMergeK.kTmp2) _root_.id slT1)
                  (famEmitDoubleRevProg (subs := subs) (.inl .kTmp2) .kOut _root_.id))
            (by simp [st2, hhead2])
            (rDec2.seq (rMv2.seq (rSep.seq (rDbl.seq (rRun.seq rEm)))))
          let st9 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
            ⟨((none, (listBitEnc natListEnc tail).head?.isSome, false), none), combineFamStk subs
              (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => [] | .kTmp2 => [] | .kOut => out1)
              (emptyFamStk subs)⟩
          have rPk2 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
              (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) st8 1 0 B st9 :=
            RunsWithin.act_le _ st8 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace])
              (by dsimp only [Action.run, st8]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace])
          have rRec := ih tail.length (by simp at hlen; omega) tail rfl out1 (by omega)
          have rAll := RunsWithin.loop_true (f := fun v => v.1.2.1) rfl (rDec1.seq (rPk1.seq (rCd.seq rPk2))) rRec
          have hout : (listBitEnc natListEnc (mergeGapPairs tail)).reverse ++ out1 =
              (listBitEnc natListEnc (mergeGapPairs (r₁ :: r₂ :: tail))).reverse ++ outAcc := by
            simp [out1, mergeGapPairs, listBitEnc, merged, List.reverse_append, List.append_assoc]
          rw [hout] at rAll
          have hMt : M.timeOf (r₁, r₂) ≤ 340 * (gapStreamBits r₁ + gapStreamBits r₂ + 1) := hMtime
          simpa [loopBody, stIn, hhead1] using rAll.mono (by omega) (by simp) (by simp)
  -- Assemble prologue + `hmain` + epilogue
  let s0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(fhInit, none), combineFamStk subs
      (fun k => match k with | .kIn => listBitEnc natListEnc rs | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
      (emptyFamStk subs)⟩
  have hs0 : initStore (.inl PairMergeK.kIn) (fhInit, none) ((listBitEnc natListEnc rs).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k with
    | inl j => cases j <;> simp [combineFamStk]
    | inr p => simp [combineFamStk, emptyFamStk]
  let s1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨((none, (listBitEnc natListEnc rs).head?.isSome, false), none), combineFamStk subs
      (fun k => match k with | .kIn => listBitEnc natListEnc rs | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
      (emptyFamStk subs)⟩
  have rP0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
      (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace])
      (by dsimp only [Action.run, s0]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace])
  have rMain := hmain rs [] le_rfl
  let sEnd : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(fhInit, none), combineFamStk subs
      (fun k => match k with
        | .kIn => [] | .kTmp1 => [] | .kTmp2 => []
        | .kOut => (listBitEnc natListEnc (mergeGapPairs rs)).reverse)
      (emptyFamStk subs)⟩
  have rE : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
      (.act (.load (fun v => (fhInit, v.2)) .done)) sEnd 1 0 B sEnd :=
    RunsWithin.act_le _ sEnd (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace])
      (by dsimp only [Action.run, sEnd]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace])
  have hsEnd : sEnd = haltStore (.inl PairMergeK.kOut) (fhInit, none)
      (((listBitEnc natListEnc (mergeGapPairs rs)).reverse).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k with
    | inl j => cases j <;> simp [combineFamStk]
    | inr p => simp [combineFamStk, emptyFamStk]
  rw [hs0, ← hsEnd]
  have rMain' : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
      (.loop (fun v => v.1.2.1) loopBody) s1 (800 * runsGapBits rs + 1) 0 B sEnd := by
    simpa [s1, sEnd] using rMain
  exact (rP0.seq (rMain'.seq rE)).mono (by omega) (by simp) (by simp)

/-- **Linear-Pass Pairwise Gap Merger (`tmMergeGapPairs`):**
Merges adjacent pairs of gap-encoded streams in ONE linear pass calling `tmMergeTwoGapStreams`,
taking `O(runsGapBits rs + 1)` time and `O(runsGapBits rs + 1)` space! -/
noncomputable def tmMergeGapPairs :
    TM2Spec (listBitEnc natListEnc) (listBitEnc natListEnc) mergeGapPairs :=
  TM2Spec.comp (f := mergeGapPairs) (g := _root_.id) tmMergeGapPairsRev (tmRevBoolList (listBitEnc natListEnc))

theorem tmMergeGapPairs_timeOf_le (rs : List (List ℕ)) :
    tmMergeGapPairs.timeOf rs ≤ 1720 * (runsGapBits rs + 1) := by
  have hcomp := tm2Spec_comp_timeOf tmMergeGapPairsRev (tmRevBoolList (listBitEnc natListEnc)) rs
  change tmMergeGapPairs.timeOf rs = _ at hcomp
  rw [hcomp]
  dsimp only [id_eq]
  have h0 : tmMergeGapPairsRev.timeOf rs = 800 * runsGapBits rs + 22 := rfl
  have h1 : (listBitEnc natListEnc rs).length ≤ 4 * runsGapBits rs := listBitEnc_natListEnc_length_le rs
  have h2 : (listBitEnc natListEnc (mergeGapPairs rs)).length ≤ 8 * runsGapBits rs := by
    have := listBitEnc_natListEnc_length_le (mergeGapPairs rs)
    have := runsGapBits_mergeGapPairs_le rs
    omega
  rw [h0, tmRevBoolList_timeOf, List.length_reverse]
  omega

theorem tmMergeGapPairs_spaceOf_le (rs : List (List ℕ)) :
    tmMergeGapPairs.spaceOf rs ≤ 120 * (runsGapBits rs + 1) := by
  have hcomp := tm2Spec_comp_spaceOf_le tmMergeGapPairsRev (tmRevBoolList (listBitEnc natListEnc)) rs
  dsimp only [id_eq] at hcomp
  have h1 : (listBitEnc natListEnc rs).length ≤ 4 * runsGapBits rs := listBitEnc_natListEnc_length_le rs
  have h2 : (listBitEnc natListEnc (mergeGapPairs rs)).length ≤ 8 * runsGapBits rs := by
    have := listBitEnc_natListEnc_length_le (mergeGapPairs rs)
    have := runsGapBits_mergeGapPairs_le rs
    omega
  have hs1 : tmMergeGapPairsRev.spaceOf rs ≤ 72 * runsGapBits rs + 61 := by
    change 60 * runsGapBits rs + 60 + 0 + 1 +
      (listBitEnc natListEnc rs).length +
      (listBitEnc natListEnc (mergeGapPairs rs)).reverse.length ≤ _
    rw [List.length_reverse]; omega
  have hs2 : (tmRevBoolList (listBitEnc natListEnc)).spaceOf (mergeGapPairs rs) ≤
      16 * runsGapBits rs + 1 := by
    rw [tmRevBoolList_spaceOf]; omega
  rw [List.length_reverse] at hcomp
  change (TM2Spec.comp tmMergeGapPairsRev (tmRevBoolList (listBitEnc natListEnc))).spaceOf rs ≤ _
  omega

/-! ### 3.3 Bottom-Up Tree Gap Merger (`tmMergeGapRuns`) & Double-Jensen Time Bound -/

/-- Exact non-expanding bit-length bound for `mergeGapLoop` (constant 1 — no doubling across levels!). -/
private lemma gapStreamBits_mergeGapLoop_le :
    ∀ (win : Bool) (D : ℕ) (gs₁ gs₂ : List ℕ),
      gapStreamBits (mergeGapLoop win D gs₁ gs₂) ≤
        ((scNatEnc D).length + 1) + gapStreamBits gs₁ + gapStreamBits gs₂
  | false, D, [], gs₂ => by
    simp [mergeGapLoop, gapStreamBits_cons, gapStreamBits_nil]
  | false, D, δ :: rest₁, gs₂ => by
    simp only [mergeGapLoop]
    split_ifs with hle
    · rw [gapStreamBits_cons, gapStreamBits_cons]
      have ih := gapStreamBits_mergeGapLoop_le false (D - δ) rest₁ gs₂
      have hsub : (scNatEnc (D - δ)).length ≤ (scNatEnc D).length :=
        scNatEnc_length_mono (Nat.sub_le D δ)
      omega
    · rw [gapStreamBits_cons, gapStreamBits_cons]
      have ih := gapStreamBits_mergeGapLoop_le true (δ - D) rest₁ gs₂
      have hsub : (scNatEnc (δ - D)).length ≤ (scNatEnc δ).length :=
        scNatEnc_length_mono (Nat.sub_le δ D)
      omega
  | true, D, gs₁, [] => by
    simp [mergeGapLoop, gapStreamBits_cons, gapStreamBits_nil]
  | true, D, gs₁, δ :: rest₂ => by
    simp only [mergeGapLoop]
    split_ifs with hle
    · rw [gapStreamBits_cons, gapStreamBits_cons]
      have ih := gapStreamBits_mergeGapLoop_le true (D - δ) gs₁ rest₂
      have hsub : (scNatEnc (D - δ)).length ≤ (scNatEnc D).length :=
        scNatEnc_length_mono (Nat.sub_le D δ)
      omega
    · rw [gapStreamBits_cons, gapStreamBits_cons]
      have ih := gapStreamBits_mergeGapLoop_le false (δ - D) gs₁ rest₂
      have hsub : (scNatEnc (δ - D)).length ≤ (scNatEnc δ).length :=
        scNatEnc_length_mono (Nat.sub_le δ D)
      omega
termination_by _ _ gs₁ gs₂ => gs₁.length + gs₂.length

/-- **Exact Non-Expanding Merge Bit Bound:**
`gapStreamBits (mergeTwoGapStreams s₁ s₂) ≤ gapStreamBits s₁ + gapStreamBits s₂` with constant 1! -/
theorem gapStreamBits_mergeTwoGapStreams_le_sum (s₁ s₂ : List ℕ) :
    gapStreamBits (mergeTwoGapStreams s₁ s₂) ≤ gapStreamBits s₁ + gapStreamBits s₂ := by
  cases s₁ with
  | nil => simp [mergeTwoGapStreams, gapStreamBits_nil]
  | cons x₀ gs₁ =>
    cases s₂ with
    | nil => simp [mergeTwoGapStreams, gapStreamBits_nil]
    | cons y₀ gs₂ =>
      simp only [mergeTwoGapStreams]
      split_ifs with hle
      · rw [gapStreamBits_cons, gapStreamBits_cons, gapStreamBits_cons]
        have h := gapStreamBits_mergeGapLoop_le false (y₀ - x₀) gs₁ gs₂
        have hsub : (scNatEnc (y₀ - x₀)).length ≤ (scNatEnc y₀).length :=
          scNatEnc_length_mono (Nat.sub_le y₀ x₀)
        omega
      · rw [gapStreamBits_cons, gapStreamBits_cons, gapStreamBits_cons]
        have h := gapStreamBits_mergeGapLoop_le true (x₀ - y₀) gs₁ gs₂
        have hsub : (scNatEnc (x₀ - y₀)).length ≤ (scNatEnc x₀).length :=
          scNatEnc_length_mono (Nat.sub_le x₀ y₀)
        omega

/-- `runsGapBits` is strictly non-increasing across every pairwise merge pass! -/
theorem runsGapBits_mergeGapPairs_le_self : ∀ rs : List (List ℕ),
    runsGapBits (mergeGapPairs rs) ≤ runsGapBits rs
  | [] => le_rfl
  | [r] => le_rfl
  | r₁ :: r₂ :: tail => by
    simp only [mergeGapPairs, runsGapBits_cons]
    have h1 := gapStreamBits_mergeTwoGapStreams_le_sum r₁ r₂
    have h2 := runsGapBits_mergeGapPairs_le_self tail
    omega

theorem gapStreamBits_mergeGapRuns_le (rs : List (List ℕ)) :
    gapStreamBits (mergeGapRuns rs) ≤ runsGapBits rs := by
  induction hlen : rs.length using Nat.strong_induction_on generalizing rs with
  | h n ih =>
    cases rs with
    | nil => simp [mergeGapRuns, gapStreamBits, runsGapBits]
    | cons r₁ rest =>
      cases rest with
      | nil => simp [mergeGapRuns, runsGapBits]
      | cons r₂ tail =>
        rw [mergeGapRuns]
        have hsub : (mergeGapPairs (r₁ :: r₂ :: tail)).length < n := by
          rw [mergeGapPairs_length]; simp only [List.length_cons] at hlen ⊢; omega
        exact le_trans (ih _ hsub _ rfl) (runsGapBits_mergeGapPairs_le_self _)

/-! #### Flat `max`-Free Combinator Cost Helpers (OOM-Safe) -/

private lemma ae_comp_time {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf (f a) ≤ t₂) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 4 * (ea a).length + 4 * (eb (f a)).length +
        4 * (ec (g (f a))).length + 18 := by
  rw [tm2Spec_comp_timeOf]; omega

private lemma ae_comp_space {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {s₁ s₂ : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf (f a) ≤ s₂) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 := by
  have := tm2Spec_comp_spaceOf_le M₁ M₂ a; omega

private lemma ae_pair_time {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf a ≤ t₂) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 := by
  rw [tm2Spec_pair_timeOf]; omega

private lemma ae_pair_space {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {s₁ s₂ : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf a ≤ s₂) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 := by
  have := tm2Spec_pair_spaceOf_le M₁ M₂ a; omega

private lemma ae_cond_time {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {tTest tBranch : ℕ} (hTest : M_test.timeOf a ≤ tTest)
    (hBranch : (if p a then M_t.timeOf a else M_f.timeOf a) ≤ tBranch) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤
      2 * tTest + 2 * tBranch + 6 * (ea a).length +
        4 * (eb (if p a then f a else g a)).length + 20 := by
  rw [tm2Spec_cond_timeOf]; omega

private lemma ae_cond_space {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {sTest sBranch : ℕ} (hTest : M_test.spaceOf a ≤ sTest)
    (hBranch : (if p a then M_t.spaceOf a else M_f.spaceOf a) ≤ sBranch) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤
      sTest + sBranch + 3 * (ea a).length +
        2 * (eb (if p a then f a else g a)).length + 1 := by
  have := tm2Spec_cond_spaceOf_le M_test M_t M_f a; omega

private inductive UnconsK | kIn | kTmp | kOut deriving DecidableEq

private instance : Fintype UnconsK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

/-- Linear-time uncons with default `d` (where `ea d = []`):
`[] ↦ (d, [])`, `x :: xs ↦ (x, xs)` (since `listBitEnc ea (x :: xs) = pairBitEnc ea (listBitEnc ea) (x, xs)`!). -/
private noncomputable def tmListUnconsDefault {α : Type} (ea : α → List Bool)
    (d : α) (hd : ea d = []) :
    TM2Spec (listBitEnc ea) (pairBitEnc ea (listBitEnc ea))
      (fun xs => match xs with | [] => (d, []) | x :: xs' => (x, xs')) := by
  let sl : Slot (Option Bool) Bool := ⟨fun x => x, fun _ y => y, fun _ _ => rfl, fun _ _ _ => rfl⟩
  let prog : Prog Unit (fun _ : UnconsK => Bool) (Option Bool) :=
    .seq (.act (.peek UnconsK.kIn (fun _ o => o) .done))
      (.cond (fun v => v.isSome)
        (.seq (.act (.load (fun _ => none) .done))
          (.seq (transferMapStackProg UnconsK.kIn UnconsK.kTmp _root_.id sl)
                (transferMapStackProg UnconsK.kTmp UnconsK.kOut _root_.id sl)))
        (.act (.push UnconsK.kOut (fun _ => false) (.push UnconsK.kOut (fun _ => true) .done))))
  refine TM2Spec.of_stackProg
    (K := UnconsK) (Γ := fun _ => Bool) (σ := Option Bool) (P := Unit)
    (listBitEnc ea) (pairBitEnc ea (listBitEnc ea))
    (fun xs => match xs with | [] => (d, []) | x :: xs' => (x, xs'))
    .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨trivial, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨trivial, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩, trivial⟩⟩)
    (fun xs => 4 * (listBitEnc ea xs).length + 9) 0 (fun xs => (listBitEnc ea xs).length)
    (fun xs => ?_)
  have hws : ∀ (v : Option Bool) (sIn sTmp sOut : List Bool),
      storeWorkSpace UnconsK.kIn UnconsK.kOut
        (⟨v, fun k => match k with | .kIn => sIn | .kTmp => sTmp | .kOut => sOut⟩ :
          Store (fun _ : UnconsK => Bool) (Option Bool)) = sTmp.length := by
    intro v sIn sTmp sOut; unfold storeWorkSpace
    have hf : (Finset.univ.filter (fun k : UnconsK => k ≠ UnconsK.kIn ∧ k ≠ UnconsK.kOut)) = {.kTmp} := by
      ext k; cases k <;> simp
    rw [hf, Finset.sum_singleton]
  set l := listBitEnc ea xs
  let s0 : Store (fun _ : UnconsK => Bool) (Option Bool) :=
    ⟨none, fun k => match k with | .kIn => l | .kTmp => [] | .kOut => []⟩
  have hs0 : initStore UnconsK.kIn (none : Option Bool) (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  rw [hs0]
  cases xs with
  | nil =>
    have hl : l = [] := rfl
    let sEnd : Store (fun _ : UnconsK => Bool) (Option Bool) :=
      ⟨none, fun k => match k with | .kIn => [] | .kTmp => [] | .kOut => [true, false]⟩
    have rP : RunsWithin UnconsK.kIn UnconsK.kOut (fun _ => prog)
        (.act (.peek UnconsK.kIn (fun _ o => o) .done)) s0 1 0 0 s0 :=
      RunsWithin.act_le _ s0 (by rw [hws]; rfl) (by dsimp only [Action.run, s0, hl]; rw [hws]; rfl)
    have hrun : (Action.push UnconsK.kOut (fun _ => false)
        (.push UnconsK.kOut (fun _ => true) .done)).run s0 = sEnd := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s0, hl, Function.update]
    have rF : RunsWithin UnconsK.kIn UnconsK.kOut (fun _ => prog)
        (.act (.push UnconsK.kOut (fun _ => false) (.push UnconsK.kOut (fun _ => true) .done)))
        s0 1 0 0 sEnd := by
      rw [← hrun]; exact RunsWithin.act_le _ s0 (by rw [hws]; rfl) (by rw [hrun, hws]; rfl)
    have hsEnd : sEnd = haltStore UnconsK.kOut (none : Option Bool)
        ((pairBitEnc ea (listBitEnc ea) (d, [])).map (Equiv.refl Bool)) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [pairBitEnc, hd, doubleBits, listBitEnc]
    rw [← hsEnd]
    exact (rP.seq (RunsWithin.cond_false rfl rF)).mono (by simp [hl]) (by simp) (by simp)
  | cons x xs' =>
    have hne : l ≠ [] := by
      intro h
      have hlen : l.length = 0 := by rw [h]; rfl
      simp [l, listBitEnc] at hlen
    have hhead : l.head?.isSome = true := by cases hl : l with | nil => exact absurd hl hne | cons b bs => rfl
    let s1 : Store (fun _ : UnconsK => Bool) (Option Bool) :=
      ⟨l.head?, fun k => match k with | .kIn => l | .kTmp => [] | .kOut => []⟩
    let s2 : Store (fun _ : UnconsK => Bool) (Option Bool) :=
      ⟨none, fun k => match k with | .kIn => [] | .kTmp => l.reverse | .kOut => []⟩
    let s3 : Store (fun _ : UnconsK => Bool) (Option Bool) :=
      ⟨none, fun k => match k with | .kIn => [] | .kTmp => [] | .kOut => l⟩
    have rP : RunsWithin UnconsK.kIn UnconsK.kOut (fun _ => prog)
        (.act (.peek UnconsK.kIn (fun _ o => o) .done)) s0 1 0 l.length s1 :=
      RunsWithin.act_le _ s0 (by rw [hws]; simp) (by dsimp only [Action.run, s0]; rw [hws]; simp)
    have rLd : RunsWithin UnconsK.kIn UnconsK.kOut (fun _ => prog)
        (.act (.load (fun _ => none) .done)) s1 1 0 l.length s0 :=
      RunsWithin.act_le _ s1 (by rw [hws]; simp) (by dsimp only [Action.run, s1]; rw [hws]; simp)
    have rT1 : RunsWithin UnconsK.kIn UnconsK.kOut (fun _ => prog)
        (transferMapStackProg UnconsK.kIn UnconsK.kTmp _root_.id sl) s0 (2 * l.length + 2) 0 l.length s2 := by
      have hr := transferMapStackProg_spec (k₀ := UnconsK.kIn) (k₁ := UnconsK.kOut)
        (body := fun _ => prog) UnconsK.kIn UnconsK.kTmp (by decide) _root_.id sl s0
      have hcond : ¬ ((UnconsK.kIn ≠ UnconsK.kIn ∧ UnconsK.kIn ≠ UnconsK.kOut) ∨
          UnconsK.kTmp = UnconsK.kIn ∨ UnconsK.kTmp = UnconsK.kOut) := by decide
      have hws0 : storeWorkSpace UnconsK.kIn UnconsK.kOut s0 = 0 := by rw [hws]; rfl
      have hlen : (s0.stk UnconsK.kIn).length = l.length := rfl
      simp only [hcond, ↓reduceIte, hws0, zero_add, hlen] at hr
      refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s0, Function.update]
    have rT2 : RunsWithin UnconsK.kIn UnconsK.kOut (fun _ => prog)
        (transferMapStackProg UnconsK.kTmp UnconsK.kOut _root_.id sl) s2 (2 * l.length + 2) 0 l.length s3 := by
      have hr := transferMapStackProg_spec (k₀ := UnconsK.kIn) (k₁ := UnconsK.kOut)
        (body := fun _ => prog) UnconsK.kTmp UnconsK.kOut (by decide) _root_.id sl s2
      have hws2 : storeWorkSpace UnconsK.kIn UnconsK.kOut s2 = l.length := by rw [hws]; simp
      have hlen : (s2.stk UnconsK.kTmp).length = l.length := by simp [s2]
      simp only [or_true, ↓reduceIte, add_zero, hws2, hlen] at hr
      refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s2, Function.update]
    have hs3 : s3 = haltStore UnconsK.kOut (none : Option Bool)
        ((pairBitEnc ea (listBitEnc ea) (x, xs')).map (Equiv.refl Bool)) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [l, pairBitEnc, listBitEnc]
    rw [← hs3]
    exact (rP.seq (RunsWithin.cond_true hhead (rLd.seq (rT1.seq rT2)))).mono (by omega) (by simp) (by simp)

private lemma tmListUnconsDefault_timeOf_le {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = [])
    (xs : List α) :
    (tmListUnconsDefault ea d hd).timeOf xs ≤ 4 * (listBitEnc ea xs).length + 11 := le_rfl

private lemma tmListUnconsDefault_spaceOf_le {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = [])
    (xs : List α) :
    (tmListUnconsDefault ea d hd).spaceOf xs ≤ 3 * (listBitEnc ea xs).length + 3 := by
  change (listBitEnc ea xs).length + 0 + 1 + (listBitEnc ea xs).length +
    (pairBitEnc ea (listBitEnc ea) (match xs with | [] => (d, []) | x :: xs' => (x, xs'))).length ≤ _
  cases xs with
  | nil => simp [listBitEnc, pairBitEnc, hd, doubleBits]
  | cons x xs' => simp [listBitEnc, pairBitEnc]; omega

/-- One iteration step for `tmMergeGapRuns`. -/
private def mergeRunsStep : List (List ℕ) → List (List ℕ) ⊕ List ℕ
  | [] => .inr []
  | [r] => .inr r
  | r₁ :: r₂ :: rs => .inl (mergeGapPairs (r₁ :: r₂ :: rs))

private def unconsDefault {α : Type} (d : α) : List α → α × List α
  | [] => (d, [])
  | x :: xs => (x, xs)

private noncomputable def tmUnconsRuns :
    TM2Spec (listBitEnc natListEnc) (pairBitEnc natListEnc (listBitEnc natListEnc)) (unconsDefault []) :=
  (tmListUnconsDefault natListEnc [] rfl).weaken
    (fun rs => by cases rs <;> rfl) _ _ (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmMergeRunsStep :
    TM2Spec (listBitEnc natListEnc) (sumBitEnc (listBitEnc natListEnc) natListEnc) mergeRunsStep := by
  let mHead : TM2Spec (listBitEnc natListEnc) natListEnc (fun rs => (unconsDefault [] rs).1) :=
    TM2Spec.comp tmUnconsRuns (TM2Spec.fst natListEnc (listBitEnc natListEnc))
  let mTail : TM2Spec (listBitEnc natListEnc) (listBitEnc natListEnc) (fun rs => (unconsDefault [] rs).2) :=
    TM2Spec.comp tmUnconsRuns (TM2Spec.snd natListEnc (listBitEnc natListEnc))
  let mTailNil : TM2Spec (listBitEnc natListEnc) boolBitEnc (fun rs => (unconsDefault [] rs).2.isEmpty) :=
    TM2Spec.comp mTail (tmListIsNil natListEnc)
  let mDone : TM2Spec (listBitEnc natListEnc) (sumBitEnc (listBitEnc natListEnc) natListEnc)
      (fun rs => .inr (unconsDefault [] rs).1) :=
    TM2Spec.comp mHead (tmInr (listBitEnc natListEnc) natListEnc)
  let mStep : TM2Spec (listBitEnc natListEnc) (sumBitEnc (listBitEnc natListEnc) natListEnc)
      (fun rs => .inl (mergeGapPairs rs)) :=
    TM2Spec.comp tmMergeGapPairs (tmInl (listBitEnc natListEnc) natListEnc)
  let mFull := TM2Spec.cond mTailNil mDone mStep
  exact mFull.weaken
    (fun rs => by
      cases rs with
      | nil => rfl
      | cons r₁ rest =>
        cases rest with
        | nil => rfl
        | cons r₂ tail => rfl)
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmMergeRunsStep_timeOf_le (rs : List (List ℕ)) :
    tmMergeRunsStep.timeOf rs ≤ 8200 * (runsGapBits rs + 1) := by
  have hL : (listBitEnc natListEnc rs).length ≤ 4 * runsGapBits rs := listBitEnc_natListEnc_length_le rs
  have hUnc : tmUnconsRuns.timeOf rs ≤ 16 * runsGapBits rs + 11 := by
    have := tmListUnconsDefault_timeOf_le natListEnc [] rfl rs; change (tmListUnconsDefault natListEnc [] rfl).timeOf rs ≤ _; omega
  have hPairLen : (pairBitEnc natListEnc (listBitEnc natListEnc) (unconsDefault [] rs)).length ≤ 4 * runsGapBits rs + 2 := by
    cases rs with
    | nil => simp [unconsDefault, pairBitEnc, natListEnc, listBitEnc, doubleBits]
    | cons r tl =>
      have : pairBitEnc natListEnc (listBitEnc natListEnc) (unconsDefault [] (r :: tl)) = listBitEnc natListEnc (r :: tl) := rfl
      rw [this]; omega
  have hHdLen : (natListEnc (unconsDefault [] rs).1).length ≤ 4 * runsGapBits rs := by
    cases rs with
    | nil => simp [unconsDefault, natListEnc, listBitEnc]
    | cons r tl =>
      have h1 : (natListEnc r).length ≤ 4 * gapStreamBits r := by rw [natListEnc_length_eq]; omega
      simp only [unconsDefault, runsGapBits_cons]; omega
  have hTlLen : (listBitEnc natListEnc (unconsDefault [] rs).2).length ≤ 4 * runsGapBits rs := by
    cases rs with
    | nil => simp [unconsDefault, listBitEnc]
    | cons r tl =>
      have h1 := listBitEnc_natListEnc_length_le tl
      simp only [unconsDefault, runsGapBits_cons]; omega
  have hHead : (TM2Spec.comp tmUnconsRuns (TM2Spec.fst natListEnc (listBitEnc natListEnc))).timeOf rs ≤ 160 * runsGapBits rs + 160 := by
    have hf : (TM2Spec.fst natListEnc (listBitEnc natListEnc)).timeOf (unconsDefault [] rs) ≤ 24 * runsGapBits rs + 10 := by
      rw [tm2Spec_fst_timeOf]; omega
    have hc := ae_comp_time tmUnconsRuns (TM2Spec.fst natListEnc (listBitEnc natListEnc)) rs hUnc hf
    omega
  have hTail : (TM2Spec.comp tmUnconsRuns (TM2Spec.snd natListEnc (listBitEnc natListEnc))).timeOf rs ≤ 160 * runsGapBits rs + 160 := by
    have hs : (TM2Spec.snd natListEnc (listBitEnc natListEnc)).timeOf (unconsDefault [] rs) ≤ 24 * runsGapBits rs + 10 := by
      rw [tm2Spec_snd_timeOf]; omega
    have hc := ae_comp_time tmUnconsRuns (TM2Spec.snd natListEnc (listBitEnc natListEnc)) rs hUnc hs
    omega
  have hTest : (TM2Spec.comp (TM2Spec.comp tmUnconsRuns (TM2Spec.snd natListEnc (listBitEnc natListEnc)))
      (tmListIsNil natListEnc)).timeOf rs ≤ 400 * runsGapBits rs + 400 := by
    have hnil : (tmListIsNil natListEnc).timeOf (unconsDefault [] rs).2 ≤ 8 * runsGapBits rs + 6 := by
      have := tmListIsNil_timeOf_le natListEnc (unconsDefault [] rs).2; omega
    have hc := ae_comp_time _ (tmListIsNil natListEnc) rs hTail hnil
    simp only [boolBitEnc, List.length_singleton] at hc; omega
  have hDone : (TM2Spec.comp (TM2Spec.comp tmUnconsRuns (TM2Spec.fst natListEnc (listBitEnc natListEnc)))
      (tmInr (listBitEnc natListEnc) natListEnc)).timeOf rs ≤ 400 * runsGapBits rs + 400 := by
    have hinr := tmInr_timeOf_le (listBitEnc natListEnc) natListEnc (unconsDefault [] rs).1
    have hc := ae_comp_time _ (tmInr (listBitEnc natListEnc) natListEnc) rs hHead hinr
    simp only [sumBitEnc, List.length_cons] at hc; omega
  have hPOut : (listBitEnc natListEnc (mergeGapPairs rs)).length ≤ 4 * runsGapBits rs := by
    have h1 := listBitEnc_natListEnc_length_le (mergeGapPairs rs)
    have h2 := runsGapBits_mergeGapPairs_le_self rs; omega
  have hStep : (TM2Spec.comp tmMergeGapPairs (tmInl (listBitEnc natListEnc) natListEnc)).timeOf rs ≤
      3600 * runsGapBits rs + 3600 := by
    have hmp := tmMergeGapPairs_timeOf_le rs
    have hinl := tmInl_timeOf_le (listBitEnc natListEnc) natListEnc (mergeGapPairs rs)
    have hc := ae_comp_time tmMergeGapPairs (tmInl (listBitEnc natListEnc) natListEnc) rs hmp hinl
    simp only [sumBitEnc, List.length_cons] at hc; omega
  dsimp only [tmMergeRunsStep, TM2Spec.weaken]
  refine le_trans (ae_cond_time _ _ _ rs hTest (tBranch := 3600 * runsGapBits rs + 3600)
    (by split_ifs <;> omega)) ?_
  have hOutLen : (sumBitEnc (listBitEnc natListEnc) natListEnc
      (if (unconsDefault [] rs).2.isEmpty = true then
        .inr (unconsDefault [] rs).1
      else .inl (mergeGapPairs rs))).length ≤ 4 * runsGapBits rs + 1 := by
    split_ifs <;> simp only [sumBitEnc, List.length_cons] <;> omega
  omega

private lemma tmMergeRunsStep_spaceOf_le (rs : List (List ℕ)) :
    tmMergeRunsStep.spaceOf rs ≤ 260 * (runsGapBits rs + 1) := by
  have hL : (listBitEnc natListEnc rs).length ≤ 4 * runsGapBits rs := listBitEnc_natListEnc_length_le rs
  have hUnc : tmUnconsRuns.spaceOf rs ≤ 12 * runsGapBits rs + 3 := by
    have := tmListUnconsDefault_spaceOf_le natListEnc [] rfl rs; change (tmListUnconsDefault natListEnc [] rfl).spaceOf rs ≤ _; omega
  have hPairLen : (pairBitEnc natListEnc (listBitEnc natListEnc) (unconsDefault [] rs)).length ≤ 4 * runsGapBits rs + 2 := by
    cases rs with
    | nil => simp [unconsDefault, pairBitEnc, natListEnc, listBitEnc, doubleBits]
    | cons r tl =>
      have : pairBitEnc natListEnc (listBitEnc natListEnc) (unconsDefault [] (r :: tl)) = listBitEnc natListEnc (r :: tl) := rfl
      rw [this]; omega
  have hHdLen : (natListEnc (unconsDefault [] rs).1).length ≤ 4 * runsGapBits rs := by
    cases rs with
    | nil => simp [unconsDefault, natListEnc, listBitEnc]
    | cons r tl =>
      have h1 : (natListEnc r).length ≤ 4 * gapStreamBits r := by rw [natListEnc_length_eq]; omega
      simp only [unconsDefault, runsGapBits_cons]; omega
  have hTlLen : (listBitEnc natListEnc (unconsDefault [] rs).2).length ≤ 4 * runsGapBits rs := by
    cases rs with
    | nil => simp [unconsDefault, listBitEnc]
    | cons r tl =>
      have h1 := listBitEnc_natListEnc_length_le tl
      simp only [unconsDefault, runsGapBits_cons]; omega
  have hHead : (TM2Spec.comp tmUnconsRuns (TM2Spec.fst natListEnc (listBitEnc natListEnc))).spaceOf rs ≤ 55 * runsGapBits rs + 15 := by
    have hf : (TM2Spec.fst natListEnc (listBitEnc natListEnc)).spaceOf (unconsDefault [] rs) ≤ 20 * runsGapBits rs + 3 := by
      rw [tm2Spec_fst_spaceOf]; omega
    have hc := ae_comp_space tmUnconsRuns (TM2Spec.fst natListEnc (listBitEnc natListEnc)) rs hUnc hf
    omega
  have hTail : (TM2Spec.comp tmUnconsRuns (TM2Spec.snd natListEnc (listBitEnc natListEnc))).spaceOf rs ≤ 55 * runsGapBits rs + 15 := by
    have hs : (TM2Spec.snd natListEnc (listBitEnc natListEnc)).spaceOf (unconsDefault [] rs) ≤ 20 * runsGapBits rs + 3 := by
      rw [tm2Spec_snd_spaceOf]; omega
    have hc := ae_comp_space tmUnconsRuns (TM2Spec.snd natListEnc (listBitEnc natListEnc)) rs hUnc hs
    omega
  have hTest : (TM2Spec.comp (TM2Spec.comp tmUnconsRuns (TM2Spec.snd natListEnc (listBitEnc natListEnc)))
      (tmListIsNil natListEnc)).spaceOf rs ≤ 75 * runsGapBits rs + 25 := by
    have hnil : (tmListIsNil natListEnc).spaceOf (unconsDefault [] rs).2 ≤ 4 * runsGapBits rs + 2 := by
      have := tmListIsNil_spaceOf_le natListEnc (unconsDefault [] rs).2; omega
    have hc := ae_comp_space _ (tmListIsNil natListEnc) rs hTail hnil
    simp only [boolBitEnc, List.length_singleton] at hc; omega
  have hDone : (TM2Spec.comp (TM2Spec.comp tmUnconsRuns (TM2Spec.fst natListEnc (listBitEnc natListEnc)))
      (tmInr (listBitEnc natListEnc) natListEnc)).spaceOf rs ≤ 90 * runsGapBits rs + 25 := by
    have hinr := tmInr_spaceOf_le (listBitEnc natListEnc) natListEnc (unconsDefault [] rs).1
    have hc := ae_comp_space _ (tmInr (listBitEnc natListEnc) natListEnc) rs hHead hinr
    simp only [sumBitEnc, List.length_cons] at hc; omega
  have hPOut : (listBitEnc natListEnc (mergeGapPairs rs)).length ≤ 4 * runsGapBits rs := by
    have h1 := listBitEnc_natListEnc_length_le (mergeGapPairs rs)
    have h2 := runsGapBits_mergeGapPairs_le_self rs; omega
  have hStep : (TM2Spec.comp tmMergeGapPairs (tmInl (listBitEnc natListEnc) natListEnc)).spaceOf rs ≤
      160 * runsGapBits rs + 140 := by
    have hmp := tmMergeGapPairs_spaceOf_le rs
    have hinl := tmInl_spaceOf_le (listBitEnc natListEnc) natListEnc (mergeGapPairs rs)
    have hc := ae_comp_space tmMergeGapPairs (tmInl (listBitEnc natListEnc) natListEnc) rs hmp hinl
    simp only [sumBitEnc, List.length_cons] at hc; omega
  dsimp only [tmMergeRunsStep, TM2Spec.weaken]
  refine le_trans (ae_cond_space _ _ _ rs hTest (sBranch := 160 * runsGapBits rs + 140)
    (by split_ifs <;> omega)) ?_
  have hOutLen : (sumBitEnc (listBitEnc natListEnc) natListEnc
      (if (unconsDefault [] rs).2.isEmpty = true then
        .inr (unconsDefault [] rs).1
      else .inl (mergeGapPairs rs))).length ≤ 4 * runsGapBits rs + 1 := by
    split_ifs <;> simp only [sumBitEnc, List.length_cons] <;> omega
  omega

/-- **Bottom-Up Tree Gap Merger (`tmMergeGapRuns`):**
Merges `k` gap-encoded streams in `⌈log₂ k⌉` passes using `tmMergeGapPairs`,
taking `O((log(k + 1) + 2) * (runsGapBits rs + 1))` steps and `O(runsGapBits rs + 1)` space! -/
noncomputable def tmMergeGapRuns :
    TM2Spec (listBitEnc natListEnc) natListEnc mergeGapRuns :=
  tmLoopBounded mergeGapRuns tmMergeRunsStep
    (fun rs => (Nat.log 2 (rs.length + 1) + 2) * (16500 * (runsGapBits rs + 1)))
    (fun rs => 260 * (runsGapBits rs + 1))
    (fun rs => by
      have hK : mergeGapPasses rs ≤ Nat.log 2 (rs.length + 1) + 2 := mergeGapPasses_le_log rs
      refine loopTrace_of_measure_le
        (step := mergeRunsStep)
        (I := fun cur => runsGapBits cur ≤ runsGapBits rs)
        (Φ := fun cur => mergeGapPasses cur - 1)
        (final := mergeGapRuns)
        (K := Nat.log 2 (rs.length + 1) + 2)
        (stepT := 16500 * (runsGapBits rs + 1))
        (stepS := 260 * (runsGapBits rs + 1))
        (fun cur hcur => by
          have ht := tmMergeRunsStep_timeOf_le cur
          have hs := tmMergeRunsStep_spaceOf_le cur
          have hLcur := listBitEnc_natListEnc_length_le cur
          cases cur with
          | nil =>
            refine ⟨by simp [mergeRunsStep, natListEnc, listBitEnc]; omega,
              by simp [mergeRunsStep, natListEnc, listBitEnc]; omega, by simp [mergeRunsStep, mergeGapRuns]⟩
          | cons r₁ rest =>
            cases rest with
            | nil =>
              have hlen1 : (natListEnc r₁).length ≤ 4 * runsGapBits [r₁] := by
                rw [natListEnc_length_eq, runsGapBits_cons, runsGapBits_nil]; omega
              refine ⟨by simp only [mergeRunsStep]; omega,
                by simp only [mergeRunsStep]; omega, by simp [mergeRunsStep, mergeGapRuns]⟩
            | cons r₂ tail =>
              have h1 := listBitEnc_natListEnc_length_le (mergeGapPairs (r₁ :: r₂ :: tail))
              have h2 := runsGapBits_mergeGapPairs_le_self (r₁ :: r₂ :: tail)
              refine ⟨by simp only [mergeRunsStep]; omega, by simp only [mergeRunsStep]; omega, ?_⟩
              simp only [mergeRunsStep]
              refine ⟨le_trans h2 hcur, ?_, ?_⟩
              · conv_rhs => rw [mergeGapRuns]
              · have hp : mergeGapPasses (r₁ :: r₂ :: tail) =
                    1 + mergeGapPasses (mergeGapPairs (r₁ :: r₂ :: tail)) := by
                  conv_lhs => rw [mergeGapPasses]
                have hp2 : 1 ≤ mergeGapPasses (mergeGapPairs (r₁ :: r₂ :: tail)) := by
                  cases hmp : mergeGapPairs (r₁ :: r₂ :: tail) with
                  | nil => rw [mergeGapPasses]
                  | cons a rest' =>
                    cases rest' with
                    | nil => rw [mergeGapPasses]
                    | cons b tl' => rw [mergeGapPasses]; omega
                omega)
        rs le_rfl (by omega))

/-- **Time Bound of `tmMergeGapRuns`:** `O((log(k + 1) + 2) * (runsGapBits rs + 1))`. -/
theorem tmMergeGapRuns_timeOf_le (rs : List (List ℕ)) :
    tmMergeGapRuns.timeOf rs ≤
      16600 * (Nat.log 2 (rs.length + 1) + 2) * (runsGapBits rs + 1) := by
  dsimp only [tmMergeGapRuns]
  rw [tmLoopBounded_timeOf]
  have hIn := listBitEnc_natListEnc_length_le rs
  have hOut : (natListEnc (mergeGapRuns rs)).length ≤ 4 * runsGapBits rs := by
    rw [natListEnc_length_eq]; have := gapStreamBits_mergeGapRuns_le rs; omega
  set G := Nat.log 2 (rs.length + 1) + 2
  have hG : 2 ≤ G := by omega
  have h1 : 32 * (runsGapBits rs + 1) + 14 ≤ 100 * G * (runsGapBits rs + 1) := by
    have : 32 * (runsGapBits rs + 1) + 14 ≤ 200 * (runsGapBits rs + 1) := by omega
    have : 200 * (runsGapBits rs + 1) ≤ 100 * G * (runsGapBits rs + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : G * (16500 * (runsGapBits rs + 1)) + 100 * G * (runsGapBits rs + 1) =
      16600 * G * (runsGapBits rs + 1) := by ring
  omega

/-- **Space Bound of `tmMergeGapRuns`:** `O(runsGapBits rs + 1)`. -/
theorem tmMergeGapRuns_spaceOf_le (rs : List (List ℕ)) :
    tmMergeGapRuns.spaceOf rs ≤ 280 * (runsGapBits rs + 1) := by
  dsimp only [tmMergeGapRuns]
  rw [tmLoopBounded_spaceOf]
  have hIn := listBitEnc_natListEnc_length_le rs
  have hOut : (natListEnc (mergeGapRuns rs)).length ≤ 4 * runsGapBits rs := by
    rw [natListEnc_length_eq]; have := gapStreamBits_mergeGapRuns_le rs; omega
  omega

/-- **Double-Jensen Time Bound for `tmMergeGapRuns` (Proposition 2 Core):**
Connects `tmMergeGapRuns.timeOf rs` directly to `PrimeMTM.double_jensen_runs_bound`! -/
theorem tmMergeGapRuns_timeOf_double_jensen {rs : List (List ℕ)} {X X' : ℕ} {t₀ : ℝ}
    (hrs : rs ≠ []) (hX : X < X')
    (hne : ∀ r ∈ rs, r ≠ [])
    (hmem : ∀ r ∈ rs, ∀ x ∈ gapDecode r, X ≤ x ∧ x < X')
    (hMt : ((rs.map List.length).sum : ℝ) ≤ t₀) :
    (tmMergeGapRuns.timeOf rs : ℝ) ≤
      16600 * ((Nat.log 2 (rs.length + 1) + 2 : ℕ) : ℝ) *
        ((rs.length : ℝ) * (((scNatEnc X').length : ℝ) + 4) +
          t₀ * (Real.log ((rs.length : ℝ) * ((X' - X : ℕ) : ℝ) / t₀ + 1) / Real.log 2 + 2) + 1) := by
  have ht : (tmMergeGapRuns.timeOf rs : ℝ) ≤
      16600 * ((Nat.log 2 (rs.length + 1) + 2 : ℕ) : ℝ) * ((runsGapBits rs : ℝ) + 1) := by
    exact_mod_cast tmMergeGapRuns_timeOf_le rs
  have hruns : (runsGapBits rs : ℝ) = ((rs.map gapStreamBits).sum : ℝ) + (rs.length : ℝ) := by
    have hnat : runsGapBits rs = (rs.map gapStreamBits).sum + rs.length := by
      induction rs with
      | nil => simp [runsGapBits]
      | cons r tl ih => simp [runsGapBits]; omega
    exact_mod_cast hnat
  have hdj := double_jensen_gapStreams_bound hrs hX hne hmem hMt
  have hfac : (0 : ℝ) ≤ 16600 * ((Nat.log 2 (rs.length + 1) + 2 : ℕ) : ℝ) := by positivity
  have hsum : (runsGapBits rs : ℝ) + 1 ≤
      (rs.length : ℝ) * (((scNatEnc X').length : ℝ) + 4) +
        t₀ * (Real.log ((rs.length : ℝ) * ((X' - X : ℕ) : ℝ) / t₀ + 1) / Real.log 2 + 2) + 1 := by
    linarith
  exact le_trans ht (mul_le_mul_of_nonneg_left hsum hfac)

/-! ### 3.4 Linear-Pass Sequential Accumulator Merger (`tmFoldMergeGapStreams`) -/

/-- Exact cumulative cost of left-folding `mergeTwoGapStreams` from accumulator bit-budget `accB`. -/
def foldMergeCost (accB : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | r :: tail => (accB + gapStreamBits r + 1) + foldMergeCost (accB + gapStreamBits r) tail

lemma foldMergeCost_mono {a b : ℕ} (hab : a ≤ b) :
    ∀ rs : List (List ℕ), foldMergeCost a rs ≤ foldMergeCost b rs
  | [] => le_rfl
  | r :: tail => by
    simp only [foldMergeCost]
    have ih := foldMergeCost_mono (by omega : a + gapStreamBits r ≤ b + gapStreamBits r) tail
    omega

lemma gapStreamBits_foldl_merge_le (acc : List ℕ) (rs : List (List ℕ)) :
    gapStreamBits (rs.foldl mergeTwoGapStreams acc) ≤ gapStreamBits acc + runsGapBits rs := by
  induction rs generalizing acc with
  | nil => simp [runsGapBits_nil]
  | cons r tail ih =>
    simp only [List.foldl_cons, runsGapBits_cons]
    have h1 := ih (mergeTwoGapStreams acc r)
    have h2 := gapStreamBits_mergeTwoGapStreams_le_sum acc r
    omega

private lemma fmWorkSpace (subs : Unit → FinTM2) (v : Famσ FamHostσ subs)
    (sIn sAcc sCur sOut : List Bool)
    (subStk : ∀ i : Unit, ∀ j : (subs i).K, List ((subs i).Γ j)) :
    let _ := (subs ()).kDecidableEq
    let _ := (subs ()).kFin
    storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut)
      (⟨v, combineFamStk subs (fun k => match k with
        | .kIn => sIn | .kTmp1 => sAcc | .kTmp2 => sCur | .kOut => sOut) subStk⟩ :
        Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs)) =
    sAcc.length + sCur.length + totalSubSpace (subs ()) (subStk ()) :=
  pmWorkSpace subs v sIn sAcc sCur sOut subStk

/-- **Linear-Pass Sequential Band-Stream Merger (`tmFoldMergeGapStreams`):**
Computes `rs.foldl mergeTwoGapStreams []` in ONE pass over `rs` (never copying the remaining tail
of `rs`!), taking `O(foldMergeCost 0 rs + runsGapBits rs + 1)` steps and `O(runsGapBits rs + 1)`
working space! Used to fold dyadic band streams `[G_{r₀}, …, G₀]` in decreasing order of `r`. -/
noncomputable def tmFoldMergeGapStreams :
    TM2Spec (listBitEnc natListEnc) natListEnc (fun rs => rs.foldl mergeTwoGapStreams []) := by
  let M := tmMergeTwoGapStreams
  let subs : Unit → FinTM2 := fun _ => M.tm
  let _ := M.tm.kDecidableEq
  let _ := M.tm.kFin
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp1)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp2)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kOut)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inr ⟨(), M.tm.k₀⟩)) :=
    ⟨M.inputAlphabet.symm false⟩
  let slAcc : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp1)) :=
    fhSl.liftFamEquiv (Equiv.refl Bool)
  let slCur : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp2)) :=
    fhSl.liftFamEquiv (Equiv.refl Bool)
  let slSubOut : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inr ⟨(), M.tm.k₁⟩)) :=
    fhSl.liftFamEquiv M.outputAlphabet
  let dblToSubProg : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (.act (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done))
      (.loop (fun v => v.1.1.isSome)
        (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun v => M.inputAlphabet.symm (v.1.1.getD false))
          (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
            (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done)))))
  let loopBody : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (famDecodeDoubleProg (subs := subs) .kIn .kTmp2)
    (.seq (transferMapStackProg (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slCur)
    (.seq (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
                  (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done)))
    (.seq dblToSubProg
    (.seq (runFamilyProg subs ())
    (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl PairMergeK.kTmp1) M.outputAlphabet slSubOut)
          (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)))))))
  let prog : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done))
    (.seq (.loop (fun v => v.1.2.1) loopBody)
          (transferMapStackProg (.inl PairMergeK.kTmp1) (.inl PairMergeK.kOut) _root_.id slAcc))
  refine TM2Spec.of_stackProg
    (K := FamK PairMergeK subs) (Γ := FamΓ (fun _ : PairMergeK => Bool) subs)
    (σ := Famσ FamHostσ subs) (P := Unit)
    (listBitEnc natListEnc) natListEnc (fun rs => rs.foldl mergeTwoGapStreams [])
    (.inl .kIn) (.inl .kOut) (fhInit, none) (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨famDecodeDoubleProg_noPush PairMergeK.kIn PairMergeK.kTmp2 PairMergeK.kIn (by decide),
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨⟨by simp, ⟨by simp, trivial⟩⟩,
      ⟨⟨trivial, ⟨by simp, ⟨by simp, trivial⟩⟩⟩,
      ⟨runFamilyProg_noPush subs () PairMergeK.kIn,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _, trivial⟩⟩⟩⟩⟩⟩,
      transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨famDecodeDoubleProg_noPop PairMergeK.kIn PairMergeK.kTmp2 PairMergeK.kOut (by decide),
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨trivial,
      ⟨⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩,
      ⟨runFamilyProg_noPop subs () PairMergeK.kOut,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _, trivial⟩⟩⟩⟩⟩⟩,
      transferMapStackProg_noPop _ _ _ (by simp) _ _⟩⟩)
    (fun rs => 720 * foldMergeCost 0 rs + 6 * runsGapBits rs + 20)
    0
    (fun rs => 60 * runsGapBits rs + 60)
    (fun rs => ?_)
  set B : ℕ := 60 * runsGapBits rs + 60
  have htot_halt : ∀ l : List (M.tm.Γ M.tm.k₁), totalSubSpace M.tm (haltList M.tm l).stk = l.length := by
    intro l; unfold totalSubSpace
    rw [Finset.sum_eq_single M.tm.k₁ (fun k _ hk => by simp [haltList, hk]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [haltList]
  have htot_init : ∀ l : List (M.tm.Γ M.tm.k₀), totalSubSpace M.tm (initList M.tm l).stk = l.length := by
    intro l; unfold totalSubSpace
    rw [Finset.sum_eq_single M.tm.k₀ (fun k _ hk => by simp [initList, hk]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [initList]
  -- Spec for `dblToSubProg`
  have hdbl_spec : ∀ (sIn l1 l2 : List Bool),
      2 * l1.length + l2.length ≤ B →
      RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog) dblToSubProg
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => sIn | .kTmp1 => l1.reverse | .kTmp2 => [] | .kOut => [])
          (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
        (2 * l1.length + 2) 0 B
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
          (Function.update (emptyFamStk subs) ()
            (initList M.tm ((doubleBits l1 ++ l2).map M.inputAlphabet.invFun)).stk)⟩ := by
    intro sIn l1 l2 hBl
    let stepA : Action (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      .push (.inr ⟨(), M.tm.k₀⟩) (fun v => M.inputAlphabet.symm (v.1.1.getD false))
        (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
          (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done))
    have hloop : ∀ (xs acc : List Bool),
        2 * xs.length + acc.length ≤ 2 * l1.length + l2.length →
        RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (.loop (fun v => v.1.1.isSome) (.act stepA))
          ⟨((xs.head?, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => xs.tail | .kTmp2 => [] | .kOut => [])
            (Function.update (emptyFamStk subs) () (initList M.tm (acc.map M.inputAlphabet.invFun)).stk)⟩
          (2 * xs.length + 1) 0 B
          ⟨(fhInit, none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
            (Function.update (emptyFamStk subs) ()
              (initList M.tm ((doubleBits xs.reverse ++ acc).map M.inputAlphabet.invFun)).stk)⟩ := by
      intro xs
      induction xs with
      | nil =>
        intro acc hle
        simpa [fhInit, doubleBits] using
          (RunsWithin.loop_false (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
            (body := fun _ => prog) (f := fun v => v.1.1.isSome) (p := .act stepA) rfl).mono
            le_rfl le_rfl (by
              rw [fmWorkSpace]; simp only [List.length_nil, Function.update_self]
              dsimp only [subs]; rw [htot_init]; simp at hle ⊢; omega)
      | cons b bs ih =>
        intro acc hle
        let stA : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨((some b, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => bs | .kTmp2 => [] | .kOut => [])
            (Function.update (emptyFamStk subs) () (initList M.tm (acc.map M.inputAlphabet.invFun)).stk)⟩
        let stB : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨((bs.head?, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => bs.tail | .kTmp2 => [] | .kOut => [])
            (Function.update (emptyFamStk subs) ()
              (initList M.tm ((false :: b :: acc).map M.inputAlphabet.invFun)).stk)⟩
        have hrun : stepA.run stA = stB := by
          dsimp only [stepA, Action.run, stA]
          have hne1 : (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by simp
          rw [Function.update_of_ne hne1, Function.update_of_ne hne1]
          simp only [combineFamStk, Option.getD_some]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | inl j => cases j <;> simp [combineFamStk, Function.update]
          | inr p =>
            rcases p with ⟨⟨⟩, j⟩
            by_cases hj : j = M.tm.k₀
            · subst hj; simp [combineFamStk, Function.update, initList]
            · simp [combineFamStk, Function.update, hj, initList]
        have r1 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog) (.act stepA) stA 1 0 B stB := by
          rw [← hrun]
          exact RunsWithin.act_le _ stA
            (by rw [fmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp at hle ⊢; omega)
            (by rw [hrun, fmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [List.length_tail] at hle ⊢; omega)
        have rRest := ih (false :: b :: acc) (by simp at hle ⊢; omega)
        have happ : doubleBits bs.reverse ++ (false :: b :: acc) = doubleBits (b :: bs).reverse ++ acc := by
          simp [List.reverse_cons, doubleBits_append, doubleBits, List.append_assoc]
        rw [happ] at rRest
        simpa [stA] using (RunsWithin.loop_true (f := fun v => v.1.1.isSome) rfl r1 rRest).mono
          (by simp; omega) (by simp) (by simp)
    let st0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => sIn | .kTmp1 => l1.reverse | .kTmp2 => [] | .kOut => [])
        (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
    let st1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨((l1.reverse.head?, false, false), none), combineFamStk subs
        (fun k => match k with | .kIn => sIn | .kTmp1 => l1.reverse.tail | .kTmp2 => [] | .kOut => [])
        (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
    have hst1 : (Action.pop (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs)
        (fun v o => ((o, v.1.2), v.2)) .done).run st0 = st1 := by
      dsimp only [Action.run, st0, st1, fhInit]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k with
      | inl j => cases j <;> simp [combineFamStk, Function.update]
      | inr p => simp [combineFamStk, Function.update]
    have r0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.act (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done)) st0 1 0 B st1 := by
      rw [← hst1]
      exact RunsWithin.act_le _ st0
        (by rw [fmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp; omega)
        (by rw [hst1, fmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp; omega)
    have rL := hloop l1.reverse l2 (by simp)
    simpa [dblToSubProg, stepA, st0, List.reverse_reverse] using (r0.seq rL).mono (by simp; omega) (by simp) (by simp)
  -- Main loop induction over `xs`
  have hmain : ∀ (xs : List (List ℕ)) (acc : List ℕ) (accB : ℕ),
      gapStreamBits acc ≤ accB →
      accB + runsGapBits xs ≤ runsGapBits rs →
      RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.loop (fun v => v.1.2.1) loopBody)
        ⟨((none, (listBitEnc natListEnc xs).head?.isSome, false), none),
          combineFamStk subs
            (fun k => match k with
              | .kIn => listBitEnc natListEnc xs | .kTmp1 => (natListEnc acc).reverse | .kTmp2 => [] | .kOut => [])
            (emptyFamStk subs)⟩
        (720 * foldMergeCost accB xs + 1) 0 B
        ⟨(fhInit, none),
          combineFamStk subs
            (fun k => match k with
              | .kIn => [] | .kTmp1 => (natListEnc (xs.foldl mergeTwoGapStreams acc)).reverse | .kTmp2 => [] | .kOut => [])
            (emptyFamStk subs)⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc accB hacc hle
      simpa [listBitEnc, fhInit, foldMergeCost] using
        (RunsWithin.loop_false (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
          (body := fun _ => prog) (f := fun v => v.1.2.1) (p := loopBody) rfl).mono
          le_rfl le_rfl (by
            rw [fmWorkSpace]; simp only [emptyFamStk, totalSubSpace, List.length_reverse, List.length_nil, add_zero, Finset.sum_const_zero]
            have := natListEnc_length_eq acc; omega)
    | cons r tail ih =>
      intro acc accB hacc hle
      have hlen_acc : (natListEnc acc).length = 2 * gapStreamBits acc := natListEnc_length_eq acc
      have hlen_r : (natListEnc r).length = 2 * gapStreamBits r := natListEnc_length_eq r
      have hhead : (listBitEnc natListEnc (r :: tail)).head?.isSome = true := by
        cases h : listBitEnc natListEnc (r :: tail) with
        | nil => exfalso; have h1 : (listBitEnc natListEnc (r :: tail)).length = 0 := by rw [h]; rfl
                 simp [listBitEnc] at h1
        | cons _ _ => rfl
      simp only [runsGapBits_cons] at hle
      let st0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((none, true, false), none), combineFamStk subs
          (fun k => match k with
            | .kIn => listBitEnc natListEnc (r :: tail) | .kTmp1 => (natListEnc acc).reverse | .kTmp2 => [] | .kOut => [])
          (emptyFamStk subs)⟩
      let st1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with
            | .kIn => listBitEnc natListEnc tail | .kTmp1 => (natListEnc acc).reverse | .kTmp2 => (natListEnc r).reverse | .kOut => [])
          (emptyFamStk subs)⟩
      have rDec : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (famDecodeDoubleProg (subs := subs) .kIn .kTmp2) st0 (2 * (natListEnc r).length + 4) 0 B st1 := by
        have hr := famDecodeDoubleProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut) (body := fun _ => prog)
          (subs := subs) .kIn .kTmp2 (by decide) (none, true, false)
          (fun k => match k with | .kIn => listBitEnc natListEnc (r :: tail) | .kTmp1 => (natListEnc acc).reverse | .kTmp2 => [] | .kOut => [])
          (emptyFamStk subs) (natListEnc r) (listBitEnc natListEnc tail) rfl B
          (by rw [fmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | inr p => rfl
        | inl j => cases j <;> simp [combineFamStk, Function.update]
      let st2 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => (natListEnc acc).reverse | .kTmp2 => [] | .kOut => [])
          (Function.update (emptyFamStk subs) () (initList M.tm ((natListEnc r).map M.inputAlphabet.invFun)).stk)⟩
      have rMv : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slCur)
          st1 (2 * (natListEnc r).length + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
          (body := fun _ => prog) (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) (by simp)
          M.inputAlphabet.invFun slCur st1
        have hcond : ((Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kIn ∧
            (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kOut) ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) = .inl .kIn ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) = .inl .kOut := .inl ⟨by decide, by decide⟩
        have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st1 ≤ B := by
          rw [fmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega
        have hl : (st1.stk (.inl .kTmp2)).length = (natListEnc r).length := by simp [st1, combineFamStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | inl j => cases j <;> simp [st1, combineFamStk, Function.update]
        | inr p =>
          rcases p with ⟨⟨⟩, j⟩
          by_cases hj : j = M.tm.k₀
          · subst hj; simp [st1, combineFamStk, Function.update, initList, emptyFamStk]
          · simp [st1, combineFamStk, Function.update, initList, emptyFamStk, hj]
      let st3 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => (natListEnc acc).reverse | .kTmp2 => [] | .kOut => [])
          (Function.update (emptyFamStk subs) () (initList M.tm (([true, false] ++ natListEnc r).map M.inputAlphabet.invFun)).stk)⟩
      have rSep : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
            (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done))) st2 1 0 B st3 := by
        have hrun : (Action.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
            (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done)).run st2 = st3 := by
          dsimp only [Action.run, st2, st3]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | inl j => simp [combineFamStk, Function.update]
          | inr p =>
            rcases p with ⟨⟨⟩, j⟩
            by_cases hj : j = M.tm.k₀
            · subst hj; simp [combineFamStk, Function.update, initList]
            · simp [combineFamStk, Function.update, initList, hj]
        rw [← hrun]
        exact RunsWithin.act_le _ st2
          (by rw [fmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [B]; omega)
          (by rw [hrun, fmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [B]; omega)
      let st4 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
          (Function.update (emptyFamStk subs) ()
            (initList M.tm ((pairBitEnc natListEnc natListEnc (acc, r)).map M.inputAlphabet.invFun)).stk)⟩
      have rDbl : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          dblToSubProg st3 (2 * (natListEnc acc).length + 2) 0 B st4 := by
        have hr := hdbl_spec (listBitEnc natListEnc tail) (natListEnc acc) ([true, false] ++ natListEnc r)
          (by simp [B]; omega)
        simpa [st3, st4, pairBitEnc, List.append_assoc] using hr
      let merged := mergeTwoGapStreams acc r
      rcases M.runs (acc, r) with ⟨hM, hspM⟩
      have hMtime := tmMergeTwoGapStreams_timeOf_le acc r
      have hMspace := tmMergeTwoGapStreams_spaceOf_le acc r
      have hmg_bits : gapStreamBits merged ≤ gapStreamBits acc + gapStreamBits r :=
        gapStreamBits_mergeTwoGapStreams_le_sum acc r
      have hmlen : (natListEnc merged).length = 2 * gapStreamBits merged := natListEnc_length_eq merged
      let st5 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
          (Function.update (emptyFamStk subs) ()
            (haltList M.tm ((natListEnc merged).map M.outputAlphabet.invFun)).stk)⟩
      have rRun : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (runFamilyProg subs ()) st4 (2 * M.timeOf (acc, r) + 2) 0 B st5 := by
        have hr := runFamilyProg_spec (K := PairMergeK) (Γ := fun _ => Bool) (σ := FamHostσ)
          subs () PairMergeK.kIn PairMergeK.kOut (fun _ => prog) fhInit
          (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
          hM (fun i hi c hc => hspM i hi c hc)
        have hws0 : storeWorkSpace PairMergeK.kIn PairMergeK.kOut
            (⟨fhInit, fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => [] | .kTmp2 => [] | .kOut => []⟩ :
              Store (fun _ : PairMergeK => Bool) FamHostσ) = 0 := by
          have hf : (Finset.univ.filter (fun k : PairMergeK => k ≠ PairMergeK.kIn ∧ k ≠ PairMergeK.kOut)) =
              {.kTmp1, .kTmp2} := by ext k; cases k <;> simp
          unfold storeWorkSpace; rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
        rw [hws0, zero_add] at hr
        exact hr.mono le_rfl le_rfl (by dsimp only [B, M] at hMspace ⊢; omega)
      let st6 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => (natListEnc merged).reverse | .kTmp2 => [] | .kOut => [])
          (emptyFamStk subs)⟩
      have rBack : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl PairMergeK.kTmp1) M.outputAlphabet slSubOut)
          st5 (2 * (natListEnc merged).length + 2) 0 B st6 := by
        have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
          (body := fun _ => prog) (.inr ⟨(), M.tm.k₁⟩) (.inl PairMergeK.kTmp1) (by simp)
          M.outputAlphabet slSubOut st5
        have hcond : ((Sum.inr ⟨(), M.tm.k₁⟩ : FamK PairMergeK subs) ≠ .inl .kIn ∧
            (Sum.inr ⟨(), M.tm.k₁⟩ : FamK PairMergeK subs) ≠ .inl .kOut) ∨
            (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) = .inl .kIn ∨
            (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) = .inl .kOut := .inl ⟨by simp, by simp⟩
        have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st5 ≤ B := by
          rw [fmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_halt]; simp [B]; omega
        have hl : (st5.stk (.inr ⟨(), M.tm.k₁⟩)).length = (natListEnc merged).length := by
          simp [st5, combineFamStk, Function.update, haltList]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | inl j => cases j <;> simp [st5, combineFamStk, Function.update, haltList, List.map_map]
        | inr p =>
          rcases p with ⟨⟨⟩, j⟩
          by_cases hj : j = M.tm.k₁
          · subst hj; simp [combineFamStk, Function.update, emptyFamStk]
          · simp [st5, combineFamStk, Function.update, haltList, emptyFamStk, hj]
      let st7 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((none, (listBitEnc natListEnc tail).head?.isSome, false), none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc natListEnc tail | .kTmp1 => (natListEnc merged).reverse | .kTmp2 => [] | .kOut => [])
          (emptyFamStk subs)⟩
      have rPk : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) st6 1 0 B st7 :=
        RunsWithin.act_le _ st6
          (by rw [fmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
          (by dsimp only [Action.run, st6]; rw [fmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
      have rRest := ih merged (accB + gapStreamBits r) (by omega) (by omega)
      have rAll := RunsWithin.loop_true (f := fun v => v.1.2.1) rfl
        (rDec.seq (rMv.seq (rSep.seq (rDbl.seq (rRun.seq (rBack.seq rPk)))))) rRest
      have hMt : M.timeOf (acc, r) ≤ 340 * (gapStreamBits acc + gapStreamBits r + 1) := hMtime
      simpa [st0, hhead, loopBody, foldMergeCost, List.foldl_cons, merged] using
        rAll.mono (by omega) (by simp) (by simp)
  -- Assemble prologue + `hmain` + epilogue (`kTmp1 -> kOut`)
  let s0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(fhInit, none), combineFamStk subs
      (fun k => match k with | .kIn => listBitEnc natListEnc rs | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
      (emptyFamStk subs)⟩
  have hs0 : initStore (.inl PairMergeK.kIn) (fhInit, none) ((listBitEnc natListEnc rs).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k with
    | inl j => cases j <;> simp [combineFamStk]
    | inr p => simp [combineFamStk, emptyFamStk]
  let s1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨((none, (listBitEnc natListEnc rs).head?.isSome, false), none), combineFamStk subs
      (fun k => match k with | .kIn => listBitEnc natListEnc rs | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
      (emptyFamStk subs)⟩
  have rP0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
      (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [fmWorkSpace]; simp [emptyFamStk, totalSubSpace])
      (by dsimp only [Action.run, s0]; rw [fmWorkSpace]; simp [emptyFamStk, totalSubSpace])
  let res := rs.foldl mergeTwoGapStreams []
  have hres_bits : gapStreamBits res ≤ runsGapBits rs := by
    have := gapStreamBits_foldl_merge_le [] rs; simp [gapStreamBits_nil] at this; exact this
  have hres_len : (natListEnc res).length = 2 * gapStreamBits res := natListEnc_length_eq res
  let s2 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(fhInit, none), combineFamStk subs
      (fun k => match k with | .kIn => [] | .kTmp1 => (natListEnc res).reverse | .kTmp2 => [] | .kOut => [])
      (emptyFamStk subs)⟩
  have rMain : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
      (.loop (fun v => v.1.2.1) loopBody) s1 (720 * foldMergeCost 0 rs + 1) 0 B s2 := by
    simpa [s1, s2, res, natListEnc, listBitEnc] using hmain rs [] 0 le_rfl (by omega)
  let sEnd : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(fhInit, none), combineFamStk subs
      (fun k => match k with | .kIn => [] | .kTmp1 => [] | .kTmp2 => [] | .kOut => natListEnc res)
      (emptyFamStk subs)⟩
  have rOut : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl PairMergeK.kTmp1) (.inl PairMergeK.kOut) _root_.id slAcc)
      s2 (2 * (natListEnc res).length + 2) 0 B sEnd := by
    have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
      (body := fun _ => prog) (.inl PairMergeK.kTmp1) (.inl PairMergeK.kOut) (by decide) _root_.id slAcc s2
    have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) s2 ≤ B := by
      rw [fmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega
    have hl : (s2.stk (.inl .kTmp1)).length = (natListEnc res).length := by simp [s2, combineFamStk]
    simp only [or_true, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k with
    | inl j => cases j <;> simp [s2, combineFamStk, Function.update]
    | inr p => simp [s2, combineFamStk, Function.update]
  have hsEnd : sEnd = haltStore (.inl PairMergeK.kOut) (fhInit, none)
      ((natListEnc res).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k with
    | inl j => cases j <;> simp [combineFamStk]
    | inr p => simp [combineFamStk, emptyFamStk]
  rw [hs0, ← hsEnd]
  exact (rP0.seq (rMain.seq rOut)).mono (by omega) (by simp) (by simp)

theorem tmFoldMergeGapStreams_timeOf_le (rs : List (List ℕ)) :
    tmFoldMergeGapStreams.timeOf rs ≤ 720 * foldMergeCost 0 rs + 6 * runsGapBits rs + 22 := le_rfl

theorem tmFoldMergeGapStreams_spaceOf_le (rs : List (List ℕ)) :
    tmFoldMergeGapStreams.spaceOf rs ≤ 70 * (runsGapBits rs + 1) := by
  change 60 * runsGapBits rs + 60 + 0 + 1 +
    (listBitEnc natListEnc rs).length +
    (natListEnc (rs.foldl mergeTwoGapStreams [])).length ≤ _
  have h1 := listBitEnc_natListEnc_length_le rs
  have h2 : (natListEnc (rs.foldl mergeTwoGapStreams [])).length ≤ 2 * runsGapBits rs := by
    rw [natListEnc_length_eq]
    have := gapStreamBits_foldl_merge_le [] rs; simp [gapStreamBits_nil] at this; omega
  omega

/-! ### 3.5 Gap-Stream Decoder (`tmGapDecodeBool`) & Amortized Range Scanner (`tmScanRangeGaps`) -/

private inductive OptConvK | kIn | kTmp | kOut deriving DecidableEq

private instance : Fintype OptConvK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def nlToOptΓ : OptConvK → Type
  | .kIn => Bool
  | .kTmp => Option Bool
  | .kOut => Option Bool

private def optToDouble : List (Option Bool) → List Bool
  | [] => []
  | some b :: os => false :: b :: optToDouble os
  | none :: os => true :: false :: optToDouble os

private lemma optToDouble_append (a b : List (Option Bool)) :
    optToDouble (a ++ b) = optToDouble a ++ optToDouble b := by
  induction a with
  | nil => rfl
  | cons o os ih => cases o <;> simp [optToDouble, ih]

private lemma optToDouble_map_some (bs : List Bool) :
    optToDouble (bs.map some) = doubleBits bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [optToDouble, doubleBits, ih]

private lemma optToDouble_encodeNatList (L : List ℕ) :
    optToDouble (encodeNatList L) = natListEnc L := by
  induction L with
  | nil => rfl
  | cons n ns ih =>
    simp only [encodeNatList, List.flatMap_cons, encodeNatDelim, natListEnc, listBitEnc,
      optToDouble_append, optToDouble_map_some, optToDouble]
    change doubleBits (scNatEnc n) ++ [true, false] ++ optToDouble (encodeNatList ns) =
      doubleBits (scNatEnc n) ++ [true, false] ++ natListEnc ns
    rw [ih]

private lemma encodeNatList_length_eq_gapStreamBits (L : List ℕ) :
    (encodeNatList L).length = gapStreamBits L := by
  rw [encodeNatList_length]; rfl

/-- Linear-time converter `natListEnc L ↦ encodeNatList L` (for `tmGapDecodeRev`). -/
private noncomputable def tmNatListToOptionEnc :
    TM2Spec natListEnc encodeNatList _root_.id := by
  let sl : Slot (Option (Option Bool) × Bool × Bool) (Option Bool) :=
    ⟨fun v => v.1, fun v o => (o, v.2), fun _ _ => rfl, fun _ _ _ => rfl⟩
  let stepAct : Action nlToOptΓ (Option (Option Bool) × Bool × Bool) :=
    .pop OptConvK.kIn (fun v o => (v.1, o.getD true, v.2.2))
      (.pop OptConvK.kIn (fun v o => (v.1, v.2.1, o.getD false))
        (.branch (fun v => v.2.1)
          (.push OptConvK.kTmp (fun _ => none)
            (.peek OptConvK.kIn (fun _ o => (none, o.isSome, false)) .done))
          (.push OptConvK.kTmp (fun v => some v.2.2)
            (.peek OptConvK.kIn (fun _ o => (none, o.isSome, false)) .done))))
  let prog : Prog Unit nlToOptΓ (Option (Option Bool) × Bool × Bool) :=
    .seq (.act (.peek OptConvK.kIn (fun _ o => (none, o.isSome, false)) .done))
      (.seq (.loop (fun v => v.2.1) (.act stepAct))
            (transferMapStackProg OptConvK.kTmp OptConvK.kOut _root_.id sl))
  refine TM2Spec.of_stackProg
    (K := OptConvK) (Γ := nlToOptΓ) (σ := Option (Option Bool) × Bool × Bool) (P := Unit)
    natListEnc encodeNatList _root_.id
    .kIn .kOut (none, false, false) (Equiv.refl Bool) (Equiv.refl (Option Bool))
    (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun L => 4 * gapStreamBits L + 8) 0 (fun L => gapStreamBits L)
    (fun L => ?_)
  have hws : ∀ (v : Option (Option Bool) × Bool × Bool) (sIn : List Bool) (sTmp sOut : List (Option Bool)),
      storeWorkSpace OptConvK.kIn OptConvK.kOut
        (⟨v, fun k => match k with | .kIn => sIn | .kTmp => sTmp | .kOut => sOut⟩ :
          Store nlToOptΓ (Option (Option Bool) × Bool × Bool)) = sTmp.length := by
    intro v sIn sTmp sOut; unfold storeWorkSpace
    have hf : (Finset.univ.filter (fun k : OptConvK => k ≠ OptConvK.kIn ∧ k ≠ OptConvK.kOut)) = {.kTmp} := by
      ext k; cases k <;> simp
    rw [hf, Finset.sum_singleton]
  set B := gapStreamBits L
  have hloop : ∀ (os acc : List (Option Bool)),
      os.length + acc.length ≤ B →
      RunsWithin OptConvK.kIn OptConvK.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act stepAct))
        ⟨(none, (optToDouble os).head?.isSome, false), fun k => match k with
          | .kIn => optToDouble os | .kTmp => acc | .kOut => []⟩
        (2 * os.length + 1) 0 B
        ⟨(none, false, false), fun k => match k with
          | .kIn => [] | .kTmp => os.reverse ++ acc | .kOut => []⟩ := by
    intro os
    induction os with
    | nil =>
      intro acc hle
      simpa [optToDouble] using
        (RunsWithin.loop_false (k₀ := OptConvK.kIn) (k₁ := OptConvK.kOut)
          (body := fun _ => prog) (f := fun v => v.2.1) (p := .act stepAct) rfl).mono
          le_rfl le_rfl (by rw [hws]; simp at hle ⊢; omega)
    | cons o rest ih =>
      intro acc hle
      cases o with
      | none =>
        let stA : Store nlToOptΓ (Option (Option Bool) × Bool × Bool) :=
          ⟨(none, true, false), fun k => match k with | .kIn => true :: false :: optToDouble rest | .kTmp => acc | .kOut => []⟩
        let stB : Store nlToOptΓ (Option (Option Bool) × Bool × Bool) :=
          ⟨(none, (optToDouble rest).head?.isSome, false), fun k => match k with
            | .kIn => optToDouble rest | .kTmp => none :: acc | .kOut => []⟩
        have hrun : stepAct.run stA = stB := by
          dsimp only [stepAct, Action.run, stA, stB]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin OptConvK.kIn OptConvK.kOut (fun _ => prog) (.act stepAct) stA 1 0 B stB := by
          rw [← hrun]; exact RunsWithin.act_le _ stA (by rw [hws]; simp at hle ⊢; omega) (by rw [hrun, hws]; simp at hle ⊢; omega)
        have rRest := ih (none :: acc) (by simp at hle ⊢; omega)
        have happ : rest.reverse ++ (none :: acc) = (none :: rest).reverse ++ acc := by simp
        rw [happ] at rRest
        simpa [optToDouble, stA] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (by simp) (by simp)
      | some b =>
        let stA : Store nlToOptΓ (Option (Option Bool) × Bool × Bool) :=
          ⟨(none, true, false), fun k => match k with | .kIn => false :: b :: optToDouble rest | .kTmp => acc | .kOut => []⟩
        let stB : Store nlToOptΓ (Option (Option Bool) × Bool × Bool) :=
          ⟨(none, (optToDouble rest).head?.isSome, false), fun k => match k with
            | .kIn => optToDouble rest | .kTmp => some b :: acc | .kOut => []⟩
        have hrun : stepAct.run stA = stB := by
          dsimp only [stepAct, Action.run, stA, stB]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin OptConvK.kIn OptConvK.kOut (fun _ => prog) (.act stepAct) stA 1 0 B stB := by
          rw [← hrun]; exact RunsWithin.act_le _ stA (by rw [hws]; simp at hle ⊢; omega) (by rw [hrun, hws]; simp at hle ⊢; omega)
        have rRest := ih (some b :: acc) (by simp at hle ⊢; omega)
        have happ : rest.reverse ++ (some b :: acc) = (some b :: rest).reverse ++ acc := by simp
        rw [happ] at rRest
        simpa [optToDouble, stA] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (by simp) (by simp)
  let s0 : Store nlToOptΓ (Option (Option Bool) × Bool × Bool) :=
    ⟨(none, false, false), fun k => match k with | .kIn => optToDouble (encodeNatList L) | .kTmp => [] | .kOut => []⟩
  have hs0 : initStore OptConvK.kIn (none, false, false) ((natListEnc L).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [optToDouble_encodeNatList]
  let s1 : Store nlToOptΓ (Option (Option Bool) × Bool × Bool) :=
    ⟨(none, (optToDouble (encodeNatList L)).head?.isSome, false), fun k => match k with
      | .kIn => optToDouble (encodeNatList L) | .kTmp => [] | .kOut => []⟩
  have r0 : RunsWithin OptConvK.kIn OptConvK.kOut (fun _ => prog)
      (.act (.peek OptConvK.kIn (fun _ o => (none, o.isSome, false)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [hws]; simp) (by dsimp only [Action.run, s0]; rw [hws]; simp)
  have hlen : (encodeNatList L).length = B := encodeNatList_length_eq_gapStreamBits L
  let s2 : Store nlToOptΓ (Option (Option Bool) × Bool × Bool) :=
    ⟨(none, false, false), fun k => match k with | .kIn => [] | .kTmp => (encodeNatList L).reverse | .kOut => []⟩
  have rL : RunsWithin OptConvK.kIn OptConvK.kOut (fun _ => prog)
      (.loop (fun v => v.2.1) (.act stepAct)) s1 (2 * B + 1) 0 B s2 := by
    simpa [s1, s2, hlen] using hloop (encodeNatList L) [] (by simp [hlen])
  let sEnd : Store nlToOptΓ (Option (Option Bool) × Bool × Bool) :=
    ⟨(none, false, false), fun k => match k with | .kIn => [] | .kTmp => [] | .kOut => encodeNatList L⟩
  have rOut : RunsWithin OptConvK.kIn OptConvK.kOut (fun _ => prog)
      (transferMapStackProg OptConvK.kTmp OptConvK.kOut _root_.id sl) s2 (2 * B + 2) 0 B sEnd := by
    have hr := transferMapStackProg_spec (k₀ := OptConvK.kIn) (k₁ := OptConvK.kOut)
      (body := fun _ => prog) OptConvK.kTmp OptConvK.kOut (by decide) _root_.id sl s2
    have hws2 : storeWorkSpace OptConvK.kIn OptConvK.kOut s2 = B := by rw [hws]; simp [hlen]
    have hl : (s2.stk OptConvK.kTmp).length = B := by simp [s2, hlen]
    simp only [or_true, ↓reduceIte, add_zero, hws2, hl] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  have hsEnd : sEnd = haltStore OptConvK.kOut (none, false, false) ((encodeNatList L).map (Equiv.refl (Option Bool))) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  simp only [id_eq]; rw [hs0, ← hsEnd]
  exact (r0.seq (rL.seq rOut)).mono (by omega) (by simp) (by simp)

@[reducible] private def optRevToNlΓ : RevBoolK → Type
  | .kIn => Option Bool
  | .kOut => Bool

/-- Zero-workspace linear-time converter `(encodeNatList L).reverse ↦ natListEnc L`! -/
private noncomputable def tmOptionEncRevToNatList :
    TM2Spec (fun L => (encodeNatList L).reverse) natListEnc _root_.id := by
  let stepAct : Action optRevToNlΓ (Option (Option Bool)) :=
    .branch (fun v => (v.getD none).isSome)
      (.push RevBoolK.kOut (fun v => (v.getD none).getD false)
        (.push RevBoolK.kOut (fun _ => false)
          (.pop RevBoolK.kIn (fun _ o => o) .done)))
      (.push RevBoolK.kOut (fun _ => false)
        (.push RevBoolK.kOut (fun _ => true)
          (.pop RevBoolK.kIn (fun _ o => o) .done)))
  let prog : Prog Unit optRevToNlΓ (Option (Option Bool)) :=
    .seq (.act (.pop RevBoolK.kIn (fun _ o => o) .done))
      (.loop (fun v => v.isSome) (.act stepAct))
  refine TM2Spec.of_stackProg
    (K := RevBoolK) (Γ := optRevToNlΓ) (σ := Option (Option Bool)) (P := Unit)
    (fun L => (encodeNatList L).reverse) natListEnc _root_.id
    .kIn .kOut none (Equiv.refl (Option Bool)) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨by decide, ⟨by decide, trivial⟩⟩, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩)
    (fun _ => ⟨⟨by decide, trivial⟩, ⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩⟩)
    (fun L => 2 * gapStreamBits L + 4) 0 (fun _ => 0)
    (fun L => ?_)
  have hws0 : ∀ st : Store optRevToNlΓ (Option (Option Bool)), storeWorkSpace RevBoolK.kIn RevBoolK.kOut st = 0 := by
    intro st; unfold storeWorkSpace
    have hf : (Finset.univ.filter (fun k : RevBoolK => k ≠ RevBoolK.kIn ∧ k ≠ RevBoolK.kOut)) = ∅ := by
      ext k; cases k <;> simp
    rw [hf, Finset.sum_empty]
  have hloop : ∀ (os : List (Option Bool)) (acc : List Bool),
      RunsWithin RevBoolK.kIn RevBoolK.kOut (fun _ => prog) (.loop (fun v => v.isSome) (.act stepAct))
        ⟨os.head?, fun k => match k with | .kIn => os.tail | .kOut => acc⟩
        (2 * os.length + 1) 0 0
        ⟨none, fun k => match k with | .kIn => [] | .kOut => optToDouble os.reverse ++ acc⟩ := by
    intro os
    induction os with
    | nil =>
      intro acc
      simpa [optToDouble] using
        (RunsWithin.loop_false (k₀ := RevBoolK.kIn) (k₁ := RevBoolK.kOut)
          (body := fun _ => prog) (f := fun v => v.isSome) (p := .act stepAct) rfl).mono
          le_rfl le_rfl (by rw [hws0])
    | cons o rest ih =>
      intro acc
      cases o with
      | none =>
        let stA : Store optRevToNlΓ (Option (Option Bool)) :=
          ⟨some none, fun k => match k with | .kIn => rest | .kOut => acc⟩
        let stB : Store optRevToNlΓ (Option (Option Bool)) :=
          ⟨rest.head?, fun k => match k with | .kIn => rest.tail | .kOut => true :: false :: acc⟩
        have hrun : stepAct.run stA = stB := by
          dsimp only [stepAct, Action.run, stA, stB]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin RevBoolK.kIn RevBoolK.kOut (fun _ => prog) (.act stepAct) stA 1 0 0 stB := by
          rw [← hrun]; exact RunsWithin.act_le _ stA (by rw [hws0]) (by rw [hws0])
        have rRest := ih (true :: false :: acc)
        have happ : optToDouble rest.reverse ++ (true :: false :: acc) =
            optToDouble (none :: rest).reverse ++ acc := by
          simp [List.reverse_cons, optToDouble_append, optToDouble, List.append_assoc]
        rw [happ] at rRest
        simpa [stA] using (RunsWithin.loop_true (f := fun v => v.isSome) rfl r1 rRest).mono
          (by simp; omega) (by simp) (by simp)
      | some b =>
        let stA : Store optRevToNlΓ (Option (Option Bool)) :=
          ⟨some (some b), fun k => match k with | .kIn => rest | .kOut => acc⟩
        let stB : Store optRevToNlΓ (Option (Option Bool)) :=
          ⟨rest.head?, fun k => match k with | .kIn => rest.tail | .kOut => false :: b :: acc⟩
        have hrun : stepAct.run stA = stB := by
          dsimp only [stepAct, Action.run, stA, stB]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin RevBoolK.kIn RevBoolK.kOut (fun _ => prog) (.act stepAct) stA 1 0 0 stB := by
          rw [← hrun]; exact RunsWithin.act_le _ stA (by rw [hws0]) (by rw [hws0])
        have rRest := ih (false :: b :: acc)
        have happ : optToDouble rest.reverse ++ (false :: b :: acc) =
            optToDouble (some b :: rest).reverse ++ acc := by
          simp [List.reverse_cons, optToDouble_append, optToDouble, List.append_assoc]
        rw [happ] at rRest
        simpa [stA] using (RunsWithin.loop_true (f := fun v => v.isSome) rfl r1 rRest).mono
          (by simp; omega) (by simp) (by simp)
  let s0 : Store optRevToNlΓ (Option (Option Bool)) :=
    ⟨none, fun k => match k with | .kIn => (encodeNatList L).reverse | .kOut => []⟩
  have hs0 : initStore RevBoolK.kIn (none : Option (Option Bool))
      (((encodeNatList L).reverse).map (Equiv.refl (Option Bool))) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  let s1 : Store optRevToNlΓ (Option (Option Bool)) :=
    ⟨(encodeNatList L).reverse.head?, fun k => match k with | .kIn => (encodeNatList L).reverse.tail | .kOut => []⟩
  have hrun0 : (Action.pop (Γ := optRevToNlΓ) (σ := Option (Option Bool)) RevBoolK.kIn (fun _ o => o) .done).run s0 = s1 := by
    dsimp only [Action.run, s0, s1]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [Function.update]
  have r0 : RunsWithin RevBoolK.kIn RevBoolK.kOut (fun _ => prog)
      (.act (.pop RevBoolK.kIn (fun _ o => o) .done)) s0 1 0 0 s1 := by
    rw [← hrun0]; exact RunsWithin.act_le _ s0 (by rw [hws0]) (by rw [hws0])
  have rL := hloop (encodeNatList L).reverse []
  have hlen : (encodeNatList L).reverse.length = gapStreamBits L := by
    rw [List.length_reverse, encodeNatList_length_eq_gapStreamBits]
  have hsEnd : (⟨none, fun k => match k with | .kIn => [] | .kOut => optToDouble (encodeNatList L).reverse.reverse ++ []⟩ :
      Store optRevToNlΓ (Option (Option Bool))) =
      haltStore RevBoolK.kOut (none : Option (Option Bool)) ((natListEnc L).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [List.reverse_reverse, optToDouble_encodeNatList]
  simp only [id_eq]; rw [hs0, ← hsEnd]
  exact (r0.seq rL).mono (by rw [hlen]; omega) (by simp) (by simp)

/-- **Boolean-Encoded Amortized Gap Decoder (`tmGapDecodeBool`):**
Decodes `natListEnc L` to `natListEnc (gapDecode L)` in amortized `O(gapStreamBits (gapDecode L) + 1)`
time and space! -/
noncomputable def tmGapDecodeBool : TM2Spec natListEnc natListEnc gapDecode :=
  TM2Spec.comp (f := gapDecode) (g := _root_.id)
    (TM2Spec.comp (f := _root_.id) (g := gapDecode) tmNatListToOptionEnc tmGapDecodeRev)
    tmOptionEncRevToNatList

private lemma gapStreamBits_le_gapDecode (L : List ℕ) :
    gapStreamBits L ≤ gapStreamBits (gapDecode L) := by
  have haux : ∀ (gs : List ℕ) (p : ℕ),
      gapStreamBits gs ≤ gapStreamBits (gapDecodeAux p gs) := by
    intro gs
    induction gs with
    | nil => intro _; simp [gapDecodeAux, gapStreamBits_nil]
    | cons g rest ih =>
      intro p
      simp only [gapDecodeAux, gapStreamBits_cons]
      have h1 := scNatEnc_length_mono (Nat.le_add_left g p)
      have h2 := ih (p + g)
      omega
  cases L with
  | nil => simp [gapDecode, gapStreamBits_nil]
  | cons p₀ gs =>
    simp only [gapDecode, gapStreamBits_cons]
    have h := haux gs p₀
    omega

theorem tmGapDecodeBool_timeOf_le (L : List ℕ) :
    tmGapDecodeBool.timeOf L ≤ 350 * (gapStreamBits (gapDecode L) + 1) := by
  have h1 : gapStreamBits L ≤ gapStreamBits (gapDecode L) := gapStreamBits_le_gapDecode L
  have hlen1 := natListEnc_length_eq L
  have hlen2 := encodeNatList_length_eq_gapStreamBits L
  have hlen3 := encodeNatList_length_eq_gapStreamBits (gapDecode L)
  have hlen4 := natListEnc_length_eq (gapDecode L)
  have hInner : (TM2Spec.comp (f := _root_.id) (g := gapDecode) tmNatListToOptionEnc tmGapDecodeRev).timeOf L ≤
      160 * gapStreamBits (gapDecode L) + 100 := by
    rw [tm2Spec_comp_timeOf]; simp only [id_eq, List.length_reverse]
    have ht1 : tmNatListToOptionEnc.timeOf L = 4 * gapStreamBits L + 10 := rfl
    have ht2 : tmGapDecodeRev.timeOf L = 66 * gapStreamBits (gapDecode L) + 22 := rfl
    rw [ht1, ht2, hlen1, hlen2, hlen3]; omega
  dsimp only [tmGapDecodeBool]
  rw [tm2Spec_comp_timeOf]; simp only [id_eq, List.length_reverse]
  have ht3 : tmOptionEncRevToNatList.timeOf (gapDecode L) = 2 * gapStreamBits (gapDecode L) + 6 := rfl
  rw [ht3, hlen1, hlen3, hlen4]; omega

theorem tmGapDecodeBool_spaceOf_le (L : List ℕ) :
    tmGapDecodeBool.spaceOf L ≤ 32 * (gapStreamBits (gapDecode L) + 1) := by
  have h1 : gapStreamBits L ≤ gapStreamBits (gapDecode L) := gapStreamBits_le_gapDecode L
  have hlen1 := natListEnc_length_eq L
  have hlen2 := encodeNatList_length_eq_gapStreamBits L
  have hlen3 := encodeNatList_length_eq_gapStreamBits (gapDecode L)
  have hlen4 := natListEnc_length_eq (gapDecode L)
  have hfold : ∀ (m : ℕ) (xs : List ℕ),
      xs.foldl (fun a x => max a (scNatEnc x).length) m ≤ m + gapStreamBits xs := by
    intro m xs
    induction xs generalizing m with
    | nil => simp [gapStreamBits_nil]
    | cons x xs ih =>
      simp only [List.foldl_cons, gapStreamBits_cons]
      have h := ih (max m (scNatEnc x).length); omega
  have hmax : maxListBitLen (gapDecode L) ≤ gapStreamBits (gapDecode L) := by
    have := hfold 0 (gapDecode L); simpa [maxListBitLen] using this
  have hs1 : tmNatListToOptionEnc.spaceOf L ≤ 4 * gapStreamBits (gapDecode L) + 1 := by
    change gapStreamBits L + 0 + 1 + (natListEnc L).length + (encodeNatList L).length ≤ _
    rw [hlen1, hlen2]; omega
  have hs2 : tmGapDecodeRev.spaceOf L ≤ 5 * gapStreamBits (gapDecode L) + 1 := by
    change 3 * maxListBitLen (gapDecode L) + 0 + 1 + (encodeNatList L).length +
      (encodeNatList (gapDecode L)).reverse.length ≤ _
    rw [List.length_reverse, hlen2, hlen3]; omega
  have hsInner : (TM2Spec.comp (f := _root_.id) (g := gapDecode) tmNatListToOptionEnc tmGapDecodeRev).spaceOf L ≤
      17 * gapStreamBits (gapDecode L) + 4 := by
    have hc := tm2Spec_comp_spaceOf_le (f := _root_.id) (g := gapDecode) tmNatListToOptionEnc tmGapDecodeRev L
    simp only [id_eq, List.length_reverse] at hc
    rw [hlen1, hlen2, hlen3] at hc; omega
  have hs3 : tmOptionEncRevToNatList.spaceOf (gapDecode L) ≤ 3 * gapStreamBits (gapDecode L) + 1 := by
    change 0 + 0 + 1 + (encodeNatList (gapDecode L)).reverse.length + (natListEnc (gapDecode L)).length ≤ _
    rw [List.length_reverse, hlen3, hlen4]; omega
  dsimp only [tmGapDecodeBool]
  have hc := tm2Spec_comp_spaceOf_le (f := gapDecode) (g := _root_.id)
    (TM2Spec.comp (f := _root_.id) (g := gapDecode) tmNatListToOptionEnc tmGapDecodeRev)
    tmOptionEncRevToNatList L
  simp only [id_eq, List.length_reverse] at hc
  rw [hlen1, hlen3, hlen4] at hc; omega

/-! #### Linear-Time Lockstep Slicer (`tmSliceByBits`) & Amortized Range Scanner (`tmScanRangeGaps`) -/

private inductive SliceK | kIn | kA | kB | kPref | kTail | kOut deriving DecidableEq

private instance : Fintype SliceK where
  elems := {.kIn, .kA, .kB, .kPref, .kTail, .kOut}
  complete x := by cases x <;> simp

/-- Register `(opt, flag1, flag2, flag3)` for `tmSliceByBits`. -/
private abbrev Sliceσ := Option Bool × Bool × Bool × Bool

private def slInit : Sliceσ := (none, false, false, false)

private def slSlot : Slot Sliceσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma slWorkSpace (v : Sliceσ) (sIn sA sB sP sT sOut : List Bool) :
    storeWorkSpace SliceK.kIn SliceK.kOut
      (⟨v, fun k => match k with
        | .kIn => sIn | .kA => sA | .kB => sB | .kPref => sP | .kTail => sT | .kOut => sOut⟩ :
        Store (fun _ : SliceK => Bool) Sliceσ) =
    sA.length + sB.length + sP.length + sT.length := by
  have hf : (Finset.univ.filter (fun k : SliceK => k ≠ SliceK.kIn ∧ k ≠ SliceK.kOut)) =
      {.kA, .kB, .kPref, .kTail} := by ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only; omega

private lemma listBitEnc_bool_length (bs : List Bool) :
    (listBitEnc boolBitEnc bs).length = 4 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [listBitEnc, boolBitEnc, doubleBits, ih]; omega

private lemma gapStreamBits_slicePhase2_le : ∀ (bβ : List Bool) (gs : List ℕ),
    gapStreamBits (slicePhase2 bβ gs) ≤ gapStreamBits gs
  | [], _ => by simp [slicePhase2, gapStreamBits_nil]
  | false :: _, _ => by simp [slicePhase2, gapStreamBits_nil]
  | true :: _, [] => by simp [slicePhase2, gapStreamBits_nil]
  | true :: bβ, g :: gs => by
    simp only [slicePhase2, gapStreamBits_cons]
    have ih := gapStreamBits_slicePhase2_le bβ gs
    omega

private lemma gapStreamBits_sliceByBitsAux_le :
    ∀ (prefRev : List ℕ) (bα bβ : List Bool) (gs : List ℕ),
      gapStreamBits (sliceByBitsAux prefRev bα bβ gs).1 +
        gapStreamBits (sliceByBitsAux prefRev bα bβ gs).2 ≤
      gapStreamBits prefRev + gapStreamBits gs
  | prefRev, true :: bα, true :: bβ, g :: gs => by
    simp only [sliceByBitsAux]
    have ih := gapStreamBits_sliceByBitsAux_le (g :: prefRev) bα bβ gs
    rw [gapStreamBits_cons] at ih ⊢; omega
  | prefRev, [], true :: bβ, g :: gs => by
    simp only [sliceByBitsAux]
    have hrev : gapStreamBits (g :: prefRev).reverse = gapStreamBits (g :: prefRev) := by
      simp [gapStreamBits, List.map_reverse, List.sum_reverse]; omega
    have h2 := gapStreamBits_slicePhase2_le bβ gs
    rw [hrev, gapStreamBits_cons, gapStreamBits_cons]; omega
  | prefRev, false :: bα, true :: bβ, g :: gs => by
    simp only [sliceByBitsAux]
    have hrev : gapStreamBits (g :: prefRev).reverse = gapStreamBits (g :: prefRev) := by
      simp [gapStreamBits, List.map_reverse, List.sum_reverse]; omega
    have h2 := gapStreamBits_slicePhase2_le bβ gs
    rw [hrev, gapStreamBits_cons, gapStreamBits_cons]; omega
  | _, _, [], _ => by simp [sliceByBitsAux, gapStreamBits_nil]
  | _, _, false :: _, _ => by simp [sliceByBitsAux, gapStreamBits_nil]
  | _, [], true :: _, [] => by simp [sliceByBitsAux, gapStreamBits_nil]
  | _, false :: _, true :: _, [] => by simp [sliceByBitsAux, gapStreamBits_nil]
  | _, true :: _, true :: _, [] => by simp [sliceByBitsAux, gapStreamBits_nil]

/-- **Linear-Time Lockstep Gap-Stream Slicer (`tmSliceByBits`):**
Given `(bα, (bβ, gs))`, computes `sliceByBitsAux [] bα bβ gs` in ONE linear pass! -/
private noncomputable def tmSliceByBits :
    TM2Spec (pairBitEnc (listBitEnc boolBitEnc) (pairBitEnc (listBitEnc boolBitEnc) natListEnc))
      (pairBitEnc natListEnc natListEnc)
      (fun p => sliceByBitsAux [] p.1 p.2.1 p.2.2) := by
  -- Helper 1: decode `doubleBits l ++ [true, false] ++ rest` from `kIn` reversed onto `kPref`
  let decAct : Action (fun _ : SliceK => Bool) Sliceσ :=
    .pop SliceK.kIn (fun v o => (v.1, o.getD true, v.2.2))
      (.pop SliceK.kIn (fun v o => (o, v.2))
        (.branch (fun v => v.2.1)
          (.load (fun _ => slInit) .done)
          (.push SliceK.kPref (fun v => v.1.getD false)
            (.load (fun _ => (none, true, false, false)) .done))))
  let decProg : Prog Unit (fun _ : SliceK => Bool) Sliceσ :=
    .seq (.act (.load (fun _ => (none, true, false, false)) .done))
         (.loop (fun v => v.2.1) (.act decAct))
  -- Helper 2: copy one doubled block `doubleBits l ++ [true, false]` from `kIn` reversed onto `dst`
  let copyBlkProg (dst : SliceK) : Prog Unit (fun _ : SliceK => Bool) Sliceσ :=
    .seq (.act (.load (fun v => (none, true, v.2.2)) .done))
      (.loop (fun v => v.2.1)
        (.act (.pop SliceK.kIn (fun v o => (v.1, o.getD true, v.2.2))
          (.pop SliceK.kIn (fun v o => (o, v.2))
            (.push dst (fun v => v.2.1)
              (.push dst (fun v => v.1.getD false)
                (.load (fun v => (none, !v.2.1, v.2.2)) .done)))))))
  -- Phase 1 step: pop 4 bits from kB -> vB, pop 4 bits from kA -> vA, peek kIn -> hasG
  -- Register layout during Phase 1: (none, cont, vA, found)
  let popPhase1 : Action (fun _ : SliceK => Bool) Sliceσ :=
    .pop SliceK.kB (fun v _ => v)
      (.pop SliceK.kB (fun v o => (o, v.2))
        (.pop SliceK.kB (fun v _ => v)
          (.pop SliceK.kB (fun v _ => v)
            (.pop SliceK.kA (fun v _ => v)
              (.pop SliceK.kA (fun v o => (v.1, v.2.1, o.getD false, v.2.2.2))
                (.pop SliceK.kA (fun v _ => v)
                  (.pop SliceK.kA (fun v _ => v)
                    (.peek SliceK.kIn (fun v o =>
                      (none, v.1.getD false && o.isSome, v.2.2.1, false)) .done))))))))
  let phase1Body : Prog Unit (fun _ : SliceK => Bool) Sliceσ :=
    .seq (.act popPhase1)
      (.cond (fun v => v.2.1)
        (.seq (copyBlkProg SliceK.kPref)
          (.act (.load (fun v => (none, v.2.2.1, false, !v.2.2.1)) .done)))
        (.act (.load (fun _ => slInit) .done)))
  -- Phase 2 step: pop 4 bits from kB -> vB, peek kIn -> hasG
  let popPhase2 : Action (fun _ : SliceK => Bool) Sliceσ :=
    .pop SliceK.kB (fun v _ => v)
      (.pop SliceK.kB (fun v o => (o, v.2))
        (.pop SliceK.kB (fun v _ => v)
          (.pop SliceK.kB (fun v _ => v)
            (.peek SliceK.kIn (fun v o =>
              (none, v.1.getD false && o.isSome, false, true)) .done))))
  let phase2Body : Prog Unit (fun _ : SliceK => Bool) Sliceσ :=
    .seq (.act popPhase2)
      (.cond (fun v => v.2.1)
        (.seq (copyBlkProg SliceK.kTail) (.act (.load (fun _ => (none, true, false, true)) .done)))
        (.act .done))
  let prog : Prog Unit (fun _ : SliceK => Bool) Sliceσ :=
    .seq decProg
    (.seq (transferMapStackProg SliceK.kPref SliceK.kA _root_.id slSlot)
    (.seq decProg
    (.seq (transferMapStackProg SliceK.kPref SliceK.kB _root_.id slSlot)
    (.seq (.act (.load (fun _ => (none, true, false, false)) .done))
    (.seq (.loop (fun v => v.2.1) phase1Body)
    (.seq (.cond (fun v => v.2.2.2)
            (.seq (.act (.load (fun _ => (none, true, false, true)) .done))
                  (.loop (fun v => v.2.1) phase2Body))
            (clearStackProg SliceK.kPref slSlot))
    (.seq (.act (.load (fun _ => slInit) .done))
    (.seq (clearStackProg SliceK.kA slSlot)
    (.seq (clearStackProg SliceK.kB slSlot)
    (.seq (clearStackProg SliceK.kIn slSlot)
    (.seq (transferMapStackProg SliceK.kTail SliceK.kOut _root_.id slSlot)
    (.seq (.act (.push SliceK.kOut (fun _ => false) (.push SliceK.kOut (fun _ => true) .done)))
          (doublePrependProg SliceK.kPref SliceK.kOut rfl rfl slSlot)))))))))))))
  have hcopy_noPush : ∀ dst : SliceK, dst ≠ .kIn → (copyBlkProg dst).noPush .kIn := fun dst hne =>
    ⟨trivial, ⟨hne, ⟨hne, trivial⟩⟩⟩
  have hcopy_noPop : ∀ dst : SliceK, (copyBlkProg dst).noPop .kOut := fun _ =>
    ⟨trivial, ⟨by decide, ⟨by decide, trivial⟩⟩⟩
  refine TM2Spec.of_stackProg
    (K := SliceK) (Γ := fun _ => Bool) (σ := Sliceσ) (P := Unit)
    (pairBitEnc (listBitEnc boolBitEnc) (pairBitEnc (listBitEnc boolBitEnc) natListEnc))
    (pairBitEnc natListEnc natListEnc)
    (fun p => sliceByBitsAux [] p.1 p.2.1 p.2.2)
    .kIn .kOut slInit (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => ⟨⟨trivial, ⟨trivial, ⟨by decide, trivial⟩⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨⟨trivial, ⟨trivial, ⟨by decide, trivial⟩⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨⟨trivial, ⟨⟨hcopy_noPush .kPref (by decide), trivial⟩, trivial⟩⟩,
      ⟨⟨⟨trivial, ⟨trivial, ⟨⟨hcopy_noPush .kTail (by decide), trivial⟩, trivial⟩⟩⟩,
        clearStackProg_noPush (P := Unit) SliceK.kPref SliceK.kIn slSlot⟩,
      ⟨trivial,
      ⟨clearStackProg_noPush (P := Unit) SliceK.kA SliceK.kIn slSlot,
      ⟨clearStackProg_noPush (P := Unit) SliceK.kB SliceK.kIn slSlot,
      ⟨clearStackProg_noPush (P := Unit) SliceK.kIn SliceK.kIn slSlot,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨⟨by decide, ⟨by decide, trivial⟩⟩,
       doublePrependProg_noPush SliceK.kPref SliceK.kOut SliceK.kIn (by decide) rfl rfl slSlot⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ => ⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨⟨⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩⟩⟩⟩⟩,
        ⟨⟨hcopy_noPop .kPref, trivial⟩, trivial⟩⟩,
      ⟨⟨⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩, ⟨⟨hcopy_noPop .kTail, trivial⟩, trivial⟩⟩⟩,
        clearStackProg_noPop (P := Unit) SliceK.kPref SliceK.kOut (by decide) slSlot⟩,
      ⟨trivial,
      ⟨clearStackProg_noPop (P := Unit) SliceK.kA SliceK.kOut (by decide) slSlot,
      ⟨clearStackProg_noPop (P := Unit) SliceK.kB SliceK.kOut (by decide) slSlot,
      ⟨clearStackProg_noPop (P := Unit) SliceK.kIn SliceK.kOut (by decide) slSlot,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial, doublePrependProg_noPop SliceK.kPref SliceK.kOut SliceK.kOut (by decide) rfl rfl slSlot⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun p => 40 * p.1.length + 40 * p.2.1.length + 36 * gapStreamBits p.2.2 + 100)
    0
    (fun p => 4 * p.1.length + 4 * p.2.1.length + 4 * gapStreamBits p.2.2 + 4)
    (fun p => ?_)
  rcases p with ⟨bα, bβ, gs⟩
  set B : ℕ := 4 * bα.length + 4 * bβ.length + 4 * gapStreamBits gs + 4
  -- Helper spec 1: `decProg`
  have hdec : ∀ (v : Sliceσ) (l rest sA sB sT : List Bool),
      sA.length + sB.length + l.length + sT.length ≤ B →
      RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) decProg
        ⟨v, fun k => match k with
          | .kIn => doubleBits l ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => [] | .kTail => sT | .kOut => []⟩
        (2 * l.length + 4) 0 B
        ⟨slInit, fun k => match k with
          | .kIn => rest | .kA => sA | .kB => sB | .kPref => l.reverse | .kTail => sT | .kOut => []⟩ := by
    intro v l rest sA sB sT hBl
    have hloop : ∀ (xs acc : List Bool),
        sA.length + sB.length + (xs.length + acc.length) + sT.length ≤ B →
        RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun u => u.2.1) (.act decAct))
          ⟨(none, true, false, false), fun k => match k with
            | .kIn => doubleBits xs ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => acc | .kTail => sT | .kOut => []⟩
          (2 * xs.length + 3) 0 B
          ⟨slInit, fun k => match k with
            | .kIn => rest | .kA => sA | .kB => sB | .kPref => xs.reverse ++ acc | .kTail => sT | .kOut => []⟩ := by
      intro xs
      induction xs with
      | nil =>
        intro acc hle
        let stA : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, true, false, false), fun k => match k with
            | .kIn => [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => acc | .kTail => sT | .kOut => []⟩
        let stB : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨slInit, fun k => match k with
            | .kIn => rest | .kA => sA | .kB => sB | .kPref => acc | .kTail => sT | .kOut => []⟩
        have hrun : decAct.run stA = stB := by
          dsimp only [decAct, Action.run, stA, stB, slInit]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act decAct) stA 1 0 B stB := by
          rw [← hrun]; exact RunsWithin.act_le _ stA (by rw [slWorkSpace]; simp at hle ⊢; omega) (by rw [hrun, slWorkSpace]; simp at hle ⊢; omega)
        have r2 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun u => u.2.1) (.act decAct)) stB 1 0 B stB :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [slWorkSpace]; simp at hle ⊢; omega)
        simpa [doubleBits, stA, stB] using (RunsWithin.loop_true (f := fun u => u.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)
      | cons b bs ih =>
        intro acc hle
        let stA : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, true, false, false), fun k => match k with
            | .kIn => false :: b :: (doubleBits bs ++ [true, false] ++ rest) | .kA => sA | .kB => sB | .kPref => acc | .kTail => sT | .kOut => []⟩
        let stB : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, true, false, false), fun k => match k with
            | .kIn => doubleBits bs ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => b :: acc | .kTail => sT | .kOut => []⟩
        have hrun : decAct.run stA = stB := by
          dsimp only [decAct, Action.run, stA, stB]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act decAct) stA 1 0 B stB := by
          rw [← hrun]; exact RunsWithin.act_le _ stA (by rw [slWorkSpace]; simp at hle ⊢; omega) (by rw [hrun, slWorkSpace]; simp at hle ⊢; omega)
        have rRest := ih (b :: acc) (by simp at hle ⊢; omega)
        have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by simp
        rw [happ] at rRest
        simpa [doubleBits, List.cons_append, stA] using (RunsWithin.loop_true (f := fun u => u.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
    let s0 : Store (fun _ : SliceK => Bool) Sliceσ :=
      ⟨v, fun k => match k with | .kIn => doubleBits l ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => [] | .kTail => sT | .kOut => []⟩
    let s1 : Store (fun _ : SliceK => Bool) Sliceσ :=
      ⟨(none, true, false, false), fun k => match k with | .kIn => doubleBits l ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => [] | .kTail => sT | .kOut => []⟩
    have r0 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act (.load (fun _ => (none, true, false, false)) .done)) s0 1 0 B s1 :=
      RunsWithin.act_le _ s0 (by rw [slWorkSpace]; simp; omega) (by dsimp only [Action.run, s0]; rw [slWorkSpace]; simp; omega)
    have rL := hloop l [] (by simp; omega)
    exact (r0.seq (by simpa [s1] using rL)).mono (by omega) (by simp) (by simp)
  -- Helper spec 2: `copyBlkProg .kPref` and `copyBlkProg .kTail`
  have hcopyPref : ∀ (f2 f3 : Bool) (l rest sA sB sP sT : List Bool),
      sA.length + sB.length + (sP.length + 2 * l.length + 2) + sT.length ≤ B →
      RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (copyBlkProg SliceK.kPref)
        ⟨(none, true, f2, f3), fun k => match k with
          | .kIn => doubleBits l ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => sP | .kTail => sT | .kOut => []⟩
        (2 * l.length + 4) 0 B
        ⟨(none, false, f2, f3), fun k => match k with
          | .kIn => rest | .kA => sA | .kB => sB | .kPref => (doubleBits l ++ [true, false]).reverse ++ sP | .kTail => sT | .kOut => []⟩ := by
    intro f2 f3 l rest sA sB sP sT hBl
    let cAct : Action (fun _ : SliceK => Bool) Sliceσ :=
      .pop SliceK.kIn (fun v o => (v.1, o.getD true, v.2.2))
        (.pop SliceK.kIn (fun v o => (o, v.2))
          (.push SliceK.kPref (fun v => v.2.1)
            (.push SliceK.kPref (fun v => v.1.getD false)
              (.load (fun v => (none, !v.2.1, v.2.2)) .done))))
    have hloop : ∀ (xs acc : List Bool),
        sA.length + sB.length + (acc.length + 2 * xs.length + 2) + sT.length ≤ B →
        RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun u => u.2.1) (.act cAct))
          ⟨(none, true, f2, f3), fun k => match k with
            | .kIn => doubleBits xs ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => acc | .kTail => sT | .kOut => []⟩
          (2 * xs.length + 3) 0 B
          ⟨(none, false, f2, f3), fun k => match k with
            | .kIn => rest | .kA => sA | .kB => sB | .kPref => (doubleBits xs ++ [true, false]).reverse ++ acc | .kTail => sT | .kOut => []⟩ := by
      intro xs
      induction xs with
      | nil =>
        intro acc hle
        let stA : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, true, f2, f3), fun k => match k with
            | .kIn => [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => acc | .kTail => sT | .kOut => []⟩
        let stB : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, false, f2, f3), fun k => match k with
            | .kIn => rest | .kA => sA | .kB => sB | .kPref => false :: true :: acc | .kTail => sT | .kOut => []⟩
        have hrun : cAct.run stA = stB := by
          dsimp only [cAct, Action.run, stA, stB]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act cAct) stA 1 0 B stB := by
          rw [← hrun]; exact RunsWithin.act_le _ stA (by rw [slWorkSpace]; simp at hle ⊢; omega) (by rw [hrun, slWorkSpace]; simp at hle ⊢; omega)
        have r2 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun u => u.2.1) (.act cAct)) stB 1 0 B stB :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [slWorkSpace]; simp at hle ⊢; omega)
        simpa [doubleBits, stA, stB] using (RunsWithin.loop_true (f := fun u => u.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)
      | cons b bs ih =>
        intro acc hle
        let stA : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, true, f2, f3), fun k => match k with
            | .kIn => false :: b :: (doubleBits bs ++ [true, false] ++ rest) | .kA => sA | .kB => sB | .kPref => acc | .kTail => sT | .kOut => []⟩
        let stB : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, true, f2, f3), fun k => match k with
            | .kIn => doubleBits bs ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => b :: false :: acc | .kTail => sT | .kOut => []⟩
        have hrun : cAct.run stA = stB := by
          dsimp only [cAct, Action.run, stA, stB]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act cAct) stA 1 0 B stB := by
          rw [← hrun]; exact RunsWithin.act_le _ stA (by rw [slWorkSpace]; simp at hle ⊢; omega) (by rw [hrun, slWorkSpace]; simp at hle ⊢; omega)
        have rRest := ih (b :: false :: acc) (by simp at hle ⊢; omega)
        have happ : (doubleBits bs ++ [true, false]).reverse ++ (b :: false :: acc) =
            (doubleBits (b :: bs) ++ [true, false]).reverse ++ acc := by
          simp [doubleBits, List.reverse_append, List.append_assoc]
        rw [happ] at rRest
        simpa [doubleBits, List.cons_append, stA] using (RunsWithin.loop_true (f := fun u => u.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
    let st0 : Store (fun _ : SliceK => Bool) Sliceσ :=
      ⟨(none, true, f2, f3), fun k => match k with | .kIn => doubleBits l ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => sP | .kTail => sT | .kOut => []⟩
    have r0 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act (.load (fun v => (none, true, v.2.2)) .done)) st0 1 0 B st0 :=
      RunsWithin.act_le _ st0 (by rw [slWorkSpace]; omega) (by dsimp only [Action.run, st0]; rw [slWorkSpace]; omega)
    exact (r0.seq (hloop l sP hBl)).mono (by omega) (by simp) (by simp)
  have hcopyTail : ∀ (f2 f3 : Bool) (l rest sA sB sP sT : List Bool),
      sA.length + sB.length + sP.length + (sT.length + 2 * l.length + 2) ≤ B →
      RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (copyBlkProg SliceK.kTail)
        ⟨(none, true, f2, f3), fun k => match k with
          | .kIn => doubleBits l ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => sP | .kTail => sT | .kOut => []⟩
        (2 * l.length + 4) 0 B
        ⟨(none, false, f2, f3), fun k => match k with
          | .kIn => rest | .kA => sA | .kB => sB | .kPref => sP | .kTail => (doubleBits l ++ [true, false]).reverse ++ sT | .kOut => []⟩ := by
    intro f2 f3 l rest sA sB sP sT hBl
    let cAct : Action (fun _ : SliceK => Bool) Sliceσ :=
      .pop SliceK.kIn (fun v o => (v.1, o.getD true, v.2.2))
        (.pop SliceK.kIn (fun v o => (o, v.2))
          (.push SliceK.kTail (fun v => v.2.1)
            (.push SliceK.kTail (fun v => v.1.getD false)
              (.load (fun v => (none, !v.2.1, v.2.2)) .done))))
    have hloop : ∀ (xs acc : List Bool),
        sA.length + sB.length + sP.length + (acc.length + 2 * xs.length + 2) ≤ B →
        RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun u => u.2.1) (.act cAct))
          ⟨(none, true, f2, f3), fun k => match k with
            | .kIn => doubleBits xs ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => sP | .kTail => acc | .kOut => []⟩
          (2 * xs.length + 3) 0 B
          ⟨(none, false, f2, f3), fun k => match k with
            | .kIn => rest | .kA => sA | .kB => sB | .kPref => sP | .kTail => (doubleBits xs ++ [true, false]).reverse ++ acc | .kOut => []⟩ := by
      intro xs
      induction xs with
      | nil =>
        intro acc hle
        let stA : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, true, f2, f3), fun k => match k with
            | .kIn => [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => sP | .kTail => acc | .kOut => []⟩
        let stB : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, false, f2, f3), fun k => match k with
            | .kIn => rest | .kA => sA | .kB => sB | .kPref => sP | .kTail => false :: true :: acc | .kOut => []⟩
        have hrun : cAct.run stA = stB := by
          dsimp only [cAct, Action.run, stA, stB]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act cAct) stA 1 0 B stB := by
          rw [← hrun]; exact RunsWithin.act_le _ stA (by rw [slWorkSpace]; simp at hle ⊢; omega) (by rw [hrun, slWorkSpace]; simp at hle ⊢; omega)
        have r2 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun u => u.2.1) (.act cAct)) stB 1 0 B stB :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [slWorkSpace]; simp at hle ⊢; omega)
        simpa [doubleBits, stA, stB] using (RunsWithin.loop_true (f := fun u => u.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)
      | cons b bs ih =>
        intro acc hle
        let stA : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, true, f2, f3), fun k => match k with
            | .kIn => false :: b :: (doubleBits bs ++ [true, false] ++ rest) | .kA => sA | .kB => sB | .kPref => sP | .kTail => acc | .kOut => []⟩
        let stB : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, true, f2, f3), fun k => match k with
            | .kIn => doubleBits bs ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => sP | .kTail => b :: false :: acc | .kOut => []⟩
        have hrun : cAct.run stA = stB := by
          dsimp only [cAct, Action.run, stA, stB]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act cAct) stA 1 0 B stB := by
          rw [← hrun]; exact RunsWithin.act_le _ stA (by rw [slWorkSpace]; simp at hle ⊢; omega) (by rw [hrun, slWorkSpace]; simp at hle ⊢; omega)
        have rRest := ih (b :: false :: acc) (by simp at hle ⊢; omega)
        have happ : (doubleBits bs ++ [true, false]).reverse ++ (b :: false :: acc) =
            (doubleBits (b :: bs) ++ [true, false]).reverse ++ acc := by
          simp [doubleBits, List.reverse_append, List.append_assoc]
        rw [happ] at rRest
        simpa [doubleBits, List.cons_append, stA] using (RunsWithin.loop_true (f := fun u => u.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
    let st0 : Store (fun _ : SliceK => Bool) Sliceσ :=
      ⟨(none, true, f2, f3), fun k => match k with | .kIn => doubleBits l ++ [true, false] ++ rest | .kA => sA | .kB => sB | .kPref => sP | .kTail => sT | .kOut => []⟩
    have r0 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act (.load (fun v => (none, true, v.2.2)) .done)) st0 1 0 B st0 :=
      RunsWithin.act_le _ st0 (by rw [slWorkSpace]; omega) (by dsimp only [Action.run, st0]; rw [slWorkSpace]; omega)
    exact (r0.seq (hloop l sT hBl)).mono (by omega) (by simp) (by simp)
  -- Phase 2 induction
  have hphase2 : ∀ (curB : List Bool) (curG : List ℕ) (sA sP sT : List Bool),
      sA.length + 4 * curB.length + sP.length + sT.length + 2 * gapStreamBits curG ≤ B →
      ∃ (remB : List Bool) (remG : List ℕ),
        remB.length ≤ curB.length ∧ gapStreamBits remG ≤ gapStreamBits curG ∧
        RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun v => v.2.1) phase2Body)
          ⟨(none, true, false, true), fun k => match k with
            | .kIn => natListEnc curG | .kA => sA | .kB => listBitEnc boolBitEnc curB | .kPref => sP | .kTail => sT | .kOut => []⟩
          (4 * gapStreamBits curG + 8 * curB.length + 8) 0 B
          ⟨(none, false, false, true), fun k => match k with
            | .kIn => natListEnc remG | .kA => sA | .kB => listBitEnc boolBitEnc remB
            | .kPref => sP | .kTail => (natListEnc (slicePhase2 curB curG)).reverse ++ sT | .kOut => []⟩ := by
    intro curB
    induction curB with
    | nil =>
      intro curG sA sP sT hle
      let st0 : Store (fun _ : SliceK => Bool) Sliceσ :=
        ⟨(none, true, false, true), fun k => match k with
          | .kIn => natListEnc curG | .kA => sA | .kB => [] | .kPref => sP | .kTail => sT | .kOut => []⟩
      let st1 : Store (fun _ : SliceK => Bool) Sliceσ :=
        ⟨(none, false, false, true), fun k => match k with
          | .kIn => natListEnc curG | .kA => sA | .kB => [] | .kPref => sP | .kTail => sT | .kOut => []⟩
      have hrun : popPhase2.run st0 = st1 := by
        dsimp only [popPhase2, Action.run, st0, st1]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      have rP : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act popPhase2) st0 1 0 B st1 := by
        rw [← hrun]; exact RunsWithin.act_le _ st0 (by rw [slWorkSpace]; simp at hle ⊢; omega) (by rw [hrun, slWorkSpace]; simp at hle ⊢; omega)
      have rC : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
          (.cond (fun v => v.2.1)
            (.seq (copyBlkProg SliceK.kTail) (.act (.load (fun _ => (none, true, false, true)) .done)))
            (.act .done)) st1 2 0 B st1 :=
        (RunsWithin.cond_false rfl (RunsWithin.act_le .done st1
          (by rw [slWorkSpace]; simp at hle ⊢; omega)
          (by dsimp only [Action.run]; rw [slWorkSpace]; simp at hle ⊢; omega))).mono le_rfl le_rfl le_rfl
      have rE : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun v => v.2.1) phase2Body) st1 1 0 B st1 :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [slWorkSpace]; simp at hle ⊢; omega)
      refine ⟨[], curG, le_rfl, le_rfl, ?_⟩
      simpa [slicePhase2, natListEnc, listBitEnc, st0, st1] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl (rP.seq rC) rE).mono (by omega) (by simp) (by simp)
    | cons b bs ih =>
      intro curG sA sP sT hle
      cases curG with
      | nil =>
        let st0 : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, true, false, true), fun k => match k with
            | .kIn => [] | .kA => sA | .kB => false :: b :: true :: false :: listBitEnc boolBitEnc bs | .kPref => sP | .kTail => sT | .kOut => []⟩
        let st1 : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, false, false, true), fun k => match k with
            | .kIn => [] | .kA => sA | .kB => listBitEnc boolBitEnc bs | .kPref => sP | .kTail => sT | .kOut => []⟩
        have hrun : popPhase2.run st0 = st1 := by
          dsimp only [popPhase2, Action.run, st0, st1]
          refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have rP : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act popPhase2) st0 1 0 B st1 := by
          rw [← hrun]; exact RunsWithin.act_le _ st0 (by rw [slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega)
            (by rw [hrun, slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega)
        have rC : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
            (.cond (fun v => v.2.1)
              (.seq (copyBlkProg SliceK.kTail) (.act (.load (fun _ => (none, true, false, true)) .done)))
              (.act .done)) st1 2 0 B st1 :=
          (RunsWithin.cond_false rfl (RunsWithin.act_le .done st1
            (by rw [slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega)
            (by dsimp only [Action.run]; rw [slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega))).mono le_rfl le_rfl le_rfl
        have rE : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun v => v.2.1) phase2Body) st1 1 0 B st1 :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega)
        refine ⟨bs, [], by simp, le_rfl, ?_⟩
        have hsp : slicePhase2 (b :: bs) [] = [] := by cases b <;> rfl
        simpa [hsp, natListEnc, listBitEnc, boolBitEnc, doubleBits, st0, st1] using
          (RunsWithin.loop_true (f := fun v => v.2.1) rfl (rP.seq rC) rE).mono (by omega) (by simp) (by simp)
      | cons g gs' =>
        cases b with
        | false =>
          let st0 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨(none, true, false, true), fun k => match k with
              | .kIn => natListEnc (g :: gs') | .kA => sA | .kB => false :: false :: true :: false :: listBitEnc boolBitEnc bs | .kPref => sP | .kTail => sT | .kOut => []⟩
          let st1 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨(none, false, false, true), fun k => match k with
              | .kIn => natListEnc (g :: gs') | .kA => sA | .kB => listBitEnc boolBitEnc bs | .kPref => sP | .kTail => sT | .kOut => []⟩
          have hrun : popPhase2.run st0 = st1 := by
            dsimp only [popPhase2, Action.run, st0, st1]
            refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
            funext k; cases k <;> simp [Function.update]
          have rP : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act popPhase2) st0 1 0 B st1 := by
            rw [← hrun]; exact RunsWithin.act_le _ st0 (by rw [slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega)
              (by rw [hrun, slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega)
          have rC : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
              (.cond (fun v => v.2.1)
                (.seq (copyBlkProg SliceK.kTail) (.act (.load (fun _ => (none, true, false, true)) .done)))
                (.act .done)) st1 2 0 B st1 :=
            (RunsWithin.cond_false rfl (RunsWithin.act_le .done st1
              (by rw [slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega)
              (by dsimp only [Action.run]; rw [slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega))).mono le_rfl le_rfl le_rfl
          have rE : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun v => v.2.1) phase2Body) st1 1 0 B st1 :=
            (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega)
          refine ⟨bs, g :: gs', by simp, le_rfl, ?_⟩
          simpa [slicePhase2, natListEnc, listBitEnc, boolBitEnc, doubleBits, st0, st1] using
            (RunsWithin.loop_true (f := fun v => v.2.1) rfl (rP.seq rC) rE).mono (by omega) (by simp) (by simp)
        | true =>
          have hhead : (natListEnc (g :: gs')).head?.isSome = true := by
            cases h : natListEnc (g :: gs') with
            | nil => exfalso; have h1 : (natListEnc (g :: gs')).length = 0 := by rw [h]; rfl
                     rw [natListEnc_length_eq, gapStreamBits_cons] at h1; omega
            | cons _ _ => rfl
          let st0 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨(none, true, false, true), fun k => match k with
              | .kIn => natListEnc (g :: gs') | .kA => sA | .kB => false :: true :: true :: false :: listBitEnc boolBitEnc bs | .kPref => sP | .kTail => sT | .kOut => []⟩
          let st1 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨(none, true, false, true), fun k => match k with
              | .kIn => natListEnc (g :: gs') | .kA => sA | .kB => listBitEnc boolBitEnc bs | .kPref => sP | .kTail => sT | .kOut => []⟩
          have hrun : popPhase2.run st0 = st1 := by
            dsimp only [popPhase2, Action.run, st0, st1]
            refine (Store.mk.injEq ..).mpr ⟨by simp [hhead], ?_⟩
            funext k; cases k <;> simp [Function.update]
          have rP : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act popPhase2) st0 1 0 B st1 := by
            rw [← hrun]; exact RunsWithin.act_le _ st0 (by rw [slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega)
              (by rw [hrun, slWorkSpace]; simp [listBitEnc_bool_length] at hle ⊢; omega)
          let sT1 := (doubleBits (scNatEnc g) ++ [true, false]).reverse ++ sT
          have hsT1_len : sT1.length = 2 * (scNatEnc g).length + 2 + sT.length := by
            simp [sT1, doubleBits_length]; omega
          let st2 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨(none, false, false, true), fun k => match k with
              | .kIn => natListEnc gs' | .kA => sA | .kB => listBitEnc boolBitEnc bs | .kPref => sP | .kTail => sT1 | .kOut => []⟩
          let st3 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨(none, true, false, true), fun k => match k with
              | .kIn => natListEnc gs' | .kA => sA | .kB => listBitEnc boolBitEnc bs | .kPref => sP | .kTail => sT1 | .kOut => []⟩
          have rCp : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (copyBlkProg SliceK.kTail)
              st1 (2 * (scNatEnc g).length + 4) 0 B st2 := by
            have hr := hcopyTail false true (scNatEnc g) (natListEnc gs') sA (listBitEnc boolBitEnc bs) sP sT
              (by rw [listBitEnc_bool_length]; rw [gapStreamBits_cons] at hle; simp at hle ⊢; omega)
            simpa [st1, st2, sT1, natListEnc, listBitEnc] using hr
          have rLd : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
              (.act (.load (fun _ => (none, true, false, true)) .done)) st2 1 0 B st3 :=
            RunsWithin.act_le _ st2
              (by rw [slWorkSpace, listBitEnc_bool_length, hsT1_len]; rw [gapStreamBits_cons] at hle; simp at hle ⊢; omega)
              (by dsimp only [Action.run, st2]; rw [slWorkSpace, listBitEnc_bool_length, hsT1_len]; rw [gapStreamBits_cons] at hle; simp at hle ⊢; omega)
          have rC := RunsWithin.cond_true (f := fun v => v.2.1) (q := .act .done) rfl (rCp.seq rLd)
          rcases ih gs' sA sP sT1 (by rw [hsT1_len]; rw [gapStreamBits_cons] at hle; simp at hle ⊢; omega) with
            ⟨remB, remG, hrb, hrg, rRest⟩
          have happ : (natListEnc (slicePhase2 bs gs')).reverse ++ sT1 =
              (natListEnc (slicePhase2 (true :: bs) (g :: gs'))).reverse ++ sT := by
            simp [sT1, slicePhase2, natListEnc, listBitEnc, List.reverse_append, List.append_assoc]
          rw [happ] at rRest
          refine ⟨remB, remG, by simp; omega, by rw [gapStreamBits_cons]; omega, ?_⟩
          have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl (rP.seq rC) rRest
          simpa [st0, natListEnc, listBitEnc, boolBitEnc, doubleBits, gapStreamBits_cons] using
            rAll.mono (by simp; omega) (by simp) (by simp)
  -- Phase 1 induction
  have hphase1 : ∀ (curB curA : List Bool) (curG prefRev : List ℕ),
      4 * curA.length + 4 * curB.length + 2 * gapStreamBits prefRev + 2 * gapStreamBits curG ≤ B →
      ∃ (remA remB : List Bool) (remG : List ℕ) (found : Bool) (prefOut : List ℕ),
        remA.length ≤ curA.length ∧ remB.length ≤ curB.length ∧ gapStreamBits remG ≤ gapStreamBits curG ∧
        gapStreamBits prefOut + gapStreamBits remG ≤ gapStreamBits prefRev + gapStreamBits curG ∧
        (if found then (prefOut, slicePhase2 remB remG) = sliceByBitsAux prefRev curA curB curG
         else sliceByBitsAux prefRev curA curB curG = ([], [])) ∧
        RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun v => v.2.1) phase1Body)
          ⟨(none, true, false, false), fun k => match k with
            | .kIn => natListEnc curG | .kA => listBitEnc boolBitEnc curA
            | .kB => listBitEnc boolBitEnc curB | .kPref => (natListEnc prefRev.reverse).reverse | .kTail => [] | .kOut => []⟩
          (4 * (gapStreamBits curG - gapStreamBits remG) + 8 * (curB.length - remB.length) + 8) 0 B
          ⟨(none, false, false, found), fun k => match k with
            | .kIn => natListEnc remG | .kA => listBitEnc boolBitEnc remA
            | .kB => listBitEnc boolBitEnc remB | .kPref => (natListEnc prefOut).reverse | .kTail => [] | .kOut => []⟩ := by
    intro curB
    induction curB with
    | nil =>
      intro curA curG prefRev hle
      have hpreLen : (natListEnc prefRev.reverse).length = 2 * gapStreamBits prefRev := by
        rw [natListEnc_length_eq]; simp [gapStreamBits, List.map_reverse, List.sum_reverse]
      let remA := curA.tail
      let st0 : Store (fun _ : SliceK => Bool) Sliceσ :=
        ⟨(none, true, false, false), fun k => match k with
          | .kIn => natListEnc curG | .kA => listBitEnc boolBitEnc curA
          | .kB => [] | .kPref => (natListEnc prefRev.reverse).reverse | .kTail => [] | .kOut => []⟩
      let st1 : Store (fun _ : SliceK => Bool) Sliceσ :=
        ⟨(none, false, curA.headD false, false), fun k => match k with
          | .kIn => natListEnc curG | .kA => listBitEnc boolBitEnc remA
          | .kB => [] | .kPref => (natListEnc prefRev.reverse).reverse | .kTail => [] | .kOut => []⟩
      let st2 : Store (fun _ : SliceK => Bool) Sliceσ :=
        ⟨slInit, fun k => match k with
          | .kIn => natListEnc curG | .kA => listBitEnc boolBitEnc remA
          | .kB => [] | .kPref => (natListEnc prefRev.reverse).reverse | .kTail => [] | .kOut => []⟩
      have hrun : popPhase1.run st0 = st1 := by
        dsimp only [popPhase1, Action.run, st0, st1]
        cases curA with
        | nil =>
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [remA, listBitEnc, Function.update]
        | cons a as =>
          refine (Store.mk.injEq ..).mpr ⟨by simp [listBitEnc, boolBitEnc, doubleBits], ?_⟩
          funext k; cases k <;> simp [remA, listBitEnc, boolBitEnc, doubleBits, Function.update]
      have hws0 : storeWorkSpace SliceK.kIn SliceK.kOut st0 ≤ B := by
        rw [slWorkSpace, listBitEnc_bool_length]; simp [hpreLen] at hle ⊢; omega
      have hws1 : storeWorkSpace SliceK.kIn SliceK.kOut st1 ≤ B := by
        rw [slWorkSpace, listBitEnc_bool_length]; simp [remA, List.length_tail, hpreLen] at hle ⊢; omega
      have rP : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act popPhase1) st0 1 0 B st1 := by
        rw [← hrun]; exact RunsWithin.act_le _ st0 hws0 (by rw [hrun]; exact hws1)
      have rLd : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act (.load (fun _ => slInit) .done)) st1 1 0 B st2 :=
        RunsWithin.act_le _ st1 hws1 (by dsimp only [Action.run, st1]; exact hws1)
      have rC := RunsWithin.cond_false (f := fun v => v.2.1)
        (p := .seq (copyBlkProg SliceK.kPref) (.act (.load (fun v => (none, v.2.2.1, false, !v.2.2.1)) .done))) rfl rLd
      have rE : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun v => v.2.1) phase1Body) st2 1 0 B st2 :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by exact hws1)
      refine ⟨remA, [], curG, false, prefRev.reverse, by simp [remA, List.length_tail], le_rfl, le_rfl,
        by simp [gapStreamBits, List.map_reverse, List.sum_reverse],
        by cases curA <;> cases curG <;> simp [sliceByBitsAux], ?_⟩
      simpa [st0, st2, slInit, listBitEnc, phase1Body] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl (rP.seq rC) rE).mono (by omega) (by simp) (by simp)
    | cons b bs ih =>
      intro curA curG prefRev hle
      have hpreLen : (natListEnc prefRev.reverse).length = 2 * gapStreamBits prefRev := by
        rw [natListEnc_length_eq]; simp [gapStreamBits, List.map_reverse, List.sum_reverse]
      let remA := curA.tail
      let st0 : Store (fun _ : SliceK => Bool) Sliceσ :=
        ⟨(none, true, false, false), fun k => match k with
          | .kIn => natListEnc curG | .kA => listBitEnc boolBitEnc curA
          | .kB => listBitEnc boolBitEnc (b :: bs) | .kPref => (natListEnc prefRev.reverse).reverse | .kTail => [] | .kOut => []⟩
      cases curG with
      | nil =>
        let st1 : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨(none, false, curA.headD false, false), fun k => match k with
            | .kIn => [] | .kA => listBitEnc boolBitEnc remA
            | .kB => listBitEnc boolBitEnc bs | .kPref => (natListEnc prefRev.reverse).reverse | .kTail => [] | .kOut => []⟩
        let st2 : Store (fun _ : SliceK => Bool) Sliceσ :=
          ⟨slInit, fun k => match k with
            | .kIn => [] | .kA => listBitEnc boolBitEnc remA
            | .kB => listBitEnc boolBitEnc bs | .kPref => (natListEnc prefRev.reverse).reverse | .kTail => [] | .kOut => []⟩
        have hrun : popPhase1.run st0 = st1 := by
          dsimp only [popPhase1, Action.run, st0, st1]
          cases curA with
          | nil =>
            refine (Store.mk.injEq ..).mpr ⟨by simp [natListEnc, listBitEnc, boolBitEnc, doubleBits], ?_⟩
            funext k; cases k <;> simp [remA, natListEnc, listBitEnc, boolBitEnc, doubleBits, Function.update]
          | cons a as =>
            refine (Store.mk.injEq ..).mpr ⟨by simp [natListEnc, listBitEnc, boolBitEnc, doubleBits], ?_⟩
            funext k; cases k <;> simp [remA, natListEnc, listBitEnc, boolBitEnc, doubleBits, Function.update]
        have hws0 : storeWorkSpace SliceK.kIn SliceK.kOut st0 ≤ B := by
          rw [slWorkSpace, listBitEnc_bool_length, listBitEnc_bool_length]; simp [hpreLen] at hle ⊢; omega
        have hws1 : storeWorkSpace SliceK.kIn SliceK.kOut st1 ≤ B := by
          rw [slWorkSpace, listBitEnc_bool_length, listBitEnc_bool_length]; simp [remA, List.length_tail, hpreLen] at hle ⊢; omega
        have rP : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act popPhase1) st0 1 0 B st1 := by
          rw [← hrun]; exact RunsWithin.act_le _ st0 hws0 (by rw [hrun]; exact hws1)
        have rLd : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act (.load (fun _ => slInit) .done)) st1 1 0 B st2 :=
          RunsWithin.act_le _ st1 hws1 (by dsimp only [Action.run, st1]; exact hws1)
        have rC := RunsWithin.cond_false (f := fun v => v.2.1)
          (p := .seq (copyBlkProg SliceK.kPref) (.act (.load (fun v => (none, v.2.2.1, false, !v.2.2.1)) .done))) rfl rLd
        have rE : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun v => v.2.1) phase1Body) st2 1 0 B st2 :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws1
        refine ⟨remA, bs, [], false, prefRev.reverse, by simp [remA, List.length_tail], by simp, le_rfl,
          by simp [gapStreamBits, List.map_reverse, List.sum_reverse],
          by cases curA with | nil => cases b <;> rfl | cons a _ => cases a <;> cases b <;> rfl, ?_⟩
        simpa [st0, st2, slInit, natListEnc, listBitEnc, phase1Body] using
          (RunsWithin.loop_true (f := fun v => v.2.1) rfl (rP.seq rC) rE).mono (by simp) (by simp) (by simp)
      | cons g gs' =>
        cases b with
        | false =>
          let st1 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨(none, false, curA.headD false, false), fun k => match k with
              | .kIn => natListEnc (g :: gs') | .kA => listBitEnc boolBitEnc remA
              | .kB => listBitEnc boolBitEnc bs | .kPref => (natListEnc prefRev.reverse).reverse | .kTail => [] | .kOut => []⟩
          let st2 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨slInit, fun k => match k with
              | .kIn => natListEnc (g :: gs') | .kA => listBitEnc boolBitEnc remA
              | .kB => listBitEnc boolBitEnc bs | .kPref => (natListEnc prefRev.reverse).reverse | .kTail => [] | .kOut => []⟩
          have hrun : popPhase1.run st0 = st1 := by
            dsimp only [popPhase1, Action.run, st0, st1]
            cases curA with
            | nil =>
              refine (Store.mk.injEq ..).mpr ⟨by simp [listBitEnc, boolBitEnc, doubleBits], ?_⟩
              funext k; cases k <;> simp [remA, listBitEnc, boolBitEnc, doubleBits, Function.update]
            | cons a as =>
              refine (Store.mk.injEq ..).mpr ⟨by simp [listBitEnc, boolBitEnc, doubleBits], ?_⟩
              funext k; cases k <;> simp [remA, listBitEnc, boolBitEnc, doubleBits, Function.update]
          have hws0 : storeWorkSpace SliceK.kIn SliceK.kOut st0 ≤ B := by
            rw [slWorkSpace, listBitEnc_bool_length, listBitEnc_bool_length]; simp [hpreLen] at hle ⊢; omega
          have hws1 : storeWorkSpace SliceK.kIn SliceK.kOut st1 ≤ B := by
            rw [slWorkSpace, listBitEnc_bool_length, listBitEnc_bool_length]; simp [remA, List.length_tail, hpreLen] at hle ⊢; omega
          have rP : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act popPhase1) st0 1 0 B st1 := by
            rw [← hrun]; exact RunsWithin.act_le _ st0 hws0 (by rw [hrun]; exact hws1)
          have rLd : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act (.load (fun _ => slInit) .done)) st1 1 0 B st2 :=
            RunsWithin.act_le _ st1 hws1 (by dsimp only [Action.run, st1]; exact hws1)
          have rC := RunsWithin.cond_false (f := fun v => v.2.1)
            (p := .seq (copyBlkProg SliceK.kPref) (.act (.load (fun v => (none, v.2.2.1, false, !v.2.2.1)) .done))) rfl rLd
          have rE : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun v => v.2.1) phase1Body) st2 1 0 B st2 :=
            (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws1
          refine ⟨remA, bs, g :: gs', false, prefRev.reverse, by simp [remA, List.length_tail], by simp, le_rfl,
            by simp [gapStreamBits, List.map_reverse, List.sum_reverse],
            by cases curA with | nil => rfl | cons a _ => cases a <;> rfl, ?_⟩
          simpa [st0, st2, slInit, phase1Body] using
            (RunsWithin.loop_true (f := fun v => v.2.1) rfl (rP.seq rC) rE).mono (by simp) (by simp) (by simp)
        | true =>
          have hhead : (natListEnc (g :: gs')).head?.isSome = true := by
            cases h : natListEnc (g :: gs') with
            | nil => exfalso; have h1 : (natListEnc (g :: gs')).length = 0 := by rw [h]; rfl
                     rw [natListEnc_length_eq, gapStreamBits_cons] at h1; omega
            | cons _ _ => rfl
          let vA := curA.headD false
          let st1 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨(none, true, vA, false), fun k => match k with
              | .kIn => natListEnc (g :: gs') | .kA => listBitEnc boolBitEnc remA
              | .kB => listBitEnc boolBitEnc bs | .kPref => (natListEnc prefRev.reverse).reverse | .kTail => [] | .kOut => []⟩
          have hrun : popPhase1.run st0 = st1 := by
            dsimp only [popPhase1, Action.run, st0, st1, vA]
            cases curA with
            | nil =>
              refine (Store.mk.injEq ..).mpr ⟨by simp [hhead, listBitEnc, boolBitEnc, doubleBits], ?_⟩
              funext k; cases k <;> simp [remA, listBitEnc, boolBitEnc, doubleBits, Function.update]
            | cons a as =>
              refine (Store.mk.injEq ..).mpr ⟨by simp [hhead, listBitEnc, boolBitEnc, doubleBits], ?_⟩
              funext k; cases k <;> simp [remA, listBitEnc, boolBitEnc, doubleBits, Function.update]
          have hws0 : storeWorkSpace SliceK.kIn SliceK.kOut st0 ≤ B := by
            rw [slWorkSpace, listBitEnc_bool_length, listBitEnc_bool_length]; simp [hpreLen] at hle ⊢; omega
          have hws1 : storeWorkSpace SliceK.kIn SliceK.kOut st1 ≤ B := by
            rw [slWorkSpace, listBitEnc_bool_length, listBitEnc_bool_length]; simp [remA, List.length_tail, hpreLen] at hle ⊢; omega
          have rP : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act popPhase1) st0 1 0 B st1 := by
            rw [← hrun]; exact RunsWithin.act_le _ st0 hws0 (by rw [hrun]; exact hws1)
          have hpreNext : (doubleBits (scNatEnc g) ++ [true, false]).reverse ++ (natListEnc prefRev.reverse).reverse =
              (natListEnc (g :: prefRev).reverse).reverse := by
            simp [List.reverse_cons, natListEnc, listBitEnc_append, listBitEnc, List.reverse_append]
          let st2 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨(none, false, vA, false), fun k => match k with
              | .kIn => natListEnc gs' | .kA => listBitEnc boolBitEnc remA
              | .kB => listBitEnc boolBitEnc bs | .kPref => (natListEnc (g :: prefRev).reverse).reverse | .kTail => [] | .kOut => []⟩
          let st3 : Store (fun _ : SliceK => Bool) Sliceσ :=
            ⟨(none, vA, false, !vA), fun k => match k with
              | .kIn => natListEnc gs' | .kA => listBitEnc boolBitEnc remA
              | .kB => listBitEnc boolBitEnc bs | .kPref => (natListEnc (g :: prefRev).reverse).reverse | .kTail => [] | .kOut => []⟩
          have hpreNextLen : (natListEnc (g :: prefRev).reverse).length = 2 * gapStreamBits (g :: prefRev) := by
            rw [natListEnc_length_eq]; simp [gapStreamBits, List.map_reverse, List.sum_reverse]; omega
          have hremALen : remA.length ≤ curA.length := by simp [remA, List.length_tail]
          have rCp : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (copyBlkProg SliceK.kPref)
              st1 (2 * (scNatEnc g).length + 4) 0 B st2 := by
            have hr := hcopyPref vA false (scNatEnc g) (natListEnc gs') (listBitEnc boolBitEnc remA)
              (listBitEnc boolBitEnc bs) (natListEnc prefRev.reverse).reverse []
              (by rw [listBitEnc_bool_length, listBitEnc_bool_length, List.length_reverse, hpreLen]
                  rw [gapStreamBits_cons] at hle; simp at hle ⊢; omega)
            rw [hpreNext] at hr
            simpa [st1, st2, natListEnc, listBitEnc] using hr
          have hws2 : storeWorkSpace SliceK.kIn SliceK.kOut st2 ≤ B := by
            rw [slWorkSpace, listBitEnc_bool_length, listBitEnc_bool_length, List.length_reverse, hpreNextLen]
            rw [gapStreamBits_cons] at hle ⊢; simp at hle ⊢; omega
          have rLd : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
              (.act (.load (fun v => (none, v.2.2.1, false, !v.2.2.1)) .done)) st2 1 0 B st3 :=
            RunsWithin.act_le _ st2 hws2 (by dsimp only [Action.run, st2]; exact hws2)
          have rC := RunsWithin.cond_true (f := fun v => v.2.1)
            (q := .act (.load (fun _ => slInit) .done)) rfl (rCp.seq rLd)
          cases hvA : vA with
          | false =>
            have hcurA_eq : sliceByBitsAux prefRev curA (true :: bs) (g :: gs') =
                ((g :: prefRev).reverse, slicePhase2 bs gs') := by
              cases curA with
              | nil => rfl
              | cons a as =>
                have ha : a = false := by simpa [vA] using hvA
                subst ha; rfl
            have rE : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun v => v.2.1) phase1Body) st3 1 0 B st3 :=
              (RunsWithin.loop_false (by simp [st3, hvA])).mono le_rfl le_rfl (by exact hws2)
            refine ⟨remA, bs, gs', true, (g :: prefRev).reverse, hremALen, by simp,
              by rw [gapStreamBits_cons]; omega,
              by simp [gapStreamBits, List.map_reverse, List.sum_reverse]; omega,
              by simp [hcurA_eq], ?_⟩
            have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl (rP.seq rC) rE
            simpa [st0, st3, hvA, phase1Body] using rAll.mono (by rw [gapStreamBits_cons]; simp; omega) (by simp) (by simp)
          | true =>
            have hcurA_cons : ∃ as, curA = true :: as ∧ remA = as := by
              cases curA with
              | nil => simp [vA] at hvA
              | cons a as =>
                have ha : a = true := by simpa [vA] using hvA
                subst ha; exact ⟨as, rfl, rfl⟩
            rcases hcurA_cons with ⟨as, rfl, hrem_eq⟩
            rcases ih as gs' (g :: prefRev) (by rw [gapStreamBits_cons] at hle ⊢; simp at hle ⊢; omega) with
              ⟨remA', remB', remG', found', prefOut', hra, hrb, hrg, hpg, hspec, rRest⟩
            refine ⟨remA', remB', remG', found', prefOut', by simp; omega, by simp; omega,
              by rw [gapStreamBits_cons]; omega,
              by rw [gapStreamBits_cons] at hpg ⊢; omega,
              by simpa [sliceByBitsAux] using hspec, ?_⟩
            have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl (rP.seq rC)
              (by simpa [st3, hvA, hrem_eq] using rRest)
            simpa [st0, phase1Body] using rAll.mono (by rw [gapStreamBits_cons]; simp at hrg ⊢; omega) (by simp) (by simp)
  -- Assemble unpack + Phase 1 + Phase 2/clear + clear + epilogue!
  let s0 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => pairBitEnc (listBitEnc boolBitEnc) (pairBitEnc (listBitEnc boolBitEnc) natListEnc) (bα, (bβ, gs))
      | .kA => [] | .kB => [] | .kPref => [] | .kTail => [] | .kOut => []⟩
  have hs0 : initStore SliceK.kIn slInit
      ((pairBitEnc (listBitEnc boolBitEnc) (pairBitEnc (listBitEnc boolBitEnc) natListEnc) (bα, (bβ, gs))).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  let s1 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => pairBitEnc (listBitEnc boolBitEnc) natListEnc (bβ, gs)
      | .kA => [] | .kB => [] | .kPref => (listBitEnc boolBitEnc bα).reverse | .kTail => [] | .kOut => []⟩
  have rU1 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) decProg
      s0 (2 * (4 * bα.length) + 4) 0 B s1 := by
    have hr := hdec slInit (listBitEnc boolBitEnc bα) (pairBitEnc (listBitEnc boolBitEnc) natListEnc (bβ, gs)) [] [] []
      (by rw [listBitEnc_bool_length]; simp [B]; omega)
    rw [listBitEnc_bool_length] at hr; simpa [s0, s1, pairBitEnc] using hr
  let s2 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => pairBitEnc (listBitEnc boolBitEnc) natListEnc (bβ, gs)
      | .kA => listBitEnc boolBitEnc bα | .kB => [] | .kPref => [] | .kTail => [] | .kOut => []⟩
  have rU2 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
      (transferMapStackProg SliceK.kPref SliceK.kA _root_.id slSlot) s1 (2 * (4 * bα.length) + 2) 0 B s2 := by
    have hr := transferMapStackProg_spec (k₀ := SliceK.kIn) (k₁ := SliceK.kOut) (body := fun _ => prog)
      SliceK.kPref SliceK.kA (by decide) _root_.id slSlot s1
    have hcond : (SliceK.kPref ≠ SliceK.kIn ∧ SliceK.kPref ≠ SliceK.kOut) ∨ SliceK.kA = SliceK.kIn ∨ SliceK.kA = SliceK.kOut := .inl (by decide)
    have hws : storeWorkSpace SliceK.kIn SliceK.kOut s1 ≤ B := by rw [slWorkSpace]; simp [listBitEnc_bool_length, B]; omega
    have hl : (s1.stk SliceK.kPref).length = 4 * bα.length := by simp [s1, listBitEnc_bool_length]
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, Function.update]
  let s3 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => natListEnc gs
      | .kA => listBitEnc boolBitEnc bα | .kB => [] | .kPref => (listBitEnc boolBitEnc bβ).reverse | .kTail => [] | .kOut => []⟩
  have rU3 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) decProg
      s2 (2 * (4 * bβ.length) + 4) 0 B s3 := by
    have hr := hdec slInit (listBitEnc boolBitEnc bβ) (natListEnc gs) (listBitEnc boolBitEnc bα) [] []
      (by rw [listBitEnc_bool_length, listBitEnc_bool_length]; simp [B]; omega)
    rw [listBitEnc_bool_length] at hr; simpa [s2, s3, pairBitEnc] using hr
  let s4 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => natListEnc gs
      | .kA => listBitEnc boolBitEnc bα | .kB => listBitEnc boolBitEnc bβ | .kPref => [] | .kTail => [] | .kOut => []⟩
  have rU4 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
      (transferMapStackProg SliceK.kPref SliceK.kB _root_.id slSlot) s3 (2 * (4 * bβ.length) + 2) 0 B s4 := by
    have hr := transferMapStackProg_spec (k₀ := SliceK.kIn) (k₁ := SliceK.kOut) (body := fun _ => prog)
      SliceK.kPref SliceK.kB (by decide) _root_.id slSlot s3
    have hcond : (SliceK.kPref ≠ SliceK.kIn ∧ SliceK.kPref ≠ SliceK.kOut) ∨ SliceK.kB = SliceK.kIn ∨ SliceK.kB = SliceK.kOut := .inl (by decide)
    have hws : storeWorkSpace SliceK.kIn SliceK.kOut s3 ≤ B := by rw [slWorkSpace]; simp [listBitEnc_bool_length, B]; omega
    have hl : (s3.stk SliceK.kPref).length = 4 * bβ.length := by simp [s3, listBitEnc_bool_length]
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, Function.update]
  let s5 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨(none, true, false, false), fun k => match k with
      | .kIn => natListEnc gs
      | .kA => listBitEnc boolBitEnc bα | .kB => listBitEnc boolBitEnc bβ | .kPref => [] | .kTail => [] | .kOut => []⟩
  have rSet : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, true, false, false)) .done)) s4 1 0 B s5 :=
    RunsWithin.act_le _ s4 (by rw [slWorkSpace]; simp [listBitEnc_bool_length, B]; omega)
      (by dsimp only [Action.run, s4]; rw [slWorkSpace]; simp [listBitEnc_bool_length, B]; omega)
  rcases hphase1 bβ bα gs [] (by simp [gapStreamBits_nil, B]; omega) with
    ⟨remA, remB, remG, found, prefOut, hra, hrb, hrg, hpg, hspec, rPh1⟩
  simp only [gapStreamBits_nil, zero_add] at hpg
  let res := sliceByBitsAux [] bα bβ gs
  -- After Phase 1 + cond(found): reach `s6` with `kPref = (natListEnc res.1).reverse`, `kTail = (natListEnc res.2).reverse`
  have hafterCond : ∃ (finB : List Bool) (finG : List ℕ) (v6 : Sliceσ),
      finB.length ≤ bβ.length ∧ gapStreamBits finG ≤ gapStreamBits gs ∧
      RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
        (.cond (fun v => v.2.2.2)
          (.seq (.act (.load (fun _ => (none, true, false, true)) .done))
                (.loop (fun v => v.2.1) phase2Body))
          (clearStackProg SliceK.kPref slSlot))
        ⟨(none, false, false, found), fun k => match k with
          | .kIn => natListEnc remG | .kA => listBitEnc boolBitEnc remA
          | .kB => listBitEnc boolBitEnc remB | .kPref => (natListEnc prefOut).reverse | .kTail => [] | .kOut => []⟩
        (4 * gapStreamBits remG + 8 * remB.length + 4 * gapStreamBits prefOut + 14) 0 B
        ⟨v6, fun k => match k with
          | .kIn => natListEnc finG | .kA => listBitEnc boolBitEnc remA
          | .kB => listBitEnc boolBitEnc finB
          | .kPref => (natListEnc res.1).reverse | .kTail => (natListEnc res.2).reverse | .kOut => []⟩ := by
    cases found with
    | true =>
      simp only [↓reduceIte] at hspec
      have hres1 : res.1 = prefOut := by dsimp only [res]; rw [← hspec]
      have hres2 : res.2 = slicePhase2 remB remG := by dsimp only [res]; rw [← hspec]
      let stA : Store (fun _ : SliceK => Bool) Sliceσ :=
        ⟨(none, false, false, true), fun k => match k with
          | .kIn => natListEnc remG | .kA => listBitEnc boolBitEnc remA
          | .kB => listBitEnc boolBitEnc remB | .kPref => (natListEnc prefOut).reverse | .kTail => [] | .kOut => []⟩
      let stB : Store (fun _ : SliceK => Bool) Sliceσ :=
        ⟨(none, true, false, true), fun k => match k with
          | .kIn => natListEnc remG | .kA => listBitEnc boolBitEnc remA
          | .kB => listBitEnc boolBitEnc remB | .kPref => (natListEnc prefOut).reverse | .kTail => [] | .kOut => []⟩
      have hwsA : storeWorkSpace SliceK.kIn SliceK.kOut stA ≤ B := by
        rw [slWorkSpace, listBitEnc_bool_length, listBitEnc_bool_length, List.length_reverse, natListEnc_length_eq]
        simp [B]; omega
      have rLd : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
          (.act (.load (fun _ => (none, true, false, true)) .done)) stA 1 0 B stB :=
        RunsWithin.act_le _ stA hwsA (by dsimp only [Action.run, stA]; exact hwsA)
      rcases hphase2 remB remG (listBitEnc boolBitEnc remA) (natListEnc prefOut).reverse []
          (by rw [listBitEnc_bool_length, List.length_reverse, natListEnc_length_eq]; simp [B]; omega) with
        ⟨finB, finG, hfb, hfg, rPh2⟩
      refine ⟨finB, finG, (none, false, false, true), by omega, by omega, ?_⟩
      have rCd := RunsWithin.cond_true (f := fun v => v.2.2.2) (q := clearStackProg SliceK.kPref slSlot) rfl (rLd.seq rPh2)
      simpa [stA, hres1, hres2] using rCd.mono (by omega) (by simp) (by simp)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hspec
      have hres1 : res.1 = [] := by simp [res, hspec]
      have hres2 : res.2 = [] := by simp [res, hspec]
      let stA : Store (fun _ : SliceK => Bool) Sliceσ :=
        ⟨(none, false, false, false), fun k => match k with
          | .kIn => natListEnc remG | .kA => listBitEnc boolBitEnc remA
          | .kB => listBitEnc boolBitEnc remB | .kPref => (natListEnc prefOut).reverse | .kTail => [] | .kOut => []⟩
      have hr := clearStackProg_spec (k₀ := SliceK.kIn) (k₁ := SliceK.kOut) (body := fun _ => prog)
        SliceK.kPref slSlot stA
      have hwsA : storeWorkSpace SliceK.kIn SliceK.kOut stA ≤ B := by
        rw [slWorkSpace, listBitEnc_bool_length, listBitEnc_bool_length, List.length_reverse, natListEnc_length_eq]
        simp [B]; omega
      have hl : (stA.stk SliceK.kPref).length = 2 * gapStreamBits prefOut := by
        simp [stA, natListEnc_length_eq]
      rw [hl] at hr
      have rCl : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (clearStackProg SliceK.kPref slSlot)
          stA (2 * (2 * gapStreamBits prefOut) + 2) 0 B
          ⟨(none, false, false, false), fun k => match k with
            | .kIn => natListEnc remG | .kA => listBitEnc boolBitEnc remA
            | .kB => listBitEnc boolBitEnc remB | .kPref => [] | .kTail => [] | .kOut => []⟩ := by
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hwsA) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [stA, Function.update]
      refine ⟨remB, remG, (none, false, false, false), hrb, hrg, ?_⟩
      have rCd := RunsWithin.cond_false (f := fun v => v.2.2.2)
        (p := .seq (.act (.load (fun _ => (none, true, false, true)) .done)) (.loop (fun v => v.2.1) phase2Body)) rfl rCl
      simpa [stA, hres1, hres2, natListEnc, listBitEnc] using rCd.mono (by omega) (by simp) (by simp)
  rcases hafterCond with ⟨finB, finG, v6, hfb, hfg, rCond⟩
  have hres_bits : gapStreamBits res.1 + gapStreamBits res.2 ≤ gapStreamBits gs := by
    have := gapStreamBits_sliceByBitsAux_le [] bα bβ gs
    simpa [res, gapStreamBits_nil] using this
  let s6 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨v6, fun k => match k with
      | .kIn => natListEnc finG | .kA => listBitEnc boolBitEnc remA | .kB => listBitEnc boolBitEnc finB
      | .kPref => (natListEnc res.1).reverse | .kTail => (natListEnc res.2).reverse | .kOut => []⟩
  let s7 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => natListEnc finG | .kA => listBitEnc boolBitEnc remA | .kB => listBitEnc boolBitEnc finB
      | .kPref => (natListEnc res.1).reverse | .kTail => (natListEnc res.2).reverse | .kOut => []⟩
  have hws6 : storeWorkSpace SliceK.kIn SliceK.kOut s6 ≤ B := by
    rw [slWorkSpace, listBitEnc_bool_length, listBitEnc_bool_length, List.length_reverse,
      List.length_reverse, natListEnc_length_eq, natListEnc_length_eq]
    simp [B]; omega
  have rRst : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.act (.load (fun _ => slInit) .done)) s6 1 0 B s7 :=
    RunsWithin.act_le _ s6 hws6 (by dsimp only [Action.run, s6]; exact hws6)
  let s8 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => natListEnc finG | .kA => [] | .kB => listBitEnc boolBitEnc finB
      | .kPref => (natListEnc res.1).reverse | .kTail => (natListEnc res.2).reverse | .kOut => []⟩
  have rClA : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (clearStackProg SliceK.kA slSlot)
      s7 (2 * (4 * remA.length) + 2) 0 B s8 := by
    have hr := clearStackProg_spec (k₀ := SliceK.kIn) (k₁ := SliceK.kOut) (body := fun _ => prog) SliceK.kA slSlot s7
    have hl : (s7.stk SliceK.kA).length = 4 * remA.length := listBitEnc_bool_length remA
    rw [hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by exact hws6)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s7, Function.update]
  let s9 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => natListEnc finG | .kA => [] | .kB => []
      | .kPref => (natListEnc res.1).reverse | .kTail => (natListEnc res.2).reverse | .kOut => []⟩
  have rClB : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (clearStackProg SliceK.kB slSlot)
      s8 (2 * (4 * finB.length) + 2) 0 B s9 := by
    have hr := clearStackProg_spec (k₀ := SliceK.kIn) (k₁ := SliceK.kOut) (body := fun _ => prog) SliceK.kB slSlot s8
    have hws8 : storeWorkSpace SliceK.kIn SliceK.kOut s8 ≤ B := by
      rw [slWorkSpace, listBitEnc_bool_length, List.length_reverse, List.length_reverse,
        natListEnc_length_eq, natListEnc_length_eq]; simp [B]; omega
    have hl : (s8.stk SliceK.kB).length = 4 * finB.length := listBitEnc_bool_length finB
    rw [hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws8) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s8, Function.update]
  let s10 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => [] | .kA => [] | .kB => []
      | .kPref => (natListEnc res.1).reverse | .kTail => (natListEnc res.2).reverse | .kOut => []⟩
  have rClG : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (clearStackProg SliceK.kIn slSlot)
      s9 (2 * (2 * gapStreamBits finG) + 2) 0 B s10 := by
    have hr := clearStackProg_spec (k₀ := SliceK.kIn) (k₁ := SliceK.kOut) (body := fun _ => prog) SliceK.kIn slSlot s9
    have hws9 : storeWorkSpace SliceK.kIn SliceK.kOut s9 ≤ B := by
      rw [slWorkSpace, List.length_reverse, List.length_reverse, natListEnc_length_eq, natListEnc_length_eq]
      simp [B]; omega
    have hl : (s9.stk SliceK.kIn).length = 2 * gapStreamBits finG := natListEnc_length_eq finG
    rw [hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws9) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s9, Function.update]
  let s11 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => [] | .kA => [] | .kB => []
      | .kPref => (natListEnc res.1).reverse | .kTail => [] | .kOut => natListEnc res.2⟩
  have rOut1 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
      (transferMapStackProg SliceK.kTail SliceK.kOut _root_.id slSlot)
      s10 (2 * (2 * gapStreamBits res.2) + 2) 0 B s11 := by
    have hr := transferMapStackProg_spec (k₀ := SliceK.kIn) (k₁ := SliceK.kOut) (body := fun _ => prog)
      SliceK.kTail SliceK.kOut (by decide) _root_.id slSlot s10
    have hws10 : storeWorkSpace SliceK.kIn SliceK.kOut s10 ≤ B := by
      rw [slWorkSpace, List.length_reverse, List.length_reverse, natListEnc_length_eq, natListEnc_length_eq]
      simp [B]; omega
    have hl : (s10.stk SliceK.kTail).length = 2 * gapStreamBits res.2 := by
      simp [s10, natListEnc_length_eq]
    simp only [or_true, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws10) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s10, Function.update]
  let s12 : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => [] | .kA => [] | .kB => []
      | .kPref => (natListEnc res.1).reverse | .kTail => [] | .kOut => [true, false] ++ natListEnc res.2⟩
  have rSep : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
      (.act (.push SliceK.kOut (fun _ => false) (.push SliceK.kOut (fun _ => true) .done))) s11 1 0 B s12 := by
    have hrun : (Action.push SliceK.kOut (fun _ => false) (.push SliceK.kOut (fun _ => true) .done)).run s11 = s12 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s11, Function.update]
    rw [← hrun]
    exact RunsWithin.act_le _ s11
      (by rw [slWorkSpace, List.length_reverse, natListEnc_length_eq]; simp [B]; omega)
      (by rw [hrun, slWorkSpace, List.length_reverse, natListEnc_length_eq]; simp [B]; omega)
  let sEnd : Store (fun _ : SliceK => Bool) Sliceσ :=
    ⟨slInit, fun k => match k with
      | .kIn => [] | .kA => [] | .kB => [] | .kPref => [] | .kTail => []
      | .kOut => doubleBits (natListEnc res.1) ++ ([true, false] ++ natListEnc res.2)⟩
  have rOut2 : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog)
      (doublePrependProg SliceK.kPref SliceK.kOut rfl rfl slSlot)
      s12 (2 * (2 * gapStreamBits res.1) + 2) 0 B sEnd := by
    have hmap_cast : ∀ (l : List Bool), l.map (cast (rfl : Bool = Bool)) = l := fun l => by
      induction l with | nil => rfl | cons x xs ih => simp [ih]
    have hr := doublePrependProg_spec (k₀ := SliceK.kIn) (k₁ := SliceK.kOut) (body := fun _ => prog)
      SliceK.kPref SliceK.kOut (by decide) rfl rfl slSlot s12 (natListEnc res.1)
      (by simpa [s12] using (hmap_cast (natListEnc res.1).reverse).symm)
    have hws12 : storeWorkSpace SliceK.kIn SliceK.kOut s12 ≤ B := by
      rw [slWorkSpace, List.length_reverse, natListEnc_length_eq]; simp [B]; omega
    simp only [or_true, ↓reduceIte, add_zero, natListEnc_length_eq] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws12) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s12, Function.update, hmap_cast]
  have hsEnd : sEnd = haltStore SliceK.kOut slInit ((pairBitEnc natListEnc natListEnc res).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, List.append_assoc]
  rw [hs0, ← hsEnd]
  have rPh1' : RunsWithin SliceK.kIn SliceK.kOut (fun _ => prog) (.loop (fun v => v.2.1) phase1Body)
      s5 (4 * (gapStreamBits gs - gapStreamBits remG) + 8 * (bβ.length - remB.length) + 8) 0 B
      ⟨(none, false, false, found), fun k => match k with
        | .kIn => natListEnc remG | .kA => listBitEnc boolBitEnc remA
        | .kB => listBitEnc boolBitEnc remB | .kPref => (natListEnc prefOut).reverse | .kTail => [] | .kOut => []⟩ := by
    simpa [s5, natListEnc, listBitEnc] using rPh1
  have rAll := rU1.seq (rU2.seq (rU3.seq (rU4.seq (rSet.seq (rPh1'.seq (rCond.seq
    (rRst.seq (rClA.seq (rClB.seq (rClG.seq (rOut1.seq (rSep.seq rOut2))))))))))))
  exact rAll.mono (by dsimp only; omega) (by simp) (by simp)

private lemma tmSliceByBits_timeOf_le (bα bβ : List Bool) (gs : List ℕ) :
    tmSliceByBits.timeOf (bα, (bβ, gs)) ≤ 40 * bα.length + 40 * bβ.length + 36 * gapStreamBits gs + 102 := le_rfl

private lemma tmSliceByBits_spaceOf_le (bα bβ : List Bool) (gs : List ℕ) :
    tmSliceByBits.spaceOf (bα, (bβ, gs)) ≤ 14 * bα.length + 14 * bβ.length + 14 * gapStreamBits gs + 20 := by
  change 4 * bα.length + 4 * bβ.length + 4 * gapStreamBits gs + 4 + 0 + 1 +
    (pairBitEnc (listBitEnc boolBitEnc) (pairBitEnc (listBitEnc boolBitEnc) natListEnc) (bα, (bβ, gs))).length +
    (pairBitEnc natListEnc natListEnc (sliceByBitsAux [] bα bβ gs)).length ≤ _
  simp only [pairBitEnc_length, listBitEnc_bool_length, natListEnc_length_eq]
  have h1 := gapStreamBits_sliceByBitsAux_le [] bα bβ gs
  simp only [gapStreamBits_nil, zero_add] at h1
  omega

/-- Helper: borrow-counter scan `(n, P_gaps) ↦ if n = 0 then [] else (counterFold (n - 1, P_gaps)).2`. -/
private noncomputable def tmBorrowBits :
    TM2Spec (pairBitEnc natEnc natListEnc) (listBitEnc boolBitEnc)
      (fun p => if p.1 = 0 then [] else (counterFold (p.1 - 1, p.2)).2) := by
  let mIsZero : TM2Spec (pairBitEnc natEnc natListEnc) boolBitEnc (fun p => decide (p.1 = 0)) :=
    TM2Spec.comp
      (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0))
      tmNatEq
  let mSub1 : TM2Spec (pairBitEnc natEnc natListEnc) natEnc (fun p => p.1 - 1) :=
    TM2Spec.comp
      (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1))
      tmNatSub
  let mRun : TM2Spec (pairBitEnc natEnc natListEnc) (listBitEnc boolBitEnc)
      (fun p => (counterFold (p.1 - 1, p.2)).2) :=
    TM2Spec.comp
      (TM2Spec.comp (TM2Spec.pair mSub1 (TM2Spec.snd natEnc natListEnc)) tmBorrowCounterSeq)
      (TM2Spec.snd scNatEnc (listBitEnc boolBitEnc))
  let mFull := TM2Spec.cond mIsZero (tmListNil (pairBitEnc natEnc natListEnc) boolBitEnc) mRun
  exact mFull.weaken (fun p => by by_cases h : p.1 = 0 <;> simp [h])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma natEnc_eq_scNatEnc (n : ℕ) : natEnc n = scNatEnc n := rfl

private lemma tmBorrowBits_timeOf_le (n : ℕ) (P : List ℕ) :
    tmBorrowBits.timeOf (n, P) ≤ 8000 * ((scNatEnc n).length + gapStreamBits P + 1) := by
  set a := (scNatEnc n).length
  set G := gapStreamBits P
  have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
  have hInL : (pairBitEnc natEnc natListEnc (n, P)).length = 2 * a + 2 + 2 * G := by
    rw [pairBitEnc_length, natEnc_eq_scNatEnc, hPL]
  have hsubL : (scNatEnc (n - 1)).length ≤ a := scNatEnc_length_mono (Nat.sub_le n 1)
  have hFst : (TM2Spec.fst natEnc natListEnc).timeOf (n, P) ≤ 4 * a + 4 * G + 10 := by
    simp only [tm2Spec_fst_timeOf, natEnc_eq_scNatEnc, hPL]; omega
  have hSnd : (TM2Spec.snd natEnc natListEnc).timeOf (n, P) ≤ 2 * a + 8 * G + 10 := by
    simp only [tm2Spec_snd_timeOf, natEnc_eq_scNatEnc, hPL]; omega
  have hC0 : (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0).timeOf (n, P) ≤ 4 * a + 4 * G + 10 := by
    rw [tm2Spec_const_timeOf, hInL]; omega
  have hC1 : (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1).timeOf (n, P) ≤ 4 * a + 4 * G + 10 := by
    rw [tm2Spec_const_timeOf, hInL]; omega
  have hIsZero : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0))
      tmNatEq).timeOf (n, P) ≤ 250 * (a + G + 1) := by
    have hp := ae_pair_time (TM2Spec.fst natEnc natListEnc)
      (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0) (n, P) hFst hC0
    have heq := tmNatEq_timeOf_le (n, 0)
    have hc := ae_comp_time _ tmNatEq (n, P) hp heq
    rw [hInL, pairBitEnc_length] at hc
    simp only [natEnc_length_zero, natEnc_eq_scNatEnc, boolBitEnc, List.length_singleton] at hc heq
    omega
  have hSub1 : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1))
      tmNatSub).timeOf (n, P) ≤ 300 * (a + G + 1) := by
    have hp := ae_pair_time (TM2Spec.fst natEnc natListEnc)
      (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1) (n, P) hFst hC1
    have hsub := tmNatSub_timeOf_le (n, 1)
    have hc := ae_comp_time _ tmNatSub (n, P) hp hsub
    rw [hInL, pairBitEnc_length] at hc
    simp only [natEnc_length_one, natEnc_eq_scNatEnc] at hc hsub
    omega
  have hPair : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1)) tmNatSub)
      (TM2Spec.snd natEnc natListEnc)).timeOf (n, P) ≤ 680 * (a + G + 1) := by
    have hp := ae_pair_time _ (TM2Spec.snd natEnc natListEnc) (n, P) hSub1 hSnd
    rw [hInL, hPL] at hp; simp only [natEnc_eq_scNatEnc] at hp; omega
  have hBtime : tmBorrowCounterSeq.timeOf (n - 1, P) ≤ 120 * (a + G + 1) := by
    have := tmBorrowCounterSeq_time_le (n - 1) P
    change _ ≤ 120 * ((scNatEnc (n - 1)).length + G + 1) at this; omega
  have hcf_d : (scNatEnc (counterFold (n - 1, P)).1).length ≤ a + G := by
    have h1 := counterFoldAux_final_len_le (n - 1) P
    have h2 := maxBitLen_le_sum (n - 1) P
    change (scNatEnc (counterFold (n - 1, P)).1).length ≤ maxBitLen (n - 1) P at h1
    change maxBitLen (n - 1) P ≤ (scNatEnc (n - 1)).length + G at h2; omega
  have hcf_b : (counterFold (n - 1, P)).2.length ≤ G := by
    have h1 : (counterFold (n - 1, P)).2.length = P.length := counterFoldAux_bits_length (n - 1) P
    have h2 := length_le_gapStreamBits P; omega
  have hBOutLen : (pairBitEnc scNatEnc (listBitEnc boolBitEnc) (counterFold (n - 1, P))).length ≤ 2 * a + 6 * G + 2 := by
    rw [pairBitEnc_length, listBitEnc_bool_length]; omega
  have hBRun : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1)) tmNatSub)
        (TM2Spec.snd natEnc natListEnc))
      tmBorrowCounterSeq).timeOf (n, P) ≤ 1700 * (a + G + 1) := by
    refine le_trans (ae_comp_time _ tmBorrowCounterSeq (n, P) hPair hBtime) ?_
    rw [hInL, pairBitEnc_length]
    have hPL' : (listBitEnc scNatEnc P).length = 2 * G := hPL
    simp only [hPL']; omega
  have hSndOut : (TM2Spec.snd scNatEnc (listBitEnc boolBitEnc)).timeOf (counterFold (n - 1, P)) ≤ 2 * a + 18 * G + 10 := by
    simp only [tm2Spec_snd_timeOf, listBitEnc_bool_length]; omega
  have hRun : (TM2Spec.comp
      (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1)) tmNatSub)
          (TM2Spec.snd natEnc natListEnc))
        tmBorrowCounterSeq)
      (TM2Spec.snd scNatEnc (listBitEnc boolBitEnc))).timeOf (n, P) ≤ 3600 * (a + G + 1) := by
    refine le_trans (ae_comp_time _ (TM2Spec.snd scNatEnc (listBitEnc boolBitEnc)) (n, P) hBRun hSndOut) ?_
    simp only [hInL, listBitEnc_bool_length]; omega
  have hNil : (tmListNil (pairBitEnc natEnc natListEnc) boolBitEnc).timeOf (n, P) ≤ 4 * a + 4 * G + 12 := by
    have := tmListNil_timeOf_le (pairBitEnc natEnc natListEnc) boolBitEnc (n, P)
    rw [hInL] at this; omega
  dsimp only [tmBorrowBits, TM2Spec.weaken]
  refine le_trans (ae_cond_time _ _ _ (n, P) hIsZero (tBranch := 3600 * (a + G + 1)) (by split_ifs <;> omega)) ?_
  have hOutLen : (listBitEnc boolBitEnc (if decide (n = 0) = true then [] else (counterFold (n - 1, P)).2)).length ≤ 4 * G := by
    (split_ifs <;> simp [listBitEnc, listBitEnc_bool_length]); omega
  dsimp only; rw [hInL]; omega

private lemma tmBorrowBits_spaceOf_le (n : ℕ) (P : List ℕ) :
    tmBorrowBits.spaceOf (n, P) ≤ 280 * ((scNatEnc n).length + gapStreamBits P + 1) := by
  set a := (scNatEnc n).length
  set G := gapStreamBits P
  have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
  have hInL : (pairBitEnc natEnc natListEnc (n, P)).length = 2 * a + 2 + 2 * G := by
    rw [pairBitEnc_length, natEnc_eq_scNatEnc, hPL]
  have hsubL : (scNatEnc (n - 1)).length ≤ a := scNatEnc_length_mono (Nat.sub_le n 1)
  have hFst : (TM2Spec.fst natEnc natListEnc).spaceOf (n, P) ≤ 4 * a + 2 * G + 3 := by
    simp only [tm2Spec_fst_spaceOf, natEnc_eq_scNatEnc, hPL]; omega
  have hSnd : (TM2Spec.snd natEnc natListEnc).spaceOf (n, P) ≤ 2 * a + 6 * G + 3 := by
    simp only [tm2Spec_snd_spaceOf, natEnc_eq_scNatEnc, hPL]; omega
  have hC0 : (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0).spaceOf (n, P) ≤ 2 * a + 2 * G + 3 := by
    rw [tm2Spec_const_spaceOf, hInL, natEnc_length_zero]; omega
  have hC1 : (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1).spaceOf (n, P) ≤ 2 * a + 2 * G + 4 := by
    rw [tm2Spec_const_spaceOf, hInL, natEnc_length_one]; omega
  have hIsZero : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0))
      tmNatEq).spaceOf (n, P) ≤ 45 * (a + G + 1) := by
    have hp := ae_pair_space (TM2Spec.fst natEnc natListEnc)
      (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0) (n, P) hFst hC0
    have heq := tmNatEq_spaceOf_le (n, 0)
    have hc := ae_comp_space _ tmNatEq (n, P) hp heq
    rw [hInL, pairBitEnc_length] at hc
    simp only [natEnc_length_zero, natEnc_eq_scNatEnc, boolBitEnc, List.length_singleton] at hc heq
    omega
  have hSub1 : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1))
      tmNatSub).spaceOf (n, P) ≤ 55 * (a + G + 1) := by
    have hp := ae_pair_space (TM2Spec.fst natEnc natListEnc)
      (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1) (n, P) hFst hC1
    have hsub := tmNatSub_spaceOf_le (n, 1)
    have hc := ae_comp_space _ tmNatSub (n, P) hp hsub
    rw [hInL, pairBitEnc_length] at hc
    simp only [natEnc_length_one, natEnc_eq_scNatEnc] at hc hsub
    omega
  have hPair : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1)) tmNatSub)
      (TM2Spec.snd natEnc natListEnc)).spaceOf (n, P) ≤ 85 * (a + G + 1) := by
    have hp := ae_pair_space _ (TM2Spec.snd natEnc natListEnc) (n, P) hSub1 hSnd
    rw [hInL, hPL] at hp; simp only [natEnc_eq_scNatEnc] at hp; omega
  have hBsp : tmBorrowCounterSeq.spaceOf (n - 1, P) ≤ 12 * (a + G + 1) := by
    have := tmBorrowCounterSeq_space_le (n - 1) P
    change _ ≤ 12 * ((scNatEnc (n - 1)).length + G + 1) at this; omega
  have hcf_d : (scNatEnc (counterFold (n - 1, P)).1).length ≤ a + G := by
    have h1 := counterFoldAux_final_len_le (n - 1) P
    have h2 := maxBitLen_le_sum (n - 1) P
    change (scNatEnc (counterFold (n - 1, P)).1).length ≤ maxBitLen (n - 1) P at h1
    change maxBitLen (n - 1) P ≤ (scNatEnc (n - 1)).length + G at h2; omega
  have hcf_b : (counterFold (n - 1, P)).2.length ≤ G := by
    have h1 : (counterFold (n - 1, P)).2.length = P.length := counterFoldAux_bits_length (n - 1) P
    have h2 := length_le_gapStreamBits P; omega
  have hBOutLen : (pairBitEnc scNatEnc (listBitEnc boolBitEnc) (counterFold (n - 1, P))).length ≤ 2 * a + 6 * G + 2 := by
    rw [pairBitEnc_length, listBitEnc_bool_length]; omega
  have hBRun : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1)) tmNatSub)
        (TM2Spec.snd natEnc natListEnc))
      tmBorrowCounterSeq).spaceOf (n, P) ≤ 125 * (a + G + 1) := by
    refine le_trans (ae_comp_space _ tmBorrowCounterSeq (n, P) hPair hBsp) ?_
    rw [hInL, pairBitEnc_length]
    have hPL' : (listBitEnc scNatEnc P).length = 2 * G := hPL
    simp only [hPL']; omega
  have hSndOut : (TM2Spec.snd scNatEnc (listBitEnc boolBitEnc)).spaceOf (counterFold (n - 1, P)) ≤ 2 * a + 16 * G + 5 := by
    simp only [tm2Spec_snd_spaceOf, listBitEnc_bool_length]; omega
  have hRun : (TM2Spec.comp
      (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natListEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 1)) tmNatSub)
          (TM2Spec.snd natEnc natListEnc))
        tmBorrowCounterSeq)
      (TM2Spec.snd scNatEnc (listBitEnc boolBitEnc))).spaceOf (n, P) ≤ 180 * (a + G + 1) := by
    refine le_trans (ae_comp_space _ (TM2Spec.snd scNatEnc (listBitEnc boolBitEnc)) (n, P) hBRun hSndOut) ?_
    simp only [hInL, listBitEnc_bool_length]; omega
  have hNil : (tmListNil (pairBitEnc natEnc natListEnc) boolBitEnc).spaceOf (n, P) ≤ 2 * a + 2 * G + 4 := by
    have := tmListNil_spaceOf_le (pairBitEnc natEnc natListEnc) boolBitEnc (n, P)
    rw [hInL] at this; omega
  dsimp only [tmBorrowBits, TM2Spec.weaken]
  refine le_trans (ae_cond_space _ _ _ (n, P) hIsZero (sBranch := 180 * (a + G + 1)) (by split_ifs <;> omega)) ?_
  have hOutLen : (listBitEnc boolBitEnc (if decide (n = 0) = true then [] else (counterFold (n - 1, P)).2)).length ≤ 4 * G := by
    (split_ifs <;> simp [listBitEnc, listBitEnc_bool_length]); omega
  dsimp only; rw [hInL]; omega

/-- **Amortized Borrow/Carry Range Scanner (`tmScanRangeGaps`):**
Given `(α, (β, P_gaps))`, extracts the exact gap-encoded stream of all `p ∈ gapDecode P_gaps` with
`α ≤ p < β` in amortized `O(|α| + |β| + gapStreamBits P_gaps + 1)` steps and space! -/
private noncomputable def tmScanRangeGapsRaw :
    TM2Spec (pairBitEnc natEnc (pairBitEnc natEnc natListEnc)) natListEnc
      (fun p => scanRangeGaps p.1 p.2.1 p.2.2) := by
  let eIn := pairBitEnc natEnc (pairBitEnc natEnc natListEnc)
  let mP : TM2Spec eIn natListEnc (fun p => p.2.2) :=
    TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc)
  let mBα : TM2Spec eIn (listBitEnc boolBitEnc)
      (fun p => if p.1 = 0 then [] else (counterFold (p.1 - 1, p.2.2)).2) :=
    TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)) mP) tmBorrowBits
  let mBβ : TM2Spec eIn (listBitEnc boolBitEnc)
      (fun p => if p.2.1 = 0 then [] else (counterFold (p.2.1 - 1, p.2.2)).2) :=
    TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits
  let mSlice : TM2Spec eIn (pairBitEnc natListEnc natListEnc)
      (fun p => sliceByBitsAux []
        (if p.1 = 0 then [] else (counterFold (p.1 - 1, p.2.2)).2)
        (if p.2.1 = 0 then [] else (counterFold (p.2.1 - 1, p.2.2)).2)
        p.2.2) :=
    TM2Spec.comp (TM2Spec.pair mBα (TM2Spec.pair mBβ mP)) tmSliceByBits
  let mPost : TM2Spec (pairBitEnc natListEnc natListEnc) natListEnc
      (fun res => if res.1.isEmpty then [] else carryFold (0, res.1) :: res.2) :=
    TM2Spec.cond
      (TM2Spec.comp (TM2Spec.fst natListEnc natListEnc) (tmListIsNil natEnc))
      (tmListNil (pairBitEnc natListEnc natListEnc) natEnc)
      (TM2Spec.comp
        (TM2Spec.pair
          (TM2Spec.comp
            (TM2Spec.pair (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0)
              (TM2Spec.fst natListEnc natListEnc))
            tmCarryCounterSeq)
          (TM2Spec.snd natListEnc natListEnc))
        (tmListCons natEnc))
  exact (TM2Spec.comp mSlice mPost).weaken (fun _ => rfl)
    (TM2Spec.comp mSlice mPost).timeOf (TM2Spec.comp mSlice mPost).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma gapStreamBits_scanRangeGaps_le (α β : ℕ) (P : List ℕ) :
    gapStreamBits (scanRangeGaps α β P) ≤ gapStreamBits P + 1 := by
  dsimp only [scanRangeGaps]
  set bα := if α = 0 then [] else (counterFold (α - 1, P)).2
  set bβ := if β = 0 then [] else (counterFold (β - 1, P)).2
  set res := sliceByBitsAux [] bα bβ P
  have h1 := gapStreamBits_sliceByBitsAux_le [] bα bβ P
  simp only [gapStreamBits_nil, zero_add] at h1
  split_ifs with h
  · simp [gapStreamBits_nil]
  · rw [gapStreamBits_cons]
    have hlen : ∀ (l : List ℕ) (p : ℕ),
        (scNatEnc (l.foldl (· + ·) p)).length ≤ (scNatEnc p).length + gapStreamBits l := by
      intro l
      induction l with
      | nil => intro p; simp [gapStreamBits_nil]
      | cons g rest ih =>
        intro p
        simp only [List.foldl_cons, gapStreamBits_cons]
        have hih := ih (p + g)
        have hadd := natEnc_length_add_le p g
        change (scNatEnc (p + g)).length ≤ max (scNatEnc p).length (scNatEnc g).length + 1 at hadd
        omega
    have hc := hlen res.1 0
    have h0 : (scNatEnc 0).length = 0 := rfl
    change (scNatEnc (carryFold (0, res.1))).length ≤ (scNatEnc 0).length + gapStreamBits res.1 at hc
    rw [h0] at hc; dsimp only [res] at hc ⊢; omega

/-- **Amortized Time Bound of `tmScanRangeGapsRaw`:**
`O(|α| + |β| + gapStreamBits P + 1)` — NO `P.length * |α|` or `P.length * |β|` factor! -/
private theorem tmScanRangeGapsRaw_timeOf_le (α β : ℕ) (P : List ℕ) :
    tmScanRangeGapsRaw.timeOf (α, (β, P)) ≤
      460000 * ((scNatEnc α).length + (scNatEnc β).length + gapStreamBits P + 1) := by
  set a := (scNatEnc α).length
  set b := (scNatEnc β).length
  set G := gapStreamBits P
  set L := a + b + G + 1
  have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
  have hβPL : (pairBitEnc natEnc natListEnc (β, P)).length = 2 * b + 2 + 2 * G := by
    rw [pairBitEnc_length, natEnc_eq_scNatEnc, hPL]
  have hInL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (α, (β, P))).length =
      2 * a + 2 * b + 2 * G + 4 := by
    simp only [pairBitEnc_length, natEnc_eq_scNatEnc, hβPL]; omega
  have hbα_len : (if α = 0 then [] else (counterFold (α - 1, P)).2).length ≤ G := by
    split_ifs
    · simp
    · change (counterFoldAux (α - 1) P).2.length ≤ G
      rw [counterFoldAux_bits_length]; exact length_le_gapStreamBits P
  have hbβ_len : (if β = 0 then [] else (counterFold (β - 1, P)).2).length ≤ G := by
    split_ifs
    · simp
    · change (counterFoldAux (β - 1) P).2.length ≤ G
      rw [counterFoldAux_bits_length]; exact length_le_gapStreamBits P
  have hFst : (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)).timeOf (α, (β, P)) ≤ 8 * L + 16 := by
    simp only [tm2Spec_fst_timeOf, natEnc_eq_scNatEnc, hβPL]; dsimp only [L]; omega
  have hSnd : (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)).timeOf (α, (β, P)) ≤ 10 * L + 20 := by
    simp only [tm2Spec_snd_timeOf, natEnc_eq_scNatEnc, hβPL]; dsimp only [L]; omega
  have hP : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc)).timeOf (α, (β, P)) ≤ 140 * L := by
    have hs2 : (TM2Spec.snd natEnc natListEnc).timeOf (β, P) ≤ 2 * b + 8 * G + 10 := by
      simp only [tm2Spec_snd_timeOf, natEnc_eq_scNatEnc, hPL]; omega
    have hc := ae_comp_time (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc) (α, (β, P)) hSnd hs2
    simp only [hInL, hβPL, hPL] at hc; dsimp only [L] at *; omega
  have hBα : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc))
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc)))
      tmBorrowBits).timeOf (α, (β, P)) ≤ 17000 * L := by
    have hp := ae_pair_time (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)) _ (α, (β, P)) hFst hP
    simp only [hInL, hPL, natEnc_eq_scNatEnc] at hp
    have hb1 : tmBorrowBits.timeOf (α, P) ≤ 8000 * L := by
      have := tmBorrowBits_timeOf_le α P; dsimp only [L]; omega
    have hc := ae_comp_time _ tmBorrowBits (α, (β, P)) hp hb1
    simp only [hInL, pairBitEnc_length, natEnc_eq_scNatEnc, hPL, listBitEnc_bool_length] at hc
    dsimp only [L] at *; omega
  have hBβ : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits).timeOf (α, (β, P)) ≤ 16200 * L := by
    have hb2 : tmBorrowBits.timeOf (β, P) ≤ 8000 * L := by
      have := tmBorrowBits_timeOf_le β P; dsimp only [L]; omega
    have hc := ae_comp_time (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits (α, (β, P)) hSnd hb2
    simp only [hInL, hβPL, listBitEnc_bool_length] at hc; dsimp only [L] at *; omega
  have hPair2 : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits)
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc))).timeOf (α, (β, P)) ≤ 33000 * L := by
    have hp := ae_pair_time _ _ (α, (β, P)) hBβ hP
    simp only [hInL, listBitEnc_bool_length, hPL] at hp; dsimp only [L] at *; omega
  have hPair1 : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc))
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc))) tmBorrowBits)
      (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits)
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc)))).timeOf (α, (β, P)) ≤ 102000 * L := by
    have hp := ae_pair_time _ _ (α, (β, P)) hBα hPair2
    simp only [hInL, listBitEnc_bool_length, pairBitEnc_length, hPL] at hp
    dsimp only [L] at *; omega
  let res := sliceByBitsAux []
    (if α = 0 then [] else (counterFold (α - 1, P)).2)
    (if β = 0 then [] else (counterFold (β - 1, P)).2) P
  have hres_bits : gapStreamBits res.1 + gapStreamBits res.2 ≤ G := by
    have := gapStreamBits_sliceByBitsAux_le []
      (if α = 0 then [] else (counterFold (α - 1, P)).2)
      (if β = 0 then [] else (counterFold (β - 1, P)).2) P
    simpa [res, gapStreamBits_nil] using this
  have hResL : (pairBitEnc natListEnc natListEnc res).length ≤ 4 * G + 2 := by
    rw [pairBitEnc_length, natListEnc_length_eq, natListEnc_length_eq]; omega
  have hSl : tmSliceByBits.timeOf (if α = 0 then [] else (counterFold (α - 1, P)).2,
      (if β = 0 then [] else (counterFold (β - 1, P)).2, P)) ≤ 220 * L := by
    have := tmSliceByBits_timeOf_le
      (if α = 0 then [] else (counterFold (α - 1, P)).2)
      (if β = 0 then [] else (counterFold (β - 1, P)).2) P
    dsimp only [L]; omega
  have hSlice : (TM2Spec.comp
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc))
          (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc))) tmBorrowBits)
        (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits)
          (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc))))
      tmSliceByBits).timeOf (α, (β, P)) ≤ 206000 * L := by
    refine le_trans (ae_comp_time _ tmSliceByBits (α, (β, P)) hPair1 hSl) ?_
    simp only [hInL, pairBitEnc_length, listBitEnc_bool_length, hPL]
    dsimp only [res] at hResL; rw [pairBitEnc_length] at hResL; dsimp only [L] at *; omega
  have hFstR : (TM2Spec.fst natListEnc natListEnc).timeOf res ≤ 8 * G + 10 := by
    rw [tm2Spec_fst_timeOf, natListEnc_length_eq, natListEnc_length_eq]; omega
  have hSndR : (TM2Spec.snd natListEnc natListEnc).timeOf res ≤ 8 * G + 10 := by
    rw [tm2Spec_snd_timeOf, natListEnc_length_eq, natListEnc_length_eq]; omega
  have hTestR : (TM2Spec.comp (TM2Spec.fst natListEnc natListEnc) (tmListIsNil natEnc)).timeOf res ≤ 80 * L := by
    have hn := tmListIsNil_timeOf_le natEnc res.1
    rw [show listBitEnc natEnc res.1 = natListEnc res.1 from rfl, natListEnc_length_eq] at hn
    have hc := ae_comp_time (TM2Spec.fst natListEnc natListEnc) (tmListIsNil natEnc) res hFstR hn
    simp only [boolBitEnc, List.length_singleton] at hc
    rw [natListEnc_length_eq] at hc; dsimp only [L]; omega
  have hCarryOutLen : (scNatEnc (carryFold (0, res.1))).length ≤ gapStreamBits res.1 := by
    have hlen : ∀ (l : List ℕ) (p : ℕ),
        (scNatEnc (l.foldl (· + ·) p)).length ≤ (scNatEnc p).length + gapStreamBits l := by
      intro l; induction l with
      | nil => intro p; simp [gapStreamBits_nil]
      | cons g rest ih =>
        intro p; simp only [List.foldl_cons, gapStreamBits_cons]
        have hih := ih (p + g)
        have hadd := natEnc_length_add_le p g
        change (scNatEnc (p + g)).length ≤ max (scNatEnc p).length (scNatEnc g).length + 1 at hadd; omega
    have h0 : (scNatEnc 0).length = 0 := rfl
    have hc := hlen res.1 0
    change (scNatEnc (carryFold (0, res.1))).length ≤ (scNatEnc 0).length + gapStreamBits res.1 at hc
    rw [h0] at hc; omega
  have hCarry : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0) (TM2Spec.fst natListEnc natListEnc))
      tmCarryCounterSeq).timeOf res ≤ 420 * L := by
    have hc0 : (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0).timeOf res ≤ 8 * G + 10 := by
      rw [tm2Spec_const_timeOf]; omega
    have hp := ae_pair_time (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0)
      (TM2Spec.fst natListEnc natListEnc) res hc0 hFstR
    have hcc := tmCarryCounterSeq_time_le 0 res.1
    change tmCarryCounterSeq.timeOf (0, res.1) ≤ 58 * (0 + gapStreamBits res.1 + 1) at hcc
    refine le_trans (ae_comp_time _ tmCarryCounterSeq res hp hcc) ?_
    have h0 : (scNatEnc 0).length = 0 := rfl
    have hL1 : (listBitEnc scNatEnc res.1).length = 2 * gapStreamBits res.1 := natListEnc_length_eq res.1
    simp only [pairBitEnc_length, natListEnc_length_eq, hL1, h0]
    dsimp only [L]; omega
  have hConsBranch : (TM2Spec.comp
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0) (TM2Spec.fst natListEnc natListEnc)) tmCarryCounterSeq)
        (TM2Spec.snd natListEnc natListEnc))
      (tmListCons natEnc)).timeOf res ≤ 1900 * L := by
    have hp := ae_pair_time _ (TM2Spec.snd natListEnc natListEnc) res hCarry hSndR
    have hcs := tmListCons_timeOf_le natEnc (carryFold (0, res.1), res.2)
    have hL2 : (listBitEnc natEnc res.2).length = 2 * gapStreamBits res.2 := natListEnc_length_eq res.2
    have hLcons : (listBitEnc natEnc (carryFold (0, res.1) :: res.2)).length =
        2 * (scNatEnc (carryFold (0, res.1))).length + 2 + 2 * gapStreamBits res.2 := by
      change (natListEnc (carryFold (0, res.1) :: res.2)).length = _
      rw [natListEnc_length_eq, gapStreamBits_cons]; omega
    refine le_trans (ae_comp_time _ (tmListCons natEnc) res hp hcs) ?_
    simp only [pairBitEnc_length, natEnc_eq_scNatEnc, natListEnc_length_eq, hL2, hLcons]
    dsimp only [L]; omega
  have hNilBranch : (tmListNil (pairBitEnc natListEnc natListEnc) natEnc).timeOf res ≤ 8 * G + 10 := by
    have := tmListNil_timeOf_le (pairBitEnc natListEnc natListEnc) natEnc res; omega
  have hPost : (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.fst natListEnc natListEnc) (tmListIsNil natEnc))
      (tmListNil (pairBitEnc natListEnc natListEnc) natEnc)
      (TM2Spec.comp
        (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0) (TM2Spec.fst natListEnc natListEnc)) tmCarryCounterSeq)
          (TM2Spec.snd natListEnc natListEnc))
        (tmListCons natEnc))).timeOf res ≤ 4200 * L := by
    refine le_trans (ae_cond_time _ _ _ res hTestR (tBranch := 1900 * L) (by split_ifs <;> omega)) ?_
    have hOut : (listBitEnc natEnc (if res.1.isEmpty = true then [] else carryFold (0, res.1) :: res.2)).length ≤ 2 * G + 2 := by
      split_ifs
      · simp [listBitEnc]
      · change (natListEnc _).length ≤ _; rw [natListEnc_length_eq, gapStreamBits_cons]; omega
    dsimp only [L]; omega
  dsimp only [tmScanRangeGapsRaw, TM2Spec.weaken]
  refine le_trans (ae_comp_time _ _ (α, (β, P)) hSlice hPost) ?_
  have hOutL : (natListEnc (if res.1.isEmpty = true then [] else carryFold (0, res.1) :: res.2)).length ≤ 2 * G + 2 := by
    split_ifs
    · simp [natListEnc, listBitEnc]
    · rw [natListEnc_length_eq, gapStreamBits_cons]; omega
  dsimp only [res] at hResL hOutL
  rw [hInL]; dsimp only [L]; omega

/-- **Amortized Space Bound of `tmScanRangeGapsRaw`:**
`O(|α| + |β| + gapStreamBits P + 1)`. -/
private theorem tmScanRangeGapsRaw_spaceOf_le (α β : ℕ) (P : List ℕ) :
    tmScanRangeGapsRaw.spaceOf (α, (β, P)) ≤
      1400 * ((scNatEnc α).length + (scNatEnc β).length + gapStreamBits P + 1) := by
  set a := (scNatEnc α).length
  set b := (scNatEnc β).length
  set G := gapStreamBits P
  set L := a + b + G + 1
  have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
  have hβPL : (pairBitEnc natEnc natListEnc (β, P)).length = 2 * b + 2 + 2 * G := by
    rw [pairBitEnc_length, natEnc_eq_scNatEnc, hPL]
  have hInL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (α, (β, P))).length =
      2 * a + 2 * b + 2 * G + 4 := by
    simp only [pairBitEnc_length, natEnc_eq_scNatEnc, hβPL]; omega
  have hbα_len : (if α = 0 then [] else (counterFold (α - 1, P)).2).length ≤ G := by
    split_ifs
    · simp
    · change (counterFoldAux (α - 1) P).2.length ≤ G
      rw [counterFoldAux_bits_length]; exact length_le_gapStreamBits P
  have hbβ_len : (if β = 0 then [] else (counterFold (β - 1, P)).2).length ≤ G := by
    split_ifs
    · simp
    · change (counterFoldAux (β - 1) P).2.length ≤ G
      rw [counterFoldAux_bits_length]; exact length_le_gapStreamBits P
  have hFst : (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)).spaceOf (α, (β, P)) ≤ 6 * L + 6 := by
    simp only [tm2Spec_fst_spaceOf, natEnc_eq_scNatEnc, hβPL]; dsimp only [L]; omega
  have hSnd : (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)).spaceOf (α, (β, P)) ≤ 8 * L + 10 := by
    simp only [tm2Spec_snd_spaceOf, natEnc_eq_scNatEnc, hβPL]; dsimp only [L]; omega
  have hP : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc)).spaceOf (α, (β, P)) ≤ 35 * L := by
    have hs2 : (TM2Spec.snd natEnc natListEnc).spaceOf (β, P) ≤ 2 * b + 6 * G + 3 := by
      simp only [tm2Spec_snd_spaceOf, natEnc_eq_scNatEnc, hPL]; omega
    have hc := ae_comp_space (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc) (α, (β, P)) hSnd hs2
    simp only [hInL, hβPL, hPL] at hc; dsimp only [L] at *; omega
  have hBα : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc))
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc)))
      tmBorrowBits).spaceOf (α, (β, P)) ≤ 380 * L := by
    have hp := ae_pair_space (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)) _ (α, (β, P)) hFst hP
    simp only [hInL, hPL, natEnc_eq_scNatEnc] at hp
    have hb1 : tmBorrowBits.spaceOf (α, P) ≤ 280 * L := by
      have := tmBorrowBits_spaceOf_le α P; dsimp only [L]; omega
    have hc := ae_comp_space _ tmBorrowBits (α, (β, P)) hp hb1
    simp only [hInL, pairBitEnc_length, natEnc_eq_scNatEnc, hPL, listBitEnc_bool_length] at hc
    dsimp only [L] at *; omega
  have hBβ : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits).spaceOf (α, (β, P)) ≤ 330 * L := by
    have hb2 : tmBorrowBits.spaceOf (β, P) ≤ 280 * L := by
      have := tmBorrowBits_spaceOf_le β P; dsimp only [L]; omega
    have hc := ae_comp_space (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits (α, (β, P)) hSnd hb2
    simp only [hInL, hβPL, listBitEnc_bool_length] at hc; dsimp only [L] at *; omega
  have hPair2 : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits)
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc))).spaceOf (α, (β, P)) ≤ 400 * L := by
    have hp := ae_pair_space _ _ (α, (β, P)) hBβ hP
    simp only [hInL, listBitEnc_bool_length, hPL] at hp; dsimp only [L] at *; omega
  have hPair1 : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc))
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc))) tmBorrowBits)
      (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits)
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc)))).spaceOf (α, (β, P)) ≤ 840 * L := by
    have hp := ae_pair_space _ _ (α, (β, P)) hBα hPair2
    simp only [hInL, listBitEnc_bool_length, pairBitEnc_length, hPL] at hp
    dsimp only [L] at *; omega
  let res := sliceByBitsAux []
    (if α = 0 then [] else (counterFold (α - 1, P)).2)
    (if β = 0 then [] else (counterFold (β - 1, P)).2) P
  have hres_bits : gapStreamBits res.1 + gapStreamBits res.2 ≤ G := by
    have := gapStreamBits_sliceByBitsAux_le []
      (if α = 0 then [] else (counterFold (α - 1, P)).2)
      (if β = 0 then [] else (counterFold (β - 1, P)).2) P
    simpa [res, gapStreamBits_nil] using this
  have hResL : (pairBitEnc natListEnc natListEnc res).length ≤ 4 * G + 2 := by
    rw [pairBitEnc_length, natListEnc_length_eq, natListEnc_length_eq]; omega
  have hSl : tmSliceByBits.spaceOf (if α = 0 then [] else (counterFold (α - 1, P)).2,
      (if β = 0 then [] else (counterFold (β - 1, P)).2, P)) ≤ 62 * L := by
    have := tmSliceByBits_spaceOf_le
      (if α = 0 then [] else (counterFold (α - 1, P)).2)
      (if β = 0 then [] else (counterFold (β - 1, P)).2) P
    dsimp only [L]; omega
  have hSlice : (TM2Spec.comp
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc))
          (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc))) tmBorrowBits)
        (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) tmBorrowBits)
          (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)) (TM2Spec.snd natEnc natListEnc))))
      tmSliceByBits).spaceOf (α, (β, P)) ≤ 980 * L := by
    refine le_trans (ae_comp_space _ tmSliceByBits (α, (β, P)) hPair1 hSl) ?_
    simp only [hInL, pairBitEnc_length, listBitEnc_bool_length, hPL]
    dsimp only [res] at hResL; rw [pairBitEnc_length] at hResL; dsimp only [L] at *; omega
  have hFstR : (TM2Spec.fst natListEnc natListEnc).spaceOf res ≤ 8 * G + 3 := by
    rw [tm2Spec_fst_spaceOf, natListEnc_length_eq, natListEnc_length_eq]; omega
  have hSndR : (TM2Spec.snd natListEnc natListEnc).spaceOf res ≤ 6 * G + 3 := by
    rw [tm2Spec_snd_spaceOf, natListEnc_length_eq, natListEnc_length_eq]; omega
  have hTestR : (TM2Spec.comp (TM2Spec.fst natListEnc natListEnc) (tmListIsNil natEnc)).spaceOf res ≤ 25 * L := by
    have hn := tmListIsNil_spaceOf_le natEnc res.1
    rw [show listBitEnc natEnc res.1 = natListEnc res.1 from rfl, natListEnc_length_eq] at hn
    have hc := ae_comp_space (TM2Spec.fst natListEnc natListEnc) (tmListIsNil natEnc) res hFstR hn
    simp only [boolBitEnc, List.length_singleton] at hc
    rw [natListEnc_length_eq] at hc; dsimp only [L]; omega
  have hCarryOutLen : (scNatEnc (carryFold (0, res.1))).length ≤ gapStreamBits res.1 := by
    have hlen : ∀ (l : List ℕ) (p : ℕ),
        (scNatEnc (l.foldl (· + ·) p)).length ≤ (scNatEnc p).length + gapStreamBits l := by
      intro l; induction l with
      | nil => intro p; simp [gapStreamBits_nil]
      | cons g rest ih =>
        intro p; simp only [List.foldl_cons, gapStreamBits_cons]
        have hih := ih (p + g)
        have hadd := natEnc_length_add_le p g
        change (scNatEnc (p + g)).length ≤ max (scNatEnc p).length (scNatEnc g).length + 1 at hadd; omega
    have h0 : (scNatEnc 0).length = 0 := rfl
    have hc := hlen res.1 0
    change (scNatEnc (carryFold (0, res.1))).length ≤ (scNatEnc 0).length + gapStreamBits res.1 at hc
    rw [h0] at hc; omega
  have hCarrySp : tmCarryCounterSeq.spaceOf (0, res.1) ≤ 6 * G + 4 := by
    change 2 * (scNatEnc (carryFold (0, res.1))).length + 0 + 1 +
      (pairBitEnc scNatEnc (listBitEnc scNatEnc) (0, res.1)).length +
      (scNatEnc (carryFold (0, res.1))).length ≤ _
    rw [pairBitEnc_length]
    change 2 * (scNatEnc (carryFold (0, res.1))).length + 0 + 1 +
      (2 * 0 + 2 + (natListEnc res.1).length) + (scNatEnc (carryFold (0, res.1))).length ≤ _
    rw [natListEnc_length_eq]; omega
  have hCarry : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0) (TM2Spec.fst natListEnc natListEnc))
      tmCarryCounterSeq).spaceOf res ≤ 55 * L := by
    have hc0 : (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0).spaceOf res ≤ 4 * G + 3 := by
      rw [tm2Spec_const_spaceOf]; change (pairBitEnc natListEnc natListEnc res).length + 0 + 1 ≤ _; omega
    have hp := ae_pair_space (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0)
      (TM2Spec.fst natListEnc natListEnc) res hc0 hFstR
    refine le_trans (ae_comp_space _ tmCarryCounterSeq res hp hCarrySp) ?_
    have h0 : (scNatEnc 0).length = 0 := rfl
    have hL1 : (listBitEnc scNatEnc res.1).length = 2 * gapStreamBits res.1 := natListEnc_length_eq res.1
    simp only [pairBitEnc_length, natListEnc_length_eq, hL1, h0]
    dsimp only [L]; omega
  have hConsBranch : (TM2Spec.comp
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0) (TM2Spec.fst natListEnc natListEnc)) tmCarryCounterSeq)
        (TM2Spec.snd natListEnc natListEnc))
      (tmListCons natEnc)).spaceOf res ≤ 120 * L := by
    have hp := ae_pair_space _ (TM2Spec.snd natListEnc natListEnc) res hCarry hSndR
    have hcs := tmListCons_spaceOf_le natEnc (carryFold (0, res.1), res.2)
    have hL2 : (listBitEnc natEnc res.2).length = 2 * gapStreamBits res.2 := natListEnc_length_eq res.2
    have hLcons : (listBitEnc natEnc (carryFold (0, res.1) :: res.2)).length =
        2 * (scNatEnc (carryFold (0, res.1))).length + 2 + 2 * gapStreamBits res.2 := by
      change (natListEnc (carryFold (0, res.1) :: res.2)).length = _
      rw [natListEnc_length_eq, gapStreamBits_cons]; omega
    refine le_trans (ae_comp_space _ (tmListCons natEnc) res hp hcs) ?_
    simp only [pairBitEnc_length, natEnc_eq_scNatEnc, natListEnc_length_eq, hL2, hLcons]
    dsimp only [L]; omega
  have hNilBranch : (tmListNil (pairBitEnc natListEnc natListEnc) natEnc).spaceOf res ≤ 4 * G + 3 := by
    have := tmListNil_spaceOf_le (pairBitEnc natListEnc natListEnc) natEnc res; omega
  have hPost : (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.fst natListEnc natListEnc) (tmListIsNil natEnc))
      (tmListNil (pairBitEnc natListEnc natListEnc) natEnc)
      (TM2Spec.comp
        (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc natListEnc natListEnc) scNatEnc 0) (TM2Spec.fst natListEnc natListEnc)) tmCarryCounterSeq)
          (TM2Spec.snd natListEnc natListEnc))
        (tmListCons natEnc))).spaceOf res ≤ 180 * L := by
    refine le_trans (ae_cond_space _ _ _ res hTestR (sBranch := 120 * L) (by split_ifs <;> omega)) ?_
    have hOut : (listBitEnc natEnc (if res.1.isEmpty = true then [] else carryFold (0, res.1) :: res.2)).length ≤ 2 * G + 2 := by
      split_ifs
      · simp [listBitEnc]
      · change (natListEnc _).length ≤ _; rw [natListEnc_length_eq, gapStreamBits_cons]; omega
    dsimp only [L]; omega
  dsimp only [tmScanRangeGapsRaw, TM2Spec.weaken]
  refine le_trans (ae_comp_space _ _ (α, (β, P)) hSlice hPost) ?_
  have hOutL : (natListEnc (if res.1.isEmpty = true then [] else carryFold (0, res.1) :: res.2)).length ≤ 2 * G + 2 := by
    split_ifs
    · simp [natListEnc, listBitEnc]
    · rw [natListEnc_length_eq, gapStreamBits_cons]; omega
  dsimp only [res] at hResL hOutL
  rw [hInL]; dsimp only [L]; omega

noncomputable def tmScanRangeGaps :
    TM2Spec (pairBitEnc natEnc (pairBitEnc natEnc natListEnc)) natListEnc
      (fun p => scanRangeGaps p.1 p.2.1 p.2.2) :=
  tmScanRangeGapsRaw.weaken (fun _ => rfl)
    (fun p => 460000 * ((scNatEnc p.1).length + (scNatEnc p.2.1).length + gapStreamBits p.2.2 + 1))
    (fun p => 1400 * ((scNatEnc p.1).length + (scNatEnc p.2.1).length + gapStreamBits p.2.2 + 1))
    (fun ⟨α, β, P⟩ => tmScanRangeGapsRaw_timeOf_le α β P)
    (fun ⟨α, β, P⟩ => tmScanRangeGapsRaw_spaceOf_le α β P)

theorem tmScanRangeGaps_timeOf_le (α β : ℕ) (P : List ℕ) :
    tmScanRangeGaps.timeOf (α, (β, P)) ≤
      460000 * ((scNatEnc α).length + (scNatEnc β).length + gapStreamBits P + 1) :=
  le_rfl

theorem tmScanRangeGaps_spaceOf_le (α β : ℕ) (P : List ℕ) :
    tmScanRangeGaps.spaceOf (α, (β, P)) ≤
      1400 * ((scNatEnc α).length + (scNatEnc β).length + gapStreamBits P + 1) :=
  le_rfl

/-! ### 3.6 Linear-Pass Gap Encoder (`tmGapEncode`) & Generic Context FlatMap (`tmFlatMapCtx`) -/

private lemma gapStreamBits_gapEncodeAux_le : ∀ (prev : ℕ) (xs : List ℕ),
    gapStreamBits (gapEncodeAux prev xs) ≤ gapStreamBits xs
  | _, [] => le_rfl
  | prev, x :: xs => by
    simp only [gapEncodeAux, gapStreamBits_cons]
    have h1 : (scNatEnc (x - prev)).length ≤ (scNatEnc x).length :=
      scNatEnc_length_mono (Nat.sub_le x prev)
    have h2 := gapStreamBits_gapEncodeAux_le x xs
    omega

lemma gapStreamBits_gapEncode_le (xs : List ℕ) :
    gapStreamBits (gapEncode xs) ≤ gapStreamBits xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs =>
    simp only [gapEncode, gapStreamBits_cons]
    have := gapStreamBits_gapEncodeAux_le x xs
    omega

/-- Reversed linear-pass gap encoder `xs ↦ (natListEnc (gapEncode xs)).reverse` calling `tmNatSub`. -/
private noncomputable def tmGapEncodeRev :
    TM2Spec natListEnc (fun xs => (natListEnc xs).reverse) gapEncode := by
  let M := tmNatSub
  let subs : Unit → FinTM2 := fun _ => M.tm
  let _ := M.tm.kDecidableEq
  let _ := M.tm.kFin
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp1)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp2)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kOut)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inr ⟨(), M.tm.k₀⟩)) :=
    ⟨M.inputAlphabet.symm false⟩
  let slT1 : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp1)) :=
    fhSl.liftFamEquiv (Equiv.refl Bool)
  let slT2 : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp2)) :=
    fhSl.liftFamEquiv (Equiv.refl Bool)
  let slSubIn : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inr ⟨(), M.tm.k₀⟩)) :=
    fhSl.liftFamEquiv M.inputAlphabet
  -- Copy `kTmp2` (reversed `x`) simultaneously to `kTmp1` (forward `x`) and doubled onto `M.k₀`
  let dblSaveProg : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (.act (.pop (.inl .kTmp2) (fun v o => ((o, v.1.2), v.2)) .done))
      (.loop (fun v => v.1.1.isSome)
        (.act (.push (.inl .kTmp1) (fun v => v.1.1.getD false)
          (.push (.inr ⟨(), M.tm.k₀⟩) (fun v => M.inputAlphabet.symm (v.1.1.getD false))
            (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
              (.pop (.inl .kTmp2) (fun v o => ((o, v.1.2), v.2)) .done))))))
  let revT1Prog : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (transferMapStackProg (.inl PairMergeK.kTmp1) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slT1)
    (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₀⟩) (.inl PairMergeK.kTmp2) M.inputAlphabet slSubIn)
          (transferMapStackProg (.inl PairMergeK.kTmp2) (.inl PairMergeK.kTmp1) _root_.id slT2))
  let loopBody : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (famDecodeDoubleProg (subs := subs) .kIn .kTmp2)
    (.seq (transferMapStackProg (.inl PairMergeK.kTmp1) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slT1)
    (.seq (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
                  (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done)))
    (.seq dblSaveProg
    (.seq (runFamilyProg subs ())
    (.seq (famEmitDoubleRevProg (subs := subs) (.inr ⟨(), M.tm.k₁⟩) .kOut M.outputAlphabet)
    (.seq revT1Prog
          (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done))))))))
  let nonEmptyProg : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (famDecodeDoubleProg (subs := subs) .kIn .kTmp2)
    (.seq (dupMapStackProg (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) (.inl PairMergeK.kTmp1)
            M.inputAlphabet.invFun _root_.id slT2)
    (.seq (famEmitDoubleRevProg (subs := subs) (.inr ⟨(), M.tm.k₀⟩) .kOut M.inputAlphabet)
    (.seq revT1Prog
    (.seq (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done))
    (.seq (.loop (fun v => v.1.2.1) loopBody)
          (clearStackProg (.inl PairMergeK.kTmp1) slT1))))))
  let prog : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done))
      (.cond (fun v => v.1.2.1) nonEmptyProg (.act (.load (fun v => (fhInit, v.2)) .done)))
  refine TM2Spec.of_stackProg
    (K := FamK PairMergeK subs) (Γ := FamΓ (fun _ : PairMergeK => Bool) subs)
    (σ := Famσ FamHostσ subs) (P := Unit)
    natListEnc (fun xs => (natListEnc xs).reverse) gapEncode
    (.inl .kIn) (.inl .kOut) (fhInit, none) (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨famDecodeDoubleProg_noPush PairMergeK.kIn PairMergeK.kTmp2 PairMergeK.kIn (by decide),
      ⟨dupMapStackProg_noPush _ _ _ _ (by simp) (by decide) _ _ _,
      ⟨famEmitDoubleRevProg_noPush (.inr ⟨(), M.tm.k₀⟩) PairMergeK.kOut PairMergeK.kIn _ (by decide),
      ⟨⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
         transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩,
      ⟨trivial,
      ⟨⟨famDecodeDoubleProg_noPush PairMergeK.kIn PairMergeK.kTmp2 PairMergeK.kIn (by decide),
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨⟨by simp, ⟨by simp, trivial⟩⟩,
        ⟨⟨trivial, ⟨by decide, ⟨by simp, ⟨by simp, trivial⟩⟩⟩⟩,
        ⟨runFamilyProg_noPush subs () PairMergeK.kIn,
        ⟨famEmitDoubleRevProg_noPush (.inr ⟨(), M.tm.k₁⟩) PairMergeK.kOut PairMergeK.kIn _ (by decide),
        ⟨⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
          ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
           transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩,
         trivial⟩⟩⟩⟩⟩⟩⟩,
       clearStackProg_noPush (P := Unit) _ _ _⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨famDecodeDoubleProg_noPop PairMergeK.kIn PairMergeK.kTmp2 PairMergeK.kOut (by decide),
      ⟨dupMapStackProg_noPop _ _ _ _ (by decide) _ _ _,
      ⟨famEmitDoubleRevProg_noPop (.inr ⟨(), M.tm.k₀⟩) PairMergeK.kOut PairMergeK.kOut _ (by simp),
      ⟨⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
         transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩,
      ⟨trivial,
      ⟨⟨famDecodeDoubleProg_noPop PairMergeK.kIn PairMergeK.kTmp2 PairMergeK.kOut (by decide),
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨trivial,
        ⟨⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩,
        ⟨runFamilyProg_noPop subs () PairMergeK.kOut,
        ⟨famEmitDoubleRevProg_noPop (.inr ⟨(), M.tm.k₁⟩) PairMergeK.kOut PairMergeK.kOut _ (by simp),
        ⟨⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
          ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
           transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩,
         trivial⟩⟩⟩⟩⟩⟩⟩,
       clearStackProg_noPop (P := Unit) _ _ (by decide) _⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
    (fun xs => 300 * gapStreamBits xs + 30)
    0
    (fun xs => 30 * gapStreamBits xs + 30)
    (fun xs => ?_)
  set B : ℕ := 30 * gapStreamBits xs + 30
  have htot_halt : ∀ l : List (M.tm.Γ M.tm.k₁), totalSubSpace M.tm (haltList M.tm l).stk = l.length := by
    intro l; unfold totalSubSpace
    rw [Finset.sum_eq_single M.tm.k₁ (fun k _ hk => by simp [haltList, hk]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [haltList]
  have htot_init : ∀ l : List (M.tm.Γ M.tm.k₀), totalSubSpace M.tm (initList M.tm l).stk = l.length := by
    intro l; unfold totalSubSpace
    rw [Finset.sum_eq_single M.tm.k₀ (fun k _ hk => by simp [initList, hk]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [initList]
  have hrev_spec : ∀ (sIn sOut l : List Bool), l.length ≤ B →
      RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog) revT1Prog
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => sIn | .kTmp1 => l | .kTmp2 => [] | .kOut => sOut)
          (emptyFamStk subs)⟩
        (6 * l.length + 6) 0 B
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => sIn | .kTmp1 => l.reverse | .kTmp2 => [] | .kOut => sOut)
          (emptyFamStk subs)⟩ := by
    intro sIn sOut l hBl
    let a0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs (fun k => match k with | .kIn => sIn | .kTmp1 => l | .kTmp2 => [] | .kOut => sOut) (emptyFamStk subs)⟩
    let a1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => [] | .kOut => sOut)
        (Function.update (emptyFamStk subs) () (initList M.tm (l.reverse.map M.inputAlphabet.invFun)).stk)⟩
    let a2 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => l | .kOut => sOut) (emptyFamStk subs)⟩
    let a3 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs (fun k => match k with | .kIn => sIn | .kTmp1 => l.reverse | .kTmp2 => [] | .kOut => sOut) (emptyFamStk subs)⟩
    have r1 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (transferMapStackProg (.inl PairMergeK.kTmp1) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slT1) a0 (2 * l.length + 2) 0 B a1 := by
      have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut) (body := fun _ => prog)
        (.inl PairMergeK.kTmp1) (.inr ⟨(), M.tm.k₀⟩) (by simp) M.inputAlphabet.invFun slT1 a0
      have hcond : ((Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) ≠ .inl .kIn ∧ (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) ≠ .inl .kOut) ∨
          (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) = .inl .kIn ∨ (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) = .inl .kOut := .inl ⟨by decide, by decide⟩
      have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) a0 ≤ B := by
        rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace]; omega
      have hl : (a0.stk (.inl .kTmp1)).length = l.length := rfl
      simp only [hcond, ↓reduceIte, add_zero, hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k with
      | inl j => cases j <;> simp [a0, combineFamStk, Function.update]
      | inr p =>
        rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₀
        · subst hj; simp [a0, combineFamStk, Function.update, initList, emptyFamStk, List.map_reverse]
        · simp [a0, combineFamStk, Function.update, initList, emptyFamStk, hj]
    have r2 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (transferMapStackProg (.inr ⟨(), M.tm.k₀⟩) (.inl PairMergeK.kTmp2) M.inputAlphabet slSubIn) a1 (2 * l.length + 2) 0 B a2 := by
      have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut) (body := fun _ => prog)
        (.inr ⟨(), M.tm.k₀⟩) (.inl PairMergeK.kTmp2) (by simp) M.inputAlphabet slSubIn a1
      have hcond : ((Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) ≠ .inl .kIn ∧ (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) ≠ .inl .kOut) ∨
          (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) = .inl .kIn ∨ (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) = .inl .kOut := .inl ⟨by simp, by simp⟩
      have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) a1 ≤ B := by
        rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp; omega
      have hl : (a1.stk (.inr ⟨(), M.tm.k₀⟩)).length = l.length := by simp [a1, combineFamStk, Function.update, initList]
      simp only [hcond, ↓reduceIte, add_zero, hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k with
      | inl j => cases j <;> simp [a1, combineFamStk, Function.update, initList, List.map_map]
      | inr p =>
        rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₀
        · subst hj; simp [combineFamStk, Function.update, emptyFamStk]
        · simp [a1, combineFamStk, Function.update, initList, emptyFamStk, hj]
    have r3 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (transferMapStackProg (.inl PairMergeK.kTmp2) (.inl PairMergeK.kTmp1) _root_.id slT2) a2 (2 * l.length + 2) 0 B a3 := by
      have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut) (body := fun _ => prog)
        (.inl PairMergeK.kTmp2) (.inl PairMergeK.kTmp1) (by decide) _root_.id slT2 a2
      have hcond : ((Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kIn ∧ (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kOut) ∨
          (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) = .inl .kIn ∨ (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) = .inl .kOut := .inl ⟨by decide, by decide⟩
      have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) a2 ≤ B := by
        rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace]; omega
      have hl : (a2.stk (.inl .kTmp2)).length = l.length := rfl
      simp only [hcond, ↓reduceIte, add_zero, hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k with
      | inl j => cases j <;> simp [a2, combineFamStk, Function.update]
      | inr p => simp [a2, combineFamStk, Function.update]
    exact (r1.seq (r2.seq r3)).mono (by omega) (by simp) (by simp)
  have hdbl_spec : ∀ (sIn sOut l1 l2 : List Bool), 3 * l1.length + l2.length ≤ B →
      RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog) dblSaveProg
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => l1.reverse | .kOut => sOut)
          (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
        (2 * l1.length + 2) 0 B
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => sIn | .kTmp1 => l1 | .kTmp2 => [] | .kOut => sOut)
          (Function.update (emptyFamStk subs) ()
            (initList M.tm ((doubleBits l1 ++ l2).map M.inputAlphabet.invFun)).stk)⟩ := by
    intro sIn sOut l1 l2 hBl
    let stepA : Action (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      .push (.inl .kTmp1) (fun v => v.1.1.getD false)
        (.push (.inr ⟨(), M.tm.k₀⟩) (fun v => M.inputAlphabet.symm (v.1.1.getD false))
          (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
            (.pop (.inl .kTmp2) (fun v o => ((o, v.1.2), v.2)) .done)))
    have hloop : ∀ (bs acc1 acc2 : List Bool),
        acc1.length + 3 * bs.length + acc2.length ≤ 3 * l1.length + l2.length →
        RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (.loop (fun v => v.1.1.isSome) (.act stepA))
          ⟨((bs.head?, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => acc1 | .kTmp2 => bs.tail | .kOut => sOut)
            (Function.update (emptyFamStk subs) () (initList M.tm (acc2.map M.inputAlphabet.invFun)).stk)⟩
          (2 * bs.length + 1) 0 B
          ⟨(fhInit, none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => bs.reverse ++ acc1 | .kTmp2 => [] | .kOut => sOut)
            (Function.update (emptyFamStk subs) ()
              (initList M.tm ((doubleBits bs.reverse ++ acc2).map M.inputAlphabet.invFun)).stk)⟩ := by
      intro bs
      induction bs with
      | nil =>
        intro acc1 acc2 hle
        simpa [fhInit, doubleBits] using
          (RunsWithin.loop_false (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
            (body := fun _ => prog) (f := fun v => v.1.1.isSome) (p := .act stepA) rfl).mono
            le_rfl le_rfl (by
              rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp at hle ⊢; omega)
      | cons b rest ih =>
        intro acc1 acc2 hle
        let stA : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨((some b, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => acc1 | .kTmp2 => rest | .kOut => sOut)
            (Function.update (emptyFamStk subs) () (initList M.tm (acc2.map M.inputAlphabet.invFun)).stk)⟩
        let stB : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨((rest.head?, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => b :: acc1 | .kTmp2 => rest.tail | .kOut => sOut)
            (Function.update (emptyFamStk subs) () (initList M.tm ((false :: b :: acc2).map M.inputAlphabet.invFun)).stk)⟩
        have hrun : stepA.run stA = stB := by
          dsimp only [stepA, Action.run, stA]
          have hne1 : (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by simp
          have hne2 : (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kTmp1 := by decide
          rw [Function.update_of_ne hne1, Function.update_of_ne hne1, Function.update_of_ne hne2]
          simp only [combineFamStk, Option.getD_some]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | inl j => cases j <;> simp [combineFamStk, Function.update]
          | inr p =>
            rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₀
            · subst hj; simp [combineFamStk, Function.update, initList]
            · simp [combineFamStk, Function.update, initList, hj]
        have r1 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog) (.act stepA) stA 1 0 B stB := by
          rw [← hrun]
          exact RunsWithin.act_le _ stA
            (by rw [pmWorkSpace]; simp only [Function.update_self]; dsimp only [subs]; rw [htot_init]; simp at hle ⊢; omega)
            (by rw [hrun, pmWorkSpace]; simp only [Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [List.length_tail] at hle ⊢; omega)
        have rRest := ih (b :: acc1) (false :: b :: acc2) (by simp at hle ⊢; omega)
        have happ1 : rest.reverse ++ (b :: acc1) = (b :: rest).reverse ++ acc1 := by simp
        have happ2 : doubleBits rest.reverse ++ (false :: b :: acc2) = doubleBits (b :: rest).reverse ++ acc2 := by
          simp [List.reverse_cons, doubleBits_append, doubleBits, List.append_assoc]
        rw [happ1, happ2] at rRest
        simpa [stA] using (RunsWithin.loop_true (f := fun v => v.1.1.isSome) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
    let st0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => l1.reverse | .kOut => sOut)
        (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
    let st1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨((l1.reverse.head?, false, false), none), combineFamStk subs (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => l1.reverse.tail | .kOut => sOut)
        (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
    have hst1 : (Action.pop (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) (fun v o => ((o, v.1.2), v.2)) .done).run st0 = st1 := by
      dsimp only [Action.run, st0, st1, fhInit]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k with
      | inl j => cases j <;> simp [combineFamStk, Function.update]
      | inr p => simp [combineFamStk, Function.update]
    have r0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.act (.pop (.inl .kTmp2) (fun v o => ((o, v.1.2), v.2)) .done)) st0 1 0 B st1 := by
      rw [← hst1]
      exact RunsWithin.act_le _ st0
        (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp; omega)
        (by rw [hst1, pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp; omega)
    have rL := hloop l1.reverse [] l2 (by simp)
    simpa [dblSaveProg, stepA, st0, List.reverse_reverse] using (r0.seq rL).mono (by simp; omega) (by simp) (by simp)
  -- Main loop induction over `rem : List ℕ`
  have hmain : ∀ (rem : List ℕ) (prev : ℕ) (outAcc : List Bool),
      (scNatEnc prev).length + 1 + gapStreamBits rem ≤ gapStreamBits xs →
      RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.loop (fun v => v.1.2.1) loopBody)
        ⟨((none, (natListEnc rem).head?.isSome, false), none), combineFamStk subs
          (fun k => match k with | .kIn => natListEnc rem | .kTmp1 => (scNatEnc prev).reverse | .kTmp2 => [] | .kOut => outAcc)
          (emptyFamStk subs)⟩
        (260 * gapStreamBits rem + 110 * ((scNatEnc prev).length + 1) + 1) 0 B
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with
            | .kIn => [] | .kTmp1 => (scNatEnc (rem.getLastD prev)).reverse | .kTmp2 => []
            | .kOut => (natListEnc (gapEncodeAux prev rem)).reverse ++ outAcc)
          (emptyFamStk subs)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro prev outAcc hle
      simpa [natListEnc, listBitEnc, gapEncodeAux, fhInit] using
        (RunsWithin.loop_false (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
          (body := fun _ => prog) (f := fun v => v.1.2.1) (p := loopBody) rfl).mono
          (by simp [gapStreamBits]) le_rfl (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
    | cons x tail ih =>
      intro prev outAcc hle
      rw [gapStreamBits_cons] at hle
      have hhead : (natListEnc (x :: tail)).head?.isSome = true := by
        cases h : natListEnc (x :: tail) with
        | nil => exfalso; have h1 : (natListEnc (x :: tail)).length = 0 := by rw [h]; rfl
                 rw [natListEnc_length_eq, gapStreamBits_cons] at h1; omega
        | cons _ _ => rfl
      let st0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((none, true, false), none), combineFamStk subs
          (fun k => match k with | .kIn => natListEnc (x :: tail) | .kTmp1 => (scNatEnc prev).reverse | .kTmp2 => [] | .kOut => outAcc)
          (emptyFamStk subs)⟩
      let st1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => natListEnc tail | .kTmp1 => (scNatEnc prev).reverse | .kTmp2 => (scNatEnc x).reverse | .kOut => outAcc)
          (emptyFamStk subs)⟩
      have rDec : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (famDecodeDoubleProg (subs := subs) .kIn .kTmp2) st0 (2 * (scNatEnc x).length + 4) 0 B st1 := by
        have hr := famDecodeDoubleProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut) (body := fun _ => prog)
          (subs := subs) .kIn .kTmp2 (by decide) (none, true, false)
          (fun k => match k with | .kIn => natListEnc (x :: tail) | .kTmp1 => (scNatEnc prev).reverse | .kTmp2 => [] | .kOut => outAcc)
          (emptyFamStk subs) (scNatEnc x) (natListEnc tail) rfl B
          (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | inr p => rfl
        | inl j => cases j <;> simp [combineFamStk, Function.update]
      let st2 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => natListEnc tail | .kTmp1 => [] | .kTmp2 => (scNatEnc x).reverse | .kOut => outAcc)
          (Function.update (emptyFamStk subs) () (initList M.tm ((scNatEnc prev).map M.inputAlphabet.invFun)).stk)⟩
      have rMv : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl PairMergeK.kTmp1) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slT1)
          st1 (2 * (scNatEnc prev).length + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut) (body := fun _ => prog)
          (.inl PairMergeK.kTmp1) (.inr ⟨(), M.tm.k₀⟩) (by simp) M.inputAlphabet.invFun slT1 st1
        have hcond : ((Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) ≠ .inl .kIn ∧ (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) ≠ .inl .kOut) ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) = .inl .kIn ∨ (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) = .inl .kOut := .inl ⟨by decide, by decide⟩
        have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st1 ≤ B := by
          rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega
        have hl : (st1.stk (.inl .kTmp1)).length = (scNatEnc prev).length := by simp [st1, combineFamStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | inl j => cases j <;> simp [st1, combineFamStk, Function.update]
        | inr p =>
          rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₀
          · subst hj; simp [st1, combineFamStk, Function.update, initList, emptyFamStk]
          · simp [st1, combineFamStk, Function.update, initList, emptyFamStk, hj]
      let st3 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => natListEnc tail | .kTmp1 => [] | .kTmp2 => (scNatEnc x).reverse | .kOut => outAcc)
          (Function.update (emptyFamStk subs) () (initList M.tm (([true, false] ++ scNatEnc prev).map M.inputAlphabet.invFun)).stk)⟩
      have rSep : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
            (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done))) st2 1 0 B st3 := by
        have hrun : (Action.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
            (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done)).run st2 = st3 := by
          dsimp only [Action.run, st2, st3]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | inl j => simp [combineFamStk, Function.update]
          | inr p =>
            rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₀
            · subst hj; simp [combineFamStk, Function.update, initList]
            · simp [combineFamStk, Function.update, initList, hj]
        rw [← hrun]
        exact RunsWithin.act_le _ st2
          (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [B]; omega)
          (by rw [hrun, pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [B]; omega)
      let st4 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => natListEnc tail | .kTmp1 => scNatEnc x | .kTmp2 => [] | .kOut => outAcc)
          (Function.update (emptyFamStk subs) ()
            (initList M.tm ((pairBitEnc natEnc natEnc (x, prev)).map M.inputAlphabet.invFun)).stk)⟩
      have rDbl : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          dblSaveProg st3 (2 * (scNatEnc x).length + 2) 0 B st4 := by
        have hr := hdbl_spec (natListEnc tail) outAcc (scNatEnc x) ([true, false] ++ scNatEnc prev)
          (by simp [B]; omega)
        simpa [st3, st4, pairBitEnc, natEnc_eq_scNatEnc, List.append_assoc] using hr
      rcases M.runs (x, prev) with ⟨hM, hspM⟩
      have hMtime : M.timeOf (x, prev) ≤ 50 * ((scNatEnc x).length + (scNatEnc prev).length + 1) := by
        have := tmNatSub_timeOf_le (x, prev); simp only [natEnc_eq_scNatEnc] at this; change tmNatSub.timeOf (x, prev) ≤ _; omega
      have hMspace : M.spaceOf (x, prev) ≤ 25 * ((scNatEnc x).length + (scNatEnc prev).length + 1) := by
        have := tmNatSub_spaceOf_le (x, prev); simp only [natEnc_eq_scNatEnc] at this; change tmNatSub.spaceOf (x, prev) ≤ _; omega
      have hsubLen : (scNatEnc (x - prev)).length ≤ (scNatEnc x).length := scNatEnc_length_mono (Nat.sub_le x prev)
      let st5 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => natListEnc tail | .kTmp1 => scNatEnc x | .kTmp2 => [] | .kOut => outAcc)
          (Function.update (emptyFamStk subs) ()
            (haltList M.tm ((scNatEnc (x - prev)).map M.outputAlphabet.invFun)).stk)⟩
      have rRun : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (runFamilyProg subs ()) st4 (2 * M.timeOf (x, prev) + 2) 0 B st5 := by
        have hr := runFamilyProg_spec (K := PairMergeK) (Γ := fun _ => Bool) (σ := FamHostσ)
          subs () PairMergeK.kIn PairMergeK.kOut (fun _ => prog) fhInit
          (fun k => match k with | .kIn => natListEnc tail | .kTmp1 => scNatEnc x | .kTmp2 => [] | .kOut => outAcc)
          hM (fun i hi c hc => hspM i hi c hc)
        have hws0 : storeWorkSpace PairMergeK.kIn PairMergeK.kOut
            (⟨fhInit, fun k => match k with | .kIn => natListEnc tail | .kTmp1 => scNatEnc x | .kTmp2 => [] | .kOut => outAcc⟩ :
              Store (fun _ : PairMergeK => Bool) FamHostσ) = (scNatEnc x).length := by
          have hf : (Finset.univ.filter (fun k : PairMergeK => k ≠ PairMergeK.kIn ∧ k ≠ PairMergeK.kOut)) = {.kTmp1, .kTmp2} := by ext k; cases k <;> simp
          unfold storeWorkSpace; rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]; simp
        rw [hws0] at hr
        exact hr.mono le_rfl le_rfl (by dsimp only [B]; omega)
      let out1 := (doubleBits (scNatEnc (x - prev)) ++ [true, false]).reverse ++ outAcc
      let st6 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => natListEnc tail | .kTmp1 => scNatEnc x | .kTmp2 => [] | .kOut => out1)
          (emptyFamStk subs)⟩
      have rEm : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (famEmitDoubleRevProg (subs := subs) (.inr ⟨(), M.tm.k₁⟩) .kOut M.outputAlphabet)
          st5 (2 * (scNatEnc (x - prev)).length + 3) 0 B st6 := by
        have hr := famEmitDoubleRevProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut) (body := fun _ => prog)
          (subs := subs) (.inr ⟨(), M.tm.k₁⟩) (by simp) M.outputAlphabet st5 B
          (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_halt]; simp [B]; omega)
        have hl : (st5.stk (.inr ⟨(), M.tm.k₁⟩)).length = (scNatEnc (x - prev)).length := by
          simp [st5, combineFamStk, Function.update, haltList]
        have hmap : ((st5.stk (.inr ⟨(), M.tm.k₁⟩)).map M.outputAlphabet) = scNatEnc (x - prev) := by
          simp [st5, combineFamStk, Function.update, haltList, List.map_map]
        rw [hl, hmap] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | inl j => cases j <;> simp [st5, out1, combineFamStk, Function.update]
        | inr p =>
          rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₁
          · subst hj; simp [combineFamStk, Function.update, emptyFamStk]
          · simp [st5, combineFamStk, Function.update, haltList, emptyFamStk, hj]
      let st7 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => natListEnc tail | .kTmp1 => (scNatEnc x).reverse | .kTmp2 => [] | .kOut => out1)
          (emptyFamStk subs)⟩
      have rRev := hrev_spec (natListEnc tail) out1 (scNatEnc x) (by dsimp only [B]; omega)
      let st8 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((none, (natListEnc tail).head?.isSome, false), none), combineFamStk subs
          (fun k => match k with | .kIn => natListEnc tail | .kTmp1 => (scNatEnc x).reverse | .kTmp2 => [] | .kOut => out1)
          (emptyFamStk subs)⟩
      have rPk : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) st7 1 0 B st8 :=
        RunsWithin.act_le _ st7 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
          (by dsimp only [Action.run, st7]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
      have rRest := ih x out1 (by omega)
      have rAll := RunsWithin.loop_true (f := fun v => v.1.2.1) rfl
        (rDec.seq (rMv.seq (rSep.seq (rDbl.seq (rRun.seq (rEm.seq (rRev.seq rPk))))))) rRest
      have hout : (natListEnc (gapEncodeAux x tail)).reverse ++ out1 =
          (natListEnc (gapEncodeAux prev (x :: tail))).reverse ++ outAcc := by
        simp [out1, gapEncodeAux, natListEnc, listBitEnc, List.reverse_append, List.append_assoc]
      have hlast : tail.getLastD x = (x :: tail).getLastD prev := by cases tail <;> rfl
      rw [hout, hlast] at rAll
      rw [hhead]
      exact rAll.mono (by rw [gapStreamBits_cons]; omega) (by simp only [max_self, le_rfl]) (by simp only [max_self, le_rfl])
  -- Initial state & top-level dispatch on `xs = []` vs `xs = x₀ :: rest`
  have hinit_eq : initStore (K := FamK PairMergeK subs) (Γ := FamΓ (fun _ : PairMergeK => Bool) subs)
      (σ := Famσ FamHostσ subs) (.inl .kIn) (fhInit, none) ((natListEnc xs).map (Equiv.refl Bool)) =
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => natListEnc xs | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
        (emptyFamStk subs)⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k with
    | inl j => cases j <;> simp [combineFamStk]
    | inr p => simp [combineFamStk, emptyFamStk]
  have hhalt_eq : haltStore (K := FamK PairMergeK subs) (Γ := FamΓ (fun _ : PairMergeK => Bool) subs)
      (σ := Famσ FamHostσ subs) (.inl .kOut) (fhInit, none) ((natListEnc (gapEncode xs)).reverse.map (Equiv.refl Bool)) =
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => [] | .kTmp1 => [] | .kTmp2 => [] | .kOut => (natListEnc (gapEncode xs)).reverse)
        (emptyFamStk subs)⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k with
    | inl j => cases j <;> simp [combineFamStk]
    | inr p => simp [combineFamStk, emptyFamStk]
  rw [hinit_eq, hhalt_eq]
  cases xs with
  | nil =>
    let st0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => [] | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
        (emptyFamStk subs)⟩
    have rPk : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) st0 1 0 B st0 :=
      RunsWithin.act_le _ st0 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B])
        (by dsimp only [Action.run, st0, fhInit]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B])
    have rLd : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.act (.load (fun v => (fhInit, v.2)) .done)) st0 1 0 B st0 :=
      RunsWithin.act_le _ st0 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B])
        (by dsimp only [Action.run, st0, fhInit]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B])
    have rAll := rPk.seq (RunsWithin.cond_false (f := fun v => v.1.2.1) (p := nonEmptyProg) rfl rLd)
    simpa [prog, st0, gapEncode, natListEnc, listBitEnc, gapStreamBits] using
      rAll.mono (by simp) (by simp only [max_self, le_rfl]) (by simp only [max_self, le_rfl])
  | cons x₀ rest =>
    have hhead : (natListEnc (x₀ :: rest)).head?.isSome = true := by
      cases h : natListEnc (x₀ :: rest) with
      | nil => exfalso; have h1 : (natListEnc (x₀ :: rest)).length = 0 := by rw [h]; rfl
               rw [natListEnc_length_eq, gapStreamBits_cons] at h1; omega
      | cons _ _ => rfl
    have hlast_le : ∀ (l : List ℕ) (p : ℕ), (scNatEnc (l.getLastD p)).length ≤ (scNatEnc p).length + gapStreamBits l := by
      intro l
      induction l with
      | nil => intro p; simp [gapStreamBits]
      | cons y ys ih =>
        intro p
        have hgl : (y :: ys).getLastD p = ys.getLastD y := by cases ys <;> rfl
        rw [hgl, gapStreamBits_cons]
        have := ih y; omega
    let st0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => natListEnc (x₀ :: rest) | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
        (emptyFamStk subs)⟩
    let st1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨((none, true, false), none), combineFamStk subs
        (fun k => match k with | .kIn => natListEnc (x₀ :: rest) | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
        (emptyFamStk subs)⟩
    have rPk0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) st0 1 0 B st1 := by
      have hrun : (Action.peek (.inl PairMergeK.kIn) (fun v o => ((none, o.isSome, false), v.2)) .done).run st0 = st1 := by
        dsimp only [Action.run, st0, st1]; simp [combineFamStk, hhead]
      rw [← hrun]
      exact RunsWithin.act_le _ st0 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B])
        (by rw [hrun, pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B])
    let st2 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => natListEnc rest | .kTmp1 => [] | .kTmp2 => (scNatEnc x₀).reverse | .kOut => [])
        (emptyFamStk subs)⟩
    have rDec0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (famDecodeDoubleProg (subs := subs) .kIn .kTmp2) st1 (2 * (scNatEnc x₀).length + 4) 0 B st2 := by
      have hr := famDecodeDoubleProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut) (body := fun _ => prog)
        (subs := subs) .kIn .kTmp2 (by decide) (none, true, false)
        (fun k => match k with | .kIn => natListEnc (x₀ :: rest) | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
        (emptyFamStk subs) (scNatEnc x₀) (natListEnc rest) rfl B
        (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B, gapStreamBits_cons]; omega)
      refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k with
      | inr p => rfl
      | inl j => cases j <;> simp [combineFamStk, Function.update]
    let st3 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => natListEnc rest | .kTmp1 => scNatEnc x₀ | .kTmp2 => [] | .kOut => [])
        (Function.update (emptyFamStk subs) () (initList M.tm ((scNatEnc x₀).map M.inputAlphabet.invFun)).stk)⟩
    have rDup0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (dupMapStackProg (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) (.inl PairMergeK.kTmp1)
          M.inputAlphabet.invFun _root_.id slT2) st2 (2 * (scNatEnc x₀).length + 2) 0 B st3 := by
      have hr := dupMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut) (body := fun _ => prog)
        (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) (.inl PairMergeK.kTmp1)
        (by simp) (by decide) (by simp) M.inputAlphabet.invFun _root_.id slT2 st2
      have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st2 ≤ (scNatEnc x₀).length := by
        dsimp only [st2]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace]
      have hl : (st2.stk (.inl .kTmp2)).length = (scNatEnc x₀).length := by simp [st2, combineFamStk]
      refine runsWithin_congr_end (hr.mono (by rw [hl]) le_rfl (by dsimp only [B]; rw [gapStreamBits_cons]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k with
      | inl j => cases j <;> simp [st2, combineFamStk, Function.update]
      | inr p =>
        rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₀
        · subst hj; simp [st2, combineFamStk, Function.update, initList, emptyFamStk]
        · simp [st2, combineFamStk, Function.update, initList, emptyFamStk, hj]
    let out0 := (doubleBits (scNatEnc x₀) ++ [true, false]).reverse
    let st4 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => natListEnc rest | .kTmp1 => scNatEnc x₀ | .kTmp2 => [] | .kOut => out0)
        (emptyFamStk subs)⟩
    have rEm0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (famEmitDoubleRevProg (subs := subs) (.inr ⟨(), M.tm.k₀⟩) .kOut M.inputAlphabet)
        st3 (2 * (scNatEnc x₀).length + 3) 0 B st4 := by
      have hr := famEmitDoubleRevProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut) (body := fun _ => prog)
        (subs := subs) (.inr ⟨(), M.tm.k₀⟩) (by simp) M.inputAlphabet st3 B
        (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [B, gapStreamBits_cons]; omega)
      have hl : (st3.stk (.inr ⟨(), M.tm.k₀⟩)).length = (scNatEnc x₀).length := by
        simp [st3, combineFamStk, Function.update, initList]
      have hmap : ((st3.stk (.inr ⟨(), M.tm.k₀⟩)).map M.inputAlphabet) = scNatEnc x₀ := by
        simp [st3, combineFamStk, Function.update, initList, List.map_map]
      rw [hl, hmap] at hr
      refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k with
      | inl j => cases j <;> simp [st3, out0, combineFamStk, Function.update]
      | inr p =>
        rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₀
        · subst hj; simp [combineFamStk, Function.update, emptyFamStk]
        · simp [st3, combineFamStk, Function.update, initList, emptyFamStk, hj]
    let st5 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => natListEnc rest | .kTmp1 => (scNatEnc x₀).reverse | .kTmp2 => [] | .kOut => out0)
        (emptyFamStk subs)⟩
    have rRev0 := hrev_spec (natListEnc rest) out0 (scNatEnc x₀) (by dsimp only [B]; rw [gapStreamBits_cons]; omega)
    let st6 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨((none, (natListEnc rest).head?.isSome, false), none), combineFamStk subs
        (fun k => match k with | .kIn => natListEnc rest | .kTmp1 => (scNatEnc x₀).reverse | .kTmp2 => [] | .kOut => out0)
        (emptyFamStk subs)⟩
    have rPk1 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) st5 1 0 B st6 :=
      RunsWithin.act_le _ st5 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B, gapStreamBits_cons]; omega)
        (by dsimp only [Action.run, st5]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B, gapStreamBits_cons]; omega)
    have rLoop := hmain rest x₀ out0 (by rw [gapStreamBits_cons])
    let st7 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with
          | .kIn => [] | .kTmp1 => (scNatEnc (rest.getLastD x₀)).reverse | .kTmp2 => []
          | .kOut => (natListEnc (gapEncodeAux x₀ rest)).reverse ++ out0)
        (emptyFamStk subs)⟩
    let st8 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with
          | .kIn => [] | .kTmp1 => [] | .kTmp2 => []
          | .kOut => (natListEnc (gapEncodeAux x₀ rest)).reverse ++ out0)
        (emptyFamStk subs)⟩
    have hll : (scNatEnc (rest.getLastD x₀)).length ≤ gapStreamBits (x₀ :: rest) := by
      have := hlast_le rest x₀; rw [gapStreamBits_cons]; omega
    have rClr : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (clearStackProg (.inl PairMergeK.kTmp1) slT1) st7 (2 * (scNatEnc (rest.getLastD x₀)).length + 2) 0 B st8 := by
      have hr := clearStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut) (body := fun _ => prog)
        (.inl PairMergeK.kTmp1) slT1 st7
      have hl : (st7.stk (.inl .kTmp1)).length = (scNatEnc (rest.getLastD x₀)).length := by simp [st7, combineFamStk]
      have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st7 ≤ B := by
        dsimp only [st7]; rw [pmWorkSpace]
        simp only [List.length_reverse, List.length_nil, add_zero, emptyFamStk, totalSubSpace, Finset.sum_const_zero]
        dsimp only [B]; omega
      refine runsWithin_congr_end (hr.mono (by rw [hl]) le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k with
      | inl j => cases j <;> simp [st7, combineFamStk, Function.update]
      | inr p => simp [st7, combineFamStk, Function.update]
    have rBody := rDec0.seq (rDup0.seq (rEm0.seq (rRev0.seq (rPk1.seq (rLoop.seq rClr)))))
    have rAll := rPk0.seq (RunsWithin.cond_true (f := fun v => v.1.2.1) (q := .act (.load (fun v => (fhInit, v.2)) .done)) rfl rBody)
    have hout : (natListEnc (gapEncodeAux x₀ rest)).reverse ++ out0 = (natListEnc (gapEncode (x₀ :: rest))).reverse := by
      simp [out0, gapEncode, natListEnc, listBitEnc, List.reverse_append]
    dsimp only [st8] at rAll
    rw [hout] at rAll
    refine rAll.mono ?_ (by simp only [max_self, le_rfl]) (by simp only [max_self, le_rfl])
    rw [gapStreamBits_cons] at hll ⊢; omega

/-- **Linear-Pass Gap Encoder (`tmGapEncode`)**: converts any `xs : List ℕ` into its gap-encoded
stream `gapEncode xs` in `O(gapStreamBits xs + 1)` time and space. -/
noncomputable def tmGapEncode : TM2Spec natListEnc natListEnc gapEncode :=
  (TM2Spec.comp tmGapEncodeRev (tmRevBoolList natListEnc)).weaken (fun _ => rfl)
    (TM2Spec.comp tmGapEncodeRev (tmRevBoolList natListEnc)).timeOf
    (TM2Spec.comp tmGapEncodeRev (tmRevBoolList natListEnc)).spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmGapEncode_timeOf_le (xs : List ℕ) :
    tmGapEncode.timeOf xs ≤ 660 * gapStreamBits xs + 200 := by
  have h1 : tmGapEncodeRev.timeOf xs ≤ 300 * gapStreamBits xs + 32 := by
    change (300 * gapStreamBits xs + 30) + 2 ≤ _; omega
  have h2 : (tmRevBoolList natListEnc).timeOf (gapEncode xs) ≤ 4 * gapStreamBits xs + 10 := by
    rw [tmRevBoolList_timeOf, natListEnc_length_eq]
    have hge := gapStreamBits_gapEncode_le xs
    omega
  have hIn : (natListEnc xs).length = 2 * gapStreamBits xs := natListEnc_length_eq xs
  have hMid : ((natListEnc (gapEncode xs)).reverse).length = 2 * gapStreamBits (gapEncode xs) := by
    rw [List.length_reverse, natListEnc_length_eq]
  have hOut : (natListEnc (gapEncode xs)).length = 2 * gapStreamBits (gapEncode xs) := natListEnc_length_eq _
  have hge := gapStreamBits_gapEncode_le xs
  dsimp only [tmGapEncode, TM2Spec.weaken]
  refine le_trans (ae_comp_time tmGapEncodeRev (tmRevBoolList natListEnc) xs h1 h2) ?_
  simp only [id_eq, hIn, hMid, hOut]; omega

lemma tmGapEncode_spaceOf_le (xs : List ℕ) :
    tmGapEncode.spaceOf xs ≤ 120 * gapStreamBits xs + 120 := by
  have hIn : (natListEnc xs).length = 2 * gapStreamBits xs := natListEnc_length_eq xs
  have hMid : ((natListEnc (gapEncode xs)).reverse).length = 2 * gapStreamBits (gapEncode xs) := by
    rw [List.length_reverse, natListEnc_length_eq]
  have hOut : (natListEnc (gapEncode xs)).length = 2 * gapStreamBits (gapEncode xs) := natListEnc_length_eq _
  have hge := gapStreamBits_gapEncode_le xs
  have h1 : tmGapEncodeRev.spaceOf xs ≤ 34 * gapStreamBits xs + 32 := by
    change (30 * gapStreamBits xs + 30) + 0 + 1 + (natListEnc xs).length + ((natListEnc (gapEncode xs)).reverse).length ≤ _
    rw [hIn, hMid]; omega
  have h2 : (tmRevBoolList natListEnc).spaceOf (gapEncode xs) ≤ 4 * gapStreamBits xs + 2 := by
    rw [tmRevBoolList_spaceOf, natListEnc_length_eq]; omega
  dsimp only [tmGapEncode, TM2Spec.weaken]
  refine le_trans (ae_comp_space tmGapEncodeRev (tmRevBoolList natListEnc) xs h1 h2) ?_
  simp only [id_eq, hIn, hMid, hOut]; omega

/-- Per-element time accumulator for `tmFlatMapCtx`. -/
def flatMapTimeCost {γ α β : Type} (eγ : γ → List Bool) (eα : α → List Bool) (eβ : β → List Bool)
    {f : γ × α → List β} (M : TM2Spec (pairBitEnc eγ eα) (listBitEnc eβ) f)
    (ctx : γ) (xs : List α) : ℕ :=
  (xs.map (fun x => M.timeOf (ctx, x) + (eγ ctx).length + (eα x).length + (listBitEnc eβ (f (ctx, x))).length + 1)).sum

/-- Per-element working-space maximum for `tmFlatMapCtx`. -/
def flatMapMaxSpace {γ α β : Type} (eγ : γ → List Bool) (eα : α → List Bool) (eβ : β → List Bool)
    {f : γ × α → List β} (M : TM2Spec (pairBitEnc eγ eα) (listBitEnc eβ) f)
    (ctx : γ) (xs : List α) : ℕ :=
  (xs.map (fun x => M.spaceOf (ctx, x) + (eα x).length + (listBitEnc eβ (f (ctx, x))).length)).foldl max 0

private lemma foldl_max_ge_init (a : ℕ) (l : List ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (le_max_left a x) (ih (max a x))

private lemma foldl_max_mono {a b : ℕ} (h : a ≤ b) (l : List ℕ) : l.foldl max a ≤ l.foldl max b := by
  induction l generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (max_le_max_right x h)

private lemma foldl_max_le_of_forall {l : List ℕ} {a B : ℕ} (ha : a ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (hl x (by simp))) (fun y hy => hl y (by simp [hy]))

private lemma flatMapMaxSpace_cons_ge_head {γ α β : Type} (eγ : γ → List Bool) (eα : α → List Bool)
    (eβ : β → List Bool) {f : γ × α → List β} (M : TM2Spec (pairBitEnc eγ eα) (listBitEnc eβ) f)
    (ctx : γ) (x : α) (xs : List α) :
    M.spaceOf (ctx, x) + (eα x).length + (listBitEnc eβ (f (ctx, x))).length ≤
      flatMapMaxSpace eγ eα eβ M ctx (x :: xs) := by
  unfold flatMapMaxSpace
  simp only [List.map_cons, List.foldl_cons, Nat.zero_max]
  exact foldl_max_ge_init _ _

private lemma flatMapMaxSpace_cons_ge_tail {γ α β : Type} (eγ : γ → List Bool) (eα : α → List Bool)
    (eβ : β → List Bool) {f : γ × α → List β} (M : TM2Spec (pairBitEnc eγ eα) (listBitEnc eβ) f)
    (ctx : γ) (x : α) (xs : List α) :
    flatMapMaxSpace eγ eα eβ M ctx xs ≤ flatMapMaxSpace eγ eα eβ M ctx (x :: xs) := by
  unfold flatMapMaxSpace
  simp only [List.map_cons, List.foldl_cons, Nat.zero_max]
  exact foldl_max_mono (Nat.zero_le _) _

private lemma flatMapMaxSpace_le_of_forall {γ α β : Type} (eγ : γ → List Bool) (eα : α → List Bool)
    (eβ : β → List Bool) {f : γ × α → List β} (M : TM2Spec (pairBitEnc eγ eα) (listBitEnc eβ) f)
    (ctx : γ) (xs : List α) {B : ℕ}
    (h : ∀ x ∈ xs, M.spaceOf (ctx, x) + (eα x).length + (listBitEnc eβ (f (ctx, x))).length ≤ B) :
    flatMapMaxSpace eγ eα eβ M ctx xs ≤ B := by
  unfold flatMapMaxSpace
  refine foldl_max_le_of_forall (Nat.zero_le B) fun y hy => ?_
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact h x hx

/-- Single-pass reversed context flatMap machine: `(ctx, xs) ↦ (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).reverse`. -/
private noncomputable def tmFlatMapCtxRev {γ α β : Type}
    (eγ : γ → List Bool) (eα : α → List Bool) (eβ : β → List Bool)
    {f : γ × α → List β} (M : TM2Spec (pairBitEnc eγ eα) (listBitEnc eβ) f) :
    TM2Spec (pairBitEnc eγ (listBitEnc eα)) (fun ys => (listBitEnc eβ ys).reverse)
      (fun p : γ × List α => p.2.flatMap (fun x => f (p.1, x))) := by
  let subs : Unit → FinTM2 := fun _ => M.tm
  let _ := M.tm.kDecidableEq
  let _ := M.tm.kFin
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp1)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp2)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kOut)) := ⟨false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inr ⟨(), M.tm.k₀⟩)) :=
    ⟨M.inputAlphabet.symm false⟩
  let _ : Inhabited (FamΓ (fun _ : PairMergeK => Bool) subs (.inr ⟨(), M.tm.k₁⟩)) :=
    ⟨M.outputAlphabet.symm false⟩
  let slT1 : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp1)) :=
    fhSl.liftFamEquiv (Equiv.refl Bool)
  let slT2 : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inl .kTmp2)) :=
    fhSl.liftFamEquiv (Equiv.refl Bool)
  let slSubOut : Slot (Famσ FamHostσ subs) (FamΓ (fun _ : PairMergeK => Bool) subs (.inr ⟨(), M.tm.k₁⟩)) :=
    fhSl.liftFamEquiv M.outputAlphabet
  -- Pop `kTmp1` (reversed `ctx`) simultaneously to `kTmp2` (forward `ctx`) and doubled onto `M.k₀`
  let dblCtxProg : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (.act (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done))
      (.loop (fun v => v.1.1.isSome)
        (.act (.push (.inl .kTmp2) (fun v => v.1.1.getD false)
          (.push (.inr ⟨(), M.tm.k₀⟩) (fun v => M.inputAlphabet.symm (v.1.1.getD false))
            (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
              (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done))))))
  let loopBody : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (famDecodeDoubleProg (subs := subs) .kIn .kTmp2)
    (.seq (transferMapStackProg (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slT2)
    (.seq (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
                  (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done)))
    (.seq dblCtxProg
    (.seq (transferMapStackProg (.inl PairMergeK.kTmp2) (.inl PairMergeK.kTmp1) _root_.id slT2)
    (.seq (runFamilyProg subs ())
    (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl PairMergeK.kOut) M.outputAlphabet slSubOut)
          (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done))))))))
  let prog : Prog Unit (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    .seq (famDecodeDoubleProg (subs := subs) .kIn .kTmp1)
    (.seq (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done))
    (.seq (.loop (fun v => v.1.2.1) loopBody)
          (clearStackProg (.inl PairMergeK.kTmp1) slT1)))
  refine TM2Spec.of_stackProg
    (K := FamK PairMergeK subs) (Γ := FamΓ (fun _ : PairMergeK => Bool) subs)
    (σ := Famσ FamHostσ subs) (P := Unit)
    (pairBitEnc eγ (listBitEnc eα)) (fun ys => (listBitEnc eβ ys).reverse)
    (fun p : γ × List α => p.2.flatMap (fun x => f (p.1, x)))
    (.inl .kIn) (.inl .kOut) (fhInit, none) (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => ⟨famDecodeDoubleProg_noPush PairMergeK.kIn PairMergeK.kTmp1 PairMergeK.kIn (by decide),
      ⟨trivial,
      ⟨⟨famDecodeDoubleProg_noPush PairMergeK.kIn PairMergeK.kTmp2 PairMergeK.kIn (by decide),
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨⟨by simp, ⟨by simp, trivial⟩⟩,
        ⟨⟨trivial, ⟨by simp, ⟨by simp, ⟨by simp, trivial⟩⟩⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨runFamilyProg_noPush subs () PairMergeK.kIn,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
         trivial⟩⟩⟩⟩⟩⟩⟩,
       clearStackProg_noPush (P := Unit) _ _ _⟩⟩⟩)
    (fun _ => ⟨famDecodeDoubleProg_noPop PairMergeK.kIn PairMergeK.kTmp1 PairMergeK.kOut (by decide),
      ⟨trivial,
      ⟨⟨famDecodeDoubleProg_noPop PairMergeK.kIn PairMergeK.kTmp2 PairMergeK.kOut (by decide),
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
        ⟨trivial,
        ⟨⟨⟨by simp, trivial⟩, ⟨by simp, trivial⟩⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
        ⟨runFamilyProg_noPop subs () PairMergeK.kOut,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
         trivial⟩⟩⟩⟩⟩⟩⟩,
       clearStackProg_noPop (P := Unit) _ _ (by simp) _⟩⟩⟩)
    (fun p => 18 * flatMapTimeCost eγ eα eβ M p.1 p.2 + 4 * (eγ p.1).length + 12)
    0
    (fun p => 3 * (eγ p.1).length + flatMapMaxSpace eγ eα eβ M p.1 p.2 + 10)
    ?_
  rintro ⟨ctx, xs⟩
  let B : ℕ := 3 * (eγ ctx).length + flatMapMaxSpace eγ eα eβ M ctx xs + 10
  have htot_init : ∀ (l : List Bool),
      totalSubSpace M.tm (initList M.tm (l.map M.inputAlphabet.invFun)).stk = l.length := by
    intro l
    unfold totalSubSpace
    rw [Finset.sum_eq_single M.tm.k₀]
    · simp [initList]
    · intro j _ hj; simp [initList, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htot_halt : ∀ (l : List Bool),
      totalSubSpace M.tm (haltList M.tm (l.map M.outputAlphabet.invFun)).stk = l.length := by
    intro l
    unfold totalSubSpace
    rw [Finset.sum_eq_single M.tm.k₁]
    · simp [haltList]
    · intro j _ hj; simp [haltList, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Helper: `dblCtxProg`
  have hdbl_spec : ∀ (sIn sOut l1 l2 : List Bool),
      3 * l1.length + l2.length ≤ B →
      RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        dblCtxProg
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => sIn | .kTmp1 => l1.reverse | .kTmp2 => [] | .kOut => sOut)
          (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
        (2 * l1.length + 2) 0 B
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => l1 | .kOut => sOut)
          (Function.update (emptyFamStk subs) () (initList M.tm ((doubleBits l1 ++ l2).map M.inputAlphabet.invFun)).stk)⟩ := by
    intro sIn sOut l1 l2 hB
    let stepA : Action (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      .push (.inl .kTmp2) (fun v => v.1.1.getD false)
        (.push (.inr ⟨(), M.tm.k₀⟩) (fun v => M.inputAlphabet.symm (v.1.1.getD false))
          (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
            (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done)))
    have hloop : ∀ (rem acc1 acc2 : List Bool),
        3 * rem.length + acc1.length + acc2.length ≤ B →
        RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (.loop (fun v => v.1.1.isSome) (.act stepA))
          ⟨((rem.head?, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => rem.tail | .kTmp2 => acc1 | .kOut => sOut)
            (Function.update (emptyFamStk subs) () (initList M.tm (acc2.map M.inputAlphabet.invFun)).stk)⟩
          (2 * rem.length + 1) 0 B
          ⟨(fhInit, none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => rem.reverse ++ acc1 | .kOut => sOut)
            (Function.update (emptyFamStk subs) () (initList M.tm ((doubleBits rem.reverse ++ acc2).map M.inputAlphabet.invFun)).stk)⟩ := by
      intro rem
      induction rem with
      | nil =>
        intro acc1 acc2 hle
        simp only [List.head?, List.tail_nil, List.reverse_nil, doubleBits, List.nil_append,
          List.length_nil, mul_zero, zero_add] at hle ⊢
        let stN : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨(fhInit, none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => [] | .kTmp2 => acc1 | .kOut => sOut)
            (Function.update (emptyFamStk subs) () (initList M.tm (acc2.map M.inputAlphabet.invFun)).stk)⟩
        have rNil : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
            (.loop (fun v => v.1.1.isSome) (.act stepA)) stN 1 0
            (storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) stN) stN :=
          RunsWithin.loop_false rfl
        exact rNil.mono le_rfl le_rfl
          (by dsimp only [stN]; rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; omega)
      | cons b rest ih =>
        intro acc1 acc2 hle
        let stA : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨((some b, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => rest | .kTmp2 => acc1 | .kOut => sOut)
            (Function.update (emptyFamStk subs) () (initList M.tm (acc2.map M.inputAlphabet.invFun)).stk)⟩
        let stB : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
          ⟨((rest.head?, false, false), none), combineFamStk subs
            (fun k => match k with | .kIn => sIn | .kTmp1 => rest.tail | .kTmp2 => b :: acc1 | .kOut => sOut)
            (Function.update (emptyFamStk subs) () (initList M.tm ((false :: b :: acc2).map M.inputAlphabet.invFun)).stk)⟩
        have hrun : stepA.run stA = stB := by
          dsimp only [stepA, Action.run, stA]
          have hne1 : (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by simp
          have hne2 : (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) ≠ .inl .kTmp2 := by simp
          rw [Function.update_of_ne hne1, Function.update_of_ne hne1, Function.update_of_ne hne2]
          simp only [combineFamStk, Option.getD_some]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | inl j => cases j <;> simp [combineFamStk, Function.update]
          | inr p =>
            rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₀
            · subst hj; simp [combineFamStk, Function.update, initList]
            · simp [combineFamStk, Function.update, initList, hj]
        have r1 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog) (.act stepA) stA 1 0 B stB := by
          rw [← hrun]
          exact RunsWithin.act_le _ stA
            (by rw [pmWorkSpace]; simp only [Function.update_self]; dsimp only [subs]; rw [htot_init]; simp at hle ⊢; omega)
            (by rw [hrun, pmWorkSpace]; simp only [Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [List.length_tail] at hle ⊢; omega)
        have rRest := ih (b :: acc1) (false :: b :: acc2) (by simp at hle ⊢; omega)
        have happ1 : rest.reverse ++ (b :: acc1) = (b :: rest).reverse ++ acc1 := by simp
        have happ2 : doubleBits rest.reverse ++ (false :: b :: acc2) = doubleBits (b :: rest).reverse ++ acc2 := by
          simp [List.reverse_cons, doubleBits_append, doubleBits, List.append_assoc]
        rw [happ1, happ2] at rRest
        simpa [stA] using (RunsWithin.loop_true (f := fun v => v.1.1.isSome) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
    let st0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨(fhInit, none), combineFamStk subs (fun k => match k with | .kIn => sIn | .kTmp1 => l1.reverse | .kTmp2 => [] | .kOut => sOut)
        (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
    let st1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
      ⟨((l1.reverse.head?, false, false), none), combineFamStk subs (fun k => match k with | .kIn => sIn | .kTmp1 => l1.reverse.tail | .kTmp2 => [] | .kOut => sOut)
        (Function.update (emptyFamStk subs) () (initList M.tm (l2.map M.inputAlphabet.invFun)).stk)⟩
    have hst1 : (Action.pop (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) (fun v o => ((o, v.1.2), v.2)) .done).run st0 = st1 := by
      dsimp only [Action.run, st0, st1, fhInit]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k with
      | inl j => cases j <;> simp [combineFamStk, Function.update]
      | inr p => simp [combineFamStk, Function.update]
    have r0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.act (.pop (.inl .kTmp1) (fun v o => ((o, v.1.2), v.2)) .done)) st0 1 0 B st1 := by
      rw [← hst1]
      exact RunsWithin.act_le _ st0
        (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp; omega)
        (by rw [hst1, pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp; omega)
    have rL := hloop l1.reverse [] l2 (by simp; omega)
    simpa [dblCtxProg, stepA, st0, List.reverse_reverse] using (r0.seq rL).mono (by simp; omega) (by simp) (by simp)
  -- Main loop induction over `rem : List α`
  have hmain : ∀ (rem : List α) (outAcc : List Bool),
      flatMapMaxSpace eγ eα eβ M ctx rem ≤ flatMapMaxSpace eγ eα eβ M ctx xs →
      RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
        (.loop (fun v => v.1.2.1) loopBody)
        ⟨((none, (listBitEnc eα rem).head?.isSome, false), none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc eα rem | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => outAcc)
          (emptyFamStk subs)⟩
        (18 * flatMapTimeCost eγ eα eβ M ctx rem + 1) 0 B
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with
            | .kIn => [] | .kTmp1 => (eγ ctx).reverse | .kTmp2 => []
            | .kOut => (listBitEnc eβ (rem.flatMap (fun x => f (ctx, x)))).reverse ++ outAcc)
          (emptyFamStk subs)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro outAcc _
      simpa [listBitEnc, flatMapTimeCost, fhInit] using
        (RunsWithin.loop_false (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut)
          (body := fun _ => prog) (f := fun v => v.1.2.1) (p := loopBody) rfl).mono
          le_rfl le_rfl (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
    | cons x tail ih =>
      intro outAcc hmax
      have hxMax : M.spaceOf (ctx, x) + (eα x).length + (listBitEnc eβ (f (ctx, x))).length ≤
          flatMapMaxSpace eγ eα eβ M ctx xs :=
        le_trans (flatMapMaxSpace_cons_ge_head eγ eα eβ M ctx x tail) hmax
      have htailMax : flatMapMaxSpace eγ eα eβ M ctx tail ≤ flatMapMaxSpace eγ eα eβ M ctx xs :=
        le_trans (flatMapMaxSpace_cons_ge_tail eγ eα eβ M ctx x tail) hmax
      have hhead : (listBitEnc eα (x :: tail)).head?.isSome = true := by
        cases h : listBitEnc eα (x :: tail) with
        | nil =>
          exfalso; have h1 : (listBitEnc eα (x :: tail)).length = 0 := by rw [h]; rfl
          simp [listBitEnc] at h1
        | cons _ _ => rfl
      let st0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((none, true, false), none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc eα (x :: tail) | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => outAcc)
          (emptyFamStk subs)⟩
      let st1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc eα tail | .kTmp1 => (eγ ctx).reverse | .kTmp2 => (eα x).reverse | .kOut => outAcc)
          (emptyFamStk subs)⟩
      have rDec : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (famDecodeDoubleProg (subs := subs) .kIn .kTmp2) st0 (2 * (eα x).length + 4) 0 B st1 := by
        have hr := famDecodeDoubleProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut) (body := fun _ => prog)
          (subs := subs) .kIn .kTmp2 (by decide) (none, true, false)
          (fun k => match k with | .kIn => listBitEnc eα (x :: tail) | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => outAcc)
          (emptyFamStk subs) (eα x) (listBitEnc eα tail) rfl B
          (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | inr p => rfl
        | inl j => cases j <;> simp [combineFamStk, Function.update]
      let st2 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc eα tail | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => outAcc)
          (Function.update (emptyFamStk subs) () (initList M.tm ((eα x).map M.inputAlphabet.invFun)).stk)⟩
      have rMv : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slT2)
          st1 (2 * (eα x).length + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut) (body := fun _ => prog)
          (.inl PairMergeK.kTmp2) (.inr ⟨(), M.tm.k₀⟩) (by simp) M.inputAlphabet.invFun slT2 st1
        have hcond : ((Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kIn ∧ (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kOut) ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) = .inl .kIn ∨ (Sum.inr ⟨(), M.tm.k₀⟩ : FamK PairMergeK subs) = .inl .kOut := .inl ⟨by simp, by simp⟩
        have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st1 ≤ B := by
          rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega
        have hl : (st1.stk (.inl .kTmp2)).length = (eα x).length := by simp [st1, combineFamStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | inl j => cases j <;> simp [st1, combineFamStk, Function.update]
        | inr p =>
          rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₀
          · subst hj; simp [st1, combineFamStk, Function.update, initList, emptyFamStk]
          · simp [st1, combineFamStk, Function.update, initList, emptyFamStk, hj]
      let st3 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc eα tail | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => outAcc)
          (Function.update (emptyFamStk subs) () (initList M.tm (([true, false] ++ eα x).map M.inputAlphabet.invFun)).stk)⟩
      have rSep : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (.act (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
            (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done))) st2 1 0 B st3 := by
        have hrun : (Action.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm false)
            (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.symm true) .done)).run st2 = st3 := by
          dsimp only [Action.run, st2, st3]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | inl j => simp [combineFamStk, Function.update]
          | inr p =>
            rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₀
            · subst hj; simp [combineFamStk, Function.update, initList]
            · simp [combineFamStk, Function.update, initList, hj]
        rw [← hrun]
        exact RunsWithin.act_le _ st2
          (by rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [B]; omega)
          (by rw [hrun, pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]; simp [B]; omega)
      let st4 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc eα tail | .kTmp1 => [] | .kTmp2 => eγ ctx | .kOut => outAcc)
          (Function.update (emptyFamStk subs) ()
            (initList M.tm ((pairBitEnc eγ eα (ctx, x)).map M.inputAlphabet.invFun)).stk)⟩
      have rDbl : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          dblCtxProg st3 (2 * (eγ ctx).length + 2) 0 B st4 := by
        have hr := hdbl_spec (listBitEnc eα tail) outAcc (eγ ctx) ([true, false] ++ eα x)
          (by simp [B]; omega)
        simpa [st3, st4, pairBitEnc, List.append_assoc] using hr
      let st5 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc eα tail | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => outAcc)
          (Function.update (emptyFamStk subs) ()
            (initList M.tm ((pairBitEnc eγ eα (ctx, x)).map M.inputAlphabet.invFun)).stk)⟩
      have rRestCtx : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl PairMergeK.kTmp2) (.inl PairMergeK.kTmp1) _root_.id slT2)
          st4 (2 * (eγ ctx).length + 2) 0 B st5 := by
        have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut) (body := fun _ => prog)
          (.inl PairMergeK.kTmp2) (.inl PairMergeK.kTmp1) (by simp) _root_.id slT2 st4
        have hcond : ((Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kIn ∧ (Sum.inl PairMergeK.kTmp2 : FamK PairMergeK subs) ≠ .inl .kOut) ∨
            (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) = .inl .kIn ∨ (Sum.inl PairMergeK.kTmp1 : FamK PairMergeK subs) = .inl .kOut := .inl ⟨by simp, by simp⟩
        have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st4 ≤ B := by
          rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_init]
          rw [pairBitEnc_length]; dsimp only [B]; omega
        have hl : (st4.stk (.inl .kTmp2)).length = (eγ ctx).length := by simp [st4, combineFamStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | inl j => cases j <;> simp [st4, combineFamStk, Function.update]
        | inr p => simp [st4, combineFamStk, Function.update]
      rcases M.runs (ctx, x) with ⟨hM, hspM⟩
      let st6 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc eα tail | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => outAcc)
          (Function.update (emptyFamStk subs) ()
            (haltList M.tm ((listBitEnc eβ (f (ctx, x))).map M.outputAlphabet.invFun)).stk)⟩
      have rRun : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (runFamilyProg subs ()) st5 (2 * M.timeOf (ctx, x) + 2) 0 B st6 := by
        have hr := runFamilyProg_spec (K := PairMergeK) (Γ := fun _ => Bool) (σ := FamHostσ)
          subs () PairMergeK.kIn PairMergeK.kOut (fun _ => prog) fhInit
          (fun k => match k with | .kIn => listBitEnc eα tail | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => outAcc)
          hM (fun i hi c hc => hspM i hi c hc)
        have hws0 : storeWorkSpace PairMergeK.kIn PairMergeK.kOut
            (⟨fhInit, fun k => match k with | .kIn => listBitEnc eα tail | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => outAcc⟩ :
              Store (fun _ : PairMergeK => Bool) FamHostσ) = (eγ ctx).length := by
          have hf : (Finset.univ.filter (fun k : PairMergeK => k ≠ PairMergeK.kIn ∧ k ≠ PairMergeK.kOut)) = {.kTmp1, .kTmp2} := by ext k; cases k <;> simp
          unfold storeWorkSpace; rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]; simp
        rw [hws0] at hr
        exact hr.mono le_rfl le_rfl (by dsimp only [B]; omega)
      let out1 := (listBitEnc eβ (f (ctx, x))).reverse ++ outAcc
      let st7 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨(fhInit, none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc eα tail | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => out1)
          (emptyFamStk subs)⟩
      have rOut : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl PairMergeK.kOut) M.outputAlphabet slSubOut)
          st6 (2 * (listBitEnc eβ (f (ctx, x))).length + 2) 0 B st7 := by
        have hr := transferMapStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut) (body := fun _ => prog)
          (.inr ⟨(), M.tm.k₁⟩) (.inl PairMergeK.kOut) (by simp) M.outputAlphabet slSubOut st6
        have hcond : ((Sum.inr ⟨(), M.tm.k₁⟩ : FamK PairMergeK subs) ≠ .inl .kIn ∧ (Sum.inr ⟨(), M.tm.k₁⟩ : FamK PairMergeK subs) ≠ .inl .kOut) ∨
            (Sum.inl PairMergeK.kOut : FamK PairMergeK subs) = .inl .kIn ∨ (Sum.inl PairMergeK.kOut : FamK PairMergeK subs) = .inl .kOut := .inr (.inr rfl)
        have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st6 ≤ B := by
          rw [pmWorkSpace]; simp only [List.length_nil, Function.update_self]; dsimp only [subs]; rw [htot_halt]; simp [B]; omega
        have hl : (st6.stk (.inr ⟨(), M.tm.k₁⟩)).length = (listBitEnc eβ (f (ctx, x))).length := by
          simp [st6, combineFamStk, Function.update, haltList]
        simp only [hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k with
        | inl j => cases j <;> simp [st6, out1, combineFamStk, Function.update, haltList, List.map_map]
        | inr p =>
          rcases p with ⟨⟨⟩, j⟩; by_cases hj : j = M.tm.k₁
          · subst hj; simp [combineFamStk, Function.update, emptyFamStk]
          · simp [st6, combineFamStk, Function.update, haltList, emptyFamStk, hj]
      let st8 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
        ⟨((none, (listBitEnc eα tail).head?.isSome, false), none), combineFamStk subs
          (fun k => match k with | .kIn => listBitEnc eα tail | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => out1)
          (emptyFamStk subs)⟩
      have rPk : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
          (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) st7 1 0 B st8 :=
        RunsWithin.act_le _ st7 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
          (by dsimp only [Action.run, st7]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
      have rRest := ih out1 htailMax
      have rAll := RunsWithin.loop_true (f := fun v => v.1.2.1) rfl
        (rDec.seq (rMv.seq (rSep.seq (rDbl.seq (rRestCtx.seq (rRun.seq (rOut.seq rPk))))))) rRest
      have hout : (listBitEnc eβ (tail.flatMap (fun y => f (ctx, y)))).reverse ++ out1 =
          (listBitEnc eβ ((x :: tail).flatMap (fun y => f (ctx, y)))).reverse ++ outAcc := by
        simp [out1, List.flatMap_cons, listBitEnc_append, List.reverse_append, List.append_assoc]
      rw [hout] at rAll
      rw [hhead]
      exact rAll.mono (by simp only [flatMapTimeCost, List.map_cons, List.sum_cons]; omega)
        (by simp only [max_self, le_rfl]) (by simp only [max_self, le_rfl])
  -- Prologue & epilogue
  have hinit_eq : initStore (K := FamK PairMergeK subs) (Γ := FamΓ (fun _ : PairMergeK => Bool) subs)
      (σ := Famσ FamHostσ subs) (.inl .kIn) (fhInit, none) ((pairBitEnc eγ (listBitEnc eα) (ctx, xs)).map (Equiv.refl Bool)) =
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => pairBitEnc eγ (listBitEnc eα) (ctx, xs) | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
        (emptyFamStk subs)⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k with
    | inl j => cases j <;> simp [combineFamStk]
    | inr p => simp [combineFamStk, emptyFamStk]
  have hhalt_eq : haltStore (K := FamK PairMergeK subs) (Γ := FamΓ (fun _ : PairMergeK => Bool) subs)
      (σ := Famσ FamHostσ subs) (.inl .kOut) (fhInit, none) ((listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).reverse.map (Equiv.refl Bool)) =
      ⟨(fhInit, none), combineFamStk subs
        (fun k => match k with | .kIn => [] | .kTmp1 => [] | .kTmp2 => [] | .kOut => (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).reverse)
        (emptyFamStk subs)⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k with
    | inl j => cases j <;> simp [combineFamStk]
    | inr p => simp [combineFamStk, emptyFamStk]
  rw [hinit_eq, hhalt_eq]
  let st0 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(fhInit, none), combineFamStk subs
      (fun k => match k with | .kIn => pairBitEnc eγ (listBitEnc eα) (ctx, xs) | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
      (emptyFamStk subs)⟩
  let st1 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(fhInit, none), combineFamStk subs
      (fun k => match k with | .kIn => listBitEnc eα xs | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => [])
      (emptyFamStk subs)⟩
  have rDecCtx : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
      (famDecodeDoubleProg (subs := subs) .kIn .kTmp1) st0 (2 * (eγ ctx).length + 4) 0 B st1 := by
    have hr := famDecodeDoubleProg_spec (k₀ := PairMergeK.kIn) (k₁ := PairMergeK.kOut) (body := fun _ => prog)
      (subs := subs) .kIn .kTmp1 (by decide) fhInit
      (fun k => match k with | .kIn => pairBitEnc eγ (listBitEnc eα) (ctx, xs) | .kTmp1 => [] | .kTmp2 => [] | .kOut => [])
      (emptyFamStk subs) (eγ ctx) (listBitEnc eα xs) rfl B
      (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k with
    | inr p => rfl
    | inl j => cases j <;> simp [combineFamStk, Function.update]
  let st2 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨((none, (listBitEnc eα xs).head?.isSome, false), none), combineFamStk subs
      (fun k => match k with | .kIn => listBitEnc eα xs | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => [])
      (emptyFamStk subs)⟩
  have rPk0 : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
      (.act (.peek (.inl .kIn) (fun v o => ((none, o.isSome, false), v.2)) .done)) st1 1 0 B st2 :=
    RunsWithin.act_le _ st1 (by rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
      (by dsimp only [Action.run, st1]; rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega)
  have rLoop := hmain xs [] le_rfl
  simp only [List.append_nil] at rLoop
  let st3 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(fhInit, none), combineFamStk subs
      (fun k => match k with | .kIn => [] | .kTmp1 => (eγ ctx).reverse | .kTmp2 => [] | .kOut => (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).reverse)
      (emptyFamStk subs)⟩
  let st4 : Store (FamΓ (fun _ : PairMergeK => Bool) subs) (Famσ FamHostσ subs) :=
    ⟨(fhInit, none), combineFamStk subs
      (fun k => match k with | .kIn => [] | .kTmp1 => [] | .kTmp2 => [] | .kOut => (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).reverse)
      (emptyFamStk subs)⟩
  have rClr : RunsWithin (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) (fun _ => prog)
      (clearStackProg (.inl PairMergeK.kTmp1) slT1) st3 (2 * (eγ ctx).length + 2) 0 B st4 := by
    have hr := clearStackProg_spec (k₀ := .inl PairMergeK.kIn) (k₁ := .inl PairMergeK.kOut) (body := fun _ => prog)
      (.inl PairMergeK.kTmp1) slT1 st3
    have hl : (st3.stk (.inl .kTmp1)).length = (eγ ctx).length := by simp [st3, combineFamStk]
    have hws : storeWorkSpace (.inl PairMergeK.kIn) (.inl PairMergeK.kOut) st3 ≤ B := by
      rw [pmWorkSpace]; simp [emptyFamStk, totalSubSpace, B]; omega
    refine runsWithin_congr_end (hr.mono (by rw [hl]) le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k with
    | inl j => cases j <;> simp [st3, combineFamStk, Function.update]
    | inr p => simp [st3, combineFamStk, Function.update]
  have rAll := rDecCtx.seq (rPk0.seq (rLoop.seq rClr))
  exact rAll.mono (by dsimp only [B]; omega) (by simp only [max_self, le_rfl]) (by dsimp only [B]; simp only [max_self, le_rfl])

/-- **Single-Pass Context FlatMap (`tmFlatMapCtx`):** given a machine `M` computing `f : γ × α → List β`,
computes `(ctx, xs) ↦ xs.flatMap (fun x => f (ctx, x))` in ONE pass over `xs` (no quadratic tail copying!). -/
noncomputable def tmFlatMapCtx {γ α β : Type}
    (eγ : γ → List Bool) (eα : α → List Bool) (eβ : β → List Bool)
    {f : γ × α → List β} (M : TM2Spec (pairBitEnc eγ eα) (listBitEnc eβ) f) :
    TM2Spec (pairBitEnc eγ (listBitEnc eα)) (listBitEnc eβ)
      (fun p : γ × List α => p.2.flatMap (fun x => f (p.1, x))) :=
  (TM2Spec.comp (tmFlatMapCtxRev eγ eα eβ M) (tmRevBoolList (listBitEnc eβ))).weaken (fun _ => rfl)
    (TM2Spec.comp (tmFlatMapCtxRev eγ eα eβ M) (tmRevBoolList (listBitEnc eβ))).timeOf
    (TM2Spec.comp (tmFlatMapCtxRev eγ eα eβ M) (tmRevBoolList (listBitEnc eβ))).spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmFlatMapCtx_timeOf_le {γ α β : Type}
    (eγ : γ → List Bool) (eα : α → List Bool) (eβ : β → List Bool)
    {f : γ × α → List β} (M : TM2Spec (pairBitEnc eγ eα) (listBitEnc eβ) f)
    (ctx : γ) (xs : List α) :
    (tmFlatMapCtx eγ eα eβ M).timeOf (ctx, xs) ≤
      40 * flatMapTimeCost eγ eα eβ M ctx xs + 20 * (eγ ctx).length +
        6 * (listBitEnc eα xs).length +
        14 * (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).length + 100 := by
  have h1 : (tmFlatMapCtxRev eγ eα eβ M).timeOf (ctx, xs) ≤
      18 * flatMapTimeCost eγ eα eβ M ctx xs + 4 * (eγ ctx).length + 14 := by
    change (18 * flatMapTimeCost eγ eα eβ M ctx xs + 4 * (eγ ctx).length + 12) + 2 ≤ _; omega
  have h2 : (tmRevBoolList (listBitEnc eβ)).timeOf (xs.flatMap (fun x => f (ctx, x))) ≤
      2 * (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).length + 4 := by
    rw [tmRevBoolList_timeOf]
  have hIn : (pairBitEnc eγ (listBitEnc eα) (ctx, xs)).length = 2 * (eγ ctx).length + 2 + (listBitEnc eα xs).length := by
    rw [pairBitEnc_length]
  have hMid : ((listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).reverse).length =
      (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).length := List.length_reverse
  dsimp only [tmFlatMapCtx, TM2Spec.weaken]
  refine le_trans (ae_comp_time (tmFlatMapCtxRev eγ eα eβ M) (tmRevBoolList (listBitEnc eβ)) (ctx, xs) h1 h2) ?_
  simp only [id_eq, hIn, hMid]; omega

lemma tmFlatMapCtx_spaceOf_le {γ α β : Type}
    (eγ : γ → List Bool) (eα : α → List Bool) (eβ : β → List Bool)
    {f : γ × α → List β} (M : TM2Spec (pairBitEnc eγ eα) (listBitEnc eβ) f)
    (ctx : γ) (xs : List α) :
    (tmFlatMapCtx eγ eα eβ M).spaceOf (ctx, xs) ≤
      20 * (eγ ctx).length + 8 * (listBitEnc eα xs).length +
        4 * flatMapMaxSpace eγ eα eβ M ctx xs +
        14 * (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).length + 100 := by
  have hIn : (pairBitEnc eγ (listBitEnc eα) (ctx, xs)).length = 2 * (eγ ctx).length + 2 + (listBitEnc eα xs).length := by
    rw [pairBitEnc_length]
  have hMid : ((listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).reverse).length =
      (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).length := List.length_reverse
  have h1 : (tmFlatMapCtxRev eγ eα eβ M).spaceOf (ctx, xs) ≤
      5 * (eγ ctx).length + (listBitEnc eα xs).length + flatMapMaxSpace eγ eα eβ M ctx xs +
        (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).length + 14 := by
    change (3 * (eγ ctx).length + flatMapMaxSpace eγ eα eβ M ctx xs + 10) + 0 + 1 +
      (pairBitEnc eγ (listBitEnc eα) (ctx, xs)).length +
      ((listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).reverse).length ≤ _
    rw [hIn, hMid]; omega
  have h2 : (tmRevBoolList (listBitEnc eβ)).spaceOf (xs.flatMap (fun x => f (ctx, x))) ≤
      2 * (listBitEnc eβ (xs.flatMap (fun x => f (ctx, x)))).length + 1 := by
    rw [tmRevBoolList_spaceOf]
  dsimp only [tmFlatMapCtx, TM2Spec.weaken]
  refine le_trans (ae_comp_space (tmFlatMapCtxRev eγ eα eβ M) (tmRevBoolList (listBitEnc eβ)) (ctx, xs) h1 h2) ?_
  simp only [id_eq, hIn, hMid]; omega

/-! ## Section 4: Full Dyadic-Band Odd-Square Elimination Machine (Proposition 2, Eq. (6.3)) -/

/-! ### 4.1 Compact Arithmetic Combinators (`tmMinNat`, `tmMaxNat`, `tmCeilDiv`, `tmCeilSqrt`, `tmOddStart`, `tmOddHi`) -/

/-- Convenience abbreviation for the fast multiplication oracle used throughout `BinaryArithmetic.lean`. -/
abbrev MulOracle := TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)

/-- Working-space multiplier bound for `tmNatMul M` on bit-lengths summing to at most `k`. -/
def mulSpaceBound (M : MulOracle) (k : ℕ) : ℕ :=
  mulTimeBound M k * maxPushCount M.tm + 14 * (k + 1) + 12

lemma natEnc_length_succ_le (a : ℕ) : (natEnc (a + 1)).length ≤ (natEnc a).length + 1 := by
  cases a with
  | zero => simp [natEnc_length_zero, natEnc_length_one]
  | succ m =>
    have hpos : 1 ≤ (natEnc (m + 1)).length := by
      have := natEnc_length_pos_iff (n := m + 1); omega
    have h := natEnc_length_add_le (m + 1) 1
    rw [natEnc_length_one] at h; omega

lemma ceilDiv_le_self (n d : ℕ) : ceilDiv n d ≤ n := by
  unfold ceilDiv
  cases d with
  | zero => simp
  | succ d' =>
    cases n with
    | zero =>
      have h1 : 0 + (d' + 1) - 1 = d' := by omega
      rw [h1, Nat.div_eq_of_lt (by omega)]
    | succ m =>
      have h1 : m + 1 + (d' + 1) - 1 = m + d' + 1 := by omega
      rw [h1]
      exact Nat.div_le_of_le_mul (by nlinarith)

lemma ceilSqrt_le_self (n : ℕ) : ceilSqrt n ≤ n := by
  unfold ceilSqrt
  dsimp only
  split_ifs with h
  · exact Nat.sqrt_le_self n
  · have hlt : Nat.sqrt n < n := by
      cases n with
      | zero => simp at h
      | succ m =>
        have hle := Nat.sqrt_le_self (m + 1)
        by_contra hge
        have heq : Nat.sqrt (m + 1) = m + 1 := by omega
        rw [heq] at h
        have hsq := Nat.sqrt_le (m + 1)
        rw [heq] at hsq
        have hm0 : m = 0 := by nlinarith
        subst hm0; simp at h
    omega

lemma oddStart_le_add_one (a : ℕ) : oddStart a ≤ a + 1 := by
  unfold oddStart; split_ifs <;> omega

lemma natEnc_length_oddStart_le (a : ℕ) : (natEnc (oddStart a)).length ≤ (natEnc a).length + 1 :=
  le_trans (natEnc_length_mono (oddStart_le_add_one a)) (natEnc_length_succ_le a)

/-- Largest odd integer `≤ hi` (returns `0` when `hi = 0`). -/
def oddHi (hi : ℕ) : ℕ :=
  if hi % 2 = 1 then hi else hi - 1

lemma oddHi_le (hi : ℕ) : oddHi hi ≤ hi := by
  unfold oddHi; split_ifs <;> omega

lemma oddRange_eq_nil_of_lt {lo hi : ℕ} (h : hi < oddStart lo) : oddRange lo hi = [] := by
  unfold oddRange
  simp only [not_le.mpr h, ↓reduceIte]

private lemma oddRangeAux_eq_of_hi {lo hi₁ hi₂ k : ℕ}
    (h1 : lo + 2 * (k - 1) ≤ hi₁) (h2 : lo + 2 * (k - 1) ≤ hi₂) :
    oddRangeAux lo hi₁ k = oddRangeAux lo hi₂ k := by
  induction k generalizing lo with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [oddRangeAux, show lo ≤ hi₁ by omega, show lo ≤ hi₂ by omega]
    | succ k' =>
      simp only [oddRangeAux]
      have ha : lo ≤ hi₁ := by omega
      have hb : lo ≤ hi₂ := by omega
      simp only [ha, hb, ↓reduceIte]
      congr 1; exact ih (by omega) (by omega)

private lemma oddRangeAux_succ_right (lo hi : ℕ) (k : ℕ) (hk : lo + 2 * k ≤ hi) :
    oddRangeAux lo hi (k + 1) = oddRangeAux lo hi k ++ [lo + 2 * k] := by
  induction k generalizing lo with
  | zero => simp [oddRangeAux, show lo ≤ hi by omega]
  | succ k ih =>
    simp only [oddRangeAux]
    have hle : lo ≤ hi := by omega
    simp only [hle, ↓reduceIte, List.cons_append]
    congr 1
    have h1 := ih (lo + 2) (by omega)
    have heq : lo + 2 + 2 * k = lo + 2 * (k + 1) := by omega
    rw [heq] at h1
    exact h1

/-- Recurrence matching `tmStreamBit` (`BitStreamTrace.more` yields `rest ++ [f a]`):
descending `a` by 2 from `oddHi hi` down to `oddStart lo` produces `(oddRange lo hi).map f`! -/
lemma oddRange_split_hi {lo hi : ℕ} (h : oddStart lo ≤ hi) :
    oddRange lo hi =
      (if oddStart lo + 2 ≤ oddHi hi then oddRange lo (oddHi hi - 2) else []) ++ [oddHi hi] := by
  have hloOdd : oddStart lo % 2 = 1 := by unfold oddStart; split_ifs <;> omega
  have hhiOdd : oddHi hi % 2 = 1 := by unfold oddHi; split_ifs <;> omega
  have hle : oddStart lo ≤ oddHi hi := by unfold oddHi; split_ifs <;> omega
  have heq : oddRange lo hi = oddRange lo (oddHi hi) := by
    unfold oddRange
    simp only [h, hle, ↓reduceIte]
    have hcnt : (hi - oddStart lo) / 2 + 1 = (oddHi hi - oddStart lo) / 2 + 1 := by
      unfold oddHi at hhiOdd hle ⊢; split_ifs <;> omega
    rw [hcnt]
    exact oddRangeAux_eq_of_hi (by omega) (by omega)
  rw [heq]
  unfold oddRange
  split_ifs with h2
  · have h3 : oddStart lo ≤ oddHi hi - 2 := by omega
    simp only [hle, h3, ↓reduceIte]
    set k := (oddHi hi - 2 - oddStart lo) / 2 + 1
    have hcnt : (oddHi hi - oddStart lo) / 2 + 1 = k + 1 := by dsimp only [k]; omega
    have hlast : oddStart lo + 2 * k = oddHi hi := by dsimp only [k]; omega
    rw [hcnt, oddRangeAux_succ_right _ _ k (by omega), hlast]
    congr 1
    exact oddRangeAux_eq_of_hi (by dsimp only [k]; omega) (by dsimp only [k]; omega)
  · simp only [hle, ↓reduceIte, List.nil_append]
    have hcnt : (oddHi hi - oddStart lo) / 2 + 1 = 1 := by omega
    have heq' : oddStart lo = oddHi hi := by omega
    rw [hcnt]; simp [oddRangeAux, heq']

private noncomputable def tmMinNatRaw : TM2Spec nat2Enc natEnc (fun p => min p.1 p.2) :=
  (TM2Spec.cond tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)).weaken
    (fun p => by simp only [decide_eq_true_eq, min_def])
    (TM2Spec.cond tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)).timeOf
    (TM2Spec.cond tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)).spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmMinNatRaw_timeOf_le (p : ℕ × ℕ) :
    tmMinNatRaw.timeOf p ≤ 44 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 60 := by
  have ht := tmNatLe_timeOf_le p
  have hf : (TM2Spec.fst natEnc natEnc).timeOf p ≤ 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 10 := by
    rw [tm2Spec_fst_timeOf]; omega
  have hs : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 10 := by
    rw [tm2Spec_snd_timeOf]; omega
  dsimp only [tmMinNatRaw, TM2Spec.weaken]
  refine le_trans (ae_cond_time tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p ht
    (tBranch := 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 10) (by split_ifs <;> omega)) ?_
  have hout : (natEnc (if decide (p.1 ≤ p.2) = true then p.1 else p.2)).length ≤
      (natEnc p.1).length + (natEnc p.2).length := by split_ifs <;> omega
  rw [pairBitEnc_length]; omega

private lemma tmMinNatRaw_spaceOf_le (p : ℕ × ℕ) :
    tmMinNatRaw.spaceOf p ≤ 22 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 20 := by
  have ht := tmNatLe_spaceOf_le p
  have hf : (TM2Spec.fst natEnc natEnc).spaceOf p ≤ 4 * (natEnc p.1).length + 3 * (natEnc p.2).length + 5 := by
    rw [tm2Spec_fst_spaceOf]; omega
  have hs : (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 4 * (natEnc p.1).length + 3 * (natEnc p.2).length + 5 := by
    rw [tm2Spec_snd_spaceOf]; omega
  dsimp only [tmMinNatRaw, TM2Spec.weaken]
  refine le_trans (ae_cond_space tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p ht
    (sBranch := 4 * (natEnc p.1).length + 3 * (natEnc p.2).length + 5) (by split_ifs <;> omega)) ?_
  have hout : (natEnc (if decide (p.1 ≤ p.2) = true then p.1 else p.2)).length ≤
      (natEnc p.1).length + (natEnc p.2).length := by split_ifs <;> omega
  rw [pairBitEnc_length]; omega

noncomputable def tmMinNat : TM2Spec nat2Enc natEnc (fun p => min p.1 p.2) :=
  tmMinNatRaw.weaken (fun _ => rfl)
    (fun p => 44 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 60)
    (fun p => 22 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 20)
    (fun p => tmMinNatRaw_timeOf_le p)
    (fun p => tmMinNatRaw_spaceOf_le p)

lemma tmMinNat_timeOf_le (p : ℕ × ℕ) :
    tmMinNat.timeOf p ≤ 44 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 60 :=
  le_rfl

lemma tmMinNat_spaceOf_le (p : ℕ × ℕ) :
    tmMinNat.spaceOf p ≤ 22 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 20 :=
  le_rfl

private noncomputable def tmMaxNatRaw : TM2Spec nat2Enc natEnc (fun p => max p.1 p.2) :=
  (TM2Spec.cond tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)).weaken
    (fun p => by simp only [decide_eq_true_eq, max_def])
    (TM2Spec.cond tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf
    (TM2Spec.cond tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)).spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmMaxNatRaw_timeOf_le (p : ℕ × ℕ) :
    tmMaxNatRaw.timeOf p ≤ 44 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 60 := by
  have ht := tmNatLe_timeOf_le p
  have hf : (TM2Spec.fst natEnc natEnc).timeOf p ≤ 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 10 := by
    rw [tm2Spec_fst_timeOf]; omega
  have hs : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 10 := by
    rw [tm2Spec_snd_timeOf]; omega
  dsimp only [tmMaxNatRaw, TM2Spec.weaken]
  refine le_trans (ae_cond_time tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p ht
    (tBranch := 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 10) (by split_ifs <;> omega)) ?_
  have hout : (natEnc (if decide (p.1 ≤ p.2) = true then p.2 else p.1)).length ≤
      (natEnc p.1).length + (natEnc p.2).length := by split_ifs <;> omega
  rw [pairBitEnc_length]; omega

private lemma tmMaxNatRaw_spaceOf_le (p : ℕ × ℕ) :
    tmMaxNatRaw.spaceOf p ≤ 22 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 20 := by
  have ht := tmNatLe_spaceOf_le p
  have hf : (TM2Spec.fst natEnc natEnc).spaceOf p ≤ 4 * (natEnc p.1).length + 3 * (natEnc p.2).length + 5 := by
    rw [tm2Spec_fst_spaceOf]; omega
  have hs : (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 4 * (natEnc p.1).length + 3 * (natEnc p.2).length + 5 := by
    rw [tm2Spec_snd_spaceOf]; omega
  dsimp only [tmMaxNatRaw, TM2Spec.weaken]
  refine le_trans (ae_cond_space tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p ht
    (sBranch := 4 * (natEnc p.1).length + 3 * (natEnc p.2).length + 5) (by split_ifs <;> omega)) ?_
  have hout : (natEnc (if decide (p.1 ≤ p.2) = true then p.2 else p.1)).length ≤
      (natEnc p.1).length + (natEnc p.2).length := by split_ifs <;> omega
  rw [pairBitEnc_length]; omega

noncomputable def tmMaxNat : TM2Spec nat2Enc natEnc (fun p => max p.1 p.2) :=
  tmMaxNatRaw.weaken (fun _ => rfl)
    (fun p => 44 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 60)
    (fun p => 22 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 20)
    (fun p => tmMaxNatRaw_timeOf_le p)
    (fun p => tmMaxNatRaw_spaceOf_le p)

lemma tmMaxNat_timeOf_le (p : ℕ × ℕ) :
    tmMaxNat.timeOf p ≤ 44 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 60 :=
  le_rfl

lemma tmMaxNat_spaceOf_le (p : ℕ × ℕ) :
    tmMaxNat.spaceOf p ≤ 22 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 20 :=
  le_rfl

/-- Ceiling division `(n, d) ↦ ceilDiv n d = (n + d - 1) / d` in $O((|n|+|d|+1)^2)$ time and $O(|n|+|d|+1)$ space. -/
private noncomputable def tmCeilDivRaw : TM2Spec nat2Enc natEnc (fun p => ceilDiv p.1 p.2) :=
  let mNum := TM2Spec.comp (TM2Spec.pair tmNatAdd (TM2Spec.const nat2Enc natEnc 1)) tmNatSub
  let mFull := TM2Spec.comp (TM2Spec.pair mNum (TM2Spec.snd natEnc natEnc)) tmNatDiv
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCeilDivRaw_timeOf_le (p : ℕ × ℕ) :
    tmCeilDivRaw.timeOf p ≤ 3000000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 3000000000 := by
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hIn : (pairBitEnc natEnc natEnc p).length ≤ 2 * L := by rw [pairBitEnc_length]; dsimp only [L]; omega
  have hSnd : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only [L]; omega
  have hAddLen : (natEnc (p.1 + p.2)).length ≤ L := by have := natEnc_length_add_le p.1 p.2; dsimp only [L]; omega
  have hNumLen : (natEnc (p.1 + p.2 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) hAddLen
  have hNum : (TM2Spec.comp (TM2Spec.pair tmNatAdd (TM2Spec.const nat2Enc natEnc 1)) tmNatSub).timeOf p ≤ 200 * L + 300 := by
    have ha := tmNatAdd_timeOf_le p
    have hc1 : (TM2Spec.const nat2Enc natEnc 1).timeOf p ≤ 4 * L + 8 := by rw [tm2Spec_const_timeOf]; dsimp only [nat2Enc]; omega
    have hp := ae_pair_time tmNatAdd (TM2Spec.const nat2Enc natEnc 1) p ha hc1
    have hs := tmNatSub_timeOf_le (p.1 + p.2, 1)
    dsimp only at hs
    refine le_trans (ae_comp_time _ tmNatSub p hp hs) ?_
    simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [L] at *; omega
  dsimp only [tmCeilDivRaw, TM2Spec.weaken]
  have hp := ae_pair_time _ (TM2Spec.snd natEnc natEnc) p hNum hSnd
  have hd : tmNatDiv.timeOf (p.1 + p.2 - 1, p.2) ≤ 1200000000 * L ^ 2 + 300000000 := by
    have h1 := tmNatDiv_timeOf_le (p.1 + p.2 - 1, p.2)
    dsimp only at h1
    have h2 : ((natEnc (p.1 + p.2 - 1)).length + (natEnc p.2).length + 1) ^ 2 ≤ (2 * L) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [L] at hNumLen ⊢; omega) 2
    have h4 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
    nlinarith
  have hdivL : (natEnc ((p.1 + p.2 - 1) / p.2)).length ≤ L := le_trans (natEnc_length_div_le _ _) hNumLen
  refine le_trans (ae_comp_time _ tmNatDiv p hp hd) ?_
  simp only [pairBitEnc_length] at *
  dsimp only [L] at *; nlinarith

private lemma tmCeilDivRaw_spaceOf_le (p : ℕ × ℕ) :
    tmCeilDivRaw.spaceOf p ≤ 80000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 80000 := by
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hIn : (pairBitEnc natEnc natEnc p).length ≤ 2 * L := by rw [pairBitEnc_length]; dsimp only [L]; omega
  have hSnd : (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 4 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only [L]; omega
  have hAddLen : (natEnc (p.1 + p.2)).length ≤ L := by have := natEnc_length_add_le p.1 p.2; dsimp only [L]; omega
  have hNumLen : (natEnc (p.1 + p.2 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) hAddLen
  have hNum : (TM2Spec.comp (TM2Spec.pair tmNatAdd (TM2Spec.const nat2Enc natEnc 1)) tmNatSub).spaceOf p ≤ 60 * L + 60 := by
    have ha := tmNatAdd_spaceOf_le p
    have hc1 : (TM2Spec.const nat2Enc natEnc 1).spaceOf p ≤ 2 * L + 3 := by rw [tm2Spec_const_spaceOf, natEnc_length_one]; dsimp only [nat2Enc]; omega
    have hp := ae_pair_space tmNatAdd (TM2Spec.const nat2Enc natEnc 1) p ha hc1
    have hs := tmNatSub_spaceOf_le (p.1 + p.2, 1)
    dsimp only at hs
    refine le_trans (ae_comp_space _ tmNatSub p hp hs) ?_
    simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [L] at *; omega
  dsimp only [tmCeilDivRaw, TM2Spec.weaken]
  have hp := ae_pair_space _ (TM2Spec.snd natEnc natEnc) p hNum hSnd
  have hd : tmNatDiv.spaceOf (p.1 + p.2 - 1, p.2) ≤ 44000 * L + 22000 := by
    have h1 := tmNatDiv_spaceOf_le (p.1 + p.2 - 1, p.2)
    dsimp only at h1
    have h2 : (natEnc (p.1 + p.2 - 1)).length + (natEnc p.2).length + 1 ≤ 2 * L := by
      dsimp only [L] at hNumLen ⊢; omega
    nlinarith
  have hdivL : (natEnc ((p.1 + p.2 - 1) / p.2)).length ≤ L := le_trans (natEnc_length_div_le _ _) hNumLen
  refine le_trans (ae_comp_space _ tmNatDiv p hp hd) ?_
  simp only [pairBitEnc_length] at *; dsimp only [L] at *; omega

noncomputable def tmCeilDiv : TM2Spec nat2Enc natEnc (fun p => ceilDiv p.1 p.2) :=
  tmCeilDivRaw.weaken (fun _ => rfl)
    (fun p => 3000000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 3000000000)
    (fun p => 80000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 80000)
    (fun p => tmCeilDivRaw_timeOf_le p)
    (fun p => tmCeilDivRaw_spaceOf_le p)

lemma tmCeilDiv_timeOf_le (p : ℕ × ℕ) :
    tmCeilDiv.timeOf p ≤ 3000000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 3000000000 :=
  le_rfl

lemma tmCeilDiv_spaceOf_le (p : ℕ × ℕ) :
    tmCeilDiv.spaceOf p ≤ 80000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 80000 :=
  le_rfl

/-- Ceiling square root `n ↦ ceilSqrt n` calling `tmNatISqrt` and `tmNatMul M`. -/
private noncomputable def tmCeilSqrtRaw (M : MulOracle) : TM2Spec natEnc natEnc ceilSqrt :=
  let mSq := TM2Spec.comp (TM2Spec.pair tmNatISqrt tmNatISqrt) (tmNatMul M)
  let mTest := TM2Spec.comp (TM2Spec.pair mSq (TM2Spec.id natEnc)) tmNatEq
  let mInc := TM2Spec.comp (TM2Spec.pair tmNatISqrt (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  let mFull := TM2Spec.cond mTest tmNatISqrt mInc
  mFull.weaken (fun n => by simp only [ceilSqrt, decide_eq_true_eq])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCeilSqrtRaw_timeOf_le (M : MulOracle) (n : ℕ) :
    (tmCeilSqrtRaw M).timeOf n ≤
      16000000000 * ((natEnc n).length + 1) ^ 2 + 32 * mulTimeBound M (2 * (natEnc n).length) + 16000000000 := by
  set L := (natEnc n).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hSlen : (natEnc (Nat.sqrt n)).length ≤ (natEnc n).length := natEnc_length_mono (Nat.sqrt_le_self n)
  have hSqLen : (natEnc (Nat.sqrt n * Nat.sqrt n)).length ≤ (natEnc n).length :=
    natEnc_length_mono (Nat.sqrt_le n)
  have hIncLen : (natEnc (Nat.sqrt n + 1)).length ≤ L := by
    have := natEnc_length_succ_le (Nat.sqrt n); dsimp only [L]; omega
  have hIsqrt := tmNatISqrt_timeOf_le n
  have hMul : (tmNatMul M).timeOf (Nat.sqrt n, Nat.sqrt n) ≤
      2 * mulTimeBound M (2 * (natEnc n).length) + 64 * L + 50 := by
    have hm := tmNatMul_timeOf_le M (Nat.sqrt n, Nat.sqrt n)
    dsimp only at hm
    have hmt : M.time ((natEnc (Nat.sqrt n)).length + (natEnc (Nat.sqrt n)).length) ≤
        mulTimeBound M (2 * (natEnc n).length) := le_mulTimeBound M (by omega)
    dsimp only [L]; omega
  have hSq : (TM2Spec.comp (TM2Spec.pair tmNatISqrt tmNatISqrt) (tmNatMul M)).timeOf n ≤
      1300000000 * L ^ 2 + 4 * mulTimeBound M (2 * (natEnc n).length) + 1300000000 := by
    have hp := ae_pair_time tmNatISqrt tmNatISqrt n hIsqrt hIsqrt
    refine le_trans (ae_comp_time _ (tmNatMul M) n hp hMul) ?_
    simp only [pairBitEnc_length]; dsimp only [L] at *; nlinarith
  have hTest : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair tmNatISqrt tmNatISqrt) (tmNatMul M))
      (TM2Spec.id natEnc)) tmNatEq).timeOf n ≤
      5500000000 * L ^ 2 + 16 * mulTimeBound M (2 * (natEnc n).length) + 5500000000 := by
    have hid : (TM2Spec.id natEnc).timeOf n ≤ 4 * L + 8 := by rw [tm2Spec_id_timeOf]; dsimp only [L]; omega
    have hp := ae_pair_time _ (TM2Spec.id natEnc) n hSq hid
    have heq := tmNatEq_timeOf_le (Nat.sqrt n * Nat.sqrt n, n)
    dsimp only at heq
    refine le_trans (ae_comp_time _ tmNatEq n hp heq) ?_
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at *; nlinarith
  have hInc : (TM2Spec.comp (TM2Spec.pair tmNatISqrt (TM2Spec.const natEnc natEnc 1)) tmNatAdd).timeOf n ≤
      700000000 * L ^ 2 + 700000000 := by
    have hc1 : (TM2Spec.const natEnc natEnc 1).timeOf n ≤ 2 * L + 8 := by rw [tm2Spec_const_timeOf]; dsimp only [L]; omega
    have hp := ae_pair_time tmNatISqrt (TM2Spec.const natEnc natEnc 1) n hIsqrt hc1
    have ha := tmNatAdd_timeOf_le (Nat.sqrt n, 1)
    dsimp only at ha
    refine le_trans (ae_comp_time _ tmNatAdd n hp ha) ?_
    simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [L] at *; nlinarith
  dsimp only [tmCeilSqrtRaw, TM2Spec.weaken]
  refine le_trans (ae_cond_time _ tmNatISqrt _ n hTest (tBranch := 700000000 * L ^ 2 + 700000000) (by split_ifs <;> (dsimp only [L] at *; nlinarith))) ?_
  have hout : (natEnc (if decide (Nat.sqrt n * Nat.sqrt n = n) = true then Nat.sqrt n else Nat.sqrt n + 1)).length ≤ L := by
    split_ifs <;> omega
  dsimp only [L] at *; nlinarith

private lemma tmCeilSqrtRaw_spaceOf_le (M : MulOracle) (n : ℕ) :
    (tmCeilSqrtRaw M).spaceOf n ≤ 60000 * ((natEnc n).length + 1) + mulSpaceBound M (2 * (natEnc n).length) + 60000 := by
  set L := (natEnc n).length + 1
  have hSlen : (natEnc (Nat.sqrt n)).length ≤ (natEnc n).length := natEnc_length_mono (Nat.sqrt_le_self n)
  have hSqLen : (natEnc (Nat.sqrt n * Nat.sqrt n)).length ≤ (natEnc n).length := natEnc_length_mono (Nat.sqrt_le n)
  have hIncLen : (natEnc (Nat.sqrt n + 1)).length ≤ L := by
    have := natEnc_length_succ_le (Nat.sqrt n); dsimp only [L]; omega
  have hIsqrt := tmNatISqrt_spaceOf_le n
  have hMul : (tmNatMul M).spaceOf (Nat.sqrt n, Nat.sqrt n) ≤ mulSpaceBound M (2 * (natEnc n).length) := by
    have hm := tmNatMul_spaceOf_le M (Nat.sqrt n, Nat.sqrt n)
    dsimp only at hm
    have hmt : M.time ((natEnc (Nat.sqrt n)).length + (natEnc (Nat.sqrt n)).length) ≤
        mulTimeBound M (2 * (natEnc n).length) := le_mulTimeBound M (by omega)
    have hmul := Nat.mul_le_mul_right (maxPushCount M.tm) hmt
    unfold mulSpaceBound; omega
  have hSq : (TM2Spec.comp (TM2Spec.pair tmNatISqrt tmNatISqrt) (tmNatMul M)).spaceOf n ≤
      25000 * L + mulSpaceBound M (2 * (natEnc n).length) + 25000 := by
    have hp := ae_pair_space tmNatISqrt tmNatISqrt n hIsqrt hIsqrt
    refine le_trans (ae_comp_space _ (tmNatMul M) n hp hMul) ?_
    simp only [pairBitEnc_length]; dsimp only [L] at *; omega
  have hTest : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair tmNatISqrt tmNatISqrt) (tmNatMul M))
      (TM2Spec.id natEnc)) tmNatEq).spaceOf n ≤
      26000 * L + mulSpaceBound M (2 * (natEnc n).length) + 26000 := by
    have hid : (TM2Spec.id natEnc).spaceOf n ≤ 3 * L + 2 := by rw [tm2Spec_id_spaceOf]; dsimp only [L]; omega
    have hp := ae_pair_space _ (TM2Spec.id natEnc) n hSq hid
    have heq := tmNatEq_spaceOf_le (Nat.sqrt n * Nat.sqrt n, n)
    dsimp only at heq
    refine le_trans (ae_comp_space _ tmNatEq n hp heq) ?_
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at *; omega
  have hInc : (TM2Spec.comp (TM2Spec.pair tmNatISqrt (TM2Spec.const natEnc natEnc 1)) tmNatAdd).spaceOf n ≤
      13000 * L + 13000 := by
    have hc1 : (TM2Spec.const natEnc natEnc 1).spaceOf n ≤ L + 2 := by rw [tm2Spec_const_spaceOf, natEnc_length_one]; dsimp only [L]; omega
    have hp := ae_pair_space tmNatISqrt (TM2Spec.const natEnc natEnc 1) n hIsqrt hc1
    have ha := tmNatAdd_spaceOf_le (Nat.sqrt n, 1)
    dsimp only at ha
    refine le_trans (ae_comp_space _ tmNatAdd n hp ha) ?_
    simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [L] at *; omega
  dsimp only [tmCeilSqrtRaw, TM2Spec.weaken]
  refine le_trans (ae_cond_space _ tmNatISqrt _ n hTest (sBranch := 13000 * L + 13000) (by split_ifs <;> omega)) ?_
  have hout : (natEnc (if decide (Nat.sqrt n * Nat.sqrt n = n) = true then Nat.sqrt n else Nat.sqrt n + 1)).length ≤ L := by
    split_ifs <;> omega
  dsimp only [L] at *; omega

noncomputable def tmCeilSqrt (M : MulOracle) : TM2Spec natEnc natEnc ceilSqrt :=
  (tmCeilSqrtRaw M).weaken (fun _ => rfl)
    (fun n => 16000000000 * ((natEnc n).length + 1) ^ 2 + 32 * mulTimeBound M (2 * (natEnc n).length) + 16000000000)
    (fun n => 60000 * ((natEnc n).length + 1) + mulSpaceBound M (2 * (natEnc n).length) + 60000)
    (tmCeilSqrtRaw_timeOf_le M)
    (tmCeilSqrtRaw_spaceOf_le M)

lemma tmCeilSqrt_timeOf_le (M : MulOracle) (n : ℕ) :
    (tmCeilSqrt M).timeOf n ≤
      16000000000 * ((natEnc n).length + 1) ^ 2 + 32 * mulTimeBound M (2 * (natEnc n).length) + 16000000000 :=
  le_rfl

lemma tmCeilSqrt_spaceOf_le (M : MulOracle) (n : ℕ) :
    (tmCeilSqrt M).spaceOf n ≤ 60000 * ((natEnc n).length + 1) + mulSpaceBound M (2 * (natEnc n).length) + 60000 :=
  le_rfl

private noncomputable def tmOddStartRaw : TM2Spec natEnc natEnc oddStart :=
  let mInc := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  let mFull := TM2Spec.cond tmNatMod2 (TM2Spec.id natEnc) mInc
  mFull.weaken (fun a => by simp only [oddStart, decide_eq_true_eq])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmOddStartRaw_timeOf_le (a : ℕ) :
    tmOddStartRaw.timeOf a ≤ 320 * ((natEnc a).length + 1) + 500 := by
  set L := (natEnc a).length + 1
  have ht := tmNatMod2_timeOf_le a
  have hid : (TM2Spec.id natEnc).timeOf a ≤ 4 * L + 6 := by rw [tm2Spec_id_timeOf]; dsimp only [L]; omega
  have hc1 : (TM2Spec.const natEnc natEnc 1).timeOf a ≤ 2 * L + 8 := by rw [tm2Spec_const_timeOf]; dsimp only [L]; omega
  have hInc : (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd).timeOf a ≤ 120 * L + 220 := by
    have hp := ae_pair_time (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) a hid hc1
    have ha := tmNatAdd_timeOf_le (a, 1); dsimp only at ha
    have haL : (natEnc (a + 1)).length ≤ L := by have := natEnc_length_succ_le a; dsimp only [L]; omega
    refine le_trans (ae_comp_time _ tmNatAdd a hp ha) ?_
    simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [L] at *; omega
  dsimp only [tmOddStartRaw, TM2Spec.weaken]
  refine le_trans (ae_cond_time tmNatMod2 (TM2Spec.id natEnc) _ a ht (tBranch := 120 * L + 220) (by split_ifs <;> omega)) ?_
  have hout : (natEnc (if decide (a % 2 = 1) = true then a else a + 1)).length ≤ L := by
    split_ifs
    · dsimp only [L]; omega
    · have := natEnc_length_succ_le a; dsimp only [L]; omega
  dsimp only [L] at *; omega

private lemma tmOddStartRaw_spaceOf_le (a : ℕ) :
    tmOddStartRaw.spaceOf a ≤ 40 * ((natEnc a).length + 1) + 40 := by
  set L := (natEnc a).length + 1
  have ht := tmNatMod2_spaceOf_le a
  have hid : (TM2Spec.id natEnc).spaceOf a ≤ 3 * L + 2 := by rw [tm2Spec_id_spaceOf]; dsimp only [L]; omega
  have hc1 : (TM2Spec.const natEnc natEnc 1).spaceOf a ≤ L + 2 := by rw [tm2Spec_const_spaceOf, natEnc_length_one]; dsimp only [L]; omega
  have hInc : (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd).spaceOf a ≤ 24 * L + 24 := by
    have hp := ae_pair_space (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) a hid hc1
    have ha := tmNatAdd_spaceOf_le (a, 1)
    have haL : (natEnc (a + 1)).length ≤ L := by have := natEnc_length_succ_le a; dsimp only [L]; omega
    refine le_trans (ae_comp_space _ tmNatAdd a hp ha) ?_
    simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [L] at *; omega
  dsimp only [tmOddStartRaw, TM2Spec.weaken]
  refine le_trans (ae_cond_space tmNatMod2 (TM2Spec.id natEnc) _ a ht (sBranch := 24 * L + 24) (by split_ifs <;> omega)) ?_
  have hout : (natEnc (if decide (a % 2 = 1) = true then a else a + 1)).length ≤ L := by
    split_ifs
    · dsimp only [L]; omega
    · have := natEnc_length_succ_le a; dsimp only [L]; omega
  dsimp only [L] at *; omega

noncomputable def tmOddStart : TM2Spec natEnc natEnc oddStart :=
  tmOddStartRaw.weaken (fun _ => rfl)
    (fun a => 320 * ((natEnc a).length + 1) + 500)
    (fun a => 40 * ((natEnc a).length + 1) + 40)
    (fun p => tmOddStartRaw_timeOf_le p)
    (fun p => tmOddStartRaw_spaceOf_le p)

lemma tmOddStart_timeOf_le (a : ℕ) :
    tmOddStart.timeOf a ≤ 320 * ((natEnc a).length + 1) + 500 :=
  le_rfl

lemma tmOddStart_spaceOf_le (a : ℕ) :
    tmOddStart.spaceOf a ≤ 40 * ((natEnc a).length + 1) + 40 :=
  le_rfl

private noncomputable def tmOddHiRaw : TM2Spec natEnc natEnc oddHi :=
  let mDec := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub
  let mFull := TM2Spec.cond tmNatMod2 (TM2Spec.id natEnc) mDec
  mFull.weaken (fun a => by simp only [oddHi, decide_eq_true_eq])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmOddHiRaw_timeOf_le (a : ℕ) :
    tmOddHiRaw.timeOf a ≤ 320 * ((natEnc a).length + 1) + 500 := by
  set L := (natEnc a).length + 1
  have ht := tmNatMod2_timeOf_le a
  have hid : (TM2Spec.id natEnc).timeOf a ≤ 4 * L + 6 := by rw [tm2Spec_id_timeOf]; dsimp only [L]; omega
  have hc1 : (TM2Spec.const natEnc natEnc 1).timeOf a ≤ 2 * L + 8 := by rw [tm2Spec_const_timeOf]; dsimp only [L]; omega
  have hDec : (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub).timeOf a ≤ 120 * L + 220 := by
    have hp := ae_pair_time (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) a hid hc1
    have hs := tmNatSub_timeOf_le (a, 1); dsimp only at hs
    have hsL : (natEnc (a - 1)).length ≤ L := le_trans (natEnc_length_sub_le a 1) (by dsimp only [L]; omega)
    refine le_trans (ae_comp_time _ tmNatSub a hp hs) ?_
    simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [L] at *; omega
  dsimp only [tmOddHiRaw, TM2Spec.weaken]
  refine le_trans (ae_cond_time tmNatMod2 (TM2Spec.id natEnc) _ a ht (tBranch := 120 * L + 220) (by split_ifs <;> omega)) ?_
  have hout : (natEnc (if decide (a % 2 = 1) = true then a else a - 1)).length ≤ L := by
    split_ifs
    · dsimp only [L]; omega
    · exact le_trans (natEnc_length_sub_le a 1) (by dsimp only [L]; omega)
  dsimp only [L] at *; omega

private lemma tmOddHiRaw_spaceOf_le (a : ℕ) :
    tmOddHiRaw.spaceOf a ≤ 40 * ((natEnc a).length + 1) + 40 := by
  set L := (natEnc a).length + 1
  have ht := tmNatMod2_spaceOf_le a
  have hid : (TM2Spec.id natEnc).spaceOf a ≤ 3 * L + 2 := by rw [tm2Spec_id_spaceOf]; dsimp only [L]; omega
  have hc1 : (TM2Spec.const natEnc natEnc 1).spaceOf a ≤ L + 2 := by rw [tm2Spec_const_spaceOf, natEnc_length_one]; dsimp only [L]; omega
  have hDec : (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub).spaceOf a ≤ 20 * L + 20 := by
    have hp := ae_pair_space (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) a hid hc1
    have hs := tmNatSub_spaceOf_le (a, 1)
    have hsL : (natEnc (a - 1)).length ≤ L := le_trans (natEnc_length_sub_le a 1) (by dsimp only [L]; omega)
    refine le_trans (ae_comp_space _ tmNatSub a hp hs) ?_
    simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [L] at *; omega
  dsimp only [tmOddHiRaw, TM2Spec.weaken]
  refine le_trans (ae_cond_space tmNatMod2 (TM2Spec.id natEnc) _ a ht (sBranch := 20 * L + 20) (by split_ifs <;> omega)) ?_
  have hout : (natEnc (if decide (a % 2 = 1) = true then a else a - 1)).length ≤ L := by
    split_ifs
    · dsimp only [L]; omega
    · exact le_trans (natEnc_length_sub_le a 1) (by dsimp only [L]; omega)
  dsimp only [L] at *; omega

noncomputable def tmOddHi : TM2Spec natEnc natEnc oddHi :=
  tmOddHiRaw.weaken (fun _ => rfl)
    (fun a => 320 * ((natEnc a).length + 1) + 500)
    (fun a => 40 * ((natEnc a).length + 1) + 40)
    (fun p => tmOddHiRaw_timeOf_le p)
    (fun p => tmOddHiRaw_spaceOf_le p)

lemma tmOddHi_timeOf_le (a : ℕ) :
    tmOddHi.timeOf a ≤ 320 * ((natEnc a).length + 1) + 500 :=
  le_rfl

lemma tmOddHi_spaceOf_le (a : ℕ) :
    tmOddHi.spaceOf a ≤ 40 * ((natEnc a).length + 1) + 40 :=
  le_rfl

/-! ### 4.2 Gap-Stream Scaler (`tmScaleGapStream`) & Single-Run Extractor (`tmExtractRunGaps`) -/

private lemma flatMap_singleton_eq_map {α β : Type} (f : α → β) (xs : List α) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Linear-pass gap scaler `(c, gs) ↦ gs.map (c * ·)` via `tmFlatMapCtx` and `tmNatMul M`. -/
noncomputable def tmScaleGapStream (M : MulOracle) :
    TM2Spec (pairBitEnc natEnc natListEnc) natListEnc (fun p => p.2.map (p.1 * ·)) :=
  let mOne : TM2Spec nat2Enc natListEnc (fun p : ℕ × ℕ => [p.1 * p.2]) :=
    TM2Spec.comp (TM2Spec.pair (tmNatMul M) (tmListNil nat2Enc natEnc)) (tmListCons natEnc)
  let mFull := tmFlatMapCtx natEnc natEnc natEnc mOne
  mFull.weaken (fun p => flatMap_singleton_eq_map (p.1 * ·) p.2)
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma gapStreamBits_map_mul_le (c : ℕ) (gs : List ℕ) :
    gapStreamBits (gs.map (c * ·)) ≤ gs.length * (scNatEnc c).length + gapStreamBits gs := by
  induction gs with
  | nil => simp [gapStreamBits]
  | cons g rest ih =>
    simp only [List.map_cons, gapStreamBits_cons, List.length_cons]
    have hmul : (scNatEnc (c * g)).length ≤ (scNatEnc c).length + (scNatEnc g).length := by
      have := natEnc_length_mul_le c g; simp only [natEnc_eq_scNatEnc] at this; exact this
    nlinarith

private lemma mulTimeBound_le_of_le (M : MulOracle) {a b : ℕ} (h : a ≤ b) :
    mulTimeBound M a ≤ mulTimeBound M b :=
  Finset.sup_mono (Finset.range_mono (by omega))

lemma tmScaleGapStream_timeOf_le_exact (M : MulOracle) (c : ℕ) (gs : List ℕ) :
    (tmScaleGapStream M).timeOf (c, gs) ≤
      700 * (gs.map fun g => mulTimeBound M ((natEnc c).length + (natEnc g).length)).sum +
        25000 * (gs.length * ((natEnc c).length + 1) + gapStreamBits gs) +
        40 * (natEnc c).length + 100 := by
  let mOne : TM2Spec nat2Enc natListEnc (fun p : ℕ × ℕ => [p.1 * p.2]) :=
    TM2Spec.comp (TM2Spec.pair (tmNatMul M) (tmListNil nat2Enc natEnc)) (tmListCons natEnc)
  have hone_time : ∀ g : ℕ,
      mOne.timeOf (c, g) + (natEnc c).length + (natEnc g).length + (listBitEnc natEnc [c * g]).length + 1 ≤
        16 * mulTimeBound M ((natEnc c).length + (natEnc g).length) +
          600 * ((natEnc c).length + (natEnc g).length + 1) := by
    intro g
    have hmul : (tmNatMul M).timeOf (c, g) ≤
        2 * mulTimeBound M ((natEnc c).length + (natEnc g).length) +
          32 * ((natEnc c).length + (natEnc g).length + 1) + 50 := by
      have h1 := tmNatMul_timeOf_le M (c, g); dsimp only at h1
      have h2 := le_mulTimeBound M (le_refl ((natEnc c).length + (natEnc g).length))
      omega
    have hnil : (tmListNil nat2Enc natEnc).timeOf (c, g) ≤ 4 * (natEnc c).length + 2 * (natEnc g).length + 9 := by
      have h1 := tmListNil_timeOf_le nat2Enc natEnc (c, g)
      have h2 : (nat2Enc (c, g)).length = 2 * (natEnc c).length + 2 + (natEnc g).length := pairBitEnc_length _ _ (c, g)
      omega
    have hmlen : (natEnc (c * g)).length ≤ (natEnc c).length + (natEnc g).length := natEnc_length_mul_le c g
    have hp := ae_pair_time (tmNatMul M) (tmListNil nat2Enc natEnc) (c, g) hmul hnil
    have hcs := tmListCons_timeOf_le natEnc (c * g, ([] : List ℕ))
    have hc := ae_comp_time _ (tmListCons natEnc) (c, g) hp hcs
    have hsing : (listBitEnc natEnc [c * g]).length = 2 * (natEnc (c * g)).length + 2 := by
      simp [listBitEnc, doubleBits_length]
    have hnilL : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
    have h2 : (nat2Enc (c, g)).length = 2 * (natEnc c).length + 2 + (natEnc g).length := pairBitEnc_length _ _ (c, g)
    dsimp only [mOne]
    simp only [pairBitEnc_length, hnilL, hsing, h2] at hp hcs hc ⊢
    omega
  have hsum : flatMapTimeCost natEnc natEnc natEnc mOne c gs ≤
      16 * (gs.map fun g => mulTimeBound M ((natEnc c).length + (natEnc g).length)).sum +
        600 * (gs.length * ((natEnc c).length + 1) + gapStreamBits gs) := by
    induction gs with
    | nil => simp [flatMapTimeCost, gapStreamBits]
    | cons g rest ih =>
      simp only [flatMapTimeCost, List.map_cons, List.sum_cons, List.length_cons, gapStreamBits_cons]
      have h1 := hone_time g
      unfold flatMapTimeCost at ih
      rw [← natEnc_eq_scNatEnc]
      nlinarith
  have hflat := tmFlatMapCtx_timeOf_le natEnc natEnc natEnc mOne c gs
  have heq : gs.flatMap (fun g => [c * g]) = gs.map (c * ·) := flatMap_singleton_eq_map (c * ·) gs
  have hinL : (listBitEnc natEnc gs).length = 2 * gapStreamBits gs := natListEnc_length_eq gs
  have houtL : (listBitEnc natEnc (gs.map (c * ·))).length = 2 * gapStreamBits (gs.map (c * ·)) := natListEnc_length_eq _
  have hmapB := gapStreamBits_map_mul_le c gs
  rw [← natEnc_eq_scNatEnc] at hmapB
  dsimp only [tmScaleGapStream, TM2Spec.weaken]
  refine le_trans hflat ?_
  rw [heq, hinL, houtL]
  have hgl : gs.length * (natEnc c).length ≤ gs.length * ((natEnc c).length + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

lemma tmScaleGapStream_timeOf_le (M : MulOracle) (c : ℕ) (gs : List ℕ) (W : ℕ)
    (hW : ∀ g ∈ gs, (natEnc c).length + (natEnc g).length ≤ W) :
    (tmScaleGapStream M).timeOf (c, gs) ≤
      700 * gs.length * mulTimeBound M W +
        25000 * (gs.length * ((natEnc c).length + 1) + gapStreamBits gs) +
        40 * (natEnc c).length + 100 := by
  have hsum : (gs.map fun g => mulTimeBound M ((natEnc c).length + (natEnc g).length)).sum ≤
      gs.length * mulTimeBound M W := by
    induction gs with
    | nil => simp
    | cons g rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := mulTimeBound_le_of_le M (hW g (by simp))
      have h2 := ih (fun x hx => hW x (by simp [hx]))
      nlinarith
  have hex := tmScaleGapStream_timeOf_le_exact M c gs
  nlinarith

lemma tmScaleGapStream_spaceOf_le (M : MulOracle) (c : ℕ) (gs : List ℕ) (W : ℕ)
    (hW : ∀ g ∈ gs, (natEnc c).length + (natEnc g).length ≤ W) :
    (tmScaleGapStream M).spaceOf (c, gs) ≤
      16 * mulSpaceBound M W + 600 * (gs.length * ((natEnc c).length + 1) + gapStreamBits gs + (natEnc c).length + W + 1) := by
  let mOne : TM2Spec nat2Enc natListEnc (fun p : ℕ × ℕ => [p.1 * p.2]) :=
    TM2Spec.comp (TM2Spec.pair (tmNatMul M) (tmListNil nat2Enc natEnc)) (tmListCons natEnc)
  have hmax : flatMapMaxSpace natEnc natEnc natEnc mOne c gs ≤
      4 * mulSpaceBound M W + 100 * (W + 1) := by
    refine flatMapMaxSpace_le_of_forall natEnc natEnc natEnc mOne c gs fun g hg => ?_
    have hWg := hW g hg
    have hmul : (tmNatMul M).spaceOf (c, g) ≤ mulSpaceBound M W := by
      have h1 := tmNatMul_spaceOf_le M (c, g); dsimp only at h1
      have h2 := Nat.mul_le_mul_right (maxPushCount M.tm) (le_mulTimeBound M hWg)
      unfold mulSpaceBound; omega
    have hnil : (tmListNil nat2Enc natEnc).spaceOf (c, g) ≤ 2 * W + 3 := by
      have h1 := tmListNil_spaceOf_le nat2Enc natEnc (c, g)
      have h2 : (nat2Enc (c, g)).length = 2 * (natEnc c).length + 2 + (natEnc g).length := pairBitEnc_length _ _ (c, g)
      omega
    have hmlen : (natEnc (c * g)).length ≤ W := le_trans (natEnc_length_mul_le c g) hWg
    have hp := ae_pair_space (tmNatMul M) (tmListNil nat2Enc natEnc) (c, g) hmul hnil
    have hcs := tmListCons_spaceOf_le natEnc (c * g, ([] : List ℕ))
    have hc := ae_comp_space _ (tmListCons natEnc) (c, g) hp hcs
    have hsing : (listBitEnc natEnc [c * g]).length = 2 * (natEnc (c * g)).length + 2 := by
      simp [listBitEnc, doubleBits_length]
    have hnilL : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
    have h2 : (nat2Enc (c, g)).length = 2 * (natEnc c).length + 2 + (natEnc g).length := pairBitEnc_length _ _ (c, g)
    dsimp only [mOne]
    simp only [pairBitEnc_length, hnilL, hsing, h2] at hp hcs hc ⊢
    omega
  have hflat := tmFlatMapCtx_spaceOf_le natEnc natEnc natEnc mOne c gs
  have heq : gs.flatMap (fun g => [c * g]) = gs.map (c * ·) := flatMap_singleton_eq_map (c * ·) gs
  have hinL : (listBitEnc natEnc gs).length = 2 * gapStreamBits gs := natListEnc_length_eq gs
  have houtL : (listBitEnc natEnc (gs.map (c * ·))).length = 2 * gapStreamBits (gs.map (c * ·)) := natListEnc_length_eq _
  have hmapB := gapStreamBits_map_mul_le c gs
  rw [← natEnc_eq_scNatEnc] at hmapB
  dsimp only [tmScaleGapStream, TM2Spec.weaken]
  refine le_trans hflat ?_
  rw [heq, hinL, houtL]
  nlinarith


/-- Maximum bit-length of an element in a list of naturals. -/
def maxBitLen (xs : List ℕ) : ℕ :=
  (xs.map (fun x => (natEnc x).length)).foldl max 0

lemma natEnc_length_le_maxBitLen {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    (natEnc x).length ≤ maxBitLen xs := by
  unfold maxBitLen
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_max]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact foldl_max_ge_init _ _
    · exact le_trans (ih hmem) (foldl_max_mono (Nat.zero_le _) _)

lemma maxBitLen_le_of_forall {xs : List ℕ} {B : ℕ} (h : ∀ x ∈ xs, (natEnc x).length ≤ B) :
    maxBitLen xs ≤ B := by
  unfold maxBitLen
  refine foldl_max_le_of_forall (Nat.zero_le B) fun y hy => ?_
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact h x hx

lemma maxBitLen_le_gapStreamBits (xs : List ℕ) : maxBitLen xs ≤ gapStreamBits xs := by
  refine maxBitLen_le_of_forall fun x hx => ?_
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [gapStreamBits_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [natEnc_eq_scNatEnc]; omega
    · have := ih hmem; omega

/-- Per-gap multiplication cost sum for scaling a gap stream `sc` by `a^2`, avoiding uniform
`maxBitLen` inflation from the leading element `p₀`. -/
def scaleMulCost (M : MulOracle) (a : ℕ) (sc : List ℕ) : ℕ :=
  (sc.map fun g => mulTimeBound M (2 * (natEnc a).length + (natEnc g).length)).sum +
    mulTimeBound M (2 * (natEnc a).length)

lemma scaleMulCost_le_uniform (M : MulOracle) (a : ℕ) (sc : List ℕ) :
    scaleMulCost M a sc ≤ (sc.length + 1) * mulTimeBound M (2 * (natEnc a).length + maxBitLen sc) := by
  unfold scaleMulCost
  have h1 : mulTimeBound M (2 * (natEnc a).length) ≤
      mulTimeBound M (2 * (natEnc a).length + maxBitLen sc) :=
    mulTimeBound_le_of_le M (by omega)
  have h2 : (sc.map fun g => mulTimeBound M (2 * (natEnc a).length + (natEnc g).length)).sum ≤
      sc.length * mulTimeBound M (2 * (natEnc a).length + maxBitLen sc) := by
    have hrec : ∀ l : List ℕ, (∀ g ∈ l, (natEnc g).length ≤ maxBitLen sc) →
        (l.map fun g => mulTimeBound M (2 * (natEnc a).length + (natEnc g).length)).sum ≤
          l.length * mulTimeBound M (2 * (natEnc a).length + maxBitLen sc) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons g rest ih =>
        intro hall
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hg := mulTimeBound_le_of_le M (show 2 * (natEnc a).length + (natEnc g).length ≤
          2 * (natEnc a).length + maxBitLen sc by have := hall g (by simp); omega)
        have hrest := ih (fun x hx => hall x (by simp [hx]))
        nlinarith
    exact hrec sc (fun g hg => natEnc_length_le_maxBitLen hg)
  nlinarith

lemma scaleMulCost_le_linear (M : MulOracle) (a : ℕ) (sc : List ℕ) (W K : ℕ)
    (hK : ∀ k ≤ W, mulTimeBound M k ≤ K * (k + 1))
    (hW : 2 * (natEnc a).length + maxBitLen sc ≤ W) :
    scaleMulCost M a sc ≤
      K * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + (2 * (natEnc a).length + 1)) := by
  unfold scaleMulCost
  have h0 : mulTimeBound M (2 * (natEnc a).length) ≤ K * (2 * (natEnc a).length + 1) :=
    hK (2 * (natEnc a).length) (by omega)
  have hsum : (sc.map fun g => mulTimeBound M (2 * (natEnc a).length + (natEnc g).length)).sum ≤
      K * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc) := by
    have hrec : ∀ l : List ℕ, (∀ g ∈ l, (natEnc g).length ≤ maxBitLen sc) →
        (l.map fun g => mulTimeBound M (2 * (natEnc a).length + (natEnc g).length)).sum ≤
          K * (l.length * (2 * (natEnc a).length + 1) + gapStreamBits l) := by
      intro l
      induction l with
      | nil => intro _; simp [gapStreamBits]
      | cons g rest ih =>
        intro hall
        simp only [List.map_cons, List.sum_cons, List.length_cons, gapStreamBits_cons]
        have hg := hK (2 * (natEnc a).length + (natEnc g).length) (by have := hall g (by simp); omega)
        have hrest := ih (fun x hx => hall x (by simp [hx]))
        rw [← natEnc_eq_scNatEnc]
        nlinarith
    exact hrec sc (fun g hg => natEnc_length_le_maxBitLen hg)
  nlinarith

/-- Encoding for `(a, (X, (X', P)))`. -/
abbrev runInEnc : ℕ × (ℕ × (ℕ × List ℕ)) → List Bool :=
  pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc natEnc natListEnc))

/-- Closed-form time bound function for `tmExtractRunGaps M` (opaque to downstream `whnf`!). -/
def extractRunTimeBound (M : MulOracle) (a X X' : ℕ) (P : List ℕ) : ℕ :=
  let sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
  let L := (natEnc a).length + (natEnc X).length + (natEnc X').length + 1
  20000000000000 * L ^ 2 +
    50000000 * (gapStreamBits P + 1) +
    6000 * scaleMulCost M a sc +
    150000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc)

/-- Closed-form space bound function for `tmExtractRunGaps M` (opaque to downstream `whnf`!). -/
def extractRunSpaceBound (M : MulOracle) (a X X' : ℕ) (P : List ℕ) : ℕ :=
  let sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
  let L := (natEnc a).length + (natEnc X).length + (natEnc X').length + 1
  let W := 2 * (natEnc a).length + maxBitLen sc
  1000000 * L + 6000 * (gapStreamBits P + 1) +
    25 * mulSpaceBound M W +
    900 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W)

/-- **Single-Run Gap-Encoded Extractor (`tmExtractRunGaps`):**
computes `(a, (X, (X', P))) ↦ extractRunGaps a X X' P` in amortized
`O(|P| + (|a|+|X|+|X'|)^2 + |run| * (M(|a^2|, g) + |a| + 1))` time! -/
noncomputable def tmExtractRunGaps (M : MulOracle) :
    TM2Spec runInEnc natListEnc (fun x => extractRunGaps x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let mA : TM2Spec runInEnc natEnc (fun x => x.1) := TM2Spec.fst _ _
  let mRest : TM2Spec runInEnc (pairBitEnc natEnc (pairBitEnc natEnc natListEnc)) (fun x => x.2) := TM2Spec.snd _ _
  let mX : TM2Spec runInEnc natEnc (fun x => x.2.1) := TM2Spec.comp mRest (TM2Spec.fst _ _)
  let mX'P : TM2Spec runInEnc (pairBitEnc natEnc natListEnc) (fun x => x.2.2) := TM2Spec.comp mRest (TM2Spec.snd _ _)
  let mX' : TM2Spec runInEnc natEnc (fun x => x.2.2.1) := TM2Spec.comp mX'P (TM2Spec.fst _ _)
  let mP : TM2Spec runInEnc natListEnc (fun x => x.2.2.2) := TM2Spec.comp mX'P (TM2Spec.snd _ _)
  let mIsZero : TM2Spec runInEnc boolBitEnc (fun x => decide (x.1 = 0)) :=
    TM2Spec.comp (TM2Spec.pair mA (TM2Spec.const runInEnc natEnc 0)) tmNatEq
  let mC : TM2Spec runInEnc natEnc (fun x => x.1 * x.1) :=
    TM2Spec.comp (TM2Spec.pair mA mA) (tmNatMul M)
  let mCeilX : TM2Spec runInEnc natEnc (fun x => ceilDiv x.2.1 (x.1 * x.1)) :=
    TM2Spec.comp (TM2Spec.pair mX mC) tmCeilDiv
  let mAlpha : TM2Spec runInEnc natEnc (fun x => max 1 (ceilDiv x.2.1 (x.1 * x.1))) :=
    TM2Spec.comp (g := fun p : ℕ × ℕ => max p.1 p.2)
      (TM2Spec.pair (TM2Spec.const runInEnc natEnc 1) mCeilX) tmMaxNat
  let mBeta : TM2Spec runInEnc natEnc (fun x => ceilDiv x.2.2.1 (x.1 * x.1)) :=
    TM2Spec.comp (TM2Spec.pair mX' mC) tmCeilDiv
  let mScan : TM2Spec runInEnc natListEnc
      (fun x => scanRangeGaps (max 1 (ceilDiv x.2.1 (x.1 * x.1))) (ceilDiv x.2.2.1 (x.1 * x.1)) x.2.2.2) :=
    TM2Spec.comp (TM2Spec.pair mAlpha (TM2Spec.pair mBeta mP)) tmScanRangeGaps
  let mBranch : TM2Spec runInEnc natListEnc
      (fun x => (scanRangeGaps (max 1 (ceilDiv x.2.1 (x.1 * x.1))) (ceilDiv x.2.2.1 (x.1 * x.1)) x.2.2.2).map ((x.1 * x.1) * ·)) :=
    TM2Spec.comp (TM2Spec.pair mC mScan) (tmScaleGapStream M)
  let mFull := TM2Spec.cond mIsZero (tmListNil runInEnc natEnc) mBranch
  refine mFull.weaken (fun x => by simp only [extractRunGaps, decide_eq_true_eq])
    (fun x => extractRunTimeBound M x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => extractRunSpaceBound M x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun ⟨a, X, X', P⟩ => ?_)
    (fun ⟨a, X, X', P⟩ => ?_)
  · dsimp only [extractRunTimeBound]
    set sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
    set L := (natEnc a).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have haL : (natEnc a).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P)).length ≤ 2 * L + 2 * G + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hRestL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (runInEnc (a, (X, (X', P)))).length ≤ 6 * L + 2 * G + 6 := by
      dsimp only [runInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hA : mA.timeOf (a, (X, (X', P))) ≤ 20 * L + 8 * G + 30 := by
      dsimp only [mA]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hRest : mRest.timeOf (a, (X, (X', P))) ≤ 24 * L + 12 * G + 30 := by
      dsimp only [mRest]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hX : mX.timeOf (a, (X, (X', P))) ≤ 200 * L + 90 * G + 250 := by
      have hf : (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)).timeOf (X, (X', P)) ≤ 12 * L + 6 * G + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mRest _ (a, (X, (X', P))) hRest hf) ?_
      dsimp only; omega
    have hX'P : mX'P.timeOf (a, (X, (X', P))) ≤ 200 * L + 90 * G + 250 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)).timeOf (X, (X', P)) ≤ 14 * L + 8 * G + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mRest _ (a, (X, (X', P))) hRest hs) ?_
      dsimp only; omega
    have hX' : mX'.timeOf (a, (X, (X', P))) ≤ 500 * L + 240 * G + 600 := by
      have hf : (TM2Spec.fst natEnc natListEnc).timeOf (X', P) ≤ 8 * L + 6 * G + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mX'P _ (a, (X, (X', P))) hX'P hf) ?_
      dsimp only; omega
    have hP : mP.timeOf (a, (X, (X', P))) ≤ 500 * L + 240 * G + 600 := by
      have hs : (TM2Spec.snd natEnc natListEnc).timeOf (X', P) ≤ 8 * L + 8 * G + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mX'P _ (a, (X, (X', P))) hX'P hs) ?_
      dsimp only; omega
    have hIsZero : mIsZero.timeOf (a, (X, (X', P))) ≤ 300 * L + 120 * G + 400 := by
      have hc0 : (TM2Spec.const runInEnc natEnc 0).timeOf (a, (X, (X', P))) ≤ 12 * L + 4 * G + 20 := by
        rw [tm2Spec_const_timeOf]; omega
      have hp := ae_pair_time mA _ (a, (X, (X', P))) hA hc0
      have he := tmNatEq_timeOf_le (a, 0); dsimp only at he
      refine le_trans (ae_comp_time _ tmNatEq (a, (X, (X', P))) hp he) ?_
      simp only [pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton]; omega
    have hCLen : (natEnc (a * a)).length ≤ 2 * (natEnc a).length := by
      have := natEnc_length_mul_le a a; omega
    have hCLenL : (natEnc (a * a)).length ≤ 2 * L := by omega
    have hC : mC.timeOf (a, (X, (X', P))) ≤ 4 * mulTimeBound M (2 * (natEnc a).length) + 400 * L + 120 * G + 500 := by
      have hp := ae_pair_time mA mA (a, (X, (X', P))) hA hA
      have hm : (tmNatMul M).timeOf (a, a) ≤ 2 * mulTimeBound M (2 * (natEnc a).length) + 64 * L + 50 := by
        have h1 := tmNatMul_timeOf_le M (a, a); dsimp only at h1
        have h1b := le_mulTimeBound M (show (natEnc a).length + (natEnc a).length ≤ 2 * (natEnc a).length by omega)
        omega
      refine le_trans (ae_comp_time _ (tmNatMul M) (a, (X, (X', P))) hp hm) ?_
      simp only [pairBitEnc_length]; omega
    have hCeilXLen : (natEnc (ceilDiv X (a * a))).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X (a * a))) hXL
    have hAlphaLen : (natEnc (max 1 (ceilDiv X (a * a)))).length ≤ L := by
      cases le_total 1 X with
      | inl h =>
        have : max 1 (ceilDiv X (a * a)) ≤ X := by have := ceilDiv_le_self X (a * a); omega
        exact le_trans (natEnc_length_mono this) hXL
      | inr h =>
        have : max 1 (ceilDiv X (a * a)) ≤ 1 := by have := ceilDiv_le_self X (a * a); omega
        exact le_trans (natEnc_length_mono this) (by rw [natEnc_length_one]; omega)
    have hBetaLen : (natEnc (ceilDiv X' (a * a))).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X' (a * a))) hX'L
    have hDivBound : ∀ n : ℕ, (natEnc n).length ≤ L →
        tmCeilDiv.timeOf (n, a * a) ≤ 27000000000 * L ^ 2 + 3000000000 := by
      intro n hn
      have h1 := tmCeilDiv_timeOf_le (n, a * a); dsimp only at h1
      have h2' : ((natEnc n).length + (natEnc (a * a)).length + 1) ^ 2 ≤ (3 * L) ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [L]; omega) 2
      have h3' : (3 * L) ^ 2 = 9 * L ^ 2 := by ring
      linarith only [h1, h2', h3']
    have hCeilX : mCeilX.timeOf (a, (X, (X', P))) ≤ 65000000000 * L ^ 2 + 20 * mulTimeBound M (2 * (natEnc a).length) + 1000 * G := by
      have hp := ae_pair_time mX mC (a, (X, (X', P))) hX hC
      have hd := hDivBound X hXL
      refine le_trans (ae_comp_time _ tmCeilDiv (a, (X, (X', P))) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hPL, haL, hXL, hX'L, hCLenL, hCeilXLen, hL1, hLsq]
    have hAlpha : mAlpha.timeOf (a, (X, (X', P))) ≤ 300000000000 * L ^ 2 + 100 * mulTimeBound M (2 * (natEnc a).length) + 5000 * G := by
      have hc1 : (TM2Spec.const runInEnc natEnc 1).timeOf (a, (X, (X', P))) ≤ 12 * L + 4 * G + 20 := by
        rw [tm2Spec_const_timeOf]; omega
      have hp := ae_pair_time _ mCeilX (a, (X, (X', P))) hc1 hCeilX
      have hm := tmMaxNat_timeOf_le (1, ceilDiv X (a * a)); dsimp only at hm
      rw [natEnc_length_one] at hm
      refine le_trans (ae_comp_time _ tmMaxNat (a, (X, (X', P))) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]
      linarith only [hPL, haL, hXL, hX'L, hCeilXLen, hAlphaLen, hL1, hLsq]
    have hBeta : mBeta.timeOf (a, (X, (X', P))) ≤ 65000000000 * L ^ 2 + 20 * mulTimeBound M (2 * (natEnc a).length) + 2000 * G := by
      have hp := ae_pair_time mX' mC (a, (X, (X', P))) hX' hC
      have hd := hDivBound X' hX'L
      refine le_trans (ae_comp_time _ tmCeilDiv (a, (X, (X', P))) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hPL, haL, hXL, hX'L, hCLenL, hBetaLen, hL1, hLsq]
    have hScLen : gapStreamBits sc ≤ G + 1 := gapStreamBits_scanRangeGaps_le _ _ P
    have hScan : mScan.timeOf (a, (X, (X', P))) ≤ 2000000000000 * L ^ 2 + 600 * mulTimeBound M (2 * (natEnc a).length) + 2000000 * (G + 1) := by
      have hp2 := ae_pair_time mBeta mP (a, (X, (X', P))) hBeta hP
      have hp1 := ae_pair_time mAlpha _ (a, (X, (X', P))) hAlpha hp2
      have hsr : tmScanRangeGaps.timeOf (max 1 (ceilDiv X (a * a)), (ceilDiv X' (a * a), P)) ≤
          460000 * (2 * L + G + 1) := by
        have h1 := tmScanRangeGaps_timeOf_le (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
        simp only [← natEnc_eq_scNatEnc] at h1; omega
      refine le_trans (ae_comp_time (TM2Spec.pair mAlpha (TM2Spec.pair mBeta mP)) tmScanRangeGaps (a, (X, (X', P))) hp1 hsr) ?_
      simp only [pairBitEnc_length, natListEnc_length_eq]; dsimp only [G, sc] at hScLen ⊢
      linarith only [haL, hXL, hX'L, hAlphaLen, hBetaLen, hScLen, hL1, hLsq]
    have hScale : (tmScaleGapStream M).timeOf (a * a, sc) ≤
        700 * (sc.map fun g => mulTimeBound M (2 * (natEnc a).length + (natEnc g).length)).sum +
          25000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc) +
          80 * (natEnc a).length + 100 := by
      have h1 := tmScaleGapStream_timeOf_le_exact M (a * a) sc
      have hsub : (sc.map fun g => mulTimeBound M ((natEnc (a * a)).length + (natEnc g).length)).sum ≤
          (sc.map fun g => mulTimeBound M (2 * (natEnc a).length + (natEnc g).length)).sum := by
        induction sc with
        | nil => simp
        | cons g rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have hg := mulTimeBound_le_of_le M (show (natEnc (a * a)).length + (natEnc g).length ≤
            2 * (natEnc a).length + (natEnc g).length by omega)
          omega
      have h2 : sc.length * ((natEnc (a * a)).length + 1) ≤ sc.length * (2 * (natEnc a).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      linarith only [h1, hsub, h2, hCLen]
    have hOutBits : gapStreamBits (sc.map ((a * a) * ·)) ≤ sc.length * (2 * (natEnc a).length) + gapStreamBits sc := by
      have h1 := gapStreamBits_map_mul_le (a * a) sc
      rw [← natEnc_eq_scNatEnc] at h1
      have h2 : sc.length * (natEnc (a * a)).length ≤ sc.length * (2 * (natEnc a).length) :=
        Nat.mul_le_mul_left _ hCLen
      omega
    have hscL : sc.length * (2 * (natEnc a).length) ≤ sc.length * (2 * (natEnc a).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hBranch : mBranch.timeOf (a, (X, (X', P))) ≤
        9000000000000 * L ^ 2 + 20000000 * (G + 1) +
          2600 * scaleMulCost M a sc +
          60000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc) := by
      have hp := ae_pair_time mC mScan (a, (X, (X', P))) hC hScan
      refine le_trans (ae_comp_time (TM2Spec.pair mC mScan) (tmScaleGapStream M) (a, (X, (X', P))) hp hScale) ?_
      simp only [pairBitEnc_length, natListEnc_length_eq]; dsimp only [G, sc] at hScLen hOutBits hscL ⊢
      have hscM : scaleMulCost M a (scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P) =
          ((scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P).map fun g =>
            mulTimeBound M (2 * (natEnc a).length + (natEnc g).length)).sum +
            mulTimeBound M (2 * (natEnc a).length) := rfl
      have h0m1 : 0 ≤ ((scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P).map fun g =>
            mulTimeBound M (2 * (natEnc a).length + (natEnc g).length)).sum := Nat.zero_le _
      have h0m2 : 0 ≤ mulTimeBound M (2 * (natEnc a).length) := Nat.zero_le _
      linarith only [haL, hXL, hX'L, hCLenL, hScLen, hOutBits, hL1, hLsq, hscL, hscM, h0m1, h0m2]
    have hNil : (tmListNil runInEnc natEnc).timeOf (a, (X, (X', P))) ≤ 12 * L + 4 * G + 20 := by
      have := tmListNil_timeOf_le runInEnc natEnc (a, (X, (X', P))); omega
    refine le_trans (ae_cond_time mIsZero (tmListNil runInEnc natEnc) mBranch (a, (X, (X', P))) hIsZero
      (tBranch := 9000000000000 * L ^ 2 + 20000000 * (G + 1) +
          2600 * scaleMulCost M a sc +
          60000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc))
      (by
        dsimp only
        split_ifs
        · have h0a : 0 ≤ scaleMulCost M a sc := Nat.zero_le _
          have h0b : 0 ≤ sc.length * (2 * (natEnc a).length + 1) := Nat.zero_le _
          linarith only [hNil, hL1, hLsq, h0a, h0b]
        · exact hBranch)) ?_
    have houtL : (natListEnc (if decide (a = 0) = true then [] else sc.map ((a * a) * ·))).length ≤
        2 * (sc.length * (2 * (natEnc a).length) + gapStreamBits sc) := by
      split_ifs
      · simp [natListEnc, listBitEnc]
      · rw [natListEnc_length_eq]; omega
    have h0a : 0 ≤ scaleMulCost M a sc := Nat.zero_le _
    dsimp only [G, sc, natListEnc] at hInL houtL ⊢
    linarith only [hInL, houtL, hL1, hLsq, hscL, h0a]
  · dsimp only [extractRunSpaceBound]
    set sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
    set L := (natEnc a).length + (natEnc X).length + (natEnc X').length + 1
    set W := 2 * (natEnc a).length + maxBitLen sc
    set G := gapStreamBits P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have haL : (natEnc a).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P)).length ≤ 2 * L + 2 * G + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hRestL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (runInEnc (a, (X, (X', P)))).length ≤ 6 * L + 2 * G + 6 := by
      dsimp only [runInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hA : mA.spaceOf (a, (X, (X', P))) ≤ 16 * L + 6 * G + 20 := by
      dsimp only [mA]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hRest : mRest.spaceOf (a, (X, (X', P))) ≤ 18 * L + 8 * G + 20 := by
      dsimp only [mRest]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hX : mX.spaceOf (a, (X, (X', P))) ≤ 60 * L + 24 * G + 60 := by
      have hf : (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)).spaceOf (X, (X', P)) ≤ 10 * L + 4 * G + 10 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mRest _ (a, (X, (X', P))) hRest hf) ?_
      dsimp only; omega
    have hX'P : mX'P.spaceOf (a, (X, (X', P))) ≤ 64 * L + 28 * G + 60 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)).spaceOf (X, (X', P)) ≤ 12 * L + 6 * G + 10 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mRest _ (a, (X, (X', P))) hRest hs) ?_
      dsimp only; omega
    have hX' : mX'.spaceOf (a, (X, (X', P))) ≤ 110 * L + 50 * G + 100 := by
      have hf : (TM2Spec.fst natEnc natListEnc).spaceOf (X', P) ≤ 6 * L + 4 * G + 10 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mX'P _ (a, (X, (X', P))) hX'P hf) ?_
      dsimp only; omega
    have hP : mP.spaceOf (a, (X, (X', P))) ≤ 110 * L + 54 * G + 100 := by
      have hs : (TM2Spec.snd natEnc natListEnc).spaceOf (X', P) ≤ 6 * L + 6 * G + 10 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mX'P _ (a, (X, (X', P))) hX'P hs) ?_
      dsimp only; omega
    have hIsZero : mIsZero.spaceOf (a, (X, (X', P))) ≤ 90 * L + 30 * G + 100 := by
      have hc0 : (TM2Spec.const runInEnc natEnc 0).spaceOf (a, (X, (X', P))) ≤ 6 * L + 2 * G + 10 := by
        rw [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
      have hp := ae_pair_space mA _ (a, (X, (X', P))) hA hc0
      have he := tmNatEq_spaceOf_le (a, 0); dsimp only at he
      refine le_trans (ae_comp_space _ tmNatEq (a, (X, (X', P))) hp he) ?_
      simp only [pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton]; omega
    have hCLen : (natEnc (a * a)).length ≤ 2 * (natEnc a).length := by have := natEnc_length_mul_le a a; omega
    have hCLenL : (natEnc (a * a)).length ≤ 2 * L := by omega
    have hC : mC.spaceOf (a, (X, (X', P))) ≤ mulSpaceBound M W + 100 * L + 30 * G + 100 := by
      have hp := ae_pair_space mA mA (a, (X, (X', P))) hA hA
      have hm : (tmNatMul M).spaceOf (a, a) ≤ mulSpaceBound M W := by
        have h1 := tmNatMul_spaceOf_le M (a, a); dsimp only at h1
        have h2 := Nat.mul_le_mul_right (maxPushCount M.tm)
          (le_mulTimeBound M (show (natEnc a).length + (natEnc a).length ≤ W by dsimp only [W]; omega))
        unfold mulSpaceBound; omega
      refine le_trans (ae_comp_space _ (tmNatMul M) (a, (X, (X', P))) hp hm) ?_
      simp only [pairBitEnc_length]; omega
    have hCeilXLen : (natEnc (ceilDiv X (a * a))).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X (a * a))) hXL
    have hAlphaLen : (natEnc (max 1 (ceilDiv X (a * a)))).length ≤ L := by
      cases le_total 1 X with
      | inl h =>
        have : max 1 (ceilDiv X (a * a)) ≤ X := by have := ceilDiv_le_self X (a * a); omega
        exact le_trans (natEnc_length_mono this) hXL
      | inr h =>
        have : max 1 (ceilDiv X (a * a)) ≤ 1 := by have := ceilDiv_le_self X (a * a); omega
        exact le_trans (natEnc_length_mono this) (by rw [natEnc_length_one]; omega)
    have hBetaLen : (natEnc (ceilDiv X' (a * a))).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X' (a * a))) hX'L
    have hCeilX : mCeilX.spaceOf (a, (X, (X', P))) ≤ 350000 * L + mulSpaceBound M W + 200 * G := by
      have hp := ae_pair_space mX mC (a, (X, (X', P))) hX hC
      have hd : tmCeilDiv.spaceOf (X, a * a) ≤ 240000 * L + 80000 := by
        have h1 := tmCeilDiv_spaceOf_le (X, a * a); dsimp only at h1; omega
      refine le_trans (ae_comp_space _ tmCeilDiv (a, (X, (X', P))) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hPL, haL, hXL, hX'L, hCLenL, hCeilXLen, hL1]
    have hAlpha : mAlpha.spaceOf (a, (X, (X', P))) ≤ 360000 * L + mulSpaceBound M W + 300 * G := by
      have hc1 : (TM2Spec.const runInEnc natEnc 1).spaceOf (a, (X, (X', P))) ≤ 6 * L + 2 * G + 10 := by
        rw [tm2Spec_const_spaceOf, natEnc_length_one]; omega
      have hp := ae_pair_space _ mCeilX (a, (X, (X', P))) hc1 hCeilX
      have hm := tmMaxNat_spaceOf_le (1, ceilDiv X (a * a)); dsimp only at hm
      rw [natEnc_length_one] at hm
      refine le_trans (ae_comp_space _ tmMaxNat (a, (X, (X', P))) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]
      linarith only [hPL, haL, hXL, hX'L, hCeilXLen, hAlphaLen, hL1]
    have hBeta : mBeta.spaceOf (a, (X, (X', P))) ≤ 350000 * L + mulSpaceBound M W + 300 * G := by
      have hp := ae_pair_space mX' mC (a, (X, (X', P))) hX' hC
      have hd : tmCeilDiv.spaceOf (X', a * a) ≤ 240000 * L + 80000 := by
        have h1 := tmCeilDiv_spaceOf_le (X', a * a); dsimp only at h1; omega
      refine le_trans (ae_comp_space _ tmCeilDiv (a, (X, (X', P))) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hPL, haL, hXL, hX'L, hCLenL, hBetaLen, hL1]
    have hScLen : gapStreamBits sc ≤ G + 1 := gapStreamBits_scanRangeGaps_le _ _ P
    have hScan : mScan.spaceOf (a, (X, (X', P))) ≤ 800000 * L + 2 * mulSpaceBound M W + 3000 * (G + 1) := by
      have hp2 := ae_pair_space mBeta mP (a, (X, (X', P))) hBeta hP
      have hp1 := ae_pair_space mAlpha _ (a, (X, (X', P))) hAlpha hp2
      have hsr : tmScanRangeGaps.spaceOf (max 1 (ceilDiv X (a * a)), (ceilDiv X' (a * a), P)) ≤
          1400 * (2 * L + G + 1) := by
        have h1 := tmScanRangeGaps_spaceOf_le (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
        simp only [← natEnc_eq_scNatEnc] at h1; omega
      refine le_trans (ae_comp_space (TM2Spec.pair mAlpha (TM2Spec.pair mBeta mP)) tmScanRangeGaps (a, (X, (X', P))) hp1 hsr) ?_
      simp only [pairBitEnc_length, natListEnc_length_eq]; dsimp only [G, sc] at hScLen ⊢
      linarith only [haL, hXL, hX'L, hAlphaLen, hBetaLen, hScLen, hL1]
    have hScale : (tmScaleGapStream M).spaceOf (a * a, sc) ≤
        16 * mulSpaceBound M W +
          600 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + 2 * (natEnc a).length + W + 1) := by
      have h1 := tmScaleGapStream_spaceOf_le M (a * a) sc W (fun g hg => by
        have hgW := natEnc_length_le_maxBitLen hg
        dsimp only [W]; omega)
      have h2 : sc.length * ((natEnc (a * a)).length + 1) ≤ sc.length * (2 * (natEnc a).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      linarith only [h1, h2, hCLen]
    have hOutBits : gapStreamBits (sc.map ((a * a) * ·)) ≤ sc.length * (2 * (natEnc a).length) + gapStreamBits sc := by
      have h1 := gapStreamBits_map_mul_le (a * a) sc
      rw [← natEnc_eq_scNatEnc] at h1
      have h2 : sc.length * (natEnc (a * a)).length ≤ sc.length * (2 * (natEnc a).length) :=
        Nat.mul_le_mul_left _ hCLen
      omega
    have hscL : sc.length * (2 * (natEnc a).length) ≤ sc.length * (2 * (natEnc a).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hBranch : mBranch.spaceOf (a, (X, (X', P))) ≤
        900000 * L + 20 * mulSpaceBound M W + 4000 * (G + 1) +
          700 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W) := by
      have hp := ae_pair_space mC mScan (a, (X, (X', P))) hC hScan
      refine le_trans (ae_comp_space (TM2Spec.pair mC mScan) (tmScaleGapStream M) (a, (X, (X', P))) hp hScale) ?_
      simp only [pairBitEnc_length, natListEnc_length_eq]; dsimp only [G, sc] at hScLen hOutBits hscL ⊢
      linarith only [haL, hXL, hX'L, hCLenL, hScLen, hOutBits, hL1, hscL]
    have hNil : (tmListNil runInEnc natEnc).spaceOf (a, (X, (X', P))) ≤ 6 * L + 2 * G + 10 := by
      have := tmListNil_spaceOf_le runInEnc natEnc (a, (X, (X', P))); omega
    refine le_trans (ae_cond_space mIsZero (tmListNil runInEnc natEnc) mBranch (a, (X, (X', P))) hIsZero
      (sBranch := 900000 * L + 20 * mulSpaceBound M W + 4000 * (G + 1) +
          700 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W))
      (by
        dsimp only
        split_ifs
        · have h0b : 0 ≤ sc.length * (2 * (natEnc a).length + 1) := Nat.zero_le _
          linarith only [hNil, hL1, h0b]
        · exact hBranch)) ?_
    have houtL : (natListEnc (if decide (a = 0) = true then [] else sc.map ((a * a) * ·))).length ≤
        2 * (sc.length * (2 * (natEnc a).length) + gapStreamBits sc) := by
      split_ifs
      · simp [natListEnc, listBitEnc]
      · rw [natListEnc_length_eq]; omega
    dsimp only [G, sc, natListEnc] at hInL houtL ⊢
    linarith only [hInL, houtL, hL1, hscL]

/-- Explicit time bound for `tmExtractRunGaps M` (preserves amortized `O(gapStreamBits P)` scan cost!). -/
theorem tmExtractRunGaps_timeOf_le (M : MulOracle) (a X X' : ℕ) (P : List ℕ) :
    (tmExtractRunGaps M).timeOf (a, (X, (X', P))) ≤ extractRunTimeBound M a X X' P :=
  le_rfl

/-- Explicit working-space bound for `tmExtractRunGaps M`. -/
theorem tmExtractRunGaps_spaceOf_le (M : MulOracle) (a X X' : ℕ) (P : List ℕ) :
    (tmExtractRunGaps M).spaceOf (a, (X, (X', P))) ≤ extractRunSpaceBound M a X X' P :=
  le_rfl

/-! ### 4.3 Band Run Extractor (`tmExtractBandRuns`) & Dyadic Band Loop (`tmDyadicBands`) -/

/-- Encoding for `((lo, hi), (X, (X', P)))`. -/
abbrev bandInEnc : (ℕ × ℕ) × (ℕ × (ℕ × List ℕ)) → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc natEnc (pairBitEnc natEnc natListEnc))

/-- Pure step function for `tmExtractBandRuns`: descends `a = oddHi hi` by `2` down to `oddStart lo`. -/
def bandStepFn (y : (ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) :
    (List (List ℕ) × ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ)))) ⊕ List (List ℕ) :=
  let lo := y.1.1
  let hi := y.1.2
  let X := y.2.1
  let X' := y.2.2.1
  let P := y.2.2.2
  let loOdd := oddStart lo
  if hi < loOdd then .inr []
  else
    let a := oddHi hi
    let r := extractRunGaps a X X' P
    if loOdd + 2 ≤ a then .inl ([r], ((lo, a - 2), (X, (X', P))))
    else .inr [r]

/-- Closed-form time bound for `tmBandStep M` (opaque to downstream `whnf`!). -/
def bandStepTimeBound (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) : ℕ :=
  let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
  if hi < oddStart lo then 50000 * L + 5000 * (gapStreamBits P + 1)
  else
    let a := oddHi hi
    let sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
    4000000000000000 * L ^ 2 +
      10000000000 * (gapStreamBits P + 1) +
      1200000 * scaleMulCost M a sc +
      25000000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc)

/-- Closed-form working-space bound for `tmBandStep M` (opaque to downstream `whnf`!). -/
def bandStepSpaceBound (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) : ℕ :=
  let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
  if hi < oddStart lo then 3000 * L + 500 * (gapStreamBits P + 1)
  else
    let a := oddHi hi
    let sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
    let W := 2 * (natEnc a).length + maxBitLen sc
    4000000 * L + 30000 * (gapStreamBits P + 1) +
      100 * mulSpaceBound M W +
      4000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W)

private noncomputable def tmBandStep (M : MulOracle) :
    TM2Spec bandInEnc (sumBitEnc (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc)) bandStepFn := by
  let mLoHi : TM2Spec bandInEnc nat2Enc (fun y => y.1) := TM2Spec.fst _ _
  let mRest : TM2Spec bandInEnc (pairBitEnc natEnc (pairBitEnc natEnc natListEnc)) (fun y => y.2) := TM2Spec.snd _ _
  let mLo : TM2Spec bandInEnc natEnc (fun y => y.1.1) := TM2Spec.comp mLoHi (TM2Spec.fst _ _)
  let mHi : TM2Spec bandInEnc natEnc (fun y => y.1.2) := TM2Spec.comp mLoHi (TM2Spec.snd _ _)
  let mLoOdd : TM2Spec bandInEnc natEnc (fun y => oddStart y.1.1) := TM2Spec.comp mLo tmOddStart
  let mA : TM2Spec bandInEnc natEnc (fun y => oddHi y.1.2) := TM2Spec.comp mHi tmOddHi
  let mEmpty : TM2Spec bandInEnc boolBitEnc (fun y => decide (y.1.2 < oddStart y.1.1)) :=
    TM2Spec.comp (TM2Spec.pair mHi mLoOdd) tmNatLt
  let mRun : TM2Spec bandInEnc natListEnc (fun y => extractRunGaps (oddHi y.1.2) y.2.1 y.2.2.1 y.2.2.2) :=
    TM2Spec.comp (TM2Spec.pair mA mRest) (tmExtractRunGaps M)
  let mRunSing : TM2Spec bandInEnc (listBitEnc natListEnc)
      (fun y => [extractRunGaps (oddHi y.1.2) y.2.1 y.2.2.1 y.2.2.2]) :=
    TM2Spec.comp (TM2Spec.pair mRun (tmListNil bandInEnc natListEnc)) (tmListCons natListEnc)
  let mMoreTest : TM2Spec bandInEnc boolBitEnc (fun y => decide (oddStart y.1.1 + 2 ≤ oddHi y.1.2)) :=
    TM2Spec.comp
      (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mLoOdd (TM2Spec.const bandInEnc natEnc 2)) tmNatAdd) mA)
      tmNatLe
  let mAMinus2 : TM2Spec bandInEnc natEnc (fun y => oddHi y.1.2 - 2) :=
    TM2Spec.comp (TM2Spec.pair mA (TM2Spec.const bandInEnc natEnc 2)) tmNatSub
  let mNextState : TM2Spec bandInEnc bandInEnc (fun y => ((y.1.1, oddHi y.1.2 - 2), y.2)) :=
    TM2Spec.pair (TM2Spec.pair mLo mAMinus2) mRest
  let mInl : TM2Spec bandInEnc (sumBitEnc (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc))
      (fun y => .inl ([extractRunGaps (oddHi y.1.2) y.2.1 y.2.2.1 y.2.2.2], ((y.1.1, oddHi y.1.2 - 2), y.2))) :=
    TM2Spec.comp (TM2Spec.pair mRunSing mNextState) (tmInl _ _)
  let mInrOne : TM2Spec bandInEnc (sumBitEnc (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc))
      (fun y => .inr [extractRunGaps (oddHi y.1.2) y.2.1 y.2.2.1 y.2.2.2]) :=
    TM2Spec.comp mRunSing (tmInr _ _)
  let mInrNil : TM2Spec bandInEnc (sumBitEnc (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc))
      (fun _ => .inr []) :=
    TM2Spec.comp (tmListNil bandInEnc natListEnc) (tmInr _ _)
  let mFull := TM2Spec.cond mEmpty mInrNil (TM2Spec.cond mMoreTest mInl mInrOne)
  refine mFull.weaken (fun y => by simp only [bandStepFn, decide_eq_true_eq])
    (fun y => bandStepTimeBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2)
    (fun y => bandStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2)
    (fun ⟨⟨lo, hi⟩, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
    (fun ⟨⟨lo, hi⟩, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
  · dsimp only [bandStepTimeBound]
    set L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hloL : (natEnc lo).length ≤ L := by dsimp only [L]; omega
    have hhiL : (natEnc hi).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hloOddLen : (natEnc (oddStart lo)).length ≤ (natEnc lo).length + 1 := natEnc_length_oddStart_le lo
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hLoHiL : (nat2Enc (lo, hi)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hRestL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hInL : (bandInEnc ((lo, hi), (X, (X', P)))).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [bandInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLoHi : mLoHi.timeOf ((lo, hi), (X, (X', P))) ≤ 24 * L + 8 * G + 40 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hRest : mRest.timeOf ((lo, hi), (X, (X', P))) ≤ 28 * L + 12 * G + 40 := by
      dsimp only [mRest]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hLo : mLo.timeOf ((lo, hi), (X, (X', P))) ≤ 150 * L + 40 * G + 250 := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf (lo, hi) ≤ 6 * L + 10 := by rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((lo, hi), (X, (X', P))) hLoHi hf) ?_; dsimp only; omega
    have hHi : mHi.timeOf ((lo, hi), (X, (X', P))) ≤ 150 * L + 40 * G + 250 := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf (lo, hi) ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((lo, hi), (X, (X', P))) hLoHi hs) ?_; dsimp only; omega
    have hLoOdd : mLoOdd.timeOf ((lo, hi), (X, (X', P))) ≤ 1200 * L + 120 * G + 2000 := by
      have ho : tmOddStart.timeOf lo ≤ 320 * L + 500 := by have := tmOddStart_timeOf_le lo; omega
      refine le_trans (ae_comp_time mLo tmOddStart ((lo, hi), (X, (X', P))) hLo ho) ?_; dsimp only; omega
    have hEmpty : mEmpty.timeOf ((lo, hi), (X, (X', P))) ≤ 8000 * L + 800 * G + 12000 := by
      have hp := ae_pair_time mHi mLoOdd ((lo, hi), (X, (X', P))) hHi hLoOdd
      have hlt : tmNatLt.timeOf (hi, oddStart lo) ≤ 18 * L + 20 := by have := tmNatLt_timeOf_le (hi, oddStart lo); dsimp only at this; omega
      refine le_trans (ae_comp_time _ tmNatLt ((lo, hi), (X, (X', P))) hp hlt) ?_
      simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
    have hInrNil : mInrNil.timeOf ((lo, hi), (X, (X', P))) ≤ 100 * L + 30 * G + 160 := by
      have hnil : (tmListNil bandInEnc natListEnc).timeOf ((lo, hi), (X, (X', P))) ≤ 16 * L + 4 * G + 26 := by
        have := tmListNil_timeOf_le bandInEnc natListEnc ((lo, hi), (X, (X', P))); omega
      have hinr := tmInr_timeOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc) ([] : List (List ℕ))
      refine le_trans (ae_comp_time _ (tmInr _ _) ((lo, hi), (X, (X', P))) hnil hinr) ?_
      simp only [sumBitEnc, listBitEnc, List.length_cons, List.length_nil] at hinr ⊢; omega
    by_cases hlt : hi < oddStart lo
    · simp only [hlt, ↓reduceIte]
      have hdec : decide (hi < oddStart lo) = true := decide_eq_true hlt
      refine le_trans (ae_cond_time mEmpty mInrNil (TM2Spec.cond mMoreTest mInl mInrOne) ((lo, hi), (X, (X', P))) hEmpty
        (tBranch := 100 * L + 30 * G + 160) (by simp only [hdec, ↓reduceIte]; exact hInrNil)) ?_
      simp only [hdec, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]
      omega
    · simp only [hlt, ↓reduceIte]
      set a := oddHi hi
      set sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
      set r := extractRunGaps a X X' P
      have haLen : (natEnc a).length ≤ (natEnc hi).length := natEnc_length_mono (oddHi_le hi)
      have hRunBits : gapStreamBits r ≤ sc.length * (2 * (natEnc a).length) + gapStreamBits sc := by
        dsimp only [r, extractRunGaps]
        split_ifs
        · simp [gapStreamBits]
        · have h1 := gapStreamBits_map_mul_le (a * a) sc
          rw [← natEnc_eq_scNatEnc] at h1
          have h2 : (natEnc (a * a)).length ≤ 2 * (natEnc a).length := by have := natEnc_length_mul_le a a; omega
          have h3 : sc.length * (natEnc (a * a)).length ≤ sc.length * (2 * (natEnc a).length) := Nat.mul_le_mul_left _ h2
          dsimp only [sc] at h1 h3 ⊢; omega
      have hRunEncL : (natListEnc r).length ≤ 2 * (sc.length * (2 * (natEnc a).length) + gapStreamBits sc) := by
        rw [natListEnc_length_eq]; omega
      have hSingL : (listBitEnc natListEnc [r]).length ≤ 4 * (sc.length * (2 * (natEnc a).length) + gapStreamBits sc) + 2 := by
        simp [listBitEnc, doubleBits_length]; omega
      have hscL : sc.length * (2 * (natEnc a).length) ≤ sc.length * (2 * (natEnc a).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hA : mA.timeOf ((lo, hi), (X, (X', P))) ≤ 1200 * L + 120 * G + 2000 := by
        have ho : tmOddHi.timeOf hi ≤ 320 * L + 500 := by have := tmOddHi_timeOf_le hi; omega
        refine le_trans (ae_comp_time mHi tmOddHi ((lo, hi), (X, (X', P))) hHi ho) ?_; dsimp only; dsimp only [a] at haLen; omega
      have hRun : mRun.timeOf ((lo, hi), (X, (X', P))) ≤
          45000000000000 * L ^ 2 + 120000000 * (G + 1) +
            13000 * scaleMulCost M a sc +
            320000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc) := by
        have hp := ae_pair_time mA mRest ((lo, hi), (X, (X', P))) hA hRest
        have hr : (tmExtractRunGaps M).timeOf (a, (X, (X', P))) ≤
            20000000000000 * L ^ 2 + 50000000 * (G + 1) +
              6000 * scaleMulCost M a sc +
              150000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc) := by
          have h1 := tmExtractRunGaps_timeOf_le M a X X' P
          dsimp only [extractRunTimeBound] at h1
          have hLa : ((natEnc a).length + (natEnc X).length + (natEnc X').length + 1) ^ 2 ≤ L ^ 2 :=
            Nat.pow_le_pow_left (by dsimp only [L]; omega) 2
          dsimp only [sc, G] at h1 ⊢; linarith only [h1, hLa]
        refine le_trans (ae_comp_time _ (tmExtractRunGaps M) ((lo, hi), (X, (X', P))) hp hr) ?_
        have h0a : 0 ≤ scaleMulCost M a sc := Nat.zero_le _
        simp only [nat2Enc, pairBitEnc_length]; dsimp only [r, a] at hRunEncL haLen hscL h0a ⊢
        linarith only [hPL, hloL, hhiL, hXL, hX'L, haLen, hRunEncL, hL1, hLsq, hscL, h0a]
      have hRunSing : mRunSing.timeOf ((lo, hi), (X, (X', P))) ≤
          190000000000000 * L ^ 2 + 500000000 * (G + 1) +
            55000 * scaleMulCost M a sc +
            1300000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc) := by
        have hnil : (tmListNil bandInEnc natListEnc).timeOf ((lo, hi), (X, (X', P))) ≤ 16 * L + 4 * G + 26 := by
          have := tmListNil_timeOf_le bandInEnc natListEnc ((lo, hi), (X, (X', P))); omega
        have hp := ae_pair_time mRun _ ((lo, hi), (X, (X', P))) hRun hnil
        have hcs := tmListCons_timeOf_le natListEnc (r, ([] : List (List ℕ)))
        have hnilL : (listBitEnc natListEnc ([] : List (List ℕ))).length = 0 := rfl
        refine le_trans (ae_comp_time _ (tmListCons natListEnc) ((lo, hi), (X, (X', P))) hp hcs) ?_
        have h0a : 0 ≤ scaleMulCost M a sc := Nat.zero_le _
        simp only [nat2Enc, pairBitEnc_length, hnilL] at hcs ⊢; dsimp only [r, a] at hRunEncL hSingL hscL h0a ⊢
        linarith only [hPL, hloL, hhiL, hXL, hX'L, hRunEncL, hSingL, hL1, hLsq, hscL, h0a]
      have hMoreTest : mMoreTest.timeOf ((lo, hi), (X, (X', P))) ≤ 35000 * L + 3500 * G + 50000 := by
        have hc2 : (TM2Spec.const bandInEnc natEnc 2).timeOf ((lo, hi), (X, (X', P))) ≤ 16 * L + 4 * G + 30 := by
          rw [tm2Spec_const_timeOf]; omega
        have hp1 := ae_pair_time mLoOdd _ ((lo, hi), (X, (X', P))) hLoOdd hc2
        have hadd : tmNatAdd.timeOf (oddStart lo, 2) ≤ 24 * L + 80 := by
          have := tmNatAdd_timeOf_le (oddStart lo, 2); dsimp only at this; have h2 : (natEnc 2).length = 2 := rfl; rw [h2] at this; omega
        have hlo2Len : (natEnc (oddStart lo + 2)).length ≤ L + 2 := by
          have := natEnc_length_add_le (oddStart lo) 2; have h2 : (natEnc 2).length = 2 := rfl; rw [h2] at this; omega
        have hlo2 : (TM2Spec.comp (TM2Spec.pair mLoOdd (TM2Spec.const bandInEnc natEnc 2)) tmNatAdd).timeOf ((lo, hi), (X, (X', P))) ≤
            6000 * L + 600 * G + 10000 := by
          refine le_trans (ae_comp_time _ tmNatAdd ((lo, hi), (X, (X', P))) hp1 hadd) ?_
          simp only [nat2Enc, pairBitEnc_length]; have h2 : (natEnc 2).length = 2 := rfl; rw [h2]; omega
        have hp2 := ae_pair_time _ mA ((lo, hi), (X, (X', P))) hlo2 hA
        have hle : tmNatLe.timeOf (oddStart lo + 2, a) ≤ 24 * L + 50 := by
          have := tmNatLe_timeOf_le (oddStart lo + 2, a); dsimp only at this; omega
        refine le_trans (ae_comp_time _ tmNatLe ((lo, hi), (X, (X', P))) hp2 hle) ?_
        simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [a] at haLen; omega
      have hNextL : (bandInEnc ((lo, a - 2), (X, (X', P)))).length ≤ 8 * L + 2 * G + 10 := by
        dsimp only [bandInEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
        have hsub : (natEnc (a - 2)).length ≤ (natEnc hi).length := le_trans (natEnc_length_sub_le a 2) haLen
        omega
      have hNextState : mNextState.timeOf ((lo, hi), (X, (X', P))) ≤ 30000 * L + 3000 * G + 50000 := by
        have hc2 : (TM2Spec.const bandInEnc natEnc 2).timeOf ((lo, hi), (X, (X', P))) ≤ 16 * L + 4 * G + 30 := by
          rw [tm2Spec_const_timeOf]; omega
        have hp1 := ae_pair_time mA _ ((lo, hi), (X, (X', P))) hA hc2
        have hsub : tmNatSub.timeOf (a, 2) ≤ 24 * L + 80 := by
          have := tmNatSub_timeOf_le (a, 2); dsimp only at this; have h2 : (natEnc 2).length = 2 := rfl; rw [h2] at this; omega
        have hsubLen : (natEnc (a - 2)).length ≤ L := le_trans (natEnc_length_sub_le a 2) (by omega)
        have ha2 : mAMinus2.timeOf ((lo, hi), (X, (X', P))) ≤ 6000 * L + 600 * G + 10000 := by
          refine le_trans (ae_comp_time _ tmNatSub ((lo, hi), (X, (X', P))) hp1 hsub) ?_
          simp only [nat2Enc, pairBitEnc_length]; have h2 : (natEnc 2).length = 2 := rfl; rw [h2]; dsimp only [a] at haLen hsubLen; omega
        have hpLoA2 := ae_pair_time mLo mAMinus2 ((lo, hi), (X, (X', P))) hLo ha2
        have hLoA2L : (nat2Enc (lo, a - 2)).length ≤ 3 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
        refine le_trans (ae_pair_time _ mRest ((lo, hi), (X, (X', P))) hpLoA2 hRest) ?_
        simp only [nat2Enc, pairBitEnc_length]; dsimp only [a] at hsubLen; omega
      have hInl : mInl.timeOf ((lo, hi), (X, (X', P))) ≤
          800000000000000 * L ^ 2 + 2100000000 * (G + 1) +
            240000 * scaleMulCost M a sc +
            5400000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc) := by
        have hp := ae_pair_time mRunSing mNextState ((lo, hi), (X, (X', P))) hRunSing hNextState
        have hinl := tmInl_timeOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc)
          ([r], ((lo, a - 2), (X, (X', P))))
        have hsubLen : (natEnc (a - 2)).length ≤ (natEnc hi).length := le_trans (natEnc_length_sub_le a 2) haLen
        refine le_trans (ae_comp_time _ (tmInl _ _) ((lo, hi), (X, (X', P))) hp hinl) ?_
        have h0a : 0 ≤ scaleMulCost M a sc := Nat.zero_le _
        simp only [nat2Enc, pairBitEnc_length, sumBitEnc, List.length_cons] at hinl ⊢; dsimp only [r, a] at hSingL hsubLen hscL h0a ⊢
        linarith only [hPL, hloL, hhiL, hXL, hX'L, hSingL, hsubLen, hL1, hLsq, hscL, h0a]
      have hInrOne : mInrOne.timeOf ((lo, hi), (X, (X', P))) ≤
          400000000000000 * L ^ 2 + 1100000000 * (G + 1) +
            120000 * scaleMulCost M a sc +
            2800000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc) := by
        have hinr := tmInr_timeOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc) [r]
        refine le_trans (ae_comp_time mRunSing (tmInr _ _) ((lo, hi), (X, (X', P))) hRunSing hinr) ?_
        have h0a : 0 ≤ scaleMulCost M a sc := Nat.zero_le _
        simp only [sumBitEnc, List.length_cons] at hinr ⊢; dsimp only [r, a] at hSingL hscL h0a ⊢
        linarith only [hInL, hSingL, hL1, hLsq, hscL, h0a]
      have hInnerOutL : (sumBitEnc (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc)
          (if decide (oddStart lo + 2 ≤ a) = true then .inl ([r], ((lo, a - 2), (X, (X', P)))) else .inr [r])).length ≤
          8 * (sc.length * (2 * (natEnc a).length) + gapStreamBits sc) + 8 * L + 2 * G + 20 := by
        split_ifs
        · rw [sumBitEnc, List.length_cons, pairBitEnc_length]; dsimp only; omega
        · simp only [sumBitEnc, List.length_cons]; omega
      have hInner : (TM2Spec.cond mMoreTest mInl mInrOne).timeOf ((lo, hi), (X, (X', P))) ≤
          1700000000000000 * L ^ 2 + 4500000000 * (G + 1) +
            520000 * scaleMulCost M a sc +
            11000000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc) := by
        refine le_trans (ae_cond_time mMoreTest mInl mInrOne ((lo, hi), (X, (X', P))) hMoreTest
          (tBranch := 800000000000000 * L ^ 2 + 2100000000 * (G + 1) +
            240000 * scaleMulCost M a sc +
            5400000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc))
          (by
            dsimp only; split_ifs
            · exact hInl
            · have h0a := Nat.zero_le (scaleMulCost M a sc)
              have h0b := Nat.zero_le (sc.length * (2 * (natEnc a).length + 1))
              linarith only [hInrOne, h0a, h0b, hL1, hLsq])) ?_
        have h0a : 0 ≤ scaleMulCost M a sc := Nat.zero_le _
        dsimp only [r, a] at hInnerOutL hscL h0a ⊢
        linarith only [hInL, hInnerOutL, hL1, hLsq, hscL, h0a]
      have hdec : decide (hi < oddStart lo) = false := decide_eq_false hlt
      refine le_trans (ae_cond_time mEmpty mInrNil (TM2Spec.cond mMoreTest mInl mInrOne) ((lo, hi), (X, (X', P))) hEmpty
        (tBranch := 1700000000000000 * L ^ 2 + 4500000000 * (G + 1) +
          520000 * scaleMulCost M a sc +
          11000000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc))
        (by simp only [hdec, Bool.false_eq_true, ↓reduceIte]; exact hInner)) ?_
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have h0a : 0 ≤ scaleMulCost M a sc := Nat.zero_le _
      dsimp only [G, a, sc, r] at hInL hInnerOutL hscL h0a ⊢
      linarith only [hInL, hInnerOutL, hL1, hLsq, hscL, h0a]
  · dsimp only [bandStepSpaceBound]
    set L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hloL : (natEnc lo).length ≤ L := by dsimp only [L]; omega
    have hhiL : (natEnc hi).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hloOddLen : (natEnc (oddStart lo)).length ≤ (natEnc lo).length + 1 := natEnc_length_oddStart_le lo
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hLoHiL : (nat2Enc (lo, hi)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hRestL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hInL : (bandInEnc ((lo, hi), (X, (X', P)))).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [bandInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLoHi : mLoHi.spaceOf ((lo, hi), (X, (X', P))) ≤ 20 * L + 6 * G + 30 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hRest : mRest.spaceOf ((lo, hi), (X, (X', P))) ≤ 22 * L + 8 * G + 30 := by
      dsimp only [mRest]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hLo : mLo.spaceOf ((lo, hi), (X, (X', P))) ≤ 100 * L + 30 * G + 120 := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf (lo, hi) ≤ 6 * L + 5 := by rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((lo, hi), (X, (X', P))) hLoHi hf) ?_; dsimp only; omega
    have hHi : mHi.spaceOf ((lo, hi), (X, (X', P))) ≤ 100 * L + 30 * G + 120 := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf (lo, hi) ≤ 6 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((lo, hi), (X, (X', P))) hLoHi hs) ?_; dsimp only; omega
    have hLoOdd : mLoOdd.spaceOf ((lo, hi), (X, (X', P))) ≤ 220 * L + 50 * G + 260 := by
      have ho : tmOddStart.spaceOf lo ≤ 40 * L + 40 := by have := tmOddStart_spaceOf_le lo; omega
      refine le_trans (ae_comp_space mLo tmOddStart ((lo, hi), (X, (X', P))) hLo ho) ?_; dsimp only; omega
    have hEmpty : mEmpty.spaceOf ((lo, hi), (X, (X', P))) ≤ 600 * L + 150 * G + 600 := by
      have hp := ae_pair_space mHi mLoOdd ((lo, hi), (X, (X', P))) hHi hLoOdd
      have hlt : tmNatLt.spaceOf (hi, oddStart lo) ≤ 10 * L + 10 := by have := tmNatLt_spaceOf_le (hi, oddStart lo); dsimp only at this; omega
      refine le_trans (ae_comp_space _ tmNatLt ((lo, hi), (X, (X', P))) hp hlt) ?_
      simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
    have hInrNil : mInrNil.spaceOf ((lo, hi), (X, (X', P))) ≤ 40 * L + 12 * G + 60 := by
      have hnil : (tmListNil bandInEnc natListEnc).spaceOf ((lo, hi), (X, (X', P))) ≤ 8 * L + 2 * G + 15 := by
        have := tmListNil_spaceOf_le bandInEnc natListEnc ((lo, hi), (X, (X', P))); omega
      have hinr := tmInr_spaceOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc) ([] : List (List ℕ))
      refine le_trans (ae_comp_space _ (tmInr _ _) ((lo, hi), (X, (X', P))) hnil hinr) ?_
      simp only [sumBitEnc, listBitEnc, List.length_cons, List.length_nil] at hinr ⊢; omega
    by_cases hlt : hi < oddStart lo
    · simp only [hlt, ↓reduceIte]
      have hdec : decide (hi < oddStart lo) = true := decide_eq_true hlt
      refine le_trans (ae_cond_space mEmpty mInrNil (TM2Spec.cond mMoreTest mInl mInrOne) ((lo, hi), (X, (X', P))) hEmpty
        (sBranch := 40 * L + 12 * G + 60) (by simp only [hdec, ↓reduceIte]; exact hInrNil)) ?_
      simp only [hdec, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]
      omega
    · simp only [hlt, ↓reduceIte]
      set a := oddHi hi
      set sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
      set W := 2 * (natEnc a).length + maxBitLen sc
      set r := extractRunGaps a X X' P
      have haLen : (natEnc a).length ≤ (natEnc hi).length := natEnc_length_mono (oddHi_le hi)
      have hRunBits : gapStreamBits r ≤ sc.length * (2 * (natEnc a).length) + gapStreamBits sc := by
        dsimp only [r, extractRunGaps]
        split_ifs
        · simp [gapStreamBits]
        · have h1 := gapStreamBits_map_mul_le (a * a) sc
          rw [← natEnc_eq_scNatEnc] at h1
          have h2 : (natEnc (a * a)).length ≤ 2 * (natEnc a).length := by have := natEnc_length_mul_le a a; omega
          have h3 : sc.length * (natEnc (a * a)).length ≤ sc.length * (2 * (natEnc a).length) := Nat.mul_le_mul_left _ h2
          dsimp only [sc] at h1 h3 ⊢; omega
      have hRunEncL : (natListEnc r).length ≤ 2 * (sc.length * (2 * (natEnc a).length) + gapStreamBits sc) := by
        rw [natListEnc_length_eq]; omega
      have hSingL : (listBitEnc natListEnc [r]).length ≤ 4 * (sc.length * (2 * (natEnc a).length) + gapStreamBits sc) + 2 := by
        simp [listBitEnc, doubleBits_length]; omega
      have hscL : sc.length * (2 * (natEnc a).length) ≤ sc.length * (2 * (natEnc a).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hA : mA.spaceOf ((lo, hi), (X, (X', P))) ≤ 220 * L + 50 * G + 260 := by
        have ho : tmOddHi.spaceOf hi ≤ 40 * L + 40 := by have := tmOddHi_spaceOf_le hi; omega
        refine le_trans (ae_comp_space mHi tmOddHi ((lo, hi), (X, (X', P))) hHi ho) ?_; dsimp only; dsimp only [a] at haLen; omega
      have hRun : mRun.spaceOf ((lo, hi), (X, (X', P))) ≤
          1100000 * L + 7000 * (G + 1) + 25 * mulSpaceBound M W +
            1000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W) := by
        have hp := ae_pair_space mA mRest ((lo, hi), (X, (X', P))) hA hRest
        have hr : (tmExtractRunGaps M).spaceOf (a, (X, (X', P))) ≤
            1000000 * L + 6000 * (G + 1) + 25 * mulSpaceBound M W +
              900 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W) := by
          have h1 := tmExtractRunGaps_spaceOf_le M a X X' P
          dsimp only [extractRunSpaceBound] at h1
          have hLa : (natEnc a).length + (natEnc X).length + (natEnc X').length + 1 ≤ L := by dsimp only [L]; omega
          dsimp only [sc, W, G] at h1 ⊢; linarith only [h1, hLa]
        refine le_trans (ae_comp_space _ (tmExtractRunGaps M) ((lo, hi), (X, (X', P))) hp hr) ?_
        simp only [nat2Enc, pairBitEnc_length]; dsimp only [r, a] at hRunEncL ⊢
        linarith only [hPL, hloL, hhiL, hXL, hX'L, haLen, hRunEncL, hL1, hscL]
      have hRunSing : mRunSing.spaceOf ((lo, hi), (X, (X', P))) ≤
          1200000 * L + 8000 * (G + 1) + 25 * mulSpaceBound M W +
            1100 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W) := by
        have hnil : (tmListNil bandInEnc natListEnc).spaceOf ((lo, hi), (X, (X', P))) ≤ 8 * L + 2 * G + 15 := by
          have := tmListNil_spaceOf_le bandInEnc natListEnc ((lo, hi), (X, (X', P))); omega
        have hp := ae_pair_space mRun _ ((lo, hi), (X, (X', P))) hRun hnil
        have hcs := tmListCons_spaceOf_le natListEnc (r, ([] : List (List ℕ)))
        have hnilL : (listBitEnc natListEnc ([] : List (List ℕ))).length = 0 := rfl
        refine le_trans (ae_comp_space _ (tmListCons natListEnc) ((lo, hi), (X, (X', P))) hp hcs) ?_
        simp only [nat2Enc, pairBitEnc_length, hnilL] at hcs ⊢; dsimp only [r, a] at hRunEncL hSingL ⊢
        linarith only [hPL, hloL, hhiL, hXL, hX'L, hRunEncL, hSingL, hL1, hscL]
      have hMoreTest : mMoreTest.spaceOf ((lo, hi), (X, (X', P))) ≤ 1500 * L + 300 * G + 1000 := by
        have hc2 : (TM2Spec.const bandInEnc natEnc 2).spaceOf ((lo, hi), (X, (X', P))) ≤ 8 * L + 2 * G + 15 := by
          rw [tm2Spec_const_spaceOf]; have h2 : (natEnc 2).length = 2 := rfl; rw [h2]; omega
        have hp1 := ae_pair_space mLoOdd _ ((lo, hi), (X, (X', P))) hLoOdd hc2
        have hadd : tmNatAdd.spaceOf (oddStart lo, 2) ≤ 15 * L + 50 := by
          have := tmNatAdd_spaceOf_le (oddStart lo, 2); dsimp only at this; have h2 : (natEnc 2).length = 2 := rfl; rw [h2] at this; omega
        have hlo2Len : (natEnc (oddStart lo + 2)).length ≤ L + 2 := by
          have := natEnc_length_add_le (oddStart lo) 2; have h2 : (natEnc 2).length = 2 := rfl; rw [h2] at this; omega
        have hlo2 : (TM2Spec.comp (TM2Spec.pair mLoOdd (TM2Spec.const bandInEnc natEnc 2)) tmNatAdd).spaceOf ((lo, hi), (X, (X', P))) ≤
            500 * L + 100 * G + 400 := by
          refine le_trans (ae_comp_space _ tmNatAdd ((lo, hi), (X, (X', P))) hp1 hadd) ?_
          simp only [nat2Enc, pairBitEnc_length]; have h2 : (natEnc 2).length = 2 := rfl; rw [h2]; omega
        have hp2 := ae_pair_space _ mA ((lo, hi), (X, (X', P))) hlo2 hA
        have hle : tmNatLe.spaceOf (oddStart lo + 2, a) ≤ 15 * L + 40 := by
          have := tmNatLe_spaceOf_le (oddStart lo + 2, a); dsimp only at this; omega
        refine le_trans (ae_comp_space _ tmNatLe ((lo, hi), (X, (X', P))) hp2 hle) ?_
        simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [a] at haLen; omega
      have hNextL : (bandInEnc ((lo, a - 2), (X, (X', P)))).length ≤ 8 * L + 2 * G + 10 := by
        dsimp only [bandInEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
        have hsub : (natEnc (a - 2)).length ≤ (natEnc hi).length := le_trans (natEnc_length_sub_le a 2) haLen
        omega
      have hNextState : mNextState.spaceOf ((lo, hi), (X, (X', P))) ≤ 900 * L + 200 * G + 700 := by
        have hc2 : (TM2Spec.const bandInEnc natEnc 2).spaceOf ((lo, hi), (X, (X', P))) ≤ 8 * L + 2 * G + 15 := by
          rw [tm2Spec_const_spaceOf]; have h2 : (natEnc 2).length = 2 := rfl; rw [h2]; omega
        have hp1 := ae_pair_space mA _ ((lo, hi), (X, (X', P))) hA hc2
        have hsub : tmNatSub.spaceOf (a, 2) ≤ 15 * L + 50 := by
          have := tmNatSub_spaceOf_le (a, 2); dsimp only at this; have h2 : (natEnc 2).length = 2 := rfl; rw [h2] at this; omega
        have hsubLen : (natEnc (a - 2)).length ≤ L := le_trans (natEnc_length_sub_le a 2) (by omega)
        have ha2 : mAMinus2.spaceOf ((lo, hi), (X, (X', P))) ≤ 500 * L + 100 * G + 400 := by
          refine le_trans (ae_comp_space _ tmNatSub ((lo, hi), (X, (X', P))) hp1 hsub) ?_
          simp only [nat2Enc, pairBitEnc_length]; have h2 : (natEnc 2).length = 2 := rfl; rw [h2]; dsimp only [a] at haLen hsubLen; omega
        have hpLoA2 := ae_pair_space mLo mAMinus2 ((lo, hi), (X, (X', P))) hLo ha2
        have hLoA2L : (nat2Enc (lo, a - 2)).length ≤ 3 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
        refine le_trans (ae_pair_space _ mRest ((lo, hi), (X, (X', P))) hpLoA2 hRest) ?_
        simp only [nat2Enc, pairBitEnc_length]; dsimp only [a] at hsubLen; omega
      have hInl : mInl.spaceOf ((lo, hi), (X, (X', P))) ≤
          1300000 * L + 9000 * (G + 1) + 25 * mulSpaceBound M W +
            1300 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W) := by
        have hp := ae_pair_space mRunSing mNextState ((lo, hi), (X, (X', P))) hRunSing hNextState
        have hinl := tmInl_spaceOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc)
          ([r], ((lo, a - 2), (X, (X', P))))
        have hsubLen : (natEnc (a - 2)).length ≤ (natEnc hi).length := le_trans (natEnc_length_sub_le a 2) haLen
        refine le_trans (ae_comp_space _ (tmInl _ _) ((lo, hi), (X, (X', P))) hp hinl) ?_
        simp only [nat2Enc, pairBitEnc_length, sumBitEnc, List.length_cons] at hinl ⊢; dsimp only [r, a] at hSingL hsubLen ⊢
        linarith only [hPL, hloL, hhiL, hXL, hX'L, hSingL, hsubLen, hL1, hscL]
      have hInrOne : mInrOne.spaceOf ((lo, hi), (X, (X', P))) ≤
          1300000 * L + 9000 * (G + 1) + 25 * mulSpaceBound M W +
            1300 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W) := by
        have hinr := tmInr_spaceOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc) [r]
        refine le_trans (ae_comp_space mRunSing (tmInr _ _) ((lo, hi), (X, (X', P))) hRunSing hinr) ?_
        simp only [sumBitEnc, List.length_cons] at hinr ⊢; dsimp only [r, a] at hSingL ⊢
        linarith only [hInL, hSingL, hL1, hscL]
      have hInnerOutL : (sumBitEnc (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc)
          (if decide (oddStart lo + 2 ≤ a) = true then .inl ([r], ((lo, a - 2), (X, (X', P)))) else .inr [r])).length ≤
          8 * (sc.length * (2 * (natEnc a).length) + gapStreamBits sc) + 8 * L + 2 * G + 20 := by
        split_ifs
        · rw [sumBitEnc, List.length_cons, pairBitEnc_length]; dsimp only; omega
        · simp only [sumBitEnc, List.length_cons]; omega
      have hInner : (TM2Spec.cond mMoreTest mInl mInrOne).spaceOf ((lo, hi), (X, (X', P))) ≤
          1600000 * L + 12000 * (G + 1) + 30 * mulSpaceBound M W +
            1600 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W) := by
        refine le_trans (ae_cond_space mMoreTest mInl mInrOne ((lo, hi), (X, (X', P))) hMoreTest
          (sBranch := 1300000 * L + 9000 * (G + 1) + 25 * mulSpaceBound M W +
            1300 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W))
          (by
            dsimp only; split_ifs
            · exact hInl
            · exact hInrOne)) ?_
        dsimp only [r, a] at hInnerOutL ⊢
        linarith only [hInL, hInnerOutL, hL1, hscL]
      have hdec : decide (hi < oddStart lo) = false := decide_eq_false hlt
      refine le_trans (ae_cond_space mEmpty mInrNil (TM2Spec.cond mMoreTest mInl mInrOne) ((lo, hi), (X, (X', P))) hEmpty
        (sBranch := 1600000 * L + 12000 * (G + 1) + 30 * mulSpaceBound M W +
          1600 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W))
        (by simp only [hdec, Bool.false_eq_true, ↓reduceIte]; exact hInner)) ?_
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      dsimp only [G, a, sc, W, r] at hInL hInnerOutL hscL ⊢
      linarith only [hInL, hInnerOutL, hL1, hscL]

/-- Per-multiplier exact time & space trace cost for `tmExtractBandRuns M`. -/
noncomputable abbrev bandStepTimeOf (M : MulOracle) (y : (ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) : ℕ :=
  2 * (tmBandStep M).timeOf y +
    4 * (match bandStepFn y with
      | .inl (ch, _) => (listBitEnc natListEnc ch).length
      | .inr ch => (listBitEnc natListEnc ch).length) +
    4 * (match bandStepFn y with
      | .inl (_, y') => (bandInEnc y').length
      | .inr _ => 0) + 24

/-- Structurally recursive band-extraction time sum parameterized by arbitrary step cost `T`. -/
def bandExtractTimeSumGen (T : ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) → ℕ) (lo X X' : ℕ) (P : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, hi =>
      if hi < oddStart lo then T ((lo, hi), (X, (X', P)))
      else
        let a := oddHi hi
        if oddStart lo + 2 ≤ a then
          T ((lo, hi), (X, (X', P))) + bandExtractTimeSumGen T lo X X' P fuel (a - 2)
        else T ((lo, hi), (X, (X', P)))

/-- Structurally recursive band-extraction peak space parameterized by arbitrary step space `S`. -/
def bandExtractSpaceMaxGen (S : ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) → ℕ) (lo X X' : ℕ) (P : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, hi =>
      if hi < oddStart lo then S ((lo, hi), (X, (X', P)))
      else
        let a := oddHi hi
        if oddStart lo + 2 ≤ a then
          max (S ((lo, hi), (X, (X', P)))) (bandExtractSpaceMaxGen S lo X X' P fuel (a - 2))
        else S ((lo, hi), (X, (X', P)))

/-- Exact recursive band-extraction time sum matching `oddRange lo hi` step-for-step! -/
noncomputable def bandExtractTimeSum (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) : ℕ :=
  bandExtractTimeSumGen (bandStepTimeOf M) lo X X' P (hi + 1) hi

/-- Exact recursive band-extraction peak space matching `oddRange lo hi` step-for-step! -/
noncomputable def bandExtractSpaceMax (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) : ℕ :=
  bandExtractSpaceMaxGen (fun y => (tmBandStep M).spaceOf y) lo X X' P (hi + 1) hi

private lemma bitStreamTrace_congr_time {α β : Type}
    {step : α → (List β × α) ⊕ List β} {T₁ T₂ S : α → ℕ}
    (hT : ∀ z, T₁ z = T₂ z) {x : α} {out : List β} {t s : ℕ}
    (h : BitStreamTrace step T₁ S x out t s) :
    BitStreamTrace step T₂ S x out t s := by
  induction h with
  | done hstep => rw [hT]; exact BitStreamTrace.done hstep
  | more hstep _ ih => rw [hT]; exact BitStreamTrace.more hstep ih

private lemma bandStep_traceGen (T S : ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) → ℕ) (lo X X' : ℕ) (P : List ℕ) :
    ∀ (fuel hi : ℕ), hi < fuel →
      BitStreamTrace bandStepFn T S
        ((lo, hi), (X, (X', P))) (extractBandRuns lo hi X X' P)
        (bandExtractTimeSumGen T lo X X' P fuel hi) (bandExtractSpaceMaxGen S lo X X' P fuel hi)
  | 0, _, h => by omega
  | fuel + 1, hi, hltFuel => by
    unfold bandExtractTimeSumGen bandExtractSpaceMaxGen
    by_cases hlt : hi < oddStart lo
    · simp only [hlt, ↓reduceIte]
      have hstep : bandStepFn ((lo, hi), (X, (X', P))) = .inr [] := by simp [bandStepFn, hlt]
      have hout : extractBandRuns lo hi X X' P = [] := by simp [extractBandRuns, oddRange_eq_nil_of_lt hlt]
      rw [hout]
      exact BitStreamTrace.done hstep
    · have hle : oddStart lo ≤ hi := Nat.le_of_not_lt hlt
      simp only [hlt, ↓reduceIte]
      by_cases hmore : oddStart lo + 2 ≤ oddHi hi
      · simp only [hmore, ↓reduceIte]
        have hstep : bandStepFn ((lo, hi), (X, (X', P))) =
            .inl ([extractRunGaps (oddHi hi) X X' P], ((lo, oddHi hi - 2), (X, (X', P)))) := by
          simp [bandStepFn, hlt, hmore]
        have hdec : oddHi hi - 2 < fuel := by have := oddHi_le hi; omega
        have hrest := bandStep_traceGen T S lo X X' P fuel (oddHi hi - 2) hdec
        have hout : extractBandRuns lo hi X X' P =
            extractBandRuns lo (oddHi hi - 2) X X' P ++ [extractRunGaps (oddHi hi) X X' P] := by
          unfold extractBandRuns
          rw [oddRange_split_hi hle]; simp only [hmore, ↓reduceIte, List.map_append, List.map_singleton]
        rw [hout]
        exact BitStreamTrace.more hstep hrest
      · simp only [hmore, ↓reduceIte]
        have hstep : bandStepFn ((lo, hi), (X, (X', P))) = .inr [extractRunGaps (oddHi hi) X X' P] := by
          simp [bandStepFn, hlt, hmore]
        have hout : extractBandRuns lo hi X X' P = [extractRunGaps (oddHi hi) X X' P] := by
          unfold extractBandRuns
          rw [oddRange_split_hi hle]; simp only [hmore, ↓reduceIte, List.nil_append, List.map_singleton]
        rw [hout]
        exact BitStreamTrace.done hstep

/-- **Band Run Extractor Machine (`tmExtractBandRuns M`):**
streams `extractBandRuns lo hi X X' P = (oddRange lo hi).map (fun a => extractRunGaps a X X' P)`
with exact per-multiplier amortized time sum `bandExtractTimeSum` and peak space `bandExtractSpaceMax`! -/
noncomputable def tmExtractBandRuns (M : MulOracle) :
    TM2Spec bandInEnc (listBitEnc natListEnc) (fun y => extractBandRuns y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) :=
  @tmStreamBit ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) (List ℕ) bandInEnc natListEnc bandStepFn
    (fun y => extractBandRuns y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2)
    (tmBandStep M)
    (fun y => bandExtractTimeSum M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2)
    (fun y => bandExtractSpaceMax M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2)
    (fun ⟨⟨lo, hi⟩, ⟨X, ⟨X', P⟩⟩⟩ => by
      refine ⟨bandExtractTimeSumGen (bandStepTimeOf M) lo X X' P (hi + 1) hi,
              bandExtractSpaceMaxGen (fun z => (tmBandStep M).spaceOf z) lo X X' P (hi + 1) hi,
              by dsimp only; rw [bandExtractTimeSum],
              by dsimp only; rw [bandExtractSpaceMax], ?_⟩
      refine bitStreamTrace_congr_time (fun z => ?_)
        (bandStep_traceGen (bandStepTimeOf M) (fun z => (tmBandStep M).spaceOf z)
          lo X X' P (hi + 1) hi (Nat.lt_succ_self _))
      dsimp only [bandStepTimeOf]
      generalize bandStepFn z = v
      rcases v with ⟨ch, z'⟩ | ch <;> rfl)

private lemma gapStreamBits_le_map_mul {c : ℕ} (hc : 1 ≤ c) (gs : List ℕ) :
    gapStreamBits gs ≤ gapStreamBits (gs.map (c * ·)) := by
  induction gs with
  | nil => exact le_rfl
  | cons g rest ih =>
    simp only [List.map_cons, gapStreamBits_cons]
    have h1 : (scNatEnc g).length ≤ (scNatEnc (c * g)).length :=
      scNatEnc_length_mono (Nat.le_mul_of_pos_left g hc)
    omega

lemma tmBandStep_timeOf_le (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) :
    let a := oddHi hi
    let sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
    let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    (tmBandStep M).timeOf ((lo, hi), (X, (X', P))) ≤
      4000000000000000 * L ^ 2 +
        10000000000 * (gapStreamBits P + 1) +
        1200000 * scaleMulCost M a sc +
        25000000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc) := by
  intro a sc L
  change bandStepTimeBound M lo hi X X' P ≤ _
  dsimp only [bandStepTimeBound]
  change (if hi < oddStart lo then 50000 * L + 5000 * (gapStreamBits P + 1) else
    4000000000000000 * L ^ 2 + 10000000000 * (gapStreamBits P + 1) +
      1200000 * scaleMulCost M a sc +
      25000000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc)) ≤ _
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  split_ifs
  · have h0a : 0 ≤ scaleMulCost M a sc := Nat.zero_le _
    have h0b : 0 ≤ sc.length * (2 * (natEnc a).length + 1) := Nat.zero_le _
    linarith only [hL1, hLsq, h0a, h0b]
  · exact le_rfl

lemma tmBandStep_spaceOf_le (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) :
    let a := oddHi hi
    let sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
    let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    let W := 2 * (natEnc a).length + maxBitLen sc
    (tmBandStep M).spaceOf ((lo, hi), (X, (X', P))) ≤
      4000000 * L + 30000 * (gapStreamBits P + 1) +
        100 * mulSpaceBound M W +
        4000 * (sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + W) := by
  intro a sc L W
  change bandStepSpaceBound M lo hi X X' P ≤ _
  dsimp only [bandStepSpaceBound]
  split_ifs
  · omega
  · exact le_rfl

private lemma tmBandStep_timeOf_empty (M : MulOracle) {lo hi : ℕ} (hlt : hi < oddStart lo) (X X' : ℕ) (P : List ℕ) :
    let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    (tmBandStep M).timeOf ((lo, hi), (X, (X', P))) ≤ 50000 * L + 5000 * (gapStreamBits P + 1) := by
  intro L
  change bandStepTimeBound M lo hi X X' P ≤ _
  dsimp only [bandStepTimeBound]
  simp only [hlt, ↓reduceIte]
  exact le_rfl

private lemma tmBandStep_spaceOf_empty (M : MulOracle) {lo hi : ℕ} (hlt : hi < oddStart lo) (X X' : ℕ) (P : List ℕ) :
    let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    (tmBandStep M).spaceOf ((lo, hi), (X, (X', P))) ≤ 3000 * L + 500 * (gapStreamBits P + 1) := by
  intro L
  change bandStepSpaceBound M lo hi X X' P ≤ _
  dsimp only [bandStepSpaceBound]
  simp only [hlt, ↓reduceIte]
  exact le_rfl

private lemma runsGapBits_append (r₁ r₂ : List (List ℕ)) :
    runsGapBits (r₁ ++ r₂) = runsGapBits r₁ + runsGapBits r₂ := by
  unfold runsGapBits; simp

/-- Closed-form band-extraction time bound summing over `a ∈ oddRange lo hi`! -/
theorem bandExtractTimeSum_le (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) (W : ℕ)
    (hW : ∀ a ∈ oddRange lo hi,
      2 * (natEnc a).length + maxBitLen (scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P) ≤ W) :
    let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    let runs := extractBandRuns lo hi X X' P
    let mBand := (runs.map List.length).sum
    bandExtractTimeSum M lo hi X X' P ≤
      ((oddRange lo hi).length + 1) * (10000000000000000 * L ^ 2 + 30000000000 * (gapStreamBits P + 1)) +
        3000000 * (mBand + (oddRange lo hi).length + 1) * mulTimeBound M W +
        60000000 * (mBand * (2 * (natEnc hi).length + 1) + runsGapBits runs) := by
  intro L runs mBand
  set A := 10000000000000000 * L ^ 2 + 30000000000 * (gapStreamBits P + 1)
  set MW := mulTimeBound M W
  set H := 2 * (natEnc hi).length + 1
  have hrec : ∀ fuel hcur, hcur < fuel → hcur ≤ hi →
      let runs' := extractBandRuns lo hcur X X' P
      let m' := (runs'.map List.length).sum
      bandExtractTimeSumGen (bandStepTimeOf M) lo X X' P fuel hcur ≤
        ((oddRange lo hcur).length + 1) * A +
          3000000 * (m' + (oddRange lo hcur).length + 1) * MW +
          60000000 * (m' * H + runsGapBits runs') := by
    intro fuel
    induction fuel with
    | zero => intro _ h0; omega
    | succ fuel ih =>
      intro hcur hltFuel hleHi
      dsimp only
      unfold bandExtractTimeSumGen
      have hcurLen : (natEnc hcur).length ≤ (natEnc hi).length := natEnc_length_mono hleHi
      have hLcur : (natEnc lo).length + (natEnc hcur).length + (natEnc X).length + (natEnc X').length + 1 ≤ L := by
        dsimp only [L]; omega
      have hLcurSq : ((natEnc lo).length + (natEnc hcur).length + (natEnc X).length + (natEnc X').length + 1) ^ 2 ≤ L ^ 2 :=
        Nat.pow_le_pow_left hLcur 2
      have hL1 : 1 ≤ L := by dsimp only [L]; omega
      have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
      by_cases hlt : hcur < oddStart lo
      · simp only [hlt, ↓reduceIte]
        have hstepFn : bandStepFn ((lo, hcur), (X, (X', P))) = .inr [] := by simp [bandStepFn, hlt]
        have hmt : (tmBandStep M).timeOf ((lo, hcur), (X, (X', P))) ≤ 50000 * L + 5000 * (gapStreamBits P + 1) := by
          have h1 := tmBandStep_timeOf_empty M hlt X X' P
          dsimp only at h1; linarith only [h1, hLcur]
        dsimp only [bandStepTimeOf]
        rw [hstepFn]; dsimp only
        simp only [listBitEnc, List.length_nil]
        have hA_le : A ≤ ((oddRange lo hcur).length + 1) * A := Nat.le_mul_of_pos_left A (Nat.succ_pos _)
        have hsmall : 2 * (tmBandStep M).timeOf ((lo, hcur), (X, (X', P))) + 4 * 0 + 4 * 0 + 24 ≤ A := by
          dsimp only [A]; linarith only [hmt, hL1, hLsq]
        have hgoal : 2 * (tmBandStep M).timeOf ((lo, hcur), (X, (X', P))) + 4 * 0 + 4 * 0 + 24 ≤ ((oddRange lo hcur).length + 1) * A := le_trans hsmall hA_le
        omega
      · have hle : oddStart lo ≤ hcur := Nat.le_of_not_lt hlt
        have hcurPos : 1 ≤ hcur := le_trans (oddStart_pos lo) hle
        simp only [hlt, ↓reduceIte]
        set a := oddHi hcur
        have haOdd : a % 2 = 1 := by dsimp only [a, oddHi]; split_ifs <;> omega
        have haPos : 1 ≤ a := by omega
        have haNe : a ≠ 0 := by omega
        have haLe : a ≤ hcur := oddHi_le hcur
        have haLen : (natEnc a).length ≤ (natEnc hi).length := natEnc_length_mono (le_trans haLe hleHi)
        have haMem : a ∈ oddRange lo hi := by
          have h1 : a ∈ oddRange lo hcur := by rw [oddRange_split_hi hle]; simp [a]
          rw [mem_oddRange] at h1 ⊢; exact ⟨h1.1, h1.2.1, le_trans h1.2.2 hleHi⟩
        set sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
        have hWa : 2 * (natEnc a).length + maxBitLen sc ≤ W := hW a haMem
        have hmulW : mulTimeBound M (2 * (natEnc a).length + maxBitLen sc) ≤ MW := by
          dsimp only [MW, mulTimeBound]
          exact Finset.sup_mono (Finset.range_mono (by omega))
        set ra := extractRunGaps a X X' P
        have hraEq : ra = sc.map ((a * a) * ·) := by simp [ra, extractRunGaps, haNe, sc]
        have hraLen : ra.length = sc.length := by rw [hraEq, List.length_map]
        have hscBits : gapStreamBits sc ≤ gapStreamBits ra := by
          rw [hraEq]; exact gapStreamBits_le_map_mul (Nat.mul_pos haPos haPos) sc
        have hmt : (tmBandStep M).timeOf ((lo, hcur), (X, (X', P))) ≤
            4000000000000000 * L ^ 2 + 10000000000 * (gapStreamBits P + 1) +
              1200000 * (ra.length + 1) * MW +
              25000000 * (ra.length * H + gapStreamBits ra) := by
          have h1 := tmBandStep_timeOf_le M lo hcur X X' P
          have h2 : scaleMulCost M a sc ≤ (ra.length + 1) * MW :=
            le_trans (scaleMulCost_le_uniform M a sc) (by rw [hraLen]; exact Nat.mul_le_mul_left _ hmulW)
          have h3 : sc.length * (2 * (natEnc a).length + 1) ≤ ra.length * H := by
            rw [hraLen]; exact Nat.mul_le_mul_left _ (by dsimp only [H]; omega)
          dsimp only [a, sc] at h1 ⊢
          linarith only [h1, hLcurSq, h2, h3, hscBits]
        have hsingL : (listBitEnc natListEnc [ra]).length ≤ 4 * gapStreamBits ra + 2 := by
          simp [listBitEnc, doubleBits_length, natListEnc_length_eq]; omega
        have hnextL : (bandInEnc ((lo, a - 2), (X, (X', P)))).length ≤ 8 * L + 2 * gapStreamBits P + 10 := by
          dsimp only [bandInEnc]
          rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only
          have hsub : (natEnc (a - 2)).length ≤ (natEnc hi).length := le_trans (natEnc_length_sub_le a 2) haLen
          dsimp only [L]; omega
        have hstepTime : bandStepTimeOf M ((lo, hcur), (X, (X', P))) ≤
            A + 3000000 * (ra.length + 1) * MW +
              60000000 * (ra.length * H + (gapStreamBits ra + 1)) := by
          dsimp only [bandStepTimeOf]
          have hfn : bandStepFn ((lo, hcur), (X, (X', P))) =
              if oddStart lo + 2 ≤ a then .inl ([ra], ((lo, a - 2), (X, (X', P)))) else .inr [ra] := by
            simp [bandStepFn, hlt, a, ra]
          rw [hfn]
          split_ifs <;> (dsimp only [A]; have h0m : 0 ≤ (ra.length + 1) * MW := Nat.zero_le _; have h0r : 0 ≤ ra.length * H := Nat.zero_le _; linarith only [hmt, hsingL, hnextL, hL1, hLsq, h0m, h0r])
        by_cases hmore : oddStart lo + 2 ≤ a
        · simp only [hmore, ↓reduceIte]
          have hrest := ih (a - 2) (by omega) (le_trans (Nat.sub_le a 2) (le_trans haLe hleHi))
          have hsplit : oddRange lo hcur = oddRange lo (a - 2) ++ [a] := by
            rw [oddRange_split_hi hle]; simp only [show oddStart lo + 2 ≤ oddHi hcur from hmore, ↓reduceIte]; rfl
          have hlenSplit : (oddRange lo hcur).length = (oddRange lo (a - 2)).length + 1 := by
            rw [hsplit, List.length_append, List.length_singleton]
          have hrunsSplit : extractBandRuns lo hcur X X' P = extractBandRuns lo (a - 2) X X' P ++ [ra] := by
            unfold extractBandRuns; rw [hsplit, List.map_append, List.map_singleton]
          have hmSplit : ((extractBandRuns lo hcur X X' P).map List.length).sum =
              ((extractBandRuns lo (a - 2) X X' P).map List.length).sum + ra.length := by
            rw [hrunsSplit, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hrgSplit : runsGapBits (extractBandRuns lo hcur X X' P) =
              runsGapBits (extractBandRuns lo (a - 2) X X' P) + (gapStreamBits ra + 1) := by
            rw [hrunsSplit, runsGapBits_append]; simp [runsGapBits]
          rw [hlenSplit, hmSplit, hrgSplit]
          have hdist1 : ((oddRange lo (a - 2)).length + 1 + 1) * A =
              ((oddRange lo (a - 2)).length + 1) * A + A := by ring
          have hdist2 : 3000000 * (((extractBandRuns lo (a - 2) X X' P).map List.length).sum + ra.length +
                ((oddRange lo (a - 2)).length + 1) + 1) * MW =
              3000000 * (((extractBandRuns lo (a - 2) X X' P).map List.length).sum +
                (oddRange lo (a - 2)).length + 1) * MW + 3000000 * (ra.length + 1) * MW := by ring
          have hdist3 : (((extractBandRuns lo (a - 2) X X' P).map List.length).sum + ra.length) * H =
              ((extractBandRuns lo (a - 2) X X' P).map List.length).sum * H + ra.length * H := by ring
          rw [hdist1, hdist2, hdist3]
          linarith only [hstepTime, hrest]
        · simp only [hmore, ↓reduceIte]
          have hsplit : oddRange lo hcur = [a] := by
            rw [oddRange_split_hi hle]; simp only [show ¬ oddStart lo + 2 ≤ oddHi hcur from hmore, ↓reduceIte, List.nil_append]; rfl
          have hlenSplit : (oddRange lo hcur).length = 1 := by rw [hsplit]; rfl
          have hrunsSplit : extractBandRuns lo hcur X X' P = [ra] := by
            unfold extractBandRuns; rw [hsplit, List.map_singleton]
          have hmSplit : ((extractBandRuns lo hcur X X' P).map List.length).sum = ra.length := by
            rw [hrunsSplit]; simp
          have hrgSplit : runsGapBits (extractBandRuns lo hcur X X' P) = gapStreamBits ra + 1 := by
            rw [hrunsSplit]; simp [runsGapBits]
          rw [hlenSplit, hmSplit, hrgSplit]
          have h1 : A ≤ (1 + 1) * A := by omega
          have h2 : 3000000 * (ra.length + 1) * MW ≤ 3000000 * (ra.length + 1 + 1) * MW :=
            Nat.mul_le_mul_right MW (Nat.mul_le_mul_left 3000000 (Nat.le_succ _))
          linarith only [hstepTime, h1, h2]
  exact hrec (hi + 1) hi (by omega) le_rfl

/-- Tight per-gap band-extraction time bound when `mulTimeBound M k ≤ K * (k + 1)` on `[0, W]`:
avoids `maxBitLen` inflation from the leading element `p₀` of each run! -/
theorem bandExtractTimeSum_le_linear (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) (W K : ℕ)
    (hK : ∀ k ≤ W, mulTimeBound M k ≤ K * (k + 1))
    (hW : ∀ a ∈ oddRange lo hi,
      2 * (natEnc a).length + maxBitLen (scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P) ≤ W) :
    let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    let runs := extractBandRuns lo hi X X' P
    let mBand := (runs.map List.length).sum
    bandExtractTimeSum M lo hi X X' P ≤
      ((oddRange lo hi).length + 1) *
        (10000000000000000 * L ^ 2 + 30000000000 * (gapStreamBits P + 1) +
          3000000 * K * (2 * (natEnc hi).length + 1)) +
        (3000000 * K + 60000000) * (mBand * (2 * (natEnc hi).length + 1) + runsGapBits runs) := by
  intro L runs mBand
  set H := 2 * (natEnc hi).length + 1
  set A := 10000000000000000 * L ^ 2 + 30000000000 * (gapStreamBits P + 1) + 3000000 * K * H
  set C := 3000000 * K + 60000000
  have hrec : ∀ fuel hcur, hcur < fuel → hcur ≤ hi →
      let runs' := extractBandRuns lo hcur X X' P
      let m' := (runs'.map List.length).sum
      bandExtractTimeSumGen (bandStepTimeOf M) lo X X' P fuel hcur ≤
        ((oddRange lo hcur).length + 1) * A + C * (m' * H + runsGapBits runs') := by
    intro fuel
    induction fuel with
    | zero => intro _ h0; omega
    | succ fuel ih =>
      intro hcur hltFuel hleHi
      dsimp only
      unfold bandExtractTimeSumGen
      have hcurLen : (natEnc hcur).length ≤ (natEnc hi).length := natEnc_length_mono hleHi
      have hLcur : (natEnc lo).length + (natEnc hcur).length + (natEnc X).length + (natEnc X').length + 1 ≤ L := by
        dsimp only [L]; omega
      have hLcurSq : ((natEnc lo).length + (natEnc hcur).length + (natEnc X).length + (natEnc X').length + 1) ^ 2 ≤ L ^ 2 :=
        Nat.pow_le_pow_left hLcur 2
      have hL1 : 1 ≤ L := by dsimp only [L]; omega
      have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
      by_cases hlt : hcur < oddStart lo
      · simp only [hlt, ↓reduceIte]
        have hstepFn : bandStepFn ((lo, hcur), (X, (X', P))) = .inr [] := by simp [bandStepFn, hlt]
        have hmt : (tmBandStep M).timeOf ((lo, hcur), (X, (X', P))) ≤ 50000 * L + 5000 * (gapStreamBits P + 1) := by
          have h1 := tmBandStep_timeOf_empty M hlt X X' P
          dsimp only at h1; linarith only [h1, hLcur]
        dsimp only [bandStepTimeOf]
        rw [hstepFn]; dsimp only
        simp only [listBitEnc, List.length_nil]
        have hA_le : A ≤ ((oddRange lo hcur).length + 1) * A := Nat.le_mul_of_pos_left A (Nat.succ_pos _)
        have hsmall : 2 * (tmBandStep M).timeOf ((lo, hcur), (X, (X', P))) + 4 * 0 + 4 * 0 + 24 ≤ A := by
          dsimp only [A]; have : 0 ≤ 3000000 * K * H := Nat.zero_le _; linarith only [hmt, hL1, hLsq, this]
        exact le_trans (le_trans hsmall hA_le) (Nat.le_add_right _ _)
      · have hle : oddStart lo ≤ hcur := Nat.le_of_not_lt hlt
        have hcurPos : 1 ≤ hcur := le_trans (oddStart_pos lo) hle
        simp only [hlt, ↓reduceIte]
        set a := oddHi hcur
        have haOdd : a % 2 = 1 := by dsimp only [a, oddHi]; split_ifs <;> omega
        have haPos : 1 ≤ a := by omega
        have haNe : a ≠ 0 := by omega
        have haLe : a ≤ hcur := oddHi_le hcur
        have haLen : (natEnc a).length ≤ (natEnc hi).length := natEnc_length_mono (le_trans haLe hleHi)
        have haMem : a ∈ oddRange lo hi := by
          have h1 : a ∈ oddRange lo hcur := by rw [oddRange_split_hi hle]; simp [a]
          rw [mem_oddRange] at h1 ⊢; exact ⟨h1.1, h1.2.1, le_trans h1.2.2 hleHi⟩
        set sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
        have hWa : 2 * (natEnc a).length + maxBitLen sc ≤ W := hW a haMem
        set ra := extractRunGaps a X X' P
        have hraEq : ra = sc.map ((a * a) * ·) := by simp [ra, extractRunGaps, haNe, sc]
        have hraLen : ra.length = sc.length := by rw [hraEq, List.length_map]
        have hscBits : gapStreamBits sc ≤ gapStreamBits ra := by
          rw [hraEq]; exact gapStreamBits_le_map_mul (Nat.mul_pos haPos haPos) sc
        have hscH : sc.length * (2 * (natEnc a).length + 1) ≤ ra.length * H := by
          rw [hraLen]; exact Nat.mul_le_mul_left _ (by dsimp only [H]; omega)
        have hScaleLin : scaleMulCost M a sc ≤ K * (ra.length * H + gapStreamBits ra) + K * H := by
          have h1 := scaleMulCost_le_linear M a sc W K hK hWa
          have h2 : sc.length * (2 * (natEnc a).length + 1) + gapStreamBits sc + (2 * (natEnc a).length + 1) ≤
              ra.length * H + gapStreamBits ra + H := by dsimp only [H] at hscH ⊢; omega
          have h3 := Nat.mul_le_mul_left K h2
          have h4 : K * (ra.length * H + gapStreamBits ra + H) = K * (ra.length * H + gapStreamBits ra) + K * H := by ring
          exact le_trans h1 (h4 ▸ h3)
        have hmt : (tmBandStep M).timeOf ((lo, hcur), (X, (X', P))) ≤
            4000000000000000 * L ^ 2 + 10000000000 * (gapStreamBits P + 1) +
              1200000 * (K * H) + (1200000 * K + 25000000) * (ra.length * H + gapStreamBits ra) := by
          have h1 := tmBandStep_timeOf_le M lo hcur X X' P
          have hdist : (1200000 * K + 25000000) * (ra.length * H + gapStreamBits ra) =
              1200000 * (K * (ra.length * H + gapStreamBits ra)) + 25000000 * (ra.length * H + gapStreamBits ra) := by ring
          dsimp only [a, sc] at h1 ⊢
          linarith only [h1, hLcurSq, hScaleLin, hscH, hscBits, hdist]
        have hsingL : (listBitEnc natListEnc [ra]).length ≤ 4 * gapStreamBits ra + 2 := by
          simp [listBitEnc, doubleBits_length, natListEnc_length_eq]; omega
        have hnextL : (bandInEnc ((lo, a - 2), (X, (X', P)))).length ≤ 8 * L + 2 * gapStreamBits P + 10 := by
          dsimp only [bandInEnc]
          rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only
          have hsub : (natEnc (a - 2)).length ≤ (natEnc hi).length := le_trans (natEnc_length_sub_le a 2) haLen
          dsimp only [L]; omega
        have hstepTime : bandStepTimeOf M ((lo, hcur), (X, (X', P))) ≤
            A + C * (ra.length * H + (gapStreamBits ra + 1)) := by
          dsimp only [bandStepTimeOf]
          have hfn : bandStepFn ((lo, hcur), (X, (X', P))) =
              if oddStart lo + 2 ≤ a then .inl ([ra], ((lo, a - 2), (X, (X', P)))) else .inr [ra] := by
            simp [bandStepFn, hlt, a, ra]
          rw [hfn]
          have hCeq : C * (ra.length * H + (gapStreamBits ra + 1)) =
              3000000 * (K * (ra.length * H + gapStreamBits ra)) + 3000000 * K +
                60000000 * (ra.length * H + gapStreamBits ra) + 60000000 := by dsimp only [C]; ring
          have hAeq : 3000000 * K * H = 3000000 * (K * H) := by ring
          have hM1 : (1200000 * K + 25000000) * (ra.length * H + gapStreamBits ra) =
              1200000 * (K * (ra.length * H + gapStreamBits ra)) + 25000000 * (ra.length * H + gapStreamBits ra) := by ring
          have h0a : 0 ≤ K * (ra.length * H + gapStreamBits ra) := Nat.zero_le _
          have h0b : 0 ≤ K * H := Nat.zero_le _
          have h0c : 0 ≤ ra.length * H := Nat.zero_le _
          split_ifs <;> (dsimp only [A]; linarith only [hmt, hsingL, hnextL, hL1, hLsq, hCeq, hAeq, hM1, h0a, h0b, h0c])
        by_cases hmore : oddStart lo + 2 ≤ a
        · simp only [hmore, ↓reduceIte]
          have hrest := ih (a - 2) (by omega) (le_trans (Nat.sub_le a 2) (le_trans haLe hleHi))
          have hsplit : oddRange lo hcur = oddRange lo (a - 2) ++ [a] := by
            rw [oddRange_split_hi hle]; simp only [show oddStart lo + 2 ≤ oddHi hcur from hmore, ↓reduceIte]; rfl
          have hlenSplit : (oddRange lo hcur).length = (oddRange lo (a - 2)).length + 1 := by
            rw [hsplit, List.length_append, List.length_singleton]
          have hrunsSplit : extractBandRuns lo hcur X X' P = extractBandRuns lo (a - 2) X X' P ++ [ra] := by
            unfold extractBandRuns; rw [hsplit, List.map_append, List.map_singleton]
          have hmSplit : ((extractBandRuns lo hcur X X' P).map List.length).sum =
              ((extractBandRuns lo (a - 2) X X' P).map List.length).sum + ra.length := by
            rw [hrunsSplit, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hrgSplit : runsGapBits (extractBandRuns lo hcur X X' P) =
              runsGapBits (extractBandRuns lo (a - 2) X X' P) + (gapStreamBits ra + 1) := by
            rw [hrunsSplit, runsGapBits_append]; simp [runsGapBits]
          rw [hlenSplit, hmSplit, hrgSplit]
          have hdist1 : ((oddRange lo (a - 2)).length + 1 + 1) * A =
              ((oddRange lo (a - 2)).length + 1) * A + A := by ring
          have hdist2 : C * ((((extractBandRuns lo (a - 2) X X' P).map List.length).sum + ra.length) * H +
                (runsGapBits (extractBandRuns lo (a - 2) X X' P) + (gapStreamBits ra + 1))) =
              C * (((extractBandRuns lo (a - 2) X X' P).map List.length).sum * H +
                runsGapBits (extractBandRuns lo (a - 2) X X' P)) +
              C * (ra.length * H + (gapStreamBits ra + 1)) := by ring
          rw [hdist1, hdist2]
          linarith only [hstepTime, hrest]
        · simp only [hmore, ↓reduceIte]
          have hsplit : oddRange lo hcur = [a] := by
            rw [oddRange_split_hi hle]; simp only [show ¬ oddStart lo + 2 ≤ oddHi hcur from hmore, ↓reduceIte, List.nil_append]; rfl
          have hlenSplit : (oddRange lo hcur).length = 1 := by rw [hsplit]; rfl
          have hrunsSplit : extractBandRuns lo hcur X X' P = [ra] := by
            unfold extractBandRuns; rw [hsplit, List.map_singleton]
          have hmSplit : ((extractBandRuns lo hcur X X' P).map List.length).sum = ra.length := by
            rw [hrunsSplit]; simp
          have hrgSplit : runsGapBits (extractBandRuns lo hcur X X' P) = gapStreamBits ra + 1 := by
            rw [hrunsSplit]; simp [runsGapBits]
          rw [hlenSplit, hmSplit, hrgSplit]
          have h1 : A ≤ (1 + 1) * A := by omega
          linarith only [hstepTime, h1]
  exact hrec (hi + 1) hi (by omega) le_rfl

/-- Closed-form band-extraction peak space bound! -/
theorem bandExtractSpaceMax_le (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) (W : ℕ)
    (hW : ∀ a ∈ oddRange lo hi,
      2 * (natEnc a).length + maxBitLen (scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P) ≤ W) :
    let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    let runs := extractBandRuns lo hi X X' P
    let mBand := (runs.map List.length).sum
    bandExtractSpaceMax M lo hi X X' P ≤
      4000000 * L + 30000 * (gapStreamBits P + 1) + 100 * mulSpaceBound M W +
        4000 * (mBand * (2 * (natEnc hi).length + 1) + runsGapBits runs + W) := by
  intro L runs mBand
  set H := 2 * (natEnc hi).length + 1
  have hrec : ∀ fuel hcur, hcur < fuel → hcur ≤ hi →
      let runs' := extractBandRuns lo hcur X X' P
      let m' := (runs'.map List.length).sum
      bandExtractSpaceMaxGen (fun y => (tmBandStep M).spaceOf y) lo X X' P fuel hcur ≤
        4000000 * L + 30000 * (gapStreamBits P + 1) + 100 * mulSpaceBound M W +
          4000 * (m' * H + runsGapBits runs' + W) := by
    intro fuel
    induction fuel with
    | zero => intro _ h0; omega
    | succ fuel ih =>
      intro hcur hltFuel hleHi
      dsimp only
      unfold bandExtractSpaceMaxGen
      have hcurLen : (natEnc hcur).length ≤ (natEnc hi).length := natEnc_length_mono hleHi
      have hLcur : (natEnc lo).length + (natEnc hcur).length + (natEnc X).length + (natEnc X').length + 1 ≤ L := by
        dsimp only [L]; omega
      by_cases hlt : hcur < oddStart lo
      · simp only [hlt, ↓reduceIte]
        have h1 := tmBandStep_spaceOf_empty M hlt X X' P
        dsimp only at h1
        have h2 : (tmBandStep M).spaceOf ((lo, hcur), (X, (X', P))) ≤ 4000000 * L + 30000 * (gapStreamBits P + 1) := by linarith only [h1, hLcur]
        omega
      · have hle : oddStart lo ≤ hcur := Nat.le_of_not_lt hlt
        have hcurPos : 1 ≤ hcur := le_trans (oddStart_pos lo) hle
        simp only [hlt, ↓reduceIte]
        set a := oddHi hcur
        have haOdd : a % 2 = 1 := by dsimp only [a, oddHi]; split_ifs <;> omega
        have haPos : 1 ≤ a := by omega
        have haNe : a ≠ 0 := by omega
        have haLe : a ≤ hcur := oddHi_le hcur
        have haLen : (natEnc a).length ≤ (natEnc hi).length := natEnc_length_mono (le_trans haLe hleHi)
        have haMem : a ∈ oddRange lo hi := by
          have h1 : a ∈ oddRange lo hcur := by rw [oddRange_split_hi hle]; simp [a]
          rw [mem_oddRange] at h1 ⊢; exact ⟨h1.1, h1.2.1, le_trans h1.2.2 hleHi⟩
        set sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P
        have hWa : 2 * (natEnc a).length + maxBitLen sc ≤ W := hW a haMem
        have hmsW : mulSpaceBound M (2 * (natEnc a).length + maxBitLen sc) ≤ mulSpaceBound M W := by
          unfold mulSpaceBound mulTimeBound
          have h1 : (Finset.range (2 * (natEnc a).length + maxBitLen sc + 1)).sup M.time ≤
              (Finset.range (W + 1)).sup M.time := Finset.sup_mono (Finset.range_mono (by omega))
          have h2 := Nat.mul_le_mul_right (maxPushCount M.tm) h1
          omega
        set ra := extractRunGaps a X X' P
        have hraEq : ra = sc.map ((a * a) * ·) := by simp [ra, extractRunGaps, haNe, sc]
        have hraLen : ra.length = sc.length := by rw [hraEq, List.length_map]
        have hscBits : gapStreamBits sc ≤ gapStreamBits ra := by
          rw [hraEq]; exact gapStreamBits_le_map_mul (Nat.mul_pos haPos haPos) sc
        have hms : (tmBandStep M).spaceOf ((lo, hcur), (X, (X', P))) ≤
            4000000 * L + 30000 * (gapStreamBits P + 1) + 100 * mulSpaceBound M W +
              4000 * (ra.length * H + gapStreamBits ra + W) := by
          have h1 := tmBandStep_spaceOf_le M lo hcur X X' P
          have h3 : sc.length * (2 * (natEnc a).length + 1) ≤ ra.length * H := by
            rw [hraLen]; exact Nat.mul_le_mul_left _ (by dsimp only [H]; omega)
          dsimp only [a, sc] at h1 ⊢
          linarith only [h1, hLcur, hmsW, hWa, h3, hscBits]
        by_cases hmore : oddStart lo + 2 ≤ a
        · simp only [hmore, ↓reduceIte]
          have hrest := ih (a - 2) (by omega) (le_trans (Nat.sub_le a 2) (le_trans haLe hleHi))
          have hsplit : oddRange lo hcur = oddRange lo (a - 2) ++ [a] := by
            rw [oddRange_split_hi hle]; simp only [show oddStart lo + 2 ≤ oddHi hcur from hmore, ↓reduceIte]; rfl
          have hrunsSplit : extractBandRuns lo hcur X X' P = extractBandRuns lo (a - 2) X X' P ++ [ra] := by
            unfold extractBandRuns; rw [hsplit, List.map_append, List.map_singleton]
          have hmSplit : ((extractBandRuns lo hcur X X' P).map List.length).sum =
              ((extractBandRuns lo (a - 2) X X' P).map List.length).sum + ra.length := by
            rw [hrunsSplit, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hrgSplit : runsGapBits (extractBandRuns lo hcur X X' P) =
              runsGapBits (extractBandRuns lo (a - 2) X X' P) + (gapStreamBits ra + 1) := by
            rw [hrunsSplit, runsGapBits_append]; simp [runsGapBits]
          rw [hmSplit, hrgSplit]
          have hdist : (((extractBandRuns lo (a - 2) X X' P).map List.length).sum + ra.length) * H =
              ((extractBandRuns lo (a - 2) X X' P).map List.length).sum * H + ra.length * H := by ring
          rw [hdist]
          have h0a : 0 ≤ ((extractBandRuns lo (a - 2) X X' P).map List.length).sum * H := Nat.zero_le _
          have h0b : 0 ≤ ra.length * H := Nat.zero_le _
          exact max_le (by linarith only [hms, h0a]) (by linarith only [hrest, h0b])
        · simp only [hmore, ↓reduceIte]
          have hsplit : oddRange lo hcur = [a] := by rw [oddRange_split_hi hle]; simp only [show ¬ oddStart lo + 2 ≤ oddHi hcur from hmore, ↓reduceIte, List.nil_append]; rfl
          have hrunsSplit : extractBandRuns lo hcur X X' P = [ra] := by
            unfold extractBandRuns; rw [hsplit, List.map_singleton]
          have hmSplit : ((extractBandRuns lo hcur X X' P).map List.length).sum = ra.length := by rw [hrunsSplit]; simp
          have hrgSplit : runsGapBits (extractBandRuns lo hcur X X' P) = gapStreamBits ra + 1 := by
            rw [hrunsSplit]; simp [runsGapBits]
          rw [hmSplit, hrgSplit]
          linarith only [hms]
  exact hrec (hi + 1) hi (by omega) le_rfl

/-- Time bound for `tmExtractBandRuns M` directly in terms of `bandExtractTimeSum`. -/
lemma tmExtractBandRuns_timeOf_le (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) :
    let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    (tmExtractBandRuns M).timeOf ((lo, hi), (X, (X', P))) ≤
      bandExtractTimeSum M lo hi X X' P + 100 * L + 20 * gapStreamBits P +
        20 * runsGapBits (extractBandRuns lo hi X X' P) + 100 := by
  intro L
  have hInL : (bandInEnc ((lo, hi), (X, (X', P)))).length ≤ 8 * L + 2 * gapStreamBits P + 10 := by
    dsimp only [bandInEnc]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only
    dsimp only [L]; omega
  have hOutL := listBitEnc_natListEnc_length_le (extractBandRuns lo hi X X' P)
  unfold tmExtractBandRuns
  rw [tmStreamBit_timeOf]
  dsimp only
  omega

/-- Space bound for `tmExtractBandRuns M` directly in terms of `bandExtractSpaceMax`. -/
lemma tmExtractBandRuns_spaceOf_le (M : MulOracle) (lo hi X X' : ℕ) (P : List ℕ) :
    let L := (natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1
    (tmExtractBandRuns M).spaceOf ((lo, hi), (X, (X', P))) ≤
      bandExtractSpaceMax M lo hi X X' P + 100 * L + 20 * gapStreamBits P +
        20 * runsGapBits (extractBandRuns lo hi X X' P) + 100 := by
  intro L
  have hInL : (bandInEnc ((lo, hi), (X, (X', P)))).length ≤ 8 * L + 2 * gapStreamBits P + 10 := by
    dsimp only [bandInEnc]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only
    dsimp only [L]; omega
  have hOutL := listBitEnc_natListEnc_length_le (extractBandRuns lo hi X X' P)
  unfold tmExtractBandRuns
  rw [tmStreamBit_spaceOf]
  dsimp only
  omega

/-- Pure dyadic-band step function matching `dyadicBandStreamsAux` ON THE NOSE! -/
def dyadicStepFn (y : (ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) :
    (List (List ℕ) × ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ)))) ⊕ List (List ℕ) :=
  let lo := y.1.1
  let bCut := y.1.2
  let X := y.2.1
  let X' := y.2.2.1
  let P := y.2.2.2
  if lo = 0 ∨ bCut < lo then .inr []
  else
    let hi := min (2 * lo - 1) bCut
    let G_r := mergeGapRuns (extractBandRuns lo hi X X' P)
    let lo' := 2 * lo
    if bCut < lo' then .inr [G_r]
    else
      let P' := scanRangeGaps 0 (ceilDiv X' (lo' * lo')) P
      .inl ([G_r], ((lo', bCut), (X, (X', P'))))

/-- Closed-form time bound for `tmDyadicStep M` (preserving band extraction + tree merge + shrinking scan!). -/
noncomputable def dyadicStepTimeBound (M : MulOracle) (lo bCut X X' : ℕ) (P : List ℕ) : ℕ :=
  let L := (natEnc lo).length + (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
  if lo = 0 ∨ bCut < lo then 50000 * L + 10000 * (gapStreamBits P + 1)
  else
    let hi := min (2 * lo - 1) bCut
    let runs := extractBandRuns lo hi X X' P
    1000000000000000 * L ^ 2 +
      100000 * mulTimeBound M (2 * ((natEnc lo).length + 2)) +
      1000000000 * (gapStreamBits P + 1) +
      3000 * bandExtractTimeSum M lo hi X X' P +
      12000000 * (Nat.log 2 (runs.length + 1) + 2) * (runsGapBits runs + 1)

/-- Closed-form working-space bound for `tmDyadicStep M`. -/
noncomputable def dyadicStepSpaceBound (M : MulOracle) (lo bCut X X' : ℕ) (P : List ℕ) : ℕ :=
  let L := (natEnc lo).length + (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
  if lo = 0 ∨ bCut < lo then 2000 * L + 500 * (gapStreamBits P + 1)
  else
    let hi := min (2 * lo - 1) bCut
    let runs := extractBandRuns lo hi X X' P
    2000000 * L +
      10 * mulSpaceBound M (2 * ((natEnc lo).length + 2)) +
      20000 * (gapStreamBits P + 1) +
      10 * bandExtractSpaceMax M lo hi X X' P +
      2000 * (runsGapBits runs + 1)

/-- Helper machine: extract & tree-merge a single dyadic band `[lo, min (2*lo-1) bCut]` into `[G_r]`. -/
private noncomputable def tmDyadicGrSing (M : MulOracle) :
    TM2Spec bandInEnc (listBitEnc natListEnc)
      (fun y => [mergeGapRuns (extractBandRuns y.1.1 (min (2 * y.1.1 - 1) y.1.2) y.2.1 y.2.2.1 y.2.2.2)]) := by
  let mLoHi : TM2Spec bandInEnc nat2Enc (fun y => y.1) := TM2Spec.fst _ _
  let mRest : TM2Spec bandInEnc (pairBitEnc natEnc (pairBitEnc natEnc natListEnc)) (fun y => y.2) := TM2Spec.snd _ _
  let mLo : TM2Spec bandInEnc natEnc (fun y => y.1.1) := TM2Spec.comp mLoHi (TM2Spec.fst _ _)
  let mBCut : TM2Spec bandInEnc natEnc (fun y => y.1.2) := TM2Spec.comp mLoHi (TM2Spec.snd _ _)
  let mLo' : TM2Spec bandInEnc natEnc (fun y => 2 * y.1.1) := TM2Spec.comp mLo tmNatShiftL1
  let mHi : TM2Spec bandInEnc natEnc (fun y => min (2 * y.1.1 - 1) y.1.2) :=
    TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mLo' (TM2Spec.const bandInEnc natEnc 1)) tmNatSub) mBCut) tmMinNat
  let mRuns : TM2Spec bandInEnc (listBitEnc natListEnc)
      (fun y => extractBandRuns y.1.1 (min (2 * y.1.1 - 1) y.1.2) y.2.1 y.2.2.1 y.2.2.2) :=
    TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mLo mHi) mRest) (tmExtractBandRuns M)
  let mGr : TM2Spec bandInEnc natListEnc
      (fun y => mergeGapRuns (extractBandRuns y.1.1 (min (2 * y.1.1 - 1) y.1.2) y.2.1 y.2.2.1 y.2.2.2)) :=
    TM2Spec.comp mRuns tmMergeGapRuns
  let mGrSing : TM2Spec bandInEnc (listBitEnc natListEnc)
      (fun y => [mergeGapRuns (extractBandRuns y.1.1 (min (2 * y.1.1 - 1) y.1.2) y.2.1 y.2.2.1 y.2.2.2)]) :=
    TM2Spec.comp (TM2Spec.pair mGr (tmListNil bandInEnc natListEnc)) (tmListCons natListEnc)
  refine mGrSing.weaken (fun _ => rfl)
    (fun y =>
      let L := (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length + (natEnc y.2.2.1).length + 1
      let hi := min (2 * y.1.1 - 1) y.1.2
      let runs := extractBandRuns y.1.1 hi y.2.1 y.2.2.1 y.2.2.2
      45 * bandExtractTimeSum M y.1.1 hi y.2.1 y.2.2.1 y.2.2.2 +
        170000 * ((Nat.log 2 (runs.length + 1) + 2) * (runsGapBits runs + 1)) +
        3000000 * L + 700000 * (gapStreamBits y.2.2.2 + 1))
    (fun y =>
      let L := (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length + (natEnc y.2.2.1).length + 1
      let hi := min (2 * y.1.1 - 1) y.1.2
      let runs := extractBandRuns y.1.1 hi y.2.1 y.2.2.1 y.2.2.2
      bandExtractSpaceMax M y.1.1 hi y.2.1 y.2.2.1 y.2.2.2 +
        4000 * L + 1200 * (gapStreamBits y.2.2.2 + 1) + 600 * (runsGapBits runs + 1))
    (fun ⟨⟨lo, bCut⟩, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
    (fun ⟨⟨lo, bCut⟩, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
  · set L := (natEnc lo).length + (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set hi := min (2 * lo - 1) bCut
    set runs := extractBandRuns lo hi X X' P
    set Rg := runsGapBits runs
    set Et := bandExtractTimeSum M lo hi X X' P
    set Mg := (Nat.log 2 (runs.length + 1) + 2) * (Rg + 1)
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hloL : (natEnc lo).length ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hLoHiL : (nat2Enc (lo, bCut)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P)).length ≤ 2 * L + 2 * G + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hRestL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (bandInEnc ((lo, bCut), (X, (X', P)))).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [bandInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hRg_le_Mg : Rg + 1 ≤ Mg := by
      dsimp only [Mg]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hLo'LenL : (natEnc (2 * lo)).length ≤ L + 1 := by
      have h1 := natEnc_length_mul_le 2 lo
      have h2 : (natEnc 2).length = 2 := rfl
      rw [h2] at h1; dsimp only [L] at *; omega
    have hLo'SubLen : (natEnc (2 * lo - 1)).length ≤ L + 1 :=
      le_trans (natEnc_length_sub_le (2 * lo) 1) hLo'LenL
    have hHiLen : (natEnc hi).length ≤ (natEnc bCut).length := natEnc_length_mono (min_le_right _ _)
    have hRunsEncL : (listBitEnc natListEnc runs).length ≤ 4 * Rg := listBitEnc_natListEnc_length_le runs
    have hGrBits : gapStreamBits (mergeGapRuns runs) ≤ Rg := gapStreamBits_mergeGapRuns_le runs
    have hGrEncL : (natListEnc (mergeGapRuns runs)).length ≤ 2 * Rg := by rw [natListEnc_length_eq]; omega
    have hGrSingL : (listBitEnc natListEnc [mergeGapRuns runs]).length ≤ 4 * Rg + 2 := by
      simp [listBitEnc, doubleBits_length]; omega
    have hLoHi : mLoHi.timeOf ((lo, bCut), (X, (X', P))) ≤ 24 * L + 8 * G + 40 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hRest : mRest.timeOf ((lo, bCut), (X, (X', P))) ≤ 28 * L + 12 * G + 40 := by
      dsimp only [mRest]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hLo : mLo.timeOf ((lo, bCut), (X, (X', P))) ≤ 150 * L + 40 * G + 250 := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf (lo, bCut) ≤ 6 * L + 10 := by rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hf) ?_; dsimp only; omega
    have hBCut : mBCut.timeOf ((lo, bCut), (X, (X', P))) ≤ 150 * L + 40 * G + 250 := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf (lo, bCut) ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hs) ?_; dsimp only; omega
    have hLo' : mLo'.timeOf ((lo, bCut), (X, (X', P))) ≤ 500 * L + 120 * G + 800 := by
      have hs : tmNatShiftL1.timeOf lo ≤ 4 * L + 10 := by have := tmNatShiftL1_timeOf_le lo; omega
      refine le_trans (ae_comp_time mLo tmNatShiftL1 ((lo, bCut), (X, (X', P))) hLo hs) ?_; dsimp only; omega
    have hHi : mHi.timeOf ((lo, bCut), (X, (X', P))) ≤ 12000 * L + 3000 * G + 18000 := by
      have hc1 : (TM2Spec.const bandInEnc natEnc 1).timeOf ((lo, bCut), (X, (X', P))) ≤ 16 * L + 4 * G + 30 := by
        rw [tm2Spec_const_timeOf]; omega
      have hp1 := ae_pair_time mLo' _ ((lo, bCut), (X, (X', P))) hLo' hc1
      have hsub : tmNatSub.timeOf (2 * lo, 1) ≤ 20 * L + 50 := by
        have := tmNatSub_timeOf_le (2 * lo, 1); dsimp only at this; rw [natEnc_length_one] at this; omega
      have hsubM : (TM2Spec.comp (TM2Spec.pair mLo' (TM2Spec.const bandInEnc natEnc 1)) tmNatSub).timeOf ((lo, bCut), (X, (X', P))) ≤
          2500 * L + 600 * G + 4000 := by
        refine le_trans (ae_comp_time _ tmNatSub ((lo, bCut), (X, (X', P))) hp1 hsub) ?_
        simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]; omega
      have hp2 := ae_pair_time _ mBCut ((lo, bCut), (X, (X', P))) hsubM hBCut
      have hmn : tmMinNat.timeOf (2 * lo - 1, bCut) ≤ 100 * L + 120 := by
        have := tmMinNat_timeOf_le (2 * lo - 1, bCut); dsimp only at this; omega
      refine le_trans (ae_comp_time _ tmMinNat ((lo, bCut), (X, (X', P))) hp2 hmn) ?_
      simp only [nat2Enc, pairBitEnc_length]; dsimp only [hi] at hHiLen; omega
    have hRuns : mRuns.timeOf ((lo, bCut), (X, (X', P))) ≤
        4 * Et + 300000 * L + 60000 * (G + 1) + 200 * Rg := by
      have hp1 := ae_pair_time mLo mHi ((lo, bCut), (X, (X', P))) hLo hHi
      have hp2 := ae_pair_time _ mRest ((lo, bCut), (X, (X', P))) hp1 hRest
      have hebr : (tmExtractBandRuns M).timeOf ((lo, hi), (X, (X', P))) ≤
          Et + 100 * L + 20 * G + 20 * Rg + 100 := by
        have h1 := tmExtractBandRuns_timeOf_le M lo hi X X' P
        dsimp only at h1; dsimp only [L, Et, Rg, runs, G] at h1 ⊢; omega
      refine le_trans (ae_comp_time _ (tmExtractBandRuns M) ((lo, bCut), (X, (X', P))) hp2 hebr) ?_
      simp only [nat2Enc, pairBitEnc_length]; dsimp only [hi, runs, Rg] at hHiLen hRunsEncL ⊢
      linarith only [hPL, hloL, hbL, hXL, hX'L, hHiLen, hRunsEncL, hL1]
    have hGr : mGr.timeOf ((lo, bCut), (X, (X', P))) ≤
        10 * Et + 40000 * Mg + 700000 * L + 150000 * (G + 1) := by
      have hmg : tmMergeGapRuns.timeOf runs ≤ 16600 * Mg := by
        dsimp only [Mg]; rw [← mul_assoc]; exact tmMergeGapRuns_timeOf_le runs
      refine le_trans (ae_comp_time mRuns tmMergeGapRuns ((lo, bCut), (X, (X', P))) hRuns hmg) ?_
      dsimp only [hi, runs, Rg] at hRunsEncL hGrEncL hRg_le_Mg ⊢
      linarith only [hInL, hRunsEncL, hGrEncL, hRg_le_Mg, hL1]
    have hnil : (tmListNil bandInEnc natListEnc).timeOf ((lo, bCut), (X, (X', P))) ≤ 16 * L + 4 * G + 26 := by
      have := tmListNil_timeOf_le bandInEnc natListEnc ((lo, bCut), (X, (X', P))); omega
    have hp := ae_pair_time mGr _ ((lo, bCut), (X, (X', P))) hGr hnil
    have hcs := tmListCons_timeOf_le natListEnc (mergeGapRuns runs, ([] : List (List ℕ)))
    have hnilL : (listBitEnc natListEnc ([] : List (List ℕ))).length = 0 := rfl
    refine le_trans (ae_comp_time _ (tmListCons natListEnc) ((lo, bCut), (X, (X', P))) hp hcs) ?_
    simp only [nat2Enc, pairBitEnc_length, hnilL] at hcs ⊢
    dsimp only [hi, runs, Rg, G, Et, Mg] at hGrEncL hGrSingL hRg_le_Mg hPL ⊢
    linarith only [hPL, hloL, hbL, hXL, hX'L, hGrEncL, hGrSingL, hRg_le_Mg, hL1]
  · set L := (natEnc lo).length + (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set hi := min (2 * lo - 1) bCut
    set runs := extractBandRuns lo hi X X' P
    set Rg := runsGapBits runs
    set Es := bandExtractSpaceMax M lo hi X X' P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hloL : (natEnc lo).length ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hLoHiL : (nat2Enc (lo, bCut)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P)).length ≤ 2 * L + 2 * G + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hRestL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (bandInEnc ((lo, bCut), (X, (X', P)))).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [bandInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLo'LenL : (natEnc (2 * lo)).length ≤ L + 1 := by
      have h1 := natEnc_length_mul_le 2 lo
      have h2 : (natEnc 2).length = 2 := rfl
      rw [h2] at h1; dsimp only [L] at *; omega
    have hLo'SubLen : (natEnc (2 * lo - 1)).length ≤ L + 1 :=
      le_trans (natEnc_length_sub_le (2 * lo) 1) hLo'LenL
    have hHiLen : (natEnc hi).length ≤ (natEnc bCut).length := natEnc_length_mono (min_le_right _ _)
    have hRunsEncL : (listBitEnc natListEnc runs).length ≤ 4 * Rg := listBitEnc_natListEnc_length_le runs
    have hGrBits : gapStreamBits (mergeGapRuns runs) ≤ Rg := gapStreamBits_mergeGapRuns_le runs
    have hGrEncL : (natListEnc (mergeGapRuns runs)).length ≤ 2 * Rg := by rw [natListEnc_length_eq]; omega
    have hGrSingL : (listBitEnc natListEnc [mergeGapRuns runs]).length ≤ 4 * Rg + 2 := by
      simp [listBitEnc, doubleBits_length]; omega
    have hLoHi : mLoHi.spaceOf ((lo, bCut), (X, (X', P))) ≤ 20 * L + 6 * G + 30 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hRest : mRest.spaceOf ((lo, bCut), (X, (X', P))) ≤ 22 * L + 8 * G + 30 := by
      dsimp only [mRest]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hLo : mLo.spaceOf ((lo, bCut), (X, (X', P))) ≤ 100 * L + 30 * G + 120 := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf (lo, bCut) ≤ 6 * L + 5 := by rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hf) ?_; dsimp only; omega
    have hBCut : mBCut.spaceOf ((lo, bCut), (X, (X', P))) ≤ 100 * L + 30 * G + 120 := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf (lo, bCut) ≤ 6 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hs) ?_; dsimp only; omega
    have hLo' : mLo'.spaceOf ((lo, bCut), (X, (X', P))) ≤ 150 * L + 40 * G + 180 := by
      have hs : tmNatShiftL1.spaceOf lo ≤ 3 * L + 2 := by have := tmNatShiftL1_spaceOf_le lo; omega
      refine le_trans (ae_comp_space mLo tmNatShiftL1 ((lo, bCut), (X, (X', P))) hLo hs) ?_; dsimp only; omega
    have hHi : mHi.spaceOf ((lo, bCut), (X, (X', P))) ≤ 600 * L + 160 * G + 700 := by
      have hc1 : (TM2Spec.const bandInEnc natEnc 1).spaceOf ((lo, bCut), (X, (X', P))) ≤ 8 * L + 2 * G + 15 := by
        rw [tm2Spec_const_spaceOf, natEnc_length_one]; omega
      have hp1 := ae_pair_space mLo' _ ((lo, bCut), (X, (X', P))) hLo' hc1
      have hsub : tmNatSub.spaceOf (2 * lo, 1) ≤ 15 * L + 50 := by
        have := tmNatSub_spaceOf_le (2 * lo, 1); dsimp only at this; rw [natEnc_length_one] at this; omega
      have hsubM : (TM2Spec.comp (TM2Spec.pair mLo' (TM2Spec.const bandInEnc natEnc 1)) tmNatSub).spaceOf ((lo, bCut), (X, (X', P))) ≤
          300 * L + 80 * G + 350 := by
        refine le_trans (ae_comp_space _ tmNatSub ((lo, bCut), (X, (X', P))) hp1 hsub) ?_
        simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]; omega
      have hp2 := ae_pair_space _ mBCut ((lo, bCut), (X, (X', P))) hsubM hBCut
      have hmn : tmMinNat.spaceOf (2 * lo - 1, bCut) ≤ 60 * L + 60 := by
        have := tmMinNat_spaceOf_le (2 * lo - 1, bCut); dsimp only at this; omega
      refine le_trans (ae_comp_space _ tmMinNat ((lo, bCut), (X, (X', P))) hp2 hmn) ?_
      simp only [nat2Enc, pairBitEnc_length]; dsimp only [hi] at hHiLen; omega
    have hRuns : mRuns.spaceOf ((lo, bCut), (X, (X', P))) ≤
        Es + 2500 * L + 600 * (G + 1) + 60 * (Rg + 1) := by
      have hp1 := ae_pair_space mLo mHi ((lo, bCut), (X, (X', P))) hLo hHi
      have hp2 := ae_pair_space _ mRest ((lo, bCut), (X, (X', P))) hp1 hRest
      have hebr : (tmExtractBandRuns M).spaceOf ((lo, hi), (X, (X', P))) ≤
          Es + 100 * L + 20 * G + 20 * Rg + 100 := by
        have h1 := tmExtractBandRuns_spaceOf_le M lo hi X X' P
        dsimp only at h1; dsimp only [L, Es, Rg, runs, G] at h1 ⊢; omega
      refine le_trans (ae_comp_space _ (tmExtractBandRuns M) ((lo, bCut), (X, (X', P))) hp2 hebr) ?_
      simp only [nat2Enc, pairBitEnc_length]; dsimp only [hi, runs, Rg] at hHiLen hRunsEncL ⊢
      linarith only [hPL, hloL, hbL, hXL, hX'L, hHiLen, hRunsEncL, hL1]
    have hGr : mGr.spaceOf ((lo, bCut), (X, (X', P))) ≤
        Es + 3000 * L + 800 * (G + 1) + 400 * (Rg + 1) := by
      have hmg : tmMergeGapRuns.spaceOf runs ≤ 280 * (Rg + 1) := tmMergeGapRuns_spaceOf_le runs
      refine le_trans (ae_comp_space mRuns tmMergeGapRuns ((lo, bCut), (X, (X', P))) hRuns hmg) ?_
      dsimp only [hi, runs, Rg] at hRunsEncL hGrEncL ⊢
      linarith only [hInL, hRunsEncL, hGrEncL, hL1]
    have hnil : (tmListNil bandInEnc natListEnc).spaceOf ((lo, bCut), (X, (X', P))) ≤ 8 * L + 2 * G + 15 := by
      have := tmListNil_spaceOf_le bandInEnc natListEnc ((lo, bCut), (X, (X', P))); omega
    have hp := ae_pair_space mGr _ ((lo, bCut), (X, (X', P))) hGr hnil
    have hcs := tmListCons_spaceOf_le natListEnc (mergeGapRuns runs, ([] : List (List ℕ)))
    have hnilL : (listBitEnc natListEnc ([] : List (List ℕ))).length = 0 := rfl
    refine le_trans (ae_comp_space _ (tmListCons natListEnc) ((lo, bCut), (X, (X', P))) hp hcs) ?_
    simp only [nat2Enc, pairBitEnc_length, hnilL] at hcs ⊢
    dsimp only [hi, runs, Rg, G, Es] at hGrEncL hGrSingL hPL ⊢
    linarith only [hPL, hloL, hbL, hXL, hX'L, hGrEncL, hGrSingL, hL1]

/-- Helper machine: advance dyadic state `(lo, bCut, X, X', P) ↦ (2*lo, bCut, X, X', scanRangeGaps 0 ⌈X'/(4*lo²)⌉ P)`. -/
private noncomputable def tmDyadicNextState (M : MulOracle) :
    TM2Spec bandInEnc bandInEnc
      (fun y => ((2 * y.1.1, y.1.2), (y.2.1, (y.2.2.1, scanRangeGaps 0 (ceilDiv y.2.2.1 ((2 * y.1.1) * (2 * y.1.1))) y.2.2.2)))) := by
  let mLoHi : TM2Spec bandInEnc nat2Enc (fun y => y.1) := TM2Spec.fst _ _
  let mRest : TM2Spec bandInEnc (pairBitEnc natEnc (pairBitEnc natEnc natListEnc)) (fun y => y.2) := TM2Spec.snd _ _
  let mLo : TM2Spec bandInEnc natEnc (fun y => y.1.1) := TM2Spec.comp mLoHi (TM2Spec.fst _ _)
  let mBCut : TM2Spec bandInEnc natEnc (fun y => y.1.2) := TM2Spec.comp mLoHi (TM2Spec.snd _ _)
  let mX : TM2Spec bandInEnc natEnc (fun y => y.2.1) := TM2Spec.comp mRest (TM2Spec.fst _ _)
  let mX'P : TM2Spec bandInEnc (pairBitEnc natEnc natListEnc) (fun y => y.2.2) := TM2Spec.comp mRest (TM2Spec.snd _ _)
  let mX' : TM2Spec bandInEnc natEnc (fun y => y.2.2.1) := TM2Spec.comp mX'P (TM2Spec.fst _ _)
  let mP : TM2Spec bandInEnc natListEnc (fun y => y.2.2.2) := TM2Spec.comp mX'P (TM2Spec.snd _ _)
  let mLo' : TM2Spec bandInEnc natEnc (fun y => 2 * y.1.1) := TM2Spec.comp mLo tmNatShiftL1
  let mLo'Sq : TM2Spec bandInEnc natEnc (fun y => (2 * y.1.1) * (2 * y.1.1)) :=
    TM2Spec.comp (TM2Spec.pair mLo' mLo') (tmNatMul M)
  let mLim : TM2Spec bandInEnc natEnc (fun y => ceilDiv y.2.2.1 ((2 * y.1.1) * (2 * y.1.1))) :=
    TM2Spec.comp (TM2Spec.pair mX' mLo'Sq) tmCeilDiv
  let mP' : TM2Spec bandInEnc natListEnc (fun y => scanRangeGaps 0 (ceilDiv y.2.2.1 ((2 * y.1.1) * (2 * y.1.1))) y.2.2.2) :=
    TM2Spec.comp (TM2Spec.pair (TM2Spec.const bandInEnc natEnc 0) (TM2Spec.pair mLim mP)) tmScanRangeGaps
  let mNextState : TM2Spec bandInEnc bandInEnc
      (fun y => ((2 * y.1.1, y.1.2), (y.2.1, (y.2.2.1, scanRangeGaps 0 (ceilDiv y.2.2.1 ((2 * y.1.1) * (2 * y.1.1))) y.2.2.2)))) :=
    TM2Spec.pair (TM2Spec.pair mLo' mBCut) (TM2Spec.pair mX (TM2Spec.pair mX' mP'))
  refine mNextState.weaken (fun _ => rfl)
    (fun y =>
      let L := (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length + (natEnc y.2.2.1).length + 1
      20000000000000 * L ^ 2 + 2000 * mulTimeBound M (2 * ((natEnc y.1.1).length + 2)) + 20000000 * (gapStreamBits y.2.2.2 + 1))
    (fun y =>
      let L := (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length + (natEnc y.2.2.1).length + 1
      800000 * L + mulSpaceBound M (2 * ((natEnc y.1.1).length + 2)) + 5000 * (gapStreamBits y.2.2.2 + 1))
    (fun ⟨⟨lo, bCut⟩, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
    (fun ⟨⟨lo, bCut⟩, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
  · set L := (natEnc lo).length + (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set W2 := 2 * ((natEnc lo).length + 2)
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hloL : (natEnc lo).length ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hLoHiL : (nat2Enc (lo, bCut)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P)).length ≤ 2 * L + 2 * G + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hRestL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (bandInEnc ((lo, bCut), (X, (X', P)))).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [bandInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLo'Len : (natEnc (2 * lo)).length ≤ (natEnc lo).length + 2 := by
      have h1 := natEnc_length_mul_le 2 lo
      have h2 : (natEnc 2).length = 2 := rfl
      rw [h2] at h1; omega
    have hLo'LenL : (natEnc (2 * lo)).length ≤ L + 1 := by dsimp only [L] at *; omega
    have hLo'SqLen : (natEnc ((2 * lo) * (2 * lo))).length ≤ 2 * (L + 1) := by
      have := natEnc_length_mul_le (2 * lo) (2 * lo); omega
    have hLimLen : (natEnc (ceilDiv X' ((2 * lo) * (2 * lo)))).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X' _)) hX'L
    have hP'Bits : gapStreamBits (scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P) ≤ G + 1 :=
      gapStreamBits_scanRangeGaps_le _ _ P
    have hLoHi : mLoHi.timeOf ((lo, bCut), (X, (X', P))) ≤ 24 * L + 8 * G + 40 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hRest : mRest.timeOf ((lo, bCut), (X, (X', P))) ≤ 28 * L + 12 * G + 40 := by
      dsimp only [mRest]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hLo : mLo.timeOf ((lo, bCut), (X, (X', P))) ≤ 150 * L + 40 * G + 250 := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf (lo, bCut) ≤ 6 * L + 10 := by rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hf) ?_; dsimp only; omega
    have hBCut : mBCut.timeOf ((lo, bCut), (X, (X', P))) ≤ 150 * L + 40 * G + 250 := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf (lo, bCut) ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hs) ?_; dsimp only; omega
    have hX : mX.timeOf ((lo, bCut), (X, (X', P))) ≤ 250 * L + 120 * G + 300 := by
      have hf : (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)).timeOf (X, (X', P)) ≤ 12 * L + 6 * G + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mRest _ ((lo, bCut), (X, (X', P))) hRest hf) ?_; dsimp only; omega
    have hX'P : mX'P.timeOf ((lo, bCut), (X, (X', P))) ≤ 250 * L + 120 * G + 300 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)).timeOf (X, (X', P)) ≤ 14 * L + 8 * G + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mRest _ ((lo, bCut), (X, (X', P))) hRest hs) ?_; dsimp only; omega
    have hX' : mX'.timeOf ((lo, bCut), (X, (X', P))) ≤ 600 * L + 300 * G + 700 := by
      have hf : (TM2Spec.fst natEnc natListEnc).timeOf (X', P) ≤ 8 * L + 6 * G + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mX'P _ ((lo, bCut), (X, (X', P))) hX'P hf) ?_; dsimp only; omega
    have hP : mP.timeOf ((lo, bCut), (X, (X', P))) ≤ 600 * L + 300 * G + 700 := by
      have hs : (TM2Spec.snd natEnc natListEnc).timeOf (X', P) ≤ 8 * L + 8 * G + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mX'P _ ((lo, bCut), (X, (X', P))) hX'P hs) ?_; dsimp only; omega
    have hLo' : mLo'.timeOf ((lo, bCut), (X, (X', P))) ≤ 500 * L + 120 * G + 800 := by
      have hs : tmNatShiftL1.timeOf lo ≤ 4 * L + 10 := by have := tmNatShiftL1_timeOf_le lo; omega
      refine le_trans (ae_comp_time mLo tmNatShiftL1 ((lo, bCut), (X, (X', P))) hLo hs) ?_; dsimp only; omega
    have hLo'Sq : mLo'Sq.timeOf ((lo, bCut), (X, (X', P))) ≤
        4 * mulTimeBound M W2 + 5000 * L + 1200 * G + 8000 := by
      have hp := ae_pair_time mLo' mLo' ((lo, bCut), (X, (X', P))) hLo' hLo'
      have hm : (tmNatMul M).timeOf (2 * lo, 2 * lo) ≤ 2 * mulTimeBound M W2 + 128 * L + 200 := by
        have h1 := tmNatMul_timeOf_le M (2 * lo, 2 * lo); dsimp only at h1
        have h2 := le_mulTimeBound M (show (natEnc (2 * lo)).length + (natEnc (2 * lo)).length ≤ W2 by dsimp only [W2]; omega)
        omega
      refine le_trans (ae_comp_time _ (tmNatMul M) ((lo, bCut), (X, (X', P))) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length]; omega
    have hLim : mLim.timeOf ((lo, bCut), (X, (X', P))) ≤
        200000000000 * L ^ 2 + 20 * mulTimeBound M W2 + 10000 * G := by
      have hp := ae_pair_time mX' mLo'Sq ((lo, bCut), (X, (X', P))) hX' hLo'Sq
      have hd : tmCeilDiv.timeOf (X', (2 * lo) * (2 * lo)) ≤ 78000000000 * L ^ 2 + 3000000000 := by
        have h1 := tmCeilDiv_timeOf_le (X', (2 * lo) * (2 * lo)); dsimp only at h1
        have h2 : ((natEnc X').length + (natEnc ((2 * lo) * (2 * lo))).length + 1) ^ 2 ≤ (5 * L) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have h3 : (5 * L) ^ 2 = 25 * L ^ 2 := by ring
        linarith only [h1, h2, h3, hL1, hLsq]
      refine le_trans (ae_comp_time _ tmCeilDiv ((lo, bCut), (X, (X', P))) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hPL, hloL, hbL, hXL, hX'L, hLo'SqLen, hLimLen, hL1, hLsq]
    have hP' : mP'.timeOf ((lo, bCut), (X, (X', P))) ≤
        2000000000000 * L ^ 2 + 200 * mulTimeBound M W2 + 2000000 * (G + 1) := by
      have hc0 : (TM2Spec.const bandInEnc natEnc 0).timeOf ((lo, bCut), (X, (X', P))) ≤ 16 * L + 4 * G + 30 := by
        rw [tm2Spec_const_timeOf]; omega
      have hp2 := ae_pair_time mLim mP ((lo, bCut), (X, (X', P))) hLim hP
      have hp1 := ae_pair_time _ _ ((lo, bCut), (X, (X', P))) hc0 hp2
      have hsr : tmScanRangeGaps.timeOf (0, (ceilDiv X' ((2 * lo) * (2 * lo)), P)) ≤
          460000 * (L + G + 1) := by
        have h1 := tmScanRangeGaps_timeOf_le 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P
        simp only [← natEnc_eq_scNatEnc, natEnc_length_zero] at h1; omega
      refine le_trans (ae_comp_time _ tmScanRangeGaps ((lo, bCut), (X, (X', P))) hp1 hsr) ?_
      simp only [nat2Enc, pairBitEnc_length, natListEnc_length_eq, natEnc_length_zero]; dsimp only [G] at hP'Bits ⊢
      linarith only [hloL, hbL, hXL, hX'L, hLimLen, hP'Bits, hL1, hLsq]
    have hpLoB := ae_pair_time mLo' mBCut ((lo, bCut), (X, (X', P))) hLo' hBCut
    have hpX'P' := ae_pair_time mX' mP' ((lo, bCut), (X, (X', P))) hX' hP'
    have hpRest' := ae_pair_time mX _ ((lo, bCut), (X, (X', P))) hX hpX'P'
    refine le_trans (ae_pair_time _ _ ((lo, bCut), (X, (X', P))) hpLoB hpRest') ?_
    simp only [nat2Enc, pairBitEnc_length, natListEnc_length_eq]; dsimp only [G, W2] at hP'Bits ⊢
    linarith only [hloL, hbL, hXL, hX'L, hLo'LenL, hP'Bits, hL1, hLsq]
  · set L := (natEnc lo).length + (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set W2 := 2 * ((natEnc lo).length + 2)
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hloL : (natEnc lo).length ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hLoHiL : (nat2Enc (lo, bCut)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P)).length ≤ 2 * L + 2 * G + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hRestL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (bandInEnc ((lo, bCut), (X, (X', P)))).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [bandInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLo'Len : (natEnc (2 * lo)).length ≤ (natEnc lo).length + 2 := by
      have h1 := natEnc_length_mul_le 2 lo
      have h2 : (natEnc 2).length = 2 := rfl
      rw [h2] at h1; omega
    have hLo'LenL : (natEnc (2 * lo)).length ≤ L + 1 := by dsimp only [L] at *; omega
    have hLo'SqLen : (natEnc ((2 * lo) * (2 * lo))).length ≤ 2 * (L + 1) := by
      have := natEnc_length_mul_le (2 * lo) (2 * lo); omega
    have hLimLen : (natEnc (ceilDiv X' ((2 * lo) * (2 * lo)))).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X' _)) hX'L
    have hP'Bits : gapStreamBits (scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P) ≤ G + 1 :=
      gapStreamBits_scanRangeGaps_le _ _ P
    have hLoHi : mLoHi.spaceOf ((lo, bCut), (X, (X', P))) ≤ 20 * L + 6 * G + 30 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hRest : mRest.spaceOf ((lo, bCut), (X, (X', P))) ≤ 22 * L + 8 * G + 30 := by
      dsimp only [mRest]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hLo : mLo.spaceOf ((lo, bCut), (X, (X', P))) ≤ 100 * L + 30 * G + 120 := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf (lo, bCut) ≤ 6 * L + 5 := by rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hf) ?_; dsimp only; omega
    have hBCut : mBCut.spaceOf ((lo, bCut), (X, (X', P))) ≤ 100 * L + 30 * G + 120 := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf (lo, bCut) ≤ 6 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hs) ?_; dsimp only; omega
    have hX : mX.spaceOf ((lo, bCut), (X, (X', P))) ≤ 100 * L + 40 * G + 120 := by
      have hf : (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)).spaceOf (X, (X', P)) ≤ 10 * L + 4 * G + 10 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mRest _ ((lo, bCut), (X, (X', P))) hRest hf) ?_; dsimp only; omega
    have hX'P : mX'P.spaceOf ((lo, bCut), (X, (X', P))) ≤ 100 * L + 40 * G + 120 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)).spaceOf (X, (X', P)) ≤ 12 * L + 6 * G + 10 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mRest _ ((lo, bCut), (X, (X', P))) hRest hs) ?_; dsimp only; omega
    have hX' : mX'.spaceOf ((lo, bCut), (X, (X', P))) ≤ 180 * L + 80 * G + 200 := by
      have hf : (TM2Spec.fst natEnc natListEnc).spaceOf (X', P) ≤ 6 * L + 4 * G + 10 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mX'P _ ((lo, bCut), (X, (X', P))) hX'P hf) ?_; dsimp only; omega
    have hP : mP.spaceOf ((lo, bCut), (X, (X', P))) ≤ 180 * L + 80 * G + 200 := by
      have hs : (TM2Spec.snd natEnc natListEnc).spaceOf (X', P) ≤ 6 * L + 6 * G + 10 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mX'P _ ((lo, bCut), (X, (X', P))) hX'P hs) ?_; dsimp only; omega
    have hLo' : mLo'.spaceOf ((lo, bCut), (X, (X', P))) ≤ 150 * L + 40 * G + 180 := by
      have hs : tmNatShiftL1.spaceOf lo ≤ 3 * L + 2 := by have := tmNatShiftL1_spaceOf_le lo; omega
      refine le_trans (ae_comp_space mLo tmNatShiftL1 ((lo, bCut), (X, (X', P))) hLo hs) ?_; dsimp only; omega
    have hLo'Sq : mLo'Sq.spaceOf ((lo, bCut), (X, (X', P))) ≤
        mulSpaceBound M W2 + 400 * L + 120 * G + 500 := by
      have hp := ae_pair_space mLo' mLo' ((lo, bCut), (X, (X', P))) hLo' hLo'
      have hm : (tmNatMul M).spaceOf (2 * lo, 2 * lo) ≤ mulSpaceBound M W2 := by
        have h1 := tmNatMul_spaceOf_le M (2 * lo, 2 * lo); dsimp only at h1
        have h2 := Nat.mul_le_mul_right (maxPushCount M.tm)
          (le_mulTimeBound M (show (natEnc (2 * lo)).length + (natEnc (2 * lo)).length ≤ W2 by dsimp only [W2]; omega))
        unfold mulSpaceBound; omega
      refine le_trans (ae_comp_space _ (tmNatMul M) ((lo, bCut), (X, (X', P))) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length]; omega
    have hLim : mLim.spaceOf ((lo, bCut), (X, (X', P))) ≤
        600000 * L + mulSpaceBound M W2 + 500 * G := by
      have hp := ae_pair_space mX' mLo'Sq ((lo, bCut), (X, (X', P))) hX' hLo'Sq
      have hd : tmCeilDiv.spaceOf (X', (2 * lo) * (2 * lo)) ≤ 400000 * L + 80000 := by
        have h1 := tmCeilDiv_spaceOf_le (X', (2 * lo) * (2 * lo)); dsimp only at h1; omega
      refine le_trans (ae_comp_space _ tmCeilDiv ((lo, bCut), (X, (X', P))) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hPL, hloL, hbL, hXL, hX'L, hLo'SqLen, hLimLen, hL1]
    have hP' : mP'.spaceOf ((lo, bCut), (X, (X', P))) ≤
        700000 * L + mulSpaceBound M W2 + 4000 * (G + 1) := by
      have hc0 : (TM2Spec.const bandInEnc natEnc 0).spaceOf ((lo, bCut), (X, (X', P))) ≤ 8 * L + 2 * G + 15 := by
        rw [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
      have hp2 := ae_pair_space mLim mP ((lo, bCut), (X, (X', P))) hLim hP
      have hp1 := ae_pair_space _ _ ((lo, bCut), (X, (X', P))) hc0 hp2
      have hsr : tmScanRangeGaps.spaceOf (0, (ceilDiv X' ((2 * lo) * (2 * lo)), P)) ≤
          1400 * (L + G + 1) := by
        have h1 := tmScanRangeGaps_spaceOf_le 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P
        simp only [← natEnc_eq_scNatEnc, natEnc_length_zero] at h1; omega
      refine le_trans (ae_comp_space _ tmScanRangeGaps ((lo, bCut), (X, (X', P))) hp1 hsr) ?_
      simp only [nat2Enc, pairBitEnc_length, natListEnc_length_eq, natEnc_length_zero]; dsimp only [G] at hP'Bits ⊢
      linarith only [hloL, hbL, hXL, hX'L, hLimLen, hP'Bits, hL1]
    have hpLoB := ae_pair_space mLo' mBCut ((lo, bCut), (X, (X', P))) hLo' hBCut
    have hpX'P' := ae_pair_space mX' mP' ((lo, bCut), (X, (X', P))) hX' hP'
    have hpRest' := ae_pair_space mX _ ((lo, bCut), (X, (X', P))) hX hpX'P'
    refine le_trans (ae_pair_space _ _ ((lo, bCut), (X, (X', P))) hpLoB hpRest') ?_
    simp only [nat2Enc, pairBitEnc_length, natListEnc_length_eq]; dsimp only [G, W2] at hP'Bits ⊢
    linarith only [hloL, hbL, hXL, hX'L, hLo'LenL, hP'Bits, hL1]

private noncomputable def tmDyadicStep (M : MulOracle) :
    TM2Spec bandInEnc (sumBitEnc (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc)) dyadicStepFn := by
  let mLoHi : TM2Spec bandInEnc nat2Enc (fun y => y.1) := TM2Spec.fst _ _
  let mLo : TM2Spec bandInEnc natEnc (fun y => y.1.1) := TM2Spec.comp mLoHi (TM2Spec.fst _ _)
  let mBCut : TM2Spec bandInEnc natEnc (fun y => y.1.2) := TM2Spec.comp mLoHi (TM2Spec.snd _ _)
  let mLoZero : TM2Spec bandInEnc boolBitEnc (fun y => decide (y.1.1 = 0)) :=
    TM2Spec.comp (TM2Spec.pair mLo (TM2Spec.const bandInEnc natEnc 0)) tmNatEq
  let mLt : TM2Spec bandInEnc boolBitEnc (fun y => decide (y.1.2 < y.1.1)) :=
    TM2Spec.comp (TM2Spec.pair mBCut mLo) tmNatLt
  let mLo' : TM2Spec bandInEnc natEnc (fun y => 2 * y.1.1) := TM2Spec.comp mLo tmNatShiftL1
  let mDoneTest : TM2Spec bandInEnc boolBitEnc (fun y => decide (y.1.2 < 2 * y.1.1)) :=
    TM2Spec.comp (TM2Spec.pair mBCut mLo') tmNatLt
  let mGrSing := tmDyadicGrSing M
  let mNextState := tmDyadicNextState M
  let mInl := TM2Spec.comp (TM2Spec.pair mGrSing mNextState)
    (tmInl (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc))
  let mInrOne := TM2Spec.comp mGrSing
    (tmInr (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc))
  let mInrNil := TM2Spec.comp (tmListNil bandInEnc natListEnc)
    (tmInr (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc))
  let mBody := TM2Spec.cond mDoneTest mInrOne mInl
  let mFull := TM2Spec.cond mLoZero mInrNil (TM2Spec.cond mLt mInrNil mBody)
  refine mFull.weaken (fun y => by
      dsimp only [mFull, mLoZero, mLt, mBody, mDoneTest, mInrNil, mInrOne, mInl, mGrSing, mNextState, dyadicStepFn]
      by_cases h0 : y.1.1 = 0
      · simp [h0]
      · by_cases hlt : y.1.2 < y.1.1
        · simp [h0, hlt]
        · simp [h0, hlt])
    (fun y => dyadicStepTimeBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2)
    (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2)
    (fun ⟨⟨lo, bCut⟩, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
    (fun ⟨⟨lo, bCut⟩, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
  · dsimp only [dyadicStepTimeBound]
    set L := (natEnc lo).length + (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hloL : (natEnc lo).length ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hLoHiL : (nat2Enc (lo, bCut)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P)).length ≤ 2 * L + 2 * G + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hRestL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (bandInEnc ((lo, bCut), (X, (X', P)))).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [bandInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLoHi : mLoHi.timeOf ((lo, bCut), (X, (X', P))) ≤ 24 * L + 8 * G + 40 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hLo : mLo.timeOf ((lo, bCut), (X, (X', P))) ≤ 150 * L + 40 * G + 250 := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf (lo, bCut) ≤ 6 * L + 10 := by rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hf) ?_; dsimp only; omega
    have hBCut : mBCut.timeOf ((lo, bCut), (X, (X', P))) ≤ 150 * L + 40 * G + 250 := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf (lo, bCut) ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hs) ?_; dsimp only; omega
    have hLoZero : mLoZero.timeOf ((lo, bCut), (X, (X', P))) ≤ 1000 * L + 300 * G + 1500 := by
      have hc0 : (TM2Spec.const bandInEnc natEnc 0).timeOf ((lo, bCut), (X, (X', P))) ≤ 16 * L + 4 * G + 30 := by
        rw [tm2Spec_const_timeOf]; omega
      have hp := ae_pair_time mLo _ ((lo, bCut), (X, (X', P))) hLo hc0
      have he := tmNatEq_timeOf_le (lo, 0); dsimp only at he
      refine le_trans (ae_comp_time _ tmNatEq ((lo, bCut), (X, (X', P))) hp he) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton]; omega
    have hLt : mLt.timeOf ((lo, bCut), (X, (X', P))) ≤ 1600 * L + 500 * G + 2500 := by
      have hp := ae_pair_time mBCut mLo ((lo, bCut), (X, (X', P))) hBCut hLo
      have hlt' := tmNatLt_timeOf_le (bCut, lo); dsimp only at hlt'
      refine le_trans (ae_comp_time _ tmNatLt ((lo, bCut), (X, (X', P))) hp hlt') ?_
      simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
    have hInrNil : mInrNil.timeOf ((lo, bCut), (X, (X', P))) ≤ 100 * L + 30 * G + 160 := by
      have hnil : (tmListNil bandInEnc natListEnc).timeOf ((lo, bCut), (X, (X', P))) ≤ 16 * L + 4 * G + 26 := by
        have := tmListNil_timeOf_le bandInEnc natListEnc ((lo, bCut), (X, (X', P))); omega
      have hinr := tmInr_timeOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc) ([] : List (List ℕ))
      refine le_trans (ae_comp_time _ (tmInr _ _) ((lo, bCut), (X, (X', P))) hnil hinr) ?_
      simp only [sumBitEnc, listBitEnc, List.length_cons, List.length_nil] at hinr ⊢; omega
    by_cases hstop : lo = 0 ∨ bCut < lo
    · simp only [hstop, ↓reduceIte]
      rcases hstop with h0 | hlt
      · have hdec0 : decide (lo = 0) = true := decide_eq_true h0
        refine le_trans (ae_cond_time mLoZero mInrNil (TM2Spec.cond mLt mInrNil mBody) ((lo, bCut), (X, (X', P))) hLoZero
          (tBranch := 100 * L + 30 * G + 160) (by simp only [hdec0, ↓reduceIte]; exact hInrNil)) ?_
        simp only [hdec0, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
      · by_cases h0 : lo = 0
        · have hdec0 : decide (lo = 0) = true := decide_eq_true h0
          refine le_trans (ae_cond_time mLoZero mInrNil (TM2Spec.cond mLt mInrNil mBody) ((lo, bCut), (X, (X', P))) hLoZero
            (tBranch := 100 * L + 30 * G + 160) (by simp only [hdec0, ↓reduceIte]; exact hInrNil)) ?_
          simp only [hdec0, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
        · have hdec0 : decide (lo = 0) = false := decide_eq_false h0
          have hdeclt : decide (bCut < lo) = true := decide_eq_true hlt
          have hinner : (TM2Spec.cond mLt mInrNil mBody).timeOf ((lo, bCut), (X, (X', P))) ≤ 4000 * L + 1200 * G + 6000 := by
            refine le_trans (ae_cond_time mLt mInrNil mBody ((lo, bCut), (X, (X', P))) hLt
              (tBranch := 100 * L + 30 * G + 160) (by simp only [hdeclt, ↓reduceIte]; exact hInrNil)) ?_
            simp only [hdeclt, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
          refine le_trans (ae_cond_time mLoZero mInrNil (TM2Spec.cond mLt mInrNil mBody) ((lo, bCut), (X, (X', P))) hLoZero
            (tBranch := 4000 * L + 1200 * G + 6000) (by simp only [hdec0, Bool.false_eq_true, ↓reduceIte]; exact hinner)) ?_
          simp only [hdec0, hdeclt, Bool.false_eq_true, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
    · simp only [hstop, ↓reduceIte]
      have h0 : lo ≠ 0 := fun h => hstop (Or.inl h)
      have hlt : ¬ bCut < lo := fun h => hstop (Or.inr h)
      have hdec0 : decide (lo = 0) = false := decide_eq_false h0
      have hdeclt : decide (bCut < lo) = false := decide_eq_false hlt
      set hi := min (2 * lo - 1) bCut
      set runs := extractBandRuns lo hi X X' P
      set Rg := runsGapBits runs
      set Et := bandExtractTimeSum M lo hi X X' P
      set Mg := (Nat.log 2 (runs.length + 1) + 2) * (Rg + 1)
      set W2 := 2 * ((natEnc lo).length + 2)
      have hRg_le_Mg : Rg + 1 ≤ Mg := by dsimp only [Mg]; exact Nat.le_mul_of_pos_left _ (by omega)
      have hLo'LenL : (natEnc (2 * lo)).length ≤ L + 1 := by
        have h1 := natEnc_length_mul_le 2 lo
        have h2 : (natEnc 2).length = 2 := rfl
        rw [h2] at h1; dsimp only [L] at *; omega
      have hP'Bits : gapStreamBits (scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P) ≤ G + 1 :=
        gapStreamBits_scanRangeGaps_le _ _ P
      have hGrBits : gapStreamBits (mergeGapRuns runs) ≤ Rg := gapStreamBits_mergeGapRuns_le runs
      have hGrEncL : (natListEnc (mergeGapRuns runs)).length ≤ 2 * Rg := by rw [natListEnc_length_eq]; omega
      have hGrSingL : (listBitEnc natListEnc [mergeGapRuns runs]).length ≤ 4 * Rg + 2 := by
        simp [listBitEnc, doubleBits_length]; omega
      have hNextL : (bandInEnc ((2 * lo, bCut), (X, (X', scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P)))).length ≤
          10 * L + 2 * G + 20 := by
        dsimp only [bandInEnc]
        rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only; omega
      have hPairL : (pairBitEnc (listBitEnc natListEnc) bandInEnc
          ([mergeGapRuns runs], ((2 * lo, bCut), (X, (X', scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P))))).length ≤
          8 * Rg + 10 * L + 2 * G + 30 := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hLo' : mLo'.timeOf ((lo, bCut), (X, (X', P))) ≤ 500 * L + 120 * G + 800 := by
        have hs : tmNatShiftL1.timeOf lo ≤ 4 * L + 10 := by have := tmNatShiftL1_timeOf_le lo; omega
        refine le_trans (ae_comp_time mLo tmNatShiftL1 ((lo, bCut), (X, (X', P))) hLo hs) ?_; dsimp only; omega
      have hDoneTest : mDoneTest.timeOf ((lo, bCut), (X, (X', P))) ≤ 4000 * L + 1000 * G + 6000 := by
        have hp := ae_pair_time mBCut mLo' ((lo, bCut), (X, (X', P))) hBCut hLo'
        have hlt' : tmNatLt.timeOf (bCut, 2 * lo) ≤ 18 * L + 30 := by
          have := tmNatLt_timeOf_le (bCut, 2 * lo); dsimp only at this; omega
        refine le_trans (ae_comp_time _ tmNatLt ((lo, bCut), (X, (X', P))) hp hlt') ?_
        simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
      have hGrSing : mGrSing.timeOf ((lo, bCut), (X, (X', P))) ≤
          45 * Et + 170000 * Mg + 3000000 * L + 700000 * (G + 1) := le_rfl
      have hNextState : mNextState.timeOf ((lo, bCut), (X, (X', P))) ≤
          20000000000000 * L ^ 2 + 2000 * mulTimeBound M W2 + 20000000 * (G + 1) := le_rfl
      have hInl : mInl.timeOf ((lo, bCut), (X, (X', P))) ≤
          100000000000000 * L ^ 2 + 10000 * mulTimeBound M W2 + 100000000 * (G + 1) +
            200 * Et + 800000 * Mg := by
        have hp := ae_pair_time mGrSing mNextState ((lo, bCut), (X, (X', P))) hGrSing hNextState
        have hinl := tmInl_timeOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc)
          ([mergeGapRuns runs], ((2 * lo, bCut), (X, (X', scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P))))
        refine le_trans (ae_comp_time _ (tmInl _ _) ((lo, bCut), (X, (X', P))) hp hinl) ?_
        dsimp only [mGrSing, mNextState, tmDyadicGrSing, tmDyadicNextState, hi, runs, Rg] at hGrSingL hPairL hRg_le_Mg ⊢
        simp only [sumBitEnc, List.length_cons]
        linarith only [hInL, hGrSingL, hNextL, hPairL, hRg_le_Mg, hL1, hLsq]
      have hInrOne : mInrOne.timeOf ((lo, bCut), (X, (X', P))) ≤
          100 * Et + 400000 * Mg + 7000000 * L + 1600000 * (G + 1) := by
        have hinr := tmInr_timeOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc) [mergeGapRuns runs]
        refine le_trans (ae_comp_time mGrSing (tmInr _ _) ((lo, bCut), (X, (X', P))) hGrSing hinr) ?_
        dsimp only [mGrSing, tmDyadicGrSing, hi, runs, Rg] at hGrSingL hRg_le_Mg ⊢
        simp only [sumBitEnc, List.length_cons]
        linarith only [hInL, hGrSingL, hRg_le_Mg, hL1]
      have hBodyOutL : (sumBitEnc (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc)
          (if decide (bCut < 2 * lo) = true then .inr [mergeGapRuns runs]
           else .inl ([mergeGapRuns runs], ((2 * lo, bCut), (X, (X', scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P)))))).length ≤
          8 * Rg + 10 * L + 2 * G + 32 := by
        split_ifs
        · simp only [sumBitEnc, List.length_cons]; omega
        · simp only [sumBitEnc, List.length_cons]; omega
      have hBody : mBody.timeOf ((lo, bCut), (X, (X', P))) ≤
          220000000000000 * L ^ 2 + 22000 * mulTimeBound M W2 + 220000000 * (G + 1) +
            500 * Et + 2000000 * Mg := by
        refine le_trans (ae_cond_time mDoneTest mInrOne mInl ((lo, bCut), (X, (X', P))) hDoneTest
          (tBranch := 100000000000000 * L ^ 2 + 10000 * mulTimeBound M W2 + 100000000 * (G + 1) +
            200 * Et + 800000 * Mg)
          (by
            dsimp only; split_ifs
            · linarith only [hInrOne, hL1, hLsq]
            · exact hInl)) ?_
        dsimp only [mGrSing, mNextState, tmDyadicGrSing, tmDyadicNextState, hi, runs, Rg] at hBodyOutL hRg_le_Mg ⊢
        linarith only [hInL, hBodyOutL, hRg_le_Mg, hL1, hLsq]
      have hMid : (TM2Spec.cond mLt mInrNil mBody).timeOf ((lo, bCut), (X, (X', P))) ≤
          450000000000000 * L ^ 2 + 45000 * mulTimeBound M W2 + 450000000 * (G + 1) +
            1100 * Et + 4200000 * Mg := by
        refine le_trans (ae_cond_time mLt mInrNil mBody ((lo, bCut), (X, (X', P))) hLt
          (tBranch := 220000000000000 * L ^ 2 + 22000 * mulTimeBound M W2 + 220000000 * (G + 1) +
            500 * Et + 2000000 * Mg)
          (by simp only [hdeclt, Bool.false_eq_true, ↓reduceIte]; exact hBody)) ?_
        simp only [hdeclt, Bool.false_eq_true, ↓reduceIte]
        dsimp only [mGrSing, mNextState, tmDyadicGrSing, tmDyadicNextState, hi, runs, Rg] at hBodyOutL hRg_le_Mg ⊢
        linarith only [hInL, hBodyOutL, hRg_le_Mg, hL1, hLsq]
      refine le_trans (ae_cond_time mLoZero mInrNil (TM2Spec.cond mLt mInrNil mBody) ((lo, bCut), (X, (X', P))) hLoZero
        (tBranch := 450000000000000 * L ^ 2 + 45000 * mulTimeBound M W2 + 450000000 * (G + 1) +
          1100 * Et + 4200000 * Mg)
        (by simp only [hdec0, Bool.false_eq_true, ↓reduceIte]; exact hMid)) ?_
      simp only [hdec0, hdeclt, Bool.false_eq_true, ↓reduceIte]
      have h0m : 0 ≤ (Nat.log 2 (runs.length + 1) + 2) * (Rg + 1) := Nat.zero_le _
      dsimp only [mGrSing, mNextState, tmDyadicGrSing, tmDyadicNextState, G, hi, runs, Rg, Et, Mg, W2] at hInL hBodyOutL hRg_le_Mg h0m ⊢
      linarith only [hInL, hBodyOutL, hRg_le_Mg, hL1, hLsq, h0m]
  · dsimp only [dyadicStepSpaceBound]
    set L := (natEnc lo).length + (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hloL : (natEnc lo).length ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hLoHiL : (nat2Enc (lo, bCut)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P)).length ≤ 2 * L + 2 * G + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hRestL : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (bandInEnc ((lo, bCut), (X, (X', P)))).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [bandInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLoHi : mLoHi.spaceOf ((lo, bCut), (X, (X', P))) ≤ 20 * L + 6 * G + 30 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hLo : mLo.spaceOf ((lo, bCut), (X, (X', P))) ≤ 100 * L + 30 * G + 120 := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf (lo, bCut) ≤ 6 * L + 5 := by rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hf) ?_; dsimp only; omega
    have hBCut : mBCut.spaceOf ((lo, bCut), (X, (X', P))) ≤ 100 * L + 30 * G + 120 := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf (lo, bCut) ≤ 6 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((lo, bCut), (X, (X', P))) hLoHi hs) ?_; dsimp only; omega
    have hLoZero : mLoZero.spaceOf ((lo, bCut), (X, (X', P))) ≤ 200 * L + 60 * G + 250 := by
      have hc0 : (TM2Spec.const bandInEnc natEnc 0).spaceOf ((lo, bCut), (X, (X', P))) ≤ 8 * L + 2 * G + 15 := by
        rw [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
      have hp := ae_pair_space mLo _ ((lo, bCut), (X, (X', P))) hLo hc0
      have he := tmNatEq_spaceOf_le (lo, 0); dsimp only at he
      refine le_trans (ae_comp_space _ tmNatEq ((lo, bCut), (X, (X', P))) hp he) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton]; omega
    have hLt : mLt.spaceOf ((lo, bCut), (X, (X', P))) ≤ 300 * L + 90 * G + 350 := by
      have hp := ae_pair_space mBCut mLo ((lo, bCut), (X, (X', P))) hBCut hLo
      have hlt' := tmNatLt_spaceOf_le (bCut, lo); dsimp only at hlt'
      refine le_trans (ae_comp_space _ tmNatLt ((lo, bCut), (X, (X', P))) hp hlt') ?_
      simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
    have hInrNil : mInrNil.spaceOf ((lo, bCut), (X, (X', P))) ≤ 40 * L + 12 * G + 60 := by
      have hnil : (tmListNil bandInEnc natListEnc).spaceOf ((lo, bCut), (X, (X', P))) ≤ 8 * L + 2 * G + 15 := by
        have := tmListNil_spaceOf_le bandInEnc natListEnc ((lo, bCut), (X, (X', P))); omega
      have hinr := tmInr_spaceOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc) ([] : List (List ℕ))
      refine le_trans (ae_comp_space _ (tmInr _ _) ((lo, bCut), (X, (X', P))) hnil hinr) ?_
      simp only [sumBitEnc, listBitEnc, List.length_cons, List.length_nil] at hinr ⊢; omega
    by_cases hstop : lo = 0 ∨ bCut < lo
    · simp only [hstop, ↓reduceIte]
      rcases hstop with h0 | hlt
      · have hdec0 : decide (lo = 0) = true := decide_eq_true h0
        refine le_trans (ae_cond_space mLoZero mInrNil (TM2Spec.cond mLt mInrNil mBody) ((lo, bCut), (X, (X', P))) hLoZero
          (sBranch := 40 * L + 12 * G + 60) (by simp only [hdec0, ↓reduceIte]; exact hInrNil)) ?_
        simp only [hdec0, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
      · by_cases h0 : lo = 0
        · have hdec0 : decide (lo = 0) = true := decide_eq_true h0
          refine le_trans (ae_cond_space mLoZero mInrNil (TM2Spec.cond mLt mInrNil mBody) ((lo, bCut), (X, (X', P))) hLoZero
            (sBranch := 40 * L + 12 * G + 60) (by simp only [hdec0, ↓reduceIte]; exact hInrNil)) ?_
          simp only [hdec0, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
        · have hdec0 : decide (lo = 0) = false := decide_eq_false h0
          have hdeclt : decide (bCut < lo) = true := decide_eq_true hlt
          have hinner : (TM2Spec.cond mLt mInrNil mBody).spaceOf ((lo, bCut), (X, (X', P))) ≤ 450 * L + 120 * G + 500 := by
            refine le_trans (ae_cond_space mLt mInrNil mBody ((lo, bCut), (X, (X', P))) hLt
              (sBranch := 40 * L + 12 * G + 60) (by simp only [hdeclt, ↓reduceIte]; exact hInrNil)) ?_
            simp only [hdeclt, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
          refine le_trans (ae_cond_space mLoZero mInrNil (TM2Spec.cond mLt mInrNil mBody) ((lo, bCut), (X, (X', P))) hLoZero
            (sBranch := 450 * L + 120 * G + 500) (by simp only [hdec0, Bool.false_eq_true, ↓reduceIte]; exact hinner)) ?_
          simp only [hdec0, hdeclt, Bool.false_eq_true, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
    · simp only [hstop, ↓reduceIte]
      have h0 : lo ≠ 0 := fun h => hstop (Or.inl h)
      have hlt : ¬ bCut < lo := fun h => hstop (Or.inr h)
      have hdec0 : decide (lo = 0) = false := decide_eq_false h0
      have hdeclt : decide (bCut < lo) = false := decide_eq_false hlt
      set hi := min (2 * lo - 1) bCut
      set runs := extractBandRuns lo hi X X' P
      set Rg := runsGapBits runs
      set Es := bandExtractSpaceMax M lo hi X X' P
      set W2 := 2 * ((natEnc lo).length + 2)
      have hLo'LenL : (natEnc (2 * lo)).length ≤ L + 1 := by
        have h1 := natEnc_length_mul_le 2 lo
        have h2 : (natEnc 2).length = 2 := rfl
        rw [h2] at h1; dsimp only [L] at *; omega
      have hP'Bits : gapStreamBits (scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P) ≤ G + 1 :=
        gapStreamBits_scanRangeGaps_le _ _ P
      have hGrBits : gapStreamBits (mergeGapRuns runs) ≤ Rg := gapStreamBits_mergeGapRuns_le runs
      have hGrEncL : (natListEnc (mergeGapRuns runs)).length ≤ 2 * Rg := by rw [natListEnc_length_eq]; omega
      have hGrSingL : (listBitEnc natListEnc [mergeGapRuns runs]).length ≤ 4 * Rg + 2 := by
        simp [listBitEnc, doubleBits_length]; omega
      have hNextL : (bandInEnc ((2 * lo, bCut), (X, (X', scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P)))).length ≤
          10 * L + 2 * G + 20 := by
        dsimp only [bandInEnc]
        rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only; omega
      have hPairL : (pairBitEnc (listBitEnc natListEnc) bandInEnc
          ([mergeGapRuns runs], ((2 * lo, bCut), (X, (X', scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P))))).length ≤
          8 * Rg + 10 * L + 2 * G + 30 := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hLo' : mLo'.spaceOf ((lo, bCut), (X, (X', P))) ≤ 150 * L + 40 * G + 180 := by
        have hs : tmNatShiftL1.spaceOf lo ≤ 3 * L + 2 := by have := tmNatShiftL1_spaceOf_le lo; omega
        refine le_trans (ae_comp_space mLo tmNatShiftL1 ((lo, bCut), (X, (X', P))) hLo hs) ?_; dsimp only; omega
      have hDoneTest : mDoneTest.spaceOf ((lo, bCut), (X, (X', P))) ≤ 400 * L + 120 * G + 500 := by
        have hp := ae_pair_space mBCut mLo' ((lo, bCut), (X, (X', P))) hBCut hLo'
        have hlt' : tmNatLt.spaceOf (bCut, 2 * lo) ≤ 15 * L + 30 := by
          have := tmNatLt_spaceOf_le (bCut, 2 * lo); dsimp only at this; omega
        refine le_trans (ae_comp_space _ tmNatLt ((lo, bCut), (X, (X', P))) hp hlt') ?_
        simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
      have hGrSing : mGrSing.spaceOf ((lo, bCut), (X, (X', P))) ≤
          Es + 4000 * L + 1200 * (G + 1) + 600 * (Rg + 1) := le_rfl
      have hNextState : mNextState.spaceOf ((lo, bCut), (X, (X', P))) ≤
          800000 * L + mulSpaceBound M W2 + 5000 * (G + 1) := le_rfl
      have hInl : mInl.spaceOf ((lo, bCut), (X, (X', P))) ≤
          900000 * L + mulSpaceBound M W2 + 8000 * (G + 1) + Es + 700 * (Rg + 1) := by
        have hp := ae_pair_space mGrSing mNextState ((lo, bCut), (X, (X', P))) hGrSing hNextState
        have hinl := tmInl_spaceOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc)
          ([mergeGapRuns runs], ((2 * lo, bCut), (X, (X', scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P))))
        refine le_trans (ae_comp_space _ (tmInl _ _) ((lo, bCut), (X, (X', P))) hp hinl) ?_
        dsimp only [mGrSing, mNextState, tmDyadicGrSing, tmDyadicNextState, hi, runs, Rg] at hGrSingL hPairL ⊢
        simp only [sumBitEnc, List.length_cons]
        linarith only [hInL, hGrSingL, hNextL, hPairL, hL1]
      have hInrOne : mInrOne.spaceOf ((lo, bCut), (X, (X', P))) ≤
          Es + 4500 * L + 1400 * (G + 1) + 700 * (Rg + 1) := by
        have hinr := tmInr_spaceOf_le (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc) [mergeGapRuns runs]
        refine le_trans (ae_comp_space mGrSing (tmInr _ _) ((lo, bCut), (X, (X', P))) hGrSing hinr) ?_
        dsimp only [mGrSing, tmDyadicGrSing, hi, runs, Rg] at hGrSingL ⊢
        simp only [sumBitEnc, List.length_cons]
        linarith only [hInL, hGrSingL, hL1]
      have hBodyOutL : (sumBitEnc (pairBitEnc (listBitEnc natListEnc) bandInEnc) (listBitEnc natListEnc)
          (if decide (bCut < 2 * lo) = true then .inr [mergeGapRuns runs]
           else .inl ([mergeGapRuns runs], ((2 * lo, bCut), (X, (X', scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P)))))).length ≤
          8 * Rg + 10 * L + 2 * G + 32 := by
        split_ifs
        · simp only [sumBitEnc, List.length_cons]; omega
        · simp only [sumBitEnc, List.length_cons]; omega
      have hBody : mBody.spaceOf ((lo, bCut), (X, (X', P))) ≤
          1000000 * L + 2 * mulSpaceBound M W2 + 10000 * (G + 1) + 2 * Es + 900 * (Rg + 1) := by
        refine le_trans (ae_cond_space mDoneTest mInrOne mInl ((lo, bCut), (X, (X', P))) hDoneTest
          (sBranch := 900000 * L + mulSpaceBound M W2 + 8000 * (G + 1) + Es + 700 * (Rg + 1))
          (by
            dsimp only; split_ifs
            · linarith only [hInrOne, hL1]
            · exact hInl)) ?_
        dsimp only [mGrSing, mNextState, tmDyadicGrSing, tmDyadicNextState, hi, runs, Rg] at hBodyOutL ⊢
        linarith only [hInL, hBodyOutL, hL1]
      have hMid : (TM2Spec.cond mLt mInrNil mBody).spaceOf ((lo, bCut), (X, (X', P))) ≤
          1200000 * L + 3 * mulSpaceBound M W2 + 12000 * (G + 1) + 3 * Es + 1100 * (Rg + 1) := by
        refine le_trans (ae_cond_space mLt mInrNil mBody ((lo, bCut), (X, (X', P))) hLt
          (sBranch := 1000000 * L + 2 * mulSpaceBound M W2 + 10000 * (G + 1) + 2 * Es + 900 * (Rg + 1))
          (by simp only [hdeclt, Bool.false_eq_true, ↓reduceIte]; exact hBody)) ?_
        simp only [hdeclt, Bool.false_eq_true, ↓reduceIte]
        dsimp only [mGrSing, mNextState, tmDyadicGrSing, tmDyadicNextState, hi, runs, Rg] at hBodyOutL ⊢
        linarith only [hInL, hBodyOutL, hL1]
      refine le_trans (ae_cond_space mLoZero mInrNil (TM2Spec.cond mLt mInrNil mBody) ((lo, bCut), (X, (X', P))) hLoZero
        (sBranch := 1200000 * L + 3 * mulSpaceBound M W2 + 12000 * (G + 1) + 3 * Es + 1100 * (Rg + 1))
        (by simp only [hdec0, Bool.false_eq_true, ↓reduceIte]; exact hMid)) ?_
      simp only [hdec0, hdeclt, Bool.false_eq_true, ↓reduceIte]
      dsimp only [mGrSing, mNextState, tmDyadicGrSing, tmDyadicNextState, G, hi, runs, Rg, Es, W2] at hInL hBodyOutL ⊢
      linarith only [hInL, hBodyOutL, hL1]

/-- Exact per-band step time cost inside `tmDyadicBands`. -/
noncomputable abbrev dyadicStepTimeOf (M : MulOracle) (y : (ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) : ℕ :=
  2 * (tmDyadicStep M).timeOf y +
    4 * (match dyadicStepFn y with
      | .inl (ch, _) => (listBitEnc natListEnc ch).length
      | .inr ch => (listBitEnc natListEnc ch).length) +
    4 * (match dyadicStepFn y with
      | .inl (_, y') => (bandInEnc y').length
      | .inr _ => 0) + 24

/-- Exact recursive band-by-band time sum parameterized by arbitrary step cost `T`. -/
def dyadicTimeSumGen (T : ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) → ℕ) (lo bCut X X' : ℕ) (P : List ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
      if lo = 0 ∨ bCut < lo then T ((lo, bCut), (X, (X', P)))
      else
        let lo' := 2 * lo
        if bCut < lo' then T ((lo, bCut), (X, (X', P)))
        else
          let P' := scanRangeGaps 0 (ceilDiv X' (lo' * lo')) P
          T ((lo, bCut), (X, (X', P))) + dyadicTimeSumGen T lo' bCut X X' P' fuel

/-- Exact recursive peak space parameterized by arbitrary step space `S`. -/
def dyadicSpaceMaxGen (S : ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) → ℕ) (lo bCut X X' : ℕ) (P : List ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
      if lo = 0 ∨ bCut < lo then S ((lo, bCut), (X, (X', P)))
      else
        let lo' := 2 * lo
        if bCut < lo' then S ((lo, bCut), (X, (X', P)))
        else
          let P' := scanRangeGaps 0 (ceilDiv X' (lo' * lo')) P
          max (S ((lo, bCut), (X, (X', P)))) (dyadicSpaceMaxGen S lo' bCut X X' P' fuel)

/-- Exact recursive band-by-band time sum across all dyadic bands (preserving geometric decay!). -/
noncomputable def dyadicTimeSum (M : MulOracle) (lo bCut X X' : ℕ) (P : List ℕ) (fuel : ℕ) : ℕ :=
  dyadicTimeSumGen (dyadicStepTimeOf M) lo bCut X X' P fuel

/-- Exact recursive peak space across all dyadic bands! -/
noncomputable def dyadicSpaceMax (M : MulOracle) (lo bCut X X' : ℕ) (P : List ℕ) (fuel : ℕ) : ℕ :=
  dyadicSpaceMaxGen (fun y => (tmDyadicStep M).spaceOf y) lo bCut X X' P fuel

private lemma dyadicStep_traceGen (T S : ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) → ℕ) :
    ∀ (fuel lo bCut X X' : ℕ) (P : List ℕ),
      (lo = 0 ∨ bCut < lo ∨ bCut < lo * 2 ^ fuel) →
      1 ≤ fuel →
      BitStreamTrace dyadicStepFn T S
        ((lo, bCut), (X, (X', P))) (dyadicBandStreamsAux lo bCut X X' P fuel)
        (dyadicTimeSumGen T lo bCut X X' P fuel) (dyadicSpaceMaxGen S lo bCut X X' P fuel)
  | 0, _, _, _, _, _, _, h1 => by omega
  | fuel + 1, lo, bCut, X, X', P, hbound, _ => by
    unfold dyadicBandStreamsAux dyadicTimeSumGen dyadicSpaceMaxGen
    by_cases hstop : lo = 0 ∨ bCut < lo
    · simp only [hstop, ↓reduceIte]
      exact BitStreamTrace.done (by simp [dyadicStepFn, hstop])
    · simp only [hstop, ↓reduceIte]
      by_cases hdone : bCut < 2 * lo
      · simp only [hdone, ↓reduceIte]
        exact BitStreamTrace.done (by simp [dyadicStepFn, hstop, hdone])
      · simp only [hdone, ↓reduceIte]
        have hlt : bCut < lo * 2 ^ (fuel + 1) := by
          rcases hbound with h0 | hlt1 | hlt2
          · exact absurd (Or.inl h0) hstop
          · exact absurd (Or.inr hlt1) hstop
          · exact hlt2
        have hfuel1 : 1 ≤ fuel := by
          cases fuel with
          | zero => simp at hlt; omega
          | succ _ => omega
        have hlt' : bCut < (2 * lo) * 2 ^ fuel := by
          have : (2 * lo) * 2 ^ fuel = lo * 2 ^ (fuel + 1) := by ring
          omega
        have hstep : dyadicStepFn ((lo, bCut), (X, (X', P))) =
            .inl ([mergeGapRuns (extractBandRuns lo (min (2 * lo - 1) bCut) X X' P)],
              ((2 * lo, bCut), (X, (X', scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P)))) := by
          simp [dyadicStepFn, hstop, hdone]
        have hrest := dyadicStep_traceGen T S fuel (2 * lo) bCut X X'
          (scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P) (Or.inr (Or.inr hlt')) hfuel1
        exact BitStreamTrace.more hstep hrest

private lemma lt_mul_two_pow_log_add_two (lo bCut : ℕ) (hlo : 0 < lo) :
    bCut < lo * 2 ^ (Nat.log 2 (bCut + 1) + 2) := by
  have h1 : bCut + 1 < 2 ^ (Nat.log 2 (bCut + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (bCut + 1)
  have h2 : 2 ^ (Nat.log 2 (bCut + 1) + 1) ≤ 2 ^ (Nat.log 2 (bCut + 1) + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ (Nat.log 2 (bCut + 1) + 2) ≤ lo * 2 ^ (Nat.log 2 (bCut + 1) + 2) :=
    Nat.le_mul_of_pos_left _ hlo
  omega

/-- **Dyadic-Band Elimination Machine (`tmDyadicBands M`):**
produces the exact decreasing-`r` list of band streams `dyadicBandStreamsAux lo bCut X X' P (Nat.log 2 (bCut + 1) + 2)`
via `tmStreamBit`, preserving the exact band-by-band shrinking `P_r` and Double-Jensen merge bounds! -/
noncomputable def tmDyadicBands (M : MulOracle) :
    TM2Spec bandInEnc (listBitEnc natListEnc)
      (fun y => dyadicBandStreamsAux y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2 (Nat.log 2 (y.1.2 + 1) + 2)) :=
  @tmStreamBit ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) (List ℕ) bandInEnc natListEnc dyadicStepFn
    (fun y => dyadicBandStreamsAux y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2 (Nat.log 2 (y.1.2 + 1) + 2))
    (tmDyadicStep M)
    (fun y => dyadicTimeSum M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2 (Nat.log 2 (y.1.2 + 1) + 2))
    (fun y => dyadicSpaceMax M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2 (Nat.log 2 (y.1.2 + 1) + 2))
    (fun ⟨⟨lo, bCut⟩, ⟨X, ⟨X', P⟩⟩⟩ => by
      refine ⟨dyadicTimeSumGen (dyadicStepTimeOf M) lo bCut X X' P (Nat.log 2 (bCut + 1) + 2),
              dyadicSpaceMaxGen (fun z => (tmDyadicStep M).spaceOf z) lo bCut X X' P (Nat.log 2 (bCut + 1) + 2),
              by dsimp only; rw [dyadicTimeSum],
              by dsimp only; rw [dyadicSpaceMax], ?_⟩
      refine bitStreamTrace_congr_time (fun z => ?_)
        (dyadicStep_traceGen (dyadicStepTimeOf M) (fun z => (tmDyadicStep M).spaceOf z)
          (Nat.log 2 (bCut + 1) + 2) lo bCut X X' P
          (by
            by_cases h0 : lo = 0
            · exact Or.inl h0
            · exact Or.inr (Or.inr (lt_mul_two_pow_log_add_two lo bCut (Nat.pos_of_ne_zero h0))))
          (by omega))
      dsimp only [dyadicStepTimeOf]
      generalize dyadicStepFn z = v
      rcases v with ⟨ch, z'⟩ | ch <;> rfl)


/-- Exact per-band time bound for `tmDyadicStep M` (`le_rfl` by sealed `weaken`!). -/
theorem tmDyadicStep_timeOf_le (M : MulOracle) (lo bCut X X' : ℕ) (P : List ℕ) :
    (tmDyadicStep M).timeOf ((lo, bCut), (X, (X', P))) ≤ dyadicStepTimeBound M lo bCut X X' P :=
  le_rfl

/-- Exact per-band working-space bound for `tmDyadicStep M` (`le_rfl` by sealed `weaken`!). -/
theorem tmDyadicStep_spaceOf_le (M : MulOracle) (lo bCut X X' : ℕ) (P : List ℕ) :
    (tmDyadicStep M).spaceOf ((lo, bCut), (X, (X', P))) ≤ dyadicStepSpaceBound M lo bCut X X' P :=
  le_rfl

/-- Time bound for `tmDyadicBands M` directly in terms of `dyadicTimeSum`. -/
theorem tmDyadicBands_timeOf_le (M : MulOracle) (lo bCut X X' : ℕ) (P : List ℕ) :
    let L := (natEnc lo).length + (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    let fuel := Nat.log 2 (bCut + 1) + 2
    (tmDyadicBands M).timeOf ((lo, bCut), (X, (X', P))) ≤
      dyadicTimeSum M lo bCut X X' P fuel + 100 * L + 20 * gapStreamBits P +
        20 * runsGapBits (dyadicBandStreamsAux lo bCut X X' P fuel) + 100 := by
  intro L fuel
  have hInL : (bandInEnc ((lo, bCut), (X, (X', P)))).length ≤ 8 * L + 2 * gapStreamBits P + 10 := by
    dsimp only [bandInEnc]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only
    dsimp only [L]; omega
  have hOutL := listBitEnc_natListEnc_length_le (dyadicBandStreamsAux lo bCut X X' P fuel)
  unfold tmDyadicBands
  rw [tmStreamBit_timeOf]
  dsimp only [fuel]
  omega

/-- Working-space bound for `tmDyadicBands M` directly in terms of `dyadicSpaceMax`. -/
theorem tmDyadicBands_spaceOf_le (M : MulOracle) (lo bCut X X' : ℕ) (P : List ℕ) :
    let L := (natEnc lo).length + (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    let fuel := Nat.log 2 (bCut + 1) + 2
    (tmDyadicBands M).spaceOf ((lo, bCut), (X, (X', P))) ≤
      dyadicSpaceMax M lo bCut X X' P fuel + 100 * L + 20 * gapStreamBits P +
        20 * runsGapBits (dyadicBandStreamsAux lo bCut X X' P fuel) + 100 := by
  intro L fuel
  have hInL : (bandInEnc ((lo, bCut), (X, (X', P)))).length ≤ 8 * L + 2 * gapStreamBits P + 10 := by
    dsimp only [bandInEnc]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only
    dsimp only [L]; omega
  have hOutL := listBitEnc_natListEnc_length_le (dyadicBandStreamsAux lo bCut X X' P fuel)
  unfold tmDyadicBands
  rw [tmStreamBit_spaceOf]
  dsimp only [fuel] at hOutL ⊢
  omega

/-! ### Section 4.4: Large-Multiplier Generation, Sorting, and Gap-Encoding (`tmLargeMultElim`) -/

/-- Input encoding for `tmOddSqMults`: `((a, aHi), p)`. -/
abbrev oddSqInEnc : ((ℕ × ℕ) × ℕ) → List Bool := pairBitEnc nat2Enc natEnc

/-- Step function walking downwards from `hi` to `a₀` by `2` so `BitStreamTrace.more`
(which yields `rest ++ [hi*hi*p]`) produces `(oddRange aLo aHi).map (fun a => a * a * p)` in ascending order! -/
def oddSqStepFn (z : (ℕ × ℕ) × ℕ) : (List ℕ × ((ℕ × ℕ) × ℕ)) ⊕ List ℕ :=
  let a₀ := z.1.1
  let hi := z.1.2
  let p := z.2
  if hi < a₀ then .inr []
  else if hi < a₀ + 2 then .inr [hi * hi * p]
  else .inl ([hi * hi * p], ((a₀, hi - 2), p))

/-- Closed-form per-step time bound for `tmOddSqStep M`. -/
noncomputable def oddSqStepTimeBound (M : MulOracle) (a₀ hi p : ℕ) : ℕ :=
  let L := (natEnc a₀).length + (natEnc hi).length + (natEnc p).length + 1
  if hi < a₀ then 5000 * L + 5000
  else
    let W := 2 * (natEnc hi).length + (natEnc p).length + 2
    2000 * mulTimeBound M W + 1000000 * L + 1000000

/-- Closed-form per-step space bound for `tmOddSqStep M`. -/
noncomputable def oddSqStepSpaceBound (M : MulOracle) (a₀ hi p : ℕ) : ℕ :=
  let L := (natEnc a₀).length + (natEnc hi).length + (natEnc p).length + 1
  if hi < a₀ then 600 * L + 600
  else
    let W := 2 * (natEnc hi).length + (natEnc p).length + 2
    10 * mulSpaceBound M W + 4000 * L + 4000

private noncomputable def tmOddSqStep (M : MulOracle) :
    TM2Spec oddSqInEnc (sumBitEnc (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc)) oddSqStepFn := by
  let mLoHi : TM2Spec oddSqInEnc nat2Enc (fun z => z.1) := TM2Spec.fst _ _
  let mP : TM2Spec oddSqInEnc natEnc (fun z => z.2) := TM2Spec.snd _ _
  let mA : TM2Spec oddSqInEnc natEnc (fun z => z.1.1) := TM2Spec.comp mLoHi (TM2Spec.fst _ _)
  let mHi : TM2Spec oddSqInEnc natEnc (fun z => z.1.2) := TM2Spec.comp mLoHi (TM2Spec.snd _ _)
  let mStop : TM2Spec oddSqInEnc boolBitEnc (fun z => decide (z.1.2 < z.1.1)) :=
    TM2Spec.comp (TM2Spec.pair mHi mA) tmNatLt
  let mA2 := TM2Spec.comp (TM2Spec.pair mA (TM2Spec.const oddSqInEnc natEnc 2)) tmNatAdd
  let mLast : TM2Spec oddSqInEnc boolBitEnc (fun z => decide (z.1.2 < z.1.1 + 2)) :=
    TM2Spec.comp (TM2Spec.pair mHi mA2) tmNatLt
  let mHi2 := TM2Spec.comp (TM2Spec.pair mHi (TM2Spec.const oddSqInEnc natEnc 2)) tmNatSub
  let mHiSq : TM2Spec oddSqInEnc natEnc (fun z => z.1.2 * z.1.2) :=
    TM2Spec.comp (TM2Spec.pair mHi mHi) (tmNatMul M)
  let mVal : TM2Spec oddSqInEnc natEnc (fun z => z.1.2 * z.1.2 * z.2) :=
    TM2Spec.comp (TM2Spec.pair mHiSq mP) (tmNatMul M)
  let mSing : TM2Spec oddSqInEnc (listBitEnc natEnc) (fun z => [z.1.2 * z.1.2 * z.2]) :=
    TM2Spec.comp (TM2Spec.pair mVal (tmListNil oddSqInEnc natEnc)) (tmListCons natEnc)
  let mNext : TM2Spec oddSqInEnc oddSqInEnc (fun z => ((z.1.1, z.1.2 - 2), z.2)) :=
    TM2Spec.pair (TM2Spec.pair mA mHi2) mP
  let mInl := TM2Spec.comp (TM2Spec.pair mSing mNext)
    (tmInl (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc))
  let mInrOne := TM2Spec.comp mSing
    (tmInr (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc))
  let mInrNil := TM2Spec.comp (tmListNil oddSqInEnc natEnc)
    (tmInr (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc))
  let mBody := TM2Spec.cond mLast mInrOne mInl
  let mFull := TM2Spec.cond mStop mInrNil mBody
  refine mFull.weaken (fun z => by
      dsimp only [mFull, mStop, mBody, mLast, mInrNil, mInrOne, mInl, mSing, mVal, mHiSq, mNext, mA2, mHi2, oddSqStepFn]
      by_cases h1 : z.1.2 < z.1.1
      · simp [h1]
      · simp [h1])
    (fun z => oddSqStepTimeBound M z.1.1 z.1.2 z.2)
    (fun z => oddSqStepSpaceBound M z.1.1 z.1.2 z.2)
    (fun ⟨⟨a, aHi⟩, p⟩ => ?_)
    (fun ⟨⟨a, aHi⟩, p⟩ => ?_)
  · dsimp only [oddSqStepTimeBound]
    set L := (natEnc a).length + (natEnc aHi).length + (natEnc p).length + 1
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have haL : (natEnc a).length ≤ L := by dsimp only [L]; omega
    have hhiL : (natEnc aHi).length ≤ L := by dsimp only [L]; omega
    have hpL : (natEnc p).length ≤ L := by dsimp only [L]; omega
    have hLoHiL : (nat2Enc (a, aHi)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (oddSqInEnc ((a, aHi), p)).length ≤ 5 * L + 6 := by
      dsimp only [oddSqInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLoHi : mLoHi.timeOf ((a, aHi), p) ≤ 15 * L + 25 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hP : mP.timeOf ((a, aHi), p) ≤ 15 * L + 25 := by
      dsimp only [mP]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hA : mA.timeOf ((a, aHi), p) ≤ 100 * L + 160 := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf (a, aHi) ≤ 6 * L + 10 := by rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((a, aHi), p) hLoHi hf) ?_; dsimp only; omega
    have hHi : mHi.timeOf ((a, aHi), p) ≤ 100 * L + 160 := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf (a, aHi) ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((a, aHi), p) hLoHi hs) ?_; dsimp only; omega
    have hStop : mStop.timeOf ((a, aHi), p) ≤ 1000 * L + 1500 := by
      have hp := ae_pair_time mHi mA ((a, aHi), p) hHi hA
      have hlt := tmNatLt_timeOf_le (aHi, a); dsimp only at hlt
      refine le_trans (ae_comp_time _ tmNatLt ((a, aHi), p) hp hlt) ?_
      simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
    have hInrNil : mInrNil.timeOf ((a, aHi), p) ≤ 80 * L + 140 := by
      have hnil : (tmListNil oddSqInEnc natEnc).timeOf ((a, aHi), p) ≤ 12 * L + 20 := by
        have := tmListNil_timeOf_le oddSqInEnc natEnc ((a, aHi), p); omega
      have hinr := tmInr_timeOf_le (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc) ([] : List ℕ)
      refine le_trans (ae_comp_time _ (tmInr _ _) ((a, aHi), p) hnil hinr) ?_
      simp only [sumBitEnc, listBitEnc, List.length_cons, List.length_nil] at hinr ⊢; omega
    by_cases hlt : aHi < a
    · simp only [hlt, ↓reduceIte]
      have hd : decide (aHi < a) = true := decide_eq_true hlt
      refine le_trans (ae_cond_time mStop mInrNil mBody ((a, aHi), p) hStop
        (tBranch := 80 * L + 140) (by simp only [hd, ↓reduceIte]; exact hInrNil)) ?_
      simp only [hd, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
    · simp only [hlt, ↓reduceIte]
      have hd : decide (aHi < a) = false := decide_eq_false hlt
      set W := 2 * (natEnc aHi).length + (natEnc p).length + 2
      have hA2Len : (natEnc (a + 2)).length ≤ L + 2 := by
        have h1 := natEnc_length_add_le a 2; have h2 : (natEnc 2).length = 2 := rfl; rw [h2] at h1; omega
      have hHi2Len : (natEnc (aHi - 2)).length ≤ L := le_trans (natEnc_length_sub_le aHi 2) hhiL
      have hHiSqLen : (natEnc (aHi * aHi)).length ≤ 2 * (natEnc aHi).length := by
        have := natEnc_length_mul_le aHi aHi; omega
      have hValLen : (natEnc (aHi * aHi * p)).length ≤ 3 * L := by
        have := natEnc_length_mul_le (aHi * aHi) p; omega
      have hSingL : (listBitEnc natEnc [aHi * aHi * p]).length ≤ 6 * L + 2 := by
        change (natListEnc [aHi * aHi * p]).length ≤ _
        rw [natListEnc_length_eq]; simp only [gapStreamBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ← natEnc_eq_scNatEnc]; omega
      have hNextL : (oddSqInEnc ((a, aHi - 2), p)).length ≤ 7 * L + 14 := by
        dsimp only [oddSqInEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
      have hPairL : (pairBitEnc (listBitEnc natEnc) oddSqInEnc ([aHi * aHi * p], ((a, aHi - 2), p))).length ≤ 19 * L + 20 := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hA2 : mA2.timeOf ((a, aHi), p) ≤ 600 * L + 1100 := by
        have hc2 : (TM2Spec.const oddSqInEnc natEnc 2).timeOf ((a, aHi), p) ≤ 12 * L + 24 := by
          rw [tm2Spec_const_timeOf]; omega
        have hp := ae_pair_time mA _ ((a, aHi), p) hA hc2
        have hadd : tmNatAdd.timeOf (a, 2) ≤ 20 * L + 60 := by
          have := tmNatAdd_timeOf_le (a, 2); dsimp only at this; have h2 : (natEnc 2).length = 2 := rfl; omega
        refine le_trans (ae_comp_time _ tmNatAdd ((a, aHi), p) hp hadd) ?_
        simp only [nat2Enc, pairBitEnc_length]; have h2 : (natEnc 2).length = 2 := rfl; omega
      have hHi2 : mHi2.timeOf ((a, aHi), p) ≤ 600 * L + 1100 := by
        have hc2 : (TM2Spec.const oddSqInEnc natEnc 2).timeOf ((a, aHi), p) ≤ 12 * L + 24 := by
          rw [tm2Spec_const_timeOf]; omega
        have hp := ae_pair_time mHi _ ((a, aHi), p) hHi hc2
        have hsub : tmNatSub.timeOf (aHi, 2) ≤ 20 * L + 60 := by
          have := tmNatSub_timeOf_le (aHi, 2); dsimp only at this; have h2 : (natEnc 2).length = 2 := rfl; omega
        refine le_trans (ae_comp_time _ tmNatSub ((a, aHi), p) hp hsub) ?_
        simp only [nat2Enc, pairBitEnc_length]; have h2 : (natEnc 2).length = 2 := rfl; omega
      have hLast : mLast.timeOf ((a, aHi), p) ≤ 3000 * L + 5500 := by
        have hp := ae_pair_time mHi mA2 ((a, aHi), p) hHi hA2
        have hlt2 : tmNatLt.timeOf (aHi, a + 2) ≤ 18 * L + 40 := by
          have := tmNatLt_timeOf_le (aHi, a + 2); dsimp only at this; omega
        refine le_trans (ae_comp_time _ tmNatLt ((a, aHi), p) hp hlt2) ?_
        simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
      have hHiSq : mHiSq.timeOf ((a, aHi), p) ≤ 4 * mulTimeBound M W + 1200 * L + 2000 := by
        have hp := ae_pair_time mHi mHi ((a, aHi), p) hHi hHi
        have hm : (tmNatMul M).timeOf (aHi, aHi) ≤ 2 * mulTimeBound M W + 128 * L + 100 := by
          have h1 := tmNatMul_timeOf_le M (aHi, aHi); dsimp only at h1
          have h2 := le_mulTimeBound M (show (natEnc aHi).length + (natEnc aHi).length ≤ W by dsimp only [W]; omega)
          omega
        refine le_trans (ae_comp_time _ (tmNatMul M) ((a, aHi), p) hp hm) ?_
        simp only [nat2Enc, pairBitEnc_length]; omega
      have hVal : mVal.timeOf ((a, aHi), p) ≤ 20 * mulTimeBound M W + 5500 * L + 9000 := by
        have hp := ae_pair_time mHiSq mP ((a, aHi), p) hHiSq hP
        have hm : (tmNatMul M).timeOf (aHi * aHi, p) ≤ 2 * mulTimeBound M W + 200 * L + 100 := by
          have h1 := tmNatMul_timeOf_le M (aHi * aHi, p); dsimp only at h1
          have h2 := le_mulTimeBound M (show (natEnc (aHi * aHi)).length + (natEnc p).length ≤ W by dsimp only [W]; omega)
          omega
        refine le_trans (ae_comp_time _ (tmNatMul M) ((a, aHi), p) hp hm) ?_
        simp only [nat2Enc, pairBitEnc_length]; omega
      have hSing : mSing.timeOf ((a, aHi), p) ≤ 85 * mulTimeBound M W + 24000 * L + 38000 := by
        have hnil : (tmListNil oddSqInEnc natEnc).timeOf ((a, aHi), p) ≤ 12 * L + 20 := by
          have := tmListNil_timeOf_le oddSqInEnc natEnc ((a, aHi), p); omega
        have hp := ae_pair_time mVal _ ((a, aHi), p) hVal hnil
        have hcs := tmListCons_timeOf_le natEnc (aHi * aHi * p, ([] : List ℕ))
        have hnilL : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
        refine le_trans (ae_comp_time _ (tmListCons natEnc) ((a, aHi), p) hp hcs) ?_
        simp only [pairBitEnc_length, hnilL] at hcs ⊢; omega
      have hNext : mNext.timeOf ((a, aHi), p) ≤ 3200 * L + 5500 := by
        have hp1 := ae_pair_time mA mHi2 ((a, aHi), p) hA hHi2
        refine le_trans (ae_pair_time _ mP ((a, aHi), p) hp1 hP) ?_
        simp only [nat2Enc, pairBitEnc_length]; omega
      have hInl : mInl.timeOf ((a, aHi), p) ≤ 360 * mulTimeBound M W + 120000 * L + 190000 := by
        have hp := ae_pair_time mSing mNext ((a, aHi), p) hSing hNext
        have hinl := tmInl_timeOf_le (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc) ([aHi * aHi * p], ((a, aHi - 2), p))
        refine le_trans (ae_comp_time _ (tmInl _ _) ((a, aHi), p) hp hinl) ?_
        simp only [sumBitEnc, List.length_cons]
        linarith only [hInL, hSingL, hNextL, hPairL, hL1]
      have hInrOne : mInrOne.timeOf ((a, aHi), p) ≤ 180 * mulTimeBound M W + 50000 * L + 80000 := by
        have hinr := tmInr_timeOf_le (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc) [aHi * aHi * p]
        refine le_trans (ae_comp_time mSing (tmInr _ _) ((a, aHi), p) hSing hinr) ?_
        simp only [sumBitEnc, List.length_cons]
        linarith only [hInL, hSingL, hL1]
      have hBodyOutL : (sumBitEnc (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc)
          (if decide (aHi < a + 2) = true then .inr [aHi * aHi * p] else .inl ([aHi * aHi * p], ((a, aHi - 2), p)))).length ≤
          19 * L + 22 := by
        split_ifs
        · simp only [sumBitEnc, List.length_cons]; omega
        · simp only [sumBitEnc, List.length_cons]; omega
      have hBody : mBody.timeOf ((a, aHi), p) ≤ 750 * mulTimeBound M W + 260000 * L + 400000 := by
        refine le_trans (ae_cond_time mLast mInrOne mInl ((a, aHi), p) hLast
          (tBranch := 360 * mulTimeBound M W + 120000 * L + 190000)
          (by dsimp only; split_ifs <;> linarith only [hInrOne, hInl, hL1])) ?_
        linarith only [hInL, hBodyOutL, hL1]
      refine le_trans (ae_cond_time mStop mInrNil mBody ((a, aHi), p) hStop
        (tBranch := 750 * mulTimeBound M W + 260000 * L + 400000)
        (by simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hBody)) ?_
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      dsimp only [W] at hBody ⊢
      linarith only [hInL, hBodyOutL, hL1]
  · dsimp only [oddSqStepSpaceBound]
    set L := (natEnc a).length + (natEnc aHi).length + (natEnc p).length + 1
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have haL : (natEnc a).length ≤ L := by dsimp only [L]; omega
    have hhiL : (natEnc aHi).length ≤ L := by dsimp only [L]; omega
    have hpL : (natEnc p).length ≤ L := by dsimp only [L]; omega
    have hLoHiL : (nat2Enc (a, aHi)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (oddSqInEnc ((a, aHi), p)).length ≤ 5 * L + 6 := by
      dsimp only [oddSqInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLoHi : mLoHi.spaceOf ((a, aHi), p) ≤ 12 * L + 20 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hP : mP.spaceOf ((a, aHi), p) ≤ 12 * L + 20 := by
      dsimp only [mP]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hA : mA.spaceOf ((a, aHi), p) ≤ 40 * L + 60 := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf (a, aHi) ≤ 6 * L + 5 := by rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((a, aHi), p) hLoHi hf) ?_; dsimp only; omega
    have hHi : mHi.spaceOf ((a, aHi), p) ≤ 40 * L + 60 := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf (a, aHi) ≤ 6 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((a, aHi), p) hLoHi hs) ?_; dsimp only; omega
    have hStop : mStop.spaceOf ((a, aHi), p) ≤ 160 * L + 200 := by
      have hp := ae_pair_space mHi mA ((a, aHi), p) hHi hA
      have hlt := tmNatLt_spaceOf_le (aHi, a); dsimp only at hlt
      refine le_trans (ae_comp_space _ tmNatLt ((a, aHi), p) hp hlt) ?_
      simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
    have hInrNil : mInrNil.spaceOf ((a, aHi), p) ≤ 30 * L + 40 := by
      have hnil : (tmListNil oddSqInEnc natEnc).spaceOf ((a, aHi), p) ≤ 6 * L + 12 := by
        have := tmListNil_spaceOf_le oddSqInEnc natEnc ((a, aHi), p); omega
      have hinr := tmInr_spaceOf_le (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc) ([] : List ℕ)
      refine le_trans (ae_comp_space _ (tmInr _ _) ((a, aHi), p) hnil hinr) ?_
      simp only [sumBitEnc, listBitEnc, List.length_cons, List.length_nil] at hinr ⊢; omega
    by_cases hlt : aHi < a
    · simp only [hlt, ↓reduceIte]
      have hd : decide (aHi < a) = true := decide_eq_true hlt
      refine le_trans (ae_cond_space mStop mInrNil mBody ((a, aHi), p) hStop
        (sBranch := 30 * L + 40) (by simp only [hd, ↓reduceIte]; exact hInrNil)) ?_
      simp only [hd, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
    · simp only [hlt, ↓reduceIte]
      have hd : decide (aHi < a) = false := decide_eq_false hlt
      set W := 2 * (natEnc aHi).length + (natEnc p).length + 2
      have hA2Len : (natEnc (a + 2)).length ≤ L + 2 := by
        have h1 := natEnc_length_add_le a 2; have h2 : (natEnc 2).length = 2 := rfl; rw [h2] at h1; omega
      have hHi2Len : (natEnc (aHi - 2)).length ≤ L := le_trans (natEnc_length_sub_le aHi 2) hhiL
      have hHiSqLen : (natEnc (aHi * aHi)).length ≤ 2 * (natEnc aHi).length := by
        have := natEnc_length_mul_le aHi aHi; omega
      have hValLen : (natEnc (aHi * aHi * p)).length ≤ 3 * L := by
        have := natEnc_length_mul_le (aHi * aHi) p; omega
      have hSingL : (listBitEnc natEnc [aHi * aHi * p]).length ≤ 6 * L + 2 := by
        change (natListEnc [aHi * aHi * p]).length ≤ _
        rw [natListEnc_length_eq]; simp only [gapStreamBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ← natEnc_eq_scNatEnc]; omega
      have hNextL : (oddSqInEnc ((a, aHi - 2), p)).length ≤ 7 * L + 14 := by
        dsimp only [oddSqInEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
      have hPairL : (pairBitEnc (listBitEnc natEnc) oddSqInEnc ([aHi * aHi * p], ((a, aHi - 2), p))).length ≤ 19 * L + 20 := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hA2 : mA2.spaceOf ((a, aHi), p) ≤ 100 * L + 140 := by
        have hc2 : (TM2Spec.const oddSqInEnc natEnc 2).spaceOf ((a, aHi), p) ≤ 6 * L + 14 := by
          rw [tm2Spec_const_spaceOf]; have h2 : (natEnc 2).length = 2 := rfl; omega
        have hp := ae_pair_space mA _ ((a, aHi), p) hA hc2
        have hadd : tmNatAdd.spaceOf (a, 2) ≤ 10 * L + 20 := by
          have := tmNatAdd_spaceOf_le (a, 2); dsimp only at this; have h2 : (natEnc 2).length = 2 := rfl; omega
        refine le_trans (ae_comp_space _ tmNatAdd ((a, aHi), p) hp hadd) ?_
        simp only [nat2Enc, pairBitEnc_length]; have h2 : (natEnc 2).length = 2 := rfl; omega
      have hHi2 : mHi2.spaceOf ((a, aHi), p) ≤ 110 * L + 180 := by
        have hc2 : (TM2Spec.const oddSqInEnc natEnc 2).spaceOf ((a, aHi), p) ≤ 6 * L + 14 := by
          rw [tm2Spec_const_spaceOf]; have h2 : (natEnc 2).length = 2 := rfl; omega
        have hp := ae_pair_space mHi _ ((a, aHi), p) hHi hc2
        have hsub : tmNatSub.spaceOf (aHi, 2) ≤ 15 * L + 50 := by
          have := tmNatSub_spaceOf_le (aHi, 2); dsimp only at this; have h2 : (natEnc 2).length = 2 := rfl; omega
        refine le_trans (ae_comp_space _ tmNatSub ((a, aHi), p) hp hsub) ?_
        simp only [nat2Enc, pairBitEnc_length]; have h2 : (natEnc 2).length = 2 := rfl; omega
      have hLast : mLast.spaceOf ((a, aHi), p) ≤ 240 * L + 320 := by
        have hp := ae_pair_space mHi mA2 ((a, aHi), p) hHi hA2
        have hlt2 : tmNatLt.spaceOf (aHi, a + 2) ≤ 15 * L + 30 := by
          have := tmNatLt_spaceOf_le (aHi, a + 2); dsimp only at this; omega
        refine le_trans (ae_comp_space _ tmNatLt ((a, aHi), p) hp hlt2) ?_
        simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
      have hHiSq : mHiSq.spaceOf ((a, aHi), p) ≤ mulSpaceBound M W + 160 * L + 220 := by
        have hp := ae_pair_space mHi mHi ((a, aHi), p) hHi hHi
        have hm : (tmNatMul M).spaceOf (aHi, aHi) ≤ mulSpaceBound M W := by
          have h1 := tmNatMul_spaceOf_le M (aHi, aHi); dsimp only at h1
          have h2 := Nat.mul_le_mul_right (maxPushCount M.tm)
            (le_mulTimeBound M (show (natEnc aHi).length + (natEnc aHi).length ≤ W by dsimp only [W]; omega))
          unfold mulSpaceBound; omega
        refine le_trans (ae_comp_space _ (tmNatMul M) ((a, aHi), p) hp hm) ?_
        simp only [nat2Enc, pairBitEnc_length]; omega
      have hVal : mVal.spaceOf ((a, aHi), p) ≤ 2 * mulSpaceBound M W + 250 * L + 340 := by
        have hp := ae_pair_space mHiSq mP ((a, aHi), p) hHiSq hP
        have hm : (tmNatMul M).spaceOf (aHi * aHi, p) ≤ mulSpaceBound M W := by
          have h1 := tmNatMul_spaceOf_le M (aHi * aHi, p); dsimp only at h1
          have h2 := Nat.mul_le_mul_right (maxPushCount M.tm)
            (le_mulTimeBound M (show (natEnc (aHi * aHi)).length + (natEnc p).length ≤ W by dsimp only [W]; omega))
          unfold mulSpaceBound; omega
        refine le_trans (ae_comp_space _ (tmNatMul M) ((a, aHi), p) hp hm) ?_
        simp only [nat2Enc, pairBitEnc_length]; omega
      have hSing : mSing.spaceOf ((a, aHi), p) ≤ 2 * mulSpaceBound M W + 340 * L + 450 := by
        have hnil : (tmListNil oddSqInEnc natEnc).spaceOf ((a, aHi), p) ≤ 6 * L + 12 := by
          have := tmListNil_spaceOf_le oddSqInEnc natEnc ((a, aHi), p); omega
        have hp := ae_pair_space mVal _ ((a, aHi), p) hVal hnil
        have hcs := tmListCons_spaceOf_le natEnc (aHi * aHi * p, ([] : List ℕ))
        have hnilL : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
        refine le_trans (ae_comp_space _ (tmListCons natEnc) ((a, aHi), p) hp hcs) ?_
        simp only [pairBitEnc_length, hnilL] at hcs ⊢; omega
      have hNext : mNext.spaceOf ((a, aHi), p) ≤ 280 * L + 400 := by
        have hp1 := ae_pair_space mA mHi2 ((a, aHi), p) hA hHi2
        refine le_trans (ae_pair_space _ mP ((a, aHi), p) hp1 hP) ?_
        simp only [nat2Enc, pairBitEnc_length]; omega
      have hInl : mInl.spaceOf ((a, aHi), p) ≤ 2 * mulSpaceBound M W + 850 * L + 1200 := by
        have hp := ae_pair_space mSing mNext ((a, aHi), p) hSing hNext
        have hinl := tmInl_spaceOf_le (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc) ([aHi * aHi * p], ((a, aHi - 2), p))
        refine le_trans (ae_comp_space _ (tmInl _ _) ((a, aHi), p) hp hinl) ?_
        simp only [sumBitEnc, List.length_cons]
        linarith only [hInL, hSingL, hNextL, hPairL, hL1]
      have hInrOne : mInrOne.spaceOf ((a, aHi), p) ≤ 2 * mulSpaceBound M W + 440 * L + 560 := by
        have hinr := tmInr_spaceOf_le (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc) [aHi * aHi * p]
        refine le_trans (ae_comp_space mSing (tmInr _ _) ((a, aHi), p) hSing hinr) ?_
        simp only [sumBitEnc, List.length_cons]
        linarith only [hInL, hSingL, hL1]
      have hBodyOutL : (sumBitEnc (pairBitEnc (listBitEnc natEnc) oddSqInEnc) (listBitEnc natEnc)
          (if decide (aHi < a + 2) = true then .inr [aHi * aHi * p] else .inl ([aHi * aHi * p], ((a, aHi - 2), p)))).length ≤
          19 * L + 22 := by
        split_ifs
        · simp only [sumBitEnc, List.length_cons]; omega
        · simp only [sumBitEnc, List.length_cons]; omega
      have hBody : mBody.spaceOf ((a, aHi), p) ≤ 4 * mulSpaceBound M W + 1300 * L + 1700 := by
        refine le_trans (ae_cond_space mLast mInrOne mInl ((a, aHi), p) hLast
          (sBranch := 2 * mulSpaceBound M W + 850 * L + 1200)
          (by dsimp only; split_ifs <;> linarith only [hInrOne, hInl, hL1])) ?_
        linarith only [hInL, hBodyOutL, hL1]
      refine le_trans (ae_cond_space mStop mInrNil mBody ((a, aHi), p) hStop
        (sBranch := 4 * mulSpaceBound M W + 1300 * L + 1700)
        (by simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hBody)) ?_
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      dsimp only [W] at hBody ⊢
      linarith only [hInL, hBodyOutL, hL1]

/-- Exact per-step time cost inside `tmOddSqMultsAux`. -/
noncomputable abbrev oddSqStepTimeOf (M : MulOracle) (z : (ℕ × ℕ) × ℕ) : ℕ :=
  2 * (tmOddSqStep M).timeOf z +
    4 * (match oddSqStepFn z with
      | .inl (ch, _) => (natListEnc ch).length
      | .inr ch => (natListEnc ch).length) +
    4 * (match oddSqStepFn z with
      | .inl (_, z') => (oddSqInEnc z').length
      | .inr _ => 0) + 24

/-- Recursive downward list matching `oddSqStepFn` directly. -/
def oddSqDownList (a₀ hi p : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    if hi < a₀ then []
    else if hi < a₀ + 2 then [hi * hi * p]
    else oddSqDownList a₀ (hi - 2) p k ++ [hi * hi * p]

/-- Recursive time sum for `oddSqStepFn` over fuel `k`. -/
def oddSqTimeSumGen (T : ((ℕ × ℕ) × ℕ) → ℕ) (a₀ hi p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if hi < a₀ then T ((a₀, hi), p)
    else if hi < a₀ + 2 then T ((a₀, hi), p)
    else T ((a₀, hi), p) + oddSqTimeSumGen T a₀ (hi - 2) p k

/-- Recursive space max for `oddSqStepFn` over fuel `k`. -/
def oddSqSpaceMaxGen (S : ((ℕ × ℕ) × ℕ) → ℕ) (a₀ hi p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if hi < a₀ then S ((a₀, hi), p)
    else if hi < a₀ + 2 then S ((a₀, hi), p)
    else max (S ((a₀, hi), p)) (oddSqSpaceMaxGen S a₀ (hi - 2) p k)

private lemma oddSqStep_traceGen (T S : ((ℕ × ℕ) × ℕ) → ℕ) :
    ∀ (k a₀ hi p : ℕ), hi < a₀ + 2 * k → 0 < k →
      BitStreamTrace oddSqStepFn T S ((a₀, hi), p)
        (oddSqDownList a₀ hi p k)
        (oddSqTimeSumGen T a₀ hi p k)
        (oddSqSpaceMaxGen S a₀ hi p k) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k ih =>
    intro a₀ hi p hlt _
    unfold oddSqTimeSumGen oddSqSpaceMaxGen oddSqDownList
    by_cases h1 : hi < a₀
    · simp only [h1, ↓reduceIte]
      exact BitStreamTrace.done (by simp [oddSqStepFn, h1])
    · simp only [h1, ↓reduceIte]
      by_cases h2 : hi < a₀ + 2
      · simp only [h2, ↓reduceIte]
        exact BitStreamTrace.done (by simp [oddSqStepFn, h1, h2])
      · simp only [h2, ↓reduceIte]
        have hkpos : 0 < k := by omega
        have hlt' : hi - 2 < a₀ + 2 * k := by omega
        have hstep : oddSqStepFn ((a₀, hi), p) = .inl ([hi * hi * p], ((a₀, hi - 2), p)) := by
          simp [oddSqStepFn, h1, h2]
        exact BitStreamTrace.more hstep (ih a₀ (hi - 2) p hlt' hkpos)

private lemma oddRangeAux_eq_nil_of_lt {a aHi k : ℕ} (h : aHi < a) :
    oddRangeAux a aHi k = [] := by
  cases k with
  | zero => rfl
  | succ k' => simp [oddRangeAux, show ¬ a ≤ aHi by omega]

private lemma oddRangeAux_snoc {a₀ hi k : ℕ} (hhi : a₀ + 2 ≤ hi) (heq_par : a₀ % 2 = hi % 2)
    (hk : hi < a₀ + 2 * (k + 1)) :
    oddRangeAux a₀ hi (k + 1) = oddRangeAux a₀ (hi - 2) k ++ [hi] := by
  induction k generalizing a₀ with
  | zero => omega
  | succ k ih =>
    unfold oddRangeAux
    have hle1 : a₀ ≤ hi := by omega
    have hle2 : a₀ ≤ hi - 2 := by omega
    simp only [hle1, hle2, ↓reduceIte, List.cons_append]
    congr 1
    by_cases hlast : a₀ + 2 = hi
    · subst hlast
      have h1 : oddRangeAux (a₀ + 2) (a₀ + 2) (k + 1) = [a₀ + 2] := by
        unfold oddRangeAux; simp only [le_refl, ↓reduceIte]
        rw [oddRangeAux_eq_nil_of_lt (by omega)]
      have h2 : oddRangeAux (a₀ + 2) (a₀ + 2 - 2) k = [] := oddRangeAux_eq_nil_of_lt (by omega)
      rw [h1, h2]; rfl
    · exact ih (by omega) (by omega) (by omega)

private lemma oddSqDownList_eq_oddRangeAux :
    ∀ (k a₀ hi p : ℕ), a₀ % 2 = hi % 2 → hi < a₀ + 2 * k →
      oddSqDownList a₀ hi p k = (oddRangeAux a₀ hi k).map (fun x => x * x * p) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
    intro a₀ hi p hpar hlt
    unfold oddSqDownList
    by_cases h1 : hi < a₀
    · simp only [h1, ↓reduceIte]
      rw [oddRangeAux_eq_nil_of_lt h1, List.map_nil]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : hi < a₀ + 2
      · simp only [h2, ↓reduceIte]
        have heq : a₀ = hi := by omega
        subst heq
        unfold oddRangeAux; simp only [le_refl, ↓reduceIte]
        rw [oddRangeAux_eq_nil_of_lt (by omega)]; rfl
      · simp only [h2, ↓reduceIte]
        rw [oddRangeAux_snoc (by omega) hpar hlt, List.map_append, List.map_singleton]
        rw [ih a₀ (hi - 2) p (by omega) (by omega)]

private lemma oddRangeAux_eq_oddHi (a₀ hi : ℕ) (hodd : Odd a₀) (hle : a₀ ≤ hi) :
    oddRangeAux a₀ hi ((hi - a₀) / 2 + 1) = oddRangeAux a₀ (oddHi hi) ((oddHi hi - a₀) / 2 + 1) := by
  have h1 : ∀ k a b, Odd a → b < a + 2 * k → (∀ x, Odd x → (x ≤ b ↔ x ≤ oddHi b)) →
      oddRangeAux a b k = oddRangeAux a (oddHi b) k := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro a b ha hlt hiff
      unfold oddRangeAux
      have hiffa := hiff a ha
      by_cases h : a ≤ b
      · have h' : a ≤ oddHi b := hiffa.mp h
        simp only [h, h', ↓reduceIte]
        congr 1
        exact ih (a + 2) b (by rcases ha with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩) (by omega) hiff
      · have h' : ¬ a ≤ oddHi b := fun hc => h (hiffa.mpr hc)
        simp only [h, h', ↓reduceIte]
  have hiff : ∀ x, Odd x → (x ≤ hi ↔ x ≤ oddHi hi) := by
    intro x ⟨m, hm⟩; subst hm; unfold oddHi; split_ifs <;> omega
  have hfuel : (hi - a₀) / 2 + 1 = (oddHi hi - a₀) / 2 + 1 := by
    rcases hodd with ⟨m, rfl⟩; unfold oddHi; split_ifs <;> omega
  rw [← hfuel]
  exact h1 _ a₀ hi hodd (by omega) hiff

private lemma oddSqDownList_length_eq (a₀ hi p k : ℕ) (hpar : a₀ % 2 = hi % 2) (hlt : hi < a₀ + 2 * k) :
    (oddSqDownList a₀ hi p k).length = (oddRangeAux a₀ hi k).length := by
  rw [oddSqDownList_eq_oddRangeAux k a₀ hi p hpar hlt, List.length_map]

private lemma oddSqTimeSumGen_le_of_le (M : MulOracle) :
    ∀ (k a₀ hi p : ℕ), a₀ ≤ hi →
      let L := (natEnc a₀).length + (natEnc hi).length + (natEnc p).length + 1
      let W := 2 * (natEnc hi).length + (natEnc p).length + 2
      oddSqTimeSumGen (oddSqStepTimeOf M) a₀ hi p k ≤
        (oddSqDownList a₀ hi p k).length * (4000 * mulTimeBound M W + 2100000 * L + 2100000) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; simp [oddSqTimeSumGen]
  | succ k ih =>
    intro a₀ hi p hle
    dsimp only
    set L := (natEnc a₀).length + (natEnc hi).length + (natEnc p).length + 1
    set W := 2 * (natEnc hi).length + (natEnc p).length + 2
    set B := 4000 * mulTimeBound M W + 2100000 * L + 2100000
    have hnotlt : ¬ hi < a₀ := by omega
    have hstep : oddSqStepTimeOf M ((a₀, hi), p) ≤ B := by
      dsimp only [oddSqStepTimeOf]
      have ht : (tmOddSqStep M).timeOf ((a₀, hi), p) ≤ 2000 * mulTimeBound M W + 1000000 * L + 1000000 := by
        change oddSqStepTimeBound M a₀ hi p ≤ _
        simp only [oddSqStepTimeBound, hnotlt, ↓reduceIte]; rfl
      have hValL : (natEnc (hi * hi * p)).length ≤ 2 * (natEnc hi).length + (natEnc p).length := by
        have := natEnc_length_mul_le hi hi; have := natEnc_length_mul_le (hi * hi) p; omega
      have hSingL : (natListEnc [hi * hi * p]).length ≤ 4 * (natEnc hi).length + 2 * (natEnc p).length + 2 := by
        rw [natListEnc_length_eq]
        simp only [gapStreamBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ← natEnc_eq_scNatEnc]
        omega
      by_cases h2 : hi < a₀ + 2
      · have hfn : oddSqStepFn ((a₀, hi), p) = .inr [hi * hi * p] := by simp [oddSqStepFn, hnotlt, h2]
        rw [hfn]; dsimp only [B, L]; omega
      · have hfn : oddSqStepFn ((a₀, hi), p) = .inl ([hi * hi * p], ((a₀, hi - 2), p)) := by simp [oddSqStepFn, hnotlt, h2]
        have hhi2Len : (natEnc (hi - 2)).length ≤ (natEnc hi).length := natEnc_length_sub_le hi 2
        have hNextL : (oddSqInEnc ((a₀, hi - 2), p)).length ≤ 5 * L + 6 := by
          dsimp only [oddSqInEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only [L]; omega
        rw [hfn]; dsimp only [B, L]; omega
    unfold oddSqTimeSumGen oddSqDownList
    simp only [hnotlt, ↓reduceIte]
    by_cases h2 : hi < a₀ + 2
    · simp only [h2, ↓reduceIte, List.length_singleton, Nat.one_mul]; exact hstep
    · simp only [h2, ↓reduceIte, List.length_append, List.length_singleton]
      have hrec0 := ih a₀ (hi - 2) p (by omega)
      dsimp only at hrec0
      have hhi2Len : (natEnc (hi - 2)).length ≤ (natEnc hi).length := natEnc_length_sub_le hi 2
      have hBmono : 4000 * mulTimeBound M (2 * (natEnc (hi - 2)).length + (natEnc p).length + 2) +
          2100000 * ((natEnc a₀).length + (natEnc (hi - 2)).length + (natEnc p).length + 1) + 2100000 ≤ B := by
        have hm := mulTimeBound_mono M (show 2 * (natEnc (hi - 2)).length + (natEnc p).length + 2 ≤ W by dsimp only [W]; omega)
        dsimp only [B, L]; omega
      have hrec : oddSqTimeSumGen (oddSqStepTimeOf M) a₀ (hi - 2) p k ≤ (oddSqDownList a₀ (hi - 2) p k).length * B :=
        le_trans hrec0 (Nat.mul_le_mul_left _ hBmono)
      have hsum : B + (oddSqDownList a₀ (hi - 2) p k).length * B =
          ((oddSqDownList a₀ (hi - 2) p k).length + 1) * B := by ring
      dsimp only [B] at hstep hrec hsum ⊢
      linarith only [hstep, hrec, hsum]

private lemma oddSqSpaceMaxGen_le_of_le (M : MulOracle) :
    ∀ (k a₀ hi p : ℕ), a₀ ≤ hi →
      let L := (natEnc a₀).length + (natEnc hi).length + (natEnc p).length + 1
      let W := 2 * (natEnc hi).length + (natEnc p).length + 2
      oddSqSpaceMaxGen (fun z => (tmOddSqStep M).spaceOf z) a₀ hi p k ≤
        10 * mulSpaceBound M W + 4000 * L + 4000 := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; simp [oddSqSpaceMaxGen]
  | succ k ih =>
    intro a₀ hi p hle
    dsimp only
    set L := (natEnc a₀).length + (natEnc hi).length + (natEnc p).length + 1
    set W := 2 * (natEnc hi).length + (natEnc p).length + 2
    have hnotlt : ¬ hi < a₀ := by omega
    have hstep : (tmOddSqStep M).spaceOf ((a₀, hi), p) ≤ 10 * mulSpaceBound M W + 4000 * L + 4000 := by
      change oddSqStepSpaceBound M a₀ hi p ≤ _
      simp only [oddSqStepSpaceBound, hnotlt, ↓reduceIte]; rfl
    unfold oddSqSpaceMaxGen
    simp only [hnotlt, ↓reduceIte]
    by_cases h2 : hi < a₀ + 2
    · simp only [h2, ↓reduceIte]; exact hstep
    · simp only [h2, ↓reduceIte]
      have hrec0 := ih a₀ (hi - 2) p (by omega)
      dsimp only at hrec0
      have hhi2Len : (natEnc (hi - 2)).length ≤ (natEnc hi).length := natEnc_length_sub_le hi 2
      have hm : mulSpaceBound M (2 * (natEnc (hi - 2)).length + (natEnc p).length + 2) ≤ mulSpaceBound M W := by
        unfold mulSpaceBound
        have h1 := Nat.mul_le_mul_right (maxPushCount M.tm)
          (mulTimeBound_mono M (show 2 * (natEnc (hi - 2)).length + (natEnc p).length + 2 ≤ W by dsimp only [W]; omega))
        dsimp only [W] at h1 ⊢; linarith only [h1, hhi2Len]
      refine max_le hstep (le_trans hrec0 ?_)
      dsimp only [L]; omega

private lemma natListEnc_oddRangeAux_map_length_le :
    ∀ (k a aHi p : ℕ),
      (natListEnc ((oddRangeAux a aHi k).map (fun x => x * x * p))).length ≤
        (oddRangeAux a aHi k).length * (4 * (natEnc aHi).length + 2 * (natEnc p).length + 2) := by
  intro k
  induction k with
  | zero => intro _ _ _; simp [oddRangeAux, natListEnc, listBitEnc]
  | succ k ih =>
    intro a aHi p
    unfold oddRangeAux
    split_ifs with hle
    · simp only [List.map_cons, List.length_cons]
      rw [natListEnc_length_eq]
      simp only [gapStreamBits, List.map_cons, List.sum_cons, ← natEnc_eq_scNatEnc]
      have haLen : (natEnc a).length ≤ (natEnc aHi).length := natEnc_length_mono hle
      have hValL : (natEnc (a * a * p)).length ≤ 2 * (natEnc aHi).length + (natEnc p).length := by
        have := natEnc_length_mul_le a a; have := natEnc_length_mul_le (a * a) p; omega
      have hrec := ih (a + 2) aHi p
      rw [natListEnc_length_eq] at hrec
      dsimp only [gapStreamBits] at hrec
      have hmul : ((oddRangeAux (a + 2) aHi k).length + 1) * (4 * (natEnc aHi).length + 2 * (natEnc p).length + 2) =
          (oddRangeAux (a + 2) aHi k).length * (4 * (natEnc aHi).length + 2 * (natEnc p).length + 2) +
            (4 * (natEnc aHi).length + 2 * (natEnc p).length + 2) := by ring
      linarith only [hValL, hrec, hmul]
    · simp [natListEnc, listBitEnc]

private noncomputable def tmOddSqMultsAuxRaw (M : MulOracle) :
    TM2Spec oddSqInEnc (listBitEnc natEnc)
      (fun z => oddSqDownList z.1.1 z.1.2 z.2 ((z.1.2 - z.1.1) / 2 + 1)) :=
  @tmStreamBit ((ℕ × ℕ) × ℕ) ℕ oddSqInEnc natEnc oddSqStepFn
    (fun z => oddSqDownList z.1.1 z.1.2 z.2 ((z.1.2 - z.1.1) / 2 + 1))
    (tmOddSqStep M)
    (fun z => oddSqTimeSumGen (oddSqStepTimeOf M) z.1.1 z.1.2 z.2 ((z.1.2 - z.1.1) / 2 + 1))
    (fun z => oddSqSpaceMaxGen (fun w => (tmOddSqStep M).spaceOf w) z.1.1 z.1.2 z.2 ((z.1.2 - z.1.1) / 2 + 1))
    (fun ⟨⟨a₀, hi⟩, p⟩ => by
      refine ⟨oddSqTimeSumGen (oddSqStepTimeOf M) a₀ hi p ((hi - a₀) / 2 + 1),
              oddSqSpaceMaxGen (fun w => (tmOddSqStep M).spaceOf w) a₀ hi p ((hi - a₀) / 2 + 1),
              le_rfl, le_rfl, ?_⟩
      refine bitStreamTrace_congr_time (fun z => ?_)
        (oddSqStep_traceGen (oddSqStepTimeOf M) (fun w => (tmOddSqStep M).spaceOf w)
          ((hi - a₀) / 2 + 1) a₀ hi p (by omega) (by omega))
      dsimp only [oddSqStepTimeOf]
      generalize oddSqStepFn z = v
      rcases v with ⟨ch, z'⟩ | ch <;> rfl)

/-- Sealed machine computing `(oddRange aLo aHi).map (fun a => a * a * p)`. -/
noncomputable def tmOddSqMults (M : MulOracle) :
    TM2Spec oddSqInEnc natListEnc (fun z => (oddRange z.1.1 z.1.2).map (fun a => a * a * z.2)) := by
  let mLoHi : TM2Spec oddSqInEnc nat2Enc (fun z => z.1) := TM2Spec.fst _ _
  let mP : TM2Spec oddSqInEnc natEnc (fun z => z.2) := TM2Spec.snd _ _
  let mLo : TM2Spec oddSqInEnc natEnc (fun z => z.1.1) := TM2Spec.comp mLoHi (TM2Spec.fst _ _)
  let mHi : TM2Spec oddSqInEnc natEnc (fun z => z.1.2) := TM2Spec.comp mLoHi (TM2Spec.snd _ _)
  let mA0 : TM2Spec oddSqInEnc natEnc (fun z => oddStart z.1.1) := TM2Spec.comp mLo tmOddStart
  let mHiOdd : TM2Spec oddSqInEnc natEnc (fun z => oddHi z.1.2) := TM2Spec.comp mHi tmOddHi
  let mTest : TM2Spec oddSqInEnc boolBitEnc (fun z => decide (oddStart z.1.1 ≤ z.1.2)) :=
    TM2Spec.comp (TM2Spec.pair mA0 mHi) tmNatLe
  let mRun : TM2Spec oddSqInEnc (listBitEnc natEnc)
      (fun z => oddSqDownList (oddStart z.1.1) (oddHi z.1.2) z.2 ((oddHi z.1.2 - oddStart z.1.1) / 2 + 1)) :=
    TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mA0 mHiOdd) mP) (tmOddSqMultsAuxRaw M)
  let mFull := TM2Spec.cond mTest mRun (tmListNil oddSqInEnc natEnc)
  refine mFull.weaken (fun z => by
      dsimp only [mFull, mTest, mRun, oddRange]
      by_cases h : oddStart z.1.1 ≤ z.1.2
      · simp only [decide_eq_true h, ↓reduceIte]
        have hoddA : Odd (oddStart z.1.1) := oddStart_odd z.1.1
        have hpar : oddStart z.1.1 % 2 = oddHi z.1.2 % 2 := by
          rcases hoddA with ⟨m, hm⟩; unfold oddHi; split_ifs <;> omega
        rw [oddSqDownList_eq_oddRangeAux _ _ _ _ hpar (by omega), ← oddRangeAux_eq_oddHi _ _ hoddA h]
        simp only [h, ↓reduceIte]
      · simp [h])
    (fun z =>
      let L := (natEnc z.1.1).length + (natEnc z.1.2).length + (natEnc z.2).length + 1
      let W := 2 * (natEnc z.1.2).length + (natEnc z.2).length + 2
      ((oddRange z.1.1 z.1.2).length + 1) * (16000 * mulTimeBound M W + 30000000 * L))
    (fun z =>
      let L := (natEnc z.1.1).length + (natEnc z.1.2).length + (natEnc z.2).length + 1
      let W := 2 * (natEnc z.1.2).length + (natEnc z.2).length + 2
      20 * mulSpaceBound M W + 20000 * L + 40 * (oddRange z.1.1 z.1.2).length * L)
    (fun ⟨⟨aLo, aHi⟩, p⟩ => ?_)
    (fun ⟨⟨aLo, aHi⟩, p⟩ => ?_)
  · set L := (natEnc aLo).length + (natEnc aHi).length + (natEnc p).length + 1
    set W := 2 * (natEnc aHi).length + (natEnc p).length + 2
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hloL : (natEnc aLo).length ≤ L := by dsimp only [L]; omega
    have hhiL : (natEnc aHi).length ≤ L := by dsimp only [L]; omega
    have hpL : (natEnc p).length ≤ L := by dsimp only [L]; omega
    have hA0Len : (natEnc (oddStart aLo)).length ≤ (natEnc aLo).length + 1 := by
      unfold oddStart; split_ifs
      · omega
      · by_cases h0 : aLo = 0
        · subst h0; simp [natEnc_length_zero, natEnc_length_one]
        · have hpos : 1 ≤ (natEnc aLo).length := by
            have h1 : 1 ≤ aLo := Nat.pos_of_ne_zero h0
            have := natEnc_length_mono h1; rw [natEnc_length_one] at this; omega
          have h1 := natEnc_length_add_le aLo 1; rw [natEnc_length_one] at h1; omega
    have hHiOddLen : (natEnc (oddHi aHi)).length ≤ (natEnc aHi).length :=
      natEnc_length_mono (by unfold oddHi; split_ifs <;> omega)
    have hLoHiL : (nat2Enc (aLo, aHi)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (oddSqInEnc ((aLo, aHi), p)).length ≤ 5 * L + 6 := by
      dsimp only [oddSqInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLoHi : mLoHi.timeOf ((aLo, aHi), p) ≤ 15 * L + 25 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hP : mP.timeOf ((aLo, aHi), p) ≤ 15 * L + 25 := by
      dsimp only [mP]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hLo : mLo.timeOf ((aLo, aHi), p) ≤ 100 * L + 160 := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf (aLo, aHi) ≤ 6 * L + 10 := by rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((aLo, aHi), p) hLoHi hf) ?_; dsimp only; omega
    have hHi : mHi.timeOf ((aLo, aHi), p) ≤ 100 * L + 160 := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf (aLo, aHi) ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mLoHi _ ((aLo, aHi), p) hLoHi hs) ?_; dsimp only; omega
    have hA0 : mA0.timeOf ((aLo, aHi), p) ≤ 1000 * L + 2200 := by
      have hs : tmOddStart.timeOf aLo ≤ 320 * (L + 1) + 500 := by have := tmOddStart_timeOf_le aLo; omega
      refine le_trans (ae_comp_time mLo tmOddStart ((aLo, aHi), p) hLo hs) ?_; dsimp only; omega
    have hHiOdd : mHiOdd.timeOf ((aLo, aHi), p) ≤ 1200 * L + 2600 := by
      have hs : tmOddHi.timeOf aHi ≤ 400 * (L + 1) + 600 := by have := tmOddHi_timeOf_le aHi; omega
      refine le_trans (ae_comp_time mHi tmOddHi ((aLo, aHi), p) hHi hs) ?_; dsimp only; omega
    have hTest : mTest.timeOf ((aLo, aHi), p) ≤ 5000 * L + 10000 := by
      have hp := ae_pair_time mA0 mHi ((aLo, aHi), p) hA0 hHi
      have hle' : tmNatLe.timeOf (oddStart aLo, aHi) ≤ 18 * L + 40 := by
        have := tmNatLe_timeOf_le (oddStart aLo, aHi); dsimp only at this; omega
      refine le_trans (ae_comp_time _ tmNatLe ((aLo, aHi), p) hp hle') ?_
      simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
    by_cases hle : oddStart aLo ≤ aHi
    · have hdec : decide (oddStart aLo ≤ aHi) = true := decide_eq_true hle
      have hoddA : Odd (oddStart aLo) := oddStart_odd aLo
      have hleOdd : oddStart aLo ≤ oddHi aHi := by rcases hoddA with ⟨m, hm⟩; unfold oddHi; split_ifs <;> omega
      have hpar : oddStart aLo % 2 = oddHi aHi % 2 := by rcases hoddA with ⟨m, hm⟩; unfold oddHi; split_ifs <;> omega
      have hdown : oddSqDownList (oddStart aLo) (oddHi aHi) p ((oddHi aHi - oddStart aLo) / 2 + 1) =
          (oddRange aLo aHi).map (fun a => a * a * p) := by
        rw [oddSqDownList_eq_oddRangeAux _ _ _ _ hpar (by omega), ← oddRangeAux_eq_oddHi _ _ hoddA hle]
        simp [oddRange, hle]
      set cnt := (oddRange aLo aHi).length
      have hDownLen : (oddSqDownList (oddStart aLo) (oddHi aHi) p ((oddHi aHi - oddStart aLo) / 2 + 1)).length = cnt := by
        rw [hdown, List.length_map]
      have hOutL : (listBitEnc natEnc (oddSqDownList (oddStart aLo) (oddHi aHi) p ((oddHi aHi - oddStart aLo) / 2 + 1))).length ≤
          4 * (cnt * L) := by
        change (natListEnc _).length ≤ _
        rw [hdown]; simp only [oddRange, hle, ↓reduceIte]
        have h1 := natListEnc_oddRangeAux_map_length_le ((aHi - oddStart aLo) / 2 + 1) (oddStart aLo) aHi p
        have h2 : 4 * (natEnc aHi).length + 2 * (natEnc p).length + 2 ≤ 4 * L := by dsimp only [L]; omega
        have h3 := le_trans h1 (Nat.mul_le_mul_left _ h2)
        have hlen : (oddRangeAux (oddStart aLo) aHi ((aHi - oddStart aLo) / 2 + 1)).length = cnt := by
          simp [cnt, oddRange, hle]
        rw [hlen] at h3
        have h4 : cnt * (4 * L) = 4 * (cnt * L) := by ring
        linarith only [h3, h4]
      have hAux : (tmOddSqMultsAuxRaw M).timeOf ((oddStart aLo, oddHi aHi), p) ≤
          4000 * (cnt * mulTimeBound M W) + 6500000 * (cnt * L) + 50 * L + 100 := by
        unfold tmOddSqMultsAuxRaw
        rw [tmStreamBit_timeOf]; dsimp only
        have hsum := oddSqTimeSumGen_le_of_le M ((oddHi aHi - oddStart aLo) / 2 + 1) (oddStart aLo) (oddHi aHi) p hleOdd
        dsimp only at hsum; rw [hDownLen] at hsum
        have hm := mulTimeBound_mono M (show 2 * (natEnc (oddHi aHi)).length + (natEnc p).length + 2 ≤ W by dsimp only [W]; omega)
        have hB2 : 4000 * mulTimeBound M (2 * (natEnc (oddHi aHi)).length + (natEnc p).length + 2) +
            2100000 * ((natEnc (oddStart aLo)).length + (natEnc (oddHi aHi)).length + (natEnc p).length + 1) + 2100000 ≤
            4000 * mulTimeBound M W + 6500000 * L := by
          have hLsum : (natEnc (oddStart aLo)).length + (natEnc (oddHi aHi)).length + (natEnc p).length + 1 ≤ L + 1 := by
            dsimp only [L] at *; omega
          linarith only [hm, hLsum, hL1]
        have hsum2 : oddSqTimeSumGen (oddSqStepTimeOf M) (oddStart aLo) (oddHi aHi) p ((oddHi aHi - oddStart aLo) / 2 + 1) ≤
            4000 * (cnt * mulTimeBound M W) + 6500000 * (cnt * L) := by
          have := le_trans hsum (Nat.mul_le_mul_left cnt hB2)
          have hring : cnt * (4000 * mulTimeBound M W + 6500000 * L) =
              4000 * (cnt * mulTimeBound M W) + 6500000 * (cnt * L) := by ring
          linarith only [this, hring]
        have hInAux : (oddSqInEnc ((oddStart aLo, oddHi aHi), p)).length ≤ 6 * L + 10 := by
          dsimp only [oddSqInEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
        omega
      have hRun : mRun.timeOf ((aLo, aHi), p) ≤
          8000 * (cnt * mulTimeBound M W) + 13100000 * (cnt * L) + 80000 * L := by
        have hp1 := ae_pair_time mA0 mHiOdd ((aLo, aHi), p) hA0 hHiOdd
        have hp2 := ae_pair_time _ mP ((aLo, aHi), p) hp1 hP
        refine le_trans (ae_comp_time _ (tmOddSqMultsAuxRaw M) ((aLo, aHi), p) hp2 hAux) ?_
        simp only [oddSqInEnc, nat2Enc, pairBitEnc_length]
        have h0c : 0 ≤ cnt * L := Nat.zero_le _
        have h0m : 0 ≤ cnt * mulTimeBound M W := Nat.zero_le _
        linarith only [hloL, hhiL, hpL, hA0Len, hHiOddLen, hOutL, hL1, h0c, h0m]
      refine le_trans (ae_cond_time mTest mRun (tmListNil oddSqInEnc natEnc) ((aLo, aHi), p) hTest
        (tBranch := 8000 * (cnt * mulTimeBound M W) + 13100000 * (cnt * L) + 80000 * L)
        (by simp only [hdec, ↓reduceIte]; exact hRun)) ?_
      simp only [hdec, ↓reduceIte]
      have hGoal : (cnt + 1) * (16000 * mulTimeBound M W + 30000000 * L) =
          16000 * (cnt * mulTimeBound M W) + 30000000 * (cnt * L) + (16000 * mulTimeBound M W + 30000000 * L) := by ring
      have h0c : 0 ≤ cnt * L := Nat.zero_le _
      have h0m : 0 ≤ cnt * mulTimeBound M W := Nat.zero_le _
      dsimp only [cnt, W] at hOutL hGoal h0c h0m ⊢
      linarith only [hInL, hOutL, hL1, hGoal, h0c, h0m]
    · have hdec : decide (oddStart aLo ≤ aHi) = false := decide_eq_false hle
      have hodd : oddRange aLo aHi = [] := by simp [oddRange, hle]
      have hnil : (tmListNil oddSqInEnc natEnc).timeOf ((aLo, aHi), p) ≤ 12 * L + 20 := by
        have := tmListNil_timeOf_le oddSqInEnc natEnc ((aLo, aHi), p); omega
      refine le_trans (ae_cond_time mTest mRun (tmListNil oddSqInEnc natEnc) ((aLo, aHi), p) hTest
        (tBranch := 12 * L + 20)
        (by simp only [hdec, Bool.false_eq_true, ↓reduceIte]; exact hnil)) ?_
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hodd, List.length_nil, listBitEnc]
      have h0m : 0 ≤ mulTimeBound M W := Nat.zero_le _
      dsimp only [W] at h0m ⊢
      linarith only [hInL, hL1, h0m]
  · set L := (natEnc aLo).length + (natEnc aHi).length + (natEnc p).length + 1
    set W := 2 * (natEnc aHi).length + (natEnc p).length + 2
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hloL : (natEnc aLo).length ≤ L := by dsimp only [L]; omega
    have hhiL : (natEnc aHi).length ≤ L := by dsimp only [L]; omega
    have hpL : (natEnc p).length ≤ L := by dsimp only [L]; omega
    have hA0Len : (natEnc (oddStart aLo)).length ≤ (natEnc aLo).length + 1 := by
      unfold oddStart; split_ifs
      · omega
      · by_cases h0 : aLo = 0
        · subst h0; simp [natEnc_length_zero, natEnc_length_one]
        · have hpos : 1 ≤ (natEnc aLo).length := by
            have h1 : 1 ≤ aLo := Nat.pos_of_ne_zero h0
            have := natEnc_length_mono h1; rw [natEnc_length_one] at this; omega
          have h1 := natEnc_length_add_le aLo 1; rw [natEnc_length_one] at h1; omega
    have hHiOddLen : (natEnc (oddHi aHi)).length ≤ (natEnc aHi).length :=
      natEnc_length_mono (by unfold oddHi; split_ifs <;> omega)
    have hLoHiL : (nat2Enc (aLo, aHi)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (oddSqInEnc ((aLo, aHi), p)).length ≤ 5 * L + 6 := by
      dsimp only [oddSqInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hLoHi : mLoHi.spaceOf ((aLo, aHi), p) ≤ 12 * L + 20 := by
      dsimp only [mLoHi]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hP : mP.spaceOf ((aLo, aHi), p) ≤ 12 * L + 20 := by
      dsimp only [mP]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hLo : mLo.spaceOf ((aLo, aHi), p) ≤ 40 * L + 60 := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf (aLo, aHi) ≤ 6 * L + 5 := by rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((aLo, aHi), p) hLoHi hf) ?_; dsimp only; omega
    have hHi : mHi.spaceOf ((aLo, aHi), p) ≤ 40 * L + 60 := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf (aLo, aHi) ≤ 6 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mLoHi _ ((aLo, aHi), p) hLoHi hs) ?_; dsimp only; omega
    have hA0 : mA0.spaceOf ((aLo, aHi), p) ≤ 140 * L + 180 := by
      have hs : tmOddStart.spaceOf aLo ≤ 40 * (L + 1) + 40 := by have := tmOddStart_spaceOf_le aLo; omega
      refine le_trans (ae_comp_space mLo tmOddStart ((aLo, aHi), p) hLo hs) ?_; dsimp only; omega
    have hHiOdd : mHiOdd.spaceOf ((aLo, aHi), p) ≤ 160 * L + 220 := by
      have hs : tmOddHi.spaceOf aHi ≤ 60 * (L + 1) + 60 := by have := tmOddHi_spaceOf_le aHi; omega
      refine le_trans (ae_comp_space mHi tmOddHi ((aLo, aHi), p) hHi hs) ?_; dsimp only; omega
    have hTest : mTest.spaceOf ((aLo, aHi), p) ≤ 300 * L + 400 := by
      have hp := ae_pair_space mA0 mHi ((aLo, aHi), p) hA0 hHi
      have hle' : tmNatLe.spaceOf (oddStart aLo, aHi) ≤ 15 * L + 30 := by
        have := tmNatLe_spaceOf_le (oddStart aLo, aHi); dsimp only at this; omega
      refine le_trans (ae_comp_space _ tmNatLe ((aLo, aHi), p) hp hle') ?_
      simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
    by_cases hle : oddStart aLo ≤ aHi
    · have hdec : decide (oddStart aLo ≤ aHi) = true := decide_eq_true hle
      have hoddA : Odd (oddStart aLo) := oddStart_odd aLo
      have hleOdd : oddStart aLo ≤ oddHi aHi := by rcases hoddA with ⟨m, hm⟩; unfold oddHi; split_ifs <;> omega
      have hpar : oddStart aLo % 2 = oddHi aHi % 2 := by rcases hoddA with ⟨m, hm⟩; unfold oddHi; split_ifs <;> omega
      have hdown : oddSqDownList (oddStart aLo) (oddHi aHi) p ((oddHi aHi - oddStart aLo) / 2 + 1) =
          (oddRange aLo aHi).map (fun a => a * a * p) := by
        rw [oddSqDownList_eq_oddRangeAux _ _ _ _ hpar (by omega), ← oddRangeAux_eq_oddHi _ _ hoddA hle]
        simp [oddRange, hle]
      set cnt := (oddRange aLo aHi).length
      have hOutL : (listBitEnc natEnc (oddSqDownList (oddStart aLo) (oddHi aHi) p ((oddHi aHi - oddStart aLo) / 2 + 1))).length ≤
          4 * (cnt * L) := by
        change (natListEnc _).length ≤ _
        rw [hdown]; simp only [oddRange, hle, ↓reduceIte]
        have h1 := natListEnc_oddRangeAux_map_length_le ((aHi - oddStart aLo) / 2 + 1) (oddStart aLo) aHi p
        have h2 : 4 * (natEnc aHi).length + 2 * (natEnc p).length + 2 ≤ 4 * L := by dsimp only [L]; omega
        have h3 := le_trans h1 (Nat.mul_le_mul_left _ h2)
        have hlen : (oddRangeAux (oddStart aLo) aHi ((aHi - oddStart aLo) / 2 + 1)).length = cnt := by
          simp [cnt, oddRange, hle]
        rw [hlen] at h3
        have h4 : cnt * (4 * L) = 4 * (cnt * L) := by ring
        linarith only [h3, h4]
      have hAux : (tmOddSqMultsAuxRaw M).spaceOf ((oddStart aLo, oddHi aHi), p) ≤
          10 * mulSpaceBound M W + 12500 * L + 12 * (cnt * L) := by
        unfold tmOddSqMultsAuxRaw
        rw [tmStreamBit_spaceOf]; dsimp only
        have hmax := oddSqSpaceMaxGen_le_of_le M ((oddHi aHi - oddStart aLo) / 2 + 1) (oddStart aLo) (oddHi aHi) p hleOdd
        dsimp only at hmax
        have hm : mulSpaceBound M (2 * (natEnc (oddHi aHi)).length + (natEnc p).length + 2) ≤ mulSpaceBound M W := by
          unfold mulSpaceBound
          have h1 := Nat.mul_le_mul_right (maxPushCount M.tm)
            (mulTimeBound_mono M (show 2 * (natEnc (oddHi aHi)).length + (natEnc p).length + 2 ≤ W by dsimp only [W]; omega))
          dsimp only [W] at h1 ⊢; linarith only [h1, hHiOddLen]
        have hLsum : (natEnc (oddStart aLo)).length + (natEnc (oddHi aHi)).length + (natEnc p).length + 1 ≤ L + 1 := by
          dsimp only [L] at *; omega
        have hInAux : (oddSqInEnc ((oddStart aLo, oddHi aHi), p)).length ≤ 6 * L + 10 := by
          dsimp only [oddSqInEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
        have hmx : max (oddSqSpaceMaxGen (fun w => (tmOddSqStep M).spaceOf w) (oddStart aLo) (oddHi aHi) p ((oddHi aHi - oddStart aLo) / 2 + 1))
            (oddSqInEnc ((oddStart aLo, oddHi aHi), p)).length ≤
            oddSqSpaceMaxGen (fun w => (tmOddSqStep M).spaceOf w) (oddStart aLo) (oddHi aHi) p ((oddHi aHi - oddStart aLo) / 2 + 1) +
            (oddSqInEnc ((oddStart aLo, oddHi aHi), p)).length := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        have h0c : 0 ≤ cnt * L := Nat.zero_le _
        linarith only [hmax, hm, hLsum, hInAux, hmx, hOutL, hL1, h0c]
      have hRun : mRun.spaceOf ((aLo, aHi), p) ≤
          10 * mulSpaceBound M W + 15000 * L + 25 * (cnt * L) := by
        have hp1 := ae_pair_space mA0 mHiOdd ((aLo, aHi), p) hA0 hHiOdd
        have hp2 := ae_pair_space _ mP ((aLo, aHi), p) hp1 hP
        refine le_trans (ae_comp_space _ (tmOddSqMultsAuxRaw M) ((aLo, aHi), p) hp2 hAux) ?_
        simp only [oddSqInEnc, nat2Enc, pairBitEnc_length]
        have h0c : 0 ≤ cnt * L := Nat.zero_le _
        linarith only [hloL, hhiL, hpL, hA0Len, hHiOddLen, hOutL, hL1, h0c]
      refine le_trans (ae_cond_space mTest mRun (tmListNil oddSqInEnc natEnc) ((aLo, aHi), p) hTest
        (sBranch := 10 * mulSpaceBound M W + 15000 * L + 25 * (cnt * L))
        (by simp only [hdec, ↓reduceIte]; exact hRun)) ?_
      simp only [hdec, ↓reduceIte]
      have h0c : 0 ≤ cnt * L := Nat.zero_le _
      have h30 : 40 * cnt * L = 40 * (cnt * L) := by ring
      dsimp only [cnt, W] at hOutL h0c h30 ⊢
      linarith only [hInL, hOutL, hL1, h0c, h30]
    · have hdec : decide (oddStart aLo ≤ aHi) = false := decide_eq_false hle
      have hodd : oddRange aLo aHi = [] := by simp [oddRange, hle]
      have hnil : (tmListNil oddSqInEnc natEnc).spaceOf ((aLo, aHi), p) ≤ 6 * L + 12 := by
        have := tmListNil_spaceOf_le oddSqInEnc natEnc ((aLo, aHi), p); omega
      refine le_trans (ae_cond_space mTest mRun (tmListNil oddSqInEnc natEnc) ((aLo, aHi), p) hTest
        (sBranch := 6 * L + 12)
        (by simp only [hdec, Bool.false_eq_true, ↓reduceIte]; exact hnil)) ?_
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hodd, List.length_nil, listBitEnc]
      have h0m : 0 ≤ mulSpaceBound M W := Nat.zero_le _
      dsimp only [W] at h0m ⊢
      linarith only [hInL, hL1, h0m]

/-- Input encoding for `tmLargeMultsForPrime`: `((bCut, (X, X')), p)`. -/
abbrev largePrimeInEnc : ((ℕ × (ℕ × ℕ)) × ℕ) → List Bool :=
  pairBitEnc (pairBitEnc natEnc nat2Enc) natEnc

/-- Helper machine computing the `a`-range endpoints `((aLo, aHi), p)` for `largeMultsForPrime`. -/
private noncomputable def tmLargeBounds (M : MulOracle) :
    TM2Spec largePrimeInEnc oddSqInEnc
      (fun q => ((max (q.1.1 + 1) (ceilSqrt (ceilDiv q.1.2.1 q.2)), Nat.sqrt ((q.1.2.2 - 1) / q.2)), q.2)) := by
  let mCtx : TM2Spec largePrimeInEnc (pairBitEnc natEnc nat2Enc) (fun q => q.1) := TM2Spec.fst _ _
  let mP : TM2Spec largePrimeInEnc natEnc (fun q => q.2) := TM2Spec.snd _ _
  let mB : TM2Spec largePrimeInEnc natEnc (fun q => q.1.1) := TM2Spec.comp mCtx (TM2Spec.fst _ _)
  let mXX' : TM2Spec largePrimeInEnc nat2Enc (fun q => q.1.2) := TM2Spec.comp mCtx (TM2Spec.snd _ _)
  let mX : TM2Spec largePrimeInEnc natEnc (fun q => q.1.2.1) := TM2Spec.comp mXX' (TM2Spec.fst _ _)
  let mX' : TM2Spec largePrimeInEnc natEnc (fun q => q.1.2.2) := TM2Spec.comp mXX' (TM2Spec.snd _ _)
  let mB1 := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.const largePrimeInEnc natEnc 1)) tmNatAdd
  let mQlo : TM2Spec largePrimeInEnc natEnc (fun q => ceilDiv q.1.2.1 q.2) :=
    TM2Spec.comp (TM2Spec.pair mX mP) tmCeilDiv
  let mCSq : TM2Spec largePrimeInEnc natEnc (fun q => ceilSqrt (ceilDiv q.1.2.1 q.2)) :=
    TM2Spec.comp mQlo (tmCeilSqrt M)
  let mALo : TM2Spec largePrimeInEnc natEnc (fun q => max (q.1.1 + 1) (ceilSqrt (ceilDiv q.1.2.1 q.2))) :=
    TM2Spec.comp (TM2Spec.pair mB1 mCSq) tmMaxNat
  let mX'1 := TM2Spec.comp (TM2Spec.pair mX' (TM2Spec.const largePrimeInEnc natEnc 1)) tmNatSub
  let mQhi : TM2Spec largePrimeInEnc natEnc (fun q => (q.1.2.2 - 1) / q.2) :=
    TM2Spec.comp (TM2Spec.pair mX'1 mP) tmNatDiv
  let mAHi : TM2Spec largePrimeInEnc natEnc (fun q => Nat.sqrt ((q.1.2.2 - 1) / q.2)) :=
    TM2Spec.comp mQhi tmNatISqrt
  let mFull : TM2Spec largePrimeInEnc oddSqInEnc
      (fun q => ((max (q.1.1 + 1) (ceilSqrt (ceilDiv q.1.2.1 q.2)), Nat.sqrt ((q.1.2.2 - 1) / q.2)), q.2)) :=
    TM2Spec.pair (TM2Spec.pair mALo mAHi) mP
  refine mFull.weaken (fun _ => rfl)
    (fun q =>
      let L := (natEnc q.1.1).length + (natEnc q.1.2.1).length + (natEnc q.1.2.2).length + (natEnc q.2).length + 1
      8000000000000 * L ^ 2 + 2500 * mulTimeBound M (2 * L))
    (fun q =>
      let L := (natEnc q.1.1).length + (natEnc q.1.2.1).length + (natEnc q.1.2.2).length + (natEnc q.2).length + 1
      1000000 * L + 2 * mulSpaceBound M (2 * L))
    (fun ⟨⟨bCut, ⟨X, X'⟩⟩, p⟩ => ?_)
    (fun ⟨⟨bCut, ⟨X, X'⟩⟩, p⟩ => ?_)
  · set L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + (natEnc p).length + 1
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hpL : (natEnc p).length ≤ L := by dsimp only [L]; omega
    have hXX'L : (nat2Enc (X, X')).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hCtxL : (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (largePrimeInEnc ((bCut, (X, X')), p)).length ≤ 9 * L + 10 := by
      dsimp only [largePrimeInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hB1Len : (natEnc (bCut + 1)).length ≤ L + 1 := by
      have := natEnc_length_add_le bCut 1; rw [natEnc_length_one] at this; omega
    have hQloLen : (natEnc (ceilDiv X p)).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X p)) hXL
    have hCSqLen : (natEnc (ceilSqrt (ceilDiv X p))).length ≤ L + 1 := by
      have h1 : ceilSqrt (ceilDiv X p) ≤ ceilDiv X p + 1 := by
        unfold ceilSqrt; dsimp only; split_ifs
        · have := Nat.sqrt_le_self (ceilDiv X p); omega
        · have := Nat.sqrt_le_self (ceilDiv X p); omega
      have h2 := natEnc_length_mono h1
      have h3 := natEnc_length_add_le (ceilDiv X p) 1
      rw [natEnc_length_one] at h3; omega
    have hALoLen : (natEnc (max (bCut + 1) (ceilSqrt (ceilDiv X p)))).length ≤ L + 1 := by
      rcases max_choice (bCut + 1) (ceilSqrt (ceilDiv X p)) with h | h <;> rw [h] <;> omega
    have hX'1Len : (natEnc (X' - 1)).length ≤ L := le_trans (natEnc_length_sub_le X' 1) hX'L
    have hQhiLen : (natEnc ((X' - 1) / p)).length ≤ L :=
      le_trans (natEnc_length_mono (Nat.div_le_self (X' - 1) p)) hX'1Len
    have hAHiLen : (natEnc (Nat.sqrt ((X' - 1) / p))).length ≤ L :=
      le_trans (natEnc_length_mono (Nat.sqrt_le_self _)) hQhiLen
    have hCtx : mCtx.timeOf ((bCut, (X, X')), p) ≤ 25 * L + 35 := by
      dsimp only [mCtx]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hP : mP.timeOf ((bCut, (X, X')), p) ≤ 25 * L + 35 := by
      dsimp only [mP]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hB : mB.timeOf ((bCut, (X, X')), p) ≤ 150 * L + 200 := by
      have hf : (TM2Spec.fst natEnc nat2Enc).timeOf (bCut, (X, X')) ≤ 12 * L + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mCtx _ ((bCut, (X, X')), p) hCtx hf) ?_; dsimp only; omega
    have hXX' : mXX'.timeOf ((bCut, (X, X')), p) ≤ 150 * L + 200 := by
      have hs : (TM2Spec.snd natEnc nat2Enc).timeOf (bCut, (X, X')) ≤ 12 * L + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mCtx _ ((bCut, (X, X')), p) hCtx hs) ?_; dsimp only; omega
    have hX : mX.timeOf ((bCut, (X, X')), p) ≤ 400 * L + 500 := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf (X, X') ≤ 6 * L + 10 := by rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mXX' _ ((bCut, (X, X')), p) hXX' hf) ?_; dsimp only; omega
    have hX' : mX'.timeOf ((bCut, (X, X')), p) ≤ 400 * L + 500 := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf (X, X') ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mXX' _ ((bCut, (X, X')), p) hXX' hs) ?_; dsimp only; omega
    have hB1 : mB1.timeOf ((bCut, (X, X')), p) ≤ 1000 * L + 1600 := by
      have hc1 : (TM2Spec.const largePrimeInEnc natEnc 1).timeOf ((bCut, (X, X')), p) ≤ 20 * L + 30 := by
        rw [tm2Spec_const_timeOf]; omega
      have hp := ae_pair_time mB _ ((bCut, (X, X')), p) hB hc1
      have ha : tmNatAdd.timeOf (bCut, 1) ≤ 20 * L + 60 := by
        have := tmNatAdd_timeOf_le (bCut, 1); dsimp only at this; rw [natEnc_length_one] at this; omega
      refine le_trans (ae_comp_time _ tmNatAdd ((bCut, (X, X')), p) hp ha) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]; omega
    have hQlo : mQlo.timeOf ((bCut, (X, X')), p) ≤ 40000000000 * L ^ 2 := by
      have hp := ae_pair_time mX mP ((bCut, (X, X')), p) hX hP
      have hd : tmCeilDiv.timeOf (X, p) ≤ 12000000000 * L ^ 2 + 3000000000 := by
        have h1 := tmCeilDiv_timeOf_le (X, p); dsimp only at h1
        have h2 : ((natEnc X).length + (natEnc p).length + 1) ^ 2 ≤ (2 * L) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have h3 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
        linarith only [h1, h2, h3, hL1, hLsq]
      refine le_trans (ae_comp_time _ tmCeilDiv ((bCut, (X, X')), p) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hbL, hXL, hX'L, hpL, hQloLen, hL1, hLsq]
    have hCSq : mCSq.timeOf ((bCut, (X, X')), p) ≤ 300000000000 * L ^ 2 + 100 * mulTimeBound M (2 * L) := by
      have hs : (tmCeilSqrt M).timeOf (ceilDiv X p) ≤ 64000000000 * L ^ 2 + 32 * mulTimeBound M (2 * L) + 16000000000 := by
        have h1 := tmCeilSqrt_timeOf_le M (ceilDiv X p)
        have h2 : ((natEnc (ceilDiv X p)).length + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h3 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
        have h4 := mulTimeBound_mono M (show 2 * (natEnc (ceilDiv X p)).length ≤ 2 * L by omega)
        linarith only [h1, h2, h3, h4, hL1, hLsq]
      refine le_trans (ae_comp_time mQlo (tmCeilSqrt M) ((bCut, (X, X')), p) hQlo hs) ?_
      linarith only [hInL, hQloLen, hCSqLen, hL1, hLsq]
    have hALo : mALo.timeOf ((bCut, (X, X')), p) ≤ 1500000000000 * L ^ 2 + 500 * mulTimeBound M (2 * L) := by
      have hp := ae_pair_time mB1 mCSq ((bCut, (X, X')), p) hB1 hCSq
      have hm : tmMaxNat.timeOf (bCut + 1, ceilSqrt (ceilDiv X p)) ≤ 100 * L + 220 := by
        have := tmMaxNat_timeOf_le (bCut + 1, ceilSqrt (ceilDiv X p)); dsimp only at this; omega
      refine le_trans (ae_comp_time _ tmMaxNat ((bCut, (X, X')), p) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hbL, hXL, hX'L, hpL, hB1Len, hCSqLen, hALoLen, hL1, hLsq]
    have hX'1 : mX'1.timeOf ((bCut, (X, X')), p) ≤ 2500 * L + 3500 := by
      have hc1 : (TM2Spec.const largePrimeInEnc natEnc 1).timeOf ((bCut, (X, X')), p) ≤ 20 * L + 30 := by
        rw [tm2Spec_const_timeOf]; omega
      have hp := ae_pair_time mX' _ ((bCut, (X, X')), p) hX' hc1
      have hs : tmNatSub.timeOf (X', 1) ≤ 20 * L + 40 := by
        have := tmNatSub_timeOf_le (X', 1); dsimp only at this; rw [natEnc_length_one] at this; omega
      refine le_trans (ae_comp_time _ tmNatSub ((bCut, (X, X')), p) hp hs) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]; omega
    have hQhi : mQhi.timeOf ((bCut, (X, X')), p) ≤ 4000000000 * L ^ 2 := by
      have hp := ae_pair_time mX'1 mP ((bCut, (X, X')), p) hX'1 hP
      have hd : tmNatDiv.timeOf (X' - 1, p) ≤ 1200000000 * L ^ 2 + 300000000 := by
        have h1 := tmNatDiv_timeOf_le (X' - 1, p); dsimp only at h1
        have h2 : ((natEnc (X' - 1)).length + (natEnc p).length + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h3 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
        linarith only [h1, h2, h3, hL1, hLsq]
      refine le_trans (ae_comp_time _ tmNatDiv ((bCut, (X, X')), p) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hbL, hXL, hX'L, hpL, hX'1Len, hQhiLen, hL1, hLsq]
    have hAHi : mAHi.timeOf ((bCut, (X, X')), p) ≤ 12000000000 * L ^ 2 := by
      have hs : tmNatISqrt.timeOf ((X' - 1) / p) ≤ 600000000 * L ^ 2 + 150000000 := by
        have h1 := tmNatISqrt_timeOf_le ((X' - 1) / p)
        have h2 : ((natEnc ((X' - 1) / p)).length + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h3 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
        linarith only [h1, h2, h3, hL1, hLsq]
      refine le_trans (ae_comp_time mQhi tmNatISqrt ((bCut, (X, X')), p) hQhi hs) ?_
      linarith only [hInL, hQhiLen, hAHiLen, hL1, hLsq]
    have hp1 := ae_pair_time mALo mAHi ((bCut, (X, X')), p) hALo hAHi
    refine le_trans (ae_pair_time _ mP ((bCut, (X, X')), p) hp1 hP) ?_
    simp only [nat2Enc, pairBitEnc_length]
    linarith only [hbL, hXL, hX'L, hpL, hALoLen, hAHiLen, hL1, hLsq]
  · set L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + (natEnc p).length + 1
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hpL : (natEnc p).length ≤ L := by dsimp only [L]; omega
    have hXX'L : (nat2Enc (X, X')).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hCtxL : (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (largePrimeInEnc ((bCut, (X, X')), p)).length ≤ 9 * L + 10 := by
      dsimp only [largePrimeInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hB1Len : (natEnc (bCut + 1)).length ≤ L + 1 := by
      have := natEnc_length_add_le bCut 1; rw [natEnc_length_one] at this; omega
    have hQloLen : (natEnc (ceilDiv X p)).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X p)) hXL
    have hCSqLen : (natEnc (ceilSqrt (ceilDiv X p))).length ≤ L + 1 := by
      have h1 : ceilSqrt (ceilDiv X p) ≤ ceilDiv X p + 1 := by
        unfold ceilSqrt; dsimp only; split_ifs
        · have := Nat.sqrt_le_self (ceilDiv X p); omega
        · have := Nat.sqrt_le_self (ceilDiv X p); omega
      have h2 := natEnc_length_mono h1
      have h3 := natEnc_length_add_le (ceilDiv X p) 1
      rw [natEnc_length_one] at h3; omega
    have hALoLen : (natEnc (max (bCut + 1) (ceilSqrt (ceilDiv X p)))).length ≤ L + 1 := by
      rcases max_choice (bCut + 1) (ceilSqrt (ceilDiv X p)) with h | h <;> rw [h] <;> omega
    have hX'1Len : (natEnc (X' - 1)).length ≤ L := le_trans (natEnc_length_sub_le X' 1) hX'L
    have hQhiLen : (natEnc ((X' - 1) / p)).length ≤ L :=
      le_trans (natEnc_length_mono (Nat.div_le_self (X' - 1) p)) hX'1Len
    have hAHiLen : (natEnc (Nat.sqrt ((X' - 1) / p))).length ≤ L :=
      le_trans (natEnc_length_mono (Nat.sqrt_le_self _)) hQhiLen
    have hCtx : mCtx.spaceOf ((bCut, (X, X')), p) ≤ 20 * L + 30 := by
      dsimp only [mCtx]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hP : mP.spaceOf ((bCut, (X, X')), p) ≤ 20 * L + 30 := by
      dsimp only [mP]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hB : mB.spaceOf ((bCut, (X, X')), p) ≤ 60 * L + 80 := by
      have hf : (TM2Spec.fst natEnc nat2Enc).spaceOf (bCut, (X, X')) ≤ 10 * L + 15 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mCtx _ ((bCut, (X, X')), p) hCtx hf) ?_; dsimp only; omega
    have hXX' : mXX'.spaceOf ((bCut, (X, X')), p) ≤ 60 * L + 80 := by
      have hs : (TM2Spec.snd natEnc nat2Enc).spaceOf (bCut, (X, X')) ≤ 10 * L + 15 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mCtx _ ((bCut, (X, X')), p) hCtx hs) ?_; dsimp only; omega
    have hX : mX.spaceOf ((bCut, (X, X')), p) ≤ 100 * L + 130 := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf (X, X') ≤ 6 * L + 5 := by rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mXX' _ ((bCut, (X, X')), p) hXX' hf) ?_; dsimp only; omega
    have hX' : mX'.spaceOf ((bCut, (X, X')), p) ≤ 100 * L + 130 := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf (X, X') ≤ 6 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mXX' _ ((bCut, (X, X')), p) hXX' hs) ?_; dsimp only; omega
    have hB1 : mB1.spaceOf ((bCut, (X, X')), p) ≤ 140 * L + 190 := by
      have hc1 : (TM2Spec.const largePrimeInEnc natEnc 1).spaceOf ((bCut, (X, X')), p) ≤ 10 * L + 15 := by
        rw [tm2Spec_const_spaceOf, natEnc_length_one]; omega
      have hp := ae_pair_space mB _ ((bCut, (X, X')), p) hB hc1
      have ha : tmNatAdd.spaceOf (bCut, 1) ≤ 10 * L + 15 := by
        have := tmNatAdd_spaceOf_le (bCut, 1); dsimp only at this; rw [natEnc_length_one] at this; omega
      refine le_trans (ae_comp_space _ tmNatAdd ((bCut, (X, X')), p) hp ha) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]; omega
    have hQlo : mQlo.spaceOf ((bCut, (X, X')), p) ≤ 250000 * L := by
      have hp := ae_pair_space mX mP ((bCut, (X, X')), p) hX hP
      have hd : tmCeilDiv.spaceOf (X, p) ≤ 160000 * L + 80000 := by
        have h1 := tmCeilDiv_spaceOf_le (X, p); dsimp only at h1; omega
      refine le_trans (ae_comp_space _ tmCeilDiv ((bCut, (X, X')), p) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hbL, hXL, hX'L, hpL, hQloLen, hL1]
    have hCSq : mCSq.spaceOf ((bCut, (X, X')), p) ≤ 450000 * L + mulSpaceBound M (2 * L) := by
      have hs : (tmCeilSqrt M).spaceOf (ceilDiv X p) ≤ 180000 * L + mulSpaceBound M (2 * L) := by
        have h1 := tmCeilSqrt_spaceOf_le M (ceilDiv X p)
        have h2 : mulSpaceBound M (2 * (natEnc (ceilDiv X p)).length) ≤ mulSpaceBound M (2 * L) := by
          unfold mulSpaceBound
          have hmt := Nat.mul_le_mul_right (maxPushCount M.tm)
            (mulTimeBound_mono M (show 2 * (natEnc (ceilDiv X p)).length ≤ 2 * L by omega))
          linarith only [hmt, hQloLen]
        linarith only [h1, h2, hQloLen, hL1]
      refine le_trans (ae_comp_space mQlo (tmCeilSqrt M) ((bCut, (X, X')), p) hQlo hs) ?_
      linarith only [hInL, hQloLen, hCSqLen, hL1]
    have hALo : mALo.spaceOf ((bCut, (X, X')), p) ≤ 500000 * L + mulSpaceBound M (2 * L) := by
      have hp := ae_pair_space mB1 mCSq ((bCut, (X, X')), p) hB1 hCSq
      have hm : tmMaxNat.spaceOf (bCut + 1, ceilSqrt (ceilDiv X p)) ≤ 60 * L + 100 := by
        have := tmMaxNat_spaceOf_le (bCut + 1, ceilSqrt (ceilDiv X p)); dsimp only at this; omega
      refine le_trans (ae_comp_space _ tmMaxNat ((bCut, (X, X')), p) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hbL, hXL, hX'L, hpL, hB1Len, hCSqLen, hALoLen, hL1]
    have hX'1 : mX'1.spaceOf ((bCut, (X, X')), p) ≤ 200 * L + 260 := by
      have hc1 : (TM2Spec.const largePrimeInEnc natEnc 1).spaceOf ((bCut, (X, X')), p) ≤ 10 * L + 15 := by
        rw [tm2Spec_const_spaceOf, natEnc_length_one]; omega
      have hp := ae_pair_space mX' _ ((bCut, (X, X')), p) hX' hc1
      have hs : tmNatSub.spaceOf (X', 1) ≤ 15 * L + 50 := by
        have := tmNatSub_spaceOf_le (X', 1); dsimp only at this; rw [natEnc_length_one] at this; omega
      refine le_trans (ae_comp_space _ tmNatSub ((bCut, (X, X')), p) hp hs) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]; omega
    have hQhi : mQhi.spaceOf ((bCut, (X, X')), p) ≤ 80000 * L := by
      have hp := ae_pair_space mX'1 mP ((bCut, (X, X')), p) hX'1 hP
      have hd : tmNatDiv.spaceOf (X' - 1, p) ≤ 44000 * L + 22000 := by
        have h1 := tmNatDiv_spaceOf_le (X' - 1, p); dsimp only at h1; omega
      refine le_trans (ae_comp_space _ tmNatDiv ((bCut, (X, X')), p) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hbL, hXL, hX'L, hpL, hX'1Len, hQhiLen, hL1]
    have hAHi : mAHi.spaceOf ((bCut, (X, X')), p) ≤ 120000 * L := by
      have hs : tmNatISqrt.spaceOf ((X' - 1) / p) ≤ 24000 * L + 12000 := by
        have h1 := tmNatISqrt_spaceOf_le ((X' - 1) / p); omega
      refine le_trans (ae_comp_space mQhi tmNatISqrt ((bCut, (X, X')), p) hQhi hs) ?_
      linarith only [hInL, hQhiLen, hAHiLen, hL1]
    have hp1 := ae_pair_space mALo mAHi ((bCut, (X, X')), p) hALo hAHi
    refine le_trans (ae_pair_space _ mP ((bCut, (X, X')), p) hp1 hP) ?_
    simp only [nat2Enc, pairBitEnc_length]
    linarith only [hbL, hXL, hX'L, hpL, hALoLen, hAHiLen, hL1]

/-- Sealed machine computing `largeMultsForPrime bCut X X' p`. -/
noncomputable def tmLargeMultsForPrime (M : MulOracle) :
    TM2Spec largePrimeInEnc natListEnc (fun q => largeMultsForPrime q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let mCtx : TM2Spec largePrimeInEnc (pairBitEnc natEnc nat2Enc) (fun q => q.1) := TM2Spec.fst _ _
  let mP : TM2Spec largePrimeInEnc natEnc (fun q => q.2) := TM2Spec.snd _ _
  let mXX' : TM2Spec largePrimeInEnc nat2Enc (fun q => q.1.2) := TM2Spec.comp mCtx (TM2Spec.snd _ _)
  let mX' : TM2Spec largePrimeInEnc natEnc (fun q => q.1.2.2) := TM2Spec.comp mXX' (TM2Spec.snd _ _)
  let mPZero : TM2Spec largePrimeInEnc boolBitEnc (fun q => decide (q.2 = 0)) :=
    TM2Spec.comp (TM2Spec.pair mP (TM2Spec.const largePrimeInEnc natEnc 0)) tmNatEq
  let mX'Zero : TM2Spec largePrimeInEnc boolBitEnc (fun q => decide (q.1.2.2 = 0)) :=
    TM2Spec.comp (TM2Spec.pair mX' (TM2Spec.const largePrimeInEnc natEnc 0)) tmNatEq
  let mBody := TM2Spec.comp (tmLargeBounds M) (tmOddSqMults M)
  let mFull := TM2Spec.cond mPZero (tmListNil largePrimeInEnc natEnc)
    (TM2Spec.cond mX'Zero (tmListNil largePrimeInEnc natEnc) mBody)
  refine mFull.weaken (fun q => by
      dsimp only [mFull, mPZero, mX'Zero, mBody, largeMultsForPrime]
      by_cases h1 : q.2 = 0
      · simp [h1]
      · by_cases h2 : q.1.2.2 = 0
        · simp [h1, h2]
        · simp [h1, h2])
    (fun q =>
      let L := (natEnc q.1.1).length + (natEnc q.1.2.1).length + (natEnc q.1.2.2).length + (natEnc q.2).length + 1
      let cnt := (largeMultsForPrime q.1.1 q.1.2.1 q.1.2.2 q.2).length
      80000000000000 * L ^ 2 + (cnt + 1) * (200000 * mulTimeBound M (3 * L + 2) + 1400000000 * L))
    (fun q =>
      let L := (natEnc q.1.1).length + (natEnc q.1.2.1).length + (natEnc q.1.2.2).length + (natEnc q.2).length + 1
      let cnt := (largeMultsForPrime q.1.1 q.1.2.1 q.1.2.2 q.2).length
      2000000 * L + 30 * mulSpaceBound M (3 * L + 2) + 260 * (cnt + 1) * L)
    (fun ⟨⟨bCut, ⟨X, X'⟩⟩, p⟩ => ?_)
    (fun ⟨⟨bCut, ⟨X, X'⟩⟩, p⟩ => ?_)
  · set L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + (natEnc p).length + 1
    set cnt := (largeMultsForPrime bCut X X' p).length
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hpL : (natEnc p).length ≤ L := by dsimp only [L]; omega
    have hXX'L : (nat2Enc (X, X')).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hCtxL : (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (largePrimeInEnc ((bCut, (X, X')), p)).length ≤ 9 * L + 10 := by
      dsimp only [largePrimeInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hCtx : mCtx.timeOf ((bCut, (X, X')), p) ≤ 25 * L + 35 := by
      dsimp only [mCtx]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hP : mP.timeOf ((bCut, (X, X')), p) ≤ 25 * L + 35 := by
      dsimp only [mP]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hXX' : mXX'.timeOf ((bCut, (X, X')), p) ≤ 150 * L + 200 := by
      have hs : (TM2Spec.snd natEnc nat2Enc).timeOf (bCut, (X, X')) ≤ 12 * L + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mCtx _ ((bCut, (X, X')), p) hCtx hs) ?_; dsimp only; omega
    have hX' : mX'.timeOf ((bCut, (X, X')), p) ≤ 400 * L + 500 := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf (X, X') ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mXX' _ ((bCut, (X, X')), p) hXX' hs) ?_; dsimp only; omega
    have hc0 : (TM2Spec.const largePrimeInEnc natEnc 0).timeOf ((bCut, (X, X')), p) ≤ 20 * L + 30 := by
      rw [tm2Spec_const_timeOf]; omega
    have hPZero : mPZero.timeOf ((bCut, (X, X')), p) ≤ 500 * L + 700 := by
      have hp := ae_pair_time mP _ ((bCut, (X, X')), p) hP hc0
      have he := tmNatEq_timeOf_le (p, 0); dsimp only at he
      refine le_trans (ae_comp_time _ tmNatEq ((bCut, (X, X')), p) hp he) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton]; omega
    have hX'Zero : mX'Zero.timeOf ((bCut, (X, X')), p) ≤ 2500 * L + 3200 := by
      have hp := ae_pair_time mX' _ ((bCut, (X, X')), p) hX' hc0
      have he := tmNatEq_timeOf_le (X', 0); dsimp only at he
      refine le_trans (ae_comp_time _ tmNatEq ((bCut, (X, X')), p) hp he) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton]; omega
    have hnil : (tmListNil largePrimeInEnc natEnc).timeOf ((bCut, (X, X')), p) ≤ 20 * L + 30 := by
      have := tmListNil_timeOf_le largePrimeInEnc natEnc ((bCut, (X, X')), p); omega
    by_cases h1 : p = 0
    · have hd1 : decide (p = 0) = true := decide_eq_true h1
      refine le_trans (ae_cond_time mPZero (tmListNil largePrimeInEnc natEnc) _ ((bCut, (X, X')), p) hPZero
        (tBranch := 20 * L + 30) (by simp only [hd1, ↓reduceIte]; exact hnil)) ?_
      simp only [hd1, ↓reduceIte, listBitEnc, List.length_nil]
      have h0p : 0 ≤ (cnt + 1) * (200000 * mulTimeBound M (3 * L + 2) + 1400000000 * L) := Nat.zero_le _
      linarith only [hInL, hL1, hLsq, h0p]
    · have hd1 : decide (p = 0) = false := decide_eq_false h1
      by_cases h2 : X' = 0
      · have hd2 : decide (X' = 0) = true := decide_eq_true h2
        have hinner : (TM2Spec.cond mX'Zero (tmListNil largePrimeInEnc natEnc) mBody).timeOf ((bCut, (X, X')), p) ≤
            6000 * L + 8000 := by
          refine le_trans (ae_cond_time mX'Zero (tmListNil largePrimeInEnc natEnc) mBody ((bCut, (X, X')), p) hX'Zero
            (tBranch := 20 * L + 30) (by simp only [hd2, ↓reduceIte]; exact hnil)) ?_
          simp only [hd2, ↓reduceIte, listBitEnc, List.length_nil]; omega
        refine le_trans (ae_cond_time mPZero (tmListNil largePrimeInEnc natEnc) _ ((bCut, (X, X')), p) hPZero
          (tBranch := 6000 * L + 8000) (by simp only [hd1, Bool.false_eq_true, ↓reduceIte]; exact hinner)) ?_
        simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte, listBitEnc, List.length_nil]
        have h0p : 0 ≤ (cnt + 1) * (200000 * mulTimeBound M (3 * L + 2) + 1400000000 * L) := Nat.zero_le _
        linarith only [hInL, hL1, hLsq, h0p]
      · have hd2 : decide (X' = 0) = false := decide_eq_false h2
        set aLo := max (bCut + 1) (ceilSqrt (ceilDiv X p))
        set aHi := Nat.sqrt ((X' - 1) / p)
        have hcnt_eq : (oddRange aLo aHi).length = cnt := by
          dsimp only [cnt, largeMultsForPrime]; simp [h1, h2, aLo, aHi]
        have hALoLen : (natEnc aLo).length ≤ L + 1 := by
          dsimp only [aLo]
          have hB1Len : (natEnc (bCut + 1)).length ≤ L + 1 := by
            have := natEnc_length_add_le bCut 1; rw [natEnc_length_one] at this; omega
          have hQloLen : (natEnc (ceilDiv X p)).length ≤ L :=
            le_trans (natEnc_length_mono (ceilDiv_le_self X p)) hXL
          have hCSqLen : (natEnc (ceilSqrt (ceilDiv X p))).length ≤ L + 1 := by
            have h1' : ceilSqrt (ceilDiv X p) ≤ ceilDiv X p + 1 := by
              unfold ceilSqrt; dsimp only; split_ifs
              · have := Nat.sqrt_le_self (ceilDiv X p); omega
              · have := Nat.sqrt_le_self (ceilDiv X p); omega
            have := natEnc_length_mono h1'; have := natEnc_length_add_le (ceilDiv X p) 1
            rw [natEnc_length_one] at *; omega
          rcases max_choice (bCut + 1) (ceilSqrt (ceilDiv X p)) with h | h <;> rw [h] <;> omega
        have hAHiLen : (natEnc aHi).length ≤ L :=
          le_trans (natEnc_length_mono (le_trans (Nat.sqrt_le_self _) (le_trans (Nat.div_le_self _ _) (Nat.sub_le X' 1)))) hX'L
        have hMidL : (oddSqInEnc ((aLo, aHi), p)).length ≤ 10 * L + 14 := by
          dsimp only [oddSqInEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
        have hOutL : (listBitEnc natEnc ((oddRange aLo aHi).map (fun a => a * a * p))).length ≤ 6 * (cnt * L) := by
          change (natListEnc _).length ≤ _
          unfold oddRange; dsimp only
          split_ifs with hle
          · have h1' := natListEnc_oddRangeAux_map_length_le ((aHi - oddStart aLo) / 2 + 1) (oddStart aLo) aHi p
            have h2' : 4 * (natEnc aHi).length + 2 * (natEnc p).length + 2 ≤ 6 * L := by omega
            have hlen : (oddRangeAux (oddStart aLo) aHi ((aHi - oddStart aLo) / 2 + 1)).length = cnt := by
              rw [← hcnt_eq]; simp [oddRange, hle]
            rw [hlen] at h1'
            have h3' := le_trans h1' (Nat.mul_le_mul_left cnt h2')
            have h4' : cnt * (6 * L) = 6 * (cnt * L) := by ring
            linarith only [h3', h4']
          · simp [natListEnc, listBitEnc]
        have hBnd : (tmLargeBounds M).timeOf ((bCut, (X, X')), p) ≤
            8000000000000 * L ^ 2 + 2500 * mulTimeBound M (3 * L + 2) := by
          have h1' : (tmLargeBounds M).timeOf ((bCut, (X, X')), p) ≤
              8000000000000 * L ^ 2 + 2500 * mulTimeBound M (2 * L) := le_rfl
          have h2' := mulTimeBound_mono M (show 2 * L ≤ 3 * L + 2 by omega)
          linarith only [h1', h2']
        have hOdd : (tmOddSqMults M).timeOf ((aLo, aHi), p) ≤
            (cnt + 1) * (16000 * mulTimeBound M (3 * L + 2) + 150000000 * L) := by
          have h1' : (tmOddSqMults M).timeOf ((aLo, aHi), p) ≤
              ((oddRange aLo aHi).length + 1) *
                (16000 * mulTimeBound M (2 * (natEnc aHi).length + (natEnc p).length + 2) +
                  30000000 * ((natEnc aLo).length + (natEnc aHi).length + (natEnc p).length + 1)) := le_rfl
          rw [hcnt_eq] at h1'
          have h2' := mulTimeBound_mono M (show 2 * (natEnc aHi).length + (natEnc p).length + 2 ≤ 3 * L + 2 by omega)
          have hLsum : (natEnc aLo).length + (natEnc aHi).length + (natEnc p).length + 1 ≤ 5 * L := by omega
          have h3' : 16000 * mulTimeBound M (2 * (natEnc aHi).length + (natEnc p).length + 2) +
              30000000 * ((natEnc aLo).length + (natEnc aHi).length + (natEnc p).length + 1) ≤
              16000 * mulTimeBound M (3 * L + 2) + 150000000 * L := by
            linarith only [h2', hLsum]
          exact le_trans h1' (Nat.mul_le_mul_left (cnt + 1) h3')
        have hBody : mBody.timeOf ((bCut, (X, X')), p) ≤
            18000000000000 * L ^ 2 + (cnt + 1) * (40000 * mulTimeBound M (3 * L + 2) + 310000000 * L) := by
          refine le_trans (ae_comp_time (tmLargeBounds M) (tmOddSqMults M) ((bCut, (X, X')), p) hBnd hOdd) ?_
          dsimp only [aLo, aHi, natListEnc] at hMidL hOutL ⊢
          have h1c : 1 ≤ cnt + 1 := by omega
          have hm1 : mulTimeBound M (3 * L + 2) ≤ (cnt + 1) * mulTimeBound M (3 * L + 2) :=
            Nat.le_mul_of_pos_left _ h1c
          have hcL : cnt * L ≤ (cnt + 1) * L := Nat.mul_le_mul_right L (by omega)
          have hExp1 : (cnt + 1) * (16000 * mulTimeBound M (3 * L + 2) + 150000000 * L) =
              16000 * ((cnt + 1) * mulTimeBound M (3 * L + 2)) + 150000000 * ((cnt + 1) * L) := by ring
          have hExp2 : (cnt + 1) * (40000 * mulTimeBound M (3 * L + 2) + 310000000 * L) =
              40000 * ((cnt + 1) * mulTimeBound M (3 * L + 2)) + 310000000 * ((cnt + 1) * L) := by ring
          linarith only [hInL, hMidL, hOutL, hL1, hLsq, hm1, hcL, hExp1, hExp2]
        have hMid : (TM2Spec.cond mX'Zero (tmListNil largePrimeInEnc natEnc) mBody).timeOf ((bCut, (X, X')), p) ≤
            38000000000000 * L ^ 2 + (cnt + 1) * (90000 * mulTimeBound M (3 * L + 2) + 630000000 * L) := by
          refine le_trans (ae_cond_time mX'Zero (tmListNil largePrimeInEnc natEnc) mBody ((bCut, (X, X')), p) hX'Zero
            (tBranch := 18000000000000 * L ^ 2 + (cnt + 1) * (40000 * mulTimeBound M (3 * L + 2) + 310000000 * L))
            (by simp only [hd2, Bool.false_eq_true, ↓reduceIte]; exact hBody)) ?_
          simp only [hd2, Bool.false_eq_true, ↓reduceIte]
          dsimp only [mBody, aLo, aHi] at hOutL ⊢
          have hcL : cnt * L ≤ (cnt + 1) * L := Nat.mul_le_mul_right L (by omega)
          have hExp1 : (cnt + 1) * (40000 * mulTimeBound M (3 * L + 2) + 310000000 * L) =
              40000 * ((cnt + 1) * mulTimeBound M (3 * L + 2)) + 310000000 * ((cnt + 1) * L) := by ring
          have hExp2 : (cnt + 1) * (90000 * mulTimeBound M (3 * L + 2) + 630000000 * L) =
              90000 * ((cnt + 1) * mulTimeBound M (3 * L + 2)) + 630000000 * ((cnt + 1) * L) := by ring
          have h0m : 0 ≤ (cnt + 1) * mulTimeBound M (3 * L + 2) := Nat.zero_le _
          linarith only [hInL, hOutL, hL1, hLsq, hcL, hExp1, hExp2, h0m]
        refine le_trans (ae_cond_time mPZero (tmListNil largePrimeInEnc natEnc) _ ((bCut, (X, X')), p) hPZero
          (tBranch := 38000000000000 * L ^ 2 + (cnt + 1) * (90000 * mulTimeBound M (3 * L + 2) + 630000000 * L))
          (by simp only [hd1, Bool.false_eq_true, ↓reduceIte]; exact hMid)) ?_
        simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte]
        dsimp only [mBody, aLo, aHi] at hOutL ⊢
        have hcL : cnt * L ≤ (cnt + 1) * L := Nat.mul_le_mul_right L (by omega)
        have hExp1 : (cnt + 1) * (90000 * mulTimeBound M (3 * L + 2) + 630000000 * L) =
            90000 * ((cnt + 1) * mulTimeBound M (3 * L + 2)) + 630000000 * ((cnt + 1) * L) := by ring
        have hExp2 : (cnt + 1) * (200000 * mulTimeBound M (3 * L + 2) + 1400000000 * L) =
            200000 * ((cnt + 1) * mulTimeBound M (3 * L + 2)) + 1400000000 * ((cnt + 1) * L) := by ring
        have h0m : 0 ≤ (cnt + 1) * mulTimeBound M (3 * L + 2) := Nat.zero_le _
        linarith only [hInL, hOutL, hL1, hLsq, hcL, hExp1, hExp2, h0m]
  · set L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + (natEnc p).length + 1
    set cnt := (largeMultsForPrime bCut X X' p).length
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hpL : (natEnc p).length ≤ L := by dsimp only [L]; omega
    have hXX'L : (nat2Enc (X, X')).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hCtxL : (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (largePrimeInEnc ((bCut, (X, X')), p)).length ≤ 9 * L + 10 := by
      dsimp only [largePrimeInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hCtx : mCtx.spaceOf ((bCut, (X, X')), p) ≤ 20 * L + 30 := by
      dsimp only [mCtx]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hP : mP.spaceOf ((bCut, (X, X')), p) ≤ 20 * L + 30 := by
      dsimp only [mP]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hXX' : mXX'.spaceOf ((bCut, (X, X')), p) ≤ 60 * L + 80 := by
      have hs : (TM2Spec.snd natEnc nat2Enc).spaceOf (bCut, (X, X')) ≤ 10 * L + 15 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mCtx _ ((bCut, (X, X')), p) hCtx hs) ?_; dsimp only; omega
    have hX' : mX'.spaceOf ((bCut, (X, X')), p) ≤ 100 * L + 130 := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf (X, X') ≤ 6 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mXX' _ ((bCut, (X, X')), p) hXX' hs) ?_; dsimp only; omega
    have hc0 : (TM2Spec.const largePrimeInEnc natEnc 0).spaceOf ((bCut, (X, X')), p) ≤ 10 * L + 15 := by
      rw [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
    have hPZero : mPZero.spaceOf ((bCut, (X, X')), p) ≤ 100 * L + 150 := by
      have hp := ae_pair_space mP _ ((bCut, (X, X')), p) hP hc0
      have he := tmNatEq_spaceOf_le (p, 0); dsimp only at he
      refine le_trans (ae_comp_space _ tmNatEq ((bCut, (X, X')), p) hp he) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton]; omega
    have hX'Zero : mX'Zero.spaceOf ((bCut, (X, X')), p) ≤ 200 * L + 280 := by
      have hp := ae_pair_space mX' _ ((bCut, (X, X')), p) hX' hc0
      have he := tmNatEq_spaceOf_le (X', 0); dsimp only at he
      refine le_trans (ae_comp_space _ tmNatEq ((bCut, (X, X')), p) hp he) ?_
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton]; omega
    have hnil : (tmListNil largePrimeInEnc natEnc).spaceOf ((bCut, (X, X')), p) ≤ 10 * L + 15 := by
      have := tmListNil_spaceOf_le largePrimeInEnc natEnc ((bCut, (X, X')), p); omega
    by_cases h1 : p = 0
    · have hd1 : decide (p = 0) = true := decide_eq_true h1
      refine le_trans (ae_cond_space mPZero (tmListNil largePrimeInEnc natEnc) _ ((bCut, (X, X')), p) hPZero
        (sBranch := 10 * L + 15) (by simp only [hd1, ↓reduceIte]; exact hnil)) ?_
      simp only [hd1, ↓reduceIte, listBitEnc, List.length_nil]
      have h0p : 0 ≤ 260 * (cnt + 1) * L := Nat.zero_le _
      have h0m : 0 ≤ 30 * mulSpaceBound M (3 * L + 2) := Nat.zero_le _
      linarith only [hInL, hL1, h0p, h0m]
    · have hd1 : decide (p = 0) = false := decide_eq_false h1
      by_cases h2 : X' = 0
      · have hd2 : decide (X' = 0) = true := decide_eq_true h2
        have hinner : (TM2Spec.cond mX'Zero (tmListNil largePrimeInEnc natEnc) mBody).spaceOf ((bCut, (X, X')), p) ≤
            300 * L + 400 := by
          refine le_trans (ae_cond_space mX'Zero (tmListNil largePrimeInEnc natEnc) mBody ((bCut, (X, X')), p) hX'Zero
            (sBranch := 10 * L + 15) (by simp only [hd2, ↓reduceIte]; exact hnil)) ?_
          simp only [hd2, ↓reduceIte, listBitEnc, List.length_nil]; omega
        refine le_trans (ae_cond_space mPZero (tmListNil largePrimeInEnc natEnc) _ ((bCut, (X, X')), p) hPZero
          (sBranch := 300 * L + 400) (by simp only [hd1, Bool.false_eq_true, ↓reduceIte]; exact hinner)) ?_
        simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte, listBitEnc, List.length_nil]
        have h0p : 0 ≤ 260 * (cnt + 1) * L := Nat.zero_le _
        have h0m : 0 ≤ 30 * mulSpaceBound M (3 * L + 2) := Nat.zero_le _
        linarith only [hInL, hL1, h0p, h0m]
      · have hd2 : decide (X' = 0) = false := decide_eq_false h2
        set aLo := max (bCut + 1) (ceilSqrt (ceilDiv X p))
        set aHi := Nat.sqrt ((X' - 1) / p)
        have hcnt_eq : (oddRange aLo aHi).length = cnt := by
          dsimp only [cnt, largeMultsForPrime]; simp [h1, h2, aLo, aHi]
        have hALoLen : (natEnc aLo).length ≤ L + 1 := by
          dsimp only [aLo]
          have hB1Len : (natEnc (bCut + 1)).length ≤ L + 1 := by
            have := natEnc_length_add_le bCut 1; rw [natEnc_length_one] at this; omega
          have hQloLen : (natEnc (ceilDiv X p)).length ≤ L :=
            le_trans (natEnc_length_mono (ceilDiv_le_self X p)) hXL
          have hCSqLen : (natEnc (ceilSqrt (ceilDiv X p))).length ≤ L + 1 := by
            have h1' : ceilSqrt (ceilDiv X p) ≤ ceilDiv X p + 1 := by
              unfold ceilSqrt; dsimp only; split_ifs
              · have := Nat.sqrt_le_self (ceilDiv X p); omega
              · have := Nat.sqrt_le_self (ceilDiv X p); omega
            have := natEnc_length_mono h1'; have := natEnc_length_add_le (ceilDiv X p) 1
            rw [natEnc_length_one] at *; omega
          rcases max_choice (bCut + 1) (ceilSqrt (ceilDiv X p)) with h | h <;> rw [h] <;> omega
        have hAHiLen : (natEnc aHi).length ≤ L :=
          le_trans (natEnc_length_mono (le_trans (Nat.sqrt_le_self _) (le_trans (Nat.div_le_self _ _) (Nat.sub_le X' 1)))) hX'L
        have hMidL : (oddSqInEnc ((aLo, aHi), p)).length ≤ 10 * L + 14 := by
          dsimp only [oddSqInEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
        have hOutL : (listBitEnc natEnc ((oddRange aLo aHi).map (fun a => a * a * p))).length ≤ 6 * (cnt * L) := by
          change (natListEnc _).length ≤ _
          unfold oddRange; dsimp only
          split_ifs with hle
          · have h1' := natListEnc_oddRangeAux_map_length_le ((aHi - oddStart aLo) / 2 + 1) (oddStart aLo) aHi p
            have h2' : 4 * (natEnc aHi).length + 2 * (natEnc p).length + 2 ≤ 6 * L := by omega
            have hlen : (oddRangeAux (oddStart aLo) aHi ((aHi - oddStart aLo) / 2 + 1)).length = cnt := by
              rw [← hcnt_eq]; simp [oddRange, hle]
            rw [hlen] at h1'
            have h3' := le_trans h1' (Nat.mul_le_mul_left cnt h2')
            have h4' : cnt * (6 * L) = 6 * (cnt * L) := by ring
            linarith only [h3', h4']
          · simp [natListEnc, listBitEnc]
        have hBnd : (tmLargeBounds M).spaceOf ((bCut, (X, X')), p) ≤
            1000000 * L + 2 * mulSpaceBound M (3 * L + 2) := by
          have h1' : (tmLargeBounds M).spaceOf ((bCut, (X, X')), p) ≤
              1000000 * L + 2 * mulSpaceBound M (2 * L) := le_rfl
          have h2' : mulSpaceBound M (2 * L) ≤ mulSpaceBound M (3 * L + 2) := by
            unfold mulSpaceBound
            have hmt := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (show 2 * L ≤ 3 * L + 2 by omega))
            linarith only [hmt]
          linarith only [h1', h2']
        have hOdd : (tmOddSqMults M).spaceOf ((aLo, aHi), p) ≤
            20 * mulSpaceBound M (3 * L + 2) + 100000 * L + 200 * (cnt * L) := by
          have h1' : (tmOddSqMults M).spaceOf ((aLo, aHi), p) ≤
              20 * mulSpaceBound M (2 * (natEnc aHi).length + (natEnc p).length + 2) +
                20000 * ((natEnc aLo).length + (natEnc aHi).length + (natEnc p).length + 1) +
                40 * (oddRange aLo aHi).length * ((natEnc aLo).length + (natEnc aHi).length + (natEnc p).length + 1) := le_rfl
          rw [hcnt_eq] at h1'
          have h2' : mulSpaceBound M (2 * (natEnc aHi).length + (natEnc p).length + 2) ≤ mulSpaceBound M (3 * L + 2) := by
            unfold mulSpaceBound
            have hmt := Nat.mul_le_mul_right (maxPushCount M.tm)
              (mulTimeBound_mono M (show 2 * (natEnc aHi).length + (natEnc p).length + 2 ≤ 3 * L + 2 by omega))
            linarith only [hmt, hAHiLen, hpL]
          have h3' : (natEnc aLo).length + (natEnc aHi).length + (natEnc p).length + 1 ≤ 5 * L := by omega
          have h4' : 40 * cnt * ((natEnc aLo).length + (natEnc aHi).length + (natEnc p).length + 1) ≤ 200 * (cnt * L) := by
            have := Nat.mul_le_mul_left (40 * cnt) h3'
            have hring : 40 * cnt * (5 * L) = 200 * (cnt * L) := by ring
            linarith only [this, hring]
          linarith only [h1', h2', h3', h4']
        have hBody : mBody.spaceOf ((bCut, (X, X')), p) ≤
            1200000 * L + 22 * mulSpaceBound M (3 * L + 2) + 220 * (cnt * L) := by
          refine le_trans (ae_comp_space (tmLargeBounds M) (tmOddSqMults M) ((bCut, (X, X')), p) hBnd hOdd) ?_
          dsimp only [aLo, aHi, natListEnc] at hMidL hOutL ⊢
          have h0c : 0 ≤ cnt * L := Nat.zero_le _
          linarith only [hInL, hMidL, hOutL, hL1, h0c]
        have hMid : (TM2Spec.cond mX'Zero (tmListNil largePrimeInEnc natEnc) mBody).spaceOf ((bCut, (X, X')), p) ≤
            1400000 * L + 22 * mulSpaceBound M (3 * L + 2) + 240 * (cnt * L) := by
          refine le_trans (ae_cond_space mX'Zero (tmListNil largePrimeInEnc natEnc) mBody ((bCut, (X, X')), p) hX'Zero
            (sBranch := 1200000 * L + 22 * mulSpaceBound M (3 * L + 2) + 220 * (cnt * L))
            (by simp only [hd2, Bool.false_eq_true, ↓reduceIte]; exact hBody)) ?_
          simp only [hd2, Bool.false_eq_true, ↓reduceIte]
          dsimp only [mBody, aLo, aHi] at hOutL ⊢
          have h0c : 0 ≤ cnt * L := Nat.zero_le _
          linarith only [hInL, hOutL, hL1, h0c]
        refine le_trans (ae_cond_space mPZero (tmListNil largePrimeInEnc natEnc) _ ((bCut, (X, X')), p) hPZero
          (sBranch := 1400000 * L + 22 * mulSpaceBound M (3 * L + 2) + 240 * (cnt * L))
          (by simp only [hd1, Bool.false_eq_true, ↓reduceIte]; exact hMid)) ?_
        simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte]
        dsimp only [mBody, aLo, aHi] at hOutL ⊢
        have hcL : 260 * (cnt + 1) * L = 260 * (cnt * L) + 260 * L := by ring
        have h0c : 0 ≤ cnt * L := Nat.zero_le _
        linarith only [hInL, hOutL, hL1, hcL, h0c]

lemma tmLargeMultsForPrime_timeOf_le (M : MulOracle) (bCut X X' p : ℕ) :
    let L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + (natEnc p).length + 1
    let cnt := (largeMultsForPrime bCut X X' p).length
    (tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), p) ≤
      80000000000000 * L ^ 2 + (cnt + 1) * (200000 * mulTimeBound M (3 * L + 2) + 1400000000 * L) :=
  le_rfl

lemma tmLargeMultsForPrime_spaceOf_le (M : MulOracle) (bCut X X' p : ℕ) :
    let L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + (natEnc p).length + 1
    let cnt := (largeMultsForPrime bCut X X' p).length
    (tmLargeMultsForPrime M).spaceOf ((bCut, (X, X')), p) ≤
      2000000 * L + 30 * mulSpaceBound M (3 * L + 2) + 260 * (cnt + 1) * L :=
  le_rfl

/-- Input encoding for `tmLargeMultElim`: `((bCut, (X, X')), P_0)`. -/
abbrev largeElimInEnc : ((ℕ × (ℕ × ℕ)) × List ℕ) → List Bool :=
  pairBitEnc (pairBitEnc natEnc nat2Enc) natListEnc

/-- Pure large-multiplier elimination matching `elimOddSquaresFrom`'s `M_large` branch on the nose. -/
def largeMultElim (bCut X X' : ℕ) (P_0 : List ℕ) : List ℕ :=
  let P_large := scanRangeGaps 0 (ceilDiv X' (bCut * bCut)) P_0
  let raw := (gapDecode P_large).flatMap (largeMultsForPrime bCut X X')
  gapEncode (mergeSortNat raw)

private lemma gapStreamBits_mergeSortNat (xs : List ℕ) :
    gapStreamBits (mergeSortNat xs) = gapStreamBits xs := by
  unfold gapStreamBits
  exact ((mergeSortNat_perm xs).map (fun g => (scNatEnc g).length + 1)).sum_eq

/-- Helper machine: extract and decode the large-multiplier prime list `gapDecode (scanRangeGaps 0 ⌈X'/bCut²⌉ P_0)`. -/
private noncomputable def tmLargePrimes (M : MulOracle) :
    TM2Spec largeElimInEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) (listBitEnc natEnc))
      (fun q => (q.1, gapDecode (scanRangeGaps 0 (ceilDiv q.1.2.2 (q.1.1 * q.1.1)) q.2))) := by
  let mCtx : TM2Spec largeElimInEnc (pairBitEnc natEnc nat2Enc) (fun q => q.1) := TM2Spec.fst _ _
  let mP : TM2Spec largeElimInEnc natListEnc (fun q => q.2) := TM2Spec.snd _ _
  let mB : TM2Spec largeElimInEnc natEnc (fun q => q.1.1) := TM2Spec.comp mCtx (TM2Spec.fst _ _)
  let mXX' : TM2Spec largeElimInEnc nat2Enc (fun q => q.1.2) := TM2Spec.comp mCtx (TM2Spec.snd _ _)
  let mX' : TM2Spec largeElimInEnc natEnc (fun q => q.1.2.2) := TM2Spec.comp mXX' (TM2Spec.snd _ _)
  let mBSq : TM2Spec largeElimInEnc natEnc (fun q => q.1.1 * q.1.1) :=
    TM2Spec.comp (TM2Spec.pair mB mB) (tmNatMul M)
  let mLim : TM2Spec largeElimInEnc natEnc (fun q => ceilDiv q.1.2.2 (q.1.1 * q.1.1)) :=
    TM2Spec.comp (TM2Spec.pair mX' mBSq) tmCeilDiv
  let mPLarge : TM2Spec largeElimInEnc natListEnc
      (fun q => scanRangeGaps 0 (ceilDiv q.1.2.2 (q.1.1 * q.1.1)) q.2) :=
    TM2Spec.comp (TM2Spec.pair (TM2Spec.const largeElimInEnc natEnc 0) (TM2Spec.pair mLim mP)) tmScanRangeGaps
  let mPrimes : TM2Spec largeElimInEnc (listBitEnc natEnc)
      (fun q => gapDecode (scanRangeGaps 0 (ceilDiv q.1.2.2 (q.1.1 * q.1.1)) q.2)) :=
    TM2Spec.comp mPLarge tmGapDecodeBool
  let mFull := TM2Spec.pair mCtx mPrimes
  refine mFull.weaken (fun _ => rfl)
    (fun q =>
      let L := (natEnc q.1.1).length + (natEnc q.1.2.1).length + (natEnc q.1.2.2).length + 1
      let primes := gapDecode (scanRangeGaps 0 (ceilDiv q.1.2.2 (q.1.1 * q.1.1)) q.2)
      50000000000000 * L ^ 2 + 2000 * mulTimeBound M (2 * L) +
        10000000 * (gapStreamBits q.2 + 1) + 2000 * (gapStreamBits primes + 1))
    (fun q =>
      let L := (natEnc q.1.1).length + (natEnc q.1.2.1).length + (natEnc q.1.2.2).length + 1
      let primes := gapDecode (scanRangeGaps 0 (ceilDiv q.1.2.2 (q.1.1 * q.1.1)) q.2)
      1000000 * L + 2 * mulSpaceBound M (2 * L) +
        5000 * (gapStreamBits q.2 + 1) + 200 * (gapStreamBits primes + 1))
    (fun ⟨⟨bCut, ⟨X, X'⟩⟩, P⟩ => ?_)
    (fun ⟨⟨bCut, ⟨X, X'⟩⟩, P⟩ => ?_)
  · set L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set P_large := scanRangeGaps 0 (ceilDiv X' (bCut * bCut)) P
    set primes := gapDecode P_large
    set Gdec := gapStreamBits primes
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hXX'L : (nat2Enc (X, X')).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hCtxL : (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (largeElimInEnc ((bCut, (X, X')), P)).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [largeElimInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hBSqLen : (natEnc (bCut * bCut)).length ≤ 2 * L := by
      have := natEnc_length_mul_le bCut bCut; omega
    have hLimLen : (natEnc (ceilDiv X' (bCut * bCut))).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X' _)) hX'L
    have hPLargeBits : gapStreamBits P_large ≤ G + 1 := gapStreamBits_scanRangeGaps_le _ _ P
    have hPLargeL : (natListEnc P_large).length ≤ 2 * (G + 1) := by rw [natListEnc_length_eq]; omega
    have hPrimesL : (listBitEnc natEnc primes).length = 2 * Gdec := natListEnc_length_eq primes
    have hCtx : mCtx.timeOf ((bCut, (X, X')), P) ≤ 24 * L + 8 * G + 40 := by
      dsimp only [mCtx]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hP : mP.timeOf ((bCut, (X, X')), P) ≤ 24 * L + 12 * G + 40 := by
      dsimp only [mP]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hB : mB.timeOf ((bCut, (X, X')), P) ≤ 150 * L + 40 * G + 200 := by
      have hf : (TM2Spec.fst natEnc nat2Enc).timeOf (bCut, (X, X')) ≤ 12 * L + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mCtx _ ((bCut, (X, X')), P) hCtx hf) ?_; dsimp only; omega
    have hXX' : mXX'.timeOf ((bCut, (X, X')), P) ≤ 150 * L + 40 * G + 200 := by
      have hs : (TM2Spec.snd natEnc nat2Enc).timeOf (bCut, (X, X')) ≤ 12 * L + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mCtx _ ((bCut, (X, X')), P) hCtx hs) ?_; dsimp only; omega
    have hX' : mX'.timeOf ((bCut, (X, X')), P) ≤ 400 * L + 120 * G + 500 := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf (X, X') ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mXX' _ ((bCut, (X, X')), P) hXX' hs) ?_; dsimp only; omega
    have hBSq : mBSq.timeOf ((bCut, (X, X')), P) ≤ 4 * mulTimeBound M (2 * L) + 1800 * L + 500 * G + 2400 := by
      have hp := ae_pair_time mB mB ((bCut, (X, X')), P) hB hB
      have hm : (tmNatMul M).timeOf (bCut, bCut) ≤ 2 * mulTimeBound M (2 * L) + 128 * L + 100 := by
        have h1 := tmNatMul_timeOf_le M (bCut, bCut); dsimp only at h1
        have h2 := le_mulTimeBound M (show (natEnc bCut).length + (natEnc bCut).length ≤ 2 * L by omega)
        omega
      refine le_trans (ae_comp_time _ (tmNatMul M) ((bCut, (X, X')), P) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length]; omega
    have hLim : mLim.timeOf ((bCut, (X, X')), P) ≤ 200000000000 * L ^ 2 + 20 * mulTimeBound M (2 * L) + 4000 * (G + 1) := by
      have hp := ae_pair_time mX' mBSq ((bCut, (X, X')), P) hX' hBSq
      have hd : tmCeilDiv.timeOf (X', bCut * bCut) ≤ 48000000000 * L ^ 2 + 3000000000 := by
        have h1 := tmCeilDiv_timeOf_le (X', bCut * bCut); dsimp only at h1
        have h2 : ((natEnc X').length + (natEnc (bCut * bCut)).length + 1) ^ 2 ≤ (4 * L) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have h3 : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
        linarith only [h1, h2, h3, hL1, hLsq]
      refine le_trans (ae_comp_time _ tmCeilDiv ((bCut, (X, X')), P) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hPL, hbL, hXL, hX'L, hBSqLen, hLimLen, hL1, hLsq]
    have hPLarge : mPLarge.timeOf ((bCut, (X, X')), P) ≤
        2000000000000 * L ^ 2 + 200 * mulTimeBound M (2 * L) + 2000000 * (G + 1) := by
      have hc0 : (TM2Spec.const largeElimInEnc natEnc 0).timeOf ((bCut, (X, X')), P) ≤ 16 * L + 4 * G + 30 := by
        rw [tm2Spec_const_timeOf]; omega
      have hp2 := ae_pair_time mLim mP ((bCut, (X, X')), P) hLim hP
      have hp1 := ae_pair_time _ _ ((bCut, (X, X')), P) hc0 hp2
      have hsr : tmScanRangeGaps.timeOf (0, (ceilDiv X' (bCut * bCut), P)) ≤ 460000 * (L + G + 1) := by
        have h1 := tmScanRangeGaps_timeOf_le 0 (ceilDiv X' (bCut * bCut)) P
        simp only [← natEnc_eq_scNatEnc, natEnc_length_zero] at h1; omega
      refine le_trans (ae_comp_time _ tmScanRangeGaps ((bCut, (X, X')), P) hp1 hsr) ?_
      simp only [nat2Enc, pairBitEnc_length, natListEnc_length_eq, natEnc_length_zero]
      dsimp only [G, P_large] at hPLargeBits ⊢
      linarith only [hbL, hXL, hX'L, hLimLen, hPLargeBits, hL1, hLsq]
    have hPrimes : mPrimes.timeOf ((bCut, (X, X')), P) ≤
        5000000000000 * L ^ 2 + 500 * mulTimeBound M (2 * L) + 4500000 * (G + 1) + 800 * (Gdec + 1) := by
      have hgd : tmGapDecodeBool.timeOf P_large ≤ 350 * (Gdec + 1) := tmGapDecodeBool_timeOf_le P_large
      refine le_trans (ae_comp_time mPLarge tmGapDecodeBool ((bCut, (X, X')), P) hPLarge hgd) ?_
      dsimp only [P_large, primes, Gdec] at hPLargeL hPrimesL ⊢
      dsimp only [natListEnc] at hPLargeL ⊢
      linarith only [hInL, hPLargeL, hPrimesL, hL1, hLsq]
    refine le_trans (ae_pair_time mCtx mPrimes ((bCut, (X, X')), P) hCtx hPrimes) ?_
    dsimp only [G, P_large, primes, Gdec] at hInL hCtxL hPrimesL ⊢
    linarith only [hInL, hCtxL, hPrimesL, hL1, hLsq]
  · set L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set P_large := scanRangeGaps 0 (ceilDiv X' (bCut * bCut)) P
    set primes := gapDecode P_large
    set Gdec := gapStreamBits primes
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hXX'L : (nat2Enc (X, X')).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hCtxL : (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (largeElimInEnc ((bCut, (X, X')), P)).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [largeElimInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hBSqLen : (natEnc (bCut * bCut)).length ≤ 2 * L := by
      have := natEnc_length_mul_le bCut bCut; omega
    have hLimLen : (natEnc (ceilDiv X' (bCut * bCut))).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X' _)) hX'L
    have hPLargeBits : gapStreamBits P_large ≤ G + 1 := gapStreamBits_scanRangeGaps_le _ _ P
    have hPLargeL : (natListEnc P_large).length ≤ 2 * (G + 1) := by rw [natListEnc_length_eq]; omega
    have hPrimesL : (listBitEnc natEnc primes).length = 2 * Gdec := natListEnc_length_eq primes
    have hCtx : mCtx.spaceOf ((bCut, (X, X')), P) ≤ 20 * L + 6 * G + 30 := by
      dsimp only [mCtx]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hP : mP.spaceOf ((bCut, (X, X')), P) ≤ 20 * L + 8 * G + 30 := by
      dsimp only [mP]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hB : mB.spaceOf ((bCut, (X, X')), P) ≤ 60 * L + 20 * G + 80 := by
      have hf : (TM2Spec.fst natEnc nat2Enc).spaceOf (bCut, (X, X')) ≤ 10 * L + 15 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mCtx _ ((bCut, (X, X')), P) hCtx hf) ?_; dsimp only; omega
    have hXX' : mXX'.spaceOf ((bCut, (X, X')), P) ≤ 60 * L + 20 * G + 80 := by
      have hs : (TM2Spec.snd natEnc nat2Enc).spaceOf (bCut, (X, X')) ≤ 10 * L + 15 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mCtx _ ((bCut, (X, X')), P) hCtx hs) ?_; dsimp only; omega
    have hX' : mX'.spaceOf ((bCut, (X, X')), P) ≤ 100 * L + 30 * G + 140 := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf (X, X') ≤ 6 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mXX' _ ((bCut, (X, X')), P) hXX' hs) ?_; dsimp only; omega
    have hBSq : mBSq.spaceOf ((bCut, (X, X')), P) ≤ mulSpaceBound M (2 * L) + 240 * L + 60 * G + 300 := by
      have hp := ae_pair_space mB mB ((bCut, (X, X')), P) hB hB
      have hm : (tmNatMul M).spaceOf (bCut, bCut) ≤ mulSpaceBound M (2 * L) := by
        have h1 := tmNatMul_spaceOf_le M (bCut, bCut); dsimp only at h1
        have h2 := Nat.mul_le_mul_right (maxPushCount M.tm)
          (le_mulTimeBound M (show (natEnc bCut).length + (natEnc bCut).length ≤ 2 * L by omega))
        unfold mulSpaceBound; omega
      refine le_trans (ae_comp_space _ (tmNatMul M) ((bCut, (X, X')), P) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length]; omega
    have hLim : mLim.spaceOf ((bCut, (X, X')), P) ≤ 500000 * L + mulSpaceBound M (2 * L) + 300 * G := by
      have hp := ae_pair_space mX' mBSq ((bCut, (X, X')), P) hX' hBSq
      have hd : tmCeilDiv.spaceOf (X', bCut * bCut) ≤ 320000 * L + 80000 := by
        have h1 := tmCeilDiv_spaceOf_le (X', bCut * bCut); dsimp only at h1; omega
      refine le_trans (ae_comp_space _ tmCeilDiv ((bCut, (X, X')), P) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hPL, hbL, hXL, hX'L, hBSqLen, hLimLen, hL1]
    have hPLarge : mPLarge.spaceOf ((bCut, (X, X')), P) ≤ 700000 * L + mulSpaceBound M (2 * L) + 3000 * (G + 1) := by
      have hc0 : (TM2Spec.const largeElimInEnc natEnc 0).spaceOf ((bCut, (X, X')), P) ≤ 8 * L + 2 * G + 15 := by
        rw [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
      have hp2 := ae_pair_space mLim mP ((bCut, (X, X')), P) hLim hP
      have hp1 := ae_pair_space _ _ ((bCut, (X, X')), P) hc0 hp2
      have hsr : tmScanRangeGaps.spaceOf (0, (ceilDiv X' (bCut * bCut), P)) ≤ 1400 * (L + G + 1) := by
        have h1 := tmScanRangeGaps_spaceOf_le 0 (ceilDiv X' (bCut * bCut)) P
        simp only [← natEnc_eq_scNatEnc, natEnc_length_zero] at h1; omega
      refine le_trans (ae_comp_space _ tmScanRangeGaps ((bCut, (X, X')), P) hp1 hsr) ?_
      simp only [nat2Enc, pairBitEnc_length, natListEnc_length_eq, natEnc_length_zero]
      dsimp only [G, P_large] at hPLargeBits ⊢
      linarith only [hbL, hXL, hX'L, hLimLen, hPLargeBits, hL1]
    have hPrimes : mPrimes.spaceOf ((bCut, (X, X')), P) ≤
        800000 * L + mulSpaceBound M (2 * L) + 4000 * (G + 1) + 100 * (Gdec + 1) := by
      have hgd : tmGapDecodeBool.spaceOf P_large ≤ 32 * (Gdec + 1) := tmGapDecodeBool_spaceOf_le P_large
      refine le_trans (ae_comp_space mPLarge tmGapDecodeBool ((bCut, (X, X')), P) hPLarge hgd) ?_
      dsimp only [P_large, primes, Gdec] at hPLargeL hPrimesL ⊢
      dsimp only [natListEnc] at hPLargeL ⊢
      linarith only [hInL, hPLargeL, hPrimesL, hL1]
    refine le_trans (ae_pair_space mCtx mPrimes ((bCut, (X, X')), P) hCtx hPrimes) ?_
    dsimp only [G, P_large, primes, Gdec] at hInL hCtxL hPrimesL ⊢
    linarith only [hInL, hCtxL, hPrimesL, hL1]

/-- Closed-form time bound for `tmLargeMultElim M`. -/
noncomputable def largeElimTimeBound (M : MulOracle) (bCut X X' : ℕ) (P_0 : List ℕ) : ℕ :=
  let L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
  let P_large := scanRangeGaps 0 (ceilDiv X' (bCut * bCut)) P_0
  let primes := gapDecode P_large
  let raw := primes.flatMap (largeMultsForPrime bCut X X')
  let Ft := flatMapTimeCost (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes
  let Ms := (Nat.log 2 (raw.length + 1) + 2) * (2 * gapStreamBits raw + raw.length * (maxKeyBitsNat raw + 1) + 1)
  500000000000000 * L ^ 2 + 20000 * mulTimeBound M (2 * L) +
    100000000 * (gapStreamBits P_0 + 1) + 30000 * (gapStreamBits primes + 1) +
    400 * Ft + 10000 * Ms + 10000 * (gapStreamBits raw + 1)

/-- Closed-form working-space bound for `tmLargeMultElim M`. -/
noncomputable def largeElimSpaceBound (M : MulOracle) (bCut X X' : ℕ) (P_0 : List ℕ) : ℕ :=
  let L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
  let P_large := scanRangeGaps 0 (ceilDiv X' (bCut * bCut)) P_0
  let primes := gapDecode P_large
  let raw := primes.flatMap (largeMultsForPrime bCut X X')
  let Fs := flatMapMaxSpace (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes
  2000000 * L + 2 * mulSpaceBound M (2 * L) +
    6000 * (gapStreamBits P_0 + 1) + 300 * (gapStreamBits primes + 1) +
    4 * Fs + 400 * (gapStreamBits raw + 1)

/-- Sealed machine computing `largeMultElim bCut X X' P_0`: scans `P_large`, decodes primes,
generates all large-multiplier `a²p` in `[X, X')`, merge-sorts, and gap-encodes! -/
noncomputable def tmLargeMultElim (M : MulOracle) :
    TM2Spec largeElimInEnc natListEnc (fun q => largeMultElim q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let mRaw := TM2Spec.comp (tmLargePrimes M)
    (tmFlatMapCtx (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M))
  let mSorted := TM2Spec.comp mRaw tmMergeSortNat
  let mFull := TM2Spec.comp mSorted tmGapEncode
  refine mFull.weaken (fun _ => rfl)
    (fun q => largeElimTimeBound M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun q => largeElimSpaceBound M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun ⟨⟨bCut, ⟨X, X'⟩⟩, P⟩ => ?_)
    (fun ⟨⟨bCut, ⟨X, X'⟩⟩, P⟩ => ?_)
  · dsimp only [largeElimTimeBound]
    set L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set P_large := scanRangeGaps 0 (ceilDiv X' (bCut * bCut)) P
    set primes := gapDecode P_large
    set Gdec := gapStreamBits primes
    set raw := primes.flatMap (largeMultsForPrime bCut X X')
    set Braw := gapStreamBits raw
    set Ft := flatMapTimeCost (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes
    set Ms := (Nat.log 2 (raw.length + 1) + 2) * (2 * Braw + raw.length * (maxKeyBitsNat raw + 1) + 1)
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hXX'L : (nat2Enc (X, X')).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hCtxL : (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (largeElimInEnc ((bCut, (X, X')), P)).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [largeElimInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hPrimesL : (listBitEnc natEnc primes).length = 2 * Gdec := natListEnc_length_eq primes
    have hMid1L : (pairBitEnc (pairBitEnc natEnc nat2Enc) (listBitEnc natEnc) ((bCut, (X, X')), primes)).length ≤
        8 * L + 2 * Gdec + 10 := by rw [pairBitEnc_length]; dsimp only; omega
    have hRawL : (listBitEnc natEnc raw).length = 2 * Braw := natListEnc_length_eq raw
    have hSortBits : gapStreamBits (mergeSortNat raw) = Braw := gapStreamBits_mergeSortNat raw
    have hSortL : (listBitEnc natEnc (mergeSortNat raw)).length = 2 * Braw := by
      change (natListEnc (mergeSortNat raw)).length = _; rw [natListEnc_length_eq, hSortBits]
    have hEncBits : gapStreamBits (gapEncode (mergeSortNat raw)) ≤ Braw := by
      rw [← hSortBits]; exact gapStreamBits_gapEncode_le _
    have hEncL : (natListEnc (gapEncode (mergeSortNat raw))).length ≤ 2 * Braw := by
      rw [natListEnc_length_eq]; omega
    have hPr : (tmLargePrimes M).timeOf ((bCut, (X, X')), P) ≤
        50000000000000 * L ^ 2 + 2000 * mulTimeBound M (2 * L) + 10000000 * (G + 1) + 2000 * (Gdec + 1) := le_rfl
    have hFm : (tmFlatMapCtx (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M)).timeOf ((bCut, (X, X')), primes) ≤
        40 * Ft + 100 * L + 12 * Gdec + 28 * Braw + 200 := by
      have h1 := tmFlatMapCtx_timeOf_le (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes
      change _ ≤ _ at h1
      dsimp only [Ft, raw, Braw] at h1 hRawL ⊢
      linarith only [h1, hCtxL, hPrimesL, hRawL]
    have hRaw : mRaw.timeOf ((bCut, (X, X')), P) ≤
        110000000000000 * L ^ 2 + 4500 * mulTimeBound M (2 * L) + 21000000 * (G + 1) +
          5000 * (Gdec + 1) + 90 * Ft + 100 * (Braw + 1) := by
      refine le_trans (ae_comp_time (tmLargePrimes M) _ ((bCut, (X, X')), P) hPr hFm) ?_
      dsimp only [P_large, primes, raw, Gdec, Braw] at hMid1L hRawL ⊢
      linarith only [hInL, hMid1L, hRawL, hL1, hLsq]
    have hSort : mSorted.timeOf ((bCut, (X, X')), P) ≤
        230000000000000 * L ^ 2 + 9500 * mulTimeBound M (2 * L) + 45000000 * (G + 1) +
          12000 * (Gdec + 1) + 190 * Ft + 2500 * Ms + 300 * (Braw + 1) := by
      have hms : tmMergeSortNat.timeOf raw ≤ 1200 * Ms := by
        have h1 := tmMergeSortNat_timeOf_le raw
        rw [natListEnc_length_eq] at h1
        dsimp only [Ms, Braw]; rw [← mul_assoc]; exact h1
      refine le_trans (ae_comp_time mRaw tmMergeSortNat ((bCut, (X, X')), P) hRaw hms) ?_
      dsimp only [mRaw, P_large, primes, raw, Braw] at hRawL hSortL ⊢
      linarith only [hInL, hRawL, hSortL, hL1, hLsq]
    have hGe : tmGapEncode.timeOf (mergeSortNat raw) ≤ 660 * Braw + 200 := by
      have h1 := tmGapEncode_timeOf_le (mergeSortNat raw); rw [hSortBits] at h1; exact h1
    refine le_trans (ae_comp_time mSorted tmGapEncode ((bCut, (X, X')), P) hSort hGe) ?_
    have h0Ms : 0 ≤ Ms := Nat.zero_le _
    dsimp only [mSorted, mRaw, G, P_large, primes, Gdec, raw, Braw, Ft, Ms] at hInL hSortL hEncL h0Ms ⊢
    change _ ≤ _
    dsimp only [natListEnc] at hEncL ⊢
    linarith only [hInL, hSortL, hEncL, hL1, hLsq, h0Ms]
  · dsimp only [largeElimSpaceBound]
    set L := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set P_large := scanRangeGaps 0 (ceilDiv X' (bCut * bCut)) P
    set primes := gapDecode P_large
    set Gdec := gapStreamBits primes
    set raw := primes.flatMap (largeMultsForPrime bCut X X')
    set Braw := gapStreamBits raw
    set Fs := flatMapMaxSpace (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hXX'L : (nat2Enc (X, X')).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hCtxL : (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (largeElimInEnc ((bCut, (X, X')), P)).length ≤ 8 * L + 2 * G + 10 := by
      dsimp only [largeElimInEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hPrimesL : (listBitEnc natEnc primes).length = 2 * Gdec := natListEnc_length_eq primes
    have hMid1L : (pairBitEnc (pairBitEnc natEnc nat2Enc) (listBitEnc natEnc) ((bCut, (X, X')), primes)).length ≤
        8 * L + 2 * Gdec + 10 := by rw [pairBitEnc_length]; dsimp only; omega
    have hRawL : (listBitEnc natEnc raw).length = 2 * Braw := natListEnc_length_eq raw
    have hSortBits : gapStreamBits (mergeSortNat raw) = Braw := gapStreamBits_mergeSortNat raw
    have hSortL : (listBitEnc natEnc (mergeSortNat raw)).length = 2 * Braw := by
      change (natListEnc (mergeSortNat raw)).length = _; rw [natListEnc_length_eq, hSortBits]
    have hEncBits : gapStreamBits (gapEncode (mergeSortNat raw)) ≤ Braw := by
      rw [← hSortBits]; exact gapStreamBits_gapEncode_le _
    have hEncL : (natListEnc (gapEncode (mergeSortNat raw))).length ≤ 2 * Braw := by
      rw [natListEnc_length_eq]; omega
    have hPr : (tmLargePrimes M).spaceOf ((bCut, (X, X')), P) ≤
        1000000 * L + 2 * mulSpaceBound M (2 * L) + 5000 * (G + 1) + 200 * (Gdec + 1) := le_rfl
    have hFm : (tmFlatMapCtx (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M)).spaceOf ((bCut, (X, X')), primes) ≤
        4 * Fs + 100 * L + 16 * Gdec + 28 * Braw + 200 := by
      have h1 := tmFlatMapCtx_spaceOf_le (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes
      change _ ≤ _ at h1
      dsimp only [Fs, raw, Braw] at h1 hRawL ⊢
      linarith only [h1, hCtxL, hPrimesL, hRawL]
    have hRaw : mRaw.spaceOf ((bCut, (X, X')), P) ≤
        1200000 * L + 2 * mulSpaceBound M (2 * L) + 5200 * (G + 1) + 240 * (Gdec + 1) + 4 * Fs + 40 * (Braw + 1) := by
      refine le_trans (ae_comp_space (tmLargePrimes M) _ ((bCut, (X, X')), P) hPr hFm) ?_
      dsimp only [P_large, primes, raw, Gdec, Braw] at hMid1L hRawL ⊢
      linarith only [hInL, hMid1L, hRawL, hL1]
    have hSort : mSorted.spaceOf ((bCut, (X, X')), P) ≤
        1400000 * L + 2 * mulSpaceBound M (2 * L) + 5500 * (G + 1) + 260 * (Gdec + 1) + 4 * Fs + 150 * (Braw + 1) := by
      have hms : tmMergeSortNat.spaceOf raw ≤ 60 * Braw + 25 := by
        have h1 := tmMergeSortNat_spaceOf_le raw; rw [natListEnc_length_eq] at h1; dsimp only [Braw]; omega
      refine le_trans (ae_comp_space mRaw tmMergeSortNat ((bCut, (X, X')), P) hRaw hms) ?_
      dsimp only [mRaw, P_large, primes, raw, Braw] at hRawL hSortL ⊢
      linarith only [hInL, hRawL, hSortL, hL1]
    have hGe : tmGapEncode.spaceOf (mergeSortNat raw) ≤ 120 * Braw + 120 := by
      have h1 := tmGapEncode_spaceOf_le (mergeSortNat raw); rw [hSortBits] at h1; exact h1
    refine le_trans (ae_comp_space mSorted tmGapEncode ((bCut, (X, X')), P) hSort hGe) ?_
    dsimp only [mSorted, mRaw, G, P_large, primes, Gdec, raw, Braw, Fs] at hInL hSortL hEncL ⊢
    dsimp only [natListEnc] at hEncL ⊢
    linarith only [hInL, hSortL, hEncL, hL1]

theorem tmLargeMultElim_timeOf_le (M : MulOracle) (bCut X X' : ℕ) (P_0 : List ℕ) :
    (tmLargeMultElim M).timeOf ((bCut, (X, X')), P_0) ≤ largeElimTimeBound M bCut X X' P_0 :=
  le_rfl

theorem tmLargeMultElim_spaceOf_le (M : MulOracle) (bCut X X' : ℕ) (P_0 : List ℕ) :
    (tmLargeMultElim M).spaceOf ((bCut, (X, X')), P_0) ≤ largeElimSpaceBound M bCut X X' P_0 :=
  le_rfl

/-! ### Section 4.5: Top-Level Odd-Square Elimination (`tmEliminateOddSquaresFrom`, `tmEliminateOddSquares`) & Proposition 2 (Eq. 6.3) -/

/-- Input encoding for `tmEliminateOddSquaresFrom`: `(A, (X, (X', P_gaps)))`. -/
abbrev elimInEnc : (ℕ × (ℕ × (ℕ × List ℕ))) → List Bool :=
  pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc natEnc natListEnc))

/-- Input encoding for `tmEliminateOddSquares` (`A = 3`): `(X, (X', P_gaps))`. -/
abbrev elim3InEnc : (ℕ × (ℕ × List ℕ)) → List Bool :=
  pairBitEnc natEnc (pairBitEnc natEnc natListEnc)

/-- Intermediate state encoding between setup and body: `((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))`. -/
abbrev elimStateEnc : ((ℕ × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × List ℕ))) → List Bool :=
  pairBitEnc (pairBitEnc natEnc (pairBitEnc natEnc nat2Enc)) elim3InEnc

/-- Helper machine: compute `(aStart, sqRoot, bCut, smallHi)` and trim `P_gaps` to `P_0 = scanRangeGaps 0 ⌈X'/aStart²⌉ P_gaps`. -/
private noncomputable def tmElimSetup (M : MulOracle) :
    TM2Spec elimInEnc elimStateEnc
      (fun x =>
        let aStart := oddStart x.1
        let sqRoot := Nat.sqrt x.2.2.1
        let bCut := max aStart (Nat.sqrt sqRoot)
        let smallHi := min bCut sqRoot
        let P_0 := scanRangeGaps 0 (ceilDiv x.2.2.1 (aStart * aStart)) x.2.2.2
        ((aStart, (sqRoot, (bCut, smallHi))), (x.2.1, (x.2.2.1, P_0)))) := by
  let mA : TM2Spec elimInEnc natEnc (fun x => x.1) := TM2Spec.fst _ _
  let mRest : TM2Spec elimInEnc elim3InEnc (fun x => x.2) := TM2Spec.snd _ _
  let mX : TM2Spec elimInEnc natEnc (fun x => x.2.1) := TM2Spec.comp mRest (TM2Spec.fst _ _)
  let mX'P : TM2Spec elimInEnc (pairBitEnc natEnc natListEnc) (fun x => x.2.2) := TM2Spec.comp mRest (TM2Spec.snd _ _)
  let mX' : TM2Spec elimInEnc natEnc (fun x => x.2.2.1) := TM2Spec.comp mX'P (TM2Spec.fst _ _)
  let mP : TM2Spec elimInEnc natListEnc (fun x => x.2.2.2) := TM2Spec.comp mX'P (TM2Spec.snd _ _)
  let mAStart : TM2Spec elimInEnc natEnc (fun x => oddStart x.1) := TM2Spec.comp mA tmOddStart
  let mSq : TM2Spec elimInEnc natEnc (fun x => Nat.sqrt x.2.2.1) := TM2Spec.comp mX' tmNatISqrt
  let mQrt : TM2Spec elimInEnc natEnc (fun x => Nat.sqrt (Nat.sqrt x.2.2.1)) := TM2Spec.comp mSq tmNatISqrt
  let mBCut : TM2Spec elimInEnc natEnc (fun x => max (oddStart x.1) (Nat.sqrt (Nat.sqrt x.2.2.1))) :=
    TM2Spec.comp (TM2Spec.pair mAStart mQrt) tmMaxNat
  let mSmallHi : TM2Spec elimInEnc natEnc (fun x => min (max (oddStart x.1) (Nat.sqrt (Nat.sqrt x.2.2.1))) (Nat.sqrt x.2.2.1)) :=
    TM2Spec.comp (TM2Spec.pair mBCut mSq) tmMinNat
  let mASq : TM2Spec elimInEnc natEnc (fun x => oddStart x.1 * oddStart x.1) :=
    TM2Spec.comp (TM2Spec.pair mAStart mAStart) (tmNatMul M)
  let mLim : TM2Spec elimInEnc natEnc (fun x => ceilDiv x.2.2.1 (oddStart x.1 * oddStart x.1)) :=
    TM2Spec.comp (TM2Spec.pair mX' mASq) tmCeilDiv
  let mP0 : TM2Spec elimInEnc natListEnc (fun x => scanRangeGaps 0 (ceilDiv x.2.2.1 (oddStart x.1 * oddStart x.1)) x.2.2.2) :=
    TM2Spec.comp (TM2Spec.pair (TM2Spec.const elimInEnc natEnc 0) (TM2Spec.pair mLim mP)) tmScanRangeGaps
  let mFull := TM2Spec.pair
    (TM2Spec.pair mAStart (TM2Spec.pair mSq (TM2Spec.pair mBCut mSmallHi)))
    (TM2Spec.pair mX (TM2Spec.pair mX' mP0))
  refine mFull.weaken (fun _ => rfl)
    (fun x =>
      let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2.1).length + 1
      500000000000000 * L ^ 2 + 10000 * mulTimeBound M (2 * L) + 100000000 * (gapStreamBits x.2.2.2 + 1))
    (fun x =>
      let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2.1).length + 1
      2000000 * L + 2 * mulSpaceBound M (2 * L) + 5000 * (gapStreamBits x.2.2.2 + 1))
    (fun ⟨A, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
    (fun ⟨A, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
  · set L := (natEnc A).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set aStart := oddStart A
    set sqRoot := Nat.sqrt X'
    set qrt := Nat.sqrt sqRoot
    set bCut := max aStart qrt
    set smallHi := min bCut sqRoot
    set P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hAL : (natEnc A).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P)).length ≤ 2 * L + 2 * G + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hRestL : (elim3InEnc (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      dsimp only [elim3InEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (elimInEnc (A, (X, (X', P)))).length ≤ 6 * L + 2 * G + 6 := by
      dsimp only [elimInEnc]; rw [pairBitEnc_length]; dsimp only [elim3InEnc] at hRestL ⊢; omega
    have haStartL : (natEnc aStart).length ≤ L := by
      dsimp only [aStart, oddStart]; split_ifs
      · omega
      · by_cases h0 : A = 0
        · subst h0; simp [natEnc_length_one]; omega
        · have hpos : 1 ≤ (natEnc A).length := by
            have := natEnc_length_mono (Nat.pos_of_ne_zero h0); rw [natEnc_length_one] at this; omega
          have := natEnc_length_add_le A 1; rw [natEnc_length_one] at this; dsimp only [L]; omega
    have hSqL : (natEnc sqRoot).length ≤ L := le_trans (natEnc_length_mono (Nat.sqrt_le_self X')) hX'L
    have hQrtL : (natEnc qrt).length ≤ L := le_trans (natEnc_length_mono (Nat.sqrt_le_self sqRoot)) hSqL
    have hBCutL : (natEnc bCut).length ≤ L := by
      dsimp only [bCut]; rcases max_choice aStart qrt with h | h <;> rw [h] <;> omega
    have hSmallHiL : (natEnc smallHi).length ≤ L :=
      le_trans (natEnc_length_mono (min_le_right bCut sqRoot)) hSqL
    have hASqL : (natEnc (aStart * aStart)).length ≤ 2 * L := by
      have := natEnc_length_mul_le aStart aStart; omega
    have hLimL : (natEnc (ceilDiv X' (aStart * aStart))).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X' _)) hX'L
    have hP0Bits : gapStreamBits P_0 ≤ G + 1 := gapStreamBits_scanRangeGaps_le _ _ P
    have hA : mA.timeOf (A, (X, (X', P))) ≤ 20 * L + 8 * G + 30 := by
      dsimp only [mA]; rw [tm2Spec_fst_timeOf]; dsimp only [elim3InEnc] at hRestL ⊢; omega
    have hRest : mRest.timeOf (A, (X, (X', P))) ≤ 24 * L + 12 * G + 30 := by
      dsimp only [mRest]; rw [tm2Spec_snd_timeOf]; dsimp only [elim3InEnc] at hRestL ⊢; omega
    have hX : mX.timeOf (A, (X, (X', P))) ≤ 150 * L + 80 * G + 200 := by
      have hf : (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)).timeOf (X, (X', P)) ≤ 12 * L + 6 * G + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mRest _ (A, (X, (X', P))) hRest hf) ?_; dsimp only; omega
    have hX'P : mX'P.timeOf (A, (X, (X', P))) ≤ 150 * L + 80 * G + 200 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)).timeOf (X, (X', P)) ≤ 14 * L + 8 * G + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mRest _ (A, (X, (X', P))) hRest hs) ?_; dsimp only; omega
    have hX' : mX'.timeOf (A, (X, (X', P))) ≤ 400 * L + 200 * G + 500 := by
      have hf : (TM2Spec.fst natEnc natListEnc).timeOf (X', P) ≤ 8 * L + 6 * G + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mX'P _ (A, (X, (X', P))) hX'P hf) ?_; dsimp only; omega
    have hP : mP.timeOf (A, (X, (X', P))) ≤ 400 * L + 200 * G + 500 := by
      have hs : (TM2Spec.snd natEnc natListEnc).timeOf (X', P) ≤ 8 * L + 8 * G + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mX'P _ (A, (X, (X', P))) hX'P hs) ?_; dsimp only; omega
    have hAStart : mAStart.timeOf (A, (X, (X', P))) ≤ 1000 * L + 30 * G + 1500 := by
      have hs : tmOddStart.timeOf A ≤ 320 * (L + 1) + 500 := by have := tmOddStart_timeOf_le A; omega
      refine le_trans (ae_comp_time mA tmOddStart (A, (X, (X', P))) hA hs) ?_; dsimp only [aStart] at haStartL ⊢; omega
    have hSq : mSq.timeOf (A, (X, (X', P))) ≤ 2000000000 * L ^ 2 + 500 * G := by
      have hs : tmNatISqrt.timeOf X' ≤ 600000000 * L ^ 2 + 150000000 := by
        have h1 := tmNatISqrt_timeOf_le X'
        have h2 : ((natEnc X').length + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h3 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
        linarith only [h1, h2, h3, hL1, hLsq]
      refine le_trans (ae_comp_time mX' tmNatISqrt (A, (X, (X', P))) hX' hs) ?_
      linarith only [hInL, hX'L, hSqL, hL1, hLsq]
    have hQrt : mQrt.timeOf (A, (X, (X', P))) ≤ 6000000000 * L ^ 2 + 1200 * G := by
      have hs : tmNatISqrt.timeOf sqRoot ≤ 600000000 * L ^ 2 + 150000000 := by
        have h1 := tmNatISqrt_timeOf_le sqRoot
        have h2 : ((natEnc sqRoot).length + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h3 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
        linarith only [h1, h2, h3, hL1, hLsq]
      refine le_trans (ae_comp_time mSq tmNatISqrt (A, (X, (X', P))) hSq hs) ?_
      linarith only [hInL, hSqL, hQrtL, hL1, hLsq]
    have hBCut : mBCut.timeOf (A, (X, (X', P))) ≤ 30000000000 * L ^ 2 + 6000 * G := by
      have hp := ae_pair_time mAStart mQrt (A, (X, (X', P))) hAStart hQrt
      have hm : tmMaxNat.timeOf (aStart, qrt) ≤ 100 * L + 220 := by
        have := tmMaxNat_timeOf_le (aStart, qrt); dsimp only at this; omega
      refine le_trans (ae_comp_time _ tmMaxNat (A, (X, (X', P))) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hAL, hXL, hX'L, hPL, haStartL, hQrtL, hBCutL, hL1, hLsq]
    have hSmallHi : mSmallHi.timeOf (A, (X, (X', P))) ≤ 150000000000 * L ^ 2 + 30000 * G := by
      have hp := ae_pair_time mBCut mSq (A, (X, (X', P))) hBCut hSq
      have hm : tmMinNat.timeOf (bCut, sqRoot) ≤ 100 * L + 220 := by
        have := tmMinNat_timeOf_le (bCut, sqRoot); dsimp only at this; omega
      refine le_trans (ae_comp_time _ tmMinNat (A, (X, (X', P))) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hAL, hXL, hX'L, hPL, hBCutL, hSqL, hSmallHiL, hL1, hLsq]
    have hASq : mASq.timeOf (A, (X, (X', P))) ≤ 4 * mulTimeBound M (2 * L) + 10000 * L + 300 * G + 15000 := by
      have hp := ae_pair_time mAStart mAStart (A, (X, (X', P))) hAStart hAStart
      have hm : (tmNatMul M).timeOf (aStart, aStart) ≤ 2 * mulTimeBound M (2 * L) + 128 * L + 100 := by
        have h1 := tmNatMul_timeOf_le M (aStart, aStart); dsimp only at h1
        have h2 := le_mulTimeBound M (show (natEnc aStart).length + (natEnc aStart).length ≤ 2 * L by omega)
        omega
      refine le_trans (ae_comp_time _ (tmNatMul M) (A, (X, (X', P))) hp hm) ?_
      simp only [pairBitEnc_length]; dsimp only [aStart] at haStartL hASqL ⊢; omega
    have hLim : mLim.timeOf (A, (X, (X', P))) ≤ 200000000000 * L ^ 2 + 20 * mulTimeBound M (2 * L) + 4000 * (G + 1) := by
      have hp := ae_pair_time mX' mASq (A, (X, (X', P))) hX' hASq
      have hd : tmCeilDiv.timeOf (X', aStart * aStart) ≤ 48000000000 * L ^ 2 + 3000000000 := by
        have h1 := tmCeilDiv_timeOf_le (X', aStart * aStart); dsimp only at h1
        have h2 : ((natEnc X').length + (natEnc (aStart * aStart)).length + 1) ^ 2 ≤ (4 * L) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have h3 : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
        linarith only [h1, h2, h3, hL1, hLsq]
      refine le_trans (ae_comp_time _ tmCeilDiv (A, (X, (X', P))) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hAL, hXL, hX'L, hPL, hASqL, hLimL, hL1, hLsq]
    have hP0 : mP0.timeOf (A, (X, (X', P))) ≤ 2000000000000 * L ^ 2 + 200 * mulTimeBound M (2 * L) + 2000000 * (G + 1) := by
      have hc0 : (TM2Spec.const elimInEnc natEnc 0).timeOf (A, (X, (X', P))) ≤ 14 * L + 4 * G + 20 := by
        rw [tm2Spec_const_timeOf]; omega
      have hp2 := ae_pair_time mLim mP (A, (X, (X', P))) hLim hP
      have hp1 := ae_pair_time _ _ (A, (X, (X', P))) hc0 hp2
      have hsr : tmScanRangeGaps.timeOf (0, (ceilDiv X' (aStart * aStart), P)) ≤ 460000 * (L + G + 1) := by
        have h1 := tmScanRangeGaps_timeOf_le 0 (ceilDiv X' (aStart * aStart)) P
        simp only [← natEnc_eq_scNatEnc, natEnc_length_zero] at h1; omega
      refine le_trans (ae_comp_time _ tmScanRangeGaps (A, (X, (X', P))) hp1 hsr) ?_
      simp only [pairBitEnc_length, natListEnc_length_eq, natEnc_length_zero]
      dsimp only [G, P_0] at hP0Bits ⊢
      linarith only [hAL, hXL, hX'L, hLimL, hP0Bits, hL1, hLsq]
    have hLeft : (TM2Spec.pair mAStart (TM2Spec.pair mSq (TM2Spec.pair mBCut mSmallHi))).timeOf (A, (X, (X', P))) ≤
        2000000000000 * L ^ 2 + 400000 * (G + 1) := by
      have hp1 := ae_pair_time mBCut mSmallHi (A, (X, (X', P))) hBCut hSmallHi
      have hp2 := ae_pair_time mSq _ (A, (X, (X', P))) hSq hp1
      refine le_trans (ae_pair_time mAStart _ (A, (X, (X', P))) hAStart hp2) ?_
      simp only [pairBitEnc_length]
      linarith only [hAL, hXL, hX'L, hPL, haStartL, hSqL, hBCutL, hSmallHiL, hL1, hLsq]
    have hRight : (TM2Spec.pair mX (TM2Spec.pair mX' mP0)).timeOf (A, (X, (X', P))) ≤
        10000000000000 * L ^ 2 + 1000 * mulTimeBound M (2 * L) + 10000000 * (G + 1) := by
      have hp1 := ae_pair_time mX' mP0 (A, (X, (X', P))) hX' hP0
      refine le_trans (ae_pair_time mX _ (A, (X, (X', P))) hX hp1) ?_
      simp only [pairBitEnc_length, natListEnc_length_eq]
      dsimp only [G, P_0] at hP0Bits ⊢
      linarith only [hAL, hXL, hX'L, hP0Bits, hL1, hLsq]
    refine le_trans (ae_pair_time _ _ (A, (X, (X', P))) hLeft hRight) ?_
    simp only [pairBitEnc_length, natListEnc_length_eq]
    dsimp only [G, P_0] at hP0Bits ⊢
    linarith only [hAL, hXL, hX'L, haStartL, hSqL, hBCutL, hSmallHiL, hP0Bits, hL1, hLsq]
  · set L := (natEnc A).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set aStart := oddStart A
    set sqRoot := Nat.sqrt X'
    set qrt := Nat.sqrt sqRoot
    set bCut := max aStart qrt
    set smallHi := min bCut sqRoot
    set P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hAL : (natEnc A).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hPL : (natListEnc P).length = 2 * G := natListEnc_length_eq P
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P)).length ≤ 2 * L + 2 * G + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hPL]; omega
    have hRestL : (elim3InEnc (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      dsimp only [elim3InEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (elimInEnc (A, (X, (X', P)))).length ≤ 6 * L + 2 * G + 6 := by
      dsimp only [elimInEnc]; rw [pairBitEnc_length]; dsimp only [elim3InEnc] at hRestL ⊢; omega
    have haStartL : (natEnc aStart).length ≤ L := by
      dsimp only [aStart, oddStart]; split_ifs
      · omega
      · by_cases h0 : A = 0
        · subst h0; simp [natEnc_length_one]; omega
        · have hpos : 1 ≤ (natEnc A).length := by
            have := natEnc_length_mono (Nat.pos_of_ne_zero h0); rw [natEnc_length_one] at this; omega
          have := natEnc_length_add_le A 1; rw [natEnc_length_one] at this; dsimp only [L]; omega
    have hSqL : (natEnc sqRoot).length ≤ L := le_trans (natEnc_length_mono (Nat.sqrt_le_self X')) hX'L
    have hQrtL : (natEnc qrt).length ≤ L := le_trans (natEnc_length_mono (Nat.sqrt_le_self sqRoot)) hSqL
    have hBCutL : (natEnc bCut).length ≤ L := by
      dsimp only [bCut]; rcases max_choice aStart qrt with h | h <;> rw [h] <;> omega
    have hSmallHiL : (natEnc smallHi).length ≤ L :=
      le_trans (natEnc_length_mono (min_le_right bCut sqRoot)) hSqL
    have hASqL : (natEnc (aStart * aStart)).length ≤ 2 * L := by
      have := natEnc_length_mul_le aStart aStart; omega
    have hLimL : (natEnc (ceilDiv X' (aStart * aStart))).length ≤ L :=
      le_trans (natEnc_length_mono (ceilDiv_le_self X' _)) hX'L
    have hP0Bits : gapStreamBits P_0 ≤ G + 1 := gapStreamBits_scanRangeGaps_le _ _ P
    have hA : mA.spaceOf (A, (X, (X', P))) ≤ 16 * L + 6 * G + 20 := by
      dsimp only [mA]; rw [tm2Spec_fst_spaceOf]; dsimp only [elim3InEnc] at hRestL ⊢; omega
    have hRest : mRest.spaceOf (A, (X, (X', P))) ≤ 18 * L + 8 * G + 20 := by
      dsimp only [mRest]; rw [tm2Spec_snd_spaceOf]; dsimp only [elim3InEnc] at hRestL ⊢; omega
    have hX : mX.spaceOf (A, (X, (X', P))) ≤ 80 * L + 30 * G + 100 := by
      have hf : (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)).spaceOf (X, (X', P)) ≤ 10 * L + 4 * G + 10 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mRest _ (A, (X, (X', P))) hRest hf) ?_; dsimp only; omega
    have hX'P : mX'P.spaceOf (A, (X, (X', P))) ≤ 80 * L + 30 * G + 100 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)).spaceOf (X, (X', P)) ≤ 12 * L + 6 * G + 10 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mRest _ (A, (X, (X', P))) hRest hs) ?_; dsimp only; omega
    have hX' : mX'.spaceOf (A, (X, (X', P))) ≤ 140 * L + 60 * G + 160 := by
      have hf : (TM2Spec.fst natEnc natListEnc).spaceOf (X', P) ≤ 6 * L + 4 * G + 10 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mX'P _ (A, (X, (X', P))) hX'P hf) ?_; dsimp only; omega
    have hP : mP.spaceOf (A, (X, (X', P))) ≤ 140 * L + 60 * G + 160 := by
      have hs : (TM2Spec.snd natEnc natListEnc).spaceOf (X', P) ≤ 6 * L + 6 * G + 10 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mX'P _ (A, (X, (X', P))) hX'P hs) ?_; dsimp only; omega
    have hAStart : mAStart.spaceOf (A, (X, (X', P))) ≤ 140 * L + 30 * G + 160 := by
      have hs : tmOddStart.spaceOf A ≤ 40 * (L + 1) + 40 := by have := tmOddStart_spaceOf_le A; omega
      refine le_trans (ae_comp_space mA tmOddStart (A, (X, (X', P))) hA hs) ?_; dsimp only [aStart] at haStartL ⊢; omega
    have hSq : mSq.spaceOf (A, (X, (X', P))) ≤ 40000 * L + 100 * G := by
      have hs : tmNatISqrt.spaceOf X' ≤ 24000 * L + 12000 := by have := tmNatISqrt_spaceOf_le X'; omega
      refine le_trans (ae_comp_space mX' tmNatISqrt (A, (X, (X', P))) hX' hs) ?_
      linarith only [hInL, hX'L, hSqL, hL1]
    have hQrt : mQrt.spaceOf (A, (X, (X', P))) ≤ 80000 * L + 150 * G := by
      have hs : tmNatISqrt.spaceOf sqRoot ≤ 24000 * L + 12000 := by have := tmNatISqrt_spaceOf_le sqRoot; omega
      refine le_trans (ae_comp_space mSq tmNatISqrt (A, (X, (X', P))) hSq hs) ?_
      linarith only [hInL, hSqL, hQrtL, hL1]
    have hBCut : mBCut.spaceOf (A, (X, (X', P))) ≤ 100000 * L + 250 * G := by
      have hp := ae_pair_space mAStart mQrt (A, (X, (X', P))) hAStart hQrt
      have hm : tmMaxNat.spaceOf (aStart, qrt) ≤ 60 * L + 100 := by
        have := tmMaxNat_spaceOf_le (aStart, qrt); dsimp only at this; omega
      refine le_trans (ae_comp_space _ tmMaxNat (A, (X, (X', P))) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hAL, hXL, hX'L, hPL, haStartL, hQrtL, hBCutL, hL1]
    have hSmallHi : mSmallHi.spaceOf (A, (X, (X', P))) ≤ 160000 * L + 400 * G := by
      have hp := ae_pair_space mBCut mSq (A, (X, (X', P))) hBCut hSq
      have hm : tmMinNat.spaceOf (bCut, sqRoot) ≤ 60 * L + 100 := by
        have := tmMinNat_spaceOf_le (bCut, sqRoot); dsimp only at this; omega
      refine le_trans (ae_comp_space _ tmMinNat (A, (X, (X', P))) hp hm) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hAL, hXL, hX'L, hPL, hBCutL, hSqL, hSmallHiL, hL1]
    have hASq : mASq.spaceOf (A, (X, (X', P))) ≤ mulSpaceBound M (2 * L) + 400 * L + 100 * G + 500 := by
      have hp := ae_pair_space mAStart mAStart (A, (X, (X', P))) hAStart hAStart
      have hm : (tmNatMul M).spaceOf (aStart, aStart) ≤ mulSpaceBound M (2 * L) := by
        have h1 := tmNatMul_spaceOf_le M (aStart, aStart); dsimp only at h1
        have h2 := Nat.mul_le_mul_right (maxPushCount M.tm)
          (le_mulTimeBound M (show (natEnc aStart).length + (natEnc aStart).length ≤ 2 * L by omega))
        unfold mulSpaceBound; omega
      refine le_trans (ae_comp_space _ (tmNatMul M) (A, (X, (X', P))) hp hm) ?_
      simp only [pairBitEnc_length]; dsimp only [aStart] at haStartL hASqL ⊢; omega
    have hLim : mLim.spaceOf (A, (X, (X', P))) ≤ 500000 * L + mulSpaceBound M (2 * L) + 300 * G := by
      have hp := ae_pair_space mX' mASq (A, (X, (X', P))) hX' hASq
      have hd : tmCeilDiv.spaceOf (X', aStart * aStart) ≤ 320000 * L + 80000 := by
        have h1 := tmCeilDiv_spaceOf_le (X', aStart * aStart); dsimp only at h1; omega
      refine le_trans (ae_comp_space _ tmCeilDiv (A, (X, (X', P))) hp hd) ?_
      simp only [nat2Enc, pairBitEnc_length]
      linarith only [hAL, hXL, hX'L, hPL, hASqL, hLimL, hL1]
    have hP0 : mP0.spaceOf (A, (X, (X', P))) ≤ 700000 * L + mulSpaceBound M (2 * L) + 3000 * (G + 1) := by
      have hc0 : (TM2Spec.const elimInEnc natEnc 0).spaceOf (A, (X, (X', P))) ≤ 8 * L + 2 * G + 15 := by
        rw [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
      have hp2 := ae_pair_space mLim mP (A, (X, (X', P))) hLim hP
      have hp1 := ae_pair_space _ _ (A, (X, (X', P))) hc0 hp2
      have hsr : tmScanRangeGaps.spaceOf (0, (ceilDiv X' (aStart * aStart), P)) ≤ 1400 * (L + G + 1) := by
        have h1 := tmScanRangeGaps_timeOf_le 0 (ceilDiv X' (aStart * aStart)) P
        have h2 := tmScanRangeGaps_spaceOf_le 0 (ceilDiv X' (aStart * aStart)) P
        simp only [← natEnc_eq_scNatEnc, natEnc_length_zero] at h2; omega
      refine le_trans (ae_comp_space _ tmScanRangeGaps (A, (X, (X', P))) hp1 hsr) ?_
      simp only [pairBitEnc_length, natListEnc_length_eq, natEnc_length_zero]
      dsimp only [G, P_0] at hP0Bits ⊢
      linarith only [hAL, hXL, hX'L, hLimL, hP0Bits, hL1]
    have hLeft : (TM2Spec.pair mAStart (TM2Spec.pair mSq (TM2Spec.pair mBCut mSmallHi))).spaceOf (A, (X, (X', P))) ≤
        400000 * L + 1000 * (G + 1) := by
      have hp1 := ae_pair_space mBCut mSmallHi (A, (X, (X', P))) hBCut hSmallHi
      have hp2 := ae_pair_space mSq _ (A, (X, (X', P))) hSq hp1
      refine le_trans (ae_pair_space mAStart _ (A, (X, (X', P))) hAStart hp2) ?_
      simp only [pairBitEnc_length]
      linarith only [hAL, hXL, hX'L, hPL, haStartL, hSqL, hBCutL, hSmallHiL, hL1]
    have hRight : (TM2Spec.pair mX (TM2Spec.pair mX' mP0)).spaceOf (A, (X, (X', P))) ≤
        800000 * L + mulSpaceBound M (2 * L) + 3500 * (G + 1) := by
      have hp1 := ae_pair_space mX' mP0 (A, (X, (X', P))) hX' hP0
      refine le_trans (ae_pair_space mX _ (A, (X, (X', P))) hX hp1) ?_
      simp only [pairBitEnc_length, natListEnc_length_eq]
      dsimp only [G, P_0] at hP0Bits ⊢
      linarith only [hAL, hXL, hX'L, hP0Bits, hL1]
    refine le_trans (ae_pair_space _ _ (A, (X, (X', P))) hLeft hRight) ?_
    simp only [pairBitEnc_length, natListEnc_length_eq]
    dsimp only [G, P_0] at hP0Bits ⊢
    linarith only [hAL, hXL, hX'L, haStartL, hSqL, hBCutL, hSmallHiL, hP0Bits, hL1]

/-- Pure body function matching `elimOddSquaresFrom` after setup. -/
def elimBodyFn (s : (ℕ × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × List ℕ))) : List ℕ :=
  let aStart := s.1.1
  let sqRoot := s.1.2.1
  let bCut := s.1.2.2.1
  let smallHi := s.1.2.2.2
  let X := s.2.1
  let X' := s.2.2.1
  let P_0 := s.2.2.2
  let bandStreams := dyadicBandStreamsAux aStart smallHi X X' P_0 (Nat.log 2 (smallHi + 1) + 2)
  let M_small := bandStreams.foldl mergeTwoGapStreams []
  let M_large := if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0
  mergeTwoGapStreams M_small M_large

/-- Closed-form time bound for `tmElimBody M`. -/
noncomputable def elimBodyTimeBound (M : MulOracle) (s : (ℕ × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × List ℕ))) : ℕ :=
  let aStart := s.1.1; let sqRoot := s.1.2.1; let bCut := s.1.2.2.1; let smallHi := s.1.2.2.2
  let X := s.2.1; let X' := s.2.2.1; let P_0 := s.2.2.2
  let L := (natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
    (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1
  let fuel := Nat.log 2 (smallHi + 1) + 2
  let bands := dyadicBandStreamsAux aStart smallHi X X' P_0 fuel
  let M_large := if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0
  20 * dyadicTimeSum M aStart smallHi X X' P_0 fuel +
    6000 * foldMergeCost 0 bands +
    20 * (if sqRoot ≤ bCut then 0 else largeElimTimeBound M bCut X X' P_0) +
    1500000 * L + 300000 * (gapStreamBits P_0 + 1) +
    2000 * (runsGapBits bands + gapStreamBits M_large + 1)

/-- Closed-form working-space bound for `tmElimBody M`. -/
noncomputable def elimBodySpaceBound (M : MulOracle) (s : (ℕ × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × List ℕ))) : ℕ :=
  let aStart := s.1.1; let sqRoot := s.1.2.1; let bCut := s.1.2.2.1; let smallHi := s.1.2.2.2
  let X := s.2.1; let X' := s.2.2.1; let P_0 := s.2.2.2
  let L := (natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
    (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1
  let fuel := Nat.log 2 (smallHi + 1) + 2
  let bands := dyadicBandStreamsAux aStart smallHi X X' P_0 fuel
  let M_large := if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0
  2 * dyadicSpaceMax M aStart smallHi X X' P_0 fuel +
    2 * (if sqRoot ≤ bCut then 0 else largeElimSpaceBound M bCut X X' P_0) +
    7000 * L + 2000 * (gapStreamBits P_0 + 1) +
    300 * (runsGapBits bands + gapStreamBits M_large + 1)

/-- Helper machine: run dyadic bands + fold-merge to compute `M_small`. -/
private noncomputable def tmElimSmall (M : MulOracle) :
    TM2Spec elimStateEnc natListEnc
      (fun s => (dyadicBandStreamsAux s.1.1 s.1.2.2.2 s.2.1 s.2.2.1 s.2.2.2 (Nat.log 2 (s.1.2.2.2 + 1) + 2)).foldl mergeTwoGapStreams []) := by
  let mHdr : TM2Spec elimStateEnc (pairBitEnc natEnc (pairBitEnc natEnc nat2Enc)) (fun s => s.1) := TM2Spec.fst _ _
  let mRest : TM2Spec elimStateEnc elim3InEnc (fun s => s.2) := TM2Spec.snd _ _
  let mAStart : TM2Spec elimStateEnc natEnc (fun s => s.1.1) := TM2Spec.comp mHdr (TM2Spec.fst _ _)
  let mHdr2 : TM2Spec elimStateEnc (pairBitEnc natEnc nat2Enc) (fun s => s.1.2) := TM2Spec.comp mHdr (TM2Spec.snd _ _)
  let mHdr3 : TM2Spec elimStateEnc nat2Enc (fun s => s.1.2.2) := TM2Spec.comp mHdr2 (TM2Spec.snd _ _)
  let mSmallHi : TM2Spec elimStateEnc natEnc (fun s => s.1.2.2.2) := TM2Spec.comp mHdr3 (TM2Spec.snd _ _)
  let mBands := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mAStart mSmallHi) mRest) (tmDyadicBands M)
  let mSmall := TM2Spec.comp mBands tmFoldMergeGapStreams
  refine mSmall.weaken (fun _ => rfl)
    (fun s =>
      let L := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2.1).length +
        (natEnc s.1.2.2.2).length + (natEnc s.2.1).length + (natEnc s.2.2.1).length + 1
      let fuel := Nat.log 2 (s.1.2.2.2 + 1) + 2
      let bands := dyadicBandStreamsAux s.1.1 s.1.2.2.2 s.2.1 s.2.2.1 s.2.2.2 fuel
      4 * dyadicTimeSum M s.1.1 s.1.2.2.2 s.2.1 s.2.2.1 s.2.2.2 fuel +
        1500 * foldMergeCost 0 bands + 75000 * L + 11000 * (gapStreamBits s.2.2.2 + 1) +
        200 * (runsGapBits bands + 1))
    (fun s =>
      let L := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2.1).length +
        (natEnc s.1.2.2.2).length + (natEnc s.2.1).length + (natEnc s.2.2.1).length + 1
      let fuel := Nat.log 2 (s.1.2.2.2 + 1) + 2
      let bands := dyadicBandStreamsAux s.1.1 s.1.2.2.2 s.2.1 s.2.2.1 s.2.2.2 fuel
      dyadicSpaceMax M s.1.1 s.1.2.2.2 s.2.1 s.2.2.1 s.2.2.2 fuel +
        1400 * L + 350 * (gapStreamBits s.2.2.2 + 1) + 140 * (runsGapBits bands + 1))
    (fun ⟨⟨aStart, ⟨sqRoot, ⟨bCut, smallHi⟩⟩⟩, ⟨X, ⟨X', P_0⟩⟩⟩ => ?_)
    (fun ⟨⟨aStart, ⟨sqRoot, ⟨bCut, smallHi⟩⟩⟩, ⟨X, ⟨X', P_0⟩⟩⟩ => ?_)
  · set L := (natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
      (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1
    set G0 := gapStreamBits P_0
    set fuel := Nat.log 2 (smallHi + 1) + 2
    set bands := dyadicBandStreamsAux aStart smallHi X X' P_0 fuel
    set Rb := runsGapBits bands
    set M_small := bands.foldl mergeTwoGapStreams []
    set Dt := dyadicTimeSum M aStart smallHi X X' P_0 fuel
    set Fc := foldMergeCost 0 bands
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have haL : (natEnc aStart).length ≤ L := by dsimp only [L]; omega
    have hsqL : (natEnc sqRoot).length ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hshL : (natEnc smallHi).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hP0L : (natListEnc P_0).length = 2 * G0 := natListEnc_length_eq P_0
    have hHdr3L : (nat2Enc (bCut, smallHi)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hHdr2L : (pairBitEnc natEnc nat2Enc (sqRoot, (bCut, smallHi))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hHdrL : (pairBitEnc natEnc (pairBitEnc natEnc nat2Enc) (aStart, (sqRoot, (bCut, smallHi)))).length ≤ 6 * L + 6 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P_0)).length ≤ 2 * L + 2 * G0 + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hP0L]; omega
    have hRestL : (elim3InEnc (X, (X', P_0))).length ≤ 4 * L + 2 * G0 + 4 := by
      dsimp only [elim3InEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (elimStateEnc ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))).length ≤ 16 * L + 2 * G0 + 18 := by
      dsimp only [elimStateEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hBandsL : (listBitEnc natListEnc bands).length ≤ 4 * Rb := listBitEnc_natListEnc_length_le bands
    have hSmallBits : gapStreamBits M_small ≤ Rb := by
      have h := gapStreamBits_foldl_merge_le [] bands; simp [gapStreamBits_nil] at h; exact h
    have hSmallL : (natListEnc M_small).length ≤ 2 * Rb := by rw [natListEnc_length_eq]; omega
    have hHdr : mHdr.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 45 * L + 10 * G0 + 60 := by
      dsimp only [mHdr]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hRest : mRest.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 50 * L + 15 * G0 + 60 := by
      dsimp only [mRest]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hAStart : mAStart.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 220 * L + 40 * G0 + 280 := by
      have hf : (TM2Spec.fst natEnc (pairBitEnc natEnc nat2Enc)).timeOf (aStart, (sqRoot, (bCut, smallHi))) ≤ 16 * L + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mHdr _ _ hHdr hf) ?_; dsimp only; omega
    have hHdr2 : mHdr2.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 240 * L + 40 * G0 + 300 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc nat2Enc)).timeOf (aStart, (sqRoot, (bCut, smallHi))) ≤ 20 * L + 25 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mHdr _ _ hHdr hs) ?_; dsimp only; omega
    have hHdr3 : mHdr3.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 600 * L + 100 * G0 + 750 := by
      have hs : (TM2Spec.snd natEnc nat2Enc).timeOf (sqRoot, (bCut, smallHi)) ≤ 12 * L + 15 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mHdr2 _ _ hHdr2 hs) ?_; dsimp only; omega
    have hSmallHi : mSmallHi.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 1400 * L + 220 * G0 + 1700 := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf (bCut, smallHi) ≤ 6 * L + 10 := by rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mHdr3 _ _ hHdr3 hs) ?_; dsimp only; omega
    have hBands : mBands.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤
        2 * Dt + 35000 * L + 5000 * (G0 + 1) + 60 * Rb := by
      have hp1 := ae_pair_time mAStart mSmallHi _ hAStart hSmallHi
      have hp2 := ae_pair_time _ mRest _ hp1 hRest
      have hdb : (tmDyadicBands M).timeOf ((aStart, smallHi), (X, (X', P_0))) ≤
          Dt + 100 * L + 20 * G0 + 20 * Rb + 100 := by
        have h1 := tmDyadicBands_timeOf_le M aStart smallHi X X' P_0
        dsimp only at h1; dsimp only [L, Dt, Rb, bands, fuel, G0] at h1 ⊢; omega
      refine le_trans (ae_comp_time _ (tmDyadicBands M) _ hp2 hdb) ?_
      simp only [elim3InEnc, nat2Enc, pairBitEnc_length]; dsimp only [bands, fuel, Rb] at hBandsL ⊢
      linarith only [hP0L, haL, hsqL, hbL, hshL, hXL, hX'L, hBandsL, hL1]
    have hfm : tmFoldMergeGapStreams.timeOf bands ≤ 720 * Fc + 6 * Rb + 22 := tmFoldMergeGapStreams_timeOf_le bands
    refine le_trans (ae_comp_time mBands tmFoldMergeGapStreams _ hBands hfm) ?_
    dsimp only [G0, fuel, bands, Rb, M_small, Dt, Fc] at hInL hBandsL hSmallL ⊢
    linarith only [hInL, hBandsL, hSmallL, hL1]
  · set L := (natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
      (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1
    set G0 := gapStreamBits P_0
    set fuel := Nat.log 2 (smallHi + 1) + 2
    set bands := dyadicBandStreamsAux aStart smallHi X X' P_0 fuel
    set Rb := runsGapBits bands
    set M_small := bands.foldl mergeTwoGapStreams []
    set Ds := dyadicSpaceMax M aStart smallHi X X' P_0 fuel
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have haL : (natEnc aStart).length ≤ L := by dsimp only [L]; omega
    have hsqL : (natEnc sqRoot).length ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hshL : (natEnc smallHi).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hP0L : (natListEnc P_0).length = 2 * G0 := natListEnc_length_eq P_0
    have hHdr3L : (nat2Enc (bCut, smallHi)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hHdr2L : (pairBitEnc natEnc nat2Enc (sqRoot, (bCut, smallHi))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hHdrL : (pairBitEnc natEnc (pairBitEnc natEnc nat2Enc) (aStart, (sqRoot, (bCut, smallHi)))).length ≤ 6 * L + 6 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P_0)).length ≤ 2 * L + 2 * G0 + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hP0L]; omega
    have hRestL : (elim3InEnc (X, (X', P_0))).length ≤ 4 * L + 2 * G0 + 4 := by
      dsimp only [elim3InEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (elimStateEnc ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))).length ≤ 16 * L + 2 * G0 + 18 := by
      dsimp only [elimStateEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hBandsL : (listBitEnc natListEnc bands).length ≤ 4 * Rb := listBitEnc_natListEnc_length_le bands
    have hSmallBits : gapStreamBits M_small ≤ Rb := by
      have h := gapStreamBits_foldl_merge_le [] bands; simp [gapStreamBits_nil] at h; exact h
    have hSmallL : (natListEnc M_small).length ≤ 2 * Rb := by rw [natListEnc_length_eq]; omega
    have hHdr : mHdr.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 40 * L + 8 * G0 + 50 := by
      dsimp only [mHdr]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hRest : mRest.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 40 * L + 10 * G0 + 50 := by
      dsimp only [mRest]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hAStart : mAStart.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 100 * L + 20 * G0 + 120 := by
      have hf : (TM2Spec.fst natEnc (pairBitEnc natEnc nat2Enc)).spaceOf (aStart, (sqRoot, (bCut, smallHi))) ≤ 14 * L + 15 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mHdr _ _ hHdr hf) ?_; dsimp only; omega
    have hHdr2 : mHdr2.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 110 * L + 20 * G0 + 130 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc nat2Enc)).spaceOf (aStart, (sqRoot, (bCut, smallHi))) ≤ 16 * L + 18 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mHdr _ _ hHdr hs) ?_; dsimp only; omega
    have hHdr3 : mHdr3.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 160 * L + 30 * G0 + 200 := by
      have hs : (TM2Spec.snd natEnc nat2Enc).spaceOf (sqRoot, (bCut, smallHi)) ≤ 10 * L + 12 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mHdr2 _ _ hHdr2 hs) ?_; dsimp only; omega
    have hSmallHi : mSmallHi.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 220 * L + 40 * G0 + 260 := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf (bCut, smallHi) ≤ 6 * L + 5 := by rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mHdr3 _ _ hHdr3 hs) ?_; dsimp only; omega
    have hBands : mBands.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤
        Ds + 1200 * L + 300 * (G0 + 1) + 40 * (Rb + 1) := by
      have hp1 := ae_pair_space mAStart mSmallHi _ hAStart hSmallHi
      have hp2 := ae_pair_space _ mRest _ hp1 hRest
      have hdb : (tmDyadicBands M).spaceOf ((aStart, smallHi), (X, (X', P_0))) ≤
          Ds + 100 * L + 20 * G0 + 20 * Rb + 100 := by
        have h1 := tmDyadicBands_spaceOf_le M aStart smallHi X X' P_0
        dsimp only at h1; dsimp only [L, Ds, Rb, bands, fuel, G0] at h1 ⊢; omega
      refine le_trans (ae_comp_space _ (tmDyadicBands M) _ hp2 hdb) ?_
      simp only [elim3InEnc, nat2Enc, pairBitEnc_length]; dsimp only [bands, fuel, Rb] at hBandsL ⊢
      linarith only [hP0L, haL, hsqL, hbL, hshL, hXL, hX'L, hBandsL, hL1]
    have hfm : tmFoldMergeGapStreams.spaceOf bands ≤ 70 * (Rb + 1) := tmFoldMergeGapStreams_spaceOf_le bands
    refine le_trans (ae_comp_space mBands tmFoldMergeGapStreams _ hBands hfm) ?_
    dsimp only [G0, fuel, bands, Rb, M_small, Ds] at hInL hBandsL hSmallL ⊢
    linarith only [hInL, hBandsL, hSmallL, hL1]

/-- Helper machine: conditionally run `tmLargeMultElim M` to compute `M_large`. -/
private noncomputable def tmElimLarge (M : MulOracle) :
    TM2Spec elimStateEnc natListEnc
      (fun s => if s.1.2.1 ≤ s.1.2.2.1 then [] else largeMultElim s.1.2.2.1 s.2.1 s.2.2.1 s.2.2.2) := by
  let mHdr : TM2Spec elimStateEnc (pairBitEnc natEnc (pairBitEnc natEnc nat2Enc)) (fun s => s.1) := TM2Spec.fst _ _
  let mRest : TM2Spec elimStateEnc elim3InEnc (fun s => s.2) := TM2Spec.snd _ _
  let mHdr2 : TM2Spec elimStateEnc (pairBitEnc natEnc nat2Enc) (fun s => s.1.2) := TM2Spec.comp mHdr (TM2Spec.snd _ _)
  let mSq : TM2Spec elimStateEnc natEnc (fun s => s.1.2.1) := TM2Spec.comp mHdr2 (TM2Spec.fst _ _)
  let mHdr3 : TM2Spec elimStateEnc nat2Enc (fun s => s.1.2.2) := TM2Spec.comp mHdr2 (TM2Spec.snd _ _)
  let mBCut : TM2Spec elimStateEnc natEnc (fun s => s.1.2.2.1) := TM2Spec.comp mHdr3 (TM2Spec.fst _ _)
  let mX : TM2Spec elimStateEnc natEnc (fun s => s.2.1) := TM2Spec.comp mRest (TM2Spec.fst _ _)
  let mX'P : TM2Spec elimStateEnc (pairBitEnc natEnc natListEnc) (fun s => s.2.2) := TM2Spec.comp mRest (TM2Spec.snd _ _)
  let mX' : TM2Spec elimStateEnc natEnc (fun s => s.2.2.1) := TM2Spec.comp mX'P (TM2Spec.fst _ _)
  let mP0 : TM2Spec elimStateEnc natListEnc (fun s => s.2.2.2) := TM2Spec.comp mX'P (TM2Spec.snd _ _)
  let mSkipLarge : TM2Spec elimStateEnc boolBitEnc (fun s => decide (s.1.2.1 ≤ s.1.2.2.1)) :=
    TM2Spec.comp (TM2Spec.pair mSq mBCut) tmNatLe
  let mLargeRun := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mBCut (TM2Spec.pair mX mX')) mP0) (tmLargeMultElim M)
  let mLarge := TM2Spec.cond mSkipLarge (tmListNil elimStateEnc natEnc) mLargeRun
  refine mLarge.weaken (fun s => by
      dsimp only [mLarge, mSkipLarge, mLargeRun]; by_cases h : s.1.2.1 ≤ s.1.2.2.1 <;> simp [h])
    (fun s =>
      let L := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2.1).length +
        (natEnc s.1.2.2.2).length + (natEnc s.2.1).length + (natEnc s.2.2.1).length + 1
      let M_large := if s.1.2.1 ≤ s.1.2.2.1 then [] else largeMultElim s.1.2.2.1 s.2.1 s.2.2.1 s.2.2.2
      4 * (if s.1.2.1 ≤ s.1.2.2.1 then 0 else largeElimTimeBound M s.1.2.2.1 s.2.1 s.2.2.1 s.2.2.2) +
        200000 * L + 40000 * (gapStreamBits s.2.2.2 + 1) + 40 * gapStreamBits M_large)
    (fun s =>
      let L := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2.1).length +
        (natEnc s.1.2.2.2).length + (natEnc s.2.1).length + (natEnc s.2.2.1).length + 1
      let M_large := if s.1.2.1 ≤ s.1.2.2.1 then [] else largeMultElim s.1.2.2.1 s.2.1 s.2.2.1 s.2.2.2
      (if s.1.2.1 ≤ s.1.2.2.1 then 0 else largeElimSpaceBound M s.1.2.2.1 s.2.1 s.2.2.1 s.2.2.2) +
        3500 * L + 700 * (gapStreamBits s.2.2.2 + 1) + 20 * gapStreamBits M_large)
    (fun ⟨⟨aStart, ⟨sqRoot, ⟨bCut, smallHi⟩⟩⟩, ⟨X, ⟨X', P_0⟩⟩⟩ => ?_)
    (fun ⟨⟨aStart, ⟨sqRoot, ⟨bCut, smallHi⟩⟩⟩, ⟨X, ⟨X', P_0⟩⟩⟩ => ?_)
  · set L := (natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
      (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1
    set G0 := gapStreamBits P_0
    set M_large := if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0
    set Gl := gapStreamBits M_large
    set Lt := if sqRoot ≤ bCut then 0 else largeElimTimeBound M bCut X X' P_0
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have haL : (natEnc aStart).length ≤ L := by dsimp only [L]; omega
    have hsqL : (natEnc sqRoot).length ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hshL : (natEnc smallHi).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hP0L : (natListEnc P_0).length = 2 * G0 := natListEnc_length_eq P_0
    have hHdr3L : (nat2Enc (bCut, smallHi)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hHdr2L : (pairBitEnc natEnc nat2Enc (sqRoot, (bCut, smallHi))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hHdrL : (pairBitEnc natEnc (pairBitEnc natEnc nat2Enc) (aStart, (sqRoot, (bCut, smallHi)))).length ≤ 6 * L + 6 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P_0)).length ≤ 2 * L + 2 * G0 + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hP0L]; omega
    have hRestL : (elim3InEnc (X, (X', P_0))).length ≤ 4 * L + 2 * G0 + 4 := by
      dsimp only [elim3InEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (elimStateEnc ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))).length ≤ 16 * L + 2 * G0 + 18 := by
      dsimp only [elimStateEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hHdr : mHdr.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 45 * L + 10 * G0 + 60 := by
      dsimp only [mHdr]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
    have hRest : mRest.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 50 * L + 15 * G0 + 60 := by
      dsimp only [mRest]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
    have hHdr2 : mHdr2.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 240 * L + 40 * G0 + 300 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc nat2Enc)).timeOf (aStart, (sqRoot, (bCut, smallHi))) ≤ 20 * L + 25 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mHdr _ _ hHdr hs) ?_; dsimp only; omega
    have hSq : mSq.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 600 * L + 100 * G0 + 750 := by
      have hf : (TM2Spec.fst natEnc nat2Enc).timeOf (sqRoot, (bCut, smallHi)) ≤ 12 * L + 15 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mHdr2 _ _ hHdr2 hf) ?_; dsimp only; omega
    have hHdr3 : mHdr3.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 600 * L + 100 * G0 + 750 := by
      have hs : (TM2Spec.snd natEnc nat2Enc).timeOf (sqRoot, (bCut, smallHi)) ≤ 12 * L + 15 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mHdr2 _ _ hHdr2 hs) ?_; dsimp only; omega
    have hBCut : mBCut.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 1400 * L + 220 * G0 + 1700 := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf (bCut, smallHi) ≤ 6 * L + 10 := by rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mHdr3 _ _ hHdr3 hf) ?_; dsimp only; omega
    have hX : mX.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 260 * L + 80 * G0 + 300 := by
      have hf : (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)).timeOf (X, (X', P_0)) ≤ 12 * L + 6 * G0 + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mRest _ _ hRest hf) ?_; dsimp only; omega
    have hX'P : mX'P.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 260 * L + 80 * G0 + 300 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)).timeOf (X, (X', P_0)) ≤ 14 * L + 8 * G0 + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mRest _ _ hRest hs) ?_; dsimp only; omega
    have hX' : mX'.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 650 * L + 200 * G0 + 750 := by
      have hf : (TM2Spec.fst natEnc natListEnc).timeOf (X', P_0) ≤ 8 * L + 6 * G0 + 20 := by
        rw [tm2Spec_fst_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mX'P _ _ hX'P hf) ?_; dsimp only; omega
    have hP0 : mP0.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 650 * L + 200 * G0 + 750 := by
      have hs : (TM2Spec.snd natEnc natListEnc).timeOf (X', P_0) ≤ 8 * L + 8 * G0 + 20 := by
        rw [tm2Spec_snd_timeOf]; dsimp only; omega
      refine le_trans (ae_comp_time mX'P _ _ hX'P hs) ?_; dsimp only; omega
    have hSkip : mSkipLarge.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 20000 * L + 3000 * (G0 + 1) := by
      have hp := ae_pair_time mSq mBCut _ hSq hBCut
      have hle' : tmNatLe.timeOf (sqRoot, bCut) ≤ 18 * L + 30 := by
        have := tmNatLe_timeOf_le (sqRoot, bCut); dsimp only at this; omega
      have hSqBL : (nat2Enc (sqRoot, bCut)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
      refine le_trans (ae_comp_time _ tmNatLe _ hp hle') ?_
      dsimp only [mSq, mBCut, mHdr3, mHdr2, mHdr]
      simp only [boolBitEnc, List.length_singleton]
      linarith only [hInL, hsqL, hbL, hSqBL, hL1]
    by_cases hskip : sqRoot ≤ bCut
    · have hd : decide (sqRoot ≤ bCut) = true := decide_eq_true hskip
      have hnil : (tmListNil elimStateEnc natEnc).timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤
          34 * L + 4 * G0 + 40 := by
        have := tmListNil_timeOf_le elimStateEnc natEnc ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))); omega
      refine le_trans (ae_cond_time mSkipLarge (tmListNil elimStateEnc natEnc) mLargeRun _ hSkip
        (tBranch := 34 * L + 4 * G0 + 40) (by simp only [hd, ↓reduceIte]; exact hnil)) ?_
      simp only [hd, ↓reduceIte, listBitEnc, List.length_nil]
      dsimp only [G0, M_large, Gl, Lt] at hInL ⊢
      simp only [hskip, ↓reduceIte, gapStreamBits_nil]
      linarith only [hInL, hL1]
    · have hd : decide (sqRoot ≤ bCut) = false := decide_eq_false hskip
      have hLr : mLargeRun.timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤
          2 * Lt + 70000 * L + 12000 * (G0 + 1) + 12 * Gl := by
        have hpXX' := ae_pair_time mX mX' _ hX hX'
        have hpCtx := ae_pair_time mBCut _ _ hBCut hpXX'
        have hpIn := ae_pair_time _ mP0 _ hpCtx hP0
        have hle : (tmLargeMultElim M).timeOf ((bCut, (X, X')), P_0) ≤ Lt := by
          dsimp only [Lt]; simp only [hskip, ↓reduceIte]; exact le_rfl
        refine le_trans (ae_comp_time _ (tmLargeMultElim M) _ hpIn hle) ?_
        simp only [nat2Enc, pairBitEnc_length, natListEnc_length_eq]
        have hGl_eq : gapStreamBits (largeMultElim bCut X X' P_0) = Gl := by dsimp only [Gl, M_large]; simp [hskip]
        rw [hGl_eq]
        linarith only [hP0L, haL, hsqL, hbL, hshL, hXL, hX'L, hL1]
      refine le_trans (ae_cond_time mSkipLarge (tmListNil elimStateEnc natEnc) mLargeRun _ hSkip
        (tBranch := 2 * Lt + 70000 * L + 12000 * (G0 + 1) + 12 * Gl)
        (by simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hLr)) ?_
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have hLargeL' : (listBitEnc natEnc (largeMultElim bCut X X' P_0)).length = 2 * Gl := by
        change (natListEnc _).length = _; rw [natListEnc_length_eq]; dsimp only [Gl, M_large]; simp [hskip]
      dsimp only [G0, M_large, Gl, Lt] at hInL hLargeL' ⊢
      linarith only [hInL, hLargeL', hL1]
  · set L := (natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
      (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1
    set G0 := gapStreamBits P_0
    set M_large := if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0
    set Gl := gapStreamBits M_large
    set Ls := if sqRoot ≤ bCut then 0 else largeElimSpaceBound M bCut X X' P_0
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have haL : (natEnc aStart).length ≤ L := by dsimp only [L]; omega
    have hsqL : (natEnc sqRoot).length ≤ L := by dsimp only [L]; omega
    have hbL : (natEnc bCut).length ≤ L := by dsimp only [L]; omega
    have hshL : (natEnc smallHi).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have hP0L : (natListEnc P_0).length = 2 * G0 := natListEnc_length_eq P_0
    have hHdr3L : (nat2Enc (bCut, smallHi)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
    have hHdr2L : (pairBitEnc natEnc nat2Enc (sqRoot, (bCut, smallHi))).length ≤ 4 * L + 4 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hHdrL : (pairBitEnc natEnc (pairBitEnc natEnc nat2Enc) (aStart, (sqRoot, (bCut, smallHi)))).length ≤ 6 * L + 6 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hX'PL : (pairBitEnc natEnc natListEnc (X', P_0)).length ≤ 2 * L + 2 * G0 + 2 := by
      rw [pairBitEnc_length]; dsimp only; rw [hP0L]; omega
    have hRestL : (elim3InEnc (X, (X', P_0))).length ≤ 4 * L + 2 * G0 + 4 := by
      dsimp only [elim3InEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hInL : (elimStateEnc ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))).length ≤ 16 * L + 2 * G0 + 18 := by
      dsimp only [elimStateEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hHdr : mHdr.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 40 * L + 8 * G0 + 50 := by
      dsimp only [mHdr]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
    have hRest : mRest.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 40 * L + 10 * G0 + 50 := by
      dsimp only [mRest]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
    have hHdr2 : mHdr2.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 110 * L + 20 * G0 + 130 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc nat2Enc)).spaceOf (aStart, (sqRoot, (bCut, smallHi))) ≤ 16 * L + 18 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mHdr _ _ hHdr hs) ?_; dsimp only; omega
    have hSq : mSq.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 160 * L + 30 * G0 + 200 := by
      have hf : (TM2Spec.fst natEnc nat2Enc).spaceOf (sqRoot, (bCut, smallHi)) ≤ 10 * L + 12 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mHdr2 _ _ hHdr2 hf) ?_; dsimp only; omega
    have hHdr3 : mHdr3.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 160 * L + 30 * G0 + 200 := by
      have hs : (TM2Spec.snd natEnc nat2Enc).spaceOf (sqRoot, (bCut, smallHi)) ≤ 10 * L + 12 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mHdr2 _ _ hHdr2 hs) ?_; dsimp only; omega
    have hBCut : mBCut.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 220 * L + 40 * G0 + 260 := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf (bCut, smallHi) ≤ 6 * L + 5 := by rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mHdr3 _ _ hHdr3 hf) ?_; dsimp only; omega
    have hX : mX.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 100 * L + 30 * G0 + 120 := by
      have hf : (TM2Spec.fst natEnc (pairBitEnc natEnc natListEnc)).spaceOf (X, (X', P_0)) ≤ 10 * L + 4 * G0 + 10 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mRest _ _ hRest hf) ?_; dsimp only; omega
    have hX'P : mX'P.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 100 * L + 30 * G0 + 120 := by
      have hs : (TM2Spec.snd natEnc (pairBitEnc natEnc natListEnc)).spaceOf (X, (X', P_0)) ≤ 12 * L + 6 * G0 + 10 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mRest _ _ hRest hs) ?_; dsimp only; omega
    have hX' : mX'.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 180 * L + 60 * G0 + 200 := by
      have hf : (TM2Spec.fst natEnc natListEnc).spaceOf (X', P_0) ≤ 6 * L + 4 * G0 + 10 := by
        rw [tm2Spec_fst_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mX'P _ _ hX'P hf) ?_; dsimp only; omega
    have hP0 : mP0.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 180 * L + 60 * G0 + 200 := by
      have hs : (TM2Spec.snd natEnc natListEnc).spaceOf (X', P_0) ≤ 6 * L + 6 * G0 + 10 := by
        rw [tm2Spec_snd_spaceOf]; dsimp only; omega
      refine le_trans (ae_comp_space mX'P _ _ hX'P hs) ?_; dsimp only; omega
    have hSkip : mSkipLarge.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤ 1200 * L + 200 * (G0 + 1) := by
      have hp := ae_pair_space mSq mBCut _ hSq hBCut
      have hle' : tmNatLe.spaceOf (sqRoot, bCut) ≤ 15 * L + 30 := by
        have := tmNatLe_spaceOf_le (sqRoot, bCut); dsimp only at this; omega
      have hSqBL : (nat2Enc (sqRoot, bCut)).length ≤ 2 * L + 2 := by rw [pairBitEnc_length]; dsimp only; omega
      refine le_trans (ae_comp_space _ tmNatLe _ hp hle') ?_
      dsimp only [mSq, mBCut, mHdr3, mHdr2, mHdr]
      simp only [boolBitEnc, List.length_singleton]
      linarith only [hInL, hsqL, hbL, hSqBL, hL1]
    by_cases hskip : sqRoot ≤ bCut
    · have hd : decide (sqRoot ≤ bCut) = true := decide_eq_true hskip
      have hnil : (tmListNil elimStateEnc natEnc).spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤
          18 * L + 2 * G0 + 25 := by
        have := tmListNil_spaceOf_le elimStateEnc natEnc ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))); omega
      refine le_trans (ae_cond_space mSkipLarge (tmListNil elimStateEnc natEnc) mLargeRun _ hSkip
        (sBranch := 18 * L + 2 * G0 + 25) (by simp only [hd, ↓reduceIte]; exact hnil)) ?_
      simp only [hd, ↓reduceIte, listBitEnc, List.length_nil]
      dsimp only [G0, M_large, Gl, Ls] at hInL ⊢
      simp only [hskip, ↓reduceIte, gapStreamBits_nil]
      linarith only [hInL, hL1]
    · have hd : decide (sqRoot ≤ bCut) = false := decide_eq_false hskip
      have hLr : mLargeRun.spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤
          Ls + 1600 * L + 380 * (G0 + 1) + 6 * Gl := by
        have hpXX' := ae_pair_space mX mX' _ hX hX'
        have hpCtx := ae_pair_space mBCut _ _ hBCut hpXX'
        have hpIn := ae_pair_space _ mP0 _ hpCtx hP0
        have hle : (tmLargeMultElim M).spaceOf ((bCut, (X, X')), P_0) ≤ Ls := by
          dsimp only [Ls]; simp only [hskip, ↓reduceIte]; exact le_rfl
        refine le_trans (ae_comp_space _ (tmLargeMultElim M) _ hpIn hle) ?_
        simp only [nat2Enc, pairBitEnc_length, natListEnc_length_eq]
        have hGl_eq : gapStreamBits (largeMultElim bCut X X' P_0) = Gl := by dsimp only [Gl, M_large]; simp [hskip]
        rw [hGl_eq]
        linarith only [hP0L, haL, hsqL, hbL, hshL, hXL, hX'L, hL1]
      refine le_trans (ae_cond_space mSkipLarge (tmListNil elimStateEnc natEnc) mLargeRun _ hSkip
        (sBranch := Ls + 1600 * L + 380 * (G0 + 1) + 6 * Gl)
        (by simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hLr)) ?_
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have hLargeL' : (listBitEnc natEnc (largeMultElim bCut X X' P_0)).length = 2 * Gl := by
        change (natListEnc _).length = _; rw [natListEnc_length_eq]; dsimp only [Gl, M_large]; simp [hskip]
      dsimp only [G0, M_large, Gl, Ls] at hInL hLargeL' ⊢
      linarith only [hInL, hLargeL', hL1]

private noncomputable def tmElimBody (M : MulOracle) :
    TM2Spec elimStateEnc natListEnc elimBodyFn := by
  let mFull := TM2Spec.comp (TM2Spec.pair (tmElimSmall M) (tmElimLarge M)) tmMergeTwoGapStreams
  refine mFull.weaken (fun _ => rfl)
    (elimBodyTimeBound M)
    (elimBodySpaceBound M)
    (fun ⟨⟨aStart, ⟨sqRoot, ⟨bCut, smallHi⟩⟩⟩, ⟨X, ⟨X', P_0⟩⟩⟩ => ?_)
    (fun ⟨⟨aStart, ⟨sqRoot, ⟨bCut, smallHi⟩⟩⟩, ⟨X, ⟨X', P_0⟩⟩⟩ => ?_)
  · dsimp only [elimBodyTimeBound]
    set L := (natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
      (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1
    set G0 := gapStreamBits P_0
    set fuel := Nat.log 2 (smallHi + 1) + 2
    set bands := dyadicBandStreamsAux aStart smallHi X X' P_0 fuel
    set Rb := runsGapBits bands
    set M_small := bands.foldl mergeTwoGapStreams []
    set M_large := if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0
    set Gl := gapStreamBits M_large
    set Dt := dyadicTimeSum M aStart smallHi X X' P_0 fuel
    set Fc := foldMergeCost 0 bands
    set Lt := if sqRoot ≤ bCut then 0 else largeElimTimeBound M bCut X X' P_0
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hInL : (elimStateEnc ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))).length ≤ 16 * L + 2 * G0 + 18 := by
      dsimp only [elimStateEnc, elim3InEnc]
      rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length,
        pairBitEnc_length, natListEnc_length_eq]; dsimp only [L, G0]; omega
    have hSmallBits : gapStreamBits M_small ≤ Rb := by
      have h := gapStreamBits_foldl_merge_le [] bands; simp [gapStreamBits_nil] at h; exact h
    have hSmallL : (natListEnc M_small).length ≤ 2 * Rb := by rw [natListEnc_length_eq]; omega
    have hLargeL : (natListEnc M_large).length = 2 * Gl := natListEnc_length_eq M_large
    have hOutL : (natListEnc (mergeTwoGapStreams M_small M_large)).length ≤ 2 * Rb + 2 * Gl := by
      rw [natListEnc_length_eq]; have := gapStreamBits_mergeTwoGapStreams_le_sum M_small M_large; omega
    have hPairL : (pairBitEnc natListEnc natListEnc (M_small, M_large)).length ≤ 4 * Rb + 2 * Gl + 2 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hSmall : (tmElimSmall M).timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤
        4 * Dt + 1500 * Fc + 75000 * L + 11000 * (G0 + 1) + 200 * (Rb + 1) := le_rfl
    have hLarge : (tmElimLarge M).timeOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤
        4 * Lt + 200000 * L + 40000 * (G0 + 1) + 40 * Gl := le_rfl
    have hp := ae_pair_time (tmElimSmall M) (tmElimLarge M) _ hSmall hLarge
    have hmg : tmMergeTwoGapStreams.timeOf (M_small, M_large) ≤ 340 * (Rb + Gl + 1) := by
      have h1 := tmMergeTwoGapStreams_timeOf_le M_small M_large; omega
    refine le_trans (ae_comp_time _ tmMergeTwoGapStreams _ hp hmg) ?_
    dsimp only [G0, fuel, bands, Rb, M_small, M_large, Gl, Dt, Fc, Lt] at hInL hSmallL hLargeL hPairL hOutL ⊢
    clear hSmallBits hSmall hLarge hp hmg
    omega
  · dsimp only [elimBodySpaceBound]
    set L := (natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
      (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1
    set G0 := gapStreamBits P_0
    set fuel := Nat.log 2 (smallHi + 1) + 2
    set bands := dyadicBandStreamsAux aStart smallHi X X' P_0 fuel
    set Rb := runsGapBits bands
    set M_small := bands.foldl mergeTwoGapStreams []
    set M_large := if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0
    set Gl := gapStreamBits M_large
    set Ds := dyadicSpaceMax M aStart smallHi X X' P_0 fuel
    set Ls := if sqRoot ≤ bCut then 0 else largeElimSpaceBound M bCut X X' P_0
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hInL : (elimStateEnc ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))).length ≤ 16 * L + 2 * G0 + 18 := by
      dsimp only [elimStateEnc, elim3InEnc]
      rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length,
        pairBitEnc_length, natListEnc_length_eq]; dsimp only [L, G0]; omega
    have hSmallBits : gapStreamBits M_small ≤ Rb := by
      have h := gapStreamBits_foldl_merge_le [] bands; simp [gapStreamBits_nil] at h; exact h
    have hSmallL : (natListEnc M_small).length ≤ 2 * Rb := by rw [natListEnc_length_eq]; omega
    have hLargeL : (natListEnc M_large).length = 2 * Gl := natListEnc_length_eq M_large
    have hOutL : (natListEnc (mergeTwoGapStreams M_small M_large)).length ≤ 2 * Rb + 2 * Gl := by
      rw [natListEnc_length_eq]; have := gapStreamBits_mergeTwoGapStreams_le_sum M_small M_large; omega
    have hPairL : (pairBitEnc natListEnc natListEnc (M_small, M_large)).length ≤ 4 * Rb + 2 * Gl + 2 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hSmall : (tmElimSmall M).spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤
        Ds + 1400 * L + 350 * (G0 + 1) + 140 * (Rb + 1) := le_rfl
    have hLarge : (tmElimLarge M).spaceOf ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0))) ≤
        Ls + 3500 * L + 700 * (G0 + 1) + 20 * Gl := le_rfl
    have hp := ae_pair_space (tmElimSmall M) (tmElimLarge M) _ hSmall hLarge
    have hmg : tmMergeTwoGapStreams.spaceOf (M_small, M_large) ≤ 44 * (Rb + Gl + 1) := by
      have h1 := tmMergeTwoGapStreams_spaceOf_le M_small M_large; omega
    refine le_trans (ae_comp_space _ tmMergeTwoGapStreams _ hp hmg) ?_
    dsimp only [G0, fuel, bands, Rb, M_small, M_large, Gl, Ds, Ls] at hInL hSmallL hLargeL hPairL hOutL ⊢
    clear hSmallBits hSmall hLarge hp hmg
    omega

/-- Closed-form total time bound for `tmEliminateOddSquaresFrom M (A, (X, (X', P_gaps)))`. -/
noncomputable def elimTimeBound (M : MulOracle) (A X X' : ℕ) (P_gaps : List ℕ) : ℕ :=
  let aStart := oddStart A
  let sqRoot := Nat.sqrt X'
  let bCut := max aStart (Nat.sqrt sqRoot)
  let smallHi := min bCut sqRoot
  let P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P_gaps
  let L := (natEnc A).length + (natEnc X).length + (natEnc X').length + 1
  1200000000000000 * L ^ 2 + 25000 * mulTimeBound M (2 * L) +
    250000000 * (gapStreamBits P_gaps + 1) +
    3 * elimBodyTimeBound M ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))

/-- Closed-form total working-space bound for `tmEliminateOddSquaresFrom M (A, (X, (X', P_gaps)))`. -/
noncomputable def elimSpaceBound (M : MulOracle) (A X X' : ℕ) (P_gaps : List ℕ) : ℕ :=
  let aStart := oddStart A
  let sqRoot := Nat.sqrt X'
  let bCut := max aStart (Nat.sqrt sqRoot)
  let smallHi := min bCut sqRoot
  let P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P_gaps
  let L := (natEnc A).length + (natEnc X).length + (natEnc X').length + 1
  2500000 * L + 2 * mulSpaceBound M (2 * L) +
    6000 * (gapStreamBits P_gaps + 1) +
    2 * elimBodySpaceBound M ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))

/-- **Main Exported Machine (Proposition 2, arbitrary odd threshold `A`):**
Given `(A, (X, (X', P_gaps)))` where `P_gaps` is a gap-encoded prime stream, computes the exact
gap-encoded sorted stream `elimOddSquaresFrom A X X' P_gaps` of all odd-square-prime multiples
`a^2 * p ∈ [X, X')` with odd `a ≥ A` and `p ∈ gapDecode P_gaps`! -/
noncomputable def tmEliminateOddSquaresFrom (M : MulOracle) :
    TM2Spec elimInEnc natListEnc (fun x => elimOddSquaresFrom x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let mFull := TM2Spec.comp (tmElimSetup M) (tmElimBody M)
  refine mFull.weaken (fun ⟨A, ⟨X, ⟨X', P⟩⟩⟩ => by
      dsimp only [mFull, elimBodyFn, elimOddSquaresFrom, largeMultElim])
    (fun x => elimTimeBound M x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => elimSpaceBound M x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun ⟨A, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
    (fun ⟨A, ⟨X, ⟨X', P⟩⟩⟩ => ?_)
  · dsimp only [elimTimeBound]
    set L := (natEnc A).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set aStart := oddStart A
    set sqRoot := Nat.sqrt X'
    set bCut := max aStart (Nat.sqrt sqRoot)
    set smallHi := min bCut sqRoot
    set P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P
    set st := ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hAL : (natEnc A).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have haStartL : (natEnc aStart).length ≤ L := by
      dsimp only [aStart, oddStart]; split_ifs
      · omega
      · by_cases h0 : A = 0
        · subst h0; simp [natEnc_length_one]; omega
        · have hpos : 1 ≤ (natEnc A).length := by
            have := natEnc_length_mono (Nat.pos_of_ne_zero h0); rw [natEnc_length_one] at this; omega
          have := natEnc_length_add_le A 1; rw [natEnc_length_one] at this; dsimp only [L]; omega
    have hSqL : (natEnc sqRoot).length ≤ L := le_trans (natEnc_length_mono (Nat.sqrt_le_self X')) hX'L
    have hBCutL : (natEnc bCut).length ≤ L := by
      dsimp only [bCut]; rcases max_choice aStart (Nat.sqrt sqRoot) with h | h <;> rw [h]
      · exact haStartL
      · exact le_trans (natEnc_length_mono (Nat.sqrt_le_self sqRoot)) hSqL
    have hSmallHiL : (natEnc smallHi).length ≤ L :=
      le_trans (natEnc_length_mono (min_le_right bCut sqRoot)) hSqL
    have hP0Bits : gapStreamBits P_0 ≤ G + 1 := gapStreamBits_scanRangeGaps_le _ _ P
    have hInL : (elimInEnc (A, (X, (X', P)))).length ≤ 6 * L + 2 * G + 6 := by
      dsimp only [elimInEnc]
      rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only; omega
    have hStL : (elimStateEnc st).length ≤ 16 * L + 2 * G + 20 := by
      dsimp only [elimStateEnc, elim3InEnc, st]
      rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length,
        pairBitEnc_length, natListEnc_length_eq]; dsimp only; omega
    have hOutL : 4 * (natListEnc (elimBodyFn st)).length ≤ elimBodyTimeBound M st := by
      rw [natListEnc_length_eq]
      have h1 : gapStreamBits (elimBodyFn st) ≤
          runsGapBits (dyadicBandStreamsAux aStart smallHi X X' P_0 (Nat.log 2 (smallHi + 1) + 2)) +
          gapStreamBits (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0) := by
        dsimp only [elimBodyFn, st]
        have hm := gapStreamBits_mergeTwoGapStreams_le_sum
          ((dyadicBandStreamsAux aStart smallHi X X' P_0 (Nat.log 2 (smallHi + 1) + 2)).foldl mergeTwoGapStreams [])
          (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0)
        have hf := gapStreamBits_foldl_merge_le [] (dyadicBandStreamsAux aStart smallHi X X' P_0 (Nat.log 2 (smallHi + 1) + 2))
        simp [gapStreamBits_nil] at hf; omega
      dsimp only [elimBodyTimeBound, st] at h1 ⊢; omega
    have hSetup : (tmElimSetup M).timeOf (A, (X, (X', P))) ≤
        500000000000000 * L ^ 2 + 10000 * mulTimeBound M (2 * L) + 100000000 * (G + 1) := le_rfl
    have hBody : (tmElimBody M).timeOf st ≤ elimBodyTimeBound M st := le_rfl
    refine le_trans (ae_comp_time (tmElimSetup M) (tmElimBody M) (A, (X, (X', P))) hSetup hBody) ?_
    dsimp only [st, G, aStart, sqRoot, bCut, smallHi, P_0] at hStL hOutL ⊢
    linarith only [hInL, hStL, hOutL, hL1, hLsq]
  · dsimp only [elimSpaceBound]
    set L := (natEnc A).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    set aStart := oddStart A
    set sqRoot := Nat.sqrt X'
    set bCut := max aStart (Nat.sqrt sqRoot)
    set smallHi := min bCut sqRoot
    set P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P
    set st := ((aStart, (sqRoot, (bCut, smallHi))), (X, (X', P_0)))
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hAL : (natEnc A).length ≤ L := by dsimp only [L]; omega
    have hXL : (natEnc X).length ≤ L := by dsimp only [L]; omega
    have hX'L : (natEnc X').length ≤ L := by dsimp only [L]; omega
    have haStartL : (natEnc aStart).length ≤ L := by
      dsimp only [aStart, oddStart]; split_ifs
      · omega
      · by_cases h0 : A = 0
        · subst h0; simp [natEnc_length_one]; omega
        · have hpos : 1 ≤ (natEnc A).length := by
            have := natEnc_length_mono (Nat.pos_of_ne_zero h0); rw [natEnc_length_one] at this; omega
          have := natEnc_length_add_le A 1; rw [natEnc_length_one] at this; dsimp only [L]; omega
    have hSqL : (natEnc sqRoot).length ≤ L := le_trans (natEnc_length_mono (Nat.sqrt_le_self X')) hX'L
    have hBCutL : (natEnc bCut).length ≤ L := by
      dsimp only [bCut]; rcases max_choice aStart (Nat.sqrt sqRoot) with h | h <;> rw [h]
      · exact haStartL
      · exact le_trans (natEnc_length_mono (Nat.sqrt_le_self sqRoot)) hSqL
    have hSmallHiL : (natEnc smallHi).length ≤ L :=
      le_trans (natEnc_length_mono (min_le_right bCut sqRoot)) hSqL
    have hP0Bits : gapStreamBits P_0 ≤ G + 1 := gapStreamBits_scanRangeGaps_le _ _ P
    have hInL : (elimInEnc (A, (X, (X', P)))).length ≤ 6 * L + 2 * G + 6 := by
      dsimp only [elimInEnc]
      rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only; omega
    have hStL : (elimStateEnc st).length ≤ 16 * L + 2 * G + 20 := by
      dsimp only [elimStateEnc, elim3InEnc, st]
      rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length,
        pairBitEnc_length, natListEnc_length_eq]; dsimp only; omega
    have hOutL : 2 * (natListEnc (elimBodyFn st)).length ≤ elimBodySpaceBound M st := by
      rw [natListEnc_length_eq]
      have h1 : gapStreamBits (elimBodyFn st) ≤
          runsGapBits (dyadicBandStreamsAux aStart smallHi X X' P_0 (Nat.log 2 (smallHi + 1) + 2)) +
          gapStreamBits (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0) := by
        dsimp only [elimBodyFn, st]
        have hm := gapStreamBits_mergeTwoGapStreams_le_sum
          ((dyadicBandStreamsAux aStart smallHi X X' P_0 (Nat.log 2 (smallHi + 1) + 2)).foldl mergeTwoGapStreams [])
          (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0)
        have hf := gapStreamBits_foldl_merge_le [] (dyadicBandStreamsAux aStart smallHi X X' P_0 (Nat.log 2 (smallHi + 1) + 2))
        simp [gapStreamBits_nil] at hf; omega
      dsimp only [elimBodySpaceBound, st] at h1 ⊢; omega
    have hSetup : (tmElimSetup M).spaceOf (A, (X, (X', P))) ≤
        2000000 * L + 2 * mulSpaceBound M (2 * L) + 5000 * (G + 1) := le_rfl
    have hBody : (tmElimBody M).spaceOf st ≤ elimBodySpaceBound M st := le_rfl
    refine le_trans (ae_comp_space (tmElimSetup M) (tmElimBody M) (A, (X, (X', P))) hSetup hBody) ?_
    dsimp only [st, G, aStart, sqRoot, bCut, smallHi, P_0] at hStL hOutL ⊢
    linarith only [hInL, hStL, hOutL, hL1]

/-- **Theorem 2 Specialization (`A = 3`):**
Given `(X, (X', P_gaps))`, computes the exact gap-encoded sorted stream of all odd-square-prime
multiples `a^2 * p ∈ [X, X')` with odd `a ≥ 3` and `p ∈ gapDecode P_gaps`. -/
noncomputable def tmEliminateOddSquares (M : MulOracle) :
    TM2Spec elim3InEnc natListEnc (fun x => elimOddSquares x.1 x.2.1 x.2.2) := by
  let mFull := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const elim3InEnc natEnc 3) (TM2Spec.id elim3InEnc))
    (tmEliminateOddSquaresFrom M)
  refine mFull.weaken (fun _ => rfl)
    (fun x => 4 * elimTimeBound M 3 x.1 x.2.1 x.2.2)
    (fun x => 3 * elimSpaceBound M 3 x.1 x.2.1 x.2.2)
    (fun ⟨X, ⟨X', P⟩⟩ => ?_)
    (fun ⟨X, ⟨X', P⟩⟩ => ?_)
  · set L := (natEnc 3).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have h3 : (natEnc 3).length = 2 := rfl
    have hInL : (elim3InEnc (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      dsimp only [elim3InEnc]; rw [pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only [L]; omega
    have hPairL : (elimInEnc (3, (X, (X', P)))).length ≤ 4 * L + 2 * G + 10 := by
      dsimp only [elimInEnc]; rw [pairBitEnc_length]; dsimp only [elim3InEnc] at hInL ⊢; omega
    have hOutL : 4 * (natListEnc (elimOddSquaresFrom 3 X X' P)).length ≤ elimTimeBound M 3 X X' P := by
      rw [natListEnc_length_eq]
      have h1 : gapStreamBits (elimOddSquaresFrom 3 X X' P) ≤
          runsGapBits (dyadicBandStreamsAux (oddStart 3) (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X'))
            X X' (scanRangeGaps 0 (ceilDiv X' (oddStart 3 * oddStart 3)) P)
            (Nat.log 2 (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X') + 1) + 2)) +
          gapStreamBits (if Nat.sqrt X' ≤ max (oddStart 3) (Nat.sqrt (Nat.sqrt X')) then []
            else largeMultElim (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) X X'
              (scanRangeGaps 0 (ceilDiv X' (oddStart 3 * oddStart 3)) P)) := by
        dsimp only [elimOddSquaresFrom]
        have hm := gapStreamBits_mergeTwoGapStreams_le_sum
          ((dyadicBandStreamsAux (oddStart 3) (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X'))
            X X' (scanRangeGaps 0 (ceilDiv X' (oddStart 3 * oddStart 3)) P)
            (Nat.log 2 (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X') + 1) + 2)).foldl mergeTwoGapStreams [])
          (if Nat.sqrt X' ≤ max (oddStart 3) (Nat.sqrt (Nat.sqrt X')) then []
            else largeMultElim (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) X X'
              (scanRangeGaps 0 (ceilDiv X' (oddStart 3 * oddStart 3)) P))
        dsimp only [largeMultElim] at hm ⊢
        have hf := gapStreamBits_foldl_merge_le []
          (dyadicBandStreamsAux (oddStart 3) (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X'))
            X X' (scanRangeGaps 0 (ceilDiv X' (oddStart 3 * oddStart 3)) P)
            (Nat.log 2 (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X') + 1) + 2))
        simp [gapStreamBits_nil] at hf; omega
      dsimp only [elimTimeBound, elimBodyTimeBound]; omega
    have hc3 : (TM2Spec.const elim3InEnc natEnc 3).timeOf (X, (X', P)) ≤ 8 * L + 4 * G + 15 := by
      rw [tm2Spec_const_timeOf]; omega
    have hid : (TM2Spec.id elim3InEnc).timeOf (X, (X', P)) ≤ 16 * L + 8 * G + 25 := by
      rw [tm2Spec_id_timeOf]; omega
    have hp := ae_pair_time (TM2Spec.const elim3InEnc natEnc 3) (TM2Spec.id elim3InEnc) (X, (X', P)) hc3 hid
    have he : (tmEliminateOddSquaresFrom M).timeOf (3, (X, (X', P))) ≤ elimTimeBound M 3 X X' P := le_rfl
    refine le_trans (ae_comp_time _ (tmEliminateOddSquaresFrom M) (X, (X', P)) hp he) ?_
    have hEt : 1200000000000000 * L ^ 2 + 250000000 * (G + 1) ≤ elimTimeBound M 3 X X' P := by
      dsimp only [elimTimeBound, L, G]; omega
    dsimp only [elimInEnc, elim3InEnc] at hInL hPairL hOutL ⊢
    linarith only [hInL, hPairL, hOutL, hEt, hL1, hLsq, h3]
  · set L := (natEnc 3).length + (natEnc X).length + (natEnc X').length + 1
    set G := gapStreamBits P
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have h3 : (natEnc 3).length = 2 := rfl
    have hInL : (elim3InEnc (X, (X', P))).length ≤ 4 * L + 2 * G + 4 := by
      dsimp only [elim3InEnc]; rw [pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]; dsimp only [L]; omega
    have hPairL : (elimInEnc (3, (X, (X', P)))).length ≤ 4 * L + 2 * G + 10 := by
      dsimp only [elimInEnc]; rw [pairBitEnc_length]; dsimp only [elim3InEnc] at hInL ⊢; omega
    have hOutL : 4 * (natListEnc (elimOddSquaresFrom 3 X X' P)).length ≤ elimSpaceBound M 3 X X' P := by
      rw [natListEnc_length_eq]
      have h1 : gapStreamBits (elimOddSquaresFrom 3 X X' P) ≤
          runsGapBits (dyadicBandStreamsAux (oddStart 3) (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X'))
            X X' (scanRangeGaps 0 (ceilDiv X' (oddStart 3 * oddStart 3)) P)
            (Nat.log 2 (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X') + 1) + 2)) +
          gapStreamBits (if Nat.sqrt X' ≤ max (oddStart 3) (Nat.sqrt (Nat.sqrt X')) then []
            else largeMultElim (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) X X'
              (scanRangeGaps 0 (ceilDiv X' (oddStart 3 * oddStart 3)) P)) := by
        dsimp only [elimOddSquaresFrom]
        have hm := gapStreamBits_mergeTwoGapStreams_le_sum
          ((dyadicBandStreamsAux (oddStart 3) (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X'))
            X X' (scanRangeGaps 0 (ceilDiv X' (oddStart 3 * oddStart 3)) P)
            (Nat.log 2 (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X') + 1) + 2)).foldl mergeTwoGapStreams [])
          (if Nat.sqrt X' ≤ max (oddStart 3) (Nat.sqrt (Nat.sqrt X')) then []
            else largeMultElim (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) X X'
              (scanRangeGaps 0 (ceilDiv X' (oddStart 3 * oddStart 3)) P))
        dsimp only [largeMultElim] at hm ⊢
        have hf := gapStreamBits_foldl_merge_le []
          (dyadicBandStreamsAux (oddStart 3) (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X'))
            X X' (scanRangeGaps 0 (ceilDiv X' (oddStart 3 * oddStart 3)) P)
            (Nat.log 2 (min (max (oddStart 3) (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X') + 1) + 2))
        simp [gapStreamBits_nil] at hf; omega
      dsimp only [elimSpaceBound, elimBodySpaceBound]; omega
    have hc3 : (TM2Spec.const elim3InEnc natEnc 3).spaceOf (X, (X', P)) ≤ 10 * L + 5 * G + 15 := by
      rw [tm2Spec_const_spaceOf]; omega
    have hid : (TM2Spec.id elim3InEnc).spaceOf (X, (X', P)) ≤ 20 * L + 10 * G + 25 := by
      rw [tm2Spec_id_spaceOf]; omega
    have hp := ae_pair_space (TM2Spec.const elim3InEnc natEnc 3) (TM2Spec.id elim3InEnc) (X, (X', P)) hc3 hid
    have he : (tmEliminateOddSquaresFrom M).spaceOf (3, (X, (X', P))) ≤ elimSpaceBound M 3 X X' P := le_rfl
    refine le_trans (ae_comp_space _ (tmEliminateOddSquaresFrom M) (X, (X', P)) hp he) ?_
    have hEs : 2500000 * L + 6000 * (G + 1) ≤ elimSpaceBound M 3 X X' P := by
      dsimp only [elimSpaceBound, L, G]; omega
    dsimp only [elimInEnc, elim3InEnc] at hInL hPairL hOutL ⊢
    linarith only [hInL, hPairL, hOutL, hEs, hL1, h3]

/-! ### Exported Correctness, Complexity, and Proposition 2 (Eq. 6.3) Theorems -/

/-- Exact functional specification of `tmEliminateOddSquaresFrom M`: decoding its output gap stream
recovers the exact ascending list `oddSquarePrimesIn A X X' (gapDecode P_gaps)`. -/
theorem tmEliminateOddSquaresFrom_output_spec (A X X' : ℕ) (P_gaps : List ℕ) :
    gapDecode (elimOddSquaresFrom A X X' P_gaps) =
      oddSquarePrimesIn A X X' (gapDecode P_gaps) :=
  gapDecode_elimOddSquaresFrom A X X' P_gaps

/-- Exact functional specification of `tmEliminateOddSquares M` (`A = 3` specialization). -/
theorem tmEliminateOddSquares_output_spec (X X' : ℕ) (P_gaps : List ℕ) :
    gapDecode (elimOddSquares X X' P_gaps) =
      oddSquarePrimesIn 3 X X' (gapDecode P_gaps) :=
  gapDecode_elimOddSquaresFrom 3 X X' P_gaps

/-- Strict monotonicity (no duplicate multiples) of `tmEliminateOddSquaresFrom M`'s decoded output
for distinct primes, via `PrimeMTM.odd_square_prime_unique`. -/
theorem tmEliminateOddSquaresFrom_strictly_increasing (A X X' : ℕ) (P_gaps : List ℕ)
    (hNodup : (gapDecode P_gaps).Nodup) (hPrime : ∀ p ∈ gapDecode P_gaps, p.Prime) :
    (gapDecode (elimOddSquaresFrom A X X' P_gaps)).Pairwise (· < ·) := by
  rw [tmEliminateOddSquaresFrom_output_spec]
  exact oddSquarePrimesIn_pairwise_lt hNodup hPrime

/-- Strict monotonicity for the `A = 3` specialization `tmEliminateOddSquares M`. -/
theorem tmEliminateOddSquares_strictly_increasing (X X' : ℕ) (P_gaps : List ℕ)
    (hNodup : (gapDecode P_gaps).Nodup) (hPrime : ∀ p ∈ gapDecode P_gaps, p.Prime) :
    (gapDecode (elimOddSquares X X' P_gaps)).Pairwise (· < ·) :=
  tmEliminateOddSquaresFrom_strictly_increasing 3 X X' P_gaps hNodup hPrime

/-- Explicit time bound for `tmEliminateOddSquaresFrom M`. -/
theorem tmEliminateOddSquaresFrom_timeOf_le (M : MulOracle) (A X X' : ℕ) (P_gaps : List ℕ) :
    (tmEliminateOddSquaresFrom M).timeOf (A, (X, (X', P_gaps))) ≤ elimTimeBound M A X X' P_gaps :=
  le_rfl

/-- Explicit working-space bound for `tmEliminateOddSquaresFrom M`. -/
theorem tmEliminateOddSquaresFrom_spaceOf_le (M : MulOracle) (A X X' : ℕ) (P_gaps : List ℕ) :
    (tmEliminateOddSquaresFrom M).spaceOf (A, (X, (X', P_gaps))) ≤ elimSpaceBound M A X X' P_gaps :=
  le_rfl

/-- Explicit time bound for `tmEliminateOddSquares M` (`A = 3`). -/
theorem tmEliminateOddSquares_timeOf_le (M : MulOracle) (X X' : ℕ) (P_gaps : List ℕ) :
    (tmEliminateOddSquares M).timeOf (X, (X', P_gaps)) ≤ 4 * elimTimeBound M 3 X X' P_gaps :=
  le_rfl

/-- Explicit working-space bound for `tmEliminateOddSquares M` (`A = 3`). -/
theorem tmEliminateOddSquares_spaceOf_le (M : MulOracle) (X X' : ℕ) (P_gaps : List ℕ) :
    (tmEliminateOddSquares M).spaceOf (X, (X', P_gaps)) ≤ 3 * elimSpaceBound M 3 X X' P_gaps :=
  le_rfl

/-- **Proposition 2 (Eq. 6.3), Real-Analytic Bridge:**
Connects the concrete `FinTM2` dyadic-band elimination machine directly to `PrimeMTM/AmortizedElimination.lean` of `Lean-Math`:
1. **Geometric dyadic prime-scan sum**: across `r₀` dyadic bands `a ∈ [2^r A, 2^{r+1} A)` with
   prime prefix bit-size `≤ C_scan * (X' / (4^r A^2)) * ρ`, the total prime-stream scan cost is
   at most `2 * C_scan * (X' / A) * ρ`.
2. **Double-Jensen per-band merge bound & convergent dyadic tree-depth sum**: for any band `r`
   with nonempty runs `s` of positive sizes `n_j` summing to `≤ t_r` over interval length `Δ > 0`,
   `∑ j ∈ s, n_j * log (Δ / n_j + 1) ≤ t_r * log (s.card * Δ / t_r + 1)` (by `PrimeMTM.double_jensen_runs_bound`),
   and the weighted tree-depth series satisfies `∑ r < r₀, (r + 2) / 2^r < 6` (by `PrimeMTM.dyadic_r_div_two_pow_lt_two`).
3. **Concrete `tmMergeGapRuns` real-analytic link**: for any run list `runs` with `runsGapBits runs ≤ B`,
   `(tmMergeGapRuns.timeOf runs : ℝ) ≤ 16600 * (Real.logb 2 (runs.length + 1) + 2) * (B + 1)`. -/
theorem proposition2_dyadic_elim_real_bound
    (r₀ : ℕ) {A X' Δ C_scan ρ : ℝ}
    (hA : 0 < A) (hX' : 0 ≤ X') (hΔ : 0 < Δ) (hC : 0 ≤ C_scan) (hρ : 0 ≤ ρ) :
    (∑ r ∈ Finset.range r₀,
        (2 : ℝ) ^ r * A * (C_scan * (X' / ((4 : ℝ) ^ r * A ^ 2)) * ρ) ≤
      2 * C_scan * (X' / A) * ρ) ∧
    (∑ r ∈ Finset.range r₀, ((r : ℝ) + 2) / (2 : ℝ) ^ r < 6) ∧
    (∀ {ι : Type*} (s : Finset ι) (_hs : s.Nonempty) (n : ι → ℝ)
        (_hn : ∀ j ∈ s, 0 < n j) {t_r : ℝ} (_hMt : ∑ j ∈ s, n j ≤ t_r),
        ∑ j ∈ s, n j * Real.log (Δ / n j + 1) ≤
          t_r * Real.log ((s.card : ℝ) * Δ / t_r + 1)) ∧
    (∀ (runs : List (List ℕ)) (B : ℝ), ((runsGapBits runs : ℕ) : ℝ) ≤ B →
        ((tmMergeGapRuns.timeOf runs : ℕ) : ℝ) ≤
          16600 * (Real.logb 2 ((runs.length : ℝ) + 1) + 2) * (B + 1)) := by
  have hgeom_half : ∑ r ∈ Finset.range r₀, ((1 : ℝ) / (2 : ℝ) ^ r) < 2 := by
    have h1 : ∑ r ∈ Finset.range r₀, ((1 / 2 : ℝ) ^ r) =
        ((1 / 2 : ℝ) ^ r₀ - 1) / (1 / 2 - 1) := geom_sum_eq (by norm_num) r₀
    have hrew : ∑ r ∈ Finset.range r₀, ((1 : ℝ) / (2 : ℝ) ^ r) =
        ∑ r ∈ Finset.range r₀, ((1 / 2 : ℝ) ^ r) := by
      refine Finset.sum_congr rfl fun r _ => by rw [one_div, ← inv_pow, one_div]
    rw [hrew, h1]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ r₀ := by positivity
    have h2 : ((1 / 2 : ℝ) ^ r₀ - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ r₀) := by ring
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hterm : ∀ r ∈ Finset.range r₀,
        (2 : ℝ) ^ r * A * (C_scan * (X' / ((4 : ℝ) ^ r * A ^ 2)) * ρ) =
        (C_scan * (X' / A) * ρ) * ((1 : ℝ) / (2 : ℝ) ^ r) := by
      intro r _
      have hA_ne : A ≠ 0 := ne_of_gt hA
      have h2_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h4]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hcoef : 0 ≤ C_scan * (X' / A) * ρ := by positivity
    have hle : ∑ r ∈ Finset.range r₀, ((1 : ℝ) / (2 : ℝ) ^ r) ≤ 2 := le_of_lt hgeom_half
    nlinarith
  · have hsplit : ∑ r ∈ Finset.range r₀, ((r : ℝ) + 2) / (2 : ℝ) ^ r =
        (∑ r ∈ Finset.range r₀, (r : ℝ) / (2 : ℝ) ^ r) +
        2 * (∑ r ∈ Finset.range r₀, (1 : ℝ) / (2 : ℝ) ^ r) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit]
    have h1 := PrimeMTM.dyadic_r_div_two_pow_lt_two r₀
    linarith
  · intro ι s hs n hn t_r hMt
    exact PrimeMTM.double_jensen_runs_bound hs n hn hΔ hMt
  · intro runs B hB
    have hnat : tmMergeGapRuns.timeOf runs ≤
        16600 * (Nat.log 2 (runs.length + 1) + 2) * (runsGapBits runs + 1) :=
      tmMergeGapRuns_timeOf_le runs
    have hcast : ((tmMergeGapRuns.timeOf runs : ℕ) : ℝ) ≤
        16600 * ((Nat.log 2 (runs.length + 1) : ℝ) + 2) * ((runsGapBits runs : ℝ) + 1) := by
      exact_mod_cast hnat
    have hlog : (Nat.log 2 (runs.length + 1) : ℝ) ≤ Real.logb 2 ((runs.length : ℝ) + 1) := by
      have hpow : (2 : ℕ) ^ Nat.log 2 (runs.length + 1) ≤ runs.length + 1 :=
        Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
      have hpowR : (2 : ℝ) ^ Nat.log 2 (runs.length + 1) ≤ (runs.length : ℝ) + 1 := by
        exact_mod_cast hpow
      have h1 : Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (runs.length + 1)) ≤ Real.logb 2 ((runs.length : ℝ) + 1) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpowR
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact h1
    have hlog_nn : 0 ≤ Real.logb 2 ((runs.length : ℝ) + 1) + 2 := by
      have : (0 : ℝ) ≤ (Nat.log 2 (runs.length + 1) : ℝ) := Nat.cast_nonneg _
      linarith
    have hB_nn : 0 ≤ (runsGapBits runs : ℝ) + 1 := by positivity
    calc ((tmMergeGapRuns.timeOf runs : ℕ) : ℝ)
        ≤ 16600 * ((Nat.log 2 (runs.length + 1) : ℝ) + 2) * ((runsGapBits runs : ℝ) + 1) := hcast
      _ ≤ 16600 * (Real.logb 2 ((runs.length : ℝ) + 1) + 2) * ((runsGapBits runs : ℝ) + 1) := by
          have : 16600 * ((Nat.log 2 (runs.length + 1) : ℝ) + 2) ≤
              16600 * (Real.logb 2 ((runs.length : ℝ) + 1) + 2) := by linarith
          exact mul_le_mul_of_nonneg_right this hB_nn
      _ ≤ 16600 * (Real.logb 2 ((runs.length : ℝ) + 1) + 2) * (B + 1) := by
          have : (runsGapBits runs : ℝ) + 1 ≤ B + 1 := by linarith
          exact mul_le_mul_of_nonneg_left this (by positivity)

end PrimeFinTM2.TM2.Repair






