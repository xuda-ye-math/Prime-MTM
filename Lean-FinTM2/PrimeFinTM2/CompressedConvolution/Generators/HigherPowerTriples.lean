import PrimeFinTM2.CompressedConvolution.Generators.ShiftedSquareListsAndDiagonalPairs

/-!
# Higher-Power Triples Generator

Formalizes the higher-power triples generator for **Proposition 1** and **Remark 4** of
`Paper/main.tex` Section 4.3:
all values `m^2 * p^ν < n` with odd `m ≥ 1`, odd prime `p ≥ 3`, and `ν ≥ 2`, sorted in
non-decreasing order with multiplicities preserved.

## Main Exports
- `genHigherPowerTriplesFromPrimes n primes` & `genHigherPowerTriples n`
- `genHigherPowerTriples_count`: exact multiplicity match to `higherPowerCount x` for all `x < n`
- `genHigherPowerTriples_sorted` & `genHigherPowerTriplesFromPrimes_lt`
- `genHigherPowerTriples_length_le`: `O(√n · (log₂ log₂ n + 8))` via `sum_inv_prime_le`
- `tmGenHigherPowerTriplesFromPrimes M` & `tmGenHigherPowerTriplesFromPrimes_bounds`
- `tmGenHigherPowerTriples M` & `tmGenHigherPowerTriples_bounds`
-/

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting

namespace PrimeFinTM2.TM2.CompressedConvolution

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatBitLen tmNatISqrt tmNatDiv tmNatMod
  tmNatAdd tmNatSub tmNatEq tmNatLe tmNatLt tmNatMod2 tmRange tmListScanMap tmListFlatten
  tmReplicate tmMergeSortNat tmPrimesUpToSmall

/-! ## Section 1: Pure Higher-Power Triples Definitions & Exact Multiplicity -/

/-- One step of generating prime powers `p^2, p^3, ... < n` with state `(n, (p, cur))`. -/
def hpPowStepFn (st : ℕ × (ℕ × ℕ)) (_ : ℕ) : (ℕ × (ℕ × ℕ)) × List ℕ :=
  let n := st.1; let p := st.2.1; let cur := st.2.2
  if decide (cur < n) then
    ((n, (p, min (cur * p) n)), [cur])
  else
    ((n, (p, n)), [])

/-- All prime powers `p^ν < n` (`ν ≥ 2`) for `p ≥ 3` (empty if `p < 3`), strictly ascending. -/
def hpPowersForPrime (n p : ℕ) : List ℕ :=
  if decide (3 ≤ p) then
    (listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2)
      (n, (p, min (p * p) n)) (List.range (natEnc n).length)).flatten
  else []

/-- One step of generating `m^2 * pk < n` for odd `m = 2 k + 1`. -/
def hpMultStepFn (ctx : ℕ × ℕ) (k : ℕ) : List ℕ :=
  let m := k + k + 1
  let v := m * m * ctx.2
  if decide (v < ctx.1) then [v] else []

/-- All values `m^2 * pk < n` for odd `m ≥ 1` (assuming `1 ≤ pk < n`), strictly ascending. -/
def hpOddMultsForPk (n pk : ℕ) : List ℕ :=
  if decide (1 ≤ pk) then
    if decide (pk < n) then
      (listScanMap (fun q : (ℕ × ℕ) × ℕ => (q.1, hpMultStepFn q.1 q.2))
        (n, pk) (List.range (Nat.sqrt (n / pk) / 2 + 1))).flatten
    else []
  else []

/-- Unsorted list of all `m^2 * p^ν < n` (`m` odd, `p ∈ primes` with `p ≥ 3`, `ν ≥ 2`). -/
def genHigherPowerTriplesRaw (n : ℕ) (primes : List ℕ) : List ℕ :=
  let pks := (primes.map (hpPowersForPrime n)).flatten
  (pks.map (hpOddMultsForPk n)).flatten

/-- Sorted list (with multiplicities) of all `m^2 * p^ν < n` from a given prime list `primes`. -/
def genHigherPowerTriplesFromPrimes (n : ℕ) (primes : List ℕ) : List ℕ :=
  mergeSortNat (genHigherPowerTriplesRaw n primes)

/-- Self-contained sorted higher-power triples `< n` using `Model.primesUpTo (Nat.sqrt n)`. -/
def genHigherPowerTriples (n : ℕ) : List ℕ :=
  genHigherPowerTriplesFromPrimes n (Model.primesUpTo (Nat.sqrt n))

/-! ### Exact Characterizations of `hpPowersForPrime` and `hpOddMultsForPk` -/

private lemma hpPowStep_scan_eq (n p : ℕ) (hp : 3 ≤ p) :
    ∀ (_k cur0 : ℕ) (ls : List ℕ),
      (∀ i < ls.length, cur0 * p ^ i < n → cur0 * p ^ i < n) →
      (listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2)
        (n, (p, min cur0 n)) ls).flatten =
      ((List.range ls.length).filterMap fun i =>
        if cur0 * p ^ i < n then some (cur0 * p ^ i) else none) := by
  intro _ cur0 ls _
  induction ls generalizing cur0 with
  | nil => simp [listScanMap]
  | cons x rest ih =>
    rw [listScanMap]
    simp only [List.flatten_cons, List.length_cons, List.range_succ_eq_map,
      List.filterMap_cons, List.filterMap_map]
    by_cases hlt : cur0 < n
    · have hmin : min cur0 n = cur0 := min_eq_left (le_of_lt hlt)
      have hstep : hpPowStepFn (n, (p, min cur0 n)) x = ((n, (p, min (cur0 * p) n)), [cur0]) := by
        rw [hmin]; unfold hpPowStepFn; simp [hlt]
      rw [hstep]
      simp only [List.singleton_append, pow_zero, mul_one, hlt, ↓reduceIte]
      congr 1
      rw [ih (cur0 * p) (fun _ _ h => h)]
      apply List.filterMap_congr
      intro i _
      dsimp only [Function.comp_def]
      have hpow : cur0 * p * p ^ i = cur0 * p ^ (i + 1) := by rw [pow_succ']; ring
      rw [hpow]
    · have hmin : min cur0 n = n := min_eq_right (le_of_not_gt hlt)
      have hstep : hpPowStepFn (n, (p, min cur0 n)) x = ((n, (p, n)), []) := by
        rw [hmin]; unfold hpPowStepFn; simp
      rw [hstep]
      simp only [List.nil_append, pow_zero, mul_one, hlt, ↓reduceIte]
      have hge_all : ∀ j, ¬ cur0 * p ^ (j + 1) < n := fun j => by
        have h1 : cur0 ≤ cur0 * p ^ (j + 1) := Nat.le_mul_of_pos_right cur0 (by positivity)
        omega
      have hzero : (listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2) (n, (p, n)) rest).flatten = [] := by
        clear ih
        induction rest with
        | nil => simp [listScanMap]
        | cons y r2 ihr =>
          rw [listScanMap, List.flatten_cons]
          have hs2 : hpPowStepFn (n, (p, n)) y = ((n, (p, n)), []) := by unfold hpPowStepFn; simp
          rw [hs2]; simpa using ihr
      rw [hzero]
      symm
      rw [List.filterMap_eq_nil_iff]
      intro i _
      dsimp only [Function.comp_def]
      simp [hge_all i]

lemma hpPowersForPrime_eq_filterMap (n p : ℕ) (hp : 3 ≤ p) :
    hpPowersForPrime n p =
      (List.range (natEnc n).length).filterMap fun k =>
        if p ^ (k + 2) < n then some (p ^ (k + 2)) else none := by
  unfold hpPowersForPrime
  simp only [hp, decide_true, ↓reduceIte]
  have h := hpPowStep_scan_eq n p hp 0 (p * p) (List.range (natEnc n).length) (fun _ _ h => h)
  rw [List.length_range] at h
  rw [h]
  apply List.filterMap_congr
  intro k _
  have hpow : p * p * p ^ k = p ^ (k + 2) := by
    rw [pow_add, sq]
    ring
  rw [hpow]

lemma pow_ge_of_ge_natEnc_len {n p ν : ℕ} (hp : 3 ≤ p) (hν : (natEnc n).length + 2 ≤ ν) :
    n ≤ p ^ ν := by
  by_cases hn : n = 0
  · subst hn; exact Nat.zero_le _
  · have h1 : n < 2 ^ n.size := Nat.lt_size_self n
    have h2 : (natEnc n).length = n.size := natEnc_length n
    have h3 : 2 ^ n.size ≤ 2 ^ ν := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ ν ≤ p ^ ν := Nat.pow_le_pow_left (by omega) ν
    omega

lemma hpPowersForPrime_mem_iff {n p pk : ℕ} :
    pk ∈ hpPowersForPrime n p ↔ 3 ≤ p ∧ ∃ ν ≥ 2, p ^ ν = pk ∧ pk < n := by
  by_cases hp : 3 ≤ p
  · rw [hpPowersForPrime_eq_filterMap n p hp, List.mem_filterMap]
    constructor
    · rintro ⟨k, hk, heq⟩
      split_ifs at heq with hlt
      have hpk := Option.some.inj heq
      exact ⟨hp, k + 2, by omega, hpk, hpk ▸ hlt⟩
    · rintro ⟨_, ν, hν2, rfl, hlt⟩
      have hν_lt : ν < (natEnc n).length + 2 := by
        by_contra hge
        have := pow_ge_of_ge_natEnc_len hp (le_of_not_gt hge)
        omega
      refine ⟨ν - 2, List.mem_range.mpr (by omega), ?_⟩
      have hsub : ν - 2 + 2 = ν := by omega
      rw [hsub]
      simp [hlt]
  · unfold hpPowersForPrime; simp [hp]

lemma hpPowersForPrime_nodup (n p : ℕ) : (hpPowersForPrime n p).Nodup := by
  by_cases hp : 3 ≤ p
  · rw [hpPowersForPrime_eq_filterMap n p hp]
    rw [List.nodup_iff_pairwise_ne]
    have hinc : ((List.range (natEnc n).length).filterMap fun k =>
        if p ^ (k + 2) < n then some (p ^ (k + 2)) else none).Pairwise (· < ·) := by
      have hr : (List.range (natEnc n).length).Pairwise (· < ·) := List.pairwise_lt_range
      set l := List.range (natEnc n).length; clear_value l
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.pairwise_cons] at hr
        simp only [List.filterMap_cons]
        split_ifs with hlt
        · rw [List.pairwise_cons]
          refine ⟨fun y hy => ?_, ih hr.2⟩
          rw [List.mem_filterMap] at hy
          rcases hy with ⟨b, hb, hbeq⟩
          split_ifs at hbeq
          have hy_eq := Option.some.inj hbeq
          rw [← hy_eq]
          exact Nat.pow_lt_pow_right (by omega : 1 < p) (by have := hr.1 b hb; omega)
        · exact ih hr.2
    exact hinc.imp (fun h => ne_of_lt h)
  · unfold hpPowersForPrime; simp [hp]

lemma hpPowersForPrime_length_le (n p : ℕ) : (hpPowersForPrime n p).length ≤ (natEnc n).length := by
  by_cases hp : 3 ≤ p
  · rw [hpPowersForPrime_eq_filterMap n p hp]
    exact le_trans (filterMap_length_le _ _) (by simp)
  · unfold hpPowersForPrime; simp [hp]

lemma hpOddMultsForPk_eq_filterMap (n pk : ℕ) (hpk1 : 1 ≤ pk) (hpkn : pk < n) :
    hpOddMultsForPk n pk =
      (List.range (Nat.sqrt (n / pk) / 2 + 1)).filterMap fun k =>
        if (2 * k + 1) ^ 2 * pk < n then some ((2 * k + 1) ^ 2 * pk) else none := by
  unfold hpOddMultsForPk
  simp only [hpk1, hpkn, decide_true, ↓reduceIte]
  rw [listScanMap_constState_eq, filterMap_ite_eq_map_flatten]
  congr 1; apply List.map_congr_left
  intro k _
  unfold hpMultStepFn; dsimp only
  have heq : (k + k + 1) * (k + k + 1) * pk = (2 * k + 1) ^ 2 * pk := by ring
  rw [heq]
  by_cases h : (2 * k + 1) ^ 2 * pk < n <;> simp [h]

lemma hpOddMultsForPk_mem_iff {n pk x : ℕ} :
    x ∈ hpOddMultsForPk n pk ↔ 1 ≤ pk ∧ pk < n ∧ x < n ∧ ∃ m : ℕ, Odd m ∧ m ^ 2 * pk = x := by
  by_cases h1 : 1 ≤ pk
  · by_cases h2 : pk < n
    · rw [hpOddMultsForPk_eq_filterMap n pk h1 h2, List.mem_filterMap]
      constructor
      · rintro ⟨k, _, heq⟩
        split_ifs at heq with hlt
        have hx := Option.some.inj heq
        exact ⟨h1, h2, hx ▸ hlt, 2 * k + 1, ⟨k, rfl⟩, hx⟩
      · rintro ⟨_, _, hxn, m, ⟨k, rfl⟩, rfl⟩
        have hsq : (2 * k + 1) ^ 2 ≤ n / pk :=
          (Nat.le_div_iff_mul_le (by omega : 0 < pk)).mpr (le_of_lt hxn)
        have hm_le : 2 * k + 1 ≤ Nat.sqrt (n / pk) := Nat.le_sqrt.mpr (by rw [← sq]; exact hsq)
        refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
        simp [hxn]
    · unfold hpOddMultsForPk; simp [h1, h2]
  · unfold hpOddMultsForPk; simp [h1]

lemma hpOddMultsForPk_nodup (n pk : ℕ) : (hpOddMultsForPk n pk).Nodup := by
  by_cases h1 : 1 ≤ pk
  · by_cases h2 : pk < n
    · rw [hpOddMultsForPk_eq_filterMap n pk h1 h2, List.nodup_iff_pairwise_ne]
      have hinc : ((List.range (Nat.sqrt (n / pk) / 2 + 1)).filterMap fun k =>
          if (2 * k + 1) ^ 2 * pk < n then some ((2 * k + 1) ^ 2 * pk) else none).Pairwise (· < ·) := by
        have hr : (List.range (Nat.sqrt (n / pk) / 2 + 1)).Pairwise (· < ·) := List.pairwise_lt_range
        set l := List.range (Nat.sqrt (n / pk) / 2 + 1); clear_value l
        induction l with
        | nil => simp
        | cons a rest ih =>
          rw [List.pairwise_cons] at hr
          simp only [List.filterMap_cons]
          split_ifs with hlt
          · rw [List.pairwise_cons]
            refine ⟨fun y hy => ?_, ih hr.2⟩
            rw [List.mem_filterMap] at hy
            rcases hy with ⟨b, hb, hbeq⟩
            split_ifs at hbeq
            have hy_eq := Option.some.inj hbeq
            rw [← hy_eq]
            have hab : a < b := hr.1 b hb
            have hsq : (2 * a + 1) ^ 2 < (2 * b + 1) ^ 2 := by nlinarith only [hab]
            exact Nat.mul_lt_mul_of_pos_right hsq (by omega)
          · exact ih hr.2
      exact hinc.imp (fun h => ne_of_lt h)
    · unfold hpOddMultsForPk; simp [h1, h2]
  · unfold hpOddMultsForPk; simp [h1]

lemma hpOddMultsForPk_length_le (n pk : ℕ) :
    (hpOddMultsForPk n pk).length ≤ Nat.sqrt (n / pk) / 2 + 1 := by
  by_cases h1 : 1 ≤ pk
  · by_cases h2 : pk < n
    · rw [hpOddMultsForPk_eq_filterMap n pk h1 h2]
      exact le_trans (filterMap_length_le _ _) (by simp)
    · unfold hpOddMultsForPk; simp [h1, h2]
  · unfold hpOddMultsForPk; simp [h1]

lemma hpOddMultsForPk_length_ge_sub (n pk : ℕ) (hpk1 : 1 ≤ pk) (hpkn : pk < n) :
    Nat.sqrt (n / pk) / 2 ≤ (hpOddMultsForPk n pk).length + 1 ∧
    1 ≤ (hpOddMultsForPk n pk).length := by
  rw [hpOddMultsForPk_eq_filterMap n pk hpk1 hpkn]
  set s := Nat.sqrt (n / pk)
  have hmem0 : 1 ^ 2 * pk ∈ (List.range (s / 2 + 1)).filterMap (fun k =>
      if (2 * k + 1) ^ 2 * pk < n then some ((2 * k + 1) ^ 2 * pk) else none) := by
    rw [List.mem_filterMap]
    exact ⟨0, List.mem_range.mpr (by omega), by simp [hpkn]⟩
  have hge1 : 1 ≤ ((List.range (s / 2 + 1)).filterMap fun k =>
      if (2 * k + 1) ^ 2 * pk < n then some ((2 * k + 1) ^ 2 * pk) else none).length :=
    List.length_pos_of_mem hmem0
  refine ⟨?_, hge1⟩
  -- Every `k` with `2 * k + 1 < s` satisfies `(2 * k + 1)^2 * pk < n`!
  have hcnt : ∀ (m : ℕ), (∀ k < m, (2 * k + 1) ^ 2 * pk < n) →
      m ≤ ((List.range m).filterMap fun k =>
        if (2 * k + 1) ^ 2 * pk < n then some ((2 * k + 1) ^ 2 * pk) else none).length := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filterMap_append, List.length_append]
      have h1 := ih (fun k hk => hm k (Nat.lt_succ_of_lt hk))
      have h2 : (2 * m + 1) ^ 2 * pk < n := hm m (Nat.lt_succ_self m)
      simp [h2]; omega
  by_cases hs : s ≤ 1
  · omega
  · set m := (s - 1) / 2
    have hm_le : m ≤ s / 2 + 1 := by omega
    have hsplit : List.range (s / 2 + 1) = List.range m ++ (List.range (s / 2 + 1 - m)).map (m + ·) := by
      have hadd : m + (s / 2 + 1 - m) = s / 2 + 1 := by omega
      conv_lhs => rw [← hadd]
      exact List.range_add
    rw [hsplit, List.filterMap_append, List.length_append]
    have hgood : ∀ k < m, (2 * k + 1) ^ 2 * pk < n := fun k hk => by
      have hlt_s : 2 * k + 1 < s := by omega
      have hsq_lt : (2 * k + 1) ^ 2 < s * s := by nlinarith only [hlt_s]
      have hs_le : s * s ≤ n / pk := Nat.sqrt_le (n / pk)
      have hmul_le : (n / pk) * pk ≤ n := Nat.div_mul_le_self n pk
      have h1 : (2 * k + 1) ^ 2 * pk < (s * s) * pk := Nat.mul_lt_mul_of_pos_right hsq_lt (by omega)
      have h2 : (s * s) * pk ≤ (n / pk) * pk := Nat.mul_le_mul_right pk hs_le
      omega
    have := hcnt m hgood
    omega

/-- **Exact Multiplicity Theorem (`genHigherPowerTriplesFromPrimes_count`):**
If `primes` is duplicate-free and contains exactly all primes `≤ Nat.sqrt n`, then for every
`x < n`, `(genHigherPowerTriplesFromPrimes n primes).count x = higherPowerCount x`. -/
theorem genHigherPowerTriplesFromPrimes_count {n x : ℕ} {primes : List ℕ}
    (hnd : primes.Nodup) (hpr : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ Nat.sqrt n) (hx : x < n) :
    (genHigherPowerTriplesFromPrimes n primes).count x = higherPowerCount x := by
  unfold genHigherPowerTriplesFromPrimes
  rw [(mergeSortNat_perm _).count_eq]
  unfold genHigherPowerTriplesRaw
  have hcount_flatten : ∀ (ls : List (List ℕ)), ls.flatten.count x = (ls.map (fun l => l.count x)).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons l ls ih => simp [List.count_append, ih]
  have hmap_sum : ∀ (l : List ℕ) (f : ℕ → ℕ), l.Nodup → (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
    intro l f hl; induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      have hnot : a ∉ l.toFinset := by simpa using hl.1
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hl.2]
  rw [hcount_flatten, List.map_map, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  rw [hmap_sum primes _ hnd]
  have hinner : ∀ p ∈ primes.toFinset,
      ((hpPowersForPrime n p).map (fun pk => (hpOddMultsForPk n pk).count x)).sum =
      ∑ pk ∈ (hpPowersForPrime n p).toFinset, if x ∈ hpOddMultsForPk n pk then 1 else 0 := by
    intro p _
    rw [hmap_sum _ _ (hpPowersForPrime_nodup n p)]
    refine Finset.sum_congr rfl fun pk _ => ?_
    exact nodup_count_eq_ite (hpOddMultsForPk_nodup n pk) x
  trans ∑ p ∈ primes.toFinset, ∑ pk ∈ (hpPowersForPrime n p).toFinset,
      if x ∈ hpOddMultsForPk n pk then 1 else 0
  · exact Finset.sum_congr rfl fun p hp => by dsimp only [Function.comp_apply]; exact hinner p hp
  have hsig : ∑ p ∈ primes.toFinset, ∑ pk ∈ (hpPowersForPrime n p).toFinset, (if x ∈ hpOddMultsForPk n pk then (1 : ℕ) else 0) =
      ∑ s ∈ primes.toFinset.sigma (fun p => (hpPowersForPrime n p).toFinset), if x ∈ hpOddMultsForPk n s.2 then 1 else 0 :=
    (Finset.sum_sigma primes.toFinset (fun p => (hpPowersForPrime n p).toFinset) (fun s => if x ∈ hpOddMultsForPk n s.2 then (1 : ℕ) else 0)).symm
  rw [hsig]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  unfold higherPowerCount
  symm
  refine Finset.card_bij (fun t _ => (⟨t.2.1, t.2.1 ^ t.2.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at ht
    rcases ht with ⟨⟨⟨hm1, _⟩, ⟨hp3, _⟩, ⟨hν2, _⟩⟩, hmodd, hpprime, heq⟩
    have hp_sq : t.2.1 ^ 2 ≤ x := by
      have h1 : 1 ≤ t.1 ^ 2 := by nlinarith only [hm1]
      have h2 : t.2.1 ^ 2 ≤ t.2.1 ^ t.2.2 := Nat.pow_le_pow_right (by omega) hν2
      have h3 : t.2.1 ^ 2 ≤ t.1 ^ 2 * t.2.1 ^ t.2.2 := le_trans h2 (Nat.le_mul_of_pos_left _ h1)
      omega
    have hp_le_sq : t.2.1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← sq]; omega)
    have hpk_lt : t.2.1 ^ t.2.2 < n := by
      have h1 : 1 ≤ t.1 ^ 2 := by nlinarith only [hm1]
      have h2 : t.2.1 ^ t.2.2 ≤ t.1 ^ 2 * t.2.1 ^ t.2.2 := Nat.le_mul_of_pos_left _ h1
      omega
    have hpk1 : 1 ≤ t.2.1 ^ t.2.2 := Nat.one_le_pow _ _ (by omega)
    rw [Finset.mem_filter, Finset.mem_sigma, List.mem_toFinset, List.mem_toFinset]
    exact ⟨⟨(hpr t.2.1).mpr ⟨hpprime, hp_le_sq⟩,
            hpPowersForPrime_mem_iff.mpr ⟨hp3, t.2.2, hν2, rfl, hpk_lt⟩⟩,
           hpOddMultsForPk_mem_iff.mpr ⟨hpk1, hpk_lt, hx, t.1, hmodd, heq⟩⟩
  · intro t1 ht1 t2 ht2 hsig
    rw [Finset.mem_filter] at ht1 ht2
    have hp_eq : t1.2.1 = t2.2.1 := congrArg Sigma.fst hsig
    have hpk_eq : t1.2.1 ^ t1.2.2 = t2.2.1 ^ t2.2.2 := by
      have h := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      exact h
    rw [hp_eq] at hpk_eq
    have hp3 : 3 ≤ t2.2.1 := by
      rw [Finset.mem_product, Finset.mem_product] at ht2; exact (Finset.mem_Icc.mp ht2.1.2.1).1
    have hν_eq : t1.2.2 = t2.2.2 := Nat.pow_right_injective (by omega : 2 ≤ t2.2.1) hpk_eq
    have hpk_pos : 0 < t2.2.1 ^ t2.2.2 := by positivity
    have hm_sq : t1.1 ^ 2 = t2.1 ^ 2 := by
      have h1 : t1.1 ^ 2 * t2.2.1 ^ t2.2.2 = t2.1 ^ 2 * t2.2.1 ^ t2.2.2 := by
        have h := ht1.2.2.2.trans ht2.2.2.2.symm; rwa [hp_eq, hν_eq] at h
      exact Nat.eq_of_mul_eq_mul_right hpk_pos h1
    have hm_eq : t1.1 = t2.1 := by nlinarith only [hm_sq]
    exact Prod.ext hm_eq (Prod.ext hp_eq hν_eq)
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_sigma, List.mem_toFinset, List.mem_toFinset] at hs
    rcases hs with ⟨⟨hp_mem, hpk_mem⟩, hx_mem⟩
    rcases (hpr s.1).mp hp_mem with ⟨hpprime, _⟩
    rcases hpPowersForPrime_mem_iff.mp hpk_mem with ⟨hp3, ν, hν2, hpow, _⟩
    rcases hpOddMultsForPk_mem_iff.mp hx_mem with ⟨hpk1, _, _, m, hmodd, hmul⟩
    have hm1 : 1 ≤ m := by rcases hmodd with ⟨k, rfl⟩; omega
    have hmul' : m ^ 2 * s.1 ^ ν = x := by rw [hpow]; exact hmul
    have hm_le : m ≤ x := by
      have h1 : m ≤ m ^ 2 := by nlinarith only [hm1]
      have h2 : m ^ 2 ≤ m ^ 2 * s.1 ^ ν := Nat.le_mul_of_pos_right _ (by rw [hpow]; omega)
      omega
    have hp_le : s.1 ≤ x := by
      have h1 : s.1 ≤ s.1 ^ ν := le_trans (by nlinarith only [hp3] : s.1 ≤ s.1 ^ 2) (Nat.pow_le_pow_right (by omega) hν2)
      have h2 : s.1 ^ ν ≤ m ^ 2 * s.1 ^ ν := Nat.le_mul_of_pos_left _ (by nlinarith only [hm1])
      omega
    have hν_le : ν ≤ x := by
      have h1 : ν < 2 ^ ν := Nat.lt_two_pow_self
      have h2 : 2 ^ ν ≤ s.1 ^ ν := Nat.pow_le_pow_left (by omega) ν
      have h3 : s.1 ^ ν ≤ m ^ 2 * s.1 ^ ν := Nat.le_mul_of_pos_left _ (by nlinarith only [hm1])
      omega
    refine ⟨(m, (s.1, ν)), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨⟨hm1, hm_le⟩, ⟨hp3, hp_le⟩, ⟨hν2, hν_le⟩⟩, hmodd, hpprime, hmul'⟩
    · exact Sigma.ext rfl (heq_of_eq hpow)

lemma spec_primesUpTo_mem_iff {N p : ℕ} : p ∈ Model.primesUpTo N ↔ p.Prime ∧ p ≤ N := by
  unfold Model.primesUpTo
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hp⟩; exact ⟨hp, by omega⟩
  · rintro ⟨hp, hle⟩; exact ⟨by omega, hp⟩

lemma spec_primesUpTo_nodup (N : ℕ) : (Model.primesUpTo N).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem genHigherPowerTriples_count {n x : ℕ} (hx : x < n) :
    (genHigherPowerTriples n).count x = higherPowerCount x :=
  genHigherPowerTriplesFromPrimes_count (spec_primesUpTo_nodup _) (fun _ => spec_primesUpTo_mem_iff) hx

theorem genHigherPowerTriplesFromPrimes_sorted (n : ℕ) (primes : List ℕ) :
    (genHigherPowerTriplesFromPrimes n primes).Pairwise (· ≤ ·) :=
  mergeSortNat_sorted _

theorem genHigherPowerTriples_sorted (n : ℕ) :
    (genHigherPowerTriples n).Pairwise (· ≤ ·) :=
  genHigherPowerTriplesFromPrimes_sorted _ _

theorem genHigherPowerTriplesFromPrimes_lt (n : ℕ) (primes : List ℕ) :
    ∀ x ∈ genHigherPowerTriplesFromPrimes n primes, x < n := by
  intro x hx
  have hmem := (mergeSortNat_perm _).subset hx
  unfold genHigherPowerTriplesRaw at hmem
  rw [List.mem_flatten] at hmem; rcases hmem with ⟨l, hl, hxl⟩
  rcases List.mem_map.mp hl with ⟨pk, _, rfl⟩
  exact (hpOddMultsForPk_mem_iff.mp hxl).2.2.1

/-! ### Cardinality Bound via `sum_inv_prime_le` (`O(√n · (log₂ log₂ n + 8))`) -/

/-- Pure `ℕ` upper bound on the sum of `hpOddMultsForPk` lengths across all `p^ν < n` (`ν ≥ 2`)
for a fixed `p ≥ 3`: at most `6 * (√n / p)` in `ℝ`! -/
private lemma hpPrime_contrib_le_real (n p : ℕ) (hp : 3 ≤ p) :
    (((hpPowersForPrime n p).map (fun pk => (hpOddMultsForPk n pk).length)).sum : ℝ) ≤
      6 * (Nat.sqrt n : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [hpPowersForPrime_eq_filterMap n p hp]
  -- Pair `k = 2*j` and `k = 2*j+1`: both `p^(2j+2)` and `p^(2j+3)` are `≥ p^2 * 9^j = (p * 3^j)^2`,
  -- so `Nat.sqrt (n / p^(k+2)) ≤ Nat.sqrt n / (p * 3^(k/2))`.
  have hterm : ∀ k : ℕ, p ^ (k + 2) < n →
      ((hpOddMultsForPk n (p ^ (k + 2))).length : ℝ) ≤
        2 * (Nat.sqrt n : ℝ) / ((p : ℝ) * (3 : ℝ) ^ (k / 2)) := by
    intro k hlt
    have hpk1 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
    have hlen : (hpOddMultsForPk n (p ^ (k + 2))).length ≤ Nat.sqrt (n / p ^ (k + 2)) / 2 + 1 :=
      hpOddMultsForPk_length_le n (p ^ (k + 2))
    have hge1 : 1 ≤ Nat.sqrt (n / p ^ (k + 2)) := by
      have hdiv1 : 1 ≤ n / p ^ (k + 2) := Nat.div_pos (le_of_lt hlt) (by omega)
      exact Nat.le_sqrt.mpr (by omega)
    have hlen2 : (hpOddMultsForPk n (p ^ (k + 2))).length ≤ 2 * Nat.sqrt (n / p ^ (k + 2)) := by omega
    have hpow_ge : (p * 3 ^ (k / 2)) ^ 2 ≤ p ^ (k + 2) := by
      have h1 : 3 ^ (k / 2) ≤ p ^ (k / 2) := Nat.pow_le_pow_left hp (k / 2)
      have h2 : (p * 3 ^ (k / 2)) ^ 2 ≤ (p * p ^ (k / 2)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left p h1) 2
      have h3 : (p * p ^ (k / 2)) ^ 2 = p ^ (2 * (k / 2) + 2) := by
        rw [mul_pow, ← pow_mul, pow_add]; ring
      have h4 : p ^ (2 * (k / 2) + 2) ≤ p ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans h2 (h3 ▸ h4)
    have hsq_le : Nat.sqrt (n / p ^ (k + 2)) * (p * 3 ^ (k / 2)) ≤ Nat.sqrt n := by
      refine Nat.le_sqrt.mpr ?_
      have h1 : (Nat.sqrt (n / p ^ (k + 2))) ^ 2 ≤ n / p ^ (k + 2) := by
        rw [sq]; exact Nat.sqrt_le _
      have h2 : (Nat.sqrt (n / p ^ (k + 2)) * (p * 3 ^ (k / 2))) ^ 2 ≤
          (n / p ^ (k + 2)) * p ^ (k + 2) := by
        rw [mul_pow]; exact Nat.mul_le_mul h1 hpow_ge
      have h3 : (n / p ^ (k + 2)) * p ^ (k + 2) ≤ n := Nat.div_mul_le_self n _
      rw [← sq]; exact le_trans h2 h3
    have hden_pos : (0 : ℝ) < (p : ℝ) * (3 : ℝ) ^ (k / 2) := by positivity
    have hsq_r : (Nat.sqrt (n / p ^ (k + 2)) : ℝ) * ((p : ℝ) * (3 : ℝ) ^ (k / 2)) ≤ (Nat.sqrt n : ℝ) := by
      exact_mod_cast hsq_le
    have hdiv_r : (Nat.sqrt (n / p ^ (k + 2)) : ℝ) ≤ (Nat.sqrt n : ℝ) / ((p : ℝ) * (3 : ℝ) ^ (k / 2)) :=
      (le_div_iff₀ hden_pos).mpr hsq_r
    have hlen2_r : ((hpOddMultsForPk n (p ^ (k + 2))).length : ℝ) ≤ 2 * (Nat.sqrt (n / p ^ (k + 2)) : ℝ) := by
      exact_mod_cast hlen2
    have hdiv2 : 2 * ((Nat.sqrt n : ℝ) / ((p : ℝ) * (3 : ℝ) ^ (k / 2))) = 2 * (Nat.sqrt n : ℝ) / ((p : ℝ) * (3 : ℝ) ^ (k / 2)) := by ring
    linarith only [hlen2_r, hdiv_r, hdiv2]
  -- Bound sum over `List.range M` by `∑ k ∈ Finset.range M, 2 * √n / (p * 3^(k/2))`.
  have hsum_le : ∀ (ls : List ℕ),
      (((ls.filterMap fun k => if p ^ (k + 2) < n then some (p ^ (k + 2)) else none).map
        (fun pk => (hpOddMultsForPk n pk).length)).sum : ℝ) ≤
      (ls.map fun k => 2 * (Nat.sqrt n : ℝ) / ((p : ℝ) * (3 : ℝ) ^ (k / 2))).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons k rest ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      split_ifs with hlt
      · simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        linarith only [hterm k hlt, ih]
      · have hpos : (0 : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) / ((p : ℝ) * (3 : ℝ) ^ (k / 2)) := by positivity
        linarith only [ih, hpos]
  refine le_trans (hsum_le (List.range (natEnc n).length)) ?_
  have hsum_rng : ∀ (M : ℕ) (f : ℕ → ℝ), ((List.range M).map f).sum = ∑ k ∈ Finset.range M, f k := by
    intro M f; induction M with
    | zero => simp
    | succ M ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  rw [hsum_rng]
  -- Geometric series bound: `∑_{k < M} 1 / 3^(k/2) ≤ 3`!
  have hgeom : ∀ (J : ℕ), ∑ j ∈ Finset.range J, ((1 : ℝ) / 3) ^ j ≤ 3 / 2 := by
    intro J; induction J with
    | zero => norm_num
    | succ J ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero]
      have hfac : ∑ j ∈ Finset.range J, ((1 : ℝ) / 3) ^ (j + 1) =
          (1 / 3 : ℝ) * ∑ j ∈ Finset.range J, ((1 : ℝ) / 3) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      rw [hfac]; linarith only [ih]
  have hpair : ∀ (M : ℕ), ∑ k ∈ Finset.range M, ((1 : ℝ) / 3) ^ (k / 2) ≤ 3 := by
    intro M
    have hsub : ∑ k ∈ Finset.range M, ((1 : ℝ) / 3) ^ (k / 2) ≤
        ∑ k ∈ Finset.range (2 * (M + 1)), ((1 : ℝ) / 3) ^ (k / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    have h2 : ∀ (J : ℕ), ∑ k ∈ Finset.range (2 * J), ((1 : ℝ) / 3) ^ (k / 2) =
        2 * ∑ j ∈ Finset.range J, ((1 : ℝ) / 3) ^ j := by
      intro J; induction J with
      | zero => simp
      | succ J ih =>
        have hrew : 2 * (J + 1) = 2 * J + 1 + 1 := by omega
        rw [hrew, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hd1 : (2 * J) / 2 = J := by omega
        have hd2 : (2 * J + 1) / 2 = J := by omega
        rw [hd1, hd2]; ring
    rw [h2] at hsub
    linarith only [hsub, hgeom (M + 1)]
  have hrew : ∑ k ∈ Finset.range (natEnc n).length,
      2 * (Nat.sqrt n : ℝ) / ((p : ℝ) * (3 : ℝ) ^ (k / 2)) =
      (2 * (Nat.sqrt n : ℝ) / (p : ℝ)) * ∑ k ∈ Finset.range (natEnc n).length, ((1 : ℝ) / 3) ^ (k / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div, inv_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  rw [hrew]
  have hcoeff : (0 : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) / (p : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hpair (natEnc n).length) hcoeff
  have hmul3 : 2 * (Nat.sqrt n : ℝ) / (p : ℝ) * 3 = 6 * (Nat.sqrt n : ℝ) / (p : ℝ) := by ring
  linarith only [hmul, hmul3]

/-- **Higher-Power Triples Length Bound (`O(√n · (log₂ log₂ n + 8))`):** -/
theorem genHigherPowerTriples_length_le (n : ℕ) :
    (genHigherPowerTriples n).length ≤
      12 * (Nat.sqrt n + 1) * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 8) := by
  unfold genHigherPowerTriples genHigherPowerTriplesFromPrimes
  rw [(mergeSortNat_perm _).length_eq]
  unfold genHigherPowerTriplesRaw
  rw [List.length_flatten, List.map_map, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  have hmap_sum : ∀ (l : List ℕ) (f : ℕ → ℕ), l.Nodup → (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
    intro l f hl; induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      have hnot : a ∉ l.toFinset := by simpa using hl.1
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hl.2]
  rw [hmap_sum _ _ (spec_primesUpTo_nodup (Nat.sqrt n))]
  dsimp only [Function.comp_apply]
  have htoFin : (Model.primesUpTo (Nat.sqrt n)).toFinset = Nat.primesLE (Nat.sqrt n) := by
    ext p
    simp only [List.mem_toFinset, spec_primesUpTo_mem_iff, Nat.mem_primesLE]
    tauto
  rw [htoFin]
  -- Move to `ℝ` and apply `hpPrime_contrib_le_real` + `sum_inv_prime_le`!
  suffices hR : (((∑ p ∈ Nat.primesLE (Nat.sqrt n),
      ((hpPowersForPrime n p).map (fun pk => (hpOddMultsForPk n pk).length)).sum) : ℕ) : ℝ) ≤
      ((12 * (Nat.sqrt n + 1) * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 8) : ℕ) : ℝ) by
    exact_mod_cast hR
  rw [Nat.cast_sum]
  have hsum_step : ∑ p ∈ Nat.primesLE (Nat.sqrt n),
      (((hpPowersForPrime n p).map (fun pk => (hpOddMultsForPk n pk).length)).sum : ℝ) ≤
      6 * (Nat.sqrt n : ℝ) * ∑ p ∈ Nat.primesLE (Nat.sqrt n), (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    by_cases hp3 : 3 ≤ p
    · have h := hpPrime_contrib_le_real n p hp3
      rw [mul_one_div]; exact h
    · have hp2 : p = 2 := by have := hp_prime.two_le; omega
      subst hp2
      have h0 : hpPowersForPrime n 2 = [] := by unfold hpPowersForPrime; simp
      rw [h0]; simp
  have hinv := sum_inv_prime_le (Nat.sqrt n)
  have hlog_le : Real.log (Real.log (max (Nat.sqrt n) 19 : ℕ)) + 3 ≤
      2 * ((Nat.log 2 (Nat.log 2 (n + 2) + 2) : ℝ) + 8) := by
    -- Elementary bound: `Real.log (m : ℝ) ≤ Nat.log 2 m + 1` since `m < 2^(Nat.log 2 m + 1) ≤ exp(Nat.log 2 m + 1)`.
    have hlog_nat : ∀ m : ℕ, 1 ≤ m → Real.log (m : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := fun m hm => by
      have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
      have h1 : (m : ℝ) ≤ ((2 : ℝ) ^ (Nat.log 2 m + 1)) := by exact_mod_cast le_of_lt hlt
      have h2 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)
      have h3 : (2 : ℝ) ^ (Nat.log 2 m + 1) ≤ (Real.exp 1) ^ (Nat.log 2 m + 1) :=
        pow_le_pow_left₀ (by norm_num) h2 _
      have h4 : (Real.exp 1) ^ (Nat.log 2 m + 1) = Real.exp ((Nat.log 2 m : ℝ) + 1) := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
      exact (Real.log_le_iff_le_exp (by exact_mod_cast hm)).mpr (le_trans h1 (h4 ▸ h3))
    have hmax1 : 1 ≤ max (Nat.sqrt n) 19 := by omega
    have hL1 := hlog_nat (max (Nat.sqrt n) 19) hmax1
    have hM_le : Nat.log 2 (max (Nat.sqrt n) 19) + 1 ≤ Nat.log 2 (n + 2) + 6 := by
      have h1 : max (Nat.sqrt n) 19 ≤ (n + 2) * 16 := by
        have := Nat.sqrt_le_self n; omega
      have h2 : Nat.log 2 (max (Nat.sqrt n) 19) ≤ Nat.log 2 ((n + 2) * 16) := Nat.log_mono_right h1
      have h3 : Nat.log 2 ((n + 2) * 16) ≤ Nat.log 2 (n + 2) + 4 := by
        have hlt : (n + 2) * 16 < 2 ^ (Nat.log 2 (n + 2) + 5) := by
          have := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n + 2)
          have hpow : 2 ^ (Nat.log 2 (n + 2) + 5) = 2 ^ (Nat.log 2 (n + 2) + 1) * 16 := by
            rw [pow_add, pow_succ]; ring
          rw [hpow]; omega
        have := Nat.log_lt_of_lt_pow (b := 2) (by omega : (n + 2) * 16 ≠ 0) hlt
        omega
      omega
    have hL1' : Real.log (max (Nat.sqrt n) 19 : ℕ) ≤ ((Nat.log 2 (n + 2) + 6 : ℕ) : ℝ) :=
      le_trans hL1 (by exact_mod_cast hM_le)
    have hlog_pos : (0 : ℝ) < Real.log (max (Nat.sqrt n) 19 : ℕ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < max (Nat.sqrt n) 19))
    have hL2 : Real.log (Real.log (max (Nat.sqrt n) 19 : ℕ)) ≤
        Real.log ((Nat.log 2 (n + 2) + 6 : ℕ) : ℝ) := Real.log_le_log hlog_pos hL1'
    have hL3 := hlog_nat (Nat.log 2 (n + 2) + 6) (by omega)
    have hM2 : Nat.log 2 (Nat.log 2 (n + 2) + 6) ≤ Nat.log 2 (Nat.log 2 (n + 2) + 2) + 2 := by
      have h1 : Nat.log 2 (n + 2) + 6 ≤ (Nat.log 2 (n + 2) + 2) * 4 := by omega
      have h2 : Nat.log 2 (Nat.log 2 (n + 2) + 6) ≤ Nat.log 2 ((Nat.log 2 (n + 2) + 2) * 4) :=
        Nat.log_mono_right h1
      have hlt : (Nat.log 2 (n + 2) + 2) * 4 < 2 ^ (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 3) := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by decide) (Nat.log 2 (n + 2) + 2)
        have hpow : 2 ^ (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 3) =
            2 ^ (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1) * 4 := by rw [pow_add, pow_succ]; ring
        rw [hpow]; omega
      have := Nat.log_lt_of_lt_pow (b := 2) (by omega : (Nat.log 2 (n + 2) + 2) * 4 ≠ 0) hlt
      omega
    have hM2_r : (Nat.log 2 (Nat.log 2 (n + 2) + 6) : ℝ) ≤ (Nat.log 2 (Nat.log 2 (n + 2) + 2) : ℝ) + 2 := by
      exact_mod_cast hM2
    linarith only [hL2, hL3, hM2_r]
  have hsq_nonneg : (0 : ℝ) ≤ 6 * (Nat.sqrt n : ℝ) := by positivity
  have h1 : 6 * (Nat.sqrt n : ℝ) * ∑ p ∈ Nat.primesLE (Nat.sqrt n), (1 : ℝ) / (p : ℝ) ≤
      6 * (Nat.sqrt n : ℝ) * (2 * ((Nat.log 2 (Nat.log 2 (n + 2) + 2) : ℝ) + 8)) :=
    mul_le_mul_of_nonneg_left (le_trans hinv hlog_le) hsq_nonneg
  have h2 : 6 * (Nat.sqrt n : ℝ) * (2 * ((Nat.log 2 (Nat.log 2 (n + 2) + 2) : ℝ) + 8)) ≤
      12 * ((Nat.sqrt n : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (n + 2) + 2) : ℝ) + 8) := by
    have hpos : (0 : ℝ) ≤ (Nat.log 2 (Nat.log 2 (n + 2) + 2) : ℝ) + 8 := by positivity
    nlinarith only [hpos]
  have hrhs : ((12 * (Nat.sqrt n + 1) * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 8) : ℕ) : ℝ) =
      12 * ((Nat.sqrt n : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (n + 2) + 2) : ℝ) + 8) := by push_cast; ring
  rw [hrhs]
  exact le_trans hsum_step (le_trans h1 h2)

/-- Every generated `pk` emits at least 1 triple (`1^2 * pk < n`), so `pks.length ≤ triples.length`. -/
lemma hpPks_length_le_triples (n : ℕ) (primes : List ℕ) :
    ((primes.map (hpPowersForPrime n)).flatten).length ≤
      (genHigherPowerTriplesRaw n primes).length := by
  unfold genHigherPowerTriplesRaw; dsimp only
  set pks := (primes.map (hpPowersForPrime n)).flatten
  have hall : ∀ pk ∈ pks, 1 ≤ (hpOddMultsForPk n pk).length := by
    intro pk hpk
    rw [List.mem_flatten] at hpk; rcases hpk with ⟨l, hl, hpkl⟩
    rcases List.mem_map.mp hl with ⟨p, _, rfl⟩
    rcases hpPowersForPrime_mem_iff.mp hpkl with ⟨hp3, ν, _, rfl, hlt⟩
    exact (hpOddMultsForPk_length_ge_sub n (p ^ ν) (Nat.one_le_pow _ _ (by omega)) hlt).2
  clear_value pks
  induction pks with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h1 := hall pk List.mem_cons_self
    have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem pk hx))
    omega

/-! ## Section 2: `TM2Spec` for Higher-Power Triples Generation -/

private noncomputable def tmHpPowStepCore
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let eIn := pairBitEnc nat3Enc natEnc
  let mSt := TM2Spec.fst nat3Enc natEnc
  let mN := TM2Spec.comp mSt (TM2Spec.fst natEnc nat2Enc)
  let mPC := TM2Spec.comp mSt (TM2Spec.snd natEnc nat2Enc)
  let mP := TM2Spec.comp mPC (TM2Spec.fst natEnc natEnc)
  let mCur := TM2Spec.comp mPC (TM2Spec.snd natEnc natEnc)
  let mLt := TM2Spec.comp (TM2Spec.pair mCur mN) tmNatLt
  let mNext := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mCur mP) (tmNatMul M)) mN) tmMinNat
  let mThen := TM2Spec.pair (TM2Spec.pair mN (TM2Spec.pair mP mNext)) (TM2Spec.comp mCur (tmListSingleton natEnc))
  let mElse := TM2Spec.pair (TM2Spec.pair mN (TM2Spec.pair mP mN)) (TM2Spec.const eIn (listBitEnc natEnc) [])
  TM2Spec.cond mLt mThen mElse

private noncomputable def tmHpPowStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat3Enc natEnc) (pairBitEnc nat3Enc (listBitEnc natEnc))
      (fun q => hpPowStepFn q.1 q.2) :=
  tmSpecCongr (tmHpPowStepCore M) (fun q => by
    rfl)

private lemma tmHpPowStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (n p cur k W : ℕ), 1 ≤ W →
      (natEnc n).length ≤ W → (natEnc p).length ≤ W → (natEnc cur).length ≤ W → (natEnc k).length ≤ W →
      (tmHpPowStep M).timeOf ((n, (p, cur)), k) ≤ C * (mulTimeBound M (2 * W) + W) ∧
      (tmHpPowStep M).spaceOf ((n, (p, cur)), k) ≤ C * (mulTimeBound M (2 * W) * maxPushCount M.tm + W) ∧
      (nat3Enc (hpPowStepFn (n, (p, cur)) k).1).length ≤ 9 * W ∧
      (listBitEnc natEnc (hpPowStepFn (n, (p, cur)) k).2).length ≤ 4 * W := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton natEnc
  obtain ⟨Cmn, hCmn⟩ := isLinM_tmMinNat
  set C0 := Cs + Cmn + 1
  refine ⟨10 ^ 7 * C0, fun n p cur k W hW hn hp hcur hk => ?_⟩
  set st := (n, (p, cur)); set q := (st, k)
  set Tm := mulTimeBound M (2 * W); set Sm := Tm * maxPushCount M.tm
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hW_C0T : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ hC1)
  have hTm_C0T : Tm ≤ C0 * (Tm + W) := le_trans (Nat.le_add_right Tm W) (Nat.le_mul_of_pos_left _ hC1)
  have hC0W_T : C0 * W ≤ C0 * (Tm + W) := Nat.mul_le_mul_left C0 (Nat.le_add_left W Tm)
  have hW_C0S : W ≤ C0 * (Sm + W) := le_trans (Nat.le_add_left W Sm) (Nat.le_mul_of_pos_left _ hC1)
  have hSm_C0S : Sm ≤ C0 * (Sm + W) := le_trans (Nat.le_add_right Sm W) (Nat.le_mul_of_pos_left _ hC1)
  have hC0W_S : C0 * W ≤ C0 * (Sm + W) := Nat.mul_le_mul_left C0 (Nat.le_add_left W Sm)
  have hpcurL : (nat2Enc (p, cur)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hstL : (nat3Enc st).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (n, (p, cur))
    dsimp only [nat3Enc, st] at h1 ⊢; omega
  have hInL : (pairBitEnc nat3Enc natEnc q).length ≤ 22 * W := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  have hprodL : (natEnc (cur * p)).length ≤ 2 * W := by have := natEnc_len_mul_le cur p; omega
  have hnextL : (natEnc (min (cur * p) n)).length ≤ W :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hn
  have hSingL : (listBitEnc natEnc [cur]).length ≤ 4 * W := by simp [listBitEnc_length]; omega
  have hNilL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 4 * W := by simp [listBitEnc]
  have hSt1L : (nat3Enc (n, (p, min (cur * p) n))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (n, (p, min (cur * p) n))
    have h2 := pairBitEnc_length natEnc natEnc (p, min (cur * p) n)
    dsimp only [nat3Enc, nat2Enc] at h1 h2 ⊢; omega
  have hSt2L : (nat3Enc (n, (p, n))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (n, (p, n))
    have h2 := pairBitEnc_length natEnc natEnc (p, n)
    dsimp only [nat3Enc, nat2Enc] at h1 h2 ⊢; omega
  have hThenL : (pairBitEnc nat3Enc (listBitEnc natEnc) ((n, (p, min (cur * p) n)), [cur])).length ≤ 24 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hElseL : (pairBitEnc nat3Enc (listBitEnc natEnc) ((n, (p, n)), [])).length ≤ 24 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hOut1 : (nat3Enc (hpPowStepFn st k).1).length ≤ 9 * W := by
    unfold hpPowStepFn; dsimp only [st]; split_ifs <;> [exact hSt1L; exact hSt2L]
  have hOut2 : (listBitEnc natEnc (hpPowStepFn st k).2).length ≤ 4 * W := by
    unfold hpPowStepFn; dsimp only [st]; split_ifs <;> [exact hSingL; exact hNilL]
  have hlt_t : tmNatLt.timeOf (cur, n) ≤ 60 * W := by have h := tmNatLt_timeOf_le (cur, n); dsimp only at h; omega
  have hlt_s : tmNatLt.spaceOf (cur, n) ≤ 60 * W := by have h := tmNatLt_spaceOf_le (cur, n); dsimp only at h; omega
  have hmul := tmNatMul_bounds_simple M cur p W hW hcur hp
  have hmul_t : (tmNatMul M).timeOf (cur, p) ≤ 200 * (Tm + W) := hmul.1
  have hmul_s : (tmNatMul M).spaceOf (cur, p) ≤ 200 * (Sm + W) := hmul.2
  have hmn := hCmn (cur * p, n) trivial; dsimp only at hmn
  have hmn_t : tmMinNat.timeOf (cur * p, n) ≤ 8 * (C0 * W) := by
    have h1 : Cmn * ((nat2Enc (cur * p, n)).length + 1) ≤ C0 * (8 * W) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by rw [pairBitEnc_length]; dsimp only; omega)
    have h2 : C0 * (8 * W) = 8 * (C0 * W) := by ring
    exact le_trans hmn.1 (h2 ▸ h1)
  have hmn_s : tmMinNat.spaceOf (cur * p, n) ≤ 8 * (C0 * W) := by
    have h1 : Cmn * ((nat2Enc (cur * p, n)).length + 1) ≤ C0 * (8 * W) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by rw [pairBitEnc_length]; dsimp only; omega)
    have h2 : C0 * (8 * W) = 8 * (C0 * W) := by ring
    exact le_trans hmn.2.1 (h2 ▸ h1)
  have hsg := hCs cur trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton natEnc).timeOf cur ≤ 2 * (C0 * W) := by
    have h1 : Cs * ((natEnc cur).length + 1) ≤ C0 * (2 * W) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (2 * W) = 2 * (C0 * W) := by ring
    exact le_trans hsg.1 (h2 ▸ h1)
  have hsg_s : (tmListSingleton natEnc).spaceOf cur ≤ 2 * (C0 * W) := by
    have h1 : Cs * ((natEnc cur).length + 1) ≤ C0 * (2 * W) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (2 * W) = 2 * (C0 * W) := by ring
    exact le_trans hsg.2.1 (h2 ▸ h1)
  let eIn := pairBitEnc nat3Enc natEnc
  let mSt := TM2Spec.fst nat3Enc natEnc
  let mN := TM2Spec.comp mSt (TM2Spec.fst natEnc nat2Enc)
  let mPC := TM2Spec.comp mSt (TM2Spec.snd natEnc nat2Enc)
  let mP := TM2Spec.comp mPC (TM2Spec.fst natEnc natEnc)
  let mCur := TM2Spec.comp mPC (TM2Spec.snd natEnc natEnc)
  let mLt := TM2Spec.comp (TM2Spec.pair mCur mN) tmNatLt
  let mNext := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mCur mP) (tmNatMul M)) mN) tmMinNat
  let mThen := TM2Spec.pair (TM2Spec.pair mN (TM2Spec.pair mP mNext)) (TM2Spec.comp mCur (tmListSingleton natEnc))
  let mElse := TM2Spec.pair (TM2Spec.pair mN (TM2Spec.pair mP mN)) (TM2Spec.const eIn (listBitEnc natEnc) [])
  have ⟨hSt_t, hSt_s⟩ := tm_fst_ts nat3Enc natEnc q hstL hk
  have ⟨hNf_t, hNf_s⟩ := tm_fst_ts natEnc nat2Enc st hn hpcurL
  have ⟨hPCf_t, hPCf_s⟩ := tm_snd_ts natEnc nat2Enc st hn hpcurL
  have ⟨hN_t, hN_s⟩ := tm_comp_ts mSt (TM2Spec.fst _ _) q hSt_t hSt_s hNf_t hNf_s hInL hstL hn
  have ⟨hPC_t, hPC_s⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) q hSt_t hSt_s hPCf_t hPCf_s hInL hstL hpcurL
  have ⟨hPf_t, hPf_s⟩ := tm_fst_ts natEnc natEnc (p, cur) hp hcur
  have ⟨hCf_t, hCf_s⟩ := tm_snd_ts natEnc natEnc (p, cur) hp hcur
  have ⟨hP_t, hP_s⟩ := tm_comp_ts mPC (TM2Spec.fst _ _) q hPC_t hPC_s hPf_t hPf_s hInL hpcurL hp
  have ⟨hC_t, hC_s⟩ := tm_comp_ts mPC (TM2Spec.snd _ _) q hPC_t hPC_s hCf_t hCf_s hInL hpcurL hcur
  have ⟨hLtp_t, hLtp_s, hLtp_o⟩ := tm_pair_ts mCur mN q hC_t hC_s hN_t hN_s hInL hcur hn
  have hbL : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have ⟨hLt_t, hLt_s⟩ := tm_comp_ts _ tmNatLt q hLtp_t hLtp_s hlt_t hlt_s hInL hLtp_o (hbL _)
  have ⟨hMp_t, hMp_s, hMp_o⟩ := tm_pair_ts mCur mP q hC_t hC_s hP_t hP_s hInL hcur hp
  have ⟨hM_t, hM_s⟩ := tm_comp_ts _ (tmNatMul M) q hMp_t hMp_s hmul_t hmul_s hInL hMp_o hprodL
  have ⟨hNp_t, hNp_s, hNp_o⟩ := tm_pair_ts _ mN q hM_t hM_s hN_t hN_s hInL hprodL hn
  have ⟨hNx_t, hNx_s⟩ := tm_comp_ts _ tmMinNat q hNp_t hNp_s hmn_t hmn_s hInL hNp_o hnextL
  have ⟨hPNx_t, hPNx_s, hPNx_o⟩ := tm_pair_ts mP mNext q hP_t hP_s hNx_t hNx_s hInL hp hnextL
  have ⟨hSt1_t, hSt1_s, hSt1_o⟩ := tm_pair_ts mN _ q hN_t hN_s hPNx_t hPNx_s hInL hn hPNx_o
  have ⟨hSg_t, hSg_s⟩ := tm_comp_ts mCur (tmListSingleton natEnc) q hC_t hC_s hsg_t hsg_s hInL hcur hSingL
  have ⟨hTh_t0, hTh_s0, _⟩ := tm_pair_ts _ _ q hSt1_t hSt1_s hSg_t hSg_s hInL hSt1_o hSingL
  have hTh_t : mThen.timeOf q ≤ 10 ^ 6 * (C0 * (Tm + W)) := by dsimp only [mThen]; linarith only [hTh_t0, hW_C0T, hTm_C0T, hC0W_T, hW]
  have hTh_s : mThen.spaceOf q ≤ 10 ^ 6 * (C0 * (Sm + W)) := by dsimp only [mThen]; linarith only [hTh_s0, hW_C0S, hSm_C0S, hC0W_S, hW]
  have ⟨hPN_t, hPN_s, hPN_o⟩ := tm_pair_ts mP mN q hP_t hP_s hN_t hN_s hInL hp hn
  have ⟨hSt2_t, hSt2_s, hSt2_o⟩ := tm_pair_ts mN _ q hN_t hN_s hPN_t hPN_s hInL hn hPN_o
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts eIn (listBitEnc natEnc) [] q hInL hNilL
  have ⟨hEl_t0, hEl_s0, _⟩ := tm_pair_ts _ _ q hSt2_t hSt2_s hNil_t hNil_s hInL hSt2_o hNilL
  have hEl_t : mElse.timeOf q ≤ 10 ^ 6 * (C0 * (Tm + W)) := by dsimp only [mElse]; linarith only [hEl_t0, hW_C0T, hTm_C0T, hC0W_T, hW]
  have hEl_s : mElse.spaceOf q ≤ 10 ^ 6 * (C0 * (Sm + W)) := by dsimp only [mElse]; linarith only [hEl_s0, hW_C0S, hSm_C0S, hC0W_S, hW]
  have ⟨hAll_t, hAll_s, _⟩ := tm_cond_ts3 mLt mThen mElse q hLt_t hLt_s hTh_t hTh_s hEl_t hEl_s hInL hThenL hElseL
  have hmT : 10 ^ 7 * C0 * (Tm + W) = 10 ^ 7 * (C0 * (Tm + W)) := by ring
  have hmS : 10 ^ 7 * C0 * (Sm + W) = 10 ^ 7 * (C0 * (Sm + W)) := by ring
  refine ⟨?_, ?_, hOut1, hOut2⟩
  · have heq : (tmHpPowStep M).timeOf q = (TM2Spec.cond mLt mThen mElse).timeOf q :=
      congrArg (fun X => X.timeOf q) (rfl : tmHpPowStepCore M = TM2Spec.cond mLt mThen mElse)
    rw [heq]; change _ ≤ 10 ^ 7 * C0 * (Tm + W); linarith only [hAll_t, hW_C0T, hTm_C0T, hC0W_T, hW, hmT]
  · have heq : (tmHpPowStep M).spaceOf q = (TM2Spec.cond mLt mThen mElse).spaceOf q :=
      congrArg (fun X => X.spaceOf q) (rfl : tmHpPowStepCore M = TM2Spec.cond mLt mThen mElse)
    rw [heq]; change _ ≤ 10 ^ 7 * C0 * (Sm + W); linarith only [hAll_s, hW_C0S, hSm_C0S, hC0W_S, hW, hmS]

attribute [irreducible] tmHpPowStep

private noncomputable def tmHpPowersForPrimeCore
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let mN := TM2Spec.fst natEnc natEnc
  let mP := TM2Spec.snd natEnc natEnc
  let mGe3 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 3) mP) tmNatLe
  let mFuel := TM2Spec.comp mN tmNatBitLen
  let mRng := TM2Spec.comp mFuel tmRange
  let mCur0 := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mP mP) (tmNatMul M)) mN) tmMinNat
  let mSt0 := TM2Spec.pair mN (TM2Spec.pair mP mCur0)
  let mScan := TM2Spec.comp (TM2Spec.pair mSt0 mRng)
    (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmHpPowStep M))
  let mThen := TM2Spec.comp mScan (tmListFlatten natEnc)
  let mElse := TM2Spec.const nat2Enc (listBitEnc natEnc) []
  TM2Spec.cond mGe3 mThen mElse

/-- `TM2Spec` computing `hpPowersForPrime n p` (`[p^2, p^3, ... < n]` for `p ≥ 3`). -/
noncomputable def tmHpPowersForPrime
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat2Enc (listBitEnc natEnc) (fun q : ℕ × ℕ => hpPowersForPrime q.1 q.2) :=
  tmSpecCongr (tmHpPowersForPrimeCore M) (fun q => by
    rfl)

theorem tmHpPowersForPrime_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (n p W : ℕ), 1 ≤ W → (natEnc n).length ≤ W → (natEnc p).length ≤ W →
      (tmHpPowersForPrime M).timeOf (n, p) ≤ C * (W * (mulTimeBound M (2 * W) + W)) ∧
      (tmHpPowersForPrime M).spaceOf (n, p) ≤ C * (W ^ 2 + mulTimeBound M (2 * W) * maxPushCount M.tm) ∧
      (listBitEnc natEnc (hpPowersForPrime n p)).length ≤ 4 * W ^ 2 := by
  obtain ⟨Cst, hCst⟩ := tmHpPowStep_bounds M
  obtain ⟨Cmn, hCmn⟩ := isLinM_tmMinNat
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  set C0 := Cst + Cmn + Crng + Cfl + 1
  refine ⟨10 ^ 8 * C0, fun n p W hW hn hp => ?_⟩
  set Tm := mulTimeBound M (2 * W); set Sm := Tm * maxPushCount M.tm
  set BT := W * (Tm + W); set BS := W ^ 2 + Sm
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_BT : W ^ 2 ≤ BT := by
    have : W * W ≤ W * (Tm + W) := Nat.mul_le_mul_left W (Nat.le_add_left W Tm)
    have hsq : W * W = W ^ 2 := by ring
    dsimp only [BT]; omega
  have hW_BT : W ≤ BT := le_trans hW_sq hW2_BT
  have hW2_BS : W ^ 2 ≤ BS := by dsimp only [BS]; omega
  have hW_BS : W ≤ BS := le_trans hW_sq hW2_BS
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have hTm_BT : Tm ≤ BT := le_trans (Nat.le_add_right Tm W) (Nat.le_mul_of_pos_left _ hW)
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hCst_C : Cst ≤ C0 := by dsimp only [C0]; omega
  have hCmn_C : Cmn ≤ C0 := by dsimp only [C0]; omega
  have hCrng_C : Crng ≤ C0 := by dsimp only [C0]; omega
  have hCfl_C : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hInL : (nat2Enc (n, p)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have h3L : (natEnc 3).length ≤ 2 := by decide
  have hfuelL : (natEnc (natEnc n).length).length ≤ W :=
    le_trans (natEnc_length_le_self _) hn
  have hp2L : (natEnc (p * p)).length ≤ 2 * W := by have := natEnc_len_sq_le p; omega
  have hcur0L : (natEnc (min (p * p) n)).length ≤ W := le_trans (natEnc_length_mono (min_le_right _ _)) hn
  set st0 := (n, (p, min (p * p) n))
  have hst0L : (nat3Enc st0).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (n, (p, min (p * p) n))
    have h2 := pairBitEnc_length natEnc natEnc (p, min (p * p) n)
    dsimp only [nat3Enc, nat2Enc, st0] at h1 h2 ⊢; omega
  have hRngL : (listBitEnc natEnc (List.range (natEnc n).length)).length ≤ 4 * W ^ 2 := by
    have hmem : ∀ k ∈ List.range (natEnc n).length, (natEnc k).length ≤ W := fun k hk =>
      le_trans (natEnc_length_le_self k) (le_trans (le_of_lt (List.mem_range.mp hk)) hn)
    have h1 := listBitEnc_natEnc_length_le hW hmem
    rw [List.length_range] at h1
    have h2 : (natEnc n).length * W ≤ W * W := Nat.mul_le_mul_right W hn
    have h3 : W * W = W ^ 2 := by ring
    omega
  -- Scan invariant: state `(n, (p, cur))` always has `(natEnc cur).length ≤ W`!
  have hScan : ∀ (cur0 : ℕ) (ks : List ℕ),
      (natEnc cur0).length ≤ W → (∀ k ∈ ks, (natEnc k).length ≤ W) →
      listScanTime (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2)
        (fun q => 2 * (tmHpPowStep M).timeOf q + 6 * (nat3Enc q.1).length + 8 * (natEnc q.2).length +
          18 * (nat3Enc (hpPowStepFn q.1 q.2).1).length + 6 * (listBitEnc natEnc (hpPowStepFn q.1 q.2).2).length + 52)
        (n, (p, cur0)) ks ≤ ks.length * (2 * (Cst * (Tm + W)) + 320 * W) ∧
      listScanSpace (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2)
        (fun q => (tmHpPowStep M).spaceOf q + 4 * (nat3Enc q.1).length + 2 * (natEnc q.2).length +
          4 * (nat3Enc (hpPowStepFn q.1 q.2).1).length + 2 * (listBitEnc natEnc (hpPowStepFn q.1 q.2).2).length + 12)
        (n, (p, cur0)) ks ≤ Cst * (Sm + W) + 100 * W ∧
      (listBitEnc (listBitEnc natEnc) (listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2)
        (n, (p, cur0)) ks)).length ≤ ks.length * (10 * W) := by
    intro cur0 ks; induction ks generalizing cur0 with
    | nil => intro _ _; simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
    | cons k rest ih =>
      intro hcur0 hks
      have hkL := hks k List.mem_cons_self
      have hst := hCst n p cur0 k W hW hn hp hcur0 hkL
      have hcur_L : (nat3Enc (n, (p, cur0))).length ≤ 9 * W := by
        have h1 := pairBitEnc_length natEnc nat2Enc (n, (p, cur0))
        have h2 := pairBitEnc_length natEnc natEnc (p, cur0)
        dsimp only [nat3Enc, nat2Enc] at h1 h2 ⊢; omega
      have hnext_cur : ∃ cur1, (hpPowStepFn (n, (p, cur0)) k).1 = (n, (p, cur1)) ∧ (natEnc cur1).length ≤ W := by
        unfold hpPowStepFn; dsimp only
        split_ifs
        · exact ⟨min (cur0 * p) n, rfl, le_trans (natEnc_length_mono (min_le_right _ _)) hn⟩
        · exact ⟨n, rfl, hn⟩
      rcases hnext_cur with ⟨cur1, hcur1_eq, hcur1L⟩
      have hrec := ih cur1 hcur1L (fun x hx => hks x (List.mem_cons_of_mem k hx))
      simp only [listScanTime, listScanSpace, listScanMap, List.length_cons]
      rw [hcur1_eq] at hst ⊢
      refine ⟨?_, ?_, ?_⟩
      · have h1 : (rest.length + 1) * (2 * (Cst * (Tm + W)) + 320 * W) =
            (2 * (Cst * (Tm + W)) + 320 * W) + rest.length * (2 * (Cst * (Tm + W)) + 320 * W) := by ring
        linarith only [hst.1, hst.2.2.1, hst.2.2.2, hcur_L, hkL, hrec.1, h1, hW]
      · refine max_le ?_ hrec.2.1
        dsimp only [Sm, Tm]; linarith only [hst.2.1, hst.2.2.1, hst.2.2.2, hcur_L, hkL, hW]
      · have hcons : (listBitEnc (listBitEnc natEnc) ((hpPowStepFn (n, (p, cur0)) k).2 ::
            listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2) (n, (p, cur1)) rest)).length =
            2 * (listBitEnc natEnc (hpPowStepFn (n, (p, cur0)) k).2).length + 2 +
              (listBitEnc (listBitEnc natEnc) (listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2)
                (n, (p, cur1)) rest)).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        have h1 : (rest.length + 1) * (10 * W) = 10 * W + rest.length * (10 * W) := by ring
        rw [hcons]; linarith only [hst.2.2.2, hrec.2.2, h1, hW]
  have hks_mem : ∀ k ∈ List.range (natEnc n).length, (natEnc k).length ≤ W := fun k hk =>
    le_trans (natEnc_length_le_self k) (le_trans (le_of_lt (List.mem_range.mp hk)) hn)
  have hSC := hScan (min (p * p) n) (List.range (natEnc n).length) hcur0L hks_mem
  set rows := listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2) st0 (List.range (natEnc n).length)
  have hRowsL : (listBitEnc (listBitEnc natEnc) rows).length ≤ 10 * W ^ 2 := by
    have h1 := hSC.2.2; rw [List.length_range] at h1
    have h2 : (natEnc n).length * (10 * W) ≤ W * (10 * W) := Nat.mul_le_mul_right _ hn
    have h3 : W * (10 * W) = 10 * W ^ 2 := by ring
    omega
  have hThenOutL : (listBitEnc natEnc rows.flatten).length ≤ 4 * W ^ 2 := by
    have hlen_rows : rows.flatten.length ≤ W := by
      have haux : ∀ (cur0 : ℕ) (ks : List ℕ),
          (listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2) (n, (p, cur0)) ks).flatten.length ≤ ks.length := by
        intro cur0 ks; induction ks generalizing cur0 with
        | nil => simp [listScanMap]
        | cons k rest ih =>
          rw [listScanMap, List.flatten_cons, List.length_append, List.length_cons]
          by_cases hlt : cur0 < n
          · have hst : hpPowStepFn (n, (p, cur0)) k = ((n, (p, min (cur0 * p) n)), [cur0]) := by
              unfold hpPowStepFn; simp [hlt]
            rw [hst]; have := ih (min (cur0 * p) n); simp only [List.length_singleton]; omega
          · have hst : hpPowStepFn (n, (p, cur0)) k = ((n, (p, n)), []) := by
              unfold hpPowStepFn; simp [hlt]
            rw [hst]; have := ih n; simp only [List.length_nil]; omega
      exact le_trans (haux _ _) (by rw [List.length_range]; exact hn)
    have hmem_rows : ∀ x ∈ rows.flatten, (natEnc x).length ≤ W := by
      have haux : ∀ (cur0 : ℕ) (ks : List ℕ),
          ∀ x ∈ (listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2) (n, (p, cur0)) ks).flatten, x < n := by
        intro cur0 ks; induction ks generalizing cur0 with
        | nil => simp [listScanMap]
        | cons k rest ih =>
          intro x hx
          rw [listScanMap, List.flatten_cons, List.mem_append] at hx
          change x ∈ (hpPowStepFn (n, (p, cur0)) k).2 ∨
            x ∈ (listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => hpPowStepFn q.1 q.2)
              (hpPowStepFn (n, (p, cur0)) k).1 rest).flatten at hx
          dsimp only [hpPowStepFn] at hx
          split_ifs at hx with hlt
          · rcases hx with hx1 | hx2
            · simp at hx1; subst hx1; exact of_decide_eq_true hlt
            · exact ih (min (cur0 * p) n) x hx2
          · rcases hx with hx1 | hx2
            · simp at hx1
            · exact ih n x hx2
      intro x hx; exact le_trans (natEnc_length_mono (le_of_lt (haux _ _ x hx))) hn
    have h1 := listBitEnc_natEnc_length_le hW hmem_rows
    have h2 : rows.flatten.length * W ≤ W * W := Nat.mul_le_mul_right W hlen_rows
    have h3 : W * W = W ^ 2 := by ring
    omega
  have hElseOutL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 4 * W ^ 2 := by simp [listBitEnc]
  have hOutL : (listBitEnc natEnc (hpPowersForPrime n p)).length ≤ 4 * W ^ 2 := by
    unfold hpPowersForPrime; split_ifs <;> [exact hThenOutL; exact hElseOutL]
  have hSM_t : (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmHpPowStep M)).timeOf (st0, List.range (natEnc n).length) ≤
      3000 * (C0 * BT) := by
    have h0 := tmListScanMap_timeOf_le nat3Enc natEnc (listBitEnc natEnc) _ (tmHpPowStep M) (st0, List.range (natEnc n).length)
    dsimp only at h0
    have h1 := hSC.1; rw [List.length_range] at h1
    have h2 : (natEnc n).length * (2 * (Cst * (Tm + W)) + 320 * W) ≤ 322 * (C0 * BT) := by
      have ha : 2 * (Cst * (Tm + W)) + 320 * W ≤ 322 * (C0 * (Tm + W)) := by
        have h_cst : Cst * (Tm + W) ≤ C0 * (Tm + W) := Nat.mul_le_mul_right _ hCst_C
        have h_w : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ hC1)
        linarith only [h_cst, h_w]
      have hb := Nat.mul_le_mul hn ha
      have hc : W * (322 * (C0 * (Tm + W))) = 322 * (C0 * BT) := by dsimp only [BT]; ring
      omega
    linarith only [h0, h1, h2, hst0L, hRowsL, hW_BT, hW2_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmHpPowStep M)).spaceOf (st0, List.range (natEnc n).length) ≤
      3000 * (C0 * BS) := by
    have h0 := tmListScanMap_spaceOf_le nat3Enc natEnc (listBitEnc natEnc) _ (tmHpPowStep M) (st0, List.range (natEnc n).length)
    dsimp only at h0
    have hpin : (pairBitEnc nat3Enc (listBitEnc natEnc) (st0, List.range (natEnc n).length)).length ≤ 25 * W ^ 2 := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hst0L, hRngL, hW_sq, hW]
    have h2 : Cst * (Sm + W) ≤ 2 * (C0 * BS) := by
      have ha : Cst * (Sm + W) ≤ C0 * (2 * BS) := Nat.mul_le_mul hCst_C (by linarith only [hSm_BS, hW_BS])
      have hb : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
      omega
    linarith only [h0, hSC.2.1, hpin, h2, hst0L, hRowsL, hW_BS, hW2_BS, hBS_C, h1_BS]
  have hFl := hCfl rows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf rows ≤ 11 * (C0 * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (11 * BT) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hW2_BT, h1_BT])
    have h2 : C0 * (11 * BT) = 11 * (C0 * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf rows ≤ 11 * (C0 * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (11 * BS) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hW2_BS, h1_BS])
    have h2 : C0 * (11 * BS) = 11 * (C0 * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have hRng := hCrng (natEnc n).length trivial; dsimp only at hRng
  have hRngSz : ((natEnc n).length + 1) * ((natEnc (natEnc n).length).length + 1) ≤ 4 * W ^ 2 := by
    have h1 := Nat.mul_le_mul (by omega : (natEnc n).length + 1 ≤ 2 * W)
      (by omega : (natEnc (natEnc n).length).length + 1 ≤ 2 * W)
    have h2 : (2 * W) * (2 * W) = 4 * W ^ 2 := by ring
    omega
  have hRng_t : tmRange.timeOf (natEnc n).length ≤ 4 * (C0 * BT) := by
    have h1 : Crng * (4 * W ^ 2) ≤ C0 * (4 * BT) := Nat.mul_le_mul hCrng_C (by linarith only [hW2_BT])
    have h2 : C0 * (4 * BT) = 4 * (C0 * BT) := by ring
    exact le_trans hRng.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRng_s : tmRange.spaceOf (natEnc n).length ≤ 4 * (C0 * BS) := by
    have h1 : Crng * (4 * W ^ 2) ≤ C0 * (4 * BS) := Nat.mul_le_mul hCrng_C (by linarith only [hW2_BS])
    have h2 : C0 * (4 * BS) = 4 * (C0 * BS) := by ring
    exact le_trans hRng.2.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hbl_t : tmNatBitLen.timeOf n ≤ 30 * W := by have := tmNatBitLen_timeOf_le n; omega
  have hbl_s : tmNatBitLen.spaceOf n ≤ 10 * W := by have := tmNatBitLen_spaceOf_le n; omega
  have hle_t : tmNatLe.timeOf (3, p) ≤ 60 * W := by have h := tmNatLe_timeOf_le (3, p); dsimp only at h; omega
  have hle_s : tmNatLe.spaceOf (3, p) ≤ 60 * W := by have h := tmNatLe_spaceOf_le (3, p); dsimp only at h; omega
  have hmul := tmNatMul_bounds_simple M p p W hW hp hp
  have hmul_t : (tmNatMul M).timeOf (p, p) ≤ 200 * (Tm + W) := hmul.1
  have hmul_s : (tmNatMul M).spaceOf (p, p) ≤ 200 * (Sm + W) := hmul.2
  have hmn := hCmn (p * p, n) trivial; dsimp only at hmn
  have hmn_t : tmMinNat.timeOf (p * p, n) ≤ 8 * (C0 * BT) := by
    have h1 : Cmn * ((nat2Enc (p * p, n)).length + 1) ≤ C0 * (8 * BT) :=
      Nat.mul_le_mul hCmn_C (by rw [pairBitEnc_length]; dsimp only; linarith only [hp2L, hn, hW_BT, hW])
    have h2 : C0 * (8 * BT) = 8 * (C0 * BT) := by ring
    exact le_trans hmn.1 (h2 ▸ h1)
  have hmn_s : tmMinNat.spaceOf (p * p, n) ≤ 8 * (C0 * BS) := by
    have h1 : Cmn * ((nat2Enc (p * p, n)).length + 1) ≤ C0 * (8 * BS) :=
      Nat.mul_le_mul hCmn_C (by rw [pairBitEnc_length]; dsimp only; linarith only [hp2L, hn, hW_BS, hW])
    have h2 : C0 * (8 * BS) = 8 * (C0 * BS) := by ring
    exact le_trans hmn.2.1 (h2 ▸ h1)
  let mN := TM2Spec.fst natEnc natEnc
  let mP := TM2Spec.snd natEnc natEnc
  let mGe3 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 3) mP) tmNatLe
  let mFuel := TM2Spec.comp mN tmNatBitLen
  let mRng := TM2Spec.comp mFuel tmRange
  let mCur0 := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mP mP) (tmNatMul M)) mN) tmMinNat
  let mSt0 := TM2Spec.pair mN (TM2Spec.pair mP mCur0)
  let mScan := TM2Spec.comp (TM2Spec.pair mSt0 mRng)
    (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmHpPowStep M))
  let mThen := TM2Spec.comp mScan (tmListFlatten natEnc)
  let mElse := TM2Spec.const nat2Enc (listBitEnc natEnc) []
  have ⟨hN_t, hN_s⟩ := tm_fst_ts natEnc natEnc (n, p) hn hp
  have ⟨hP_t, hP_s⟩ := tm_snd_ts natEnc natEnc (n, p) hn hp
  have ⟨h3c_t, h3c_s⟩ := tm_const_ts nat2Enc natEnc 3 (n, p) hInL h3L
  have ⟨hG3p_t, hG3p_s, hG3p_o⟩ := tm_pair_ts _ mP (n, p) h3c_t h3c_s hP_t hP_s hInL h3L hp
  have hbL : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have ⟨hGe3_t, hGe3_s⟩ := tm_comp_ts _ tmNatLe (n, p) hG3p_t hG3p_s hle_t hle_s hInL hG3p_o (hbL _)
  have ⟨hFlm_t, hFlm_s⟩ := tm_comp_ts mN tmNatBitLen (n, p) hN_t hN_s hbl_t hbl_s hInL hn hfuelL
  have ⟨hRg_t, hRg_s⟩ := tm_comp_ts mFuel tmRange (n, p) hFlm_t hFlm_s hRng_t hRng_s hInL hfuelL hRngL
  have ⟨hP2p_t, hP2p_s, hP2p_o⟩ := tm_pair_ts mP mP (n, p) hP_t hP_s hP_t hP_s hInL hp hp
  have ⟨hP2_t, hP2_s⟩ := tm_comp_ts _ (tmNatMul M) (n, p) hP2p_t hP2p_s hmul_t hmul_s hInL hP2p_o hp2L
  have ⟨hC0p_t, hC0p_s, hC0p_o⟩ := tm_pair_ts _ mN (n, p) hP2_t hP2_s hN_t hN_s hInL hp2L hn
  have ⟨hC0_t, hC0_s⟩ := tm_comp_ts _ tmMinNat (n, p) hC0p_t hC0p_s hmn_t hmn_s hInL hC0p_o hcur0L
  have ⟨hPC0_t, hPC0_s, hPC0_o⟩ := tm_pair_ts mP mCur0 (n, p) hP_t hP_s hC0_t hC0_s hInL hp hcur0L
  have ⟨hSt0_t, hSt0_s, hSt0_o⟩ := tm_pair_ts mN _ (n, p) hN_t hN_s hPC0_t hPC0_s hInL hn hPC0_o
  have ⟨hScP_t, hScP_s, hScP_o⟩ := tm_pair_ts mSt0 mRng (n, p) hSt0_t hSt0_s hRg_t hRg_s hInL hSt0_o hRngL
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ (tmHpPowStep M)) (n, p) hScP_t hScP_s hSM_t hSM_s hInL hScP_o hRowsL
  have ⟨hTh_t0, hTh_s0⟩ := tm_comp_ts mScan (tmListFlatten natEnc) (n, p) hSc_t hSc_s hFl_t hFl_s hInL hRowsL hThenOutL
  have hTh_t : mThen.timeOf (n, p) ≤ 10 ^ 7 * (C0 * BT) := by dsimp only [mThen]; linarith only [hTh_t0, hW_BT, hW2_BT, hTm_BT, hBT_C, h1_BT]
  have hTh_s : mThen.spaceOf (n, p) ≤ 10 ^ 7 * (C0 * BS) := by dsimp only [mThen]; linarith only [hTh_s0, hW_BS, hW2_BS, hSm_BS, hBS_C, h1_BS]
  have ⟨hEl_t, hEl_s⟩ := tm_const_ts nat2Enc (listBitEnc natEnc) [] (n, p) hInL hElseOutL
  have ⟨hAll_t, hAll_s, _⟩ := tm_cond_ts3 mGe3 mThen mElse (n, p) hGe3_t hGe3_s hTh_t hTh_s hEl_t hEl_s hInL hThenOutL hElseOutL
  have hmT : 10 ^ 8 * C0 * BT = 10 ^ 8 * (C0 * BT) := by ring
  have hmS : 10 ^ 8 * C0 * BS = 10 ^ 8 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : (tmHpPowersForPrime M).timeOf (n, p) = (TM2Spec.cond mGe3 mThen mElse).timeOf (n, p) :=
      congrArg (fun X => X.timeOf (n, p)) (rfl : tmHpPowersForPrimeCore M = TM2Spec.cond mGe3 mThen mElse)
    rw [heq]; change _ ≤ 10 ^ 8 * C0 * BT; linarith only [hAll_t, hW_BT, hW2_BT, hBT_C, h1_BT, hmT]
  · have heq : (tmHpPowersForPrime M).spaceOf (n, p) = (TM2Spec.cond mGe3 mThen mElse).spaceOf (n, p) :=
      congrArg (fun X => X.spaceOf (n, p)) (rfl : tmHpPowersForPrimeCore M = TM2Spec.cond mGe3 mThen mElse)
    rw [heq]; change _ ≤ 10 ^ 8 * C0 * BS; linarith only [hAll_s, hW_BS, hW2_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmHpPowersForPrime

private noncomputable def tmHpMultStepCore
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let eIn := pairBitEnc nat2Enc natEnc
  let mCtx := TM2Spec.fst nat2Enc natEnc
  let mK := TM2Spec.snd nat2Enc natEnc
  let mN := TM2Spec.comp mCtx (TM2Spec.fst natEnc natEnc)
  let mPk := TM2Spec.comp mCtx (TM2Spec.snd natEnc natEnc)
  let m2K := TM2Spec.comp (TM2Spec.pair mK mK) tmNatAdd
  let mM := TM2Spec.comp (TM2Spec.pair m2K (TM2Spec.const eIn natEnc 1)) tmNatAdd
  let mM2 := TM2Spec.comp (TM2Spec.pair mM mM) (tmNatMul M)
  let mV := TM2Spec.comp (TM2Spec.pair mM2 mPk) (tmNatMul M)
  let mLt := TM2Spec.comp (TM2Spec.pair mV mN) tmNatLt
  let mThen := TM2Spec.comp mV (tmListSingleton natEnc)
  let mElse := TM2Spec.const eIn (listBitEnc natEnc) []
  TM2Spec.pair mCtx (TM2Spec.cond mLt mThen mElse)

private noncomputable def tmHpMultStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat2Enc natEnc) (pairBitEnc nat2Enc (listBitEnc natEnc))
      (fun q => (q.1, hpMultStepFn q.1 q.2)) :=
  tmSpecCongr (tmHpMultStepCore M) (fun _ => rfl)

private lemma tmHpMultStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (n pk k W : ℕ), 1 ≤ W →
      (natEnc n).length ≤ W → (natEnc pk).length ≤ W → (natEnc k).length ≤ W →
      (tmHpMultStep M).timeOf ((n, pk), k) ≤ C * (mulTimeBound M (8 * W) + W) ∧
      (tmHpMultStep M).spaceOf ((n, pk), k) ≤ C * (mulTimeBound M (8 * W) * maxPushCount M.tm + W) ∧
      (listBitEnc natEnc (hpMultStepFn (n, pk) k)).length ≤ 16 * W := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton natEnc
  set C0 := Cs + 1
  refine ⟨10 ^ 8 * C0, fun n pk k W hW hn hpk hk => ?_⟩
  set ctx := (n, pk); set q := (ctx, k)
  set m := k + k + 1; set m2 := m * m; set v := m2 * pk
  set Tm := mulTimeBound M (8 * W); set Sm := Tm * maxPushCount M.tm
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hW_C0T : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ hC1)
  have hTm_C0T : Tm ≤ C0 * (Tm + W) := le_trans (Nat.le_add_right Tm W) (Nat.le_mul_of_pos_left _ hC1)
  have hC0W_T : C0 * W ≤ C0 * (Tm + W) := Nat.mul_le_mul_left C0 (Nat.le_add_left W Tm)
  have hW_C0S : W ≤ C0 * (Sm + W) := le_trans (Nat.le_add_left W Sm) (Nat.le_mul_of_pos_left _ hC1)
  have hSm_C0S : Sm ≤ C0 * (Sm + W) := le_trans (Nat.le_add_right Sm W) (Nat.le_mul_of_pos_left _ hC1)
  have hC0W_S : C0 * W ≤ C0 * (Sm + W) := Nat.mul_le_mul_left C0 (Nat.le_add_left W Sm)
  have h2kL : (natEnc (k + k)).length ≤ 2 * W := by have := natEnc_length_add_le k k; omega
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have hmL : (natEnc m).length ≤ 3 * W := by
    dsimp only [m]; have := natEnc_length_add_le (k + k) 1; rw [natEnc_length_one] at this; omega
  have hm2L : (natEnc m2).length ≤ 6 * W := by dsimp only [m2]; have := natEnc_len_sq_le m; omega
  have hvL : (natEnc v).length ≤ 7 * W := by
    dsimp only [v]; have := natEnc_len_mul_le m2 pk; omega
  have hctxL : (nat2Enc ctx).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only [ctx]; omega
  have hInL : (pairBitEnc nat2Enc natEnc q).length ≤ 14 * W := by rw [pairBitEnc_length]; dsimp only [q]; omega
  have hSingL : (listBitEnc natEnc [v]).length ≤ 16 * W := by simp [listBitEnc_length]; omega
  have hNilL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 16 * W := by simp [listBitEnc]
  have hOutL : (listBitEnc natEnc (hpMultStepFn ctx k)).length ≤ 16 * W := by
    unfold hpMultStepFn; dsimp only [ctx]
    split_ifs
    · exact hSingL
    · exact hNilL
  have hadd1_t : tmNatAdd.timeOf (k, k) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (k, k); dsimp only at h; omega
  have hadd1_s : tmNatAdd.spaceOf (k, k) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (k, k); dsimp only at h; omega
  have hadd2_t : tmNatAdd.timeOf (k + k, 1) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (k + k, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd2_s : tmNatAdd.spaceOf (k + k, 1) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (k + k, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hmul1 := tmNatMul_bounds_simple M m m (3 * W) (by omega) hmL hmL
  have hmo1 : mulTimeBound M (2 * (3 * W)) ≤ Tm := mulTimeBound_mono M (by omega)
  have hmo1s : mulTimeBound M (2 * (3 * W)) * maxPushCount M.tm ≤ Sm := Nat.mul_le_mul_right _ hmo1
  have hmul1_t : (tmNatMul M).timeOf (m, m) ≤ 600 * (Tm + W) := by omega
  have hmul1_s : (tmNatMul M).spaceOf (m, m) ≤ 600 * (Sm + W) := by omega
  -- Wait: use tight `m2` length `≤ 2 * W`? No, we only need `4 * W` if we notice `k ≤ √n / 2`!
  -- Actually `k` has `(natEnc k).length ≤ W`, so `m = 2k + 1` has `(natEnc m).length ≤ W + 1 ≤ 2 * W`!
  -- Let's use `2 * W` for `m` and `4 * W` for `m2` so `2 * (4 * W) = 8 * W`!!
  have hmL2 : (natEnc m).length ≤ 2 * W := by
    have h1 : m ≤ 4 * k + 1 := by dsimp only [m]; omega
    have h2 : (natEnc (k + k)).length ≤ (natEnc k).length + 1 := by
      have := natEnc_length_add_le k k; omega
    dsimp only [m]
    by_cases hk0 : k = 0
    · subst hk0; simp [natEnc_length_one]; omega
    · have hlt : k < 2 ^ k.size := Nat.lt_size_self k
      have hsz : k.size ≤ W := by rw [← natEnc_length]; exact hk
      have hmlt : k + k + 1 < 2 ^ (k.size + 1) := by rw [pow_succ']; omega
      have hmsz : (k + k + 1).size ≤ k.size + 1 := Nat.size_le.mpr hmlt
      rw [natEnc_length]; omega
  have hm2L2 : (natEnc m2).length ≤ 4 * W := by dsimp only [m2]; have := natEnc_len_sq_le m; omega
  have hmul2' := tmNatMul_bounds_simple M m2 pk (4 * W) (by omega) hm2L2 (by omega)
  have h8eq : 2 * (4 * W) = 8 * W := by ring
  rw [h8eq] at hmul2'
  have hmul2_t' : (tmNatMul M).timeOf (m2, pk) ≤ 800 * (Tm + W) := by dsimp only [Tm]; omega
  have hmul2_s' : (tmNatMul M).spaceOf (m2, pk) ≤ 800 * (Sm + W) := by dsimp only [Sm, Tm]; omega
  have hlt_t : tmNatLt.timeOf (v, n) ≤ 200 * W := by have h := tmNatLt_timeOf_le (v, n); dsimp only at h; omega
  have hlt_s : tmNatLt.spaceOf (v, n) ≤ 200 * W := by have h := tmNatLt_spaceOf_le (v, n); dsimp only at h; omega
  have hsg := hCs v trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton natEnc).timeOf v ≤ 8 * (C0 * W) := by
    have h1 : Cs * ((natEnc v).length + 1) ≤ C0 * (8 * W) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (8 * W) = 8 * (C0 * W) := by ring
    exact le_trans hsg.1 (h2 ▸ h1)
  have hsg_s : (tmListSingleton natEnc).spaceOf v ≤ 8 * (C0 * W) := by
    have h1 : Cs * ((natEnc v).length + 1) ≤ C0 * (8 * W) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (8 * W) = 8 * (C0 * W) := by ring
    exact le_trans hsg.2.1 (h2 ▸ h1)
  let eIn := pairBitEnc nat2Enc natEnc
  let mCtx := TM2Spec.fst nat2Enc natEnc
  let mK := TM2Spec.snd nat2Enc natEnc
  let mN := TM2Spec.comp mCtx (TM2Spec.fst natEnc natEnc)
  let mPk := TM2Spec.comp mCtx (TM2Spec.snd natEnc natEnc)
  let m2K := TM2Spec.comp (TM2Spec.pair mK mK) tmNatAdd
  let mM := TM2Spec.comp (TM2Spec.pair m2K (TM2Spec.const eIn natEnc 1)) tmNatAdd
  let mM2 := TM2Spec.comp (TM2Spec.pair mM mM) (tmNatMul M)
  let mV := TM2Spec.comp (TM2Spec.pair mM2 mPk) (tmNatMul M)
  let mLt := TM2Spec.comp (TM2Spec.pair mV mN) tmNatLt
  let mThen := TM2Spec.comp mV (tmListSingleton natEnc)
  let mElse := TM2Spec.const eIn (listBitEnc natEnc) []
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts nat2Enc natEnc q hctxL hk
  have ⟨hK_t, hK_s⟩ := tm_snd_ts nat2Enc natEnc q hctxL hk
  have ⟨hNf_t, hNf_s⟩ := tm_fst_ts natEnc natEnc ctx hn hpk
  have ⟨hPkf_t, hPkf_s⟩ := tm_snd_ts natEnc natEnc ctx hn hpk
  have ⟨hN_t, hN_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCx_t hCx_s hNf_t hNf_s hInL hctxL hn
  have ⟨hPk_t, hPk_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCx_t hCx_s hPkf_t hPkf_s hInL hctxL hpk
  have ⟨h2Kp_t, h2Kp_s, h2Kp_o⟩ := tm_pair_ts mK mK q hK_t hK_s hK_t hK_s hInL hk hk
  have ⟨h2K_t, h2K_s⟩ := tm_comp_ts _ tmNatAdd q h2Kp_t h2Kp_s hadd1_t hadd1_s hInL h2Kp_o h2kL
  have ⟨h1c_t, h1c_s⟩ := tm_const_ts eIn natEnc 1 q hInL h1L
  have ⟨hMp_t, hMp_s, hMp_o⟩ := tm_pair_ts m2K _ q h2K_t h2K_s h1c_t h1c_s hInL h2kL h1L
  have ⟨hM_t, hM_s⟩ := tm_comp_ts _ tmNatAdd q hMp_t hMp_s hadd2_t hadd2_s hInL hMp_o hmL2
  have ⟨hM2p_t, hM2p_s, hM2p_o⟩ := tm_pair_ts mM mM q hM_t hM_s hM_t hM_s hInL hmL2 hmL2
  have ⟨hM2_t, hM2_s⟩ := tm_comp_ts _ (tmNatMul M) q hM2p_t hM2p_s hmul1_t hmul1_s hInL hM2p_o hm2L2
  have ⟨hVp_t, hVp_s, hVp_o⟩ := tm_pair_ts mM2 mPk q hM2_t hM2_s hPk_t hPk_s hInL hm2L2 hpk
  have ⟨hV_t, hV_s⟩ := tm_comp_ts _ (tmNatMul M) q hVp_t hVp_s hmul2_t' hmul2_s' hInL hVp_o hvL
  have ⟨hLtp_t, hLtp_s, hLtp_o⟩ := tm_pair_ts mV mN q hV_t hV_s hN_t hN_s hInL hvL hn
  have hbL : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have ⟨hLt_t, hLt_s⟩ := tm_comp_ts _ tmNatLt q hLtp_t hLtp_s hlt_t hlt_s hInL hLtp_o (hbL _)
  have ⟨hTh_t, hTh_s⟩ := tm_comp_ts mV (tmListSingleton natEnc) q hV_t hV_s hsg_t hsg_s hInL hvL hSingL
  have ⟨hEl_t, hEl_s⟩ := tm_const_ts eIn (listBitEnc natEnc) [] q hInL hNilL
  have ⟨hCd_t0, hCd_s0, hCd_o⟩ := tm_cond_ts3 mLt mThen mElse q hLt_t hLt_s hTh_t hTh_s hEl_t hEl_s hInL hSingL hNilL
  have hCd_t : (TM2Spec.cond mLt mThen mElse).timeOf q ≤ 10 ^ 7 * (C0 * (Tm + W)) := by
    linarith only [hCd_t0, hW_C0T, hTm_C0T, hC0W_T, hW]
  have hCd_s : (TM2Spec.cond mLt mThen mElse).spaceOf q ≤ 10 ^ 7 * (C0 * (Sm + W)) := by
    linarith only [hCd_s0, hW_C0S, hSm_C0S, hC0W_S, hW]
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx (TM2Spec.cond mLt mThen mElse) q hCx_t hCx_s hCd_t hCd_s hInL hctxL hCd_o
  have hmT : 10 ^ 8 * C0 * (Tm + W) = 10 ^ 8 * (C0 * (Tm + W)) := by ring
  have hmS : 10 ^ 8 * C0 * (Sm + W) = 10 ^ 8 * (C0 * (Sm + W)) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : (tmHpMultStep M).timeOf q = (TM2Spec.pair mCtx (TM2Spec.cond mLt mThen mElse)).timeOf q :=
      congrArg (fun X => X.timeOf q) (rfl : tmHpMultStepCore M = TM2Spec.pair mCtx (TM2Spec.cond mLt mThen mElse))
    rw [heq]; change _ ≤ 10 ^ 8 * C0 * (Tm + W); linarith only [hAll_t, hW_C0T, hTm_C0T, hC0W_T, hW, hmT]
  · have heq : (tmHpMultStep M).spaceOf q = (TM2Spec.pair mCtx (TM2Spec.cond mLt mThen mElse)).spaceOf q :=
      congrArg (fun X => X.spaceOf q) (rfl : tmHpMultStepCore M = TM2Spec.pair mCtx (TM2Spec.cond mLt mThen mElse))
    rw [heq]; change _ ≤ 10 ^ 8 * C0 * (Sm + W); linarith only [hAll_s, hW_C0S, hSm_C0S, hC0W_S, hW, hmS]

attribute [irreducible] tmHpMultStep

private noncomputable def tmHpOddMultsForPkCore
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let mN := TM2Spec.fst natEnc natEnc
  let mPk := TM2Spec.snd natEnc natEnc
  let m1 := TM2Spec.const nat2Enc natEnc 1
  let mGe1 := TM2Spec.comp (TM2Spec.pair m1 mPk) tmNatLe
  let mLtN := TM2Spec.comp (TM2Spec.pair mPk mN) tmNatLt
  let mCnt := TM2Spec.comp (TM2Spec.pair
    (TM2Spec.comp (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mN mPk) tmNatDiv) tmNatISqrt) tmNatShiftR1) m1) tmNatAdd
  let mRng := TM2Spec.comp mCnt tmRange
  let mScan := TM2Spec.comp (TM2Spec.pair (TM2Spec.id nat2Enc) mRng)
    (tmListScanMap nat2Enc natEnc (listBitEnc natEnc) _ (tmHpMultStep M))
  let mThen := TM2Spec.comp mScan (tmListFlatten natEnc)
  let mNil := TM2Spec.const nat2Enc (listBitEnc natEnc) []
  TM2Spec.cond mGe1 (TM2Spec.cond mLtN mThen mNil) mNil

/-- `TM2Spec` computing `hpOddMultsForPk n pk` (`{m^2 * pk < n : m odd}`). -/
noncomputable def tmHpOddMultsForPk
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat2Enc (listBitEnc natEnc) (fun q : ℕ × ℕ => hpOddMultsForPk q.1 q.2) :=
  tmSpecCongr (tmHpOddMultsForPkCore M) (fun q => by
    rfl)

theorem tmHpOddMultsForPk_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (n pk W : ℕ), 1 ≤ W → (natEnc n).length ≤ W → (natEnc pk).length ≤ W →
      let cnt := Nat.sqrt (n / pk) / 2 + 1
      (tmHpOddMultsForPk M).timeOf (n, pk) ≤ C * (cnt * (mulTimeBound M (8 * W) + W) + W ^ 2) ∧
      (tmHpOddMultsForPk M).spaceOf (n, pk) ≤ C * (cnt * W + mulTimeBound M (8 * W) * maxPushCount M.tm) ∧
      (listBitEnc natEnc (hpOddMultsForPk n pk)).length ≤ 4 * (cnt * W) := by
  obtain ⟨Cst, hCst⟩ := tmHpMultStep_bounds M
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  set C0 := Cst + Cdiv + Crng + Cfl + 1
  refine ⟨10 ^ 14 * C0, fun n pk W hW hn hpk => ?_⟩
  set cnt := Nat.sqrt (n / pk) / 2 + 1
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
  have hCst_C : Cst ≤ C0 := by dsimp only [C0]; omega
  have hCdiv_C : Cdiv ≤ C0 := by dsimp only [C0]; omega
  have hCrng_C : Crng ≤ C0 := by dsimp only [C0]; omega
  have hCfl_C : Cfl ≤ C0 := by dsimp only [C0]; omega
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have hInL : (nat2Enc (n, pk)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hdivL : (natEnc (n / pk)).length ≤ W := le_trans (natEnc_length_div_le n pk) hn
  have hsqL : (natEnc (Nat.sqrt (n / pk))).length ≤ W := le_trans (natEnc_len_sqrt_le _) hdivL
  have hhfL : (natEnc (Nat.sqrt (n / pk) / 2)).length ≤ W := le_trans (natEnc_length_div_le _ 2) hsqL
  have hcntL : (natEnc cnt).length ≤ 2 * W := by
    dsimp only [cnt]; have := natEnc_length_add_le (Nat.sqrt (n / pk) / 2) 1; rw [natEnc_length_one] at this; omega
  have hStep : ∀ k ∈ List.range cnt,
      (natEnc k).length ≤ W ∧
      (tmHpMultStep M).timeOf ((n, pk), k) ≤ Cst * (Tm + W) ∧
      (tmHpMultStep M).spaceOf ((n, pk), k) ≤ Cst * (Sm + W) ∧
      (listBitEnc natEnc (hpMultStepFn (n, pk) k)).length ≤ 16 * W := by
    intro k hk
    have hk_le : k ≤ Nat.sqrt (n / pk) / 2 := by have := List.mem_range.mp hk; dsimp only [cnt] at this; omega
    have hkL : (natEnc k).length ≤ W := le_trans (natEnc_length_mono hk_le) hhfL
    have h := hCst n pk k W hW hn hpk hkL
    exact ⟨hkL, h.1, h.2.1, h.2.2⟩
  have hRng := hCrng cnt trivial; dsimp only at hRng
  have hRngSz : (cnt + 1) * ((natEnc cnt).length + 1) ≤ 6 * (cnt * W) := by
    have h1 := Nat.mul_le_mul (by omega : cnt + 1 ≤ 2 * cnt) (by omega : (natEnc cnt).length + 1 ≤ 3 * W)
    have h2 : (2 * cnt) * (3 * W) = 6 * (cnt * W) := by ring
    omega
  have hRng_t : tmRange.timeOf cnt ≤ 6 * (C0 * BT) := by
    have h1 : Crng * (6 * (cnt * W)) ≤ C0 * (6 * BT) := Nat.mul_le_mul hCrng_C (by linarith only [hcntW_BT])
    have h2 : C0 * (6 * BT) = 6 * (C0 * BT) := by ring
    exact le_trans hRng.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRng_s : tmRange.spaceOf cnt ≤ 6 * (C0 * BS) := by
    have h1 : Crng * (6 * (cnt * W)) ≤ C0 * (6 * BS) := Nat.mul_le_mul hCrng_C (by linarith only [hcntW_BS])
    have h2 : C0 * (6 * BS) = 6 * (C0 * BS) := by ring
    exact le_trans hRng.2.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRngL : (listBitEnc natEnc (List.range cnt)).length ≤ 4 * (cnt * W) := by
    have h1 := listBitEnc_natEnc_length_le hW (fun k hk => (hStep k hk).1)
    rw [List.length_range] at h1; exact h1
  have hSM := tmListScanMap_const_bounds (tmHpMultStep M) (n, pk) (List.range cnt)
    (5 * W) W (Cst * (Tm + W)) (Cst * (Sm + W)) (16 * W) hInL hStep
  dsimp only at hSM
  set rows := listScanMap (fun q : (ℕ × ℕ) × ℕ => (q.1, hpMultStepFn q.1 q.2)) (n, pk) (List.range cnt)
  have hRowsL : (listBitEnc (listBitEnc natEnc) rows).length ≤ 34 * (cnt * W) := by
    have h1 := hSM.2.2.2; rw [List.length_range] at h1
    have h2 : cnt * (2 * (16 * W) + 2) ≤ cnt * (34 * W) := Nat.mul_le_mul_left cnt (by omega)
    have h3 : cnt * (34 * W) = 34 * (cnt * W) := by ring
    omega
  have hThenOutL : (listBitEnc natEnc rows.flatten).length ≤ 4 * (cnt * W) := by
    have hlen : rows.flatten.length ≤ cnt := by
      have h1 : rows = (List.range cnt).map (hpMultStepFn (n, pk)) := hSM.2.2.1
      rw [h1]
      have haux : ∀ (ls : List ℕ), (ls.map (hpMultStepFn (n, pk))).flatten.length ≤ ls.length := by
        intro ls; induction ls with
        | nil => simp
        | cons k r ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
          have : (hpMultStepFn (n, pk) k).length ≤ 1 := by unfold hpMultStepFn; dsimp only; split_ifs <;> simp
          omega
      exact le_trans (haux _) (by rw [List.length_range])
    have hmem : ∀ x ∈ rows.flatten, (natEnc x).length ≤ W := by
      intro x hx
      have h1 : rows = (List.range cnt).map (hpMultStepFn (n, pk)) := hSM.2.2.1
      rw [h1, List.mem_flatten] at hx; rcases hx with ⟨l, hl, hxl⟩
      rcases List.mem_map.mp hl with ⟨k, _, rfl⟩
      unfold hpMultStepFn at hxl; dsimp only at hxl
      split_ifs at hxl with hlt <;> simp at hxl
      subst hxl; exact le_trans (natEnc_length_mono (le_of_lt (of_decide_eq_true hlt))) hn
    have h1 := listBitEnc_natEnc_length_le hW hmem
    have h2 : rows.flatten.length * W ≤ cnt * W := Nat.mul_le_mul_right W hlen
    omega
  have hNilOutL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 4 * (cnt * W) := by simp [listBitEnc]
  have hOutL : (listBitEnc natEnc (hpOddMultsForPk n pk)).length ≤ 4 * (cnt * W) := by
    unfold hpOddMultsForPk; split_ifs <;> [exact hThenOutL; exact hNilOutL; exact hNilOutL]
  have hSM_t : (tmListScanMap nat2Enc natEnc (listBitEnc natEnc) _ (tmHpMultStep M)).timeOf ((n, pk), List.range cnt) ≤
      3000 * (C0 * BT) := by
    have h1 := hSM.1; rw [List.length_range] at h1
    have h2 : cnt * (2 * (Cst * (Tm + W)) + 24 * (5 * W) + 10 * W + 8 * (16 * W) + 60) ≤
        400 * (C0 * (cnt * (Tm + W))) := by
      have ha : 2 * (Cst * (Tm + W)) + 24 * (5 * W) + 10 * W + 8 * (16 * W) + 60 ≤ 400 * (C0 * (Tm + W)) := by
        have h_cst : Cst * (Tm + W) ≤ C0 * (Tm + W) := Nat.mul_le_mul_right _ hCst_C
        have h_w : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ hC1)
        linarith only [h_cst, h_w, hW]
      have hb := Nat.mul_le_mul_left cnt ha
      have hc : cnt * (400 * (C0 * (Tm + W))) = 400 * (C0 * (cnt * (Tm + W))) := by ring
      omega
    have h3 : C0 * (cnt * (Tm + W)) ≤ C0 * BT := Nat.mul_le_mul_left C0 (by dsimp only [BT]; omega)
    linarith only [h1, h2, h3, hRngL, hRowsL, hW_BT, hcntW_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap nat2Enc natEnc (listBitEnc natEnc) _ (tmHpMultStep M)).spaceOf ((n, pk), List.range cnt) ≤
      600 * (C0 * BS) := by
    have h2 : Cst * (Sm + W) ≤ 2 * (C0 * BS) := by
      have ha : Cst * (Sm + W) ≤ C0 * (2 * BS) := Nat.mul_le_mul hCst_C (by linarith only [hSm_BS, hW_BS])
      have hb : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
      omega
    linarith only [hSM.2.1, h2, hRngL, hRowsL, hW_BS, hcntW_BS, hBS_C, h1_BS]
  have hFl := hCfl rows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf rows ≤ 35 * (C0 * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (35 * BT) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hcntW_BT, h1_BT])
    have h2 : C0 * (35 * BT) = 35 * (C0 * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf rows ≤ 35 * (C0 * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (35 * BS) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hcntW_BS, h1_BS])
    have h2 : C0 * (35 * BS) = 35 * (C0 * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have hdiv := hCdiv (n, pk) trivial; dsimp only at hdiv
  have hdiv_t : tmNatDiv.timeOf (n, pk) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc n).length + (natEnc pk).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 : Cdiv * (9 * W ^ 2) ≤ C0 * (9 * BT) := Nat.mul_le_mul hCdiv_C (by linarith only [hW2_BT])
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv.1 (le_trans (Nat.mul_le_mul_left Cdiv (h2 ▸ h1)) (h4 ▸ h3))
  have hdiv_s : tmNatDiv.spaceOf (n, pk) ≤ 3 * (C0 * BS) := by
    have h1 : (natEnc n).length + (natEnc pk).length + 1 ≤ 3 * BS := by linarith only [hn, hpk, hW_BS, hW]
    have h2 : Cdiv * (3 * BS) ≤ C0 * (3 * BS) := Nat.mul_le_mul_right _ hCdiv_C
    have h3 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv.2.1 (le_trans (Nat.mul_le_mul_left Cdiv h1) (h3 ▸ h2))
  have hsq_t : tmNatISqrt.timeOf (n / pk) ≤ 10 ^ 9 * W ^ 2 := by
    have h := tmNatISqrt_timeOf_le (n / pk)
    have h1 : ((natEnc (n / pk)).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    nlinarith only [h, h1, h2, hW_sq, hW]
  have hsq_s : tmNatISqrt.spaceOf (n / pk) ≤ 40000 * W := by have := tmNatISqrt_spaceOf_le (n / pk); omega
  have hsh_t : tmNatShiftR1.timeOf (Nat.sqrt (n / pk)) ≤ 20 * W := by have := tmNatShiftR1_timeOf_le (Nat.sqrt (n / pk)); omega
  have hsh_s : tmNatShiftR1.spaceOf (Nat.sqrt (n / pk)) ≤ 20 * W := by have := tmNatShiftR1_spaceOf_le (Nat.sqrt (n / pk)); omega
  have hadd_t : tmNatAdd.timeOf (Nat.sqrt (n / pk) / 2, 1) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (Nat.sqrt (n / pk) / 2, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd_s : tmNatAdd.spaceOf (Nat.sqrt (n / pk) / 2, 1) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (Nat.sqrt (n / pk) / 2, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hle1_t : tmNatLe.timeOf (1, pk) ≤ 60 * W := by have h := tmNatLe_timeOf_le (1, pk); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hle1_s : tmNatLe.spaceOf (1, pk) ≤ 60 * W := by have h := tmNatLe_spaceOf_le (1, pk); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hltN_t : tmNatLt.timeOf (pk, n) ≤ 60 * W := by have h := tmNatLt_timeOf_le (pk, n); dsimp only at h; omega
  have hltN_s : tmNatLt.spaceOf (pk, n) ≤ 60 * W := by have h := tmNatLt_spaceOf_le (pk, n); dsimp only at h; omega
  let mN := TM2Spec.fst natEnc natEnc
  let mPk := TM2Spec.snd natEnc natEnc
  let m1 := TM2Spec.const nat2Enc natEnc 1
  let mGe1 := TM2Spec.comp (TM2Spec.pair m1 mPk) tmNatLe
  let mLtN := TM2Spec.comp (TM2Spec.pair mPk mN) tmNatLt
  let mCnt := TM2Spec.comp (TM2Spec.pair
    (TM2Spec.comp (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mN mPk) tmNatDiv) tmNatISqrt) tmNatShiftR1) m1) tmNatAdd
  let mRng := TM2Spec.comp mCnt tmRange
  let mScan := TM2Spec.comp (TM2Spec.pair (TM2Spec.id nat2Enc) mRng)
    (tmListScanMap nat2Enc natEnc (listBitEnc natEnc) _ (tmHpMultStep M))
  let mThen := TM2Spec.comp mScan (tmListFlatten natEnc)
  let mNil := TM2Spec.const nat2Enc (listBitEnc natEnc) []
  have ⟨hN_t, hN_s⟩ := tm_fst_ts natEnc natEnc (n, pk) hn hpk
  have ⟨hPk_t, hPk_s⟩ := tm_snd_ts natEnc natEnc (n, pk) hn hpk
  have ⟨h1c_t, h1c_s⟩ := tm_const_ts nat2Enc natEnc 1 (n, pk) hInL h1L
  have hbL : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have ⟨hG1p_t, hG1p_s, hG1p_o⟩ := tm_pair_ts m1 mPk (n, pk) h1c_t h1c_s hPk_t hPk_s hInL h1L hpk
  have ⟨hGe1_t, hGe1_s⟩ := tm_comp_ts _ tmNatLe (n, pk) hG1p_t hG1p_s hle1_t hle1_s hInL hG1p_o (hbL _)
  have ⟨hLNp_t, hLNp_s, hLNp_o⟩ := tm_pair_ts mPk mN (n, pk) hPk_t hPk_s hN_t hN_s hInL hpk hn
  have ⟨hLtN_t, hLtN_s⟩ := tm_comp_ts _ tmNatLt (n, pk) hLNp_t hLNp_s hltN_t hltN_s hInL hLNp_o (hbL _)
  have ⟨hDp_t, hDp_s, hDp_o⟩ := tm_pair_ts mN mPk (n, pk) hN_t hN_s hPk_t hPk_s hInL hn hpk
  have ⟨hDv_t, hDv_s⟩ := tm_comp_ts _ tmNatDiv (n, pk) hDp_t hDp_s hdiv_t hdiv_s hInL hDp_o hdivL
  have ⟨hSq_t, hSq_s⟩ := tm_comp_ts _ tmNatISqrt (n, pk) hDv_t hDv_s hsq_t hsq_s hInL hdivL hsqL
  have ⟨hSh_t, hSh_s⟩ := tm_comp_ts _ tmNatShiftR1 (n, pk) hSq_t hSq_s hsh_t hsh_s hInL hsqL hhfL
  have ⟨hCp_t, hCp_s, hCp_o⟩ := tm_pair_ts _ m1 (n, pk) hSh_t hSh_s h1c_t h1c_s hInL hhfL h1L
  have ⟨hCnt_t, hCnt_s⟩ := tm_comp_ts _ tmNatAdd (n, pk) hCp_t hCp_s hadd_t hadd_s hInL hCp_o hcntL
  have ⟨hRg_t, hRg_s⟩ := tm_comp_ts mCnt tmRange (n, pk) hCnt_t hCnt_s hRng_t hRng_s hInL hcntL hRngL
  have ⟨hId_t, hId_s⟩ := tm_id_ts nat2Enc (n, pk) hInL
  have ⟨hScP_t, hScP_s, hScP_o⟩ := tm_pair_ts (TM2Spec.id nat2Enc) mRng (n, pk) hId_t hId_s hRg_t hRg_s hInL hInL hRngL
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ (tmHpMultStep M)) (n, pk) hScP_t hScP_s hSM_t hSM_s hInL hScP_o hRowsL
  have ⟨hTh_t0, hTh_s0⟩ := tm_comp_ts mScan (tmListFlatten natEnc) (n, pk) hSc_t hSc_s hFl_t hFl_s hInL hRowsL hThenOutL
  have hTh_t : mThen.timeOf (n, pk) ≤ 10 ^ 12 * (C0 * BT) := by dsimp only [mThen]; linarith only [hTh_t0, hW_BT, hW2_BT, hcntW_BT, hBT_C, h1_BT]
  have hTh_s : mThen.spaceOf (n, pk) ≤ 10 ^ 12 * (C0 * BS) := by dsimp only [mThen]; linarith only [hTh_s0, hW_BS, hcntW_BS, hBS_C, h1_BS]
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts nat2Enc (listBitEnc natEnc) [] (n, pk) hInL hNilOutL
  have ⟨hC1_t, hC1_s, hC1_o⟩ := tm_cond_ts3 mLtN mThen mNil (n, pk) hLtN_t hLtN_s hTh_t hTh_s hNil_t hNil_s hInL hThenOutL hNilOutL
  have ⟨hAll_t, hAll_s, _⟩ := tm_cond_ts3 mGe1 (TM2Spec.cond mLtN mThen mNil) mNil (n, pk) hGe1_t hGe1_s hC1_t hC1_s hNil_t hNil_s hInL hC1_o hNilOutL
  have hmT : 10 ^ 14 * C0 * BT = 10 ^ 14 * (C0 * BT) := by ring
  have hmS : 10 ^ 14 * C0 * BS = 10 ^ 14 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : (tmHpOddMultsForPk M).timeOf (n, pk) = (TM2Spec.cond mGe1 (TM2Spec.cond mLtN mThen mNil) mNil).timeOf (n, pk) :=
      congrArg (fun X => X.timeOf (n, pk)) (rfl : tmHpOddMultsForPkCore M = TM2Spec.cond mGe1 (TM2Spec.cond mLtN mThen mNil) mNil)
    rw [heq]; change _ ≤ 10 ^ 14 * C0 * BT; linarith only [hAll_t, hW_BT, hW2_BT, hcntW_BT, hBT_C, h1_BT, hmT]
  · have heq : (tmHpOddMultsForPk M).spaceOf (n, pk) = (TM2Spec.cond mGe1 (TM2Spec.cond mLtN mThen mNil) mNil).spaceOf (n, pk) :=
      congrArg (fun X => X.spaceOf (n, pk)) (rfl : tmHpOddMultsForPkCore M = TM2Spec.cond mGe1 (TM2Spec.cond mLtN mThen mNil) mNil)
    rw [heq]; change _ ≤ 10 ^ 14 * C0 * BS; linarith only [hAll_s, hW_BS, hcntW_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmHpOddMultsForPk

/-! ### Top-Level Higher-Power Triples Machines -/

private noncomputable def tmHpPowScanStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat2Enc (pairBitEnc natEnc (listBitEnc natEnc)) (fun q => (q.1, hpPowersForPrime q.1 q.2)) :=
  TM2Spec.pair (TM2Spec.fst natEnc natEnc) (tmHpPowersForPrime M)

private noncomputable def tmHpMultScanStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat2Enc (pairBitEnc natEnc (listBitEnc natEnc)) (fun q => (q.1, hpOddMultsForPk q.1 q.2)) :=
  TM2Spec.pair (TM2Spec.fst natEnc natEnc) (tmHpOddMultsForPk M)

private noncomputable def tmGenHigherPowerTriplesFromPrimesCore
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let mN := TM2Spec.fst natEnc (listBitEnc natEnc)
  let mScan1 := tmListScanMap natEnc natEnc (listBitEnc natEnc) _ (tmHpPowScanStep M)
  let mPks := TM2Spec.comp mScan1 (tmListFlatten natEnc)
  let mScan2 := TM2Spec.comp (TM2Spec.pair mN mPks)
    (tmListScanMap natEnc natEnc (listBitEnc natEnc) _ (tmHpMultScanStep M))
  let mRaw := TM2Spec.comp mScan2 (tmListFlatten natEnc)
  TM2Spec.comp mRaw tmMergeSortNat

/-- **`tmGenHigherPowerTriplesFromPrimes M`:** Given `(n, primes)`, generates and merge-sorts
all higher-power triples `m^2 * p^ν < n` (`m` odd, `p ∈ primes` with `p ≥ 3`, `ν ≥ 2`). -/
noncomputable def tmGenHigherPowerTriplesFromPrimes
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc natEnc (listBitEnc natEnc)) (listBitEnc natEnc)
      (fun q => genHigherPowerTriplesFromPrimes q.1 q.2) :=
  tmSpecCongr (tmGenHigherPowerTriplesFromPrimesCore M) (fun q => by
    dsimp only [Function.comp_apply, genHigherPowerTriplesFromPrimes, genHigherPowerTriplesRaw]
    rw [listScanMap_constState_eq, listScanMap_constState_eq])

/-- **Complexity Bounds for `tmGenHigherPowerTriplesFromPrimes M`:** -/
theorem tmGenHigherPowerTriplesFromPrimes_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (n W : ℕ) (primes : List ℕ), 1 ≤ W →
      (natEnc n).length ≤ W → (∀ p ∈ primes, (natEnc p).length ≤ W) →
      let T := (genHigherPowerTriplesFromPrimes n primes).length
      (tmGenHigherPowerTriplesFromPrimes M).timeOf (n, primes) ≤
        C * ((primes.length * W + T + 1) * (mulTimeBound M (8 * W) + W ^ 2) +
          T * W * (Nat.log 2 (T + 1) + 2)) ∧
      (tmGenHigherPowerTriplesFromPrimes M).spaceOf (n, primes) ≤
        C * ((primes.length + T + 1) * W + W ^ 2 + mulTimeBound M (8 * W) * maxPushCount M.tm) ∧
      (listBitEnc natEnc (genHigherPowerTriplesFromPrimes n primes)).length ≤ 4 * (T * W) := by
  obtain ⟨Cp, hCp⟩ := tmHpPowersForPrime_bounds M
  obtain ⟨Cm, hCm⟩ := tmHpOddMultsForPk_bounds M
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  set C0 := Cp + Cm + Cfl + 1
  refine ⟨10 ^ 8 * C0, fun n W primes hW hn hpr => ?_⟩
  set raw := genHigherPowerTriplesRaw n primes
  set out := genHigherPowerTriplesFromPrimes n primes
  set T := out.length
  have hraw_len : raw.length = T := ((mergeSortNat_perm raw).length_eq).symm
  set pks := (primes.map (hpPowersForPrime n)).flatten
  have hpks_len : pks.length ≤ T := by
    have := hpPks_length_le_triples n primes; dsimp only [pks, raw] at this hraw_len ⊢; omega
  set Tm := mulTimeBound M (8 * W); set Sm := Tm * maxPushCount M.tm
  set BT := (primes.length * W + T + 1) * (Tm + W ^ 2) + T * W * (Nat.log 2 (T + 1) + 2)
  set BS := (primes.length + T + 1) * W + W ^ 2 + Sm
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_BT : W ^ 2 ≤ BT := le_trans (Nat.le_add_left (W ^ 2) Tm)
    (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ primes.length * W + T + 1)) (by dsimp only [BT]; omega))
  have hW_BT : W ≤ BT := le_trans hW_sq hW2_BT
  have hW2_BS : W ^ 2 ≤ BS := by dsimp only [BS]; omega
  have hW_BS : W ≤ BS := le_trans hW_sq hW2_BS
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hCp_C : Cp ≤ C0 := by dsimp only [C0]; omega
  have hCm_C : Cm ≤ C0 := by dsimp only [C0]; omega
  have hCfl_C : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hPrW_BS : primes.length * W ≤ BS := by
    have : primes.length * W ≤ (primes.length + T + 1) * W := Nat.mul_le_mul_right W (by omega)
    dsimp only [BS]; omega
  have hTW_BS : T * W ≤ BS := by
    have : T * W ≤ (primes.length + T + 1) * W := Nat.mul_le_mul_right W (by omega)
    dsimp only [BS]; omega
  have hPrW2_BT : primes.length * W ^ 2 ≤ BT := by
    have h1 : primes.length * W ^ 2 = (primes.length * W) * W := by ring
    have h2 : (primes.length * W) * W ≤ (primes.length * W + T + 1) * (Tm + W ^ 2) :=
      Nat.mul_le_mul (by omega) (le_trans hW_sq (Nat.le_add_left _ _))
    dsimp only [BT]; omega
  have hPrW_BT : primes.length * W ≤ BT :=
    le_trans (Nat.mul_le_mul_left primes.length hW_sq) hPrW2_BT
  have hTW_BT : T * W ≤ BT := by
    have h1 : T * W ≤ (primes.length * W + T + 1) * (Tm + W ^ 2) :=
      Nat.mul_le_mul (by omega) (le_trans hW_sq (Nat.le_add_left _ _))
    dsimp only [BT]; omega
  have hPrL : (listBitEnc natEnc primes).length ≤ 4 * (primes.length * W) :=
    listBitEnc_natEnc_length_le hW hpr
  have hInL : (pairBitEnc natEnc (listBitEnc natEnc) (n, primes)).length ≤ 4 * (primes.length * W) + 4 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  -- Stage A: `tmListScanMap` with `tmHpPowScanStep M` over `primes`
  have hStep1 : ∀ p ∈ primes,
      (natEnc p).length ≤ W ∧
      (tmHpPowScanStep M).timeOf (n, p) ≤ 400 * (C0 * (W * (Tm + W))) ∧
      (tmHpPowScanStep M).spaceOf (n, p) ≤ 400 * (C0 * (W ^ 2 + Sm)) ∧
      (listBitEnc natEnc (hpPowersForPrime n p)).length ≤ 4 * W ^ 2 := by
    intro p hp
    have hpL := hpr p hp
    have h := hCp n p W hW hn hpL
    have hmo : mulTimeBound M (2 * W) ≤ Tm := mulTimeBound_mono M (by omega)
    have hmos : mulTimeBound M (2 * W) * maxPushCount M.tm ≤ Sm := Nat.mul_le_mul_right _ hmo
    have hF := tm_fst_ts natEnc natEnc (n, p) hn hpL
    have hIn2 : (nat2Enc (n, p)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have ⟨hp_t, hp_s, _⟩ := tm_pair_ts (TM2Spec.fst natEnc natEnc) (tmHpPowersForPrime M) (n, p)
      hF.1 hF.2 h.1 h.2.1 hIn2 hn h.2.2
    have hW2_le : W ^ 2 ≤ W * (Tm + W) := by
      have h1 : W * W ≤ W * (Tm + W) := Nat.mul_le_mul_left W (by omega)
      have h2 : W * W = W ^ 2 := by ring
      omega
    have hW2_WTm : W ^ 2 ≤ C0 * (W * (Tm + W)) := le_trans hW2_le (Nat.le_mul_of_pos_left _ hC1)
    have hW_WTm : W ≤ C0 * (W * (Tm + W)) := le_trans hW_sq hW2_WTm
    have hCpT : Cp * (W * (mulTimeBound M (2 * W) + W)) ≤ C0 * (W * (Tm + W)) :=
      Nat.mul_le_mul hCp_C (Nat.mul_le_mul_left W (by omega))
    have hCpS : Cp * (W ^ 2 + mulTimeBound M (2 * W) * maxPushCount M.tm) ≤ C0 * (W ^ 2 + Sm) :=
      Nat.mul_le_mul hCp_C (by omega)
    have hW_W2S : W ≤ C0 * (W ^ 2 + Sm) := le_trans hW_sq (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hC1))
    have hW2_W2S : W ^ 2 ≤ C0 * (W ^ 2 + Sm) := le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hC1)
    exact ⟨hpL, by change (TM2Spec.pair _ _).timeOf (n, p) ≤ _; linarith only [hp_t, hCpT, hW_WTm, hW2_WTm, hW],
      by change (TM2Spec.pair _ _).spaceOf (n, p) ≤ _; linarith only [hp_s, hCpS, hW_W2S, hW2_W2S, hW], h.2.2⟩
  set rows1 := listScanMap (fun q : ℕ × ℕ => (q.1, hpPowersForPrime q.1 q.2)) n primes
  have hrows1_eq : rows1 = primes.map (hpPowersForPrime n) := listScanMap_constState_eq (g := hpPowersForPrime) n primes
  have hPks_mem : ∀ pk ∈ pks, 1 ≤ pk ∧ pk < n ∧ (natEnc pk).length ≤ W := by
    intro pk hpk; rw [List.mem_flatten] at hpk; rcases hpk with ⟨l, hl, hpkl⟩
    rcases List.mem_map.mp hl with ⟨p, _, rfl⟩
    rcases hpPowersForPrime_mem_iff.mp hpkl with ⟨hp3, ν, _, rfl, hlt⟩
    exact ⟨Nat.one_le_pow _ _ (by omega), hlt, le_trans (natEnc_length_mono (le_of_lt hlt)) hn⟩
  have hPksL : (listBitEnc natEnc pks).length ≤ 4 * (T * W) := by
    have h1 := listBitEnc_natEnc_length_le hW (fun pk hpk => (hPks_mem pk hpk).2.2)
    have h2 : pks.length * W ≤ T * W := Nat.mul_le_mul_right W hpks_len
    omega
  -- Tight encoding length of `rows1`: sum of `2 * (listBitEnc natEnc (hpPowersForPrime n p)).length + 2` ≤ `8 * T * W + 2 * primes.length`!
  have hRows1L : (listBitEnc (listBitEnc natEnc) rows1).length ≤ 8 * (T * W) + 2 * primes.length := by
    rw [hrows1_eq, listBitEnc_length, List.map_map]
    have haux : ∀ (ps : List ℕ),
        (ps.map (fun p => 2 * (listBitEnc natEnc (hpPowersForPrime n p)).length + 2)).sum ≤
          8 * ((ps.map (hpPowersForPrime n)).flatten.length * W) + 2 * ps.length := by
      intro ps; induction ps with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, List.length_cons]
        have hmem_p : ∀ pk ∈ hpPowersForPrime n p, (natEnc pk).length ≤ W := fun pk hpk => by
          rcases hpPowersForPrime_mem_iff.mp hpk with ⟨_, _, _, _, hlt⟩
          exact le_trans (natEnc_length_mono (le_of_lt hlt)) hn
        have h1 := listBitEnc_natEnc_length_le hW hmem_p
        have hdist : ((hpPowersForPrime n p).length + (rest.map (hpPowersForPrime n)).flatten.length) * W =
            (hpPowersForPrime n p).length * W + (rest.map (hpPowersForPrime n)).flatten.length * W := by ring
        omega
    have h1 := haux primes
    have h2 : pks.length * W ≤ T * W := Nat.mul_le_mul_right W hpks_len
    dsimp only [Function.comp_def, pks] at h2 ⊢; omega
  have hRows1L_BS : (listBitEnc (listBitEnc natEnc) rows1).length ≤ 10 * BS := by
    have hpr_BS : primes.length ≤ BS := le_trans (Nat.le_mul_of_pos_right _ hW) hPrW_BS
    linarith only [hRows1L, hTW_BS, hpr_BS]
  have hRows1L_BT : (listBitEnc (listBitEnc natEnc) rows1).length ≤ 10 * BT := by
    have hpr_BT : primes.length ≤ BT := le_trans (Nat.le_mul_of_pos_right _ hW) hPrW_BT
    linarith only [hRows1L, hTW_BT, hpr_BT]
  have hSM1 := tmListScanMap_const_bounds (tmHpPowScanStep M) n primes W W
    (400 * (C0 * (W * (Tm + W)))) (400 * (C0 * (W ^ 2 + Sm))) (4 * W ^ 2) hn hStep1
  dsimp only at hSM1
  have hSM1_t : (tmListScanMap natEnc natEnc (listBitEnc natEnc) _ (tmHpPowScanStep M)).timeOf (n, primes) ≤
      3000 * (C0 * BT) := by
    have h1 : primes.length * (2 * (400 * (C0 * (W * (Tm + W)))) + 24 * W + 10 * W + 8 * (4 * W ^ 2) + 60) ≤
        1000 * (C0 * (primes.length * W * (Tm + W ^ 2))) := by
      have ha : 2 * (400 * (C0 * (W * (Tm + W)))) + 24 * W + 10 * W + 8 * (4 * W ^ 2) + 60 ≤
          1000 * (C0 * (W * (Tm + W ^ 2))) := by
        have h_1 : W * (Tm + W) ≤ W * (Tm + W ^ 2) := Nat.mul_le_mul_left W (by omega)
        have h_2 : C0 * (W * (Tm + W)) ≤ C0 * (W * (Tm + W ^ 2)) := Nat.mul_le_mul_left C0 h_1
        have h_w2_le : W ^ 2 ≤ W * (Tm + W ^ 2) := by
          have h1 : W * W ≤ W * (Tm + W ^ 2) := Nat.mul_le_mul_left W (by omega)
          have h2 : W * W = W ^ 2 := by ring
          omega
        have h_w2 : W ^ 2 ≤ C0 * (W * (Tm + W ^ 2)) := le_trans h_w2_le (Nat.le_mul_of_pos_left _ hC1)
        have h_w : W ≤ C0 * (W * (Tm + W ^ 2)) := le_trans hW_sq h_w2
        linarith only [h_2, h_w2, h_w, hW]
      have hb := Nat.mul_le_mul_left primes.length ha
      have hc : primes.length * (1000 * (C0 * (W * (Tm + W ^ 2)))) = 1000 * (C0 * (primes.length * W * (Tm + W ^ 2))) := by ring
      omega
    have h2 : C0 * (primes.length * W * (Tm + W ^ 2)) ≤ C0 * BT :=
      Nat.mul_le_mul_left C0 (le_trans (Nat.mul_le_mul_right _ (by omega : primes.length * W ≤ primes.length * W + T + 1)) (by dsimp only [BT]; omega))
    linarith only [hSM1.1, h1, h2, hPrL, hRows1L_BT, hPrW_BT, hW_BT, hBT_C, h1_BT]
  have hSM1_s : (tmListScanMap natEnc natEnc (listBitEnc natEnc) _ (tmHpPowScanStep M)).spaceOf (n, primes) ≤
      3000 * (C0 * BS) := by
    have h1 : C0 * (W ^ 2 + Sm) ≤ C0 * BS := Nat.mul_le_mul_left C0 (by dsimp only [BS]; omega)
    linarith only [hSM1.2.1, h1, hPrL, hRows1L_BS, hPrW_BS, hW_BS, hW2_BS, hBS_C, h1_BS]
  have hFl1 := hCfl rows1 trivial; dsimp only at hFl1
  have hFl1_t : (tmListFlatten natEnc).timeOf rows1 ≤ 11 * (C0 * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows1).length + 1) ≤ C0 * (11 * BT) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRows1L_BT, h1_BT])
    have h2 : C0 * (11 * BT) = 11 * (C0 * BT) := by ring
    exact le_trans hFl1.1 (h2 ▸ h1)
  have hFl1_s : (tmListFlatten natEnc).spaceOf rows1 ≤ 11 * (C0 * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows1).length + 1) ≤ C0 * (11 * BS) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRows1L_BS, h1_BS])
    have h2 : C0 * (11 * BS) = 11 * (C0 * BS) := by ring
    exact le_trans hFl1.2.1 (h2 ▸ h1)
  -- Stage B: `tmListScanMap` with `tmHpMultScanStep M` over `pks` (non-uniform `cnt(pk)` summed via `hpOddMultsForPk_length_ge_sub`!)
  have hScan2 : ∀ (ls : List ℕ), (∀ pk ∈ ls, 1 ≤ pk ∧ pk < n ∧ (natEnc pk).length ≤ W) →
      listScanTime (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2))
        (fun q => 2 * (tmHpMultScanStep M).timeOf q + 6 * (natEnc q.1).length + 8 * (natEnc q.2).length +
          18 * (natEnc q.1).length + 6 * (listBitEnc natEnc (hpOddMultsForPk q.1 q.2)).length + 52) n ls ≤
        (ls.map fun pk => 1000 * C0 * (((hpOddMultsForPk n pk).length + 2) * (Tm + W ^ 2))).sum ∧
      listScanSpace (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2))
        (fun q => (tmHpMultScanStep M).spaceOf q + 4 * (natEnc q.1).length + 2 * (natEnc q.2).length +
          4 * (natEnc q.1).length + 2 * (listBitEnc natEnc (hpOddMultsForPk q.1 q.2)).length + 12) n ls ≤
        500 * (C0 * (ls.map (fun pk => (hpOddMultsForPk n pk).length)).sum * W + C0 * (W + Sm)) ∧
      (listBitEnc (listBitEnc natEnc) (listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n ls)).length ≤
        (ls.map fun pk => 8 * ((hpOddMultsForPk n pk).length + 2) * W + 2).sum := by
    intro ls; induction ls with
    | nil => intro _; simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
    | cons pk rest ih =>
      intro hls
      have hpk := hls pk List.mem_cons_self
      have hrec := ih (fun x hx => hls x (List.mem_cons_of_mem pk hx))
      have hm := hCm n pk W hW hn hpk.2.2; dsimp only at hm
      set cnt := Nat.sqrt (n / pk) / 2 + 1
      change (tmHpOddMultsForPk M).timeOf (n, pk) ≤ Cm * (cnt * (Tm + W) + W ^ 2) ∧
        (tmHpOddMultsForPk M).spaceOf (n, pk) ≤ Cm * (cnt * W + Sm) ∧
        (listBitEnc natEnc (hpOddMultsForPk n pk)).length ≤ 4 * (cnt * W) at hm
      have hcnt_le : cnt ≤ (hpOddMultsForPk n pk).length + 2 := by
        have := (hpOddMultsForPk_length_ge_sub n pk hpk.1 hpk.2.1).1
        dsimp only [cnt]; omega
      have hF := tm_fst_ts natEnc natEnc (n, pk) hn hpk.2.2
      have hIn2 : (nat2Enc (n, pk)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
      have ⟨hp_t, hp_s, _⟩ := tm_pair_ts (TM2Spec.fst natEnc natEnc) (tmHpOddMultsForPk M) (n, pk)
        hF.1 hF.2 hm.1 hm.2.1 hIn2 hn hm.2.2
      set Lpk := (hpOddMultsForPk n pk).length + 2
      have hLpk1 : 1 ≤ Lpk := by dsimp only [Lpk]; omega
      have hW_LT : W ≤ C0 * (Lpk * (Tm + W ^ 2)) :=
        le_trans hW_sq (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_mul_of_pos_left _ hLpk1) (Nat.le_mul_of_pos_left _ hC1)))
      have hW2_LT : W ^ 2 ≤ C0 * (Lpk * (Tm + W ^ 2)) :=
        le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_mul_of_pos_left _ hLpk1) (Nat.le_mul_of_pos_left _ hC1))
      have hcntW_LT : cnt * W ≤ C0 * (Lpk * (Tm + W ^ 2)) :=
        le_trans (Nat.mul_le_mul hcnt_le (le_trans hW_sq (Nat.le_add_left _ _))) (Nat.le_mul_of_pos_left _ hC1)
      have hCmT : Cm * (cnt * (Tm + W) + W ^ 2) ≤ 2 * (C0 * (Lpk * (Tm + W ^ 2))) := by
        have ha : cnt * (Tm + W) + W ^ 2 ≤ 2 * (Lpk * (Tm + W ^ 2)) := by
          have h1 : cnt * (Tm + W) ≤ Lpk * (Tm + W ^ 2) := Nat.mul_le_mul hcnt_le (by omega)
          have h2 : W ^ 2 ≤ Lpk * (Tm + W ^ 2) := le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hLpk1)
          omega
        have hb := Nat.mul_le_mul hCm_C ha
        have hc : C0 * (2 * (Lpk * (Tm + W ^ 2))) = 2 * (C0 * (Lpk * (Tm + W ^ 2))) := by ring
        omega
      simp only [listScanTime, listScanSpace, listScanMap, List.map_cons, List.sum_cons]
      refine ⟨?_, ?_, ?_⟩
      · have hrew : 1000 * C0 * (Lpk * (Tm + W ^ 2)) = 1000 * (C0 * (Lpk * (Tm + W ^ 2))) := by ring
        have hstep_t : (tmHpMultScanStep M).timeOf (n, pk) ≤ 200 * (C0 * (Lpk * (Tm + W ^ 2))) := by
          change (TM2Spec.pair _ _).timeOf (n, pk) ≤ _
          linarith only [hp_t, hCmT, hW_LT, hcntW_LT, hW]
        change 2 * (tmHpMultScanStep M).timeOf (n, pk) + 6 * (natEnc n).length + 8 * (natEnc pk).length +
          18 * (natEnc n).length + 6 * (listBitEnc natEnc (hpOddMultsForPk n pk)).length + 52 +
          listScanTime (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2))
            (fun q => 2 * (tmHpMultScanStep M).timeOf q + 6 * (natEnc q.1).length + 8 * (natEnc q.2).length +
              18 * (natEnc q.1).length + 6 * (listBitEnc natEnc (hpOddMultsForPk q.1 q.2)).length + 52) n rest ≤
          1000 * C0 * (Lpk * (Tm + W ^ 2)) +
          (rest.map fun pk => 1000 * C0 * (((hpOddMultsForPk n pk).length + 2) * (Tm + W ^ 2))).sum
        linarith only [hstep_t, hn, hpk.2.2, hm.2.2, hW_LT, hcntW_LT, hrec.1, hrew, hW]
      · refine max_le ?_ (le_trans hrec.2.1 (by
          have : (rest.map (fun pk => (hpOddMultsForPk n pk).length)).sum ≤
              (hpOddMultsForPk n pk).length + (rest.map (fun pk => (hpOddMultsForPk n pk).length)).sum := Nat.le_add_left _ _
          have h1 := Nat.mul_le_mul_left C0 this
          have h2 := Nat.mul_le_mul_right W h1
          omega))
        set Scur := C0 * ((hpOddMultsForPk n pk).length + (rest.map (fun pk => (hpOddMultsForPk n pk).length)).sum) * W + C0 * (W + Sm)
        have hlen_le : (hpOddMultsForPk n pk).length ≤
            (hpOddMultsForPk n pk).length + (rest.map (fun pk => (hpOddMultsForPk n pk).length)).sum := Nat.le_add_right _ _
        have hcntW_S : cnt * W ≤ 3 * Scur := by
          have ha : (hpOddMultsForPk n pk).length * W ≤ C0 * ((hpOddMultsForPk n pk).length + (rest.map (fun pk => (hpOddMultsForPk n pk).length)).sum) * W := by
            have h1 : (hpOddMultsForPk n pk).length ≤ C0 * ((hpOddMultsForPk n pk).length + (rest.map (fun pk => (hpOddMultsForPk n pk).length)).sum) :=
              le_trans hlen_le (Nat.le_mul_of_pos_left _ hC1)
            exact Nat.mul_le_mul_right W h1
          have hb : W ≤ C0 * (W + Sm) := le_trans (Nat.le_add_right W Sm) (Nat.le_mul_of_pos_left _ hC1)
          have hc : cnt * W ≤ (hpOddMultsForPk n pk).length * W + 2 * W := by
            have h1 := Nat.mul_le_mul_right W hcnt_le
            have h2 : ((hpOddMultsForPk n pk).length + 2) * W = (hpOddMultsForPk n pk).length * W + 2 * W := by ring
            dsimp only [Lpk] at h1; linarith only [h1, h2]
          dsimp only [Scur]; omega
        have hCmS : Cm * (cnt * W + Sm) ≤ 4 * Scur := by
          have ha : Cm * (cnt * W) ≤ 3 * Scur := by
            have h1 : cnt * W ≤ (hpOddMultsForPk n pk).length * W + 2 * W := by
              have h1' := Nat.mul_le_mul_right W hcnt_le
              have h2 : ((hpOddMultsForPk n pk).length + 2) * W = (hpOddMultsForPk n pk).length * W + 2 * W := by ring
              dsimp only [Lpk] at h1'; linarith only [h1', h2]
            have h2 : Cm * (cnt * W) ≤ C0 * ((hpOddMultsForPk n pk).length * W + 2 * W) := Nat.mul_le_mul hCm_C h1
            have h3 : C0 * ((hpOddMultsForPk n pk).length * W + 2 * W) =
                C0 * (hpOddMultsForPk n pk).length * W + 2 * (C0 * W) := by ring
            have h4 : C0 * (hpOddMultsForPk n pk).length * W ≤ C0 * ((hpOddMultsForPk n pk).length + (rest.map (fun pk => (hpOddMultsForPk n pk).length)).sum) * W :=
              Nat.mul_le_mul_right W (Nat.mul_le_mul_left C0 hlen_le)
            have h5 : C0 * W ≤ C0 * (W + Sm) := Nat.mul_le_mul_left C0 (Nat.le_add_right W Sm)
            dsimp only [Scur]; omega
          have hb : Cm * Sm ≤ C0 * (W + Sm) := Nat.mul_le_mul hCm_C (Nat.le_add_left Sm W)
          have hc : Cm * (cnt * W + Sm) = Cm * (cnt * W) + Cm * Sm := by ring
          dsimp only [Scur]; omega
        have hW_S : W ≤ Scur := le_trans (Nat.le_add_right W Sm) (le_trans (Nat.le_mul_of_pos_left _ hC1) (by dsimp only [Scur]; omega))
        have hstep_s : (tmHpMultScanStep M).spaceOf (n, pk) ≤ 100 * Scur := by
          change (TM2Spec.pair _ _).spaceOf (n, pk) ≤ _
          linarith only [hp_s, hCmS, hcntW_S, hW_S, hW]
        change (tmHpMultScanStep M).spaceOf (n, pk) + 4 * (natEnc n).length + 2 * (natEnc pk).length +
          4 * (natEnc n).length + 2 * (listBitEnc natEnc (hpOddMultsForPk n pk)).length + 12 ≤ 500 * Scur
        linarith only [hstep_s, hn, hpk.2.2, hm.2.2, hcntW_S, hW_S, hW]
      · have hcons : (listBitEnc (listBitEnc natEnc) (hpOddMultsForPk n pk ::
            listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n rest)).length =
            2 * (listBitEnc natEnc (hpOddMultsForPk n pk)).length + 2 +
              (listBitEnc (listBitEnc natEnc) (listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n rest)).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        have h1 : 2 * (4 * (cnt * W)) ≤ 8 * (Lpk * W) := by
          have := Nat.mul_le_mul_right W hcnt_le; omega
        have h2 : 8 * Lpk * W = 8 * (Lpk * W) := by ring
        rw [hcons]; change _ ≤ 8 * Lpk * W + 2 + _
        linarith only [hm.2.2, h1, h2, hrec.2.2]
  have hSC2 := hScan2 pks hPks_mem
  set rows2 := listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n pks
  have hsum_len : (pks.map (fun pk => (hpOddMultsForPk n pk).length)).sum = T := by
    rw [← hraw_len]; unfold raw genHigherPowerTriplesRaw; rw [List.length_flatten, List.map_map]; rfl
  have hsum_Lpk : (pks.map (fun pk => (hpOddMultsForPk n pk).length + 2)).sum ≤ 3 * T := by
    have h1 : ∀ (ls : List ℕ) (f : ℕ → ℕ), (ls.map fun x => f x + 2).sum = (ls.map f).sum + 2 * ls.length := by
      intro ls f; induction ls with
      | nil => simp
      | cons a r ih => simp [ih]; omega
    rw [h1, hsum_len]; omega
  have hRows2L : (listBitEnc (listBitEnc natEnc) rows2).length ≤ 26 * (T * W) := by
    have h1 := hSC2.2.2
    have h2 : (pks.map fun pk => 8 * ((hpOddMultsForPk n pk).length + 2) * W + 2).sum =
        (pks.map fun pk => (hpOddMultsForPk n pk).length + 2).sum * (8 * W) + 2 * pks.length := by
      clear h1 hSC2
      induction pks with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    rw [h2] at h1
    have h3 : (pks.map fun pk => (hpOddMultsForPk n pk).length + 2).sum * (8 * W) ≤ (3 * T) * (8 * W) :=
      Nat.mul_le_mul_right _ hsum_Lpk
    have h4 : (3 * T) * (8 * W) = 24 * (T * W) := by ring
    have h5 : pks.length ≤ T * W := le_trans hpks_len (Nat.le_mul_of_pos_right T hW)
    omega
  have hSM2_t : (tmListScanMap natEnc natEnc (listBitEnc natEnc) _ (tmHpMultScanStep M)).timeOf (n, pks) ≤
      5000 * (C0 * BT) := by
    have h0 := tmListScanMap_timeOf_le natEnc natEnc (listBitEnc natEnc) _ (tmHpMultScanStep M) (n, pks)
    dsimp only at h0
    have hsum_t : (pks.map fun pk => 1000 * C0 * (((hpOddMultsForPk n pk).length + 2) * (Tm + W ^ 2))).sum =
        (pks.map fun pk => (hpOddMultsForPk n pk).length + 2).sum * (1000 * C0 * (Tm + W ^ 2)) := by
      clear hSC2 h0
      induction pks with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have h1 : (pks.map fun pk => (hpOddMultsForPk n pk).length + 2).sum * (1000 * C0 * (Tm + W ^ 2)) ≤
        3000 * (C0 * (T * (Tm + W ^ 2))) := by
      have ha := Nat.mul_le_mul_right (1000 * C0 * (Tm + W ^ 2)) hsum_Lpk
      have hb : 3 * T * (1000 * C0 * (Tm + W ^ 2)) = 3000 * (C0 * (T * (Tm + W ^ 2))) := by ring
      omega
    have h2 : C0 * (T * (Tm + W ^ 2)) ≤ C0 * BT :=
      Nat.mul_le_mul_left C0 (le_trans (Nat.mul_le_mul_right _ (by omega : T ≤ primes.length * W + T + 1)) (by dsimp only [BT]; omega))
    rw [hsum_t] at hSC2
    linarith only [h0, hSC2.1, h1, h2, hn, hRows2L, hTW_BT, hW_BT, hBT_C, h1_BT]
  have hSM2_s : (tmListScanMap natEnc natEnc (listBitEnc natEnc) _ (tmHpMultScanStep M)).spaceOf (n, pks) ≤
      3000 * (C0 * BS) := by
    have h0 := tmListScanMap_spaceOf_le natEnc natEnc (listBitEnc natEnc) _ (tmHpMultScanStep M) (n, pks)
    dsimp only at h0
    have hpin : (pairBitEnc natEnc (listBitEnc natEnc) (n, pks)).length ≤ 4 * (T * W) + 4 * W := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h1 := hSC2.2.1; rw [hsum_len] at h1
    have h2 : C0 * T * W + C0 * (W + Sm) ≤ 3 * (C0 * BS) := by
      have ha : C0 * T * W = C0 * (T * W) := by ring
      have hb : C0 * (T * W) ≤ C0 * BS := Nat.mul_le_mul_left C0 hTW_BS
      have hc : C0 * (W + Sm) ≤ C0 * (2 * BS) := Nat.mul_le_mul_left C0 (by linarith only [hW_BS, hSm_BS])
      have hd : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
      omega
    linarith only [h0, h1, h2, hpin, hn, hRows2L, hTW_BS, hW_BS, hBS_C, h1_BS]
  have hFl2 := hCfl rows2 trivial; dsimp only at hFl2
  have hFl2_t : (tmListFlatten natEnc).timeOf rows2 ≤ 27 * (C0 * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows2).length + 1) ≤ C0 * (27 * BT) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRows2L, hTW_BT, h1_BT])
    have h2 : C0 * (27 * BT) = 27 * (C0 * BT) := by ring
    exact le_trans hFl2.1 (h2 ▸ h1)
  have hFl2_s : (tmListFlatten natEnc).spaceOf rows2 ≤ 27 * (C0 * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows2).length + 1) ≤ C0 * (27 * BS) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRows2L, hTW_BS, h1_BS])
    have h2 : C0 * (27 * BS) = 27 * (C0 * BS) := by ring
    exact le_trans hFl2.2.1 (h2 ▸ h1)
  have hRaw_mem : ∀ x ∈ raw, (natEnc x).length ≤ W := fun x hx =>
    le_trans (natEnc_length_mono (le_of_lt (genHigherPowerTriplesFromPrimes_lt n primes x ((mergeSortNat_perm raw).symm.subset hx)))) hn
  have hRawL : (listBitEnc natEnc raw).length ≤ 4 * (T * W) := by
    have h1 := listBitEnc_natEnc_length_le hW hRaw_mem; rw [hraw_len] at h1; exact h1
  have hOutL : (listBitEnc natEnc out).length ≤ 4 * (T * W) :=
    listBitEnc_natEnc_length_le hW (fun x hx => le_trans (natEnc_length_mono (le_of_lt (genHigherPowerTriplesFromPrimes_lt n primes x hx))) hn)
  -- Stage C: `tmMergeSortNat` on `raw`
  have hSort_t : tmMergeSortNat.timeOf raw ≤ 10 ^ 5 * BT := by
    have h0 := tmMergeSortNat_timeOf_le raw
    have hmk : maxKeyBitsNat raw ≤ W := by
      unfold maxKeyBitsNat maxKeyBitsRec
      have hfold : ∀ (acc : ℕ) (xs : List Record), acc ≤ W → (∀ r ∈ xs, (natEnc r.1).length ≤ W) →
          xs.foldl (fun m r => max m (natEnc r.1).length) acc ≤ W := by
        intro acc xs; induction xs generalizing acc with
        | nil => intro ha _; exact ha
        | cons r rest ih =>
          intro ha hr
          exact ih (max acc (natEnc r.1).length) (max_le ha (hr r List.mem_cons_self))
            (fun y hy => hr y (List.mem_cons_of_mem r hy))
      exact hfold 0 _ (Nat.zero_le W) (fun r hr => by rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact hRaw_mem x hx)
    have h1 : (natListEnc raw).length ≤ 4 * (T * W) := hRawL
    have h2 : raw.length * (maxKeyBitsNat raw + 1) ≤ 2 * (T * W) := by
      rw [hraw_len]; have ha := Nat.mul_le_mul_left T (by omega : maxKeyBitsNat raw + 1 ≤ 2 * W)
      have hb : T * (2 * W) = 2 * (T * W) := by ring
      omega
    have h3 : (Nat.log 2 (raw.length + 1) + 2) * ((natListEnc raw).length + raw.length * (maxKeyBitsNat raw + 1) + 1) ≤
        (Nat.log 2 (T + 1) + 2) * (6 * (T * W) + 1) := by
      have hsum : (natListEnc raw).length + raw.length * (maxKeyBitsNat raw + 1) + 1 ≤ 6 * (T * W) + 1 := by omega
      rw [hraw_len] at hsum ⊢; exact Nat.mul_le_mul_left _ hsum
    have h4 : (Nat.log 2 (T + 1) + 2) * (6 * (T * W) + 1) =
        6 * (T * W * (Nat.log 2 (T + 1) + 2)) + (Nat.log 2 (T + 1) + 2) := by ring
    have hlog_le : Nat.log 2 (T + 1) ≤ T := by
      have hlt : T + 1 < 2 ^ (T + 1) := Nat.lt_two_pow_self
      have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
    have hlog_BT : Nat.log 2 (T + 1) + 2 ≤ 3 * BT := by
      have hT_BT : T ≤ BT := le_trans (Nat.le_mul_of_pos_right T hW) hTW_BT
      omega
    have hTWlog_BT : T * W * (Nat.log 2 (T + 1) + 2) ≤ BT := by dsimp only [BT]; omega
    linarith only [h0, h3, h4, hlog_BT, hTWlog_BT]
  have hSort_s : tmMergeSortNat.spaceOf raw ≤ 150 * BS := by
    have h0 := tmMergeSortNat_spaceOf_le raw
    have h1 : (natListEnc raw).length ≤ 4 * (T * W) := hRawL
    linarith only [h0, h1, hTW_BS, h1_BS]
  -- Assemble outer composition
  let mN := TM2Spec.fst natEnc (listBitEnc natEnc)
  let mScan1 := tmListScanMap natEnc natEnc (listBitEnc natEnc) _ (tmHpPowScanStep M)
  let mPks := TM2Spec.comp mScan1 (tmListFlatten natEnc)
  let mScan2 := TM2Spec.comp (TM2Spec.pair mN mPks)
    (tmListScanMap natEnc natEnc (listBitEnc natEnc) _ (tmHpMultScanStep M))
  let mRaw := TM2Spec.comp mScan2 (tmListFlatten natEnc)
  have ⟨hN_t, hN_s⟩ := tm_fst_ts natEnc (listBitEnc natEnc) (n, primes) hn hPrL
  have hPksL' : (listBitEnc natEnc rows1.flatten).length ≤ 4 * (T * W) := by
    rw [hrows1_eq]; exact hPksL
  have ⟨hPk_t, hPk_s⟩ := tm_comp_ts mScan1 (tmListFlatten natEnc) (n, primes) hSM1_t hSM1_s hFl1_t hFl1_s hInL hRows1L_BT hPksL'
  have ⟨hPk_t', hPk_s'⟩ := tm_comp_ts mScan1 (tmListFlatten natEnc) (n, primes) hSM1_t hSM1_s hFl1_t hFl1_s hInL hRows1L_BS hPksL'
  have ⟨hS2p_t, _, hS2p_o⟩ := tm_pair_ts mN mPks (n, primes) hN_t hN_s hPk_t hPk_s' hInL hn hPksL'
  have ⟨_, hS2p_s, _⟩ := tm_pair_ts mN mPks (n, primes) hN_t hN_s hPk_t hPk_s' hInL hn hPksL'
  have hSM2_t' : (tmListScanMap natEnc natEnc (listBitEnc natEnc) _ (tmHpMultScanStep M)).timeOf (n, rows1.flatten) ≤ 5000 * (C0 * BT) := by
    rw [hrows1_eq]; exact hSM2_t
  have hSM2_s' : (tmListScanMap natEnc natEnc (listBitEnc natEnc) _ (tmHpMultScanStep M)).spaceOf (n, rows1.flatten) ≤ 3000 * (C0 * BS) := by
    rw [hrows1_eq]; exact hSM2_s
  have hRows2L' : (listBitEnc (listBitEnc natEnc) (listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n rows1.flatten)).length ≤ 26 * (T * W) := by
    rw [hrows1_eq]; exact hRows2L
  have ⟨hS2_t, hS2_s⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ (tmHpMultScanStep M)) (n, primes) hS2p_t hS2p_s hSM2_t' hSM2_s' hInL hS2p_o hRows2L'
  have hFl2_t' : (tmListFlatten natEnc).timeOf (listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n rows1.flatten) ≤ 27 * (C0 * BT) := by
    rw [hrows1_eq]; exact hFl2_t
  have hFl2_s' : (tmListFlatten natEnc).spaceOf (listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n rows1.flatten) ≤ 27 * (C0 * BS) := by
    rw [hrows1_eq]; exact hFl2_s
  have hRaw_eq : (listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n rows1.flatten).flatten = raw := by
    rw [hrows1_eq, listScanMap_constState_eq]; rfl
  have hRawL' : (listBitEnc natEnc (listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n rows1.flatten).flatten).length ≤ 4 * (T * W) := by
    rw [hRaw_eq]; exact hRawL
  have ⟨hRw_t, hRw_s⟩ := tm_comp_ts mScan2 (tmListFlatten natEnc) (n, primes) hS2_t hS2_s hFl2_t' hFl2_s' hInL hRows2L' hRawL'
  have hSort_t' : tmMergeSortNat.timeOf (listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n rows1.flatten).flatten ≤ 10 ^ 5 * BT := by
    rw [hRaw_eq]; exact hSort_t
  have hSort_s' : tmMergeSortNat.spaceOf (listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n rows1.flatten).flatten ≤ 150 * BS := by
    rw [hRaw_eq]; exact hSort_s
  have hOutL' : (listBitEnc natEnc (mergeSortNat (listScanMap (fun q : ℕ × ℕ => (q.1, hpOddMultsForPk q.1 q.2)) n rows1.flatten).flatten)).length ≤ 4 * (T * W) := by
    rw [hRaw_eq]; exact hOutL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mRaw tmMergeSortNat (n, primes) hRw_t hRw_s hSort_t' hSort_s' hInL hRawL' hOutL'
  have hmT : 10 ^ 8 * C0 * BT = 10 ^ 8 * (C0 * BT) := by ring
  have hmS : 10 ^ 8 * C0 * BS = 10 ^ 8 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : (tmGenHigherPowerTriplesFromPrimes M).timeOf (n, primes) = (TM2Spec.comp mRaw tmMergeSortNat).timeOf (n, primes) :=
      congrArg (fun X => X.timeOf (n, primes)) (rfl : tmGenHigherPowerTriplesFromPrimesCore M = TM2Spec.comp mRaw tmMergeSortNat)
    rw [heq]; change _ ≤ 10 ^ 8 * C0 * BT; linarith only [hAll_t, hPrW_BT, hTW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · have heq : (tmGenHigherPowerTriplesFromPrimes M).spaceOf (n, primes) = (TM2Spec.comp mRaw tmMergeSortNat).spaceOf (n, primes) :=
      congrArg (fun X => X.spaceOf (n, primes)) (rfl : tmGenHigherPowerTriplesFromPrimesCore M = TM2Spec.comp mRaw tmMergeSortNat)
    rw [heq]; change _ ≤ 10 ^ 8 * C0 * BS; linarith only [hAll_s, hPrW_BS, hTW_BS, hW_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmGenHigherPowerTriplesFromPrimes

private noncomputable def tmGenHigherPowerTriplesCore
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp
    (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.comp tmNatISqrt tmPrimesUpToSmall))
    (tmGenHigherPowerTriplesFromPrimes M)

/-- **`tmGenHigherPowerTriples M`:** Self-contained `TM2Spec` generating and merge-sorting
all higher-power triples `m^2 * p^ν < n` (`m` odd, `p ≥ 3` prime, `ν ≥ 2`). -/
noncomputable def tmGenHigherPowerTriples
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec natEnc (listBitEnc natEnc) genHigherPowerTriples :=
  tmSpecCongr (tmGenHigherPowerTriplesCore M) (fun _ => rfl)

/-- **Complexity Bounds for `tmGenHigherPowerTriples M`:**
Runs in `O(√n · (√√n · W² + W · (M(8 W) + W²) · N₂))` time and
`O(√n · W · N₂ + W² + M(8 W) · push)` space! -/
theorem tmGenHigherPowerTriples_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (n W : ℕ), 1 ≤ W → (natEnc n).length ≤ W →
      let N2 := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 8
      (tmGenHigherPowerTriples M).timeOf n ≤
        C * ((Nat.sqrt n + 1) * ((Nat.sqrt (Nat.sqrt n) + 1) * W ^ 2 +
          (W + N2) * (mulTimeBound M (8 * W) + W ^ 2) + N2 * W ^ 2)) ∧
      (tmGenHigherPowerTriples M).spaceOf n ≤
        C * ((Nat.sqrt n + 1) * N2 * W + W ^ 2 + mulTimeBound M (8 * W) * maxPushCount M.tm) ∧
      (listBitEnc natEnc (genHigherPowerTriples n)).length ≤ 48 * ((Nat.sqrt n + 1) * N2 * W) := by
  obtain ⟨Cf, hCf⟩ := tmGenHigherPowerTriplesFromPrimes_bounds M
  set C0 := Cf + 1
  refine ⟨10 ^ 16 * C0, fun n W hW hn => ?_⟩
  set s := Nat.sqrt n; set N2 := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 8
  set Tm := mulTimeBound M (8 * W); set Sm := Tm * maxPushCount M.tm
  set BT := (s + 1) * ((Nat.sqrt s + 1) * W ^ 2 + (W + N2) * (Tm + W ^ 2) + N2 * W ^ 2)
  set BS := (s + 1) * N2 * W + W ^ 2 + Sm
  have hsL : (natEnc s).length ≤ W := le_trans (natEnc_len_sqrt_le n) hn
  have hN2_1 : 1 ≤ N2 := by dsimp only [N2]; omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hpr_mem : ∀ p ∈ Model.primesUpTo s, (natEnc p).length ≤ W := fun p hp =>
    le_trans (natEnc_length_mono (spec_primesUpTo_mem_iff.mp hp).2) hsL
  have hpr_len : (Model.primesUpTo s).length ≤ s + 1 := by
    unfold Model.primesUpTo; exact le_trans (List.length_filter_le _ _) (by simp)
  have hprL : (listBitEnc natEnc (Model.primesUpTo s)).length ≤ 4 * ((s + 1) * W) := by
    have h1 := listBitEnc_natEnc_length_le hW hpr_mem
    have h2 : (Model.primesUpTo s).length * W ≤ (s + 1) * W := Nat.mul_le_mul_right W hpr_len
    omega
  set T := (genHigherPowerTriples n).length
  have hT_le : T ≤ 12 * ((s + 1) * N2) := by
    have h := genHigherPowerTriples_length_le n
    have hrew : 12 * (s + 1) * N2 = 12 * ((s + 1) * N2) := by ring
    dsimp only [T, s, N2] at hrew ⊢; omega
  have hlogT : Nat.log 2 (T + 1) + 2 ≤ 12 * W := by
    have hs_lt : s < 2 ^ W := by
      by_cases h0 : n = 0
      · subst h0; simp [s]
      · have h1 := Nat.lt_size_self n
        have h2 : n.size ≤ W := by rw [← natEnc_length]; exact hn
        have h3 : 2 ^ n.size ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) h2
        have h4 := Nat.sqrt_le_self n; omega
    have hN2_le : N2 ≤ W + 12 := by
      have h1 : Nat.log 2 (n + 2) ≤ W + 2 := by
        have hn_lt : n + 2 < 2 ^ (W + 2) := by
          have h2 : n < 2 ^ W := by
            by_cases h0 : n = 0
            · subst h0; positivity
            · have := Nat.lt_size_self n; rw [← natEnc_length] at this
              exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hn)
          have hpow : 2 ^ (W + 2) = 4 * 2 ^ W := by rw [pow_add]; norm_num; ring
          have h1 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
          omega
        exact le_of_lt (Nat.log_lt_of_lt_pow (by omega) hn_lt)
      have h2 : Nat.log 2 (Nat.log 2 (n + 2) + 2) ≤ Nat.log 2 (n + 2) + 2 := Nat.log_le_self _ _
      dsimp only [N2]; omega
    have hT_pow : T + 1 < 2 ^ (11 * W) := by
      have h2pos : 1 ≤ 2 ^ W := Nat.one_le_two_pow
      have hW_pow : N2 ≤ 13 * 2 ^ W := by
        have h1 : W < 2 ^ W := Nat.lt_two_pow_self
        omega
      have hs1 : s + 1 ≤ 2 * 2 ^ W := by omega
      have hmul : (s + 1) * N2 ≤ (2 * 2 ^ W) * (13 * 2 ^ W) := Nat.mul_le_mul hs1 hW_pow
      have hpow1 : (2 * 2 ^ W) * (13 * 2 ^ W) = 26 * 2 ^ (2 * W) := by
        have hsq : 2 ^ W * 2 ^ W = 2 ^ (2 * W) := by rw [← pow_add, two_mul]
        calc (2 * 2 ^ W) * (13 * 2 ^ W) = 26 * (2 ^ W * 2 ^ W) := by ring
          _ = 26 * 2 ^ (2 * W) := by rw [hsq]
      have hT_le2 : T ≤ 312 * 2 ^ (2 * W) := by
        have h1 := Nat.mul_le_mul_left 12 (hpow1 ▸ hmul)
        have h2 : 12 * (26 * 2 ^ (2 * W)) = 312 * 2 ^ (2 * W) := by ring
        omega
      have hpow2 : 512 * 2 ^ (2 * W) = 2 ^ (2 * W + 9) := by
        have : 2 ^ (2 * W + 9) = 2 ^ (2 * W) * 2 ^ 9 := pow_add 2 (2 * W) 9
        norm_num at this; omega
      have hpow3 : 2 ^ (2 * W + 9) ≤ 2 ^ (11 * W) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2Wpos : 1 ≤ 2 ^ (2 * W) := Nat.one_le_two_pow
      omega
    have hlt := Nat.log_lt_of_lt_pow (by omega) hT_pow
    omega
  have hFr := hCf n W (Model.primesUpTo s) hW hn hpr_mem
  dsimp only at hFr
  have hOutL : (listBitEnc natEnc (genHigherPowerTriples n)).length ≤ 48 * ((s + 1) * N2 * W) := by
    have h1 : T * W ≤ 12 * ((s + 1) * N2 * W) := by
      have ha := Nat.mul_le_mul_right W hT_le
      have hb : 12 * ((s + 1) * N2) * W = 12 * ((s + 1) * N2 * W) := by ring
      omega
    change (listBitEnc natEnc (genHigherPowerTriplesFromPrimes n (Model.primesUpTo s))).length ≤ _
    have h2 : (genHigherPowerTriplesFromPrimes n (Model.primesUpTo s)).length = T := rfl
    rw [h2] at hFr; linarith only [hFr.2.2, h1]
  have hsq_t : tmNatISqrt.timeOf n ≤ 10 ^ 9 * W ^ 2 := by
    have h := tmNatISqrt_timeOf_le n
    have h1 : ((natEnc n).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    nlinarith only [h, h1, h2, hW_sq, hW]
  have hsq_s : tmNatISqrt.spaceOf n ≤ 40000 * W := by have := tmNatISqrt_spaceOf_le n; omega
  have hpr_t : tmPrimesUpToSmall.timeOf s ≤ 10 ^ 15 * ((s + 1) * ((Nat.sqrt s + 1) * W ^ 2)) := by
    have h := tmPrimesUpToSmall_timeOf_le s
    have h1 : ((natEnc s).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    have h3 : (s + 1) * (Nat.sqrt s + 1) * ((natEnc s).length + 1) ^ 2 ≤ 4 * ((s + 1) * ((Nat.sqrt s + 1) * W ^ 2)) := by
      have ha := Nat.mul_le_mul_left ((s + 1) * (Nat.sqrt s + 1)) (h2 ▸ h1)
      have hb : (s + 1) * (Nat.sqrt s + 1) * (4 * W ^ 2) = 4 * ((s + 1) * ((Nat.sqrt s + 1) * W ^ 2)) := by ring
      omega
    have hpos : 1 ≤ (s + 1) * ((Nat.sqrt s + 1) * W ^ 2) := Nat.mul_pos (Nat.succ_pos s) (Nat.mul_pos (Nat.succ_pos _) (by nlinarith only [hW]))
    nlinarith only [h, h3, hpos]
  have hpr_s : tmPrimesUpToSmall.spaceOf s ≤ 10 ^ 6 * ((s + 1) * W) := by
    have h := tmPrimesUpToSmall_spaceOf_le s
    have h1 : (s + 1) * ((natEnc s).length + 1) ≤ 2 * ((s + 1) * W) := by
      have ha := Nat.mul_le_mul_left (s + 1) (by omega : (natEnc s).length + 1 ≤ 2 * W)
      have hb : (s + 1) * (2 * W) = 2 * ((s + 1) * W) := by ring
      omega
    have hpos : 1 ≤ (s + 1) * W := by nlinarith only [hW]
    linarith only [h, h1, hpos]
  -- Bound `hFr.1` and `hFr.2.1` by `BT` and `BS`
  have hW2_BT : W ^ 2 ≤ BT := by
    have h1 : W ^ 2 ≤ (s + 1) * ((Nat.sqrt s + 1) * W ^ 2) :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ Nat.sqrt s + 1)) (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ s + 1))
    have h2 : (s + 1) * ((Nat.sqrt s + 1) * W ^ 2) ≤ BT :=
      Nat.mul_le_mul_left (s + 1) (by omega)
    omega
  have hW_BT : W ≤ BT := le_trans hW_sq hW2_BT
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have hW2_BS : W ^ 2 ≤ BS := by dsimp only [BS]; omega
  have hW_BS : W ≤ BS := le_trans hW_sq hW2_BS
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hsW_BS : (s + 1) * W ≤ BS := by
    have h1 : (s + 1) * W ≤ (s + 1) * N2 * W := by
      have h2 : s + 1 ≤ (s + 1) * N2 := Nat.le_mul_of_pos_right (s + 1) hN2_1
      exact Nat.mul_le_mul_right W h2
    dsimp only [BS]; omega
  have hsW_BT : (s + 1) * W ≤ BT := by
    have h1 : (s + 1) * W ≤ (s + 1) * ((Nat.sqrt s + 1) * W ^ 2) :=
      Nat.mul_le_mul_left (s + 1) (le_trans hW_sq (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ Nat.sqrt s + 1)))
    have h2 : (s + 1) * ((Nat.sqrt s + 1) * W ^ 2) ≤ BT := Nat.mul_le_mul_left (s + 1) (by omega)
    omega
  have hsN2W_BT : (s + 1) * N2 * W ≤ BT := by
    have h1 : N2 * W ≤ N2 * W ^ 2 := Nat.mul_le_mul_left N2 hW_sq
    have h2 : (s + 1) * (N2 * W) ≤ (s + 1) * (N2 * W ^ 2) := Nat.mul_le_mul_left (s + 1) h1
    have h3 : (s + 1) * (N2 * W ^ 2) ≤ BT := Nat.mul_le_mul_left (s + 1) (by omega)
    have h4 : (s + 1) * N2 * W = (s + 1) * (N2 * W) := by ring
    omega
  have hsN2W_BS : (s + 1) * N2 * W ≤ BS := by dsimp only [BS]; omega
  have hFr_t : (tmGenHigherPowerTriplesFromPrimes M).timeOf (n, Model.primesUpTo s) ≤ 158 * (C0 * BT) := by
    have h1 : (Model.primesUpTo s).length * W + T + 1 ≤ 14 * ((s + 1) * (W + N2)) := by
      have ha : (Model.primesUpTo s).length * W ≤ (s + 1) * W := Nat.mul_le_mul_right W hpr_len
      have hb : (s + 1) * (W + N2) = (s + 1) * W + (s + 1) * N2 := by ring
      have hc : 1 ≤ (s + 1) * W := by nlinarith only [hW]
      omega
    have h2 : ((Model.primesUpTo s).length * W + T + 1) * (Tm + W ^ 2) ≤ 14 * BT := by
      have ha := Nat.mul_le_mul_right (Tm + W ^ 2) h1
      have hb : 14 * ((s + 1) * (W + N2)) * (Tm + W ^ 2) = 14 * ((s + 1) * ((W + N2) * (Tm + W ^ 2))) := by ring
      have hc : (s + 1) * ((W + N2) * (Tm + W ^ 2)) ≤ BT := Nat.mul_le_mul_left (s + 1) (by omega)
      omega
    have h3 : T * W * (Nat.log 2 (T + 1) + 2) ≤ 144 * BT := by
      have ha : T * W ≤ 12 * ((s + 1) * N2 * W) := by
        have := Nat.mul_le_mul_right W hT_le
        have hrew : 12 * ((s + 1) * N2) * W = 12 * ((s + 1) * N2 * W) := by ring
        omega
      have hb := Nat.mul_le_mul ha hlogT
      have hc : 12 * ((s + 1) * N2 * W) * (12 * W) = 144 * ((s + 1) * (N2 * W ^ 2)) := by ring
      have hd : (s + 1) * (N2 * W ^ 2) ≤ BT := Nat.mul_le_mul_left (s + 1) (by omega)
      omega
    have h4 : Cf * (((Model.primesUpTo s).length * W + T + 1) * (Tm + W ^ 2) + T * W * (Nat.log 2 (T + 1) + 2)) ≤
        C0 * (158 * BT) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h5 : C0 * (158 * BT) = 158 * (C0 * BT) := by ring
    exact le_trans hFr.1 (h5 ▸ h4)
  have hFr_s : (tmGenHigherPowerTriplesFromPrimes M).spaceOf (n, Model.primesUpTo s) ≤ 16 * (C0 * BS) := by
    have h1 : ((Model.primesUpTo s).length + T + 1) * W + W ^ 2 + Sm ≤ 16 * BS := by
      have ha : (Model.primesUpTo s).length + T + 1 ≤ 14 * ((s + 1) * N2) := by
        have h1' : s + 1 ≤ (s + 1) * N2 := Nat.le_mul_of_pos_right _ hN2_1
        omega
      have hb := Nat.mul_le_mul_right W ha
      have hc : 14 * ((s + 1) * N2) * W = 14 * ((s + 1) * N2 * W) := by ring
      dsimp only [BS]; omega
    have h2 : Cf * (((Model.primesUpTo s).length + T + 1) * W + W ^ 2 + Sm) ≤ C0 * (16 * BS) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) h1
    have h3 : C0 * (16 * BS) = 16 * (C0 * BS) := by ring
    exact le_trans hFr.2.1 (h3 ▸ h2)
  have ⟨hId_t, hId_s⟩ := tm_id_ts natEnc n hn
  have ⟨hPrM_t, hPrM_s⟩ := tm_comp_ts tmNatISqrt tmPrimesUpToSmall n hsq_t hsq_s hpr_t hpr_s hn hsL hprL
  have ⟨hP_t, hP_s, hP_o⟩ := tm_pair_ts (TM2Spec.id natEnc) (TM2Spec.comp tmNatISqrt tmPrimesUpToSmall) n
    hId_t hId_s hPrM_t hPrM_s hn hn hprL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ (tmGenHigherPowerTriplesFromPrimes M) n hP_t hP_s hFr_t hFr_s hn hP_o hOutL
  have hpr_t_BT : (s + 1) * ((Nat.sqrt s + 1) * W ^ 2) ≤ BT := Nat.mul_le_mul_left (s + 1) (by omega)
  have hmT : 10 ^ 16 * C0 * BT = 10 ^ 16 * (C0 * BT) := by ring
  have hmS : 10 ^ 16 * C0 * BS = 10 ^ 16 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : (tmGenHigherPowerTriples M).timeOf n = (tmGenHigherPowerTriplesCore M).timeOf n := rfl
    rw [heq]; change (TM2Spec.comp _ (tmGenHigherPowerTriplesFromPrimes M)).timeOf n ≤ 10 ^ 16 * C0 * BT
    linarith only [hAll_t, hpr_t_BT, hsW_BT, hsN2W_BT, hW2_BT, hW_BT, hBT_C, h1_BT, hmT]
  · have heq : (tmGenHigherPowerTriples M).spaceOf n = (tmGenHigherPowerTriplesCore M).spaceOf n := rfl
    rw [heq]; change (TM2Spec.comp _ (tmGenHigherPowerTriplesFromPrimes M)).spaceOf n ≤ 10 ^ 16 * C0 * BS
    linarith only [hAll_s, hsW_BS, hsN2W_BS, hW2_BS, hW_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmGenHigherPowerTriples

end PrimeFinTM2.TM2.CompressedConvolution
