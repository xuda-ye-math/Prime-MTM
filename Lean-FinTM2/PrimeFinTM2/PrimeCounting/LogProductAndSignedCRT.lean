import PrimeFinTM2.PrimeCounting.IntegerLogApproximant
import PrimeFinTM2.PrimeCounting.NewtonInversionAndExponentialModQ
import PrimeFinTM2.TapeSubroutines.MergeSort

/-!
# Pair Merge-Sort, `tmLogProdModQ`, and Signed CRT (`tmCrtSigned`)

Provides:
1. Zero-overhead `tmMergeSortNatPair` wrapping `MergeSort.tmMergeSortRec` for `List (ℕ × ℕ)`.
2. `logProdModQ` and `tmLogProdModQ (M)` compiling `logProd` over `ZMod q`
   via per-prime record generation, `tmListScanStream`, `tmListAppend`, `tmMergeSortNatPair`,
   and single-pass collision summation, plus `listToPoly_logProdModQ` and
   `newtonExp_truncPoly_logProd_eq_prod`.
3. `crtSigned` / `tmCrtSigned (M)` on the signed integer encoding `intBitEnc`, with
   `crtSigned_spec` (via `crt_unique_signed`) and explicit time/space bounds.
-/

open Finset BigOperators Polynomial Turing Computability StateTransition
open PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.PrimeCounting

section LogProdCRTSection

/-! ### Zero-Overhead Pair Merge-Sort (`tmMergeSortNatPair`) -/

/-- Pure merge sort on `List (ℕ × ℕ)` ordered by the first component. -/
def mergeSortNatPair (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeSortRec (xs.map (fun p => (p.1, natEnc p.2)))).map (fun r => (r.1, bitsToNat r.2))

lemma mergeSortNatPair_perm (xs : List (ℕ × ℕ)) : (mergeSortNatPair xs).Perm xs := by
  unfold mergeSortNatPair
  have h1 := (mergeSortRec_perm (xs.map (fun p => (p.1, natEnc p.2)))).map (fun r => (r.1, bitsToNat r.2))
  have h2 : (xs.map (fun p => (p.1, natEnc p.2))).map (fun r => (r.1, bitsToNat r.2)) = xs := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro p _; simp [bitsToNat_natEnc]
  rwa [h2] at h1

lemma mergeSortNatPair_sorted (xs : List (ℕ × ℕ)) :
    (mergeSortNatPair xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold mergeSortNatPair
  rw [List.pairwise_map]
  exact mergeSortRec_sorted _

lemma listBitEnc_nat2Enc_eq_recListEnc (xs : List (ℕ × ℕ)) :
    listBitEnc nat2Enc xs = recListEnc (xs.map (fun p => (p.1, natEnc p.2))) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons, recListEnc, listBitEnc, nat2Enc, recEnc, pairBitEnc, ih]; rfl

lemma listBitEnc_nat2Enc_mergeSortNatPair (xs : List (ℕ × ℕ)) :
    listBitEnc nat2Enc (mergeSortNatPair xs) =
      recListEnc (mergeSortRec (xs.map (fun p => (p.1, natEnc p.2)))) := by
  rw [listBitEnc_nat2Enc_eq_recListEnc]
  congr 1
  unfold mergeSortNatPair
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (mergeSortRec (xs.map (fun p => (p.1, natEnc p.2))))]
  apply List.map_congr_left
  intro r hr
  have hmem := (mergeSortRec_perm (xs.map (fun p => (p.1, natEnc p.2)))).mem_iff.mp hr
  rcases List.mem_map.mp hmem with ⟨p, _, rfl⟩
  simp [bitsToNat_natEnc]

/-- Zero-overhead `FinTM2` merge sort for `List (ℕ × ℕ)` reusing `tmMergeSortRec` verbatim. -/
noncomputable def tmMergeSortNatPair :
    TM2Spec (listBitEnc nat2Enc) (listBitEnc nat2Enc) mergeSortNatPair where
  toTM2ComputableAux := tmMergeSortRec.toTM2ComputableAux
  timeOf xs := tmMergeSortRec.timeOf (xs.map (fun p => (p.1, natEnc p.2)))
  spaceOf xs := tmMergeSortRec.spaceOf (xs.map (fun p => (p.1, natEnc p.2)))
  runs xs := by
    have h := tmMergeSortRec.runs (xs.map (fun p => (p.1, natEnc p.2)))
    have h1 : recListEnc (xs.map (fun p => (p.1, natEnc p.2))) = listBitEnc nat2Enc xs :=
      (listBitEnc_nat2Enc_eq_recListEnc xs).symm
    have h2 : recListEnc (mergeSortRec (xs.map (fun p => (p.1, natEnc p.2)))) = listBitEnc nat2Enc (mergeSortNatPair xs) :=
      (listBitEnc_nat2Enc_mergeSortNatPair xs).symm
    dsimp only [recListEnc, recEnc] at h1 h2
    rwa [h1, h2] at h

lemma tmMergeSortNatPair_cost (xs : List (ℕ × ℕ)) {W : ℕ}
    (hW : ∀ p ∈ xs, (natEnc p.1).length ≤ W) :
    tmMergeSortNatPair.timeOf xs ≤
      400 * (Nat.log 2 (xs.length + 1) + 2) *
        ((listBitEnc nat2Enc xs).length + xs.length * (W + 1) + 1) ∧
    tmMergeSortNatPair.spaceOf xs ≤ 12 * (listBitEnc nat2Enc xs).length + 25 := by
  set ys := xs.map (fun p => (p.1, natEnc p.2))
  have hlen : ys.length = xs.length := List.length_map ..
  have henc : (recListEnc ys).length = (listBitEnc nat2Enc xs).length := by
    rw [listBitEnc_nat2Enc_eq_recListEnc]
  have hmax : maxKeyBitsRec ys ≤ W := by
    apply foldl_max_le _ (Nat.zero_le W)
    intro r hr
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    exact hW p hp
  constructor
  · change tmMergeSortRec.timeOf ys ≤ _
    have ht := tmMergeSortRec_timeOf_le ys
    rw [hlen, henc] at ht
    have hmul : xs.length * (maxKeyBitsRec ys + 1) ≤ xs.length * (W + 1) :=
      Nat.mul_le_mul_left xs.length (by omega)
    exact le_trans ht (Nat.mul_le_mul_left _ (by omega))
  · change tmMergeSortRec.spaceOf ys ≤ _
    have hs := tmMergeSortRec_spaceOf_le ys
    rwa [henc] at hs

attribute [irreducible] tmMergeSortNatPair

/-! ### Pure Sparse Logarithm Polynomial `logProdModQ` and Exact Algebraic Bridge -/

/-- Inner stream step for one prime `p`: emits `[(r * fp, (q - r⁻¹ mod q) % q)]` and increments `r`. -/
def logProdPrimeStepFn (a : (ℕ × (ℕ × ℕ)) × Unit) : List (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) :=
  let q := a.1.1; let fp := a.1.2.1; let r := a.1.2.2
  ([(r * fp, (q - natPowMod r (q - 2) q) % q)], (q, (fp, r + 1)))

/-- Records generated for a single prime `p` (`1 ≤ r ≤ D / logApprox L T p`). -/
def logProdRecsForPrime (L T D q p : ℕ) : List (ℕ × ℕ) :=
  let fp := logApprox L T p
  let cnt := if fp = 0 ∨ q = 0 then 0 else D / fp
  (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).2

lemma listScanRev_logProdPrimeStepFn (q fp : ℕ) :
    ∀ (cnt r : ℕ),
      (listScanRev logProdPrimeStepFn (q, (fp, r)) (List.replicate cnt ())).1 = (q, (fp, r + cnt)) ∧
      (listScanRev logProdPrimeStepFn (q, (fp, r)) (List.replicate cnt ())).2.reverse =
        (List.range cnt).map (fun i => ((r + i) * fp, (q - natPowMod (r + i) (q - 2) q) % q))
  | 0, r => by simp [listScanRev]
  | cnt + 1, r => by
    rw [List.replicate_succ, listScanRev]
    dsimp only [logProdPrimeStepFn]
    have ih := listScanRev_logProdPrimeStepFn q fp cnt (r + 1)
    constructor
    · rw [ih.1]; congr 1; congr 1; omega
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, ih.2,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [add_zero]
      congr 1; apply List.map_congr_left; intro i _
      dsimp only [Function.comp_apply]
      have h1 : r + 1 + i = r + (i + 1) := by omega
      rw [h1]

lemma logProdRecsForPrime_perm (L T D q p : ℕ) :
    (logProdRecsForPrime L T D q p).Perm
      ((List.range (if logApprox L T p = 0 ∨ q = 0 then 0 else D / logApprox L T p)).map
        (fun i => ((i + 1) * logApprox L T p, (q - natPowMod (i + 1) (q - 2) q) % q))) := by
  unfold logProdRecsForPrime
  set fp := logApprox L T p
  set cnt := if fp = 0 ∨ q = 0 then 0 else D / fp
  have h := (listScanRev_logProdPrimeStepFn q fp cnt 1).2
  have h1 : (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).2.Perm
      (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).2.reverse :=
    (List.reverse_perm _).symm
  rw [h] at h1
  refine h1.trans (List.Perm.of_eq ?_)
  apply List.map_congr_left; intro i _; simp [add_comm]

lemma logProdRecsForPrime_length (L T D q p : ℕ) :
    (logProdRecsForPrime L T D q p).length =
      if logApprox L T p = 0 ∨ q = 0 then 0 else D / logApprox L T p := by
  simpa using (logProdRecsForPrime_perm L T D q p).length_eq

lemma logProdRecsForPrime_mem_bd {L T D q p : ℕ} (hq : 1 ≤ q) {r : ℕ × ℕ}
    (hr : r ∈ logProdRecsForPrime L T D q p) : r.1 ≤ D ∧ r.2 < q := by
  have hmem := (logProdRecsForPrime_perm L T D q p).mem_iff.mp hr
  rcases List.mem_map.mp hmem with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  split_ifs at hi with h0
  · omega
  · push Not at h0
    have hmul : (i + 1) * logApprox L T p ≤ (D / logApprox L T p) * logApprox L T p :=
      Nat.mul_le_mul_right _ (by omega)
    exact ⟨le_trans hmul (Nat.div_mul_le_self D _), Nat.mod_lt _ (by omega)⟩

/-- Outer stream step over `primes`: emits `logProdRecsForPrime L T D q p` and preserves `(L, (T, (D, q)))`. -/
def logProdAllPrimesStepFn (a : (ℕ × (ℕ × (ℕ × ℕ))) × ℕ) :
    List (ℕ × ℕ) × (ℕ × (ℕ × (ℕ × ℕ))) :=
  (logProdRecsForPrime a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2, a.1)

def logProdPrimeRecs (L T D q : ℕ) (primes : List ℕ) : List (ℕ × ℕ) :=
  (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2

lemma listScanRev_logProdAllPrimes (L T D q : ℕ) (primes : List ℕ) :
    (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).1 = (L, (T, (D, q))) ∧
    (logProdPrimeRecs L T D q primes).Perm ((primes.map (logProdRecsForPrime L T D q)).flatten) := by
  induction primes with
  | nil => simp [logProdPrimeRecs, listScanRev]
  | cons p ps ih =>
    unfold logProdPrimeRecs at ih ⊢
    rw [listScanRev]
    dsimp only [logProdAllPrimesStepFn]
    refine ⟨ih.1, ?_⟩
    rw [List.map_cons, List.flatten_cons]
    exact (List.perm_append_comm).trans (List.Perm.append_left _ ih.2)

/-- Zero sentinels `[(0, 0), (1, 0), ..., (D, 0)]` generated by streaming `D + 1` units. -/
def zeroSentStepFn (a : ℕ × Unit) : List (ℕ × ℕ) × ℕ :=
  ([(a.1, 0)], a.1 + 1)

def zeroSentinels (D : ℕ) : List (ℕ × ℕ) :=
  (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ())).2

lemma listScanRev_zeroSentStepFn :
    ∀ (cnt i : ℕ),
      (listScanRev zeroSentStepFn i (List.replicate cnt ())).1 = i + cnt ∧
      (listScanRev zeroSentStepFn i (List.replicate cnt ())).2.reverse =
        (List.range cnt).map (fun j => (i + j, 0))
  | 0, i => by simp [listScanRev]
  | cnt + 1, i => by
    rw [List.replicate_succ, listScanRev]
    dsimp only [zeroSentStepFn]
    have ih := listScanRev_zeroSentStepFn cnt (i + 1)
    constructor
    · rw [ih.1]; omega
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, ih.2,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [add_zero]
      congr 1; apply List.map_congr_left; intro j _
      dsimp only [Function.comp_apply]; congr 1; omega

lemma zeroSentinels_perm (D : ℕ) :
    (zeroSentinels D).Perm ((List.range (D + 1)).map (fun j => (j, 0))) := by
  unfold zeroSentinels
  have h := (listScanRev_zeroSentStepFn (D + 1) 0).2
  have h1 : (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ())).2.Perm
      (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ())).2.reverse := (List.reverse_perm _).symm
  rw [h] at h1
  refine h1.trans (List.Perm.of_eq ?_)
  apply List.map_congr_left; intro j _; simp

lemma zeroSentinels_length (D : ℕ) : (zeroSentinels D).length = D + 1 := by
  simpa using (zeroSentinels_perm D).length_eq

/-- Single-pass sorted collision collapser step modulo `q`.
State `(q, (curKey, acc))`: emits `[]` when `k = curKey`, or `[acc]` when `k ≠ curKey`. -/
def collapseStepFn (a : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) : List ℕ × (ℕ × (ℕ × ℕ)) :=
  let q := a.1.1; let curKey := a.1.2.1; let acc := a.1.2.2
  let k := a.2.1; let v := a.2.2
  if k = curKey then ([], (q, (curKey, (acc + v) % q)))
  else ([acc], (q, (k, v % q)))

/-- Collapse sorted `(key, val)` pairs covering `[0, D]` into a dense length-`(D + 1)` list mod `q`. -/
def collapseSortedModQ (q D : ℕ) (rs : List (ℕ × ℕ)) : List ℕ :=
  (listScanRev collapseStepFn (q, (0, 0)) (rs ++ [(D + 1, 0)])).2.reverse

/-- Dense length-`(D + 1)` coefficient list of `logProd primes.toFinset (logApprox L T) D` mod `q`. -/
def logProdModQ (L T D q : ℕ) (primes : List ℕ) : List ℕ :=
  let primeRecs := logProdPrimeRecs L T D q primes
  let allRecs := zeroSentinels D ++ primeRecs
  let sorted := mergeSortNatPair allRecs
  collapseSortedModQ q D sorted

lemma collapseStepFn_run (q : ℕ) (hq : 1 ≤ q) :
    ∀ (rs : List (ℕ × ℕ)) (D cur acc : ℕ),
      acc < q → cur ≤ D →
      rs.Pairwise (fun a b => a.1 ≤ b.1) →
      (∀ r ∈ rs, cur ≤ r.1 ∧ r.1 ≤ D) →
      (∀ i, cur < i → i ≤ D → ∃ r ∈ rs, r.1 = i) →
      (listScanRev collapseStepFn (q, (cur, acc)) (rs ++ [(D + 1, 0)])).2.reverse =
        (List.range (D + 1 - cur)).map (fun off =>
          let i := cur + off
          ((if off = 0 then acc else 0) + ((rs.filter (fun r => r.1 == i)).map Prod.snd).sum) % q) := by
  intro rs
  induction rs with
  | nil =>
    intro D cur acc hacc hcur _ _ hcov
    have hcurD : cur = D := by
      by_contra hne
      rcases hcov D (by omega) le_rfl with ⟨_, hmem, _⟩
      simp at hmem
    subst cur
    have hne : D + 1 ≠ D := by omega
    simp only [List.nil_append, listScanRev, collapseStepFn, hne, ↓reduceIte,
      List.reverse_singleton, show D + 1 - D = 1 by omega,
      List.range_one, List.map_singleton, List.filter_nil, List.map_nil, List.sum_nil,
      add_zero, Nat.mod_eq_of_lt hacc]
  | cons r rest ih =>
    intro D cur acc hacc hcur hpw hbd hcov
    rw [List.cons_append, listScanRev]
    have hr_bd := hbd r (List.mem_cons_self ..)
    have hpw_cons := List.pairwise_cons.mp hpw
    by_cases hrc : r.1 = cur
    · simp only [collapseStepFn, hrc, ↓reduceIte, List.append_nil]
      have hacc' : (acc + r.2) % q < q := Nat.mod_lt _ (by omega)
      have hbd' : ∀ x ∈ rest, cur ≤ x.1 ∧ x.1 ≤ D := fun x hx => hbd x (List.mem_cons_of_mem r hx)
      have hcov' : ∀ i, cur < i → i ≤ D → ∃ x ∈ rest, x.1 = i := by
        intro i hi1 hi2
        rcases hcov i hi1 hi2 with ⟨x, hx, hxi⟩
        rcases List.mem_cons.mp hx with rfl | hrest
        · omega
        · exact ⟨x, hrest, hxi⟩
      rw [ih D cur ((acc + r.2) % q) hacc' hcur hpw_cons.2 hbd' hcov']
      apply List.map_congr_left
      intro off _
      by_cases hoff : off = 0
      · subst hoff
        simp only [↓reduceIte, add_zero, List.filter_cons, hrc, beq_self_eq_true,
          List.map_cons, List.sum_cons]
        rw [Nat.mod_add_mod, add_assoc]
      · simp only [hoff, ↓reduceIte, zero_add, List.filter_cons]
        have hne : (r.1 == cur + off) = false := by rw [beq_eq_false_iff_ne]; omega
        simp [hne]
    · have hr_gt : cur < r.1 := by omega
      have hcur_lt_D : cur < D := by omega
      have hr_eq : r.1 = cur + 1 := by
        rcases hcov (cur + 1) (by omega) (by omega) with ⟨x, hx, hx1⟩
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact hx1
        · have hle := hpw_cons.1 x hrest; omega
      simp only [collapseStepFn, hrc, ↓reduceIte, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      rw [hr_eq]
      have hacc' : r.2 % q < q := Nat.mod_lt _ (by omega)
      have hbd' : ∀ x ∈ rest, cur + 1 ≤ x.1 ∧ x.1 ≤ D := by
        intro x hx
        exact ⟨by have := hpw_cons.1 x hx; omega, (hbd x (List.mem_cons_of_mem r hx)).2⟩
      have hcov' : ∀ i, cur + 1 < i → i ≤ D → ∃ x ∈ rest, x.1 = i := by
        intro i hi1 hi2
        rcases hcov i (by omega) hi2 with ⟨x, hx, hxi⟩
        rcases List.mem_cons.mp hx with rfl | hrest
        · omega
        · exact ⟨x, hrest, hxi⟩
      rw [ih D (cur + 1) (r.2 % q) hacc' (by omega) hpw_cons.2 hbd' hcov']
      have hrange : D + 1 - cur = (D + 1 - (cur + 1)) + 1 := by omega
      rw [hrange, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · have hfilt0 : ((r :: rest).filter (fun x => x.1 == cur + 0)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp only [beq_iff_eq, add_zero]
          rcases List.mem_cons.mp hx with rfl | hrest
          · omega
          · have := hbd' x hrest; omega
        rw [ite_eq_left rfl, hfilt0]
        simp [Nat.mod_eq_of_lt hacc]
      · apply List.map_congr_left
        intro off _
        dsimp only [Function.comp_apply]
        have hne0 : off + 1 ≠ 0 := by omega
        have hcur_eq : cur + (off + 1) = cur + 1 + off := by omega
        rw [ite_eq_right hne0, zero_add, hcur_eq]
        by_cases hoff : off = 0
        · subst hoff
          simp only [↓reduceIte, add_zero, List.filter_cons, hr_eq, beq_self_eq_true,
            List.map_cons, List.sum_cons]
          rw [Nat.mod_add_mod]
        · simp only [hoff, ↓reduceIte, zero_add, List.filter_cons]
          have hne : (r.1 == cur + 1 + off) = false := by rw [beq_eq_false_iff_ne]; omega
          simp [hne]

lemma logProdModQ_eq_map {L T D q : ℕ} (hq : 1 ≤ q) (primes : List ℕ) :
    logProdModQ L T D q primes =
      (List.range (D + 1)).map (fun i =>
        (((logProdPrimeRecs L T D q primes).filter (fun r => r.1 == i)).map Prod.snd).sum % q) := by
  unfold logProdModQ collapseSortedModQ
  set primeRecs := logProdPrimeRecs L T D q primes
  set allRecs := zeroSentinels D ++ primeRecs
  set sorted := mergeSortNatPair allRecs
  have hperm : sorted.Perm allRecs := mergeSortNatPair_perm allRecs
  have hbd : ∀ r ∈ sorted, 0 ≤ r.1 ∧ r.1 ≤ D := by
    intro r hr
    have hm := hperm.mem_iff.mp hr
    rcases List.mem_append.mp hm with hsent | hpr
    · have hm' := (zeroSentinels_perm D).mem_iff.mp hsent
      rcases List.mem_map.mp hm' with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj; omega
    · have hm' := (listScanRev_logProdAllPrimes L T D q primes).2.mem_iff.mp hpr
      rcases List.mem_flatten.mp hm' with ⟨l, hl, hrl⟩
      rcases List.mem_map.mp hl with ⟨p, _, rfl⟩
      exact ⟨Nat.zero_le _, (logProdRecsForPrime_mem_bd hq hrl).1⟩
  have hcov : ∀ i, 0 < i → i ≤ D → ∃ r ∈ sorted, r.1 = i := by
    intro i _ hiD
    have hmem_range : (i, 0) ∈ (List.range (D + 1)).map (fun j => (j, 0)) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
    have hmem_sent : (i, 0) ∈ zeroSentinels D := (zeroSentinels_perm D).mem_iff.mpr hmem_range
    exact ⟨(i, 0), hperm.mem_iff.mpr (List.mem_append_left _ hmem_sent), rfl⟩
  rw [collapseStepFn_run q hq sorted D 0 0 (by omega) (Nat.zero_le _)
    (mergeSortNatPair_sorted allRecs) hbd hcov]
  simp only [Nat.sub_zero, zero_add]
  apply List.map_congr_left
  intro i _
  have h0 : (if i = 0 then 0 else 0) = 0 := by split_ifs <;> rfl
  rw [h0, zero_add]
  have hpf : (sorted.filter (fun r => r.1 == i)).Perm (allRecs.filter (fun r => r.1 == i)) :=
    hperm.filter _
  have hsum_eq : ((sorted.filter (fun r => r.1 == i)).map Prod.snd).sum =
      ((allRecs.filter (fun r => r.1 == i)).map Prod.snd).sum :=
    (hpf.map Prod.snd).sum_eq
  rw [hsum_eq]
  dsimp only [allRecs]
  rw [List.filter_append, List.map_append, List.sum_append]
  have hsent_zero : (((zeroSentinels D).filter (fun r => r.1 == i)).map Prod.snd).sum = 0 := by
    have hpf2 := ((zeroSentinels_perm D).filter (fun r => r.1 == i)).map Prod.snd
    rw [hpf2.sum_eq]
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
    rcases List.mem_map.mp (List.mem_filter.mp hr).1 with ⟨j, _, rfl⟩
    rfl
  rw [hsent_zero, zero_add]

lemma logProdModQ_length {L T D q : ℕ} (hq : 1 ≤ q) (primes : List ℕ) :
    (logProdModQ L T D q primes).length = D + 1 := by
  rw [logProdModQ_eq_map hq primes, List.length_map, List.length_range]

lemma logProdModQ_mem_lt {L T D q : ℕ} (hq : 1 ≤ q) (primes : List ℕ) {c : ℕ}
    (hc : c ∈ logProdModQ L T D q primes) : c < q := by
  rw [logProdModQ_eq_map hq primes] at hc
  rcases List.mem_map.mp hc with ⟨_, _, rfl⟩
  exact Nat.mod_lt _ (by omega)

/-- Exact polynomial bridge: `listToPoly q (logProdModQ L T D q primes)` equals
`truncPoly (D + 1) (logProd primes.toFinset (logApprox L T) D)` over `ZMod q`! -/
theorem listToPoly_logProdModQ {L T D q : ℕ} [Fact q.Prime] (hDq : D < q)
    {primes : List ℕ} (hnodup : primes.Nodup)
    (hpos : ∀ p ∈ primes, 1 ≤ logApprox L T p) :
    listToPoly q (logProdModQ L T D q primes) =
      truncPoly (D + 1) (logProd (q := q) primes.toFinset (logApprox L T) D) := by
  have hqp : q.Prime := Fact.out
  have hq : 1 ≤ q := hqp.one_lt.le
  ext i
  rw [coeff_listToPoly, coeff_truncPoly, logProdModQ_eq_map hq primes]
  by_cases hi : i < D + 1
  · rw [ite_eq_left hi]
    have hi_len : i < ((List.range (D + 1)).map (fun i =>
        (((logProdPrimeRecs L T D q primes).filter (fun r => r.1 == i)).map Prod.snd).sum % q)).length := by
      simpa using hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some,
      List.getElem_map, List.getElem_range, ZMod.natCast_mod]
    have hperm_all := (listScanRev_logProdAllPrimes L T D q primes).2
    have hsum_perm : (((logProdPrimeRecs L T D q primes).filter (fun r => r.1 == i)).map Prod.snd).sum =
        ((((primes.map (logProdRecsForPrime L T D q)).flatten).filter (fun r => r.1 == i)).map Prod.snd).sum :=
      ((hperm_all.filter _).map Prod.snd).sum_eq
    rw [hsum_perm, List.filter_flatten, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    push_cast
    -- Compare against `coeff i (logProd primes.toFinset (logApprox L T) D)`
    unfold logProd
    rw [Polynomial.coeff_neg, Polynomial.finsetSum_coeff, ← Finset.sum_neg_distrib]
    rw [List.sum_toFinset _ hnodup]
    rw [List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp_mem
    have hfp_pos : 1 ≤ logApprox L T p := hpos p hp_mem
    have hfp0 : ¬ (logApprox L T p = 0 ∨ q = 0) := by omega
    dsimp only [Function.comp_apply]
    have hperm_p := logProdRecsForPrime_perm L T D q p
    rw [ite_eq_right hfp0] at hperm_p
    have hsum_p : (((logProdRecsForPrime L T D q p).filter (fun r => r.1 == i)).map Prod.snd).sum =
        ((((List.range (D / logApprox L T p)).map (fun j =>
          ((j + 1) * logApprox L T p, (q - natPowMod (j + 1) (q - 2) q) % q))).filter
            (fun r => r.1 == i)).map Prod.snd).sum :=
      ((hperm_p.filter _).map Prod.snd).sum_eq
    rw [hsum_p]
    -- Convert RHS `-(∑ r ∈ Icc 1 D, ...)` into sum over `Finset.range (D / fp)`!
    rw [Polynomial.finsetSum_coeff, ← Finset.sum_neg_distrib]
    -- Re-index `List.range (D / fp)` as `Finset.range (D / fp)`
    have hfilt_sum : ∀ (xs : List ℕ) (g : ℕ → ℕ × ℕ),
        ((((xs.map g).filter (fun r => r.1 == i)).map Prod.snd).sum : ℕ) =
          (xs.map (fun j => if (g j).1 = i then (g j).2 else 0)).sum := by
      intro xs g; induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hgx : (g x).1 = i
        · simp [hgx, ih]
        · have hbf : ((g x).1 == i) = false := beq_eq_false_iff_ne.mpr hgx
          simp [hgx, hbf, ih]
    rw [hfilt_sum]
    rw [show (((List.range (D / logApprox L T p)).map (fun j =>
        if (j + 1) * logApprox L T p = i then (q - natPowMod (j + 1) (q - 2) q) % q else 0)).sum : ZMod q) =
        ∑ j ∈ Finset.range (D / logApprox L T p),
          ((if (j + 1) * logApprox L T p = i then (q - natPowMod (j + 1) (q - 2) q) % q else 0 : ℕ) : ZMod q) by
      rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range, Nat.cast_sum]]
    -- Split `Finset.Icc 1 D` into `r ≤ D / fp` and `r > D / fp` (where `r * fp > D ≥ i`, so coeff is 0)
    have hsum_cast : ∑ j ∈ Finset.range (D / logApprox L T p),
        ((if (j + 1) * logApprox L T p = i then (q - natPowMod (j + 1) (q - 2) q) % q else 0 : ℕ) : ZMod q) =
        ∑ r ∈ Finset.Icc 1 (D / logApprox L T p),
          -(C (((r : ℕ) : ZMod q)⁻¹) * (X : Polynomial (ZMod q)) ^ (r * logApprox L T p)).coeff i := by
      refine Finset.sum_nbij' (fun j => j + 1) (fun r => r - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro j _; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases heq : (j + 1) * logApprox L T p = i
        · rw [ite_eq_left heq, ite_eq_left heq.symm]
          have hr1 : 1 ≤ j + 1 := by omega
          have hr_le_D : j + 1 ≤ D := le_trans (by omega : j + 1 ≤ D / logApprox L T p) (Nat.div_le_self D _)
          have hrq : j + 1 < q := by omega
          have hpow_lt : natPowMod (j + 1) (q - 2) q < q := by
            rw [natPowMod_eq_pow_mod hqp.ne_zero]; exact Nat.mod_lt _ (by omega)
          rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt hpow_lt), ZMod.natCast_self, zero_sub,
            natPowMod_fermat_inv hr1 hrq]
        · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq)]; simp
    rw [hsum_cast]
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self D _))
    intro r hr hnot
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_Icc] at hnot
    have hr_gt : D / logApprox L T p < r := by omega
    have hmul_gt : D < r * logApprox L T p := by
      have h1 : D / logApprox L T p + 1 ≤ r := by omega
      have h2 := Nat.mul_le_mul_right (logApprox L T p) h1
      have h3 : D < (D / logApprox L T p + 1) * logApprox L T p := by
        have := Nat.div_add_mod D (logApprox L T p)
        have hmod := Nat.mod_lt D (by omega : 0 < logApprox L T p)
        nlinarith
      omega
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega), neg_zero]
  · rw [ite_eq_right hi]
    have hge : ((List.range (D + 1)).map (fun i =>
        (((logProdPrimeRecs L T D q primes).filter (fun r => r.1 == i)).map Prod.snd).sum % q)).length ≤ i := by
      simp only [List.length_map, List.length_range]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

/-- Truncating `logProd` at `D + 1` leaves `newtonExp` unchanged on coefficients `0, ..., D`,
so `newtonExp (truncPoly (D + 1) (logProd S f D)) k` matches `∏_{p ∈ S} (1 - X^{f(p)})` up to degree `D`! -/
theorem newtonExp_truncPoly_logProd_eq_prod {q : ℕ} [Fact q.Prime] (S : Finset ℕ) (f : ℕ → ℕ)
    (hf_pos : ∀ p ∈ S, 1 ≤ f p) {D k : ℕ} (hDk : D + 1 ≤ 2 ^ k) (hkq : 2 ^ k ≤ q) :
    ∀ i ≤ D, (newtonExp (truncPoly (D + 1) (logProd (q := q) S f D)) k).coeff i =
      (∏ p ∈ S, (1 - (X : Polynomial (ZMod q)) ^ f p)).coeff i := by
  have hDq : D < q := by omega
  set h := logProd (q := q) S f D
  set hT := truncPoly (D + 1) h
  have hh0 : h.coeff 0 = 0 := logProd_coeff_zero S f D hf_pos
  have hhT0 : hT.coeff 0 = 0 := by rw [coeff_truncPoly, ite_eq_left (by omega)]; exact hh0
  rcases newtonExp_spec hhT0 k hkq with ⟨hG10, hode1⟩
  rcases newtonExp_spec hh0 k hkq with ⟨hG20, hode2⟩
  have hderiv_dvd : (X : Polynomial (ZMod q)) ^ D ∣ (Polynomial.derivative h - Polynomial.derivative hT) := by
    rw [← map_sub]
    have hsub := X_pow_dvd_sub_truncPoly (D + 1) h
    simpa using X_pow_dvd_derivative hsub
  have hode1' : (X : Polynomial (ZMod q)) ^ D ∣
      (Polynomial.derivative (newtonExp hT k) - newtonExp hT k * Polynomial.derivative h) := by
    have h1 : (X : Polynomial (ZMod q)) ^ D ∣
        (Polynomial.derivative (newtonExp hT k) - newtonExp hT k * Polynomial.derivative hT) :=
      (pow_dvd_pow X (by omega : D ≤ 2 ^ k - 1)).trans hode1
    have h2 : (X : Polynomial (ZMod q)) ^ D ∣
        (newtonExp hT k * (Polynomial.derivative h - Polynomial.derivative hT)) :=
      dvd_mul_of_dvd_right hderiv_dvd _
    have hsub := dvd_sub h1 h2
    convert hsub using 1; ring
  have hode2' : (X : Polynomial (ZMod q)) ^ D ∣
      (Polynomial.derivative (newtonExp h k) - newtonExp h k * Polynomial.derivative h) :=
    (pow_dvd_pow X (by omega : D ≤ 2 ^ k - 1)).trans hode2
  intro i hi
  rw [truncated_ode_unique hDq hG10 hG20 hode1' hode2' i hi]
  exact newtonExp_logProd_eq_prod S f hf_pos hDk hkq i hi

/-! ### FinTM2 Compilation of `logProdModQ` (`tmLogProdModQ`) -/

private abbrev LPPrimeSt := ℕ × (ℕ × ℕ)
private abbrev lpPrimeArgEnc : (LPPrimeSt × Unit) → List Bool := pairBitEnc nat3Enc unitEnc

private noncomputable def tmLPPrimePow (M : MulSpec) :
    TM2Spec lpPrimeArgEnc natEnc (fun a => natPowMod a.1.2.2 (a.1.1 - 2) a.1.1) :=
  let mSt := TM2Spec.fst nat3Enc unitEnc
  let mQ := TM2Spec.comp mSt (TM2Spec.fst natEnc nat2Enc)
  let mR := TM2Spec.comp (TM2Spec.comp mSt (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mQ2 := TM2Spec.comp (TM2Spec.pair mQ (TM2Spec.const lpPrimeArgEnc natEnc 2)) tmNatSub
  let mRaw := TM2Spec.comp (TM2Spec.pair mR (TM2Spec.pair mQ2 mQ)) (tmNatPowMod M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLPPrimePow_cost (M : MulSpec) (a : LPPrimeSt × Unit) :
    let q := a.1.1; let fp := a.1.2.1; let r := a.1.2.2
    let W := (natEnc q).length + (natEnc fp).length + (natEnc r).length + 4
    (tmLPPrimePow M).timeOf a ≤ 5 * 10 ^ 15 * (W * mulTimeBound M (2 * W) + W ^ 3) ∧
    (tmLPPrimePow M).spaceOf a ≤ 6 * mulSpace M (2 * W) + 12 * 10 ^ 5 * W := by
  rcases a with ⟨⟨q, fp, r⟩, ⟨⟩⟩
  dsimp only
  set W := (natEnc q).length + (natEnc fp).length + (natEnc r).length + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ mulTimeBound M (2 * W) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have h2L : (natEnc 2).length = 2 := by decide
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hrW : (natEnc r).length ≤ W := by dsimp only [W]; omega
  have hStL : (nat3Enc (q, (fp, r))).length ≤ 4 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd, W]; omega
  have hStLp : (pairBitEnc natEnc nat2Enc (q, (fp, r))).length ≤ 4 * W := hStL
  have hInL : (lpPrimeArgEnc ((q, (fp, r)), ())).length ≤ 9 * W := by rw [pairBitEnc_length]; simp only [unitEnc, List.length_nil]; omega
  have hInLp : (pairBitEnc nat3Enc unitEnc ((q, (fp, r)), ())).length ≤ 9 * W := hInL
  have hFprL : (nat2Enc (fp, r)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, W]; omega
  have hFprLp : (pairBitEnc natEnc natEnc (fp, r)).length ≤ 3 * W := hFprL
  have hStT : (TM2Spec.fst nat3Enc unitEnc).timeOf ((q, (fp, r)), ()) ≤ 120 * W := by simp only [tm2Spec_fst_timeOf, unitEnc, List.length_nil]; omega
  have hStS : (TM2Spec.fst nat3Enc unitEnc).spaceOf ((q, (fp, r)), ()) ≤ 60 * W := by simp only [tm2Spec_fst_spaceOf, unitEnc, List.length_nil]; omega
  have hQ2L : (natEnc (q - 2)).length ≤ W := le_trans (natEnc_length_sub_le q 2) hqW
  have hPowL : (natEnc (natPowMod r (q - 2) q)).length ≤ W := by
    by_cases hq0 : q = 0
    · subst hq0; simp [natPowMod]; dsimp only [W]; omega
    · rw [natPowMod_eq_pow_mod (by omega)]
      exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) hqW
  have hPowT : (tmNatPowMod M).timeOf (r, (q - 2, q)) ≤ 10 ^ 15 * (W * mulTimeBound M (2 * W) + W ^ 3) := by
    have h := tmNatPowMod_timeOf_le M (r, (q - 2, q)); dsimp only [Prod.fst, Prod.snd] at h
    have hE : (natEnc (q - 2)).length + 1 ≤ W := by have := natEnc_length_sub_le q 2; dsimp only [W]; omega
    have hB1 : (natEnc q).length + (natEnc (q - 2)).length + 1 ≤ 2 * W := by have := natEnc_length_sub_le q 2; dsimp only [W]; omega
    have hB2 : (natEnc r).length + (natEnc (q - 2)).length + (natEnc q).length + 1 ≤ 2 * W := by have := natEnc_length_sub_le q 2; dsimp only [W]; omega
    have hM1 : mulTimeBound M (2 * (natEnc q).length) ≤ mulTimeBound M (2 * W) := mulTimeBound_mono M (by dsimp only [W]; omega)
    have hP1 : ((natEnc (q - 2)).length + 1) * mulTimeBound M (2 * (natEnc q).length) ≤ W * mulTimeBound M (2 * W) := Nat.mul_le_mul hE hM1
    have hP2 : ((natEnc (q - 2)).length + 1) * ((natEnc q).length + (natEnc (q - 2)).length + 1) ^ 2 ≤ 4 * W ^ 3 := by
      have ha : ((natEnc q).length + (natEnc (q - 2)).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
        calc _ ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left hB1 2
          _ = 4 * W ^ 2 := by ring
      calc _ ≤ W * (4 * W ^ 2) := Nat.mul_le_mul hE ha
        _ = 4 * W ^ 3 := by ring
    have hP3 : ((natEnc r).length + (natEnc (q - 2)).length + (natEnc q).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      calc _ ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left hB2 2
        _ = 4 * W ^ 2 := by ring
    nlinarith only [h, hP1, hP2, hP3, hE, hW4, hWleW2, hW2leW3, hM0]
  have hPowS : (tmNatPowMod M).spaceOf (r, (q - 2, q)) ≤ 2 * mulSpace M (2 * W) + 10 ^ 6 * W := by
    have h := tmNatPowMod_spaceOf_le M (r, (q - 2, q)); dsimp only [Prod.fst, Prod.snd] at h
    have hB2 : (natEnc r).length + (natEnc (q - 2)).length + (natEnc q).length + 1 ≤ 2 * W := by have := natEnc_length_sub_le q 2; dsimp only [W]; omega
    have hM1 : mulSpace M (2 * (natEnc q).length) ≤ mulSpace M (2 * W) := mulSpace_mono M (by dsimp only [W]; omega)
    dsimp only [mulSpace] at hM1
    exact le_trans h (by linarith only [hB2, hM1, hW4])
  dsimp only [tmLPPrimePow, TM2Spec.weaken]
  constructor
  · have hQT := comp_t _ (TM2Spec.fst natEnc nat2Enc) ((q, (fp, r)), ()) hStT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hFPRT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((q, (fp, r)), ()) hStT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hRT := comp_t _ (TM2Spec.snd natEnc natEnc) ((q, (fp, r)), ()) hFPRT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hC2T : (TM2Spec.const lpPrimeArgEnc natEnc 2).timeOf ((q, (fp, r)), ()) ≤ 100 * W := by simp only [tm2Spec_const_timeOf]; omega
    have hPQ2 := pair_t _ (TM2Spec.const lpPrimeArgEnc natEnc 2) ((q, (fp, r)), ()) hQT hC2T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h2L]; omega)
    have hQ2T := comp_t _ tmNatSub ((q, (fp, r)), ()) hPQ2 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatSub_timeOf_le (q, 2)) (l := 16 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h2L]; omega)
    have hQ2Q := pair_t _ _ ((q, (fp, r)), ()) hQ2T hQT (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hPowIn := pair_t _ _ ((q, (fp, r)), ()) hRT hQ2Q (l := 18 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hAll := comp_t _ (tmNatPowMod M) ((q, (fp, r)), ()) hPowIn (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hPowT) (l := 20 * W)
      (by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll; rw [h2L] at hAll
    exact le_trans hAll (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, hqW])
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc nat2Enc) ((q, (fp, r)), ()) hStS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 18 * W) (s := 100 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hFPRS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((q, (fp, r)), ()) hStS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 18 * W) (s := 100 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hRS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q, (fp, r)), ()) hFPRS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 18 * W) (s := 150 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hC2S : (TM2Spec.const lpPrimeArgEnc natEnc 2).spaceOf ((q, (fp, r)), ()) ≤ 100 * W := by simp only [tm2Spec_const_spaceOf, h2L]; omega
    have hPQ2 := pair_s_flat _ (TM2Spec.const lpPrimeArgEnc natEnc 2) ((q, (fp, r)), ()) hQS hC2S (l := 14 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h2L]; omega) (by omega) (by omega)
    have hQ2S := comp_s_flat _ tmNatSub ((q, (fp, r)), ()) hPQ2 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatSub_spaceOf_le (q, 2)) (l := 16 * W) (s := 300 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h2L]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h2L]; omega)
    have hQ2Q := pair_s_flat _ _ ((q, (fp, r)), ()) hQ2S hQS (l := 14 * W) (s := 400 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hPowIn := pair_s_flat _ _ ((q, (fp, r)), ()) hRS hQ2Q (l := 18 * W) (s := 500 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hAll := comp_s_flat _ (tmNatPowMod M) ((q, (fp, r)), ()) hPowIn (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hPowS) (l := 20 * W)
      (s := 6 * mulSpace M (2 * W) + 12 * 10 ^ 5 * W)
      (by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmLPPrimePow

private noncomputable def tmLPPrimeRec (M : MulSpec) :
    TM2Spec lpPrimeArgEnc nat2Enc
      (fun a => (a.1.2.2 * a.1.2.1, (a.1.1 - natPowMod a.1.2.2 (a.1.1 - 2) a.1.1) % a.1.1)) :=
  let mSt := TM2Spec.fst nat3Enc unitEnc
  let mQ := TM2Spec.comp mSt (TM2Spec.fst natEnc nat2Enc)
  let mFPR := TM2Spec.comp mSt (TM2Spec.snd natEnc nat2Enc)
  let mFP := TM2Spec.comp mFPR (TM2Spec.fst natEnc natEnc)
  let mR := TM2Spec.comp mFPR (TM2Spec.snd natEnc natEnc)
  let mKey := TM2Spec.comp (TM2Spec.pair mR mFP) (tmNatMul M)
  let mVal := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mQ (tmLPPrimePow M)) tmNatSub) mQ) tmNatMod
  let mRaw := TM2Spec.pair mKey mVal
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmLPPrimeStep (M : MulSpec) :
    TM2Spec lpPrimeArgEnc (pairBitEnc (listBitEnc nat2Enc) nat3Enc) logProdPrimeStepFn :=
  let mSt := TM2Spec.fst nat3Enc unitEnc
  let mQ := TM2Spec.comp mSt (TM2Spec.fst natEnc nat2Enc)
  let mFPR := TM2Spec.comp mSt (TM2Spec.snd natEnc nat2Enc)
  let mFP := TM2Spec.comp mFPR (TM2Spec.fst natEnc natEnc)
  let mR := TM2Spec.comp mFPR (TM2Spec.snd natEnc natEnc)
  let mR1 := TM2Spec.comp (TM2Spec.pair mR (TM2Spec.const lpPrimeArgEnc natEnc 1)) tmNatAdd
  let mNextSt := TM2Spec.pair mQ (TM2Spec.pair mFP mR1)
  let mEmit := TM2Spec.comp (tmLPPrimeRec M) (tmSingleton nat2Enc)
  let mRaw := TM2Spec.pair mEmit mNextSt
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLPPrimeRec_cost (M : MulSpec) (a : LPPrimeSt × Unit) :
    let q := a.1.1; let fp := a.1.2.1; let r := a.1.2.2
    let W := (natEnc q).length + (natEnc fp).length + (natEnc r).length + 4
    (tmLPPrimeRec M).timeOf a ≤ 2 * 10 ^ 17 * (W * mulTimeBound M (2 * W) + W ^ 3) ∧
    (tmLPPrimeRec M).spaceOf a ≤ 20 * mulSpace M (2 * W) + 2 * 10 ^ 6 * W := by
  rcases a with ⟨⟨q, fp, r⟩, ⟨⟩⟩
  dsimp only
  set W := (natEnc q).length + (natEnc fp).length + (natEnc r).length + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ mulTimeBound M (2 * W) := Nat.zero_le _
  have hMW_le : mulTimeBound M (2 * W) ≤ W * mulTimeBound M (2 * W) := Nat.le_mul_of_pos_left _ (by omega)
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hfpW : (natEnc fp).length ≤ W := by dsimp only [W]; omega
  have hrW : (natEnc r).length ≤ W := by dsimp only [W]; omega
  have hStL : (nat3Enc (q, (fp, r))).length ≤ 4 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd, W]; omega
  have hStLp : (pairBitEnc natEnc nat2Enc (q, (fp, r))).length ≤ 4 * W := hStL
  have hInL : (lpPrimeArgEnc ((q, (fp, r)), ())).length ≤ 9 * W := by rw [pairBitEnc_length]; simp only [unitEnc, List.length_nil]; omega
  have hInLp : (pairBitEnc nat3Enc unitEnc ((q, (fp, r)), ())).length ≤ 9 * W := hInL
  have hFprL : (nat2Enc (fp, r)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, W]; omega
  have hFprLp : (pairBitEnc natEnc natEnc (fp, r)).length ≤ 3 * W := hFprL
  have hStT : (TM2Spec.fst nat3Enc unitEnc).timeOf ((q, (fp, r)), ()) ≤ 120 * W := by simp only [tm2Spec_fst_timeOf, unitEnc, List.length_nil]; omega
  have hStS : (TM2Spec.fst nat3Enc unitEnc).spaceOf ((q, (fp, r)), ()) ≤ 60 * W := by simp only [tm2Spec_fst_spaceOf, unitEnc, List.length_nil]; omega
  have hKeyL : (natEnc (r * fp)).length ≤ W := le_trans (natEnc_length_mul_le r fp) (by dsimp only [W]; omega)
  have hPowL : (natEnc (natPowMod r (q - 2) q)).length ≤ W := by
    by_cases hq0 : q = 0
    · subst hq0; simp [natPowMod]; dsimp only [W]; omega
    · rw [natPowMod_eq_pow_mod (by omega)]
      exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) hqW
  have hSubL : (natEnc (q - natPowMod r (q - 2) q)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hqW
  have hValL : (natEnc ((q - natPowMod r (q - 2) q) % q)).length ≤ W := le_trans (natEnc_length_mod_le _ _) hSubL
  have hMulT : (tmNatMul M).timeOf (r, fp) ≤ 4 * mulTimeBound M (2 * W) + 100 * W := by
    have h := tmNatMul_timeOf_le M (r, fp); dsimp only [Prod.fst, Prod.snd] at h
    have h1 : (natEnc r).length + (natEnc fp).length ≤ 2 * W := by dsimp only [W]; omega
    have h2 : M.time ((natEnc r).length + (natEnc fp).length) ≤ mulTimeBound M (2 * W) := le_mulTimeBound M h1
    omega
  have hMulS : (tmNatMul M).spaceOf (r, fp) ≤ mulSpace M (2 * W) + 20 * W := by
    have h := tmNatMul_spaceOf_le M (r, fp); dsimp only [Prod.fst, Prod.snd] at h
    have h1 : (natEnc r).length + (natEnc fp).length ≤ 2 * W := by dsimp only [W]; omega
    have h2 : M.time ((natEnc r).length + (natEnc fp).length) * maxPushCount M.tm ≤ mulSpace M (2 * W) := le_mulSpace M h1
    have h3 : (natEnc r).length + (natEnc fp).length + 1 ≤ W := by dsimp only [W]; omega
    omega
  have hPowC : (tmLPPrimePow M).timeOf ((q, (fp, r)), ()) ≤ 5 * 10 ^ 15 * (W * mulTimeBound M (2 * W) + W ^ 3) ∧
      (tmLPPrimePow M).spaceOf ((q, (fp, r)), ()) ≤ 6 * mulSpace M (2 * W) + 12 * 10 ^ 5 * W :=
    tmLPPrimePow_cost M ((q, (fp, r)), ())
  have hModT : tmNatMod.timeOf (q - natPowMod r (q - 2) q, q) ≤ 2 * 10 ^ 9 * W ^ 2 := by
    have h := tmNatMod_timeOf_le (q - natPowMod r (q - 2) q, q); dsimp only [Prod.fst, Prod.snd] at h
    have h1 : (natEnc (q - natPowMod r (q - 2) q)).length + (natEnc q).length + 1 ≤ 2 * W := by dsimp only [W]; omega
    have h2 : ((natEnc (q - natPowMod r (q - 2) q)).length + (natEnc q).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      calc _ ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 4 * W ^ 2 := by ring
    nlinarith only [h, h2, hW4, hWleW2]
  have hModS : tmNatMod.spaceOf (q - natPowMod r (q - 2) q, q) ≤ 90000 * W := by
    have h := tmNatMod_spaceOf_le (q - natPowMod r (q - 2) q, q); dsimp only [Prod.fst, Prod.snd] at h; omega
  dsimp only [tmLPPrimeRec, TM2Spec.weaken]
  constructor
  · have hQT := comp_t _ (TM2Spec.fst natEnc nat2Enc) ((q, (fp, r)), ()) hStT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hFPRT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((q, (fp, r)), ()) hStT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hFPT := comp_t _ (TM2Spec.fst natEnc natEnc) ((q, (fp, r)), ()) hFPRT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hRT := comp_t _ (TM2Spec.snd natEnc natEnc) ((q, (fp, r)), ()) hFPRT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hPKey := pair_t _ _ ((q, (fp, r)), ()) hRT hFPT (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hKeyT := comp_t _ (tmNatMul M) ((q, (fp, r)), ()) hPKey (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMulT) (l := 16 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hPSub := pair_t _ (tmLPPrimePow M) ((q, (fp, r)), ()) hQT hPowC.1 (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hSubT := comp_t _ tmNatSub ((q, (fp, r)), ()) hPSub (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatSub_timeOf_le (q, natPowMod r (q - 2) q)) (l := 18 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hPMod := pair_t _ _ ((q, (fp, r)), ()) hSubT hQT (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hValT := comp_t _ tmNatMod ((q, (fp, r)), ()) hPMod (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hModT) (l := 18 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hAll := pair_t _ _ ((q, (fp, r)), ()) hKeyT hValT (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll
    exact le_trans hAll (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, hMW_le, hPowL, hqW])
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc nat2Enc) ((q, (fp, r)), ()) hStS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 18 * W) (s := 100 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hFPRS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((q, (fp, r)), ()) hStS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 18 * W) (s := 100 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hFPS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q, (fp, r)), ()) hFPRS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 18 * W) (s := 150 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hRS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q, (fp, r)), ()) hFPRS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 18 * W) (s := 150 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hPKey := pair_s_flat _ _ ((q, (fp, r)), ()) hRS hFPS (l := 14 * W) (s := 250 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hKeyS := comp_s_flat _ (tmNatMul M) ((q, (fp, r)), ()) hPKey (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMulS) (l := 16 * W) (s := 2 * mulSpace M (2 * W) + 300 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hPSub := pair_s_flat _ (tmLPPrimePow M) ((q, (fp, r)), ()) hQS hPowC.2 (l := 16 * W) (s := 8 * mulSpace M (2 * W) + 13 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hSubS := comp_s_flat _ tmNatSub ((q, (fp, r)), ()) hPSub (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatSub_spaceOf_le (q, natPowMod r (q - 2) q)) (l := 18 * W)
      (s := 10 * mulSpace M (2 * W) + 14 * 10 ^ 5 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hPMod := pair_s_flat _ _ ((q, (fp, r)), ()) hSubS hQS (l := 16 * W) (s := 12 * mulSpace M (2 * W) + 15 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hValS := comp_s_flat _ tmNatMod ((q, (fp, r)), ()) hPMod (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hModS) (l := 18 * W) (s := 14 * mulSpace M (2 * W) + 17 * 10 ^ 5 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hAll := pair_s_flat _ _ ((q, (fp, r)), ()) hKeyS hValS (l := 16 * W) (s := 20 * mulSpace M (2 * W) + 2 * 10 ^ 6 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmLPPrimeRec

private lemma tmLPPrimeStep_cost (M : MulSpec) (a : LPPrimeSt × Unit) :
    let q := a.1.1; let fp := a.1.2.1; let r := a.1.2.2
    let W := (natEnc q).length + (natEnc fp).length + (natEnc r).length + 4
    (tmLPPrimeStep M).timeOf a ≤ 10 ^ 18 * (W * mulTimeBound M (2 * W) + W ^ 3) ∧
    (tmLPPrimeStep M).spaceOf a ≤ 30 * mulSpace M (2 * W) + 3 * 10 ^ 6 * W := by
  rcases a with ⟨⟨q, fp, r⟩, ⟨⟩⟩
  dsimp only
  set W := (natEnc q).length + (natEnc fp).length + (natEnc r).length + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ mulTimeBound M (2 * W) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hfpW : (natEnc fp).length ≤ W := by dsimp only [W]; omega
  have hrW : (natEnc r).length ≤ W := by dsimp only [W]; omega
  have hStL : (nat3Enc (q, (fp, r))).length ≤ 4 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hStLp : (pairBitEnc natEnc nat2Enc (q, (fp, r))).length ≤ 4 * W := hStL
  have hInL : (lpPrimeArgEnc ((q, (fp, r)), ())).length ≤ 9 * W := by rw [pairBitEnc_length]; simp only [unitEnc, List.length_nil]; omega
  have hInLp : (pairBitEnc nat3Enc unitEnc ((q, (fp, r)), ())).length ≤ 9 * W := hInL
  have hFprL : (nat2Enc (fp, r)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hFprLp : (pairBitEnc natEnc natEnc (fp, r)).length ≤ 3 * W := hFprL
  have hR1L : (natEnc (r + 1)).length ≤ W := le_trans (natEnc_length_succ_le r) (by dsimp only [W]; omega)
  have hKeyL : (natEnc (r * fp)).length ≤ W := le_trans (natEnc_length_mul_le r fp) (by dsimp only [W]; omega)
  have hValL : (natEnc ((q - natPowMod r (q - 2) q) % q)).length ≤ W :=
    le_trans (natEnc_length_mod_le _ _) (le_trans (natEnc_length_sub_le _ _) hqW)
  have hRecL : (nat2Enc (r * fp, (q - natPowMod r (q - 2) q) % q)).length ≤ 4 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hSingL : (listBitEnc nat2Enc [(r * fp, (q - natPowMod r (q - 2) q) % q)]).length ≤ 9 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hNextL : (nat3Enc (q, (fp, r + 1))).length ≤ 5 * W := by
    rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hNextLp : (pairBitEnc natEnc nat2Enc (q, (fp, r + 1))).length ≤ 5 * W := hNextL
  have hStT : (TM2Spec.fst nat3Enc unitEnc).timeOf ((q, (fp, r)), ()) ≤ 120 * W := by simp only [tm2Spec_fst_timeOf, unitEnc, List.length_nil]; omega
  have hStS : (TM2Spec.fst nat3Enc unitEnc).spaceOf ((q, (fp, r)), ()) ≤ 60 * W := by simp only [tm2Spec_fst_spaceOf, unitEnc, List.length_nil]; omega
  have hRecC : (tmLPPrimeRec M).timeOf ((q, (fp, r)), ()) ≤ 2 * 10 ^ 17 * (W * mulTimeBound M (2 * W) + W ^ 3) ∧
      (tmLPPrimeRec M).spaceOf ((q, (fp, r)), ()) ≤ 20 * mulSpace M (2 * W) + 2 * 10 ^ 6 * W :=
    tmLPPrimeRec_cost M ((q, (fp, r)), ())
  have hSingC := tmSingleton_cost nat2Enc (r * fp, (q - natPowMod r (q - 2) q) % q)
  dsimp only [tmLPPrimeStep, TM2Spec.weaken]
  constructor
  · have hQT := comp_t _ (TM2Spec.fst natEnc nat2Enc) ((q, (fp, r)), ()) hStT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hFPRT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((q, (fp, r)), ()) hStT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hFPT := comp_t _ (TM2Spec.fst natEnc natEnc) ((q, (fp, r)), ()) hFPRT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hRT := comp_t _ (TM2Spec.snd natEnc natEnc) ((q, (fp, r)), ()) hFPRT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hC1T : (TM2Spec.const lpPrimeArgEnc natEnc 1).timeOf ((q, (fp, r)), ()) ≤ 100 * W := by simp only [tm2Spec_const_timeOf]; omega
    have hPR1 := pair_t _ (TM2Spec.const lpPrimeArgEnc natEnc 1) ((q, (fp, r)), ()) hRT hC1T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
    have hR1T := comp_t _ tmNatAdd ((q, (fp, r)), ()) hPR1 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_timeOf_le (r, 1)) (l := 16 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
    have hFPR1 := pair_t _ _ ((q, (fp, r)), ()) hFPT hR1T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hNextT := pair_t _ _ ((q, (fp, r)), ()) hQT hFPR1 (l := 16 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hEmT := comp_t (tmLPPrimeRec M) (tmSingleton nat2Enc) ((q, (fp, r)), ()) hRecC.1 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSingC.1) (l := 25 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hAll := pair_t _ _ ((q, (fp, r)), ()) hEmT hNextT (l := 25 * W)
      (by rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll; rw [h1L] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, hRecL, hrW])
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc nat2Enc) ((q, (fp, r)), ()) hStS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 18 * W) (s := 100 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hFPRS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((q, (fp, r)), ()) hStS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 18 * W) (s := 100 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hFPS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q, (fp, r)), ()) hFPRS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 18 * W) (s := 150 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hRS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q, (fp, r)), ()) hFPRS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 18 * W) (s := 150 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hC1S : (TM2Spec.const lpPrimeArgEnc natEnc 1).spaceOf ((q, (fp, r)), ()) ≤ 100 * W := by simp only [tm2Spec_const_spaceOf, h1L]; omega
    have hPR1 := pair_s_flat _ (TM2Spec.const lpPrimeArgEnc natEnc 1) ((q, (fp, r)), ()) hRS hC1S (l := 14 * W) (s := 250 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega) (by omega) (by omega)
    have hR1S := comp_s_flat _ tmNatAdd ((q, (fp, r)), ()) hPR1 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_spaceOf_le (r, 1)) (l := 16 * W) (s := 400 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    have hFPR1 := pair_s_flat _ _ ((q, (fp, r)), ()) hFPS hR1S (l := 14 * W) (s := 500 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hNextS := pair_s_flat _ _ ((q, (fp, r)), ()) hQS hFPR1 (l := 16 * W) (s := 600 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hEmS := comp_s_flat (tmLPPrimeRec M) (tmSingleton nat2Enc) ((q, (fp, r)), ()) hRecC.2 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSingC.2) (l := 25 * W)
      (s := 24 * mulSpace M (2 * W) + 25 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hAll := pair_s_flat _ _ ((q, (fp, r)), ()) hEmS hNextS (l := 25 * W) (s := 30 * mulSpace M (2 * W) + 3 * 10 ^ 6 * W)
      (by rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmLPPrimeStep

/-- Outer-step input: `((L, (T, (D, q))), p)`. -/
private abbrev LPOuterSt := ℕ × (ℕ × (ℕ × ℕ))
private abbrev lpOuterStEnc : LPOuterSt → List Bool := pairBitEnc natEnc nat3Enc
private abbrev lpOuterArgEnc : (LPOuterSt × ℕ) → List Bool := pairBitEnc lpOuterStEnc natEnc

private lemma lpOuterStEnc_length (s : LPOuterSt) :
    (lpOuterStEnc s).length =
      2 * (natEnc s.1).length + 2 * (natEnc s.2.1).length +
      2 * (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 6 := by
  simp only [lpOuterStEnc, pairBitEnc_length]; omega

private noncomputable def tmLPOuterFP (M : MulSpec) :
    TM2Spec lpOuterArgEnc natEnc (fun a => logApprox a.1.1 a.1.2.1 a.2) :=
  let mS := TM2Spec.fst lpOuterStEnc natEnc
  let mL := TM2Spec.comp mS (TM2Spec.fst natEnc nat3Enc)
  let mT := TM2Spec.comp (TM2Spec.comp mS (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.fst natEnc nat2Enc)
  let mP := TM2Spec.snd lpOuterStEnc natEnc
  let mRaw := TM2Spec.comp (TM2Spec.pair mL (TM2Spec.pair mT mP)) (tmLogApprox M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmLPOuterDiv (M : MulSpec) :
    TM2Spec lpOuterArgEnc natEnc (fun a => a.1.2.2.1 / logApprox a.1.1 a.1.2.1 a.2) :=
  let mS := TM2Spec.fst lpOuterStEnc natEnc
  let mD := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mS (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.snd natEnc nat2Enc))
    (TM2Spec.fst natEnc natEnc)
  let mRaw := TM2Spec.comp (TM2Spec.pair mD (tmLPOuterFP M)) tmNatDiv
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmLPOuterCnt (M : MulSpec) :
    TM2Spec lpOuterArgEnc natEnc
      (fun a => if logApprox a.1.1 a.1.2.1 a.2 = 0 ∨ a.1.2.2.2 = 0 then 0
        else a.1.2.2.1 / logApprox a.1.1 a.1.2.1 a.2) :=
  let mS := TM2Spec.fst lpOuterStEnc natEnc
  let mQ := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mS (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.snd natEnc nat2Enc))
    (TM2Spec.snd natEnc natEnc)
  let mFP0 := TM2Spec.comp (tmLPOuterFP M) tmNatIsZeroLocal
  let mQ0 := TM2Spec.comp mQ tmNatIsZeroLocal
  let m0 := TM2Spec.const lpOuterArgEnc natEnc 0
  let mRaw := TM2Spec.cond mFP0 m0 (TM2Spec.cond mQ0 m0 (tmLPOuterDiv M))
  mRaw.weaken (fun a => by
    by_cases h1 : logApprox a.1.1 a.1.2.1 a.2 = 0 <;> by_cases h2 : a.1.2.2.2 = 0 <;> simp [h1, h2])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmLPOuterPrep (M : MulSpec) :
    TM2Spec lpOuterArgEnc (pairBitEnc nat3Enc (listBitEnc unitEnc))
      (fun a => ((a.1.2.2.2, (logApprox a.1.1 a.1.2.1 a.2, 1)),
        List.replicate (if logApprox a.1.1 a.1.2.1 a.2 = 0 ∨ a.1.2.2.2 = 0 then 0
          else a.1.2.2.1 / logApprox a.1.1 a.1.2.1 a.2) ())) :=
  let mS := TM2Spec.fst lpOuterStEnc natEnc
  let mQ := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mS (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.snd natEnc nat2Enc))
    (TM2Spec.snd natEnc natEnc)
  let mInitSt := TM2Spec.pair mQ (TM2Spec.pair (tmLPOuterFP M) (TM2Spec.const lpOuterArgEnc natEnc 1))
  let mUnits := TM2Spec.comp (tmLPOuterCnt M) tmNatToUnits
  let mRaw := TM2Spec.pair mInitSt mUnits
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmLPOuterStep (M : MulSpec) :
    TM2Spec lpOuterArgEnc (pairBitEnc (listBitEnc nat2Enc) lpOuterStEnc) logProdAllPrimesStepFn :=
  let mScan := TM2Spec.comp (tmLPOuterPrep M) (tmListScanStream (tmLPPrimeStep M))
  let mRecs := TM2Spec.comp mScan (TM2Spec.snd nat3Enc (listBitEnc nat2Enc))
  let mRaw := TM2Spec.pair mRecs (TM2Spec.fst lpOuterStEnc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLPOuterFP_cost (M : MulSpec) (a : LPOuterSt × ℕ) :
    let W := max a.1.1 (max (natEnc a.1.2.1).length (max (natEnc a.1.2.2.1).length
      (max (natEnc a.1.2.2.2).length (natEnc a.2).length))) + 4
    (tmLPOuterFP M).timeOf a ≤ 10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
    (tmLPOuterFP M).spaceOf a ≤ 2 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) := by
  rcases a with ⟨⟨L, T, D, q⟩, p⟩
  dsimp only
  set W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (natEnc p).length))) + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hM0 : 0 ≤ mulTimeBound M (10 * W + 60) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (10 * W + 60) := Nat.zero_le _
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTW : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hDW : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hpW : (natEnc p).length ≤ W := by dsimp only [W]; omega
  have hSL : (lpOuterStEnc (L, (T, (D, q)))).length ≤ 14 * W := by rw [lpOuterStEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hSLp : (pairBitEnc natEnc nat3Enc (L, (T, (D, q)))).length ≤ 14 * W := hSL
  have hInL : (lpOuterArgEnc ((L, (T, (D, q))), p)).length ≤ 30 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc lpOuterStEnc natEnc ((L, (T, (D, q))), p)).length ≤ 30 * W := hInL
  have hN3L : (nat3Enc (T, (D, q))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN3Lp : (pairBitEnc natEnc nat2Enc (T, (D, q))).length ≤ 10 * W := hN3L
  have hFPL : (natEnc (logApprox L T p)).length ≤ 3 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T p)
    have h2 := natEnc_length_mul_le T (Nat.log 2 p + 1)
    have h3 : Nat.log 2 p ≤ (natEnc p).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 p + 1)).length ≤ (natEnc p).length + 1 :=
      le_trans (natEnc_length_le_self _) (by omega)
    omega
  have hLA_W : max L (max (natEnc T).length (natEnc p).length) + 1 ≤ W := by dsimp only [W]; omega
  have hLAT : (tmLogApprox M).timeOf (L, (T, p)) ≤ 10 ^ 23 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by
    have h := tmLogApprox_timeOf_le M (L, (T, p)); dsimp only [Prod.fst, Prod.snd] at h
    set W0 := max L (max (natEnc T).length (natEnc p).length) + 1
    have hM1 : mulTimeBound M (10 * W0 + 60) ≤ mulTimeBound M (10 * W + 60) := mulTimeBound_mono M (by omega)
    have hW02 : W0 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hLA_W 2
    have hP : W0 ^ 2 * (mulTimeBound M (10 * W0 + 60) + W0 ^ 2) ≤ W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) :=
      Nat.mul_le_mul hW02 (by omega)
    have h1 : 10 ^ 23 * W0 ^ 2 * (mulTimeBound M (10 * W0 + 60) + W0 ^ 2) =
        10 ^ 23 * (W0 ^ 2 * (mulTimeBound M (10 * W0 + 60) + W0 ^ 2)) := by ring
    have h2 : 10 ^ 23 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) =
        10 ^ 23 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by ring
    rw [h1] at h; rw [h2]; exact le_trans h (Nat.mul_le_mul_left _ hP)
  have hLAS : (tmLogApprox M).spaceOf (L, (T, p)) ≤ 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) := by
    have h := tmLogApprox_spaceOf_le M (L, (T, p)); dsimp only [Prod.fst, Prod.snd] at h
    set W0 := max L (max (natEnc T).length (natEnc p).length) + 1
    have hM1 : mulSpace M (10 * W0 + 60) ≤ mulSpace M (10 * W + 60) := mulSpace_mono M (by omega)
    have hW02 : W0 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hLA_W 2
    nlinarith only [h, hM1, hW02, hMS0]
  have hST : (TM2Spec.fst lpOuterStEnc natEnc).timeOf ((L, (T, (D, q))), p) ≤ 360 * W := by simp only [tm2Spec_fst_timeOf]; omega
  have hSS : (TM2Spec.fst lpOuterStEnc natEnc).spaceOf ((L, (T, (D, q))), p) ≤ 200 * W := by simp only [tm2Spec_fst_spaceOf]; omega
  have hPT : (TM2Spec.snd lpOuterStEnc natEnc).timeOf ((L, (T, (D, q))), p) ≤ 360 * W := by simp only [tm2Spec_snd_timeOf]; omega
  have hPS : (TM2Spec.snd lpOuterStEnc natEnc).spaceOf ((L, (T, (D, q))), p) ≤ 200 * W := by simp only [tm2Spec_snd_spaceOf]; omega
  let mS := TM2Spec.fst lpOuterStEnc natEnc
  let mL := TM2Spec.comp mS (TM2Spec.fst natEnc nat3Enc)
  let mT := TM2Spec.comp (TM2Spec.comp mS (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.fst natEnc nat2Enc)
  let mP := TM2Spec.snd lpOuterStEnc natEnc
  change (TM2Spec.comp (TM2Spec.pair mL (TM2Spec.pair mT mP)) (tmLogApprox M)).timeOf ((L, (T, (D, q))), p) ≤ _ ∧
    (TM2Spec.comp (TM2Spec.pair mL (TM2Spec.pair mT mP)) (tmLogApprox M)).spaceOf ((L, (T, (D, q))), p) ≤ _
  constructor
  · have hLT := comp_t mS (TM2Spec.fst natEnc nat3Enc) ((L, (T, (D, q))), p) hST (t₂ := 200 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 48 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hS2T := comp_t mS (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), p) hST (t₂ := 200 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 56 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hTT := comp_t (TM2Spec.comp mS (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.fst natEnc nat2Enc) ((L, (T, (D, q))), p) hS2T (t₂ := 200 * W) (by simp only [tm2Spec_fst_timeOf]; rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega) (l := 48 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hTP := pair_t mT mP ((L, (T, (D, q))), p) hTT hPT (l := 36 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hLTP := pair_t mL (TM2Spec.pair mT mP) ((L, (T, (D, q))), p) hLT hTP (l := 38 * W) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hAll := comp_t (TM2Spec.pair mL (TM2Spec.pair mT mP)) (tmLogApprox M) ((L, (T, (D, q))), p) hLTP
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hLAT) (l := 44 * W)
      (by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hW_big : W ≤ W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by nlinarith only [hW4, hWleW2, hM0]
    exact le_trans hAll (by nlinarith only [hW_big, hW4, hM0])
  · have hLS := comp_s_flat mS (TM2Spec.fst natEnc nat3Enc) ((L, (T, (D, q))), p) hSS (s₂ := 100 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 48 * W) (s := 400 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hS2S := comp_s_flat mS (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), p) hSS (s₂ := 100 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 56 * W) (s := 400 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hTS := comp_s_flat (TM2Spec.comp mS (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.fst natEnc nat2Enc) ((L, (T, (D, q))), p) hS2S (s₂ := 100 * W) (by simp only [tm2Spec_fst_spaceOf]; rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega) (l := 48 * W) (s := 600 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hTP := pair_s_flat mT mP ((L, (T, (D, q))), p) hTS hPS (l := 36 * W) (s := 800 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hLTP := pair_s_flat mL (TM2Spec.pair mT mP) ((L, (T, (D, q))), p) hLS hTP (l := 38 * W) (s := 1200 * W) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    exact comp_s_flat (TM2Spec.pair mL (TM2Spec.pair mT mP)) (tmLogApprox M) ((L, (T, (D, q))), p) hLTP
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hLAS) (l := 44 * W)
      (s := 2 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      (by nlinarith only [hMS0, hW4, hWleW2]) (by nlinarith only [hMS0, hW4, hWleW2])

attribute [irreducible] tmLPOuterFP

private lemma tmLPOuterDiv_cost (M : MulSpec) (a : LPOuterSt × ℕ) :
    let W := max a.1.1 (max (natEnc a.1.2.1).length (max (natEnc a.1.2.2.1).length
      (max (natEnc a.1.2.2.2).length (natEnc a.2).length))) + 4
    (tmLPOuterDiv M).timeOf a ≤ 5 * 10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
    (tmLPOuterDiv M).spaceOf a ≤ 3 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) := by
  rcases a with ⟨⟨L, T, D, q⟩, p⟩
  dsimp only
  set W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (natEnc p).length))) + 4
  set fp := logApprox L T p
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hM0 : 0 ≤ mulTimeBound M (10 * W + 60) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (10 * W + 60) := Nat.zero_le _
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTW : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hDW : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hpW : (natEnc p).length ≤ W := by dsimp only [W]; omega
  have hSL : (lpOuterStEnc (L, (T, (D, q)))).length ≤ 14 * W := by rw [lpOuterStEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hSLp : (pairBitEnc natEnc nat3Enc (L, (T, (D, q)))).length ≤ 14 * W := hSL
  have hInL : (lpOuterArgEnc ((L, (T, (D, q))), p)).length ≤ 30 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc lpOuterStEnc natEnc ((L, (T, (D, q))), p)).length ≤ 30 * W := hInL
  have hN3L : (nat3Enc (T, (D, q))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN3Lp : (pairBitEnc natEnc nat2Enc (T, (D, q))).length ≤ 10 * W := hN3L
  have hN2L : (nat2Enc (D, q)).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN2Lp : (pairBitEnc natEnc natEnc (D, q)).length ≤ 5 * W := hN2L
  have hFPL : (natEnc fp).length ≤ 3 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T p)
    have h2 := natEnc_length_mul_le T (Nat.log 2 p + 1)
    have h3 : Nat.log 2 p ≤ (natEnc p).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 p + 1)).length ≤ (natEnc p).length + 1 := le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [fp]; omega
  have hDivL : (natEnc (D / fp)).length ≤ W := le_trans (natEnc_length_mono (Nat.div_le_self D fp)) hDW
  have hFPC : (tmLPOuterFP M).timeOf ((L, (T, (D, q))), p) ≤ 10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
      (tmLPOuterFP M).spaceOf ((L, (T, (D, q))), p) ≤ 2 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) :=
    tmLPOuterFP_cost M ((L, (T, (D, q))), p)
  have hST : (TM2Spec.fst lpOuterStEnc natEnc).timeOf ((L, (T, (D, q))), p) ≤ 360 * W := by simp only [tm2Spec_fst_timeOf]; omega
  have hSS : (TM2Spec.fst lpOuterStEnc natEnc).spaceOf ((L, (T, (D, q))), p) ≤ 200 * W := by simp only [tm2Spec_fst_spaceOf]; omega
  have hDivT : tmNatDiv.timeOf (D, fp) ≤ 10 ^ 10 * W ^ 2 := by
    have h := tmNatDiv_timeOf_le (D, fp); dsimp only [Prod.fst, Prod.snd] at h
    have h1 : (natEnc D).length + (natEnc fp).length + 1 ≤ 5 * W := by omega
    have h2 : ((natEnc D).length + (natEnc fp).length + 1) ^ 2 ≤ 25 * W ^ 2 := by
      calc _ ≤ (5 * W) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 25 * W ^ 2 := by ring
    nlinarith only [h, h2, hW4, hWleW2]
  have hDivS : tmNatDiv.spaceOf (D, fp) ≤ 300000 * W := by
    have h := tmNatDiv_spaceOf_le (D, fp); dsimp only [Prod.fst, Prod.snd] at h; omega
  have hW_U : W ≤ W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by nlinarith only [hW4, hWleW2, hM0]
  have hW2_U : W ^ 2 ≤ W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by nlinarith only [hW4, hWleW2, hM0]
  dsimp only [tmLPOuterDiv, TM2Spec.weaken]
  constructor
  · have hS2T := comp_t _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), p) hST (t₂ := 200 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 56 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDQT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, q))), p) hS2T (t₂ := 200 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 48 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDT := comp_t _ (TM2Spec.fst natEnc natEnc) ((L, (T, (D, q))), p) hDQT (t₂ := 200 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 40 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hPDiv := pair_t _ (tmLPOuterFP M) ((L, (T, (D, q))), p) hDT hFPC.1 (l := 36 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hFPL ⊢; omega)
    have hAll := comp_t _ tmNatDiv ((L, (T, (D, q))), p) hPDiv (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hDivT) (l := 40 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hFPL hDivL ⊢; omega)
    exact le_trans hAll (by nlinarith only [hW_U, hW2_U, hW4, hM0])
  · have hS2S := comp_s_flat _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), p) hSS (s₂ := 100 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 56 * W) (s := 400 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDQS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, q))), p) hS2S (s₂ := 100 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 48 * W) (s := 600 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((L, (T, (D, q))), p) hDQS (s₂ := 100 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 40 * W) (s := 800 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hPDiv := pair_s_flat _ (tmLPOuterFP M) ((L, (T, (D, q))), p) hDS hFPC.2 (l := 36 * W)
      (s := 25 * 10 ^ 9 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hFPL ⊢; omega)
      (by nlinarith only [hMS0, hW4, hWleW2]) (by nlinarith only [hMS0, hW4, hWleW2])
    have hAll := comp_s_flat _ tmNatDiv ((L, (T, (D, q))), p) hPDiv (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hDivS) (l := 40 * W)
      (s := 3 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hFPL hDivL ⊢; omega)
      (by nlinarith only [hMS0, hW4, hWleW2]) (by nlinarith only [hMS0, hW4, hWleW2])
    exact hAll

attribute [irreducible] tmLPOuterDiv

private lemma tmLPOuterCnt_cost (M : MulSpec) (a : LPOuterSt × ℕ) :
    let W := max a.1.1 (max (natEnc a.1.2.1).length (max (natEnc a.1.2.2.1).length
      (max (natEnc a.1.2.2.2).length (natEnc a.2).length))) + 4
    (tmLPOuterCnt M).timeOf a ≤ 5 * 10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
    (tmLPOuterCnt M).spaceOf a ≤ 4 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) := by
  rcases a with ⟨⟨L, T, D, q⟩, p⟩
  dsimp only
  set W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (natEnc p).length))) + 4
  set fp := logApprox L T p
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hM0 : 0 ≤ mulTimeBound M (10 * W + 60) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (10 * W + 60) := Nat.zero_le _
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTW : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hDW : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hpW : (natEnc p).length ≤ W := by dsimp only [W]; omega
  have hSL : (lpOuterStEnc (L, (T, (D, q)))).length ≤ 14 * W := by rw [lpOuterStEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hSLp : (pairBitEnc natEnc nat3Enc (L, (T, (D, q)))).length ≤ 14 * W := hSL
  have hInL : (lpOuterArgEnc ((L, (T, (D, q))), p)).length ≤ 30 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc lpOuterStEnc natEnc ((L, (T, (D, q))), p)).length ≤ 30 * W := hInL
  have hN3L : (nat3Enc (T, (D, q))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN3Lp : (pairBitEnc natEnc nat2Enc (T, (D, q))).length ≤ 10 * W := hN3L
  have hN2L : (nat2Enc (D, q)).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN2Lp : (pairBitEnc natEnc natEnc (D, q)).length ≤ 5 * W := hN2L
  have hFPL : (natEnc fp).length ≤ 3 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T p)
    have h2 := natEnc_length_mul_le T (Nat.log 2 p + 1)
    have h3 : Nat.log 2 p ≤ (natEnc p).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 p + 1)).length ≤ (natEnc p).length + 1 := le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [fp]; omega
  have hDivL : (natEnc (D / fp)).length ≤ W := le_trans (natEnc_length_mono (Nat.div_le_self D fp)) hDW
  have hFPC : (tmLPOuterFP M).timeOf ((L, (T, (D, q))), p) ≤ 10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
      (tmLPOuterFP M).spaceOf ((L, (T, (D, q))), p) ≤ 2 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) :=
    tmLPOuterFP_cost M ((L, (T, (D, q))), p)
  have hDivC : (tmLPOuterDiv M).timeOf ((L, (T, (D, q))), p) ≤ 5 * 10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
      (tmLPOuterDiv M).spaceOf ((L, (T, (D, q))), p) ≤ 3 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) :=
    tmLPOuterDiv_cost M ((L, (T, (D, q))), p)
  have hST : (TM2Spec.fst lpOuterStEnc natEnc).timeOf ((L, (T, (D, q))), p) ≤ 360 * W := by simp only [tm2Spec_fst_timeOf]; omega
  have hSS : (TM2Spec.fst lpOuterStEnc natEnc).spaceOf ((L, (T, (D, q))), p) ≤ 200 * W := by simp only [tm2Spec_fst_spaceOf]; omega
  have hC0T : (TM2Spec.const lpOuterArgEnc natEnc 0).timeOf ((L, (T, (D, q))), p) ≤ 200 * W := by simp only [tm2Spec_const_timeOf]; omega
  have hC0S : (TM2Spec.const lpOuterArgEnc natEnc 0).spaceOf ((L, (T, (D, q))), p) ≤ 200 * W := by simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
  have hW_U : W ≤ W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by nlinarith only [hW4, hWleW2, hM0]
  have hW2_U : W ^ 2 ≤ W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by nlinarith only [hW4, hWleW2, hM0]
  have hInOutL : (natEnc (if decide (q = 0) = true then 0 else D / fp)).length ≤ W := by
    split_ifs
    · simp [natEnc_length_zero]
    · exact hDivL
  have hOutOutL : (natEnc (if decide (fp = 0) = true then 0 else if decide (q = 0) = true then 0 else D / fp)).length ≤ W := by
    split_ifs
    · simp [natEnc_length_zero]
    · simp [natEnc_length_zero]
    · exact hDivL
  dsimp only [tmLPOuterCnt, TM2Spec.weaken]
  constructor
  · have hS2T := comp_t _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), p) hST (t₂ := 200 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 56 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDQT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, q))), p) hS2T (t₂ := 200 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 48 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hQT := comp_t _ (TM2Spec.snd natEnc natEnc) ((L, (T, (D, q))), p) hDQT (t₂ := 200 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 40 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hFP0T := comp_t (tmLPOuterFP M) tmNatIsZeroLocal ((L, (T, (D, q))), p) hFPC.1 (tmNatIsZeroLocal_cost fp).1 (l := 36 * W)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hFPL ⊢; omega)
    have hQ0T := comp_t _ tmNatIsZeroLocal ((L, (T, (D, q))), p) hQT (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact (tmNatIsZeroLocal_cost q).1) (l := 34 * W)
      (by simp only [boolBitEnc, List.length_singleton]; omega)
    have hInnerT := cond_t _ (TM2Spec.const lpOuterArgEnc natEnc 0) (tmLPOuterDiv M) ((L, (T, (D, q))), p) hQ0T
      (t1 := 5 * 10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · nlinarith only [hC0T, hW_U, hW4, hM0]
          · exact hDivC.1)
      (l := 34 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hInOutL ⊢; omega)
    have hAll := cond_t _ (TM2Spec.const lpOuterArgEnc natEnc 0) _ ((L, (T, (D, q))), p) hFP0T
      (t1 := 12 * 10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · nlinarith only [hC0T, hW_U, hW4, hM0]
          · exact le_trans hInnerT (by nlinarith only [hW_U, hW2_U, hW4, hM0, hqW]))
      (l := 34 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hOutOutL ⊢; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW_U, hW2_U, hW4, hM0, hFPL])
  · have hS2S := comp_s_flat _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), p) hSS (s₂ := 100 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 56 * W) (s := 400 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDQS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, q))), p) hS2S (s₂ := 100 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 48 * W) (s := 600 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hQS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((L, (T, (D, q))), p) hDQS (s₂ := 100 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 40 * W) (s := 800 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hFP0S := comp_s_flat (tmLPOuterFP M) tmNatIsZeroLocal ((L, (T, (D, q))), p) hFPC.2 (tmNatIsZeroLocal_cost fp).2 (l := 36 * W)
      (s := 25 * 10 ^ 9 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hFPL ⊢; omega)
      (by nlinarith only [hMS0, hW4, hWleW2]) (by nlinarith only [hMS0, hW4, hWleW2, hFPL])
    have hQ0S := comp_s_flat _ tmNatIsZeroLocal ((L, (T, (D, q))), p) hQS (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact (tmNatIsZeroLocal_cost q).2) (l := 34 * W) (s := 1000 * W)
      (by simp only [boolBitEnc, List.length_singleton]; omega) (by omega) (by omega)
    have hInnerS := cond_s_flat _ (TM2Spec.const lpOuterArgEnc natEnc 0) (tmLPOuterDiv M) ((L, (T, (D, q))), p) hQ0S
      (sb := 3 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · nlinarith only [hC0S, hMS0, hW4, hWleW2]
          · exact hDivC.2)
      (l := 34 * W) (s := 35 * 10 ^ 9 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hInOutL ⊢; omega)
      (by nlinarith only [hMS0, hW4, hWleW2]) (by nlinarith only [hMS0, hW4, hWleW2])
    have hAll := cond_s_flat _ (TM2Spec.const lpOuterArgEnc natEnc 0) _ ((L, (T, (D, q))), p) hFP0S
      (sb := 35 * 10 ^ 9 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · nlinarith only [hC0S, hMS0, hW4, hWleW2]
          · exact hInnerS)
      (l := 34 * W) (s := 4 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hOutOutL ⊢; omega)
      (by nlinarith only [hMS0, hW4, hWleW2]) (by nlinarith only [hMS0, hW4, hWleW2])
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmLPOuterCnt

private lemma tmLPOuterPrep_cost (M : MulSpec) (a : LPOuterSt × ℕ) :
    let W := max a.1.1 (max (natEnc a.1.2.1).length (max (natEnc a.1.2.2.1).length
      (max (natEnc a.1.2.2.2).length (natEnc a.2).length))) + 4
    let cnt := if logApprox a.1.1 a.1.2.1 a.2 = 0 ∨ a.1.2.2.2 = 0 then 0
      else a.1.2.2.1 / logApprox a.1.1 a.1.2.1 a.2
    (tmLPOuterPrep M).timeOf a ≤
      3 * 10 ^ 26 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) + (cnt + 1) * W) ∧
    (tmLPOuterPrep M).spaceOf a ≤
      8 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) + 20 * cnt := by
  rcases a with ⟨⟨L, T, D, q⟩, p⟩
  dsimp only
  set W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (natEnc p).length))) + 4
  set fp := logApprox L T p
  set cnt := if fp = 0 ∨ q = 0 then 0 else D / fp
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hM0 : 0 ≤ mulTimeBound M (10 * W + 60) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (10 * W + 60) := Nat.zero_le _
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTW : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hDW : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hpW : (natEnc p).length ≤ W := by dsimp only [W]; omega
  have hSL : (lpOuterStEnc (L, (T, (D, q)))).length ≤ 14 * W := by rw [lpOuterStEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hSLp : (pairBitEnc natEnc nat3Enc (L, (T, (D, q)))).length ≤ 14 * W := hSL
  have hInL : (lpOuterArgEnc ((L, (T, (D, q))), p)).length ≤ 30 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc lpOuterStEnc natEnc ((L, (T, (D, q))), p)).length ≤ 30 * W := hInL
  have hN3L : (nat3Enc (T, (D, q))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN3Lp : (pairBitEnc natEnc nat2Enc (T, (D, q))).length ≤ 10 * W := hN3L
  have hN2L : (nat2Enc (D, q)).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN2Lp : (pairBitEnc natEnc natEnc (D, q)).length ≤ 5 * W := hN2L
  have hFPL : (natEnc fp).length ≤ 3 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T p)
    have h2 := natEnc_length_mul_le T (Nat.log 2 p + 1)
    have h3 : Nat.log 2 p ≤ (natEnc p).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 p + 1)).length ≤ (natEnc p).length + 1 := le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [fp]; omega
  have hCntL : (natEnc cnt).length ≤ W := by
    have hle : cnt ≤ D := by
      dsimp only [cnt]
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.div_le_self D fp
    exact le_trans (natEnc_length_mono hle) hDW
  have hUL : (listBitEnc unitEnc (List.replicate cnt ())).length = 2 * cnt := listBitEnc_unitEnc_replicate cnt
  have hInitL : (nat3Enc (q, (fp, 1))).length ≤ 12 * W := by
    rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega
  have hInitLp : (pairBitEnc natEnc nat2Enc (q, (fp, 1))).length ≤ 12 * W := hInitL
  have hFPC : (tmLPOuterFP M).timeOf ((L, (T, (D, q))), p) ≤ 10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
      (tmLPOuterFP M).spaceOf ((L, (T, (D, q))), p) ≤ 2 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) :=
    tmLPOuterFP_cost M ((L, (T, (D, q))), p)
  have hCntC : (tmLPOuterCnt M).timeOf ((L, (T, (D, q))), p) ≤ 5 * 10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
      (tmLPOuterCnt M).spaceOf ((L, (T, (D, q))), p) ≤ 4 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) :=
    tmLPOuterCnt_cost M ((L, (T, (D, q))), p)
  have hST : (TM2Spec.fst lpOuterStEnc natEnc).timeOf ((L, (T, (D, q))), p) ≤ 360 * W := by simp only [tm2Spec_fst_timeOf]; omega
  have hSS : (TM2Spec.fst lpOuterStEnc natEnc).spaceOf ((L, (T, (D, q))), p) ≤ 200 * W := by simp only [tm2Spec_fst_spaceOf]; omega
  have hC1T : (TM2Spec.const lpOuterArgEnc natEnc 1).timeOf ((L, (T, (D, q))), p) ≤ 200 * W := by simp only [tm2Spec_const_timeOf]; omega
  have hC1S : (TM2Spec.const lpOuterArgEnc natEnc 1).spaceOf ((L, (T, (D, q))), p) ≤ 200 * W := by simp only [tm2Spec_const_spaceOf, h1L]; omega
  have hToUT : tmNatToUnits.timeOf cnt ≤ 52000 * ((cnt + 1) * W) := by
    have h := tmNatToUnits_timeOf_le cnt
    have h1 : (cnt + 1) * ((natEnc cnt).length + 1) ≤ (cnt + 1) * (2 * W) := Nat.mul_le_mul_left _ (by omega)
    nlinarith only [h, h1]
  have hToUS : tmNatToUnits.spaceOf cnt ≤ 1020 * W + 2 * cnt := by
    have h := tmNatToUnits_spaceOf_le cnt; omega
  have hW_U : W ≤ W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by nlinarith only [hW4, hWleW2, hM0]
  have hCnt_CW : cnt ≤ (cnt + 1) * W := le_trans (by omega) (Nat.le_mul_of_pos_right (cnt + 1) (by omega))
  dsimp only [tmLPOuterPrep, TM2Spec.weaken]
  constructor
  · have hS2T := comp_t _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), p) hST (t₂ := 200 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 56 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDQT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, q))), p) hS2T (t₂ := 200 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 48 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hQT := comp_t _ (TM2Spec.snd natEnc natEnc) ((L, (T, (D, q))), p) hDQT (t₂ := 200 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 40 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hFP1T := pair_t (tmLPOuterFP M) (TM2Spec.const lpOuterArgEnc natEnc 1) ((L, (T, (D, q))), p) hFPC.1 hC1T (l := 36 * W) (by rw [h1L]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hFPL ⊢; omega)
    have hInitT := pair_t _ _ ((L, (T, (D, q))), p) hQT hFP1T (l := 42 * W) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; dsimp only [fp] at hFPL ⊢; omega)
    have hUnitsT := comp_t (tmLPOuterCnt M) tmNatToUnits ((L, (T, (D, q))), p) hCntC.1 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hToUT) (l := 34 * W + 2 * cnt)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp, cnt] at hCntL hUL ⊢; rw [hUL]; omega)
    have hAll := pair_t _ _ ((L, (T, (D, q))), p) hInitT hUnitsT (l := 46 * W + 2 * cnt)
      (by rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp, cnt] at hFPL hUL ⊢; rw [h1L, hUL]; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW_U, hCnt_CW, hW4, hM0])
  · have hS2S := comp_s_flat _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), p) hSS (s₂ := 100 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 56 * W) (s := 400 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDQS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, q))), p) hS2S (s₂ := 100 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 48 * W) (s := 600 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hQS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((L, (T, (D, q))), p) hDQS (s₂ := 100 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 40 * W) (s := 800 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hFP1S := pair_s_flat (tmLPOuterFP M) (TM2Spec.const lpOuterArgEnc natEnc 1) ((L, (T, (D, q))), p) hFPC.2 hC1S (l := 36 * W)
      (s := 25 * 10 ^ 9 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by rw [h1L]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp] at hFPL ⊢; omega)
      (by nlinarith only [hMS0, hW4, hWleW2]) (by nlinarith only [hMS0, hW4, hWleW2])
    have hInitS := pair_s_flat _ _ ((L, (T, (D, q))), p) hQS hFP1S (l := 42 * W)
      (s := 3 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; dsimp only [fp] at hFPL ⊢; omega)
      (by nlinarith only [hMS0, hW4, hWleW2]) (by nlinarith only [hMS0, hW4, hWleW2])
    have hUnitsS := comp_s_flat (tmLPOuterCnt M) tmNatToUnits ((L, (T, (D, q))), p) hCntC.2 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hToUS) (l := 34 * W + 2 * cnt)
      (s := 6 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) + 10 * cnt)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp, cnt] at hCntL hUL ⊢; rw [hUL]; omega)
      (by nlinarith only [hMS0, hW4, hWleW2]) (by nlinarith only [hMS0, hW4, hWleW2])
    have hAll := pair_s_flat _ _ ((L, (T, (D, q))), p) hInitS hUnitsS (l := 46 * W + 2 * cnt)
      (s := 8 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) + 20 * cnt)
      (by rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, fp, cnt] at hFPL hUL ⊢; rw [h1L, hUL]; omega)
      (by nlinarith only [hMS0, hW4, hWleW2]) (by nlinarith only [hMS0, hW4, hWleW2])
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmLPOuterPrep

private lemma tmLPOuterStep_cost (M : MulSpec) (a : LPOuterSt × ℕ) :
    let W := max a.1.1 (max (natEnc a.1.2.1).length (max (natEnc a.1.2.2.1).length
      (max (natEnc a.1.2.2.2).length (natEnc a.2).length))) + 4
    let cnt := if logApprox a.1.1 a.1.2.1 a.2 = 0 ∨ a.1.2.2.2 = 0 then 0
      else a.1.2.2.1 / logApprox a.1.1 a.1.2.1 a.2
    (tmLPOuterStep M).timeOf a ≤
      3 * 10 ^ 27 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
        (cnt + 1) * (W * mulTimeBound M (10 * W + 60) + W ^ 3)) ∧
    (tmLPOuterStep M).spaceOf a ≤
      2 * 10 ^ 11 * (mulSpace M (10 * W + 60) + W ^ 2) + 5 * 10 ^ 7 * ((cnt + 1) * W) := by
  rcases a with ⟨⟨L, T, D, q⟩, p⟩
  dsimp only
  set W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (natEnc p).length))) + 4
  set fp := logApprox L T p
  set cnt := if fp = 0 ∨ q = 0 then 0 else D / fp
  set recs := logProdRecsForPrime L T D q p
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ mulTimeBound M (10 * W + 60) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (10 * W + 60) := Nat.zero_le _
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTW : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hDW : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hpW : (natEnc p).length ≤ W := by dsimp only [W]; omega
  have hSL : (lpOuterStEnc (L, (T, (D, q)))).length ≤ 14 * W := by rw [lpOuterStEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInL : (lpOuterArgEnc ((L, (T, (D, q))), p)).length ≤ 30 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hFPL : (natEnc fp).length ≤ 3 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T p)
    have h2 := natEnc_length_mul_le T (Nat.log 2 p + 1)
    have h3 : Nat.log 2 p ≤ (natEnc p).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 p + 1)).length ≤ (natEnc p).length + 1 := le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [fp]; omega
  have hCnt_le_D : cnt ≤ D := by
    dsimp only [cnt]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.div_le_self D fp
  have hUL : (listBitEnc unitEnc (List.replicate cnt ())).length = 2 * cnt := listBitEnc_unitEnc_replicate cnt
  have hInitStL : (nat3Enc (q, (fp, 1))).length ≤ 12 * W := by
    rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega
  have hEndStL : (nat3Enc (q, (fp, 1 + cnt))).length ≤ 14 * W := by
    rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]
    have h1 : (natEnc (1 + cnt)).length ≤ (natEnc D).length + 2 :=
      le_trans (natEnc_length_add_le 1 cnt) (by rw [h1L]; have := natEnc_length_mono hCnt_le_D; omega)
    omega
  have hRecsLen : recs.length = cnt := logProdRecsForPrime_length L T D q p
  have hRecsEncL : (listBitEnc nat2Enc recs).length ≤ 20 * (cnt * W) := by
    have hbd : ∀ r ∈ recs, (nat2Enc r).length ≤ 8 * W := by
      intro r hr
      have hmem := (logProdRecsForPrime_perm L T D q p).mem_iff.mp hr
      rcases List.mem_map.mp hmem with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]
      split_ifs at hi with h0
      · omega
      · push Not at h0
        have hmul : (i + 1) * logApprox L T p ≤ D := le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self D _)
        have h1 : (natEnc ((i + 1) * logApprox L T p)).length ≤ W := le_trans (natEnc_length_mono hmul) hDW
        have h2 : (natEnc ((q - natPowMod (i + 1) (q - 2) q) % q)).length ≤ W :=
          le_trans (natEnc_length_mod_le _ _) (le_trans (natEnc_length_sub_le _ _) hqW)
        omega
    have h1 := listBitEnc_length_le_mul nat2Enc hbd
    rw [hRecsLen] at h1
    calc _ ≤ cnt * (2 * (8 * W) + 2) := h1
      _ ≤ cnt * (20 * W) := Nat.mul_le_mul_left cnt (by omega)
      _ = 20 * (cnt * W) := by ring
  have hStepBds : ∀ (m r : ℕ), r + m ≤ 1 + cnt →
      let s := (q, (fp, r))
      listScanTime nat3Enc unitEnc nat2Enc logProdPrimeStepFn (tmLPPrimeStep M).timeOf s (List.replicate m ()) ≤
        m * (25 * 10 ^ 17 * ((5 * W + 5) * mulTimeBound M (10 * W + 60) + (5 * W + 5) ^ 3)) ∧
      listScanSpace nat3Enc unitEnc nat2Enc logProdPrimeStepFn (tmLPPrimeStep M).spaceOf s (List.replicate m ()) ≤
        30 * mulSpace M (10 * W + 60) + 3 * 10 ^ 7 * W := by
    intro m
    induction m with
    | zero =>
      intro r hr
      simp only [List.replicate_zero, listScanTime, listScanSpace, zero_mul]
      refine ⟨le_rfl, ?_⟩
      have hrL : (natEnc r).length ≤ W + 1 :=
        le_trans (natEnc_length_mono (show r ≤ D + 1 by omega)) (le_trans (natEnc_length_succ_le D) (by omega))
      have hS0L : (nat3Enc (q, (fp, r))).length ≤ 14 * W := by
        rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
      omega
    | succ m ih =>
      intro r hrm
      simp only [List.replicate_succ, listScanTime, listScanSpace]
      dsimp only [logProdPrimeStepFn]
      have hrL : (natEnc r).length ≤ W + 1 := by
        have h1 : r ≤ D + 1 := by omega
        exact le_trans (natEnc_length_mono h1) (le_trans (natEnc_length_succ_le D) (by omega))
      have hr1L : (natEnc (r + 1)).length ≤ W + 1 := by
        have h1 : r + 1 ≤ D + 1 := by omega
        exact le_trans (natEnc_length_mono h1) (le_trans (natEnc_length_succ_le D) (by omega))
      have hWstep : (natEnc q).length + (natEnc fp).length + (natEnc r).length + 4 ≤ 5 * W + 5 := by omega
      have hstC := tmLPPrimeStep_cost M ((q, (fp, r)), ()); dsimp only [Prod.fst, Prod.snd] at hstC
      have hM1 : mulTimeBound M (2 * ((natEnc q).length + (natEnc fp).length + (natEnc r).length + 4)) ≤
          mulTimeBound M (10 * W + 60) := mulTimeBound_mono M (by omega)
      have hMS1 : mulSpace M (2 * ((natEnc q).length + (natEnc fp).length + (natEnc r).length + 4)) ≤
          mulSpace M (10 * W + 60) := mulSpace_mono M (by omega)
      have hstT : (tmLPPrimeStep M).timeOf ((q, (fp, r)), ()) ≤
          10 ^ 18 * ((5 * W + 5) * mulTimeBound M (10 * W + 60) + (5 * W + 5) ^ 3) := by
        have h1 : ((natEnc q).length + (natEnc fp).length + (natEnc r).length + 4) *
            mulTimeBound M (2 * ((natEnc q).length + (natEnc fp).length + (natEnc r).length + 4)) ≤
            (5 * W + 5) * mulTimeBound M (10 * W + 60) := Nat.mul_le_mul hWstep hM1
        have h2 : ((natEnc q).length + (natEnc fp).length + (natEnc r).length + 4) ^ 3 ≤ (5 * W + 5) ^ 3 :=
          Nat.pow_le_pow_left hWstep 3
        exact le_trans hstC.1 (Nat.mul_le_mul_left _ (by omega))
      have hstS : (tmLPPrimeStep M).spaceOf ((q, (fp, r)), ()) ≤
          30 * mulSpace M (10 * W + 60) + 25 * 10 ^ 6 * W := by
        exact le_trans hstC.2 (by omega)
      have hS1L : (nat3Enc (q, (fp, r))).length ≤ 14 * W := by
        rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
      have hS2L : (nat3Enc (q, (fp, r + 1))).length ≤ 14 * W := by
        rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
      have hEmL : (listBitEnc nat2Enc [(r * fp, (q - natPowMod r (q - 2) q) % q)]).length ≤ 30 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]
        have h1 : (natEnc (r * fp)).length ≤ 5 * W := le_trans (natEnc_length_mul_le r fp) (by omega)
        have h2 : (natEnc ((q - natPowMod r (q - 2) q) % q)).length ≤ W :=
          le_trans (natEnc_length_mod_le _ _) (le_trans (natEnc_length_sub_le _ _) hqW)
        omega
      have hih := ih (r + 1) (by omega)
      have hW_big : W ≤ (5 * W + 5) * mulTimeBound M (10 * W + 60) + (5 * W + 5) ^ 3 := by nlinarith only [hW4, hWleW2, hW2leW3, hM0]
      constructor
      · simp only [unitEnc, List.length_nil]
        have hstep : 2 * (tmLPPrimeStep M).timeOf ((q, (fp, r)), ()) +
            18 * (nat3Enc (q, (fp, r))).length + 12 * 0 +
            16 * (listBitEnc nat2Enc [(r * fp, (q - natPowMod r (q - 2) q) % q)]).length +
            12 * (nat3Enc (q, (fp, r + 1))).length + 50 ≤
            25 * 10 ^ 17 * ((5 * W + 5) * mulTimeBound M (10 * W + 60) + (5 * W + 5) ^ 3) := by
          nlinarith only [hstT, hS1L, hS2L, hEmL, hW_big, hW4]
        have hr_eq : (m + 1) * (25 * 10 ^ 17 * ((5 * W + 5) * mulTimeBound M (10 * W + 60) + (5 * W + 5) ^ 3)) =
            25 * 10 ^ 17 * ((5 * W + 5) * mulTimeBound M (10 * W + 60) + (5 * W + 5) ^ 3) +
              m * (25 * 10 ^ 17 * ((5 * W + 5) * mulTimeBound M (10 * W + 60) + (5 * W + 5) ^ 3)) := by ring
        linarith only [hstep, hih.1, hr_eq]
      · simp only [unitEnc, List.length_nil]
        have hs1 : (tmLPPrimeStep M).spaceOf ((q, (fp, r)), ()) ≤
            30 * mulSpace M (10 * W + 60) + 3 * 10 ^ 7 * W := le_trans hstS (by omega)
        have hs2 : 3 * (nat3Enc (q, (fp, r))).length + 2 * 0 +
            4 * (listBitEnc nat2Enc [(r * fp, (q - natPowMod r (q - 2) q) % q)]).length +
            2 * (nat3Enc (q, (fp, r + 1))).length + 8 ≤
            30 * mulSpace M (10 * W + 60) + 3 * 10 ^ 7 * W := by omega
        exact max_le (max_le hs1 hs2) hih.2
  have hScanT : (tmListScanStream (tmLPPrimeStep M)).timeOf ((q, (fp, 1)), List.replicate cnt ()) ≤
      10 ^ 22 * ((cnt + 1) * (W * mulTimeBound M (10 * W + 60) + W ^ 3)) := by
    have h0 := tmListScanStream_timeOf_le (tmLPPrimeStep M) ((q, (fp, 1)), List.replicate cnt ())
    dsimp only [Prod.fst, Prod.snd] at h0
    have hsb := (hStepBds cnt 1 le_rfl).1
    have hStEnd : (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).1 = (q, (fp, 1 + cnt)) :=
      (listScanRev_logProdPrimeStepFn q fp cnt 1).1
    rw [hStEnd, hUL] at h0
    have h1 : cnt * (25 * 10 ^ 17 * ((5 * W + 5) * mulTimeBound M (10 * W + 60) + (5 * W + 5) ^ 3)) ≤
        10 ^ 21 * ((cnt + 1) * (W * mulTimeBound M (10 * W + 60) + W ^ 3)) := by
      have ha1 : (5 * W + 5) * mulTimeBound M (10 * W + 60) ≤ 7 * (W * mulTimeBound M (10 * W + 60)) := by
        have : 5 * W + 5 ≤ 7 * W := by omega
        calc _ ≤ (7 * W) * mulTimeBound M (10 * W + 60) := Nat.mul_le_mul_right _ this
          _ = 7 * (W * mulTimeBound M (10 * W + 60)) := by ring
      have ha2 : (5 * W + 5) ^ 3 ≤ 343 * W ^ 3 := by
        calc _ ≤ (7 * W) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 343 * W ^ 3 := by ring
      have ha : (5 * W + 5) * mulTimeBound M (10 * W + 60) + (5 * W + 5) ^ 3 ≤ 343 * (W * mulTimeBound M (10 * W + 60) + W ^ 3) := by
        linarith only [ha1, ha2]
      have hb := Nat.mul_le_mul_left (25 * 10 ^ 17) ha
      have hc := Nat.mul_le_mul (show cnt ≤ cnt + 1 by omega) hb
      have hd : (cnt + 1) * (25 * 10 ^ 17 * (343 * (W * mulTimeBound M (10 * W + 60) + W ^ 3))) =
          8575 * 10 ^ 17 * ((cnt + 1) * (W * mulTimeBound M (10 * W + 60) + W ^ 3)) := by ring
      have hz := Nat.zero_le ((cnt + 1) * (W * mulTimeBound M (10 * W + 60) + W ^ 3))
      linarith only [hc, hd, hz]
    have hCW : (cnt + 1) * W ≤ (cnt + 1) * (W * mulTimeBound M (10 * W + 60) + W ^ 3) :=
      Nat.mul_le_mul_left _ (by nlinarith only [hW4, hWleW2, hW2leW3, hM0])
    have hW_CW : W ≤ (cnt + 1) * W := Nat.le_mul_of_pos_left W (by omega)
    have hcnt_CW : cnt ≤ (cnt + 1) * W := le_trans (by omega) (Nat.le_mul_of_pos_right (cnt + 1) (by omega))
    have hcntW : cnt * W ≤ (cnt + 1) * W := Nat.mul_le_mul_right W (by omega)
    linarith only [h0, hsb, h1, hInitStL, hEndStL, hCW, hW_CW, hcnt_CW, hcntW, hW4]
  have hScanS : (tmListScanStream (tmLPPrimeStep M)).spaceOf ((q, (fp, 1)), List.replicate cnt ()) ≤
      30 * mulSpace M (10 * W + 60) + 35 * 10 ^ 6 * W + 100 * (cnt * W) := by
    have h0 := tmListScanStream_spaceOf_le (tmLPPrimeStep M) ((q, (fp, 1)), List.replicate cnt ())
    dsimp only [Prod.fst, Prod.snd] at h0
    have hsb := (hStepBds cnt 1 le_rfl).2
    have hStEnd : (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).1 = (q, (fp, 1 + cnt)) :=
      (listScanRev_logProdPrimeStepFn q fp cnt 1).1
    rw [hStEnd, hUL] at h0
    have hcnt_W : cnt ≤ cnt * W := Nat.le_mul_of_pos_right cnt (by omega)
    have hRecsEq : (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).2 = recs := rfl
    rw [hRecsEq] at h0
    omega
  have hPrepC : (tmLPOuterPrep M).timeOf ((L, (T, (D, q))), p) ≤
        3 * 10 ^ 26 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) + (cnt + 1) * W) ∧
      (tmLPOuterPrep M).spaceOf ((L, (T, (D, q))), p) ≤
        8 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) + 20 * cnt :=
    tmLPOuterPrep_cost M ((L, (T, (D, q))), p)
  have hPrepInL : (pairBitEnc nat3Enc (listBitEnc unitEnc) ((q, (fp, 1)), List.replicate cnt ())).length ≤ 25 * W + 2 * cnt := by
    rw [pairBitEnc_length, hUL]; dsimp only [Prod.fst, Prod.snd]; omega
  have hScanOutL : (pairBitEnc nat3Enc (listBitEnc nat2Enc) ((q, (fp, 1 + cnt)), recs)).length ≤ 30 * W + 20 * (cnt * W) := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hST : (TM2Spec.fst lpOuterStEnc natEnc).timeOf ((L, (T, (D, q))), p) ≤ 360 * W := by simp only [tm2Spec_fst_timeOf]; omega
  have hSS : (TM2Spec.fst lpOuterStEnc natEnc).spaceOf ((L, (T, (D, q))), p) ≤ 200 * W := by simp only [tm2Spec_fst_spaceOf]; omega
  have hStEnd : (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).1 = (q, (fp, 1 + cnt)) :=
    (listScanRev_logProdPrimeStepFn q fp cnt 1).1
  have hScanEq : listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ()) = ((q, (fp, 1 + cnt)), recs) :=
    Prod.ext hStEnd rfl
  have hCW : (cnt + 1) * W ≤ (cnt + 1) * (W * mulTimeBound M (10 * W + 60) + W ^ 3) :=
    Nat.mul_le_mul_left _ (by nlinarith only [hW4, hWleW2, hW2leW3, hM0])
  have hW_CW : W ≤ (cnt + 1) * W := Nat.le_mul_of_pos_left W (by omega)
  have hcnt_CW : cnt ≤ (cnt + 1) * W := le_trans (by omega) (Nat.le_mul_of_pos_right (cnt + 1) (by omega))
  have hcntW_CW : cnt * W ≤ (cnt + 1) * W := Nat.mul_le_mul_right W (by omega)
  dsimp only [tmLPOuterStep, TM2Spec.weaken]
  constructor
  · have hScanT' := comp_t (tmLPOuterPrep M) (tmListScanStream (tmLPPrimeStep M)) ((L, (T, (D, q))), p) hPrepC.1 hScanT
      (l := 90 * W + 25 * (cnt * W) + 2 * cnt)
      (by rw [show listScanRev logProdPrimeStepFn (q, (logApprox L T p, 1))
            (List.replicate (if logApprox L T p = 0 ∨ q = 0 then 0 else D / logApprox L T p) ()) = ((q, (fp, 1 + cnt)), recs) from hScanEq]
          dsimp only [fp, cnt, recs] at hInL hPrepInL hScanOutL ⊢; omega)
    have hSndT : (TM2Spec.snd nat3Enc (listBitEnc nat2Enc)).timeOf ((q, (fp, 1 + cnt)), recs) ≤ 400 * W + 240 * (cnt * W) := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hRecsT := comp_t _ (TM2Spec.snd nat3Enc (listBitEnc nat2Enc)) ((L, (T, (D, q))), p) hScanT'
      (t₂ := 400 * W + 240 * (cnt * W))
      (by change (TM2Spec.snd nat3Enc (listBitEnc nat2Enc)).timeOf (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())) ≤ _
          rw [hScanEq]; exact hSndT)
      (l := 90 * W + 45 * (cnt * W))
      (by change (lpOuterArgEnc ((L, (T, (D, q))), p)).length +
            (pairBitEnc nat3Enc (listBitEnc nat2Enc) (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ()))).length +
            (listBitEnc nat2Enc (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).2).length + 1 ≤ _
          rw [hScanEq]; dsimp only [Prod.snd]; omega)
    have hAll := pair_t _ (TM2Spec.fst lpOuterStEnc natEnc) ((L, (T, (D, q))), p) hRecsT hST (l := 60 * W + 25 * (cnt * W))
      (by change (lpOuterArgEnc ((L, (T, (D, q))), p)).length +
            (listBitEnc nat2Enc (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).2).length +
            (lpOuterStEnc (L, (T, (D, q)))).length + 1 ≤ _
          rw [hScanEq]; dsimp only [Prod.snd]; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hCW, hW_CW, hcnt_CW, hcntW_CW, hW4, hM0])
  · have hScanS' := comp_s_flat (tmLPOuterPrep M) (tmListScanStream (tmLPPrimeStep M)) ((L, (T, (D, q))), p) hPrepC.2 hScanS
      (l := 90 * W + 25 * (cnt * W) + 2 * cnt)
      (s := 12 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) + 4 * 10 ^ 7 * ((cnt + 1) * W))
      (by rw [show listScanRev logProdPrimeStepFn (q, (logApprox L T p, 1))
            (List.replicate (if logApprox L T p = 0 ∨ q = 0 then 0 else D / logApprox L T p) ()) = ((q, (fp, 1 + cnt)), recs) from hScanEq]
          dsimp only [fp, cnt, recs] at hInL hPrepInL hScanOutL ⊢; omega)
      (by nlinarith only [hMS0, hW4, hWleW2, hW_CW, hcnt_CW, hcntW_CW])
      (by nlinarith only [hMS0, hW4, hWleW2, hW_CW, hcnt_CW, hcntW_CW])
    have hSndS : (TM2Spec.snd nat3Enc (listBitEnc nat2Enc)).spaceOf ((q, (fp, 1 + cnt)), recs) ≤ 200 * W + 160 * (cnt * W) := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hRecsS := comp_s_flat _ (TM2Spec.snd nat3Enc (listBitEnc nat2Enc)) ((L, (T, (D, q))), p) hScanS'
      (s₂ := 200 * W + 160 * (cnt * W))
      (by change (TM2Spec.snd nat3Enc (listBitEnc nat2Enc)).spaceOf (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())) ≤ _
          rw [hScanEq]; exact hSndS)
      (l := 90 * W + 45 * (cnt * W))
      (s := 16 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) + 45 * 10 ^ 6 * ((cnt + 1) * W))
      (by change (lpOuterArgEnc ((L, (T, (D, q))), p)).length +
            (pairBitEnc nat3Enc (listBitEnc nat2Enc) (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ()))).length +
            (listBitEnc nat2Enc (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).2).length + 1 ≤ _
          rw [hScanEq]; dsimp only [Prod.snd]; omega)
      (by nlinarith only [hMS0, hW4, hWleW2, hW_CW, hcnt_CW, hcntW_CW])
      (by nlinarith only [hMS0, hW4, hWleW2, hW_CW, hcnt_CW, hcntW_CW])
    have hAll := pair_s_flat _ (TM2Spec.fst lpOuterStEnc natEnc) ((L, (T, (D, q))), p) hRecsS hSS (l := 60 * W + 25 * (cnt * W))
      (s := 2 * 10 ^ 11 * (mulSpace M (10 * W + 60) + W ^ 2) + 5 * 10 ^ 7 * ((cnt + 1) * W))
      (by change (lpOuterArgEnc ((L, (T, (D, q))), p)).length +
            (listBitEnc nat2Enc (listScanRev logProdPrimeStepFn (q, (fp, 1)) (List.replicate cnt ())).2).length +
            (lpOuterStEnc (L, (T, (D, q)))).length + 1 ≤ _
          rw [hScanEq]; dsimp only [Prod.snd]; omega)
      (by nlinarith only [hMS0, hW4, hWleW2, hW_CW, hcnt_CW, hcntW_CW])
      (by nlinarith only [hMS0, hW4, hWleW2, hW_CW, hcnt_CW, hcntW_CW])
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmLPOuterStep

/-- Zero-sentinel generator `D ↦ zeroSentinels D`. -/
private noncomputable def tmZeroSentStep :
    TM2Spec (pairBitEnc natEnc unitEnc) (pairBitEnc (listBitEnc nat2Enc) natEnc) zeroSentStepFn :=
  let mI := TM2Spec.fst natEnc unitEnc
  let m0 := TM2Spec.const (pairBitEnc natEnc unitEnc) natEnc 0
  let m1 := TM2Spec.const (pairBitEnc natEnc unitEnc) natEnc 1
  let mEmit := TM2Spec.comp (TM2Spec.pair mI m0) (tmSingleton nat2Enc)
  let mNext := TM2Spec.comp (TM2Spec.pair mI m1) tmNatAdd
  let mRaw := TM2Spec.pair mEmit mNext
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmZeroSentStep_cost (a : ℕ × Unit) :
    let W := (natEnc a.1).length + 2
    tmZeroSentStep.timeOf a ≤ 5000 * W ∧ tmZeroSentStep.spaceOf a ≤ 500 * W := by
  rcases a with ⟨i, ⟨⟩⟩
  dsimp only
  set W := (natEnc i).length + 2
  have hW2 : 2 ≤ W := by dsimp only [W]; omega
  have hiW : (natEnc i).length ≤ W := by dsimp only [W]; omega
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hInL : (pairBitEnc natEnc unitEnc (i, ())).length ≤ 3 * W := by rw [pairBitEnc_length]; simp only [unitEnc, List.length_nil]; omega
  have hI1L : (natEnc (i + 1)).length ≤ W := le_trans (natEnc_length_succ_le i) (by dsimp only [W]; omega)
  have hRecL : (nat2Enc (i, 0)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h0L]; omega
  have hEmL : (listBitEnc nat2Enc [(i, 0)]).length ≤ 7 * W := by rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hIT : (TM2Spec.fst natEnc unitEnc).timeOf (i, ()) ≤ 30 * W := by simp only [tm2Spec_fst_timeOf, unitEnc, List.length_nil]; omega
  have hIS : (TM2Spec.fst natEnc unitEnc).spaceOf (i, ()) ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf, unitEnc, List.length_nil]; omega
  have hC0T : (TM2Spec.const (pairBitEnc natEnc unitEnc) natEnc 0).timeOf (i, ()) ≤ 30 * W := by simp only [tm2Spec_const_timeOf]; omega
  have hC0S : (TM2Spec.const (pairBitEnc natEnc unitEnc) natEnc 0).spaceOf (i, ()) ≤ 30 * W := by simp only [tm2Spec_const_spaceOf, h0L]; omega
  have hC1T : (TM2Spec.const (pairBitEnc natEnc unitEnc) natEnc 1).timeOf (i, ()) ≤ 30 * W := by simp only [tm2Spec_const_timeOf]; omega
  have hC1S : (TM2Spec.const (pairBitEnc natEnc unitEnc) natEnc 1).spaceOf (i, ()) ≤ 30 * W := by simp only [tm2Spec_const_spaceOf, h1L]; omega
  have hSingC := tmSingleton_cost nat2Enc (i, 0)
  dsimp only [tmZeroSentStep, TM2Spec.weaken]
  constructor
  · have hP0 := pair_t _ _ (i, ()) hIT hC0T (l := 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h0L]; omega)
    have hEmT := comp_t _ (tmSingleton nat2Enc) (i, ()) hP0 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSingC.1) (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hP1 := pair_t _ _ (i, ()) hIT hC1T (l := 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
    have hNxT := comp_t _ tmNatAdd (i, ()) hP1 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_timeOf_le (i, 1)) (l := 8 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
    have hAll := pair_t _ _ (i, ()) hEmT hNxT (l := 12 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll; rw [h1L] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by omega)
  · have hP0 := pair_s_flat _ _ (i, ()) hIS hC0S (l := 5 * W) (s := 80 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h0L]; omega) (by omega) (by omega)
    have hEmS := comp_s_flat _ (tmSingleton nat2Enc) (i, ()) hP0 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSingC.2) (l := 14 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hP1 := pair_s_flat _ _ (i, ()) hIS hC1S (l := 5 * W) (s := 80 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega) (by omega) (by omega)
    have hNxS := comp_s_flat _ tmNatAdd (i, ()) hP1 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_spaceOf_le (i, 1)) (l := 8 * W) (s := 200 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    have hAll := pair_s_flat _ _ (i, ()) hEmS hNxS (l := 12 * W) (s := 500 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmZeroSentStep

private noncomputable def tmZeroSentinels : TM2Spec natEnc (listBitEnc nat2Enc) zeroSentinels :=
  let mD1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  let mPrep := TM2Spec.pair (TM2Spec.const natEnc natEnc 0) (TM2Spec.comp mD1 tmNatToUnits)
  let mRaw := TM2Spec.comp (TM2Spec.comp mPrep (tmListScanStream tmZeroSentStep))
    (TM2Spec.snd natEnc (listBitEnc nat2Enc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmZeroSentinels_cost (D : ℕ) :
    let W := (natEnc D).length + 3
    tmZeroSentinels.timeOf D ≤ 2 * 10 ^ 6 * ((D + 1) * W) ∧
    tmZeroSentinels.spaceOf D ≤ 3000 * ((D + 1) * W) := by
  dsimp only
  set W := (natEnc D).length + 3
  have hW3 : 3 ≤ W := by dsimp only [W]; omega
  have hDW : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hD1L : (natEnc (D + 1)).length ≤ W := le_trans (natEnc_length_succ_le D) (by dsimp only [W]; omega)
  have hUL : (listBitEnc unitEnc (List.replicate (D + 1) ())).length = 2 * (D + 1) := listBitEnc_unitEnc_replicate (D + 1)
  have hOutL : (listBitEnc nat2Enc (zeroSentinels D)).length ≤ 8 * ((D + 1) * W) := by
    have hbd : ∀ r ∈ zeroSentinels D, (nat2Enc r).length ≤ 3 * W := by
      intro r hr
      have hm := (zeroSentinels_perm D).mem_iff.mp hr
      rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h0L]
      have := natEnc_length_mono (show j ≤ D by omega); omega
    have h1 := listBitEnc_length_le_mul nat2Enc hbd
    rw [zeroSentinels_length] at h1
    calc _ ≤ (D + 1) * (2 * (3 * W) + 2) := h1
      _ ≤ (D + 1) * (8 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 8 * ((D + 1) * W) := by ring
  have hStepBds : ∀ (m i : ℕ), i + m ≤ D + 1 →
      listScanTime natEnc unitEnc nat2Enc zeroSentStepFn tmZeroSentStep.timeOf i (List.replicate m ()) ≤ m * (25000 * W) ∧
      listScanSpace natEnc unitEnc nat2Enc zeroSentStepFn tmZeroSentStep.spaceOf i (List.replicate m ()) ≤ 1500 * W := by
    intro m; induction m with
    | zero =>
      intro i hi
      simp only [List.replicate_zero, listScanTime, listScanSpace, zero_mul]
      refine ⟨le_rfl, ?_⟩
      have := le_trans (natEnc_length_mono (show i ≤ D + 1 by omega)) hD1L; omega
    | succ m ih =>
      intro i him
      simp only [List.replicate_succ, listScanTime, listScanSpace]
      dsimp only [zeroSentStepFn]
      have hiL : (natEnc i).length ≤ W := le_trans (natEnc_length_mono (show i ≤ D + 1 by omega)) hD1L
      have hi1L : (natEnc (i + 1)).length ≤ W := le_trans (natEnc_length_mono (show i + 1 ≤ D + 1 by omega)) hD1L
      have hstC := tmZeroSentStep_cost (i, ()); dsimp only [Prod.fst] at hstC
      have hEmL : (listBitEnc nat2Enc [(i, 0)]).length ≤ 7 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h0L]; omega
      have hih := ih (i + 1) (by omega)
      constructor
      · simp only [unitEnc, List.length_nil]
        have hstep : 2 * tmZeroSentStep.timeOf (i, ()) + 18 * (natEnc i).length + 12 * 0 +
            16 * (listBitEnc nat2Enc [(i, 0)]).length + 12 * (natEnc (i + 1)).length + 50 ≤ 25000 * W := by omega
        have hr : (m + 1) * (25000 * W) = 25000 * W + m * (25000 * W) := by ring
        linarith only [hstep, hih.1, hr]
      · simp only [unitEnc, List.length_nil]
        exact max_le (max_le (by omega) (by omega)) hih.2
  have hStEnd : (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ())).1 = D + 1 := by
    simpa using (listScanRev_zeroSentStepFn (D + 1) 0).1
  have hScanEq : listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ()) = (D + 1, zeroSentinels D) :=
    Prod.ext hStEnd rfl
  have hD1_W : D + 1 ≤ (D + 1) * W := Nat.le_mul_of_pos_right _ (by omega)
  have hW_DW : W ≤ (D + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hPrepL : (pairBitEnc natEnc (listBitEnc unitEnc) (0, List.replicate (D + 1) ())).length ≤ 3 * (D + 1) + 2 := by
    rw [pairBitEnc_length, h0L, hUL]; omega
  have hScanOutL : (pairBitEnc natEnc (listBitEnc nat2Enc) (D + 1, zeroSentinels D)).length ≤ 11 * ((D + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  dsimp only [tmZeroSentinels, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) D
      (by simp only [tm2Spec_id_timeOf]; omega : (TM2Spec.id natEnc).timeOf D ≤ 10 * W)
      (by simp only [tm2Spec_const_timeOf]; omega : (TM2Spec.const natEnc natEnc 1).timeOf D ≤ 10 * W)
      (l := 4 * W) (by rw [h1L]; omega)
    have hD1T := comp_t _ tmNatAdd D hP1 (tmNatAdd_timeOf_le (D, 1)) (l := 6 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    have hToUT' : tmNatToUnits.timeOf (D + 1) ≤ 110000 * ((D + 1) * W) := by
      have h := tmNatToUnits_timeOf_le (D + 1)
      have ha : D + 1 + 1 ≤ 2 * (D + 1) := by omega
      have hb : (natEnc (D + 1)).length + 1 ≤ 2 * W := by omega
      have h1 : (D + 1 + 1) * ((natEnc (D + 1)).length + 1) ≤ 4 * ((D + 1) * W) := by
        calc _ ≤ (2 * (D + 1)) * (2 * W) := Nat.mul_le_mul ha hb
          _ = 4 * ((D + 1) * W) := by ring
      nlinarith only [h, h1]
    have hUT := comp_t _ tmNatToUnits D hD1T (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hToUT') (l := 3 * W + 2 * (D + 1))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [hUL]; omega)
    have hPrepT := pair_t (TM2Spec.const natEnc natEnc 0) _ D
      (by simp only [tm2Spec_const_timeOf]; omega : (TM2Spec.const natEnc natEnc 0).timeOf D ≤ 10 * W)
      hUT (l := 2 * W + 2 * (D + 1)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h0L, hUL]; omega)
    have hScanT : (tmListScanStream tmZeroSentStep).timeOf (0, List.replicate (D + 1) ()) ≤ 30000 * ((D + 1) * W) := by
      have h0 := tmListScanStream_timeOf_le tmZeroSentStep (0, List.replicate (D + 1) ())
      dsimp only [Prod.fst, Prod.snd] at h0
      rw [hStEnd, h0L, hUL] at h0
      have hsb := (hStepBds (D + 1) 0 (by omega)).1
      linarith only [h0, hsb, hD1L, hD1_W, hW_DW]
    have hS1T := comp_t _ (tmListScanStream tmZeroSentStep) D hPrepT (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hScanT) (l := 16 * ((D + 1) * W))
      (by change (natEnc D).length + (pairBitEnc natEnc (listBitEnc unitEnc) (0, List.replicate (D + 1) ())).length +
            (pairBitEnc natEnc (listBitEnc nat2Enc) (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ()))).length + 1 ≤ _
          rw [hScanEq]; omega)
    have hSndT : (TM2Spec.snd natEnc (listBitEnc nat2Enc)).timeOf (D + 1, zeroSentinels D) ≤ 120 * ((D + 1) * W) := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hAll := comp_t _ (TM2Spec.snd natEnc (listBitEnc nat2Enc)) D hS1T
      (t₂ := 120 * ((D + 1) * W))
      (by change (TM2Spec.snd natEnc (listBitEnc nat2Enc)).timeOf (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ())) ≤ _
          rw [hScanEq]; exact hSndT)
      (l := 22 * ((D + 1) * W))
      (by change (natEnc D).length + (pairBitEnc natEnc (listBitEnc nat2Enc) (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ()))).length +
            (listBitEnc nat2Enc (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ())).2).length + 1 ≤ _
          rw [hScanEq]; dsimp only [Prod.snd]; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll; rw [h1L] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by linarith only [hD1_W, hW_DW, hW3, hDW])
  · have hP1 := pair_s_flat (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) D
      (by simp only [tm2Spec_id_spaceOf]; omega : (TM2Spec.id natEnc).spaceOf D ≤ 10 * W)
      (by simp only [tm2Spec_const_spaceOf, h1L]; omega : (TM2Spec.const natEnc natEnc 1).spaceOf D ≤ 10 * W)
      (l := 4 * W) (s := 40 * W) (by rw [h1L]; omega) (by omega) (by omega)
    have hD1S := comp_s_flat _ tmNatAdd D hP1 (tmNatAdd_spaceOf_le (D, 1)) (l := 6 * W) (s := 80 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    have hToUS : tmNatToUnits.spaceOf (D + 1) ≤ 1030 * W + 2 * (D + 1) := by
      have h := tmNatToUnits_spaceOf_le (D + 1); omega
    have hUS := comp_s_flat _ tmNatToUnits D hD1S (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hToUS) (l := 3 * W + 2 * (D + 1)) (s := 1060 * W + 10 * (D + 1))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [hUL]; omega) (by omega) (by omega)
    have hPrepS := pair_s_flat (TM2Spec.const natEnc natEnc 0) _ D
      (by simp only [tm2Spec_const_spaceOf, h0L]; omega : (TM2Spec.const natEnc natEnc 0).spaceOf D ≤ 10 * W)
      hUS (l := 2 * W + 2 * (D + 1)) (s := 1100 * W + 20 * (D + 1))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h0L, hUL]; omega) (by omega) (by omega)
    have hScanS : (tmListScanStream tmZeroSentStep).spaceOf (0, List.replicate (D + 1) ()) ≤ 2000 * ((D + 1) * W) := by
      have h0 := tmListScanStream_spaceOf_le tmZeroSentStep (0, List.replicate (D + 1) ())
      dsimp only [Prod.fst, Prod.snd] at h0
      rw [hStEnd, h0L, hUL] at h0
      have hsb := (hStepBds (D + 1) 0 (by omega)).2
      have hOutEq : (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ())).2 = zeroSentinels D := rfl
      rw [hOutEq] at h0
      omega
    have hS1S := comp_s_flat _ (tmListScanStream tmZeroSentStep) D hPrepS (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hScanS) (l := 16 * ((D + 1) * W))
      (s := 2500 * ((D + 1) * W))
      (by change (natEnc D).length + (pairBitEnc natEnc (listBitEnc unitEnc) (0, List.replicate (D + 1) ())).length +
            (pairBitEnc natEnc (listBitEnc nat2Enc) (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ()))).length + 1 ≤ _
          rw [hScanEq]; omega)
      (by omega) (by omega)
    have hSndS : (TM2Spec.snd natEnc (listBitEnc nat2Enc)).spaceOf (D + 1, zeroSentinels D) ≤ 100 * ((D + 1) * W) := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hAll := comp_s_flat _ (TM2Spec.snd natEnc (listBitEnc nat2Enc)) D hS1S
      (s₂ := 100 * ((D + 1) * W))
      (by change (TM2Spec.snd natEnc (listBitEnc nat2Enc)).spaceOf (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ())) ≤ _
          rw [hScanEq]; exact hSndS)
      (l := 22 * ((D + 1) * W)) (s := 3000 * ((D + 1) * W))
      (by change (natEnc D).length + (pairBitEnc natEnc (listBitEnc nat2Enc) (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ()))).length +
            (listBitEnc nat2Enc (listScanRev zeroSentStepFn 0 (List.replicate (D + 1) ())).2).length + 1 ≤ _
          rw [hScanEq]; dsimp only [Prod.snd]; omega)
      (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmZeroSentinels

/-- Collapse step machine for `collapseStepFn`. -/
private abbrev CollapseArg := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)
private abbrev collapseArgEnc : CollapseArg → List Bool := pairBitEnc nat3Enc nat2Enc

private noncomputable def tmCollapseEq : TM2Spec collapseArgEnc boolBitEnc (fun a => decide (a.2.1 = a.1.2.1)) :=
  let mK := TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mCur := TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mRaw := TM2Spec.comp (TM2Spec.pair mK mCur) tmNatEq
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmCollapseSame :
    TM2Spec collapseArgEnc (pairBitEnc (listBitEnc natEnc) nat3Enc)
      (fun a => ([], (a.1.1, (a.1.2.1, (a.1.2.2 + a.2.2) % a.1.1)))) :=
  let mSt := TM2Spec.fst nat3Enc nat2Enc
  let mQ := TM2Spec.comp mSt (TM2Spec.fst natEnc nat2Enc)
  let mCA := TM2Spec.comp mSt (TM2Spec.snd natEnc nat2Enc)
  let mCur := TM2Spec.comp mCA (TM2Spec.fst natEnc natEnc)
  let mAcc := TM2Spec.comp mCA (TM2Spec.snd natEnc natEnc)
  let mV := TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mSum := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mAcc mV) tmNatAdd) mQ) tmNatMod
  let mRaw := TM2Spec.pair (tmListNil collapseArgEnc natEnc) (TM2Spec.pair mQ (TM2Spec.pair mCur mSum))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmCollapseDiff :
    TM2Spec collapseArgEnc (pairBitEnc (listBitEnc natEnc) nat3Enc)
      (fun a => ([a.1.2.2], (a.1.1, (a.2.1, a.2.2 % a.1.1)))) :=
  let mSt := TM2Spec.fst nat3Enc nat2Enc
  let mQ := TM2Spec.comp mSt (TM2Spec.fst natEnc nat2Enc)
  let mAcc := TM2Spec.comp (TM2Spec.comp mSt (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mK := TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mV := TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mVMod := TM2Spec.comp (TM2Spec.pair mV mQ) tmNatMod
  let mEmit := TM2Spec.comp mAcc (tmSingleton natEnc)
  let mRaw := TM2Spec.pair mEmit (TM2Spec.pair mQ (TM2Spec.pair mK mVMod))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmCollapseStep :
    TM2Spec collapseArgEnc (pairBitEnc (listBitEnc natEnc) nat3Enc) collapseStepFn :=
  let mRaw := TM2Spec.cond tmCollapseEq tmCollapseSame tmCollapseDiff
  mRaw.weaken (fun a => by simp [collapseStepFn])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCollapseStep_cost (a : CollapseArg) :
    let W := (natEnc a.1.1).length + (natEnc a.1.2.1).length + (natEnc a.1.2.2).length +
      (natEnc a.2.1).length + (natEnc a.2.2).length + 4
    tmCollapseStep.timeOf a ≤ 10 ^ 11 * W ^ 2 ∧
    tmCollapseStep.spaceOf a ≤ 5 * 10 ^ 5 * W := by
  rcases a with ⟨⟨q, cur, acc⟩, ⟨k, v⟩⟩
  dsimp only
  set W := (natEnc q).length + (natEnc cur).length + (natEnc acc).length +
    (natEnc k).length + (natEnc v).length + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hcurW : (natEnc cur).length ≤ W := by dsimp only [W]; omega
  have haccW : (natEnc acc).length ≤ W := by dsimp only [W]; omega
  have hkW : (natEnc k).length ≤ W := by dsimp only [W]; omega
  have hvW : (natEnc v).length ≤ W := by dsimp only [W]; omega
  have hStL : (nat3Enc (q, (cur, acc))).length ≤ 5 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hStLp : (pairBitEnc natEnc nat2Enc (q, (cur, acc))).length ≤ 5 * W := hStL
  have hRecL : (nat2Enc (k, v)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hRecLp : (pairBitEnc natEnc natEnc (k, v)).length ≤ 3 * W := hRecL
  have hCAL : (nat2Enc (cur, acc)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hCALp : (pairBitEnc natEnc natEnc (cur, acc)).length ≤ 3 * W := hCAL
  have hInL : (collapseArgEnc ((q, (cur, acc)), (k, v))).length ≤ 14 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc nat3Enc nat2Enc ((q, (cur, acc)), (k, v))).length ≤ 14 * W := hInL
  have hStT : (TM2Spec.fst nat3Enc nat2Enc).timeOf ((q, (cur, acc)), (k, v)) ≤ 200 * W := by simp only [tm2Spec_fst_timeOf]; omega
  have hStS : (TM2Spec.fst nat3Enc nat2Enc).spaceOf ((q, (cur, acc)), (k, v)) ≤ 100 * W := by simp only [tm2Spec_fst_spaceOf]; omega
  have hR0T : (TM2Spec.snd nat3Enc nat2Enc).timeOf ((q, (cur, acc)), (k, v)) ≤ 200 * W := by simp only [tm2Spec_snd_timeOf]; omega
  have hR0S : (TM2Spec.snd nat3Enc nat2Enc).spaceOf ((q, (cur, acc)), (k, v)) ≤ 100 * W := by simp only [tm2Spec_snd_spaceOf]; omega
  have hSumL : (natEnc (acc + v)).length ≤ W := le_trans (natEnc_length_add_le acc v) (by dsimp only [W]; omega)
  have hSumML : (natEnc ((acc + v) % q)).length ≤ W := le_trans (natEnc_length_mod_le _ _) hSumL
  have hVML : (natEnc (v % q)).length ≤ W := le_trans (natEnc_length_mod_le _ _) hvW
  have hAccSingL : (listBitEnc natEnc [acc]).length ≤ 3 * W := by rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hEqC : tmCollapseEq.timeOf ((q, (cur, acc)), (k, v)) ≤ 50000 * W ∧ tmCollapseEq.spaceOf ((q, (cur, acc)), (k, v)) ≤ 1000 * W := by
    dsimp only [tmCollapseEq, TM2Spec.weaken]
    constructor
    · have hKT := comp_t _ (TM2Spec.fst natEnc natEnc) ((q, (cur, acc)), (k, v)) hR0T (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hCAT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((q, (cur, acc)), (k, v)) hStT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 24 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hCurT := comp_t _ (TM2Spec.fst natEnc natEnc) ((q, (cur, acc)), (k, v)) hCAT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hP := pair_t _ _ ((q, (cur, acc)), (k, v)) hKT hCurT (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hAll := comp_t _ tmNatEq ((q, (cur, acc)), (k, v)) hP (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatEq_timeOf_le (k, cur)) (l := 20 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; simp only [boolBitEnc, List.length_singleton]; omega)
      dsimp only [Prod.fst, Prod.snd] at hAll
      exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by omega)
    · have hKS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q, (cur, acc)), (k, v)) hR0S (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 20 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hCAS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((q, (cur, acc)), (k, v)) hStS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 24 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hCurS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q, (cur, acc)), (k, v)) hCAS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 20 * W) (s := 300 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hP := pair_s_flat _ _ ((q, (cur, acc)), (k, v)) hKS hCurS (l := 20 * W) (s := 500 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hAll := comp_s_flat _ tmNatEq ((q, (cur, acc)), (k, v)) hP (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatEq_spaceOf_le (k, cur)) (l := 20 * W) (s := 1000 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; simp only [boolBitEnc, List.length_singleton]; omega)
        (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
      refine le_of_eq_of_le ?_ hAll; congr 1
  have hMod1T : tmNatMod.timeOf (acc + v, q) ≤ 2 * 10 ^ 9 * W ^ 2 := by
    have h := tmNatMod_timeOf_le (acc + v, q); dsimp only [Prod.fst, Prod.snd] at h
    have h1 : (natEnc (acc + v)).length + (natEnc q).length + 1 ≤ 2 * W := by omega
    have h2 : ((natEnc (acc + v)).length + (natEnc q).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      calc _ ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 4 * W ^ 2 := by ring
    nlinarith only [h, h2, hW4, hWleW2]
  have hMod1S : tmNatMod.spaceOf (acc + v, q) ≤ 90000 * W := by
    have h := tmNatMod_spaceOf_le (acc + v, q); dsimp only [Prod.fst, Prod.snd] at h; omega
  have hMod2T : tmNatMod.timeOf (v, q) ≤ 2 * 10 ^ 9 * W ^ 2 := by
    have h := tmNatMod_timeOf_le (v, q); dsimp only [Prod.fst, Prod.snd] at h
    have h1 : (natEnc v).length + (natEnc q).length + 1 ≤ 2 * W := by omega
    have h2 : ((natEnc v).length + (natEnc q).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      calc _ ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 4 * W ^ 2 := by ring
    nlinarith only [h, h2, hW4, hWleW2]
  have hMod2S : tmNatMod.spaceOf (v, q) ≤ 90000 * W := by
    have h := tmNatMod_spaceOf_le (v, q); dsimp only [Prod.fst, Prod.snd] at h; omega
  have hSameC : tmCollapseSame.timeOf ((q, (cur, acc)), (k, v)) ≤ 4 * 10 ^ 10 * W ^ 2 ∧ tmCollapseSame.spaceOf ((q, (cur, acc)), (k, v)) ≤ 2 * 10 ^ 5 * W := by
    dsimp only [tmCollapseSame, TM2Spec.weaken]
    have hNilT : (tmListNil collapseArgEnc natEnc).timeOf ((q, (cur, acc)), (k, v)) ≤ 200 * W :=
      le_trans (tmListNil_timeOf_le collapseArgEnc natEnc _) (by omega)
    have hNilS : (tmListNil collapseArgEnc natEnc).spaceOf ((q, (cur, acc)), (k, v)) ≤ 200 * W :=
      le_trans (tmListNil_spaceOf_le collapseArgEnc natEnc _) (by omega)
    constructor
    · have hQT := comp_t _ (TM2Spec.fst natEnc nat2Enc) ((q, (cur, acc)), (k, v)) hStT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 22 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hCAT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((q, (cur, acc)), (k, v)) hStT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 24 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hCurT := comp_t _ (TM2Spec.fst natEnc natEnc) ((q, (cur, acc)), (k, v)) hCAT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hAccT := comp_t _ (TM2Spec.snd natEnc natEnc) ((q, (cur, acc)), (k, v)) hCAT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hVT := comp_t _ (TM2Spec.snd natEnc natEnc) ((q, (cur, acc)), (k, v)) hR0T (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hPAdd := pair_t _ _ ((q, (cur, acc)), (k, v)) hAccT hVT (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hAddT := comp_t _ tmNatAdd ((q, (cur, acc)), (k, v)) hPAdd (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_timeOf_le (acc, v)) (l := 20 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hPMod := pair_t _ _ ((q, (cur, acc)), (k, v)) hAddT hQT (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hSumT := comp_t _ tmNatMod ((q, (cur, acc)), (k, v)) hPMod (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod1T) (l := 22 * W)
        (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hCS := pair_t _ _ ((q, (cur, acc)), (k, v)) hCurT hSumT (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hQCS := pair_t _ _ ((q, (cur, acc)), (k, v)) hQT hCS (l := 22 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hAll := pair_t _ _ ((q, (cur, acc)), (k, v)) hNilT hQCS (l := 24 * W)
        (by simp only [listBitEnc, List.length_nil]; rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      dsimp only [Prod.fst, Prod.snd] at hAll
      exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW4, hWleW2, haccW, hvW])
    · have hQS := comp_s_flat _ (TM2Spec.fst natEnc nat2Enc) ((q, (cur, acc)), (k, v)) hStS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 22 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hCAS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((q, (cur, acc)), (k, v)) hStS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 24 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hCurS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q, (cur, acc)), (k, v)) hCAS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 20 * W) (s := 300 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hAccS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q, (cur, acc)), (k, v)) hCAS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 20 * W) (s := 300 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hVS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q, (cur, acc)), (k, v)) hR0S (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 20 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hPAdd := pair_s_flat _ _ ((q, (cur, acc)), (k, v)) hAccS hVS (l := 20 * W) (s := 500 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hAddS := comp_s_flat _ tmNatAdd ((q, (cur, acc)), (k, v)) hPAdd (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_spaceOf_le (acc, v)) (l := 20 * W) (s := 600 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
        (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
      have hPMod := pair_s_flat _ _ ((q, (cur, acc)), (k, v)) hAddS hQS (l := 20 * W) (s := 800 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hSumS := comp_s_flat _ tmNatMod ((q, (cur, acc)), (k, v)) hPMod (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod1S) (l := 22 * W) (s := 100000 * W)
        (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hCS := pair_s_flat _ _ ((q, (cur, acc)), (k, v)) hCurS hSumS (l := 20 * W) (s := 120000 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hQCS := pair_s_flat _ _ ((q, (cur, acc)), (k, v)) hQS hCS (l := 22 * W) (s := 150000 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hAll := pair_s_flat _ _ ((q, (cur, acc)), (k, v)) hNilS hQCS (l := 24 * W) (s := 2 * 10 ^ 5 * W)
        (by simp only [listBitEnc, List.length_nil]; rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      refine le_of_eq_of_le ?_ hAll; congr 1
  have hDiffC : tmCollapseDiff.timeOf ((q, (cur, acc)), (k, v)) ≤ 4 * 10 ^ 10 * W ^ 2 ∧ tmCollapseDiff.spaceOf ((q, (cur, acc)), (k, v)) ≤ 2 * 10 ^ 5 * W := by
    dsimp only [tmCollapseDiff, TM2Spec.weaken]
    have hSingC := tmSingleton_cost natEnc acc
    constructor
    · have hQT := comp_t _ (TM2Spec.fst natEnc nat2Enc) ((q, (cur, acc)), (k, v)) hStT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 22 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hCAT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((q, (cur, acc)), (k, v)) hStT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 24 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hAccT := comp_t _ (TM2Spec.snd natEnc natEnc) ((q, (cur, acc)), (k, v)) hCAT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hKT := comp_t _ (TM2Spec.fst natEnc natEnc) ((q, (cur, acc)), (k, v)) hR0T (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hVT := comp_t _ (TM2Spec.snd natEnc natEnc) ((q, (cur, acc)), (k, v)) hR0T (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hPMod := pair_t _ _ ((q, (cur, acc)), (k, v)) hVT hQT (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hVMT := comp_t _ tmNatMod ((q, (cur, acc)), (k, v)) hPMod (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod2T) (l := 22 * W)
        (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hEmT := comp_t _ (tmSingleton natEnc) ((q, (cur, acc)), (k, v)) hAccT (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSingC.1) (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hKV := pair_t _ _ ((q, (cur, acc)), (k, v)) hKT hVMT (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hQKV := pair_t _ _ ((q, (cur, acc)), (k, v)) hQT hKV (l := 22 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      have hAll := pair_t _ _ ((q, (cur, acc)), (k, v)) hEmT hQKV (l := 24 * W)
        (by rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW4, hWleW2, haccW])
    · have hQS := comp_s_flat _ (TM2Spec.fst natEnc nat2Enc) ((q, (cur, acc)), (k, v)) hStS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 22 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hCAS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((q, (cur, acc)), (k, v)) hStS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 24 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hAccS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q, (cur, acc)), (k, v)) hCAS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 20 * W) (s := 300 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hKS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q, (cur, acc)), (k, v)) hR0S (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 20 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hVS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q, (cur, acc)), (k, v)) hR0S (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 20 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hPMod := pair_s_flat _ _ ((q, (cur, acc)), (k, v)) hVS hQS (l := 20 * W) (s := 500 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hVMS := comp_s_flat _ tmNatMod ((q, (cur, acc)), (k, v)) hPMod (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod2S) (l := 22 * W) (s := 100000 * W)
        (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hEmS := comp_s_flat _ (tmSingleton natEnc) ((q, (cur, acc)), (k, v)) hAccS (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSingC.2) (l := 20 * W) (s := 500 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hKV := pair_s_flat _ _ ((q, (cur, acc)), (k, v)) hKS hVMS (l := 20 * W) (s := 120000 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hQKV := pair_s_flat _ _ ((q, (cur, acc)), (k, v)) hQS hKV (l := 22 * W) (s := 150000 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      have hAll := pair_s_flat _ _ ((q, (cur, acc)), (k, v)) hEmS hQKV (l := 24 * W) (s := 2 * 10 ^ 5 * W)
        (by rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
      refine le_of_eq_of_le ?_ hAll; congr 1
  have hOutL : (pairBitEnc (listBitEnc natEnc) nat3Enc
      (if decide (k = cur) = true then ([], (q, (cur, (acc + v) % q)))
       else ([acc], (q, (k, v % q))))).length ≤ 14 * W := by
    split_ifs
    · rw [pairBitEnc_length, nat3Enc_length]; simp only [listBitEnc, List.length_nil]; omega
    · rw [pairBitEnc_length, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  dsimp only [tmCollapseStep, TM2Spec.weaken]
  constructor
  · have hAll := cond_t tmCollapseEq tmCollapseSame tmCollapseDiff ((q, (cur, acc)), (k, v)) hEqC.1 (t1 := 4 * 10 ^ 10 * W ^ 2)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · exact hSameC.1
          · exact hDiffC.1)
      (l := 30 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW4, hWleW2])
  · have hAll := cond_s_flat tmCollapseEq tmCollapseSame tmCollapseDiff ((q, (cur, acc)), (k, v)) hEqC.2 (sb := 2 * 10 ^ 5 * W)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · exact hSameC.2
          · exact hDiffC.2)
      (l := 30 * W) (s := 5 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmCollapseEq tmCollapseSame tmCollapseDiff tmCollapseStep

/-- Helper: generate all unsorted `(key, val)` records (`zeroSentinels D ++ logProdPrimeRecs L T D q primes`) and sort them. -/
private noncomputable def tmLogProdSorted (M : MulSpec) :
    TM2Spec (pairBitEnc lpOuterStEnc polyEnc) (listBitEnc nat2Enc)
      (fun p => mergeSortNatPair (zeroSentinels p.1.2.2.1 ++ logProdPrimeRecs p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)) :=
  let mS := TM2Spec.fst lpOuterStEnc polyEnc
  let mD := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mS (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.snd natEnc nat2Enc))
    (TM2Spec.fst natEnc natEnc)
  let mSent := TM2Spec.comp mD tmZeroSentinels
  let mPrimeRecs := TM2Spec.comp (tmListScanStream (tmLPOuterStep M)) (TM2Spec.snd lpOuterStEnc (listBitEnc nat2Enc))
  let mAll := TM2Spec.comp (TM2Spec.pair mSent mPrimeRecs) (tmListAppend nat2Enc)
  let mRaw := TM2Spec.comp mAll tmMergeSortNatPair
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Helper: collapse sorted records `((q, D), rs) ↦ collapseSortedModQ q D rs`. -/
private noncomputable def tmCollapseSorted :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc nat2Enc)) polyEnc
      (fun p => collapseSortedModQ p.1.1 p.1.2 p.2) :=
  let mQD := TM2Spec.fst nat2Enc (listBitEnc nat2Enc)
  let mQ := TM2Spec.comp mQD (TM2Spec.fst natEnc natEnc)
  let mD := TM2Spec.comp mQD (TM2Spec.snd natEnc natEnc)
  let mRS := TM2Spec.snd nat2Enc (listBitEnc nat2Enc)
  let m0 := TM2Spec.const (pairBitEnc nat2Enc (listBitEnc nat2Enc)) natEnc 0
  let m1 := TM2Spec.const (pairBitEnc nat2Enc (listBitEnc nat2Enc)) natEnc 1
  let mD1 := TM2Spec.comp (TM2Spec.pair mD m1) tmNatAdd
  let mFlush := TM2Spec.comp (TM2Spec.pair mD1 m0) (tmSingleton nat2Enc)
  let mRSF := TM2Spec.comp (TM2Spec.pair mRS mFlush) (tmListAppend nat2Enc)
  let mInitSt := TM2Spec.pair mQ (TM2Spec.pair m0 m0)
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mRSF) (tmListScanStream tmCollapseStep)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd nat3Enc polyEnc)) (tmListReverse natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Full `FinTM2` machine computing `((L, (T, (D, q))), primes) ↦ logProdModQ L T D q primes`. -/
noncomputable def tmLogProdModQ (M : MulSpec) :
    TM2Spec (pairBitEnc lpOuterStEnc polyEnc) polyEnc
      (fun p => logProdModQ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) :=
  let mS := TM2Spec.fst lpOuterStEnc polyEnc
  let mDQ := TM2Spec.comp (TM2Spec.comp mS (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.snd natEnc nat2Enc)
  let mQD := TM2Spec.comp mDQ (tmPairSwap natEnc natEnc)
  let mRaw := TM2Spec.comp (TM2Spec.pair mQD (tmLogProdSorted M)) tmCollapseSorted
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogProdSorted_space_arith (a b c d : ℕ) :
    2 * 10 ^ 11 * (b + a) + 7 * 10 ^ 7 * c + 3 * d + 2 * (100 * c + d) ≤
      25 * 10 ^ 10 * (b + a) + 10 ^ 8 * c + 8 * d ∧
    200 * c + 2 * (100 * c + d) ≤
      25 * 10 ^ 10 * (b + a) + 10 ^ 8 * c + 8 * d ∧
    5000 * c + 18 * d + 4 * (100 * c + d) ≤
      3 * 10 ^ 11 * (b + a) + 12 * 10 ^ 7 * c + 30 * d ∧
    25 * 10 ^ 10 * (b + a) + 10 ^ 8 * c + 8 * d + 4 * (100 * c + d) ≤
      3 * 10 ^ 11 * (b + a) + 12 * 10 ^ 7 * c + 30 * d ∧
    3 * 10 ^ 11 * (b + a) + 12 * 10 ^ 7 * c + 30 * d + 2 * (120 * c + d) ≤
      35 * 10 ^ 10 * (b + a) + 15 * 10 ^ 7 * c + 35 * d ∧
    100 * c + 2 * (120 * c + d) ≤
      35 * 10 ^ 10 * (b + a) + 15 * 10 ^ 7 * c + 35 * d ∧
    35 * 10 ^ 10 * (b + a) + 15 * 10 ^ 7 * c + 35 * d + 2 * (120 * c + d) ≤
      4 * 10 ^ 11 * (b + a) + 2 * 10 ^ 8 * c + 40 * d ∧
    200 * c + 2 * (120 * c + d) ≤
      4 * 10 ^ 11 * (b + a) + 2 * 10 ^ 8 * c + 40 * d := by
  omega

private lemma tmLogProdSorted_scan_bds (M : MulSpec) (L T D q : ℕ) (primes : List ℕ) :
    let W := max L (max (natEnc T).length (max (natEnc D).length
      (max (natEnc q).length (maxNatEncLen primes)))) + 4
    let cntFn : ℕ → ℕ := fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr
    let Kpr := (primes.map cntFn).sum
    let K := D + 1 + Kpr
    let M0 := mulTimeBound M (10 * W + 60)
    let MS0 := mulSpace M (10 * W + 60)
    ∀ (ps : List ℕ), (∀ pr ∈ ps, (natEnc pr).length ≤ maxNatEncLen primes) →
      (ps.map cntFn).sum ≤ Kpr →
      listScanTime lpOuterStEnc natEnc nat2Enc logProdAllPrimesStepFn (tmLPOuterStep M).timeOf (L, (T, (D, q))) ps ≤
        ps.length * (7 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3))) +
          (ps.map cntFn).sum * (7 * 10 ^ 27 * (W * M0 + W ^ 3)) ∧
      listScanSpace lpOuterStEnc natEnc nat2Enc logProdAllPrimesStepFn (tmLPOuterStep M).spaceOf (L, (T, (D, q))) ps ≤
        2 * 10 ^ 11 * (MS0 + W ^ 2) + 6 * 10 ^ 7 * (K * W) := by
  dsimp only
  set W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (maxNatEncLen primes)))) + 4
  set cntFn : ℕ → ℕ := fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr
  set Kpr := (primes.map cntFn).sum
  set K := D + 1 + Kpr
  set M0 := mulTimeBound M (10 * W + 60)
  set MS0 := mulSpace M (10 * W + 60)
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ M0 := Nat.zero_le _
  have hMS0 : 0 ≤ MS0 := Nat.zero_le _
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTW : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hDW : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hSL : (lpOuterStEnc (L, (T, (D, q)))).length ≤ 14 * W := by rw [lpOuterStEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  intro ps
  induction ps with
  | nil =>
    intro _ _
    simp only [listScanTime, listScanSpace, List.length_nil, List.map_nil, List.sum_nil, zero_mul, add_zero]
    refine ⟨le_rfl, ?_⟩
    have hW_W2 : W ≤ W ^ 2 := hWleW2
    nlinarith only [hSL, hW4, hW_W2, hMS0]
  | cons pr ps ih =>
    intro hps hsub
    have hprL : (natEnc pr).length ≤ maxNatEncLen primes := hps pr (List.mem_cons_self ..)
    have hcnt_le_Kpr : cntFn pr ≤ Kpr := by
      simp only [List.map_cons, List.sum_cons] at hsub; omega
    have hsub' : (ps.map cntFn).sum ≤ Kpr := by
      simp only [List.map_cons, List.sum_cons] at hsub; omega
    rw [listScanTime, listScanSpace]
    dsimp only [logProdAllPrimesStepFn]
    have hWpr : max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (natEnc pr).length))) + 4 ≤ W := by
      dsimp only [W]; omega
    set Wpr := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (natEnc pr).length))) + 4
    have hstC : (tmLPOuterStep M).timeOf ((L, (T, (D, q))), pr) ≤
          3 * 10 ^ 27 * (Wpr ^ 2 * (mulTimeBound M (10 * Wpr + 60) + Wpr ^ 2) +
            (cntFn pr + 1) * (Wpr * mulTimeBound M (10 * Wpr + 60) + Wpr ^ 3)) ∧
        (tmLPOuterStep M).spaceOf ((L, (T, (D, q))), pr) ≤
          2 * 10 ^ 11 * (mulSpace M (10 * Wpr + 60) + Wpr ^ 2) + 5 * 10 ^ 7 * ((cntFn pr + 1) * Wpr) :=
      tmLPOuterStep_cost M ((L, (T, (D, q))), pr)
    have hMpr : mulTimeBound M (10 * Wpr + 60) ≤ M0 := mulTimeBound_mono M (by omega)
    have hMSpr : mulSpace M (10 * Wpr + 60) ≤ MS0 := mulSpace_mono M (by omega)
    have hWpr2 : Wpr ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWpr 2
    have hWpr3 : Wpr ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left hWpr 3
    have hstT : (tmLPOuterStep M).timeOf ((L, (T, (D, q))), pr) ≤
        3 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (cntFn pr + 1) * (W * M0 + W ^ 3)) := by
      have h1 : Wpr ^ 2 * (mulTimeBound M (10 * Wpr + 60) + Wpr ^ 2) ≤ W ^ 2 * (M0 + W ^ 2) :=
        Nat.mul_le_mul hWpr2 (by omega)
      have h2 : (cntFn pr + 1) * (Wpr * mulTimeBound M (10 * Wpr + 60) + Wpr ^ 3) ≤
          (cntFn pr + 1) * (W * M0 + W ^ 3) :=
        Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul hWpr hMpr; omega)
      exact le_trans hstC.1 (Nat.mul_le_mul_left _ (by omega))
    have hstS : (tmLPOuterStep M).spaceOf ((L, (T, (D, q))), pr) ≤
        2 * 10 ^ 11 * (MS0 + W ^ 2) + 5 * 10 ^ 7 * ((cntFn pr + 1) * W) := by
      have h1 : (cntFn pr + 1) * Wpr ≤ (cntFn pr + 1) * W := Nat.mul_le_mul_left _ hWpr
      exact le_trans hstC.2 (by omega)
    have hEmL : (listBitEnc nat2Enc (logProdRecsForPrime L T D q pr)).length ≤ 12 * (cntFn pr * W) := by
      have hbd : ∀ r ∈ logProdRecsForPrime L T D q pr, (nat2Enc r).length ≤ 5 * W := by
        intro r hr
        have hm := (logProdRecsForPrime_perm L T D q pr).mem_iff.mp hr
        rcases List.mem_map.mp hm with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi; rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]
        split_ifs at hi with h0
        · omega
        · push Not at h0
          have hmul : (i + 1) * logApprox L T pr ≤ D := le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self D _)
          have h1 : (natEnc ((i + 1) * logApprox L T pr)).length ≤ W := le_trans (natEnc_length_mono hmul) (by dsimp only [W]; omega)
          have h2 : (natEnc ((q - natPowMod (i + 1) (q - 2) q) % q)).length ≤ W :=
            le_trans (natEnc_length_mod_le _ _) (le_trans (natEnc_length_sub_le _ _) (by dsimp only [W]; omega))
          omega
      have h1 := listBitEnc_length_le_mul nat2Enc hbd
      rw [logProdRecsForPrime_length] at h1
      calc _ ≤ cntFn pr * (2 * (5 * W) + 2) := h1
        _ ≤ cntFn pr * (12 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 12 * (cntFn pr * W) := by ring
    have hprL_W : (natEnc pr).length ≤ W := by dsimp only [W]; omega
    have hcnt1_K : (cntFn pr + 1) * W ≤ K * W := Nat.mul_le_mul_right W (by dsimp only [K]; omega)
    have hcnt_K : cntFn pr * W ≤ K * W := Nat.mul_le_mul_right W (by dsimp only [K]; omega)
    have hW_KW : W ≤ K * W := Nat.le_mul_of_pos_left W hK1
    have hW_W2 : W ≤ W ^ 2 := hWleW2
    have hih := ih (fun x hx => hps x (List.mem_cons_of_mem pr hx)) hsub'
    constructor
    · simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hW_big : W ≤ W * M0 + W ^ 3 := by nlinarith only [hW4, hWleW2, hW2leW3, hM0]
      have hcntW_big : cntFn pr * W ≤ cntFn pr * (W * M0 + W ^ 3) := Nat.mul_le_mul_left _ hW_big
      have hstep : 2 * (tmLPOuterStep M).timeOf ((L, (T, (D, q))), pr) +
          18 * (lpOuterStEnc (L, (T, (D, q)))).length + 12 * (natEnc pr).length +
          16 * (listBitEnc nat2Enc (logProdRecsForPrime L T D q pr)).length +
          12 * (lpOuterStEnc (L, (T, (D, q)))).length + 50 ≤
          7 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3)) +
            cntFn pr * (7 * 10 ^ 27 * (W * M0 + W ^ 3)) := by
        have hexp : 3 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (cntFn pr + 1) * (W * M0 + W ^ 3)) =
            3 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3)) + cntFn pr * (3 * 10 ^ 27 * (W * M0 + W ^ 3)) := by ring
        nlinarith only [hstT, hexp, hSL, hprL_W, hEmL, hW_big, hcntW_big, hW4]
      have hr_eq : (ps.length + 1) * (7 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3))) +
          (cntFn pr + (ps.map cntFn).sum) * (7 * 10 ^ 27 * (W * M0 + W ^ 3)) =
          (7 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3)) + cntFn pr * (7 * 10 ^ 27 * (W * M0 + W ^ 3))) +
          (ps.length * (7 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3))) +
            (ps.map cntFn).sum * (7 * 10 ^ 27 * (W * M0 + W ^ 3))) := by ring
      linarith only [hstep, hih.1, hr_eq]
    · have hs1 : (tmLPOuterStep M).spaceOf ((L, (T, (D, q))), pr) ≤
          2 * 10 ^ 11 * (MS0 + W ^ 2) + 6 * 10 ^ 7 * (K * W) := by omega
      have hs2 : 3 * (lpOuterStEnc (L, (T, (D, q)))).length + 2 * (natEnc pr).length +
          4 * (listBitEnc nat2Enc (logProdRecsForPrime L T D q pr)).length +
          2 * (lpOuterStEnc (L, (T, (D, q)))).length + 8 ≤
          2 * 10 ^ 11 * (MS0 + W ^ 2) + 6 * 10 ^ 7 * (K * W) := by omega
      exact max_le (max_le hs1 hs2) hih.2

private lemma tmLogProdSorted_cost (M : MulSpec) (p : LPOuterSt × List ℕ) :
    let L := p.1.1; let T := p.1.2.1; let D := p.1.2.2.1; let q := p.1.2.2.2; let primes := p.2
    let W := max L (max (natEnc T).length (max (natEnc D).length
      (max (natEnc q).length (maxNatEncLen primes)))) + 4
    let K := D + 1 + (primes.map (fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr)).sum
    (tmLogProdSorted M).timeOf p ≤
      5 * 10 ^ 29 * ((primes.length + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
        K * (W * mulTimeBound M (10 * W + 60) + W ^ 3 + W * (Nat.log 2 (K + 1) + 2))) ∧
    (tmLogProdSorted M).spaceOf p ≤
      4 * 10 ^ 11 * (mulSpace M (10 * W + 60) + W ^ 2) + 2 * 10 ^ 8 * (K * W) + 40 * (polyEnc primes).length := by
  rcases p with ⟨⟨L, T, D, q⟩, primes⟩
  dsimp only
  set W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (maxNatEncLen primes)))) + 4
  set cntFn : ℕ → ℕ := fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr
  set Kpr := (primes.map cntFn).sum
  set K := D + 1 + Kpr
  set M0 := mulTimeBound M (10 * W + 60)
  set MS0 := mulSpace M (10 * W + 60)
  set U := (primes.length + 1) * W ^ 2 * (M0 + W ^ 2) + K * (W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2))
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ M0 := Nat.zero_le _
  have hMS0 : 0 ≤ MS0 := Nat.zero_le _
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTW : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hDW : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hSL : (lpOuterStEnc (L, (T, (D, q)))).length ≤ 14 * W := by rw [lpOuterStEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hPrL : (polyEnc primes).length ≤ 3 * (primes.length * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := primes) (W := W)
      (fun pr hpr => le_trans (natEnc_length_le_maxNatEncLen hpr) (by dsimp only [W]; omega))
    calc _ ≤ primes.length * (2 * W + 2) := h1
      _ ≤ primes.length * (3 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (primes.length * W) := by ring
  have hInL : (pairBitEnc lpOuterStEnc polyEnc ((L, (T, (D, q))), primes)).length ≤ 30 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN3L : (nat3Enc (T, (D, q))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN3Lp : (pairBitEnc natEnc nat2Enc (T, (D, q))).length ≤ 10 * W := hN3L
  have hN2L : (nat2Enc (D, q)).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN2Lp : (pairBitEnc natEnc natEnc (D, q)).length ≤ 5 * W := hN2L
  have hPrRecsLen : (logProdPrimeRecs L T D q primes).length = Kpr := by
    have hp := (listScanRev_logProdAllPrimes L T D q primes).2.length_eq
    rw [hp, List.length_flatten, List.map_map]
    dsimp only [Kpr, cntFn]
    congr 1; apply List.map_congr_left; intro pr _; exact logProdRecsForPrime_length L T D q pr
  have hRecBd : ∀ r ∈ logProdPrimeRecs L T D q primes, (natEnc r.1).length ≤ W ∧ (nat2Enc r).length ≤ 5 * W := by
    intro r hr
    have hm := (listScanRev_logProdAllPrimes L T D q primes).2.mem_iff.mp hr
    rcases List.mem_flatten.mp hm with ⟨l, hl, hrl⟩
    rcases List.mem_map.mp hl with ⟨pr, _, rfl⟩
    have hm' := (logProdRecsForPrime_perm L T D q pr).mem_iff.mp hrl
    rcases List.mem_map.mp hm' with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    split_ifs at hi with h0
    · omega
    · push Not at h0
      have hmul : (i + 1) * logApprox L T pr ≤ D := le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self D _)
      have h1 : (natEnc ((i + 1) * logApprox L T pr)).length ≤ W := le_trans (natEnc_length_mono hmul) (by dsimp only [W]; omega)
      have h2 : (natEnc ((q - natPowMod (i + 1) (q - 2) q) % q)).length ≤ W :=
        le_trans (natEnc_length_mod_le _ _) (le_trans (natEnc_length_sub_le _ _) (by dsimp only [W]; omega))
      refine ⟨h1, ?_⟩
      rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hPrRecsEncL : (listBitEnc nat2Enc (logProdPrimeRecs L T D q primes)).length ≤ 12 * (Kpr * W) := by
    have h1 := listBitEnc_length_le_mul nat2Enc (fun r hr => (hRecBd r hr).2)
    rw [hPrRecsLen] at h1
    calc _ ≤ Kpr * (2 * (5 * W) + 2) := h1
      _ ≤ Kpr * (12 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 12 * (Kpr * W) := by ring
  have hSentEncL : (listBitEnc nat2Enc (zeroSentinels D)).length ≤ 12 * ((D + 1) * W) := by
    have hbd : ∀ r ∈ zeroSentinels D, (nat2Enc r).length ≤ 5 * W := by
      intro r hr
      have hm := (zeroSentinels_perm D).mem_iff.mp hr
      rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj; rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]
      rw [natEnc_length_zero]; have := natEnc_length_mono (show j ≤ D by omega); dsimp only [W]; omega
    have h1 := listBitEnc_length_le_mul nat2Enc hbd
    rw [zeroSentinels_length] at h1
    calc _ ≤ (D + 1) * (2 * (5 * W) + 2) := h1
      _ ≤ (D + 1) * (12 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 12 * ((D + 1) * W) := by ring
  have hAllRecsLen : (zeroSentinels D ++ logProdPrimeRecs L T D q primes).length = K := by
    rw [List.length_append, zeroSentinels_length, hPrRecsLen]
  have hAllRecsEncL : (listBitEnc nat2Enc (zeroSentinels D ++ logProdPrimeRecs L T D q primes)).length ≤ 12 * (K * W) := by
    rw [listBitEnc_append, List.length_append]
    have hsplit : 12 * (K * W) = 12 * ((D + 1) * W) + 12 * (Kpr * W) := by dsimp only [K]; ring
    omega
  have hAllRecsKeyW : ∀ r ∈ (zeroSentinels D ++ logProdPrimeRecs L T D q primes), (natEnc r.1).length ≤ W := by
    intro r hr
    rcases List.mem_append.mp hr with hs | hp
    · have hm := (zeroSentinels_perm D).mem_iff.mp hs
      rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj; exact le_trans (natEnc_length_mono (show j ≤ D by omega)) (by dsimp only [W]; omega)
    · exact (hRecBd r hp).1
  have hSortedEncL : (listBitEnc nat2Enc (mergeSortNatPair (zeroSentinels D ++ logProdPrimeRecs L T D q primes))).length ≤ 12 * (K * W) := by
    have hperm := mergeSortNatPair_perm (zeroSentinels D ++ logProdPrimeRecs L T D q primes)
    have hbd : ∀ r ∈ mergeSortNatPair (zeroSentinels D ++ logProdPrimeRecs L T D q primes), (nat2Enc r).length ≤ 5 * W := by
      intro r hr
      rcases List.mem_append.mp (hperm.mem_iff.mp hr) with hs | hp
      · have hm := (zeroSentinels_perm D).mem_iff.mp hs
        rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj; rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]
        rw [natEnc_length_zero]; have := natEnc_length_mono (show j ≤ D by omega); dsimp only [W]; omega
      · exact (hRecBd r hp).2
    have h1 := listBitEnc_length_le_mul nat2Enc hbd
    rw [hperm.length_eq, hAllRecsLen] at h1
    calc _ ≤ K * (2 * (5 * W) + 2) := h1
      _ ≤ K * (12 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 12 * (K * W) := by ring
  -- Bound the outer stream scan over `primes`
  have hScanBds := tmLogProdSorted_scan_bds M L T D q primes
  have hScanStEnd : (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).1 = (L, (T, (D, q))) :=
    (listScanRev_logProdAllPrimes L T D q primes).1
  have hScanResEq : listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes = ((L, (T, (D, q))), logProdPrimeRecs L T D q primes) :=
    Prod.ext hScanStEnd rfl
  have hScanOutL : (pairBitEnc lpOuterStEnc (listBitEnc nat2Enc) ((L, (T, (D, q))), logProdPrimeRecs L T D q primes)).length ≤
      30 * W + 12 * (Kpr * W) := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hW_KW : W ≤ K * W := Nat.le_mul_of_pos_left W hK1
  have hD1W_KW : (D + 1) * W ≤ K * W := Nat.mul_le_mul_right W (by dsimp only [K]; omega)
  have hKprW_KW : Kpr * W ≤ K * W := Nat.mul_le_mul_right W (by dsimp only [K]; omega)
  have hPrW_U : primes.length * W ≤ U := by
    have h1 : primes.length * W ≤ (primes.length + 1) * W ^ 2 :=
      Nat.mul_le_mul (by omega) hWleW2
    have h2 : (primes.length + 1) * W ^ 2 ≤ (primes.length + 1) * W ^ 2 * (M0 + W ^ 2) :=
      Nat.le_mul_of_pos_right _ (by nlinarith only [hW4, hWleW2, hM0])
    dsimp only [U]; omega
  have hKW_U : K * W ≤ U := by
    have h1 : W ≤ W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2) := by nlinarith only [hW4, hWleW2, hW2leW3, hM0]
    have h2 : K * W ≤ K * (W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) := Nat.mul_le_mul_left K h1
    dsimp only [U]; omega
  have hW_U : W ≤ U := le_trans hW_KW hKW_U
  have hZeroC := tmZeroSentinels_cost D
  have hWD_le : (natEnc D).length + 3 ≤ W := by dsimp only [W]; omega
  have hZeroT : tmZeroSentinels.timeOf D ≤ 2 * 10 ^ 6 * (K * W) := by
    have h1 : (D + 1) * ((natEnc D).length + 3) ≤ (D + 1) * W := Nat.mul_le_mul_left _ hWD_le
    exact le_trans hZeroC.1 (by nlinarith only [h1, hD1W_KW])
  have hZeroS : tmZeroSentinels.spaceOf D ≤ 3000 * (K * W) := by
    have h1 : (D + 1) * ((natEnc D).length + 3) ≤ (D + 1) * W := Nat.mul_le_mul_left _ hWD_le
    exact le_trans hZeroC.2 (by nlinarith only [h1, hD1W_KW])
  have hScanC := hScanBds primes (fun pr hpr => natEnc_length_le_maxNatEncLen hpr) le_rfl
  have hScanT : (tmListScanStream (tmLPOuterStep M)).timeOf ((L, (T, (D, q))), primes) ≤ 15 * 10 ^ 27 * U := by
    have h0 := tmListScanStream_timeOf_le (tmLPOuterStep M) ((L, (T, (D, q))), primes)
    dsimp only [Prod.fst, Prod.snd] at h0
    rw [hScanStEnd] at h0
    have hPrL' : (listBitEnc natEnc primes).length ≤ 3 * (primes.length * W) := hPrL
    have h2 : primes.length * (7 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3))) +
        Kpr * (7 * 10 ^ 27 * (W * M0 + W ^ 3)) ≤ 14 * 10 ^ 27 * U := by
      have ha : W * M0 + W ^ 3 ≤ W ^ 2 * (M0 + W ^ 2) := by
        have hwm : W * M0 ≤ W ^ 2 * M0 := Nat.mul_le_mul_right M0 hWleW2
        have hw3 : W ^ 3 ≤ W ^ 2 * W ^ 2 := by nlinarith only [hW4, hWleW2, hW2leW3]
        have hdist : W ^ 2 * (M0 + W ^ 2) = W ^ 2 * M0 + W ^ 2 * W ^ 2 := by ring
        omega
      have hb : primes.length * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3)) ≤
          2 * ((primes.length + 1) * W ^ 2 * (M0 + W ^ 2)) := by
        calc primes.length * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3))
            ≤ (primes.length + 1) * (2 * (W ^ 2 * (M0 + W ^ 2))) := Nat.mul_le_mul (by omega) (by omega)
          _ = 2 * ((primes.length + 1) * W ^ 2 * (M0 + W ^ 2)) := by ring
      have hc : Kpr * (W * M0 + W ^ 3) ≤ K * (W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) :=
        Nat.mul_le_mul (by dsimp only [K]; omega) (by omega)
      have hb' : primes.length * (7 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3))) ≤
          14 * 10 ^ 27 * ((primes.length + 1) * W ^ 2 * (M0 + W ^ 2)) := by
        have := Nat.mul_le_mul_left (7 * 10 ^ 27) hb
        linarith only [this]
      have hc' : Kpr * (7 * 10 ^ 27 * (W * M0 + W ^ 3)) ≤
          7 * 10 ^ 27 * (K * (W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2))) := by
        have := Nat.mul_le_mul_left (7 * 10 ^ 27) hc
        linarith only [this]
      dsimp only [U]
      have hz := Nat.zero_le (K * (W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)))
      linarith only [hb', hc', hz]
    dsimp only [Kpr] at h2
    have hScanTm : listScanTime lpOuterStEnc natEnc nat2Enc logProdAllPrimesStepFn (tmLPOuterStep M).timeOf (L, (T, (D, q))) primes ≤
        primes.length * (7 * 10 ^ 27 * (W ^ 2 * (M0 + W ^ 2) + (W * M0 + W ^ 3))) +
          (List.map cntFn primes).sum * (7 * 10 ^ 27 * (W * M0 + W ^ 3)) := hScanC.1
    linarith only [h0, hScanTm, h2, hSL, hPrL', hPrRecsEncL, hKprW_KW, hKW_U, hPrW_U, hW_U, hW4]
  have hScanS : (tmListScanStream (tmLPOuterStep M)).spaceOf ((L, (T, (D, q))), primes) ≤
      2 * 10 ^ 11 * (MS0 + W ^ 2) + 7 * 10 ^ 7 * (K * W) + 3 * (polyEnc primes).length := by
    have h0 := tmListScanStream_spaceOf_le (tmLPOuterStep M) ((L, (T, (D, q))), primes)
    dsimp only [Prod.fst, Prod.snd] at h0
    rw [hScanStEnd] at h0
    have hEq2 : (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2 = logProdPrimeRecs L T D q primes := rfl
    rw [hEq2] at h0
    have hScanSp : listScanSpace lpOuterStEnc natEnc nat2Enc logProdAllPrimesStepFn (tmLPOuterStep M).spaceOf (L, (T, (D, q))) primes ≤
        2 * 10 ^ 11 * (MS0 + W ^ 2) + 6 * 10 ^ 7 * (K * W) := hScanC.2
    have hPrEnc : (listBitEnc natEnc primes).length = (polyEnc primes).length := rfl
    rw [hPrEnc] at h0
    omega
  have hSortC := tmMergeSortNatPair_cost (zeroSentinels D ++ logProdPrimeRecs L T D q primes) hAllRecsKeyW
  have hSortT : tmMergeSortNatPair.timeOf (zeroSentinels D ++ logProdPrimeRecs L T D q primes) ≤ 10 ^ 4 * U := by
    rw [hAllRecsLen] at hSortC
    have h1 : (listBitEnc nat2Enc (zeroSentinels D ++ logProdPrimeRecs L T D q primes)).length + K * (W + 1) + 1 ≤
        16 * (K * W) := by
      have hK_KW : K ≤ K * W := Nat.le_mul_of_pos_right K (by omega)
      have h1_KW : 1 ≤ K * W := le_trans (by omega) hW_KW
      have hexp : K * (W + 1) = K * W + K := by ring
      omega
    have h2 : 400 * (Nat.log 2 (K + 1) + 2) * (16 * (K * W)) = 6400 * (K * (W * (Nat.log 2 (K + 1) + 2))) := by ring
    have h3 : K * (W * (Nat.log 2 (K + 1) + 2)) ≤ U := by
      have : W * (Nat.log 2 (K + 1) + 2) ≤ W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2) := by omega
      have := Nat.mul_le_mul_left K this
      dsimp only [U]; omega
    have h4 := le_trans hSortC.1 (Nat.mul_le_mul_left _ h1)
    nlinarith only [h4, h2, h3]
  have hSortS : tmMergeSortNatPair.spaceOf (zeroSentinels D ++ logProdPrimeRecs L T D q primes) ≤ 200 * (K * W) := by
    have h1_KW : 25 ≤ 25 * (K * W) := Nat.le_mul_of_pos_right 25 (by nlinarith only [hK1, hW4])
    omega
  have hAppT : (tmListAppend nat2Enc).timeOf (zeroSentinels D, logProdPrimeRecs L T D q primes) ≤ 100 * (K * W) := by
    have h := tmListAppend_timeOf_le nat2Enc (zeroSentinels D, logProdPrimeRecs L T D q primes)
    dsimp only [Prod.fst, Prod.snd] at h
    have h1_KW : 12 ≤ 12 * (K * W) := Nat.le_mul_of_pos_right 12 (by nlinarith only [hK1, hW4])
    omega
  have hAppS : (tmListAppend nat2Enc).spaceOf (zeroSentinels D, logProdPrimeRecs L T D q primes) ≤ 100 * (K * W) := by
    have h := tmListAppend_spaceOf_le nat2Enc (zeroSentinels D, logProdPrimeRecs L T D q primes)
    dsimp only [Prod.fst, Prod.snd] at h
    have h1_KW : 3 ≤ 3 * (K * W) := Nat.le_mul_of_pos_right 3 (by nlinarith only [hK1, hW4])
    omega
  have hSLp : (pairBitEnc natEnc nat3Enc (L, (T, (D, q)))).length ≤ 14 * W := hSL
  have hPairRecsL : (pairBitEnc (listBitEnc nat2Enc) (listBitEnc nat2Enc)
      (zeroSentinels D, logProdPrimeRecs L T D q primes)).length ≤ 40 * (K * W) := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  dsimp only [tmLogProdSorted, TM2Spec.weaken]
  constructor
  · have hST : (TM2Spec.fst lpOuterStEnc polyEnc).timeOf ((L, (T, (D, q))), primes) ≤ 300 * W + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hN3T := comp_t _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), primes) hST (t₂ := 200 * W)
      (by simp only [tm2Spec_snd_timeOf]; omega)
      (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hN2T := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, q))), primes) hN3T (t₂ := 200 * W)
      (by simp only [tm2Spec_snd_timeOf]; omega)
      (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDT := comp_t _ (TM2Spec.fst natEnc natEnc) ((L, (T, (D, q))), primes) hN2T (t₂ := 100 * W)
      (by simp only [tm2Spec_fst_timeOf]; omega)
      (l := 50 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hSentT := comp_t _ tmZeroSentinels ((L, (T, (D, q))), primes) hDT (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hZeroT) (l := 50 * (K * W) + (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hSndT : (TM2Spec.snd lpOuterStEnc (listBitEnc nat2Enc)).timeOf ((L, (T, (D, q))), logProdPrimeRecs L T D q primes) ≤
        200 * (K * W) := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hPrRecsT := comp_t (tmListScanStream (tmLPOuterStep M)) (TM2Spec.snd lpOuterStEnc (listBitEnc nat2Enc)) ((L, (T, (D, q))), primes) hScanT
      (t₂ := 200 * (K * W))
      (by change (TM2Spec.snd lpOuterStEnc (listBitEnc nat2Enc)).timeOf (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes) ≤ _
          rw [hScanResEq]; exact hSndT)
      (l := 100 * (K * W) + (polyEnc primes).length)
      (by change (pairBitEnc lpOuterStEnc polyEnc ((L, (T, (D, q))), primes)).length +
            (pairBitEnc lpOuterStEnc (listBitEnc nat2Enc) (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes)).length +
            (listBitEnc nat2Enc (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2).length + 1 ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; omega)
    have hPAll := pair_t _ _ ((L, (T, (D, q))), primes) hSentT hPrRecsT (l := 100 * (K * W) + (polyEnc primes).length)
      (by change (pairBitEnc lpOuterStEnc polyEnc ((L, (T, (D, q))), primes)).length + (listBitEnc nat2Enc (zeroSentinels D)).length +
            (listBitEnc nat2Enc (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2).length + 1 ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; omega)
    have hAllT := comp_t _ (tmListAppend nat2Enc) ((L, (T, (D, q))), primes) hPAll
      (t₂ := 100 * (K * W))
      (by change (tmListAppend nat2Enc).timeOf (zeroSentinels D, (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2) ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; exact hAppT)
      (l := 120 * (K * W) + (polyEnc primes).length)
      (by change (pairBitEnc lpOuterStEnc polyEnc ((L, (T, (D, q))), primes)).length +
            (pairBitEnc (listBitEnc nat2Enc) (listBitEnc nat2Enc) (zeroSentinels D, (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2)).length +
            (listBitEnc nat2Enc (zeroSentinels D ++ (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2)).length + 1 ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; omega)
    have hFinal := comp_t _ tmMergeSortNatPair ((L, (T, (D, q))), primes) hAllT
      (t₂ := 10 ^ 4 * U)
      (by change tmMergeSortNatPair.timeOf (zeroSentinels D ++ (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2) ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; exact hSortT)
      (l := 120 * (K * W) + (polyEnc primes).length)
      (by change (pairBitEnc lpOuterStEnc polyEnc ((L, (T, (D, q))), primes)).length +
            (listBitEnc nat2Enc (zeroSentinels D ++ (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2)).length +
            (listBitEnc nat2Enc (mergeSortNatPair (zeroSentinels D ++ (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2))).length + 1 ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hFinal) (by nlinarith only [hPrL, hPrW_U, hKW_U, hW_U, hW4])
  · have hSS : (TM2Spec.fst lpOuterStEnc polyEnc).spaceOf ((L, (T, (D, q))), primes) ≤ 200 * W + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hN3S := comp_s_flat _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), primes) hSS (s₂ := 150 * W)
      (by simp only [tm2Spec_snd_spaceOf]; omega)
      (l := 60 * W + (polyEnc primes).length) (s := 400 * W + 12 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hN2S := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, q))), primes) hN3S (s₂ := 150 * W)
      (by simp only [tm2Spec_snd_spaceOf]; omega)
      (l := 60 * W + (polyEnc primes).length) (s := 600 * W + 14 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((L, (T, (D, q))), primes) hN2S (s₂ := 100 * W)
      (by simp only [tm2Spec_fst_spaceOf]; omega)
      (l := 50 * W + (polyEnc primes).length) (s := 800 * W + 16 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hSentS := comp_s_flat _ tmZeroSentinels ((L, (T, (D, q))), primes) hDS (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hZeroS)
      (l := 50 * (K * W) + (polyEnc primes).length) (s := 5000 * (K * W) + 18 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hSndS : (TM2Spec.snd lpOuterStEnc (listBitEnc nat2Enc)).spaceOf ((L, (T, (D, q))), logProdPrimeRecs L T D q primes) ≤
        200 * (K * W) := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hA := tmLogProdSorted_space_arith (W ^ 2) MS0 (K * W) (polyEnc primes).length
    have hPrRecsS := comp_s_flat (tmListScanStream (tmLPOuterStep M)) (TM2Spec.snd lpOuterStEnc (listBitEnc nat2Enc)) ((L, (T, (D, q))), primes) hScanS
      (s₂ := 200 * (K * W))
      (by change (TM2Spec.snd lpOuterStEnc (listBitEnc nat2Enc)).spaceOf (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes) ≤ _
          rw [hScanResEq]; exact hSndS)
      (l := 100 * (K * W) + (polyEnc primes).length)
      (s := 25 * 10 ^ 10 * (MS0 + W ^ 2) + 10 ^ 8 * (K * W) + 8 * (polyEnc primes).length)
      (by change (pairBitEnc lpOuterStEnc polyEnc ((L, (T, (D, q))), primes)).length +
            (pairBitEnc lpOuterStEnc (listBitEnc nat2Enc) (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes)).length +
            (listBitEnc nat2Enc (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2).length + 1 ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; linarith only [hInL, hScanOutL, hPrRecsEncL, hKprW_KW, hW_KW, hW4])
      hA.1 hA.2.1
    have hPAll := pair_s_flat _ _ ((L, (T, (D, q))), primes) hSentS hPrRecsS
      (l := 100 * (K * W) + (polyEnc primes).length)
      (s := 3 * 10 ^ 11 * (MS0 + W ^ 2) + 12 * 10 ^ 7 * (K * W) + 30 * (polyEnc primes).length)
      (by change (pairBitEnc lpOuterStEnc polyEnc ((L, (T, (D, q))), primes)).length + (listBitEnc nat2Enc (zeroSentinels D)).length +
            (listBitEnc nat2Enc (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2).length + 1 ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; linarith only [hInL, hSentEncL, hPrRecsEncL, hD1W_KW, hKprW_KW, hW_KW, hW4])
      hA.2.2.1 hA.2.2.2.1
    have hAllS := comp_s_flat _ (tmListAppend nat2Enc) ((L, (T, (D, q))), primes) hPAll
      (s₂ := 100 * (K * W))
      (by change (tmListAppend nat2Enc).spaceOf (zeroSentinels D, (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2) ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; exact hAppS)
      (l := 120 * (K * W) + (polyEnc primes).length)
      (s := 35 * 10 ^ 10 * (MS0 + W ^ 2) + 15 * 10 ^ 7 * (K * W) + 35 * (polyEnc primes).length)
      (by change (pairBitEnc lpOuterStEnc polyEnc ((L, (T, (D, q))), primes)).length +
            (pairBitEnc (listBitEnc nat2Enc) (listBitEnc nat2Enc) (zeroSentinels D, (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2)).length +
            (listBitEnc nat2Enc (zeroSentinels D ++ (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2)).length + 1 ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; linarith only [hInL, hPairRecsL, hAllRecsEncL, hW_KW, hW4])
      hA.2.2.2.2.1 hA.2.2.2.2.2.1
    have hAll := comp_s_flat _ tmMergeSortNatPair ((L, (T, (D, q))), primes) hAllS
      (s₂ := 200 * (K * W))
      (by change tmMergeSortNatPair.spaceOf (zeroSentinels D ++ (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2) ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; exact hSortS)
      (l := 120 * (K * W) + (polyEnc primes).length)
      (s := 4 * 10 ^ 11 * (MS0 + W ^ 2) + 2 * 10 ^ 8 * (K * W) + 40 * (polyEnc primes).length)
      (by change (pairBitEnc lpOuterStEnc polyEnc ((L, (T, (D, q))), primes)).length +
            (listBitEnc nat2Enc (zeroSentinels D ++ (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2)).length +
            (listBitEnc nat2Enc (mergeSortNatPair (zeroSentinels D ++ (listScanRev logProdAllPrimesStepFn (L, (T, (D, q))) primes).2))).length + 1 ≤ _
          rw [hScanResEq]; dsimp only [Prod.snd]; linarith only [hInL, hAllRecsEncL, hSortedEncL, hW_KW, hW4])
      hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmLogProdSorted

private lemma tmCollapseSorted_cost (q D : ℕ) (rs : List (ℕ × ℕ)) {W : ℕ}
    (hqW : (natEnc q).length + 4 ≤ W) (hDW : (natEnc D).length + 4 ≤ W)
    (hrsW : ∀ r ∈ rs, (natEnc r.1).length + 4 ≤ W ∧ (natEnc r.2).length + 4 ≤ W)
    (hq0 : 0 < q ∨ ∀ r ∈ rs, r.2 = 0) :
    tmCollapseSorted.timeOf ((q, D), rs) ≤ 10 ^ 14 * ((rs.length + 1) * W ^ 2) ∧
    tmCollapseSorted.spaceOf ((q, D), rs) ≤ 5 * 10 ^ 6 * ((rs.length + 1) * W) := by
  set K := rs.length + 1
  have hW4 : 4 ≤ W := by omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hD1L : (natEnc (D + 1)).length ≤ W := le_trans (natEnc_length_succ_le D) (by omega)
  have hQDL : (nat2Enc (q, D)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hQDLp : (pairBitEnc natEnc natEnc (q, D)).length ≤ 4 * W := hQDL
  have hRsEncL : (listBitEnc nat2Enc rs).length ≤ 10 * (rs.length * W) := by
    have hbd : ∀ r ∈ rs, (nat2Enc r).length ≤ 4 * W := by
      intro r hr; rcases hrsW r hr with ⟨h1, h2⟩; rw [nat2Enc_length]; omega
    have h1 := listBitEnc_length_le_mul nat2Enc hbd
    calc _ ≤ rs.length * (2 * (4 * W) + 2) := h1
      _ ≤ rs.length * (10 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 10 * (rs.length * W) := by ring
  have hFlushRecL : (nat2Enc (D + 1, 0)).length ≤ 3 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h0L]; omega
  have hFlushL : (listBitEnc nat2Enc [(D + 1, 0)]).length ≤ 8 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hRSFEncL : (listBitEnc nat2Enc (rs ++ [(D + 1, 0)])).length ≤ 10 * (K * W) := by
    rw [listBitEnc_append, List.length_append]
    have hexp : 10 * (K * W) = 10 * (rs.length * W) + 10 * W := by dsimp only [K]; ring
    omega
  have hW_KW : W ≤ K * W := Nat.le_mul_of_pos_left W hK1
  have hrsW_KW : rs.length * W ≤ K * W := Nat.mul_le_mul_right W (by dsimp only [K]; omega)
  have hInL : (pairBitEnc nat2Enc (listBitEnc nat2Enc) ((q, D), rs)).length ≤ 18 * (K * W) := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]
    have hexp : K * W = rs.length * W + W := by dsimp only [K]; ring
    omega
  have hInitStL : (nat3Enc (q, (0, 0))).length ≤ 3 * W := by
    rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h0L]; omega
  have hScanBds : ∀ (xs : List (ℕ × ℕ)) (cur acc : ℕ),
      (natEnc cur).length ≤ W → (natEnc acc).length ≤ W → (0 < q ∨ acc = 0) →
      (∀ r ∈ xs, (natEnc r.1).length ≤ W ∧ (natEnc r.2).length ≤ W) →
      (0 < q ∨ ∀ r ∈ xs, r.2 = 0) →
      (natEnc (listScanRev collapseStepFn (q, (cur, acc)) xs).1.2.1).length ≤ W ∧
      (natEnc (listScanRev collapseStepFn (q, (cur, acc)) xs).1.2.2).length ≤ W ∧
      (listScanRev collapseStepFn (q, (cur, acc)) xs).1.1 = q ∧
      (listBitEnc natEnc (listScanRev collapseStepFn (q, (cur, acc)) xs).2).length ≤ 3 * (xs.length * W) ∧
      listScanTime nat3Enc nat2Enc natEnc collapseStepFn tmCollapseStep.timeOf (q, (cur, acc)) xs ≤
        xs.length * (6 * 10 ^ 12 * W ^ 2) ∧
      listScanSpace nat3Enc nat2Enc natEnc collapseStepFn tmCollapseStep.spaceOf (q, (cur, acc)) xs ≤
        3 * 10 ^ 6 * W := by
    intro xs
    induction xs with
    | nil =>
      intro cur acc hcur hacc _ _ _
      simp only [listScanRev, listScanTime, listScanSpace, listBitEnc, List.length_nil, zero_mul]
      refine ⟨hcur, hacc, trivial, by omega, by omega, ?_⟩
      have hst : (nat3Enc (q, (cur, acc))).length ≤ 6 * W := by
        rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
      omega
    | cons r xs ih =>
      intro cur acc hcur hacc hqacc hxs hqxs
      rcases hxs r (List.mem_cons_self ..) with ⟨hkL, hvL⟩
      have hWst : (natEnc q).length + (natEnc cur).length + (natEnc acc).length +
          (natEnc r.1).length + (natEnc r.2).length + 4 ≤ 5 * W := by omega
      have hstC := tmCollapseStep_cost ((q, (cur, acc)), r); dsimp only [Prod.fst, Prod.snd] at hstC
      have hstT : tmCollapseStep.timeOf ((q, (cur, acc)), r) ≤ 25 * 10 ^ 11 * W ^ 2 := by
        have h1 : ((natEnc q).length + (natEnc cur).length + (natEnc acc).length +
            (natEnc r.1).length + (natEnc r.2).length + 4) ^ 2 ≤ 25 * W ^ 2 := by
          calc _ ≤ (5 * W) ^ 2 := Nat.pow_le_pow_left hWst 2
            _ = 25 * W ^ 2 := by ring
        nlinarith only [hstC.1, h1]
      have hstS : tmCollapseStep.spaceOf ((q, (cur, acc)), r) ≤ 25 * 10 ^ 5 * W := by omega
      have hAccModL : (natEnc ((acc + r.2) % q)).length ≤ W ∧ (0 < q ∨ (acc + r.2) % q = 0) := by
        rcases hqacc with hqp | rfl
        · exact ⟨le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ hqp))) (by omega), Or.inl hqp⟩
        · rcases hqxs with hqp | hz
          · exact ⟨le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ hqp))) (by omega), Or.inl hqp⟩
          · have hr0 : r.2 = 0 := hz r (List.mem_cons_self ..)
            simp [hr0, h0L]
      have hVModL : (natEnc (r.2 % q)).length ≤ W ∧ (0 < q ∨ r.2 % q = 0) := by
        rcases hqxs with hqp | hz
        · exact ⟨le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ hqp))) (by omega), Or.inl hqp⟩
        · have hr0 : r.2 = 0 := hz r (List.mem_cons_self ..)
          simp [hr0, h0L]
      have hS0L : (nat3Enc (q, (cur, acc))).length ≤ 6 * W := by
        rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
      have hRL : (nat2Enc r).length ≤ 4 * W := by rw [nat2Enc_length]; omega
      have hqxs' : 0 < q ∨ ∀ r' ∈ xs, r'.2 = 0 := hqxs.imp id (fun h r' hr' => h r' (List.mem_cons_of_mem r hr'))
      have hxs' : ∀ r' ∈ xs, (natEnc r'.1).length ≤ W ∧ (natEnc r'.2).length ≤ W :=
        fun r' hr' => hxs r' (List.mem_cons_of_mem r hr')
      rw [listScanRev, listScanTime, listScanSpace]
      dsimp only [collapseStepFn]
      split_ifs with heq
      · have hih := ih cur ((acc + r.2) % q) hcur hAccModL.1 hAccModL.2 hxs' hqxs'
        have hS1L : (nat3Enc (q, (cur, (acc + r.2) % q))).length ≤ 6 * W := by
          rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
        refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, ?_, ?_⟩
        · simp only [List.append_nil, List.length_cons]
          have h1 : 3 * (xs.length * W) ≤ 3 * ((xs.length + 1) * W) := by
            have := Nat.mul_le_mul_right W (show xs.length ≤ xs.length + 1 by omega); omega
          exact le_trans hih.2.2.2.1 h1
        · simp only [listBitEnc, List.length_nil, List.length_cons]
          have hstep : 2 * tmCollapseStep.timeOf ((q, (cur, acc)), r) + 18 * (nat3Enc (q, (cur, acc))).length +
              12 * (nat2Enc r).length + 16 * 0 + 12 * (nat3Enc (q, (cur, (acc + r.2) % q))).length + 50 ≤
              6 * 10 ^ 12 * W ^ 2 := by nlinarith only [hstT, hS0L, hRL, hS1L, hW4, hWleW2]
          have hr_eq : (xs.length + 1) * (6 * 10 ^ 12 * W ^ 2) =
              6 * 10 ^ 12 * W ^ 2 + xs.length * (6 * 10 ^ 12 * W ^ 2) := by ring
          linarith only [hstep, hih.2.2.2.2.1, hr_eq]
        · simp only [listBitEnc, List.length_nil]
          exact max_le (max_le (by omega) (by omega)) hih.2.2.2.2.2
      · have hih := ih r.1 (r.2 % q) hkL hVModL.1 hVModL.2 hxs' hqxs'
        have hS1L : (nat3Enc (q, (r.1, r.2 % q))).length ≤ 6 * W := by
          rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
        have hEmL : (listBitEnc natEnc [acc]).length ≤ 3 * W := by
          rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
        refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, ?_, ?_⟩
        · dsimp only [Prod.fst, Prod.snd]
          rw [listBitEnc_append, List.length_append, List.length_cons]
          have hexp : 3 * ((xs.length + 1) * W) = 3 * (xs.length * W) + 3 * W := by ring
          omega
        · simp only [List.length_cons]
          have hstep : 2 * tmCollapseStep.timeOf ((q, (cur, acc)), r) + 18 * (nat3Enc (q, (cur, acc))).length +
              12 * (nat2Enc r).length + 16 * (listBitEnc natEnc [acc]).length +
              12 * (nat3Enc (q, (r.1, r.2 % q))).length + 50 ≤
              6 * 10 ^ 12 * W ^ 2 := by nlinarith only [hstT, hS0L, hRL, hS1L, hEmL, hW4, hWleW2]
          have hr_eq : (xs.length + 1) * (6 * 10 ^ 12 * W ^ 2) =
              6 * 10 ^ 12 * W ^ 2 + xs.length * (6 * 10 ^ 12 * W ^ 2) := by ring
          linarith only [hstep, hih.2.2.2.2.1, hr_eq]
        · dsimp only [Prod.fst, Prod.snd]
          exact max_le (max_le (le_trans hstS (by omega)) (by omega)) hih.2.2.2.2.2
  have hRSF_W : ∀ r ∈ rs ++ [(D + 1, 0)], (natEnc r.1).length ≤ W ∧ (natEnc r.2).length ≤ W := by
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · rcases hrsW r h1 with ⟨ha, hb⟩; omega
    · simp only [List.mem_singleton] at h2; subst h2; dsimp only; rw [h0L]; omega
  have hqRSF : 0 < q ∨ ∀ r ∈ rs ++ [(D + 1, 0)], r.2 = 0 := by
    rcases hq0 with hqp | hz
    · exact Or.inl hqp
    · right; intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hz r h1
      · simp only [List.mem_singleton] at h2; subst h2; rfl
  have hScanC := hScanBds (rs ++ [(D + 1, 0)]) 0 0 (by rw [h0L]; omega) (by rw [h0L]; omega) (Or.inr rfl) hRSF_W hqRSF
  have hRSFLen : (rs ++ [(D + 1, 0)]).length = K := by simp [K]
  rw [hRSFLen] at hScanC
  set scanRes := listScanRev collapseStepFn (q, (0, 0)) (rs ++ [(D + 1, 0)])
  have hEndStL : (nat3Enc scanRes.1).length ≤ 6 * W := by
    rw [nat3Enc_length, hScanC.2.2.1]; omega
  have hEmEncL : (listBitEnc natEnc scanRes.2).length ≤ 3 * (K * W) := hScanC.2.2.2.1
  have hEmEncLp : (polyEnc scanRes.2).length ≤ 3 * (K * W) := hEmEncL
  have hRevEncL : (listBitEnc natEnc scanRes.2.reverse).length ≤ 3 * (K * W) := by
    rw [listBitEnc_reverse_length]; exact hEmEncL
  have hScanOutL : (pairBitEnc nat3Enc polyEnc scanRes).length ≤ 14 * W + 3 * (K * W) := by
    rw [pairBitEnc_length]; omega
  have hScanOutLp : (pairBitEnc nat3Enc (listBitEnc natEnc) scanRes).length ≤ 14 * W + 3 * (K * W) := hScanOutL
  have hKW_KW2 : K * W ≤ K * W ^ 2 := Nat.mul_le_mul_left K hWleW2
  have hW_KW2 : W ≤ K * W ^ 2 := le_trans hW_KW hKW_KW2
  have hPairInL : (pairBitEnc nat3Enc (listBitEnc nat2Enc) ((q, (0, 0)), rs ++ [(D + 1, 0)])).length ≤ 18 * (K * W) := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hScanT : (tmListScanStream tmCollapseStep).timeOf ((q, (0, 0)), rs ++ [(D + 1, 0)]) ≤ 7 * 10 ^ 12 * (K * W ^ 2) := by
    have h0 := tmListScanStream_timeOf_le tmCollapseStep ((q, (0, 0)), rs ++ [(D + 1, 0)])
    dsimp only [Prod.fst, Prod.snd] at h0
    have h1 := hScanC.2.2.2.2.1
    have h2 : K * (6 * 10 ^ 12 * W ^ 2) = 6 * 10 ^ 12 * (K * W ^ 2) := by ring
    linarith only [h0, h1, h2, hInitStL, hRSFEncL, hEndStL, hKW_KW2, hW_KW2, hW4]
  have hScanS : (tmListScanStream tmCollapseStep).spaceOf ((q, (0, 0)), rs ++ [(D + 1, 0)]) ≤ 4 * 10 ^ 6 * (K * W) := by
    have h0 := tmListScanStream_spaceOf_le tmCollapseStep ((q, (0, 0)), rs ++ [(D + 1, 0)])
    dsimp only [Prod.fst, Prod.snd] at h0
    have h1 := hScanC.2.2.2.2.2
    dsimp only [scanRes] at hEndStL hEmEncL
    omega
  have hAppT : (tmListAppend nat2Enc).timeOf (rs, [(D + 1, 0)]) ≤ 100 * (K * W) := by
    have h := tmListAppend_timeOf_le nat2Enc (rs, [(D + 1, 0)]); dsimp only [Prod.fst, Prod.snd] at h
    have h12 : 12 ≤ 12 * (K * W) := Nat.le_mul_of_pos_right 12 (by nlinarith only [hK1, hW4])
    omega
  have hAppS : (tmListAppend nat2Enc).spaceOf (rs, [(D + 1, 0)]) ≤ 100 * (K * W) := by
    have h := tmListAppend_spaceOf_le nat2Enc (rs, [(D + 1, 0)]); dsimp only [Prod.fst, Prod.snd] at h
    have h3 : 3 ≤ 3 * (K * W) := Nat.le_mul_of_pos_right 3 (by nlinarith only [hK1, hW4])
    omega
  have hRevT : (tmListReverse natEnc).timeOf scanRes.2 ≤ 30 * (K * W) := by
    have h := tmListReverse_timeOf_le natEnc scanRes.2
    have h6 : 6 ≤ 6 * (K * W) := Nat.le_mul_of_pos_right 6 (by nlinarith only [hK1, hW4])
    omega
  have hRevS : (tmListReverse natEnc).spaceOf scanRes.2 ≤ 20 * (K * W) := by
    have h := tmListReverse_spaceOf_le natEnc scanRes.2
    have h1 : 1 ≤ K * W := le_trans (by omega) hW_KW
    omega
  have hSingC := tmSingleton_cost nat2Enc (D + 1, 0)
  dsimp only [tmCollapseSorted, TM2Spec.weaken]
  constructor
  · have hQDT : (TM2Spec.fst nat2Enc (listBitEnc nat2Enc)).timeOf ((q, D), rs) ≤ 300 * (K * W) := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hQT := comp_t _ (TM2Spec.fst natEnc natEnc) ((q, D), rs) hQDT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; omega)
      (l := 26 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDT := comp_t _ (TM2Spec.snd natEnc natEnc) ((q, D), rs) hQDT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; omega)
      (l := 26 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hRST : (TM2Spec.snd nat2Enc (listBitEnc nat2Enc)).timeOf ((q, D), rs) ≤ 300 * (K * W) := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hC0T : (TM2Spec.const (pairBitEnc nat2Enc (listBitEnc nat2Enc)) natEnc 0).timeOf ((q, D), rs) ≤ 150 * (K * W) := by
      simp only [tm2Spec_const_timeOf]; omega
    have hC1T : (TM2Spec.const (pairBitEnc nat2Enc (listBitEnc nat2Enc)) natEnc 1).timeOf ((q, D), rs) ≤ 150 * (K * W) := by
      simp only [tm2Spec_const_timeOf]; omega
    have hPD1 := pair_t _ _ ((q, D), rs) hDT hC1T (l := 26 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
    have hD1T := comp_t _ tmNatAdd ((q, D), rs) hPD1 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_timeOf_le (D, 1)) (l := 26 * (K * W))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
    have hPFl := pair_t _ _ ((q, D), rs) hD1T hC0T (l := 26 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h0L]; omega)
    have hFlT := comp_t _ (tmSingleton nat2Enc) ((q, D), rs) hPFl (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSingC.1) (l := 32 * (K * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hPRSF := pair_t _ _ ((q, D), rs) hRST hFlT (l := 42 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hRSFT := comp_t _ (tmListAppend nat2Enc) ((q, D), rs) hPRSF (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hAppT) (l := 62 * (K * W))
      (by rw [pairBitEnc_length (listBitEnc nat2Enc) (listBitEnc nat2Enc)]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hP00 := pair_t _ _ ((q, D), rs) hC0T hC0T (l := 26 * (K * W)) (by rw [h0L]; omega)
    have hInitT := pair_t _ _ ((q, D), rs) hQT hP00 (l := 26 * (K * W))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h0L]; omega)
    have hPScan := pair_t _ _ ((q, D), rs) hInitT hRSFT (l := 36 * (K * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h0L]; omega)
    have hScanT' := comp_t _ (tmListScanStream tmCollapseStep) ((q, D), rs) hPScan (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hScanT) (l := 60 * (K * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, scanRes] at hScanOutLp ⊢
          rw [pairBitEnc_length (pairBitEnc natEnc (pairBitEnc natEnc natEnc)) (listBitEnc nat2Enc),
              pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]
          dsimp only [Prod.fst, Prod.snd]; rw [h0L]; omega)
    have hSndT : (TM2Spec.snd nat3Enc polyEnc).timeOf scanRes ≤ 150 * (K * W) := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hEmT := comp_t _ (TM2Spec.snd nat3Enc polyEnc) ((q, D), rs) hScanT' (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSndT) (l := 50 * (K * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, scanRes] at hScanOutL hEmEncLp ⊢; omega)
    have hAll := comp_t _ (tmListReverse natEnc) ((q, D), rs) hEmT (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hRevT) (l := 50 * (K * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, scanRes] at hEmEncL hRevEncL ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll; rw [h1L] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hKW_KW2, hW_KW2, hW4, hFlushRecL, hDW])
  · have hQDS : (TM2Spec.fst nat2Enc (listBitEnc nat2Enc)).spaceOf ((q, D), rs) ≤ 200 * (K * W) := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q, D), rs) hQDS (s₂ := 80 * W) (by simp only [tm2Spec_fst_spaceOf]; omega)
      (l := 26 * (K * W)) (s := 300 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q, D), rs) hQDS (s₂ := 80 * W) (by simp only [tm2Spec_snd_spaceOf]; omega)
      (l := 26 * (K * W)) (s := 300 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hRSS : (TM2Spec.snd nat2Enc (listBitEnc nat2Enc)).spaceOf ((q, D), rs) ≤ 200 * (K * W) := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hC0S : (TM2Spec.const (pairBitEnc nat2Enc (listBitEnc nat2Enc)) natEnc 0).spaceOf ((q, D), rs) ≤ 100 * (K * W) := by
      simp only [tm2Spec_const_spaceOf, h0L]; omega
    have hC1S : (TM2Spec.const (pairBitEnc nat2Enc (listBitEnc nat2Enc)) natEnc 1).spaceOf ((q, D), rs) ≤ 100 * (K * W) := by
      simp only [tm2Spec_const_spaceOf, h1L]; omega
    have hPD1 := pair_s_flat _ _ ((q, D), rs) hDS hC1S (l := 26 * (K * W)) (s := 500 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega) (by omega) (by omega)
    have hD1S := comp_s_flat _ tmNatAdd ((q, D), rs) hPD1 (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_spaceOf_le (D, 1)) (l := 26 * (K * W)) (s := 600 * (K * W))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    have hPFl := pair_s_flat _ _ ((q, D), rs) hD1S hC0S (l := 26 * (K * W)) (s := 800 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h0L]; omega) (by omega) (by omega)
    have hFlS := comp_s_flat _ (tmSingleton nat2Enc) ((q, D), rs) hPFl (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSingC.2) (l := 32 * (K * W)) (s := 1000 * (K * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hPRSF := pair_s_flat _ _ ((q, D), rs) hRSS hFlS (l := 42 * (K * W)) (s := 1300 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hRSFS := comp_s_flat _ (tmListAppend nat2Enc) ((q, D), rs) hPRSF (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hAppS) (l := 62 * (K * W)) (s := 1600 * (K * W))
      (by rw [pairBitEnc_length (listBitEnc nat2Enc) (listBitEnc nat2Enc)]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
      (by omega) (by omega)
    have hP00 := pair_s_flat _ _ ((q, D), rs) hC0S hC0S (l := 26 * (K * W)) (s := 300 * (K * W)) (by rw [h0L]; omega) (by omega) (by omega)
    have hInitS := pair_s_flat _ _ ((q, D), rs) hQS hP00 (l := 26 * (K * W)) (s := 700 * (K * W))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h0L]; omega) (by omega) (by omega)
    have hPScan := pair_s_flat _ _ ((q, D), rs) hInitS hRSFS (l := 36 * (K * W)) (s := 2500 * (K * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h0L]; omega) (by omega) (by omega)
    have hScanS' := comp_s_flat _ (tmListScanStream tmCollapseStep) ((q, D), rs) hPScan (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hScanS) (l := 60 * (K * W))
      (s := 45 * 10 ^ 5 * (K * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, scanRes] at hScanOutLp ⊢
          rw [pairBitEnc_length (pairBitEnc natEnc (pairBitEnc natEnc natEnc)) (listBitEnc nat2Enc),
              pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]
          dsimp only [Prod.fst, Prod.snd]; rw [h0L]; omega) (by omega) (by omega)
    have hSndS : (TM2Spec.snd nat3Enc polyEnc).spaceOf scanRes ≤ 150 * (K * W) := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hEmS := comp_s_flat _ (TM2Spec.snd nat3Enc polyEnc) ((q, D), rs) hScanS' (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSndS) (l := 50 * (K * W))
      (s := 48 * 10 ^ 5 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, scanRes] at hScanOutL hEmEncLp ⊢; omega) (by omega) (by omega)
    have hAll := comp_s_flat _ (tmListReverse natEnc) ((q, D), rs) hEmS (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hRevS) (l := 50 * (K * W))
      (s := 5 * 10 ^ 6 * (K * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, scanRes] at hEmEncL hRevEncL ⊢; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmCollapseSorted

/-- End-to-end time & space bound for `tmLogProdModQ M`. -/
lemma tmLogProdModQ_cost (M : MulSpec) (p : (ℕ × (ℕ × (ℕ × ℕ))) × List ℕ) :
    let L := p.1.1; let T := p.1.2.1; let D := p.1.2.2.1; let q := p.1.2.2.2; let primes := p.2
    let W := max L (max (natEnc T).length (max (natEnc D).length
      (max (natEnc q).length (maxNatEncLen primes)))) + 4
    let K := D + 1 + (primes.map (fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr)).sum
    (tmLogProdModQ M).timeOf p ≤
      3 * 10 ^ 30 * ((primes.length + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
        K * (W * mulTimeBound M (10 * W + 60) + W ^ 3 + W * (Nat.log 2 (K + 1) + 2))) ∧
    (tmLogProdModQ M).spaceOf p ≤
      6 * 10 ^ 11 * (mulSpace M (10 * W + 60) + W ^ 2) + 5 * 10 ^ 8 * (K * W) + 75 * (polyEnc primes).length := by
  rcases p with ⟨⟨L, T, D, q⟩, primes⟩
  dsimp only
  set W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (maxNatEncLen primes)))) + 4
  set cntFn : ℕ → ℕ := fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr
  set Kpr := (primes.map cntFn).sum
  set K := D + 1 + Kpr
  set M0 := mulTimeBound M (10 * W + 60)
  set MS0 := mulSpace M (10 * W + 60)
  set U := (primes.length + 1) * W ^ 2 * (M0 + W ^ 2) + K * (W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2))
  set rs := mergeSortNatPair (zeroSentinels D ++ logProdPrimeRecs L T D q primes)
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ M0 := Nat.zero_le _
  have hMS0 : 0 ≤ MS0 := Nat.zero_le _
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTW : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hDW : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hSL : (lpOuterStEnc (L, (T, (D, q)))).length ≤ 14 * W := by rw [lpOuterStEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hSLp : (pairBitEnc natEnc nat3Enc (L, (T, (D, q)))).length ≤ 14 * W := hSL
  have hPrL : (polyEnc primes).length ≤ 3 * (primes.length * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := primes) (W := W)
      (fun pr hpr => le_trans (natEnc_length_le_maxNatEncLen hpr) (by dsimp only [W]; omega))
    calc _ ≤ primes.length * (2 * W + 2) := h1
      _ ≤ primes.length * (3 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (primes.length * W) := by ring
  have hInL : (pairBitEnc lpOuterStEnc polyEnc ((L, (T, (D, q))), primes)).length ≤ 30 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN3L : (nat3Enc (T, (D, q))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN3Lp : (pairBitEnc natEnc nat2Enc (T, (D, q))).length ≤ 10 * W := hN3L
  have hN2L : (nat2Enc (D, q)).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hN2Lp : (pairBitEnc natEnc natEnc (D, q)).length ≤ 5 * W := hN2L
  have hQDL : (nat2Enc (q, D)).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hQDLp : (pairBitEnc natEnc natEnc (q, D)).length ≤ 5 * W := hQDL
  have hRsPerm : rs.Perm (zeroSentinels D ++ logProdPrimeRecs L T D q primes) := mergeSortNatPair_perm _
  have hPrRecsLen : (logProdPrimeRecs L T D q primes).length = Kpr := by
    have hp := (listScanRev_logProdAllPrimes L T D q primes).2.length_eq
    rw [hp, List.length_flatten, List.map_map]
    dsimp only [Kpr, cntFn]
    congr 1; apply List.map_congr_left; intro pr _; exact logProdRecsForPrime_length L T D q pr
  have hRsLen : rs.length = K := by rw [hRsPerm.length_eq, List.length_append, zeroSentinels_length, hPrRecsLen]
  have hRsBd : ∀ r ∈ rs, (natEnc r.1).length + 4 ≤ W ∧ (natEnc r.2).length + 4 ≤ W := by
    intro r hr
    rcases List.mem_append.mp (hRsPerm.mem_iff.mp hr) with hs | hp
    · have hm := (zeroSentinels_perm D).mem_iff.mp hs
      rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj; dsimp only; rw [natEnc_length_zero]
      have := natEnc_length_mono (show j ≤ D by omega); dsimp only [W]; omega
    · have hm := (listScanRev_logProdAllPrimes L T D q primes).2.mem_iff.mp hp
      rcases List.mem_flatten.mp hm with ⟨l, hl, hrl⟩
      rcases List.mem_map.mp hl with ⟨pr, _, rfl⟩
      have hm' := (logProdRecsForPrime_perm L T D q pr).mem_iff.mp hrl
      rcases List.mem_map.mp hm' with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; dsimp only
      split_ifs at hi with h0
      · omega
      · push Not at h0
        have hmul : (i + 1) * logApprox L T pr ≤ D := le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self D _)
        have h1 : (natEnc ((i + 1) * logApprox L T pr)).length ≤ (natEnc D).length := natEnc_length_mono hmul
        have h2 : (natEnc ((q - natPowMod (i + 1) (q - 2) q) % q)).length ≤ (natEnc q).length :=
          le_trans (natEnc_length_mod_le _ _) (natEnc_length_sub_le _ _)
        dsimp only [W]; omega
  have hqRs : 0 < q ∨ ∀ r ∈ rs, r.2 = 0 := by
    by_cases hqp : 0 < q
    · exact Or.inl hqp
    · right; intro r hr
      have hq0 : q = 0 := by omega
      rcases List.mem_append.mp (hRsPerm.mem_iff.mp hr) with hs | hp
      · have hm := (zeroSentinels_perm D).mem_iff.mp hs
        rcases List.mem_map.mp hm with ⟨j, _, rfl⟩; rfl
      · have hm := (listScanRev_logProdAllPrimes L T D q primes).2.mem_iff.mp hp
        rcases List.mem_flatten.mp hm with ⟨l, hl, hrl⟩
        rcases List.mem_map.mp hl with ⟨pr, _, rfl⟩
        have hm' := (logProdRecsForPrime_perm L T D q pr).mem_iff.mp hrl
        rcases List.mem_map.mp hm' with ⟨i, hi, _⟩
        rw [List.mem_range] at hi; simp [hq0] at hi
  have hRsEncL : (listBitEnc nat2Enc rs).length ≤ 10 * (K * W) := by
    have hbd : ∀ r ∈ rs, (nat2Enc r).length ≤ 4 * W := by
      intro r hr; rcases hRsBd r hr with ⟨h1, h2⟩; rw [nat2Enc_length]; omega
    have h1 := listBitEnc_length_le_mul nat2Enc hbd
    rw [hRsLen] at h1
    calc _ ≤ K * (2 * (4 * W) + 2) := h1
      _ ≤ K * (10 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 10 * (K * W) := by ring
  have hOutL : (polyEnc (collapseSortedModQ q D rs)).length ≤ 4 * (K * W) := by
    by_cases hqp : 1 ≤ q
    · have hlen : (collapseSortedModQ q D rs).length = D + 1 := logProdModQ_length hqp primes
      have hbd : ∀ x ∈ collapseSortedModQ q D rs, (natEnc x).length ≤ W := fun x hx =>
        le_trans (natEnc_length_mono (le_of_lt (logProdModQ_mem_lt hqp primes hx))) (by dsimp only [W]; omega)
      have h1 := listBitEnc_length_le_mul natEnc hbd
      rw [hlen] at h1
      have hD1_le_K : (D + 1) * W ≤ K * W := Nat.mul_le_mul_right W (by dsimp only [K]; omega)
      calc _ ≤ (D + 1) * (2 * W + 2) := h1
        _ ≤ (D + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * ((D + 1) * W) := by ring
        _ ≤ 4 * (K * W) := by omega
    · have hq0 : q = 0 := by omega
      have hmem_rs : ∀ r ∈ rs, r.2 = 0 := hqRs.resolve_left (by omega)
      have hstep : ∀ (xs : List (ℕ × ℕ)) (cur : ℕ), (∀ r ∈ xs, r.2 = 0) →
          (listScanRev collapseStepFn (0, (cur, 0)) xs).2.length ≤ xs.length ∧
          ∀ y ∈ (listScanRev collapseStepFn (0, (cur, 0)) xs).2, y = 0 := by
        intro xs; induction xs with
        | nil => intro _ _; simp [listScanRev]
        | cons r xs' ih =>
          rcases r with ⟨rk, rv⟩
          intro cur h0
          have hr0 : rv = 0 := h0 (rk, rv) (List.mem_cons_self ..)
          subst hr0
          have h0' : ∀ r' ∈ xs', r'.2 = 0 := fun r' hr' => h0 r' (List.mem_cons_of_mem _ hr')
          rw [listScanRev]; dsimp only [collapseStepFn]
          split_ifs
          · simp only [add_zero, Nat.mod_zero, List.append_nil, List.length_cons]
            exact ⟨le_trans (ih cur h0').1 (by omega), (ih cur h0').2⟩
          · refine ⟨by simp only [Nat.mod_zero]; simp; have := (ih rk h0').1; omega, ?_⟩
            intro y hy
            simp only [Nat.mod_zero] at hy
            rcases List.mem_append.mp hy with ha | hb
            · exact (ih rk h0').2 y ha
            · simp only [List.mem_singleton] at hb; exact hb
      have hst := hstep (rs ++ [(D + 1, 0)]) 0 (fun r hr => by
        rcases List.mem_append.mp hr with ha | hb
        · exact hmem_rs r ha
        · simp only [List.mem_singleton] at hb; subst hb; rfl)
      have hbd : ∀ y ∈ collapseSortedModQ q D rs, (natEnc y).length ≤ 0 := by
        intro y hy
        unfold collapseSortedModQ at hy; rw [hq0] at hy
        rw [hst.2 y (List.mem_reverse.mp hy), natEnc_length_zero]
      have h1 := listBitEnc_length_le_mul natEnc hbd
      have hlen : (collapseSortedModQ q D rs).length ≤ K + 1 := by
        unfold collapseSortedModQ; rw [hq0, List.length_reverse]
        have := hst.1; rw [List.length_append, List.length_singleton, hRsLen] at this; exact this
      have hK1_le : (K + 1) * 2 ≤ 4 * (K * W) := by
        have h1' : K + 1 ≤ 2 * K := by omega
        have h2' : 2 * K ≤ K * W := by nlinarith only [hK1, hW4]
        omega
      calc _ ≤ (collapseSortedModQ q D rs).length * (2 * 0 + 2) := h1
        _ ≤ (K + 1) * 2 := Nat.mul_le_mul_right 2 hlen
        _ ≤ 4 * (K * W) := hK1_le
  have hW_KW : W ≤ K * W := Nat.le_mul_of_pos_left W hK1
  have hD1W_KW : (D + 1) * W ≤ K * W := Nat.mul_le_mul_right W (by dsimp only [K]; omega)
  have hKW_U : K * W ≤ U := by
    have h1 : W ≤ W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2) := by nlinarith only [hW4, hWleW2, hW2leW3, hM0]
    have h2 : K * W ≤ K * (W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) := Nat.mul_le_mul_left K h1
    dsimp only [U]; omega
  have hKW2_U : K * W ^ 2 ≤ U := by
    have h1 : W ^ 2 ≤ W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2) := by nlinarith only [hW4, hWleW2, hW2leW3, hM0]
    have h2 : K * W ^ 2 ≤ K * (W * M0 + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) := Nat.mul_le_mul_left K h1
    dsimp only [U]; omega
  have hPrW_U : primes.length * W ≤ U := by
    have h1 : primes.length * W ≤ (primes.length + 1) * W ^ 2 := Nat.mul_le_mul (by omega) hWleW2
    have h2 : (primes.length + 1) * W ^ 2 ≤ (primes.length + 1) * W ^ 2 * (M0 + W ^ 2) :=
      Nat.le_mul_of_pos_right _ (by nlinarith only [hW4, hWleW2, hM0])
    dsimp only [U]; omega
  have hSortC : (tmLogProdSorted M).timeOf ((L, (T, (D, q))), primes) ≤ 5 * 10 ^ 29 * U ∧
      (tmLogProdSorted M).spaceOf ((L, (T, (D, q))), primes) ≤
        4 * 10 ^ 11 * (MS0 + W ^ 2) + 2 * 10 ^ 8 * (K * W) + 40 * (polyEnc primes).length :=
    tmLogProdSorted_cost M ((L, (T, (D, q))), primes)
  have hColC := tmCollapseSorted_cost q D rs (by dsimp only [W]; omega) (by dsimp only [W]; omega) hRsBd hqRs
  rw [hRsLen] at hColC
  have hColT : tmCollapseSorted.timeOf ((q, D), rs) ≤ 2 * 10 ^ 14 * (K * W ^ 2) := by
    have h1 : (K + 1) * W ^ 2 ≤ 2 * (K * W ^ 2) := by
      have : K + 1 ≤ 2 * K := by omega
      calc (K + 1) * W ^ 2 ≤ (2 * K) * W ^ 2 := Nat.mul_le_mul_right _ this
        _ = 2 * (K * W ^ 2) := by ring
    nlinarith only [hColC.1, h1]
  have hColS : tmCollapseSorted.spaceOf ((q, D), rs) ≤ 10 ^ 7 * (K * W) := by
    have h1 : (K + 1) * W ≤ 2 * (K * W) := by
      have : K + 1 ≤ 2 * K := by omega
      calc (K + 1) * W ≤ (2 * K) * W := Nat.mul_le_mul_right _ this
        _ = 2 * (K * W) := by ring
    nlinarith only [hColC.2, h1]
  have hSwapC : (tmPairSwap natEnc natEnc).timeOf (D, q) ≤ 500 * W ∧ (tmPairSwap natEnc natEnc).spaceOf (D, q) ≤ 100 * W := by
    constructor
    · exact le_trans (tmPairSwap_timeOf_le natEnc natEnc (D, q)) (by dsimp only [Prod.fst, Prod.snd]; omega)
    · exact le_trans (tmPairSwap_spaceOf_le natEnc natEnc (D, q)) (by dsimp only [Prod.fst, Prod.snd]; omega)
  dsimp only [tmLogProdModQ, TM2Spec.weaken]
  constructor
  · have hST : (TM2Spec.fst lpOuterStEnc polyEnc).timeOf ((L, (T, (D, q))), primes) ≤ 300 * W + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hN3T := comp_t _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), primes) hST (t₂ := 200 * W)
      (by simp only [tm2Spec_snd_timeOf]; omega)
      (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDQT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, q))), primes) hN3T (t₂ := 200 * W)
      (by simp only [tm2Spec_snd_timeOf]; omega)
      (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hQDT := comp_t _ (tmPairSwap natEnc natEnc) ((L, (T, (D, q))), primes) hDQT
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSwapC.1)
      (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.swap, Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hPairT := pair_t _ (tmLogProdSorted M) ((L, (T, (D, q))), primes) hQDT hSortC.1 (l := 50 * (K * W) + (polyEnc primes).length)
      (by dsimp only [Prod.swap, Prod.fst, Prod.snd, Function.comp_apply, rs] at hRsEncL ⊢; omega)
    have hAll := comp_t _ tmCollapseSorted ((L, (T, (D, q))), primes) hPairT
      (by dsimp only [Prod.swap, Prod.fst, Prod.snd, Function.comp_apply]; exact hColT) (l := 60 * (K * W) + (polyEnc primes).length)
      (by rw [pairBitEnc_length nat2Enc (listBitEnc nat2Enc)]; dsimp only [Prod.swap, Prod.fst, Prod.snd, Function.comp_apply, rs] at hRsEncL hOutL ⊢; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hPrL, hPrW_U, hKW_U, hKW2_U, hW_KW, hW4])
  · have hSS : (TM2Spec.fst lpOuterStEnc polyEnc).spaceOf ((L, (T, (D, q))), primes) ≤ 200 * W + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hN3S := comp_s_flat _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, q))), primes) hSS (s₂ := 150 * W)
      (by simp only [tm2Spec_snd_spaceOf]; omega)
      (l := 60 * W + (polyEnc primes).length) (s := 400 * W + 12 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDQS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, q))), primes) hN3S (s₂ := 150 * W)
      (by simp only [tm2Spec_snd_spaceOf]; omega)
      (l := 60 * W + (polyEnc primes).length) (s := 600 * W + 14 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hQDS := comp_s_flat _ (tmPairSwap natEnc natEnc) ((L, (T, (D, q))), primes) hDQS
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSwapC.2)
      (l := 60 * W + (polyEnc primes).length) (s := 800 * W + 16 * (polyEnc primes).length) (by dsimp only [Prod.swap, Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hAm : ∀ a b c d w : ℕ, w ≤ c →
        800 * w + 16 * d + 4 * (50 * c + d) ≤
          5 * 10 ^ 11 * (b + a) + 3 * 10 ^ 8 * c + 65 * d ∧
        4 * 10 ^ 11 * (b + a) + 2 * 10 ^ 8 * c + 40 * d + 4 * (50 * c + d) ≤
          5 * 10 ^ 11 * (b + a) + 3 * 10 ^ 8 * c + 65 * d ∧
        5 * 10 ^ 11 * (b + a) + 3 * 10 ^ 8 * c + 65 * d + 2 * (60 * c + d) ≤
          6 * 10 ^ 11 * (b + a) + 5 * 10 ^ 8 * c + 75 * d ∧
        10 ^ 7 * c + 2 * (60 * c + d) ≤
          6 * 10 ^ 11 * (b + a) + 5 * 10 ^ 8 * c + 75 * d := by
      clear * -; intro a b c d w hwc; omega
    have hAm' := hAm (W ^ 2) MS0 (K * W) (polyEnc primes).length W hW_KW
    have hPairS := pair_s_flat _ (tmLogProdSorted M) ((L, (T, (D, q))), primes) hQDS hSortC.2
      (l := 50 * (K * W) + (polyEnc primes).length)
      (s := 5 * 10 ^ 11 * (MS0 + W ^ 2) + 3 * 10 ^ 8 * (K * W) + 65 * (polyEnc primes).length)
      (by dsimp only [Prod.swap, Prod.fst, Prod.snd, Function.comp_apply, rs] at hRsEncL ⊢; omega)
      hAm'.1 hAm'.2.1
    have hAll := comp_s_flat _ tmCollapseSorted ((L, (T, (D, q))), primes) hPairS
      (by dsimp only [Prod.swap, Prod.fst, Prod.snd, Function.comp_apply]; exact hColS)
      (l := 60 * (K * W) + (polyEnc primes).length)
      (s := 6 * 10 ^ 11 * (MS0 + W ^ 2) + 5 * 10 ^ 8 * (K * W) + 75 * (polyEnc primes).length)
      (by rw [pairBitEnc_length nat2Enc (listBitEnc nat2Enc)]; dsimp only [Prod.swap, Prod.fst, Prod.snd, Function.comp_apply, rs] at hRsEncL hOutL ⊢; omega)
      hAm'.2.2.1 hAm'.2.2.2
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmLogProdModQ

/-! ### Canonical Signed-Integer Encoding & CRT Recovery (`tmCrtSigned`) -/

/-- Decode a sign-magnitude pair `(isNeg, mag)` into `ℤ`. -/
def pairToInt (p : Bool × ℕ) : ℤ :=
  if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)

/-- Pure sign-magnitude signed CRT from residues `(r₁ mod q₁, r₂ mod q₂)`. -/
def crtSignedPair (q₁ q₂ r₁ r₂ : ℕ) : Bool × ℕ :=
  if q₁ = 0 ∨ q₂ = 0 then (false, 0)
  else
    let r₁' := r₁ % q₁
    let r₂' := r₂ % q₂
    let inv₁ := natPowMod q₁ (q₂ - 2) q₂
    let t := ((r₂' + q₂ - r₁' % q₂) * inv₁) % q₂
    let x := r₁' + q₁ * t
    if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)

/-- Exact signed CRT integer `crtSigned q₁ q₂ r₁ r₂ : ℤ`. -/
def crtSigned (q₁ q₂ r₁ r₂ : ℕ) : ℤ :=
  pairToInt (crtSignedPair q₁ q₂ r₁ r₂)

lemma intBitEnc_crtSigned_eq (q₁ q₂ r₁ r₂ : ℕ) :
    intBitEnc (crtSigned q₁ q₂ r₁ r₂) = pairBitEnc boolBitEnc natEnc (crtSignedPair q₁ q₂ r₁ r₂) := by
  unfold intBitEnc crtSigned crtSignedPair pairToInt
  by_cases h0 : q₁ = 0 ∨ q₂ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    push Not at h0
    set r₁' := r₁ % q₁
    set r₂' := r₂ % q₂
    set inv₁ := natPowMod q₁ (q₂ - 2) q₂
    set t := ((r₂' + q₂ - r₁' % q₂) * inv₁) % q₂
    set x := r₁' + q₁ * t
    have hr1 : r₁' < q₁ := Nat.mod_lt r₁ (by omega)
    have ht : t < q₂ := Nat.mod_lt _ (by omega)
    have hx_lt : x < q₁ * q₂ := by
      have h1 : q₁ * (t + 1) ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ (by omega)
      have h2 : q₁ * (t + 1) = q₁ * t + q₁ := by ring
      omega
    change pairBitEnc boolBitEnc natEnc
        (decide ((if (if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)).1
            then -((if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)).2 : ℤ)
            else ((if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)).2 : ℤ)) < 0),
          (if (if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)).1
            then -((if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)).2 : ℤ)
            else ((if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)).2 : ℤ)).natAbs) =
      pairBitEnc boolBitEnc natEnc (if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x))
    by_cases hlt : 2 * x < q₁ * q₂
    · simp [hlt, decide_eq_false (show ¬ ((x : ℤ) < 0) by omega)]
    · have hpos : 0 < q₁ * q₂ - x := by omega
      have hneg : -((q₁ * q₂ - x : ℕ) : ℤ) < 0 := by omega
      simp only [hlt, ↓reduceIte, decide_eq_true hneg, Int.natAbs_neg, Int.natAbs_natCast]

lemma crtSigned_natAbs_le (q₁ q₂ r₁ r₂ : ℕ) :
    (crtSigned q₁ q₂ r₁ r₂).natAbs ≤ q₁ * q₂ := by
  unfold crtSigned crtSignedPair pairToInt
  by_cases h0 : q₁ = 0 ∨ q₂ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    push Not at h0
    set r₁' := r₁ % q₁
    set t := ((r₂ % q₂ + q₂ - r₁' % q₂) * natPowMod q₁ (q₂ - 2) q₂) % q₂
    set x := r₁' + q₁ * t
    have hr1 : r₁' < q₁ := Nat.mod_lt r₁ (by omega)
    have ht : t < q₂ := Nat.mod_lt _ (by omega)
    have hx_lt : x < q₁ * q₂ := by
      have h1 : q₁ * (t + 1) ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ (by omega)
      have h2 : q₁ * (t + 1) = q₁ * t + q₁ := by ring
      omega
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega

/-- Exactness of `crtSigned` for odd distinct primes `q₁, q₂` whenever `2 * |z| < q₁ * q₂`. -/
theorem crtSigned_spec {q₁ q₂ r₁ r₂ : ℕ} {z : ℤ}
    (hq₁p : q₁.Prime) (hq₂p : q₂.Prime) (hq₁2 : 2 < q₁) (hq₂2 : 2 < q₂) (hne : q₁ ≠ q₂)
    (hz : 2 * |z| < (q₁ : ℤ) * (q₂ : ℤ))
    (hr₁ : (r₁ : ZMod q₁) = (z : ZMod q₁))
    (hr₂ : (r₂ : ZMod q₂) = (z : ZMod q₂)) :
    crtSigned q₁ q₂ r₁ r₂ = z := by
  have : Fact q₂.Prime := ⟨hq₂p⟩
  have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁p hq₂p).mpr hne
  have hq10 : q₁ ≠ 0 := hq₁p.ne_zero
  have hq20 : q₂ ≠ 0 := hq₂p.ne_zero
  set r₁' := r₁ % q₁
  set r₂' := r₂ % q₂
  set inv₁ := natPowMod q₁ (q₂ - 2) q₂
  set t := ((r₂' + q₂ - r₁' % q₂) * inv₁) % q₂
  set x := r₁' + q₁ * t
  have hr1_lt : r₁' < q₁ := Nat.mod_lt r₁ (by omega)
  have ht_lt : t < q₂ := Nat.mod_lt _ (by omega)
  have hx_lt : x < q₁ * q₂ := by
    have h1 : q₁ * (t + 1) ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ (by omega)
    have h2 : q₁ * (t + 1) = q₁ * t + q₁ := by ring
    omega
  -- Fermat's Little Theorem: `(q₁ : ZMod q₂) * (inv₁ : ZMod q₂) = 1`
  have hq1_ne_z2 : (q₁ : ZMod q₂) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact hne (((Nat.prime_dvd_prime_iff_eq hq₂p hq₁p).mp hdvd).symm)
  have hinv_z2 : (q₁ : ZMod q₂) * (inv₁ : ZMod q₂) = 1 := by
    have hp := natPowMod_eq_pow_mod (a := q₁) (e := q₂ - 2) hq₂p.ne_zero
    have hcast : (inv₁ : ZMod q₂) = (q₁ : ZMod q₂) ^ (q₂ - 2) := by
      dsimp only [inv₁]; rw [hp, ZMod.natCast_mod]; push_cast; rfl
    rw [hcast, ← pow_succ', show q₂ - 2 + 1 = q₂ - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hq1_ne_z2
  have hx_z1 : (x : ZMod q₁) = (z : ZMod q₁) := by
    have : (x : ZMod q₁) = (r₁' : ZMod q₁) + (q₁ : ZMod q₁) * (t : ZMod q₁) := by dsimp only [x]; push_cast; rfl
    rw [this, ZMod.natCast_self, zero_mul, add_zero]
    dsimp only [r₁']; rw [ZMod.natCast_mod]; exact hr₁
  have hx_z2 : (x : ZMod q₂) = (z : ZMod q₂) := by
    have hsub_le : r₁' % q₂ ≤ r₂' + q₂ := le_trans (le_of_lt (Nat.mod_lt _ (by omega))) (by omega)
    have ht_z2 : (t : ZMod q₂) = ((r₂' : ZMod q₂) - (r₁' : ZMod q₂)) * (inv₁ : ZMod q₂) := by
      dsimp only [t]; rw [ZMod.natCast_mod]; push_cast
      rw [Nat.cast_sub hsub_le]; push_cast
      simp [ZMod.natCast_mod]
    have hx_eq : (x : ZMod q₂) = (r₁' : ZMod q₂) + (q₁ : ZMod q₂) * (t : ZMod q₂) := by dsimp only [x]; push_cast; rfl
    rw [hx_eq, ht_z2, ← mul_assoc, mul_comm (q₁ : ZMod q₂), mul_assoc, hinv_z2, mul_one]
    ring_nf
    dsimp only [r₂']; rw [ZMod.natCast_mod]; exact hr₂
  set c := crtSigned q₁ q₂ r₁ r₂
  have hc_def : c = if 2 * x < q₁ * q₂ then (x : ℤ) else -((q₁ * q₂ - x : ℕ) : ℤ) := by
    dsimp only [c, crtSigned, crtSignedPair, pairToInt]
    have hnot0 : ¬ (q₁ = 0 ∨ q₂ = 0) := by omega
    simp only [hnot0, ↓reduceIte]
    change (if (if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)).1
        then -((if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)).2 : ℤ)
        else ((if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)).2 : ℤ)) =
      if 2 * x < q₁ * q₂ then (x : ℤ) else -((q₁ * q₂ - x : ℕ) : ℤ)
    by_cases hlt : 2 * x < q₁ * q₂ <;> simp [hlt]
  have hc_cases : c = (x : ℤ) ∨ c = (x : ℤ) - ((q₁ * q₂ : ℕ) : ℤ) := by
    rw [hc_def]
    by_cases hlt : 2 * x < q₁ * q₂
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]; right; omega
  have hc_z1 : (c : ZMod q₁) = (z : ZMod q₁) := by
    rcases hc_cases with h | h <;> rw [h]
    · simpa using hx_z1
    · push_cast; rw [ZMod.natCast_self, zero_mul, sub_zero]; exact hx_z1
  have hc_z2 : (c : ZMod q₂) = (z : ZMod q₂) := by
    rcases hc_cases with h | h <;> rw [h]
    · simpa using hx_z2
    · push_cast; rw [ZMod.natCast_self, mul_zero, sub_zero]; exact hx_z2
  have hdvd1 : (q₁ : ℤ) ∣ (c - z) := (ZMod.intCast_eq_intCast_iff_dvd_sub z c q₁).mp hc_z1.symm
  have hdvd2 : (q₂ : ℤ) ∣ (c - z) := (ZMod.intCast_eq_intCast_iff_dvd_sub z c q₂).mp hc_z2.symm
  have hodd : Odd (q₁ * q₂) :=
    Odd.mul (hq₁p.odd_of_ne_two (by omega)) (hq₂p.odd_of_ne_two (by omega))
  have hne_half : 2 * x ≠ q₁ * q₂ := by
    rcases hodd with ⟨m, hm⟩; omega
  have hc_bd : 2 * |c| < (q₁ : ℤ) * (q₂ : ℤ) := by
    rw [hc_def]
    by_cases hlt : 2 * x < q₁ * q₂
    · simp only [hlt, ↓reduceIte, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) x)]; exact_mod_cast hlt
    · simp only [hlt, ↓reduceIte, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (q₁ * q₂ - x))]
      have hgt : q₁ * q₂ < 2 * x := by omega
      have hsub : 2 * (q₁ * q₂ - x) < q₁ * q₂ := by omega
      exact_mod_cast hsub
  exact crt_unique_signed hcop hz hc_bd hdvd1 hdvd2

/-- `FinTM2` sub-machine computing `crtSignedPair` in the non-degenerate case `q₁, q₂ > 0`. -/
private abbrev CrtArg := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev crtArgEnc : CrtArg → List Bool := pairBitEnc nat2Enc nat2Enc

private noncomputable def tmCrtSignedDiff :
    TM2Spec crtArgEnc natEnc
      (fun p => p.2.2 % p.1.2 + p.1.2 - (p.2.1 % p.1.1) % p.1.2) :=
  let mQ := TM2Spec.fst nat2Enc nat2Enc
  let mR := TM2Spec.snd nat2Enc nat2Enc
  let mQ1 := TM2Spec.comp mQ (TM2Spec.fst natEnc natEnc)
  let mQ2 := TM2Spec.comp mQ (TM2Spec.snd natEnc natEnc)
  let mR1 := TM2Spec.comp mR (TM2Spec.fst natEnc natEnc)
  let mR2 := TM2Spec.comp mR (TM2Spec.snd natEnc natEnc)
  let mR1' := TM2Spec.comp (TM2Spec.pair mR1 mQ1) tmNatMod
  let mR2' := TM2Spec.comp (TM2Spec.pair mR2 mQ2) tmNatMod
  let mR1m2 := TM2Spec.comp (TM2Spec.pair mR1' mQ2) tmNatMod
  let mSum := TM2Spec.comp (TM2Spec.pair mR2' mQ2) tmNatAdd
  let mRaw := TM2Spec.comp (TM2Spec.pair mSum mR1m2) tmNatSub
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmCrtSignedInv (M : MulSpec) :
    TM2Spec crtArgEnc natEnc
      (fun p => natPowMod p.1.1 (p.1.2 - 2) p.1.2) :=
  let mQ := TM2Spec.fst nat2Enc nat2Enc
  let mQ1 := TM2Spec.comp mQ (TM2Spec.fst natEnc natEnc)
  let mQ2 := TM2Spec.comp mQ (TM2Spec.snd natEnc natEnc)
  let mC2 := TM2Spec.const crtArgEnc natEnc 2
  let mQ2sub2 := TM2Spec.comp (TM2Spec.pair mQ2 mC2) tmNatSub
  let mRaw := TM2Spec.comp (TM2Spec.pair mQ1 (TM2Spec.pair mQ2sub2 mQ2)) (tmNatPowMod M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmCrtSignedX (M : MulSpec) :
    TM2Spec crtArgEnc natEnc
      (fun p =>
        let q₁ := p.1.1; let q₂ := p.1.2; let r₁ := p.2.1; let r₂ := p.2.2
        r₁ % q₁ + q₁ * (((r₂ % q₂ + q₂ - (r₁ % q₁) % q₂) * natPowMod q₁ (q₂ - 2) q₂) % q₂)) :=
  let mQ := TM2Spec.fst nat2Enc nat2Enc
  let mR := TM2Spec.snd nat2Enc nat2Enc
  let mQ1 := TM2Spec.comp mQ (TM2Spec.fst natEnc natEnc)
  let mQ2 := TM2Spec.comp mQ (TM2Spec.snd natEnc natEnc)
  let mR1 := TM2Spec.comp mR (TM2Spec.fst natEnc natEnc)
  let mR1' := TM2Spec.comp (TM2Spec.pair mR1 mQ1) tmNatMod
  let mProd := TM2Spec.comp (TM2Spec.pair tmCrtSignedDiff (tmCrtSignedInv M)) (tmNatMul M)
  let mT := TM2Spec.comp (TM2Spec.pair mProd mQ2) tmNatMod
  let mQ1T := TM2Spec.comp (TM2Spec.pair mQ1 mT) (tmNatMul M)
  let mRaw := TM2Spec.comp (TM2Spec.pair mR1' mQ1T) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmCrtSignedNZ (M : MulSpec) :
    TM2Spec crtArgEnc (pairBitEnc boolBitEnc natEnc)
      (fun p =>
        let q₁ := p.1.1; let q₂ := p.1.2; let r₁ := p.2.1; let r₂ := p.2.2
        let x := r₁ % q₁ + q₁ * (((r₂ % q₂ + q₂ - (r₁ % q₁) % q₂) * natPowMod q₁ (q₂ - 2) q₂) % q₂)
        if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x)) :=
  let mQ := TM2Spec.fst nat2Enc nat2Enc
  let mQ1 := TM2Spec.comp mQ (TM2Spec.fst natEnc natEnc)
  let mQ2 := TM2Spec.comp mQ (TM2Spec.snd natEnc natEnc)
  let mX := tmCrtSignedX M
  let mProd := TM2Spec.comp (TM2Spec.pair mQ1 mQ2) (tmNatMul M)
  let m2X := TM2Spec.comp mX tmNatShiftL1
  let mLt := TM2Spec.comp (TM2Spec.pair m2X mProd) tmNatLt
  let mPos := TM2Spec.pair (TM2Spec.const crtArgEnc boolBitEnc false) mX
  let mNeg := TM2Spec.pair (TM2Spec.const crtArgEnc boolBitEnc true)
    (TM2Spec.comp (TM2Spec.pair mProd mX) tmNatSub)
  let mRaw := TM2Spec.cond mLt mPos mNeg
  mRaw.weaken (fun p => by
    change (if decide (2 * _ < p.1.1 * p.1.2) = true then (false, _) else (true, _)) = _
    simp)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmCrtSignedPair (M : MulSpec) :
    TM2Spec crtArgEnc (pairBitEnc boolBitEnc natEnc) (fun p => crtSignedPair p.1.1 p.1.2 p.2.1 p.2.2) :=
  let mQ := TM2Spec.fst nat2Enc nat2Enc
  let mQ1 := TM2Spec.comp mQ (TM2Spec.fst natEnc natEnc)
  let mQ2 := TM2Spec.comp mQ (TM2Spec.snd natEnc natEnc)
  let mQ10 := TM2Spec.comp mQ1 tmNatIsZeroLocal
  let mQ20 := TM2Spec.comp mQ2 tmNatIsZeroLocal
  let mZero := TM2Spec.const crtArgEnc (pairBitEnc boolBitEnc natEnc) (false, 0)
  let mRaw := TM2Spec.cond mQ10 mZero (TM2Spec.cond mQ20 mZero (tmCrtSignedNZ M))
  mRaw.weaken (fun p => by
    unfold crtSignedPair
    by_cases h1 : p.1.1 = 0 <;> by_cases h2 : p.1.2 = 0 <;> simp [h1, h2])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Full `FinTM2` machine computing exact signed CRT `((q₁, q₂), (r₁, r₂)) ↦ crtSigned q₁ q₂ r₁ r₂`. -/
noncomputable def tmCrtSigned (M : MulSpec) :
    TM2Spec crtArgEnc intBitEnc (fun p => crtSigned p.1.1 p.1.2 p.2.1 p.2.2) where
  toTM2ComputableAux := (tmCrtSignedPair M).toTM2ComputableAux
  timeOf p := (tmCrtSignedPair M).timeOf p
  spaceOf p := (tmCrtSignedPair M).spaceOf p
  runs p := by
    have h := (tmCrtSignedPair M).runs p
    rwa [← intBitEnc_crtSigned_eq p.1.1 p.1.2 p.2.1 p.2.2] at h

private lemma tmCrtSignedDiff_cost (p : CrtArg) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    tmCrtSignedDiff.timeOf p ≤ 5 * 10 ^ 12 * W ^ 2 ∧
    tmCrtSignedDiff.spaceOf p ≤ 2 * 10 ^ 6 * W := by
  rcases p with ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩
  dsimp only
  set W := (natEnc q₁).length + (natEnc q₂).length + (natEnc r₁).length + (natEnc r₂).length + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hQL : (nat2Enc (q₁, q₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hQLp : (pairBitEnc natEnc natEnc (q₁, q₂)).length ≤ 3 * W := hQL
  have hRL : (nat2Enc (r₁, r₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hRLp : (pairBitEnc natEnc natEnc (r₁, r₂)).length ≤ 3 * W := hRL
  have hInL : (crtArgEnc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc nat2Enc nat2Enc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := hInL
  set r₁' := r₁ % q₁; set r₂' := r₂ % q₂
  set r1m2 := r₁' % q₂; set s := r₂' + q₂; set d := s - r1m2
  have hR1'L : (natEnc r₁').length ≤ W := le_trans (natEnc_length_mod_le r₁ q₁) (by dsimp only [W]; omega)
  have hR2'L : (natEnc r₂').length ≤ W := le_trans (natEnc_length_mod_le r₂ q₂) (by dsimp only [W]; omega)
  have hR1m2L : (natEnc r1m2).length ≤ W := le_trans (natEnc_length_mod_le r₁' q₂) hR1'L
  have hSL : (natEnc s).length ≤ 2 * W := le_trans (natEnc_length_add_le r₂' q₂) (by dsimp only [W] at hR2'L ⊢; omega)
  have hDL : (natEnc d).length ≤ 2 * W := le_trans (natEnc_length_sub_le s r1m2) hSL
  have hModBd : ∀ a b, (natEnc a).length ≤ 3 * W → (natEnc b).length ≤ W →
      tmNatMod.timeOf (a, b) ≤ 10 ^ 10 * W ^ 2 ∧ tmNatMod.spaceOf (a, b) ≤ 2 * 10 ^ 5 * W := by
    intro a b ha hb
    constructor
    · have h := tmNatMod_timeOf_le (a, b); dsimp only [Prod.fst, Prod.snd] at h
      have h1 : (natEnc a).length + (natEnc b).length + 1 ≤ 5 * W := by omega
      have h2 : ((natEnc a).length + (natEnc b).length + 1) ^ 2 ≤ 25 * W ^ 2 := by
        calc _ ≤ (5 * W) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 25 * W ^ 2 := by ring
      nlinarith only [h, h2, hW4, hWleW2]
    · have h := tmNatMod_spaceOf_le (a, b); dsimp only [Prod.fst, Prod.snd] at h; omega
  have hMod1 := hModBd r₁ q₁ (by dsimp only [W]; omega) (by dsimp only [W]; omega)
  have hMod2 := hModBd r₂ q₂ (by dsimp only [W]; omega) (by dsimp only [W]; omega)
  have hMod3 := hModBd r₁' q₂ (by omega) (by dsimp only [W]; omega)
  dsimp only [tmCrtSignedDiff, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.fst nat2Enc nat2Enc).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 150 * W := by simp only [tm2Spec_fst_timeOf]; omega
    have hRT : (TM2Spec.snd nat2Enc nat2Enc).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 150 * W := by simp only [tm2Spec_snd_timeOf]; omega
    have hQ1T := comp_t _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega)
    have hQ2T := comp_t _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega)
    have hR1T := comp_t _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hRT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hRLp ⊢; omega)
    have hR2T := comp_t _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hRT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hRLp ⊢; omega)
    have hR1'T := comp_t _ tmNatMod ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hR1T hQ1T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod1.1) (l := 16 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', W] at hInLp hR1'L ⊢; omega)
    have hR2'T := comp_t _ tmNatMod ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hR2T hQ2T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod2.1) (l := 16 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₂', W] at hInLp hR2'L ⊢; omega)
    have hR1m2T := comp_t _ tmNatMod ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hR1'T hQ2T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', W] at hInLp hR1'L ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod3.1) (l := 16 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', r1m2, W] at hInLp hR1'L hR1m2L ⊢; omega)
    have hSumT := comp_t _ tmNatAdd ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hR2'T hQ2T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₂', W] at hInLp hR2'L ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_timeOf_le (r₂', q₂)) (l := 18 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₂', s, W] at hInLp hR2'L hSL ⊢; omega)
    have hAll := comp_t _ tmNatSub ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hSumT hR1m2T (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', r₂', s, r1m2] at hInLp hSL hR1m2L ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatSub_timeOf_le (s, r1m2)) (l := 20 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', r₂', s, r1m2, d] at hInLp hSL hR1m2L hDL ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW4, hWleW2, hR2'L, hSL, hR1m2L, show (natEnc q₂).length ≤ W by dsimp only [W]; omega])
  · have hQS : (TM2Spec.fst nat2Enc nat2Enc).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 100 * W := by simp only [tm2Spec_fst_spaceOf]; omega
    have hRS : (TM2Spec.snd nat2Enc nat2Enc).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 100 * W := by simp only [tm2Spec_snd_spaceOf]; omega
    have hQ1S := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega) (by omega) (by omega)
    have hQ2S := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega) (by omega) (by omega)
    have hR1S := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hRS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hRLp ⊢; omega) (by omega) (by omega)
    have hR2S := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hRS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hRLp ⊢; omega) (by omega) (by omega)
    have hR1'S := comp_s_flat _ tmNatMod ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hR1S hQ1S (l := 14 * W) (s := 500 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod1.2) (l := 16 * W) (s := 3 * 10 ^ 5 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', W] at hInLp hR1'L ⊢; omega) (by omega) (by omega)
    have hR2'S := comp_s_flat _ tmNatMod ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hR2S hQ2S (l := 14 * W) (s := 500 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod2.2) (l := 16 * W) (s := 3 * 10 ^ 5 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₂', W] at hInLp hR2'L ⊢; omega) (by omega) (by omega)
    have hR1m2S := comp_s_flat _ tmNatMod ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hR1'S hQ2S (l := 14 * W) (s := 4 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', W] at hInLp hR1'L ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod3.2) (l := 16 * W) (s := 6 * 10 ^ 5 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', r1m2, W] at hInLp hR1'L hR1m2L ⊢; omega) (by omega) (by omega)
    have hSumS := comp_s_flat _ tmNatAdd ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hR2'S hQ2S (l := 14 * W) (s := 4 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₂', W] at hInLp hR2'L ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_spaceOf_le (r₂', q₂)) (l := 18 * W) (s := 6 * 10 ^ 5 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₂', s, W] at hInLp hR2'L hSL ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd, r₂', W] at hR2'L ⊢; omega)
    have hAll := comp_s_flat _ tmNatSub ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hSumS hR1m2S (l := 16 * W) (s := 15 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', r₂', s, r1m2] at hInLp hSL hR1m2L ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatSub_spaceOf_le (s, r1m2)) (l := 20 * W) (s := 2 * 10 ^ 6 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', r₂', s, r1m2, d] at hInLp hSL hR1m2L hDL ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd, r₁', r₂', s, r1m2] at hSL hR1m2L ⊢; omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmCrtSignedDiff

private lemma tmCrtSignedInv_cost (M : MulSpec) (p : CrtArg) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    (tmCrtSignedInv M).timeOf p ≤ 10 ^ 16 * (W * mulTimeBound M (4 * W) + W ^ 3) ∧
    (tmCrtSignedInv M).spaceOf p ≤ 10 * mulSpace M (4 * W) + 2 * 10 ^ 6 * W := by
  rcases p with ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩
  dsimp only
  set W := (natEnc q₁).length + (natEnc q₂).length + (natEnc r₁).length + (natEnc r₂).length + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ mulTimeBound M (4 * W) := Nat.zero_le _
  have h2L : (natEnc 2).length = 2 := by decide
  have hQL : (nat2Enc (q₁, q₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hQLp : (pairBitEnc natEnc natEnc (q₁, q₂)).length ≤ 3 * W := hQL
  have hRL : (nat2Enc (r₁, r₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hInL : (crtArgEnc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc nat2Enc nat2Enc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := hInL
  set inv₁ := natPowMod q₁ (q₂ - 2) q₂
  have hQ22L : (natEnc (q₂ - 2)).length ≤ W := le_trans (natEnc_length_sub_le q₂ 2) (by dsimp only [W]; omega)
  have hInvL : (natEnc inv₁).length ≤ W := by
    by_cases hq20 : q₂ = 0
    · dsimp only [inv₁]; subst hq20; simp [natPowMod]; dsimp only [W]; omega
    · dsimp only [inv₁]; rw [natPowMod_eq_pow_mod hq20]
      exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
  have hPowC : (tmNatPowMod M).timeOf (q₁, (q₂ - 2, q₂)) ≤ 10 ^ 15 * (W * mulTimeBound M (4 * W) + W ^ 3) ∧
      (tmNatPowMod M).spaceOf (q₁, (q₂ - 2, q₂)) ≤ 2 * mulSpace M (4 * W) + 10 ^ 6 * W := by
    constructor
    · have h := tmNatPowMod_timeOf_le M (q₁, (q₂ - 2, q₂)); dsimp only [Prod.fst, Prod.snd] at h
      have hE : (natEnc (q₂ - 2)).length + 1 ≤ W := by
        have := natEnc_length_sub_le q₂ 2; dsimp only [W]; omega
      have hB1 : (natEnc q₂).length + (natEnc (q₂ - 2)).length + 1 ≤ 2 * W := by
        have := natEnc_length_sub_le q₂ 2; dsimp only [W]; omega
      have hB2 : (natEnc q₁).length + (natEnc (q₂ - 2)).length + (natEnc q₂).length + 1 ≤ 2 * W := by
        have := natEnc_length_sub_le q₂ 2; dsimp only [W]; omega
      have hM1 : mulTimeBound M (2 * (natEnc q₂).length) ≤ mulTimeBound M (4 * W) :=
        mulTimeBound_mono M (by dsimp only [W]; omega)
      have hP1 : ((natEnc (q₂ - 2)).length + 1) * mulTimeBound M (2 * (natEnc q₂).length) ≤ W * mulTimeBound M (4 * W) :=
        Nat.mul_le_mul hE hM1
      have hP2 : ((natEnc (q₂ - 2)).length + 1) * ((natEnc q₂).length + (natEnc (q₂ - 2)).length + 1) ^ 2 ≤ 4 * W ^ 3 := by
        have ha : ((natEnc q₂).length + (natEnc (q₂ - 2)).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
          calc _ ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left hB1 2
            _ = 4 * W ^ 2 := by ring
        calc _ ≤ W * (4 * W ^ 2) := Nat.mul_le_mul hE ha
          _ = 4 * W ^ 3 := by ring
      have hP3 : ((natEnc q₁).length + (natEnc (q₂ - 2)).length + (natEnc q₂).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
        calc _ ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left hB2 2
          _ = 4 * W ^ 2 := by ring
      nlinarith only [h, hP1, hP2, hP3, hE, hW4, hWleW2, hW2leW3, hM0]
    · have h := tmNatPowMod_spaceOf_le M (q₁, (q₂ - 2, q₂)); dsimp only [Prod.fst, Prod.snd] at h
      have hB2 : (natEnc q₁).length + (natEnc (q₂ - 2)).length + (natEnc q₂).length + 1 ≤ 2 * W := by
        have := natEnc_length_sub_le q₂ 2; dsimp only [W]; omega
      have hM1 : mulSpace M (2 * (natEnc q₂).length) ≤ mulSpace M (4 * W) :=
        mulSpace_mono M (by dsimp only [W]; omega)
      dsimp only [mulSpace] at hM1
      exact le_trans h (by linarith only [hB2, hM1, hW4])
  dsimp only [tmCrtSignedInv, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.fst nat2Enc nat2Enc).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 150 * W := by simp only [tm2Spec_fst_timeOf]; omega
    have hQ1T := comp_t _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega)
    have hQ2T := comp_t _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega)
    have hC2T : (TM2Spec.const crtArgEnc natEnc 2).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 120 * W := by simp only [tm2Spec_const_timeOf]; omega
    have hQ22T := comp_t _ tmNatSub ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hQ2T hC2T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h2L]; dsimp only [W] at hInLp ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatSub_timeOf_le (q₂, 2)) (l := 16 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h2L]; dsimp only [W] at hInLp hQ22L ⊢; omega)
    have hP2 := pair_t _ _ ((q₁, q₂), (r₁, r₂)) hQ22T hQ2T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQ22L ⊢; omega)
    have hP3 := pair_t _ _ ((q₁, q₂), (r₁, r₂)) hQ1T hP2 (l := 16 * W) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQ22L ⊢; omega)
    have hAll := comp_t _ (tmNatPowMod M) ((q₁, q₂), (r₁, r₂)) hP3
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hPowC.1) (l := 20 * W)
      (by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, inv₁, W] at hInLp hQ22L hInvL ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll; rw [h2L] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, show (natEnc q₂).length ≤ W by dsimp only [W]; omega])
  · have hQS : (TM2Spec.fst nat2Enc nat2Enc).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 100 * W := by simp only [tm2Spec_fst_spaceOf]; omega
    have hQ1S := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega) (by omega) (by omega)
    have hQ2S := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega) (by omega) (by omega)
    have hC2S : (TM2Spec.const crtArgEnc natEnc 2).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 120 * W := by simp only [tm2Spec_const_spaceOf, h2L]; omega
    have hQ22S := comp_s_flat _ tmNatSub ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hQ2S hC2S (l := 14 * W) (s := 400 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h2L]; dsimp only [W] at hInLp ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatSub_spaceOf_le (q₂, 2)) (l := 16 * W) (s := 600 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h2L]; dsimp only [W] at hInLp hQ22L ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h2L]; dsimp only [W]; omega)
    have hP2 := pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hQ22S hQ2S (l := 14 * W) (s := 1000 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQ22L ⊢; omega) (by omega) (by omega)
    have hP3 := pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hQ1S hP2 (l := 16 * W) (s := 1500 * W) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQ22L ⊢; omega) (by omega) (by omega)
    have hAll := comp_s_flat _ (tmNatPowMod M) ((q₁, q₂), (r₁, r₂)) hP3
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hPowC.2) (l := 20 * W) (s := 10 * mulSpace M (4 * W) + 2 * 10 ^ 6 * W)
      (by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, inv₁, W] at hInLp hQ22L hInvL ⊢; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmCrtSignedInv

private lemma tmCrtSignedX_cost (M : MulSpec) (p : CrtArg) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    (tmCrtSignedX M).timeOf p ≤ 5 * 10 ^ 18 * (W * mulTimeBound M (4 * W) + W ^ 3) ∧
    (tmCrtSignedX M).spaceOf p ≤ 40 * mulSpace M (4 * W) + 5 * 10 ^ 6 * W := by
  rcases p with ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩
  dsimp only
  set W := (natEnc q₁).length + (natEnc q₂).length + (natEnc r₁).length + (natEnc r₂).length + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ mulTimeBound M (4 * W) := Nat.zero_le _
  have hMW_le : mulTimeBound M (4 * W) ≤ W * mulTimeBound M (4 * W) := Nat.le_mul_of_pos_left _ (by omega)
  have hQL : (nat2Enc (q₁, q₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hQLp : (pairBitEnc natEnc natEnc (q₁, q₂)).length ≤ 3 * W := hQL
  have hRL : (nat2Enc (r₁, r₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hRLp : (pairBitEnc natEnc natEnc (r₁, r₂)).length ≤ 3 * W := hRL
  have hInL : (crtArgEnc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc nat2Enc nat2Enc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := hInL
  set r₁' := r₁ % q₁
  set d := r₂ % q₂ + q₂ - r₁' % q₂
  set inv₁ := natPowMod q₁ (q₂ - 2) q₂
  set prd := d * inv₁; set t := prd % q₂; set q1t := q₁ * t; set x := r₁' + q1t
  have hR1'L : (natEnc r₁').length ≤ W := le_trans (natEnc_length_mod_le r₁ q₁) (by dsimp only [W]; omega)
  have hR2'L : (natEnc (r₂ % q₂)).length ≤ W := le_trans (natEnc_length_mod_le r₂ q₂) (by dsimp only [W]; omega)
  have hDL : (natEnc d).length ≤ 2 * W :=
    le_trans (natEnc_length_sub_le _ _) (le_trans (natEnc_length_add_le _ _) (by dsimp only [W] at hR2'L ⊢; omega))
  have hInvL : (natEnc inv₁).length ≤ W := by
    by_cases hq20 : q₂ = 0
    · dsimp only [inv₁]; subst hq20; simp [natPowMod]; dsimp only [W]; omega
    · dsimp only [inv₁]; rw [natPowMod_eq_pow_mod hq20]
      exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
  have hPrdL : (natEnc prd).length ≤ 3 * W := le_trans (natEnc_length_mul_le d inv₁) (by omega)
  have hTL : (natEnc t).length ≤ 3 * W := le_trans (natEnc_length_mod_le prd q₂) hPrdL
  have hQ1TL : (natEnc q1t).length ≤ 4 * W := le_trans (natEnc_length_mul_le q₁ t) (by dsimp only [W] at hTL ⊢; omega)
  have hXL : (natEnc x).length ≤ 5 * W := le_trans (natEnc_length_add_le r₁' q1t) (by omega)
  have hDiffC : tmCrtSignedDiff.timeOf ((q₁, q₂), (r₁, r₂)) ≤ 5 * 10 ^ 12 * W ^ 2 ∧
      tmCrtSignedDiff.spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 2 * 10 ^ 6 * W :=
    tmCrtSignedDiff_cost ((q₁, q₂), (r₁, r₂))
  have hInvC : (tmCrtSignedInv M).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 10 ^ 16 * (W * mulTimeBound M (4 * W) + W ^ 3) ∧
      (tmCrtSignedInv M).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 10 * mulSpace M (4 * W) + 2 * 10 ^ 6 * W :=
    tmCrtSignedInv_cost M ((q₁, q₂), (r₁, r₂))
  have hModBd : ∀ a b, (natEnc a).length ≤ 3 * W → (natEnc b).length ≤ W →
      tmNatMod.timeOf (a, b) ≤ 10 ^ 10 * W ^ 2 ∧ tmNatMod.spaceOf (a, b) ≤ 2 * 10 ^ 5 * W := by
    intro a b ha hb
    constructor
    · have h := tmNatMod_timeOf_le (a, b); dsimp only [Prod.fst, Prod.snd] at h
      have h1 : (natEnc a).length + (natEnc b).length + 1 ≤ 5 * W := by omega
      have h2 : ((natEnc a).length + (natEnc b).length + 1) ^ 2 ≤ 25 * W ^ 2 := by
        calc _ ≤ (5 * W) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 25 * W ^ 2 := by ring
      nlinarith only [h, h2, hW4, hWleW2]
    · have h := tmNatMod_spaceOf_le (a, b); dsimp only [Prod.fst, Prod.snd] at h; omega
  have hMulBd : ∀ a b, (natEnc a).length + (natEnc b).length ≤ 4 * W →
      (tmNatMul M).timeOf (a, b) ≤ 4 * mulTimeBound M (4 * W) + 200 * W ∧
      (tmNatMul M).spaceOf (a, b) ≤ mulSpace M (4 * W) + 100 * W := by
    intro a b hab
    constructor
    · have h := tmNatMul_timeOf_le M (a, b); dsimp only [Prod.fst, Prod.snd] at h
      have h1 := le_mulTimeBound M hab; omega
    · have h := tmNatMul_spaceOf_le M (a, b); dsimp only [Prod.fst, Prod.snd] at h
      have h1 := le_mulSpace M hab; omega
  have hMod1 := hModBd r₁ q₁ (by dsimp only [W]; omega) (by dsimp only [W]; omega)
  have hMod4 := hModBd prd q₂ hPrdL (by dsimp only [W]; omega)
  have hMul1 := hMulBd d inv₁ (by omega)
  have hMul2 := hMulBd q₁ t (by dsimp only [W] at hTL ⊢; omega)
  dsimp only [tmCrtSignedX, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.fst nat2Enc nat2Enc).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 150 * W := by simp only [tm2Spec_fst_timeOf]; omega
    have hRT : (TM2Spec.snd nat2Enc nat2Enc).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 150 * W := by simp only [tm2Spec_snd_timeOf]; omega
    have hQ1T := comp_t _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega)
    have hQ2T := comp_t _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega)
    have hR1T := comp_t _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hRT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hRLp ⊢; omega)
    have hR1'T := comp_t _ tmNatMod ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hR1T hQ1T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod1.1) (l := 16 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', W] at hInLp hR1'L ⊢; omega)
    have hPrdT := comp_t _ (tmNatMul M) ((q₁, q₂), (r₁, r₂)) (pair_t tmCrtSignedDiff (tmCrtSignedInv M) ((q₁, q₂), (r₁, r₂)) hDiffC.1 hInvC.1 (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁] at hInLp hDL hInvL ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMul1.1) (l := 22 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd] at hInLp hDL hInvL hPrdL ⊢; omega)
    have hTT := comp_t _ tmNatMod ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hPrdT hQ2T (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, W] at hInLp hPrdL ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod4.1) (l := 24 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, t, W] at hInLp hPrdL hTL ⊢; omega)
    have hQ1TT := comp_t _ (tmNatMul M) ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hQ1T hTT (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, t, W] at hInLp hTL ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMul2.1) (l := 24 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, t, q1t, W] at hInLp hTL hQ1TL ⊢; omega)
    have hAll := comp_t _ tmNatAdd ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hR1'T hQ1TT (l := 18 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, t, q1t] at hInLp hR1'L hQ1TL ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_timeOf_le (r₁', q1t)) (l := 26 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, t, q1t, x] at hInLp hR1'L hQ1TL hXL ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, hMW_le, hR1'L, hQ1TL])
  · have hQS : (TM2Spec.fst nat2Enc nat2Enc).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 100 * W := by simp only [tm2Spec_fst_spaceOf]; omega
    have hRS : (TM2Spec.snd nat2Enc nat2Enc).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 100 * W := by simp only [tm2Spec_snd_spaceOf]; omega
    have hQ1S := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega) (by omega) (by omega)
    have hQ2S := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega) (by omega) (by omega)
    have hR1S := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hRS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hRLp ⊢; omega) (by omega) (by omega)
    have hR1'S := comp_s_flat _ tmNatMod ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hR1S hQ1S (l := 14 * W) (s := 500 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod1.2) (l := 16 * W) (s := 3 * 10 ^ 5 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', W] at hInLp hR1'L ⊢; omega) (by omega) (by omega)
    have hPrdS := comp_s_flat _ (tmNatMul M) ((q₁, q₂), (r₁, r₂)) (pair_s_flat tmCrtSignedDiff (tmCrtSignedInv M) ((q₁, q₂), (r₁, r₂)) hDiffC.2 hInvC.2 (l := 16 * W) (s := 15 * mulSpace M (4 * W) + 42 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁] at hInLp hDL hInvL ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMul1.2) (l := 22 * W) (s := 20 * mulSpace M (4 * W) + 44 * 10 ^ 5 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd] at hInLp hDL hInvL hPrdL ⊢; omega) (by omega) (by omega)
    have hTS := comp_s_flat _ tmNatMod ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hPrdS hQ2S (l := 16 * W) (s := 25 * mulSpace M (4 * W) + 45 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, W] at hInLp hPrdL ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMod4.2) (l := 24 * W) (s := 30 * mulSpace M (4 * W) + 47 * 10 ^ 5 * W)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, t, W] at hInLp hPrdL hTL ⊢; omega) (by omega) (by omega)
    have hQ1TS := comp_s_flat _ (tmNatMul M) ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hQ1S hTS (l := 16 * W) (s := 34 * mulSpace M (4 * W) + 48 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, t, W] at hInLp hTL ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMul2.2) (l := 24 * W) (s := 36 * mulSpace M (4 * W) + 49 * 10 ^ 5 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, t, q1t, W] at hInLp hTL hQ1TL ⊢; omega) (by omega) (by omega)
    have hAll := comp_s_flat _ tmNatAdd ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hR1'S hQ1TS (l := 18 * W) (s := 38 * mulSpace M (4 * W) + 495 * 10 ^ 4 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, t, q1t] at hInLp hR1'L hQ1TL ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_spaceOf_le (r₁', q1t)) (l := 26 * W) (s := 40 * mulSpace M (4 * W) + 5 * 10 ^ 6 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, r₁', d, inv₁, prd, t, q1t, x] at hInLp hR1'L hQ1TL hXL ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd, r₁', d, inv₁, prd, t, q1t] at hR1'L hQ1TL ⊢; omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmCrtSignedX

private lemma tmCrtSignedNZ_cost (M : MulSpec) (p : CrtArg) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    (tmCrtSignedNZ M).timeOf p ≤ 3 * 10 ^ 20 * (W * mulTimeBound M (4 * W) + W ^ 3) ∧
    (tmCrtSignedNZ M).spaceOf p ≤ 80 * mulSpace M (4 * W) + 15 * 10 ^ 6 * W := by
  rcases p with ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩
  dsimp only
  set W := (natEnc q₁).length + (natEnc q₂).length + (natEnc r₁).length + (natEnc r₂).length + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ mulTimeBound M (4 * W) := Nat.zero_le _
  have hMW_le : mulTimeBound M (4 * W) ≤ W * mulTimeBound M (4 * W) := Nat.le_mul_of_pos_left _ (by omega)
  have hQL : (nat2Enc (q₁, q₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hQLp : (pairBitEnc natEnc natEnc (q₁, q₂)).length ≤ 3 * W := hQL
  have hRL : (nat2Enc (r₁, r₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hInL : (crtArgEnc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc nat2Enc nat2Enc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := hInL
  set x := r₁ % q₁ + q₁ * (((r₂ % q₂ + q₂ - (r₁ % q₁) % q₂) * natPowMod q₁ (q₂ - 2) q₂) % q₂)
  have hXL : (natEnc x).length ≤ 5 * W := by
    have h1 : (natEnc (r₁ % q₁)).length ≤ W := le_trans (natEnc_length_mod_le _ _) (by dsimp only [W]; omega)
    have h2 : (natEnc (r₂ % q₂)).length ≤ W := le_trans (natEnc_length_mod_le _ _) (by dsimp only [W]; omega)
    have h3 : (natEnc (natPowMod q₁ (q₂ - 2) q₂)).length ≤ W := by
      by_cases hq20 : q₂ = 0
      · subst hq20; simp [natPowMod]; dsimp only [W]; omega
      · rw [natPowMod_eq_pow_mod hq20]
        exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
    have h4 : (natEnc (r₂ % q₂ + q₂ - (r₁ % q₁) % q₂)).length ≤ 2 * W :=
      le_trans (natEnc_length_sub_le _ _) (le_trans (natEnc_length_add_le _ _) (by dsimp only [W] at h2 ⊢; omega))
    have h5 : (natEnc (((r₂ % q₂ + q₂ - (r₁ % q₁) % q₂) * natPowMod q₁ (q₂ - 2) q₂) % q₂)).length ≤ 3 * W :=
      le_trans (natEnc_length_mod_le _ _) (le_trans (natEnc_length_mul_le _ _) (by omega))
    have h6 : (natEnc (q₁ * (((r₂ % q₂ + q₂ - (r₁ % q₁) % q₂) * natPowMod q₁ (q₂ - 2) q₂) % q₂))).length ≤ 4 * W :=
      le_trans (natEnc_length_mul_le _ _) (by dsimp only [W] at h5 ⊢; omega)
    exact le_trans (natEnc_length_add_le _ _) (by omega)
  have hProdL : (natEnc (q₁ * q₂)).length ≤ W := le_trans (natEnc_length_mul_le q₁ q₂) (by dsimp only [W]; omega)
  have h2XL : (natEnc (2 * x)).length ≤ 6 * W := by
    have h1 := natEnc_length_mul_le 2 x
    have h2 : (natEnc 2).length = 2 := by decide
    omega
  have hSubL : (natEnc (q₁ * q₂ - x)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hProdL
  have hPosL : (pairBitEnc boolBitEnc natEnc (false, x)).length ≤ 7 * W := by rw [pairBitEnc_length]; simp [boolBitEnc]; omega
  have hNegL : (pairBitEnc boolBitEnc natEnc (true, q₁ * q₂ - x)).length ≤ 7 * W := by rw [pairBitEnc_length]; simp [boolBitEnc]; omega
  have hXC : (tmCrtSignedX M).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 5 * 10 ^ 18 * (W * mulTimeBound M (4 * W) + W ^ 3) ∧
      (tmCrtSignedX M).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 40 * mulSpace M (4 * W) + 5 * 10 ^ 6 * W :=
    tmCrtSignedX_cost M ((q₁, q₂), (r₁, r₂))
  have hMulC : (tmNatMul M).timeOf (q₁, q₂) ≤ 4 * mulTimeBound M (4 * W) + 200 * W ∧
      (tmNatMul M).spaceOf (q₁, q₂) ≤ mulSpace M (4 * W) + 100 * W := by
    have hab : (natEnc q₁).length + (natEnc q₂).length ≤ 4 * W := by dsimp only [W]; omega
    constructor
    · have h := tmNatMul_timeOf_le M (q₁, q₂); dsimp only [Prod.fst, Prod.snd] at h
      have h1 := le_mulTimeBound M hab; omega
    · have h := tmNatMul_spaceOf_le M (q₁, q₂); dsimp only [Prod.fst, Prod.snd] at h
      have h1 := le_mulSpace M hab; omega
  have hNonZeroL : (pairBitEnc boolBitEnc natEnc (if decide (2 * x < q₁ * q₂) = true then (false, x) else (true, q₁ * q₂ - x))).length ≤ 7 * W := by
    split_ifs <;> assumption
  dsimp only [tmCrtSignedNZ, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.fst nat2Enc nat2Enc).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 150 * W := by simp only [tm2Spec_fst_timeOf]; omega
    have hQ1T := comp_t _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega)
    have hQ2T := comp_t _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega)
    have hProdT := comp_t _ (tmNatMul M) ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hQ1T hQ2T (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMulC.1) (l := 16 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hProdL ⊢; omega)
    have h2XT := comp_t (tmCrtSignedX M) tmNatShiftL1 ((q₁, q₂), (r₁, r₂)) hXC.1
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatShiftL1_timeOf_le x) (l := 25 * W)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp hXL h2XL ⊢; omega)
    have hLtT := comp_t _ tmNatLt ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) h2XT hProdT (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp h2XL hProdL ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatLt_timeOf_le (2 * x, q₁ * q₂)) (l := 28 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp h2XL hProdL ⊢; simp [boolBitEnc]; omega)
    have hPosT := pair_t (TM2Spec.const crtArgEnc boolBitEnc false) (tmCrtSignedX M) ((q₁, q₂), (r₁, r₂))
      (by simp only [tm2Spec_const_timeOf]; omega : (TM2Spec.const crtArgEnc boolBitEnc false).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 120 * W)
      hXC.1 (l := 20 * W) (by simp [boolBitEnc]; dsimp only [x] at hInLp hXL ⊢; omega)
    have hSubT := comp_t _ tmNatSub ((q₁, q₂), (r₁, r₂)) (pair_t _ _ ((q₁, q₂), (r₁, r₂)) hProdT hXC.1 (l := 20 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp hProdL hXL ⊢; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatSub_timeOf_le (q₁ * q₂, x)) (l := 24 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp hProdL hXL hSubL ⊢; omega)
    have hNegT := pair_t (TM2Spec.const crtArgEnc boolBitEnc true) _ ((q₁, q₂), (r₁, r₂))
      (by simp only [tm2Spec_const_timeOf]; omega : (TM2Spec.const crtArgEnc boolBitEnc true).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 120 * W)
      hSubT (l := 16 * W) (by simp [boolBitEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp hSubL ⊢; omega)
    have hAll := cond_t _ _ _ ((q₁, q₂), (r₁, r₂)) hLtT (t1 := 6 * 10 ^ 19 * (W * mulTimeBound M (4 * W) + W ^ 3))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · dsimp only [Prod.fst, Prod.snd] at hPosT; exact le_trans hPosT (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, hMW_le])
          · dsimp only [Prod.fst, Prod.snd] at hNegT; exact le_trans hNegT (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, hMW_le, hProdL, hXL]))
      (l := 25 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp hNonZeroL ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, hMW_le, hXL, h2XL, hProdL])
  · have hQS : (TM2Spec.fst nat2Enc nat2Enc).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 100 * W := by simp only [tm2Spec_fst_spaceOf]; omega
    have hQ1S := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega) (by omega) (by omega)
    have hQ2S := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega) (by omega) (by omega)
    have hProdS := comp_s_flat _ (tmNatMul M) ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hQ1S hQ2S (l := 14 * W) (s := 500 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMulC.2) (l := 16 * W) (s := 2 * mulSpace M (4 * W) + 700 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hProdL ⊢; omega) (by omega) (by omega)
    have h2XS := comp_s_flat (tmCrtSignedX M) tmNatShiftL1 ((q₁, q₂), (r₁, r₂)) hXC.2
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatShiftL1_spaceOf_le x) (l := 25 * W)
      (s := 45 * mulSpace M (4 * W) + 55 * 10 ^ 5 * W)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp hXL h2XL ⊢; omega) (by omega) (by omega)
    have hLtS := comp_s_flat _ tmNatLt ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) h2XS hProdS (l := 20 * W) (s := 50 * mulSpace M (4 * W) + 6 * 10 ^ 6 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp h2XL hProdL ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatLt_spaceOf_le (2 * x, q₁ * q₂)) (l := 28 * W) (s := 55 * mulSpace M (4 * W) + 65 * 10 ^ 5 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp h2XL hProdL ⊢; simp [boolBitEnc]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hPosS := pair_s_flat (TM2Spec.const crtArgEnc boolBitEnc false) (tmCrtSignedX M) ((q₁, q₂), (r₁, r₂))
      (by simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega : (TM2Spec.const crtArgEnc boolBitEnc false).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 120 * W)
      hXC.2 (l := 20 * W) (s := 45 * mulSpace M (4 * W) + 55 * 10 ^ 5 * W)
      (by simp [boolBitEnc]; dsimp only [x] at hInLp hXL ⊢; omega) (by omega) (by omega)
    have hSubS := comp_s_flat _ tmNatSub ((q₁, q₂), (r₁, r₂)) (pair_s_flat _ _ ((q₁, q₂), (r₁, r₂)) hProdS hXC.2 (l := 20 * W) (s := 45 * mulSpace M (4 * W) + 55 * 10 ^ 5 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp hProdL hXL ⊢; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatSub_spaceOf_le (q₁ * q₂, x)) (l := 24 * W) (s := 50 * mulSpace M (4 * W) + 6 * 10 ^ 6 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp hProdL hXL hSubL ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hNegS := pair_s_flat (TM2Spec.const crtArgEnc boolBitEnc true) _ ((q₁, q₂), (r₁, r₂))
      (by simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega : (TM2Spec.const crtArgEnc boolBitEnc true).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 120 * W)
      hSubS (l := 16 * W) (s := 55 * mulSpace M (4 * W) + 65 * 10 ^ 5 * W)
      (by simp [boolBitEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp hSubL ⊢; omega) (by omega) (by omega)
    have hAll := cond_s_flat _ _ _ ((q₁, q₂), (r₁, r₂)) hLtS (sb := 60 * mulSpace M (4 * W) + 7 * 10 ^ 6 * W)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · exact le_trans hPosS (by omega)
          · exact le_trans hNegS (by omega))
      (l := 25 * W) (s := 80 * mulSpace M (4 * W) + 15 * 10 ^ 6 * W)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, x] at hInLp hNonZeroL ⊢; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmCrtSignedNZ

/-- Time & space bound for `tmCrtSigned M`. -/
lemma tmCrtSigned_cost (M : MulSpec) (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    (tmCrtSigned M).timeOf p ≤ 2 * 10 ^ 21 * (W * mulTimeBound M (4 * W) + W ^ 3) ∧
    (tmCrtSigned M).spaceOf p ≤ 100 * mulSpace M (4 * W) + 2 * 10 ^ 7 * W := by
  rcases p with ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩
  dsimp only
  change (tmCrtSignedPair M).timeOf ((q₁, q₂), (r₁, r₂)) ≤ _ ∧ (tmCrtSignedPair M).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ _
  set W := (natEnc q₁).length + (natEnc q₂).length + (natEnc r₁).length + (natEnc r₂).length + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ mulTimeBound M (4 * W) := Nat.zero_le _
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hQL : (nat2Enc (q₁, q₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hQLp : (pairBitEnc natEnc natEnc (q₁, q₂)).length ≤ 3 * W := hQL
  have hRL : (nat2Enc (r₁, r₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hInL : (crtArgEnc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc nat2Enc nat2Enc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := hInL
  have hZeroL : (pairBitEnc boolBitEnc natEnc (false, 0)).length ≤ 5 := by rw [pairBitEnc_length, h0L]; simp [boolBitEnc]
  set x := r₁ % q₁ + q₁ * (((r₂ % q₂ + q₂ - (r₁ % q₁) % q₂) * natPowMod q₁ (q₂ - 2) q₂) % q₂)
  have hXL : (natEnc x).length ≤ 5 * W := by
    have h1 : (natEnc (r₁ % q₁)).length ≤ W := le_trans (natEnc_length_mod_le _ _) (by dsimp only [W]; omega)
    have h2 : (natEnc (r₂ % q₂)).length ≤ W := le_trans (natEnc_length_mod_le _ _) (by dsimp only [W]; omega)
    have h3 : (natEnc (natPowMod q₁ (q₂ - 2) q₂)).length ≤ W := by
      by_cases hq20 : q₂ = 0
      · subst hq20; simp [natPowMod]; dsimp only [W]; omega
      · rw [natPowMod_eq_pow_mod hq20]
        exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
    have h4 : (natEnc (r₂ % q₂ + q₂ - (r₁ % q₁) % q₂)).length ≤ 2 * W :=
      le_trans (natEnc_length_sub_le _ _) (le_trans (natEnc_length_add_le _ _) (by dsimp only [W] at h2 ⊢; omega))
    have h5 : (natEnc (((r₂ % q₂ + q₂ - (r₁ % q₁) % q₂) * natPowMod q₁ (q₂ - 2) q₂) % q₂)).length ≤ 3 * W :=
      le_trans (natEnc_length_mod_le _ _) (le_trans (natEnc_length_mul_le _ _) (by omega))
    have h6 : (natEnc (q₁ * (((r₂ % q₂ + q₂ - (r₁ % q₁) % q₂) * natPowMod q₁ (q₂ - 2) q₂) % q₂))).length ≤ 4 * W :=
      le_trans (natEnc_length_mul_le _ _) (by dsimp only [W] at h5 ⊢; omega)
    exact le_trans (natEnc_length_add_le _ _) (by omega)
  have hProdL : (natEnc (q₁ * q₂)).length ≤ W := le_trans (natEnc_length_mul_le q₁ q₂) (by dsimp only [W]; omega)
  have hSubL : (natEnc (q₁ * q₂ - x)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hProdL
  have hPosL : (pairBitEnc boolBitEnc natEnc (false, x)).length ≤ 7 * W := by rw [pairBitEnc_length]; simp [boolBitEnc]; omega
  have hNegL : (pairBitEnc boolBitEnc natEnc (true, q₁ * q₂ - x)).length ≤ 7 * W := by rw [pairBitEnc_length]; simp [boolBitEnc]; omega
  have hNZL : (pairBitEnc boolBitEnc natEnc (if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x))).length ≤ 7 * W := by
    split_ifs <;> assumption
  have hC2OutL : (pairBitEnc boolBitEnc natEnc
      (if decide (q₂ = 0) = true then (false, 0)
       else if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x))).length ≤ 7 * W := by
    by_cases h : decide (q₂ = 0) = true
    · simp only [h, ↓reduceIte]; omega
    · simp only [h]; exact hNZL
  have hC1OutL : (pairBitEnc boolBitEnc natEnc
      (if decide (q₁ = 0) = true then (false, 0)
       else if decide (q₂ = 0) = true then (false, 0)
       else if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x))).length ≤ 7 * W := by
    by_cases h : decide (q₁ = 0) = true
    · simp only [h, ↓reduceIte]; omega
    · simp only [h]; exact hC2OutL
  have hNZC : (tmCrtSignedNZ M).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 3 * 10 ^ 20 * (W * mulTimeBound M (4 * W) + W ^ 3) ∧
      (tmCrtSignedNZ M).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 80 * mulSpace M (4 * W) + 15 * 10 ^ 6 * W :=
    tmCrtSignedNZ_cost M ((q₁, q₂), (r₁, r₂))
  have hIZ1 := tmNatIsZeroLocal_cost q₁
  have hIZ2 := tmNatIsZeroLocal_cost q₂
  dsimp only [tmCrtSignedPair, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.fst nat2Enc nat2Enc).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 150 * W := by simp only [tm2Spec_fst_timeOf]; omega
    have hQ1T := comp_t _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQT (t₂ := 80 * W) (by simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega)
    have hQ2T := comp_t _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQT (t₂ := 80 * W) (by simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega)
    have hQ10T := comp_t _ tmNatIsZeroLocal ((q₁, q₂), (r₁, r₂)) hQ1T (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hIZ1.1) (l := 14 * W) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [W] at hInLp ⊢; omega)
    have hQ20T := comp_t _ tmNatIsZeroLocal ((q₁, q₂), (r₁, r₂)) hQ2T (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hIZ2.1) (l := 14 * W) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [W] at hInLp ⊢; omega)
    have hZeroT : (TM2Spec.const crtArgEnc (pairBitEnc boolBitEnc natEnc) (false, 0)).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 120 * W := by
      simp only [tm2Spec_const_timeOf]; omega
    have hC2 := cond_t _ _ (tmCrtSignedNZ M) ((q₁, q₂), (r₁, r₂)) hQ20T (t1 := 3 * 10 ^ 20 * (W * mulTimeBound M (4 * W) + W ^ 3))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · exact le_trans hZeroT (by nlinarith only [hW4, hWleW2, hW2leW3, hM0])
          · exact hNZC.1)
      (l := 25 * W)
      (by change (crtArgEnc ((q₁, q₂), (r₁, r₂))).length + (pairBitEnc boolBitEnc natEnc
            (if decide (q₂ = 0) = true then (false, 0)
             else if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x))).length + 1 ≤ 25 * W
          omega)
    have hC1 := cond_t _ _ _ ((q₁, q₂), (r₁, r₂)) hQ10T (t1 := 7 * 10 ^ 20 * (W * mulTimeBound M (4 * W) + W ^ 3))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · exact le_trans hZeroT (by nlinarith only [hW4, hWleW2, hW2leW3, hM0])
          · exact le_trans hC2 (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, show (natEnc q₂).length ≤ W by dsimp only [W]; omega]))
      (l := 25 * W)
      (by change (crtArgEnc ((q₁, q₂), (r₁, r₂))).length + (pairBitEnc boolBitEnc natEnc
            (if decide (q₁ = 0) = true then (false, 0)
             else if decide (q₂ = 0) = true then (false, 0)
             else if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x))).length + 1 ≤ 25 * W
          omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hC1) (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, show (natEnc q₁).length ≤ W by dsimp only [W]; omega])
  · have hQS : (TM2Spec.fst nat2Enc nat2Enc).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 100 * W := by simp only [tm2Spec_fst_spaceOf]; omega
    have hQ1S := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega) (by omega) (by omega)
    have hQ2S := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((q₁, q₂), (r₁, r₂)) hQS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega) (l := 16 * W) (s := 200 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, W] at hInLp hQLp ⊢; omega) (by omega) (by omega)
    have hQ10S := comp_s_flat _ tmNatIsZeroLocal ((q₁, q₂), (r₁, r₂)) hQ1S (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hIZ1.2) (l := 14 * W) (s := 500 * W) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [W] at hInLp ⊢; omega) (by omega) (by dsimp only [W]; omega)
    have hQ20S := comp_s_flat _ tmNatIsZeroLocal ((q₁, q₂), (r₁, r₂)) hQ2S (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hIZ2.2) (l := 14 * W) (s := 500 * W) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [W] at hInLp ⊢; omega) (by omega) (by dsimp only [W]; omega)
    have hZeroS : (TM2Spec.const crtArgEnc (pairBitEnc boolBitEnc natEnc) (false, 0)).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 120 * W := by
      simp only [tm2Spec_const_spaceOf]; omega
    have hC2 := cond_s_flat _ _ (tmCrtSignedNZ M) ((q₁, q₂), (r₁, r₂)) hQ20S (sb := 80 * mulSpace M (4 * W) + 15 * 10 ^ 6 * W)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · exact le_trans hZeroS (by omega)
          · exact hNZC.2)
      (l := 25 * W) (s := 90 * mulSpace M (4 * W) + 18 * 10 ^ 6 * W)
      (by change (crtArgEnc ((q₁, q₂), (r₁, r₂))).length + (pairBitEnc boolBitEnc natEnc
            (if decide (q₂ = 0) = true then (false, 0)
             else if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x))).length + 1 ≤ 25 * W
          omega) (by omega) (by omega)
    have hAll := cond_s_flat _ _ _ ((q₁, q₂), (r₁, r₂)) hQ10S (sb := 90 * mulSpace M (4 * W) + 18 * 10 ^ 6 * W)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; split_ifs
          · exact le_trans hZeroS (by omega)
          · exact hC2)
      (l := 25 * W) (s := 100 * mulSpace M (4 * W) + 2 * 10 ^ 7 * W)
      (by change (crtArgEnc ((q₁, q₂), (r₁, r₂))).length + (pairBitEnc boolBitEnc natEnc
            (if decide (q₁ = 0) = true then (false, 0)
             else if decide (q₂ = 0) = true then (false, 0)
             else if 2 * x < q₁ * q₂ then (false, x) else (true, q₁ * q₂ - x))).length + 1 ≤ 25 * W
          omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmCrtSignedPair tmCrtSigned

end LogProdCRTSection

end PrimeFinTM2.TM2.PrimeCounting
