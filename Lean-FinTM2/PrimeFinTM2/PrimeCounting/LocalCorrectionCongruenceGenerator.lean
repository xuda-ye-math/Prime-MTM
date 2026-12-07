import PrimeFinTM2.PrimeCounting.LocalCorrectionMathematics

/-!
# Local Correction Stages 1 & 2: Even-Odd Congruence Generator and Merge Sort

Implements and verifies Stages 1 and 2 of the Section 5 local correction on `FinTM2`:
1. **Even-key congruence records (`genCongRecsEven`)**: for each prime `p ∈ primes` and offset
   `u ∈ [0, 2 * Δ₀]`, computes the arithmetic progression `(key0, keyStep, cnt)` once via
   `natPowMod` (`p ∤ W₂`) or divisibility check (`p ∣ W₂`), then streams `(2 * key, p)` in pure
   `O(W)` time per emitted record (zero multiplications in the inner loop).
2. **Odd-key sentinels (`oddSentinels`)**: streams `(2 * k + 1, 0)` for `0 ≤ k < (n / W₂) * (2 * Δ₀ + 1)`
   so that after merge-sorting by `.1`, every block-offset pair `(j, u)` appears in strict ascending
   order as all its distinct prime records `(2 * k, p)` (`p ≥ 2`) immediately followed by its unique
   terminator sentinel `(2 * k + 1, 0)`.
3. **Combined `tmSortedEvenOddRecs (M : MulSpec)`** with tight linear-in-`R_all` time and space
   bounds (`tmSortedEvenOddRecs_cost`), ready for the single-pass Stage 3 stream scan.
-/

open Turing Computability StateTransition PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines
open Finset BigOperators

namespace PrimeFinTM2.TM2.PrimeCounting

/-! ## Section 1: Pure Even-Odd Congruence Generation & `listScanTime` Additive Helpers -/

/-- Additive step-time helper for `listScanTime` when each step's cost is bounded by
`baseT + cOut * (step (s, x)).1.length`. -/
lemma listScanTime_le_additive {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool)
    (eb : β → List Bool) (step : σ × α → List β × σ) (tM : σ × α → ℕ)
    (I : σ → Prop) (baseT cOut : ℕ)
    (hstep : ∀ s x, I s →
      let r := step (s, x)
      I r.2 ∧
      2 * tM (s, x) + 18 * (es s).length + 12 * (ea x).length +
        16 * (listBitEnc eb r.1).length + 12 * (es r.2).length + 50 ≤
        baseT + cOut * r.1.length) :
    ∀ (xs : List α) (s : σ), I s →
      listScanTime es ea eb step tM s xs ≤
        xs.length * baseT + cOut * (listScanRev step s xs).2.length := by
  intro xs
  induction xs with
  | nil => intro s _; simp [listScanTime, listScanRev]
  | cons x xs ih =>
    intro s hs
    rcases hstep s x hs with ⟨hs', ht⟩
    have hrest := ih (step (s, x)).2 hs'
    simp only [listScanTime, listScanRev, List.length_cons, List.length_append]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

/-- Additive step-time helper for `listScanTime` with a predicate `P x` on input list elements. -/
lemma listScanTime_le_additive_mem {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool)
    (eb : β → List Bool) (step : σ × α → List β × σ) (tM : σ × α → ℕ)
    (I : σ → Prop) (P : α → Prop) (baseT cOut : ℕ)
    (hstep : ∀ s x, I s → P x →
      let r := step (s, x)
      I r.2 ∧
      2 * tM (s, x) + 18 * (es s).length + 12 * (ea x).length +
        16 * (listBitEnc eb r.1).length + 12 * (es r.2).length + 50 ≤
        baseT + cOut * r.1.length) :
    ∀ (xs : List α) (s : σ), I s → (∀ x ∈ xs, P x) →
      listScanTime es ea eb step tM s xs ≤
        xs.length * baseT + cOut * (listScanRev step s xs).2.length := by
  intro xs
  induction xs with
  | nil => intro s _ _; simp [listScanTime, listScanRev]
  | cons x xs ih =>
    intro s hs hall
    rcases hstep s x hs (hall x (List.mem_cons_self ..)) with ⟨hs', ht⟩
    have hrest := ih (step (s, x)).2 hs' (fun y hy => hall y (List.mem_cons_of_mem x hy))
    simp only [listScanTime, listScanRev, List.length_cons, List.length_append]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

/-- Space helper for `listScanSpace` with a predicate `P x` on input list elements. -/
lemma listScanSpace_le_mem {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool)
    (eb : β → List Bool) (step : σ × α → List β × σ) (sM : σ × α → ℕ)
    (I : σ → Prop) (P : α → Prop) (stepS : ℕ)
    (hbase : ∀ s, I s → 3 * (es s).length + 4 ≤ stepS)
    (hstep : ∀ s x, I s → P x →
      let r := step (s, x)
      I r.2 ∧ sM (s, x) ≤ stepS ∧
      3 * (es s).length + 2 * (ea x).length +
        4 * (listBitEnc eb r.1).length + 2 * (es r.2).length + 8 ≤ stepS) :
    ∀ (xs : List α) (s : σ), I s → (∀ x ∈ xs, P x) →
      listScanSpace es ea eb step sM s xs ≤ stepS := by
  intro xs
  induction xs with
  | nil => intro s hs _; exact hbase s hs
  | cons x xs ih =>
    intro s hs hall
    rcases hstep s x hs (hall x (List.mem_cons_self ..)) with ⟨hs', hm, hlen⟩
    have hrest := ih (step (s, x)).2 hs' (fun y hy => hall y (List.mem_cons_of_mem x hy))
    simp only [listScanSpace]
    exact max_le (max_le hm hlen) hrest

/-- Compute arithmetic progression parameters `(jStart, (jStep, cnt))` for `(J, span, u, p, W₂, Δ₀)`. -/
def congAPParams (J u p W₂ Δ₀ : ℕ) : ℕ × (ℕ × ℕ) :=
  if p ≤ 1 then (0, (0, 0))
  else
    let rhs := (Δ₀ + 1 + p - u % p) % p
    if W₂ % p = 0 then
      if rhs = 0 then (1, (1, J)) else (0, (0, 0))
    else
      let inv := natPowMod (W₂ % p) (p - 2) p
      let j0 := (rhs * inv) % p
      let jStart := if j0 = 0 then p else j0
      if jStart ≤ J then (jStart, (p, (J - jStart) / p + 1))
      else (0, (0, 0))

/-- Key-space arithmetic progression parameters `(key0, (keyStep, cnt))` for `(J, span, u, p, W₂, Δ₀)`. -/
def congAPKeyParams (J span u p W₂ Δ₀ : ℕ) : ℕ × (ℕ × ℕ) :=
  let par := congAPParams J u p W₂ Δ₀
  ((par.1 - 1) * span + u, (par.2.1 * span, par.2.2))

/-- Inner stream step emitting `[(key + key, p)]` and advancing `key ↦ key + keyStep`. -/
def congAPEvenStep (a : (ℕ × (ℕ × ℕ)) × Unit) : List (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) :=
  let key := a.1.1; let keyStep := a.1.2.1; let p := a.1.2.2
  ([(key + key, p)], (key + keyStep, (keyStep, p)))

/-- Executable even-key congruence records for one `(p, u)`. -/
def congAPEvenList (J span u p W₂ Δ₀ : ℕ) : List (ℕ × ℕ) :=
  let kp := congAPKeyParams J span u p W₂ Δ₀
  (listScanRev congAPEvenStep (kp.1, (kp.2.1, p)) (List.replicate kp.2.2 ())).2

/-- Stream step over `u = 0, ..., span - 1` for a fixed prime `p`. -/
def genForPEvenStep (a : ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × Unit) :
    List (ℕ × ℕ) × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :=
  let J := a.1.1.1; let span := a.1.1.2.1; let p := a.1.1.2.2
  let W₂ := a.1.2.1; let Δ₀ := a.1.2.2.1; let u := a.1.2.2.2
  (congAPEvenList J span u p W₂ Δ₀, ((J, (span, p)), (W₂, (Δ₀, u + 1))))

/-- Executable even-key congruence records for one prime `p` across all `u < span`. -/
def genCongRecsForPEven (J span W₂ Δ₀ p : ℕ) : List (ℕ × ℕ) :=
  (listScanRev genForPEvenStep ((J, (span, p)), (W₂, (Δ₀, 0))) (List.replicate span ())).2

/-- Stream step over `p ∈ primes`. -/
def genAllPrimesEvenStep (a : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) :
    List (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let J := a.1.1.1; let span := a.1.1.2; let W₂ := a.1.2.1; let Δ₀ := a.1.2.2
  let p := a.2
  (genCongRecsForPEven J span W₂ Δ₀ p, a.1)

/-- Executable even-key congruence records across all `p ∈ primes`. -/
def genCongRecsEven (J span W₂ Δ₀ : ℕ) (primes : List ℕ) : List (ℕ × ℕ) :=
  (listScanRev genAllPrimesEvenStep ((J, span), (W₂, Δ₀)) primes).2

/-- Stream step for odd-key terminator sentinels `(2 * k + 1, 0)`. -/
def oddSentinelStep (a : ℕ × Unit) : List (ℕ × ℕ) × ℕ :=
  ([(a.1 + a.1 + 1, 0)], a.1 + 1)

/-- Executable odd-key terminator sentinels for `0 ≤ k < K`. -/
def oddSentinels (K : ℕ) : List (ℕ × ℕ) :=
  (listScanRev oddSentinelStep 0 (List.replicate K ())).2

/-- Combined Stage 1 + Stage 2 sorted even-odd stream. -/
def sortedEvenOddRecs (n W₂ Δ₀ : ℕ) (primes : List ℕ) : List (ℕ × ℕ) :=
  let J := n / W₂
  let span := 2 * Δ₀ + 1
  mergeSortNatPair (genCongRecsEven J span W₂ Δ₀ primes ++ oddSentinels (J * span))

/-! ### Exact `Perm` and Structural Lemmas for Even-Odd Generation -/

lemma listScanRev_congAPEvenStep (keyStep p : ℕ) :
    ∀ (cnt key : ℕ),
      (listScanRev congAPEvenStep (key, (keyStep, p)) (List.replicate cnt ())).1 =
        (key + cnt * keyStep, (keyStep, p)) ∧
      (listScanRev congAPEvenStep (key, (keyStep, p)) (List.replicate cnt ())).2.reverse =
        (List.range cnt).map (fun i => (2 * (key + i * keyStep), p))
  | 0, key => by simp [listScanRev]
  | cnt + 1, key => by
    have ih := listScanRev_congAPEvenStep keyStep p cnt (key + keyStep)
    simp only [List.replicate_succ, listScanRev, congAPEvenStep]
    refine ⟨?_, ?_⟩
    · rw [ih.1]; congr 1; ring
    · rw [List.reverse_append, List.reverse_singleton, ih.2, List.range_succ_eq_map, List.map_cons,
        List.singleton_append, List.map_map]
      congr 1
      · congr 1; simp; omega
      · apply List.map_congr_left
        intro i _
        change (2 * (key + keyStep + i * keyStep), p) = (2 * (key + (i + 1) * keyStep), p)
        congr 1; ring

lemma congAPEvenList_perm (J span u p W₂ Δ₀ : ℕ) :
    (congAPEvenList J span u p W₂ Δ₀).Perm
      ((congAP J span u p W₂ Δ₀).map (fun r => (2 * r.1, r.2))) := by
  unfold congAPEvenList congAPKeyParams congAPParams congAP
  have hrev : ∀ (key0 keyStep cnt : ℕ),
      (listScanRev congAPEvenStep (key0, (keyStep, p)) (List.replicate cnt ())).2.Perm
        ((List.range cnt).map (fun i => (2 * (key0 + i * keyStep), p))) := fun key0 keyStep cnt => by
    rw [← (listScanRev_congAPEvenStep keyStep p cnt key0).2]
    exact (List.reverse_perm _).symm
  by_cases hp1 : p ≤ 1
  · simp [hp1, listScanRev]
  · simp only [hp1, ↓reduceIte]
    set rhs := (Δ₀ + 1 + p - u % p) % p
    by_cases hW : W₂ % p = 0
    · simp only [hW, ↓reduceIte]
      by_cases hr0 : rhs = 0
      · simp only [hr0, ↓reduceIte]
        have h := hrev ((1 - 1) * span + u) (1 * span) J
        refine h.trans (List.Perm.of_eq ?_)
        rw [List.map_map]
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp]
        congr 1; ring
      · simp [hr0, listScanRev]
    · simp only [hW, ↓reduceIte]
      set inv := natPowMod (W₂ % p) (p - 2) p
      set j0 := (rhs * inv) % p
      set jStart := if j0 = 0 then p else j0
      have hjStart1 : 1 ≤ jStart := by
        dsimp only [jStart]; split_ifs with h0
        · omega
        · omega
      by_cases hle : jStart ≤ J
      · have hnotlt : ¬ J < jStart := by omega
        simp only [hle, hnotlt, ↓reduceIte]
        have h := hrev ((jStart - 1) * span + u) (p * span) ((J - jStart) / p + 1)
        refine h.trans (List.Perm.of_eq ?_)
        rw [List.map_map]
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp]
        have hsub : jStart + i * p - 1 = (jStart - 1) + i * p := by omega
        rw [hsub]
        congr 1; ring
      · have hlt : J < jStart := by omega
        simp [hle, hlt, listScanRev]

lemma listScanRev_genForPEvenStep (J span W₂ Δ₀ p : ℕ) :
    ∀ (cnt u : ℕ),
      (listScanRev genForPEvenStep ((J, (span, p)), (W₂, (Δ₀, u))) (List.replicate cnt ())).1 =
        ((J, (span, p)), (W₂, (Δ₀, u + cnt))) ∧
      (listScanRev genForPEvenStep ((J, (span, p)), (W₂, (Δ₀, u))) (List.replicate cnt ())).2.Perm
        (((List.range cnt).map (fun i => congAP J span (u + i) p W₂ Δ₀)).flatten.map
          (fun r => (2 * r.1, r.2)))
  | 0, u => by simp [listScanRev]
  | cnt + 1, u => by
    have ih := listScanRev_genForPEvenStep J span W₂ Δ₀ p cnt (u + 1)
    simp only [List.replicate_succ, listScanRev, genForPEvenStep]
    refine ⟨?_, ?_⟩
    · rw [ih.1]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (show u + 1 + cnt = u + (cnt + 1) by omega)))
    · rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_append, List.map_map]
      have h1 : (((List.range cnt).map (fun i => congAP J span (u + 1 + i) p W₂ Δ₀)).flatten.map
          (fun r => (2 * r.1, r.2))) =
          (((List.range cnt).map ((fun i => congAP J span (u + i) p W₂ Δ₀) ∘ Nat.succ)).flatten.map
            (fun r => (2 * r.1, r.2))) := by
        congr 2
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp]; congr 1; omega
      have h2 := congAPEvenList_perm J span u p W₂ Δ₀
      have hperm := List.Perm.append ih.2 h2
      rw [h1] at hperm
      have hcomm := List.perm_append_comm
        (l₁ := (((List.range cnt).map ((fun i => congAP J span (u + i) p W₂ Δ₀) ∘ Nat.succ)).flatten.map
          (fun r => (2 * r.1, r.2))))
        (l₂ := (congAP J span u p W₂ Δ₀).map (fun r => (2 * r.1, r.2)))
      have h3 := hperm.trans hcomm
      simpa [add_zero] using h3

lemma genCongRecsForPEven_perm (J span W₂ Δ₀ p : ℕ) :
    (genCongRecsForPEven J span W₂ Δ₀ p).Perm
      ((genCongRecsForP J span W₂ Δ₀ p).map (fun r => (2 * r.1, r.2))) := by
  unfold genCongRecsForPEven genCongRecsForP
  have h := (listScanRev_genForPEvenStep J span W₂ Δ₀ p span 0).2
  rw [List.flatMap_def]
  simpa using h

lemma listScanRev_genAllPrimesEvenStep (J span W₂ Δ₀ : ℕ) :
    ∀ (primes : List ℕ),
      (listScanRev genAllPrimesEvenStep ((J, span), (W₂, Δ₀)) primes).1 = ((J, span), (W₂, Δ₀)) ∧
      (listScanRev genAllPrimesEvenStep ((J, span), (W₂, Δ₀)) primes).2.Perm
        ((genCongRecs J span W₂ Δ₀ primes).map (fun r => (2 * r.1, r.2)))
  | [] => by simp [listScanRev, genCongRecs]
  | p :: ps => by
    have ih := listScanRev_genAllPrimesEvenStep J span W₂ Δ₀ ps
    simp only [listScanRev, genAllPrimesEvenStep, genCongRecs, List.flatMap_cons, List.map_append]
    refine ⟨ih.1, ?_⟩
    have hp := genCongRecsForPEven_perm J span W₂ Δ₀ p
    exact (List.Perm.append ih.2 hp).trans (List.perm_append_comm)

lemma genCongRecsEven_perm (J span W₂ Δ₀ : ℕ) (primes : List ℕ) :
    (genCongRecsEven J span W₂ Δ₀ primes).Perm
      ((genCongRecs J span W₂ Δ₀ primes).map (fun r => (2 * r.1, r.2))) :=
  (listScanRev_genAllPrimesEvenStep J span W₂ Δ₀ primes).2

lemma listScanRev_oddSentinelStep :
    ∀ (cnt i : ℕ),
      (listScanRev oddSentinelStep i (List.replicate cnt ())).1 = i + cnt ∧
      (listScanRev oddSentinelStep i (List.replicate cnt ())).2.reverse =
        (List.range cnt).map (fun d => (2 * (i + d) + 1, 0))
  | 0, i => by simp [listScanRev]
  | cnt + 1, i => by
    have ih := listScanRev_oddSentinelStep cnt (i + 1)
    simp only [List.replicate_succ, listScanRev, oddSentinelStep]
    refine ⟨by rw [ih.1]; omega, ?_⟩
    rw [List.reverse_append, List.reverse_singleton, ih.2, List.range_succ_eq_map, List.map_cons,
      List.singleton_append, List.map_map]
    congr 1
    · congr 1; omega
    · apply List.map_congr_left
      intro d _; dsimp only [Function.comp]; congr 1; omega

lemma oddSentinels_perm (K : ℕ) :
    (oddSentinels K).Perm ((List.range K).map (fun k => (2 * k + 1, 0))) := by
  unfold oddSentinels
  have h := (listScanRev_oddSentinelStep K 0).2
  simp only [zero_add] at h
  rw [← h]
  exact (List.reverse_perm _).symm

lemma oddSentinels_length (K : ℕ) : (oddSentinels K).length = K := by
  rw [(oddSentinels_perm K).length_eq, List.length_map, List.length_range]

/-- Full structural specification of `sortedEvenOddRecs`. -/
theorem sortedEvenOddRecs_spec {n W₂ z₀ Δ₀ : ℕ} {primes : List ℕ}
    (_h2Δ : 2 * Δ₀ + 1 < W₂)
    (hnodup : primes.Nodup)
    (hpr_iff : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ z₀) :
    let S := sortedEvenOddRecs n W₂ Δ₀ primes
    let J := n / W₂
    let span := 2 * Δ₀ + 1
    S.Pairwise (fun a b => a.1 ≤ b.1) ∧
    S.Nodup ∧
    (∀ r, r ∈ S ↔
      (∃ k p, r = (2 * k, p) ∧ p.Prime ∧ p ≤ z₀ ∧
        ∃ j u, 1 ≤ j ∧ j ≤ J ∧ u < span ∧
          k = (j - 1) * span + u ∧ (j * W₂ + u) % p = (Δ₀ + 1) % p) ∨
      (∃ k < J * span, r = (2 * k + 1, 0))) := by
  dsimp only
  set J := n / W₂
  set span := 2 * Δ₀ + 1
  set ev := genCongRecsEven J span W₂ Δ₀ primes
  set od := oddSentinels (J * span)
  set raw := ev ++ od
  set S := mergeSortNatPair raw
  have hpr : ∀ p ∈ primes, p.Prime := fun p hp => (hpr_iff p).mp hp |>.1
  have hperm_sort : S.Perm raw := mergeSortNatPair_perm raw
  have hpw : S.Pairwise (fun a b => a.1 ≤ b.1) := mergeSortNatPair_sorted raw
  have hev_perm : ev.Perm ((genCongRecs J span W₂ Δ₀ primes).map (fun r => (2 * r.1, r.2))) :=
    genCongRecsEven_perm J span W₂ Δ₀ primes
  have hod_perm : od.Perm ((List.range (J * span)).map (fun k => (2 * k + 1, 0))) :=
    oddSentinels_perm (J * span)
  have hev_nodup : ev.Nodup := by
    rw [hev_perm.nodup_iff]
    have hgen_nd : (genCongRecs J span W₂ Δ₀ primes).Nodup :=
      genCongRecs_nodup (by dsimp only [span]; omega) hnodup hpr
    refine List.Nodup.map ?_ hgen_nd
    intro a b hab
    dsimp only at hab
    rcases Prod.mk.inj hab with ⟨h1, h2⟩
    exact Prod.ext (by omega) h2
  have hod_nodup : od.Nodup := by
    rw [hod_perm.nodup_iff]
    refine List.Nodup.map ?_ List.nodup_range
    intro a b hab
    have h1 : 2 * a + 1 = 2 * b + 1 := congr_arg Prod.fst hab
    omega
  have hdisj : ∀ r ∈ ev, r ∉ od := by
    intro r hre hro
    rw [hev_perm.mem_iff, List.mem_map] at hre
    rw [hod_perm.mem_iff, List.mem_map] at hro
    rcases hre with ⟨a, _, rfl⟩
    rcases hro with ⟨k, _, hk⟩
    have := congr_arg Prod.fst hk
    dsimp only at this
    omega
  have hraw_nodup : raw.Nodup := List.nodup_append.mpr ⟨hev_nodup, hod_nodup, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hS_nodup : S.Nodup := hperm_sort.nodup_iff.mpr hraw_nodup
  refine ⟨hpw, hS_nodup, fun r => ?_⟩
  change r ∈ S ↔ _
  rw [hperm_sort.mem_iff, List.mem_append, hev_perm.mem_iff, hod_perm.mem_iff,
    List.mem_map, List.mem_map]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨k, hk, rfl⟩)
    · left
      rw [mem_genCongRecs_iff hpr, hpr_iff] at ha
      rcases ha with ⟨⟨hp, hpz⟩, j, u, hj1, hjJ, hu, hkeq, hcong⟩
      exact ⟨a.1, a.2, rfl, hp, hpz, j, u, hj1, hjJ, hu, hkeq, hcong⟩
    · right
      exact ⟨k, List.mem_range.mp hk, rfl⟩
  · rintro (⟨k, p, rfl, hp, hpz, j, u, hj1, hjJ, hu, hkeq, hcong⟩ | ⟨k, hk, rfl⟩)
    · left
      refine ⟨(k, p), ?_, rfl⟩
      rw [mem_genCongRecs_iff hpr, hpr_iff]
      exact ⟨⟨hp, hpz⟩, j, u, hj1, hjJ, hu, hkeq, hcong⟩
    · right
      exact ⟨k, List.mem_range.mpr hk, rfl⟩

/-- Length bound on `sortedEvenOddRecs` via the Dirichlet hyperbola bound `genCongRecs_length_le`. -/
theorem sortedEvenOddRecs_length_le {n W₂ Δ₀ : ℕ} {primes : List ℕ}
    (h2Δ : 2 * Δ₀ + 1 < W₂) (hΔn : Δ₀ ≤ n)
    (hnodup : primes.Nodup) (hpr : ∀ p ∈ primes, p.Prime) :
    let J := n / W₂
    let span := 2 * Δ₀ + 1
    let S := Nat.sqrt (2 * n) + 1
    (sortedEvenOddRecs n W₂ Δ₀ primes).length ≤
      3 * span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := by
  dsimp only
  set J := n / W₂
  set span := 2 * Δ₀ + 1
  set S := Nat.sqrt (2 * n) + 1
  unfold sortedEvenOddRecs
  rw [(mergeSortNatPair_perm _).length_eq, List.length_append,
    (genCongRecsEven_perm J span W₂ Δ₀ primes).length_eq, List.length_map, oddSentinels_length]
  have h1 := genCongRecs_length_le h2Δ hΔn hnodup hpr
  have hW2_div : 1 ≤ W₂.divisors.card := by
    have hmem : 1 ∈ W₂.divisors := Nat.mem_divisors.mpr ⟨one_dvd W₂, by omega⟩
    exact Finset.one_le_card.mpr ⟨1, hmem⟩
  have h2 : J * span ≤ span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := by
    have hJ : J ≤ S + J * (Nat.log 2 S + 1) := by
      have : J ≤ J * (Nat.log 2 S + 1) := Nat.le_mul_of_pos_right J (by omega)
      omega
    calc J * span = span * J := mul_comm J span
      _ ≤ span * (S + J * (Nat.log 2 S + 1)) := Nat.mul_le_mul_left span hJ
      _ = span * 1 * (S + J * (Nat.log 2 S + 1)) := by rw [mul_one]
      _ ≤ span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left span hW2_div)
  calc (genCongRecs J span W₂ Δ₀ primes).length + J * span
      ≤ 2 * span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) +
          span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := Nat.add_le_add h1 h2
    _ = 3 * span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := by ring

/-- Key bit-length bound for every element of `genCongRecsEven` and `oddSentinels`. -/
lemma mem_genCongRecsEven_key_le {J span W₂ Δ₀ : ℕ} {primes : List ℕ} {r : ℕ × ℕ}
    (hr : r ∈ genCongRecsEven J span W₂ Δ₀ primes) (hpr : ∀ p ∈ primes, p.Prime) :
    r.1 ≤ 2 * (J * span) ∧ r.2 ∈ primes := by
  rw [(genCongRecsEven_perm J span W₂ Δ₀ primes).mem_iff, List.mem_map] at hr
  rcases hr with ⟨a, ha, rfl⟩
  rw [mem_genCongRecs_iff hpr] at ha
  rcases ha with ⟨hp, j, u, hj1, hjJ, hu, hkeq, _⟩
  refine ⟨?_, hp⟩
  dsimp only
  have h1 : (j - 1) * span + u < J * span := by
    have hjm : j - 1 + 1 ≤ J := by omega
    calc (j - 1) * span + u < (j - 1) * span + span := by omega
      _ = (j - 1 + 1) * span := by ring
      _ ≤ J * span := Nat.mul_le_mul_right span hjm
  omega

lemma mem_oddSentinels_key_le {K : ℕ} {r : ℕ × ℕ} (hr : r ∈ oddSentinels K) :
    r.1 ≤ 2 * K + 1 ∧ r.2 = 0 := by
  rw [(oddSentinels_perm K).mem_iff, List.mem_map] at hr
  rcases hr with ⟨k, hk, rfl⟩
  have hlt := List.mem_range.mp hk
  exact ⟨by omega, rfl⟩

/-! ## Section 2: Reusable Cost Combinators, Tuple Projections, and Stage 1+2 `FinTM2` Machines -/

lemma mulTimeBound_mul_maxPushCount_le (M : MulSpec) {a b : ℕ} (h : a ≤ b) :
    mulTimeBound M a * maxPushCount M.tm ≤ mulSpace M b :=
  mulSpace_mono M h

attribute [local irreducible] tmNatAdd tmNatSub tmNatLe tmNatDiv tmNatMod tmNatMul tmNatPowMod
  mulTimeBound

lemma comp_cost {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ s₁ t₂ s₂ l t s : ℕ}
    (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁)
    (h₂ : M₂.timeOf (f a) ≤ t₂ ∧ M₂.spaceOf (f a) ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l)
    (ht : 2 * t₁ + 2 * t₂ + 18 * l ≤ t)
    (hs1 : s₁ + 2 * l ≤ s) (hs2 : s₂ + 2 * l ≤ s) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ t ∧ (TM2Spec.comp M₁ M₂).spaceOf a ≤ s :=
  ⟨le_trans (comp_t M₁ M₂ a h₁.1 h₂.1 hl) ht,
   comp_s_flat M₁ M₂ a h₁.2 h₂.2 hl hs1 hs2⟩

lemma pair_cost {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ s₁ t₂ s₂ l t s : ℕ}
    (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁)
    (h₂ : M₂.timeOf a ≤ t₂ ∧ M₂.spaceOf a ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l)
    (ht : 2 * t₁ + 2 * t₂ + 22 * l ≤ t)
    (hs1 : s₁ + 4 * l ≤ s) (hs2 : s₂ + 4 * l ≤ s) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ t ∧ (TM2Spec.pair M₁ M₂).spaceOf a ≤ s :=
  ⟨le_trans (pair_t M₁ M₂ a h₁.1 h₂.1 hl) ht,
   pair_s_flat M₁ M₂ a h₁.2 h₂.2 hl hs1 hs2⟩

lemma cond_cost {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {t0 s0 t1 sb l t s : ℕ}
    (h0 : M_test.timeOf a ≤ t0 ∧ M_test.spaceOf a ≤ s0)
    (h1 : (if p a then M_t.timeOf a else M_f.timeOf a) ≤ t1)
    (hb : (if p a then M_t.spaceOf a else M_f.spaceOf a) ≤ sb)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l)
    (ht : 2 * t0 + 2 * t1 + 20 * l ≤ t)
    (hs0 : s0 + 3 * l ≤ s) (hsb : sb + 3 * l ≤ s) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤ t ∧ (TM2Spec.cond M_test M_t M_f).spaceOf a ≤ s :=
  ⟨le_trans (cond_t M_test M_t M_f a h0.1 h1 hl) ht,
   cond_s_flat M_test M_t M_f a h0.2 hb hl hs0 hsb⟩

lemma cond_cost_both {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {t0 s0 t1 s1 t2 s2 l t s : ℕ}
    (h0 : M_test.timeOf a ≤ t0 ∧ M_test.spaceOf a ≤ s0)
    (h1 : M_t.timeOf a ≤ t1 ∧ M_t.spaceOf a ≤ s1)
    (h2 : M_f.timeOf a ≤ t2 ∧ M_f.spaceOf a ≤ s2)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l)
    (ht1 : 2 * t0 + 2 * t1 + 20 * l ≤ t) (ht2 : 2 * t0 + 2 * t2 + 20 * l ≤ t)
    (hs0 : s0 + 3 * l ≤ s) (hs1 : s1 + 3 * l ≤ s) (hs2 : s2 + 3 * l ≤ s) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤ t ∧ (TM2Spec.cond M_test M_t M_f).spaceOf a ≤ s :=
  cond_cost M_test M_t M_f a h0 (t1 := max t1 t2) (sb := max s1 s2)
    (by by_cases h : p a = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
        · exact le_trans h1.1 (le_max_left _ _)
        · exact le_trans h2.1 (le_max_right _ _))
    (by by_cases h : p a = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
        · exact le_trans h1.2 (le_max_left _ _)
        · exact le_trans h2.2 (le_max_right _ _))
    hl (by omega) hs0 (by omega)

lemma fst_cost {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) {l : ℕ}
    (hl : (ea p.1).length + (eb p.2).length + 1 ≤ l) :
    (TM2Spec.fst ea eb).timeOf p ≤ 16 * l ∧ (TM2Spec.fst ea eb).spaceOf p ≤ 10 * l := by
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; omega

lemma snd_cost {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) {l : ℕ}
    (hl : (ea p.1).length + (eb p.2).length + 1 ≤ l) :
    (TM2Spec.snd ea eb).timeOf p ≤ 16 * l ∧ (TM2Spec.snd ea eb).spaceOf p ≤ 10 * l := by
  simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; omega

lemma const_cost {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (b : β) (a : α) {l : ℕ}
    (hl : (ea a).length + (eb b).length + 1 ≤ l) :
    (TM2Spec.const ea eb b).timeOf a ≤ 16 * l ∧ (TM2Spec.const ea eb b).spaceOf a ≤ 10 * l := by
  simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]; omega

lemma id_cost {α : Type} (ea : α → List Bool) (a : α) {l : ℕ}
    (hl : (ea a).length + 1 ≤ l) :
    (TM2Spec.id ea).timeOf a ≤ 8 * l ∧ (TM2Spec.id ea).spaceOf a ≤ 8 * l := by
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf]; omega

/-- Reusable tuple projections on `nat3Enc` and `nat4Enc`. -/
noncomputable def tm3_1 : TM2Spec nat3Enc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc nat2Enc

noncomputable def tm3_2 : TM2Spec nat3Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)

noncomputable def tm3_3 : TM2Spec nat3Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)

lemma tm3_1_cost (p : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 3 ≤ W) :
    tm3_1.timeOf p ≤ 80 * W ∧ tm3_1.spaceOf p ≤ 50 * W := by
  have h := fst_cost natEnc nat2Enc p (l := 4 * W) (by rw [nat2Enc_length]; omega)
  exact ⟨by dsimp only [tm3_1]; omega, by dsimp only [tm3_1]; omega⟩

lemma tm3_2_cost (p : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 3 ≤ W) :
    tm3_2.timeOf p ≤ 500 * W ∧ tm3_2.spaceOf p ≤ 150 * W := by
  have h1 := snd_cost natEnc nat2Enc p (l := 4 * W) (by rw [nat2Enc_length]; omega)
  have h2 := fst_cost natEnc natEnc p.2 (l := 2 * W) (by omega)
  exact comp_cost _ _ p h1 h2 (l := 10 * W) (by rw [pairBitEnc_length, nat2Enc_length]; omega) (by omega) (by omega) (by omega)

lemma tm3_3_cost (p : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 3 ≤ W) :
    tm3_3.timeOf p ≤ 500 * W ∧ tm3_3.spaceOf p ≤ 150 * W := by
  have h1 := snd_cost natEnc nat2Enc p (l := 4 * W) (by rw [nat2Enc_length]; omega)
  have h2 := snd_cost natEnc natEnc p.2 (l := 2 * W) (by omega)
  exact comp_cost _ _ p h1 h2 (l := 10 * W) (by rw [pairBitEnc_length, nat2Enc_length]; omega) (by omega) (by omega) (by omega)

attribute [irreducible] tm3_1 tm3_2 tm3_3

noncomputable def tm4_1 : TM2Spec nat4Enc natEnc (fun p => p.1.1) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)

noncomputable def tm4_2 : TM2Spec nat4Enc natEnc (fun p => p.1.2) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

noncomputable def tm4_3 : TM2Spec nat4Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)

noncomputable def tm4_4 : TM2Spec nat4Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

lemma tm4_1_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) {W : ℕ}
    (hW : (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 4 ≤ W) :
    tm4_1.timeOf p ≤ 500 * W ∧ tm4_1.spaceOf p ≤ 150 * W := by
  have h1 := fst_cost nat2Enc nat2Enc p (l := 4 * W) (by rw [nat2Enc_length, nat2Enc_length]; omega)
  have h2 := fst_cost natEnc natEnc p.1 (l := 2 * W) (by omega)
  exact comp_cost _ _ p h1 h2 (l := 12 * W) (by rw [pairBitEnc_length, nat2Enc_length, nat2Enc_length]; omega) (by omega) (by omega) (by omega)

lemma tm4_2_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) {W : ℕ}
    (hW : (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 4 ≤ W) :
    tm4_2.timeOf p ≤ 500 * W ∧ tm4_2.spaceOf p ≤ 150 * W := by
  have h1 := fst_cost nat2Enc nat2Enc p (l := 4 * W) (by rw [nat2Enc_length, nat2Enc_length]; omega)
  have h2 := snd_cost natEnc natEnc p.1 (l := 2 * W) (by omega)
  exact comp_cost _ _ p h1 h2 (l := 12 * W) (by rw [pairBitEnc_length, nat2Enc_length, nat2Enc_length]; omega) (by omega) (by omega) (by omega)

lemma tm4_3_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) {W : ℕ}
    (hW : (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 4 ≤ W) :
    tm4_3.timeOf p ≤ 500 * W ∧ tm4_3.spaceOf p ≤ 150 * W := by
  have h1 := snd_cost nat2Enc nat2Enc p (l := 4 * W) (by rw [nat2Enc_length, nat2Enc_length]; omega)
  have h2 := fst_cost natEnc natEnc p.2 (l := 2 * W) (by omega)
  exact comp_cost _ _ p h1 h2 (l := 12 * W) (by rw [pairBitEnc_length, nat2Enc_length, nat2Enc_length]; omega) (by omega) (by omega) (by omega)

lemma tm4_4_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) {W : ℕ}
    (hW : (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 4 ≤ W) :
    tm4_4.timeOf p ≤ 500 * W ∧ tm4_4.spaceOf p ≤ 150 * W := by
  have h1 := snd_cost nat2Enc nat2Enc p (l := 4 * W) (by rw [nat2Enc_length, nat2Enc_length]; omega)
  have h2 := snd_cost natEnc natEnc p.2 (l := 2 * W) (by omega)
  exact comp_cost _ _ p h1 h2 (l := 12 * W) (by rw [pairBitEnc_length, nat2Enc_length, nat2Enc_length]; omega) (by omega) (by omega) (by omega)

attribute [irreducible] tm4_1 tm4_2 tm4_3 tm4_4

/-- Encoding for `congAPParams` input `((J, (u, p)), (W₂, Δ₀))`. -/
abbrev apArgEnc : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) → List Bool :=
  pairBitEnc nat3Enc nat2Enc

/-- Compute `rhs := (Δ₀ + 1 + p - u % p) % p` from `((J, (u, p)), (W₂, Δ₀))`. -/
private noncomputable def tmCongRhs :
    TM2Spec apArgEnc natEnc (fun a => (a.2.2 + 1 + a.1.2.2 - a.1.2.1 % a.1.2.2) % a.1.2.2) :=
  let mU := TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) tm3_2
  let mP := TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) tm3_3
  let mD := TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mD1 := TM2Spec.comp (TM2Spec.pair mD (TM2Spec.const apArgEnc natEnc 1)) tmNatAdd
  let mD1P := TM2Spec.comp (TM2Spec.pair mD1 mP) tmNatAdd
  let mUM := TM2Spec.comp (TM2Spec.pair mU mP) tmNatMod
  let mDiff := TM2Spec.comp (TM2Spec.pair mD1P mUM) tmNatSub
  TM2Spec.comp (TM2Spec.pair mDiff mP) tmNatMod

private lemma tmCongRhs_cost (a : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) :
    let W := (natEnc a.1.1).length + (natEnc a.1.2.1).length + (natEnc a.1.2.2).length +
      (natEnc a.2.1).length + (natEnc a.2.2).length + 5
    tmCongRhs.timeOf a ≤ 5 * 10 ^ 10 * W ^ 2 ∧
    tmCongRhs.spaceOf a ≤ 10 ^ 6 * W := by
  rcases a with ⟨⟨J, u, p⟩, W₂, Δ₀⟩
  set W := (natEnc J).length + (natEnc u).length + (natEnc p).length +
    (natEnc W₂).length + (natEnc Δ₀).length + 5
  have hW1 : 5 ≤ W := by dsimp only [W]; omega
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hInL : (apArgEnc ((J, (u, p)), (W₂, Δ₀))).length ≤ 10 * W := by
    rw [apArgEnc, pairBitEnc_length, nat3Enc_length, nat2Enc_length]; dsimp only [W]; omega
  have hInL' : (pairBitEnc nat3Enc nat2Enc ((J, (u, p)), (W₂, Δ₀))).length ≤ 10 * W := hInL
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hD1L : (natEnc (Δ₀ + 1)).length ≤ W := le_trans (natEnc_length_add_le Δ₀ 1) (by dsimp only [W]; omega)
  have hD1PL : (natEnc (Δ₀ + 1 + p)).length ≤ 2 * W := le_trans (natEnc_length_add_le (Δ₀ + 1) p) (by dsimp only [W]; omega)
  have hUML : (natEnc (u % p)).length ≤ W := le_trans (natEnc_length_mod_le u p) (by dsimp only [W]; omega)
  have hDiffL : (natEnc (Δ₀ + 1 + p - u % p)).length ≤ 2 * W := le_trans (natEnc_length_sub_le _ _) hD1PL
  have hResL : (natEnc ((Δ₀ + 1 + p - u % p) % p)).length ≤ 2 * W := le_trans (natEnc_length_mod_le _ _) hDiffL
  have hF := fst_cost nat3Enc nat2Enc ((J, (u, p)), (W₂, Δ₀)) (l := 10 * W) (by rw [nat3Enc_length, nat2Enc_length]; dsimp only [W]; omega)
  have hS := snd_cost nat3Enc nat2Enc ((J, (u, p)), (W₂, Δ₀)) (l := 10 * W) (by rw [nat3Enc_length, nat2Enc_length]; dsimp only [W]; omega)
  have hU := comp_cost _ tm3_2 ((J, (u, p)), (W₂, Δ₀)) hF (tm3_2_cost (J, (u, p)) (W := W) (by dsimp only [W]; omega)) (l := 20 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hP := comp_cost _ tm3_3 ((J, (u, p)), (W₂, Δ₀)) hF (tm3_3_cost (J, (u, p)) (W := W) (by dsimp only [W]; omega)) (l := 20 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hD := comp_cost _ (TM2Spec.snd natEnc natEnc) ((J, (u, p)), (W₂, Δ₀)) hS (snd_cost natEnc natEnc (W₂, Δ₀) (l := 2 * W) (by dsimp only [W]; omega)) (l := 20 * W)
    (by rw [nat2Enc_length]; dsimp only [W]; omega) (t := 800 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hc1 := const_cost apArgEnc natEnc 1 ((J, (u, p)), (W₂, Δ₀)) (l := 12 * W) (by omega)
  have hpD1 := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hD hc1 (l := 15 * W) (by dsimp only [W]; omega) (t := 2500 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hD1 := comp_cost _ tmNatAdd ((J, (u, p)), (W₂, Δ₀)) hpD1 ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 20 * W) (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 6000 * W) (by dsimp only [W]; omega) (s := 500 * W) (by omega) (by dsimp only [W]; omega)
  have hpD1P := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hD1 hP (l := 15 * W) (by dsimp only [W]; omega) (t := 18000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hD1P := comp_cost _ tmNatAdd ((J, (u, p)), (W₂, Δ₀)) hpD1P ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 20 * W) (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 40000 * W) (by dsimp only [W]; omega) (s := 800 * W) (by omega) (by dsimp only [W]; omega)
  have hpUM := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hU hP (l := 15 * W) (by dsimp only [W]; omega) (t := 9000 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hmUM_t : tmNatMod.timeOf (u, p) ≤ 6 * 10 ^ 8 * W ^ 2 := by
    have := tmNatMod_timeOf_le (u, p); dsimp only at this
    have hsq : ((natEnc u).length + (natEnc p).length + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [this, hsq, hW_W2, hW1]
  have hmUM_s : tmNatMod.spaceOf (u, p) ≤ 50000 * W := by have := tmNatMod_spaceOf_le (u, p); dsimp only [W] at this ⊢; omega
  have hUM2 := comp_cost _ tmNatMod ((J, (u, p)), (W₂, Δ₀)) hpUM ⟨hmUM_t, hmUM_s⟩ (l := 20 * W)
    (by rw [nat2Enc_length]; dsimp only [W]; omega) (t := 13 * 10 ^ 8 * W ^ 2) (by nlinarith only [hW_W2]) (s := 10 ^ 5 * W) (by omega) (by omega)
  have hpDiff2 := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hD1P hUM2 (l := 20 * W) (by dsimp only; omega) (t := 27 * 10 ^ 8 * W ^ 2) (by nlinarith only [hW_W2]) (s := 15 * 10 ^ 4 * W) (by omega) (by omega)
  have hDiff2 := comp_cost _ tmNatSub ((J, (u, p)), (W₂, Δ₀)) hpDiff2 ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
    (l := 20 * W) (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 55 * 10 ^ 8 * W ^ 2) (by dsimp only at *; nlinarith only [hW_W2, hD1PL, hUML, hW1]) (s := 2 * 10 ^ 5 * W) (by omega) (by dsimp only at *; omega)
  have hpFin := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hDiff2 hP (l := 20 * W) (by dsimp only [W]; omega) (t := 12 * 10 ^ 9 * W ^ 2) (by nlinarith only [hW_W2]) (s := 3 * 10 ^ 5 * W) (by omega) (by omega)
  have hm2_t : tmNatMod.timeOf (Δ₀ + 1 + p - u % p, p) ≤ 3 * 10 ^ 9 * W ^ 2 := by
    have := tmNatMod_timeOf_le (Δ₀ + 1 + p - u % p, p); dsimp only at this
    have hsq : ((natEnc (Δ₀ + 1 + p - u % p)).length + (natEnc p).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [this, hsq, hW_W2, hW1]
  have hm2_s : tmNatMod.spaceOf (Δ₀ + 1 + p - u % p, p) ≤ 10 ^ 5 * W := by have := tmNatMod_spaceOf_le (Δ₀ + 1 + p - u % p, p); dsimp only [W] at this ⊢; omega
  dsimp only [tmCongRhs]
  exact comp_cost _ tmNatMod ((J, (u, p)), (W₂, Δ₀)) hpFin ⟨hm2_t, hm2_s⟩ (l := 25 * W)
    (by rw [nat2Enc_length]; dsimp only [W]; omega) (by nlinarith only [hW_W2]) (by omega) (by omega)

attribute [irreducible] tmCongRhs

private noncomputable def tmCongJStartRaw (M : MulSpec) :=
  let eb := pairBitEnc nat3Enc natEnc
  let mP := TM2Spec.comp (TM2Spec.fst nat3Enc natEnc) tm3_2
  let mW₂ := TM2Spec.comp (TM2Spec.fst nat3Enc natEnc) tm3_3
  let mRhs := TM2Spec.snd nat3Enc natEnc
  let mWmod := TM2Spec.comp (TM2Spec.pair mW₂ mP) tmNatMod
  let mP2 := TM2Spec.comp (TM2Spec.pair mP (TM2Spec.const eb natEnc 2)) tmNatSub
  let mInv := TM2Spec.comp (TM2Spec.pair mWmod (TM2Spec.pair mP2 mP)) (tmNatPowMod M)
  let mJ0 := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mRhs mInv) (tmNatMul M)) mP) tmNatMod
  TM2Spec.cond (TM2Spec.comp mJ0 tmNatIsZeroLocal) mP mJ0

/-- Compute `jStart` from `((J, (p, W₂)), rhs)`. -/
private noncomputable def tmCongJStart (M : MulSpec) :
    TM2Spec (pairBitEnc nat3Enc natEnc) natEnc (fun b =>
      let p := b.1.2.1; let W₂ := b.1.2.2; let rhs := b.2
      let inv := natPowMod (W₂ % p) (p - 2) p
      let j0 := (rhs * inv) % p
      if j0 = 0 then p else j0) :=
  (tmCongJStartRaw M).weaken
    (fun b => by dsimp only [tmCongJStartRaw]; by_cases h : (b.2 * natPowMod (b.1.2.2 % b.1.2.1) (b.1.2.1 - 2) b.1.2.1) % b.1.2.1 = 0 <;> simp [h])
    (tmCongJStartRaw M).timeOf (tmCongJStartRaw M).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCongJStart_cost (M : MulSpec) (b : (ℕ × (ℕ × ℕ)) × ℕ) :
    let W := (natEnc b.1.1).length + (natEnc b.1.2.1).length + (natEnc b.1.2.2).length +
      (natEnc b.2).length + 5
    (tmCongJStart M).timeOf b ≤ 5 * 10 ^ 17 * W * (mulTimeBound M (2 * W) + W ^ 2) ∧
    (tmCongJStart M).spaceOf b ≤ 20 * mulSpace M (2 * W) + 5 * 10 ^ 6 * W := by
  rcases b with ⟨⟨J, p, W₂⟩, rhs⟩
  set W := (natEnc J).length + (natEnc p).length + (natEnc W₂).length + (natEnc rhs).length + 5
  set M0 := mulTimeBound M (2 * W)
  set MS := mulSpace M (2 * W)
  set U := W * (M0 + W ^ 2)
  have hW1 : 5 ≤ W := by dsimp only [W]; omega
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hW2_U : W ^ 2 ≤ U := le_trans (by nlinarith only [hW1]) (Nat.mul_le_mul_left W (show W ≤ M0 + W ^ 2 by nlinarith only [hW_W2]))
  have hW3_U : W ^ 3 ≤ U := by
    have : W ^ 3 = W * W ^ 2 := by ring
    rw [this]; exact Nat.mul_le_mul_left W (Nat.le_add_left _ _)
  have hM0_U : M0 ≤ U := le_trans (Nat.le_add_right M0 (W ^ 2)) (Nat.le_mul_of_pos_left _ (by omega))
  have hInL : (pairBitEnc nat3Enc natEnc ((J, (p, W₂)), rhs)).length ≤ 10 * W := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only [W]; omega
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  set wmod := W₂ % p
  set p2 := p - 2
  set inv := natPowMod wmod p2 p
  set j0 := (rhs * inv) % p
  have hwmodL : (natEnc wmod).length ≤ W := le_trans (natEnc_length_mod_le W₂ p) (by dsimp only [W]; omega)
  have hp2L : (natEnc p2).length ≤ (natEnc p).length := natEnc_length_sub_le p 2
  have hinvL : (natEnc inv).length ≤ W := by
    have hle : inv ≤ p := by
      dsimp only [inv]; unfold natPowMod; split_ifs with hp0
      · exact Nat.zero_le _
      · exact le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0))
    exact le_trans (natEnc_length_mono hle) (by dsimp only [W]; omega)
  have hprodL : (natEnc (rhs * inv)).length ≤ 2 * W := le_trans (natEnc_length_mul_le rhs inv) (by dsimp only [W]; omega)
  have hj0L : (natEnc j0).length ≤ 2 * W := le_trans (natEnc_length_mod_le _ _) hprodL
  have hF := fst_cost nat3Enc natEnc ((J, (p, W₂)), rhs) (l := 10 * W) (by rw [nat3Enc_length]; dsimp only [W]; omega)
  have hRhs := snd_cost nat3Enc natEnc ((J, (p, W₂)), rhs) (l := 10 * W) (by rw [nat3Enc_length]; dsimp only [W]; omega)
  have hP := comp_cost _ tm3_2 ((J, (p, W₂)), rhs) hF (tm3_2_cost (J, (p, W₂)) (W := W) (by dsimp only [W]; omega)) (l := 20 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hW₂ := comp_cost _ tm3_3 ((J, (p, W₂)), rhs) hF (tm3_3_cost (J, (p, W₂)) (W := W) (by dsimp only [W]; omega)) (l := 20 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hpWmod := pair_cost _ _ ((J, (p, W₂)), rhs) hW₂ hP (l := 15 * W) (by dsimp only [W]; omega) (t := 9000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hmW_t : tmNatMod.timeOf (W₂, p) ≤ 6 * 10 ^ 8 * W ^ 2 := by
    have := tmNatMod_timeOf_le (W₂, p); dsimp only at this
    have hsq : ((natEnc W₂).length + (natEnc p).length + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [this, hsq, hW_W2, hW1]
  have hmW_s : tmNatMod.spaceOf (W₂, p) ≤ 50000 * W := by have := tmNatMod_spaceOf_le (W₂, p); dsimp only [W] at this ⊢; omega
  have hWmod := comp_cost _ tmNatMod ((J, (p, W₂)), rhs) hpWmod ⟨hmW_t, hmW_s⟩ (l := 20 * W)
    (by simp only [pairBitEnc_length]; dsimp only [wmod, W] at *; omega)
    (t := 2 * 10 ^ 9 * W ^ 2) (by nlinarith only [hW_W2]) (s := 10 ^ 5 * W) (by omega) (by omega)
  have hc2 := const_cost (pairBitEnc nat3Enc natEnc) natEnc 2 ((J, (p, W₂)), rhs) (l := 12 * W) (by omega)
  have hpP2 := pair_cost _ _ ((J, (p, W₂)), rhs) hP hc2 (l := 15 * W) (by dsimp only [W]; omega) (t := 5000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hP2 := comp_cost _ tmNatSub ((J, (p, W₂)), rhs) hpP2 ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
    (l := 20 * W) (by simp only [pairBitEnc_length]; dsimp only [p2, W] at *; omega)
    (t := 12000 * W) (by dsimp only [W]; omega) (s := 800 * W) (by omega) (by dsimp only [W]; omega)
  have hpP2P := pair_cost _ _ ((J, (p, W₂)), rhs) hP2 hP (l := 15 * W) (by dsimp only [p2, W] at *; omega) (t := 35000 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hpInv := pair_cost _ _ ((J, (p, W₂)), rhs) hWmod hpP2P (l := 20 * W)
    (by simp only [pairBitEnc_length]; dsimp only [wmod, p2, W] at *; omega)
    (t := 5 * 10 ^ 9 * W ^ 2) (by nlinarith only [hW_W2]) (s := 2 * 10 ^ 5 * W) (by omega) (by omega)
  have hpow_t : (tmNatPowMod M).timeOf (wmod, (p2, p)) ≤ 10 ^ 15 * U := by
    have ht := tmNatPowMod_timeOf_le M (wmod, (p2, p)); dsimp only at ht
    have hpW : (natEnc p).length + 1 ≤ W := by dsimp only [W]; omega
    have hm1 : mulTimeBound M (2 * (natEnc p).length) ≤ M0 := mulTimeBound_mono M (by dsimp only [W]; omega)
    have hterm1 : ((natEnc p2).length + 1) * mulTimeBound M (2 * (natEnc p).length) ≤ W * M0 :=
      Nat.mul_le_mul (by omega) hm1
    have hterm2 : ((natEnc p2).length + 1) * ((natEnc p).length + (natEnc p2).length + 1) ^ 2 ≤ 4 * W ^ 3 := by
      have hsq : ((natEnc p).length + (natEnc p2).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hmul := Nat.mul_le_mul (show (natEnc p2).length + 1 ≤ W by omega) hsq
      have : W * (2 * W) ^ 2 = 4 * W ^ 3 := by ring
      omega
    have hterm3 : ((natEnc wmod).length + (natEnc p2).length + (natEnc p).length + 1) ^ 2 ≤ 9 * W ^ 2 := by
      have := Nat.pow_le_pow_left (show (natEnc wmod).length + (natEnc p2).length + (natEnc p).length + 1 ≤ 3 * W by omega) 2
      nlinarith only [this]
    have hWM0 : W * M0 ≤ U := Nat.mul_le_mul_left W (Nat.le_add_right _ _)
    have hp2W : (natEnc p2).length + 1 ≤ W := by omega
    nlinarith only [ht, hterm1, hterm2, hterm3, hWM0, hp2W, hW3_U, hW2_U, hW_U, hW1]
  have hpow_s : (tmNatPowMod M).spaceOf (wmod, (p2, p)) ≤ 2 * MS + 15 * 10 ^ 5 * W := by
    have hs := tmNatPowMod_spaceOf_le M (wmod, (p2, p)); dsimp only at hs
    have hpW : (natEnc p).length ≤ W := by dsimp only [W]; omega
    have hms : mulTimeBound M (2 * (natEnc p).length) * maxPushCount M.tm ≤ MS := mulTimeBound_mul_maxPushCount_le M (by omega)
    linarith [hs, hms, hwmodL, hp2L, hpW, hW1]
  have hInv := comp_cost _ (tmNatPowMod M) ((J, (p, W₂)), rhs) hpInv ⟨hpow_t, hpow_s⟩ (l := 25 * W)
    (by simp only [pairBitEnc_length]; dsimp only [wmod, p2, inv, W] at *; omega) (t := 3 * 10 ^ 15 * U) (by nlinarith only [hW2_U, hW_U])
    (s := 4 * MS + 2 * 10 ^ 6 * W) (by omega) (by omega)
  have hpProd := pair_cost _ _ ((J, (p, W₂)), rhs) hRhs hInv (l := 15 * W) (by dsimp only [wmod, p2, inv, W] at *; omega)
    (t := 7 * 10 ^ 15 * U) (by nlinarith only [hW_U]) (s := 5 * MS + 22 * 10 ^ 5 * W) (by omega) (by omega)
  have hmMul_t : (tmNatMul M).timeOf (rhs, inv) ≤ 2 * M0 + 100 * W := by
    have := tmNatMul_timeOf_le M (rhs, inv); dsimp only at this
    have := le_mulTimeBound M (n := (natEnc rhs).length + (natEnc inv).length) (k := 2 * W) (by dsimp only [W]; omega)
    omega
  have hmMul_s : (tmNatMul M).spaceOf (rhs, inv) ≤ MS + 60 * W := by
    have h1 := tmNatMul_spaceOf_le M (rhs, inv); dsimp only at h1
    have h2 : M.time ((natEnc rhs).length + (natEnc inv).length) * maxPushCount M.tm ≤ MS :=
      le_mulSpace M (n := (natEnc rhs).length + (natEnc inv).length) (k := 2 * W) (by dsimp only [W]; omega)
    have h3 : (natEnc rhs).length ≤ W := by dsimp only [W]; omega
    linarith [h1, h2, h3, hinvL, hW1]
  have hProd := comp_cost _ (tmNatMul M) ((J, (p, W₂)), rhs) hpProd ⟨hmMul_t, hmMul_s⟩ (l := 20 * W)
    (by simp only [pairBitEnc_length]; dsimp only [wmod, p2, inv, W] at *; omega) (t := 15 * 10 ^ 15 * U) (by nlinarith only [hM0_U, hW_U])
    (s := 6 * MS + 24 * 10 ^ 5 * W) (by omega) (by omega)
  have hpJ0 := pair_cost _ _ ((J, (p, W₂)), rhs) hProd hP (l := 20 * W) (by dsimp only [wmod, p2, inv, W] at *; omega)
    (t := 31 * 10 ^ 15 * U) (by nlinarith only [hW_U]) (s := 7 * MS + 26 * 10 ^ 5 * W) (by omega) (by omega)
  have hmod_t : tmNatMod.timeOf (rhs * inv, p) ≤ 3 * 10 ^ 9 * W ^ 2 := by
    have := tmNatMod_timeOf_le (rhs * inv, p); dsimp only at this
    have hsq : ((natEnc (rhs * inv)).length + (natEnc p).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [this, hsq, hW_W2, hW1]
  have hmod_s : tmNatMod.spaceOf (rhs * inv, p) ≤ 10 ^ 5 * W := by have := tmNatMod_spaceOf_le (rhs * inv, p); dsimp only [W] at this ⊢; omega
  have hJ0 := comp_cost _ tmNatMod ((J, (p, W₂)), rhs) hpJ0 ⟨hmod_t, hmod_s⟩ (l := 25 * W)
    (by simp only [pairBitEnc_length]; dsimp only [wmod, p2, inv, j0, W] at *; omega) (t := 65 * 10 ^ 15 * U) (by nlinarith only [hW2_U, hW_U])
    (s := 10 * MS + 3 * 10 ^ 6 * W) (by omega) (by omega)
  have hTest := comp_cost _ tmNatIsZeroLocal ((J, (p, W₂)), rhs) hJ0 (tmNatIsZeroLocal_cost j0)
    (l := 20 * W) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [wmod, p2, inv, j0, W] at *; omega) (t := 14 * 10 ^ 16 * U) (by nlinarith only [hW_U, hj0L, hW1])
    (s := 12 * MS + 32 * 10 ^ 5 * W) (by omega) (by omega)
  dsimp only [tmCongJStart, tmCongJStartRaw, TM2Spec.weaken]
  have hmul : 5 * 10 ^ 17 * W * (M0 + W ^ 2) = 5 * 10 ^ 17 * U := by dsimp only [U]; ring
  rw [hmul]
  exact cond_cost_both _ _ _ ((J, (p, W₂)), rhs) hTest hP hJ0
    (l := 20 * W) (by split_ifs <;> dsimp only [wmod, p2, inv, j0, W] at * <;> omega)
    (by nlinarith only [hW_U]) (by nlinarith only [hW_U]) (by omega) (by omega) (by omega)

attribute [irreducible] tmCongJStart

private noncomputable def tmCongFromJStartRaw :=
  let mLe := TM2Spec.comp (TM2Spec.pair tm3_3 tm3_1) tmNatLe
  let mSub := TM2Spec.comp (TM2Spec.pair tm3_1 tm3_3) tmNatSub
  let mDiv := TM2Spec.comp (TM2Spec.pair mSub tm3_2) tmNatDiv
  let mCnt := TM2Spec.comp (TM2Spec.pair mDiv (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd
  let mYes := TM2Spec.pair tm3_3 (TM2Spec.pair tm3_2 mCnt)
  let mNo := TM2Spec.const nat3Enc nat3Enc (0, (0, 0))
  TM2Spec.cond mLe mYes mNo

/-- From `(J, (p, jStart))`, produce `if jStart ≤ J then (jStart, (p, (J - jStart) / p + 1)) else (0, (0, 0))`. -/
private noncomputable def tmCongFromJStart :
    TM2Spec nat3Enc nat3Enc (fun c =>
      if c.2.2 ≤ c.1 then (c.2.2, (c.2.1, (c.1 - c.2.2) / c.2.1 + 1)) else (0, (0, 0))) :=
  tmCongFromJStartRaw.weaken (fun c => by dsimp only [tmCongFromJStartRaw]; by_cases h : c.2.2 ≤ c.1 <;> simp [h])
    tmCongFromJStartRaw.timeOf tmCongFromJStartRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCongFromJStart_cost (c : ℕ × (ℕ × ℕ)) :
    let W := (natEnc c.1).length + (natEnc c.2.1).length + (natEnc c.2.2).length + 3
    tmCongFromJStart.timeOf c ≤ 2 * 10 ^ 11 * W ^ 2 ∧
    tmCongFromJStart.spaceOf c ≤ 5 * 10 ^ 5 * W := by
  rcases c with ⟨J, p, jS⟩
  set W := (natEnc J).length + (natEnc p).length + (natEnc jS).length + 3
  have hW1 : 3 ≤ W := by dsimp only [W]; omega
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hInL : (nat3Enc (J, (p, jS))).length ≤ 5 * W := by rw [nat3Enc_length]; dsimp only [W]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hsubL : (natEnc (J - jS)).length ≤ W := le_trans (natEnc_length_sub_le J jS) (by dsimp only [W]; omega)
  have hdivL : (natEnc ((J - jS) / p)).length ≤ W := le_trans (natEnc_length_div_le _ _) hsubL
  have hcntL : (natEnc ((J - jS) / p + 1)).length ≤ W + 1 := le_trans (natEnc_length_add_le _ 1) (by omega)
  have hJ := tm3_1_cost (J, (p, jS)) (W := W) (by dsimp only [W]; omega)
  have hP := tm3_2_cost (J, (p, jS)) (W := W) (by dsimp only [W]; omega)
  have hJS := tm3_3_cost (J, (p, jS)) (W := W) (by dsimp only [W]; omega)
  have hpLe := pair_cost _ _ (J, (p, jS)) hJS hJ (l := 10 * W) (by dsimp only [W]; omega) (t := 1500 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hLe := comp_cost _ tmNatLe (J, (p, jS)) hpLe ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
    (l := 10 * W) (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [W]; omega)
    (t := 5000 * W) (by dsimp only [W]; omega) (s := 500 * W) (by omega) (by dsimp only [W]; omega)
  have hpSub := pair_cost _ _ (J, (p, jS)) hJ hJS (l := 10 * W) (by dsimp only [W]; omega) (t := 1500 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hSub := comp_cost _ tmNatSub (J, (p, jS)) hpSub ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
    (l := 10 * W) (by simp only [pairBitEnc_length]; dsimp only [W]; omega) (t := 5000 * W) (by dsimp only [W]; omega) (s := 500 * W) (by omega) (by dsimp only [W]; omega)
  have hpDiv := pair_cost _ _ (J, (p, jS)) hSub hP (l := 10 * W) (by dsimp only [W]; omega) (t := 15000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hdt : tmNatDiv.timeOf (J - jS, p) ≤ 15 * 10 ^ 8 * W ^ 2 := by
    have := tmNatDiv_timeOf_le (J - jS, p); dsimp only at this
    have hsq : ((natEnc (J - jS)).length + (natEnc p).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [this, hsq, hW_W2, hW1]
  have hds : tmNatDiv.spaceOf (J - jS, p) ≤ 80000 * W := by have := tmNatDiv_spaceOf_le (J - jS, p); dsimp only [W] at this ⊢; omega
  have hDiv := comp_cost _ tmNatDiv (J, (p, jS)) hpDiv ⟨hdt, hds⟩ (l := 15 * W) (by simp only [nat3Enc_length, nat2Enc_length]; dsimp only [W]; omega)
    (t := 35 * 10 ^ 8 * W ^ 2) (by nlinarith only [hW_W2]) (s := 12 * 10 ^ 4 * W) (by omega) (by omega)
  have hc1 := const_cost nat3Enc natEnc 1 (J, (p, jS)) (l := 8 * W) (by omega)
  have hpCnt := pair_cost _ _ (J, (p, jS)) hDiv hc1 (l := 10 * W) (by dsimp only; omega) (t := 72 * 10 ^ 8 * W ^ 2) (by nlinarith only [hW_W2]) (s := 15 * 10 ^ 4 * W) (by omega) (by omega)
  have hCnt := comp_cost _ tmNatAdd (J, (p, jS)) hpCnt ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 15 * W) (by simp only [pairBitEnc_length]; dsimp only [W]; omega) (t := 15 * 10 ^ 9 * W ^ 2) (by dsimp only at *; nlinarith only [hW_W2, hdivL, h1L, hW1]) (s := 18 * 10 ^ 4 * W) (by omega) (by dsimp only at *; omega)
  have hpPC := pair_cost _ _ (J, (p, jS)) hP hCnt (l := 15 * W) (by dsimp only [W]; omega) (t := 31 * 10 ^ 9 * W ^ 2) (by nlinarith only [hW_W2]) (s := 22 * 10 ^ 4 * W) (by omega) (by omega)
  have hYes := pair_cost _ _ (J, (p, jS)) hJS hpPC (l := 20 * W) (by simp only [nat2Enc_length]; dsimp only [W]; omega) (t := 63 * 10 ^ 9 * W ^ 2) (by nlinarith only [hW_W2]) (s := 3 * 10 ^ 5 * W) (by omega) (by omega)
  have hNo := const_cost nat3Enc nat3Enc (0, (0, 0)) (J, (p, jS)) (l := 10 * W) (by simp only [nat3Enc_length, h0L]; dsimp only [W]; omega)
  dsimp only [tmCongFromJStart, tmCongFromJStartRaw, TM2Spec.weaken]
  exact cond_cost_both _ _ _ (J, (p, jS)) hLe hYes hNo
    (l := 20 * W)
    (by split_ifs
        · simp only [nat3Enc_length]; dsimp only [W]; omega
        · simp only [nat3Enc_length, h0L]; dsimp only [W]; omega)
    (by nlinarith only [hW_W2]) (by nlinarith only [hW_W2]) (by omega) (by omega) (by omega)

attribute [irreducible] tmCongFromJStart

private noncomputable def tmCongAPParamsRaw (M : MulSpec) :=
  let mJ := TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) tm3_1
  let mP := TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) tm3_3
  let mW₂ := TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mPle1 := TM2Spec.comp (TM2Spec.pair mP (TM2Spec.const apArgEnc natEnc 1)) tmNatLe
  let mWdiv := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mW₂ mP) tmNatMod) tmNatIsZeroLocal
  let mRhs0 := TM2Spec.comp tmCongRhs tmNatIsZeroLocal
  let mZero := TM2Spec.const apArgEnc nat3Enc (0, (0, 0))
  let mDivYes := TM2Spec.pair (TM2Spec.const apArgEnc natEnc 1) (TM2Spec.pair (TM2Spec.const apArgEnc natEnc 1) mJ)
  let mDivBranch := TM2Spec.cond mRhs0 mDivYes mZero
  let mNonDivArg := TM2Spec.pair (TM2Spec.pair mJ (TM2Spec.pair mP mW₂)) tmCongRhs
  let mJStart := TM2Spec.comp mNonDivArg (tmCongJStart M)
  let mNonDivBranch := TM2Spec.comp (TM2Spec.pair mJ (TM2Spec.pair mP mJStart)) tmCongFromJStart
  TM2Spec.cond mPle1 mZero (TM2Spec.cond mWdiv mDivBranch mNonDivBranch)

/-- Full `congAPParams` machine on `FinTM2`: `((J, (u, p)), (W₂, Δ₀)) ↦ congAPParams J u p W₂ Δ₀`. -/
noncomputable def tmCongAPParams (M : MulSpec) :
    TM2Spec apArgEnc nat3Enc (fun a => congAPParams a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2) :=
  (tmCongAPParamsRaw M).weaken
    (fun a => by
      unfold congAPParams; dsimp only [tmCongAPParamsRaw]
      by_cases hp1 : a.1.2.2 ≤ 1
      · simp [hp1]
      · simp only [hp1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hW : a.2.1 % a.1.2.2 = 0
        · simp only [hW, decide_true, ↓reduceIte]
          by_cases hr : (a.2.2 + 1 + a.1.2.2 - a.1.2.1 % a.1.2.2) % a.1.2.2 = 0 <;> simp [hr]
        · simp [hW])
    (tmCongAPParamsRaw M).timeOf (tmCongAPParamsRaw M).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmCongAPParams_cost (M : MulSpec) (a : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) :
    let W := (natEnc a.1.1).length + (natEnc a.1.2.1).length + (natEnc a.1.2.2).length +
      (natEnc a.2.1).length + (natEnc a.2.2).length + 5
    (tmCongAPParams M).timeOf a ≤ 10 ^ 21 * W * (mulTimeBound M (4 * W) + W ^ 2) ∧
    (tmCongAPParams M).spaceOf a ≤ 100 * mulSpace M (4 * W) + 5 * 10 ^ 7 * W := by
  rcases a with ⟨⟨J, u, p⟩, W₂, Δ₀⟩
  set W := (natEnc J).length + (natEnc u).length + (natEnc p).length +
    (natEnc W₂).length + (natEnc Δ₀).length + 5
  set M0 := mulTimeBound M (4 * W)
  set MS := mulSpace M (4 * W)
  set U := W * (M0 + W ^ 2)
  have hW1 : 5 ≤ W := by dsimp only [W]; omega
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hW2_U : W ^ 2 ≤ U := le_trans (by nlinarith only [hW1]) (Nat.mul_le_mul_left W (show W ≤ M0 + W ^ 2 by nlinarith only [hW_W2]))
  have hInL : (apArgEnc ((J, (u, p)), (W₂, Δ₀))).length ≤ 10 * W := by
    rw [apArgEnc, pairBitEnc_length, nat3Enc_length, nat2Enc_length]; dsimp only [W]; omega
  have hInL' : (pairBitEnc nat3Enc nat2Enc ((J, (u, p)), (W₂, Δ₀))).length ≤ 10 * W := hInL
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  set rhs := (Δ₀ + 1 + p - u % p) % p
  have hrhsL : (natEnc rhs).length ≤ W := by
    by_cases hp0 : p = 0
    · have hle : rhs ≤ Δ₀ + 1 := by simp [rhs, hp0]
      exact le_trans (natEnc_length_mono hle) (le_trans (natEnc_length_add_le Δ₀ 1) (by dsimp only [W]; omega))
    · exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)))) (by dsimp only [W]; omega)
  set jStart := if (rhs * natPowMod (W₂ % p) (p - 2) p) % p = 0 then p else (rhs * natPowMod (W₂ % p) (p - 2) p) % p
  have hjStartL : (natEnc jStart).length ≤ 3 * W := by
    have hinvL : (natEnc (natPowMod (W₂ % p) (p - 2) p)).length ≤ W := by
      have hle : natPowMod (W₂ % p) (p - 2) p ≤ p := by
        unfold natPowMod; split_ifs with hp0
        · exact Nat.zero_le _
        · exact le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0))
      exact le_trans (natEnc_length_mono hle) (by dsimp only [W]; omega)
    have hmodL : (natEnc ((rhs * natPowMod (W₂ % p) (p - 2) p) % p)).length ≤ 3 * W :=
      le_trans (natEnc_length_mod_le _ _) (le_trans (natEnc_length_mul_le _ _) (by omega))
    dsimp only [jStart]; split_ifs <;> dsimp only [W] at * <;> omega
  have hndOutL : (nat3Enc (if jStart ≤ J then (jStart, (p, (J - jStart) / p + 1)) else (0, (0, 0)))).length ≤ 15 * W := by
    split_ifs
    · rw [nat3Enc_length]; dsimp only
      have hcntL : (natEnc ((J - jStart) / p + 1)).length ≤ W + 1 :=
        le_trans (natEnc_length_add_le _ 1) (by have := natEnc_length_div_le (J - jStart) p; have := natEnc_length_sub_le J jStart; dsimp only [W]; omega)
      dsimp only [W] at hjStartL hcntL ⊢; omega
    · rw [nat3Enc_length]; dsimp only; rw [h0L]; omega
  have hF := fst_cost nat3Enc nat2Enc ((J, (u, p)), (W₂, Δ₀)) (l := 10 * W) (by rw [nat3Enc_length, nat2Enc_length]; dsimp only [W]; omega)
  have hS := snd_cost nat3Enc nat2Enc ((J, (u, p)), (W₂, Δ₀)) (l := 10 * W) (by rw [nat3Enc_length, nat2Enc_length]; dsimp only [W]; omega)
  have hJ := comp_cost _ tm3_1 ((J, (u, p)), (W₂, Δ₀)) hF (tm3_1_cost (J, (u, p)) (W := W) (by dsimp only [W]; omega)) (l := 20 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 1000 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hP := comp_cost _ tm3_3 ((J, (u, p)), (W₂, Δ₀)) hF (tm3_3_cost (J, (u, p)) (W := W) (by dsimp only [W]; omega)) (l := 20 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hW₂ := comp_cost _ (TM2Spec.fst natEnc natEnc) ((J, (u, p)), (W₂, Δ₀)) hS (fst_cost natEnc natEnc (W₂, Δ₀) (l := 2 * W) (by dsimp only [W]; omega)) (l := 20 * W)
    (by rw [nat2Enc_length]; dsimp only [W]; omega) (t := 1000 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hc1 := const_cost apArgEnc natEnc 1 ((J, (u, p)), (W₂, Δ₀)) (l := 12 * W) (by omega)
  have hZero := const_cost apArgEnc nat3Enc (0, (0, 0)) ((J, (u, p)), (W₂, Δ₀)) (l := 12 * W) (by rw [nat3Enc_length]; dsimp only; rw [h0L]; omega)
  have hpPle1 := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hP hc1 (l := 15 * W) (by dsimp only [W]; omega) (t := 5000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hPle1 := comp_cost _ tmNatLe ((J, (u, p)), (W₂, Δ₀)) hpPle1 ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
    (l := 15 * W) (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [W]; omega)
    (t := 12000 * W) (by dsimp only [W]; omega) (s := 700 * W) (by omega) (by dsimp only [W]; omega)
  have hpWmod := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hW₂ hP (l := 15 * W) (by dsimp only [W]; omega) (t := 7000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hmW_t : tmNatMod.timeOf (W₂, p) ≤ 6 * 10 ^ 8 * W ^ 2 := by
    have := tmNatMod_timeOf_le (W₂, p); dsimp only at this
    have hsq : ((natEnc W₂).length + (natEnc p).length + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [this, hsq, hW_W2, hW1]
  have hmW_s : tmNatMod.spaceOf (W₂, p) ≤ 50000 * W := by have := tmNatMod_spaceOf_le (W₂, p); dsimp only [W] at this ⊢; omega
  have hwmodL : (natEnc (W₂ % p)).length ≤ W := le_trans (natEnc_length_mod_le W₂ p) (by dsimp only [W]; omega)
  have hWmod := comp_cost _ tmNatMod ((J, (u, p)), (W₂, Δ₀)) hpWmod ⟨hmW_t, hmW_s⟩ (l := 20 * W)
    (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 15 * 10 ^ 8 * W ^ 2) (by nlinarith only [hW_W2]) (s := 10 ^ 5 * W) (by omega) (by omega)
  have hWdiv := comp_cost _ tmNatIsZeroLocal ((J, (u, p)), (W₂, Δ₀)) hWmod (tmNatIsZeroLocal_cost _)
    (l := 20 * W) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [W]; omega)
    (t := 4 * 10 ^ 9 * W ^ 2) (by nlinarith only [hW_W2, hwmodL, hW1]) (s := 15 * 10 ^ 4 * W) (by omega) (by dsimp only at *; omega)
  have hRhs : tmCongRhs.timeOf ((J, (u, p)), (W₂, Δ₀)) ≤ 5 * 10 ^ 10 * W ^ 2 ∧
      tmCongRhs.spaceOf ((J, (u, p)), (W₂, Δ₀)) ≤ 10 ^ 6 * W := tmCongRhs_cost ((J, (u, p)), (W₂, Δ₀))
  have hRhs0 := comp_cost tmCongRhs tmNatIsZeroLocal ((J, (u, p)), (W₂, Δ₀)) hRhs (tmNatIsZeroLocal_cost rhs)
    (l := 20 * W) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [rhs, W] at *; omega)
    (t := 2 * 10 ^ 11 * W ^ 2) (by dsimp only [rhs] at *; nlinarith only [hW_W2, hrhsL, hW1]) (s := 2 * 10 ^ 6 * W) (by omega) (by dsimp only [rhs] at *; omega)
  have hdy1 := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hc1 hJ (l := 15 * W) (by dsimp only [W]; omega) (t := 3000 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hDivYes := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hc1 hdy1 (l := 20 * W)
    (by simp only [nat2Enc_length]; dsimp only [W]; omega) (t := 8000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hDivBranch := cond_cost_both _ _ _ ((J, (u, p)), (W₂, Δ₀)) hRhs0 hDivYes hZero
    (l := 20 * W) (by split_ifs <;> (simp only [nat3Enc_length, h1L, h0L]; dsimp only [W]; omega))
    (t := 5 * 10 ^ 11 * W ^ 2) (by nlinarith only [hW_W2]) (by nlinarith only [hW_W2])
    (s := 3 * 10 ^ 6 * W) (by omega) (by omega) (by omega)
  have hpw := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hP hW₂ (l := 15 * W) (by dsimp only [W]; omega) (t := 7000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hjpw := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hJ hpw (l := 20 * W)
    (by simp only [nat2Enc_length]; dsimp only [W]; omega) (t := 17000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hNDArg := pair_cost _ tmCongRhs ((J, (u, p)), (W₂, Δ₀)) hjpw hRhs (l := 25 * W)
    (by simp only [nat3Enc_length]; dsimp only [rhs, W] at *; omega)
    (t := 2 * 10 ^ 11 * W ^ 2) (by nlinarith only [hW_W2]) (s := 2 * 10 ^ 6 * W) (by omega) (by omega)
  have hjs_inner := tmCongJStart_cost M ((J, (p, W₂)), rhs)
  set Wb := (natEnc J).length + (natEnc p).length + (natEnc W₂).length + (natEnc rhs).length + 5
  have hWb_le : Wb ≤ 2 * W := by dsimp only [Wb, W]; omega
  have hjs_le : (tmCongJStart M).timeOf ((J, (p, W₂)), rhs) ≤ 4 * 10 ^ 18 * U ∧
      (tmCongJStart M).spaceOf ((J, (p, W₂)), rhs) ≤ 20 * MS + 10 ^ 7 * W := by
    have hm : mulTimeBound M (2 * Wb) ≤ M0 := mulTimeBound_mono M (by omega)
    have hms : mulSpace M (2 * Wb) ≤ MS := mulSpace_mono M (by omega)
    have hsq : Wb ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left hWb_le 2
    have hmul : Wb * (mulTimeBound M (2 * Wb) + Wb ^ 2) ≤ (2 * W) * (M0 + (2 * W) ^ 2) := Nat.mul_le_mul hWb_le (by omega)
    have hmul2 : (2 * W) * (M0 + (2 * W) ^ 2) ≤ 8 * U := by dsimp only [U]; nlinarith only [hW1]
    refine ⟨?_, by have := hjs_inner.2; linarith⟩
    calc (tmCongJStart M).timeOf ((J, (p, W₂)), rhs)
        ≤ 5 * 10 ^ 17 * Wb * (mulTimeBound M (2 * Wb) + Wb ^ 2) := hjs_inner.1
      _ = 5 * 10 ^ 17 * (Wb * (mulTimeBound M (2 * Wb) + Wb ^ 2)) := by ring
      _ ≤ 5 * 10 ^ 17 * (8 * U) := Nat.mul_le_mul_left _ (le_trans hmul hmul2)
      _ = 4 * 10 ^ 18 * U := by ring
  have hJStart := comp_cost _ (tmCongJStart M) ((J, (u, p)), (W₂, Δ₀)) hNDArg hjs_le (l := 30 * W)
    (by simp only [pairBitEnc_length]; dsimp only [rhs, jStart, W] at *; omega)
    (t := 9 * 10 ^ 18 * U) (by nlinarith only [hW2_U, hW_U]) (s := 25 * MS + 15 * 10 ^ 6 * W) (by omega) (by omega)
  have hpPJ := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hP hJStart (l := 20 * W) (by dsimp only [rhs, jStart, W] at *; omega)
    (t := 19 * 10 ^ 18 * U) (by nlinarith only [hW_U]) (s := 30 * MS + 16 * 10 ^ 6 * W) (by omega) (by omega)
  have hpJPJ := pair_cost _ _ ((J, (u, p)), (W₂, Δ₀)) hJ hpPJ (l := 30 * W)
    (by simp only [nat2Enc_length]; dsimp only [rhs, jStart, W] at *; omega)
    (t := 39 * 10 ^ 18 * U) (by nlinarith only [hW_U]) (s := 35 * MS + 17 * 10 ^ 6 * W) (by omega) (by omega)
  have hfrom := tmCongFromJStart_cost (J, (p, jStart))
  set Wc := (natEnc J).length + (natEnc p).length + (natEnc jStart).length + 3
  have hWc_le : Wc ≤ 5 * W := by dsimp only [Wc, W]; omega
  have hfrom_le : tmCongFromJStart.timeOf (J, (p, jStart)) ≤ 5 * 10 ^ 12 * W ^ 2 ∧
      tmCongFromJStart.spaceOf (J, (p, jStart)) ≤ 25 * 10 ^ 5 * W := by
    have hsq : Wc ^ 2 ≤ (5 * W) ^ 2 := Nat.pow_le_pow_left hWc_le 2
    exact ⟨by nlinarith only [hfrom.1, hsq], by have := hfrom.2; omega⟩
  have hNonDivBranch := comp_cost _ tmCongFromJStart ((J, (u, p)), (W₂, Δ₀)) hpJPJ hfrom_le (l := 50 * W)
    (by have h3 : (nat3Enc (J, (p, jStart))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [W]; omega
        dsimp only [rhs, jStart] at h3 hndOutL ⊢; omega)
    (t := 8 * 10 ^ 19 * U) (by nlinarith only [hW2_U, hW_U]) (s := 45 * MS + 2 * 10 ^ 7 * W) (by omega) (by omega)
  have hInner := cond_cost_both _ _ _ ((J, (u, p)), (W₂, Δ₀)) hWdiv hDivBranch hNonDivBranch
    (l := 30 * W)
    (by dsimp only [rhs, jStart] at hndOutL ⊢
        by_cases h1 : W₂ % p = 0
        · simp only [h1, decide_true, ↓reduceIte]
          by_cases h2 : (Δ₀ + 1 + p - u % p) % p = 0
          · simp only [h2, decide_true, ↓reduceIte, nat3Enc_length, h1L]; dsimp only [W]; omega
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, nat3Enc_length, h0L]; dsimp only [W]; omega
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left hndOutL _) 1) (by omega))
    (t := 2 * 10 ^ 20 * U) (by nlinarith only [hW2_U, hW_U]) (by nlinarith only [hW2_U, hW_U])
    (s := 60 * MS + 3 * 10 ^ 7 * W) (by omega) (by omega) (by omega)
  dsimp only [tmCongAPParams, tmCongAPParamsRaw, TM2Spec.weaken]
  have hmul : 10 ^ 21 * W * (M0 + W ^ 2) = 10 ^ 21 * U := by dsimp only [U]; ring
  rw [hmul]
  exact cond_cost_both _ _ _ ((J, (u, p)), (W₂, Δ₀)) hPle1 hZero hInner
    (l := 30 * W)
    (by dsimp only [rhs, jStart] at hndOutL ⊢
        by_cases h0 : p ≤ 1
        · simp only [h0, decide_true, ↓reduceIte, nat3Enc_length, h0L]; dsimp only [W]; omega
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : W₂ % p = 0
          · simp only [h1, decide_true, ↓reduceIte]
            by_cases h2 : (Δ₀ + 1 + p - u % p) % p = 0
            · simp only [h2, decide_true, ↓reduceIte, nat3Enc_length, h1L]; dsimp only [W]; omega
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, nat3Enc_length, h0L]; dsimp only [W]; omega
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left hndOutL _) 1) (by omega))
    (by nlinarith only [hW_U]) (by nlinarith only [hW_U]) (by omega) (by omega) (by omega)

attribute [irreducible] tmCongAPParams

/-- Encoding for 6-tuple `((J, (span, u)), (p, (W₂, Δ₀)))`. -/
abbrev ap6Enc : ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) → List Bool :=
  pairBitEnc nat3Enc nat3Enc

private lemma congAPParams_bound (J u p W₂ Δ₀ : ℕ) :
    let par := congAPParams J u p W₂ Δ₀
    par.1 ≤ max J p + 1 ∧ par.2.1 ≤ max p 1 ∧ par.2.2 ≤ J := by
  unfold congAPParams
  by_cases hp1 : p ≤ 1
  · simp [hp1]
  · simp only [hp1, ↓reduceIte]
    set rhs := (Δ₀ + 1 + p - u % p) % p
    by_cases hW : W₂ % p = 0
    · simp only [hW, ↓reduceIte]
      by_cases hr : rhs = 0
      · simp [hr]
      · simp [hr]
    · simp only [hW, ↓reduceIte]
      set j0 := (rhs * natPowMod (W₂ % p) (p - 2) p) % p
      set jStart := if j0 = 0 then p else j0
      have hjStart1 : 1 ≤ jStart := by dsimp only [jStart]; split_ifs <;> omega
      by_cases hle : jStart ≤ J
      · simp only [hle, ↓reduceIte]
        have hdiv := Nat.div_le_self (J - jStart) p
        exact ⟨by omega, by omega, by omega⟩
      · simp [hle]

/-- Stage 2 helper for `tmCongAPKeyPrep`: `((span, (u, p)), (jStart, (jStep, cnt))) ↦ (((jStart-1)*span+u, (jStep*span, p)), cnt)`. -/
private noncomputable def tmCongKeyFromPar (M : MulSpec) :
    TM2Spec ap6Enc (pairBitEnc nat3Enc natEnc) (fun b =>
      let span := b.1.1; let u := b.1.2.1; let p := b.1.2.2
      let jStart := b.2.1; let jStep := b.2.2.1; let cnt := b.2.2.2
      (((jStart - 1) * span + u, (jStep * span, p)), cnt)) :=
  let sSpan := TM2Spec.comp (TM2Spec.fst nat3Enc nat3Enc) tm3_1
  let sU := TM2Spec.comp (TM2Spec.fst nat3Enc nat3Enc) tm3_2
  let sP := TM2Spec.comp (TM2Spec.fst nat3Enc nat3Enc) tm3_3
  let sJStart := TM2Spec.comp (TM2Spec.snd nat3Enc nat3Enc) tm3_1
  let sJStep := TM2Spec.comp (TM2Spec.snd nat3Enc nat3Enc) tm3_2
  let sCnt := TM2Spec.comp (TM2Spec.snd nat3Enc nat3Enc) tm3_3
  let sJSub1 := TM2Spec.comp (TM2Spec.pair sJStart (TM2Spec.const ap6Enc natEnc 1)) tmNatSub
  let sKey0 := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair sJSub1 sSpan) (tmNatMul M)) sU) tmNatAdd
  let sKeyStep := TM2Spec.comp (TM2Spec.pair sJStep sSpan) (tmNatMul M)
  TM2Spec.pair (TM2Spec.pair sKey0 (TM2Spec.pair sKeyStep sP)) sCnt

private lemma tmCongKeyFromPar_cost (M : MulSpec) (b : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :
    let W := (natEnc b.1.1).length + (natEnc b.1.2.1).length + (natEnc b.1.2.2).length +
      (natEnc b.2.1).length + (natEnc b.2.2.1).length + (natEnc b.2.2.2).length + 6
    (tmCongKeyFromPar M).timeOf b ≤ 200 * mulTimeBound M (2 * W) + 2 * 10 ^ 6 * W ∧
    (tmCongKeyFromPar M).spaceOf b ≤ 20 * mulSpace M (2 * W) + 10 ^ 5 * W := by
  rcases b with ⟨⟨span, u, p⟩, ⟨jStart, jStep, cnt⟩⟩
  set W := (natEnc span).length + (natEnc u).length + (natEnc p).length +
    (natEnc jStart).length + (natEnc jStep).length + (natEnc cnt).length + 6
  set M0 := mulTimeBound M (2 * W)
  set MS := mulSpace M (2 * W)
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hInL : (ap6Enc ((span, (u, p)), (jStart, (jStep, cnt)))).length ≤ 15 * W := by
    rw [ap6Enc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega
  have hInL' : (pairBitEnc nat3Enc nat3Enc ((span, (u, p)), (jStart, (jStep, cnt)))).length ≤ 15 * W := hInL
  have hsubL : (natEnc (jStart - 1)).length ≤ W := le_trans (natEnc_length_sub_le jStart 1) (by dsimp only [W]; omega)
  have hm1L : (natEnc ((jStart - 1) * span)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hk0L : (natEnc ((jStart - 1) * span + u)).length ≤ 2 * W + 1 := le_trans (natEnc_length_add_le _ _) (by dsimp only [W]; omega)
  have hksL : (natEnc (jStep * span)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hF := fst_cost nat3Enc nat3Enc ((span, (u, p)), (jStart, (jStep, cnt))) (l := 12 * W) (by rw [nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega)
  have hS := snd_cost nat3Enc nat3Enc ((span, (u, p)), (jStart, (jStep, cnt))) (l := 12 * W) (by rw [nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega)
  have hSpan := comp_cost _ tm3_1 ((span, (u, p)), (jStart, (jStep, cnt))) hF (tm3_1_cost (span, (u, p)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 1200 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hU := comp_cost _ tm3_2 ((span, (u, p)), (jStart, (jStep, cnt))) hF (tm3_2_cost (span, (u, p)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hP := comp_cost _ tm3_3 ((span, (u, p)), (jStart, (jStep, cnt))) hF (tm3_3_cost (span, (u, p)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hJS := comp_cost _ tm3_1 ((span, (u, p)), (jStart, (jStep, cnt))) hS (tm3_1_cost (jStart, (jStep, cnt)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 1200 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hJSt := comp_cost _ tm3_2 ((span, (u, p)), (jStart, (jStep, cnt))) hS (tm3_2_cost (jStart, (jStep, cnt)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hCnt := comp_cost _ tm3_3 ((span, (u, p)), (jStart, (jStep, cnt))) hS (tm3_3_cost (jStart, (jStep, cnt)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hc1 := const_cost ap6Enc natEnc 1 ((span, (u, p)), (jStart, (jStep, cnt))) (l := 20 * W) (by omega)
  have hpSub := pair_cost _ _ ((span, (u, p)), (jStart, (jStep, cnt))) hJS hc1 (l := 20 * W) (by dsimp only [W]; omega) (t := 4000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hSub := comp_cost _ tmNatSub ((span, (u, p)), (jStart, (jStep, cnt))) hpSub ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
    (l := 25 * W) (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 10000 * W) (by dsimp only [W]; omega) (s := 800 * W) (by omega) (by dsimp only [W]; omega)
  have hpM1 := pair_cost _ _ ((span, (u, p)), (jStart, (jStep, cnt))) hSub hSpan (l := 20 * W) (by dsimp only [W]; omega) (t := 25000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hm1_t : (tmNatMul M).timeOf (jStart - 1, span) ≤ 2 * M0 + 100 * W := by
    have := tmNatMul_timeOf_le M (jStart - 1, span); dsimp only at this
    have := le_mulTimeBound M (n := (natEnc (jStart - 1)).length + (natEnc span).length) (k := 2 * W) (by dsimp only [W]; omega)
    omega
  have hm1_s : (tmNatMul M).spaceOf (jStart - 1, span) ≤ MS + 60 * W := by
    have h1 := tmNatMul_spaceOf_le M (jStart - 1, span); dsimp only at h1
    have h2 : M.time ((natEnc (jStart - 1)).length + (natEnc span).length) * maxPushCount M.tm ≤ MS :=
      le_mulSpace M (n := (natEnc (jStart - 1)).length + (natEnc span).length) (k := 2 * W) (by dsimp only [W]; omega)
    have h3 : (natEnc span).length ≤ W := by dsimp only [W]; omega
    have hW6 : 6 ≤ W := by dsimp only [W]; omega
    linarith [h1, h2, h3, hsubL, hW6]
  have hM1 := comp_cost _ (tmNatMul M) ((span, (u, p)), (jStart, (jStep, cnt))) hpM1 ⟨hm1_t, hm1_s⟩ (l := 25 * W)
    (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 5 * M0 + 55000 * W) (by omega) (s := 2 * MS + 2000 * W) (by omega) (by omega)
  have hpK0 := pair_cost _ _ ((span, (u, p)), (jStart, (jStep, cnt))) hM1 hU (l := 25 * W) (by dsimp only [W]; omega)
    (t := 10 * M0 + 12 * 10 ^ 4 * W) (by omega) (s := 3 * MS + 4000 * W) (by omega) (by omega)
  have hK0 := comp_cost _ tmNatAdd ((span, (u, p)), (jStart, (jStep, cnt))) hpK0 ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 25 * W) (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 20 * M0 + 25 * 10 ^ 4 * W) (by dsimp only [W]; omega) (s := 4 * MS + 6000 * W) (by omega) (by dsimp only [W]; omega)
  have hpM2 := pair_cost _ _ ((span, (u, p)), (jStart, (jStep, cnt))) hJSt hSpan (l := 20 * W) (by dsimp only [W]; omega) (t := 8000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hm2_t : (tmNatMul M).timeOf (jStep, span) ≤ 2 * M0 + 100 * W := by
    have := tmNatMul_timeOf_le M (jStep, span); dsimp only at this
    have := le_mulTimeBound M (n := (natEnc jStep).length + (natEnc span).length) (k := 2 * W) (by dsimp only [W]; omega)
    omega
  have hm2_s : (tmNatMul M).spaceOf (jStep, span) ≤ MS + 60 * W := by
    have h1 := tmNatMul_spaceOf_le M (jStep, span); dsimp only at h1
    have h2 : M.time ((natEnc jStep).length + (natEnc span).length) * maxPushCount M.tm ≤ MS :=
      le_mulSpace M (n := (natEnc jStep).length + (natEnc span).length) (k := 2 * W) (by dsimp only [W]; omega)
    have h3 : (natEnc jStep).length + (natEnc span).length ≤ W := by dsimp only [W]; omega
    have hW6 : 6 ≤ W := by dsimp only [W]; omega
    linarith [h1, h2, h3, hW6]
  have hKS := comp_cost _ (tmNatMul M) ((span, (u, p)), (jStart, (jStep, cnt))) hpM2 ⟨hm2_t, hm2_s⟩ (l := 25 * W)
    (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 5 * M0 + 20000 * W) (by omega) (s := 2 * MS + 2000 * W) (by omega) (by omega)
  have hpKSP := pair_cost _ _ ((span, (u, p)), (jStart, (jStep, cnt))) hKS hP (l := 25 * W) (by dsimp only [W]; omega)
    (t := 10 * M0 + 50000 * W) (by omega) (s := 3 * MS + 4000 * W) (by omega) (by omega)
  have hpSt := pair_cost _ _ ((span, (u, p)), (jStart, (jStep, cnt))) hK0 hpKSP (l := 30 * W)
    (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 60 * M0 + 65 * 10 ^ 4 * W) (by omega) (s := 8 * MS + 12000 * W) (by omega) (by omega)
  dsimp only [tmCongKeyFromPar]
  exact pair_cost _ _ ((span, (u, p)), (jStart, (jStep, cnt))) hpSt hCnt (l := 40 * W)
    (by simp only [pairBitEnc_length]; dsimp only [W]; omega) (by omega) (by omega) (by omega)

attribute [irreducible] tmCongKeyFromPar

/-- Compute `((key0, (keyStep, p)), cnt)` from `((J, (span, u)), (p, (W₂, Δ₀)))`. -/
private noncomputable def tmCongAPKeyPrep (M : MulSpec) :
    TM2Spec ap6Enc (pairBitEnc nat3Enc natEnc) (fun a =>
      let kp := congAPKeyParams a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2.1 a.2.2.2
      ((kp.1, (kp.2.1, a.2.1)), kp.2.2)) :=
  let mJ := TM2Spec.comp (TM2Spec.fst nat3Enc nat3Enc) tm3_1
  let mSpan := TM2Spec.comp (TM2Spec.fst nat3Enc nat3Enc) tm3_2
  let mU := TM2Spec.comp (TM2Spec.fst nat3Enc nat3Enc) tm3_3
  let mP := TM2Spec.comp (TM2Spec.snd nat3Enc nat3Enc) tm3_1
  let mW₂ := TM2Spec.comp (TM2Spec.snd nat3Enc nat3Enc) tm3_2
  let mΔ := TM2Spec.comp (TM2Spec.snd nat3Enc nat3Enc) tm3_3
  let mPar := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mJ (TM2Spec.pair mU mP)) (TM2Spec.pair mW₂ mΔ))
    (tmCongAPParams M)
  let mStage1 := TM2Spec.pair (TM2Spec.pair mSpan (TM2Spec.pair mU mP)) mPar
  TM2Spec.comp mStage1 (tmCongKeyFromPar M)

private lemma tmCongAPKeyPrep_cost (M : MulSpec) (a : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :
    let W := (natEnc a.1.1).length + (natEnc a.1.2.1).length + (natEnc a.1.2.2).length +
      (natEnc a.2.1).length + (natEnc a.2.2.1).length + (natEnc a.2.2.2).length + 6
    (tmCongAPKeyPrep M).timeOf a ≤ 2 * 10 ^ 22 * W * (mulTimeBound M (8 * W) + W ^ 2) ∧
    (tmCongAPKeyPrep M).spaceOf a ≤ 200 * mulSpace M (8 * W) + 10 ^ 8 * W := by
  rcases a with ⟨⟨J, span, u⟩, ⟨p, W₂, Δ₀⟩⟩
  set W := (natEnc J).length + (natEnc span).length + (natEnc u).length +
    (natEnc p).length + (natEnc W₂).length + (natEnc Δ₀).length + 6
  set M0 := mulTimeBound M (8 * W)
  set MS := mulSpace M (8 * W)
  set U := W * (M0 + W ^ 2)
  have hW1 : 6 ≤ W := by dsimp only [W]; omega
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hM0_U : M0 ≤ U := le_trans (Nat.le_add_right M0 (W ^ 2)) (Nat.le_mul_of_pos_left _ (by omega))
  have hInL : (ap6Enc ((J, (span, u)), (p, (W₂, Δ₀)))).length ≤ 15 * W := by
    rw [ap6Enc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega
  have hInL' : (pairBitEnc nat3Enc nat3Enc ((J, (span, u)), (p, (W₂, Δ₀)))).length ≤ 15 * W := hInL
  set par := congAPParams J u p W₂ Δ₀
  have hparB := congAPParams_bound J u p W₂ Δ₀
  have hpar1L : (natEnc par.1).length ≤ W := by
    have h1 := natEnc_length_mono hparB.1
    have h2 := natEnc_length_add_le (max J p) 1
    have h3 : (natEnc (max J p)).length ≤ (natEnc J).length + (natEnc p).length := by
      rcases le_total J p with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    rw [natEnc_length_one] at h2; dsimp only [par, W] at *; omega
  have hpar21L : (natEnc par.2.1).length ≤ W := by
    have h1 := natEnc_length_mono hparB.2.1
    rcases le_total p 1 with h | h
    · rw [max_eq_right h, natEnc_length_one] at h1; dsimp only [par] at *; omega
    · rw [max_eq_left h] at h1; dsimp only [par, W] at *; omega
  have hpar22L : (natEnc par.2.2).length ≤ W := le_trans (natEnc_length_mono hparB.2.2) (by dsimp only [W]; omega)
  have hkp1L : (natEnc ((par.1 - 1) * span + u)).length ≤ 3 * W := by
    have := natEnc_length_add_le ((par.1 - 1) * span) u; have := natEnc_length_mul_le (par.1 - 1) span
    have := natEnc_length_sub_le par.1 1; dsimp only [W] at *; omega
  have hkp2L : (natEnc (par.2.1 * span)).length ≤ 2 * W := le_trans (natEnc_length_mul_le par.2.1 span) (by dsimp only [W]; omega)
  have hF := fst_cost nat3Enc nat3Enc ((J, (span, u)), (p, (W₂, Δ₀))) (l := 12 * W) (by rw [nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega)
  have hS := snd_cost nat3Enc nat3Enc ((J, (span, u)), (p, (W₂, Δ₀))) (l := 12 * W) (by rw [nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega)
  have hJ := comp_cost _ tm3_1 ((J, (span, u)), (p, (W₂, Δ₀))) hF (tm3_1_cost (J, (span, u)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 1200 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hSpan := comp_cost _ tm3_2 ((J, (span, u)), (p, (W₂, Δ₀))) hF (tm3_2_cost (J, (span, u)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hU := comp_cost _ tm3_3 ((J, (span, u)), (p, (W₂, Δ₀))) hF (tm3_3_cost (J, (span, u)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hP := comp_cost _ tm3_1 ((J, (span, u)), (p, (W₂, Δ₀))) hS (tm3_1_cost (p, (W₂, Δ₀)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 1200 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hW₂ := comp_cost _ tm3_2 ((J, (span, u)), (p, (W₂, Δ₀))) hS (tm3_2_cost (p, (W₂, Δ₀)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hΔ := comp_cost _ tm3_3 ((J, (span, u)), (p, (W₂, Δ₀))) hS (tm3_3_cost (p, (W₂, Δ₀)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hpUP := pair_cost _ _ ((J, (span, u)), (p, (W₂, Δ₀))) hU hP (l := 25 * W) (by dsimp only [W]; omega) (t := 7500 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hpJUP := pair_cost _ _ ((J, (span, u)), (p, (W₂, Δ₀))) hJ hpUP (l := 25 * W)
    (by simp only [pairBitEnc_length]; dsimp only [W]; omega) (t := 18000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hpWD := pair_cost _ _ ((J, (span, u)), (p, (W₂, Δ₀))) hW₂ hΔ (l := 25 * W) (by dsimp only [W]; omega) (t := 9000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hpArg := pair_cost _ _ ((J, (span, u)), (p, (W₂, Δ₀))) hpJUP hpWD (l := 30 * W)
    (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 60000 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hPar_inner := tmCongAPParams_cost M ((J, (u, p)), (W₂, Δ₀))
  set Wp := (natEnc J).length + (natEnc u).length + (natEnc p).length + (natEnc W₂).length + (natEnc Δ₀).length + 5
  have hWp : Wp ≤ W := by dsimp only [Wp, W]; omega
  have hPar_le : (tmCongAPParams M).timeOf ((J, (u, p)), (W₂, Δ₀)) ≤ 10 ^ 21 * U ∧
      (tmCongAPParams M).spaceOf ((J, (u, p)), (W₂, Δ₀)) ≤ 100 * MS + 5 * 10 ^ 7 * W := by
    have hm : mulTimeBound M (4 * Wp) ≤ M0 := mulTimeBound_mono M (by omega)
    have hms : mulSpace M (4 * Wp) ≤ MS := mulSpace_mono M (by omega)
    have hsq : Wp ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWp 2
    have hmul : Wp * (mulTimeBound M (4 * Wp) + Wp ^ 2) ≤ U := Nat.mul_le_mul hWp (by omega)
    refine ⟨?_, by linarith [hPar_inner.2, hms, hWp]⟩
    calc (tmCongAPParams M).timeOf ((J, (u, p)), (W₂, Δ₀))
        ≤ 10 ^ 21 * Wp * (mulTimeBound M (4 * Wp) + Wp ^ 2) := hPar_inner.1
      _ = 10 ^ 21 * (Wp * (mulTimeBound M (4 * Wp) + Wp ^ 2)) := by ring
      _ ≤ 10 ^ 21 * U := Nat.mul_le_mul_left _ hmul
  have hPar := comp_cost _ (tmCongAPParams M) ((J, (span, u)), (p, (W₂, Δ₀))) hpArg hPar_le (l := 40 * W)
    (by simp only [apArgEnc, pairBitEnc_length]; dsimp only [par, W] at *; omega)
    (t := 25 * 10 ^ 20 * U) (by nlinarith only [hW_U]) (s := 120 * MS + 55 * 10 ^ 6 * W) (by omega) (by omega)
  have hpLeft := pair_cost _ _ ((J, (span, u)), (p, (W₂, Δ₀))) hSpan hpUP (l := 30 * W)
    (by simp only [pairBitEnc_length]; dsimp only [W]; omega)
    (t := 20000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hStage1 := pair_cost _ _ ((J, (span, u)), (p, (W₂, Δ₀))) hpLeft hPar (l := 40 * W)
    (by simp only [nat3Enc_length]; dsimp only [par, W] at *; omega)
    (t := 6 * 10 ^ 21 * U) (by nlinarith only [hW_U]) (s := 150 * MS + 6 * 10 ^ 7 * W) (by omega) (by omega)
  have hS2 := tmCongKeyFromPar_cost M ((span, (u, p)), par)
  set W2 := (natEnc span).length + (natEnc u).length + (natEnc p).length +
    (natEnc par.1).length + (natEnc par.2.1).length + (natEnc par.2.2).length + 6
  have hW2_le : W2 ≤ 4 * W := by dsimp only [W2, W]; omega
  have hS2_le : (tmCongKeyFromPar M).timeOf ((span, (u, p)), par) ≤ 200 * M0 + 8 * 10 ^ 6 * W ∧
      (tmCongKeyFromPar M).spaceOf ((span, (u, p)), par) ≤ 20 * MS + 4 * 10 ^ 5 * W := by
    have hm : mulTimeBound M (2 * W2) ≤ M0 := mulTimeBound_mono M (by omega)
    have hms : mulSpace M (2 * W2) ≤ MS := mulSpace_mono M (by omega)
    exact ⟨by linarith [hS2.1, hm, hW2_le], by linarith [hS2.2, hms, hW2_le]⟩
  dsimp only [tmCongAPKeyPrep]
  have hmul : 2 * 10 ^ 22 * W * (M0 + W ^ 2) = 2 * 10 ^ 22 * U := by dsimp only [U]; ring
  rw [hmul]
  exact comp_cost _ (tmCongKeyFromPar M) ((J, (span, u)), (p, (W₂, Δ₀))) hStage1 hS2_le (l := 80 * W)
    (by simp only [ap6Enc, pairBitEnc_length]; dsimp only [par, W] at *; omega)
    (by nlinarith only [hM0_U, hW_U]) (by omega) (by omega)

attribute [irreducible] tmCongAPKeyPrep

/-- Inner `FinTM2` step for `congAPEvenStep`: emits `[(key + key, p)]`, advances `key ↦ key + keyStep`. -/
private noncomputable def tmCongAPEvenStep :
    TM2Spec (pairBitEnc nat3Enc unitEnc) (pairBitEnc (listBitEnc nat2Enc) nat3Enc) congAPEvenStep :=
  let mSt := TM2Spec.fst nat3Enc unitEnc
  let mKey := TM2Spec.comp mSt tm3_1
  let mKS := TM2Spec.comp mSt tm3_2
  let mP := TM2Spec.comp mSt tm3_3
  let m2K := TM2Spec.comp (TM2Spec.pair mKey mKey) tmNatAdd
  let mRec := TM2Spec.comp (TM2Spec.pair m2K mP) (tmSingleton nat2Enc)
  let mKNext := TM2Spec.comp (TM2Spec.pair mKey mKS) tmNatAdd
  let mNext := TM2Spec.pair mKNext (TM2Spec.pair mKS mP)
  TM2Spec.pair mRec mNext

private lemma tmCongAPEvenStep_cost (a : (ℕ × (ℕ × ℕ)) × Unit) :
    let W := (natEnc a.1.1).length + (natEnc a.1.2.1).length + (natEnc a.1.2.2).length + 3
    tmCongAPEvenStep.timeOf a ≤ 2 * 10 ^ 5 * W ∧
    tmCongAPEvenStep.spaceOf a ≤ 5000 * W := by
  rcases a with ⟨⟨k, ks, p⟩, u0⟩
  set W := (natEnc k).length + (natEnc ks).length + (natEnc p).length + 3
  have hInL : (pairBitEnc nat3Enc unitEnc ((k, (ks, p)), u0)).length ≤ 10 * W := by
    rw [pairBitEnc_length, nat3Enc_length]; simp only [unitEnc, List.length_nil]; dsimp only [W]; omega
  have h2kL : (natEnc (k + k)).length ≤ W := le_trans (natEnc_length_add_le k k) (by dsimp only [W]; omega)
  have hknL : (natEnc (k + ks)).length ≤ W := le_trans (natEnc_length_add_le k ks) (by dsimp only [W]; omega)
  have hSt := fst_cost nat3Enc unitEnc ((k, (ks, p)), u0) (l := 6 * W) (by rw [nat3Enc_length]; simp only [unitEnc, List.length_nil]; dsimp only [W]; omega)
  have hK := comp_cost _ tm3_1 ((k, (ks, p)), u0) hSt (tm3_1_cost (k, (ks, p)) (W := W) (by dsimp only [W]; omega)) (l := 15 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 800 * W) (by omega) (s := 150 * W) (by omega) (by omega)
  have hKS := comp_cost _ tm3_2 ((k, (ks, p)), u0) hSt (tm3_2_cost (k, (ks, p)) (W := W) (by dsimp only [W]; omega)) (l := 15 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 1600 * W) (by omega) (s := 250 * W) (by omega) (by omega)
  have hP := comp_cost _ tm3_3 ((k, (ks, p)), u0) hSt (tm3_3_cost (k, (ks, p)) (W := W) (by dsimp only [W]; omega)) (l := 15 * W)
    (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 1600 * W) (by omega) (s := 250 * W) (by omega) (by omega)
  have hp2K := pair_cost _ _ ((k, (ks, p)), u0) hK hK (l := 15 * W) (by dsimp only [W]; omega) (t := 4000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have h2K := comp_cost _ tmNatAdd ((k, (ks, p)), u0) hp2K ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 15 * W) (by simp only [pairBitEnc_length, unitEnc, List.length_nil]; dsimp only [W]; omega)
    (t := 9000 * W) (by dsimp only [W]; omega) (s := 500 * W) (by omega) (by dsimp only [W]; omega)
  have hpRec := pair_cost _ _ ((k, (ks, p)), u0) h2K hP (l := 15 * W) (by dsimp only [W]; omega) (t := 22000 * W) (by omega) (s := 700 * W) (by omega) (by omega)
  have hrL : (pairBitEnc natEnc natEnc (k + k, p)).length ≤ 4 * W := by rw [pairBitEnc_length]; dsimp only [W]; omega
  have hrL' : (nat2Enc (k + k, p)).length ≤ 4 * W := hrL
  have hlistL : (listBitEnc nat2Enc [(k + k, p)]).length ≤ 10 * W := by
    have hnil : (listBitEnc nat2Enc []).length = 0 := rfl
    rw [listBitEnc_cons_length, hnil]; omega
  have hRec := comp_cost _ (tmSingleton nat2Enc) ((k, (ks, p)), u0) hpRec (tmSingleton_cost nat2Enc (k + k, p))
    (l := 25 * W) (by simp only [pairBitEnc_length, unitEnc, List.length_nil]; dsimp only [W]; omega)
    (t := 46000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hpKN := pair_cost _ _ ((k, (ks, p)), u0) hK hKS (l := 15 * W) (by dsimp only [W]; omega) (t := 6000 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hKN := comp_cost _ tmNatAdd ((k, (ks, p)), u0) hpKN ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 15 * W) (by simp only [pairBitEnc_length, unitEnc, List.length_nil]; dsimp only [W]; omega)
    (t := 13000 * W) (by dsimp only [W]; omega) (s := 600 * W) (by omega) (by dsimp only [W]; omega)
  have hpKSP := pair_cost _ _ ((k, (ks, p)), u0) hKS hP (l := 15 * W) (by dsimp only [W]; omega) (t := 8000 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hNext := pair_cost _ _ ((k, (ks, p)), u0) hKN hpKSP (l := 20 * W)
    (by simp only [pairBitEnc_length, unitEnc, List.length_nil]; dsimp only [W]; omega)
    (t := 43000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  dsimp only [tmCongAPEvenStep]
  exact pair_cost _ _ ((k, (ks, p)), u0) hRec hNext (l := 30 * W)
    (by simp only [pairBitEnc_length, unitEnc, List.length_nil]; dsimp only [W]; omega) (by omega) (by omega) (by omega)

attribute [irreducible] tmCongAPEvenStep

/-- `FinTM2` compilation of `congAPEvenList`: `((J, (span, u)), (p, (W₂, Δ₀))) ↦ congAPEvenList J span u p W₂ Δ₀`. -/
noncomputable def tmCongAPEven (M : MulSpec) :
    TM2Spec ap6Enc (listBitEnc nat2Enc)
      (fun a => congAPEvenList a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2.1 a.2.2.2) :=
  let mPrep := tmCongAPKeyPrep M
  let mToScan := TM2Spec.pair (TM2Spec.fst nat3Enc natEnc) (TM2Spec.comp (TM2Spec.snd nat3Enc natEnc) tmNatToUnits)
  let mScan := tmListScanStream tmCongAPEvenStep
  TM2Spec.comp mPrep (TM2Spec.comp mToScan (TM2Spec.comp mScan (TM2Spec.snd nat3Enc (listBitEnc nat2Enc))))

lemma tmCongAPEven_cost (M : MulSpec) (a : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :
    let W := (natEnc a.1.1).length + (natEnc a.1.2.1).length + (natEnc a.1.2.2).length +
      (natEnc a.2.1).length + (natEnc a.2.2.1).length + (natEnc a.2.2.2).length + 6
    let out := congAPEvenList a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2.1 a.2.2.2
    (tmCongAPEven M).timeOf a ≤
      5 * 10 ^ 22 * W * (mulTimeBound M (8 * W) + W ^ 2) + 4 * 10 ^ 7 * out.length * W ∧
    (tmCongAPEven M).spaceOf a ≤
      400 * mulSpace M (8 * W) + 2 * 10 ^ 8 * W + 800 * out.length * W := by
  rcases a with ⟨⟨J, span, u⟩, ⟨p, W₂, Δ₀⟩⟩
  set W := (natEnc J).length + (natEnc span).length + (natEnc u).length +
    (natEnc p).length + (natEnc W₂).length + (natEnc Δ₀).length + 6
  set M0 := mulTimeBound M (8 * W)
  set MS := mulSpace M (8 * W)
  set U := W * (M0 + W ^ 2)
  have hW1 : 6 ≤ W := by dsimp only [W]; omega
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  set kp := congAPKeyParams J span u p W₂ Δ₀
  set st0 : ℕ × (ℕ × ℕ) := (kp.1, (kp.2.1, p))
  set cnt := kp.2.2
  set out := congAPEvenList J span u p W₂ Δ₀
  have hout_len : out.length = cnt := by
    have h := (listScanRev_congAPEvenStep kp.2.1 p cnt kp.1).2
    have h1 := congr_arg List.length h
    rw [List.length_reverse, List.length_map, List.length_range] at h1
    exact h1
  have hparB := congAPParams_bound J u p W₂ Δ₀
  have hcnt_le_J : cnt ≤ J := hparB.2.2
  have hkey0_L : (natEnc kp.1).length ≤ 3 * W := by
    have h1 : (natEnc (congAPParams J u p W₂ Δ₀).1).length ≤ W + 1 := by
      have hb := natEnc_length_mono hparB.1
      have ha := natEnc_length_add_le (max J p) 1
      have hm : (natEnc (max J p)).length ≤ W := by
        rcases le_total J p with h | h
        · rw [max_eq_right h]; dsimp only [W]; omega
        · rw [max_eq_left h]; dsimp only [W]; omega
      rw [natEnc_length_one] at ha; omega
    have := natEnc_length_add_le (((congAPParams J u p W₂ Δ₀).1 - 1) * span) u
    have := natEnc_length_mul_le ((congAPParams J u p W₂ Δ₀).1 - 1) span
    have := natEnc_length_sub_le (congAPParams J u p W₂ Δ₀).1 1
    dsimp only [kp, congAPKeyParams, W] at *; omega
  have hks_L : (natEnc kp.2.1).length ≤ 2 * W := by
    have h1 : (natEnc (congAPParams J u p W₂ Δ₀).2.1).length ≤ W := by
      have hb := natEnc_length_mono hparB.2.1
      rcases le_total p 1 with h | h
      · rw [max_eq_right h, natEnc_length_one] at hb; omega
      · rw [max_eq_left h] at hb; dsimp only [W]; omega
    exact le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hcnt_L : (natEnc cnt).length ≤ W := le_trans (natEnc_length_mono hcnt_le_J) (by dsimp only [W]; omega)
  have hmaxKey_L : ∀ i ≤ cnt, (natEnc (kp.1 + i * kp.2.1)).length ≤ 5 * W := fun i hi => by
    have := natEnc_length_add_le kp.1 (i * kp.2.1)
    have := natEnc_length_mul_le i kp.2.1
    have : (natEnc i).length ≤ W := le_trans (natEnc_length_mono (le_trans hi hcnt_le_J)) (by dsimp only [W]; omega)
    omega
  have hstF_L : (nat3Enc (listScanRev congAPEvenStep st0 (List.replicate cnt ())).1).length ≤ 18 * W := by
    rw [(listScanRev_congAPEvenStep kp.2.1 p cnt kp.1).1, nat3Enc_length]
    have hkF := hmaxKey_L cnt le_rfl
    dsimp only [W] at *; omega
  have hout_bits : (listBitEnc nat2Enc out).length ≤ 25 * cnt * W := by
    have hmem : ∀ r ∈ out, (nat2Enc r).length ≤ 12 * W := by
      intro r hr
      have hr' : r ∈ out.reverse := List.mem_reverse.mpr hr
      dsimp only [out, congAPEvenList] at hr'
      rw [(listScanRev_congAPEvenStep kp.2.1 p cnt kp.1).2, List.mem_map] at hr'
      rcases hr' with ⟨i, hi, rfl⟩
      have hk := hmaxKey_L i (le_of_lt (List.mem_range.mp hi))
      have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
      have := natEnc_length_mul_le 2 (kp.1 + i * kp.2.1)
      rw [nat2Enc_length]; dsimp only [W] at *; omega
    have hle := listBitEnc_length_le_mul nat2Enc hmem
    rw [hout_len] at hle
    calc (listBitEnc nat2Enc out).length ≤ cnt * (2 * (12 * W) + 2) := hle
      _ ≤ cnt * (25 * W) := Nat.mul_le_mul_left cnt (by omega)
      _ = 25 * cnt * W := by ring
  let I : ℕ → (ℕ × (ℕ × ℕ)) → Prop := fun rem s =>
    s.2.1 = kp.2.1 ∧ s.2.2 = p ∧ ∃ i, i + rem = cnt ∧ s.1 = kp.1 + i * kp.2.1
  have hScanT : listScanTime nat3Enc unitEnc nat2Enc congAPEvenStep tmCongAPEvenStep.timeOf st0 (List.replicate cnt ()) ≤
      cnt * (4 * 10 ^ 6 * W) := by
    have h := listScanTime_le_indexed nat3Enc unitEnc nat2Enc congAPEvenStep tmCongAPEvenStep.timeOf I (4 * 10 ^ 6 * W)
      (fun k s x hs => by
        rcases hs with ⟨hks, hp_eq, i, hi, hk_eq⟩
        refine ⟨⟨hks, hp_eq, i + 1, by omega, by simp only [congAPEvenStep, hk_eq, hks]; ring⟩, ?_⟩
        have hki : (natEnc s.1).length ≤ 5 * W := by rw [hk_eq]; exact hmaxKey_L i (by omega)
        have hki1 : (natEnc (s.1 + s.2.1)).length ≤ 5 * W := by
          have : s.1 + s.2.1 = kp.1 + (i + 1) * kp.2.1 := by rw [hk_eq, hks]; ring
          rw [this]; exact hmaxKey_L (i + 1) (by omega)
        have hstep := (tmCongAPEvenStep_cost (s, x)).1
        have hstL : (nat3Enc s).length ≤ 18 * W := by rw [nat3Enc_length, hks, hp_eq]; dsimp only [W] at *; omega
        have hstL' : (nat3Enc (congAPEvenStep (s, x)).2).length ≤ 18 * W := by
          rw [hks] at hki1
          simp only [congAPEvenStep, nat3Enc_length, hks, hp_eq]; dsimp only [W] at *; omega
        have h2kL : (natEnc (s.1 + s.1)).length ≤ 5 * W + 1 := le_trans (natEnc_length_add_le s.1 s.1) (by omega)
        have hrL : (listBitEnc nat2Enc (congAPEvenStep (s, x)).1).length ≤ 26 * W := by
          dsimp only [congAPEvenStep]
          have hnil : (listBitEnc nat2Enc []).length = 0 := rfl
          rw [listBitEnc_cons_length, hnil, nat2Enc_length, hp_eq]
          dsimp only [W] at *; omega
        have huL : (unitEnc x).length = 0 := rfl
        rw [hks, hp_eq] at hstep; dsimp only [W] at *; omega)
      (List.replicate cnt ()) st0 (by rw [List.length_replicate]; exact ⟨rfl, rfl, 0, by omega, by simp [st0]⟩)
    rwa [List.length_replicate] at h
  have hScanS : listScanSpace nat3Enc unitEnc nat2Enc congAPEvenStep tmCongAPEvenStep.spaceOf st0 (List.replicate cnt ()) ≤
      10 ^ 5 * W := by
    exact listScanSpace_le_indexed nat3Enc unitEnc nat2Enc congAPEvenStep tmCongAPEvenStep.spaceOf I (10 ^ 5 * W)
      (fun s hs => by
        rcases hs with ⟨hks, hp_eq, i, hi, hk_eq⟩
        have hki : (natEnc s.1).length ≤ 5 * W := by rw [hk_eq]; exact hmaxKey_L i (by omega)
        rw [nat3Enc_length, hks, hp_eq]; dsimp only [W] at *; omega)
      (fun k s x hs => by
        rcases hs with ⟨hks, hp_eq, i, hi, hk_eq⟩
        refine ⟨⟨hks, hp_eq, i + 1, by omega, by simp only [congAPEvenStep, hk_eq, hks]; ring⟩, ?_, ?_⟩
        · have hki : (natEnc s.1).length ≤ 5 * W := by rw [hk_eq]; exact hmaxKey_L i (by omega)
          have hstep := (tmCongAPEvenStep_cost (s, x)).2
          rw [hks, hp_eq] at hstep; dsimp only [W] at *; omega
        · have hki : (natEnc s.1).length ≤ 5 * W := by rw [hk_eq]; exact hmaxKey_L i (by omega)
          have hki1 : (natEnc (s.1 + s.2.1)).length ≤ 5 * W := by
            have : s.1 + s.2.1 = kp.1 + (i + 1) * kp.2.1 := by rw [hk_eq, hks]; ring
            rw [this]; exact hmaxKey_L (i + 1) (by omega)
          have hstL : (nat3Enc s).length ≤ 18 * W := by rw [nat3Enc_length, hks, hp_eq]; dsimp only [W] at *; omega
          have hstL' : (nat3Enc (congAPEvenStep (s, x)).2).length ≤ 18 * W := by
            rw [hks] at hki1
            simp only [congAPEvenStep, nat3Enc_length, hks, hp_eq]; dsimp only [W] at *; omega
          have h2kL : (natEnc (s.1 + s.1)).length ≤ 5 * W + 1 := le_trans (natEnc_length_add_le s.1 s.1) (by omega)
          have hrL : (listBitEnc nat2Enc (congAPEvenStep (s, x)).1).length ≤ 26 * W := by
            dsimp only [congAPEvenStep]
            have hnil : (listBitEnc nat2Enc []).length = 0 := rfl
            rw [listBitEnc_cons_length, hnil, nat2Enc_length, hp_eq]
            dsimp only [W] at *; omega
          have huL : (unitEnc x).length = 0 := rfl
          omega)
      (List.replicate cnt ()) st0 (by rw [List.length_replicate]; exact ⟨rfl, rfl, 0, by omega, by simp [st0]⟩)
  have hst0L : (nat3Enc st0).length ≤ 14 * W := by rw [nat3Enc_length]; dsimp only [st0, W] at *; omega
  have hrepL : (listBitEnc unitEnc (List.replicate cnt ())).length = 2 * cnt := listBitEnc_unitEnc_replicate cnt
  set CW := cnt * W
  have hcnt_le_CW : cnt ≤ CW := Nat.le_mul_of_pos_right cnt (by omega)
  have hout_rev : (listBitEnc nat2Enc (listScanRev congAPEvenStep st0 (List.replicate cnt ())).2).length ≤ 25 * CW := by
    have h : (listBitEnc nat2Enc (listScanRev congAPEvenStep st0 (List.replicate cnt ())).2).length ≤ 25 * cnt * W := hout_bits
    have hmul : 25 * cnt * W = 25 * CW := by dsimp only [CW]; ring
    omega
  have hScan : (tmListScanStream tmCongAPEvenStep).timeOf (st0, List.replicate cnt ()) ≤ 41 * 10 ^ 5 * CW + 500 * W ∧
      (tmListScanStream tmCongAPEvenStep).spaceOf (st0, List.replicate cnt ()) ≤ 2 * 10 ^ 5 * W + 40 * CW := by
    have ht := tmListScanStream_timeOf_le tmCongAPEvenStep (st0, List.replicate cnt ()); dsimp only at ht
    have hs := tmListScanStream_spaceOf_le tmCongAPEvenStep (st0, List.replicate cnt ()); dsimp only at hs
    have hmul : cnt * (4 * 10 ^ 6 * W) = 4 * 10 ^ 6 * CW := by dsimp only [CW]; ring
    omega
  have hSnd := snd_cost nat3Enc (listBitEnc nat2Enc) (listScanRev congAPEvenStep st0 (List.replicate cnt ()))
    (l := 20 * W + 25 * CW) (by omega)
  have hpStRep : (pairBitEnc nat3Enc (listBitEnc unitEnc) (st0, List.replicate cnt ())).length ≤ 30 * W + 4 * CW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hpScanOut : (pairBitEnc nat3Enc (listBitEnc nat2Enc) (listScanRev congAPEvenStep st0 (List.replicate cnt ()))).length ≤ 40 * W + 50 * CW := by
    rw [pairBitEnc_length]; omega
  have hpStCnt : (pairBitEnc nat3Enc natEnc (st0, cnt)).length ≤ 32 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPost := comp_cost _ _ (st0, List.replicate cnt ()) hScan hSnd (l := 100 * W + 90 * CW)
    (by dsimp only; omega)
    (t := 85 * 10 ^ 5 * CW + 5000 * W) (by omega) (s := 3 * 10 ^ 5 * W + 450 * CW) (by omega) (by omega)
  have hFst := fst_cost nat3Enc natEnc (st0, cnt) (l := 20 * W) (by dsimp only; omega)
  have hSnd0 := snd_cost nat3Enc natEnc (st0, cnt) (l := 20 * W) (by dsimp only; omega)
  have htu : tmNatToUnits.timeOf cnt ≤ 60000 * CW + 60000 * W ∧ tmNatToUnits.spaceOf cnt ≤ 600 * W + 2 * CW := by
    have ht := tmNatToUnits_timeOf_le cnt
    have hmul := Nat.mul_le_mul_left (26000 * (cnt + 1)) (show (natEnc cnt).length + 1 ≤ W + 1 by omega)
    have hring : 26000 * (cnt + 1) * (W + 1) = 26000 * CW + 26000 * cnt + 26000 * W + 26000 := by dsimp only [CW]; ring
    have hs := tmNatToUnits_spaceOf_le cnt
    exact ⟨by nlinarith only [ht, hmul, hring, hcnt_le_CW, hW1], by omega⟩
  have hUnits := comp_cost _ tmNatToUnits (st0, cnt) hSnd0 htu (l := 40 * W + 4 * CW)
    (by dsimp only; omega) (t := 15 * 10 ^ 4 * CW + 15 * 10 ^ 4 * W) (by omega)
    (s := 1000 * W + 10 * CW) (by omega) (by omega)
  have hToScan := pair_cost _ _ (st0, cnt) hFst hUnits (l := 50 * W + 4 * CW)
    (by dsimp only; omega) (t := 35 * 10 ^ 4 * CW + 35 * 10 ^ 4 * W) (by omega)
    (s := 5000 * W + 40 * CW) (by omega) (by omega)
  have hMid := comp_cost _ _ (st0, cnt) hToScan hPost (l := 120 * W + 90 * CW)
    (by dsimp only; omega) (t := 18 * 10 ^ 6 * CW + 10 ^ 6 * W) (by omega)
    (s := 5 * 10 ^ 5 * W + 650 * CW) (by omega) (by omega)
  have hPrep : (tmCongAPKeyPrep M).timeOf ((J, (span, u)), (p, (W₂, Δ₀))) ≤ 2 * 10 ^ 22 * W * (M0 + W ^ 2) ∧
      (tmCongAPKeyPrep M).spaceOf ((J, (span, u)), (p, (W₂, Δ₀))) ≤ 200 * MS + 10 ^ 8 * W :=
    tmCongAPKeyPrep_cost M ((J, (span, u)), (p, (W₂, Δ₀)))
  have hPrep' : (tmCongAPKeyPrep M).timeOf ((J, (span, u)), (p, (W₂, Δ₀))) ≤ 2 * 10 ^ 22 * U ∧
      (tmCongAPKeyPrep M).spaceOf ((J, (span, u)), (p, (W₂, Δ₀))) ≤ 200 * MS + 10 ^ 8 * W := by
    have h1 := hPrep.1; have : 2 * 10 ^ 22 * W * (M0 + W ^ 2) = 2 * 10 ^ 22 * U := by dsimp only [U]; ring
    exact ⟨by omega, hPrep.2⟩
  have hInL : (ap6Enc ((J, (span, u)), (p, (W₂, Δ₀)))).length ≤ 15 * W := by
    rw [ap6Enc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega
  dsimp only [tmCongAPEven]
  have hmul : 5 * 10 ^ 22 * W * (M0 + W ^ 2) = 5 * 10 ^ 22 * U := by dsimp only [U]; ring
  have hcw1 : 4 * 10 ^ 7 * out.length * W = 4 * 10 ^ 7 * CW := by rw [hout_len]; dsimp only [CW]; ring
  have hcw2 : 800 * out.length * W = 800 * CW := by rw [hout_len]; dsimp only [CW]; ring
  rw [hmul, hcw1, hcw2]
  exact comp_cost _ _ ((J, (span, u)), (p, (W₂, Δ₀))) hPrep' hMid (l := 60 * W + 30 * CW)
    (by dsimp only [st0, cnt, kp, congAPKeyParams] at hpStCnt hout_rev ⊢; omega) (by linarith [hW_U, hW1])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (8 * W)), hW1])
    (by linarith [Nat.zero_le (mulSpace M (8 * W)), hW1])

attribute [irreducible] tmCongAPEven

/-- Encoding for `genForPEvenStep` state `((J, (span, p)), (W₂, (Δ₀, u)))`. -/
abbrev forPStEnc : ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) → List Bool :=
  pairBitEnc nat3Enc nat3Enc

/-- `FinTM2` step for `genForPEvenStep`. -/
private noncomputable def tmGenForPEvenStep (M : MulSpec) :
    TM2Spec (pairBitEnc forPStEnc unitEnc) (pairBitEnc (listBitEnc nat2Enc) forPStEnc) genForPEvenStep :=
  let mSt := TM2Spec.fst forPStEnc unitEnc
  let mJ := TM2Spec.comp mSt (TM2Spec.comp (TM2Spec.fst nat3Enc nat3Enc) tm3_1)
  let mSpan := TM2Spec.comp mSt (TM2Spec.comp (TM2Spec.fst nat3Enc nat3Enc) tm3_2)
  let mP := TM2Spec.comp mSt (TM2Spec.comp (TM2Spec.fst nat3Enc nat3Enc) tm3_3)
  let mW₂ := TM2Spec.comp mSt (TM2Spec.comp (TM2Spec.snd nat3Enc nat3Enc) tm3_1)
  let mΔ := TM2Spec.comp mSt (TM2Spec.comp (TM2Spec.snd nat3Enc nat3Enc) tm3_2)
  let mU := TM2Spec.comp mSt (TM2Spec.comp (TM2Spec.snd nat3Enc nat3Enc) tm3_3)
  let mRecs := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair mJ (TM2Spec.pair mSpan mU)) (TM2Spec.pair mP (TM2Spec.pair mW₂ mΔ)))
    (tmCongAPEven M)
  let mU1 := TM2Spec.comp (TM2Spec.pair mU (TM2Spec.const (pairBitEnc forPStEnc unitEnc) natEnc 1)) tmNatAdd
  let mNext := TM2Spec.pair (TM2Spec.comp mSt (TM2Spec.fst nat3Enc nat3Enc))
    (TM2Spec.pair mW₂ (TM2Spec.pair mΔ mU1))
  TM2Spec.pair mRecs mNext

set_option maxHeartbeats 400000 in
private lemma tmGenForPEvenStep_cost (M : MulSpec) (a : ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × Unit) :
    let J := a.1.1.1; let span := a.1.1.2.1; let p := a.1.1.2.2
    let W₂ := a.1.2.1; let Δ₀ := a.1.2.2.1; let u := a.1.2.2.2
    let W := (natEnc J).length + (natEnc span).length + (natEnc p).length +
      (natEnc W₂).length + (natEnc Δ₀).length + (natEnc u).length + 6
    let out := congAPEvenList J span u p W₂ Δ₀
    (tmGenForPEvenStep M).timeOf a ≤
      3 * 10 ^ 23 * W * (mulTimeBound M (8 * W) + W ^ 2) + 2 * 10 ^ 8 * out.length * W ∧
    (tmGenForPEvenStep M).spaceOf a ≤
      600 * mulSpace M (8 * W) + 3 * 10 ^ 8 * W + 1100 * out.length * W := by
  rcases a with ⟨⟨⟨J, span, p⟩, ⟨W₂, Δ₀, u⟩⟩, u0⟩
  cases u0
  set W := (natEnc J).length + (natEnc span).length + (natEnc p).length +
    (natEnc W₂).length + (natEnc Δ₀).length + (natEnc u).length + 6
  set M0 := mulTimeBound M (8 * W)
  set MS := mulSpace M (8 * W)
  set U := W * (M0 + W ^ 2)
  set out := congAPEvenList J span u p W₂ Δ₀
  have hW1 : 6 ≤ W := by dsimp only [W]; omega
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hStL : (forPStEnc ((J, (span, p)), (W₂, (Δ₀, u)))).length ≤ 15 * W := by
    rw [forPStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega
  have hInL : (pairBitEnc forPStEnc unitEnc (((J, (span, p)), (W₂, (Δ₀, u))), ())).length ≤ 35 * W := by
    rw [pairBitEnc_length]; simp only [unitEnc, List.length_nil]; omega
  have hout_bits : (listBitEnc nat2Enc out).length ≤ 25 * out.length * W := by
    set kp := congAPKeyParams J span u p W₂ Δ₀
    have hparB := congAPParams_bound J u p W₂ Δ₀
    have hkey0_L : (natEnc kp.1).length ≤ 3 * W := by
      have h1 : (natEnc (congAPParams J u p W₂ Δ₀).1).length ≤ W + 1 := by
        have hb := natEnc_length_mono hparB.1; have ha := natEnc_length_add_le (max J p) 1
        have hm : (natEnc (max J p)).length ≤ W := by
          rcases le_total J p with h | h
          · rw [max_eq_right h]; dsimp only [W]; omega
          · rw [max_eq_left h]; dsimp only [W]; omega
        rw [natEnc_length_one] at ha; omega
      have := natEnc_length_add_le (((congAPParams J u p W₂ Δ₀).1 - 1) * span) u
      have := natEnc_length_mul_le ((congAPParams J u p W₂ Δ₀).1 - 1) span
      have := natEnc_length_sub_le (congAPParams J u p W₂ Δ₀).1 1
      dsimp only [kp, congAPKeyParams, W] at *; omega
    have hks_L : (natEnc kp.2.1).length ≤ 2 * W := by
      have h1 : (natEnc (congAPParams J u p W₂ Δ₀).2.1).length ≤ W := by
        have hb := natEnc_length_mono hparB.2.1
        rcases le_total p 1 with h | h
        · rw [max_eq_right h, natEnc_length_one] at hb; omega
        · rw [max_eq_left h] at hb; dsimp only [W]; omega
      exact le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
    have hmem : ∀ r ∈ out, (nat2Enc r).length ≤ 12 * W := by
      intro r hr
      have hr' : r ∈ out.reverse := List.mem_reverse.mpr hr
      dsimp only [out, congAPEvenList] at hr'
      rw [(listScanRev_congAPEvenStep kp.2.1 p kp.2.2 kp.1).2, List.mem_map] at hr'
      rcases hr' with ⟨i, hi, rfl⟩
      have hi' : i ≤ J := le_trans (le_of_lt (List.mem_range.mp hi)) hparB.2.2
      have hkL : (natEnc (kp.1 + i * kp.2.1)).length ≤ 5 * W := by
        have := natEnc_length_add_le kp.1 (i * kp.2.1); have := natEnc_length_mul_le i kp.2.1
        have : (natEnc i).length ≤ W := le_trans (natEnc_length_mono hi') (by dsimp only [W]; omega)
        omega
      have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
      have := natEnc_length_mul_le 2 (kp.1 + i * kp.2.1)
      rw [nat2Enc_length]; dsimp only [W] at *; omega
    calc (listBitEnc nat2Enc out).length
        ≤ out.length * (2 * (12 * W) + 2) := listBitEnc_length_le_mul nat2Enc hmem
      _ ≤ out.length * (25 * W) := Nat.mul_le_mul_left out.length (by omega)
      _ = 25 * out.length * W := by ring
  have hu1L : (natEnc (u + 1)).length ≤ W := le_trans (natEnc_length_succ_le u) (by dsimp only [W]; omega)
  have hNextL : (forPStEnc ((J, (span, p)), (W₂, (Δ₀, u + 1)))).length ≤ 18 * W := by
    rw [forPStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [W] at *; omega
  have hSt := fst_cost forPStEnc unitEnc (((J, (span, p)), (W₂, (Δ₀, u))), ()) (l := 20 * W) (by simp only [unitEnc, List.length_nil]; omega)
  have hFst := fst_cost nat3Enc nat3Enc ((J, (span, p)), (W₂, (Δ₀, u))) (l := 12 * W) (by rw [nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega)
  have hSnd := snd_cost nat3Enc nat3Enc ((J, (span, p)), (W₂, (Δ₀, u))) (l := 12 * W) (by rw [nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega)
  have hJ := comp_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hSt
    (comp_cost _ tm3_1 ((J, (span, p)), (W₂, (Δ₀, u))) hFst (tm3_1_cost (J, (span, p)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
      (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 1200 * W) (by omega) (s := 200 * W) (by omega) (by omega))
    (l := 60 * W) (by dsimp only [W]; omega) (t := 4500 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hSpan := comp_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hSt
    (comp_cost _ tm3_2 ((J, (span, p)), (W₂, (Δ₀, u))) hFst (tm3_2_cost (J, (span, p)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
      (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega))
    (l := 60 * W) (by dsimp only [W]; omega) (t := 6500 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hP := comp_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hSt
    (comp_cost _ tm3_3 ((J, (span, p)), (W₂, (Δ₀, u))) hFst (tm3_3_cost (J, (span, p)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
      (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega))
    (l := 60 * W) (by dsimp only [W]; omega) (t := 6500 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hW₂ := comp_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hSt
    (comp_cost _ tm3_1 ((J, (span, p)), (W₂, (Δ₀, u))) hSnd (tm3_1_cost (W₂, (Δ₀, u)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
      (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 1200 * W) (by omega) (s := 200 * W) (by omega) (by omega))
    (l := 60 * W) (by dsimp only [W]; omega) (t := 4500 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hΔ := comp_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hSt
    (comp_cost _ tm3_2 ((J, (span, p)), (W₂, (Δ₀, u))) hSnd (tm3_2_cost (W₂, (Δ₀, u)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
      (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega))
    (l := 60 * W) (by dsimp only [W]; omega) (t := 6500 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hU := comp_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hSt
    (comp_cost _ tm3_3 ((J, (span, p)), (W₂, (Δ₀, u))) hSnd (tm3_3_cost (W₂, (Δ₀, u)) (W := W) (by dsimp only [W]; omega)) (l := 25 * W)
      (by rw [nat3Enc_length]; dsimp only [W]; omega) (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega))
    (l := 60 * W) (by dsimp only [W]; omega) (t := 6500 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hp1 := pair_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hSpan hU (l := 45 * W) (by dsimp only [W]; omega) (t := 30000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hp2 := pair_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hJ hp1 (l := 45 * W)
    (by simp only [nat2Enc_length]; dsimp only [W]; omega)
    (t := 75000 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hp3 := pair_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hW₂ hΔ (l := 45 * W) (by dsimp only [W]; omega) (t := 25000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hp4 := pair_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hP hp3 (l := 45 * W)
    (by simp only [nat2Enc_length]; dsimp only [W]; omega)
    (t := 70000 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hArg := pair_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hp2 hp4 (l := 55 * W)
    (by simp only [nat3Enc_length]; dsimp only [W]; omega)
    (t := 35 * 10 ^ 4 * W) (by omega) (s := 2500 * W) (by omega) (by omega)
  set OW := out.length * W
  have hout_bits' : (listBitEnc nat2Enc out).length ≤ 25 * OW := by
    have : 25 * out.length * W = 25 * OW := by dsimp only [OW]; ring
    omega
  have hAP := tmCongAPEven_cost M ((J, (span, u)), (p, (W₂, Δ₀)))
  dsimp only at hAP
  have hWap : (natEnc J).length + (natEnc span).length + (natEnc u).length +
      (natEnc p).length + (natEnc W₂).length + (natEnc Δ₀).length + 6 = W := by dsimp only [W]; omega
  rw [hWap] at hAP
  have hAP' : (tmCongAPEven M).timeOf ((J, (span, u)), (p, (W₂, Δ₀))) ≤ 5 * 10 ^ 22 * U + 4 * 10 ^ 7 * OW ∧
      (tmCongAPEven M).spaceOf ((J, (span, u)), (p, (W₂, Δ₀))) ≤ 400 * MS + 2 * 10 ^ 8 * W + 800 * OW := by
    have h1 := hAP.1; have h2 := hAP.2
    have hUeq : 5 * 10 ^ 22 * W * (mulTimeBound M (8 * W) + W ^ 2) = 5 * 10 ^ 22 * U := by dsimp only [U, M0]; ring
    have how1 : 4 * 10 ^ 7 * out.length * W = 4 * 10 ^ 7 * OW := by dsimp only [OW]; ring
    have how2 : 800 * out.length * W = 800 * OW := by dsimp only [OW]; ring
    dsimp only [out] at how1 how2
    exact ⟨by linarith [h1, hUeq, how1], by dsimp only [MS]; linarith [h2, how2]⟩
  have hRecs := comp_cost _ (tmCongAPEven M) (((J, (span, p)), (W₂, (Δ₀, u))), ()) hArg hAP' (l := 60 * W + 25 * OW)
    (by simp only [ap6Enc, pairBitEnc_length, unitEnc, List.length_nil]; dsimp only [out, W] at *; omega)
    (t := 11 * 10 ^ 22 * U + 9 * 10 ^ 7 * OW) (by linarith [hW_U, hW1])
    (s := 450 * MS + 25 * 10 ^ 7 * W + 900 * OW) (by linarith [Nat.zero_le MS, hW1]) (by linarith [Nat.zero_le MS, hW1])
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hc1 := const_cost (pairBitEnc forPStEnc unitEnc) natEnc 1 (((J, (span, p)), (W₂, (Δ₀, u))), ()) (l := 40 * W) (by omega)
  have hpU1 := pair_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hU hc1 (l := 45 * W) (by dsimp only [W]; omega) (t := 16000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hU1 := comp_cost _ tmNatAdd (((J, (span, p)), (W₂, (Δ₀, u))), ()) hpU1 ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 45 * W) (by simp only [pairBitEnc_length, forPStEnc, unitEnc, List.length_nil]; dsimp only [W]; omega)
    (t := 38000 * W) (by dsimp only [W]; omega) (s := 1500 * W) (by omega) (by dsimp only [W]; omega)
  have hFstA := comp_cost _ (TM2Spec.fst nat3Enc nat3Enc) (((J, (span, p)), (W₂, (Δ₀, u))), ()) hSt hFst (l := 60 * W)
    (by have h1 : (nat3Enc (J, (span, p))).length ≤ 8 * W := by rw [nat3Enc_length]; dsimp only [W]; omega
        dsimp only [forPStEnc] at hStL; dsimp only; omega) (t := 2500 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hpDU1 := pair_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hΔ hU1 (l := 45 * W) (by dsimp only [W]; omega) (t := 95000 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hpWDU := pair_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hW₂ hpDU1 (l := 50 * W)
    (by simp only [nat2Enc_length]; dsimp only [W]; omega)
    (t := 22 * 10 ^ 4 * W) (by omega) (s := 2500 * W) (by omega) (by omega)
  have hNext := pair_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hFstA hpWDU (l := 60 * W)
    (by simp only [nat3Enc_length]; dsimp only [W]; omega)
    (t := 50 * 10 ^ 4 * W) (by omega) (s := 3500 * W) (by omega) (by omega)
  dsimp only [tmGenForPEvenStep]
  have hmul : 3 * 10 ^ 23 * W * (M0 + W ^ 2) = 3 * 10 ^ 23 * U := by dsimp only [U]; ring
  have how1 : 2 * 10 ^ 8 * out.length * W = 2 * 10 ^ 8 * OW := by dsimp only [OW]; ring
  have how2 : 1100 * out.length * W = 1100 * OW := by dsimp only [OW]; ring
  rw [hmul, how1, how2]
  exact pair_cost _ _ (((J, (span, p)), (W₂, (Δ₀, u))), ()) hRecs hNext (l := 60 * W + 25 * OW) (by dsimp only [out] at *; omega)
    (by linarith [hW_U, hW1])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (8 * W)), hW1])
    (by linarith [Nat.zero_le (mulSpace M (8 * W)), hW1])

attribute [irreducible] tmGenForPEvenStep

/-- `FinTM2` compilation of `genCongRecsForPEven`: `(((J, span), (W₂, Δ₀)), p) ↦ genCongRecsForPEven J span W₂ Δ₀ p`. -/
noncomputable def tmGenCongRecsForPEven (M : MulSpec) :
    TM2Spec (pairBitEnc nat4Enc natEnc) (listBitEnc nat2Enc)
      (fun a => genCongRecsForPEven a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2) :=
  let ea := pairBitEnc nat4Enc natEnc
  let mJ := TM2Spec.comp (TM2Spec.fst nat4Enc natEnc) tm4_1
  let mSpan := TM2Spec.comp (TM2Spec.fst nat4Enc natEnc) tm4_2
  let mW₂ := TM2Spec.comp (TM2Spec.fst nat4Enc natEnc) tm4_3
  let mΔ := TM2Spec.comp (TM2Spec.fst nat4Enc natEnc) tm4_4
  let mP := TM2Spec.snd nat4Enc natEnc
  let mSt0 := TM2Spec.pair (TM2Spec.pair mJ (TM2Spec.pair mSpan mP))
    (TM2Spec.pair mW₂ (TM2Spec.pair mΔ (TM2Spec.const ea natEnc 0)))
  let mUnits := TM2Spec.comp mSpan tmNatToUnits
  let mScan := tmListScanStream (tmGenForPEvenStep M)
  let mPost : TM2Spec (pairBitEnc forPStEnc (listBitEnc unitEnc)) (listBitEnc nat2Enc)
      (fun p => (listScanRev genForPEvenStep p.1 p.2).2) :=
    TM2Spec.comp mScan (TM2Spec.snd forPStEnc (listBitEnc nat2Enc))
  let mRes := TM2Spec.comp (TM2Spec.pair mSt0 mUnits) mPost
  mRes

set_option maxHeartbeats 400000 in
lemma tmGenCongRecsForPEven_cost (M : MulSpec) (a : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) :
    let J := a.1.1.1; let span := a.1.1.2; let W₂ := a.1.2.1; let Δ₀ := a.1.2.2; let p := a.2
    let W := (natEnc J).length + (natEnc span).length + (natEnc W₂).length +
      (natEnc Δ₀).length + (natEnc p).length + 6
    let out := genCongRecsForPEven J span W₂ Δ₀ p
    (tmGenCongRecsForPEven M).timeOf a ≤
      3 * 10 ^ 25 * (span + 1) * W * (mulTimeBound M (16 * W) + W ^ 2) + 5 * 10 ^ 9 * out.length * W ∧
    (tmGenCongRecsForPEven M).spaceOf a ≤
      1200 * mulSpace M (16 * W) + 10 ^ 9 * W + 100 * span * W + 2800 * out.length * W := by
  rcases a with ⟨⟨⟨J, span⟩, ⟨W₂, Δ₀⟩⟩, p⟩
  dsimp only
  set W := (natEnc J).length + (natEnc span).length + (natEnc W₂).length +
    (natEnc Δ₀).length + (natEnc p).length + 6
  set M0 := mulTimeBound M (16 * W)
  set MS := mulSpace M (16 * W)
  set U := W * (M0 + W ^ 2)
  set out := genCongRecsForPEven J span W₂ Δ₀ p
  set st0 : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) := ((J, (span, p)), (W₂, (Δ₀, 0)))
  have hW1 : 6 ≤ W := by dsimp only [W]; omega
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hspan_W : span ≤ span * W := Nat.le_mul_of_pos_right span (by omega)
  have hchunk_bits : ∀ u ≤ span,
      (listBitEnc nat2Enc (congAPEvenList J span u p W₂ Δ₀)).length ≤
        50 * (congAPEvenList J span u p W₂ Δ₀).length * W := by
    intro u hu
    set kp := congAPKeyParams J span u p W₂ Δ₀
    have huL : (natEnc u).length ≤ W := le_trans (natEnc_length_mono hu) (by dsimp only [W]; omega)
    have hparB := congAPParams_bound J u p W₂ Δ₀
    have hkey0_L : (natEnc kp.1).length ≤ 6 * W := by
      have h1 : (natEnc (congAPParams J u p W₂ Δ₀).1).length ≤ W + 1 := by
        have hb := natEnc_length_mono hparB.1; have ha := natEnc_length_add_le (max J p) 1
        have hm : (natEnc (max J p)).length ≤ W := by
          rcases le_total J p with h | h
          · rw [max_eq_right h]; dsimp only [W]; omega
          · rw [max_eq_left h]; dsimp only [W]; omega
        rw [natEnc_length_one] at ha; omega
      have := natEnc_length_add_le (((congAPParams J u p W₂ Δ₀).1 - 1) * span) u
      have := natEnc_length_mul_le ((congAPParams J u p W₂ Δ₀).1 - 1) span
      have := natEnc_length_sub_le (congAPParams J u p W₂ Δ₀).1 1
      dsimp only [kp, congAPKeyParams, W] at *; omega
    have hks_L : (natEnc kp.2.1).length ≤ 2 * W := by
      have h1 : (natEnc (congAPParams J u p W₂ Δ₀).2.1).length ≤ W := by
        have hb := natEnc_length_mono hparB.2.1
        rcases le_total p 1 with h | h
        · rw [max_eq_right h, natEnc_length_one] at hb; omega
        · rw [max_eq_left h] at hb; dsimp only [W]; omega
      exact le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
    have hmem : ∀ r ∈ congAPEvenList J span u p W₂ Δ₀, (nat2Enc r).length ≤ 24 * W := by
      intro r hr
      have hr' : r ∈ (congAPEvenList J span u p W₂ Δ₀).reverse := List.mem_reverse.mpr hr
      dsimp only [congAPEvenList] at hr'
      rw [(listScanRev_congAPEvenStep kp.2.1 p kp.2.2 kp.1).2, List.mem_map] at hr'
      rcases hr' with ⟨i, hi, rfl⟩
      have hi' : i ≤ J := le_trans (le_of_lt (List.mem_range.mp hi)) hparB.2.2
      have hkL : (natEnc (kp.1 + i * kp.2.1)).length ≤ 10 * W := by
        have := natEnc_length_add_le kp.1 (i * kp.2.1); have := natEnc_length_mul_le i kp.2.1
        have : (natEnc i).length ≤ W := le_trans (natEnc_length_mono hi') (by dsimp only [W]; omega)
        omega
      have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
      have := natEnc_length_mul_le 2 (kp.1 + i * kp.2.1)
      rw [nat2Enc_length]; dsimp only [W] at *; omega
    calc (listBitEnc nat2Enc (congAPEvenList J span u p W₂ Δ₀)).length
        ≤ (congAPEvenList J span u p W₂ Δ₀).length * (2 * (24 * W) + 2) := listBitEnc_length_le_mul nat2Enc hmem
      _ ≤ (congAPEvenList J span u p W₂ Δ₀).length * (50 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 50 * (congAPEvenList J span u p W₂ Δ₀).length * W := by ring
  have hout_bits : (listBitEnc nat2Enc out).length ≤ 50 * out.length * W := by
    have hmem : ∀ r ∈ out, (nat2Enc r).length ≤ 24 * W := by
      intro r hr
      rw [(genCongRecsForPEven_perm J span W₂ Δ₀ p).mem_iff, List.mem_map] at hr
      rcases hr with ⟨q, hq, rfl⟩
      unfold genCongRecsForP at hq; rw [List.mem_flatMap] at hq
      rcases hq with ⟨u, hu, hq'⟩
      have hmem2 : (2 * q.1, q.2) ∈ congAPEvenList J span u p W₂ Δ₀ :=
        (congAPEvenList_perm J span u p W₂ Δ₀).mem_iff.mpr (List.mem_map.mpr ⟨q, hq', rfl⟩)
      set kp := congAPKeyParams J span u p W₂ Δ₀
      have hr' : (2 * q.1, q.2) ∈ (congAPEvenList J span u p W₂ Δ₀).reverse := List.mem_reverse.mpr hmem2
      dsimp only [congAPEvenList] at hr'
      rw [(listScanRev_congAPEvenStep kp.2.1 p kp.2.2 kp.1).2, List.mem_map] at hr'
      rcases hr' with ⟨i, hi, heq⟩
      have hparB := congAPParams_bound J u p W₂ Δ₀
      have huL : (natEnc u).length ≤ W := le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp hu))) (by dsimp only [W]; omega)
      have hkey0_L : (natEnc kp.1).length ≤ 6 * W := by
        have h1 : (natEnc (congAPParams J u p W₂ Δ₀).1).length ≤ W + 1 := by
          have hb := natEnc_length_mono hparB.1; have ha := natEnc_length_add_le (max J p) 1
          have hm : (natEnc (max J p)).length ≤ W := by
            rcases le_total J p with h | h
            · rw [max_eq_right h]; dsimp only [W]; omega
            · rw [max_eq_left h]; dsimp only [W]; omega
          rw [natEnc_length_one] at ha; omega
        have := natEnc_length_add_le (((congAPParams J u p W₂ Δ₀).1 - 1) * span) u
        have := natEnc_length_mul_le ((congAPParams J u p W₂ Δ₀).1 - 1) span
        have := natEnc_length_sub_le (congAPParams J u p W₂ Δ₀).1 1
        dsimp only [kp, congAPKeyParams, W] at *; omega
      have hks_L : (natEnc kp.2.1).length ≤ 2 * W := by
        have h1 : (natEnc (congAPParams J u p W₂ Δ₀).2.1).length ≤ W := by
          have hb := natEnc_length_mono hparB.2.1
          rcases le_total p 1 with h | h
          · rw [max_eq_right h, natEnc_length_one] at hb; omega
          · rw [max_eq_left h] at hb; dsimp only [W]; omega
        exact le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
      have hi' : i ≤ J := le_trans (le_of_lt (List.mem_range.mp hi)) hparB.2.2
      have hkL : (natEnc (kp.1 + i * kp.2.1)).length ≤ 10 * W := by
        have := natEnc_length_add_le kp.1 (i * kp.2.1); have := natEnc_length_mul_le i kp.2.1
        have : (natEnc i).length ≤ W := le_trans (natEnc_length_mono hi') (by dsimp only [W]; omega)
        omega
      have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
      have := natEnc_length_mul_le 2 (kp.1 + i * kp.2.1)
      rw [← heq, nat2Enc_length]; dsimp only [W] at *; omega
    calc (listBitEnc nat2Enc out).length
        ≤ out.length * (2 * (24 * W) + 2) := listBitEnc_length_le_mul nat2Enc hmem
      _ ≤ out.length * (50 * W) := Nat.mul_le_mul_left out.length (by omega)
      _ = 50 * out.length * W := by ring
  have hScanT : listScanTime forPStEnc unitEnc nat2Enc genForPEvenStep (tmGenForPEvenStep M).timeOf st0 (List.replicate span ()) ≤
      span * (5 * 10 ^ 24 * U) + 10 ^ 9 * W * out.length := by
    suffices h : ∀ (rem u : ℕ), u + rem = span →
        listScanTime forPStEnc unitEnc nat2Enc genForPEvenStep (tmGenForPEvenStep M).timeOf
          ((J, (span, p)), (W₂, (Δ₀, u))) (List.replicate rem ()) ≤
          rem * (5 * 10 ^ 24 * U) +
            10 ^ 9 * W * (listScanRev genForPEvenStep ((J, (span, p)), (W₂, (Δ₀, u))) (List.replicate rem ())).2.length by
      simpa [st0, out, genCongRecsForPEven] using h span 0 (by omega)
    intro rem
    induction rem with
    | zero => intro u _; simp [listScanTime]
    | succ rem ih =>
      intro u hbound
      have hu_le : u ≤ span := by omega
      have huL : (natEnc u).length ≤ W := le_trans (natEnc_length_mono hu_le) (by dsimp only [W]; omega)
      have hu1L : (natEnc (u + 1)).length ≤ W := le_trans (natEnc_length_mono (show u + 1 ≤ span by omega)) (by dsimp only [W]; omega)
      set s : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) := ((J, (span, p)), (W₂, (Δ₀, u)))
      have hst := tmGenForPEvenStep_cost M (s, ())
      dsimp only at hst
      set Wu := (natEnc J).length + (natEnc span).length + (natEnc p).length +
        (natEnc W₂).length + (natEnc Δ₀).length + (natEnc u).length + 6
      have hWu_le : Wu ≤ 2 * W := by dsimp only [Wu, W]; omega
      have hM_le : mulTimeBound M (8 * Wu) ≤ M0 := mulTimeBound_mono M (by omega)
      have hstep_t : (tmGenForPEvenStep M).timeOf (s, ()) ≤
          24 * 10 ^ 23 * U + 4 * 10 ^ 8 * (congAPEvenList J span u p W₂ Δ₀).length * W := by
        have h1 := hst.1
        have hsq : Wu ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left hWu_le 2
        have hmul1 : Wu * (mulTimeBound M (8 * Wu) + Wu ^ 2) ≤ (2 * W) * (M0 + 4 * W ^ 2) := by
          have : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
          exact Nat.mul_le_mul hWu_le (by omega)
        have hmul2 : (2 * W) * (M0 + 4 * W ^ 2) ≤ 8 * U := by dsimp only [U]; nlinarith only [hW1]
        have h2 : 3 * 10 ^ 23 * Wu * (mulTimeBound M (8 * Wu) + Wu ^ 2) ≤ 24 * 10 ^ 23 * U := by
          calc 3 * 10 ^ 23 * Wu * (mulTimeBound M (8 * Wu) + Wu ^ 2)
              = 3 * 10 ^ 23 * (Wu * (mulTimeBound M (8 * Wu) + Wu ^ 2)) := by ring
            _ ≤ 3 * 10 ^ 23 * (8 * U) := Nat.mul_le_mul_left _ (le_trans hmul1 hmul2)
            _ = 24 * 10 ^ 23 * U := by ring
        have h3 : 2 * 10 ^ 8 * (congAPEvenList J span u p W₂ Δ₀).length * Wu ≤
            4 * 10 ^ 8 * (congAPEvenList J span u p W₂ Δ₀).length * W := by
          calc 2 * 10 ^ 8 * (congAPEvenList J span u p W₂ Δ₀).length * Wu
              ≤ 2 * 10 ^ 8 * (congAPEvenList J span u p W₂ Δ₀).length * (2 * W) := Nat.mul_le_mul_left _ hWu_le
            _ = 4 * 10 ^ 8 * (congAPEvenList J span u p W₂ Δ₀).length * W := by ring
        dsimp only [s] at h1 ⊢; linarith [h1, h2, h3]
      have hsL : (forPStEnc s).length ≤ 25 * W := by
        rw [forPStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [s, W] at *; omega
      have hsL' : (forPStEnc (genForPEvenStep (s, ())).2).length ≤ 25 * W := by
        simp only [genForPEvenStep]; rw [forPStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [s, W] at *; omega
      have hchL := hchunk_bits u hu_le
      have hrest := ih (u + 1) (by omega)
      simp only [List.replicate_succ, listScanTime, listScanRev, genForPEvenStep, List.length_append]
      have hring1 : (rem + 1) * (5 * 10 ^ 24 * U) = 5 * 10 ^ 24 * U + rem * (5 * 10 ^ 24 * U) := by ring
      have hring2 : 10 ^ 9 * W * ((listScanRev genForPEvenStep ((J, (span, p)), (W₂, (Δ₀, u + 1))) (List.replicate rem ())).2.length +
          (congAPEvenList J span u p W₂ Δ₀).length) =
          10 ^ 9 * W * (listScanRev genForPEvenStep ((J, (span, p)), (W₂, (Δ₀, u + 1))) (List.replicate rem ())).2.length +
          10 ^ 9 * (congAPEvenList J span u p W₂ Δ₀).length * W := by ring
      have huL0 : (unitEnc ()).length = 0 := rfl
      rw [hring1, hring2]
      dsimp only [s, genForPEvenStep] at hstep_t hsL hsL'
      linarith [hstep_t, hsL, hsL', hchL, hrest, huL0, hW_U, hW1]
  have hScanS : listScanSpace forPStEnc unitEnc nat2Enc genForPEvenStep (tmGenForPEvenStep M).spaceOf st0 (List.replicate span ()) ≤
      600 * MS + 6 * 10 ^ 8 * W + 2200 * out.length * W := by
    suffices h : ∀ (rem u : ℕ), u + rem = span →
        (listScanRev genForPEvenStep ((J, (span, p)), (W₂, (Δ₀, u))) (List.replicate rem ())).2.length ≤ out.length →
        listScanSpace forPStEnc unitEnc nat2Enc genForPEvenStep (tmGenForPEvenStep M).spaceOf
          ((J, (span, p)), (W₂, (Δ₀, u))) (List.replicate rem ()) ≤
          600 * MS + 6 * 10 ^ 8 * W + 2200 * out.length * W by
      exact h span 0 (by omega) le_rfl
    intro rem
    induction rem with
    | zero =>
      intro u hbound _
      simp only [List.replicate_zero, listScanSpace]
      have huL : (natEnc u).length ≤ W := le_trans (natEnc_length_mono (show u ≤ span by omega)) (by dsimp only [W]; omega)
      have : (forPStEnc ((J, (span, p)), (W₂, (Δ₀, u)))).length ≤ 25 * W := by
        rw [forPStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [W] at *; omega
      linarith [this, Nat.zero_le MS]
    | succ rem ih =>
      intro u hbound hlen_le
      have hu_le : u ≤ span := by omega
      have huL : (natEnc u).length ≤ W := le_trans (natEnc_length_mono hu_le) (by dsimp only [W]; omega)
      have hu1L : (natEnc (u + 1)).length ≤ W := le_trans (natEnc_length_mono (show u + 1 ≤ span by omega)) (by dsimp only [W]; omega)
      set s : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) := ((J, (span, p)), (W₂, (Δ₀, u)))
      have hlen_split : (listScanRev genForPEvenStep s (List.replicate (rem + 1) ())).2.length =
          (listScanRev genForPEvenStep ((J, (span, p)), (W₂, (Δ₀, u + 1))) (List.replicate rem ())).2.length +
            (congAPEvenList J span u p W₂ Δ₀).length := by
        simp [List.replicate_succ, listScanRev, genForPEvenStep, s]
      have hch_le : (congAPEvenList J span u p W₂ Δ₀).length ≤ out.length := by omega
      have hrest_le : (listScanRev genForPEvenStep ((J, (span, p)), (W₂, (Δ₀, u + 1))) (List.replicate rem ())).2.length ≤ out.length := by omega
      have hst := (tmGenForPEvenStep_cost M (s, ())).2
      dsimp only at hst
      set Wu := (natEnc J).length + (natEnc span).length + (natEnc p).length +
        (natEnc W₂).length + (natEnc Δ₀).length + (natEnc u).length + 6
      have hWu_le : Wu ≤ 2 * W := by dsimp only [Wu, W]; omega
      have hMS_le : mulSpace M (8 * Wu) ≤ MS := mulSpace_mono M (by omega)
      have hstep_s : (tmGenForPEvenStep M).spaceOf (s, ()) ≤ 600 * MS + 6 * 10 ^ 8 * W + 2200 * out.length * W := by
        have h1 : 1100 * (congAPEvenList J span u p W₂ Δ₀).length * Wu ≤ 2200 * out.length * W := by
          calc 1100 * (congAPEvenList J span u p W₂ Δ₀).length * Wu
              ≤ 1100 * out.length * (2 * W) := Nat.mul_le_mul (Nat.mul_le_mul_left 1100 hch_le) hWu_le
            _ = 2200 * out.length * W := by ring
        dsimp only [s] at hst ⊢; linarith [hst, hMS_le, hWu_le, h1]
      have hsL : (forPStEnc s).length ≤ 25 * W := by
        rw [forPStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [s, W] at *; omega
      have hsL' : (forPStEnc (genForPEvenStep (s, ())).2).length ≤ 25 * W := by
        simp only [genForPEvenStep]; rw [forPStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [s, W] at *; omega
      have hchL : (listBitEnc nat2Enc (congAPEvenList J span u p W₂ Δ₀)).length ≤ 50 * out.length * W :=
        le_trans (hchunk_bits u hu_le) (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 50 hch_le))
      have hrest := ih (u + 1) (by omega) hrest_le
      simp only [List.replicate_succ, listScanSpace, genForPEvenStep]
      exact max_le (max_le hstep_s (by dsimp only [s, genForPEvenStep] at hsL hsL'; have : (unitEnc ()).length = 0 := rfl; linarith [hsL, hsL', hchL, Nat.zero_le MS, hW1])) hrest
  have hst0L : (forPStEnc st0).length ≤ 25 * W := by
    rw [forPStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length, natEnc_length_zero]; dsimp only [st0, W] at *; omega
  have hstFL : (forPStEnc (listScanRev genForPEvenStep st0 (List.replicate span ())).1).length ≤ 25 * W := by
    rw [(listScanRev_genForPEvenStep J span W₂ Δ₀ p span 0).1]
    rw [zero_add, forPStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only [W]; omega
  have hrepL : (listBitEnc unitEnc (List.replicate span ())).length = 2 * span := listBitEnc_unitEnc_replicate span
  set SW := span * W
  set OW := out.length * W
  have hspan_SW : span ≤ SW := hspan_W
  have hout_bits' : (listBitEnc nat2Enc (listScanRev genForPEvenStep st0 (List.replicate span ())).2).length ≤ 50 * OW := by
    have h1 : (listBitEnc nat2Enc (listScanRev genForPEvenStep st0 (List.replicate span ())).2).length ≤ 50 * out.length * W := hout_bits
    have h2 : 50 * out.length * W = 50 * OW := by dsimp only [OW]; ring
    omega
  have hScan : (tmListScanStream (tmGenForPEvenStep M)).timeOf (st0, List.replicate span ()) ≤
      51 * 10 ^ 23 * (span + 1) * U + 11 * 10 ^ 8 * OW ∧
      (tmListScanStream (tmGenForPEvenStep M)).spaceOf (st0, List.replicate span ()) ≤
      600 * MS + 61 * 10 ^ 7 * W + 10 * SW + 2260 * OW := by
    have ht := tmListScanStream_timeOf_le (tmGenForPEvenStep M) (st0, List.replicate span ()); dsimp only at ht
    have hs := tmListScanStream_spaceOf_le (tmGenForPEvenStep M) (st0, List.replicate span ()); dsimp only at hs
    have hmul1 : span * (5 * 10 ^ 24 * U) ≤ 5 * 10 ^ 24 * (span + 1) * U := by
      have : 5 * 10 ^ 24 * (span + 1) * U = span * (5 * 10 ^ 24 * U) + 5 * 10 ^ 24 * U := by ring
      omega
    have hmul2 : 10 ^ 9 * W * out.length = 10 ^ 9 * OW := by dsimp only [OW]; ring
    have hmul3 : (span + 1) * W ≤ (span + 1) * U := Nat.mul_le_mul_left _ hW_U
    have hmul4 : SW ≤ (span + 1) * W := by dsimp only [SW]; nlinarith only [hW1]
    have hmul5 : 2200 * out.length * W = 2200 * OW := by dsimp only [OW]; ring
    exact ⟨by nlinarith only [ht, hScanT, hst0L, hstFL, hrepL, hspan_SW, hout_bits', hmul1, hmul2, hmul3, hmul4, hW_U, hW1],
           by linarith [hs, hScanS, hst0L, hrepL, hspan_SW, hout_bits', hmul5, hW1]⟩
  have hSnd := snd_cost forPStEnc (listBitEnc nat2Enc) (listScanRev genForPEvenStep st0 (List.replicate span ()))
    (l := 30 * W + 50 * OW) (by omega)
  have hpStRep : (pairBitEnc forPStEnc (listBitEnc unitEnc) (st0, List.replicate span ())).length ≤ 55 * W + 4 * SW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hpScanOut : (pairBitEnc forPStEnc (listBitEnc nat2Enc) (listScanRev genForPEvenStep st0 (List.replicate span ()))).length ≤ 55 * W + 100 * OW := by
    rw [pairBitEnc_length]; omega
  have hPost := comp_cost _ _ (st0, List.replicate span ()) hScan hSnd (l := 120 * W + 10 * SW + 160 * OW)
    (by dsimp only; omega)
    (t := 103 * 10 ^ 23 * (span + 1) * U + 23 * 10 ^ 8 * OW)
    (by have : SW ≤ (span + 1) * U := le_trans (by dsimp only [SW]; nlinarith only [hW1]) (Nat.mul_le_mul_left (span + 1) hW_U)
        nlinarith only [this, hW_U, hW1])
    (s := 600 * MS + 65 * 10 ^ 7 * W + 40 * SW + 2600 * OW) (by linarith [Nat.zero_le MS, hW1]) (by linarith [Nat.zero_le MS, hW1])
  have hInL : (pairBitEnc nat4Enc natEnc (((J, span), (W₂, Δ₀)), p)).length ≤ 30 * W := by
    rw [pairBitEnc_length, nat4Enc_length]; dsimp only [W]; omega
  have hF := fst_cost nat4Enc natEnc (((J, span), (W₂, Δ₀)), p) (l := 20 * W) (by rw [nat4Enc_length]; dsimp only [W]; omega)
  have hP := snd_cost nat4Enc natEnc (((J, span), (W₂, Δ₀)), p) (l := 20 * W) (by rw [nat4Enc_length]; dsimp only [W]; omega)
  have hJ := comp_cost _ tm4_1 (((J, span), (W₂, Δ₀)), p) hF (tm4_1_cost ((J, span), (W₂, Δ₀)) (W := W) (by dsimp only [W]; omega)) (l := 40 * W)
    (by rw [nat4Enc_length]; dsimp only [W]; omega) (t := 2500 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hSp := comp_cost _ tm4_2 (((J, span), (W₂, Δ₀)), p) hF (tm4_2_cost ((J, span), (W₂, Δ₀)) (W := W) (by dsimp only [W]; omega)) (l := 40 * W)
    (by rw [nat4Enc_length]; dsimp only [W]; omega) (t := 2500 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hW2 := comp_cost _ tm4_3 (((J, span), (W₂, Δ₀)), p) hF (tm4_3_cost ((J, span), (W₂, Δ₀)) (W := W) (by dsimp only [W]; omega)) (l := 40 * W)
    (by rw [nat4Enc_length]; dsimp only [W]; omega) (t := 2500 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hD := comp_cost _ tm4_4 (((J, span), (W₂, Δ₀)), p) hF (tm4_4_cost ((J, span), (W₂, Δ₀)) (W := W) (by dsimp only [W]; omega)) (l := 40 * W)
    (by rw [nat4Enc_length]; dsimp only [W]; omega) (t := 2500 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hc0 := const_cost (pairBitEnc nat4Enc natEnc) natEnc 0 (((J, span), (W₂, Δ₀)), p) (l := 35 * W) (by rw [natEnc_length_zero]; omega)
  have hL1 := pair_cost _ _ (((J, span), (W₂, Δ₀)), p) hSp hP (l := 40 * W) (by dsimp only [W]; omega) (t := 8000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hL2 := pair_cost _ _ (((J, span), (W₂, Δ₀)), p) hJ hL1 (l := 45 * W)
    (by simp only [nat2Enc_length]; dsimp only [W]; omega) (t := 24000 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hR1 := pair_cost _ _ (((J, span), (W₂, Δ₀)), p) hD hc0 (l := 40 * W) (by rw [natEnc_length_zero]; dsimp only [W]; omega) (t := 8000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hR2 := pair_cost _ _ (((J, span), (W₂, Δ₀)), p) hW2 hR1 (l := 45 * W)
    (by simp only [nat2Enc_length, natEnc_length_zero]; dsimp only [W]; omega) (t := 24000 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hSt0 := pair_cost _ _ (((J, span), (W₂, Δ₀)), p) hL2 hR2 (l := 60 * W)
    (by simp only [nat3Enc_length, natEnc_length_zero]; dsimp only [W]; omega)
    (t := 10 ^ 5 * W) (by omega) (s := 3000 * W) (by omega) (by omega)
  have htu : tmNatToUnits.timeOf span ≤ 60000 * (span + 1) * W ∧ tmNatToUnits.spaceOf span ≤ 600 * W + 2 * SW := by
    have ht := tmNatToUnits_timeOf_le span
    have hmul := Nat.mul_le_mul_left (26000 * (span + 1)) (show (natEnc span).length + 1 ≤ W by dsimp only [W]; omega)
    have hs := tmNatToUnits_spaceOf_le span
    exact ⟨by nlinarith only [ht, hmul], by dsimp only [SW] at *; omega⟩
  have hUnits := comp_cost _ tmNatToUnits (((J, span), (W₂, Δ₀)), p) hSp htu (l := 40 * W + 2 * SW) (by dsimp only [W]; omega)
    (t := 20 * 10 ^ 4 * (span + 1) * W) (by dsimp only [SW]; nlinarith only [hW1]) (s := 1000 * W + 6 * SW) (by omega) (by omega)
  have hst0L' : (pairBitEnc (pairBitEnc natEnc (pairBitEnc natEnc natEnc))
      (pairBitEnc natEnc (pairBitEnc natEnc natEnc)) ((J, (span, p)), (W₂, (Δ₀, 0)))).length ≤ 25 * W := hst0L
  have hPrep := pair_cost _ _ (((J, span), (W₂, Δ₀)), p) hSt0 hUnits (l := 60 * W + 2 * SW)
    (by dsimp only; omega)
    (t := 10 ^ 6 * (span + 1) * W) (by dsimp only [SW]; nlinarith only [hW1]) (s := 5000 * W + 20 * SW) (by omega) (by omega)
  have hpStRep' : (pairBitEnc (pairBitEnc (pairBitEnc natEnc (pairBitEnc natEnc natEnc))
      (pairBitEnc natEnc (pairBitEnc natEnc natEnc))) (listBitEnc unitEnc)
      (((J, (span, p)), (W₂, (Δ₀, 0))), List.replicate span ())).length ≤ 55 * W + 4 * SW := hpStRep
  dsimp only [tmGenCongRecsForPEven]
  have hmul : 3 * 10 ^ 25 * (span + 1) * W * (M0 + W ^ 2) = 3 * 10 ^ 25 * (span + 1) * U := by dsimp only [U]; ring
  have how1 : 5 * 10 ^ 9 * out.length * W = 5 * 10 ^ 9 * OW := by dsimp only [OW]; ring
  have hsw1 : 100 * span * W = 100 * SW := by dsimp only [SW]; ring
  have how2 : 2800 * out.length * W = 2800 * OW := by dsimp only [OW]; ring
  rw [hmul, how1, hsw1, how2]
  exact comp_cost _ _ (((J, span), (W₂, Δ₀)), p) hPrep hPost (l := 120 * W + 10 * SW + 60 * OW)
    (by dsimp only [st0] at hout_bits'; dsimp only; omega)
    (by have h1 : (span + 1) * W ≤ (span + 1) * U := Nat.mul_le_mul_left _ hW_U
        have h2 : SW ≤ (span + 1) * W := by dsimp only [SW]; nlinarith only [hW1]
        nlinarith only [h1, h2, hW_U, hW1])
    (by linarith [Nat.zero_le MS, Nat.zero_le SW, Nat.zero_le OW, hW1])
    (by linarith [Nat.zero_le MS, Nat.zero_le SW, Nat.zero_le OW, hW1])

attribute [irreducible] tmGenCongRecsForPEven

/-- `FinTM2` step for `genAllPrimesEvenStep`. -/
private noncomputable def tmGenAllPrimesEvenStep (M : MulSpec) :
    TM2Spec (pairBitEnc nat4Enc natEnc) (pairBitEnc (listBitEnc nat2Enc) nat4Enc) genAllPrimesEvenStep :=
  TM2Spec.pair (tmGenCongRecsForPEven M) (TM2Spec.fst nat4Enc natEnc)

/-- `FinTM2` compilation of `genCongRecsEven`: `(((J, span), (W₂, Δ₀)), primes) ↦ genCongRecsEven J span W₂ Δ₀ primes`. -/
noncomputable def tmGenCongRecsEven (M : MulSpec) :
    TM2Spec (pairBitEnc nat4Enc (listBitEnc natEnc)) (listBitEnc nat2Enc)
      (fun a => genCongRecsEven a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2) :=
  TM2Spec.comp (tmListScanStream (tmGenAllPrimesEvenStep M)) (TM2Spec.snd nat4Enc (listBitEnc nat2Enc))

lemma tmGenCongRecsEven_cost (M : MulSpec) (a : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ)
    {W : ℕ}
    (hW : (natEnc a.1.1.1).length + (natEnc a.1.1.2).length + (natEnc a.1.2.1).length +
      (natEnc a.1.2.2).length + 6 ≤ W)
    (hpW : ∀ p ∈ a.2, (natEnc p).length ≤ W)
    (hpr : ∀ p ∈ a.2, p.Prime) :
    let span := a.1.1.2; let primes := a.2
    let out := genCongRecsEven a.1.1.1 span a.1.2.1 a.1.2.2 primes
    (tmGenCongRecsEven M).timeOf a ≤
      5 * 10 ^ 27 * (primes.length + 1) * (span + 1) * W * (mulTimeBound M (32 * W) + W ^ 2) +
        10 ^ 11 * out.length * W ∧
    (tmGenCongRecsEven M).spaceOf a ≤
      3000 * mulSpace M (32 * W) + 3 * 10 ^ 9 * W +
        500 * (primes.length + span + 1) * W + 8500 * out.length * W := by
  rcases a with ⟨⟨⟨J, span⟩, ⟨W₂, Δ₀⟩⟩, primes⟩
  dsimp only at hW hpW hpr ⊢
  set M0 := mulTimeBound M (32 * W)
  set MS := mulSpace M (32 * W)
  set U := W * (M0 + W ^ 2)
  set out := genCongRecsEven J span W₂ Δ₀ primes
  have hW1 : 6 ≤ W := by omega
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hstL : (nat4Enc ((J, span), (W₂, Δ₀))).length ≤ 10 * W := by rw [nat4Enc_length]; dsimp only; omega
  have hprL' : (listBitEnc natEnc primes).length ≤ 3 * primes.length * W := by
    calc (listBitEnc natEnc primes).length ≤ primes.length * (2 * W + 2) := listBitEnc_length_le_mul natEnc hpW
      _ ≤ primes.length * (3 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * primes.length * W := by ring
  have hkey_bits : ∀ (xs : List ℕ), (∀ p ∈ xs, (natEnc p).length ≤ W) → (∀ p ∈ xs, p.Prime) →
      (listBitEnc nat2Enc (genCongRecsEven J span W₂ Δ₀ xs)).length ≤
        20 * (genCongRecsEven J span W₂ Δ₀ xs).length * W := by
    intro xs hxsW hxsP
    have hmem : ∀ r ∈ genCongRecsEven J span W₂ Δ₀ xs, (nat2Enc r).length ≤ 9 * W := by
      intro r hr
      have hkd := mem_genCongRecsEven_key_le hr hxsP
      have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
      have hkL : (natEnc r.1).length ≤ 3 * W := by
        have := natEnc_length_mono hkd.1; have := natEnc_length_mul_le 2 (J * span)
        have := natEnc_length_mul_le J span; omega
      have hpL : (natEnc r.2).length ≤ W := hxsW r.2 hkd.2
      rw [nat2Enc_length]; omega
    calc (listBitEnc nat2Enc (genCongRecsEven J span W₂ Δ₀ xs)).length
        ≤ (genCongRecsEven J span W₂ Δ₀ xs).length * (2 * (9 * W) + 2) := listBitEnc_length_le_mul nat2Enc hmem
      _ ≤ (genCongRecsEven J span W₂ Δ₀ xs).length * (20 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 20 * (genCongRecsEven J span W₂ Δ₀ xs).length * W := by ring
  have hout_bits : (listBitEnc nat2Enc out).length ≤ 20 * out.length * W := hkey_bits primes hpW hpr
  have hchunk_bits : ∀ p ∈ primes,
      (listBitEnc nat2Enc (genCongRecsForPEven J span W₂ Δ₀ p)).length ≤
        20 * (genCongRecsForPEven J span W₂ Δ₀ p).length * W := fun p hp => by
    have hmem : ∀ r ∈ genCongRecsForPEven J span W₂ Δ₀ p, (nat2Enc r).length ≤ 9 * W := by
      intro r hr
      have hr2 : r ∈ genCongRecsEven J span W₂ Δ₀ [p] := by
        unfold genCongRecsEven; simp [listScanRev, genAllPrimesEvenStep, hr]
      have hkd := mem_genCongRecsEven_key_le hr2 (by rintro q hq; rw [List.mem_singleton] at hq; rw [hq]; exact hpr p hp)
      have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
      have hkL : (natEnc r.1).length ≤ 3 * W := by
        have := natEnc_length_mono hkd.1; have := natEnc_length_mul_le 2 (J * span)
        have := natEnc_length_mul_le J span; omega
      have hpL : (natEnc r.2).length ≤ W := by
        have hq := hkd.2; simp only [List.mem_singleton] at hq; rw [hq]; exact hpW p hp
      rw [nat2Enc_length]; omega
    calc (listBitEnc nat2Enc (genCongRecsForPEven J span W₂ Δ₀ p)).length
        ≤ (genCongRecsForPEven J span W₂ Δ₀ p).length * (2 * (9 * W) + 2) := listBitEnc_length_le_mul nat2Enc hmem
      _ ≤ (genCongRecsForPEven J span W₂ Δ₀ p).length * (20 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 20 * (genCongRecsForPEven J span W₂ Δ₀ p).length * W := by ring
  have hStep : ∀ p ∈ primes,
      let ch := genCongRecsForPEven J span W₂ Δ₀ p
      (tmGenAllPrimesEvenStep M).timeOf (((J, span), (W₂, Δ₀)), p) ≤
        5 * 10 ^ 26 * (span + 1) * U + 21 * 10 ^ 9 * ch.length * W ∧
      (tmGenAllPrimesEvenStep M).spaceOf (((J, span), (W₂, Δ₀)), p) ≤
        1200 * MS + 21 * 10 ^ 8 * W + 250 * span * W + 5800 * ch.length * W := by
    intro p hp
    set ch := genCongRecsForPEven J span W₂ Δ₀ p
    set CHW := ch.length * W
    set SW := span * W
    have hfp := tmGenCongRecsForPEven_cost M (((J, span), (W₂, Δ₀)), p)
    dsimp only at hfp
    set Wp := (natEnc J).length + (natEnc span).length + (natEnc W₂).length + (natEnc Δ₀).length + (natEnc p).length + 6
    have hWp : Wp ≤ 2 * W := by have := hpW p hp; dsimp only [Wp]; omega
    have hM_le : mulTimeBound M (16 * Wp) ≤ M0 := mulTimeBound_mono M (by omega)
    have hMS_le : mulSpace M (16 * Wp) ≤ MS := mulSpace_mono M (by omega)
    have hfp' : (tmGenCongRecsForPEven M).timeOf (((J, span), (W₂, Δ₀)), p) ≤ 24 * 10 ^ 25 * (span + 1) * U + 10 ^ 10 * CHW ∧
        (tmGenCongRecsForPEven M).spaceOf (((J, span), (W₂, Δ₀)), p) ≤ 1200 * MS + 2 * 10 ^ 9 * W + 200 * SW + 5600 * CHW := by
      have hsq : Wp ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left hWp 2
      have hmul1 : Wp * (mulTimeBound M (16 * Wp) + Wp ^ 2) ≤ (2 * W) * (M0 + 4 * W ^ 2) := by
        have : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
        exact Nat.mul_le_mul hWp (by omega)
      have hmul2 : (2 * W) * (M0 + 4 * W ^ 2) ≤ 8 * U := by dsimp only [U]; nlinarith only [hW1]
      have h2 : 3 * 10 ^ 25 * (span + 1) * Wp * (mulTimeBound M (16 * Wp) + Wp ^ 2) ≤ 24 * 10 ^ 25 * (span + 1) * U := by
        calc _ = 3 * 10 ^ 25 * (span + 1) * (Wp * (mulTimeBound M (16 * Wp) + Wp ^ 2)) := by ring
          _ ≤ 3 * 10 ^ 25 * (span + 1) * (8 * U) := Nat.mul_le_mul_left _ (le_trans hmul1 hmul2)
          _ = 24 * 10 ^ 25 * (span + 1) * U := by ring
      have h3 : 5 * 10 ^ 9 * ch.length * Wp ≤ 10 ^ 10 * CHW := by
        calc 5 * 10 ^ 9 * ch.length * Wp ≤ 5 * 10 ^ 9 * ch.length * (2 * W) := Nat.mul_le_mul_left _ hWp
          _ = 10 ^ 10 * CHW := by dsimp only [CHW]; ring
      have h4 : 100 * span * Wp ≤ 200 * SW := by
        calc 100 * span * Wp ≤ 100 * span * (2 * W) := Nat.mul_le_mul_left _ hWp
          _ = 200 * SW := by dsimp only [SW]; ring
      have h5 : 2800 * ch.length * Wp ≤ 5600 * CHW := by
        calc 2800 * ch.length * Wp ≤ 2800 * ch.length * (2 * W) := Nat.mul_le_mul_left _ hWp
          _ = 5600 * CHW := by dsimp only [CHW]; ring
      exact ⟨by linarith [hfp.1, h2, h3], by linarith [hfp.2, hMS_le, hWp, h4, h5]⟩
    have hf := fst_cost nat4Enc natEnc (((J, span), (W₂, Δ₀)), p) (l := 12 * W) (by dsimp only; have := hpW p hp; omega)
    have hchb : (listBitEnc nat2Enc ch).length ≤ 20 * CHW := by
      have := hchunk_bits p hp; have hmul : 20 * ch.length * W = 20 * CHW := by dsimp only [CHW]; ring
      dsimp only [ch] at *; omega
    have hinL : (pairBitEnc nat4Enc natEnc (((J, span), (W₂, Δ₀)), p)).length ≤ 25 * W := by rw [pairBitEnc_length]; dsimp only; have := hpW p hp; omega
    dsimp only [tmGenAllPrimesEvenStep]
    have hchw1 : 21 * 10 ^ 9 * ch.length * W = 21 * 10 ^ 9 * CHW := by dsimp only [CHW]; ring
    have hsw1 : 250 * span * W = 250 * SW := by dsimp only [SW]; ring
    have hchw2 : 5800 * ch.length * W = 5800 * CHW := by dsimp only [CHW]; ring
    rw [hchw1, hsw1, hchw2]
    exact pair_cost _ _ (((J, span), (W₂, Δ₀)), p) hfp' hf (l := 50 * W + 20 * CHW) (by dsimp only [ch] at *; omega)
      (by nlinarith only [hW_U, hW1]) (by linarith [Nat.zero_le MS, hW1]) (by linarith [Nat.zero_le MS, hW1])
  have hScanT : listScanTime nat4Enc natEnc nat2Enc genAllPrimesEvenStep (tmGenAllPrimesEvenStep M).timeOf ((J, span), (W₂, Δ₀)) primes ≤
      primes.length * (11 * 10 ^ 26 * (span + 1) * U) + 45 * 10 ^ 9 * W * out.length := by
    exact listScanTime_le_additive_mem nat4Enc natEnc nat2Enc genAllPrimesEvenStep (tmGenAllPrimesEvenStep M).timeOf
      (fun s => s = ((J, span), (W₂, Δ₀))) (fun p => p ∈ primes) (11 * 10 ^ 26 * (span + 1) * U) (45 * 10 ^ 9 * W)
      (fun s p hs hp => by
        subst hs; refine ⟨rfl, ?_⟩
        have hst := (hStep p hp).1; have hchb := hchunk_bits p hp; have hpL := hpW p hp
        have hmul : 45 * 10 ^ 9 * W * (genCongRecsForPEven J span W₂ Δ₀ p).length =
            45 * 10 ^ 9 * (genCongRecsForPEven J span W₂ Δ₀ p).length * W := by ring
        have hW_SU : W ≤ (span + 1) * U := le_trans hW_U (Nat.le_mul_of_pos_left U (by omega))
        simp only [genAllPrimesEvenStep]; rw [hmul]; linarith [hst, hchb, hstL, hpL, hW_SU, hW1])
      primes ((J, span), (W₂, Δ₀)) rfl (fun _ hp => hp)
  have hScanS : listScanSpace nat4Enc natEnc nat2Enc genAllPrimesEvenStep (tmGenAllPrimesEvenStep M).spaceOf ((J, span), (W₂, Δ₀)) primes ≤
      1200 * MS + 22 * 10 ^ 8 * W + 250 * span * W + 5800 * out.length * W := by
    have hch_len_le : ∀ p ∈ primes, (genCongRecsForPEven J span W₂ Δ₀ p).length ≤ out.length := by
      intro p hp
      have h1 : (genCongRecsForPEven J span W₂ Δ₀ p).length = (genCongRecsForP J span W₂ Δ₀ p).length := by
        rw [(genCongRecsForPEven_perm J span W₂ Δ₀ p).length_eq, List.length_map]
      have h2 : out.length = (genCongRecs J span W₂ Δ₀ primes).length := by
        rw [(genCongRecsEven_perm J span W₂ Δ₀ primes).length_eq, List.length_map]
      rw [h1, h2]; unfold genCongRecs
      have hsub : ∀ (xs : List ℕ), p ∈ xs → (genCongRecsForP J span W₂ Δ₀ p).length ≤ (xs.flatMap (genCongRecsForP J span W₂ Δ₀)).length := by
        intro xs hpxs
        induction xs with
        | nil => cases hpxs
        | cons q qs ih =>
          simp only [List.flatMap_cons, List.length_append]
          rcases List.mem_cons.mp hpxs with rfl | hq
          · omega
          · have := ih hq; omega
      exact hsub primes hp
    exact listScanSpace_le_mem nat4Enc natEnc nat2Enc genAllPrimesEvenStep (tmGenAllPrimesEvenStep M).spaceOf
      (fun s => s = ((J, span), (W₂, Δ₀))) (fun p => p ∈ primes) (1200 * MS + 22 * 10 ^ 8 * W + 250 * span * W + 5800 * out.length * W)
      (fun s hs => by subst hs; linarith [hstL, Nat.zero_le MS, Nat.zero_le (span * W), Nat.zero_le (out.length * W), hW1])
      (fun s p hs hp => by
        subst hs
        have hst := (hStep p hp).2; have hcl := hch_len_le p hp; have hchb := hchunk_bits p hp; have hpL := hpW p hp
        have hmul1 : 5800 * (genCongRecsForPEven J span W₂ Δ₀ p).length * W ≤ 5800 * out.length * W :=
          Nat.mul_le_mul_right W (Nat.mul_le_mul_left 5800 hcl)
        have hmul2 : 20 * (genCongRecsForPEven J span W₂ Δ₀ p).length * W ≤ 20 * out.length * W :=
          Nat.mul_le_mul_right W (Nat.mul_le_mul_left 20 hcl)
        simp only [genAllPrimesEvenStep]
        exact ⟨trivial, by linarith [hst, hmul1], by linarith [hstL, hpL, hchb, hmul2, Nat.zero_le MS, Nat.zero_le (span * W), Nat.zero_le (out.length * W), hW1]⟩)
      primes ((J, span), (W₂, Δ₀)) rfl (fun _ hp => hp)
  have hstF : (listScanRev genAllPrimesEvenStep ((J, span), (W₂, Δ₀)) primes).1 = ((J, span), (W₂, Δ₀)) :=
    (listScanRev_genAllPrimesEvenStep J span W₂ Δ₀ primes).1
  set OW := out.length * W
  set SW := span * W
  set PW := primes.length * W
  have hout_bits' : (listBitEnc nat2Enc (listScanRev genAllPrimesEvenStep ((J, span), (W₂, Δ₀)) primes).2).length ≤ 20 * OW := by
    have h1 : (listBitEnc nat2Enc (listScanRev genAllPrimesEvenStep ((J, span), (W₂, Δ₀)) primes).2).length ≤ 20 * out.length * W := hout_bits
    have h2 : 20 * out.length * W = 20 * OW := by dsimp only [OW]; ring
    omega
  have hprL'' : (listBitEnc natEnc primes).length ≤ 3 * PW := by
    have : 3 * primes.length * W = 3 * PW := by dsimp only [PW]; ring
    omega
  have hScan : (tmListScanStream (tmGenAllPrimesEvenStep M)).timeOf (((J, span), (W₂, Δ₀)), primes) ≤
      12 * 10 ^ 26 * (primes.length + 1) * (span + 1) * U + 46 * 10 ^ 9 * OW ∧
      (tmListScanStream (tmGenAllPrimesEvenStep M)).spaceOf (((J, span), (W₂, Δ₀)), primes) ≤
      1200 * MS + 23 * 10 ^ 8 * W + 250 * SW + 10 * PW + 5900 * OW := by
    have ht := tmListScanStream_timeOf_le (tmGenAllPrimesEvenStep M) (((J, span), (W₂, Δ₀)), primes); dsimp only at ht
    have hs := tmListScanStream_spaceOf_le (tmGenAllPrimesEvenStep M) (((J, span), (W₂, Δ₀)), primes); dsimp only at hs
    rw [hstF] at ht hs
    have hmul1 : primes.length * (11 * 10 ^ 26 * (span + 1) * U) ≤ 11 * 10 ^ 26 * (primes.length + 1) * (span + 1) * U := by
      have : 11 * 10 ^ 26 * (primes.length + 1) * (span + 1) * U =
          primes.length * (11 * 10 ^ 26 * (span + 1) * U) + 11 * 10 ^ 26 * (span + 1) * U := by ring
      omega
    have hmul2 : 45 * 10 ^ 9 * W * out.length = 45 * 10 ^ 9 * OW := by dsimp only [OW]; ring
    have hmul3 : (primes.length + 1) * W ≤ (primes.length + 1) * (span + 1) * U := by
      have h1 : W ≤ (span + 1) * U := le_trans hW_U (Nat.le_mul_of_pos_left U (by omega))
      calc (primes.length + 1) * W ≤ (primes.length + 1) * ((span + 1) * U) := Nat.mul_le_mul_left _ h1
        _ = (primes.length + 1) * (span + 1) * U := by ring
    have hmul4 : PW ≤ (primes.length + 1) * W := by dsimp only [PW]; nlinarith only [hW1]
    have hmul5 : 250 * span * W = 250 * SW := by dsimp only [SW]; ring
    have hmul6 : 5800 * out.length * W = 5800 * OW := by dsimp only [OW]; ring
    exact ⟨by nlinarith only [ht, hScanT, hstL, hprL'', hout_bits', hmul1, hmul2, hmul3, hmul4, hW_U, hW1],
           by linarith [hs, hScanS, hstL, hprL'', hout_bits', hmul5, hmul6, hW1]⟩
  have hSnd := snd_cost nat4Enc (listBitEnc nat2Enc) (listScanRev genAllPrimesEvenStep ((J, span), (W₂, Δ₀)) primes)
    (l := 15 * W + 20 * OW) (by rw [hstF]; omega)
  dsimp only [tmGenCongRecsEven]
  have hmul : 5 * 10 ^ 27 * (primes.length + 1) * (span + 1) * W * (M0 + W ^ 2) =
      5 * 10 ^ 27 * (primes.length + 1) * (span + 1) * U := by dsimp only [U]; ring
  have how1 : 10 ^ 11 * out.length * W = 10 ^ 11 * OW := by dsimp only [OW]; ring
  have how2 : 8500 * out.length * W = 8500 * OW := by dsimp only [OW]; ring
  have hps : 500 * (primes.length + span + 1) * W = 500 * PW + 500 * SW + 500 * W := by dsimp only [PW, SW]; ring
  rw [hmul, how1, how2, hps]
  exact comp_cost _ _ (((J, span), (W₂, Δ₀)), primes) hScan hSnd (l := 100 * W + 20 * PW + 70 * OW)
    (by simp only [pairBitEnc_length, hstF]; omega)
    (by have h1 : W ≤ (span + 1) * U := le_trans hW_U (Nat.le_mul_of_pos_left U (by omega))
        have h2 : (primes.length + 1) * W ≤ (primes.length + 1) * (span + 1) * U := by
          calc (primes.length + 1) * W ≤ (primes.length + 1) * ((span + 1) * U) := Nat.mul_le_mul_left _ h1
            _ = (primes.length + 1) * (span + 1) * U := by ring
        have h3 : PW ≤ (primes.length + 1) * W := by dsimp only [PW]; nlinarith only [hW1]
        nlinarith only [h2, h3, hW_U, hW1])
    (by linarith [Nat.zero_le MS, hW1]) (by linarith [Nat.zero_le MS, hW1])

attribute [irreducible] tmGenCongRecsEven

/-- `FinTM2` step for `oddSentinelStep`: `(i, ()) ↦ ([(i + i + 1, 0)], i + 1)`. -/
private noncomputable def tmOddSentinelStep :
    TM2Spec (pairBitEnc natEnc unitEnc) (pairBitEnc (listBitEnc nat2Enc) natEnc) oddSentinelStep :=
  let e := pairBitEnc natEnc unitEnc
  let mI := TM2Spec.fst natEnc unitEnc
  let m1 := TM2Spec.const e natEnc 1
  let m0 := TM2Spec.const e natEnc 0
  let m2I := TM2Spec.comp (TM2Spec.pair mI mI) tmNatAdd
  let m2I1 := TM2Spec.comp (TM2Spec.pair m2I m1) tmNatAdd
  let mRec := TM2Spec.comp (TM2Spec.pair m2I1 m0) (tmSingleton nat2Enc)
  let mNext := TM2Spec.comp (TM2Spec.pair mI m1) tmNatAdd
  TM2Spec.pair mRec mNext

private lemma tmOddSentinelStep_cost (a : ℕ × Unit) :
    let W := (natEnc a.1).length + 2
    tmOddSentinelStep.timeOf a ≤ 10 ^ 5 * W ∧
    tmOddSentinelStep.spaceOf a ≤ 2000 * W := by
  rcases a with ⟨i, u0⟩
  cases u0
  set W := (natEnc i).length + 2
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hInL : (pairBitEnc natEnc unitEnc (i, ())).length ≤ 3 * W := by
    rw [pairBitEnc_length]; simp only [unitEnc, List.length_nil]; dsimp only [W]; omega
  have h2iL : (natEnc (i + i)).length ≤ W := le_trans (natEnc_length_add_le i i) (by dsimp only [W]; omega)
  have h2i1L : (natEnc (i + i + 1)).length ≤ W + 1 := le_trans (natEnc_length_add_le (i + i) 1) (by omega)
  have hi1L : (natEnc (i + 1)).length ≤ W := le_trans (natEnc_length_succ_le i) (by dsimp only [W]; omega)
  have hI := fst_cost natEnc unitEnc (i, ()) (l := 2 * W) (by simp only [unitEnc, List.length_nil]; dsimp only [W]; omega)
  have h1 := const_cost (pairBitEnc natEnc unitEnc) natEnc 1 (i, ()) (l := 4 * W) (by omega)
  have h0 := const_cost (pairBitEnc natEnc unitEnc) natEnc 0 (i, ()) (l := 4 * W) (by omega)
  have hp2I := pair_cost _ _ (i, ()) hI hI (l := 10 * W) (by dsimp only [W]; omega) (t := 400 * W) (by omega) (s := 60 * W) (by omega) (by omega)
  have h2I := comp_cost _ tmNatAdd (i, ()) hp2I ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 10 * W) (by simp only [pairBitEnc_length, unitEnc, List.length_nil]; dsimp only [W]; omega)
    (t := 1200 * W) (by dsimp only [W]; omega) (s := 100 * W) (by omega) (by dsimp only [W]; omega)
  have hp2I1 := pair_cost _ _ (i, ()) h2I h1 (l := 10 * W) (by dsimp only; omega) (t := 3000 * W) (by omega) (s := 160 * W) (by omega) (by omega)
  have h2I1 := comp_cost _ tmNatAdd (i, ()) hp2I1 ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 10 * W) (by simp only [pairBitEnc_length, unitEnc, List.length_nil]; dsimp only [W]; omega)
    (t := 7000 * W) (by dsimp only [W]; omega) (s := 250 * W) (by omega) (by dsimp only [W]; omega)
  have hpRec := pair_cost _ _ (i, ()) h2I1 h0 (l := 10 * W) (by dsimp only; omega) (t := 15000 * W) (by omega) (s := 350 * W) (by omega) (by omega)
  have hrL : (nat2Enc (i + i + 1, 0)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hlistL : (listBitEnc nat2Enc [(i + i + 1, 0)]).length ≤ 10 * W := by
    have hnil : (listBitEnc nat2Enc []).length = 0 := rfl
    rw [listBitEnc_cons_length, hnil]; omega
  have hRec := comp_cost _ (tmSingleton nat2Enc) (i, ()) hpRec (tmSingleton_cost nat2Enc (i + i + 1, 0))
    (l := 20 * W) (by simp only [pairBitEnc_length, unitEnc, List.length_nil]; dsimp only [W]; omega)
    (t := 34000 * W) (by omega) (s := 700 * W) (by omega) (by omega)
  have hpN := pair_cost _ _ (i, ()) hI h1 (l := 10 * W) (by dsimp only [W]; omega) (t := 500 * W) (by omega) (s := 80 * W) (by omega) (by omega)
  have hNext := comp_cost _ tmNatAdd (i, ()) hpN ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 10 * W) (by simp only [pairBitEnc_length, unitEnc, List.length_nil]; dsimp only [W]; omega)
    (t := 1500 * W) (by dsimp only [W]; omega) (s := 120 * W) (by omega) (by dsimp only [W]; omega)
  dsimp only [tmOddSentinelStep]
  exact pair_cost _ _ (i, ()) hRec hNext (l := 20 * W) (by dsimp only; omega) (by omega) (by omega) (by omega)

attribute [irreducible] tmOddSentinelStep

/-- `FinTM2` compilation of `oddSentinels`: `K ↦ oddSentinels K`. -/
noncomputable def tmOddSentinels : TM2Spec natEnc (listBitEnc nat2Enc) oddSentinels :=
  let mPrep := TM2Spec.pair (TM2Spec.const natEnc natEnc 0) tmNatToUnits
  let mPost : TM2Spec (pairBitEnc natEnc (listBitEnc unitEnc)) (listBitEnc nat2Enc)
      (fun p => (listScanRev oddSentinelStep p.1 p.2).2) :=
    TM2Spec.comp (tmListScanStream tmOddSentinelStep) (TM2Spec.snd natEnc (listBitEnc nat2Enc))
  let mRes := TM2Spec.comp mPrep mPost
  mRes

lemma tmOddSentinels_cost (K : ℕ) :
    let W := (natEnc K).length + 2
    tmOddSentinels.timeOf K ≤ 3 * 10 ^ 6 * (K + 1) * W ∧
    tmOddSentinels.spaceOf K ≤ 5000 * W + 300 * K * W := by
  set W := (natEnc K).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hK_KW : K ≤ K * W := Nat.le_mul_of_pos_right K (by omega)
  have hrepL : (listBitEnc unitEnc (List.replicate K ())).length = 2 * K := listBitEnc_unitEnc_replicate K
  have hout_bits : (listBitEnc nat2Enc (oddSentinels K)).length ≤ 10 * K * W := by
    have hmem : ∀ r ∈ oddSentinels K, (nat2Enc r).length ≤ 4 * W := by
      intro r hr
      have hb := mem_oddSentinels_key_le hr
      have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
      have h1L : (natEnc 1).length = 1 := natEnc_length_one
      have h0L : (natEnc 0).length = 0 := natEnc_length_zero
      have hkL : (natEnc r.1).length ≤ W + 1 := by
        have := natEnc_length_mono hb.1; have := natEnc_length_add_le (2 * K) 1
        have := natEnc_length_mul_le 2 K; dsimp only [W] at *; omega
      rw [nat2Enc_length, hb.2, h0L]; omega
    have hle := listBitEnc_length_le_mul nat2Enc hmem
    rw [oddSentinels_length] at hle
    calc (listBitEnc nat2Enc (oddSentinels K)).length ≤ K * (2 * (4 * W) + 2) := hle
      _ ≤ K * (10 * W) := Nat.mul_le_mul_left K (by omega)
      _ = 10 * K * W := by ring
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hScanT : listScanTime natEnc unitEnc nat2Enc oddSentinelStep tmOddSentinelStep.timeOf 0 (List.replicate K ()) ≤
      K * (220000 * W) := by
    have h := listScanTime_le_indexed natEnc unitEnc nat2Enc oddSentinelStep tmOddSentinelStep.timeOf
      (fun rem i => i + rem = K) (220000 * W)
      (fun k i x hi => by
        refine ⟨by simp only [oddSentinelStep]; omega, ?_⟩
        have hiL : (natEnc i).length + 2 ≤ W := by
          have := natEnc_length_mono (show i ≤ K by omega); dsimp only [W]; omega
        have hi1L : (natEnc (i + 1)).length + 2 ≤ W := by
          have := natEnc_length_mono (show i + 1 ≤ K by omega); dsimp only [W]; omega
        have hst := (tmOddSentinelStep_cost (i, x)).1; dsimp only at hst
        have h2iL : (natEnc (i + i)).length ≤ W := le_trans (natEnc_length_add_le i i) (by omega)
        have h2i1L : (natEnc (i + i + 1)).length ≤ W + 1 := le_trans (natEnc_length_add_le (i + i) 1) (by omega)
        have hrL : (listBitEnc nat2Enc (oddSentinelStep (i, x)).1).length ≤ 15 * W := by
          dsimp only [oddSentinelStep]
          have hnil : (listBitEnc nat2Enc []).length = 0 := rfl
          rw [listBitEnc_cons_length, hnil, nat2Enc_length]; dsimp only; rw [h0L]
          omega
        have huL : (unitEnc x).length = 0 := rfl
        have hnextL : (natEnc (oddSentinelStep (i, x)).2).length ≤ W := by dsimp only [oddSentinelStep]; omega
        omega)
      (List.replicate K ()) 0 (by rw [List.length_replicate]; omega)
    rwa [List.length_replicate] at h
  have hScanS : listScanSpace natEnc unitEnc nat2Enc oddSentinelStep tmOddSentinelStep.spaceOf 0 (List.replicate K ()) ≤
      4000 * W := by
    exact listScanSpace_le_indexed natEnc unitEnc nat2Enc oddSentinelStep tmOddSentinelStep.spaceOf
      (fun rem i => i + rem = K) (4000 * W)
      (fun i hi => by have := le_trans (natEnc_length_mono (show i ≤ K by omega)) (show (natEnc K).length ≤ W by dsimp only [W]; omega); omega)
      (fun k i x hi => by
        refine ⟨by simp only [oddSentinelStep]; omega, ?_, ?_⟩
        · have hiL : (natEnc i).length + 2 ≤ W := by
            have := natEnc_length_mono (show i ≤ K by omega); dsimp only [W]; omega
          have hst := (tmOddSentinelStep_cost (i, x)).2; dsimp only at hst; omega
        · have hiL : (natEnc i).length + 2 ≤ W := by
            have := natEnc_length_mono (show i ≤ K by omega); dsimp only [W]; omega
          have hi1L : (natEnc (i + 1)).length + 2 ≤ W := by
            have := natEnc_length_mono (show i + 1 ≤ K by omega); dsimp only [W]; omega
          have h2iL : (natEnc (i + i)).length ≤ W := le_trans (natEnc_length_add_le i i) (by omega)
          have h2i1L : (natEnc (i + i + 1)).length ≤ W + 1 := le_trans (natEnc_length_add_le (i + i) 1) (by omega)
          have hrL : (listBitEnc nat2Enc (oddSentinelStep (i, x)).1).length ≤ 15 * W := by
            dsimp only [oddSentinelStep]
            have hnil : (listBitEnc nat2Enc []).length = 0 := rfl
            rw [listBitEnc_cons_length, hnil, nat2Enc_length]; dsimp only; rw [h0L]
            omega
          have huL : (unitEnc x).length = 0 := rfl
          have hnextL : (natEnc (oddSentinelStep (i, x)).2).length ≤ W := by dsimp only [oddSentinelStep]; omega
          omega)
      (List.replicate K ()) 0 (by rw [List.length_replicate]; omega)
  have hstF : (listScanRev oddSentinelStep 0 (List.replicate K ())).1 = K := by
    simpa using (listScanRev_oddSentinelStep K 0).1
  set KW := K * W
  have hK_le_KW : K ≤ KW := hK_KW
  have hout_bits' : (listBitEnc nat2Enc (listScanRev oddSentinelStep 0 (List.replicate K ())).2).length ≤ 10 * KW := by
    have h1 : (listBitEnc nat2Enc (listScanRev oddSentinelStep 0 (List.replicate K ())).2).length ≤ 10 * K * W := hout_bits
    have h2 : 10 * K * W = 10 * KW := by dsimp only [KW]; ring
    omega
  have hScan : (tmListScanStream tmOddSentinelStep).timeOf (0, List.replicate K ()) ≤ 250000 * KW + 250000 * W ∧
      (tmListScanStream tmOddSentinelStep).spaceOf (0, List.replicate K ()) ≤ 4200 * W + 20 * KW := by
    have ht := tmListScanStream_timeOf_le tmOddSentinelStep (0, List.replicate K ()); dsimp only at ht
    have hs := tmListScanStream_spaceOf_le tmOddSentinelStep (0, List.replicate K ()); dsimp only at hs
    rw [hstF, natEnc_length_zero] at ht hs
    have hmul : K * (220000 * W) = 220000 * KW := by dsimp only [KW]; ring
    have hKW_L : (natEnc K).length ≤ W := by dsimp only [W]; omega
    omega
  have hSnd := snd_cost natEnc (listBitEnc nat2Enc) (listScanRev oddSentinelStep 0 (List.replicate K ()))
    (l := 10 * W + 10 * KW) (by rw [hstF]; dsimp only [W]; omega)
  have hPost := comp_cost _ _ (0, List.replicate K ()) hScan hSnd (l := 20 * W + 35 * KW)
    (by simp only [pairBitEnc_length, natEnc_length_zero, hstF]; dsimp only [W]; omega)
    (t := 600000 * KW + 600000 * W) (by omega) (s := 4400 * W + 180 * KW) (by omega) (by omega)
  have hc0 := const_cost natEnc natEnc 0 K (l := 2 * W) (by rw [natEnc_length_zero]; dsimp only [W]; omega)
  have htu : tmNatToUnits.timeOf K ≤ 26000 * KW + 26000 * W ∧ tmNatToUnits.spaceOf K ≤ 600 * W + 2 * KW := by
    have ht := tmNatToUnits_timeOf_le K
    have hmul := Nat.mul_le_mul_left (26000 * (K + 1)) (show (natEnc K).length + 1 ≤ W by dsimp only [W]; omega)
    have hring : 26000 * (K + 1) * W = 26000 * KW + 26000 * W := by dsimp only [KW]; ring
    have hs := tmNatToUnits_spaceOf_le K
    exact ⟨by nlinarith only [ht, hmul, hring], by dsimp only [W] at *; omega⟩
  have hPrep := pair_cost _ _ K hc0 htu (l := 10 * W + 2 * KW)
    (by rw [natEnc_length_zero]; dsimp only [W]; omega)
    (t := 100000 * KW + 100000 * W) (by omega) (s := 1000 * W + 15 * KW) (by omega) (by omega)
  dsimp only [tmOddSentinels]
  have ht_eq : 3 * 10 ^ 6 * (K + 1) * W = 3 * 10 ^ 6 * KW + 3 * 10 ^ 6 * W := by dsimp only [KW]; ring
  have hs_eq : 300 * K * W = 300 * KW := by dsimp only [KW]; ring
  rw [ht_eq, hs_eq]
  exact comp_cost _ _ K hPrep hPost (l := 20 * W + 20 * KW)
    (by simp only [pairBitEnc_length, natEnc_length_zero]; dsimp only [W]; omega)
    (by omega) (by omega) (by omega)

attribute [irreducible] tmOddSentinels

/-- Prep helper: `((n, (W₂, Δ₀)), primes) ↦ (((n / W₂, Δ₀ + Δ₀ + 1), (W₂, Δ₀)), primes)`. -/
private noncomputable def tmSortedEvenOddPrep :
    TM2Spec (pairBitEnc nat3Enc (listBitEnc natEnc)) (pairBitEnc nat4Enc (listBitEnc natEnc))
      (fun a => (((a.1.1 / a.1.2.1, a.1.2.2 + a.1.2.2 + 1), (a.1.2.1, a.1.2.2)), a.2)) :=
  let ea := pairBitEnc nat3Enc (listBitEnc natEnc)
  let mN := TM2Spec.comp (TM2Spec.fst nat3Enc (listBitEnc natEnc)) tm3_1
  let mW₂ := TM2Spec.comp (TM2Spec.fst nat3Enc (listBitEnc natEnc)) tm3_2
  let mΔ := TM2Spec.comp (TM2Spec.fst nat3Enc (listBitEnc natEnc)) tm3_3
  let mPr := TM2Spec.snd nat3Enc (listBitEnc natEnc)
  let mJ := TM2Spec.comp (TM2Spec.pair mN mW₂) tmNatDiv
  let m2Δ := TM2Spec.comp (TM2Spec.pair mΔ mΔ) tmNatAdd
  let mSpan := TM2Spec.comp (TM2Spec.pair m2Δ (TM2Spec.const ea natEnc 1)) tmNatAdd
  TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mJ mSpan) (TM2Spec.pair mW₂ mΔ)) mPr

private lemma tmSortedEvenOddPrep_cost (a : (ℕ × (ℕ × ℕ)) × List ℕ)
    (hpLe : ∀ p ∈ a.2, p ≤ a.1.1) :
    let n := a.1.1; let W₂ := a.1.2.1; let Δ₀ := a.1.2.2; let primes := a.2
    let W := (natEnc n).length + (natEnc W₂).length + (natEnc Δ₀).length + 6
    tmSortedEvenOddPrep.timeOf a ≤ 25 * 10 ^ 9 * W ^ 2 + 30 * 10 ^ 4 * primes.length * W ∧
    tmSortedEvenOddPrep.spaceOf a ≤ 25 * 10 ^ 4 * W + 700 * primes.length * W := by
  rcases a with ⟨⟨n, W₂, Δ₀⟩, primes⟩
  dsimp only at hpLe ⊢
  set J := n / W₂
  set span := Δ₀ + Δ₀ + 1
  set W := (natEnc n).length + (natEnc W₂).length + (natEnc Δ₀).length + 6
  set PW := primes.length * W
  have hW1 : 6 ≤ W := by dsimp only [W]; omega
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hJ_L : (natEnc J).length ≤ W := le_trans (natEnc_length_div_le n W₂) (by dsimp only [W]; omega)
  have h2Δ_L : (natEnc (Δ₀ + Δ₀)).length ≤ W := le_trans (natEnc_length_add_le Δ₀ Δ₀) (by dsimp only [W]; omega)
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hspan_L : (natEnc span).length ≤ W + 1 := by
    dsimp only [span]; have := natEnc_length_add_le (Δ₀ + Δ₀) 1; omega
  have hpW : ∀ p ∈ primes, (natEnc p).length ≤ W := fun p hp =>
    le_trans (natEnc_length_mono (hpLe p hp)) (by dsimp only [W]; omega)
  have hprL : (listBitEnc natEnc primes).length ≤ 3 * PW := by
    calc (listBitEnc natEnc primes).length ≤ primes.length * (2 * W + 2) := listBitEnc_length_le_mul natEnc hpW
      _ ≤ primes.length * (3 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * PW := by dsimp only [PW]; ring
  have hInL : (pairBitEnc nat3Enc (listBitEnc natEnc) ((n, (W₂, Δ₀)), primes)).length ≤ 15 * W + 6 * PW := by
    rw [pairBitEnc_length]; dsimp only; rw [nat3Enc_length]; dsimp only [W]; omega
  have hFst := fst_cost nat3Enc (listBitEnc natEnc) ((n, (W₂, Δ₀)), primes) (l := 10 * W + 4 * PW)
    (by dsimp only; rw [nat3Enc_length]; dsimp only [W]; omega)
  have hPr := snd_cost nat3Enc (listBitEnc natEnc) ((n, (W₂, Δ₀)), primes) (l := 10 * W + 4 * PW)
    (by dsimp only; rw [nat3Enc_length]; dsimp only [W]; omega)
  have hN := comp_cost _ tm3_1 ((n, (W₂, Δ₀)), primes) hFst (tm3_1_cost (n, (W₂, Δ₀)) (W := W) (by dsimp only [W]; omega))
    (l := 25 * W + 8 * PW) (by dsimp only; rw [nat3Enc_length]; dsimp only [W]; omega)
    (t := 1200 * W + 300 * PW) (by omega) (s := 150 * W + 60 * PW) (by omega) (by omega)
  have hW₂ := comp_cost _ tm3_2 ((n, (W₂, Δ₀)), primes) hFst (tm3_2_cost (n, (W₂, Δ₀)) (W := W) (by dsimp only [W]; omega))
    (l := 25 * W + 8 * PW) (by dsimp only; rw [nat3Enc_length]; dsimp only [W]; omega)
    (t := 2000 * W + 300 * PW) (by omega) (s := 250 * W + 60 * PW) (by omega) (by omega)
  have hΔ := comp_cost _ tm3_3 ((n, (W₂, Δ₀)), primes) hFst (tm3_3_cost (n, (W₂, Δ₀)) (W := W) (by dsimp only [W]; omega))
    (l := 25 * W + 8 * PW) (by dsimp only; rw [nat3Enc_length]; dsimp only [W]; omega)
    (t := 2000 * W + 300 * PW) (by omega) (s := 250 * W + 60 * PW) (by omega) (by omega)
  have hpNW := pair_cost _ _ ((n, (W₂, Δ₀)), primes) hN hW₂ (l := 25 * W + 8 * PW) (by dsimp only [W]; omega)
    (t := 7500 * W + 1500 * PW) (by omega) (s := 400 * W + 100 * PW) (by omega) (by omega)
  have hdt : tmNatDiv.timeOf (n, W₂) ≤ 6 * 10 ^ 8 * W ^ 2 := by
    have := tmNatDiv_timeOf_le (n, W₂); dsimp only at this
    have hsq : ((natEnc n).length + (natEnc W₂).length + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [this, hsq, hW_W2, hW1]
  have hds : tmNatDiv.spaceOf (n, W₂) ≤ 50000 * W := by have := tmNatDiv_spaceOf_le (n, W₂); dsimp only [W] at this ⊢; omega
  have hpNW_L : (pairBitEnc natEnc natEnc (n, W₂)).length ≤ 3 * W := by rw [pairBitEnc_length]; dsimp only [W]; omega
  have hJ := comp_cost _ tmNatDiv ((n, (W₂, Δ₀)), primes) hpNW ⟨hdt, hds⟩ (l := 30 * W + 8 * PW)
    (by dsimp only [J] at hJ_L ⊢; have h2 : (nat2Enc (n, W₂)).length ≤ 3 * W := hpNW_L; omega)
    (t := 2 * 10 ^ 9 * W ^ 2 + 4000 * PW) (by nlinarith only [hW_W2])
    (s := 10 ^ 5 * W + 150 * PW) (by omega) (by omega)
  have hp2Δ := pair_cost _ _ ((n, (W₂, Δ₀)), primes) hΔ hΔ (l := 25 * W + 8 * PW) (by dsimp only [W]; omega)
    (t := 10000 * W + 1500 * PW) (by omega) (s := 500 * W + 100 * PW) (by omega) (by omega)
  have hp2Δ_L : (pairBitEnc natEnc natEnc (Δ₀, Δ₀)).length ≤ 3 * W := by rw [pairBitEnc_length]; dsimp only [W]; omega
  have h2Δ := comp_cost _ tmNatAdd ((n, (W₂, Δ₀)), primes) hp2Δ ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 30 * W + 8 * PW) (by dsimp only [W]; omega)
    (t := 22000 * W + 3500 * PW) (by dsimp only [W]; omega) (s := 700 * W + 140 * PW) (by omega) (by dsimp only [W]; omega)
  have hc1 := const_cost (pairBitEnc nat3Enc (listBitEnc natEnc)) natEnc 1 ((n, (W₂, Δ₀)), primes) (l := 20 * W + 8 * PW) (by omega)
  have hpSp := pair_cost _ _ ((n, (W₂, Δ₀)), primes) h2Δ hc1 (l := 30 * W + 8 * PW) (by dsimp only; omega)
    (t := 46000 * W + 8000 * PW) (by omega) (s := 1000 * W + 200 * PW) (by omega) (by omega)
  have hpSp_L : (pairBitEnc natEnc natEnc (Δ₀ + Δ₀, 1)).length ≤ 4 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hSpan := comp_cost _ tmNatAdd ((n, (W₂, Δ₀)), primes) hpSp ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    (l := 30 * W + 8 * PW) (by dsimp only [span] at hspan_L ⊢; omega)
    (t := 10 ^ 5 * W + 18000 * PW) (by dsimp only [W]; omega) (s := 1500 * W + 260 * PW) (by omega) (by dsimp only [W]; omega)
  have hpJS := pair_cost _ _ ((n, (W₂, Δ₀)), primes) hJ hSpan (l := 30 * W + 8 * PW) (by dsimp only [J, span] at hJ_L hspan_L ⊢; omega)
    (t := 5 * 10 ^ 9 * W ^ 2 + 50000 * PW) (by nlinarith only [hW_W2])
    (s := 15 * 10 ^ 4 * W + 400 * PW) (by omega) (by omega)
  have hpWD := pair_cost _ _ ((n, (W₂, Δ₀)), primes) hW₂ hΔ (l := 30 * W + 8 * PW) (by dsimp only [W]; omega)
    (t := 10000 * W + 1500 * PW) (by omega) (s := 600 * W + 150 * PW) (by omega) (by omega)
  have hJS_L : (pairBitEnc natEnc natEnc (J, span)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hWD_L : (pairBitEnc natEnc natEnc (W₂, Δ₀)).length ≤ 3 * W := by rw [pairBitEnc_length]; dsimp only [W]; omega
  have hp4 := pair_cost _ _ ((n, (W₂, Δ₀)), primes) hpJS hpWD (l := 40 * W + 8 * PW)
    (by dsimp only [J, span] at hJS_L ⊢; omega)
    (t := 11 * 10 ^ 9 * W ^ 2 + 12 * 10 ^ 4 * PW) (by nlinarith only [hW_W2])
    (s := 20 * 10 ^ 4 * W + 600 * PW) (by omega) (by omega)
  have h4_L : (nat4Enc ((J, span), (W₂, Δ₀))).length ≤ 18 * W := by
    rw [nat4Enc_length]; dsimp only [W]; omega
  dsimp only [tmSortedEvenOddPrep]
  have hpw1 : 30 * 10 ^ 4 * primes.length * W = 30 * 10 ^ 4 * PW := by dsimp only [PW]; ring
  have hpw2 : 700 * primes.length * W = 700 * PW := by dsimp only [PW]; ring
  rw [hpw1, hpw2]
  exact pair_cost _ _ ((n, (W₂, Δ₀)), primes) hp4 hPr (l := 50 * W + 12 * PW)
    (by dsimp only [J, span] at h4_L ⊢; omega)
    (by nlinarith only [hW_W2]) (by omega) (by omega)

attribute [irreducible] tmSortedEvenOddPrep

/-- Pair generator: `(((J, span), (W₂, Δ₀)), primes) ↦ (genCongRecsEven J span W₂ Δ₀ primes, oddSentinels (J * span))`. -/
private noncomputable def tmSortedEvenOddPair (M : MulSpec) :
    TM2Spec (pairBitEnc nat4Enc (listBitEnc natEnc)) (pairBitEnc (listBitEnc nat2Enc) (listBitEnc nat2Enc))
      (fun b => (genCongRecsEven b.1.1.1 b.1.1.2 b.1.2.1 b.1.2.2 b.2, oddSentinels (b.1.1.1 * b.1.1.2))) :=
  let mEv := tmGenCongRecsEven M
  let mJS := TM2Spec.comp (TM2Spec.fst nat4Enc (listBitEnc natEnc)) (TM2Spec.fst nat2Enc nat2Enc)
  let mOd := TM2Spec.comp (TM2Spec.comp mJS (tmNatMul M)) tmOddSentinels
  TM2Spec.pair mEv mOd

set_option maxHeartbeats 400000 in
private lemma tmSortedEvenOddPair_cost (M : MulSpec) (b : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ)
    {W : ℕ}
    (hW : (natEnc b.1.1.1).length + (natEnc b.1.1.2).length + (natEnc b.1.2.1).length +
      (natEnc b.1.2.2).length + 6 ≤ 2 * W)
    (hJ_L : (natEnc b.1.1.1).length ≤ W)
    (hspan_L : (natEnc b.1.1.2).length ≤ W + 1)
    (hpW : ∀ p ∈ b.2, (natEnc p).length ≤ W)
    (hpr : ∀ p ∈ b.2, p.Prime) :
    let J := b.1.1.1; let span := b.1.1.2; let W₂ := b.1.2.1; let Δ₀ := b.1.2.2; let primes := b.2
    let R := (genCongRecsEven J span W₂ Δ₀ primes).length + J * span
    (tmSortedEvenOddPair M).timeOf b ≤
      10 ^ 29 * (primes.length + 1) * (span + 1) * W * (mulTimeBound M (64 * W) + W ^ 2) +
        5 * 10 ^ 11 * (R + 1) * W ∧
    (tmSortedEvenOddPair M).spaceOf b ≤
      3600 * mulSpace M (64 * W) + 8 * 10 ^ 9 * W +
        1500 * (primes.length + span + 1) * W + 18000 * (R + 1) * W := by
  rcases b with ⟨⟨⟨J, span⟩, ⟨W₂, Δ₀⟩⟩, primes⟩
  dsimp only at hW hJ_L hspan_L hpW hpr ⊢
  set M0 := mulTimeBound M (64 * W)
  set MS := mulSpace M (64 * W)
  set U := W * (M0 + W ^ 2)
  set ev := genCongRecsEven J span W₂ Δ₀ primes
  set od := oddSentinels (J * span)
  set R := ev.length + J * span
  set PW := primes.length * W
  set SW := span * W
  set RW := R * W
  have hW1 : 3 ≤ W := by omega
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hM0_U : M0 ≤ U := le_trans (Nat.le_add_right M0 (W ^ 2)) (Nat.le_mul_of_pos_left _ (by omega))
  have hev_le_R : ev.length ≤ R := by omega
  have hK_le_R : J * span ≤ R := by omega
  have hK_L : (natEnc (J * span)).length ≤ 2 * W + 1 := le_trans (natEnc_length_mul_le J span) (by omega)
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hprL : (listBitEnc natEnc primes).length ≤ 3 * PW := by
    calc (listBitEnc natEnc primes).length ≤ primes.length * (2 * W + 2) := listBitEnc_length_le_mul natEnc hpW
      _ ≤ primes.length * (3 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * PW := by dsimp only [PW]; ring
  have h4L : (nat4Enc ((J, span), (W₂, Δ₀))).length ≤ 16 * W := by rw [nat4Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat4Enc (listBitEnc natEnc) (((J, span), (W₂, Δ₀)), primes)).length ≤ 36 * W + 6 * PW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hev_le_RW : (listBitEnc nat2Enc ev).length ≤ 18 * RW := by
    have hmem : ∀ r ∈ ev, (nat2Enc r).length ≤ 8 * W := fun r hr => by
      have hkd := mem_genCongRecsEven_key_le hr hpr
      have := natEnc_length_mono hkd.1; have := natEnc_length_mul_le 2 (J * span)
      have := hpW r.2 hkd.2; rw [nat2Enc_length]; omega
    calc (listBitEnc nat2Enc ev).length ≤ ev.length * (2 * (8 * W) + 2) := listBitEnc_length_le_mul nat2Enc hmem
      _ ≤ ev.length * (18 * W) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ R * (18 * W) := Nat.mul_le_mul_right _ hev_le_R
      _ = 18 * RW := by dsimp only [RW]; ring
  have hod_le_RW : (listBitEnc nat2Enc od).length ≤ 18 * RW := by
    have hmem : ∀ r ∈ od, (nat2Enc r).length ≤ 8 * W := fun r hr => by
      have hkd := mem_oddSentinels_key_le hr
      have := natEnc_length_mono hkd.1; have := natEnc_length_add_le (2 * (J * span)) 1
      have := natEnc_length_mul_le 2 (J * span); rw [nat2Enc_length, hkd.2, natEnc_length_zero]; omega
    have hle := listBitEnc_length_le_mul nat2Enc hmem; rw [oddSentinels_length] at hle
    calc (listBitEnc nat2Enc od).length ≤ (J * span) * (2 * (8 * W) + 2) := hle
      _ ≤ (J * span) * (18 * W) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ R * (18 * W) := Nat.mul_le_mul_right _ hK_le_R
      _ = 18 * RW := by dsimp only [RW]; ring
  have hgen := tmGenCongRecsEven_cost M (((J, span), (W₂, Δ₀)), primes) hW (fun p hp => le_trans (hpW p hp) (by omega)) hpr
  dsimp only at hgen
  have hEv : (tmGenCongRecsEven M).timeOf (((J, span), (W₂, Δ₀)), primes) ≤
      4 * 10 ^ 28 * (primes.length + 1) * (span + 1) * U + 2 * 10 ^ 11 * RW ∧
      (tmGenCongRecsEven M).spaceOf (((J, span), (W₂, Δ₀)), primes) ≤
      3000 * MS + 6 * 10 ^ 9 * W + 1000 * PW + 1000 * SW + 1000 * W + 17000 * RW := by
    have hM_le : mulTimeBound M (32 * (2 * W)) ≤ M0 := mulTimeBound_mono M (by omega)
    have hMS_le : mulSpace M (32 * (2 * W)) ≤ MS := mulSpace_mono M (by omega)
    have hmul1 : (2 * W) * (mulTimeBound M (32 * (2 * W)) + (2 * W) ^ 2) ≤ 8 * U := by
      have : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
      dsimp only [U]; nlinarith only [hM_le, hW1, this]
    have h2 : 5 * 10 ^ 27 * (primes.length + 1) * (span + 1) * (2 * W) * (mulTimeBound M (32 * (2 * W)) + (2 * W) ^ 2) ≤
        4 * 10 ^ 28 * (primes.length + 1) * (span + 1) * U := by
      calc _ = 5 * 10 ^ 27 * (primes.length + 1) * (span + 1) * ((2 * W) * (mulTimeBound M (32 * (2 * W)) + (2 * W) ^ 2)) := by ring
        _ ≤ 5 * 10 ^ 27 * (primes.length + 1) * (span + 1) * (8 * U) := Nat.mul_le_mul_left _ hmul1
        _ = 4 * 10 ^ 28 * (primes.length + 1) * (span + 1) * U := by ring
    have h3 : 10 ^ 11 * ev.length * (2 * W) ≤ 2 * 10 ^ 11 * RW := by
      calc 10 ^ 11 * ev.length * (2 * W) = 2 * 10 ^ 11 * ev.length * W := by ring
        _ ≤ 2 * 10 ^ 11 * R * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hev_le_R)
        _ = 2 * 10 ^ 11 * RW := by dsimp only [RW]; ring
    have h4 : 500 * (primes.length + span + 1) * (2 * W) = 1000 * PW + 1000 * SW + 1000 * W := by dsimp only [PW, SW]; ring
    have h5 : 8500 * ev.length * (2 * W) ≤ 17000 * RW := by
      calc 8500 * ev.length * (2 * W) = 17000 * ev.length * W := by ring
        _ ≤ 17000 * R * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hev_le_R)
        _ = 17000 * RW := by dsimp only [RW]; ring
    exact ⟨by linarith [hgen.1, h2, h3], by linarith [hgen.2, hMS_le, h4, h5]⟩
  have hFst := fst_cost nat4Enc (listBitEnc natEnc) (((J, span), (W₂, Δ₀)), primes) (l := 20 * W + 4 * PW) (by dsimp only; omega)
  have hJS_inner := fst_cost nat2Enc nat2Enc ((J, span), (W₂, Δ₀)) (l := 16 * W)
    (by dsimp only; rw [nat2Enc_length, nat2Enc_length]; dsimp only; omega)
  have h4L' : (pairBitEnc nat2Enc nat2Enc ((J, span), (W₂, Δ₀))).length ≤ 16 * W := h4L
  have hJS_L : (nat2Enc (J, span)).length ≤ 6 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hJS_L' : (pairBitEnc natEnc natEnc (J, span)).length ≤ 6 * W := hJS_L
  have hJS := comp_cost _ (TM2Spec.fst nat2Enc nat2Enc) (((J, span), (W₂, Δ₀)), primes) hFst hJS_inner
    (l := 65 * W + 8 * PW) (by dsimp only; omega)
    (t := 3000 * W + 400 * PW) (by omega) (s := 400 * W + 60 * PW) (by omega) (by omega)
  have hmJS : (tmNatMul M).timeOf (J, span) ≤ 2 * M0 + 200 * W ∧ (tmNatMul M).spaceOf (J, span) ≤ MS + 100 * W := by
    have ht := tmNatMul_timeOf_le M (J, span); dsimp only at ht
    have hs := tmNatMul_spaceOf_le M (J, span); dsimp only at hs
    have hm := le_mulTimeBound M (n := (natEnc J).length + (natEnc span).length) (k := 64 * W) (by omega)
    have hms : M.time ((natEnc J).length + (natEnc span).length) * maxPushCount M.tm ≤ MS :=
      le_mulSpace M (n := (natEnc J).length + (natEnc span).length) (k := 64 * W) (by omega)
    exact ⟨by omega, by linarith [hs, hms, hJ_L, hspan_L, hW1]⟩
  have hKmul := comp_cost _ (tmNatMul M) (((J, span), (W₂, Δ₀)), primes) hJS hmJS (l := 50 * W + 8 * PW)
    (by dsimp only; omega)
    (t := 8000 * W + 1000 * PW + 5 * M0) (by omega)
    (s := 2 * MS + 600 * W + 100 * PW) (by linarith [Nat.zero_le MS, hW1]) (by linarith [Nat.zero_le MS, hW1])
  have hsent := tmOddSentinels_cost (J * span)
  dsimp only at hsent
  have hWK : (natEnc (J * span)).length + 2 ≤ 4 * W := by omega
  have hsent' : tmOddSentinels.timeOf (J * span) ≤ 12 * 10 ^ 6 * RW + 12 * 10 ^ 6 * W ∧
      tmOddSentinels.spaceOf (J * span) ≤ 20000 * W + 1200 * RW := by
    have ht : tmOddSentinels.timeOf (J * span) ≤ 12 * 10 ^ 6 * RW + 12 * 10 ^ 6 * W := by
      calc tmOddSentinels.timeOf (J * span)
          ≤ 3 * 10 ^ 6 * (J * span + 1) * ((natEnc (J * span)).length + 2) := hsent.1
        _ ≤ 3 * 10 ^ 6 * (R + 1) * (4 * W) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hWK
        _ = 12 * 10 ^ 6 * RW + 12 * 10 ^ 6 * W := by dsimp only [RW]; ring
    have hs1 : 5000 * ((natEnc (J * span)).length + 2) ≤ 20000 * W := by omega
    have hs2 : 300 * (J * span) * ((natEnc (J * span)).length + 2) ≤ 1200 * RW := by
      calc 300 * (J * span) * ((natEnc (J * span)).length + 2)
          ≤ 300 * R * (4 * W) := Nat.mul_le_mul (Nat.mul_le_mul_left 300 hK_le_R) hWK
        _ = 1200 * RW := by dsimp only [RW]; ring
    exact ⟨ht, by linarith [hsent.2, hs1, hs2]⟩
  have hOd := comp_cost _ tmOddSentinels (((J, span), (W₂, Δ₀)), primes) hKmul hsent' (l := 50 * W + 8 * PW + 20 * RW)
    (by dsimp only [od] at hod_le_RW ⊢; omega)
    (t := 3 * 10 ^ 7 * RW + 3 * 10 ^ 7 * W + 3000 * PW + 15 * M0) (by omega)
    (s := 5 * MS + 30000 * W + 200 * PW + 1300 * RW)
    (by linarith [Nat.zero_le MS, hW1]) (by linarith [Nat.zero_le MS, hW1])
  dsimp only [tmSortedEvenOddPair]
  have hmul : 10 ^ 29 * (primes.length + 1) * (span + 1) * W * (M0 + W ^ 2) =
      10 ^ 29 * (primes.length + 1) * (span + 1) * U := by dsimp only [U]; ring
  have hrt : 5 * 10 ^ 11 * (R + 1) * W = 5 * 10 ^ 11 * RW + 5 * 10 ^ 11 * W := by dsimp only [RW]; ring
  have hps : 1500 * (primes.length + span + 1) * W = 1500 * PW + 1500 * SW + 1500 * W := by dsimp only [PW, SW]; ring
  have hrs : 18000 * (R + 1) * W = 18000 * RW + 18000 * W := by dsimp only [RW]; ring
  rw [hmul, hrt, hps, hrs]
  exact pair_cost _ _ (((J, span), (W₂, Δ₀)), primes) hEv hOd (l := 50 * W + 8 * PW + 40 * RW)
    (by dsimp only [ev, od] at hev_le_RW hod_le_RW ⊢; omega)
    (by have h1 : W ≤ (span + 1) * U := le_trans hW_U (Nat.le_mul_of_pos_left U (by omega))
        have h2 : (primes.length + 1) * W ≤ (primes.length + 1) * (span + 1) * U := by
          calc (primes.length + 1) * W ≤ (primes.length + 1) * ((span + 1) * U) := Nat.mul_le_mul_left _ h1
            _ = (primes.length + 1) * (span + 1) * U := by ring
        have h3 : M0 ≤ (primes.length + 1) * (span + 1) * U := le_trans hM0_U (Nat.le_mul_of_pos_left U (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
        have h4 : PW ≤ (primes.length + 1) * W := by dsimp only [PW]; nlinarith only [hW1]
        nlinarith only [h2, h3, h4, hW_U, hW1])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (64 * W)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le RW, hW1])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (64 * W)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le RW, hW1])

attribute [irreducible] tmSortedEvenOddPair

/-- Combined Stage 1 + Stage 2 `FinTM2` machine: `((n, (W₂, Δ₀)), primes) ↦ sortedEvenOddRecs n W₂ Δ₀ primes`. -/
private noncomputable def tmSortedEvenOddRecsCore (M : MulSpec) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.comp tmSortedEvenOddPrep (tmSortedEvenOddPair M)) (tmListAppend nat2Enc)) tmMergeSortNatPair

private noncomputable def tmSortedEvenOddRecsRaw (M : MulSpec) :
    TM2Spec (pairBitEnc nat3Enc (listBitEnc natEnc)) (listBitEnc nat2Enc)
      (fun a => sortedEvenOddRecs a.1.1 a.1.2.1 a.1.2.2 a.2) :=
  (tmSortedEvenOddRecsCore M).weaken
    (fun a => by unfold sortedEvenOddRecs; dsimp only [tmSortedEvenOddRecsCore]; simp only [two_mul])
    (tmSortedEvenOddRecsCore M).timeOf (tmSortedEvenOddRecsCore M).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

noncomputable def tmSortedEvenOddRecs (M : MulSpec) :
    TM2Spec (pairBitEnc nat3Enc (listBitEnc natEnc)) (listBitEnc nat2Enc)
      (fun a => sortedEvenOddRecs a.1.1 a.1.2.1 a.1.2.2 a.2) :=
  tmSortedEvenOddRecsRaw M

set_option maxHeartbeats 400000 in
/-- Tight time and space bounds for Stage 1 + Stage 2 (`tmSortedEvenOddRecs`). -/
theorem tmSortedEvenOddRecs_cost (M : MulSpec) (a : (ℕ × (ℕ × ℕ)) × List ℕ)
    (hpLe : ∀ p ∈ a.2, p ≤ a.1.1)
    (hpr : ∀ p ∈ a.2, p.Prime) :
    let n := a.1.1; let W₂ := a.1.2.1; let Δ₀ := a.1.2.2; let primes := a.2
    let span := 2 * Δ₀ + 1
    let W := (natEnc n).length + (natEnc W₂).length + (natEnc Δ₀).length + 6
    let R := (sortedEvenOddRecs n W₂ Δ₀ primes).length
    (tmSortedEvenOddRecs M).timeOf a ≤
      10 ^ 30 * (primes.length + 1) * (span + 1) * W * (mulTimeBound M (64 * W) + W ^ 2) +
        5 * 10 ^ 12 * (R + 1) * (Nat.log 2 (R + 1) + 2) * W ∧
    (tmSortedEvenOddRecs M).spaceOf a ≤
      8000 * mulSpace M (64 * W) + 10 ^ 10 * W +
        2000 * (primes.length + span + 1) * W + 25000 * (R + 1) * W := by
  rcases a with ⟨⟨n, W₂, Δ₀⟩, primes⟩
  dsimp only at hpLe hpr ⊢
  set J := n / W₂
  set span := Δ₀ + Δ₀ + 1
  have hsp2 : 2 * Δ₀ + 1 = span := by dsimp only [span]; omega
  rw [hsp2]
  set W := (natEnc n).length + (natEnc W₂).length + (natEnc Δ₀).length + 6
  set M0 := mulTimeBound M (64 * W)
  set MS := mulSpace M (64 * W)
  set U := W * (M0 + W ^ 2)
  set ev := genCongRecsEven J span W₂ Δ₀ primes
  set od := oddSentinels (J * span)
  set allR := ev ++ od
  set S := sortedEvenOddRecs n W₂ Δ₀ primes
  set R := S.length
  set PW := primes.length * W
  set SW := span * W
  set RW := R * W
  have hW1 : 6 ≤ W := by dsimp only [W]; omega
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hW2_U : W ^ 2 ≤ U := le_trans (by nlinarith only [hW1]) (Nat.mul_le_mul_left W (show W ≤ M0 + W ^ 2 by nlinarith only [hW_W2]))
  have hS_eq : S = mergeSortNatPair allR := by
    dsimp only [S, sortedEvenOddRecs, allR, ev, od, J]; rw [hsp2]
  have hR_eq : R = ev.length + J * span := by
    dsimp only [R]; rw [hS_eq, (mergeSortNatPair_perm _).length_eq, List.length_append, oddSentinels_length]
  have hev_le_R : ev.length ≤ R := by omega
  have hK_le_R : J * span ≤ R := by omega
  have hJ_L0 : (natEnc J).length ≤ (natEnc n).length := natEnc_length_div_le n W₂
  have hJ_L : (natEnc J).length ≤ W := by dsimp only [W]; omega
  have h2Δ_L0 : (natEnc (Δ₀ + Δ₀)).length ≤ (natEnc Δ₀).length + 1 := by
    have := natEnc_length_add_le Δ₀ Δ₀; omega
  have hspan_L0 : (natEnc span).length ≤ (natEnc Δ₀).length + 2 := by
    dsimp only [span]; have := natEnc_length_add_le (Δ₀ + Δ₀) 1; rw [natEnc_length_one] at this; omega
  have hspan_L : (natEnc span).length ≤ W + 1 := by dsimp only [W]; omega
  have hK_L : (natEnc (J * span)).length ≤ 2 * W + 1 := le_trans (natEnc_length_mul_le J span) (by omega)
  have hpW : ∀ p ∈ primes, (natEnc p).length ≤ W := fun p hp =>
    le_trans (natEnc_length_mono (hpLe p hp)) (by dsimp only [W]; omega)
  have hprL : (listBitEnc natEnc primes).length ≤ 3 * PW := by
    calc (listBitEnc natEnc primes).length ≤ primes.length * (2 * W + 2) := listBitEnc_length_le_mul natEnc hpW
      _ ≤ primes.length * (3 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * PW := by dsimp only [PW]; ring
  have hInL : (pairBitEnc nat3Enc (listBitEnc natEnc) ((n, (W₂, Δ₀)), primes)).length ≤ 15 * W + 6 * PW := by
    rw [pairBitEnc_length]; dsimp only; rw [nat3Enc_length]; dsimp only [W]; omega
  have hMidL : (pairBitEnc nat4Enc (listBitEnc natEnc) (((J, span), (W₂, Δ₀)), primes)).length ≤ 40 * W + 6 * PW := by
    rw [pairBitEnc_length]; dsimp only; rw [nat4Enc_length]; dsimp only [W]; omega
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hall_key_W : ∀ r ∈ allR, (natEnc r.1).length ≤ 3 * W ∧ (natEnc r.2).length ≤ W := by
    intro r hr
    rcases List.mem_append.mp hr with he | ho
    · have hkd := mem_genCongRecsEven_key_le he hpr
      have := natEnc_length_mono hkd.1; have := natEnc_length_mul_le 2 (J * span)
      exact ⟨by omega, hpW r.2 hkd.2⟩
    · have hkd := mem_oddSentinels_key_le ho
      have := natEnc_length_mono hkd.1; have := natEnc_length_add_le (2 * (J * span)) 1
      have := natEnc_length_mul_le 2 (J * span); rw [hkd.2, natEnc_length_zero]
      exact ⟨by omega, by omega⟩
  have hev_bits : (listBitEnc nat2Enc ev).length ≤ 18 * ev.length * W := by
    have hmem : ∀ r ∈ ev, (nat2Enc r).length ≤ 8 * W := fun r hr => by
      have h := hall_key_W r (List.mem_append_left od hr); rw [nat2Enc_length]; omega
    calc (listBitEnc nat2Enc ev).length ≤ ev.length * (2 * (8 * W) + 2) := listBitEnc_length_le_mul nat2Enc hmem
      _ ≤ ev.length * (18 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 18 * ev.length * W := by ring
  have hod_bits : (listBitEnc nat2Enc od).length ≤ 18 * (J * span) * W := by
    have hmem : ∀ r ∈ od, (nat2Enc r).length ≤ 8 * W := fun r hr => by
      have h := hall_key_W r (List.mem_append_right ev hr); rw [nat2Enc_length]; omega
    have hle := listBitEnc_length_le_mul nat2Enc hmem; rw [oddSentinels_length] at hle
    calc (listBitEnc nat2Enc od).length ≤ (J * span) * (2 * (8 * W) + 2) := hle
      _ ≤ (J * span) * (18 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 18 * (J * span) * W := by ring
  have hall_bits : (listBitEnc nat2Enc allR).length ≤ 18 * RW := by
    rw [listBitEnc_append, List.length_append]
    have : 18 * ev.length * W + 18 * (J * span) * W = 18 * RW := by dsimp only [RW]; rw [hR_eq]; ring
    omega
  have hpEO_L : (pairBitEnc (listBitEnc nat2Enc) (listBitEnc nat2Enc) (ev, od)).length ≤ 36 * RW + 4 := by
    rw [pairBitEnc_length]; dsimp only
    have : 18 * ev.length * W + 18 * (J * span) * W = 18 * RW := by dsimp only [RW]; rw [hR_eq]; ring
    omega
  have hS_bits' : (listBitEnc nat2Enc (mergeSortNatPair allR)).length ≤ 18 * RW := by
    have hmem : ∀ r ∈ mergeSortNatPair allR, (nat2Enc r).length ≤ 8 * W := fun r hr => by
      have h := hall_key_W r ((mergeSortNatPair_perm allR).mem_iff.mp hr); rw [nat2Enc_length]; omega
    have hlen : (mergeSortNatPair allR).length = R := by rw [← hS_eq]
    calc (listBitEnc nat2Enc (mergeSortNatPair allR)).length
        ≤ (mergeSortNatPair allR).length * (2 * (8 * W) + 2) := listBitEnc_length_le_mul nat2Enc hmem
      _ ≤ R * (18 * W) := by rw [hlen]; exact Nat.mul_le_mul_left _ (by omega)
      _ = 18 * RW := by dsimp only [RW]; ring
  have hPrep0 := tmSortedEvenOddPrep_cost ((n, (W₂, Δ₀)), primes) hpLe
  dsimp only at hPrep0
  have hW_eq : (natEnc n).length + (natEnc W₂).length + (natEnc Δ₀).length + 6 = W := rfl
  rw [hW_eq] at hPrep0
  have hPrep : tmSortedEvenOddPrep.timeOf ((n, (W₂, Δ₀)), primes) ≤ 25 * 10 ^ 9 * W ^ 2 + 30 * 10 ^ 4 * PW ∧
      tmSortedEvenOddPrep.spaceOf ((n, (W₂, Δ₀)), primes) ≤ 25 * 10 ^ 4 * W + 700 * PW := by
    have h1 : 30 * 10 ^ 4 * primes.length * W = 30 * 10 ^ 4 * PW := by dsimp only [PW]; ring
    have h2 : 700 * primes.length * W = 700 * PW := by dsimp only [PW]; ring
    exact ⟨by linarith [hPrep0.1, h1], by linarith [hPrep0.2, h2]⟩
  have hWev : (natEnc J).length + (natEnc span).length + (natEnc W₂).length + (natEnc Δ₀).length + 6 ≤ 2 * W := by
    dsimp only [W] at *; omega
  have hPair0 := tmSortedEvenOddPair_cost M (((J, span), (W₂, Δ₀)), primes) hWev hJ_L hspan_L hpW hpr
  dsimp only at hPair0
  have hPair : (tmSortedEvenOddPair M).timeOf (((J, span), (W₂, Δ₀)), primes) ≤
      10 ^ 29 * (primes.length + 1) * (span + 1) * U + 5 * 10 ^ 11 * RW + 5 * 10 ^ 11 * W ∧
      (tmSortedEvenOddPair M).spaceOf (((J, span), (W₂, Δ₀)), primes) ≤
      3600 * MS + 8 * 10 ^ 9 * W + 1500 * PW + 1500 * SW + 1500 * W + 18000 * RW + 18000 * W := by
    have hUeq : 10 ^ 29 * (primes.length + 1) * (span + 1) * W * (M0 + W ^ 2) =
        10 ^ 29 * (primes.length + 1) * (span + 1) * U := by dsimp only [U]; ring
    have hrt : 5 * 10 ^ 11 * (ev.length + J * span + 1) * W = 5 * 10 ^ 11 * RW + 5 * 10 ^ 11 * W := by
      rw [← hR_eq]; dsimp only [RW]; ring
    have hps : 1500 * (primes.length + span + 1) * W = 1500 * PW + 1500 * SW + 1500 * W := by dsimp only [PW, SW]; ring
    have hrs : 18000 * (ev.length + J * span + 1) * W = 18000 * RW + 18000 * W := by
      rw [← hR_eq]; dsimp only [RW]; ring
    exact ⟨by dsimp only [M0] at hUeq; linarith [hPair0.1, hUeq, hrt],
           by dsimp only [MS]; linarith [hPair0.2, hps, hrs]⟩
  have hStep1 := comp_cost tmSortedEvenOddPrep (tmSortedEvenOddPair M) ((n, (W₂, Δ₀)), primes) hPrep hPair
    (l := 60 * W + 15 * PW + 40 * RW) (by dsimp only [J, span, ev, od] at hMidL hpEO_L ⊢; omega)
    (t := 21 * 10 ^ 28 * (primes.length + 1) * (span + 1) * U + 11 * 10 ^ 11 * RW + 11 * 10 ^ 11 * W)
    (by have h1 : W ≤ (span + 1) * U := le_trans hW_U (Nat.le_mul_of_pos_left U (by omega))
        have h2 : (primes.length + 1) * W ≤ (primes.length + 1) * (span + 1) * U := by
          calc (primes.length + 1) * W ≤ (primes.length + 1) * ((span + 1) * U) := Nat.mul_le_mul_left _ h1
            _ = (primes.length + 1) * (span + 1) * U := by ring
        have h3 : W ^ 2 ≤ (primes.length + 1) * (span + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
        have h4 : PW ≤ (primes.length + 1) * W := by dsimp only [PW]; nlinarith only [hW1]
        nlinarith only [h2, h3, h4, hW_U, hW1])
    (s := 3600 * MS + 82 * 10 ^ 8 * W + 1600 * PW + 1600 * SW + 1600 * W + 18500 * RW + 18500 * W)
    (by linarith [Nat.zero_le MS, Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le RW, hW1])
    (by linarith [Nat.zero_le MS, Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le RW, hW1])
  have happ : (tmListAppend nat2Enc).timeOf (ev, od) ≤ 100 * RW + 20 * W ∧
      (tmListAppend nat2Enc).spaceOf (ev, od) ≤ 100 * RW + 20 * W := by
    have ht := tmListAppend_timeOf_le nat2Enc (ev, od); dsimp only at ht
    have hs := tmListAppend_spaceOf_le nat2Enc (ev, od); dsimp only at hs
    have : 18 * ev.length * W + 18 * (J * span) * W = 18 * RW := by dsimp only [RW]; rw [hR_eq]; ring
    exact ⟨by omega, by omega⟩
  have hAll := comp_cost _ (tmListAppend nat2Enc) ((n, (W₂, Δ₀)), primes) hStep1 happ (l := 40 * W + 8 * PW + 60 * RW)
    (by dsimp only [J, span, ev, od, allR] at hpEO_L hall_bits ⊢; omega)
    (t := 45 * 10 ^ 28 * (primes.length + 1) * (span + 1) * U + 23 * 10 ^ 11 * RW + 23 * 10 ^ 11 * W)
    (by have h1 : W ≤ (span + 1) * U := le_trans hW_U (Nat.le_mul_of_pos_left U (by omega))
        have h2 : (primes.length + 1) * W ≤ (primes.length + 1) * (span + 1) * U := by
          calc (primes.length + 1) * W ≤ (primes.length + 1) * ((span + 1) * U) := Nat.mul_le_mul_left _ h1
            _ = (primes.length + 1) * (span + 1) * U := by ring
        have h3 : PW ≤ (primes.length + 1) * W := by dsimp only [PW]; nlinarith only [hW1]
        nlinarith only [h2, h3, hW_U, hW1])
    (s := 4000 * MS + 9 * 10 ^ 9 * W + 1800 * PW + 1800 * SW + 1800 * W + 19000 * RW + 19000 * W)
    (by linarith [Nat.zero_le MS, Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le RW, hW1])
    (by linarith [Nat.zero_le MS, Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le RW, hW1])
  have hSort := tmMergeSortNatPair_cost allR (W := 3 * W) (fun r hr => (hall_key_W r hr).1)
  have hall_len : allR.length = R := by dsimp only [allR]; rw [List.length_append, oddSentinels_length, hR_eq]
  have hSort' : tmMergeSortNatPair.timeOf allR ≤ 10000 * (R + 1) * (Nat.log 2 (R + 1) + 2) * W ∧
      tmMergeSortNatPair.spaceOf allR ≤ 250 * RW + 250 * W := by
    have h1 := hSort.1; rw [hall_len] at h1
    have h2 : (listBitEnc nat2Enc allR).length + R * (3 * W + 1) + 1 ≤ 25 * RW + 25 * W := by
      have : R * (3 * W + 1) = 3 * RW + R := by dsimp only [RW]; ring
      have : R ≤ RW := Nat.le_mul_of_pos_right R (by omega)
      omega
    have ht : tmMergeSortNatPair.timeOf allR ≤ 10000 * (R + 1) * (Nat.log 2 (R + 1) + 2) * W := by
      have h2' : 25 * RW + 25 * W = 25 * (R + 1) * W := by dsimp only [RW]; ring
      calc tmMergeSortNatPair.timeOf allR
          ≤ 400 * (Nat.log 2 (R + 1) + 2) * ((listBitEnc nat2Enc allR).length + R * (3 * W + 1) + 1) := h1
        _ ≤ 400 * (Nat.log 2 (R + 1) + 2) * (25 * (R + 1) * W) := Nat.mul_le_mul_left _ (le_of_le_of_eq h2 h2')
        _ = 10000 * (R + 1) * (Nat.log 2 (R + 1) + 2) * W := by ring
    have hs : tmMergeSortNatPair.spaceOf allR ≤ 250 * RW + 250 * W := by
      have := hSort.2; omega
    exact ⟨ht, hs⟩
  dsimp only [tmSortedEvenOddRecs, tmSortedEvenOddRecsRaw, tmSortedEvenOddRecsCore, TM2Spec.weaken]
  have hmul : 10 ^ 30 * (primes.length + 1) * (span + 1) * W * (M0 + W ^ 2) =
      10 ^ 30 * (primes.length + 1) * (span + 1) * U := by dsimp only [U]; ring
  have hps_eq : 2000 * (primes.length + span + 1) * W = 2000 * PW + 2000 * SW + 2000 * W := by dsimp only [PW, SW]; ring
  have hrw_eq : 25000 * (R + 1) * W = 25000 * RW + 25000 * W := by dsimp only [RW]; ring
  rw [hmul, hps_eq, hrw_eq]
  exact comp_cost _ tmMergeSortNatPair ((n, (W₂, Δ₀)), primes) hAll hSort' (l := 30 * W + 8 * PW + 50 * RW)
    (by dsimp only [J, span, ev, od, allR] at hall_bits hS_bits' ⊢; omega)
    (by have hRW_log : 2 * (RW + W) ≤ (R + 1) * (Nat.log 2 (R + 1) + 2) * W := by
          calc 2 * (RW + W) = (R + 1) * 2 * W := by dsimp only [RW]; ring
            _ ≤ (R + 1) * (Nat.log 2 (R + 1) + 2) * W :=
                Nat.mul_le_mul_right W (Nat.mul_le_mul_left (R + 1) (by omega))
        have h1 : W ≤ (span + 1) * U := le_trans hW_U (Nat.le_mul_of_pos_left U (by omega))
        have h2 : (primes.length + 1) * W ≤ (primes.length + 1) * (span + 1) * U := by
          calc (primes.length + 1) * W ≤ (primes.length + 1) * ((span + 1) * U) := Nat.mul_le_mul_left _ h1
            _ = (primes.length + 1) * (span + 1) * U := by ring
        have h3 : PW ≤ (primes.length + 1) * W := by dsimp only [PW]; nlinarith only [hW1]
        nlinarith only [hRW_log, h2, h3, hW_U, hW1])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (64 * W)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le RW, hW1])
    (by linarith [Nat.zero_le (mulSpace M (64 * W)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le RW, hW1])

attribute [irreducible] tmSortedEvenOddRecs

end PrimeFinTM2.TM2.PrimeCounting
