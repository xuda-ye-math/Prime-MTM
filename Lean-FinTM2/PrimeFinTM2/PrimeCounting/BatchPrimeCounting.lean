/-
Copyright (c) 2026 Prime-MTM Project. All rights reserved.
-/
import PrimeFinTM2.PrimeCounting.LocalCorrectionMachine
import PrimeFinTM2.TapeSubroutines.SmallPrimeSieve

/-!
# Deterministic Batch Prime Counting (`tmBatchPrimeCount`)

Deterministic batch prime counting (Theorem 5, Section 5 of `Paper/main.tex`).

Assembles:
- Small-prime sieve `tmPrimesUpToSmall` (`TapeSubroutines/SmallPrimeSieve.lean`) up to `z₀ = ⌊√n⌋`,
- Two-modulus approximate sifted counts `tmApproxSiftedCounts` (`ApproximateSiftedCounts.lean`),
- Local disagreement corrections on `E` via `tmLocalCorrection` (`LocalCorrectionMachine.lean`),
- Monotone merge-scan extraction of `C̃(f(j * W₂ - 1))` and `π(min(j * W₂ - 1, z₀))`,
- Legendre sieve combination (`PrimeMTM.legendre_sieve_identity`),

into the top-level deterministic `FinTM2` machine `tmBatchPrimeCount (M : MulSpec)` computing
`[π(W₂ - 1), π(2 * W₂ - 1), ..., π(⌊n / W₂⌋ * W₂ - 1)]` with exact correctness
(`batchPrimeCountsRun_eq`) and explicit bit-time and working-space bounds
(`tmBatchPrimeCount_timeOf_le`, `tmBatchPrimeCount_spaceOf_le`).
-/

namespace PrimeFinTM2.TM2.PrimeCounting

open PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines
open Finset BigOperators

/-! ## Section 1: Pure Batch Prime Counting Pipeline and Exact Algebraic Specification -/

section PureBatch

/-- Positive natural encoding of a signed integer `z : ℤ` (`≥ 1`, reserving `0` for queries). -/
def encodeIntPos (z : ℤ) : ℕ :=
  2 * z.natAbs + (if z < 0 then 1 else 0) + 1

lemma encodeIntPos_pos (z : ℤ) : 1 ≤ encodeIntPos z := by
  unfold encodeIntPos; omega

lemma encodeIntPos_ne_zero (z : ℤ) : encodeIntPos z ≠ 0 := by
  have := encodeIntPos_pos z; omega

lemma encodeIntPos_decode_sign (z : ℤ) :
    decide ((encodeIntPos z - 1) % 2 = 1) = decide (z < 0) := by
  unfold encodeIntPos
  by_cases h : z < 0
  · simp only [h, ↓reduceIte, decide_true, decide_eq_true_eq]; omega
  · simp only [h, ↓reduceIte, decide_false, decide_eq_false_iff_not]; omega

lemma encodeIntPos_decode_mag (z : ℤ) :
    (encodeIntPos z - 1) / 2 = z.natAbs := by
  unfold encodeIntPos
  split_ifs <;> omega

lemma encodeIntPos_reconstruct (z : ℤ) :
    ((if decide ((encodeIntPos z - 1) % 2 = 1) then 0 else (encodeIntPos z - 1) / 2 : ℕ) : ℤ) -
    ((if decide ((encodeIntPos z - 1) % 2 = 1) then (encodeIntPos z - 1) / 2 else 0 : ℕ) : ℤ) = z := by
  rw [encodeIntPos_decode_sign, encodeIntPos_decode_mag]
  by_cases h : z < 0
  · simp only [h, decide_true, ↓reduceIte, Nat.cast_zero, zero_sub]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, sub_zero]
    omega

/-- Monotone lookup stream step: updates `lastVal` on value records (`r.2 ≠ 0`) and emits
`lastVal` on query records (`r.2 = 0`). -/
def lookupStepFn (a : ℕ × (ℕ × ℕ)) : List ℕ × ℕ :=
  if decide (a.2.2 = 0) then ([a.1], a.1) else ([], a.2.2)

/-- Monotone counting stream step: increments `cnt` on prime records (`r.2 ≠ 0`) and emits
`cnt` on query records (`r.2 = 0`). -/
def countStepFn (a : ℕ × (ℕ × ℕ)) : List ℕ × ℕ :=
  if decide (a.2.2 = 0) then ([a.1], a.1) else ([], a.1 + 1)

/-- Pure forward version of `lookupStepFn`. -/
private def scanLookupFwd (st : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | r :: rs => if r.2 = 0 then st :: scanLookupFwd st rs else scanLookupFwd r.2 rs

private lemma listScanRev_lookupStepFn_rev :
    ∀ (xs : List (ℕ × ℕ)) (st : ℕ),
      (listScanRev lookupStepFn st xs).2.reverse = scanLookupFwd st xs
  | [], _ => by simp [listScanRev, scanLookupFwd]
  | r :: rs, st => by
    simp only [listScanRev, lookupStepFn, scanLookupFwd]
    by_cases h : r.2 = 0
    · simp only [h, decide_true, ↓reduceIte, List.reverse_append, List.reverse_singleton,
        List.singleton_append, listScanRev_lookupStepFn_rev rs st]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        listScanRev_lookupStepFn_rev rs r.2]

/-- Pure forward version of `countStepFn`. -/
private def scanCountFwd (cnt : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | r :: rs => if r.2 = 0 then cnt :: scanCountFwd cnt rs else scanCountFwd (cnt + 1) rs

private lemma listScanRev_countStepFn_rev :
    ∀ (xs : List (ℕ × ℕ)) (cnt : ℕ),
      (listScanRev countStepFn cnt xs).2.reverse = scanCountFwd cnt xs
  | [], _ => by simp [listScanRev, scanCountFwd]
  | r :: rs, cnt => by
    simp only [listScanRev, countStepFn, scanCountFwd]
    by_cases h : r.2 = 0
    · simp only [h, decide_true, ↓reduceIte, List.reverse_append, List.reverse_singleton,
        List.singleton_append, listScanRev_countStepFn_rev rs cnt]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        listScanRev_countStepFn_rev rs (cnt + 1)]

/-- If all keys in `xs` are distinct, `mergeSortNatPair xs` is strictly increasing in `.1`. -/
lemma mergeSortNatPair_strict_of_nodup {xs : List (ℕ × ℕ)} (hnd : (xs.map Prod.fst).Nodup) :
    (mergeSortNatPair xs).Pairwise (fun a b => a.1 < b.1) := by
  have hle : (mergeSortNatPair xs).Pairwise (fun a b => a.1 ≤ b.1) := mergeSortNatPair_sorted xs
  have hnd' : ((mergeSortNatPair xs).map Prod.fst).Nodup :=
    ((mergeSortNatPair_perm xs).map Prod.fst).nodup_iff.mpr hnd
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd'
  exact (hle.and hnd').imp (fun h => Nat.lt_of_le_of_ne h.1 h.2)

/-- Filtering `mergeSortNatPair (vs ++ qs)` to zero-payload queries returns `qs` verbatim whenever
`vs` has nonzero payloads and `qs` has zero payloads and strictly increasing keys. -/
lemma mergeSortNatPair_filter_zero_eq {vs qs : List (ℕ × ℕ)}
    (hvs : ∀ r ∈ vs, r.2 ≠ 0) (hqs0 : ∀ r ∈ qs, r.2 = 0)
    (hqs_strict : qs.Pairwise (fun a b => a.1 < b.1)) :
    (mergeSortNatPair (vs ++ qs)).filter (fun r => decide (r.2 = 0)) = qs := by
  set lhs := (mergeSortNatPair (vs ++ qs)).filter (fun r => decide (r.2 = 0))
  have hperm : lhs.Perm qs := by
    have h1 := (mergeSortNatPair_perm (vs ++ qs)).filter (fun r => decide (r.2 = 0))
    have h2 : (vs ++ qs).filter (fun r => decide (r.2 = 0)) = qs := by
      rw [List.filter_append]
      have hf1 : vs.filter (fun r => decide (r.2 = 0)) = [] :=
        List.filter_eq_nil_iff.mpr (fun r hr => by simp [hvs r hr])
      have hf2 : qs.filter (fun r => decide (r.2 = 0)) = qs :=
        List.filter_eq_self.mpr (fun r hr => by simp [hqs0 r hr])
      rw [hf1, hf2, List.nil_append]
    rwa [h2] at h1
  have hlhs_pw : lhs.Pairwise (fun a b => a.1 ≤ b.1) :=
    (mergeSortNatPair_sorted (vs ++ qs)).filter _
  have hqs_pw : qs.Pairwise (fun a b => a.1 ≤ b.1) :=
    hqs_strict.imp (fun h => le_of_lt h)
  exact hperm.eq_of_pairwise
    (fun a b ha hb h1 h2 =>
      Prod.ext (le_antisymm h1 h2) (by rw [hqs0 a (hperm.mem_iff.mp ha), hqs0 b hb]))
    hlhs_pw hqs_pw

/-- Exact specification of `scanLookupFwd`: if every value record `(k, v)` satisfies
`v = f (k / B)` and every query record has a preceding value record in the same `B`-bucket
(or matches the current bucket `k₀` with `st = f k₀`), `scanLookupFwd` outputs `f (q.1 / B)`
for every query `q` in order. -/
private lemma scanLookupFwd_eq {B : ℕ} (f : ℕ → ℕ) :
    ∀ (xs : List (ℕ × ℕ)) (k₀ st : ℕ),
      xs.Pairwise (fun a b => a.1 < b.1) →
      (∀ x ∈ xs, k₀ ≤ x.1 / B) →
      (∀ r ∈ xs, r.2 ≠ 0 → r.2 = f (r.1 / B)) →
      (∀ r ∈ xs, r.2 = 0 →
        (∃ u ∈ xs, u.1 < r.1 ∧ u.1 / B = r.1 / B ∧ u.2 ≠ 0) ∨ (r.1 / B = k₀ ∧ st = f k₀)) →
      scanLookupFwd st xs =
        (xs.filter (fun r => decide (r.2 = 0))).map (fun q => f (q.1 / B))
  | [], _, _, _, _, _, _ => by simp [scanLookupFwd]
  | r :: rs, k₀, st, hpw, hk₀, hval, hqry => by
    rcases List.pairwise_cons.mp hpw with ⟨hr_lt, hrs_pw⟩
    by_cases hr0 : r.2 = 0
    · have hst : r.1 / B = k₀ ∧ st = f k₀ := by
        rcases hqry r (List.mem_cons_self ..) hr0 with ⟨u, hu, hult, _, _⟩ | hok
        · rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · have := hr_lt u hu'; omega
        · exact hok
      have hih := scanLookupFwd_eq f rs k₀ st hrs_pw
        (fun x hx => hk₀ x (List.mem_cons_of_mem r hx))
        (fun x hx hx0 => hval x (List.mem_cons_of_mem r hx) hx0)
        (fun q hq hq0 => by
          rcases hqry q (List.mem_cons_of_mem r hq) hq0 with ⟨u, hu, hult, hdiv, hu0⟩ | hok
          · rcases List.mem_cons.mp hu with rfl | hu'
            · exact absurd hr0 hu0
            · exact Or.inl ⟨u, hu', hult, hdiv, hu0⟩
          · exact Or.inr hok)
      simp only [scanLookupFwd, hr0, ↓reduceIte, List.filter_cons, decide_true, List.map_cons,
        hih]
      rw [hst.1, hst.2]
    · have hrval : r.2 = f (r.1 / B) := hval r (List.mem_cons_self ..) hr0
      have hih := scanLookupFwd_eq f rs (r.1 / B) r.2 hrs_pw
        (fun x hx => Nat.div_le_div_right (le_of_lt (hr_lt x hx)))
        (fun x hx hx0 => hval x (List.mem_cons_of_mem r hx) hx0)
        (fun q hq hq0 => by
          rcases hqry q (List.mem_cons_of_mem r hq) hq0 with ⟨u, hu, hult, hdiv, hu0⟩ | ⟨hqk, _⟩
          · rcases List.mem_cons.mp hu with rfl | hu'
            · exact Or.inr ⟨hdiv.symm, hrval⟩
            · exact Or.inl ⟨u, hu', hult, hdiv, hu0⟩
          · have h1 : k₀ ≤ r.1 / B := hk₀ r (List.mem_cons_self ..)
            have h2 : r.1 / B ≤ q.1 / B := Nat.div_le_div_right (le_of_lt (hr_lt q hq))
            exact Or.inr ⟨by omega, hrval⟩)
      simp only [scanLookupFwd, hr0, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true, hih]

/-- Exact specification of `scanCountFwd`: counts nonzero-payload records strictly preceding
each zero-payload query in a strictly key-sorted list. -/
private lemma scanCountFwd_eq :
    ∀ (xs pref : List (ℕ × ℕ)),
      (pref ++ xs).Pairwise (fun a b => a.1 < b.1) →
      scanCountFwd (pref.filter (fun r => decide (r.2 ≠ 0))).length xs =
        (xs.filter (fun r => decide (r.2 = 0))).map
          (fun q => ((pref ++ xs).filter (fun r => decide (r.2 ≠ 0 ∧ r.1 < q.1))).length)
  | [], _, _ => by simp [scanCountFwd]
  | r :: rs, pref, hpw => by
    have hassoc : pref ++ (r :: rs) = (pref ++ [r]) ++ rs := by simp
    have hpw' : ((pref ++ [r]) ++ rs).Pairwise (fun a b => a.1 < b.1) := by rwa [← hassoc]
    have hih := scanCountFwd_eq rs (pref ++ [r]) hpw'
    rw [← hassoc] at hih
    have hpw_split := List.pairwise_append.mp hpw
    have hr_lt_rs : ∀ x ∈ rs, r.1 < x.1 := (List.pairwise_cons.mp hpw_split.2.1).1
    have hpref_lt_r : ∀ x ∈ pref, x.1 < r.1 := fun x hx => hpw_split.2.2 x hx r (List.mem_cons_self ..)
    by_cases hr0 : r.2 = 0
    · have hcnt : ((pref ++ [r]).filter (fun u => decide (u.2 ≠ 0))).length =
          (pref.filter (fun u => decide (u.2 ≠ 0))).length := by
        rw [List.filter_append]; simp [hr0]
      rw [hcnt] at hih
      have hfilt_eq : (pref ++ r :: rs).filter (fun u => decide (u.2 ≠ 0 ∧ u.1 < r.1)) =
          pref.filter (fun u => decide (u.2 ≠ 0)) := by
        rw [List.filter_append]
        have hf1 : pref.filter (fun u => decide (u.2 ≠ 0 ∧ u.1 < r.1)) =
            pref.filter (fun u => decide (u.2 ≠ 0)) := by
          apply List.filter_congr
          intro u hu; simp [hpref_lt_r u hu]
        have hf2 : (r :: rs).filter (fun u => decide (u.2 ≠ 0 ∧ u.1 < r.1)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · simp
          · have := hr_lt_rs u hu'; simp; omega
        rw [hf1, hf2, List.append_nil]
      simp only [scanCountFwd, hr0, ↓reduceIte, List.filter_cons, decide_true, List.map_cons,
        hih, hfilt_eq]
    · have hcnt : ((pref ++ [r]).filter (fun u => decide (u.2 ≠ 0))).length =
          (pref.filter (fun u => decide (u.2 ≠ 0))).length + 1 := by
        rw [List.filter_append, List.length_append]; simp [hr0]
      rw [hcnt] at hih
      simp only [scanCountFwd, hr0, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true, hih]

/-! ### Stage C1: Pure Monotone Extraction of `C̃(f(j * W₂ - 1))` -/

/-- Stream step turning `ctilde : List ℤ` into `(v * (J + 1), encodeIntPos z)` records. -/
def ctildeValStepFn (a : (ℕ × ℕ) × ℤ) : List (ℕ × ℕ) × (ℕ × ℕ) :=
  ([(a.1.2, encodeIntPos a.2)], (a.1.1, a.1.2 + a.1.1))

/-- Value records `[(v * (J + 1), encodeIntPos (ctilde[v]))]` (in reverse order before sorting). -/
def ctildeValRecs (J : ℕ) (ctilde : List ℤ) : List (ℕ × ℕ) :=
  (listScanRev ctildeValStepFn (J + 1, 0) ctilde).2

private lemma listScanRev_ctildeValStepFn (B : ℕ) :
    ∀ (zs : List ℤ) (v : ℕ),
      (listScanRev ctildeValStepFn (B, v * B) zs).1 = (B, (v + zs.length) * B) ∧
      (listScanRev ctildeValStepFn (B, v * B) zs).2.reverse =
        (List.range zs.length).map (fun i => ((v + i) * B, encodeIntPos (zs.getD i 0)))
  | [], v => by simp [listScanRev]
  | z :: zs, v => by
    have hstep : v * B + B = (v + 1) * B := by ring
    have ih := listScanRev_ctildeValStepFn B zs (v + 1)
    simp only [listScanRev, ctildeValStepFn, hstep, ih.1, List.length_cons]
    refine ⟨by congr 1; ring, ?_⟩
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, ih.2,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by simp) ?_
    apply List.map_congr_left
    intro i _
    change ((v + 1 + i) * B, encodeIntPos (zs.getD i 0)) =
      ((v + (i + 1)) * B, encodeIntPos ((z :: zs).getD (i + 1) 0))
    simp only [List.getD_cons_succ]; congr 1; ring

lemma ctildeValRecs_perm (J : ℕ) (ctilde : List ℤ) :
    (ctildeValRecs J ctilde).Perm
      ((List.range ctilde.length).map (fun v => (v * (J + 1), encodeIntPos (ctilde.getD v 0)))) := by
  unfold ctildeValRecs
  have h := (listScanRev_ctildeValStepFn (J + 1) ctilde 0).2
  simp only [zero_mul, zero_add] at h
  rw [← h]
  exact (List.reverse_perm _).symm

/-- Stream step generating query records `(logApprox L T (j * W₂ - 1) * (J + 1) + j, 0)`. -/
def ctildeQryStepFn (a : ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × Unit) :
    List (ℕ × ℕ) × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) :=
  let L := a.1.1.1; let T := a.1.1.2.1; let W₂ := a.1.1.2.2
  let B := a.1.2.1; let j := a.1.2.2.1; let jW := a.1.2.2.2
  ([(logApprox L T (jW - 1) * B + j, 0)], ((L, (T, W₂)), (B, (j + 1, jW + W₂))))

/-- Query records for `j = 1, ..., J` (in reverse order before sorting). -/
def ctildeQryRecs (L T W₂ J : ℕ) : List (ℕ × ℕ) :=
  (listScanRev ctildeQryStepFn ((L, (T, W₂)), (J + 1, (1, W₂))) (List.replicate J ())).2

private lemma listScanRev_ctildeQryStepFn (L T W₂ B : ℕ) :
    ∀ (cnt j : ℕ),
      (listScanRev ctildeQryStepFn ((L, (T, W₂)), (B, (j, j * W₂))) (List.replicate cnt ())).1 =
        ((L, (T, W₂)), (B, (j + cnt, (j + cnt) * W₂))) ∧
      (listScanRev ctildeQryStepFn ((L, (T, W₂)), (B, (j, j * W₂))) (List.replicate cnt ())).2.reverse =
        (List.range cnt).map (fun i => (logApprox L T ((j + i) * W₂ - 1) * B + (j + i), 0))
  | 0, j => by simp [listScanRev]
  | cnt + 1, j => by
    have hstep : j * W₂ + W₂ = (j + 1) * W₂ := by ring
    have ih := listScanRev_ctildeQryStepFn L T W₂ B cnt (j + 1)
    simp only [List.replicate_succ, listScanRev, ctildeQryStepFn, hstep, ih.1]
    refine ⟨?_, ?_⟩
    · congr 2; congr 1; ring; congr 1; ring
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, ih.2,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp) ?_
      apply List.map_congr_left
      intro i _
      change (logApprox L T ((j + 1 + i) * W₂ - 1) * B + (j + 1 + i), 0) =
        (logApprox L T ((j + (i + 1)) * W₂ - 1) * B + (j + (i + 1)), 0)
      have : j + 1 + i = j + (i + 1) := by omega
      rw [this]

lemma ctildeQryRecs_perm (L T W₂ J : ℕ) :
    (ctildeQryRecs L T W₂ J).Perm
      ((List.range J).map (fun i => (logApprox L T ((i + 1) * W₂ - 1) * (J + 1) + (i + 1), 0))) := by
  unfold ctildeQryRecs
  have h := (listScanRev_ctildeQryStepFn L T W₂ (J + 1) J 1).2
  simp only [one_mul] at h
  have hmap : (List.range J).map (fun i => (logApprox L T ((1 + i) * W₂ - 1) * (J + 1) + (1 + i), 0)) =
      (List.range J).map (fun i => (logApprox L T ((i + 1) * W₂ - 1) * (J + 1) + (i + 1), 0)) := by
    apply List.map_congr_left; intro i _; rw [add_comm 1 i]
  rw [hmap] at h
  rw [← h]
  exact (List.reverse_perm _).symm

/-- Monotone extraction of `[encodeIntPos (ctilde[f(j * W₂ - 1)]) | 1 ≤ j ≤ J]`. -/
def extractCtilde (L T W₂ J : ℕ) (ctilde : List ℤ) : List ℕ :=
  (listScanRev lookupStepFn 0
    (mergeSortNatPair (ctildeValRecs J ctilde ++ ctildeQryRecs L T W₂ J))).2.reverse

theorem extractCtilde_eq {L T n W₂ : ℕ} {ctilde : List ℤ}
    (hlen : ctilde.length = logApprox L T n + 1) :
    extractCtilde L T W₂ (n / W₂) ctilde =
      (List.range (n / W₂)).map
        (fun i => encodeIntPos (ctilde.getD (logApprox L T ((i + 1) * W₂ - 1)) 0)) := by
  set J := n / W₂
  set B := J + 1
  set vs := ctildeValRecs J ctilde
  set qs := ctildeQryRecs L T W₂ J
  set vs₀ := (List.range ctilde.length).map (fun v => (v * B, encodeIntPos (ctilde.getD v 0)))
  set qs₀ := (List.range J).map (fun i => (logApprox L T ((i + 1) * W₂ - 1) * B + (i + 1), 0))
  have hBpos : 0 < B := Nat.succ_pos J
  have hvs_perm : vs.Perm vs₀ := ctildeValRecs_perm J ctilde
  have hqs_perm : qs.Perm qs₀ := ctildeQryRecs_perm L T W₂ J
  have hall_perm : (vs ++ qs).Perm (vs₀ ++ qs₀) := hvs_perm.append hqs_perm
  -- All keys in `vs₀ ++ qs₀` are pairwise distinct
  have hvs₀_nd : (vs₀.map Prod.fst).Nodup := by
    rw [List.map_map]
    refine List.Nodup.map (fun a b hab => ?_) List.nodup_range
    dsimp only [Function.comp_apply] at hab
    exact Nat.eq_of_mul_eq_mul_right hBpos hab
  have hqs₀_strict : qs₀.Pairwise (fun a b => a.1 < b.1) := by
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem (fun {a b} ha hb hab => ?_)
    have haJ : a < J := List.mem_range.mp ha
    have hbJ : b < J := List.mem_range.mp hb
    have hle : (a + 1) * W₂ - 1 ≤ (b + 1) * W₂ - 1 := by
      have : (a + 1) * W₂ ≤ (b + 1) * W₂ := Nat.mul_le_mul_right W₂ (by omega)
      omega
    have hf : logApprox L T ((a + 1) * W₂ - 1) ≤ logApprox L T ((b + 1) * W₂ - 1) :=
      logApprox_mono L T hle
    have hmul : logApprox L T ((a + 1) * W₂ - 1) * B ≤ logApprox L T ((b + 1) * W₂ - 1) * B :=
      Nat.mul_le_mul_right B hf
    dsimp only; omega
  have hqs₀_nd : (qs₀.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hqs₀_strict.imp (fun h => ne_of_lt h)
  have hdisj : ∀ k ∈ vs₀.map Prod.fst, k ∉ qs₀.map Prod.fst := by
    intro k hk1 hk2
    rcases List.mem_map.mp hk1 with ⟨r1, hr1, rfl⟩
    rcases List.mem_map.mp hk2 with ⟨r2, hr2, heq⟩
    rcases List.mem_map.mp hr1 with ⟨v, _, rfl⟩
    rcases List.mem_map.mp hr2 with ⟨i, hi, rfl⟩
    have hiJ : i < J := List.mem_range.mp hi
    dsimp only at heq
    have hmod := congr_arg (· % B) heq
    rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [B]; omega)] at hmod
    omega
  have hnd : ((vs ++ qs).map Prod.fst).Nodup := by
    rw [(hall_perm.map Prod.fst).nodup_iff, List.map_append]
    exact List.nodup_append.mpr ⟨hvs₀_nd, hqs₀_nd, fun a ha b hb => fun heq => hdisj a ha (heq ▸ hb)⟩
  set sorted := mergeSortNatPair (vs ++ qs)
  have hsort_perm : sorted.Perm (vs₀ ++ qs₀) := (mergeSortNatPair_perm (vs ++ qs)).trans hall_perm
  have hsort_strict : sorted.Pairwise (fun a b => a.1 < b.1) := mergeSortNatPair_strict_of_nodup hnd
  have hvs_nz : ∀ r ∈ vs, r.2 ≠ 0 := by
    intro r hr
    rcases List.mem_map.mp (hvs_perm.mem_iff.mp hr) with ⟨v, _, rfl⟩
    exact encodeIntPos_ne_zero _
  have hqs_z : ∀ r ∈ qs₀, r.2 = 0 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨i, _, rfl⟩
    rfl
  have hfilt_qs : sorted.filter (fun r => decide (r.2 = 0)) = qs₀ := by
    have h1 : sorted = mergeSortNatPair (vs ++ qs) := rfl
    have hperm_f : (sorted.filter (fun r => decide (r.2 = 0))).Perm qs₀ := by
      have hp1 := hsort_perm.filter (fun r => decide (r.2 = 0))
      have h2 : (vs₀ ++ qs₀).filter (fun r => decide (r.2 = 0)) = qs₀ := by
        rw [List.filter_append]
        have hf1 : vs₀.filter (fun r => decide (r.2 = 0)) = [] :=
          List.filter_eq_nil_iff.mpr (fun r hr => by
            rcases List.mem_map.mp hr with ⟨v, _, rfl⟩
            simp [encodeIntPos_ne_zero])
        have hf2 : qs₀.filter (fun r => decide (r.2 = 0)) = qs₀ :=
          List.filter_eq_self.mpr (fun r hr => by simp [hqs_z r hr])
        rw [hf1, hf2, List.nil_append]
      rwa [h2] at hp1
    have hpw1 := (mergeSortNatPair_sorted (vs ++ qs)).filter (fun r => decide (r.2 = 0))
    have hpw2 := hqs₀_strict.imp (fun h => le_of_lt h)
    refine hperm_f.eq_of_pairwise (fun a b ha hb h1 h2 =>
      Prod.ext (le_antisymm h1 h2) (by rw [hqs_z a (hperm_f.mem_iff.mp ha), hqs_z b hb])) hpw1 hpw2
  set f : ℕ → ℕ := fun v => encodeIntPos (ctilde.getD v 0)
  unfold extractCtilde
  rw [listScanRev_lookupStepFn_rev]
  have hscan := scanLookupFwd_eq (B := B) f sorted 0 0 hsort_strict
    (fun _ _ => Nat.zero_le _)
    (fun r hr hr0 => by
      rcases List.mem_append.mp (hsort_perm.mem_iff.mp hr) with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨v, _, rfl⟩
        dsimp only [f]; rw [Nat.mul_div_cancel v hBpos]
      · exact absurd (hqs_z r h2) hr0)
    (fun r hr hr0 => by
      left
      rcases List.mem_append.mp (hsort_perm.mem_iff.mp hr) with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨v, _, rfl⟩
        exact absurd hr0 (encodeIntPos_ne_zero _)
      · rcases List.mem_map.mp h2 with ⟨i, hi, rfl⟩
        have hiJ : i < J := List.mem_range.mp hi
        have hx_le_n : (i + 1) * W₂ - 1 ≤ n := by
          have : (i + 1) * W₂ ≤ J * W₂ := Nat.mul_le_mul_right W₂ (by omega)
          have hdiv := Nat.div_mul_le_self n W₂
          dsimp only [J] at this ⊢; omega
        set v := logApprox L T ((i + 1) * W₂ - 1)
        have hv_lt : v < ctilde.length := by
          have := logApprox_mono L T hx_le_n
          omega
        refine ⟨(v * B, f v), hsort_perm.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv_lt, rfl⟩)), ?_, ?_, encodeIntPos_ne_zero _⟩
        · dsimp only; omega
        · dsimp only
          rw [Nat.mul_div_cancel v hBpos, Nat.mul_comm v B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (by dsimp only [B]; omega), add_zero])
  rw [hscan, hfilt_qs, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hiJ : i < J := List.mem_range.mp hi
  dsimp only [Function.comp_apply, f]
  rw [Nat.mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (by dsimp only [B]; omega), add_zero]

/-! ### Stage C2: Pure Monotone Extraction of `π(min(j * W₂ - 1, z₀))` -/

/-- Stream step turning `primes : List ℕ` into `(p * (J + 1), 1)` records. -/
def primeRecStepFn (a : ℕ × ℕ) : List (ℕ × ℕ) × ℕ :=
  ([(a.2 * a.1, 1)], a.1)

/-- Prime records `[(p * (J + 1), 1)]` (in reverse order before sorting). -/
def primeRecs (J : ℕ) (primes : List ℕ) : List (ℕ × ℕ) :=
  (listScanRev primeRecStepFn (J + 1) primes).2

private lemma listScanRev_primeRecStepFn (B : ℕ) :
    ∀ (ps : List ℕ),
      (listScanRev primeRecStepFn B ps).1 = B ∧
      (listScanRev primeRecStepFn B ps).2.reverse = ps.map (fun p => (p * B, 1))
  | [] => by simp [listScanRev]
  | p :: ps => by
    have ih := listScanRev_primeRecStepFn B ps
    simp only [listScanRev, primeRecStepFn, ih.1, List.reverse_append, List.reverse_singleton,
      List.singleton_append, ih.2, List.map_cons, and_self]

lemma primeRecs_perm (J : ℕ) (primes : List ℕ) :
    (primeRecs J primes).Perm (primes.map (fun p => (p * (J + 1), 1))) := by
  unfold primeRecs
  rw [← (listScanRev_primeRecStepFn (J + 1) primes).2]
  exact (List.reverse_perm _).symm

/-- Stream step generating query records `((j * W₂ - 1) * (J + 1) + j, 0)`. -/
def piQryStepFn (a : (ℕ × (ℕ × (ℕ × ℕ))) × Unit) :
    List (ℕ × ℕ) × (ℕ × (ℕ × (ℕ × ℕ))) :=
  let W₂ := a.1.1; let B := a.1.2.1; let j := a.1.2.2.1; let jW := a.1.2.2.2
  ([((jW - 1) * B + j, 0)], (W₂, (B, (j + 1, jW + W₂))))

/-- Query records for `π(min(j * W₂ - 1, z₀))` (`1 ≤ j ≤ J`, in reverse order before sorting). -/
def piQryRecs (W₂ J : ℕ) : List (ℕ × ℕ) :=
  (listScanRev piQryStepFn (W₂, (J + 1, (1, W₂))) (List.replicate J ())).2

private lemma listScanRev_piQryStepFn (W₂ B : ℕ) :
    ∀ (cnt j : ℕ),
      (listScanRev piQryStepFn (W₂, (B, (j, j * W₂))) (List.replicate cnt ())).1 =
        (W₂, (B, (j + cnt, (j + cnt) * W₂))) ∧
      (listScanRev piQryStepFn (W₂, (B, (j, j * W₂))) (List.replicate cnt ())).2.reverse =
        (List.range cnt).map (fun i => (((j + i) * W₂ - 1) * B + (j + i), 0))
  | 0, j => by simp [listScanRev]
  | cnt + 1, j => by
    have hstep : j * W₂ + W₂ = (j + 1) * W₂ := by ring
    have ih := listScanRev_piQryStepFn W₂ B cnt (j + 1)
    simp only [List.replicate_succ, listScanRev, piQryStepFn, hstep, ih.1]
    refine ⟨?_, ?_⟩
    · congr 2; congr 1; ring; congr 1; ring
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, ih.2,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp) ?_
      apply List.map_congr_left
      intro i _
      change (((j + 1 + i) * W₂ - 1) * B + (j + 1 + i), 0) =
        (((j + (i + 1)) * W₂ - 1) * B + (j + (i + 1)), 0)
      have : j + 1 + i = j + (i + 1) := by omega
      rw [this]

lemma piQryRecs_perm (W₂ J : ℕ) :
    (piQryRecs W₂ J).Perm
      ((List.range J).map (fun i => (((i + 1) * W₂ - 1) * (J + 1) + (i + 1), 0))) := by
  unfold piQryRecs
  have h := (listScanRev_piQryStepFn W₂ (J + 1) J 1).2
  simp only [one_mul] at h
  have hmap : (List.range J).map (fun i => (((1 + i) * W₂ - 1) * (J + 1) + (1 + i), 0)) =
      (List.range J).map (fun i => (((i + 1) * W₂ - 1) * (J + 1) + (i + 1), 0)) := by
    apply List.map_congr_left; intro i _; rw [add_comm 1 i]
  rw [hmap] at h
  rw [← h]
  exact (List.reverse_perm _).symm

/-- Monotone extraction of `[π(min(j * W₂ - 1, z₀)) | 1 ≤ j ≤ J]`. -/
def extractPiSmall (W₂ J : ℕ) (primes : List ℕ) : List ℕ :=
  (listScanRev countStepFn 0
    (mergeSortNatPair (primeRecs J primes ++ piQryRecs W₂ J))).2.reverse

theorem extractPiSmall_eq {n W₂ z₀ : ℕ} {primes : List ℕ}
    (hnodup : primes.Nodup)
    (hpr_iff : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ z₀) :
    extractPiSmall W₂ (n / W₂) primes =
      (List.range (n / W₂)).map (fun i => PrimeMTM.primePi (min ((i + 1) * W₂ - 1) z₀)) := by
  set J := n / W₂
  set B := J + 1
  set ps := primeRecs J primes
  set qs := piQryRecs W₂ J
  set ps₀ := primes.map (fun p => (p * B, 1))
  set qs₀ := (List.range J).map (fun i => (((i + 1) * W₂ - 1) * B + (i + 1), 0))
  have hBpos : 0 < B := Nat.succ_pos J
  have hps_perm : ps.Perm ps₀ := primeRecs_perm J primes
  have hqs_perm : qs.Perm qs₀ := piQryRecs_perm W₂ J
  have hall_perm : (ps ++ qs).Perm (ps₀ ++ qs₀) := hps_perm.append hqs_perm
  have hps₀_nd : (ps₀.map Prod.fst).Nodup := by
    rw [List.map_map]
    refine List.Nodup.map (fun a b hab => ?_) hnodup
    dsimp only [Function.comp_apply] at hab
    exact Nat.eq_of_mul_eq_mul_right hBpos hab
  have hqs₀_strict : qs₀.Pairwise (fun a b => a.1 < b.1) := by
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem (fun {a b} _ _ hab => ?_)
    have hle : (a + 1) * W₂ - 1 ≤ (b + 1) * W₂ - 1 := by
      have : (a + 1) * W₂ ≤ (b + 1) * W₂ := Nat.mul_le_mul_right W₂ (by omega)
      omega
    have hmul : ((a + 1) * W₂ - 1) * B ≤ ((b + 1) * W₂ - 1) * B := Nat.mul_le_mul_right B hle
    dsimp only; omega
  have hqs₀_nd : (qs₀.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hqs₀_strict.imp (fun h => ne_of_lt h)
  have hdisj : ∀ k ∈ ps₀.map Prod.fst, k ∉ qs₀.map Prod.fst := by
    intro k hk1 hk2
    rcases List.mem_map.mp hk1 with ⟨r1, hr1, rfl⟩
    rcases List.mem_map.mp hk2 with ⟨r2, hr2, heq⟩
    rcases List.mem_map.mp hr1 with ⟨p, _, rfl⟩
    rcases List.mem_map.mp hr2 with ⟨i, hi, rfl⟩
    have hiJ : i < J := List.mem_range.mp hi
    dsimp only at heq
    have hmod := congr_arg (· % B) heq
    rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [B]; omega)] at hmod
    omega
  have hnd : ((ps ++ qs).map Prod.fst).Nodup := by
    rw [(hall_perm.map Prod.fst).nodup_iff, List.map_append]
    exact List.nodup_append.mpr ⟨hps₀_nd, hqs₀_nd, fun a ha b hb => fun heq => hdisj a ha (heq ▸ hb)⟩
  set sorted := mergeSortNatPair (ps ++ qs)
  have hsort_perm : sorted.Perm (ps₀ ++ qs₀) := (mergeSortNatPair_perm (ps ++ qs)).trans hall_perm
  have hsort_strict : sorted.Pairwise (fun a b => a.1 < b.1) := mergeSortNatPair_strict_of_nodup hnd
  have hqs_z : ∀ r ∈ qs₀, r.2 = 0 := fun r hr => by
    rcases List.mem_map.mp hr with ⟨i, _, rfl⟩; rfl
  have hfilt_qs : sorted.filter (fun r => decide (r.2 = 0)) = qs₀ := by
    have hperm_f : (sorted.filter (fun r => decide (r.2 = 0))).Perm qs₀ := by
      have hp1 := hsort_perm.filter (fun r => decide (r.2 = 0))
      have h2 : (ps₀ ++ qs₀).filter (fun r => decide (r.2 = 0)) = qs₀ := by
        rw [List.filter_append]
        have hf1 : ps₀.filter (fun r => decide (r.2 = 0)) = [] :=
          List.filter_eq_nil_iff.mpr (fun r hr => by
            rcases List.mem_map.mp hr with ⟨p, _, rfl⟩; simp)
        have hf2 : qs₀.filter (fun r => decide (r.2 = 0)) = qs₀ :=
          List.filter_eq_self.mpr (fun r hr => by simp [hqs_z r hr])
        rw [hf1, hf2, List.nil_append]
      rwa [h2] at hp1
    have hpw1 := (mergeSortNatPair_sorted (ps ++ qs)).filter (fun r => decide (r.2 = 0))
    have hpw2 := hqs₀_strict.imp (fun h => le_of_lt h)
    refine hperm_f.eq_of_pairwise (fun a b ha hb h1 h2 =>
      Prod.ext (le_antisymm h1 h2) (by rw [hqs_z a (hperm_f.mem_iff.mp ha), hqs_z b hb])) hpw1 hpw2
  unfold extractPiSmall
  rw [listScanRev_countStepFn_rev]
  have hscan := scanCountFwd_eq sorted [] (by simpa using hsort_strict)
  simp only [List.filter_nil, List.length_nil, List.nil_append] at hscan
  rw [hscan, hfilt_qs, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hiJ : i < J := List.mem_range.mp hi
  dsimp only [Function.comp_apply]
  set x := (i + 1) * W₂ - 1
  have hlen_perm :
      (sorted.filter (fun r => decide (r.2 ≠ 0 ∧ r.1 < x * B + (i + 1)))).length =
      ((ps₀ ++ qs₀).filter (fun r => decide (r.2 ≠ 0 ∧ r.1 < x * B + (i + 1)))).length :=
    (hsort_perm.filter _).length_eq
  rw [hlen_perm, List.filter_append]
  have hqnil : qs₀.filter (fun r => decide (r.2 ≠ 0 ∧ r.1 < x * B + (i + 1))) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [hqs_z r hr])
  rw [hqnil, List.append_nil, List.filter_map, List.length_map]
  have hpred : (primes.filter ((fun r => decide (r.2 ≠ 0 ∧ r.1 < x * B + (i + 1))) ∘ fun p => (p * B, 1))) =
      primes.filter (fun p => decide (p ≤ x)) := by
    apply List.filter_congr
    intro p _
    dsimp only [Function.comp_apply]
    have hiff : p * B < x * B + (i + 1) ↔ p ≤ x := by
      constructor
      · intro hlt
        by_contra hgt
        have hpx : x + 1 ≤ p := by omega
        have hmul : (x + 1) * B ≤ p * B := Nat.mul_le_mul_right B hpx
        have hring : (x + 1) * B = x * B + B := by ring
        have hiB : i + 1 ≤ B := by dsimp only [B]; omega
        omega
      · intro hle
        have hmul : p * B ≤ x * B := Nat.mul_le_mul_right B hle
        omega
    simp [hiff]
  rw [hpred]
  -- Relate `(primes.filter (· ≤ x)).length` to `PrimeMTM.primePi (min x z₀)`
  have hnd_filt : (primes.filter (fun p => decide (p ≤ x))).Nodup := hnodup.filter _
  rw [← List.toFinset_card_of_nodup hnd_filt]
  unfold PrimeMTM.primePi
  congr 1
  ext p
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_Icc, hpr_iff]
  constructor
  · rintro ⟨⟨hp, hpz⟩, hpx⟩
    exact ⟨⟨hp.one_le, le_min hpx hpz⟩, hp⟩
  · rintro ⟨⟨_, hpm⟩, hp⟩
    exact ⟨⟨hp, le_trans hpm (min_le_right _ _)⟩, le_trans hpm (min_le_left _ _)⟩

/-! ### Stage D: Legendre Combination and Top-Level Pure Runner -/

/-- Element-wise Legendre combination of `(ctildeCode, (pos, neg))` and `piSmall`. -/
def legendreCombineElem (e : (ℕ × (ℕ × ℕ)) × ℕ) : ℕ :=
  let code := e.1.1; let pos := e.1.2.1; let neg := e.1.2.2; let piS := e.2
  let c1 := code - 1
  let isNeg := decide (c1 % 2 = 1)
  let mag := c1 / 2
  let totPos := (if isNeg then 0 else mag) + pos + piS
  let totNeg := (if isNeg then mag else 0) + neg + 1
  totPos - totNeg

/-- Stream step for Legendre combination. -/
def legendreCombineStepFn (a : Unit × ((ℕ × (ℕ × ℕ)) × ℕ)) : List ℕ × Unit :=
  ([legendreCombineElem a.2], ())

/-- Combine `codes`, `corrs`, and `pis` element-wise via `listScanRev`. -/
def legendreCombine (codes : List ℕ) (corrs : List (ℕ × ℕ)) (pis : List ℕ) : List ℕ :=
  (listScanRev legendreCombineStepFn () ((codes.zip corrs).zip pis)).2.reverse

private lemma listScanRev_legendreCombineStepFn :
    ∀ (xs : List ((ℕ × (ℕ × ℕ)) × ℕ)),
      (listScanRev legendreCombineStepFn () xs).1 = () ∧
      (listScanRev legendreCombineStepFn () xs).2.reverse = xs.map legendreCombineElem
  | [] => by simp [listScanRev]
  | x :: xs => by
    have ih := listScanRev_legendreCombineStepFn xs
    simp only [listScanRev, legendreCombineStepFn, ih.1, List.reverse_append, List.reverse_singleton,
      List.singleton_append, ih.2, List.map_cons, and_self]

/-- **Top-Level Pure Batch Prime Counting Function**:
computes `[π(W₂ - 1), π(2 * W₂ - 1), ..., π(⌊n / W₂⌋ * W₂ - 1)]` via log-approximant polynomial
arithmetic modulo two Bertrand primes plus local disagreement corrections on `E`. -/
def batchPrimeCountsRun (n W₂ T : ℕ) : List ℕ :=
  let L := (natEnc n).length + 1
  let z₀ := Nat.sqrt n
  let Δ₀ := disagreementRadius n L T
  let J := n / W₂
  let primes := primesUpTo z₀
  let ctilde := approxSiftedCountsList L T n primes
  let corrs := localCorrectionStream L T n W₂ Δ₀ primes
  let codes := extractCtilde L T W₂ J ctilde
  let pis := extractPiSmall W₂ J primes
  legendreCombine codes corrs pis

/-- **Main Correctness Theorem (`batchPrimeCountsRun_eq`)**:
Under `1 ≤ n`, `2 ≤ W₂`, `2 * (|n| + 1) + 4 ≤ T ≤ n`, and `2 * Δ₀ + 1 < W₂`,
`batchPrimeCountsRun n W₂ T` outputs the exact list of prime counts
`[π(W₂ - 1), π(2 * W₂ - 1), ..., π(⌊n / W₂⌋ * W₂ - 1)]`. -/
theorem batchPrimeCountsRun_eq {n W₂ T : ℕ}
    (hn : 1 ≤ n) (hW2 : 2 ≤ W₂)
    (hTlo : 2 * ((natEnc n).length + 1) + 4 ≤ T) (hTn : T ≤ n)
    (h2Δ : 2 * disagreementRadius n ((natEnc n).length + 1) T + 1 < W₂) :
    batchPrimeCountsRun n W₂ T =
      (List.range (n / W₂)).map (fun i => PrimeMTM.primePi ((i + 1) * W₂ - 1)) := by
  set L := (natEnc n).length + 1
  set z₀ := Nat.sqrt n
  set Δ₀ := disagreementRadius n L T
  set J := n / W₂
  set primes := primesUpTo z₀
  set ctilde := approxSiftedCountsList L T n primes
  set corrs := localCorrectionStream L T n W₂ Δ₀ primes
  have hnodup : primes.Nodup := primesUpTo_nodup z₀
  have hpr_iff : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ z₀ := fun p => by
    rw [mem_primesUpTo]; exact and_comm
  have hz_le_n : z₀ ≤ n := Nat.sqrt_le_self n
  have hpr_n : ∀ p ∈ primes, p.Prime ∧ p ≤ n := fun p hp =>
    let h := (hpr_iff p).mp hp; ⟨h.1, le_trans h.2 hz_le_n⟩
  have hpr_finset : primes.toFinset = (Finset.Icc 1 z₀).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, hpr_iff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hpz⟩; exact ⟨⟨hp.one_le, hpz⟩, hp⟩
    · rintro ⟨⟨_, hpz⟩, hp⟩; exact ⟨hp, hpz⟩
  have hct_spec := approxSiftedCountsList_spec (L := L) (T := T) (n := n)
    hn le_rfl hTlo hTn hnodup hpr_n
  have hcorr_spec := localCorrectionStream_spec (L := L) (T := T) (n := n) (W₂ := W₂) (z₀ := z₀) (Δ₀ := Δ₀)
    h2Δ hnodup hpr_iff
  have hcodes := extractCtilde_eq (L := L) (T := T) (n := n) (W₂ := W₂) hct_spec.1
  have hpis := extractPiSmall_eq (n := n) (W₂ := W₂) (z₀ := z₀) hnodup hpr_iff
  dsimp only [batchPrimeCountsRun]
  change legendreCombine (extractCtilde L T W₂ J ctilde) corrs (extractPiSmall W₂ J primes) = _
  rw [legendreCombine, (listScanRev_legendreCombineStepFn _).2, hcodes, hpis]
  set codes := (List.range J).map (fun i => encodeIntPos (ctilde.getD (logApprox L T ((i + 1) * W₂ - 1)) 0))
  set pis := (List.range J).map (fun i => PrimeMTM.primePi (min ((i + 1) * W₂ - 1) z₀))
  have hlen_codes : codes.length = J := by simp [codes]
  have hlen_corrs : corrs.length = J := hcorr_spec.1
  have hlen_pis : pis.length = J := by simp [pis]
  apply List.ext_getElem
  · simp [hlen_codes, hlen_corrs, hlen_pis]
  · intro i hi1 hi2
    have hiJ : i < J := by simpa using hi2
    have hi_zip1 : i < (codes.zip corrs).length := by simp [hlen_codes, hlen_corrs, hiJ]
    have hi_zip2 : i < ((codes.zip corrs).zip pis).length := by simp [hlen_codes, hlen_corrs, hlen_pis, hiJ]
    rw [List.getElem_map, List.getElem_zip, List.getElem_zip, List.getElem_map, List.getElem_map,
      List.getElem_map, List.getElem_range]
    set j := i + 1
    set x := j * W₂ - 1
    have hj1 : 1 ≤ j := by omega
    have hjJ : j ≤ n / W₂ := by dsimp only [j, J] at *; omega
    have hx_le_n : x ≤ n := by
      have h1 : j * W₂ ≤ (n / W₂) * W₂ := Nat.mul_le_mul_right W₂ hjJ
      have h2 := Nat.div_mul_le_self n W₂
      dsimp only [x]; omega
    have hx1 : 1 ≤ x := by
      have : W₂ ≤ j * W₂ := Nat.le_mul_of_pos_left W₂ hj1
      dsimp only [x]; omega
    have hfx_le : logApprox L T x ≤ logApprox L T n := logApprox_mono L T hx_le_n
    have hct_eq : ctilde.getD (logApprox L T x) 0 =
        approxSiftedCountExact L T n ((Finset.Icc 1 z₀).filter Nat.Prime) (logApprox L T x) := by
      rw [hct_spec.2 (logApprox L T x) hfx_le, hpr_finset]
    have hcorr_eq : ((corrs[i]'(by omega)).1 : ℤ) - ((corrs[i]'(by omega)).2 : ℤ) =
        localCorrForJ L T n W₂ z₀ Δ₀ j :=
      (hcorr_spec.2 i (by rw [hcorr_spec.1]; exact hiJ)).1
    have hleg_eq := legendreSum_eq_approx_add_localCorr (L := L) (T := T) (n := n) (W₂ := W₂) (j := j)
      hn le_rfl hTlo hTn h2Δ hj1 hjJ
    dsimp only at hleg_eq
    have hsieve := PrimeMTM.legendre_sieve_identity hx1 hx_le_n
    -- Combine in `ℤ` and descend to `ℕ`
    set c := encodeIntPos (ctilde.getD (logApprox L T x) 0)
    set pos := (corrs[i]'(by omega)).1
    set neg := (corrs[i]'(by omega)).2
    set piS := PrimeMTM.primePi (min x z₀)
    set totPos := (if decide ((c - 1) % 2 = 1) then 0 else (c - 1) / 2) + pos + piS
    set totNeg := (if decide ((c - 1) % 2 = 1) then (c - 1) / 2 else 0) + neg + 1
    have hZ : (totPos : ℤ) - (totNeg : ℤ) = (PrimeMTM.primePi x : ℤ) := by
      have hre := encodeIntPos_reconstruct (ctilde.getD (logApprox L T x) 0)
      have hcastP : (totPos : ℤ) =
          ((if decide ((c - 1) % 2 = 1) then 0 else (c - 1) / 2 : ℕ) : ℤ) + (pos : ℤ) + (piS : ℤ) := by
        dsimp only [totPos]; push_cast; ring
      have hcastN : (totNeg : ℤ) =
          ((if decide ((c - 1) % 2 = 1) then (c - 1) / 2 else 0 : ℕ) : ℤ) + (neg : ℤ) + 1 := by
        dsimp only [totNeg]; push_cast; ring
      linarith [hcastP, hcastN, hre, hct_eq, hcorr_eq, hleg_eq, hsieve]
    change totPos - totNeg = PrimeMTM.primePi x
    omega

end PureBatch

/-! ## Section 2: FinTM2 Compilation of Monotone Extractors and Legendre Combiner -/

section BatchExtractorsTM2

/-! ### 2.1 Basic Combinators: `tmEncodeIntPos`, `tmLookupStep`, `tmCountStep` -/

/-- Zero-overhead sign-magnitude projection on `intBitEnc`. -/
private noncomputable def tmIntToSignMag :
    TM2Spec intBitEnc (pairBitEnc boolBitEnc natEnc) (fun z => (decide (z < 0), z.natAbs)) where
  toTM2ComputableAux := (TM2Spec.id intBitEnc).toTM2ComputableAux
  timeOf z := (TM2Spec.id intBitEnc).timeOf z
  spaceOf z := (TM2Spec.id intBitEnc).spaceOf z
  runs z := (TM2Spec.id intBitEnc).runs z

private lemma tmIntToSignMag_cost (z : ℤ) :
    tmIntToSignMag.timeOf z ≤ 8 * ((intBitEnc z).length + 1) ∧
    tmIntToSignMag.spaceOf z ≤ 8 * ((intBitEnc z).length + 1) := by
  dsimp only [tmIntToSignMag]
  exact id_cost intBitEnc z (l := (intBitEnc z).length + 1) le_rfl

attribute [irreducible] tmIntToSignMag

/-- `FinTM2` machine computing `encodeIntPos z = 2 * z.natAbs + (if z < 0 then 1 else 0) + 1`. -/
private noncomputable def tmEncodeIntPos : TM2Spec intBitEnc natEnc encodeIntPos :=
  let eb := pairBitEnc boolBitEnc natEnc
  let mSign := TM2Spec.comp tmIntToSignMag (TM2Spec.fst boolBitEnc natEnc)
  let mMag2 := TM2Spec.comp (TM2Spec.comp tmIntToSignMag (TM2Spec.snd boolBitEnc natEnc)) tmNatShiftL1
  let mBit := TM2Spec.cond mSign (TM2Spec.const intBitEnc natEnc 1) (TM2Spec.const intBitEnc natEnc 0)
  let mSum1 := TM2Spec.comp (TM2Spec.pair mMag2 mBit) tmNatAdd
  let mRaw := TM2Spec.comp (TM2Spec.pair mSum1 (TM2Spec.const intBitEnc natEnc 1)) tmNatAdd
  mRaw.weaken (fun z => by
    unfold encodeIntPos
    dsimp only [Function.comp_apply, Prod.fst, Prod.snd]
    by_cases h : z < 0 <;> simp [h])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEncodeIntPos_cost (z : ℤ) {W : ℕ} (hW : (natEnc z.natAbs).length + 4 ≤ W) :
    tmEncodeIntPos.timeOf z ≤ 5 * 10 ^ 4 * W ∧
    tmEncodeIntPos.spaceOf z ≤ 2000 * W := by
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hIntL : (intBitEnc z).length ≤ W := by rw [intBitEnc_length]; omega
  have hPairL : (pairBitEnc boolBitEnc natEnc (decide (z < 0), z.natAbs)).length ≤ W := hIntL
  have h2MagL : (natEnc (2 * z.natAbs)).length ≤ (natEnc z.natAbs).length + 1 := natEnc_length_two_mul_le _
  have hBitL : (natEnc (if decide (z < 0) = true then 1 else 0)).length ≤ 1 := by
    split_ifs <;> simp [h0L, h1L]
  have hSum1L : (natEnc (2 * z.natAbs + (if decide (z < 0) = true then 1 else 0))).length ≤ (natEnc z.natAbs).length + 2 := by
    have := natEnc_length_add_le (2 * z.natAbs) (if decide (z < 0) = true then 1 else 0); omega
  have hOutL : (natEnc (2 * z.natAbs + (if decide (z < 0) = true then 1 else 0) + 1)).length ≤ W := by
    have := natEnc_length_succ_le (2 * z.natAbs + (if decide (z < 0) = true then 1 else 0)); omega
  have hSM : tmIntToSignMag.timeOf z ≤ 16 * W ∧ tmIntToSignMag.spaceOf z ≤ 16 * W := by
    have h := tmIntToSignMag_cost z; exact ⟨by omega, by omega⟩
  have hFst := fst_cost boolBitEnc natEnc (decide (z < 0), z.natAbs) (l := W) (by simp only [boolBitEnc, List.length_singleton]; omega)
  have hSnd := snd_cost boolBitEnc natEnc (decide (z < 0), z.natAbs) (l := W) (by simp only [boolBitEnc, List.length_singleton]; omega)
  have hSign := comp_cost tmIntToSignMag (TM2Spec.fst boolBitEnc natEnc) z hSM hFst (l := 4 * W)
    (by change (intBitEnc z).length + (pairBitEnc boolBitEnc natEnc _).length + 1 + 1 ≤ _; omega)
    (t := 200 * W) (by omega) (s := 80 * W) (by omega) (by omega)
  have hMag := comp_cost tmIntToSignMag (TM2Spec.snd boolBitEnc natEnc) z hSM hSnd (l := 4 * W)
    (by change (intBitEnc z).length + (pairBitEnc boolBitEnc natEnc _).length + (natEnc z.natAbs).length + 1 ≤ _; omega)
    (t := 200 * W) (by omega) (s := 80 * W) (by omega) (by omega)
  have hSh : tmNatShiftL1.timeOf z.natAbs ≤ 20 * W ∧ tmNatShiftL1.spaceOf z.natAbs ≤ 20 * W :=
    ⟨le_trans (tmNatShiftL1_timeOf_le _) (by omega), le_trans (tmNatShiftL1_spaceOf_le _) (by omega)⟩
  have hMag2 := comp_cost _ tmNatShiftL1 z hMag hSh (l := 4 * W) (by dsimp only [Function.comp_apply]; omega)
    (t := 600 * W) (by omega) (s := 150 * W) (by omega) (by omega)
  have hC1 := const_cost intBitEnc natEnc 1 z (l := 2 * W) (by rw [h1L]; omega)
  have hC0 := const_cost intBitEnc natEnc 0 z (l := 2 * W) (by rw [h0L]; omega)
  have hBit := cond_cost _ _ _ z hSign
    (t1 := 40 * W) (by split_ifs; exact le_trans hC1.1 (by omega); exact le_trans hC0.1 (by omega))
    (sb := 30 * W) (by split_ifs; exact le_trans hC1.2 (by omega); exact le_trans hC0.2 (by omega))
    (l := 3 * W) (by dsimp only [Function.comp_apply]; omega)
    (t := 600 * W) (by omega) (s := 150 * W) (by omega) (by omega)
  have hP1 := pair_cost _ _ z hMag2 hBit (l := 4 * W) (by dsimp only [Function.comp_apply]; omega)
    (t := 2600 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hAdd1 : tmNatAdd.timeOf (2 * z.natAbs, if decide (z < 0) = true then 1 else 0) ≤ 40 * W ∧
      tmNatAdd.spaceOf (2 * z.natAbs, if decide (z < 0) = true then 1 else 0) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hSum1 := comp_cost _ tmNatAdd z hP1 hAdd1 (l := 6 * W)
    (by dsimp only [Function.comp_apply]; rw [nat2Enc_length]; dsimp only; omega)
    (t := 6000 * W) (by omega) (s := 450 * W) (by omega) (by omega)
  have hP2 := pair_cost _ _ z hSum1 hC1 (l := 4 * W) (by dsimp only [Function.comp_apply]; rw [h1L]; omega)
    (t := 14 * 10 ^ 3 * W) (by omega) (s := 650 * W) (by omega) (by omega)
  have hAdd2 : tmNatAdd.timeOf (2 * z.natAbs + (if decide (z < 0) = true then 1 else 0), 1) ≤ 40 * W ∧
      tmNatAdd.spaceOf (2 * z.natAbs + (if decide (z < 0) = true then 1 else 0), 1) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  dsimp only [tmEncodeIntPos, TM2Spec.weaken]
  exact comp_cost _ tmNatAdd z hP2 hAdd2 (l := 6 * W)
    (by dsimp only [Function.comp_apply]; rw [nat2Enc_length]; dsimp only; rw [h1L]; omega)
    (t := 5 * 10 ^ 4 * W) (by omega) (s := 2000 * W) (by omega) (by omega)

attribute [irreducible] tmEncodeIntPos

/-- `FinTM2` step machine for `lookupStepFn`. -/
private noncomputable def tmLookupStep :
    TM2Spec (pairBitEnc natEnc nat2Enc) (pairBitEnc (listBitEnc natEnc) natEnc) lookupStepFn :=
  let ea := pairBitEnc natEnc nat2Enc
  let mSt := TM2Spec.fst natEnc nat2Enc
  let mVal := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mCond := TM2Spec.comp mVal tmNatIsZeroLocal
  let mT := TM2Spec.pair (TM2Spec.comp mSt (tmSingleton natEnc)) mSt
  let mF := TM2Spec.pair (TM2Spec.const ea (listBitEnc natEnc) []) mVal
  let mRaw := TM2Spec.cond mCond mT mF
  mRaw.weaken (fun a => by unfold lookupStepFn; rfl)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLookupStep_cost (a : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : 4 ≤ W) (h1 : (natEnc a.1).length ≤ W)
    (h2 : (natEnc a.2.1).length ≤ W) (h3 : (natEnc a.2.2).length ≤ W) :
    tmLookupStep.timeOf a ≤ 2 * 10 ^ 4 * W ∧
    tmLookupStep.spaceOf a ≤ 1000 * W := by
  have hInL : (pairBitEnc natEnc nat2Enc a).length ≤ 6 * W := by
    rw [pairBitEnc_length, nat2Enc_length]; omega
  have h2L : (nat2Enc a.2).length ≤ 4 * W := by rw [nat2Enc_length]; omega
  have hSingL : (listBitEnc natEnc [a.1]).length ≤ 3 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hNilL : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
  have hOutL : (pairBitEnc (listBitEnc natEnc) natEnc (lookupStepFn a)).length ≤ 8 * W := by
    unfold lookupStepFn; split_ifs <;> rw [pairBitEnc_length] <;> dsimp only <;> omega
  have hSt := fst_cost natEnc nat2Enc a (l := 6 * W) (by omega)
  have hSnd1 := snd_cost natEnc nat2Enc a (l := 6 * W) (by omega)
  have hSnd2 := snd_cost natEnc natEnc a.2 (l := 4 * W) (by omega)
  have hVal := comp_cost _ _ a hSnd1 hSnd2 (l := 12 * W) (by omega)
    (t := 600 * W) (by omega) (s := 100 * W) (by omega) (by omega)
  have hIZ : tmNatIsZeroLocal.timeOf a.2.2 ≤ 700 * W ∧ tmNatIsZeroLocal.spaceOf a.2.2 ≤ 80 * W := by
    have h := tmNatIsZeroLocal_cost a.2.2; exact ⟨by omega, by omega⟩
  have hCond := comp_cost _ tmNatIsZeroLocal a hVal hIZ (l := 10 * W)
    (by dsimp only [Function.comp_apply, boolBitEnc, List.length_singleton]; omega)
    (t := 3000 * W) (by omega) (s := 250 * W) (by omega) (by omega)
  have hSing0 : (tmSingleton natEnc).timeOf a.1 ≤ 120 * W ∧ (tmSingleton natEnc).spaceOf a.1 ≤ 40 * W := by
    have h := tmSingleton_cost natEnc a.1; exact ⟨by omega, by omega⟩
  have hSing := comp_cost _ (tmSingleton natEnc) a hSt hSing0 (l := 12 * W) (by omega)
    (t := 700 * W) (by omega) (s := 150 * W) (by omega) (by omega)
  have hT := pair_cost _ _ a hSing hSt (l := 12 * W) (by omega)
    (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hCNil := const_cost (pairBitEnc natEnc nat2Enc) (listBitEnc natEnc) [] a (l := 7 * W) (by rw [hNilL]; omega)
  have hF := pair_cost _ _ a hCNil hVal (l := 10 * W) (by rw [hNilL]; omega)
    (t := 1800 * W) (by omega) (s := 250 * W) (by omega) (by omega)
  dsimp only [tmLookupStep, TM2Spec.weaken]
  exact cond_cost _ _ _ a hCond
    (t1 := 2000 * W) (by split_ifs <;> omega)
    (sb := 300 * W) (by split_ifs <;> omega)
    (l := 16 * W)
    (by have : (pairBitEnc (listBitEnc natEnc) natEnc (if decide (a.2.2 = 0) = true then ([a.1], a.1) else ([], a.2.2))).length ≤ 8 * W := hOutL
        omega)
    (t := 2 * 10 ^ 4 * W) (by omega) (s := 1000 * W) (by omega) (by omega)

attribute [irreducible] tmLookupStep

/-- `FinTM2` step machine for `countStepFn`. -/
private noncomputable def tmCountStep :
    TM2Spec (pairBitEnc natEnc nat2Enc) (pairBitEnc (listBitEnc natEnc) natEnc) countStepFn :=
  let ea := pairBitEnc natEnc nat2Enc
  let mSt := TM2Spec.fst natEnc nat2Enc
  let mVal := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mCond := TM2Spec.comp mVal tmNatIsZeroLocal
  let mT := TM2Spec.pair (TM2Spec.comp mSt (tmSingleton natEnc)) mSt
  let mInc := TM2Spec.comp (TM2Spec.pair mSt (TM2Spec.const ea natEnc 1)) tmNatAdd
  let mF := TM2Spec.pair (TM2Spec.const ea (listBitEnc natEnc) []) mInc
  let mRaw := TM2Spec.cond mCond mT mF
  mRaw.weaken (fun a => by unfold countStepFn; rfl)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCountStep_cost (a : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : 4 ≤ W) (h1 : (natEnc a.1).length + 1 ≤ W)
    (h2 : (natEnc a.2.1).length ≤ W) (h3 : (natEnc a.2.2).length ≤ W) :
    tmCountStep.timeOf a ≤ 2 * 10 ^ 4 * W ∧
    tmCountStep.spaceOf a ≤ 1000 * W := by
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hIncL : (natEnc (a.1 + 1)).length ≤ W := le_trans (natEnc_length_succ_le _) (by omega)
  have hInL : (pairBitEnc natEnc nat2Enc a).length ≤ 6 * W := by
    rw [pairBitEnc_length, nat2Enc_length]; omega
  have h2L : (nat2Enc a.2).length ≤ 4 * W := by rw [nat2Enc_length]; omega
  have hSingL : (listBitEnc natEnc [a.1]).length ≤ 3 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hNilL : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
  have hOutL : (pairBitEnc (listBitEnc natEnc) natEnc (countStepFn a)).length ≤ 8 * W := by
    unfold countStepFn; split_ifs <;> rw [pairBitEnc_length] <;> dsimp only <;> omega
  have hSt := fst_cost natEnc nat2Enc a (l := 6 * W) (by omega)
  have hSnd1 := snd_cost natEnc nat2Enc a (l := 6 * W) (by omega)
  have hSnd2 := snd_cost natEnc natEnc a.2 (l := 4 * W) (by omega)
  have hVal := comp_cost _ _ a hSnd1 hSnd2 (l := 12 * W) (by omega)
    (t := 600 * W) (by omega) (s := 100 * W) (by omega) (by omega)
  have hIZ : tmNatIsZeroLocal.timeOf a.2.2 ≤ 700 * W ∧ tmNatIsZeroLocal.spaceOf a.2.2 ≤ 80 * W := by
    have h := tmNatIsZeroLocal_cost a.2.2; exact ⟨by omega, by omega⟩
  have hCond := comp_cost _ tmNatIsZeroLocal a hVal hIZ (l := 10 * W)
    (by dsimp only [Function.comp_apply, boolBitEnc, List.length_singleton]; omega)
    (t := 3000 * W) (by omega) (s := 250 * W) (by omega) (by omega)
  have hSing0 : (tmSingleton natEnc).timeOf a.1 ≤ 120 * W ∧ (tmSingleton natEnc).spaceOf a.1 ≤ 40 * W := by
    have h := tmSingleton_cost natEnc a.1; exact ⟨by omega, by omega⟩
  have hSing := comp_cost _ (tmSingleton natEnc) a hSt hSing0 (l := 12 * W) (by omega)
    (t := 700 * W) (by omega) (s := 150 * W) (by omega) (by omega)
  have hT := pair_cost _ _ a hSing hSt (l := 12 * W) (by omega)
    (t := 2000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hC1 := const_cost (pairBitEnc natEnc nat2Enc) natEnc 1 a (l := 8 * W) (by rw [h1L]; omega)
  have hPInc := pair_cost _ _ a hSt hC1 (l := 10 * W) (by rw [h1L]; omega)
    (t := 700 * W) (by omega) (s := 150 * W) (by omega) (by omega)
  have hAdd : tmNatAdd.timeOf (a.1, 1) ≤ 20 * W ∧ tmNatAdd.spaceOf (a.1, 1) ≤ 20 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  have hInc := comp_cost _ tmNatAdd a hPInc hAdd (l := 12 * W)
    (by dsimp only [Function.comp_apply]; rw [nat2Enc_length]; dsimp only; rw [h1L]; omega)
    (t := 1800 * W) (by omega) (s := 220 * W) (by omega) (by omega)
  have hCNil := const_cost (pairBitEnc natEnc nat2Enc) (listBitEnc natEnc) [] a (l := 7 * W) (by rw [hNilL]; omega)
  have hF := pair_cost _ _ a hCNil hInc (l := 10 * W) (by dsimp only [Function.comp_apply]; rw [hNilL]; omega)
    (t := 4200 * W) (by omega) (s := 350 * W) (by omega) (by omega)
  dsimp only [tmCountStep, TM2Spec.weaken]
  exact cond_cost _ _ _ a hCond
    (t1 := 4200 * W) (by split_ifs <;> omega)
    (sb := 350 * W) (by split_ifs <;> omega)
    (l := 16 * W)
    (by have : (pairBitEnc (listBitEnc natEnc) natEnc (if decide (a.2.2 = 0) = true then ([a.1], a.1) else ([], a.1 + 1))).length ≤ 8 * W := hOutL
        omega)
    (t := 2 * 10 ^ 4 * W) (by omega) (s := 1000 * W) (by omega) (by omega)

attribute [irreducible] tmCountStep

/-! ### 2.2 Stage C1 Machine: `tmCtildeValRecs`, `tmCtildeQryRecs`, `tmExtractCtilde` -/

private noncomputable def tmCtildeValStep :
    TM2Spec (pairBitEnc nat2Enc intBitEnc) (pairBitEnc (listBitEnc nat2Enc) nat2Enc) ctildeValStepFn :=
  let mB := TM2Spec.comp (TM2Spec.fst nat2Enc intBitEnc) (TM2Spec.fst natEnc natEnc)
  let mKey := TM2Spec.comp (TM2Spec.fst nat2Enc intBitEnc) (TM2Spec.snd natEnc natEnc)
  let mCode := TM2Spec.comp (TM2Spec.snd nat2Enc intBitEnc) tmEncodeIntPos
  let mEmit := TM2Spec.comp (TM2Spec.pair mKey mCode) (tmSingleton nat2Enc)
  let mNextKey := TM2Spec.comp (TM2Spec.pair mKey mB) tmNatAdd
  let mRaw := TM2Spec.pair mEmit (TM2Spec.pair mB mNextKey)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCtildeValStep_cost (a : (ℕ × ℕ) × ℤ) {W : ℕ}
    (hW : 4 ≤ W) (hB : (natEnc a.1.1).length + 1 ≤ W)
    (hK : (natEnc a.1.2).length + 1 ≤ W) (hZ : (natEnc a.2.natAbs).length + 4 ≤ W) :
    tmCtildeValStep.timeOf a ≤ 11 * 10 ^ 5 * W ∧
    tmCtildeValStep.spaceOf a ≤ 10 ^ 4 * W := by
  have hIntL : (intBitEnc a.2).length ≤ W := by rw [intBitEnc_length]; omega
  have hCodeL : (natEnc (encodeIntPos a.2)).length ≤ W := by
    unfold encodeIntPos
    have h1 := natEnc_length_two_mul_le a.2.natAbs
    have h2 := natEnc_length_add_le (2 * a.2.natAbs) (if a.2 < 0 then 1 else 0)
    have h3 := natEnc_length_succ_le (2 * a.2.natAbs + (if a.2 < 0 then 1 else 0))
    have h4 : (natEnc (if a.2 < 0 then 1 else 0)).length ≤ 1 := by
      split_ifs <;> simp [natEnc_length_zero, natEnc_length_one]
    omega
  have hNextKL : (natEnc (a.1.2 + a.1.1)).length ≤ W :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  have hStL : (pairBitEnc natEnc natEnc a.1).length ≤ 4 * W := by rw [pairBitEnc_length]; omega
  have hInL : (pairBitEnc (pairBitEnc natEnc natEnc) intBitEnc a).length ≤ 10 * W := by
    rw [pairBitEnc_length]; omega
  have hRecL : (pairBitEnc natEnc natEnc (a.1.2, encodeIntPos a.2)).length ≤ 4 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hSingL : (listBitEnc (pairBitEnc natEnc natEnc) [(a.1.2, encodeIntPos a.2)]).length ≤ 10 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hNextStL : (pairBitEnc natEnc natEnc (a.1.1, a.1.2 + a.1.1)).length ≤ 4 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hFst := fst_cost nat2Enc intBitEnc a (l := 10 * W) (by dsimp only [nat2Enc]; omega)
  have hSnd := snd_cost nat2Enc intBitEnc a (l := 10 * W) (by dsimp only [nat2Enc]; omega)
  have hB := comp_cost _ (TM2Spec.fst natEnc natEnc) a hFst (fst_cost natEnc natEnc a.1 (l := 4 * W) (by omega))
    (l := 16 * W) (by dsimp only [nat2Enc]; omega) (t := 1000 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hKey := comp_cost _ (TM2Spec.snd natEnc natEnc) a hFst (snd_cost natEnc natEnc a.1 (l := 4 * W) (by omega))
    (l := 16 * W) (by dsimp only [nat2Enc]; omega) (t := 1000 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hEnc := tmEncodeIntPos_cost a.2 hZ
  have hCode := comp_cost _ tmEncodeIntPos a hSnd hEnc (l := 14 * W) (by dsimp only [nat2Enc]; omega)
    (t := 11 * 10 ^ 4 * W) (by omega) (s := 2500 * W) (by omega) (by omega)
  have hPKC := pair_cost _ _ a hKey hCode (l := 14 * W) (by dsimp only [nat2Enc]; omega)
    (t := 23 * 10 ^ 4 * W) (by omega) (s := 3000 * W) (by omega) (by omega)
  have hSing0 : (tmSingleton nat2Enc).timeOf (a.1.2, encodeIntPos a.2) ≤ 600 * W ∧
      (tmSingleton nat2Enc).spaceOf (a.1.2, encodeIntPos a.2) ≤ 300 * W := by
    rcases tmSingleton_cost nat2Enc (a.1.2, encodeIntPos a.2) with ⟨h1, h2⟩
    exact ⟨le_trans h1 (by dsimp only [nat2Enc]; omega), le_trans h2 (by dsimp only [nat2Enc]; omega)⟩
  have hEmit := comp_cost _ (tmSingleton nat2Enc) a hPKC hSing0 (l := 26 * W)
    (by dsimp only [nat2Enc]; omega) (t := 50 * 10 ^ 4 * W) (by omega) (s := 4000 * W) (by omega) (by omega)
  have hPKB := pair_cost _ _ a hKey hB (l := 14 * W) (by dsimp only [nat2Enc]; omega)
    (t := 5000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hAdd : tmNatAdd.timeOf (a.1.2, a.1.1) ≤ 40 * W ∧ tmNatAdd.spaceOf (a.1.2, a.1.1) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hNextKey := comp_cost _ tmNatAdd a hPKB hAdd (l := 16 * W)
    (by dsimp only [nat2Enc]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 12 * 10 ^ 3 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hNextSt := pair_cost _ _ a hB hNextKey (l := 14 * W) (by dsimp only [nat2Enc]; omega)
    (t := 30 * 10 ^ 3 * W) (by omega) (s := 900 * W) (by omega) (by omega)
  dsimp only [tmCtildeValStep, TM2Spec.weaken]
  exact pair_cost _ _ a hEmit hNextSt (l := 26 * W) (by dsimp only [nat2Enc]; omega)
    (t := 11 * 10 ^ 5 * W) (by omega) (s := 10 ^ 4 * W) (by omega) (by omega)

attribute [irreducible] tmCtildeValStep

private noncomputable def tmCtildeValRecs :
    TM2Spec (pairBitEnc natEnc (listBitEnc intBitEnc)) (listBitEnc nat2Enc)
      (fun p => ctildeValRecs p.1 p.2) :=
  let ea := pairBitEnc natEnc (listBitEnc intBitEnc)
  let mB := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.fst natEnc (listBitEnc intBitEnc)) (TM2Spec.const ea natEnc 1)) tmNatAdd
  let mInit := TM2Spec.pair (TM2Spec.pair mB (TM2Spec.const ea natEnc 0))
    (TM2Spec.snd natEnc (listBitEnc intBitEnc))
  let mRaw := TM2Spec.comp (TM2Spec.comp mInit (tmListScanStream tmCtildeValStep))
    (TM2Spec.snd nat2Enc (listBitEnc nat2Enc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCtildeValRecs_cost (J : ℕ) (ctilde : List ℤ) {W : ℕ}
    (hW : 4 ≤ W) (hJ : (natEnc J).length + 2 ≤ W)
    (hMaxKey : (natEnc (ctilde.length * (J + 1))).length + 1 ≤ W)
    (hZ : ∀ z ∈ ctilde, (natEnc z.natAbs).length + 4 ≤ W) :
    tmCtildeValRecs.timeOf (J, ctilde) ≤ 2 * 10 ^ 7 * (ctilde.length + 1) * W ∧
    tmCtildeValRecs.spaceOf (J, ctilde) ≤ 3 * 10 ^ 4 * (ctilde.length + 1) * W := by
  set B := J + 1
  set M := ctilde.length
  set MW := (M + 1) * W
  have hW_MW : W ≤ MW := Nat.le_mul_of_pos_left W (Nat.succ_pos M)
  have hM_MW : M * W ≤ MW := Nat.mul_le_mul_right W (by omega)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hBL : (natEnc B).length + 1 ≤ W := by
    have := natEnc_length_succ_le J; dsimp only [B]; omega
  have hMaxK' : (natEnc (ctilde.length * B)).length + 1 ≤ W := hMaxKey
  have hCtL : (listBitEnc intBitEnc ctilde).length ≤ 3 * MW := by
    have h1 := listBitEnc_length_le_mul intBitEnc (W := W) (fun z hz => by
      rw [intBitEnc_length]; have := hZ z hz; omega)
    have h2 : M * (2 * W + 2) ≤ (M + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (M + 1) * (3 * W) = 3 * MW := by dsimp only [MW]; ring
    linarith only [h1, h2, h3]
  have hInL : (pairBitEnc natEnc (listBitEnc intBitEnc) (J, ctilde)).length ≤ 3 * W + 3 * MW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hScanEq := listScanRev_ctildeValStepFn B ctilde 0
  simp only [zero_mul, zero_add] at hScanEq
  have hOutL : (listBitEnc nat2Enc (ctildeValRecs J ctilde)).length ≤ 10 * MW := by
    have hperm := ctildeValRecs_perm J ctilde
    have hbd : ∀ r ∈ ctildeValRecs J ctilde, (nat2Enc r).length ≤ 4 * W := fun r hr => by
      rcases List.mem_map.mp (hperm.mem_iff.mp hr) with ⟨v, hv, rfl⟩
      have hvlt : v < ctilde.length := List.mem_range.mp hv
      have h1 : (natEnc (v * (J + 1))).length ≤ W :=
        le_trans (natEnc_length_mono (Nat.mul_le_mul_right (J + 1) (le_of_lt hvlt))) (by dsimp only [M, B] at hMaxKey; omega)
      have hzmem : ctilde.getD v 0 ∈ ctilde := by
        rw [List.getD_eq_getElem _ _ hvlt]; exact List.getElem_mem hvlt
      have h2 : (natEnc (encodeIntPos (ctilde.getD v 0))).length ≤ W := by
        unfold encodeIntPos
        have := hZ _ hzmem
        have := natEnc_length_two_mul_le (ctilde.getD v 0).natAbs
        have := natEnc_length_add_le (2 * (ctilde.getD v 0).natAbs) (if ctilde.getD v 0 < 0 then 1 else 0)
        have := natEnc_length_succ_le (2 * (ctilde.getD v 0).natAbs + (if ctilde.getD v 0 < 0 then 1 else 0))
        have : (natEnc (if ctilde.getD v 0 < 0 then 1 else 0)).length ≤ 1 := by
          split_ifs <;> simp [h0L, h1L]
        omega
      rw [nat2Enc_length]; dsimp only; omega
    have hlen : (ctildeValRecs J ctilde).length = M := by
      rw [hperm.length_eq, List.length_map, List.length_range]
    have h1 := listBitEnc_length_le_mul nat2Enc hbd
    rw [hlen] at h1
    have h2 : M * (2 * (4 * W) + 2) ≤ (M + 1) * (10 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (M + 1) * (10 * W) = 10 * MW := by dsimp only [MW]; ring
    linarith only [h1, h2, h3]
  have hScanTS :
      listScanTime nat2Enc intBitEnc nat2Enc ctildeValStepFn tmCtildeValStep.timeOf (B, 0) ctilde ≤
        M * (25 * 10 ^ 5 * W) ∧
      listScanSpace nat2Enc intBitEnc nat2Enc ctildeValStepFn tmCtildeValStep.spaceOf (B, 0) ctilde ≤
        12 * 10 ^ 3 * W := by
    suffices h : ∀ (zs : List ℤ) (v : ℕ), v + zs.length = ctilde.length →
        (∀ z ∈ zs, (natEnc z.natAbs).length + 4 ≤ W) →
        listScanTime nat2Enc intBitEnc nat2Enc ctildeValStepFn tmCtildeValStep.timeOf (B, v * B) zs ≤
          zs.length * (25 * 10 ^ 5 * W) ∧
        listScanSpace nat2Enc intBitEnc nat2Enc ctildeValStepFn tmCtildeValStep.spaceOf (B, v * B) zs ≤
          12 * 10 ^ 3 * W by
      simpa using h ctilde 0 (by omega) hZ
    intro zs
    induction zs with
    | nil =>
      intro v hv _
      simp only [listScanTime, listScanSpace, List.length_nil, zero_mul]
      have hvL : (natEnc (v * B)).length ≤ W :=
        le_trans (natEnc_length_mono (Nat.mul_le_mul_right B (show v ≤ ctilde.length by omega))) (by omega)
      have hstL : (nat2Enc (B, v * B)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
      omega
    | cons z zs ih =>
      intro v hv hzs
      have hz := hzs z (List.mem_cons_self ..)
      have hstep_eq : v * B + B = (v + 1) * B := by ring
      have hih := ih (v + 1) (by simp only [List.length_cons] at hv; omega)
        (fun y hy => hzs y (List.mem_cons_of_mem z hy))
      have hvL : (natEnc (v * B)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (Nat.mul_le_mul_right B (show v ≤ ctilde.length by simp only [List.length_cons] at hv; omega))) 1) hMaxK'
      have hv1L : (natEnc ((v + 1) * B)).length ≤ W :=
        le_trans (natEnc_length_mono (Nat.mul_le_mul_right B (show v + 1 ≤ ctilde.length by simp only [List.length_cons] at hv; omega))) (by omega)
      have hstC := tmCtildeValStep_cost ((B, v * B), z) hW hBL hvL hz
      have hIntL : (intBitEnc z).length ≤ W := by rw [intBitEnc_length]; omega
      have hCodeL : (natEnc (encodeIntPos z)).length ≤ W := by
        unfold encodeIntPos
        have := natEnc_length_two_mul_le z.natAbs
        have := natEnc_length_add_le (2 * z.natAbs) (if z < 0 then 1 else 0)
        have := natEnc_length_succ_le (2 * z.natAbs + (if z < 0 then 1 else 0))
        have : (natEnc (if z < 0 then 1 else 0)).length ≤ 1 := by split_ifs <;> simp [h0L, h1L]
        omega
      have hStL : (nat2Enc (B, v * B)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
      have hStL' : (nat2Enc (B, (v + 1) * B)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
      have hEmL : (listBitEnc nat2Enc [(v * B, encodeIntPos z)]).length ≤ 10 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil, nat2Enc_length]; omega
      rw [listScanTime, listScanSpace, List.length_cons]
      dsimp only [ctildeValStepFn]
      rw [hstep_eq]
      constructor
      · have hring : (zs.length + 1) * (25 * 10 ^ 5 * W) = 25 * 10 ^ 5 * W + zs.length * (25 * 10 ^ 5 * W) := by ring
        omega
      · exact max_le (max_le (by omega) (by omega)) hih.2
  have hInitStL : (nat2Enc (B, 0)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only; rw [h0L]; omega
  have hFinStL : (nat2Enc (B, ctilde.length * B)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hScanC : (tmListScanStream tmCtildeValStep).timeOf ((B, 0), ctilde) ≤ 30 * 10 ^ 5 * MW ∧
      (tmListScanStream tmCtildeValStep).spaceOf ((B, 0), ctilde) ≤ 15 * 10 ^ 3 * MW := by
    have ht := tmListScanStream_timeOf_le tmCtildeValStep ((B, 0), ctilde); dsimp only at ht
    have hs := tmListScanStream_spaceOf_le tmCtildeValStep ((B, 0), ctilde); dsimp only at hs
    rw [hScanEq.1] at ht hs
    have hmul : M * (25 * 10 ^ 5 * W) ≤ 25 * 10 ^ 5 * MW := by
      have : M * (25 * 10 ^ 5 * W) = 25 * 10 ^ 5 * (M * W) := by ring
      omega
    have hOutL' : (listBitEnc nat2Enc (listScanRev ctildeValStepFn (B, 0) ctilde).2).length ≤ 10 * MW := hOutL
    exact ⟨by omega, by omega⟩
  have hFst := fst_cost natEnc (listBitEnc intBitEnc) (J, ctilde) (l := 6 * MW) (by dsimp only; omega)
  have hSnd := snd_cost natEnc (listBitEnc intBitEnc) (J, ctilde) (l := 6 * MW) (by dsimp only; omega)
  have hC1 := const_cost (pairBitEnc natEnc (listBitEnc intBitEnc)) natEnc 1 (J, ctilde) (l := 8 * MW) (by rw [h1L]; omega)
  have hC0 := const_cost (pairBitEnc natEnc (listBitEnc intBitEnc)) natEnc 0 (J, ctilde) (l := 8 * MW) (by rw [h0L]; omega)
  have hPB := pair_cost _ _ (J, ctilde) hFst hC1 (l := 8 * MW) (by dsimp only; rw [h1L]; omega)
    (t := 700 * MW) (by omega) (s := 200 * MW) (by omega) (by omega)
  have hAddB : tmNatAdd.timeOf (J, 1) ≤ 40 * W ∧ tmNatAdd.spaceOf (J, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  have hB' := comp_cost _ tmNatAdd (J, ctilde) hPB hAddB (l := 12 * MW)
    (by dsimp only [Function.comp_apply]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; dsimp only [B] at hBL; omega)
    (t := 2000 * MW) (by omega) (s := 300 * MW) (by omega) (by omega)
  have hB0 := pair_cost _ _ (J, ctilde) hB' hC0 (l := 10 * MW) (by dsimp only [Function.comp_apply]; rw [h0L]; dsimp only [B] at hBL; omega)
    (t := 5000 * MW) (by omega) (s := 450 * MW) (by omega) (by omega)
  have hInit := pair_cost _ _ (J, ctilde) hB0 hSnd (l := 15 * MW)
    (by dsimp only [Function.comp_apply]; dsimp only [nat2Enc, B] at hInitStL; omega)
    (t := 12 * 10 ^ 3 * MW) (by omega) (s := 700 * MW) (by omega) (by omega)
  have hComp1 := comp_cost _ (tmListScanStream tmCtildeValStep) (J, ctilde) hInit hScanC (l := 35 * MW)
    (by dsimp only [Function.comp_apply]
        rw [pairBitEnc_length nat2Enc (listBitEnc intBitEnc), pairBitEnc_length nat2Enc (listBitEnc nat2Enc)]
        dsimp only [B] at hScanEq hInitStL hFinStL; rw [hScanEq.1]
        have hOutL' : (listBitEnc nat2Enc (listScanRev ctildeValStepFn (J + 1, 0) ctilde).2).length ≤ 10 * MW := hOutL
        dsimp only; omega)
    (t := 7 * 10 ^ 6 * MW) (by omega) (s := 20 * 10 ^ 3 * MW) (by omega) (by omega)
  have hEndSnd := snd_cost nat2Enc (listBitEnc nat2Enc) (listScanRev ctildeValStepFn (B, 0) ctilde) (l := 20 * MW)
    (by rw [hScanEq.1]; have hOutL' : (listBitEnc nat2Enc (listScanRev ctildeValStepFn (B, 0) ctilde).2).length ≤ 10 * MW := hOutL; omega)
  dsimp only [tmCtildeValRecs, TM2Spec.weaken]
  have hr1 : 2 * 10 ^ 7 * (M + 1) * W = 2 * 10 ^ 7 * MW := by dsimp only [MW]; ring
  have hr2 : 3 * 10 ^ 4 * (M + 1) * W = 3 * 10 ^ 4 * MW := by dsimp only [MW]; ring
  rw [hr1, hr2]
  exact comp_cost _ _ (J, ctilde) hComp1 hEndSnd (l := 35 * MW)
    (by dsimp only [Function.comp_apply]
        rw [pairBitEnc_length nat2Enc (listBitEnc nat2Enc)]
        dsimp only [B] at hScanEq hFinStL; rw [hScanEq.1]
        have hOutL' : (listBitEnc nat2Enc (listScanRev ctildeValStepFn (J + 1, 0) ctilde).2).length ≤ 10 * MW := hOutL
        omega)
    (t := 2 * 10 ^ 7 * MW) (by omega) (s := 3 * 10 ^ 4 * MW) (by omega) (by omega)

attribute [irreducible] tmCtildeValRecs

private abbrev CtildeQrySt := (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))
private abbrev ctildeQryStEnc : CtildeQrySt → List Bool := pairBitEnc nat3Enc nat3Enc

private def ctildeQryEmitFn (s : CtildeQrySt) : List (ℕ × ℕ) :=
  [(logApprox s.1.1 s.1.2.1 (s.2.2.2 - 1) * s.2.1 + s.2.2.1, 0)]

private noncomputable def tmCtildeQryLog (M : MulSpec) :
    TM2Spec ctildeQryStEnc natEnc (fun s => logApprox s.1.1 s.1.2.1 (s.2.2.2 - 1)) :=
  let mP1 := TM2Spec.fst nat3Enc nat3Enc
  let mP2 := TM2Spec.snd nat3Enc nat3Enc
  let mL := TM2Spec.comp mP1 tm3_1
  let mT := TM2Spec.comp mP1 tm3_2
  let mJW := TM2Spec.comp mP2 tm3_3
  let mX := TM2Spec.comp (TM2Spec.pair mJW (TM2Spec.const ctildeQryStEnc natEnc 1)) tmNatSub
  let mRaw := TM2Spec.comp (TM2Spec.pair mL (TM2Spec.pair mT mX)) (tmLogApprox M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCtildeQryLog_cost (M : MulSpec) (s : CtildeQrySt) {W : ℕ}
    (hW : 4 ≤ W) (hL : s.1.1 + 1 ≤ W) (hT : (natEnc s.1.2.1).length + 1 ≤ W)
    (hW2 : (natEnc s.1.2.2).length + 1 ≤ W) (hB : (natEnc s.2.1).length + 1 ≤ W)
    (hJ : (natEnc s.2.2.1).length + 1 ≤ W) (hJW : (natEnc s.2.2.2).length + 1 ≤ W) :
    (tmCtildeQryLog M).timeOf s ≤ 3 * 10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
    (tmCtildeQryLog M).spaceOf s ≤ 11 * 10 ^ 3 * mulSpace M (10 * W + 60) + 15 * 10 ^ 10 * W ^ 2 := by
  rcases s with ⟨⟨L, ⟨T, W₂⟩⟩, ⟨B, ⟨j, jW⟩⟩⟩
  dsimp only at hL hT hW2 hB hJ hJW ⊢
  set M0 := mulTimeBound M (10 * W + 60)
  set MS0 := mulSpace M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [this]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hXL : (natEnc (jW - 1)).length + 1 ≤ W := le_trans (Nat.add_le_add_right (natEnc_length_sub_le jW 1) 1) hJW
  have hFL : (natEnc (logApprox L T (jW - 1))).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T (jW - 1))
    have h2 := natEnc_length_mul_le T (Nat.log 2 (jW - 1) + 1)
    have h3 : Nat.log 2 (jW - 1) ≤ (natEnc (jW - 1)).length := by
      rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 (jW - 1) + 1)).length ≤ W :=
      le_trans (natEnc_length_le_self _) (by omega)
    omega
  have hP1L : (nat3Enc (L, (T, W₂))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hP2L : (nat3Enc (B, (j, jW))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hSL : (pairBitEnc nat3Enc nat3Enc ((L, (T, W₂)), (B, (j, jW)))).length ≤ 25 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  let st : CtildeQrySt := ((L, (T, W₂)), (B, (j, jW)))
  have hP1 := fst_cost nat3Enc nat3Enc st (l := 20 * W) (by dsimp only [st]; omega)
  have hP2 := snd_cost nat3Enc nat3Enc st (l := 20 * W) (by dsimp only [st]; omega)
  have hL' := comp_cost _ tm3_1 st hP1 (tm3_1_cost (L, (T, W₂)) (W := 4 * W) (by dsimp only; omega)) (l := 40 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 3000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hT' := comp_cost _ tm3_2 st hP1 (tm3_2_cost (L, (T, W₂)) (W := 4 * W) (by dsimp only; omega)) (l := 40 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 6000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hJW' := comp_cost _ tm3_3 st hP2 (tm3_3_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 40 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 6000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hC1 := const_cost ctildeQryStEnc natEnc 1 st (l := 30 * W) (by rw [h1L]; dsimp only [ctildeQryStEnc, st]; omega)
  have hPX := pair_cost _ _ st hJW' hC1 (l := 35 * W) (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [h1L]; omega)
    (t := 15 * 10 ^ 3 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hSub : tmNatSub.timeOf (jW, 1) ≤ 40 * W ∧ tmNatSub.spaceOf (jW, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatSub_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatSub_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  have hX := comp_cost _ tmNatSub st hPX hSub (l := 40 * W)
    (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; omega)
    (t := 35 * 10 ^ 3 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hPTX := pair_cost _ _ st hT' hX (l := 35 * W) (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; omega)
    (t := 90 * 10 ^ 3 * W) (by omega) (s := 3000 * W) (by omega) (by omega)
  have hPLTX := pair_cost _ _ st hL' hPTX (l := 40 * W)
    (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 20 * 10 ^ 4 * W) (by omega) (s := 4000 * W) (by omega) (by omega)
  have hLogC : (tmLogApprox M).timeOf (L, (T, jW - 1)) ≤ 10 ^ 25 * U ∧
      (tmLogApprox M).spaceOf (L, (T, jW - 1)) ≤ 10 ^ 4 * MS0 + 10 ^ 11 * W ^ 2 := by
    have ht := tmLogApprox_timeOf_le M (L, (T, jW - 1)); dsimp only at ht
    have hs := tmLogApprox_spaceOf_le M (L, (T, jW - 1)); dsimp only at hs
    set Wl := max L (max (natEnc T).length (natEnc (jW - 1)).length) + 1
    have hWl : Wl ≤ W := by dsimp only [Wl]; omega
    have hWl2 : Wl ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWl 2
    have hMt : mulTimeBound M (10 * Wl + 60) ≤ M0 := mulTimeBound_mono M (by omega)
    have hMs : mulSpace M (10 * Wl + 60) ≤ MS0 := mulSpace_mono M (by omega)
    have hProd : Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2) ≤ U :=
      Nat.mul_le_mul hWl2 (Nat.add_le_add hMt hWl2)
    have h1 : 10 ^ 23 * Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2) ≤ 10 ^ 25 * U := by
      have : 10 ^ 23 * Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2) =
          10 ^ 23 * (Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2)) := by ring
      rw [this]; exact le_trans (Nat.mul_le_mul_left _ hProd) (by linarith only [Nat.zero_le U])
    exact ⟨le_trans ht h1, by dsimp only [MS0] at hMs ⊢; omega⟩
  dsimp only [tmCtildeQryLog, TM2Spec.weaken]
  have hr : 3 * 10 ^ 25 * W ^ 2 * (M0 + W ^ 2) = 3 * 10 ^ 25 * U := by dsimp only [U]; ring
  rw [hr]
  exact comp_cost _ (tmLogApprox M) st hPLTX hLogC (l := 45 * W)
    (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc), pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 3 * 10 ^ 25 * U) (by linarith only [hW_U])
    (s := 11 * 10 ^ 3 * MS0 + 15 * 10 ^ 10 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le MS0]) (by linarith only [hW_W2, Nat.zero_le MS0])

attribute [irreducible] tmCtildeQryLog

private noncomputable def tmCtildeQryEmit (M : MulSpec) :
    TM2Spec ctildeQryStEnc (listBitEnc nat2Enc) ctildeQryEmitFn :=
  let mP2 := TM2Spec.snd nat3Enc nat3Enc
  let mB := TM2Spec.comp mP2 tm3_1
  let mJ := TM2Spec.comp mP2 tm3_2
  let mF := tmCtildeQryLog M
  let mFB := TM2Spec.comp (TM2Spec.pair mF mB) (tmNatMul M)
  let mKey := TM2Spec.comp (TM2Spec.pair mFB mJ) tmNatAdd
  let mRaw := TM2Spec.comp (TM2Spec.pair mKey (TM2Spec.const ctildeQryStEnc natEnc 0)) (tmSingleton nat2Enc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCtildeQryEmit_cost (M : MulSpec) (s : CtildeQrySt) {W : ℕ}
    (hW : 4 ≤ W) (hL : s.1.1 + 1 ≤ W) (hT : (natEnc s.1.2.1).length + 1 ≤ W)
    (hW2 : (natEnc s.1.2.2).length + 1 ≤ W) (hB : (natEnc s.2.1).length + 1 ≤ W)
    (hJ : (natEnc s.2.2.1).length + 1 ≤ W) (hJW : (natEnc s.2.2.2).length + 1 ≤ W) :
    (tmCtildeQryEmit M).timeOf s ≤ 10 ^ 28 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
    (tmCtildeQryEmit M).spaceOf s ≤ 2 * 10 ^ 4 * mulSpace M (10 * W + 60) + 4 * 10 ^ 11 * W ^ 2 := by
  rcases s with ⟨⟨L, ⟨T, W₂⟩⟩, ⟨B, ⟨j, jW⟩⟩⟩
  dsimp only at hL hT hW2 hB hJ hJW ⊢
  set M0 := mulTimeBound M (10 * W + 60)
  set MS0 := mulSpace M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [this]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hM0_U : M0 ≤ U := by
    have : 1 ≤ W ^ 2 := by nlinarith only [hW]
    calc M0 ≤ M0 + W ^ 2 := by omega
      _ = 1 * (M0 + W ^ 2) := (Nat.one_mul _).symm
      _ ≤ W ^ 2 * (M0 + W ^ 2) := Nat.mul_le_mul_right _ this
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hXL : (natEnc (jW - 1)).length + 1 ≤ W := le_trans (Nat.add_le_add_right (natEnc_length_sub_le jW 1) 1) hJW
  have hFL : (natEnc (logApprox L T (jW - 1))).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T (jW - 1))
    have h2 := natEnc_length_mul_le T (Nat.log 2 (jW - 1) + 1)
    have h3 : Nat.log 2 (jW - 1) ≤ (natEnc (jW - 1)).length := by
      rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 (jW - 1) + 1)).length ≤ W :=
      le_trans (natEnc_length_le_self _) (by omega)
    omega
  have hFBL : (natEnc (logApprox L T (jW - 1) * B)).length ≤ 3 * W := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hKeyL : (natEnc (logApprox L T (jW - 1) * B + j)).length ≤ 4 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have hP1L : (nat3Enc (L, (T, W₂))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hP2L : (nat3Enc (B, (j, jW))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hSL : (pairBitEnc nat3Enc nat3Enc ((L, (T, W₂)), (B, (j, jW)))).length ≤ 25 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hRecL : (pairBitEnc natEnc natEnc (logApprox L T (jW - 1) * B + j, 0)).length ≤ 10 * W := by
    rw [pairBitEnc_length]; dsimp only; rw [h0L]; omega
  have hSingL : (listBitEnc nat2Enc [(logApprox L T (jW - 1) * B + j, 0)]).length ≤ 22 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; dsimp only [nat2Enc]; omega
  let st : CtildeQrySt := ((L, (T, W₂)), (B, (j, jW)))
  have hP2 := snd_cost nat3Enc nat3Enc st (l := 20 * W) (by dsimp only [st]; omega)
  have hB' := comp_cost _ tm3_1 st hP2 (tm3_1_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 40 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 3000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hJ' := comp_cost _ tm3_2 st hP2 (tm3_2_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 40 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 6000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hC0 := const_cost ctildeQryStEnc natEnc 0 st (l := 30 * W) (by rw [h0L]; dsimp only [ctildeQryStEnc, st]; omega)
  have hF0 := tmCtildeQryLog_cost M st hW hL hT hW2 hB hJ hJW
  have hF : (tmCtildeQryLog M).timeOf st ≤ 3 * 10 ^ 25 * U ∧
      (tmCtildeQryLog M).spaceOf st ≤ 11 * 10 ^ 3 * MS0 + 15 * 10 ^ 10 * W ^ 2 := by
    have : 3 * 10 ^ 25 * W ^ 2 * (M0 + W ^ 2) = 3 * 10 ^ 25 * U := by dsimp only [U]; ring
    exact ⟨by linarith only [hF0.1, this], hF0.2⟩
  have hPFB := pair_cost _ _ st hF hB' (l := 40 * W) (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; omega)
    (t := 7 * 10 ^ 25 * U) (by linarith only [hW_U])
    (s := 12 * 10 ^ 3 * MS0 + 16 * 10 ^ 10 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le MS0]) (by linarith only [hW_W2, Nat.zero_le MS0])
  have hMulFB : (tmNatMul M).timeOf (logApprox L T (jW - 1), B) ≤ 20 * M0 + 200 * W ∧
      (tmNatMul M).spaceOf (logApprox L T (jW - 1), B) ≤ 20 * MS0 + 200 * W := by
    have ht := tmNatMul_timeOf_le M (logApprox L T (jW - 1), B)
    have hs := tmNatMul_spaceOf_le M (logApprox L T (jW - 1), B)
    have hm1 : M.time ((natEnc (logApprox L T (jW - 1))).length + (natEnc B).length) ≤ M0 :=
      le_mulTimeBound M (by omega)
    have hm2 : M.time ((natEnc (logApprox L T (jW - 1))).length + (natEnc B).length) * maxPushCount M.tm ≤ MS0 :=
      Nat.mul_le_mul_right _ hm1
    exact ⟨by dsimp only at ht; omega, by dsimp only at hs; omega⟩
  have hFB := comp_cost _ (tmNatMul M) st hPFB hMulFB (l := 45 * W)
    (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 2 * 10 ^ 26 * U) (by linarith only [hW_U, hM0_U])
    (s := 13 * 10 ^ 3 * MS0 + 17 * 10 ^ 10 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le MS0]) (by linarith only [hW_W2, Nat.zero_le MS0])
  have hPKey := pair_cost _ _ st hFB hJ' (l := 45 * W) (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; omega)
    (t := 5 * 10 ^ 26 * U) (by linarith only [hW_U])
    (s := 14 * 10 ^ 3 * MS0 + 18 * 10 ^ 10 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le MS0]) (by linarith only [hW_W2, Nat.zero_le MS0])
  have hAddKey : tmNatAdd.timeOf (logApprox L T (jW - 1) * B, j) ≤ 80 * W ∧
      tmNatAdd.spaceOf (logApprox L T (jW - 1) * B, j) ≤ 80 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hKey := comp_cost _ tmNatAdd st hPKey hAddKey (l := 50 * W)
    (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 11 * 10 ^ 26 * U) (by linarith only [hW_U])
    (s := 15 * 10 ^ 3 * MS0 + 19 * 10 ^ 10 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le MS0]) (by linarith only [hW_W2, Nat.zero_le MS0])
  have hPRec := pair_cost _ _ st hKey hC0 (l := 45 * W) (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [h0L]; omega)
    (t := 25 * 10 ^ 26 * U) (by linarith only [hW_U])
    (s := 16 * 10 ^ 3 * MS0 + 2 * 10 ^ 11 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le MS0]) (by linarith only [hW_W2, Nat.zero_le MS0])
  have hSing0 : (tmSingleton nat2Enc).timeOf (logApprox L T (jW - 1) * B + j, 0) ≤ 1500 * W ∧
      (tmSingleton nat2Enc).spaceOf (logApprox L T (jW - 1) * B + j, 0) ≤ 800 * W := by
    rcases tmSingleton_cost nat2Enc (logApprox L T (jW - 1) * B + j, 0) with ⟨h1, h2⟩
    exact ⟨le_trans h1 (by dsimp only [nat2Enc]; omega), le_trans h2 (by dsimp only [nat2Enc]; omega)⟩
  dsimp only [tmCtildeQryEmit, TM2Spec.weaken]
  have hr : 10 ^ 28 * W ^ 2 * (M0 + W ^ 2) = 10 ^ 28 * U := by dsimp only [U]; ring
  rw [hr]
  exact comp_cost _ (tmSingleton nat2Enc) st hPRec hSing0 (l := 70 * W)
    (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; dsimp only [nat2Enc] at hSingL ⊢; omega)
    (t := 10 ^ 28 * U) (by linarith only [hW_U])
    (s := 2 * 10 ^ 4 * MS0 + 4 * 10 ^ 11 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le MS0]) (by linarith only [hW_W2, Nat.zero_le MS0])

attribute [irreducible] tmCtildeQryEmit

private def ctildeQryNextFn (s : CtildeQrySt) : CtildeQrySt :=
  (s.1, (s.2.1, (s.2.2.1 + 1, s.2.2.2 + s.1.2.2)))

private noncomputable def tmCtildeQryNext :
    TM2Spec ctildeQryStEnc ctildeQryStEnc ctildeQryNextFn :=
  let mP1 := TM2Spec.fst nat3Enc nat3Enc
  let mP2 := TM2Spec.snd nat3Enc nat3Enc
  let mW₂ := TM2Spec.comp mP1 tm3_3
  let mB := TM2Spec.comp mP2 tm3_1
  let mJ := TM2Spec.comp mP2 tm3_2
  let mJW := TM2Spec.comp mP2 tm3_3
  let mJ1 := TM2Spec.comp (TM2Spec.pair mJ (TM2Spec.const ctildeQryStEnc natEnc 1)) tmNatAdd
  let mJW1 := TM2Spec.comp (TM2Spec.pair mJW mW₂) tmNatAdd
  let mRaw := TM2Spec.pair mP1 (TM2Spec.pair mB (TM2Spec.pair mJ1 mJW1))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCtildeQryNext_cost (s : CtildeQrySt) {W : ℕ}
    (hW : 4 ≤ W) (hL : (natEnc s.1.1).length ≤ W) (hT : (natEnc s.1.2.1).length ≤ W)
    (hW2 : (natEnc s.1.2.2).length + 1 ≤ W) (hB : (natEnc s.2.1).length ≤ W)
    (hJ : (natEnc s.2.2.1).length + 1 ≤ W) (hJW : (natEnc s.2.2.2).length + 1 ≤ W) :
    tmCtildeQryNext.timeOf s ≤ 10 ^ 6 * W ∧
    tmCtildeQryNext.spaceOf s ≤ 10 ^ 4 * W := by
  rcases s with ⟨⟨L, ⟨T, W₂⟩⟩, ⟨B, ⟨j, jW⟩⟩⟩
  dsimp only at hL hT hW2 hB hJ hJW ⊢
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hJ1L : (natEnc (j + 1)).length ≤ W := le_trans (natEnc_length_succ_le j) (by omega)
  have hJW1L : (natEnc (jW + W₂)).length ≤ W := le_trans (natEnc_length_add_le jW W₂) (by omega)
  have hP1L : (nat3Enc (L, (T, W₂))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hP2L : (nat3Enc (B, (j, jW))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hSL : (pairBitEnc nat3Enc nat3Enc ((L, (T, W₂)), (B, (j, jW)))).length ≤ 25 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  let st : CtildeQrySt := ((L, (T, W₂)), (B, (j, jW)))
  have hP1 := fst_cost nat3Enc nat3Enc st (l := 20 * W) (by dsimp only [st]; omega)
  have hP2 := snd_cost nat3Enc nat3Enc st (l := 20 * W) (by dsimp only [st]; omega)
  have hW2' := comp_cost _ tm3_3 st hP1 (tm3_3_cost (L, (T, W₂)) (W := 4 * W) (by dsimp only; omega)) (l := 40 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 6000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hB' := comp_cost _ tm3_1 st hP2 (tm3_1_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 40 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 3000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hJ' := comp_cost _ tm3_2 st hP2 (tm3_2_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 40 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 6000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hJW' := comp_cost _ tm3_3 st hP2 (tm3_3_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 40 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 6000 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hC1 := const_cost ctildeQryStEnc natEnc 1 st (l := 30 * W) (by rw [h1L]; dsimp only [ctildeQryStEnc, st]; omega)
  have hPJ1 := pair_cost _ _ st hJ' hC1 (l := 35 * W) (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [h1L]; omega)
    (t := 15 * 10 ^ 3 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hAddJ1 : tmNatAdd.timeOf (j, 1) ≤ 40 * W ∧ tmNatAdd.spaceOf (j, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  have hJ1 := comp_cost _ tmNatAdd st hPJ1 hAddJ1 (l := 40 * W)
    (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; omega)
    (t := 35 * 10 ^ 3 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hPJW1 := pair_cost _ _ st hJW' hW2' (l := 35 * W) (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; omega)
    (t := 30 * 10 ^ 3 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hAddJW1 : tmNatAdd.timeOf (jW, W₂) ≤ 40 * W ∧ tmNatAdd.spaceOf (jW, W₂) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hJW1 := comp_cost _ tmNatAdd st hPJW1 hAddJW1 (l := 40 * W)
    (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 70 * 10 ^ 3 * W) (by omega) (s := 2500 * W) (by omega) (by omega)
  have hPJJW := pair_cost _ _ st hJ1 hJW1 (l := 40 * W) (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; omega)
    (t := 22 * 10 ^ 4 * W) (by omega) (s := 3500 * W) (by omega) (by omega)
  have hNext2 := pair_cost _ _ st hB' hPJJW (l := 45 * W)
    (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 46 * 10 ^ 4 * W) (by omega) (s := 5000 * W) (by omega) (by omega)
  have hNext2L : (pairBitEnc natEnc (pairBitEnc natEnc natEnc) (B, (j + 1, jW + W₂))).length ≤ 7 * W := by
    rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
  dsimp only [tmCtildeQryNext, TM2Spec.weaken]
  exact pair_cost _ _ st hP1 hNext2 (l := 55 * W)
    (by dsimp only [Function.comp_apply, ctildeQryStEnc, st]; omega)
    (t := 10 ^ 6 * W) (by omega) (s := 10 ^ 4 * W) (by omega) (by omega)

attribute [irreducible] tmCtildeQryNext

private noncomputable def tmCtildeQryStep (M : MulSpec) :
    TM2Spec (pairBitEnc ctildeQryStEnc unitEnc) (pairBitEnc (listBitEnc nat2Enc) ctildeQryStEnc) ctildeQryStepFn :=
  let mS := TM2Spec.fst ctildeQryStEnc unitEnc
  let mRaw := TM2Spec.pair (TM2Spec.comp mS (tmCtildeQryEmit M)) (TM2Spec.comp mS tmCtildeQryNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCtildeQryStep_cost (M : MulSpec) (a : CtildeQrySt × Unit) {W : ℕ}
    (hW : 4 ≤ W) (hL : a.1.1.1 + 1 ≤ W) (hT : (natEnc a.1.1.2.1).length + 1 ≤ W)
    (hW2 : (natEnc a.1.1.2.2).length + 1 ≤ W) (hB : (natEnc a.1.2.1).length + 1 ≤ W)
    (hJ : (natEnc a.1.2.2.1).length + 1 ≤ W) (hJW : (natEnc a.1.2.2.2).length + 1 ≤ W) :
    (tmCtildeQryStep M).timeOf a ≤ 10 ^ 29 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
    (tmCtildeQryStep M).spaceOf a ≤ 3 * 10 ^ 4 * mulSpace M (10 * W + 60) + 5 * 10 ^ 11 * W ^ 2 := by
  rcases a with ⟨⟨⟨L, ⟨T, W₂⟩⟩, ⟨B, ⟨j, jW⟩⟩⟩, ⟨⟩⟩
  dsimp only at hL hT hW2 hB hJ hJW ⊢
  set M0 := mulTimeBound M (10 * W + 60)
  set MS0 := mulSpace M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [this]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hXL : (natEnc (jW - 1)).length + 1 ≤ W := le_trans (Nat.add_le_add_right (natEnc_length_sub_le jW 1) 1) hJW
  have hFL : (natEnc (logApprox L T (jW - 1))).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T (jW - 1))
    have h2 := natEnc_length_mul_le T (Nat.log 2 (jW - 1) + 1)
    have h3 : Nat.log 2 (jW - 1) ≤ (natEnc (jW - 1)).length := by
      rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 (jW - 1) + 1)).length ≤ W := le_trans (natEnc_length_le_self _) (by omega)
    omega
  have hFBL : (natEnc (logApprox L T (jW - 1) * B)).length ≤ 3 * W := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hKeyL : (natEnc (logApprox L T (jW - 1) * B + j)).length ≤ 4 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have hJ1L : (natEnc (j + 1)).length ≤ W := le_trans (natEnc_length_succ_le j) (by omega)
  have hJW1L : (natEnc (jW + W₂)).length ≤ W := le_trans (natEnc_length_add_le jW W₂) (by omega)
  have hSL : (ctildeQryStEnc ((L, (T, W₂)), (B, (j, jW)))).length ≤ 25 * W := by
    rw [ctildeQryStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc ctildeQryStEnc unitEnc (((L, (T, W₂)), (B, (j, jW))), ())).length ≤ 55 * W := by
    rw [pairBitEnc_length]; dsimp only; change 2 * _ + 2 + 0 ≤ _; omega
  have hNextSL : (ctildeQryStEnc (ctildeQryNextFn ((L, (T, W₂)), (B, (j, jW))))).length ≤ 25 * W := by
    rw [ctildeQryNextFn, ctildeQryStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only; omega
  have hEmitL : (listBitEnc nat2Enc (ctildeQryEmitFn ((L, (T, W₂)), (B, (j, jW))))).length ≤ 22 * W := by
    rw [ctildeQryEmitFn, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil, nat2Enc_length, h0L]; omega
  let inp : CtildeQrySt × Unit := (((L, (T, W₂)), (B, (j, jW))), ())
  have hS := fst_cost ctildeQryStEnc unitEnc inp (l := 30 * W) (by dsimp only [inp]; change _ + 0 + 1 ≤ _; omega)
  have hEm0 := tmCtildeQryEmit_cost M inp.1 hW hL hT hW2 hB hJ hJW
  have hEm0' : (tmCtildeQryEmit M).timeOf inp.1 ≤ 10 ^ 28 * U ∧
      (tmCtildeQryEmit M).spaceOf inp.1 ≤ 2 * 10 ^ 4 * MS0 + 4 * 10 ^ 11 * W ^ 2 := by
    have : 10 ^ 28 * W ^ 2 * (M0 + W ^ 2) = 10 ^ 28 * U := by dsimp only [U]; ring
    exact ⟨by linarith only [hEm0.1, this], hEm0.2⟩
  have hEm := comp_cost _ (tmCtildeQryEmit M) inp hS hEm0' (l := 110 * W)
    (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 3 * 10 ^ 28 * U) (by linarith only [hW_U])
    (s := 22 * 10 ^ 3 * MS0 + 42 * 10 ^ 10 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le MS0]) (by linarith only [hW_W2, Nat.zero_le MS0])
  have hNx0 := tmCtildeQryNext_cost inp.1 hW hLL (by dsimp only [inp]; omega) hW2 (by dsimp only [inp]; omega) hJ hJW
  have hNx := comp_cost _ tmCtildeQryNext inp hS hNx0 (l := 110 * W)
    (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 3 * 10 ^ 6 * W) (by omega) (s := 2 * 10 ^ 4 * W) (by omega) (by omega)
  dsimp only [tmCtildeQryStep, TM2Spec.weaken]
  have hr : 10 ^ 29 * W ^ 2 * (M0 + W ^ 2) = 10 ^ 29 * U := by dsimp only [U]; ring
  rw [hr]
  exact pair_cost _ _ inp hEm hNx (l := 110 * W)
    (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 10 ^ 29 * U) (by linarith only [hW_U])
    (s := 3 * 10 ^ 4 * MS0 + 5 * 10 ^ 11 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le MS0]) (by linarith only [hW_W2, Nat.zero_le MS0])

attribute [irreducible] tmCtildeQryStep

private noncomputable def tmCtildeQryPrep :
    TM2Spec nat4Enc (pairBitEnc ctildeQryStEnc (listBitEnc unitEnc))
      (fun p => (((p.1.1, (p.1.2, p.2.1)), (p.2.2 + 1, (1, p.2.1))), List.replicate p.2.2 ())) :=
  let mL := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mT := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mW₂ := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mJ := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mB := TM2Spec.comp (TM2Spec.pair mJ (TM2Spec.const nat4Enc natEnc 1)) tmNatAdd
  let mInitSt := TM2Spec.pair (TM2Spec.pair mL (TM2Spec.pair mT mW₂))
    (TM2Spec.pair mB (TM2Spec.pair (TM2Spec.const nat4Enc natEnc 1) mW₂))
  let mUnits := TM2Spec.comp mJ tmNatToUnits
  let mRaw := TM2Spec.pair mInitSt mUnits
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCtildeQryPrep_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) {W : ℕ}
    (hW : 4 ≤ W) (hL : (natEnc p.1.1).length ≤ W) (hT : (natEnc p.1.2).length ≤ W)
    (hW2 : (natEnc p.2.1).length ≤ W) (hJ : (natEnc p.2.2).length + 2 ≤ W) :
    let J := p.2.2
    tmCtildeQryPrep.timeOf p ≤ 4 * 10 ^ 5 * (J + 1) * W ∧
    tmCtildeQryPrep.spaceOf p ≤ 6000 * (J + 1) * W := by
  rcases p with ⟨⟨L, T⟩, ⟨W₂, J⟩⟩
  dsimp only at hL hT hW2 hJ ⊢
  set B := J + 1
  set JW := (J + 1) * W
  have hW_JW : W ≤ JW := Nat.le_mul_of_pos_left W (Nat.succ_pos J)
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hBL : (natEnc B).length ≤ W := le_trans (natEnc_length_succ_le J) (by omega)
  have hInitStL : (pairBitEnc nat3Enc nat3Enc ((L, (T, W₂)), (B, (1, W₂)))).length ≤ 25 * W := by
    rw [pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only; rw [h1L]; omega
  have hUnitsL : (listBitEnc unitEnc (List.replicate J ())).length ≤ 2 * JW := by
    rw [listBitEnc_unitEnc_replicate]
    have : J ≤ JW := le_trans (by omega : J ≤ J + 1) (Nat.le_mul_of_pos_right (J + 1) (by omega))
    omega
  let inp : (ℕ × ℕ) × (ℕ × ℕ) := ((L, T), (W₂, J))
  have hInL : (pairBitEnc nat2Enc nat2Enc ((L, T), (W₂, J))).length ≤ 14 * W := by
    rw [pairBitEnc_length, nat2Enc_length, nat2Enc_length]; dsimp only; omega
  have hFst := fst_cost nat2Enc nat2Enc inp (l := 15 * W) (by dsimp only [inp]; rw [nat2Enc_length, nat2Enc_length]; dsimp only; omega)
  have hSnd := snd_cost nat2Enc nat2Enc inp (l := 15 * W) (by dsimp only [inp]; rw [nat2Enc_length, nat2Enc_length]; dsimp only; omega)
  have hL' := comp_cost _ (TM2Spec.fst natEnc natEnc) inp hFst (fst_cost natEnc natEnc (L, T) (l := 5 * W) (by dsimp only; omega))
    (l := 25 * W) (by dsimp only [Function.comp_apply, nat4Enc, inp]; rw [nat2Enc_length]; dsimp only; omega) (t := 1200 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hT' := comp_cost _ (TM2Spec.snd natEnc natEnc) inp hFst (snd_cost natEnc natEnc (L, T) (l := 5 * W) (by dsimp only; omega))
    (l := 25 * W) (by dsimp only [Function.comp_apply, nat4Enc, inp]; rw [nat2Enc_length]; dsimp only; omega) (t := 1200 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hW2' := comp_cost _ (TM2Spec.fst natEnc natEnc) inp hSnd (fst_cost natEnc natEnc (W₂, J) (l := 5 * W) (by dsimp only; omega))
    (l := 25 * W) (by dsimp only [Function.comp_apply, nat4Enc, inp]; rw [nat2Enc_length]; dsimp only; omega) (t := 1200 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hJ' := comp_cost _ (TM2Spec.snd natEnc natEnc) inp hSnd (snd_cost natEnc natEnc (W₂, J) (l := 5 * W) (by dsimp only; omega))
    (l := 25 * W) (by dsimp only [Function.comp_apply, nat4Enc, inp]; rw [nat2Enc_length]; dsimp only; omega) (t := 1200 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hC1 := const_cost nat4Enc natEnc 1 inp (l := 20 * W) (by rw [h1L]; dsimp only [nat4Enc, inp]; omega)
  have hPB := pair_cost _ _ inp hJ' hC1 (l := 20 * W) (by dsimp only [Function.comp_apply, nat4Enc, inp]; rw [h1L]; omega)
    (t := 3600 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hAddB : tmNatAdd.timeOf (J, 1) ≤ 40 * W ∧ tmNatAdd.spaceOf (J, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  have hB' := comp_cost _ tmNatAdd inp hPB hAddB (l := 25 * W)
    (by dsimp only [Function.comp_apply, nat4Enc, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; dsimp only [B] at hBL; omega)
    (t := 8000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hTW2 := pair_cost _ _ inp hT' hW2' (l := 20 * W) (by dsimp only [Function.comp_apply, nat4Enc, inp]; omega)
    (t := 6000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hLTW2 := pair_cost _ _ inp hL' hTW2 (l := 25 * W)
    (by dsimp only [Function.comp_apply, nat4Enc, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 16 * 10 ^ 3 * W) (by omega) (s := 900 * W) (by omega) (by omega)
  have h1W2 := pair_cost _ _ inp hC1 hW2' (l := 20 * W) (by dsimp only [Function.comp_apply, nat4Enc, inp]; rw [h1L]; omega)
    (t := 3600 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hB1W2 := pair_cost _ _ inp hB' h1W2 (l := 25 * W)
    (by dsimp only [Function.comp_apply, nat4Enc, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; dsimp only [B] at hBL; omega)
    (t := 25 * 10 ^ 3 * W) (by omega) (s := 1100 * W) (by omega) (by omega)
  have hInitSt := pair_cost _ _ inp hLTW2 hB1W2 (l := 35 * W)
    (by dsimp only [Function.comp_apply, nat4Enc, inp]
        rw [pairBitEnc_length natEnc nat2Enc, pairBitEnc_length natEnc nat2Enc,
            pairBitEnc_length natEnc natEnc, pairBitEnc_length natEnc natEnc]
        dsimp only; rw [h1L]; dsimp only [B] at hBL; omega)
    (t := 90 * 10 ^ 3 * W) (by omega) (s := 2500 * W) (by omega) (by omega)
  have hTU : tmNatToUnits.timeOf J ≤ 26000 * JW ∧ tmNatToUnits.spaceOf J ≤ 600 * JW := by
    have ht := tmNatToUnits_timeOf_le J
    have hs := tmNatToUnits_spaceOf_le J
    have hmul := Nat.mul_le_mul_left (26000 * (J + 1)) (show (natEnc J).length + 1 ≤ W by omega)
    have hring : 26000 * (J + 1) * W = 26000 * JW := by dsimp only [JW]; ring
    have hJ_JW : J ≤ JW := le_trans (by omega : J ≤ J + 1) (Nat.le_mul_of_pos_right (J + 1) (by omega))
    exact ⟨by nlinarith only [ht, hmul, hring], by omega⟩
  have hUnits := comp_cost _ tmNatToUnits inp hJ' hTU (l := 20 * JW)
    (by dsimp only [Function.comp_apply, nat4Enc, inp]; omega)
    (t := 6 * 10 ^ 4 * JW) (by omega) (s := 1500 * JW) (by omega) (by omega)
  dsimp only [tmCtildeQryPrep, TM2Spec.weaken]
  have hr1 : 4 * 10 ^ 5 * (J + 1) * W = 4 * 10 ^ 5 * JW := by dsimp only [JW]; ring
  have hr2 : 6000 * (J + 1) * W = 6000 * JW := by dsimp only [JW]; ring
  rw [hr1, hr2]
  exact pair_cost _ _ inp hInitSt hUnits (l := 45 * JW)
    (by dsimp only [Function.comp_apply, nat4Enc, ctildeQryStEnc, inp]; dsimp only [B] at hInitStL; change _ + (pairBitEnc nat3Enc nat3Enc _).length + _ + 1 ≤ _; omega)
    (t := 4 * 10 ^ 5 * JW) (by omega) (s := 6000 * JW) (by omega) (by omega)

attribute [irreducible] tmCtildeQryPrep

private noncomputable def tmCtildeQryRecs (M : MulSpec) :
    TM2Spec nat4Enc (listBitEnc nat2Enc) (fun p => ctildeQryRecs p.1.1 p.1.2 p.2.1 p.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.comp tmCtildeQryPrep (tmListScanStream (tmCtildeQryStep M)))
    (TM2Spec.snd ctildeQryStEnc (listBitEnc nat2Enc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCtildeQryRecs_cost (M : MulSpec) (p : (ℕ × ℕ) × (ℕ × ℕ)) {W : ℕ}
    (hW : 4 ≤ W) (hL : p.1.1 + 1 ≤ W) (hT : (natEnc p.1.2).length + 1 ≤ W)
    (hW2 : (natEnc p.2.1).length + 1 ≤ W) (hJ : (natEnc p.2.2).length + 2 ≤ W)
    (hJW : (natEnc ((p.2.2 + 1) * p.2.1)).length + 1 ≤ W) :
    let J := p.2.2
    (tmCtildeQryRecs M).timeOf p ≤ 10 ^ 31 * (J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
    (tmCtildeQryRecs M).spaceOf p ≤ 4 * 10 ^ 4 * mulSpace M (10 * W + 60) + 10 ^ 12 * W ^ 2 + 5 * 10 ^ 4 * (J + 1) * W := by
  rcases p with ⟨⟨L, T⟩, ⟨W₂, J⟩⟩
  dsimp only at hL hT hW2 hJ hJW ⊢
  set B := J + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS0 := mulSpace M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set JW := (J + 1) * W
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [this]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hW_JW : W ≤ JW := Nat.le_mul_of_pos_left W (Nat.succ_pos J)
  have hJW_JU : JW ≤ (J + 1) * U := Nat.mul_le_mul_left (J + 1) hW_U
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hBL : (natEnc B).length + 1 ≤ W := by
    have := natEnc_length_succ_le J; dsimp only [B]; omega
  have hScanEq := listScanRev_ctildeQryStepFn L T W₂ B J 1
  simp only [one_mul] at hScanEq
  have hOutL : (listBitEnc nat2Enc (ctildeQryRecs L T W₂ J)).length ≤ 25 * JW := by
    have hperm := ctildeQryRecs_perm L T W₂ J
    have hbd : ∀ r ∈ ctildeQryRecs L T W₂ J, (nat2Enc r).length ≤ 10 * W := fun r hr => by
      rcases List.mem_map.mp (hperm.mem_iff.mp hr) with ⟨i, hi, rfl⟩
      have hiJ : i < J := List.mem_range.mp hi
      have h1 : (i + 1) * W₂ - 1 ≤ (J + 1) * W₂ := by
        have := Nat.mul_le_mul_right W₂ (show i + 1 ≤ J + 1 by omega); omega
      have hXL : (natEnc ((i + 1) * W₂ - 1)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono h1) 1) hJW
      have hFL : (natEnc (logApprox L T ((i + 1) * W₂ - 1))).length ≤ 2 * W := by
        have ha := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T ((i + 1) * W₂ - 1))
        have hb := natEnc_length_mul_le T (Nat.log 2 ((i + 1) * W₂ - 1) + 1)
        have hc : Nat.log 2 ((i + 1) * W₂ - 1) ≤ (natEnc ((i + 1) * W₂ - 1)).length := by
          rw [natLog2_eq_natEnc_length_sub_one]; omega
        have hd : (natEnc (Nat.log 2 ((i + 1) * W₂ - 1) + 1)).length ≤ W :=
          le_trans (natEnc_length_le_self _) (by omega)
        omega
      have hFBL : (natEnc (logApprox L T ((i + 1) * W₂ - 1) * (J + 1))).length ≤ 3 * W :=
        le_trans (natEnc_length_mul_le _ _) (by dsimp only [B] at hBL; omega)
      have hi1L : (natEnc (i + 1)).length ≤ W :=
        le_trans (natEnc_length_mono (show i + 1 ≤ B by dsimp only [B]; omega)) (by omega)
      have hKeyL : (natEnc (logApprox L T ((i + 1) * W₂ - 1) * (J + 1) + (i + 1))).length ≤ 4 * W :=
        le_trans (natEnc_length_add_le _ _) (by omega)
      rw [nat2Enc_length]; dsimp only; rw [h0L]; omega
    have hlen : (ctildeQryRecs L T W₂ J).length = J := by
      rw [hperm.length_eq, List.length_map, List.length_range]
    have h1 := listBitEnc_length_le_mul nat2Enc hbd
    rw [hlen] at h1
    have h2 : J * (2 * (10 * W) + 2) ≤ (J + 1) * (25 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (J + 1) * (25 * W) = 25 * JW := by dsimp only [JW]; ring
    linarith only [h1, h2, h3]
  have hScanTS :
      listScanTime ctildeQryStEnc unitEnc nat2Enc ctildeQryStepFn (tmCtildeQryStep M).timeOf
          ((L, (T, W₂)), (B, (1, W₂))) (List.replicate J ()) ≤
        J * (3 * 10 ^ 29 * U) ∧
      listScanSpace ctildeQryStEnc unitEnc nat2Enc ctildeQryStepFn (tmCtildeQryStep M).spaceOf
          ((L, (T, W₂)), (B, (1, W₂))) (List.replicate J ()) ≤
        3 * 10 ^ 4 * MS0 + 6 * 10 ^ 11 * W ^ 2 := by
    suffices h : ∀ (cnt j : ℕ), j + cnt = J + 1 →
        listScanTime ctildeQryStEnc unitEnc nat2Enc ctildeQryStepFn (tmCtildeQryStep M).timeOf
            ((L, (T, W₂)), (B, (j, j * W₂))) (List.replicate cnt ()) ≤
          cnt * (3 * 10 ^ 29 * U) ∧
        listScanSpace ctildeQryStEnc unitEnc nat2Enc ctildeQryStepFn (tmCtildeQryStep M).spaceOf
            ((L, (T, W₂)), (B, (j, j * W₂))) (List.replicate cnt ()) ≤
          3 * 10 ^ 4 * MS0 + 6 * 10 ^ 11 * W ^ 2 by
      simpa using h J 1 (by omega)
    intro cnt
    induction cnt with
    | zero =>
      intro j hj
      simp only [List.replicate_zero, listScanTime, listScanSpace, zero_mul]
      have hjL : (natEnc j).length ≤ W := le_trans (natEnc_length_mono (show j ≤ B by dsimp only [B]; omega)) (by omega)
      have hjWL : (natEnc (j * W₂)).length ≤ W :=
        le_trans (natEnc_length_mono (Nat.mul_le_mul_right W₂ (show j ≤ J + 1 by omega))) (by dsimp only [B] at hJW; omega)
      have hSL : (ctildeQryStEnc ((L, (T, W₂)), (B, (j, j * W₂)))).length ≤ 25 * W := by
        rw [ctildeQryStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only; omega
      exact ⟨Nat.zero_le _, by linarith only [hSL, hW_W2, hW, Nat.zero_le MS0]⟩
    | succ cnt ih =>
      intro j hj
      have hstep : j * W₂ + W₂ = (j + 1) * W₂ := by ring
      have hih := ih (j + 1) (by omega)
      have hjL : (natEnc j).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (show j ≤ B by dsimp only [B]; omega)) 1) hBL
      have hj1L : (natEnc (j + 1)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (show j + 1 ≤ B by dsimp only [B]; omega)) 1) hBL
      have hjWL : (natEnc (j * W₂)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (Nat.mul_le_mul_right W₂ (show j ≤ J + 1 by omega))) 1) hJW
      have hj1WL : (natEnc ((j + 1) * W₂)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (Nat.mul_le_mul_right W₂ (show j + 1 ≤ J + 1 by omega))) 1) hJW
      have hstC := tmCtildeQryStep_cost M (((L, (T, W₂)), (B, (j, j * W₂))), ()) hW hL hT hW2 hBL hjL hjWL
      have hSL : (ctildeQryStEnc ((L, (T, W₂)), (B, (j, j * W₂)))).length ≤ 25 * W := by
        rw [ctildeQryStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only; omega
      have hSL' : (ctildeQryStEnc ((L, (T, W₂)), (B, (j + 1, (j + 1) * W₂)))).length ≤ 25 * W := by
        rw [ctildeQryStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only; omega
      have hXL : (natEnc (j * W₂ - 1)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_sub_le _ 1) 1) hjWL
      have hFL : (natEnc (logApprox L T (j * W₂ - 1))).length ≤ 2 * W := by
        have ha := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T (j * W₂ - 1))
        have hb := natEnc_length_mul_le T (Nat.log 2 (j * W₂ - 1) + 1)
        have hc : Nat.log 2 (j * W₂ - 1) ≤ (natEnc (j * W₂ - 1)).length := by
          rw [natLog2_eq_natEnc_length_sub_one]; omega
        have hd : (natEnc (Nat.log 2 (j * W₂ - 1) + 1)).length ≤ W :=
          le_trans (natEnc_length_le_self _) (by omega)
        omega
      have hKeyL : (natEnc (logApprox L T (j * W₂ - 1) * B + j)).length ≤ 4 * W := by
        have := natEnc_length_mul_le (logApprox L T (j * W₂ - 1)) B
        have := natEnc_length_add_le (logApprox L T (j * W₂ - 1) * B) j; omega
      have hEmL : (listBitEnc nat2Enc [(logApprox L T (j * W₂ - 1) * B + j, 0)]).length ≤ 22 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil, nat2Enc_length, h0L]; omega
      have huL : (unitEnc ()).length = 0 := rfl
      rw [List.replicate_succ, listScanTime, listScanSpace]
      dsimp only [ctildeQryStepFn]
      rw [hstep]
      constructor
      · have hring : (cnt + 1) * (3 * 10 ^ 29 * U) = 3 * 10 ^ 29 * U + cnt * (3 * 10 ^ 29 * U) := by ring
        have hstT : (tmCtildeQryStep M).timeOf (((L, (T, W₂)), (B, (j, j * W₂))), ()) ≤ 10 ^ 29 * U := by
          have : 10 ^ 29 * W ^ 2 * (M0 + W ^ 2) = 10 ^ 29 * U := by dsimp only [U]; ring
          linarith only [hstC.1, this]
        linarith only [hstT, hSL, hSL', hEmL, huL, hW_U, hW, hih.1, hring]
      · exact max_le (max_le (by dsimp only [MS0]; linarith only [hstC.2, Nat.zero_le (W ^ 2)])
          (by linarith only [hSL, hSL', hEmL, huL, hW_W2, hW, Nat.zero_le MS0])) hih.2
  have hInitStL : (ctildeQryStEnc ((L, (T, W₂)), (B, (1, W₂)))).length ≤ 25 * W := by
    rw [ctildeQryStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only; rw [h1L]; omega
  have hFinStL : (ctildeQryStEnc ((L, (T, W₂)), (B, (1 + J, (1 + J) * W₂)))).length ≤ 25 * W := by
    have h1J : (natEnc (1 + J)).length ≤ W := by
      have : 1 + J = B := by dsimp only [B]; omega
      rw [this]; omega
    have h1JW : (natEnc ((1 + J) * W₂)).length ≤ W := by
      have : 1 + J = J + 1 := by omega
      rw [this]; dsimp only [B] at hJW; omega
    rw [ctildeQryStEnc, pairBitEnc_length, nat3Enc_length, nat3Enc_length]; dsimp only; omega
  have hUnitsL : (listBitEnc unitEnc (List.replicate J ())).length ≤ 2 * JW := by
    rw [listBitEnc_unitEnc_replicate]
    have : J ≤ JW := le_trans (by omega : J ≤ J + 1) (Nat.le_mul_of_pos_right (J + 1) (by omega))
    omega
  have hScanC : (tmListScanStream (tmCtildeQryStep M)).timeOf (((L, (T, W₂)), (B, (1, W₂))), List.replicate J ()) ≤
        5 * 10 ^ 29 * ((J + 1) * U) ∧
      (tmListScanStream (tmCtildeQryStep M)).spaceOf (((L, (T, W₂)), (B, (1, W₂))), List.replicate J ()) ≤
        3 * 10 ^ 4 * MS0 + 6 * 10 ^ 11 * W ^ 2 + 400 * JW := by
    have ht := tmListScanStream_timeOf_le (tmCtildeQryStep M) (((L, (T, W₂)), (B, (1, W₂))), List.replicate J ())
    have hs := tmListScanStream_spaceOf_le (tmCtildeQryStep M) (((L, (T, W₂)), (B, (1, W₂))), List.replicate J ())
    dsimp only at ht hs; rw [hScanEq.1] at ht hs
    have hmul : J * (3 * 10 ^ 29 * U) ≤ 3 * 10 ^ 29 * ((J + 1) * U) := by
      have := Nat.mul_le_mul_right (3 * 10 ^ 29 * U) (show J ≤ J + 1 by omega)
      linarith only [this, show (J + 1) * (3 * 10 ^ 29 * U) = 3 * 10 ^ 29 * ((J + 1) * U) by ring]
    have hOutL' : (listBitEnc nat2Enc (listScanRev ctildeQryStepFn ((L, (T, W₂)), (B, (1, W₂))) (List.replicate J ())).2).length ≤ 25 * JW := hOutL
    exact ⟨by linarith only [ht, hScanTS.1, hmul, hInitStL, hFinStL, hUnitsL, hW_JW, hJW_JU, hW],
           by linarith only [hs, hScanTS.2, hInitStL, hFinStL, hUnitsL, hOutL', hW_JW, hW, Nat.zero_le MS0, Nat.zero_le (W ^ 2)]⟩
  let inp : (ℕ × ℕ) × (ℕ × ℕ) := ((L, T), (W₂, J))
  have hInL : (nat4Enc ((L, T), (W₂, J))).length ≤ 14 * W := by
    rw [nat4Enc, pairBitEnc_length, nat2Enc_length, nat2Enc_length]; dsimp only; omega
  have hPrep0 := tmCtildeQryPrep_cost inp hW hLL (by dsimp only [inp]; omega) (by dsimp only [inp]; omega) hJ
  have hPrep : tmCtildeQryPrep.timeOf inp ≤ 4 * 10 ^ 5 * JW ∧ tmCtildeQryPrep.spaceOf inp ≤ 6000 * JW := by
    have hr1 : 4 * 10 ^ 5 * (J + 1) * W = 4 * 10 ^ 5 * JW := by dsimp only [JW]; ring
    have hr2 : 6000 * (J + 1) * W = 6000 * JW := by dsimp only [JW]; ring
    exact ⟨by linarith only [hPrep0.1, hr1], by linarith only [hPrep0.2, hr2]⟩
  have hOutL' : (listBitEnc nat2Enc (listScanRev ctildeQryStepFn ((L, (T, W₂)), (B, (1, W₂))) (List.replicate J ())).2).length ≤ 25 * JW := hOutL
  have hComp1 := comp_cost tmCtildeQryPrep (tmListScanStream (tmCtildeQryStep M)) inp hPrep hScanC (l := 160 * JW)
    (by dsimp only [Function.comp_apply, inp]
        rw [pairBitEnc_length ctildeQryStEnc (listBitEnc unitEnc), pairBitEnc_length ctildeQryStEnc (listBitEnc nat2Enc)]
        dsimp only [B] at hScanEq hInitStL hFinStL hOutL'
        rw [hScanEq.1]; dsimp only; omega)
    (t := 2 * 10 ^ 30 * ((J + 1) * U)) (by linarith only [hJW_JU])
    (s := 35 * 10 ^ 3 * MS0 + 7 * 10 ^ 11 * W ^ 2 + 10 ^ 4 * JW)
    (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)]) (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)])
  have hEndSnd := snd_cost ctildeQryStEnc (listBitEnc nat2Enc)
    (listScanRev ctildeQryStepFn ((L, (T, W₂)), (B, (1, W₂))) (List.replicate J ())) (l := 100 * JW)
    (by rw [hScanEq.1]; omega)
  dsimp only [tmCtildeQryRecs, TM2Spec.weaken]
  have hr1 : 10 ^ 31 * (J + 1) * W ^ 2 * (M0 + W ^ 2) = 10 ^ 31 * ((J + 1) * U) := by dsimp only [U]; ring
  have hr2 : 5 * 10 ^ 4 * (J + 1) * W = 5 * 10 ^ 4 * JW := by dsimp only [JW]; ring
  rw [hr1, hr2]
  exact comp_cost _ _ inp hComp1 hEndSnd (l := 140 * JW)
    (by dsimp only [Function.comp_apply, inp]
        rw [pairBitEnc_length ctildeQryStEnc (listBitEnc nat2Enc)]
        dsimp only [B] at hScanEq hFinStL hOutL'
        rw [hScanEq.1]; omega)
    (t := 10 ^ 31 * ((J + 1) * U)) (by linarith only [hJW_JU])
    (s := 4 * 10 ^ 4 * MS0 + 10 ^ 12 * W ^ 2 + 5 * 10 ^ 4 * JW)
    (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)]) (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)])

attribute [irreducible] tmCtildeQryRecs

/-- `FinTM2` machine for Stage C1 (`extractCtilde`).
Input: `(((L, T), (W₂, J)), ctilde)`. Output: `extractCtilde L T W₂ J ctilde`. -/
private noncomputable def tmExtractCtilde (M : MulSpec) :
    TM2Spec (pairBitEnc nat4Enc (listBitEnc intBitEnc)) (listBitEnc natEnc)
      (fun p => extractCtilde p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  let ea := pairBitEnc nat4Enc (listBitEnc intBitEnc)
  let mF := TM2Spec.fst nat4Enc (listBitEnc intBitEnc)
  let mS := TM2Spec.snd nat4Enc (listBitEnc intBitEnc)
  let mJ := TM2Spec.comp (TM2Spec.comp mF (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mVals := TM2Spec.comp (TM2Spec.pair mJ mS) tmCtildeValRecs
  let mQrys := TM2Spec.comp mF (tmCtildeQryRecs M)
  let mSorted := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mVals mQrys) (tmListAppend nat2Enc)) tmMergeSortNatPair
  let mScan := TM2Spec.comp (TM2Spec.pair (TM2Spec.const ea natEnc 0) mSorted) (tmListScanStream tmLookupStep)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd natEnc (listBitEnc natEnc))) (tmListReverse natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExtractCtilde_cost (M : MulSpec) (p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℤ) {W Wv : ℕ}
    (hW : 4 ≤ W) (hWWv : W ≤ Wv)
    (hL : p.1.1.1 + 1 ≤ W) (hT : (natEnc p.1.1.2).length + 1 ≤ W)
    (hW2 : (natEnc p.1.2.1).length + 1 ≤ W) (hJ : (natEnc p.1.2.2).length + 2 ≤ W)
    (hJW : (natEnc ((p.1.2.2 + 1) * p.1.2.1)).length + 1 ≤ W)
    (hMaxKey : (natEnc (p.2.length * (p.1.2.2 + 1))).length + 1 ≤ Wv)
    (hZ : ∀ z ∈ p.2, (natEnc z.natAbs).length + 4 ≤ Wv) :
    let J := p.1.2.2; let N := p.2.length + J + 1
    (tmExtractCtilde M).timeOf p ≤
      10 ^ 34 * (J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
      2 * 10 ^ 10 * N * (Nat.log 2 N + 2) * Wv ∧
    (tmExtractCtilde M).spaceOf p ≤
      10 ^ 5 * mulSpace M (10 * W + 60) + 2 * 10 ^ 12 * W ^ 2 + 10 ^ 6 * N * Wv := by
  rcases p with ⟨⟨⟨L, T⟩, ⟨W₂, J⟩⟩, ctilde⟩
  dsimp only at hL hT hW2 hJ hJW hMaxKey hZ ⊢
  set B := J + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS0 := mulSpace M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set N := ctilde.length + J + 1
  set NWv := N * Wv
  set Nlog := N * (Nat.log 2 N + 2) * Wv
  have hWv4 : 4 ≤ Wv := by omega
  have hW_Wv : W ≤ Wv := hWWv
  have hWv_NWv : Wv ≤ NWv := Nat.le_mul_of_pos_left Wv (by dsimp only [N]; omega)
  have hW_NWv : W ≤ NWv := le_trans hW_Wv hWv_NWv
  have hNWv_Nlog : NWv ≤ Nlog := by
    have : 1 ≤ Nat.log 2 N + 2 := by omega
    calc NWv = N * 1 * Wv := by dsimp only [NWv]; ring
      _ ≤ N * (Nat.log 2 N + 2) * Wv := Nat.mul_le_mul_right Wv (Nat.mul_le_mul_left N this)
  have hCt_NWv : (ctilde.length + 1) * Wv ≤ NWv := Nat.mul_le_mul_right Wv (by dsimp only [N]; omega)
  have hJ_NWv : (J + 1) * W ≤ NWv := Nat.mul_le_mul (by dsimp only [N]; omega) hW_Wv
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  set vs := ctildeValRecs J ctilde
  set qs := ctildeQryRecs L T W₂ J
  set all := vs ++ qs
  set sorted := mergeSortNatPair all
  have hvsLen : vs.length = ctilde.length := by
    rw [(ctildeValRecs_perm J ctilde).length_eq, List.length_map, List.length_range]
  have hqsLen : qs.length = J := by
    rw [(ctildeQryRecs_perm L T W₂ J).length_eq, List.length_map, List.length_range]
  have hallLen : all.length = ctilde.length + J := by simp [all, hvsLen, hqsLen]
  have hsortLen : sorted.length = ctilde.length + J := by
    rw [(mergeSortNatPair_perm all).length_eq, hallLen]
  have hvsBd : ∀ r ∈ vs, (natEnc r.1).length ≤ 4 * Wv ∧ (natEnc r.2).length ≤ Wv := fun r hr => by
    rcases List.mem_map.mp ((ctildeValRecs_perm J ctilde).mem_iff.mp hr) with ⟨v, hv, rfl⟩
    have hvlt : v < ctilde.length := List.mem_range.mp hv
    have h1 : (natEnc (v * (J + 1))).length ≤ Wv :=
      le_trans (natEnc_length_mono (Nat.mul_le_mul_right (J + 1) (le_of_lt hvlt))) (by dsimp only [B] at hMaxKey; omega)
    have hzmem : ctilde.getD v 0 ∈ ctilde := by
      rw [List.getD_eq_getElem _ _ hvlt]; exact List.getElem_mem hvlt
    have h2 : (natEnc (encodeIntPos (ctilde.getD v 0))).length ≤ Wv := by
      unfold encodeIntPos
      have := hZ _ hzmem
      have := natEnc_length_two_mul_le (ctilde.getD v 0).natAbs
      have := natEnc_length_add_le (2 * (ctilde.getD v 0).natAbs) (if ctilde.getD v 0 < 0 then 1 else 0)
      have := natEnc_length_succ_le (2 * (ctilde.getD v 0).natAbs + (if ctilde.getD v 0 < 0 then 1 else 0))
      have : (natEnc (if ctilde.getD v 0 < 0 then 1 else 0)).length ≤ 1 := by split_ifs <;> simp [h0L, h1L]
      omega
    exact ⟨by dsimp only; omega, h2⟩
  have hqsBd : ∀ r ∈ qs, (natEnc r.1).length ≤ 4 * Wv ∧ (natEnc r.2).length ≤ Wv := fun r hr => by
    rcases List.mem_map.mp ((ctildeQryRecs_perm L T W₂ J).mem_iff.mp hr) with ⟨i, hi, rfl⟩
    have hiJ : i < J := List.mem_range.mp hi
    have h1 : (i + 1) * W₂ - 1 ≤ (J + 1) * W₂ := by
      have := Nat.mul_le_mul_right W₂ (show i + 1 ≤ J + 1 by omega); omega
    have hXL : (natEnc ((i + 1) * W₂ - 1)).length + 1 ≤ W :=
      le_trans (Nat.add_le_add_right (natEnc_length_mono h1) 1) hJW
    have hFL : (natEnc (logApprox L T ((i + 1) * W₂ - 1))).length ≤ 2 * W := by
      have ha := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T ((i + 1) * W₂ - 1))
      have hb := natEnc_length_mul_le T (Nat.log 2 ((i + 1) * W₂ - 1) + 1)
      have hc : Nat.log 2 ((i + 1) * W₂ - 1) ≤ (natEnc ((i + 1) * W₂ - 1)).length := by
        rw [natLog2_eq_natEnc_length_sub_one]; omega
      have hd : (natEnc (Nat.log 2 ((i + 1) * W₂ - 1) + 1)).length ≤ W :=
        le_trans (natEnc_length_le_self _) (by omega)
      omega
    have hBL : (natEnc (J + 1)).length ≤ W := le_trans (natEnc_length_succ_le J) (by omega)
    have hFBL : (natEnc (logApprox L T ((i + 1) * W₂ - 1) * (J + 1))).length ≤ 3 * W :=
      le_trans (natEnc_length_mul_le _ _) (by omega)
    have hi1L : (natEnc (i + 1)).length ≤ W :=
      le_trans (natEnc_length_mono (show i + 1 ≤ J + 1 by omega)) (by omega)
    have hKeyL : (natEnc (logApprox L T ((i + 1) * W₂ - 1) * (J + 1) + (i + 1))).length ≤ 4 * W :=
      le_trans (natEnc_length_add_le _ _) (by omega)
    exact ⟨by dsimp only; omega, by dsimp only; rw [h0L]; omega⟩
  have hallBd : ∀ r ∈ all, (natEnc r.1).length ≤ 4 * Wv ∧ (natEnc r.2).length ≤ Wv := fun r hr => by
    rcases List.mem_append.mp hr with h | h
    · exact hvsBd r h
    · exact hqsBd r h
  have hsortBd : ∀ r ∈ sorted, (natEnc r.1).length ≤ 4 * Wv ∧ (natEnc r.2).length ≤ Wv := fun r hr =>
    hallBd r ((mergeSortNatPair_perm all).mem_iff.mp hr)
  have hRecBits : ∀ xs : List (ℕ × ℕ), xs.length ≤ N →
      (∀ r ∈ xs, (natEnc r.1).length ≤ 4 * Wv ∧ (natEnc r.2).length ≤ Wv) →
      (listBitEnc nat2Enc xs).length ≤ 25 * NWv := fun xs hlen hbd => by
    have h1 := listBitEnc_length_le_mul nat2Enc (W := 10 * Wv) (fun r hr => by
      rcases hbd r hr with ⟨ha, hb⟩; rw [nat2Enc_length]; omega)
    have h2 : xs.length * (2 * (10 * Wv) + 2) ≤ N * (25 * Wv) := Nat.mul_le_mul hlen (by omega)
    have h3 : N * (25 * Wv) = 25 * NWv := by dsimp only [NWv]; ring
    linarith only [h1, h2, h3]
  have hvsL : (listBitEnc nat2Enc vs).length ≤ 25 * NWv := hRecBits vs (by omega) hvsBd
  have hqsL : (listBitEnc nat2Enc qs).length ≤ 25 * NWv := hRecBits qs (by omega) hqsBd
  have hallL : (listBitEnc nat2Enc all).length ≤ 25 * NWv := hRecBits all (by omega) hallBd
  have hsortL : (listBitEnc nat2Enc sorted).length ≤ 25 * NWv := hRecBits sorted (by omega) hsortBd
  have hCtL : (listBitEnc intBitEnc ctilde).length ≤ 3 * NWv := by
    have h1 := listBitEnc_length_le_mul intBitEnc (W := Wv) (fun z hz => by
      rw [intBitEnc_length]; have := hZ z hz; omega)
    have h2 : ctilde.length * (2 * Wv + 2) ≤ N * (3 * Wv) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * (3 * Wv) = 3 * NWv := by dsimp only [NWv]; ring
    linarith only [h1, h2, h3]
  let inp : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℤ := (((L, T), (W₂, J)), ctilde)
  have hFstL : (nat4Enc ((L, T), (W₂, J))).length ≤ 14 * W := by
    rw [nat4Enc, pairBitEnc_length, nat2Enc_length, nat2Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat4Enc (listBitEnc intBitEnc) (((L, T), (W₂, J)), ctilde)).length ≤ 35 * NWv := by
    rw [pairBitEnc_length]; dsimp only; omega
  -- Scan bounds for `tmLookupStep` on `sorted`
  have hScanTS :
      (natEnc (listScanRev lookupStepFn 0 sorted).1).length ≤ Wv ∧
      (listBitEnc natEnc (listScanRev lookupStepFn 0 sorted).2).length ≤ 3 * NWv ∧
      listScanTime natEnc nat2Enc natEnc lookupStepFn tmLookupStep.timeOf 0 sorted ≤
        sorted.length * (5 * 10 ^ 4 * (4 * Wv)) ∧
      listScanSpace natEnc nat2Enc natEnc lookupStepFn tmLookupStep.spaceOf 0 sorted ≤
        5000 * Wv := by
    suffices h : ∀ (xs : List (ℕ × ℕ)) (st : ℕ),
        (natEnc st).length ≤ Wv →
        (∀ r ∈ xs, (natEnc r.1).length ≤ 4 * Wv ∧ (natEnc r.2).length ≤ Wv) →
        (natEnc (listScanRev lookupStepFn st xs).1).length ≤ Wv ∧
        (listBitEnc natEnc (listScanRev lookupStepFn st xs).2).length ≤ xs.length * (3 * Wv) ∧
        listScanTime natEnc nat2Enc natEnc lookupStepFn tmLookupStep.timeOf st xs ≤
          xs.length * (5 * 10 ^ 4 * (4 * Wv)) ∧
        listScanSpace natEnc nat2Enc natEnc lookupStepFn tmLookupStep.spaceOf st xs ≤ 5000 * Wv by
      have h0 := h sorted 0 (by rw [h0L]; omega) hsortBd
      have hmul3 : sorted.length * (3 * Wv) ≤ 3 * NWv := by
        have h1 := Nat.mul_le_mul_right (3 * Wv) (show sorted.length ≤ N by omega)
        have h2 : N * (3 * Wv) = 3 * NWv := by dsimp only [NWv]; ring
        linarith only [h1, h2]
      refine ⟨h0.1, le_trans h0.2.1 hmul3, h0.2.2.1, h0.2.2.2⟩
    intro xs
    induction xs with
    | nil =>
      intro st hst _
      simp only [listScanRev, listScanTime, listScanSpace, listBitEnc, List.length_nil, zero_mul]
      exact ⟨hst, by omega, by omega, by omega⟩
    | cons r xs ih =>
      intro st hst hxs
      rcases hxs r (List.mem_cons_self ..) with ⟨hr1, hr2⟩
      have hst' : (natEnc (lookupStepFn (st, r)).2).length ≤ Wv := by
        unfold lookupStepFn; split_ifs <;> assumption
      have hih := ih (lookupStepFn (st, r)).2 hst' (fun y hy => hxs y (List.mem_cons_of_mem r hy))
      have hstepC := tmLookupStep_cost (st, r) (W := 4 * Wv) (by omega) (by dsimp only; omega) hr1 (by dsimp only; omega)
      have hrL : (nat2Enc r).length ≤ 10 * Wv := by rw [nat2Enc_length]; omega
      have hEmL : (listBitEnc natEnc (lookupStepFn (st, r)).1).length ≤ 3 * Wv := by
        unfold lookupStepFn; split_ifs
        · rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
        · simp only [listBitEnc, List.length_nil]; omega
      rw [listScanRev, listScanTime, listScanSpace, List.length_cons]
      refine ⟨hih.1, ?_, ?_, ?_⟩
      · rw [listBitEnc_append, List.length_append]
        have : (xs.length + 1) * (3 * Wv) = xs.length * (3 * Wv) + 3 * Wv := by ring
        omega
      · have : (xs.length + 1) * (5 * 10 ^ 4 * (4 * Wv)) = 5 * 10 ^ 4 * (4 * Wv) + xs.length * (5 * 10 ^ 4 * (4 * Wv)) := by ring
        omega
      · exact max_le (max_le (by omega) (by omega)) hih.2.2.2
  have hScanC : (tmListScanStream tmLookupStep).timeOf (0, sorted) ≤ 3 * 10 ^ 5 * NWv ∧
      (tmListScanStream tmLookupStep).spaceOf (0, sorted) ≤ 6000 * NWv := by
    rcases hScanTS with ⟨hS1, hS2, hS3, hS4⟩
    have ht := tmListScanStream_timeOf_le tmLookupStep (0, sorted); dsimp only at ht
    have hs := tmListScanStream_spaceOf_le tmLookupStep (0, sorted); dsimp only at hs
    have hmul : sorted.length * (5 * 10 ^ 4 * (4 * Wv)) ≤ 20 * 10 ^ 4 * NWv := by
      have := Nat.mul_le_mul_right (20 * 10 ^ 4 * Wv) (show sorted.length ≤ N by omega)
      linarith only [this, show sorted.length * (5 * 10 ^ 4 * (4 * Wv)) = sorted.length * (20 * 10 ^ 4 * Wv) by ring,
        show N * (20 * 10 ^ 4 * Wv) = 20 * 10 ^ 4 * NWv by dsimp only [NWv]; ring]
    rw [h0L] at ht hs
    exact ⟨by omega, by omega⟩
  have hF := fst_cost nat4Enc (listBitEnc intBitEnc) inp (l := 40 * NWv) (by dsimp only [inp]; omega)
  have hS := snd_cost nat4Enc (listBitEnc intBitEnc) inp (l := 40 * NWv) (by dsimp only [inp]; omega)
  have hFS := comp_cost _ (TM2Spec.snd nat2Enc nat2Enc) inp hF (snd_cost nat2Enc nat2Enc ((L, T), (W₂, J)) (l := 15 * W) (by rw [nat2Enc_length, nat2Enc_length]; dsimp only; omega))
    (l := 60 * NWv) (by dsimp only [Function.comp_apply, inp]; dsimp only [nat4Enc] at hFstL; rw [nat2Enc_length]; dsimp only; omega)
    (t := 3000 * NWv) (by omega) (s := 600 * NWv) (by omega) (by omega)
  have hJ' := comp_cost _ (TM2Spec.snd natEnc natEnc) inp hFS (snd_cost natEnc natEnc (W₂, J) (l := 5 * W) (by dsimp only; omega))
    (l := 50 * NWv) (by dsimp only [Function.comp_apply, inp]; rw [nat2Enc_length]; dsimp only; omega)
    (t := 8000 * NWv) (by omega) (s := 900 * NWv) (by omega) (by omega)
  have hPVal := pair_cost _ _ inp hJ' hS (l := 45 * NWv) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 2 * 10 ^ 4 * NWv) (by omega) (s := 1500 * NWv) (by omega) (by omega)
  have hVals0 := tmCtildeValRecs_cost J ctilde hWv4 (by omega) hMaxKey hZ
  have hVals0' : tmCtildeValRecs.timeOf (J, ctilde) ≤ 2 * 10 ^ 7 * NWv ∧
      tmCtildeValRecs.spaceOf (J, ctilde) ≤ 3 * 10 ^ 4 * NWv := by
    have hr1 : 2 * 10 ^ 7 * (ctilde.length + 1) * Wv = 2 * 10 ^ 7 * ((ctilde.length + 1) * Wv) := by ring
    have hr2 : 3 * 10 ^ 4 * (ctilde.length + 1) * Wv = 3 * 10 ^ 4 * ((ctilde.length + 1) * Wv) := by ring
    exact ⟨by linarith only [hVals0.1, hr1, hCt_NWv], by linarith only [hVals0.2, hr2, hCt_NWv]⟩
  have hVals := comp_cost _ tmCtildeValRecs inp hPVal hVals0' (l := 70 * NWv)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc (listBitEnc intBitEnc)]; dsimp only [vs] at hvsL; dsimp only; omega)
    (t := 5 * 10 ^ 7 * NWv) (by omega) (s := 5 * 10 ^ 4 * NWv) (by omega) (by omega)
  have hQrys0 := tmCtildeQryRecs_cost M ((L, T), (W₂, J)) hW hL hT hW2 hJ hJW
  have hQrys0' : (tmCtildeQryRecs M).timeOf ((L, T), (W₂, J)) ≤ 10 ^ 31 * ((J + 1) * U) ∧
      (tmCtildeQryRecs M).spaceOf ((L, T), (W₂, J)) ≤ 4 * 10 ^ 4 * MS0 + 10 ^ 12 * W ^ 2 + 5 * 10 ^ 4 * NWv := by
    have hr1 : 10 ^ 31 * (J + 1) * W ^ 2 * (M0 + W ^ 2) = 10 ^ 31 * ((J + 1) * U) := by dsimp only [U]; ring
    have hr2 : 5 * 10 ^ 4 * (J + 1) * W = 5 * 10 ^ 4 * ((J + 1) * W) := by ring
    exact ⟨by linarith only [hQrys0.1, hr1], by dsimp only [MS0]; linarith only [hQrys0.2, hr2, hJ_NWv]⟩
  have hQrys := comp_cost _ (tmCtildeQryRecs M) inp hF hQrys0' (l := 80 * NWv)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [qs] at hqsL; omega)
    (t := 25 * 10 ^ 30 * ((J + 1) * U) + 10 ^ 4 * NWv) (by linarith only [Nat.zero_le ((J + 1) * U)])
    (s := 5 * 10 ^ 4 * MS0 + 11 * 10 ^ 11 * W ^ 2 + 6 * 10 ^ 4 * NWv)
    (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)]) (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)])
  have hPVQ := pair_cost _ _ inp hVals hQrys (l := 90 * NWv)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [vs, qs] at hvsL hqsL; omega)
    (t := 6 * 10 ^ 31 * ((J + 1) * U) + 12 * 10 ^ 7 * NWv) (by linarith only [Nat.zero_le ((J + 1) * U)])
    (s := 6 * 10 ^ 4 * MS0 + 12 * 10 ^ 11 * W ^ 2 + 15 * 10 ^ 4 * NWv)
    (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)]) (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)])
  have hApp0 : (tmListAppend nat2Enc).timeOf (vs, qs) ≤ 400 * NWv ∧ (tmListAppend nat2Enc).spaceOf (vs, qs) ≤ 200 * NWv :=
    ⟨le_trans (tmListAppend_timeOf_le nat2Enc (vs, qs)) (by dsimp only; omega),
     le_trans (tmListAppend_spaceOf_le nat2Enc (vs, qs)) (by dsimp only; omega)⟩
  have hApp := comp_cost _ (tmListAppend nat2Enc) inp hPVQ hApp0 (l := 150 * NWv)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length (listBitEnc nat2Enc) (listBitEnc nat2Enc)]; dsimp only [all, vs, qs] at hallL hvsL hqsL; dsimp only; omega)
    (t := 15 * 10 ^ 31 * ((J + 1) * U) + 3 * 10 ^ 8 * NWv) (by linarith only [Nat.zero_le ((J + 1) * U)])
    (s := 65 * 10 ^ 3 * MS0 + 13 * 10 ^ 11 * W ^ 2 + 20 * 10 ^ 4 * NWv)
    (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)]) (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)])
  have hSort0 : tmMergeSortNatPair.timeOf all ≤ 2 * 10 ^ 4 * Nlog ∧ tmMergeSortNatPair.spaceOf all ≤ 400 * NWv := by
    have h := tmMergeSortNatPair_cost all (W := 4 * Wv) (fun r hr => (hallBd r hr).1)
    have hlog : Nat.log 2 (all.length + 1) + 2 = Nat.log 2 N + 2 := by rw [hallLen]
    have hinner : (listBitEnc nat2Enc all).length + all.length * (4 * Wv + 1) + 1 ≤ 31 * NWv := by
      have h1 : all.length * (4 * Wv + 1) ≤ N * (5 * Wv) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : N * (5 * Wv) = 5 * NWv := by dsimp only [NWv]; ring
      omega
    have hmul : 400 * (Nat.log 2 N + 2) * (31 * NWv) = 12400 * Nlog := by dsimp only [Nlog, NWv]; ring
    exact ⟨le_trans h.1 (by rw [hlog]; nlinarith only [hinner, hmul]), by omega⟩
  have hSorted := comp_cost _ tmMergeSortNatPair inp hApp hSort0 (l := 100 * NWv)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [sorted, all, vs, qs] at hsortL hallL; omega)
    (t := 32 * 10 ^ 31 * ((J + 1) * U) + 7 * 10 ^ 8 * Nlog) (by linarith only [hNWv_Nlog, Nat.zero_le ((J + 1) * U)])
    (s := 7 * 10 ^ 4 * MS0 + 14 * 10 ^ 11 * W ^ 2 + 30 * 10 ^ 4 * NWv)
    (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)]) (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)])
  have hC0 := const_cost (pairBitEnc nat4Enc (listBitEnc intBitEnc)) natEnc 0 inp (l := 40 * NWv) (by rw [h0L]; dsimp only [inp]; omega)
  have hPScan := pair_cost _ _ inp hC0 hSorted (l := 70 * NWv)
    (by dsimp only [Function.comp_apply, inp]; rw [h0L]; dsimp only [sorted, all, vs, qs] at hsortL; omega)
    (t := 65 * 10 ^ 31 * ((J + 1) * U) + 15 * 10 ^ 8 * Nlog) (by linarith only [hNWv_Nlog, Nat.zero_le ((J + 1) * U)])
    (s := 75 * 10 ^ 3 * MS0 + 15 * 10 ^ 11 * W ^ 2 + 40 * 10 ^ 4 * NWv)
    (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)]) (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)])
  have hS1 : (natEnc (listScanRev lookupStepFn 0 sorted).1).length ≤ Wv := hScanTS.1
  have hS2 : (listBitEnc natEnc (listScanRev lookupStepFn 0 sorted).2).length ≤ 3 * NWv := hScanTS.2.1
  have hScanOutL : (pairBitEnc natEnc (listBitEnc natEnc) (listScanRev lookupStepFn 0 sorted)).length ≤ 10 * NWv := by
    rw [pairBitEnc_length]; omega
  have hScan := comp_cost _ (tmListScanStream tmLookupStep) inp hPScan hScanC (l := 80 * NWv)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc (listBitEnc nat2Enc)]; dsimp only; rw [h0L]
        dsimp only [sorted, all, vs, qs] at hsortL hScanOutL; omega)
    (t := 15 * 10 ^ 32 * ((J + 1) * U) + 35 * 10 ^ 8 * Nlog) (by linarith only [hNWv_Nlog, Nat.zero_le ((J + 1) * U)])
    (s := 8 * 10 ^ 4 * MS0 + 16 * 10 ^ 11 * W ^ 2 + 50 * 10 ^ 4 * NWv)
    (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)]) (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)])
  have hEndSnd := snd_cost natEnc (listBitEnc natEnc) (listScanRev lookupStepFn 0 sorted) (l := 15 * NWv) (by omega)
  have hSndScan := comp_cost _ _ inp hScan hEndSnd (l := 60 * NWv)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [sorted, all, vs, qs] at hScanOutL hS2; omega)
    (t := 35 * 10 ^ 32 * ((J + 1) * U) + 8 * 10 ^ 9 * Nlog) (by linarith only [hNWv_Nlog, Nat.zero_le ((J + 1) * U)])
    (s := 9 * 10 ^ 4 * MS0 + 17 * 10 ^ 11 * W ^ 2 + 60 * 10 ^ 4 * NWv)
    (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)]) (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)])
  have hRev0 : (tmListReverse natEnc).timeOf (listScanRev lookupStepFn 0 sorted).2 ≤ 100 * NWv ∧
      (tmListReverse natEnc).spaceOf (listScanRev lookupStepFn 0 sorted).2 ≤ 50 * NWv :=
    ⟨le_trans (tmListReverse_timeOf_le natEnc _) (by omega),
     le_trans (tmListReverse_spaceOf_le natEnc _) (by omega)⟩
  have hOutL : (listBitEnc natEnc (listScanRev lookupStepFn 0 sorted).2.reverse).length ≤ 3 * NWv := by
    rw [listBitEnc_reverse_length]; exact hS2
  dsimp only [tmExtractCtilde, TM2Spec.weaken]
  have hr1 : 10 ^ 34 * (J + 1) * W ^ 2 * (M0 + W ^ 2) = 10 ^ 34 * ((J + 1) * U) := by dsimp only [U]; ring
  have hr2 : 2 * 10 ^ 10 * N * (Nat.log 2 N + 2) * Wv = 2 * 10 ^ 10 * Nlog := by dsimp only [Nlog]; ring
  have hr3 : 10 ^ 6 * N * Wv = 10 ^ 6 * NWv := by dsimp only [NWv]; ring
  rw [hr1, hr2, hr3]
  exact comp_cost _ (tmListReverse natEnc) inp hSndScan hRev0 (l := 50 * NWv)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [sorted, all, vs, qs] at hOutL hS2; omega)
    (t := 10 ^ 34 * ((J + 1) * U) + 2 * 10 ^ 10 * Nlog) (by linarith only [hNWv_Nlog, Nat.zero_le ((J + 1) * U)])
    (s := 10 ^ 5 * MS0 + 2 * 10 ^ 12 * W ^ 2 + 10 ^ 6 * NWv)
    (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)]) (by linarith only [Nat.zero_le MS0, Nat.zero_le (W ^ 2)])

attribute [irreducible] tmExtractCtilde

/-! ### Stage C2 (`tmExtractPiSmall`) -/

private noncomputable def tmPrimeRecStep (M : MulSpec) :
    TM2Spec nat2Enc (pairBitEnc (listBitEnc nat2Enc) natEnc) primeRecStepFn :=
  let mB := TM2Spec.fst natEnc natEnc
  let mP := TM2Spec.snd natEnc natEnc
  let mPB := TM2Spec.comp (TM2Spec.pair mP mB) (tmNatMul M)
  let mEmit := TM2Spec.comp (TM2Spec.pair mPB (TM2Spec.const nat2Enc natEnc 1)) (tmSingleton nat2Enc)
  let mRaw := TM2Spec.pair mEmit mB
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPrimeRecStep_cost (M : MulSpec) (a : ℕ × ℕ) {W : ℕ}
    (hW : 4 ≤ W) (hB : (natEnc a.1).length + 1 ≤ W) (hP : (natEnc a.2).length + 1 ≤ W) :
    (tmPrimeRecStep M).timeOf a ≤ 400 * mulTimeBound M (2 * W) + 10 ^ 5 * W ∧
    (tmPrimeRecStep M).spaceOf a ≤ 40 * mulSpace M (2 * W) + 5000 * W := by
  set M0 := mulTimeBound M (2 * W)
  set MS0 := mulSpace M (2 * W)
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hPBL : (natEnc (a.2 * a.1)).length ≤ 2 * W := le_trans (natEnc_length_mul_le a.2 a.1) (by omega)
  have hInL : (pairBitEnc natEnc natEnc a).length ≤ 4 * W := by rw [pairBitEnc_length]; omega
  have hRecL : (pairBitEnc natEnc natEnc (a.2 * a.1, 1)).length ≤ 5 * W := by
    rw [pairBitEnc_length]; dsimp only; rw [h1L]; omega
  have hEmL : (listBitEnc nat2Enc [(a.2 * a.1, 1)]).length ≤ 12 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; dsimp only [nat2Enc]; omega
  have hB' := fst_cost natEnc natEnc a (l := 5 * W) (by omega)
  have hP' := snd_cost natEnc natEnc a (l := 5 * W) (by omega)
  have hPPB := pair_cost _ _ a hP' hB' (l := 10 * W) (by omega)
    (t := 1000 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hMul0 : (tmNatMul M).timeOf (a.2, a.1) ≤ 10 * M0 + 150 * W ∧
      (tmNatMul M).spaceOf (a.2, a.1) ≤ 10 * MS0 + 150 * W := by
    have ht := tmNatMul_timeOf_le M (a.2, a.1)
    have hs := tmNatMul_spaceOf_le M (a.2, a.1)
    have hm1 : M.time ((natEnc a.2).length + (natEnc a.1).length) ≤ M0 := le_mulTimeBound M (by omega)
    have hm2 : M.time ((natEnc a.2).length + (natEnc a.1).length) * maxPushCount M.tm ≤ MS0 :=
      Nat.mul_le_mul_right _ hm1
    exact ⟨by dsimp only at ht; omega, by dsimp only at hs; omega⟩
  have hPB := comp_cost _ (tmNatMul M) a hPPB hMul0 (l := 12 * W)
    (by rw [pairBitEnc_length natEnc natEnc, pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 30 * M0 + 4000 * W) (by omega) (s := 15 * MS0 + 600 * W) (by omega) (by omega)
  have hC1 := const_cost nat2Enc natEnc 1 a (l := 8 * W) (by rw [h1L]; dsimp only [nat2Enc]; omega)
  have hPRec := pair_cost _ _ a hPB hC1 (l := 10 * W) (by dsimp only [Function.comp_apply, nat2Enc]; rw [h1L]; omega)
    (t := 70 * M0 + 12 * 10 ^ 3 * W) (by omega) (s := 20 * MS0 + 1000 * W) (by omega) (by omega)
  have hSing0 : (tmSingleton nat2Enc).timeOf (a.2 * a.1, 1) ≤ 600 * W ∧
      (tmSingleton nat2Enc).spaceOf (a.2 * a.1, 1) ≤ 300 * W := by
    rcases tmSingleton_cost nat2Enc (a.2 * a.1, 1) with ⟨h1, h2⟩
    exact ⟨le_trans h1 (by dsimp only [nat2Enc]; omega), le_trans h2 (by dsimp only [nat2Enc]; omega)⟩
  have hEmit := comp_cost _ (tmSingleton nat2Enc) a hPRec hSing0 (l := 25 * W)
    (by dsimp only [Function.comp_apply]; dsimp only [nat2Enc] at hEmL ⊢; omega)
    (t := 150 * M0 + 4 * 10 ^ 4 * W) (by omega) (s := 30 * MS0 + 2500 * W) (by omega) (by omega)
  dsimp only [tmPrimeRecStep, TM2Spec.weaken]
  exact pair_cost _ _ a hEmit hB' (l := 20 * W) (by omega)
    (t := 400 * M0 + 10 ^ 5 * W) (by omega) (s := 40 * MS0 + 5000 * W) (by omega) (by omega)

attribute [irreducible] tmPrimeRecStep

private noncomputable def tmPrimeRecs (M : MulSpec) :
    TM2Spec (pairBitEnc natEnc (listBitEnc natEnc)) (listBitEnc nat2Enc) (fun p => primeRecs p.1 p.2) :=
  let ea := pairBitEnc natEnc (listBitEnc natEnc)
  let mB := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.fst natEnc (listBitEnc natEnc)) (TM2Spec.const ea natEnc 1)) tmNatAdd
  let mInit := TM2Spec.pair mB (TM2Spec.snd natEnc (listBitEnc natEnc))
  let mRaw := TM2Spec.comp (TM2Spec.comp mInit (tmListScanStream (tmPrimeRecStep M)))
    (TM2Spec.snd natEnc (listBitEnc nat2Enc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPrimeRecs_cost (M : MulSpec) (J : ℕ) (primes : List ℕ) {W : ℕ}
    (hW : 4 ≤ W) (hJ : (natEnc J).length + 2 ≤ W)
    (hP : ∀ p ∈ primes, (natEnc p).length + 1 ≤ W) :
    (tmPrimeRecs M).timeOf (J, primes) ≤
      10 ^ 7 * (primes.length + 1) * (mulTimeBound M (2 * W) + W) ∧
    (tmPrimeRecs M).spaceOf (J, primes) ≤
      100 * mulSpace M (2 * W) + 3 * 10 ^ 4 * (primes.length + 1) * W := by
  set B := J + 1
  set M0 := mulTimeBound M (2 * W)
  set MS0 := mulSpace M (2 * W)
  set U := M0 + W
  set P := primes.length
  set PW := (P + 1) * W
  set PU := (P + 1) * U
  have hW_U : W ≤ U := by dsimp only [U]; omega
  have hW_PW : W ≤ PW := Nat.le_mul_of_pos_left W (Nat.succ_pos P)
  have hPW_PU : PW ≤ PU := Nat.mul_le_mul_left (P + 1) hW_U
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hBL : (natEnc B).length + 1 ≤ W := by
    have := natEnc_length_succ_le J; dsimp only [B]; omega
  have hPrL : (listBitEnc natEnc primes).length ≤ 3 * PW := by
    have h1 := listBitEnc_length_le_mul natEnc (W := W) (fun p hp => by have := hP p hp; omega)
    have h2 : P * (2 * W + 2) ≤ (P + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (P + 1) * (3 * W) = 3 * PW := by dsimp only [PW]; ring
    linarith only [h1, h2, h3]
  have hInL : (pairBitEnc natEnc (listBitEnc natEnc) (J, primes)).length ≤ 3 * W + 3 * PW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hScanEq := listScanRev_primeRecStepFn B primes
  have hOutL : (listBitEnc nat2Enc (primeRecs J primes)).length ≤ 14 * PW := by
    have hperm := primeRecs_perm J primes
    have hbd : ∀ r ∈ primeRecs J primes, (nat2Enc r).length ≤ 5 * W := fun r hr => by
      rcases List.mem_map.mp (hperm.mem_iff.mp hr) with ⟨p, hp, rfl⟩
      have hpW := hP p hp
      have h1 : (natEnc (p * (J + 1))).length ≤ 2 * W := by
        have := natEnc_length_mul_le p (J + 1); dsimp only [B] at hBL; omega
      rw [nat2Enc_length]; dsimp only; rw [h1L]; omega
    have hlen : (primeRecs J primes).length = P := by rw [hperm.length_eq, List.length_map]
    have h1 := listBitEnc_length_le_mul nat2Enc hbd
    rw [hlen] at h1
    have h2 : P * (2 * (5 * W) + 2) ≤ (P + 1) * (14 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (P + 1) * (14 * W) = 14 * PW := by dsimp only [PW]; ring
    linarith only [h1, h2, h3]
  have hScanTS :
      listScanTime natEnc natEnc nat2Enc primeRecStepFn (tmPrimeRecStep M).timeOf B primes ≤
        P * (3 * 10 ^ 5 * U) ∧
      listScanSpace natEnc natEnc nat2Enc primeRecStepFn (tmPrimeRecStep M).spaceOf B primes ≤
        40 * MS0 + 10 ^ 4 * W := by
    suffices h : ∀ (ps : List ℕ), (∀ p ∈ ps, (natEnc p).length + 1 ≤ W) →
        listScanTime natEnc natEnc nat2Enc primeRecStepFn (tmPrimeRecStep M).timeOf B ps ≤
          ps.length * (3 * 10 ^ 5 * U) ∧
        listScanSpace natEnc natEnc nat2Enc primeRecStepFn (tmPrimeRecStep M).spaceOf B ps ≤
          40 * MS0 + 10 ^ 4 * W from h primes hP
    intro ps
    induction ps with
    | nil =>
      intro _
      simp only [listScanTime, listScanSpace, List.length_nil, zero_mul]
      exact ⟨Nat.zero_le _, by omega⟩
    | cons p ps ih =>
      intro hps
      have hp := hps p (List.mem_cons_self ..)
      have hih := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
      have hstC := tmPrimeRecStep_cost M (B, p) hW hBL hp
      have hPBL : (natEnc (p * B)).length ≤ 2 * W := le_trans (natEnc_length_mul_le p B) (by omega)
      have hEmL : (listBitEnc nat2Enc [(p * B, 1)]).length ≤ 12 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil, nat2Enc_length, h1L]; omega
      rw [listScanTime, listScanSpace, List.length_cons]
      dsimp only [primeRecStepFn]
      constructor
      · have hring : (ps.length + 1) * (3 * 10 ^ 5 * U) = 3 * 10 ^ 5 * U + ps.length * (3 * 10 ^ 5 * U) := by ring
        have hstepT : (tmPrimeRecStep M).timeOf (B, p) ≤ 10 ^ 5 * U := by dsimp only [U]; omega
        linarith only [hstC.1, hstepT, hBL, hp, hEmL, hW_U, hih.1, hring]
      · exact max_le (max_le (by dsimp only [MS0]; omega) (by omega)) hih.2
  have hOutL' : (listBitEnc nat2Enc (listScanRev primeRecStepFn B primes).2).length ≤ 14 * PW := hOutL
  have hScanC : (tmListScanStream (tmPrimeRecStep M)).timeOf (B, primes) ≤ 5 * 10 ^ 5 * PU ∧
      (tmListScanStream (tmPrimeRecStep M)).spaceOf (B, primes) ≤ 40 * MS0 + 15 * 10 ^ 3 * PW := by
    have ht := tmListScanStream_timeOf_le (tmPrimeRecStep M) (B, primes); dsimp only at ht
    have hs := tmListScanStream_spaceOf_le (tmPrimeRecStep M) (B, primes); dsimp only at hs
    rw [hScanEq.1] at ht hs
    have hmul : P * (3 * 10 ^ 5 * U) ≤ 3 * 10 ^ 5 * PU := by
      have := Nat.mul_le_mul_right (3 * 10 ^ 5 * U) (show P ≤ P + 1 by omega)
      linarith only [this, show (P + 1) * (3 * 10 ^ 5 * U) = 3 * 10 ^ 5 * PU by dsimp only [PU]; ring]
    exact ⟨by linarith only [ht, hScanTS.1, hmul, hBL, hPrL, hW_PW, hPW_PU, hW],
           by linarith only [hs, hScanTS.2, hBL, hPrL, hOutL', hW_PW, hW, Nat.zero_le MS0]⟩
  have hFst := fst_cost natEnc (listBitEnc natEnc) (J, primes) (l := 7 * PW) (by dsimp only; omega)
  have hSnd := snd_cost natEnc (listBitEnc natEnc) (J, primes) (l := 7 * PW) (by dsimp only; omega)
  have hC1 := const_cost (pairBitEnc natEnc (listBitEnc natEnc)) natEnc 1 (J, primes) (l := 8 * PW) (by rw [h1L]; omega)
  have hPB := pair_cost _ _ (J, primes) hFst hC1 (l := 8 * PW) (by dsimp only; rw [h1L]; omega)
    (t := 700 * PW) (by omega) (s := 200 * PW) (by omega) (by omega)
  have hAddB : tmNatAdd.timeOf (J, 1) ≤ 40 * W ∧ tmNatAdd.spaceOf (J, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  have hB' := comp_cost _ tmNatAdd (J, primes) hPB hAddB (l := 12 * PW)
    (by dsimp only [Function.comp_apply]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; dsimp only [B] at hBL; omega)
    (t := 2000 * PW) (by omega) (s := 300 * PW) (by omega) (by omega)
  have hInit := pair_cost _ _ (J, primes) hB' hSnd (l := 14 * PW)
    (by dsimp only [Function.comp_apply]; dsimp only [B] at hBL; omega)
    (t := 6000 * PW) (by omega) (s := 600 * PW) (by omega) (by omega)
  have hComp1 := comp_cost _ (tmListScanStream (tmPrimeRecStep M)) (J, primes) hInit hScanC (l := 35 * PW)
    (by dsimp only [Function.comp_apply]
        rw [pairBitEnc_length natEnc (listBitEnc natEnc), pairBitEnc_length natEnc (listBitEnc natEnc),
            pairBitEnc_length natEnc (listBitEnc nat2Enc)]
        dsimp only [B] at hScanEq hBL hOutL'; rw [hScanEq.1]; dsimp only; omega)
    (t := 2 * 10 ^ 6 * PU) (by linarith only [hPW_PU])
    (s := 60 * MS0 + 20 * 10 ^ 3 * PW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])
  have hEndSnd := snd_cost natEnc (listBitEnc nat2Enc) (listScanRev primeRecStepFn B primes) (l := 20 * PW)
    (by rw [hScanEq.1]; omega)
  dsimp only [tmPrimeRecs, TM2Spec.weaken]
  have hr1 : 10 ^ 7 * (P + 1) * (M0 + W) = 10 ^ 7 * PU := by dsimp only [PU, U]; ring
  have hr2 : 3 * 10 ^ 4 * (P + 1) * W = 3 * 10 ^ 4 * PW := by dsimp only [PW]; ring
  rw [hr1, hr2]
  exact comp_cost _ _ (J, primes) hComp1 hEndSnd (l := 40 * PW)
    (by dsimp only [Function.comp_apply]
        rw [pairBitEnc_length natEnc (listBitEnc nat2Enc)]
        dsimp only [B] at hScanEq hBL hOutL'; rw [hScanEq.1]; omega)
    (t := 10 ^ 7 * PU) (by linarith only [hPW_PU])
    (s := 100 * MS0 + 3 * 10 ^ 4 * PW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])

attribute [irreducible] tmPrimeRecs

private abbrev PiQrySt := ℕ × (ℕ × (ℕ × ℕ))
private abbrev piQryStEnc : PiQrySt → List Bool := pairBitEnc natEnc nat3Enc

private def piQryEmitFn (s : PiQrySt) : List (ℕ × ℕ) :=
  [((s.2.2.2 - 1) * s.2.1 + s.2.2.1, 0)]

private noncomputable def tmPiQryKey (M : MulSpec) :
    TM2Spec piQryStEnc natEnc (fun s => (s.2.2.2 - 1) * s.2.1 + s.2.2.1) :=
  let mSnd := TM2Spec.snd natEnc nat3Enc
  let mB := TM2Spec.comp mSnd tm3_1
  let mJ := TM2Spec.comp mSnd tm3_2
  let mJW := TM2Spec.comp mSnd tm3_3
  let mX := TM2Spec.comp (TM2Spec.pair mJW (TM2Spec.const piQryStEnc natEnc 1)) tmNatSub
  let mXB := TM2Spec.comp (TM2Spec.pair mX mB) (tmNatMul M)
  let mRaw := TM2Spec.comp (TM2Spec.pair mXB mJ) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPiQryKey_cost (M : MulSpec) (s : PiQrySt) {W : ℕ}
    (hW : 4 ≤ W) (hW2 : (natEnc s.1).length + 1 ≤ W) (hB : (natEnc s.2.1).length + 1 ≤ W)
    (hJ : (natEnc s.2.2.1).length + 1 ≤ W) (hJW : (natEnc s.2.2.2).length + 1 ≤ W) :
    (tmPiQryKey M).timeOf s ≤ 200 * mulTimeBound M (2 * W) + 9 * 10 ^ 5 * W ∧
    (tmPiQryKey M).spaceOf s ≤ 40 * mulSpace M (2 * W) + 7000 * W := by
  rcases s with ⟨W₂, ⟨B, ⟨j, jW⟩⟩⟩
  dsimp only at hW2 hB hJ hJW ⊢
  set M0 := mulTimeBound M (2 * W)
  set MS0 := mulSpace M (2 * W)
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hXL : (natEnc (jW - 1)).length + 1 ≤ W := le_trans (Nat.add_le_add_right (natEnc_length_sub_le jW 1) 1) hJW
  have hXBL : (natEnc ((jW - 1) * B)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hKeyL : (natEnc ((jW - 1) * B + j)).length ≤ 3 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have hSndL : (nat3Enc (B, (j, jW))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hSL : (pairBitEnc natEnc nat3Enc (W₂, (B, (j, jW)))).length ≤ 10 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  let st : PiQrySt := (W₂, (B, (j, jW)))
  have hSnd := snd_cost natEnc nat3Enc st (l := 10 * W) (by dsimp only [st]; omega)
  have hB' := comp_cost _ tm3_1 st hSnd (tm3_1_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 25 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 3000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hJ' := comp_cost _ tm3_2 st hSnd (tm3_2_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 25 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 6000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hJW' := comp_cost _ tm3_3 st hSnd (tm3_3_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 25 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 6000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hC1 := const_cost piQryStEnc natEnc 1 st (l := 15 * W) (by rw [h1L]; dsimp only [piQryStEnc, st]; omega)
  have hPX := pair_cost _ _ st hJW' hC1 (l := 15 * W) (by dsimp only [Function.comp_apply, piQryStEnc, st]; rw [h1L]; omega)
    (t := 15 * 10 ^ 3 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hSub : tmNatSub.timeOf (jW, 1) ≤ 40 * W ∧ tmNatSub.spaceOf (jW, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatSub_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatSub_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  have hX := comp_cost _ tmNatSub st hPX hSub (l := 20 * W)
    (by dsimp only [Function.comp_apply, piQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; omega)
    (t := 35 * 10 ^ 3 * W) (by omega) (s := 1600 * W) (by omega) (by omega)
  have hPXB := pair_cost _ _ st hX hB' (l := 15 * W) (by dsimp only [Function.comp_apply, piQryStEnc, st]; omega)
    (t := 80 * 10 ^ 3 * W) (by omega) (s := 2500 * W) (by omega) (by omega)
  have hMul0 : (tmNatMul M).timeOf (jW - 1, B) ≤ 10 * M0 + 150 * W ∧
      (tmNatMul M).spaceOf (jW - 1, B) ≤ 10 * MS0 + 150 * W := by
    have ht := tmNatMul_timeOf_le M (jW - 1, B)
    have hs := tmNatMul_spaceOf_le M (jW - 1, B)
    have hm1 : M.time ((natEnc (jW - 1)).length + (natEnc B).length) ≤ M0 := le_mulTimeBound M (by omega)
    have hm2 : M.time ((natEnc (jW - 1)).length + (natEnc B).length) * maxPushCount M.tm ≤ MS0 :=
      Nat.mul_le_mul_right _ hm1
    exact ⟨by dsimp only at ht; omega, by dsimp only at hs; omega⟩
  have hXB := comp_cost _ (tmNatMul M) st hPXB hMul0 (l := 20 * W)
    (by dsimp only [Function.comp_apply, piQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 30 * M0 + 18 * 10 ^ 4 * W) (by omega) (s := 15 * MS0 + 3500 * W) (by omega) (by omega)
  have hPKey := pair_cost _ _ st hXB hJ' (l := 20 * W) (by dsimp only [Function.comp_apply, piQryStEnc, st]; omega)
    (t := 70 * M0 + 40 * 10 ^ 4 * W) (by omega) (s := 25 * MS0 + 5000 * W) (by omega) (by omega)
  have hAdd0 : tmNatAdd.timeOf ((jW - 1) * B, j) ≤ 60 * W ∧ tmNatAdd.spaceOf ((jW - 1) * B, j) ≤ 60 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  dsimp only [tmPiQryKey, TM2Spec.weaken]
  exact comp_cost _ tmNatAdd st hPKey hAdd0 (l := 25 * W)
    (by dsimp only [Function.comp_apply, piQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 200 * M0 + 9 * 10 ^ 5 * W) (by omega) (s := 40 * MS0 + 7000 * W) (by omega) (by omega)

attribute [irreducible] tmPiQryKey

private noncomputable def tmPiQryEmit (M : MulSpec) :
    TM2Spec piQryStEnc (listBitEnc nat2Enc) piQryEmitFn :=
  let mRaw := TM2Spec.comp
    (TM2Spec.pair (tmPiQryKey M) (TM2Spec.const piQryStEnc natEnc 0)) (tmSingleton nat2Enc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPiQryEmit_cost (M : MulSpec) (s : PiQrySt) {W : ℕ}
    (hW : 4 ≤ W) (hW2 : (natEnc s.1).length + 1 ≤ W) (hB : (natEnc s.2.1).length + 1 ≤ W)
    (hJ : (natEnc s.2.2.1).length + 1 ≤ W) (hJW : (natEnc s.2.2.2).length + 1 ≤ W) :
    (tmPiQryEmit M).timeOf s ≤ 10 ^ 3 * mulTimeBound M (2 * W) + 5 * 10 ^ 6 * W ∧
    (tmPiQryEmit M).spaceOf s ≤ 100 * mulSpace M (2 * W) + 2 * 10 ^ 4 * W := by
  rcases s with ⟨W₂, ⟨B, ⟨j, jW⟩⟩⟩
  dsimp only at hW2 hB hJ hJW ⊢
  set M0 := mulTimeBound M (2 * W)
  set MS0 := mulSpace M (2 * W)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hXL : (natEnc (jW - 1)).length + 1 ≤ W := le_trans (Nat.add_le_add_right (natEnc_length_sub_le jW 1) 1) hJW
  have hXBL : (natEnc ((jW - 1) * B)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hKeyL : (natEnc ((jW - 1) * B + j)).length ≤ 3 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have hSndL : (nat3Enc (B, (j, jW))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hSL : (pairBitEnc natEnc nat3Enc (W₂, (B, (j, jW)))).length ≤ 10 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hRecL : (pairBitEnc natEnc natEnc ((jW - 1) * B + j, 0)).length ≤ 7 * W := by
    rw [pairBitEnc_length]; dsimp only; rw [h0L]; omega
  have hSingL : (listBitEnc nat2Enc [((jW - 1) * B + j, 0)]).length ≤ 16 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; dsimp only [nat2Enc]; omega
  let st : PiQrySt := (W₂, (B, (j, jW)))
  have hKey := tmPiQryKey_cost M st hW hW2 hB hJ hJW
  have hC0 := const_cost piQryStEnc natEnc 0 st (l := 15 * W) (by rw [h0L]; dsimp only [piQryStEnc, st]; omega)
  have hPRec := pair_cost _ _ st hKey hC0 (l := 20 * W) (by dsimp only [Function.comp_apply, piQryStEnc, st]; rw [h0L]; omega)
    (t := 450 * M0 + 2 * 10 ^ 6 * W) (by omega) (s := 60 * MS0 + 10 ^ 4 * W) (by omega) (by omega)
  have hSing0 : (tmSingleton nat2Enc).timeOf ((jW - 1) * B + j, 0) ≤ 800 * W ∧
      (tmSingleton nat2Enc).spaceOf ((jW - 1) * B + j, 0) ≤ 400 * W := by
    rcases tmSingleton_cost nat2Enc ((jW - 1) * B + j, 0) with ⟨h1, h2⟩
    exact ⟨le_trans h1 (by dsimp only [nat2Enc]; omega), le_trans h2 (by dsimp only [nat2Enc]; omega)⟩
  dsimp only [tmPiQryEmit, TM2Spec.weaken]
  exact comp_cost _ (tmSingleton nat2Enc) st hPRec hSing0 (l := 40 * W)
    (by dsimp only [Function.comp_apply, piQryStEnc, st]; dsimp only [nat2Enc] at hSingL ⊢; omega)
    (t := 10 ^ 3 * M0 + 5 * 10 ^ 6 * W) (by omega) (s := 100 * MS0 + 2 * 10 ^ 4 * W) (by omega) (by omega)

attribute [irreducible] tmPiQryEmit

private def piQryNextFn (s : PiQrySt) : PiQrySt :=
  (s.1, (s.2.1, (s.2.2.1 + 1, s.2.2.2 + s.1)))

private noncomputable def tmPiQryNext :
    TM2Spec piQryStEnc piQryStEnc piQryNextFn :=
  let mW₂ := TM2Spec.fst natEnc nat3Enc
  let mSnd := TM2Spec.snd natEnc nat3Enc
  let mB := TM2Spec.comp mSnd tm3_1
  let mJ := TM2Spec.comp mSnd tm3_2
  let mJW := TM2Spec.comp mSnd tm3_3
  let mJ1 := TM2Spec.comp (TM2Spec.pair mJ (TM2Spec.const piQryStEnc natEnc 1)) tmNatAdd
  let mJW1 := TM2Spec.comp (TM2Spec.pair mJW mW₂) tmNatAdd
  let mRaw := TM2Spec.pair mW₂ (TM2Spec.pair mB (TM2Spec.pair mJ1 mJW1))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPiQryNext_cost (s : PiQrySt) {W : ℕ}
    (hW : 4 ≤ W) (hW2 : (natEnc s.1).length + 1 ≤ W) (hB : (natEnc s.2.1).length ≤ W)
    (hJ : (natEnc s.2.2.1).length + 1 ≤ W) (hJW : (natEnc s.2.2.2).length + 1 ≤ W) :
    tmPiQryNext.timeOf s ≤ 10 ^ 6 * W ∧ tmPiQryNext.spaceOf s ≤ 10 ^ 4 * W := by
  rcases s with ⟨W₂, ⟨B, ⟨j, jW⟩⟩⟩
  dsimp only at hW2 hB hJ hJW ⊢
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hJ1L : (natEnc (j + 1)).length ≤ W := le_trans (natEnc_length_succ_le j) (by omega)
  have hJW1L : (natEnc (jW + W₂)).length ≤ W := le_trans (natEnc_length_add_le jW W₂) (by omega)
  have hSndL : (nat3Enc (B, (j, jW))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hSL : (pairBitEnc natEnc nat3Enc (W₂, (B, (j, jW)))).length ≤ 10 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  let st : PiQrySt := (W₂, (B, (j, jW)))
  have hW2' := fst_cost natEnc nat3Enc st (l := 10 * W) (by dsimp only [st]; omega)
  have hSnd := snd_cost natEnc nat3Enc st (l := 10 * W) (by dsimp only [st]; omega)
  have hB' := comp_cost _ tm3_1 st hSnd (tm3_1_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 25 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 3000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hJ' := comp_cost _ tm3_2 st hSnd (tm3_2_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 25 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 6000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hJW' := comp_cost _ tm3_3 st hSnd (tm3_3_cost (B, (j, jW)) (W := 4 * W) (by dsimp only; omega)) (l := 25 * W)
    (by dsimp only [Function.comp_apply, st]; omega) (t := 6000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hC1 := const_cost piQryStEnc natEnc 1 st (l := 15 * W) (by rw [h1L]; dsimp only [piQryStEnc, st]; omega)
  have hPJ1 := pair_cost _ _ st hJ' hC1 (l := 15 * W) (by dsimp only [Function.comp_apply, piQryStEnc, st]; rw [h1L]; omega)
    (t := 15 * 10 ^ 3 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hAddJ1 : tmNatAdd.timeOf (j, 1) ≤ 40 * W ∧ tmNatAdd.spaceOf (j, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  have hJ1 := comp_cost _ tmNatAdd st hPJ1 hAddJ1 (l := 20 * W)
    (by dsimp only [Function.comp_apply, piQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; omega)
    (t := 35 * 10 ^ 3 * W) (by omega) (s := 1800 * W) (by omega) (by omega)
  have hPJW1 := pair_cost _ _ st hJW' hW2' (l := 15 * W) (by dsimp only [Function.comp_apply, piQryStEnc, st]; omega)
    (t := 20 * 10 ^ 3 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hAddJW1 : tmNatAdd.timeOf (jW, W₂) ≤ 40 * W ∧ tmNatAdd.spaceOf (jW, W₂) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hJW1 := comp_cost _ tmNatAdd st hPJW1 hAddJW1 (l := 20 * W)
    (by dsimp only [Function.comp_apply, piQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 50 * 10 ^ 3 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hPJJW := pair_cost _ _ st hJ1 hJW1 (l := 20 * W) (by dsimp only [Function.comp_apply, piQryStEnc, st]; omega)
    (t := 18 * 10 ^ 4 * W) (by omega) (s := 3000 * W) (by omega) (by omega)
  have hNext2 := pair_cost _ _ st hB' hPJJW (l := 25 * W)
    (by dsimp only [Function.comp_apply, piQryStEnc, st]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 40 * 10 ^ 4 * W) (by omega) (s := 4500 * W) (by omega) (by omega)
  have hNext2L : (pairBitEnc natEnc (pairBitEnc natEnc natEnc) (B, (j + 1, jW + W₂))).length ≤ 7 * W := by
    rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
  dsimp only [tmPiQryNext, TM2Spec.weaken]
  exact pair_cost _ _ st hW2' hNext2 (l := 25 * W) (by dsimp only [Function.comp_apply, piQryStEnc, st]; omega)
    (t := 10 ^ 6 * W) (by omega) (s := 10 ^ 4 * W) (by omega) (by omega)

attribute [irreducible] tmPiQryNext

private noncomputable def tmPiQryStep (M : MulSpec) :
    TM2Spec (pairBitEnc piQryStEnc unitEnc) (pairBitEnc (listBitEnc nat2Enc) piQryStEnc) piQryStepFn :=
  let mS := TM2Spec.fst piQryStEnc unitEnc
  let mRaw := TM2Spec.pair (TM2Spec.comp mS (tmPiQryEmit M)) (TM2Spec.comp mS tmPiQryNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPiQryStep_cost (M : MulSpec) (a : PiQrySt × Unit) {W : ℕ}
    (hW : 4 ≤ W) (hW2 : (natEnc a.1.1).length + 1 ≤ W) (hB : (natEnc a.1.2.1).length + 1 ≤ W)
    (hJ : (natEnc a.1.2.2.1).length + 1 ≤ W) (hJW : (natEnc a.1.2.2.2).length + 1 ≤ W) :
    (tmPiQryStep M).timeOf a ≤ 10 ^ 4 * mulTimeBound M (2 * W) + 5 * 10 ^ 7 * W ∧
    (tmPiQryStep M).spaceOf a ≤ 200 * mulSpace M (2 * W) + 5 * 10 ^ 4 * W := by
  rcases a with ⟨⟨W₂, ⟨B, ⟨j, jW⟩⟩⟩, ⟨⟩⟩
  dsimp only at hW2 hB hJ hJW ⊢
  set M0 := mulTimeBound M (2 * W)
  set MS0 := mulSpace M (2 * W)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hXL : (natEnc (jW - 1)).length + 1 ≤ W := le_trans (Nat.add_le_add_right (natEnc_length_sub_le jW 1) 1) hJW
  have hXBL : (natEnc ((jW - 1) * B)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hKeyL : (natEnc ((jW - 1) * B + j)).length ≤ 3 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have hJ1L : (natEnc (j + 1)).length ≤ W := le_trans (natEnc_length_succ_le j) (by omega)
  have hJW1L : (natEnc (jW + W₂)).length ≤ W := le_trans (natEnc_length_add_le jW W₂) (by omega)
  have hSL : (piQryStEnc (W₂, (B, (j, jW)))).length ≤ 10 * W := by
    rw [piQryStEnc, pairBitEnc_length, nat3Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc piQryStEnc unitEnc ((W₂, (B, (j, jW))), ())).length ≤ 25 * W := by
    rw [pairBitEnc_length]; dsimp only; change 2 * _ + 2 + 0 ≤ _; omega
  have hNextSL : (piQryStEnc (piQryNextFn (W₂, (B, (j, jW))))).length ≤ 10 * W := by
    rw [piQryNextFn, piQryStEnc, pairBitEnc_length, nat3Enc_length]; dsimp only; omega
  have hEmL : (listBitEnc nat2Enc (piQryEmitFn (W₂, (B, (j, jW))))).length ≤ 16 * W := by
    rw [piQryEmitFn, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil, nat2Enc_length, h0L]; omega
  let inp : PiQrySt × Unit := ((W₂, (B, (j, jW))), ())
  have hS := fst_cost piQryStEnc unitEnc inp (l := 15 * W) (by dsimp only [inp]; change _ + 0 + 1 ≤ _; omega)
  have hEm0 := tmPiQryEmit_cost M inp.1 hW hW2 hB hJ hJW
  have hEm := comp_cost _ (tmPiQryEmit M) inp hS hEm0 (l := 60 * W)
    (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 3000 * M0 + 12 * 10 ^ 6 * W) (by omega) (s := 120 * MS0 + 25 * 10 ^ 3 * W) (by omega) (by omega)
  have hNx0 := tmPiQryNext_cost inp.1 hW hW2 (by dsimp only [inp]; omega) hJ hJW
  have hNx := comp_cost _ tmPiQryNext inp hS hNx0 (l := 60 * W)
    (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 3 * 10 ^ 6 * W) (by omega) (s := 15 * 10 ^ 3 * W) (by omega) (by omega)
  dsimp only [tmPiQryStep, TM2Spec.weaken]
  exact pair_cost _ _ inp hEm hNx (l := 60 * W) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 10 ^ 4 * M0 + 5 * 10 ^ 7 * W) (by omega) (s := 200 * MS0 + 5 * 10 ^ 4 * W) (by omega) (by omega)

attribute [irreducible] tmPiQryStep

private noncomputable def tmPiQryPrep :
    TM2Spec nat2Enc (pairBitEnc piQryStEnc (listBitEnc unitEnc))
      (fun p => ((p.1, (p.2 + 1, (1, p.1))), List.replicate p.2 ())) :=
  let mW₂ := TM2Spec.fst natEnc natEnc
  let mJ := TM2Spec.snd natEnc natEnc
  let mB := TM2Spec.comp (TM2Spec.pair mJ (TM2Spec.const nat2Enc natEnc 1)) tmNatAdd
  let mInitSt := TM2Spec.pair mW₂ (TM2Spec.pair mB (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 1) mW₂))
  let mUnits := TM2Spec.comp mJ tmNatToUnits
  let mRaw := TM2Spec.pair mInitSt mUnits
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPiQryPrep_cost (p : ℕ × ℕ) {W : ℕ}
    (hW : 4 ≤ W) (hW2 : (natEnc p.1).length ≤ W) (hJ : (natEnc p.2).length + 2 ≤ W) :
    tmPiQryPrep.timeOf p ≤ 3 * 10 ^ 5 * (p.2 + 1) * W ∧
    tmPiQryPrep.spaceOf p ≤ 5000 * (p.2 + 1) * W := by
  rcases p with ⟨W₂, J⟩
  dsimp only at hW2 hJ ⊢
  set B := J + 1
  set JW := (J + 1) * W
  have hW_JW : W ≤ JW := Nat.le_mul_of_pos_left W (Nat.succ_pos J)
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hBL : (natEnc B).length ≤ W := le_trans (natEnc_length_succ_le J) (by omega)
  have hInL : (pairBitEnc natEnc natEnc (W₂, J)).length ≤ 4 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hInitStL : (pairBitEnc natEnc nat3Enc (W₂, (B, (1, W₂)))).length ≤ 10 * W := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only; rw [h1L]; omega
  have hUnitsL : (listBitEnc unitEnc (List.replicate J ())).length ≤ 2 * JW := by
    rw [listBitEnc_unitEnc_replicate]
    have : J ≤ JW := le_trans (by omega : J ≤ J + 1) (Nat.le_mul_of_pos_right (J + 1) (by omega))
    omega
  let inp : ℕ × ℕ := (W₂, J)
  have hW2' := fst_cost natEnc natEnc inp (l := 5 * W) (by dsimp only [inp]; omega)
  have hJ' := snd_cost natEnc natEnc inp (l := 5 * W) (by dsimp only [inp]; omega)
  have hC1 := const_cost nat2Enc natEnc 1 inp (l := 8 * W) (by rw [h1L]; dsimp only [nat2Enc, inp]; omega)
  have hPB := pair_cost _ _ inp hJ' hC1 (l := 8 * W) (by dsimp only [Function.comp_apply, nat2Enc, inp]; rw [h1L]; omega)
    (t := 1500 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hAddB : tmNatAdd.timeOf (J, 1) ≤ 40 * W ∧ tmNatAdd.spaceOf (J, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  have hB' := comp_cost _ tmNatAdd inp hPB hAddB (l := 12 * W)
    (by dsimp only [Function.comp_apply, nat2Enc, inp]; rw [pairBitEnc_length natEnc natEnc, pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; dsimp only [B] at hBL; omega)
    (t := 4000 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have h1W2 := pair_cost _ _ inp hC1 hW2' (l := 8 * W) (by dsimp only [Function.comp_apply, nat2Enc, inp]; rw [h1L]; omega)
    (t := 1500 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hB1W2 := pair_cost _ _ inp hB' h1W2 (l := 12 * W)
    (by dsimp only [Function.comp_apply, nat2Enc, inp]; rw [pairBitEnc_length natEnc natEnc, pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; dsimp only [B] at hBL; omega)
    (t := 12 * 10 ^ 3 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hB1W2L : (pairBitEnc natEnc (pairBitEnc natEnc natEnc) (J + 1, (1, W₂))).length ≤ 7 * W := by
    rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; rw [h1L]; dsimp only [B] at hBL; omega
  have hInitSt := pair_cost _ _ inp hW2' hB1W2 (l := 15 * W)
    (by dsimp only [Function.comp_apply, nat2Enc, inp]; omega)
    (t := 3 * 10 ^ 4 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hTU : tmNatToUnits.timeOf J ≤ 26000 * JW ∧ tmNatToUnits.spaceOf J ≤ 600 * JW := by
    have ht := tmNatToUnits_timeOf_le J
    have hs := tmNatToUnits_spaceOf_le J
    have hmul := Nat.mul_le_mul_left (26000 * (J + 1)) (show (natEnc J).length + 1 ≤ W by omega)
    have hring : 26000 * (J + 1) * W = 26000 * JW := by dsimp only [JW]; ring
    have hJ_JW : J ≤ JW := le_trans (by omega : J ≤ J + 1) (Nat.le_mul_of_pos_right (J + 1) (by omega))
    exact ⟨by nlinarith only [ht, hmul, hring], by omega⟩
  have hUnits := comp_cost _ tmNatToUnits inp hJ' hTU (l := 12 * JW)
    (by dsimp only [Function.comp_apply, nat2Enc, inp]; omega)
    (t := 6 * 10 ^ 4 * JW) (by omega) (s := 1200 * JW) (by omega) (by omega)
  dsimp only [tmPiQryPrep, TM2Spec.weaken]
  have hr1 : 3 * 10 ^ 5 * (J + 1) * W = 3 * 10 ^ 5 * JW := by dsimp only [JW]; ring
  have hr2 : 5000 * (J + 1) * W = 5000 * JW := by dsimp only [JW]; ring
  rw [hr1, hr2]
  exact pair_cost _ _ inp hInitSt hUnits (l := 20 * JW)
    (by dsimp only [Function.comp_apply, nat2Enc, piQryStEnc, inp]; dsimp only [B] at hInitStL
        change _ + (pairBitEnc natEnc nat3Enc _).length + _ + 1 ≤ _; omega)
    (t := 3 * 10 ^ 5 * JW) (by omega) (s := 5000 * JW) (by omega) (by omega)

attribute [irreducible] tmPiQryPrep

private noncomputable def tmPiQryRecs (M : MulSpec) :
    TM2Spec nat2Enc (listBitEnc nat2Enc) (fun p => piQryRecs p.1 p.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.comp tmPiQryPrep (tmListScanStream (tmPiQryStep M)))
    (TM2Spec.snd piQryStEnc (listBitEnc nat2Enc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPiQryRecs_cost (M : MulSpec) (p : ℕ × ℕ) {W : ℕ}
    (hW : 4 ≤ W) (hW2 : (natEnc p.1).length + 1 ≤ W) (hJ : (natEnc p.2).length + 2 ≤ W)
    (hJW : (natEnc ((p.2 + 1) * p.1)).length + 1 ≤ W) :
    (tmPiQryRecs M).timeOf p ≤ 2 * 10 ^ 9 * (p.2 + 1) * (mulTimeBound M (2 * W) + W) ∧
    (tmPiQryRecs M).spaceOf p ≤ 400 * mulSpace M (2 * W) + 10 ^ 5 * (p.2 + 1) * W := by
  rcases p with ⟨W₂, J⟩
  dsimp only at hW2 hJ hJW ⊢
  set B := J + 1
  set M0 := mulTimeBound M (2 * W)
  set MS0 := mulSpace M (2 * W)
  set U := M0 + W
  set JW := (J + 1) * W
  set JU := (J + 1) * U
  have hW_U : W ≤ U := by dsimp only [U]; omega
  have hW_JW : W ≤ JW := Nat.le_mul_of_pos_left W (Nat.succ_pos J)
  have hJW_JU : JW ≤ JU := Nat.mul_le_mul_left (J + 1) hW_U
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hBL : (natEnc B).length + 1 ≤ W := by
    have := natEnc_length_succ_le J; dsimp only [B]; omega
  have hScanEq := listScanRev_piQryStepFn W₂ B J 1
  simp only [one_mul] at hScanEq
  have hOutL : (listBitEnc nat2Enc (piQryRecs W₂ J)).length ≤ 20 * JW := by
    have hperm := piQryRecs_perm W₂ J
    have hbd : ∀ r ∈ piQryRecs W₂ J, (nat2Enc r).length ≤ 7 * W := fun r hr => by
      rcases List.mem_map.mp (hperm.mem_iff.mp hr) with ⟨i, hi, rfl⟩
      have hiJ : i < J := List.mem_range.mp hi
      have h1 : (i + 1) * W₂ - 1 ≤ (J + 1) * W₂ := by
        have := Nat.mul_le_mul_right W₂ (show i + 1 ≤ J + 1 by omega); omega
      have hXL : (natEnc ((i + 1) * W₂ - 1)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono h1) 1) (by dsimp only [B] at hJW; omega)
      have hXBL : (natEnc (((i + 1) * W₂ - 1) * (J + 1))).length ≤ 2 * W :=
        le_trans (natEnc_length_mul_le _ _) (by dsimp only [B] at hBL; omega)
      have hi1L : (natEnc (i + 1)).length ≤ W :=
        le_trans (natEnc_length_mono (show i + 1 ≤ B by dsimp only [B]; omega)) (by omega)
      have hKeyL : (natEnc (((i + 1) * W₂ - 1) * (J + 1) + (i + 1))).length ≤ 3 * W :=
        le_trans (natEnc_length_add_le _ _) (by omega)
      rw [nat2Enc_length]; dsimp only; rw [h0L]; omega
    have hlen : (piQryRecs W₂ J).length = J := by rw [hperm.length_eq, List.length_map, List.length_range]
    have h1 := listBitEnc_length_le_mul nat2Enc hbd
    rw [hlen] at h1
    have h2 : J * (2 * (7 * W) + 2) ≤ (J + 1) * (20 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (J + 1) * (20 * W) = 20 * JW := by dsimp only [JW]; ring
    linarith only [h1, h2, h3]
  have hScanTS :
      listScanTime piQryStEnc unitEnc nat2Enc piQryStepFn (tmPiQryStep M).timeOf
          (W₂, (B, (1, W₂))) (List.replicate J ()) ≤ J * (15 * 10 ^ 7 * U) ∧
      listScanSpace piQryStEnc unitEnc nat2Enc piQryStepFn (tmPiQryStep M).spaceOf
          (W₂, (B, (1, W₂))) (List.replicate J ()) ≤ 200 * MS0 + 6 * 10 ^ 4 * W := by
    suffices h : ∀ (cnt j : ℕ), j + cnt = J + 1 →
        listScanTime piQryStEnc unitEnc nat2Enc piQryStepFn (tmPiQryStep M).timeOf
            (W₂, (B, (j, j * W₂))) (List.replicate cnt ()) ≤ cnt * (15 * 10 ^ 7 * U) ∧
        listScanSpace piQryStEnc unitEnc nat2Enc piQryStepFn (tmPiQryStep M).spaceOf
            (W₂, (B, (j, j * W₂))) (List.replicate cnt ()) ≤ 200 * MS0 + 6 * 10 ^ 4 * W by
      simpa using h J 1 (by omega)
    intro cnt
    induction cnt with
    | zero =>
      intro j hj
      simp only [List.replicate_zero, listScanTime, listScanSpace, zero_mul]
      have hjL : (natEnc j).length ≤ W := le_trans (natEnc_length_mono (show j ≤ B by dsimp only [B]; omega)) (by omega)
      have hjWL : (natEnc (j * W₂)).length ≤ W :=
        le_trans (natEnc_length_mono (Nat.mul_le_mul_right W₂ (show j ≤ J + 1 by omega))) (by dsimp only [B] at hJW; omega)
      have hSL : (piQryStEnc (W₂, (B, (j, j * W₂)))).length ≤ 10 * W := by
        rw [piQryStEnc, pairBitEnc_length, nat3Enc_length]; dsimp only; omega
      exact ⟨Nat.zero_le _, by omega⟩
    | succ cnt ih =>
      intro j hj
      have hstep : j * W₂ + W₂ = (j + 1) * W₂ := by ring
      have hih := ih (j + 1) (by omega)
      have hjL : (natEnc j).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (show j ≤ B by dsimp only [B]; omega)) 1) hBL
      have hj1L : (natEnc (j + 1)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (show j + 1 ≤ B by dsimp only [B]; omega)) 1) hBL
      have hjWL : (natEnc (j * W₂)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (Nat.mul_le_mul_right W₂ (show j ≤ J + 1 by omega))) 1) hJW
      have hj1WL : (natEnc ((j + 1) * W₂)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (Nat.mul_le_mul_right W₂ (show j + 1 ≤ J + 1 by omega))) 1) hJW
      have hstC := tmPiQryStep_cost M ((W₂, (B, (j, j * W₂))), ()) hW hW2 hBL hjL hjWL
      have hSL : (piQryStEnc (W₂, (B, (j, j * W₂)))).length ≤ 10 * W := by
        rw [piQryStEnc, pairBitEnc_length, nat3Enc_length]; dsimp only; omega
      have hSL' : (piQryStEnc (W₂, (B, (j + 1, (j + 1) * W₂)))).length ≤ 10 * W := by
        rw [piQryStEnc, pairBitEnc_length, nat3Enc_length]; dsimp only; omega
      have hXL : (natEnc (j * W₂ - 1)).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_sub_le _ 1) 1) hjWL
      have hKeyL : (natEnc ((j * W₂ - 1) * B + j)).length ≤ 3 * W := by
        have := natEnc_length_mul_le (j * W₂ - 1) B
        have := natEnc_length_add_le ((j * W₂ - 1) * B) j; omega
      have hEmL : (listBitEnc nat2Enc [((j * W₂ - 1) * B + j, 0)]).length ≤ 16 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil, nat2Enc_length, h0L]; omega
      have huL : (unitEnc ()).length = 0 := rfl
      rw [List.replicate_succ, listScanTime, listScanSpace]
      dsimp only [piQryStepFn]
      rw [hstep]
      constructor
      · have hring : (cnt + 1) * (15 * 10 ^ 7 * U) = 15 * 10 ^ 7 * U + cnt * (15 * 10 ^ 7 * U) := by ring
        have hstepT : (tmPiQryStep M).timeOf ((W₂, (B, (j, j * W₂))), ()) ≤ 5 * 10 ^ 7 * U := by
          dsimp only [U]; omega
        linarith only [hstC.1, hstepT, hSL, hSL', hEmL, huL, hW_U, hW, hih.1, hring]
      · exact max_le (max_le (by dsimp only [MS0]; omega) (by omega)) hih.2
  have hInitStL : (piQryStEnc (W₂, (B, (1, W₂)))).length ≤ 10 * W := by
    rw [piQryStEnc, pairBitEnc_length, nat3Enc_length]; dsimp only; rw [h1L]; omega
  have hFinStL : (piQryStEnc (W₂, (B, (1 + J, (1 + J) * W₂)))).length ≤ 10 * W := by
    have h1J : (natEnc (1 + J)).length ≤ W := by
      have : 1 + J = B := by dsimp only [B]; omega
      rw [this]; omega
    have h1JW : (natEnc ((1 + J) * W₂)).length ≤ W := by
      have : 1 + J = J + 1 := by omega
      rw [this]; dsimp only [B] at hJW; omega
    rw [piQryStEnc, pairBitEnc_length, nat3Enc_length]; dsimp only; omega
  have hUnitsL : (listBitEnc unitEnc (List.replicate J ())).length ≤ 2 * JW := by
    rw [listBitEnc_unitEnc_replicate]
    have : J ≤ JW := le_trans (by omega : J ≤ J + 1) (Nat.le_mul_of_pos_right (J + 1) (by omega))
    omega
  have hOutL' : (listBitEnc nat2Enc (listScanRev piQryStepFn (W₂, (B, (1, W₂))) (List.replicate J ())).2).length ≤ 20 * JW := hOutL
  have hScanC : (tmListScanStream (tmPiQryStep M)).timeOf ((W₂, (B, (1, W₂))), List.replicate J ()) ≤ 3 * 10 ^ 8 * JU ∧
      (tmListScanStream (tmPiQryStep M)).spaceOf ((W₂, (B, (1, W₂))), List.replicate J ()) ≤ 200 * MS0 + 62 * 10 ^ 3 * JW := by
    have ht := tmListScanStream_timeOf_le (tmPiQryStep M) ((W₂, (B, (1, W₂))), List.replicate J ())
    have hs := tmListScanStream_spaceOf_le (tmPiQryStep M) ((W₂, (B, (1, W₂))), List.replicate J ())
    dsimp only at ht hs; rw [hScanEq.1] at ht hs
    have hmul : J * (15 * 10 ^ 7 * U) ≤ 15 * 10 ^ 7 * JU := by
      have := Nat.mul_le_mul_right (15 * 10 ^ 7 * U) (show J ≤ J + 1 by omega)
      linarith only [this, show (J + 1) * (15 * 10 ^ 7 * U) = 15 * 10 ^ 7 * JU by dsimp only [JU]; ring]
    exact ⟨by linarith only [ht, hScanTS.1, hmul, hInitStL, hFinStL, hUnitsL, hW_JW, hJW_JU, hW],
           by linarith only [hs, hScanTS.2, hInitStL, hFinStL, hUnitsL, hOutL', hW_JW, hW, Nat.zero_le MS0]⟩
  let inp : ℕ × ℕ := (W₂, J)
  have hInL : (nat2Enc (W₂, J)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hPrep0 := tmPiQryPrep_cost inp hW (by dsimp only [inp]; omega) hJ
  have hPrep : tmPiQryPrep.timeOf inp ≤ 3 * 10 ^ 5 * JW ∧ tmPiQryPrep.spaceOf inp ≤ 5000 * JW := by
    have hr1 : 3 * 10 ^ 5 * (J + 1) * W = 3 * 10 ^ 5 * JW := by dsimp only [JW]; ring
    have hr2 : 5000 * (J + 1) * W = 5000 * JW := by dsimp only [JW]; ring
    exact ⟨by linarith only [hPrep0.1, hr1], by linarith only [hPrep0.2, hr2]⟩
  have hComp1 := comp_cost tmPiQryPrep (tmListScanStream (tmPiQryStep M)) inp hPrep hScanC (l := 100 * JW)
    (by dsimp only [Function.comp_apply, inp]
        rw [pairBitEnc_length piQryStEnc (listBitEnc unitEnc), pairBitEnc_length piQryStEnc (listBitEnc nat2Enc)]
        dsimp only [B] at hScanEq hInitStL hFinStL hOutL'
        rw [hScanEq.1]; dsimp only; omega)
    (t := 7 * 10 ^ 8 * JU) (by linarith only [hJW_JU])
    (s := 300 * MS0 + 8 * 10 ^ 4 * JW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])
  have hEndSnd := snd_cost piQryStEnc (listBitEnc nat2Enc)
    (listScanRev piQryStepFn (W₂, (B, (1, W₂))) (List.replicate J ())) (l := 60 * JW)
    (by rw [hScanEq.1]; omega)
  dsimp only [tmPiQryRecs, TM2Spec.weaken]
  have hr1 : 2 * 10 ^ 9 * (J + 1) * (M0 + W) = 2 * 10 ^ 9 * JU := by dsimp only [JU, U]; ring
  have hr2 : 10 ^ 5 * (J + 1) * W = 10 ^ 5 * JW := by dsimp only [JW]; ring
  rw [hr1, hr2]
  exact comp_cost _ _ inp hComp1 hEndSnd (l := 80 * JW)
    (by dsimp only [Function.comp_apply, inp]
        rw [pairBitEnc_length piQryStEnc (listBitEnc nat2Enc)]
        dsimp only [B] at hScanEq hFinStL hOutL'
        rw [hScanEq.1]; omega)
    (t := 2 * 10 ^ 9 * JU) (by linarith only [hJW_JU])
    (s := 400 * MS0 + 10 ^ 5 * JW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])

attribute [irreducible] tmPiQryRecs

/-- `FinTM2` machine for Stage C2 (`extractPiSmall`).
Input: `((W₂, J), primes)`. Output: `extractPiSmall W₂ J primes`. -/
private noncomputable def tmExtractPiSmall (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc)) (listBitEnc natEnc)
      (fun p => extractPiSmall p.1.1 p.1.2 p.2) :=
  let ea := pairBitEnc nat2Enc (listBitEnc natEnc)
  let mF := TM2Spec.fst nat2Enc (listBitEnc natEnc)
  let mS := TM2Spec.snd nat2Enc (listBitEnc natEnc)
  let mJ := TM2Spec.comp mF (TM2Spec.snd natEnc natEnc)
  let mPrimes := TM2Spec.comp (TM2Spec.pair mJ mS) (tmPrimeRecs M)
  let mQrys := TM2Spec.comp mF (tmPiQryRecs M)
  let mSorted := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mPrimes mQrys) (tmListAppend nat2Enc)) tmMergeSortNatPair
  let mScan := TM2Spec.comp (TM2Spec.pair (TM2Spec.const ea natEnc 0) mSorted) (tmListScanStream tmCountStep)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd natEnc (listBitEnc natEnc))) (tmListReverse natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExtractPiSmall_cost (M : MulSpec) (p : (ℕ × ℕ) × List ℕ) {W : ℕ}
    (hW : 4 ≤ W) (hW2 : (natEnc p.1.1).length + 1 ≤ W) (hJ : (natEnc p.1.2).length + 2 ≤ W)
    (hJW : (natEnc ((p.1.2 + 1) * p.1.1)).length + 1 ≤ W)
    (hPlen : (natEnc p.2.length).length + 1 ≤ W)
    (hP : ∀ q ∈ p.2, (natEnc q).length + 1 ≤ W) :
    let N := p.2.length + p.1.2 + 1
    (tmExtractPiSmall M).timeOf p ≤
      4 * 10 ^ 12 * N * (mulTimeBound M (2 * W) + (Nat.log 2 N + 2) * W) ∧
    (tmExtractPiSmall M).spaceOf p ≤
      10 ^ 3 * mulSpace M (2 * W) + 10 ^ 6 * N * W := by
  rcases p with ⟨⟨W₂, J⟩, primes⟩
  dsimp only at hW2 hJ hJW hPlen hP ⊢
  set M0 := mulTimeBound M (2 * W)
  set MS0 := mulSpace M (2 * W)
  set N := primes.length + J + 1
  set NW := N * W
  set Nlog := N * (Nat.log 2 N + 2) * W
  set NU := N * (M0 + (Nat.log 2 N + 2) * W)
  have hW_NW : W ≤ NW := Nat.le_mul_of_pos_left W (by dsimp only [N]; omega)
  have hNW_Nlog : NW ≤ Nlog := by
    have : 1 ≤ Nat.log 2 N + 2 := by omega
    calc NW = N * 1 * W := by dsimp only [NW]; ring
      _ ≤ N * (Nat.log 2 N + 2) * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left N this)
  have hNlog_NU : Nlog ≤ NU := by
    have h1 : (Nat.log 2 N + 2) * W ≤ M0 + (Nat.log 2 N + 2) * W := by omega
    have h2 := Nat.mul_le_mul_left N h1
    have h3 : N * ((Nat.log 2 N + 2) * W) = Nlog := by dsimp only [Nlog]; ring
    dsimp only [NU]; linarith only [h2, h3]
  have hNW_NU : NW ≤ NU := le_trans hNW_Nlog hNlog_NU
  have hU_le : M0 + W ≤ M0 + (Nat.log 2 N + 2) * W := by
    have : W ≤ (Nat.log 2 N + 2) * W := Nat.le_mul_of_pos_left W (by omega)
    omega
  have hPr_NW : (primes.length + 1) * W ≤ NW := Nat.mul_le_mul_right W (by dsimp only [N]; omega)
  have hJ_NW : (J + 1) * W ≤ NW := Nat.mul_le_mul_right W (by dsimp only [N]; omega)
  have hPr_NU : (primes.length + 1) * (M0 + W) ≤ NU := Nat.mul_le_mul (by dsimp only [N]; omega) hU_le
  have hJ_NU : (J + 1) * (M0 + W) ≤ NU := Nat.mul_le_mul (by dsimp only [N]; omega) hU_le
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hBL : (natEnc (J + 1)).length + 1 ≤ W := by
    have := natEnc_length_succ_le J; omega
  set ps := primeRecs J primes
  set qs := piQryRecs W₂ J
  set all := ps ++ qs
  set sorted := mergeSortNatPair all
  have hpsLen : ps.length = primes.length := by
    rw [(primeRecs_perm J primes).length_eq, List.length_map]
  have hqsLen : qs.length = J := by
    rw [(piQryRecs_perm W₂ J).length_eq, List.length_map, List.length_range]
  have hallLen : all.length = primes.length + J := by simp [all, hpsLen, hqsLen]
  have hsortLen : sorted.length = primes.length + J := by
    rw [(mergeSortNatPair_perm all).length_eq, hallLen]
  have hpsBd : ∀ r ∈ ps, (natEnc r.1).length ≤ 3 * W ∧ (natEnc r.2).length ≤ W := fun r hr => by
    rcases List.mem_map.mp ((primeRecs_perm J primes).mem_iff.mp hr) with ⟨q, hq, rfl⟩
    have hqW := hP q hq
    have h1 : (natEnc (q * (J + 1))).length ≤ 2 * W := le_trans (natEnc_length_mul_le q (J + 1)) (by omega)
    exact ⟨by dsimp only; omega, by dsimp only; rw [h1L]; omega⟩
  have hqsBd : ∀ r ∈ qs, (natEnc r.1).length ≤ 3 * W ∧ (natEnc r.2).length ≤ W := fun r hr => by
    rcases List.mem_map.mp ((piQryRecs_perm W₂ J).mem_iff.mp hr) with ⟨i, hi, rfl⟩
    have hiJ : i < J := List.mem_range.mp hi
    have h1 : (i + 1) * W₂ - 1 ≤ (J + 1) * W₂ := by
      have := Nat.mul_le_mul_right W₂ (show i + 1 ≤ J + 1 by omega); omega
    have hXL : (natEnc ((i + 1) * W₂ - 1)).length + 1 ≤ W :=
      le_trans (Nat.add_le_add_right (natEnc_length_mono h1) 1) hJW
    have hXBL : (natEnc (((i + 1) * W₂ - 1) * (J + 1))).length ≤ 2 * W :=
      le_trans (natEnc_length_mul_le _ _) (by omega)
    have hi1L : (natEnc (i + 1)).length ≤ W :=
      le_trans (natEnc_length_mono (show i + 1 ≤ J + 1 by omega)) (by omega)
    have hKeyL : (natEnc (((i + 1) * W₂ - 1) * (J + 1) + (i + 1))).length ≤ 3 * W :=
      le_trans (natEnc_length_add_le _ _) (by omega)
    exact ⟨by dsimp only; omega, by dsimp only; rw [h0L]; omega⟩
  have hallBd : ∀ r ∈ all, (natEnc r.1).length ≤ 3 * W ∧ (natEnc r.2).length ≤ W := fun r hr => by
    rcases List.mem_append.mp hr with h | h
    · exact hpsBd r h
    · exact hqsBd r h
  have hsortBd : ∀ r ∈ sorted, (natEnc r.1).length ≤ 3 * W ∧ (natEnc r.2).length ≤ W := fun r hr =>
    hallBd r ((mergeSortNatPair_perm all).mem_iff.mp hr)
  have hRecBits : ∀ xs : List (ℕ × ℕ), xs.length ≤ N →
      (∀ r ∈ xs, (natEnc r.1).length ≤ 3 * W ∧ (natEnc r.2).length ≤ W) →
      (listBitEnc nat2Enc xs).length ≤ 20 * NW := fun xs hlen hbd => by
    have h1 := listBitEnc_length_le_mul nat2Enc (W := 8 * W) (fun r hr => by
      rcases hbd r hr with ⟨ha, hb⟩; rw [nat2Enc_length]; omega)
    have h2 : xs.length * (2 * (8 * W) + 2) ≤ N * (20 * W) := Nat.mul_le_mul hlen (by omega)
    have h3 : N * (20 * W) = 20 * NW := by dsimp only [NW]; ring
    linarith only [h1, h2, h3]
  have hpsL : (listBitEnc nat2Enc ps).length ≤ 20 * NW := hRecBits ps (by omega) hpsBd
  have hqsL : (listBitEnc nat2Enc qs).length ≤ 20 * NW := hRecBits qs (by omega) hqsBd
  have hallL : (listBitEnc nat2Enc all).length ≤ 20 * NW := hRecBits all (by omega) hallBd
  have hsortL : (listBitEnc nat2Enc sorted).length ≤ 20 * NW := hRecBits sorted (by omega) hsortBd
  have hPrL : (listBitEnc natEnc primes).length ≤ 3 * NW := by
    have h1 := listBitEnc_length_le_mul natEnc (W := W) (fun q hq => by have := hP q hq; omega)
    have h2 : primes.length * (2 * W + 2) ≤ N * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * (3 * W) = 3 * NW := by dsimp only [NW]; ring
    linarith only [h1, h2, h3]
  let inp : (ℕ × ℕ) × List ℕ := ((W₂, J), primes)
  have hFstL : (nat2Enc (W₂, J)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat2Enc (listBitEnc natEnc) ((W₂, J), primes)).length ≤ 15 * NW := by
    rw [pairBitEnc_length]; dsimp only; omega
  -- Count non-zero payloads in `sorted` ≤ `primes.length`
  have hcnt_le : (sorted.filter (fun r => decide (r.2 ≠ 0))).length ≤ primes.length := by
    have hperm := (mergeSortNatPair_perm all).trans ((primeRecs_perm J primes).append (piQryRecs_perm W₂ J))
    rw [(hperm.filter _).length_eq, List.filter_append, List.length_append]
    have hq0 : ((List.range J).map (fun i => (((i + 1) * W₂ - 1) * (J + 1) + (i + 1), 0))).filter
        (fun r => decide (r.2 ≠ 0)) = [] :=
      List.filter_eq_nil_iff.mpr (fun r hr => by rcases List.mem_map.mp hr with ⟨i, _, rfl⟩; simp)
    rw [hq0, List.length_nil, add_zero]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hScanTS :
      (natEnc (listScanRev countStepFn 0 sorted).1).length ≤ W ∧
      (listBitEnc natEnc (listScanRev countStepFn 0 sorted).2).length ≤ 3 * NW ∧
      listScanTime natEnc nat2Enc natEnc countStepFn tmCountStep.timeOf 0 sorted ≤
        sorted.length * (5 * 10 ^ 4 * (3 * W)) ∧
      listScanSpace natEnc nat2Enc natEnc countStepFn tmCountStep.spaceOf 0 sorted ≤ 5000 * W := by
    suffices h : ∀ (xs : List (ℕ × ℕ)) (st : ℕ),
        st + (xs.filter (fun r => decide (r.2 ≠ 0))).length ≤ primes.length →
        (∀ r ∈ xs, (natEnc r.1).length ≤ 3 * W ∧ (natEnc r.2).length ≤ W) →
        (natEnc (listScanRev countStepFn st xs).1).length ≤ W ∧
        (listBitEnc natEnc (listScanRev countStepFn st xs).2).length ≤ xs.length * (3 * W) ∧
        listScanTime natEnc nat2Enc natEnc countStepFn tmCountStep.timeOf st xs ≤
          xs.length * (5 * 10 ^ 4 * (3 * W)) ∧
        listScanSpace natEnc nat2Enc natEnc countStepFn tmCountStep.spaceOf st xs ≤ 5000 * W by
      have h0 := h sorted 0 (by omega) hsortBd
      have hmul3 : sorted.length * (3 * W) ≤ 3 * NW := by
        have h1 := Nat.mul_le_mul_right (3 * W) (show sorted.length ≤ N by omega)
        have h2 : N * (3 * W) = 3 * NW := by dsimp only [NW]; ring
        linarith only [h1, h2]
      refine ⟨h0.1, le_trans h0.2.1 hmul3, h0.2.2.1, h0.2.2.2⟩
    intro xs
    induction xs with
    | nil =>
      intro st hst _
      simp only [listScanRev, listScanTime, listScanSpace, listBitEnc, List.length_nil, zero_mul]
      have hstL : (natEnc st).length ≤ W := le_trans (natEnc_length_mono (by simp at hst; omega)) (by omega)
      exact ⟨hstL, by omega, by omega, by omega⟩
    | cons r xs ih =>
      intro st hst hxs
      rcases hxs r (List.mem_cons_self ..) with ⟨hr1, hr2⟩
      have hstL : (natEnc st).length + 1 ≤ W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (show st ≤ primes.length by omega)) 1) hPlen
      have hst_next_le : (countStepFn (st, r)).2 + (xs.filter (fun r => decide (r.2 ≠ 0))).length ≤ primes.length := by
        by_cases h0 : r.2 = 0
        · simp [countStepFn, h0] at hst ⊢; omega
        · simp [countStepFn, h0] at hst ⊢; omega
      have hih := ih (countStepFn (st, r)).2 hst_next_le (fun y hy => hxs y (List.mem_cons_of_mem r hy))
      have hstepC := tmCountStep_cost (st, r) (W := 3 * W) (by omega) (by dsimp only; omega) hr1 (by dsimp only; omega)
      have hrL : (nat2Enc r).length ≤ 8 * W := by rw [nat2Enc_length]; omega
      have hst'L : (natEnc (countStepFn (st, r)).2).length ≤ W :=
        le_trans (natEnc_length_mono (show (countStepFn (st, r)).2 ≤ primes.length by omega)) (by omega)
      have hEmL : (listBitEnc natEnc (countStepFn (st, r)).1).length ≤ 3 * W := by
        unfold countStepFn; split_ifs
        · rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
        · simp only [listBitEnc, List.length_nil]; omega
      rw [listScanRev, listScanTime, listScanSpace, List.length_cons]
      refine ⟨hih.1, ?_, ?_, ?_⟩
      · rw [listBitEnc_append, List.length_append]
        have : (xs.length + 1) * (3 * W) = xs.length * (3 * W) + 3 * W := by ring
        omega
      · have : (xs.length + 1) * (5 * 10 ^ 4 * (3 * W)) = 5 * 10 ^ 4 * (3 * W) + xs.length * (5 * 10 ^ 4 * (3 * W)) := by ring
        omega
      · exact max_le (max_le (by omega) (by omega)) hih.2.2.2
  rcases hScanTS with ⟨hS1, hS2, hS3, hS4⟩
  have hScanC : (tmListScanStream tmCountStep).timeOf (0, sorted) ≤ 25 * 10 ^ 4 * NW ∧
      (tmListScanStream tmCountStep).spaceOf (0, sorted) ≤ 6000 * NW := by
    have ht := tmListScanStream_timeOf_le tmCountStep (0, sorted); dsimp only at ht
    have hs := tmListScanStream_spaceOf_le tmCountStep (0, sorted); dsimp only at hs
    have hmul : sorted.length * (5 * 10 ^ 4 * (3 * W)) ≤ 15 * 10 ^ 4 * NW := by
      have := Nat.mul_le_mul_right (15 * 10 ^ 4 * W) (show sorted.length ≤ N by omega)
      linarith only [this, show sorted.length * (5 * 10 ^ 4 * (3 * W)) = sorted.length * (15 * 10 ^ 4 * W) by ring,
        show N * (15 * 10 ^ 4 * W) = 15 * 10 ^ 4 * NW by dsimp only [NW]; ring]
    rw [h0L] at ht hs
    exact ⟨by omega, by omega⟩
  have hF := fst_cost nat2Enc (listBitEnc natEnc) inp (l := 20 * NW) (by dsimp only [inp]; omega)
  have hS := snd_cost nat2Enc (listBitEnc natEnc) inp (l := 20 * NW) (by dsimp only [inp]; omega)
  have hJ' := comp_cost _ (TM2Spec.snd natEnc natEnc) inp hF (snd_cost natEnc natEnc (W₂, J) (l := 5 * W) (by dsimp only; omega))
    (l := 25 * NW) (by dsimp only [Function.comp_apply, inp]; dsimp only [nat2Enc] at hFstL; omega)
    (t := 1500 * NW) (by omega) (s := 400 * NW) (by omega) (by omega)
  have hPPr := pair_cost _ _ inp hJ' hS (l := 25 * NW) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 5000 * NW) (by omega) (s := 800 * NW) (by omega) (by omega)
  have hPr0 := tmPrimeRecs_cost M J primes hW hJ hP
  have hPr0' : (tmPrimeRecs M).timeOf (J, primes) ≤ 10 ^ 7 * NU ∧
      (tmPrimeRecs M).spaceOf (J, primes) ≤ 100 * MS0 + 3 * 10 ^ 4 * NW := by
    have hr1 : 10 ^ 7 * (primes.length + 1) * (M0 + W) = 10 ^ 7 * ((primes.length + 1) * (M0 + W)) := by ring
    have hr2 : 3 * 10 ^ 4 * (primes.length + 1) * W = 3 * 10 ^ 4 * ((primes.length + 1) * W) := by ring
    exact ⟨by linarith only [hPr0.1, hr1, hPr_NU], by dsimp only [MS0]; linarith only [hPr0.2, hr2, hPr_NW]⟩
  have hPr := comp_cost _ (tmPrimeRecs M) inp hPPr hPr0' (l := 45 * NW)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc (listBitEnc natEnc)]; dsimp only [ps] at hpsL; dsimp only; omega)
    (t := 3 * 10 ^ 7 * NU) (by linarith only [hNW_NU])
    (s := 150 * MS0 + 4 * 10 ^ 4 * NW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])
  have hQrys0 := tmPiQryRecs_cost M (W₂, J) hW hW2 hJ hJW
  have hQrys0' : (tmPiQryRecs M).timeOf (W₂, J) ≤ 2 * 10 ^ 9 * NU ∧
      (tmPiQryRecs M).spaceOf (W₂, J) ≤ 400 * MS0 + 10 ^ 5 * NW := by
    have hr1 : 2 * 10 ^ 9 * (J + 1) * (M0 + W) = 2 * 10 ^ 9 * ((J + 1) * (M0 + W)) := by ring
    have hr2 : 10 ^ 5 * (J + 1) * W = 10 ^ 5 * ((J + 1) * W) := by ring
    exact ⟨by linarith only [hQrys0.1, hr1, hJ_NU], by dsimp only [MS0]; linarith only [hQrys0.2, hr2, hJ_NW]⟩
  have hQrys := comp_cost _ (tmPiQryRecs M) inp hF hQrys0' (l := 50 * NW)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [qs] at hqsL; omega)
    (t := 5 * 10 ^ 9 * NU) (by linarith only [hNW_NU])
    (s := 500 * MS0 + 12 * 10 ^ 4 * NW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])
  have hPPQ := pair_cost _ _ inp hPr hQrys (l := 60 * NW)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [ps, qs] at hpsL hqsL; omega)
    (t := 12 * 10 ^ 9 * NU) (by linarith only [hNW_NU])
    (s := 600 * MS0 + 20 * 10 ^ 4 * NW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])
  have hApp0 : (tmListAppend nat2Enc).timeOf (ps, qs) ≤ 400 * NW ∧ (tmListAppend nat2Enc).spaceOf (ps, qs) ≤ 200 * NW :=
    ⟨le_trans (tmListAppend_timeOf_le nat2Enc (ps, qs)) (by dsimp only; omega),
     le_trans (tmListAppend_spaceOf_le nat2Enc (ps, qs)) (by dsimp only; omega)⟩
  have hApp := comp_cost _ (tmListAppend nat2Enc) inp hPPQ hApp0 (l := 110 * NW)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length (listBitEnc nat2Enc) (listBitEnc nat2Enc)]; dsimp only [all, ps, qs] at hallL hpsL hqsL; dsimp only; omega)
    (t := 3 * 10 ^ 10 * NU) (by linarith only [hNW_NU])
    (s := 700 * MS0 + 30 * 10 ^ 4 * NW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])
  have hSort0 : tmMergeSortNatPair.timeOf all ≤ 2 * 10 ^ 4 * Nlog ∧ tmMergeSortNatPair.spaceOf all ≤ 400 * NW := by
    have h := tmMergeSortNatPair_cost all (W := 3 * W) (fun r hr => (hallBd r hr).1)
    have hlog : Nat.log 2 (all.length + 1) + 2 = Nat.log 2 N + 2 := by rw [hallLen]
    have hinner : (listBitEnc nat2Enc all).length + all.length * (3 * W + 1) + 1 ≤ 26 * NW := by
      have h1 : all.length * (3 * W + 1) ≤ N * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : N * (4 * W) = 4 * NW := by dsimp only [NW]; ring
      omega
    have hmul : 400 * (Nat.log 2 N + 2) * (26 * NW) = 10400 * Nlog := by dsimp only [Nlog, NW]; ring
    exact ⟨le_trans h.1 (by rw [hlog]; nlinarith only [hinner, hmul]), by omega⟩
  have hSorted := comp_cost _ tmMergeSortNatPair inp hApp hSort0 (l := 70 * NW)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [sorted, all, ps, qs] at hsortL hallL; omega)
    (t := 7 * 10 ^ 10 * NU) (by linarith only [hNlog_NU, hNW_NU])
    (s := 750 * MS0 + 40 * 10 ^ 4 * NW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])
  have hC0 := const_cost (pairBitEnc nat2Enc (listBitEnc natEnc)) natEnc 0 inp (l := 20 * NW) (by rw [h0L]; dsimp only [inp]; omega)
  have hPScan := pair_cost _ _ inp hC0 hSorted (l := 45 * NW)
    (by dsimp only [Function.comp_apply, inp]; rw [h0L]; dsimp only [sorted, all, ps, qs] at hsortL; omega)
    (t := 16 * 10 ^ 10 * NU) (by linarith only [hNW_NU])
    (s := 800 * MS0 + 50 * 10 ^ 4 * NW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])
  have hScanOutL : (pairBitEnc natEnc (listBitEnc natEnc) (listScanRev countStepFn 0 sorted)).length ≤ 10 * NW := by
    rw [pairBitEnc_length]; omega
  have hScan := comp_cost _ (tmListScanStream tmCountStep) inp hPScan hScanC (l := 60 * NW)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc (listBitEnc nat2Enc)]; dsimp only; rw [h0L]
        dsimp only [sorted, all, ps, qs] at hsortL hScanOutL; omega)
    (t := 35 * 10 ^ 10 * NU) (by linarith only [hNW_NU])
    (s := 850 * MS0 + 60 * 10 ^ 4 * NW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])
  have hEndSnd := snd_cost natEnc (listBitEnc natEnc) (listScanRev countStepFn 0 sorted) (l := 15 * NW) (by omega)
  have hSndScan := comp_cost _ _ inp hScan hEndSnd (l := 45 * NW)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [sorted, all, ps, qs] at hScanOutL hS2; omega)
    (t := 8 * 10 ^ 11 * NU) (by linarith only [hNW_NU])
    (s := 900 * MS0 + 75 * 10 ^ 4 * NW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])
  have hRev0 : (tmListReverse natEnc).timeOf (listScanRev countStepFn 0 sorted).2 ≤ 100 * NW ∧
      (tmListReverse natEnc).spaceOf (listScanRev countStepFn 0 sorted).2 ≤ 50 * NW :=
    ⟨le_trans (tmListReverse_timeOf_le natEnc _) (by omega),
     le_trans (tmListReverse_spaceOf_le natEnc _) (by omega)⟩
  have hOutL : (listBitEnc natEnc (listScanRev countStepFn 0 sorted).2.reverse).length ≤ 3 * NW := by
    rw [listBitEnc_reverse_length]; exact hS2
  dsimp only [tmExtractPiSmall, TM2Spec.weaken]
  have hr1 : 4 * 10 ^ 12 * N * (M0 + (Nat.log 2 N + 2) * W) = 4 * 10 ^ 12 * NU := by dsimp only [NU]; ring
  have hr2 : 10 ^ 6 * N * W = 10 ^ 6 * NW := by dsimp only [NW]; ring
  rw [hr1, hr2]
  exact comp_cost _ (tmListReverse natEnc) inp hSndScan hRev0 (l := 35 * NW)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [sorted, all, ps, qs] at hOutL hS2; omega)
    (t := 4 * 10 ^ 12 * NU) (by linarith only [hNW_NU])
    (s := 10 ^ 3 * MS0 + 10 ^ 6 * NW) (by linarith only [Nat.zero_le MS0]) (by linarith only [Nat.zero_le MS0])

attribute [irreducible] tmExtractPiSmall

/-! ### Stage D (`tmLegendreCombine`) -/

private abbrev LegElem := (ℕ × (ℕ × ℕ)) × ℕ
private abbrev legElemEnc : LegElem → List Bool := pairBitEnc nat3Enc natEnc

private noncomputable def tmLegDecode :
    TM2Spec legElemEnc (pairBitEnc boolBitEnc natEnc)
      (fun e => (decide ((e.1.1 - 1) % 2 = 1), (e.1.1 - 1) / 2)) :=
  let mCode := TM2Spec.comp (TM2Spec.fst nat3Enc natEnc) tm3_1
  let mC1 := TM2Spec.comp (TM2Spec.pair mCode (TM2Spec.const legElemEnc natEnc 1)) tmNatSub
  let mRaw := TM2Spec.pair (TM2Spec.comp mC1 tmNatMod2) (TM2Spec.comp mC1 tmNatShiftR1)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLegDecode_cost (e : LegElem) {W : ℕ}
    (hW : 4 ≤ W) (hC : (natEnc e.1.1).length ≤ W) (hP : (natEnc e.1.2.1).length ≤ W)
    (hN : (natEnc e.1.2.2).length ≤ W) (hPi : (natEnc e.2).length ≤ W) :
    tmLegDecode.timeOf e ≤ 3 * 10 ^ 5 * W ∧ tmLegDecode.spaceOf e ≤ 5000 * W := by
  rcases e with ⟨⟨code, ⟨pos, neg⟩⟩, piS⟩
  dsimp only at hC hP hN hPi ⊢
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hC1L : (natEnc (code - 1)).length ≤ W := le_trans (natEnc_length_sub_le code 1) hC
  have hMagL : (natEnc ((code - 1) / 2)).length ≤ W := le_trans (natEnc_length_div_le (code - 1) 2) hC1L
  have h3L : (nat3Enc (code, (pos, neg))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc natEnc ((code, (pos, neg)), piS)).length ≤ 16 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  let inp : LegElem := ((code, (pos, neg)), piS)
  have hFst := fst_cost nat3Enc natEnc inp (l := 12 * W) (by dsimp only [inp]; omega)
  have hCode := comp_cost _ tm3_1 inp hFst (tm3_1_cost (code, (pos, neg)) (W := 4 * W) (by dsimp only; omega)) (l := 30 * W)
    (by dsimp only [Function.comp_apply, inp]; omega) (t := 3000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hConst1 := const_cost legElemEnc natEnc 1 inp (l := 20 * W) (by rw [h1L]; dsimp only [legElemEnc, inp]; omega)
  have hPC1 := pair_cost _ _ inp hCode hConst1 (l := 22 * W) (by dsimp only [Function.comp_apply, legElemEnc, inp]; rw [h1L]; omega)
    (t := 10 ^ 4 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hSub0 : tmNatSub.timeOf (code, 1) ≤ 40 * W ∧ tmNatSub.spaceOf (code, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatSub_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatSub_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  have hC1 := comp_cost _ tmNatSub inp hPC1 hSub0 (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; omega)
    (t := 25 * 10 ^ 3 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hMod2 : tmNatMod2.timeOf (code - 1) ≤ 10 * W ∧ tmNatMod2.spaceOf (code - 1) ≤ 10 * W :=
    ⟨le_trans (tmNatMod2_timeOf_le _) (by omega), le_trans (tmNatMod2_spaceOf_le _) (by omega)⟩
  have hIsNeg := comp_cost _ tmNatMod2 inp hC1 hMod2 (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; simp only [boolBitEnc, List.length_singleton]; omega)
    (t := 6 * 10 ^ 4 * W) (by omega) (s := 1800 * W) (by omega) (by omega)
  have hShR : tmNatShiftR1.timeOf (code - 1) ≤ 10 * W ∧ tmNatShiftR1.spaceOf (code - 1) ≤ 10 * W :=
    ⟨le_trans (tmNatShiftR1_timeOf_le _) (by omega), le_trans (tmNatShiftR1_spaceOf_le _) (by omega)⟩
  have hMag := comp_cost _ tmNatShiftR1 inp hC1 hShR (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; omega)
    (t := 6 * 10 ^ 4 * W) (by omega) (s := 1800 * W) (by omega) (by omega)
  dsimp only [tmLegDecode, TM2Spec.weaken]
  exact pair_cost _ _ inp hIsNeg hMag (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; simp only [boolBitEnc, List.length_singleton]; omega)
    (t := 3 * 10 ^ 5 * W) (by omega) (s := 5000 * W) (by omega) (by omega)

attribute [irreducible] tmLegDecode

private def legTotPosFn (e : LegElem) : ℕ :=
  (if decide ((e.1.1 - 1) % 2 = 1) then 0 else (e.1.1 - 1) / 2) + e.1.2.1 + e.2

private def legTotNegFn (e : LegElem) : ℕ :=
  (if decide ((e.1.1 - 1) % 2 = 1) then (e.1.1 - 1) / 2 else 0) + e.1.2.2 + 1

private noncomputable def tmLegTotPos : TM2Spec legElemEnc natEnc legTotPosFn :=
  let mPos := TM2Spec.comp (TM2Spec.fst nat3Enc natEnc) tm3_2
  let mPiS := TM2Spec.snd nat3Enc natEnc
  let mIsNeg := TM2Spec.comp tmLegDecode (TM2Spec.fst boolBitEnc natEnc)
  let mMag := TM2Spec.comp tmLegDecode (TM2Spec.snd boolBitEnc natEnc)
  let mPosPart := TM2Spec.cond mIsNeg (TM2Spec.const legElemEnc natEnc 0) mMag
  let mRaw := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mPosPart mPos) tmNatAdd) mPiS) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLegTotPos_cost (e : LegElem) {W : ℕ}
    (hW : 4 ≤ W) (hC : (natEnc e.1.1).length ≤ W) (hP : (natEnc e.1.2.1).length ≤ W)
    (hN : (natEnc e.1.2.2).length ≤ W) (hPi : (natEnc e.2).length ≤ W) :
    tmLegTotPos.timeOf e ≤ 7 * 10 ^ 7 * W ∧ tmLegTotPos.spaceOf e ≤ 2 * 10 ^ 4 * W := by
  rcases e with ⟨⟨code, ⟨pos, neg⟩⟩, piS⟩
  dsimp only at hC hP hN hPi ⊢
  set isNeg := decide ((code - 1) % 2 = 1)
  set mag := (code - 1) / 2
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hMagL : (natEnc mag).length ≤ W := le_trans (natEnc_length_div_le (code - 1) 2) (le_trans (natEnc_length_sub_le code 1) hC)
  have hPosPartL : (natEnc (if isNeg then 0 else mag)).length ≤ W := by split_ifs <;> omega
  have hPP1L : (natEnc ((if isNeg then 0 else mag) + pos)).length ≤ W + 1 :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  have hTotPosL : (natEnc ((if isNeg then 0 else mag) + pos + piS)).length ≤ W + 2 :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  have h3L : (nat3Enc (code, (pos, neg))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc natEnc ((code, (pos, neg)), piS)).length ≤ 16 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hDecL : (pairBitEnc boolBitEnc natEnc (isNeg, mag)).length ≤ 2 * W := by
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; omega
  let inp : LegElem := ((code, (pos, neg)), piS)
  have hFst := fst_cost nat3Enc natEnc inp (l := 12 * W) (by dsimp only [inp]; omega)
  have hPos := comp_cost _ tm3_2 inp hFst (tm3_2_cost (code, (pos, neg)) (W := 4 * W) (by dsimp only; omega)) (l := 30 * W)
    (by dsimp only [Function.comp_apply, inp]; omega) (t := 6000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hPiS := snd_cost nat3Enc natEnc inp (l := 12 * W) (by dsimp only [inp]; omega)
  have hDec := tmLegDecode_cost inp hW hC hP hN hPi
  have hIsNeg := comp_cost tmLegDecode (TM2Spec.fst boolBitEnc natEnc) inp hDec
    (fst_cost boolBitEnc natEnc (isNeg, mag) (l := 2 * W) (by simp only [boolBitEnc, List.length_singleton]; omega)) (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; simp only [boolBitEnc, List.length_singleton]; dsimp only [isNeg, mag] at hDecL; omega)
    (t := 65 * 10 ^ 4 * W) (by omega) (s := 7000 * W) (by omega) (by omega)
  have hMag := comp_cost tmLegDecode (TM2Spec.snd boolBitEnc natEnc) inp hDec
    (snd_cost boolBitEnc natEnc (isNeg, mag) (l := 2 * W) (by simp only [boolBitEnc, List.length_singleton]; omega)) (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; dsimp only [isNeg, mag] at hDecL hMagL; omega)
    (t := 65 * 10 ^ 4 * W) (by omega) (s := 7000 * W) (by omega) (by omega)
  have hZero := const_cost legElemEnc natEnc 0 inp (l := 20 * W) (by rw [h0L]; dsimp only [legElemEnc, inp]; omega)
  have hPosPart := cond_cost_both _ _ _ inp hIsNeg hZero hMag (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; dsimp only [isNeg, mag] at hPosPartL; omega)
    (t := 3 * 10 ^ 6 * W) (by omega) (by omega)
    (s := 10 ^ 4 * W) (by omega) (by omega) (by omega)
  have hP1 := pair_cost _ _ inp hPosPart hPos (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; dsimp only [isNeg, mag] at hPosPartL; omega)
    (t := 7 * 10 ^ 6 * W) (by omega) (s := 12 * 10 ^ 3 * W) (by omega) (by omega)
  have hAdd1 : tmNatAdd.timeOf ((if isNeg then 0 else mag), pos) ≤ 40 * W ∧
      tmNatAdd.spaceOf ((if isNeg then 0 else mag), pos) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hA1 := comp_cost _ tmNatAdd inp hP1 hAdd1 (l := 30 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; dsimp only [isNeg, mag] at hPosPartL hPP1L; omega)
    (t := 15 * 10 ^ 6 * W) (by omega) (s := 14 * 10 ^ 3 * W) (by omega) (by omega)
  have hP2 := pair_cost _ _ inp hA1 hPiS (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; dsimp only [isNeg, mag] at hPP1L; omega)
    (t := 32 * 10 ^ 6 * W) (by omega) (s := 16 * 10 ^ 3 * W) (by omega) (by omega)
  have hAdd2 : tmNatAdd.timeOf (((if isNeg then 0 else mag) + pos), piS) ≤ 50 * W ∧
      tmNatAdd.spaceOf (((if isNeg then 0 else mag) + pos), piS) ≤ 50 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  dsimp only [tmLegTotPos, TM2Spec.weaken]
  exact comp_cost _ tmNatAdd inp hP2 hAdd2 (l := 30 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; dsimp only [isNeg, mag] at hPP1L hTotPosL; omega)
    (t := 7 * 10 ^ 7 * W) (by omega) (s := 2 * 10 ^ 4 * W) (by omega) (by omega)

attribute [irreducible] tmLegTotPos

private noncomputable def tmLegTotNeg : TM2Spec legElemEnc natEnc legTotNegFn :=
  let mNeg := TM2Spec.comp (TM2Spec.fst nat3Enc natEnc) tm3_3
  let mIsNeg := TM2Spec.comp tmLegDecode (TM2Spec.fst boolBitEnc natEnc)
  let mMag := TM2Spec.comp tmLegDecode (TM2Spec.snd boolBitEnc natEnc)
  let mNegPart := TM2Spec.cond mIsNeg mMag (TM2Spec.const legElemEnc natEnc 0)
  let mRaw := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mNegPart mNeg) tmNatAdd) (TM2Spec.const legElemEnc natEnc 1)) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLegTotNeg_cost (e : LegElem) {W : ℕ}
    (hW : 4 ≤ W) (hC : (natEnc e.1.1).length ≤ W) (hP : (natEnc e.1.2.1).length ≤ W)
    (hN : (natEnc e.1.2.2).length ≤ W) (hPi : (natEnc e.2).length ≤ W) :
    tmLegTotNeg.timeOf e ≤ 7 * 10 ^ 7 * W ∧ tmLegTotNeg.spaceOf e ≤ 2 * 10 ^ 4 * W := by
  rcases e with ⟨⟨code, ⟨pos, neg⟩⟩, piS⟩
  dsimp only at hC hP hN hPi ⊢
  set isNeg := decide ((code - 1) % 2 = 1)
  set mag := (code - 1) / 2
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hMagL : (natEnc mag).length ≤ W := le_trans (natEnc_length_div_le (code - 1) 2) (le_trans (natEnc_length_sub_le code 1) hC)
  have hNegPartL : (natEnc (if isNeg then mag else 0)).length ≤ W := by split_ifs <;> omega
  have hNN1L : (natEnc ((if isNeg then mag else 0) + neg)).length ≤ W + 1 :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  have hTotNegL : (natEnc ((if isNeg then mag else 0) + neg + 1)).length ≤ W + 2 :=
    le_trans (natEnc_length_add_le _ _) (by rw [h1L]; omega)
  have h3L : (nat3Enc (code, (pos, neg))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc natEnc ((code, (pos, neg)), piS)).length ≤ 16 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hDecL : (pairBitEnc boolBitEnc natEnc (isNeg, mag)).length ≤ 2 * W := by
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; omega
  let inp : LegElem := ((code, (pos, neg)), piS)
  have hFst := fst_cost nat3Enc natEnc inp (l := 12 * W) (by dsimp only [inp]; omega)
  have hNeg := comp_cost _ tm3_3 inp hFst (tm3_3_cost (code, (pos, neg)) (W := 4 * W) (by dsimp only; omega)) (l := 30 * W)
    (by dsimp only [Function.comp_apply, inp]; omega) (t := 6000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hDec := tmLegDecode_cost inp hW hC hP hN hPi
  have hIsNeg := comp_cost tmLegDecode (TM2Spec.fst boolBitEnc natEnc) inp hDec
    (fst_cost boolBitEnc natEnc (isNeg, mag) (l := 2 * W) (by simp only [boolBitEnc, List.length_singleton]; omega)) (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; simp only [boolBitEnc, List.length_singleton]; dsimp only [isNeg, mag] at hDecL; omega)
    (t := 65 * 10 ^ 4 * W) (by omega) (s := 7000 * W) (by omega) (by omega)
  have hMag := comp_cost tmLegDecode (TM2Spec.snd boolBitEnc natEnc) inp hDec
    (snd_cost boolBitEnc natEnc (isNeg, mag) (l := 2 * W) (by simp only [boolBitEnc, List.length_singleton]; omega)) (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; dsimp only [isNeg, mag] at hDecL hMagL; omega)
    (t := 65 * 10 ^ 4 * W) (by omega) (s := 7000 * W) (by omega) (by omega)
  have hZero := const_cost legElemEnc natEnc 0 inp (l := 20 * W) (by rw [h0L]; dsimp only [legElemEnc, inp]; omega)
  have hOne := const_cost legElemEnc natEnc 1 inp (l := 20 * W) (by rw [h1L]; dsimp only [legElemEnc, inp]; omega)
  have hNegPart := cond_cost_both _ _ _ inp hIsNeg hMag hZero (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; dsimp only [isNeg, mag] at hNegPartL; omega)
    (t := 3 * 10 ^ 6 * W) (by omega) (by omega)
    (s := 10 ^ 4 * W) (by omega) (by omega) (by omega)
  have hN1 := pair_cost _ _ inp hNegPart hNeg (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; dsimp only [isNeg, mag] at hNegPartL; omega)
    (t := 7 * 10 ^ 6 * W) (by omega) (s := 12 * 10 ^ 3 * W) (by omega) (by omega)
  have hAdd3 : tmNatAdd.timeOf ((if isNeg then mag else 0), neg) ≤ 40 * W ∧
      tmNatAdd.spaceOf ((if isNeg then mag else 0), neg) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hB1 := comp_cost _ tmNatAdd inp hN1 hAdd3 (l := 30 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; dsimp only [isNeg, mag] at hNegPartL hNN1L; omega)
    (t := 15 * 10 ^ 6 * W) (by omega) (s := 14 * 10 ^ 3 * W) (by omega) (by omega)
  have hN2 := pair_cost _ _ inp hB1 hOne (l := 25 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; rw [h1L]; dsimp only [isNeg, mag] at hNN1L; omega)
    (t := 32 * 10 ^ 6 * W) (by omega) (s := 16 * 10 ^ 3 * W) (by omega) (by omega)
  have hAdd4 : tmNatAdd.timeOf (((if isNeg then mag else 0) + neg), 1) ≤ 50 * W ∧
      tmNatAdd.spaceOf (((if isNeg then mag else 0) + neg), 1) ≤ 50 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [h1L]; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [h1L]; omega)⟩
  dsimp only [tmLegTotNeg, TM2Spec.weaken]
  exact comp_cost _ tmNatAdd inp hN2 hAdd4 (l := 30 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; rw [h1L]; dsimp only [isNeg, mag] at hNN1L hTotNegL; omega)
    (t := 7 * 10 ^ 7 * W) (by omega) (s := 2 * 10 ^ 4 * W) (by omega) (by omega)

attribute [irreducible] tmLegTotNeg

private noncomputable def tmLegendreCombineElem :
    TM2Spec legElemEnc natEnc legendreCombineElem :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmLegTotPos tmLegTotNeg) tmNatSub
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLegendreCombineElem_cost (e : LegElem) {W : ℕ}
    (hW : 4 ≤ W) (hC : (natEnc e.1.1).length ≤ W) (hP : (natEnc e.1.2.1).length ≤ W)
    (hN : (natEnc e.1.2.2).length ≤ W) (hPi : (natEnc e.2).length ≤ W) :
    tmLegendreCombineElem.timeOf e ≤ 7 * 10 ^ 8 * W ∧
    tmLegendreCombineElem.spaceOf e ≤ 4 * 10 ^ 4 * W := by
  rcases e with ⟨⟨code, ⟨pos, neg⟩⟩, piS⟩
  dsimp only at hC hP hN hPi ⊢
  set isNeg := decide ((code - 1) % 2 = 1)
  set mag := (code - 1) / 2
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hMagL : (natEnc mag).length ≤ W := le_trans (natEnc_length_div_le (code - 1) 2) (le_trans (natEnc_length_sub_le code 1) hC)
  have hPosPartL : (natEnc (if isNeg then 0 else mag)).length ≤ W := by split_ifs <;> omega
  have hNegPartL : (natEnc (if isNeg then mag else 0)).length ≤ W := by split_ifs <;> omega
  have hPP1L : (natEnc ((if isNeg then 0 else mag) + pos)).length ≤ W + 1 :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  have hTotPosL : (natEnc ((if isNeg then 0 else mag) + pos + piS)).length ≤ W + 2 :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  have hNN1L : (natEnc ((if isNeg then mag else 0) + neg)).length ≤ W + 1 :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  have hTotNegL : (natEnc ((if isNeg then mag else 0) + neg + 1)).length ≤ W + 2 :=
    le_trans (natEnc_length_add_le _ _) (by rw [h1L]; omega)
  have hResL : (natEnc (((if isNeg then 0 else mag) + pos + piS) - ((if isNeg then mag else 0) + neg + 1))).length ≤ W + 2 :=
    le_trans (natEnc_length_sub_le _ _) hTotPosL
  have h3L : (nat3Enc (code, (pos, neg))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc natEnc ((code, (pos, neg)), piS)).length ≤ 16 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  let inp : LegElem := ((code, (pos, neg)), piS)
  have hTotPos := tmLegTotPos_cost inp hW hC hP hN hPi
  have hTotNeg := tmLegTotNeg_cost inp hW hC hP hN hPi
  have hPPN := pair_cost _ _ inp hTotPos hTotNeg (l := 30 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, legTotPosFn, legTotNegFn, inp]; dsimp only [isNeg, mag] at hTotPosL hTotNegL; omega)
    (t := 3 * 10 ^ 8 * W) (by omega) (s := 3 * 10 ^ 4 * W) (by omega) (by omega)
  have hSubF : tmNatSub.timeOf (legTotPosFn inp, legTotNegFn inp) ≤ 60 * W ∧
      tmNatSub.spaceOf (legTotPosFn inp, legTotNegFn inp) ≤ 60 * W :=
    ⟨le_trans (tmNatSub_timeOf_le _) (by dsimp only [legTotPosFn, legTotNegFn, inp]; dsimp only [isNeg, mag] at hTotPosL hTotNegL; omega),
     le_trans (tmNatSub_spaceOf_le _) (by dsimp only [legTotPosFn, legTotNegFn, inp]; dsimp only [isNeg, mag] at hTotPosL hTotNegL; omega)⟩
  dsimp only [tmLegendreCombineElem, TM2Spec.weaken]
  exact comp_cost _ tmNatSub inp hPPN hSubF (l := 35 * W)
    (by dsimp only [Function.comp_apply, legElemEnc, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only [legTotPosFn, legTotNegFn]; dsimp only [isNeg, mag] at hTotPosL hTotNegL hResL; omega)
    (t := 7 * 10 ^ 8 * W) (by omega) (s := 4 * 10 ^ 4 * W) (by omega) (by omega)

attribute [irreducible] tmLegendreCombineElem

private noncomputable def tmLegendreCombineStep :
    TM2Spec (pairBitEnc unitEnc legElemEnc) (pairBitEnc (listBitEnc natEnc) unitEnc) legendreCombineStepFn :=
  let mRaw := TM2Spec.pair
    (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd unitEnc legElemEnc) tmLegendreCombineElem) (tmSingleton natEnc))
    (TM2Spec.const (pairBitEnc unitEnc legElemEnc) unitEnc ())
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLegendreCombineStep_cost (a : Unit × LegElem) {W : ℕ}
    (hW : 4 ≤ W) (hC : (natEnc a.2.1.1).length ≤ W) (hP : (natEnc a.2.1.2.1).length ≤ W)
    (hN : (natEnc a.2.1.2.2).length ≤ W) (hPi : (natEnc a.2.2).length ≤ W) :
    tmLegendreCombineStep.timeOf a ≤ 7 * 10 ^ 9 * W ∧
    tmLegendreCombineStep.spaceOf a ≤ 8 * 10 ^ 4 * W := by
  rcases a with ⟨⟨⟩, ⟨⟨code, ⟨pos, neg⟩⟩, piS⟩⟩
  dsimp only at hC hP hN hPi ⊢
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hElemL : (legElemEnc ((code, (pos, neg)), piS)).length ≤ 16 * W := by
    rw [legElemEnc, pairBitEnc_length, nat3Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc unitEnc legElemEnc ((), ((code, (pos, neg)), piS))).length ≤ 20 * W := by
    rw [pairBitEnc_length]; dsimp only; change 2 * 0 + 2 + _ ≤ _; omega
  have hResL : (natEnc (legendreCombineElem ((code, (pos, neg)), piS))).length ≤ W + 2 := by
    unfold legendreCombineElem; dsimp only
    have hMagL : (natEnc ((code - 1) / 2)).length ≤ W :=
      le_trans (natEnc_length_div_le (code - 1) 2) (le_trans (natEnc_length_sub_le code 1) hC)
    have h0L : (natEnc 0).length = 0 := natEnc_length_zero
    have hPP : (natEnc (if decide ((code - 1) % 2 = 1) then 0 else (code - 1) / 2)).length ≤ W := by
      split_ifs <;> omega
    have h1 := natEnc_length_add_le (if decide ((code - 1) % 2 = 1) then 0 else (code - 1) / 2) pos
    have h2 := natEnc_length_add_le ((if decide ((code - 1) % 2 = 1) then 0 else (code - 1) / 2) + pos) piS
    exact le_trans (natEnc_length_sub_le _ _) (by omega)
  have hSingL : (listBitEnc natEnc [legendreCombineElem ((code, (pos, neg)), piS)]).length ≤ 4 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  let inp : Unit × LegElem := ((), ((code, (pos, neg)), piS))
  have hSnd := snd_cost unitEnc legElemEnc inp (l := 20 * W) (by dsimp only [inp]; change 0 + _ + 1 ≤ _; omega)
  have hEl0 := tmLegendreCombineElem_cost inp.2 hW hC hP hN hPi
  have hEl := comp_cost _ tmLegendreCombineElem inp hSnd hEl0 (l := 45 * W)
    (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 15 * 10 ^ 8 * W) (by omega) (s := 5 * 10 ^ 4 * W) (by omega) (by omega)
  have hSing0 : (tmSingleton natEnc).timeOf (legendreCombineElem ((code, (pos, neg)), piS)) ≤ 200 * W ∧
      (tmSingleton natEnc).spaceOf (legendreCombineElem ((code, (pos, neg)), piS)) ≤ 100 * W := by
    rcases tmSingleton_cost natEnc (legendreCombineElem ((code, (pos, neg)), piS)) with ⟨h1, h2⟩
    exact ⟨le_trans h1 (by omega), le_trans h2 (by omega)⟩
  have hEm := comp_cost _ (tmSingleton natEnc) inp hEl hSing0 (l := 30 * W)
    (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 32 * 10 ^ 8 * W) (by omega) (s := 6 * 10 ^ 4 * W) (by omega) (by omega)
  have hCU := const_cost (pairBitEnc unitEnc legElemEnc) unitEnc () inp (l := 25 * W)
    (by dsimp only [inp]; change _ + 0 + 1 ≤ _; omega)
  dsimp only [tmLegendreCombineStep, TM2Spec.weaken]
  exact pair_cost _ _ inp hEm hCU (l := 30 * W)
    (by dsimp only [Function.comp_apply, inp]; change _ + _ + 0 + 1 ≤ _; omega)
    (t := 7 * 10 ^ 9 * W) (by omega) (s := 8 * 10 ^ 4 * W) (by omega) (by omega)

attribute [irreducible] tmLegendreCombineStep

/-- `FinTM2` machine for Stage D (`legendreCombine`).
Input: `((codes, corrs), pis)`. Output: `legendreCombine codes corrs pis`. -/
private noncomputable def tmLegendreCombine :
    TM2Spec (pairBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc)) (listBitEnc natEnc))
      (listBitEnc natEnc) (fun p => legendreCombine p.1.1 p.1.2 p.2) :=
  let ea1 := pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc)
  let ea := pairBitEnc ea1 (listBitEnc natEnc)
  let mZip1 := TM2Spec.comp (TM2Spec.fst ea1 (listBitEnc natEnc)) (tmListZip natEnc nat2Enc)
  let mZip2 := TM2Spec.comp (TM2Spec.pair mZip1 (TM2Spec.snd ea1 (listBitEnc natEnc))) (tmListZip nat3Enc natEnc)
  let mScan := TM2Spec.comp (TM2Spec.pair (TM2Spec.const ea unitEnc ()) mZip2) (tmListScanStream tmLegendreCombineStep)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd unitEnc (listBitEnc natEnc))) (tmListReverse natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLegendreCombine_cost (codes : List ℕ) (corrs : List (ℕ × ℕ)) (pis : List ℕ) {N W : ℕ}
    (hW : 4 ≤ W) (hN : 1 ≤ N)
    (hL1 : codes.length ≤ N) (hL2 : corrs.length ≤ N) (hL3 : pis.length ≤ N)
    (hC : ∀ c ∈ codes, (natEnc c).length ≤ W)
    (hCr : ∀ r ∈ corrs, (natEnc r.1).length ≤ W ∧ (natEnc r.2).length ≤ W)
    (hPi : ∀ x ∈ pis, (natEnc x).length ≤ W) :
    tmLegendreCombine.timeOf ((codes, corrs), pis) ≤ 2 * 10 ^ 11 * N * W ∧
    tmLegendreCombine.spaceOf ((codes, corrs), pis) ≤ 2 * 10 ^ 5 * N * W := by
  set NW := N * W
  have hW_NW : W ≤ NW := Nat.le_mul_of_pos_left W hN
  have hCodesL : (listBitEnc natEnc codes).length ≤ 3 * NW := by
    have h1 := listBitEnc_length_le_mul natEnc hC
    have h2 : codes.length * (2 * W + 2) ≤ N * (3 * W) := Nat.mul_le_mul hL1 (by omega)
    have h3 : N * (3 * W) = 3 * NW := by dsimp only [NW]; ring
    linarith only [h1, h2, h3]
  have hCorrsL : (listBitEnc nat2Enc corrs).length ≤ 8 * NW := by
    have h1 := listBitEnc_length_le_mul nat2Enc (W := 3 * W + 2) (fun r hr => by
      rcases hCr r hr with ⟨ha, hb⟩; rw [nat2Enc_length]; omega)
    have h2 : corrs.length * (2 * (3 * W + 2) + 2) ≤ N * (8 * W) := Nat.mul_le_mul hL2 (by omega)
    have h3 : N * (8 * W) = 8 * NW := by dsimp only [NW]; ring
    linarith only [h1, h2, h3]
  have hPisL : (listBitEnc natEnc pis).length ≤ 3 * NW := by
    have h1 := listBitEnc_length_le_mul natEnc hPi
    have h2 : pis.length * (2 * W + 2) ≤ N * (3 * W) := Nat.mul_le_mul hL3 (by omega)
    have h3 : N * (3 * W) = 3 * NW := by dsimp only [NW]; ring
    linarith only [h1, h2, h3]
  set z1 := codes.zip corrs
  set z2 := z1.zip pis
  have hz1L : (listBitEnc nat3Enc z1).length ≤ 14 * NW := by
    have h := listBitEnc_zip_length_le natEnc nat2Enc codes corrs
    change (listBitEnc (pairBitEnc natEnc nat2Enc) (codes.zip corrs)).length ≤ 14 * NW; omega
  have hz2L : (listBitEnc legElemEnc z2).length ≤ 32 * NW := by
    have h := listBitEnc_zip_length_le nat3Enc natEnc z1 pis
    change (listBitEnc (pairBitEnc nat3Enc natEnc) (z1.zip pis)).length ≤ 32 * NW; omega
  have hz2Len : z2.length ≤ N := by
    have h1 : z1.length ≤ codes.length := by simp [z1]
    have h2 : z2.length ≤ z1.length := by simp [z2]
    omega
  have hz2Bd : ∀ e ∈ z2, (natEnc e.1.1).length ≤ W ∧ (natEnc e.1.2.1).length ≤ W ∧
      (natEnc e.1.2.2).length ≤ W ∧ (natEnc e.2).length ≤ W := fun e he => by
    have h1 := List.of_mem_zip he
    have h2 := List.of_mem_zip h1.1
    rcases hCr _ h2.2 with ⟨ha, hb⟩
    exact ⟨hC _ h2.1, ha, hb, hPi _ h1.2⟩
  have hScanEq := listScanRev_legendreCombineStepFn z2
  have hScanTS :
      (listBitEnc natEnc (listScanRev legendreCombineStepFn () z2).2).length ≤ 4 * NW ∧
      listScanTime unitEnc legElemEnc natEnc legendreCombineStepFn tmLegendreCombineStep.timeOf () z2 ≤
        z2.length * (15 * 10 ^ 9 * W) ∧
      listScanSpace unitEnc legElemEnc natEnc legendreCombineStepFn tmLegendreCombineStep.spaceOf () z2 ≤
        9 * 10 ^ 4 * W := by
    suffices h : ∀ xs : List LegElem,
        (∀ e ∈ xs, (natEnc e.1.1).length ≤ W ∧ (natEnc e.1.2.1).length ≤ W ∧
          (natEnc e.1.2.2).length ≤ W ∧ (natEnc e.2).length ≤ W) →
        (listBitEnc natEnc (listScanRev legendreCombineStepFn () xs).2).length ≤ xs.length * (4 * W) ∧
        listScanTime unitEnc legElemEnc natEnc legendreCombineStepFn tmLegendreCombineStep.timeOf () xs ≤
          xs.length * (15 * 10 ^ 9 * W) ∧
        listScanSpace unitEnc legElemEnc natEnc legendreCombineStepFn tmLegendreCombineStep.spaceOf () xs ≤
          9 * 10 ^ 4 * W by
      have h0 := h z2 hz2Bd
      have hmul : z2.length * (4 * W) ≤ 4 * NW := by
        have h1 := Nat.mul_le_mul_right (4 * W) hz2Len
        have h2 : N * (4 * W) = 4 * NW := by dsimp only [NW]; ring
        linarith only [h1, h2]
      exact ⟨le_trans h0.1 hmul, h0.2.1, h0.2.2⟩
    intro xs
    induction xs with
    | nil =>
      intro _
      simp only [listScanRev, listScanTime, listScanSpace, listBitEnc, List.length_nil, zero_mul]
      exact ⟨by omega, by omega, by omega⟩
    | cons e xs ih =>
      intro hxs
      rcases hxs e (List.mem_cons_self ..) with ⟨hCe, hPe, hNe, hPie⟩
      have hih := ih (fun y hy => hxs y (List.mem_cons_of_mem e hy))
      have hstC := tmLegendreCombineStep_cost ((), e) hW hCe hPe hNe hPie
      have heL : (legElemEnc e).length ≤ 16 * W := by
        rw [legElemEnc, pairBitEnc_length, nat3Enc_length]; omega
      have hResL : (natEnc (legendreCombineElem e)).length ≤ W + 2 := by
        unfold legendreCombineElem; dsimp only
        have hMagL : (natEnc ((e.1.1 - 1) / 2)).length ≤ W :=
          le_trans (natEnc_length_div_le (e.1.1 - 1) 2) (le_trans (natEnc_length_sub_le e.1.1 1) hCe)
        have h0L : (natEnc 0).length = 0 := natEnc_length_zero
        have hPP : (natEnc (if decide ((e.1.1 - 1) % 2 = 1) then 0 else (e.1.1 - 1) / 2)).length ≤ W := by
          split_ifs <;> omega
        have h1 := natEnc_length_add_le (if decide ((e.1.1 - 1) % 2 = 1) then 0 else (e.1.1 - 1) / 2) e.1.2.1
        have h2 := natEnc_length_add_le ((if decide ((e.1.1 - 1) % 2 = 1) then 0 else (e.1.1 - 1) / 2) + e.1.2.1) e.2
        exact le_trans (natEnc_length_sub_le _ _) (by omega)
      have hEmL : (listBitEnc natEnc [legendreCombineElem e]).length ≤ 4 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
      have huL : (unitEnc ()).length = 0 := rfl
      rw [listScanRev, listScanTime, listScanSpace, List.length_cons]
      dsimp only [legendreCombineStepFn]
      refine ⟨?_, ?_, ?_⟩
      · rw [listBitEnc_append, List.length_append]
        have : (xs.length + 1) * (4 * W) = xs.length * (4 * W) + 4 * W := by ring
        omega
      · have : (xs.length + 1) * (15 * 10 ^ 9 * W) = 15 * 10 ^ 9 * W + xs.length * (15 * 10 ^ 9 * W) := by ring
        omega
      · exact max_le (max_le (by omega) (by omega)) hih.2.2
  rcases hScanTS with ⟨hSOut, hST, hSS⟩
  have hScanC : (tmListScanStream tmLegendreCombineStep).timeOf ((), z2) ≤ 16 * 10 ^ 9 * NW ∧
      (tmListScanStream tmLegendreCombineStep).spaceOf ((), z2) ≤ 10 ^ 5 * NW := by
    have ht := tmListScanStream_timeOf_le tmLegendreCombineStep ((), z2); dsimp only at ht
    have hs := tmListScanStream_spaceOf_le tmLegendreCombineStep ((), z2); dsimp only at hs
    rw [hScanEq.1] at ht hs
    have hmul : z2.length * (15 * 10 ^ 9 * W) ≤ 15 * 10 ^ 9 * NW := by
      have := Nat.mul_le_mul_right (15 * 10 ^ 9 * W) hz2Len
      linarith only [this, show N * (15 * 10 ^ 9 * W) = 15 * 10 ^ 9 * NW by dsimp only [NW]; ring]
    have huL : (unitEnc ()).length = 0 := rfl
    rw [huL] at ht hs
    exact ⟨by omega, by omega⟩
  let ea1 := pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc)
  let inp := ((codes, corrs), pis)
  have hFstL : (pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc) (codes, corrs)).length ≤ 16 * NW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc)) (listBitEnc natEnc) ((codes, corrs), pis)).length ≤ 38 * NW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hF := fst_cost ea1 (listBitEnc natEnc) inp (l := 25 * NW) (by dsimp only [ea1, inp]; omega)
  have hS := snd_cost ea1 (listBitEnc natEnc) inp (l := 25 * NW) (by dsimp only [ea1, inp]; omega)
  have hZ1_0 : (tmListZip natEnc nat2Enc).timeOf (codes, corrs) ≤ 3000 * NW ∧
      (tmListZip natEnc nat2Enc).spaceOf (codes, corrs) ≤ 600 * NW :=
    ⟨le_trans (tmListZip_timeOf_le natEnc nat2Enc (codes, corrs)) (by dsimp only; omega),
     le_trans (tmListZip_spaceOf_le natEnc nat2Enc (codes, corrs)) (by dsimp only; omega)⟩
  have hZip1 := comp_cost _ (tmListZip natEnc nat2Enc) inp hF hZ1_0 (l := 75 * NW)
    (by dsimp only [Function.comp_apply, ea1, inp]; dsimp only [z1, nat3Enc] at hz1L; omega)
    (t := 10 ^ 4 * NW) (by omega) (s := 1500 * NW) (by omega) (by omega)
  have hPZ2 := pair_cost _ _ inp hZip1 hS (l := 65 * NW)
    (by dsimp only [Function.comp_apply, ea1, inp]; dsimp only [z1, nat3Enc] at hz1L; omega)
    (t := 25 * 10 ^ 3 * NW) (by omega) (s := 2500 * NW) (by omega) (by omega)
  have hZ2_0 : (tmListZip nat3Enc natEnc).timeOf (z1, pis) ≤ 5000 * NW ∧
      (tmListZip nat3Enc natEnc).spaceOf (z1, pis) ≤ 1000 * NW :=
    ⟨le_trans (tmListZip_timeOf_le nat3Enc natEnc (z1, pis)) (by dsimp only; omega),
     le_trans (tmListZip_spaceOf_le nat3Enc natEnc (z1, pis)) (by dsimp only; omega)⟩
  have hZip2 := comp_cost _ (tmListZip nat3Enc natEnc) inp hPZ2 hZ2_0 (l := 120 * NW)
    (by dsimp only [Function.comp_apply, ea1, inp]
        rw [pairBitEnc_length (listBitEnc nat3Enc) (listBitEnc natEnc)]
        dsimp only [z2, z1, legElemEnc] at hz2L hz1L; dsimp only; omega)
    (t := 65 * 10 ^ 3 * NW) (by omega) (s := 4500 * NW) (by omega) (by omega)
  have hCU := const_cost (pairBitEnc ea1 (listBitEnc natEnc)) unitEnc () inp (l := 45 * NW)
    (by dsimp only [ea1, inp]; change _ + 0 + 1 ≤ _; omega)
  have hPScan := pair_cost _ _ inp hCU hZip2 (l := 80 * NW)
    (by dsimp only [Function.comp_apply, ea1, inp]; dsimp only [z2, z1, legElemEnc] at hz2L; change _ + 0 + _ + 1 ≤ _; omega)
    (t := 15 * 10 ^ 4 * NW) (by omega) (s := 6500 * NW) (by omega) (by omega)
  have hScanOutL : (pairBitEnc unitEnc (listBitEnc natEnc) (listScanRev legendreCombineStepFn () z2)).length ≤ 6 * NW := by
    rw [pairBitEnc_length, hScanEq.1]; change 2 * 0 + 2 + _ ≤ _; omega
  have hScan := comp_cost _ (tmListScanStream tmLegendreCombineStep) inp hPScan hScanC (l := 90 * NW)
    (by dsimp only [Function.comp_apply, ea1, inp, legElemEnc]
        rw [pairBitEnc_length unitEnc (listBitEnc (pairBitEnc nat3Enc natEnc))]
        dsimp only [z2, z1, legElemEnc] at hz2L hScanOutL; dsimp only; change _ + (2 * 0 + 2 + _) + _ + 1 ≤ _; omega)
    (t := 35 * 10 ^ 9 * NW) (by omega) (s := 12 * 10 ^ 4 * NW) (by omega) (by omega)
  have hEndSnd := snd_cost unitEnc (listBitEnc natEnc) (listScanRev legendreCombineStepFn () z2) (l := 10 * NW)
    (by rw [hScanEq.1]; change 0 + _ + 1 ≤ _; omega)
  have hSndScan := comp_cost _ _ inp hScan hEndSnd (l := 60 * NW)
    (by dsimp only [Function.comp_apply, ea1, inp]; dsimp only [z2, z1] at hScanOutL hSOut; omega)
    (t := 8 * 10 ^ 10 * NW) (by omega) (s := 15 * 10 ^ 4 * NW) (by omega) (by omega)
  have hRev0 : (tmListReverse natEnc).timeOf (listScanRev legendreCombineStepFn () z2).2 ≤ 120 * NW ∧
      (tmListReverse natEnc).spaceOf (listScanRev legendreCombineStepFn () z2).2 ≤ 60 * NW :=
    ⟨le_trans (tmListReverse_timeOf_le natEnc _) (by omega),
     le_trans (tmListReverse_spaceOf_le natEnc _) (by omega)⟩
  have hOutL : (listBitEnc natEnc (listScanRev legendreCombineStepFn () z2).2.reverse).length ≤ 4 * NW := by
    rw [listBitEnc_reverse_length]; exact hSOut
  dsimp only [tmLegendreCombine, TM2Spec.weaken]
  have hr1 : 2 * 10 ^ 11 * N * W = 2 * 10 ^ 11 * NW := by dsimp only [NW]; ring
  have hr2 : 2 * 10 ^ 5 * N * W = 2 * 10 ^ 5 * NW := by dsimp only [NW]; ring
  rw [hr1, hr2]
  exact comp_cost _ (tmListReverse natEnc) inp hSndScan hRev0 (l := 55 * NW)
    (by dsimp only [Function.comp_apply, ea1, inp]; dsimp only [z2, z1] at hOutL hSOut; omega)
    (t := 2 * 10 ^ 11 * NW) (by omega) (s := 2 * 10 ^ 5 * NW) (by omega) (by omega)

attribute [irreducible] tmLegendreCombine

end BatchExtractorsTM2

/-! ## Section 3: Top-Level `FinTM2` Batch Prime Counting Machine (`tmBatchPrimeCount`) -/

section TopLevelBatchTM2

private abbrev BatchParams := (ℕ × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × List ℕ)
private abbrev batchParamsEnc : BatchParams → List Bool :=
  pairBitEnc nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))

private def batchParamsFn (p : ℕ × (ℕ × ℕ)) : BatchParams :=
  let n := p.1; let W₂ := p.2.1; let T := p.2.2
  let L := (natEnc n).length + 1
  let Δ₀ := disagreementRadius n L T
  let J := n / W₂
  let primes := primesUpTo (Nat.sqrt n)
  ((L, (T, n)), ((W₂, (Δ₀, J)), primes))

private noncomputable def tmDisagreementNum (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun p => 6 * p.1 * (p.2.1 + 1)) :=
  let mN := tm3_1
  let mL := tm3_2
  let m6N := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 6) mN) (tmNatMul M)
  let mL1 := TM2Spec.comp (TM2Spec.pair mL (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd
  let mRaw := TM2Spec.comp (TM2Spec.pair m6N mL1) (tmNatMul M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDisagreementNum_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : 10 ≤ W) (hn : (natEnc p.1).length + 1 ≤ W) (hL : (natEnc p.2.1).length + 1 ≤ W)
    (hT : (natEnc p.2.2).length + 1 ≤ W) :
    (tmDisagreementNum M).timeOf p ≤ 200 * mulTimeBound M (4 * W) + 2 * 10 ^ 5 * W ∧
    (tmDisagreementNum M).spaceOf p ≤ 40 * mulSpace M (4 * W) + 5000 * W := by
  rcases p with ⟨n, ⟨L, T⟩⟩
  dsimp only at hn hL hT ⊢
  set M0 := mulTimeBound M (4 * W)
  set MS0 := mulSpace M (4 * W)
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have h6L : (natEnc 6).length ≤ 3 := by decide
  have h6nL : (natEnc (6 * n)).length ≤ W + 3 := le_trans (natEnc_length_mul_le 6 n) (by omega)
  have hL1L : (natEnc (L + 1)).length ≤ W := le_trans (natEnc_length_succ_le L) (by omega)
  have hNumL : (natEnc (6 * n * (L + 1))).length ≤ 2 * W + 3 := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hInL : (nat3Enc (n, (L, T))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  let inp : ℕ × (ℕ × ℕ) := (n, (L, T))
  have hN := tm3_1_cost inp (W := 4 * W) (by dsimp only [inp]; omega)
  have hL' := tm3_2_cost inp (W := 4 * W) (by dsimp only [inp]; omega)
  have hC6 := const_cost nat3Enc natEnc 6 inp (l := 10 * W) (by dsimp only [inp]; omega)
  have hC1 := const_cost nat3Enc natEnc 1 inp (l := 10 * W) (by dsimp only [inp]; omega)
  have hP6N := pair_cost _ _ inp hC6 hN (l := 12 * W) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 6000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hMul1 : (tmNatMul M).timeOf (6, n) ≤ 10 * M0 + 150 * W ∧ (tmNatMul M).spaceOf (6, n) ≤ 10 * MS0 + 150 * W := by
    have ht := tmNatMul_timeOf_le M (6, n); have hs := tmNatMul_spaceOf_le M (6, n)
    have hm1 : M.time ((natEnc 6).length + (natEnc n).length) ≤ M0 := le_mulTimeBound M (by omega)
    have hm2 : M.time ((natEnc 6).length + (natEnc n).length) * maxPushCount M.tm ≤ MS0 := Nat.mul_le_mul_right _ hm1
    exact ⟨by dsimp only at ht; omega, by dsimp only at hs; omega⟩
  have h6N := comp_cost _ (tmNatMul M) inp hP6N hMul1 (l := 15 * W)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 30 * M0 + 15 * 10 ^ 3 * W) (by omega) (s := 15 * MS0 + 1000 * W) (by omega) (by omega)
  have hPL1 := pair_cost _ _ inp hL' hC1 (l := 12 * W) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 8000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hAdd1 : tmNatAdd.timeOf (L, 1) ≤ 40 * W ∧ tmNatAdd.spaceOf (L, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega), le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hL1 := comp_cost _ tmNatAdd inp hPL1 hAdd1 (l := 15 * W)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 20 * 10 ^ 3 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hPNum := pair_cost _ _ inp h6N hL1 (l := 15 * W) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 70 * M0 + 8 * 10 ^ 4 * W) (by omega) (s := 25 * MS0 + 2500 * W) (by omega) (by omega)
  have hMul2 : (tmNatMul M).timeOf (6 * n, L + 1) ≤ 10 * M0 + 250 * W ∧
      (tmNatMul M).spaceOf (6 * n, L + 1) ≤ 10 * MS0 + 250 * W := by
    have ht := tmNatMul_timeOf_le M (6 * n, L + 1); have hs := tmNatMul_spaceOf_le M (6 * n, L + 1)
    have hm1 : M.time ((natEnc (6 * n)).length + (natEnc (L + 1)).length) ≤ M0 := le_mulTimeBound M (by omega)
    have hm2 : M.time ((natEnc (6 * n)).length + (natEnc (L + 1)).length) * maxPushCount M.tm ≤ MS0 := Nat.mul_le_mul_right _ hm1
    exact ⟨by dsimp only at ht; omega, by dsimp only at hs; omega⟩
  dsimp only [tmDisagreementNum, TM2Spec.weaken]
  exact comp_cost _ (tmNatMul M) inp hPNum hMul2 (l := 20 * W)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 200 * M0 + 2 * 10 ^ 5 * W) (by omega) (s := 40 * MS0 + 5000 * W) (by omega) (by omega)

attribute [irreducible] tmDisagreementNum

private noncomputable def tmNatDivIrr : TM2Spec nat2Enc natEnc (fun p => p.1 / p.2) := tmNatDiv

private lemma tmNatDivIrr_timeOf_le (p : ℕ × ℕ) :
    tmNatDivIrr.timeOf p ≤ 300000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 300000000 :=
  tmNatDiv_timeOf_le p

private lemma tmNatDivIrr_spaceOf_le (p : ℕ × ℕ) :
    tmNatDivIrr.spaceOf p ≤ 22000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 22000 :=
  tmNatDiv_spaceOf_le p

attribute [irreducible] tmNatDivIrr

private noncomputable def tmDisagreementRadius (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun p => disagreementRadius p.1 p.2.1 p.2.2) :=
  let mQ := TM2Spec.comp (TM2Spec.pair (tmDisagreementNum M) tm3_3) tmNatDivIrr
  let mRaw := TM2Spec.comp (TM2Spec.pair mQ (TM2Spec.const nat3Enc natEnc 2)) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDisagreementRadius_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : 10 ≤ W) (hn : (natEnc p.1).length + 1 ≤ W) (hL : (natEnc p.2.1).length + 1 ≤ W)
    (hT : (natEnc p.2.2).length + 1 ≤ W) :
    (tmDisagreementRadius M).timeOf p ≤ 10 ^ 12 * W ^ 2 + 10 ^ 4 * mulTimeBound M (4 * W) ∧
    (tmDisagreementRadius M).spaceOf p ≤ 10 ^ 6 * W + 100 * mulSpace M (4 * W) := by
  rcases p with ⟨n, ⟨L, T⟩⟩
  dsimp only at hn hL hT ⊢
  set M0 := mulTimeBound M (4 * W)
  set MS0 := mulSpace M (4 * W)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have h2L : (natEnc 2).length ≤ 2 := by decide
  have h6L : (natEnc 6).length ≤ 3 := by decide
  have h6nL : (natEnc (6 * n)).length ≤ W + 3 := le_trans (natEnc_length_mul_le 6 n) (by omega)
  have hL1L : (natEnc (L + 1)).length ≤ W := le_trans (natEnc_length_succ_le L) (by omega)
  have hNumL : (natEnc (6 * n * (L + 1))).length ≤ 2 * W + 3 := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hQL : (natEnc ((6 * n * (L + 1)) / T)).length ≤ 2 * W + 3 := le_trans (natEnc_length_div_le _ _) hNumL
  have hResL : (natEnc ((6 * n * (L + 1)) / T + 2)).length ≤ 2 * W + 4 := le_trans (natEnc_length_add_le _ _) (by omega)
  have hInL : (nat3Enc (n, (L, T))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  let inp : ℕ × (ℕ × ℕ) := (n, (L, T))
  have hNum := tmDisagreementNum_cost M inp hW hn hL hT
  have hT' := tm3_3_cost inp (W := 4 * W) (by dsimp only [inp]; omega)
  have hC2 := const_cost nat3Enc natEnc 2 inp (l := 10 * W) (by dsimp only [inp]; omega)
  have hPQ := pair_cost _ _ inp hNum hT' (l := 15 * W) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 500 * M0 + 5 * 10 ^ 5 * W) (by omega) (s := 50 * MS0 + 8000 * W) (by omega) (by omega)
  have hDiv0 : tmNatDivIrr.timeOf (6 * n * (L + 1), T) ≤ 6 * 10 ^ 9 * W ^ 2 ∧
      tmNatDivIrr.spaceOf (6 * n * (L + 1), T) ≤ 12 * 10 ^ 4 * W := by
    have ht := tmNatDivIrr_timeOf_le (6 * n * (L + 1), T); dsimp only at ht
    have hs := tmNatDivIrr_spaceOf_le (6 * n * (L + 1), T); dsimp only at hs
    have hsq : ((natEnc (6 * n * (L + 1))).length + (natEnc T).length + 1) ^ 2 ≤ (4 * W) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h4 : (4 * W) ^ 2 = 16 * W ^ 2 := by ring
    exact ⟨by nlinarith only [ht, hsq, h4, hW_W2, hW], by omega⟩
  have hQ := comp_cost _ tmNatDivIrr inp hPQ hDiv0 (l := 25 * W)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 1200 * M0 + 15 * 10 ^ 9 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le M0])
    (s := 60 * MS0 + 16 * 10 ^ 4 * W) (by omega) (by omega)
  have hPRes := pair_cost _ _ inp hQ hC2 (l := 20 * W) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 3000 * M0 + 35 * 10 ^ 9 * W ^ 2) (by linarith only [hW_W2, Nat.zero_le M0])
    (s := 80 * MS0 + 20 * 10 ^ 4 * W) (by omega) (by omega)
  have hAdd2 : tmNatAdd.timeOf ((6 * n * (L + 1)) / T, 2) ≤ 100 * W ∧
      tmNatAdd.spaceOf ((6 * n * (L + 1)) / T, 2) ≤ 100 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega), le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  dsimp only [tmDisagreementRadius, TM2Spec.weaken]
  exact comp_cost _ tmNatAdd inp hPRes hAdd2 (l := 25 * W)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 10 ^ 12 * W ^ 2 + 10 ^ 4 * M0) (by linarith only [hW_W2, Nat.zero_le M0])
    (s := 10 ^ 6 * W + 100 * MS0) (by omega) (by omega)

attribute [irreducible] tmDisagreementRadius

private noncomputable def tmBatchParamsLeft :
    TM2Spec nat3Enc nat3Enc (fun p => ((natEnc p.1).length + 1, (p.2.2, p.1))) :=
  let mN := tm3_1
  let mT := tm3_3
  let mL := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mN tmNatBitLen) (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd
  let mRaw := TM2Spec.pair mL (TM2Spec.pair mT mN)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBatchParamsLeft_cost (p : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : 10 ≤ W) (hn : (natEnc p.1).length + 2 ≤ W) (hW2 : (natEnc p.2.1).length + 1 ≤ W)
    (hT : (natEnc p.2.2).length + 1 ≤ W) :
    tmBatchParamsLeft.timeOf p ≤ 10 ^ 5 * W ∧ tmBatchParamsLeft.spaceOf p ≤ 4000 * W := by
  rcases p with ⟨n, ⟨W₂, T⟩⟩
  dsimp only at hn hW2 hT ⊢
  set L := (natEnc n).length + 1
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hBitLenL : (natEnc (natEnc n).length).length + 1 ≤ W := by
    have := natEnc_length_le_self (natEnc n).length; omega
  have hLL : (natEnc L).length + 1 ≤ W := by
    have := natEnc_length_le_self L; dsimp only [L] at this ⊢; omega
  have hInL : (nat3Enc (n, (W₂, T))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  let inp : ℕ × (ℕ × ℕ) := (n, (W₂, T))
  have hN := tm3_1_cost inp (W := 4 * W) (by dsimp only [inp]; omega)
  have hT' := tm3_3_cost inp (W := 4 * W) (by dsimp only [inp]; omega)
  have hBL0 : tmNatBitLen.timeOf n ≤ 30 * W ∧ tmNatBitLen.spaceOf n ≤ 10 * W :=
    ⟨le_trans (tmNatBitLen_timeOf_le n) (by omega), le_trans (tmNatBitLen_spaceOf_le n) (by omega)⟩
  have hBL := comp_cost _ tmNatBitLen inp hN hBL0 (l := 12 * W) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 6000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hC1 := const_cost nat3Enc natEnc 1 inp (l := 10 * W) (by dsimp only [inp]; omega)
  have hPL := pair_cost _ _ inp hBL hC1 (l := 12 * W) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 15 * 10 ^ 3 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hAddL : tmNatAdd.timeOf ((natEnc n).length, 1) ≤ 40 * W ∧ tmNatAdd.spaceOf ((natEnc n).length, 1) ≤ 40 * W :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega), le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hL' := comp_cost _ tmNatAdd inp hPL hAddL (l := 15 * W)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; dsimp only [L] at hLL; omega)
    (t := 35 * 10 ^ 3 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hTN := pair_cost _ _ inp hT' hN (l := 12 * W) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 10 ^ 4 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  dsimp only [tmBatchParamsLeft, TM2Spec.weaken]
  exact pair_cost _ _ inp hL' hTN (l := 15 * W)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; dsimp only [L] at hLL; omega)
    (t := 10 ^ 5 * W) (by omega) (s := 4000 * W) (by omega) (by omega)

attribute [irreducible] tmBatchParamsLeft

private noncomputable def tmBatchParamsR1 (M : MulSpec) :
    TM2Spec nat3Enc nat3Enc
      (fun p => (p.2.1, (disagreementRadius p.1 ((natEnc p.1).length + 1) p.2.2, p.1 / p.2.1))) :=
  let mN := tm3_1
  let mW₂ := tm3_2
  let mT := tm3_3
  let mL := TM2Spec.comp tmBatchParamsLeft tm3_1
  let mΔ₀ := TM2Spec.comp (TM2Spec.pair mN (TM2Spec.pair mL mT)) (tmDisagreementRadius M)
  let mJ := TM2Spec.comp (TM2Spec.pair mN mW₂) tmNatDivIrr
  let mRaw := TM2Spec.pair mW₂ (TM2Spec.pair mΔ₀ mJ)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBatchParamsR1_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : 10 ≤ W) (hn : (natEnc p.1).length + 2 ≤ W) (hW2 : (natEnc p.2.1).length + 1 ≤ W)
    (hT : (natEnc p.2.2).length + 1 ≤ W)
    (hΔ : (natEnc (disagreementRadius p.1 ((natEnc p.1).length + 1) p.2.2)).length ≤ W) :
    (tmBatchParamsR1 M).timeOf p ≤ 3 * 10 ^ 13 * W ^ 2 + 2 * 10 ^ 5 * mulTimeBound M (4 * W) ∧
    (tmBatchParamsR1 M).spaceOf p ≤ 2 * 10 ^ 6 * W + 200 * mulSpace M (4 * W) := by
  rcases p with ⟨n, ⟨W₂, T⟩⟩
  dsimp only at hn hW2 hT hΔ ⊢
  set L := (natEnc n).length + 1
  set Δ₀ := disagreementRadius n L T
  set J := n / W₂
  set M0 := mulTimeBound M (4 * W)
  set MS0 := mulSpace M (4 * W)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hLL : (natEnc L).length + 1 ≤ W := by
    have := natEnc_length_le_self L; dsimp only [L] at this ⊢; omega
  have hJL : (natEnc J).length ≤ W := le_trans (natEnc_length_div_le n W₂) (by omega)
  have hInL : (nat3Enc (n, (W₂, T))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hLeftL : (nat3Enc (L, (T, n))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  let inp : ℕ × (ℕ × ℕ) := (n, (W₂, T))
  have hN := tm3_1_cost inp (W := 4 * W) (by dsimp only [inp]; omega)
  have hW2' := tm3_2_cost inp (W := 4 * W) (by dsimp only [inp]; omega)
  have hT' := tm3_3_cost inp (W := 4 * W) (by dsimp only [inp]; omega)
  have hLeft0 := tmBatchParamsLeft_cost inp hW hn hW2 hT
  have hL' := comp_cost tmBatchParamsLeft tm3_1 inp hLeft0
    (tm3_1_cost (L, (T, n)) (W := 4 * W) (by dsimp only; omega)) (l := 20 * W)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [L] at hLeftL hLL; omega)
    (t := 25 * 10 ^ 4 * W) (by omega) (s := 6000 * W) (by omega) (by omega)
  have hPLT := pair_cost _ _ inp hL' hT' (l := 12 * W) (by dsimp only [Function.comp_apply, inp]; dsimp only [L] at hLL; omega)
    (t := 6 * 10 ^ 5 * W) (by omega) (s := 8000 * W) (by omega) (by omega)
  have hPNLT := pair_cost _ _ inp hN hPLT (l := 15 * W)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; dsimp only [L] at hLL; omega)
    (t := 13 * 10 ^ 5 * W) (by omega) (s := 10 ^ 4 * W) (by omega) (by omega)
  have hDR0 := tmDisagreementRadius_cost M (n, (L, T)) hW (by dsimp only; omega) hLL hT
  have hΔ' := comp_cost _ (tmDisagreementRadius M) inp hPNLT hDR0 (l := 20 * W)
    (by dsimp only [Function.comp_apply, inp]
        have hNLTL : (nat3Enc (n, (L, T))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
        dsimp only [L, Δ₀] at hNLTL hΔ; omega)
    (t := 3 * 10 ^ 12 * W ^ 2 + 3 * 10 ^ 4 * M0) (by linarith only [hW_W2, Nat.zero_le M0])
    (s := 11 * 10 ^ 5 * W + 100 * MS0) (by omega) (by omega)
  have hPNW := pair_cost _ _ inp hN hW2' (l := 12 * W) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 10 ^ 4 * W) (by omega) (s := 1000 * W) (by omega) (by omega)
  have hDivJ : tmNatDivIrr.timeOf (n, W₂) ≤ 2 * 10 ^ 9 * W ^ 2 ∧ tmNatDivIrr.spaceOf (n, W₂) ≤ 8 * 10 ^ 4 * W := by
    have ht := tmNatDivIrr_timeOf_le (n, W₂); dsimp only at ht
    have hs := tmNatDivIrr_spaceOf_le (n, W₂); dsimp only at hs
    have hsq : ((natEnc n).length + (natEnc W₂).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    exact ⟨by nlinarith only [ht, hsq, h4, hW_W2, hW], by omega⟩
  have hJ' := comp_cost _ tmNatDivIrr inp hPNW hDivJ (l := 16 * W)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; dsimp only [J] at hJL; omega)
    (t := 5 * 10 ^ 9 * W ^ 2) (by linarith only [hW_W2]) (s := 10 ^ 5 * W) (by omega) (by omega)
  have hΔJ := pair_cost _ _ inp hΔ' hJ' (l := 12 * W)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [L, Δ₀, J] at hΔ hJL; omega)
    (t := 8 * 10 ^ 12 * W ^ 2 + 7 * 10 ^ 4 * M0) (by linarith only [hW_W2, Nat.zero_le M0])
    (s := 13 * 10 ^ 5 * W + 150 * MS0) (by omega) (by omega)
  dsimp only [tmBatchParamsR1, TM2Spec.weaken]
  exact pair_cost _ _ inp hW2' hΔJ (l := 15 * W)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; dsimp only [L, Δ₀, J] at hΔ hJL; omega)
    (t := 3 * 10 ^ 13 * W ^ 2 + 2 * 10 ^ 5 * M0) (by linarith only [hW_W2, Nat.zero_le M0])
    (s := 2 * 10 ^ 6 * W + 200 * MS0) (by omega) (by omega)

attribute [irreducible] tmBatchParamsR1

private noncomputable def tmBatchParams (M : MulSpec) :
    TM2Spec nat3Enc batchParamsEnc batchParamsFn :=
  let mPrimes := TM2Spec.comp (TM2Spec.comp tm3_1 tmNatISqrt) tmPrimesUpToSmall
  let mRaw := TM2Spec.pair tmBatchParamsLeft (TM2Spec.pair (tmBatchParamsR1 M) mPrimes)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBatchParams_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : 10 ≤ W) (hn : (natEnc p.1).length + 2 ≤ W) (hW2 : (natEnc p.2.1).length + 1 ≤ W)
    (hT : (natEnc p.2.2).length + 1 ≤ W) (hΔ : (natEnc (disagreementRadius p.1 ((natEnc p.1).length + 1) p.2.2)).length ≤ W) :
    let z₀ := Nat.sqrt p.1
    (tmBatchParams M).timeOf p ≤
      10 ^ 16 * (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2 + 2 * 10 ^ 14 * W ^ 2 + 10 ^ 6 * mulTimeBound M (4 * W) ∧
    (tmBatchParams M).spaceOf p ≤
      10 ^ 6 * (z₀ + 1) * W + 10 ^ 7 * W + 500 * mulSpace M (4 * W) := by
  rcases p with ⟨n, ⟨W₂, T⟩⟩
  dsimp only at hn hW2 hT hΔ ⊢
  set L := (natEnc n).length + 1
  set z₀ := Nat.sqrt n
  set Δ₀ := disagreementRadius n L T
  set J := n / W₂
  set primes := primesUpTo z₀
  set M0 := mulTimeBound M (4 * W)
  set MS0 := mulSpace M (4 * W)
  set S_time := (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2
  set ZW := (z₀ + 1) * W
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW_ZW : W ≤ ZW := Nat.le_mul_of_pos_left W (Nat.succ_pos z₀)
  have hZW_S : ZW ≤ S_time := by
    have h1 : (z₀ + 1) * 1 * W ≤ (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hW_W2
    have h2 : (z₀ + 1) * 1 * W = ZW := by dsimp only [ZW]; ring
    dsimp only [S_time]; linarith only [h1, h2]
  have hW2_S : W ^ 2 ≤ S_time := by
    have h1 : 1 * 1 * W ^ 2 ≤ (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2 :=
      Nat.mul_le_mul_right (W ^ 2) (Nat.mul_le_mul (by omega) (by omega))
    dsimp only [S_time]; linarith only [h1]
  have hLL : (natEnc L).length + 1 ≤ W := by
    have := natEnc_length_le_self L; dsimp only [L] at this ⊢; omega
  have hJL : (natEnc J).length ≤ W := le_trans (natEnc_length_div_le n W₂) (by omega)
  have hz₀L : (natEnc z₀).length ≤ (natEnc n).length := natEnc_length_mono (Nat.sqrt_le_self n)
  have hPrL : (listBitEnc natEnc primes).length ≤ 3 * ZW := by
    have h1 := listBitEnc_primesUpTo_length_le z₀
    have h2 : (z₀ + 1) * (2 * (natEnc z₀).length + 2) ≤ (z₀ + 1) * (3 * W) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (z₀ + 1) * (3 * W) = 3 * ZW := by dsimp only [ZW]; ring
    linarith only [h1, h2, h3]
  have hInL : (nat3Enc (n, (W₂, T))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hLeftL : (nat3Enc (L, (T, n))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hR1L : (nat3Enc (W₂, (Δ₀, J))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hRightL : (pairBitEnc nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes)).length ≤ 18 * ZW := by
    rw [pairBitEnc_length]; dsimp only; omega
  let inp : ℕ × (ℕ × ℕ) := (n, (W₂, T))
  have hN := tm3_1_cost inp (W := 4 * W) (by dsimp only [inp]; omega)
  have hISqrt0 : tmNatISqrt.timeOf n ≤ 4 * 10 ^ 8 * W ^ 2 ∧ tmNatISqrt.spaceOf n ≤ 3 * 10 ^ 4 * W := by
    have ht := tmNatISqrt_timeOf_le n; have hs := tmNatISqrt_spaceOf_le n
    have hsq : ((natEnc n).length + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact ⟨by nlinarith only [ht, hsq, hW_W2, hW], by omega⟩
  have hZ0 := comp_cost _ tmNatISqrt inp hN hISqrt0 (l := 12 * W)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [z₀] at hz₀L; omega)
    (t := 10 ^ 9 * W ^ 2) (by linarith only [hW_W2]) (s := 4 * 10 ^ 4 * W) (by omega) (by omega)
  have hPr0 : tmPrimesUpToSmall.timeOf z₀ ≤ 2 * 10 ^ 14 * S_time ∧
      tmPrimesUpToSmall.spaceOf z₀ ≤ 3 * 10 ^ 5 * ZW := by
    have ht := tmPrimesUpToSmall_timeOf_le z₀
    have hs := tmPrimesUpToSmall_spaceOf_le z₀
    have hsq : ((natEnc z₀).length + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hm1 : (z₀ + 1) * (Nat.sqrt z₀ + 1) * ((natEnc z₀).length + 1) ^ 2 ≤ S_time :=
      Nat.mul_le_mul_left _ hsq
    have hm2 : (z₀ + 1) * ((natEnc z₀).length + 1) ≤ ZW := Nat.mul_le_mul_left _ (by omega)
    have hr1 : 80000000000000 * (z₀ + 1) * (Nat.sqrt z₀ + 1) * ((natEnc z₀).length + 1) ^ 2 =
        80000000000000 * ((z₀ + 1) * (Nat.sqrt z₀ + 1) * ((natEnc z₀).length + 1) ^ 2) := by ring
    have hr2 : 126004 * (z₀ + 1) * ((natEnc z₀).length + 1) =
        126004 * ((z₀ + 1) * ((natEnc z₀).length + 1)) := by ring
    have h1S : 1 ≤ S_time := le_trans (by nlinarith only [hW] : 1 ≤ W ^ 2) hW2_S
    have h1Z : 1 ≤ ZW := le_trans (by omega : 1 ≤ W) hW_ZW
    exact ⟨by nlinarith only [ht, hr1, hm1, h1S], by nlinarith only [hs, hr2, hm2, h1Z]⟩
  have hPrimes := comp_cost _ tmPrimesUpToSmall inp hZ0 hPr0 (l := 15 * ZW)
    (by dsimp only [Function.comp_apply, inp]; dsimp only [z₀, primes] at hz₀L hPrL; omega)
    (t := 5 * 10 ^ 14 * S_time + 3 * 10 ^ 9 * W ^ 2) (by linarith only [hZW_S, hW2_S, Nat.zero_le S_time, Nat.zero_le (W ^ 2)])
    (s := 35 * 10 ^ 4 * ZW + 5 * 10 ^ 4 * W) (by omega) (by omega)
  have hLeft := tmBatchParamsLeft_cost inp hW hn hW2 hT
  have hR1 := tmBatchParamsR1_cost M inp hW hn hW2 hT hΔ
  have hRight := pair_cost _ _ inp hR1 hPrimes (l := 25 * ZW)
    (by dsimp only [Function.comp_apply, inp]
        dsimp only [L, Δ₀, J, z₀, primes] at hR1L hPrL; omega)
    (t := 2 * 10 ^ 15 * S_time + 7 * 10 ^ 13 * W ^ 2 + 45 * 10 ^ 4 * M0)
    (by linarith only [hZW_S, hW2_S, Nat.zero_le M0, Nat.zero_le S_time, Nat.zero_le (W ^ 2)])
    (s := 6 * 10 ^ 5 * ZW + 3 * 10 ^ 6 * W + 300 * MS0) (by omega) (by omega)
  dsimp only [tmBatchParams, TM2Spec.weaken]
  have hr1 : 10 ^ 16 * (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2 = 10 ^ 16 * S_time := by dsimp only [S_time]; ring
  have hr2 : 10 ^ 6 * (z₀ + 1) * W = 10 ^ 6 * ZW := by dsimp only [ZW]; ring
  rw [hr1, hr2]
  exact pair_cost _ _ inp hLeft hRight (l := 35 * ZW)
    (by dsimp only [Function.comp_apply, inp]
        dsimp only [L, Δ₀, J, z₀, primes] at hLeftL hRightL; omega)
    (t := 10 ^ 16 * S_time + 2 * 10 ^ 14 * W ^ 2 + 10 ^ 6 * M0)
    (by linarith only [hZW_S, hW_W2, hW2_S, Nat.zero_le M0, Nat.zero_le S_time, Nat.zero_le (W ^ 2)])
    (s := 10 ^ 6 * ZW + 10 ^ 7 * W + 500 * MS0) (by omega) (by omega)

attribute [irreducible] tmBatchParams

/-! ### Entry-Size & Length Helper Lemmas for Section 3 Cost Proofs -/

private lemma primesUpTo_length_le (z₀ : ℕ) : (primesUpTo z₀).length ≤ z₀ := by
  have hnd := primesUpTo_nodup z₀
  rw [← List.toFinset_card_of_nodup hnd]
  calc (primesUpTo z₀).toFinset.card
      ≤ (Finset.Icc 1 z₀).card := Finset.card_le_card (fun p hp => by
        have h := mem_primesUpTo.mp (List.mem_toFinset.mp hp)
        exact Finset.mem_Icc.mpr ⟨h.2.one_le, h.1⟩)
    _ = z₀ := by simp

private lemma approxSiftedCountsList_entry_natAbs_le {L T n : ℕ} {primes : List ℕ}
    (hn : 1 ≤ n) (hL : (natEnc n).length + 1 ≤ L) :
    ∀ z ∈ approxSiftedCountsList L T n primes,
      z.natAbs ≤ 8 * (countingPrimeBase n (logApprox L T n) L) ^ 2 := by
  intro z hz
  unfold approxSiftedCountsList at hz
  rcases List.mem_map.mp hz with ⟨r, _, rfl⟩
  have h1 := crtSigned_natAbs_le (findCountingPrimes n (logApprox L T n) L).1
    (findCountingPrimes n (logApprox L T n) L).2 r.1 r.2
  have hspec := findCountingPrimes_spec (D := logApprox L T n) hn hL
  dsimp only at hspec
  rcases hspec with ⟨_, _, _, hq1, _, hq2, _, _, _, _⟩
  set M₀ := countingPrimeBase n (logApprox L T n) L
  have hmul : (findCountingPrimes n (logApprox L T n) L).1 *
      (findCountingPrimes n (logApprox L T n) L).2 ≤ (2 * M₀) * (4 * M₀) :=
    Nat.mul_le_mul hq1 hq2
  have hring : (2 * M₀) * (4 * M₀) = 8 * M₀ ^ 2 := by ring
  omega

private lemma nat_divisors_card_le_self (m : ℕ) : m.divisors.card ≤ m := by
  by_cases hm : m = 0
  · subst hm; simp
  · calc m.divisors.card
        ≤ (Finset.Icc 1 m).card := Finset.card_le_card (fun d hd => by
          have hmem := Nat.mem_divisors.mp hd
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hmem.1 (Nat.pos_of_ne_zero hm),
            Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hmem.1⟩)
      _ = m := by simp

private lemma localCorrectionStream_entry_le {L T n W₂ z₀ Δ₀ : ℕ} {primes : List ℕ}
    (h2Δ : 2 * Δ₀ + 1 < W₂) (hnodup : primes.Nodup)
    (hpr_iff : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ z₀) :
    ∀ r ∈ localCorrectionStream L T n W₂ Δ₀ primes,
      r.1 + r.2 ≤ (2 * Δ₀ + 1) * (2 * n) := by
  have hspec := localCorrectionStream_spec (L := L) (T := T) (n := n) (W₂ := W₂) (z₀ := z₀) (Δ₀ := Δ₀)
    h2Δ hnodup hpr_iff
  intro r hr
  rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
  have hle := (hspec.2 i hi).2
  refine le_trans hle ?_
  calc ∑ v ∈ Finset.range (2 * Δ₀ + 1),
        (if validM n W₂ Δ₀ (i + 1) v = true then (mOfJU W₂ Δ₀ (i + 1) v).divisors.card else 0)
      ≤ ∑ _v ∈ Finset.range (2 * Δ₀ + 1), (2 * n) := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs with hv
        · have hm2n : mOfJU W₂ Δ₀ (i + 1) v ≤ 2 * n := by
            unfold validM at hv
            rw [decide_eq_true_eq] at hv
            unfold mOfJU
            omega
          exact le_trans (nat_divisors_card_le_self _) hm2n
        · exact Nat.zero_le _
    _ = (2 * Δ₀ + 1) * (2 * n) := by simp

/-! ### Stage Sub-machines Taking `BatchParams` -/

private noncomputable def tmBatchCodesMeta :
    TM2Spec batchParamsEnc nat4Enc
      (fun par => ((par.1.1, par.1.2.1), (par.2.1.1, par.2.1.2.2))) :=
  let mP1 := TM2Spec.fst nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
  let mP2 := TM2Spec.snd nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
  let mR1 := TM2Spec.comp mP2 (TM2Spec.fst nat3Enc (listBitEnc natEnc))
  let mL := TM2Spec.comp mP1 tm3_1
  let mT := TM2Spec.comp mP1 tm3_2
  let mW₂ := TM2Spec.comp mR1 tm3_1
  let mJ := TM2Spec.comp mR1 tm3_3
  let mRaw := TM2Spec.pair (TM2Spec.pair mL mT) (TM2Spec.pair mW₂ mJ)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBatchCodesMeta_cost (par : BatchParams) {ZW W : ℕ}
    (hW : 10 ≤ W) (hW_ZW : W ≤ ZW)
    (hL : (natEnc par.1.1).length ≤ W) (hT : (natEnc par.1.2.1).length ≤ W)
    (hn : (natEnc par.1.2.2).length ≤ W) (hW2 : (natEnc par.2.1.1).length ≤ W)
    (hΔ : (natEnc par.2.1.2.1).length ≤ W) (hJ : (natEnc par.2.1.2.2).length ≤ W)
    (hPrL : (listBitEnc natEnc par.2.2).length ≤ 3 * ZW) :
    tmBatchCodesMeta.timeOf par ≤ 10 ^ 6 * ZW ∧ tmBatchCodesMeta.spaceOf par ≤ 10 ^ 4 * ZW := by
  rcases par with ⟨⟨L, ⟨T, n⟩⟩, ⟨⟨W₂, ⟨Δ₀, J⟩⟩, primes⟩⟩
  dsimp only at hL hT hn hW2 hΔ hJ hPrL ⊢
  have hP1L : (nat3Enc (L, (T, n))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hR1L : (nat3Enc (W₂, (Δ₀, J))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hP2L : (pairBitEnc nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes)).length ≤ 18 * ZW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
      ((L, (T, n)), ((W₂, (Δ₀, J)), primes))).length ≤ 34 * ZW := by
    rw [pairBitEnc_length]; dsimp only; omega
  let inp : BatchParams := ((L, (T, n)), ((W₂, (Δ₀, J)), primes))
  have hP1 := fst_cost nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc)) inp (l := 30 * ZW) (by dsimp only [inp]; omega)
  have hP2 := snd_cost nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc)) inp (l := 30 * ZW) (by dsimp only [inp]; omega)
  have hR1 := comp_cost _ (TM2Spec.fst nat3Enc (listBitEnc natEnc)) inp hP2
    (fst_cost nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes) (l := 12 * ZW) (by dsimp only; omega)) (l := 65 * ZW)
    (by dsimp only [Function.comp_apply, inp]; omega) (t := 4000 * ZW) (by omega) (s := 700 * ZW) (by omega) (by omega)
  have hL' := comp_cost _ tm3_1 inp hP1 (tm3_1_cost (L, (T, n)) (W := 4 * W) (by dsimp only; omega)) (l := 45 * ZW)
    (by dsimp only [Function.comp_apply, inp]; omega) (t := 5000 * ZW) (by omega) (s := 700 * ZW) (by omega) (by omega)
  have hT' := comp_cost _ tm3_2 inp hP1 (tm3_2_cost (L, (T, n)) (W := 4 * W) (by dsimp only; omega)) (l := 45 * ZW)
    (by dsimp only [Function.comp_apply, inp]; omega) (t := 8000 * ZW) (by omega) (s := 900 * ZW) (by omega) (by omega)
  have hW2' := comp_cost _ tm3_1 inp hR1 (tm3_1_cost (W₂, (Δ₀, J)) (W := 4 * W) (by dsimp only; omega)) (l := 45 * ZW)
    (by dsimp only [Function.comp_apply, inp]; omega) (t := 12 * 10 ^ 3 * ZW) (by omega) (s := 1200 * ZW) (by omega) (by omega)
  have hJ' := comp_cost _ tm3_3 inp hR1 (tm3_3_cost (W₂, (Δ₀, J)) (W := 4 * W) (by dsimp only; omega)) (l := 45 * ZW)
    (by dsimp only [Function.comp_apply, inp]; omega) (t := 15 * 10 ^ 3 * ZW) (by omega) (s := 1400 * ZW) (by omega) (by omega)
  have hLT := pair_cost _ _ inp hL' hT' (l := 40 * ZW) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 3 * 10 ^ 4 * ZW) (by omega) (s := 2000 * ZW) (by omega) (by omega)
  have hWJ := pair_cost _ _ inp hW2' hJ' (l := 40 * ZW) (by dsimp only [Function.comp_apply, inp]; omega)
    (t := 6 * 10 ^ 4 * ZW) (by omega) (s := 3000 * ZW) (by omega) (by omega)
  dsimp only [tmBatchCodesMeta, TM2Spec.weaken]
  exact pair_cost _ _ inp hLT hWJ (l := 50 * ZW)
    (by dsimp only [Function.comp_apply, inp]; rw [pairBitEnc_length natEnc natEnc, pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 10 ^ 6 * ZW) (by omega) (s := 10 ^ 4 * ZW) (by omega) (by omega)

attribute [irreducible] tmBatchCodesMeta

private noncomputable def tmBatchCodes (M : MulSpec) :
    TM2Spec batchParamsEnc (listBitEnc natEnc)
      (fun par =>
        let L := par.1.1; let T := par.1.2.1; let n := par.1.2.2
        let W₂ := par.2.1.1; let J := par.2.1.2.2; let primes := par.2.2
        extractCtilde L T W₂ J (approxSiftedCountsList L T n primes)) :=
  let mP1 := TM2Spec.fst nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
  let mP2 := TM2Spec.snd nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
  let mPr := TM2Spec.comp mP2 (TM2Spec.snd nat3Enc (listBitEnc natEnc))
  let mCtilde := TM2Spec.comp (TM2Spec.pair mP1 mPr) (tmApproxSiftedCounts M)
  let mRaw := TM2Spec.comp (TM2Spec.pair tmBatchCodesMeta mCtilde) (tmExtractCtilde M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBatchCodes_wiring (M : MulSpec) (par : BatchParams) {W ZW S_ex T_a S_a T_e S_e : ℕ}
    (hW : 10 ≤ W) (hW_ZW : W ≤ ZW)
    (hL : (natEnc par.1.1).length ≤ W) (hT : (natEnc par.1.2.1).length ≤ W)
    (hn : (natEnc par.1.2.2).length ≤ W) (hW2 : (natEnc par.2.1.1).length ≤ W)
    (hΔ : (natEnc par.2.1.2.1).length ≤ W) (hJ : (natEnc par.2.1.2.2).length ≤ W)
    (hPrL : (listBitEnc natEnc par.2.2).length ≤ 3 * ZW)
    (hCtL : (listBitEnc intBitEnc (approxSiftedCountsList par.1.1 par.1.2.1 par.1.2.2 par.2.2)).length ≤ 14 * S_ex)
    (hCodesL : (listBitEnc natEnc (extractCtilde par.1.1 par.1.2.1 par.2.1.1 par.2.1.2.2
      (approxSiftedCountsList par.1.1 par.1.2.1 par.1.2.2 par.2.2))).length ≤ 14 * S_ex)
    (hApproxC : (tmApproxSiftedCounts M).timeOf (par.1, par.2.2) ≤ T_a ∧
      (tmApproxSiftedCounts M).spaceOf (par.1, par.2.2) ≤ S_a)
    (hExtC : (tmExtractCtilde M).timeOf (((par.1.1, par.1.2.1), (par.2.1.1, par.2.1.2.2)),
        approxSiftedCountsList par.1.1 par.1.2.1 par.1.2.2 par.2.2) ≤ T_e ∧
      (tmExtractCtilde M).spaceOf (((par.1.1, par.1.2.1), (par.2.1.1, par.2.1.2.2)),
        approxSiftedCountsList par.1.1 par.1.2.1 par.1.2.2 par.2.2) ≤ S_e) :
    (tmBatchCodes M).timeOf par ≤ 8 * T_a + 2 * T_e + 5 * 10 ^ 6 * ZW + 5000 * S_ex ∧
    (tmBatchCodes M).spaceOf par ≤ S_a + S_e + 2 * 10 ^ 4 * ZW + 500 * S_ex := by
  rcases par with ⟨⟨L, ⟨T, n⟩⟩, ⟨⟨W₂, ⟨Δ₀, J⟩⟩, primes⟩⟩
  dsimp only at hL hT hn hW2 hΔ hJ hPrL hCtL hCodesL hApproxC hExtC ⊢
  have hP1L : (nat3Enc (L, (T, n))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hR1L : (nat3Enc (W₂, (Δ₀, J))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hP2L : (pairBitEnc nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes)).length ≤ 18 * ZW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
      ((L, (T, n)), ((W₂, (Δ₀, J)), primes))).length ≤ 34 * ZW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hMetaL : (nat4Enc ((L, T), (W₂, J))).length ≤ 14 * W := by
    rw [nat4Enc, pairBitEnc_length, nat2Enc_length, nat2Enc_length]; dsimp only; omega
  let par : BatchParams := ((L, (T, n)), ((W₂, (Δ₀, J)), primes))
  have hP1 := fst_cost nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc)) par (l := 30 * ZW) (by dsimp only [par]; omega)
  have hP2 := snd_cost nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc)) par (l := 30 * ZW) (by dsimp only [par]; omega)
  have hPr := comp_cost _ (TM2Spec.snd nat3Enc (listBitEnc natEnc)) par hP2
    (snd_cost nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes) (l := 12 * ZW) (by dsimp only; omega)) (l := 60 * ZW)
    (by dsimp only [Function.comp_apply, par]; omega) (t := 4000 * ZW) (by omega) (s := 700 * ZW) (by omega) (by omega)
  have hPArg := pair_cost _ _ par hP1 hPr (l := 50 * ZW) (by dsimp only [Function.comp_apply, par]; omega)
    (t := 15 * 10 ^ 3 * ZW) (by omega) (s := 1500 * ZW) (by omega) (by omega)
  have hCtilde := comp_cost _ (tmApproxSiftedCounts M) par hPArg hApproxC (l := 60 * ZW + 16 * S_ex)
    (by dsimp only [Function.comp_apply, batchParamsEnc, par]; rw [pairBitEnc_length nat3Enc (listBitEnc natEnc)]; dsimp only; omega)
    (t := 2 * T_a + 4 * 10 ^ 4 * ZW + 500 * S_ex) (by omega)
    (s := S_a + 2000 * ZW + 100 * S_ex) (by omega) (by omega)
  have hMeta := tmBatchCodesMeta_cost par hW hW_ZW hL hT hn hW2 hΔ hJ hPrL
  have hPMetaCt := pair_cost _ _ par hMeta hCtilde (l := 60 * ZW + 16 * S_ex)
    (by dsimp only [Function.comp_apply, batchParamsEnc, par]; omega)
    (t := 4 * T_a + 22 * 10 ^ 5 * ZW + 1500 * S_ex) (by omega)
    (s := S_a + 13 * 10 ^ 3 * ZW + 200 * S_ex) (by omega) (by omega)
  dsimp only [tmBatchCodes, TM2Spec.weaken]
  exact comp_cost _ (tmExtractCtilde M) par hPMetaCt hExtC (l := 70 * ZW + 60 * S_ex)
    (by dsimp only [Function.comp_apply, batchParamsEnc, par]; rw [pairBitEnc_length nat4Enc (listBitEnc intBitEnc)]; dsimp only; omega)
    (t := 8 * T_a + 2 * T_e + 5 * 10 ^ 6 * ZW + 5000 * S_ex) (by omega)
    (s := S_a + S_e + 2 * 10 ^ 4 * ZW + 500 * S_ex) (by omega) (by omega)

private lemma tmBatchCodes_cost (M : MulSpec) (n W₂ T : ℕ)
    (hn : 1 ≤ n) (_hW2 : 2 ≤ W₂) (hW2n : W₂ ≤ n)
    (hTlo : 2 * ((natEnc n).length + 1) + 4 ≤ T) (hTn : T ≤ n)
    (h2Δ : 2 * disagreementRadius n ((natEnc n).length + 1) T + 1 < W₂) :
    let L := (natEnc n).length + 1
    let z₀ := Nat.sqrt n
    let D := logApprox L T n
    let M₀ := countingPrimeBase n D L
    let W := L + 10
    let Wbig := 12 * W
    let K := D + 1 + (z₀ + 1) * W
    let N := 2 * (D + 1) + 1
    let B := 24 * Wbig
    let J := n / W₂
    let N_ex := D + 1 + J + 1
    (tmBatchCodes M).timeOf (batchParamsFn (n, (W₂, T))) ≤
      11 * 10 ^ 44 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) +
      11 * 10 ^ 37 *
        ((D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
         (z₀ + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
         K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) +
         Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + 3 * K)) +
      5 * 10 ^ 34 * (J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
      10 ^ 12 * N_ex * (Nat.log 2 N_ex + 2) * W ∧
    (tmBatchCodes M).spaceOf (batchParamsFn (n, (W₂, T))) ≤
      4 * 10 ^ 40 * (Wbig ^ 27 + mulSpace M (2 * Wbig)) +
      3 * 10 ^ 4 * mulSpace M (2 * N * B) +
      2 * 10 ^ 13 * (mulSpace M (10 * Wbig + 60) + Wbig ^ 2) +
      3 * 10 ^ 13 * (N * B + K * Wbig) + 10 ^ 7 * N_ex * W := by
  dsimp only
  set L := (natEnc n).length + 1
  set z₀ := Nat.sqrt n
  set Δ₀ := disagreementRadius n L T
  set J := n / W₂
  set primes := primesUpTo z₀
  set D := logApprox L T n
  set M₀ := countingPrimeBase n D L
  set W := L + 10
  set Wbig := 12 * W
  set K := D + 1 + (z₀ + 1) * W
  set N := 2 * (D + 1) + 1
  set B := 24 * Wbig
  set N_ex := D + 1 + J + 1
  set ZW := (z₀ + 1) * W
  set S_ex := N_ex * W
  set ctilde := approxSiftedCountsList L T n primes
  set codes := extractCtilde L T W₂ J ctilde
  have hW12 : 12 ≤ W := by
    have : 1 ≤ (natEnc n).length := by
      have := natEnc_length_mono hn; rw [natEnc_length_one] at this; exact this
    dsimp only [W, L]; omega
  have hPrLen : primes.length ≤ z₀ := primesUpTo_length_le z₀
  have hz₀_le_n : z₀ ≤ n := Nat.sqrt_le_self n
  have hT1 : 1 ≤ T := by dsimp only [L] at hTlo; omega
  have h2Δ' : 2 * Δ₀ + 1 < W₂ := h2Δ
  have hΔ_le_n : Δ₀ ≤ n := by omega
  have hJ_le_n : J ≤ n := Nat.div_le_self n W₂
  have hPr2 : ∀ p ∈ primes, 2 ≤ p := fun p hp => (mem_primesUpTo.mp hp).2.two_le
  have hPrN : ∀ p ∈ primes, p ≤ n := fun p hp => le_trans (mem_primesUpTo.mp hp).1 hz₀_le_n
  have hMaxPr : maxNatEncLen primes ≤ (natEnc n).length :=
    maxNatEncLen_le_of_forall (fun p hp => natEnc_length_mono (hPrN p hp))
  have hNW : (natEnc n).length ≤ W := by dsimp only [W, L]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTL : (natEnc T).length ≤ (natEnc n).length := natEnc_length_mono hTn
  have hW2L : (natEnc W₂).length ≤ (natEnc n).length := natEnc_length_mono hW2n
  have hΔL : (natEnc Δ₀).length ≤ (natEnc n).length := natEnc_length_mono hΔ_le_n
  have hJL : (natEnc J).length ≤ (natEnc n).length := natEnc_length_mono hJ_le_n
  have hz₀L : (natEnc z₀).length ≤ (natEnc n).length := natEnc_length_mono hz₀_le_n
  have hJW_le : (J + 1) * W₂ ≤ 2 * n := by
    have h1 : J * W₂ ≤ n := Nat.div_mul_le_self n W₂
    have h2 : (J + 1) * W₂ = J * W₂ + W₂ := by ring
    omega
  have hJWL : (natEnc ((J + 1) * W₂)).length + 1 ≤ W := by
    have h1 := natEnc_length_mono hJW_le
    have h2 := natEnc_length_two_mul_le n
    dsimp only [W, L]; omega
  have hDL : (natEnc D).length ≤ 2 * L := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T n)
    have h2 := natEnc_length_mul_le T (Nat.log 2 n + 1)
    have h3 : Nat.log 2 n ≤ (natEnc n).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 n + 1)).length ≤ L := le_trans (natEnc_length_le_self _) (by dsimp only [L]; omega)
    dsimp only [D, L] at h1 ⊢; omega
  have hM₀L : (natEnc M₀).length ≤ 2 * W := by
    dsimp only [M₀, countingPrimeBase]
    rcases max_choice (2 * (D + 1)) (Nat.sqrt (8 * n * L) + 2) with h | h <;> rw [h]
    · have h1 := natEnc_length_two_mul_le (D + 1)
      have h2 := natEnc_length_succ_le D
      dsimp only [W]; omega
    · have h1 := natEnc_length_add_le (Nat.sqrt (8 * n * L)) 2
      have h2 : (natEnc (Nat.sqrt (8 * n * L))).length ≤ (natEnc (8 * n * L)).length :=
        natEnc_length_mono (Nat.sqrt_le_self _)
      have h3 := natEnc_length_mul_le (8 * n) L
      have h4 := natEnc_length_mul_le 8 n
      have h8 : (natEnc 8).length ≤ 4 := by decide
      have h2l : (natEnc 2).length ≤ 2 := by decide
      have hLL' : (natEnc L).length ≤ L := natEnc_length_le_self L
      dsimp only [W, L] at h1 h2 h3 hLL' ⊢; omega
  have hCtLen : ctilde.length = D + 1 := approxSiftedCountsList_length L T n primes
  have hCtZ : ∀ z ∈ ctilde, (natEnc z.natAbs).length + 4 ≤ 6 * W := fun z hz => by
    have h1 : (natEnc z.natAbs).length ≤ (natEnc (8 * M₀ ^ 2)).length :=
      natEnc_length_mono (approxSiftedCountsList_entry_natAbs_le (primes := primes) hn le_rfl z hz)
    have h2 := natEnc_length_mul_le 8 (M₀ ^ 2)
    have h3 : M₀ ^ 2 = M₀ * M₀ := sq M₀
    have h4 := natEnc_length_mul_le M₀ M₀
    have h8 : (natEnc 8).length ≤ 4 := by decide
    rw [h3] at h1 h2; omega
  have hMaxKey : (natEnc (ctilde.length * (J + 1))).length + 1 ≤ 6 * W := by
    rw [hCtLen]
    have h1 := natEnc_length_mul_le (D + 1) (J + 1)
    have h2 := natEnc_length_succ_le D
    have h3 := natEnc_length_succ_le J
    dsimp only [W, L]; omega
  have hPrL : (listBitEnc natEnc primes).length ≤ 3 * ZW := by
    have h1 := listBitEnc_primesUpTo_length_le z₀
    have h2 : (z₀ + 1) * (2 * (natEnc z₀).length + 2) ≤ (z₀ + 1) * (3 * W) := Nat.mul_le_mul_left _ (by dsimp only [W, L]; omega)
    have h3 : (z₀ + 1) * (3 * W) = 3 * ZW := by dsimp only [ZW]; ring
    linarith only [h1, h2, h3]
  have hDW_Sex : (D + 1) * W ≤ S_ex := by dsimp only [S_ex]; exact Nat.mul_le_mul_right W (by dsimp only [N_ex]; exact Nat.le_succ_of_le (Nat.le_add_right _ _))
  have hJW_Sex : (J + 1) * W ≤ S_ex := by dsimp only [S_ex]; exact Nat.mul_le_mul_right W (by dsimp only [N_ex]; omega)
  have hCtL : (listBitEnc intBitEnc ctilde).length ≤ 14 * S_ex := by
    have h1 := listBitEnc_length_le_mul intBitEnc (W := 6 * W) (fun z hz => by
      rw [intBitEnc_length]; have := hCtZ z hz; omega)
    rw [hCtLen] at h1
    have h2 : (D + 1) * (2 * (6 * W) + 2) ≤ (D + 1) * (14 * W) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (D + 1) * (14 * W) = 14 * ((D + 1) * W) := by ring
    linarith only [h1, h2, h3, hDW_Sex]
  have hCodesL : (listBitEnc natEnc codes).length ≤ 14 * S_ex := by
    have hEq := extractCtilde_eq (L := L) (T := T) (n := n) (W₂ := W₂) (ctilde := ctilde) (by rw [hCtLen])
    have hLen : codes.length = J := by dsimp only [codes, J]; rw [hEq, List.length_map, List.length_range]
    have hBd : ∀ c ∈ codes, (natEnc c).length ≤ 6 * W := fun c hc => by
      dsimp only [codes, J] at hc; rw [hEq] at hc
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
      set v := logApprox L T ((i + 1) * W₂ - 1)
      have hzW : (natEnc (ctilde.getD v 0).natAbs).length + 4 ≤ 6 * W := by
        by_cases hv : v < ctilde.length
        · rw [List.getD_eq_getElem _ _ hv]; exact hCtZ _ (List.getElem_mem hv)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hv)]; simp [natEnc_length_zero]; omega
      unfold encodeIntPos
      have := natEnc_length_two_mul_le (ctilde.getD v 0).natAbs
      have := natEnc_length_add_le (2 * (ctilde.getD v 0).natAbs) (if ctilde.getD v 0 < 0 then 1 else 0)
      have := natEnc_length_succ_le (2 * (ctilde.getD v 0).natAbs + (if ctilde.getD v 0 < 0 then 1 else 0))
      have : (natEnc (if ctilde.getD v 0 < 0 then 1 else 0)).length ≤ 1 := by
        split_ifs <;> simp [natEnc_length_zero, natEnc_length_one]
      omega
    have h1 := listBitEnc_length_le_mul natEnc hBd
    rw [hLen] at h1
    have h2 : J * (2 * (6 * W) + 2) ≤ (J + 1) * (14 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (J + 1) * (14 * W) = 14 * ((J + 1) * W) := by ring
    linarith only [h1, h2, h3, hJW_Sex]
  set T_pr := (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1)
  set T_poly :=
    (D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
    (z₀ + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
    K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) +
    Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + 3 * K)
  set T_ex1 := (J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
  set T_ex2 := N_ex * (Nat.log 2 N_ex + 2) * W
  set S_pr := Wbig ^ 27 + mulSpace M (2 * Wbig)
  set S_mul := mulSpace M (2 * N * B)
  set S_log := mulSpace M (10 * Wbig + 60) + Wbig ^ 2
  set S_lin := N * B + K * Wbig
  have hApproxC :
      (tmApproxSiftedCounts M).timeOf ((L, (T, n)), primes) ≤ 10 ^ 44 * T_pr + 10 ^ 37 * T_poly ∧
      (tmApproxSiftedCounts M).spaceOf ((L, (T, n)), primes) ≤
        3 * 10 ^ 40 * S_pr + 2 * 10 ^ 4 * S_mul + 10 ^ 13 * S_log + 2 * 10 ^ 13 * S_lin := by
    have hWa_eq : max L (max (natEnc T).length (max (natEnc n).length (maxNatEncLen primes))) + 10 = W := by
      dsimp only [W, L]; omega
    have hApprox0 := tmApproxSiftedCounts_cost M ((L, (T, n)), primes) hn le_rfl hT1 hPr2
    have hA1 := hApprox0.1; have hA2 := hApprox0.2
    dsimp only at hA1 hA2
    rw [hWa_eq] at hA1 hA2
    have hK_le : D + 1 + primes.length * W ≤ K := by
      have := Nat.mul_le_mul_right W (show primes.length ≤ z₀ + 1 by omega)
      dsimp only [K]; omega
    have hLogK : Nat.log 2 (D + 1 + primes.length * W + 1) ≤ Nat.log 2 (K + 1) :=
      Nat.log_mono_right (by omega)
    have hTerm2 : (primes.length + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) ≤
        (z₀ + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hTerm3 : (D + 1 + primes.length * W) *
          (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (D + 1 + primes.length * W + 1) + 2)) ≤
        K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) :=
      Nat.mul_le_mul hK_le (Nat.add_le_add_left (Nat.mul_le_mul_left Wbig (by omega)) _)
    have hPolyL : (polyEnc primes).length ≤ 3 * K := le_trans hPrL (by dsimp only [ZW, K]; omega)
    have hTerm4 : Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) ≤
        Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + 3 * K) :=
      Nat.mul_le_mul_left _ (by omega)
    have hKW_le : (D + 1 + primes.length * W) * Wbig ≤ K * Wbig := Nat.mul_le_mul_right Wbig hK_le
    have hWbig1 : 1 ≤ Wbig := by dsimp only [Wbig]; omega
    have hK_Slin : K ≤ S_lin := le_trans (Nat.le_mul_of_pos_right K hWbig1) (by dsimp only [S_lin]; omega)
    have h5000 : 5000 * (polyEnc primes).length ≤ 10 ^ 13 * S_lin := by omega
    have hTsum :
        (D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
        (primes.length + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
        (D + 1 + primes.length * W) * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (D + 1 + primes.length * W + 1) + 2)) +
        Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) ≤ T_poly := by
      dsimp only [T_poly]; linarith only [hTerm2, hTerm3, hTerm4]
    have hrPr : 10 ^ 44 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) = 10 ^ 44 * T_pr := by
      dsimp only [T_pr]; ring
    have hSlin_le : N * B + (D + 1 + primes.length * W) * Wbig ≤ S_lin := by dsimp only [S_lin]; omega
    have hA1' : (tmApproxSiftedCounts M).timeOf ((L, (T, n)), primes) ≤
        10 ^ 44 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) +
        10 ^ 37 *
          ((D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
           (primes.length + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
           (D + 1 + primes.length * W) * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (D + 1 + primes.length * W + 1) + 2)) +
           Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length)) := hA1
    have hA2' : (tmApproxSiftedCounts M).spaceOf ((L, (T, n)), primes) ≤
        3 * 10 ^ 40 * S_pr + 2 * 10 ^ 4 * S_mul + 10 ^ 13 * S_log +
        10 ^ 13 * (N * B + (D + 1 + primes.length * W) * Wbig) + 5000 * (polyEnc primes).length := hA2
    exact ⟨by linarith only [hA1', hrPr, hTsum],
           by linarith only [hA2', hSlin_le, h5000]⟩
  have hExtC : (tmExtractCtilde M).timeOf (((L, T), (W₂, J)), ctilde) ≤ 10 ^ 34 * T_ex1 + 12 * 10 ^ 10 * T_ex2 ∧
      (tmExtractCtilde M).spaceOf (((L, T), (W₂, J)), ctilde) ≤ 3 * 10 ^ 12 * S_log + 6 * 10 ^ 6 * S_ex := by
    have hExt0 := tmExtractCtilde_cost M (((L, T), (W₂, J)), ctilde) (W := W) (Wv := 6 * W)
      (by omega) (by omega) (by dsimp only [W]; omega) (by dsimp only [W, L]; omega)
      (by dsimp only [W, L]; omega) (by dsimp only [W, L]; omega) hJWL hMaxKey hCtZ
    have hE1 := hExt0.1; have hE2 := hExt0.2
    dsimp only at hE1 hE2
    rw [hCtLen] at hE1 hE2
    have hE1' : (tmExtractCtilde M).timeOf (((L, T), (W₂, J)), ctilde) ≤
        10 ^ 34 * (J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
        2 * 10 ^ 10 * N_ex * (Nat.log 2 N_ex + 2) * (6 * W) := hE1
    have hE2' : (tmExtractCtilde M).spaceOf (((L, T), (W₂, J)), ctilde) ≤
        10 ^ 5 * mulSpace M (10 * W + 60) + 2 * 10 ^ 12 * W ^ 2 + 10 ^ 6 * N_ex * (6 * W) := hE2
    have hMs : mulSpace M (10 * W + 60) ≤ mulSpace M (10 * Wbig + 60) :=
      mulSpace_mono M (show 10 * W + 60 ≤ 10 * Wbig + 60 by dsimp only [Wbig]; omega)
    have hWsq : W ^ 2 ≤ Wbig ^ 2 := Nat.pow_le_pow_left (show W ≤ Wbig by dsimp only [Wbig]; omega) 2
    have hr1 : 2 * 10 ^ 10 * N_ex * (Nat.log 2 N_ex + 2) * (6 * W) = 12 * 10 ^ 10 * T_ex2 := by dsimp only [T_ex2]; ring
    have hr2 : 10 ^ 6 * N_ex * (6 * W) = 6 * 10 ^ 6 * S_ex := by dsimp only [S_ex]; ring
    have hr3 : 10 ^ 34 * (J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 34 * T_ex1 := by dsimp only [T_ex1]; ring
    exact ⟨by linarith only [hE1', hr1, hr3],
           by dsimp only [S_log] at *; linarith only [hE2', hr2, hMs, hWsq, Nat.zero_le (mulSpace M (10 * Wbig + 60)), Nat.zero_le (Wbig ^ 2)]⟩
  have hW_ZW : W ≤ ZW := Nat.le_mul_of_pos_left W (Nat.succ_pos z₀)
  have hZW_Slin : ZW ≤ S_lin := by
    have h1 : ZW ≤ K := by dsimp only [ZW, K]; omega
    have h2 : 1 ≤ Wbig := by dsimp only [Wbig]; omega
    exact le_trans (le_trans h1 (Nat.le_mul_of_pos_right K h2)) (by dsimp only [S_lin]; omega)
  have hZW_Tpoly : ZW ≤ T_poly := by
    have h1 : (z₀ + 1) * W ≤ (z₀ + 1) * Wbig ^ 2 := Nat.mul_le_mul_left _ (by dsimp only [Wbig]; nlinarith only [hW12])
    have h2 : 1 ≤ mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2 := by dsimp only [Wbig]; nlinarith only [hW12]
    have h3 : (z₀ + 1) * Wbig ^ 2 ≤ (z₀ + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) :=
      Nat.le_mul_of_pos_right _ h2
    dsimp only [T_poly, ZW]; omega
  have hSex_Tex2 : S_ex ≤ T_ex2 := by
    have h1 : N_ex * 1 * W ≤ N_ex * (Nat.log 2 N_ex + 2) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left N_ex (by omega))
    have h2 : N_ex * 1 * W = S_ex := by dsimp only [S_ex]; ring
    dsimp only [T_ex2]; linarith only [h1, h2]
  have hWire := tmBatchCodes_wiring M (batchParamsFn (n, (W₂, T))) (W := W) (ZW := ZW) (S_ex := S_ex)
    (by omega) hW_ZW hLL (le_trans hTL hNW) hNW (le_trans hW2L hNW) (le_trans hΔL hNW) (le_trans hJL hNW)
    hPrL hCtL hCodesL hApproxC hExtC
  have hrT : 11 * 10 ^ 44 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) = 11 * 10 ^ 44 * T_pr := by dsimp only [T_pr]; ring
  have hrT1 : 5 * 10 ^ 34 * (J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 5 * 10 ^ 34 * T_ex1 := by dsimp only [T_ex1]; ring
  have hrT2 : 10 ^ 12 * N_ex * (Nat.log 2 N_ex + 2) * W = 10 ^ 12 * T_ex2 := by dsimp only [T_ex2]; ring
  have hrS : 10 ^ 7 * N_ex * W = 10 ^ 7 * S_ex := by dsimp only [S_ex]; ring
  rw [hrT, hrT1, hrT2, hrS]
  exact ⟨by linarith only [hWire.1, hZW_Tpoly, hSex_Tex2, Nat.zero_le T_pr, Nat.zero_le T_poly, Nat.zero_le T_ex1, Nat.zero_le T_ex2],
         by linarith only [hWire.2, hZW_Slin, Nat.zero_le S_pr, Nat.zero_le S_mul, Nat.zero_le S_log, Nat.zero_le S_lin, Nat.zero_le S_ex]⟩

attribute [irreducible] tmBatchCodes

private noncomputable def tmBatchCorrs (M : MulSpec) :
    TM2Spec batchParamsEnc (listBitEnc nat2Enc)
      (fun par =>
        let L := par.1.1; let T := par.1.2.1; let n := par.1.2.2
        let W₂ := par.2.1.1; let Δ₀ := par.2.1.2.1; let primes := par.2.2
        localCorrectionStream L T n W₂ Δ₀ primes) :=
  let mP1 := TM2Spec.fst nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
  let mP2 := TM2Spec.snd nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
  let mR1 := TM2Spec.comp mP2 (TM2Spec.fst nat3Enc (listBitEnc natEnc))
  let mPr := TM2Spec.comp mP2 (TM2Spec.snd nat3Enc (listBitEnc natEnc))
  let mW₂ := TM2Spec.comp mR1 tm3_1
  let mΔ₀ := TM2Spec.comp mR1 tm3_2
  let mRaw := TM2Spec.comp (TM2Spec.pair mP1 (TM2Spec.pair (TM2Spec.pair mW₂ mΔ₀) mPr)) (tmLocalCorrection M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBatchCorrs_wiring (M : MulSpec) (par : BatchParams) {W ZW JW T_l S_l : ℕ}
    (hW : 10 ≤ W) (hW_ZW : W ≤ ZW)
    (hL : (natEnc par.1.1).length ≤ W) (hT : (natEnc par.1.2.1).length ≤ W)
    (hn : (natEnc par.1.2.2).length ≤ W) (hW2 : (natEnc par.2.1.1).length ≤ W)
    (hΔ : (natEnc par.2.1.2.1).length ≤ W) (hJ : (natEnc par.2.1.2.2).length ≤ W)
    (hPrL : (listBitEnc natEnc par.2.2).length ≤ 3 * ZW)
    (hCorrsL : (listBitEnc nat2Enc (localCorrectionStream par.1.1 par.1.2.1 par.1.2.2
      par.2.1.1 par.2.1.2.1 par.2.2)).length ≤ 24 * JW)
    (hLocC : (tmLocalCorrection M).timeOf (par.1, ((par.2.1.1, par.2.1.2.1), par.2.2)) ≤ T_l ∧
      (tmLocalCorrection M).spaceOf (par.1, ((par.2.1.1, par.2.1.2.1), par.2.2)) ≤ S_l) :
    (tmBatchCorrs M).timeOf par ≤ 2 * T_l + 10 ^ 6 * ZW + 1000 * JW ∧
    (tmBatchCorrs M).spaceOf par ≤ S_l + 2 * 10 ^ 4 * ZW + 200 * JW := by
  rcases par with ⟨⟨L, ⟨T, n⟩⟩, ⟨⟨W₂, ⟨Δ₀, J⟩⟩, primes⟩⟩
  dsimp only at hL hT hn hW2 hΔ hJ hPrL hCorrsL hLocC ⊢
  have hP1L : (nat3Enc (L, (T, n))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hR1L : (nat3Enc (W₂, (Δ₀, J))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hP2L : (pairBitEnc nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes)).length ≤ 18 * ZW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
      ((L, (T, n)), ((W₂, (Δ₀, J)), primes))).length ≤ 34 * ZW := by
    rw [pairBitEnc_length]; dsimp only; omega
  let par : BatchParams := ((L, (T, n)), ((W₂, (Δ₀, J)), primes))
  have hP1 := fst_cost nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc)) par (l := 30 * ZW) (by dsimp only [par]; omega)
  have hP2 := snd_cost nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc)) par (l := 30 * ZW) (by dsimp only [par]; omega)
  have hR1 := comp_cost _ (TM2Spec.fst nat3Enc (listBitEnc natEnc)) par hP2
    (fst_cost nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes) (l := 12 * ZW) (by dsimp only; omega)) (l := 65 * ZW)
    (by dsimp only [Function.comp_apply, par]; omega) (t := 4000 * ZW) (by omega) (s := 700 * ZW) (by omega) (by omega)
  have hPr := comp_cost _ (TM2Spec.snd nat3Enc (listBitEnc natEnc)) par hP2
    (snd_cost nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes) (l := 12 * ZW) (by dsimp only; omega)) (l := 60 * ZW)
    (by dsimp only [Function.comp_apply, par]; omega) (t := 4000 * ZW) (by omega) (s := 700 * ZW) (by omega) (by omega)
  have hW2' := comp_cost _ tm3_1 par hR1 (tm3_1_cost (W₂, (Δ₀, J)) (W := 4 * W) (by dsimp only; omega)) (l := 45 * ZW)
    (by dsimp only [Function.comp_apply, par]; omega) (t := 12 * 10 ^ 3 * ZW) (by omega) (s := 1200 * ZW) (by omega) (by omega)
  have hΔ' := comp_cost _ tm3_2 par hR1 (tm3_2_cost (W₂, (Δ₀, J)) (W := 4 * W) (by dsimp only; omega)) (l := 45 * ZW)
    (by dsimp only [Function.comp_apply, par]; omega) (t := 15 * 10 ^ 3 * ZW) (by omega) (s := 1400 * ZW) (by omega) (by omega)
  have hWΔ := pair_cost _ _ par hW2' hΔ' (l := 40 * ZW) (by dsimp only [Function.comp_apply, par]; omega)
    (t := 6 * 10 ^ 4 * ZW) (by omega) (s := 3000 * ZW) (by omega) (by omega)
  have hWΔPr := pair_cost _ _ par hWΔ hPr (l := 45 * ZW)
    (by dsimp only [Function.comp_apply, par]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 15 * 10 ^ 4 * ZW) (by omega) (s := 5000 * ZW) (by omega) (by omega)
  have hWΔPrL : (pairBitEnc nat2Enc (listBitEnc natEnc) ((W₂, Δ₀), primes)).length ≤ 14 * ZW := by
    rw [pairBitEnc_length, nat2Enc_length]; dsimp only; omega
  have hArg := pair_cost _ _ par hP1 hWΔPr (l := 60 * ZW)
    (by dsimp only [Function.comp_apply, par]; dsimp only [nat2Enc] at hWΔPrL; omega)
    (t := 35 * 10 ^ 4 * ZW) (by omega) (s := 8000 * ZW) (by omega) (by omega)
  dsimp only [tmBatchCorrs, TM2Spec.weaken]
  exact comp_cost _ (tmLocalCorrection M) par hArg hLocC (l := 70 * ZW + 30 * JW)
    (by dsimp only [Function.comp_apply, par]; rw [pairBitEnc_length nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))]; dsimp only; omega)
    (t := 2 * T_l + 10 ^ 6 * ZW + 1000 * JW) (by omega)
    (s := S_l + 2 * 10 ^ 4 * ZW + 200 * JW) (by omega) (by omega)

private lemma tmBatchCorrs_cost (M : MulSpec) (n W₂ T : ℕ)
    (hn : 1 ≤ n) (hW2n : W₂ ≤ n) (hTn : T ≤ n)
    (h2Δ : 2 * disagreementRadius n ((natEnc n).length + 1) T + 1 < W₂) :
    let L := (natEnc n).length + 1
    let z₀ := Nat.sqrt n
    let Δ₀ := disagreementRadius n L T
    let J := n / W₂
    let W := L + 10
    let span := 2 * Δ₀ + 1
    let Sq := Nat.sqrt (2 * n) + 1
    let D_E := 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
    (tmBatchCorrs M).timeOf (batchParamsFn (n, (W₂, T))) ≤
      3 * 10 ^ 35 * ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 *
        (mulTimeBound M (200 * W + 400) + W ^ 2) +
      5 * 10 ^ 15 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W ∧
    (tmBatchCorrs M).spaceOf (batchParamsFn (n, (W₂, T))) ≤
      4 * 10 ^ 6 * mulSpace M (200 * W + 400) + 4 * 10 ^ 12 * W ^ 2 +
      2 * 10 ^ 6 * (z₀ + span + D_E + J + 1) * W := by
  dsimp only
  set L := (natEnc n).length + 1
  set z₀ := Nat.sqrt n
  set Δ₀ := disagreementRadius n L T
  set J := n / W₂
  set primes := primesUpTo z₀
  set W := L + 10
  set span := 2 * Δ₀ + 1
  set Sq := Nat.sqrt (2 * n) + 1
  set D_E := 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
  set ZW := (z₀ + 1) * W
  set JW := (J + 1) * W
  set corrs := localCorrectionStream L T n W₂ Δ₀ primes
  have hW12 : 12 ≤ W := by
    have : 1 ≤ (natEnc n).length := by
      have := natEnc_length_mono hn; rw [natEnc_length_one] at this; exact this
    dsimp only [W, L]; omega
  have hPrLen : primes.length ≤ z₀ := primesUpTo_length_le z₀
  have hz₀_le_n : z₀ ≤ n := Nat.sqrt_le_self n
  have h2Δ' : 2 * Δ₀ + 1 < W₂ := h2Δ
  have hΔ_le_n : Δ₀ ≤ n := by omega
  have hJ_le_n : J ≤ n := Nat.div_le_self n W₂
  have hnd : primes.Nodup := primesUpTo_nodup z₀
  have hpr_iff : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ z₀ := fun p => by rw [mem_primesUpTo]; exact and_comm
  have hNW : (natEnc n).length ≤ W := by dsimp only [W, L]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTL : (natEnc T).length ≤ (natEnc n).length := natEnc_length_mono hTn
  have hW2L : (natEnc W₂).length ≤ (natEnc n).length := natEnc_length_mono hW2n
  have hΔL : (natEnc Δ₀).length ≤ (natEnc n).length := natEnc_length_mono hΔ_le_n
  have hJL : (natEnc J).length ≤ (natEnc n).length := natEnc_length_mono hJ_le_n
  have hz₀L : (natEnc z₀).length ≤ (natEnc n).length := natEnc_length_mono hz₀_le_n
  have hPrL : (listBitEnc natEnc primes).length ≤ 3 * ZW := by
    have h1 := listBitEnc_primesUpTo_length_le z₀
    have h2 : (z₀ + 1) * (2 * (natEnc z₀).length + 2) ≤ (z₀ + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (z₀ + 1) * (3 * W) = 3 * ZW := by dsimp only [ZW]; ring
    linarith only [h1, h2, h3]
  have hCorrsLen : corrs.length = J := (localCorrectionStream_spec (L := L) (T := T) (n := n) (W₂ := W₂) (z₀ := z₀) (Δ₀ := Δ₀) h2Δ' hnd hpr_iff).1
  have hCorrsBd : ∀ r ∈ corrs, (natEnc r.1).length ≤ 3 * W ∧ (natEnc r.2).length ≤ 3 * W := fun r hr => by
    have hsum := localCorrectionStream_entry_le (L := L) (T := T) (n := n) (W₂ := W₂) (z₀ := z₀) (Δ₀ := Δ₀) h2Δ' hnd hpr_iff r hr
    have hprod : (2 * Δ₀ + 1) * (2 * n) ≤ n * (2 * n) := Nat.mul_le_mul_right _ (by omega)
    have hlen : (natEnc (n * (2 * n))).length ≤ 3 * W := by
      have h1 := natEnc_length_mul_le n (2 * n)
      have h2 := natEnc_length_two_mul_le n
      omega
    exact ⟨le_trans (natEnc_length_mono (by omega)) hlen, le_trans (natEnc_length_mono (by omega)) hlen⟩
  have hCorrsL : (listBitEnc nat2Enc corrs).length ≤ 24 * JW := by
    have h1 := listBitEnc_length_le_mul nat2Enc (W := 10 * W) (fun r hr => by
      rcases hCorrsBd r hr with ⟨ha, hb⟩; rw [nat2Enc_length]; omega)
    rw [hCorrsLen] at h1
    have h2 : J * (2 * (10 * W) + 2) ≤ (J + 1) * (24 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (J + 1) * (24 * W) = 24 * JW := by dsimp only [JW]; ring
    linarith only [h1, h2, h3]
  set T_loc1 := ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2)
  set T_loc2 := (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W
  set MS_loc := mulSpace M (200 * W + 400)
  set S_all := (z₀ + span + D_E + J + 1) * W
  have hW_ZW : W ≤ ZW := Nat.le_mul_of_pos_left W (Nat.succ_pos z₀)
  have hZW_Sall : ZW ≤ S_all := Nat.mul_le_mul_right W (by omega)
  have hJW_Sall : JW ≤ S_all := Nat.mul_le_mul_right W (by omega)
  have hSall_T1 : ZW + JW ≤ T_loc1 := by
    have h1 : (z₀ + 1) + (J + 1) ≤ 2 * ((z₀ + 1) * (span + 1) + D_E + J + 1) := by
      have : z₀ + 1 ≤ (z₀ + 1) * (span + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 : 2 * W ≤ W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2) := by
      have ha : 2 * W ≤ W ^ 2 := by nlinarith only [hW12]
      have hb : 1 ≤ mulTimeBound M (200 * W + 400) + W ^ 2 := by nlinarith only [hW12]
      exact le_trans ha (Nat.le_mul_of_pos_right _ hb)
    have h3 : ((z₀ + 1) + (J + 1)) * W ≤ ((z₀ + 1) * (span + 1) + D_E + J + 1) * (W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2)) := by
      have hb : ((z₀ + 1) + (J + 1)) * W ≤ (2 * ((z₀ + 1) * (span + 1) + D_E + J + 1)) * W :=
        Nat.mul_le_mul_right W h1
      have hc : (2 * ((z₀ + 1) * (span + 1) + D_E + J + 1)) * W =
          ((z₀ + 1) * (span + 1) + D_E + J + 1) * (2 * W) := by ring
      have hd := Nat.mul_le_mul_left ((z₀ + 1) * (span + 1) + D_E + J + 1) h2
      linarith only [hb, hc, hd]
    have hr1 : ((z₀ + 1) + (J + 1)) * W = ZW + JW := by dsimp only [ZW, JW]; ring
    have hr2 : ((z₀ + 1) * (span + 1) + D_E + J + 1) * (W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2)) = T_loc1 := by
      dsimp only [T_loc1]; ring
    linarith only [h3, hr1, hr2]
  have hLocC :
      (tmLocalCorrection M).timeOf ((L, (T, n)), ((W₂, Δ₀), primes)) ≤ 10 ^ 35 * T_loc1 + 2 * 10 ^ 15 * T_loc2 ∧
      (tmLocalCorrection M).spaceOf ((L, (T, n)), ((W₂, Δ₀), primes)) ≤
        3 * 10 ^ 6 * MS_loc + 3 * 10 ^ 12 * W ^ 2 + 5 * 10 ^ 5 * S_all := by
    have hLoc0 := tmLocalCorrection_cost M ((L, (T, n)), ((W₂, Δ₀), primes)) (z₀ := z₀) (W := W)
      (by omega) h2Δ' hΔ_le_n hz₀_le_n hnd hpr_iff (by dsimp only [W]; omega)
      (by dsimp only [W, L]; omega) (by dsimp only [W, L]; omega) (by dsimp only [W, L]; omega)
    have hLoc1 : (tmLocalCorrection M).timeOf ((L, (T, n)), ((W₂, Δ₀), primes)) ≤
        10 ^ 35 * ((primes.length + 1) * (span + 1) + D_E + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2) +
        2 * 10 ^ 15 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W := hLoc0.1
    have hLoc2 : (tmLocalCorrection M).spaceOf ((L, (T, n)), ((W₂, Δ₀), primes)) ≤
        3 * 10 ^ 6 * MS_loc + 3 * 10 ^ 12 * W ^ 2 + 5 * 10 ^ 5 * (primes.length + span + D_E + 1) * W := hLoc0.2
    have h1 : (primes.length + 1) * (span + 1) ≤ (z₀ + 1) * (span + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : ((primes.length + 1) * (span + 1) + D_E + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2) ≤ T_loc1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h3 : (primes.length + span + D_E + 1) * W ≤ S_all := Nat.mul_le_mul_right W (by omega)
    have hr1 : 10 ^ 35 * ((primes.length + 1) * (span + 1) + D_E + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2) =
        10 ^ 35 * (((primes.length + 1) * (span + 1) + D_E + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2)) := by ring
    have hr2 : 2 * 10 ^ 15 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W = 2 * 10 ^ 15 * T_loc2 := by dsimp only [T_loc2]; ring
    have hr3 : 5 * 10 ^ 5 * (primes.length + span + D_E + 1) * W = 5 * 10 ^ 5 * ((primes.length + span + D_E + 1) * W) := by ring
    exact ⟨by linarith only [hLoc1, hr1, hr2, h2], by linarith only [hLoc2, hr3, h3]⟩
  have hWire := tmBatchCorrs_wiring M (batchParamsFn (n, (W₂, T))) (W := W) (ZW := ZW) (JW := JW)
    (by omega) hW_ZW hLL (le_trans hTL hNW) hNW (le_trans hW2L hNW) (le_trans hΔL hNW) (le_trans hJL hNW)
    hPrL hCorrsL hLocC
  have hr1 : 3 * 10 ^ 35 * ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2) = 3 * 10 ^ 35 * T_loc1 := by
    dsimp only [T_loc1]; ring
  have hr2 : 5 * 10 ^ 15 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W = 5 * 10 ^ 15 * T_loc2 := by
    dsimp only [T_loc2]; ring
  have hr3 : 2 * 10 ^ 6 * (z₀ + span + D_E + J + 1) * W = 2 * 10 ^ 6 * S_all := by
    dsimp only [S_all]; ring
  rw [hr1, hr2, hr3]
  exact ⟨by linarith only [hWire.1, hSall_T1, Nat.zero_le T_loc1, Nat.zero_le T_loc2, Nat.zero_le ZW, Nat.zero_le JW],
         by linarith only [hWire.2, hZW_Sall, hJW_Sall, Nat.zero_le MS_loc, Nat.zero_le (W ^ 2), Nat.zero_le S_all]⟩

attribute [irreducible] tmBatchCorrs

private noncomputable def tmBatchPis (M : MulSpec) :
    TM2Spec batchParamsEnc (listBitEnc natEnc)
      (fun par => extractPiSmall par.2.1.1 par.2.1.2.2 par.2.2) :=
  let mP2 := TM2Spec.snd nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
  let mR1 := TM2Spec.comp mP2 (TM2Spec.fst nat3Enc (listBitEnc natEnc))
  let mPr := TM2Spec.comp mP2 (TM2Spec.snd nat3Enc (listBitEnc natEnc))
  let mW₂ := TM2Spec.comp mR1 tm3_1
  let mJ := TM2Spec.comp mR1 tm3_3
  let mRaw := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mW₂ mJ) mPr) (tmExtractPiSmall M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBatchPis_wiring (M : MulSpec) (par : BatchParams) {W ZW JW T_p S_p : ℕ}
    (hW : 10 ≤ W) (hW_ZW : W ≤ ZW)
    (hL : (natEnc par.1.1).length ≤ W) (hT : (natEnc par.1.2.1).length ≤ W)
    (hn : (natEnc par.1.2.2).length ≤ W) (hW2 : (natEnc par.2.1.1).length ≤ W)
    (hΔ : (natEnc par.2.1.2.1).length ≤ W) (hJ : (natEnc par.2.1.2.2).length ≤ W)
    (hPrL : (listBitEnc natEnc par.2.2).length ≤ 3 * ZW)
    (hPisL : (listBitEnc natEnc (extractPiSmall par.2.1.1 par.2.1.2.2 par.2.2)).length ≤ 3 * JW)
    (hExtC : (tmExtractPiSmall M).timeOf ((par.2.1.1, par.2.1.2.2), par.2.2) ≤ T_p ∧
      (tmExtractPiSmall M).spaceOf ((par.2.1.1, par.2.1.2.2), par.2.2) ≤ S_p) :
    (tmBatchPis M).timeOf par ≤ 2 * T_p + 10 ^ 6 * ZW + 500 * JW ∧
    (tmBatchPis M).spaceOf par ≤ S_p + 10 ^ 4 * ZW + 100 * JW := by
  rcases par with ⟨⟨L, ⟨T, n⟩⟩, ⟨⟨W₂, ⟨Δ₀, J⟩⟩, primes⟩⟩
  dsimp only at hL hT hn hW2 hΔ hJ hPrL hPisL hExtC ⊢
  have hP1L : (nat3Enc (L, (T, n))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hR1L : (nat3Enc (W₂, (Δ₀, J))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hP2L : (pairBitEnc nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes)).length ≤ 18 * ZW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc))
      ((L, (T, n)), ((W₂, (Δ₀, J)), primes))).length ≤ 34 * ZW := by
    rw [pairBitEnc_length]; dsimp only; omega
  let par : BatchParams := ((L, (T, n)), ((W₂, (Δ₀, J)), primes))
  have hP2 := snd_cost nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc)) par (l := 30 * ZW) (by dsimp only [par]; omega)
  have hR1 := comp_cost _ (TM2Spec.fst nat3Enc (listBitEnc natEnc)) par hP2
    (fst_cost nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes) (l := 12 * ZW) (by dsimp only; omega)) (l := 65 * ZW)
    (by dsimp only [Function.comp_apply, par]; omega) (t := 4000 * ZW) (by omega) (s := 700 * ZW) (by omega) (by omega)
  have hPr := comp_cost _ (TM2Spec.snd nat3Enc (listBitEnc natEnc)) par hP2
    (snd_cost nat3Enc (listBitEnc natEnc) ((W₂, (Δ₀, J)), primes) (l := 12 * ZW) (by dsimp only; omega)) (l := 60 * ZW)
    (by dsimp only [Function.comp_apply, par]; omega) (t := 4000 * ZW) (by omega) (s := 700 * ZW) (by omega) (by omega)
  have hW2' := comp_cost _ tm3_1 par hR1 (tm3_1_cost (W₂, (Δ₀, J)) (W := 4 * W) (by dsimp only; omega)) (l := 45 * ZW)
    (by dsimp only [Function.comp_apply, par]; omega) (t := 12 * 10 ^ 3 * ZW) (by omega) (s := 1200 * ZW) (by omega) (by omega)
  have hJ' := comp_cost _ tm3_3 par hR1 (tm3_3_cost (W₂, (Δ₀, J)) (W := 4 * W) (by dsimp only; omega)) (l := 45 * ZW)
    (by dsimp only [Function.comp_apply, par]; omega) (t := 15 * 10 ^ 3 * ZW) (by omega) (s := 1400 * ZW) (by omega) (by omega)
  have hWJ := pair_cost _ _ par hW2' hJ' (l := 40 * ZW) (by dsimp only [Function.comp_apply, par]; omega)
    (t := 6 * 10 ^ 4 * ZW) (by omega) (s := 3000 * ZW) (by omega) (by omega)
  have hArg := pair_cost _ _ par hWJ hPr (l := 45 * ZW)
    (by dsimp only [Function.comp_apply, par]; rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 15 * 10 ^ 4 * ZW) (by omega) (s := 5000 * ZW) (by omega) (by omega)
  dsimp only [tmBatchPis, TM2Spec.weaken]
  exact comp_cost _ (tmExtractPiSmall M) par hArg hExtC (l := 50 * ZW + 5 * JW)
    (by dsimp only [Function.comp_apply, par]
        rw [pairBitEnc_length nat2Enc (listBitEnc natEnc), nat2Enc_length]; dsimp only; omega)
    (t := 2 * T_p + 10 ^ 6 * ZW + 500 * JW) (by omega)
    (s := S_p + 10 ^ 4 * ZW + 100 * JW) (by omega) (by omega)

private lemma tmBatchPis_cost (M : MulSpec) (n W₂ T : ℕ)
    (hn : 1 ≤ n) (hW2n : W₂ ≤ n) (hTn : T ≤ n)
    (h2Δ : 2 * disagreementRadius n ((natEnc n).length + 1) T + 1 < W₂) :
    let L := (natEnc n).length + 1
    let z₀ := Nat.sqrt n
    let J := n / W₂
    let W := L + 10
    let N_pi := z₀ + J + 1
    (tmBatchPis M).timeOf (batchParamsFn (n, (W₂, T))) ≤
      10 ^ 13 * N_pi * (mulTimeBound M (2 * W) + (Nat.log 2 N_pi + 2) * W) ∧
    (tmBatchPis M).spaceOf (batchParamsFn (n, (W₂, T))) ≤
      2 * 10 ^ 3 * mulSpace M (2 * W) + 2 * 10 ^ 6 * N_pi * W := by
  dsimp only
  set L := (natEnc n).length + 1
  set z₀ := Nat.sqrt n
  set Δ₀ := disagreementRadius n L T
  set J := n / W₂
  set primes := primesUpTo z₀
  set W := L + 10
  set N_pi := z₀ + J + 1
  set ZW := (z₀ + 1) * W
  set JW := (J + 1) * W
  set NW := N_pi * W
  set NU := N_pi * (mulTimeBound M (2 * W) + (Nat.log 2 N_pi + 2) * W)
  set MS0 := mulSpace M (2 * W)
  set pis := extractPiSmall W₂ J primes
  have hW12 : 12 ≤ W := by
    have : 1 ≤ (natEnc n).length := by
      have := natEnc_length_mono hn; rw [natEnc_length_one] at this; exact this
    dsimp only [W, L]; omega
  have hPrLen : primes.length ≤ z₀ := primesUpTo_length_le z₀
  have hz₀_le_n : z₀ ≤ n := Nat.sqrt_le_self n
  have h2Δ' : 2 * Δ₀ + 1 < W₂ := h2Δ
  have hΔ_le_n : Δ₀ ≤ n := by omega
  have hJ_le_n : J ≤ n := Nat.div_le_self n W₂
  have hnd : primes.Nodup := primesUpTo_nodup z₀
  have hpr_iff : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ z₀ := fun p => by rw [mem_primesUpTo]; exact and_comm
  have hNW : (natEnc n).length ≤ W := by dsimp only [W, L]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTL : (natEnc T).length ≤ (natEnc n).length := natEnc_length_mono hTn
  have hW2L : (natEnc W₂).length ≤ (natEnc n).length := natEnc_length_mono hW2n
  have hΔL : (natEnc Δ₀).length ≤ (natEnc n).length := natEnc_length_mono hΔ_le_n
  have hJL : (natEnc J).length ≤ (natEnc n).length := natEnc_length_mono hJ_le_n
  have hz₀L : (natEnc z₀).length ≤ (natEnc n).length := natEnc_length_mono hz₀_le_n
  have hPrLenW : (natEnc primes.length).length + 1 ≤ W := by
    have := natEnc_length_mono (le_trans hPrLen hz₀_le_n); dsimp only [W, L]; omega
  have hPrW : ∀ q ∈ primes, (natEnc q).length + 1 ≤ W := fun q hq => by
    have := natEnc_length_mono (le_trans ((hpr_iff q).mp hq).2 hz₀_le_n); dsimp only [W, L]; omega
  have hJW_le : (J + 1) * W₂ ≤ 2 * n := by
    have h1 : J * W₂ ≤ n := Nat.div_mul_le_self n W₂
    have h2 : (J + 1) * W₂ = J * W₂ + W₂ := by ring
    omega
  have hJWL : (natEnc ((J + 1) * W₂)).length + 1 ≤ W := by
    have h1 := natEnc_length_mono hJW_le
    have h2 := natEnc_length_two_mul_le n
    dsimp only [W, L]; omega
  have hPrL : (listBitEnc natEnc primes).length ≤ 3 * ZW := by
    have h1 := listBitEnc_primesUpTo_length_le z₀
    have h2 : (z₀ + 1) * (2 * (natEnc z₀).length + 2) ≤ (z₀ + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (z₀ + 1) * (3 * W) = 3 * ZW := by dsimp only [ZW]; ring
    linarith only [h1, h2, h3]
  have hPisEq : pis = (List.range J).map (fun i => PrimeMTM.primePi (min ((i + 1) * W₂ - 1) z₀)) :=
    extractPiSmall_eq (n := n) (W₂ := W₂) (z₀ := z₀) hnd hpr_iff
  have hPisLen : pis.length = J := by rw [hPisEq, List.length_map, List.length_range]
  have hPisBd : ∀ x ∈ pis, (natEnc x).length ≤ W := fun x hx => by
    rw [hPisEq] at hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    have hle : PrimeMTM.primePi (min ((i + 1) * W₂ - 1) z₀) ≤ n := by
      unfold PrimeMTM.primePi
      calc ((Finset.Icc 1 (min ((i + 1) * W₂ - 1) z₀)).filter Nat.Prime).card
          ≤ (Finset.Icc 1 z₀).card := Finset.card_le_card (fun p hp => by
            have := (Finset.mem_filter.mp hp).1
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp this).1, le_trans (Finset.mem_Icc.mp this).2 (min_le_right _ _)⟩)
        _ = z₀ := by simp
        _ ≤ n := hz₀_le_n
    exact le_trans (natEnc_length_mono hle) hNW
  have hPisL : (listBitEnc natEnc pis).length ≤ 3 * JW := by
    have h1 := listBitEnc_length_le_mul natEnc hPisBd
    rw [hPisLen] at h1
    have h2 : J * (2 * W + 2) ≤ (J + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (J + 1) * (3 * W) = 3 * JW := by dsimp only [JW]; ring
    linarith only [h1, h2, h3]
  have hW_ZW : W ≤ ZW := Nat.le_mul_of_pos_left W (Nat.succ_pos z₀)
  have hZW_NW : ZW ≤ NW := Nat.mul_le_mul_right W (by dsimp only [N_pi]; omega)
  have hJW_NW : JW ≤ NW := Nat.mul_le_mul_right W (by dsimp only [N_pi]; omega)
  have hNW_NU : NW ≤ NU := by
    have h1 : W ≤ mulTimeBound M (2 * W) + (Nat.log 2 N_pi + 2) * W := by
      have : W ≤ (Nat.log 2 N_pi + 2) * W := Nat.le_mul_of_pos_left W (by omega)
      omega
    exact Nat.mul_le_mul_left N_pi h1
  have hExtC : (tmExtractPiSmall M).timeOf ((W₂, J), primes) ≤ 4 * 10 ^ 12 * NU ∧
      (tmExtractPiSmall M).spaceOf ((W₂, J), primes) ≤ 10 ^ 3 * MS0 + 10 ^ 6 * NW := by
    have hExt0 := tmExtractPiSmall_cost M ((W₂, J), primes) (W := W) (by omega)
      (by dsimp only [W, L]; omega) (by dsimp only [W, L]; omega) hJWL hPrLenW hPrW
    have hE1 := hExt0.1; have hE2 := hExt0.2; dsimp only at hE1 hE2
    have hNle : primes.length + J + 1 ≤ N_pi := by dsimp only [N_pi]; omega
    have hLogle : Nat.log 2 (primes.length + J + 1) ≤ Nat.log 2 N_pi := Nat.log_mono_right hNle
    have hUle : mulTimeBound M (2 * W) + (Nat.log 2 (primes.length + J + 1) + 2) * W ≤
        mulTimeBound M (2 * W) + (Nat.log 2 N_pi + 2) * W :=
      Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega)) _
    have hProd : (primes.length + J + 1) * (mulTimeBound M (2 * W) + (Nat.log 2 (primes.length + J + 1) + 2) * W) ≤ NU :=
      Nat.mul_le_mul hNle hUle
    have hWprod : (primes.length + J + 1) * W ≤ NW := Nat.mul_le_mul_right W hNle
    have hr1 : 4 * 10 ^ 12 * (primes.length + J + 1) * (mulTimeBound M (2 * W) + (Nat.log 2 (primes.length + J + 1) + 2) * W) =
        4 * 10 ^ 12 * ((primes.length + J + 1) * (mulTimeBound M (2 * W) + (Nat.log 2 (primes.length + J + 1) + 2) * W)) := by ring
    have hr2 : 10 ^ 6 * (primes.length + J + 1) * W = 10 ^ 6 * ((primes.length + J + 1) * W) := by ring
    exact ⟨by linarith only [hE1, hr1, hProd], by dsimp only [MS0] at *; linarith only [hE2, hr2, hWprod]⟩
  have hWire := tmBatchPis_wiring M (batchParamsFn (n, (W₂, T))) (W := W) (ZW := ZW) (JW := JW)
    (by omega) hW_ZW hLL (le_trans hTL hNW) hNW (le_trans hW2L hNW) (le_trans hΔL hNW) (le_trans hJL hNW)
    hPrL hPisL hExtC
  have hr1 : 10 ^ 13 * N_pi * (mulTimeBound M (2 * W) + (Nat.log 2 N_pi + 2) * W) = 10 ^ 13 * NU := by dsimp only [NU]; ring
  have hr2 : 2 * 10 ^ 6 * N_pi * W = 2 * 10 ^ 6 * NW := by dsimp only [NW]; ring
  rw [hr1, hr2]
  exact ⟨by linarith only [hWire.1, hZW_NW, hJW_NW, hNW_NU, Nat.zero_le NU],
         by linarith only [hWire.2, hZW_NW, hJW_NW, Nat.zero_le MS0, Nat.zero_le NW]⟩

attribute [irreducible] tmBatchPis

private noncomputable def tmBatchStages (M : MulSpec) :
    TM2Spec batchParamsEnc
      (pairBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc)) (listBitEnc natEnc))
      (fun par =>
        let L := par.1.1; let T := par.1.2.1; let n := par.1.2.2
        let W₂ := par.2.1.1; let Δ₀ := par.2.1.2.1; let J := par.2.1.2.2; let primes := par.2.2
        ((extractCtilde L T W₂ J (approxSiftedCountsList L T n primes),
          localCorrectionStream L T n W₂ Δ₀ primes),
         extractPiSmall W₂ J primes)) :=
  let mRaw := TM2Spec.pair (TM2Spec.pair (tmBatchCodes M) (tmBatchCorrs M)) (tmBatchPis M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- **Top-Level `FinTM2` Machine (`tmBatchPrimeCount`)**:
Given `(n, (W₂, T))` (`nat3Enc`), deterministically computes
`batchPrimeCountsRun n W₂ T = [π(W₂ - 1), π(2 * W₂ - 1), ..., π(⌊n / W₂⌋ * W₂ - 1)]`
using the log-approximant polynomial method modulo two Bertrand primes plus local disagreement
corrections on `E` (Theorem 5 / Section 5 of `Paper/main.tex`). -/
noncomputable def tmBatchPrimeCount (M : MulSpec) :
    TM2Spec nat3Enc (listBitEnc natEnc) (fun p => batchPrimeCountsRun p.1 p.2.1 p.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.comp (tmBatchParams M) (tmBatchStages M)) tmLegendreCombine
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBatchPrimeCount_wiring (M : MulSpec) (p : ℕ × (ℕ × ℕ))
    {W ZW JW T_par S_par T_co S_co T_cr S_cr T_pi S_pi T_leg S_leg : ℕ}
    (hInL : (nat3Enc p).length ≤ 7 * W)
    (hParL : (batchParamsEnc (batchParamsFn p)).length ≤ 34 * ZW)
    (hCodesL : (listBitEnc natEnc
      (let par := batchParamsFn p
       extractCtilde par.1.1 par.1.2.1 par.2.1.1 par.2.1.2.2
         (approxSiftedCountsList par.1.1 par.1.2.1 par.1.2.2 par.2.2))).length ≤ 14 * JW)
    (hCorrsL : (listBitEnc nat2Enc
      (let par := batchParamsFn p
       localCorrectionStream par.1.1 par.1.2.1 par.1.2.2 par.2.1.1 par.2.1.2.1 par.2.2)).length ≤ 40 * JW)
    (hPisL : (listBitEnc natEnc
      (let par := batchParamsFn p
       extractPiSmall par.2.1.1 par.2.1.2.2 par.2.2)).length ≤ 14 * JW)
    (hResL : (listBitEnc natEnc (batchPrimeCountsRun p.1 p.2.1 p.2.2)).length ≤ 3 * JW)
    (hParC : (tmBatchParams M).timeOf p ≤ T_par ∧ (tmBatchParams M).spaceOf p ≤ S_par)
    (hCodesC : (tmBatchCodes M).timeOf (batchParamsFn p) ≤ T_co ∧ (tmBatchCodes M).spaceOf (batchParamsFn p) ≤ S_co)
    (hCorrsC : (tmBatchCorrs M).timeOf (batchParamsFn p) ≤ T_cr ∧ (tmBatchCorrs M).spaceOf (batchParamsFn p) ≤ S_cr)
    (hPisC : (tmBatchPis M).timeOf (batchParamsFn p) ≤ T_pi ∧ (tmBatchPis M).spaceOf (batchParamsFn p) ≤ S_pi)
    (hLegC :
      let par := batchParamsFn p
      let codes := extractCtilde par.1.1 par.1.2.1 par.2.1.1 par.2.1.2.2
        (approxSiftedCountsList par.1.1 par.1.2.1 par.1.2.2 par.2.2)
      let corrs := localCorrectionStream par.1.1 par.1.2.1 par.1.2.2 par.2.1.1 par.2.1.2.1 par.2.2
      let pis := extractPiSmall par.2.1.1 par.2.1.2.2 par.2.2
      tmLegendreCombine.timeOf ((codes, corrs), pis) ≤ T_leg ∧
      tmLegendreCombine.spaceOf ((codes, corrs), pis) ≤ S_leg) :
    (tmBatchPrimeCount M).timeOf p ≤
      4 * T_par + 16 * T_co + 16 * T_cr + 8 * T_pi + 2 * T_leg + 4 * 10 ^ 4 * (W + ZW + JW + 1) ∧
    (tmBatchPrimeCount M).spaceOf p ≤
      S_par + S_co + S_cr + S_pi + S_leg + 10 ^ 4 * (W + ZW + JW + 1) := by
  let par := batchParamsFn p
  let codes := extractCtilde par.1.1 par.1.2.1 par.2.1.1 par.2.1.2.2
    (approxSiftedCountsList par.1.1 par.1.2.1 par.1.2.2 par.2.2)
  let corrs := localCorrectionStream par.1.1 par.1.2.1 par.1.2.2 par.2.1.1 par.2.1.2.1 par.2.2
  let pis := extractPiSmall par.2.1.1 par.2.1.2.2 par.2.2
  have hParL' : (batchParamsEnc par).length ≤ 34 * ZW := hParL
  have hCodesL' : (listBitEnc natEnc codes).length ≤ 14 * JW := hCodesL
  have hCorrsL' : (listBitEnc nat2Enc corrs).length ≤ 40 * JW := hCorrsL
  have hPisL' : (listBitEnc natEnc pis).length ≤ 14 * JW := hPisL
  have hCCLen : (pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc) (codes, corrs)).length ≤ 70 * JW + 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hStgOutL : (pairBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc)) (listBitEnc natEnc)
      ((codes, corrs), pis)).length ≤ 156 * JW + 6 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPairCC := pair_cost (tmBatchCodes M) (tmBatchCorrs M) par hCodesC hCorrsC (l := 35 * ZW + 55 * JW + 1)
    (by change (batchParamsEnc par).length + (listBitEnc natEnc codes).length + (listBitEnc nat2Enc corrs).length + 1 ≤ _
        omega)
    (t := 2 * T_co + 2 * T_cr + 800 * ZW + 1300 * JW + 30) (by omega)
    (s := S_co + S_cr + 200 * ZW + 300 * JW + 20) (by omega) (by omega)
  have hStagesC :
      (tmBatchStages M).timeOf par ≤ 4 * T_co + 4 * T_cr + 2 * T_pi + 2500 * ZW + 5000 * JW + 200 ∧
      (tmBatchStages M).spaceOf par ≤ S_co + S_cr + S_pi + 400 * ZW + 700 * JW + 60 := by
    dsimp only [tmBatchStages, TM2Spec.weaken]
    exact pair_cost _ (tmBatchPis M) par hPairCC hPisC (l := 35 * ZW + 85 * JW + 3)
      (by change (batchParamsEnc par).length +
            (pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc) (codes, corrs)).length +
            (listBitEnc natEnc pis).length + 1 ≤ _
          omega)
      (t := 4 * T_co + 4 * T_cr + 2 * T_pi + 2500 * ZW + 5000 * JW + 200) (by omega)
      (s := S_co + S_cr + S_pi + 400 * ZW + 700 * JW + 60) (by omega) (by omega)
  have hComp1 := comp_cost (tmBatchParams M) (tmBatchStages M) p hParC hStagesC (l := 8 * W + 35 * ZW + 160 * JW + 7)
    (by change (nat3Enc p).length + (batchParamsEnc par).length +
          (pairBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc)) (listBitEnc natEnc) ((codes, corrs), pis)).length + 1 ≤ _
        omega)
    (t := 2 * T_par + 8 * T_co + 8 * T_cr + 4 * T_pi + 200 * W + 6000 * ZW + 14000 * JW + 600) (by omega)
    (s := S_par + S_co + S_cr + S_pi + 50 * W + 600 * ZW + 1400 * JW + 120) (by omega) (by omega)
  dsimp only [tmBatchPrimeCount, TM2Spec.weaken]
  exact comp_cost _ tmLegendreCombine p hComp1 hLegC (l := 8 * W + 160 * JW + 7)
    (by change (nat3Enc p).length +
          (pairBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc nat2Enc)) (listBitEnc natEnc) ((codes, corrs), pis)).length +
          (listBitEnc natEnc (batchPrimeCountsRun p.1 p.2.1 p.2.2)).length + 1 ≤ _
        omega)
    (t := 4 * T_par + 16 * T_co + 16 * T_cr + 8 * T_pi + 2 * T_leg + 4 * 10 ^ 4 * (W + ZW + JW + 1)) (by omega)
    (s := S_par + S_co + S_cr + S_pi + S_leg + 10 ^ 4 * (W + ZW + JW + 1)) (by omega) (by omega)

/-- Packaged bit-length & `tmLegendreCombine` cost bounds for the outputs of `tmBatchStages`. -/
private lemma batchOutputs_bounds (n W₂ T : ℕ)
    (hn : 1 ≤ n) (hW2 : 2 ≤ W₂) (hW2n : W₂ ≤ n)
    (hTlo : 2 * ((natEnc n).length + 1) + 4 ≤ T) (hTn : T ≤ n)
    (h2Δ : 2 * disagreementRadius n ((natEnc n).length + 1) T + 1 < W₂) :
    let L := (natEnc n).length + 1
    let z₀ := Nat.sqrt n
    let J := n / W₂
    let W := L + 10
    let ZW := (z₀ + 1) * W
    let JW := (J + 1) * W
    let par := batchParamsFn (n, (W₂, T))
    let codes := extractCtilde par.1.1 par.1.2.1 par.2.1.1 par.2.1.2.2
      (approxSiftedCountsList par.1.1 par.1.2.1 par.1.2.2 par.2.2)
    let corrs := localCorrectionStream par.1.1 par.1.2.1 par.1.2.2 par.2.1.1 par.2.1.2.1 par.2.2
    let pis := extractPiSmall par.2.1.1 par.2.1.2.2 par.2.2
    (nat3Enc (n, (W₂, T))).length ≤ 7 * W ∧
    (batchParamsEnc par).length ≤ 34 * ZW ∧
    (listBitEnc natEnc codes).length ≤ 14 * JW ∧
    (listBitEnc nat2Enc corrs).length ≤ 40 * JW ∧
    (listBitEnc natEnc pis).length ≤ 14 * JW ∧
    (listBitEnc natEnc (batchPrimeCountsRun n W₂ T)).length ≤ 3 * JW ∧
    tmLegendreCombine.timeOf ((codes, corrs), pis) ≤ 12 * 10 ^ 11 * JW ∧
    tmLegendreCombine.spaceOf ((codes, corrs), pis) ≤ 12 * 10 ^ 5 * JW := by
  dsimp only [batchParamsFn]
  set L := (natEnc n).length + 1
  set z₀ := Nat.sqrt n
  set Δ₀ := disagreementRadius n L T
  set J := n / W₂
  set primes := primesUpTo z₀
  set D := logApprox L T n
  set M₀ := countingPrimeBase n D L
  set W := L + 10
  set ZW := (z₀ + 1) * W
  set JW := (J + 1) * W
  set ctilde := approxSiftedCountsList L T n primes
  set codes := extractCtilde L T W₂ J ctilde
  set corrs := localCorrectionStream L T n W₂ Δ₀ primes
  set pis := extractPiSmall W₂ J primes
  have hW12 : 12 ≤ W := by
    have : 1 ≤ (natEnc n).length := by
      have := natEnc_length_mono hn; rw [natEnc_length_one] at this; exact this
    dsimp only [W, L]; omega
  have hnd : primes.Nodup := primesUpTo_nodup z₀
  have hpr_iff : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ z₀ := fun p => by rw [mem_primesUpTo]; exact and_comm
  have hz₀_le_n : z₀ ≤ n := Nat.sqrt_le_self n
  have h2Δ' : 2 * Δ₀ + 1 < W₂ := h2Δ
  have hΔ_le_n : Δ₀ ≤ n := by omega
  have hJ_le_n : J ≤ n := Nat.div_le_self n W₂
  have hNW : (natEnc n).length ≤ W := by dsimp only [W, L]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hTL : (natEnc T).length ≤ (natEnc n).length := natEnc_length_mono hTn
  have hW2L : (natEnc W₂).length ≤ (natEnc n).length := natEnc_length_mono hW2n
  have hΔL : (natEnc Δ₀).length ≤ (natEnc n).length := natEnc_length_mono hΔ_le_n
  have hJL : (natEnc J).length ≤ (natEnc n).length := natEnc_length_mono hJ_le_n
  have hz₀L : (natEnc z₀).length ≤ (natEnc n).length := natEnc_length_mono hz₀_le_n
  have hW_ZW : W ≤ ZW := Nat.le_mul_of_pos_left W (Nat.succ_pos z₀)
  have hPrL : (listBitEnc natEnc primes).length ≤ 3 * ZW := by
    have h1 := listBitEnc_primesUpTo_length_le z₀
    have h2 : (z₀ + 1) * (2 * (natEnc z₀).length + 2) ≤ (z₀ + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (z₀ + 1) * (3 * W) = 3 * ZW := by dsimp only [ZW]; ring
    linarith only [h1, h2, h3]
  have hCtLen : ctilde.length = D + 1 := approxSiftedCountsList_length L T n primes
  have hDL : (natEnc D).length ≤ 2 * L := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T n)
    have h2 := natEnc_length_mul_le T (Nat.log 2 n + 1)
    have h3 : Nat.log 2 n ≤ (natEnc n).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 n + 1)).length ≤ L := le_trans (natEnc_length_le_self _) (by dsimp only [L]; omega)
    dsimp only [D, L] at h1 ⊢; omega
  have hM₀L : (natEnc M₀).length ≤ 2 * W := by
    dsimp only [M₀, countingPrimeBase]
    rcases max_choice (2 * (D + 1)) (Nat.sqrt (8 * n * L) + 2) with h | h <;> rw [h]
    · have h1 := natEnc_length_two_mul_le (D + 1)
      have h2 := natEnc_length_succ_le D
      dsimp only [W]; omega
    · have h1 := natEnc_length_add_le (Nat.sqrt (8 * n * L)) 2
      have h2 : (natEnc (Nat.sqrt (8 * n * L))).length ≤ (natEnc (8 * n * L)).length :=
        natEnc_length_mono (Nat.sqrt_le_self _)
      have h3 := natEnc_length_mul_le (8 * n) L
      have h4 := natEnc_length_mul_le 8 n
      have h8 : (natEnc 8).length ≤ 4 := by decide
      have h2l : (natEnc 2).length ≤ 2 := by decide
      have hLL' : (natEnc L).length ≤ L := natEnc_length_le_self L
      dsimp only [W, L] at h1 h2 h3 hLL' ⊢; omega
  have hCtZ : ∀ z ∈ ctilde, (natEnc z.natAbs).length + 4 ≤ 6 * W := fun z hz => by
    have h1 : (natEnc z.natAbs).length ≤ (natEnc (8 * M₀ ^ 2)).length :=
      natEnc_length_mono (approxSiftedCountsList_entry_natAbs_le (primes := primes) hn le_rfl z hz)
    have h2 := natEnc_length_mul_le 8 (M₀ ^ 2)
    have h3 : M₀ ^ 2 = M₀ * M₀ := sq M₀
    have h4 := natEnc_length_mul_le M₀ M₀
    have h8 : (natEnc 8).length ≤ 4 := by decide
    rw [h3] at h1 h2; omega
  have hCodesLen : codes.length = J := by
    have h := extractCtilde_eq (L := L) (T := T) (n := n) (W₂ := W₂) (ctilde := ctilde) (by rw [hCtLen])
    dsimp only [codes, J]; rw [h, List.length_map, List.length_range]
  have hCodesBd : ∀ c ∈ codes, (natEnc c).length ≤ 6 * W := fun c hc => by
    have h := extractCtilde_eq (L := L) (T := T) (n := n) (W₂ := W₂) (ctilde := ctilde) (by rw [hCtLen])
    dsimp only [codes, J] at hc; rw [h] at hc
    rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
    set v := logApprox L T ((i + 1) * W₂ - 1)
    have hzW : (natEnc (ctilde.getD v 0).natAbs).length + 4 ≤ 6 * W := by
      by_cases hv : v < ctilde.length
      · rw [List.getD_eq_getElem _ _ hv]; exact hCtZ _ (List.getElem_mem hv)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hv)]; simp [natEnc_length_zero]; omega
    unfold encodeIntPos
    have := natEnc_length_two_mul_le (ctilde.getD v 0).natAbs
    have := natEnc_length_add_le (2 * (ctilde.getD v 0).natAbs) (if ctilde.getD v 0 < 0 then 1 else 0)
    have := natEnc_length_succ_le (2 * (ctilde.getD v 0).natAbs + (if ctilde.getD v 0 < 0 then 1 else 0))
    have : (natEnc (if ctilde.getD v 0 < 0 then 1 else 0)).length ≤ 1 := by
      split_ifs <;> simp [natEnc_length_zero, natEnc_length_one]
    omega
  have hCorrsLen : corrs.length = J :=
    (localCorrectionStream_spec (L := L) (T := T) (n := n) (W₂ := W₂) (z₀ := z₀) (Δ₀ := Δ₀) h2Δ' hnd hpr_iff).1
  have hCorrsBd : ∀ r ∈ corrs, (natEnc r.1).length ≤ 6 * W ∧ (natEnc r.2).length ≤ 6 * W := fun r hr => by
    have hsum := localCorrectionStream_entry_le (L := L) (T := T) (n := n) (W₂ := W₂) (z₀ := z₀) (Δ₀ := Δ₀) h2Δ' hnd hpr_iff r hr
    have hprod : (2 * Δ₀ + 1) * (2 * n) ≤ n * (2 * n) := Nat.mul_le_mul_right _ (by omega)
    have hlen : (natEnc (n * (2 * n))).length ≤ 6 * W := by
      have h1 := natEnc_length_mul_le n (2 * n)
      have h2 := natEnc_length_two_mul_le n
      omega
    exact ⟨le_trans (natEnc_length_mono (by omega)) hlen, le_trans (natEnc_length_mono (by omega)) hlen⟩
  have hPisEq : pis = (List.range J).map (fun i => PrimeMTM.primePi (min ((i + 1) * W₂ - 1) z₀)) :=
    extractPiSmall_eq (n := n) (W₂ := W₂) (z₀ := z₀) hnd hpr_iff
  have hPisLen : pis.length = J := by rw [hPisEq, List.length_map, List.length_range]
  have hPisBd : ∀ x ∈ pis, (natEnc x).length ≤ 6 * W := fun x hx => by
    rw [hPisEq] at hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    have hle : PrimeMTM.primePi (min ((i + 1) * W₂ - 1) z₀) ≤ n := by
      unfold PrimeMTM.primePi
      calc ((Finset.Icc 1 (min ((i + 1) * W₂ - 1) z₀)).filter Nat.Prime).card
          ≤ (Finset.Icc 1 z₀).card := Finset.card_le_card (fun p hp => by
            have := (Finset.mem_filter.mp hp).1
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp this).1, le_trans (Finset.mem_Icc.mp this).2 (min_le_right _ _)⟩)
        _ = z₀ := by simp
        _ ≤ n := hz₀_le_n
    exact le_trans (natEnc_length_mono hle) (by omega)
  have hCodesL : (listBitEnc natEnc codes).length ≤ 14 * JW := by
    have h1 := listBitEnc_length_le_mul natEnc hCodesBd
    rw [hCodesLen] at h1
    have h2 : J * (2 * (6 * W) + 2) ≤ (J + 1) * (14 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (J + 1) * (14 * W) = 14 * JW := by dsimp only [JW]; ring
    linarith only [h1, h2, h3]
  have hCorrsL : (listBitEnc nat2Enc corrs).length ≤ 40 * JW := by
    have h1 := listBitEnc_length_le_mul nat2Enc (W := 19 * W) (fun r hr => by
      rcases hCorrsBd r hr with ⟨ha, hb⟩; rw [nat2Enc_length]; omega)
    rw [hCorrsLen] at h1
    have h2 : J * (2 * (19 * W) + 2) ≤ (J + 1) * (40 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (J + 1) * (40 * W) = 40 * JW := by dsimp only [JW]; ring
    linarith only [h1, h2, h3]
  have hPisL : (listBitEnc natEnc pis).length ≤ 14 * JW := by
    have h1 := listBitEnc_length_le_mul natEnc hPisBd
    rw [hPisLen] at h1
    have h2 : J * (2 * (6 * W) + 2) ≤ (J + 1) * (14 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (J + 1) * (14 * W) = 14 * JW := by dsimp only [JW]; ring
    linarith only [h1, h2, h3]
  have hResL : (listBitEnc natEnc (batchPrimeCountsRun n W₂ T)).length ≤ 3 * JW := by
    have hResEq := batchPrimeCountsRun_eq hn hW2 hTlo hTn h2Δ
    have hbd : ∀ x ∈ batchPrimeCountsRun n W₂ T, (natEnc x).length ≤ W := fun x hx => by
      rw [hResEq] at hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hiJ : i < J := List.mem_range.mp hi
      have hx_le_n : (i + 1) * W₂ - 1 ≤ n := by
        have h1 : (i + 1) * W₂ ≤ J * W₂ := Nat.mul_le_mul_right W₂ (by omega)
        have h2 : J * W₂ ≤ n := Nat.div_mul_le_self n W₂
        omega
      have hpi : PrimeMTM.primePi ((i + 1) * W₂ - 1) ≤ n := by
        unfold PrimeMTM.primePi
        calc ((Finset.Icc 1 ((i + 1) * W₂ - 1)).filter Nat.Prime).card
            ≤ (Finset.Icc 1 n).card := Finset.card_le_card (fun q hq => by
              have := (Finset.mem_filter.mp hq).1
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp this).1, le_trans (Finset.mem_Icc.mp this).2 hx_le_n⟩)
          _ = n := by simp
      exact le_trans (natEnc_length_mono hpi) hNW
    have h1 := listBitEnc_length_le_mul natEnc hbd
    have hlen : (batchPrimeCountsRun n W₂ T).length = J := by rw [hResEq, List.length_map, List.length_range]
    rw [hlen] at h1
    have h2 : J * (2 * W + 2) ≤ (J + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (J + 1) * (3 * W) = 3 * JW := by dsimp only [JW]; ring
    linarith only [h1, h2, h3]
  have hInL : (nat3Enc (n, (W₂, T))).length ≤ 7 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hParL : (batchParamsEnc ((L, (T, n)), ((W₂, (Δ₀, J)), primes))).length ≤ 34 * ZW := by
    dsimp only [batchParamsEnc]
    rw [pairBitEnc_length nat3Enc (pairBitEnc nat3Enc (listBitEnc natEnc)),
        pairBitEnc_length nat3Enc (listBitEnc natEnc),
        nat3Enc_length, nat3Enc_length]; dsimp only; omega
  have hLeg0 := tmLegendreCombine_cost codes corrs pis (N := J + 1) (W := 6 * W)
    (by omega) (by omega) (by omega) (by omega) (by omega) hCodesBd hCorrsBd hPisBd
  have hr1 : 2 * 10 ^ 11 * (J + 1) * (6 * W) = 12 * 10 ^ 11 * JW := by dsimp only [JW]; ring
  have hr2 : 2 * 10 ^ 5 * (J + 1) * (6 * W) = 12 * 10 ^ 5 * JW := by dsimp only [JW]; ring
  exact ⟨hInL, hParL, hCodesL, hCorrsL, hPisL, hResL, by linarith only [hLeg0.1, hr1], by linarith only [hLeg0.2, hr2]⟩

/-- **Top-Level Time & Space Bound for `tmBatchPrimeCount M`** (Theorem 5 / Section 5 of `Paper/main.tex`). -/
theorem tmBatchPrimeCount_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ))
    (hn : 1 ≤ p.1) (hW2 : 2 ≤ p.2.1) (hW2n : p.2.1 ≤ p.1)
    (hTlo : 2 * ((natEnc p.1).length + 1) + 4 ≤ p.2.2) (hTn : p.2.2 ≤ p.1)
    (h2Δ : 2 * disagreementRadius p.1 ((natEnc p.1).length + 1) p.2.2 + 1 < p.2.1) :
    let n := p.1; let W₂ := p.2.1; let T := p.2.2
    let L := (natEnc n).length + 1
    let z₀ := Nat.sqrt n
    let Δ₀ := disagreementRadius n L T
    let J := n / W₂
    let D := logApprox L T n
    let M₀ := countingPrimeBase n D L
    let W := L + 10
    let Wbig := 12 * W
    let K := D + 1 + (z₀ + 1) * W
    let N := 2 * (D + 1) + 1
    let B := 24 * Wbig
    let span := 2 * Δ₀ + 1
    let Sq := Nat.sqrt (2 * n) + 1
    let D_E := 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
    let N_all := D_E + D + z₀ + J + 1
    (tmBatchPrimeCount M).timeOf p ≤
      10 ^ 17 * (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2 +
      3 * 10 ^ 46 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) +
      3 * 10 ^ 39 *
        ((D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
         (z₀ + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
         K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) +
         Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + 3 * K)) +
      2 * 10 ^ 37 * ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 *
        (mulTimeBound M (200 * W + 400) + W ^ 2) +
      10 ^ 18 * (N_all + 1) * (Nat.log 2 (3 * N_all + 1) + 2) * W ∧
    (tmBatchPrimeCount M).spaceOf p ≤
      10 ^ 41 * (Wbig ^ 27 + mulSpace M (2 * Wbig)) +
      10 ^ 5 * mulSpace M (2 * N * B) +
      10 ^ 14 * (mulSpace M (200 * W + 400) + Wbig ^ 2) +
      10 ^ 14 * (N * B + K * Wbig + (z₀ + span + D_E + D + J + 1) * W) := by
  rcases p with ⟨n, ⟨W₂, T⟩⟩
  dsimp only at hn hW2 hW2n hTlo hTn h2Δ ⊢
  set L := (natEnc n).length + 1
  set z₀ := Nat.sqrt n
  set Δ₀ := disagreementRadius n L T
  set J := n / W₂
  set D := logApprox L T n
  set M₀ := countingPrimeBase n D L
  set W := L + 10
  set Wbig := 12 * W
  set K := D + 1 + (z₀ + 1) * W
  set N := 2 * (D + 1) + 1
  set B := 24 * Wbig
  set span := 2 * Δ₀ + 1
  set Sq := Nat.sqrt (2 * n) + 1
  set D_E := 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
  set N_all := D_E + D + z₀ + J + 1
  set ZW := (z₀ + 1) * W
  set JW := (J + 1) * W
  set T_sieve := (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2
  set T_pr := (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1)
  set T_poly :=
    (D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
    (z₀ + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
    K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) +
    Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + 3 * K)
  set T_loc := ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2)
  set T_sort := (N_all + 1) * (Nat.log 2 (3 * N_all + 1) + 2) * W
  set S_pr := Wbig ^ 27 + mulSpace M (2 * Wbig)
  set S_mul := mulSpace M (2 * N * B)
  set S_log := mulSpace M (200 * W + 400) + Wbig ^ 2
  set S_lin := N * B + K * Wbig + (z₀ + span + D_E + D + J + 1) * W
  have hW12 : 12 ≤ W := by
    have h1 : 1 ≤ (natEnc n).length := by
      have := natEnc_length_mono hn; rw [natEnc_length_one] at this; exact this
    dsimp only [W, L]; linarith only [h1]
  have hΔ_le_n : Δ₀ ≤ n := by dsimp only [span] at h2Δ; linarith only [h2Δ, hW2n, Nat.zero_le Δ₀]
  have hNW : (natEnc n).length ≤ W := by dsimp only [W, L]; linarith only
  have hNW2 : (natEnc n).length + 2 ≤ W := by dsimp only [W, L]; linarith only
  have hW_ZW : W ≤ ZW := Nat.le_mul_of_pos_left W (Nat.succ_pos z₀)
  have hZW_Slin : ZW ≤ S_lin :=
    le_trans (Nat.mul_le_mul_right W (by linarith only [Nat.zero_le span, Nat.zero_le D_E, Nat.zero_le D, Nat.zero_le J]))
      (Nat.le_add_left _ _)
  have hJW_Slin : JW ≤ S_lin :=
    le_trans (Nat.mul_le_mul_right W (by linarith only [Nat.zero_le z₀, Nat.zero_le span, Nat.zero_le D_E, Nat.zero_le D]))
      (Nat.le_add_left _ _)
  have hW_Slin : W ≤ S_lin := le_trans hW_ZW hZW_Slin
  have h1_Slin : 1 ≤ S_lin := le_trans (by linarith only [hW12] : 1 ≤ W) hW_Slin
  have hW2_Tloc : W ^ 2 ≤ T_loc := by
    have h1 : 1 ≤ (z₀ + 1) * (span + 1) + D_E + J + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have h2 : 1 ≤ mulTimeBound M (200 * W + 400) + W ^ 2 := by nlinarith only [hW12]
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul_right (W ^ 2) h1) h2
    dsimp only [T_loc]; linarith only [h3]
  have hM4W_Tloc : mulTimeBound M (4 * W) ≤ T_loc := by
    have hm := mulTimeBound_mono M (le_trans (Nat.mul_le_mul_right W (by decide : 4 ≤ 200)) (Nat.le_add_right (200 * W) 400))
    have ha : 1 ≤ (z₀ + 1) * (span + 1) + D_E + J + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hb : 1 ≤ W ^ 2 := by nlinarith only [hW12]
    have h1 : 1 ≤ ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 := Nat.mul_le_mul ha hb
    have h2 := Nat.mul_le_mul h1 (le_trans hm (Nat.le_add_right _ (W ^ 2)))
    have hr : ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2) = T_loc := rfl
    linarith only [h2, hr]
  have hM10W_Tloc : (J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ≤ T_loc := by
    have hm := mulTimeBound_mono M (Nat.add_le_add (Nat.mul_le_mul_right W (by decide : 10 ≤ 200)) (by decide : 60 ≤ 400))
    have hJle : J + 1 ≤ (z₀ + 1) * (span + 1) + D_E + J + 1 := by
      linarith only [Nat.zero_le ((z₀ + 1) * (span + 1)), Nat.zero_le D_E]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hJle) (Nat.add_le_add_right hm _)
  have hPi_le : (z₀ + J + 1) * (mulTimeBound M (2 * W) + (Nat.log 2 (z₀ + J + 1) + 2) * W) ≤ T_loc + T_sort := by
    have h1 : (z₀ + J + 1) * mulTimeBound M (2 * W) ≤ T_loc := by
      have hm := mulTimeBound_mono M (le_trans (Nat.mul_le_mul_right W (by decide : 2 ≤ 200)) (Nat.le_add_right (200 * W) 400))
      have hzJ : z₀ + J + 1 ≤ (z₀ + 1) * (span + 1) + D_E + J + 1 := by
        have hsp : z₀ + 1 ≤ (z₀ + 1) * (span + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos span)
        linarith only [hsp, Nat.zero_le D_E]
      have hW2' : 1 ≤ W ^ 2 := by nlinarith only [hW12]
      have ha : (z₀ + J + 1) * 1 ≤ ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 := Nat.mul_le_mul hzJ hW2'
      have hb := Nat.mul_le_mul ha (le_trans hm (Nat.le_add_right _ (W ^ 2)))
      dsimp only [T_loc]; linarith only [hb]
    have h2 : (z₀ + J + 1) * ((Nat.log 2 (z₀ + J + 1) + 2) * W) ≤ T_sort := by
      have ha : z₀ + J + 1 ≤ N_all + 1 := by
        dsimp only [N_all]; linarith only [Nat.zero_le D_E, Nat.zero_le D]
      have hb : Nat.log 2 (z₀ + J + 1) ≤ Nat.log 2 (3 * N_all + 1) :=
        Nat.log_mono_right (by dsimp only [N_all]; linarith only [Nat.zero_le D_E, Nat.zero_le D, Nat.zero_le z₀, Nat.zero_le J])
      have hc := Nat.mul_le_mul ha (Nat.mul_le_mul_right W (Nat.add_le_add_right hb 2))
      have hr : (N_all + 1) * ((Nat.log 2 (3 * N_all + 1) + 2) * W) = T_sort := by dsimp only [T_sort]; ring
      linarith only [hc, hr]
    rw [Nat.mul_add]; exact Nat.add_le_add h1 h2
  have hNex_Tsort : (D + 1 + J + 1) * (Nat.log 2 (D + 1 + J + 1) + 2) * W ≤ T_sort := by
    have ha : D + 1 + J + 1 ≤ N_all + 1 := by
      dsimp only [N_all]; linarith only [Nat.zero_le D_E, Nat.zero_le z₀]
    have hb : Nat.log 2 (D + 1 + J + 1) ≤ Nat.log 2 (3 * N_all + 1) :=
      Nat.log_mono_right (by dsimp only [N_all]; linarith only [Nat.zero_le D_E, Nat.zero_le D, Nat.zero_le z₀, Nat.zero_le J])
    exact Nat.mul_le_mul_right W (Nat.mul_le_mul ha (Nat.add_le_add_right hb 2))
  have hDE_Tsort : (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W ≤ T_sort := by
    have ha : D_E + 1 ≤ N_all + 1 := by
      dsimp only [N_all]; linarith only [Nat.zero_le D, Nat.zero_le z₀, Nat.zero_le J]
    have hb : Nat.log 2 (3 * D_E + 1) ≤ Nat.log 2 (3 * N_all + 1) :=
      Nat.log_mono_right (by dsimp only [N_all]; linarith only [Nat.zero_le D, Nat.zero_le z₀, Nat.zero_le J])
    exact Nat.mul_le_mul_right W (Nat.mul_le_mul ha (Nat.add_le_add_right hb 2))
  have hZW_Tsort : ZW ≤ T_sort := by
    have ha : z₀ + 1 ≤ N_all + 1 := by
      dsimp only [N_all]; linarith only [Nat.zero_le D_E, Nat.zero_le D, Nat.zero_le J]
    have h1 : (z₀ + 1) * 1 * W ≤ (N_all + 1) * (Nat.log 2 (3 * N_all + 1) + 2) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul ha (Nat.le_add_left 1 _))
    have h2 : (z₀ + 1) * 1 * W = ZW := by dsimp only [ZW]; ring
    dsimp only [T_sort]; linarith only [h1, h2]
  have hJW_Tsort : JW ≤ T_sort := by
    have ha : J + 1 ≤ N_all + 1 := by
      dsimp only [N_all]; linarith only [Nat.zero_le D_E, Nat.zero_le D, Nat.zero_le z₀]
    have h1 : (J + 1) * 1 * W ≤ (N_all + 1) * (Nat.log 2 (3 * N_all + 1) + 2) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul ha (Nat.le_add_left 1 _))
    have h2 : (J + 1) * 1 * W = JW := by dsimp only [JW]; ring
    dsimp only [T_sort]; linarith only [h1, h2]
  have hW_Tsort : W ≤ T_sort := le_trans hW_ZW hZW_Tsort
  have h1_Tsort : 1 ≤ T_sort := le_trans (by linarith only [hW12] : 1 ≤ W) hW_Tsort
  have hMS4 : mulSpace M (4 * W) ≤ S_log :=
    le_trans (mulSpace_mono M (le_trans (Nat.mul_le_mul_right W (by decide : 4 ≤ 200)) (Nat.le_add_right _ _))) (Nat.le_add_right _ _)
  have hMS2 : mulSpace M (2 * W) ≤ S_log :=
    le_trans (mulSpace_mono M (le_trans (Nat.mul_le_mul_right W (by decide : 2 ≤ 200)) (Nat.le_add_right _ _))) (Nat.le_add_right _ _)
  have hMS10b : mulSpace M (10 * Wbig + 60) + Wbig ^ 2 ≤ S_log := by
    have h120 : 10 * Wbig + 60 ≤ 200 * W + 400 := by dsimp only [Wbig]; linarith only [Nat.zero_le W]
    exact Nat.add_le_add_right (mulSpace_mono M h120) _
  have hW2_Slog : W ^ 2 ≤ S_log :=
    le_trans (Nat.pow_le_pow_left (show W ≤ Wbig by dsimp only [Wbig]; linarith only [Nat.zero_le W]) 2) (Nat.le_add_left _ _)
  have hParC : (tmBatchParams M).timeOf (n, (W₂, T)) ≤ 10 ^ 16 * T_sieve + 3 * 10 ^ 14 * T_loc ∧
      (tmBatchParams M).spaceOf (n, (W₂, T)) ≤ 11 * 10 ^ 6 * S_lin + 500 * S_log := by
    have hTL : (natEnc T).length ≤ (natEnc n).length := natEnc_length_mono hTn
    have hW2L : (natEnc W₂).length ≤ (natEnc n).length := natEnc_length_mono hW2n
    have hΔL : (natEnc Δ₀).length ≤ (natEnc n).length := natEnc_length_mono hΔ_le_n
    have hPar0 := tmBatchParams_cost M (n, (W₂, T)) (W := W) (by linarith only [hW12]) hNW2
      (by dsimp only; linarith only [hW2L, hNW2]) (by dsimp only; linarith only [hTL, hNW2]) (le_trans hΔL hNW)
    have hP1 := hPar0.1; have hP2 := hPar0.2; dsimp only at hP1 hP2
    have hr1 : 10 ^ 16 * (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2 = 10 ^ 16 * T_sieve := by dsimp only [T_sieve]; ring
    have hr2 : 10 ^ 6 * (z₀ + 1) * W = 10 ^ 6 * ZW := by dsimp only [ZW]; ring
    exact ⟨by linarith only [hP1, hr1, hW2_Tloc, hM4W_Tloc, Nat.zero_le T_sieve, Nat.zero_le T_loc],
           by linarith only [hP2, hr2, hZW_Slin, hW_Slin, hMS4, Nat.zero_le S_lin, Nat.zero_le S_log]⟩
  have hCodesC : (tmBatchCodes M).timeOf (batchParamsFn (n, (W₂, T))) ≤
        11 * 10 ^ 44 * T_pr + 11 * 10 ^ 37 * T_poly + 5 * 10 ^ 34 * T_loc + 10 ^ 12 * T_sort ∧
      (tmBatchCodes M).spaceOf (batchParamsFn (n, (W₂, T))) ≤
        4 * 10 ^ 40 * S_pr + 3 * 10 ^ 4 * S_mul + 2 * 10 ^ 13 * S_log + 4 * 10 ^ 13 * S_lin := by
    have hCodes0 := tmBatchCodes_cost M n W₂ T hn hW2 hW2n hTlo hTn h2Δ
    have hC1 : (tmBatchCodes M).timeOf (batchParamsFn (n, (W₂, T))) ≤
        11 * 10 ^ 44 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) +
        11 * 10 ^ 37 * T_poly +
        5 * 10 ^ 34 * (J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
        10 ^ 12 * (D + 1 + J + 1) * (Nat.log 2 (D + 1 + J + 1) + 2) * W := hCodes0.1
    have hC2 : (tmBatchCodes M).spaceOf (batchParamsFn (n, (W₂, T))) ≤
        4 * 10 ^ 40 * S_pr + 3 * 10 ^ 4 * S_mul +
        2 * 10 ^ 13 * (mulSpace M (10 * Wbig + 60) + Wbig ^ 2) +
        3 * 10 ^ 13 * (N * B + K * Wbig) + 10 ^ 7 * (D + 1 + J + 1) * W := hCodes0.2
    have hNex_Slin : (D + 1 + J + 1) * W ≤ 2 * S_lin := by
      have h1 : (D + 1 + J + 1) * W ≤ (2 * (z₀ + span + D_E + D + J + 1)) * W :=
        Nat.mul_le_mul_right W (by linarith only [Nat.zero_le z₀, Nat.zero_le span, Nat.zero_le D_E, Nat.zero_le D, Nat.zero_le J])
      have h2 : (z₀ + span + D_E + D + J + 1) * W ≤ S_lin := Nat.le_add_left _ _
      have h3 : (2 * (z₀ + span + D_E + D + J + 1)) * W = 2 * ((z₀ + span + D_E + D + J + 1) * W) := by ring
      linarith only [h1, h2, h3]
    have hNBK : N * B + K * Wbig ≤ S_lin := Nat.le_add_right _ _
    have hrT : 11 * 10 ^ 44 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) = 11 * 10 ^ 44 * T_pr := by dsimp only [T_pr]; ring
    have hrT1 : 5 * 10 ^ 34 * (J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) =
        5 * 10 ^ 34 * ((J + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by ring
    have hrT2 : 10 ^ 12 * (D + 1 + J + 1) * (Nat.log 2 (D + 1 + J + 1) + 2) * W =
        10 ^ 12 * ((D + 1 + J + 1) * (Nat.log 2 (D + 1 + J + 1) + 2) * W) := by ring
    have hrS : 10 ^ 7 * (D + 1 + J + 1) * W = 10 ^ 7 * ((D + 1 + J + 1) * W) := by ring
    exact ⟨by linarith only [hC1, hrT, hrT1, hrT2, hM10W_Tloc, hNex_Tsort],
           by linarith only [hC2, hrS, hMS10b, hNBK, hNex_Slin, Nat.zero_le S_pr, Nat.zero_le S_mul, Nat.zero_le S_log, Nat.zero_le S_lin]⟩
  have hCorrsC : (tmBatchCorrs M).timeOf (batchParamsFn (n, (W₂, T))) ≤ 3 * 10 ^ 35 * T_loc + 5 * 10 ^ 15 * T_sort ∧
      (tmBatchCorrs M).spaceOf (batchParamsFn (n, (W₂, T))) ≤ 5 * 10 ^ 12 * S_log + 2 * 10 ^ 6 * S_lin := by
    have hCorrs0 := tmBatchCorrs_cost M n W₂ T hn hW2n hTn h2Δ
    have hR1 : (tmBatchCorrs M).timeOf (batchParamsFn (n, (W₂, T))) ≤
        3 * 10 ^ 35 * ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2) +
        5 * 10 ^ 15 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W := hCorrs0.1
    have hR2 : (tmBatchCorrs M).spaceOf (batchParamsFn (n, (W₂, T))) ≤
        4 * 10 ^ 6 * mulSpace M (200 * W + 400) + 4 * 10 ^ 12 * W ^ 2 + 2 * 10 ^ 6 * (z₀ + span + D_E + J + 1) * W := hCorrs0.2
    have hS1 : (z₀ + span + D_E + J + 1) * W ≤ S_lin :=
      le_trans (Nat.mul_le_mul_right W (by linarith only [Nat.zero_le D])) (Nat.le_add_left _ _)
    have hMS_le : mulSpace M (200 * W + 400) ≤ S_log := Nat.le_add_right _ _
    have hr1 : 3 * 10 ^ 35 * ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2) = 3 * 10 ^ 35 * T_loc := by
      dsimp only [T_loc]; ring
    have hr2 : 5 * 10 ^ 15 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W =
        5 * 10 ^ 15 * ((D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W) := by ring
    have hr3 : 2 * 10 ^ 6 * (z₀ + span + D_E + J + 1) * W = 2 * 10 ^ 6 * ((z₀ + span + D_E + J + 1) * W) := by ring
    exact ⟨by linarith only [hR1, hr1, hr2, hDE_Tsort],
           by linarith only [hR2, hr3, hS1, hMS_le, hW2_Slog]⟩
  have hPisC : (tmBatchPis M).timeOf (batchParamsFn (n, (W₂, T))) ≤ 10 ^ 13 * T_loc + 10 ^ 13 * T_sort ∧
      (tmBatchPis M).spaceOf (batchParamsFn (n, (W₂, T))) ≤ 2 * 10 ^ 3 * S_log + 2 * 10 ^ 6 * S_lin := by
    have hPis0 := tmBatchPis_cost M n W₂ T hn hW2n hTn h2Δ
    have hP1 : (tmBatchPis M).timeOf (batchParamsFn (n, (W₂, T))) ≤
        10 ^ 13 * (z₀ + J + 1) * (mulTimeBound M (2 * W) + (Nat.log 2 (z₀ + J + 1) + 2) * W) := hPis0.1
    have hP2 : (tmBatchPis M).spaceOf (batchParamsFn (n, (W₂, T))) ≤
        2 * 10 ^ 3 * mulSpace M (2 * W) + 2 * 10 ^ 6 * (z₀ + J + 1) * W := hPis0.2
    have hS1 : (z₀ + J + 1) * W ≤ S_lin :=
      le_trans (Nat.mul_le_mul_right W (by linarith only [Nat.zero_le span, Nat.zero_le D_E, Nat.zero_le D])) (Nat.le_add_left _ _)
    have hr1 : 10 ^ 13 * (z₀ + J + 1) * (mulTimeBound M (2 * W) + (Nat.log 2 (z₀ + J + 1) + 2) * W) =
        10 ^ 13 * ((z₀ + J + 1) * (mulTimeBound M (2 * W) + (Nat.log 2 (z₀ + J + 1) + 2) * W)) := by ring
    have hr2 : 2 * 10 ^ 6 * (z₀ + J + 1) * W = 2 * 10 ^ 6 * ((z₀ + J + 1) * W) := by ring
    exact ⟨by linarith only [hP1, hr1, hPi_le], by linarith only [hP2, hr2, hMS2, hS1]⟩
  rcases batchOutputs_bounds n W₂ T hn hW2 hW2n hTlo hTn h2Δ with
    ⟨hInL, hParL, hCodesL, hCorrsL, hPisL, hResL, hLegT, hLegS⟩
  have hJW_eq : (n / W₂ + 1) * ((natEnc n).length + 1 + 10) = JW := rfl
  rw [hJW_eq] at hLegT hLegS
  have hLegC :
      let par := batchParamsFn (n, (W₂, T))
      let codes := extractCtilde par.1.1 par.1.2.1 par.2.1.1 par.2.1.2.2
        (approxSiftedCountsList par.1.1 par.1.2.1 par.1.2.2 par.2.2)
      let corrs := localCorrectionStream par.1.1 par.1.2.1 par.1.2.2 par.2.1.1 par.2.1.2.1 par.2.2
      let pis := extractPiSmall par.2.1.1 par.2.1.2.2 par.2.2
      tmLegendreCombine.timeOf ((codes, corrs), pis) ≤ 2 * 10 ^ 12 * T_sort ∧
      tmLegendreCombine.spaceOf ((codes, corrs), pis) ≤ 2 * 10 ^ 6 * S_lin :=
    ⟨by linarith only [hLegT, hJW_Tsort], by linarith only [hLegS, hJW_Slin]⟩
  have hWire := tmBatchPrimeCount_wiring M (n, (W₂, T)) (W := W) (ZW := ZW) (JW := JW)
    hInL hParL hCodesL hCorrsL hPisL hResL hParC hCodesC hCorrsC hPisC hLegC
  have hrSieve : 10 ^ 17 * (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2 = 10 ^ 17 * T_sieve := by dsimp only [T_sieve]; ring
  have hrPr : 3 * 10 ^ 46 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) = 3 * 10 ^ 46 * T_pr := by dsimp only [T_pr]; ring
  have hrLoc : 2 * 10 ^ 37 * ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 * (mulTimeBound M (200 * W + 400) + W ^ 2) = 2 * 10 ^ 37 * T_loc := by
    dsimp only [T_loc]; ring
  have hrSort : 10 ^ 18 * (N_all + 1) * (Nat.log 2 (3 * N_all + 1) + 2) * W = 10 ^ 18 * T_sort := by dsimp only [T_sort]; ring
  rw [hrSieve, hrPr, hrLoc, hrSort]
  exact ⟨by linarith only [hWire.1, hW_Tsort, hZW_Tsort, hJW_Tsort, h1_Tsort,
              Nat.zero_le T_sieve, Nat.zero_le T_pr, Nat.zero_le T_poly, Nat.zero_le T_loc, Nat.zero_le T_sort],
         by linarith only [hWire.2, hW_Slin, hZW_Slin, hJW_Slin, h1_Slin,
              Nat.zero_le S_pr, Nat.zero_le S_mul, Nat.zero_le S_log, Nat.zero_le S_lin]⟩

/-- Convenience time-only export of `tmBatchPrimeCount_cost`. -/
theorem tmBatchPrimeCount_timeOf_le (M : MulSpec) (p : ℕ × (ℕ × ℕ))
    (hn : 1 ≤ p.1) (hW2 : 2 ≤ p.2.1) (hW2n : p.2.1 ≤ p.1)
    (hTlo : 2 * ((natEnc p.1).length + 1) + 4 ≤ p.2.2) (hTn : p.2.2 ≤ p.1)
    (h2Δ : 2 * disagreementRadius p.1 ((natEnc p.1).length + 1) p.2.2 + 1 < p.2.1) :
    let n := p.1; let W₂ := p.2.1; let T := p.2.2
    let L := (natEnc n).length + 1
    let z₀ := Nat.sqrt n
    let Δ₀ := disagreementRadius n L T
    let J := n / W₂
    let D := logApprox L T n
    let M₀ := countingPrimeBase n D L
    let W := L + 10
    let Wbig := 12 * W
    let K := D + 1 + (z₀ + 1) * W
    let N := 2 * (D + 1) + 1
    let B := 24 * Wbig
    let span := 2 * Δ₀ + 1
    let Sq := Nat.sqrt (2 * n) + 1
    let D_E := 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
    let N_all := D_E + D + z₀ + J + 1
    (tmBatchPrimeCount M).timeOf p ≤
      10 ^ 17 * (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2 +
      3 * 10 ^ 46 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) +
      3 * 10 ^ 39 *
        ((D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
         (z₀ + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
         K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) +
         Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + 3 * K)) +
      2 * 10 ^ 37 * ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 *
        (mulTimeBound M (200 * W + 400) + W ^ 2) +
      10 ^ 18 * (N_all + 1) * (Nat.log 2 (3 * N_all + 1) + 2) * W :=
  (tmBatchPrimeCount_cost M p hn hW2 hW2n hTlo hTn h2Δ).1

/-- Convenience space-only export of `tmBatchPrimeCount_cost`. -/
theorem tmBatchPrimeCount_spaceOf_le (M : MulSpec) (p : ℕ × (ℕ × ℕ))
    (hn : 1 ≤ p.1) (hW2 : 2 ≤ p.2.1) (hW2n : p.2.1 ≤ p.1)
    (hTlo : 2 * ((natEnc p.1).length + 1) + 4 ≤ p.2.2) (hTn : p.2.2 ≤ p.1)
    (h2Δ : 2 * disagreementRadius p.1 ((natEnc p.1).length + 1) p.2.2 + 1 < p.2.1) :
    let n := p.1; let W₂ := p.2.1; let T := p.2.2
    let L := (natEnc n).length + 1
    let z₀ := Nat.sqrt n
    let Δ₀ := disagreementRadius n L T
    let J := n / W₂
    let D := logApprox L T n
    let W := L + 10
    let Wbig := 12 * W
    let K := D + 1 + (z₀ + 1) * W
    let N := 2 * (D + 1) + 1
    let B := 24 * Wbig
    let span := 2 * Δ₀ + 1
    let Sq := Nat.sqrt (2 * n) + 1
    let D_E := 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
    (tmBatchPrimeCount M).spaceOf p ≤
      10 ^ 41 * (Wbig ^ 27 + mulSpace M (2 * Wbig)) +
      10 ^ 5 * mulSpace M (2 * N * B) +
      10 ^ 14 * (mulSpace M (200 * W + 400) + Wbig ^ 2) +
      10 ^ 14 * (N * B + K * Wbig + (z₀ + span + D_E + D + J + 1) * W) :=
  (tmBatchPrimeCount_cost M p hn hW2 hW2n hTlo hTn h2Δ).2

attribute [irreducible] tmBatchStages tmBatchPrimeCount

end TopLevelBatchTM2

end PrimeFinTM2.TM2.PrimeCounting
