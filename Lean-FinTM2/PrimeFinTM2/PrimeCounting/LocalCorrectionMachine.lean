/-
Copyright (c) 2026 Prime-MTM Project. All rights reserved.
-/
import PrimeFinTM2.PrimeCounting.LocalCorrectionCongruenceGenerator

/-!
# Local Correction, Stage 3: Stream Scan and `tmLocalCorrection`

Stage 3 of deterministic batch prime counting (Section 5 of `Paper/main.tex`): a single-pass
`FinTM2` stream scan over `sortedEvenOddRecs` (`LocalCorrectionCongruenceGenerator.lean`)
producing the exact list of local correction pairs `(pos_j, neg_j)` for `1 ≤ j ≤ ⌊n / W₂⌋`,
together with the combined `tmLocalCorrection` machine and its exact correctness, time, and
space theorems.
-/

namespace PrimeFinTM2.TM2.PrimeCounting

open PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines

/-! ## Section 1: Pure Stage 3 Stream Scan, Block Decomposition, and Algebraic Specification -/

/-- Bit encoding for a squarefree divisor entry `(d, (isNeg, fSum))`. -/
abbrev divEntryEnc : ℕ × (Bool × ℕ) → List Bool :=
  pairBitEnc natEnc (pairBitEnc boolBitEnc natEnc)

lemma divEntryEnc_length (e : ℕ × (Bool × ℕ)) :
    (divEntryEnc e).length = 2 * (natEnc e.1).length + (natEnc e.2.2).length + 6 := by
  rw [divEntryEnc, pairBitEnc_length, pairBitEnc_length]
  dsimp only [boolBitEnc]
  simp only [List.length_singleton]
  omega

/-- Generic `listScanRev` append identity. -/
lemma listScanRev_append {σ α β : Type} (step : σ × α → List β × σ) :
    ∀ (xs ys : List α) (s : σ),
      listScanRev step s (xs ++ ys) =
        let r1 := listScanRev step s xs
        let r2 := listScanRev step r1.1 ys
        (r2.1, r2.2 ++ r1.2)
  | [], ys, s => by simp [listScanRev]
  | x :: xs, ys, s => by
      simp only [List.cons_append, listScanRev, listScanRev_append step xs ys, List.append_assoc]

/-- Generic `listScanTime` append identity. -/
lemma listScanTime_append {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool)
    (eb : β → List Bool) (step : σ × α → List β × σ) (tM : σ × α → ℕ) :
    ∀ (xs ys : List α) (s : σ),
      listScanTime es ea eb step tM s (xs ++ ys) =
        listScanTime es ea eb step tM s xs +
          listScanTime es ea eb step tM (listScanRev step s xs).1 ys
  | [], ys, s => by simp [listScanTime, listScanRev]
  | x :: xs, ys, s => by
      simp only [List.cons_append, listScanTime, listScanRev,
        listScanTime_append es ea eb step tM xs ys, add_assoc]

/-- Generic `listScanSpace` append identity. -/
lemma listScanSpace_append {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool)
    (eb : β → List Bool) (step : σ × α → List β × σ) (sM : σ × α → ℕ) :
    ∀ (xs ys : List α) (s : σ),
      listScanSpace es ea eb step sM s (xs ++ ys) ≤
        max (listScanSpace es ea eb step sM s xs)
          (listScanSpace es ea eb step sM (listScanRev step s xs).1 ys)
  | [], ys, s => by
      simp only [List.nil_append, listScanRev, le_max_right]
  | x :: xs, ys, s => by
      simp only [List.cons_append, listScanSpace, listScanRev]
      have ih := listScanSpace_append es ea eb step sM xs ys (step (s, x)).2
      refine max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_
      exact le_trans ih (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))

/-- Pure stream step mapping `p ↦ (p, logApprox L T p)`. -/
def mapLogApproxStep (a : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) × (ℕ × ℕ) :=
  ([(a.2, logApprox a.1.1 a.1.2 a.2)], a.1)

lemma listScanRev_mapLogApproxStep (L T : ℕ) :
    ∀ (ps : List ℕ),
      (listScanRev mapLogApproxStep (L, T) ps).1 = (L, T) ∧
      (listScanRev mapLogApproxStep (L, T) ps).2.reverse = ps.map (fun p => (p, logApprox L T p))
  | [] => by simp [listScanRev]
  | p :: ps => by
      have ih := listScanRev_mapLogApproxStep L T ps
      simp only [listScanRev, mapLogApproxStep, ih.1, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ih.2, List.map_cons, and_self]

/-- Pure stream step mapping `e ↦ (e.1 * pf.1, (!e.2.1, e.2.2 + pf.2))`. -/
def dupDivStep (a : (ℕ × ℕ) × (ℕ × (Bool × ℕ))) : List (ℕ × (Bool × ℕ)) × (ℕ × ℕ) :=
  ([(a.2.1 * a.1.1, (!a.2.2.1, a.2.2.2 + a.1.2))], a.1)

lemma listScanRev_dupDivStep (pf : ℕ × ℕ) :
    ∀ (divs : List (ℕ × (Bool × ℕ))),
      (listScanRev dupDivStep pf divs).1 = pf ∧
      (listScanRev dupDivStep pf divs).2.reverse =
        divs.map (fun e => (e.1 * pf.1, (!e.2.1, e.2.2 + pf.2)))
  | [] => by simp [listScanRev]
  | e :: es => by
      have ih := listScanRev_dupDivStep pf es
      simp only [listScanRev, dupDivStep, ih.1, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ih.2, List.map_cons, and_self]

/-- Pure stream step doubling the list of squarefree divisors with one prime pair `pf = (p, f(p))`. -/
def expandDivsStep (a : List (ℕ × (Bool × ℕ)) × (ℕ × ℕ)) :
    List Unit × List (ℕ × (Bool × ℕ)) :=
  ([], a.1 ++ (listScanRev dupDivStep a.2 a.1).2.reverse)

lemma listScanRev_expandDivsStep :
    ∀ (pfs : List (ℕ × ℕ)) (acc : List (ℕ × (Bool × ℕ))),
      (listScanRev expandDivsStep acc pfs).1 =
        pfs.foldl (fun a pf => a ++ a.map (fun e => (e.1 * pf.1, (!e.2.1, e.2.2 + pf.2)))) acc ∧
      (listScanRev expandDivsStep acc pfs).2 = []
  | [], acc => by simp [listScanRev]
  | pf :: pfs, acc => by
      simp only [listScanRev, expandDivsStep, (listScanRev_dupDivStep pf acc).2, List.foldl_cons]
      have ih := listScanRev_expandDivsStep pfs (acc ++ acc.map (fun e => (e.1 * pf.1, (!e.2.1, e.2.2 + pf.2))))
      exact ⟨ih.1, by simp [ih.2]⟩

/-- Parameters for `evalDivsCorr`: `((L, (T, n)), (Δ₀, (u, (fx, m))))`. -/
abbrev EvalDivParams := (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × (ℕ × ℕ)))

abbrev evalDivParamsEnc : EvalDivParams → List Bool :=
  pairBitEnc nat3Enc (pairBitEnc natEnc nat3Enc)

lemma evalDivParamsEnc_length (p : EvalDivParams) :
    (evalDivParamsEnc p).length =
      4 * (natEnc p.1.1).length + 4 * (natEnc p.1.2.1).length + 2 * (natEnc p.1.2.2).length +
      2 * (natEnc p.2.1).length + 2 * (natEnc p.2.2.1).length + 2 * (natEnc p.2.2.2.1).length +
      (natEnc p.2.2.2.2).length + 16 := by
  rw [evalDivParamsEnc, pairBitEnc_length, nat3Enc_length, pairBitEnc_length, nat3Enc_length]
  omega

/-- Pure stream step for `evalDivsCorr`. -/
def evalDivsStep (a : (EvalDivParams × (ℕ × ℕ)) × (ℕ × (Bool × ℕ))) :
    List Unit × (EvalDivParams × (ℕ × ℕ)) :=
  let par := a.1.1; let acc := a.1.2; let e := a.2
  let L := par.1.1; let T := par.1.2.1; let n := par.1.2.2
  let Δ₀ := par.2.1; let u := par.2.2.1; let fx := par.2.2.2.1; let m := par.2.2.2.2
  ([], (par, stepDivCorr L T n Δ₀ u fx m acc e))

lemma listScanRev_evalDivsStep (par : EvalDivParams) :
    ∀ (divs : List (ℕ × (Bool × ℕ))) (acc : ℕ × ℕ),
      (listScanRev evalDivsStep (par, acc) divs).1 =
        (par, evalDivsCorr par.1.1 par.1.2.1 par.1.2.2 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 divs acc) ∧
      (listScanRev evalDivsStep (par, acc) divs).2 = []
  | [], acc => by simp [listScanRev, evalDivsCorr]
  | e :: es, acc => by
      simp only [listScanRev, evalDivsStep, evalDivsCorr, List.foldl_cons]
      have ih := listScanRev_evalDivsStep par es
        (stepDivCorr par.1.1 par.1.2.1 par.1.2.2 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc e)
      exact ⟨ih.1, by simp [ih.2]⟩

/-- Outer Stage 3 stream parameters `((L, (T, n)), (W₂, Δ₀))`. -/
abbrev ScanEOParams := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)

/-- Outer Stage 3 dynamic state `((j, (u, fx)), (acc, curPs))`. -/
abbrev ScanEODyn := (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × List ℕ)

/-- Full Stage 3 stream state. -/
abbrev ScanEOState := ScanEOParams × ScanEODyn

abbrev scanEOParamsEnc : ScanEOParams → List Bool :=
  pairBitEnc nat3Enc nat2Enc

abbrev scanEODynEnc : ScanEODyn → List Bool :=
  pairBitEnc nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))

abbrev scanEOStateEnc : ScanEOState → List Bool :=
  pairBitEnc scanEOParamsEnc scanEODynEnc

/-- Stage 3 single-pass stream step over `sortedEvenOddRecs`. -/
def scanEvenOddStep (a : ScanEOState × (ℕ × ℕ)) : List (ℕ × ℕ) × ScanEOState :=
  let par := a.1.1; let dyn := a.1.2; let rc := a.2
  let L := par.1.1; let T := par.1.2.1; let n := par.1.2.2
  let W₂ := par.2.1; let Δ₀ := par.2.2
  let j := dyn.1.1; let u := dyn.1.2.1; let fx0 := dyn.1.2.2
  let acc := dyn.2.1; let curPs := dyn.2.2
  if decide (rc.2 = 0) then
    let fx := if decide (u = 0) then logApprox L T (j * W₂ - 1) else fx0
    let acc' := evalAtM L T n W₂ Δ₀ j u fx curPs acc
    if decide (u + 1 ≤ Δ₀ + Δ₀) then
      ([], (par, ((j, (u + 1, fx)), (acc', []))))
    else
      ([acc'], (par, ((j + 1, (0, 0)), ((0, 0), []))))
  else
    ([], (par, ((j, (u, fx0)), (acc, rc.2 :: curPs))))

/-- Initial Stage 3 state for `(L, T, n, W₂, Δ₀)`. -/
def scanEOInit (L T n W₂ Δ₀ : ℕ) : ScanEOState :=
  (((L, (T, n)), (W₂, Δ₀)), ((1, (0, 0)), ((0, 0), [])))

/-- Complete Stage 3 local correction list `[(pos_j, neg_j) | 1 ≤ j ≤ ⌊n / W₂⌋]`. -/
def localCorrectionStream (L T n W₂ Δ₀ : ℕ) (primes : List ℕ) : List (ℕ × ℕ) :=
  (listScanRev scanEvenOddStep (scanEOInit L T n W₂ Δ₀) (sortedEvenOddRecs n W₂ Δ₀ primes)).2.reverse

/-- Invariant describing the remaining suffix of `sortedEvenOddRecs n W₂ Δ₀ primes` starting at key `2 * k`. -/
def ValidEOSuffix (n W₂ z₀ Δ₀ k : ℕ) (S : List (ℕ × ℕ)) : Prop :=
  let J := n / W₂
  let span := 2 * Δ₀ + 1
  S.Pairwise (fun a b => a.1 ≤ b.1) ∧
  S.Nodup ∧
  ∀ r, r ∈ S ↔
    (∃ k' p, r = (2 * k', p) ∧ k ≤ k' ∧ p.Prime ∧ p ≤ z₀ ∧
      ∃ j' u', 1 ≤ j' ∧ j' ≤ J ∧ u' < span ∧
        k' = (j' - 1) * span + u' ∧ (j' * W₂ + u') % p = (Δ₀ + 1) % p) ∨
    (∃ k', k ≤ k' ∧ k' < J * span ∧ r = (2 * k' + 1, 0))

lemma validEOSuffix_zero {n W₂ z₀ Δ₀ : ℕ} {primes : List ℕ}
    (h2Δ : 2 * Δ₀ + 1 < W₂) (hnodup : primes.Nodup)
    (hpr_iff : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ z₀) :
    ValidEOSuffix n W₂ z₀ Δ₀ 0 (sortedEvenOddRecs n W₂ Δ₀ primes) := by
  have h := sortedEvenOddRecs_spec (n := n) h2Δ hnodup hpr_iff
  dsimp only at h
  refine ⟨h.1, h.2.1, fun r => ?_⟩
  rw [h.2.2 r]
  constructor
  · rintro (⟨k', p, rfl, hp, hpz, j', u', hj1, hjJ, hu, hkeq, hcong⟩ | ⟨k', hk, rfl⟩)
    · exact Or.inl ⟨k', p, rfl, Nat.zero_le _, hp, hpz, j', u', hj1, hjJ, hu, hkeq, hcong⟩
    · exact Or.inr ⟨k', Nat.zero_le _, hk, rfl⟩
  · rintro (⟨k', p, rfl, _, hp, hpz, j', u', hj1, hjJ, hu, hkeq, hcong⟩ | ⟨k', _, hk, rfl⟩)
    · exact Or.inl ⟨k', p, rfl, hp, hpz, j', u', hj1, hjJ, hu, hkeq, hcong⟩
    · exact Or.inr ⟨k', hk, rfl⟩

lemma validEOSuffix_nil_of_end {n W₂ z₀ Δ₀ : ℕ} {S : List (ℕ × ℕ)}
    (h : ValidEOSuffix n W₂ z₀ Δ₀ ((n / W₂) * (2 * Δ₀ + 1)) S) : S = [] := by
  cases S with
  | nil => rfl
  | cons r rs =>
      have hm := (h.2.2 r).mp (List.mem_cons_self ..)
      rcases hm with ⟨k', p, _, hk, _, _, j', u', hj1, hjJ, hu, hkeq, _⟩ | ⟨k', hk1, hk2, _⟩
      · have hlt : (j' - 1) * (2 * Δ₀ + 1) + u' < (n / W₂) * (2 * Δ₀ + 1) := by
          have hjm : j' - 1 + 1 ≤ n / W₂ := by omega
          calc (j' - 1) * (2 * Δ₀ + 1) + u' < (j' - 1) * (2 * Δ₀ + 1) + (2 * Δ₀ + 1) := by omega
            _ = (j' - 1 + 1) * (2 * Δ₀ + 1) := by ring
            _ ≤ (n / W₂) * (2 * Δ₀ + 1) := Nat.mul_le_mul_right _ hjm
        omega
      · omega

/-- Every valid suffix at `k < J * span` decomposes cleanly as `pref ++ (2*k + 1, 0) :: rest`. -/
lemma splitValidEOSuffix {n W₂ z₀ Δ₀ j u : ℕ} {S : List (ℕ × ℕ)}
    (_h2Δ : 2 * Δ₀ + 1 < W₂)
    (hj1 : 1 ≤ j) (hjJ : j ≤ n / W₂) (hu : u < 2 * Δ₀ + 1)
    (hS : ValidEOSuffix n W₂ z₀ Δ₀ ((j - 1) * (2 * Δ₀ + 1) + u) S) :
    let span := 2 * Δ₀ + 1
    let k := (j - 1) * span + u
    ∃ pref rest,
      S = pref ++ (2 * k + 1, 0) :: rest ∧
      (∀ r ∈ pref, r.1 = 2 * k ∧ r.2.Prime ∧ r.2 ≤ z₀ ∧ (j * W₂ + u) % r.2 = (Δ₀ + 1) % r.2) ∧
      (pref.reverse.map Prod.snd).Nodup ∧
      (validM n W₂ Δ₀ j u = true →
        (pref.reverse.map Prod.snd).toFinset =
          (Nat.gcd (mOfJU W₂ Δ₀ j u) (PrimeMTM.primorial z₀)).primeFactors) ∧
      ValidEOSuffix n W₂ z₀ Δ₀ (k + 1) rest := by
  set span := 2 * Δ₀ + 1
  set k := (j - 1) * span + u
  have hk_lt : k < (n / W₂) * span := by
    have hjm : j - 1 + 1 ≤ n / W₂ := by omega
    calc (j - 1) * span + u < (j - 1) * span + span := by omega
      _ = (j - 1 + 1) * span := by ring
      _ ≤ (n / W₂) * span := Nat.mul_le_mul_right span hjm
  set pref := S.takeWhile (fun r => decide (r.1 = 2 * k))
  set tail := S.dropWhile (fun r => decide (r.1 = 2 * k))
  have hsplit : pref ++ tail = S := List.takeWhile_append_dropWhile
  have hge_all : ∀ r ∈ S, 2 * k ≤ r.1 := by
    intro r hr
    rcases (hS.2.2 r).mp hr with ⟨k', p, rfl, hk', _⟩ | ⟨k', hk', _, rfl⟩
    · dsimp only; omega
    · dsimp only; omega
  have hsent_in_S : (2 * k + 1, 0) ∈ S := (hS.2.2 (2 * k + 1, 0)).mpr (Or.inr ⟨k, le_rfl, hk_lt, rfl⟩)
  have hpref_fst : ∀ r ∈ pref, r.1 = 2 * k := by
    have htw : ∀ (xs : List (ℕ × ℕ)) (r : ℕ × ℕ), r ∈ xs.takeWhile (fun r => decide (r.1 = 2 * k)) → r.1 = 2 * k := by
      intro xs
      induction xs with
      | nil => intro r hr; cases hr
      | cons a as ih =>
          intro r hr
          simp only [List.takeWhile_cons] at hr
          cases hdec : decide (a.1 = 2 * k)
          · simp [hdec] at hr
          · simp only [hdec, ↓reduceIte, List.mem_cons] at hr
            rcases hr with rfl | hr'
            · exact of_decide_eq_true hdec
            · exact ih r hr'
    exact htw S
  have hsent_in_tail : (2 * k + 1, 0) ∈ tail := by
    rw [← hsplit, List.mem_append] at hsent_in_S
    rcases hsent_in_S with hp | ht
    · have := hpref_fst (2 * k + 1, 0) hp; dsimp only at this; omega
    · exact ht
  have htail_ne : tail ≠ [] := fun h => by rw [h] at hsent_in_tail; cases hsent_in_tail
  cases htail_eq : tail with
  | nil => exact absurd htail_eq htail_ne
  | cons hd rest =>
      have hpw_tail : (hd :: rest).Pairwise (fun a b => a.1 ≤ b.1) := by
        have hpw := hS.1
        rw [← hsplit, htail_eq] at hpw
        exact (List.pairwise_append.mp hpw).2.1
      have hnd_all : (pref ++ hd :: rest).Nodup := by rw [← htail_eq, hsplit]; exact hS.2.1
      have hhd_not_2k : hd.1 ≠ 2 * k := by
        have hhd_f : ∀ (xs : List (ℕ × ℕ)) (x : ℕ × ℕ) (ys : List (ℕ × ℕ)),
            xs.dropWhile (fun r => decide (r.1 = 2 * k)) = x :: ys → decide (x.1 = 2 * k) = false := by
          intro xs
          induction xs with
          | nil => intro _ _ h; simp at h
          | cons a as ih =>
              intro x ys h
              simp only [List.dropWhile_cons] at h
              cases hdec : decide (a.1 = 2 * k)
              · simp only [hdec, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
                rcases h with ⟨rfl, rfl⟩; exact hdec
              · simp only [hdec, ↓reduceIte] at h
                exact ih x ys h
        exact of_decide_eq_false (hhd_f S hd rest htail_eq)
      have hhd_in_S : hd ∈ S := by rw [← hsplit, htail_eq]; simp
      have hhd_ge : 2 * k + 1 ≤ hd.1 := by have := hge_all hd hhd_in_S; omega
      have hhd_le : hd.1 ≤ 2 * k + 1 := by
        rw [htail_eq] at hsent_in_tail
        rcases List.mem_cons.mp hsent_in_tail with heq | hmem
        · rw [← heq]
        · exact (List.pairwise_cons.mp hpw_tail).1 (2 * k + 1, 0) hmem
      have hhd_eq : hd = (2 * k + 1, 0) := by
        rcases (hS.2.2 hd).mp hhd_in_S with ⟨k', p, rfl, _⟩ | ⟨k', _, _, rfl⟩
        · dsimp only at hhd_ge hhd_le; omega
        · dsimp only at hhd_ge hhd_le; congr 1; omega
      have hS_eq : S = pref ++ (2 * k + 1, 0) :: rest := by rw [← hsplit, htail_eq, hhd_eq]
      have hpref_spec : ∀ r ∈ pref, r.1 = 2 * k ∧ r.2.Prime ∧ r.2 ≤ z₀ ∧ (j * W₂ + u) % r.2 = (Δ₀ + 1) % r.2 := by
        intro r hr
        have hr1 : r.1 = 2 * k := hpref_fst r hr
        have hrS : r ∈ S := by rw [hS_eq]; exact List.mem_append_left _ hr
        rcases (hS.2.2 r).mp hrS with ⟨k', p, rfl, _, hp, hpz, j', u', hj'1, _, hu', hkeq, hcong⟩ | ⟨k', _, _, rfl⟩
        · dsimp only at hr1
          have hk'eq : k' = k := by omega
          have h3 : (j' - 1) * span + u' = (j - 1) * span + u := by dsimp only [k, span] at hk'eq hkeq ⊢; omega
          have hu_eq : u' = u := by
            have h1 : ((j' - 1) * span + u') % span = u' := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu']
            have h2 : ((j - 1) * span + u) % span = u := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
            rw [← h1, h3, h2]
          have hj_eq : j' = j := by
            have h4 : (j' - 1) * span = (j - 1) * span := by omega
            have hspan_pos : 0 < span := by dsimp only [span]; omega
            have := Nat.eq_of_mul_eq_mul_right hspan_pos h4
            omega
          rw [hj_eq, hu_eq] at hcong
          exact ⟨hr1, hp, hpz, hcong⟩
        · dsimp only at hr1; omega
      have hpref_nd : pref.Nodup := (List.nodup_append.mp hnd_all).1
      have hps_nd : (pref.reverse.map Prod.snd).Nodup := by
        rw [List.map_reverse, List.nodup_reverse]
        refine List.Nodup.map_on ?_ hpref_nd
        intro a ha b hb hab
        exact Prod.ext (by rw [hpref_fst a ha, hpref_fst b hb]) hab
      have hps_set : validM n W₂ Δ₀ j u = true →
          (pref.reverse.map Prod.snd).toFinset =
            (Nat.gcd (mOfJU W₂ Δ₀ j u) (PrimeMTM.primorial z₀)).primeFactors := by
        intro hv
        have hm1 : 1 ≤ mOfJU W₂ Δ₀ j u := (mOfJU_pos_and_le hv).1
        have hle_jWu : Δ₀ + 1 ≤ j * W₂ + u := by
          have := (validM_iff n W₂ Δ₀ j u).mp hv; omega
        ext p
        rw [List.mem_toFinset, List.mem_map, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨r, hr, rfl⟩
          have hr' : r ∈ pref := List.mem_reverse.mp hr
          rcases hpref_spec r hr' with ⟨_, hp, hpz, hcong⟩
          have hdvd_m : r.2 ∣ mOfJU W₂ Δ₀ j u := by
            unfold mOfJU
            exact (Nat.modEq_iff_dvd' hle_jWu).mp hcong.symm
          have hdvd_pi : r.2 ∣ PrimeMTM.primorial z₀ := by
            unfold PrimeMTM.primorial
            exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpz⟩, hp⟩)
          exact ⟨hp, ⟨hdvd_m, hdvd_pi⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hm1)⟩
        · rintro ⟨hp, ⟨hdvd_m, hdvd_pi⟩, _⟩
          have hpz : p ≤ z₀ := by
            by_contra hgt
            push Not at hgt
            have hcop : Nat.Coprime p (PrimeMTM.primorial z₀) := by
              unfold PrimeMTM.primorial
              refine Nat.Coprime.prod_right fun q hq => ?_
              have hqf := Finset.mem_filter.mp hq
              have hqle : q ≤ z₀ := (Finset.mem_Icc.mp hqf.1).2
              exact (Nat.coprime_primes hp hqf.2).mpr (by omega)
            have h1 : p ∣ 1 := by
              have hg := Nat.dvd_gcd (dvd_refl p) hdvd_pi
              rwa [hcop.gcd_eq_one] at hg
            exact absurd (Nat.dvd_one.mp h1) (Nat.ne_of_gt hp.one_lt)
          have hcong : (j * W₂ + u) % p = (Δ₀ + 1) % p := by
            unfold mOfJU at hdvd_m
            have hadd : j * W₂ + u = (j * W₂ + u - (Δ₀ + 1)) + (Δ₀ + 1) := (Nat.sub_add_cancel hle_jWu).symm
            rw [hadd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd_m, zero_add, Nat.mod_mod]
          have hmemS : (2 * k, p) ∈ S :=
            (hS.2.2 (2 * k, p)).mpr (Or.inl ⟨k, p, rfl, le_rfl, hp, hpz, j, u, hj1, hjJ, hu, rfl, hcong⟩)
          have hmem_pref : (2 * k, p) ∈ pref := by
            rw [hS_eq, List.mem_append] at hmemS
            rcases hmemS with h1 | h2
            · exact h1
            · rcases List.mem_cons.mp h2 with heq | hrest
              · have := congr_arg Prod.fst heq; dsimp only at this; omega
              · have := (List.pairwise_cons.mp hpw_tail).1 (2 * k, p) hrest
                rw [hhd_eq] at this; dsimp only at this; omega
          exact ⟨(2 * k, p), List.mem_reverse.mpr hmem_pref, rfl⟩
      have hrest_valid : ValidEOSuffix n W₂ z₀ Δ₀ (k + 1) rest := by
        have hpw_rest : rest.Pairwise (fun a b => a.1 ≤ b.1) := (List.pairwise_cons.mp hpw_tail).2
        have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd_all).2.1).2
        have hrest_ge : ∀ r ∈ rest, 2 * k + 1 ≤ r.1 := fun r hr => by
          have := (List.pairwise_cons.mp hpw_tail).1 r hr; rw [hhd_eq] at this; exact this
        refine ⟨hpw_rest, hnd_rest, fun r => ?_⟩
        constructor
        · intro hr
          have hrS : r ∈ S := by rw [hS_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
          have hne_hd : r ≠ (2 * k + 1, 0) := by
            intro heq
            have hnd_tail := (List.nodup_append.mp hnd_all).2.1
            rw [hhd_eq] at hnd_tail
            exact (List.nodup_cons.mp hnd_tail).1 (heq ▸ hr)
          have hge1 := hrest_ge r hr
          rcases (hS.2.2 r).mp hrS with ⟨k', p, rfl, hk', hp, hpz, j', u', hj'1, hj'J, hu', hkeq, hcong⟩ | ⟨k', hk', hklt, rfl⟩
          · dsimp only at hge1
            exact Or.inl ⟨k', p, rfl, by omega, hp, hpz, j', u', hj'1, hj'J, hu', hkeq, hcong⟩
          · dsimp only at hge1
            have hk'ne : k' ≠ k := fun h => hne_hd (by rw [h])
            exact Or.inr ⟨k', by omega, hklt, rfl⟩
        · intro hr
          have hrS : r ∈ S := by
            rw [hS.2.2 r]
            rcases hr with ⟨k', p, rfl, hk', hp, hpz, j', u', hj'1, hj'J, hu', hkeq, hcong⟩ | ⟨k', hk', hklt, rfl⟩
            · exact Or.inl ⟨k', p, rfl, by omega, hp, hpz, j', u', hj'1, hj'J, hu', hkeq, hcong⟩
            · exact Or.inr ⟨k', by omega, hklt, rfl⟩
          have hr_gt : 2 * k + 1 < r.1 := by
            rcases hr with ⟨k', p, rfl, hk', _⟩ | ⟨k', hk', _, rfl⟩
            · dsimp only; omega
            · dsimp only; omega
          rw [hS_eq, List.mem_append, List.mem_cons] at hrS
          rcases hrS with hp | heq | hrest
          · have := hpref_fst r hp; omega
          · rw [heq] at hr_gt; dsimp only at hr_gt; omega
          · exact hrest
      exact ⟨pref, rest, hS_eq, hpref_spec, hps_nd, hps_set, hrest_valid⟩

/-- Scanning a prime-only prefix `pref` (all `.2 ≠ 0`) simply pushes `pref.reverse.map Prod.snd` onto `curPs`. -/
lemma listScanRev_scanEvenOddStep_pref (par : ScanEOParams) (j u fx : ℕ) (acc : ℕ × ℕ) :
    ∀ (pref : List (ℕ × ℕ)) (curPs : List ℕ),
      (∀ r ∈ pref, r.2 ≠ 0) →
      listScanRev scanEvenOddStep (par, ((j, (u, fx)), (acc, curPs))) pref =
        ((par, ((j, (u, fx)), (acc, pref.reverse.map Prod.snd ++ curPs))), [])
  | [], curPs, _ => by simp [listScanRev]
  | r :: rs, curPs, hne => by
      have hr : r.2 ≠ 0 := hne r (List.mem_cons_self ..)
      have hdec : decide (r.2 = 0) = false := decide_eq_false hr
      have ih := listScanRev_scanEvenOddStep_pref par j u fx acc rs (r.2 :: curPs)
        (fun x hx => hne x (List.mem_cons_of_mem r hx))
      simp only [listScanRev, scanEvenOddStep, hdec, Bool.false_eq_true, ↓reduceIte, ih,
        List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, List.append_nil]

/-- Product of a list of distinct primes dividing `m` (`1 ≤ m`) has `2 ^ ps.length ≤ m.divisors.card`,
and every `d` in `expandSqfreeDivs` divides `m` (hence `1 ≤ d ≤ m`). -/
lemma two_pow_le_card_divisors_of_prime_dvd {m : ℕ} (hm1 : 1 ≤ m) {ps : List ℕ}
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime ∧ p ∣ m) :
    2 ^ ps.length ≤ m.divisors.card := by
  have hm0 : m ≠ 0 := by omega
  have hcard : ps.length = ps.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  rw [hcard, ← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun A => ∏ p ∈ A, p) ?_ ?_
  · intro A hA
    have hSub : A ⊆ ps.toFinset := Finset.mem_powerset.mp hA
    have hdvd : (∏ p ∈ A, p) ∣ m := by
      refine Finset.prod_primes_dvd m (fun p hp => (hpr p (List.mem_toFinset.mp (hSub hp))).1.prime) ?_
      intro p hp; exact (hpr p (List.mem_toFinset.mp (hSub hp))).2
    exact Nat.mem_divisors.mpr ⟨hdvd, hm0⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    have hSub₁ : A₁ ⊆ ps.toFinset := Finset.mem_powerset.mp hA₁
    have hSub₂ : A₂ ⊆ ps.toFinset := Finset.mem_powerset.mp hA₂
    have hpf : ∀ A : Finset ℕ, A ⊆ ps.toFinset → (∏ p ∈ A, p).primeFactors = A := by
      classical
      intro A
      induction A using Finset.induction with
      | empty => intro _; simp
      | insert a s ha ih =>
          intro hSub
          have hap : a.Prime := (hpr a (List.mem_toFinset.mp (hSub (Finset.mem_insert_self a s)))).1
          have hsp : ∀ q ∈ s, q.Prime := fun q hq =>
            (hpr q (List.mem_toFinset.mp (hSub (Finset.mem_insert_of_mem hq)))).1
          have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun q hq => (hsp q hq).ne_zero
          rw [Finset.prod_insert ha, Nat.primeFactors_mul hap.ne_zero hprod_ne,
            hap.primeFactors, ih (Finset.Subset.trans (Finset.subset_insert a s) hSub)]
          ext x; simp
    dsimp only at heq
    rw [← hpf A₁ hSub₁, ← hpf A₂ hSub₂, heq]

/-- Every entry `(d, isNeg, fSum)` generated during `expandSqfreeDivs` divides `m` and has bounded `fSum`. -/
lemma expandSqfreeDivs_mem_bound {m Mf : ℕ} (hm1 : 1 ≤ m) :
    ∀ (pfs : List (ℕ × ℕ)) (acc : List (ℕ × (Bool × ℕ))),
      (∀ e ∈ acc, e.1 ∣ m ∧ e.2.2 ≤ Mf) →
      (pfs.map Prod.fst).Nodup →
      (∀ pf ∈ pfs, pf.1.Prime ∧ pf.1 ∣ m) →
      (∀ e ∈ acc, ∀ pf ∈ pfs, Nat.Coprime e.1 pf.1) →
      ∀ e ∈ pfs.foldl (fun a pf => a ++ a.map (fun x => (x.1 * pf.1, (!x.2.1, x.2.2 + pf.2)))) acc,
        e.1 ∣ m ∧ e.2.2 ≤ Mf + (pfs.map Prod.snd).sum
  | [], acc, hacc, _, _, _, e, he => by
      simpa using hacc e he
  | pf :: pfs, acc, hacc, hnd, hpr, hcop, e, he => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons] at he ⊢
      rcases List.nodup_cons.mp hnd with ⟨hpf_not, hnd_pfs⟩
      have hpf_pr : pf.1.Prime ∧ pf.1 ∣ m := hpr pf (List.mem_cons_self ..)
      have hacc' : ∀ x ∈ acc ++ acc.map (fun x => (x.1 * pf.1, (!x.2.1, x.2.2 + pf.2))),
          x.1 ∣ m ∧ x.2.2 ≤ Mf + pf.2 := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · have hx0 := hacc x h1; exact ⟨hx0.1, by omega⟩
        · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
          have hy0 := hacc y hy
          have hcop_y : Nat.Coprime y.1 pf.1 := hcop y hy pf (List.mem_cons_self ..)
          exact ⟨hcop_y.mul_dvd_of_dvd_of_dvd hy0.1 hpf_pr.2, by dsimp only; omega⟩
      have hcop' : ∀ x ∈ acc ++ acc.map (fun x => (x.1 * pf.1, (!x.2.1, x.2.2 + pf.2))),
          ∀ qf ∈ pfs, Nat.Coprime x.1 qf.1 := by
        intro x hx qf hqf
        have hqf_pr : qf.1.Prime := (hpr qf (List.mem_cons_of_mem pf hqf)).1
        have hne : pf.1 ≠ qf.1 := fun h => hpf_not (h ▸ List.mem_map.mpr ⟨qf, hqf, rfl⟩)
        rcases List.mem_append.mp hx with h1 | h2
        · exact hcop x h1 qf (List.mem_cons_of_mem pf hqf)
        · rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
          exact (hcop y hy qf (List.mem_cons_of_mem pf hqf)).mul_left ((Nat.coprime_primes hpf_pr.1 hqf_pr).mpr hne)
      have hres := expandSqfreeDivs_mem_bound hm1 pfs _ hacc' hnd_pfs
        (fun q hq => hpr q (List.mem_cons_of_mem pf hq)) hcop' e he
      exact ⟨hres.1, by omega⟩

/-- Core induction proving exact correctness and accumulator bounds for Stage 3 `scanEvenOddStep`. -/
lemma listScanRev_scanEvenOddStep_spec {L T n W₂ z₀ Δ₀ : ℕ}
    (h2Δ : 2 * Δ₀ + 1 < W₂) :
    ∀ (rem j u fx0 : ℕ) (acc : ℕ × ℕ) (S : List (ℕ × ℕ)),
      (rem = 0 → j = n / W₂ + 1 ∧ u = 0 ∧ S = []) →
      (0 < rem →
        1 ≤ j ∧ j ≤ n / W₂ ∧ u < 2 * Δ₀ + 1 ∧
        rem = (n / W₂ - j) * (2 * Δ₀ + 1) + (2 * Δ₀ + 1 - u) ∧
        (0 < u → fx0 = logApprox L T (j * W₂ - 1)) ∧
        ValidEOSuffix n W₂ z₀ Δ₀ ((j - 1) * (2 * Δ₀ + 1) + u) S) →
      let res := listScanRev scanEvenOddStep (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx0)), (acc, []))) S
      let out := res.2.reverse
      (rem = 0 → res.1 = (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx0)), (acc, []))) ∧ out = []) ∧
      (0 < rem →
        res.1 = (((L, (T, n)), (W₂, Δ₀)), ((n / W₂ + 1, (0, 0)), ((0, 0), []))) ∧
        out.length = n / W₂ + 1 - j ∧
        (∀ (i : ℕ) (hi : i < out.length),
          let pr := out[i]
          if i = 0 then
            ((pr.1 : ℤ) - (pr.2 : ℤ) =
              ((acc.1 : ℤ) - (acc.2 : ℤ)) +
                ∑ d ∈ Finset.range (2 * Δ₀ + 1 - u), localCorrAtM L T n W₂ z₀ Δ₀ j (u + d)) ∧
            pr.1 + pr.2 ≤ acc.1 + acc.2 +
              ∑ d ∈ Finset.range (2 * Δ₀ + 1 - u),
                (if validM n W₂ Δ₀ j (u + d) = true then (mOfJU W₂ Δ₀ j (u + d)).divisors.card else 0)
          else
            ((pr.1 : ℤ) - (pr.2 : ℤ) = localCorrForJ L T n W₂ z₀ Δ₀ (j + i)) ∧
            pr.1 + pr.2 ≤
              ∑ v ∈ Finset.range (2 * Δ₀ + 1),
                (if validM n W₂ Δ₀ (j + i) v = true then (mOfJU W₂ Δ₀ (j + i) v).divisors.card else 0))) := by
  intro rem
  induction rem with
  | zero =>
      intro j u fx0 acc S h0 _
      rcases h0 rfl with ⟨hj, hu, rfl⟩
      refine ⟨fun _ => by simp [listScanRev], fun h => by omega⟩
  | succ rem ih =>
      intro j u fx0 acc S _ hpos
      refine ⟨fun h => by omega, fun _ => ?_⟩
      rcases hpos (Nat.succ_pos _) with ⟨hj1, hjJ, hu, hrem_eq, hfx_inv, hS⟩
      set span := 2 * Δ₀ + 1
      set J := n / W₂
      set par : ScanEOParams := ((L, (T, n)), (W₂, Δ₀))
      rcases splitValidEOSuffix h2Δ hj1 hjJ hu hS with ⟨pref, rest, hS_eq, hpref_spec, hps_nd, hps_set, hrest_valid⟩
      have hpref_ne0 : ∀ r ∈ pref, r.2 ≠ 0 := fun r hr => Nat.ne_of_gt (hpref_spec r hr).2.1.pos
      set ps := pref.reverse.map Prod.snd
      set fx := logApprox L T (j * W₂ - 1)
      have hfx_eq : (if decide (u = 0) then logApprox L T (j * W₂ - 1) else fx0) = fx := by
        by_cases hu0 : u = 0
        · simp [hu0, fx]
        · simp [hu0, fx, hfx_inv (Nat.pos_of_ne_zero hu0)]
      set acc' := evalAtM L T n W₂ Δ₀ j u fx ps acc
      have hacc'_int : ((acc'.1 : ℤ) - (acc'.2 : ℤ)) =
          ((acc.1 : ℤ) - (acc.2 : ℤ)) + localCorrAtM L T n W₂ z₀ Δ₀ j u :=
        evalAtM_int_eq hps_nd hps_set acc
      have hacc'_le : acc'.1 + acc'.2 ≤ acc.1 + acc.2 +
          (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0) := by
        dsimp only [acc', evalAtM]
        by_cases hv : validM n W₂ Δ₀ j u = true
        · simp only [hv, ↓reduceIte]
          have h1 := evalDivsCorr_add_le L T n Δ₀ u fx (mOfJU W₂ Δ₀ j u)
            (expandSqfreeDivs (ps.map (fun p => (p, logApprox L T p)))) acc
          rw [expandSqfreeDivs_length, List.length_map] at h1
          have hm1 : 1 ≤ mOfJU W₂ Δ₀ j u := (mOfJU_pos_and_le hv).1
          have hpr_dvd : ∀ p ∈ ps, p.Prime ∧ p ∣ mOfJU W₂ Δ₀ j u := by
            intro p hp
            have hmem : p ∈ (Nat.gcd (mOfJU W₂ Δ₀ j u) (PrimeMTM.primorial z₀)).primeFactors := by
              rw [← hps_set hv, List.mem_toFinset]; exact hp
            have hmf := Nat.mem_primeFactors.mp hmem
            exact ⟨hmf.1, dvd_trans hmf.2.1 (Nat.gcd_dvd_left _ _)⟩
          have h2 := two_pow_le_card_divisors_of_prime_dvd hm1 hps_nd hpr_dvd
          omega
        · simp [hv]
      have hstep_pref := listScanRev_scanEvenOddStep_pref par j u fx0 acc pref [] hpref_ne0
      rw [List.append_nil] at hstep_pref
      -- Unfold `listScanRev` over `S = pref ++ (2*k+1, 0) :: rest`
      have hscan_split :
          listScanRev scanEvenOddStep (par, ((j, (u, fx0)), (acc, []))) S =
            let rStep := scanEvenOddStep ((par, ((j, (u, fx0)), (acc, ps))), (2 * ((j - 1) * span + u) + 1, 0))
            let rRest := listScanRev scanEvenOddStep rStep.2 rest
            (rRest.1, rRest.2 ++ rStep.1) := by
        rw [hS_eq, listScanRev_append, hstep_pref]
        simp only [listScanRev, List.append_nil]
        rfl
      have hstep_sent :
          scanEvenOddStep ((par, ((j, (u, fx0)), (acc, ps))), (2 * ((j - 1) * span + u) + 1, 0)) =
            if decide (u + 1 ≤ Δ₀ + Δ₀) then
              ([], (par, ((j, (u + 1, fx)), (acc', []))))
            else
              ([acc'], (par, ((j + 1, (0, 0)), ((0, 0), [])))) := by
        unfold scanEvenOddStep
        dsimp only [par]
        simp only [↓reduceIte, decide_true, hfx_eq]
        rfl
      by_cases hu_next : u + 1 ≤ Δ₀ + Δ₀
      · -- Still within the same `j`: `u + 1 < span`, so `rem > 0`
        have hrem_pos : 0 < rem := by
          have : span - u ≥ 2 := by dsimp only [span]; omega
          omega
        have hkey_succ : (j - 1) * span + u + 1 = (j - 1) * span + (u + 1) := by omega
        have hih := (ih j (u + 1) fx acc' rest (fun h => by omega) (fun _ => by
          refine ⟨hj1, hjJ, by dsimp only [span]; omega, by dsimp only [span] at *; omega,
            fun _ => rfl, hkey_succ ▸ hrest_valid⟩)).2 hrem_pos
        dsimp only at hih ⊢
        rw [hscan_split, hstep_sent]
        simp only [hu_next, decide_true, ↓reduceIte, List.append_nil]
        refine ⟨hih.1, hih.2.1, fun i hi => ?_⟩
        have hspec_i := hih.2.2 i hi
        by_cases hi0 : i = 0
        · simp only [hi0, ↓reduceIte] at hspec_i ⊢
          have hsub_eq : span - u = (span - (u + 1)) + 1 := by omega
          constructor
          · rw [hspec_i.1, hacc'_int, hsub_eq, Finset.sum_range_succ']
            simp only [add_zero]
            have hsum_eq : ∑ x ∈ Finset.range (span - (u + 1)), localCorrAtM L T n W₂ z₀ Δ₀ j (u + 1 + x) =
                ∑ x ∈ Finset.range (span - (u + 1)), localCorrAtM L T n W₂ z₀ Δ₀ j (u + (x + 1)) := by
              refine Finset.sum_congr rfl fun x _ => by congr 1; omega
            rw [hsum_eq]; ring
          · rw [hsub_eq, Finset.sum_range_succ']
            simp only [add_zero]
            have hsum_eq : ∑ x ∈ Finset.range (span - (u + 1)),
                (if validM n W₂ Δ₀ j (u + 1 + x) = true then (mOfJU W₂ Δ₀ j (u + 1 + x)).divisors.card else 0) =
                ∑ x ∈ Finset.range (span - (u + 1)),
                (if validM n W₂ Δ₀ j (u + (x + 1)) = true then (mOfJU W₂ Δ₀ j (u + (x + 1))).divisors.card else 0) := by
              refine Finset.sum_congr rfl fun x _ => by
                have : u + 1 + x = u + (x + 1) := by omega
                rw [this]
            rw [← hsum_eq]
            omega
        · simp only [hi0, ↓reduceIte] at hspec_i ⊢
          exact hspec_i
      · -- End of `j`: `u = 2 * Δ₀`, emit `[acc']` and advance to `(j + 1, 0)`
        have hu_eq : u = 2 * Δ₀ := by dsimp only [span] at hu; omega
        have hspan_u : span - u = 1 := by dsimp only [span]; omega
        have hkey_succ : (j - 1) * span + u + 1 = j * span + 0 := by
          rcases j with _ | j'
          · omega
          · simp only [Nat.add_sub_cancel, Nat.succ_mul, add_zero]
            dsimp only [span] at hu_eq ⊢; omega
        have hrem_next : rem = (J - (j + 1)) * span + (span - 0) ∨ (rem = 0 ∧ j = J) := by
          by_cases hj_last : j = J
          · right; refine ⟨by rw [hj_last, Nat.sub_self, zero_mul, zero_add, hspan_u] at hrem_eq; omega, hj_last⟩
          · left
            have hsub : J - j = (J - (j + 1)) + 1 := by omega
            rw [hsub, Nat.add_mul, one_mul, hspan_u] at hrem_eq
            omega
        have hdec_f : decide (u + 1 ≤ Δ₀ + Δ₀) = false := decide_eq_false hu_next
        rw [hscan_split, hstep_sent]
        simp only [hdec_f, Bool.false_eq_true, ↓reduceIte, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        rcases hrem_next with hrem_eq' | ⟨rfl, rfl⟩
        · -- `j < J`, so `rem > 0`
          have hrem_pos : 0 < rem := by dsimp only [span] at hrem_eq'; omega
          have hj1_le : j + 1 ≤ J := by
            by_contra hgt; push Not at hgt
            have : J - j = 0 := by omega
            rw [this, zero_mul, zero_add, hspan_u] at hrem_eq; omega
          have hih := (ih (j + 1) 0 0 (0, 0) rest (fun h => by omega) (fun _ => by
            refine ⟨by omega, hj1_le, by dsimp only [span]; omega, hrem_eq', fun h => by omega, ?_⟩
            have hrv : ValidEOSuffix n W₂ z₀ Δ₀ (j * span + 0) rest := by rw [← hkey_succ]; exact hrest_valid
            simpa [Nat.add_sub_cancel] using hrv)).2 hrem_pos
          dsimp only at hih ⊢
          refine ⟨hih.1, by simp only [List.length_cons, hih.2.1]; omega, fun i hi => ?_⟩
          cases i with
          | zero =>
              simp only [List.getElem_cons_zero, ↓reduceIte, hspan_u, Finset.range_one, Finset.sum_singleton, add_zero]
              exact ⟨hacc'_int, hacc'_le⟩
          | succ i' =>
              simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
              have hi' : i' < (listScanRev scanEvenOddStep (par, ((j + 1, (0, 0)), ((0, 0), []))) rest).2.reverse.length := by
                simp only [List.length_cons] at hi; omega
              have hspec := hih.2.2 i' hi'
              cases i' with
              | zero =>
                  simp only [↓reduceIte, Nat.sub_zero, zero_add] at hspec
                  simpa [localCorrForJ, span, Nat.add_zero] using hspec
              | succ i'' =>
                  simp only [Nat.succ_ne_zero, ↓reduceIte] at hspec
                  have hjeq : j + 1 + (i'' + 1) = j + (i'' + 1 + 1) := by omega
                  rw [hjeq] at hspec
                  exact hspec
        · -- `j = J` and `rem = 0`, so `rest = []`
          have hrest_nil : rest = [] := validEOSuffix_nil_of_end (by
            have hrv : ValidEOSuffix n W₂ z₀ Δ₀ (J * span + 0) rest := by rw [← hkey_succ]; exact hrest_valid
            simpa [add_zero] using hrv)
          rw [hrest_nil]
          simp only [listScanRev, List.reverse_nil, List.length_singleton, Nat.add_sub_cancel_left]
          refine ⟨trivial, trivial, fun i hi => ?_⟩
          have hi0 : i = 0 := by omega
          subst hi0
          simp only [List.getElem_cons_zero, ↓reduceIte, hspan_u, Finset.range_one, Finset.sum_singleton, add_zero]
          exact ⟨hacc'_int, hacc'_le⟩

/-- Top-level pure correctness and accumulator bound for Stage 3 `localCorrectionStream`. -/
theorem localCorrectionStream_spec {L T n W₂ z₀ Δ₀ : ℕ} {primes : List ℕ}
    (h2Δ : 2 * Δ₀ + 1 < W₂)
    (hnodup : primes.Nodup)
    (hpr_iff : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ z₀) :
    let out := localCorrectionStream L T n W₂ Δ₀ primes
    out.length = n / W₂ ∧
    ∀ (i : ℕ) (hi : i < out.length),
      let pr := out[i]
      ((pr.1 : ℤ) - (pr.2 : ℤ) = localCorrForJ L T n W₂ z₀ Δ₀ (i + 1)) ∧
      pr.1 + pr.2 ≤
        ∑ v ∈ Finset.range (2 * Δ₀ + 1),
          (if validM n W₂ Δ₀ (i + 1) v = true then (mOfJU W₂ Δ₀ (i + 1) v).divisors.card else 0) := by
  dsimp only [localCorrectionStream, scanEOInit]
  set J := n / W₂
  set span := 2 * Δ₀ + 1
  have hS := validEOSuffix_zero (n := n) h2Δ hnodup hpr_iff
  by_cases hJ0 : J = 0
  · have hnil : sortedEvenOddRecs n W₂ Δ₀ primes = [] := by
      have : ValidEOSuffix n W₂ z₀ Δ₀ (J * span) (sortedEvenOddRecs n W₂ Δ₀ primes) := by
        simpa [hJ0] using hS
      exact validEOSuffix_nil_of_end this
    rw [hnil]
    simp [listScanRev, hJ0]
  · have hJpos : 1 ≤ J := Nat.pos_of_ne_zero hJ0
    have hrem_pos : 0 < J * span := Nat.mul_pos hJpos (by dsimp only [span]; omega)
    have hspec := (listScanRev_scanEvenOddStep_spec (L := L) (T := T) (z₀ := z₀) h2Δ
      (J * span) 1 0 0 (0, 0) (sortedEvenOddRecs n W₂ Δ₀ primes)
      (fun h => by omega)
      (fun _ => by
        refine ⟨le_rfl, hJpos, by omega, ?_, fun h => by omega, by simpa using hS⟩
        have h1 : (J - 1) * span + span = J * span := by
          rcases J with _ | J'; · omega
          simp [Nat.succ_mul]
        simpa using h1.symm)).2 hrem_pos
    dsimp only at hspec
    refine ⟨by omega, fun i hi => ?_⟩
    have hi' := hspec.2.2 i hi
    cases i with
    | zero =>
        simp only [↓reduceIte, Nat.sub_zero, zero_add] at hi'
        simpa [localCorrForJ, span] using hi'
    | succ i' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hi'
        have heq : 1 + (i' + 1) = i' + 1 + 1 := by omega
        rw [heq] at hi'
        exact hi'

/-! ## Section 2: `FinTM2` Compilation of Stage 3 Sub-Machines -/

section Stage3TM2

attribute [local irreducible] tmNatAdd tmNatSub tmNatLe tmNatDiv tmNatMod tmNatMul tmNatPowMod
  tmBoolNot tmNatIsZeroLocal tmListCons mulTimeBound

/-- Clean bit-length bound on `logApprox L T x` in terms of `W`. -/
lemma natEnc_logApprox_le {L T x W : ℕ} (hW : 4 ≤ W)
    (hT : (natEnc T).length ≤ W) (hx : (natEnc x).length ≤ W) :
    (natEnc (logApprox L T x)).length ≤ 3 * W := by
  have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T x)
  have h2 := natEnc_length_mul_le T (Nat.log 2 x + 1)
  have hlog : Nat.log 2 x ≤ (natEnc x).length := by
    rw [natLog2_eq_natEnc_length_sub_one]; omega
  have h3 := natEnc_length_le_self (Nat.log 2 x + 1)
  omega

/-- Bit-length bound on `logApprox L T x` sum over at most `W` primes. -/
lemma natEnc_fSum_le {T W fSum : ℕ} (hW : 4 ≤ W)
    (hT : (natEnc T).length ≤ W) (hf : fSum ≤ W * (T * (W + 1))) :
    (natEnc fSum).length ≤ 4 * W := by
  have h1 := natEnc_length_mono hf
  have h2 := natEnc_length_mul_le W (T * (W + 1))
  have h3 := natEnc_length_mul_le T (W + 1)
  have hWlen := natEnc_length_le_self W
  have hW1len := natEnc_length_le_self (W + 1)
  omega

/-! ### 2.1 `tmMapLogApprox`: `((L, T), ps) ↦ ps.map (fun p => (p, logApprox L T p))` -/

private noncomputable def tmMapLogApproxStep (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc natEnc) (pairBitEnc (listBitEnc nat2Enc) nat2Enc) mapLogApproxStep :=
  let mState := TM2Spec.fst nat2Enc natEnc
  let mL := TM2Spec.comp mState (TM2Spec.fst natEnc natEnc)
  let mT := TM2Spec.comp mState (TM2Spec.snd natEnc natEnc)
  let mP := TM2Spec.snd nat2Enc natEnc
  let mF := TM2Spec.comp (TM2Spec.pair mL (TM2Spec.pair mT mP)) (tmLogApprox M)
  let mOut := TM2Spec.comp (TM2Spec.pair mP mF) (tmSingleton nat2Enc)
  let m := TM2Spec.pair mOut mState
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmMapLogApproxStep_cost (M : MulSpec) (a : (ℕ × ℕ) × ℕ) {W : ℕ}
    (hW : 4 ≤ W) (hL : a.1.1 + 1 ≤ W) (hT : (natEnc a.1.2).length + 1 ≤ W)
    (hP : (natEnc a.2).length + 1 ≤ W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmMapLogApproxStep M).timeOf a ≤ 2 * 10 ^ 24 * U ∧
    (tmMapLogApproxStep M).spaceOf a ≤ 30000 * MS + 3 * 10 ^ 10 * W ^ 2 := by
  rcases a with ⟨⟨L, T⟩, p⟩
  dsimp only at hL hT hP ⊢
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hW_U : W ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    have h2 : W ≤ W ^ 2 := by nlinarith only [hW]
    have h3 : W ^ 2 ≤ U := by dsimp only [U]; nlinarith only [h1]
    omega
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hStL : (nat2Enc (L, T)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat2Enc natEnc ((L, T), p)).length ≤ 10 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hF_L : (natEnc (logApprox L T p)).length ≤ 3 * W := natEnc_logApprox_le hW (by omega) (by omega)
  have hWlog : max L (max (natEnc T).length (natEnc p).length) + 1 ≤ W := by omega
  have hLog : (tmLogApprox M).timeOf (L, (T, p)) ≤ 10 ^ 23 * U ∧
      (tmLogApprox M).spaceOf (L, (T, p)) ≤ 10000 * MS + 10 ^ 10 * W ^ 2 := by
    set Wl := max L (max (natEnc T).length (natEnc p).length) + 1
    have ht0 := tmLogApprox_timeOf_le M (L, (T, p))
    have hs0 := tmLogApprox_spaceOf_le M (L, (T, p))
    dsimp only at ht0 hs0
    have hWl2 : Wl ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWlog 2
    have hMm : mulTimeBound M (10 * Wl + 60) ≤ M0 := mulTimeBound_mono M (by omega)
    have hMSm : mulSpace M (10 * Wl + 60) ≤ MS := mulSpace_mono M (by omega)
    have hUt : Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2) ≤ U :=
      Nat.mul_le_mul hWl2 (Nat.add_le_add hMm hWl2)
    constructor
    · calc (tmLogApprox M).timeOf (L, (T, p))
          ≤ 10 ^ 23 * Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2) := ht0
        _ = 10 ^ 23 * (Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2)) := by ring
        _ ≤ 10 ^ 23 * U := Nat.mul_le_mul_left _ hUt
    · calc (tmLogApprox M).spaceOf (L, (T, p))
          ≤ 10000 * mulSpace M (10 * Wl + 60) + 10 ^ 10 * Wl ^ 2 := hs0
        _ ≤ 10000 * MS + 10 ^ 10 * W ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hMSm) (Nat.mul_le_mul_left _ hWl2)
  have hSt := fst_cost nat2Enc natEnc ((L, T), p) (l := 6 * W) (by dsimp only; omega)
  have hP0 := snd_cost nat2Enc natEnc ((L, T), p) (l := 6 * W) (by dsimp only; omega)
  have hStL' : (pairBitEnc natEnc natEnc (L, T)).length ≤ 4 * W := hStL
  have hL0 := comp_cost _ (TM2Spec.fst natEnc natEnc) ((L, T), p) hSt
    (fst_cost natEnc natEnc (L, T) (l := 3 * W) (by dsimp only; omega)) (l := 16 * W)
    (by dsimp only; omega) (t := 600 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hT0 := comp_cost _ (TM2Spec.snd natEnc natEnc) ((L, T), p) hSt
    (snd_cost natEnc natEnc (L, T) (l := 3 * W) (by dsimp only; omega)) (l := 16 * W)
    (by dsimp only; omega) (t := 600 * W) (by omega) (s := 200 * W) (by omega) (by omega)
  have hTP := pair_cost _ _ ((L, T), p) hT0 hP0 (l := 16 * W)
    (by dsimp only; omega) (t := 2000 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hLTP := pair_cost _ _ ((L, T), p) hL0 hTP (l := 20 * W)
    (by rw [nat2Enc_length]; dsimp only; omega) (t := 6000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hF := comp_cost _ (tmLogApprox M) ((L, T), p) hLTP hLog (l := 25 * W)
    (by rw [nat3Enc_length]; dsimp only; omega)
    (t := 21 * 10 ^ 22 * U) (by nlinarith only [hW_U, hW])
    (s := 12000 * MS + 11 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW])
    (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hPF := pair_cost _ _ ((L, T), p) hP0 hF (l := 20 * W) (by dsimp only; omega)
    (t := 45 * 10 ^ 22 * U) (by nlinarith only [hW_U, hW])
    (s := 14000 * MS + 12 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW])
    (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hSing := tmSingleton_cost nat2Enc (p, logApprox L T p)
  have hPF_L : (nat2Enc (p, logApprox L T p)).length ≤ 6 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hOutL : (listBitEnc nat2Enc [(p, logApprox L T p)]).length ≤ 14 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hSing' : (tmSingleton nat2Enc).timeOf (p, logApprox L T p) ≤ 600 * W ∧
      (tmSingleton nat2Enc).spaceOf (p, logApprox L T p) ≤ 250 * W := ⟨by omega, by omega⟩
  have hOut := comp_cost _ (tmSingleton nat2Enc) ((L, T), p) hPF hSing' (l := 35 * W)
    (by dsimp only; omega)
    (t := 92 * 10 ^ 22 * U) (by nlinarith only [hW_U, hW])
    (s := 16000 * MS + 14 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW])
    (by linarith [Nat.zero_le MS, hW_W2, hW])
  dsimp only [tmMapLogApproxStep, TM2Spec.weaken]
  have hRes := pair_cost _ _ ((L, T), p) hOut hSt (l := 35 * W)
    (by dsimp only; omega)
    (t := 2 * 10 ^ 24 * U) (by nlinarith only [hW_U, hW])
    (s := 30000 * MS + 3 * 10 ^ 10 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW])
    (by linarith [Nat.zero_le MS, hW_W2, hW])
  exact hRes

attribute [irreducible] tmMapLogApproxStep

private noncomputable def tmMapLogApprox (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc)) (listBitEnc nat2Enc)
      (fun a => a.2.map (fun p => (p, logApprox a.1.1 a.1.2 p))) :=
  let mScan := tmListScanStream (tmMapLogApproxStep M)
  let mOut := TM2Spec.comp mScan (TM2Spec.snd nat2Enc (listBitEnc nat2Enc))
  let m := TM2Spec.comp mOut (tmListReverse nat2Enc)
  m.weaken (fun a => (listScanRev_mapLogApproxStep a.1.1 a.1.2 a.2).2)
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmMapLogApprox_cost (M : MulSpec) (a : (ℕ × ℕ) × List ℕ) {W : ℕ}
    (hW : 4 ≤ W) (hL : a.1.1 + 1 ≤ W) (hT : (natEnc a.1.2).length + 1 ≤ W)
    (hP : ∀ p ∈ a.2, (natEnc p).length + 1 ≤ W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmMapLogApprox M).timeOf a ≤ 2 * 10 ^ 25 * (a.2.length + 1) * U ∧
    (tmMapLogApprox M).spaceOf a ≤ 40000 * MS + 4 * 10 ^ 10 * W ^ 2 + 1000 * (a.2.length + 1) * W := by
  rcases a with ⟨⟨L, T⟩, ps⟩
  dsimp only at hL hT hP ⊢
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hW_U : W ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    have h2 : W ≤ W ^ 2 := by nlinarith only [hW]
    have h3 : W ^ 2 ≤ U := by dsimp only [U]; nlinarith only [h1]
    omega
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  set PW := ps.length * W
  have hPW1 : (ps.length + 1) * W = PW + W := by dsimp only [PW]; ring
  have hStL : (nat2Enc (L, T)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hPsL : (listBitEnc natEnc ps).length ≤ 3 * PW := by
    have h1 := listBitEnc_length_le_mul natEnc (W := W) (fun p hp => by have := hP p hp; omega)
    have h2 : ps.length * (2 * W + 2) ≤ 3 * PW := by dsimp only [PW]; nlinarith only [hW]
    omega
  have hInL : (pairBitEnc nat2Enc (listBitEnc natEnc) ((L, T), ps)).length ≤ 10 * W + 4 * PW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hSpec := listScanRev_mapLogApproxStep L T ps
  set revOut := (listScanRev mapLogApproxStep (L, T) ps).2
  set fwdOut := ps.map (fun p => (p, logApprox L T p))
  have hRev_eq : revOut.reverse = fwdOut := hSpec.2
  have hFwd_len : fwdOut.length = ps.length := List.length_map ..
  have hRev_len : revOut.length = ps.length := by rw [← List.length_reverse, hRev_eq, hFwd_len]
  have hFwdL : (listBitEnc nat2Enc fwdOut).length ≤ 14 * PW := by
    have hmem : ∀ r ∈ fwdOut, (nat2Enc r).length ≤ 6 * W := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      have hpW := hP p hp
      have hfW : (natEnc (logApprox L T p)).length ≤ 3 * W :=
        natEnc_logApprox_le (L := L) (T := T) (x := p) hW (by omega) (by omega)
      rw [nat2Enc_length]; dsimp only; omega
    have h1 := listBitEnc_length_le_mul nat2Enc hmem
    rw [hFwd_len] at h1
    have h2 : ps.length * (2 * (6 * W) + 2) ≤ 14 * PW := by dsimp only [PW]; nlinarith only [hW]
    omega
  have hRevL : (listBitEnc nat2Enc revOut).length ≤ 14 * PW := by
    rw [← listBitEnc_reverse_length, hRev_eq]; exact hFwdL
  have hScanT : listScanTime nat2Enc natEnc nat2Enc mapLogApproxStep
      (tmMapLogApproxStep M).timeOf (L, T) ps ≤ 42 * 10 ^ 23 * ps.length * U := by
    have hadd := listScanTime_le_additive_mem nat2Enc natEnc nat2Enc mapLogApproxStep
      (tmMapLogApproxStep M).timeOf (fun s => s = (L, T)) (fun p => (natEnc p).length + 1 ≤ W)
      (42 * 10 ^ 23 * U) 0
      (fun s p hs hp => by
        subst hs
        have hst := tmMapLogApproxStep_cost M ((L, T), p) hW hL hT hp
        dsimp only at hst
        have hfL : (natEnc (logApprox L T p)).length ≤ 3 * W :=
          natEnc_logApprox_le (L := L) (T := T) (x := p) hW (by omega) (by omega)
        have hout1 : (listBitEnc nat2Enc [(p, logApprox L T p)]).length ≤ 14 * W := by
          rw [listBitEnc_cons_length, nat2Enc_length]; dsimp only [listBitEnc]; simp only [List.length_nil]; omega
        refine ⟨rfl, ?_⟩
        have hst1 : (tmMapLogApproxStep M).timeOf ((L, T), p) ≤ 2 * 10 ^ 24 * U := hst.1
        dsimp only [mapLogApproxStep]
        nlinarith only [hst1, hStL, hp, hout1, hW_U, hW])
      ps (L, T) rfl hP
    have hmul : ps.length * (42 * 10 ^ 23 * U) + 0 * (listScanRev mapLogApproxStep (L, T) ps).2.length =
        42 * 10 ^ 23 * ps.length * U := by ring
    omega
  have hScanS : listScanSpace nat2Enc natEnc nat2Enc mapLogApproxStep
      (tmMapLogApproxStep M).spaceOf (L, T) ps ≤ 30000 * MS + 31 * 10 ^ 9 * W ^ 2 := by
    refine listScanSpace_le_mem nat2Enc natEnc nat2Enc mapLogApproxStep
      (tmMapLogApproxStep M).spaceOf (fun s => s = (L, T)) (fun p => (natEnc p).length + 1 ≤ W)
      (30000 * MS + 31 * 10 ^ 9 * W ^ 2)
      (fun s hs => by subst hs; linarith [Nat.zero_le MS, hStL, hW_W2, hW])
      (fun s p hs hp => by
        subst hs
        have hst := tmMapLogApproxStep_cost M ((L, T), p) hW hL hT hp
        dsimp only at hst
        have hfL : (natEnc (logApprox L T p)).length ≤ 3 * W :=
          natEnc_logApprox_le (L := L) (T := T) (x := p) hW (by omega) (by omega)
        have hout1 : (listBitEnc nat2Enc [(p, logApprox L T p)]).length ≤ 14 * W := by
          rw [listBitEnc_cons_length, nat2Enc_length]; dsimp only [listBitEnc]; simp only [List.length_nil]; omega
        refine ⟨rfl, by dsimp only [MS]; linarith [hst.2, Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW], ?_⟩
        dsimp only [mapLogApproxStep]
        linarith [Nat.zero_le MS, hStL, hp, hout1, hW_W2, hW])
      ps (L, T) rfl hP
  have hPW_le : PW ≤ (ps.length + 1) * U := by
    calc PW = ps.length * W := rfl
      _ ≤ (ps.length + 1) * W := Nat.mul_le_mul_right W (by omega)
      _ ≤ (ps.length + 1) * U := Nat.mul_le_mul_left _ hW_U
  have hScan : (tmListScanStream (tmMapLogApproxStep M)).timeOf ((L, T), ps) ≤
      44 * 10 ^ 23 * (ps.length + 1) * U ∧
      (tmListScanStream (tmMapLogApproxStep M)).spaceOf ((L, T), ps) ≤
      30000 * MS + 32 * 10 ^ 9 * W ^ 2 + 50 * (ps.length + 1) * W := by
    have ht0 := tmListScanStream_timeOf_le (tmMapLogApproxStep M) ((L, T), ps)
    have hs0 := tmListScanStream_spaceOf_le (tmMapLogApproxStep M) ((L, T), ps)
    dsimp only at ht0 hs0
    rw [hSpec.1] at ht0 hs0
    have hpsU : ps.length * U ≤ (ps.length + 1) * U := Nat.mul_le_mul_right U (by omega)
    constructor
    · nlinarith only [ht0, hStL, hPsL, hScanT, hPW_le, hW_U, hpsU, hW]
    · linarith [hs0, hStL, hPsL, hRevL, hScanS, hPW1, hW_W2, Nat.zero_le MS, Nat.zero_le PW, hW]
  have hMidL : (pairBitEnc nat2Enc (listBitEnc nat2Enc) (listScanRev mapLogApproxStep (L, T) ps)).length ≤
      10 * W + 14 * PW := by
    rw [pairBitEnc_length, hSpec.1]; change 2 * (nat2Enc (L, T)).length + 2 + (listBitEnc nat2Enc revOut).length ≤ _; omega
  have hSnd := snd_cost nat2Enc (listBitEnc nat2Enc) (listScanRev mapLogApproxStep (L, T) ps)
    (l := 5 * W + 14 * PW) (by rw [hSpec.1]; change (nat2Enc (L, T)).length + (listBitEnc nat2Enc revOut).length + 1 ≤ _; omega)
  have hOut := comp_cost _ (TM2Spec.snd nat2Enc (listBitEnc nat2Enc)) ((L, T), ps) hScan hSnd
    (l := 25 * W + 35 * PW)
    (by dsimp only; change (pairBitEnc nat2Enc (listBitEnc natEnc) ((L, T), ps)).length +
          (pairBitEnc nat2Enc (listBitEnc nat2Enc) (listScanRev mapLogApproxStep (L, T) ps)).length +
          (listBitEnc nat2Enc revOut).length + 1 ≤ _; omega)
    (t := 90 * 10 ^ 23 * (ps.length + 1) * U)
    (by nlinarith only [hPW_le, hW_U, hW])
    (s := 32000 * MS + 35 * 10 ^ 9 * W ^ 2 + 400 * (ps.length + 1) * W)
    (by linarith [hPW1, hW_W2, Nat.zero_le MS, Nat.zero_le PW, hW])
    (by linarith [hPW1, hW_W2, Nat.zero_le MS, Nat.zero_le PW, hW])
  have hRevM : (tmListReverse nat2Enc).timeOf revOut ≤ 120 * PW + 10 * W ∧
      (tmListReverse nat2Enc).spaceOf revOut ≤ 50 * PW + 10 * W := by
    have ht := tmListReverse_timeOf_le nat2Enc revOut
    have hs := tmListReverse_spaceOf_le nat2Enc revOut
    exact ⟨by omega, by omega⟩
  dsimp only [tmMapLogApprox, TM2Spec.weaken]
  exact comp_cost _ (tmListReverse nat2Enc) ((L, T), ps) hOut hRevM
    (l := 15 * W + 35 * PW)
    (by change _ + (listBitEnc nat2Enc revOut).length + (listBitEnc nat2Enc revOut.reverse).length + 1 ≤ _
        rw [hRev_eq]; omega)
    (t := 2 * 10 ^ 25 * (ps.length + 1) * U)
    (by nlinarith only [hPW_le, hW_U, hW])
    (s := 40000 * MS + 4 * 10 ^ 10 * W ^ 2 + 1000 * (ps.length + 1) * W)
    (by linarith [hPW1, hW_W2, Nat.zero_le MS, Nat.zero_le PW, hW])
    (by linarith [hPW1, hW_W2, Nat.zero_le MS, Nat.zero_le PW, hW])

attribute [irreducible] tmMapLogApprox

/-! ### 2.2 `tmDupDivList` & `tmExpandSqfreeDivs`: List-Doubling Squarefree Divisor Expansion -/

private noncomputable def tmDupDivStep (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc divEntryEnc) (pairBitEnc (listBitEnc divEntryEnc) nat2Enc) dupDivStep :=
  let mPF := TM2Spec.fst nat2Enc divEntryEnc
  let mE := TM2Spec.snd nat2Enc divEntryEnc
  let mP := TM2Spec.comp mPF (TM2Spec.fst natEnc natEnc)
  let mFP := TM2Spec.comp mPF (TM2Spec.snd natEnc natEnc)
  let mD := TM2Spec.comp mE (TM2Spec.fst natEnc (pairBitEnc boolBitEnc natEnc))
  let mB := TM2Spec.comp (TM2Spec.comp mE (TM2Spec.snd natEnc (pairBitEnc boolBitEnc natEnc)))
    (TM2Spec.fst boolBitEnc natEnc)
  let mFS := TM2Spec.comp (TM2Spec.comp mE (TM2Spec.snd natEnc (pairBitEnc boolBitEnc natEnc)))
    (TM2Spec.snd boolBitEnc natEnc)
  let mD' := TM2Spec.comp (TM2Spec.pair mD mP) (tmNatMul M)
  let mB' := TM2Spec.comp mB tmBoolNot
  let mFS' := TM2Spec.comp (TM2Spec.pair mFS mFP) tmNatAdd
  let mE' := TM2Spec.pair mD' (TM2Spec.pair mB' mFS')
  let mOut := TM2Spec.comp mE' (tmSingleton divEntryEnc)
  let m := TM2Spec.pair mOut mPF
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDupDivStep_cost (M : MulSpec) (a : (ℕ × ℕ) × (ℕ × (Bool × ℕ))) {W : ℕ}
    (hW : 4 ≤ W) (hP : (natEnc a.1.1).length ≤ W) (hFP : (natEnc a.1.2).length ≤ 4 * W)
    (hD : (natEnc a.2.1).length ≤ W) (hFS : (natEnc a.2.2.2).length ≤ 4 * W) :
    (tmDupDivStep M).timeOf a ≤ 1000 * mulTimeBound M (10 * W) + 2 * 10 ^ 6 * W ∧
    (tmDupDivStep M).spaceOf a ≤ 50 * mulSpace M (10 * W) + 20000 * W := by
  rcases a with ⟨⟨p, fp⟩, ⟨d, ⟨b, fs⟩⟩⟩
  dsimp only at hP hFP hD hFS ⊢
  set M0 := mulTimeBound M (10 * W)
  set MS := mulSpace M (10 * W)
  have hPF_L : (nat2Enc (p, fp)).length ≤ 7 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hE_L : (divEntryEnc (d, (b, fs))).length ≤ 8 * W := by rw [divEntryEnc_length]; dsimp only; omega
  have hBFS_L : (pairBitEnc boolBitEnc natEnc (b, fs)).length ≤ 6 * W := by
    rw [pairBitEnc_length]; dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega
  have hInL : (pairBitEnc nat2Enc divEntryEnc ((p, fp), (d, (b, fs)))).length ≤ 25 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hD'L : (natEnc (d * p)).length ≤ 3 * W := le_trans (natEnc_length_mul_le d p) (by omega)
  have hFS'L : (natEnc (fs + fp)).length ≤ 5 * W := le_trans (natEnc_length_add_le fs fp) (by omega)
  have hB'L : (boolBitEnc (!b)).length = 1 := rfl
  have hE'L : (divEntryEnc (d * p, (!b, fs + fp))).length ≤ 13 * W := by
    rw [divEntryEnc_length]; dsimp only; omega
  have hOutL : (listBitEnc divEntryEnc [(d * p, (!b, fs + fp))]).length ≤ 28 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hPF_L' : (pairBitEnc natEnc natEnc (p, fp)).length ≤ 7 * W := hPF_L
  have hE_L' : (pairBitEnc natEnc (pairBitEnc boolBitEnc natEnc) (d, (b, fs))).length ≤ 8 * W := hE_L
  have hPF := fst_cost nat2Enc divEntryEnc ((p, fp), (d, (b, fs))) (l := 16 * W) (by dsimp only; omega)
  have hE := snd_cost nat2Enc divEntryEnc ((p, fp), (d, (b, fs))) (l := 16 * W) (by dsimp only; omega)
  have hP0 := comp_cost _ (TM2Spec.fst natEnc natEnc) _ hPF
    (fst_cost natEnc natEnc (p, fp) (l := 6 * W) (by dsimp only; omega)) (l := 35 * W)
    (by dsimp only; omega) (t := 1500 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hFP0 := comp_cost _ (TM2Spec.snd natEnc natEnc) _ hPF
    (snd_cost natEnc natEnc (p, fp) (l := 6 * W) (by dsimp only; omega)) (l := 38 * W)
    (by dsimp only; omega) (t := 1500 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hD0 := comp_cost _ (TM2Spec.fst natEnc (pairBitEnc boolBitEnc natEnc)) _ hE
    (fst_cost natEnc (pairBitEnc boolBitEnc natEnc) (d, (b, fs)) (l := 8 * W) (by dsimp only; omega)) (l := 36 * W)
    (by dsimp only; omega) (t := 1500 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hBFS0 := comp_cost _ (TM2Spec.snd natEnc (pairBitEnc boolBitEnc natEnc)) _ hE
    (snd_cost natEnc (pairBitEnc boolBitEnc natEnc) (d, (b, fs)) (l := 8 * W) (by dsimp only; omega)) (l := 40 * W)
    (by dsimp only; omega) (t := 1500 * W) (by omega) (s := 300 * W) (by omega) (by omega)
  have hB0 := comp_cost _ (TM2Spec.fst boolBitEnc natEnc) _ hBFS0
    (fst_cost boolBitEnc natEnc (b, fs) (l := 6 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 35 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 4000 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hFS0 := comp_cost _ (TM2Spec.snd boolBitEnc natEnc) _ hBFS0
    (snd_cost boolBitEnc natEnc (b, fs) (l := 6 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 38 * W) (by dsimp only; omega) (t := 4000 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hDP := pair_cost _ _ _ hD0 hP0 (l := 30 * W) (by dsimp only; omega)
    (t := 7000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hMul : (tmNatMul M).timeOf (d, p) ≤ 25 * M0 + 1000 * W ∧
      (tmNatMul M).spaceOf (d, p) ≤ 8 * MS + 1000 * W := by
    have ht := tmNatMul_timeOf_le M (d, p); dsimp only at ht
    have hs := tmNatMul_spaceOf_le M (d, p); dsimp only at hs
    have hMle := le_mulTimeBound M (n := (natEnc d).length + (natEnc p).length) (k := 10 * W) (by omega)
    have hMSle := le_mulSpace M (n := (natEnc d).length + (natEnc p).length) (k := 10 * W) (by omega)
    exact ⟨by omega, by omega⟩
  have hD' := comp_cost _ (tmNatMul M) _ hDP hMul (l := 35 * W) (by rw [nat2Enc_length]; dsimp only; omega)
    (t := 60 * M0 + 20000 * W) (by omega)
    (s := 10 * MS + 2500 * W) (by omega) (by omega)
  have hB' := comp_cost _ tmBoolNot _ hB0 ⟨tmBoolNot_timeOf_le b, tmBoolNot_spaceOf_le b⟩ (l := 30 * W)
    (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 10000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hFSFP := pair_cost _ _ _ hFS0 hFP0 (l := 38 * W) (by dsimp only; omega)
    (t := 13000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hAdd : tmNatAdd.timeOf (fs, fp) ≤ 600 * W ∧ tmNatAdd.spaceOf (fs, fp) ≤ 300 * W := by
    have ht := tmNatAdd_timeOf_le (fs, fp); have hs := tmNatAdd_spaceOf_le (fs, fp)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hFS' := comp_cost _ tmNatAdd _ hFSFP hAdd (l := 45 * W) (by rw [nat2Enc_length]; dsimp only; omega)
    (t := 30000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hBFS' := pair_cost _ _ _ hB' hFS' (l := 35 * W)
    (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 90000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hE' := pair_cost _ _ _ hD' hBFS' (l := 40 * W)
    (by dsimp only; rw [pairBitEnc_length boolBitEnc natEnc]; dsimp only; rw [hB'L]; omega)
    (t := 150 * M0 + 250000 * W) (by omega)
    (s := 15 * MS + 6000 * W) (by omega) (by omega)
  have hSing := tmSingleton_cost divEntryEnc (d * p, (!b, fs + fp))
  have hSing' : (tmSingleton divEntryEnc).timeOf (d * p, (!b, fs + fp)) ≤ 1200 * W ∧
      (tmSingleton divEntryEnc).spaceOf (d * p, (!b, fs + fp)) ≤ 500 * W := ⟨by omega, by omega⟩
  have hOut := comp_cost _ (tmSingleton divEntryEnc) _ hE' hSing' (l := 70 * W) (by dsimp only; omega)
    (t := 350 * M0 + 600000 * W) (by omega)
    (s := 20 * MS + 10000 * W) (by omega) (by omega)
  dsimp only [tmDupDivStep, TM2Spec.weaken]
  exact pair_cost _ _ _ hOut hPF (l := 70 * W) (by dsimp only; omega)
    (t := 1000 * M0 + 2 * 10 ^ 6 * W) (by omega)
    (s := 50 * MS + 20000 * W) (by omega) (by omega)

attribute [irreducible] tmDupDivStep

private noncomputable def tmDupDivList (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc divEntryEnc)) (listBitEnc divEntryEnc)
      (fun a => a.2.map (fun e => (e.1 * a.1.1, (!e.2.1, e.2.2 + a.1.2)))) :=
  let mScan := tmListScanStream (tmDupDivStep M)
  let mOut := TM2Spec.comp mScan (TM2Spec.snd nat2Enc (listBitEnc divEntryEnc))
  let m := TM2Spec.comp mOut (tmListReverse divEntryEnc)
  m.weaken (fun a => (listScanRev_dupDivStep a.1 a.2).2)
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDupDivList_cost (M : MulSpec) (a : (ℕ × ℕ) × List (ℕ × (Bool × ℕ))) {W : ℕ}
    (hW : 4 ≤ W) (hP : (natEnc a.1.1).length ≤ W) (hFP : (natEnc a.1.2).length ≤ 4 * W)
    (hD : ∀ e ∈ a.2, (natEnc e.1).length ≤ W ∧ (natEnc e.2.2).length ≤ 4 * W) :
    (tmDupDivList M).timeOf a ≤ 2 * 10 ^ 4 * (a.2.length + 1) * (mulTimeBound M (10 * W) + 10 ^ 3 * W) ∧
    (tmDupDivList M).spaceOf a ≤ 100 * mulSpace M (10 * W) + 40000 * W + 1000 * (a.2.length + 1) * W := by
  rcases a with ⟨⟨p, fp⟩, divs⟩
  dsimp only at hP hFP hD ⊢
  set M0 := mulTimeBound M (10 * W)
  set MS := mulSpace M (10 * W)
  set DW := divs.length * W
  have hDW1 : (divs.length + 1) * W = DW + W := by dsimp only [DW]; ring
  have hPF_L : (nat2Enc (p, fp)).length ≤ 7 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hDivsL : (listBitEnc divEntryEnc divs).length ≤ 18 * DW := by
    have hmem : ∀ e ∈ divs, (divEntryEnc e).length ≤ 8 * W := fun e he => by
      have := hD e he; rw [divEntryEnc_length]; omega
    have h1 := listBitEnc_length_le_mul divEntryEnc hmem
    have h2 : divs.length * (2 * (8 * W) + 2) ≤ 18 * DW := by dsimp only [DW]; nlinarith only [hW]
    omega
  have hInL : (pairBitEnc nat2Enc (listBitEnc divEntryEnc) ((p, fp), divs)).length ≤
      16 * W + 18 * DW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hSpec := listScanRev_dupDivStep (p, fp) divs
  set revOut := (listScanRev dupDivStep (p, fp) divs).2
  set fwdOut := divs.map (fun e => (e.1 * p, (!e.2.1, e.2.2 + fp)))
  have hRev_eq : revOut.reverse = fwdOut := hSpec.2
  have hFwd_len : fwdOut.length = divs.length := List.length_map ..
  have hFwdL : (listBitEnc divEntryEnc fwdOut).length ≤ 28 * DW := by
    have hmem : ∀ e ∈ fwdOut, (divEntryEnc e).length ≤ 13 * W := by
      intro e he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      have := hD e0 he0
      have hd' := natEnc_length_mul_le e0.1 p
      have hfs' := natEnc_length_add_le e0.2.2 fp
      rw [divEntryEnc_length]; dsimp only; omega
    have h1 := listBitEnc_length_le_mul divEntryEnc hmem
    rw [hFwd_len] at h1
    have h2 : divs.length * (2 * (13 * W) + 2) ≤ 28 * DW := by dsimp only [DW]; nlinarith only [hW]
    omega
  have hRevL : (listBitEnc divEntryEnc revOut).length ≤ 28 * DW := by
    rw [← listBitEnc_reverse_length, hRev_eq]; exact hFwdL
  have hScanT : listScanTime nat2Enc divEntryEnc divEntryEnc dupDivStep
      (tmDupDivStep M).timeOf (p, fp) divs ≤ divs.length * (4100 * M0 + 41 * 10 ^ 5 * W) := by
    have hadd := listScanTime_le_additive_mem nat2Enc divEntryEnc divEntryEnc dupDivStep
      (tmDupDivStep M).timeOf (fun s => s = (p, fp))
      (fun e => (natEnc e.1).length ≤ W ∧ (natEnc e.2.2).length ≤ 4 * W)
      (4100 * M0 + 41 * 10 ^ 5 * W) 0
      (fun s e hs he => by
        subst hs
        have hst := tmDupDivStep_cost M ((p, fp), e) hW hP hFP he.1 he.2
        have heL : (divEntryEnc e).length ≤ 8 * W := by rw [divEntryEnc_length]; omega
        have hd' := natEnc_length_mul_le e.1 p
        have hfs' := natEnc_length_add_le e.2.2 fp
        have hout1 : (listBitEnc divEntryEnc [(e.1 * p, (!e.2.1, e.2.2 + fp))]).length ≤ 28 * W := by
          rw [listBitEnc_cons_length, divEntryEnc_length]; dsimp only [listBitEnc]
          simp only [List.length_nil]; omega
        refine ⟨rfl, ?_⟩
        dsimp only [dupDivStep]
        omega)
      divs (p, fp) rfl hD
    omega
  have hScanS : listScanSpace nat2Enc divEntryEnc divEntryEnc dupDivStep
      (tmDupDivStep M).spaceOf (p, fp) divs ≤ 50 * MS + 25000 * W := by
    refine listScanSpace_le_mem nat2Enc divEntryEnc divEntryEnc dupDivStep
      (tmDupDivStep M).spaceOf (fun s => s = (p, fp))
      (fun e => (natEnc e.1).length ≤ W ∧ (natEnc e.2.2).length ≤ 4 * W)
      (50 * MS + 25000 * W)
      (fun s hs => by subst hs; omega)
      (fun s e hs he => by
        subst hs
        have hst := tmDupDivStep_cost M ((p, fp), e) hW hP hFP he.1 he.2
        have heL : (divEntryEnc e).length ≤ 8 * W := by rw [divEntryEnc_length]; omega
        have hd' := natEnc_length_mul_le e.1 p
        have hfs' := natEnc_length_add_le e.2.2 fp
        have hout1 : (listBitEnc divEntryEnc [(e.1 * p, (!e.2.1, e.2.2 + fp))]).length ≤ 28 * W := by
          rw [listBitEnc_cons_length, divEntryEnc_length]; dsimp only [listBitEnc]
          simp only [List.length_nil]; omega
        refine ⟨rfl, by omega, ?_⟩
        dsimp only [dupDivStep]
        omega)
      divs (p, fp) rfl hD
  have hScan : (tmListScanStream (tmDupDivStep M)).timeOf ((p, fp), divs) ≤
      4200 * (divs.length + 1) * (M0 + 10 ^ 3 * W) ∧
      (tmListScanStream (tmDupDivStep M)).spaceOf ((p, fp), divs) ≤
      60 * MS + 26000 * W + 100 * (divs.length + 1) * W := by
    have ht0 := tmListScanStream_timeOf_le (tmDupDivStep M) ((p, fp), divs)
    have hs0 := tmListScanStream_spaceOf_le (tmDupDivStep M) ((p, fp), divs)
    dsimp only at ht0 hs0
    rw [hSpec.1] at ht0 hs0
    constructor
    · have h1 : divs.length * (4100 * M0 + 41 * 10 ^ 5 * W) =
          4100 * (divs.length * (M0 + 10 ^ 3 * W)) := by ring
      have h2 : divs.length * (M0 + 10 ^ 3 * W) ≤ (divs.length + 1) * (M0 + 10 ^ 3 * W) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : (divs.length + 1) * W ≤ (divs.length + 1) * (M0 + 10 ^ 3 * W) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith only [ht0, hPF_L, hDivsL, hScanT, h1, h2, h3, hDW1, hW]
    · linarith [hs0, hPF_L, hDivsL, hRevL, hScanS, hDW1, Nat.zero_le MS, Nat.zero_le DW, hW]
  have hMidL : (pairBitEnc nat2Enc (listBitEnc divEntryEnc) (listScanRev dupDivStep (p, fp) divs)).length ≤
      16 * W + 28 * DW := by
    rw [pairBitEnc_length, hSpec.1]; change 2 * (nat2Enc (p, fp)).length + 2 + (listBitEnc divEntryEnc revOut).length ≤ _; omega
  have hSnd := snd_cost nat2Enc (listBitEnc divEntryEnc) (listScanRev dupDivStep (p, fp) divs)
    (l := 10 * W + 28 * DW) (by rw [hSpec.1]; change (nat2Enc (p, fp)).length + (listBitEnc divEntryEnc revOut).length + 1 ≤ _; omega)
  have hOut := comp_cost _ (TM2Spec.snd nat2Enc (listBitEnc divEntryEnc)) ((p, fp), divs) hScan hSnd
    (l := 40 * W + 80 * DW)
    (by dsimp only; change (pairBitEnc nat2Enc (listBitEnc divEntryEnc) ((p, fp), divs)).length +
          (pairBitEnc nat2Enc (listBitEnc divEntryEnc) (listScanRev dupDivStep (p, fp) divs)).length +
          (listBitEnc divEntryEnc revOut).length + 1 ≤ _; omega)
    (t := 9000 * (divs.length + 1) * (M0 + 10 ^ 3 * W))
    (by have h3 : (divs.length + 1) * W ≤ (divs.length + 1) * (M0 + 10 ^ 3 * W) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith only [h3, hDW1, hW])
    (s := 70 * MS + 30000 * W + 500 * (divs.length + 1) * W)
    (by linarith [hDW1, Nat.zero_le MS, Nat.zero_le DW, hW])
    (by linarith [hDW1, Nat.zero_le MS, Nat.zero_le DW, hW])
  have hRevM : (tmListReverse divEntryEnc).timeOf revOut ≤ 250 * DW + 10 * W ∧
      (tmListReverse divEntryEnc).spaceOf revOut ≤ 100 * DW + 10 * W := by
    have ht := tmListReverse_timeOf_le divEntryEnc revOut
    have hs := tmListReverse_spaceOf_le divEntryEnc revOut
    exact ⟨by omega, by omega⟩
  dsimp only [tmDupDivList, TM2Spec.weaken]
  exact comp_cost _ (tmListReverse divEntryEnc) ((p, fp), divs) hOut hRevM
    (l := 20 * W + 80 * DW)
    (by change _ + (listBitEnc divEntryEnc revOut).length + (listBitEnc divEntryEnc revOut.reverse).length + 1 ≤ _
        rw [hRev_eq]; omega)
    (t := 2 * 10 ^ 4 * (divs.length + 1) * (M0 + 10 ^ 3 * W))
    (by have h3 : (divs.length + 1) * W ≤ (divs.length + 1) * (M0 + 10 ^ 3 * W) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith only [h3, hDW1, hW])
    (s := 100 * MS + 40000 * W + 1000 * (divs.length + 1) * W)
    (by linarith [hDW1, Nat.zero_le MS, Nat.zero_le DW, hW])
    (by linarith [hDW1, Nat.zero_le MS, Nat.zero_le DW, hW])

attribute [irreducible] tmDupDivList

private noncomputable def tmExpandDivsStep (M : MulSpec) :
    TM2Spec (pairBitEnc (listBitEnc divEntryEnc) nat2Enc)
      (pairBitEnc (listBitEnc unitEnc) (listBitEnc divEntryEnc)) expandDivsStep :=
  let mAcc := TM2Spec.fst (listBitEnc divEntryEnc) nat2Enc
  let mPF := TM2Spec.snd (listBitEnc divEntryEnc) nat2Enc
  let mDup := TM2Spec.comp (TM2Spec.pair mPF mAcc) (tmDupDivList M)
  let mNext := TM2Spec.comp (TM2Spec.pair mAcc mDup) (tmListAppend divEntryEnc)
  let mNil := TM2Spec.const (pairBitEnc (listBitEnc divEntryEnc) nat2Enc) (listBitEnc unitEnc) []
  let m := TM2Spec.pair mNil mNext
  m.weaken (fun a => by
    dsimp only [expandDivsStep]
    rw [(listScanRev_dupDivStep a.2 a.1).2])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpandDivsStep_cost (M : MulSpec)
    (a : List (ℕ × (Bool × ℕ)) × (ℕ × ℕ)) {W : ℕ}
    (hW : 4 ≤ W) (hP : (natEnc a.2.1).length ≤ W) (hFP : (natEnc a.2.2).length ≤ 4 * W)
    (hD : ∀ e ∈ a.1, (natEnc e.1).length ≤ W ∧ (natEnc e.2.2).length ≤ 4 * W) :
    (tmExpandDivsStep M).timeOf a ≤ 5 * 10 ^ 5 * (a.1.length + 1) * (mulTimeBound M (10 * W) + 10 ^ 3 * W) ∧
    (tmExpandDivsStep M).spaceOf a ≤ 200 * mulSpace M (10 * W) + 50000 * W + 3000 * (a.1.length + 1) * W := by
  rcases a with ⟨acc, ⟨p, fp⟩⟩
  dsimp only at hP hFP hD ⊢
  set M0 := mulTimeBound M (10 * W)
  set MS := mulSpace M (10 * W)
  set DW := acc.length * W
  have hDW1 : (acc.length + 1) * W = DW + W := by dsimp only [DW]; ring
  have hPF_L : (nat2Enc (p, fp)).length ≤ 7 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hAccL : (listBitEnc divEntryEnc acc).length ≤ 18 * DW := by
    have hmem : ∀ e ∈ acc, (divEntryEnc e).length ≤ 8 * W := fun e he => by
      have := hD e he; rw [divEntryEnc_length]; omega
    have h1 := listBitEnc_length_le_mul divEntryEnc hmem
    have h2 : acc.length * (2 * (8 * W) + 2) ≤ 18 * DW := by dsimp only [DW]; nlinarith only [hW]
    omega
  set dup := acc.map (fun e => (e.1 * p, (!e.2.1, e.2.2 + fp)))
  have hDupL : (listBitEnc divEntryEnc dup).length ≤ 28 * DW := by
    have hmem : ∀ e ∈ dup, (divEntryEnc e).length ≤ 13 * W := by
      intro e he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      have := hD e0 he0
      have hd' := natEnc_length_mul_le e0.1 p
      have hfs' := natEnc_length_add_le e0.2.2 fp
      rw [divEntryEnc_length]; dsimp only; omega
    have h1 := listBitEnc_length_le_mul divEntryEnc hmem
    rw [List.length_map] at h1
    have h2 : acc.length * (2 * (13 * W) + 2) ≤ 28 * DW := by dsimp only [DW]; nlinarith only [hW]
    omega
  have hNextL : (listBitEnc divEntryEnc (acc ++ dup)).length ≤ 46 * DW := by
    rw [listBitEnc_append, List.length_append]; omega
  have hInL : (pairBitEnc (listBitEnc divEntryEnc) nat2Enc (acc, (p, fp))).length ≤ 10 * W + 36 * DW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hAcc := fst_cost (listBitEnc divEntryEnc) nat2Enc (acc, (p, fp)) (l := 8 * W + 18 * DW) (by dsimp only; omega)
  have hPF := snd_cost (listBitEnc divEntryEnc) nat2Enc (acc, (p, fp)) (l := 8 * W + 18 * DW) (by dsimp only; omega)
  have hPFAcc := pair_cost _ _ (acc, (p, fp)) hPF hAcc (l := 20 * W + 60 * DW) (by dsimp only; omega)
    (t := 1000 * W + 3000 * DW) (by omega) (s := 200 * W + 500 * DW) (by omega) (by omega)
  have hDup0 := tmDupDivList_cost M ((p, fp), acc) hW hP hFP hD
  have hDup0' : (tmDupDivList M).timeOf ((p, fp), acc) ≤ 2 * 10 ^ 4 * (acc.length + 1) * (M0 + 10 ^ 3 * W) ∧
      (tmDupDivList M).spaceOf ((p, fp), acc) ≤ 100 * MS + 40000 * W + 1000 * DW + 1000 * W := by
    have h1 : 1000 * (acc.length + 1) * W = 1000 * DW + 1000 * W := by dsimp only [DW]; ring
    exact ⟨hDup0.1, by dsimp only [MS]; linarith [hDup0.2, h1]⟩
  have hDup := comp_cost _ (tmDupDivList M) (acc, (p, fp)) hPFAcc hDup0'
    (l := 40 * W + 120 * DW)
    (by dsimp only
        change (pairBitEnc (listBitEnc divEntryEnc) nat2Enc (acc, (p, fp))).length +
          (pairBitEnc nat2Enc (listBitEnc divEntryEnc) ((p, fp), acc)).length +
          (listBitEnc divEntryEnc dup).length + 1 ≤ _
        rw [pairBitEnc_length nat2Enc (listBitEnc divEntryEnc)]; dsimp only; omega)
    (t := 50000 * (acc.length + 1) * (M0 + 10 ^ 3 * W))
    (by have h3 : (acc.length + 1) * W ≤ (acc.length + 1) * (M0 + 10 ^ 3 * W) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith only [h3, hDW1, hW])
    (s := 120 * MS + 42000 * W + 1500 * DW + 1500 * W)
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
  have hPairNext := pair_cost _ _ (acc, (p, fp)) hAcc hDup (l := 20 * W + 100 * DW)
    (by dsimp only
        change (pairBitEnc (listBitEnc divEntryEnc) nat2Enc (acc, (p, fp))).length +
          (listBitEnc divEntryEnc acc).length + (listBitEnc divEntryEnc dup).length + 1 ≤ _
        omega)
    (t := 110000 * (acc.length + 1) * (M0 + 10 ^ 3 * W))
    (by have h3 : (acc.length + 1) * W ≤ (acc.length + 1) * (M0 + 10 ^ 3 * W) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith only [h3, hDW1, hW])
    (s := 150 * MS + 45000 * W + 2000 * DW + 2000 * W)
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
  have hApp : (tmListAppend divEntryEnc).timeOf (acc, dup) ≤ 250 * DW + 20 * W ∧
      (tmListAppend divEntryEnc).spaceOf (acc, dup) ≤ 200 * DW + 20 * W := by
    have ht := tmListAppend_timeOf_le divEntryEnc (acc, dup)
    have hs := tmListAppend_spaceOf_le divEntryEnc (acc, dup)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hNext := comp_cost _ (tmListAppend divEntryEnc) (acc, (p, fp)) hPairNext hApp
    (l := 20 * W + 170 * DW)
    (by dsimp only
        change (pairBitEnc (listBitEnc divEntryEnc) nat2Enc (acc, (p, fp))).length +
          (pairBitEnc (listBitEnc divEntryEnc) (listBitEnc divEntryEnc) (acc, dup)).length +
          (listBitEnc divEntryEnc (acc ++ dup)).length + 1 ≤ _
        rw [pairBitEnc_length (listBitEnc divEntryEnc) (listBitEnc divEntryEnc)]; dsimp only; omega)
    (t := 230000 * (acc.length + 1) * (M0 + 10 ^ 3 * W))
    (by have h3 : (acc.length + 1) * W ≤ (acc.length + 1) * (M0 + 10 ^ 3 * W) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith only [h3, hDW1, hW])
    (s := 170 * MS + 47000 * W + 2500 * DW + 2500 * W)
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
  have hNil := const_cost (pairBitEnc (listBitEnc divEntryEnc) nat2Enc) (listBitEnc unitEnc) []
    (acc, (p, fp)) (l := 12 * W + 36 * DW) (by simp only [listBitEnc, List.length_nil]; omega)
  dsimp only [tmExpandDivsStep, TM2Spec.weaken]
  have hRes := pair_cost _ _ (acc, (p, fp)) hNil hNext (l := 15 * W + 100 * DW)
    (by dsimp only
        change (pairBitEnc (listBitEnc divEntryEnc) nat2Enc (acc, (p, fp))).length +
          (listBitEnc unitEnc []).length + (listBitEnc divEntryEnc (acc ++ dup)).length + 1 ≤ _
        have h0 : (listBitEnc unitEnc []).length = 0 := rfl
        rw [h0]; omega)
    (t := 5 * 10 ^ 5 * (acc.length + 1) * (M0 + 10 ^ 3 * W))
    (by have h3 : (acc.length + 1) * W ≤ (acc.length + 1) * (M0 + 10 ^ 3 * W) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith only [h3, hDW1, hW])
    (s := 200 * MS + 50000 * W + 3000 * DW + 3000 * W)
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
  have h3000 : 3000 * (acc.length + 1) * W = 3000 * DW + 3000 * W := by dsimp only [DW]; ring
  refine ⟨hRes.1, le_trans hRes.2 ?_⟩
  dsimp only [MS]
  omega

attribute [irreducible] tmExpandDivsStep

private lemma listScanTime_expandDivsStep_le (M : MulSpec) {m T W : ℕ}
    (hm1 : 1 ≤ m) (hW : 4 ≤ W) (hmL : (natEnc m).length ≤ W) (hT : (natEnc T).length ≤ W) :
    ∀ (pfs : List (ℕ × ℕ)) (acc : List (ℕ × (Bool × ℕ))) (Mf : ℕ),
      (∀ e ∈ acc, e.1 ∣ m ∧ e.2.2 ≤ Mf) →
      (pfs.map Prod.fst).Nodup →
      (∀ pf ∈ pfs, pf.1.Prime ∧ pf.1 ∣ m ∧ pf.2 ≤ T * (W + 1)) →
      (∀ e ∈ acc, ∀ pf ∈ pfs, Nat.Coprime e.1 pf.1) →
      Mf + (pfs.map Prod.snd).sum ≤ W * (T * (W + 1)) →
      listScanTime (listBitEnc divEntryEnc) nat2Enc unitEnc expandDivsStep
        (tmExpandDivsStep M).timeOf acc pfs ≤
        12 * 10 ^ 5 * (acc.length * (2 ^ pfs.length - 1) + pfs.length) * (mulTimeBound M (10 * W) + 10 ^ 3 * W) ∧
      listScanSpace (listBitEnc divEntryEnc) nat2Enc unitEnc expandDivsStep
        (tmExpandDivsStep M).spaceOf acc pfs ≤
        200 * mulSpace M (10 * W) + 50000 * W + 3000 * (acc.length * 2 ^ pfs.length + 1) * W
  | [], acc, Mf, hacc, _, _, _, hMf => by
      simp only [listScanTime, listScanSpace, List.length_nil, pow_zero, Nat.sub_self, mul_zero,
        add_zero, mul_one, Nat.zero_le, true_and]
      have hAccL : (listBitEnc divEntryEnc acc).length ≤ 18 * acc.length * W := by
        have hmem : ∀ e ∈ acc, (divEntryEnc e).length ≤ 8 * W := fun e he => by
          have := hacc e he
          have hdL : (natEnc e.1).length ≤ W := le_trans (natEnc_length_mono (Nat.le_of_dvd hm1 this.1)) hmL
          have hfL : (natEnc e.2.2).length ≤ 4 * W := natEnc_fSum_le hW hT (by omega)
          rw [divEntryEnc_length]; omega
        have h1 := listBitEnc_length_le_mul divEntryEnc hmem
        have h2 : acc.length * (2 * (8 * W) + 2) ≤ 18 * acc.length * W := by nlinarith only [hW]
        omega
      set DW := acc.length * W
      have hDW1 : (acc.length + 1) * W = DW + W := by dsimp only [DW]; ring
      linarith [hAccL, hDW1, Nat.zero_le (mulSpace M (10 * W)), Nat.zero_le DW, hW]
  | pf :: pfs, acc, Mf, hacc, hnd, hpr, hcop, hMf => by
      set M0 := mulTimeBound M (10 * W)
      set MS := mulSpace M (10 * W)
      have hpf_pr := hpr pf (List.mem_cons_self ..)
      have hpf_pL : (natEnc pf.1).length ≤ W :=
        le_trans (natEnc_length_mono (Nat.le_of_dvd hm1 hpf_pr.2.1)) hmL
      have hpf_fL : (natEnc pf.2).length ≤ 4 * W :=
        natEnc_fSum_le hW hT (le_trans hpf_pr.2.2 (Nat.le_mul_of_pos_left _ (by omega)))
      have hacc_W : ∀ e ∈ acc, (natEnc e.1).length ≤ W ∧ (natEnc e.2.2).length ≤ 4 * W := fun e he => by
        have := hacc e he
        exact ⟨le_trans (natEnc_length_mono (Nat.le_of_dvd hm1 this.1)) hmL,
               natEnc_fSum_le hW hT (by omega)⟩
      have hStep := tmExpandDivsStep_cost M (acc, pf) hW hpf_pL hpf_fL hacc_W
      set acc' := acc ++ acc.map (fun e => (e.1 * pf.1, (!e.2.1, e.2.2 + pf.2)))
      have hStep_eq : expandDivsStep (acc, pf) = ([], acc') := by
        dsimp only [expandDivsStep, acc']; rw [(listScanRev_dupDivStep pf acc).2]
      have hacc'_len : acc'.length = 2 * acc.length := by
        dsimp only [acc']; rw [List.length_append, List.length_map]; ring
      have hnd_cons : pf.1 ∉ pfs.map Prod.fst ∧ (pfs.map Prod.fst).Nodup := List.nodup_cons.mp hnd
      have hacc' : ∀ e ∈ acc', e.1 ∣ m ∧ e.2.2 ≤ Mf + pf.2 := by
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · have := hacc e he1; exact ⟨this.1, by omega⟩
        · rcases List.mem_map.mp he2 with ⟨e0, he0, rfl⟩
          have h0 := hacc e0 he0
          have hc := hcop e0 he0 pf (List.mem_cons_self ..)
          exact ⟨hc.mul_dvd_of_dvd_of_dvd h0.1 hpf_pr.2.1, by dsimp only; omega⟩
      have hcop' : ∀ e ∈ acc', ∀ q ∈ pfs, Nat.Coprime e.1 q.1 := by
        intro e he q hq
        have hq_pr := hpr q (List.mem_cons_of_mem pf hq)
        have hne : pf.1 ≠ q.1 := fun h => hnd_cons.1 (h ▸ List.mem_map_of_mem hq)
        have hcop_pq : Nat.Coprime pf.1 q.1 :=
          (Nat.coprime_primes hpf_pr.1 hq_pr.1).mpr hne
        rcases List.mem_append.mp he with he1 | he2
        · exact hcop e he1 q (List.mem_cons_of_mem pf hq)
        · rcases List.mem_map.mp he2 with ⟨e0, he0, rfl⟩
          exact (hcop e0 he0 q (List.mem_cons_of_mem pf hq)).mul_left hcop_pq
      have hMf' : (Mf + pf.2) + (pfs.map Prod.snd).sum ≤ W * (T * (W + 1)) := by
        simp only [List.map_cons, List.sum_cons] at hMf; omega
      have ih := listScanTime_expandDivsStep_le M hm1 hW hmL hT pfs acc' (Mf + pf.2)
        hacc' hnd_cons.2 (fun q hq => hpr q (List.mem_cons_of_mem pf hq)) hcop' hMf'
      have hAccL : (listBitEnc divEntryEnc acc).length ≤ 18 * (acc.length * W) := by
        have hmem : ∀ e ∈ acc, (divEntryEnc e).length ≤ 8 * W := fun e he => by
          have := hacc_W e he; rw [divEntryEnc_length]; omega
        have h1 := listBitEnc_length_le_mul divEntryEnc hmem
        have h2 : acc.length * (2 * (8 * W) + 2) ≤ 18 * (acc.length * W) := by nlinarith only [hW]
        omega
      have hAcc'L : (listBitEnc divEntryEnc acc').length ≤ 36 * (acc.length * W) := by
        have hmem : ∀ e ∈ acc', (divEntryEnc e).length ≤ 8 * W := fun e he => by
          have := hacc' e he
          have hdL : (natEnc e.1).length ≤ W := le_trans (natEnc_length_mono (Nat.le_of_dvd hm1 this.1)) hmL
          have hfL : (natEnc e.2.2).length ≤ 4 * W := natEnc_fSum_le hW hT (by omega)
          rw [divEntryEnc_length]; omega
        have h1 := listBitEnc_length_le_mul divEntryEnc hmem
        rw [hacc'_len] at h1
        have h2 : 2 * acc.length * (2 * (8 * W) + 2) ≤ 36 * (acc.length * W) := by nlinarith only [hW]
        omega
      have hPFL : (nat2Enc pf).length ≤ 7 * W := by rw [nat2Enc_length]; omega
      have hpow_pos : 1 ≤ 2 ^ pfs.length := Nat.one_le_pow _ _ (by omega)
      have hpow_eq : acc.length + 2 * acc.length * (2 ^ pfs.length - 1) =
          acc.length * (2 ^ (pfs.length + 1) - 1) := by
        have h2p : 2 ^ (pfs.length + 1) = 2 * 2 ^ pfs.length := by rw [pow_succ, mul_comm]
        have hsub : 2 * (2 ^ pfs.length - 1) + 1 = 2 ^ (pfs.length + 1) - 1 := by omega
        calc acc.length + 2 * acc.length * (2 ^ pfs.length - 1)
            = acc.length * (2 * (2 ^ pfs.length - 1) + 1) := by ring
          _ = acc.length * (2 ^ (pfs.length + 1) - 1) := by rw [hsub]
      simp only [listScanTime, listScanSpace, hStep_eq, listBitEnc, List.length_nil, List.length_cons]
      constructor
      · have hcur : 2 * (tmExpandDivsStep M).timeOf (acc, pf) +
            18 * (listBitEnc divEntryEnc acc).length + 12 * (nat2Enc pf).length +
            16 * 0 + 12 * (listBitEnc divEntryEnc acc').length + 50 ≤
            12 * 10 ^ 5 * (acc.length + 1) * (M0 + 10 ^ 3 * W) := by
          have h1 : (acc.length + 1) * W ≤ (acc.length + 1) * (M0 + 10 ^ 3 * W) :=
            Nat.mul_le_mul_left _ (by omega)
          have h2 : acc.length * W ≤ (acc.length + 1) * W := Nat.mul_le_mul_right W (by omega)
          nlinarith only [hStep.1, hAccL, hAcc'L, hPFL, h1, h2, hW]
        have hih := ih.1
        rw [hacc'_len] at hih
        have hsum : (acc.length + 1) + (2 * acc.length * (2 ^ pfs.length - 1) + pfs.length) =
            acc.length * (2 ^ (pfs.length + 1) - 1) + (pfs.length + 1) := by linarith [hpow_eq]
        dsimp only [M0] at hcur ⊢
        calc _ ≤ 12 * 10 ^ 5 * (acc.length + 1) * (mulTimeBound M (10 * W) + 10 ^ 3 * W) +
                12 * 10 ^ 5 * (2 * acc.length * (2 ^ pfs.length - 1) + pfs.length) * (mulTimeBound M (10 * W) + 10 ^ 3 * W) :=
              Nat.add_le_add hcur hih
          _ = 12 * 10 ^ 5 * ((acc.length + 1) + (2 * acc.length * (2 ^ pfs.length - 1) + pfs.length)) *
                (mulTimeBound M (10 * W) + 10 ^ 3 * W) := by ring
          _ = 12 * 10 ^ 5 * (acc.length * (2 ^ (pfs.length + 1) - 1) + (pfs.length + 1)) *
                (mulTimeBound M (10 * W) + 10 ^ 3 * W) := by rw [hsum]
      · have h2mul : acc.length * 2 ^ (pfs.length + 1) = 2 * acc.length * 2 ^ pfs.length := by
          rw [pow_succ]; ring
        have hle_pow : acc.length + 1 ≤ acc.length * 2 ^ (pfs.length + 1) + 1 := by
          have : 1 ≤ 2 ^ (pfs.length + 1) := Nat.one_le_pow _ _ (by omega)
          have : acc.length ≤ acc.length * 2 ^ (pfs.length + 1) := Nat.le_mul_of_pos_right _ this
          omega
        have hih := ih.2
        rw [hacc'_len, ← h2mul] at hih
        refine max_le (max_le ?_ ?_) hih
        · have hleW := Nat.mul_le_mul_right W hle_pow
          have hStepS := hStep.2
          dsimp only [MS] at hStepS ⊢
          linarith [hStepS, hleW, Nat.zero_le (mulSpace M (10 * W)), hW]
        · have h1 : acc.length * W ≤ (acc.length * 2 ^ (pfs.length + 1) + 1) * W :=
            Nat.mul_le_mul_right W (by omega)
          linarith [hAccL, hAcc'L, hPFL, h1, Nat.zero_le (mulSpace M (10 * W)), hW]

private noncomputable def tmExpandSqfreeDivs (M : MulSpec) :
    TM2Spec (listBitEnc nat2Enc) (listBitEnc divEntryEnc) expandSqfreeDivs :=
  let mInit := TM2Spec.const (listBitEnc nat2Enc) (listBitEnc divEntryEnc) [(1, (false, 0))]
  let mScan := TM2Spec.comp (TM2Spec.pair mInit (TM2Spec.id (listBitEnc nat2Enc)))
    (tmListScanStream (tmExpandDivsStep M))
  let m := TM2Spec.comp mScan (TM2Spec.fst (listBitEnc divEntryEnc) (listBitEnc unitEnc))
  m.weaken (fun pfs => (listScanRev_expandDivsStep pfs [(1, (false, 0))]).1)
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpandSqfreeDivs_cost (M : MulSpec) (pfs : List (ℕ × ℕ)) {m T W : ℕ}
    (hm1 : 1 ≤ m) (hW : 4 ≤ W) (hmL : (natEnc m).length ≤ W) (hT : (natEnc T).length ≤ W)
    (hlen : pfs.length ≤ W)
    (hnd : (pfs.map Prod.fst).Nodup)
    (hpr : ∀ pf ∈ pfs, pf.1.Prime ∧ pf.1 ∣ m ∧ pf.2 ≤ T * (W + 1)) :
    (tmExpandSqfreeDivs M).timeOf pfs ≤ 12 * 10 ^ 6 * 2 ^ pfs.length * (mulTimeBound M (10 * W) + 10 ^ 3 * W) ∧
    (tmExpandSqfreeDivs M).spaceOf pfs ≤ 500 * mulSpace M (10 * W) + 60000 * W + 6000 * 2 ^ pfs.length * W := by
  set M0 := mulTimeBound M (10 * W)
  set MS := mulSpace M (10 * W)
  set D := 2 ^ pfs.length
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hpfs_le_D : pfs.length ≤ D := le_of_lt Nat.lt_two_pow_self
  have hInitL : (listBitEnc divEntryEnc [(1, (false, 0))]).length ≤ 20 := by
    rw [listBitEnc_cons_length, divEntryEnc_length]; dsimp only
    rw [natEnc_length_one, natEnc_length_zero]
    simp only [listBitEnc, List.length_nil]; omega
  have hPfsL : (listBitEnc nat2Enc pfs).length ≤ 16 * D * W := by
    have hmem : ∀ pf ∈ pfs, (nat2Enc pf).length ≤ 7 * W := fun pf hpf => by
      have hp := hpr pf hpf
      have hpL : (natEnc pf.1).length ≤ W := le_trans (natEnc_length_mono (Nat.le_of_dvd hm1 hp.2.1)) hmL
      have hfL : (natEnc pf.2).length ≤ 4 * W :=
        natEnc_fSum_le hW hT (le_trans hp.2.2 (Nat.le_mul_of_pos_left _ (by omega)))
      rw [nat2Enc_length]; omega
    have h1 := listBitEnc_length_le_mul nat2Enc hmem
    have h2 : pfs.length * (2 * (7 * W) + 2) ≤ 16 * D * W := by nlinarith only [hpfs_le_D, hW]
    omega
  have hSum : 0 + (pfs.map Prod.snd).sum ≤ W * (T * (W + 1)) := by
    have h1 : (pfs.map Prod.snd).sum ≤ pfs.length * (T * (W + 1)) := by
      have := List.sum_le_length_nsmul (pfs.map Prod.snd) (T * (W + 1)) (fun x hx => by
        rcases List.mem_map.mp hx with ⟨pf, hpf, rfl⟩; exact (hpr pf hpf).2.2)
      simpa using this
    exact le_trans (by omega) (le_trans h1 (Nat.mul_le_mul_right _ hlen))
  have hacc0 : ∀ e ∈ ([(1, (false, 0))] : List (ℕ × (Bool × ℕ))), e.1 ∣ m ∧ e.2.2 ≤ 0 := by
    intro e he; rcases List.mem_singleton.mp he with rfl; exact ⟨one_dvd m, le_rfl⟩
  have hcop0 : ∀ e ∈ ([(1, (false, 0))] : List (ℕ × (Bool × ℕ))), ∀ pf ∈ pfs, Nat.Coprime e.1 pf.1 := by
    intro e he pf _; rcases List.mem_singleton.mp he with rfl; exact Nat.coprime_one_left pf.1
  have hScanTS := listScanTime_expandDivsStep_le M hm1 hW hmL hT pfs [(1, (false, 0))] 0
    hacc0 hnd hpr hcop0 hSum
  have hSpec := listScanRev_expandDivsStep pfs [(1, (false, 0))]
  have hOut_len : (expandSqfreeDivs pfs).length = D := expandSqfreeDivs_length pfs
  have hOut_mem : ∀ e ∈ expandSqfreeDivs pfs, e.1 ∣ m ∧ e.2.2 ≤ 0 + (pfs.map Prod.snd).sum :=
    expandSqfreeDivs_mem_bound hm1 pfs [(1, (false, 0))] hacc0 hnd
      (fun pf hpf => ⟨(hpr pf hpf).1, (hpr pf hpf).2.1⟩) hcop0
  have hOutL : (listBitEnc divEntryEnc (expandSqfreeDivs pfs)).length ≤ 18 * D * W := by
    have hmem : ∀ e ∈ expandSqfreeDivs pfs, (divEntryEnc e).length ≤ 8 * W := fun e he => by
      have := hOut_mem e he
      have hdL : (natEnc e.1).length ≤ W := le_trans (natEnc_length_mono (Nat.le_of_dvd hm1 this.1)) hmL
      have hfL : (natEnc e.2.2).length ≤ 4 * W := natEnc_fSum_le hW hT (by omega)
      rw [divEntryEnc_length]; omega
    have h1 := listBitEnc_length_le_mul divEntryEnc hmem
    rw [hOut_len] at h1
    have h2 : D * (2 * (8 * W) + 2) ≤ 18 * D * W := by nlinarith only [hW]
    omega
  set DW := D * W
  have hPfsL' : (listBitEnc nat2Enc pfs).length ≤ 16 * DW := by dsimp only [DW]; linarith [hPfsL]
  have hOutL' : (listBitEnc divEntryEnc (expandSqfreeDivs pfs)).length ≤ 18 * DW := by dsimp only [DW]; linarith [hOutL]
  have hInit := const_cost (listBitEnc nat2Enc) (listBitEnc divEntryEnc) [(1, (false, 0))] pfs
    (l := 16 * DW + 6 * W) (by omega)
  have hId := id_cost (listBitEnc nat2Enc) pfs (l := 16 * DW + W) (by omega)
  have hPair := pair_cost _ _ pfs hInit hId (l := 35 * DW + 10 * W) (by omega)
    (t := 2000 * DW + 600 * W) (by omega) (s := 500 * DW + 200 * W) (by omega) (by omega)
  have hStream : (tmListScanStream (tmExpandDivsStep M)).timeOf ([(1, (false, 0))], pfs) ≤
      26 * 10 ^ 5 * D * (M0 + 10 ^ 3 * W) ∧
      (tmListScanStream (tmExpandDivsStep M)).spaceOf ([(1, (false, 0))], pfs) ≤
      200 * MS + 55000 * W + 3500 * DW := by
    have ht0 := tmListScanStream_timeOf_le (tmExpandDivsStep M) ([(1, (false, 0))], pfs)
    have hs0 := tmListScanStream_spaceOf_le (tmExpandDivsStep M) ([(1, (false, 0))], pfs)
    dsimp only at ht0 hs0
    rw [hSpec.1] at ht0 hs0
    rw [hSpec.2] at hs0
    change _ ≤ _ + _ + 8 * (listBitEnc divEntryEnc (expandSqfreeDivs pfs)).length + _ + _ at ht0
    change _ ≤ _ + _ + 2 * (listBitEnc divEntryEnc (expandSqfreeDivs pfs)).length + _ + _ + _ at hs0
    have hD_sum : 1 * (D - 1) + pfs.length ≤ 2 * D := by omega
    have h1 : 12 * 10 ^ 5 * (1 * (D - 1) + pfs.length) * (M0 + 10 ^ 3 * W) ≤
        24 * 10 ^ 5 * D * (M0 + 10 ^ 3 * W) := by
      calc 12 * 10 ^ 5 * (1 * (D - 1) + pfs.length) * (M0 + 10 ^ 3 * W)
          ≤ 12 * 10 ^ 5 * (2 * D) * (M0 + 10 ^ 3 * W) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD_sum)
        _ = 24 * 10 ^ 5 * D * (M0 + 10 ^ 3 * W) := by ring
    have h2 : DW ≤ D * (M0 + 10 ^ 3 * W) := by dsimp only [DW]; nlinarith only [hD1, hW]
    have h3 : W ≤ DW := by dsimp only [DW]; nlinarith only [hD1, hW]
    constructor
    · simp only [List.length_singleton] at hScanTS
      nlinarith only [ht0, hScanTS.1, h1, h2, h3, hInitL, hPfsL', hOutL', hW]
    · have hnilU : (listBitEnc unitEnc []).length = 0 := rfl
      rw [hnilU] at hs0
      have hScanS := hScanTS.2
      simp only [List.length_singleton, one_mul] at hScanS
      have h4 : 3000 * (2 ^ pfs.length + 1) * W = 3000 * DW + 3000 * W := by dsimp only [DW, D]; ring
      dsimp only [MS] at hScanS ⊢
      linarith [hs0, hScanS, h4, hInitL, hPfsL', hOutL', Nat.zero_le (mulSpace M (10 * W)), Nat.zero_le DW, hW]
  have hScan := comp_cost _ (tmListScanStream (tmExpandDivsStep M)) pfs hPair hStream
    (l := 80 * DW + 25 * W)
    (by rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; rw [hSpec.1, hSpec.2]
        have hnilU : (listBitEnc unitEnc []).length = 0 := rfl
        change (listBitEnc nat2Enc pfs).length +
          (2 * (listBitEnc divEntryEnc [(1, (false, 0))]).length + 2 + (listBitEnc nat2Enc pfs).length) +
          (2 * (listBitEnc divEntryEnc (expandSqfreeDivs pfs)).length + 2 + (listBitEnc unitEnc []).length) + 1 ≤ _
        rw [hnilU]; omega)
    (t := 55 * 10 ^ 5 * D * (M0 + 10 ^ 3 * W))
    (by have h2 : DW ≤ D * (M0 + 10 ^ 3 * W) := by dsimp only [DW]; nlinarith only [hD1, hW]
        have h3 : W ≤ DW := by dsimp only [DW]; nlinarith only [hD1, hW]
        nlinarith only [h2, h3, hW])
    (s := 300 * MS + 58000 * W + 4500 * DW)
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
  have hFst := fst_cost (listBitEnc divEntryEnc) (listBitEnc unitEnc)
    (listScanRev expandDivsStep [(1, (false, 0))] pfs)
    (l := 18 * DW + W)
    (by rw [hSpec.1, hSpec.2]
        change (listBitEnc divEntryEnc (expandSqfreeDivs pfs)).length + (listBitEnc unitEnc []).length + 1 ≤ _
        simp only [listBitEnc, List.length_nil]; omega)
  dsimp only [tmExpandSqfreeDivs, TM2Spec.weaken]
  have hRes := comp_cost _ (TM2Spec.fst (listBitEnc divEntryEnc) (listBitEnc unitEnc)) pfs hScan hFst
    (l := 75 * DW + 10 * W)
    (by rw [pairBitEnc_length, hSpec.1, hSpec.2]
        change _ + (2 * (listBitEnc divEntryEnc (expandSqfreeDivs pfs)).length + 2 + _) +
          (listBitEnc divEntryEnc (expandSqfreeDivs pfs)).length + 1 ≤ _
        simp only [listBitEnc, List.length_nil]; omega)
    (t := 12 * 10 ^ 6 * D * (M0 + 10 ^ 3 * W))
    (by have h2 : DW ≤ D * (M0 + 10 ^ 3 * W) := by dsimp only [DW]; nlinarith only [hD1, hW]
        have h3 : W ≤ DW := by dsimp only [DW]; nlinarith only [hD1, hW]
        nlinarith only [h2, h3, hW])
    (s := 500 * MS + 60000 * W + 6000 * DW)
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
    (by linarith [Nat.zero_le MS, Nat.zero_le DW, hW])
  have h6000 : 6000 * DW = 6000 * D * W := by dsimp only [DW]; ring
  rw [h6000] at hRes
  exact hRes

attribute [irreducible] tmExpandSqfreeDivs

/-! ### 2.3 `tmStepDivCorr` & `tmEvalDivsCorr`: Evaluating Local Correction Over Expanded Divisors -/

/-- Bit-length bound for `(pos, neg)` accumulators bounded by `(2 * n + 2) ^ 2`. -/
lemma natEnc_le_4W_of_le_sq {n x W : ℕ} (hW : 4 ≤ W) (hnL : (natEnc n).length + 1 ≤ W)
    (hx : x ≤ (2 * n + 2) ^ 2) : (natEnc x).length ≤ 4 * W := by
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  have h2n : (natEnc (2 * n)).length ≤ (natEnc n).length + 3 := by
    have := natEnc_length_mul_le 2 n; omega
  have h2n2 : (natEnc (2 * n + 2)).length ≤ W + 3 := by
    have := natEnc_length_add_le (2 * n) 2; omega
  have hsq : (natEnc ((2 * n + 2) ^ 2)).length ≤ 2 * W + 7 := by
    rw [sq]; have := natEnc_length_mul_le (2 * n + 2) (2 * n + 2); omega
  have h1 := natEnc_length_mono hx
  omega

/-- Pure accumulator update from `((b1, b2), (isNeg, acc))`. -/
abbrev StepDivUpdIn := (Bool × Bool) × (Bool × (ℕ × ℕ))

abbrev stepDivUpdEnc : StepDivUpdIn → List Bool :=
  pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) (pairBitEnc boolBitEnc nat2Enc)

def stepDivUpdate (a : StepDivUpdIn) : ℕ × ℕ :=
  let b1 := a.1.1; let b2 := a.1.2; let isNeg := a.2.1; let acc := a.2.2
  if b1 = b2 then acc
  else if b1 then
    if isNeg then (acc.1, acc.2 + 1) else (acc.1 + 1, acc.2)
  else
    if isNeg then (acc.1 + 1, acc.2) else (acc.1, acc.2 + 1)

private noncomputable def tmIncPos : TM2Spec nat2Enc nat2Enc (fun acc => (acc.1 + 1, acc.2)) :=
  let m1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatAdd
  let m := TM2Spec.pair m1 (TM2Spec.snd natEnc natEnc)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmIncNeg : TM2Spec nat2Enc nat2Enc (fun acc => (acc.1, acc.2 + 1)) :=
  let m2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatAdd
  let m := TM2Spec.pair (TM2Spec.fst natEnc natEnc) m2
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmIncPos_cost (acc : ℕ × ℕ) {W : ℕ} (hW : 4 ≤ W)
    (h1 : (natEnc acc.1).length ≤ 4 * W) (h2 : (natEnc acc.2).length ≤ 4 * W) :
    tmIncPos.timeOf acc ≤ 20000 * W ∧ tmIncPos.spaceOf acc ≤ 2000 * W := by
  have hAccL : (nat2Enc acc).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hAccL' : (pairBitEnc natEnc natEnc acc).length ≤ 13 * W := hAccL
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hSuccL : (natEnc (acc.1 + 1)).length ≤ 5 * W := le_trans (natEnc_length_succ_le _) (by omega)
  have hFst := fst_cost natEnc natEnc acc (l := 9 * W) (by omega)
  have hSnd := snd_cost natEnc natEnc acc (l := 9 * W) (by omega)
  have hOne := const_cost nat2Enc natEnc 1 acc (l := 14 * W) (by omega)
  have hP := pair_cost _ _ acc hFst hOne (l := 20 * W) (by omega)
    (t := 2000 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hAdd : tmNatAdd.timeOf (acc.1, 1) ≤ 300 * W ∧ tmNatAdd.spaceOf (acc.1, 1) ≤ 200 * W := by
    have ht := tmNatAdd_timeOf_le (acc.1, 1); have hs := tmNatAdd_spaceOf_le (acc.1, 1)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hM1 := comp_cost _ tmNatAdd acc hP hAdd (l := 30 * W)
    (by rw [pairBitEnc_length natEnc natEnc (acc.1, 1)]; dsimp only; omega)
    (t := 6000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  dsimp only [tmIncPos, TM2Spec.weaken]
  exact pair_cost _ _ acc hM1 hSnd (l := 25 * W) (by omega)
    (t := 20000 * W) (by omega) (s := 2000 * W) (by omega) (by omega)

private lemma tmIncNeg_cost (acc : ℕ × ℕ) {W : ℕ} (hW : 4 ≤ W)
    (h1 : (natEnc acc.1).length ≤ 4 * W) (h2 : (natEnc acc.2).length ≤ 4 * W) :
    tmIncNeg.timeOf acc ≤ 20000 * W ∧ tmIncNeg.spaceOf acc ≤ 2000 * W := by
  have hAccL : (nat2Enc acc).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hAccL' : (pairBitEnc natEnc natEnc acc).length ≤ 13 * W := hAccL
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hSuccL : (natEnc (acc.2 + 1)).length ≤ 5 * W := le_trans (natEnc_length_succ_le _) (by omega)
  have hFst := fst_cost natEnc natEnc acc (l := 9 * W) (by omega)
  have hSnd := snd_cost natEnc natEnc acc (l := 9 * W) (by omega)
  have hOne := const_cost nat2Enc natEnc 1 acc (l := 14 * W) (by omega)
  have hP := pair_cost _ _ acc hSnd hOne (l := 20 * W) (by omega)
    (t := 2000 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hAdd : tmNatAdd.timeOf (acc.2, 1) ≤ 300 * W ∧ tmNatAdd.spaceOf (acc.2, 1) ≤ 200 * W := by
    have ht := tmNatAdd_timeOf_le (acc.2, 1); have hs := tmNatAdd_spaceOf_le (acc.2, 1)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hM2 := comp_cost _ tmNatAdd acc hP hAdd (l := 30 * W)
    (by rw [pairBitEnc_length natEnc natEnc (acc.2, 1)]; dsimp only; omega)
    (t := 6000 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  dsimp only [tmIncNeg, TM2Spec.weaken]
  exact pair_cost _ _ acc hFst hM2 (l := 25 * W) (by omega)
    (t := 20000 * W) (by omega) (s := 2000 * W) (by omega) (by omega)

attribute [irreducible] tmIncPos tmIncNeg

private noncomputable def tmStepDivUpdate :
    TM2Spec stepDivUpdEnc nat2Enc stepDivUpdate :=
  let mB12 := TM2Spec.fst (pairBitEnc boolBitEnc boolBitEnc) (pairBitEnc boolBitEnc nat2Enc)
  let mNA := TM2Spec.snd (pairBitEnc boolBitEnc boolBitEnc) (pairBitEnc boolBitEnc nat2Enc)
  let mB1 := TM2Spec.comp mB12 (TM2Spec.fst boolBitEnc boolBitEnc)
  let mB2 := TM2Spec.comp mB12 (TM2Spec.snd boolBitEnc boolBitEnc)
  let mNeg := TM2Spec.comp mNA (TM2Spec.fst boolBitEnc nat2Enc)
  let mAcc := TM2Spec.comp mNA (TM2Spec.snd boolBitEnc nat2Enc)
  let mPos := TM2Spec.comp mAcc tmIncPos
  let mNegInc := TM2Spec.comp mAcc tmIncNeg
  let mB1T_B2F := TM2Spec.cond mNeg mNegInc mPos
  let mB1F_B2T := TM2Spec.cond mNeg mPos mNegInc
  let mB1T := TM2Spec.cond mB2 mAcc mB1T_B2F
  let mB1F := TM2Spec.cond mB2 mB1F_B2T mAcc
  let m := TM2Spec.cond mB1 mB1T mB1F
  m.weaken (fun a => by
    rcases a with ⟨⟨b1, b2⟩, ⟨isNeg, acc⟩⟩
    cases b1 <;> cases b2 <;> cases isNeg <;> rfl)
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmStepDivUpdate_cost (a : StepDivUpdIn) {W : ℕ} (hW : 4 ≤ W)
    (h1 : (natEnc a.2.2.1).length ≤ 4 * W) (h2 : (natEnc a.2.2.2).length ≤ 4 * W) :
    tmStepDivUpdate.timeOf a ≤ 500000 * W ∧ tmStepDivUpdate.spaceOf a ≤ 10000 * W := by
  rcases a with ⟨⟨b1, b2⟩, ⟨isNeg, acc⟩⟩
  dsimp only at h1 h2 ⊢
  have hB12L : (pairBitEnc boolBitEnc boolBitEnc (b1, b2)).length = 5 := by
    rw [pairBitEnc_length]; simp [boolBitEnc]
  have hAccL : (nat2Enc acc).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hNAL : (pairBitEnc boolBitEnc nat2Enc (isNeg, acc)).length ≤ 15 * W := by
    rw [pairBitEnc_length]; dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega
  have hInL : (stepDivUpdEnc ((b1, b2), (isNeg, acc))).length ≤ 20 * W := by
    rw [stepDivUpdEnc, pairBitEnc_length]; dsimp only; omega
  have hInL' : (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) (pairBitEnc boolBitEnc nat2Enc) ((b1, b2), (isNeg, acc))).length ≤ 20 * W := hInL
  have hPosL : (nat2Enc (acc.1 + 1, acc.2)).length ≤ 15 * W := by
    have := natEnc_length_succ_le acc.1; rw [nat2Enc_length]; dsimp only; omega
  have hNegL : (nat2Enc (acc.1, acc.2 + 1)).length ≤ 15 * W := by
    have := natEnc_length_succ_le acc.2; rw [nat2Enc_length]; dsimp only; omega
  have hB12 := fst_cost (pairBitEnc boolBitEnc boolBitEnc) (pairBitEnc boolBitEnc nat2Enc)
    ((b1, b2), (isNeg, acc)) (l := 18 * W) (by dsimp only; omega)
  have hNA := snd_cost (pairBitEnc boolBitEnc boolBitEnc) (pairBitEnc boolBitEnc nat2Enc)
    ((b1, b2), (isNeg, acc)) (l := 18 * W) (by dsimp only; omega)
  have hB1 := comp_cost _ (TM2Spec.fst boolBitEnc boolBitEnc) _ hB12
    (fst_cost boolBitEnc boolBitEnc (b1, b2) (l := W) (by simp only [boolBitEnc, List.length_singleton]; omega))
    (l := 25 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 1200 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hB2 := comp_cost _ (TM2Spec.snd boolBitEnc boolBitEnc) _ hB12
    (snd_cost boolBitEnc boolBitEnc (b1, b2) (l := W) (by simp only [boolBitEnc, List.length_singleton]; omega))
    (l := 25 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 1200 * W) (by omega) (s := 400 * W) (by omega) (by omega)
  have hNeg := comp_cost _ (TM2Spec.fst boolBitEnc nat2Enc) _ hNA
    (fst_cost boolBitEnc nat2Enc (isNeg, acc) (l := 15 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 40 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 2000 * W) (by omega) (s := 500 * W) (by omega) (by omega)
  have hAcc := comp_cost _ (TM2Spec.snd boolBitEnc nat2Enc) _ hNA
    (snd_cost boolBitEnc nat2Enc (isNeg, acc) (l := 15 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 50 * W) (by dsimp only; omega)
    (t := 2500 * W) (by omega) (s := 600 * W) (by omega) (by omega)
  have hPos := comp_cost _ tmIncPos _ hAcc (tmIncPos_cost acc hW h1 h2) (l := 50 * W)
    (by dsimp only; omega) (t := 50000 * W) (by omega) (s := 2500 * W) (by omega) (by omega)
  have hNegInc := comp_cost _ tmIncNeg _ hAcc (tmIncNeg_cost acc hW h1 h2) (l := 50 * W)
    (by dsimp only; omega) (t := 50000 * W) (by omega) (s := 2500 * W) (by omega) (by omega)
  have hT_F := cond_cost_both _ _ _ ((b1, b2), (isNeg, acc)) hNeg hNegInc hPos (l := 40 * W)
    (by dsimp only; cases isNeg <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
    (t := 110000 * W) (by omega) (by omega) (s := 3500 * W) (by omega) (by omega) (by omega)
  have hF_T := cond_cost_both _ _ _ ((b1, b2), (isNeg, acc)) hNeg hPos hNegInc (l := 40 * W)
    (by dsimp only; cases isNeg <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
    (t := 110000 * W) (by omega) (by omega) (s := 3500 * W) (by omega) (by omega) (by omega)
  have hB1T := cond_cost_both _ _ _ ((b1, b2), (isNeg, acc)) hB2 hAcc hT_F (l := 40 * W)
    (by dsimp only; cases b2 <;> cases isNeg <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
    (t := 230000 * W) (by omega) (by omega) (s := 5000 * W) (by omega) (by omega) (by omega)
  have hB1F := cond_cost_both _ _ _ ((b1, b2), (isNeg, acc)) hB2 hF_T hAcc (l := 40 * W)
    (by dsimp only; cases b2 <;> cases isNeg <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
    (t := 230000 * W) (by omega) (by omega) (s := 5000 * W) (by omega) (by omega) (by omega)
  dsimp only [tmStepDivUpdate, TM2Spec.weaken]
  exact cond_cost_both _ _ _ ((b1, b2), (isNeg, acc)) hB1 hB1T hB1F (l := 40 * W)
    (by dsimp only; cases b1 <;> cases b2 <;> cases isNeg <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
    (t := 500000 * W) (by omega) (by omega) (s := 10000 * W) (by omega) (by omega) (by omega)

attribute [irreducible] tmStepDivUpdate

/-- Helper: compute `(decide (m / d ≤ n), ((decide (u ≤ Δ₀), decide (logApprox L T (m / d) + fSum ≤ fx)), isNeg))`
from `(par, e) : EvalDivParams × (ℕ × (Bool × ℕ))`. -/
abbrev StepDivBoolsOut := Bool × ((Bool × Bool) × Bool)

abbrev stepDivBoolsOutEnc : StepDivBoolsOut → List Bool :=
  pairBitEnc boolBitEnc (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc)

private lemma stepDivBoolsOutEnc_length (x : StepDivBoolsOut) :
    (stepDivBoolsOutEnc x).length = 17 := by
  rw [stepDivBoolsOutEnc, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
  simp [boolBitEnc]

private noncomputable def tmStepDivK :
    TM2Spec (pairBitEnc evalDivParamsEnc divEntryEnc) natEnc (fun p => p.1.2.2.2.2 / p.2.1) :=
  let mPar := TM2Spec.fst evalDivParamsEnc divEntryEnc
  let mE := TM2Spec.snd evalDivParamsEnc divEntryEnc
  let mM := TM2Spec.comp (TM2Spec.comp mPar (TM2Spec.snd nat3Enc (pairBitEnc natEnc nat3Enc)))
    (TM2Spec.comp (TM2Spec.snd natEnc nat3Enc) tm3_3)
  let mD := TM2Spec.comp mE (TM2Spec.fst natEnc (pairBitEnc boolBitEnc natEnc))
  let m := TM2Spec.comp (TM2Spec.pair mM mD) tmNatDiv
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmStepDivK_cost (p : EvalDivParams × (ℕ × (Bool × ℕ))) {W : ℕ} (hW : 4 ≤ W)
    (hPar : (evalDivParamsEnc p.1).length ≤ 35 * W)
    (hL : (natEnc p.1.1.1).length ≤ W) (hT : (natEnc p.1.1.2.1).length ≤ W)
    (hn : (natEnc p.1.1.2.2).length ≤ W) (hΔ : (natEnc p.1.2.1).length ≤ W)
    (hu : (natEnc p.1.2.2.1).length ≤ W) (hfx : (natEnc p.1.2.2.2.1).length ≤ 4 * W)
    (hm : (natEnc p.1.2.2.2.2).length ≤ W)
    (hd : (natEnc p.2.1).length ≤ W) (hfs : (natEnc p.2.2.2).length ≤ 4 * W) :
    tmStepDivK.timeOf p ≤ 10 ^ 10 * W ^ 2 ∧ tmStepDivK.spaceOf p ≤ 2 * 10 ^ 5 * W := by
  rcases p with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨Δ₀, ⟨u, ⟨fx, m⟩⟩⟩⟩, ⟨d, ⟨isNeg, fSum⟩⟩⟩
  dsimp only at hPar hL hT hn hΔ hu hfx hm hd hfs ⊢
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hEL : (divEntryEnc (d, (isNeg, fSum))).length ≤ 8 * W := by rw [divEntryEnc_length]; dsimp only; omega
  have hEL' : (pairBitEnc natEnc (pairBitEnc boolBitEnc natEnc) (d, (isNeg, fSum))).length ≤ 8 * W := hEL
  have hInL : (pairBitEnc evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))).length ≤ 80 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hN1L : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hN2L : (nat3Enc (u, (fx, m))).length ≤ 13 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hR2L : (pairBitEnc natEnc nat3Enc (Δ₀, (u, (fx, m)))).length ≤ 16 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hParL' : (pairBitEnc nat3Enc (pairBitEnc natEnc nat3Enc) ((L, (T, n)), (Δ₀, (u, (fx, m))))).length ≤ 35 * W := hPar
  have hKL : (natEnc (m / d)).length ≤ W := le_trans (natEnc_length_div_le m d) hm
  have hPar0 := fst_cost evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    (l := 45 * W) (by dsimp only; omega)
  have hE0 := snd_cost evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    (l := 45 * W) (by dsimp only; omega)
  have hR2 := comp_cost _ (TM2Spec.snd nat3Enc (pairBitEnc natEnc nat3Enc)) _ hPar0
    (snd_cost nat3Enc (pairBitEnc natEnc nat3Enc) ((L, (T, n)), (Δ₀, (u, (fx, m)))) (l := 25 * W) (by dsimp only; omega))
    (l := 135 * W) (by dsimp only; omega) (t := 5000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have h3_3 := tm3_3_cost (u, (fx, m)) (W := 7 * W) (by dsimp only; omega)
  have hM0 := comp_cost _ (TM2Spec.comp (TM2Spec.snd natEnc nat3Enc) tm3_3) _ hR2
    (comp_cost _ tm3_3 (Δ₀, (u, (fx, m)))
      (snd_cost natEnc nat3Enc (Δ₀, (u, (fx, m))) (l := 16 * W) (by dsimp only; omega)) h3_3
      (l := 35 * W) (by dsimp only; omega) (t := 10000 * W) (by omega) (s := 1500 * W) (by omega) (by omega))
    (l := 100 * W) (by dsimp only; omega) (t := 35000 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hD0 := comp_cost _ (TM2Spec.fst natEnc (pairBitEnc boolBitEnc natEnc)) _ hE0
    (fst_cost natEnc (pairBitEnc boolBitEnc natEnc) (d, (isNeg, fSum)) (l := 10 * W)
      (by rw [pairBitEnc_length]; dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 95 * W) (by dsimp only; omega) (t := 4000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hMD := pair_cost _ _ _ hM0 hD0 (l := 85 * W) (by dsimp only; omega)
    (t := 85000 * W) (by omega) (s := 2500 * W) (by omega) (by omega)
  have hDiv : tmNatDiv.timeOf (m, d) ≤ 4 * 10 ^ 9 * W ^ 2 ∧ tmNatDiv.spaceOf (m, d) ≤ 10 ^ 5 * W := by
    have ht := tmNatDiv_timeOf_le (m, d); have hs := tmNatDiv_spaceOf_le (m, d)
    dsimp only at ht hs
    have hsq : ((natEnc m).length + (natEnc d).length + 1) ^ 2 ≤ 9 * W ^ 2 := by nlinarith only [hm, hd, hW]
    exact ⟨by nlinarith only [ht, hsq, hW_W2, hW], by omega⟩
  dsimp only [tmStepDivK, TM2Spec.weaken]
  exact comp_cost _ tmNatDiv _ hMD hDiv (l := 90 * W) (by rw [pairBitEnc_length natEnc natEnc (m, d)]; dsimp only; omega)
    (t := 10 ^ 10 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2 * 10 ^ 5 * W) (by omega) (by omega)

attribute [irreducible] tmStepDivK

private noncomputable def tmStepDivBoolsA :
    TM2Spec (pairBitEnc evalDivParamsEnc divEntryEnc) (pairBitEnc boolBitEnc boolBitEnc)
      (fun p => (decide (p.1.2.2.2.2 / p.2.1 ≤ p.1.1.2.2), decide (p.1.2.2.1 ≤ p.1.2.1))) :=
  let mPar := TM2Spec.fst evalDivParamsEnc divEntryEnc
  let mN1 := TM2Spec.comp mPar (TM2Spec.fst nat3Enc (pairBitEnc natEnc nat3Enc))
  let mR2 := TM2Spec.comp mPar (TM2Spec.snd nat3Enc (pairBitEnc natEnc nat3Enc))
  let mN2 := TM2Spec.comp mR2 (TM2Spec.snd natEnc nat3Enc)
  let mN := TM2Spec.comp mN1 tm3_3
  let mΔ := TM2Spec.comp mR2 (TM2Spec.fst natEnc nat3Enc)
  let mU := TM2Spec.comp mN2 tm3_1
  let mKLeN := TM2Spec.comp (TM2Spec.pair tmStepDivK mN) tmNatLe
  let mB1 := TM2Spec.comp (TM2Spec.pair mU mΔ) tmNatLe
  let m := TM2Spec.pair mKLeN mB1
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmStepDivBoolsA_cost (p : EvalDivParams × (ℕ × (Bool × ℕ))) {W : ℕ}
    (hW : 4 ≤ W) (hL : (natEnc p.1.1.1).length ≤ W) (hT : (natEnc p.1.1.2.1).length ≤ W)
    (hn : (natEnc p.1.1.2.2).length ≤ W) (hΔ : (natEnc p.1.2.1).length ≤ W)
    (hu : (natEnc p.1.2.2.1).length ≤ W) (hfx : (natEnc p.1.2.2.2.1).length ≤ 4 * W)
    (hm : (natEnc p.1.2.2.2.2).length ≤ W)
    (hd : (natEnc p.2.1).length ≤ W) (hfs : (natEnc p.2.2.2).length ≤ 4 * W) :
    tmStepDivBoolsA.timeOf p ≤ 10 ^ 11 * W ^ 2 ∧ tmStepDivBoolsA.spaceOf p ≤ 3 * 10 ^ 5 * W := by
  rcases p with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨Δ₀, ⟨u, ⟨fx, m⟩⟩⟩⟩, ⟨d, ⟨isNeg, fSum⟩⟩⟩
  dsimp only at hL hT hn hΔ hu hfx hm hd hfs ⊢
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hParL : (evalDivParamsEnc ((L, (T, n)), (Δ₀, (u, (fx, m))))).length ≤ 35 * W := by
    rw [evalDivParamsEnc_length]; dsimp only; omega
  have hParL' : (pairBitEnc nat3Enc (pairBitEnc natEnc nat3Enc) ((L, (T, n)), (Δ₀, (u, (fx, m))))).length ≤ 35 * W := hParL
  have hEL : (divEntryEnc (d, (isNeg, fSum))).length ≤ 8 * W := by rw [divEntryEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))).length ≤ 80 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hN1L : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hN2L : (nat3Enc (u, (fx, m))).length ≤ 13 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hR2L : (pairBitEnc natEnc nat3Enc (Δ₀, (u, (fx, m)))).length ≤ 16 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hKL : (natEnc (m / d)).length ≤ W := le_trans (natEnc_length_div_le m d) hm
  have hPar0 := fst_cost evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    (l := 45 * W) (by dsimp only; omega)
  have hN1 := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc natEnc nat3Enc)) _ hPar0
    (fst_cost nat3Enc (pairBitEnc natEnc nat3Enc) ((L, (T, n)), (Δ₀, (u, (fx, m)))) (l := 25 * W) (by dsimp only; omega))
    (l := 125 * W) (by dsimp only; omega) (t := 5000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hR2 := comp_cost _ (TM2Spec.snd nat3Enc (pairBitEnc natEnc nat3Enc)) _ hPar0
    (snd_cost nat3Enc (pairBitEnc natEnc nat3Enc) ((L, (T, n)), (Δ₀, (u, (fx, m)))) (l := 25 * W) (by dsimp only; omega))
    (l := 135 * W) (by dsimp only; omega) (t := 5000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hN2 := comp_cost _ (TM2Spec.snd natEnc nat3Enc) _ hR2
    (snd_cost natEnc nat3Enc (Δ₀, (u, (fx, m))) (l := 16 * W) (by dsimp only; omega))
    (l := 115 * W) (by dsimp only; omega) (t := 15000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hN0 := comp_cost _ tm3_3 _ hN1 (tm3_3_cost (L, (T, n)) (W := 4 * W) (by dsimp only; omega))
    (l := 90 * W) (by dsimp only; omega) (t := 20000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hΔ0 := comp_cost _ (TM2Spec.fst natEnc nat3Enc) _ hR2
    (fst_cost natEnc nat3Enc (Δ₀, (u, (fx, m))) (l := 16 * W) (by dsimp only; omega))
    (l := 100 * W) (by dsimp only; omega) (t := 15000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hU0 := comp_cost _ tm3_1 _ hN2 (tm3_1_cost (u, (fx, m)) (W := 7 * W) (by dsimp only; omega))
    (l := 100 * W) (by dsimp only; omega) (t := 40000 * W) (by omega) (s := 1600 * W) (by omega) (by omega)
  have hK0 := tmStepDivK_cost (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    hW hParL hL hT hn hΔ hu hfx hm hd hfs
  have hKN := pair_cost _ _ _ hK0 hN0 (l := 85 * W) (by dsimp only; omega)
    (t := 21 * 10 ^ 9 * W ^ 2) (by nlinarith only [hW_W2, hW]) (s := 21 * 10 ^ 4 * W) (by omega) (by omega)
  have hLeKN : tmNatLe.timeOf (m / d, n) ≤ 500 * W ∧ tmNatLe.spaceOf (m / d, n) ≤ 300 * W := by
    have ht := tmNatLe_timeOf_le (m / d, n); have hs := tmNatLe_spaceOf_le (m / d, n)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hKLeN := comp_cost _ tmNatLe _ hKN hLeKN (l := 90 * W)
    (by rw [pairBitEnc_length natEnc natEnc (m / d, n)]; dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 45 * 10 ^ 9 * W ^ 2) (by nlinarith only [hW_W2, hW]) (s := 25 * 10 ^ 4 * W) (by omega) (by omega)
  have hUΔ := pair_cost _ _ _ hU0 hΔ0 (l := 85 * W) (by dsimp only; omega)
    (t := 120000 * W) (by omega) (s := 2500 * W) (by omega) (by omega)
  have hLeUΔ : tmNatLe.timeOf (u, Δ₀) ≤ 500 * W ∧ tmNatLe.spaceOf (u, Δ₀) ≤ 300 * W := by
    have ht := tmNatLe_timeOf_le (u, Δ₀); have hs := tmNatLe_spaceOf_le (u, Δ₀)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hB1 := comp_cost _ tmNatLe _ hUΔ hLeUΔ (l := 90 * W)
    (by rw [pairBitEnc_length natEnc natEnc (u, Δ₀)]; dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 260000 * W) (by omega) (s := 3000 * W) (by omega) (by omega)
  dsimp only [tmStepDivBoolsA, TM2Spec.weaken]
  exact pair_cost _ _ _ hKLeN hB1 (l := 85 * W)
    (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 10 ^ 11 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3 * 10 ^ 5 * W) (by omega) (by omega)

attribute [irreducible] tmStepDivBoolsA

private noncomputable def tmStepDivFK (M : MulSpec) :
    TM2Spec (pairBitEnc evalDivParamsEnc divEntryEnc) natEnc
      (fun p => logApprox p.1.1.1 p.1.1.2.1 (p.1.2.2.2.2 / p.2.1)) :=
  let mPar := TM2Spec.fst evalDivParamsEnc divEntryEnc
  let mN1 := TM2Spec.comp mPar (TM2Spec.fst nat3Enc (pairBitEnc natEnc nat3Enc))
  let mL := TM2Spec.comp mN1 tm3_1
  let mT := TM2Spec.comp mN1 tm3_2
  let m := TM2Spec.comp (TM2Spec.pair mL (TM2Spec.pair mT tmStepDivK)) (tmLogApprox M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmStepDivFK_cost (M : MulSpec) (p : EvalDivParams × (ℕ × (Bool × ℕ))) {W : ℕ}
    (hW : 4 ≤ W) (hL : p.1.1.1 + 1 ≤ W) (hT : (natEnc p.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc p.1.1.2.2).length ≤ W) (hΔ : (natEnc p.1.2.1).length ≤ W)
    (hu : (natEnc p.1.2.2.1).length ≤ W) (hfx : (natEnc p.1.2.2.2.1).length ≤ 4 * W)
    (hm : (natEnc p.1.2.2.2.2).length + 1 ≤ W)
    (hd : (natEnc p.2.1).length ≤ W) (hfs : (natEnc p.2.2.2).length ≤ 4 * W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmStepDivFK M).timeOf p ≤ 3 * 10 ^ 23 * U ∧
    (tmStepDivFK M).spaceOf p ≤ 12000 * MS + 12 * 10 ^ 9 * W ^ 2 := by
  rcases p with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨Δ₀, ⟨u, ⟨fx, m⟩⟩⟩⟩, ⟨d, ⟨isNeg, fSum⟩⟩⟩
  dsimp only at hL hT hn hΔ hu hfx hm hd hfs ⊢
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hParL : (evalDivParamsEnc ((L, (T, n)), (Δ₀, (u, (fx, m))))).length ≤ 35 * W := by
    rw [evalDivParamsEnc_length]; dsimp only; omega
  have hParL' : (pairBitEnc nat3Enc (pairBitEnc natEnc nat3Enc) ((L, (T, n)), (Δ₀, (u, (fx, m))))).length ≤ 35 * W := hParL
  have hEL : (divEntryEnc (d, (isNeg, fSum))).length ≤ 8 * W := by rw [divEntryEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))).length ≤ 80 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hN1L : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hR2L : (pairBitEnc natEnc nat3Enc (Δ₀, (u, (fx, m)))).length ≤ 16 * W := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only; omega
  have hKL : (natEnc (m / d)).length + 1 ≤ W := by
    have := natEnc_length_div_le m d; omega
  have hFKL : (natEnc (logApprox L T (m / d))).length ≤ 3 * W :=
    natEnc_logApprox_le (L := L) (T := T) (x := m / d) hW (by omega) (by omega)
  have hPar0 := fst_cost evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    (l := 45 * W) (by dsimp only; omega)
  have hN1 := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc natEnc nat3Enc)) _ hPar0
    (fst_cost nat3Enc (pairBitEnc natEnc nat3Enc) ((L, (T, n)), (Δ₀, (u, (fx, m)))) (l := 25 * W) (by dsimp only; omega))
    (l := 125 * W) (by dsimp only; omega) (t := 5000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hL0 := comp_cost _ tm3_1 _ hN1 (tm3_1_cost (L, (T, n)) (W := 4 * W) (by dsimp only; omega))
    (l := 90 * W) (by dsimp only; omega) (t := 15000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hT0 := comp_cost _ tm3_2 _ hN1 (tm3_2_cost (L, (T, n)) (W := 4 * W) (by dsimp only; omega))
    (l := 90 * W) (by dsimp only; omega) (t := 20000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hK0 := tmStepDivK_cost (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    hW hParL hLL (by dsimp only; omega) hn hΔ hu hfx (by dsimp only; omega) hd hfs
  have hTK := pair_cost _ _ _ hT0 hK0 (l := 85 * W) (by dsimp only; omega)
    (t := 21 * 10 ^ 9 * W ^ 2) (by nlinarith only [hW_W2, hW]) (s := 21 * 10 ^ 4 * W) (by omega) (by omega)
  have hLTK := pair_cost _ _ _ hL0 hTK (l := 90 * W)
    (by dsimp only; rw [pairBitEnc_length natEnc natEnc (T, m / d)]; dsimp only; omega)
    (t := 45 * 10 ^ 9 * W ^ 2) (by nlinarith only [hW_W2, hW]) (s := 25 * 10 ^ 4 * W) (by omega) (by omega)
  have hLog : (tmLogApprox M).timeOf (L, (T, m / d)) ≤ 10 ^ 23 * U ∧
      (tmLogApprox M).spaceOf (L, (T, m / d)) ≤ 10000 * MS + 10 ^ 10 * W ^ 2 := by
    set Wl := max L (max (natEnc T).length (natEnc (m / d)).length) + 1
    have hWl : Wl ≤ W := by dsimp only [Wl]; omega
    have ht0 := tmLogApprox_timeOf_le M (L, (T, m / d))
    have hs0 := tmLogApprox_spaceOf_le M (L, (T, m / d))
    dsimp only at ht0 hs0
    have hWl2 : Wl ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWl 2
    have hMm : mulTimeBound M (10 * Wl + 60) ≤ M0 := mulTimeBound_mono M (by omega)
    have hMSm : mulSpace M (10 * Wl + 60) ≤ MS := mulSpace_mono M (by omega)
    have hUt : Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2) ≤ U :=
      Nat.mul_le_mul hWl2 (Nat.add_le_add hMm hWl2)
    constructor
    · calc (tmLogApprox M).timeOf (L, (T, m / d))
          ≤ 10 ^ 23 * Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2) := ht0
        _ = 10 ^ 23 * (Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2)) := by ring
        _ ≤ 10 ^ 23 * U := Nat.mul_le_mul_left _ hUt
    · calc (tmLogApprox M).spaceOf (L, (T, m / d))
          ≤ 10000 * mulSpace M (10 * Wl + 60) + 10 ^ 10 * Wl ^ 2 := hs0
        _ ≤ 10000 * MS + 10 ^ 10 * W ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hMSm) (Nat.mul_le_mul_left _ hWl2)
  dsimp only [tmStepDivFK, TM2Spec.weaken]
  exact comp_cost _ (tmLogApprox M) _ hLTK hLog (l := 95 * W)
    (by dsimp only; rw [pairBitEnc_length natEnc nat2Enc (L, (T, m / d)), nat2Enc_length]; dsimp only; omega)
    (t := 3 * 10 ^ 23 * U) (by nlinarith only [hW2_U, hW_U, hW])
    (s := 12000 * MS + 12 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])

attribute [irreducible] tmStepDivFK

private noncomputable def tmStepDivBoolsB (M : MulSpec) :
    TM2Spec (pairBitEnc evalDivParamsEnc divEntryEnc) (pairBitEnc boolBitEnc boolBitEnc)
      (fun p => (decide (logApprox p.1.1.1 p.1.1.2.1 (p.1.2.2.2.2 / p.2.1) + p.2.2.2 ≤ p.1.2.2.2.1), p.2.2.1)) :=
  let mPar := TM2Spec.fst evalDivParamsEnc divEntryEnc
  let mE := TM2Spec.snd evalDivParamsEnc divEntryEnc
  let mR2 := TM2Spec.comp mPar (TM2Spec.snd nat3Enc (pairBitEnc natEnc nat3Enc))
  let mN2 := TM2Spec.comp mR2 (TM2Spec.snd natEnc nat3Enc)
  let mFX := TM2Spec.comp mN2 tm3_2
  let mBFS := TM2Spec.comp mE (TM2Spec.snd natEnc (pairBitEnc boolBitEnc natEnc))
  let mNeg := TM2Spec.comp mBFS (TM2Spec.fst boolBitEnc natEnc)
  let mFS := TM2Spec.comp mBFS (TM2Spec.snd boolBitEnc natEnc)
  let mSum := TM2Spec.comp (TM2Spec.pair (tmStepDivFK M) mFS) tmNatAdd
  let mB2 := TM2Spec.comp (TM2Spec.pair mSum mFX) tmNatLe
  let m := TM2Spec.pair mB2 mNeg
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmStepDivBoolsB_cost (M : MulSpec) (p : EvalDivParams × (ℕ × (Bool × ℕ))) {W : ℕ}
    (hW : 4 ≤ W) (hL : p.1.1.1 + 1 ≤ W) (hT : (natEnc p.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc p.1.1.2.2).length ≤ W) (hΔ : (natEnc p.1.2.1).length ≤ W)
    (hu : (natEnc p.1.2.2.1).length ≤ W) (hfx : (natEnc p.1.2.2.2.1).length ≤ 4 * W)
    (hm : (natEnc p.1.2.2.2.2).length + 1 ≤ W)
    (hd : (natEnc p.2.1).length ≤ W) (hfs : (natEnc p.2.2.2).length ≤ 4 * W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmStepDivBoolsB M).timeOf p ≤ 12 * 10 ^ 24 * U ∧
    (tmStepDivBoolsB M).spaceOf p ≤ 25000 * MS + 25 * 10 ^ 9 * W ^ 2 := by
  rcases p with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨Δ₀, ⟨u, ⟨fx, m⟩⟩⟩⟩, ⟨d, ⟨isNeg, fSum⟩⟩⟩
  dsimp only at hL hT hn hΔ hu hfx hm hd hfs ⊢
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hParL : (evalDivParamsEnc ((L, (T, n)), (Δ₀, (u, (fx, m))))).length ≤ 35 * W := by
    rw [evalDivParamsEnc_length]; dsimp only; omega
  have hParL' : (pairBitEnc nat3Enc (pairBitEnc natEnc nat3Enc) ((L, (T, n)), (Δ₀, (u, (fx, m))))).length ≤ 35 * W := hParL
  have hEL : (divEntryEnc (d, (isNeg, fSum))).length ≤ 8 * W := by rw [divEntryEnc_length]; dsimp only; omega
  have hEL' : (pairBitEnc natEnc (pairBitEnc boolBitEnc natEnc) (d, (isNeg, fSum))).length ≤ 8 * W := hEL
  have hInL : (pairBitEnc evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))).length ≤ 80 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hN1L : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hN2L : (nat3Enc (u, (fx, m))).length ≤ 13 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hR2L : (pairBitEnc natEnc nat3Enc (Δ₀, (u, (fx, m)))).length ≤ 16 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hBFSL : (pairBitEnc boolBitEnc natEnc (isNeg, fSum)).length ≤ 6 * W := by
    rw [pairBitEnc_length]; dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega
  have hKL : (natEnc (m / d)).length + 1 ≤ W := by
    have := natEnc_length_div_le m d; omega
  have hFKL : (natEnc (logApprox L T (m / d))).length ≤ 3 * W :=
    natEnc_logApprox_le (L := L) (T := T) (x := m / d) hW (by omega) (by omega)
  have hSumL : (natEnc (logApprox L T (m / d) + fSum)).length ≤ 5 * W :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  have hPar0 := fst_cost evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    (l := 45 * W) (by dsimp only; omega)
  have hE0 := snd_cost evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    (l := 45 * W) (by dsimp only; omega)
  have hR2 := comp_cost _ (TM2Spec.snd nat3Enc (pairBitEnc natEnc nat3Enc)) _ hPar0
    (snd_cost nat3Enc (pairBitEnc natEnc nat3Enc) ((L, (T, n)), (Δ₀, (u, (fx, m)))) (l := 25 * W) (by dsimp only; omega))
    (l := 135 * W) (by dsimp only; omega) (t := 5000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hN2 := comp_cost _ (TM2Spec.snd natEnc nat3Enc) _ hR2
    (snd_cost natEnc nat3Enc (Δ₀, (u, (fx, m))) (l := 16 * W) (by dsimp only; omega))
    (l := 115 * W) (by dsimp only; omega) (t := 15000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hFX0 := comp_cost _ tm3_2 _ hN2 (tm3_2_cost (u, (fx, m)) (W := 7 * W) (by dsimp only; omega))
    (l := 105 * W) (by dsimp only; omega) (t := 45000 * W) (by omega) (s := 1600 * W) (by omega) (by omega)
  have hBFS0 := comp_cost _ (TM2Spec.snd natEnc (pairBitEnc boolBitEnc natEnc)) _ hE0
    (snd_cost natEnc (pairBitEnc boolBitEnc natEnc) (d, (isNeg, fSum)) (l := 10 * W) (by dsimp only; omega))
    (l := 100 * W) (by dsimp only; omega) (t := 5000 * W) (by omega) (s := 800 * W) (by omega) (by omega)
  have hNeg0 := comp_cost _ (TM2Spec.fst boolBitEnc natEnc) _ hBFS0
    (fst_cost boolBitEnc natEnc (isNeg, fSum) (l := 6 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 90 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 15000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hFS0 := comp_cost _ (TM2Spec.snd boolBitEnc natEnc) _ hBFS0
    (snd_cost boolBitEnc natEnc (isNeg, fSum) (l := 6 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 95 * W) (by dsimp only; omega) (t := 15000 * W) (by omega) (s := 1200 * W) (by omega) (by omega)
  have hFK0 := tmStepDivFK_cost M (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    hW hL hT hn hΔ hu hfx hm hd hfs
  have hFK : (tmStepDivFK M).timeOf (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum))) ≤ 3 * 10 ^ 23 * U ∧
      (tmStepDivFK M).spaceOf (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum))) ≤ 12000 * MS + 12 * 10 ^ 9 * W ^ 2 := hFK0
  have hFKFS := pair_cost _ _ _ hFK hFS0 (l := 90 * W) (by dsimp only; omega)
    (t := 62 * 10 ^ 22 * U) (by nlinarith only [hW_U, hW])
    (s := 13000 * MS + 13 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hAdd : tmNatAdd.timeOf (logApprox L T (m / d), fSum) ≤ 600 * W ∧
      tmNatAdd.spaceOf (logApprox L T (m / d), fSum) ≤ 300 * W := by
    have ht := tmNatAdd_timeOf_le (logApprox L T (m / d), fSum)
    have hs := tmNatAdd_spaceOf_le (logApprox L T (m / d), fSum)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hSum := comp_cost _ tmNatAdd _ hFKFS hAdd (l := 100 * W)
    (by dsimp only; rw [pairBitEnc_length natEnc natEnc (logApprox L T (m / d), fSum)]; dsimp only; omega)
    (t := 13 * 10 ^ 23 * U) (by nlinarith only [hW_U, hW])
    (s := 15000 * MS + 14 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hSumFX := pair_cost _ _ _ hSum hFX0 (l := 95 * W) (by dsimp only; omega)
    (t := 27 * 10 ^ 23 * U) (by nlinarith only [hW_U, hW])
    (s := 17000 * MS + 16 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hLeSF : tmNatLe.timeOf (logApprox L T (m / d) + fSum, fx) ≤ 600 * W ∧
      tmNatLe.spaceOf (logApprox L T (m / d) + fSum, fx) ≤ 400 * W := by
    have ht := tmNatLe_timeOf_le (logApprox L T (m / d) + fSum, fx)
    have hs := tmNatLe_spaceOf_le (logApprox L T (m / d) + fSum, fx)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hB2 := comp_cost _ tmNatLe _ hSumFX hLeSF (l := 100 * W)
    (by dsimp only; rw [pairBitEnc_length natEnc natEnc (logApprox L T (m / d) + fSum, fx)]; dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 55 * 10 ^ 23 * U) (by nlinarith only [hW_U, hW])
    (s := 20000 * MS + 19 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  dsimp only [tmStepDivBoolsB, TM2Spec.weaken]
  exact pair_cost _ _ _ hB2 hNeg0 (l := 85 * W)
    (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 12 * 10 ^ 24 * U) (by nlinarith only [hW_U, hW])
    (s := 25000 * MS + 25 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])

attribute [irreducible] tmStepDivBoolsB

private noncomputable def tmStepDivBools (M : MulSpec) :
    TM2Spec (pairBitEnc evalDivParamsEnc divEntryEnc) stepDivBoolsOutEnc
      (fun p =>
        let L := p.1.1.1; let T := p.1.1.2.1; let n := p.1.1.2.2
        let Δ₀ := p.1.2.1; let u := p.1.2.2.1; let fx := p.1.2.2.2.1; let m := p.1.2.2.2.2
        let d := p.2.1; let isNeg := p.2.2.1; let fSum := p.2.2.2
        (decide (m / d ≤ n), ((decide (u ≤ Δ₀), decide (logApprox L T (m / d) + fSum ≤ fx)), isNeg))) :=
  let mK := TM2Spec.comp tmStepDivBoolsA (TM2Spec.fst boolBitEnc boolBitEnc)
  let mB1 := TM2Spec.comp tmStepDivBoolsA (TM2Spec.snd boolBitEnc boolBitEnc)
  let mB2 := TM2Spec.comp (tmStepDivBoolsB M) (TM2Spec.fst boolBitEnc boolBitEnc)
  let mNeg := TM2Spec.comp (tmStepDivBoolsB M) (TM2Spec.snd boolBitEnc boolBitEnc)
  let m := TM2Spec.pair mK (TM2Spec.pair (TM2Spec.pair mB1 mB2) mNeg)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmStepDivBools_cost (M : MulSpec) (p : EvalDivParams × (ℕ × (Bool × ℕ))) {W : ℕ}
    (hW : 4 ≤ W) (hL : p.1.1.1 + 1 ≤ W) (hT : (natEnc p.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc p.1.1.2.2).length ≤ W) (hΔ : (natEnc p.1.2.1).length ≤ W)
    (hu : (natEnc p.1.2.2.1).length ≤ W) (hfx : (natEnc p.1.2.2.2.1).length ≤ 4 * W)
    (hm : (natEnc p.1.2.2.2.2).length + 1 ≤ W)
    (hd : (natEnc p.2.1).length ≤ W) (hfs : (natEnc p.2.2.2).length ≤ 4 * W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmStepDivBools M).timeOf p ≤ 35 * 10 ^ 25 * U ∧
    (tmStepDivBools M).spaceOf p ≤ 35000 * MS + 35 * 10 ^ 9 * W ^ 2 := by
  rcases p with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨Δ₀, ⟨u, ⟨fx, m⟩⟩⟩⟩, ⟨d, ⟨isNeg, fSum⟩⟩⟩
  dsimp only at hL hT hn hΔ hu hfx hm hd hfs ⊢
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hParL : (evalDivParamsEnc ((L, (T, n)), (Δ₀, (u, (fx, m))))).length ≤ 35 * W := by
    rw [evalDivParamsEnc_length]; dsimp only; omega
  have hEL : (divEntryEnc (d, (isNeg, fSum))).length ≤ 8 * W := by rw [divEntryEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc evalDivParamsEnc divEntryEnc (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))).length ≤ 80 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hA := tmStepDivBoolsA_cost (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    hW hLL (by dsimp only; omega) hn hΔ hu hfx (by dsimp only; omega) hd hfs
  have hB0 := tmStepDivBoolsB_cost M (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum)))
    hW hL hT hn hΔ hu hfx hm hd hfs
  have hB : (tmStepDivBoolsB M).timeOf (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum))) ≤ 12 * 10 ^ 24 * U ∧
      (tmStepDivBoolsB M).spaceOf (((L, (T, n)), (Δ₀, (u, (fx, m)))), (d, (isNeg, fSum))) ≤ 25000 * MS + 25 * 10 ^ 9 * W ^ 2 := hB0
  have hB1L : ∀ x : Bool × Bool, (pairBitEnc boolBitEnc boolBitEnc x).length = 5 := fun x => by
    rw [pairBitEnc_length]; simp [boolBitEnc]
  have hK := comp_cost _ (TM2Spec.fst boolBitEnc boolBitEnc) _ hA
    (fst_cost boolBitEnc boolBitEnc _ (l := W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 90 * W) (by dsimp only; rw [hB1L]; simp only [boolBitEnc, List.length_singleton]; omega)
    (t := 25 * 10 ^ 10 * W ^ 2) (by nlinarith only [hW_W2, hW]) (s := 4 * 10 ^ 5 * W) (by omega) (by omega)
  have hB1 := comp_cost _ (TM2Spec.snd boolBitEnc boolBitEnc) _ hA
    (snd_cost boolBitEnc boolBitEnc _ (l := W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 90 * W) (by dsimp only; rw [hB1L]; simp only [boolBitEnc, List.length_singleton]; omega)
    (t := 25 * 10 ^ 10 * W ^ 2) (by nlinarith only [hW_W2, hW]) (s := 4 * 10 ^ 5 * W) (by omega) (by omega)
  have hB2 := comp_cost _ (TM2Spec.fst boolBitEnc boolBitEnc) _ hB
    (fst_cost boolBitEnc boolBitEnc _ (l := W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 90 * W) (by dsimp only; rw [hB1L]; simp only [boolBitEnc, List.length_singleton]; omega)
    (t := 25 * 10 ^ 24 * U) (by nlinarith only [hW_U, hW])
    (s := 27000 * MS + 27 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hNeg := comp_cost _ (TM2Spec.snd boolBitEnc boolBitEnc) _ hB
    (snd_cost boolBitEnc boolBitEnc _ (l := W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 90 * W) (by dsimp only; rw [hB1L]; simp only [boolBitEnc, List.length_singleton]; omega)
    (t := 25 * 10 ^ 24 * U) (by nlinarith only [hW_U, hW])
    (s := 27000 * MS + 27 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hB12 := pair_cost _ _ _ hB1 hB2 (l := 85 * W)
    (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 52 * 10 ^ 24 * U) (by nlinarith only [hW2_U, hW_U, hW])
    (s := 30000 * MS + 30 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hB12N := pair_cost _ _ _ hB12 hNeg (l := 85 * W)
    (by dsimp only; rw [hB1L]; simp only [boolBitEnc, List.length_singleton]; omega)
    (t := 16 * 10 ^ 25 * U) (by nlinarith only [hW_U, hW])
    (s := 32000 * MS + 32 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  dsimp only [tmStepDivBools, TM2Spec.weaken]
  exact pair_cost _ _ _ hK hB12N (l := 90 * W)
    (by dsimp only; rw [pairBitEnc_length (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc, hB1L]
        simp only [boolBitEnc, List.length_singleton]; omega)
    (t := 35 * 10 ^ 25 * U) (by nlinarith only [hW2_U, hW_U, hW])
    (s := 35000 * MS + 35 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])

attribute [irreducible] tmStepDivBools

/-- Named pure functions for `tmEvalDivsPrep` and `tmEvalDivsPost` (avoids kernel `isDefEq` unfolding). -/
private def evalDivsPrepFn (a : (EvalDivParams × (ℕ × ℕ)) × (ℕ × (Bool × ℕ))) :
    StepDivBoolsOut × (EvalDivParams × (ℕ × ℕ)) :=
  let par := a.1.1; let acc := a.1.2; let e := a.2
  ((decide (par.2.2.2.2 / e.1 ≤ par.1.2.2),
    ((decide (par.2.2.1 ≤ par.2.1), decide (logApprox par.1.1 par.1.2.1 (par.2.2.2.2 / e.1) + e.2.2 ≤ par.2.2.2.1)), e.2.1)),
   (par, acc))

private def evalDivsPostFn (b : StepDivBoolsOut × (EvalDivParams × (ℕ × ℕ))) :
    List Unit × (EvalDivParams × (ℕ × ℕ)) :=
  ([], (b.2.1, if b.1.1 then stepDivUpdate (b.1.2.1, (b.1.2.2, b.2.2)) else b.2.2))

private lemma nat2Enc_stepDivUpdate_le {W : ℕ} (hW : 4 ≤ W) (b1 b2 isNeg : Bool) (acc : ℕ × ℕ)
    (h1 : (natEnc acc.1).length ≤ 4 * W) (h2 : (natEnc acc.2).length ≤ 4 * W) :
    (nat2Enc (stepDivUpdate ((b1, b2), (isNeg, acc)))).length ≤ 15 * W := by
  have hs1 := natEnc_length_succ_le acc.1
  have hs2 := natEnc_length_succ_le acc.2
  cases b1 <;> cases b2 <;> cases isNeg <;>
    (simp only [stepDivUpdate, nat2Enc_length, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
     omega)

private noncomputable def tmEvalDivsPrep (M : MulSpec) :
    TM2Spec (pairBitEnc (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc)
      (pairBitEnc stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc)) evalDivsPrepFn :=
  let mSt := TM2Spec.fst (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc
  let mPar := TM2Spec.comp mSt (TM2Spec.fst evalDivParamsEnc nat2Enc)
  let mE := TM2Spec.snd (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc
  let mBools := TM2Spec.comp (TM2Spec.pair mPar mE) (tmStepDivBools M)
  let m := TM2Spec.pair mBools mSt
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEvalDivsPrep_cost (M : MulSpec)
    (a : (EvalDivParams × (ℕ × ℕ)) × (ℕ × (Bool × ℕ))) {W : ℕ}
    (hW : 4 ≤ W) (hL : a.1.1.1.1 + 1 ≤ W) (hT : (natEnc a.1.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc a.1.1.1.2.2).length ≤ W) (hΔ : (natEnc a.1.1.2.1).length ≤ W)
    (hu : (natEnc a.1.1.2.2.1).length ≤ W) (hfx : (natEnc a.1.1.2.2.2.1).length ≤ 4 * W)
    (hm : (natEnc a.1.1.2.2.2.2).length + 1 ≤ W)
    (hacc1 : (natEnc a.1.2.1).length ≤ 4 * W) (hacc2 : (natEnc a.1.2.2).length ≤ 4 * W)
    (hd : (natEnc a.2.1).length ≤ W) (hfs : (natEnc a.2.2.2).length ≤ 4 * W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmEvalDivsPrep M).timeOf a ≤ 2 * 10 ^ 27 * U ∧
    (tmEvalDivsPrep M).spaceOf a ≤ 45000 * MS + 45 * 10 ^ 9 * W ^ 2 := by
  rcases a with ⟨⟨par, acc⟩, e⟩
  rcases par with ⟨⟨L, ⟨T, n⟩⟩, ⟨Δ₀, ⟨u, ⟨fx, m0⟩⟩⟩⟩
  rcases e with ⟨d, ⟨isNeg, fSum⟩⟩
  dsimp only at hL hT hn hΔ hu hfx hm hacc1 hacc2 hd hfs ⊢
  set par := ((L, (T, n)), (Δ₀, (u, (fx, m0))))
  set e := (d, (isNeg, fSum))
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hParL : (evalDivParamsEnc par).length ≤ 35 * W := by rw [evalDivParamsEnc_length]; dsimp only [par]; omega
  have hAccL : (nat2Enc acc).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hStL : (pairBitEnc evalDivParamsEnc nat2Enc (par, acc)).length ≤ 85 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hEL : (divEntryEnc e).length ≤ 8 * W := by rw [divEntryEnc_length]; dsimp only [e]; omega
  have hInL : (pairBitEnc (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc ((par, acc), e)).length ≤ 180 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hParEL : (pairBitEnc evalDivParamsEnc divEntryEnc (par, e)).length ≤ 80 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hSt0 := fst_cost (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc ((par, acc), e)
    (l := 95 * W) (by dsimp only; omega)
  have hE0 := snd_cost (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc ((par, acc), e)
    (l := 95 * W) (by dsimp only; omega)
  have hPar0 := comp_cost _ (TM2Spec.fst evalDivParamsEnc nat2Enc) _ hSt0
    (fst_cost evalDivParamsEnc nat2Enc (par, acc) (l := 50 * W) (by dsimp only; omega))
    (l := 305 * W) (by dsimp only; omega) (t := 12000 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hParE := pair_cost _ _ _ hPar0 hE0 (l := 230 * W) (by dsimp only; omega)
    (t := 35000 * W) (by omega) (s := 3000 * W) (by omega) (by omega)
  have hBools0 := tmStepDivBools_cost M (par, e) hW hL hT hn hΔ hu hfx hm hd hfs
  have hBools0' : (tmStepDivBools M).timeOf (par, e) ≤ 35 * 10 ^ 25 * U ∧
      (tmStepDivBools M).spaceOf (par, e) ≤ 35000 * MS + 35 * 10 ^ 9 * W ^ 2 := hBools0
  have hBools := comp_cost _ (tmStepDivBools M) _ hParE hBools0' (l := 270 * W)
    (by dsimp only; rw [stepDivBoolsOutEnc_length]; omega)
    (t := 72 * 10 ^ 25 * U) (by nlinarith only [hW_U, hW])
    (s := 40000 * MS + 40 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  dsimp only [tmEvalDivsPrep, TM2Spec.weaken]
  exact pair_cost _ _ _ hBools hSt0 (l := 280 * W)
    (by dsimp only; rw [stepDivBoolsOutEnc_length]; omega)
    (t := 2 * 10 ^ 27 * U) (by nlinarith only [hW_U, hW])
    (s := 45000 * MS + 45 * 10 ^ 9 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])

attribute [irreducible] tmEvalDivsPrep

private noncomputable def tmEvalDivsPost :
    TM2Spec (pairBitEnc stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc))
      (pairBitEnc (listBitEnc unitEnc) (pairBitEnc evalDivParamsEnc nat2Enc)) evalDivsPostFn :=
  let eMid := pairBitEnc stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc)
  let mFst := TM2Spec.fst stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc)
  let mSnd := TM2Spec.snd stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc)
  let mTest := TM2Spec.comp mFst (TM2Spec.fst boolBitEnc (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc))
  let mRestB := TM2Spec.comp mFst (TM2Spec.snd boolBitEnc (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc))
  let mB12 := TM2Spec.comp mRestB (TM2Spec.fst (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc)
  let mNeg := TM2Spec.comp mRestB (TM2Spec.snd (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc)
  let mParM := TM2Spec.comp mSnd (TM2Spec.fst evalDivParamsEnc nat2Enc)
  let mAccM := TM2Spec.comp mSnd (TM2Spec.snd evalDivParamsEnc nat2Enc)
  let mUpd := TM2Spec.comp (TM2Spec.pair mB12 (TM2Spec.pair mNeg mAccM)) tmStepDivUpdate
  let mAcc' := TM2Spec.cond mTest mUpd mAccM
  let m := TM2Spec.pair (TM2Spec.const eMid (listBitEnc unitEnc) []) (TM2Spec.pair mParM mAcc')
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEvalDivsPost_cost (b : StepDivBoolsOut × (EvalDivParams × (ℕ × ℕ))) {W : ℕ}
    (hW : 4 ≤ W) (hParL : (evalDivParamsEnc b.2.1).length ≤ 35 * W)
    (hacc1 : (natEnc b.2.2.1).length ≤ 4 * W) (hacc2 : (natEnc b.2.2.2).length ≤ 4 * W) :
    tmEvalDivsPost.timeOf b ≤ 2 * 10 ^ 7 * W ∧ tmEvalDivsPost.spaceOf b ≤ 25000 * W := by
  rcases b with ⟨bs, ⟨par, acc⟩⟩
  dsimp only at hParL hacc1 hacc2 ⊢
  have hAccL : (nat2Enc acc).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hStL : (pairBitEnc evalDivParamsEnc nat2Enc (par, acc)).length ≤ 85 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hBsL : (stepDivBoolsOutEnc bs).length = 17 := stepDivBoolsOutEnc_length bs
  have hBsL' : (pairBitEnc boolBitEnc (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc) bs).length = 17 := hBsL
  have hMidL : (pairBitEnc stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc) (bs, (par, acc))).length ≤ 100 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  set acc' := if bs.1 then stepDivUpdate (bs.2.1, (bs.2.2, acc)) else acc
  have hUpdL : (nat2Enc (stepDivUpdate (bs.2.1, (bs.2.2, acc)))).length ≤ 15 * W :=
    nat2Enc_stepDivUpdate_le hW bs.2.1.1 bs.2.1.2 bs.2.2 acc hacc1 hacc2
  have hAcc'L : (nat2Enc acc').length ≤ 15 * W := by
    dsimp only [acc']; split_ifs <;> omega
  have hSt'L : (pairBitEnc evalDivParamsEnc nat2Enc (par, acc')).length ≤ 88 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hRestBL : (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc bs.2).length = 13 := by
    rw [pairBitEnc_length, pairBitEnc_length]; simp [boolBitEnc]
  have hB12L : (pairBitEnc boolBitEnc boolBitEnc bs.2.1).length = 5 := by
    rw [pairBitEnc_length]; simp [boolBitEnc]
  have hFstM := fst_cost stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc) (bs, (par, acc))
    (l := 95 * W) (by dsimp only; omega)
  have hSndM := snd_cost stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc) (bs, (par, acc))
    (l := 95 * W) (by dsimp only; omega)
  have hTest := comp_cost _ (TM2Spec.fst boolBitEnc (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc)) _ hFstM
    (fst_cost boolBitEnc (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc) bs (l := 6 * W)
      (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 110 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 6000 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hRestB := comp_cost _ (TM2Spec.snd boolBitEnc (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc)) _ hFstM
    (snd_cost boolBitEnc (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc) bs (l := 6 * W)
      (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 115 * W) (by dsimp only; omega) (t := 6000 * W) (by omega) (s := 1500 * W) (by omega) (by omega)
  have hB12 := comp_cost _ (TM2Spec.fst (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc) _ hRestB
    (fst_cost (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc bs.2 (l := 4 * W)
      (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 110 * W) (by dsimp only; omega) (t := 15000 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hNeg := comp_cost _ (TM2Spec.snd (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc) _ hRestB
    (snd_cost (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc bs.2 (l := 4 * W)
      (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega))
    (l := 110 * W) (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 15000 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hParM := comp_cost _ (TM2Spec.fst evalDivParamsEnc nat2Enc) _ hSndM
    (fst_cost evalDivParamsEnc nat2Enc (par, acc) (l := 50 * W) (by dsimp only; omega))
    (l := 230 * W) (by dsimp only; omega) (t := 10000 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hAccM := comp_cost _ (TM2Spec.snd evalDivParamsEnc nat2Enc) _ hSndM
    (snd_cost evalDivParamsEnc nat2Enc (par, acc) (l := 50 * W) (by dsimp only; omega))
    (l := 205 * W) (by dsimp only; omega) (t := 10000 * W) (by omega) (s := 2000 * W) (by omega) (by omega)
  have hNegAcc := pair_cost _ _ _ hNeg hAccM (l := 120 * W)
    (by dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 55000 * W) (by omega) (s := 3000 * W) (by omega) (by omega)
  have hUpdIn := pair_cost _ _ _ hB12 hNegAcc (l := 125 * W)
    (by rw [pairBitEnc_length boolBitEnc nat2Enc (bs.2.2, acc)]; dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 150000 * W) (by omega) (s := 4000 * W) (by omega) (by omega)
  have hUpd := comp_cost _ tmStepDivUpdate _ hUpdIn
    (tmStepDivUpdate_cost (bs.2.1, (bs.2.2, acc)) hW hacc1 hacc2) (l := 140 * W)
    (by dsimp only
        rw [stepDivUpdEnc, pairBitEnc_length (pairBitEnc boolBitEnc boolBitEnc) (pairBitEnc boolBitEnc nat2Enc),
          pairBitEnc_length boolBitEnc nat2Enc]
        dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 1400000 * W) (by omega) (s := 12000 * W) (by omega) (by omega)
  have hAcc' := cond_cost_both _ _ _ (bs, (par, acc)) hTest hUpd hAccM (l := 120 * W)
    (by dsimp only; change _ + (nat2Enc acc').length + 1 ≤ _; omega)
    (t := 3000000 * W) (by omega) (by omega) (s := 14000 * W) (by omega) (by omega) (by omega)
  have hOutSt := pair_cost _ _ _ hParM hAcc' (l := 160 * W)
    (by dsimp only; change _ + _ + (nat2Enc acc').length + 1 ≤ _; omega)
    (t := 6200000 * W) (by omega) (s := 16000 * W) (by omega) (by omega)
  have hNil := const_cost (pairBitEnc stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc))
    (listBitEnc unitEnc) [] (bs, (par, acc)) (l := 105 * W)
    (by have h0 : (listBitEnc unitEnc []).length = 0 := rfl; rw [h0]; omega)
  dsimp only [tmEvalDivsPost, TM2Spec.weaken]
  exact pair_cost _ _ (bs, (par, acc)) hNil hOutSt (l := 200 * W)
    (by dsimp only; have h0 : (listBitEnc unitEnc []).length = 0 := rfl
        change _ + (listBitEnc unitEnc []).length + (pairBitEnc evalDivParamsEnc nat2Enc (par, acc')).length + 1 ≤ _
        rw [h0]; omega)
    (t := 2 * 10 ^ 7 * W) (by omega) (s := 25000 * W) (by omega) (by omega)

attribute [irreducible] tmEvalDivsPost

private lemma evalDivsStep_eq_comp (a : (EvalDivParams × (ℕ × ℕ)) × (ℕ × (Bool × ℕ))) :
    evalDivsPostFn (evalDivsPrepFn a) = evalDivsStep a := by
  rcases a with ⟨⟨⟨⟨L, ⟨T, n⟩⟩, ⟨Δ₀, ⟨u, ⟨fx, m0⟩⟩⟩⟩, acc⟩, ⟨d, ⟨isNeg, fSum⟩⟩⟩
  dsimp only [evalDivsPostFn, evalDivsPrepFn, evalDivsStep, stepDivCorr, stepDivUpdate]
  by_cases hk : m0 / d ≤ n
  · simp only [hk, decide_eq_true_eq, ↓reduceIte]
  · simp only [hk, decide_eq_true_eq, ↓reduceIte]

private noncomputable def tmEvalDivsStep (M : MulSpec) :
    TM2Spec (pairBitEnc (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc)
      (pairBitEnc (listBitEnc unitEnc) (pairBitEnc evalDivParamsEnc nat2Enc)) evalDivsStep :=
  let m := TM2Spec.comp (tmEvalDivsPrep M) tmEvalDivsPost
  m.weaken evalDivsStep_eq_comp m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEvalDivsStep_cost (M : MulSpec)
    (a : (EvalDivParams × (ℕ × ℕ)) × (ℕ × (Bool × ℕ))) {W : ℕ}
    (hW : 4 ≤ W) (hL : a.1.1.1.1 + 1 ≤ W) (hT : (natEnc a.1.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc a.1.1.1.2.2).length ≤ W) (hΔ : (natEnc a.1.1.2.1).length ≤ W)
    (hu : (natEnc a.1.1.2.2.1).length ≤ W) (hfx : (natEnc a.1.1.2.2.2.1).length ≤ 4 * W)
    (hm : (natEnc a.1.1.2.2.2.2).length + 1 ≤ W)
    (hacc1 : (natEnc a.1.2.1).length ≤ 4 * W) (hacc2 : (natEnc a.1.2.2).length ≤ 4 * W)
    (hd : (natEnc a.2.1).length ≤ W) (hfs : (natEnc a.2.2.2).length ≤ 4 * W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmEvalDivsStep M).timeOf a ≤ 5 * 10 ^ 27 * U ∧
    (tmEvalDivsStep M).spaceOf a ≤ 50000 * MS + 5 * 10 ^ 10 * W ^ 2 := by
  rcases a with ⟨⟨par, acc⟩, e⟩
  rcases par with ⟨⟨L, ⟨T, n⟩⟩, ⟨Δ₀, ⟨u, ⟨fx, m0⟩⟩⟩⟩
  rcases e with ⟨d, ⟨isNeg, fSum⟩⟩
  dsimp only at hL hT hn hΔ hu hfx hm hacc1 hacc2 hd hfs ⊢
  set par := ((L, (T, n)), (Δ₀, (u, (fx, m0))))
  set e := (d, (isNeg, fSum))
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hParL : (evalDivParamsEnc par).length ≤ 35 * W := by rw [evalDivParamsEnc_length]; dsimp only [par]; omega
  have hAccL : (nat2Enc acc).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hStL : (pairBitEnc evalDivParamsEnc nat2Enc (par, acc)).length ≤ 85 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hEL : (divEntryEnc e).length ≤ 8 * W := by rw [divEntryEnc_length]; dsimp only [e]; omega
  have hInL : (pairBitEnc (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc ((par, acc), e)).length ≤ 180 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPrep0 := tmEvalDivsPrep_cost M ((par, acc), e) hW hL hT hn hΔ hu hfx hm hacc1 hacc2 hd hfs
  have hPrep : (tmEvalDivsPrep M).timeOf ((par, acc), e) ≤ 2 * 10 ^ 27 * U ∧
      (tmEvalDivsPrep M).spaceOf ((par, acc), e) ≤ 45000 * MS + 45 * 10 ^ 9 * W ^ 2 := hPrep0
  have hPost := tmEvalDivsPost_cost
    ((decide (m0 / d ≤ n), ((decide (u ≤ Δ₀), decide (logApprox L T (m0 / d) + fSum ≤ fx)), isNeg)), (par, acc))
    hW hParL hacc1 hacc2
  have hAcc'L : (nat2Enc (if decide (m0 / d ≤ n) = true then
      stepDivUpdate ((decide (u ≤ Δ₀), decide (logApprox L T (m0 / d) + fSum ≤ fx)), (isNeg, acc))
      else acc)).length ≤ 15 * W := by
    have hUpd := nat2Enc_stepDivUpdate_le hW (decide (u ≤ Δ₀)) (decide (logApprox L T (m0 / d) + fSum ≤ fx)) isNeg acc hacc1 hacc2
    by_cases hk : m0 / d ≤ n <;> simp only [hk, decide_eq_true_eq, ↓reduceIte] <;> omega
  have hMidL : (pairBitEnc stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc)
      (evalDivsPrepFn ((par, acc), e))).length ≤ 100 * W := by
    dsimp only [evalDivsPrepFn]
    rw [pairBitEnc_length stepDivBoolsOutEnc (pairBitEnc evalDivParamsEnc nat2Enc)]
    dsimp only; rw [stepDivBoolsOutEnc_length]; omega
  have hOutL : (pairBitEnc (listBitEnc unitEnc) (pairBitEnc evalDivParamsEnc nat2Enc)
      (evalDivsPostFn (evalDivsPrepFn ((par, acc), e)))).length ≤ 95 * W := by
    dsimp only [evalDivsPrepFn, evalDivsPostFn]
    rw [pairBitEnc_length (listBitEnc unitEnc) (pairBitEnc evalDivParamsEnc nat2Enc),
        pairBitEnc_length evalDivParamsEnc nat2Enc]
    dsimp only; have h0 : (listBitEnc unitEnc []).length = 0 := rfl; rw [h0]
    have hParL0 : (evalDivParamsEnc par).length ≤ 35 * W := hParL
    change 2 * 0 + 2 + (2 * (evalDivParamsEnc par).length + 2 +
      (nat2Enc (if decide (m0 / d ≤ n) = true then
        stepDivUpdate ((decide (u ≤ Δ₀), decide (logApprox L T (m0 / d) + fSum ≤ fx)), (isNeg, acc))
        else acc)).length) ≤ _
    omega
  dsimp only [tmEvalDivsStep, TM2Spec.weaken]
  exact comp_cost (tmEvalDivsPrep M) tmEvalDivsPost ((par, acc), e) hPrep hPost (l := 400 * W)
    (by omega)
    (t := 5 * 10 ^ 27 * U) (by nlinarith only [hW_U, hW])
    (s := 50000 * MS + 5 * 10 ^ 10 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])

attribute [irreducible] tmEvalDivsStep

private noncomputable def tmEvalDivsCorr (M : MulSpec) :
    TM2Spec (pairBitEnc (pairBitEnc evalDivParamsEnc nat2Enc) (listBitEnc divEntryEnc)) nat2Enc
      (fun a => evalDivsCorr a.1.1.1.1 a.1.1.1.2.1 a.1.1.1.2.2 a.1.1.2.1 a.1.1.2.2.1
        a.1.1.2.2.2.1 a.1.1.2.2.2.2 a.2 a.1.2) :=
  let mScan := tmListScanStream (tmEvalDivsStep M)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst (pairBitEnc evalDivParamsEnc nat2Enc) (listBitEnc unitEnc))
  let m := TM2Spec.comp mSt (TM2Spec.snd evalDivParamsEnc nat2Enc)
  m.weaken (fun a => by rw [(listScanRev_evalDivsStep a.1.1 a.2 a.1.2).1])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEvalDivsCorr_cost (M : MulSpec)
    (a : (EvalDivParams × (ℕ × ℕ)) × List (ℕ × (Bool × ℕ))) {W : ℕ}
    (hW : 4 ≤ W) (hL : a.1.1.1.1 + 1 ≤ W) (hT : (natEnc a.1.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc a.1.1.1.2.2).length + 1 ≤ W) (hΔ : (natEnc a.1.1.2.1).length ≤ W)
    (hu : (natEnc a.1.1.2.2.1).length ≤ W) (hfx : (natEnc a.1.1.2.2.2.1).length ≤ 4 * W)
    (hm : (natEnc a.1.1.2.2.2.2).length + 1 ≤ W)
    (hAccBd : a.1.2.1 + a.1.2.2 + a.2.length ≤ (2 * a.1.1.1.2.2 + 2) ^ 2)
    (hDivs : ∀ e ∈ a.2, (natEnc e.1).length ≤ W ∧ (natEnc e.2.2).length ≤ 4 * W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmEvalDivsCorr M).timeOf a ≤ 10 ^ 29 * (a.2.length + 1) * U ∧
    (tmEvalDivsCorr M).spaceOf a ≤ 70000 * MS + 7 * 10 ^ 10 * W ^ 2 + 1000 * (a.2.length + 1) * W := by
  rcases a with ⟨⟨par, acc⟩, divs⟩
  rcases par with ⟨⟨L, ⟨T, n⟩⟩, ⟨Δ₀, ⟨u, ⟨fx, m0⟩⟩⟩⟩
  dsimp only at hL hT hn hΔ hu hfx hm hAccBd hDivs ⊢
  set par : EvalDivParams := ((L, (T, n)), (Δ₀, (u, (fx, m0))))
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  set DW := divs.length * W
  have hDW1 : (divs.length + 1) * W = DW + W := by dsimp only [DW]; ring
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hDW_U : DW ≤ (divs.length + 1) * U := by
    calc DW = divs.length * W := rfl
      _ ≤ (divs.length + 1) * W := Nat.mul_le_mul_right W (by omega)
      _ ≤ (divs.length + 1) * U := Nat.mul_le_mul_left _ hW_U
  have hParL : (evalDivParamsEnc par).length ≤ 35 * W := by rw [evalDivParamsEnc_length]; dsimp only [par]; omega
  have hDivsL : (listBitEnc divEntryEnc divs).length ≤ 18 * DW := by
    have hmem : ∀ e ∈ divs, (divEntryEnc e).length ≤ 8 * W := fun e he => by
      have := hDivs e he; rw [divEntryEnc_length]; omega
    have h1 := listBitEnc_length_le_mul divEntryEnc hmem
    have h2 : divs.length * (2 * (8 * W) + 2) ≤ 18 * DW := by dsimp only [DW]; nlinarith only [hW]
    omega
  -- Direct induction for `listScanTime` and `listScanSpace` over `divs`
  have hScanTS :
      ∀ (ds : List (ℕ × (Bool × ℕ))) (ac : ℕ × ℕ),
        ac.1 + ac.2 + ds.length ≤ (2 * n + 2) ^ 2 →
        (∀ e ∈ ds, (natEnc e.1).length ≤ W ∧ (natEnc e.2.2).length ≤ 4 * W) →
        listScanTime (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc unitEnc evalDivsStep
          (tmEvalDivsStep M).timeOf (par, ac) ds ≤ 11 * 10 ^ 27 * ds.length * U ∧
        listScanSpace (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc unitEnc evalDivsStep
          (tmEvalDivsStep M).spaceOf (par, ac) ds ≤ 50000 * MS + 51 * 10 ^ 9 * W ^ 2 := by
    intro ds
    induction ds with
    | nil =>
        intro ac hac _
        have hac1 : (natEnc ac.1).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
        have hac2 : (natEnc ac.2).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
        have hStL : (pairBitEnc evalDivParamsEnc nat2Enc (par, ac)).length ≤ 85 * W := by
          rw [pairBitEnc_length, nat2Enc_length]; dsimp only; omega
        simp only [listScanTime, listScanSpace, List.length_nil, mul_zero, zero_mul, Nat.zero_le, true_and]
        linarith [hStL, hW_W2, Nat.zero_le MS, hW]
    | cons e es ih =>
        intro ac hac hds
        have hac1 : (natEnc ac.1).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
        have hac2 : (natEnc ac.2).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
        have heW := hds e (List.mem_cons_self ..)
        set ac' := stepDivCorr L T n Δ₀ u fx m0 ac e
        have hac'_le : ac'.1 + ac'.2 ≤ ac.1 + ac.2 + 1 := by
          dsimp only [ac', stepDivCorr]; split_ifs <;> omega
        have hac'1 : (natEnc ac'.1).length ≤ 4 * W :=
          natEnc_le_4W_of_le_sq hW hn (by simp only [List.length_cons] at hac; omega)
        have hac'2 : (natEnc ac'.2).length ≤ 4 * W :=
          natEnc_le_4W_of_le_sq hW hn (by simp only [List.length_cons] at hac; omega)
        have hStL : (pairBitEnc evalDivParamsEnc nat2Enc (par, ac)).length ≤ 85 * W := by
          rw [pairBitEnc_length, nat2Enc_length]; dsimp only; omega
        have hSt'L : (pairBitEnc evalDivParamsEnc nat2Enc (par, ac')).length ≤ 85 * W := by
          rw [pairBitEnc_length, nat2Enc_length]; dsimp only; omega
        have hEL : (divEntryEnc e).length ≤ 8 * W := by rw [divEntryEnc_length]; omega
        have hStep := tmEvalDivsStep_cost M ((par, ac), e) hW hL hT (by dsimp only [par]; omega) hΔ hu hfx hm hac1 hac2 heW.1 heW.2
        have hStep1 : (tmEvalDivsStep M).timeOf ((par, ac), e) ≤ 5 * 10 ^ 27 * U := hStep.1
        have hStep2 : (tmEvalDivsStep M).spaceOf ((par, ac), e) ≤ 50000 * MS + 5 * 10 ^ 10 * W ^ 2 := hStep.2
        have hStepEq : evalDivsStep ((par, ac), e) = ([], (par, ac')) := rfl
        have hih := ih ac' (by simp only [List.length_cons] at hac; omega)
          (fun x hx => hds x (List.mem_cons_of_mem e hx))
        have hnilU : (listBitEnc unitEnc []).length = 0 := rfl
        simp only [listScanTime, listScanSpace, hStepEq, hnilU, List.length_cons]
        constructor
        · have hcur : 2 * (tmEvalDivsStep M).timeOf ((par, ac), e) +
              18 * (pairBitEnc evalDivParamsEnc nat2Enc (par, ac)).length +
              12 * (divEntryEnc e).length + 16 * 0 +
              12 * (pairBitEnc evalDivParamsEnc nat2Enc (par, ac')).length + 50 ≤ 11 * 10 ^ 27 * U := by
            nlinarith only [hStep1, hStL, hEL, hSt'L, hW_U, hW]
          have hmul : 11 * 10 ^ 27 * (es.length + 1) * U = 11 * 10 ^ 27 * U + 11 * 10 ^ 27 * es.length * U := by ring
          omega
        · refine max_le (max_le ?_ ?_) hih.2
          · linarith [hStep2, hW_W2, Nat.zero_le MS, hW]
          · linarith [hStL, hEL, hSt'L, hW_W2, Nat.zero_le MS, hW]
  have hTS := hScanTS divs acc hAccBd hDivs
  have hSpec := listScanRev_evalDivsStep par divs acc
  set accOut := evalDivsCorr L T n Δ₀ u fx m0 divs acc
  have hAccOut_le : accOut.1 + accOut.2 ≤ acc.1 + acc.2 + divs.length := evalDivsCorr_add_le ..
  have hAcc01 : (natEnc acc.1).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
  have hAcc02 : (natEnc acc.2).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
  have hAccOut1 : (natEnc accOut.1).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
  have hAccOut2 : (natEnc accOut.2).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
  have hSt0L : (pairBitEnc evalDivParamsEnc nat2Enc (par, acc)).length ≤ 85 * W := by
    rw [pairBitEnc_length, nat2Enc_length]; dsimp only; omega
  have hStOutL : (pairBitEnc evalDivParamsEnc nat2Enc (par, accOut)).length ≤ 85 * W := by
    rw [pairBitEnc_length, nat2Enc_length]; dsimp only; omega
  have hAccOutL : (nat2Enc accOut).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hInL : (pairBitEnc (pairBitEnc evalDivParamsEnc nat2Enc) (listBitEnc divEntryEnc) ((par, acc), divs)).length ≤
      180 * W + 18 * DW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hnilU : (listBitEnc unitEnc []).length = 0 := rfl
  have hScan : (tmListScanStream (tmEvalDivsStep M)).timeOf ((par, acc), divs) ≤
      12 * 10 ^ 27 * (divs.length + 1) * U ∧
      (tmListScanStream (tmEvalDivsStep M)).spaceOf ((par, acc), divs) ≤
      55000 * MS + 55 * 10 ^ 9 * W ^ 2 + 100 * (divs.length + 1) * W := by
    have ht0 := tmListScanStream_timeOf_le (tmEvalDivsStep M) ((par, acc), divs)
    have hs0 := tmListScanStream_spaceOf_le (tmEvalDivsStep M) ((par, acc), divs)
    dsimp only at ht0 hs0
    rw [hSpec.1] at ht0 hs0
    rw [hSpec.2, hnilU] at hs0
    have hdU : divs.length * U ≤ (divs.length + 1) * U := Nat.mul_le_mul_right U (by omega)
    constructor
    · change _ ≤ 8 * (pairBitEnc evalDivParamsEnc nat2Enc (par, acc)).length +
          6 * (listBitEnc divEntryEnc divs).length +
          8 * (pairBitEnc evalDivParamsEnc nat2Enc (par, accOut)).length +
          listScanTime (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc unitEnc evalDivsStep
            (tmEvalDivsStep M).timeOf (par, acc) divs + 32 at ht0
      nlinarith only [ht0, hSt0L, hDivsL, hStOutL, hTS.1, hDW_U, hW_U, hdU, hW]
    · change _ ≤ 3 * (pairBitEnc evalDivParamsEnc nat2Enc (par, acc)).length +
          2 * (listBitEnc divEntryEnc divs).length +
          2 * (pairBitEnc evalDivParamsEnc nat2Enc (par, accOut)).length + 0 +
          listScanSpace (pairBitEnc evalDivParamsEnc nat2Enc) divEntryEnc unitEnc evalDivsStep
            (tmEvalDivsStep M).spaceOf (par, acc) divs + 5 at hs0
      have h100 : 100 * (divs.length + 1) * W = 100 * DW + 100 * W := by dsimp only [DW]; ring
      linarith [hs0, hSt0L, hDivsL, hStOutL, hTS.2, h100, hW_W2, Nat.zero_le MS, Nat.zero_le DW, hW]
  have hFst := fst_cost (pairBitEnc evalDivParamsEnc nat2Enc) (listBitEnc unitEnc)
    (listScanRev evalDivsStep (par, acc) divs) (l := 90 * W)
    (by rw [hSpec.1, hSpec.2, hnilU]; omega)
  have hSt := comp_cost _ (TM2Spec.fst (pairBitEnc evalDivParamsEnc nat2Enc) (listBitEnc unitEnc))
    ((par, acc), divs) hScan hFst (l := 450 * W + 20 * DW)
    (by dsimp only; rw [pairBitEnc_length (pairBitEnc evalDivParamsEnc nat2Enc) (listBitEnc unitEnc),
          hSpec.1, hSpec.2, hnilU]; omega)
    (t := 25 * 10 ^ 27 * (divs.length + 1) * U) (by nlinarith only [hDW_U, hW_U, hW])
    (s := 60000 * MS + 60 * 10 ^ 9 * W ^ 2 + 400 * (divs.length + 1) * W)
    (by have h400 : 400 * (divs.length + 1) * W = 400 * DW + 400 * W := by dsimp only [DW]; ring
        have h100 : 100 * (divs.length + 1) * W = 100 * DW + 100 * W := by dsimp only [DW]; ring
        linarith [h400, h100, hW_W2, Nat.zero_le MS, Nat.zero_le DW, hW])
    (by have h400 : 400 * (divs.length + 1) * W = 400 * DW + 400 * W := by dsimp only [DW]; ring
        linarith [h400, hW_W2, Nat.zero_le MS, Nat.zero_le DW, hW])
  have hSnd := snd_cost evalDivParamsEnc nat2Enc (par, accOut) (l := 50 * W) (by dsimp only; omega)
  dsimp only [tmEvalDivsCorr, TM2Spec.weaken]
  exact comp_cost _ (TM2Spec.snd evalDivParamsEnc nat2Enc) ((par, acc), divs) hSt
    (by rw [hSpec.1]; exact hSnd) (l := 300 * W + 20 * DW)
    (by dsimp only; rw [hSpec.1]
        change _ + (pairBitEnc evalDivParamsEnc nat2Enc (par, accOut)).length + (nat2Enc accOut).length + 1 ≤ _
        omega)
    (t := 10 ^ 29 * (divs.length + 1) * U) (by nlinarith only [hDW_U, hW_U, hW])
    (s := 70000 * MS + 7 * 10 ^ 10 * W ^ 2 + 1000 * (divs.length + 1) * W)
    (by have h400 : 400 * (divs.length + 1) * W = 400 * DW + 400 * W := by dsimp only [DW]; ring
        have h1000 : 1000 * (divs.length + 1) * W = 1000 * DW + 1000 * W := by dsimp only [DW]; ring
        linarith [h400, h1000, hW_W2, Nat.zero_le MS, Nat.zero_le DW, hW])
    (by have h1000 : 1000 * (divs.length + 1) * W = 1000 * DW + 1000 * W := by dsimp only [DW]; ring
        linarith [h1000, hW_W2, Nat.zero_le MS, Nat.zero_le DW, hW])

attribute [irreducible] tmEvalDivsCorr

/-! ### 2.4 `tmValidM`, `tmBuildEvalDivParams`, and `tmEvalAtM` on `ScanEOState` -/

lemma scanEOParamsEnc_length (p : ScanEOParams) :
    (scanEOParamsEnc p).length =
      4 * (natEnc p.1.1).length + 4 * (natEnc p.1.2.1).length + 2 * (natEnc p.1.2.2).length +
      2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 12 := by
  rw [scanEOParamsEnc, pairBitEnc_length, nat3Enc_length, nat2Enc_length]; omega

lemma scanEODynEnc_length (d : ScanEODyn) :
    (scanEODynEnc d).length =
      4 * (natEnc d.1.1).length + 4 * (natEnc d.1.2.1).length + 2 * (natEnc d.1.2.2).length +
      4 * (natEnc d.2.1.1).length + 2 * (natEnc d.2.1.2).length + (listBitEnc natEnc d.2.2).length + 16 := by
  rw [scanEODynEnc, pairBitEnc_length, nat3Enc_length, pairBitEnc_length, nat2Enc_length]; omega

/-- Helper projections on `ScanEOState` with explicit named pure functions. -/
private def stateJWPlusU (s : ScanEOState) : ℕ :=
  s.2.1.1 * s.1.2.1 + s.2.1.2.1

private def validMOfState (s : ScanEOState) : Bool :=
  validM s.1.1.2.2 s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1

private def buildEvalDivParamsFn (s : ScanEOState) : EvalDivParams :=
  ((s.1.1.1, (s.1.1.2.1, s.1.1.2.2)),
    (s.1.2.2, (s.2.1.2.1, (s.2.1.2.2, mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1))))

private def evalAtMTrueFn (s : ScanEOState) : ℕ × ℕ :=
  let L := s.1.1.1; let T := s.1.1.2.1; let n := s.1.1.2.2
  let W₂ := s.1.2.1; let Δ₀ := s.1.2.2
  let j := s.2.1.1; let u := s.2.1.2.1; let fx := s.2.1.2.2
  let acc := s.2.2.1; let ps := s.2.2.2
  let m := mOfJU W₂ Δ₀ j u
  let pfs := ps.map (fun p => (p, logApprox L T p))
  let divs := expandSqfreeDivs pfs
  evalDivsCorr L T n Δ₀ u fx m divs acc

private def evalAtMFn (s : ScanEOState) : ℕ × ℕ :=
  evalAtM s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1 s.2.1.2.2 s.2.2.2 s.2.2.1

private noncomputable def tmStateJWPlusU (M : MulSpec) :
    TM2Spec scanEOStateEnc natEnc stateJWPlusU :=
  let mPar := TM2Spec.fst scanEOParamsEnc scanEODynEnc
  let mDyn := TM2Spec.snd scanEOParamsEnc scanEODynEnc
  let mW2 := TM2Spec.comp (TM2Spec.comp mPar (TM2Spec.snd nat3Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mJUF := TM2Spec.comp mDyn (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mJ := TM2Spec.comp mJUF tm3_1
  let mU := TM2Spec.comp mJUF tm3_2
  let mJW := TM2Spec.comp (TM2Spec.pair mJ mW2) (tmNatMul M)
  let m := TM2Spec.comp (TM2Spec.pair mJW mU) tmNatAdd
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmStateJWPlusU_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hPar : (scanEOParamsEnc s.1).length ≤ 25 * W)
    (hW2 : (natEnc s.1.2.1).length ≤ W) (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2) :
    (tmStateJWPlusU M).timeOf s ≤ 200 * mulTimeBound M (10 * W) + 10 ^ 6 * W ^ 2 ∧
    (tmStateJWPlusU M).spaceOf s ≤ 20 * mulSpace M (10 * W) + 10 ^ 4 * W ^ 2 := by
  rcases s with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨W₂, Δ₀⟩⟩, ⟨⟨j, ⟨u, fx⟩⟩, ⟨acc, ps⟩⟩⟩
  dsimp only at hPar hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs ⊢
  set M0 := mulTimeBound M (10 * W)
  set MS := mulSpace M (10 * W)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hPar' : (pairBitEnc nat3Enc nat2Enc ((L, (T, n)), (W₂, Δ₀))).length ≤ 25 * W := hPar
  have hW2ΔL : (nat2Enc (W₂, Δ₀)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hW2ΔL' : (pairBitEnc natEnc natEnc (W₂, Δ₀)).length ≤ 4 * W := hW2ΔL
  have hN1L : (nat3Enc (L, (T, n))).length ≤ 25 * W := by
    rw [scanEOParamsEnc, pairBitEnc_length] at hPar; dsimp only at hPar; omega
  have hJUFL : (nat3Enc (j, (u, fx))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hAccPsL : (pairBitEnc nat2Enc (listBitEnc natEnc) (acc, ps)).length ≤ 30 * W + 3 * W ^ 2 := by
    rw [pairBitEnc_length, nat2Enc_length]; dsimp only; omega
  have hDynL : (scanEODynEnc ((j, (u, fx)), (acc, ps))).length ≤ 50 * W + 3 * W ^ 2 := by
    rw [scanEODynEnc_length]; dsimp only; omega
  have hDynL' : (pairBitEnc nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) ((j, (u, fx)), (acc, ps))).length ≤ 50 * W + 3 * W ^ 2 := hDynL
  have hInL : (scanEOStateEnc (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx)), (acc, ps)))).length ≤ 110 * W + 3 * W ^ 2 := by
    rw [scanEOStateEnc, pairBitEnc_length]; dsimp only; omega
  have hInL' : (pairBitEnc scanEOParamsEnc scanEODynEnc (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx)), (acc, ps)))).length ≤ 110 * W + 3 * W ^ 2 := hInL
  have hJWL : (natEnc (j * W₂)).length ≤ 3 * W := le_trans (natEnc_length_mul_le j W₂) (by omega)
  have hJWUL : (natEnc (j * W₂ + u)).length ≤ 4 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have hPar0 := fst_cost scanEOParamsEnc scanEODynEnc (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx)), (acc, ps)))
    (l := 80 * W + 4 * W ^ 2) (by dsimp only; omega)
  have hDyn0 := snd_cost scanEOParamsEnc scanEODynEnc (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx)), (acc, ps)))
    (l := 80 * W + 4 * W ^ 2) (by dsimp only; omega)
  have hW2Δ := comp_cost _ (TM2Spec.snd nat3Enc nat2Enc) _ hPar0
    (snd_cost nat3Enc nat2Enc _ (l := 35 * W) (by dsimp only; omega)) (l := 150 * W + 4 * W ^ 2)
    (by dsimp only; omega) (t := 7000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 1500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hW2_0 := comp_cost _ (TM2Spec.fst natEnc natEnc) _ hW2Δ
    (fst_cost natEnc natEnc (W₂, Δ₀) (l := 3 * W) (by dsimp only; omega)) (l := 125 * W + 4 * W ^ 2)
    (by dsimp only; omega) (t := 18000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJUF := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) _ hDyn0
    (fst_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) _ (l := 50 * W + 4 * W ^ 2) (by dsimp only; omega))
    (l := 180 * W + 8 * W ^ 2) (by dsimp only; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJ0 := comp_cost _ tm3_1 _ hJUF (tm3_1_cost (j, (u, fx)) (W := 7 * W) (by dsimp only; omega))
    (l := 130 * W + 4 * W ^ 2) (by dsimp only; omega)
    (t := 25000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hU0 := comp_cost _ tm3_2 _ hJUF (tm3_2_cost (j, (u, fx)) (W := 7 * W) (by dsimp only; omega))
    (l := 130 * W + 4 * W ^ 2) (by dsimp only; omega)
    (t := 30000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJW_p := pair_cost _ _ _ hJ0 hW2_0 (l := 120 * W + 4 * W ^ 2) (by dsimp only; omega)
    (t := 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hMul : (tmNatMul M).timeOf (j, W₂) ≤ 25 * M0 + 1000 * W ∧
      (tmNatMul M).spaceOf (j, W₂) ≤ 8 * MS + 1000 * W := by
    have ht := tmNatMul_timeOf_le M (j, W₂); have hs := tmNatMul_spaceOf_le M (j, W₂)
    dsimp only at ht hs
    have hMle := le_mulTimeBound M (n := (natEnc j).length + (natEnc W₂).length) (k := 10 * W) (by omega)
    have hMSle := le_mulSpace M (n := (natEnc j).length + (natEnc W₂).length) (k := 10 * W) (by omega)
    exact ⟨by omega, by omega⟩
  have hJW := comp_cost _ (tmNatMul M) _ hJW_p hMul (l := 125 * W + 4 * W ^ 2)
    (by dsimp only; rw [pairBitEnc_length natEnc natEnc (j, W₂)]; dsimp only; omega)
    (t := 50 * M0 + 21 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 10 * MS + 5000 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hJWU_p := pair_cost _ _ _ hJW hU0 (l := 125 * W + 4 * W ^ 2) (by dsimp only; omega)
    (t := 100 * M0 + 49 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 15 * MS + 7000 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hAdd : tmNatAdd.timeOf (j * W₂, u) ≤ 500 * W ∧ tmNatAdd.spaceOf (j * W₂, u) ≤ 300 * W := by
    have ht := tmNatAdd_timeOf_le (j * W₂, u); have hs := tmNatAdd_spaceOf_le (j * W₂, u)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  dsimp only [tmStateJWPlusU, TM2Spec.weaken]
  exact comp_cost _ tmNatAdd _ hJWU_p hAdd (l := 130 * W + 4 * W ^ 2)
    (by dsimp only; rw [pairBitEnc_length natEnc natEnc (j * W₂, u)]; dsimp only; omega)
    (t := 200 * M0 + 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 20 * MS + 10 ^ 4 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])

attribute [irreducible] tmStateJWPlusU

private def validMLoFn (s : ScanEOState) : Bool :=
  decide (s.1.2.2 + 2 ≤ stateJWPlusU s)

private def validMHiFn (s : ScanEOState) : Bool :=
  decide (stateJWPlusU s ≤ s.1.1.2.2 + s.1.1.2.2 + s.1.2.2 + 1)

private noncomputable def tmValidMLo (M : MulSpec) :
    TM2Spec scanEOStateEnc boolBitEnc validMLoFn :=
  let mPar := TM2Spec.fst scanEOParamsEnc scanEODynEnc
  let mΔ := TM2Spec.comp (TM2Spec.comp mPar (TM2Spec.snd nat3Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mΔ2 := TM2Spec.comp (TM2Spec.pair mΔ (TM2Spec.const scanEOStateEnc natEnc 2)) tmNatAdd
  let m := TM2Spec.comp (TM2Spec.pair mΔ2 (tmStateJWPlusU M)) tmNatLe
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmValidMLo_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc s.1.1.1).length ≤ W) (hT : (natEnc s.1.1.2.1).length ≤ W)
    (hn : (natEnc s.1.1.2.2).length ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2) :
    (tmValidMLo M).timeOf s ≤ 950 * mulTimeBound M (10 * W) + 55 * 10 ^ 5 * W ^ 2 ∧
    (tmValidMLo M).spaceOf s ≤ 30 * mulSpace M (10 * W) + 15000 * W ^ 2 := by
  rcases s with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨W₂, Δ₀⟩⟩, ⟨⟨j, ⟨u, fx⟩⟩, ⟨acc, ps⟩⟩⟩
  dsimp only at hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs ⊢
  set st : ScanEOState := (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx)), (acc, ps)))
  set M0 := mulTimeBound M (10 * W)
  set MS := mulSpace M (10 * W)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hParL : (scanEOParamsEnc st.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; dsimp only [st]; omega
  have hN1L : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hW2ΔL : (nat2Enc (W₂, Δ₀)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hDynL : (scanEODynEnc st.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; dsimp only [st]; omega
  have hInL : (scanEOStateEnc st).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  have hJWUL : (natEnc (j * W₂ + u)).length ≤ 4 * W :=
    le_trans (natEnc_length_add_le _ _) (by have := natEnc_length_mul_le j W₂; omega)
  have hΔ2L : (natEnc (Δ₀ + 2)).length ≤ 2 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have hPar0 := fst_cost scanEOParamsEnc scanEODynEnc st (l := 80 * W + 4 * W ^ 2) (by omega)
  have hW2Δ := comp_cost _ (TM2Spec.snd nat3Enc nat2Enc) st hPar0
    (snd_cost nat3Enc nat2Enc st.1 (l := 12 * W) (by dsimp only [st]; omega)) (l := 150 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (scanEOParamsEnc st.1).length + (nat2Enc (W₂, Δ₀)).length + 1 ≤ _; omega)
    (t := 6000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 1500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hΔ0 := comp_cost _ (TM2Spec.snd natEnc natEnc) st hW2Δ
    (snd_cost natEnc natEnc (W₂, Δ₀) (l := 3 * W) (by dsimp only; omega)) (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (nat2Enc (W₂, Δ₀)).length + (natEnc Δ₀).length + 1 ≤ _; omega)
    (t := 16000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hC2 := const_cost scanEOStateEnc natEnc 2 st (l := 115 * W + 4 * W ^ 2) (by omega)
  have hΔ2_p := pair_cost _ _ st hΔ0 hC2 (l := 120 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc Δ₀).length + (natEnc 2).length + 1 ≤ _; omega)
    (t := 45000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAddΔ2 : tmNatAdd.timeOf (Δ₀, 2) ≤ 300 * W ∧ tmNatAdd.spaceOf (Δ₀, 2) ≤ 200 * W := by
    have ht := tmNatAdd_timeOf_le (Δ₀, 2); have hs := tmNatAdd_spaceOf_le (Δ₀, 2)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hΔ2 := comp_cost _ tmNatAdd st hΔ2_p hAddΔ2 (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc natEnc natEnc (Δ₀, 2)).length + (natEnc (Δ₀ + 2)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc (Δ₀, 2)]; dsimp only; omega)
    (t := 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJWU0 := tmStateJWPlusU_cost M st hW hParL hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs
  have hJWU : (tmStateJWPlusU M).timeOf st ≤ 200 * M0 + 10 ^ 6 * W ^ 2 ∧
      (tmStateJWPlusU M).spaceOf st ≤ 20 * MS + 10 ^ 4 * W ^ 2 := hJWU0
  have hLo_p := pair_cost _ _ st hΔ2 hJWU (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc (Δ₀ + 2)).length + (natEnc (j * W₂ + u)).length + 1 ≤ _; omega)
    (t := 450 * M0 + 25 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 25 * MS + 12000 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hLeLo : tmNatLe.timeOf (Δ₀ + 2, j * W₂ + u) ≤ 600 * W ∧ tmNatLe.spaceOf (Δ₀ + 2, j * W₂ + u) ≤ 400 * W := by
    have ht := tmNatLe_timeOf_le (Δ₀ + 2, j * W₂ + u); have hs := tmNatLe_spaceOf_le (Δ₀ + 2, j * W₂ + u)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  dsimp only [tmValidMLo, TM2Spec.weaken]
  exact comp_cost _ tmNatLe st hLo_p hLeLo (l := 130 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc natEnc natEnc (Δ₀ + 2, j * W₂ + u)).length +
          (boolBitEnc (decide (Δ₀ + 2 ≤ j * W₂ + u))).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc (Δ₀ + 2, j * W₂ + u)]
        dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 950 * M0 + 55 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 30 * MS + 15000 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])

attribute [irreducible] tmValidMLo

private noncomputable def tmValidMHi (M : MulSpec) :
    TM2Spec scanEOStateEnc boolBitEnc validMHiFn :=
  let mPar := TM2Spec.fst scanEOParamsEnc scanEODynEnc
  let mN := TM2Spec.comp (TM2Spec.comp mPar (TM2Spec.fst nat3Enc nat2Enc)) tm3_3
  let mΔ := TM2Spec.comp (TM2Spec.comp mPar (TM2Spec.snd nat3Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let m2N := TM2Spec.comp (TM2Spec.pair mN mN) tmNatAdd
  let m2NΔ := TM2Spec.comp (TM2Spec.pair m2N mΔ) tmNatAdd
  let mHiB := TM2Spec.comp (TM2Spec.pair m2NΔ (TM2Spec.const scanEOStateEnc natEnc 1)) tmNatAdd
  let m := TM2Spec.comp (TM2Spec.pair (tmStateJWPlusU M) mHiB) tmNatLe
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmValidMHi_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc s.1.1.1).length ≤ W) (hT : (natEnc s.1.1.2.1).length ≤ W)
    (hn : (natEnc s.1.1.2.2).length ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2) :
    (tmValidMHi M).timeOf s ≤ 950 * mulTimeBound M (10 * W) + 23 * 10 ^ 6 * W ^ 2 ∧
    (tmValidMHi M).spaceOf s ≤ 30 * mulSpace M (10 * W) + 18000 * W ^ 2 := by
  rcases s with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨W₂, Δ₀⟩⟩, ⟨⟨j, ⟨u, fx⟩⟩, ⟨acc, ps⟩⟩⟩
  dsimp only at hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs ⊢
  set st : ScanEOState := (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx)), (acc, ps)))
  set M0 := mulTimeBound M (10 * W)
  set MS := mulSpace M (10 * W)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hParL : (scanEOParamsEnc st.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; dsimp only [st]; omega
  have hN1L : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hW2ΔL : (nat2Enc (W₂, Δ₀)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hDynL : (scanEODynEnc st.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; dsimp only [st]; omega
  have hInL : (scanEOStateEnc st).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hJWUL : (natEnc (j * W₂ + u)).length ≤ 4 * W :=
    le_trans (natEnc_length_add_le _ _) (by have := natEnc_length_mul_le j W₂; omega)
  have h2NL : (natEnc (n + n)).length ≤ 2 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have h2NΔL : (natEnc (n + n + Δ₀)).length ≤ 3 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have hHiBL : (natEnc (n + n + Δ₀ + 1)).length ≤ 4 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have hPar0 := fst_cost scanEOParamsEnc scanEODynEnc st (l := 80 * W + 4 * W ^ 2) (by omega)
  have hN1 := comp_cost _ (TM2Spec.fst nat3Enc nat2Enc) st hPar0
    (fst_cost nat3Enc nat2Enc st.1 (l := 12 * W) (by dsimp only [st]; omega)) (l := 150 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (scanEOParamsEnc st.1).length + (nat3Enc (L, (T, n))).length + 1 ≤ _; omega)
    (t := 6000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 1500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hN0 := comp_cost _ tm3_3 st hN1 (tm3_3_cost (L, (T, n)) (W := 4 * W) (by dsimp only; omega))
    (l := 125 * W + 4 * W ^ 2) (by change (scanEOStateEnc st).length + (nat3Enc (L, (T, n))).length + (natEnc n).length + 1 ≤ _; omega)
    (t := 16000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hW2Δ := comp_cost _ (TM2Spec.snd nat3Enc nat2Enc) st hPar0
    (snd_cost nat3Enc nat2Enc st.1 (l := 12 * W) (by dsimp only [st]; omega)) (l := 150 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (scanEOParamsEnc st.1).length + (nat2Enc (W₂, Δ₀)).length + 1 ≤ _; omega)
    (t := 6000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 1500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hΔ0 := comp_cost _ (TM2Spec.snd natEnc natEnc) st hW2Δ
    (snd_cost natEnc natEnc (W₂, Δ₀) (l := 3 * W) (by dsimp only; omega)) (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (nat2Enc (W₂, Δ₀)).length + (natEnc Δ₀).length + 1 ≤ _; omega)
    (t := 16000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hC1 := const_cost scanEOStateEnc natEnc 1 st (l := 115 * W + 4 * W ^ 2) (by omega)
  have h2N_p := pair_cost _ _ st hN0 hN0 (l := 120 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc n).length + (natEnc n).length + 1 ≤ _; omega)
    (t := 80000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAdd2N : tmNatAdd.timeOf (n, n) ≤ 300 * W ∧ tmNatAdd.spaceOf (n, n) ≤ 200 * W := by
    have ht := tmNatAdd_timeOf_le (n, n); have hs := tmNatAdd_spaceOf_le (n, n)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have h2N := comp_cost _ tmNatAdd st h2N_p hAdd2N (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc natEnc natEnc (n, n)).length + (natEnc (n + n)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc (n, n)]; dsimp only; omega)
    (t := 18 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have h2NΔ_p := pair_cost _ _ st h2N hΔ0 (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc (n + n)).length + (natEnc Δ₀).length + 1 ≤ _; omega)
    (t := 42 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 4500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAdd2NΔ : tmNatAdd.timeOf (n + n, Δ₀) ≤ 400 * W ∧ tmNatAdd.spaceOf (n + n, Δ₀) ≤ 300 * W := by
    have ht := tmNatAdd_timeOf_le (n + n, Δ₀); have hs := tmNatAdd_spaceOf_le (n + n, Δ₀)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have h2NΔ := comp_cost _ tmNatAdd st h2NΔ_p hAdd2NΔ (l := 130 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc natEnc natEnc (n + n, Δ₀)).length + (natEnc (n + n + Δ₀)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc (n + n, Δ₀)]; dsimp only; omega)
    (t := 90 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hHiB_p := pair_cost _ _ st h2NΔ hC1 (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc (n + n + Δ₀)).length + (natEnc 1).length + 1 ≤ _; omega)
    (t := 19 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 6000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAddHiB : tmNatAdd.timeOf (n + n + Δ₀, 1) ≤ 500 * W ∧ tmNatAdd.spaceOf (n + n + Δ₀, 1) ≤ 300 * W := by
    have ht := tmNatAdd_timeOf_le (n + n + Δ₀, 1); have hs := tmNatAdd_spaceOf_le (n + n + Δ₀, 1)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hHiB := comp_cost _ tmNatAdd st hHiB_p hAddHiB (l := 130 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc natEnc natEnc (n + n + Δ₀, 1)).length + (natEnc (n + n + Δ₀ + 1)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc (n + n + Δ₀, 1)]; dsimp only; omega)
    (t := 40 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 7000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJWU0 := tmStateJWPlusU_cost M st hW hParL hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs
  have hJWU : (tmStateJWPlusU M).timeOf st ≤ 200 * M0 + 10 ^ 6 * W ^ 2 ∧
      (tmStateJWPlusU M).spaceOf st ≤ 20 * MS + 10 ^ 4 * W ^ 2 := hJWU0
  have hHi_p := pair_cost _ _ st hJWU hHiB (l := 130 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc (j * W₂ + u)).length + (natEnc (n + n + Δ₀ + 1)).length + 1 ≤ _; omega)
    (t := 450 * M0 + 11 * 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 25 * MS + 15000 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hLeHi : tmNatLe.timeOf (j * W₂ + u, n + n + Δ₀ + 1) ≤ 600 * W ∧
      tmNatLe.spaceOf (j * W₂ + u, n + n + Δ₀ + 1) ≤ 400 * W := by
    have ht := tmNatLe_timeOf_le (j * W₂ + u, n + n + Δ₀ + 1)
    have hs := tmNatLe_spaceOf_le (j * W₂ + u, n + n + Δ₀ + 1)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  dsimp only [tmValidMHi, TM2Spec.weaken]
  exact comp_cost _ tmNatLe st hHi_p hLeHi (l := 135 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc natEnc natEnc (j * W₂ + u, n + n + Δ₀ + 1)).length +
          (boolBitEnc (decide (j * W₂ + u ≤ n + n + Δ₀ + 1))).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc (j * W₂ + u, n + n + Δ₀ + 1)]
        dsimp only [boolBitEnc]; simp only [List.length_singleton]; omega)
    (t := 950 * M0 + 23 * 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 30 * MS + 18000 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])

attribute [irreducible] tmValidMHi

private noncomputable def tmValidM (M : MulSpec) :
    TM2Spec scanEOStateEnc boolBitEnc validMOfState :=
  let m := TM2Spec.cond (tmValidMLo M) (tmValidMHi M) (TM2Spec.const scanEOStateEnc boolBitEnc false)
  m.weaken (fun s => by
    dsimp only [validMOfState, validM, validMLoFn, validMHiFn, stateJWPlusU]
    have h2 : s.1.1.2.2 + s.1.1.2.2 = 2 * s.1.1.2.2 := by ring
    rw [h2]
    by_cases h1 : s.1.2.2 + 2 ≤ s.2.1.1 * s.1.2.1 + s.2.1.2.1 <;>
      by_cases h2' : s.2.1.1 * s.1.2.1 + s.2.1.2.1 ≤ 2 * s.1.1.2.2 + s.1.2.2 + 1 <;>
      simp [h1, h2'])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmValidM_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc s.1.1.1).length ≤ W) (hT : (natEnc s.1.1.2.1).length ≤ W)
    (hn : (natEnc s.1.1.2.2).length ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2) :
    (tmValidM M).timeOf s ≤ 4000 * mulTimeBound M (10 * W) + 6 * 10 ^ 7 * W ^ 2 ∧
    (tmValidM M).spaceOf s ≤ 100 * mulSpace M (10 * W) + 4 * 10 ^ 4 * W ^ 2 := by
  set M0 := mulTimeBound M (10 * W)
  set MS := mulSpace M (10 * W)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hInL : (scanEOStateEnc s).length ≤ 110 * W + 3 * W ^ 2 := by
    rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]; omega
  have hLo := tmValidMLo_cost M s hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs
  have hHi := tmValidMHi_cost M s hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs
  have hFalse := const_cost scanEOStateEnc boolBitEnc false s (l := 115 * W + 4 * W ^ 2)
    (by simp only [boolBitEnc, List.length_singleton]; omega)
  dsimp only [tmValidM, TM2Spec.weaken]
  exact cond_cost_both _ _ _ s hLo hHi hFalse (l := 120 * W + 4 * W ^ 2)
    (by have hb : ∀ b : Bool, (boolBitEnc b).length = 1 := fun _ => rfl; rw [hb]; omega)
    (t := 4000 * M0 + 6 * 10 ^ 7 * W ^ 2)
    (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
    (s := 100 * MS + 4 * 10 ^ 4 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W)), hW_W2, hW])

attribute [irreducible] tmValidM

private def stateMFn (s : ScanEOState) : ℕ :=
  mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1

private noncomputable def tmStateM (M : MulSpec) :
    TM2Spec scanEOStateEnc natEnc stateMFn :=
  let mPar := TM2Spec.fst scanEOParamsEnc scanEODynEnc
  let mΔ := TM2Spec.comp (TM2Spec.comp mPar (TM2Spec.snd nat3Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mΔ1 := TM2Spec.comp (TM2Spec.pair mΔ (TM2Spec.const scanEOStateEnc natEnc 1)) tmNatAdd
  let m := TM2Spec.comp (TM2Spec.pair (tmStateJWPlusU M) mΔ1) tmNatSub
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmStateM_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc s.1.1.1).length ≤ W) (hT : (natEnc s.1.1.2.1).length ≤ W)
    (hn : (natEnc s.1.1.2.2).length ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2) :
    (tmStateM M).timeOf s ≤ 950 * mulTimeBound M (10 * W) + 55 * 10 ^ 5 * W ^ 2 ∧
    (tmStateM M).spaceOf s ≤ 30 * mulSpace M (10 * W) + 15000 * W ^ 2 := by
  rcases s with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨W₂, Δ₀⟩⟩, ⟨⟨j, ⟨u, fx⟩⟩, ⟨acc, ps⟩⟩⟩
  dsimp only at hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs ⊢
  set st : ScanEOState := (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx)), (acc, ps)))
  set M0 := mulTimeBound M (10 * W)
  set MS := mulSpace M (10 * W)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hParL : (scanEOParamsEnc st.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; dsimp only [st]; omega
  have hN1L : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hW2ΔL : (nat2Enc (W₂, Δ₀)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hDynL : (scanEODynEnc st.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; dsimp only [st]; omega
  have hInL : (scanEOStateEnc st).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hJWUL : (natEnc (j * W₂ + u)).length ≤ 4 * W :=
    le_trans (natEnc_length_add_le _ _) (by have := natEnc_length_mul_le j W₂; omega)
  have hΔ1L : (natEnc (Δ₀ + 1)).length ≤ 2 * W := le_trans (natEnc_length_add_le _ _) (by omega)
  have hML : (natEnc (j * W₂ + u - (Δ₀ + 1))).length ≤ 4 * W := le_trans (natEnc_length_sub_le _ _) hJWUL
  have hPar0 := fst_cost scanEOParamsEnc scanEODynEnc st (l := 80 * W + 4 * W ^ 2) (by omega)
  have hW2Δ := comp_cost _ (TM2Spec.snd nat3Enc nat2Enc) st hPar0
    (snd_cost nat3Enc nat2Enc st.1 (l := 12 * W) (by dsimp only [st]; omega)) (l := 150 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (scanEOParamsEnc st.1).length + (nat2Enc (W₂, Δ₀)).length + 1 ≤ _; omega)
    (t := 6000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 1500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hΔ0 := comp_cost _ (TM2Spec.snd natEnc natEnc) st hW2Δ
    (snd_cost natEnc natEnc (W₂, Δ₀) (l := 3 * W) (by dsimp only; omega)) (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (nat2Enc (W₂, Δ₀)).length + (natEnc Δ₀).length + 1 ≤ _; omega)
    (t := 16000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hC1 := const_cost scanEOStateEnc natEnc 1 st (l := 115 * W + 4 * W ^ 2) (by omega)
  have hΔ1_p := pair_cost _ _ st hΔ0 hC1 (l := 120 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc Δ₀).length + (natEnc 1).length + 1 ≤ _; omega)
    (t := 45000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAddΔ1 : tmNatAdd.timeOf (Δ₀, 1) ≤ 300 * W ∧ tmNatAdd.spaceOf (Δ₀, 1) ≤ 200 * W := by
    have ht := tmNatAdd_timeOf_le (Δ₀, 1); have hs := tmNatAdd_spaceOf_le (Δ₀, 1)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have hΔ1 := comp_cost _ tmNatAdd st hΔ1_p hAddΔ1 (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc natEnc natEnc (Δ₀, 1)).length + (natEnc (Δ₀ + 1)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc (Δ₀, 1)]; dsimp only; omega)
    (t := 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJWU0 := tmStateJWPlusU_cost M st hW hParL hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs
  have hJWU : (tmStateJWPlusU M).timeOf st ≤ 200 * M0 + 10 ^ 6 * W ^ 2 ∧
      (tmStateJWPlusU M).spaceOf st ≤ 20 * MS + 10 ^ 4 * W ^ 2 := hJWU0
  have hM_p := pair_cost _ _ st hJWU hΔ1 (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc (j * W₂ + u)).length + (natEnc (Δ₀ + 1)).length + 1 ≤ _; omega)
    (t := 450 * M0 + 25 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 25 * MS + 12000 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hSub : tmNatSub.timeOf (j * W₂ + u, Δ₀ + 1) ≤ 500 * W ∧ tmNatSub.spaceOf (j * W₂ + u, Δ₀ + 1) ≤ 300 * W := by
    have ht := tmNatSub_timeOf_le (j * W₂ + u, Δ₀ + 1); have hs := tmNatSub_spaceOf_le (j * W₂ + u, Δ₀ + 1)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  dsimp only [tmStateM, TM2Spec.weaken]
  exact comp_cost _ tmNatSub st hM_p hSub (l := 130 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc natEnc natEnc (j * W₂ + u, Δ₀ + 1)).length +
          (natEnc (j * W₂ + u - (Δ₀ + 1))).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc (j * W₂ + u, Δ₀ + 1)]; dsimp only; omega)
    (t := 950 * M0 + 55 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 30 * MS + 15000 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])

attribute [irreducible] tmStateM

private noncomputable def tmBuildEvalDivParams (M : MulSpec) :
    TM2Spec scanEOStateEnc evalDivParamsEnc buildEvalDivParamsFn :=
  let mPar := TM2Spec.fst scanEOParamsEnc scanEODynEnc
  let mDyn := TM2Spec.snd scanEOParamsEnc scanEODynEnc
  let mN1 := TM2Spec.comp mPar (TM2Spec.fst nat3Enc nat2Enc)
  let mΔ := TM2Spec.comp (TM2Spec.comp mPar (TM2Spec.snd nat3Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mJUF := TM2Spec.comp mDyn (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mU := TM2Spec.comp mJUF tm3_2
  let mFX := TM2Spec.comp mJUF tm3_3
  let m := TM2Spec.pair mN1 (TM2Spec.pair mΔ (TM2Spec.pair mU (TM2Spec.pair mFX (tmStateM M))))
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBuildEvalDivParams_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc s.1.1.1).length ≤ W) (hT : (natEnc s.1.1.2.1).length ≤ W)
    (hn : (natEnc s.1.1.2.2).length ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2) :
    (tmBuildEvalDivParams M).timeOf s ≤ 20000 * mulTimeBound M (10 * W) + 12 * 10 ^ 7 * W ^ 2 ∧
    (tmBuildEvalDivParams M).spaceOf s ≤ 100 * mulSpace M (10 * W) + 4 * 10 ^ 4 * W ^ 2 := by
  rcases s with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨W₂, Δ₀⟩⟩, ⟨⟨j, ⟨u, fx⟩⟩, ⟨acc, ps⟩⟩⟩
  dsimp only at hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs ⊢
  set st : ScanEOState := (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx)), (acc, ps)))
  set M0 := mulTimeBound M (10 * W)
  set MS := mulSpace M (10 * W)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hParL : (scanEOParamsEnc st.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; dsimp only [st]; omega
  have hN1L : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hW2ΔL : (nat2Enc (W₂, Δ₀)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hJUFL : (nat3Enc (j, (u, fx))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hAccPsL : (pairBitEnc nat2Enc (listBitEnc natEnc) (acc, ps)).length ≤ 30 * W + 3 * W ^ 2 := by
    rw [pairBitEnc_length, nat2Enc_length]; dsimp only; omega
  have hDynL : (scanEODynEnc st.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; dsimp only [st]; omega
  have hInL : (scanEOStateEnc st).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  have hML : (natEnc (j * W₂ + u - (Δ₀ + 1))).length ≤ 4 * W :=
    le_trans (natEnc_length_sub_le _ _) (le_trans (natEnc_length_add_le _ _) (by have := natEnc_length_mul_le j W₂; omega))
  have hPar0 := fst_cost scanEOParamsEnc scanEODynEnc st (l := 80 * W + 4 * W ^ 2) (by omega)
  have hDyn0 := snd_cost scanEOParamsEnc scanEODynEnc st (l := 80 * W + 4 * W ^ 2) (by omega)
  have hN1 := comp_cost _ (TM2Spec.fst nat3Enc nat2Enc) st hPar0
    (fst_cost nat3Enc nat2Enc st.1 (l := 12 * W) (by dsimp only [st]; omega)) (l := 150 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (scanEOParamsEnc st.1).length + (nat3Enc (L, (T, n))).length + 1 ≤ _; omega)
    (t := 6000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 1500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hW2Δ := comp_cost _ (TM2Spec.snd nat3Enc nat2Enc) st hPar0
    (snd_cost nat3Enc nat2Enc st.1 (l := 12 * W) (by dsimp only [st]; omega)) (l := 150 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (scanEOParamsEnc st.1).length + (nat2Enc (W₂, Δ₀)).length + 1 ≤ _; omega)
    (t := 6000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 1500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hΔ0 := comp_cost _ (TM2Spec.snd natEnc natEnc) st hW2Δ
    (snd_cost natEnc natEnc (W₂, Δ₀) (l := 3 * W) (by dsimp only; omega)) (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (nat2Enc (W₂, Δ₀)).length + (natEnc Δ₀).length + 1 ≤ _; omega)
    (t := 16000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJUF := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) st hDyn0
    (fst_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) st.2 (l := 50 * W + 4 * W ^ 2) (by dsimp only [st]; omega))
    (l := 180 * W + 8 * W ^ 2)
    (by change (scanEOStateEnc st).length + (scanEODynEnc st.2).length + (nat3Enc (j, (u, fx))).length + 1 ≤ _; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hU0 := comp_cost _ tm3_2 st hJUF (tm3_2_cost (j, (u, fx)) (W := 7 * W) (by dsimp only; omega))
    (l := 130 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (nat3Enc (j, (u, fx))).length + (natEnc u).length + 1 ≤ _; omega)
    (t := 30000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hFX0 := comp_cost _ tm3_3 st hJUF (tm3_3_cost (j, (u, fx)) (W := 7 * W) (by dsimp only; omega))
    (l := 135 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (nat3Enc (j, (u, fx))).length + (natEnc fx).length + 1 ≤ _; omega)
    (t := 30000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hM := tmStateM_cost M st hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs
  have hFXM := pair_cost _ _ st hFX0 hM (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc fx).length + (natEnc (j * W₂ + u - (Δ₀ + 1))).length + 1 ≤ _; omega)
    (t := 2000 * M0 + 12 * 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 40 * MS + 20000 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W)), hW_W2, hW])
  have hUFXM := pair_cost _ _ st hU0 hFXM (l := 135 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc u).length +
          (pairBitEnc natEnc natEnc (fx, j * W₂ + u - (Δ₀ + 1))).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc (fx, j * W₂ + u - (Δ₀ + 1))]; dsimp only; omega)
    (t := 4200 * M0 + 25 * 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 50 * MS + 25000 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hΔUFXM := pair_cost _ _ st hΔ0 hUFXM (l := 140 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc Δ₀).length +
          (nat3Enc (u, (fx, j * W₂ + u - (Δ₀ + 1)))).length + 1 ≤ _
        rw [nat3Enc_length]; dsimp only; omega)
    (t := 9000 * M0 + 55 * 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 70 * MS + 30000 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  dsimp only [tmBuildEvalDivParams, TM2Spec.weaken]
  exact pair_cost _ _ st hN1 hΔUFXM (l := 150 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (nat3Enc (L, (T, n))).length +
          (pairBitEnc natEnc nat3Enc (Δ₀, (u, (fx, j * W₂ + u - (Δ₀ + 1))))).length + 1 ≤ _
        rw [pairBitEnc_length natEnc nat3Enc, nat3Enc_length, nat3Enc_length]; dsimp only; omega)
    (t := 20000 * M0 + 12 * 10 ^ 7 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 100 * MS + 4 * 10 ^ 4 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])

attribute [irreducible] tmBuildEvalDivParams

private def evalAtMDivsFn (s : ScanEOState) : List (ℕ × (Bool × ℕ)) :=
  expandSqfreeDivs (s.2.2.2.map (fun p => (p, logApprox s.1.1.1 s.1.1.2.1 p)))

private noncomputable def tmEvalAtMDivs (M : MulSpec) :
    TM2Spec scanEOStateEnc (listBitEnc divEntryEnc) evalAtMDivsFn :=
  let mPar := TM2Spec.fst scanEOParamsEnc scanEODynEnc
  let mDyn := TM2Spec.snd scanEOParamsEnc scanEODynEnc
  let mN1 := TM2Spec.comp mPar (TM2Spec.fst nat3Enc nat2Enc)
  let mLT := TM2Spec.pair (TM2Spec.comp mN1 tm3_1) (TM2Spec.comp mN1 tm3_2)
  let mAP := TM2Spec.comp mDyn (TM2Spec.snd nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mPs := TM2Spec.comp mAP (TM2Spec.snd nat2Enc (listBitEnc natEnc))
  let mPfs := TM2Spec.comp (TM2Spec.pair mLT mPs) (tmMapLogApprox M)
  let m := TM2Spec.comp mPfs (tmExpandSqfreeDivs M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEvalAtMDivs_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : s.1.1.1 + 1 ≤ W) (hT : (natEnc s.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc s.1.1.2.2).length + 1 ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hm1 : 1 ≤ mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1)
    (hmL : (natEnc (mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1)).length + 1 ≤ W)
    (hPsLen : s.2.2.2.length ≤ W)
    (hPsNd : s.2.2.2.Nodup)
    (hPsPr : ∀ p ∈ s.2.2.2, p.Prime ∧ p ∣ mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1) :
    let m := mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmEvalAtMDivs M).timeOf s ≤ 2 * 10 ^ 26 * (m.divisors.card + 1) * U ∧
    (tmEvalAtMDivs M).spaceOf s ≤ 50000 * MS + 50 * 10 ^ 9 * W ^ 2 + 7000 * (m.divisors.card + 1) * W := by
  rcases s with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨W₂, Δ₀⟩⟩, ⟨⟨j, ⟨u, fx⟩⟩, ⟨acc, ps⟩⟩⟩
  dsimp only at hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hm1 hmL hPsLen hPsNd hPsPr ⊢
  set st : ScanEOState := (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx)), (acc, ps)))
  set m := mOfJU W₂ Δ₀ j u
  set D := 2 ^ ps.length
  set τ := m.divisors.card
  have hD_le_τ : D ≤ τ := two_pow_le_card_divisors_of_prime_dvd hm1 hPsNd hPsPr
  have hPs_le_D : ps.length ≤ D := le_of_lt Nat.lt_two_pow_self
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hM10_le : mulTimeBound M (10 * W) ≤ M0 := mulTimeBound_mono M (by omega)
  have hMS10_le : mulSpace M (10 * W) ≤ MS := mulSpace_mono M (by omega)
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hM0_U : M0 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hP_W : ∀ p ∈ ps, (natEnc p).length + 1 ≤ W := fun p hp => by
    have h1 := (hPsPr p hp).2
    have h2 := natEnc_length_mono (Nat.le_of_dvd hm1 h1); omega
  have hPsL : (listBitEnc natEnc ps).length ≤ 3 * W ^ 2 := by
    have h1 := listBitEnc_length_le_mul natEnc (W := W) (fun p hp => by have := hP_W p hp; omega)
    have h2 : ps.length * (2 * W + 2) ≤ 3 * W ^ 2 := by nlinarith only [hPsLen, hW]
    omega
  have hParL : (scanEOParamsEnc st.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; dsimp only [st]; omega
  have hN1L : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hW2ΔL : (nat2Enc (W₂, Δ₀)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hAccL : (nat2Enc acc).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hJUFL : (nat3Enc (j, (u, fx))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hAPL : (pairBitEnc nat2Enc (listBitEnc natEnc) (acc, ps)).length ≤ 30 * W + 3 * W ^ 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hDynL : (scanEODynEnc st.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; dsimp only [st]; omega
  have hInL : (scanEOStateEnc st).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  set pfs := ps.map (fun p => (p, logApprox L T p))
  set divs := expandSqfreeDivs pfs
  have hpfs_len : pfs.length = ps.length := List.length_map ..
  have hdivs_len : divs.length = D := by dsimp only [divs, D]; rw [expandSqfreeDivs_length, hpfs_len]
  have hpfs_nd : (pfs.map Prod.fst).Nodup := by
    dsimp only [pfs]; rw [List.map_map]
    have : (Prod.fst ∘ fun p => (p, logApprox L T p)) = id := rfl
    rw [this, List.map_id]; exact hPsNd
  have hpfs_pr : ∀ pf ∈ pfs, pf.1.Prime ∧ pf.1 ∣ m ∧ pf.2 ≤ T * (W + 1) := by
    intro pf hpf
    rcases List.mem_map.mp hpf with ⟨p, hp, rfl⟩
    have hpr := hPsPr p hp
    have hlog : Nat.log 2 p ≤ W := by
      have := hP_W p hp; rw [natLog2_eq_natEnc_length_sub_one]; omega
    exact ⟨hpr.1, hpr.2, le_trans (logApprox_le_T_mul_log2_succ L T p) (Nat.mul_le_mul_left T (by omega))⟩
  have hdivs_mem : ∀ e ∈ divs, (natEnc e.1).length ≤ W ∧ (natEnc e.2.2).length ≤ 4 * W := by
    have hacc0 : ∀ e ∈ ([(1, (false, 0))] : List (ℕ × (Bool × ℕ))), e.1 ∣ m ∧ e.2.2 ≤ 0 := by
      intro e he; rcases List.mem_singleton.mp he with rfl; exact ⟨one_dvd m, le_rfl⟩
    have hcop0 : ∀ e ∈ ([(1, (false, 0))] : List (ℕ × (Bool × ℕ))), ∀ pf ∈ pfs, Nat.Coprime e.1 pf.1 := by
      intro e he pf _; rcases List.mem_singleton.mp he with rfl; exact Nat.coprime_one_left pf.1
    have hbd := expandSqfreeDivs_mem_bound hm1 pfs [(1, (false, 0))] hacc0 hpfs_nd
      (fun pf hpf => ⟨(hpfs_pr pf hpf).1, (hpfs_pr pf hpf).2.1⟩) hcop0
    have hsum : (pfs.map Prod.snd).sum ≤ W * (T * (W + 1)) := by
      have h1 : (pfs.map Prod.snd).sum ≤ pfs.length * (T * (W + 1)) := by
        have := List.sum_le_length_nsmul (pfs.map Prod.snd) (T * (W + 1)) (fun x hx => by
          rcases List.mem_map.mp hx with ⟨pf, hpf, rfl⟩; exact (hpfs_pr pf hpf).2.2)
        simpa using this
      exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
    intro e he
    have hebd := hbd e he
    exact ⟨le_trans (natEnc_length_mono (Nat.le_of_dvd hm1 hebd.1)) (by omega),
           natEnc_fSum_le (T := T) hW (by omega) (le_trans hebd.2 (by rw [Nat.zero_add]; exact hsum))⟩
  set DW := D * W
  set τW := τ * W
  have hDW_le_τW : DW ≤ τW := Nat.mul_le_mul_right W hD_le_τ
  have hPfsL : (listBitEnc nat2Enc pfs).length ≤ 16 * DW := by
    have hmem : ∀ pf ∈ pfs, (nat2Enc pf).length ≤ 7 * W := fun pf hpf => by
      have hp := hpfs_pr pf hpf
      have hpL : (natEnc pf.1).length ≤ W := le_trans (natEnc_length_mono (Nat.le_of_dvd hm1 hp.2.1)) (by omega)
      have hfL : (natEnc pf.2).length ≤ 4 * W :=
        natEnc_fSum_le hW (by omega) (le_trans hp.2.2 (Nat.le_mul_of_pos_left _ (by omega)))
      rw [nat2Enc_length]; omega
    have h1 := listBitEnc_length_le_mul nat2Enc hmem
    rw [hpfs_len] at h1
    have h2 : ps.length * (2 * (7 * W) + 2) ≤ 16 * DW := by dsimp only [DW]; nlinarith only [hPs_le_D, hW]
    omega
  have hDivsL : (listBitEnc divEntryEnc divs).length ≤ 18 * DW := by
    have hmem : ∀ e ∈ divs, (divEntryEnc e).length ≤ 8 * W := fun e he => by
      have := hdivs_mem e he; rw [divEntryEnc_length]; omega
    have h1 := listBitEnc_length_le_mul divEntryEnc hmem
    rw [hdivs_len] at h1
    have h2 : D * (2 * (8 * W) + 2) ≤ 18 * DW := by dsimp only [DW]; nlinarith only [hW]
    omega
  have hPar0 := fst_cost scanEOParamsEnc scanEODynEnc st (l := 80 * W + 4 * W ^ 2) (by omega)
  have hDyn0 := snd_cost scanEOParamsEnc scanEODynEnc st (l := 80 * W + 4 * W ^ 2) (by omega)
  have hN1 := comp_cost _ (TM2Spec.fst nat3Enc nat2Enc) st hPar0
    (fst_cost nat3Enc nat2Enc st.1 (l := 12 * W) (by dsimp only [st]; omega)) (l := 150 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (scanEOParamsEnc st.1).length + (nat3Enc (L, (T, n))).length + 1 ≤ _; omega)
    (t := 6000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 1500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hL0 := comp_cost _ tm3_1 st hN1 (tm3_1_cost (L, (T, n)) (W := 4 * W) (by dsimp only; omega))
    (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (nat3Enc (L, (T, n))).length + (natEnc L).length + 1 ≤ _; omega)
    (t := 16000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hT0 := comp_cost _ tm3_2 st hN1 (tm3_2_cost (L, (T, n)) (W := 4 * W) (by dsimp only; omega))
    (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (nat3Enc (L, (T, n))).length + (natEnc T).length + 1 ≤ _; omega)
    (t := 18000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hLT := pair_cost _ _ st hL0 hT0 (l := 120 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (natEnc L).length + (natEnc T).length + 1 ≤ _; omega)
    (t := 80000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAP := comp_cost _ (TM2Spec.snd nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) st hDyn0
    (snd_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) st.2 (l := 50 * W + 4 * W ^ 2) (by dsimp only [st]; omega))
    (l := 200 * W + 10 * W ^ 2)
    (by change (scanEOStateEnc st).length + (scanEODynEnc st.2).length + (pairBitEnc nat2Enc (listBitEnc natEnc) (acc, ps)).length + 1 ≤ _; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hPs0 := comp_cost _ (TM2Spec.snd nat2Enc (listBitEnc natEnc)) st hAP
    (snd_cost nat2Enc (listBitEnc natEnc) (acc, ps) (l := 20 * W + 4 * W ^ 2) (by dsimp only; omega))
    (l := 160 * W + 10 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc nat2Enc (listBitEnc natEnc) (acc, ps)).length + (listBitEnc natEnc ps).length + 1 ≤ _; omega)
    (t := 30000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hLTPs := pair_cost _ _ st hLT hPs0 (l := 130 * W + 8 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc natEnc natEnc (L, T)).length + (listBitEnc natEnc ps).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc (L, T)]; dsimp only; omega)
    (t := 25 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hMap0 := tmMapLogApprox_cost M ((L, T), ps) hW hL hT hP_W
  have hMap : (tmMapLogApprox M).timeOf ((L, T), ps) ≤ 2 * 10 ^ 25 * (τ + 1) * U ∧
      (tmMapLogApprox M).spaceOf ((L, T), ps) ≤ 40000 * MS + 4 * 10 ^ 10 * W ^ 2 + 1000 * (τ + 1) * W := by
    have hps_le_τ : ps.length + 1 ≤ τ + 1 := by omega
    constructor
    · calc (tmMapLogApprox M).timeOf ((L, T), ps)
          ≤ 2 * 10 ^ 25 * (ps.length + 1) * U := hMap0.1
        _ ≤ 2 * 10 ^ 25 * (τ + 1) * U := Nat.mul_le_mul_right U (Nat.mul_le_mul_left _ hps_le_τ)
    · have h1 : 1000 * (ps.length + 1) * W ≤ 1000 * (τ + 1) * W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hps_le_τ)
      exact le_trans hMap0.2 (by dsimp only [MS]; omega)
  have hPfs := comp_cost _ (tmMapLogApprox M) st hLTPs hMap (l := 130 * W + 10 * W ^ 2 + 16 * τW)
    (by change (scanEOStateEnc st).length + (pairBitEnc nat2Enc (listBitEnc natEnc) ((L, T), ps)).length +
          (listBitEnc nat2Enc pfs).length + 1 ≤ _
        rw [pairBitEnc_length nat2Enc (listBitEnc natEnc) ((L, T), ps), nat2Enc_length]; dsimp only; omega)
    (t := 5 * 10 ^ 25 * (τ + 1) * U)
    (by have h1 : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
        have h2 : τW ≤ (τ + 1) * U := by
          calc τW = τ * W := rfl
            _ ≤ (τ + 1) * W := Nat.mul_le_mul_right W (by omega)
            _ ≤ (τ + 1) * U := Nat.mul_le_mul_left _ hW_U
        nlinarith only [h1, h2, hW_W2, hW])
    (s := 45000 * MS + 45 * 10 ^ 9 * W ^ 2 + 1500 * (τ + 1) * W)
    (by have h1500 : 1500 * (τ + 1) * W = 1500 * τW + 1500 * W := by dsimp only [τW]; ring
        linarith [h1500, hW_W2, Nat.zero_le MS, Nat.zero_le τW, hW])
    (by have h1500 : 1500 * (τ + 1) * W = 1500 * τW + 1500 * W := by dsimp only [τW]; ring
        have h1000 : 1000 * (τ + 1) * W = 1000 * τW + 1000 * W := by dsimp only [τW]; ring
        linarith [h1500, h1000, hW_W2, Nat.zero_le MS, Nat.zero_le τW, hW])
  have hExp0 := tmExpandSqfreeDivs_cost M pfs hm1 hW (by omega) (by omega) (by omega) hpfs_nd hpfs_pr
  have hExp : (tmExpandSqfreeDivs M).timeOf pfs ≤ 24 * 10 ^ 9 * (τ + 1) * U ∧
      (tmExpandSqfreeDivs M).spaceOf pfs ≤ 500 * MS + 60000 * W ^ 2 + 6000 * (τ + 1) * W := by
    have hMW : mulTimeBound M (10 * W) + 10 ^ 3 * W ≤ 2 * 10 ^ 3 * U := by nlinarith only [hM10_le, hM0_U, hW_U, hW]
    have hDle : 2 ^ pfs.length ≤ τ + 1 := by rw [hpfs_len]; omega
    constructor
    · calc (tmExpandSqfreeDivs M).timeOf pfs
          ≤ 12 * 10 ^ 6 * 2 ^ pfs.length * (mulTimeBound M (10 * W) + 10 ^ 3 * W) := hExp0.1
        _ ≤ 12 * 10 ^ 6 * (τ + 1) * (2 * 10 ^ 3 * U) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hDle) hMW
        _ = 24 * 10 ^ 9 * (τ + 1) * U := by ring
    · have h1 : 6000 * 2 ^ pfs.length * W ≤ 6000 * (τ + 1) * W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hDle)
      have h2 := hExp0.2
      have h3 : 60000 * W ≤ 60000 * W ^ 2 := by nlinarith only [hW_W2]
      have h4 : 500 * mulSpace M (10 * W) ≤ 500 * MS := Nat.mul_le_mul_left 500 hMS10_le
      omega
  dsimp only [tmEvalAtMDivs, TM2Spec.weaken]
  exact comp_cost _ (tmExpandSqfreeDivs M) st hPfs hExp (l := 120 * W + 4 * W ^ 2 + 40 * τW)
    (by change (scanEOStateEnc st).length + (listBitEnc nat2Enc pfs).length + (listBitEnc divEntryEnc divs).length + 1 ≤ _; omega)
    (t := 2 * 10 ^ 26 * (τ + 1) * U)
    (by have h1 : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
        have h2 : τW ≤ (τ + 1) * U := by
          calc τW = τ * W := rfl
            _ ≤ (τ + 1) * W := Nat.mul_le_mul_right W (by omega)
            _ ≤ (τ + 1) * U := Nat.mul_le_mul_left _ hW_U
        nlinarith only [h1, h2, hW_W2, hW])
    (s := 50000 * MS + 50 * 10 ^ 9 * W ^ 2 + 7000 * (τ + 1) * W)
    (by have h7000 : 7000 * (τ + 1) * W = 7000 * τW + 7000 * W := by dsimp only [τW]; ring
        have h1500 : 1500 * (τ + 1) * W = 1500 * τW + 1500 * W := by dsimp only [τW]; ring
        linarith [h7000, h1500, hW_W2, Nat.zero_le MS, Nat.zero_le τW, hW])
    (by have h7000 : 7000 * (τ + 1) * W = 7000 * τW + 7000 * W := by dsimp only [τW]; ring
        have h6000 : 6000 * (τ + 1) * W = 6000 * τW + 6000 * W := by dsimp only [τW]; ring
        linarith [h7000, h6000, hW_W2, Nat.zero_le MS, Nat.zero_le τW, hW])

attribute [irreducible] tmEvalAtMDivs

private noncomputable def tmEvalAtMTrue (M : MulSpec) :
    TM2Spec scanEOStateEnc nat2Enc evalAtMTrueFn :=
  let mDyn := TM2Spec.snd scanEOParamsEnc scanEODynEnc
  let mAP := TM2Spec.comp mDyn (TM2Spec.snd nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mAcc := TM2Spec.comp mAP (TM2Spec.fst nat2Enc (listBitEnc natEnc))
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (tmBuildEvalDivParams M) mAcc) (tmEvalAtMDivs M))
    (tmEvalDivsCorr M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEvalAtMTrue_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : s.1.1.1 + 1 ≤ W) (hT : (natEnc s.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc s.1.1.2.2).length + 1 ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hm1 : 1 ≤ mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1)
    (hmL : (natEnc (mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1)).length + 1 ≤ W)
    (hPsLen : s.2.2.2.length ≤ W)
    (hPsNd : s.2.2.2.Nodup)
    (hPsPr : ∀ p ∈ s.2.2.2, p.Prime ∧ p ∣ mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1)
    (hAccBd : s.2.2.1.1 + s.2.2.1.2 + 2 ^ s.2.2.2.length ≤ (2 * s.1.1.2.2 + 2) ^ 2) :
    let m := mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmEvalAtMTrue M).timeOf s ≤ 4 * 10 ^ 29 * (m.divisors.card + 1) * U ∧
    (tmEvalAtMTrue M).spaceOf s ≤ 10 ^ 5 * MS + 10 ^ 11 * W ^ 2 + 10 ^ 4 * (m.divisors.card + 1) * W := by
  rcases s with ⟨⟨⟨L, ⟨T, n⟩⟩, ⟨W₂, Δ₀⟩⟩, ⟨⟨j, ⟨u, fx⟩⟩, ⟨acc, ps⟩⟩⟩
  dsimp only at hL hT hn hW2 hΔ hJ hU hFX hm1 hmL hPsLen hPsNd hPsPr hAccBd ⊢
  set st : ScanEOState := (((L, (T, n)), (W₂, Δ₀)), ((j, (u, fx)), (acc, ps)))
  set m := mOfJU W₂ Δ₀ j u
  set D := 2 ^ ps.length
  set τ := m.divisors.card
  have hD_le_τ : D ≤ τ := two_pow_le_card_divisors_of_prime_dvd hm1 hPsNd hPsPr
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hM10_le : mulTimeBound M (10 * W) ≤ M0 := mulTimeBound_mono M (by omega)
  have hMS10_le : mulSpace M (10 * W) ≤ MS := mulSpace_mono M (by omega)
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hM0_U : M0 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hAcc1 : (natEnc acc.1).length ≤ 4 * W :=
    natEnc_le_4W_of_le_sq hW hn (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hAccBd))
  have hAcc2 : (natEnc acc.2).length ≤ 4 * W :=
    natEnc_le_4W_of_le_sq hW hn (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hAccBd))
  have hP_W : ∀ p ∈ ps, (natEnc p).length + 1 ≤ W := fun p hp => by
    have h1 := (hPsPr p hp).2
    have h2 := natEnc_length_mono (Nat.le_of_dvd hm1 h1); omega
  have hPsL : (listBitEnc natEnc ps).length ≤ 3 * W ^ 2 := by
    have h1 := listBitEnc_length_le_mul natEnc (W := W) (fun p hp => by have := hP_W p hp; omega)
    have h2 : ps.length * (2 * W + 2) ≤ 3 * W ^ 2 := by nlinarith only [hPsLen, hW]
    omega
  have hParL : (scanEOParamsEnc st.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; dsimp only [st]; omega
  have hAccL : (nat2Enc acc).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hJUFL : (nat3Enc (j, (u, fx))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hAPL : (pairBitEnc nat2Enc (listBitEnc natEnc) (acc, ps)).length ≤ 30 * W + 3 * W ^ 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hDynL : (scanEODynEnc st.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; dsimp only [st]; omega
  have hInL : (scanEOStateEnc st).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  set pfs := ps.map (fun p => (p, logApprox L T p))
  set divs := expandSqfreeDivs pfs
  set epar : EvalDivParams := buildEvalDivParamsFn st
  have hpfs_len : pfs.length = ps.length := List.length_map ..
  have hdivs_len : divs.length = D := by dsimp only [divs, D]; rw [expandSqfreeDivs_length, hpfs_len]
  have hpfs_nd : (pfs.map Prod.fst).Nodup := by
    dsimp only [pfs]; rw [List.map_map]
    have : (Prod.fst ∘ fun p => (p, logApprox L T p)) = id := rfl
    rw [this, List.map_id]; exact hPsNd
  have hpfs_pr : ∀ pf ∈ pfs, pf.1.Prime ∧ pf.1 ∣ m ∧ pf.2 ≤ T * (W + 1) := by
    intro pf hpf
    rcases List.mem_map.mp hpf with ⟨p, hp, rfl⟩
    have hpr := hPsPr p hp
    have hlog : Nat.log 2 p ≤ W := by
      have := hP_W p hp; rw [natLog2_eq_natEnc_length_sub_one]; omega
    exact ⟨hpr.1, hpr.2, le_trans (logApprox_le_T_mul_log2_succ L T p) (Nat.mul_le_mul_left T (by omega))⟩
  have hdivs_mem : ∀ e ∈ divs, (natEnc e.1).length ≤ W ∧ (natEnc e.2.2).length ≤ 4 * W := by
    have hacc0 : ∀ e ∈ ([(1, (false, 0))] : List (ℕ × (Bool × ℕ))), e.1 ∣ m ∧ e.2.2 ≤ 0 := by
      intro e he; rcases List.mem_singleton.mp he with rfl; exact ⟨one_dvd m, le_rfl⟩
    have hcop0 : ∀ e ∈ ([(1, (false, 0))] : List (ℕ × (Bool × ℕ))), ∀ pf ∈ pfs, Nat.Coprime e.1 pf.1 := by
      intro e he pf _; rcases List.mem_singleton.mp he with rfl; exact Nat.coprime_one_left pf.1
    have hbd := expandSqfreeDivs_mem_bound hm1 pfs [(1, (false, 0))] hacc0 hpfs_nd
      (fun pf hpf => ⟨(hpfs_pr pf hpf).1, (hpfs_pr pf hpf).2.1⟩) hcop0
    have hsum : (pfs.map Prod.snd).sum ≤ W * (T * (W + 1)) := by
      have h1 : (pfs.map Prod.snd).sum ≤ pfs.length * (T * (W + 1)) := by
        have := List.sum_le_length_nsmul (pfs.map Prod.snd) (T * (W + 1)) (fun x hx => by
          rcases List.mem_map.mp hx with ⟨pf, hpf, rfl⟩; exact (hpfs_pr pf hpf).2.2)
        simpa using this
      exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
    intro e he
    have hebd := hbd e he
    exact ⟨le_trans (natEnc_length_mono (Nat.le_of_dvd hm1 hebd.1)) (by omega),
           natEnc_fSum_le (T := T) hW (by omega) (le_trans hebd.2 (by rw [Nat.zero_add]; exact hsum))⟩
  set DW := D * W
  set τW := τ * W
  have hDW_le_τW : DW ≤ τW := Nat.mul_le_mul_right W hD_le_τ
  have hDivsL : (listBitEnc divEntryEnc divs).length ≤ 18 * DW := by
    have hmem : ∀ e ∈ divs, (divEntryEnc e).length ≤ 8 * W := fun e he => by
      have := hdivs_mem e he; rw [divEntryEnc_length]; omega
    have h1 := listBitEnc_length_le_mul divEntryEnc hmem
    rw [hdivs_len] at h1
    have h2 : D * (2 * (8 * W) + 2) ≤ 18 * DW := by dsimp only [DW]; nlinarith only [hW]
    omega
  have hEParL : (evalDivParamsEnc epar).length ≤ 35 * W := by
    rw [evalDivParamsEnc_length]; dsimp only [epar, buildEvalDivParamsFn, st]
    have hm_eq : mOfJU W₂ Δ₀ j u = m := rfl
    rw [hm_eq]; omega
  have hAccOutL : (nat2Enc (evalAtMTrueFn st)).length ≤ 13 * W := by
    have hadd : (evalAtMTrueFn st).1 + (evalAtMTrueFn st).2 ≤ acc.1 + acc.2 + divs.length :=
      evalDivsCorr_add_le ..
    rw [hdivs_len] at hadd
    have h1 : (natEnc (evalAtMTrueFn st).1).length ≤ 4 * W :=
      natEnc_le_4W_of_le_sq hW hn (by dsimp only [D] at hadd; omega)
    have h2 : (natEnc (evalAtMTrueFn st).2).length ≤ 4 * W :=
      natEnc_le_4W_of_le_sq hW hn (by dsimp only [D] at hadd; omega)
    rw [nat2Enc_length]; omega
  have hDyn0 := snd_cost scanEOParamsEnc scanEODynEnc st (l := 80 * W + 4 * W ^ 2) (by omega)
  have hAP := comp_cost _ (TM2Spec.snd nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) st hDyn0
    (snd_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) st.2 (l := 50 * W + 4 * W ^ 2) (by dsimp only [st]; omega))
    (l := 200 * W + 10 * W ^ 2)
    (by change (scanEOStateEnc st).length + (scanEODynEnc st.2).length + (pairBitEnc nat2Enc (listBitEnc natEnc) (acc, ps)).length + 1 ≤ _; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAcc0 := comp_cost _ (TM2Spec.fst nat2Enc (listBitEnc natEnc)) st hAP
    (fst_cost nat2Enc (listBitEnc natEnc) (acc, ps) (l := 20 * W + 4 * W ^ 2) (by dsimp only; omega))
    (l := 160 * W + 8 * W ^ 2)
    (by change (scanEOStateEnc st).length + (pairBitEnc nat2Enc (listBitEnc natEnc) (acc, ps)).length + (nat2Enc acc).length + 1 ≤ _; omega)
    (t := 30000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hEPar0 := tmBuildEvalDivParams_cost M st hW hLL (by dsimp only [st]; omega) (by dsimp only [st]; omega)
    hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPsL
  have hEPar : (tmBuildEvalDivParams M).timeOf st ≤ 20000 * M0 + 12 * 10 ^ 7 * W ^ 2 ∧
      (tmBuildEvalDivParams M).spaceOf st ≤ 100 * MS + 4 * 10 ^ 4 * W ^ 2 := by
    have h1 := hEPar0.1; have h2 := hEPar0.2
    have hM1 : 20000 * mulTimeBound M (10 * W) ≤ 20000 * M0 := Nat.mul_le_mul_left 20000 hM10_le
    have hMS1 : 100 * mulSpace M (10 * W) ≤ 100 * MS := Nat.mul_le_mul_left 100 hMS10_le
    exact ⟨by omega, by omega⟩
  have hDivs0 := tmEvalAtMDivs_cost M st hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hm1 hmL hPsLen hPsNd hPsPr
  have hDivs : (tmEvalAtMDivs M).timeOf st ≤ 2 * 10 ^ 26 * (τ + 1) * U ∧
      (tmEvalAtMDivs M).spaceOf st ≤ 50000 * MS + 50 * 10 ^ 9 * W ^ 2 + 7000 * (τ + 1) * W := hDivs0
  have hEParAcc := pair_cost _ _ st hEPar hAcc0 (l := 170 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc st).length + (evalDivParamsEnc epar).length + (nat2Enc acc).length + 1 ≤ _; omega)
    (t := 50000 * M0 + 3 * 10 ^ 8 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 150 * MS + 5 * 10 ^ 4 * W ^ 2)
    (by linarith [Nat.zero_le MS, hW_W2, hW]) (by linarith [Nat.zero_le MS, hW_W2, hW])
  have hArg := pair_cost _ _ st hEParAcc hDivs (l := 210 * W + 4 * W ^ 2 + 20 * τW)
    (by change (scanEOStateEnc st).length + (pairBitEnc evalDivParamsEnc nat2Enc (epar, acc)).length +
          (listBitEnc divEntryEnc divs).length + 1 ≤ _
        rw [pairBitEnc_length evalDivParamsEnc nat2Enc (epar, acc)]; dsimp only; omega)
    (t := 5 * 10 ^ 26 * (τ + 1) * U)
    (by have h1 : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
        have h2 : M0 ≤ (τ + 1) * U := le_trans hM0_U (Nat.le_mul_of_pos_left U (by omega))
        have h3 : τW ≤ (τ + 1) * U := by
          calc τW = τ * W := rfl
            _ ≤ (τ + 1) * W := Nat.mul_le_mul_right W (by omega)
            _ ≤ (τ + 1) * U := Nat.mul_le_mul_left _ hW_U
        nlinarith only [h1, h2, h3, hW_W2, hW])
    (s := 55000 * MS + 55 * 10 ^ 9 * W ^ 2 + 7500 * (τ + 1) * W)
    (by have h7500 : 7500 * (τ + 1) * W = 7500 * τW + 7500 * W := by dsimp only [τW]; ring
        linarith [h7500, hW_W2, Nat.zero_le MS, Nat.zero_le τW, hW])
    (by have h7500 : 7500 * (τ + 1) * W = 7500 * τW + 7500 * W := by dsimp only [τW]; ring
        have h7000 : 7000 * (τ + 1) * W = 7000 * τW + 7000 * W := by dsimp only [τW]; ring
        linarith [h7500, h7000, hW_W2, Nat.zero_le MS, Nat.zero_le τW, hW])
  have hEval0 := tmEvalDivsCorr_cost M ((epar, acc), divs) hW hL hT hn hΔ hU hFX hmL
    (by dsimp only [epar, buildEvalDivParamsFn, st]; rw [hdivs_len]; exact hAccBd) hdivs_mem
  have hEval : (tmEvalDivsCorr M).timeOf ((epar, acc), divs) ≤ 10 ^ 29 * (τ + 1) * U ∧
      (tmEvalDivsCorr M).spaceOf ((epar, acc), divs) ≤ 70000 * MS + 7 * 10 ^ 10 * W ^ 2 + 1000 * (τ + 1) * W := by
    have hd_le_τ : divs.length + 1 ≤ τ + 1 := by omega
    constructor
    · calc (tmEvalDivsCorr M).timeOf ((epar, acc), divs)
          ≤ 10 ^ 29 * (divs.length + 1) * U := hEval0.1
        _ ≤ 10 ^ 29 * (τ + 1) * U := Nat.mul_le_mul_right U (Nat.mul_le_mul_left _ hd_le_τ)
    · have h1 : 1000 * (divs.length + 1) * W ≤ 1000 * (τ + 1) * W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hd_le_τ)
      exact le_trans hEval0.2 (by dsimp only [MS]; omega)
  dsimp only [tmEvalAtMTrue, TM2Spec.weaken]
  exact comp_cost _ (tmEvalDivsCorr M) st hArg hEval (l := 320 * W + 4 * W ^ 2 + 25 * τW)
    (by change (scanEOStateEnc st).length +
          (pairBitEnc (pairBitEnc evalDivParamsEnc nat2Enc) (listBitEnc divEntryEnc) ((epar, acc), divs)).length +
          (nat2Enc (evalAtMTrueFn st)).length + 1 ≤ _
        rw [pairBitEnc_length (pairBitEnc evalDivParamsEnc nat2Enc) (listBitEnc divEntryEnc),
            pairBitEnc_length evalDivParamsEnc nat2Enc]; dsimp only; omega)
    (t := 4 * 10 ^ 29 * (τ + 1) * U)
    (by have h1 : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
        have h3 : τW ≤ (τ + 1) * U := by
          calc τW = τ * W := rfl
            _ ≤ (τ + 1) * W := Nat.mul_le_mul_right W (by omega)
            _ ≤ (τ + 1) * U := Nat.mul_le_mul_left _ hW_U
        nlinarith only [h1, h3, hW_W2, hW])
    (s := 10 ^ 5 * MS + 10 ^ 11 * W ^ 2 + 10 ^ 4 * (τ + 1) * W)
    (by have h10k : 10 ^ 4 * (τ + 1) * W = 10 ^ 4 * τW + 10 ^ 4 * W := by dsimp only [τW]; ring
        have h7500 : 7500 * (τ + 1) * W = 7500 * τW + 7500 * W := by dsimp only [τW]; ring
        linarith [h10k, h7500, hW_W2, Nat.zero_le MS, Nat.zero_le τW, hW])
    (by have h10k : 10 ^ 4 * (τ + 1) * W = 10 ^ 4 * τW + 10 ^ 4 * W := by dsimp only [τW]; ring
        have h1000 : 1000 * (τ + 1) * W = 1000 * τW + 1000 * W := by dsimp only [τW]; ring
        linarith [h10k, h1000, hW_W2, Nat.zero_le MS, Nat.zero_le τW, hW])

attribute [irreducible] tmEvalAtMTrue

private noncomputable def tmEvalAtM (M : MulSpec) :
    TM2Spec scanEOStateEnc nat2Enc evalAtMFn :=
  let mDyn := TM2Spec.snd scanEOParamsEnc scanEODynEnc
  let mAP := TM2Spec.comp mDyn (TM2Spec.snd nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mAcc := TM2Spec.comp mAP (TM2Spec.fst nat2Enc (listBitEnc natEnc))
  let m := TM2Spec.cond (tmValidM M) (tmEvalAtMTrue M) mAcc
  m.weaken (fun s => by
    dsimp only [evalAtMFn, evalAtM, validMOfState, evalAtMTrueFn]
    by_cases hv : validM s.1.1.2.2 s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1 = true <;>
      simp only [hv, ↓reduceIte, Bool.false_eq_true])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEvalAtM_cost_valid (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : s.1.1.1 + 1 ≤ W) (hT : (natEnc s.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc s.1.1.2.2).length + 1 ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hValid : validM s.1.1.2.2 s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1 = true)
    (hmL : (natEnc (mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1)).length + 1 ≤ W)
    (hPsLen : s.2.2.2.length ≤ W)
    (hPsNd : s.2.2.2.Nodup)
    (hPsPr : ∀ p ∈ s.2.2.2, p.Prime ∧ p ∣ mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1)
    (hAccBd : s.2.2.1.1 + s.2.2.1.2 + 2 ^ s.2.2.2.length ≤ (2 * s.1.1.2.2 + 2) ^ 2) :
    let m := mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmEvalAtM M).timeOf s ≤ 10 ^ 30 * (m.divisors.card + 1) * U ∧
    (tmEvalAtM M).spaceOf s ≤ 2 * 10 ^ 5 * MS + 2 * 10 ^ 11 * W ^ 2 + 2 * 10 ^ 4 * (m.divisors.card + 1) * W := by
  have hm1 : 1 ≤ mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1 := (mOfJU_pos_and_le hValid).1
  set m := mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1
  set τ := m.divisors.card
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hM10_le : mulTimeBound M (10 * W) ≤ M0 := mulTimeBound_mono M (by omega)
  have hMS10_le : mulSpace M (10 * W) ≤ MS := mulSpace_mono M (by omega)
  have hLL : (natEnc s.1.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hW_U : W ≤ U := le_trans hW_W2 hW2_U
  have hM0_U : M0 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W :=
    natEnc_le_4W_of_le_sq hW hn (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hAccBd))
  have hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W :=
    natEnc_le_4W_of_le_sq hW hn (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hAccBd))
  have hPsL : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2 := by
    have h1 := listBitEnc_length_le_mul natEnc (W := W) (fun p hp => by
      have := natEnc_length_mono (Nat.le_of_dvd hm1 (hPsPr p hp).2); omega)
    have h2 : s.2.2.2.length * (2 * W + 2) ≤ 3 * W ^ 2 := by nlinarith only [hPsLen, hW]
    omega
  have hInL : (scanEOStateEnc s).length ≤ 110 * W + 3 * W ^ 2 := by
    rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]; omega
  have hVal0 := tmValidM_cost M s hW hLL (by omega) (by omega) hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPsL
  have hVal : (tmValidM M).timeOf s ≤ 4000 * M0 + 6 * 10 ^ 7 * W ^ 2 ∧
      (tmValidM M).spaceOf s ≤ 100 * MS + 4 * 10 ^ 4 * W ^ 2 :=
    ⟨by nlinarith only [hVal0.1, hM10_le, hW_W2, hW], by linarith [hVal0.2, hMS10_le, Nat.zero_le MS]⟩
  have hTrue0 := tmEvalAtMTrue_cost M s hW hL hT hn hW2 hΔ hJ hU hFX hm1 hmL hPsLen hPsNd hPsPr hAccBd
  have hTrue : (tmEvalAtMTrue M).timeOf s ≤ 4 * 10 ^ 29 * (τ + 1) * U ∧
      (tmEvalAtMTrue M).spaceOf s ≤ 10 ^ 5 * MS + 10 ^ 11 * W ^ 2 + 10 ^ 4 * (τ + 1) * W := hTrue0
  have hAccOutL : (nat2Enc (evalAtMTrueFn s)).length ≤ 13 * W := by
    have hadd : (evalAtMTrueFn s).1 + (evalAtMTrueFn s).2 ≤ s.2.2.1.1 + s.2.2.1.2 + (expandSqfreeDivs (s.2.2.2.map (fun p => (p, logApprox s.1.1.1 s.1.1.2.1 p)))).length :=
      evalDivsCorr_add_le ..
    rw [expandSqfreeDivs_length, List.length_map] at hadd
    have h1 : (natEnc (evalAtMTrueFn s).1).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
    have h2 : (natEnc (evalAtMTrueFn s).2).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
    rw [nat2Enc_length]; omega
  dsimp only [tmEvalAtM, TM2Spec.weaken]
  have hV' : validMOfState s = true := hValid
  exact cond_cost (tmValidM M) (tmEvalAtMTrue M) _ s hVal
    (t1 := 4 * 10 ^ 29 * (τ + 1) * U) (by rw [hV']; simp only [↓reduceIte]; exact hTrue.1)
    (sb := 10 ^ 5 * MS + 10 ^ 11 * W ^ 2 + 10 ^ 4 * (τ + 1) * W)
    (by rw [hV']; simp only [↓reduceIte]; exact hTrue.2)
    (l := 130 * W + 4 * W ^ 2) (by rw [hV']; simp only [↓reduceIte]; omega)
    (t := 10 ^ 30 * (τ + 1) * U)
    (by have h1 : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
        have h2 : M0 ≤ (τ + 1) * U := le_trans hM0_U (Nat.le_mul_of_pos_left U (by omega))
        nlinarith only [h1, h2, hW_W2, hW])
    (s := 2 * 10 ^ 5 * MS + 2 * 10 ^ 11 * W ^ 2 + 2 * 10 ^ 4 * (τ + 1) * W)
    (by have : 0 ≤ 2 * 10 ^ 4 * (τ + 1) * W := Nat.zero_le _
        linarith [hW_W2, Nat.zero_le MS, this, hW])
    (by have : 0 ≤ 10 ^ 4 * (τ + 1) * W := Nat.zero_le _
        have h2x : 2 * 10 ^ 4 * (τ + 1) * W = 10 ^ 4 * (τ + 1) * W + 10 ^ 4 * (τ + 1) * W := by ring
        linarith [hW_W2, Nat.zero_le MS, this, h2x, hW])

attribute [irreducible] tmEvalAtM

/-! ### 2.5 `tmScanEvenBranch`, `tmScanOddPrep`, `tmScanOddBody`, `tmScanEvenOddStep` -/

private def scanEvenBranchFn (a : ScanEOState × (ℕ × ℕ)) : List (ℕ × ℕ) × ScanEOState :=
  let par := a.1.1; let dyn := a.1.2; let rc := a.2
  ([], (par, (dyn.1, (dyn.2.1, rc.2 :: dyn.2.2))))

private noncomputable def tmScanEvenBranch :
    TM2Spec (pairBitEnc scanEOStateEnc nat2Enc) (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc)
      scanEvenBranchFn :=
  let mSt := TM2Spec.fst scanEOStateEnc nat2Enc
  let mPar := TM2Spec.comp mSt (TM2Spec.fst scanEOParamsEnc scanEODynEnc)
  let mDyn := TM2Spec.comp mSt (TM2Spec.snd scanEOParamsEnc scanEODynEnc)
  let mJUF := TM2Spec.comp mDyn (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mAP := TM2Spec.comp mDyn (TM2Spec.snd nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mAcc := TM2Spec.comp mAP (TM2Spec.fst nat2Enc (listBitEnc natEnc))
  let mPs := TM2Spec.comp mAP (TM2Spec.snd nat2Enc (listBitEnc natEnc))
  let mP := TM2Spec.comp (TM2Spec.snd scanEOStateEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mPs' := TM2Spec.comp (TM2Spec.pair mP mPs) (tmListCons natEnc)
  let mNewSt := TM2Spec.pair mPar (TM2Spec.pair mJUF (TM2Spec.pair mAcc mPs'))
  let mNil := TM2Spec.const (pairBitEnc scanEOStateEnc nat2Enc) (listBitEnc nat2Enc) []
  let m := TM2Spec.pair mNil mNewSt
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanEvenBranch_cost (a : ScanEOState × (ℕ × ℕ)) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc a.1.1.1.1).length ≤ W) (hT : (natEnc a.1.1.1.2.1).length ≤ W)
    (hn : (natEnc a.1.1.1.2.2).length ≤ W) (hW2 : (natEnc a.1.1.2.1).length ≤ W)
    (hΔ : (natEnc a.1.1.2.2).length ≤ W)
    (hJ : (natEnc a.1.2.1.1).length ≤ W) (hU : (natEnc a.1.2.1.2.1).length ≤ W)
    (hFX : (natEnc a.1.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc a.1.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc a.1.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc a.1.2.2.2).length ≤ 3 * W ^ 2)
    (hR1 : (natEnc a.2.1).length ≤ 3 * W) (hR2 : (natEnc a.2.2).length ≤ W) :
    tmScanEvenBranch.timeOf a ≤ 10 ^ 7 * W ^ 2 ∧
    tmScanEvenBranch.spaceOf a ≤ 3 * 10 ^ 4 * W ^ 2 := by
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hParL : (scanEOParamsEnc a.1.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; omega
  have hJUFL : (nat3Enc a.1.2.1).length ≤ 10 * W := by rw [nat3Enc_length]; omega
  have hAccL : (nat2Enc a.1.2.2.1).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hAPL : (pairBitEnc nat2Enc (listBitEnc natEnc) a.1.2.2).length ≤ 30 * W + 3 * W ^ 2 := by
    rw [pairBitEnc_length]; omega
  have hDynL : (scanEODynEnc a.1.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; omega
  have hStL : (scanEOStateEnc a.1).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  have hRecL : (nat2Enc a.2).length ≤ 8 * W := by rw [nat2Enc_length]; omega
  have hInL : (pairBitEnc scanEOStateEnc nat2Enc a).length ≤ 235 * W + 6 * W ^ 2 := by
    rw [pairBitEnc_length]; omega
  have hPs'L : (listBitEnc natEnc (a.2.2 :: a.1.2.2.2)).length ≤ 3 * W + 3 * W ^ 2 := by
    rw [listBitEnc_cons_length]; omega
  have hAP'L : (pairBitEnc nat2Enc (listBitEnc natEnc) (a.1.2.2.1, a.2.2 :: a.1.2.2.2)).length ≤ 35 * W + 3 * W ^ 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hDyn'L : (scanEODynEnc (a.1.2.1, (a.1.2.2.1, a.2.2 :: a.1.2.2.2))).length ≤ 60 * W + 3 * W ^ 2 := by
    rw [scanEODynEnc, pairBitEnc_length]; dsimp only; omega
  have hSt'L : (scanEOStateEnc (a.1.1, (a.1.2.1, (a.1.2.2.1, a.2.2 :: a.1.2.2.2)))).length ≤ 120 * W + 3 * W ^ 2 := by
    rw [scanEOStateEnc, pairBitEnc_length]; dsimp only; omega
  have hNilL : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
  have hSt0 := fst_cost scanEOStateEnc nat2Enc a (l := 120 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hRc0 := snd_cost scanEOStateEnc nat2Enc a (l := 120 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hPar0 := comp_cost _ (TM2Spec.fst scanEOParamsEnc scanEODynEnc) a hSt0
    (fst_cost scanEOParamsEnc scanEODynEnc a.1 (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 380 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hDyn0 := comp_cost _ (TM2Spec.snd scanEOParamsEnc scanEODynEnc) a hSt0
    (snd_cost scanEOParamsEnc scanEODynEnc a.1 (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 410 * W + 12 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJUF0 := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) a hDyn0
    (fst_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) a.1.2 (l := 50 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 310 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 35000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 4000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAP0 := comp_cost _ (TM2Spec.snd nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) a hDyn0
    (snd_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) a.1.2 (l := 50 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 330 * W + 12 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 35000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 4000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAcc0 := comp_cost _ (TM2Spec.fst nat2Enc (listBitEnc natEnc)) a hAP0
    (fst_cost nat2Enc (listBitEnc natEnc) a.1.2.2 (l := 20 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 290 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 80000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hPs0 := comp_cost _ (TM2Spec.snd nat2Enc (listBitEnc natEnc)) a hAP0
    (snd_cost nat2Enc (listBitEnc natEnc) a.1.2.2 (l := 20 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 280 * W + 12 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 80000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hP0 := comp_cost _ (TM2Spec.snd natEnc natEnc) a hRc0
    (snd_cost natEnc natEnc a.2 (l := 5 * W) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 250 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hPPs := pair_cost _ _ a hP0 hPs0 (l := 250 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 200000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 7500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hCons : (tmListCons natEnc).timeOf (a.2.2, a.1.2.2.2) ≤ 20 * W ^ 2 ∧
      (tmListCons natEnc).spaceOf (a.2.2, a.1.2.2.2) ≤ 15 * W ^ 2 := by
    have ht := tmListCons_timeOf_le natEnc (a.2.2, a.1.2.2.2); dsimp only at ht
    have hs := tmListCons_spaceOf_le natEnc (a.2.2, a.1.2.2.2); dsimp only at hs
    exact ⟨by nlinarith only [ht, hR2, hPs, hW_W2, hW], by nlinarith only [hs, hR2, hPs, hW_W2, hW]⟩
  have hPs' := comp_cost _ (tmListCons natEnc) a hPPs hCons (l := 250 * W + 12 * W ^ 2)
    (by change (pairBitEnc scanEOStateEnc nat2Enc a).length +
          (pairBitEnc natEnc (listBitEnc natEnc) (a.2.2, a.1.2.2.2)).length +
          (listBitEnc natEnc (a.2.2 :: a.1.2.2.2)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc (listBitEnc natEnc)]; dsimp only; omega)
    (t := 410000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 9500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAP' := pair_cost _ _ a hAcc0 hPs' (l := 260 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hDyn' := pair_cost _ _ a hJUF0 hAP' (l := 290 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 21 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 15000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hNewSt := pair_cost _ _ a hPar0 hDyn' (l := 330 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 44 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 18000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hNil := const_cost (pairBitEnc scanEOStateEnc nat2Enc) (listBitEnc nat2Enc) [] a
    (l := 240 * W + 7 * W ^ 2) (by rw [hNilL]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  dsimp only [tmScanEvenBranch, TM2Spec.weaken]
  exact pair_cost _ _ a hNil hNewSt (l := 360 * W + 10 * W ^ 2)
    (by rw [hNilL]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 10 ^ 7 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])

attribute [irreducible] tmScanEvenBranch

private def scanOddLTXFn (s : ScanEOState) : ℕ × (ℕ × ℕ) :=
  (s.1.1.1, (s.1.1.2.1, s.2.1.1 * s.1.2.1 - 1))

private noncomputable def tmScanOddLTX (M : MulSpec) :
    TM2Spec scanEOStateEnc nat3Enc scanOddLTXFn :=
  let mPar := TM2Spec.fst scanEOParamsEnc scanEODynEnc
  let mN1 := TM2Spec.comp mPar (TM2Spec.fst nat3Enc nat2Enc)
  let mL := TM2Spec.comp mN1 tm3_1
  let mT := TM2Spec.comp mN1 tm3_2
  let mW2 := TM2Spec.comp (TM2Spec.comp mPar (TM2Spec.snd nat3Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mJ := TM2Spec.comp (TM2Spec.comp (TM2Spec.snd scanEOParamsEnc scanEODynEnc)
    (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))) tm3_1
  let mJW := TM2Spec.comp (TM2Spec.pair mJ mW2) (tmNatMul M)
  let mOne := TM2Spec.const scanEOStateEnc natEnc 1
  let mX := TM2Spec.comp (TM2Spec.pair mJW mOne) tmNatSub
  let m := TM2Spec.pair mL (TM2Spec.pair mT mX)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanOddLTX_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc s.1.1.1).length ≤ W) (hT : (natEnc s.1.1.2.1).length ≤ W)
    (hn : (natEnc s.1.1.2.2).length ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2)
    (hX : (natEnc (s.2.1.1 * s.1.2.1 - 1)).length ≤ W) :
    (tmScanOddLTX M).timeOf s ≤ 150 * mulTimeBound M (10 * W + 60) + 12 * 10 ^ 6 * W ^ 2 ∧
    (tmScanOddLTX M).spaceOf s ≤ 6 * mulSpace M (10 * W + 60) + 10 ^ 4 * W ^ 2 := by
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hParL : (scanEOParamsEnc s.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; omega
  have hN1L : (nat3Enc s.1.1).length ≤ 6 * W := by rw [nat3Enc_length]; omega
  have hN2L : (nat2Enc s.1.2).length ≤ 4 * W := by rw [nat2Enc_length]; omega
  have hJUFL : (nat3Enc s.2.1).length ≤ 10 * W := by rw [nat3Enc_length]; omega
  have hDynL : (scanEODynEnc s.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; omega
  have hInL : (scanEOStateEnc s).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  have hJWL : (natEnc (s.2.1.1 * s.1.2.1)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hPar0 := fst_cost scanEOParamsEnc scanEODynEnc s (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hDyn0 := snd_cost scanEOParamsEnc scanEODynEnc s (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hN1 := comp_cost _ (TM2Spec.fst nat3Enc nat2Enc) s hPar0
    (fst_cost nat3Enc nat2Enc s.1 (l := 15 * W) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 145 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 6000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 1500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hN2 := comp_cost _ (TM2Spec.snd nat3Enc nat2Enc) s hPar0
    (snd_cost nat3Enc nat2Enc s.1 (l := 15 * W) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 145 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 6000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 1500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hL0 := comp_cost _ tm3_1 s hN1 (tm3_1_cost s.1.1 (W := 4 * W) (by omega))
    (l := 120 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 16000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hT0 := comp_cost _ tm3_2 s hN1 (tm3_2_cost s.1.1 (W := 4 * W) (by omega))
    (l := 120 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 16000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hW20 := comp_cost _ (TM2Spec.fst natEnc natEnc) s hN2
    (fst_cost natEnc natEnc s.1.2 (l := 4 * W) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 120 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 16000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJUF := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) s hDyn0
    (fst_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) s.2 (l := 50 * W + 4 * W ^ 2)
      (by rw [nat3Enc_length, pairBitEnc_length, nat2Enc_length]; omega))
    (l := 175 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJ0 := comp_cost _ tm3_1 s hJUF (tm3_1_cost s.2.1 (W := 7 * W) (by omega))
    (l := 125 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 30000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJWArg := pair_cost _ _ s hJ0 hW20 (l := 120 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hMul : (tmNatMul M).timeOf (s.2.1.1, s.1.2.1) ≤ 2 * M0 + 100 * W ∧
      (tmNatMul M).spaceOf (s.2.1.1, s.1.2.1) ≤ MS + 100 * W := by
    have ht := tmNatMul_timeOf_le M (s.2.1.1, s.1.2.1); dsimp only at ht
    have hs := tmNatMul_spaceOf_le M (s.2.1.1, s.1.2.1); dsimp only at hs
    have hM := le_mulTimeBound M (n := (natEnc s.2.1.1).length + (natEnc s.1.2.1).length) (k := 10 * W + 60) (by omega)
    have hMS := le_mulSpace M (n := (natEnc s.2.1.1).length + (natEnc s.1.2.1).length) (k := 10 * W + 60) (by omega)
    exact ⟨by dsimp only [M0]; omega, by dsimp only [MS]; omega⟩
  have hJW := comp_cost _ (tmNatMul M) s hJWArg hMul (l := 120 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc s).length + (pairBitEnc natEnc natEnc (s.2.1.1, s.1.2.1)).length +
          (natEnc (s.2.1.1 * s.1.2.1)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 5 * M0 + 25 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2 * MS + 4500 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
  have hOne := const_cost scanEOStateEnc natEnc 1 s (l := 115 * W + 4 * W ^ 2)
    (by rw [natEnc_length_one]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hSubArg := pair_cost _ _ s hJW hOne (l := 120 * W + 4 * W ^ 2)
    (by rw [natEnc_length_one]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 12 * M0 + 6 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3 * MS + 5500 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
  have hSub : tmNatSub.timeOf (s.2.1.1 * s.1.2.1, 1) ≤ 10 ^ 5 * W ∧
      tmNatSub.spaceOf (s.2.1.1 * s.1.2.1, 1) ≤ 2000 * W := by
    have ht := tmNatSub_timeOf_le (s.2.1.1 * s.1.2.1, 1); dsimp only at ht
    have hs := tmNatSub_spaceOf_le (s.2.1.1 * s.1.2.1, 1); dsimp only at hs
    rw [natEnc_length_one] at ht hs; exact ⟨by omega, by omega⟩
  have hX0 := comp_cost _ tmNatSub s hSubArg hSub (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc s).length + (pairBitEnc natEnc natEnc (s.2.1.1 * s.1.2.1, 1)).length +
          (natEnc (s.2.1.1 * s.1.2.1 - 1)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc, natEnc_length_one]; dsimp only; omega)
    (t := 30 * M0 + 2 * 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 4 * MS + 6500 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
  have hTX := pair_cost _ _ s hT0 hX0 (l := 120 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 70 * M0 + 5 * 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5 * MS + 8000 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
  dsimp only [tmScanOddLTX, TM2Spec.weaken]
  exact pair_cost _ _ s hL0 hTX (l := 125 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc s).length + (natEnc s.1.1.1).length +
          (pairBitEnc natEnc natEnc (s.1.1.2.1, s.2.1.1 * s.1.2.1 - 1)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 150 * M0 + 12 * 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 6 * MS + 10 ^ 4 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])

attribute [irreducible] tmScanOddLTX

private def scanOddFxTrueFn (s : ScanEOState) : ℕ :=
  logApprox s.1.1.1 s.1.1.2.1 (s.2.1.1 * s.1.2.1 - 1)

private noncomputable def tmScanOddFxTrue (M : MulSpec) :
    TM2Spec scanEOStateEnc natEnc scanOddFxTrueFn :=
  let m := TM2Spec.comp (tmScanOddLTX M) (tmLogApprox M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanOddFxTrue_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : s.1.1.1 + 1 ≤ W) (hT : (natEnc s.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc s.1.1.2.2).length ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2)
    (hX : (natEnc (s.2.1.1 * s.1.2.1 - 1)).length + 1 ≤ W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmScanOddFxTrue M).timeOf s ≤ 5 * 10 ^ 23 * U ∧
    (tmScanOddFxTrue M).spaceOf s ≤ 3 * 10 ^ 4 * MS + 3 * 10 ^ 10 * W ^ 2 := by
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc s.1.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hM0_U : M0 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hInL : (scanEOStateEnc s).length ≤ 110 * W + 3 * W ^ 2 := by
    rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]; omega
  have hFXOut : (natEnc (logApprox s.1.1.1 s.1.1.2.1 (s.2.1.1 * s.1.2.1 - 1))).length ≤ 3 * W :=
    natEnc_logApprox_le hW (by omega) (by omega)
  have hLTX := tmScanOddLTX_cost M s hW hLL (by omega) hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs (by omega)
  have hLog : (tmLogApprox M).timeOf (scanOddLTXFn s) ≤ 10 ^ 23 * U ∧
      (tmLogApprox M).spaceOf (scanOddLTXFn s) ≤ 10000 * MS + 10 ^ 10 * W ^ 2 := by
    set Wl := max s.1.1.1 (max (natEnc s.1.1.2.1).length (natEnc (s.2.1.1 * s.1.2.1 - 1)).length) + 1
    have hWl : Wl ≤ W := by dsimp only [Wl]; omega
    have ht0 := tmLogApprox_timeOf_le M (scanOddLTXFn s); dsimp only [scanOddLTXFn] at ht0
    have hs0 := tmLogApprox_spaceOf_le M (scanOddLTXFn s); dsimp only [scanOddLTXFn] at hs0
    have hWl2 : Wl ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWl 2
    have hMm : mulTimeBound M (10 * Wl + 60) ≤ M0 := mulTimeBound_mono M (by omega)
    have hMSm : mulSpace M (10 * Wl + 60) ≤ MS := mulSpace_mono M (by omega)
    have hUt : Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2) ≤ U :=
      Nat.mul_le_mul hWl2 (Nat.add_le_add hMm hWl2)
    have hs0' : (tmLogApprox M).spaceOf (scanOddLTXFn s) ≤ 10000 * mulSpace M (10 * Wl + 60) + 10 ^ 10 * Wl ^ 2 := hs0
    exact ⟨by calc (tmLogApprox M).timeOf (scanOddLTXFn s)
                ≤ 10 ^ 23 * Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2) := ht0
              _ = 10 ^ 23 * (Wl ^ 2 * (mulTimeBound M (10 * Wl + 60) + Wl ^ 2)) := by ring
              _ ≤ 10 ^ 23 * U := Nat.mul_le_mul_left _ hUt,
           by dsimp only [MS] at hMSm ⊢; linarith [hs0', hMSm, hWl2]⟩
  dsimp only [tmScanOddFxTrue, TM2Spec.weaken]
  exact comp_cost (tmScanOddLTX M) (tmLogApprox M) s hLTX hLog (l := 130 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc s).length + (nat3Enc (scanOddLTXFn s)).length +
          (natEnc (logApprox s.1.1.1 s.1.1.2.1 (s.2.1.1 * s.1.2.1 - 1))).length + 1 ≤ _
        rw [nat3Enc_length]; dsimp only [scanOddLTXFn]; omega)
    (t := 5 * 10 ^ 23 * U) (by dsimp only [M0] at hM0_U; nlinarith only [hM0_U, hW2_U, hW_W2, hW])
    (s := 3 * 10 ^ 4 * MS + 3 * 10 ^ 10 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])

attribute [irreducible] tmScanOddFxTrue

private def scanOddFxFn (s : ScanEOState) : ℕ :=
  if decide (s.2.1.2.1 = 0) then logApprox s.1.1.1 s.1.1.2.1 (s.2.1.1 * s.1.2.1 - 1) else s.2.1.2.2

private noncomputable def tmScanOddFx (M : MulSpec) :
    TM2Spec scanEOStateEnc natEnc scanOddFxFn :=
  let mJUF := TM2Spec.comp (TM2Spec.snd scanEOParamsEnc scanEODynEnc)
    (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mCond := TM2Spec.comp (TM2Spec.comp mJUF tm3_2) tmNatIsZeroLocal
  let mFalse := TM2Spec.comp mJUF tm3_3
  let m := TM2Spec.cond mCond (tmScanOddFxTrue M) mFalse
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanOddFx_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : s.1.1.1 + 1 ≤ W) (hT : (natEnc s.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc s.1.1.2.2).length ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2)
    (hX : (natEnc (s.2.1.1 * s.1.2.1 - 1)).length + 1 ≤ W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmScanOddFx M).timeOf s ≤ 2 * 10 ^ 24 * U ∧
    (tmScanOddFx M).spaceOf s ≤ 4 * 10 ^ 4 * MS + 4 * 10 ^ 10 * W ^ 2 := by
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc s.1.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hParL : (scanEOParamsEnc s.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; omega
  have hJUFL : (nat3Enc s.2.1).length ≤ 10 * W := by rw [nat3Enc_length]; omega
  have hDynL : (scanEODynEnc s.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; omega
  have hInL : (scanEOStateEnc s).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  have hFXOut : (natEnc (scanOddFxFn s)).length ≤ 4 * W := by
    dsimp only [scanOddFxFn]
    split_ifs
    · have := natEnc_logApprox_le (L := s.1.1.1) (T := s.1.1.2.1) (x := s.2.1.1 * s.1.2.1 - 1) hW (by omega) (by omega)
      omega
    · exact hFX
  have hDyn0 := snd_cost scanEOParamsEnc scanEODynEnc s (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hJUF := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) s hDyn0
    (fst_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) s.2 (l := 50 * W + 4 * W ^ 2)
      (by rw [nat3Enc_length, pairBitEnc_length, nat2Enc_length]; omega))
    (l := 175 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hU0 := comp_cost _ tm3_2 s hJUF (tm3_2_cost s.2.1 (W := 7 * W) (by omega))
    (l := 125 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 30000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hIz : tmNatIsZeroLocal.timeOf s.2.1.2.1 ≤ 1000 * W ∧ tmNatIsZeroLocal.spaceOf s.2.1.2.1 ≤ 200 * W := by
    have hc := tmNatIsZeroLocal_cost s.2.1.2.1; exact ⟨by omega, by omega⟩
  have hCond := comp_cost _ tmNatIsZeroLocal s hU0 hIz (l := 120 * W + 4 * W ^ 2)
    (by have hb : ∀ b : Bool, (boolBitEnc b).length = 1 := fun _ => rfl; rw [hb]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 70000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hFalse := comp_cost _ tm3_3 s hJUF (tm3_3_cost s.2.1 (W := 7 * W) (by omega))
    (l := 130 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 30000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hTrue : (tmScanOddFxTrue M).timeOf s ≤ 5 * 10 ^ 23 * U ∧
      (tmScanOddFxTrue M).spaceOf s ≤ 3 * 10 ^ 4 * MS + 3 * 10 ^ 10 * W ^ 2 :=
    tmScanOddFxTrue_cost M s hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs hX
  dsimp only [tmScanOddFx, TM2Spec.weaken]
  exact cond_cost_both _ (tmScanOddFxTrue M) _ s hCond hTrue hFalse (l := 125 * W + 4 * W ^ 2)
    (by have : (natEnc (if decide (s.2.1.2.1 = 0) = true then scanOddFxTrueFn s else s.2.1.2.2)).length ≤ 4 * W := hFXOut
        omega)
    (t := 2 * 10 ^ 24 * U)
    (by nlinarith only [hW2_U, hW_W2, hW]) (by nlinarith only [hW2_U, hW_W2, hW])
    (s := 4 * 10 ^ 4 * MS + 4 * 10 ^ 10 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])

attribute [irreducible] tmScanOddFx

private def scanOddPrepFn (s : ScanEOState) : ScanEOState :=
  (s.1, ((s.2.1.1, (s.2.1.2.1, scanOddFxFn s)), s.2.2))

private noncomputable def tmScanOddPrep (M : MulSpec) :
    TM2Spec scanEOStateEnc scanEOStateEnc scanOddPrepFn :=
  let mPar := TM2Spec.fst scanEOParamsEnc scanEODynEnc
  let mDyn := TM2Spec.snd scanEOParamsEnc scanEODynEnc
  let mJUF := TM2Spec.comp mDyn (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mAP := TM2Spec.comp mDyn (TM2Spec.snd nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mJ := TM2Spec.comp mJUF tm3_1
  let mU := TM2Spec.comp mJUF tm3_2
  let mNewJUF := TM2Spec.pair mJ (TM2Spec.pair mU (tmScanOddFx M))
  let m := TM2Spec.pair mPar (TM2Spec.pair mNewJUF mAP)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanOddPrep_cost (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : s.1.1.1 + 1 ≤ W) (hT : (natEnc s.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc s.1.1.2.2).length ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2)
    (hX : (natEnc (s.2.1.1 * s.1.2.1 - 1)).length + 1 ≤ W) :
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmScanOddPrep M).timeOf s ≤ 5 * 10 ^ 25 * U ∧
    (tmScanOddPrep M).spaceOf s ≤ 6 * 10 ^ 4 * MS + 6 * 10 ^ 10 * W ^ 2 := by
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc s.1.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hParL : (scanEOParamsEnc s.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; omega
  have hJUFL : (nat3Enc s.2.1).length ≤ 10 * W := by rw [nat3Enc_length]; omega
  have hAPL : (pairBitEnc nat2Enc (listBitEnc natEnc) s.2.2).length ≤ 30 * W + 3 * W ^ 2 := by
    rw [pairBitEnc_length, nat2Enc_length]; omega
  have hDynL : (scanEODynEnc s.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; omega
  have hInL : (scanEOStateEnc s).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  set fx' := scanOddFxFn s
  have hFX' : (natEnc fx').length ≤ 4 * W := by
    dsimp only [fx', scanOddFxFn]
    split_ifs
    · have := natEnc_logApprox_le (L := s.1.1.1) (T := s.1.1.2.1) (x := s.2.1.1 * s.1.2.1 - 1) hW (by omega) (by omega)
      omega
    · exact hFX
  have hJUF'L : (nat3Enc (s.2.1.1, (s.2.1.2.1, fx'))).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only; omega
  have hDyn'L : (scanEODynEnc ((s.2.1.1, (s.2.1.2.1, fx')), s.2.2)).length ≤ 55 * W + 3 * W ^ 2 := by
    rw [scanEODynEnc, pairBitEnc_length]; dsimp only; omega
  dsimp only [fx'] at hFX' hJUF'L hDyn'L
  have hPar0 := fst_cost scanEOParamsEnc scanEODynEnc s (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hDyn0 := snd_cost scanEOParamsEnc scanEODynEnc s (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hJUF := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) s hDyn0
    (fst_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) s.2 (l := 50 * W + 4 * W ^ 2)
      (by rw [nat3Enc_length, pairBitEnc_length, nat2Enc_length]; omega))
    (l := 175 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAP0 := comp_cost _ (TM2Spec.snd nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) s hDyn0
    (snd_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) s.2 (l := 50 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 195 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJ0 := comp_cost _ tm3_1 s hJUF (tm3_1_cost s.2.1 (W := 7 * W) (by omega))
    (l := 125 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 30000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hU0 := comp_cost _ tm3_2 s hJUF (tm3_2_cost s.2.1 (W := 7 * W) (by omega))
    (l := 125 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 30000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hFx : (tmScanOddFx M).timeOf s ≤ 2 * 10 ^ 24 * U ∧
      (tmScanOddFx M).spaceOf s ≤ 4 * 10 ^ 4 * MS + 4 * 10 ^ 10 * W ^ 2 :=
    tmScanOddFx_cost M s hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs hX
  have hUFx := pair_cost _ _ s hU0 hFx (l := 125 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 5 * 10 ^ 24 * U) (by nlinarith only [hW2_U, hW_W2, hW])
    (s := 45 * 10 ^ 3 * MS + 45 * 10 ^ 9 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
  have hNewJUF := pair_cost _ _ s hJ0 hUFx (l := 130 * W + 4 * W ^ 2)
    (by change (scanEOStateEnc s).length + (natEnc s.2.1.1).length + (pairBitEnc natEnc natEnc (s.2.1.2.1, scanOddFxFn s)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 11 * 10 ^ 24 * U) (by nlinarith only [hW2_U, hW_W2, hW])
    (s := 5 * 10 ^ 4 * MS + 5 * 10 ^ 10 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
  have hNewDyn := pair_cost _ _ s hNewJUF hAP0 (l := 160 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 23 * 10 ^ 24 * U) (by nlinarith only [hW2_U, hW_W2, hW])
    (s := 55 * 10 ^ 3 * MS + 55 * 10 ^ 9 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
  dsimp only [tmScanOddPrep, TM2Spec.weaken]
  exact pair_cost _ _ s hPar0 hNewDyn (l := 195 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 5 * 10 ^ 25 * U) (by nlinarith only [hW2_U, hW_W2, hW])
    (s := 6 * 10 ^ 4 * MS + 6 * 10 ^ 10 * W ^ 2)
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])
    (by dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW])

attribute [irreducible] tmScanOddPrep

private def scanOddCondFn (p : ScanEOState × (ℕ × ℕ)) : Bool :=
  decide (p.1.2.1.2.1 + 1 ≤ p.1.1.2.2 + p.1.1.2.2)

private noncomputable def tmScanOddCond :
    TM2Spec (pairBitEnc scanEOStateEnc nat2Enc) boolBitEnc scanOddCondFn :=
  let mSt := TM2Spec.fst scanEOStateEnc nat2Enc
  let mΔ := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mSt (TM2Spec.fst scanEOParamsEnc scanEODynEnc))
    (TM2Spec.snd nat3Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mU := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mSt (TM2Spec.snd scanEOParamsEnc scanEODynEnc))
    (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))) tm3_2
  let mOne := TM2Spec.const (pairBitEnc scanEOStateEnc nat2Enc) natEnc 1
  let mU1 := TM2Spec.comp (TM2Spec.pair mU mOne) tmNatAdd
  let m2Δ := TM2Spec.comp (TM2Spec.pair mΔ mΔ) tmNatAdd
  let m := TM2Spec.comp (TM2Spec.pair mU1 m2Δ) tmNatLe
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanOddCond_cost (p : ScanEOState × (ℕ × ℕ)) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc p.1.1.1.1).length ≤ W) (hT : (natEnc p.1.1.1.2.1).length ≤ W)
    (hn : (natEnc p.1.1.1.2.2).length ≤ W) (hW2 : (natEnc p.1.1.2.1).length ≤ W)
    (hΔ : (natEnc p.1.1.2.2).length ≤ W)
    (hJ : (natEnc p.1.2.1.1).length ≤ W) (hU : (natEnc p.1.2.1.2.1).length ≤ W)
    (hFX : (natEnc p.1.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc p.1.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc p.1.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc p.1.2.2.2).length ≤ 3 * W ^ 2)
    (hA1 : (natEnc p.2.1).length ≤ 4 * W) (hA2 : (natEnc p.2.2).length ≤ 4 * W) :
    tmScanOddCond.timeOf p ≤ 10 ^ 7 * W ^ 2 ∧
    tmScanOddCond.spaceOf p ≤ 2 * 10 ^ 4 * W ^ 2 := by
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hParL : (scanEOParamsEnc p.1.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; omega
  have hN2L : (nat2Enc p.1.1.2).length ≤ 4 * W := by rw [nat2Enc_length]; omega
  have hJUFL : (nat3Enc p.1.2.1).length ≤ 10 * W := by rw [nat3Enc_length]; omega
  have hDynL : (scanEODynEnc p.1.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; omega
  have hStL : (scanEOStateEnc p.1).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  have hAcc'L : (nat2Enc p.2).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hInL : (pairBitEnc scanEOStateEnc nat2Enc p).length ≤ 240 * W + 6 * W ^ 2 := by
    rw [pairBitEnc_length]; omega
  have hU1L : (natEnc (p.1.2.1.2.1 + 1)).length ≤ 2 * W := by
    have := natEnc_length_add_le p.1.2.1.2.1 1; rw [natEnc_length_one] at this; omega
  have h2ΔL : (natEnc (p.1.1.2.2 + p.1.1.2.2)).length ≤ 2 * W := by
    have := natEnc_length_add_le p.1.1.2.2 p.1.1.2.2; omega
  have hSt0 := fst_cost scanEOStateEnc nat2Enc p (l := 125 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hPar0 := comp_cost _ (TM2Spec.fst scanEOParamsEnc scanEODynEnc) p hSt0
    (fst_cost scanEOParamsEnc scanEODynEnc p.1 (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 380 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hN2 := comp_cost _ (TM2Spec.snd nat3Enc nat2Enc) p hPar0
    (snd_cost nat3Enc nat2Enc p.1.1 (l := 15 * W) (by rw [nat3Enc_length, nat2Enc_length]; omega))
    (l := 275 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 35000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hΔ0 := comp_cost _ (TM2Spec.snd natEnc natEnc) p hN2
    (snd_cost natEnc natEnc p.1.1.2 (l := 4 * W) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 250 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 80000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 4500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hDyn0 := comp_cost _ (TM2Spec.snd scanEOParamsEnc scanEODynEnc) p hSt0
    (snd_cost scanEOParamsEnc scanEODynEnc p.1 (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 410 * W + 12 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJUF := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) p hDyn0
    (fst_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) p.1.2 (l := 50 * W + 4 * W ^ 2)
      (by rw [nat3Enc_length, pairBitEnc_length, nat2Enc_length]; omega))
    (l := 310 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 35000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 4000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hU0 := comp_cost _ tm3_2 p hJUF (tm3_2_cost p.1.2.1 (W := 7 * W) (by omega))
    (l := 260 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 80000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hOne := const_cost (pairBitEnc scanEOStateEnc nat2Enc) natEnc 1 p
    (l := 245 * W + 7 * W ^ 2) (by rw [natEnc_length_one]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hU1Arg := pair_cost _ _ p hU0 hOne (l := 250 * W + 7 * W ^ 2)
    (by rw [natEnc_length_one]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 180000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 6500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAddU : tmNatAdd.timeOf (p.1.2.1.2.1, 1) ≤ 10 ^ 5 * W ∧ tmNatAdd.spaceOf (p.1.2.1.2.1, 1) ≤ 2000 * W := by
    have ht := tmNatAdd_timeOf_le (p.1.2.1.2.1, 1); have hs := tmNatAdd_spaceOf_le (p.1.2.1.2.1, 1); dsimp only at ht hs
    rw [natEnc_length_one] at ht hs; exact ⟨by omega, by omega⟩
  have hU1 := comp_cost _ tmNatAdd p hU1Arg hAddU (l := 250 * W + 7 * W ^ 2)
    (by change (pairBitEnc scanEOStateEnc nat2Enc p).length + (pairBitEnc natEnc natEnc (p.1.2.1.2.1, 1)).length +
          (natEnc (p.1.2.1.2.1 + 1)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc, natEnc_length_one]; dsimp only; omega)
    (t := 6 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 8000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have h2ΔArg := pair_cost _ _ p hΔ0 hΔ0 (l := 250 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 35 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 6500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAddΔ : tmNatAdd.timeOf (p.1.1.2.2, p.1.1.2.2) ≤ 10 ^ 5 * W ∧
      tmNatAdd.spaceOf (p.1.1.2.2, p.1.1.2.2) ≤ 2000 * W := by
    have ht := tmNatAdd_timeOf_le (p.1.1.2.2, p.1.1.2.2); have hs := tmNatAdd_spaceOf_le (p.1.1.2.2, p.1.1.2.2)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  have h2Δ := comp_cost _ tmNatAdd p h2ΔArg hAddΔ (l := 250 * W + 7 * W ^ 2)
    (by change (pairBitEnc scanEOStateEnc nat2Enc p).length + (pairBitEnc natEnc natEnc (p.1.1.2.2, p.1.1.2.2)).length +
          (natEnc (p.1.1.2.2 + p.1.1.2.2)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 95 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 8000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hLeArg := pair_cost _ _ p hU1 h2Δ (l := 250 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 32 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hLe : tmNatLe.timeOf (p.1.2.1.2.1 + 1, p.1.1.2.2 + p.1.1.2.2) ≤ 2 * 10 ^ 5 * W ∧
      tmNatLe.spaceOf (p.1.2.1.2.1 + 1, p.1.1.2.2 + p.1.1.2.2) ≤ 4000 * W := by
    have ht := tmNatLe_timeOf_le (p.1.2.1.2.1 + 1, p.1.1.2.2 + p.1.1.2.2)
    have hs := tmNatLe_spaceOf_le (p.1.2.1.2.1 + 1, p.1.1.2.2 + p.1.1.2.2)
    dsimp only at ht hs; exact ⟨by omega, by omega⟩
  dsimp only [tmScanOddCond, TM2Spec.weaken]
  exact comp_cost _ tmNatLe p hLeArg hLe (l := 255 * W + 7 * W ^ 2)
    (by change (pairBitEnc scanEOStateEnc nat2Enc p).length +
          (pairBitEnc natEnc natEnc (p.1.2.1.2.1 + 1, p.1.1.2.2 + p.1.1.2.2)).length +
          (boolBitEnc (decide (p.1.2.1.2.1 + 1 ≤ p.1.1.2.2 + p.1.1.2.2))).length + 1 ≤ _
        have hb : ∀ b : Bool, (boolBitEnc b).length = 1 := fun _ => rfl
        rw [pairBitEnc_length natEnc natEnc, hb]; dsimp only; omega)
    (t := 10 ^ 7 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])

attribute [irreducible] tmScanOddCond

private def scanOddNextUFn (p : ScanEOState × (ℕ × ℕ)) : List (ℕ × ℕ) × ScanEOState :=
  ([], (p.1.1, ((p.1.2.1.1, (p.1.2.1.2.1 + 1, p.1.2.1.2.2)), (p.2, []))))

private noncomputable def tmScanOddNextU :
    TM2Spec (pairBitEnc scanEOStateEnc nat2Enc) (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc)
      scanOddNextUFn :=
  let mSt := TM2Spec.fst scanEOStateEnc nat2Enc
  let mPar := TM2Spec.comp mSt (TM2Spec.fst scanEOParamsEnc scanEODynEnc)
  let mJUF := TM2Spec.comp (TM2Spec.comp mSt (TM2Spec.snd scanEOParamsEnc scanEODynEnc))
    (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))
  let mJ := TM2Spec.comp mJUF tm3_1
  let mU := TM2Spec.comp mJUF tm3_2
  let mFX := TM2Spec.comp mJUF tm3_3
  let mOne := TM2Spec.const (pairBitEnc scanEOStateEnc nat2Enc) natEnc 1
  let mU1 := TM2Spec.comp (TM2Spec.pair mU mOne) tmNatAdd
  let mAcc' := TM2Spec.snd scanEOStateEnc nat2Enc
  let mNilP := TM2Spec.const (pairBitEnc scanEOStateEnc nat2Enc) (listBitEnc natEnc) []
  let mNewSt := TM2Spec.pair mPar (TM2Spec.pair (TM2Spec.pair mJ (TM2Spec.pair mU1 mFX)) (TM2Spec.pair mAcc' mNilP))
  let mNilO := TM2Spec.const (pairBitEnc scanEOStateEnc nat2Enc) (listBitEnc nat2Enc) []
  let m := TM2Spec.pair mNilO mNewSt
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanOddNextU_cost (p : ScanEOState × (ℕ × ℕ)) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc p.1.1.1.1).length ≤ W) (hT : (natEnc p.1.1.1.2.1).length ≤ W)
    (hn : (natEnc p.1.1.1.2.2).length ≤ W) (hW2 : (natEnc p.1.1.2.1).length ≤ W)
    (hΔ : (natEnc p.1.1.2.2).length ≤ W)
    (hJ : (natEnc p.1.2.1.1).length ≤ W) (hU : (natEnc p.1.2.1.2.1).length ≤ W)
    (hFX : (natEnc p.1.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc p.1.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc p.1.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc p.1.2.2.2).length ≤ 3 * W ^ 2)
    (hA1 : (natEnc p.2.1).length ≤ 4 * W) (hA2 : (natEnc p.2.2).length ≤ 4 * W) :
    tmScanOddNextU.timeOf p ≤ 3 * 10 ^ 7 * W ^ 2 ∧
    tmScanOddNextU.spaceOf p ≤ 3 * 10 ^ 4 * W ^ 2 := by
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hParL : (scanEOParamsEnc p.1.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; omega
  have hJUFL : (nat3Enc p.1.2.1).length ≤ 10 * W := by rw [nat3Enc_length]; omega
  have hDynL : (scanEODynEnc p.1.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; omega
  have hStL : (scanEOStateEnc p.1).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  have hAcc'L : (nat2Enc p.2).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hInL : (pairBitEnc scanEOStateEnc nat2Enc p).length ≤ 240 * W + 6 * W ^ 2 := by
    rw [pairBitEnc_length]; omega
  have hU1L : (natEnc (p.1.2.1.2.1 + 1)).length ≤ 2 * W := by
    have := natEnc_length_add_le p.1.2.1.2.1 1; rw [natEnc_length_one] at this; omega
  have hNilPL : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
  have hNilOL : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
  have hNewJUFL : (nat3Enc (p.1.2.1.1, (p.1.2.1.2.1 + 1, p.1.2.1.2.2))).length ≤ 12 * W := by
    rw [nat3Enc_length]; dsimp only; omega
  have hNewAPL : (pairBitEnc nat2Enc (listBitEnc natEnc) (p.2, [])).length ≤ 28 * W := by
    rw [pairBitEnc_length, hNilPL]; dsimp only; omega
  have hNewDynL : (scanEODynEnc ((p.1.2.1.1, (p.1.2.1.2.1 + 1, p.1.2.1.2.2)), (p.2, []))).length ≤ 55 * W := by
    rw [scanEODynEnc, pairBitEnc_length]; dsimp only; omega
  have hNewStL : (scanEOStateEnc (p.1.1, ((p.1.2.1.1, (p.1.2.1.2.1 + 1, p.1.2.1.2.2)), (p.2, [])))).length ≤ 110 * W := by
    rw [scanEOStateEnc, pairBitEnc_length]; dsimp only; omega
  have hSt0 := fst_cost scanEOStateEnc nat2Enc p (l := 125 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hAcc'0 := snd_cost scanEOStateEnc nat2Enc p (l := 125 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hPar0 := comp_cost _ (TM2Spec.fst scanEOParamsEnc scanEODynEnc) p hSt0
    (fst_cost scanEOParamsEnc scanEODynEnc p.1 (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 380 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hDyn0 := comp_cost _ (TM2Spec.snd scanEOParamsEnc scanEODynEnc) p hSt0
    (snd_cost scanEOParamsEnc scanEODynEnc p.1 (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 410 * W + 12 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJUF := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) p hDyn0
    (fst_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) p.1.2 (l := 50 * W + 4 * W ^ 2)
      (by rw [nat3Enc_length, pairBitEnc_length, nat2Enc_length]; omega))
    (l := 310 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 35000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 4000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJ0 := comp_cost _ tm3_1 p hJUF (tm3_1_cost p.1.2.1 (W := 7 * W) (by omega))
    (l := 260 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 80000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hU0 := comp_cost _ tm3_2 p hJUF (tm3_2_cost p.1.2.1 (W := 7 * W) (by omega))
    (l := 260 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 80000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hFX0 := comp_cost _ tm3_3 p hJUF (tm3_3_cost p.1.2.1 (W := 7 * W) (by omega))
    (l := 265 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 80000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hOne := const_cost (pairBitEnc scanEOStateEnc nat2Enc) natEnc 1 p
    (l := 245 * W + 7 * W ^ 2) (by rw [natEnc_length_one]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hU1Arg := pair_cost _ _ p hU0 hOne (l := 250 * W + 7 * W ^ 2)
    (by rw [natEnc_length_one]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 180000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 6500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAddU : tmNatAdd.timeOf (p.1.2.1.2.1, 1) ≤ 10 ^ 5 * W ∧ tmNatAdd.spaceOf (p.1.2.1.2.1, 1) ≤ 2000 * W := by
    have ht := tmNatAdd_timeOf_le (p.1.2.1.2.1, 1); have hs := tmNatAdd_spaceOf_le (p.1.2.1.2.1, 1); dsimp only at ht hs
    rw [natEnc_length_one] at ht hs; exact ⟨by omega, by omega⟩
  have hU1 := comp_cost _ tmNatAdd p hU1Arg hAddU (l := 250 * W + 7 * W ^ 2)
    (by change (pairBitEnc scanEOStateEnc nat2Enc p).length + (pairBitEnc natEnc natEnc (p.1.2.1.2.1, 1)).length +
          (natEnc (p.1.2.1.2.1 + 1)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc, natEnc_length_one]; dsimp only; omega)
    (t := 6 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 8000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hU1FX := pair_cost _ _ p hU1 hFX0 (l := 255 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 15 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hNewJUF := pair_cost _ _ p hJ0 hU1FX (l := 260 * W + 7 * W ^ 2)
    (by change (pairBitEnc scanEOStateEnc nat2Enc p).length + (natEnc p.1.2.1.1).length +
          (pairBitEnc natEnc natEnc (p.1.2.1.2.1 + 1, p.1.2.1.2.2)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega)
    (t := 33 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hNilP := const_cost (pairBitEnc scanEOStateEnc nat2Enc) (listBitEnc natEnc) [] p
    (l := 245 * W + 7 * W ^ 2) (by rw [hNilPL]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hNewAP := pair_cost _ _ p hAcc'0 hNilP (l := 260 * W + 7 * W ^ 2)
    (by rw [hNilPL]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 2 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 4000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hNewDyn := pair_cost _ _ p hNewJUF hNewAP (l := 290 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 68 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 15000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hNewSt := pair_cost _ _ p hPar0 hNewDyn (l := 330 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 14 * 10 ^ 6 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 18000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hNilO := const_cost (pairBitEnc scanEOStateEnc nat2Enc) (listBitEnc nat2Enc) [] p
    (l := 245 * W + 7 * W ^ 2) (by rw [hNilOL]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  dsimp only [tmScanOddNextU, TM2Spec.weaken]
  exact pair_cost _ _ p hNilO hNewSt (l := 360 * W + 7 * W ^ 2)
    (by rw [hNilOL]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 3 * 10 ^ 7 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])

attribute [irreducible] tmScanOddNextU

private def scanOddNextJFn (p : ScanEOState × (ℕ × ℕ)) : List (ℕ × ℕ) × ScanEOState :=
  ([p.2], (p.1.1, ((p.1.2.1.1 + 1, (0, 0)), ((0, 0), []))))

private noncomputable def tmScanOddNextJ :
    TM2Spec (pairBitEnc scanEOStateEnc nat2Enc) (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc)
      scanOddNextJFn :=
  let mSt := TM2Spec.fst scanEOStateEnc nat2Enc
  let mPar := TM2Spec.comp mSt (TM2Spec.fst scanEOParamsEnc scanEODynEnc)
  let mJ := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mSt (TM2Spec.snd scanEOParamsEnc scanEODynEnc))
    (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)))) tm3_1
  let mOne := TM2Spec.const (pairBitEnc scanEOStateEnc nat2Enc) natEnc 1
  let mJ1 := TM2Spec.comp (TM2Spec.pair mJ mOne) tmNatAdd
  let mZ2 := TM2Spec.const (pairBitEnc scanEOStateEnc nat2Enc) nat2Enc (0, 0)
  let mZAP := TM2Spec.const (pairBitEnc scanEOStateEnc nat2Enc) (pairBitEnc nat2Enc (listBitEnc natEnc)) ((0, 0), [])
  let mNewSt := TM2Spec.pair mPar (TM2Spec.pair (TM2Spec.pair mJ1 mZ2) mZAP)
  let mOut := TM2Spec.comp (TM2Spec.snd scanEOStateEnc nat2Enc) (tmSingleton nat2Enc)
  let m := TM2Spec.pair mOut mNewSt
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanOddNextJ_cost (p : ScanEOState × (ℕ × ℕ)) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc p.1.1.1.1).length ≤ W) (hT : (natEnc p.1.1.1.2.1).length ≤ W)
    (hn : (natEnc p.1.1.1.2.2).length ≤ W) (hW2 : (natEnc p.1.1.2.1).length ≤ W)
    (hΔ : (natEnc p.1.1.2.2).length ≤ W)
    (hJ : (natEnc p.1.2.1.1).length ≤ W) (hU : (natEnc p.1.2.1.2.1).length ≤ W)
    (hFX : (natEnc p.1.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc p.1.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc p.1.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc p.1.2.2.2).length ≤ 3 * W ^ 2)
    (hA1 : (natEnc p.2.1).length ≤ 4 * W) (hA2 : (natEnc p.2.2).length ≤ 4 * W) :
    tmScanOddNextJ.timeOf p ≤ 3 * 10 ^ 7 * W ^ 2 ∧
    tmScanOddNextJ.spaceOf p ≤ 3 * 10 ^ 4 * W ^ 2 := by
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hParL : (scanEOParamsEnc p.1.1).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; omega
  have hJUFL : (nat3Enc p.1.2.1).length ≤ 10 * W := by rw [nat3Enc_length]; omega
  have hDynL : (scanEODynEnc p.1.2).length ≤ 50 * W + 3 * W ^ 2 := by rw [scanEODynEnc_length]; omega
  have hStL : (scanEOStateEnc p.1).length ≤ 110 * W + 3 * W ^ 2 := by rw [scanEOStateEnc, pairBitEnc_length]; omega
  have hAcc'L : (nat2Enc p.2).length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hInL : (pairBitEnc scanEOStateEnc nat2Enc p).length ≤ 240 * W + 6 * W ^ 2 := by
    rw [pairBitEnc_length]; omega
  have hJ1L : (natEnc (p.1.2.1.1 + 1)).length ≤ 2 * W := by
    have := natEnc_length_add_le p.1.2.1.1 1; rw [natEnc_length_one] at this; omega
  have hZ2L : (nat2Enc (0, 0)).length = 2 := by rw [nat2Enc_length, natEnc_length_zero]
  have hNilPL : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
  have hZAPL : (pairBitEnc nat2Enc (listBitEnc natEnc) ((0, 0), [])).length = 6 := by
    rw [pairBitEnc_length, hZ2L, hNilPL]
  have hNewJUFL : (nat3Enc (p.1.2.1.1 + 1, (0, 0))).length ≤ 6 * W := by
    rw [nat3Enc_length, natEnc_length_zero]; dsimp only; omega
  have hNewDynL : (scanEODynEnc ((p.1.2.1.1 + 1, (0, 0)), ((0, 0), []))).length ≤ 20 * W := by
    rw [scanEODynEnc, pairBitEnc_length, hZAPL]; dsimp only; omega
  have hNewStL : (scanEOStateEnc (p.1.1, ((p.1.2.1.1 + 1, (0, 0)), ((0, 0), [])))).length ≤ 75 * W := by
    rw [scanEOStateEnc, pairBitEnc_length]; dsimp only; omega
  have hOutL : (listBitEnc nat2Enc [p.2]).length ≤ 30 * W := by
    rw [listBitEnc_cons_length]; change 2 * (nat2Enc p.2).length + 2 + 0 ≤ 30 * W; omega
  have hSt0 := fst_cost scanEOStateEnc nat2Enc p (l := 125 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hAcc'0 := snd_cost scanEOStateEnc nat2Enc p (l := 125 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hPar0 := comp_cost _ (TM2Spec.fst scanEOParamsEnc scanEODynEnc) p hSt0
    (fst_cost scanEOParamsEnc scanEODynEnc p.1 (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 380 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hDyn0 := comp_cost _ (TM2Spec.snd scanEOParamsEnc scanEODynEnc) p hSt0
    (snd_cost scanEOParamsEnc scanEODynEnc p.1 (l := 80 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 410 * W + 12 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJUF := comp_cost _ (TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))) p hDyn0
    (fst_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) p.1.2 (l := 50 * W + 4 * W ^ 2)
      (by rw [nat3Enc_length, pairBitEnc_length, nat2Enc_length]; omega))
    (l := 310 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 35000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 4000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hJ0 := comp_cost _ tm3_1 p hJUF (tm3_1_cost p.1.2.1 (W := 7 * W) (by omega))
    (l := 260 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 80000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hOne := const_cost (pairBitEnc scanEOStateEnc nat2Enc) natEnc 1 p
    (l := 245 * W + 7 * W ^ 2) (by rw [natEnc_length_one]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hJ1Arg := pair_cost _ _ p hJ0 hOne (l := 250 * W + 7 * W ^ 2)
    (by rw [natEnc_length_one]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 180000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 6500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hAddJ : tmNatAdd.timeOf (p.1.2.1.1, 1) ≤ 10 ^ 5 * W ∧ tmNatAdd.spaceOf (p.1.2.1.1, 1) ≤ 2000 * W := by
    have ht := tmNatAdd_timeOf_le (p.1.2.1.1, 1); have hs := tmNatAdd_spaceOf_le (p.1.2.1.1, 1); dsimp only at ht hs
    rw [natEnc_length_one] at ht hs; exact ⟨by omega, by omega⟩
  have hJ1 := comp_cost _ tmNatAdd p hJ1Arg hAddJ (l := 250 * W + 7 * W ^ 2)
    (by change (pairBitEnc scanEOStateEnc nat2Enc p).length + (pairBitEnc natEnc natEnc (p.1.2.1.1, 1)).length +
          (natEnc (p.1.2.1.1 + 1)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc, natEnc_length_one]; dsimp only; omega)
    (t := 6 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 8000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hZ2 := const_cost (pairBitEnc scanEOStateEnc nat2Enc) nat2Enc (0, 0) p
    (l := 245 * W + 7 * W ^ 2) (by rw [hZ2L]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hNewJUF := pair_cost _ _ p hJ1 hZ2 (l := 255 * W + 7 * W ^ 2) (by rw [hZ2L]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 13 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hZAP := const_cost (pairBitEnc scanEOStateEnc nat2Enc) (pairBitEnc nat2Enc (listBitEnc natEnc)) ((0, 0), []) p
    (l := 245 * W + 7 * W ^ 2) (by rw [hZAPL]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hNewDyn := pair_cost _ _ p hNewJUF hZAP (l := 260 * W + 7 * W ^ 2) (by rw [hZAPL]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 27 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 12000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hNewSt := pair_cost _ _ p hPar0 hNewDyn (l := 300 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 56 * 10 ^ 5 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 15000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hSing : (tmSingleton nat2Enc).timeOf p.2 ≤ 2000 * W ∧ (tmSingleton nat2Enc).spaceOf p.2 ≤ 1000 * W := by
    have hc := tmSingleton_cost nat2Enc p.2; exact ⟨by omega, by omega⟩
  have hOut := comp_cost _ (tmSingleton nat2Enc) p hAcc'0 hSing (l := 290 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 2 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 4000 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  dsimp only [tmScanOddNextJ, TM2Spec.weaken]
  exact pair_cost _ _ p hOut hNewSt (l := 360 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 3 * 10 ^ 7 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])

attribute [irreducible] tmScanOddNextJ

private def scanOddDispatchFn (p : ScanEOState × (ℕ × ℕ)) : List (ℕ × ℕ) × ScanEOState :=
  if scanOddCondFn p = true then scanOddNextUFn p else scanOddNextJFn p

private noncomputable def tmScanOddDispatch :
    TM2Spec (pairBitEnc scanEOStateEnc nat2Enc) (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc)
      scanOddDispatchFn :=
  let m := TM2Spec.cond tmScanOddCond tmScanOddNextU tmScanOddNextJ
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanOddDispatch_cost (p : ScanEOState × (ℕ × ℕ)) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc p.1.1.1.1).length ≤ W) (hT : (natEnc p.1.1.1.2.1).length ≤ W)
    (hn : (natEnc p.1.1.1.2.2).length ≤ W) (hW2 : (natEnc p.1.1.2.1).length ≤ W)
    (hΔ : (natEnc p.1.1.2.2).length ≤ W)
    (hJ : (natEnc p.1.2.1.1).length ≤ W) (hU : (natEnc p.1.2.1.2.1).length ≤ W)
    (hFX : (natEnc p.1.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc p.1.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc p.1.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc p.1.2.2.2).length ≤ 3 * W ^ 2)
    (hA1 : (natEnc p.2.1).length ≤ 4 * W) (hA2 : (natEnc p.2.2).length ≤ 4 * W) :
    tmScanOddDispatch.timeOf p ≤ 10 ^ 8 * W ^ 2 ∧
    tmScanOddDispatch.spaceOf p ≤ 5 * 10 ^ 4 * W ^ 2 := by
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hInL : (pairBitEnc scanEOStateEnc nat2Enc p).length ≤ 240 * W + 6 * W ^ 2 := by
    rw [pairBitEnc_length, scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length,
        scanEODynEnc_length, nat2Enc_length]; omega
  have hOutL : (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc (scanOddDispatchFn p)).length ≤ 200 * W := by
    dsimp only [scanOddDispatchFn]
    split_ifs
    · dsimp only [scanOddNextUFn]
      rw [pairBitEnc_length, scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]
      have h0 : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
      have h1 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
      have hU1 : (natEnc (p.1.2.1.2.1 + 1)).length ≤ 2 * W := by
        have := natEnc_length_add_le p.1.2.1.2.1 1; rw [natEnc_length_one] at this; omega
      dsimp only; rw [h0, h1]; omega
    · dsimp only [scanOddNextJFn]
      rw [pairBitEnc_length, scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length,
          listBitEnc_cons_length]
      have h0 : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
      have h1 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
      have hJ1 : (natEnc (p.1.2.1.1 + 1)).length ≤ 2 * W := by
        have := natEnc_length_add_le p.1.2.1.1 1; rw [natEnc_length_one] at this; omega
      have hA : (nat2Enc p.2).length ≤ 13 * W := by rw [nat2Enc_length]; omega
      dsimp only; rw [h0, h1, natEnc_length_zero]; omega
  have hC := tmScanOddCond_cost p hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs hA1 hA2
  have hU' := tmScanOddNextU_cost p hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs hA1 hA2
  have hJ' := tmScanOddNextJ_cost p hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs hA1 hA2
  dsimp only [tmScanOddDispatch, TM2Spec.weaken]
  exact cond_cost_both tmScanOddCond tmScanOddNextU tmScanOddNextJ p hC hU' hJ'
    (l := 450 * W + 7 * W ^ 2)
    (by have : (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc
          (if scanOddCondFn p = true then scanOddNextUFn p else scanOddNextJFn p)).length ≤ 200 * W := hOutL
        omega)
    (t := 10 ^ 8 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
    (s := 5 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
    (by nlinarith only [hW_W2, hW])

attribute [irreducible] tmScanOddDispatch

private def scanOddBodyFn (s : ScanEOState) : List (ℕ × ℕ) × ScanEOState :=
  scanOddDispatchFn (s, evalAtMFn s)

private noncomputable def tmScanOddBody (M : MulSpec) :
    TM2Spec scanEOStateEnc (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc) scanOddBodyFn :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.id scanEOStateEnc) (tmEvalAtM M)) tmScanOddDispatch
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanOddBody_cost_valid (M : MulSpec) (s : ScanEOState) {W : ℕ} (hW : 4 ≤ W)
    (hL : s.1.1.1 + 1 ≤ W) (hT : (natEnc s.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc s.1.1.2.2).length + 1 ≤ W) (hW2 : (natEnc s.1.2.1).length ≤ W)
    (hΔ : (natEnc s.1.2.2).length ≤ W)
    (hJ : (natEnc s.2.1.1).length ≤ W) (hU : (natEnc s.2.1.2.1).length ≤ W)
    (hFX : (natEnc s.2.1.2.2).length ≤ 4 * W)
    (hValid : validM s.1.1.2.2 s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1 = true)
    (hmL : (natEnc (mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1)).length + 1 ≤ W)
    (hPsLen : s.2.2.2.length ≤ W) (hPsNd : s.2.2.2.Nodup)
    (hPsPr : ∀ p ∈ s.2.2.2, p.Prime ∧ p ∣ mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1)
    (hAccBd : s.2.2.1.1 + s.2.2.1.2 + 2 ^ s.2.2.2.length ≤ (2 * s.1.1.2.2 + 2) ^ 2) :
    let m := mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmScanOddBody M).timeOf s ≤ 5 * 10 ^ 30 * (m.divisors.card + 1) * U ∧
    (tmScanOddBody M).spaceOf s ≤ 3 * 10 ^ 5 * MS + 3 * 10 ^ 11 * W ^ 2 + 3 * 10 ^ 4 * (m.divisors.card + 1) * W := by
  have hm1 : 1 ≤ mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1 := (mOfJU_pos_and_le hValid).1
  set m := mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1
  set τ := m.divisors.card
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc s.1.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W :=
    natEnc_le_4W_of_le_sq hW hn (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hAccBd))
  have hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W :=
    natEnc_le_4W_of_le_sq hW hn (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hAccBd))
  have hPsL : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2 := by
    have h1 := listBitEnc_length_le_mul natEnc (W := W) (fun p hp => by
      have := natEnc_length_mono (Nat.le_of_dvd hm1 (hPsPr p hp).2); omega)
    have h2 : s.2.2.2.length * (2 * W + 2) ≤ 3 * W ^ 2 := by nlinarith only [hPsLen, hW]
    omega
  have hStL : (scanEOStateEnc s).length ≤ 110 * W + 3 * W ^ 2 := by
    rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]; omega
  set acc' := evalAtMFn s
  have hAcc'Bd : acc'.1 + acc'.2 ≤ s.2.2.1.1 + s.2.2.1.2 + 2 ^ s.2.2.2.length := by
    have h1 : acc' = evalAtMTrueFn s := by
      dsimp only [acc', evalAtMFn, evalAtM, evalAtMTrueFn]
      simp only [hValid, ↓reduceIte]
    rw [h1]
    have hadd := evalDivsCorr_add_le (L := s.1.1.1) (T := s.1.1.2.1) (n := s.1.1.2.2)
      (Δ₀ := s.1.2.2) (u := s.2.1.2.1) (fx := s.2.1.2.2) (m := mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1)
      (expandSqfreeDivs (s.2.2.2.map (fun p => (p, logApprox s.1.1.1 s.1.1.2.1 p)))) s.2.2.1
    rw [expandSqfreeDivs_length, List.length_map] at hadd
    exact hadd
  have hA1 : (natEnc acc'.1).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
  have hA2 : (natEnc acc'.2).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
  have hAcc'L : (nat2Enc acc').length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hAcc'L' : (nat2Enc (evalAtMFn s)).length ≤ 13 * W := hAcc'L
  have hOutL : (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc (scanOddDispatchFn (s, acc'))).length ≤ 200 * W := by
    dsimp only [scanOddDispatchFn]
    split_ifs
    · dsimp only [scanOddNextUFn]
      rw [pairBitEnc_length, scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]
      have h0 : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
      have h1 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
      have hU1 : (natEnc (s.2.1.2.1 + 1)).length ≤ 2 * W := by
        have := natEnc_length_add_le s.2.1.2.1 1; rw [natEnc_length_one] at this; omega
      dsimp only; rw [h0, h1]; omega
    · dsimp only [scanOddNextJFn]
      rw [pairBitEnc_length, scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length,
          listBitEnc_cons_length]
      have h0 : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
      have h1 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
      have hJ1 : (natEnc (s.2.1.1 + 1)).length ≤ 2 * W := by
        have := natEnc_length_add_le s.2.1.1 1; rw [natEnc_length_one] at this; omega
      dsimp only; rw [h0, h1, natEnc_length_zero]; omega
  have hId := id_cost scanEOStateEnc s (l := 115 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hEv : (tmEvalAtM M).timeOf s ≤ 10 ^ 30 * (τ + 1) * U ∧
      (tmEvalAtM M).spaceOf s ≤ 2 * 10 ^ 5 * MS + 2 * 10 ^ 11 * W ^ 2 + 2 * 10 ^ 4 * (τ + 1) * W :=
    tmEvalAtM_cost_valid M s hW hL hT hn hW2 hΔ hJ hU hFX hValid hmL hPsLen hPsNd hPsPr hAccBd
  have hPair := pair_cost _ _ s hId hEv (l := 240 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 22 * 10 ^ 29 * (τ + 1) * U)
    (by have h1 : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
        nlinarith only [h1, hW_W2, hW])
    (s := 25 * 10 ^ 4 * MS + 25 * 10 ^ 10 * W ^ 2 + 25 * 10 ^ 3 * (τ + 1) * W)
    (by have : 0 ≤ 25 * 10 ^ 3 * (τ + 1) * W := Nat.zero_le _
        dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, this, hW])
    (by have : 0 ≤ 5000 * (τ + 1) * W := Nat.zero_le _
        have hsp : 25 * 10 ^ 3 * (τ + 1) * W = 2 * 10 ^ 4 * (τ + 1) * W + 5000 * (τ + 1) * W := by ring
        dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, this, hsp, hW])
  have hDisp := tmScanOddDispatch_cost (s, acc') hW hLL (by dsimp only; omega) (by dsimp only; omega) hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPsL hA1 hA2
  dsimp only [tmScanOddBody, TM2Spec.weaken]
  exact comp_cost _ tmScanOddDispatch s hPair hDisp (l := 560 * W + 10 * W ^ 2)
    (by change (scanEOStateEnc s).length + (pairBitEnc scanEOStateEnc nat2Enc (s, acc')).length +
          (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc (scanOddDispatchFn (s, acc'))).length + 1 ≤ _
        rw [pairBitEnc_length scanEOStateEnc nat2Enc]; dsimp only; omega)
    (t := 5 * 10 ^ 30 * (τ + 1) * U)
    (by have h1 : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
        nlinarith only [h1, hW_W2, hW])
    (s := 3 * 10 ^ 5 * MS + 3 * 10 ^ 11 * W ^ 2 + 3 * 10 ^ 4 * (τ + 1) * W)
    (by have : 0 ≤ 5000 * (τ + 1) * W := Nat.zero_le _
        have hsp : 3 * 10 ^ 4 * (τ + 1) * W = 25 * 10 ^ 3 * (τ + 1) * W + 5000 * (τ + 1) * W := by ring
        dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, this, hsp, hW])
    (by have : 0 ≤ 3 * 10 ^ 4 * (τ + 1) * W := Nat.zero_le _
        dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, this, hW])

attribute [irreducible] tmScanOddBody

private lemma scanEvenOddStep_eq_cond (a : ScanEOState × (ℕ × ℕ)) :
    (if decide (a.2.2 = 0) = true then scanOddBodyFn (scanOddPrepFn a.1) else scanEvenBranchFn a) =
      scanEvenOddStep a := by
  unfold scanEvenOddStep
  dsimp only [scanOddBodyFn, scanOddDispatchFn, scanOddCondFn, scanOddNextUFn, scanOddNextJFn,
    scanOddPrepFn, scanOddFxFn, evalAtMFn, scanEvenBranchFn]
  by_cases hz : decide (a.2.2 = 0) = true
  · simp only [hz, ↓reduceIte]
    by_cases hc : decide (a.1.2.1.2.1 + 1 ≤ a.1.1.2.2 + a.1.1.2.2) = true <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true]
  · simp only [hz, ↓reduceIte, Bool.false_eq_true]

private noncomputable def tmScanEvenOddStep (M : MulSpec) :
    TM2Spec (pairBitEnc scanEOStateEnc nat2Enc) (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc)
      scanEvenOddStep :=
  let mCond := TM2Spec.comp (TM2Spec.comp (TM2Spec.snd scanEOStateEnc nat2Enc) (TM2Spec.snd natEnc natEnc))
    tmNatIsZeroLocal
  let mOdd := TM2Spec.comp (TM2Spec.fst scanEOStateEnc nat2Enc) (TM2Spec.comp (tmScanOddPrep M) (tmScanOddBody M))
  let m := TM2Spec.cond mCond mOdd tmScanEvenBranch
  m.weaken scanEvenOddStep_eq_cond m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanEvenOddStep_cost_even (M : MulSpec) (a : ScanEOState × (ℕ × ℕ)) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc a.1.1.1.1).length ≤ W) (hT : (natEnc a.1.1.1.2.1).length ≤ W)
    (hn : (natEnc a.1.1.1.2.2).length ≤ W) (hW2 : (natEnc a.1.1.2.1).length ≤ W)
    (hΔ : (natEnc a.1.1.2.2).length ≤ W)
    (hJ : (natEnc a.1.2.1.1).length ≤ W) (hU : (natEnc a.1.2.1.2.1).length ≤ W)
    (hFX : (natEnc a.1.2.1.2.2).length ≤ 4 * W)
    (hAcc1 : (natEnc a.1.2.2.1.1).length ≤ 4 * W) (hAcc2 : (natEnc a.1.2.2.1.2).length ≤ 4 * W)
    (hPs : (listBitEnc natEnc a.1.2.2.2).length ≤ 3 * W ^ 2)
    (hR1 : (natEnc a.2.1).length ≤ 3 * W) (hR2 : (natEnc a.2.2).length ≤ W)
    (hNe : a.2.2 ≠ 0) :
    (tmScanEvenOddStep M).timeOf a ≤ 3 * 10 ^ 7 * W ^ 2 ∧
    (tmScanEvenOddStep M).spaceOf a ≤ 5 * 10 ^ 4 * W ^ 2 := by
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hStL : (scanEOStateEnc a.1).length ≤ 110 * W + 3 * W ^ 2 := by
    rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]; omega
  have hRecL : (nat2Enc a.2).length ≤ 8 * W := by rw [nat2Enc_length]; omega
  have hInL : (pairBitEnc scanEOStateEnc nat2Enc a).length ≤ 235 * W + 6 * W ^ 2 := by
    rw [pairBitEnc_length]; omega
  have hOutL : (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc (scanEvenBranchFn a)).length ≤ 130 * W + 3 * W ^ 2 := by
    dsimp only [scanEvenBranchFn]
    rw [pairBitEnc_length, scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length,
        scanEODynEnc_length, listBitEnc_cons_length]
    have h0 : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
    dsimp only; rw [h0]; omega
  have hRc0 := snd_cost scanEOStateEnc nat2Enc a (l := 120 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hP0 := comp_cost _ (TM2Spec.snd natEnc natEnc) a hRc0
    (snd_cost natEnc natEnc a.2 (l := 5 * W) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 250 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hIz : tmNatIsZeroLocal.timeOf a.2.2 ≤ 1000 * W ∧ tmNatIsZeroLocal.spaceOf a.2.2 ≤ 200 * W := by
    have hc := tmNatIsZeroLocal_cost a.2.2; exact ⟨by omega, by omega⟩
  have hCond := comp_cost _ tmNatIsZeroLocal a hP0 hIz (l := 240 * W + 7 * W ^ 2)
    (by have hb : ∀ b : Bool, (boolBitEnc b).length = 1 := fun _ => rfl; rw [hb]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 3 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hEv := tmScanEvenBranch_cost a hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPs hR1 hR2
  have hdec : decide (a.2.2 = 0) = false := decide_eq_false hNe
  dsimp only [tmScanEvenOddStep, TM2Spec.weaken]
  exact cond_cost _ _ tmScanEvenBranch a hCond
    (t1 := 10 ^ 7 * W ^ 2) (by simp only [hdec, Bool.false_eq_true, ↓reduceIte]; exact hEv.1)
    (sb := 3 * 10 ^ 4 * W ^ 2) (by simp only [hdec, Bool.false_eq_true, ↓reduceIte]; exact hEv.2)
    (l := 380 * W + 10 * W ^ 2) (by simp only [hdec, Bool.false_eq_true, ↓reduceIte]; omega)
    (t := 3 * 10 ^ 7 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 5 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])

private lemma tmScanEvenOddStep_cost_odd (M : MulSpec) (a : ScanEOState × (ℕ × ℕ)) {W : ℕ} (hW : 4 ≤ W)
    (hL : a.1.1.1.1 + 1 ≤ W) (hT : (natEnc a.1.1.1.2.1).length + 1 ≤ W)
    (hn : (natEnc a.1.1.1.2.2).length + 1 ≤ W) (hW2 : (natEnc a.1.1.2.1).length ≤ W)
    (hΔ : (natEnc a.1.1.2.2).length ≤ W)
    (hJ : (natEnc a.1.2.1.1).length ≤ W) (hU : (natEnc a.1.2.1.2.1).length ≤ W)
    (hFX : (natEnc a.1.2.1.2.2).length ≤ 4 * W)
    (hValid : validM a.1.1.1.2.2 a.1.1.2.1 a.1.1.2.2 a.1.2.1.1 a.1.2.1.2.1 = true)
    (hmL : (natEnc (mOfJU a.1.1.2.1 a.1.1.2.2 a.1.2.1.1 a.1.2.1.2.1)).length + 1 ≤ W)
    (hX : (natEnc (a.1.2.1.1 * a.1.1.2.1 - 1)).length + 1 ≤ W)
    (hPsLen : a.1.2.2.2.length ≤ W) (hPsNd : a.1.2.2.2.Nodup)
    (hPsPr : ∀ p ∈ a.1.2.2.2, p.Prime ∧ p ∣ mOfJU a.1.1.2.1 a.1.1.2.2 a.1.2.1.1 a.1.2.1.2.1)
    (hAccBd : a.1.2.2.1.1 + a.1.2.2.1.2 + 2 ^ a.1.2.2.2.length ≤ (2 * a.1.1.1.2.2 + 2) ^ 2)
    (hR1 : (natEnc a.2.1).length ≤ 3 * W) (hR2 : a.2.2 = 0) :
    let m := mOfJU a.1.1.2.1 a.1.1.2.2 a.1.2.1.1 a.1.2.1.2.1
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmScanEvenOddStep M).timeOf a ≤ 5 * 10 ^ 31 * (m.divisors.card + 1) * U ∧
    (tmScanEvenOddStep M).spaceOf a ≤ 5 * 10 ^ 5 * MS + 5 * 10 ^ 11 * W ^ 2 + 5 * 10 ^ 4 * (m.divisors.card + 1) * W := by
  have hm1 : 1 ≤ mOfJU a.1.1.2.1 a.1.1.2.2 a.1.2.1.1 a.1.2.1.2.1 := (mOfJU_pos_and_le hValid).1
  set s := a.1
  set m := mOfJU s.1.2.1 s.1.2.2 s.2.1.1 s.2.1.2.1
  set τ := m.divisors.card
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  have hLL : (natEnc s.1.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hAcc1 : (natEnc s.2.2.1.1).length ≤ 4 * W :=
    natEnc_le_4W_of_le_sq hW hn (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hAccBd))
  have hAcc2 : (natEnc s.2.2.1.2).length ≤ 4 * W :=
    natEnc_le_4W_of_le_sq hW hn (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hAccBd))
  have hPsL : (listBitEnc natEnc s.2.2.2).length ≤ 3 * W ^ 2 := by
    have h1 := listBitEnc_length_le_mul natEnc (W := W) (fun p hp => by
      have := natEnc_length_mono (Nat.le_of_dvd hm1 (hPsPr p hp).2); omega)
    have h2 : s.2.2.2.length * (2 * W + 2) ≤ 3 * W ^ 2 := by nlinarith only [hPsLen, hW]
    omega
  have hStL : (scanEOStateEnc s).length ≤ 110 * W + 3 * W ^ 2 := by
    rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]; omega
  have hStLa : (scanEOStateEnc a.1).length ≤ 110 * W + 3 * W ^ 2 := hStL
  have hR2L : (natEnc a.2.2).length = 0 := by rw [hR2, natEnc_length_zero]
  have hRecL : (nat2Enc a.2).length ≤ 8 * W := by rw [nat2Enc_length]; omega
  have hInL : (pairBitEnc scanEOStateEnc nat2Enc a).length ≤ 235 * W + 6 * W ^ 2 := by
    rw [pairBitEnc_length]; omega
  set s' := scanOddPrepFn s
  have hFX' : (natEnc s'.2.1.2.2).length ≤ 4 * W := by
    dsimp only [s', scanOddPrepFn, scanOddFxFn]
    split_ifs
    · have := natEnc_logApprox_le (L := s.1.1.1) (T := s.1.1.2.1) (x := s.2.1.1 * s.1.2.1 - 1) hW (by omega) (by omega)
      omega
    · exact hFX
  have hSt'L : (scanEOStateEnc s').length ≤ 110 * W + 3 * W ^ 2 := by
    rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]
    dsimp only [s', scanOddPrepFn] at hFX' ⊢; omega
  set acc' := evalAtMFn s'
  have hAcc'Bd : acc'.1 + acc'.2 ≤ s.2.2.1.1 + s.2.2.1.2 + 2 ^ s.2.2.2.length := by
    have h1 : acc' = evalAtMTrueFn s' := by
      dsimp only [acc', evalAtMFn, evalAtM, evalAtMTrueFn, s', scanOddPrepFn]
      simp only [hValid, ↓reduceIte]
    rw [h1]
    have hadd := evalDivsCorr_add_le (L := s'.1.1.1) (T := s'.1.1.2.1) (n := s'.1.1.2.2)
      (Δ₀ := s'.1.2.2) (u := s'.2.1.2.1) (fx := s'.2.1.2.2) (m := mOfJU s'.1.2.1 s'.1.2.2 s'.2.1.1 s'.2.1.2.1)
      (expandSqfreeDivs (s'.2.2.2.map (fun p => (p, logApprox s'.1.1.1 s'.1.1.2.1 p)))) s'.2.2.1
    rw [expandSqfreeDivs_length, List.length_map] at hadd
    exact hadd
  have hA1 : (natEnc acc'.1).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
  have hA2 : (natEnc acc'.2).length ≤ 4 * W := natEnc_le_4W_of_le_sq hW hn (by omega)
  have hAcc'L : (nat2Enc acc').length ≤ 13 * W := by rw [nat2Enc_length]; omega
  have hOutL : (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc (scanOddBodyFn s')).length ≤ 200 * W := by
    dsimp only [scanOddBodyFn, scanOddDispatchFn]
    have hacc_eq : evalAtMFn s' = acc' := rfl
    rw [hacc_eq]
    split_ifs
    · dsimp only [scanOddNextUFn]
      rw [pairBitEnc_length, scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]
      have h0 : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
      have h1 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
      have hU1 : (natEnc (s.2.1.2.1 + 1)).length ≤ 2 * W := by
        have := natEnc_length_add_le s.2.1.2.1 1; rw [natEnc_length_one] at this; omega
      dsimp only [s', scanOddPrepFn] at hFX' ⊢
      rw [h0, h1]; omega
    · dsimp only [scanOddNextJFn]
      rw [pairBitEnc_length, scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length,
          listBitEnc_cons_length]
      have h0 : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
      have h1 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
      have hJ1 : (natEnc (s.2.1.1 + 1)).length ≤ 2 * W := by
        have := natEnc_length_add_le s.2.1.1 1; rw [natEnc_length_one] at this; omega
      dsimp only [s', scanOddPrepFn]
      rw [h0, h1, natEnc_length_zero]; omega
  have hRc0 := snd_cost scanEOStateEnc nat2Enc a (l := 120 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hP0 := comp_cost _ (TM2Spec.snd natEnc natEnc) a hRc0
    (snd_cost natEnc natEnc a.2 (l := 5 * W) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega))
    (l := 250 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 10000 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 2500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hIz : tmNatIsZeroLocal.timeOf a.2.2 ≤ 1000 * W ∧ tmNatIsZeroLocal.spaceOf a.2.2 ≤ 200 * W := by
    have hc := tmNatIsZeroLocal_cost a.2.2; exact ⟨by omega, by omega⟩
  have hCond := comp_cost _ tmNatIsZeroLocal a hP0 hIz (l := 240 * W + 7 * W ^ 2)
    (by have hb : ∀ b : Bool, (boolBitEnc b).length = 1 := fun _ => rfl; rw [hb]; dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 3 * 10 ^ 4 * W ^ 2) (by nlinarith only [hW_W2, hW])
    (s := 3500 * W ^ 2) (by nlinarith only [hW_W2, hW]) (by nlinarith only [hW_W2, hW])
  have hPrep : (tmScanOddPrep M).timeOf s ≤ 5 * 10 ^ 25 * U ∧
      (tmScanOddPrep M).spaceOf s ≤ 6 * 10 ^ 4 * MS + 6 * 10 ^ 10 * W ^ 2 :=
    tmScanOddPrep_cost M s hW hL hT (by omega) hW2 hΔ hJ hU hFX hAcc1 hAcc2 hPsL hX
  have hBody : (tmScanOddBody M).timeOf s' ≤ 5 * 10 ^ 30 * (τ + 1) * U ∧
      (tmScanOddBody M).spaceOf s' ≤ 3 * 10 ^ 5 * MS + 3 * 10 ^ 11 * W ^ 2 + 3 * 10 ^ 4 * (τ + 1) * W :=
    tmScanOddBody_cost_valid M s' hW hL hT hn hW2 hΔ hJ hU hFX' hValid hmL hPsLen hPsNd hPsPr hAccBd
  have hOutL_s : (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc (scanOddBodyFn (scanOddPrepFn s))).length ≤ 200 * W := hOutL
  have hSt'L_s : (scanEOStateEnc (scanOddPrepFn s)).length ≤ 110 * W + 3 * W ^ 2 := hSt'L
  have hPB := comp_cost (tmScanOddPrep M) (tmScanOddBody M) s hPrep hBody (l := 430 * W + 7 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 11 * 10 ^ 30 * (τ + 1) * U)
    (by have h1 : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
        have h2 : U ≤ (τ + 1) * U := Nat.le_mul_of_pos_left U (by omega)
        nlinarith only [h1, h2, hW_W2, hW])
    (s := 35 * 10 ^ 4 * MS + 35 * 10 ^ 10 * W ^ 2 + 35 * 10 ^ 3 * (τ + 1) * W)
    (by have : 0 ≤ 35 * 10 ^ 3 * (τ + 1) * W := Nat.zero_le _
        dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, this, hW])
    (by have : 0 ≤ 5000 * (τ + 1) * W := Nat.zero_le _
        have hsp : 35 * 10 ^ 3 * (τ + 1) * W = 3 * 10 ^ 4 * (τ + 1) * W + 5000 * (τ + 1) * W := by ring
        dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, this, hsp, hW])
  have hOutL' : (pairBitEnc (listBitEnc nat2Enc) scanEOStateEnc (scanOddBodyFn (scanOddPrepFn a.1))).length ≤ 200 * W := hOutL
  have hSt0 := fst_cost scanEOStateEnc nat2Enc a (l := 120 * W + 4 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
  have hOdd := comp_cost _ _ a hSt0 hPB (l := 550 * W + 10 * W ^ 2) (by dsimp only [scanEOStateEnc, scanEOParamsEnc, scanEODynEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 23 * 10 ^ 30 * (τ + 1) * U)
    (by have h1 : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
        nlinarith only [h1, hW_W2, hW])
    (s := 4 * 10 ^ 5 * MS + 4 * 10 ^ 11 * W ^ 2 + 4 * 10 ^ 4 * (τ + 1) * W)
    (by have : 0 ≤ 4 * 10 ^ 4 * (τ + 1) * W := Nat.zero_le _
        dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, this, hW])
    (by have : 0 ≤ 5000 * (τ + 1) * W := Nat.zero_le _
        have hsp : 4 * 10 ^ 4 * (τ + 1) * W = 35 * 10 ^ 3 * (τ + 1) * W + 5000 * (τ + 1) * W := by ring
        dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, this, hsp, hW])
  have hdec : decide (a.2.2 = 0) = true := decide_eq_true hR2
  dsimp only [tmScanEvenOddStep, TM2Spec.weaken]
  exact cond_cost _ _ tmScanEvenBranch a hCond
    (t1 := 23 * 10 ^ 30 * (τ + 1) * U) (by simp only [hdec, ↓reduceIte]; exact hOdd.1)
    (sb := 4 * 10 ^ 5 * MS + 4 * 10 ^ 11 * W ^ 2 + 4 * 10 ^ 4 * (τ + 1) * W)
    (by simp only [hdec, ↓reduceIte]; exact hOdd.2)
    (l := 450 * W + 7 * W ^ 2) (by simp only [hdec, ↓reduceIte]; omega)
    (t := 5 * 10 ^ 31 * (τ + 1) * U)
    (by have h1 : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
        nlinarith only [h1, hW_W2, hW])
    (s := 5 * 10 ^ 5 * MS + 5 * 10 ^ 11 * W ^ 2 + 5 * 10 ^ 4 * (τ + 1) * W)
    (by have : 0 ≤ 5 * 10 ^ 4 * (τ + 1) * W := Nat.zero_le _
        dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, this, hW])
    (by have : 0 ≤ 10 ^ 4 * (τ + 1) * W := Nat.zero_le _
        have hsp : 5 * 10 ^ 4 * (τ + 1) * W = 4 * 10 ^ 4 * (τ + 1) * W + 10 ^ 4 * (τ + 1) * W := by ring
        dsimp only [MS]; linarith [Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, this, hsp, hW])

attribute [irreducible] tmScanEvenOddStep

/-! ### 2.6 Stage 3 Stream Cost Analysis, `tmScanEvenOdd`, and Top-Level `tmLocalCorrection` -/

private def τSumRem (W₂ Δ₀ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | rem + 1, j, u =>
      ((mOfJU W₂ Δ₀ j u).divisors.card + 1) +
      if u + 1 < 2 * Δ₀ + 1 then τSumRem W₂ Δ₀ rem j (u + 1)
      else τSumRem W₂ Δ₀ rem (j + 1) 0

private lemma τSumRem_block (W₂ Δ₀ : ℕ) :
    ∀ (r rem j u : ℕ), 1 ≤ r → u + r = 2 * Δ₀ + 1 →
      τSumRem W₂ Δ₀ (rem + r) j u =
        (∑ d ∈ Finset.range r, ((mOfJU W₂ Δ₀ j (u + d)).divisors.card + 1)) +
          τSumRem W₂ Δ₀ rem (j + 1) 0
  | 0, _, _, _, hr, _ => by omega
  | 1, rem, j, u, _, hur => by
      have hnot : ¬ (u + 1 < 2 * Δ₀ + 1) := by omega
      simp only [τSumRem, hnot, ↓reduceIte, Finset.sum_range_one, add_zero]
  | r + 2, rem, j, u, _, hur => by
      have hlt : u + 1 < 2 * Δ₀ + 1 := by omega
      have hadd : rem + (r + 2) = (rem + (r + 1)) + 1 := by omega
      rw [hadd]
      conv_lhs => unfold τSumRem
      simp only [hlt, ↓reduceIte]
      have ih := τSumRem_block W₂ Δ₀ (r + 1) rem j (u + 1) (by omega) (by omega)
      rw [ih]
      conv_rhs => rw [Finset.sum_range_succ']
      have hshift : ∀ d : ℕ, u + 1 + d = u + (d + 1) := fun d => by omega
      simp_rw [hshift]
      simp only [add_zero]
      ring

private lemma τSumRem_full_eq (W₂ Δ₀ : ℕ) :
    ∀ (J j₀ : ℕ),
      τSumRem W₂ Δ₀ (J * (2 * Δ₀ + 1)) j₀ 0 =
        ∑ idx ∈ Finset.range J, ∑ u ∈ Finset.range (2 * Δ₀ + 1),
          ((mOfJU W₂ Δ₀ (j₀ + idx) u).divisors.card + 1)
  | 0, j₀ => by simp [τSumRem]
  | J + 1, j₀ => by
      have hmul : (J + 1) * (2 * Δ₀ + 1) = J * (2 * Δ₀ + 1) + (2 * Δ₀ + 1) := by ring
      rw [hmul, τSumRem_block W₂ Δ₀ (2 * Δ₀ + 1) (J * (2 * Δ₀ + 1)) j₀ 0 (by omega) (by omega),
          τSumRem_full_eq W₂ Δ₀ J (j₀ + 1)]
      conv_rhs => rw [Finset.sum_range_succ']
      have hshift : ∀ idx : ℕ, j₀ + 1 + idx = j₀ + (idx + 1) := fun idx => by omega
      simp_rw [hshift]
      simp only [zero_add, add_zero]
      rw [add_comm]

private lemma τSumRem_full_le {n W₂ Δ₀ : ℕ} (h2Δ : 2 * Δ₀ + 1 < W₂) (hΔn : Δ₀ ≤ n) :
    let J := n / W₂
    let span := 2 * Δ₀ + 1
    let S := Nat.sqrt (2 * n) + 1
    τSumRem W₂ Δ₀ (J * span) 1 0 ≤
      3 * span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := by
  dsimp only
  set J := n / W₂
  set span := 2 * Δ₀ + 1
  set S := Nat.sqrt (2 * n) + 1
  rw [τSumRem_full_eq]
  have hreidx :
      ∑ idx ∈ Finset.range J, ∑ u ∈ Finset.range span, ((mOfJU W₂ Δ₀ (1 + idx) u).divisors.card + 1) =
      ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range span, ((mOfJU W₂ Δ₀ j u).divisors.card + 1) := by
    refine Finset.sum_bij (fun idx _ => idx + 1) ?_ ?_ ?_ ?_
    · intro idx hidx; rw [Finset.mem_range] at hidx; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro idx _; rw [Nat.add_comm 1 idx]
  rw [hreidx]
  have hsplit :
      ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range span, ((mOfJU W₂ Δ₀ j u).divisors.card + 1) =
      (∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range span, (mOfJU W₂ Δ₀ j u).divisors.card) + J * span := by
    have h1 : ∀ j ∈ Finset.Icc 1 J,
        ∑ u ∈ Finset.range span, ((mOfJU W₂ Δ₀ j u).divisors.card + 1) =
        (∑ u ∈ Finset.range span, (mOfJU W₂ Δ₀ j u).divisors.card) + span := fun j _ => by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  rw [hsplit]
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range span, (mOfJU W₂ Δ₀ j u).divisors.card =
      ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range span,
        (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0) := by
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun u hu => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjJ⟩
    have hu' : u < 2 * Δ₀ + 1 := Finset.mem_range.mp hu
    have hv := validM_of_bounds h2Δ hΔn hj1 hjJ hu'
    simp only [hv, ↓reduceIte]
  rw [hsum_eq]
  have hD := sum_divisors_E_le n W₂ Δ₀ (by omega)
  dsimp only at hD
  have hW2_div : 1 ≤ W₂.divisors.card := Finset.one_le_card.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd W₂, by omega⟩⟩
  have hJS : J * span ≤ span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := by
    have hJle : J ≤ S + J * (Nat.log 2 S + 1) := by
      have := Nat.le_mul_of_pos_right J (show 0 < Nat.log 2 S + 1 by omega); omega
    calc J * span = span * J := mul_comm J span
      _ ≤ span * (S + J * (Nat.log 2 S + 1)) := Nat.mul_le_mul_left span hJle
      _ = span * 1 * (S + J * (Nat.log 2 S + 1)) := by rw [mul_one]
      _ ≤ span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left span hW2_div)
  calc (∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range span,
          if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0) + J * span
      ≤ 2 * span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) +
          span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := Nat.add_le_add hD hJS
    _ = 3 * span * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := by ring

private lemma card_divisors_le_self {m : ℕ} (hm : 1 ≤ m) : m.divisors.card ≤ m := by
  have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd => by
    have hdm := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdm hm, Nat.le_of_dvd hm hdm⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h; omega

private lemma listScan_scanEvenOddStep_pref_cost (M : MulSpec) (par : ScanEOParams)
    (j u fx : ℕ) (acc : ℕ × ℕ) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc par.1.1).length ≤ W) (hT : (natEnc par.1.2.1).length ≤ W)
    (hn : (natEnc par.1.2.2).length ≤ W) (hW2 : (natEnc par.2.1).length ≤ W)
    (hΔ : (natEnc par.2.2).length ≤ W)
    (hJ : (natEnc j).length ≤ W) (hU : (natEnc u).length ≤ W)
    (hFX : (natEnc fx).length ≤ 4 * W)
    (hAcc1 : (natEnc acc.1).length ≤ 4 * W) (hAcc2 : (natEnc acc.2).length ≤ 4 * W) :
    ∀ (pref : List (ℕ × ℕ)) (ps0 : List ℕ),
      (∀ r ∈ pref, r.2 ≠ 0 ∧ (natEnc r.1).length ≤ 3 * W ∧ (natEnc r.2).length ≤ W) →
      (∀ p ∈ ps0, (natEnc p).length ≤ W) →
      pref.length + ps0.length ≤ W →
      listScanTime scanEOStateEnc nat2Enc nat2Enc scanEvenOddStep (tmScanEvenOddStep M).timeOf
        (par, ((j, (u, fx)), (acc, ps0))) pref ≤ 7 * 10 ^ 7 * pref.length * W ^ 2 ∧
      listScanSpace scanEOStateEnc nat2Enc nat2Enc scanEvenOddStep (tmScanEvenOddStep M).spaceOf
        (par, ((j, (u, fx)), (acc, ps0))) pref ≤ 10 ^ 5 * W ^ 2
  | [], ps0, _, hps0, hlen => by
      have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
      have hpsL : (listBitEnc natEnc ps0).length ≤ 3 * W ^ 2 := by
        have h1 := listBitEnc_length_le_mul natEnc hps0
        have h2 : ps0.length * (2 * W + 2) ≤ 3 * W ^ 2 := by nlinarith only [hlen, hW]
        omega
      have hStL : (scanEOStateEnc (par, ((j, (u, fx)), (acc, ps0)))).length ≤ 110 * W + 3 * W ^ 2 := by
        rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]; dsimp only; omega
      simp only [listScanTime, listScanSpace, List.length_nil, mul_zero, zero_mul, le_refl, true_and]
      nlinarith only [hStL, hW_W2, hW]
  | r :: rs, ps0, hpref, hps0, hlen => by
      have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
      have hr := hpref r (List.mem_cons_self ..)
      have hdec : decide (r.2 = 0) = false := decide_eq_false hr.1
      have hstep_eq : scanEvenOddStep ((par, ((j, (u, fx)), (acc, ps0))), r) =
          ([], (par, ((j, (u, fx)), (acc, r.2 :: ps0)))) := by
        unfold scanEvenOddStep; dsimp only; simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have hps0L : (listBitEnc natEnc ps0).length ≤ 3 * W ^ 2 := by
        have h1 := listBitEnc_length_le_mul natEnc hps0
        have h2 : ps0.length * (2 * W + 2) ≤ 3 * W ^ 2 := by
          have : ps0.length ≤ W := by simp only [List.length_cons] at hlen; omega
          nlinarith only [this, hW]
        omega
      have hps1 : ∀ p ∈ r.2 :: ps0, (natEnc p).length ≤ W := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'; exact hr.2.2; exact hps0 p hp'
      have hps1L : (listBitEnc natEnc (r.2 :: ps0)).length ≤ 3 * W ^ 2 := by
        have h1 := listBitEnc_length_le_mul natEnc hps1
        have h2 : (r.2 :: ps0).length * (2 * W + 2) ≤ 3 * W ^ 2 := by
          have : (r.2 :: ps0).length ≤ W := by simp only [List.length_cons] at hlen ⊢; omega
          nlinarith only [this, hW]
        omega
      have hSt0L : (scanEOStateEnc (par, ((j, (u, fx)), (acc, ps0)))).length ≤ 110 * W + 3 * W ^ 2 := by
        rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]; dsimp only; omega
      have hSt1L : (scanEOStateEnc (par, ((j, (u, fx)), (acc, r.2 :: ps0)))).length ≤ 110 * W + 3 * W ^ 2 := by
        rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]; dsimp only; omega
      have hRecL : (nat2Enc r).length ≤ 8 * W := by rw [nat2Enc_length]; omega
      have hNilL : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
      have hEv := tmScanEvenOddStep_cost_even M ((par, ((j, (u, fx)), (acc, ps0))), r) hW
        hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2 hps0L hr.2.1 hr.2.2 hr.1
      have ih := listScan_scanEvenOddStep_pref_cost M par j u fx acc hW hL hT hn hW2 hΔ hJ hU hFX hAcc1 hAcc2
        rs (r.2 :: ps0) (fun x hx => hpref x (List.mem_cons_of_mem _ hx)) hps1
        (by simp only [List.length_cons] at hlen ⊢; omega)
      simp only [listScanTime, listScanSpace, hstep_eq, hNilL, List.length_cons]
      constructor
      · have h1 : 2 * (tmScanEvenOddStep M).timeOf ((par, ((j, (u, fx)), (acc, ps0))), r) +
            18 * (scanEOStateEnc (par, ((j, (u, fx)), (acc, ps0)))).length + 12 * (nat2Enc r).length +
            16 * 0 + 12 * (scanEOStateEnc (par, ((j, (u, fx)), (acc, r.2 :: ps0)))).length + 50 ≤
            7 * 10 ^ 7 * W ^ 2 := by nlinarith only [hEv.1, hSt0L, hSt1L, hRecL, hW_W2, hW]
        have h2 : 7 * 10 ^ 7 * (rs.length + 1) * W ^ 2 = 7 * 10 ^ 7 * W ^ 2 + 7 * 10 ^ 7 * rs.length * W ^ 2 := by ring
        linarith [h1, ih.1, h2]
      · refine max_le (max_le (le_trans hEv.2 (by omega)) ?_) ih.2
        nlinarith only [hSt0L, hSt1L, hRecL, hW_W2, hW]

private lemma listScan_scanEvenOddStep_suffix_cost (M : MulSpec)
    {L T n W₂ z₀ Δ₀ W Tmax : ℕ}
    (hW : 4 ≤ W) (h2Δ : 2 * Δ₀ + 1 < W₂) (hΔn : Δ₀ ≤ n)
    (hL : L + 1 ≤ W) (hT : (natEnc T).length + 1 ≤ W)
    (hn : (natEnc n).length + 2 ≤ W) (hW2 : (natEnc W₂).length ≤ W)
    (hTmax : ∀ j' u', 1 ≤ j' → j' ≤ n / W₂ → u' < 2 * Δ₀ + 1 →
      (mOfJU W₂ Δ₀ j' u').divisors.card + 1 ≤ Tmax) :
    let par : ScanEOParams := ((L, (T, n)), (W₂, Δ₀))
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    ∀ (rem j u fx : ℕ) (acc : ℕ × ℕ) (S : List (ℕ × ℕ)),
      (rem = 0 → S = [] ∧ (scanEOStateEnc (par, ((j, (u, fx)), (acc, [])))).length ≤ 120 * W + 3 * W ^ 2) →
      (0 < rem →
        1 ≤ j ∧ j ≤ n / W₂ ∧ u < 2 * Δ₀ + 1 ∧
        (j - 1) * (2 * Δ₀ + 1) + u + rem = (n / W₂) * (2 * Δ₀ + 1) ∧
        (natEnc fx).length ≤ 4 * W ∧
        acc.1 + acc.2 ≤ u * (2 * n) ∧
        ValidEOSuffix n W₂ z₀ Δ₀ ((j - 1) * (2 * Δ₀ + 1) + u) S) →
      listScanTime scanEOStateEnc nat2Enc nat2Enc scanEvenOddStep (tmScanEvenOddStep M).timeOf
        (par, ((j, (u, fx)), (acc, []))) S ≤
        7 * 10 ^ 7 * S.length * W ^ 2 + 2 * 10 ^ 32 * τSumRem W₂ Δ₀ rem j u * U ∧
      listScanSpace scanEOStateEnc nat2Enc nat2Enc scanEvenOddStep (tmScanEvenOddStep M).spaceOf
        (par, ((j, (u, fx)), (acc, []))) S ≤
        6 * 10 ^ 5 * MS + 6 * 10 ^ 11 * W ^ 2 + 6 * 10 ^ 4 * (Tmax + 1) * W ∧
      (∀ p ∈ (listScanRev scanEvenOddStep (par, ((j, (u, fx)), (acc, []))) S).2,
        p.1 + p.2 ≤ (2 * n + 2) ^ 2) ∧
      (scanEOStateEnc (listScanRev scanEvenOddStep (par, ((j, (u, fx)), (acc, []))) S).1).length ≤
        120 * W + 3 * W ^ 2 := by
  dsimp only
  set par : ScanEOParams := ((L, (T, n)), (W₂, Δ₀))
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  set J := n / W₂
  set span := 2 * Δ₀ + 1
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hΔL : (natEnc Δ₀).length ≤ W := le_trans (natEnc_length_mono hΔn) (by omega)
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  intro rem
  induction rem with
  | zero =>
      intro j u fx acc S h0 _
      rcases h0 rfl with ⟨rfl, hStL⟩
      simp only [listScanTime, listScanSpace, listScanRev, List.length_nil, mul_zero, zero_mul,
        τSumRem, add_zero, le_refl, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]
      refine ⟨?_, hStL⟩
      have : 0 ≤ 6 * 10 ^ 4 * (Tmax + 1) * W := Nat.zero_le _
      dsimp only [MS]; nlinarith only [hStL, hW_W2, hW, this, Nat.zero_le (mulSpace M (10 * W + 60))]
  | succ rem' ih =>
      intro j u fx acc S _ hpos
      rcases hpos (Nat.succ_pos _) with ⟨hj1, hjJ, hu, hrem, hFX, hAccU, hS⟩
      rcases splitValidEOSuffix h2Δ hj1 hjJ hu hS with ⟨pref, rest, hS_eq, hpref_spec, hps_nd, hps_set, hrest_valid⟩
      set k := (j - 1) * span + u
      have hv : validM n W₂ Δ₀ j u = true := validM_of_bounds h2Δ hΔn hj1 hjJ hu
      have hm_bds := mOfJU_pos_and_le hv
      set m := mOfJU W₂ Δ₀ j u
      set τ := m.divisors.card
      have hm1 : 1 ≤ m := hm_bds.1
      have hm2n : m ≤ 2 * n := hm_bds.2
      have h2n_L : (natEnc (2 * n)).length ≤ (natEnc n).length + 1 := by
        have := natEnc_length_add_le n n
        have h2 : 2 * n = n + n := by ring
        rw [h2]; omega
      have hmL : (natEnc m).length + 1 ≤ W := by
        have := natEnc_length_mono hm2n; omega
      have hJL : (natEnc j).length ≤ W := le_trans (natEnc_length_mono (le_trans hjJ (Nat.div_le_self n W₂))) (by omega)
      have hUL : (natEnc u).length ≤ W := by
        have h1 : u ≤ 2 * n := by omega
        have := natEnc_length_mono h1; omega
      have hJW_le_n : j * W₂ ≤ n := le_trans (Nat.mul_le_mul_right W₂ hjJ) (Nat.div_mul_le_self n W₂)
      have hXL : (natEnc (j * W₂ - 1)).length + 1 ≤ W := by
        have := natEnc_length_mono (show j * W₂ - 1 ≤ n by omega); omega
      have hk_lt : k < J * span := by omega
      have h2k1_le : 2 * k + 1 ≤ 2 * (J * span) := by omega
      have hkey_L : ∀ x : ℕ, x ≤ 2 * (J * span) → (natEnc x).length ≤ 3 * W := fun x hx => by
        have hJle : J ≤ n := Nat.div_le_self n W₂
        have hsp_le : span ≤ 2 * n + 1 := by dsimp only [span]; omega
        have h1 := natEnc_length_mono hx
        have h2 := natEnc_length_mul_le 2 (J * span)
        have h3 := natEnc_length_mul_le J span
        have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
        have hJL' := natEnc_length_mono hJle
        have hspL : (natEnc span).length ≤ (natEnc n).length + 2 := by
          have := natEnc_length_mono hsp_le
          have := natEnc_length_add_le (2 * n) 1; rw [natEnc_length_one] at this; omega
        omega
      set ps := pref.reverse.map Prod.snd
      have hps_pr : ∀ p ∈ ps, p.Prime ∧ p ∣ m := fun p hp => by
        have hp' : p ∈ ps.toFinset := List.mem_toFinset.mpr hp
        rw [hps_set hv, Nat.mem_primeFactors, Nat.dvd_gcd_iff] at hp'
        exact ⟨hp'.1, hp'.2.1.1⟩
      have h2ps_le_τ : 2 ^ ps.length ≤ τ := two_pow_le_card_divisors_of_prime_dvd hm1 hps_nd hps_pr
      have hτ_le_m : τ ≤ m := card_divisors_le_self hm1
      have hps_len : ps.length ≤ W := by
        have hpow : 2 ^ ps.length ≤ 2 * n := le_trans h2ps_le_τ (le_trans hτ_le_m hm2n)
        have hlog : ps.length ≤ Nat.log 2 (2 * n) := by
          rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; exact hpow
        have hlog_le : Nat.log 2 (2 * n) ≤ (natEnc (2 * n)).length := by
          rw [natLog2_eq_natEnc_length_sub_one]; omega
        omega
      have hpref_len : pref.length = ps.length := by dsimp only [ps]; rw [List.length_map, List.length_reverse]
      have hAccBd : acc.1 + acc.2 + 2 ^ ps.length ≤ (2 * n + 2) ^ 2 := by
        have h1 : 2 ^ ps.length ≤ 2 * n := le_trans h2ps_le_τ (le_trans hτ_le_m hm2n)
        have h2 : (u + 1) * (2 * n) ≤ (2 * n + 1) * (2 * n) := Nat.mul_le_mul_right _ (by omega)
        nlinarith only [hAccU, h1, h2]
      have hAcc1 : (natEnc acc.1).length ≤ 4 * W :=
        natEnc_le_4W_of_le_sq hW (by omega) (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hAccBd))
      have hAcc2 : (natEnc acc.2).length ≤ 4 * W :=
        natEnc_le_4W_of_le_sq hW (by omega) (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hAccBd))
      have hpref_cond : ∀ r ∈ pref, r.2 ≠ 0 ∧ (natEnc r.1).length ≤ 3 * W ∧ (natEnc r.2).length ≤ W := by
        intro r hr
        have hs := hpref_spec r hr
        have hp_in : r.2 ∈ ps := List.mem_map.mpr ⟨r, List.mem_reverse.mpr hr, rfl⟩
        have hpm := (hps_pr r.2 hp_in).2
        refine ⟨hs.2.1.ne_zero, hkey_L r.1 (by omega), ?_⟩
        have := natEnc_length_mono (Nat.le_of_dvd hm1 hpm); omega
      have hpref_cost := listScan_scanEvenOddStep_pref_cost M par j u fx acc hW hLL (by dsimp only [par]; omega)
        (by dsimp only [par]; omega) hW2 hΔL
        hJL hUL hFX hAcc1 hAcc2 pref [] hpref_cond (fun _ h => by cases h) (by simp only [List.length_nil, add_zero]; omega)
      have hpref_res : listScanRev scanEvenOddStep (par, ((j, (u, fx)), (acc, []))) pref =
          ((par, ((j, (u, fx)), (acc, ps))), []) := by
        have h := listScanRev_scanEvenOddStep_pref par j u fx acc pref [] (fun r hr => (hpref_cond r hr).1)
        simpa [ps] using h
      set st1 : ScanEOState := (par, ((j, (u, fx)), (acc, ps)))
      have hpsL : (listBitEnc natEnc ps).length ≤ 3 * W ^ 2 := by
        have h1 := listBitEnc_length_le_mul natEnc (W := W) (fun p hp => by
          have := natEnc_length_mono (Nat.le_of_dvd hm1 (hps_pr p hp).2); omega)
        have h2 : ps.length * (2 * W + 2) ≤ 3 * W ^ 2 := by nlinarith only [hps_len, hW]
        omega
      have hSt1L : (scanEOStateEnc st1).length ≤ 110 * W + 3 * W ^ 2 := by
        rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]; dsimp only [st1, par]; omega
      have hSentL : (nat2Enc (2 * k + 1, 0)).length ≤ 8 * W := by
        rw [nat2Enc_length, natEnc_length_zero]; dsimp only; have := hkey_L (2 * k + 1) h2k1_le; omega
      have hOdd := tmScanEvenOddStep_cost_odd M (st1, (2 * k + 1, 0)) hW hL hT (by dsimp only [st1, par]; omega) hW2 hΔL hJL hUL hFX
        hv hmL hXL hps_len hps_nd hps_pr hAccBd (hkey_L (2 * k + 1) h2k1_le) rfl
      set fx1 := if decide (u = 0) = true then logApprox L T (j * W₂ - 1) else fx
      have hFX1 : (natEnc fx1).length ≤ 4 * W := by
        dsimp only [fx1]
        split_ifs
        · have := natEnc_logApprox_le (L := L) (T := T) (x := j * W₂ - 1) hW (by omega) (by omega); omega
        · exact hFX
      set acc' := evalAtM L T n W₂ Δ₀ j u fx1 ps acc
      have hAcc'Add : acc'.1 + acc'.2 ≤ acc.1 + acc.2 + 2 ^ ps.length := by
        dsimp only [acc', evalAtM]
        simp only [hv, ↓reduceIte]
        have hadd := evalDivsCorr_add_le (L := L) (T := T) (n := n) (Δ₀ := Δ₀) (u := u) (fx := fx1) (m := m)
          (expandSqfreeDivs (ps.map (fun p => (p, logApprox L T p)))) acc
        rw [expandSqfreeDivs_length, List.length_map] at hadd; exact hadd
      have hAcc'Bd : acc'.1 + acc'.2 ≤ (2 * n + 2) ^ 2 := le_trans hAcc'Add hAccBd
      have hAcc'1 : (natEnc acc'.1).length ≤ 4 * W :=
        natEnc_le_4W_of_le_sq hW (by omega) (le_trans (Nat.le_add_right _ _) hAcc'Bd)
      have hAcc'2 : (natEnc acc'.2).length ≤ 4 * W :=
        natEnc_le_4W_of_le_sq hW (by omega) (le_trans (Nat.le_add_left _ _) hAcc'Bd)
      have hAcc'L : (nat2Enc acc').length ≤ 13 * W := by rw [nat2Enc_length]; omega
      have hStepSent : scanEvenOddStep (st1, (2 * k + 1, 0)) =
          if decide (u + 1 ≤ Δ₀ + Δ₀) = true then
            ([], (par, ((j, (u + 1, fx1)), (acc', []))))
          else
            ([acc'], (par, ((j + 1, (0, 0)), ((0, 0), [])))) := by
        unfold scanEvenOddStep; dsimp only [st1, par, fx1, acc']; simp only [decide_true, ↓reduceIte]
      have hτ_le_Tmax : τ + 1 ≤ Tmax := hTmax j u hj1 hjJ hu
      -- Split on whether `u + 1 < span` (same `j`) or `u + 1 = span` (next `j`)
      have hS_split : S = pref ++ [(2 * k + 1, 0)] ++ rest := by rw [hS_eq]; simp
      have hS_len : S.length = pref.length + 1 + rest.length := by rw [hS_eq, List.length_append, List.length_cons]; omega
      rw [hS_eq, listScanTime_append, hpref_res]
      have hsp_app := listScanSpace_append scanEOStateEnc nat2Enc nat2Enc scanEvenOddStep (tmScanEvenOddStep M).spaceOf
        pref ((2 * k + 1, 0) :: rest) (par, ((j, (u, fx)), (acc, [])))
      rw [hpref_res] at hsp_app
      have hrev_app : listScanRev scanEvenOddStep (par, ((j, (u, fx)), (acc, []))) (pref ++ (2 * k + 1, 0) :: rest) =
          listScanRev scanEvenOddStep st1 ((2 * k + 1, 0) :: rest) := by
        rw [listScanRev_append, hpref_res]; dsimp only; rw [List.append_nil]
      rw [hrev_app]
      by_cases hu_next : u + 1 < span
      · have hdec_u : decide (u + 1 ≤ Δ₀ + Δ₀) = true := decide_eq_true (by dsimp only [span] at hu_next; omega)
        have hstep_u : scanEvenOddStep (st1, (2 * k + 1, 0)) = ([], (par, ((j, (u + 1, fx1)), (acc', [])))) := by
          rw [hStepSent, hdec_u]; simp only [↓reduceIte]
        have hU1L : (natEnc (u + 1)).length ≤ 2 * W := by
          have := natEnc_length_add_le u 1; rw [natEnc_length_one] at this; omega
        have hSt2L : (scanEOStateEnc (par, ((j, (u + 1, fx1)), (acc', [])))).length ≤ 115 * W := by
          rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]
          have h0 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
          dsimp only [par]; rw [h0]; omega
        have hNilL : (listBitEnc nat2Enc ([] : List (ℕ × ℕ))).length = 0 := rfl
        have hAcc'U : acc'.1 + acc'.2 ≤ (u + 1) * (2 * n) := by
          have h1 : 2 ^ ps.length ≤ 2 * n := le_trans h2ps_le_τ (le_trans hτ_le_m hm2n)
          nlinarith only [hAcc'Add, hAccU, h1]
        have hih := ih j (u + 1) fx1 acc' rest
          (fun hrem0 => by
            have hk_eq : k + 1 = J * span := by omega
            rw [hk_eq] at hrest_valid
            exact ⟨validEOSuffix_nil_of_end hrest_valid, by omega⟩)
          (fun hrempos => by
            refine ⟨hj1, hjJ, hu_next, by omega, hFX1, hAcc'U, ?_⟩
            have : (j - 1) * span + (u + 1) = k + 1 := by omega
            rwa [this])
        simp only [listScanTime, listScanRev, hstep_u, hNilL, List.append_nil]
        refine ⟨?_, ?_, hih.2.2.1, hih.2.2.2⟩
        · have hτ_step : τSumRem W₂ Δ₀ (rem' + 1) j u = (τ + 1) + τSumRem W₂ Δ₀ rem' j (u + 1) := by
            conv_lhs => unfold τSumRem
            dsimp only [span] at hu_next; simp only [hu_next, ↓reduceIte, τ, m]
          rw [hτ_step, List.length_append, List.length_cons]
          have h1 : 2 * (tmScanEvenOddStep M).timeOf (st1, (2 * k + 1, 0)) +
              18 * (scanEOStateEnc st1).length + 12 * (nat2Enc (2 * k + 1, 0)).length +
              16 * 0 + 12 * (scanEOStateEnc (par, ((j, (u + 1, fx1)), (acc', [])))).length + 50 ≤
              2 * 10 ^ 32 * (τ + 1) * U := by
            have hOdd1 : (tmScanEvenOddStep M).timeOf (st1, (2 * k + 1, 0)) ≤ 5 * 10 ^ 31 * (τ + 1) * U := hOdd.1
            have hW2_τU : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
            nlinarith only [hOdd1, hSt1L, hSentL, hSt2L, hW2_τU, hW_W2, hW]
          have h2 : 7 * 10 ^ 7 * (pref.length + (rest.length + 1)) * W ^ 2 =
              7 * 10 ^ 7 * pref.length * W ^ 2 + 7 * 10 ^ 7 * W ^ 2 + 7 * 10 ^ 7 * rest.length * W ^ 2 := by ring
          have h3 : 2 * 10 ^ 32 * (τ + 1 + τSumRem W₂ Δ₀ rem' j (u + 1)) * U =
              2 * 10 ^ 32 * (τ + 1) * U + 2 * 10 ^ 32 * τSumRem W₂ Δ₀ rem' j (u + 1) * U := by ring
          nlinarith only [hpref_cost.1, h1, hih.1, h2, h3]
        · refine le_trans hsp_app (max_le ?_ ?_)
          · have : 0 ≤ 6 * 10 ^ 4 * (Tmax + 1) * W := Nat.zero_le _
            dsimp only [MS]; nlinarith only [hpref_cost.2, hW_W2, hW, this, Nat.zero_le (mulSpace M (10 * W + 60))]
          · simp only [listScanSpace, hstep_u, hNilL]
            refine max_le (max_le ?_ ?_) hih.2.1
            · have hmul : 5 * 10 ^ 4 * (τ + 1) * W ≤ 6 * 10 ^ 4 * (Tmax + 1) * W :=
                Nat.mul_le_mul_right W (by omega)
              dsimp only [MS] at hOdd ⊢
              linarith [hOdd.2, hmul, Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW]
            · have : 0 ≤ 6 * 10 ^ 4 * (Tmax + 1) * W := Nat.zero_le _
              dsimp only [MS]; nlinarith only [hSt1L, hSentL, hSt2L, hW_W2, hW, this, Nat.zero_le (mulSpace M (10 * W + 60))]
      · have hdec_u : decide (u + 1 ≤ Δ₀ + Δ₀) = false := decide_eq_false (by dsimp only [span] at hu_next; omega)
        have hstep_j : scanEvenOddStep (st1, (2 * k + 1, 0)) = ([acc'], (par, ((j + 1, (0, 0)), ((0, 0), [])))) := by
          rw [hStepSent, hdec_u]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hJ1L : (natEnc (j + 1)).length ≤ 2 * W := by
          have := natEnc_length_add_le j 1; rw [natEnc_length_one] at this; omega
        have hSt2L : (scanEOStateEnc (par, ((j + 1, (0, 0)), ((0, 0), [])))).length ≤ 80 * W := by
          rw [scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length]
          have h0 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
          dsimp only [par]; rw [h0, natEnc_length_zero]; omega
        have hOut1L : (listBitEnc nat2Enc [acc']).length ≤ 30 * W := by
          rw [listBitEnc_cons_length]; change 2 * (nat2Enc acc').length + 2 + 0 ≤ 30 * W; omega
        have hk1_eq : k + 1 = j * span := by
          have hu_eq : u + 1 = span := by omega
          calc k + 1 = (j - 1) * span + (u + 1) := by omega
            _ = (j - 1) * span + span := by rw [hu_eq]
            _ = (j - 1 + 1) * span := by ring
            _ = j * span := by congr 1; omega
        have hih := ih (j + 1) 0 0 (0, 0) rest
          (fun hrem0 => by
            have hk_end : k + 1 = J * span := by omega
            rw [hk_end] at hrest_valid
            exact ⟨validEOSuffix_nil_of_end hrest_valid, by omega⟩)
          (fun hrempos => by
            have hj1_le : j + 1 ≤ J := by
              by_contra hgt
              have hjeq : j = J := by omega
              have : k + 1 = J * span := by rw [hk1_eq, hjeq]
              omega
            refine ⟨by omega, hj1_le, by dsimp only [span]; omega, ?_,
              by rw [natEnc_length_zero]; omega, by simp, ?_⟩
            · have : (j + 1 - 1) * span + 0 + rem' = k + 1 + rem' := by rw [hk1_eq]; simp
              dsimp only [k, J, span] at this hrem ⊢; omega
            · have : (j + 1 - 1) * span + 0 = k + 1 := by rw [hk1_eq]; simp
              rwa [this])
        simp only [listScanTime, listScanRev, hstep_j]
        refine ⟨?_, ?_, ?_, hih.2.2.2⟩
        · have hτ_step : τSumRem W₂ Δ₀ (rem' + 1) j u = (τ + 1) + τSumRem W₂ Δ₀ rem' (j + 1) 0 := by
            conv_lhs => unfold τSumRem
            dsimp only [span] at hu_next; simp only [hu_next, ↓reduceIte, τ, m]
          rw [hτ_step, List.length_append, List.length_cons]
          have h1 : 2 * (tmScanEvenOddStep M).timeOf (st1, (2 * k + 1, 0)) +
              18 * (scanEOStateEnc st1).length + 12 * (nat2Enc (2 * k + 1, 0)).length +
              16 * (listBitEnc nat2Enc [acc']).length + 12 * (scanEOStateEnc (par, ((j + 1, (0, 0)), ((0, 0), [])))).length + 50 ≤
              2 * 10 ^ 32 * (τ + 1) * U := by
            have hOdd1 : (tmScanEvenOddStep M).timeOf (st1, (2 * k + 1, 0)) ≤ 5 * 10 ^ 31 * (τ + 1) * U := hOdd.1
            have hW2_τU : W ^ 2 ≤ (τ + 1) * U := le_trans hW2_U (Nat.le_mul_of_pos_left U (by omega))
            nlinarith only [hOdd1, hSt1L, hSentL, hOut1L, hSt2L, hW2_τU, hW_W2, hW]
          have h2 : 7 * 10 ^ 7 * (pref.length + (rest.length + 1)) * W ^ 2 =
              7 * 10 ^ 7 * pref.length * W ^ 2 + 7 * 10 ^ 7 * W ^ 2 + 7 * 10 ^ 7 * rest.length * W ^ 2 := by ring
          have h3 : 2 * 10 ^ 32 * (τ + 1 + τSumRem W₂ Δ₀ rem' (j + 1) 0) * U =
              2 * 10 ^ 32 * (τ + 1) * U + 2 * 10 ^ 32 * τSumRem W₂ Δ₀ rem' (j + 1) 0 * U := by ring
          nlinarith only [hpref_cost.1, h1, hih.1, h2, h3]
        · refine le_trans hsp_app (max_le ?_ ?_)
          · have : 0 ≤ 6 * 10 ^ 4 * (Tmax + 1) * W := Nat.zero_le _
            dsimp only [MS]; nlinarith only [hpref_cost.2, hW_W2, hW, this, Nat.zero_le (mulSpace M (10 * W + 60))]
          · simp only [listScanSpace, hstep_j]
            refine max_le (max_le ?_ ?_) hih.2.1
            · have hmul : 5 * 10 ^ 4 * (τ + 1) * W ≤ 6 * 10 ^ 4 * (Tmax + 1) * W :=
                Nat.mul_le_mul_right W (by omega)
              dsimp only [MS] at hOdd ⊢
              linarith [hOdd.2, hmul, Nat.zero_le (mulSpace M (10 * W + 60)), hW_W2, hW]
            · have : 0 ≤ 6 * 10 ^ 4 * (Tmax + 1) * W := Nat.zero_le _
              dsimp only [MS]; nlinarith only [hSt1L, hSentL, hOut1L, hSt2L, hW_W2, hW, this, Nat.zero_le (mulSpace M (10 * W + 60))]
        · intro p hp
          rw [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp1 | rfl
          · exact hih.2.2.1 p hp1
          · exact hAcc'Bd

private def scanEOInitPairFn (a : ScanEOParams × List (ℕ × ℕ)) : ScanEOState × List (ℕ × ℕ) :=
  (scanEOInit a.1.1.1 a.1.1.2.1 a.1.1.2.2 a.1.2.1 a.1.2.2, a.2)

private noncomputable def tmScanEOInitPair :
    TM2Spec (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc)) (pairBitEnc scanEOStateEnc (listBitEnc nat2Enc))
      scanEOInitPairFn :=
  let mPar := TM2Spec.fst scanEOParamsEnc (listBitEnc nat2Enc)
  let mS := TM2Spec.snd scanEOParamsEnc (listBitEnc nat2Enc)
  let mDyn0 := TM2Spec.const (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc)) scanEODynEnc
    ((1, (0, 0)), ((0, 0), []))
  let m := TM2Spec.pair (TM2Spec.pair mPar mDyn0) mS
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanEOInitPair_cost (a : ScanEOParams × List (ℕ × ℕ)) {W L_S : ℕ} (hW : 4 ≤ W)
    (hPar : (scanEOParamsEnc a.1).length ≤ 25 * W)
    (hSL : (listBitEnc nat2Enc a.2).length ≤ L_S) :
    tmScanEOInitPair.timeOf a ≤ 2 * 10 ^ 4 * (W + L_S) ∧
    tmScanEOInitPair.spaceOf a ≤ 2500 * (W + L_S) := by
  have hDyn0L : (scanEODynEnc ((1, (0, 0)), ((0, 0), []))).length ≤ 20 := by
    rw [scanEODynEnc_length, natEnc_length_one, natEnc_length_zero]
    have h0 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
    rw [h0]
  have hInL : (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc) a).length ≤ 55 * W + L_S := by
    rw [pairBitEnc_length]; omega
  have hSt0L : (scanEOStateEnc (a.1, ((1, (0, 0)), ((0, 0), [])))).length ≤ 60 * W := by
    rw [scanEOStateEnc, pairBitEnc_length]; dsimp only; omega
  have hPar0 := fst_cost scanEOParamsEnc (listBitEnc nat2Enc) a (l := 30 * W + L_S) (by omega)
  have hS0 := snd_cost scanEOParamsEnc (listBitEnc nat2Enc) a (l := 30 * W + L_S) (by omega)
  have hD0 := const_cost (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc)) scanEODynEnc ((1, (0, 0)), ((0, 0), [])) a
    (l := 65 * W + L_S) (by omega)
  have hSt := pair_cost _ _ a hPar0 hD0 (l := 90 * W + L_S) (by omega)
    (t := 6000 * (W + L_S)) (by omega) (s := 1200 * (W + L_S)) (by omega) (by omega)
  dsimp only [tmScanEOInitPair, TM2Spec.weaken]
  exact pair_cost _ _ a hSt hS0 (l := 125 * W + 2 * L_S)
    (by dsimp only [scanEOStateEnc] at *; omega)
    (t := 2 * 10 ^ 4 * (W + L_S)) (by omega) (s := 2500 * (W + L_S)) (by omega) (by omega)

attribute [irreducible] tmScanEOInitPair

private def scanEvenOddFn (a : ScanEOParams × List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (listScanRev scanEvenOddStep (scanEOInit a.1.1.1 a.1.1.2.1 a.1.1.2.2 a.1.2.1 a.1.2.2) a.2).2.reverse

private noncomputable def tmScanEvenOdd (M : MulSpec) :
    TM2Spec (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc)) (listBitEnc nat2Enc) scanEvenOddFn :=
  let mScan := TM2Spec.comp tmScanEOInitPair (tmListScanStream (tmScanEvenOddStep M))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd scanEOStateEnc (listBitEnc nat2Enc))
  let m := TM2Spec.comp mOut (tmListReverse nat2Enc)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanEvenOdd_cost (M : MulSpec) (L T n W₂ z₀ Δ₀ W : ℕ) (S : List (ℕ × ℕ))
    (hW : 4 ≤ W) (h2Δ : 2 * Δ₀ + 1 < W₂) (hΔn : Δ₀ ≤ n)
    (hL : L + 1 ≤ W) (hT : (natEnc T).length + 1 ≤ W)
    (hn : (natEnc n).length + 2 ≤ W) (hW2 : (natEnc W₂).length ≤ W)
    (hS : ValidEOSuffix n W₂ z₀ Δ₀ 0 S)
    (hSL : (listBitEnc nat2Enc S).length ≤ 18 * S.length * W) :
    let par : ScanEOParams := ((L, (T, n)), (W₂, Δ₀))
    let J := n / W₂
    let span := 2 * Δ₀ + 1
    let Sq := Nat.sqrt (2 * n) + 1
    let D_E := 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
    let U := W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)
    let MS := mulSpace M (10 * W + 60)
    (tmScanEvenOdd M).timeOf (par, S) ≤
      2 * 10 ^ 9 * (S.length + 1) * W ^ 2 + 6 * 10 ^ 33 * (D_E + 1) * U ∧
    (tmScanEvenOdd M).spaceOf (par, S) ≤
      10 ^ 6 * MS + 10 ^ 12 * W ^ 2 + 10 ^ 5 * (S.length + D_E + 1) * W := by
  dsimp only
  set par : ScanEOParams := ((L, (T, n)), (W₂, Δ₀))
  set J := n / W₂
  set span := 2 * Δ₀ + 1
  set Sq := Nat.sqrt (2 * n) + 1
  set D_E := 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 2 * (M0 + W ^ 2)
  set MS := mulSpace M (10 * W + 60)
  set SW := S.length * W
  set DEW := D_E * W
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U]; nlinarith only [h1]
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hΔL : (natEnc Δ₀).length ≤ W := le_trans (natEnc_length_mono hΔn) (by omega)
  have hParL : (scanEOParamsEnc par).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; dsimp only [par]; omega
  have hSL' : (listBitEnc nat2Enc S).length ≤ 18 * SW := by
    have : 18 * S.length * W = 18 * SW := by dsimp only [SW]; ring
    omega
  have hTmax : ∀ j' u', 1 ≤ j' → j' ≤ J → u' < span → (mOfJU W₂ Δ₀ j' u').divisors.card + 1 ≤ D_E + 1 := by
    intro j' u' hj1 hjJ hu'
    have hD := sum_divisors_E_le n W₂ Δ₀ (by omega); dsimp only at hD
    have hterm : (if validM n W₂ Δ₀ j' u' = true then (mOfJU W₂ Δ₀ j' u').divisors.card else 0) ≤
        ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range span,
          (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0) := by
      have h1 : (if validM n W₂ Δ₀ j' u' = true then (mOfJU W₂ Δ₀ j' u').divisors.card else 0) ≤
          ∑ u ∈ Finset.range span,
            (if validM n W₂ Δ₀ j' u = true then (mOfJU W₂ Δ₀ j' u).divisors.card else 0) :=
        Finset.single_le_sum (f := fun u => if validM n W₂ Δ₀ j' u = true then (mOfJU W₂ Δ₀ j' u).divisors.card else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hu')
      have h2 := Finset.single_le_sum
        (f := fun j => ∑ u ∈ Finset.range span, if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hj1, hjJ⟩)
      exact le_trans h1 h2
    have hv := validM_of_bounds h2Δ hΔn hj1 hjJ hu'
    simp only [hv, ↓reduceIte] at hterm
    dsimp only [D_E, J, span, Sq] at hterm hD ⊢; omega
  have hInitStL : (scanEOStateEnc (scanEOInit L T n W₂ Δ₀)).length ≤ 100 * W := by
    rw [scanEOInit, scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length,
        natEnc_length_one, natEnc_length_zero]
    have h0 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
    dsimp only; rw [h0]; omega
  have hSuff := listScan_scanEvenOddStep_suffix_cost M hW h2Δ hΔn hL hT hn hW2 hTmax
    (J * span) 1 0 0 (0, 0) S
    (fun h0 => by
      have hS0 : S = [] := validEOSuffix_nil_of_end (by
        have h0' : (n / W₂) * (2 * Δ₀ + 1) = 0 := h0
        rw [h0']; exact hS)
      exact ⟨hS0, by have := hInitStL; dsimp only [scanEOInit] at this; omega⟩)
    (fun hpos => by
      have hJpos : 1 ≤ J := by
        rcases Nat.eq_zero_or_pos J with hJ0 | hJp
        · rw [hJ0, zero_mul] at hpos; omega
        · exact hJp
      exact ⟨le_rfl, hJpos, by omega, by simp [J, span],
        by rw [natEnc_length_zero]; omega, by simp, by simpa using hS⟩)
  set res := listScanRev scanEvenOddStep (scanEOInit L T n W₂ Δ₀) S
  have hOutLen_le : res.2.length ≤ D_E := by
    have hspec : res.2.reverse.length = J := by
      cases hJ0 : J with
      | zero =>
          have hS0 : S = [] := validEOSuffix_nil_of_end (by
            have h0' : (n / W₂) * (2 * Δ₀ + 1) = 0 := by rw [show n / W₂ = 0 from hJ0, zero_mul]
            rw [h0']; exact hS)
          simp [res, hS0, listScanRev]
      | succ J' =>
          have hrem_pos : 0 < (J' + 1) * span := Nat.mul_pos (Nat.succ_pos _) (by dsimp only [span]; omega)
          have hJ_eq : n / W₂ = J' + 1 := hJ0
          have hJpos : 1 ≤ n / W₂ := by omega
          have hs := (listScanRev_scanEvenOddStep_spec (L := L) (T := T) (z₀ := z₀) h2Δ ((J' + 1) * span) 1 0 0 (0, 0) S
            (fun h => by omega)
            (fun _ => ⟨le_rfl, hJpos, by omega,
              by simp [hJ_eq, span]; ring, fun h => by omega, by simpa using hS⟩)).2 hrem_pos
          have hlen := hs.2.1
          change res.2.reverse.length = n / W₂ + 1 - 1 at hlen
          omega
    have hW2_div : 1 ≤ W₂.divisors.card := Finset.one_le_card.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd W₂, by omega⟩⟩
    have h1 : J ≤ Sq + J * (Nat.log 2 Sq + 1) := by
      have := Nat.le_mul_of_pos_right J (show 0 < Nat.log 2 Sq + 1 by omega); omega
    have h2 : 1 ≤ 2 * span * W₂.divisors.card := by
      have : 1 ≤ 2 * span := by dsimp only [span]; omega
      nlinarith only [this, hW2_div]
    rw [List.length_reverse] at hspec
    calc res.2.length = J := hspec
      _ ≤ 1 * (Sq + J * (Nat.log 2 Sq + 1)) := by omega
      _ ≤ 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1)) := Nat.mul_le_mul_right _ h2
  have hOutBits : (listBitEnc nat2Enc res.2).length ≤ 28 * DEW := by
    have hmem : ∀ p ∈ res.2, (nat2Enc p).length ≤ 13 * W := fun p hp => by
      have hbd := hSuff.2.2.1 p hp
      have h1 : (natEnc p.1).length ≤ 4 * W :=
        natEnc_le_4W_of_le_sq hW (by omega) (le_trans (Nat.le_add_right _ _) hbd)
      have h2 : (natEnc p.2).length ≤ 4 * W :=
        natEnc_le_4W_of_le_sq hW (by omega) (le_trans (Nat.le_add_left _ _) hbd)
      rw [nat2Enc_length]; omega
    have h1 := listBitEnc_length_le_mul nat2Enc hmem
    have h2 : res.2.length * (2 * (13 * W) + 2) ≤ 28 * DEW := by
      calc res.2.length * (2 * (13 * W) + 2) ≤ res.2.length * (28 * W) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ D_E * (28 * W) := Nat.mul_le_mul_right _ hOutLen_le
        _ = 28 * DEW := by dsimp only [DEW]; ring
    omega
  have hτ_le : τSumRem W₂ Δ₀ (J * span) 1 0 ≤ 2 * D_E := by
    have h1 := τSumRem_full_le h2Δ hΔn; dsimp only at h1
    have h2 : 2 * D_E = 4 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1)) := by
      dsimp only [D_E, span, Sq, J]; ring
    have h3 : 3 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1)) ≤
        4 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    dsimp only [J, span, Sq] at h1 h2 h3 ⊢; omega
  have hInL : (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc) (par, S)).length ≤ 55 * W + 18 * SW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hInit := tmScanEOInitPair_cost (par, S) (W := W) (L_S := 18 * SW) hW hParL hSL'
  have hStream : (tmListScanStream (tmScanEvenOddStep M)).timeOf (scanEOInit L T n W₂ Δ₀, S) ≤
        10 ^ 8 * (S.length + 1) * W ^ 2 + 5 * 10 ^ 32 * (D_E + 1) * U ∧
      (tmListScanStream (tmScanEvenOddStep M)).spaceOf (scanEOInit L T n W₂ Δ₀, S) ≤
        7 * 10 ^ 5 * MS + 7 * 10 ^ 11 * W ^ 2 + 7 * 10 ^ 4 * (S.length + D_E + 1) * W := by
    have ht := tmListScanStream_timeOf_le (tmScanEvenOddStep M) (scanEOInit L T n W₂ Δ₀, S)
    have hs := tmListScanStream_spaceOf_le (tmScanEvenOddStep M) (scanEOInit L T n W₂ Δ₀, S)
    dsimp only at ht hs
    have hFinStL : (scanEOStateEnc res.1).length ≤ 120 * W + 3 * W ^ 2 := hSuff.2.2.2
    have hτU : 2 * 10 ^ 32 * τSumRem W₂ Δ₀ (J * span) 1 0 * U ≤ 4 * 10 ^ 32 * (D_E + 1) * U := by
      have : τSumRem W₂ Δ₀ (J * span) 1 0 ≤ 2 * (D_E + 1) := by omega
      calc 2 * 10 ^ 32 * τSumRem W₂ Δ₀ (J * span) 1 0 * U
          ≤ 2 * 10 ^ 32 * (2 * (D_E + 1)) * U := Nat.mul_le_mul_right U (Nat.mul_le_mul_left _ this)
        _ = 4 * 10 ^ 32 * (D_E + 1) * U := by ring
    constructor
    · have hSW : SW ≤ (S.length + 1) * W ^ 2 := by dsimp only [SW]; nlinarith only [hW_W2, hW]
      have hSLW2 : 7 * 10 ^ 7 * S.length * W ^ 2 ≤ 7 * 10 ^ 7 * (S.length + 1) * W ^ 2 := by nlinarith only [hW]
      have hW2_S : W ^ 2 ≤ (S.length + 1) * W ^ 2 := by nlinarith only [hW]
      have hSuff1 : listScanTime scanEOStateEnc nat2Enc nat2Enc scanEvenOddStep (tmScanEvenOddStep M).timeOf
          (scanEOInit L T n W₂ Δ₀) S ≤ 7 * 10 ^ 7 * S.length * W ^ 2 + 2 * 10 ^ 32 * τSumRem W₂ Δ₀ (J * span) 1 0 * U :=
        hSuff.1
      linarith [ht, hSuff1, hτU, hInitStL, hSL', hFinStL, hSW, hSLW2, hW2_S, hW_W2, hW]
    · have hTmax_s : 6 * 10 ^ 4 * (D_E + 1 + 1) * W = 6 * 10 ^ 4 * DEW + 12 * 10 ^ 4 * W := by dsimp only [DEW]; ring
      have h70k : 7 * 10 ^ 4 * (S.length + D_E + 1) * W = 7 * 10 ^ 4 * SW + 7 * 10 ^ 4 * DEW + 7 * 10 ^ 4 * W := by
        dsimp only [SW, DEW]; ring
      have hSuff2 : listScanSpace scanEOStateEnc nat2Enc nat2Enc scanEvenOddStep (tmScanEvenOddStep M).spaceOf
          (scanEOInit L T n W₂ Δ₀) S ≤ 6 * 10 ^ 5 * MS + 6 * 10 ^ 11 * W ^ 2 + 6 * 10 ^ 4 * (D_E + 1 + 1) * W :=
        hSuff.2.1
      dsimp only [MS] at hs hSuff2 ⊢
      linarith [hs, hSuff2, hInitStL, hSL', hFinStL, hOutBits, hTmax_s, h70k, hW_W2, hW,
        Nat.zero_le (mulSpace M (10 * W + 60)), Nat.zero_le SW, Nat.zero_le DEW]
  have hFinStL_outer : (scanEOStateEnc res.1).length ≤ 120 * W + 3 * W ^ 2 := hSuff.2.2.2
  have hResL : (pairBitEnc scanEOStateEnc (listBitEnc nat2Enc) res).length ≤ 250 * W + 6 * W ^ 2 + 28 * DEW := by
    rw [pairBitEnc_length]; omega
  have hMScan := comp_cost tmScanEOInitPair (tmListScanStream (tmScanEvenOddStep M)) (par, S) hInit hStream
    (l := 520 * W + 7 * W ^ 2 + 40 * SW + 30 * DEW)
    (by change (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc) (par, S)).length +
          (pairBitEnc scanEOStateEnc (listBitEnc nat2Enc) (scanEOInit L T n W₂ Δ₀, S)).length +
          (pairBitEnc scanEOStateEnc (listBitEnc nat2Enc) res).length + 1 ≤ _
        rw [pairBitEnc_length scanEOStateEnc (listBitEnc nat2Enc) (scanEOInit L T n W₂ Δ₀, S)]; dsimp only; omega)
    (t := 25 * 10 ^ 7 * (S.length + 1) * W ^ 2 + 12 * 10 ^ 32 * (D_E + 1) * U)
    (by have hSW : SW ≤ (S.length + 1) * W ^ 2 := by dsimp only [SW]; nlinarith only [hW_W2, hW]
        have hDEW : DEW ≤ (D_E + 1) * U := by
          calc DEW = D_E * W := rfl
            _ ≤ (D_E + 1) * W ^ 2 := by nlinarith only [hW_W2, hW]
            _ ≤ (D_E + 1) * U := Nat.mul_le_mul_left _ hW2_U
        have hW2_S : W ^ 2 ≤ (S.length + 1) * W ^ 2 := by nlinarith only [hW]
        nlinarith only [hSW, hDEW, hW2_S, hW_W2, hW])
    (s := 8 * 10 ^ 5 * MS + 8 * 10 ^ 11 * W ^ 2 + 8 * 10 ^ 4 * (S.length + D_E + 1) * W)
    (by have h80k : 8 * 10 ^ 4 * (S.length + D_E + 1) * W = 8 * 10 ^ 4 * SW + 8 * 10 ^ 4 * DEW + 8 * 10 ^ 4 * W := by
          dsimp only [SW, DEW]; ring
        dsimp only [MS]; linarith [h80k, hW_W2, hW, Nat.zero_le (mulSpace M (10 * W + 60)), Nat.zero_le SW, Nat.zero_le DEW])
    (by have h80k : 8 * 10 ^ 4 * (S.length + D_E + 1) * W = 8 * 10 ^ 4 * SW + 8 * 10 ^ 4 * DEW + 8 * 10 ^ 4 * W := by
          dsimp only [SW, DEW]; ring
        have h70k : 7 * 10 ^ 4 * (S.length + D_E + 1) * W = 7 * 10 ^ 4 * SW + 7 * 10 ^ 4 * DEW + 7 * 10 ^ 4 * W := by
          dsimp only [SW, DEW]; ring
        dsimp only [MS]; linarith [h80k, h70k, hW_W2, hW, Nat.zero_le (mulSpace M (10 * W + 60)), Nat.zero_le SW, Nat.zero_le DEW])
  have hSnd := snd_cost scanEOStateEnc (listBitEnc nat2Enc) res (l := 130 * W + 4 * W ^ 2 + 30 * DEW) (by omega)
  have hMOut := comp_cost _ (TM2Spec.snd scanEOStateEnc (listBitEnc nat2Enc)) (par, S) hMScan hSnd
    (l := 320 * W + 7 * W ^ 2 + 20 * SW + 60 * DEW)
    (by change (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc) (par, S)).length +
          (pairBitEnc scanEOStateEnc (listBitEnc nat2Enc) res).length +
          (listBitEnc nat2Enc res.2).length + 1 ≤ _; omega)
    (t := 6 * 10 ^ 8 * (S.length + 1) * W ^ 2 + 25 * 10 ^ 32 * (D_E + 1) * U)
    (by have hSW : SW ≤ (S.length + 1) * W ^ 2 := by dsimp only [SW]; nlinarith only [hW_W2, hW]
        have hDEW : DEW ≤ (D_E + 1) * U := by
          calc DEW = D_E * W := rfl
            _ ≤ (D_E + 1) * W ^ 2 := by nlinarith only [hW_W2, hW]
            _ ≤ (D_E + 1) * U := Nat.mul_le_mul_left _ hW2_U
        have hW2_S : W ^ 2 ≤ (S.length + 1) * W ^ 2 := by nlinarith only [hW]
        nlinarith only [hSW, hDEW, hW2_S, hW_W2, hW])
    (s := 9 * 10 ^ 5 * MS + 9 * 10 ^ 11 * W ^ 2 + 9 * 10 ^ 4 * (S.length + D_E + 1) * W)
    (by have h90k : 9 * 10 ^ 4 * (S.length + D_E + 1) * W = 9 * 10 ^ 4 * SW + 9 * 10 ^ 4 * DEW + 9 * 10 ^ 4 * W := by
          dsimp only [SW, DEW]; ring
        have h80k : 8 * 10 ^ 4 * (S.length + D_E + 1) * W = 8 * 10 ^ 4 * SW + 8 * 10 ^ 4 * DEW + 8 * 10 ^ 4 * W := by
          dsimp only [SW, DEW]; ring
        dsimp only [MS]; linarith [h90k, h80k, hW_W2, hW, Nat.zero_le (mulSpace M (10 * W + 60)), Nat.zero_le SW, Nat.zero_le DEW])
    (by have h90k : 9 * 10 ^ 4 * (S.length + D_E + 1) * W = 9 * 10 ^ 4 * SW + 9 * 10 ^ 4 * DEW + 9 * 10 ^ 4 * W := by
          dsimp only [SW, DEW]; ring
        dsimp only [MS]; linarith [h90k, hW_W2, hW, Nat.zero_le (mulSpace M (10 * W + 60)), Nat.zero_le SW, Nat.zero_le DEW])
  have hRev : (tmListReverse nat2Enc).timeOf res.2 ≤ 250 * DEW + 10 ∧
      (tmListReverse nat2Enc).spaceOf res.2 ≤ 100 * DEW + 10 := by
    have ht := tmListReverse_timeOf_le nat2Enc res.2
    have hs := tmListReverse_spaceOf_le nat2Enc res.2
    exact ⟨by omega, by omega⟩
  have hRevBits : (listBitEnc nat2Enc res.2.reverse).length ≤ 28 * DEW := by
    rw [listBitEnc_reverse_length]; exact hOutBits
  dsimp only [tmScanEvenOdd, TM2Spec.weaken]
  exact comp_cost _ (tmListReverse nat2Enc) (par, S) hMOut hRev
    (l := 60 * W + 20 * SW + 60 * DEW)
    (by change (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc) (par, S)).length +
          (listBitEnc nat2Enc res.2).length + (listBitEnc nat2Enc res.2.reverse).length + 1 ≤ _; omega)
    (t := 2 * 10 ^ 9 * (S.length + 1) * W ^ 2 + 6 * 10 ^ 33 * (D_E + 1) * U)
    (by have hSW : SW ≤ (S.length + 1) * W ^ 2 := by dsimp only [SW]; nlinarith only [hW_W2, hW]
        have hDEW : DEW ≤ (D_E + 1) * U := by
          calc DEW = D_E * W := rfl
            _ ≤ (D_E + 1) * W ^ 2 := by nlinarith only [hW_W2, hW]
            _ ≤ (D_E + 1) * U := Nat.mul_le_mul_left _ hW2_U
        have hW2_S : W ^ 2 ≤ (S.length + 1) * W ^ 2 := by nlinarith only [hW]
        nlinarith only [hSW, hDEW, hW2_S, hW_W2, hW])
    (s := 10 ^ 6 * MS + 10 ^ 12 * W ^ 2 + 10 ^ 5 * (S.length + D_E + 1) * W)
    (by have h100k : 10 ^ 5 * (S.length + D_E + 1) * W = 10 ^ 5 * SW + 10 ^ 5 * DEW + 10 ^ 5 * W := by
          dsimp only [SW, DEW]; ring
        have h90k : 9 * 10 ^ 4 * (S.length + D_E + 1) * W = 9 * 10 ^ 4 * SW + 9 * 10 ^ 4 * DEW + 9 * 10 ^ 4 * W := by
          dsimp only [SW, DEW]; ring
        dsimp only [MS]; linarith [h100k, h90k, hW_W2, hW, Nat.zero_le (mulSpace M (10 * W + 60)), Nat.zero_le SW, Nat.zero_le DEW])
    (by have h100k : 10 ^ 5 * (S.length + D_E + 1) * W = 10 ^ 5 * SW + 10 ^ 5 * DEW + 10 ^ 5 * W := by
          dsimp only [SW, DEW]; ring
        dsimp only [MS]; linarith [h100k, hW_W2, hW, Nat.zero_le (mulSpace M (10 * W + 60)), Nat.zero_le SW, Nat.zero_le DEW])

attribute [irreducible] tmScanEvenOdd

/-- Input type for `tmLocalCorrection`: `((L, (T, n)), ((W₂, Δ₀), primes))`. -/
abbrev LocalCorrIn := (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × List ℕ)

/-- Input encoding for `tmLocalCorrection`. -/
abbrev localCorrInEnc : LocalCorrIn → List Bool :=
  pairBitEnc nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))

private def localCorrPrepFn (a : LocalCorrIn) :
    ScanEOParams × ((ℕ × (ℕ × ℕ)) × List ℕ) :=
  ((a.1, a.2.1), ((a.1.2.2, a.2.1), a.2.2))

private noncomputable def tmLocalCorrPrep :
    TM2Spec localCorrInEnc
      (pairBitEnc scanEOParamsEnc (pairBitEnc nat3Enc (listBitEnc natEnc)))
      localCorrPrepFn :=
  let mN1 := TM2Spec.fst nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))
  let mN := TM2Spec.comp mN1 tm3_3
  let mR := TM2Spec.snd nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc))
  let mWΔ := TM2Spec.comp mR (TM2Spec.fst nat2Enc (listBitEnc natEnc))
  let mPr := TM2Spec.comp mR (TM2Spec.snd nat2Enc (listBitEnc natEnc))
  let mPar := TM2Spec.pair mN1 mWΔ
  let mStage1 := TM2Spec.pair (TM2Spec.pair mN mWΔ) mPr
  let m := TM2Spec.pair mPar mStage1
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLocalCorrPrep_cost (a : LocalCorrIn) {W : ℕ} (hW : 4 ≤ W)
    (hL : (natEnc a.1.1).length ≤ W) (hT : (natEnc a.1.2.1).length ≤ W)
    (hn : (natEnc a.1.2.2).length ≤ W) (hW2 : (natEnc a.2.1.1).length ≤ W)
    (hΔ : (natEnc a.2.1.2).length ≤ W)
    (hPrL : (listBitEnc natEnc a.2.2).length ≤ 3 * a.2.2.length * W) :
    tmLocalCorrPrep.timeOf a ≤ 2 * 10 ^ 5 * (a.2.2.length + 1) * W ∧
    tmLocalCorrPrep.spaceOf a ≤ 10 ^ 4 * (a.2.2.length + 1) * W := by
  set PW := a.2.2.length * W
  have hPrL' : (listBitEnc natEnc a.2.2).length ≤ 3 * PW := by
    have : 3 * a.2.2.length * W = 3 * PW := by dsimp only [PW]; ring
    omega
  have hN1L : (nat3Enc a.1).length ≤ 6 * W := by rw [nat3Enc_length]; omega
  have hWΔL : (nat2Enc a.2.1).length ≤ 4 * W := by rw [nat2Enc_length]; omega
  have hRL : (pairBitEnc nat2Enc (listBitEnc natEnc) a.2).length ≤ 10 * W + 3 * PW := by
    rw [pairBitEnc_length]; omega
  have hInL : (localCorrInEnc a).length ≤ 25 * W + 3 * PW := by
    rw [localCorrInEnc, pairBitEnc_length]; omega
  have hParL : (scanEOParamsEnc (a.1, a.2.1)).length ≤ 20 * W := by
    rw [scanEOParamsEnc, pairBitEnc_length]; dsimp only; omega
  have hNWΔL : (nat3Enc (a.1.2.2, a.2.1)).length ≤ 7 * W := by
    rw [nat3Enc_length]; dsimp only; omega
  have hS1L : (pairBitEnc nat3Enc (listBitEnc natEnc) ((a.1.2.2, a.2.1), a.2.2)).length ≤ 16 * W + 3 * PW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hN1 := fst_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) a (l := 20 * W + 3 * PW)
    (by dsimp only [localCorrInEnc, nat3Enc, nat2Enc] at *; omega)
  have hR := snd_cost nat3Enc (pairBitEnc nat2Enc (listBitEnc natEnc)) a (l := 20 * W + 3 * PW)
    (by dsimp only [localCorrInEnc, nat3Enc, nat2Enc] at *; omega)
  have hN := comp_cost _ tm3_3 a hN1 (tm3_3_cost a.1 (W := 4 * W) (by omega)) (l := 40 * W + 4 * PW)
    (by dsimp only [localCorrInEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 7000 * W + 400 * PW) (by omega) (s := 1000 * W + 100 * PW) (by omega) (by omega)
  have hWΔ := comp_cost _ (TM2Spec.fst nat2Enc (listBitEnc natEnc)) a hR
    (fst_cost nat2Enc (listBitEnc natEnc) a.2 (l := 10 * W + 3 * PW) (by dsimp only [nat2Enc] at *; omega))
    (l := 45 * W + 7 * PW) (by dsimp only [localCorrInEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 2500 * W + 400 * PW) (by omega) (s := 500 * W + 100 * PW) (by omega) (by omega)
  have hPr := comp_cost _ (TM2Spec.snd nat2Enc (listBitEnc natEnc)) a hR
    (snd_cost nat2Enc (listBitEnc natEnc) a.2 (l := 10 * W + 3 * PW) (by dsimp only [nat2Enc] at *; omega))
    (l := 45 * W + 10 * PW) (by dsimp only [localCorrInEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 2500 * W + 450 * PW) (by omega) (s := 500 * W + 100 * PW) (by omega) (by omega)
  have hPar := pair_cost _ _ a hN1 hWΔ (l := 40 * W + 4 * PW)
    (by dsimp only [localCorrInEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 7000 * W + 1200 * PW) (by omega) (s := 1000 * W + 200 * PW) (by omega) (by omega)
  have hNWΔ := pair_cost _ _ a hN hWΔ (l := 35 * W + 4 * PW)
    (by dsimp only [localCorrInEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 25000 * W + 2000 * PW) (by omega) (s := 1500 * W + 200 * PW) (by omega) (by omega)
  have hS1 := pair_cost _ _ a hNWΔ hPr (l := 45 * W + 7 * PW)
    (by dsimp only [localCorrInEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 60000 * W + 6000 * PW) (by omega) (s := 2500 * W + 400 * PW) (by omega) (by omega)
  dsimp only [tmLocalCorrPrep, TM2Spec.weaken]
  have h200k : 2 * 10 ^ 5 * (a.2.2.length + 1) * W = 2 * 10 ^ 5 * PW + 2 * 10 ^ 5 * W := by dsimp only [PW]; ring
  have h10k : 10 ^ 4 * (a.2.2.length + 1) * W = 10 ^ 4 * PW + 10 ^ 4 * W := by dsimp only [PW]; ring
  exact pair_cost _ _ a hPar hS1 (l := 65 * W + 7 * PW)
    (by dsimp only [localCorrInEnc, scanEOParamsEnc, nat3Enc, nat2Enc] at *; omega)
    (t := 2 * 10 ^ 5 * (a.2.2.length + 1) * W) (by omega)
    (s := 10 ^ 4 * (a.2.2.length + 1) * W) (by omega) (by omega)

attribute [irreducible] tmLocalCorrPrep

private def localCorrPreFn (a : LocalCorrIn) : ScanEOParams × List (ℕ × ℕ) :=
  ((a.1, a.2.1), sortedEvenOddRecs a.1.2.2 a.2.1.1 a.2.1.2 a.2.2)

private noncomputable def tmLocalCorrPre (M : MulSpec) :
    TM2Spec localCorrInEnc (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc)) localCorrPreFn :=
  let mS12 := TM2Spec.pair
    (TM2Spec.fst scanEOParamsEnc (pairBitEnc nat3Enc (listBitEnc natEnc)))
    (TM2Spec.comp (TM2Spec.snd scanEOParamsEnc (pairBitEnc nat3Enc (listBitEnc natEnc))) (tmSortedEvenOddRecs M))
  let m := TM2Spec.comp tmLocalCorrPrep mS12
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- **Top-level `FinTM2` Local Correction Machine (`tmLocalCorrection`)**:
Given `((L, (T, n)), ((W₂, Δ₀), primes))`, runs Stages 1–3 (`tmSortedEvenOddRecs` followed by
`tmScanEvenOdd`) to emit `localCorrectionStream L T n W₂ Δ₀ primes`, whose `(j - 1)`-th entry
`(pos_j, neg_j)` satisfies `(pos_j : ℤ) - (neg_j : ℤ) = localCorrForJ L T n W₂ z₀ Δ₀ j`. -/
noncomputable def tmLocalCorrection (M : MulSpec) :
    TM2Spec localCorrInEnc (listBitEnc nat2Enc)
      (fun a => localCorrectionStream a.1.1 a.1.2.1 a.1.2.2 a.2.1.1 a.2.1.2 a.2.2) :=
  let m := TM2Spec.comp (tmLocalCorrPre M) (tmScanEvenOdd M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

set_option maxHeartbeats 400000 in
/-- **Top-level Time and Space Bounds for `tmLocalCorrection`** (Section 5 of `Paper/main.tex`). -/
theorem tmLocalCorrection_cost (M : MulSpec) (a : LocalCorrIn) {z₀ W : ℕ}
    (hW : 4 ≤ W) (h2Δ : 2 * a.2.1.2 + 1 < a.2.1.1) (hΔn : a.2.1.2 ≤ a.1.2.2)
    (hz : z₀ ≤ a.1.2.2) (hnodup : a.2.2.Nodup)
    (hpr_iff : ∀ p, p ∈ a.2.2 ↔ p.Prime ∧ p ≤ z₀)
    (hL : a.1.1 + 1 ≤ W) (hT : (natEnc a.1.2.1).length + 1 ≤ W)
    (hn : (natEnc a.1.2.2).length + 2 ≤ W) (hW2 : (natEnc a.2.1.1).length ≤ W) :
    let n := a.1.2.2; let W₂ := a.2.1.1; let Δ₀ := a.2.1.2; let primes := a.2.2
    let J := n / W₂
    let span := 2 * Δ₀ + 1
    let Sq := Nat.sqrt (2 * n) + 1
    let D_E := 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
    (tmLocalCorrection M).timeOf a ≤
      10 ^ 35 * ((primes.length + 1) * (span + 1) + D_E + 1) * W ^ 2 *
        (mulTimeBound M (200 * W + 400) + W ^ 2) +
      2 * 10 ^ 15 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W ∧
    (tmLocalCorrection M).spaceOf a ≤
      3 * 10 ^ 6 * mulSpace M (200 * W + 400) + 3 * 10 ^ 12 * W ^ 2 +
      5 * 10 ^ 5 * (primes.length + span + D_E + 1) * W := by
  rcases a with ⟨⟨L, ⟨T, n⟩⟩, ⟨⟨W₂, Δ₀⟩, primes⟩⟩
  dsimp only at h2Δ hΔn hz hnodup hpr_iff hL hT hn hW2 ⊢
  set inp : LocalCorrIn := ((L, (T, n)), ((W₂, Δ₀), primes))
  set par : ScanEOParams := ((L, (T, n)), (W₂, Δ₀))
  set J := n / W₂
  set span := 2 * Δ₀ + 1
  set Sq := Nat.sqrt (2 * n) + 1
  set D_E := 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
  set M_all := mulTimeBound M (200 * W + 400)
  set MS_all := mulSpace M (200 * W + 400)
  set U_all := W ^ 2 * (M_all + W ^ 2)
  set S := sortedEvenOddRecs n W₂ Δ₀ primes
  set R := S.length
  set PW := primes.length * W
  set SW := span * W
  set DEW := D_E * W
  have hW_W2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW2_U : W ^ 2 ≤ U_all := by
    have h1 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    dsimp only [U_all]; nlinarith only [h1]
  have hW_U : W ≤ U_all := le_trans hW_W2 hW2_U
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hΔL : (natEnc Δ₀).length ≤ W := le_trans (natEnc_length_mono hΔn) (by omega)
  have hpr : ∀ p ∈ primes, p.Prime := fun p hp => (hpr_iff p).mp hp |>.1
  have hpLe : ∀ p ∈ primes, p ≤ n := fun p hp => le_trans ((hpr_iff p).mp hp).2 hz
  have hpW : ∀ p ∈ primes, (natEnc p).length ≤ W := fun p hp =>
    le_trans (natEnc_length_mono (hpLe p hp)) (by omega)
  have hPrL : (listBitEnc natEnc primes).length ≤ 3 * primes.length * W := by
    calc (listBitEnc natEnc primes).length ≤ primes.length * (2 * W + 2) := listBitEnc_length_le_mul natEnc hpW
      _ ≤ primes.length * (3 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * primes.length * W := by ring
  have hPrL' : (listBitEnc natEnc primes).length ≤ 3 * PW := by
    have : 3 * primes.length * W = 3 * PW := by dsimp only [PW]; ring
    omega
  have hR_le_3DE : R ≤ 3 * D_E := by
    have h1 := sortedEvenOddRecs_length_le (n := n) (W₂ := W₂) (Δ₀ := Δ₀) (primes := primes) h2Δ hΔn hnodup hpr
    dsimp only at h1
    have h2 : 3 * D_E = 6 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1)) := by
      dsimp only [D_E, span, Sq, J]; ring
    have h3 : 3 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1)) ≤
        6 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    dsimp only [R, S, J, span, Sq] at h1 h2 h3 ⊢; omega
  have hValidS : ValidEOSuffix n W₂ z₀ Δ₀ 0 S := validEOSuffix_zero h2Δ hnodup hpr_iff
  have hS_bits : (listBitEnc nat2Enc S).length ≤ 18 * R * W := by
    have hmem : ∀ r ∈ S, (nat2Enc r).length ≤ 8 * W := fun r hr => by
      have hspec := (hValidS.2.2 r).mp hr
      have hJle : J ≤ n := Nat.div_le_self n W₂
      have hsp_le : span ≤ 2 * n + 1 := by dsimp only [span]; omega
      have h2n_L : (natEnc (2 * n)).length ≤ (natEnc n).length + 1 := by
        have hadd := natEnc_length_add_le n n
        have h2n_eq : 2 * n = n + n := by ring
        rw [h2n_eq]; omega
      have hspL : (natEnc span).length ≤ (natEnc n).length + 2 := by
        have := natEnc_length_mono hsp_le
        have := natEnc_length_add_le (2 * n) 1; rw [natEnc_length_one] at this; omega
      have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
      have hkey_le : ∀ x ≤ 2 * (J * span), (natEnc x).length ≤ 3 * W := fun x hx => by
        have := natEnc_length_mono hx; have := natEnc_length_mul_le 2 (J * span)
        have := natEnc_length_mul_le J span; have := natEnc_length_mono hJle; omega
      rcases hspec with ⟨k', p, rfl, _, hp, hpz, j', u', hj1, hjJ, hu', rfl, _⟩ | ⟨k', _, hklt, rfl⟩
      · have hlt : (j' - 1) * span + u' < J * span := by
          have hjm : j' - 1 + 1 ≤ J := by omega
          calc (j' - 1) * span + u' < (j' - 1) * span + span := by omega
            _ = (j' - 1 + 1) * span := by ring
            _ ≤ J * span := Nat.mul_le_mul_right span hjm
        have h1 := hkey_le (2 * ((j' - 1) * span + u')) (by omega)
        have h2 : (natEnc p).length ≤ W := le_trans (natEnc_length_mono (le_trans hpz hz)) (by omega)
        rw [nat2Enc_length]; dsimp only [span] at h1 ⊢; omega
      · have h1 := hkey_le (2 * k' + 1) (by dsimp only [J, span]; omega)
        rw [nat2Enc_length, natEnc_length_zero]; dsimp only; omega
    calc (listBitEnc nat2Enc S).length ≤ R * (2 * (8 * W) + 2) := listBitEnc_length_le_mul nat2Enc hmem
      _ ≤ R * (18 * W) := Nat.mul_le_mul_left _ (by omega)
      _ = 18 * R * W := by ring
  have hS_bits_DE : (listBitEnc nat2Enc S).length ≤ 54 * DEW := by
    have : 18 * R * W ≤ 54 * DEW := by
      calc 18 * R * W ≤ 18 * (3 * D_E) * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 18 hR_le_3DE)
        _ = 54 * DEW := by dsimp only [DEW]; ring
    omega
  have hOut_bits : (listBitEnc nat2Enc (localCorrectionStream L T n W₂ Δ₀ primes)).length ≤ 28 * DEW := by
    have hspec := localCorrectionStream_spec (L := L) (T := T) (n := n) h2Δ hnodup hpr_iff
    have hJle_DE : J ≤ D_E := by
      have hW2_div : 1 ≤ W₂.divisors.card := Finset.one_le_card.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd W₂, by omega⟩⟩
      have h1 : J ≤ Sq + J * (Nat.log 2 Sq + 1) := by
        have := Nat.le_mul_of_pos_right J (show 0 < Nat.log 2 Sq + 1 by omega); omega
      have h2 : 1 ≤ 2 * span * W₂.divisors.card := by
        have : 1 ≤ 2 * span := by dsimp only [span]; omega
        nlinarith only [this, hW2_div]
      calc J ≤ 1 * (Sq + J * (Nat.log 2 Sq + 1)) := by omega
        _ ≤ 2 * span * W₂.divisors.card * (Sq + J * (Nat.log 2 Sq + 1)) := Nat.mul_le_mul_right _ h2
    -- Use the element bound from `listScan_scanEvenOddStep_suffix_cost`!
    have hTmax : ∀ j' u', 1 ≤ j' → j' ≤ J → u' < span → (mOfJU W₂ Δ₀ j' u').divisors.card + 1 ≤ D_E + 1 := by
      intro j' u' hj1 hjJ hu'
      have hD := sum_divisors_E_le n W₂ Δ₀ (by omega); dsimp only at hD
      have h1 : (if validM n W₂ Δ₀ j' u' = true then (mOfJU W₂ Δ₀ j' u').divisors.card else 0) ≤
          ∑ u ∈ Finset.range span, (if validM n W₂ Δ₀ j' u = true then (mOfJU W₂ Δ₀ j' u).divisors.card else 0) :=
        Finset.single_le_sum (f := fun u => if validM n W₂ Δ₀ j' u = true then (mOfJU W₂ Δ₀ j' u).divisors.card else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hu')
      have h2 := Finset.single_le_sum
        (f := fun j => ∑ u ∈ Finset.range span, if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hj1, hjJ⟩)
      have hv := validM_of_bounds h2Δ hΔn hj1 hjJ hu'
      have hterm := le_trans h1 h2; simp only [hv, ↓reduceIte] at hterm
      dsimp only [D_E, J, span, Sq] at hterm hD ⊢; omega
    have hInitStL : (scanEOStateEnc (scanEOInit L T n W₂ Δ₀)).length ≤ 100 * W := by
      rw [scanEOInit, scanEOStateEnc, pairBitEnc_length, scanEOParamsEnc_length, scanEODynEnc_length,
          natEnc_length_one, natEnc_length_zero]
      have h0 : (listBitEnc natEnc ([] : List ℕ)).length = 0 := rfl
      dsimp only; rw [h0]; omega
    have hSuff := listScan_scanEvenOddStep_suffix_cost M hW h2Δ hΔn hL hT hn hW2 hTmax
      (J * span) 1 0 0 (0, 0) S
      (fun h0 => ⟨validEOSuffix_nil_of_end (by
        have h0' : (n / W₂) * (2 * Δ₀ + 1) = 0 := h0
        rw [h0']; exact hValidS),
        by dsimp only [scanEOInit] at hInitStL; omega⟩)
      (fun hpos => by
        have hJpos : 1 ≤ J := by
          rcases Nat.eq_zero_or_pos J with hJ0 | hJp
          · rw [hJ0, zero_mul] at hpos; omega
          · exact hJp
        exact ⟨le_rfl, hJpos, by omega, by simp [J, span],
          by rw [natEnc_length_zero]; omega, by simp, by simpa using hValidS⟩)
    have hmem : ∀ p ∈ localCorrectionStream L T n W₂ Δ₀ primes, (nat2Enc p).length ≤ 13 * W := fun p hp => by
      have hp' : p ∈ (listScanRev scanEvenOddStep (scanEOInit L T n W₂ Δ₀) S).2 := by
        unfold localCorrectionStream at hp; exact List.mem_reverse.mp hp
      have hbd := hSuff.2.2.1 p hp'
      have h1 : (natEnc p.1).length ≤ 4 * W :=
        natEnc_le_4W_of_le_sq hW (by omega) (le_trans (Nat.le_add_right _ _) hbd)
      have h2 : (natEnc p.2).length ≤ 4 * W :=
        natEnc_le_4W_of_le_sq hW (by omega) (le_trans (Nat.le_add_left _ _) hbd)
      rw [nat2Enc_length]; omega
    have h1 := listBitEnc_length_le_mul nat2Enc hmem
    rw [hspec.1] at h1
    calc (listBitEnc nat2Enc (localCorrectionStream L T n W₂ Δ₀ primes)).length
        ≤ J * (2 * (13 * W) + 2) := h1
      _ ≤ J * (28 * W) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ D_E * (28 * W) := Nat.mul_le_mul_right _ hJle_DE
      _ = 28 * DEW := by dsimp only [DEW]; ring
  have hParL : (scanEOParamsEnc par).length ≤ 25 * W := by rw [scanEOParamsEnc_length]; dsimp only [par]; omega
  have hInL : (localCorrInEnc inp).length ≤ 25 * W + 3 * PW := by
    rw [localCorrInEnc, pairBitEnc_length, nat3Enc_length, pairBitEnc_length, nat2Enc_length]; dsimp only [inp]; omega
  have hS1ArgL : (pairBitEnc nat3Enc (listBitEnc natEnc) ((n, (W₂, Δ₀)), primes)).length ≤ 16 * W + 3 * PW := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only; omega
  have hMid1L : (pairBitEnc scanEOParamsEnc (pairBitEnc nat3Enc (listBitEnc natEnc)) (localCorrPrepFn inp)).length ≤
      70 * W + 3 * PW := by
    rw [pairBitEnc_length]; dsimp only [localCorrPrepFn, inp]; dsimp only [par] at hParL; omega
  have hMid2L : (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc) (par, S)).length ≤ 55 * W + 54 * DEW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPrep0 := tmLocalCorrPrep_cost inp hW hLL (by dsimp only [inp]; omega) (by dsimp only [inp]; omega) hW2 hΔL hPrL
  have hPrep : tmLocalCorrPrep.timeOf inp ≤ 2 * 10 ^ 5 * (primes.length + 1) * W ∧
      tmLocalCorrPrep.spaceOf inp ≤ 10 ^ 4 * (primes.length + 1) * W := hPrep0
  -- Stage 1+2 cost (`tmSortedEvenOddRecs`)
  have hS12_0 := tmSortedEvenOddRecs_cost M ((n, (W₂, Δ₀)), primes) hpLe hpr
  dsimp only at hS12_0
  set W1 := (natEnc n).length + (natEnc W₂).length + (natEnc Δ₀).length + 6
  have hW1_le : W1 ≤ 3 * W + 6 := by dsimp only [W1]; omega
  have hW1_le_5W : W1 ≤ 5 * W := by omega
  have hM1_le : mulTimeBound M (64 * W1) ≤ M_all := mulTimeBound_mono M (by omega)
  have hMS1_le : mulSpace M (64 * W1) ≤ MS_all := mulSpace_mono M (by omega)
  have hM10_le : mulTimeBound M (10 * W + 60) ≤ M_all := mulTimeBound_mono M (by omega)
  have hMS10_le : mulSpace M (10 * W + 60) ≤ MS_all := mulSpace_mono M (by omega)
  have hS12 : (tmSortedEvenOddRecs M).timeOf ((n, (W₂, Δ₀)), primes) ≤
        2 * 10 ^ 32 * (primes.length + 1) * (span + 1) * U_all +
          10 ^ 14 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W ∧
      (tmSortedEvenOddRecs M).spaceOf ((n, (W₂, Δ₀)), primes) ≤
        8000 * MS_all + 5 * 10 ^ 10 * W ^ 2 + 10 ^ 4 * PW + 10 ^ 4 * SW + 4 * 10 ^ 5 * DEW + 4 * 10 ^ 5 * W := by
    have hW1_U : W1 * (mulTimeBound M (64 * W1) + W1 ^ 2) ≤ 125 * U_all := by
      have hsq : W1 ^ 2 ≤ 25 * W ^ 2 := by nlinarith only [hW1_le_5W]
      have hadd : mulTimeBound M (64 * W1) + W1 ^ 2 ≤ 25 * (M_all + W ^ 2) := by
        dsimp only [M_all] at hM1_le ⊢; omega
      have hW_W2' : 5 * W ≤ 5 * W ^ 2 := by nlinarith only [hW_W2]
      calc W1 * (mulTimeBound M (64 * W1) + W1 ^ 2)
          ≤ (5 * W ^ 2) * (25 * (M_all + W ^ 2)) := Nat.mul_le_mul (le_trans hW1_le_5W hW_W2') hadd
        _ = 125 * U_all := by dsimp only [U_all]; ring
    have hterm1 : 10 ^ 30 * (primes.length + 1) * (span + 1) * W1 * (mulTimeBound M (64 * W1) + W1 ^ 2) ≤
        2 * 10 ^ 32 * (primes.length + 1) * (span + 1) * U_all := by
      calc 10 ^ 30 * (primes.length + 1) * (span + 1) * W1 * (mulTimeBound M (64 * W1) + W1 ^ 2)
          = 10 ^ 30 * (primes.length + 1) * (span + 1) * (W1 * (mulTimeBound M (64 * W1) + W1 ^ 2)) := by ring
        _ ≤ 10 ^ 30 * (primes.length + 1) * (span + 1) * (125 * U_all) := Nat.mul_le_mul_left _ hW1_U
        _ = 125 * 10 ^ 30 * (primes.length + 1) * (span + 1) * U_all := by ring
        _ ≤ 2 * 10 ^ 32 * (primes.length + 1) * (span + 1) * U_all :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
    have hterm2 : 5 * 10 ^ 12 * (R + 1) * (Nat.log 2 (R + 1) + 2) * W1 ≤
        10 ^ 14 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W := by
      have hR1 : R + 1 ≤ 3 * (D_E + 1) := by omega
      have hlog : Nat.log 2 (R + 1) + 2 ≤ Nat.log 2 (3 * D_E + 1) + 2 := by
        have := Nat.log_mono_right (b := 2) (show R + 1 ≤ 3 * D_E + 1 by omega); omega
      calc 5 * 10 ^ 12 * (R + 1) * (Nat.log 2 (R + 1) + 2) * W1
          ≤ 5 * 10 ^ 12 * (3 * (D_E + 1)) * (Nat.log 2 (3 * D_E + 1) + 2) * (5 * W) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hR1) hlog) hW1_le_5W
        _ = 75 * 10 ^ 12 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W := by ring
        _ ≤ 10 ^ 14 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
    constructor
    · exact le_trans hS12_0.1 (Nat.add_le_add hterm1 hterm2)
    · have hs1 : 8000 * mulSpace M (64 * W1) ≤ 8000 * MS_all := Nat.mul_le_mul_left 8000 hMS1_le
      have hs2 : 10 ^ 10 * W1 ≤ 5 * 10 ^ 10 * W ^ 2 := by nlinarith only [hW1_le_5W, hW_W2]
      have hs3 : 2000 * (primes.length + span + 1) * W1 ≤ 10 ^ 4 * PW + 10 ^ 4 * SW + 10 ^ 4 * W := by
        calc 2000 * (primes.length + span + 1) * W1
            ≤ 2000 * (primes.length + span + 1) * (5 * W) := Nat.mul_le_mul_left _ hW1_le_5W
          _ = 10 ^ 4 * PW + 10 ^ 4 * SW + 10 ^ 4 * W := by dsimp only [PW, SW]; ring
      have hs4 : 25000 * (R + 1) * W1 ≤ 375000 * DEW + 125000 * W := by
        have hR1 : R + 1 ≤ 3 * D_E + 1 := by omega
        calc 25000 * (R + 1) * W1 ≤ 25000 * (3 * D_E + 1) * (5 * W) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hR1) hW1_le_5W
          _ = 375000 * DEW + 125000 * W := by dsimp only [DEW]; ring
      have h2 : (tmSortedEvenOddRecs M).spaceOf ((n, (W₂, Δ₀)), primes) ≤
          8000 * mulSpace M (64 * W1) + 10 ^ 10 * W1 + 2000 * (primes.length + span + 1) * W1 + 25000 * (R + 1) * W1 :=
        hS12_0.2
      dsimp only [MS_all] at hs1 ⊢; linarith [h2, hs1, hs2, hs3, hs4]
  have hFst := fst_cost scanEOParamsEnc (pairBitEnc nat3Enc (listBitEnc natEnc)) (localCorrPrepFn inp)
    (l := 50 * W + 4 * PW) (by dsimp only [localCorrPrepFn, inp]; dsimp only [par] at hParL; omega)
  have hSnd := snd_cost scanEOParamsEnc (pairBitEnc nat3Enc (listBitEnc natEnc)) (localCorrPrepFn inp)
    (l := 50 * W + 4 * PW) (by dsimp only [localCorrPrepFn, inp]; dsimp only [par] at hParL; omega)
  have hCompS12 := comp_cost _ (tmSortedEvenOddRecs M) (localCorrPrepFn inp) hSnd hS12
    (l := 90 * W + 7 * PW + 60 * DEW)
    (by change (pairBitEnc scanEOParamsEnc (pairBitEnc nat3Enc (listBitEnc natEnc)) (localCorrPrepFn inp)).length +
          (pairBitEnc nat3Enc (listBitEnc natEnc) ((n, (W₂, Δ₀)), primes)).length +
          (listBitEnc nat2Enc S).length + 1 ≤ _; omega)
    (t := 5 * 10 ^ 32 * (primes.length + 1) * (span + 1) * U_all +
          2 * 10 ^ 14 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W + 10 ^ 4 * (D_E + 1) * U_all)
    (by have h1 : PW ≤ (primes.length + 1) * (span + 1) * U_all := by
          calc PW = primes.length * W := rfl
            _ ≤ (primes.length + 1) * W := Nat.mul_le_mul_right W (by omega)
            _ ≤ (primes.length + 1) * ((span + 1) * U_all) :=
                Nat.mul_le_mul_left _ (le_trans hW_U (Nat.le_mul_of_pos_left U_all (by omega)))
            _ = (primes.length + 1) * (span + 1) * U_all := by ring
        have h2 : DEW ≤ (D_E + 1) * U_all := by
          calc DEW = D_E * W := rfl
            _ ≤ (D_E + 1) * W := Nat.mul_le_mul_right W (by omega)
            _ ≤ (D_E + 1) * U_all := Nat.mul_le_mul_left _ hW_U
        have h3 : W ≤ (primes.length + 1) * (span + 1) * U_all :=
          le_trans hW_U (Nat.le_mul_of_pos_left U_all (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
        nlinarith only [h1, h2, h3, hW])
    (s := 10 ^ 4 * MS_all + 6 * 10 ^ 10 * W ^ 2 + 12000 * PW + 12000 * SW + 410000 * DEW + 410000 * W)
    (by dsimp only [MS_all]; linarith [Nat.zero_le (mulSpace M (200 * W + 400)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le DEW, hW_W2, hW])
    (by dsimp only [MS_all]; linarith [Nat.zero_le (mulSpace M (200 * W + 400)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le DEW, hW_W2, hW])
  have hPairS12 := pair_cost _ _ (localCorrPrepFn inp) hFst hCompS12
    (l := 100 * W + 4 * PW + 60 * DEW)
    (by change (pairBitEnc scanEOParamsEnc (pairBitEnc nat3Enc (listBitEnc natEnc)) (localCorrPrepFn inp)).length +
          (scanEOParamsEnc par).length + (listBitEnc nat2Enc S).length + 1 ≤ _; omega)
    (t := 11 * 10 ^ 32 * (primes.length + 1) * (span + 1) * U_all +
          4 * 10 ^ 14 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W + 3 * 10 ^ 4 * (D_E + 1) * U_all)
    (by have h1 : PW ≤ (primes.length + 1) * (span + 1) * U_all := by
          calc PW = primes.length * W := rfl
            _ ≤ (primes.length + 1) * W := Nat.mul_le_mul_right W (by omega)
            _ ≤ (primes.length + 1) * ((span + 1) * U_all) :=
                Nat.mul_le_mul_left _ (le_trans hW_U (Nat.le_mul_of_pos_left U_all (by omega)))
            _ = (primes.length + 1) * (span + 1) * U_all := by ring
        have h2 : DEW ≤ (D_E + 1) * U_all := by
          calc DEW = D_E * W := rfl
            _ ≤ (D_E + 1) * W := Nat.mul_le_mul_right W (by omega)
            _ ≤ (D_E + 1) * U_all := Nat.mul_le_mul_left _ hW_U
        have h3 : W ≤ (primes.length + 1) * (span + 1) * U_all :=
          le_trans hW_U (Nat.le_mul_of_pos_left U_all (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
        nlinarith only [h1, h2, h3, hW])
    (s := 15 * 10 ^ 3 * MS_all + 7 * 10 ^ 10 * W ^ 2 + 15000 * PW + 15000 * SW + 420000 * DEW + 420000 * W)
    (by dsimp only [MS_all]; linarith [Nat.zero_le (mulSpace M (200 * W + 400)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le DEW, hW_W2, hW])
    (by dsimp only [MS_all]; linarith [Nat.zero_le (mulSpace M (200 * W + 400)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le DEW, hW_W2, hW])
  have hPreS12 : (tmLocalCorrPre M).timeOf inp ≤
        25 * 10 ^ 32 * (primes.length + 1) * (span + 1) * U_all +
          9 * 10 ^ 14 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W + 10 ^ 5 * (D_E + 1) * U_all ∧
      (tmLocalCorrPre M).spaceOf inp ≤
        2 * 10 ^ 4 * MS_all + 8 * 10 ^ 10 * W ^ 2 + 25000 * PW + 25000 * SW + 430000 * DEW + 430000 * W := by
    dsimp only [tmLocalCorrPre, TM2Spec.weaken]
    exact comp_cost tmLocalCorrPrep _ inp hPrep hPairS12
      (l := 160 * W + 7 * PW + 60 * DEW)
      (by change (localCorrInEnc inp).length +
            (pairBitEnc scanEOParamsEnc (pairBitEnc nat3Enc (listBitEnc natEnc)) (localCorrPrepFn inp)).length +
            (pairBitEnc scanEOParamsEnc (listBitEnc nat2Enc) (par, S)).length + 1 ≤ _; omega)
      (t := 25 * 10 ^ 32 * (primes.length + 1) * (span + 1) * U_all +
            9 * 10 ^ 14 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W + 10 ^ 5 * (D_E + 1) * U_all)
      (by have h1 : (primes.length + 1) * W ≤ (primes.length + 1) * (span + 1) * U_all := by
            calc (primes.length + 1) * W ≤ (primes.length + 1) * ((span + 1) * U_all) :=
                  Nat.mul_le_mul_left _ (le_trans hW_U (Nat.le_mul_of_pos_left U_all (by omega)))
              _ = (primes.length + 1) * (span + 1) * U_all := by ring
          have h2 : DEW ≤ (D_E + 1) * U_all := by
            calc DEW = D_E * W := rfl
              _ ≤ (D_E + 1) * W := Nat.mul_le_mul_right W (by omega)
              _ ≤ (D_E + 1) * U_all := Nat.mul_le_mul_left _ hW_U
          have h3 : PW ≤ (primes.length + 1) * W := by dsimp only [PW]; nlinarith only [hW]
          have h4 : W ≤ (primes.length + 1) * W := Nat.le_mul_of_pos_left W (by omega)
          have h5 : 2 * 10 ^ 5 * (primes.length + 1) * W = 2 * 10 ^ 5 * ((primes.length + 1) * W) := by ring
          linarith [h1, h2, h3, h4, h5, hW])
      (s := 2 * 10 ^ 4 * MS_all + 8 * 10 ^ 10 * W ^ 2 + 25000 * PW + 25000 * SW + 430000 * DEW + 430000 * W)
      (by have h10k : 10 ^ 4 * (primes.length + 1) * W = 10 ^ 4 * PW + 10 ^ 4 * W := by dsimp only [PW]; ring
          dsimp only [MS_all]; linarith [h10k, Nat.zero_le (mulSpace M (200 * W + 400)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le DEW, hW_W2, hW])
      (by dsimp only [MS_all]; linarith [Nat.zero_le (mulSpace M (200 * W + 400)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le DEW, hW_W2, hW])
  -- Stage 3 cost (`tmScanEvenOdd`)
  have hS3_0 := tmScanEvenOdd_cost M L T n W₂ z₀ Δ₀ W S hW h2Δ hΔn hL hT hn hW2 hValidS hS_bits
  dsimp only at hS3_0
  have hpre_eq : localCorrPreFn inp = (par, S) := rfl
  have hS3 : (tmScanEvenOdd M).timeOf (localCorrPreFn inp) ≤ 7 * 10 ^ 33 * (D_E + 1) * U_all ∧
      (tmScanEvenOdd M).spaceOf (localCorrPreFn inp) ≤ 10 ^ 6 * MS_all + 10 ^ 12 * W ^ 2 + 4 * 10 ^ 5 * DEW + 10 ^ 5 * W := by
    rw [hpre_eq]
    have hU10 : W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ≤ U_all :=
      Nat.mul_le_mul_left (W ^ 2) (Nat.add_le_add_right hM10_le (W ^ 2))
    have ht1 : 2 * 10 ^ 9 * (R + 1) * W ^ 2 ≤ 7 * 10 ^ 9 * (D_E + 1) * U_all := by
      have hR1 : R + 1 ≤ 3 * (D_E + 1) := by omega
      calc 2 * 10 ^ 9 * (R + 1) * W ^ 2 ≤ 2 * 10 ^ 9 * (3 * (D_E + 1)) * U_all :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hR1) hW2_U
        _ = 6 * 10 ^ 9 * (D_E + 1) * U_all := by ring
        _ ≤ 7 * 10 ^ 9 * (D_E + 1) * U_all := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    have ht2 : 6 * 10 ^ 33 * (D_E + 1) * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) ≤
        6 * 10 ^ 33 * (D_E + 1) * U_all := Nat.mul_le_mul_left _ hU10
    have hs1 : 10 ^ 6 * mulSpace M (10 * W + 60) ≤ 10 ^ 6 * MS_all := Nat.mul_le_mul_left _ hMS10_le
    have hs2 : 10 ^ 5 * (R + D_E + 1) * W ≤ 4 * 10 ^ 5 * DEW + 10 ^ 5 * W := by
      calc 10 ^ 5 * (R + D_E + 1) * W ≤ 10 ^ 5 * (3 * D_E + D_E + 1) * W :=
            Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * 10 ^ 5 * DEW + 10 ^ 5 * W := by dsimp only [DEW]; ring
    have hS3_0' : (tmScanEvenOdd M).timeOf (par, S) ≤
          2 * 10 ^ 9 * (R + 1) * W ^ 2 + 6 * 10 ^ 33 * (D_E + 1) * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) ∧
        (tmScanEvenOdd M).spaceOf (par, S) ≤
          10 ^ 6 * mulSpace M (10 * W + 60) + 10 ^ 12 * W ^ 2 + 10 ^ 5 * (R + D_E + 1) * W := hS3_0
    exact ⟨by linarith only [hS3_0'.1, ht1, ht2], by dsimp only [MS_all] at hs1 ⊢; linarith only [hS3_0'.2, hs1, hs2]⟩
  dsimp only [tmLocalCorrection, TM2Spec.weaken]
  have hfn_eq : scanEvenOddFn (localCorrPreFn inp) = localCorrectionStream L T n W₂ Δ₀ primes := rfl
  exact comp_cost (tmLocalCorrPre M) (tmScanEvenOdd M) inp hPreS12 hS3 (l := 100 * W + 4 * PW + 90 * DEW)
    (by rw [hfn_eq, hpre_eq]; omega)
    (t := 10 ^ 35 * ((primes.length + 1) * (span + 1) + D_E + 1) * W ^ 2 * (M_all + W ^ 2) +
          2 * 10 ^ 15 * (D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W)
    (by have hU_eq : 10 ^ 35 * ((primes.length + 1) * (span + 1) + D_E + 1) * W ^ 2 * (M_all + W ^ 2) =
            10 ^ 35 * (primes.length + 1) * (span + 1) * U_all + 10 ^ 35 * (D_E + 1) * U_all := by
          dsimp only [U_all]; ring
        have h1 : PW ≤ (primes.length + 1) * (span + 1) * U_all := by
          calc PW = primes.length * W := rfl
            _ ≤ (primes.length + 1) * W := Nat.mul_le_mul_right W (by omega)
            _ ≤ (primes.length + 1) * ((span + 1) * U_all) :=
                Nat.mul_le_mul_left _ (le_trans hW_U (Nat.le_mul_of_pos_left U_all (by omega)))
            _ = (primes.length + 1) * (span + 1) * U_all := by ring
        have h2 : DEW ≤ (D_E + 1) * U_all := by
          calc DEW = D_E * W := rfl
            _ ≤ (D_E + 1) * W := Nat.mul_le_mul_right W (by omega)
            _ ≤ (D_E + 1) * U_all := Nat.mul_le_mul_left _ hW_U
        have h3 : W ≤ (D_E + 1) * U_all := le_trans hW_U (Nat.le_mul_of_pos_left U_all (by omega))
        linarith only [hU_eq, h1, h2, h3, hW,
          Nat.zero_le ((D_E + 1) * (Nat.log 2 (3 * D_E + 1) + 2) * W),
          Nat.zero_le ((primes.length + 1) * (span + 1) * U_all),
          Nat.zero_le ((D_E + 1) * U_all)])
    (s := 3 * 10 ^ 6 * MS_all + 3 * 10 ^ 12 * W ^ 2 + 5 * 10 ^ 5 * (primes.length + span + D_E + 1) * W)
    (by have h500k : 5 * 10 ^ 5 * (primes.length + span + D_E + 1) * W =
            5 * 10 ^ 5 * PW + 5 * 10 ^ 5 * SW + 5 * 10 ^ 5 * DEW + 5 * 10 ^ 5 * W := by
          dsimp only [PW, SW, DEW]; ring
        dsimp only [MS_all]; linarith [h500k, Nat.zero_le (mulSpace M (200 * W + 400)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le DEW, hW_W2, hW])
    (by have h500k : 5 * 10 ^ 5 * (primes.length + span + D_E + 1) * W =
            5 * 10 ^ 5 * PW + 5 * 10 ^ 5 * SW + 5 * 10 ^ 5 * DEW + 5 * 10 ^ 5 * W := by
          dsimp only [PW, SW, DEW]; ring
        dsimp only [MS_all]; linarith [h500k, Nat.zero_le (mulSpace M (200 * W + 400)), Nat.zero_le PW, Nat.zero_le SW, Nat.zero_le DEW, hW_W2, hW])

attribute [irreducible] tmLocalCorrection

end Stage3TM2

end PrimeFinTM2.TM2.PrimeCounting

