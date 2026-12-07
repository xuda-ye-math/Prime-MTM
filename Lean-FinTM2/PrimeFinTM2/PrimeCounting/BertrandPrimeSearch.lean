import PrimeFinTM2.TapeSubroutines.ListAndKroneckerPrimitives
import PrimeFinTM2.PrimalityTesting.AKSMachine
import PrimeFinTM2.FiniteFields.FiniteFieldFoundations

/-!
# Divisor Sum Bound & Deterministic Bertrand Primes (`tmFindCountingPrimes`)

Provides:
1. `sum_divisors_Icc_le`: elementary bound `∑_{m=1}^M τ(m) ≤ M * (Nat.log 2 M + 2)`.
2. `countingPrimeBase`, `findCountingPrimes`, and `findCountingPrimes_spec`:
   produces distinct primes `q₁ < q₂` via `FiniteFields.findBertrandPrime` such that
   `2^(Nat.clog 2 (D + 1)) ≤ q₁ < q₂` and `2 * ∑_{m=1}^{2n} τ(m) < q₁ * q₂`.
3. `tmFindBertrandPrime (M)`, `tmCountingPrimeBase (M)`, and `tmFindCountingPrimes (M)`:
   full `FinTM2` compilation using `AKSMachine.tmAksIsPrime M` with explicit time/space bounds.
-/

open Finset BigOperators Turing Computability StateTransition PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.PrimeCounting

section CountingPrimesSection

private lemma natEnc_length_two : (natEnc 2).length = 2 := by decide

/-! ### Pure Divisor-Sum Bound & Bertrand Counting Primes -/

/-- Exact divisor-counting swap: `∑_{m=1}^M τ(m) = ∑_{d=1}^M ⌊M / d⌋`. -/
lemma sum_divisors_Icc_eq_sum_div (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, m.divisors.card = ∑ d ∈ Finset.Icc 1 M, M / d := by
  have h1 : ∀ m ∈ Finset.Icc 1 M,
      m.divisors.card = ∑ d ∈ Finset.Icc 1 M, if d ∣ m then 1 else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdm, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), le_trans (Nat.le_of_dvd (by omega) hdm) hmM⟩, hdm⟩
    · rintro ⟨_, hdm⟩
      exact ⟨hdm, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.sum_boole, Nat.cast_id]
  have hbij : ((Finset.Icc 1 M).filter (fun m => d ∣ m)).card = (Finset.Icc 1 (M / d)).card := by
    refine Finset.card_bij (fun m _ => m / d) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      rcases hm.2 with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        subst this; omega
      rw [Nat.mul_div_cancel_left k (by omega)]
      exact ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm.1.2)⟩
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_filter] at hm₁ hm₂
      rw [← Nat.mul_div_cancel' hm₁.2, ← Nat.mul_div_cancel' hm₂.2, h]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨d * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩
      have := (Nat.le_div_iff_mul_le (by omega)).mp hk.2
      linarith
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

/-- Elementary dyadic upper bound: `∑_{m=1}^M τ(m) ≤ M * (Nat.log 2 M + 2)`. -/
theorem sum_divisors_Icc_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, m.divisors.card ≤ M * (Nat.log 2 M + 2) := by
  rw [sum_divisors_Icc_eq_sum_div]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · set K := Nat.log 2 M
    have hsub : Finset.Icc 1 M ⊆
        (Finset.range (K + 1)).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
      refine ⟨Nat.log 2 d, ?_, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) d⟩
      have hlog : Nat.log 2 d ≤ K := Nat.log_mono_right hd.2
      omega
    have h1 : ∑ d ∈ Finset.Icc 1 M, M / d ≤
        ∑ d ∈ (Finset.range (K + 1)).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))), M / d :=
      Finset.sum_le_sum_of_subset hsub
    have hdisj : ((Finset.range (K + 1)) : Set ℕ).PairwiseDisjoint (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      rw [Finset.mem_Ico] at hxi hxj
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hle : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have h2 : ∑ d ∈ (Finset.range (K + 1)).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))), M / d ≤
        ∑ j ∈ Finset.range (K + 1), ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), M / d :=
      le_of_eq (Finset.sum_biUnion hdisj)
    have h3 : ∀ j ∈ Finset.range (K + 1),
        ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), M / d ≤ M := by
      intro j _
      have hle : ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), M / d ≤
          ∑ _d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), M / (2 ^ j) := by
        refine Finset.sum_le_sum fun d hd => ?_
        exact Nat.div_le_div_left (Finset.mem_Ico.mp hd).1 (Nat.two_pow_pos j)
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hle
      have hcard : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
      rw [hcard] at hle
      exact le_trans hle (Nat.mul_div_le M (2 ^ j))
    have h4 : ∑ j ∈ Finset.range (K + 1), ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), M / d ≤
        ∑ _j ∈ Finset.range (K + 1), M := Finset.sum_le_sum h3
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h4
    have h5 : (K + 1) * M ≤ M * (K + 2) := by
      rw [mul_comm (K + 1) M]
      exact Nat.mul_le_mul_left M (by omega)
    exact le_trans h1 (le_trans h2 (le_trans h4 h5))

/-- Base threshold `M₀(n, D, L)` for choosing the two Bertrand CRT primes `q₁ ∈ (M₀, 2M₀]`
and `q₂ ∈ (2M₀, 4M₀]`. -/
def countingPrimeBase (n D L : ℕ) : ℕ :=
  max (2 * (D + 1)) (Nat.sqrt (8 * n * L) + 2)

/-- Deterministic pair of distinct Bertrand primes `(q₁, q₂)` for CRT polynomial reconstruction. -/
def findCountingPrimes (n D L : ℕ) : ℕ × ℕ :=
  let M₀ := countingPrimeBase n D L
  (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime M₀,
   PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * M₀))

/-- Specification of `findCountingPrimes n D L`:
produces distinct primes `q₁ < q₂` satisfying `2^(Nat.clog 2 (D + 1)) ≤ q₁`, `Nat.Coprime q₁ q₂`,
and `2 * ∑_{m=1}^{2n} τ(m) < q₁ * q₂`. -/
theorem findCountingPrimes_spec {n D L : ℕ} (hn : 1 ≤ n) (hL : (natEnc n).length + 1 ≤ L) :
    let M₀ := countingPrimeBase n D L
    let q := findCountingPrimes n D L
    q.1.Prime ∧ q.2.Prime ∧
    M₀ < q.1 ∧ q.1 ≤ 2 * M₀ ∧
    2 * M₀ < q.2 ∧ q.2 ≤ 4 * M₀ ∧
    2 ^ (Nat.clog 2 (D + 1)) ≤ q.1 ∧
    q.1 < q.2 ∧
    Nat.Coprime q.1 q.2 ∧
    2 * (∑ m ∈ Finset.Icc 1 (2 * n), m.divisors.card) < q.1 * q.2 := by
  set M₀ := countingPrimeBase n D L
  have hM0_ge2 : 2 ≤ M₀ := le_trans (by omega : 2 ≤ 2 * (D + 1)) (le_max_left _ _)
  have hq1 := PrimeFinTM2.TM2.FiniteFields.findBertrandPrime_spec (m := M₀) (by omega)
  have hq2 := PrimeFinTM2.TM2.FiniteFields.findBertrandPrime_spec (m := 2 * M₀) (by omega)
  dsimp only at hq1 hq2
  have hpow_le : 2 ^ (Nat.clog 2 (D + 1)) ≤ 2 * (D + 1) := by
    by_cases hD : D = 0
    · subst hD; simp
    · have hcpos : 0 < Nat.clog 2 (D + 1) := Nat.clog_pos (by omega) (by omega)
      have hlt : 2 ^ (Nat.clog 2 (D + 1) - 1) < D + 1 := by
        by_contra hle; push Not at hle
        have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hle
        omega
      have hrew : 2 ^ (Nat.clog 2 (D + 1)) = 2 * 2 ^ (Nat.clog 2 (D + 1) - 1) := by
        conv_lhs => rw [show Nat.clog 2 (D + 1) = (Nat.clog 2 (D + 1) - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  have hpow_q1 : 2 ^ (Nat.clog 2 (D + 1)) ≤ (findCountingPrimes n D L).1 := by
    have hle1 : 2 * (D + 1) ≤ M₀ := le_max_left _ _
    change 2 ^ (Nat.clog 2 (D + 1)) ≤ PrimeFinTM2.TM2.FiniteFields.findBertrandPrime M₀
    omega
  have hcop : Nat.Coprime (findCountingPrimes n D L).1 (findCountingPrimes n D L).2 := by
    change Nat.Coprime (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime M₀)
      (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * M₀))
    exact (Nat.coprime_primes hq1.2.2 hq2.2.2).mpr (by omega)
  have hdiv : 2 * (∑ m ∈ Finset.Icc 1 (2 * n), m.divisors.card) <
      (findCountingPrimes n D L).1 * (findCountingPrimes n D L).2 := by
    have hsum := sum_divisors_Icc_le (2 * n)
    have hn_len_pos : 1 ≤ (natEnc n).length := natEnc_length_pos_iff.mpr (by omega)
    have hlog2n : Nat.log 2 (2 * n) ≤ (natEnc n).length := by
      have h1 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
        rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
      have h2 : Nat.log 2 n = (natEnc n).length - 1 := natLog2_eq_natEnc_length_sub_one n
      omega
    have hsum_le : 2 * (∑ m ∈ Finset.Icc 1 (2 * n), m.divisors.card) ≤ 8 * n * L := by
      have h1 : Nat.log 2 (2 * n) + 2 ≤ 2 * L := by omega
      have h2 : 2 * n * (Nat.log 2 (2 * n) + 2) ≤ 2 * n * (2 * L) := Nat.mul_le_mul_left _ h1
      nlinarith
    have hsq : 8 * n * L < M₀ * M₀ := by
      have hs : Nat.sqrt (8 * n * L) + 1 ≤ M₀ := by
        have := le_max_right (2 * (D + 1)) (Nat.sqrt (8 * n * L) + 2)
        dsimp only [M₀, countingPrimeBase]; omega
      have hlt : 8 * n * L < (Nat.sqrt (8 * n * L) + 1) * (Nat.sqrt (8 * n * L) + 1) :=
        Nat.lt_succ_sqrt (8 * n * L)
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul hs hs)
    have hqprod : M₀ * M₀ < (findCountingPrimes n D L).1 * (findCountingPrimes n D L).2 := by
      change M₀ * M₀ < PrimeFinTM2.TM2.FiniteFields.findBertrandPrime M₀ *
        PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * M₀)
      nlinarith [hq1.1, hq2.1]
    omega
  refine ⟨hq1.2.2, hq2.2.2, hq1.1, hq1.2.1, hq2.1, ?_, hpow_q1, ?_, hcop, hdiv⟩
  · change PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * M₀) ≤ 4 * M₀; omega
  · change PrimeFinTM2.TM2.FiniteFields.findBertrandPrime M₀ < PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * M₀); omega

/-! ### FinTM2 Compilation of `findBertrandPrime` (`tmFindBertrandPrime`) -/

private def bertrandStepFn (s : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if decide (s.2 = 0) then Sum.inr 0
  else if decide s.1.Prime then Sum.inr s.1
  else Sum.inl (s.1 + 1, s.2 - 1)

private noncomputable def tmBertrandCondZero :
    TM2Spec nat2Enc boolBitEnc (fun s => decide (s.2 = 0)) :=
  let mRaw := TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatIsZeroLocal
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBertrandCondZero_cost (s : ℕ × ℕ) :
    let W := max (natEnc s.1).length (natEnc s.2).length + 1
    tmBertrandCondZero.timeOf s ≤ 1500 * W ∧
    tmBertrandCondZero.spaceOf s ≤ 200 * W := by
  set W := max (natEnc s.1).length (natEnc s.2).length + 1
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hSndT : (TM2Spec.snd natEnc natEnc).timeOf s ≤ 20 * W := by
    simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega
  have hSndS : (TM2Spec.snd natEnc natEnc).spaceOf s ≤ 20 * W := by
    simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega
  have hZeroC := tmNatIsZeroLocal_cost s.2
  dsimp only [tmBertrandCondZero, TM2Spec.weaken]
  constructor
  · refine le_trans (comp_t (TM2Spec.snd natEnc natEnc) tmNatIsZeroLocal s hSndT hZeroC.1 (l := 10 * W) ?_) ?_
    · rw [pairBitEnc_length natEnc natEnc]; simp only [boolBitEnc, List.length_singleton]; dsimp only [W]; omega
    · dsimp only [W]; omega
  · exact comp_s_flat (TM2Spec.snd natEnc natEnc) tmNatIsZeroLocal s hSndS hZeroC.2
      (l := 10 * W) (s := 200 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; simp only [boolBitEnc, List.length_singleton]; dsimp only [W]; omega)
      (by omega) (by dsimp only [W]; omega)

attribute [irreducible] tmBertrandCondZero

private noncomputable def tmBertrandCondPrime (M : MulSpec) :
    TM2Spec nat2Enc boolBitEnc (fun s => decide s.1.Prime) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst natEnc natEnc) (PrimeFinTM2.TM2.PrimalityTesting.tmAksIsPrime M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBertrandCondPrime_cost (M : MulSpec) (s : ℕ × ℕ) :
    let W := max (natEnc s.1).length (natEnc s.2).length + 1
    (tmBertrandCondPrime M).timeOf s ≤
      3 * 10 ^ 38 * W ^ 27 * (mulTimeBound M (2 * W) + 1) ∧
    (tmBertrandCondPrime M).spaceOf s ≤
      2 * 10 ^ 38 * W ^ 27 + 2 * 10 ^ 38 * mulSpace M (2 * W) := by
  set W := max (natEnc s.1).length (natEnc s.2).length + 1
  set M0 := mulTimeBound M (2 * W)
  set MS := mulSpace M (2 * W)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hL1_le : (natEnc s.1).length + 1 ≤ W := by dsimp only [W]; omega
  have hW_pow : W ≤ W ^ 27 := le_self_pow₀ hW1 (by decide)
  have hW27_pos : 1 ≤ W ^ 27 := Nat.one_le_pow 27 W hW1
  have hFstT : (TM2Spec.fst natEnc natEnc).timeOf s ≤ 20 * W := by
    simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega
  have hFstS : (TM2Spec.fst natEnc natEnc).spaceOf s ≤ 20 * W := by
    simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega
  have hAksT : (PrimeFinTM2.TM2.PrimalityTesting.tmAksIsPrime M).timeOf s.1 ≤
      10 ^ 38 * W ^ 27 * (M0 + 1) := by
    have ht := PrimeFinTM2.TM2.PrimalityTesting.tmAksIsPrime_timeOf_le M s.1
    have hp : ((natEnc s.1).length + 1) ^ 27 ≤ W ^ 27 := Nat.pow_le_pow_left hL1_le 27
    have hm : mulTimeBound M (2 * ((natEnc s.1).length + 1)) ≤ M0 := mulTimeBound_mono M (by omega)
    have hprod := Nat.mul_le_mul hp (by omega : mulTimeBound M (2 * ((natEnc s.1).length + 1)) + 1 ≤ M0 + 1)
    have hr1 : 10 ^ 38 * ((natEnc s.1).length + 1) ^ 27 * (mulTimeBound M (2 * ((natEnc s.1).length + 1)) + 1) =
        10 ^ 38 * (((natEnc s.1).length + 1) ^ 27 * (mulTimeBound M (2 * ((natEnc s.1).length + 1)) + 1)) := by ring
    have hr2 : 10 ^ 38 * W ^ 27 * (M0 + 1) = 10 ^ 38 * (W ^ 27 * (M0 + 1)) := by ring
    rw [hr1] at ht; rw [hr2]
    exact le_trans ht (Nat.mul_le_mul_left _ hprod)
  have hAksS : (PrimeFinTM2.TM2.PrimalityTesting.tmAksIsPrime M).spaceOf s.1 ≤
      10 ^ 38 * W ^ 27 + 10 ^ 38 * MS := by
    have hs := PrimeFinTM2.TM2.PrimalityTesting.tmAksIsPrime_spaceOf_le M s.1
    have hp : ((natEnc s.1).length + 1) ^ 27 ≤ W ^ 27 := Nat.pow_le_pow_left hL1_le 27
    have hms : mulTimeBound M (2 * ((natEnc s.1).length + 1)) * maxPushCount M.tm ≤ MS :=
      mulSpace_mono M (by omega)
    have hr : 10 ^ 38 * mulTimeBound M (2 * ((natEnc s.1).length + 1)) * maxPushCount M.tm =
        10 ^ 38 * (mulTimeBound M (2 * ((natEnc s.1).length + 1)) * maxPushCount M.tm) := by ring
    rw [hr] at hs
    exact le_trans hs (by nlinarith only [hp, hms])
  dsimp only [tmBertrandCondPrime, TM2Spec.weaken]
  constructor
  · have hC := comp_t (TM2Spec.fst natEnc natEnc) (PrimeFinTM2.TM2.PrimalityTesting.tmAksIsPrime M) s hFstT hAksT
      (l := 10 * W)
      (by rw [nat2Enc_length]; simp only [boolBitEnc, List.length_singleton]; dsimp only [W]; omega)
    have hW_prod : W ≤ W ^ 27 * (M0 + 1) := le_trans hW_pow (Nat.le_mul_of_pos_right _ (by omega))
    have hr1 : 10 ^ 38 * W ^ 27 * (M0 + 1) = 10 ^ 38 * (W ^ 27 * (M0 + 1)) := by ring
    have hr3 : 3 * 10 ^ 38 * W ^ 27 * (M0 + 1) = 3 * 10 ^ 38 * (W ^ 27 * (M0 + 1)) := by ring
    rw [hr1] at hC; rw [hr3]
    exact le_trans hC (by omega)
  · exact comp_s_flat (TM2Spec.fst natEnc natEnc) (PrimeFinTM2.TM2.PrimalityTesting.tmAksIsPrime M) s hFstS hAksS
      (l := 10 * W) (s := 2 * 10 ^ 38 * W ^ 27 + 2 * 10 ^ 38 * MS)
      (by rw [nat2Enc_length]; simp only [boolBitEnc, List.length_singleton]; dsimp only [W]; omega)
      (by omega) (by omega)

attribute [irreducible] tmBertrandCondPrime

private noncomputable def tmBertrandNext :
    TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) (fun s => Sum.inl (s.1 + 1, s.2 - 1)) :=
  let mC1 := TM2Spec.const nat2Enc natEnc 1
  let mInc := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natEnc) mC1) tmNatAdd
  let mDec := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) mC1) tmNatSub
  let mRaw := TM2Spec.comp (TM2Spec.pair mInc mDec) (tmInl nat2Enc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBertrandNext_cost (s : ℕ × ℕ) :
    let W := max (natEnc s.1).length (natEnc s.2).length + 1
    tmBertrandNext.timeOf s ≤ 40000 * W ∧
    tmBertrandNext.spaceOf s ≤ 800 * W := by
  set W := max (natEnc s.1).length (natEnc s.2).length + 1
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hInL : (nat2Enc s).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hInL' : (pairBitEnc natEnc natEnc s).length ≤ 5 * W := hInL
  have hIncL : (natEnc (s.1 + 1)).length ≤ W := le_trans (natEnc_length_succ_le s.1) (by dsimp only [W]; omega)
  have hDecL : (natEnc (s.2 - 1)).length ≤ W := le_trans (natEnc_length_sub_le s.2 1) (by dsimp only [W]; omega)
  have hNextL : (nat2Enc (s.1 + 1, s.2 - 1)).length ≤ 5 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hFstT : (TM2Spec.fst natEnc natEnc).timeOf s ≤ 20 * W := by
    simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega
  have hFstS : (TM2Spec.fst natEnc natEnc).spaceOf s ≤ 20 * W := by
    simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega
  have hSndT : (TM2Spec.snd natEnc natEnc).timeOf s ≤ 20 * W := by
    simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega
  have hSndS : (TM2Spec.snd natEnc natEnc).spaceOf s ≤ 20 * W := by
    simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega
  have hC1T : (TM2Spec.const nat2Enc natEnc 1).timeOf s ≤ 30 * W := by
    simp only [tm2Spec_const_timeOf]; omega
  have hC1S : (TM2Spec.const nat2Enc natEnc 1).spaceOf s ≤ 10 * W := by
    simp only [tm2Spec_const_spaceOf, h1L]; omega
  dsimp only [tmBertrandNext, TM2Spec.weaken]
  constructor
  · have hP1 : (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)).timeOf s ≤ 400 * W :=
      le_trans (pair_t (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1) s hFstT hC1T (l := 10 * W)
        (by rw [h1L]; dsimp only [W] at hInL' ⊢; omega)) (by omega)
    have hIncT : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatAdd).timeOf s ≤ 1500 * W := by
      refine le_trans (comp_t _ tmNatAdd s hP1 (tmNatAdd_timeOf_le (s.1, 1)) (l := 12 * W) ?_) ?_
      · simp only [pairBitEnc_length]; rw [h1L]; dsimp only [W] at hInL' hIncL ⊢; omega
      · dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W]; omega
    have hP2 : (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)).timeOf s ≤ 400 * W :=
      le_trans (pair_t (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1) s hSndT hC1T (l := 10 * W)
        (by rw [h1L]; dsimp only [W] at hInL' ⊢; omega)) (by omega)
    have hDecT : (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatSub).timeOf s ≤ 1500 * W := by
      refine le_trans (comp_t _ tmNatSub s hP2 (tmNatSub_timeOf_le (s.2, 1)) (l := 12 * W) ?_) ?_
      · simp only [pairBitEnc_length]; rw [h1L]; dsimp only [W] at hInL' hDecL ⊢; omega
      · dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W]; omega
    have hPairT := pair_t _ _ s hIncT hDecT (l := 10 * W) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hAll := comp_t _ (tmInl nat2Enc natEnc) s hPairT (tmInl_timeOf_le nat2Enc natEnc (s.1 + 1, s.2 - 1))
      (l := 18 * W) (by simp only [sumBitEnc, List.length_cons]; omega)
    exact le_trans hAll (by omega)
  · have hP1 := pair_s_flat (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1) s hFstS hC1S
      (l := 10 * W) (s := 100 * W) (by rw [h1L]; dsimp only [W] at hInL' ⊢; omega) (by omega) (by omega)
    have hIncS := comp_s_flat _ tmNatAdd s hP1 (tmNatAdd_spaceOf_le (s.1, 1))
      (l := 12 * W) (s := 200 * W)
      (by simp only [pairBitEnc_length]; rw [h1L]; dsimp only [W] at hInL' hIncL ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W]; omega)
    have hP2 := pair_s_flat (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1) s hSndS hC1S
      (l := 10 * W) (s := 100 * W) (by rw [h1L]; dsimp only [W] at hInL' ⊢; omega) (by omega) (by omega)
    have hDecS := comp_s_flat _ tmNatSub s hP2 (tmNatSub_spaceOf_le (s.2, 1))
      (l := 12 * W) (s := 200 * W)
      (by simp only [pairBitEnc_length]; rw [h1L]; dsimp only [W] at hInL' hDecL ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W]; omega)
    have hPairS := pair_s_flat _ _ s hIncS hDecS (l := 10 * W) (s := 400 * W)
      (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    exact comp_s_flat _ (tmInl nat2Enc natEnc) s hPairS (tmInl_spaceOf_le nat2Enc natEnc (s.1 + 1, s.2 - 1))
      (l := 18 * W) (s := 800 * W)
      (by simp only [sumBitEnc, List.length_cons]; omega)
      (by omega) (by omega)

attribute [irreducible] tmBertrandNext

private noncomputable def tmBertrandStep (M : MulSpec) :
    TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) bertrandStepFn :=
  let mDone0 := TM2Spec.const nat2Enc (sumBitEnc nat2Enc natEnc) (Sum.inr 0)
  let mFound := TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc)
  let mCont := TM2Spec.cond (tmBertrandCondPrime M) mFound tmBertrandNext
  let mRaw := TM2Spec.cond tmBertrandCondZero mDone0 mCont
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBertrandStep_cost (M : MulSpec) (s : ℕ × ℕ) :
    let W := max (natEnc s.1).length (natEnc s.2).length + 1
    (tmBertrandStep M).timeOf s ≤
      2 * 10 ^ 39 * W ^ 27 * (mulTimeBound M (2 * W) + 1) ∧
    (tmBertrandStep M).spaceOf s ≤
      3 * 10 ^ 38 * W ^ 27 + 3 * 10 ^ 38 * mulSpace M (2 * W) := by
  set W := max (natEnc s.1).length (natEnc s.2).length + 1
  set M0 := mulTimeBound M (2 * W)
  set MS := mulSpace M (2 * W)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hW_pow : W ≤ W ^ 27 := le_self_pow₀ hW1 (by decide)
  have hW_prod : W ≤ W ^ 27 * (M0 + 1) := le_trans hW_pow (Nat.le_mul_of_pos_right _ (by omega))
  have hInL : (nat2Enc s).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hIncL : (natEnc (s.1 + 1)).length ≤ W := le_trans (natEnc_length_succ_le s.1) (by dsimp only [W]; omega)
  have hDecL : (natEnc (s.2 - 1)).length ≤ W := le_trans (natEnc_length_sub_le s.2 1) (by dsimp only [W]; omega)
  have hNextL : (nat2Enc (s.1 + 1, s.2 - 1)).length ≤ 5 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hZeroC := tmBertrandCondZero_cost s
  have hPrimeC := tmBertrandCondPrime_cost M s
  have hNextC := tmBertrandNext_cost s
  have hInL' : (pairBitEnc natEnc natEnc s).length ≤ 5 * W := hInL
  have hZeroT : tmBertrandCondZero.timeOf s ≤ 1500 * W := hZeroC.1
  have hZeroS : tmBertrandCondZero.spaceOf s ≤ 200 * W := hZeroC.2
  have hPrimeT : (tmBertrandCondPrime M).timeOf s ≤ 3 * 10 ^ 38 * W ^ 27 * (M0 + 1) := hPrimeC.1
  have hPrimeS : (tmBertrandCondPrime M).spaceOf s ≤ 2 * 10 ^ 38 * W ^ 27 + 2 * 10 ^ 38 * MS := hPrimeC.2
  have hNextT : tmBertrandNext.timeOf s ≤ 40000 * W := hNextC.1
  have hNextS : tmBertrandNext.spaceOf s ≤ 800 * W := hNextC.2
  have hFstT : (TM2Spec.fst natEnc natEnc).timeOf s ≤ 20 * W := by
    simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega
  have hFstS : (TM2Spec.fst natEnc natEnc).spaceOf s ≤ 20 * W := by
    simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega
  have hDone0T : (TM2Spec.const nat2Enc (sumBitEnc nat2Enc natEnc) (Sum.inr 0)).timeOf s ≤ 30 * W := by
    simp only [tm2Spec_const_timeOf]; omega
  have hDone0S : (TM2Spec.const nat2Enc (sumBitEnc nat2Enc natEnc) (Sum.inr 0)).spaceOf s ≤ 10 * W := by
    simp only [tm2Spec_const_spaceOf, sumBitEnc, List.length_cons, h0L]; omega
  have hOutL_all : (sumBitEnc nat2Enc natEnc (bertrandStepFn s)).length ≤ 6 * W := by
    dsimp only [bertrandStepFn]
    split_ifs <;> (simp only [sumBitEnc, List.length_cons, h0L]; dsimp only [W] at hNextL ⊢; omega)
  dsimp only [tmBertrandStep, TM2Spec.weaken]
  constructor
  · have hFoundT : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc)).timeOf s ≤ 500 * W :=
      le_trans (comp_t (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc) s hFstT (tmInr_timeOf_le nat2Enc natEnc s.1)
        (l := 10 * W) (by simp only [sumBitEnc, List.length_cons]; dsimp only [W] at hInL' ⊢; omega))
        (by dsimp only [W]; omega)
    have hContT := cond_t (tmBertrandCondPrime M) _ tmBertrandNext s hPrimeT
      (t1 := 40000 * W) (by split_ifs; exact le_trans hFoundT (by omega); exact hNextT)
      (l := 12 * W)
      (by split_ifs <;> (simp only [sumBitEnc, List.length_cons]; dsimp only [W] at hInL hNextL ⊢; omega))
    have hAll := cond_t tmBertrandCondZero _ _ s hZeroT
      (t1 := 2 * (3 * 10 ^ 38 * W ^ 27 * (M0 + 1)) + 2 * (40000 * W) + 20 * (12 * W))
      (by split_ifs; exact le_trans hDone0T (by omega); exact hContT)
      (l := 12 * W)
      (by change (nat2Enc s).length + (sumBitEnc nat2Enc natEnc (bertrandStepFn s)).length + 1 ≤ _; omega)
    have hr3 : 3 * 10 ^ 38 * W ^ 27 * (M0 + 1) = 3 * 10 ^ 38 * (W ^ 27 * (M0 + 1)) := by ring
    have hr20 : 2 * 10 ^ 39 * W ^ 27 * (M0 + 1) = 2 * 10 ^ 39 * (W ^ 27 * (M0 + 1)) := by ring
    rw [hr3] at hAll; rw [hr20]
    exact le_trans hAll (by omega)
  · have hFoundS := comp_s_flat (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc) s hFstS (tmInr_spaceOf_le nat2Enc natEnc s.1)
      (l := 10 * W) (s := 200 * W)
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [W] at hInL' ⊢; omega)
      (by omega) (by dsimp only [W]; omega)
    have hContS := cond_s_flat (tmBertrandCondPrime M) _ tmBertrandNext s hPrimeS
      (sb := 800 * W) (by split_ifs; exact le_trans hFoundS (by omega); exact hNextS)
      (l := 12 * W) (s := 25 * 10 ^ 37 * W ^ 27 + 25 * 10 ^ 37 * MS)
      (by split_ifs <;> (simp only [sumBitEnc, List.length_cons]; dsimp only [W] at hInL hNextL ⊢; omega))
      (by omega) (by omega)
    exact cond_s_flat tmBertrandCondZero _ _ s hZeroS
      (sb := 25 * 10 ^ 37 * W ^ 27 + 25 * 10 ^ 37 * MS)
      (by split_ifs; exact le_trans hDone0S (by omega); exact hContS)
      (l := 12 * W) (s := 3 * 10 ^ 38 * W ^ 27 + 3 * 10 ^ 38 * MS)
      (by change (nat2Enc s).length + (sumBitEnc nat2Enc natEnc (bertrandStepFn s)).length + 1 ≤ _; omega)
      (by omega) (by omega)

attribute [irreducible] tmBertrandStep

private lemma bertrand_time_comb {a b c x w : ℕ}
    (ha : a ≤ 2 * 10 ^ 39 * x) (hb : b ≤ 5 * w) (hc : c + 1 ≤ 6 * w) (_hw : 1 ≤ w) (hwx : w ≤ x) :
    2 * a + 4 * b + 4 * c + 12 ≤ 5 * 10 ^ 39 * x := by omega

private lemma bertrand_space_comb {a b c p m w : ℕ}
    (ha : a ≤ 3 * 10 ^ 38 * p + 3 * 10 ^ 38 * m) (hb : b ≤ 5 * w) (hc : c + 1 ≤ 6 * w) (hwp : w ≤ p) :
    max a (max b c) ≤ 4 * 10 ^ 38 * p + 4 * 10 ^ 38 * m := by omega

private lemma bertrandStepFn_outL (s q : ℕ × ℕ) (hq1 : q.1 + q.2 ≤ s.1 + s.2) :
    let W := (natEnc (s.1 + s.2)).length + 2
    (sumBitEnc nat2Enc natEnc (bertrandStepFn q)).length ≤ 6 * W := by
  set W := (natEnc (s.1 + s.2)).length + 2
  have hq1L : (natEnc q.1).length ≤ W - 1 :=
    le_trans (natEnc_length_mono (by omega : q.1 ≤ s.1 + s.2)) (by dsimp only [W]; omega)
  have hq2L : (natEnc q.2).length ≤ W - 1 :=
    le_trans (natEnc_length_mono (by omega : q.2 ≤ s.1 + s.2)) (by dsimp only [W]; omega)
  dsimp only [bertrandStepFn]
  split_ifs with h0
  · simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; dsimp only [W]; omega
  · simp only [sumBitEnc, List.length_cons]; dsimp only [W] at hq1L ⊢; omega
  · have hq2pos : 1 ≤ q.2 := by
      have : ¬ q.2 = 0 := by simpa [decide_eq_true_eq] using h0
      omega
    have h1L : (natEnc (q.1 + 1)).length ≤ W - 1 :=
      le_trans (natEnc_length_mono (by omega : q.1 + 1 ≤ s.1 + s.2)) (by dsimp only [W]; omega)
    have h2L : (natEnc (q.2 - 1)).length ≤ W - 1 :=
      le_trans (natEnc_length_sub_le q.2 1) hq2L
    simp only [sumBitEnc, List.length_cons]
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega

private lemma bertrandStepFn_corr (s q : ℕ × ℕ) (hq1 : q.1 + q.2 ≤ s.1 + s.2) :
    match bertrandStepFn q with
    | .inr b => b = PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux q.1 q.2
    | .inl q' =>
        q'.1 + q'.2 ≤ s.1 + s.2 ∧
        PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux q'.1 q'.2 =
          PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux q.1 q.2 ∧
        q'.2 < q.2 := by
  dsimp only [bertrandStepFn]
  cases hf : q.2 with
  | zero =>
    simp only [decide_true, ↓reduceIte, PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux]
  | succ f =>
    simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
    have haks_eq : PrimeFinTM2.TM2.PrimalityTesting.aksCheck q.1 = decide q.1.Prime := by
      apply Bool.eq_iff_iff.mpr
      rw [PrimeFinTM2.TM2.PrimalityTesting.aksCheck_iff_prime, decide_eq_true_eq]
    by_cases hp : q.1.Prime
    · have hdp : decide q.1.Prime = true := decide_eq_true hp
      simp only [hdp, ↓reduceIte, PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux, haks_eq]
    · have hdp : decide q.1.Prime = false := decide_eq_false hp
      simp only [hdp, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ?_, by omega⟩
      rw [Nat.add_sub_cancel]
      conv_rhs => rw [PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux]
      rw [haks_eq, hdp]
      simp only [Bool.false_eq_true, ↓reduceIte]

private noncomputable def tmFindBertrandPrimeLoop (M : MulSpec) :
    TM2Spec nat2Enc natEnc (fun s => PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux s.1 s.2) :=
  tmLoopBounded (fun s => PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux s.1 s.2) (tmBertrandStep M)
    (fun s =>
      let W := (natEnc (s.1 + s.2)).length + 2
      (s.2 + 1) * (5 * 10 ^ 39 * (W ^ 27 * (mulTimeBound M (2 * W) + 1))))
    (fun s =>
      let W := (natEnc (s.1 + s.2)).length + 2
      4 * 10 ^ 38 * W ^ 27 + 4 * 10 ^ 38 * mulSpace M (2 * W))
    (fun s => by
      set W := (natEnc (s.1 + s.2)).length + 2
      set M0 := mulTimeBound M (2 * W)
      set MS := mulSpace M (2 * W)
      have hW1 : 1 ≤ W := by dsimp only [W]; omega
      have hW_pow : W ≤ W ^ 27 := le_self_pow₀ hW1 (by decide)
      have hW_prod : W ≤ W ^ 27 * (M0 + 1) := le_trans hW_pow (Nat.le_mul_of_pos_right _ (by omega))
      refine loopTrace_of_measure
        (fun q : ℕ × ℕ => q.1 + q.2 ≤ s.1 + s.2)
        (fun q => q.2)
        (fun q => PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux q.1 q.2)
        (5 * 10 ^ 39 * (W ^ 27 * (M0 + 1)))
        (4 * 10 ^ 38 * W ^ 27 + 4 * 10 ^ 38 * MS)
        (fun q hq => by
          have hq1L : (natEnc q.1).length ≤ W - 1 :=
            le_trans (natEnc_length_mono (by omega : q.1 ≤ s.1 + s.2)) (by dsimp only [W]; omega)
          have hq2L : (natEnc q.2).length ≤ W - 1 :=
            le_trans (natEnc_length_mono (by omega : q.2 ≤ s.1 + s.2)) (by dsimp only [W]; omega)
          have hWq_le : max (natEnc q.1).length (natEnc q.2).length + 1 ≤ W := by omega
          have hst := tmBertrandStep_cost M q
          dsimp only at hst
          set Wq := max (natEnc q.1).length (natEnc q.2).length + 1
          have hpow : Wq ^ 27 ≤ W ^ 27 := Nat.pow_le_pow_left hWq_le 27
          have hm : mulTimeBound M (2 * Wq) ≤ M0 := mulTimeBound_mono M (by omega)
          have hms : mulSpace M (2 * Wq) ≤ MS := mulSpace_mono M (by omega)
          have hstT : (tmBertrandStep M).timeOf q ≤ 2 * 10 ^ 39 * (W ^ 27 * (M0 + 1)) := by
            have hprod := Nat.mul_le_mul hpow (by omega : mulTimeBound M (2 * Wq) + 1 ≤ M0 + 1)
            have hr1 : 2 * 10 ^ 39 * Wq ^ 27 * (mulTimeBound M (2 * Wq) + 1) =
                2 * 10 ^ 39 * (Wq ^ 27 * (mulTimeBound M (2 * Wq) + 1)) := by ring
            rw [hr1] at hst
            exact le_trans hst.1 (Nat.mul_le_mul_left _ hprod)
          have hstS : (tmBertrandStep M).spaceOf q ≤ 3 * 10 ^ 38 * W ^ 27 + 3 * 10 ^ 38 * MS := by
            have h2 := hst.2
            nlinarith only [h2, hpow, hms]
          have hqInL : (nat2Enc q).length ≤ 5 * W := by rw [nat2Enc_length]; omega
          have hqOutL : (sumBitEnc nat2Enc natEnc (bertrandStepFn q)).length ≤ 6 * W :=
            bertrandStepFn_outL s q hq
          refine ⟨?_, ?_, ?_⟩
          · cases hst_eq : bertrandStepFn q with
            | inl x' =>
              dsimp only; rw [hst_eq] at hqOutL; simp only [sumBitEnc, List.length_cons] at hqOutL
              exact bertrand_time_comb hstT hqInL hqOutL hW1 hW_prod
            | inr b =>
              dsimp only; rw [hst_eq] at hqOutL; simp only [sumBitEnc, List.length_cons] at hqOutL
              exact bertrand_time_comb hstT hqInL hqOutL hW1 hW_prod
          · cases hst_eq : bertrandStepFn q with
            | inl x' =>
              dsimp only; rw [hst_eq] at hqOutL; simp only [sumBitEnc, List.length_cons] at hqOutL
              exact bertrand_space_comb hstS hqInL hqOutL hW_pow
            | inr b =>
              dsimp only; rw [hst_eq] at hqOutL; simp only [sumBitEnc, List.length_cons] at hqOutL
              exact bertrand_space_comb hstS hqInL hqOutL hW_pow
          · have hcorr := bertrandStepFn_corr s q hq
            cases hst_eq : bertrandStepFn q with
            | inl x' => rw [hst_eq] at hcorr; exact hcorr
            | inr b => rw [hst_eq] at hcorr; exact hcorr)
        s le_rfl)

private lemma tmFindBertrandPrimeLoop_timeOf (M : MulSpec) (s : ℕ × ℕ) :
    (tmFindBertrandPrimeLoop M).timeOf s =
      4 * (nat2Enc s).length +
        (let W := (natEnc (s.1 + s.2)).length + 2
         (s.2 + 1) * (5 * 10 ^ 39 * (W ^ 27 * (mulTimeBound M (2 * W) + 1)))) +
        4 * (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux s.1 s.2)).length + 14 := rfl

private lemma tmFindBertrandPrimeLoop_spaceOf (M : MulSpec) (s : ℕ × ℕ) :
    (tmFindBertrandPrimeLoop M).spaceOf s =
      max (let W := (natEnc (s.1 + s.2)).length + 2
           4 * 10 ^ 38 * W ^ 27 + 4 * 10 ^ 38 * mulSpace M (2 * W))
        (max (nat2Enc s).length (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux s.1 s.2)).length) + 1 +
        (nat2Enc s).length + (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux s.1 s.2)).length := rfl

attribute [irreducible] tmFindBertrandPrimeLoop

private lemma findBertrandPrimeAux_le : ∀ fuel cur,
    PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux cur fuel ≤ cur + fuel
  | 0, _ => by simp [PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux]
  | f + 1, cur => by
    dsimp only [PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux]
    split_ifs
    · omega
    · have := findBertrandPrimeAux_le f (cur + 1); omega

/-- Deterministic `FinTM2` Bertrand prime search `m ↦ findBertrandPrime m` using `tmAksIsPrime M`. -/
noncomputable def tmFindBertrandPrime (M : MulSpec) :
    TM2Spec natEnc natEnc PrimeFinTM2.TM2.FiniteFields.findBertrandPrime :=
  let mM1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  let mPrep := TM2Spec.pair mM1 (TM2Spec.id natEnc)
  let mRaw := TM2Spec.comp mPrep (tmFindBertrandPrimeLoop M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmFindBertrandPrime_cost (M : MulSpec) (m : ℕ) :
    let Lm := (natEnc m).length + 4
    (tmFindBertrandPrime M).timeOf m ≤
      2 * 10 ^ 40 * (m + 1) * Lm ^ 27 * (mulTimeBound M (2 * Lm) + 1) ∧
    (tmFindBertrandPrime M).spaceOf m ≤
      10 ^ 39 * (Lm ^ 27 + mulSpace M (2 * Lm)) := by
  set Lm := (natEnc m).length + 4
  set M0 := mulTimeBound M (2 * Lm)
  set MS := mulSpace M (2 * Lm)
  have hLm1 : 1 ≤ Lm := by dsimp only [Lm]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hM1L : (natEnc (m + 1)).length ≤ Lm := le_trans (natEnc_length_succ_le m) (by dsimp only [Lm]; omega)
  have h2M1L : (natEnc (m + 1 + m)).length + 2 ≤ Lm := by
    have h1 := natEnc_length_add_le (m + 1) m
    have h2 := natEnc_length_succ_le m
    dsimp only [Lm]; omega
  have hOutL : (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime m)).length ≤ Lm := by
    have hle := findBertrandPrimeAux_le m (m + 1)
    exact le_trans (natEnc_length_mono hle) (by omega)
  have hStL : (nat2Enc (m + 1, m)).length ≤ 4 * Lm := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Lm] at hM1L ⊢; omega
  have hLm_pow : Lm ≤ Lm ^ 27 := le_self_pow₀ hLm1 (by decide)
  have hLm_prod : Lm ≤ (m + 1) * (Lm ^ 27 * (M0 + 1)) :=
    le_trans hLm_pow (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega)))
  have hIdT : (TM2Spec.id natEnc).timeOf m ≤ 4 * Lm := by simp only [tm2Spec_id_timeOf]; dsimp only [Lm]; omega
  have hIdS : (TM2Spec.id natEnc).spaceOf m ≤ 4 * Lm := by simp only [tm2Spec_id_spaceOf]; dsimp only [Lm]; omega
  have hC1T : (TM2Spec.const natEnc natEnc 1).timeOf m ≤ 10 * Lm := by simp only [tm2Spec_const_timeOf]; dsimp only [Lm]; omega
  have hC1S : (TM2Spec.const natEnc natEnc 1).spaceOf m ≤ 4 * Lm := by simp only [tm2Spec_const_spaceOf, h1L]; dsimp only [Lm]; omega
  have hLoopT : (tmFindBertrandPrimeLoop M).timeOf (m + 1, m) ≤
      6 * 10 ^ 39 * ((m + 1) * (Lm ^ 27 * (M0 + 1))) := by
    rw [tmFindBertrandPrimeLoop_timeOf]
    dsimp only [Prod.fst, Prod.snd]
    set W := (natEnc (m + 1 + m)).length + 2
    have hpow : W ^ 27 ≤ Lm ^ 27 := Nat.pow_le_pow_left h2M1L 27
    have hm : mulTimeBound M (2 * W) ≤ M0 := mulTimeBound_mono M (by omega)
    have hprod := Nat.mul_le_mul hpow (by omega : mulTimeBound M (2 * W) + 1 ≤ M0 + 1)
    have h1 := Nat.mul_le_mul_left (m + 1) (Nat.mul_le_mul_left (5 * 10 ^ 39) hprod)
    have hr1 : (m + 1) * (5 * 10 ^ 39 * (Lm ^ 27 * (M0 + 1))) =
        5 * 10 ^ 39 * ((m + 1) * (Lm ^ 27 * (M0 + 1))) := by ring
    rw [hr1] at h1
    change 4 * (nat2Enc (m + 1, m)).length + (m + 1) * (5 * 10 ^ 39 * (W ^ 27 * (mulTimeBound M (2 * W) + 1))) +
      4 * (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime m)).length + 14 ≤ _
    omega
  have hLoopS : (tmFindBertrandPrimeLoop M).spaceOf (m + 1, m) ≤
      5 * 10 ^ 38 * Lm ^ 27 + 5 * 10 ^ 38 * MS := by
    rw [tmFindBertrandPrimeLoop_spaceOf]
    dsimp only [Prod.fst, Prod.snd]
    set W := (natEnc (m + 1 + m)).length + 2
    have hpow : W ^ 27 ≤ Lm ^ 27 := Nat.pow_le_pow_left h2M1L 27
    have hms : mulSpace M (2 * W) ≤ MS := mulSpace_mono M (by omega)
    have hA : 4 * 10 ^ 38 * W ^ 27 + 4 * 10 ^ 38 * mulSpace M (2 * W) ≤
        4 * 10 ^ 38 * Lm ^ 27 + 4 * 10 ^ 38 * MS := by nlinarith only [hpow, hms]
    have hmax : max (4 * 10 ^ 38 * W ^ 27 + 4 * 10 ^ 38 * mulSpace M (2 * W))
        (max (nat2Enc (m + 1, m)).length (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime m)).length) ≤
        4 * 10 ^ 38 * Lm ^ 27 + 4 * 10 ^ 38 * MS :=
      max_le hA (max_le (by omega) (by omega))
    have hstep1 := Nat.add_le_add_right hmax 1
    have hstep2 := Nat.add_le_add hstep1 hStL
    have hstep3 := Nat.add_le_add hstep2 hOutL
    exact le_trans hstep3 (by omega)
  dsimp only [tmFindBertrandPrime, TM2Spec.weaken]
  constructor
  · have hP1 : (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)).timeOf m ≤ 200 * Lm :=
      le_trans (pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) m hIdT hC1T (l := 5 * Lm)
        (by rw [h1L]; dsimp only [Lm]; omega)) (by omega)
    have hM1T : (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd).timeOf m ≤ 800 * Lm := by
      refine le_trans (comp_t _ tmNatAdd m hP1 (tmNatAdd_timeOf_le (m, 1)) (l := 8 * Lm) ?_) ?_
      · rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [Lm] at hM1L ⊢; omega
      · dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [Lm]; omega
    have hPrepT : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd) (TM2Spec.id natEnc)).timeOf m ≤ 2000 * Lm :=
      le_trans (pair_t _ (TM2Spec.id natEnc) m hM1T hIdT (l := 8 * Lm) (by dsimp only [Lm] at hM1L ⊢; omega)) (by omega)
    have hAll := comp_t _ (tmFindBertrandPrimeLoop M) m hPrepT hLoopT (l := 8 * Lm)
      (by change (natEnc m).length + (nat2Enc (m + 1, m)).length + (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime m)).length + 1 ≤ _
          dsimp only [Lm] at hStL hOutL ⊢; omega)
    have hrFinal : 2 * 10 ^ 40 * (m + 1) * Lm ^ 27 * (M0 + 1) =
        2 * 10 ^ 40 * ((m + 1) * (Lm ^ 27 * (M0 + 1))) := by ring
    rw [hrFinal]
    exact le_trans hAll (by omega)
  · have hP1 := pair_s_flat (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) m hIdS hC1S
      (l := 5 * Lm) (s := 60 * Lm) (by rw [h1L]; dsimp only [Lm]; omega) (by omega) (by omega)
    have hM1S := comp_s_flat _ tmNatAdd m hP1 (tmNatAdd_spaceOf_le (m, 1))
      (l := 8 * Lm) (s := 160 * Lm)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [Lm] at hM1L ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [Lm]; omega)
    have hPrepS := pair_s_flat _ (TM2Spec.id natEnc) m hM1S hIdS
      (l := 8 * Lm) (s := 250 * Lm) (by dsimp only [Lm] at hM1L ⊢; omega) (by omega) (by omega)
    exact comp_s_flat _ (tmFindBertrandPrimeLoop M) m hPrepS hLoopS
      (l := 8 * Lm) (s := 10 ^ 39 * (Lm ^ 27 + MS))
      (by change (natEnc m).length + (nat2Enc (m + 1, m)).length + (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime m)).length + 1 ≤ _
          dsimp only [Lm] at hStL hOutL ⊢; omega)
      (by omega) (by omega)

attribute [irreducible] tmFindBertrandPrime

/-! ### FinTM2 Compilation of `countingPrimeBase` & `findCountingPrimes` -/

private noncomputable def tmCountingBaseLeft :
    TM2Spec nat3Enc natEnc (fun p => 2 * (p.2.1 + 1)) :=
  let mD := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mD1 := TM2Spec.comp (TM2Spec.pair mD (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd
  let mRaw := TM2Spec.comp mD1 tmNatShiftL1
  mRaw.weaken (fun _ => rfl)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCountingBaseLeft_cost (p : ℕ × (ℕ × ℕ)) :
    let W := max (natEnc p.1).length (max (natEnc p.2.1).length (natEnc p.2.2).length) + 4
    tmCountingBaseLeft.timeOf p ≤ 8000 * W ∧
    tmCountingBaseLeft.spaceOf p ≤ 400 * W := by
  set W := max (natEnc p.1).length (max (natEnc p.2.1).length (natEnc p.2.2).length) + 4
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hInL : (nat3Enc p).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only [W]; omega
  have hInL' : (pairBitEnc natEnc nat2Enc p).length ≤ 6 * W := hInL
  have hN2L : (nat2Enc p.2).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hN2L' : (pairBitEnc natEnc natEnc p.2).length ≤ 4 * W := hN2L
  have hD1L : (natEnc (p.2.1 + 1)).length ≤ W := le_trans (natEnc_length_succ_le p.2.1) (by dsimp only [W]; omega)
  have h2D1L : (natEnc (2 * (p.2.1 + 1))).length ≤ W + 2 :=
    le_trans (natEnc_length_mul_le 2 _) (by rw [natEnc_length_two]; omega)
  have hSndT : (TM2Spec.snd natEnc nat2Enc).timeOf p ≤ 30 * W := by
    simp only [tm2Spec_snd_timeOf, nat2Enc_length]; dsimp only [W]; omega
  have hSndS : (TM2Spec.snd natEnc nat2Enc).spaceOf p ≤ 20 * W := by
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length]; dsimp only [W]; omega
  have hFst2T : (TM2Spec.fst natEnc natEnc).timeOf p.2 ≤ 20 * W := by
    simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega
  have hFst2S : (TM2Spec.fst natEnc natEnc).spaceOf p.2 ≤ 20 * W := by
    simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega
  have hC1T : (TM2Spec.const nat3Enc natEnc 1).timeOf p ≤ 40 * W := by
    simp only [tm2Spec_const_timeOf]; omega
  have hC1S : (TM2Spec.const nat3Enc natEnc 1).spaceOf p ≤ 15 * W := by
    simp only [tm2Spec_const_spaceOf, h1L]; omega
  dsimp only [tmCountingBaseLeft, TM2Spec.weaken]
  constructor
  · have hDT : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p hSndT hFst2T (l := 12 * W)
        (by dsimp only [W] at hInL hN2L ⊢; omega)) (by omega)
    have hP1 : (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) (TM2Spec.const nat3Enc natEnc 1)).timeOf p ≤ 1200 * W :=
      le_trans (pair_t _ (TM2Spec.const nat3Enc natEnc 1) p hDT hC1T (l := 10 * W)
        (by rw [h1L]; dsimp only [W] at hInL ⊢; omega)) (by omega)
    have hD1T : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd).timeOf p ≤ 3000 * W := by
      refine le_trans (comp_t _ tmNatAdd p hP1 (tmNatAdd_timeOf_le (p.2.1, 1)) (l := 12 * W) ?_) ?_
      · rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W] at hInL hD1L ⊢; omega
      · dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W]; omega
    exact le_trans (comp_t _ tmNatShiftL1 p hD1T (tmNatShiftL1_timeOf_le (p.2.1 + 1)) (l := 12 * W)
      (by omega)) (by omega)
  · have hDS := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p hSndS hFst2S
      (l := 12 * W) (s := 100 * W) (by dsimp only [W] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hP1 := pair_s_flat _ (TM2Spec.const nat3Enc natEnc 1) p hDS hC1S
      (l := 10 * W) (s := 180 * W) (by rw [h1L]; dsimp only [W] at hInL ⊢; omega) (by omega) (by omega)
    have hD1S := comp_s_flat _ tmNatAdd p hP1 (tmNatAdd_spaceOf_le (p.2.1, 1))
      (l := 12 * W) (s := 260 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W] at hInL hD1L ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W]; omega)
    exact comp_s_flat _ tmNatShiftL1 p hD1S (tmNatShiftL1_spaceOf_le (p.2.1 + 1))
      (l := 12 * W) (s := 400 * W) (by omega) (by omega) (by omega)

attribute [irreducible] tmCountingBaseLeft

private noncomputable def tmCountingBaseRight (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun p => Nat.sqrt (8 * p.1 * p.2.2) + 2) :=
  let mN := TM2Spec.fst natEnc nat2Enc
  let mL := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let m8N := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 8) mN) (tmNatMul M)
  let m8NL := TM2Spec.comp (TM2Spec.pair m8N mL) (tmNatMul M)
  let mSq := TM2Spec.comp m8NL tmNatISqrt
  let mRaw := TM2Spec.comp (TM2Spec.pair mSq (TM2Spec.const nat3Enc natEnc 2)) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCountingBaseRight_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let W := max (natEnc p.1).length (max (natEnc p.2.1).length (natEnc p.2.2).length) + 4
    (tmCountingBaseRight M).timeOf p ≤
      10 ^ 13 * (mulTimeBound M (4 * W) + W ^ 2) ∧
    (tmCountingBaseRight M).spaceOf p ≤
      10 ^ 6 * (mulSpace M (4 * W) + W) := by
  set W := max (natEnc p.1).length (max (natEnc p.2.1).length (natEnc p.2.2).length) + 4
  set M0 := mulTimeBound M (4 * W)
  set MS := mulSpace M (4 * W)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have h2L : (natEnc 2).length = 2 := natEnc_length_two
  have h8L : (natEnc 8).length = 4 := by decide
  have hInL : (nat3Enc p).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only [W]; omega
  have hInL' : (pairBitEnc natEnc nat2Enc p).length ≤ 6 * W := hInL
  have hN2L : (nat2Enc p.2).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hN2L' : (pairBitEnc natEnc natEnc p.2).length ≤ 4 * W := hN2L
  have h8NL : (natEnc (8 * p.1)).length ≤ W + 1 :=
    le_trans (natEnc_length_mul_le 8 p.1) (by rw [h8L]; dsimp only [W]; omega)
  have h8NLL : (natEnc (8 * p.1 * p.2.2)).length ≤ 2 * W :=
    le_trans (natEnc_length_mul_le (8 * p.1) p.2.2) (by dsimp only [W] at h8NL ⊢; omega)
  have hSqL : (natEnc (Nat.sqrt (8 * p.1 * p.2.2))).length ≤ 2 * W :=
    le_trans (natEnc_length_mono (Nat.sqrt_le_self _)) h8NLL
  have hSq2L : (natEnc (Nat.sqrt (8 * p.1 * p.2.2) + 2)).length ≤ 3 * W :=
    le_trans (natEnc_length_add_le _ 2) (by rw [h2L]; dsimp only [W] at hSqL ⊢; omega)
  have hFstT : (TM2Spec.fst natEnc nat2Enc).timeOf p ≤ 30 * W := by
    simp only [tm2Spec_fst_timeOf, nat2Enc_length]; dsimp only [W]; omega
  have hFstS : (TM2Spec.fst natEnc nat2Enc).spaceOf p ≤ 20 * W := by
    simp only [tm2Spec_fst_spaceOf, nat2Enc_length]; dsimp only [W]; omega
  have hSndT : (TM2Spec.snd natEnc nat2Enc).timeOf p ≤ 30 * W := by
    simp only [tm2Spec_snd_timeOf, nat2Enc_length]; dsimp only [W]; omega
  have hSndS : (TM2Spec.snd natEnc nat2Enc).spaceOf p ≤ 20 * W := by
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length]; dsimp only [W]; omega
  have hSnd2T : (TM2Spec.snd natEnc natEnc).timeOf p.2 ≤ 20 * W := by
    simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega
  have hSnd2S : (TM2Spec.snd natEnc natEnc).spaceOf p.2 ≤ 20 * W := by
    simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega
  have hC8T : (TM2Spec.const nat3Enc natEnc 8).timeOf p ≤ 40 * W := by
    simp only [tm2Spec_const_timeOf]; omega
  have hC8S : (TM2Spec.const nat3Enc natEnc 8).spaceOf p ≤ 15 * W := by
    simp only [tm2Spec_const_spaceOf, h8L]; omega
  have hC2T : (TM2Spec.const nat3Enc natEnc 2).timeOf p ≤ 40 * W := by
    simp only [tm2Spec_const_timeOf]; omega
  have hC2S : (TM2Spec.const nat3Enc natEnc 2).spaceOf p ≤ 15 * W := by
    simp only [tm2Spec_const_spaceOf, h2L]; omega
  have hMul1T : (tmNatMul M).timeOf (8, p.1) ≤ 100 * M0 + 1000 * W := by
    have ht := tmNatMul_timeOf_le M (8, p.1)
    have hm : M.time ((natEnc 8).length + (natEnc p.1).length) ≤ M0 :=
      le_mulTimeBound M (by rw [h8L]; dsimp only [W]; omega)
    dsimp only [Prod.fst, Prod.snd] at ht; rw [h8L] at ht hm; dsimp only [W] at hm ⊢; omega
  have hMul1S : (tmNatMul M).spaceOf (8, p.1) ≤ 10 * MS + 100 * W := by
    have hs := tmNatMul_spaceOf_le M (8, p.1)
    have hms : M.time ((natEnc 8).length + (natEnc p.1).length) * maxPushCount M.tm ≤ MS :=
      le_mulSpace M (by rw [h8L]; dsimp only [W]; omega)
    dsimp only [Prod.fst, Prod.snd] at hs; rw [h8L] at hs hms; dsimp only [W] at hms ⊢; omega
  have hMul2T : (tmNatMul M).timeOf (8 * p.1, p.2.2) ≤ 100 * M0 + 1000 * W := by
    have ht := tmNatMul_timeOf_le M (8 * p.1, p.2.2)
    have hm : M.time ((natEnc (8 * p.1)).length + (natEnc p.2.2).length) ≤ M0 :=
      le_mulTimeBound M (by dsimp only [W] at h8NL ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at ht; dsimp only [W] at h8NL hm ⊢; omega
  have hMul2S : (tmNatMul M).spaceOf (8 * p.1, p.2.2) ≤ 10 * MS + 100 * W := by
    have hs := tmNatMul_spaceOf_le M (8 * p.1, p.2.2)
    have hms : M.time ((natEnc (8 * p.1)).length + (natEnc p.2.2).length) * maxPushCount M.tm ≤ MS :=
      le_mulSpace M (by dsimp only [W] at h8NL ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at hs; dsimp only [W] at h8NL hms ⊢; omega
  have hSqT : tmNatISqrt.timeOf (8 * p.1 * p.2.2) ≤ 10 ^ 12 * W ^ 2 := by
    have ht := tmNatISqrt_timeOf_le (8 * p.1 * p.2.2)
    have hsq : ((natEnc (8 * p.1 * p.2.2)).length + 1) ^ 2 ≤ 16 * W ^ 2 := by nlinarith only [h8NLL, hW1]
    nlinarith only [ht, hsq, hWleW2, hW1]
  have hSqS : tmNatISqrt.spaceOf (8 * p.1 * p.2.2) ≤ 50000 * W := by
    have hs := tmNatISqrt_spaceOf_le (8 * p.1 * p.2.2); omega
  dsimp only [tmCountingBaseRight, TM2Spec.weaken]
  constructor
  · have hLT : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p hSndT hSnd2T (l := 12 * W)
        (by dsimp only [W] at hInL hN2L ⊢; omega)) (by omega)
    have hP1 : (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 8) (TM2Spec.fst natEnc nat2Enc)).timeOf p ≤ 500 * W :=
      le_trans (pair_t (TM2Spec.const nat3Enc natEnc 8) (TM2Spec.fst natEnc nat2Enc) p hC8T hFstT (l := 12 * W)
        (by rw [h8L]; dsimp only [W] at hInL ⊢; omega)) (by omega)
    have h8NT : (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 8) (TM2Spec.fst natEnc nat2Enc)) (tmNatMul M)).timeOf p ≤ 300 * M0 + 4000 * W :=
      le_trans (comp_t _ (tmNatMul M) p hP1 hMul1T (l := 14 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h8L]; dsimp only [W] at hInL h8NL ⊢; omega))
        (by omega)
    have hP2 := pair_t _ _ p h8NT hLT (l := 14 * W) (by dsimp only [Prod.fst, Prod.snd, W] at hInL h8NL ⊢; omega)
    have h8NLT := comp_t _ (tmNatMul M) p hP2 hMul2T (l := 20 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, W] at hInL h8NL h8NLL ⊢; omega)
    have hSqAll := comp_t _ tmNatISqrt p h8NLT hSqT (l := 20 * W)
      (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hP3 := pair_t _ (TM2Spec.const nat3Enc natEnc 2) p hSqAll hC2T (l := 16 * W)
      (by dsimp only [Prod.fst, Prod.snd]; rw [h2L]; omega)
    have hAll := comp_t _ tmNatAdd p hP3 (tmNatAdd_timeOf_le (Nat.sqrt (8 * p.1 * p.2.2), 2)) (l := 20 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h2L]; omega)
    exact le_trans hAll (by dsimp only [Prod.fst, Prod.snd]; rw [h2L]; omega)
  · have hLS := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p hSndS hSnd2S
      (l := 12 * W) (s := 100 * W) (by dsimp only [W] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hP1 := pair_s_flat (TM2Spec.const nat3Enc natEnc 8) (TM2Spec.fst natEnc nat2Enc) p hC8S hFstS
      (l := 12 * W) (s := 100 * W) (by rw [h8L]; dsimp only [W] at hInL ⊢; omega) (by omega) (by omega)
    have h8NS := comp_s_flat _ (tmNatMul M) p hP1 hMul1S (l := 14 * W) (s := 20 * MS + 300 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h8L]; dsimp only [W] at hInL h8NL ⊢; omega)
      (by omega) (by omega)
    have hP2 := pair_s_flat _ _ p h8NS hLS (l := 14 * W) (s := 30 * MS + 500 * W)
      (by dsimp only [Prod.fst, Prod.snd, W] at hInL h8NL ⊢; omega) (by omega) (by omega)
    have h8NLS := comp_s_flat _ (tmNatMul M) p hP2 hMul2S (l := 20 * W) (s := 40 * MS + 800 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, W] at hInL h8NL h8NLL ⊢; omega)
      (by omega) (by omega)
    have hSqAll := comp_s_flat _ tmNatISqrt p h8NLS hSqS (l := 20 * W) (s := 50 * MS + 60000 * W)
      (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hP3 := pair_s_flat _ (TM2Spec.const nat3Enc natEnc 2) p hSqAll hC2S (l := 16 * W)
      (s := 60 * MS + 70000 * W) (by dsimp only [Prod.fst, Prod.snd]; rw [h2L]; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatAdd p hP3 (tmNatAdd_spaceOf_le (Nat.sqrt (8 * p.1 * p.2.2), 2))
      (l := 20 * W) (s := 10 ^ 6 * (MS + W))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h2L]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h2L]; omega)

attribute [irreducible] tmCountingBaseRight

/-- Compute `countingPrimeBase n D L = max (2 * (D + 1)) (Nat.sqrt (8 * n * L) + 2)` on `FinTM2`. -/
noncomputable def tmCountingPrimeBase (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun p => countingPrimeBase p.1 p.2.1 p.2.2) :=
  let mCond := TM2Spec.comp (TM2Spec.pair tmCountingBaseLeft (tmCountingBaseRight M)) tmNatLe
  let mRaw := TM2Spec.cond mCond (tmCountingBaseRight M) tmCountingBaseLeft
  mRaw.weaken (fun p => by
    change (if decide (2 * (p.2.1 + 1) ≤ Nat.sqrt (8 * p.1 * p.2.2) + 2)
      then Nat.sqrt (8 * p.1 * p.2.2) + 2 else 2 * (p.2.1 + 1)) = countingPrimeBase p.1 p.2.1 p.2.2
    dsimp only [countingPrimeBase]
    split_ifs with h
    · rw [max_eq_right (of_decide_eq_true h)]
    · have hnot : ¬ 2 * (p.2.1 + 1) ≤ Nat.sqrt (8 * p.1 * p.2.2) + 2 := by
        simpa [decide_eq_true_eq] using h
      rw [max_eq_left (by omega)])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmCountingPrimeBase_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let W := max (natEnc p.1).length (max (natEnc p.2.1).length (natEnc p.2.2).length) + 4
    (tmCountingPrimeBase M).timeOf p ≤ 2 * 10 ^ 14 * (mulTimeBound M (4 * W) + W ^ 2) ∧
    (tmCountingPrimeBase M).spaceOf p ≤ 2 * 10 ^ 6 * (mulSpace M (4 * W) + W) := by
  set W := max (natEnc p.1).length (max (natEnc p.2.1).length (natEnc p.2.2).length) + 4
  set M0 := mulTimeBound M (4 * W)
  set MS := mulSpace M (4 * W)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hInL : (nat3Enc p).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only [W]; omega
  have hLL : (natEnc (2 * (p.2.1 + 1))).length ≤ 2 * W := by
    have h1 := natEnc_length_mul_le 2 (p.2.1 + 1)
    have h2 := natEnc_length_succ_le p.2.1
    rw [natEnc_length_two] at h1; dsimp only [W]; omega
  have hRL : (natEnc (Nat.sqrt (8 * p.1 * p.2.2) + 2)).length ≤ 3 * W := by
    have h8L : (natEnc 8).length = 4 := by decide
    have h8NL : (natEnc (8 * p.1)).length ≤ W + 1 :=
      le_trans (natEnc_length_mul_le 8 p.1) (by rw [h8L]; dsimp only [W]; omega)
    have h8NLL : (natEnc (8 * p.1 * p.2.2)).length ≤ 2 * W :=
      le_trans (natEnc_length_mul_le (8 * p.1) p.2.2) (by dsimp only [W] at h8NL ⊢; omega)
    have hSqL : (natEnc (Nat.sqrt (8 * p.1 * p.2.2))).length ≤ 2 * W :=
      le_trans (natEnc_length_mono (Nat.sqrt_le_self _)) h8NLL
    exact le_trans (natEnc_length_add_le _ 2) (by rw [natEnc_length_two]; dsimp only [W] at hSqL ⊢; omega)
  have hLeftC := tmCountingBaseLeft_cost p
  have hRightC := tmCountingBaseRight_cost M p
  have hLeftT : tmCountingBaseLeft.timeOf p ≤ 8000 * W := hLeftC.1
  have hLeftS : tmCountingBaseLeft.spaceOf p ≤ 400 * W := hLeftC.2
  have hRightT : (tmCountingBaseRight M).timeOf p ≤ 10 ^ 13 * (M0 + W ^ 2) := hRightC.1
  have hRightS : (tmCountingBaseRight M).spaceOf p ≤ 10 ^ 6 * (MS + W) := hRightC.2
  dsimp only [tmCountingPrimeBase, TM2Spec.weaken]
  constructor
  · have hPairT := pair_t tmCountingBaseLeft (tmCountingBaseRight M) p hLeftT hRightT (l := 15 * W) (by omega)
    have hCondT := comp_t _ tmNatLe p hPairT (tmNatLe_timeOf_le (2 * (p.2.1 + 1), Nat.sqrt (8 * p.1 * p.2.2) + 2))
      (l := 18 * W) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; simp only [boolBitEnc, List.length_singleton]; omega)
    have hAll := cond_t _ (tmCountingBaseRight M) tmCountingBaseLeft p hCondT
      (t1 := 10 ^ 13 * (M0 + W ^ 2))
      (by split_ifs; exact hRightT; exact le_trans hLeftT (by omega))
      (l := 12 * W) (by split_ifs <;> omega)
    exact le_trans hAll (by dsimp only [Prod.fst, Prod.snd]; omega)
  · have hPairS := pair_s_flat tmCountingBaseLeft (tmCountingBaseRight M) p hLeftS hRightS
      (l := 15 * W) (s := 12 * 10 ^ 5 * (MS + W)) (by omega) (by omega) (by omega)
    have hCondS := comp_s_flat _ tmNatLe p hPairS (tmNatLe_spaceOf_le (2 * (p.2.1 + 1), Nat.sqrt (8 * p.1 * p.2.2) + 2))
      (l := 18 * W) (s := 15 * 10 ^ 5 * (MS + W))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; simp only [boolBitEnc, List.length_singleton]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
    exact cond_s_flat _ (tmCountingBaseRight M) tmCountingBaseLeft p hCondS
      (sb := 10 ^ 6 * (MS + W))
      (by split_ifs; exact hRightS; exact le_trans hLeftS (by omega))
      (l := 12 * W) (s := 2 * 10 ^ 6 * (MS + W)) (by split_ifs <;> omega) (by omega) (by omega)

attribute [irreducible] tmCountingPrimeBase

private noncomputable def tmFindPairPrimes (M : MulSpec) :
    TM2Spec natEnc nat2Enc (fun m =>
      (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime m,
       PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * m))) :=
  let m2 := TM2Spec.comp tmNatShiftL1 (tmFindBertrandPrime M)
  let mRaw := TM2Spec.pair (tmFindBertrandPrime M) m2
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmFindPairPrimes_cost (M : MulSpec) (m : ℕ) :
    let Lm := (natEnc m).length + 6
    (tmFindPairPrimes M).timeOf m ≤
      3 * 10 ^ 41 * (m + 1) * Lm ^ 27 * (mulTimeBound M (2 * Lm) + 1) ∧
    (tmFindPairPrimes M).spaceOf m ≤
      2 * 10 ^ 39 * (Lm ^ 27 + mulSpace M (2 * Lm)) := by
  set Lm := (natEnc m).length + 6
  set M0 := mulTimeBound M (2 * Lm)
  set MS := mulSpace M (2 * Lm)
  have hLm1 : 1 ≤ Lm := by dsimp only [Lm]; omega
  have hmL : (natEnc m).length ≤ Lm := by dsimp only [Lm]; omega
  have hLm_pow : Lm ≤ Lm ^ 27 := le_self_pow₀ hLm1 (by decide)
  have hLm_prod : Lm ≤ (m + 1) * (Lm ^ 27 * (M0 + 1)) :=
    le_trans hLm_pow (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega)))
  have h2mL : (natEnc (2 * m)).length + 4 ≤ Lm := by
    have h := natEnc_length_mul_le 2 m; rw [natEnc_length_two] at h
    dsimp only [Lm]; omega
  have hq1L : (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime m)).length ≤ Lm := by
    have hle := findBertrandPrimeAux_le m (m + 1)
    have hadd := natEnc_length_add_le (m + 1) m
    have hsuc := natEnc_length_succ_le m
    exact le_trans (natEnc_length_mono hle) (by dsimp only [Lm]; omega)
  have hq2L : (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * m))).length ≤ Lm + 1 := by
    have hle := findBertrandPrimeAux_le (2 * m) (2 * m + 1)
    have hadd := natEnc_length_add_le (2 * m + 1) (2 * m)
    have hsuc := natEnc_length_succ_le (2 * m)
    exact le_trans (natEnc_length_mono hle) (by omega)
  have hC1 := tmFindBertrandPrime_cost M m
  have hC2 := tmFindBertrandPrime_cost M (2 * m)
  dsimp only at hC1 hC2
  have hT1 : (tmFindBertrandPrime M).timeOf m ≤ 2 * 10 ^ 40 * ((m + 1) * (Lm ^ 27 * (M0 + 1))) := by
    have hp : ((natEnc m).length + 4) ^ 27 ≤ Lm ^ 27 := Nat.pow_le_pow_left (by dsimp only [Lm]; omega) 27
    have hm : mulTimeBound M (2 * ((natEnc m).length + 4)) ≤ M0 := mulTimeBound_mono M (by dsimp only [Lm]; omega)
    have hpr := Nat.mul_le_mul hp (by omega : mulTimeBound M (2 * ((natEnc m).length + 4)) + 1 ≤ M0 + 1)
    have h1 := Nat.mul_le_mul_left (2 * 10 ^ 40) (Nat.mul_le_mul_left (m + 1) hpr)
    have hr1 : 2 * 10 ^ 40 * (m + 1) * ((natEnc m).length + 4) ^ 27 * (mulTimeBound M (2 * ((natEnc m).length + 4)) + 1) =
        2 * 10 ^ 40 * ((m + 1) * (((natEnc m).length + 4) ^ 27 * (mulTimeBound M (2 * ((natEnc m).length + 4)) + 1))) := by ring
    rw [hr1] at hC1; exact le_trans hC1.1 h1
  have hS1 : (tmFindBertrandPrime M).spaceOf m ≤ 10 ^ 39 * (Lm ^ 27 + MS) := by
    have hp : ((natEnc m).length + 4) ^ 27 ≤ Lm ^ 27 := Nat.pow_le_pow_left (by dsimp only [Lm]; omega) 27
    have hms : mulSpace M (2 * ((natEnc m).length + 4)) ≤ MS := mulSpace_mono M (by dsimp only [Lm]; omega)
    exact le_trans hC1.2 (Nat.mul_le_mul_left _ (by omega))
  have hT2 : (tmFindBertrandPrime M).timeOf (2 * m) ≤ 4 * 10 ^ 40 * ((m + 1) * (Lm ^ 27 * (M0 + 1))) := by
    have hp : ((natEnc (2 * m)).length + 4) ^ 27 ≤ Lm ^ 27 := Nat.pow_le_pow_left h2mL 27
    have hm : mulTimeBound M (2 * ((natEnc (2 * m)).length + 4)) ≤ M0 := mulTimeBound_mono M (by omega)
    have hpr := Nat.mul_le_mul hp (by omega : mulTimeBound M (2 * ((natEnc (2 * m)).length + 4)) + 1 ≤ M0 + 1)
    have h1 := Nat.mul_le_mul (by omega : 2 * m + 1 ≤ 2 * (m + 1)) hpr
    have h2 := Nat.mul_le_mul_left (2 * 10 ^ 40) h1
    have hr1 : 2 * 10 ^ 40 * (2 * m + 1) * ((natEnc (2 * m)).length + 4) ^ 27 * (mulTimeBound M (2 * ((natEnc (2 * m)).length + 4)) + 1) =
        2 * 10 ^ 40 * ((2 * m + 1) * (((natEnc (2 * m)).length + 4) ^ 27 * (mulTimeBound M (2 * ((natEnc (2 * m)).length + 4)) + 1))) := by ring
    have hr2 : 2 * 10 ^ 40 * (2 * (m + 1) * (Lm ^ 27 * (M0 + 1))) =
        4 * 10 ^ 40 * ((m + 1) * (Lm ^ 27 * (M0 + 1))) := by ring
    rw [hr1] at hC2; rw [hr2] at h2; exact le_trans hC2.1 h2
  have hS2 : (tmFindBertrandPrime M).spaceOf (2 * m) ≤ 10 ^ 39 * (Lm ^ 27 + MS) := by
    have hp : ((natEnc (2 * m)).length + 4) ^ 27 ≤ Lm ^ 27 := Nat.pow_le_pow_left h2mL 27
    have hms : mulSpace M (2 * ((natEnc (2 * m)).length + 4)) ≤ MS := mulSpace_mono M (by omega)
    exact le_trans hC2.2 (Nat.mul_le_mul_left _ (by omega))
  dsimp only [tmFindPairPrimes, TM2Spec.weaken]
  constructor
  · have hM2T := comp_t tmNatShiftL1 (tmFindBertrandPrime M) m (tmNatShiftL1_timeOf_le m) hT2
      (l := 5 * Lm) (by dsimp only [Lm] at h2mL hq2L ⊢; omega)
    have hAll := pair_t (tmFindBertrandPrime M) _ m hT1 hM2T (l := 5 * Lm)
      (by dsimp only [Lm] at hq1L hq2L ⊢; omega)
    have hrFinal : 3 * 10 ^ 41 * (m + 1) * Lm ^ 27 * (M0 + 1) =
        3 * 10 ^ 41 * ((m + 1) * (Lm ^ 27 * (M0 + 1))) := by ring
    rw [hrFinal]
    exact le_trans hAll (by omega)
  · have hM2S := comp_s_flat tmNatShiftL1 (tmFindBertrandPrime M) m (tmNatShiftL1_spaceOf_le m) hS2
      (l := 5 * Lm) (s := 15 * 10 ^ 38 * (Lm ^ 27 + MS))
      (by omega)
      (by omega) (by omega)
    exact pair_s_flat (tmFindBertrandPrime M) _ m hS1 hM2S
      (l := 5 * Lm) (s := 2 * 10 ^ 39 * (Lm ^ 27 + MS))
      (by dsimp only [Lm] at hq1L hq2L ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmFindPairPrimes

/-- Deterministic `FinTM2` machine finding the two Bertrand CRT primes `(q₁, q₂)` for `(n, (D, L))`. -/
noncomputable def tmFindCountingPrimes (M : MulSpec) :
    TM2Spec nat3Enc nat2Enc (fun p => findCountingPrimes p.1 p.2.1 p.2.2) :=
  let mRaw := TM2Spec.comp (tmCountingPrimeBase M) (tmFindPairPrimes M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmFindCountingPrimes_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let M₀ := countingPrimeBase p.1 p.2.1 p.2.2
    let W := max (natEnc p.1).length (max (natEnc p.2.1).length (natEnc p.2.2).length) + 6
    (tmFindCountingPrimes M).timeOf p ≤
      10 ^ 42 * (M₀ + 1) * (3 * W) ^ 27 * (mulTimeBound M (6 * W) + 1) ∧
    (tmFindCountingPrimes M).spaceOf p ≤
      10 ^ 40 * ((3 * W) ^ 27 + mulSpace M (6 * W)) := by
  set M₀ := countingPrimeBase p.1 p.2.1 p.2.2
  set W := max (natEnc p.1).length (max (natEnc p.2.1).length (natEnc p.2.2).length) + 6
  set W0 := max (natEnc p.1).length (max (natEnc p.2.1).length (natEnc p.2.2).length) + 4
  set M1 := mulTimeBound M (6 * W)
  set MS := mulSpace M (6 * W)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hW0_le : W0 ≤ W := by dsimp only [W0, W]; omega
  have hInL : (nat3Enc p).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only [W]; omega
  have hM0L : (natEnc M₀).length + 6 ≤ 3 * W := by
    have hL1 : (natEnc (2 * (p.2.1 + 1))).length ≤ 2 * W0 := by
      have h1 := natEnc_length_mul_le 2 (p.2.1 + 1)
      have h2 := natEnc_length_succ_le p.2.1
      rw [natEnc_length_two] at h1; dsimp only [W0]; omega
    have hR1 : (natEnc (Nat.sqrt (8 * p.1 * p.2.2) + 2)).length ≤ 3 * W0 := by
      have h8L : (natEnc 8).length = 4 := by decide
      have h8NL : (natEnc (8 * p.1)).length ≤ W0 + 1 :=
        le_trans (natEnc_length_mul_le 8 p.1) (by rw [h8L]; dsimp only [W0]; omega)
      have h8NLL : (natEnc (8 * p.1 * p.2.2)).length ≤ 2 * W0 :=
        le_trans (natEnc_length_mul_le (8 * p.1) p.2.2) (by dsimp only [W0] at h8NL ⊢; omega)
      have hSqL : (natEnc (Nat.sqrt (8 * p.1 * p.2.2))).length ≤ 2 * W0 :=
        le_trans (natEnc_length_mono (Nat.sqrt_le_self _)) h8NLL
      exact le_trans (natEnc_length_add_le _ 2) (by rw [natEnc_length_two]; dsimp only [W0] at hSqL ⊢; omega)
    have hM0L_raw : (natEnc M₀).length ≤ 3 * W0 := by
      dsimp only [M₀, countingPrimeBase]
      rcases le_total (2 * (p.2.1 + 1)) (Nat.sqrt (8 * p.1 * p.2.2) + 2) with h | h
      · rw [max_eq_right h]; exact hR1
      · rw [max_eq_left h]; omega
    dsimp only [W0, W] at hM0L_raw ⊢; omega
  have hOutL : (nat2Enc (findCountingPrimes p.1 p.2.1 p.2.2)).length ≤ 12 * W := by
    rw [nat2Enc_length]; dsimp only [findCountingPrimes, Prod.fst, Prod.snd]
    have hq1 := findBertrandPrimeAux_le M₀ (M₀ + 1)
    have hq2 := findBertrandPrimeAux_le (2 * M₀) (2 * M₀ + 1)
    have h1 : (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime M₀)).length ≤ (natEnc M₀).length + 3 := by
      have := natEnc_length_add_le (M₀ + 1) M₀
      have := natEnc_length_succ_le M₀
      exact le_trans (natEnc_length_mono hq1) (by omega)
    have h2 : (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * M₀))).length ≤ (natEnc M₀).length + 5 := by
      have := natEnc_length_add_le (2 * M₀ + 1) (2 * M₀)
      have := natEnc_length_succ_le (2 * M₀)
      have := natEnc_length_mul_le 2 M₀
      rw [natEnc_length_two] at this
      exact le_trans (natEnc_length_mono hq2) (by omega)
    dsimp only [M₀] at h1 h2 hM0L; omega
  have hW_pow : 3 * W ≤ (3 * W) ^ 27 := le_self_pow₀ (by omega) (by decide)
  have hW2_pow : W ^ 2 ≤ (3 * W) ^ 27 := by
    have h1 : W ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 ≤ (3 * W) ^ 27 := Nat.pow_le_pow_right (by omega) (by decide)
    exact le_trans h1 h2
  have hBaseC := tmCountingPrimeBase_cost M p
  have hPairC := tmFindPairPrimes_cost M M₀
  dsimp only at hBaseC hPairC
  have hBaseT : (tmCountingPrimeBase M).timeOf p ≤ 2 * 10 ^ 14 * ((M₀ + 1) * ((3 * W) ^ 27 * (M1 + 1))) := by
    have hm : mulTimeBound M (4 * W0) ≤ M1 := mulTimeBound_mono M (by omega)
    have h1 : mulTimeBound M (4 * W0) + W0 ^ 2 ≤ (3 * W) ^ 27 * (M1 + 1) := by
      have hW02 : W0 ^ 2 ≤ (3 * W) ^ 27 := le_trans (Nat.pow_le_pow_left hW0_le 2) hW2_pow
      have hpos : 1 ≤ (3 * W) ^ 27 := Nat.one_le_pow 27 (3 * W) (by omega)
      have hM1_le : M1 ≤ (3 * W) ^ 27 * M1 := Nat.le_mul_of_pos_left M1 hpos
      have hr : (3 * W) ^ 27 * (M1 + 1) = (3 * W) ^ 27 * M1 + (3 * W) ^ 27 := by ring
      omega
    have h2 : (3 * W) ^ 27 * (M1 + 1) ≤ (M₀ + 1) * ((3 * W) ^ 27 * (M1 + 1)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans hBaseC.1 (Nat.mul_le_mul_left _ (le_trans h1 h2))
  have hBaseS : (tmCountingPrimeBase M).spaceOf p ≤ 2 * 10 ^ 6 * ((3 * W) ^ 27 + MS) := by
    have hBaseS0 : (tmCountingPrimeBase M).spaceOf p ≤ 2 * 10 ^ 6 * (mulSpace M (4 * W0) + W0) := hBaseC.2
    have hms : mulSpace M (4 * W0) ≤ MS := mulSpace_mono M (by omega)
    exact le_trans hBaseS0 (Nat.mul_le_mul_left _ (by omega))
  have hPairT : (tmFindPairPrimes M).timeOf M₀ ≤ 3 * 10 ^ 41 * ((M₀ + 1) * ((3 * W) ^ 27 * (M1 + 1))) := by
    have hp : ((natEnc M₀).length + 6) ^ 27 ≤ (3 * W) ^ 27 := Nat.pow_le_pow_left hM0L 27
    have hm : mulTimeBound M (2 * ((natEnc M₀).length + 6)) ≤ M1 := mulTimeBound_mono M (by omega)
    have hpr := Nat.mul_le_mul hp (by omega : mulTimeBound M (2 * ((natEnc M₀).length + 6)) + 1 ≤ M1 + 1)
    have h1 := Nat.mul_le_mul_left (3 * 10 ^ 41) (Nat.mul_le_mul_left (M₀ + 1) hpr)
    have hr1 : 3 * 10 ^ 41 * (M₀ + 1) * ((natEnc M₀).length + 6) ^ 27 * (mulTimeBound M (2 * ((natEnc M₀).length + 6)) + 1) =
        3 * 10 ^ 41 * ((M₀ + 1) * (((natEnc M₀).length + 6) ^ 27 * (mulTimeBound M (2 * ((natEnc M₀).length + 6)) + 1))) := by ring
    rw [hr1] at hPairC; exact le_trans hPairC.1 h1
  have hPairS : (tmFindPairPrimes M).spaceOf M₀ ≤ 2 * 10 ^ 39 * ((3 * W) ^ 27 + MS) := by
    have hp : ((natEnc M₀).length + 6) ^ 27 ≤ (3 * W) ^ 27 := Nat.pow_le_pow_left hM0L 27
    have hms : mulSpace M (2 * ((natEnc M₀).length + 6)) ≤ MS := mulSpace_mono M (by omega)
    exact le_trans hPairC.2 (Nat.mul_le_mul_left _ (by omega))
  dsimp only [tmFindCountingPrimes, TM2Spec.weaken]
  constructor
  · have hAll := comp_t (tmCountingPrimeBase M) (tmFindPairPrimes M) p hBaseT hPairT (l := 24 * W)
      (by change (nat3Enc p).length + (natEnc M₀).length + (nat2Enc (findCountingPrimes p.1 p.2.1 p.2.2)).length + 1 ≤ _; omega)
    have hW_prod : W ≤ (M₀ + 1) * ((3 * W) ^ 27 * (M1 + 1)) :=
      le_trans (by omega : W ≤ 3 * W) (le_trans hW_pow (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega))))
    have hrFinal : 10 ^ 42 * (M₀ + 1) * (3 * W) ^ 27 * (M1 + 1) =
        10 ^ 42 * ((M₀ + 1) * ((3 * W) ^ 27 * (M1 + 1))) := by ring
    rw [hrFinal]
    exact le_trans hAll (by omega)
  · exact comp_s_flat (tmCountingPrimeBase M) (tmFindPairPrimes M) p hBaseS hPairS
      (l := 24 * W) (s := 10 ^ 40 * ((3 * W) ^ 27 + MS))
      (by change (nat3Enc p).length + (natEnc M₀).length + (nat2Enc (findCountingPrimes p.1 p.2.1 p.2.2)).length + 1 ≤ _; omega)
      (by omega) (by omega)

attribute [irreducible] tmFindCountingPrimes

end CountingPrimesSection

end PrimeFinTM2.TM2.PrimeCounting
