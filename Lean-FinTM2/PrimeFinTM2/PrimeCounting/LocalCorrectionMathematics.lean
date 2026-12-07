import PrimeFinTM2.PrimeCounting.ApproximateSiftedCounts
import PrimeMTM.LegendreSieve

/-!
# Local Correction Mathematics & Dirichlet Hyperbola Bound (Section 5, Theorem 5)

Formalizes the exact local correction on the disagreement neighborhoods `E` from Section 5 of
`Paper/main.tex`:

1. **Exact Algebraic Identity (`legendreSum_eq_approx_add_localCorr`)**:
   Under `1 ≤ n`, `(natEnc n).length + 1 ≤ L`, `2 * L + 4 ≤ T ≤ n`, `2 ≤ W₂`,
   `Δ₀ = disagreementRadius n L T`, `2 * Δ₀ + 1 < W₂`, and `1 ≤ j ≤ n / W₂`:
   `PrimeMTM.legendreSum (j * W₂ - 1) (PrimeMTM.primorial (Nat.sqrt n))`
   `= approxSiftedCountExact L T n ((Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime) (logApprox L T (j * W₂ - 1))`
   `  + localCorrForJ L T n W₂ (Nat.sqrt n) Δ₀ j`.

2. **Dirichlet Hyperbola Bound on `E` (`sum_divisors_E_le`)**:
   Purely elementary `ℕ` proof that
   `∑_{m ∈ E} τ(m) ≤ 2 * (2 * Δ₀ + 1) * W₂.divisors.card * (S + (n / W₂) * (Nat.log 2 S + 1))`
   where `S = Nat.sqrt (2 * n) + 1`, plus `squarefree_card_divisors_eq_two_pow` showing
   `W₂.divisors.card = 2 ^ W₂.primeFactors.card` when `Squarefree W₂`.

3. **Executable 3-Stage Local Correction Pipeline (`localCorrectionPairs`)**:
   - Stage 1: Arithmetic-progression congruence emission `genCongRecs` solving `j * W₂ + u ≡ Δ₀ + 1 (mod p)`
     for each `p ∈ primes` and `u ∈ [0, 2 * Δ₀]`.
   - Stage 2: Sorting emitted `(key, p)` records by `key = (j - 1) * (2 * Δ₀ + 1) + u` via `mergeSortNatPair`.
   - Stage 3: Single linear lockstep scan over `(j, u)` expanding squarefree divisors via list-doubling
     `expandSqfreeDivs` and accumulating `(pos, neg) : ℕ × ℕ` with `(pos : ℤ) - (neg : ℤ) = localCorrForJ ...`.
-/

open Finset BigOperators ArithmeticFunction
open PrimeFinTM2.TM2 PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.PrimeCounting

/-! ## Section 1: Disagreement Radius & Exact Local Correction Formula -/

/-- Disagreement radius `Δ₀ = ⌊6 n (L + 1) / T⌋ + 2`, strictly exceeding the bound
`6 n (L + 1) / T` of `logApprox_disagreement_window`. -/
def disagreementRadius (n L T : ℕ) : ℕ :=
  (6 * n * (L + 1)) / T + 2

/-- Valid-window predicate for `(j, u)`: `m = j * W₂ + u - (Δ₀ + 1)` lies in `[1, 2 * n]`. -/
def validM (n W₂ Δ₀ j u : ℕ) : Bool :=
  decide (Δ₀ + 2 ≤ j * W₂ + u ∧ j * W₂ + u ≤ 2 * n + Δ₀ + 1)

/-- Integer `m = j * W₂ + u - (Δ₀ + 1)` associated to `(j, u)` (for `u ∈ [0, 2 * Δ₀]`,
`t = u - (Δ₀ + 1) ∈ [-Δ₀ - 1, Δ₀ - 1]`). -/
def mOfJU (W₂ Δ₀ j u : ℕ) : ℕ :=
  j * W₂ + u - (Δ₀ + 1)

lemma validM_iff (n W₂ Δ₀ j u : ℕ) :
    validM n W₂ Δ₀ j u = true ↔
      Δ₀ + 2 ≤ j * W₂ + u ∧ j * W₂ + u ≤ 2 * n + Δ₀ + 1 := by
  simp [validM]

lemma mOfJU_pos_and_le {n W₂ Δ₀ j u : ℕ} (hv : validM n W₂ Δ₀ j u = true) :
    1 ≤ mOfJU W₂ Δ₀ j u ∧ mOfJU W₂ Δ₀ j u ≤ 2 * n := by
  rw [validM_iff] at hv
  unfold mOfJU
  omega

lemma validM_of_bounds {n W₂ Δ₀ j u : ℕ}
    (h2Δ : 2 * Δ₀ + 1 < W₂) (hΔn : Δ₀ ≤ n)
    (hj1 : 1 ≤ j) (hjJ : j ≤ n / W₂) (hu : u < 2 * Δ₀ + 1) :
    validM n W₂ Δ₀ j u = true := by
  rw [validM_iff]
  have hjW : j * W₂ ≤ n := le_trans (Nat.mul_le_mul_right W₂ hjJ) (Nat.div_mul_le_self n W₂)
  have hjW_lo : W₂ ≤ j * W₂ := Nat.le_mul_of_pos_left W₂ hj1
  omega

/-- Local correction contribution for a single divisor `d` of `gcd(m, Π₀)` at `(j, u)`. -/
def localCorrTerm (L T n W₂ Δ₀ j u d : ℕ) : ℤ :=
  let m := mOfJU W₂ Δ₀ j u
  let k := m / d
  let x := j * W₂ - 1
  if k ≤ n then
    (moebius d : ℤ) *
      ((if u ≤ Δ₀ then (1 : ℤ) else 0) -
       (if logApprox L T k + ∑ p ∈ d.primeFactors, logApprox L T p ≤ logApprox L T x then 1 else 0))
  else 0

/-- Local correction at a single neighborhood point `(j, u)`. -/
def localCorrAtM (L T n W₂ z₀ Δ₀ j u : ℕ) : ℤ :=
  if validM n W₂ Δ₀ j u = true then
    ∑ d ∈ (Nat.gcd (mOfJU W₂ Δ₀ j u) (PrimeMTM.primorial z₀)).divisors,
      localCorrTerm L T n W₂ Δ₀ j u d
  else 0

/-- Total local correction for block boundary `j` (`x = j * W₂ - 1`). -/
def localCorrForJ (L T n W₂ z₀ Δ₀ j : ℕ) : ℤ :=
  ∑ u ∈ Finset.range (2 * Δ₀ + 1), localCorrAtM L T n W₂ z₀ Δ₀ j u

/-- Helper: `⌊x / d⌋` as an indicator sum over `k ∈ Icc 1 n` when `x ≤ n` and `1 ≤ d`. -/
private lemma div_eq_sum_Icc {x n d : ℕ} (hxn : x ≤ n) (hd : 1 ≤ d) :
    ((x / d : ℕ) : ℤ) = ∑ k ∈ Finset.Icc 1 n, if k * d ≤ x then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole]
  congr 1
  have hfilt : (Finset.Icc 1 n).filter (fun k => k * d ≤ x) = Finset.Icc 1 (x / d) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hkd⟩
      exact ⟨hk1, (Nat.le_div_iff_mul_le hd).mpr hkd⟩
    · rintro ⟨hk1, hkd⟩
      have hmul : k * d ≤ x := (Nat.le_div_iff_mul_le hd).mp hkd
      have hkn : k ≤ n := le_trans (Nat.le_mul_of_pos_right k hd) (le_trans hmul hxn)
      exact ⟨⟨hk1, hkn⟩, hmul⟩
  rw [hfilt, Nat.card_Icc]
  simp

private lemma squarefree_primorial_local (z₀ : ℕ) : Squarefree (PrimeMTM.primorial z₀) := by
  set S := (Finset.Icc 1 z₀).filter Nat.Prime
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  unfold PrimeMTM.primorial
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hmem : p ∈ S := by
    have h1 : p ∣ ∏ q ∈ S, q := dvd_trans (dvd_mul_left p p) hdvd
    rw [hp.prime.dvd_finsetProd_iff] at h1
    rcases h1 with ⟨q, hq, hpq⟩
    have hEq := (Nat.prime_dvd_prime_iff_eq hp (hS_prime q hq)).mp hpq
    rwa [hEq]
  have hprod_eq : ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S id hmem).symm
  rw [hprod_eq] at hdvd
  have hdvd2 : p ∣ ∏ q ∈ S.erase p, q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
  rw [hp.prime.dvd_finsetProd_iff] at hdvd2
  rcases hdvd2 with ⟨q, hq, hpq⟩
  rcases Finset.mem_erase.mp hq with ⟨hne, hqS⟩
  exact hne ((Nat.prime_dvd_prime_iff_eq hp (hS_prime q hqS)).mp hpq).symm

private lemma cardFactors_prod_primes_local {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    ArithmeticFunction.cardFactors (∏ p ∈ A, p) = A.card := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_p : a.Prime := hA a (Finset.mem_cons_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hA p (Finset.mem_cons_of_mem hp)
    have hs_pos : ∏ p ∈ s, p ≠ 0 := Nat.ne_of_gt (Finset.prod_pos fun p hp => (hs_p p hp).pos)
    rw [Finset.prod_cons, Finset.card_cons,
      ArithmeticFunction.cardFactors_mul ha_p.ne_zero hs_pos,
      ArithmeticFunction.cardFactors_apply_prime ha_p, ih hs_p]
    omega

/-- Helper: `2 ^ d.primeFactors.card ≤ d` for any `1 ≤ d`. -/
private lemma two_pow_card_primeFactors_le {d : ℕ} (hd : 1 ≤ d) :
    2 ^ d.primeFactors.card ≤ d := by
  have hsq_le : ∏ p ∈ d.primeFactors, p ≤ d := by
    have hdvd : (∏ p ∈ d.primeFactors, p) ∣ d := Nat.prod_primeFactors_dvd d
    exact Nat.le_of_dvd hd hdvd
  have h2le : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    calc 2 ^ d.primeFactors.card
        = ∏ _p ∈ d.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ d.primeFactors, p := by
          gcongr with p hp
          exact (Nat.prime_of_mem_primeFactors hp).two_le
  exact le_trans h2le hsq_le

/-- Helper: `d ≤ n` and `(natEnc n).length + 1 ≤ L` implies `d.primeFactors.card ≤ L`. -/
private lemma card_primeFactors_le_of_le_n {d n L : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hL : (natEnc n).length + 1 ≤ L) :
    d.primeFactors.card ≤ L := by
  have h2pow : 2 ^ d.primeFactors.card ≤ n := le_trans (two_pow_card_primeFactors_le hd) hdn
  have hnlt : n < 2 ^ L := by
    have hlog := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hlog_eq : Nat.log 2 n ≤ (natEnc n).length := by
      rw [natLog2_eq_natEnc_length_sub_one]; omega
    exact lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlt : 2 ^ d.primeFactors.card < 2 ^ L := lt_of_le_of_lt h2pow hnlt
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt)

/-- **Exact Algebraic Identity (Section 5, proof of Theorem 5)**:
For every block boundary `x = j * W₂ - 1` (`1 ≤ j ≤ n / W₂`), the exact Legendre sum
`C(x, Π₀)` equals the approximate sifted count `C̃(f(x))` plus `localCorrForJ`. -/
theorem legendreSum_eq_approx_add_localCorr {L T n W₂ j : ℕ}
    (hn : 1 ≤ n) (hL : (natEnc n).length + 1 ≤ L)
    (hTlo : 2 * L + 4 ≤ T) (hTn : T ≤ n)
    (h2Δ : 2 * disagreementRadius n L T + 1 < W₂)
    (hj1 : 1 ≤ j) (hjJ : j ≤ n / W₂) :
    let z₀ := Nat.sqrt n
    let Δ₀ := disagreementRadius n L T
    PrimeMTM.legendreSum (j * W₂ - 1) (PrimeMTM.primorial z₀) =
      approxSiftedCountExact L T n ((Finset.Icc 1 z₀).filter Nat.Prime) (logApprox L T (j * W₂ - 1)) +
      localCorrForJ L T n W₂ z₀ Δ₀ j := by
  set z₀ := Nat.sqrt n
  set Δ₀ := disagreementRadius n L T
  set Pi₀ := PrimeMTM.primorial z₀
  set x := j * W₂ - 1
  have hW2_pos : 1 ≤ W₂ := by omega
  have hPi₀_pos : 0 < Pi₀ := PrimeMTM.primorial_pos z₀
  have hPi₀_sqf : Squarefree Pi₀ := squarefree_primorial_local z₀
  have hjW_lo : W₂ ≤ j * W₂ := Nat.le_mul_of_pos_left W₂ hj1
  have hjW_hi : j * W₂ ≤ n := le_trans (Nat.mul_le_mul_right W₂ hjJ) (Nat.div_mul_le_self n W₂)
  have hx1 : 1 ≤ x := by dsimp only [x]; omega
  have hxn : x ≤ n := by dsimp only [x]; omega
  -- Rewrite both `legendreSum` and `approxSiftedCountExact` as double sums over `d ∈ Pi₀.divisors`, `k ∈ Icc 1 n`
  have hLeg : PrimeMTM.legendreSum x Pi₀ =
      ∑ d ∈ Pi₀.divisors, ∑ k ∈ Finset.Icc 1 n,
        (moebius d : ℤ) * (if k * d ≤ x then (1 : ℤ) else 0) := by
    unfold PrimeMTM.legendreSum
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hPi₀_pos
    rw [div_eq_sum_Icc hxn hd1, Finset.mul_sum]
  have hApprox : approxSiftedCountExact L T n ((Finset.Icc 1 z₀).filter Nat.Prime) (logApprox L T x) =
      ∑ d ∈ Pi₀.divisors, ∑ k ∈ Finset.Icc 1 n,
        (moebius d : ℤ) *
          (if logApprox L T k + ∑ p ∈ d.primeFactors, logApprox L T p ≤ logApprox L T x then (1 : ℤ) else 0) := by
    rw [approxSiftedCountExact_eq_divisors]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  -- Difference `legendreSum - approxSiftedCountExact`
  suffices hdiff :
      ∑ d ∈ Pi₀.divisors, ∑ k ∈ Finset.Icc 1 n,
        (moebius d : ℤ) *
          ((if k * d ≤ x then (1 : ℤ) else 0) -
           (if logApprox L T k + ∑ p ∈ d.primeFactors, logApprox L T p ≤ logApprox L T x then 1 else 0)) =
      localCorrForJ L T n W₂ z₀ Δ₀ j by
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff
    linarith [hLeg, hApprox, hdiff]
  -- Define the disagreement summand `F k d`
  let F : ℕ → ℕ → ℤ := fun k d =>
    (moebius d : ℤ) *
      ((if k * d ≤ x then (1 : ℤ) else 0) -
       (if logApprox L T k + ∑ p ∈ d.primeFactors, logApprox L T p ≤ logApprox L T x then 1 else 0))
  -- Key property: whenever `F k d ≠ 0` (for `d ∈ Pi₀.divisors`, `k ∈ Icc 1 n`),
  -- `k * d` lies in `[j * W₂ - (Δ₀ + 1), j * W₂ + Δ₀ - 1]` and in `[1, 2 * n]`.
  have hwindow : ∀ d ∈ Pi₀.divisors, ∀ k ∈ Finset.Icc 1 n, F k d ≠ 0 →
      1 ≤ k * d ∧ k * d ≤ 2 * n ∧
      j * W₂ - (Δ₀ + 1) ≤ k * d ∧ k * d ≤ j * W₂ + Δ₀ - 1 := by
    intro d hd k hk hne
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hd_dvd : d ∣ Pi₀ := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hPi₀_pos
    have hd_sqf : Squarefree d := hPi₀_sqf.squarefree_of_dvd hd_dvd
    have hdis : (k * d ≤ x) ≠ (logApprox L T k + ∑ p ∈ d.primeFactors, logApprox L T p ≤ logApprox L T x) := by
      intro heq
      apply hne
      dsimp only [F]
      have hiff : (k * d ≤ x) ↔ (logApprox L T k + ∑ p ∈ d.primeFactors, logApprox L T p ≤ logApprox L T x) :=
        heq.to_iff
      by_cases h1 : k * d ≤ x
      · have h2 := hiff.mp h1; simp [h1, h2]
      · have h2 : ¬ (logApprox L T k + ∑ p ∈ d.primeFactors, logApprox L T p ≤ logApprox L T x) :=
          fun h => h1 (hiff.mpr h)
        simp [h1, h2]
    have hkd1 : 1 ≤ k * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    -- Show `k * d ≤ 2 * n` and `d.primeFactors.card ≤ L`
    have hkd_2n_and_ω : k * d ≤ 2 * n ∧ d.primeFactors.card ≤ L := by
      by_cases hle : k * d ≤ x
      · have hd_le_n : d ≤ n := le_trans (Nat.le_mul_of_pos_left d hk1) (le_trans hle hxn)
        exact ⟨by omega, card_primeFactors_le_of_le_n hd1 hd_le_n hL⟩
      · have hfle : logApprox L T k + ∑ p ∈ d.primeFactors, logApprox L T p ≤ logApprox L T x := by
          by_contra hnf; exact hdis (propext (iff_of_false hle hnf))
        have hfx_fn : logApprox L T x ≤ logApprox L T n := logApprox_mono L T hxn
        have hSub : d.primeFactors ⊆ (Finset.Icc 1 z₀).filter Nat.Prime := by
          intro p hp
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hp_dvd : p ∣ Pi₀ := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd_dvd
          have hp_le : p ≤ z₀ := (PrimeMTM.prime_dvd_primorial_iff hp_pr).mp hp_dvd
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_lt.le, hp_le⟩, hp_pr⟩
        have hS_pr : ∀ p ∈ (Finset.Icc 1 z₀).filter Nat.Prime, p.Prime ∧ p ≤ n := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpI, hpP⟩
          exact ⟨hpP, le_trans (Finset.mem_Icc.mp hpI).2 (Nat.sqrt_le_self n)⟩
        have hprod_d : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sqf
        have hbd := approxSiftedCountExact_prod_le_two_n hn hL hTlo hTn hS_pr hk
          (Finset.mem_powerset.mpr hSub) (le_trans hfle hfx_fn)
        rw [hprod_d] at hbd
        exact ⟨hbd.2, hbd.1⟩
    have hT_pos : 0 < T := by omega
    have hspec_f : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * n →
        |(logApprox L T m : ℝ) - (T : ℝ) * (Real.log (m : ℝ) / Real.log 2)| ≤ 2 :=
      fun m hm1 hm2n => logApprox_spec L T n m hm1 hm2n hL (by omega) hTn
    have hreal := logApprox_disagreement_window hT_pos hx1 hxn hk1 hd1 hd_sqf
      hkd_2n_and_ω.1 hkd_2n_and_ω.2 (logApprox L T) hspec_f hdis
    -- Convert `|((k * d : ℕ) : ℝ) - (x : ℝ)| ≤ 6 * n * (L + 1) / T` to `ℕ` bounds using `Δ₀ = (6*n*(L+1))/T + 2`
    have hdiv_lt : 6 * (n : ℝ) * ((L : ℝ) + 1) / (T : ℝ) < (Δ₀ : ℝ) := by
      have hT_r : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
      rw [div_lt_iff₀ hT_r]
      have hnat : 6 * n * (L + 1) < Δ₀ * T := by
        dsimp only [Δ₀, disagreementRadius]
        have hmod : 6 * n * (L + 1) < ((6 * n * (L + 1)) / T + 1) * T := by
          have := Nat.div_add_mod (6 * n * (L + 1)) T
          have := Nat.mod_lt (6 * n * (L + 1)) hT_pos
          nlinarith
        nlinarith
      have hnat_r : ((6 * n * (L + 1) : ℕ) : ℝ) < ((Δ₀ * T : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hnat_r
      linarith
    have habs_lt : |((k * d : ℕ) : ℝ) - (x : ℝ)| < (Δ₀ : ℝ) := lt_of_le_of_lt hreal hdiv_lt
    have habs_pair := abs_lt.mp habs_lt
    have hlo_r : (x : ℝ) - (Δ₀ : ℝ) < ((k * d : ℕ) : ℝ) := by linarith
    have hhi_r : ((k * d : ℕ) : ℝ) < (x : ℝ) + (Δ₀ : ℝ) := by linarith
    have hlo_n : x - Δ₀ ≤ k * d := by
      by_cases hxd : Δ₀ ≤ x
      · have h1 : ((x - Δ₀ : ℕ) : ℝ) < ((k * d : ℕ) : ℝ) := by
          rw [Nat.cast_sub hxd]; exact hlo_r
        have h2 : x - Δ₀ < k * d := by exact_mod_cast h1
        omega
      · omega
    have hhi_n : k * d ≤ x + Δ₀ := by
      have h1 : ((k * d : ℕ) : ℝ) < ((x + Δ₀ : ℕ) : ℝ) := by rw [Nat.cast_add]; exact hhi_r
      have h2 : k * d < x + Δ₀ := by exact_mod_cast h1
      omega
    exact ⟨hkd1, hkd_2n_and_ω.1, by dsimp only [x] at hlo_n; omega, by dsimp only [x] at hhi_n; omega⟩
  -- Rewrite the RHS `localCorrForJ` into a sigma-sum over `(u, d)` and match via bijection with `(d, k)`
  have hRHS_eq : localCorrForJ L T n W₂ z₀ Δ₀ j =
      ∑ u ∈ Finset.range (2 * Δ₀ + 1),
        ∑ d ∈ Pi₀.divisors,
          if validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u ∧ mOfJU W₂ Δ₀ j u / d ≤ n then
            F (mOfJU W₂ Δ₀ j u / d) d
          else 0 := by
    unfold localCorrForJ localCorrAtM
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_lt : u < 2 * Δ₀ + 1 := Finset.mem_range.mp hu
    by_cases hv : validM n W₂ Δ₀ j u = true
    · simp only [hv, true_and, ↓reduceIte]
      have hm_pos : 1 ≤ mOfJU W₂ Δ₀ j u := (mOfJU_pos_and_le hv).1
      have hdiv_eq : (Nat.gcd (mOfJU W₂ Δ₀ j u) Pi₀).divisors =
          Pi₀.divisors.filter (fun d => d ∣ mOfJU W₂ Δ₀ j u) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq]
        constructor
        · rintro ⟨⟨hdm, hdP⟩, _⟩; exact ⟨⟨hdP, Nat.ne_of_gt hPi₀_pos⟩, hdm⟩
        · rintro ⟨⟨hdP, _⟩, hdm⟩; exact ⟨⟨hdm, hdP⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left Pi₀ hm_pos)⟩
      rw [hdiv_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hdm : d ∣ mOfJU W₂ Δ₀ j u
      · simp only [hdm, true_and, ↓reduceIte]
        by_cases hkn : mOfJU W₂ Δ₀ j u / d ≤ n
        · simp only [hkn, ↓reduceIte]
          unfold localCorrTerm
          simp only [hkn, ↓reduceIte]
          dsimp only [F]
          have hm_eq : mOfJU W₂ Δ₀ j u / d * d = mOfJU W₂ Δ₀ j u := Nat.div_mul_cancel hdm
          have hle_iff : (mOfJU W₂ Δ₀ j u / d * d ≤ x) ↔ u ≤ Δ₀ := by
            rw [hm_eq]; dsimp only [mOfJU, x]; omega
          by_cases huΔ : u ≤ Δ₀
          · have hle' : mOfJU W₂ Δ₀ j u / d * d ≤ x := hle_iff.mpr huΔ
            simp [huΔ, hle', x]
          · have hle' : ¬ (mOfJU W₂ Δ₀ j u / d * d ≤ x) := fun h => huΔ (hle_iff.mp h)
            simp [huΔ, hle', x]
        · simp only [hkn, ↓reduceIte]
          unfold localCorrTerm
          simp only [hkn, ↓reduceIte]
      · simp [hdm]
    · simp [hv]
  change ∑ d ∈ Pi₀.divisors, ∑ k ∈ Finset.Icc 1 n, F k d = _
  rw [hRHS_eq]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ Pi₀ := Nat.dvd_of_mem_divisors hd
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hPi₀_pos
  -- Show for each fixed `d ∈ Pi₀.divisors`, the `k ∈ Icc 1 n` sum equals the `u ∈ range (2*Δ₀+1)` sum
  -- Restrict LHS to `k` with `F k d ≠ 0` and RHS to `u` with valid `d ∣ m` and `k := m / d ≤ n` and `F k d ≠ 0`
  have hLHS_filt :
      ∑ k ∈ Finset.Icc 1 n, F k d =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => F k d ≠ 0), F k d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : F k d = 0 <;> simp [h]
  have hRHS_filt :
      (∑ u ∈ Finset.range (2 * Δ₀ + 1),
        if validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u ∧ mOfJU W₂ Δ₀ j u / d ≤ n then
          F (mOfJU W₂ Δ₀ j u / d) d
        else 0) =
      ∑ u ∈ (Finset.range (2 * Δ₀ + 1)).filter
          (fun u => validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u ∧ mOfJU W₂ Δ₀ j u / d ≤ n ∧ F (mOfJU W₂ Δ₀ j u / d) d ≠ 0),
        F (mOfJU W₂ Δ₀ j u / d) d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u ∧ mOfJU W₂ Δ₀ j u / d ≤ n
    · by_cases h2 : F (mOfJU W₂ Δ₀ j u / d) d = 0 <;> simp [h1, h2]
    · have h1' : ¬ (validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u ∧ mOfJU W₂ Δ₀ j u / d ≤ n ∧ F (mOfJU W₂ Δ₀ j u / d) d ≠ 0) :=
        fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
      simp [h1, h1']
  rw [hLHS_filt, hRHS_filt]
  refine Finset.sum_bij (fun k _ => k * d + (Δ₀ + 1) - j * W₂) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hne⟩
    have hkn : k ≤ n := (Finset.mem_Icc.mp hkI).2
    obtain ⟨hkd1, hkd2n, hlo, hhi⟩ := hwindow d hd k hkI hne
    have hu_lt : k * d + (Δ₀ + 1) - j * W₂ < 2 * Δ₀ + 1 := by omega
    have hm_eq : mOfJU W₂ Δ₀ j (k * d + (Δ₀ + 1) - j * W₂) = k * d := by
      unfold mOfJU; omega
    have hv : validM n W₂ Δ₀ j (k * d + (Δ₀ + 1) - j * W₂) = true := by
      rw [validM_iff]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hv, ?_, ?_, ?_⟩
    · rw [hm_eq]; exact dvd_mul_left d k
    · rw [hm_eq, Nat.mul_div_cancel k hd1]; exact hkn
    · rw [hm_eq, Nat.mul_div_cancel k hd1]; exact hne
  · intro k₁ hk₁ k₂ hk₂ heq
    rcases Finset.mem_filter.mp hk₁ with ⟨hk₁I, hne₁⟩
    rcases Finset.mem_filter.mp hk₂ with ⟨hk₂I, hne₂⟩
    obtain ⟨_, _, hlo₁, _⟩ := hwindow d hd k₁ hk₁I hne₁
    obtain ⟨_, _, hlo₂, _⟩ := hwindow d hd k₂ hk₂I hne₂
    have hmul : k₁ * d = k₂ * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd1 hmul
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huR, hv, hdm, hkn, hne⟩
    have hu_lt : u < 2 * Δ₀ + 1 := Finset.mem_range.mp huR
    have hm_pos : 1 ≤ mOfJU W₂ Δ₀ j u := (mOfJU_pos_and_le hv).1
    have hk_pos : 1 ≤ mOfJU W₂ Δ₀ j u / d :=
      Nat.div_pos (Nat.le_of_dvd hm_pos hdm) hd1
    refine ⟨mOfJU W₂ Δ₀ j u / d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hkn⟩, hne⟩, ?_⟩
    rw [Nat.div_mul_cancel hdm]
    unfold mOfJU
    omega
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hne⟩
    obtain ⟨_, _, hlo, _⟩ := hwindow d hd k hkI hne
    have hm_eq : mOfJU W₂ Δ₀ j (k * d + (Δ₀ + 1) - j * W₂) = k * d := by
      unfold mOfJU; omega
    rw [hm_eq, Nat.mul_div_cancel k hd1]

/-! ## Section 2: Dirichlet Hyperbola Bound on `E` (Pure `ℕ`) -/

/-- Submultiplicativity of the divisor-count function: `τ(a * b) ≤ τ(a) * τ(b)`. -/
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun d => (Nat.gcd d a, d / Nat.gcd d a)) ?_ ?_
  · intro d hd
    have hdm : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb))
    have hg_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_left a hd_pos
    have hg_dvd_a : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
    have hg_dvd_d : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
    have hcop : Nat.Coprime (d / Nat.gcd d a) (a / Nat.gcd d a) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd_prod : (d / Nat.gcd d a) ∣ (a / Nat.gcd d a) * b := by
      have h1 : Nat.gcd d a * (d / Nat.gcd d a) ∣ Nat.gcd d a * ((a / Nat.gcd d a) * b) := by
        rw [Nat.mul_div_cancel' hg_dvd_d, ← mul_assoc, Nat.mul_div_cancel' hg_dvd_a]
        exact hdm
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
    have hq_dvd_b : (d / Nat.gcd d a) ∣ b := hcop.dvd_of_dvd_mul_left hdvd_prod
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg_dvd_a, ha⟩, Nat.mem_divisors.mpr ⟨hq_dvd_b, hb⟩⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 : Nat.gcd d₁ a = Nat.gcd d₂ a := congr_arg Prod.fst heq
    have h2 : d₁ / Nat.gcd d₁ a = d₂ / Nat.gcd d₂ a := congr_arg Prod.snd heq
    have hg₁ : Nat.gcd d₁ a ∣ d₁ := Nat.gcd_dvd_left d₁ a
    have hg₂ : Nat.gcd d₂ a ∣ d₂ := Nat.gcd_dvd_left d₂ a
    calc d₁ = Nat.gcd d₁ a * (d₁ / Nat.gcd d₁ a) := (Nat.mul_div_cancel' hg₁).symm
      _ = Nat.gcd d₂ a * (d₂ / Nat.gcd d₂ a) := by rw [h2, h1]
      _ = d₂ := Nat.mul_div_cancel' hg₂

/-- For squarefree `m`, `τ(m) = 2 ^ ω(m)`. -/
theorem squarefree_card_divisors_eq_two_pow {m : ℕ} (hm : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  have hm0 : m ≠ 0 := hm.ne_zero
  rw [← Finset.card_powerset]
  symm
  refine Finset.card_bij (fun A _ => ∏ p ∈ A, p) ?_ ?_ ?_
  · intro A hA
    have hSub : A ⊆ m.primeFactors := Finset.mem_powerset.mp hA
    have hdvd : (∏ p ∈ A, p) ∣ m :=
      dvd_trans (Finset.prod_dvd_prod_of_subset A m.primeFactors id hSub) (Nat.prod_primeFactors_dvd m)
    exact Nat.mem_divisors.mpr ⟨hdvd, hm0⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    have hSub₁ : A₁ ⊆ m.primeFactors := Finset.mem_powerset.mp hA₁
    have hSub₂ : A₂ ⊆ m.primeFactors := Finset.mem_powerset.mp hA₂
    have h1 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hSub₁ hp))
    have h2 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hSub₂ hp))
    rw [← h1, ← h2, heq]
  · intro d hd
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd_sqf : Squarefree d := hm.squarefree_of_dvd hd_dvd
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd_dvd hm0), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hd_sqf

/-- Hyperbola divisor split: if `1 ≤ m ≤ S * S`, then `τ(m) ≤ 2 * #{d ∈ [1, S] : d ∣ m}`. -/
lemma card_divisors_le_two_mul_le_sqrt {m S : ℕ} (hm1 : 1 ≤ m) (hS : m ≤ S * S) :
    m.divisors.card ≤ 2 * ((Finset.Icc 1 S).filter (fun d => d ∣ m)).card := by
  have hm0 : m ≠ 0 := by omega
  set A := m.divisors.filter (fun d => d ≤ S)
  set B := m.divisors.filter (fun d => S < d)
  have hpart : m.divisors.card = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext d; simp only [A, B, Finset.mem_union, Finset.mem_filter]; constructor
      · intro hd; rcases le_or_gt d S with h | h; exact Or.inl ⟨hd, h⟩; exact Or.inr ⟨hd, h⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    · rw [Finset.disjoint_left]; intro d h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hA_eq : A = (Finset.Icc 1 S).filter (fun d => d ∣ m) := by
    ext d; simp only [A, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hdm, _⟩, hdS⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdm hm1, hdS⟩, hdm⟩
    · rintro ⟨⟨_, hdS⟩, hdm⟩; exact ⟨⟨hdm, hm0⟩, hdS⟩
  have hB_le : B.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn (fun d => m / d) ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdv, hgt⟩
      have hdm : d ∣ m := Nat.dvd_of_mem_divisors hdv
      have hqdvd : m / d ∣ m := Nat.div_dvd_of_dvd hdm
      have hqle : m / d ≤ S := by
        by_contra hqgt
        push Not at hqgt
        have h1 : (S + 1) * (S + 1) ≤ (m / d) * d := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.div_mul_cancel hdm] at h1
        nlinarith
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqdvd, hm0⟩, hqle⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have hdm₁ : d₁ ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
      have hdm₂ : d₂ ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
      have hqpos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd hm1 hdm₁) (Nat.pos_of_dvd_of_pos hdm₁ hm1)
      have hmul : (m / d₁) * d₁ = (m / d₁) * d₂ := by
        dsimp only at heq
        calc (m / d₁) * d₁ = m := Nat.div_mul_cancel hdm₁
          _ = (m / d₂) * d₂ := (Nat.div_mul_cancel hdm₂).symm
          _ = (m / d₁) * d₂ := by rw [← heq]
      exact Nat.eq_of_mul_eq_mul_left hqpos hmul
  rw [hpart, ← hA_eq]; omega

/-- Pure `ℕ` dyadic harmonic bound: `∑_{d=1}^{S} ⌊J / d⌋ ≤ J * (Nat.log 2 S + 1)`. -/
lemma sum_div_Icc_le (J S : ℕ) (_hS : 1 ≤ S) :
    ∑ d ∈ Finset.Icc 1 S, (J / d) ≤ J * (Nat.log 2 S + 1) := by
  have hsub : Finset.Icc 1 S ⊆
      (Finset.range (Nat.log 2 S + 1)).biUnion (fun r => Finset.Ico (2 ^ r) (2 ^ (r + 1))) := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdS⟩
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 d, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ?_⟩
    · have := Nat.log_mono_right (b := 2) hdS; omega
    · exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) d⟩
  have hbiUnion_le :
      ∑ d ∈ (Finset.range (Nat.log 2 S + 1)).biUnion (fun r => Finset.Ico (2 ^ r) (2 ^ (r + 1))), (J / d) ≤
      ∑ r ∈ Finset.range (Nat.log 2 S + 1), ∑ d ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), (J / d) := by
    refine le_of_eq (Finset.sum_biUnion fun r₁ _ r₂ _ hne => ?_)
    change Disjoint (Finset.Ico (2 ^ r₁) (2 ^ (r₁ + 1))) (Finset.Ico (2 ^ r₂) (2 ^ (r₂ + 1)))
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_Ico.mp hx₁ with ⟨h1l, h1u⟩
    rcases Finset.mem_Ico.mp hx₂ with ⟨h2l, h2u⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hpow : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  calc ∑ d ∈ Finset.Icc 1 S, (J / d)
      ≤ ∑ d ∈ (Finset.range (Nat.log 2 S + 1)).biUnion (fun r => Finset.Ico (2 ^ r) (2 ^ (r + 1))), (J / d) :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ r ∈ Finset.range (Nat.log 2 S + 1), ∑ d ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), (J / d) :=
        hbiUnion_le
    _ ≤ ∑ r ∈ Finset.range (Nat.log 2 S + 1), J := by
        refine Finset.sum_le_sum fun r _ => ?_
        have h2pos : 0 < 2 ^ r := Nat.pow_pos (by norm_num)
        calc ∑ d ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), (J / d)
            ≤ ∑ _d ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), (J / 2 ^ r) :=
              Finset.sum_le_sum fun d hd => Nat.div_le_div_left (Finset.mem_Ico.mp hd).1 h2pos
          _ = (2 ^ (r + 1) - 2 ^ r) * (J / 2 ^ r) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
          _ = 2 ^ r * (J / 2 ^ r) := by congr 1; rw [pow_succ]; omega
          _ ≤ J := Nat.mul_div_le J (2 ^ r)
    _ = (Nat.log 2 S + 1) * J := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = J * (Nat.log 2 S + 1) := mul_comm _ _

/-- **Dirichlet Hyperbola Bound on `E` (Section 5, proof of Theorem 5)**:
With `J = n / W₂` and `S = Nat.sqrt (2 * n) + 1`,
`∑_{m ∈ E} τ(m) ≤ 2 * (2 * Δ₀ + 1) * W₂.divisors.card * (S + J * (Nat.log 2 S + 1))`. -/
theorem sum_divisors_E_le (n W₂ Δ₀ : ℕ) (hW2 : 1 ≤ W₂) :
    let J := n / W₂
    let S := Nat.sqrt (2 * n) + 1
    ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range (2 * Δ₀ + 1),
      (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0) ≤
      2 * (2 * Δ₀ + 1) * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := by
  dsimp only
  set J := n / W₂
  set S := Nat.sqrt (2 * n) + 1
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have h2n_le_SS : 2 * n ≤ S * S := le_of_lt (Nat.lt_succ_sqrt (2 * n))
  rw [Finset.sum_comm]
  have hper_u : ∀ u ∈ Finset.range (2 * Δ₀ + 1),
      ∑ j ∈ Finset.Icc 1 J, (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0) ≤
        2 * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := by
    intro u _
    set t : ℤ := (u : ℤ) - ((Δ₀ + 1 : ℕ) : ℤ)
    set g := Nat.gcd W₂ t.natAbs
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left t.natAbs hW2
    have hg_dvd_W2 : g ∣ W₂ := Nat.gcd_dvd_left W₂ t.natAbs
    have hg_dvd_t_abs : g ∣ t.natAbs := Nat.gcd_dvd_right W₂ t.natAbs
    have hg_dvd_t : (g : ℤ) ∣ t := Int.ofNat_dvd_left.mpr hg_dvd_t_abs
    set W₂' := W₂ / g
    set t' : ℤ := t / (g : ℤ)
    have ht_eq : (g : ℤ) * t' = t := Int.mul_ediv_cancel' hg_dvd_t
    have hW2_eq : g * W₂' = W₂ := Nat.mul_div_cancel' hg_dvd_W2
    have hcop_W2'_t' : Nat.Coprime W₂' t'.natAbs := by
      have h1 := Nat.coprime_div_gcd_div_gcd hg_pos (m := W₂) (n := t.natAbs)
      have htab : t'.natAbs = t.natAbs / g := by
        have hmul : g * t'.natAbs = t.natAbs := by
          have := congr_arg Int.natAbs ht_eq
          simpa [Int.natAbs_mul] using this
        rw [← hmul, Nat.mul_div_cancel_left _ hg_pos]
      rwa [htab]
    have hg_div_le : g.divisors.card ≤ W₂.divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hg_dvd_W2)
    -- Step 1: for each valid `j`, `m = g * m'` with `1 ≤ m' ≤ 2 * n ≤ S * S` and `(m' : ℤ) = j * W₂' + t'`
    have hm_split : ∀ j, validM n W₂ Δ₀ j u = true →
        g ∣ mOfJU W₂ Δ₀ j u ∧
        1 ≤ mOfJU W₂ Δ₀ j u / g ∧
        mOfJU W₂ Δ₀ j u / g ≤ 2 * n ∧
        ((mOfJU W₂ Δ₀ j u / g : ℕ) : ℤ) = (j : ℤ) * (W₂' : ℤ) + t' := by
      intro j hv
      have hm_bds := mOfJU_pos_and_le hv
      have hv' := (validM_iff n W₂ Δ₀ j u).mp hv
      have hmZ : ((mOfJU W₂ Δ₀ j u : ℕ) : ℤ) = (j : ℤ) * (W₂ : ℤ) + t := by
        unfold mOfJU
        have hle : Δ₀ + 1 ≤ j * W₂ + u := by omega
        rw [Nat.cast_sub hle]; dsimp only [t]; push_cast; ring
      have hmZ' : ((mOfJU W₂ Δ₀ j u : ℕ) : ℤ) = (g : ℤ) * ((j : ℤ) * (W₂' : ℤ) + t') := by
        rw [hmZ, mul_add, ht_eq, ← mul_assoc]
        have hW2Z : (g : ℤ) * (W₂' : ℤ) = (W₂ : ℤ) := by exact_mod_cast hW2_eq
        rw [mul_comm (g : ℤ) (j : ℤ), mul_assoc, hW2Z]
      have hg_dvd_m : g ∣ mOfJU W₂ Δ₀ j u :=
        Int.ofNat_dvd.mp ⟨(j : ℤ) * (W₂' : ℤ) + t', hmZ'⟩
      have hq_pos : 1 ≤ mOfJU W₂ Δ₀ j u / g :=
        Nat.div_pos (Nat.le_of_dvd hm_bds.1 hg_dvd_m) hg_pos
      have hq_le : mOfJU W₂ Δ₀ j u / g ≤ 2 * n := le_trans (Nat.div_le_self _ g) hm_bds.2
      have hqZ : ((mOfJU W₂ Δ₀ j u / g : ℕ) : ℤ) = (j : ℤ) * (W₂' : ℤ) + t' := by
        have hmul : (g : ℤ) * ((mOfJU W₂ Δ₀ j u / g : ℕ) : ℤ) = (g : ℤ) * ((j : ℤ) * (W₂' : ℤ) + t') := by
          have : (g : ℤ) * ((mOfJU W₂ Δ₀ j u / g : ℕ) : ℤ) = ((mOfJU W₂ Δ₀ j u : ℕ) : ℤ) := by
            exact_mod_cast Nat.mul_div_cancel' hg_dvd_m
          rw [this, hmZ']
        exact mul_left_cancel₀ (by exact_mod_cast (show g ≠ 0 by omega)) hmul
      exact ⟨hg_dvd_m, hq_pos, hq_le, hqZ⟩
    -- Step 2: apply submultiplicativity and hyperbola split per `j`
    have hstep1 :
        ∑ j ∈ Finset.Icc 1 J, (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0) ≤
        2 * W₂.divisors.card *
          ∑ d ∈ Finset.Icc 1 S,
            ((Finset.Icc 1 J).filter (fun j => validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u / g)).card := by
      have hinner : ∀ j ∈ Finset.Icc 1 J,
          (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0) ≤
          2 * W₂.divisors.card *
            ∑ d ∈ Finset.Icc 1 S, if validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u / g then 1 else 0 := by
        intro j _
        by_cases hv : validM n W₂ Δ₀ j u = true
        · simp only [hv, true_and, ↓reduceIte]
          obtain ⟨hg_dvd_m, hq1, hq2n, _⟩ := hm_split j hv
          have h1 : (mOfJU W₂ Δ₀ j u).divisors.card ≤ g.divisors.card * (mOfJU W₂ Δ₀ j u / g).divisors.card := by
            conv_lhs => rw [← Nat.mul_div_cancel' hg_dvd_m]
            exact card_divisors_mul_le g (mOfJU W₂ Δ₀ j u / g)
          have h2 : (mOfJU W₂ Δ₀ j u / g).divisors.card ≤
              2 * ((Finset.Icc 1 S).filter (fun d => d ∣ mOfJU W₂ Δ₀ j u / g)).card :=
            card_divisors_le_two_mul_le_sqrt hq1 (le_trans hq2n h2n_le_SS)
          rw [Finset.sum_boole, Nat.cast_id]
          have h3 := Nat.mul_le_mul hg_div_le h2
          calc (mOfJU W₂ Δ₀ j u).divisors.card
              ≤ g.divisors.card * (mOfJU W₂ Δ₀ j u / g).divisors.card := h1
            _ ≤ W₂.divisors.card * (2 * ((Finset.Icc 1 S).filter (fun d => d ∣ mOfJU W₂ Δ₀ j u / g)).card) := h3
            _ = 2 * W₂.divisors.card * ((Finset.Icc 1 S).filter (fun d => d ∣ mOfJU W₂ Δ₀ j u / g)).card := by ring
        · simp [hv]
      calc ∑ j ∈ Finset.Icc 1 J, (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0)
          ≤ ∑ j ∈ Finset.Icc 1 J,
              2 * W₂.divisors.card *
                ∑ d ∈ Finset.Icc 1 S, if validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u / g then 1 else 0 :=
            Finset.sum_le_sum hinner
        _ = 2 * W₂.divisors.card *
              ∑ j ∈ Finset.Icc 1 J,
                ∑ d ∈ Finset.Icc 1 S, if validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u / g then 1 else 0 := by
            rw [Finset.mul_sum]
        _ = 2 * W₂.divisors.card *
              ∑ d ∈ Finset.Icc 1 S,
                ((Finset.Icc 1 J).filter (fun j => validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u / g)).card := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
    -- Step 3: for each `d ∈ Icc 1 S`, the number of valid `j ∈ Icc 1 J` with `d ∣ m'(j)` is at most `J / d + 1`
    have hcnt_d : ∀ d ∈ Finset.Icc 1 S,
        ((Finset.Icc 1 J).filter (fun j => validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u / g)).card ≤
          J / d + 1 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      set Fset := (Finset.Icc 1 J).filter (fun j => validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u / g)
      by_cases hemp : Fset = ∅
      · rw [hemp]; simp
      · -- Since `Fset` is nonempty, `d` divides `j₀ * W₂' + t'`, hence `Nat.Coprime d W₂'`
        obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hcop_d_W2' : Nat.Coprime d W₂' := by
          rcases (Finset.mem_filter.mp hj₀).2 with ⟨hv₀, hd_m₀⟩
          obtain ⟨_, _, _, hqZ₀⟩ := hm_split j₀ hv₀
          have hd_dvd_Z : (d : ℤ) ∣ (j₀ : ℤ) * (W₂' : ℤ) + t' := by
            rw [← hqZ₀]; exact Int.ofNat_dvd.mpr hd_m₀
          set c := Nat.gcd d W₂'
          have hc_dvd_d : c ∣ d := Nat.gcd_dvd_left d W₂'
          have hc_dvd_W2' : c ∣ W₂' := Nat.gcd_dvd_right d W₂'
          have hc_dvd_t' : (c : ℤ) ∣ t' := by
            have h1 : (c : ℤ) ∣ (j₀ : ℤ) * (W₂' : ℤ) + t' := dvd_trans (Int.ofNat_dvd.mpr hc_dvd_d) hd_dvd_Z
            have h2 : (c : ℤ) ∣ (j₀ : ℤ) * (W₂' : ℤ) := dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hc_dvd_W2') _
            have h3 := dvd_sub h1 h2
            simpa using h3
          have hc_dvd_t'_abs : c ∣ t'.natAbs := Int.ofNat_dvd_left.mp hc_dvd_t'
          have hc_dvd_gcd : c ∣ Nat.gcd W₂' t'.natAbs := Nat.dvd_gcd hc_dvd_W2' hc_dvd_t'_abs
          rw [hcop_W2'_t'.gcd_eq_one] at hc_dvd_gcd
          exact Nat.eq_one_of_dvd_one hc_dvd_gcd
        -- Map `j ↦ (j - 1) / d` injectively into `Finset.range (J / d + 1)`
        rw [← Finset.card_range (J / d + 1)]
        refine Finset.card_le_card_of_injOn (fun j => (j - 1) / d) ?_ ?_
        · intro j hj
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1 with ⟨_, hjJ⟩
          have hle : (j - 1) / d ≤ J / d := Nat.div_le_div_right (by omega)
          dsimp only
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          rcases Finset.mem_filter.mp hj₁ with ⟨hj₁I, hv₁, hd₁⟩
          rcases Finset.mem_filter.mp hj₂ with ⟨hj₂I, hv₂, hd₂⟩
          have hj₁1 : 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁I).1
          have hj₂1 : 1 ≤ j₂ := (Finset.mem_Icc.mp hj₂I).1
          obtain ⟨_, _, _, hqZ₁⟩ := hm_split j₁ hv₁
          obtain ⟨_, _, _, hqZ₂⟩ := hm_split j₂ hv₂
          have hd_diff : (d : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * (W₂' : ℤ) := by
            have h1 : (d : ℤ) ∣ (j₁ : ℤ) * (W₂' : ℤ) + t' := by rw [← hqZ₁]; exact Int.ofNat_dvd.mpr hd₁
            have h2 : (d : ℤ) ∣ (j₂ : ℤ) * (W₂' : ℤ) + t' := by rw [← hqZ₂]; exact Int.ofNat_dvd.mpr hd₂
            have h3 := dvd_sub h1 h2
            have hrew : (j₁ : ℤ) * (W₂' : ℤ) + t' - ((j₂ : ℤ) * (W₂' : ℤ) + t') =
                ((j₁ : ℤ) - (j₂ : ℤ)) * (W₂' : ℤ) := by ring
            rwa [hrew] at h3
          have hd_jdiff : (d : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) :=
            (Nat.isCoprime_iff_coprime.mpr hcop_d_W2').dvd_of_dvd_mul_right hd_diff
          have hmod_eq : (j₁ - 1) % d = (j₂ - 1) % d := by
            have hcong : ((j₁ - 1 : ℕ) : ℤ) ≡ ((j₂ - 1 : ℕ) : ℤ) [ZMOD (d : ℤ)] := by
              rw [Int.modEq_iff_dvd]
              have hrew : ((j₂ - 1 : ℕ) : ℤ) - ((j₁ - 1 : ℕ) : ℤ) = -((j₁ : ℤ) - (j₂ : ℤ)) := by
                rw [Nat.cast_sub hj₁1, Nat.cast_sub hj₂1]; ring
              rw [hrew]; exact dvd_neg.mpr hd_jdiff
            exact (Int.natCast_modEq_iff.mp hcong)
          have h1 := Nat.div_add_mod (j₁ - 1) d
          have h2 := Nat.div_add_mod (j₂ - 1) d
          dsimp only at heq
          rw [heq, hmod_eq] at h1
          omega
    -- Combine Steps 2 and 3 with `sum_div_Icc_le`
    have hsum_d :
        ∑ d ∈ Finset.Icc 1 S,
          ((Finset.Icc 1 J).filter (fun j => validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u / g)).card ≤
          S + J * (Nat.log 2 S + 1) := by
      calc ∑ d ∈ Finset.Icc 1 S,
            ((Finset.Icc 1 J).filter (fun j => validM n W₂ Δ₀ j u = true ∧ d ∣ mOfJU W₂ Δ₀ j u / g)).card
          ≤ ∑ d ∈ Finset.Icc 1 S, (J / d + 1) := Finset.sum_le_sum hcnt_d
        _ = (∑ d ∈ Finset.Icc 1 S, (J / d)) + (∑ _d ∈ Finset.Icc 1 S, 1) := Finset.sum_add_distrib
        _ ≤ J * (Nat.log 2 S + 1) + S := by
            have h1 := sum_div_Icc_le J S hS1
            have h2 : ∑ _d ∈ Finset.Icc 1 S, 1 = S := by simp [Nat.card_Icc]
            omega
        _ = S + J * (Nat.log 2 S + 1) := add_comm _ _
    exact le_trans hstep1 (Nat.mul_le_mul_left _ hsum_d)
  calc ∑ u ∈ Finset.range (2 * Δ₀ + 1),
        ∑ j ∈ Finset.Icc 1 J, (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0)
      ≤ ∑ _u ∈ Finset.range (2 * Δ₀ + 1), (2 * W₂.divisors.card * (S + J * (Nat.log 2 S + 1))) :=
        Finset.sum_le_sum hper_u
    _ = (2 * Δ₀ + 1) * (2 * W₂.divisors.card * (S + J * (Nat.log 2 S + 1))) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = 2 * (2 * Δ₀ + 1) * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := by ring

/-! ## Section 3: Executable 3-Stage Local Correction Pipeline -/

/-! ### Stage 1: Congruence Arithmetic-Progression Record Generator -/

/-- Emit `(key, p)` records for fixed `(p, u)` along the AP of solutions `1 ≤ j ≤ J` to
`(j * W₂ + u) % p = (Δ₀ + 1) % p`, where `key = (j - 1) * span + u`. -/
def congAP (J span u p W₂ Δ₀ : ℕ) : List (ℕ × ℕ) :=
  if p ≤ 1 then []
  else
    let rhs := (Δ₀ + 1 + p - u % p) % p
    if W₂ % p = 0 then
      if rhs = 0 then
        (List.range J).map (fun i => (i * span + u, p))
      else []
    else
      let inv := natPowMod (W₂ % p) (p - 2) p
      let j0 := (rhs * inv) % p
      let jStart := if j0 = 0 then p else j0
      if J < jStart then []
      else
        (List.range ((J - jStart) / p + 1)).map (fun t => ((jStart + t * p - 1) * span + u, p))

/-- Generate all `(key, p)` records for a single prime `p` across `u ∈ [0, span)`. -/
def genCongRecsForP (J span W₂ Δ₀ p : ℕ) : List (ℕ × ℕ) :=
  (List.range span).flatMap (fun u => congAP J span u p W₂ Δ₀)

/-- Generate all `(key, p)` records across all primes `p ∈ primes`. -/
def genCongRecs (J span W₂ Δ₀ : ℕ) (primes : List ℕ) : List (ℕ × ℕ) :=
  primes.flatMap (genCongRecsForP J span W₂ Δ₀)

/-- Helper: Fermat modular inverse modulo a prime `p`. -/
private lemma mul_natPowMod_sub_two_mod {p a : ℕ} (hp : p.Prime) (ha : a % p ≠ 0) :
    ((a % p) * natPowMod (a % p) (p - 2) p) % p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha1 : 1 ≤ a % p := Nat.pos_of_ne_zero ha
  have hap : a % p < p := Nat.mod_lt a hp.pos
  have hinv := natPowMod_fermat_inv (q := p) ha1 hap
  have ha_ne : ((a % p : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (a % p) p).mp h0
    have := Nat.le_of_dvd ha1 hdvd
    omega
  have hcast : (((a % p) * natPowMod (a % p) (p - 2) p % p : ℕ) : ZMod p) = (1 : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, hinv]
    exact mul_inv_cancel₀ ha_ne
  have hlt1 : ((a % p) * natPowMod (a % p) (p - 2) p) % p < p := Nat.mod_lt _ hp.pos
  have hval := congr_arg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_one] at hval
  exact hval

/-- Exact membership characterization of `congAP` for prime `p`. -/
lemma mem_congAP_iff {J span u p W₂ Δ₀ : ℕ} (hp : p.Prime) (r : ℕ × ℕ) :
    r ∈ congAP J span u p W₂ Δ₀ ↔
      r.2 = p ∧ ∃ j, 1 ≤ j ∧ j ≤ J ∧ r.1 = (j - 1) * span + u ∧ (j * W₂ + u) % p = (Δ₀ + 1) % p := by
  unfold congAP
  have hp1 : ¬ p ≤ 1 := by have := hp.two_le; omega
  simp only [hp1, ↓reduceIte]
  set rhs := (Δ₀ + 1 + p - u % p) % p
  have hrhs_add : ∀ a : ℕ, (a + u) % p = (Δ₀ + 1) % p ↔ a % p = rhs := by
    intro a
    let _ : Fact p.Prime := ⟨hp⟩
    have hmod : ∀ x y : ℕ, x % p = y % p ↔ (x : ZMod p) = (y : ZMod p) := fun x y => by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    have hmod_rhs : a % p = rhs ↔ (a : ZMod p) = (rhs : ZMod p) := by
      have : rhs = rhs % p := (Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)).symm
      conv_lhs => rw [this]
      rw [hmod]
    rw [hmod, hmod_rhs]
    have hrhsZ : (rhs : ZMod p) = ((Δ₀ + 1 : ℕ) : ZMod p) - (u : ZMod p) := by
      dsimp only [rhs]
      rw [ZMod.natCast_mod]
      have hle : u % p ≤ Δ₀ + 1 + p := by have := Nat.mod_lt u hp.pos; omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
    rw [hrhsZ, Nat.cast_add]
    constructor <;> intro h
    · exact eq_sub_of_add_eq h
    · rw [h, sub_add_cancel]
  by_cases hW : W₂ % p = 0
  · simp only [hW, ↓reduceIte]
    have hjW_mod : ∀ j : ℕ, (j * W₂) % p = 0 := fun j => by
      rw [Nat.mul_mod, hW, mul_zero, Nat.zero_mod]
    by_cases hr0 : rhs = 0
    · simp only [hr0, ↓reduceIte, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨rfl, i + 1, by omega, by omega, by simp, ?_⟩
        rw [hrhs_add, hjW_mod, hr0]
      · rintro ⟨hr2, j, hj1, hjJ, hr1, _⟩
        refine ⟨j - 1, by omega, ?_⟩
        rcases r with ⟨k, q⟩; dsimp only at hr1 hr2; subst hr1; subst hr2; rfl
    · simp only [hr0, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨_, j, _, _, _, hcong⟩
      rw [hrhs_add, hjW_mod] at hcong
      exact hr0 hcong.symm
  · simp only [hW, ↓reduceIte]
    set inv := natPowMod (W₂ % p) (p - 2) p
    set j0 := (rhs * inv) % p
    set jStart := if j0 = 0 then p else j0
    have hinv_mul : ((W₂ % p) * inv) % p = 1 := mul_natPowMod_sub_two_mod hp hW
    have hj_iff : ∀ j : ℕ, (j * W₂ + u) % p = (Δ₀ + 1) % p ↔ j % p = j0 := by
      intro j
      rw [hrhs_add]
      let _ : Fact p.Prime := ⟨hp⟩
      have hmod : ∀ x y : ℕ, x % p = y % p ↔ (x : ZMod p) = (y : ZMod p) := fun x y => by
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      have hmod_rhs : (j * W₂) % p = rhs ↔ ((j * W₂ : ℕ) : ZMod p) = (rhs : ZMod p) := by
        have : rhs = rhs % p := (Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)).symm
        conv_lhs => rw [this]
        rw [hmod, ZMod.natCast_mod]
      have hmod_j0 : j % p = j0 ↔ (j : ZMod p) = (j0 : ZMod p) := by
        have : j0 = j0 % p := (Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)).symm
        conv_lhs => rw [this]
        rw [hmod, ZMod.natCast_mod]
      rw [hmod_rhs, hmod_j0]
      have hinvZ : (W₂ : ZMod p) * (inv : ZMod p) = 1 := by
        have h1 : ((((W₂ % p) * inv) % p : ℕ) : ZMod p) = (1 : ZMod p) := by rw [hinv_mul]; simp
        simpa [ZMod.natCast_mod, Nat.cast_mul] using h1
      have hj0Z : (j0 : ZMod p) = (rhs : ZMod p) * (inv : ZMod p) := by
        dsimp only [j0]; rw [ZMod.natCast_mod, Nat.cast_mul]
      rw [hj0Z, Nat.cast_mul]
      constructor
      · intro h
        calc (j : ZMod p) = (j : ZMod p) * ((W₂ : ZMod p) * (inv : ZMod p)) := by rw [hinvZ, mul_one]
          _ = ((j : ZMod p) * (W₂ : ZMod p)) * (inv : ZMod p) := by ring
          _ = (rhs : ZMod p) * (inv : ZMod p) := by rw [h]
      · intro h
        rw [h, mul_assoc, mul_comm (inv : ZMod p) (W₂ : ZMod p), hinvZ, mul_one]
    have hjStart_pos : 1 ≤ jStart := by
      dsimp only [jStart]; split_ifs with h0; exact hp.pos; omega
    have hjStart_le : jStart ≤ p := by
      dsimp only [jStart]; split_ifs with h0; exact le_rfl; exact le_of_lt (Nat.mod_lt _ hp.pos)
    have hjStart_mod : jStart % p = j0 := by
      dsimp only [jStart]; split_ifs with h0
      · rw [Nat.mod_self, h0]
      · exact Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)
    by_cases hJlt : J < jStart
    · simp only [hJlt, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨_, j, hj1, hjJ, _, hcong⟩
      rw [hj_iff] at hcong
      have hj_ge : jStart ≤ j := by
        dsimp only [jStart]
        split_ifs with h0
        · rw [h0] at hcong
          exact Nat.le_of_dvd hj1 (Nat.dvd_of_mod_eq_zero hcong)
        · rw [← hcong]; exact Nat.mod_le j p
      omega
    · simp only [hJlt, ↓reduceIte, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hj_le : jStart + t * p ≤ J := by
          have ht' : t ≤ (J - jStart) / p := by omega
          have h1 : t * p ≤ J - jStart := le_trans (Nat.mul_le_mul_right p ht') (Nat.div_mul_le_self _ p)
          omega
        refine ⟨rfl, jStart + t * p, by omega, hj_le, rfl, ?_⟩
        rw [hj_iff, Nat.add_mul_mod_self_right, hjStart_mod]
      · rintro ⟨hr2, j, hj1, hjJ, hr1, hcong⟩
        rw [hj_iff] at hcong
        have hj_ge : jStart ≤ j := by
          dsimp only [jStart]
          split_ifs with h0
          · rw [h0] at hcong
            exact Nat.le_of_dvd hj1 (Nat.dvd_of_mod_eq_zero hcong)
          · rw [← hcong]; exact Nat.mod_le j p
        have hdvd : p ∣ (j - jStart) := by
          have h1 : j % p = jStart % p := by rw [hcong, hjStart_mod]
          have h2 : (j - jStart) % p = 0 := by
            have ha := Nat.div_add_mod j p
            have hb := Nat.div_add_mod jStart p
            have hq : jStart / p ≤ j / p := Nat.div_le_div_right hj_ge
            have hsub : j - jStart = p * (j / p - jStart / p) := by
              rw [Nat.mul_sub]; omega
            rw [hsub, Nat.mul_mod_right]
          exact Nat.dvd_of_mod_eq_zero h2
        rcases hdvd with ⟨t, ht⟩
        have hjeq : jStart + t * p = j := by rw [mul_comm]; omega
        have ht_lt : t < (J - jStart) / p + 1 := by
          have h1 : t * p ≤ J - jStart := by omega
          have h2 : t ≤ (J - jStart) / p := (Nat.le_div_iff_mul_le hp.pos).mpr h1
          omega
        refine ⟨t, ht_lt, ?_⟩
        rcases r with ⟨k, q⟩; dsimp only at hr1 hr2
        rw [hjeq, ← hr1, hr2]

/-- `congAP` has no duplicate records when `1 ≤ span`. -/
lemma congAP_nodup {J span u p W₂ Δ₀ : ℕ} (hspan : 1 ≤ span) (hp : p.Prime) :
    (congAP J span u p W₂ Δ₀).Nodup := by
  unfold congAP
  have hp1 : ¬ p ≤ 1 := by have := hp.two_le; omega
  simp only [hp1, ↓reduceIte]
  set rhs := (Δ₀ + 1 + p - u % p) % p
  set inv := natPowMod (W₂ % p) (p - 2) p
  set j0 := (rhs * inv) % p
  set jStart := if j0 = 0 then p else j0
  have hjStart_pos : 1 ≤ jStart := by
    dsimp only [jStart]; split_ifs with h0; exact hp.pos; omega
  by_cases hW : W₂ % p = 0
  · simp only [hW, ↓reduceIte]
    by_cases hr0 : rhs = 0
    · simp only [hr0, ↓reduceIte]
      refine List.Nodup.map (fun i₁ i₂ h => ?_) List.nodup_range
      have h1 : i₁ * span + u = i₂ * span + u := congr_arg Prod.fst h
      exact Nat.eq_of_mul_eq_mul_right hspan (by omega)
    · simp only [hr0, ↓reduceIte]; exact List.nodup_nil
  · simp only [hW, ↓reduceIte]
    by_cases hJlt : J < jStart
    · simp only [hJlt, ↓reduceIte]; exact List.nodup_nil
    · simp only [hJlt, ↓reduceIte]
      refine List.Nodup.map (fun t₁ t₂ h => ?_) List.nodup_range
      have h1 : (jStart + t₁ * p - 1) * span + u = (jStart + t₂ * p - 1) * span + u := congr_arg Prod.fst h
      have h2 : jStart + t₁ * p - 1 = jStart + t₂ * p - 1 := Nat.eq_of_mul_eq_mul_right hspan (by omega)
      have h3 : t₁ * p = t₂ * p := by omega
      exact Nat.eq_of_mul_eq_mul_right hp.pos h3

/-- `genCongRecsForP` has no duplicate records when `1 ≤ span`. -/
lemma genCongRecsForP_nodup {J span W₂ Δ₀ p : ℕ} (hspan : 1 ≤ span) (hp : p.Prime) :
    (genCongRecsForP J span W₂ Δ₀ p).Nodup := by
  unfold genCongRecsForP
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => congAP_nodup hspan hp, ?_⟩
  refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun u₁ hu₁ u₂ hu₂ hne => ?_
  intro r hr₁ hr₂
  rw [mem_congAP_iff hp] at hr₁ hr₂
  rcases hr₁.2 with ⟨j₁, _, _, hk₁, _⟩
  rcases hr₂.2 with ⟨j₂, _, _, hk₂, _⟩
  have hu₁' : u₁ < span := List.mem_range.mp hu₁
  have hu₂' : u₂ < span := List.mem_range.mp hu₂
  have hmod : u₁ = u₂ := by
    have h1 : ((j₁ - 1) * span + u₁) % span = u₁ := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu₁']
    have h2 : ((j₂ - 1) * span + u₂) % span = u₂ := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu₂']
    rw [← h1, ← h2, ← hk₁, hk₂]
  exact hne hmod

/-- `genCongRecs` has no duplicate records when `primes` is duplicate-free and all prime. -/
lemma genCongRecs_nodup {J span W₂ Δ₀ : ℕ} {primes : List ℕ}
    (hspan : 1 ≤ span) (hnodup : primes.Nodup) (hpr : ∀ p ∈ primes, p.Prime) :
    (genCongRecs J span W₂ Δ₀ primes).Nodup := by
  unfold genCongRecs
  rw [List.nodup_flatMap]
  refine ⟨fun p hp => genCongRecsForP_nodup hspan (hpr p hp), ?_⟩
  refine List.Nodup.pairwise_of_forall_ne hnodup fun p₁ hp₁ p₂ hp₂ hne => ?_
  intro r hr₁ hr₂
  rcases List.mem_flatMap.mp hr₁ with ⟨u₁, _, h₁⟩
  rcases List.mem_flatMap.mp hr₂ with ⟨u₂, _, h₂⟩
  rw [mem_congAP_iff (hpr p₁ hp₁)] at h₁
  rw [mem_congAP_iff (hpr p₂ hp₂)] at h₂
  exact hne (h₁.1.symm.trans h₂.1)

/-- Exact membership characterization of `genCongRecs`. -/
lemma mem_genCongRecs_iff {J span W₂ Δ₀ : ℕ} {primes : List ℕ}
    (hpr : ∀ p ∈ primes, p.Prime) (r : ℕ × ℕ) :
    r ∈ genCongRecs J span W₂ Δ₀ primes ↔
      r.2 ∈ primes ∧ ∃ j u, 1 ≤ j ∧ j ≤ J ∧ u < span ∧
        r.1 = (j - 1) * span + u ∧ (j * W₂ + u) % r.2 = (Δ₀ + 1) % r.2 := by
  unfold genCongRecs genCongRecsForP
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨p, hp, u, hu, hmem⟩
    rw [mem_congAP_iff (hpr p hp)] at hmem
    rcases hmem with ⟨hr2, j, hj1, hjJ, hr1, hcong⟩
    rw [hr2]
    exact ⟨hp, j, u, hj1, hjJ, hu, hr1, hcong⟩
  · rintro ⟨hr2, j, u, hj1, hjJ, hu, hr1, hcong⟩
    refine ⟨r.2, hr2, u, hu, ?_⟩
    rw [mem_congAP_iff (hpr r.2 hr2)]
    exact ⟨rfl, j, hj1, hjJ, hr1, hcong⟩

/-- Bound on the number of emitted congruence records: under `2 * Δ₀ + 1 < W₂` and `Δ₀ ≤ n`,
every emitted record `(key, p)` corresponds to a prime divisor `p ∣ mOfJU W₂ Δ₀ j u` of a valid
`m ∈ E`, so total emitted records `≤ ∑_{m ∈ E} τ(m)`. -/
theorem genCongRecs_length_le {n W₂ Δ₀ : ℕ} {primes : List ℕ}
    (h2Δ : 2 * Δ₀ + 1 < W₂) (hΔn : Δ₀ ≤ n)
    (hnodup : primes.Nodup) (hpr : ∀ p ∈ primes, p.Prime) :
    let J := n / W₂
    let S := Nat.sqrt (2 * n) + 1
    (genCongRecs J (2 * Δ₀ + 1) W₂ Δ₀ primes).length ≤
      2 * (2 * Δ₀ + 1) * W₂.divisors.card * (S + J * (Nat.log 2 S + 1)) := by
  set J := n / W₂
  set span := 2 * Δ₀ + 1
  set S := Nat.sqrt (2 * n) + 1
  set recs := genCongRecs J span W₂ Δ₀ primes
  have hrecs_nodup : recs.Nodup := genCongRecs_nodup (by omega) hnodup hpr
  have hcard_eq : recs.length = recs.toFinset.card := (List.toFinset_card_of_nodup hrecs_nodup).symm
  -- Map `recs.toFinset` into `Σ j ∈ Icc 1 J, Σ u ∈ range span, (mOfJU W₂ Δ₀ j u).divisors`
  let tgt := (Finset.Icc 1 J).biUnion fun j =>
    (Finset.range span).biUnion fun u =>
      (mOfJU W₂ Δ₀ j u).divisors.image (fun d => ((j - 1) * span + u, d))
  have hsub : recs.toFinset ⊆ tgt := by
    intro r hr
    have hmem := (mem_genCongRecs_iff hpr r).mp (List.mem_toFinset.mp hr)
    rcases hmem with ⟨hp, j, u, hj1, hjJ, hu, hr1, hcong⟩
    have hv : validM n W₂ Δ₀ j u = true := validM_of_bounds h2Δ hΔn hj1 hjJ hu
    have hm_pos : 1 ≤ mOfJU W₂ Δ₀ j u := (mOfJU_pos_and_le hv).1
    have hle_jWu : Δ₀ + 1 ≤ j * W₂ + u := by
      have := (validM_iff n W₂ Δ₀ j u).mp hv; omega
    have hp_dvd : r.2 ∣ mOfJU W₂ Δ₀ j u := by
      unfold mOfJU
      have hp_pos : 0 < r.2 := (hpr r.2 hp).pos
      have hq : (Δ₀ + 1) / r.2 ≤ (j * W₂ + u) / r.2 := Nat.div_le_div_right hle_jWu
      have h1 := Nat.div_add_mod (j * W₂ + u) r.2
      have h2 := Nat.div_add_mod (Δ₀ + 1) r.2
      have hsub_eq : j * W₂ + u - (Δ₀ + 1) = r.2 * ((j * W₂ + u) / r.2 - (Δ₀ + 1) / r.2) := by
        rw [Nat.mul_sub]; omega
      rw [hsub_eq]; exact dvd_mul_right r.2 _
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjJ⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
    refine Finset.mem_image.mpr ⟨r.2, Nat.mem_divisors.mpr ⟨hp_dvd, by omega⟩, ?_⟩
    rcases r with ⟨k, q⟩; dsimp only at hr1; rw [hr1]
  have htgt_le : tgt.card ≤
      ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range span,
        (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0) := by
    calc tgt.card
        ≤ ∑ j ∈ Finset.Icc 1 J,
            ((Finset.range span).biUnion fun u =>
              (mOfJU W₂ Δ₀ j u).divisors.image (fun d => ((j - 1) * span + u, d))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range span,
            ((mOfJU W₂ Δ₀ j u).divisors.image (fun d => ((j - 1) * span + u, d))).card :=
          Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Finset.range span,
            (if validM n W₂ Δ₀ j u = true then (mOfJU W₂ Δ₀ j u).divisors.card else 0) := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun u hu => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
          have hu' : u < span := Finset.mem_range.mp hu
          have hv : validM n W₂ Δ₀ j u = true := validM_of_bounds h2Δ hΔn hj1 hjJ hu'
          simp only [hv, ↓reduceIte]
          exact Finset.card_image_le
  dsimp only
  dsimp only [recs] at hcard_eq
  rw [hcard_eq]
  exact le_trans (le_trans (Finset.card_le_card hsub) htgt_le) (sum_divisors_E_le n W₂ Δ₀ (by omega))

/-! ### Stage 2 & Stage 3: Sorted Stream Scan & Squarefree Divisor Expansion -/

/-- Stage 2: sort all congruence records by `key = (j - 1) * (2 * Δ₀ + 1) + u`. -/
def sortedCongRecs (n W₂ Δ₀ : ℕ) (primes : List ℕ) : List (ℕ × ℕ) :=
  mergeSortNatPair (genCongRecs (n / W₂) (2 * Δ₀ + 1) W₂ Δ₀ primes)

/-- Expand a list of `(p, f(p))` pairs into all squarefree divisors `(d, isNeg, fSum)`
by list-doubling. -/
def expandSqfreeDivs (pfs : List (ℕ × ℕ)) : List (ℕ × (Bool × ℕ)) :=
  pfs.foldl (fun acc pf => acc ++ acc.map (fun e => (e.1 * pf.1, (!e.2.1, e.2.2 + pf.2)))) [(1, (false, 0))]

lemma expandSqfreeDivs_length (pfs : List (ℕ × ℕ)) :
    (expandSqfreeDivs pfs).length = 2 ^ pfs.length := by
  unfold expandSqfreeDivs
  suffices h : ∀ (xs : List (ℕ × ℕ)) (acc : List (ℕ × (Bool × ℕ))),
      (xs.foldl (fun acc pf => acc ++ acc.map (fun e => (e.1 * pf.1, (!e.2.1, e.2.2 + pf.2)))) acc).length =
        acc.length * 2 ^ xs.length by
    simpa using h pfs [(1, (false, 0))]
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons pf xs ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.length_append, List.length_map, List.length_cons, pow_succ]
    ring

/-- Pure `ℕ`-pair `(pos, neg)` update for a single squarefree divisor `(d, isNeg, fSum)`. -/
def stepDivCorr (L T n Δ₀ u fx m : ℕ) (acc : ℕ × ℕ) (e : ℕ × (Bool × ℕ)) : ℕ × ℕ :=
  let d := e.1; let isNeg := e.2.1; let fSum := e.2.2
  let k := m / d
  if k ≤ n then
    let b1 := decide (u ≤ Δ₀)
    let b2 := decide (logApprox L T k + fSum ≤ fx)
    if b1 = b2 then acc
    else if b1 then
      if isNeg then (acc.1, acc.2 + 1) else (acc.1 + 1, acc.2)
    else
      if isNeg then (acc.1 + 1, acc.2) else (acc.1, acc.2 + 1)
  else acc

/-- Accumulate `(pos, neg)` over a list of squarefree divisors `divs`. -/
def evalDivsCorr (L T n Δ₀ u fx m : ℕ) (divs : List (ℕ × (Bool × ℕ))) (acc : ℕ × ℕ) : ℕ × ℕ :=
  divs.foldl (stepDivCorr L T n Δ₀ u fx m) acc

/-- Signed value of `evalDivsCorr` equals initial value plus sum over `divs`. -/
lemma evalDivsCorr_int_eq (L T n Δ₀ u fx m : ℕ) :
    ∀ (divs : List (ℕ × (Bool × ℕ))) (acc : ℕ × ℕ),
      ((evalDivsCorr L T n Δ₀ u fx m divs acc).1 : ℤ) -
        ((evalDivsCorr L T n Δ₀ u fx m divs acc).2 : ℤ) =
      ((acc.1 : ℤ) - (acc.2 : ℤ)) +
        (divs.map (fun e =>
          if m / e.1 ≤ n then
            (if e.2.1 then (-1 : ℤ) else 1) *
              ((if u ≤ Δ₀ then (1 : ℤ) else 0) - (if logApprox L T (m / e.1) + e.2.2 ≤ fx then 1 else 0))
          else 0)).sum
  | [], acc => by simp [evalDivsCorr]
  | e :: es, acc => by
    change ((es.foldl (stepDivCorr L T n Δ₀ u fx m) (stepDivCorr L T n Δ₀ u fx m acc e)).1 : ℤ) -
      ((es.foldl (stepDivCorr L T n Δ₀ u fx m) (stepDivCorr L T n Δ₀ u fx m acc e)).2 : ℤ) = _
    have ih := evalDivsCorr_int_eq L T n Δ₀ u fx m es (stepDivCorr L T n Δ₀ u fx m acc e)
    unfold evalDivsCorr at ih
    rw [ih, List.map_cons, List.sum_cons]
    have hstep :
        ((stepDivCorr L T n Δ₀ u fx m acc e).1 : ℤ) - ((stepDivCorr L T n Δ₀ u fx m acc e).2 : ℤ) =
        ((acc.1 : ℤ) - (acc.2 : ℤ)) +
          (if m / e.1 ≤ n then
            (if e.2.1 then (-1 : ℤ) else 1) *
              ((if u ≤ Δ₀ then (1 : ℤ) else 0) - (if logApprox L T (m / e.1) + e.2.2 ≤ fx then 1 else 0))
          else 0) := by
      unfold stepDivCorr
      rcases e with ⟨d, ⟨isNeg, fSum⟩⟩
      dsimp only
      by_cases hkn : m / d ≤ n
      · simp only [hkn, ↓reduceIte]
        by_cases hu : u ≤ Δ₀ <;> by_cases hf : logApprox L T (m / d) + fSum ≤ fx <;>
          cases isNeg <;> simp [hu, hf] <;> ring
      · simp [hkn]
    rw [hstep]; ring

/-- Bound on `evalDivsCorr` accumulator growth: at most `+1` per divisor. -/
lemma evalDivsCorr_add_le (L T n Δ₀ u fx m : ℕ) :
    ∀ (divs : List (ℕ × (Bool × ℕ))) (acc : ℕ × ℕ),
      (evalDivsCorr L T n Δ₀ u fx m divs acc).1 + (evalDivsCorr L T n Δ₀ u fx m divs acc).2 ≤
        acc.1 + acc.2 + divs.length
  | [], acc => by simp [evalDivsCorr]
  | e :: es, acc => by
    have ih := evalDivsCorr_add_le L T n Δ₀ u fx m es (stepDivCorr L T n Δ₀ u fx m acc e)
    have hst : (stepDivCorr L T n Δ₀ u fx m acc e).1 + (stepDivCorr L T n Δ₀ u fx m acc e).2 ≤
        acc.1 + acc.2 + 1 := by
      unfold stepDivCorr
      rcases e with ⟨d, ⟨isNeg, fSum⟩⟩
      dsimp only
      by_cases hkn : m / d ≤ n
      · simp only [hkn, ↓reduceIte]
        split_ifs <;> omega
      · simp only [hkn, ↓reduceIte]; omega
    change (evalDivsCorr L T n Δ₀ u fx m es (stepDivCorr L T n Δ₀ u fx m acc e)).1 +
      (evalDivsCorr L T n Δ₀ u fx m es (stepDivCorr L T n Δ₀ u fx m acc e)).2 ≤
        acc.1 + acc.2 + (es.length + 1)
    omega

/-- Exact correspondence between `expandSqfreeDivs (ps.map (fun p => (p, f p)))` and
the `Finset.powerset` of `ps.toFinset` when `ps.Nodup`. -/
lemma expandSqfreeDivs_sum_eq (f : ℕ → ℕ) :
    ∀ {ps : List ℕ}, ps.Nodup → ∀ (g : ℕ × (Bool × ℕ) → ℤ),
      ((expandSqfreeDivs (ps.map (fun p => (p, f p)))).map g).sum =
        ∑ A ∈ ps.toFinset.powerset,
          g (∏ p ∈ A, p, (decide (Odd A.card), ∑ p ∈ A, f p)) := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil =>
    intro _ g
    simp [expandSqfreeDivs]
  | append_singleton ps q ih =>
    intro hnodup g
    have hnd_ps : ps.Nodup := (List.nodup_append.mp hnodup).1
    have hq_not_mem : q ∉ ps := by
      have hdisj := (List.nodup_append.mp hnodup).2.2
      intro hmem
      exact hdisj q hmem q (List.mem_singleton_self q) rfl
    have hq_not_fin : q ∉ ps.toFinset := by simpa using hq_not_mem
    unfold expandSqfreeDivs
    rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set divs := expandSqfreeDivs (ps.map (fun p => (p, f p)))
    change ((divs ++ divs.map (fun e => (e.1 * q, (!e.2.1, e.2.2 + f q)))).map g).sum = _
    rw [List.map_append, List.sum_append, List.map_map]
    have h1 := ih hnd_ps g
    have h2 := ih hnd_ps (fun e => g (e.1 * q, (!e.2.1, e.2.2 + f q)))
    have hfin_eq : (ps ++ [q]).toFinset = insert q ps.toFinset := by
      ext x; simp
    change (divs.map g).sum + (divs.map (fun e => g (e.1 * q, (!e.2.1, e.2.2 + f q)))).sum = _
    rw [h1, h2, hfin_eq, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun A hA => ?_
        have hqA : q ∉ A := fun h => hq_not_fin (Finset.mem_powerset.mp hA h)
        congr 1
        apply Prod.ext
        · dsimp only; rw [Finset.prod_insert hqA, mul_comm]
        · apply Prod.ext
          · dsimp only; rw [Finset.card_insert_of_notMem hqA]
            by_cases hodd : Odd A.card
            · have hev : ¬ Odd (A.card + 1) := by
                rcases hodd with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
              simp [hodd, hev]
            · have hodd' : Odd (A.card + 1) := by
                rcases Nat.even_or_odd A.card with ⟨k, hk⟩ | h
                · exact ⟨k, by omega⟩
                · exact absurd h hodd
              simp [hodd, hodd']
          · dsimp only; rw [Finset.sum_insert hqA, add_comm]
      · intro A₁ hA₁ A₂ hA₂ heq
        have hq₁ : q ∉ A₁ := fun h => hq_not_fin (Finset.mem_powerset.mp hA₁ h)
        have hq₂ : q ∉ A₂ := fun h => hq_not_fin (Finset.mem_powerset.mp hA₂ h)
        have := congr_arg (fun S => S.erase q) heq
        simpa [Finset.erase_insert hq₁, Finset.erase_insert hq₂] using this
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      exact hq_not_fin (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self q B))

/-- Evaluate the local correction update at `(j, u)` given the list `ps` of primes `≤ z₀`
dividing `m = mOfJU W₂ Δ₀ j u`. -/
def evalAtM (L T n W₂ Δ₀ j u fx : ℕ) (ps : List ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  if validM n W₂ Δ₀ j u = true then
    let m := mOfJU W₂ Δ₀ j u
    let pfs := ps.map (fun p => (p, logApprox L T p))
    let divs := expandSqfreeDivs pfs
    evalDivsCorr L T n Δ₀ u fx m divs acc
  else acc

/-- Exact algebraic equivalence between `evalAtM` and `localCorrAtM` when `ps` is duplicate-free
and `ps.toFinset = (Nat.gcd m (primorial z₀)).primeFactors`. -/
lemma evalAtM_int_eq {L T n W₂ z₀ Δ₀ j u : ℕ} {ps : List ℕ}
    (hnodup : ps.Nodup)
    (hset : validM n W₂ Δ₀ j u = true →
      ps.toFinset = (Nat.gcd (mOfJU W₂ Δ₀ j u) (PrimeMTM.primorial z₀)).primeFactors)
    (acc : ℕ × ℕ) :
    ((evalAtM L T n W₂ Δ₀ j u (logApprox L T (j * W₂ - 1)) ps acc).1 : ℤ) -
      ((evalAtM L T n W₂ Δ₀ j u (logApprox L T (j * W₂ - 1)) ps acc).2 : ℤ) =
    ((acc.1 : ℤ) - (acc.2 : ℤ)) + localCorrAtM L T n W₂ z₀ Δ₀ j u := by
  unfold evalAtM localCorrAtM
  by_cases hv : validM n W₂ Δ₀ j u = true
  · simp only [hv, ↓reduceIte]
    set m := mOfJU W₂ Δ₀ j u
    set g := Nat.gcd m (PrimeMTM.primorial z₀)
    have hm1 : 1 ≤ m := (mOfJU_pos_and_le hv).1
    have hPi0 : 0 < PrimeMTM.primorial z₀ := PrimeMTM.primorial_pos z₀
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm1
    have hg_sqf : Squarefree g := (squarefree_primorial_local z₀).squarefree_of_dvd (Nat.gcd_dvd_right m _)
    rw [evalDivsCorr_int_eq, expandSqfreeDivs_sum_eq (logApprox L T) hnodup]
    congr 1
    rw [hset hv]
    -- Bijection `A ∈ g.primeFactors.powerset ↦ ∏ p ∈ A, p ∈ g.divisors`
    refine Finset.sum_bij (fun A _ => ∏ p ∈ A, p) ?_ ?_ ?_ ?_
    · intro A hA
      have hSub : A ⊆ g.primeFactors := Finset.mem_powerset.mp hA
      have hdvd : (∏ p ∈ A, p) ∣ g :=
        dvd_trans (Finset.prod_dvd_prod_of_subset A g.primeFactors id hSub) (Nat.prod_primeFactors_dvd g)
      exact Nat.mem_divisors.mpr ⟨hdvd, Nat.ne_of_gt hg_pos⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      have hSub₁ : A₁ ⊆ g.primeFactors := Finset.mem_powerset.mp hA₁
      have hSub₂ : A₂ ⊆ g.primeFactors := Finset.mem_powerset.mp hA₂
      have h1 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hSub₁ hp))
      have h2 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hSub₂ hp))
      rw [← h1, ← h2, heq]
    · intro d hd
      have hd_dvd : d ∣ g := Nat.dvd_of_mem_divisors hd
      have hd_sqf : Squarefree d := hg_sqf.squarefree_of_dvd hd_dvd
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd_dvd (Nat.ne_of_gt hg_pos)), ?_⟩
      exact Nat.prod_primeFactors_of_squarefree hd_sqf
    · intro A hA
      have hSub : A ⊆ g.primeFactors := Finset.mem_powerset.mp hA
      have hApr : ∀ p ∈ A, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSub hp)
      set d := ∏ p ∈ A, p
      have hd_pf : d.primeFactors = A := primeFactors_prod_primes hApr
      have hd_sqf : Squarefree d := by
        have hdvd : d ∣ g :=
          dvd_trans (Finset.prod_dvd_prod_of_subset A g.primeFactors id hSub) (Nat.prod_primeFactors_dvd g)
        exact hg_sqf.squarefree_of_dvd hdvd
      have hmob : (moebius d : ℤ) = if decide (Odd A.card) = true then (-1 : ℤ) else 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sqf, cardFactors_prod_primes_local hApr]
        by_cases hodd : Odd A.card
        · simp [hodd, Odd.neg_one_pow hodd]
        · have hev : Even A.card := (Nat.even_or_odd A.card).resolve_right hodd
          simp [hodd, Even.neg_one_pow hev]
      unfold localCorrTerm
      dsimp only
      rw [hd_pf, hmob]
  · simp [hv]

/-- Consume all leading records from `recs` with `.1 ≤ key`, returning `(ps, rest)` where `ps`
holds `.2` for records with `.1 = key` (in reverse order of consumption) and `rest` starts with
the first record with `.1 > key`. -/
def consumeKeyAux (key : ℕ) : List (ℕ × ℕ) → List ℕ → List ℕ × List (ℕ × ℕ)
  | [], ps => (ps, [])
  | r :: rs, ps =>
      if r.1 < key then consumeKeyAux key rs ps
      else if r.1 = key then consumeKeyAux key rs (r.2 :: ps)
      else (ps, r :: rs)

def consumeKey (key : ℕ) (recs : List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
  consumeKeyAux key recs []

lemma consumeKeyAux_spec (key : ℕ) :
    ∀ (recs : List (ℕ × ℕ)) (ps : List ℕ),
      recs.Pairwise (fun a b => a.1 ≤ b.1) →
      (∀ r ∈ recs, key ≤ r.1) →
      let res := consumeKeyAux key recs ps
      res.2.Pairwise (fun a b => a.1 ≤ b.1) ∧
      (∀ r ∈ res.2, key + 1 ≤ r.1) ∧
      (∀ p, p ∈ res.1 ↔ p ∈ ps ∨ (key, p) ∈ recs) ∧
      (recs.Nodup → ps.Nodup → (∀ p ∈ ps, (key, p) ∉ recs) → res.1.Nodup) ∧
      (recs.Nodup → res.2.Nodup) ∧
      (∀ r, r ∈ res.2 ↔ r ∈ recs ∧ key < r.1)
  | [], ps, _, _ => by
      simp [consumeKeyAux]
  | r :: rs, ps, hpw, hge => by
      rcases List.pairwise_cons.mp hpw with ⟨hr_le, hrs_pw⟩
      have hr_ge : key ≤ r.1 := hge r (List.mem_cons_self ..)
      have hnotlt : ¬ r.1 < key := by omega
      unfold consumeKeyAux
      simp only [hnotlt, ↓reduceIte]
      by_cases heq : r.1 = key
      · simp only [heq, ↓reduceIte]
        have hrs_ge : ∀ r' ∈ rs, key ≤ r'.1 := fun r' hr' => hge r' (List.mem_cons_of_mem r hr')
        have ih := consumeKeyAux_spec key rs (r.2 :: ps) hrs_pw hrs_ge
        refine ⟨ih.1, ih.2.1, ?_, ?_, ?_, ?_⟩
        · intro p
          rw [ih.2.2.1 p]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | hps) | hmem)
            · right; left; rcases r with ⟨k, q⟩; dsimp only at heq; subst heq; rfl
            · left; exact hps
            · right; right; exact hmem
          · rintro (hps | (hreq | hmem))
            · left; right; exact hps
            · left; left; exact congr_arg Prod.snd hreq
            · right; exact hmem
        · intro hnd_cons hnd_ps hdisj
          rcases List.nodup_cons.mp hnd_cons with ⟨hr_not_rs, hnd_rs⟩
          have hr2_not_ps : r.2 ∉ ps := by
            intro hmem
            have h1 := hdisj r.2 hmem
            apply h1
            have : (key, r.2) = r := by rcases r with ⟨k, q⟩; dsimp only at heq; subst heq; rfl
            rw [this]; exact List.mem_cons_self ..
          refine ih.2.2.2.1 hnd_rs (List.nodup_cons.mpr ⟨hr2_not_ps, hnd_ps⟩) ?_
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · have : (key, r.2) = r := by rcases r with ⟨k, q⟩; dsimp only at heq; subst heq; rfl
            rw [this]; exact hr_not_rs
          · intro hmem; exact hdisj p hp' (List.mem_cons_of_mem r hmem)
        · intro hnd; exact ih.2.2.2.2.1 (List.nodup_cons.mp hnd).2
        · intro r'
          rw [ih.2.2.2.2.2 r']
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hmem, hgt⟩; exact ⟨Or.inr hmem, hgt⟩
          · rintro ⟨rfl | hmem, hgt⟩; omega; exact ⟨hmem, hgt⟩
      · simp only [heq, ↓reduceIte]
        have hr_gt : key + 1 ≤ r.1 := by omega
        refine ⟨hpw, ?_, ?_, ?_, fun h => h, ?_⟩
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hr''
          · exact hr_gt
          · have := hr_le r' hr''; omega
        · intro p
          constructor
          · intro hp; exact Or.inl hp
          · rintro (hp | hmem)
            · exact hp
            · rcases List.mem_cons.mp hmem with h1 | h2
              · have := congr_arg Prod.fst h1; dsimp only at this; omega
              · have := hr_le (key, p) h2; dsimp only at this; omega
        · intro _ hnd_ps _; exact hnd_ps
        · intro r'
          constructor
          · intro hr'
            refine ⟨hr', ?_⟩
            rcases List.mem_cons.mp hr' with rfl | hr''
            · omega
            · have := hr_le r' hr''; omega
          · rintro ⟨hr', _⟩; exact hr'

lemma consumeKey_spec {key : ℕ} {recs : List (ℕ × ℕ)}
    (hpw : recs.Pairwise (fun a b => a.1 ≤ b.1))
    (hnd : recs.Nodup)
    (hge : ∀ r ∈ recs, key ≤ r.1) :
    let res := consumeKey key recs
    res.2.Pairwise (fun a b => a.1 ≤ b.1) ∧
    res.2.Nodup ∧
    (∀ r ∈ res.2, key + 1 ≤ r.1) ∧
    res.1.Nodup ∧
    (∀ p, p ∈ res.1 ↔ (key, p) ∈ recs) ∧
    (∀ r, r ∈ res.2 ↔ r ∈ recs ∧ key < r.1) := by
  have h := consumeKeyAux_spec key recs [] hpw hge
  refine ⟨h.1, h.2.2.2.2.1 hnd, h.2.1, h.2.2.2.1 hnd List.nodup_nil (fun _ hm => nomatch hm), ?_, h.2.2.2.2.2⟩
  intro p; unfold consumeKey; simpa using h.2.2.1 p

/-- Scan `u = 0, ..., span - 1` for a fixed `j` (`1 ≤ j ≤ J`), consuming from `recs` in lockstep. -/
def scanUForJ (L T n W₂ Δ₀ j fx : ℕ) :
    ℕ → ℕ → ℕ × ℕ → List (ℕ × ℕ) → (ℕ × ℕ) × List (ℕ × ℕ)
  | 0, _, acc, recs => (acc, recs)
  | rem + 1, u, acc, recs =>
      let span := 2 * Δ₀ + 1
      let key := (j - 1) * span + u
      let cr := consumeKey key recs
      let acc' := evalAtM L T n W₂ Δ₀ j u fx cr.1 acc
      scanUForJ L T n W₂ Δ₀ j fx rem (u + 1) acc' cr.2

/-- Exact specification of `scanUForJ`. -/
lemma scanUForJ_spec {L T n W₂ z₀ Δ₀ j : ℕ}
    (h2Δ : 2 * Δ₀ + 1 < W₂) (hj1 : 1 ≤ j) (hjJ : j ≤ n / W₂)
    (hpr_eq : ∀ p, p ∈ (Finset.Icc 1 z₀).filter Nat.Prime ↔ p.Prime ∧ p ≤ z₀) :
    ∀ (rem u : ℕ), u + rem = 2 * Δ₀ + 1 → ∀ (acc : ℕ × ℕ) (recs : List (ℕ × ℕ)),
      recs.Pairwise (fun a b => a.1 ≤ b.1) →
      recs.Nodup →
      (∀ r ∈ recs, (j - 1) * (2 * Δ₀ + 1) + u ≤ r.1) →
      (∀ r, r ∈ recs ↔
        r.2.Prime ∧ r.2 ≤ z₀ ∧
        ∃ j' u', 1 ≤ j' ∧ j' ≤ n / W₂ ∧ u' < 2 * Δ₀ + 1 ∧
          r.1 = (j' - 1) * (2 * Δ₀ + 1) + u' ∧
          (j - 1) * (2 * Δ₀ + 1) + u ≤ r.1 ∧
          (j' * W₂ + u') % r.2 = (Δ₀ + 1) % r.2) →
      let out := scanUForJ L T n W₂ Δ₀ j (logApprox L T (j * W₂ - 1)) rem u acc recs
      out.2.Pairwise (fun a b => a.1 ≤ b.1) ∧
      out.2.Nodup ∧
      (∀ r ∈ out.2, j * (2 * Δ₀ + 1) ≤ r.1) ∧
      (∀ r, r ∈ out.2 ↔
        r.2.Prime ∧ r.2 ≤ z₀ ∧
        ∃ j' u', 1 ≤ j' ∧ j' ≤ n / W₂ ∧ u' < 2 * Δ₀ + 1 ∧
          r.1 = (j' - 1) * (2 * Δ₀ + 1) + u' ∧
          j * (2 * Δ₀ + 1) ≤ r.1 ∧
          (j' * W₂ + u') % r.2 = (Δ₀ + 1) % r.2) ∧
      ((out.1.1 : ℤ) - (out.1.2 : ℤ) =
        ((acc.1 : ℤ) - (acc.2 : ℤ)) +
          ∑ d ∈ Finset.range rem, localCorrAtM L T n W₂ z₀ Δ₀ j (u + d))
  | 0, u, hbound, acc, recs, hpw, hnd, hge, hmem => by
      have hkey_eq : (j - 1) * (2 * Δ₀ + 1) + u = j * (2 * Δ₀ + 1) := by
        have h1 : u = 2 * Δ₀ + 1 := by omega
        rw [h1]; rcases j with _ | j'; omega; simp [Nat.succ_mul]
      rw [hkey_eq] at hge hmem
      unfold scanUForJ; dsimp only
      refine ⟨hpw, hnd, hge, hmem, by simp⟩
  | rem + 1, u, hbound, acc, recs, hpw, hnd, hge, hmem => by
      set span := 2 * Δ₀ + 1
      set key := (j - 1) * span + u
      have hu_lt : u < span := by omega
      have hcr := consumeKey_spec (key := key) hpw hnd hge
      set cr := consumeKey key recs
      -- Prove `cr.1.toFinset = (Nat.gcd m (primorial z₀)).primeFactors` when `validM` holds
      have hps_set : validM n W₂ Δ₀ j u = true →
          cr.1.toFinset = (Nat.gcd (mOfJU W₂ Δ₀ j u) (PrimeMTM.primorial z₀)).primeFactors := by
        intro hv
        have hm1 : 1 ≤ mOfJU W₂ Δ₀ j u := (mOfJU_pos_and_le hv).1
        have hle_jWu : Δ₀ + 1 ≤ j * W₂ + u := by
          have := (validM_iff n W₂ Δ₀ j u).mp hv; omega
        ext p
        rw [List.mem_toFinset, hcr.2.2.2.2.1 p, hmem (key, p)]
        rw [Nat.mem_primeFactors, Nat.dvd_gcd_iff]
        dsimp only [Prod.fst, Prod.snd]
        constructor
        · rintro ⟨hp, hpz, j', u', hj'1, _, hu', hkeq, _, hcong⟩
          -- `key = (j - 1) * span + u = (j' - 1) * span + u'` forces `j' = j` and `u' = u`
          have hu_eq : u = u' := by
            have h1 : ((j - 1) * span + u) % span = u := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu_lt]
            have h2 : ((j' - 1) * span + u') % span = u' := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu']
            rw [← h1, ← h2]; exact congr_arg (· % span) hkeq
          have hj_eq : j = j' := by
            have hspan_pos : 0 < span := by omega
            have h1 : (j - 1) * span = (j' - 1) * span := by omega
            have h2 : j - 1 = j' - 1 := Nat.eq_of_mul_eq_mul_right hspan_pos h1
            omega
          subst hu_eq; subst hj_eq
          refine ⟨hp, ⟨?_, (PrimeMTM.prime_dvd_primorial_iff hp).mpr hpz⟩,
            Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hm1)⟩
          -- `p ∣ mOfJU W₂ Δ₀ j u` from `(j * W₂ + u) % p = (Δ₀ + 1) % p`
          unfold mOfJU
          have hq : (Δ₀ + 1) / p ≤ (j * W₂ + u) / p := Nat.div_le_div_right hle_jWu
          have h1 := Nat.div_add_mod (j * W₂ + u) p
          have h2 := Nat.div_add_mod (Δ₀ + 1) p
          have hsub_eq : j * W₂ + u - (Δ₀ + 1) = p * ((j * W₂ + u) / p - (Δ₀ + 1) / p) := by
            rw [Nat.mul_sub]; omega
          rw [hsub_eq]; exact dvd_mul_right p _
        · rintro ⟨hp, ⟨hpm, hpPi⟩, _⟩
          have hpz : p ≤ z₀ := (PrimeMTM.prime_dvd_primorial_iff hp).mp hpPi
          refine ⟨hp, hpz, j, u, hj1, hjJ, hu_lt, rfl, le_rfl, ?_⟩
          rcases hpm with ⟨q, hq⟩
          unfold mOfJU at hq
          have hadd : j * W₂ + u = (Δ₀ + 1) + p * q := by omega
          rw [hadd, Nat.add_mul_mod_self_left]
      have hstep := evalAtM_int_eq (L := L) (T := T) (n := n) (W₂ := W₂) (z₀ := z₀) (Δ₀ := Δ₀)
        (j := j) (u := u) hcr.2.2.2.1 hps_set acc
      have hrest_mem : ∀ r, r ∈ cr.2 ↔
          r.2.Prime ∧ r.2 ≤ z₀ ∧
          ∃ j' u', 1 ≤ j' ∧ j' ≤ n / W₂ ∧ u' < span ∧
            r.1 = (j' - 1) * span + u' ∧
            (j - 1) * span + (u + 1) ≤ r.1 ∧
            (j' * W₂ + u') % r.2 = (Δ₀ + 1) % r.2 := by
        intro r
        rw [hcr.2.2.2.2.2 r, hmem r]
        constructor
        · rintro ⟨⟨hp, hpz, j', u', hj'1, hj'J, hu', hkeq, _, hcong⟩, hgt⟩
          exact ⟨hp, hpz, j', u', hj'1, hj'J, hu', hkeq, by omega, hcong⟩
        · rintro ⟨hp, hpz, j', u', hj'1, hj'J, hu', hkeq, hge', hcong⟩
          exact ⟨⟨hp, hpz, j', u', hj'1, hj'J, hu', hkeq, by omega, hcong⟩, by omega⟩
      have hrest_ge : ∀ r ∈ cr.2, (j - 1) * span + (u + 1) ≤ r.1 := fun r hr => by
        have := hcr.2.2.1 r hr; omega
      have ih := scanUForJ_spec (L := L) (T := T) h2Δ hj1 hjJ hpr_eq rem (u + 1) (by omega)
        (evalAtM L T n W₂ Δ₀ j u (logApprox L T (j * W₂ - 1)) cr.1 acc) cr.2
        hcr.1 hcr.2.1 hrest_ge hrest_mem
      unfold scanUForJ
      dsimp only at ih ⊢
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_⟩
      rw [ih.2.2.2.2, hstep, Finset.sum_range_succ']
      have hshift : ∀ d : ℕ, u + 1 + d = u + (d + 1) := fun d => by omega
      simp_rw [hshift]
      simp only [add_zero]
      ring

/-- Scan all `j = j₀, ..., j₀ + rem - 1` linearly over `recs`, collecting `(pos, neg)` pairs
(accumulated in reverse and reversed at the end). -/
def scanAllJAux (L T n W₂ Δ₀ : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, outRev => outRev.reverse
  | rem + 1, j, recs, outRev =>
      let fx := logApprox L T (j * W₂ - 1)
      let res := scanUForJ L T n W₂ Δ₀ j fx (2 * Δ₀ + 1) 0 (0, 0) recs
      scanAllJAux L T n W₂ Δ₀ rem (j + 1) res.2 (res.1 :: outRev)

/-- Full Stage 3 scan over `j = 1, ..., n / W₂`. -/
def scanLocalCorr (L T n W₂ Δ₀ : ℕ) (recs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  scanAllJAux L T n W₂ Δ₀ (n / W₂) 1 recs []

/-- Full 3-stage executable local correction returning `[(pos₁, neg₁), ..., (pos_J, neg_J)]`. -/
def localCorrectionPairs (L T n W₂ Δ₀ : ℕ) (primes : List ℕ) : List (ℕ × ℕ) :=
  scanLocalCorr L T n W₂ Δ₀ (sortedCongRecs n W₂ Δ₀ primes)

private lemma scanAllJAux_spec {L T n W₂ z₀ Δ₀ : ℕ}
    (h2Δ : 2 * Δ₀ + 1 < W₂) :
    ∀ (rem j : ℕ), 1 ≤ j → j - 1 + rem = n / W₂ →
      ∀ (recs : List (ℕ × ℕ)) (outRev : List (ℕ × ℕ)),
      outRev.length = j - 1 →
      (∀ i < j - 1,
        let p := outRev.reverse.getD i (0, 0)
        (p.1 : ℤ) - (p.2 : ℤ) = localCorrForJ L T n W₂ z₀ Δ₀ (i + 1)) →
      recs.Pairwise (fun a b => a.1 ≤ b.1) →
      recs.Nodup →
      (∀ r ∈ recs, (j - 1) * (2 * Δ₀ + 1) ≤ r.1) →
      (∀ r, r ∈ recs ↔
        r.2.Prime ∧ r.2 ≤ z₀ ∧
        ∃ j' u', 1 ≤ j' ∧ j' ≤ n / W₂ ∧ u' < 2 * Δ₀ + 1 ∧
          r.1 = (j' - 1) * (2 * Δ₀ + 1) + u' ∧
          (j - 1) * (2 * Δ₀ + 1) ≤ r.1 ∧
          (j' * W₂ + u') % r.2 = (Δ₀ + 1) % r.2) →
      (scanAllJAux L T n W₂ Δ₀ rem j recs outRev).length = n / W₂ ∧
      ∀ i < n / W₂,
        let p := (scanAllJAux L T n W₂ Δ₀ rem j recs outRev).getD i (0, 0)
        (p.1 : ℤ) - (p.2 : ℤ) = localCorrForJ L T n W₂ z₀ Δ₀ (i + 1)
  | 0, j, hj1, hj_end, recs, outRev, hlen, hprev, _, _, _, _ => by
      unfold scanAllJAux
      have hjeq : j - 1 = n / W₂ := by omega
      rw [List.length_reverse, hlen, hjeq]
      refine ⟨rfl, fun i hi => hprev i (by omega)⟩
  | rem + 1, j, hj1, hj_end, recs, outRev, hlen, hprev, hpw, hnd, hge, hmem => by
      have hjJ : j ≤ n / W₂ := by omega
      have hpr_eq : ∀ p, p ∈ (Finset.Icc 1 z₀).filter Nat.Prime ↔ p.Prime ∧ p ≤ z₀ := by
        intro p; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨_, hz⟩, hp⟩ => ⟨hp, hz⟩, fun ⟨hp, hz⟩ => ⟨⟨hp.one_lt.le, hz⟩, hp⟩⟩
      have hge0 : ∀ r ∈ recs, (j - 1) * (2 * Δ₀ + 1) + 0 ≤ r.1 := by simpa using hge
      have hmem0 : ∀ r, r ∈ recs ↔
          r.2.Prime ∧ r.2 ≤ z₀ ∧
          ∃ j' u', 1 ≤ j' ∧ j' ≤ n / W₂ ∧ u' < 2 * Δ₀ + 1 ∧
            r.1 = (j' - 1) * (2 * Δ₀ + 1) + u' ∧
            (j - 1) * (2 * Δ₀ + 1) + 0 ≤ r.1 ∧
            (j' * W₂ + u') % r.2 = (Δ₀ + 1) % r.2 := by simpa using hmem
      have hres := scanUForJ_spec (L := L) (T := T) (n := n) (W₂ := W₂) (z₀ := z₀) (Δ₀ := Δ₀)
        h2Δ hj1 hjJ hpr_eq (2 * Δ₀ + 1) 0 (by omega) (0, 0) recs hpw hnd hge0 hmem0
      set res := scanUForJ L T n W₂ Δ₀ j (logApprox L T (j * W₂ - 1)) (2 * Δ₀ + 1) 0 (0, 0) recs
      have hres_val : (res.1.1 : ℤ) - (res.1.2 : ℤ) = localCorrForJ L T n W₂ z₀ Δ₀ j := by
        have h := hres.2.2.2.2
        simp only [Nat.cast_zero, sub_zero, zero_add] at h
        exact h
      unfold scanAllJAux
      dsimp only
      refine scanAllJAux_spec h2Δ rem (j + 1) (by omega) (by omega) res.2 (res.1 :: outRev)
        (by simp [hlen]; omega) ?_ hres.1 hres.2.1
        (by simpa using hres.2.2.1) (by simpa using hres.2.2.2.1)
      intro i hi
      rw [List.reverse_cons]
      have hrevLen : outRev.reverse.length = j - 1 := by rw [List.length_reverse, hlen]
      by_cases hilt : i < j - 1
      · have hget : (outRev.reverse ++ [res.1]).getD i (0, 0) = outRev.reverse.getD i (0, 0) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < outRev.reverse.length)]
        rw [hget]
        exact hprev i hilt
      · have hieq : i = j - 1 := by omega
        have hget : (outRev.reverse ++ [res.1]).getD i (0, 0) = res.1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : outRev.reverse.length ≤ i)]
          simp [hrevLen, hieq]
        rw [hget]
        have hj_eq : i + 1 = j := by omega
        rw [hj_eq]
        exact hres_val

/-- **Main Executable Equivalence Theorem (`localCorrectionPairs_spec`)**:
When `primes` is a duplicate-free list of all primes `≤ z₀` and `2 * Δ₀ + 1 < W₂`,
`localCorrectionPairs L T n W₂ Δ₀ primes` has length `n / W₂` and its `(j - 1)`-th pair
`(pos, neg)` satisfies `(pos : ℤ) - (neg : ℤ) = localCorrForJ L T n W₂ z₀ Δ₀ j`! -/
theorem localCorrectionPairs_spec {L T n W₂ z₀ Δ₀ : ℕ} {primes : List ℕ}
    (h2Δ : 2 * Δ₀ + 1 < W₂)
    (hnodup : primes.Nodup)
    (hpr_iff : ∀ p, p ∈ primes ↔ p.Prime ∧ p ≤ z₀) :
    (localCorrectionPairs L T n W₂ Δ₀ primes).length = n / W₂ ∧
    ∀ j, 1 ≤ j → j ≤ n / W₂ →
      let p := (localCorrectionPairs L T n W₂ Δ₀ primes).getD (j - 1) (0, 0)
      (p.1 : ℤ) - (p.2 : ℤ) = localCorrForJ L T n W₂ z₀ Δ₀ j := by
  have hpr : ∀ p ∈ primes, p.Prime := fun p hp => (hpr_iff p).mp hp |>.1
  set raw := genCongRecs (n / W₂) (2 * Δ₀ + 1) W₂ Δ₀ primes
  set recs := sortedCongRecs n W₂ Δ₀ primes
  have hperm : recs.Perm raw := mergeSortNatPair_perm raw
  have hpw : recs.Pairwise (fun a b => a.1 ≤ b.1) := mergeSortNatPair_sorted raw
  have hnd : recs.Nodup := hperm.nodup_iff.mpr (genCongRecs_nodup (by omega) hnodup hpr)
  have hmem : ∀ r, r ∈ recs ↔
      r.2.Prime ∧ r.2 ≤ z₀ ∧
      ∃ j' u', 1 ≤ j' ∧ j' ≤ n / W₂ ∧ u' < 2 * Δ₀ + 1 ∧
        r.1 = (j' - 1) * (2 * Δ₀ + 1) + u' ∧
        (1 - 1) * (2 * Δ₀ + 1) ≤ r.1 ∧
        (j' * W₂ + u') % r.2 = (Δ₀ + 1) % r.2 := by
    intro r
    rw [hperm.mem_iff, mem_genCongRecs_iff hpr, hpr_iff]
    simp only [Nat.sub_self, zero_mul, Nat.zero_le, true_and, and_assoc]
  have hspec := scanAllJAux_spec (L := L) (T := T) (n := n) (W₂ := W₂) (z₀ := z₀) (Δ₀ := Δ₀)
    h2Δ (n / W₂) 1 le_rfl (by simp) recs [] rfl (fun _ hi => by omega) hpw hnd
    (fun _ _ => by simp) hmem
  refine ⟨hspec.1, fun j hj1 hjJ => ?_⟩
  have h := hspec.2 (j - 1) (by omega)
  have hj_eq : j - 1 + 1 = j := by omega
  rw [hj_eq] at h
  exact h

end PrimeFinTM2.TM2.PrimeCounting

