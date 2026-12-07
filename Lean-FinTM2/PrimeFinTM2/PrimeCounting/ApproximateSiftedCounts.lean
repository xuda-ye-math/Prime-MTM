import PrimeFinTM2.PrimeCounting.IntegerLogApproximant
import PrimeFinTM2.PrimeCounting.PolynomialHByBinarySearch
import PrimeFinTM2.PrimeCounting.BertrandPrimeSearch
import PrimeFinTM2.PrimeCounting.NewtonInversionAndExponentialModQ
import PrimeFinTM2.PrimeCounting.LogProductAndSignedCRT
import PrimeMTM.LegendreSieve

/-!
# Approximate Sifted Counts via Log-Approximant, Newton Exp & Signed CRT

Combines the verified files `IntegerLogApproximant`, `PolynomialHByBinarySearch`,
`BertrandPrimeSearch`, `PolynomialMultiplicationModQ`, `PolynomialLinearOperationsModQ`,
`NewtonInversionAndExponentialModQ` and `LogProductAndSignedCRT` to provide:
1. `approxSiftedCountExact L T n S v : ℤ`: exact signed count of pairs `(k, A)` (`1 ≤ k ≤ n`,
   `A ⊆ S`) with `logApprox L T k + ∑ p ∈ A, logApprox L T p ≤ v`, weighted by `(-1)^|A|`.
2. `approxSiftedCountExact_eq_poly_prefix_sum`, `approxSiftedCountExact_abs_le`, and
   `approxSiftedCountExact_eq_divisors` (bridging to `PrimeMTM.primorial` and `moebius`).
3. `approxSiftedCountsList L T n primes : List ℤ` and `approxSiftedCountsList_spec`:
   computes `H * G mod (Z^{D+1}, q_i)` for the two Bertrand primes `q₁, q₂`, takes prefix sums
   mod `q_i`, and recovers the exact signed integers `approxSiftedCountExact L T n primes.toFinset v`
   via `crtSigned`.
4. `tmApproxSiftedCounts (M : MulSpec)` on `FinTM2` with explicit flat time & space bounds
   `tmApproxSiftedCounts_cost`.
-/

open Finset BigOperators Polynomial ArithmeticFunction
open Turing Computability StateTransition PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.PrimeCounting

section ApproxSiftedMath

/-! ### 1. Pure Math: `clog2Succ`, Exact Approximate Sifted Count, and Divisor Bounds -/

/-- Exact `Nat.clog 2 (D + 1)` computed via `Nat.log 2 D`. -/
def clog2Succ (D : ℕ) : ℕ :=
  if D = 0 then 0 else Nat.log 2 D + 1

lemma clog2Succ_eq (D : ℕ) : clog2Succ D = Nat.clog 2 (D + 1) := by
  unfold clog2Succ
  by_cases hD : D = 0
  · subst hD; simp
  · simp only [hD, ↓reduceIte]
    symm
    refine le_antisymm ?_ ?_
    · rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
      exact Nat.lt_pow_succ_log_self (by omega) D
    · by_contra hlt
      push Not at hlt
      have hle : Nat.clog 2 (D + 1) ≤ Nat.log 2 D := by omega
      have hpow1 : D + 1 ≤ 2 ^ Nat.clog 2 (D + 1) := Nat.le_pow_clog (by omega) (D + 1)
      have hpow2 : 2 ^ Nat.clog 2 (D + 1) ≤ 2 ^ Nat.log 2 D := Nat.pow_le_pow_right (by omega) hle
      have hpow3 : 2 ^ Nat.log 2 D ≤ D := Nat.pow_log_le_self 2 hD
      omega

lemma le_two_pow_clog2Succ (D : ℕ) : D + 1 ≤ 2 ^ clog2Succ D := by
  rw [clog2Succ_eq]
  exact Nat.le_pow_clog (by omega) (D + 1)

lemma two_pow_clog2Succ_le (D : ℕ) : 2 ^ clog2Succ D ≤ 2 * (D + 1) := by
  unfold clog2Succ
  by_cases hD : D = 0
  · subst hD; simp
  · simp only [hD, ↓reduceIte, pow_succ]
    have hpow : 2 ^ Nat.log 2 D ≤ D := Nat.pow_log_le_self 2 hD
    omega

lemma clog2Succ_le_natEnc_length (D : ℕ) : clog2Succ D ≤ (natEnc D).length := by
  unfold clog2Succ
  by_cases hD : D = 0
  · subst hD; simp [natEnc_length_zero]
  · simp only [hD, ↓reduceIte]
    have hlog := natLog2_eq_natEnc_length_sub_one D
    have hpos : 1 ≤ (natEnc D).length := natEnc_length_pos_iff.mpr hD
    omega

/-- Exact approximate sifted count `C̃(v)` (Eq. (5.8) of `Paper/main.tex`):
sum of `(-1)^|A|` over all `k ∈ [1, n]` and subsets `A ⊆ S` with
`logApprox L T k + ∑_{p ∈ A} logApprox L T p ≤ v`. -/
def approxSiftedCountExact (L T n : ℕ) (S : Finset ℕ) (v : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ A ∈ S.powerset,
    if logApprox L T k + ∑ p ∈ A, logApprox L T p ≤ v then (-1 : ℤ) ^ A.card else 0

/-- Expansion of `∏ p ∈ S, (1 - X^(f p))` over `S.powerset` in `ℤ[X]`. -/
lemma prod_one_sub_X_pow_eq_powerset (S : Finset ℕ) (f : ℕ → ℕ) :
    ∏ p ∈ S, (1 - (X : Polynomial ℤ) ^ f p) =
      ∑ A ∈ S.powerset, C ((-1 : ℤ) ^ A.card) * (X : Polynomial ℤ) ^ (∑ p ∈ A, f p) := by
  have hrew : ∀ p ∈ S, (1 : Polynomial ℤ) - X ^ f p = 1 + (C (-1 : ℤ) * X ^ f p) := by
    intro p _; simp [sub_eq_add_neg]
  rw [Finset.prod_congr rfl hrew, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, map_pow]

/-- Polynomial prefix-sum identity for `approxSiftedCountExact`. -/
theorem approxSiftedCountExact_eq_poly_prefix_sum (L T n : ℕ) (S : Finset ℕ) (v : ℕ) :
    approxSiftedCountExact L T n S v =
      ∑ j ∈ Finset.range (v + 1),
        ((∑ k ∈ Finset.Icc 1 n, (X : Polynomial ℤ) ^ logApprox L T k) *
         (∏ p ∈ S, (1 - (X : Polynomial ℤ) ^ logApprox L T p))).coeff j := by
  unfold approxSiftedCountExact
  rw [prod_one_sub_X_pow_eq_powerset]
  have hprod :
      (∑ k ∈ Finset.Icc 1 n, (X : Polynomial ℤ) ^ logApprox L T k) *
        (∑ A ∈ S.powerset, C ((-1 : ℤ) ^ A.card) * (X : Polynomial ℤ) ^ (∑ p ∈ A, logApprox L T p)) =
      ∑ k ∈ Finset.Icc 1 n, ∑ A ∈ S.powerset,
        C ((-1 : ℤ) ^ A.card) * (X : Polynomial ℤ) ^ (logApprox L T k + ∑ p ∈ A, logApprox L T p) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [pow_add]; ring
  rw [hprod]
  simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hle : logApprox L T k + ∑ p ∈ A, logApprox L T p ≤ v
  · simp only [hle, ↓reduceIte]
    rw [Finset.sum_eq_single (logApprox L T k + ∑ p ∈ A, logApprox L T p)]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hle, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hjv : j < v + 1 := Finset.mem_range.mp hj
    have hne : j ≠ logApprox L T k + ∑ p ∈ A, logApprox L T p := by omega
    simp [hne]

/-- Every pair `(k, A)` contributing to `C̃(v)` for `v ≤ logApprox L T n` has `|A| ≤ L` and
`k * ∏_{p ∈ A} p ≤ 2 * n` whenever `2 * L + 4 ≤ T`. -/
lemma approxSiftedCountExact_prod_le_two_n {L T n : ℕ}
    (hn : 1 ≤ n) (hL : (natEnc n).length + 1 ≤ L) (hTlo : 2 * L + 4 ≤ T) (hTn : T ≤ n)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≤ n)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 n) {A : Finset ℕ} (hA : A ∈ S.powerset)
    (hle : logApprox L T k + ∑ p ∈ A, logApprox L T p ≤ logApprox L T n) :
    A.card ≤ L ∧ k * (∏ p ∈ A, p) ≤ 2 * n := by
  have hT1 : 1 ≤ T := by omega
  have hAS : A ⊆ S := Finset.mem_powerset.mp hA
  have hAcard : A.card ≤ L := by
    have hsum_ge : A.card * T ≤ ∑ p ∈ A, logApprox L T p := by
      calc A.card * T = ∑ _p ∈ A, T := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ p ∈ A, logApprox L T p := Finset.sum_le_sum fun p hp =>
            logApprox_ge_T_of_ge_two L T p (hS p (hAS hp)).1.two_le
    have hfn_le : logApprox L T n ≤ T * (Nat.log 2 n + 1) := logApprox_le_T_mul_log2_succ L T n
    have hlog_le : Nat.log 2 n + 1 ≤ L := by
      rw [natLog2_eq_natEnc_length_sub_one n]
      have hpos : 1 ≤ (natEnc n).length := natEnc_length_pos_iff.mpr (by omega)
      omega
    have hmul : A.card * T ≤ L * T := by
      calc A.card * T ≤ ∑ p ∈ A, logApprox L T p := hsum_ge
        _ ≤ logApprox L T n := by omega
        _ ≤ T * (Nat.log 2 n + 1) := hfn_le
        _ ≤ T * L := Nat.mul_le_mul_left T hlog_le
        _ = L * T := mul_comm T L
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  refine ⟨hAcard, ?_⟩
  set d := ∏ p ∈ A, p
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hS p (hAS hp)).1.pos
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hl2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfk := (abs_le.mp (logApprox_spec L T n k hk1 (by omega) hL hT1 hTn)).1
  have hfn := (abs_le.mp (logApprox_spec L T n n hn (by omega) hL hT1 hTn)).2
  have hfp : ∀ p ∈ A, (T : ℝ) * (Real.log (p : ℝ) / Real.log 2) - 2 ≤ (logApprox L T p : ℝ) := by
    intro p hp
    have hpS := hS p (hAS hp)
    have hspec := (abs_le.mp (logApprox_spec L T n p hpS.1.one_le (by omega) hL hT1 hTn)).1
    linarith
  have hlog_kd : Real.log ((k * d : ℕ) : ℝ) = Real.log (k : ℝ) + ∑ p ∈ A, Real.log (p : ℝ) := by
    push_cast
    rw [Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
    congr 1
    dsimp only [d]
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (hS p (hAS hp)).1.ne_zero
  have hsum_real :
      (T : ℝ) * (Real.log ((k * d : ℕ) : ℝ) / Real.log 2) ≤
        ((logApprox L T k + ∑ p ∈ A, logApprox L T p : ℕ) : ℝ) + 2 * ((A.card : ℝ) + 1) := by
    rw [hlog_kd, add_div, mul_add, Finset.sum_div, Finset.mul_sum]
    push_cast
    have hsum_p : ∑ p ∈ A, (T : ℝ) * (Real.log (p : ℝ) / Real.log 2) ≤
        (∑ p ∈ A, (logApprox L T p : ℝ)) + 2 * (A.card : ℝ) := by
      have h1 : ∑ p ∈ A, ((T : ℝ) * (Real.log (p : ℝ) / Real.log 2) - 2) ≤
          ∑ p ∈ A, (logApprox L T p : ℝ) := Finset.sum_le_sum hfp
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      linarith
    linarith
  have hleR : ((logApprox L T k + ∑ p ∈ A, logApprox L T p : ℕ) : ℝ) ≤ (logApprox L T n : ℝ) := by
    exact_mod_cast hle
  have hAcardR : (A.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hAcard
  have hTloR : 2 * (L : ℝ) + 4 ≤ (T : ℝ) := by exact_mod_cast hTlo
  have hlog_bound : Real.log ((k * d : ℕ) : ℝ) ≤ Real.log ((2 * n : ℕ) : ℝ) := by
    have h1 : (T : ℝ) * (Real.log ((k * d : ℕ) : ℝ) / Real.log 2) ≤
        (T : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 1) := by
      linarith
    have h2 : Real.log ((k * d : ℕ) : ℝ) / Real.log 2 ≤ Real.log (n : ℝ) / Real.log 2 + 1 :=
      le_of_mul_le_mul_left h1 hT_pos
    have h3 : Real.log ((k * d : ℕ) : ℝ) ≤ Real.log (n : ℝ) + Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hl2_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hl2_pos), add_mul, div_mul_cancel₀ _ (ne_of_gt hl2_pos), one_mul] at hmul
      exact hmul
    have h4 : Real.log ((2 * n : ℕ) : ℝ) = Real.log (n : ℝ) + Real.log 2 := by
      push_cast
      rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega)), add_comm]
    linarith
  have hkd_real : ((k * d : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    have hpos1 : (0 : ℝ) < ((k * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hd_pos)
    have hpos2 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (Real.log_le_log_iff hpos1 hpos2).mp hlog_bound
  exact_mod_cast hkd_real

/-- Recovering a finset of primes `A` from its product `∏ p ∈ A, p`. -/
lemma primeFactors_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    (∏ p ∈ A, p).primeFactors = A := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_p : a.Prime := hA a (Finset.mem_cons_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hA p (Finset.mem_cons_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 := (Finset.prod_pos fun p hp => (hs_p p hp).pos).ne'
    rw [Finset.prod_cons, Nat.primeFactors_mul ha_p.ne_zero hprod_ne,
      ha_p.primeFactors, ih hs_p, Finset.cons_eq_insert]
    ext p; simp

/-- Divisor-sum absolute-value bound on `approxSiftedCountExact`:
`|C̃(v)| ≤ ∑_{m=1}^{2n} τ(m)` for all `v ≤ logApprox L T n`. -/
theorem approxSiftedCountExact_abs_le {L T n : ℕ}
    (hn : 1 ≤ n) (hL : (natEnc n).length + 1 ≤ L) (hTlo : 2 * L + 4 ≤ T) (hTn : T ≤ n)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≤ n)
    {v : ℕ} (hv : v ≤ logApprox L T n) :
    |approxSiftedCountExact L T n S v| ≤
      ((∑ m ∈ Finset.Icc 1 (2 * n), m.divisors.card : ℕ) : ℤ) := by
  unfold approxSiftedCountExact
  have habs :
      |∑ k ∈ Finset.Icc 1 n, ∑ A ∈ S.powerset,
          if logApprox L T k + ∑ p ∈ A, logApprox L T p ≤ v then (-1 : ℤ) ^ A.card else 0| ≤
      ∑ k ∈ Finset.Icc 1 n, ∑ A ∈ S.powerset,
        if logApprox L T k + ∑ p ∈ A, logApprox L T p ≤ v then (1 : ℤ) else 0 := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 n,
              |∑ A ∈ S.powerset,
                if logApprox L T k + ∑ p ∈ A, logApprox L T p ≤ v then (-1 : ℤ) ^ A.card else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, ∑ A ∈ S.powerset,
            |if logApprox L T k + ∑ p ∈ A, logApprox L T p ≤ v then (-1 : ℤ) ^ A.card else 0| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Icc 1 n, ∑ A ∈ S.powerset,
            if logApprox L T k + ∑ p ∈ A, logApprox L T p ≤ v then (1 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun A _ => ?_
            split_ifs <;> simp
  refine le_trans habs ?_
  set P := (Finset.Icc 1 n ×ˢ S.powerset).filter
    (fun kA => logApprox L T kA.1 + ∑ p ∈ kA.2, logApprox L T p ≤ v)
  have hsum_card :
      (∑ k ∈ Finset.Icc 1 n, ∑ A ∈ S.powerset,
          if logApprox L T k + ∑ p ∈ A, logApprox L T p ≤ v then (1 : ℤ) else 0) = (P.card : ℤ) := by
    rw [← Finset.sum_product', Finset.sum_boole]
  rw [hsum_card]
  exact_mod_cast (show P.card ≤ ∑ m ∈ Finset.Icc 1 (2 * n), m.divisors.card by
    set Q := (Finset.Icc 1 (2 * n)).sigma Nat.divisors
    have hQcard : Q.card = ∑ m ∈ Finset.Icc 1 (2 * n), m.divisors.card := Finset.card_sigma _ _
    rw [← hQcard]
    refine Finset.card_le_card_of_injOn (fun kA => ⟨kA.1 * ∏ p ∈ kA.2, p, ∏ p ∈ kA.2, p⟩) ?_ ?_
    · intro kA hkA
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hkA
      rcases hkA with ⟨⟨hk, hA⟩, hle⟩
      have hkd := (approxSiftedCountExact_prod_le_two_n hn hL hTlo hTn hS hk hA (le_trans hle hv)).2
      have hAS : kA.2 ⊆ S := Finset.mem_powerset.mp hA
      have hd_pos : 0 < ∏ p ∈ kA.2, p := Finset.prod_pos fun p hp => (hS p (hAS hp)).1.pos
      have hk1 : 1 ≤ kA.1 := (Finset.mem_Icc.mp hk).1
      have hkd_pos : 1 ≤ kA.1 * ∏ p ∈ kA.2, p := Nat.mul_pos (by omega) hd_pos
      simp only [Q, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hkd_pos, hkd⟩, dvd_mul_left _ _, by omega⟩
    · intro x hx y hy heq
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hy
      have hA1 : x.2 ⊆ S := Finset.mem_powerset.mp hx.1.2
      have hA2 : y.2 ⊆ S := Finset.mem_powerset.mp hy.1.2
      have hprod_eq : (∏ p ∈ x.2, p) = ∏ p ∈ y.2, p := by
        simpa using congr_arg Sigma.snd heq
      have hmul_eq : x.1 * ∏ p ∈ x.2, p = y.1 * ∏ p ∈ y.2, p := by
        simpa using congr_arg Sigma.fst heq
      have hset_eq : x.2 = y.2 := by
        rw [← primeFactors_prod_primes (fun p hp => (hS p (hA1 hp)).1),
          ← primeFactors_prod_primes (fun p hp => (hS p (hA2 hp)).1), hprod_eq]
      have hd_pos : 0 < ∏ p ∈ x.2, p := Finset.prod_pos fun p hp => (hS p (hA1 hp)).1.pos
      rw [hprod_eq] at hmul_eq
      have hk_eq : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (hprod_eq ▸ hd_pos) hmul_eq
      exact Prod.ext hk_eq hset_eq)

private lemma squarefree_primorial (z₀ : ℕ) : Squarefree (PrimeMTM.primorial z₀) := by
  set S := (Finset.Icc 1 z₀).filter Nat.Prime
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  unfold PrimeMTM.primorial
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hsq : p * p ∣ ∏ q ∈ S, q := hdvd
  have hmem : p ∈ S := by
    have h1 : p ∣ ∏ q ∈ S, q := dvd_trans (dvd_mul_right p p) hsq
    rw [hp.prime.dvd_finsetProd_iff] at h1
    rcases h1 with ⟨q, hq, hpq⟩
    have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS_prime q hq)).mp hpq
    rwa [hEq]
  rw [← Finset.mul_prod_erase S (fun x => x) hmem] at hsq
  have h1 : p ∣ ∏ q ∈ S.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
  rw [hp.prime.dvd_finsetProd_iff] at h1
  rcases h1 with ⟨q, hq, hpq⟩
  have hne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
  exact hne ((Nat.prime_dvd_prime_iff_eq hp (hS_prime q hqS)).mp hpq).symm

private lemma cardFactors_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    ArithmeticFunction.cardFactors (∏ p ∈ A, p) = A.card := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_p : a.Prime := hA a (Finset.mem_cons_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hA p (Finset.mem_cons_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 := (Finset.prod_pos fun p hp => (hs_p p hp).pos).ne'
    rw [Finset.prod_cons, Finset.card_cons, ArithmeticFunction.cardFactors_mul ha_p.ne_zero hprod_ne,
      ArithmeticFunction.cardFactors_apply_prime ha_p, ih hs_p, add_comm]

/-- Primorial divisor bijection: expresses `approxSiftedCountExact` over `(primorial z₀).divisors`
weighted by `moebius d`, matching `PrimeMTM.legendreSum`. -/
theorem approxSiftedCountExact_eq_divisors (L T n z₀ v : ℕ) :
    approxSiftedCountExact L T n ((Finset.Icc 1 z₀).filter Nat.Prime) v =
      ∑ d ∈ (PrimeMTM.primorial z₀).divisors, ∑ k ∈ Finset.Icc 1 n,
        if logApprox L T k + ∑ p ∈ d.primeFactors, logApprox L T p ≤ v
        then (moebius d : ℤ) else 0 := by
  set S := (Finset.Icc 1 z₀).filter Nat.Prime
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  unfold approxSiftedCountExact
  rw [Finset.sum_comm]
  refine Finset.sum_bij (fun A _ => ∏ p ∈ A, p) ?_ ?_ ?_ ?_
  · intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    rw [Nat.mem_divisors]
    refine ⟨?_, (PrimeMTM.primorial_pos z₀).ne'⟩
    exact Finset.prod_dvd_prod_of_subset A S id hAS
  · intro A₁ hA₁ A₂ hA₂ heq
    have h1 := primeFactors_prod_primes (fun p hp => hS_prime p (Finset.mem_powerset.mp hA₁ hp))
    have h2 := primeFactors_prod_primes (fun p hp => hS_prime p (Finset.mem_powerset.mp hA₂ hp))
    rw [← h1, ← h2, heq]
  · intro d hd
    have hdiv : d ∣ PrimeMTM.primorial z₀ := Nat.dvd_of_mem_divisors hd
    have hsq_d : Squarefree d := (squarefree_primorial z₀).squarefree_of_dvd hdiv
    refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq_d⟩
    rw [Finset.mem_powerset]
    intro p hp
    have hp_p : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ PrimeMTM.primorial z₀ := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdiv
    have hp_le : p ≤ z₀ := (PrimeMTM.prime_dvd_primorial_iff hp_p).mp hp_dvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_p.one_le, hp_le⟩, hp_p⟩
  · intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS_prime p (hAS hp)
    have hpf : (∏ p ∈ A, p).primeFactors = A := primeFactors_prod_primes hAp
    have hsq : Squarefree (∏ p ∈ A, p) :=
      (squarefree_primorial z₀).squarefree_of_dvd (Finset.prod_dvd_prod_of_subset A S id hAS)
    have hmob : (moebius (∏ p ∈ A, p) : ℤ) = (-1 : ℤ) ^ A.card := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, cardFactors_prod_primes hAp]
    rw [hpf, hmob]

/-! ### 2. Single-Modulus & Signed-CRT Approximate Sifted Counts Lists -/

/-- Single-modulus approximate sifted count list `C̃(0), ..., C̃(D) mod q`. -/
def approxSiftedModQ (L T D k : ℕ) (H primes : List ℕ) (q : ℕ) : List ℕ :=
  let logG := logProdModQ L T D q primes
  let G := newtonExpList q logG k
  let Gtrunc := polyPadTrunc (D + 1) G
  let Hmod := H.map (· % q)
  let HG := polyMulModQ q (D + 1) Hmod Gtrunc
  polyPrefixSumsModQ q HG

lemma approxSiftedModQ_length (L T D k : ℕ) (H primes : List ℕ) (q : ℕ) :
    (approxSiftedModQ L T D k H primes q).length = D + 1 := by
  simp [approxSiftedModQ, polyPrefixSumsModQ_length, polyMulModQ_length]

lemma approxSiftedModQ_mem_lt {L T D k : ℕ} {H primes : List ℕ} {q c : ℕ} (hq : 1 ≤ q)
    (hc : c ∈ approxSiftedModQ L T D k H primes q) : c < q :=
  polyPrefixSumsModQ_mem_lt hq hc

/-- Exact mod-`q` specification of `approxSiftedModQ`. -/
theorem approxSiftedModQ_getD_eq {L T n q : ℕ} [Fact q.Prime]
    {primes : List ℕ} (hnodup : primes.Nodup) (hpos : ∀ p ∈ primes, 1 ≤ logApprox L T p)
    (hkq : 2 ^ clog2Succ (logApprox L T n) ≤ q)
    {v : ℕ} (hv : v ≤ logApprox L T n) :
    ((approxSiftedModQ L T (logApprox L T n) (clog2Succ (logApprox L T n)) (buildH L T n) primes q).getD v 0 : ZMod q) =
      (approxSiftedCountExact L T n primes.toFinset v : ZMod q) := by
  set D := logApprox L T n
  set k := clog2Succ D
  have hqp : q.Prime := Fact.out
  have hq : 1 ≤ q := hqp.one_lt.le
  have hDk : D + 1 ≤ 2 ^ k := le_two_pow_clog2Succ D
  have hDq : D < q := by omega
  set logG := logProdModQ L T D q primes
  set G := newtonExpList q logG k
  set Gtrunc := polyPadTrunc (D + 1) G
  set Hmod := (buildH L T n).map (· % q)
  set HG := polyMulModQ q (D + 1) Hmod Gtrunc
  have hHlen : Hmod.length ≤ D + 1 := by simp [Hmod, buildH_length, D]
  have hHlt : ∀ c ∈ Hmod, c < q := by
    intro c hc; rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; exact Nat.mod_lt x (by omega)
  have hGlen : Gtrunc.length ≤ D + 1 := by simp [Gtrunc, polyPadTrunc_length]
  have hGlt : ∀ c ∈ Gtrunc, c < q := fun _ hc =>
    polyPadTrunc_mem_lt hq (fun _ hc' => newtonExpList_mem_lt hq logG k hc') hc
  have hHG_len : HG.length = D + 1 := polyMulModQ_length ..
  -- Bridge `listToPoly q Hmod` to `∑ k ∈ Icc 1 n, X^{f k}`
  have hHpoly : listToPoly q Hmod = ∑ m ∈ Finset.Icc 1 n, (X : Polynomial (ZMod q)) ^ logApprox L T m := by
    rw [listToPoly_mod_eq]
    ext i
    rw [coeff_listToPoly, buildH_getD, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_boole]
    congr 2; ext m; simp [eq_comm]
  -- Bridge `listToPoly q Gtrunc` to `truncPoly (D + 1) (∏ p ∈ primes.toFinset, (1 - X^{f p}))`
  have hGpoly : listToPoly q Gtrunc =
      truncPoly (D + 1) (∏ p ∈ primes.toFinset, (1 - (X : Polynomial (ZMod q)) ^ logApprox L T p)) := by
    rw [listToPoly_polyPadTrunc, listToPoly_newtonExpList logG hkq,
      listToPoly_logProdModQ hDq hnodup hpos]
    ext i
    rw [coeff_truncPoly, coeff_truncPoly]
    by_cases hi : i < D + 1
    · simp only [hi, ↓reduceIte]
      have hpos' : ∀ p ∈ primes.toFinset, 1 ≤ logApprox L T p := fun p hp =>
        hpos p (List.mem_toFinset.mp hp)
      exact newtonExp_truncPoly_logProd_eq_prod primes.toFinset (logApprox L T) hpos' hDk hkq i (by omega)
    · simp only [hi, ↓reduceIte]
  -- Combine via `listToPoly_polyMulModQ`
  have hHGpoly : listToPoly q HG =
      truncPoly (D + 1)
        ((∑ m ∈ Finset.Icc 1 n, (X : Polynomial (ZMod q)) ^ logApprox L T m) *
         (∏ p ∈ primes.toFinset, (1 - (X : Polynomial (ZMod q)) ^ logApprox L T p))) := by
    rw [listToPoly_polyMulModQ hq hHlt hGlt hHlen hGlen, hHpoly, hGpoly, truncPoly_mul_right]
  -- Relate to `ℤ[X]` via `Polynomial.map (Int.castRingHom (ZMod q))`
  have hmap_eq :
      Polynomial.map (Int.castRingHom (ZMod q))
        ((∑ m ∈ Finset.Icc 1 n, (X : Polynomial ℤ) ^ logApprox L T m) *
         (∏ p ∈ primes.toFinset, (1 - (X : Polynomial ℤ) ^ logApprox L T p))) =
      (∑ m ∈ Finset.Icc 1 n, (X : Polynomial (ZMod q)) ^ logApprox L T m) *
        (∏ p ∈ primes.toFinset, (1 - (X : Polynomial (ZMod q)) ^ logApprox L T p)) := by
    rw [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_prod]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => by simp
    · refine Finset.prod_congr rfl fun p _ => by simp
  -- Prefix sum modulo `q`
  dsimp only [approxSiftedModQ]
  change ((polyPrefixSumsModQ q HG).getD v 0 : ZMod q) = _
  rw [polyPrefixSumsModQ_getD q HG (by rw [hHG_len]; omega), ZMod.natCast_mod, Nat.cast_sum]
  rw [approxSiftedCountExact_eq_poly_prefix_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjD : j < D + 1 := by have := Finset.mem_range.mp hj; omega
  have h1 : ((HG.getD j 0 : ℕ) : ZMod q) = (listToPoly q HG).coeff j := (coeff_listToPoly q HG j).symm
  rw [h1, hHGpoly, coeff_truncPoly, ← hmap_eq, Polynomial.coeff_map]
  simp only [hjD, ↓reduceIte]
  rfl

/-- Exact signed-CRT list of approximate sifted counts `[C̃(0), ..., C̃(D)] : List ℤ`. -/
def approxSiftedCountsList (L T n : ℕ) (primes : List ℕ) : List ℤ :=
  let D := logApprox L T n
  let k := clog2Succ D
  let H := buildH L T n
  let qs := findCountingPrimes n D L
  let C₁ := approxSiftedModQ L T D k H primes qs.1
  let C₂ := approxSiftedModQ L T D k H primes qs.2
  (C₁.zip C₂).map (fun r => crtSigned qs.1 qs.2 r.1 r.2)

lemma approxSiftedCountsList_length (L T n : ℕ) (primes : List ℕ) :
    (approxSiftedCountsList L T n primes).length = logApprox L T n + 1 := by
  simp [approxSiftedCountsList, approxSiftedModQ_length]

/-- **Main Correctness Theorem (`approxSiftedCountsList_spec`)**:
Under `1 ≤ n`, `(natEnc n).length + 1 ≤ L`, `2 * L + 4 ≤ T ≤ n`, and `primes` a duplicate-free
list of primes `≤ n`, `approxSiftedCountsList L T n primes` has length `logApprox L T n + 1` and
every entry `v ≤ logApprox L T n` equals `approxSiftedCountExact L T n primes.toFinset v`! -/
theorem approxSiftedCountsList_spec {L T n : ℕ}
    (hn : 1 ≤ n) (hL : (natEnc n).length + 1 ≤ L) (hTlo : 2 * L + 4 ≤ T) (hTn : T ≤ n)
    {primes : List ℕ} (hnodup : primes.Nodup) (hpr : ∀ p ∈ primes, p.Prime ∧ p ≤ n) :
    (approxSiftedCountsList L T n primes).length = logApprox L T n + 1 ∧
    ∀ v ≤ logApprox L T n,
      (approxSiftedCountsList L T n primes).getD v 0 =
        approxSiftedCountExact L T n primes.toFinset v := by
  refine ⟨approxSiftedCountsList_length L T n primes, fun v hv => ?_⟩
  set D := logApprox L T n
  set k := clog2Succ D
  set qs := findCountingPrimes n D L
  have hspec := findCountingPrimes_spec (D := D) hn hL
  dsimp only at hspec
  rcases hspec with ⟨hq1p, hq2p, hM0_lt_q1, _, h2M0_lt_q2, _, hpow_q1, hq1_lt_q2, _, hdiv_lt⟩
  have hM0_ge2 : 2 ≤ countingPrimeBase n D L :=
    le_trans (by omega : 2 ≤ 2 * (D + 1)) (le_max_left _ _)
  have hq1_gt2 : 2 < qs.1 := by dsimp only [qs]; omega
  have hq2_gt2 : 2 < qs.2 := by dsimp only [qs]; omega
  have hq_ne : qs.1 ≠ qs.2 := by dsimp only [qs]; omega
  have : Fact qs.1.Prime := ⟨hq1p⟩
  have : Fact qs.2.Prime := ⟨hq2p⟩
  have hpow_q1' : 2 ^ k ≤ qs.1 := by dsimp only [k]; rw [clog2Succ_eq]; exact hpow_q1
  have hpow_q2' : 2 ^ k ≤ qs.2 := le_trans hpow_q1' (le_of_lt hq1_lt_q2)
  have hpos_f : ∀ p ∈ primes, 1 ≤ logApprox L T p := fun p hp =>
    le_trans (by omega : 1 ≤ T) (logApprox_ge_T_of_ge_two L T p (hpr p hp).1.two_le)
  have hS : ∀ p ∈ primes.toFinset, p.Prime ∧ p ≤ n := fun p hp => hpr p (List.mem_toFinset.mp hp)
  have hr1 := approxSiftedModQ_getD_eq (q := qs.1) hnodup hpos_f hpow_q1' hv
  have hr2 := approxSiftedModQ_getD_eq (q := qs.2) hnodup hpos_f hpow_q2' hv
  have habs := approxSiftedCountExact_abs_le hn hL hTlo hTn hS hv
  have hz_lt : 2 * |approxSiftedCountExact L T n primes.toFinset v| < (qs.1 : ℤ) * (qs.2 : ℤ) := by
    have hdivZ : 2 * ((∑ m ∈ Finset.Icc 1 (2 * n), m.divisors.card : ℕ) : ℤ) < (qs.1 : ℤ) * (qs.2 : ℤ) := by
      exact_mod_cast hdiv_lt
    linarith
  set C₁ := approxSiftedModQ L T D k (buildH L T n) primes qs.1
  set C₂ := approxSiftedModQ L T D k (buildH L T n) primes qs.2
  have hlen1 : C₁.length = D + 1 := approxSiftedModQ_length ..
  have hlen2 : C₂.length = D + 1 := approxSiftedModQ_length ..
  have hv_lt : v < ((C₁.zip C₂).map (fun r => crtSigned qs.1 qs.2 r.1 r.2)).length := by
    simp [hlen1, hlen2]; omega
  dsimp only [approxSiftedCountsList]
  change ((C₁.zip C₂).map (fun r => crtSigned qs.1 qs.2 r.1 r.2)).getD v 0 = _
  rw [List.getD_eq_getElem _ _ hv_lt, List.getElem_map, List.getElem_zip]
  have hget1 : C₁[v]'(by rw [hlen1]; omega) = C₁.getD v 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen1]; omega)]
  have hget2 : C₂[v]'(by rw [hlen2]; omega) = C₂.getD v 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen2]; omega)]
  rw [hget1, hget2]
  exact crtSigned_spec hq1p hq2p hq1_gt2 hq2_gt2 hq_ne hz_lt hr1 hr2

end ApproxSiftedMath

/-! ### 3. FinTM2 Compilation of `approxSiftedCountsList` (`tmApproxSiftedCounts`) -/

section ApproxSiftedTM2

/-! #### 3.1 `tmClog2Succ` (`D ↦ clog2Succ D`) -/

private noncomputable def tmClog2Succ : TM2Spec natEnc natEnc clog2Succ :=
  let mC0 := TM2Spec.const natEnc natEnc 0
  let mC1 := TM2Spec.const natEnc natEnc 1
  let mLog1 := TM2Spec.comp (TM2Spec.pair tmNatLog2 mC1) tmNatAdd
  let mRaw := TM2Spec.cond tmNatIsZeroLocal mC0 mLog1
  mRaw.weaken (fun D => by unfold clog2Succ; by_cases h : D = 0 <;> simp [h])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmClog2Succ_cost (D : ℕ) :
    let W := (natEnc D).length + 2
    tmClog2Succ.timeOf D ≤ 20000 * W ∧
    tmClog2Succ.spaceOf D ≤ 2000 * W := by
  set W := (natEnc D).length + 2
  have hW2 : 2 ≤ W := by dsimp only [W]; omega
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hLogL : (natEnc (Nat.log 2 D)).length ≤ W :=
    le_trans (natEnc_length_mono (Nat.log_le_self 2 D)) (by dsimp only [W]; omega)
  have hLog1L : (natEnc (Nat.log 2 D + 1)).length ≤ W :=
    le_trans (natEnc_length_succ_le _) (le_trans (Nat.add_le_add_right (natEnc_length_mono (Nat.log_le_self 2 D)) 1) (by dsimp only [W]; omega))
  have hOutL : (natEnc (if decide (D = 0) = true then 0 else Nat.log 2 D + 1)).length ≤ W := by
    split_ifs
    · rw [h0L]; omega
    · exact hLog1L
  have hIZ := tmNatIsZeroLocal_cost D
  have hLogT : tmNatLog2.timeOf D ≤ 400 * W := le_trans (tmNatLog2_timeOf_le D) (by dsimp only [W]; omega)
  have hLogS : tmNatLog2.spaceOf D ≤ 100 * W := le_trans (tmNatLog2_spaceOf_le D) (by dsimp only [W]; omega)
  dsimp only [tmClog2Succ, TM2Spec.weaken]
  constructor
  · have hC0T : (TM2Spec.const natEnc natEnc 0).timeOf D ≤ 20 * W := by simp only [tm2Spec_const_timeOf]; dsimp only [W]; omega
    have hC1T : (TM2Spec.const natEnc natEnc 1).timeOf D ≤ 20 * W := by simp only [tm2Spec_const_timeOf]; dsimp only [W]; omega
    have hPT := pair_t tmNatLog2 (TM2Spec.const natEnc natEnc 1) D hLogT hC1T (l := 4 * W) (by rw [h1L]; dsimp only [W] at hLogL ⊢; omega)
    have hL1T := comp_t _ tmNatAdd D hPT (tmNatAdd_timeOf_le (Nat.log 2 D, 1))
      (l := 6 * W) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; dsimp only [W] at hLogL hLog1L ⊢; omega)
    have hAll := cond_t tmNatIsZeroLocal _ _ D hIZ.1 (t1 := 4000 * W)
      (by split_ifs
          · exact le_trans hC0T (by omega)
          · exact le_trans hL1T (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega))
      (l := 4 * W) (by dsimp only [W, Prod.fst, Prod.snd, Function.comp_apply] at hOutL ⊢; omega)
    exact le_trans hAll (by dsimp only [W]; omega)
  · have hC0S : (TM2Spec.const natEnc natEnc 0).spaceOf D ≤ 20 * W := by simp only [tm2Spec_const_spaceOf, h0L]; dsimp only [W]; omega
    have hC1S : (TM2Spec.const natEnc natEnc 1).spaceOf D ≤ 20 * W := by simp only [tm2Spec_const_spaceOf, h1L]; dsimp only [W]; omega
    have hPS := pair_s_flat tmNatLog2 (TM2Spec.const natEnc natEnc 1) D hLogS hC1S (l := 4 * W) (s := 200 * W) (by rw [h1L]; dsimp only [W] at hLogL ⊢; omega) (by omega) (by omega)
    have hL1S := comp_s_flat _ tmNatAdd D hPS (tmNatAdd_spaceOf_le (Nat.log 2 D, 1))
      (l := 6 * W) (s := 400 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; dsimp only [W] at hLogL hLog1L ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    have hAll := cond_s_flat tmNatIsZeroLocal _ _ D hIZ.2 (sb := 400 * W)
      (by split_ifs
          · exact le_trans hC0S (by omega)
          · exact hL1S)
      (l := 4 * W) (s := 2000 * W) (by dsimp only [W, Prod.fst, Prod.snd, Function.comp_apply] at hOutL ⊢; omega) (by omega) (by omega)
    exact hAll

attribute [irreducible] tmClog2Succ

/-! #### 3.2 `tmApproxCrtList` (`((q₁, q₂), (C₁, C₂)) ↦ (C₁.zip C₂).map (crtSigned q₁ q₂)`) -/

private def crtListStepFn (p : (ℕ × ℕ) × (ℕ × ℕ)) : List ℤ × (ℕ × ℕ) :=
  ([crtSigned p.1.1 p.1.2 p.2.1 p.2.2], p.1)

private noncomputable def tmCrtListStep (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc nat2Enc) (pairBitEnc (listBitEnc intBitEnc) nat2Enc) crtListStepFn :=
  let mEmit := TM2Spec.comp (tmCrtSigned M) (tmSingleton intBitEnc)
  let mRaw := TM2Spec.pair mEmit (TM2Spec.fst nat2Enc nat2Enc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCrtListStep_cost (M : MulSpec) (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    (tmCrtListStep M).timeOf p ≤ 10 ^ 22 * (W * mulTimeBound M (4 * W) + W ^ 3) ∧
    (tmCrtListStep M).spaceOf p ≤ 150 * mulSpace M (4 * W) + 3 * 10 ^ 7 * W := by
  rcases p with ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩
  dsimp only
  set W := (natEnc q₁).length + (natEnc q₂).length + (natEnc r₁).length + (natEnc r₂).length + 4
  have hW4 : 4 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ mulTimeBound M (4 * W) := Nat.zero_le _
  have hQL : (nat2Enc (q₁, q₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hRL : (nat2Enc (r₁, r₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hInL : (pairBitEnc nat2Enc nat2Enc ((q₁, q₂), (r₁, r₂))).length ≤ 10 * W := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hValL : (intBitEnc (crtSigned q₁ q₂ r₁ r₂)).length ≤ 2 * W := by
    rw [intBitEnc_length]
    have h1 := natEnc_length_mono (crtSigned_natAbs_le q₁ q₂ r₁ r₂)
    have h2 := natEnc_length_mul_le q₁ q₂
    dsimp only [W]; omega
  have hSingL : (listBitEnc intBitEnc [crtSigned q₁ q₂ r₁ r₂]).length ≤ 5 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hCrtC : (tmCrtSigned M).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 2 * 10 ^ 21 * (W * mulTimeBound M (4 * W) + W ^ 3) ∧
      (tmCrtSigned M).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 100 * mulSpace M (4 * W) + 2 * 10 ^ 7 * W :=
    tmCrtSigned_cost M ((q₁, q₂), (r₁, r₂))
  have hSingC := tmSingleton_cost intBitEnc (crtSigned q₁ q₂ r₁ r₂)
  dsimp only [tmCrtListStep, TM2Spec.weaken]
  constructor
  · have hEmT := comp_t (tmCrtSigned M) (tmSingleton intBitEnc) ((q₁, q₂), (r₁, r₂)) hCrtC.1
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSingC.1)
      (l := 20 * W) (by change (pairBitEnc nat2Enc nat2Enc ((q₁, q₂), (r₁, r₂))).length +
        (intBitEnc (crtSigned q₁ q₂ r₁ r₂)).length + (listBitEnc intBitEnc [crtSigned q₁ q₂ r₁ r₂]).length + 1 ≤ 20 * W; omega)
    have hFstT : (TM2Spec.fst nat2Enc nat2Enc).timeOf ((q₁, q₂), (r₁, r₂)) ≤ 150 * W := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hAll := pair_t _ (TM2Spec.fst nat2Enc nat2Enc) ((q₁, q₂), (r₁, r₂)) hEmT hFstT (l := 20 * W)
      (by change (pairBitEnc nat2Enc nat2Enc ((q₁, q₂), (r₁, r₂))).length +
        (listBitEnc intBitEnc [crtSigned q₁ q₂ r₁ r₂]).length + (nat2Enc (q₁, q₂)).length + 1 ≤ 20 * W; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW4, hWleW2, hW2leW3, hM0, hValL])
  · have hEmS := comp_s_flat (tmCrtSigned M) (tmSingleton intBitEnc) ((q₁, q₂), (r₁, r₂)) hCrtC.2
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hSingC.2)
      (l := 20 * W) (s := 120 * mulSpace M (4 * W) + 25 * 10 ^ 6 * W)
      (by change (pairBitEnc nat2Enc nat2Enc ((q₁, q₂), (r₁, r₂))).length +
        (intBitEnc (crtSigned q₁ q₂ r₁ r₂)).length + (listBitEnc intBitEnc [crtSigned q₁ q₂ r₁ r₂]).length + 1 ≤ 20 * W; omega)
      (by omega) (by omega)
    have hFstS : (TM2Spec.fst nat2Enc nat2Enc).spaceOf ((q₁, q₂), (r₁, r₂)) ≤ 100 * W := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hAll := pair_s_flat _ (TM2Spec.fst nat2Enc nat2Enc) ((q₁, q₂), (r₁, r₂)) hEmS hFstS
      (l := 20 * W) (s := 150 * mulSpace M (4 * W) + 3 * 10 ^ 7 * W)
      (by change (pairBitEnc nat2Enc nat2Enc ((q₁, q₂), (r₁, r₂))).length +
        (listBitEnc intBitEnc [crtSigned q₁ q₂ r₁ r₂]).length + (nat2Enc (q₁, q₂)).length + 1 ≤ 20 * W; omega)
      (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmCrtListStep

private lemma listScanRev_crtListStep (q₁ q₂ : ℕ) :
    ∀ rs : List (ℕ × ℕ),
      (listScanRev crtListStepFn (q₁, q₂) rs).1 = (q₁, q₂) ∧
      (listScanRev crtListStepFn (q₁, q₂) rs).2 = (rs.map (fun r => crtSigned q₁ q₂ r.1 r.2)).reverse
  | [] => by simp [listScanRev]
  | r :: rs => by
    rw [listScanRev]
    have hst : crtListStepFn ((q₁, q₂), r) = ([crtSigned q₁ q₂ r.1 r.2], (q₁, q₂)) := rfl
    rw [hst]
    have ih := listScanRev_crtListStep q₁ q₂ rs
    exact ⟨ih.1, by rw [ih.2]; simp⟩

private abbrev CrtListArg := (ℕ × ℕ) × (List ℕ × List ℕ)
private abbrev crtListArgEnc : CrtListArg → List Bool := pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)

private noncomputable def tmApproxCrtList (M : MulSpec) :
    TM2Spec crtListArgEnc (listBitEnc intBitEnc)
      (fun p => (p.2.1.zip p.2.2).map (fun r => crtSigned p.1.1 p.1.2 r.1 r.2)) :=
  let mZip := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (tmListZip natEnc natEnc)
  let mPrep := TM2Spec.pair (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) mZip
  let mScan := TM2Spec.comp mPrep (tmListScanStream (tmCrtListStep M))
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd nat2Enc (listBitEnc intBitEnc))) (tmListReverse intBitEnc)
  mRaw.weaken (fun p => by
    change (listScanRev crtListStepFn p.1 (p.2.1.zip p.2.2)).2.reverse = _
    rw [(listScanRev_crtListStep p.1.1 p.1.2 (p.2.1.zip p.2.2)).2, List.reverse_reverse])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmApproxCrtList_cost (M : MulSpec) (p : CrtListArg) {W : ℕ}
    (hQ : (natEnc p.1.1).length + (natEnc p.1.2).length + 4 ≤ W)
    (hC1 : ∀ c ∈ p.2.1, (natEnc c).length ≤ W)
    (hC2 : ∀ c ∈ p.2.2, (natEnc c).length ≤ W) :
    let m := max p.2.1.length p.2.2.length + 1
    (tmApproxCrtList M).timeOf p ≤
      10 ^ 26 * m * (W * mulTimeBound M (16 * W) + W ^ 3) ∧
    (tmApproxCrtList M).spaceOf p ≤
      300 * mulSpace M (16 * W) + 3 * 10 ^ 8 * (m * W) := by
  rcases p with ⟨⟨q₁, q₂⟩, ⟨c1, c2⟩⟩
  dsimp only at hQ hC1 hC2 ⊢
  set m := max c1.length c2.length + 1
  set rs := c1.zip c2
  set out := rs.map (fun r => crtSigned q₁ q₂ r.1 r.2)
  have hW4 : 4 ≤ W := by omega
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hW_mW : W ≤ m * W := Nat.le_mul_of_pos_left W hm1
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW4]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW4, hWleW2]
  have hM0 : 0 ≤ mulTimeBound M (16 * W) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (16 * W) := Nat.zero_le _
  have hrsLen : rs.length ≤ m := by dsimp only [rs, m]; rw [List.length_zip]; omega
  have hrsB : ∀ r ∈ rs, (natEnc r.1).length ≤ W ∧ (natEnc r.2).length ≤ W := by
    intro r hr
    rcases List.of_mem_zip hr with ⟨h1, h2⟩
    exact ⟨hC1 r.1 h1, hC2 r.2 h2⟩
  have hQL : (nat2Enc (q₁, q₂)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hC1L : (polyEnc c1).length ≤ 3 * (m * W) := by
    have h1 := listBitEnc_length_le_mul natEnc hC1
    have h2 : c1.length * (2 * W + 2) ≤ m * (3 * W) := Nat.mul_le_mul (by dsimp only [m]; omega) (by omega)
    linarith only [h1, h2]
  have hC2L : (polyEnc c2).length ≤ 3 * (m * W) := by
    have h1 := listBitEnc_length_le_mul natEnc hC2
    have h2 : c2.length * (2 * W + 2) ≤ m * (3 * W) := Nat.mul_le_mul (by dsimp only [m]; omega) (by omega)
    linarith only [h1, h2]
  have hP2L : (pairBitEnc polyEnc polyEnc (c1, c2)).length ≤ 10 * (m * W) := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInL : (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) ((q₁, q₂), (c1, c2))).length ≤ 18 * (m * W) := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hRsL : (listBitEnc nat2Enc rs).length ≤ 10 * (m * W) := by
    have h1 := listBitEnc_length_le_mul nat2Enc (xs := rs) (W := 4 * W) (fun r hr => by
      rcases hrsB r hr with ⟨ha, hb⟩; rw [nat2Enc_length]; omega)
    have h2 : rs.length * (2 * (4 * W) + 2) ≤ m * (10 * W) := Nat.mul_le_mul hrsLen (by omega)
    linarith only [h1, h2]
  have hOutL : (listBitEnc intBitEnc out).length ≤ 6 * (m * W) := by
    have h1 := listBitEnc_length_le_mul intBitEnc (xs := out) (W := 2 * W) (fun z hz => by
      rcases List.mem_map.mp hz with ⟨r, _, rfl⟩
      rw [intBitEnc_length]
      have ha := natEnc_length_mono (crtSigned_natAbs_le q₁ q₂ r.1 r.2)
      have hb := natEnc_length_mul_le q₁ q₂
      omega)
    have hlen : out.length ≤ m := by dsimp only [out]; rw [List.length_map]; exact hrsLen
    have h2 : out.length * (2 * (2 * W) + 2) ≤ m * (6 * W) := Nat.mul_le_mul hlen (by omega)
    linarith only [h1, h2]
  have hScanEq := listScanRev_crtListStep q₁ q₂ rs
  have hRevL : (listBitEnc intBitEnc (listScanRev crtListStepFn (q₁, q₂) rs).2).length ≤ 6 * (m * W) := by
    rw [hScanEq.2, listBitEnc_reverse_length]; exact hOutL
  have hStepBds : ∀ ys : List (ℕ × ℕ), (∀ r ∈ ys, (natEnc r.1).length ≤ W ∧ (natEnc r.2).length ≤ W) →
      listScanTime nat2Enc nat2Enc intBitEnc crtListStepFn (tmCrtListStep M).timeOf (q₁, q₂) ys ≤
        ys.length * (2 * 10 ^ 24 * (W * mulTimeBound M (16 * W) + W ^ 3)) ∧
      listScanSpace nat2Enc nat2Enc intBitEnc crtListStepFn (tmCrtListStep M).spaceOf (q₁, q₂) ys ≤
        200 * mulSpace M (16 * W) + 15 * 10 ^ 7 * W := by
    intro ys
    induction ys with
    | nil =>
      intro _; simp only [listScanTime, listScanSpace, List.length_nil, zero_mul]; omega
    | cons r ys ih =>
      intro hys
      rcases hys r (List.mem_cons_self ..) with ⟨hr1, hr2⟩
      have hih := ih (fun r' hr' => hys r' (List.mem_cons_of_mem r hr'))
      set Wr := (natEnc q₁).length + (natEnc q₂).length + (natEnc r.1).length + (natEnc r.2).length + 4
      have hWr_le : Wr ≤ 4 * W := by dsimp only [Wr]; omega
      have hstC : (tmCrtListStep M).timeOf ((q₁, q₂), r) ≤ 10 ^ 22 * (Wr * mulTimeBound M (4 * Wr) + Wr ^ 3) ∧
          (tmCrtListStep M).spaceOf ((q₁, q₂), r) ≤ 150 * mulSpace M (4 * Wr) + 3 * 10 ^ 7 * Wr :=
        tmCrtListStep_cost M ((q₁, q₂), r)
      have hWrM : Wr * mulTimeBound M (4 * Wr) ≤ 4 * (W * mulTimeBound M (16 * W)) := by
        have hm := mulTimeBound_mono M (show 4 * Wr ≤ 16 * W by omega)
        have h1 := Nat.mul_le_mul hWr_le hm
        linarith only [h1]
      have hWr3 : Wr ^ 3 ≤ 64 * W ^ 3 := by
        calc Wr ^ 3 ≤ (4 * W) ^ 3 := Nat.pow_le_pow_left hWr_le 3
          _ = 64 * W ^ 3 := by ring
      have hstT : (tmCrtListStep M).timeOf ((q₁, q₂), r) ≤ 64 * 10 ^ 22 * (W * mulTimeBound M (16 * W) + W ^ 3) := by
        nlinarith only [hstC.1, hWrM, hWr3]
      have hstS : (tmCrtListStep M).spaceOf ((q₁, q₂), r) ≤ 150 * mulSpace M (16 * W) + 12 * 10 ^ 7 * W := by
        have hms := mulSpace_mono M (show 4 * Wr ≤ 16 * W by omega)
        omega
      have hRLr : (nat2Enc r).length ≤ 4 * W := by rw [nat2Enc_length]; omega
      have hEmLr : (listBitEnc intBitEnc [crtSigned q₁ q₂ r.1 r.2]).length ≤ 5 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil, intBitEnc_length]
        have ha := natEnc_length_mono (crtSigned_natAbs_le q₁ q₂ r.1 r.2)
        have hb := natEnc_length_mul_le q₁ q₂
        omega
      rw [listScanTime, listScanSpace, List.length_cons]
      dsimp only [crtListStepFn]
      constructor
      · have hstep : 2 * (tmCrtListStep M).timeOf ((q₁, q₂), r) + 18 * (nat2Enc (q₁, q₂)).length +
            12 * (nat2Enc r).length + 16 * (listBitEnc intBitEnc [crtSigned q₁ q₂ r.1 r.2]).length +
            12 * (nat2Enc (q₁, q₂)).length + 50 ≤ 2 * 10 ^ 24 * (W * mulTimeBound M (16 * W) + W ^ 3) := by
          nlinarith only [hstT, hQL, hRLr, hEmLr, hW4, hWleW2, hW2leW3, hM0]
        have hr_eq : (ys.length + 1) * (2 * 10 ^ 24 * (W * mulTimeBound M (16 * W) + W ^ 3)) =
            2 * 10 ^ 24 * (W * mulTimeBound M (16 * W) + W ^ 3) +
              ys.length * (2 * 10 ^ 24 * (W * mulTimeBound M (16 * W) + W ^ 3)) := by ring
        linarith only [hstep, hih.1, hr_eq]
      · exact max_le (max_le (by omega) (by omega)) hih.2
  have hStep := hStepBds rs hrsB
  have hScanT : (tmListScanStream (tmCrtListStep M)).timeOf ((q₁, q₂), rs) ≤
      3 * 10 ^ 24 * (m * (W * mulTimeBound M (16 * W) + W ^ 3)) := by
    have h0 := tmListScanStream_timeOf_le (tmCrtListStep M) ((q₁, q₂), rs)
    dsimp only [Prod.fst, Prod.snd] at h0; rw [hScanEq.1] at h0
    have h1 : rs.length * (2 * 10 ^ 24 * (W * mulTimeBound M (16 * W) + W ^ 3)) ≤
        2 * 10 ^ 24 * (m * (W * mulTimeBound M (16 * W) + W ^ 3)) := by
      have := Nat.mul_le_mul_right (2 * 10 ^ 24 * (W * mulTimeBound M (16 * W) + W ^ 3)) hrsLen
      linarith only [this]
    have h2 : m * W ≤ m * (W * mulTimeBound M (16 * W) + W ^ 3) :=
      Nat.mul_le_mul_left m (by nlinarith only [hW4, hWleW2, hW2leW3, hM0])
    nlinarith only [h0, hStep.1, h1, h2, hQL, hRsL, hW_mW, hW4]
  have hScanS : (tmListScanStream (tmCrtListStep M)).spaceOf ((q₁, q₂), rs) ≤
      200 * mulSpace M (16 * W) + 2 * 10 ^ 7 * (m * W) + 15 * 10 ^ 7 * W := by
    have h0 := tmListScanStream_spaceOf_le (tmCrtListStep M) ((q₁, q₂), rs)
    dsimp only [Prod.fst, Prod.snd] at h0; rw [hScanEq.1] at h0
    omega
  have hRsLp : (listBitEnc (pairBitEnc natEnc natEnc) rs).length ≤ 10 * (m * W) := hRsL
  have hP2Lp : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) (c1, c2)).length ≤ 10 * (m * W) := hP2L
  have hZipT : (tmListZip natEnc natEnc).timeOf (c1, c2) ≤ 2000 * (m * W) := by
    have h := tmListZip_timeOf_le natEnc natEnc (c1, c2); dsimp only [Prod.fst, Prod.snd] at h
    have h1 : (listBitEnc natEnc c1).length ≤ 3 * (m * W) := hC1L
    have h2 : (listBitEnc natEnc c2).length ≤ 3 * (m * W) := hC2L
    omega
  have hZipS : (tmListZip natEnc natEnc).spaceOf (c1, c2) ≤ 400 * (m * W) := by
    have h := tmListZip_spaceOf_le natEnc natEnc (c1, c2); dsimp only [Prod.fst, Prod.snd] at h
    have h1 : (listBitEnc natEnc c1).length ≤ 3 * (m * W) := hC1L
    have h2 : (listBitEnc natEnc c2).length ≤ 3 * (m * W) := hC2L
    omega
  have hPrepOutL : (pairBitEnc nat2Enc (listBitEnc nat2Enc) ((q₁, q₂), rs)).length ≤ 20 * (m * W) := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hScanOutL : (pairBitEnc nat2Enc (listBitEnc intBitEnc) (listScanRev crtListStepFn (q₁, q₂) rs)).length ≤ 15 * (m * W) := by
    rw [pairBitEnc_length, hScanEq.1]; omega
  dsimp only [tmApproxCrtList, TM2Spec.weaken]
  constructor
  · have hFstT : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf ((q₁, q₂), (c1, c2)) ≤ 100 * (m * W) := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hSndT : (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf ((q₁, q₂), (c1, c2)) ≤ 100 * (m * W) := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hZipT' := comp_t _ (tmListZip natEnc natEnc) ((q₁, q₂), (c1, c2)) hSndT
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hZipT)
      (l := 40 * (m * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, rs] at hInL hP2Lp hRsLp ⊢; omega)
    have hPrepT := pair_t _ _ ((q₁, q₂), (c1, c2)) hFstT hZipT' (l := 40 * (m * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, rs] at hInL hQL hRsLp ⊢; omega)
    have hScanT' := comp_t _ (tmListScanStream (tmCrtListStep M)) ((q₁, q₂), (c1, c2)) hPrepT
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hScanT)
      (l := 60 * (m * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, rs] at hInL hPrepOutL hScanOutL ⊢; omega)
    have hEndSndT : (TM2Spec.snd nat2Enc (listBitEnc intBitEnc)).timeOf (listScanRev crtListStepFn (q₁, q₂) rs) ≤ 100 * (m * W) := by
      simp only [tm2Spec_snd_timeOf, hScanEq.1]; omega
    have hC2 := comp_t _ (TM2Spec.snd nat2Enc (listBitEnc intBitEnc)) ((q₁, q₂), (c1, c2)) hScanT'
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hEndSndT)
      (l := 50 * (m * W)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, rs] at hInL hScanOutL hRevL ⊢; omega)
    have hRevT : (tmListReverse intBitEnc).timeOf (listScanRev crtListStepFn (q₁, q₂) rs).2 ≤ 100 * (m * W) :=
      le_trans (tmListReverse_timeOf_le intBitEnc _) (by omega)
    have hAll := comp_t _ (tmListReverse intBitEnc) ((q₁, q₂), (c1, c2)) hC2
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hRevT)
      (l := 40 * (m * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]
          rw [hScanEq.2, listBitEnc_reverse_length, List.reverse_reverse]; dsimp only [out, rs] at hInL hOutL ⊢; omega)
    have hmW_U : m * W ≤ m * (W * mulTimeBound M (16 * W) + W ^ 3) :=
      Nat.mul_le_mul_left m (by nlinarith only [hW4, hWleW2, hW2leW3, hM0])
    have hrFinal : 10 ^ 26 * m * (W * mulTimeBound M (16 * W) + W ^ 3) =
        10 ^ 26 * (m * (W * mulTimeBound M (16 * W) + W ^ 3)) := by ring
    rw [hrFinal]
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hmW_U])
  · have hFstS : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf ((q₁, q₂), (c1, c2)) ≤ 100 * (m * W) := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hSndS : (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf ((q₁, q₂), (c1, c2)) ≤ 100 * (m * W) := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hZipS' := comp_s_flat _ (tmListZip natEnc natEnc) ((q₁, q₂), (c1, c2)) hSndS
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hZipS)
      (l := 40 * (m * W)) (s := 1000 * (m * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, rs] at hInL hP2Lp hRsLp ⊢; omega) (by omega) (by omega)
    have hPrepS := pair_s_flat _ _ ((q₁, q₂), (c1, c2)) hFstS hZipS' (l := 40 * (m * W)) (s := 1500 * (m * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, rs] at hInL hQL hRsLp ⊢; omega) (by omega) (by omega)
    have hScanS' : (tmListScanStream (tmCrtListStep M)).spaceOf ((q₁, q₂), rs) ≤
        200 * mulSpace M (16 * W) + 17 * 10 ^ 7 * (m * W) := by omega
    have hC1S := comp_s_flat _ (tmListScanStream (tmCrtListStep M)) ((q₁, q₂), (c1, c2)) hPrepS
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hScanS')
      (l := 60 * (m * W)) (s := 250 * mulSpace M (16 * W) + 18 * 10 ^ 7 * (m * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, rs] at hInL hPrepOutL hScanOutL ⊢; omega) (by omega) (by omega)
    have hEndSndS : (TM2Spec.snd nat2Enc (listBitEnc intBitEnc)).spaceOf (listScanRev crtListStepFn (q₁, q₂) rs) ≤ 100 * (m * W) := by
      simp only [tm2Spec_snd_spaceOf, hScanEq.1]; omega
    have hC2S := comp_s_flat _ (TM2Spec.snd nat2Enc (listBitEnc intBitEnc)) ((q₁, q₂), (c1, c2)) hC1S
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hEndSndS)
      (l := 50 * (m * W)) (s := 280 * mulSpace M (16 * W) + 19 * 10 ^ 7 * (m * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, rs] at hInL hScanOutL hRevL ⊢; omega) (by omega) (by omega)
    have hRevS : (tmListReverse intBitEnc).spaceOf (listScanRev crtListStepFn (q₁, q₂) rs).2 ≤ 50 * (m * W) :=
      le_trans (tmListReverse_spaceOf_le intBitEnc _) (by omega)
    have hAll := comp_s_flat _ (tmListReverse intBitEnc) ((q₁, q₂), (c1, c2)) hC2S
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hRevS)
      (l := 40 * (m * W)) (s := 300 * mulSpace M (16 * W) + 3 * 10 ^ 8 * (m * W))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]
          rw [hScanEq.2, listBitEnc_reverse_length, List.reverse_reverse]; dsimp only [out, rs] at hInL hOutL ⊢; omega)
      (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmApproxCrtList

/-! #### 3.3 `tmApproxModQExp` & `tmApproxModQ` (Shallow Wiring + Core Steps) -/

/-- Argument for `tmApproxModQExp`: `((L, (T, (D, k))), (q, primes))`. -/
private abbrev ModQExpArg := (ℕ × (ℕ × (ℕ × ℕ))) × (ℕ × List ℕ)
private abbrev modQExpArgEnc : ModQExpArg → List Bool :=
  pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)

private noncomputable def tmModQExpLPIn :
    TM2Spec modQExpArgEnc (pairBitEnc (pairBitEnc natEnc nat3Enc) polyEnc)
      (fun a => ((a.1.1, (a.1.2.1, (a.1.2.2.1, a.2.1))), a.2.2)) :=
  let mF := TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)
  let mS := TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)
  let mL := TM2Spec.comp mF (TM2Spec.fst natEnc nat3Enc)
  let mTDK := TM2Spec.comp mF (TM2Spec.snd natEnc nat3Enc)
  let mT := TM2Spec.comp mTDK (TM2Spec.fst natEnc nat2Enc)
  let mD := TM2Spec.comp (TM2Spec.comp mTDK (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mQ := TM2Spec.comp mS (TM2Spec.fst natEnc polyEnc)
  let mPr := TM2Spec.comp mS (TM2Spec.snd natEnc polyEnc)
  let mRaw := TM2Spec.pair (TM2Spec.pair mL (TM2Spec.pair mT (TM2Spec.pair mD mQ))) mPr
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmModQExpLPIn_cost (a : ModQExpArg) {W : ℕ}
    (hW : (natEnc a.1.1).length ≤ W ∧ (natEnc a.1.2.1).length ≤ W ∧
      (natEnc a.1.2.2.1).length ≤ W ∧ (natEnc a.1.2.2.2).length ≤ W ∧ (natEnc a.2.1).length ≤ W ∧ 4 ≤ W) :
    tmModQExpLPIn.timeOf a ≤ 5 * 10 ^ 5 * W + 10 ^ 4 * (polyEnc a.2.2).length ∧
    tmModQExpLPIn.spaceOf a ≤ 5000 * W + 150 * (polyEnc a.2.2).length := by
  rcases a with ⟨⟨L, ⟨T, ⟨D, k⟩⟩⟩, ⟨q, primes⟩⟩
  dsimp only [Prod.fst, Prod.snd] at hW ⊢
  rcases hW with ⟨hL, hT, hD, hK, hQ, hW4⟩
  have hFL : (pairBitEnc natEnc nat3Enc (L, (T, (D, k)))).length ≤ 14 * W := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hTDKL : (nat3Enc (T, (D, k))).length ≤ 8 * W := by
    rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hTDKLp : (pairBitEnc natEnc nat2Enc (T, (D, k))).length ≤ 8 * W := hTDKL
  have hDKL : (nat2Enc (D, k)).length ≤ 4 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hDKLp : (pairBitEnc natEnc natEnc (D, k)).length ≤ 4 * W := hDKL
  have hSL : (pairBitEnc natEnc polyEnc (q, primes)).length ≤ 3 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInL : (pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc) ((L, (T, (D, k))), (q, primes))).length ≤
      35 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (modQExpArgEnc ((L, (T, (D, k))), (q, primes))).length ≤ 35 * W + (polyEnc primes).length := hInL
  dsimp only [tmModQExpLPIn, TM2Spec.weaken]
  constructor
  · have hFT : (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)).timeOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hST : (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)).timeOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hLT := comp_t _ (TM2Spec.fst natEnc nat3Enc) ((L, (T, (D, k))), (q, primes)) hFT (t₂ := 100 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hTDKT := comp_t _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, k))), (q, primes)) hFT (t₂ := 100 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hTT := comp_t _ (TM2Spec.fst natEnc nat2Enc) ((L, (T, (D, k))), (q, primes)) hTDKT (t₂ := 100 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDKT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, k))), (q, primes)) hTDKT (t₂ := 100 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDT := comp_t _ (TM2Spec.fst natEnc natEnc) ((L, (T, (D, k))), (q, primes)) hDKT (t₂ := 60 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hQT := comp_t _ (TM2Spec.fst natEnc polyEnc) ((L, (T, (D, k))), (q, primes)) hST (t₂ := 60 * W + 10 * (polyEnc primes).length) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 60 * W + 2 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hPrT := comp_t _ (TM2Spec.snd natEnc polyEnc) ((L, (T, (D, k))), (q, primes)) hST (t₂ := 60 * W + 10 * (polyEnc primes).length) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 60 * W + 3 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hP1 := pair_t _ _ ((L, (T, (D, k))), (q, primes)) hDT hQT (l := 50 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hP2 := pair_t _ _ ((L, (T, (D, k))), (q, primes)) hTT hP1 (l := 50 * W + (polyEnc primes).length) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hP3 := pair_t _ _ ((L, (T, (D, k))), (q, primes)) hLT hP2 (l := 60 * W + (polyEnc primes).length) (by rw [pairBitEnc_length natEnc nat2Enc, nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hAll := pair_t _ _ ((L, (T, (D, k))), (q, primes)) hP3 hPrT (l := 70 * W + 2 * (polyEnc primes).length) (by rw [pairBitEnc_length natEnc nat3Enc, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by omega)
  · have hFS : (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)).spaceOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hSS : (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)).spaceOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hLS := comp_s_flat _ (TM2Spec.fst natEnc nat3Enc) ((L, (T, (D, k))), (q, primes)) hFS (s₂ := 60 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 300 * W + 15 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hTDKS := comp_s_flat _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, k))), (q, primes)) hFS (s₂ := 60 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 300 * W + 15 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hTS := comp_s_flat _ (TM2Spec.fst natEnc nat2Enc) ((L, (T, (D, k))), (q, primes)) hTDKS (s₂ := 60 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 500 * W + 20 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDKS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, k))), (q, primes)) hTDKS (s₂ := 60 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 500 * W + 20 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((L, (T, (D, k))), (q, primes)) hDKS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 700 * W + 25 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hQS := comp_s_flat _ (TM2Spec.fst natEnc polyEnc) ((L, (T, (D, k))), (q, primes)) hSS (s₂ := 40 * W + 10 * (polyEnc primes).length) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 60 * W + 2 * (polyEnc primes).length) (s := 300 * W + 20 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hPrS := comp_s_flat _ (TM2Spec.snd natEnc polyEnc) ((L, (T, (D, k))), (q, primes)) hSS (s₂ := 40 * W + 10 * (polyEnc primes).length) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 60 * W + 3 * (polyEnc primes).length) (s := 300 * W + 20 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hP1 := pair_s_flat _ _ ((L, (T, (D, k))), (q, primes)) hDS hQS (l := 50 * W + (polyEnc primes).length) (s := 1000 * W + 30 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hP2 := pair_s_flat _ _ ((L, (T, (D, k))), (q, primes)) hTS hP1 (l := 50 * W + (polyEnc primes).length) (s := 1300 * W + 35 * (polyEnc primes).length) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hP3 := pair_s_flat _ _ ((L, (T, (D, k))), (q, primes)) hLS hP2 (l := 60 * W + (polyEnc primes).length) (s := 1600 * W + 40 * (polyEnc primes).length) (by rw [pairBitEnc_length natEnc nat2Enc, nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hAll := pair_s_flat _ _ ((L, (T, (D, k))), (q, primes)) hP3 hPrS (l := 70 * W + 2 * (polyEnc primes).length) (s := 5000 * W + 150 * (polyEnc primes).length) (by rw [pairBitEnc_length natEnc nat3Enc, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmModQExpLPIn

private noncomputable def tmModQExpQK :
    TM2Spec modQExpArgEnc nat2Enc (fun a => (a.2.1, a.1.2.2.2)) :=
  let mF := TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)
  let mS := TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)
  let mK := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mF (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mQ := TM2Spec.comp mS (TM2Spec.fst natEnc polyEnc)
  let mRaw := TM2Spec.pair mQ mK
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmModQExpQK_cost (a : ModQExpArg) {W : ℕ}
    (hW : (natEnc a.1.1).length ≤ W ∧ (natEnc a.1.2.1).length ≤ W ∧
      (natEnc a.1.2.2.1).length ≤ W ∧ (natEnc a.1.2.2.2).length ≤ W ∧ (natEnc a.2.1).length ≤ W ∧ 4 ≤ W) :
    tmModQExpQK.timeOf a ≤ 5 * 10 ^ 4 * W + 1000 * (polyEnc a.2.2).length ∧
    tmModQExpQK.spaceOf a ≤ 2000 * W + 50 * (polyEnc a.2.2).length := by
  rcases a with ⟨⟨L, ⟨T, ⟨D, k⟩⟩⟩, ⟨q, primes⟩⟩
  dsimp only [Prod.fst, Prod.snd] at hW ⊢
  rcases hW with ⟨hL, hT, hD, hK, hQ, hW4⟩
  have hFL : (pairBitEnc natEnc nat3Enc (L, (T, (D, k)))).length ≤ 14 * W := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hTDKL : (nat3Enc (T, (D, k))).length ≤ 8 * W := by
    rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hTDKLp : (pairBitEnc natEnc nat2Enc (T, (D, k))).length ≤ 8 * W := hTDKL
  have hDKL : (nat2Enc (D, k)).length ≤ 4 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hDKLp : (pairBitEnc natEnc natEnc (D, k)).length ≤ 4 * W := hDKL
  have hSL : (pairBitEnc natEnc polyEnc (q, primes)).length ≤ 3 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInL : (pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc) ((L, (T, (D, k))), (q, primes))).length ≤
      35 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (modQExpArgEnc ((L, (T, (D, k))), (q, primes))).length ≤ 35 * W + (polyEnc primes).length := hInL
  dsimp only [tmModQExpQK, TM2Spec.weaken]
  constructor
  · have hFT : (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)).timeOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_fst_timeOf]; omega
    have hST : (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)).timeOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_snd_timeOf]; omega
    have hTDKT := comp_t _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, k))), (q, primes)) hFT (t₂ := 100 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDKT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, k))), (q, primes)) hTDKT (t₂ := 100 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hKT := comp_t _ (TM2Spec.snd natEnc natEnc) ((L, (T, (D, k))), (q, primes)) hDKT (t₂ := 60 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hQT := comp_t _ (TM2Spec.fst natEnc polyEnc) ((L, (T, (D, k))), (q, primes)) hST (t₂ := 60 * W + 10 * (polyEnc primes).length) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 60 * W + 2 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hAll := pair_t _ _ ((L, (T, (D, k))), (q, primes)) hQT hKT (l := 50 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by omega)
  · have hFS : (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)).spaceOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_fst_spaceOf]; omega
    have hSS : (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)).spaceOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_snd_spaceOf]; omega
    have hTDKS := comp_s_flat _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, k))), (q, primes)) hFS (s₂ := 60 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 300 * W + 15 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDKS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, k))), (q, primes)) hTDKS (s₂ := 60 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 500 * W + 20 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hKS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) ((L, (T, (D, k))), (q, primes)) hDKS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 700 * W + 25 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hQS := comp_s_flat _ (TM2Spec.fst natEnc polyEnc) ((L, (T, (D, k))), (q, primes)) hSS (s₂ := 40 * W + 10 * (polyEnc primes).length) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 60 * W + 2 * (polyEnc primes).length) (s := 300 * W + 20 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hAll := pair_s_flat _ _ ((L, (T, (D, k))), (q, primes)) hQS hKS (l := 50 * W + (polyEnc primes).length) (s := 2000 * W + 50 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmModQExpQK

private noncomputable def tmModQExpD1 :
    TM2Spec modQExpArgEnc natEnc (fun a => a.1.2.2.1 + 1) :=
  let mF := TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)
  let mD := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mF (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mRaw := TM2Spec.comp (TM2Spec.pair mD (TM2Spec.const modQExpArgEnc natEnc 1)) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmModQExpD1_cost (a : ModQExpArg) {W : ℕ}
    (hW : (natEnc a.1.1).length ≤ W ∧ (natEnc a.1.2.1).length ≤ W ∧
      (natEnc a.1.2.2.1).length ≤ W ∧ (natEnc a.1.2.2.2).length ≤ W ∧ (natEnc a.2.1).length ≤ W ∧ 4 ≤ W) :
    tmModQExpD1.timeOf a ≤ 10 ^ 5 * W + 2000 * (polyEnc a.2.2).length ∧
    tmModQExpD1.spaceOf a ≤ 2000 * W + 60 * (polyEnc a.2.2).length := by
  rcases a with ⟨⟨L, ⟨T, ⟨D, k⟩⟩⟩, ⟨q, primes⟩⟩
  dsimp only [Prod.fst, Prod.snd] at hW ⊢
  rcases hW with ⟨hL, hT, hD, hK, hQ, hW4⟩
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hD1L : (natEnc (D + 1)).length ≤ W + 1 := le_trans (natEnc_length_succ_le D) (by omega)
  have hFL : (pairBitEnc natEnc nat3Enc (L, (T, (D, k)))).length ≤ 14 * W := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hTDKL : (nat3Enc (T, (D, k))).length ≤ 8 * W := by
    rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hTDKLp : (pairBitEnc natEnc nat2Enc (T, (D, k))).length ≤ 8 * W := hTDKL
  have hDKL : (nat2Enc (D, k)).length ≤ 4 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hDKLp : (pairBitEnc natEnc natEnc (D, k)).length ≤ 4 * W := hDKL
  have hSL : (pairBitEnc natEnc polyEnc (q, primes)).length ≤ 3 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInL : (pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc) ((L, (T, (D, k))), (q, primes))).length ≤
      35 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (modQExpArgEnc ((L, (T, (D, k))), (q, primes))).length ≤ 35 * W + (polyEnc primes).length := hInL
  dsimp only [tmModQExpD1, TM2Spec.weaken]
  constructor
  · have hFT : (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)).timeOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_fst_timeOf]; omega
    have hTDKT := comp_t _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, k))), (q, primes)) hFT (t₂ := 100 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDKT := comp_t _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, k))), (q, primes)) hTDKT (t₂ := 100 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDT := comp_t _ (TM2Spec.fst natEnc natEnc) ((L, (T, (D, k))), (q, primes)) hDKT (t₂ := 60 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hC1T : (TM2Spec.const modQExpArgEnc natEnc 1).timeOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_const_timeOf]; omega
    have hPT := pair_t _ _ ((L, (T, (D, k))), (q, primes)) hDT hC1T (l := 50 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
    have hAll := comp_t _ tmNatAdd ((L, (T, (D, k))), (q, primes)) hPT (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_timeOf_le (D, 1))
      (l := 50 * W + (polyEnc primes).length) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
  · have hFS : (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc)).spaceOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_fst_spaceOf]; omega
    have hTDKS := comp_s_flat _ (TM2Spec.snd natEnc nat3Enc) ((L, (T, (D, k))), (q, primes)) hFS (s₂ := 60 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 300 * W + 15 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDKS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) ((L, (T, (D, k))), (q, primes)) hTDKS (s₂ := 60 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 500 * W + 20 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) ((L, (T, (D, k))), (q, primes)) hDKS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 60 * W + (polyEnc primes).length) (s := 700 * W + 25 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hC1S : (TM2Spec.const modQExpArgEnc natEnc 1).spaceOf ((L, (T, (D, k))), (q, primes)) ≤ 100 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_const_spaceOf, h1L]; omega
    have hPS := pair_s_flat _ _ ((L, (T, (D, k))), (q, primes)) hDS hC1S (l := 50 * W + (polyEnc primes).length) (s := 1000 * W + 30 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega) (by omega) (by omega)
    have hAll := comp_s_flat _ tmNatAdd ((L, (T, (D, k))), (q, primes)) hPS (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_spaceOf_le (D, 1))
      (l := 50 * W + (polyEnc primes).length) (s := 2000 * W + 60 * (polyEnc primes).length)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega) (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmModQExpD1

private noncomputable def tmApproxModQExp (M : MulSpec) :
    TM2Spec modQExpArgEnc polyEnc
      (fun a => polyPadTrunc (a.1.2.2.1 + 1) (newtonExpList a.2.1 (logProdModQ a.1.1 a.1.2.1 a.1.2.2.1 a.2.1 a.2.2) a.1.2.2.2)) :=
  let mLP := TM2Spec.comp tmModQExpLPIn (tmLogProdModQ M)
  let mExp := TM2Spec.comp (TM2Spec.pair tmModQExpQK mLP) (tmNewtonExpModQ M)
  let mRaw := TM2Spec.comp (TM2Spec.pair tmModQExpD1 mExp) tmPolyPadTrunc
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmApproxModQExp_cost (M : MulSpec) (a : ModQExpArg)
    (hq : 1 ≤ a.2.1) (hDk : a.1.2.2.1 + 1 ≤ 2 ^ a.1.2.2.2) (hk2 : 2 ^ a.1.2.2.2 ≤ 2 * (a.1.2.2.1 + 1)) :
    let L := a.1.1; let T := a.1.2.1; let D := a.1.2.2.1; let k := a.1.2.2.2
    let q := a.2.1; let primes := a.2.2
    let W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (maxNatEncLen primes)))) + 8
    let K := D + 1 + (primes.map (fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr)).sum
    let N := 2 ^ k + 1
    let B := 2 * kroneckerStride q (2 ^ k)
    (tmApproxModQExp M).timeOf a ≤
      2 * 10 ^ 32 *
        ((primes.length + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
         K * (W * mulTimeBound M (10 * W + 60) + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) +
         (k + 1) ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length)) ∧
    (tmApproxModQExp M).spaceOf a ≤
      3 * 10 ^ 3 * mulSpace M (2 * N * B) +
      10 ^ 12 * (mulSpace M (10 * W + 60) + W ^ 2) +
      10 ^ 12 * (N * B + K * W) + 500 * (polyEnc primes).length := by
  rcases a with ⟨⟨L, ⟨T, ⟨D, k⟩⟩⟩, ⟨q, primes⟩⟩
  dsimp only at hq hDk hk2 ⊢
  set W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (maxNatEncLen primes)))) + 8
  set K := D + 1 + (primes.map (fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr)).sum
  set N := 2 ^ k + 1
  set B := 2 * kroneckerStride q (2 ^ k)
  set logG := logProdModQ L T D q primes
  set G := newtonExpList q logG k
  set Gtr := polyPadTrunc (D + 1) G
  set M_lp := mulTimeBound M (10 * W + 60)
  set MS_lp := mulSpace M (10 * W + 60)
  set M_big := mulTimeBound M (2 * N * B)
  set MS_big := mulSpace M (2 * N * B)
  set U := (primes.length + 1) * W ^ 2 * (M_lp + W ^ 2) +
    K * (W * M_lp + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) +
    (k + 1) ^ 2 * (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length)
  have hW8 : 8 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW8]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW8, hWleW2]
  have hL_W : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hT_W : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hD_W : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have hQ_W : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hD1_W : (natEnc (D + 1)).length ≤ W := le_trans (natEnc_length_succ_le D) (by dsimp only [W]; omega)
  have hPowL : (natEnc (2 ^ k)).length ≤ W := by
    have h1 := natEnc_length_mono hk2
    have h2 := natEnc_length_mul_le 2 (D + 1)
    have h3 : (natEnc 2).length = 2 := by decide
    have h4 := natEnc_length_succ_le D
    dsimp only [W]; omega
  have hK_W : (natEnc k).length ≤ W := le_trans (natEnc_length_mono (le_of_lt Nat.lt_two_pow_self)) hPowL
  have hB_ge : 8 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hN2 : 2 ≤ N := by dsimp only [N]; have := Nat.one_le_pow k 2 (by omega); omega
  have hD1_N : D + 1 ≤ N := by dsimp only [N]; omega
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hW_KW : W ≤ K * W := Nat.le_mul_of_pos_left W hK1
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B (by omega)
  have hInL : (pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc natEnc polyEnc) ((L, (T, (D, k))), (q, primes))).length ≤
      35 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length, pairBitEnc_length, nat3Enc_length, pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (modQExpArgEnc ((L, (T, (D, k))), (q, primes))).length ≤
      35 * W + (polyEnc primes).length := hInL
  have hLPInL : (pairBitEnc (pairBitEnc natEnc nat3Enc) polyEnc ((L, (T, (D, q))), primes)).length ≤
      32 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length, pairBitEnc_length, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hLogGL : (polyEnc logG).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := logG) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (logProdModQ_mem_lt hq primes hc)))
    rw [logProdModQ_length hq primes] at h1
    have h2 : (D + 1) * (2 * (natEnc q).length + 2) ≤ N * (4 * B) :=
      Nat.mul_le_mul hD1_N (by dsimp only [B, kroneckerStride]; omega)
    linarith only [h1, h2]
  have hGL : (polyEnc G).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := G) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (newtonExpList_mem_lt hq logG k hc)))
    rw [newtonExpList_length hq logG k] at h1
    have h2 : 2 ^ k * (2 * (natEnc q).length + 2) ≤ N * (4 * B) :=
      Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [B, kroneckerStride]; omega)
    linarith only [h1, h2]
  have hGtrL : (polyEnc Gtr).length ≤ 6 * (N * B) := by
    have h1 := polyEnc_polyPadTrunc_le (D + 1) G
    have h2 : 2 * (D + 1) ≤ 2 * (N * B) := by
      have : D + 1 ≤ N * B := le_trans hD1_N (Nat.le_mul_of_pos_right N (by omega))
      omega
    dsimp only [Gtr]; omega
  have hWall : (natEnc L).length ≤ W ∧ (natEnc T).length ≤ W ∧ (natEnc D).length ≤ W ∧
      (natEnc k).length ≤ W ∧ (natEnc q).length ≤ W ∧ 4 ≤ W := ⟨hL_W, hT_W, hD_W, hK_W, hQ_W, by omega⟩
  have hLPInC := tmModQExpLPIn_cost ((L, (T, (D, k))), (q, primes)) hWall
  have hQKC := tmModQExpQK_cost ((L, (T, (D, k))), (q, primes)) hWall
  have hD1C := tmModQExpD1_cost ((L, (T, (D, k))), (q, primes)) hWall
  dsimp only [Prod.fst, Prod.snd] at hLPInC hQKC hD1C
  -- Heavy sub-machine costs:
  set Wlp := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (maxNatEncLen primes)))) + 4
  have hWlp_W : Wlp ≤ W := by dsimp only [Wlp, W]; omega
  have hLPC : (tmLogProdModQ M).timeOf ((L, (T, (D, q))), primes) ≤
      3 * 10 ^ 30 * ((primes.length + 1) * Wlp ^ 2 * (mulTimeBound M (10 * Wlp + 60) + Wlp ^ 2) +
        K * (Wlp * mulTimeBound M (10 * Wlp + 60) + Wlp ^ 3 + Wlp * (Nat.log 2 (K + 1) + 2))) ∧
      (tmLogProdModQ M).spaceOf ((L, (T, (D, q))), primes) ≤
      6 * 10 ^ 11 * (mulSpace M (10 * Wlp + 60) + Wlp ^ 2) + 5 * 10 ^ 8 * (K * Wlp) + 75 * (polyEnc primes).length :=
    tmLogProdModQ_cost M ((L, (T, (D, q))), primes)
  have hLPT : (tmLogProdModQ M).timeOf ((L, (T, (D, q))), primes) ≤ 3 * 10 ^ 30 * U := by
    have h1 : (primes.length + 1) * Wlp ^ 2 * (mulTimeBound M (10 * Wlp + 60) + Wlp ^ 2) ≤
        (primes.length + 1) * W ^ 2 * (M_lp + W ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (primes.length + 1) (Nat.pow_le_pow_left hWlp_W 2))
        (Nat.add_le_add (mulTimeBound_mono M (by omega)) (Nat.pow_le_pow_left hWlp_W 2))
    have h2 : K * (Wlp * mulTimeBound M (10 * Wlp + 60) + Wlp ^ 3 + Wlp * (Nat.log 2 (K + 1) + 2)) ≤
        K * (W * M_lp + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) :=
      Nat.mul_le_mul_left K (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul hWlp_W (mulTimeBound_mono M (by omega))) (Nat.pow_le_pow_left hWlp_W 3))
        (Nat.mul_le_mul_right _ hWlp_W))
    have h3 : (primes.length + 1) * W ^ 2 * (M_lp + W ^ 2) +
        K * (W * M_lp + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) ≤ U := by dsimp only [U]; omega
    exact le_trans hLPC.1 (Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add h1 h2) h3))
  have hLPS : (tmLogProdModQ M).spaceOf ((L, (T, (D, q))), primes) ≤
      6 * 10 ^ 11 * (MS_lp + W ^ 2) + 5 * 10 ^ 8 * (K * W) + 75 * (polyEnc primes).length := by
    have hms : mulSpace M (10 * Wlp + 60) ≤ MS_lp := mulSpace_mono M (by omega)
    have hsq : Wlp ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWlp_W 2
    have hkw : K * Wlp ≤ K * W := Nat.mul_le_mul_left K hWlp_W
    nlinarith only [hLPC.2, hms, hsq, hkw]
  have hExpC : (tmNewtonExpModQ M).timeOf ((q, k), logG) ≤
      10 ^ 29 * (k + 1) ^ 2 * (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + ((polyEnc logG).length + B)) ∧
      (tmNewtonExpModQ M).spaceOf ((q, k), logG) ≤
      10 ^ 3 * MS_big + 7 * 10 ^ 10 * (N * B + ((polyEnc logG).length + B)) :=
    tmNewtonExpModQ_cost M ((q, k), logG) hq (fun c hc => logProdModQ_mem_lt hq primes hc)
  have hSexp : (polyEnc logG).length + B ≤ 5 * (N * B) := by omega
  have hB_B2 : B ≤ B ^ 2 := by nlinarith only [hB_ge]
  have hNB_NB3 : N * B ≤ N * B ^ 3 := Nat.mul_le_mul_left N (by nlinarith only [hB_ge, hB_B2] : B ≤ B ^ 3)
  have hExpT : (tmNewtonExpModQ M).timeOf ((q, k), logG) ≤ 6 * 10 ^ 29 * U := by
    have hNB3_le : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
    have h1 : M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + ((polyEnc logG).length + B) ≤
        6 * (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) := by omega
    have h2 : (k + 1) ^ 2 * (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + ((polyEnc logG).length + B)) ≤ 6 * U := by
      have ha := Nat.mul_le_mul_left ((k + 1) ^ 2) h1
      have hb : (k + 1) ^ 2 * (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) ≤ U := by dsimp only [U]; omega
      nlinarith only [ha, hb]
    have hr : 10 ^ 29 * (k + 1) ^ 2 * (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + ((polyEnc logG).length + B)) =
        10 ^ 29 * ((k + 1) ^ 2 * (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + ((polyEnc logG).length + B))) := by ring
    rw [hr] at hExpC
    nlinarith only [hExpC.1, h2]
  have hExpS : (tmNewtonExpModQ M).spaceOf ((q, k), logG) ≤ 10 ^ 3 * MS_big + 5 * 10 ^ 11 * (N * B) := by
    nlinarith only [hExpC.2, hSexp]
  have hPadC := tmPolyPadTrunc_cost (D + 1, G)
  dsimp only [Prod.fst, Prod.snd] at hPadC
  have hD1W_KW : (D + 1) * W ≤ K * W := Nat.mul_le_mul_right W (by dsimp only [K]; omega)
  have hPadT : tmPolyPadTrunc.timeOf (D + 1, G) ≤ 10 ^ 9 * (N * B + K * W) := by
    have h1 : (D + 1 + 1) * ((natEnc (D + 1)).length + 1) ≤ 4 * (K * W) := by
      have hc := Nat.mul_le_mul (show D + 1 + 1 ≤ 2 * (D + 1) by omega) (show (natEnc (D + 1)).length + 1 ≤ 2 * W by omega)
      linarith only [hc, hD1W_KW]
    omega
  have hPadS : tmPolyPadTrunc.spaceOf (D + 1, G) ≤ 10 ^ 6 * (N * B) + 10 ^ 6 * W := by
    have hD1_NB : D + 1 ≤ N * B := le_trans hD1_N (Nat.le_mul_of_pos_right N (by omega))
    omega
  have hPr_U : (polyEnc primes).length ≤ U := by
    have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
    have h2 := Nat.le_mul_of_pos_left (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) h1
    dsimp only [U]; omega
  have hKW_U : K * W ≤ U := by
    have h1 : W ≤ W * M_lp + W ^ 3 + W * (Nat.log 2 (K + 1) + 2) := by nlinarith only [hW8, hWleW2, hW2leW3]
    have h2 := Nat.mul_le_mul_left K h1; dsimp only [U]; omega
  have hNB_U : N * B ≤ U := by
    have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
    have h2 : N * B ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := le_trans hNB_NB3 (Nat.mul_le_mul_left N (by omega))
    have h3 := Nat.le_mul_of_pos_left (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) h1
    dsimp only [U]; omega
  have hW_U : W ≤ U := le_trans hW_KW hKW_U
  dsimp only [tmApproxModQExp, TM2Spec.weaken]
  constructor
  · have hLPT' := comp_t tmModQExpLPIn (tmLogProdModQ M) ((L, (T, (D, k))), (q, primes)) hLPInC.1
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hLPT)
      (l := 10 * (N * B) + 80 * W + 2 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, logG] at hInLp hLPInL hLogGL ⊢; omega)
    have hExpInT := pair_t tmModQExpQK _ ((L, (T, (D, k))), (q, primes)) hQKC.1 hLPT'
      (l := 10 * (N * B) + 50 * W + (polyEnc primes).length)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, logG] at hInLp hLogGL ⊢; omega)
    have hExpT' := comp_t _ (tmNewtonExpModQ M) ((L, (T, (D, k))), (q, primes)) hExpInT
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hExpT)
      (l := 20 * (N * B) + 50 * W + (polyEnc primes).length)
      (by rw [pairBitEnc_length nat2Enc polyEnc, nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, logG, G] at hInLp hLogGL hGL ⊢; omega)
    have hPadInT := pair_t tmModQExpD1 _ ((L, (T, (D, k))), (q, primes)) hD1C.1 hExpT'
      (l := 10 * (N * B) + 50 * W + (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, logG, G] at hInLp hGL ⊢; omega)
    have hAll := comp_t _ tmPolyPadTrunc ((L, (T, (D, k))), (q, primes)) hPadInT
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hPadT)
      (l := 20 * (N * B) + 50 * W + (polyEnc primes).length)
      (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, logG, G, Gtr] at hInLp hGL hGtrL ⊢; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW_U, hNB_U, hKW_U, hPr_U])
  · have hLPS' := comp_s_flat tmModQExpLPIn (tmLogProdModQ M) ((L, (T, (D, k))), (q, primes)) hLPInC.2
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hLPS)
      (l := 10 * (N * B) + 80 * W + 2 * (polyEnc primes).length)
      (s := 7 * 10 ^ 11 * (MS_lp + W ^ 2) + 6 * 10 ^ 8 * (N * B + K * W) + 200 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, logG] at hInLp hLPInL hLogGL ⊢; omega)
      (by clear * - hWleW2 hW_KW; omega) (by clear * - hWleW2 hW_KW; omega)
    have hExpInS := pair_s_flat tmModQExpQK _ ((L, (T, (D, k))), (q, primes)) hQKC.2 hLPS'
      (l := 10 * (N * B) + 50 * W + (polyEnc primes).length)
      (s := 8 * 10 ^ 11 * (MS_lp + W ^ 2) + 7 * 10 ^ 8 * (N * B + K * W) + 250 * (polyEnc primes).length)
      (by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, logG] at hInLp hLogGL ⊢; omega)
      (by clear * - hWleW2 hW_KW; omega) (by clear * - hWleW2 hW_KW; omega)
    have hExpS' := comp_s_flat _ (tmNewtonExpModQ M) ((L, (T, (D, k))), (q, primes)) hExpInS
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hExpS)
      (l := 20 * (N * B) + 50 * W + (polyEnc primes).length)
      (s := 2 * 10 ^ 3 * MS_big + 8 * 10 ^ 11 * (MS_lp + W ^ 2) + 6 * 10 ^ 11 * (N * B + K * W) + 320 * (polyEnc primes).length)
      (by rw [pairBitEnc_length nat2Enc polyEnc, nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, logG, G] at hInLp hLogGL hGL ⊢; omega)
      (by clear * - hWleW2 hW_KW; omega) (by clear * - hWleW2 hW_KW; omega)
    have hPadInS := pair_s_flat tmModQExpD1 _ ((L, (T, (D, k))), (q, primes)) hD1C.2 hExpS'
      (l := 10 * (N * B) + 50 * W + (polyEnc primes).length)
      (s := 25 * 10 ^ 2 * MS_big + 9 * 10 ^ 11 * (MS_lp + W ^ 2) + 8 * 10 ^ 11 * (N * B + K * W) + 400 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, logG, G] at hInLp hGL ⊢; omega)
      (by clear * - hWleW2 hW_KW; omega) (by clear * - hWleW2 hW_KW; omega)
    have hAll := comp_s_flat _ tmPolyPadTrunc ((L, (T, (D, k))), (q, primes)) hPadInS
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hPadS)
      (l := 20 * (N * B) + 50 * W + (polyEnc primes).length)
      (s := 3 * 10 ^ 3 * MS_big + 10 ^ 12 * (MS_lp + W ^ 2) + 10 ^ 12 * (N * B + K * W) + 500 * (polyEnc primes).length)
      (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, logG, G, Gtr] at hInLp hGL hGtrL ⊢; omega)
      (by clear * - hWleW2 hW_KW; omega) (by clear * - hWleW2 hW_KW; omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmApproxModQExp

/-- Context passed into `tmApproxModQ`: `(((L, (T, (D, k))), (H, primes)), q)`. -/
private abbrev ModQCtx := (ℕ × (ℕ × (ℕ × ℕ))) × (List ℕ × List ℕ)
private abbrev modQCtxEnc : ModQCtx → List Bool :=
  pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)
private abbrev ModQArg := ModQCtx × ℕ
private abbrev modQArgEnc : ModQArg → List Bool := pairBitEnc modQCtxEnc natEnc

private noncomputable def tmModQInH :
    TM2Spec modQArgEnc (pairBitEnc natEnc polyEnc) (fun a => (a.2, a.1.2.1)) :=
  let mCtx := TM2Spec.fst modQCtxEnc natEnc
  let mQ := TM2Spec.snd modQCtxEnc natEnc
  let mLists := TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc))
  let mH := TM2Spec.comp mLists (TM2Spec.fst polyEnc polyEnc)
  let mRaw := TM2Spec.pair mQ mH
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmModQInExp :
    TM2Spec modQArgEnc modQExpArgEnc (fun a => (a.1.1, (a.2, a.1.2.2))) :=
  let mCtx := TM2Spec.fst modQCtxEnc natEnc
  let mQ := TM2Spec.snd modQCtxEnc natEnc
  let mMeta := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc))
  let mLists := TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc))
  let mPr := TM2Spec.comp mLists (TM2Spec.snd polyEnc polyEnc)
  let mRaw := TM2Spec.pair mMeta (TM2Spec.pair mQ mPr)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmModQQD1 :
    TM2Spec modQArgEnc nat2Enc (fun a => (a.2, a.1.1.2.2.1 + 1)) :=
  let mCtx := TM2Spec.fst modQCtxEnc natEnc
  let mQ := TM2Spec.snd modQCtxEnc natEnc
  let mMeta := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc))
  let mD := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mMeta (TM2Spec.snd natEnc nat3Enc)) (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mD1 := TM2Spec.comp (TM2Spec.pair mD (TM2Spec.const modQArgEnc natEnc 1)) tmNatAdd
  let mRaw := TM2Spec.pair mQ mD1
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmModQWire_cost (a : ModQArg) {W KW : ℕ}
    (hB : (natEnc a.1.1.1).length ≤ W ∧ (natEnc a.1.1.2.1).length ≤ W ∧
      (natEnc a.1.1.2.2.1).length ≤ W ∧ (natEnc a.1.1.2.2.2).length ≤ W ∧ (natEnc a.2).length ≤ W ∧
      (polyEnc a.1.2.1).length ≤ 3 * KW ∧ W ≤ KW ∧ 4 ≤ W) :
    (tmModQInH.timeOf a ≤ 10 ^ 5 * KW + 5000 * (polyEnc a.1.2.2).length ∧
     tmModQInH.spaceOf a ≤ 2000 * KW + 80 * (polyEnc a.1.2.2).length) ∧
    (tmModQInExp.timeOf a ≤ 2 * 10 ^ 5 * KW + 10 ^ 4 * (polyEnc a.1.2.2).length ∧
     tmModQInExp.spaceOf a ≤ 3000 * KW + 100 * (polyEnc a.1.2.2).length) ∧
    (tmModQQD1.timeOf a ≤ 5 * 10 ^ 5 * KW + 2 * 10 ^ 4 * (polyEnc a.1.2.2).length ∧
     tmModQQD1.spaceOf a ≤ 5000 * KW + 160 * (polyEnc a.1.2.2).length) := by
  rcases a with ⟨⟨⟨L, ⟨T, ⟨D, k⟩⟩⟩, ⟨H, primes⟩⟩, q⟩
  dsimp only [Prod.fst, Prod.snd] at hB ⊢
  rcases hB with ⟨hL, hT, hD, hK, hQ, hHL, hW_KW, hW4⟩
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hD1L : (natEnc (D + 1)).length ≤ W + 1 := le_trans (natEnc_length_succ_le D) (by omega)
  have hMetaL : (pairBitEnc natEnc nat3Enc (L, (T, (D, k)))).length ≤ 14 * W := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hTDKL : (nat3Enc (T, (D, k))).length ≤ 8 * W := by
    rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hTDKLp : (pairBitEnc natEnc nat2Enc (T, (D, k))).length ≤ 8 * W := hTDKL
  have hDKL : (nat2Enc (D, k)).length ≤ 4 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hDKLp : (pairBitEnc natEnc natEnc (D, k)).length ≤ 4 * W := hDKL
  have hListsL : (pairBitEnc polyEnc polyEnc (H, primes)).length ≤ 8 * KW + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hCtxL : (modQCtxEnc ((L, (T, (D, k))), (H, primes))).length ≤ 40 * KW + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hCtxLp : (pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc) ((L, (T, (D, k))), (H, primes))).length ≤
      40 * KW + (polyEnc primes).length := hCtxL
  have hInL : (pairBitEnc modQCtxEnc natEnc (((L, (T, (D, k))), (H, primes)), q)).length ≤
      90 * KW + 2 * (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (modQArgEnc (((L, (T, (D, k))), (H, primes)), q)).length ≤
      90 * KW + 2 * (polyEnc primes).length := hInL
  have hCtxT : (TM2Spec.fst modQCtxEnc natEnc).timeOf (((L, (T, (D, k))), (H, primes)), q) ≤ 200 * KW + 10 * (polyEnc primes).length := by simp only [tm2Spec_fst_timeOf]; omega
  have hQT : (TM2Spec.snd modQCtxEnc natEnc).timeOf (((L, (T, (D, k))), (H, primes)), q) ≤ 200 * KW + 10 * (polyEnc primes).length := by simp only [tm2Spec_snd_timeOf]; omega
  have hCtxS : (TM2Spec.fst modQCtxEnc natEnc).spaceOf (((L, (T, (D, k))), (H, primes)), q) ≤ 250 * KW + 10 * (polyEnc primes).length := by simp only [tm2Spec_fst_spaceOf]; omega
  have hQS : (TM2Spec.snd modQCtxEnc natEnc).spaceOf (((L, (T, (D, k))), (H, primes)), q) ≤ 250 * KW + 10 * (polyEnc primes).length := by simp only [tm2Spec_snd_spaceOf]; omega
  have hMetaT := comp_t _ (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)) (((L, (T, (D, k))), (H, primes)), q) hCtxT
    (t₂ := 150 * KW + 10 * (polyEnc primes).length) (by simp only [tm2Spec_fst_timeOf]; omega)
    (l := 150 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
  have hMetaS := comp_s_flat _ (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)) (((L, (T, (D, k))), (H, primes)), q) hCtxS
    (s₂ := 100 * KW + 10 * (polyEnc primes).length) (by simp only [tm2Spec_fst_spaceOf]; omega)
    (l := 150 * KW + 4 * (polyEnc primes).length) (s := 650 * KW + 25 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
  have hListsT := comp_t _ (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)) (((L, (T, (D, k))), (H, primes)), q) hCtxT
    (t₂ := 150 * KW + 10 * (polyEnc primes).length) (by simp only [tm2Spec_snd_timeOf]; omega)
    (l := 150 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
  have hListsS := comp_s_flat _ (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)) (((L, (T, (D, k))), (H, primes)), q) hCtxS
    (s₂ := 100 * KW + 10 * (polyEnc primes).length) (by simp only [tm2Spec_snd_spaceOf]; omega)
    (l := 150 * KW + 4 * (polyEnc primes).length) (s := 650 * KW + 25 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [tmModQInH, TM2Spec.weaken]
    have hHT := comp_t _ (TM2Spec.fst polyEnc polyEnc) (((L, (T, (D, k))), (H, primes)), q) hListsT
      (t₂ := 100 * KW + 10 * (polyEnc primes).length) (by simp only [tm2Spec_fst_timeOf]; omega)
      (l := 150 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hAll := pair_t _ _ (((L, (T, (D, k))), (H, primes)), q) hQT hHT (l := 120 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by omega)
  · dsimp only [tmModQInH, TM2Spec.weaken]
    have hHS := comp_s_flat _ (TM2Spec.fst polyEnc polyEnc) (((L, (T, (D, k))), (H, primes)), q) hListsS
      (s₂ := 60 * KW + 10 * (polyEnc primes).length) (by simp only [tm2Spec_fst_spaceOf]; omega)
      (l := 150 * KW + 4 * (polyEnc primes).length) (s := 1100 * KW + 40 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hAll := pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), q) hQS hHS (l := 120 * KW + 4 * (polyEnc primes).length) (s := 2000 * KW + 80 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1
  · dsimp only [tmModQInExp, TM2Spec.weaken]
    have hPrT := comp_t _ (TM2Spec.snd polyEnc polyEnc) (((L, (T, (D, k))), (H, primes)), q) hListsT
      (t₂ := 100 * KW + 10 * (polyEnc primes).length) (by simp only [tm2Spec_snd_timeOf]; omega)
      (l := 150 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hQPrT := pair_t _ _ (((L, (T, (D, k))), (H, primes)), q) hQT hPrT (l := 120 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hAll := pair_t _ _ (((L, (T, (D, k))), (H, primes)), q) hMetaT hQPrT (l := 130 * KW + 4 * (polyEnc primes).length)
      (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by omega)
  · dsimp only [tmModQInExp, TM2Spec.weaken]
    have hPrS := comp_s_flat _ (TM2Spec.snd polyEnc polyEnc) (((L, (T, (D, k))), (H, primes)), q) hListsS
      (s₂ := 60 * KW + 10 * (polyEnc primes).length) (by simp only [tm2Spec_snd_spaceOf]; omega)
      (l := 150 * KW + 4 * (polyEnc primes).length) (s := 1100 * KW + 40 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hQPrS := pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), q) hQS hPrS (l := 120 * KW + 4 * (polyEnc primes).length) (s := 1800 * KW + 65 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hAll := pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), q) hMetaS hQPrS (l := 130 * KW + 4 * (polyEnc primes).length) (s := 3000 * KW + 100 * (polyEnc primes).length)
      (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1
  · dsimp only [tmModQQD1, TM2Spec.weaken]
    have hTDKT := comp_t _ (TM2Spec.snd natEnc nat3Enc) (((L, (T, (D, k))), (H, primes)), q) hMetaT (t₂ := 100 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 120 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDKT := comp_t _ (TM2Spec.snd natEnc nat2Enc) (((L, (T, (D, k))), (H, primes)), q) hTDKT (t₂ := 100 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 120 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDT := comp_t _ (TM2Spec.fst natEnc natEnc) (((L, (T, (D, k))), (H, primes)), q) hDKT (t₂ := 60 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 120 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hC1T : (TM2Spec.const modQArgEnc natEnc 1).timeOf (((L, (T, (D, k))), (H, primes)), q) ≤ 200 * KW + 10 * (polyEnc primes).length := by simp only [tm2Spec_const_timeOf]; omega
    have hD1T := comp_t _ tmNatAdd (((L, (T, (D, k))), (H, primes)), q)
      (pair_t _ _ (((L, (T, (D, k))), (H, primes)), q) hDT hC1T (l := 120 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_timeOf_le (D, 1))
      (l := 120 * KW + 4 * (polyEnc primes).length) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega)
    have hAll := pair_t _ _ (((L, (T, (D, k))), (H, primes)), q) hQT hD1T (l := 120 * KW + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
  · dsimp only [tmModQQD1, TM2Spec.weaken]
    have hTDKS := comp_s_flat _ (TM2Spec.snd natEnc nat3Enc) (((L, (T, (D, k))), (H, primes)), q) hMetaS (s₂ := 60 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 120 * KW + 4 * (polyEnc primes).length) (s := 1000 * KW + 40 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDKS := comp_s_flat _ (TM2Spec.snd natEnc nat2Enc) (((L, (T, (D, k))), (H, primes)), q) hTDKS (s₂ := 60 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 120 * KW + 4 * (polyEnc primes).length) (s := 1400 * KW + 55 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) (((L, (T, (D, k))), (H, primes)), q) hDKS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 120 * KW + 4 * (polyEnc primes).length) (s := 1800 * KW + 70 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hC1S : (TM2Spec.const modQArgEnc natEnc 1).spaceOf (((L, (T, (D, k))), (H, primes)), q) ≤ 100 * KW + 10 * (polyEnc primes).length := by simp only [tm2Spec_const_spaceOf]; omega
    have hD1S := comp_s_flat _ tmNatAdd (((L, (T, (D, k))), (H, primes)), q)
      (pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), q) hDS hC1S (l := 120 * KW + 4 * (polyEnc primes).length) (s := 2500 * KW + 95 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact tmNatAdd_spaceOf_le (D, 1))
      (l := 120 * KW + 4 * (polyEnc primes).length) (s := 3200 * KW + 115 * (polyEnc primes).length)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; rw [h1L]; omega) (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    have hAll := pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), q) hQS hD1S (l := 120 * KW + 4 * (polyEnc primes).length) (s := 5000 * KW + 160 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmModQInH tmModQInExp tmModQQD1

private noncomputable def tmApproxModQ (M : MulSpec) :
    TM2Spec modQArgEnc polyEnc
      (fun a => approxSiftedModQ a.1.1.1 a.1.1.2.1 a.1.1.2.2.1 a.1.1.2.2.2 a.1.2.1 a.1.2.2 a.2) :=
  let mQ := TM2Spec.snd modQCtxEnc natEnc
  let mHmod := TM2Spec.comp tmModQInH tmListModQ
  let mGtr := TM2Spec.comp tmModQInExp (tmApproxModQExp M)
  let mHG := TM2Spec.comp (TM2Spec.pair tmModQQD1 (TM2Spec.pair mHmod mGtr)) (tmPolyMulModQ M)
  let mRaw := TM2Spec.comp (TM2Spec.pair mQ mHG) tmPolyPrefixSumsModQ
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmApproxModQ_cost (M : MulSpec) (a : ModQArg)
    (hq : 1 ≤ a.2) (hDk : a.1.1.2.2.1 + 1 ≤ 2 ^ a.1.1.2.2.2) (hk2 : 2 ^ a.1.1.2.2.2 ≤ 2 * (a.1.1.2.2.1 + 1))
    (hHlen : a.1.2.1.length = a.1.1.2.2.1 + 1)
    {BH : ℕ} (hHB : ∀ c ∈ a.1.2.1, (natEnc c).length ≤ BH)
    (hBH_le : BH ≤ max a.1.1.1 (max (natEnc a.1.1.2.1).length (max (natEnc a.1.1.2.2.1).length (max (natEnc a.2).length (maxNatEncLen a.1.2.2)))) + 8) :
    let L := a.1.1.1; let T := a.1.1.2.1; let D := a.1.1.2.2.1; let k := a.1.1.2.2.2
    let primes := a.1.2.2; let q := a.2
    let W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (maxNatEncLen primes)))) + 8
    let K := D + 1 + (primes.map (fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr)).sum
    let N := 2 ^ k + 1
    let B := 2 * kroneckerStride q (2 ^ k)
    (tmApproxModQ M).timeOf a ≤
      2 * 10 ^ 34 *
        ((primes.length + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
         K * (W * mulTimeBound M (10 * W + 60) + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) +
         (k + 1) ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length)) ∧
    (tmApproxModQ M).spaceOf a ≤
      4 * 10 ^ 3 * mulSpace M (2 * N * B) +
      2 * 10 ^ 12 * (mulSpace M (10 * W + 60) + W ^ 2) +
      2 * 10 ^ 12 * (N * B + K * W) + 1000 * (polyEnc primes).length := by
  rcases a with ⟨⟨⟨L, ⟨T, ⟨D, k⟩⟩⟩, ⟨H, primes⟩⟩, q⟩
  dsimp only at hq hDk hk2 hHlen hHB hBH_le ⊢
  set W := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (maxNatEncLen primes)))) + 8
  set K := D + 1 + (primes.map (fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr)).sum
  set N := 2 ^ k + 1
  set B := 2 * kroneckerStride q (2 ^ k)
  set M_lp := mulTimeBound M (10 * W + 60)
  set MS_lp := mulSpace M (10 * W + 60)
  set M_big := mulTimeBound M (2 * N * B)
  set MS_big := mulSpace M (2 * N * B)
  set U := (primes.length + 1) * W ^ 2 * (M_lp + W ^ 2) +
    K * (W * M_lp + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) +
    (k + 1) ^ 2 * (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length)
  set Hmod := H.map (· % q)
  set Gtr := polyPadTrunc (D + 1) (newtonExpList q (logProdModQ L T D q primes) k)
  set HG := polyMulModQ q (D + 1) Hmod Gtr
  set Pref := polyPrefixSumsModQ q HG
  have hW8 : 8 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW8]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW8, hWleW2]
  have hL_W : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hT_W : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hD_W : (natEnc D).length ≤ W := by dsimp only [W]; omega
  have hQ_W : (natEnc q).length ≤ W := by dsimp only [W]; omega
  have hD1_W : (natEnc (D + 1)).length ≤ W := le_trans (natEnc_length_succ_le D) (by dsimp only [W]; omega)
  have hPowL : (natEnc (2 ^ k)).length ≤ W := by
    have h1 := natEnc_length_mono hk2
    have h2 := natEnc_length_mul_le 2 (D + 1)
    have h3 : (natEnc 2).length = 2 := by decide
    have h4 := natEnc_length_succ_le D
    dsimp only [W]; omega
  have hK_W : (natEnc k).length ≤ W := le_trans (natEnc_length_mono (le_of_lt Nat.lt_two_pow_self)) hPowL
  have hB8 : 8 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hN2 : 2 ≤ N := by dsimp only [N]; have := Nat.one_le_pow k 2 (by omega); omega
  have hD1_N : D + 1 ≤ N := by dsimp only [N]; omega
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hW_KW : W ≤ K * W := Nat.le_mul_of_pos_left W hK1
  have hD1W_KW : (D + 1) * W ≤ K * W := Nat.mul_le_mul_right W (by dsimp only [K]; omega)
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B (by omega)
  have hHL : (polyEnc H).length ≤ 3 * (K * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := H) (W := W) (fun c hc => le_trans (hHB c hc) hBH_le)
    rw [hHlen] at h1
    have h2 : (D + 1) * (2 * W + 2) ≤ (D + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    linarith only [h1, h2, hD1W_KW]
  have hHmodL : (polyEnc Hmod).length ≤ 3 * (K * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := Hmod) (W := W) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact le_trans (natEnc_length_mod_le x q) (le_trans (hHB x hx) hBH_le))
    have hlen : Hmod.length = D + 1 := by simp [Hmod, hHlen]
    rw [hlen] at h1
    have h2 : (D + 1) * (2 * W + 2) ≤ (D + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    linarith only [h1, h2, hD1W_KW]
  have hGtrL : (polyEnc Gtr).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := Gtr) (W := (natEnc q).length) (fun c hc =>
      natEnc_length_mono (le_of_lt (polyPadTrunc_mem_lt hq (fun _ hc' => newtonExpList_mem_lt hq _ k hc') hc)))
    rw [polyPadTrunc_length] at h1
    have h2 : (D + 1) * (2 * (natEnc q).length + 2) ≤ N * (4 * B) :=
      Nat.mul_le_mul hD1_N (by dsimp only [B, kroneckerStride]; omega)
    linarith only [h1, h2]
  have hHGL : (polyEnc HG).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := HG) (W := (natEnc q).length) (fun c hc =>
      natEnc_length_mono (le_of_lt (polyMulModQ_mem_lt hq hc)))
    rw [polyMulModQ_length] at h1
    have h2 : (D + 1) * (2 * (natEnc q).length + 2) ≤ N * (4 * B) :=
      Nat.mul_le_mul hD1_N (by dsimp only [B, kroneckerStride]; omega)
    linarith only [h1, h2]
  have hPrefL : (polyEnc Pref).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := Pref) (W := (natEnc q).length) (fun c hc =>
      natEnc_length_mono (le_of_lt (polyPrefixSumsModQ_mem_lt hq hc)))
    rw [polyPrefixSumsModQ_length, polyMulModQ_length] at h1
    have h2 : (D + 1) * (2 * (natEnc q).length + 2) ≤ N * (4 * B) :=
      Nat.mul_le_mul hD1_N (by dsimp only [B, kroneckerStride]; omega)
    linarith only [h1, h2]
  have hMetaL : (pairBitEnc natEnc nat3Enc (L, (T, (D, k)))).length ≤ 14 * W := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hCtxL : (modQCtxEnc ((L, (T, (D, k))), (H, primes))).length ≤ 40 * (K * W) + (polyEnc primes).length := by
    rw [pairBitEnc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInL : (pairBitEnc modQCtxEnc natEnc (((L, (T, (D, k))), (H, primes)), q)).length ≤
      90 * (K * W) + 2 * (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (modQArgEnc (((L, (T, (D, k))), (H, primes)), q)).length ≤
      90 * (K * W) + 2 * (polyEnc primes).length := hInL
  have hExpInL : (modQExpArgEnc ((L, (T, (D, k))), (q, primes))).length ≤
      35 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length, pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd]; omega
  have hWire := tmModQWire_cost (((L, (T, (D, k))), (H, primes)), q) (W := W) (KW := K * W)
    ⟨hL_W, hT_W, hD_W, hK_W, hQ_W, hHL, hW_KW, by omega⟩
  dsimp only [Prod.fst, Prod.snd] at hWire
  have hModC := tmListModQ_cost (q, H) (B := W) (fun c hc => le_trans (hHB c hc) hBH_le)
  dsimp only [Prod.fst, Prod.snd] at hModC
  have hModT : tmListModQ.timeOf (q, H) ≤ 2 * 10 ^ 12 * (K * W ^ 3) := by
    have hW1 : (natEnc q).length + W + 1 ≤ 3 * W := by omega
    have hsq : ((natEnc q).length + W + 1) ^ 2 ≤ 9 * W ^ 2 := by
      calc _ ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left hW1 2
        _ = 9 * W ^ 2 := by ring
    have hlen : H.length + 1 ≤ 2 * K := by rw [hHlen]; dsimp only [K]; omega
    have hprod : (H.length + 1) * ((natEnc q).length + W + 1) ^ 2 ≤ 18 * (K * W ^ 3) := by
      have ha := Nat.mul_le_mul hlen hsq
      have hb : 2 * K * (9 * W ^ 2) = 18 * (K * W ^ 2) := by ring
      have hc : K * W ^ 2 ≤ K * W ^ 3 := Nat.mul_le_mul_left K hW2leW3
      omega
    have hr : 10 ^ 11 * (H.length + 1) * ((natEnc q).length + W + 1) ^ 2 =
        10 ^ 11 * ((H.length + 1) * ((natEnc q).length + W + 1) ^ 2) := by ring
    rw [hr] at hModC
    nlinarith only [hModC.1, hprod]
  have hModS : tmListModQ.spaceOf (q, H) ≤ 10 ^ 6 * (K * W) := by omega
  have hExpC : (tmApproxModQExp M).timeOf ((L, (T, (D, k))), (q, primes)) ≤ 2 * 10 ^ 32 * U ∧
      (tmApproxModQExp M).spaceOf ((L, (T, (D, k))), (q, primes)) ≤
        3 * 10 ^ 3 * MS_big + 10 ^ 12 * (MS_lp + W ^ 2) + 10 ^ 12 * (N * B + K * W) + 500 * (polyEnc primes).length :=
    tmApproxModQExp_cost M ((L, (T, (D, k))), (q, primes)) hq hDk hk2
  have hMulC := tmPolyMulModQ_cost M ((q, D + 1), (Hmod, Gtr))
  dsimp only [Prod.fst, Prod.snd] at hMulC
  have hBMul_B : kroneckerStride q (D + 1) ≤ B := by
    dsimp only [B, kroneckerStride]; have := natEnc_length_mono hDk; omega
  have hNMul_N : max (D + 1) (max Hmod.length Gtr.length) + 1 ≤ N + 1 := by
    have h1 : Hmod.length = D + 1 := by simp [Hmod, hHlen]
    have h2 : Gtr.length = D + 1 := polyPadTrunc_length ..
    rw [h1, h2]; omega
  have h2NMulB : 2 * (max (D + 1) (max Hmod.length Gtr.length) + 1) * kroneckerStride q (D + 1) ≤ 2 * N * B := by
    have hB0 : kroneckerStride q (D + 1) ≤ kroneckerStride q (2 ^ k) := by
      dsimp only [kroneckerStride]; have := natEnc_length_mono hDk; omega
    have hN0 : max (D + 1) (max Hmod.length Gtr.length) + 1 ≤ 2 * N := by omega
    have hprod := Nat.mul_le_mul hN0 hB0
    have hr1 : 2 * (max (D + 1) (max Hmod.length Gtr.length) + 1) * kroneckerStride q (D + 1) =
        2 * ((max (D + 1) (max Hmod.length Gtr.length) + 1) * kroneckerStride q (D + 1)) := by ring
    have hr2 : 2 * N * B = 2 * (2 * N * kroneckerStride q (2 ^ k)) := by dsimp only [B]; ring
    rw [hr1, hr2]; exact Nat.mul_le_mul_left 2 hprod
  have hMulT : (tmPolyMulModQ M).timeOf ((q, D + 1), (Hmod, Gtr)) ≤
      400 * M_big + 10 ^ 13 * (N * B ^ 2 + K * W) := by
    have hm : mulTimeBound M (2 * (max (D + 1) (max Hmod.length Gtr.length) + 1) * kroneckerStride q (D + 1)) ≤ M_big :=
      mulTimeBound_mono M h2NMulB
    have hNB2 : (max (D + 1) (max Hmod.length Gtr.length) + 1) * kroneckerStride q (D + 1) ^ 2 ≤ 2 * (N * B ^ 2) := by
      have ha : max (D + 1) (max Hmod.length Gtr.length) + 1 ≤ 2 * N := by omega
      have hb : kroneckerStride q (D + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hBMul_B 2
      have hc := Nat.mul_le_mul ha hb; linarith only [hc]
    have hS : (polyEnc Hmod).length + (polyEnc Gtr).length + kroneckerStride q (D + 1) ≤ 5 * (N * B) + 3 * (K * W) := by omega
    have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB8] : B ≤ B ^ 2)
    nlinarith only [hMulC.1, hm, hNB2, hS, hNB_NB2]
  have hMulS : (tmPolyMulModQ M).spaceOf ((q, D + 1), (Hmod, Gtr)) ≤
      20 * MS_big + 10 ^ 7 * (N * B + K * W) := by
    have hms : mulSpace M (2 * (max (D + 1) (max Hmod.length Gtr.length) + 1) * kroneckerStride q (D + 1)) ≤ MS_big :=
      mulSpace_mono M h2NMulB
    have hNB : (max (D + 1) (max Hmod.length Gtr.length) + 1) * kroneckerStride q (D + 1) ≤ 2 * (N * B) := by
      have ha : max (D + 1) (max Hmod.length Gtr.length) + 1 ≤ 2 * N := by omega
      have hc := Nat.mul_le_mul ha hBMul_B; linarith only [hc]
    have hS : (polyEnc Hmod).length + (polyEnc Gtr).length + kroneckerStride q (D + 1) ≤ 5 * (N * B) + 3 * (K * W) := by omega
    nlinarith only [hMulC.2, hms, hNB, hS]
  have hPrefC := tmPolyPrefixSumsModQ_cost (q, HG) hq (B := (natEnc q).length)
    (fun c hc => natEnc_length_mono (le_of_lt (polyMulModQ_mem_lt hq hc)))
  dsimp only [Prod.fst, Prod.snd] at hPrefC
  have hPrefT : tmPolyPrefixSumsModQ.timeOf (q, HG) ≤ 2 * 10 ^ 13 * (N * B ^ 2) := by
    have hW1 : 2 * (natEnc q).length + (natEnc q).length + 2 ≤ 2 * B := by dsimp only [B, kroneckerStride]; omega
    have hsq : (2 * (natEnc q).length + (natEnc q).length + 2) ^ 2 ≤ 4 * B ^ 2 := by
      calc _ ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left hW1 2
        _ = 4 * B ^ 2 := by ring
    have hlen : HG.length + 1 ≤ 2 * N := by rw [polyMulModQ_length]; omega
    have hprod : (HG.length + 1) * (2 * (natEnc q).length + (natEnc q).length + 2) ^ 2 ≤ 8 * (N * B ^ 2) := by
      have ha := Nat.mul_le_mul hlen hsq; linarith only [ha]
    have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB8] : B ≤ B ^ 2)
    have hqB : (natEnc q).length + 1 ≤ B := by dsimp only [B, kroneckerStride]; omega
    nlinarith only [hPrefC.1, hprod, hHGL, hqB, hB_NB, hNB_NB2]
  have hPrefS : tmPolyPrefixSumsModQ.spaceOf (q, HG) ≤ 10 ^ 7 * (N * B) := by
    have hW1 : 2 * (natEnc q).length + (natEnc q).length + 2 ≤ 2 * B := by dsimp only [B, kroneckerStride]; omega
    have hlen : HG.length + 1 ≤ 2 * N := by rw [polyMulModQ_length]; omega
    have hprod : (HG.length + 1) * (2 * (natEnc q).length + (natEnc q).length + 2) ≤ 4 * (N * B) := by
      have ha := Nat.mul_le_mul hlen hW1; linarith only [ha]
    have hqB : (natEnc q).length + 1 ≤ B := by dsimp only [B, kroneckerStride]; omega
    nlinarith only [hPrefC.2, hprod, hHGL, hqB, hB_NB]
  have hKW3_U : K * W ^ 3 ≤ U := by
    have : W ^ 3 ≤ W * M_lp + W ^ 3 + W * (Nat.log 2 (K + 1) + 2) := by omega
    have := Nat.mul_le_mul_left K this; dsimp only [U]; omega
  have hKW_U : K * W ≤ U := le_trans (Nat.mul_le_mul_left K (le_trans hWleW2 hW2leW3)) hKW3_U
  have hMbig_U : M_big ≤ U := by
    have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
    have h2 := Nat.le_mul_of_pos_left (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) h1
    dsimp only [U]; omega
  have hNB2_U : N * B ^ 2 ≤ U := by
    have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
    have hB_B2 : B ≤ B ^ 2 := by nlinarith only [hB8]
    have h2 : N * B ^ 2 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) :=
      Nat.mul_le_mul_left N (by nlinarith only [hB8, hB_B2] : B ^ 2 ≤ B * mulTimeBound M (2 * B) + B ^ 3)
    have h3 := Nat.le_mul_of_pos_left (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) h1
    dsimp only [U]; omega
  have hNB_U : N * B ≤ U := le_trans (Nat.mul_le_mul_left N (by nlinarith only [hB8] : B ≤ B ^ 2)) hNB2_U
  have hPr_U : (polyEnc primes).length ≤ U := by
    have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
    have h2 := Nat.le_mul_of_pos_left (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) h1
    dsimp only [U]; omega
  dsimp only [tmApproxModQ, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.snd modQCtxEnc natEnc).timeOf (((L, (T, (D, k))), (H, primes)), q) ≤ 200 * (K * W) + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hHmodT := comp_t tmModQInH tmListModQ (((L, (T, (D, k))), (H, primes)), q) hWire.1.1
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hModT)
      (l := 120 * (K * W) + 4 * (polyEnc primes).length)
      (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod] at hInLp hHL hHmodL ⊢; omega)
    have hGtrT := comp_t tmModQInExp (tmApproxModQExp M) (((L, (T, (D, k))), (H, primes)), q) hWire.2.1.1
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hExpC.1)
      (l := 140 * (K * W) + 10 * (N * B) + 6 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Gtr] at hInLp hExpInL hGtrL ⊢; omega)
    have hPPolysT := pair_t _ _ (((L, (T, (D, k))), (H, primes)), q) hHmodT hGtrT (l := 140 * (K * W) + 10 * (N * B) + 4 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod, Gtr] at hInLp hHmodL hGtrL ⊢; omega)
    have hMulInT := pair_t tmModQQD1 _ (((L, (T, (D, k))), (H, primes)), q) hWire.2.2.1 hPPolysT
      (l := 150 * (K * W) + 15 * (N * B) + 4 * (polyEnc primes).length)
      (by rw [nat2Enc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod, Gtr] at hInLp hHmodL hGtrL ⊢; omega)
    have hHGT := comp_t _ (tmPolyMulModQ M) (((L, (T, (D, k))), (H, primes)), q) hMulInT
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMulT)
      (l := 160 * (K * W) + 25 * (N * B) + 4 * (polyEnc primes).length)
      (by rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), nat2Enc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod, Gtr, HG] at hInLp hHmodL hGtrL hHGL ⊢; omega)
    have hPrefInT := pair_t _ _ (((L, (T, (D, k))), (H, primes)), q) hQT hHGT
      (l := 120 * (K * W) + 10 * (N * B) + 4 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod, Gtr, HG] at hInL hInLp hHGL ⊢; omega)
    have hAll := comp_t _ tmPolyPrefixSumsModQ (((L, (T, (D, k))), (H, primes)), q) hPrefInT
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hPrefT)
      (l := 140 * (K * W) + 20 * (N * B) + 4 * (polyEnc primes).length)
      (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod, Gtr, HG, Pref] at hInL hInLp hHGL hPrefL ⊢; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hKW3_U, hKW_U, hMbig_U, hNB2_U, hNB_U, hPr_U])
  · have hQS : (TM2Spec.snd modQCtxEnc natEnc).spaceOf (((L, (T, (D, k))), (H, primes)), q) ≤ 150 * (K * W) + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hHmodS := comp_s_flat tmModQInH tmListModQ (((L, (T, (D, k))), (H, primes)), q) hWire.1.2
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hModS)
      (l := 120 * (K * W) + 4 * (polyEnc primes).length) (s := 2 * 10 ^ 6 * (K * W) + 100 * (polyEnc primes).length)
      (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod] at hInLp hHL hHmodL ⊢; omega) (by omega) (by omega)
    have hGtrS := comp_s_flat tmModQInExp (tmApproxModQExp M) (((L, (T, (D, k))), (H, primes)), q) hWire.2.1.2
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hExpC.2)
      (l := 140 * (K * W) + 10 * (N * B) + 6 * (polyEnc primes).length)
      (s := 32 * 10 ^ 2 * MS_big + 12 * 10 ^ 11 * (MS_lp + W ^ 2) + 12 * 10 ^ 11 * (N * B + K * W) + 600 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Gtr] at hInLp hExpInL hGtrL ⊢; omega)
      (by clear * -; omega) (by clear * -; omega)
    have hPPolysS := pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), q) hHmodS hGtrS
      (l := 140 * (K * W) + 10 * (N * B) + 4 * (polyEnc primes).length)
      (s := 34 * 10 ^ 2 * MS_big + 14 * 10 ^ 11 * (MS_lp + W ^ 2) + 14 * 10 ^ 11 * (N * B + K * W) + 700 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod, Gtr] at hInLp hHmodL hGtrL ⊢; omega)
      (by clear * -; omega) (by clear * -; omega)
    have hMulInS := pair_s_flat tmModQQD1 _ (((L, (T, (D, k))), (H, primes)), q) hWire.2.2.2 hPPolysS
      (l := 150 * (K * W) + 15 * (N * B) + 4 * (polyEnc primes).length)
      (s := 36 * 10 ^ 2 * MS_big + 16 * 10 ^ 11 * (MS_lp + W ^ 2) + 16 * 10 ^ 11 * (N * B + K * W) + 800 * (polyEnc primes).length)
      (by rw [nat2Enc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod, Gtr] at hInLp hHmodL hGtrL ⊢; omega)
      (by clear * -; omega) (by clear * -; omega)
    have hHGS := comp_s_flat _ (tmPolyMulModQ M) (((L, (T, (D, k))), (H, primes)), q) hMulInS
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMulS)
      (l := 160 * (K * W) + 25 * (N * B) + 4 * (polyEnc primes).length)
      (s := 38 * 10 ^ 2 * MS_big + 18 * 10 ^ 11 * (MS_lp + W ^ 2) + 18 * 10 ^ 11 * (N * B + K * W) + 900 * (polyEnc primes).length)
      (by rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), nat2Enc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod, Gtr, HG] at hInLp hHmodL hGtrL hHGL ⊢; omega)
      (by clear * -; omega) (by clear * -; omega)
    have hPrefInS := pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), q) hQS hHGS
      (l := 120 * (K * W) + 10 * (N * B) + 4 * (polyEnc primes).length)
      (s := 39 * 10 ^ 2 * MS_big + 19 * 10 ^ 11 * (MS_lp + W ^ 2) + 19 * 10 ^ 11 * (N * B + K * W) + 950 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod, Gtr, HG] at hInL hInLp hHGL ⊢; omega)
      (by clear * -; omega) (by clear * -; omega)
    have hAll := comp_s_flat _ tmPolyPrefixSumsModQ (((L, (T, (D, k))), (H, primes)), q) hPrefInS
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hPrefS)
      (l := 140 * (K * W) + 20 * (N * B) + 4 * (polyEnc primes).length)
      (s := 4 * 10 ^ 3 * MS_big + 2 * 10 ^ 12 * (MS_lp + W ^ 2) + 2 * 10 ^ 12 * (N * B + K * W) + 1000 * (polyEnc primes).length)
      (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, Hmod, Gtr, HG, Pref] at hInL hInLp hHGL hPrefL ⊢; omega)
      (by clear * -; omega) (by clear * -; omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmApproxModQ

/-! #### 3.4 `tmApproxPrep` & Top-Level `tmApproxSiftedCounts` -/

/-- Input to `tmApproxSiftedCounts`: `((L, (T, n)), primes)`. -/
abbrev ApproxSiftedArg := (ℕ × (ℕ × ℕ)) × List ℕ
abbrev approxSiftedArgEnc : ApproxSiftedArg → List Bool := pairBitEnc nat3Enc polyEnc

private noncomputable def tmApproxPrepMeta (M : MulSpec) :
    TM2Spec nat3Enc (pairBitEnc natEnc nat3Enc)
      (fun p =>
        let D := logApprox p.1 p.2.1 p.2.2
        (p.1, (p.2.1, (D, clog2Succ D)))) :=
  let mL := TM2Spec.fst natEnc nat2Enc
  let mT := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mD := tmLogApprox M
  let mK := TM2Spec.comp mD tmClog2Succ
  let mRaw := TM2Spec.pair mL (TM2Spec.pair mT (TM2Spec.pair mD mK))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmApproxPrepMeta_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 10 ≤ W) :
    (tmApproxPrepMeta M).timeOf p ≤
      10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
    (tmApproxPrepMeta M).spaceOf p ≤
      10 ^ 11 * (mulSpace M (10 * W + 60) + W ^ 2) := by
  rcases p with ⟨L, ⟨T, n⟩⟩
  dsimp only at hW ⊢
  set D := logApprox L T n
  set k := clog2Succ D
  have hW10 : 10 ≤ W := by omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW10]
  have hL_W : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hT_W : (natEnc T).length ≤ W := by omega
  have hN_W : (natEnc n).length ≤ W := by omega
  have hDL : (natEnc D).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T n)
    have h2 := natEnc_length_mul_le T (Nat.log 2 n + 1)
    have h3 : Nat.log 2 n ≤ (natEnc n).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 n + 1)).length ≤ (natEnc n).length + 1 := le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [D]; omega
  have hKL : (natEnc k).length ≤ 2 * W := le_trans (natEnc_length_le_self k) (le_trans (clog2Succ_le_natEnc_length D) hDL)
  have hInL : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc natEnc nat2Enc (L, (T, n))).length ≤ 6 * W := hInL
  have hTNL : (nat2Enc (T, n)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hTNLp : (pairBitEnc natEnc natEnc (T, n)).length ≤ 4 * W := hTNL
  have hW0_le : max L (max (natEnc T).length (natEnc n).length) + 1 ≤ W := by omega
  have hLogT : (tmLogApprox M).timeOf (L, (T, n)) ≤ 10 ^ 23 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by
    have h := tmLogApprox_timeOf_le M (L, (T, n)); dsimp only at h
    set W0 := max L (max (natEnc T).length (natEnc n).length) + 1
    have hsq : W0 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hW0_le 2
    have hm : mulTimeBound M (10 * W0 + 60) ≤ mulTimeBound M (10 * W + 60) := mulTimeBound_mono M (by omega)
    have hprod := Nat.mul_le_mul hsq (by omega : mulTimeBound M (10 * W0 + 60) + W0 ^ 2 ≤ mulTimeBound M (10 * W + 60) + W ^ 2)
    have hr1 : 10 ^ 23 * W0 ^ 2 * (mulTimeBound M (10 * W0 + 60) + W0 ^ 2) = 10 ^ 23 * (W0 ^ 2 * (mulTimeBound M (10 * W0 + 60) + W0 ^ 2)) := by ring
    have hr2 : 10 ^ 23 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 23 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by ring
    rw [hr1] at h; rw [hr2]; exact le_trans h (Nat.mul_le_mul_left _ hprod)
  have hLogS : (tmLogApprox M).spaceOf (L, (T, n)) ≤ 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) := by
    have h := tmLogApprox_spaceOf_le M (L, (T, n)); dsimp only at h
    set W0 := max L (max (natEnc T).length (natEnc n).length) + 1
    have hsq : W0 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hW0_le 2
    have hms : mulSpace M (10 * W0 + 60) ≤ mulSpace M (10 * W + 60) := mulSpace_mono M (by omega)
    nlinarith only [h, hsq, hms]
  have hClogC := tmClog2Succ_cost D
  dsimp only [tmApproxPrepMeta, TM2Spec.weaken]
  constructor
  · have hLT : (TM2Spec.fst natEnc nat2Enc).timeOf (L, (T, n)) ≤ 60 * W := by simp only [tm2Spec_fst_timeOf]; omega
    have hTNT : (TM2Spec.snd natEnc nat2Enc).timeOf (L, (T, n)) ≤ 60 * W := by simp only [tm2Spec_snd_timeOf]; omega
    have hTT := comp_t _ (TM2Spec.fst natEnc natEnc) (L, (T, n)) hTNT (t₂ := 40 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hKT := comp_t (tmLogApprox M) tmClog2Succ (L, (T, n)) hLogT (by dsimp only [Function.comp_apply]; exact hClogC.1) (l := 16 * W) (by dsimp only [Function.comp_apply, D, k] at hInL hDL hKL ⊢; omega)
    have hDKT := pair_t _ _ (L, (T, n)) hLogT hKT (l := 16 * W) (by dsimp only [Function.comp_apply, D, k] at hInL hDL hKL ⊢; omega)
    have hTDKT := pair_t _ _ (L, (T, n)) hTT hDKT (l := 20 * W) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k] at hInL hInLp hT_W hDL hKL ⊢; omega)
    have hTDKL : (pairBitEnc natEnc (pairBitEnc natEnc natEnc) (T, (D, k))).length ≤ 10 * W := by
      rw [pairBitEnc_length, pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
    have hAll := pair_t _ _ (L, (T, n)) hLT hTDKT (l := 25 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k] at hInL hInLp hL_W hTDKL ⊢; omega)
    have hW_U : W ≤ W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by
      have : 1 ≤ mulTimeBound M (10 * W + 60) + W ^ 2 := by nlinarith only [hW10]
      exact le_trans hWleW2 (Nat.le_mul_of_pos_right _ this)
    have hr : 10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 25 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by ring
    have hr0 : 10 ^ 23 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 23 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by ring
    rw [hr]; rw [hr0] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW10, hW_U, hDL])
  · have hLS : (TM2Spec.fst natEnc nat2Enc).spaceOf (L, (T, n)) ≤ 40 * W := by simp only [tm2Spec_fst_spaceOf]; omega
    have hTNS : (TM2Spec.snd natEnc nat2Enc).spaceOf (L, (T, n)) ≤ 40 * W := by simp only [tm2Spec_snd_spaceOf]; omega
    have hTS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) (L, (T, n)) hTNS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 16 * W) (s := 100 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hKS := comp_s_flat (tmLogApprox M) tmClog2Succ (L, (T, n)) hLogS (by dsimp only [Function.comp_apply]; exact hClogC.2) (l := 16 * W) (s := 2 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2)) (by dsimp only [Function.comp_apply, D, k] at hInL hDL hKL ⊢; omega) (by nlinarith only [hW10, hWleW2]) (by nlinarith only [hW10, hWleW2, hDL])
    have hDKS := pair_s_flat _ _ (L, (T, n)) hLogS hKS (l := 16 * W) (s := 3 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2)) (by dsimp only [Function.comp_apply, D, k] at hInL hDL hKL ⊢; omega) (by nlinarith only [hW10, hWleW2]) (by nlinarith only [hW10, hWleW2])
    have hTDKS := pair_s_flat _ _ (L, (T, n)) hTS hDKS (l := 20 * W) (s := 5 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2)) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k] at hInL hInLp hT_W hDL hKL ⊢; omega) (by nlinarith only [hW10, hWleW2]) (by nlinarith only [hW10, hWleW2])
    have hTDKL : (pairBitEnc natEnc (pairBitEnc natEnc natEnc) (T, (D, k))).length ≤ 10 * W := by
      rw [pairBitEnc_length, pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
    have hAll := pair_s_flat _ _ (L, (T, n)) hLS hTDKS (l := 25 * W) (s := 10 ^ 11 * (mulSpace M (10 * W + 60) + W ^ 2)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k] at hInL hInLp hL_W hTDKL ⊢; omega) (by nlinarith only [hW10, hWleW2]) (by nlinarith only [hW10, hWleW2])
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmApproxPrepMeta

private noncomputable def tmApproxPrepQs (M : MulSpec) :
    TM2Spec nat3Enc nat2Enc
      (fun p => findCountingPrimes p.2.2 (logApprox p.1 p.2.1 p.2.2) p.1) :=
  let mL := TM2Spec.fst natEnc nat2Enc
  let mN := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mD := tmLogApprox M
  let mRaw := TM2Spec.comp (TM2Spec.pair mN (TM2Spec.pair mD mL)) (tmFindCountingPrimes M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmApproxPrepQs_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) {W : ℕ}
    (hW : max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 10 ≤ W) :
    let D := logApprox p.1 p.2.1 p.2.2
    let M₀ := countingPrimeBase p.2.2 D p.1
    (tmApproxPrepQs M).timeOf p ≤
      4 * 10 ^ 42 * (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) +
      10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ∧
    (tmApproxPrepQs M).spaceOf p ≤
      15 * 10 ^ 39 * ((12 * W) ^ 27 + mulSpace M (24 * W)) +
      10 ^ 11 * (mulSpace M (10 * W + 60) + W ^ 2) := by
  rcases p with ⟨L, ⟨T, n⟩⟩
  dsimp only at hW ⊢
  set D := logApprox L T n
  set M₀ := countingPrimeBase n D L
  set qs := findCountingPrimes n D L
  have hW10 : 10 ≤ W := by omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW10]
  have hL_W : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hT_W : (natEnc T).length ≤ W := by omega
  have hN_W : (natEnc n).length ≤ W := by omega
  have hDL : (natEnc D).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T n)
    have h2 := natEnc_length_mul_le T (Nat.log 2 n + 1)
    have h3 : Nat.log 2 n ≤ (natEnc n).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 n + 1)).length ≤ (natEnc n).length + 1 := le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [D]; omega
  have hM0L : (natEnc M₀).length ≤ 9 * W := by
    have h1 : (natEnc (2 * (D + 1))).length ≤ 3 * W := by
      have ha := natEnc_length_mul_le 2 (D + 1); have hb := natEnc_length_succ_le D
      have hc : (natEnc 2).length = 2 := by decide
      omega
    have h2 : (natEnc (Nat.sqrt (8 * n * L) + 2)).length ≤ 5 * W := by
      have h8 : (natEnc 8).length = 4 := by decide
      have ha := natEnc_length_mul_le 8 n; have hb := natEnc_length_mul_le (8 * n) L
      have hc := natEnc_length_mono (Nat.sqrt_le_self (8 * n * L))
      have hd := natEnc_length_add_le (Nat.sqrt (8 * n * L)) 2
      have h2l : (natEnc 2).length = 2 := by decide
      omega
    dsimp only [M₀, countingPrimeBase]
    rcases le_total (2 * (D + 1)) (Nat.sqrt (8 * n * L) + 2) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hQsL : (nat2Enc qs).length ≤ 32 * W := by
    rw [nat2Enc_length]; dsimp only [qs, findCountingPrimes, Prod.fst, Prod.snd]
    have haux : ∀ f c, PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux c f ≤ c + f := by
      intro f; induction f with
      | zero => intro _; simp [PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux]
      | succ f ih => intro c; dsimp only [PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux]; split_ifs; omega; have := ih (c + 1); omega
    have h1 : (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime M₀)).length ≤ 10 * W := by
      have ha := natEnc_length_mono (show PrimeFinTM2.TM2.FiniteFields.findBertrandPrime M₀ ≤ M₀ + 1 + M₀ from haux M₀ (M₀ + 1))
      have hb := natEnc_length_add_le (M₀ + 1) M₀; have hc := natEnc_length_succ_le M₀; omega
    have h2 : (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * M₀))).length ≤ 11 * W := by
      have ha := natEnc_length_mono (show PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * M₀) ≤ 2 * M₀ + 1 + 2 * M₀ from haux (2 * M₀) (2 * M₀ + 1))
      have hb := natEnc_length_add_le (2 * M₀ + 1) (2 * M₀); have hc := natEnc_length_succ_le (2 * M₀)
      have hd := natEnc_length_mul_le 2 M₀; have h2l : (natEnc 2).length = 2 := by decide
      omega
    dsimp only [M₀] at h1 h2; omega
  have hInL : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (pairBitEnc natEnc nat2Enc (L, (T, n))).length ≤ 6 * W := hInL
  have hTNL : (nat2Enc (T, n)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hTNLp : (pairBitEnc natEnc natEnc (T, n)).length ≤ 4 * W := hTNL
  have hW0_le : max L (max (natEnc T).length (natEnc n).length) + 1 ≤ W := by omega
  have hLogT : (tmLogApprox M).timeOf (L, (T, n)) ≤ 10 ^ 23 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by
    have h := tmLogApprox_timeOf_le M (L, (T, n)); dsimp only at h
    set W0 := max L (max (natEnc T).length (natEnc n).length) + 1
    have hsq : W0 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hW0_le 2
    have hm : mulTimeBound M (10 * W0 + 60) ≤ mulTimeBound M (10 * W + 60) := mulTimeBound_mono M (by omega)
    have hprod := Nat.mul_le_mul hsq (by omega : mulTimeBound M (10 * W0 + 60) + W0 ^ 2 ≤ mulTimeBound M (10 * W + 60) + W ^ 2)
    have hr1 : 10 ^ 23 * W0 ^ 2 * (mulTimeBound M (10 * W0 + 60) + W0 ^ 2) = 10 ^ 23 * (W0 ^ 2 * (mulTimeBound M (10 * W0 + 60) + W0 ^ 2)) := by ring
    have hr2 : 10 ^ 23 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 23 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by ring
    rw [hr1] at h; rw [hr2]; exact le_trans h (Nat.mul_le_mul_left _ hprod)
  have hLogS : (tmLogApprox M).spaceOf (L, (T, n)) ≤ 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2) := by
    have h := tmLogApprox_spaceOf_le M (L, (T, n)); dsimp only at h
    set W0 := max L (max (natEnc T).length (natEnc n).length) + 1
    have hsq : W0 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hW0_le 2
    have hms : mulSpace M (10 * W0 + 60) ≤ mulSpace M (10 * W + 60) := mulSpace_mono M (by omega)
    nlinarith only [h, hsq, hms]
  have hPrimesC := tmFindCountingPrimes_cost M (n, (D, L))
  dsimp only at hPrimesC
  set Wp := max (natEnc n).length (max (natEnc D).length (natEnc L).length) + 6
  have hWp_le : 3 * Wp ≤ 12 * W := by dsimp only [Wp]; omega
  have hPrimesT : (tmFindCountingPrimes M).timeOf (n, (D, L)) ≤
      10 ^ 42 * (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) := by
    have hp : (3 * Wp) ^ 27 ≤ (12 * W) ^ 27 := Nat.pow_le_pow_left hWp_le 27
    have hm : mulTimeBound M (6 * Wp) ≤ mulTimeBound M (24 * W) := mulTimeBound_mono M (by omega)
    have hprod := Nat.mul_le_mul hp (by omega : mulTimeBound M (6 * Wp) + 1 ≤ mulTimeBound M (24 * W) + 1)
    have hr1 : 10 ^ 42 * (M₀ + 1) * (3 * Wp) ^ 27 * (mulTimeBound M (6 * Wp) + 1) =
        10 ^ 42 * ((M₀ + 1) * ((3 * Wp) ^ 27 * (mulTimeBound M (6 * Wp) + 1))) := by ring
    have hr2 : 10 ^ 42 * (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) =
        10 ^ 42 * ((M₀ + 1) * ((12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1))) := by ring
    rw [hr1] at hPrimesC; rw [hr2]
    exact le_trans hPrimesC.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod))
  have hPrimesS : (tmFindCountingPrimes M).spaceOf (n, (D, L)) ≤
      10 ^ 40 * ((12 * W) ^ 27 + mulSpace M (24 * W)) := by
    have hp : (3 * Wp) ^ 27 ≤ (12 * W) ^ 27 := Nat.pow_le_pow_left hWp_le 27
    have hms : mulSpace M (6 * Wp) ≤ mulSpace M (24 * W) := mulSpace_mono M (by omega)
    exact le_trans hPrimesC.2 (Nat.mul_le_mul_left _ (by omega))
  dsimp only [tmApproxPrepQs, TM2Spec.weaken]
  constructor
  · have hLT : (TM2Spec.fst natEnc nat2Enc).timeOf (L, (T, n)) ≤ 60 * W := by simp only [tm2Spec_fst_timeOf]; omega
    have hTNT : (TM2Spec.snd natEnc nat2Enc).timeOf (L, (T, n)) ≤ 60 * W := by simp only [tm2Spec_snd_timeOf]; omega
    have hNT := comp_t _ (TM2Spec.snd natEnc natEnc) (L, (T, n)) hTNT (t₂ := 40 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hDLT := pair_t _ _ (L, (T, n)) hLogT hLT (l := 16 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D] at hInL hDL hL_W ⊢; omega)
    have hNDLT := pair_t _ _ (L, (T, n)) hNT hDLT (l := 20 * W) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D] at hInL hInLp hDL hL_W hN_W ⊢; omega)
    have hQsLp : (pairBitEnc natEnc natEnc qs).length ≤ 32 * W := hQsL
    have hNDLL : (pairBitEnc natEnc (pairBitEnc natEnc natEnc) (n, (D, L))).length ≤ 10 * W := by
      rw [pairBitEnc_length, pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
    have hNDLLp : (nat3Enc (n, (D, L))).length ≤ 10 * W := hNDLL
    have hAll := comp_t _ (tmFindCountingPrimes M) (L, (T, n)) hNDLT (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hPrimesT)
      (l := 55 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, qs] at hInL hInLp hNDLL hNDLLp hQsL hQsLp ⊢; omega)
    have hW_U : W ≤ W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by
      have : 1 ≤ mulTimeBound M (10 * W + 60) + W ^ 2 := by nlinarith only [hW10]
      exact le_trans hWleW2 (Nat.le_mul_of_pos_right _ this)
    have hP0 := Nat.zero_le ((M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1))
    have hr1 : 10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 25 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by ring
    have hr2 : 10 ^ 23 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 23 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by ring
    have hr3 : 4 * 10 ^ 42 * (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) = 4 * 10 ^ 42 * ((M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1)) := by ring
    have hr4 : 10 ^ 42 * (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) = 10 ^ 42 * ((M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1)) := by ring
    rw [hr1, hr3]; rw [hr2, hr4] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW10, hW_U, hP0])
  · have hLS : (TM2Spec.fst natEnc nat2Enc).spaceOf (L, (T, n)) ≤ 40 * W := by simp only [tm2Spec_fst_spaceOf]; omega
    have hTNS : (TM2Spec.snd natEnc nat2Enc).spaceOf (L, (T, n)) ≤ 40 * W := by simp only [tm2Spec_snd_spaceOf]; omega
    have hNS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) (L, (T, n)) hTNS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 16 * W) (s := 100 * W) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hDLS := pair_s_flat _ _ (L, (T, n)) hLogS hLS (l := 16 * W) (s := 2 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2)) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D] at hInL hDL hL_W ⊢; omega) (by nlinarith only [hW10, hWleW2]) (by nlinarith only [hW10, hWleW2])
    have hNDLS := pair_s_flat _ _ (L, (T, n)) hNS hDLS (l := 20 * W) (s := 4 * 10 ^ 10 * (mulSpace M (10 * W + 60) + W ^ 2)) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D] at hInL hInLp hDL hL_W hN_W ⊢; omega) (by nlinarith only [hW10, hWleW2]) (by nlinarith only [hW10, hWleW2])
    have hQsLp : (pairBitEnc natEnc natEnc qs).length ≤ 32 * W := hQsL
    have hNDLL : (pairBitEnc natEnc (pairBitEnc natEnc natEnc) (n, (D, L))).length ≤ 10 * W := by
      rw [pairBitEnc_length, pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
    have hNDLLp : (nat3Enc (n, (D, L))).length ≤ 10 * W := hNDLL
    have hAll := comp_s_flat _ (tmFindCountingPrimes M) (L, (T, n)) hNDLS (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hPrimesS)
      (l := 55 * W) (s := 15 * 10 ^ 39 * ((12 * W) ^ 27 + mulSpace M (24 * W)) + 10 ^ 11 * (mulSpace M (10 * W + 60) + W ^ 2))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, qs] at hInL hInLp hNDLL hNDLLp hQsL hQsLp ⊢; omega)
      (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmApproxPrepQs

private noncomputable def tmApproxPrep (M : MulSpec) :
    TM2Spec approxSiftedArgEnc (pairBitEnc modQCtxEnc nat2Enc)
      (fun a =>
        let L := a.1.1; let T := a.1.2.1; let n := a.1.2.2; let primes := a.2
        let D := logApprox L T n
        (((L, (T, (D, clog2Succ D))), (buildH L T n, primes)), findCountingPrimes n D L)) :=
  let mLTN := TM2Spec.fst nat3Enc polyEnc
  let mPr := TM2Spec.snd nat3Enc polyEnc
  let mMeta := TM2Spec.comp mLTN (tmApproxPrepMeta M)
  let mH := TM2Spec.comp mLTN (tmBuildH M)
  let mQs := TM2Spec.comp mLTN (tmApproxPrepQs M)
  let mRaw := TM2Spec.pair (TM2Spec.pair mMeta (TM2Spec.pair mH mPr)) mQs
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmApproxPrep_cost (M : MulSpec) (a : ApproxSiftedArg) :
    let L := a.1.1; let T := a.1.2.1; let n := a.1.2.2; let primes := a.2
    let D := logApprox L T n
    let M₀ := countingPrimeBase n D L
    let W := max L (max (natEnc T).length (max (natEnc n).length (maxNatEncLen primes))) + 10
    (tmApproxPrep M).timeOf a ≤
      2 * 10 ^ 43 * (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) +
      10 ^ 32 * (D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
      10 ^ 6 * (polyEnc primes).length ∧
    (tmApproxPrep M).spaceOf a ≤
      2 * 10 ^ 40 * ((12 * W) ^ 27 + mulSpace M (24 * W)) +
      2 * 10 ^ 12 * ((D + 1) * W + mulSpace M (10 * W + 60) + W ^ 2) +
      500 * (polyEnc primes).length := by
  rcases a with ⟨⟨L, ⟨T, n⟩⟩, primes⟩
  dsimp only
  set D := logApprox L T n
  set k := clog2Succ D
  set H := buildH L T n
  set M₀ := countingPrimeBase n D L
  set qs := findCountingPrimes n D L
  set W := max L (max (natEnc T).length (max (natEnc n).length (maxNatEncLen primes))) + 10
  have hW10 : 10 ≤ W := by dsimp only [W]; omega
  have hL_W : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hT_W : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hN_W : (natEnc n).length ≤ W := by dsimp only [W]; omega
  have hDL : (natEnc D).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T n)
    have h2 := natEnc_length_mul_le T (Nat.log 2 n + 1)
    have h3 : Nat.log 2 n ≤ (natEnc n).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 n + 1)).length ≤ (natEnc n).length + 1 := le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [D]; omega
  have hKL : (natEnc k).length ≤ 2 * W := le_trans (natEnc_length_le_self k) (le_trans (clog2Succ_le_natEnc_length D) hDL)
  have hHL : (polyEnc H).length ≤ 3 * ((D + 1) * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := H) (W := W)
      (fun c hc => le_trans (natEnc_length_mono (buildH_mem_le hc)) hN_W)
    rw [buildH_length] at h1
    have h2 : (D + 1) * (2 * W + 2) ≤ (D + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    linarith only [h1, h2]
  have hM0L : (natEnc M₀).length ≤ 9 * W := by
    have h1 : (natEnc (2 * (D + 1))).length ≤ 3 * W := by
      have ha := natEnc_length_mul_le 2 (D + 1); have hb := natEnc_length_succ_le D
      have hc : (natEnc 2).length = 2 := by decide
      omega
    have h2 : (natEnc (Nat.sqrt (8 * n * L) + 2)).length ≤ 5 * W := by
      have h8 : (natEnc 8).length = 4 := by decide
      have ha := natEnc_length_mul_le 8 n; have hb := natEnc_length_mul_le (8 * n) L
      have hc := natEnc_length_mono (Nat.sqrt_le_self (8 * n * L))
      have hd := natEnc_length_add_le (Nat.sqrt (8 * n * L)) 2
      have h2l : (natEnc 2).length = 2 := by decide
      omega
    dsimp only [M₀, countingPrimeBase]
    rcases le_total (2 * (D + 1)) (Nat.sqrt (8 * n * L) + 2) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hQsL : (nat2Enc qs).length ≤ 32 * W := by
    rw [nat2Enc_length]; dsimp only [qs, findCountingPrimes, Prod.fst, Prod.snd]
    have haux : ∀ f c, PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux c f ≤ c + f := by
      intro f; induction f with
      | zero => intro _; simp [PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux]
      | succ f ih => intro c; dsimp only [PrimeFinTM2.TM2.FiniteFields.findBertrandPrimeAux]; split_ifs; omega; have := ih (c + 1); omega
    have h1 : (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime M₀)).length ≤ 10 * W := by
      have ha := natEnc_length_mono (show PrimeFinTM2.TM2.FiniteFields.findBertrandPrime M₀ ≤ M₀ + 1 + M₀ from haux M₀ (M₀ + 1))
      have hb := natEnc_length_add_le (M₀ + 1) M₀; have hc := natEnc_length_succ_le M₀; omega
    have h2 : (natEnc (PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * M₀))).length ≤ 11 * W := by
      have ha := natEnc_length_mono (show PrimeFinTM2.TM2.FiniteFields.findBertrandPrime (2 * M₀) ≤ 2 * M₀ + 1 + 2 * M₀ from haux (2 * M₀) (2 * M₀ + 1))
      have hb := natEnc_length_add_le (2 * M₀ + 1) (2 * M₀); have hc := natEnc_length_succ_le (2 * M₀)
      have hd := natEnc_length_mul_le 2 M₀; have h2l : (natEnc 2).length = 2 := by decide
      omega
    dsimp only [M₀] at h1 h2; omega
  have hInL : (pairBitEnc nat3Enc polyEnc ((L, (T, n)), primes)).length ≤ 16 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hHLp : (listBitEnc natEnc H).length ≤ 3 * ((D + 1) * W) := hHL
  have hLTNL : (nat3Enc (L, (T, n))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hMetaL : (pairBitEnc natEnc nat3Enc (L, (T, (D, k)))).length ≤ 16 * W := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hW_DW : W ≤ (D + 1) * W := Nat.le_mul_of_pos_left W (by omega)
  have hListsL : (pairBitEnc (listBitEnc natEnc) polyEnc (H, primes)).length ≤ 8 * ((D + 1) * W) + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hCtxLp : (pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc (listBitEnc natEnc) polyEnc) ((L, (T, (D, k))), (H, primes))).length ≤
      45 * ((D + 1) * W) + (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hMetaC := tmApproxPrepMeta_cost M (L, (T, n)) (W := W) (by dsimp only [W]; omega)
  have hQsC := tmApproxPrepQs_cost M (L, (T, n)) (W := W) (by dsimp only [W]; omega)
  dsimp only [Prod.fst, Prod.snd] at hMetaC hQsC
  have hW0_le : max L (max (natEnc T).length (natEnc n).length) + 1 ≤ W := by dsimp only [W]; omega
  have hBuildHT : (tmBuildH M).timeOf (L, (T, n)) ≤ 10 ^ 30 * (D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by
    have h := tmBuildH_timeOf_le M (L, (T, n)); dsimp only at h
    set W0 := max L (max (natEnc T).length (natEnc n).length) + 1
    have hc : W0 ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left hW0_le 3
    have hsq : W0 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hW0_le 2
    have hm : mulTimeBound M (10 * W0 + 60) ≤ mulTimeBound M (10 * W + 60) := mulTimeBound_mono M (by omega)
    have hprod := Nat.mul_le_mul hc (by omega : mulTimeBound M (10 * W0 + 60) + W0 ^ 2 ≤ mulTimeBound M (10 * W + 60) + W ^ 2)
    have hprod2 := Nat.mul_le_mul_left (D + 1) hprod
    have hr1 : 10 ^ 30 * (D + 1) * W0 ^ 3 * (mulTimeBound M (10 * W0 + 60) + W0 ^ 2) = 10 ^ 30 * ((D + 1) * (W0 ^ 3 * (mulTimeBound M (10 * W0 + 60) + W0 ^ 2))) := by ring
    have hr2 : 10 ^ 30 * (D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 30 * ((D + 1) * (W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2))) := by ring
    rw [hr1] at h; rw [hr2]; exact le_trans h (Nat.mul_le_mul_left _ hprod2)
  have hBuildHS : (tmBuildH M).spaceOf (L, (T, n)) ≤ 10 ^ 12 * ((D + 1) * W + mulSpace M (10 * W + 60) + W ^ 2) := by
    have h := tmBuildH_spaceOf_le M (L, (T, n)); dsimp only at h
    set W0 := max L (max (natEnc T).length (natEnc n).length) + 1
    have hsq : W0 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hW0_le 2
    have hms : mulSpace M (10 * W0 + 60) ≤ mulSpace M (10 * W + 60) := mulSpace_mono M (by omega)
    have hdw : (D + 1) * W0 ≤ (D + 1) * W := Nat.mul_le_mul_left _ hW0_le
    nlinarith only [h, hsq, hms, hdw]
  set B1 := (D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2)
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW10]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW10, hWleW2]
  have hDW_B1 : (D + 1) * W ≤ B1 := by
    have h1 : W ≤ W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by
      have : 1 ≤ mulTimeBound M (10 * W + 60) + W ^ 2 := by nlinarith only [hW10]
      exact le_trans (le_trans hWleW2 hW2leW3) (Nat.le_mul_of_pos_right _ this)
    have h2 := Nat.mul_le_mul_left (D + 1) h1
    have hr : B1 = (D + 1) * (W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by dsimp only [B1]; ring
    rw [hr]; exact h2
  have hLog_B1 : W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) ≤ B1 := by
    have h1 := Nat.mul_le_mul_right (mulTimeBound M (10 * W + 60) + W ^ 2) hW2leW3
    have h2 := Nat.le_mul_of_pos_left (W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2)) (show 1 ≤ D + 1 by omega)
    have hr : B1 = (D + 1) * (W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by dsimp only [B1]; ring
    rw [hr]; exact le_trans h1 h2
  dsimp only [tmApproxPrep, TM2Spec.weaken]
  constructor
  · have hLTNT : (TM2Spec.fst nat3Enc polyEnc).timeOf ((L, (T, n)), primes) ≤ 80 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_fst_timeOf]; omega
    have hPrT : (TM2Spec.snd nat3Enc polyEnc).timeOf ((L, (T, n)), primes) ≤ 80 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_snd_timeOf]; omega
    have hMetaT := comp_t _ (tmApproxPrepMeta M) ((L, (T, n)), primes) hLTNT (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMetaC.1)
      (l := 45 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k] at hInL hLTNL hMetaL ⊢; omega)
    have hHT := comp_t _ (tmBuildH M) ((L, (T, n)), primes) hLTNT (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hBuildHT)
      (l := 30 * ((D + 1) * W) + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, H] at hInL hLTNL hHLp ⊢; omega)
    have hQsT := comp_t _ (tmApproxPrepQs M) ((L, (T, n)), primes) hLTNT (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hQsC.1)
      (l := 60 * W + (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, qs] at hInL hLTNL hQsL ⊢; omega)
    have hListsT := pair_t _ _ ((L, (T, n)), primes) hHT hPrT (l := 30 * ((D + 1) * W) + 2 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, H] at hInL hHLp ⊢; omega)
    have hCtxT := pair_t _ _ ((L, (T, n)), primes) hMetaT hListsT (l := 50 * ((D + 1) * W) + 2 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k, H] at hW_DW hInL hMetaL hListsL ⊢; omega)
    have hAll := pair_t _ _ ((L, (T, n)), primes) hCtxT hQsT (l := 100 * ((D + 1) * W) + 2 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k, H, qs] at hW_DW hInL hCtxLp hQsL ⊢; omega)
    have hP0 := Nat.zero_le ((M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1))
    have hr1 : 10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 25 * (W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by ring
    have hr2 : 4 * 10 ^ 42 * (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) = 4 * 10 ^ 42 * ((M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1)) := by ring
    have hr3 : 2 * 10 ^ 43 * (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) = 2 * 10 ^ 43 * ((M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1)) := by ring
    have hr4 : 10 ^ 30 * (D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 30 * B1 := by dsimp only [B1]; ring
    have hr5 : 10 ^ 32 * (D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) = 10 ^ 32 * B1 := by dsimp only [B1]; ring
    rw [hr3, hr5]; rw [hr1, hr2, hr4] at hAll
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hW10, hLog_B1, hDW_B1, hW_DW, hP0])
  · have hLTNS : (TM2Spec.fst nat3Enc polyEnc).spaceOf ((L, (T, n)), primes) ≤ 80 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_fst_spaceOf]; omega
    have hPrS : (TM2Spec.snd nat3Enc polyEnc).spaceOf ((L, (T, n)), primes) ≤ 80 * W + 10 * (polyEnc primes).length := by simp only [tm2Spec_snd_spaceOf]; omega
    have hMetaS := comp_s_flat _ (tmApproxPrepMeta M) ((L, (T, n)), primes) hLTNS (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hMetaC.2)
      (l := 45 * W + (polyEnc primes).length) (s := 2 * 10 ^ 11 * (mulSpace M (10 * W + 60) + W ^ 2) + 20 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k] at hInL hLTNL hMetaL ⊢; omega) (by nlinarith only [hW10, hWleW2]) (by nlinarith only [hW10, hWleW2])
    have hHS := comp_s_flat _ (tmBuildH M) ((L, (T, n)), primes) hLTNS (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hBuildHS)
      (l := 30 * ((D + 1) * W) + (polyEnc primes).length) (s := 12 * 10 ^ 11 * ((D + 1) * W + mulSpace M (10 * W + 60) + W ^ 2) + 20 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, H] at hInL hLTNL hHLp ⊢; omega) (by omega) (by omega)
    have hQsS := comp_s_flat _ (tmApproxPrepQs M) ((L, (T, n)), primes) hLTNS (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hQsC.2)
      (l := 60 * W + (polyEnc primes).length) (s := 16 * 10 ^ 39 * ((12 * W) ^ 27 + mulSpace M (24 * W)) + 2 * 10 ^ 11 * (mulSpace M (10 * W + 60) + W ^ 2) + 30 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, qs] at hInL hLTNL hQsL ⊢; omega) (by omega) (by omega)
    have hListsS := pair_s_flat _ _ ((L, (T, n)), primes) hHS hPrS (l := 30 * ((D + 1) * W) + 2 * (polyEnc primes).length)
      (s := 14 * 10 ^ 11 * ((D + 1) * W + mulSpace M (10 * W + 60) + W ^ 2) + 50 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, H] at hInL hHLp ⊢; omega) (by omega) (by omega)
    have hCtxS := pair_s_flat _ _ ((L, (T, n)), primes) hMetaS hListsS (l := 50 * ((D + 1) * W) + 2 * (polyEnc primes).length)
      (s := 16 * 10 ^ 11 * ((D + 1) * W + mulSpace M (10 * W + 60) + W ^ 2) + 120 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k, H] at hW_DW hInL hMetaL hListsL ⊢; omega) (by omega) (by omega)
    have hAll := pair_s_flat _ _ ((L, (T, n)), primes) hCtxS hQsS (l := 100 * ((D + 1) * W) + 2 * (polyEnc primes).length)
      (s := 2 * 10 ^ 40 * ((12 * W) ^ 27 + mulSpace M (24 * W)) + 2 * 10 ^ 12 * ((D + 1) * W + mulSpace M (10 * W + 60) + W ^ 2) + 500 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k, H, qs] at hW_DW hInL hCtxLp hQsL ⊢; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmApproxPrep

private noncomputable def tmApproxSiftedFromPrep (M : MulSpec) :
    TM2Spec (pairBitEnc modQCtxEnc nat2Enc) (listBitEnc intBitEnc)
      (fun s =>
        let ctx := s.1; let qs := s.2
        let C₁ := approxSiftedModQ ctx.1.1 ctx.1.2.1 ctx.1.2.2.1 ctx.1.2.2.2 ctx.2.1 ctx.2.2 qs.1
        let C₂ := approxSiftedModQ ctx.1.1 ctx.1.2.1 ctx.1.2.2.1 ctx.1.2.2.2 ctx.2.1 ctx.2.2 qs.2
        (C₁.zip C₂).map (fun r => crtSigned qs.1 qs.2 r.1 r.2)) :=
  let mCtx := TM2Spec.fst modQCtxEnc nat2Enc
  let mQs := TM2Spec.snd modQCtxEnc nat2Enc
  let mQ1 := TM2Spec.comp mQs (TM2Spec.fst natEnc natEnc)
  let mQ2 := TM2Spec.comp mQs (TM2Spec.snd natEnc natEnc)
  let mC1 := TM2Spec.comp (TM2Spec.pair mCtx mQ1) (tmApproxModQ M)
  let mC2 := TM2Spec.comp (TM2Spec.pair mCtx mQ2) (tmApproxModQ M)
  let mRaw := TM2Spec.comp (TM2Spec.pair mQs (TM2Spec.pair mC1 mC2)) (tmApproxCrtList M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmApproxSiftedFromPrep_cost (M : MulSpec) (s : ModQCtx × (ℕ × ℕ))
    (hq1 : 1 ≤ s.2.1) (hq2 : 1 ≤ s.2.2)
    (hDk : s.1.1.2.2.1 + 1 ≤ 2 ^ s.1.1.2.2.2) (hk2 : 2 ^ s.1.1.2.2.2 ≤ 2 * (s.1.1.2.2.1 + 1))
    (hHlen : s.1.2.1.length = s.1.1.2.2.1 + 1)
    {W : ℕ}
    (hW_ge : max s.1.1.1 (max (natEnc s.1.1.2.1).length (max (natEnc s.1.1.2.2.1).length
      (max (max (natEnc s.2.1).length (natEnc s.2.2).length) (maxNatEncLen s.1.2.2)))) + 10 ≤ W)
    (hHB : ∀ c ∈ s.1.2.1, (natEnc c).length ≤ W)
    (hHB_lo : ∀ c ∈ s.1.2.1, (natEnc c).length ≤
      max s.1.1.1 (max (natEnc s.1.1.2.1).length (max (natEnc s.1.1.2.2.1).length (max (natEnc s.2.1).length (maxNatEncLen s.1.2.2)))) + 8)
    (hHB_hi : ∀ c ∈ s.1.2.1, (natEnc c).length ≤
      max s.1.1.1 (max (natEnc s.1.1.2.1).length (max (natEnc s.1.1.2.2.1).length (max (natEnc s.2.2).length (maxNatEncLen s.1.2.2)))) + 8) :
    let L := s.1.1.1; let T := s.1.1.2.1; let D := s.1.1.2.2.1; let k := s.1.1.2.2.2
    let primes := s.1.2.2
    let K := D + 1 + (primes.map (fun pr => if logApprox L T pr = 0 then 0 else D / logApprox L T pr)).sum
    let N := 2 ^ k + 1
    let B := 24 * W
    (tmApproxSiftedFromPrep M).timeOf s ≤
      2 * 10 ^ 36 *
        ((primes.length + 1) * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
         K * (W * mulTimeBound M (10 * W + 60) + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) +
         (k + 1) ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length)) ∧
    (tmApproxSiftedFromPrep M).spaceOf s ≤
      10 ^ 4 * mulSpace M (2 * N * B) +
      5 * 10 ^ 12 * (mulSpace M (10 * W + 60) + W ^ 2) +
      5 * 10 ^ 12 * (N * B + K * W) + 2000 * (polyEnc primes).length := by
  rcases s with ⟨⟨⟨L, ⟨T, ⟨D, k⟩⟩⟩, ⟨H, primes⟩⟩, ⟨q₁, q₂⟩⟩
  dsimp only at hq1 hq2 hDk hk2 hHlen hW_ge hHB hHB_lo hHB_hi ⊢
  set K := D + 1 + (primes.map (fun pr => if logApprox L T pr = 0 then 0 else D / logApprox L T pr)).sum
  set N := 2 ^ k + 1
  set B := 24 * W
  set M_lp := mulTimeBound M (10 * W + 60)
  set MS_lp := mulSpace M (10 * W + 60)
  set M_big := mulTimeBound M (2 * N * B)
  set MS_big := mulSpace M (2 * N * B)
  set U := (primes.length + 1) * W ^ 2 * (M_lp + W ^ 2) +
    K * (W * M_lp + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) +
    (k + 1) ^ 2 * (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length)
  set C₁ := approxSiftedModQ L T D k H primes q₁
  set C₂ := approxSiftedModQ L T D k H primes q₂
  set out := (C₁.zip C₂).map (fun r => crtSigned q₁ q₂ r.1 r.2)
  have hW10 : 10 ≤ W := by omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW10]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW10, hWleW2]
  have hL_W : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by omega)
  have hT_W : (natEnc T).length ≤ W := by omega
  have hD_W : (natEnc D).length ≤ W := by omega
  have hQ1_W : (natEnc q₁).length ≤ W := by omega
  have hQ2_W : (natEnc q₂).length ≤ W := by omega
  have hPowL : (natEnc (2 ^ k)).length ≤ W := by
    have h1 := natEnc_length_mono hk2
    have h2 := natEnc_length_mul_le 2 (D + 1)
    have h3 : (natEnc 2).length = 2 := by decide
    have h4 := natEnc_length_succ_le D
    omega
  have hK_W : (natEnc k).length ≤ W := le_trans (natEnc_length_mono (le_of_lt Nat.lt_two_pow_self)) hPowL
  have hB80 : 80 ≤ B := by dsimp only [B]; omega
  have hN2 : 2 ≤ N := by dsimp only [N]; have := Nat.one_le_pow k 2 (by omega); omega
  have hD1_N : D + 1 ≤ N := by dsimp only [N]; omega
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hW_KW : W ≤ K * W := Nat.le_mul_of_pos_left W hK1
  have hD1W_KW : (D + 1) * W ≤ K * W := Nat.mul_le_mul_right W (by dsimp only [K]; omega)
  have hHL : (polyEnc H).length ≤ 3 * (K * W) := by
    have h1 := listBitEnc_length_le_mul natEnc hHB
    rw [hHlen] at h1
    have h2 : (D + 1) * (2 * W + 2) ≤ (D + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    linarith only [h1, h2, hD1W_KW]
  have hCtxL : (modQCtxEnc ((L, (T, (D, k))), (H, primes))).length ≤ 40 * (K * W) + (polyEnc primes).length := by
    rw [pairBitEnc_length, pairBitEnc_length, nat3Enc_length, pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hQsL : (nat2Enc (q₁, q₂)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hQsLp : (pairBitEnc natEnc natEnc (q₁, q₂)).length ≤ 4 * W := hQsL
  have hInL : (pairBitEnc modQCtxEnc nat2Enc (((L, (T, (D, k))), (H, primes)), (q₁, q₂))).length ≤
      90 * (K * W) + 2 * (polyEnc primes).length := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hC1L : (polyEnc C₁).length ≤ 3 * (K * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := C₁) (W := W) (fun c hc =>
      le_trans (natEnc_length_mono (le_of_lt (approxSiftedModQ_mem_lt hq1 hc))) hQ1_W)
    rw [approxSiftedModQ_length] at h1
    have h2 : (D + 1) * (2 * W + 2) ≤ (D + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    linarith only [h1, h2, hD1W_KW]
  have hC2L : (polyEnc C₂).length ≤ 3 * (K * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := C₂) (W := W) (fun c hc =>
      le_trans (natEnc_length_mono (le_of_lt (approxSiftedModQ_mem_lt hq2 hc))) hQ2_W)
    rw [approxSiftedModQ_length] at h1
    have h2 : (D + 1) * (2 * W + 2) ≤ (D + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    linarith only [h1, h2, hD1W_KW]
  have hOutL : (listBitEnc intBitEnc out).length ≤ 6 * (K * W) := by
    have h1 := listBitEnc_length_le_mul intBitEnc (xs := out) (W := 2 * W) (fun z hz => by
      rcases List.mem_map.mp hz with ⟨r, _, rfl⟩
      rw [intBitEnc_length]
      have ha := natEnc_length_mono (crtSigned_natAbs_le q₁ q₂ r.1 r.2)
      have hb := natEnc_length_mul_le q₁ q₂; omega)
    have hlen : out.length ≤ D + 1 := by
      dsimp only [out]; rw [List.length_map, List.length_zip, approxSiftedModQ_length, approxSiftedModQ_length]; omega
    have h2 : out.length * (2 * (2 * W) + 2) ≤ (D + 1) * (6 * W) := Nat.mul_le_mul hlen (by omega)
    linarith only [h1, h2, hD1W_KW]
  -- Helper to lift `tmApproxModQ_cost` for any `q ∈ {q₁, q₂}`
  have hModQ_lift : ∀ (q : ℕ), 1 ≤ q → (natEnc q).length + 8 ≤ W →
      (∀ c ∈ H, (natEnc c).length ≤ max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (maxNatEncLen primes)))) + 8) →
      (tmApproxModQ M).timeOf (((L, (T, (D, k))), (H, primes)), q) ≤ 2 * 10 ^ 34 * U ∧
      (tmApproxModQ M).spaceOf (((L, (T, (D, k))), (H, primes)), q) ≤
        4 * 10 ^ 3 * MS_big + 2 * 10 ^ 12 * (MS_lp + W ^ 2) + 2 * 10 ^ 12 * (N * B + K * W) + 1000 * (polyEnc primes).length := by
    intro q hq hqW hHBq
    have hC := tmApproxModQ_cost M (((L, (T, (D, k))), (H, primes)), q) hq hDk hk2 hHlen hHBq le_rfl
    dsimp only [Prod.fst, Prod.snd] at hC
    set Wq := max L (max (natEnc T).length (max (natEnc D).length (max (natEnc q).length (maxNatEncLen primes)))) + 8
    set Bq := 2 * kroneckerStride q (2 ^ k)
    have hWq_W : Wq ≤ W := by dsimp only [Wq]; omega
    have hBq_B : Bq ≤ B := by dsimp only [Bq, B, kroneckerStride]; omega
    have hKeq : D + 1 + (primes.map (fun pr => if logApprox L T pr = 0 ∨ q = 0 then 0 else D / logApprox L T pr)).sum = K := by
      dsimp only [K]; congr 1; congr 1; apply List.map_congr_left; intro pr _
      have hq0 : q ≠ 0 := by omega
      simp [hq0]
    rw [hKeq] at hC
    constructor
    · have h1 : (primes.length + 1) * Wq ^ 2 * (mulTimeBound M (10 * Wq + 60) + Wq ^ 2) ≤
          (primes.length + 1) * W ^ 2 * (M_lp + W ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWq_W 2))
          (Nat.add_le_add (mulTimeBound_mono M (by omega)) (Nat.pow_le_pow_left hWq_W 2))
      have h2 : K * (Wq * mulTimeBound M (10 * Wq + 60) + Wq ^ 3 + Wq * (Nat.log 2 (K + 1) + 2)) ≤
          K * (W * M_lp + W ^ 3 + W * (Nat.log 2 (K + 1) + 2)) :=
        Nat.mul_le_mul_left K (Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul hWq_W (mulTimeBound_mono M (by omega))) (Nat.pow_le_pow_left hWq_W 3))
          (Nat.mul_le_mul_right _ hWq_W))
      have h3 : (k + 1) ^ 2 * (mulTimeBound M (2 * N * Bq) + N * (Bq * mulTimeBound M (2 * Bq) + Bq ^ 3) + (polyEnc primes).length) ≤
          (k + 1) ^ 2 * (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add
          (mulTimeBound_mono M (Nat.mul_le_mul_left (2 * N) hBq_B))
          (Nat.mul_le_mul_left N (Nat.add_le_add (Nat.mul_le_mul hBq_B (mulTimeBound_mono M (by omega))) (Nat.pow_le_pow_left hBq_B 3)))) _)
      exact le_trans hC.1 (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add h1 h2) h3))
    · have hms1 : mulSpace M (2 * N * Bq) ≤ MS_big := mulSpace_mono M (Nat.mul_le_mul_left (2 * N) hBq_B)
      have hms2 : mulSpace M (10 * Wq + 60) ≤ MS_lp := mulSpace_mono M (by omega)
      have hsq : Wq ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWq_W 2
      have hnb : N * Bq ≤ N * B := Nat.mul_le_mul_left N hBq_B
      have hkw : K * Wq ≤ K * W := Nat.mul_le_mul_left K hWq_W
      have hC2 := hC.2
      dsimp only [N, Bq, Wq, K, MS_big, MS_lp] at hC2 hms1 hms2 hsq hnb hkw ⊢
      linarith only [hC2, hms1, hms2, hsq, hnb, hkw]
  have hM1 := hModQ_lift q₁ hq1 (by omega) hHB_lo
  have hM2 := hModQ_lift q₂ hq2 (by omega) hHB_hi
  have hCrtC := tmApproxCrtList_cost M ((q₁, q₂), (C₁, C₂)) (W := 3 * W)
    (by dsimp only [Prod.fst, Prod.snd]; omega)
    (fun c hc => le_trans (natEnc_length_mono (le_of_lt (approxSiftedModQ_mem_lt hq1 hc))) (by omega))
    (fun c hc => le_trans (natEnc_length_mono (le_of_lt (approxSiftedModQ_mem_lt hq2 hc))) (by omega))
  dsimp only [Prod.fst, Prod.snd] at hCrtC
  have hCrtLen : max C₁.length C₂.length + 1 = D + 2 := by simp [C₁, C₂, approxSiftedModQ_length]
  rw [hCrtLen] at hCrtC
  have h16_2B : 16 * (3 * W) ≤ 2 * B := by dsimp only [B]; omega
  have h16_2NB : 16 * (3 * W) ≤ 2 * N * B := le_trans h16_2B (Nat.mul_le_mul_right B (by omega))
  have hCrtT : (tmApproxCrtList M).timeOf ((q₁, q₂), (C₁, C₂)) ≤ 10 ^ 27 * U := by
    have hD2_N : D + 2 ≤ 2 * N := by omega
    have h3W_B : 3 * W ≤ B := by dsimp only [B]; omega
    have hm : mulTimeBound M (16 * (3 * W)) ≤ mulTimeBound M (2 * B) := mulTimeBound_mono M h16_2B
    have h1 : 3 * W * mulTimeBound M (16 * (3 * W)) + (3 * W) ^ 3 ≤ B * mulTimeBound M (2 * B) + B ^ 3 :=
      Nat.add_le_add (Nat.mul_le_mul h3W_B hm) (Nat.pow_le_pow_left h3W_B 3)
    have h2 : (D + 2) * (3 * W * mulTimeBound M (16 * (3 * W)) + (3 * W) ^ 3) ≤
        2 * (N * (B * mulTimeBound M (2 * B) + B ^ 3)) := by
      have ha := Nat.mul_le_mul hD2_N h1; linarith only [ha]
    have h3 : N * (B * mulTimeBound M (2 * B) + B ^ 3) ≤ U := by
      have h1' : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
      have h2' := Nat.le_mul_of_pos_left (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) h1'
      dsimp only [U]; omega
    have hr : 10 ^ 26 * (D + 2) * (3 * W * mulTimeBound M (16 * (3 * W)) + (3 * W) ^ 3) =
        10 ^ 26 * ((D + 2) * (3 * W * mulTimeBound M (16 * (3 * W)) + (3 * W) ^ 3)) := by ring
    rw [hr] at hCrtC
    nlinarith only [hCrtC.1, h2, h3]
  have hCrtS : (tmApproxCrtList M).spaceOf ((q₁, q₂), (C₁, C₂)) ≤ 300 * MS_big + 2 * 10 ^ 9 * (K * W) := by
    have hms : mulSpace M (16 * (3 * W)) ≤ MS_big := mulSpace_mono M h16_2NB
    have h1 : (D + 2) * (3 * W) ≤ 6 * (K * W) := by
      have ha : D + 2 ≤ 2 * (D + 1) := by omega
      have hb := Nat.mul_le_mul_right (3 * W) ha
      linarith only [hb, hD1W_KW]
    nlinarith only [hCrtC.2, hms, h1]
  have hKW_U : K * W ≤ U := by
    have : W ≤ W * M_lp + W ^ 3 + W * (Nat.log 2 (K + 1) + 2) := by nlinarith only [hW10, hWleW2, hW2leW3]
    have := Nat.mul_le_mul_left K this; dsimp only [U]; omega
  have hPr_U : (polyEnc primes).length ≤ U := by
    have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
    have h2 := Nat.le_mul_of_pos_left (M_big + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) h1
    dsimp only [U]; omega
  dsimp only [tmApproxSiftedFromPrep, TM2Spec.weaken]
  constructor
  · have hCtxT : (TM2Spec.fst modQCtxEnc nat2Enc).timeOf (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) ≤ 200 * (K * W) + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hQsT : (TM2Spec.snd modQCtxEnc nat2Enc).timeOf (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) ≤ 200 * (K * W) + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hQ1T := comp_t _ (TM2Spec.fst natEnc natEnc) (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hQsT (t₂ := 50 * W) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 120 * (K * W) + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hQ2T := comp_t _ (TM2Spec.snd natEnc natEnc) (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hQsT (t₂ := 50 * W) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 120 * (K * W) + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega)
    have hC1T := comp_t _ (tmApproxModQ M) (((L, (T, (D, k))), (H, primes)), (q₁, q₂))
      (pair_t _ _ (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hCtxT hQ1T (l := 150 * (K * W) + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hM1.1)
      (l := 200 * (K * W) + 6 * (polyEnc primes).length)
      (by rw [pairBitEnc_length modQCtxEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, C₁] at hInL hCtxL hQ1_W hC1L ⊢; omega)
    have hC2T := comp_t _ (tmApproxModQ M) (((L, (T, (D, k))), (H, primes)), (q₁, q₂))
      (pair_t _ _ (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hCtxT hQ2T (l := 150 * (K * W) + 4 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hM2.1)
      (l := 200 * (K * W) + 6 * (polyEnc primes).length)
      (by rw [pairBitEnc_length modQCtxEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, C₂] at hInL hCtxL hQ2_W hC2L ⊢; omega)
    have hPairCT := pair_t _ _ (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hC1T hC2T (l := 120 * (K * W) + 4 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, C₁, C₂] at hInL hC1L hC2L ⊢; omega)
    have hCrtInT := pair_t _ _ (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hQsT hPairCT (l := 120 * (K * W) + 4 * (polyEnc primes).length)
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, C₁, C₂] at hInL hQsL hC1L hC2L ⊢; omega)
    have hAll := comp_t _ (tmApproxCrtList M) (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hCrtInT
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hCrtT)
      (l := 140 * (K * W) + 4 * (polyEnc primes).length)
      (by rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), pairBitEnc_length polyEnc polyEnc]
          dsimp only [Prod.fst, Prod.snd, Function.comp_apply, C₁, C₂, out] at hInL hQsL hC1L hC2L hOutL ⊢; omega)
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hKW_U, hPr_U, hW_KW])
  · have hCtxS : (TM2Spec.fst modQCtxEnc nat2Enc).spaceOf (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) ≤ 250 * (K * W) + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hQsS : (TM2Spec.snd modQCtxEnc nat2Enc).spaceOf (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) ≤ 250 * (K * W) + 10 * (polyEnc primes).length := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hQ1S := comp_s_flat _ (TM2Spec.fst natEnc natEnc) (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hQsS (s₂ := 40 * W) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 120 * (K * W) + 4 * (polyEnc primes).length) (s := 600 * (K * W) + 20 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hQ2S := comp_s_flat _ (TM2Spec.snd natEnc natEnc) (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hQsS (s₂ := 40 * W) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 120 * (K * W) + 4 * (polyEnc primes).length) (s := 600 * (K * W) + 20 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega)
    have hC1S := comp_s_flat _ (tmApproxModQ M) (((L, (T, (D, k))), (H, primes)), (q₁, q₂))
      (pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hCtxS hQ1S (l := 150 * (K * W) + 4 * (polyEnc primes).length) (s := 1400 * (K * W) + 40 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hM1.2)
      (l := 200 * (K * W) + 6 * (polyEnc primes).length)
      (s := 5 * 10 ^ 3 * MS_big + 25 * 10 ^ 11 * (MS_lp + W ^ 2) + 25 * 10 ^ 11 * (N * B + K * W) + 1200 * (polyEnc primes).length)
      (by rw [pairBitEnc_length modQCtxEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, C₁] at hInL hCtxL hQ1_W hC1L ⊢; omega) (by omega) (by omega)
    have hC2S := comp_s_flat _ (tmApproxModQ M) (((L, (T, (D, k))), (H, primes)), (q₁, q₂))
      (pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hCtxS hQ2S (l := 150 * (K * W) + 4 * (polyEnc primes).length) (s := 1400 * (K * W) + 40 * (polyEnc primes).length) (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; omega) (by omega) (by omega))
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hM2.2)
      (l := 200 * (K * W) + 6 * (polyEnc primes).length)
      (s := 5 * 10 ^ 3 * MS_big + 25 * 10 ^ 11 * (MS_lp + W ^ 2) + 25 * 10 ^ 11 * (N * B + K * W) + 1200 * (polyEnc primes).length)
      (by rw [pairBitEnc_length modQCtxEnc natEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, C₂] at hInL hCtxL hQ2_W hC2L ⊢; omega) (by omega) (by omega)
    have hPairCS := pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hC1S hC2S
      (l := 120 * (K * W) + 4 * (polyEnc primes).length)
      (s := 6 * 10 ^ 3 * MS_big + 3 * 10 ^ 12 * (MS_lp + W ^ 2) + 3 * 10 ^ 12 * (N * B + K * W) + 1400 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, C₁, C₂] at hInL hC1L hC2L ⊢; omega) (by omega) (by omega)
    have hCrtInS := pair_s_flat _ _ (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hQsS hPairCS
      (l := 120 * (K * W) + 4 * (polyEnc primes).length)
      (s := 7 * 10 ^ 3 * MS_big + 4 * 10 ^ 12 * (MS_lp + W ^ 2) + 4 * 10 ^ 12 * (N * B + K * W) + 1600 * (polyEnc primes).length)
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [Prod.fst, Prod.snd, Function.comp_apply, C₁, C₂] at hInL hQsL hC1L hC2L ⊢; omega) (by omega) (by omega)
    have hAll := comp_s_flat _ (tmApproxCrtList M) (((L, (T, (D, k))), (H, primes)), (q₁, q₂)) hCrtInS
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hCrtS)
      (l := 140 * (K * W) + 4 * (polyEnc primes).length)
      (s := 10 ^ 4 * MS_big + 5 * 10 ^ 12 * (MS_lp + W ^ 2) + 5 * 10 ^ 12 * (N * B + K * W) + 2000 * (polyEnc primes).length)
      (by rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), pairBitEnc_length polyEnc polyEnc]
          dsimp only [Prod.fst, Prod.snd, Function.comp_apply, C₁, C₂, out] at hInL hQsL hC1L hC2L hOutL ⊢; omega) (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmApproxSiftedFromPrep

private noncomputable def tmApproxSiftedRaw (M : MulSpec) :=
  TM2Spec.comp (tmApproxPrep M) (tmApproxSiftedFromPrep M)

private lemma approxSiftedRaw_eq (a : ApproxSiftedArg) :
    (let s :=
        (((a.1.1, (a.1.2.1, (logApprox a.1.1 a.1.2.1 a.1.2.2, clog2Succ (logApprox a.1.1 a.1.2.1 a.1.2.2)))),
          (buildH a.1.1 a.1.2.1 a.1.2.2, a.2)), findCountingPrimes a.1.2.2 (logApprox a.1.1 a.1.2.1 a.1.2.2) a.1.1)
      let ctx := s.1; let qs := s.2
      let C₁ := approxSiftedModQ ctx.1.1 ctx.1.2.1 ctx.1.2.2.1 ctx.1.2.2.2 ctx.2.1 ctx.2.2 qs.1
      let C₂ := approxSiftedModQ ctx.1.1 ctx.1.2.1 ctx.1.2.2.1 ctx.1.2.2.2 ctx.2.1 ctx.2.2 qs.2
      (C₁.zip C₂).map (fun r => crtSigned qs.1 qs.2 r.1 r.2)) =
    approxSiftedCountsList a.1.1 a.1.2.1 a.1.2.2 a.2 := by
  rfl

/-- **Top-Level Machine (`tmApproxSiftedCounts`)**: computes the exact approximate sifted count list
`((L, (T, n)), primes) ↦ approxSiftedCountsList L T n primes` on `FinTM2`. -/
noncomputable def tmApproxSiftedCounts (M : MulSpec) :
    TM2Spec approxSiftedArgEnc (listBitEnc intBitEnc)
      (fun a => approxSiftedCountsList a.1.1 a.1.2.1 a.1.2.2 a.2) :=
  (tmApproxSiftedRaw M).weaken approxSiftedRaw_eq
    (tmApproxSiftedRaw M).timeOf (tmApproxSiftedRaw M).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma sum_map_le_length_mul {α : Type} (xs : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- **Top-Level Time & Space Bound for `tmApproxSiftedCounts M`** (valid for any `n ≥ 1`,
`(natEnc n).length + 1 ≤ L`, `1 ≤ T`, and `primes` with every element `≥ 2`). -/
theorem tmApproxSiftedCounts_cost (M : MulSpec) (a : ApproxSiftedArg)
    (hn : 1 ≤ a.1.2.2) (hL : (natEnc a.1.2.2).length + 1 ≤ a.1.1)
    (hT1 : 1 ≤ a.1.2.1) (hPr2 : ∀ p ∈ a.2, 2 ≤ p) :
    let L := a.1.1; let T := a.1.2.1; let n := a.1.2.2; let primes := a.2
    let D := logApprox L T n
    let M₀ := countingPrimeBase n D L
    let W := max L (max (natEnc T).length (max (natEnc n).length (maxNatEncLen primes))) + 10
    let Wbig := 12 * W
    let K := D + 1 + primes.length * W
    let N := 2 * (D + 1) + 1
    let B := 24 * Wbig
    (tmApproxSiftedCounts M).timeOf a ≤
      10 ^ 44 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) +
      10 ^ 37 *
        ((D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
         (primes.length + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
         K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) +
         Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length)) ∧
    (tmApproxSiftedCounts M).spaceOf a ≤
      3 * 10 ^ 40 * (Wbig ^ 27 + mulSpace M (2 * Wbig)) +
      2 * 10 ^ 4 * mulSpace M (2 * N * B) +
      10 ^ 13 * (mulSpace M (10 * Wbig + 60) + Wbig ^ 2) +
      10 ^ 13 * (N * B + K * Wbig) + 5000 * (polyEnc primes).length := by
  rcases a with ⟨⟨L, ⟨T, n⟩⟩, primes⟩
  dsimp only at hn hL hT1 hPr2 ⊢
  set D := logApprox L T n
  set k := clog2Succ D
  set H := buildH L T n
  set M₀ := countingPrimeBase n D L
  set qs := findCountingPrimes n D L
  set W := max L (max (natEnc T).length (max (natEnc n).length (maxNatEncLen primes))) + 10
  set Wbig := 12 * W
  set K := D + 1 + primes.length * W
  set Kraw := D + 1 + (primes.map (fun pr => if logApprox L T pr = 0 then 0 else D / logApprox L T pr)).sum
  set N := 2 * (D + 1) + 1
  set N0 := 2 ^ k + 1
  set B := 24 * Wbig
  have hW10 : 10 ≤ W := by dsimp only [W]; omega
  have hWbig120 : 120 ≤ Wbig := by dsimp only [Wbig]; omega
  have hL_W : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hT_W : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hN_W : (natEnc n).length ≤ W := by dsimp only [W]; omega
  have hDL : (natEnc D).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T n)
    have h2 := natEnc_length_mul_le T (Nat.log 2 n + 1)
    have h3 : Nat.log 2 n ≤ (natEnc n).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 n + 1)).length ≤ (natEnc n).length + 1 := le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [D]; omega
  have hk_Wbig : k + 1 ≤ Wbig := by
    have h1 := clog2Succ_le_natEnc_length D
    dsimp only [k, Wbig]; omega
  have hDk : D + 1 ≤ 2 ^ k := le_two_pow_clog2Succ D
  have hk2 : 2 ^ k ≤ 2 * (D + 1) := two_pow_clog2Succ_le D
  have hN0_N : N0 ≤ N := by dsimp only [N0, N]; omega
  have hKraw_K : Kraw ≤ K := by
    have hsum_le : (primes.map (fun pr => if logApprox L T pr = 0 then 0 else D / logApprox L T pr)).sum ≤ primes.length * W := by
      refine sum_map_le_length_mul primes _ W (fun pr hpr => ?_)
      split_ifs
      · omega
      · have hgeT : T ≤ logApprox L T pr := logApprox_ge_T_of_ge_two L T pr (hPr2 pr hpr)
        have hDle : D ≤ T * (Nat.log 2 n + 1) := logApprox_le_T_mul_log2_succ L T n
        have h1 : D / logApprox L T pr ≤ D / T := Nat.div_le_div_left hgeT (by omega)
        have h2 : D / T ≤ (T * (Nat.log 2 n + 1)) / T := Nat.div_le_div_right hDle
        rw [Nat.mul_div_cancel_left _ (by omega)] at h2
        have h3 : Nat.log 2 n ≤ (natEnc n).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
        omega
    dsimp only [Kraw, K]; omega
  have hspec := findCountingPrimes_spec (D := D) hn hL
  dsimp only at hspec
  have hq1_1 : 1 ≤ qs.1 := hspec.1.one_lt.le
  have hq2_1 : 1 ≤ qs.2 := hspec.2.1.one_lt.le
  have hM0L : (natEnc M₀).length ≤ 9 * W := by
    have h1 : (natEnc (2 * (D + 1))).length ≤ 3 * W := by
      have ha := natEnc_length_mul_le 2 (D + 1); have hb := natEnc_length_succ_le D
      have hc : (natEnc 2).length = 2 := by decide
      omega
    have h2 : (natEnc (Nat.sqrt (8 * n * L) + 2)).length ≤ 5 * W := by
      have h8 : (natEnc 8).length = 4 := by decide
      have ha := natEnc_length_mul_le 8 n; have hb := natEnc_length_mul_le (8 * n) L
      have hc := natEnc_length_mono (Nat.sqrt_le_self (8 * n * L))
      have hd := natEnc_length_add_le (Nat.sqrt (8 * n * L)) 2
      have h2l : (natEnc 2).length = 2 := by decide
      omega
    dsimp only [M₀, countingPrimeBase]
    rcases le_total (2 * (D + 1)) (Nat.sqrt (8 * n * L) + 2) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hQ1L : (natEnc qs.1).length ≤ 10 * W := by
    have h1 : (natEnc qs.1).length ≤ (natEnc (2 * M₀)).length := natEnc_length_mono hspec.2.2.2.1
    have h2 := natEnc_length_mul_le 2 M₀
    have h2l : (natEnc 2).length = 2 := by decide
    omega
  have hQ2L : (natEnc qs.2).length ≤ 11 * W := by
    have h1 : (natEnc qs.2).length ≤ (natEnc (4 * M₀)).length := natEnc_length_mono hspec.2.2.2.2.2.1
    have h2 := natEnc_length_mul_le 4 M₀
    have h4l : (natEnc 4).length = 3 := by decide
    omega
  have hWge : max L (max (natEnc T).length (max (natEnc D).length
      (max (max (natEnc qs.1).length (natEnc qs.2).length) (maxNatEncLen primes)))) + 10 ≤ Wbig := by
    dsimp only [Wbig, W] at hDL hQ1L hQ2L ⊢; omega
  have hHB : ∀ c ∈ H, (natEnc c).length ≤ W := fun c hc => le_trans (natEnc_length_mono (buildH_mem_le hc)) hN_W
  have hHB_lo : ∀ c ∈ H, (natEnc c).length ≤ max L (max (natEnc T).length (max (natEnc D).length (max (natEnc qs.1).length (maxNatEncLen primes)))) + 8 := by
    intro c hc; have := hHB c hc; have := le_trans (natEnc_length_mono (buildH_mem_le hc)) (by omega : (natEnc n).length ≤ L); omega
  have hHB_hi : ∀ c ∈ H, (natEnc c).length ≤ max L (max (natEnc T).length (max (natEnc D).length (max (natEnc qs.2).length (maxNatEncLen primes)))) + 8 := by
    intro c hc; have := le_trans (natEnc_length_mono (buildH_mem_le hc)) (by omega : (natEnc n).length ≤ L); omega
  have hPrepC := tmApproxPrep_cost M ((L, (T, n)), primes)
  dsimp only [Prod.fst, Prod.snd] at hPrepC
  have hFromC := tmApproxSiftedFromPrep_cost M (((L, (T, (D, k))), (H, primes)), qs)
    hq1_1 hq2_1 hDk hk2 (buildH_length L T n) hWge (fun c hc => le_trans (hHB c hc) (by dsimp only [Wbig]; omega)) hHB_lo hHB_hi
  dsimp only [Prod.fst, Prod.snd] at hFromC
  -- Length bounds for outer composition:
  have hInL : (pairBitEnc nat3Enc polyEnc ((L, (T, n)), primes)).length ≤ 16 * W + (polyEnc primes).length := by
    rw [pairBitEnc_length, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hInLp : (approxSiftedArgEnc ((L, (T, n)), primes)).length ≤ 16 * W + (polyEnc primes).length := hInL
  have hHL : (polyEnc H).length ≤ 3 * ((D + 1) * W) := by
    have h1 := listBitEnc_length_le_mul natEnc hHB
    rw [buildH_length] at h1
    have h2 : (D + 1) * (2 * W + 2) ≤ (D + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    linarith only [h1, h2]
  have hKL : (natEnc k).length ≤ 2 * W := le_trans (natEnc_length_le_self k) (le_trans (clog2Succ_le_natEnc_length D) hDL)
  have hMidL : (pairBitEnc modQCtxEnc nat2Enc (((L, (T, (D, k))), (H, primes)), qs)).length ≤
      120 * ((D + 1) * W) + 2 * (polyEnc primes).length := by
    have hW_DW : W ≤ (D + 1) * W := Nat.le_mul_of_pos_left W (by omega)
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, nat3Enc_length, pairBitEnc_length, nat2Enc_length]
    dsimp only [Prod.fst, Prod.snd]; omega
  have hOutL : (listBitEnc intBitEnc (approxSiftedCountsList L T n primes)).length ≤ 6 * ((D + 1) * Wbig) := by
    have h1 := listBitEnc_length_le_mul intBitEnc (xs := approxSiftedCountsList L T n primes) (W := 2 * Wbig) (fun z hz => by
      dsimp only [approxSiftedCountsList] at hz
      rcases List.mem_map.mp hz with ⟨r, _, rfl⟩
      rw [intBitEnc_length]
      have ha := natEnc_length_mono (crtSigned_natAbs_le qs.1 qs.2 r.1 r.2)
      have hb := natEnc_length_mul_le qs.1 qs.2
      dsimp only [D, qs, Wbig] at ha hb hQ1L hQ2L ⊢; omega)
    rw [approxSiftedCountsList_length] at h1
    have h2 : (D + 1) * (2 * (2 * Wbig) + 2) ≤ (D + 1) * (6 * Wbig) := Nat.mul_le_mul_left _ (by omega)
    linarith only [h1, h2]
  set T1 := (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1)
  set T2 := (D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
    (primes.length + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
    K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) +
    Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length)
  have hPrepT : (tmApproxPrep M).timeOf ((L, (T, n)), primes) ≤ 2 * 10 ^ 43 * T1 + 2 * 10 ^ 32 * T2 := by
    have h1 : (D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) ≤
        (D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) := by
      have ha : W ^ 3 ≤ Wbig ^ 3 := Nat.pow_le_pow_left (by dsimp only [Wbig]; omega) 3
      have hb : mulTimeBound M (10 * W + 60) + W ^ 2 ≤ mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2 :=
        Nat.add_le_add (mulTimeBound_mono M (by dsimp only [Wbig]; omega)) (Nat.pow_le_pow_left (by dsimp only [Wbig]; omega) 2)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left (D + 1) ha) hb
    have h2 : (polyEnc primes).length ≤ T2 := by
      have ha : 1 ≤ Wbig ^ 2 := Nat.one_le_pow 2 Wbig (by omega)
      have hb := Nat.le_mul_of_pos_left (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) ha
      dsimp only [T2]; omega
    have hPrepT0 : (tmApproxPrep M).timeOf ((L, (T, n)), primes) ≤
        2 * 10 ^ 43 * T1 + 10 ^ 32 * ((D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2)) + 10 ^ 6 * (polyEnc primes).length := by
      have hT1eq : (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) = T1 := by
        dsimp only [T1, Wbig]; rw [show 2 * (12 * W) = 24 * W by ring]
      have hP1 := hPrepC.1
      change (tmApproxPrep M).timeOf ((L, (T, n)), primes) ≤
        2 * 10 ^ 43 * (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) +
        10 ^ 32 * (D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) +
        10 ^ 6 * (polyEnc primes).length at hP1
      have hr1 : 2 * 10 ^ 43 * (M₀ + 1) * (12 * W) ^ 27 * (mulTimeBound M (24 * W) + 1) = 2 * 10 ^ 43 * T1 := by rw [← hT1eq]; ring
      have hr2 : 10 ^ 32 * (D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) =
          10 ^ 32 * ((D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2)) := by ring
      rw [hr1, hr2] at hP1; exact hP1
    have h1' : (D + 1) * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) ≤ T2 := by dsimp only [T2]; omega
    nlinarith only [hPrepT0, h1', h2]
  have hFromT : (tmApproxSiftedFromPrep M).timeOf (((L, (T, (D, k))), (H, primes)), qs) ≤ 2 * 10 ^ 36 * T2 := by
    have h1 : Kraw * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (Kraw + 1) + 2)) ≤
        K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) :=
      Nat.mul_le_mul hKraw_K (Nat.add_le_add_left (Nat.mul_le_mul_left Wbig (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2)) _)
    have h2 : (k + 1) ^ 2 * (mulTimeBound M (2 * N0 * B) + N0 * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) ≤
        Wbig ^ 2 * (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hk_Wbig 2)
        (Nat.add_le_add_right (Nat.add_le_add
          (mulTimeBound_mono M (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hN0_N)))
          (Nat.mul_le_mul_right _ hN0_N)) _)
    have hF1 : (tmApproxSiftedFromPrep M).timeOf (((L, (T, (D, k))), (H, primes)), qs) ≤
        2 * 10 ^ 36 *
          ((primes.length + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
           Kraw * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (Kraw + 1) + 2)) +
           (k + 1) ^ 2 * (mulTimeBound M (2 * N0 * B) + N0 * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length)) :=
      hFromC.1
    exact le_trans hF1 (Nat.mul_le_mul_left _ (by dsimp only [T2]; omega))
  have hD1Wbig_KWbig : (D + 1) * Wbig ≤ K * Wbig := Nat.mul_le_mul_right Wbig (by dsimp only [K]; omega)
  have hD1W_KWbig : (D + 1) * W ≤ K * Wbig := by
    have : (D + 1) * W ≤ (D + 1) * Wbig := Nat.mul_le_mul_left _ (by dsimp only [Wbig]; omega); omega
  have hW_KWbig : W ≤ K * Wbig := le_trans (Nat.le_mul_of_pos_left W (by omega)) hD1W_KWbig
  have hKWbig_T2 : K * Wbig ≤ T2 := by
    have hWbig_sq : Wbig ≤ Wbig ^ 2 := by nlinarith only [hWbig120]
    have h1 : Wbig ≤ Wbig ^ 3 := by nlinarith only [hWbig120, hWbig_sq]
    have h2 : K * Wbig ≤ K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) :=
      Nat.mul_le_mul_left K (by omega)
    dsimp only [T2]; omega
  have hPr_T2 : (polyEnc primes).length ≤ T2 := by
    have ha : 1 ≤ Wbig ^ 2 := Nat.one_le_pow 2 Wbig (by omega)
    have hb := Nat.le_mul_of_pos_left (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + (polyEnc primes).length) ha
    dsimp only [T2]; omega
  have hOutLp : (listBitEnc intBitEnc
      (((approxSiftedModQ L T D k H primes qs.1).zip
        (approxSiftedModQ L T D k H primes qs.2)).map (fun r => crtSigned qs.1 qs.2 r.1 r.2))).length ≤
      6 * ((D + 1) * Wbig) := hOutL
  dsimp only [tmApproxSiftedCounts, tmApproxSiftedRaw, TM2Spec.weaken]
  constructor
  · have hAll := comp_t (tmApproxPrep M) (tmApproxSiftedFromPrep M) ((L, (T, n)), primes) hPrepT
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hFromT)
      (l := 150 * (K * Wbig) + 4 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k, H, qs] at hInLp hMidL hOutLp hD1W_KWbig hD1Wbig_KWbig ⊢; omega)
    have hr1 : 10 ^ 44 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) = 10 ^ 44 * T1 := by dsimp only [T1]; ring
    rw [hr1]
    exact le_trans (le_of_eq_of_le (by congr 1) hAll) (by nlinarith only [hWbig120, hKWbig_T2, hPr_T2])
  · have hPrepS : (tmApproxPrep M).spaceOf ((L, (T, n)), primes) ≤
        2 * 10 ^ 40 * (Wbig ^ 27 + mulSpace M (2 * Wbig)) +
        2 * 10 ^ 12 * (K * Wbig + mulSpace M (10 * Wbig + 60) + Wbig ^ 2) + 500 * (polyEnc primes).length := by
      have hms1 : mulSpace M (24 * W) = mulSpace M (2 * Wbig) := by dsimp only [Wbig]; rw [show 2 * (12 * W) = 24 * W by ring]
      have hms2 : mulSpace M (10 * W + 60) ≤ mulSpace M (10 * Wbig + 60) := mulSpace_mono M (by dsimp only [Wbig]; omega)
      have hsq : W ^ 2 ≤ Wbig ^ 2 := Nat.pow_le_pow_left (by dsimp only [Wbig]; omega) 2
      have hP2 : (tmApproxPrep M).spaceOf ((L, (T, n)), primes) ≤
          2 * 10 ^ 40 * (Wbig ^ 27 + mulSpace M (24 * W)) +
          2 * 10 ^ 12 * ((D + 1) * W + mulSpace M (10 * W + 60) + W ^ 2) + 500 * (polyEnc primes).length := hPrepC.2
      rw [hms1] at hP2
      nlinarith only [hP2, hms2, hsq, hD1W_KWbig]
    have hFromS : (tmApproxSiftedFromPrep M).spaceOf (((L, (T, (D, k))), (H, primes)), qs) ≤
        10 ^ 4 * mulSpace M (2 * N * B) +
        5 * 10 ^ 12 * (mulSpace M (10 * Wbig + 60) + Wbig ^ 2) +
        5 * 10 ^ 12 * (N * B + K * Wbig) + 2000 * (polyEnc primes).length := by
      have hms : mulSpace M (2 * N0 * B) ≤ mulSpace M (2 * N * B) :=
        mulSpace_mono M (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hN0_N))
      have hnb : N0 * B ≤ N * B := Nat.mul_le_mul_right B hN0_N
      have hkw : Kraw * Wbig ≤ K * Wbig := Nat.mul_le_mul_right Wbig hKraw_K
      have hF2 : (tmApproxSiftedFromPrep M).spaceOf (((L, (T, (D, k))), (H, primes)), qs) ≤
          10 ^ 4 * mulSpace M (2 * N0 * B) +
          5 * 10 ^ 12 * (mulSpace M (10 * Wbig + 60) + Wbig ^ 2) +
          5 * 10 ^ 12 * (N0 * B + Kraw * Wbig) + 2000 * (polyEnc primes).length := hFromC.2
      nlinarith only [hF2, hms, hnb, hkw]
    have hAll := comp_s_flat (tmApproxPrep M) (tmApproxSiftedFromPrep M) ((L, (T, n)), primes) hPrepS
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply]; exact hFromS)
      (l := 150 * (K * Wbig) + 4 * (polyEnc primes).length)
      (s := 3 * 10 ^ 40 * (Wbig ^ 27 + mulSpace M (2 * Wbig)) +
            2 * 10 ^ 4 * mulSpace M (2 * N * B) +
            10 ^ 13 * (mulSpace M (10 * Wbig + 60) + Wbig ^ 2) +
            10 ^ 13 * (N * B + K * Wbig) + 5000 * (polyEnc primes).length)
      (by dsimp only [Prod.fst, Prod.snd, Function.comp_apply, D, k, H, qs] at hInLp hMidL hOutLp hD1W_KWbig hD1Wbig_KWbig ⊢; omega)
      (by omega) (by omega)
    refine le_of_eq_of_le ?_ hAll; congr 1

attribute [irreducible] tmApproxSiftedCounts

end ApproxSiftedTM2

end PrimeFinTM2.TM2.PrimeCounting
