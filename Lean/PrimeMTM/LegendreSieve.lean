import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
# Legendre Sieve Identity (Section 5, Eq. (5.2) & Theorem 5)

Formalizes Eq. (5.2) of `Paper/main.tex`: for `1 ≤ x ≤ n`, `z₀ = Nat.sqrt n`, and
`Π₀ = ∏_{p ≤ z₀, p.Prime} p`,
  `(primePi x : ℤ) = legendreSum x Π₀ - 1 + (primePi (min x z₀) : ℤ)`.
-/

open Finset BigOperators ArithmeticFunction

namespace PrimeMTM

/-- Prime counting function `π(x) = #{p ∈ [1, x] | p.Prime}`. -/
def primePi (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter Nat.Prime).card

/-- Primorial `Π₀(z₀) = ∏_{p ≤ z₀, p.Prime} p`. -/
def primorial (z₀ : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 z₀).filter Nat.Prime, p

lemma primorial_pos (z₀ : ℕ) : 0 < primorial z₀ := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

/-- The Legendre inclusion-exclusion sum `C(x, Π₀) = ∑_{d ∣ Π₀} μ(d) ⌊x / d⌋`. -/
def legendreSum (x Pi₀ : ℕ) : ℤ :=
  ∑ d ∈ Pi₀.divisors, (moebius d : ℤ) * ((x / d : ℕ) : ℤ)

/-- Every composite integer `m` with `2 ≤ m ≤ n` has a prime factor `≤ Nat.sqrt n`. -/
lemma exists_prime_dvd_le_sqrt {m n : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) (hnp : ¬ m.Prime) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p ≤ Nat.sqrt n := by
  have hm1 : m ≠ 1 := by omega
  let p := m.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hm1
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  have hp_sq : p * p ≤ m := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hp_le : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr (le_trans hp_sq hmn)
  exact ⟨p, hp_prime, hp_dvd, hp_le⟩

/-- Swapping sums expresses `legendreSum x Pi₀` as the count of `m ∈ [1, x]` coprime to `Pi₀`. -/
lemma legendreSum_eq_card_coprime (x Pi₀ : ℕ) (hPi₀ : 0 < Pi₀) :
    legendreSum x Pi₀ =
      (((Finset.Icc 1 x).filter (fun m => Nat.Coprime m Pi₀)).card : ℤ) := by
  unfold legendreSum
  have hdiv_card : ∀ d ∈ Pi₀.divisors,
      ((x / d : ℕ) : ℤ) = ∑ m ∈ Finset.Icc 1 x, if d ∣ m then (1 : ℤ) else 0 := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hPi₀
    rw [Finset.sum_boole]
    congr 1
    have hbij : ((Finset.Icc 1 x).filter (fun m => d ∣ m)).card = (Finset.Icc 1 (x / d)).card := by
      refine Finset.card_bij (fun m _ => m / d) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [Finset.mem_Icc]
        rcases hm.2 with ⟨k, rfl⟩
        have hkpos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        rw [Nat.mul_div_cancel_left k hd_pos]
        exact ⟨hkpos, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hm.1.2)⟩
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_filter] at hm₁ hm₂
        rw [← Nat.mul_div_cancel' hm₁.2, ← Nat.mul_div_cancel' hm₂.2, h]
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd_pos⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
        · nlinarith
        · have := (Nat.le_div_iff_mul_le hd_pos).mp hk.2
          linarith
    rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
  calc ∑ d ∈ Pi₀.divisors, (moebius d : ℤ) * ((x / d : ℕ) : ℤ)
      = ∑ d ∈ Pi₀.divisors, (moebius d : ℤ) *
          (∑ m ∈ Finset.Icc 1 x, if d ∣ m then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun d hd => by rw [hdiv_card d hd]
    _ = ∑ m ∈ Finset.Icc 1 x,
          ∑ d ∈ Pi₀.divisors, if d ∣ m then (moebius d : ℤ) else 0 := by
        simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]
    _ = ∑ m ∈ Finset.Icc 1 x, ∑ d ∈ (Nat.gcd m Pi₀).divisors, (moebius d : ℤ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq]
        constructor
        · rintro ⟨⟨hdP, _⟩, hdm⟩
          exact ⟨⟨hdm, hdP⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left Pi₀ hm_pos)⟩
        · rintro ⟨⟨hdm, hdP⟩, _⟩
          exact ⟨⟨hdP, Nat.ne_of_gt hPi₀⟩, hdm⟩
    _ = ∑ m ∈ Finset.Icc 1 x, if Nat.Coprime m Pi₀ then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
        have hg_pos : 0 < Nat.gcd m Pi₀ := Nat.gcd_pos_of_pos_left Pi₀ hm_pos
        have hmob : ∑ d ∈ (Nat.gcd m Pi₀).divisors, (moebius d : ℤ) =
            if Nat.gcd m Pi₀ = 1 then (1 : ℤ) else 0 := by
          have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f (Nat.gcd m Pi₀))
            ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
          have hsum_eq : ∑ p ∈ (Nat.gcd m Pi₀).divisorsAntidiagonal,
              moebius p.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) p.2 =
              ∑ d ∈ (Nat.gcd m Pi₀).divisors, (moebius d : ℤ) := by
            rw [Nat.sum_divisorsAntidiagonal (f := fun a b => moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_dvd : d ∣ Nat.gcd m Pi₀ := Nat.dvd_of_mem_divisors hd
            have hq_ne0 : Nat.gcd m Pi₀ / d ≠ 0 := by
              have hd_le : d ≤ Nat.gcd m Pi₀ := Nat.le_of_dvd hg_pos hd_dvd
              have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hg_pos
              exact Nat.ne_of_gt (Nat.div_pos hd_le hd_pos)
            simp [ArithmeticFunction.zeta_apply, hq_ne0]
          rw [← hsum_eq, h1]
        simpa [Nat.Coprime] using hmob
    _ = (((Finset.Icc 1 x).filter (fun m => Nat.Coprime m Pi₀)).card : ℤ) := by
        rw [Finset.sum_boole]

/-- Prime divisibility characterization for `primorial z₀`. -/
lemma prime_dvd_primorial_iff {p z₀ : ℕ} (hp : p.Prime) :
    p ∣ primorial z₀ ↔ p ≤ z₀ := by
  unfold primorial
  constructor
  · intro hdvd
    rw [hp.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨q, hq, hpq⟩
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqprime⟩
    have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
    rw [hEq]
    exact (Finset.mem_Icc.mp hqI).2
  · intro hle
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hle⟩, hp⟩)

/-- **Section 5, Eq. (5.2) (Legendre Sieve Identity):**
For any `1 ≤ x ≤ n`, with `z₀ = Nat.sqrt n` and `Pi₀ = primorial z₀`,
  `(primePi x : ℤ) = legendreSum x Pi₀ - 1 + (primePi (min x z₀) : ℤ)`. -/
theorem legendre_sieve_identity {x n : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    (primePi x : ℤ) = legendreSum x (primorial (Nat.sqrt n)) - 1 +
      (primePi (min x (Nat.sqrt n)) : ℤ) := by
  set z₀ := Nat.sqrt n
  set Pi₀ := primorial z₀
  rw [legendreSum_eq_card_coprime x Pi₀ (primorial_pos z₀)]
  let S_cop := (Finset.Icc 1 x).filter (fun m => Nat.Coprime m Pi₀)
  let S_big := (Finset.Icc 1 x).filter (fun p => p.Prime ∧ z₀ < p)
  let S_small := (Finset.Icc 1 (min x z₀)).filter Nat.Prime
  let S_all := (Finset.Icc 1 x).filter Nat.Prime
  have hcop_eq : S_cop = insert 1 S_big := by
    ext m
    simp only [S_cop, S_big, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hm1, hmx⟩, hcop⟩
      by_cases hmeq1 : m = 1
      · left; exact hmeq1
      · right
        have hm2 : 2 ≤ m := by omega
        have hmprime : m.Prime := by
          by_contra hnp
          obtain ⟨p, hp, hpm, hpz⟩ := exists_prime_dvd_le_sqrt hm2 (le_trans hmx hxn) hnp
          have hpP : p ∣ Pi₀ := (prime_dvd_primorial_iff hp).mpr hpz
          have hpgcd : p ∣ Nat.gcd m Pi₀ := Nat.dvd_gcd hpm hpP
          rw [hcop.gcd_eq_one] at hpgcd
          exact hp.not_dvd_one hpgcd
        have hmgt : z₀ < m := by
          by_contra hle
          push Not at hle
          have hmP : m ∣ Pi₀ := (prime_dvd_primorial_iff hmprime).mpr hle
          have hgcd : m ∣ Nat.gcd m Pi₀ := Nat.dvd_gcd (dvd_refl m) hmP
          rw [hcop.gcd_eq_one] at hgcd
          exact hmprime.not_dvd_one hgcd
        exact ⟨⟨hm1, hmx⟩, hmprime, hmgt⟩
    · rintro (rfl | ⟨⟨hm1, hmx⟩, hmprime, hmgt⟩)
      · exact ⟨⟨le_refl 1, hx1⟩, Nat.coprime_one_left Pi₀⟩
      · refine ⟨⟨hm1, hmx⟩, ?_⟩
        rw [Nat.Prime.coprime_iff_not_dvd hmprime]
        intro hdiv
        have := (prime_dvd_primorial_iff hmprime).mp hdiv
        omega
  have h1_not_big : 1 ∉ S_big := by
    simp only [S_big, Finset.mem_filter]
    rintro ⟨_, h1p, _⟩
    exact Nat.not_prime_one h1p
  have hall_eq : S_all = S_small ∪ S_big := by
    ext p
    simp only [S_all, S_small, S_big, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
      le_min_iff]
    constructor
    · rintro ⟨⟨hp1, hpx⟩, hpp⟩
      by_cases hle : p ≤ z₀
      · left; exact ⟨⟨hp1, hpx, hle⟩, hpp⟩
      · right; exact ⟨⟨hp1, hpx⟩, hpp, by omega⟩
    · rintro (⟨⟨hp1, hpx, _⟩, hpp⟩ | ⟨⟨hp1, hpx⟩, hpp, _⟩)
      · exact ⟨⟨hp1, hpx⟩, hpp⟩
      · exact ⟨⟨hp1, hpx⟩, hpp⟩
  have hdisj : Disjoint S_small S_big := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_small, S_big, Finset.mem_filter, Finset.mem_Icc, le_min_iff] at hp1 hp2
    omega
  have hcard_cop : S_cop.card = S_big.card + 1 := by
    rw [hcop_eq, Finset.card_insert_of_notMem h1_not_big]
  have hcard_all : S_all.card = S_small.card + S_big.card := by
    rw [hall_eq, Finset.card_union_of_disjoint hdisj]
  change (S_all.card : ℤ) = (S_cop.card : ℤ) - 1 + (S_small.card : ℤ)
  omega

end PrimeMTM
