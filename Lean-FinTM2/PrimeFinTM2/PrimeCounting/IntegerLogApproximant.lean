import PrimeFinTM2.TapeSubroutines.ListAndKroneckerPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Monotone Integer Log-Approximant (`logApprox`, `tmLogApprox`)

The integer log-approximant `logApprox L T x ≈ T log₂ x` of Eq. (5.4) of `Paper/main.tex` and the
`FinTM2` machine `tmLogApprox` with time and space bounds.
-/

open Finset BigOperators Turing Computability StateTransition PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.PrimeCounting

section LogApproxSection

/-- Fixed-point series accumulator for `2 * ∑_{j=i}^{i+rem-1} u^{2j+1} / (2j+1)` where
`u = num / den`, `num2 = num^2`, `den2 = den^2`. -/
def ellHatIter (num2 den2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, i, pow, acc =>
      ellHatIter num2 den2 rem (i + 1) ((pow * num2) / den2) (acc + (2 * pow) / (2 * i + 1))

/-- Fixed-point approximation of `P * log((den + num)/(den - num))` using `K` terms.
Returns `0` when `den = 0` or `den < num`. -/
def ellHat (P K num den : ℕ) : ℕ :=
  if den = 0 ∨ den < num then 0
  else ellHatIter (num * num) (den * den) K 0 ((P * num) / den) 0

def logApproxP (L : ℕ) : ℕ := 2 ^ (4 * L + 24)
def logApproxK (L : ℕ) : ℕ := 2 * L + 16

/-- Monotone integer log-approximant `f(x) ≈ T * log₂ x` (Eq. (5.4) of `Paper/main.tex`). -/
def logApprox (L T x : ℕ) : ℕ :=
  if x = 0 then 0
  else
    let a := Nat.log 2 x
    let twoA := 2 ^ a
    let P := logApproxP L
    let K := logApproxK L
    T * a + (T * ellHat P K (x - twoA) (x + twoA)) / ellHat P K 1 3

lemma nat_div_le_div_of_mul_le {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  rw [Nat.le_div_iff_mul_le hd]
  have h1 : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have h2 : (a / b) * d * b ≤ c * b := by
    calc (a / b) * d * b = ((a / b) * b) * d := by ring
      _ ≤ a * d := Nat.mul_le_mul_right d h1
      _ ≤ c * b := h
  exact Nat.le_of_mul_le_mul_right h2 hb

lemma ellHatIter_le_of_le {n1 d1 n2 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hratio : n1 * d2 ≤ n2 * d1) :
    ∀ rem i p1 p2 a1 a2, p1 ≤ p2 → a1 ≤ a2 →
      ellHatIter n1 d1 rem i p1 a1 ≤ ellHatIter n2 d2 rem i p2 a2 := by
  intro rem
  induction rem with
  | zero => intro i p1 p2 a1 a2 _ ha; exact ha
  | succ r ih =>
    intro i p1 p2 a1 a2 hp ha
    simp only [ellHatIter]
    apply ih
    · apply nat_div_le_div_of_mul_le hd1 hd2
      calc (p1 * n1) * d2 = p1 * (n1 * d2) := by ring
        _ ≤ p2 * (n2 * d1) := Nat.mul_le_mul hp hratio
        _ = (p2 * n2) * d1 := by ring
    · exact Nat.add_le_add ha (Nat.div_le_div_right (Nat.mul_le_mul_left 2 hp))

lemma ellHat_mono {P K n1 d1 n2 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (h1 : n1 ≤ d1) (h2 : n2 ≤ d2) (hr : n1 * d2 ≤ n2 * d1) :
    ellHat P K n1 d1 ≤ ellHat P K n2 d2 := by
  have hc1 : ¬ (d1 = 0 ∨ d1 < n1) := by omega
  have hc2 : ¬ (d2 = 0 ∨ d2 < n2) := by omega
  simp only [ellHat, hc1, hc2, ↓reduceIte]
  apply ellHatIter_le_of_le (Nat.mul_pos hd1 hd1) (Nat.mul_pos hd2 hd2)
  · calc (n1 * n1) * (d2 * d2) = (n1 * d2) * (n1 * d2) := by ring
      _ ≤ (n2 * d1) * (n2 * d1) := Nat.mul_le_mul hr hr
      _ = (n2 * n2) * (d1 * d1) := by ring
  · apply nat_div_le_div_of_mul_le hd1 hd2
    calc (P * n1) * d2 = P * (n1 * d2) := by ring
      _ ≤ P * (n2 * d1) := Nat.mul_le_mul_left P hr
      _ = (P * n2) * d1 := by ring
  · exact le_rfl

lemma ellHatIter_ge_acc (n2 d2 : ℕ) : ∀ rem i p a, a ≤ ellHatIter n2 d2 rem i p a := by
  intro rem
  induction rem with
  | zero => intro _ _ _; exact le_rfl
  | succ r ih =>
    intro i p a
    simp only [ellHatIter]
    exact le_trans (Nat.le_add_right a _) (ih _ _ _)

lemma ellHat_zero_num (P K den : ℕ) : ellHat P K 0 den = 0 := by
  by_cases hd : den = 0
  · simp [ellHat, hd]
  · simp only [ellHat, hd, Nat.not_lt_zero, or_self, ↓reduceIte, mul_zero, Nat.zero_div]
    suffices ∀ rem i, ellHatIter 0 (den * den) rem i 0 0 = 0 from this K 0
    intro rem; induction rem with
    | zero => intro _; rfl
    | succ r ih => intro i; simp [ellHatIter, ih]

lemma ellHat_pos_one_three (L : ℕ) : 0 < ellHat (logApproxP L) (logApproxK L) 1 3 := by
  have hc : ¬ (3 = 0 ∨ 3 < 1) := by omega
  simp only [ellHat, hc, ↓reduceIte, logApproxK]
  change 0 < ellHatIter (1 * 1) (3 * 3) (2 * L + 15 + 1) 0 (logApproxP L * 1 / 3) 0
  simp only [ellHatIter, mul_one, mul_zero, zero_add, Nat.div_one]
  refine lt_of_lt_of_le ?_ (ellHatIter_ge_acc _ _ _ _ _ _)
  have hP : 1024 ≤ logApproxP L := by
    dsimp only [logApproxP]
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (4 * L + 24) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

lemma ellHatIter_le_bound {n2 d2 P : ℕ} (hnd : n2 ≤ d2) (hd : 0 < d2) :
    ∀ rem i pow acc, pow ≤ P → ellHatIter n2 d2 rem i pow acc ≤ acc + 2 * rem * P := by
  intro rem
  induction rem with
  | zero => intro i pow acc _; simp [ellHatIter]
  | succ r ih =>
    intro i pow acc hpow
    simp only [ellHatIter]
    have hnext : (pow * n2) / d2 ≤ P := by
      calc (pow * n2) / d2 ≤ (pow * d2) / d2 := Nat.div_le_div_right (Nat.mul_le_mul_left pow hnd)
        _ = pow := Nat.mul_div_cancel pow hd
        _ ≤ P := hpow
    have hterm : (2 * pow) / (2 * i + 1) ≤ 2 * P := by
      calc (2 * pow) / (2 * i + 1) ≤ 2 * pow := Nat.div_le_self _ _
        _ ≤ 2 * P := Nat.mul_le_mul_left 2 hpow
    have hrec := ih (i + 1) ((pow * n2) / d2) (acc + (2 * pow) / (2 * i + 1)) hnext
    calc ellHatIter n2 d2 r (i + 1) ((pow * n2) / d2) (acc + (2 * pow) / (2 * i + 1))
        ≤ acc + (2 * pow) / (2 * i + 1) + 2 * r * P := hrec
      _ ≤ acc + 2 * P + 2 * r * P := by omega
      _ = acc + 2 * (r + 1) * P := by ring

lemma ellHat_le_bound (P K num den : ℕ) : ellHat P K num den ≤ 2 * K * P := by
  dsimp only [ellHat]
  split_ifs with h
  · exact Nat.zero_le _
  · push Not at h
    have hd : 0 < den := Nat.pos_of_ne_zero h.1
    have hp0 : (P * num) / den ≤ P := by
      calc (P * num) / den ≤ (P * den) / den := Nat.div_le_div_right (Nat.mul_le_mul_left P h.2)
        _ = P := Nat.mul_div_cancel P hd
    have h1 := ellHatIter_le_bound (Nat.mul_le_mul h.2 h.2) (Nat.mul_pos hd hd) K 0 ((P * num) / den) 0 hp0
    omega

lemma logApprox_zero (L T : ℕ) : logApprox L T 0 = 0 := by simp [logApprox]

lemma logApprox_one (L T : ℕ) : logApprox L T 1 = 0 := by
  simp [logApprox, ellHat_zero_num]

lemma logApprox_mono (L T : ℕ) {x₁ x₂ : ℕ} (h : x₁ ≤ x₂) :
    logApprox L T x₁ ≤ logApprox L T x₂ := by
  by_cases hx1 : x₁ = 0
  · subst hx1; simp [logApprox]
  · have hx2 : x₂ ≠ 0 := by omega
    simp only [logApprox, hx1, hx2, ↓reduceIte]
    set a₁ := Nat.log 2 x₁
    set a₂ := Nat.log 2 x₂
    have ha_le : a₁ ≤ a₂ := Nat.log_mono_right h
    have h1_lo : 2 ^ a₁ ≤ x₁ := Nat.pow_log_le_self 2 hx1
    have h1_hi : x₁ < 2 ^ (a₁ + 1) := Nat.lt_pow_succ_log_self (by omega) x₁
    have h2_lo : 2 ^ a₂ ≤ x₂ := Nat.pow_log_le_self 2 hx2
    have h2_hi : x₂ < 2 ^ (a₂ + 1) := Nat.lt_pow_succ_log_self (by omega) x₂
    have hpow1_pos : 0 < 2 ^ a₁ := Nat.two_pow_pos a₁
    have hpow2_pos : 0 < 2 ^ a₂ := Nat.two_pow_pos a₂
    rcases lt_or_eq_of_le ha_le with hlt | heq
    · -- Power-of-2 boundary: a₁ + 1 ≤ a₂
      have hnum1 : (x₁ - 2 ^ a₁) * 3 ≤ 1 * (x₁ + 2 ^ a₁) := by
        have : 2 ^ (a₁ + 1) = 2 * 2 ^ a₁ := by ring
        omega
      have hell : ellHat (logApproxP L) (logApproxK L) (x₁ - 2 ^ a₁) (x₁ + 2 ^ a₁) ≤
          ellHat (logApproxP L) (logApproxK L) 1 3 :=
        ellHat_mono (by omega) (by omega) (by omega) (by omega) hnum1
      have hpos := ellHat_pos_one_three L
      have hdiv : (T * ellHat (logApproxP L) (logApproxK L) (x₁ - 2 ^ a₁) (x₁ + 2 ^ a₁)) /
          ellHat (logApproxP L) (logApproxK L) 1 3 ≤ T := by
        calc (T * ellHat (logApproxP L) (logApproxK L) (x₁ - 2 ^ a₁) (x₁ + 2 ^ a₁)) /
              ellHat (logApproxP L) (logApproxK L) 1 3
            ≤ (T * ellHat (logApproxP L) (logApproxK L) 1 3) /
              ellHat (logApproxP L) (logApproxK L) 1 3 :=
                Nat.div_le_div_right (Nat.mul_le_mul_left T hell)
          _ = T := Nat.mul_div_cancel T hpos
      have hstep : T * a₁ + T ≤ T * a₂ := by
        calc T * a₁ + T = T * (a₁ + 1) := by ring
          _ ≤ T * a₂ := Nat.mul_le_mul_left T hlt
      exact le_trans (Nat.add_le_add_left hdiv _) (le_trans hstep (Nat.le_add_right _ _))
    · -- Same dyadic block: a₁ = a₂
      rw [heq] at h1_lo h1_hi hpow1_pos ⊢
      have hratio : (x₁ - 2 ^ a₂) * (x₂ + 2 ^ a₂) ≤ (x₂ - 2 ^ a₂) * (x₁ + 2 ^ a₂) := by
        zify [h1_lo, h2_lo]
        nlinarith
      have hell := ellHat_mono (P := logApproxP L) (K := logApproxK L)
        (by omega) (by omega) (by omega) (by omega) hratio
      exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left T hell)) _

lemma logApprox_ge_T_of_ge_two (L T x : ℕ) (hx : 2 ≤ x) : T ≤ logApprox L T x := by
  have hx0 : x ≠ 0 := by omega
  simp only [logApprox, hx0, ↓reduceIte]
  have hlog : 1 ≤ Nat.log 2 x := by
    have h1 := Nat.log_mono_right (b := 2) hx
    have h2 : Nat.log 2 2 = 1 := by decide
    omega
  have h1 : T ≤ T * Nat.log 2 x := by simpa using Nat.mul_le_mul_left T hlog
  exact le_trans h1 (Nat.le_add_right _ _)

lemma logApprox_le_T_mul_log2_succ (L T x : ℕ) :
    logApprox L T x ≤ T * (Nat.log 2 x + 1) := by
  by_cases hx : x = 0
  · subst hx; simp [logApprox]
  · simp only [logApprox, hx, ↓reduceIte]
    set a := Nat.log 2 x
    have hlo : 2 ^ a ≤ x := Nat.pow_log_le_self 2 hx
    have hhi : x < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega) x
    have hnum : (x - 2 ^ a) * 3 ≤ 1 * (x + 2 ^ a) := by
      have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega
    have hell := ellHat_mono (P := logApproxP L) (K := logApproxK L)
      (by have := Nat.two_pow_pos a; omega) (by omega) (by omega) (by omega) hnum
    have hdiv : (T * ellHat (logApproxP L) (logApproxK L) (x - 2 ^ a) (x + 2 ^ a)) /
        ellHat (logApproxP L) (logApproxK L) 1 3 ≤ T := by
      calc _ ≤ (T * ellHat (logApproxP L) (logApproxK L) 1 3) /
            ellHat (logApproxP L) (logApproxK L) 1 3 :=
              Nat.div_le_div_right (Nat.mul_le_mul_left T hell)
        _ = T := Nat.mul_div_cancel T (ellHat_pos_one_three L)
    have : T * (a + 1) = T * a + T := by ring
    omega

/-! #### Real-Analytic Accuracy Proof for `logApprox` -/

private lemma geom_sum_even (t : ℝ) (K : ℕ) :
    (1 - t ^ 2) * (∑ i ∈ Finset.range K, t ^ (2 * i)) = 1 - t ^ (2 * K) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma log_series_mvt_bound (K : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu3 : u ≤ 1 / 3) :
    0 ≤ Real.log (1 + u) - Real.log (1 - u) -
        2 * (∑ i ∈ Finset.range K, u ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ∧
    Real.log (1 + u) - Real.log (1 - u) -
        2 * (∑ i ∈ Finset.range K, u ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ≤
      (1 / 3 : ℝ) ^ (2 * K) := by
  let g : ℝ → ℝ := fun t =>
    Real.log (1 + t) - Real.log (1 - t) -
      2 * (∑ i ∈ Finset.range K, t ^ (2 * i + 1) / (2 * i + 1 : ℝ))
  let g' : ℝ → ℝ := fun t => 2 * t ^ (2 * K) / (1 - t ^ 2)
  change 0 ≤ g u ∧ g u ≤ (1 / 3 : ℝ) ^ (2 * K)
  have hg0 : g 0 = 0 := by
    simp [g]
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · rw [hg0]; exact ⟨le_rfl, by positivity⟩
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht3 : t ≤ 1 / 3 := le_trans ht.2 hu3
    have h1p : (1 : ℝ) + t ≠ 0 := by linarith
    have h1m : (1 : ℝ) - t ≠ 0 := by linarith
    have h1m2 : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith
    have hd_log1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + t)⁻¹ * 1) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      exact (Real.hasDerivAt_log h1p).comp t h1
    have hd_log2 : HasDerivAt (fun x => Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact (Real.hasDerivAt_log h1m).comp t h1
    have hd_sum : HasDerivAt
        (fun x => ∑ i ∈ Finset.range K, x ^ (2 * i + 1) / (2 * i + 1 : ℝ))
        (∑ i ∈ Finset.range K, t ^ (2 * i)) t := by
      have hterm : ∀ i ∈ Finset.range K,
          HasDerivAt (fun x : ℝ => x ^ (2 * i + 1) / (2 * i + 1 : ℝ)) (t ^ (2 * i)) t := by
        intro i _
        have hpos : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
        have hp := (hasDerivAt_pow (2 * i + 1) t).div_const (2 * (i : ℝ) + 1)
        have hval : (↑(2 * i + 1) * t ^ (2 * i + 1 - 1)) / (2 * (i : ℝ) + 1) = t ^ (2 * i) := by
          rw [show (2 * i + 1 : ℕ) - 1 = 2 * i from rfl]
          push_cast
          exact mul_div_cancel_left₀ _ hpos
        rwa [hval] at hp
      simpa using HasDerivAt.fun_sum hterm
    have hd_sub := (hd_log1.sub hd_log2).sub (hd_sum.const_mul 2)
    have hval : (1 + t)⁻¹ * 1 - (1 - t)⁻¹ * (-1) - 2 * ∑ i ∈ Finset.range K, t ^ (2 * i) = g' t := by
      dsimp only [g']
      have hgs := geom_sum_even t K
      have hsum_eq : ∑ i ∈ Finset.range K, t ^ (2 * i) = (1 - t ^ (2 * K)) / (1 - t ^ 2) := by
        rw [eq_div_iff h1m2]; linarith
      rw [hsum_eq]
      field_simp [h1p, h1m, h1m2]
      ring
    rwa [hval] at hd_sub
  have hcont : ContinuousOn g (Set.Icc 0 u) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) u, HasDerivAt g (g' t) t := fun t ht =>
    hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hu_pos hcont hdiff
  have hc0 : 0 ≤ c := le_of_lt hc.1
  have hc3 : c ≤ 1 / 3 := le_trans (le_of_lt hc.2) hu3
  have hgu : g u = g' c * u := by
    rw [hg0, sub_zero, sub_zero] at hslope
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    field_simp [hu_ne] at hslope
    linarith
  rw [hgu]
  have hden : 8 / 9 ≤ 1 - c ^ 2 := by nlinarith
  have hden_pos : 0 < 1 - c ^ 2 := by linarith
  have hc_pow : c ^ (2 * K) ≤ (1 / 3 : ℝ) ^ (2 * K) := pow_le_pow_left₀ hc0 hc3 (2 * K)
  constructor
  · dsimp only [g']; positivity
  · dsimp only [g']
    have h1 : 2 * c ^ (2 * K) / (1 - c ^ 2) ≤ 2 * (1 / 3 : ℝ) ^ (2 * K) / (8 / 9) := by
      apply div_le_div₀ (by positivity) (by linarith) (by norm_num) hden
    have h2 : 2 * (1 / 3 : ℝ) ^ (2 * K) / (8 / 9) * u ≤ 2 * (1 / 3 : ℝ) ^ (2 * K) / (8 / 9) * (1 / 3) :=
      mul_le_mul_of_nonneg_left hu3 (by positivity)
    have h3 : 2 * (1 / 3 : ℝ) ^ (2 * K) / (8 / 9) * (1 / 3) ≤ (1 / 3 : ℝ) ^ (2 * K) := by
      have hp : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (2 * K) := by positivity
      linarith
    calc 2 * c ^ (2 * K) / (1 - c ^ 2) * u
        ≤ 2 * (1 / 3 : ℝ) ^ (2 * K) / (8 / 9) * u := mul_le_mul_of_nonneg_right h1 hu0
      _ ≤ (1 / 3 : ℝ) ^ (2 * K) := le_trans h2 h3

private lemma nat_div_real_bounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) ≤ 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h1 : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have h2 : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) hb
    linarith
  have h1R : ((a / b : ℕ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have h2R : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h2
  constructor
  · exact (le_div_iff₀ hbR).mpr h1R
  · rw [sub_le_iff_le_add, div_le_iff₀ hbR]
    linarith

private lemma ellHatIter_real_approx (P num den : ℕ) (hd : 0 < den) (hnd : num ≤ den) :
    ∀ (rem i pow acc : ℕ),
      (pow : ℝ) ≤ (P : ℝ) * ((num : ℝ) / (den : ℝ)) ^ (2 * i + 1) →
      (P : ℝ) * ((num : ℝ) / (den : ℝ)) ^ (2 * i + 1) - (pow : ℝ) ≤ (i + 1 : ℝ) →
      ((ellHatIter (num * num) (den * den) rem i pow acc : ℕ) : ℝ) - (acc : ℝ) ≤
        2 * (P : ℝ) * (∑ j ∈ Finset.range rem,
          ((num : ℝ) / (den : ℝ)) ^ (2 * (i + j) + 1) / (2 * (i + j) + 1 : ℝ)) ∧
      2 * (P : ℝ) * (∑ j ∈ Finset.range rem,
          ((num : ℝ) / (den : ℝ)) ^ (2 * (i + j) + 1) / (2 * (i + j) + 1 : ℝ)) -
        (((ellHatIter (num * num) (den * den) rem i pow acc : ℕ) : ℝ) - (acc : ℝ)) ≤
        3 * (rem : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro i pow acc _ _
    simp [ellHatIter]
  | succ r ih =>
    intro i pow acc hup hlo
    set u : ℝ := (num : ℝ) / (den : ℝ)
    have hdR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hd
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := (div_le_one hdR).mpr (Nat.cast_le.mpr hnd)
    have hu2_le : u ^ 2 ≤ 1 := by nlinarith
    have hdiv_pow := nat_div_real_bounds (pow * (num * num)) (den * den) (Nat.mul_pos hd hd)
    have hrat_pow : ((pow * (num * num) : ℕ) : ℝ) / ((den * den : ℕ) : ℝ) = (pow : ℝ) * u ^ 2 := by
      dsimp only [u]; push_cast; field_simp [ne_of_gt hdR]
    rw [hrat_pow] at hdiv_pow
    have hnext_up : (((pow * (num * num)) / (den * den) : ℕ) : ℝ) ≤ (P : ℝ) * u ^ (2 * (i + 1) + 1) := by
      have hpow_eq : u ^ (2 * (i + 1) + 1) = u ^ (2 * i + 1) * u ^ 2 := by ring
      rw [hpow_eq]
      calc (((pow * (num * num)) / (den * den) : ℕ) : ℝ)
          ≤ (pow : ℝ) * u ^ 2 := hdiv_pow.1
        _ ≤ ((P : ℝ) * u ^ (2 * i + 1)) * u ^ 2 := mul_le_mul_of_nonneg_right hup (by positivity)
        _ = (P : ℝ) * (u ^ (2 * i + 1) * u ^ 2) := by ring
    have hnext_lo : (P : ℝ) * u ^ (2 * (i + 1) + 1) - (((pow * (num * num)) / (den * den) : ℕ) : ℝ) ≤
        ((i + 1 : ℕ) + 1 : ℝ) := by
      have hpow_eq : u ^ (2 * (i + 1) + 1) = u ^ (2 * i + 1) * u ^ 2 := by ring
      rw [hpow_eq]
      have hmul : ((P : ℝ) * u ^ (2 * i + 1) - (pow : ℝ)) * u ^ 2 ≤ (i + 1 : ℝ) * 1 :=
        mul_le_mul hlo hu2_le (by positivity) (by positivity)
      push_cast; linarith [hdiv_pow.2]
    have hdiv_term := nat_div_real_bounds (2 * pow) (2 * i + 1) (by omega)
    have hden_term_pos : (0 : ℝ) < (2 * i + 1 : ℝ) := by positivity
    have hterm_up : (((2 * pow) / (2 * i + 1) : ℕ) : ℝ) ≤
        2 * (P : ℝ) * (u ^ (2 * i + 1) / (2 * i + 1 : ℝ)) := by
      have h1 : (((2 * pow) / (2 * i + 1) : ℕ) : ℝ) ≤ (2 * (pow : ℝ)) / (2 * i + 1 : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hdiv_term.1
      have h2 : (2 * (pow : ℝ)) / (2 * i + 1 : ℝ) ≤ 2 * ((P : ℝ) * u ^ (2 * i + 1)) / (2 * i + 1 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_term_pos)
      have h3 : 2 * ((P : ℝ) * u ^ (2 * i + 1)) / (2 * i + 1 : ℝ) =
          2 * (P : ℝ) * (u ^ (2 * i + 1) / (2 * i + 1 : ℝ)) := by ring
      linarith
    have hterm_lo : 2 * (P : ℝ) * (u ^ (2 * i + 1) / (2 * i + 1 : ℝ)) -
        (((2 * pow) / (2 * i + 1) : ℕ) : ℝ) ≤ 3 := by
      have h1 : (2 * (pow : ℝ)) / (2 * i + 1 : ℝ) - (((2 * pow) / (2 * i + 1) : ℕ) : ℝ) ≤ 1 := by
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hdiv_term.2
      have h2 : (2 * ((P : ℝ) * u ^ (2 * i + 1) - (pow : ℝ))) / (2 * i + 1 : ℝ) ≤
          (2 * (i + 1 : ℝ)) / (2 * i + 1 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_term_pos)
      have h3 : (2 * (i + 1 : ℝ)) / (2 * i + 1 : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hden_term_pos]; linarith
      have hsplit : 2 * (P : ℝ) * (u ^ (2 * i + 1) / (2 * i + 1 : ℝ)) -
          (2 * (pow : ℝ)) / (2 * i + 1 : ℝ) =
          (2 * ((P : ℝ) * u ^ (2 * i + 1) - (pow : ℝ))) / (2 * i + 1 : ℝ) := by ring
      linarith
    have hrec := ih (i + 1) ((pow * (num * num)) / (den * den)) (acc + (2 * pow) / (2 * i + 1)) hnext_up hnext_lo
    simp only [ellHatIter]
    have hsum_split :
        (∑ j ∈ Finset.range (r + 1), u ^ (2 * (i + j) + 1) / (2 * (i + j) + 1 : ℝ)) =
        u ^ (2 * i + 1) / (2 * i + 1 : ℝ) +
        ∑ j ∈ Finset.range r, u ^ (2 * (i + 1 + j) + 1) / (2 * (i + 1 + j) + 1 : ℝ) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · simp only [add_zero, Nat.cast_zero]
      · apply Finset.sum_congr rfl
        intro j _
        have hij : i + (j + 1) = i + 1 + j := by omega
        rw [hij]; push_cast; ring
    have hrec' : ((ellHatIter (num * num) (den * den) r (i + 1) ((pow * (num * num)) / (den * den))
        (acc + (2 * pow) / (2 * i + 1)) : ℕ) : ℝ) - ((acc + (2 * pow) / (2 * i + 1) : ℕ) : ℝ) ≤
        2 * (P : ℝ) * (∑ j ∈ Finset.range r, u ^ (2 * (i + 1 + j) + 1) / (2 * (i + 1 + j) + 1 : ℝ)) ∧
        2 * (P : ℝ) * (∑ j ∈ Finset.range r, u ^ (2 * (i + 1 + j) + 1) / (2 * (i + 1 + j) + 1 : ℝ)) -
        (((ellHatIter (num * num) (den * den) r (i + 1) ((pow * (num * num)) / (den * den))
          (acc + (2 * pow) / (2 * i + 1)) : ℕ) : ℝ) - ((acc + (2 * pow) / (2 * i + 1) : ℕ) : ℝ)) ≤
        3 * (r : ℝ) := by
      dsimp only [u]; simpa [Nat.cast_add] using hrec
    change ((ellHatIter (num * num) (den * den) r (i + 1) ((pow * (num * num)) / (den * den))
      (acc + (2 * pow) / (2 * i + 1)) : ℕ) : ℝ) - (acc : ℝ) ≤
      2 * (P : ℝ) * (∑ j ∈ Finset.range (r + 1), u ^ (2 * (i + j) + 1) / (2 * (i + j) + 1 : ℝ)) ∧ _
    rw [hsum_split, mul_add]
    have hcast_acc : ((acc + (2 * pow) / (2 * i + 1) : ℕ) : ℝ) =
        (acc : ℝ) + (((2 * pow) / (2 * i + 1) : ℕ) : ℝ) := Nat.cast_add _ _
    rw [hcast_acc] at hrec'
    constructor
    · linarith [hrec'.1, hterm_up]
    · push_cast; linarith [hrec'.2, hterm_lo]

private lemma ellHat_real_approx (L num den : ℕ) (hd : 0 < den) (h3 : 3 * num ≤ den) :
    ((ellHat (logApproxP L) (logApproxK L) num den : ℕ) : ℝ) ≤
      (logApproxP L : ℝ) * (Real.log (1 + (num : ℝ) / (den : ℝ)) - Real.log (1 - (num : ℝ) / (den : ℝ))) ∧
    (logApproxP L : ℝ) * (Real.log (1 + (num : ℝ) / (den : ℝ)) - Real.log (1 - (num : ℝ) / (den : ℝ))) -
      ((ellHat (logApproxP L) (logApproxK L) num den : ℕ) : ℝ) ≤
      3 * (logApproxK L : ℝ) + 1 := by
  set P := logApproxP L
  set K := logApproxK L
  set u : ℝ := (num : ℝ) / (den : ℝ)
  have hnd : num ≤ den := by omega
  have hc : ¬ (den = 0 ∨ den < num) := by omega
  simp only [ellHat, hc, ↓reduceIte]
  have hdR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hd
  have hu0 : 0 ≤ u := by positivity
  have hu3 : u ≤ 1 / 3 := by
    dsimp only [u]; rw [div_le_div_iff₀ hdR (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast (show num * 3 ≤ 1 * den by omega)
  have hp0 := nat_div_real_bounds (P * num) den hd
  have hrat0 : ((P * num : ℕ) : ℝ) / (den : ℝ) = (P : ℝ) * u ^ 1 := by
    dsimp only [u]; push_cast; ring
  rw [hrat0] at hp0
  have hiter := ellHatIter_real_approx P num den hd hnd K 0 ((P * num) / den) 0
    (by simpa only [mul_zero, zero_add] using hp0.1)
    (by simpa only [mul_zero, zero_add, Nat.cast_zero] using hp0.2)
  simp only [Nat.cast_zero, sub_zero, zero_add] at hiter
  have hmvt := log_series_mvt_bound K u hu0 hu3
  have hP_tail : (P : ℝ) * (1 / 3 : ℝ) ^ (2 * K) ≤ 1 := by
    have hpow : P ≤ 3 ^ (2 * K) := by
      dsimp only [P, K, logApproxP, logApproxK]
      have h6 : 4 * L + 24 ≤ 6 * L + 48 := by omega
      have h23 : 2 ^ 3 ≤ 3 ^ 2 := by decide
      calc 2 ^ (4 * L + 24) ≤ 2 ^ (6 * L + 48) := Nat.pow_le_pow_right (by omega) h6
        _ = 2 ^ (3 * (2 * L + 16)) := by congr 1; ring
        _ = (2 ^ 3) ^ (2 * L + 16) := pow_mul 2 3 (2 * L + 16)
        _ ≤ (3 ^ 2) ^ (2 * L + 16) := Nat.pow_le_pow_left h23 _
        _ = 3 ^ (2 * (2 * L + 16)) := (pow_mul 3 2 (2 * L + 16)).symm
    have hpowR : (P : ℝ) ≤ (3 : ℝ) ^ (2 * K) := by exact_mod_cast hpow
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (2 * K) := pow_pos (by norm_num) (2 * K)
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one h3pos]
    exact hpowR
  have hPpos : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hmvt.1 hPpos
    linarith [hiter.1]
  · have h2 := mul_le_mul_of_nonneg_left hmvt.2 hPpos
    linarith [hiter.2, hP_tail]

private lemma logApproxP_ge_6_3K (L : ℕ) : 6 * (3 * logApproxK L + 1) ≤ logApproxP L := by
  dsimp only [logApproxP, logApproxK]
  have h6 : 6 * (3 * (2 * L + 16) + 1) ≤ (4 * L + 1) * 1024 := by omega
  have h4 : 4 * L + 1 ≤ 2 ^ (4 * L) := by
    have := Nat.lt_two_pow_self (n := 4 * L); omega
  have h24 : 1024 ≤ 2 ^ 24 := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (4 * L + 1) * 1024 ≤ 2 ^ (4 * L) * 2 ^ 24 := Nat.mul_le_mul h4 h24
  rw [← pow_add] at h5
  exact le_trans h6 h5

private lemma logApproxP_ge_2L_6K (L : ℕ) : 2 ^ L * (6 * logApproxK L + 2) ≤ logApproxP L := by
  dsimp only [logApproxP, logApproxK]
  have h6 : 6 * (2 * L + 16) + 2 ≤ (3 * L + 1) * 1024 := by omega
  have h4 : 3 * L + 1 ≤ 2 ^ (3 * L) := by
    have := Nat.lt_two_pow_self (n := 3 * L); omega
  have h24 : 1024 ≤ 2 ^ 24 := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (3 * L + 1) * 1024 ≤ 2 ^ (3 * L) * 2 ^ 24 := Nat.mul_le_mul h4 h24
  rw [← pow_add] at h5
  calc 2 ^ L * (6 * (2 * L + 16) + 2) ≤ 2 ^ L * 2 ^ (3 * L + 24) := Nat.mul_le_mul_left _ (le_trans h6 h5)
    _ = 2 ^ (4 * L + 24) := by rw [← pow_add]; congr 1; ring

/-- Real-analytic accuracy of `logApprox` (Eq. (5.4) of `Paper/main.tex`):
for `1 ≤ x ≤ 2 * n`, `(natEnc n).length + 1 ≤ L`, and `1 ≤ T ≤ n`,
`|logApprox L T x - T * log₂ x| ≤ 2`. -/
theorem logApprox_spec (L T n x : ℕ) (hx1 : 1 ≤ x) (_hxn : x ≤ 2 * n)
    (hL : (natEnc n).length + 1 ≤ L) (_hT1 : 1 ≤ T) (hTn : T ≤ n) :
    |(logApprox L T x : ℝ) - (T : ℝ) * (Real.log (x : ℝ) / Real.log 2)| ≤ 2 := by
  have hx0 : x ≠ 0 := by omega
  simp only [logApprox, hx0, ↓reduceIte]
  set a := Nat.log 2 x
  set twoA := 2 ^ a
  set P := logApproxP L
  set K := logApproxK L
  set A := ellHat P K (x - twoA) (x + twoA)
  set B := ellHat P K 1 3
  have hlo : twoA ≤ x := Nat.pow_log_le_self 2 hx0
  have hhi : x < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega) x
  have htwoA_pos : 0 < twoA := Nat.two_pow_pos a
  have h3x : 3 * (x - twoA) ≤ x + twoA := by
    have : 2 ^ (a + 1) = 2 * twoA := by dsimp only [twoA]; ring
    omega
  have hA := ellHat_real_approx L (x - twoA) (x + twoA) (by omega) h3x
  have hB := ellHat_real_approx L 1 3 (by omega) (by omega)
  have huA_log : Real.log (1 + ((x - twoA : ℕ) : ℝ) / ((x + twoA : ℕ) : ℝ)) -
      Real.log (1 - ((x - twoA : ℕ) : ℝ) / ((x + twoA : ℕ) : ℝ)) =
      Real.log (x : ℝ) - (a : ℝ) * Real.log 2 := by
    have hden_pos : (0 : ℝ) < (x : ℝ) + (twoA : ℝ) := by positivity
    have hxR_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2aR_pos : (0 : ℝ) < (twoA : ℝ) := Nat.cast_pos.mpr htwoA_pos
    have hsub : ((x - twoA : ℕ) : ℝ) = (x : ℝ) - (twoA : ℝ) := Nat.cast_sub hlo
    have hadd : ((x + twoA : ℕ) : ℝ) = (x : ℝ) + (twoA : ℝ) := Nat.cast_add x twoA
    rw [hsub, hadd]
    have h1p : 1 + ((x : ℝ) - (twoA : ℝ)) / ((x : ℝ) + (twoA : ℝ)) =
        2 * (x : ℝ) / ((x : ℝ) + (twoA : ℝ)) := by field_simp [ne_of_gt hden_pos]; ring
    have h1m : 1 - ((x : ℝ) - (twoA : ℝ)) / ((x : ℝ) + (twoA : ℝ)) =
        2 * (twoA : ℝ) / ((x : ℝ) + (twoA : ℝ)) := by field_simp [ne_of_gt hden_pos]; ring
    rw [h1p, h1m, ← Real.log_div (by positivity) (by positivity)]
    have hq : (2 * (x : ℝ) / ((x : ℝ) + (twoA : ℝ))) / (2 * (twoA : ℝ) / ((x : ℝ) + (twoA : ℝ))) =
        (x : ℝ) / (twoA : ℝ) := by field_simp [ne_of_gt hden_pos, ne_of_gt h2aR_pos]
    rw [hq, Real.log_div (ne_of_gt hxR_pos) (ne_of_gt h2aR_pos)]
    have h2a_cast : (twoA : ℝ) = (2 : ℝ) ^ a := by dsimp only [twoA]; push_cast; rfl
    rw [h2a_cast, Real.log_pow]
  have huB_log : Real.log (1 + ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) -
      Real.log (1 - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [huA_log] at hA
  rw [huB_log] at hB
  set r : ℝ := Real.log (x : ℝ) - (a : ℝ) * Real.log 2
  set l2 : ℝ := Real.log 2
  have hl2_ge : (2 / 3 : ℝ) ≤ l2 := by
    have hm := log_series_mvt_bound 1 (1 / 3) (by norm_num) le_rfl
    have hlog2 : Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = l2 := by
      dsimp only [l2]; rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [hlog2] at hm
    simp at hm; linarith
  have hl2_pos : 0 < l2 := by linarith
  have hr_ge : 0 ≤ r := by
    dsimp only [r]
    have h2a_le : ((2 : ℝ) ^ a) ≤ (x : ℝ) := by exact_mod_cast hlo
    have := Real.log_le_log (by positivity) h2a_le
    rw [Real.log_pow] at this; linarith
  have hr_le : r ≤ l2 := by
    dsimp only [r, l2]
    have hx_le : (x : ℝ) ≤ (2 : ℝ) ^ (a + 1) := by exact_mod_cast le_of_lt hhi
    have := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hx_le
    rw [Real.log_pow] at this; push_cast at this; linarith
  set eps : ℝ := 3 * (K : ℝ) + 1
  have hB_half : (P : ℝ) / 2 ≤ (B : ℝ) := by
    have hK_le : 6 * (3 * K + 1) ≤ P := logApproxP_ge_6_3K L
    have hK_leR : 6 * eps ≤ (P : ℝ) := by
      have hcast : ((6 * (3 * K + 1) : ℕ) : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hK_le
      push_cast at hcast
      dsimp only [eps]; linarith
    have hPl2 : (P : ℝ) * (2 / 3) ≤ (P : ℝ) * l2 := mul_le_mul_of_nonneg_left hl2_ge (Nat.cast_nonneg P)
    linarith [hB.2, hPl2]
  have hPposR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by dsimp only [P, logApproxP]; exact Nat.two_pow_pos _)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have heps0 : (0 : ℝ) ≤ eps := by dsimp only [eps]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hcross1 : (A : ℝ) * l2 - r * (B : ℝ) ≤ l2 * eps := by
    have h1 : r * ((P : ℝ) * l2 - (B : ℝ)) ≤ r * eps := mul_le_mul_of_nonneg_left hB.2 hr_ge
    have h2 : r * eps ≤ l2 * eps := mul_le_mul_of_nonneg_right hr_le heps0
    have h3 : (A : ℝ) * l2 ≤ (P : ℝ) * r * l2 := mul_le_mul_of_nonneg_right hA.1 (le_of_lt hl2_pos)
    linarith
  have hcross2 : r * (B : ℝ) - (A : ℝ) * l2 ≤ l2 * eps := by
    have h1 : ((P : ℝ) * r - (A : ℝ)) * l2 ≤ eps * l2 := mul_le_mul_of_nonneg_right hA.2 (le_of_lt hl2_pos)
    have h2 : r * (B : ℝ) ≤ r * ((P : ℝ) * l2) := mul_le_mul_of_nonneg_left hB.1 hr_ge
    linarith
  have hratio_abs : |(A : ℝ) / (B : ℝ) - r / l2| ≤ eps / (B : ℝ) := by
    rw [div_sub_div _ _ (ne_of_gt hB_pos) (ne_of_gt hl2_pos), abs_div,
      abs_of_pos (mul_pos hB_pos hl2_pos)]
    have habs : |(A : ℝ) * l2 - (B : ℝ) * r| ≤ l2 * eps := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(A : ℝ) * l2 - (B : ℝ) * r| / ((B : ℝ) * l2)
        ≤ (l2 * eps) / ((B : ℝ) * l2) := div_le_div_of_nonneg_right habs (le_of_lt (mul_pos hB_pos hl2_pos))
      _ = eps / (B : ℝ) := by field_simp [ne_of_gt hl2_pos, ne_of_gt hB_pos]
  have hTeps : (T : ℝ) * (eps / (B : ℝ)) ≤ 1 := by
    have hT_lt : T < 2 ^ L := by
      have hn_lt : n < 2 ^ (natEnc n).length := by
        rw [natEnc_length]; exact Nat.lt_size_self n
      have hpow : 2 ^ (natEnc n).length ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2K_le : 2 ^ L * (6 * K + 2) ≤ P := logApproxP_ge_2L_6K L
    have hTP : (T : ℝ) * (2 * eps) ≤ (P : ℝ) := by
      have hnat : T * (6 * K + 2) ≤ P := le_trans (Nat.mul_le_mul_right _ (le_of_lt hT_lt)) h2K_le
      have hR : ((T * (6 * K + 2) : ℕ) : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hR
      dsimp only [eps]; linarith
    have h1 : eps / (B : ℝ) ≤ 2 * eps / (P : ℝ) := by
      rw [div_le_div_iff₀ hB_pos hPposR]
      have hmul := mul_le_mul_of_nonneg_left hB_half heps0
      linarith
    calc (T : ℝ) * (eps / (B : ℝ))
        ≤ (T : ℝ) * (2 * eps / (P : ℝ)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T)
      _ = ((T : ℝ) * (2 * eps)) / (P : ℝ) := by ring
      _ ≤ (P : ℝ) / (P : ℝ) := div_le_div_of_nonneg_right hTP (le_of_lt hPposR)
      _ = 1 := div_self (ne_of_gt hPposR)
  have hdiv_floor := nat_div_real_bounds (T * A) B (ellHat_pos_one_three L)
  have hdiv_abs : |(((T * A) / B : ℕ) : ℝ) - (T : ℝ) * ((A : ℝ) / (B : ℝ))| ≤ 1 := by
    have hcast : ((T * A : ℕ) : ℝ) / (B : ℝ) = (T : ℝ) * ((A : ℝ) / (B : ℝ)) := by push_cast; ring
    rw [hcast] at hdiv_floor
    exact abs_le.mpr ⟨by linarith [hdiv_floor.2], by linarith [hdiv_floor.1]⟩
  have hT_rat_abs : |(T : ℝ) * ((A : ℝ) / (B : ℝ)) - (T : ℝ) * (r / l2)| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg T)]
    exact le_trans (mul_le_mul_of_nonneg_left hratio_abs (Nat.cast_nonneg T)) hTeps
  have hsplit : ((T * a + (T * A) / B : ℕ) : ℝ) - (T : ℝ) * (Real.log (x : ℝ) / l2) =
      (((T * A) / B : ℕ) : ℝ) - (T : ℝ) * (r / l2) := by
    dsimp only [r]; push_cast; field_simp [ne_of_gt hl2_pos]; ring
  rw [hsplit]
  calc |(((T * A) / B : ℕ) : ℝ) - (T : ℝ) * (r / l2)|
      = |((((T * A) / B : ℕ) : ℝ) - (T : ℝ) * ((A : ℝ) / (B : ℝ))) +
          ((T : ℝ) * ((A : ℝ) / (B : ℝ)) - (T : ℝ) * (r / l2))| := by ring_nf
    _ ≤ |(((T * A) / B : ℕ) : ℝ) - (T : ℝ) * ((A : ℝ) / (B : ℝ))| +
        |(T : ℝ) * ((A : ℝ) / (B : ℝ)) - (T : ℝ) * (r / l2)| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add hdiv_abs hT_rat_abs
    _ = 2 := by norm_num

/-! #### FinTM2 Compilation: `tmPow2`, `tmEllHat`, `tmLogApprox` -/

private def pow2StepFn (p : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if decide (p.1 = 0) then Sum.inr p.2 else Sum.inl (p.1 - 1, 2 * p.2)

private noncomputable def tmPow2Step :
    TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) pow2StepFn :=
  let mCond := TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatIsZeroLocal
  let mDone := TM2Spec.comp (TM2Spec.snd natEnc natEnc) (tmInr nat2Enc natEnc)
  let mDec := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatSub
  let mDbl := TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL1
  let mCont := TM2Spec.comp (TM2Spec.pair mDec mDbl) (tmInl nat2Enc natEnc)
  let mRaw := TM2Spec.cond mCond mDone mCont
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma natEnc_length_two_mul_le (n : ℕ) : (natEnc (2 * n)).length ≤ (natEnc n).length + 1 := by
  rw [natEnc_length, natEnc_length, Nat.size_le]
  have h : n < 2 ^ n.size := Nat.lt_size_self n
  calc 2 * n < 2 * 2 ^ n.size := by omega
    _ = 2 ^ (n.size + 1) := by ring

private lemma tmPow2Step_cost (p : ℕ × ℕ) :
    tmPow2Step.timeOf p ≤ 15000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ∧
    tmPow2Step.spaceOf p ≤ 800 * ((natEnc p.1).length + (natEnc p.2).length + 1) := by
  set a := (natEnc p.1).length
  set b := (natEnc p.2).length
  set L := a + b + 1
  have hsubL : (natEnc (p.1 - 1)).length ≤ a := natEnc_length_sub_le p.1 1
  have hdblL : (natEnc (2 * p.2)).length ≤ b + 1 := natEnc_length_two_mul_le p.2
  have hInL : (pairBitEnc natEnc natEnc p).length ≤ 3 * L := by
    rw [pairBitEnc_length]; dsimp only [a, b, L]; omega
  have hOutL : (sumBitEnc nat2Enc natEnc (pow2StepFn p)).length ≤ 4 * L := by
    dsimp only [pow2StepFn]
    by_cases h0 : p.1 = 0
    · simp only [h0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; dsimp only [b, L]; omega
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, nat2Enc_length, List.length_cons]
      dsimp only [a, b, L] at hsubL hdblL ⊢; omega
  dsimp only [tmPow2Step, TM2Spec.weaken]
  constructor
  · have hCond : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatIsZeroLocal).timeOf p ≤ 1500 * L := by
      have hc := comp_t (TM2Spec.fst natEnc natEnc) tmNatIsZeroLocal p le_rfl (tmNatIsZeroLocal_cost p.1).1
        (l := 5 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [a, b, L] at hInL ⊢; omega)
      simp only [tm2Spec_fst_timeOf] at hc
      exact le_trans hc (by dsimp only [a, b, L]; omega)
    have hDone : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) (tmInr nat2Enc natEnc)).timeOf p ≤ 200 * L := by
      have hc := comp_t (TM2Spec.snd natEnc natEnc) (tmInr nat2Enc natEnc) p le_rfl (tmInr_timeOf_le _ _ _)
        (l := 6 * L) (by simp only [sumBitEnc, List.length_cons]; dsimp only [a, b, L] at hInL ⊢; omega)
      simp only [tm2Spec_snd_timeOf] at hc
      exact le_trans hc (by dsimp only [a, b, L]; omega)
    have hDec : (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatSub).timeOf p ≤ 800 * L := by
      have hp := pair_t (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1) p le_rfl le_rfl
        (l := 6 * L) (by simp only [natEnc_length_one]; dsimp only [a, b, L] at hInL ⊢; omega)
      simp only [tm2Spec_fst_timeOf, tm2Spec_const_timeOf] at hp
      have hp' : (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)).timeOf p ≤ 220 * L :=
        le_trans hp (by dsimp only [a, b, L] at hInL ⊢; omega)
      have hc := comp_t _ tmNatSub p hp' (tmNatSub_timeOf_le (p.1, 1))
        (l := 8 * L) (by simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [a, b, L] at hInL hsubL ⊢; omega)
      exact le_trans hc (by simp only [natEnc_length_one]; dsimp only [a, b, L]; omega)
    have hDbl : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL1).timeOf p ≤ 200 * L := by
      have hc := comp_t (TM2Spec.snd natEnc natEnc) tmNatShiftL1 p le_rfl (tmNatShiftL1_timeOf_le p.2)
        (l := 6 * L) (by dsimp only [a, b, L] at hInL hdblL ⊢; omega)
      simp only [tm2Spec_snd_timeOf] at hc
      exact le_trans hc (by dsimp only [a, b, L]; omega)
    have hCont : (TM2Spec.comp (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatSub)
        (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL1)) (tmInl nat2Enc natEnc)).timeOf p ≤ 5000 * L := by
      have hp := pair_t _ _ p hDec hDbl (l := 6 * L)
        (by dsimp only [a, b, L] at hInL hsubL hdblL ⊢; omega)
      have hp' : (TM2Spec.pair _ _).timeOf p ≤ 2200 * L := le_trans hp (by omega)
      have hc := comp_t _ (tmInl nat2Enc natEnc) p hp' (tmInl_timeOf_le _ _ _)
        (l := 12 * L) (by simp only [sumBitEnc, nat2Enc_length, List.length_cons]
                          dsimp only [a, b, L] at hInL hsubL hdblL ⊢; omega)
      exact le_trans hc (by simp only [nat2Enc_length]; dsimp only [a, b, L] at hsubL hdblL ⊢; omega)
    have hC := cond_t _ _ _ p hCond (t1 := 5000 * L)
      (by split_ifs; exact le_trans hDone (by omega); exact hCont)
      (l := 8 * L) (by
        change (pairBitEnc natEnc natEnc p).length + (sumBitEnc nat2Enc natEnc (pow2StepFn p)).length + 1 ≤ 8 * L
        omega)
    exact le_trans hC (by omega)
  · have hCond : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatIsZeroLocal).spaceOf p ≤ 100 * L := by
      refine comp_s_flat (TM2Spec.fst natEnc natEnc) tmNatIsZeroLocal p le_rfl (tmNatIsZeroLocal_cost p.1).2
        (l := 5 * L) (s := 100 * L)
        (by simp only [boolBitEnc, List.length_singleton]; dsimp only [a, b, L] at hInL ⊢; omega)
        (by simp only [tm2Spec_fst_spaceOf]; dsimp only [a, b, L]; omega) (by dsimp only [a, b, L]; omega)
    have hDone : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) (tmInr nat2Enc natEnc)).spaceOf p ≤ 50 * L := by
      refine comp_s_flat (TM2Spec.snd natEnc natEnc) (tmInr nat2Enc natEnc) p le_rfl (tmInr_spaceOf_le _ _ _)
        (l := 6 * L) (s := 50 * L)
        (by simp only [sumBitEnc, List.length_cons]; dsimp only [a, b, L] at hInL ⊢; omega)
        (by simp only [tm2Spec_snd_spaceOf]; dsimp only [a, b, L]; omega) (by dsimp only [a, b, L]; omega)
    have hDec : (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatSub).spaceOf p ≤ 120 * L := by
      have hp := pair_s_flat (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1) p le_rfl le_rfl
        (l := 6 * L) (s := 40 * L) (by simp only [natEnc_length_one]; dsimp only [a, b, L] at hInL ⊢; omega)
        (by simp only [tm2Spec_fst_spaceOf]; dsimp only [a, b, L]; omega)
        (by simp only [tm2Spec_const_spaceOf, natEnc_length_one]; dsimp only [a, b, L] at hInL ⊢; omega)
      refine comp_s_flat _ tmNatSub p hp (tmNatSub_spaceOf_le (p.1, 1)) (l := 8 * L) (s := 120 * L)
        (by simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [a, b, L] at hInL hsubL ⊢; omega)
        (by omega) (by simp only [natEnc_length_one]; dsimp only [a, b, L]; omega)
    have hDbl : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL1).spaceOf p ≤ 50 * L := by
      refine comp_s_flat (TM2Spec.snd natEnc natEnc) tmNatShiftL1 p le_rfl (tmNatShiftL1_spaceOf_le p.2)
        (l := 6 * L) (s := 50 * L) (by dsimp only [a, b, L] at hInL hdblL ⊢; omega)
        (by simp only [tm2Spec_snd_spaceOf]; dsimp only [a, b, L]; omega) (by dsimp only [a, b, L]; omega)
    have hCont : (TM2Spec.comp (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatSub)
        (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL1)) (tmInl nat2Enc natEnc)).spaceOf p ≤ 400 * L := by
      have hp := pair_s_flat _ _ p hDec hDbl (l := 6 * L) (s := 200 * L)
        (by dsimp only [a, b, L] at hInL hsubL hdblL ⊢; omega) (by omega) (by omega)
      refine comp_s_flat _ (tmInl nat2Enc natEnc) p hp (tmInl_spaceOf_le _ _ _) (l := 12 * L) (s := 400 * L)
        (by simp only [sumBitEnc, nat2Enc_length, List.length_cons]
            dsimp only [a, b, L] at hInL hsubL hdblL ⊢; omega)
        (by omega) (by simp only [nat2Enc_length]; dsimp only [a, b, L] at hsubL hdblL ⊢; omega)
    exact cond_s_flat _ _ _ p hCond (sb := 400 * L)
      (by split_ifs; exact le_trans hDone (by omega); exact hCont)
      (l := 8 * L) (s := 800 * L)
      (by change (pairBitEnc natEnc natEnc p).length + (sumBitEnc nat2Enc natEnc (pow2StepFn p)).length + 1 ≤ 8 * L
          omega)
      (by omega) (by omega)

private lemma natEnc_length_pow2 (k : ℕ) : (natEnc (2 ^ k)).length = k + 1 := by
  rw [natEnc_length]
  apply Nat.le_antisymm
  · rw [Nat.size_le]; rw [pow_succ]; have := Nat.two_pow_pos k; omega
  · by_contra h
    have hlt := Nat.lt_size_self (2 ^ k)
    have hle : (2 ^ k).size ≤ k := by omega
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle
    omega

attribute [irreducible] tmPow2Step

private noncomputable def tmPow2Loop :
    TM2Spec nat2Enc natEnc (fun p => p.2 * 2 ^ p.1) :=
  tmLoopBounded (fun p => p.2 * 2 ^ p.1) tmPow2Step
    (fun p => (p.1 + 1) * (35000 * ((natEnc p.1).length + (natEnc p.2).length + p.1 + 2)))
    (fun p => 900 * ((natEnc p.1).length + (natEnc p.2).length + p.1 + 2))
    (fun p => by
      set B := (natEnc p.1).length + (natEnc p.2).length + p.1 + 2
      refine loopTrace_of_measure
        (fun q : ℕ × ℕ => q.1 ≤ p.1 ∧ (natEnc q.2).length + q.1 ≤ (natEnc p.2).length + p.1)
        (fun q => q.1) (fun q => q.2 * 2 ^ q.1) (35000 * B) (900 * B)
        (fun q hq => by
          have hst := tmPow2Step_cost q
          have hq1L : (natEnc q.1).length ≤ (natEnc p.1).length := natEnc_length_mono hq.1
          have hqL : (natEnc q.1).length + (natEnc q.2).length + 1 ≤ B := by dsimp only [B]; omega
          have hq2L : (nat2Enc q).length ≤ 3 * B := by rw [nat2Enc_length]; omega
          have hNextL : (nat2Enc (q.1 - 1, 2 * q.2)).length ≤ 4 * B := by
            rw [nat2Enc_length]
            have := natEnc_length_sub_le q.1 1
            have := natEnc_length_two_mul_le q.2
            dsimp only [Prod.fst, Prod.snd]; omega
          have hOutL : (natEnc q.2).length ≤ B := by omega
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [pow2StepFn]
            by_cases h0 : q.1 = 0
            · have hd : decide (q.1 = 0) = true := decide_eq_true h0
              simp only [hd, ↓reduceIte]; omega
            · have hd : decide (q.1 = 0) = false := decide_eq_false h0
              simp only [hd, Bool.false_eq_true, ↓reduceIte]; omega
          · dsimp only [pow2StepFn]
            by_cases h0 : q.1 = 0
            · have hd : decide (q.1 = 0) = true := decide_eq_true h0
              simp only [hd, ↓reduceIte]; omega
            · have hd : decide (q.1 = 0) = false := decide_eq_false h0
              simp only [hd, Bool.false_eq_true, ↓reduceIte]; omega
          · dsimp only [pow2StepFn]
            by_cases h0 : q.1 = 0
            · simp [h0]
            · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hdblL : (natEnc (2 * q.2)).length ≤ (natEnc q.2).length + 1 := natEnc_length_two_mul_le q.2
              refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
              cases hq1 : q.1 with
              | zero => exact absurd hq1 h0
              | succ r => simp only [Nat.add_sub_cancel]; ring)
        p ⟨le_rfl, le_rfl⟩)

/-- Compute `k ↦ 2 ^ k` on `FinTM2` in `O((k + 1)^2)` time and `O(k + 1)` space. -/
noncomputable def tmPow2 : TM2Spec natEnc natEnc (fun k => 2 ^ k) :=
  let mPrep := TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)
  let m := TM2Spec.comp mPrep tmPow2Loop
  m.weaken (fun k => by simp) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmPow2_timeOf_le (k : ℕ) :
    tmPow2.timeOf k ≤ 250000 * (k + 1) ^ 2 + 1000 := by
  have hkL : (natEnc k).length ≤ k := natEnc_length_le_self k
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hp2L : (natEnc (2 ^ k)).length = k + 1 := natEnc_length_pow2 k
  dsimp only [tmPow2, TM2Spec.weaken]
  have hp := pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) k le_rfl le_rfl
    (l := 2 * k + 2) (by rw [h1L]; omega)
  simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf] at hp
  have hp' : (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)).timeOf k ≤ 60 * k + 80 :=
    le_trans hp (by omega)
  have hL : tmPow2Loop.timeOf (k, 1) ≤ 110000 * (k + 1) ^ 2 + 200 := by
    dsimp only [tmPow2Loop]; rw [tmLoopBounded_timeOf]
    simp only [nat2Enc_length, h1L, one_mul, hp2L]
    nlinarith
  have hc := comp_t _ tmPow2Loop k hp' hL (l := 6 * k + 6)
    (by simp only [nat2Enc_length, h1L, one_mul, hp2L]; omega)
  exact le_trans hc (by nlinarith)

lemma tmPow2_spaceOf_le (k : ℕ) :
    tmPow2.spaceOf k ≤ 4000 * (k + 1) := by
  have hkL : (natEnc k).length ≤ k := natEnc_length_le_self k
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hp2L : (natEnc (2 ^ k)).length = k + 1 := natEnc_length_pow2 k
  dsimp only [tmPow2, TM2Spec.weaken]
  have hp := pair_s_flat (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) k le_rfl le_rfl
    (l := 2 * k + 2) (s := 20 * (k + 1)) (by rw [h1L]; omega)
    (by simp only [tm2Spec_id_spaceOf]; omega)
    (by simp only [tm2Spec_const_spaceOf, h1L]; omega)
  have hL : tmPow2Loop.spaceOf (k, 1) ≤ 3000 * (k + 1) := by
    dsimp only [tmPow2Loop]; rw [tmLoopBounded_spaceOf]
    simp only [nat2Enc_length, h1L, one_mul, hp2L]; omega
  exact comp_s_flat _ tmPow2Loop k hp hL (l := 6 * k + 6) (s := 4000 * (k + 1))
    (by simp only [nat2Enc_length, h1L, one_mul, hp2L]; omega) (by omega) (by omega)

attribute [irreducible] tmPow2

/-! #### `tmEllHat (M)` -/

/-- State of `ellHatIter` loop: `((num2, den2), ((rem, i), (pow, acc)))`. -/
private abbrev EllSt := (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
private abbrev ellSndEnc : (ℕ × ℕ) × (ℕ × ℕ) → List Bool := pairBitEnc nat2Enc nat2Enc
private abbrev ellStEnc : EllSt → List Bool := pairBitEnc nat2Enc ellSndEnc

private lemma ellStEnc_length (s : EllSt) :
    (ellStEnc s).length =
      4 * (natEnc s.1.1).length + 2 * (natEnc s.1.2).length +
      4 * (natEnc s.2.1.1).length + 2 * (natEnc s.2.1.2).length +
      2 * (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 14 := by
  simp only [ellStEnc, ellSndEnc, pairBitEnc_length]; omega

private def ellStepFn (s : EllSt) : EllSt ⊕ ℕ :=
  if decide (s.2.1.1 = 0) then Sum.inr s.2.2.2
  else Sum.inl (s.1, ((s.2.1.1 - 1, s.2.1.2 + 1),
    ((s.2.2.1 * s.1.1) / s.1.2, s.2.2.2 + (2 * s.2.2.1) / (2 * s.2.1.2 + 1))))

private noncomputable def tmEllProjNum2 : TM2Spec ellStEnc natEnc (fun s => s.1.1) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc ellSndEnc) (TM2Spec.fst natEnc natEnc)

private noncomputable def tmEllProjDen2 : TM2Spec ellStEnc natEnc (fun s => s.1.2) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc ellSndEnc) (TM2Spec.snd natEnc natEnc)

private noncomputable def tmEllProjRem : TM2Spec ellStEnc natEnc (fun s => s.2.1.1) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)

private noncomputable def tmEllProjI : TM2Spec ellStEnc natEnc (fun s => s.2.1.2) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)

private noncomputable def tmEllProjPow : TM2Spec ellStEnc natEnc (fun s => s.2.2.1) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)

private noncomputable def tmEllProjAcc : TM2Spec ellStEnc natEnc (fun s => s.2.2.2) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)

private lemma tmEllProj_cost (s : EllSt) (W : ℕ) (hW1 : 1 ≤ W)
    (hn2 : (natEnc s.1.1).length ≤ W) (hd2 : (natEnc s.1.2).length ≤ W)
    (hrem : (natEnc s.2.1.1).length ≤ W) (hi : (natEnc s.2.1.2).length ≤ W)
    (hpow : (natEnc s.2.2.1).length ≤ W) (hacc : (natEnc s.2.2.2).length ≤ W) :
    (tmEllProjNum2.timeOf s ≤ 5000 * W ∧ tmEllProjNum2.spaceOf s ≤ 1000 * W) ∧
    (tmEllProjDen2.timeOf s ≤ 5000 * W ∧ tmEllProjDen2.spaceOf s ≤ 1000 * W) ∧
    (tmEllProjRem.timeOf s ≤ 5000 * W ∧ tmEllProjRem.spaceOf s ≤ 1000 * W) ∧
    (tmEllProjI.timeOf s ≤ 5000 * W ∧ tmEllProjI.spaceOf s ≤ 1000 * W) ∧
    (tmEllProjPow.timeOf s ≤ 5000 * W ∧ tmEllProjPow.spaceOf s ≤ 1000 * W) ∧
    (tmEllProjAcc.timeOf s ≤ 5000 * W ∧ tmEllProjAcc.spaceOf s ≤ 1000 * W) := by
  have hInL : (pairBitEnc nat2Enc ellSndEnc s).length ≤ 30 * W := by
    change (ellStEnc s).length ≤ 30 * W; rw [ellStEnc_length]; omega
  have hInL' : (ellStEnc s).length ≤ 30 * W := hInL
  have hFstL : (nat2Enc s.1).length ≤ 5 * W := by rw [nat2Enc_length]; omega
  have hSndL : (ellSndEnc s.2).length ≤ 20 * W := by
    simp only [ellSndEnc, pairBitEnc_length]; omega
  have hSnd1L : (nat2Enc s.2.1).length ≤ 5 * W := by rw [nat2Enc_length]; omega
  have hSnd1L' : (pairBitEnc natEnc natEnc s.2.1).length ≤ 5 * W := hSnd1L
  have hSnd2L : (nat2Enc s.2.2).length ≤ 5 * W := by rw [nat2Enc_length]; omega
  have hSnd2L' : (pairBitEnc natEnc natEnc s.2.2).length ≤ 5 * W := hSnd2L
  have hP1t : (TM2Spec.fst nat2Enc ellSndEnc).timeOf s ≤ 200 * W := by simp only [tm2Spec_fst_timeOf]; omega
  have hP1s : (TM2Spec.fst nat2Enc ellSndEnc).spaceOf s ≤ 200 * W := by simp only [tm2Spec_fst_spaceOf]; omega
  have hP2t : (TM2Spec.snd nat2Enc ellSndEnc).timeOf s ≤ 200 * W := by simp only [tm2Spec_snd_timeOf]; omega
  have hP2s : (TM2Spec.snd nat2Enc ellSndEnc).spaceOf s ≤ 200 * W := by simp only [tm2Spec_snd_spaceOf]; omega
  have hS1t : (TM2Spec.comp (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.fst nat2Enc nat2Enc)).timeOf s ≤ 1800 * W := by
    have hc := comp_t (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.fst nat2Enc nat2Enc) s hP2t le_rfl (l := 60 * W) (by omega)
    simp only [tm2Spec_fst_timeOf] at hc; exact le_trans hc (by omega)
  have hS1s : (TM2Spec.comp (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.fst nat2Enc nat2Enc)).spaceOf s ≤ 600 * W :=
    comp_s_flat (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.fst nat2Enc nat2Enc) s hP2s le_rfl (l := 60 * W) (s := 600 * W)
      (by omega) (by omega) (by simp only [tm2Spec_fst_spaceOf]; omega)
  have hS2t : (TM2Spec.comp (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.snd nat2Enc nat2Enc)).timeOf s ≤ 1800 * W := by
    have hc := comp_t (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.snd nat2Enc nat2Enc) s hP2t le_rfl (l := 60 * W) (by omega)
    simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by omega)
  have hS2s : (TM2Spec.comp (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.snd nat2Enc nat2Enc)).spaceOf s ≤ 600 * W :=
    comp_s_flat (TM2Spec.snd nat2Enc ellSndEnc) (TM2Spec.snd nat2Enc nat2Enc) s hP2s le_rfl (l := 60 * W) (s := 600 * W)
      (by omega) (by omega) (by simp only [tm2Spec_snd_spaceOf]; omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hc := comp_t (TM2Spec.fst nat2Enc ellSndEnc) (TM2Spec.fst natEnc natEnc) s hP1t le_rfl (l := 40 * W) (by omega)
    simp only [tm2Spec_fst_timeOf] at hc; exact le_trans hc (by omega)
  · exact comp_s_flat (TM2Spec.fst nat2Enc ellSndEnc) (TM2Spec.fst natEnc natEnc) s hP1s le_rfl
      (l := 40 * W) (s := 1000 * W) (by omega) (by omega) (by simp only [tm2Spec_fst_spaceOf]; omega)
  · have hc := comp_t (TM2Spec.fst nat2Enc ellSndEnc) (TM2Spec.snd natEnc natEnc) s hP1t le_rfl (l := 40 * W) (by omega)
    simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by omega)
  · exact comp_s_flat (TM2Spec.fst nat2Enc ellSndEnc) (TM2Spec.snd natEnc natEnc) s hP1s le_rfl
      (l := 40 * W) (s := 1000 * W) (by omega) (by omega) (by simp only [tm2Spec_snd_spaceOf]; omega)
  · have hc := comp_t _ (TM2Spec.fst natEnc natEnc) s hS1t le_rfl (l := 40 * W) (by omega)
    simp only [tm2Spec_fst_timeOf] at hc; exact le_trans hc (by omega)
  · exact comp_s_flat _ (TM2Spec.fst natEnc natEnc) s hS1s le_rfl
      (l := 40 * W) (s := 1000 * W) (by omega) (by omega) (by simp only [tm2Spec_fst_spaceOf]; omega)
  · have hc := comp_t _ (TM2Spec.snd natEnc natEnc) s hS1t le_rfl (l := 40 * W) (by omega)
    simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by omega)
  · exact comp_s_flat _ (TM2Spec.snd natEnc natEnc) s hS1s le_rfl
      (l := 40 * W) (s := 1000 * W) (by omega) (by omega) (by simp only [tm2Spec_snd_spaceOf]; omega)
  · have hc := comp_t _ (TM2Spec.fst natEnc natEnc) s hS2t le_rfl (l := 40 * W) (by omega)
    simp only [tm2Spec_fst_timeOf] at hc; exact le_trans hc (by omega)
  · exact comp_s_flat _ (TM2Spec.fst natEnc natEnc) s hS2s le_rfl
      (l := 40 * W) (s := 1000 * W) (by omega) (by omega) (by simp only [tm2Spec_fst_spaceOf]; omega)
  · have hc := comp_t _ (TM2Spec.snd natEnc natEnc) s hS2t le_rfl (l := 40 * W) (by omega)
    simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by omega)
  · exact comp_s_flat _ (TM2Spec.snd natEnc natEnc) s hS2s le_rfl
      (l := 40 * W) (s := 1000 * W) (by omega) (by omega) (by simp only [tm2Spec_snd_spaceOf]; omega)

attribute [irreducible] tmEllProjNum2 tmEllProjDen2 tmEllProjRem tmEllProjI tmEllProjPow tmEllProjAcc

private noncomputable def tmEllNextRI : TM2Spec ellStEnc nat2Enc (fun s => (s.2.1.1 - 1, s.2.1.2 + 1)) :=
  let mRem' := TM2Spec.comp (TM2Spec.pair tmEllProjRem (TM2Spec.const ellStEnc natEnc 1)) tmNatSub
  let mI' := TM2Spec.comp (TM2Spec.pair tmEllProjI (TM2Spec.const ellStEnc natEnc 1)) tmNatAdd
  let m := TM2Spec.pair mRem' mI'
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEllNextRI_cost (s : EllSt) (W : ℕ) (hW1 : 1 ≤ W)
    (hn2 : (natEnc s.1.1).length ≤ W) (hd2 : (natEnc s.1.2).length ≤ W)
    (hrem : (natEnc s.2.1.1).length ≤ W) (hi : (natEnc s.2.1.2).length ≤ W)
    (hpow : (natEnc s.2.2.1).length ≤ W) (hacc : (natEnc s.2.2.2).length ≤ W) :
    tmEllNextRI.timeOf s ≤ 200000 * W ∧ tmEllNextRI.spaceOf s ≤ 10000 * W := by
  have hP := tmEllProj_cost s W hW1 hn2 hd2 hrem hi hpow hacc
  have hInL : (ellStEnc s).length ≤ 30 * W := by rw [ellStEnc_length]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hrem'L : (natEnc (s.2.1.1 - 1)).length ≤ W := le_trans (natEnc_length_sub_le _ 1) hrem
  have hi'L : (natEnc (s.2.1.2 + 1)).length ≤ W + 1 := le_trans (natEnc_length_succ_le _) (by omega)
  dsimp only [tmEllNextRI, TM2Spec.weaken]
  constructor
  · have hRem'_t := by
      have hp := pair_t tmEllProjRem (TM2Spec.const ellStEnc natEnc 1) s hP.2.2.1.1 le_rfl (l := 40 * W) (by rw [h1L]; omega)
      simp only [tm2Spec_const_timeOf] at hp
      have hc := comp_t _ tmNatSub s (le_trans hp (show _ ≤ 15000 * W by omega)) (tmNatSub_timeOf_le (s.2.1.1, 1))
        (l := 40 * W) (by simp only [pairBitEnc_length, h1L]; omega)
      exact le_trans hc (show _ ≤ 40000 * W by dsimp only; rw [h1L]; omega)
    have hI'_t := by
      have hp := pair_t tmEllProjI (TM2Spec.const ellStEnc natEnc 1) s hP.2.2.2.1.1 le_rfl (l := 40 * W) (by rw [h1L]; omega)
      simp only [tm2Spec_const_timeOf] at hp
      have hc := comp_t _ tmNatAdd s (le_trans hp (show _ ≤ 15000 * W by omega)) (tmNatAdd_timeOf_le (s.2.1.2, 1))
        (l := 40 * W) (by simp only [pairBitEnc_length, h1L]; omega)
      exact le_trans hc (show _ ≤ 40000 * W by dsimp only; rw [h1L]; omega)
    exact le_trans (pair_t _ _ s hRem'_t hI'_t (l := 40 * W) (by omega)) (by omega)
  · have hRem'_s := by
      have hp := pair_s_flat tmEllProjRem (TM2Spec.const ellStEnc natEnc 1) s hP.2.2.1.2 le_rfl
        (l := 40 * W) (s := 2000 * W) (by rw [h1L]; omega) (by omega) (by simp only [tm2Spec_const_spaceOf, h1L]; omega)
      exact comp_s_flat _ tmNatSub s hp (tmNatSub_spaceOf_le (s.2.1.1, 1)) (l := 40 * W) (s := 3500 * W)
        (by simp only [pairBitEnc_length, h1L]; omega) (by omega) (by dsimp only; rw [h1L]; omega)
    have hI'_s := by
      have hp := pair_s_flat tmEllProjI (TM2Spec.const ellStEnc natEnc 1) s hP.2.2.2.1.2 le_rfl
        (l := 40 * W) (s := 2000 * W) (by rw [h1L]; omega) (by omega) (by simp only [tm2Spec_const_spaceOf, h1L]; omega)
      exact comp_s_flat _ tmNatAdd s hp (tmNatAdd_spaceOf_le (s.2.1.2, 1)) (l := 40 * W) (s := 3500 * W)
        (by simp only [pairBitEnc_length, h1L]; omega) (by omega) (by dsimp only; rw [h1L]; omega)
    exact pair_s_flat _ _ s hRem'_s hI'_s (l := 40 * W) (s := 10000 * W) (by omega) (by omega) (by omega)

attribute [irreducible] tmEllNextRI

private noncomputable def tmEllNextPow (M : MulSpec) :
    TM2Spec ellStEnc natEnc (fun s => (s.2.2.1 * s.1.1) / s.1.2) :=
  let mPN := TM2Spec.comp (TM2Spec.pair tmEllProjPow tmEllProjNum2) (tmNatMul M)
  let m := TM2Spec.comp (TM2Spec.pair mPN tmEllProjDen2) tmNatDiv
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEllNextPow_cost (M : MulSpec) (s : EllSt) (W Mlen : ℕ) (hW1 : 1 ≤ W)
    (hn2 : (natEnc s.1.1).length ≤ W) (hd2 : (natEnc s.1.2).length ≤ W)
    (hrem : (natEnc s.2.1.1).length ≤ W) (hi : (natEnc s.2.1.2).length ≤ W)
    (hpow : (natEnc s.2.2.1).length ≤ W) (hacc : (natEnc s.2.2.2).length ≤ W)
    (hMlen : (natEnc s.2.2.1).length + (natEnc s.1.1).length ≤ Mlen) :
    (tmEllNextPow M).timeOf s ≤ 20000000000 * (mulTimeBound M Mlen + W ^ 2) ∧
    (tmEllNextPow M).spaceOf s ≤ 4 * mulSpace M Mlen + 200000 * W := by
  have hP := tmEllProj_cost s W hW1 hn2 hd2 hrem hi hpow hacc
  have hInL : (ellStEnc s).length ≤ 30 * W := by rw [ellStEnc_length]; omega
  have hpnL : (natEnc (s.2.2.1 * s.1.1)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hpow'L : (natEnc ((s.2.2.1 * s.1.1) / s.1.2)).length ≤ 2 * W := le_trans (natEnc_length_div_le _ _) hpnL
  have hMt := le_mulTimeBound M hMlen
  have hMs := le_mulSpace M hMlen
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  set T0 := mulTimeBound M Mlen + W ^ 2
  set MS := mulSpace M Mlen
  have hW_T0 : W ≤ T0 := by dsimp only [T0]; omega
  dsimp only [tmEllNextPow, TM2Spec.weaken]
  constructor
  · have hPN_t := by
      have hp := le_trans (pair_t tmEllProjPow tmEllProjNum2 s hP.2.2.2.2.1.1 hP.1.1 (l := 40 * W) (by omega))
        (show _ ≤ 25000 * W by omega)
      have hc := comp_t _ (tmNatMul M) s hp (tmNatMul_timeOf_le M (s.2.2.1, s.1.1)) (l := 40 * W)
        (by simp only [pairBitEnc_length]; omega)
      exact le_trans hc (show _ ≤ 60000 * T0 by dsimp only [T0]; omega)
    have hDen2_t' : tmEllProjDen2.timeOf s ≤ 5000 * T0 := le_trans hP.2.1.1 (show _ ≤ 5000 * T0 by omega)
    have hp := le_trans (pair_t _ tmEllProjDen2 s hPN_t hDen2_t' (l := 40 * W) (by dsimp only; omega))
      (show _ ≤ 140000 * T0 by omega)
    have hsq : ((natEnc (s.2.2.1 * s.1.1)).length + (natEnc s.1.2).length + 1) ^ 2 ≤ 16 * W ^ 2 := by
      nlinarith only [hpnL, hd2, hW1]
    have hdiv := le_trans (tmNatDiv_timeOf_le (s.2.2.1 * s.1.1, s.1.2))
      (show _ ≤ 6000000000 * T0 by dsimp only [T0]; omega)
    have hc := comp_t _ tmNatDiv s hp hdiv (l := 40 * W) (by simp only [pairBitEnc_length]; omega)
    exact le_trans hc (by omega)
  · have hPN_s := by
      have hp := pair_s_flat tmEllProjPow tmEllProjNum2 s hP.2.2.2.2.1.2 hP.1.2 (l := 40 * W) (s := 2500 * W)
        (by omega) (by omega) (by omega)
      exact comp_s_flat _ (tmNatMul M) s hp (tmNatMul_spaceOf_le M (s.2.2.1, s.1.1)) (l := 40 * W)
        (s := 2 * MS + 4500 * W) (by simp only [pairBitEnc_length]; omega) (by omega)
        (by dsimp only [MS]; omega)
    have hp := pair_s_flat _ tmEllProjDen2 s hPN_s hP.2.1.2 (l := 40 * W) (s := 2 * MS + 6500 * W)
      (by dsimp only; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatDiv s hp (tmNatDiv_spaceOf_le (s.2.2.1 * s.1.1, s.1.2)) (l := 40 * W)
      (s := 4 * MS + 200000 * W) (by simp only [pairBitEnc_length]; omega) (by omega) (by dsimp only; omega)

attribute [irreducible] tmEllNextPow

private noncomputable def tmEllNextAcc :
    TM2Spec ellStEnc natEnc (fun s => s.2.2.2 + (2 * s.2.2.1) / (2 * s.2.1.2 + 1)) :=
  let m2Pow := TM2Spec.comp tmEllProjPow tmNatShiftL1
  let m2I1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmEllProjI tmNatShiftL1) (TM2Spec.const ellStEnc natEnc 1)) tmNatAdd
  let mTerm := TM2Spec.comp (TM2Spec.pair m2Pow m2I1) tmNatDiv
  let m := TM2Spec.comp (TM2Spec.pair tmEllProjAcc mTerm) tmNatAdd
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEllNextAcc_cost (s : EllSt) (W : ℕ) (hW1 : 1 ≤ W)
    (hn2 : (natEnc s.1.1).length ≤ W) (hd2 : (natEnc s.1.2).length ≤ W)
    (hrem : (natEnc s.2.1.1).length ≤ W) (hi : (natEnc s.2.1.2).length ≤ W)
    (hpow : (natEnc s.2.2.1).length ≤ W) (hacc : (natEnc s.2.2.2).length ≤ W) :
    tmEllNextAcc.timeOf s ≤ 200000000000 * W ^ 2 ∧ tmEllNextAcc.spaceOf s ≤ 400000 * W := by
  have hP := tmEllProj_cost s W hW1 hn2 hd2 hrem hi hpow hacc
  have hInL : (ellStEnc s).length ≤ 30 * W := by rw [ellStEnc_length]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  have h2powL : (natEnc (2 * s.2.2.1)).length ≤ W + 2 := by have := natEnc_length_mul_le 2 s.2.2.1; omega
  have h2iL : (natEnc (2 * s.2.1.2)).length ≤ W + 2 := by have := natEnc_length_mul_le 2 s.2.1.2; omega
  have h2i1L : (natEnc (2 * s.2.1.2 + 1)).length ≤ W + 3 := le_trans (natEnc_length_succ_le _) (by omega)
  have htermL : (natEnc ((2 * s.2.2.1) / (2 * s.2.1.2 + 1))).length ≤ W + 2 :=
    le_trans (natEnc_length_div_le _ _) h2powL
  have hacc'L : (natEnc (s.2.2.2 + (2 * s.2.2.1) / (2 * s.2.1.2 + 1))).length ≤ W + 3 := by
    have := natEnc_length_add_le s.2.2.2 ((2 * s.2.2.1) / (2 * s.2.1.2 + 1)); omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  dsimp only [tmEllNextAcc, TM2Spec.weaken]
  constructor
  · have h2Pow_t := le_trans (comp_t tmEllProjPow tmNatShiftL1 s hP.2.2.2.2.1.1 (tmNatShiftL1_timeOf_le s.2.2.1)
      (l := 40 * W) (by omega)) (show _ ≤ 12000 * W by omega)
    have h2I1_t := by
      have h2i := le_trans (comp_t tmEllProjI tmNatShiftL1 s hP.2.2.2.1.1 (tmNatShiftL1_timeOf_le s.2.1.2)
        (l := 40 * W) (by omega)) (show _ ≤ 12000 * W by omega)
      have hp := pair_t _ (TM2Spec.const ellStEnc natEnc 1) s h2i le_rfl (l := 40 * W) (by rw [h1L]; omega)
      simp only [tm2Spec_const_timeOf] at hp
      have hc := comp_t _ tmNatAdd s (le_trans hp (show _ ≤ 26000 * W by omega)) (tmNatAdd_timeOf_le (2 * s.2.1.2, 1))
        (l := 50 * W) (by simp only [pairBitEnc_length, h1L]; omega)
      exact le_trans hc (show _ ≤ 60000 * W by dsimp only; rw [h1L]; omega)
    have hTerm_t := by
      have hp := le_trans (pair_t _ _ s h2Pow_t h2I1_t (l := 50 * W) (by dsimp only; omega))
        (show _ ≤ 150000 * W ^ 2 by omega)
      have hsq : ((natEnc (2 * s.2.2.1)).length + (natEnc (2 * s.2.1.2 + 1)).length + 1) ^ 2 ≤ 64 * W ^ 2 := by
        nlinarith only [h2powL, h2i1L, hW1]
      have hdiv := le_trans (tmNatDiv_timeOf_le (2 * s.2.2.1, 2 * s.2.1.2 + 1)) (show _ ≤ 20000000000 * W ^ 2 by dsimp only; omega)
      have hc := comp_t _ tmNatDiv s hp hdiv (l := 50 * W) (by simp only [pairBitEnc_length]; omega)
      exact le_trans hc (show _ ≤ 45000000000 * W ^ 2 by omega)
    have hAcc_t' : tmEllProjAcc.timeOf s ≤ 5000 * W ^ 2 := le_trans hP.2.2.2.2.2.1 (show _ ≤ 5000 * W ^ 2 by omega)
    have hp := le_trans (pair_t tmEllProjAcc _ s hAcc_t' hTerm_t (l := 50 * W) (by dsimp only; omega))
      (show _ ≤ 95000000000 * W ^ 2 by omega)
    have hc := comp_t _ tmNatAdd s hp (tmNatAdd_timeOf_le _) (l := 50 * W) (by simp only [pairBitEnc_length]; omega)
    exact le_trans hc (by dsimp only; omega)
  · have h2Pow_s := comp_s_flat tmEllProjPow tmNatShiftL1 s hP.2.2.2.2.1.2 (tmNatShiftL1_spaceOf_le s.2.2.1)
      (l := 40 * W) (s := 2000 * W) (by omega) (by omega) (by omega)
    have h2I1_s := by
      have h2i := comp_s_flat tmEllProjI tmNatShiftL1 s hP.2.2.2.1.2 (tmNatShiftL1_spaceOf_le s.2.1.2)
        (l := 40 * W) (s := 2000 * W) (by omega) (by omega) (by omega)
      have hp := pair_s_flat _ (TM2Spec.const ellStEnc natEnc 1) s h2i le_rfl (l := 40 * W) (s := 2800 * W)
        (by rw [h1L]; omega) (by omega) (by simp only [tm2Spec_const_spaceOf, h1L]; omega)
      exact comp_s_flat _ tmNatAdd s hp (tmNatAdd_spaceOf_le (2 * s.2.1.2, 1)) (l := 50 * W) (s := 4000 * W)
        (by simp only [pairBitEnc_length, h1L]; omega) (by omega) (by dsimp only; rw [h1L]; omega)
    have hTerm_s := by
      have hp := pair_s_flat _ _ s h2Pow_s h2I1_s (l := 50 * W) (s := 6500 * W) (by dsimp only; omega) (by omega) (by omega)
      exact comp_s_flat _ tmNatDiv s hp (tmNatDiv_spaceOf_le (2 * s.2.2.1, 2 * s.2.1.2 + 1)) (l := 50 * W)
        (s := 300000 * W) (by simp only [pairBitEnc_length]; omega) (by omega) (by dsimp only; omega)
    have hp := pair_s_flat tmEllProjAcc _ s hP.2.2.2.2.2.2 hTerm_s (l := 50 * W) (s := 350000 * W)
      (by dsimp only; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatAdd s hp (tmNatAdd_spaceOf_le _) (l := 50 * W) (s := 400000 * W)
      (by simp only [pairBitEnc_length]; omega) (by omega) (by dsimp only; omega)

attribute [irreducible] tmEllNextAcc

private noncomputable def tmEllStep (M : MulSpec) :
    TM2Spec ellStEnc (sumBitEnc ellStEnc natEnc) ellStepFn :=
  let mCond := TM2Spec.comp tmEllProjRem tmNatIsZeroLocal
  let mDone := TM2Spec.comp tmEllProjAcc (tmInr ellStEnc natEnc)
  let mNext : TM2Spec ellStEnc ellStEnc _ :=
    TM2Spec.pair (TM2Spec.fst nat2Enc ellSndEnc)
      (TM2Spec.pair tmEllNextRI (TM2Spec.pair (tmEllNextPow M) tmEllNextAcc))
  let mCont := TM2Spec.comp mNext (tmInl ellStEnc natEnc)
  let mRaw := TM2Spec.cond mCond mDone mCont
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEllStep_cost (M : MulSpec) (s : EllSt) (W Mlen : ℕ)
    (hW1 : 1 ≤ W)
    (hn2 : (natEnc s.1.1).length ≤ W)
    (hd2 : (natEnc s.1.2).length ≤ W)
    (hrem : (natEnc s.2.1.1).length ≤ W)
    (hi : (natEnc s.2.1.2).length ≤ W)
    (hpow : (natEnc s.2.2.1).length ≤ W)
    (hacc : (natEnc s.2.2.2).length ≤ W)
    (hMlen : (natEnc s.2.2.1).length + (natEnc s.1.1).length ≤ Mlen) :
    (tmEllStep M).timeOf s ≤ 10 ^ 13 * (mulTimeBound M Mlen + W ^ 2) ∧
    (tmEllStep M).spaceOf s ≤ 100 * mulSpace M Mlen + 2000000 * W := by
  have hP := tmEllProj_cost s W hW1 hn2 hd2 hrem hi hpow hacc
  have hRI := tmEllNextRI_cost s W hW1 hn2 hd2 hrem hi hpow hacc
  have hPow := tmEllNextPow_cost M s W Mlen hW1 hn2 hd2 hrem hi hpow hacc hMlen
  have hAcc := tmEllNextAcc_cost s W hW1 hn2 hd2 hrem hi hpow hacc
  have hInL : (pairBitEnc nat2Enc ellSndEnc s).length ≤ 30 * W := by
    change (ellStEnc s).length ≤ 30 * W; rw [ellStEnc_length]; omega
  have hInL' : (ellStEnc s).length ≤ 30 * W := hInL
  have hFstL : (nat2Enc s.1).length ≤ 5 * W := by rw [nat2Enc_length]; omega
  have hSndL : (ellSndEnc s.2).length ≤ 20 * W := by simp only [ellSndEnc, pairBitEnc_length]; omega
  have hrem'L : (natEnc (s.2.1.1 - 1)).length ≤ W := le_trans (natEnc_length_sub_le _ 1) hrem
  have hi'L : (natEnc (s.2.1.2 + 1)).length ≤ W + 1 := le_trans (natEnc_length_succ_le _) (by omega)
  have hpnL : (natEnc (s.2.2.1 * s.1.1)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hpow'L : (natEnc ((s.2.2.1 * s.1.1) / s.1.2)).length ≤ 2 * W := le_trans (natEnc_length_div_le _ _) hpnL
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  have h2powL : (natEnc (2 * s.2.2.1)).length ≤ W + 2 := by have := natEnc_length_mul_le 2 s.2.2.1; omega
  have htermL : (natEnc ((2 * s.2.2.1) / (2 * s.2.1.2 + 1))).length ≤ W + 2 :=
    le_trans (natEnc_length_div_le _ _) h2powL
  have hacc'L : (natEnc (s.2.2.2 + (2 * s.2.2.1) / (2 * s.2.1.2 + 1))).length ≤ W + 3 := by
    have := natEnc_length_add_le s.2.2.2 ((2 * s.2.2.1) / (2 * s.2.1.2 + 1)); omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  set T0 := mulTimeBound M Mlen + W ^ 2
  set MS := mulSpace M Mlen
  have hW_T0 : W ≤ T0 := by dsimp only [T0]; omega
  have hW2_T0 : W ^ 2 ≤ T0 := by dsimp only [T0]; omega
  have hOutL : (sumBitEnc ellStEnc natEnc (ellStepFn s)).length ≤ 45 * W := by
    dsimp only [ellStepFn]
    by_cases h0 : s.2.1.1 = 0
    · simp only [h0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; omega
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons, ellStEnc_length]; omega
  have hP1t : (TM2Spec.fst nat2Enc ellSndEnc).timeOf s ≤ 200 * W := by simp only [tm2Spec_fst_timeOf]; omega
  have hP1s : (TM2Spec.fst nat2Enc ellSndEnc).spaceOf s ≤ 200 * W := by simp only [tm2Spec_fst_spaceOf]; omega
  dsimp only [tmEllStep, TM2Spec.weaken]
  constructor
  · have hCond_t := le_trans (comp_t tmEllProjRem tmNatIsZeroLocal s hP.2.2.1.1 (tmNatIsZeroLocal_cost s.2.1.1).1
      (l := 40 * W) (by simp only [boolBitEnc, List.length_singleton]; omega)) (show _ ≤ 15000 * T0 by omega)
    have hDone_t := le_trans (comp_t tmEllProjAcc (tmInr ellStEnc natEnc) s hP.2.2.2.2.2.1 (tmInr_timeOf_le _ _ _)
      (l := 40 * W) (by simp only [sumBitEnc, List.length_cons]; omega)) (show _ ≤ 12000 * W by omega)
    have hAcc_t' : tmEllNextAcc.timeOf s ≤ 200000000000 * T0 := le_trans hAcc.1 (show _ ≤ 200000000000 * T0 by omega)
    have hPA_t := le_trans (pair_t (tmEllNextPow M) tmEllNextAcc s hPow.1 hAcc_t' (l := 40 * W)
      (by omega)) (show _ ≤ 450000000000 * T0 by omega)
    have hRI_t' : tmEllNextRI.timeOf s ≤ 200000 * T0 := le_trans hRI.1 (show _ ≤ 200000 * T0 by omega)
    have hSndNext_t := le_trans (pair_t tmEllNextRI _ s hRI_t' hPA_t (l := 60 * W)
      (by simp only [pairBitEnc_length]; omega)) (show _ ≤ 1000000000000 * T0 by omega)
    have hP1t' : (TM2Spec.fst nat2Enc ellSndEnc).timeOf s ≤ 200 * T0 := le_trans hP1t (show _ ≤ 200 * T0 by omega)
    have hNext_t := le_trans (pair_t (TM2Spec.fst nat2Enc ellSndEnc) _ s hP1t' hSndNext_t
      (l := 80 * W) (by simp only [pairBitEnc_length]; omega))
      (show _ ≤ 2100000000000 * T0 by omega)
    have hCont_t := le_trans (comp_t _ (tmInl ellStEnc natEnc) s hNext_t (tmInl_timeOf_le _ _ _) (l := 120 * W)
      (by simp only [sumBitEnc, List.length_cons, ellStEnc_length]; omega))
      (show _ ≤ 4500000000000 * T0 by simp only [ellStEnc_length]; omega)
    have hC := cond_t _ _ _ s hCond_t (t1 := 4500000000000 * T0)
      (by split_ifs; exact le_trans hDone_t (by omega); exact hCont_t) (l := 80 * W)
      (by change (ellStEnc s).length + (sumBitEnc ellStEnc natEnc (ellStepFn s)).length + 1 ≤ 80 * W; omega)
    exact le_trans hC (by omega)
  · have hCond_s := comp_s_flat tmEllProjRem tmNatIsZeroLocal s hP.2.2.1.2 (tmNatIsZeroLocal_cost s.2.1.1).2
      (l := 40 * W) (s := 2000 * W) (by simp only [boolBitEnc, List.length_singleton]; omega) (by omega) (by omega)
    have hDone_s := comp_s_flat tmEllProjAcc (tmInr ellStEnc natEnc) s hP.2.2.2.2.2.2 (tmInr_spaceOf_le _ _ _)
      (l := 40 * W) (s := 2000 * W) (by simp only [sumBitEnc, List.length_cons]; omega) (by omega) (by omega)
    have hPA_s := pair_s_flat (tmEllNextPow M) tmEllNextAcc s hPow.2 hAcc.2 (l := 40 * W) (s := 10 * MS + 600000 * W)
      (by omega) (by omega) (by omega)
    have hSndNext_s := pair_s_flat tmEllNextRI _ s hRI.2 hPA_s (l := 60 * W) (s := 20 * MS + 800000 * W)
      (by simp only [pairBitEnc_length]; omega) (by omega) (by omega)
    have hNext_s := pair_s_flat (TM2Spec.fst nat2Enc ellSndEnc) _ s hP1s hSndNext_s (l := 80 * W)
      (s := 40 * MS + 1000000 * W) (by simp only [pairBitEnc_length]; omega)
      (by omega) (by omega)
    have hCont_s := comp_s_flat _ (tmInl ellStEnc natEnc) s hNext_s (tmInl_spaceOf_le _ _ _) (l := 120 * W)
      (s := 60 * MS + 1400000 * W) (by simp only [sumBitEnc, List.length_cons, ellStEnc_length]; omega)
      (by omega) (by simp only [ellStEnc_length]; omega)
    exact cond_s_flat _ _ _ s hCond_s (sb := 60 * MS + 1400000 * W)
      (by split_ifs; exact le_trans hDone_s (by omega); exact hCont_s)
      (l := 80 * W) (s := 100 * MS + 2000000 * W)
      (by change (ellStEnc s).length + (sumBitEnc ellStEnc natEnc (ellStepFn s)).length + 1 ≤ 80 * W; omega)
      (by omega) (by omega)

attribute [irreducible] tmEllStep

/-- Loop machine computing `ellHatIter` when `num2 ≤ den2` and `den2 > 0`, else `0`. -/
private def ellLoopFn (s : EllSt) : ℕ :=
  if s.1.2 = 0 ∨ s.1.2 < s.1.1 then 0
  else ellHatIter s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2

private noncomputable def tmEllLoopTight (M : MulSpec) :
    TM2Spec ellStEnc natEnc ellLoopFn :=
  let mNum2 : TM2Spec ellStEnc natEnc (fun s => s.1.1) :=
    TM2Spec.comp (TM2Spec.fst nat2Enc _) (TM2Spec.fst natEnc natEnc)
  let mDen2 : TM2Spec ellStEnc natEnc (fun s => s.1.2) :=
    TM2Spec.comp (TM2Spec.fst nat2Enc _) (TM2Spec.snd natEnc natEnc)
  let mBad : TM2Spec ellStEnc boolBitEnc (fun s => decide (s.1.2 = 0 ∨ s.1.2 < s.1.1)) :=
    let mZ := TM2Spec.comp mDen2 tmNatIsZeroLocal
    let mLt := TM2Spec.comp (TM2Spec.pair mDen2 mNum2) tmNatLt
    let mOr := TM2Spec.cond mZ (TM2Spec.const ellStEnc boolBitEnc true) mLt
    mOr.weaken (fun s => by
      by_cases hz : s.1.2 = 0
      · simp [hz]
      · simp [hz]) mOr.timeOf mOr.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  let stepFn : EllSt → EllSt ⊕ ℕ := fun s =>
    if decide (s.1.2 = 0 ∨ s.1.2 < s.1.1) then Sum.inr 0 else ellStepFn s
  let mStep : TM2Spec ellStEnc (sumBitEnc ellStEnc natEnc) stepFn :=
    let mZero := TM2Spec.comp (TM2Spec.const ellStEnc natEnc 0) (tmInr ellStEnc natEnc)
    let mRaw := TM2Spec.cond mBad mZero (tmEllStep M)
    mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  let WT : EllSt → ℕ := fun s =>
    (natEnc s.1.1).length + (natEnc s.1.2).length +
    (natEnc (s.2.1.1 + s.2.1.2)).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 6
  let MT : EllSt → ℕ := fun s => (natEnc s.2.2.1).length + (natEnc s.1.1).length
  tmLoopBounded ellLoopFn mStep
    (fun s => (s.2.1.1 + 1) * (6 * 10 ^ 13 * (mulTimeBound M (MT s) + (WT s) ^ 2)))
    (fun s => 200 * mulSpace M (MT s) + 5000000 * WT s)
    (fun s0 => by
      set W := WT s0
      set Mlen := MT s0
      have hW1 : 1 ≤ W := by dsimp only [W, WT]; omega
      have hStepBound : ∀ s : EllSt,
          (natEnc s.1.1).length ≤ W → (natEnc s.1.2).length ≤ W →
          (natEnc s.2.1.1).length ≤ W → (natEnc s.2.1.2).length ≤ W →
          (natEnc s.2.2.1).length ≤ W → (natEnc s.2.2.2).length ≤ W →
          (natEnc s.2.2.1).length + (natEnc s.1.1).length ≤ Mlen →
          mStep.timeOf s ≤ 25 * 10 ^ 12 * (mulTimeBound M Mlen + W ^ 2) ∧
          mStep.spaceOf s ≤ 160 * mulSpace M Mlen + 4500000 * W := by
        intro s hn2 hd2 hrem hi hpow hacc hMl
        have hInL : (pairBitEnc nat2Enc ellSndEnc s).length ≤ 30 * W := by
          change (ellStEnc s).length ≤ 30 * W; rw [ellStEnc_length]; omega
        have hInL' : (ellStEnc s).length ≤ 30 * W := hInL
        have hFstL : (nat2Enc s.1).length ≤ 5 * W := by rw [nat2Enc_length]; omega
        have hFstL' : (pairBitEnc natEnc natEnc s.1).length ≤ 5 * W := hFstL
        have hSndL : (ellSndEnc s.2).length ≤ 20 * W := by
          simp only [ellSndEnc, pairBitEnc_length]; omega
        have hP1 : (TM2Spec.fst nat2Enc ellSndEnc).timeOf s ≤ 200 * W ∧
            (TM2Spec.fst nat2Enc ellSndEnc).spaceOf s ≤ 200 * W := by
          simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; omega
        have hNum2_t : mNum2.timeOf s ≤ 1500 * W := by
          have hc := comp_t (TM2Spec.fst nat2Enc ellSndEnc) (TM2Spec.fst natEnc natEnc) s hP1.1 le_rfl (l := 40 * W) (by omega)
          simp only [tm2Spec_fst_timeOf] at hc; exact le_trans hc (by omega)
        have hDen2_t : mDen2.timeOf s ≤ 1500 * W := by
          have hc := comp_t (TM2Spec.fst nat2Enc ellSndEnc) (TM2Spec.snd natEnc natEnc) s hP1.1 le_rfl (l := 40 * W) (by omega)
          simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by omega)
        have hNum2_s : mNum2.spaceOf s ≤ 500 * W :=
          comp_s_flat (TM2Spec.fst nat2Enc ellSndEnc) (TM2Spec.fst natEnc natEnc) s hP1.2 le_rfl (l := 40 * W) (s := 500 * W)
            (by omega) (by omega) (by simp only [tm2Spec_fst_spaceOf]; omega)
        have hDen2_s : mDen2.spaceOf s ≤ 500 * W :=
          comp_s_flat (TM2Spec.fst nat2Enc ellSndEnc) (TM2Spec.snd natEnc natEnc) s hP1.2 le_rfl (l := 40 * W) (s := 500 * W)
            (by omega) (by omega) (by simp only [tm2Spec_snd_spaceOf]; omega)
        have hBad_t : mBad.timeOf s ≤ 60000 * W := by
          dsimp only [mBad, TM2Spec.weaken]
          have hZ := comp_t mDen2 tmNatIsZeroLocal s hDen2_t (tmNatIsZeroLocal_cost s.1.2).1 (l := 40 * W)
            (by simp only [boolBitEnc, List.length_singleton]; omega)
          have hZ' : (TM2Spec.comp mDen2 tmNatIsZeroLocal).timeOf s ≤ 6000 * W := le_trans hZ (by omega)
          have hP := pair_t mDen2 mNum2 s hDen2_t hNum2_t (l := 40 * W) (by omega)
          have hP' : (TM2Spec.pair mDen2 mNum2).timeOf s ≤ 7000 * W := le_trans hP (by omega)
          have hLt := comp_t (TM2Spec.pair mDen2 mNum2) tmNatLt s hP' (tmNatLt_timeOf_le (s.1.2, s.1.1)) (l := 40 * W)
            (by rw [pairBitEnc_length natEnc natEnc]; simp only [boolBitEnc, List.length_singleton]; omega)
          have hLt' : (TM2Spec.comp (TM2Spec.pair mDen2 mNum2) tmNatLt).timeOf s ≤ 20000 * W :=
            le_trans hLt (by dsimp only; omega)
          have hC := cond_t (TM2Spec.comp mDen2 tmNatIsZeroLocal) (TM2Spec.const ellStEnc boolBitEnc true)
            (TM2Spec.comp (TM2Spec.pair mDen2 mNum2) tmNatLt) s hZ' (t1 := 20000 * W)
            (by split_ifs; simp only [tm2Spec_const_timeOf]; omega; exact hLt')
            (l := 40 * W) (by simp only [boolBitEnc, List.length_singleton]; omega)
          exact le_trans hC (by omega)
        have hBad_s : mBad.spaceOf s ≤ 4000 * W := by
          dsimp only [mBad, TM2Spec.weaken]
          have hZ := comp_s_flat mDen2 tmNatIsZeroLocal s hDen2_s (tmNatIsZeroLocal_cost s.1.2).2
            (l := 40 * W) (s := 1000 * W) (by simp only [boolBitEnc, List.length_singleton]; omega) (by omega) (by omega)
          have hP := pair_s_flat mDen2 mNum2 s hDen2_s hNum2_s (l := 40 * W) (s := 1500 * W) (by omega) (by omega) (by omega)
          have hLt := comp_s_flat (TM2Spec.pair mDen2 mNum2) tmNatLt s hP (tmNatLt_spaceOf_le (s.1.2, s.1.1))
            (l := 40 * W) (s := 2500 * W)
            (by rw [pairBitEnc_length natEnc natEnc]; simp only [boolBitEnc, List.length_singleton]; omega)
            (by omega) (by dsimp only; omega)
          exact cond_s_flat (TM2Spec.comp mDen2 tmNatIsZeroLocal) (TM2Spec.const ellStEnc boolBitEnc true)
            (TM2Spec.comp (TM2Spec.pair mDen2 mNum2) tmNatLt) s hZ (sb := 2500 * W)
            (by split_ifs; simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega; exact hLt)
            (l := 40 * W) (s := 4000 * W) (by simp only [boolBitEnc, List.length_singleton]; omega) (by omega) (by omega)
        have hEll := tmEllStep_cost M s W Mlen hW1 hn2 hd2 hrem hi hpow hacc hMl
        have hWleW2 : W ≤ W ^ 2 := by nlinarith
        have hOutStepL : (sumBitEnc ellStEnc natEnc (stepFn s)).length ≤ 50 * W := by
          dsimp only [stepFn, ellStepFn]
          split_ifs
          · simp [sumBitEnc, natEnc_length_zero]; omega
          · simp only [sumBitEnc, List.length_cons]; omega
          · simp only [sumBitEnc, List.length_cons, ellStEnc_length]
            have := natEnc_length_sub_le s.2.1.1 1
            have := natEnc_length_succ_le s.2.1.2
            have := le_trans (natEnc_length_div_le (s.2.2.1 * s.1.1) s.1.2) (natEnc_length_mul_le s.2.2.1 s.1.1)
            have hadd := natEnc_length_add_le s.2.2.2 ((2 * s.2.2.1) / (2 * s.2.1.2 + 1))
            have hdiv := natEnc_length_div_le (2 * s.2.2.1) (2 * s.2.1.2 + 1)
            have hmul := natEnc_length_mul_le 2 s.2.2.1
            have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
            omega
        have hZero_t : (TM2Spec.comp (TM2Spec.const ellStEnc natEnc 0) (tmInr ellStEnc natEnc)).timeOf s ≤ 2000 * W := by
          have hc := comp_t (TM2Spec.const ellStEnc natEnc 0) (tmInr ellStEnc natEnc) s le_rfl (tmInr_timeOf_le _ _ _)
            (l := 40 * W) (by simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; omega)
          simp only [tm2Spec_const_timeOf, natEnc_length_zero] at hc
          exact le_trans hc (by omega)
        have hZero_s : (TM2Spec.comp (TM2Spec.const ellStEnc natEnc 0) (tmInr ellStEnc natEnc)).spaceOf s ≤ 1000 * W :=
          comp_s_flat (TM2Spec.const ellStEnc natEnc 0) (tmInr ellStEnc natEnc) s le_rfl (tmInr_spaceOf_le _ _ _)
            (l := 40 * W) (s := 1000 * W)
            (by simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; omega)
            (by simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega)
            (by simp only [natEnc_length_zero]; omega)
        dsimp only [mStep, TM2Spec.weaken]
        constructor
        · have hC := cond_t mBad _ (tmEllStep M) s hBad_t (t1 := 10 ^ 13 * (mulTimeBound M Mlen + W ^ 2))
            (by split_ifs; exact le_trans hZero_t (by omega); exact hEll.1) (l := 82 * W)
            (by change (ellStEnc s).length + (sumBitEnc ellStEnc natEnc (stepFn s)).length + 1 ≤ 82 * W
                omega)
          exact le_trans hC (by omega)
        · exact cond_s_flat mBad _ (tmEllStep M) s hBad_s (sb := 100 * mulSpace M Mlen + 2000000 * W)
            (by split_ifs; exact le_trans hZero_s (by omega); exact hEll.2) (l := 82 * W) (s := 160 * mulSpace M Mlen + 4500000 * W)
            (by change (ellStEnc s).length + (sumBitEnc ellStEnc natEnc (stepFn s)).length + 1 ≤ 82 * W
                omega)
            (by omega) (by omega)
      refine loopTrace_of_measure
        (fun s : EllSt =>
          s.1 = s0.1 ∧ s.2.1.1 ≤ s0.2.1.1 ∧ s.2.1.1 + s.2.1.2 = s0.2.1.1 + s0.2.1.2 ∧
          s.2.2.1 ≤ s0.2.2.1 ∧
          s.2.2.2 ≤ s0.2.2.2 + 2 * (s0.2.1.1 - s.2.1.1) * s0.2.2.1)
        (fun s => s.2.1.1) ellLoopFn
        (6 * 10 ^ 13 * (mulTimeBound M Mlen + W ^ 2))
        (200 * mulSpace M Mlen + 5000000 * W)
        (fun s hs => by
          rcases hs with ⟨h1, hrem_le, hsum, hpowLe, haccLe⟩
          have hn2 : (natEnc s.1.1).length ≤ W := by rw [h1]; dsimp only [W, WT]; omega
          have hd2 : (natEnc s.1.2).length ≤ W := by rw [h1]; dsimp only [W, WT]; omega
          have hrem : (natEnc s.2.1.1).length ≤ W :=
            le_trans (natEnc_length_mono (show s.2.1.1 ≤ s0.2.1.1 + s0.2.1.2 by omega)) (by dsimp only [W, WT]; omega)
          have hi : (natEnc s.2.1.2).length ≤ W :=
            le_trans (natEnc_length_mono (show s.2.1.2 ≤ s0.2.1.1 + s0.2.1.2 by omega)) (by dsimp only [W, WT]; omega)
          have hpow : (natEnc s.2.2.1).length ≤ W :=
            le_trans (natEnc_length_mono hpowLe) (by dsimp only [W, WT]; omega)
          have hMl : (natEnc s.2.2.1).length + (natEnc s.1.1).length ≤ Mlen := by
            have := natEnc_length_mono hpowLe
            rw [h1]; dsimp only [Mlen, MT]; omega
          have hacc : (natEnc s.2.2.2).length ≤ W := by
            have hle : s.2.2.2 ≤ s0.2.2.2 + 2 * (s0.2.1.1 + s0.2.1.2) * s0.2.2.1 :=
              le_trans haccLe (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))) _)
            have hlen1 := natEnc_length_mono hle
            have hlen2 := natEnc_length_add_le s0.2.2.2 (2 * (s0.2.1.1 + s0.2.1.2) * s0.2.2.1)
            have hlen3 := natEnc_length_mul_le (2 * (s0.2.1.1 + s0.2.1.2)) s0.2.2.1
            have hlen4 := natEnc_length_mul_le 2 (s0.2.1.1 + s0.2.1.2)
            have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
            dsimp only [W, WT]; omega
          have hst := hStepBound s hn2 hd2 hrem hi hpow hacc hMl
          have hInL : (ellStEnc s).length ≤ 30 * W := by rw [ellStEnc_length]; omega
          have hWleW2 : W ≤ W ^ 2 := by nlinarith
          have hNextStL : (ellStEnc (s.1, ((s.2.1.1 - 1, s.2.1.2 + 1),
              ((s.2.2.1 * s.1.1) / s.1.2, s.2.2.2 + (2 * s.2.2.1) / (2 * s.2.1.2 + 1))))).length ≤ 50 * W := by
            rw [ellStEnc_length]; dsimp only
            have h1' := natEnc_length_sub_le s.2.1.1 1
            have h2' := natEnc_length_succ_le s.2.1.2
            have h3' := le_trans (natEnc_length_div_le (s.2.2.1 * s.1.1) s.1.2) (natEnc_length_mul_le s.2.2.1 s.1.1)
            have hadd := natEnc_length_add_le s.2.2.2 ((2 * s.2.2.1) / (2 * s.2.1.2 + 1))
            have hdiv := natEnc_length_div_le (2 * s.2.2.1) (2 * s.2.1.2 + 1)
            have hmul := natEnc_length_mul_le 2 s.2.2.1
            have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
            omega
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [stepFn, ellStepFn]
            by_cases hbad : s.1.2 = 0 ∨ s.1.2 < s.1.1
            · have hb : decide (s.1.2 = 0 ∨ s.1.2 < s.1.1) = true := decide_eq_true hbad
              simp only [hb, ↓reduceIte, natEnc_length_zero]; omega
            · have hb : decide (s.1.2 = 0 ∨ s.1.2 < s.1.1) = false := decide_eq_false hbad
              simp only [hb, Bool.false_eq_true, ↓reduceIte]
              by_cases h0 : s.2.1.1 = 0
              · have hz : decide (s.2.1.1 = 0) = true := decide_eq_true h0
                simp only [hz, ↓reduceIte]; omega
              · have hz : decide (s.2.1.1 = 0) = false := decide_eq_false h0
                simp only [hz, Bool.false_eq_true, ↓reduceIte]; omega
          · dsimp only [stepFn, ellStepFn]
            by_cases hbad : s.1.2 = 0 ∨ s.1.2 < s.1.1
            · have hb : decide (s.1.2 = 0 ∨ s.1.2 < s.1.1) = true := decide_eq_true hbad
              simp only [hb, ↓reduceIte, natEnc_length_zero]; omega
            · have hb : decide (s.1.2 = 0 ∨ s.1.2 < s.1.1) = false := decide_eq_false hbad
              simp only [hb, Bool.false_eq_true, ↓reduceIte]
              by_cases h0 : s.2.1.1 = 0
              · have hz : decide (s.2.1.1 = 0) = true := decide_eq_true h0
                simp only [hz, ↓reduceIte]; omega
              · have hz : decide (s.2.1.1 = 0) = false := decide_eq_false h0
                simp only [hz, Bool.false_eq_true, ↓reduceIte]; omega
          · dsimp only [stepFn, ellStepFn, ellLoopFn]
            by_cases hbad : s.1.2 = 0 ∨ s.1.2 < s.1.1
            · simp [hbad]
            · simp only [hbad, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases h0 : s.2.1.1 = 0
              · simp [h0, ellHatIter]
              · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
                push Not at hbad
                have hd_pos : 0 < s.1.2 := Nat.pos_of_ne_zero hbad.1
                have hpow_next : (s.2.2.1 * s.1.1) / s.1.2 ≤ s0.2.2.1 := by
                  calc (s.2.2.1 * s.1.1) / s.1.2
                      ≤ (s.2.2.1 * s.1.2) / s.1.2 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hbad.2)
                    _ = s.2.2.1 := Nat.mul_div_cancel _ hd_pos
                    _ ≤ s0.2.2.1 := hpowLe
                have hterm_le : (2 * s.2.2.1) / (2 * s.2.1.2 + 1) ≤ 2 * s0.2.2.1 := by
                  calc (2 * s.2.2.1) / (2 * s.2.1.2 + 1) ≤ 2 * s.2.2.1 := Nat.div_le_self _ _
                    _ ≤ 2 * s0.2.2.1 := Nat.mul_le_mul_left 2 hpowLe
                have hdiff_eq : s0.2.1.1 - (s.2.1.1 - 1) = (s0.2.1.1 - s.2.1.1) + 1 := by omega
                refine ⟨⟨h1, by omega, by omega, hpow_next, ?_⟩, ?_, by omega⟩
                · rw [hdiff_eq]
                  have : 2 * (s0.2.1.1 - s.2.1.1 + 1) * s0.2.2.1 =
                      2 * (s0.2.1.1 - s.2.1.1) * s0.2.2.1 + 2 * s0.2.2.1 := by ring
                  omega
                · have hbad' : ¬ (s.1.2 = 0 ∨ s.1.2 < s.1.1) := by omega
                  simp only [hbad', ↓reduceIte]
                  cases hr : s.2.1.1 with
                  | zero => exact absurd hr h0
                  | succ r => simp only [Nat.add_sub_cancel, ellHatIter])
        s0 ⟨rfl, le_rfl, rfl, le_rfl, by simp⟩)

private lemma tmEllLoopTight_cost (M : MulSpec) (s : EllSt) :
    let W := (natEnc s.1.1).length + (natEnc s.1.2).length +
      (natEnc (s.2.1.1 + s.2.1.2)).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 6
    let Mlen := (natEnc s.2.2.1).length + (natEnc s.1.1).length
    (tmEllLoopTight M).timeOf s ≤ 7 * 10 ^ 13 * (s.2.1.1 + 1) * (mulTimeBound M Mlen + W ^ 2) ∧
    (tmEllLoopTight M).spaceOf s ≤ 200 * mulSpace M Mlen + 6000000 * W := by
  set W := (natEnc s.1.1).length + (natEnc s.1.2).length +
    (natEnc (s.2.1.1 + s.2.1.2)).length + (natEnc s.2.2.1).length + (natEnc s.2.2.2).length + 6
  set Mlen := (natEnc s.2.2.1).length + (natEnc s.1.1).length
  have hInL : (ellStEnc s).length ≤ 30 * W := by
    rw [ellStEnc_length]
    have := natEnc_length_mono (show s.2.1.1 ≤ s.2.1.1 + s.2.1.2 by omega)
    have := natEnc_length_mono (show s.2.1.2 ≤ s.2.1.1 + s.2.1.2 by omega)
    dsimp only [W]; omega
  have hOutL : (natEnc (ellLoopFn s)).length ≤ W := by
    dsimp only [ellLoopFn]
    split_ifs with hbad
    · simp only [natEnc_length_zero]; omega
    · push Not at hbad
      have hbd := ellHatIter_le_bound hbad.2 (Nat.pos_of_ne_zero hbad.1) s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 le_rfl
      have h1 := natEnc_length_mono hbd
      have h2 := natEnc_length_add_le s.2.2.2 (2 * s.2.1.1 * s.2.2.1)
      have h3 := natEnc_length_mul_le (2 * s.2.1.1) s.2.2.1
      have h4 := natEnc_length_mul_le 2 s.2.1.1
      have h5 := natEnc_length_mono (show s.2.1.1 ≤ s.2.1.1 + s.2.1.2 by omega)
      have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
      dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by dsimp only [W]; nlinarith
  have h1_mul : W ^ 2 ≤ (s.2.1.1 + 1) * (mulTimeBound M Mlen + W ^ 2) :=
    le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
  dsimp only [tmEllLoopTight]
  constructor
  · rw [tmLoopBounded_timeOf]
    have hmul : (s.2.1.1 + 1) * (6 * 10 ^ 13 * (mulTimeBound M Mlen + W ^ 2)) =
        6 * 10 ^ 13 * ((s.2.1.1 + 1) * (mulTimeBound M Mlen + W ^ 2)) := by ring
    have hmul2 : 7 * 10 ^ 13 * (s.2.1.1 + 1) * (mulTimeBound M Mlen + W ^ 2) =
        7 * 10 ^ 13 * ((s.2.1.1 + 1) * (mulTimeBound M Mlen + W ^ 2)) := by ring
    dsimp only [W, Mlen] at hInL hOutL hWleW2 h1_mul hmul hmul2 ⊢
    omega
  · rw [tmLoopBounded_spaceOf]
    dsimp only [W, Mlen] at hInL hOutL ⊢; omega

attribute [irreducible] tmEllLoopTight

private noncomputable def tmEllInitNumDen2 (M : MulSpec) :
    TM2Spec nat4Enc nat2Enc (fun p => (p.2.1 * p.2.1, p.2.2 * p.2.2)) :=
  let mNum := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mDen := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mNum2 := TM2Spec.comp (TM2Spec.pair mNum mNum) (tmNatMul M)
  let mDen2 := TM2Spec.comp (TM2Spec.pair mDen mDen) (tmNatMul M)
  let m := TM2Spec.pair mNum2 mDen2
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEllInitNumDen2_cost (M : MulSpec) (p : (ℕ × ℕ) × (ℕ × ℕ)) (hnd : p.2.1 ≤ p.2.2) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length +
      (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    let Mlen := (natEnc p.1.1).length + 2 * (natEnc p.2.2).length
    (tmEllInitNumDen2 M).timeOf p ≤ 50000 * (mulTimeBound M Mlen + W ^ 2) ∧
    (tmEllInitNumDen2 M).spaceOf p ≤ 4 * mulSpace M Mlen + 3000 * W := by
  set W := (natEnc p.1.1).length + (natEnc p.1.2).length +
    (natEnc p.2.1).length + (natEnc p.2.2).length + 4
  set Mlen := (natEnc p.1.1).length + 2 * (natEnc p.2.2).length
  set T0 := mulTimeBound M Mlen + W ^ 2
  set MS := mulSpace M Mlen
  have hnumLeDenL : (natEnc p.2.1).length ≤ (natEnc p.2.2).length := natEnc_length_mono hnd
  have hInL : (pairBitEnc nat2Enc nat2Enc p).length ≤ 12 * W := by
    change (nat4Enc p).length ≤ 12 * W; rw [nat4Enc_length]; dsimp only [W]; omega
  have hFstL : (nat2Enc p.1).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hSndL : (nat2Enc p.2).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hNum2L : (natEnc (p.2.1 * p.2.1)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hDen2L : (natEnc (p.2.2 * p.2.2)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hWleW2 : W ≤ W ^ 2 := by dsimp only [W]; nlinarith
  have hW_T0 : W ≤ T0 := by dsimp only [T0]; omega
  dsimp only [tmEllInitNumDen2, TM2Spec.weaken]
  constructor
  · have hP2 : (TM2Spec.snd nat2Enc nat2Enc).timeOf p ≤ 80 * W := by simp only [tm2Spec_snd_timeOf]; omega
    have hNumt : (TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 600 * W := by
      have hc := comp_t (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p hP2 le_rfl (l := 20 * W) (by dsimp only [W] at *; omega)
      simp only [tm2Spec_fst_timeOf] at hc; exact le_trans hc (by dsimp only [W] at *; omega)
    have hDent : (TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 600 * W := by
      have hc := comp_t (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p hP2 le_rfl (l := 20 * W) (by dsimp only [W] at *; omega)
      simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by dsimp only [W] at *; omega)
    have hNum2t := by
      have hp := le_trans (pair_t _ _ p hNumt hNumt (l := 20 * W) (by dsimp only [W] at *; omega)) (show _ ≤ 3000 * W by omega)
      have hm := le_mulTimeBound M (show (natEnc p.2.1).length + (natEnc p.2.1).length ≤ Mlen by dsimp only [Mlen]; omega)
      have hc := comp_t _ (tmNatMul M) p hp (tmNatMul_timeOf_le M (p.2.1, p.2.1)) (l := 20 * W)
        (by simp only [pairBitEnc_length]; dsimp only [W] at *; omega)
      exact le_trans hc (show _ ≤ 10000 * T0 by dsimp only [T0, W] at *; omega)
    have hDen2t := by
      have hp := le_trans (pair_t _ _ p hDent hDent (l := 20 * W) (by dsimp only [W] at *; omega)) (show _ ≤ 3000 * W by omega)
      have hm := le_mulTimeBound M (show (natEnc p.2.2).length + (natEnc p.2.2).length ≤ Mlen by dsimp only [Mlen]; omega)
      have hc := comp_t _ (tmNatMul M) p hp (tmNatMul_timeOf_le M (p.2.2, p.2.2)) (l := 20 * W)
        (by simp only [pairBitEnc_length]; dsimp only [W] at *; omega)
      exact le_trans hc (show _ ≤ 10000 * T0 by dsimp only [T0, W] at *; omega)
    exact le_trans (pair_t _ _ p hNum2t hDen2t (l := 20 * W) (by omega)) (by omega)
  · have hP2 : (TM2Spec.snd nat2Enc nat2Enc).spaceOf p ≤ 80 * W := by simp only [tm2Spec_snd_spaceOf]; omega
    have hNums := comp_s_flat (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p hP2 le_rfl
      (l := 20 * W) (s := 200 * W) (by dsimp only [W] at *; omega) (by omega) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W] at *; omega)
    have hDens := comp_s_flat (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p hP2 le_rfl
      (l := 20 * W) (s := 200 * W) (by dsimp only [W] at *; omega) (by omega) (by simp only [tm2Spec_snd_spaceOf]; dsimp only [W] at *; omega)
    have hNum2s := by
      have hp := pair_s_flat _ _ p hNums hNums (l := 20 * W) (s := 500 * W) (by dsimp only [W] at *; omega) (by omega) (by omega)
      have hm := le_mulSpace M (show (natEnc p.2.1).length + (natEnc p.2.1).length ≤ Mlen by dsimp only [Mlen]; omega)
      exact comp_s_flat _ (tmNatMul M) p hp (tmNatMul_spaceOf_le M (p.2.1, p.2.1)) (l := 20 * W)
        (s := 2 * MS + 1000 * W) (by simp only [pairBitEnc_length]; dsimp only [W] at *; omega) (by omega) (by dsimp only [MS, W] at *; omega)
    have hDen2s := by
      have hp := pair_s_flat _ _ p hDens hDens (l := 20 * W) (s := 500 * W) (by dsimp only [W] at *; omega) (by omega) (by omega)
      have hm := le_mulSpace M (show (natEnc p.2.2).length + (natEnc p.2.2).length ≤ Mlen by dsimp only [Mlen]; omega)
      exact comp_s_flat _ (tmNatMul M) p hp (tmNatMul_spaceOf_le M (p.2.2, p.2.2)) (l := 20 * W)
        (s := 2 * MS + 1000 * W) (by simp only [pairBitEnc_length]; dsimp only [W] at *; omega) (by omega) (by dsimp only [MS, W] at *; omega)
    exact pair_s_flat _ _ p hNum2s hDen2s (l := 20 * W) (s := 4 * MS + 3000 * W) (by omega) (by omega) (by omega)

attribute [irreducible] tmEllInitNumDen2

private noncomputable def tmEllInitPow0 (M : MulSpec) :
    TM2Spec nat4Enc natEnc (fun p => (p.1.1 * p.2.1) / p.2.2) :=
  let mP := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mNum := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mDen := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mPNum := TM2Spec.comp (TM2Spec.pair mP mNum) (tmNatMul M)
  let m := TM2Spec.comp (TM2Spec.pair mPNum mDen) tmNatDiv
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEllInitPow0_cost (M : MulSpec) (p : (ℕ × ℕ) × (ℕ × ℕ)) (hnd : p.2.1 ≤ p.2.2) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length +
      (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    let Mlen := (natEnc p.1.1).length + 2 * (natEnc p.2.2).length
    (tmEllInitPow0 M).timeOf p ≤ 20000000000 * (mulTimeBound M Mlen + W ^ 2) ∧
    (tmEllInitPow0 M).spaceOf p ≤ 4 * mulSpace M Mlen + 200000 * W := by
  set W := (natEnc p.1.1).length + (natEnc p.1.2).length +
    (natEnc p.2.1).length + (natEnc p.2.2).length + 4
  set Mlen := (natEnc p.1.1).length + 2 * (natEnc p.2.2).length
  set T0 := mulTimeBound M Mlen + W ^ 2
  set MS := mulSpace M Mlen
  have hnumLeDenL : (natEnc p.2.1).length ≤ (natEnc p.2.2).length := natEnc_length_mono hnd
  have hInL : (pairBitEnc nat2Enc nat2Enc p).length ≤ 12 * W := by
    change (nat4Enc p).length ≤ 12 * W; rw [nat4Enc_length]; dsimp only [W]; omega
  have hFstL : (nat2Enc p.1).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hSndL : (nat2Enc p.2).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hPNumL : (natEnc (p.1.1 * p.2.1)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hPow0L : (natEnc ((p.1.1 * p.2.1) / p.2.2)).length ≤ 2 * W := le_trans (natEnc_length_div_le _ _) hPNumL
  have hWleW2 : W ≤ W ^ 2 := by dsimp only [W]; nlinarith
  have hW_T0 : W ≤ T0 := by dsimp only [T0]; omega
  dsimp only [tmEllInitPow0, TM2Spec.weaken]
  constructor
  · have hP1 : (TM2Spec.fst nat2Enc nat2Enc).timeOf p ≤ 80 * W := by simp only [tm2Spec_fst_timeOf]; omega
    have hP2 : (TM2Spec.snd nat2Enc nat2Enc).timeOf p ≤ 80 * W := by simp only [tm2Spec_snd_timeOf]; omega
    have hPt : (TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 600 * W := by
      have hc := comp_t (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p hP1 le_rfl (l := 20 * W) (by dsimp only [W] at *; omega)
      simp only [tm2Spec_fst_timeOf] at hc; exact le_trans hc (by dsimp only [W] at *; omega)
    have hNumt : (TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 600 * W := by
      have hc := comp_t (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p hP2 le_rfl (l := 20 * W) (by dsimp only [W] at *; omega)
      simp only [tm2Spec_fst_timeOf] at hc; exact le_trans hc (by dsimp only [W] at *; omega)
    have hDent : (TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 600 * W := by
      have hc := comp_t (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p hP2 le_rfl (l := 20 * W) (by dsimp only [W] at *; omega)
      simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by dsimp only [W] at *; omega)
    have hPNumt := by
      have hp := le_trans (pair_t _ _ p hPt hNumt (l := 20 * W) (by dsimp only [W] at *; omega)) (show _ ≤ 3000 * W by omega)
      have hm := le_mulTimeBound M (show (natEnc p.1.1).length + (natEnc p.2.1).length ≤ Mlen by dsimp only [Mlen]; omega)
      have hc := comp_t _ (tmNatMul M) p hp (tmNatMul_timeOf_le M (p.1.1, p.2.1)) (l := 20 * W)
        (by simp only [pairBitEnc_length]; dsimp only [W] at *; omega)
      exact le_trans hc (show _ ≤ 10000 * T0 by dsimp only [T0, W] at *; omega)
    have hDent' := le_trans hDent (show _ ≤ 600 * T0 by omega)
    have hp := le_trans (pair_t _ _ p hPNumt hDent' (l := 20 * W) (by dsimp only [W] at *; omega))
      (show _ ≤ 25000 * T0 by omega)
    have hsq : ((natEnc (p.1.1 * p.2.1)).length + (natEnc p.2.2).length + 1) ^ 2 ≤ 16 * W ^ 2 := by dsimp only [W] at *; nlinarith
    have hdiv := le_trans (tmNatDiv_timeOf_le (p.1.1 * p.2.1, p.2.2)) (show _ ≤ 6000000000 * T0 by dsimp only [T0]; omega)
    have hc := comp_t _ tmNatDiv p hp hdiv (l := 20 * W) (by simp only [pairBitEnc_length]; omega)
    exact le_trans hc (by omega)
  · have hP1 : (TM2Spec.fst nat2Enc nat2Enc).spaceOf p ≤ 80 * W := by simp only [tm2Spec_fst_spaceOf]; omega
    have hP2 : (TM2Spec.snd nat2Enc nat2Enc).spaceOf p ≤ 80 * W := by simp only [tm2Spec_snd_spaceOf]; omega
    have hPs := comp_s_flat (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p hP1 le_rfl
      (l := 20 * W) (s := 200 * W) (by dsimp only [W] at *; omega) (by omega) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W] at *; omega)
    have hNums := comp_s_flat (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p hP2 le_rfl
      (l := 20 * W) (s := 200 * W) (by dsimp only [W] at *; omega) (by omega) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W] at *; omega)
    have hDens := comp_s_flat (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p hP2 le_rfl
      (l := 20 * W) (s := 200 * W) (by dsimp only [W] at *; omega) (by omega) (by simp only [tm2Spec_snd_spaceOf]; dsimp only [W] at *; omega)
    have hPNums := by
      have hp := pair_s_flat _ _ p hPs hNums (l := 20 * W) (s := 500 * W) (by dsimp only [W] at *; omega) (by omega) (by omega)
      have hm := le_mulSpace M (show (natEnc p.1.1).length + (natEnc p.2.1).length ≤ Mlen by dsimp only [Mlen]; omega)
      exact comp_s_flat _ (tmNatMul M) p hp (tmNatMul_spaceOf_le M (p.1.1, p.2.1)) (l := 20 * W)
        (s := 2 * MS + 1000 * W) (by simp only [pairBitEnc_length]; dsimp only [W] at *; omega) (by omega) (by dsimp only [MS, W] at *; omega)
    have hp := pair_s_flat _ _ p hPNums hDens (l := 20 * W) (s := 2 * MS + 2000 * W) (by dsimp only [W] at *; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatDiv p hp (tmNatDiv_spaceOf_le (p.1.1 * p.2.1, p.2.2)) (l := 20 * W)
      (s := 4 * MS + 200000 * W) (by simp only [pairBitEnc_length]; omega) (by omega) (by dsimp only [W] at *; omega)

attribute [irreducible] tmEllInitPow0

private noncomputable def tmEllInit (M : MulSpec) :
    TM2Spec nat4Enc ellStEnc (fun p => ((p.2.1 * p.2.1, p.2.2 * p.2.2), ((p.1.2, 0), ((p.1.1 * p.2.1) / p.2.2, 0)))) :=
  let mK := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mSnd := TM2Spec.pair (TM2Spec.pair mK (TM2Spec.const nat4Enc natEnc 0))
    (TM2Spec.pair (tmEllInitPow0 M) (TM2Spec.const nat4Enc natEnc 0))
  let m := TM2Spec.pair (tmEllInitNumDen2 M) mSnd
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmEllInit_cost (M : MulSpec) (p : (ℕ × ℕ) × (ℕ × ℕ)) (hnd : p.2.1 ≤ p.2.2) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length +
      (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    let Mlen := (natEnc p.1.1).length + 2 * (natEnc p.2.2).length
    (tmEllInit M).timeOf p ≤ 250000000000 * (mulTimeBound M Mlen + W ^ 2) ∧
    (tmEllInit M).spaceOf p ≤ 20 * mulSpace M Mlen + 500000 * W := by
  set W := (natEnc p.1.1).length + (natEnc p.1.2).length +
    (natEnc p.2.1).length + (natEnc p.2.2).length + 4
  set Mlen := (natEnc p.1.1).length + 2 * (natEnc p.2.2).length
  set T0 := mulTimeBound M Mlen + W ^ 2
  set MS := mulSpace M Mlen
  have hND := tmEllInitNumDen2_cost M p hnd
  have hP0 := tmEllInitPow0_cost M p hnd
  have hNDt : (tmEllInitNumDen2 M).timeOf p ≤ 50000 * T0 := hND.1
  have hNDs : (tmEllInitNumDen2 M).spaceOf p ≤ 4 * MS + 3000 * W := hND.2
  have hP0t : (tmEllInitPow0 M).timeOf p ≤ 20000000000 * T0 := hP0.1
  have hP0s : (tmEllInitPow0 M).spaceOf p ≤ 4 * MS + 200000 * W := hP0.2
  have hInL : (pairBitEnc nat2Enc nat2Enc p).length ≤ 12 * W := by
    change (nat4Enc p).length ≤ 12 * W; rw [nat4Enc_length]; dsimp only [W]; omega
  have hInL' : (nat4Enc p).length ≤ 12 * W := hInL
  have hFstL : (nat2Enc p.1).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hSndL : (nat2Enc p.2).length ≤ 5 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hNum2L : (natEnc (p.2.1 * p.2.1)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hDen2L : (natEnc (p.2.2 * p.2.2)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hPow0L : (natEnc ((p.1.1 * p.2.1) / p.2.2)).length ≤ 2 * W :=
    le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega))
  have hWleW2 : W ≤ W ^ 2 := by dsimp only [W]; nlinarith
  have hW_T0 : W ≤ T0 := by dsimp only [T0]; omega
  dsimp only [tmEllInit, TM2Spec.weaken]
  constructor
  · have hP1 : (TM2Spec.fst nat2Enc nat2Enc).timeOf p ≤ 80 * W := by simp only [tm2Spec_fst_timeOf]; omega
    have hKt : (TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 600 * W := by
      have hc := comp_t (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p hP1 le_rfl (l := 20 * W) (by dsimp only [W] at *; omega)
      simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by dsimp only [W] at *; omega)
    have hPairK0 := by
      have hp := pair_t _ (TM2Spec.const nat4Enc natEnc 0) p hKt le_rfl (l := 20 * W)
        (by simp only [natEnc_length_zero]; dsimp only [W] at *; omega)
      simp only [tm2Spec_const_timeOf] at hp
      exact le_trans hp (show _ ≤ 3000 * T0 by omega)
    have hPairP0 := by
      have hp := pair_t (tmEllInitPow0 M) (TM2Spec.const nat4Enc natEnc 0) p hP0t le_rfl (l := 20 * W)
        (by simp only [natEnc_length_zero]; omega)
      simp only [tm2Spec_const_timeOf] at hp
      exact le_trans hp (show _ ≤ 50000000000 * T0 by omega)
    have hPairSnd := le_trans (pair_t _ _ p hPairK0 hPairP0 (l := 40 * W)
      (by simp only [pairBitEnc_length, natEnc_length_zero]; dsimp only [W] at *; omega))
      (show _ ≤ 110000000000 * T0 by omega)
    exact le_trans (pair_t (tmEllInitNumDen2 M) _ p hNDt hPairSnd (l := 50 * W)
      (by simp only [pairBitEnc_length, natEnc_length_zero]; dsimp only [W] at *; omega))
      (by omega)
  · have hP1 : (TM2Spec.fst nat2Enc nat2Enc).spaceOf p ≤ 80 * W := by simp only [tm2Spec_fst_spaceOf]; omega
    have hKs := comp_s_flat (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p hP1 le_rfl
      (l := 20 * W) (s := 200 * W) (by dsimp only [W] at *; omega) (by omega) (by simp only [tm2Spec_snd_spaceOf]; dsimp only [W] at *; omega)
    have hPairK0 := pair_s_flat _ (TM2Spec.const nat4Enc natEnc 0) p hKs le_rfl (l := 20 * W) (s := 1000 * W)
      (by simp only [natEnc_length_zero]; dsimp only [W] at *; omega) (by omega) (by simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega)
    have hPairP0 := pair_s_flat (tmEllInitPow0 M) (TM2Spec.const nat4Enc natEnc 0) p hP0s le_rfl (l := 20 * W)
      (s := 6 * MS + 300000 * W) (by simp only [natEnc_length_zero]; omega) (by omega)
      (by simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega)
    have hPairSnd := pair_s_flat _ _ p hPairK0 hPairP0 (l := 40 * W) (s := 10 * MS + 400000 * W)
      (by simp only [pairBitEnc_length, natEnc_length_zero]; dsimp only [W] at *; omega)
      (by omega) (by omega)
    exact pair_s_flat (tmEllInitNumDen2 M) _ p hNDs hPairSnd (l := 50 * W) (s := 20 * MS + 500000 * W)
      (by simp only [pairBitEnc_length, natEnc_length_zero]; dsimp only [W] at *; omega)
      (by omega) (by omega)

attribute [irreducible] tmEllInit

private lemma ellLoopFn_init_eq (P K num den : ℕ) :
    ellLoopFn ((num * num, den * den), ((K, 0), ((P * num) / den, 0))) = ellHat P K num den := by
  dsimp only [ellLoopFn, ellHat]
  have hiff : (den * den = 0 ∨ den * den < num * num) ↔ (den = 0 ∨ den < num) := by
    constructor
    · intro h; rcases h with h0 | hlt
      · left; nlinarith
      · right; nlinarith
    · intro h; rcases h with h0 | hlt
      · left; simp [h0]
      · right; nlinarith
  by_cases h : den = 0 ∨ den < num
  · have h' := hiff.mpr h; simp only [h, h', ↓reduceIte]
  · have h' : ¬ (den * den = 0 ∨ den * den < num * num) := fun c => h (hiff.mp c); simp only [h, h', ↓reduceIte]

/-- Compute `ellHat P K num den` on `FinTM2` from `((P, K), (num, den))` (`nat4Enc`). -/
noncomputable def tmEllHat (M : MulSpec) :
    TM2Spec nat4Enc natEnc (fun p => ellHat p.1.1 p.1.2 p.2.1 p.2.2) :=
  let mRaw := TM2Spec.comp (tmEllInit M) (tmEllLoopTight M)
  mRaw.weaken (fun p => ellLoopFn_init_eq p.1.1 p.1.2 p.2.1 p.2.2)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmEllHat_timeOf_le (M : MulSpec) (p : (ℕ × ℕ) × (ℕ × ℕ)) (hnd : p.2.1 ≤ p.2.2) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length +
      (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    let Mlen := (natEnc p.1.1).length + 2 * (natEnc p.2.2).length
    (tmEllHat M).timeOf p ≤
      2 * 10 ^ 15 * (p.1.2 + 1) * (mulTimeBound M Mlen + W ^ 2) := by
  set P := p.1.1; set K := p.1.2; set num := p.2.1; set den := p.2.2
  set W := (natEnc P).length + (natEnc K).length + (natEnc num).length + (natEnc den).length + 4
  set Mlen := (natEnc P).length + 2 * (natEnc den).length
  set T0 := mulTimeBound M Mlen + W ^ 2
  have hInit : (tmEllInit M).timeOf p ≤ 250000000000 * T0 := (tmEllInit_cost M p hnd).1
  have hnumLeDenL : (natEnc num).length ≤ (natEnc den).length := natEnc_length_mono hnd
  have hInL : (nat4Enc p).length ≤ 12 * W := by rw [nat4Enc_length]; dsimp only [P, K, num, den, W]; omega
  have hNum2L : (natEnc (num * num)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hDen2L : (natEnc (den * den)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hPow0_le_P : (P * num) / den ≤ P := by
    by_cases hd : den = 0
    · simp [hd]
    · calc (P * num) / den ≤ (P * den) / den := Nat.div_le_div_right (Nat.mul_le_mul_left P hnd)
        _ = P := Nat.mul_div_cancel P (Nat.pos_of_ne_zero hd)
  have hPow0L_P : (natEnc ((P * num) / den)).length ≤ (natEnc P).length := natEnc_length_mono hPow0_le_P
  have hOutL : (natEnc (ellHat P K num den)).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (ellHat_le_bound P K num den)
    have h2 := natEnc_length_mul_le (2 * K) P
    have h3 := natEnc_length_mul_le 2 K
    have h2' : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
    dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by dsimp only [W]; nlinarith
  have hW_T0 : W ≤ T0 := by dsimp only [T0]; omega
  set s0 : EllSt := ((num * num, den * den), ((K, 0), ((P * num) / den, 0)))
  have hLoop := (tmEllLoopTight_cost M s0).1
  set Ws0 := (natEnc s0.1.1).length + (natEnc s0.1.2).length +
    (natEnc (s0.2.1.1 + s0.2.1.2)).length + (natEnc s0.2.2.1).length + (natEnc s0.2.2.2).length + 6
  set Ms0 := (natEnc s0.2.2.1).length + (natEnc s0.1.1).length
  have hWs0_le : Ws0 ≤ 3 * W := by
    dsimp only [Ws0, s0]; simp only [add_zero, natEnc_length_zero]
    have := natEnc_length_mul_le num num; have := natEnc_length_mul_le den den; dsimp only [W]; omega
  have hMs0_le : Ms0 ≤ Mlen := by
    dsimp only [Ms0, s0, Mlen]; have := natEnc_length_mul_le num num; omega
  have hM_s0 := mulTimeBound_mono M hMs0_le
  have hWs0_sq : Ws0 ^ 2 ≤ 9 * W ^ 2 := by nlinarith
  have hLoop' : (tmEllLoopTight M).timeOf s0 ≤ 7 * 10 ^ 13 * (K + 1) * (9 * T0) :=
    le_trans hLoop (Nat.mul_le_mul_left _ (by dsimp only [T0]; omega))
  dsimp only [tmEllHat, TM2Spec.weaken]
  have hc := comp_t (tmEllInit M) (tmEllLoopTight M) p hInit hLoop' (l := 60 * W)
    (by simp only [ellStEnc_length, ellLoopFn_init_eq, natEnc_length_zero]; dsimp only [P, K, num, den, W] at *; omega)
  have hK1 : T0 ≤ (K + 1) * T0 := Nat.le_mul_of_pos_left T0 (by omega)
  have hmul1 : 7 * 10 ^ 13 * (K + 1) * (9 * T0) = 63 * 10 ^ 13 * ((K + 1) * T0) := by ring
  have hmul2 : 2 * 10 ^ 15 * (K + 1) * T0 = 2 * 10 ^ 15 * ((K + 1) * T0) := by ring
  rw [hmul1] at hc
  change (TM2Spec.comp (tmEllInit M) (tmEllLoopTight M)).timeOf p ≤ 2 * 10 ^ 15 * (K + 1) * T0
  rw [hmul2]
  exact le_trans hc (by omega)

lemma tmEllHat_spaceOf_le (M : MulSpec) (p : (ℕ × ℕ) × (ℕ × ℕ)) (hnd : p.2.1 ≤ p.2.2) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length +
      (natEnc p.2.1).length + (natEnc p.2.2).length + 4
    let Mlen := (natEnc p.1.1).length + 2 * (natEnc p.2.2).length
    (tmEllHat M).spaceOf p ≤ 300 * mulSpace M Mlen + 25000000 * W := by
  set P := p.1.1; set K := p.1.2; set num := p.2.1; set den := p.2.2
  set W := (natEnc P).length + (natEnc K).length + (natEnc num).length + (natEnc den).length + 4
  set Mlen := (natEnc P).length + 2 * (natEnc den).length
  set MS := mulSpace M Mlen
  have hInit : (tmEllInit M).spaceOf p ≤ 20 * MS + 500000 * W := (tmEllInit_cost M p hnd).2
  have hnumLeDenL : (natEnc num).length ≤ (natEnc den).length := natEnc_length_mono hnd
  have hInL : (nat4Enc p).length ≤ 12 * W := by rw [nat4Enc_length]; dsimp only [P, K, num, den, W]; omega
  have hNum2L : (natEnc (num * num)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hDen2L : (natEnc (den * den)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ _) (by dsimp only [W]; omega)
  have hPow0_le_P : (P * num) / den ≤ P := by
    by_cases hd : den = 0
    · simp [hd]
    · calc (P * num) / den ≤ (P * den) / den := Nat.div_le_div_right (Nat.mul_le_mul_left P hnd)
        _ = P := Nat.mul_div_cancel P (Nat.pos_of_ne_zero hd)
  have hPow0L_P : (natEnc ((P * num) / den)).length ≤ (natEnc P).length := natEnc_length_mono hPow0_le_P
  have hOutL : (natEnc (ellHat P K num den)).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (ellHat_le_bound P K num den)
    have h2 := natEnc_length_mul_le (2 * K) P
    have h3 := natEnc_length_mul_le 2 K
    have h2' : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
    dsimp only [W]; omega
  set s0 : EllSt := ((num * num, den * den), ((K, 0), ((P * num) / den, 0)))
  have hLoop := (tmEllLoopTight_cost M s0).2
  set Ws0 := (natEnc s0.1.1).length + (natEnc s0.1.2).length +
    (natEnc (s0.2.1.1 + s0.2.1.2)).length + (natEnc s0.2.2.1).length + (natEnc s0.2.2.2).length + 6
  set Ms0 := (natEnc s0.2.2.1).length + (natEnc s0.1.1).length
  have hWs0_le : Ws0 ≤ 3 * W := by
    dsimp only [Ws0, s0]; simp only [add_zero, natEnc_length_zero]
    have := natEnc_length_mul_le num num; have := natEnc_length_mul_le den den; dsimp only [W]; omega
  have hMs0_le : Ms0 ≤ Mlen := by
    dsimp only [Ms0, s0, Mlen]; have := natEnc_length_mul_le num num; omega
  have hMS_s0 := mulSpace_mono M hMs0_le
  have hLoop' : (tmEllLoopTight M).spaceOf s0 ≤ 200 * MS + 18000000 * W := le_trans hLoop (by omega)
  dsimp only [tmEllHat, TM2Spec.weaken]
  exact comp_s_flat (tmEllInit M) (tmEllLoopTight M) p hInit hLoop' (l := 60 * W) (s := 300 * MS + 25000000 * W)
    (by simp only [ellStEnc_length, ellLoopFn_init_eq, natEnc_length_zero]; dsimp only [P, K, num, den, W] at *; omega)
    (by omega) (by omega)

attribute [irreducible] tmEllHat

/-! #### `tmLogApprox (M)` -/

private noncomputable def tmLogApproxPK :
    TM2Spec nat3Enc nat2Enc (fun p => (logApproxP p.1, logApproxK p.1)) :=
  let mL := TM2Spec.fst natEnc nat2Enc
  let m2L := TM2Spec.comp mL tmNatShiftL1
  let m4L := TM2Spec.comp m2L tmNatShiftL1
  let mExpP := TM2Spec.comp (TM2Spec.pair m4L (TM2Spec.const nat3Enc natEnc 24)) tmNatAdd
  let mP := TM2Spec.comp mExpP tmPow2
  let mK := TM2Spec.comp (TM2Spec.pair m2L (TM2Spec.const nat3Enc natEnc 16)) tmNatAdd
  let m := TM2Spec.pair mP mK
  m.weaken (fun p => by
    change (2 ^ (2 * (2 * p.1) + 24), 2 * p.1 + 16) = (logApproxP p.1, logApproxK p.1)
    dsimp only [logApproxP, logApproxK]
    rw [show 2 * (2 * p.1) + 24 = 4 * p.1 + 24 by ring])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogApproxPK_cost (p : ℕ × (ℕ × ℕ)) :
    let W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
    tmLogApproxPK.timeOf p ≤ 12 * 10 ^ 8 * W ^ 2 ∧
    tmLogApproxPK.spaceOf p ≤ 300000 * W := by
  set L := p.1; set W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
  have hLW : L ≤ W := by dsimp only [W]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) hLW
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hInL : (pairBitEnc natEnc nat2Enc p).length ≤ 10 * W := by
    change (nat3Enc p).length ≤ 10 * W; rw [nat3Enc_length]; dsimp only [L, W] at *; omega
  have hInL' : (nat3Enc p).length ≤ 10 * W := hInL
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  have h24L : (natEnc 24).length = 5 := by rw [natEnc_length]; decide
  have h16L : (natEnc 16).length = 5 := by rw [natEnc_length]; decide
  have h2LL : (natEnc (2 * L)).length ≤ W + 2 := by have := natEnc_length_mul_le 2 L; omega
  have h4LL : (natEnc (2 * (2 * L))).length ≤ W + 4 := by have := natEnc_length_mul_le 2 (2 * L); omega
  have hExpPL : (natEnc (2 * (2 * L) + 24)).length ≤ W + 8 := by
    have := natEnc_length_add_le (2 * (2 * L)) 24; omega
  have hPL : (natEnc (2 ^ (2 * (2 * L) + 24))).length ≤ 4 * W + 25 := by rw [natEnc_length_pow2]; omega
  have hKL : (natEnc (2 * L + 16)).length ≤ W + 6 := by have := natEnc_length_add_le (2 * L) 16; omega
  dsimp only [tmLogApproxPK, TM2Spec.weaken]
  constructor
  · have hP1 : (TM2Spec.fst natEnc nat2Enc).timeOf p ≤ 100 * W := by
      simp only [tm2Spec_fst_timeOf, nat2Enc_length]; dsimp only [L, W] at *; omega
    have h2Lt := le_trans (comp_t _ tmNatShiftL1 p hP1 (tmNatShiftL1_timeOf_le L) (l := 20 * W) (by dsimp only [L] at *; omega))
      (show _ ≤ 1000 * W by omega)
    have h4Lt := le_trans (comp_t _ tmNatShiftL1 p h2Lt (tmNatShiftL1_timeOf_le (2 * L)) (l := 20 * W) (by dsimp only [L] at *; omega))
      (show _ ≤ 3000 * W by omega)
    have hExpPt := by
      have hp := pair_t _ (TM2Spec.const nat3Enc natEnc 24) p h4Lt le_rfl (l := 30 * W) (by rw [h24L]; dsimp only [L] at *; omega)
      simp only [tm2Spec_const_timeOf] at hp
      have hc := comp_t _ tmNatAdd p (le_trans hp (show _ ≤ 8000 * W by omega)) (tmNatAdd_timeOf_le (2 * (2 * L), 24))
        (l := 50 * W) (by simp only [pairBitEnc_length, h24L]; dsimp only [L] at *; omega)
      exact le_trans hc (show _ ≤ 20000 * W by dsimp only; rw [h24L]; omega)
    have hPt := by
      have hp2 := tmPow2_timeOf_le (2 * (2 * L) + 24)
      have hsq : (2 * (2 * L) + 24 + 1) ^ 2 ≤ 900 * W ^ 2 := by nlinarith only [hLW, hW1]
      have hc := comp_t _ tmPow2 p hExpPt (le_trans hp2 (show _ ≤ 226000000 * W ^ 2 by nlinarith only [hsq, hW1, hWleW2]))
        (l := 60 * W) (by dsimp only [L] at *; omega)
      exact le_trans hc (show _ ≤ 5 * 10 ^ 8 * W ^ 2 by omega)
    have hKt := by
      have hp := pair_t _ (TM2Spec.const nat3Enc natEnc 16) p h2Lt le_rfl (l := 30 * W) (by rw [h16L]; dsimp only [L] at *; omega)
      simp only [tm2Spec_const_timeOf] at hp
      have hc := comp_t _ tmNatAdd p (le_trans hp (show _ ≤ 4000 * W by omega)) (tmNatAdd_timeOf_le (2 * L, 16))
        (l := 50 * W) (by simp only [pairBitEnc_length, h16L]; dsimp only [L] at *; omega)
      exact le_trans hc (show _ ≤ 10000 * W ^ 2 by dsimp only; rw [h16L]; omega)
    exact le_trans (pair_t _ _ p hPt hKt (l := 60 * W) (by dsimp only [L] at *; omega)) (by omega)
  · have hP1 : (TM2Spec.fst natEnc nat2Enc).spaceOf p ≤ 100 * W := by
      simp only [tm2Spec_fst_spaceOf, nat2Enc_length]; dsimp only [L, W] at *; omega
    have h2Ls := comp_s_flat _ tmNatShiftL1 p hP1 (tmNatShiftL1_spaceOf_le L) (l := 20 * W) (s := 500 * W)
      (by dsimp only [L] at *; omega) (by omega) (by omega)
    have h4Ls := comp_s_flat _ tmNatShiftL1 p h2Ls (tmNatShiftL1_spaceOf_le (2 * L)) (l := 20 * W) (s := 1000 * W)
      (by dsimp only [L] at *; omega) (by omega) (by omega)
    have hExpPs := by
      have hp := pair_s_flat _ (TM2Spec.const nat3Enc natEnc 24) p h4Ls le_rfl (l := 30 * W) (s := 1500 * W)
        (by rw [h24L]; dsimp only [L] at *; omega) (by omega) (by simp only [tm2Spec_const_spaceOf, h24L]; omega)
      exact comp_s_flat _ tmNatAdd p hp (tmNatAdd_spaceOf_le (2 * (2 * L), 24)) (l := 50 * W) (s := 3000 * W)
        (by simp only [pairBitEnc_length, h24L]; dsimp only [L] at *; omega) (by omega) (by dsimp only; rw [h24L]; omega)
    have hPs := comp_s_flat _ tmPow2 p hExpPs (tmPow2_spaceOf_le (2 * (2 * L) + 24)) (l := 60 * W) (s := 200000 * W)
      (by dsimp only [L] at *; omega) (by omega) (by omega)
    have hKs := by
      have hp := pair_s_flat _ (TM2Spec.const nat3Enc natEnc 16) p h2Ls le_rfl (l := 30 * W) (s := 1000 * W)
        (by rw [h16L]; dsimp only [L] at *; omega) (by omega) (by simp only [tm2Spec_const_spaceOf, h16L]; omega)
      exact comp_s_flat _ tmNatAdd p hp (tmNatAdd_spaceOf_le (2 * L, 16)) (l := 50 * W) (s := 2000 * W)
        (by simp only [pairBitEnc_length, h16L]; dsimp only [L] at *; omega) (by omega) (by dsimp only; rw [h16L]; omega)
    exact pair_s_flat _ _ p hPs hKs (l := 60 * W) (s := 300000 * W) (by dsimp only [L] at *; omega) (by omega) (by omega)

attribute [irreducible] tmLogApproxPK

private noncomputable def tmLogApproxND :
    TM2Spec nat3Enc nat2Enc (fun p => (p.2.2 - 2 ^ Nat.log 2 p.2.2, p.2.2 + 2 ^ Nat.log 2 p.2.2)) :=
  let mX := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let m2A := TM2Spec.comp (TM2Spec.comp mX tmNatLog2) tmPow2
  let mNum := TM2Spec.comp (TM2Spec.pair mX m2A) tmNatSub
  let mDen := TM2Spec.comp (TM2Spec.pair mX m2A) tmNatAdd
  let m := TM2Spec.pair mNum mDen
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogApproxND_cost (p : ℕ × (ℕ × ℕ)) :
    let W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
    tmLogApproxND.timeOf p ≤ 9 * 10 ^ 7 * W ^ 2 ∧
    tmLogApproxND.spaceOf p ≤ 120000 * W := by
  set x := p.2.2; set W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
  set a := Nat.log 2 x
  have hXL : (natEnc x).length ≤ W := by dsimp only [x, W]; omega
  have hTL : (natEnc p.2.1).length ≤ W := by dsimp only [W]; omega
  have hLL : (natEnc p.1).length ≤ W := le_trans (natEnc_length_le_self p.1) (by dsimp only [W]; omega)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hInL : (pairBitEnc natEnc nat2Enc p).length ≤ 10 * W := by
    change (nat3Enc p).length ≤ 10 * W; rw [nat3Enc_length]; dsimp only [x, W] at *; omega
  have hInL' : (nat3Enc p).length ≤ 10 * W := hInL
  have ha_le : a ≤ W := by
    have : Nat.log 2 x ≤ (natEnc x).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    omega
  have haL : (natEnc a).length ≤ W := le_trans (natEnc_length_le_self a) ha_le
  have h2aL : (natEnc (2 ^ a)).length ≤ W + 1 := by rw [natEnc_length_pow2]; omega
  have hnumL : (natEnc (x - 2 ^ a)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hXL
  have hdenL : (natEnc (x + 2 ^ a)).length ≤ W + 2 := by have := natEnc_length_add_le x (2 ^ a); omega
  dsimp only [tmLogApproxND, TM2Spec.weaken]
  constructor
  · have hSnd : (TM2Spec.snd natEnc nat2Enc).timeOf p ≤ 100 * W := by
      simp only [tm2Spec_snd_timeOf, nat2Enc_length]; dsimp only [x, W] at *; omega
    have hXt : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 800 * W := by
      have hc := comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p hSnd le_rfl (l := 20 * W)
        (by simp only [nat2Enc_length]; dsimp only [x, W] at *; omega)
      simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by dsimp only [x, W] at *; omega)
    have hXt2 := le_trans hXt (show _ ≤ 800 * W ^ 2 by omega)
    have hAt := le_trans (comp_t _ tmNatLog2 p hXt (tmNatLog2_timeOf_le x) (l := 20 * W) (by dsimp only [x, a] at *; omega))
      (show _ ≤ 3000 * W by omega)
    have h2At := by
      have hp2 := tmPow2_timeOf_le a
      have hsq : (a + 1) ^ 2 ≤ 4 * W ^ 2 := by nlinarith only [ha_le, hW1]
      have hc := comp_t _ tmPow2 p hAt (le_trans hp2 (show _ ≤ 1010000 * W ^ 2 by nlinarith only [hsq, hW1, hWleW2]))
        (l := 20 * W) (by dsimp only [x, a] at *; omega)
      exact le_trans hc (show _ ≤ 3 * 10 ^ 6 * W ^ 2 by omega)
    have hNumt := by
      have hp := le_trans (pair_t _ _ p hXt2 h2At (l := 20 * W) (by dsimp only [x, a] at *; omega))
        (show _ ≤ 6200000 * W ^ 2 by omega)
      have hc := comp_t _ tmNatSub p hp (tmNatSub_timeOf_le (x, 2 ^ a)) (l := 20 * W)
        (by simp only [pairBitEnc_length]; dsimp only [x, a] at *; omega)
      exact le_trans hc (show _ ≤ 2 * 10 ^ 7 * W ^ 2 by dsimp only; omega)
    have hDent := by
      have hp := le_trans (pair_t _ _ p hXt2 h2At (l := 20 * W) (by dsimp only [x, a] at *; omega))
        (show _ ≤ 6200000 * W ^ 2 by omega)
      have hc := comp_t _ tmNatAdd p hp (tmNatAdd_timeOf_le (x, 2 ^ a)) (l := 20 * W)
        (by simp only [pairBitEnc_length]; dsimp only [x, a] at *; omega)
      exact le_trans hc (show _ ≤ 2 * 10 ^ 7 * W ^ 2 by dsimp only; omega)
    exact le_trans (pair_t _ _ p hNumt hDent (l := 20 * W) (by dsimp only [x, a] at *; omega)) (by omega)
  · have hSnd : (TM2Spec.snd natEnc nat2Enc).spaceOf p ≤ 100 * W := by
      simp only [tm2Spec_snd_spaceOf, nat2Enc_length]; dsimp only [x, W] at *; omega
    have hXs := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p hSnd le_rfl (l := 20 * W)
      (s := 300 * W) (by simp only [nat2Enc_length]; dsimp only [x, W] at *; omega) (by omega)
      (by simp only [tm2Spec_snd_spaceOf]; dsimp only [x, W] at *; omega)
    have hAs := comp_s_flat _ tmNatLog2 p hXs (tmNatLog2_spaceOf_le x) (l := 20 * W) (s := 1000 * W)
      (by dsimp only [x, a] at *; omega) (by omega) (by omega)
    have h2As := comp_s_flat _ tmPow2 p hAs (tmPow2_spaceOf_le a) (l := 20 * W) (s := 20000 * W)
      (by dsimp only [x, a] at *; omega) (by omega) (by omega)
    have hNums := by
      have hp := pair_s_flat _ _ p hXs h2As (l := 20 * W) (s := 25000 * W) (by dsimp only [x, a] at *; omega) (by omega) (by omega)
      exact comp_s_flat _ tmNatSub p hp (tmNatSub_spaceOf_le (x, 2 ^ a)) (l := 20 * W) (s := 50000 * W)
        (by simp only [pairBitEnc_length]; dsimp only [x, a] at *; omega) (by omega) (by dsimp only; omega)
    have hDens := by
      have hp := pair_s_flat _ _ p hXs h2As (l := 20 * W) (s := 25000 * W) (by dsimp only [x, a] at *; omega) (by omega) (by omega)
      exact comp_s_flat _ tmNatAdd p hp (tmNatAdd_spaceOf_le (x, 2 ^ a)) (l := 20 * W) (s := 50000 * W)
        (by simp only [pairBitEnc_length]; dsimp only [x, a] at *; omega) (by omega) (by dsimp only; omega)
    exact pair_s_flat _ _ p hNums hDens (l := 20 * W) (s := 120000 * W) (by dsimp only [x, a] at *; omega) (by omega) (by omega)

attribute [irreducible] tmLogApproxND

private noncomputable def tmLogApproxE1 (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun p =>
      ellHat (logApproxP p.1) (logApproxK p.1) (p.2.2 - 2 ^ Nat.log 2 p.2.2) (p.2.2 + 2 ^ Nat.log 2 p.2.2)) :=
  let m := TM2Spec.comp (TM2Spec.pair tmLogApproxPK tmLogApproxND) (tmEllHat M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmLogApproxE2 (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun p => ellHat (logApproxP p.1) (logApproxK p.1) 1 3) :=
  let m13 := TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) (TM2Spec.const nat3Enc natEnc 3)
  let m := TM2Spec.comp (TM2Spec.pair tmLogApproxPK m13) (tmEllHat M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogApproxE12_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
    let M0 := mulTimeBound M (10 * W + 60)
    let MS := mulSpace M (10 * W + 60)
    ((tmLogApproxE1 M).timeOf p ≤ 3 * 10 ^ 20 * (W * (M0 + W ^ 2)) ∧
     (tmLogApproxE1 M).spaceOf p ≤ 1000 * MS + 2 * 10 ^ 9 * W) ∧
    ((tmLogApproxE2 M).timeOf p ≤ 3 * 10 ^ 20 * (W * (M0 + W ^ 2)) ∧
     (tmLogApproxE2 M).spaceOf p ≤ 1000 * MS + 2 * 10 ^ 9 * W) := by
  set L := p.1; set x := p.2.2
  set W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  set U := W * (M0 + W ^ 2)
  set P := logApproxP L; set K := logApproxK L
  set a := Nat.log 2 x; set num := x - 2 ^ a; set den := x + 2 ^ a
  have hLW : L ≤ W := by dsimp only [W]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) hLW
  have hTL : (natEnc p.2.1).length ≤ W := by dsimp only [W]; omega
  have hXL : (natEnc x).length ≤ W := by dsimp only [x, W]; omega
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW2_U : W ^ 2 ≤ U := le_trans (by nlinarith only [hW1] : W ^ 2 ≤ W * W ^ 2) (Nat.mul_le_mul_left W (Nat.le_add_left _ _))
  have hW_U : W ≤ U := le_trans hWleW2 hW2_U
  have hInL : (nat3Enc p).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [L, x, W] at *; omega
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have h3L : (natEnc 3).length = 2 := by rw [natEnc_length]; decide
  have h16L : (natEnc 16).length = 5 := by rw [natEnc_length]; decide
  have hPL : (natEnc P).length ≤ 4 * W + 25 := by dsimp only [P, logApproxP]; rw [natEnc_length_pow2]; omega
  have hKL : (natEnc K).length ≤ W + 6 := by
    dsimp only [K, logApproxK]; have := natEnc_length_add_le (2 * L) 16; have := natEnc_length_mul_le 2 L
    have := natEnc_length_le_self L; omega
  have hK1 : K + 1 ≤ 19 * W := by dsimp only [K, logApproxK]; omega
  have ha_le : a ≤ W := by
    have : Nat.log 2 x ≤ (natEnc x).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    omega
  have h2aL : (natEnc (2 ^ a)).length ≤ W + 1 := by rw [natEnc_length_pow2]; omega
  have hnum_le_den : num ≤ den := le_trans (Nat.sub_le x (2 ^ a)) (Nat.le_add_right x (2 ^ a))
  have hnumL : (natEnc num).length ≤ W := by dsimp only [num]; exact le_trans (natEnc_length_sub_le x (2 ^ a)) hXL
  have hdenL : (natEnc den).length ≤ W + 2 := by dsimp only [den]; have := natEnc_length_add_le x (2 ^ a); omega
  have hE1L : (natEnc (ellHat P K num den)).length ≤ 5 * W + 34 := by
    have := natEnc_length_mono (ellHat_le_bound P K num den)
    have := natEnc_length_mul_le (2 * K) P; have := natEnc_length_mul_le 2 K; omega
  have hE2L : (natEnc (ellHat P K 1 3)).length ≤ 5 * W + 34 := by
    have := natEnc_length_mono (ellHat_le_bound P K 1 3)
    have := natEnc_length_mul_le (2 * K) P; have := natEnc_length_mul_le 2 K; omega
  have hPKt : tmLogApproxPK.timeOf p ≤ 12 * 10 ^ 8 * W ^ 2 := (tmLogApproxPK_cost p).1
  have hPKs : tmLogApproxPK.spaceOf p ≤ 300000 * W := (tmLogApproxPK_cost p).2
  have hNDt : tmLogApproxND.timeOf p ≤ 9 * 10 ^ 7 * W ^ 2 := (tmLogApproxND_cost p).1
  have hNDs : tmLogApproxND.spaceOf p ≤ 120000 * W := (tmLogApproxND_cost p).2
  constructor
  · dsimp only [tmLogApproxE1, TM2Spec.weaken]
    set We := (natEnc P).length + (natEnc K).length + (natEnc num).length + (natEnc den).length + 4
    set Me := (natEnc P).length + 2 * (natEnc den).length
    have hWe : We ≤ 45 * W := by dsimp only [We]; omega
    have hMe : Me ≤ 10 * W + 60 := by dsimp only [Me]; omega
    have hWe2 : We ^ 2 ≤ 2025 * W ^ 2 := by nlinarith only [hWe]
    constructor
    · have hArg := le_trans (pair_t tmLogApproxPK tmLogApproxND p hPKt hNDt (l := 120 * W)
        (by rw [nat2Enc_length, nat2Enc_length]; dsimp only [L, x, P, K, a, num, den] at *; omega))
        (show _ ≤ 3 * 10 ^ 9 * W ^ 2 by omega)
      have hell := tmEllHat_timeOf_le M ((P, K), (num, den)) hnum_le_den
      have hMm := mulTimeBound_mono M hMe
      have hell' : (tmEllHat M).timeOf ((P, K), (num, den)) ≤ 10 ^ 20 * U := by
        have h1 := Nat.mul_le_mul hK1 (show mulTimeBound M Me + We ^ 2 ≤ 2025 * (M0 + W ^ 2) by omega)
        have h2 : 2 * 10 ^ 15 * (K + 1) * (mulTimeBound M Me + We ^ 2) ≤ 2 * 10 ^ 15 * ((19 * W) * (2025 * (M0 + W ^ 2))) := by
          calc _ = 2 * 10 ^ 15 * ((K + 1) * (mulTimeBound M Me + We ^ 2)) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ h1
        have h3 : 2 * 10 ^ 15 * ((19 * W) * (2025 * (M0 + W ^ 2))) ≤ 10 ^ 20 * U := by
          have : 2 * 10 ^ 15 * ((19 * W) * (2025 * (M0 + W ^ 2))) = 7695 * 10 ^ 16 * U := by dsimp only [U]; ring
          omega
        exact le_trans hell (le_trans h2 h3)
      have hArg' : (TM2Spec.pair tmLogApproxPK tmLogApproxND).timeOf p ≤ 3 * 10 ^ 9 * U :=
        le_trans hArg (show _ ≤ 3 * 10 ^ 9 * U by omega)
      have hc := comp_t _ (tmEllHat M) p hArg' hell' (l := 250 * W)
        (by rw [nat4Enc_length]; dsimp only [L, x, P, K, a, num, den] at *; omega)
      change _ ≤ 3 * 10 ^ 20 * U
      exact le_trans hc (by omega)
    · have hArg := pair_s_flat tmLogApproxPK tmLogApproxND p hPKs hNDs (l := 120 * W) (s := 500000 * W)
        (by rw [nat2Enc_length, nat2Enc_length]; dsimp only [L, x, P, K, a, num, den] at *; omega) (by omega) (by omega)
      have hell : (tmEllHat M).spaceOf ((P, K), (num, den)) ≤ 300 * mulSpace M Me + 25000000 * We :=
        tmEllHat_spaceOf_le M ((P, K), (num, den)) hnum_le_den
      have hMs := mulSpace_mono M hMe
      exact comp_s_flat _ (tmEllHat M) p hArg (le_trans hell (show _ ≤ 300 * MS + 1200000000 * W by omega))
        (l := 250 * W) (s := 1000 * MS + 2 * 10 ^ 9 * W)
        (by rw [nat4Enc_length]; dsimp only [L, x, P, K, a, num, den] at *; omega) (by omega) (by omega)
  · dsimp only [tmLogApproxE2, TM2Spec.weaken]
    set We := (natEnc P).length + (natEnc K).length + (natEnc 1).length + (natEnc 3).length + 4
    set Me := (natEnc P).length + 2 * (natEnc 3).length
    have hWe : We ≤ 45 * W := by dsimp only [We]; rw [h1L, h3L]; omega
    have hMe : Me ≤ 10 * W + 60 := by dsimp only [Me]; rw [h3L]; omega
    have hWe2 : We ^ 2 ≤ 2025 * W ^ 2 := by nlinarith only [hWe]
    constructor
    · have h13 := pair_t (TM2Spec.const nat3Enc natEnc 1) (TM2Spec.const nat3Enc natEnc 3) p le_rfl le_rfl
        (l := 20 * W) (by rw [h1L, h3L]; omega)
      simp only [tm2Spec_const_timeOf] at h13
      have h13' := le_trans h13 (show _ ≤ 1000 * W ^ 2 by omega)
      have hArg := le_trans (pair_t tmLogApproxPK _ p hPKt h13' (l := 120 * W)
        (by rw [nat2Enc_length, pairBitEnc_length natEnc natEnc, h1L, h3L]; dsimp only [L, P, K] at *; omega))
        (show _ ≤ 3 * 10 ^ 9 * U by omega)
      have hell := tmEllHat_timeOf_le M ((P, K), (1, 3)) (show 1 ≤ 3 by decide)
      have hMm := mulTimeBound_mono M hMe
      have hell' : (tmEllHat M).timeOf ((P, K), (1, 3)) ≤ 10 ^ 20 * U := by
        have h1 := Nat.mul_le_mul hK1 (show mulTimeBound M Me + We ^ 2 ≤ 2025 * (M0 + W ^ 2) by omega)
        have h2 : 2 * 10 ^ 15 * (K + 1) * (mulTimeBound M Me + We ^ 2) ≤ 2 * 10 ^ 15 * ((19 * W) * (2025 * (M0 + W ^ 2))) := by
          calc _ = 2 * 10 ^ 15 * ((K + 1) * (mulTimeBound M Me + We ^ 2)) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ h1
        have h3 : 2 * 10 ^ 15 * ((19 * W) * (2025 * (M0 + W ^ 2))) ≤ 10 ^ 20 * U := by
          have : 2 * 10 ^ 15 * ((19 * W) * (2025 * (M0 + W ^ 2))) = 7695 * 10 ^ 16 * U := by dsimp only [U]; ring
          omega
        exact le_trans hell (le_trans h2 h3)
      have hc := comp_t _ (tmEllHat M) p hArg hell' (l := 250 * W)
        (by rw [nat4Enc_length, h1L, h3L]; dsimp only [L, P, K] at *; omega)
      change _ ≤ 3 * 10 ^ 20 * U
      exact le_trans hc (by omega)
    · have h13 := pair_s_flat (TM2Spec.const nat3Enc natEnc 1) (TM2Spec.const nat3Enc natEnc 3) p le_rfl le_rfl
        (l := 20 * W) (s := 200 * W) (by rw [h1L, h3L]; omega)
        (by simp only [tm2Spec_const_spaceOf, h1L]; omega) (by simp only [tm2Spec_const_spaceOf, h3L]; omega)
      have hArg := pair_s_flat tmLogApproxPK _ p hPKs h13 (l := 120 * W) (s := 500000 * W)
        (by rw [nat2Enc_length, pairBitEnc_length natEnc natEnc, h1L, h3L]; dsimp only [L, P, K] at *; omega)
        (by omega) (by omega)
      have hell : (tmEllHat M).spaceOf ((P, K), (1, 3)) ≤ 300 * mulSpace M Me + 25000000 * We :=
        tmEllHat_spaceOf_le M ((P, K), (1, 3)) (show 1 ≤ 3 by decide)
      have hMs := mulSpace_mono M hMe
      exact comp_s_flat _ (tmEllHat M) p hArg (le_trans hell (show _ ≤ 300 * MS + 1200000000 * W by omega))
        (l := 250 * W) (s := 1000 * MS + 2 * 10 ^ 9 * W)
        (by rw [nat4Enc_length, h1L, h3L]; dsimp only [L, P, K] at *; omega) (by omega) (by omega)

attribute [irreducible] tmLogApproxE1 tmLogApproxE2

private noncomputable def tmLogApproxFrac (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun p =>
      (p.2.1 * ellHat (logApproxP p.1) (logApproxK p.1) (p.2.2 - 2 ^ Nat.log 2 p.2.2) (p.2.2 + 2 ^ Nat.log 2 p.2.2)) /
        ellHat (logApproxP p.1) (logApproxK p.1) 1 3) :=
  let mT := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mTE1 := TM2Spec.comp (TM2Spec.pair mT (tmLogApproxE1 M)) (tmNatMul M)
  let m := TM2Spec.comp (TM2Spec.pair mTE1 (tmLogApproxE2 M)) tmNatDiv
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogApproxFrac_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
    let M0 := mulTimeBound M (10 * W + 60)
    let MS := mulSpace M (10 * W + 60)
    (tmLogApproxFrac M).timeOf p ≤ 10 ^ 22 * (W * (M0 + W ^ 2)) ∧
    (tmLogApproxFrac M).spaceOf p ≤ 4000 * MS + 5 * 10 ^ 9 * W := by
  set W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  set U := W * (M0 + W ^ 2)
  set E1 := ellHat (logApproxP p.1) (logApproxK p.1) (p.2.2 - 2 ^ Nat.log 2 p.2.2) (p.2.2 + 2 ^ Nat.log 2 p.2.2)
  set E2 := ellHat (logApproxP p.1) (logApproxK p.1) 1 3
  have hLW : p.1 ≤ W := by dsimp only [W]; omega
  have hLL : (natEnc p.1).length ≤ W := le_trans (natEnc_length_le_self p.1) hLW
  have hTL : (natEnc p.2.1).length ≤ W := by dsimp only [W]; omega
  have hXL : (natEnc p.2.2).length ≤ W := by dsimp only [W]; omega
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hW2_U : W ^ 2 ≤ U := le_trans (by nlinarith only [hW1] : W ^ 2 ≤ W * W ^ 2) (Nat.mul_le_mul_left W (Nat.le_add_left _ _))
  have hM0_U : M0 ≤ U := le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hW1)
  have hInL : (pairBitEnc natEnc nat2Enc p).length ≤ 10 * W := by
    change (nat3Enc p).length ≤ 10 * W; rw [nat3Enc_length]; dsimp only [W] at *; omega
  have hInL' : (nat3Enc p).length ≤ 10 * W := hInL
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  have h16L : (natEnc 16).length = 5 := by rw [natEnc_length]; decide
  have hPL : (natEnc (logApproxP p.1)).length ≤ 4 * W + 25 := by dsimp only [logApproxP]; rw [natEnc_length_pow2]; omega
  have hKL : (natEnc (logApproxK p.1)).length ≤ W + 6 := by
    dsimp only [logApproxK]; have := natEnc_length_add_le (2 * p.1) 16; have := natEnc_length_mul_le 2 p.1; omega
  have hE1L : (natEnc E1).length ≤ 5 * W + 34 := by
    dsimp only [E1]; have := natEnc_length_mono (ellHat_le_bound (logApproxP p.1) (logApproxK p.1) (p.2.2 - 2 ^ Nat.log 2 p.2.2) (p.2.2 + 2 ^ Nat.log 2 p.2.2))
    have := natEnc_length_mul_le (2 * logApproxK p.1) (logApproxP p.1); have := natEnc_length_mul_le 2 (logApproxK p.1); omega
  have hE2L : (natEnc E2).length ≤ 5 * W + 34 := by
    dsimp only [E2]; have := natEnc_length_mono (ellHat_le_bound (logApproxP p.1) (logApproxK p.1) 1 3)
    have := natEnc_length_mul_le (2 * logApproxK p.1) (logApproxP p.1); have := natEnc_length_mul_le 2 (logApproxK p.1); omega
  have hTE1L : (natEnc (p.2.1 * E1)).length ≤ 6 * W + 34 := le_trans (natEnc_length_mul_le p.2.1 E1) (by omega)
  have hFracL : (natEnc ((p.2.1 * E1) / E2)).length ≤ 6 * W + 34 := le_trans (natEnc_length_div_le _ _) hTE1L
  dsimp only [E1, E2] at hE1L hE2L hTE1L hFracL
  have hE1t : (tmLogApproxE1 M).timeOf p ≤ 3 * 10 ^ 20 * U := (tmLogApproxE12_cost M p).1.1
  have hE1s : (tmLogApproxE1 M).spaceOf p ≤ 1000 * MS + 2 * 10 ^ 9 * W := (tmLogApproxE12_cost M p).1.2
  have hE2t : (tmLogApproxE2 M).timeOf p ≤ 3 * 10 ^ 20 * U := (tmLogApproxE12_cost M p).2.1
  have hE2s : (tmLogApproxE2 M).spaceOf p ≤ 1000 * MS + 2 * 10 ^ 9 * W := (tmLogApproxE12_cost M p).2.2
  dsimp only [tmLogApproxFrac, TM2Spec.weaken]
  constructor
  · have hSnd : (TM2Spec.snd natEnc nat2Enc).timeOf p ≤ 100 * W := by
      simp only [tm2Spec_snd_timeOf, nat2Enc_length]; omega
    have hTt : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 800 * W := by
      have hc := comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p hSnd le_rfl (l := 20 * W)
        (by simp only [nat2Enc_length]; omega)
      simp only [tm2Spec_fst_timeOf] at hc; exact le_trans hc (by omega)
    have hTE1t := by
      have hTt' := le_trans hTt (show _ ≤ 800 * U by omega)
      have hp := le_trans (pair_t _ (tmLogApproxE1 M) p hTt' hE1t (l := 60 * W) (by omega))
        (show _ ≤ 7 * 10 ^ 20 * U by omega)
      have hm := le_mulTimeBound M (show (natEnc p.2.1).length + (natEnc E1).length ≤ 10 * W + 60 by dsimp only [E1]; omega)
      have hc := comp_t _ (tmNatMul M) p hp (tmNatMul_timeOf_le M (p.2.1, E1)) (l := 120 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
      exact le_trans hc (show _ ≤ 2 * 10 ^ 21 * U by dsimp only [M0, E1] at *; omega)
    have hp := le_trans (pair_t _ (tmLogApproxE2 M) p hTE1t hE2t (l := 120 * W) (by dsimp only; omega))
      (show _ ≤ 47 * 10 ^ 20 * U by omega)
    have hsq : ((natEnc (p.2.1 * E1)).length + (natEnc E2).length + 1) ^ 2 ≤ 6400 * W ^ 2 := by
      dsimp only [E1, E2]; nlinarith only [hTE1L, hE2L, hW1]
    have hdiv := le_trans (tmNatDiv_timeOf_le (p.2.1 * E1, E2)) (show _ ≤ 3 * 10 ^ 12 * U by dsimp only; omega)
    have hc := comp_t _ tmNatDiv p hp hdiv (l := 250 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
    change _ ≤ 10 ^ 22 * U
    exact le_trans hc (by omega)
  · have hSnd : (TM2Spec.snd natEnc nat2Enc).spaceOf p ≤ 100 * W := by
      simp only [tm2Spec_snd_spaceOf, nat2Enc_length]; omega
    have hTs := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p hSnd le_rfl (l := 20 * W)
      (s := 300 * W) (by simp only [nat2Enc_length]; omega) (by omega)
      (by simp only [tm2Spec_fst_spaceOf]; omega)
    have hTE1s := by
      have hp := pair_s_flat _ (tmLogApproxE1 M) p hTs hE1s (l := 60 * W) (s := 1200 * MS + 25 * 10 ^ 8 * W)
        (by omega) (by omega) (by omega)
      have hm := le_mulSpace M (show (natEnc p.2.1).length + (natEnc E1).length ≤ 10 * W + 60 by dsimp only [E1]; omega)
      exact comp_s_flat _ (tmNatMul M) p hp (tmNatMul_spaceOf_le M (p.2.1, E1)) (l := 120 * W) (s := 2000 * MS + 3 * 10 ^ 9 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by dsimp only [MS, E1] at *; omega)
    have hp := pair_s_flat _ (tmLogApproxE2 M) p hTE1s hE2s (l := 120 * W) (s := 3000 * MS + 4 * 10 ^ 9 * W)
      (by dsimp only; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatDiv p hp (tmNatDiv_spaceOf_le (p.2.1 * E1, E2)) (l := 250 * W) (s := 4000 * MS + 5 * 10 ^ 9 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by dsimp only [E1, E2]; omega)

attribute [irreducible] tmLogApproxFrac

private noncomputable def tmLogApproxNonZero (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun p =>
      p.2.1 * Nat.log 2 p.2.2 +
      (p.2.1 * ellHat (logApproxP p.1) (logApproxK p.1) (p.2.2 - 2 ^ Nat.log 2 p.2.2) (p.2.2 + 2 ^ Nat.log 2 p.2.2)) /
        ellHat (logApproxP p.1) (logApproxK p.1) 1 3) :=
  let mT := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mX := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mTA := TM2Spec.comp (TM2Spec.pair mT (TM2Spec.comp mX tmNatLog2)) (tmNatMul M)
  let m := TM2Spec.comp (TM2Spec.pair mTA (tmLogApproxFrac M)) tmNatAdd
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogApproxNonZero_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
    let M0 := mulTimeBound M (10 * W + 60)
    let MS := mulSpace M (10 * W + 60)
    (tmLogApproxNonZero M).timeOf p ≤ 42 * 10 ^ 21 * (W * (M0 + W ^ 2)) ∧
    (tmLogApproxNonZero M).spaceOf p ≤ 6000 * MS + 7 * 10 ^ 9 * W := by
  set W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  set U := W * (M0 + W ^ 2)
  set a := Nat.log 2 p.2.2
  set F := (p.2.1 * ellHat (logApproxP p.1) (logApproxK p.1) (p.2.2 - 2 ^ a) (p.2.2 + 2 ^ a)) /
    ellHat (logApproxP p.1) (logApproxK p.1) 1 3
  have hLW : p.1 ≤ W := by dsimp only [W]; omega
  have hLL : (natEnc p.1).length ≤ W := le_trans (natEnc_length_le_self p.1) hLW
  have hTL : (natEnc p.2.1).length ≤ W := by dsimp only [W]; omega
  have hXL : (natEnc p.2.2).length ≤ W := by dsimp only [W]; omega
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hM0_U : M0 ≤ U := le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hW1)
  have hInL : (pairBitEnc natEnc nat2Enc p).length ≤ 10 * W := by
    change (nat3Enc p).length ≤ 10 * W; rw [nat3Enc_length]; dsimp only [W] at *; omega
  have hInL' : (nat3Enc p).length ≤ 10 * W := hInL
  have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
  have h16L : (natEnc 16).length = 5 := by rw [natEnc_length]; decide
  have hPL : (natEnc (logApproxP p.1)).length ≤ 4 * W + 25 := by dsimp only [logApproxP]; rw [natEnc_length_pow2]; omega
  have hKL : (natEnc (logApproxK p.1)).length ≤ W + 6 := by
    dsimp only [logApproxK]; have := natEnc_length_add_le (2 * p.1) 16; have := natEnc_length_mul_le 2 p.1; omega
  have ha_le : a ≤ W := by
    have : Nat.log 2 p.2.2 ≤ (natEnc p.2.2).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    omega
  have haL : (natEnc a).length ≤ W := le_trans (natEnc_length_le_self a) ha_le
  have hTAL : (natEnc (p.2.1 * a)).length ≤ 2 * W := le_trans (natEnc_length_mul_le p.2.1 a) (by omega)
  have hFL : (natEnc F).length ≤ 6 * W + 34 := by
    dsimp only [F]
    have hE1L : (natEnc (ellHat (logApproxP p.1) (logApproxK p.1) (p.2.2 - 2 ^ a) (p.2.2 + 2 ^ a))).length ≤ 5 * W + 34 := by
      have := natEnc_length_mono (ellHat_le_bound (logApproxP p.1) (logApproxK p.1) (p.2.2 - 2 ^ a) (p.2.2 + 2 ^ a))
      have := natEnc_length_mul_le (2 * logApproxK p.1) (logApproxP p.1); have := natEnc_length_mul_le 2 (logApproxK p.1); omega
    exact le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_mul_le p.2.1 _) (by omega))
  have hResL : (natEnc (p.2.1 * a + F)).length ≤ 6 * W + 35 := by
    have := natEnc_length_add_le (p.2.1 * a) F; omega
  dsimp only [a, F] at haL hTAL hFL hResL
  have hFt : (tmLogApproxFrac M).timeOf p ≤ 10 ^ 22 * U := (tmLogApproxFrac_cost M p).1
  have hFs : (tmLogApproxFrac M).spaceOf p ≤ 4000 * MS + 5 * 10 ^ 9 * W := (tmLogApproxFrac_cost M p).2
  dsimp only [tmLogApproxNonZero, TM2Spec.weaken]
  constructor
  · have hSnd : (TM2Spec.snd natEnc nat2Enc).timeOf p ≤ 100 * W := by
      simp only [tm2Spec_snd_timeOf, nat2Enc_length]; omega
    have hTt : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 800 * W := by
      have hc := comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p hSnd le_rfl (l := 20 * W)
        (by simp only [nat2Enc_length]; omega)
      simp only [tm2Spec_fst_timeOf] at hc; exact le_trans hc (by omega)
    have hXt : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 800 * W := by
      have hc := comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p hSnd le_rfl (l := 20 * W)
        (by simp only [nat2Enc_length]; omega)
      simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by omega)
    have hAt := le_trans (comp_t _ tmNatLog2 p hXt (tmNatLog2_timeOf_le p.2.2) (l := 20 * W) (by omega))
      (show _ ≤ 3000 * W by omega)
    have hTAt := by
      have hp := le_trans (pair_t _ _ p hTt hAt (l := 20 * W) (by omega)) (show _ ≤ 10000 * W by omega)
      have hm := le_mulTimeBound M (show (natEnc p.2.1).length + (natEnc a).length ≤ 10 * W + 60 by dsimp only [a]; omega)
      have hc := comp_t _ (tmNatMul M) p hp (tmNatMul_timeOf_le M (p.2.1, a)) (l := 20 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
      exact le_trans hc (show _ ≤ 30000 * U by dsimp only [M0, a] at *; omega)
    have hp := le_trans (pair_t _ (tmLogApproxFrac M) p hTAt hFt (l := 120 * W) (by dsimp only; omega))
      (show _ ≤ 201 * 10 ^ 20 * U by omega)
    have hc := comp_t _ tmNatAdd p hp (tmNatAdd_timeOf_le (p.2.1 * a, F)) (l := 250 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
    change _ ≤ 42 * 10 ^ 21 * U
    exact le_trans hc (by dsimp only [a, F]; omega)
  · have hSnd : (TM2Spec.snd natEnc nat2Enc).spaceOf p ≤ 100 * W := by
      simp only [tm2Spec_snd_spaceOf, nat2Enc_length]; omega
    have hTs := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p hSnd le_rfl (l := 20 * W)
      (s := 300 * W) (by simp only [nat2Enc_length]; omega) (by omega)
      (by simp only [tm2Spec_fst_spaceOf]; omega)
    have hXs := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p hSnd le_rfl (l := 20 * W)
      (s := 300 * W) (by simp only [nat2Enc_length]; omega) (by omega)
      (by simp only [tm2Spec_snd_spaceOf]; omega)
    have hAs := comp_s_flat _ tmNatLog2 p hXs (tmNatLog2_spaceOf_le p.2.2) (l := 20 * W) (s := 1000 * W)
      (by omega) (by omega) (by omega)
    have hTAs := by
      have hp := pair_s_flat _ _ p hTs hAs (l := 20 * W) (s := 2000 * W) (by omega) (by omega) (by omega)
      have hm := le_mulSpace M (show (natEnc p.2.1).length + (natEnc a).length ≤ 10 * W + 60 by dsimp only [a]; omega)
      exact comp_s_flat _ (tmNatMul M) p hp (tmNatMul_spaceOf_le M (p.2.1, a)) (l := 20 * W) (s := 2 * MS + 4000 * W)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by dsimp only [MS, a] at *; omega)
    have hp := pair_s_flat _ (tmLogApproxFrac M) p hTAs hFs (l := 120 * W) (s := 5000 * MS + 6 * 10 ^ 9 * W)
      (by dsimp only; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatAdd p hp (tmNatAdd_spaceOf_le (p.2.1 * a, F)) (l := 250 * W)
      (s := 6000 * MS + 7 * 10 ^ 9 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
      (by omega) (by dsimp only [a, F]; omega)

attribute [irreducible] tmLogApproxNonZero

/-- Compute `logApprox L T x` on `FinTM2` from `(L, (T, x))` (`nat3Enc`). -/
noncomputable def tmLogApprox (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun p => logApprox p.1 p.2.1 p.2.2) :=
  let mX := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mX0 := TM2Spec.comp mX tmNatIsZeroLocal
  let mRaw := TM2Spec.cond mX0 (TM2Spec.const nat3Enc natEnc 0) (tmLogApproxNonZero M)
  mRaw.weaken (fun p => by
    dsimp only [logApprox]
    by_cases hx : p.2.2 = 0 <;> simp [hx])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmLogApprox_timeOf_le (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
    (tmLogApprox M).timeOf p ≤
      10 ^ 23 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) := by
  set L := p.1; set T := p.2.1; set x := p.2.2
  set W := max L (max (natEnc T).length (natEnc x).length) + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W * (M0 + W ^ 2)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hW_U : W ≤ U := le_trans (by omega) (Nat.mul_le_mul_left W (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hU_W2 : U ≤ W ^ 2 * (M0 + W ^ 2) := Nat.mul_le_mul_right _ (by nlinarith only [hW1])
  have hInL : (pairBitEnc natEnc nat2Enc p).length ≤ 10 * W := by
    change (nat3Enc p).length ≤ 10 * W; rw [nat3Enc_length]; dsimp only [L, T, x, W] at *; omega
  have hInL' : (nat3Enc p).length ≤ 10 * W := hInL
  have hNZ : (tmLogApproxNonZero M).timeOf p ≤ 42 * 10 ^ 21 * U := (tmLogApproxNonZero_cost M p).1
  have hResL : (natEnc (T * Nat.log 2 x + (T * ellHat (logApproxP L) (logApproxK L) (x - 2 ^ Nat.log 2 x) (x + 2 ^ Nat.log 2 x)) /
      ellHat (logApproxP L) (logApproxK L) 1 3)).length ≤ 6 * W + 35 := by
    have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
    have h16L : (natEnc 16).length = 5 := by rw [natEnc_length]; decide
    have hPL : (natEnc (logApproxP L)).length ≤ 4 * W + 25 := by dsimp only [logApproxP]; rw [natEnc_length_pow2]; dsimp only [W]; omega
    have hKL : (natEnc (logApproxK L)).length ≤ W + 6 := by
      dsimp only [logApproxK]; have := natEnc_length_add_le (2 * L) 16; have := natEnc_length_mul_le 2 L
      have := natEnc_length_le_self L; dsimp only [W]; omega
    have ha_le : Nat.log 2 x ≤ W := by
      have : Nat.log 2 x ≤ (natEnc x).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
      dsimp only [W]; omega
    have haL : (natEnc (Nat.log 2 x)).length ≤ W := le_trans (natEnc_length_le_self _) ha_le
    have hE1L : (natEnc (ellHat (logApproxP L) (logApproxK L) (x - 2 ^ Nat.log 2 x) (x + 2 ^ Nat.log 2 x))).length ≤ 5 * W + 34 := by
      have := natEnc_length_mono (ellHat_le_bound (logApproxP L) (logApproxK L) (x - 2 ^ Nat.log 2 x) (x + 2 ^ Nat.log 2 x))
      have := natEnc_length_mul_le (2 * logApproxK L) (logApproxP L); have := natEnc_length_mul_le 2 (logApproxK L); omega
    have hTAL : (natEnc (T * Nat.log 2 x)).length ≤ 2 * W := le_trans (natEnc_length_mul_le T _) (by dsimp only [W]; omega)
    have hFracL : (natEnc ((T * ellHat (logApproxP L) (logApproxK L) (x - 2 ^ Nat.log 2 x) (x + 2 ^ Nat.log 2 x)) /
        ellHat (logApproxP L) (logApproxK L) 1 3)).length ≤ 6 * W + 34 :=
      le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_mul_le T _) (by dsimp only [W]; omega))
    have := natEnc_length_add_le (T * Nat.log 2 x) ((T * ellHat (logApproxP L) (logApproxK L) (x - 2 ^ Nat.log 2 x) (x + 2 ^ Nat.log 2 x)) /
      ellHat (logApproxP L) (logApproxK L) 1 3)
    omega
  dsimp only [tmLogApprox, TM2Spec.weaken]
  have hSnd : (TM2Spec.snd natEnc nat2Enc).timeOf p ≤ 100 * W := by
    simp only [tm2Spec_snd_timeOf, nat2Enc_length]; dsimp only [L, T, x, W] at *; omega
  have hXt : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 800 * W := by
    have hc := comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p hSnd le_rfl (l := 20 * W)
      (by simp only [nat2Enc_length]; dsimp only [L, T, x, W] at *; omega)
    simp only [tm2Spec_snd_timeOf] at hc; exact le_trans hc (by dsimp only [L, T, x, W] at *; omega)
  have hX0t := le_trans (comp_t _ tmNatIsZeroLocal p hXt (tmNatIsZeroLocal_cost x).1 (l := 20 * W)
    (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L, T, x, W] at *; omega)) (show _ ≤ 4000 * U by omega)
  have hC := cond_t _ (TM2Spec.const nat3Enc natEnc 0) (tmLogApproxNonZero M) p hX0t
    (t1 := 42 * 10 ^ 21 * U)
    (by split_ifs
        · simp only [tm2Spec_const_timeOf]; omega
        · exact hNZ)
    (l := 100 * W)
    (by split_ifs
        · simp only [natEnc_length_zero]; omega
        · dsimp only [L, T, x] at hResL ⊢; omega)
  have hmul : 10 ^ 23 * W ^ 2 * (M0 + W ^ 2) = 10 ^ 23 * (W ^ 2 * (M0 + W ^ 2)) := by ring
  change (TM2Spec.cond _ _ _).timeOf p ≤ 10 ^ 23 * W ^ 2 * (M0 + W ^ 2)
  rw [hmul]
  exact le_trans hC (by omega)

lemma tmLogApprox_spaceOf_le (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
    (tmLogApprox M).spaceOf p ≤
      10000 * mulSpace M (10 * W + 60) + 10 ^ 10 * W ^ 2 := by
  set L := p.1; set T := p.2.1; set x := p.2.2
  set W := max L (max (natEnc T).length (natEnc x).length) + 1
  set MS := mulSpace M (10 * W + 60)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self L) (by dsimp only [W]; omega)
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hInL : (pairBitEnc natEnc nat2Enc p).length ≤ 10 * W := by
    change (nat3Enc p).length ≤ 10 * W; rw [nat3Enc_length]; dsimp only [L, T, x, W] at *; omega
  have hInL' : (nat3Enc p).length ≤ 10 * W := hInL
  have hNZ : (tmLogApproxNonZero M).spaceOf p ≤ 6000 * MS + 7 * 10 ^ 9 * W := (tmLogApproxNonZero_cost M p).2
  have hResL : (natEnc (T * Nat.log 2 x + (T * ellHat (logApproxP L) (logApproxK L) (x - 2 ^ Nat.log 2 x) (x + 2 ^ Nat.log 2 x)) /
      ellHat (logApproxP L) (logApproxK L) 1 3)).length ≤ 6 * W + 35 := by
    have h2L : (natEnc 2).length = 2 := by rw [natEnc_length]; decide
    have h16L : (natEnc 16).length = 5 := by rw [natEnc_length]; decide
    have hPL : (natEnc (logApproxP L)).length ≤ 4 * W + 25 := by dsimp only [logApproxP]; rw [natEnc_length_pow2]; dsimp only [W]; omega
    have hKL : (natEnc (logApproxK L)).length ≤ W + 6 := by
      dsimp only [logApproxK]; have := natEnc_length_add_le (2 * L) 16; have := natEnc_length_mul_le 2 L
      have := natEnc_length_le_self L; dsimp only [W]; omega
    have ha_le : Nat.log 2 x ≤ W := by
      have : Nat.log 2 x ≤ (natEnc x).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
      dsimp only [W]; omega
    have haL : (natEnc (Nat.log 2 x)).length ≤ W := le_trans (natEnc_length_le_self _) ha_le
    have hE1L : (natEnc (ellHat (logApproxP L) (logApproxK L) (x - 2 ^ Nat.log 2 x) (x + 2 ^ Nat.log 2 x))).length ≤ 5 * W + 34 := by
      have := natEnc_length_mono (ellHat_le_bound (logApproxP L) (logApproxK L) (x - 2 ^ Nat.log 2 x) (x + 2 ^ Nat.log 2 x))
      have := natEnc_length_mul_le (2 * logApproxK L) (logApproxP L); have := natEnc_length_mul_le 2 (logApproxK L); omega
    have hTAL : (natEnc (T * Nat.log 2 x)).length ≤ 2 * W := le_trans (natEnc_length_mul_le T _) (by dsimp only [W]; omega)
    have hFracL : (natEnc ((T * ellHat (logApproxP L) (logApproxK L) (x - 2 ^ Nat.log 2 x) (x + 2 ^ Nat.log 2 x)) /
        ellHat (logApproxP L) (logApproxK L) 1 3)).length ≤ 6 * W + 34 :=
      le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_mul_le T _) (by dsimp only [W]; omega))
    have := natEnc_length_add_le (T * Nat.log 2 x) ((T * ellHat (logApproxP L) (logApproxK L) (x - 2 ^ Nat.log 2 x) (x + 2 ^ Nat.log 2 x)) /
      ellHat (logApproxP L) (logApproxK L) 1 3)
    omega
  dsimp only [tmLogApprox, TM2Spec.weaken]
  have hSnd : (TM2Spec.snd natEnc nat2Enc).spaceOf p ≤ 100 * W := by
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length]; dsimp only [L, T, x, W] at *; omega
  have hXs := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p hSnd le_rfl (l := 20 * W)
    (s := 300 * W) (by simp only [nat2Enc_length]; dsimp only [L, T, x, W] at *; omega) (by omega)
    (by simp only [tm2Spec_snd_spaceOf]; dsimp only [L, T, x, W] at *; omega)
  have hX0s := comp_s_flat _ tmNatIsZeroLocal p hXs (tmNatIsZeroLocal_cost x).2 (l := 20 * W) (s := 1000 * W)
    (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L, T, x, W] at *; omega) (by omega) (by omega)
  have hC := cond_s_flat _ (TM2Spec.const nat3Enc natEnc 0) (tmLogApproxNonZero M) p hX0s
    (sb := 6000 * MS + 7 * 10 ^ 9 * W)
    (by split_ifs
        · simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
        · exact hNZ)
    (l := 100 * W) (s := 10000 * MS + 10 ^ 10 * W)
    (by split_ifs
        · simp only [natEnc_length_zero]; omega
        · dsimp only [L, T, x] at hResL ⊢; omega)
    (by omega) (by omega)
  change _ ≤ 10000 * MS + 10 ^ 10 * W ^ 2
  exact le_trans hC (by omega)

attribute [irreducible] tmLogApprox

end LogApproxSection

end PrimeFinTM2.TM2.PrimeCounting
