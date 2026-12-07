import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic
import PrimeMTM.DivisorMoments

/-!
# Harvey's Quadratic-Form Generating-Function Identity (Theorem 3, Eqs. (3.4)–(3.5))

Formalizes Theorem 2.6 of Harvey (`arXiv:2606.22851`, Theorem 3 of `Paper/main.tex`)
unconditionally in Lean 4 without `sorry` or custom axioms:

For every positive odd integer `n`, define the finite representation counts:
- `rH1 n := #{(a, b) : a ≥ 1 odd, b ≥ 1, a^2 + 4 * b^2 = n}`
- `rH2 n := #{(a, b) : a ≥ 1 odd, b ≥ 1, a^2 + 2 * b^2 = n}`
- `rH3 n := #{(a, b) : a ≥ 1 odd, b ≥ 1, a ≥ 2 * b, a^2 - 2 * b^2 = n}`
- `rPowPred P n := #{(m, p, e) : m ≥ 1 odd, p ≥ 3 prime, P p, e ≥ 1, m^2 * p^e = n}`
- `rPow n := #{(m, p, e) : m ≥ 1 odd, p ≥ 3 prime, e ≥ 1, m^2 * p^e = n}`

## Main Results

- `harvey_h1_mod2`, `harvey_h2_mod2`, `harvey_h3_mod2`
- `harvey_total_identity`: `(rH1 n + rH2 n + rH3 n) % 2 = rPow n % 2`
- `harvey_prime_indicator`: for odd `n ≥ 3` that is squarefree (no odd `m ≥ 3` with `m^2 ∣ n`)
  and not a proper prime power (`p^e` with `e ≥ 2`),
  `(rH1 n + rH2 n + rH3 n) % 2 = if n.Prime then 1 else 0`
- `rH1_le_tau`, `rH2_le_tau`, `rH3_le_tau`: pointwise multiplicity bounds (Lemma 4 of `Paper/main.tex`).
-/

open Finset Zsqrtd

namespace PrimeMTM

/-! ### 1. Finite Representation Counts -/

/-- Number of pairs `(a, b)` with `a ≥ 1` odd, `b ≥ 1`, and `a^2 + 4 * b^2 = n`. -/
def rH1 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p => Odd p.1 ∧ p.1 ^ 2 + 4 * p.2 ^ 2 = n)).card

/-- Number of pairs `(a, b)` with `a ≥ 1` odd, `b ≥ 1`, and `a^2 + 2 * b^2 = n`. -/
def rH2 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p => Odd p.1 ∧ p.1 ^ 2 + 2 * p.2 ^ 2 = n)).card

/-- Number of pairs `(a, b)` with `a ≥ 1` odd, `b ≥ 1`, `a ≥ 2 * b`, and `a^2 - 2 * b^2 = n`. -/
def rH3 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 * n) ×ˢ Finset.Icc 1 n).filter
    (fun p => Odd p.1 ∧ 2 * p.2 ≤ p.1 ∧ p.1 ^ 2 - 2 * p.2 ^ 2 = n)).card

/-- Number of triples `(m, p, e)` with `m ≥ 1` odd, `p ≥ 3` prime satisfying `P p`, `e ≥ 1`,
and `m^2 * p^e = n`. -/
def rPowPred (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ (Finset.Icc 3 n ×ˢ Finset.Icc 1 n)).filter
    (fun t => Odd t.1 ∧ t.2.1.Prime ∧ P t.2.1 ∧ t.1 ^ 2 * t.2.1 ^ t.2.2 = n)).card

/-- Number of triples `(m, p, e)` with `m ≥ 1` odd, `p ≥ 3` prime, `e ≥ 1`, and `m^2 * p^e = n`. -/
def rPow (n : ℕ) : ℕ :=
  rPowPred (fun _ => True) n

/-! ### 2. Uniform Euclidean Domain Structure for `ℤ√d` (`d ∈ {-1, -2, 2}`) -/

section ZsqrtdEuclidean

/-- Admissible quadratic discriminants `d ∈ {-1, -2, 2}`. -/
def ValidD (d : ℤ) : Prop := d = -1 ∨ d = -2 ∨ d = 2

lemma validD_not_sq {d : ℤ} (hd : ValidD d) : ∀ k : ℤ, d ≠ k * k := by
  intro k hk
  rcases hd with rfl | rfl | rfl
  · nlinarith
  · nlinarith
  · have h1 : k * k = 2 := hk.symm
    have hle : k.natAbs * k.natAbs = 2 := by
      have : ((k.natAbs * k.natAbs : ℕ) : ℤ) = 2 := by
        push_cast; rw [← sq, sq_abs]; linarith
      exact_mod_cast this
    have hk2 : k.natAbs ≤ 2 := by nlinarith
    interval_cases (k.natAbs) <;> omega

lemma zsqrtd_norm_eq_zero_iff {d : ℤ} (hd : ValidD d) (z : ℤ√d) :
    z.norm = 0 ↔ z = 0 :=
  Zsqrtd.norm_eq_zero (validD_not_sq hd) z

lemma zsqrtd_noZeroDivisors {d : ℤ} (hd : ValidD d) : NoZeroDivisors (ℤ√d) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have h0 : (a * b).norm = 0 := by rw [hab, Zsqrtd.norm_zero]
    rw [Zsqrtd.norm_mul, mul_eq_zero] at h0
    rcases h0 with ha | hb
    · left; exact (zsqrtd_norm_eq_zero_iff hd a).mp ha
    · right; exact (zsqrtd_norm_eq_zero_iff hd b).mp hb

lemma zsqrtd_isDomain {d : ℤ} (hd : ValidD d) : IsDomain (ℤ√d) := by
  have _ : NoZeroDivisors (ℤ√d) := zsqrtd_noZeroDivisors hd
  exact NoZeroDivisors.to_isDomain _

/-- Quotient in `ℤ√d` via componentwise rational rounding of `(x * star y) / y.norm`. -/
noncomputable def zsqrtdDiv {d : ℤ} (x y : ℤ√d) : ℤ√d :=
  let n : ℚ := (y.norm : ℚ)
  let p := x * star y
  ⟨round ((p.re : ℚ) / n), round ((p.im : ℚ) / n)⟩

/-- Remainder in `ℤ√d`: `x - y * zsqrtdDiv x y`. -/
noncomputable def zsqrtdMod {d : ℤ} (x y : ℤ√d) : ℤ√d :=
  x - y * zsqrtdDiv x y

lemma zsqrtd_norm_mod_lt {d : ℤ} (hd : ValidD d) (x : ℤ√d) {y : ℤ√d} (hy : y ≠ 0) :
    (zsqrtdMod x y).norm.natAbs < y.norm.natAbs := by
  have hy_norm : y.norm ≠ 0 := mt (zsqrtd_norm_eq_zero_iff hd y).mp hy
  have hy_q : (y.norm : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy_norm
  set q := zsqrtdDiv x y
  set r := zsqrtdMod x y
  set p := x * star y
  have hr_star : r * star y = p - (y.norm : ℤ√d) * q := by
    dsimp only [r, zsqrtdMod, p]
    rw [sub_mul, mul_assoc, mul_comm q (star y), ← mul_assoc, ← Zsqrtd.norm_eq_mul_conj]
  have hre_eq : ((r * star y).re : ℚ) = (p.re : ℚ) - (y.norm : ℚ) * (q.re : ℚ) := by
    rw [hr_star]
    simp only [Zsqrtd.re_sub, Zsqrtd.re_smul]
    push_cast; ring
  have him_eq : ((r * star y).im : ℚ) = (p.im : ℚ) - (y.norm : ℚ) * (q.im : ℚ) := by
    rw [hr_star]
    simp only [Zsqrtd.im_sub, Zsqrtd.im_smul]
    push_cast; ring
  have hqre : q.re = round ((p.re : ℚ) / (y.norm : ℚ)) := rfl
  have hqim : q.im = round ((p.im : ℚ) / (y.norm : ℚ)) := rfl
  have hre_abs : |((r * star y).re : ℚ)| ≤ |(y.norm : ℚ)| / 2 := by
    have h1 : |(p.re : ℚ) / (y.norm : ℚ) - (q.re : ℚ)| ≤ 1 / 2 := by
      rw [hqre]; exact abs_sub_round ((p.re : ℚ) / (y.norm : ℚ))
    have h2 : ((r * star y).re : ℚ) = (y.norm : ℚ) * ((p.re : ℚ) / (y.norm : ℚ) - (q.re : ℚ)) := by
      rw [hre_eq]; field_simp
    rw [h2, abs_mul]
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (y.norm : ℚ))
    linarith
  have him_abs : |((r * star y).im : ℚ)| ≤ |(y.norm : ℚ)| / 2 := by
    have h1 : |(p.im : ℚ) / (y.norm : ℚ) - (q.im : ℚ)| ≤ 1 / 2 := by
      rw [hqim]; exact abs_sub_round ((p.im : ℚ) / (y.norm : ℚ))
    have h2 : ((r * star y).im : ℚ) = (y.norm : ℚ) * ((p.im : ℚ) / (y.norm : ℚ) - (q.im : ℚ)) := by
      rw [him_eq]; field_simp
    rw [h2, abs_mul]
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (y.norm : ℚ))
    linarith
  have hre_sq : ((r * star y).re : ℚ) ^ 2 ≤ (y.norm : ℚ) ^ 2 / 4 := by
    have h1 : |((r * star y).re : ℚ)| ^ 2 ≤ (|(y.norm : ℚ)| / 2) ^ 2 := by
      nlinarith [abs_nonneg ((r * star y).re : ℚ), abs_nonneg (y.norm : ℚ), hre_abs]
    rw [sq_abs, div_pow, sq_abs] at h1
    linarith
  have him_sq : ((r * star y).im : ℚ) ^ 2 ≤ (y.norm : ℚ) ^ 2 / 4 := by
    have h1 : |((r * star y).im : ℚ)| ^ 2 ≤ (|(y.norm : ℚ)| / 2) ^ 2 := by
      nlinarith [abs_nonneg ((r * star y).im : ℚ), abs_nonneg (y.norm : ℚ), him_abs]
    rw [sq_abs, div_pow, sq_abs] at h1
    linarith
  have hnorm_pos : (0 : ℚ) < (y.norm : ℚ) ^ 2 := sq_pos_of_ne_zero hy_q
  have hprod_lt : |((r * star y).norm : ℚ)| < (y.norm : ℚ) ^ 2 := by
    have hdef : ((r * star y).norm : ℚ) =
        ((r * star y).re : ℚ) ^ 2 - (d : ℚ) * ((r * star y).im : ℚ) ^ 2 := by
      rw [Zsqrtd.norm_def]; push_cast; ring
    rw [hdef]
    rcases hd with rfl | rfl | rfl
    · rw [abs_of_nonneg (by push_cast; nlinarith)]
      push_cast; nlinarith
    · rw [abs_of_nonneg (by push_cast; nlinarith)]
      push_cast; nlinarith
    · rw [abs_lt]
      push_cast
      constructor <;> nlinarith
  have hmul_norm : |((r * star y).norm : ℚ)| = |(r.norm : ℚ)| * |(y.norm : ℚ)| := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Int.cast_mul, abs_mul]
  rw [hmul_norm, ← sq_abs (y.norm : ℚ), sq] at hprod_lt
  have hr_lt_q : |(r.norm : ℚ)| < |(y.norm : ℚ)| :=
    lt_of_mul_lt_mul_right hprod_lt (abs_nonneg _)
  have hcast_eq : ∀ z : ℤ, ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := fun z => by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hcast : ((r.norm.natAbs : ℕ) : ℚ) < ((y.norm.natAbs : ℕ) : ℚ) := by
    rwa [hcast_eq, hcast_eq]
  exact_mod_cast hcast

/-- Uniform `EuclideanDomain` structure on `ℤ√d` for `d ∈ {-1, -2, 2}`. -/
@[instance_reducible]
noncomputable def zsqrtdEuclideanDomain {d : ℤ} (hd : ValidD d) : EuclideanDomain (ℤ√d) where
  quotient := zsqrtdDiv
  remainder := zsqrtdMod
  quotient_zero := fun a => by
    simp [zsqrtdDiv]
    rfl
  quotient_mul_add_remainder_eq := fun a b => by
    simp [zsqrtdMod]
  r := fun a b => a.norm.natAbs < b.norm.natAbs
  r_wellFounded := (measure (fun z : ℤ√d => z.norm.natAbs)).wf
  remainder_lt := fun a b hb => zsqrtd_norm_mod_lt hd a hb
  mul_left_not_lt := fun a b hb => by
    push Not
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]
    have hb_pos : 1 ≤ b.norm.natAbs :=
      Int.natAbs_pos.mpr (mt (zsqrtd_norm_eq_zero_iff hd b).mp hb)
    exact Nat.le_mul_of_pos_right _ hb_pos

/-- Direct Bezout proof that every irreducible element of `ℤ√d` (`d ∈ {-1, -2, 2}`) is prime. -/
lemma zsqrtd_prime_of_irreducible {d : ℤ} (hd : ValidD d) {π : ℤ√d} (hirr : Irreducible π) :
    Prime π := by
  let _ : EuclideanDomain (ℤ√d) := zsqrtdEuclideanDomain hd
  refine ⟨hirr.ne_zero, hirr.not_isUnit, fun a b hdvd => ?_⟩
  set g := EuclideanDomain.gcd π a
  have hg_dvd_π : g ∣ π := EuclideanDomain.gcd_dvd_left π a
  have hg_dvd_a : g ∣ a := EuclideanDomain.gcd_dvd_right π a
  rcases hg_dvd_π with ⟨c, hc⟩
  rcases hirr.isUnit_or_isUnit hc with hgu | hcu
  · right
    -- `g` is a unit, so `π * gcdA + a * gcdB = g` gives `π ∣ g * b`, hence `π ∣ b`.
    have hbez : g = π * EuclideanDomain.gcdA π a + a * EuclideanDomain.gcdB π a :=
      EuclideanDomain.gcd_eq_gcd_ab π a
    have hgb : π ∣ g * b := by
      rw [hbez, add_mul, mul_assoc]
      refine dvd_add (dvd_mul_right π _) ?_
      rw [mul_right_comm]
      exact dvd_mul_of_dvd_left hdvd _
    rcases hgu with ⟨u, hu⟩
    rw [← hu] at hgb
    rcases hgb with ⟨k, hk⟩
    refine ⟨(u⁻¹ : (ℤ√d)ˣ) * k, ?_⟩
    calc b = (u⁻¹ : (ℤ√d)ˣ) * ((u : ℤ√d) * b) := by simp [← mul_assoc]
      _ = (u⁻¹ : (ℤ√d)ˣ) * (π * k) := by rw [hk]
      _ = π * ((u⁻¹ : (ℤ√d)ˣ) * k) := by ring
  · left
    -- `c` is a unit, so `π = g * c` implies `π ∣ g ∣ a`.
    rcases hcu with ⟨u, rfl⟩
    have hπ_dvd_g : π ∣ g := ⟨(u⁻¹ : (ℤ√d)ˣ), by rw [hc, mul_assoc]; simp⟩
    exact dvd_trans hπ_dvd_g hg_dvd_a

end ZsqrtdEuclidean

/-! ### 3. Prime Splitting in `ℤ√d` for Odd Primes -/

section PrimeSplitting

lemma associated_natAbs_norm_eq {d : ℤ} {x y : ℤ√d} (h : Associated x y) :
    x.norm.natAbs = y.norm.natAbs := by
  rcases h with ⟨u, rfl⟩
  rw [Zsqrtd.norm_mul, Int.natAbs_mul, Zsqrtd.norm_eq_one_iff.mpr u.isUnit, mul_one]

/-- If `d` is NOT a square mod an odd prime `p`, then `(p : ℤ√d)` is irreducible (hence prime). -/
lemma natCast_irreducible_of_not_isSquare {d : ℤ} {p : ℕ}
    (hp : p.Prime) (hnsq : ¬ IsSquare (d : ZMod p)) :
    Irreducible (p : ℤ√d) := by
  have _ : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [Zsqrtd.norm_natCast] at h1
    have : p * p = 1 := by exact_mod_cast h1
    have := hp.two_le
    nlinarith
  · intro a b hab
    have hnorm : p * p = a.norm.natAbs * b.norm.natAbs := by
      have h := congr_arg (fun z : ℤ√d => z.norm.natAbs) hab
      rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
        Int.natAbs_natCast] at h
      exact h
    by_contra hnu
    push Not at hnu
    have ha1 : a.norm.natAbs ≠ 1 := mt Zsqrtd.norm_eq_one_iff.mp hnu.1
    have hb1 : b.norm.natAbs ≠ 1 := mt Zsqrtd.norm_eq_one_iff.mp hnu.2
    have ha_dvd : a.norm.natAbs ∣ p ^ 2 := ⟨b.norm.natAbs, by rw [sq]; exact hnorm⟩
    have ha_eq : a.norm.natAbs = p := by
      rcases (Nat.dvd_prime_pow hp).mp ha_dvd with ⟨k, hk_le, hk_eq⟩
      interval_cases k
      · simp at hk_eq; exact absurd hk_eq ha1
      · simpa using hk_eq
      · simp only [pow_two] at hk_eq
        rw [hk_eq] at hnorm
        have hp2_pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
        have hb_eq1 : b.norm.natAbs = 1 := by nlinarith
        exact absurd hb_eq1 hb1
    have hp_dvd_norm : (p : ℤ) ∣ a.norm := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, ha_eq]
    have hmod : (a.re : ZMod p) ^ 2 = (d : ZMod p) * (a.im : ZMod p) ^ 2 := by
      have hz : (a.norm : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a.norm p).mpr hp_dvd_norm
      rw [Zsqrtd.norm_def] at hz
      push_cast at hz
      linear_combination hz
    by_cases him : (a.im : ZMod p) = 0
    · have hre : (a.re : ZMod p) = 0 := by
        rw [him, zero_pow two_ne_zero, mul_zero] at hmod
        exact eq_zero_of_pow_eq_zero hmod
      have h1 : (p : ℤ) ∣ a.re := (ZMod.intCast_zmod_eq_zero_iff_dvd a.re p).mp hre
      have h2 : (p : ℤ) ∣ a.im := (ZMod.intCast_zmod_eq_zero_iff_dvd a.im p).mp him
      rcases h1 with ⟨r, hr⟩
      rcases h2 with ⟨s, hs⟩
      have h3 : (p * p : ℤ) ∣ a.norm := by
        refine ⟨r * r - d * s * s, ?_⟩
        rw [Zsqrtd.norm_def, hr, hs]; ring
      have h4 : p * p ∣ a.norm.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr h3
        simpa [Int.natAbs_mul] using this
      rw [ha_eq] at h4
      have := Nat.le_of_dvd hp.pos h4
      have := hp.two_le
      nlinarith
    · apply hnsq
      refine ⟨(a.re : ZMod p) * (a.im : ZMod p)⁻¹, ?_⟩
      have hinv : (a.im : ZMod p) * (a.im : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ him
      calc (d : ZMod p) = (d : ZMod p) * ((a.im : ZMod p) ^ 2 * ((a.im : ZMod p)⁻¹) ^ 2) := by
              rw [← mul_pow, hinv, one_pow, mul_one]
        _ = ((d : ZMod p) * (a.im : ZMod p) ^ 2) * ((a.im : ZMod p)⁻¹) ^ 2 := by ring
        _ = (a.re : ZMod p) ^ 2 * ((a.im : ZMod p)⁻¹) ^ 2 := by rw [← hmod]
        _ = ((a.re : ZMod p) * (a.im : ZMod p)⁻¹) * ((a.re : ZMod p) * (a.im : ZMod p)⁻¹) := by ring

/-- If `d` IS a square mod an odd prime `p`, then there exists a prime element `π : ℤ√d`
with `π.norm.natAbs = p`, `Associated (π * star π) p`, and `¬ Associated π (star π)`. -/
lemma exists_split_prime_of_isSquare {d : ℤ} (hd : ValidD d) {p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hsq : IsSquare (d : ZMod p)) :
    ∃ π : ℤ√d, Prime π ∧ π.norm.natAbs = p ∧ Associated (π * star π) (p : ℤ√d) ∧
      ¬ Associated π (star π) := by
  have _ : Fact p.Prime := ⟨hp⟩
  -- Step 1: `(p : ℤ√d)` is not prime because `p ∣ (t - √d)(t + √d)` for `t^2 ≡ d (mod p)`.
  rcases hsq with ⟨r, hr⟩
  set t : ℤ := (r.val : ℤ)
  have ht_dvd : (p : ℤ) ∣ t * t - d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [t, ← hr]
  have hp_not_prime : ¬ Prime (p : ℤ√d) := by
    intro hprime
    have hprod : (p : ℤ√d) ∣ (⟨t, -1⟩ : ℤ√d) * ⟨t, 1⟩ := by
      rcases ht_dvd with ⟨k, hk⟩
      refine ⟨(k : ℤ√d), ?_⟩
      ext
      · simp; linarith
      · simp
    have hp_cast : (p : ℤ√d) = ((p : ℤ) : ℤ√d) := by push_cast; rfl
    rcases hprime.dvd_or_dvd hprod with h1 | h2
    · rw [hp_cast, Zsqrtd.intCast_dvd] at h1
      have h1' : p ∣ 1 := by
        have := Int.natAbs_dvd_natAbs.mpr h1.2
        simpa using this
      exact hp.not_dvd_one h1'
    · rw [hp_cast, Zsqrtd.intCast_dvd] at h2
      have h2' : p ∣ 1 := by
        have := Int.natAbs_dvd_natAbs.mpr h2.2
        simpa using this
      exact hp.not_dvd_one h2'
  have hp_not_irr : ¬ Irreducible (p : ℤ√d) := fun hirr =>
    hp_not_prime (zsqrtd_prime_of_irreducible hd hirr)
  have hp_not_unit : ¬ IsUnit (p : ℤ√d) := by
    intro hu
    have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [Zsqrtd.norm_natCast] at h1
    have : p * p = 1 := by exact_mod_cast h1
    have := hp.two_le; nlinarith
  have hfac : ∃ a b : ℤ√d, (p : ℤ√d) = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    simpa [irreducible_iff, hp_not_unit, not_forall, not_or] using hp_not_irr
  rcases hfac with ⟨π, w, hpw, hπ_nu, hw_nu⟩
  have hnorm : p * p = π.norm.natAbs * w.norm.natAbs := by
    have h := congr_arg (fun z : ℤ√d => z.norm.natAbs) hpw
    rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_natCast] at h
    exact h
  have hπ_norm : π.norm.natAbs = p := by
    have hπ1 : π.norm.natAbs ≠ 1 := mt Zsqrtd.norm_eq_one_iff.mp hπ_nu
    have hw1 : w.norm.natAbs ≠ 1 := mt Zsqrtd.norm_eq_one_iff.mp hw_nu
    have hπ_dvd : π.norm.natAbs ∣ p ^ 2 := ⟨w.norm.natAbs, by rw [sq]; exact hnorm⟩
    rcases (Nat.dvd_prime_pow hp).mp hπ_dvd with ⟨k, hk_le, hk_eq⟩
    interval_cases k
    · simp at hk_eq; exact absurd hk_eq hπ1
    · simpa using hk_eq
    · simp only [pow_two] at hk_eq
      rw [hk_eq] at hnorm
      have hp2_pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
      have : w.norm.natAbs = 1 := by nlinarith
      exact absurd this hw1
  have hπ_irr : Irreducible π := by
    refine ⟨hπ_nu, fun a b hab => ?_⟩
    have hn : p = a.norm.natAbs * b.norm.natAbs := by
      have h := congr_arg (fun z : ℤ√d => z.norm.natAbs) hab
      rw [hπ_norm, Zsqrtd.norm_mul, Int.natAbs_mul] at h
      exact h
    rcases (Nat.dvd_prime hp).mp ⟨b.norm.natAbs, hn⟩ with ha1 | hap
    · left; exact Zsqrtd.norm_eq_one_iff.mp ha1
    · right
      rw [hap] at hn
      have hb1 : b.norm.natAbs = 1 := by
        have := hp.pos; nlinarith
      exact Zsqrtd.norm_eq_one_iff.mp hb1
  have hπ_prime : Prime π := zsqrtd_prime_of_irreducible hd hπ_irr
  have hassoc_p : Associated (π * star π) (p : ℤ√d) := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    rcases Int.natAbs_eq π.norm with hpos | hneg
    · rw [hπ_norm] at hpos
      rw [hpos]; exact Associated.refl _
    · rw [hπ_norm] at hneg
      rw [hneg]
      refine ⟨-1, ?_⟩
      simp
  have hnot_assoc : ¬ Associated π (star π) := by
    intro hass
    have hdiv : π ∣ star π := hass.dvd
    have hdiv_re : π ∣ (2 * π.re : ℤ√d) := by
      have heq : (2 * π.re : ℤ√d) = π + star π := by
        ext
        · simp; ring
        · simp
      rw [heq]
      exact dvd_add (dvd_refl π) hdiv
    have hdiv_im : π ∣ (2 * π.im : ℤ√d) * sqrtd := by
      have heq : (2 * π.im : ℤ√d) * sqrtd = π - star π := by
        ext
        · simp
        · simp; ring
      rw [heq]
      exact dvd_sub (dvd_refl π) hdiv
    have hdvd_re_sq : p ∣ 4 * π.re.natAbs * π.re.natAbs := by
      rcases hdiv_re with ⟨c, hc⟩
      have h : ((2 * π.re : ℤ√d)).norm.natAbs = p * c.norm.natAbs := by
        rw [hc, Zsqrtd.norm_mul, Int.natAbs_mul, hπ_norm]
      have hnorm_lhs : ((2 * π.re : ℤ√d)).norm.natAbs = 4 * π.re.natAbs * π.re.natAbs := by
        have h1 : ((2 * π.re : ℤ√d)) = ((2 * π.re : ℤ) : ℤ√d) := by push_cast; rfl
        rw [h1, Zsqrtd.norm_intCast, Int.natAbs_mul, Int.natAbs_mul]
        have : (2 : ℤ).natAbs = 2 := rfl
        rw [this]; ring
      rw [hnorm_lhs] at h
      exact ⟨c.norm.natAbs, h⟩
    have hdvd_im_sq : p ∣ 4 * d.natAbs * π.im.natAbs * π.im.natAbs := by
      rcases hdiv_im with ⟨c, hc⟩
      have h : ((2 * π.im : ℤ√d) * sqrtd).norm.natAbs = p * c.norm.natAbs := by
        rw [hc, Zsqrtd.norm_mul, Int.natAbs_mul, hπ_norm]
      have hnorm_lhs : ((2 * π.im : ℤ√d) * sqrtd).norm.natAbs =
          4 * d.natAbs * π.im.natAbs * π.im.natAbs := by
        have h1 : ((2 * π.im : ℤ√d) * sqrtd) = ⟨0, 2 * π.im⟩ := by ext <;> simp
        rw [h1, Zsqrtd.norm_def]
        simp only [zero_mul, zero_sub, Int.natAbs_neg, Int.natAbs_mul]
        have : (2 : ℤ).natAbs = 2 := rfl
        rw [this]; ring
      rw [hnorm_lhs] at h
      exact ⟨c.norm.natAbs, h⟩
    have hp_not_dvd_2 : ¬ p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide) h
      rcases hp_odd with ⟨m, hm⟩
      have := hp.two_le; omega
    have hp_not_dvd_4 : ¬ p ∣ 4 := by
      intro h
      have h' : p ∣ 2 * 2 := h
      rcases hp.dvd_mul.mp h' with h2 | h2 <;> exact hp_not_dvd_2 h2
    have hp_re : p ∣ π.re.natAbs := by
      have h1 : p ∣ 4 * (π.re.natAbs * π.re.natAbs) := by rwa [← mul_assoc]
      rcases hp.dvd_mul.mp h1 with h4 | hsq_re
      · exact absurd h4 hp_not_dvd_4
      · exact (hp.dvd_mul.mp hsq_re).elim id id
    have hp_im : p ∣ π.im.natAbs := by
      have hd_dvd : ¬ p ∣ d.natAbs := by
        rcases hd with rfl | rfl | rfl
        · exact hp.not_dvd_one
        · exact hp_not_dvd_2
        · exact hp_not_dvd_2
      have h1 : p ∣ (4 * d.natAbs) * (π.im.natAbs * π.im.natAbs) := by
        simpa [mul_assoc] using hdvd_im_sq
      rcases hp.dvd_mul.mp h1 with h4d | hsq_im
      · rcases hp.dvd_mul.mp h4d with h4 | hd'
        · exact absurd h4 hp_not_dvd_4
        · exact absurd hd' hd_dvd
      · exact (hp.dvd_mul.mp hsq_im).elim id id
    have hp_re_int : (p : ℤ) ∣ π.re := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact hp_re
    have hp_im_int : (p : ℤ) ∣ π.im := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact hp_im
    rcases hp_re_int with ⟨r, hr⟩
    rcases hp_im_int with ⟨s, hs⟩
    have hnorm_p2 : (p * p : ℤ) ∣ π.norm := by
      refine ⟨r * r - d * s * s, ?_⟩
      rw [Zsqrtd.norm_def, hr, hs]; ring
    have hp2_dvd : p * p ∣ p := by
      have h := Int.natAbs_dvd_natAbs.mpr hnorm_p2
      rw [Int.natAbs_mul, Int.natAbs_natCast, hπ_norm] at h
      exact h
    have := Nat.le_of_dvd hp.pos hp2_dvd
    have := hp.two_le
    nlinarith
  exact ⟨π, hπ_prime, hπ_norm, hassoc_p, hnot_assoc⟩

end PrimeSplitting

/-! ### 4. Canonical Associate Representatives `canonSet d n` -/

section CanonicalReps

/-- Canonical predicate for an element `z : ℤ√d` of odd norm `n` (with `d ∈ {-1, -2, 2}`). -/
def IsCanon (d : ℤ) (n : ℕ) (z : ℤ√d) : Prop :=
  z.norm = (n : ℤ) ∧ 0 < z.re ∧
    (if d = -1 then Odd z.re ∧ Even z.im
     else if d = -2 then True
     else 2 * |z.im| < z.re)

instance (d : ℤ) (n : ℕ) : DecidablePred (IsCanon d n) := by
  intro z
  unfold IsCanon
  infer_instance

/-- Finite set of all canonical elements of `ℤ√d` of norm `n`. -/
def canonSet (d : ℤ) (n : ℕ) : Finset (ℤ√d) :=
  ((Finset.Icc (1 : ℤ) (2 * n) ×ˢ Finset.Icc (-(2 * (n : ℤ))) (2 * n)).image
    (fun p => (⟨p.1, p.2⟩ : ℤ√d))).filter (IsCanon d n)

lemma mem_canonSet_iff {d : ℤ} (hd : ValidD d) {n : ℕ} (hn_odd : Odd n) (z : ℤ√d) :
    z ∈ canonSet d n ↔ IsCanon d n z := by
  unfold canonSet
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hcan
  rcases hcan with ⟨hnorm, hre_pos, hcond⟩
  have hn_pos : 1 ≤ (n : ℤ) := by
    rcases hn_odd with ⟨k, rfl⟩; omega
  refine ⟨(z.re, z.im), ⟨⟨by omega, ?_⟩, ⟨?_, ?_⟩⟩, by ext <;> rfl⟩
  · dsimp only
    rcases hd with rfl | rfl | rfl
    · rw [Zsqrtd.norm_def] at hnorm; nlinarith [sq_nonneg z.im]
    · rw [Zsqrtd.norm_def] at hnorm; nlinarith [sq_nonneg z.im]
    · simp only [show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ -2 by decide, ↓reduceIte] at hcond
      rw [Zsqrtd.norm_def] at hnorm
      have h1 : 4 * z.im * z.im < z.re * z.re := by
        rcases le_or_gt 0 z.im with h | h
        · rw [abs_of_nonneg h] at hcond; nlinarith
        · rw [abs_of_neg h] at hcond; nlinarith
      nlinarith
  · dsimp only
    rcases hd with rfl | rfl | rfl
    · rw [Zsqrtd.norm_def] at hnorm; nlinarith [sq_nonneg z.im]
    · rw [Zsqrtd.norm_def] at hnorm; nlinarith [sq_nonneg z.im]
    · simp only [show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ -2 by decide, ↓reduceIte] at hcond
      rw [Zsqrtd.norm_def] at hnorm
      have h1 : 4 * z.im * z.im < z.re * z.re := by
        rcases le_or_gt 0 z.im with h | h
        · rw [abs_of_nonneg h] at hcond; nlinarith
        · rw [abs_of_neg h] at hcond; nlinarith
      nlinarith
  · dsimp only
    rcases hd with rfl | rfl | rfl
    · rw [Zsqrtd.norm_def] at hnorm; nlinarith [sq_nonneg z.im]
    · rw [Zsqrtd.norm_def] at hnorm; nlinarith [sq_nonneg z.im]
    · simp only [show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ -2 by decide, ↓reduceIte] at hcond
      rw [Zsqrtd.norm_def] at hnorm
      have h1 : 4 * z.im * z.im < z.re * z.re := by
        rcases le_or_gt 0 z.im with h | h
        · rw [abs_of_nonneg h] at hcond; nlinarith
        · rw [abs_of_neg h] at hcond; nlinarith
      nlinarith

/-- Helper: integer parity of `a * a` matches `a`. -/
lemma int_mul_self_mod_two (a : ℤ) : (a * a) % 2 = a % 2 := by
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h <;> rw [Int.mul_emod, h] <;> norm_num

/-- Helper: integer descent for `ℤ√2` to find a canonical associate with `norm = n > 0`, `re > 0`,
and `2 * |im| < re`. -/
lemma zsqrtd2_exists_canon_of_pos_norm {n : ℕ} (hn_odd : Odd n) :
    ∀ k : ℕ, ∀ z : ℤ√2, z.norm = (n : ℤ) → 0 < z.re → z.im.natAbs = k →
      ∃ z' : ℤ√2, Associated z z' ∧ IsCanon 2 n z' := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hnorm hre_pos hk
    have hn_pos : (0 : ℤ) < n := by rcases hn_odd with ⟨m, rfl⟩; omega
    have hnorm_eq : z.re * z.re - 2 * z.im * z.im = (n : ℤ) := by
      simpa [Zsqrtd.norm_def] using hnorm
    have hre_odd : Odd z.re := by
      rcases hn_odd with ⟨m, hm⟩
      have h1 : (z.re * z.re) % 2 = 1 := by
        have h2 : z.re * z.re = 2 * (z.im * z.im + (m : ℤ)) + 1 := by
          have hnm : (n : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
          linarith
        omega
      rw [int_mul_self_mod_two] at h1
      exact ⟨z.re / 2, by omega⟩
    by_cases hcan : 2 * |z.im| < z.re
    · exact ⟨z, Associated.refl z, hnorm, hre_pos, by simp [hcan]⟩
    · have hlt : z.re < 2 * |z.im| := by
        rcases hre_odd with ⟨m, hm⟩
        omega
      by_cases him : 0 ≤ z.im
      · rw [abs_of_nonneg him] at hlt
        let u : ℤ√2 := ⟨3, -2⟩
        have hu : IsUnit u := by rw [← Zsqrtd.norm_eq_one_iff]; decide
        set w : ℤ√2 := z * u
        have hw_assoc : Associated z w := ⟨hu.unit, rfl⟩
        have hw_norm : w.norm = (n : ℤ) := by
          rw [Zsqrtd.norm_mul, hnorm]
          have : u.norm = 1 := by decide
          rw [this, mul_one]
        have hw_re : w.re = 3 * z.re - 4 * z.im := by simp [w, u]; ring
        have hw_im : w.im = 3 * z.im - 2 * z.re := by simp [w, u]; ring
        have hw_re_pos : 0 < w.re := by rw [hw_re]; nlinarith
        have hw_im_lt : w.im.natAbs < k := by
          rw [← hk, hw_im]
          have h1 : -z.im < 3 * z.im - 2 * z.re := by linarith
          have h2 : 3 * z.im - 2 * z.re < z.im := by nlinarith
          omega
        obtain ⟨z', hzw', hz'⟩ := ih w.im.natAbs hw_im_lt w hw_norm hw_re_pos rfl
        exact ⟨z', hw_assoc.trans hzw', hz'⟩
      · push Not at him
        rw [abs_of_neg him] at hlt
        let u : ℤ√2 := ⟨3, 2⟩
        have hu : IsUnit u := by rw [← Zsqrtd.norm_eq_one_iff]; decide
        set w : ℤ√2 := z * u
        have hw_assoc : Associated z w := ⟨hu.unit, rfl⟩
        have hw_norm : w.norm = (n : ℤ) := by
          rw [Zsqrtd.norm_mul, hnorm]
          have : u.norm = 1 := by decide
          rw [this, mul_one]
        have hw_re : w.re = 3 * z.re + 4 * z.im := by simp [w, u]; ring
        have hw_im : w.im = 3 * z.im + 2 * z.re := by simp [w, u]; ring
        have hw_re_pos : 0 < w.re := by rw [hw_re]; nlinarith
        have hw_im_lt : w.im.natAbs < k := by
          rw [← hk, hw_im]
          have h1 : z.im < 3 * z.im + 2 * z.re := by nlinarith
          have h2 : 3 * z.im + 2 * z.re < -z.im := by linarith
          omega
        obtain ⟨z', hzw', hz'⟩ := ih w.im.natAbs hw_im_lt w hw_norm hw_re_pos rfl
        exact ⟨z', hw_assoc.trans hzw', hz'⟩

/-- Existence of a canonical associate for any `z : ℤ√d` with `z.norm.natAbs = n` (odd `n`). -/
lemma exists_canon_associated {d : ℤ} (hd : ValidD d) {n : ℕ} (hn_odd : Odd n)
    (z : ℤ√d) (hnorm : z.norm.natAbs = n) :
    ∃ z' : ℤ√d, Associated z z' ∧ IsCanon d n z' := by
  have hn_pos : (0 : ℤ) < n := by rcases hn_odd with ⟨m, rfl⟩; omega
  rcases hd with rfl | rfl | rfl
  · -- `d = -1`: units are `{1, -1, i, -i}`.
    have hzn : z.norm = (n : ℤ) := by
      have hnn := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) z
      omega
    have hnsq : z.re * z.re + z.im * z.im = (n : ℤ) := by
      simpa [Zsqrtd.norm_def] using hzn
    have hparity : (Odd z.re ∧ Even z.im) ∨ (Even z.re ∧ Odd z.im) := by
      rcases hn_odd with ⟨m, hm⟩
      have hsum : (z.re * z.re + z.im * z.im) % 2 = 1 := by omega
      have hsum' : (z.re % 2 + z.im % 2) % 2 = 1 := by
        rw [Int.add_emod, int_mul_self_mod_two, int_mul_self_mod_two] at hsum
        exact hsum
      by_cases hr : z.re % 2 = 0
      · right
        have hi : z.im % 2 = 1 := by omega
        exact ⟨⟨z.re / 2, by omega⟩, ⟨z.im / 2, by omega⟩⟩
      · left
        have hi : z.im % 2 = 0 := by omega
        exact ⟨⟨z.re / 2, by omega⟩, ⟨z.im / 2, by omega⟩⟩
    rcases hparity with ⟨hro, hie⟩ | ⟨hre, hio⟩
    · by_cases hpos : 0 < z.re
      · exact ⟨z, Associated.refl z, hzn, hpos, by simp [hro, hie]⟩
      · have hne : z.re ≠ 0 := by rcases hro with ⟨k, hk⟩; omega
        refine ⟨-z, ⟨-1, by simp⟩, by rw [Zsqrtd.norm_neg, hzn], by simp; omega, ?_⟩
        simp only [↓reduceIte, Zsqrtd.re_neg, Zsqrtd.im_neg]
        exact ⟨hro.neg, hie.neg⟩
    · let ui : ℤ√(-1) := ⟨0, 1⟩
      have hui : IsUnit ui := by rw [← Zsqrtd.norm_eq_one_iff]; decide
      set w : ℤ√(-1) := z * ui
      have hwn : w.norm = (n : ℤ) := by
        have hui1 : ui.norm = 1 := by decide
        rw [Zsqrtd.norm_mul, hzn, hui1, mul_one]
      have hw_re : w.re = -z.im := by simp [w, ui]
      have hw_im : w.im = z.re := by simp [w, ui]
      have hw_ro : Odd w.re := by rw [hw_re]; exact hio.neg
      have hw_ie : Even w.im := by rw [hw_im]; exact hre
      by_cases hpos : 0 < w.re
      · exact ⟨w, ⟨hui.unit, rfl⟩, hwn, hpos, by simp [hw_ro, hw_ie]⟩
      · have hne : w.re ≠ 0 := by rcases hw_ro with ⟨k, hk⟩; omega
        refine ⟨-w, ⟨hui.unit * (-1), by simp [w]⟩,
          by rw [Zsqrtd.norm_neg, hwn], by simp; omega, ?_⟩
        simp only [↓reduceIte, Zsqrtd.re_neg, Zsqrtd.im_neg]
        exact ⟨hw_ro.neg, hw_ie.neg⟩
  · -- `d = -2`: units are `{1, -1}`.
    have hzn : z.norm = (n : ℤ) := by
      have hnn := Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) z
      omega
    have hne : z.re ≠ 0 := by
      intro h0
      have h1 : 2 * (z.im * z.im) = (n : ℤ) := by
        have := hzn; rw [Zsqrtd.norm_def, h0] at this; linarith
      rcases hn_odd with ⟨m, hm⟩
      omega
    by_cases hpos : 0 < z.re
    · exact ⟨z, Associated.refl z, hzn, hpos, by simp⟩
    · exact ⟨-z, ⟨-1, by simp⟩, by rw [Zsqrtd.norm_neg, hzn], by simp; omega, by simp⟩
  · -- `d = 2`: adjust norm sign via `⟨1, 1⟩`, adjust `re` sign via `-1`, then descend.
    have hstep1 : ∃ w : ℤ√2, Associated z w ∧ w.norm = (n : ℤ) := by
      rcases Int.natAbs_eq z.norm with hpos | hneg
      · exact ⟨z, Associated.refl z, by omega⟩
      · let ε : ℤ√2 := ⟨1, 1⟩
        have hε : IsUnit ε := by rw [← Zsqrtd.norm_eq_one_iff]; decide
        refine ⟨z * ε, ⟨hε.unit, rfl⟩, ?_⟩
        rw [Zsqrtd.norm_mul]
        have : ε.norm = -1 := by decide
        rw [this]; omega
    rcases hstep1 with ⟨w, hzw, hwn⟩
    have hw_ne : w.re ≠ 0 := by
      intro h0
      have h1 : w.re * w.re - 2 * w.im * w.im = (n : ℤ) := by simpa [Zsqrtd.norm_def] using hwn
      rw [h0] at h1
      nlinarith [mul_self_nonneg w.im]
    have hstep2 : ∃ w' : ℤ√2, Associated w w' ∧ w'.norm = (n : ℤ) ∧ 0 < w'.re := by
      by_cases hpos : 0 < w.re
      · exact ⟨w, Associated.refl w, hwn, hpos⟩
      · exact ⟨-w, ⟨-1, by simp⟩, by rw [Zsqrtd.norm_neg, hwn], by simp; omega⟩
    rcases hstep2 with ⟨w', hww', hw'n, hw'pos⟩
    obtain ⟨z', hw'z', hz'⟩ := zsqrtd2_exists_canon_of_pos_norm hn_odd w'.im.natAbs w' hw'n hw'pos rfl
    exact ⟨z', (hzw.trans hww').trans hw'z', hz'⟩

/-- Uniqueness of canonical associates: if `z₁, z₂` are canonical of odd norm `n` and associated,
then `z₁ = z₂`. -/
lemma eq_of_isCanon_of_associated {d : ℤ} (hd : ValidD d) {n : ℕ} (hn_odd : Odd n)
    {z₁ z₂ : ℤ√d} (h₁ : IsCanon d n z₁) (h₂ : IsCanon d n z₂) (hass : Associated z₁ z₂) :
    z₁ = z₂ := by
  have hn_pos : (0 : ℤ) < n := by rcases hn_odd with ⟨m, rfl⟩; omega
  rcases hass with ⟨u, hu_eq⟩
  set w : ℤ√d := (u : ℤ√d)
  have hw_norm1 : w.norm = 1 := by
    have h := congr_arg Zsqrtd.norm hu_eq
    rw [Zsqrtd.norm_mul, h₁.1, h₂.1] at h
    have hn_ne : (n : ℤ) ≠ 0 := ne_of_gt hn_pos
    exact mul_left_cancel₀ hn_ne (by linarith)
  rcases hd with rfl | rfl | rfl
  · -- `d = -1`: `w.re^2 + w.im^2 = 1` forces `w ∈ {1, -1, i, -i}`.
    have hw_sq : w.re * w.re + w.im * w.im = 1 := by
      simpa [Zsqrtd.norm_def] using hw_norm1
    have h1 := h₁.2.2; simp only [↓reduceIte] at h1
    have h2 := h₂.2.2; simp only [↓reduceIte] at h2
    have hre_eq : z₂.re = z₁.re * w.re - z₁.im * w.im := by
      have := congr_arg Zsqrtd.re hu_eq; simp [w] at this; linarith
    have hw_cases : (w.re = 1 ∧ w.im = 0) ∨ (w.re = -1 ∧ w.im = 0) ∨
        (w.re = 0 ∧ w.im = 1) ∨ (w.re = 0 ∧ w.im = -1) := by
      have hre_lo : -1 ≤ w.re := by nlinarith
      have hre_hi : w.re ≤ 1 := by nlinarith
      have him_lo : -1 ≤ w.im := by nlinarith
      have him_hi : w.im ≤ 1 := by nlinarith
      have hwr : w.re = -1 ∨ w.re = 0 ∨ w.re = 1 := by omega
      have hwi : w.im = -1 ∨ w.im = 0 ∨ w.im = 1 := by omega
      rcases hwr with hr | hr | hr <;> rcases hwi with hi | hi | hi <;> simp_all
    rcases hw_cases with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · have hw1 : w = 1 := by ext <;> simp [hr, hi]
      rw [← hu_eq]; change z₁ = z₁ * w; rw [hw1, mul_one]
    · have : z₂.re = -z₁.re := by rw [hre_eq, hr, hi]; ring
      linarith [h₁.2.1, h₂.2.1]
    · have : z₂.re = -z₁.im := by rw [hre_eq, hr, hi]; ring
      have heven : Even z₂.re := by rw [this]; exact h1.2.neg
      rcases heven with ⟨a, ha⟩; rcases h2.1 with ⟨b, hb⟩; omega
    · have : z₂.re = z₁.im := by rw [hre_eq, hr, hi]; ring
      have heven : Even z₂.re := by rw [this]; exact h1.2
      rcases heven with ⟨a, ha⟩; rcases h2.1 with ⟨b, hb⟩; omega
  · -- `d = -2`: `w.re^2 + 2 * w.im^2 = 1` forces `w = ±1`.
    have hw_sq : w.re * w.re + 2 * w.im * w.im = 1 := by
      simpa [Zsqrtd.norm_def] using hw_norm1
    have him0 : w.im = 0 := by nlinarith
    have hre1 : w.re = 1 ∨ w.re = -1 := by
      rw [him0] at hw_sq
      have : (w.re - 1) * (w.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hre1 with hr | hr
    · have hw1 : w = 1 := by ext <;> simp [hr, him0]
      rw [← hu_eq]; change z₁ = z₁ * w; rw [hw1, mul_one]
    · have hre_eq : z₂.re = -z₁.re := by
        have := congr_arg Zsqrtd.re hu_eq; simp [w, hr, him0] at this; linarith
      linarith [h₁.2.1, h₂.2.1]
  · -- `d = 2`: pure integer exclusion!
    have h1 := h₁.2.2
    have h2 := h₂.2.2
    simp only [show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ -2 by decide, ↓reduceIte] at h1 h2
    have hw_sq : w.re * w.re - 2 * w.im * w.im = 1 := by
      simpa [Zsqrtd.norm_def] using hw_norm1
    have hkey : ∀ (x y a b : ℤ), 0 < x → 0 < y → x * x - 2 * y * y = 1 →
        0 < a → 2 * |b| < a → x * a + 2 * y * b < 2 * (x * b + y * a) := by
      intro x y a b hx hy hxy ha hab
      have hy2 : 2 ≤ y := by
        by_contra hlt
        have hy1 : y = 1 := by omega
        rw [hy1] at hxy
        have : x * x = 3 := by linarith
        have hx2 : x ≤ 2 := by nlinarith
        interval_cases x <;> omega
      have h3y : 2 * x ≤ 3 * y := by nlinarith
      have hxy_gt : y < x := by nlinarith
      have h2b_gt : -a < 2 * b := by
        rcases le_or_gt 0 b with h | h
        · linarith
        · rw [abs_of_neg h] at hab; linarith
      nlinarith
    have him0 : w.im = 0 := by
      by_contra hne
      have hre_ne : w.re ≠ 0 := by intro h0; rw [h0] at hw_sq; nlinarith [sq_nonneg w.im]
      have hcontra_pos : ∀ (v : ℤ√2) (c : ℤ√2),
          0 < v.re → 0 < v.im → v.re * v.re - 2 * v.im * v.im = 1 →
          0 < c.re → 2 * |c.im| < c.re →
          ¬ (2 * |(c * v).im| < |(c * v).re|) := by
        intro v c hvr hvi hvsq hcr hcb hlt
        have hre_pos : 0 < (c * v).re := by
          simp only [Zsqrtd.re_mul]
          have : -c.re < 2 * c.im := by
            rcases le_or_gt 0 c.im with h | h
            · linarith
            · rw [abs_of_neg h] at hcb; linarith
          have hvy : v.im < v.re := by nlinarith
          nlinarith
        have hgt := hkey v.re v.im c.re c.im hvr hvi hvsq hcr hcb
        have hre_val : (c * v).re = v.re * c.re + 2 * v.im * c.im := by simp; ring
        have him_val : (c * v).im = v.re * c.im + v.im * c.re := by simp; ring
        rw [abs_of_pos hre_pos, hre_val, him_val] at hlt
        have : v.re * c.im + v.im * c.re ≤ |v.re * c.im + v.im * c.re| := le_abs_self _
        linarith
      have hz2_abs : 2 * |z₂.im| < |z₂.re| := by rwa [abs_of_pos h₂.2.1]
      rcases lt_or_gt_of_ne hre_ne with hr_neg | hr_pos
      · rcases lt_or_gt_of_ne hne with hi_neg | hi_pos
        · have hmul : z₁ * (-w) = -z₂ := by rw [mul_neg, ← hu_eq]
          apply hcontra_pos (-w) z₁ (by simp; omega) (by simp; omega)
            (by simp; linarith) h₁.2.1 h1
          rw [hmul]; simp [hz2_abs]
        · have hmul : star z₁ * (-star w) = -star z₂ := by
            rw [mul_neg, ← star_mul, mul_comm, ← hu_eq]
          apply hcontra_pos (-star w) (star z₁) (by simp; omega) (by simp; omega)
            (by simp; linarith) (by simp [h₁.2.1]) (by simp [h1])
          rw [hmul]; simp [hz2_abs]
      · rcases lt_or_gt_of_ne hne with hi_neg | hi_pos
        · have hmul : star z₁ * star w = star z₂ := by
            rw [← star_mul, mul_comm, ← hu_eq]
          apply hcontra_pos (star w) (star z₁) (by simp; omega) (by simp; omega)
            (by simp; linarith) (by simp [h₁.2.1]) (by simp [h1])
          rw [hmul]; simp [hz2_abs]
        · have hmul : z₁ * w = z₂ := hu_eq
          apply hcontra_pos w z₁ hr_pos hi_pos hw_sq h₁.2.1 h1
          rw [hmul]; exact hz2_abs
    have hre1 : w.re = 1 ∨ w.re = -1 := by
      rw [him0] at hw_sq
      have : (w.re - 1) * (w.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hre1 with hr | hr
    · have hw1 : w = 1 := by ext <;> simp [hr, him0]
      rw [← hu_eq]; change z₁ = z₁ * w; rw [hw1, mul_one]
    · have hre_eq : z₂.re = -z₁.re := by
        have := congr_arg Zsqrtd.re hu_eq; simp [w, hr, him0] at this; linarith
      linarith [h₁.2.1, h₂.2.1]

/-- Canonical associate of `z : ℤ√d` of odd norm `n`. -/
noncomputable def canonicalize {d : ℤ} (hd : ValidD d) {n : ℕ} (hn_odd : Odd n)
    (z : ℤ√d) (hnorm : z.norm.natAbs = n) : ℤ√d :=
  Classical.choose (exists_canon_associated hd hn_odd z hnorm)

lemma canonicalize_associated {d : ℤ} (hd : ValidD d) {n : ℕ} (hn_odd : Odd n)
    (z : ℤ√d) (hnorm : z.norm.natAbs = n) :
    Associated z (canonicalize hd hn_odd z hnorm) :=
  (Classical.choose_spec (exists_canon_associated hd hn_odd z hnorm)).1

lemma canonicalize_isCanon {d : ℤ} (hd : ValidD d) {n : ℕ} (hn_odd : Odd n)
    (z : ℤ√d) (hnorm : z.norm.natAbs = n) :
    IsCanon d n (canonicalize hd hn_odd z hnorm) :=
  (Classical.choose_spec (exists_canon_associated hd hn_odd z hnorm)).2

lemma canonicalize_mem_canonSet {d : ℤ} (hd : ValidD d) {n : ℕ} (hn_odd : Odd n)
    (z : ℤ√d) (hnorm : z.norm.natAbs = n) :
    canonicalize hd hn_odd z hnorm ∈ canonSet d n :=
  (mem_canonSet_iff hd hn_odd _).mpr (canonicalize_isCanon hd hn_odd z hnorm)

lemma canonicalize_eq_iff {d : ℤ} (hd : ValidD d) {n : ℕ} (hn_odd : Odd n)
    {z₁ z₂ : ℤ√d} (h₁ : z₁.norm.natAbs = n) (h₂ : z₂.norm.natAbs = n) :
    canonicalize hd hn_odd z₁ h₁ = canonicalize hd hn_odd z₂ h₂ ↔ Associated z₁ z₂ := by
  constructor
  · intro heq
    have ha1 := canonicalize_associated hd hn_odd z₁ h₁
    have ha2 := canonicalize_associated hd hn_odd z₂ h₂
    rw [heq] at ha1
    exact ha1.trans ha2.symm
  · intro hass
    have ha1 := canonicalize_associated hd hn_odd z₁ h₁
    have ha2 := canonicalize_associated hd hn_odd z₂ h₂
    exact eq_of_isCanon_of_associated hd hn_odd
      (canonicalize_isCanon hd hn_odd z₁ h₁)
      (canonicalize_isCanon hd hn_odd z₂ h₂)
      ((ha1.symm.trans hass).trans ha2)

end CanonicalReps

/-! ### 5. Exact Cardinality of `canonSet d n`: Multiplicativity and Prime Powers -/

section IdealNormCount

/-- The multiplicative ideal-norm count for a splitting predicate `P : ℕ → Prop` on odd `n ≥ 1`. -/
def idealNormCountP (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if ∀ p ∈ n.primeFactors, ¬ P p → Even (n.factorization p) then
    ∏ p ∈ n.primeFactors.filter P, (n.factorization p + 1)
  else 0

lemma canonSet_card_one {d : ℤ} (hd : ValidD d) : (canonSet d 1).card = 1 := by
  have hodd1 : Odd 1 := ⟨0, rfl⟩
  have h1_can : IsCanon d 1 1 := by
    refine ⟨by simp, by simp, ?_⟩
    rcases hd with rfl | rfl | rfl <;> simp
  have hset : canonSet d 1 = {1} := by
    ext z
    rw [mem_canonSet_iff hd hodd1, Finset.mem_singleton]
    constructor
    · intro hz
      have hu : IsUnit z := Zsqrtd.norm_eq_one_iff.mp (by rw [hz.1]; decide)
      exact eq_of_isCanon_of_associated hd hodd1 hz h1_can (associated_one_iff_isUnit.mpr hu)
    · rintro rfl; exact h1_can
  rw [hset, Finset.card_singleton]

/-- Multiplicativity of `(canonSet d n).card` on coprime odd positive integers. -/
lemma canonSet_card_mul {d : ℤ} (hd : ValidD d) {a b : ℕ}
    (ha : Odd a) (hb : Odd b) (hcop : Nat.Coprime a b) :
    (canonSet d (a * b)).card = (canonSet d a).card * (canonSet d b).card := by
  let _ : EuclideanDomain (ℤ√d) := zsqrtdEuclideanDomain hd
  let _ : IsDomain (ℤ√d) := zsqrtd_isDomain hd
  let _ : GCDMonoid (ℤ√d) := EuclideanDomain.gcdMonoid (ℤ√d)
  have hab_odd : Odd (a * b) := ha.mul hb
  have ha_pos : 0 < a := by rcases ha with ⟨k, rfl⟩; omega
  have hb_pos : 0 < b := by rcases hb with ⟨k, rfl⟩; omega
  -- Bezout lift: `IsCoprime (a : ℤ√d) (b : ℤ√d)`.
  have hcop_ring : IsCoprime (a : ℤ√d) (b : ℤ√d) := by
    have hbez := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one] at hbez
    refine ⟨(Nat.gcdA a b : ℤ√d), (Nat.gcdB a b : ℤ√d), ?_⟩
    have h1 : (Nat.gcdA a b * (a : ℤ) + Nat.gcdB a b * (b : ℤ) : ℤ) = 1 := by
      have : ((1 : ℕ) : ℤ) = (1 : ℤ) := rfl
      linarith
    have h2 := congr_arg (fun k : ℤ => (k : ℤ√d)) h1
    simpa using h2
  let f : (ℤ√d) × (ℤ√d) → ℤ√d := fun p =>
    if h : p.1.norm.natAbs = a ∧ p.2.norm.natAbs = b then
      canonicalize hd hab_odd (p.1 * p.2) (by rw [Zsqrtd.norm_mul, Int.natAbs_mul, h.1, h.2])
    else 0
  have hbij : (canonSet d a ×ˢ canonSet d b).card = (canonSet d (a * b)).card := by
    refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hc1 := (mem_canonSet_iff hd ha _).mp hp1
      have hc2 := (mem_canonSet_iff hd hb _).mp hp2
      have hn1 : p.1.norm.natAbs = a := by rw [hc1.1]; exact Int.natAbs_natCast a
      have hn2 : p.2.norm.natAbs = b := by rw [hc2.1]; exact Int.natAbs_natCast b
      simp only [f, hn1, hn2, and_self, ↓reduceDIte]
      exact canonicalize_mem_canonSet hd hab_odd _ _
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_product.mp hp₂ with ⟨h2a, h2b⟩
      have hc1a := (mem_canonSet_iff hd ha _).mp h1a
      have hc1b := (mem_canonSet_iff hd hb _).mp h1b
      have hc2a := (mem_canonSet_iff hd ha _).mp h2a
      have hc2b := (mem_canonSet_iff hd hb _).mp h2b
      have hn1a : p₁.1.norm.natAbs = a := by rw [hc1a.1]; exact Int.natAbs_natCast a
      have hn1b : p₁.2.norm.natAbs = b := by rw [hc1b.1]; exact Int.natAbs_natCast b
      have hn2a : p₂.1.norm.natAbs = a := by rw [hc2a.1]; exact Int.natAbs_natCast a
      have hn2b : p₂.2.norm.natAbs = b := by rw [hc2b.1]; exact Int.natAbs_natCast b
      simp only [f, hn1a, hn1b, hn2a, hn2b, and_self, ↓reduceDIte] at heq
      have hass_prod : Associated (p₁.1 * p₁.2) (p₂.1 * p₂.2) :=
        (canonicalize_eq_iff hd hab_odd _ _).mp heq
      have hcop_12 : IsUnit (gcd p₁.1 p₂.2) := by
        have hg1 : (gcd p₁.1 p₂.2).norm.natAbs ∣ a := by
          rcases gcd_dvd_left p₁.1 p₂.2 with ⟨c, hc⟩
          have h := congr_arg (fun z : ℤ√d => z.norm.natAbs) hc
          rw [hn1a, Zsqrtd.norm_mul, Int.natAbs_mul] at h
          exact ⟨c.norm.natAbs, h⟩
        have hg2 : (gcd p₁.1 p₂.2).norm.natAbs ∣ b := by
          rcases gcd_dvd_right p₁.1 p₂.2 with ⟨c, hc⟩
          have h := congr_arg (fun z : ℤ√d => z.norm.natAbs) hc
          rw [hn2b, Zsqrtd.norm_mul, Int.natAbs_mul] at h
          exact ⟨c.norm.natAbs, h⟩
        exact Zsqrtd.norm_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg1 hg2))
      have h1_dvd_2 : p₁.1 ∣ p₂.1 := by
        have hdvd : p₁.1 ∣ p₂.1 * p₂.2 := dvd_trans (dvd_mul_right p₁.1 p₁.2) hass_prod.dvd
        have hrel : IsRelPrime p₁.1 p₂.2 := fun x hx1 hx2 =>
          isUnit_of_dvd_unit (dvd_gcd hx1 hx2) hcop_12
        exact hrel.dvd_of_dvd_mul_right hdvd
      have h2_dvd_1 : p₂.1 ∣ p₁.1 := by
        have hcop_21 : IsUnit (gcd p₂.1 p₁.2) := by
          have hg1 : (gcd p₂.1 p₁.2).norm.natAbs ∣ a := by
            rcases gcd_dvd_left p₂.1 p₁.2 with ⟨c, hc⟩
            have h := congr_arg (fun z : ℤ√d => z.norm.natAbs) hc
            rw [hn2a, Zsqrtd.norm_mul, Int.natAbs_mul] at h
            exact ⟨c.norm.natAbs, h⟩
          have hg2 : (gcd p₂.1 p₁.2).norm.natAbs ∣ b := by
            rcases gcd_dvd_right p₂.1 p₁.2 with ⟨c, hc⟩
            have h := congr_arg (fun z : ℤ√d => z.norm.natAbs) hc
            rw [hn1b, Zsqrtd.norm_mul, Int.natAbs_mul] at h
            exact ⟨c.norm.natAbs, h⟩
          exact Zsqrtd.norm_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg1 hg2))
        have hdvd : p₂.1 ∣ p₁.1 * p₁.2 := dvd_trans (dvd_mul_right p₂.1 p₂.2) hass_prod.symm.dvd
        have hrel : IsRelPrime p₂.1 p₁.2 := fun x hx1 hx2 =>
          isUnit_of_dvd_unit (dvd_gcd hx1 hx2) hcop_21
        exact hrel.dvd_of_dvd_mul_right hdvd
      have hfst : p₁.1 = p₂.1 :=
        eq_of_isCanon_of_associated hd ha hc1a hc2a (associated_of_dvd_dvd h1_dvd_2 h2_dvd_1)
      have hp1_ne : p₁.1 ≠ 0 := by
        intro h0; rw [h0, Zsqrtd.norm_zero] at hn1a; omega
      have hass_snd : Associated p₁.2 p₂.2 := by
        rw [← hfst] at hass_prod
        rcases hass_prod with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        exact mul_left_cancel₀ hp1_ne (by rw [← mul_assoc, hu])
      have hsnd : p₁.2 = p₂.2 :=
        eq_of_isCanon_of_associated hd hb hc1b hc2b hass_snd
      exact Prod.ext hfst hsnd
    · intro x hx
      have hxc := (mem_canonSet_iff hd hab_odd _).mp hx
      have hxn : x.norm.natAbs = a * b := by rw [hxc.1]; exact Int.natAbs_natCast (a * b)
      have hx_dvd_ab : x ∣ (a : ℤ√d) * (b : ℤ√d) := by
        refine ⟨star x, ?_⟩
        rw [← Zsqrtd.norm_eq_mul_conj, hxc.1]
        push_cast; rfl
      set u := EuclideanDomain.gcd x (a : ℤ√d)
      set v := EuclideanDomain.gcd x (b : ℤ√d)
      have hu_x : u ∣ x := EuclideanDomain.gcd_dvd_left x (a : ℤ√d)
      have hu_a : u ∣ (a : ℤ√d) := EuclideanDomain.gcd_dvd_right x (a : ℤ√d)
      have hv_x : v ∣ x := EuclideanDomain.gcd_dvd_left x (b : ℤ√d)
      have hv_b : v ∣ (b : ℤ√d) := EuclideanDomain.gcd_dvd_right x (b : ℤ√d)
      have huv_cop : IsCoprime u v := by
        rcases hcop_ring with ⟨r, s, hrs⟩
        rcases hu_a with ⟨a', ha'⟩
        rcases hv_b with ⟨b', hb'⟩
        refine ⟨r * a', s * b', ?_⟩
        calc (r * a') * u + (s * b') * v = r * (u * a') + s * (v * b') := by ring
          _ = r * (a : ℤ√d) + s * (b : ℤ√d) := by rw [← ha', ← hb']
          _ = 1 := hrs
      have huv_dvd_x : u * v ∣ x := huv_cop.mul_dvd hu_x hv_x
      have hx_dvd_uv : x ∣ u * v := by
        have hu_bez : u = x * EuclideanDomain.gcdA x (a : ℤ√d) + (a : ℤ√d) * EuclideanDomain.gcdB x (a : ℤ√d) :=
          EuclideanDomain.gcd_eq_gcd_ab x (a : ℤ√d)
        have hv_bez : v = x * EuclideanDomain.gcdA x (b : ℤ√d) + (b : ℤ√d) * EuclideanDomain.gcdB x (b : ℤ√d) :=
          EuclideanDomain.gcd_eq_gcd_ab x (b : ℤ√d)
        have hprod : u * v =
            x * (EuclideanDomain.gcdA x (a : ℤ√d) * x * EuclideanDomain.gcdA x (b : ℤ√d) +
                 EuclideanDomain.gcdA x (a : ℤ√d) * (b : ℤ√d) * EuclideanDomain.gcdB x (b : ℤ√d) +
                 (a : ℤ√d) * EuclideanDomain.gcdB x (a : ℤ√d) * EuclideanDomain.gcdA x (b : ℤ√d)) +
            ((a : ℤ√d) * (b : ℤ√d)) *
              (EuclideanDomain.gcdB x (a : ℤ√d) * EuclideanDomain.gcdB x (b : ℤ√d)) := by
          rw [hu_bez, hv_bez]; ring
        rw [hprod]
        exact dvd_add (dvd_mul_right x _) (dvd_mul_of_dvd_left hx_dvd_ab _)
      have hass_x_uv : Associated x (u * v) := associated_of_dvd_dvd hx_dvd_uv huv_dvd_x
      have hnorm_uv : u.norm.natAbs * v.norm.natAbs = a * b := by
        have h := associated_natAbs_norm_eq hass_x_uv
        rw [hxn, Zsqrtd.norm_mul, Int.natAbs_mul] at h
        exact h.symm
      have hu_dvd_a2 : u.norm.natAbs ∣ a * a := by
        rcases hu_a with ⟨c, hc⟩
        have h := congr_arg (fun z : ℤ√d => z.norm.natAbs) hc
        rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
          Int.natAbs_natCast] at h
        exact ⟨c.norm.natAbs, h⟩
      have hv_dvd_b2 : v.norm.natAbs ∣ b * b := by
        rcases hv_b with ⟨c, hc⟩
        have h := congr_arg (fun z : ℤ√d => z.norm.natAbs) hc
        rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
          Int.natAbs_natCast] at h
        exact ⟨c.norm.natAbs, h⟩
      have hu_cop_b : Nat.Coprime u.norm.natAbs b :=
        Nat.Coprime.coprime_dvd_left hu_dvd_a2 (hcop.mul_left hcop)
      have hv_cop_a : Nat.Coprime v.norm.natAbs a :=
        Nat.Coprime.coprime_dvd_left hv_dvd_b2 (hcop.symm.mul_left hcop.symm)
      have hu_dvd_a : u.norm.natAbs ∣ a :=
        hu_cop_b.dvd_of_dvd_mul_right ⟨v.norm.natAbs, hnorm_uv.symm⟩
      have hv_dvd_b : v.norm.natAbs ∣ b :=
        hv_cop_a.dvd_of_dvd_mul_left ⟨u.norm.natAbs, by rw [← hnorm_uv, mul_comm]⟩
      have hu_le : u.norm.natAbs ≤ a := Nat.le_of_dvd ha_pos hu_dvd_a
      have hv_le : v.norm.natAbs ≤ b := Nat.le_of_dvd hb_pos hv_dvd_b
      have hu_eq : u.norm.natAbs = a := by
        by_contra hlt
        have hlt' : u.norm.natAbs < a := lt_of_le_of_ne hu_le hlt
        have : u.norm.natAbs * v.norm.natAbs < a * b := by
          calc u.norm.natAbs * v.norm.natAbs ≤ u.norm.natAbs * b := Nat.mul_le_mul_left _ hv_le
            _ < a * b := Nat.mul_lt_mul_of_pos_right hlt' hb_pos
        omega
      have hv_eq : v.norm.natAbs = b := by
        rw [hu_eq] at hnorm_uv
        exact mul_left_cancel₀ (Nat.ne_of_gt ha_pos) hnorm_uv
      set u' := canonicalize hd ha u hu_eq
      set v' := canonicalize hd hb v hv_eq
      refine ⟨(u', v'), Finset.mem_product.mpr ⟨canonicalize_mem_canonSet hd ha u hu_eq,
        canonicalize_mem_canonSet hd hb v hv_eq⟩, ?_⟩
      have hu'n : u'.norm.natAbs = a := by
        rw [(canonicalize_isCanon hd ha u hu_eq).1]; exact Int.natAbs_natCast a
      have hv'n : v'.norm.natAbs = b := by
        rw [(canonicalize_isCanon hd hb v hv_eq).1]; exact Int.natAbs_natCast b
      simp only [f, hu'n, hv'n, and_self, ↓reduceDIte]
      have hass_prod : Associated (u' * v') x :=
        ((canonicalize_associated hd ha u hu_eq).symm.mul_mul
          (canonicalize_associated hd hb v hv_eq).symm).trans hass_x_uv.symm
      exact eq_of_isCanon_of_associated hd hab_odd
        (canonicalize_isCanon hd hab_odd _ _) hxc
        ((canonicalize_associated hd hab_odd _ _).symm.trans hass_prod)
  rw [← hbij, Finset.card_product]

/-- Prime-power cardinality for an INERT odd prime (`¬ IsSquare (d : ZMod p)`). -/
lemma canonSet_card_prime_pow_inert {d : ℤ} (hd : ValidD d) {p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hnsq : ¬ IsSquare (d : ZMod p)) :
    ∀ k : ℕ, (canonSet d (p ^ k)).card = if Even k then 1 else 0 := by
  let _ : IsDomain (ℤ√d) := zsqrtd_isDomain hd
  have hp_prime : Prime (p : ℤ√d) :=
    zsqrtd_prime_of_irreducible hd (natCast_irreducible_of_not_isSquare hp hnsq)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · rw [pow_zero, canonSet_card_one hd]; rfl
    · rcases k with _ | k
      · simp only [zero_add, pow_one, Nat.not_even_one, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have hzc := (mem_canonSet_iff hd hp_odd _).mp hz
        have h1 : (p : ℤ√d) ∣ z * star z := by
          rw [← Zsqrtd.norm_eq_mul_conj, hzc.1]; exact dvd_refl _
        have hdiv : (p : ℤ√d) ∣ z := by
          rcases hp_prime.dvd_or_dvd h1 with h | h
          · exact h
          · rcases h with ⟨c, hc⟩
            refine ⟨star c, ?_⟩
            have hst := congr_arg star hc
            simp only [star_star, star_mul] at hst
            have hpst : star (p : ℤ√d) = (p : ℤ√d) := by ext <;> simp
            rw [hpst, mul_comm] at hst
            exact hst
        rcases hdiv with ⟨c, hc⟩
        have hn := congr_arg (fun w : ℤ√d => w.norm.natAbs) hc
        rw [hzc.1, Int.natAbs_natCast, Zsqrtd.norm_mul, Int.natAbs_mul,
          Zsqrtd.norm_natCast] at hn
        have hle : p * p ≤ p := by
          have hc_pos : 1 ≤ c.norm.natAbs := by
            by_contra h0
            have : c.norm.natAbs = 0 := by omega
            have hc0 : c = 0 := (zsqrtd_norm_eq_zero_iff hd c).mp (Int.natAbs_eq_zero.mp this)
            rw [hc0, mul_zero] at hc
            have h0n := hzc.1
            rw [hc, Zsqrtd.norm_zero] at h0n
            have := hp.pos; omega
          have hpp : ((p : ℤ) * (p : ℤ)).natAbs = p * p := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [hpp] at hn
          nlinarith
        have := hp.two_le; nlinarith
      · have hodd_k : Odd (p ^ k) := hp_odd.pow
        have hodd_k2 : Odd (p ^ (k + 2)) := hp_odd.pow
        have heven_iff : Even (k + 2) ↔ Even k := by
          constructor <;> rintro ⟨m, hm⟩
          · exact ⟨m - 1, by omega⟩
          · exact ⟨m + 1, by omega⟩
        rw [if_congr heven_iff rfl rfl, ← ih k (by omega)]
        refine (Finset.card_bij (fun z _ => (p : ℤ√d) * z) ?_ ?_ ?_).symm
        · intro z hz
          have hzc := (mem_canonSet_iff hd hodd_k _).mp hz
          rw [mem_canonSet_iff hd hodd_k2]
          refine ⟨?_, ?_, ?_⟩
          · rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hzc.1]; push_cast; ring
          · simp only [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, zero_mul, add_zero]
            exact mul_pos (Nat.cast_pos.mpr hp.pos) hzc.2.1
          · have hre_m : ((p : ℤ√d) * z).re = (p : ℤ) * z.re := by simp
            have him_m : ((p : ℤ√d) * z).im = (p : ℤ) * z.im := by simp
            rw [hre_m, him_m]
            rcases hd with rfl | rfl | rfl
            · simp only [↓reduceIte] at hzc ⊢
              rcases hzc.2.2 with ⟨hro, hie⟩
              refine ⟨?_, ?_⟩
              · have hp_int_odd : Odd (p : ℤ) := by
                  rcases hp_odd with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩
                exact hp_int_odd.mul hro
              · rcases hie with ⟨m, hm⟩; exact ⟨(p : ℤ) * m, by rw [hm]; ring⟩
            · simp
            · simp only [show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ -2 by decide, ↓reduceIte] at hzc ⊢
              rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr hp.pos)]
              have hp_pos_z : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
              have hzc2 : 2 * |z.im| < z.re := hzc.2.2
              nlinarith
        · intro z₁ _ z₂ _ heq
          have hp_ne : (p : ℤ√d) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          exact mul_left_cancel₀ hp_ne heq
        · intro w hw
          have hwc := (mem_canonSet_iff hd hodd_k2 _).mp hw
          have h1 : (p : ℤ√d) ∣ w * star w := by
            rw [← Zsqrtd.norm_eq_mul_conj, hwc.1]
            refine ⟨((p ^ (k + 1) : ℕ) : ℤ√d), ?_⟩
            push_cast; ring
          have hdiv : (p : ℤ√d) ∣ w := by
            rcases hp_prime.dvd_or_dvd h1 with h | h
            · exact h
            · rcases h with ⟨c, hc⟩
              refine ⟨star c, ?_⟩
              have hst := congr_arg star hc
              simp only [star_star, star_mul] at hst
              have hpst : star (p : ℤ√d) = (p : ℤ√d) := by ext <;> simp
              rw [hpst, mul_comm] at hst
              exact hst
          rcases hdiv with ⟨z, rfl⟩
          refine ⟨z, ?_, rfl⟩
          rw [mem_canonSet_iff hd hodd_k]
          have hp_pos_z : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
          have hp2_ne : ((p : ℤ) * p) ≠ 0 := by positivity
          have hz_norm : z.norm = ((p ^ k : ℕ) : ℤ) := by
            have h := hwc.1
            rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast] at h
            have hpow : ((p ^ (k + 2) : ℕ) : ℤ) = (p * p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
              push_cast; ring
            rw [hpow] at h
            exact mul_left_cancel₀ hp2_ne h
          have hz_re : 0 < z.re := by
            have h := hwc.2.1
            simp only [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, zero_mul, add_zero] at h
            nlinarith
          refine ⟨hz_norm, hz_re, ?_⟩
          have hre_m : ((p : ℤ√d) * z).re = (p : ℤ) * z.re := by simp
          have him_m : ((p : ℤ√d) * z).im = (p : ℤ) * z.im := by simp
          rcases hd with rfl | rfl | rfl
          · simp only [↓reduceIte] at hwc ⊢
            rcases hwc.2.2 with ⟨hro, hie⟩
            rw [hre_m] at hro; rw [him_m] at hie
            have hp_mod2 : (p : ℤ) % 2 = 1 := by rcases hp_odd with ⟨m, rfl⟩; omega
            constructor
            · rcases hro with ⟨a, ha⟩
              have h1 : ((p : ℤ) * z.re) % 2 = 1 := by omega
              rw [Int.mul_emod, hp_mod2, one_mul, Int.emod_emod] at h1
              exact ⟨z.re / 2, by omega⟩
            · rcases hie with ⟨a, ha⟩
              have h1 : ((p : ℤ) * z.im) % 2 = 0 := by omega
              rw [Int.mul_emod, hp_mod2, one_mul, Int.emod_emod] at h1
              exact ⟨z.im / 2, by omega⟩
          · simp
          · have hwc2 := hwc.2.2
            simp only [show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ -2 by decide, ↓reduceIte,
              hre_m, him_m] at hwc2 ⊢
            rw [abs_mul, abs_of_pos hp_pos_z] at hwc2
            nlinarith

/-- Prime-power cardinality for a SPLIT odd prime (`IsSquare (d : ZMod p)`). -/
lemma canonSet_card_prime_pow_split {d : ℤ} (hd : ValidD d) {p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hsq : IsSquare (d : ZMod p)) (k : ℕ) :
    (canonSet d (p ^ k)).card = k + 1 := by
  let _ : IsDomain (ℤ√d) := zsqrtd_isDomain hd
  obtain ⟨π, hπ_prime, hπ_norm, hass_p, hnot_assoc⟩ :=
    exists_split_prime_of_isSquare hd hp hp_odd hsq
  have hodd_pk : Odd (p ^ k) := hp_odd.pow
  have hnorm_pow_elem : ∀ (x : ℤ√d) (m : ℕ), (x ^ m).norm = x.norm ^ m := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
  have hnorm_pow : ∀ i ≤ k, (π ^ i * (star π) ^ (k - i)).norm.natAbs = p ^ k := by
    intro i hi
    rw [Zsqrtd.norm_mul, Int.natAbs_mul, hnorm_pow_elem, hnorm_pow_elem,
      Int.natAbs_pow, Int.natAbs_pow, Zsqrtd.norm_conj, hπ_norm, ← pow_add, Nat.add_sub_of_le hi]
  let f : ℕ → ℤ√d := fun i =>
    if h : i ≤ k then canonicalize hd hodd_pk (π ^ i * (star π) ^ (k - i)) (hnorm_pow i h)
    else 0
  have hbij : (Finset.range (k + 1)).card = (canonSet d (p ^ k)).card := by
    refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro i hi
      have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [f, hle, ↓reduceDIte]
      exact canonicalize_mem_canonSet hd hodd_pk _ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have hle1 : i₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
      have hle2 : i₂ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
      simp only [f, hle1, hle2, ↓reduceDIte] at heq
      have hass : Associated (π ^ i₁ * (star π) ^ (k - i₁)) (π ^ i₂ * (star π) ^ (k - i₂)) :=
        (canonicalize_eq_iff hd hodd_pk _ _).mp heq
      by_contra hne
      have hlt_contra : ∀ a b, a < b → b ≤ k →
          Associated (π ^ a * (star π) ^ (k - a)) (π ^ b * (star π) ^ (k - b)) → False := by
        intro a b hab hbk hass'
        have hπ_ne : π ≠ 0 := hπ_prime.ne_zero
        have hsp_ne : star π ≠ 0 := fun h => hπ_ne (by simpa using congr_arg star h)
        have hsplit1 : π ^ a * (star π) ^ (k - a) =
            (π ^ a * (star π) ^ (k - b)) * (star π) ^ (b - a) := by
          rw [mul_assoc, ← pow_add, show k - b + (b - a) = k - a by omega]
        have hsplit2 : π ^ b * (star π) ^ (k - b) =
            (π ^ a * (star π) ^ (k - b)) * π ^ (b - a) := by
          rw [show π ^ b = π ^ a * π ^ (b - a) by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]]
          ring
        rw [hsplit1, hsplit2] at hass'
        have hass_red : Associated ((star π) ^ (b - a)) (π ^ (b - a)) := by
          rcases hass' with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a hπ_ne) (pow_ne_zero _ hsp_ne))
            (by rw [← mul_assoc, hu])
        have hπ_dvd_pow : π ∣ (star π) ^ (b - a) :=
          dvd_trans (dvd_pow_self π (by omega : b - a ≠ 0)) hass_red.symm.dvd
        have hπ_dvd_sp : π ∣ star π := hπ_prime.dvd_of_dvd_pow hπ_dvd_pow
        rcases hπ_dvd_sp with ⟨c, hc⟩
        have hcn : c.norm.natAbs = 1 := by
          have h := congr_arg (fun z : ℤ√d => z.norm.natAbs) hc
          rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul, Int.natAbs_mul, hπ_norm] at h
          have := hp.pos; nlinarith
        have hcu : IsUnit c := Zsqrtd.norm_eq_one_iff.mp hcn
        exact hnot_assoc ⟨hcu.unit, hc.symm⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_contra i₁ i₂ hlt hle2 hass
      · exact hlt_contra i₂ i₁ hgt hle1 hass.symm
    · intro z hz
      have hzc := (mem_canonSet_iff hd hodd_pk _).mp hz
      have hzn : z.norm.natAbs = p ^ k := by rw [hzc.1]; exact Int.natAbs_natCast (p ^ k)
      have hex : ∀ m : ℕ, ∀ w : ℤ√d, w.norm.natAbs = p ^ m →
          ∃ i ≤ m, Associated w (π ^ i * (star π) ^ (m - i)) := by
        intro m
        induction m with
        | zero =>
          intro w hw
          simp only [pow_zero] at hw
          exact ⟨0, le_refl 0, by simpa using associated_one_iff_isUnit.mpr (Zsqrtd.norm_eq_one_iff.mp hw)⟩
        | succ m ihm =>
          intro w hw
          have hp_dvd_ww : (p : ℤ√d) ∣ w * star w := by
            rw [← Zsqrtd.norm_eq_mul_conj]
            have hp_int : (p : ℤ) ∣ w.norm := by
              rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hw]
              exact dvd_pow_self p (Nat.succ_ne_zero m)
            rcases hp_int with ⟨q, hq⟩
            exact ⟨(q : ℤ√d), by rw [hq]; push_cast; rfl⟩
          have hπ_dvd_ww : π ∣ w * star w :=
            dvd_trans (dvd_trans (dvd_mul_right π (star π)) hass_p.dvd) hp_dvd_ww
          rcases hπ_prime.dvd_or_dvd hπ_dvd_ww with h1 | h2
          · rcases h1 with ⟨w', hw'⟩
            have hw'n : w'.norm.natAbs = p ^ m := by
              have h := congr_arg (fun x : ℤ√d => x.norm.natAbs) hw'
              rw [hw, Zsqrtd.norm_mul, Int.natAbs_mul, hπ_norm, pow_succ'] at h
              exact mul_left_cancel₀ hp.ne_zero h.symm
            obtain ⟨i, hi, hass'⟩ := ihm w' hw'n
            refine ⟨i + 1, Nat.succ_le_succ hi, ?_⟩
            rw [hw']
            have hsub : m + 1 - (i + 1) = m - i := by omega
            rw [hsub, pow_succ', mul_assoc]
            exact Associated.mul_left π hass'
          · have hsp_dvd_w : star π ∣ w := by
              rcases h2 with ⟨w', hw'⟩
              refine ⟨star w', ?_⟩
              have hst := congr_arg star hw'
              simp only [star_star, star_mul] at hst
              rw [mul_comm] at hst
              exact hst
            rcases hsp_dvd_w with ⟨w', hw'⟩
            have hw'n : w'.norm.natAbs = p ^ m := by
              have h := congr_arg (fun x : ℤ√d => x.norm.natAbs) hw'
              rw [hw, Zsqrtd.norm_mul, Int.natAbs_mul, Zsqrtd.norm_conj, hπ_norm, pow_succ'] at h
              exact mul_left_cancel₀ hp.ne_zero h.symm
            obtain ⟨i, hi, hass'⟩ := ihm w' hw'n
            refine ⟨i, le_trans hi (Nat.le_succ m), ?_⟩
            rw [hw']
            have hsub : m + 1 - i = (m - i) + 1 := by omega
            rw [hsub, pow_succ', mul_left_comm]
            exact Associated.mul_left (star π) hass'
      obtain ⟨i, hi, hass'⟩ := hex k z hzn
      refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
      simp only [f, hi, ↓reduceDIte]
      exact eq_of_isCanon_of_associated hd hodd_pk
        (canonicalize_isCanon hd hodd_pk _ _) hzc
        ((canonicalize_associated hd hodd_pk _ _).symm.trans hass'.symm)
  rw [← hbij, Finset.card_range]

/-- Exact formula `(canonSet d n).card = idealNormCountP P n` whenever `P p ↔ IsSquare (d : ZMod p)`
on all odd primes `p ∣ n`. -/
theorem canonSet_card_eq_idealNormCountP {d : ℤ} (hd : ValidD d)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ p : ℕ, p.Prime → Odd p → (P p ↔ IsSquare (d : ZMod p))) :
    ∀ n : ℕ, Odd n → (canonSet d n).card = idealNormCountP P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn_odd
    have hn_ne0 : n ≠ 0 := by rcases hn_odd with ⟨k, rfl⟩; omega
    by_cases hn1 : n = 1
    · subst hn1
      rw [canonSet_card_one hd]
      simp [idealNormCountP]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : Odd p := hn_odd.of_dvd_nat hp_dvd
      set e := n.factorization p
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp hn_ne0 hp_dvd
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ e
      have hnm : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hcop : Nat.Coprime (p ^ e) m := by
        have hnotdvd : ¬ p ∣ m := by
          intro h
          have h1 : p ^ (e + 1) ∣ n := by
            rcases h with ⟨r, hr⟩
            refine ⟨r, ?_⟩
            calc n = p ^ e * m := hnm.symm
              _ = p ^ e * (p * r) := by rw [hr]
              _ = p ^ (e + 1) * r := by ring
          have hle := (hp.pow_dvd_iff_le_factorization hn_ne0).mp h1
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnotdvd).pow_left e
      have hm_odd : Odd m := hn_odd.of_dvd_nat ⟨p ^ e, by rw [mul_comm]; exact hnm.symm⟩
      have hm_ne0 : m ≠ 0 := by rcases hm_odd with ⟨k, hk⟩; omega
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt he_pos)
      have hm_lt : m < n := by
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne0
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm_pos
          _ = n := hnm
      rw [← hnm, canonSet_card_mul hd hp_odd.pow hm_odd hcop, ih m hm_lt hm_odd]
      have hpf_union : (p ^ e * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hm_ne0,
          Nat.primeFactors_pow p (Nat.ne_of_gt he_pos), hp.primeFactors]
        simp
      have hp_not_mem_m : p ∉ m.primeFactors := by
        intro hmem
        have hdvd := Nat.dvd_of_mem_primeFactors hmem
        have hcop_p : Nat.Coprime p m := hcop.coprime_dvd_left (dvd_pow_self p (Nat.ne_of_gt he_pos))
        exact hp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
      have hfac_p : (p ^ e * m).factorization p = e := by rw [hnm]
      have hfac_q : ∀ q ∈ m.primeFactors, (p ^ e * m).factorization q = m.factorization q := by
        intro q hq
        have hqp : q ≠ p := fun h => hp_not_mem_m (h ▸ hq)
        rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm_ne0, Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      have hmul_ne0 : p ^ e * m ≠ 0 := by rw [hnm]; exact hn_ne0
      unfold idealNormCountP
      simp only [hm_ne0, hmul_ne0, ↓reduceIte]
      by_cases hPp : P p
      · have hsq : IsSquare (d : ZMod p) := (hP p hp hp_odd).mp hPp
        rw [canonSet_card_prime_pow_split hd hp hp_odd hsq e]
        have hcond_iff :
            (∀ q ∈ (p ^ e * m).primeFactors, ¬ P q → Even ((p ^ e * m).factorization q)) ↔
            (∀ q ∈ m.primeFactors, ¬ P q → Even (m.factorization q)) := by
          rw [hpf_union]
          constructor
          · intro h q hq hns
            rw [← hfac_q q hq]
            exact h q (Finset.mem_insert_of_mem hq) hns
          · intro h q hq hns
            rcases Finset.mem_insert.mp hq with rfl | hqm
            · exact absurd hPp hns
            · rw [hfac_q q hqm]; exact h q hqm hns
        split_ifs
        · rw [hpf_union, Finset.filter_insert]
          simp only [hPp, ↓reduceIte]
          rw [Finset.prod_insert (by intro h; exact hp_not_mem_m (Finset.mem_filter.mp h).1), hfac_p]
          congr 1
          refine Finset.prod_congr rfl fun q hq => ?_
          rw [hfac_q q (Finset.mem_filter.mp hq).1]
        · exact absurd (hcond_iff.mpr ‹_›) ‹_›
        · exact absurd (hcond_iff.mp ‹_›) ‹_›
        · rw [mul_zero]
      · have hnsq : ¬ IsSquare (d : ZMod p) := mt (hP p hp hp_odd).mpr hPp
        rw [canonSet_card_prime_pow_inert hd hp hp_odd hnsq e]
        by_cases hev : Even e
        · simp only [hev, ↓reduceIte, one_mul]
          have hcond_iff :
              (∀ q ∈ (p ^ e * m).primeFactors, ¬ P q → Even ((p ^ e * m).factorization q)) ↔
              (∀ q ∈ m.primeFactors, ¬ P q → Even (m.factorization q)) := by
            rw [hpf_union]
            constructor
            · intro h q hq hns
              rw [← hfac_q q hq]
              exact h q (Finset.mem_insert_of_mem hq) hns
            · intro h q hq hns
              rcases Finset.mem_insert.mp hq with rfl | hqm
              · rw [hfac_p]; exact hev
              · rw [hfac_q q hqm]; exact h q hqm hns
          split_ifs
          · rw [hpf_union, Finset.filter_insert]
            simp only [hPp, ↓reduceIte]
            refine Finset.prod_congr rfl fun q hq => ?_
            rw [hfac_q q (Finset.mem_filter.mp hq).1]
          · exact absurd (hcond_iff.mpr ‹_›) ‹_›
          · exact absurd (hcond_iff.mp ‹_›) ‹_›
          · rfl
        · have hfail : ¬ (∀ q ∈ (p ^ e * m).primeFactors,
              ¬ P q → Even ((p ^ e * m).factorization q)) := by
            intro h
            have := h p (by rw [hpf_union]; exact Finset.mem_insert_self p _) hPp
            rw [hfac_p] at this
            exact hev this
          split_ifs <;> simp_all

end IdealNormCount

/-! ### 6. Connecting `rH1`, `rH2`, `rH3` to `canonSet` -/

section ConnectRH

/-- Exact identity `2 * rH1 n + (if IsSquare n then 1 else 0) = (canonSet (-1) n).card`
for every odd `n ≥ 1`. -/
lemma two_mul_rH1_add_sq {n : ℕ} (hn_odd : Odd n) :
    2 * rH1 n + (if IsSquare n then 1 else 0) = (canonSet (-1) n).card := by
  have hd : ValidD (-1) := Or.inl rfl
  let S0 := (canonSet (-1) n).filter (fun z => z.im = 0)
  let Spos := (canonSet (-1) n).filter (fun z => 0 < z.im)
  let Sneg := (canonSet (-1) n).filter (fun z => z.im < 0)
  have hpart : (canonSet (-1) n).card = Spos.card + Sneg.card + S0.card := by
    have hu : canonSet (-1) n = (Spos ∪ Sneg) ∪ S0 := by
      ext z; simp only [Spos, Sneg, S0, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz
        rcases lt_trichotomy z.im 0 with h | h | h
        · left; right; exact ⟨hz, h⟩
        · right; exact ⟨hz, h⟩
        · left; left; exact ⟨hz, h⟩
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    have hd1 : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (Spos ∪ Sneg) S0 := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Spos, Sneg, S0, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    rw [hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hneg_eq : Sneg.card = Spos.card := by
    refine Finset.card_bij (fun z _ => star z) ?_ ?_ ?_
    · intro z hz
      simp only [Sneg, Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz ⊢
      rcases hz with ⟨⟨hzn, hre, hro, hie⟩, hlt⟩
      exact ⟨⟨by rw [Zsqrtd.norm_conj, hzn], by simpa using hre,
        by simp [hro, hie.neg]⟩, by simp; omega⟩
    · intro z₁ _ z₂ _ h; simpa using congr_arg star h
    · intro z hz
      refine ⟨star z, ?_, star_star z⟩
      simp only [Sneg, Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz ⊢
      rcases hz with ⟨⟨hzn, hre, hro, hie⟩, hgt⟩
      exact ⟨⟨by rw [Zsqrtd.norm_conj, hzn], by simpa using hre,
        by simp [hro, hie.neg]⟩, by simp; omega⟩
  have h0_card : S0.card = if IsSquare n then 1 else 0 := by
    by_cases hsq : IsSquare n
    · simp only [hsq, ↓reduceIte]
      rcases hsq with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        rcases hn_odd with ⟨m, hm⟩; omega
      have hk_odd : Odd k := (Nat.odd_mul.mp (hk ▸ hn_odd)).1
      have hset : S0 = {⟨(k : ℤ), 0⟩} := by
        ext z
        simp only [S0, Finset.mem_filter, mem_canonSet_iff hd hn_odd, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hzn, hre, -⟩, him0⟩
          have hz_sq : z.re * z.re = (k : ℤ) * (k : ℤ) := by
            rw [Zsqrtd.norm_def, him0] at hzn
            have : (n : ℤ) = (k : ℤ) * (k : ℤ) := by exact_mod_cast hk
            linarith
          have hzre : z.re = (k : ℤ) := by nlinarith
          ext <;> simp [hzre, him0]
        · rintro rfl
          refine ⟨⟨?_, by simp; omega, ?_⟩, rfl⟩
          · rw [Zsqrtd.norm_def]; simp; exact_mod_cast hk.symm
          · simp only [↓reduceIte]
            exact ⟨by rcases hk_odd with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩, ⟨0, by ring⟩⟩
      rw [hset, Finset.card_singleton]
    · simp only [hsq, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [S0, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz
      apply hsq
      refine ⟨z.re.natAbs, ?_⟩
      have h1 : z.re * z.re = (n : ℤ) := by
        have := hz.1.1; rw [Zsqrtd.norm_def, hz.2] at this; linarith
      have : ((z.re.natAbs * z.re.natAbs : ℕ) : ℤ) = (n : ℤ) := by
        push_cast; rw [← sq, sq_abs]; linarith
      exact_mod_cast this.symm
  have hpos_eq : Spos.card = rH1 n := by
    unfold rH1
    refine Finset.card_bij (fun z _ => (z.re.natAbs, (z.im / 2).natAbs)) ?_ ?_ ?_
    · intro z hz
      simp only [Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz
      rcases hz with ⟨⟨hzn, hre, hcond⟩, him_pos⟩
      simp only [↓reduceIte] at hcond
      rcases hcond with ⟨hro, ⟨c, hc⟩⟩
      have hc_pos : 0 < c := by omega
      have hdiv : z.im / 2 = c := by omega
      have heq_int : ((z.re.natAbs ^ 2 + 4 * c.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        push_cast; rw [abs_of_pos hre, abs_of_pos hc_pos]
        have : z.re * z.re + z.im * z.im = (n : ℤ) := by simpa [Zsqrtd.norm_def] using hzn
        nlinarith
      have heq : z.re.natAbs ^ 2 + 4 * c.natAbs ^ 2 = n := by exact_mod_cast heq_int
      rw [hdiv]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩,
        Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩⟩, ?_, heq⟩
      rcases hro with ⟨m, hm⟩
      exact ⟨m.natAbs, by omega⟩
    · intro z₁ h₁ z₂ h₂ heq
      simp only [Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at h₁ h₂
      have hc1 := h₁.1.2.2; simp only [↓reduceIte] at hc1
      have hc2 := h₂.1.2.2; simp only [↓reduceIte] at hc2
      rcases hc1.2 with ⟨c₁, hc₁⟩; rcases hc2.2 with ⟨c₂, hc₂⟩
      have hre1 : 0 < z₁.re := h₁.1.2.1
      have hre2 : 0 < z₂.re := h₂.1.2.1
      have him1 : 0 < z₁.im := h₁.2
      have him2 : 0 < z₂.im := h₂.2
      have hre_eq : z₁.re.natAbs = z₂.re.natAbs := congr_arg Prod.fst heq
      have him_eq : (z₁.im / 2).natAbs = (z₂.im / 2).natAbs := congr_arg Prod.snd heq
      ext <;> omega
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_box, ha_odd, heq⟩
      rcases Finset.mem_product.mp hp_box with ⟨ha_icc, hb_icc⟩
      rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, _⟩
      rcases Finset.mem_Icc.mp hb_icc with ⟨hb1, _⟩
      refine ⟨⟨(p.1 : ℤ), 2 * (p.2 : ℤ)⟩, ?_, ?_⟩
      · simp only [Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd]
        refine ⟨⟨?_, by simp; omega, ?_⟩, by simp; omega⟩
        · rw [Zsqrtd.norm_def]; simp
          have : ((p.1 ^ 2 + 4 * p.2 ^ 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast heq
          push_cast at this; linarith
        · simp only [↓reduceIte]
          exact ⟨by rcases ha_odd with ⟨m, hm⟩; exact ⟨(m : ℤ), by exact_mod_cast hm⟩,
            ⟨(p.2 : ℤ), by ring⟩⟩
      · ext <;> simp
  rw [hpart, hneg_eq, h0_card, hpos_eq]; ring

/-- Exact identity `2 * rH2 n + (if IsSquare n then 1 else 0) = (canonSet (-2) n).card`
for every odd `n ≥ 1`. -/
lemma two_mul_rH2_add_sq {n : ℕ} (hn_odd : Odd n) :
    2 * rH2 n + (if IsSquare n then 1 else 0) = (canonSet (-2) n).card := by
  have hd : ValidD (-2) := Or.inr (Or.inl rfl)
  let S0 := (canonSet (-2) n).filter (fun z => z.im = 0)
  let Spos := (canonSet (-2) n).filter (fun z => 0 < z.im)
  let Sneg := (canonSet (-2) n).filter (fun z => z.im < 0)
  have hpart : (canonSet (-2) n).card = Spos.card + Sneg.card + S0.card := by
    have hu : canonSet (-2) n = (Spos ∪ Sneg) ∪ S0 := by
      ext z; simp only [Spos, Sneg, S0, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz
        rcases lt_trichotomy z.im 0 with h | h | h
        · left; right; exact ⟨hz, h⟩
        · right; exact ⟨hz, h⟩
        · left; left; exact ⟨hz, h⟩
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    have hd1 : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (Spos ∪ Sneg) S0 := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Spos, Sneg, S0, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    rw [hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hneg_eq : Sneg.card = Spos.card := by
    refine Finset.card_bij (fun z _ => star z) ?_ ?_ ?_
    · intro z hz
      simp only [Sneg, Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz ⊢
      rcases hz with ⟨⟨hzn, hre, _⟩, hlt⟩
      exact ⟨⟨by rw [Zsqrtd.norm_conj, hzn], by simpa using hre, by simp⟩, by simp; omega⟩
    · intro z₁ _ z₂ _ h; simpa using congr_arg star h
    · intro z hz
      refine ⟨star z, ?_, star_star z⟩
      simp only [Sneg, Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz ⊢
      rcases hz with ⟨⟨hzn, hre, _⟩, hgt⟩
      exact ⟨⟨by rw [Zsqrtd.norm_conj, hzn], by simpa using hre, by simp⟩, by simp; omega⟩
  have h0_card : S0.card = if IsSquare n then 1 else 0 := by
    by_cases hsq : IsSquare n
    · simp only [hsq, ↓reduceIte]
      rcases hsq with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        rcases hn_odd with ⟨m, hm⟩; omega
      have hset : S0 = {⟨(k : ℤ), 0⟩} := by
        ext z
        simp only [S0, Finset.mem_filter, mem_canonSet_iff hd hn_odd, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hzn, hre, -⟩, him0⟩
          have hz_sq : z.re * z.re = (k : ℤ) * (k : ℤ) := by
            rw [Zsqrtd.norm_def, him0] at hzn
            have : (n : ℤ) = (k : ℤ) * (k : ℤ) := by exact_mod_cast hk
            linarith
          have hzre : z.re = (k : ℤ) := by nlinarith
          ext <;> simp [hzre, him0]
        · rintro rfl
          refine ⟨⟨?_, by simp; omega, by simp⟩, rfl⟩
          rw [Zsqrtd.norm_def]; simp; exact_mod_cast hk.symm
      rw [hset, Finset.card_singleton]
    · simp only [hsq, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [S0, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz
      apply hsq
      refine ⟨z.re.natAbs, ?_⟩
      have h1 : z.re * z.re = (n : ℤ) := by
        have := hz.1.1; rw [Zsqrtd.norm_def, hz.2] at this; linarith
      have : ((z.re.natAbs * z.re.natAbs : ℕ) : ℤ) = (n : ℤ) := by
        push_cast; rw [← sq, sq_abs]; linarith
      exact_mod_cast this.symm
  have hpos_eq : Spos.card = rH2 n := by
    unfold rH2
    refine Finset.card_bij (fun z _ => (z.re.natAbs, z.im.natAbs)) ?_ ?_ ?_
    · intro z hz
      simp only [Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz
      rcases hz with ⟨⟨hzn, hre, _⟩, him_pos⟩
      have heq_int : ((z.re.natAbs ^ 2 + 2 * z.im.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        push_cast; rw [abs_of_pos hre, abs_of_pos him_pos]
        have : z.re * z.re + 2 * z.im * z.im = (n : ℤ) := by simpa [Zsqrtd.norm_def] using hzn
        nlinarith
      have heq : z.re.natAbs ^ 2 + 2 * z.im.natAbs ^ 2 = n := by exact_mod_cast heq_int
      have ha_odd : Odd z.re.natAbs := by
        rcases hn_odd with ⟨m, hm⟩
        have h1 : (z.re.natAbs * z.re.natAbs) % 2 = 1 := by
          have : z.re.natAbs * z.re.natAbs + 2 * (z.im.natAbs * z.im.natAbs) = 2 * m + 1 := by
            linarith [sq z.re.natAbs, sq z.im.natAbs]
          omega
        have : z.re.natAbs % 2 = 1 := by
          by_contra h
          have h0 : z.re.natAbs % 2 = 0 := by omega
          have : (z.re.natAbs * z.re.natAbs) % 2 = 0 := by simp [Nat.mul_mod, h0]
          omega
        exact ⟨z.re.natAbs / 2, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩,
        Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩⟩, ha_odd, heq⟩
    · intro z₁ h₁ z₂ h₂ heq
      simp only [Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at h₁ h₂
      have hre1 : 0 < z₁.re := h₁.1.2.1
      have hre2 : 0 < z₂.re := h₂.1.2.1
      have him1 : 0 < z₁.im := h₁.2
      have him2 : 0 < z₂.im := h₂.2
      have hre_eq : z₁.re.natAbs = z₂.re.natAbs := congr_arg Prod.fst heq
      have him_eq : z₁.im.natAbs = z₂.im.natAbs := congr_arg Prod.snd heq
      ext <;> omega
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_box, _, heq⟩
      rcases Finset.mem_product.mp hp_box with ⟨ha_icc, hb_icc⟩
      rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, _⟩
      rcases Finset.mem_Icc.mp hb_icc with ⟨hb1, _⟩
      refine ⟨⟨(p.1 : ℤ), (p.2 : ℤ)⟩, ?_, by ext <;> simp⟩
      simp only [Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd]
      refine ⟨⟨?_, by simp; omega, by simp⟩, by simp; omega⟩
      rw [Zsqrtd.norm_def]; simp
      have : ((p.1 ^ 2 + 2 * p.2 ^ 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast heq
      push_cast at this; linarith
  rw [hpart, hneg_eq, h0_card, hpos_eq]; ring

/-- Exact identity `2 * rH3 n + (if IsSquare n then 1 else 0) = (canonSet 2 n).card`
for every odd `n ≥ 1`. -/
lemma two_mul_rH3_add_sq {n : ℕ} (hn_odd : Odd n) :
    2 * rH3 n + (if IsSquare n then 1 else 0) = (canonSet 2 n).card := by
  have hd : ValidD 2 := Or.inr (Or.inr rfl)
  let S0 := (canonSet 2 n).filter (fun z => z.im = 0)
  let Spos := (canonSet 2 n).filter (fun z => 0 < z.im)
  let Sneg := (canonSet 2 n).filter (fun z => z.im < 0)
  have hpart : (canonSet 2 n).card = Spos.card + Sneg.card + S0.card := by
    have hu : canonSet 2 n = (Spos ∪ Sneg) ∪ S0 := by
      ext z; simp only [Spos, Sneg, S0, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz
        rcases lt_trichotomy z.im 0 with h | h | h
        · left; right; exact ⟨hz, h⟩
        · right; exact ⟨hz, h⟩
        · left; left; exact ⟨hz, h⟩
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    have hd1 : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (Spos ∪ Sneg) S0 := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Spos, Sneg, S0, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    rw [hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hneg_eq : Sneg.card = Spos.card := by
    refine Finset.card_bij (fun z _ => star z) ?_ ?_ ?_
    · intro z hz
      simp only [Sneg, Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz ⊢
      rcases hz with ⟨⟨hzn, hre, hcond⟩, hlt⟩
      exact ⟨⟨by rw [Zsqrtd.norm_conj, hzn], by simpa using hre, by simpa using hcond⟩, by simp; omega⟩
    · intro z₁ _ z₂ _ h; simpa using congr_arg star h
    · intro z hz
      refine ⟨star z, ?_, star_star z⟩
      simp only [Sneg, Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz ⊢
      rcases hz with ⟨⟨hzn, hre, hcond⟩, hgt⟩
      exact ⟨⟨by rw [Zsqrtd.norm_conj, hzn], by simpa using hre, by simpa using hcond⟩, by simp; omega⟩
  have h0_card : S0.card = if IsSquare n then 1 else 0 := by
    by_cases hsq : IsSquare n
    · simp only [hsq, ↓reduceIte]
      rcases hsq with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        rcases hn_odd with ⟨m, hm⟩; omega
      have hset : S0 = {⟨(k : ℤ), 0⟩} := by
        ext z
        simp only [S0, Finset.mem_filter, mem_canonSet_iff hd hn_odd, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hzn, hre, -⟩, him0⟩
          have hz_sq : z.re * z.re = (k : ℤ) * (k : ℤ) := by
            rw [Zsqrtd.norm_def, him0] at hzn
            have : (n : ℤ) = (k : ℤ) * (k : ℤ) := by exact_mod_cast hk
            linarith
          have hzre : z.re = (k : ℤ) := by nlinarith
          ext <;> simp [hzre, him0]
        · rintro rfl
          refine ⟨⟨?_, by simp; omega, by simp; omega⟩, rfl⟩
          rw [Zsqrtd.norm_def]; simp; exact_mod_cast hk.symm
      rw [hset, Finset.card_singleton]
    · simp only [hsq, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [S0, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz
      apply hsq
      refine ⟨z.re.natAbs, ?_⟩
      have h1 : z.re * z.re = (n : ℤ) := by
        have := hz.1.1; rw [Zsqrtd.norm_def, hz.2] at this; linarith
      have : ((z.re.natAbs * z.re.natAbs : ℕ) : ℤ) = (n : ℤ) := by
        push_cast; rw [← sq, sq_abs]; linarith
      exact_mod_cast this.symm
  have hpos_eq : Spos.card = rH3 n := by
    unfold rH3
    refine Finset.card_bij (fun z _ => (z.re.natAbs, z.im.natAbs)) ?_ ?_ ?_
    · intro z hz
      simp only [Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at hz
      rcases hz with ⟨⟨hzn, hre, hcond⟩, him_pos⟩
      simp only [show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ -2 by decide, ↓reduceIte] at hcond
      rw [abs_of_pos him_pos] at hcond
      have h2b_le : 2 * z.im.natAbs ≤ z.re.natAbs := by omega
      have heq_add_int : ((z.re.natAbs ^ 2 : ℕ) : ℤ) = ((n + 2 * z.im.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [abs_of_pos hre, abs_of_pos him_pos]
        have : z.re * z.re - 2 * z.im * z.im = (n : ℤ) := by simpa [Zsqrtd.norm_def] using hzn
        nlinarith
      have heq_add : z.re.natAbs ^ 2 = n + 2 * z.im.natAbs ^ 2 := by exact_mod_cast heq_add_int
      have heq : z.re.natAbs ^ 2 - 2 * z.im.natAbs ^ 2 = n := by omega
      have ha_odd : Odd z.re.natAbs := by
        rcases hn_odd with ⟨m, hm⟩
        have h1 : (z.re.natAbs * z.re.natAbs) % 2 = 1 := by
          have : z.re.natAbs * z.re.natAbs = 2 * m + 1 + 2 * (z.im.natAbs * z.im.natAbs) := by
            linarith [sq z.re.natAbs, sq z.im.natAbs]
          omega
        have : z.re.natAbs % 2 = 1 := by
          by_contra h
          have h0 : z.re.natAbs % 2 = 0 := by omega
          have : (z.re.natAbs * z.re.natAbs) % 2 = 0 := by simp [Nat.mul_mod, h0]
          omega
        exact ⟨z.re.natAbs / 2, by omega⟩
      have ha_le : z.re.natAbs ≤ 2 * n := by
        have h4b : 4 * z.im.natAbs ^ 2 ≤ z.re.natAbs ^ 2 := by
          have := Nat.mul_le_mul h2b_le h2b_le
          linarith [sq z.re.natAbs, sq z.im.natAbs]
        have hsq_le : z.re.natAbs ^ 2 ≤ 2 * n := by omega
        have ha_pos : 1 ≤ z.re.natAbs := by omega
        nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha_le⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ha_odd, h2b_le, heq⟩
    · intro z₁ h₁ z₂ h₂ heq
      simp only [Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd] at h₁ h₂
      have hre1 : 0 < z₁.re := h₁.1.2.1
      have hre2 : 0 < z₂.re := h₂.1.2.1
      have him1 : 0 < z₁.im := h₁.2
      have him2 : 0 < z₂.im := h₂.2
      have hre_eq : z₁.re.natAbs = z₂.re.natAbs := congr_arg Prod.fst heq
      have him_eq : z₁.im.natAbs = z₂.im.natAbs := congr_arg Prod.snd heq
      ext <;> omega
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_box, ha_odd, h2b_le, heq⟩
      rcases Finset.mem_product.mp hp_box with ⟨ha_icc, hb_icc⟩
      rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, _⟩
      rcases Finset.mem_Icc.mp hb_icc with ⟨hb1, _⟩
      have h2b_lt : 2 * p.2 < p.1 := by
        rcases ha_odd with ⟨m, hm⟩; omega
      have hsq_ge : 2 * p.2 ^ 2 ≤ p.1 ^ 2 := by nlinarith
      have heq_add : p.1 ^ 2 = n + 2 * p.2 ^ 2 := by omega
      refine ⟨⟨(p.1 : ℤ), (p.2 : ℤ)⟩, ?_, by ext <;> simp⟩
      simp only [Spos, Finset.mem_filter, mem_canonSet_iff hd hn_odd]
      refine ⟨⟨?_, by simp; omega, ?_⟩, by simp; omega⟩
      · rw [Zsqrtd.norm_def]; simp
        have h1 : (p.1 : ℤ) * (p.1 : ℤ) - 2 * (p.2 : ℤ) * (p.2 : ℤ) = (n : ℤ) := by
          have : ((p.1 ^ 2 : ℕ) : ℤ) = ((n + 2 * p.2 ^ 2 : ℕ) : ℤ) := by exact_mod_cast heq_add
          push_cast at this; linarith
        linarith
      · simp only [show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ -2 by decide, ↓reduceIte]
        rw [abs_of_pos (by omega)]; omega
  rw [hpart, hneg_eq, h0_card, hpos_eq]; ring

end ConnectRH

/-! ### 7. Parity Lemma: `(idealNormCountP P n - 1_sq) / 2 ≡ rPowPred P n (mod 2)` -/

section ParityLemma

lemma isSquare_iff_forall_even_factorization {n : ℕ} (hn_ne0 : n ≠ 0) :
    IsSquare n ↔ ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
  constructor
  · rintro ⟨k, rfl⟩ p hp
    have hk_ne0 : k ≠ 0 := by intro h; subst h; simp at hn_ne0
    rw [Nat.factorization_mul hk_ne0 hk_ne0, Finsupp.add_apply]
    exact ⟨k.factorization p, rfl⟩
  · intro hall
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn_ne0]
    rw [Finsupp.prod_of_support_subset _ (subset_refl _) _ (fun _ _ => pow_zero _)]
    rw [Nat.support_factorization, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add]
    rcases hall p hp with ⟨a, ha⟩
    congr 1; omega

lemma prod_two_mul_add_one_mod_four {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∏ x ∈ s, (2 * f x + 1)) % 4 = (1 + 2 * ∑ x ∈ s, f x) % 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [Nat.mul_mod, ih]
    set S := ∑ x ∈ t, f x
    have h1 : (2 * f a + 1) * (1 + 2 * S) = 1 + 2 * (f a + S) + 4 * (f a * S) := by ring
    calc ((2 * f a + 1) % 4 * ((1 + 2 * S) % 4)) % 4
        = ((2 * f a + 1) * (1 + 2 * S)) % 4 := by rw [← Nat.mul_mod]
      _ = (1 + 2 * (f a + S) + 4 * (f a * S)) % 4 := by rw [h1]
      _ = (1 + 2 * (f a + S)) % 4 := by omega

lemma card_m_e_for_prime {n p : ℕ} (hn_odd : Odd n) (hp : p.Prime)
    (hall_other : ∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q)) :
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun me => Odd me.1 ∧ me.1 ^ 2 * p ^ me.2 = n)).card =
      (n.factorization p + 1) / 2 := by
  have hn_ne0 : n ≠ 0 := by rcases hn_odd with ⟨k, rfl⟩; omega
  have hp_ge2 : 2 ≤ p := hp.two_le
  set v := n.factorization p
  set r := n / p ^ v
  have hnr : p ^ v * r = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hr_ne0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hnr; exact hn_ne0 hnr.symm
  have hr_odd : Odd r := hn_odd.of_dvd_nat ⟨p ^ v, by rw [mul_comm]; exact hnr.symm⟩
  have hp_not_dvd_r : ¬ p ∣ r := by
    intro h
    have h1 : p ^ (v + 1) ∣ n := by
      rcases h with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc n = p ^ v * r := hnr.symm
        _ = p ^ v * (p * t) := by rw [ht]
        _ = p ^ (v + 1) * t := by ring
    have := (hp.pow_dvd_iff_le_factorization hn_ne0).mp h1
    omega
  have hr_sq : IsSquare r := by
    rw [isSquare_iff_forall_even_factorization hr_ne0]
    intro q hq
    have hpq : p ≠ q := fun h => hp_not_dvd_r (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have hq_n : q ∈ n.primeFactors := by
      rw [← hnr, Nat.primeFactors_mul (pow_ne_zero v hp.ne_zero) hr_ne0]
      exact Finset.mem_union_right _ hq
    have hfac := hall_other q hq_n hpq.symm
    rw [← hnr, Nat.factorization_mul (pow_ne_zero v hp.ne_zero) hr_ne0, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_of_ne hpq.symm, zero_add] at hfac
    exact hfac
  rcases hr_sq with ⟨k, hk⟩
  have hk_odd : Odd k := (Nat.odd_mul.mp (hk ▸ hr_odd)).1
  have hk_pos : 0 < k := by rcases hk_odd with ⟨t, rfl⟩; omega
  have hbij : (Finset.range ((v + 1) / 2)).card =
      ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun me => Odd me.1 ∧ me.1 ^ 2 * p ^ me.2 = n)).card := by
    refine Finset.card_bij (fun j _ => (p ^ j * k, v - 2 * j)) ?_ ?_ ?_
    · intro j hj
      have hj_lt : j < (v + 1) / 2 := Finset.mem_range.mp hj
      have he_pos : 1 ≤ v - 2 * j := by omega
      have heq : (p ^ j * k) ^ 2 * p ^ (v - 2 * j) = n := by
        calc (p ^ j * k) ^ 2 * p ^ (v - 2 * j)
            = p ^ (2 * j + (v - 2 * j)) * (k * k) := by rw [pow_add]; ring
          _ = p ^ v * r := by rw [show 2 * j + (v - 2 * j) = v by omega, ← hk]
          _ = n := hnr
      have hm_odd : Odd (p ^ j * k) := by
        have hp_odd : Odd p := by
          have hv1 : 1 ≤ v := by omega
          have hp_dvd_n : p ∣ n := (hp.dvd_iff_one_le_factorization hn_ne0).mpr hv1
          exact hn_odd.of_dvd_nat hp_dvd_n
        exact hp_odd.pow.mul hk_odd
      have hm_pos : 1 ≤ p ^ j * k := Nat.mul_pos (pow_pos hp.pos j) hk_pos
      have hm_le : p ^ j * k ≤ n := by
        have h1 : 1 ≤ p ^ (v - 2 * j) := Nat.one_le_pow _ _ hp.pos
        nlinarith
      have he_le : v - 2 * j ≤ n := by
        have h1 : v - 2 * j < 2 ^ (v - 2 * j) := Nat.lt_two_pow_self
        have h2 : 2 ^ (v - 2 * j) ≤ p ^ (v - 2 * j) := Nat.pow_le_pow_left hp_ge2 _
        have h3 : 1 ≤ (p ^ j * k) ^ 2 := by nlinarith
        nlinarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
        Finset.mem_Icc.mpr ⟨he_pos, he_le⟩⟩, hm_odd, heq⟩
    · intro j₁ _ j₂ _ heq
      have h1 : p ^ j₁ * k = p ^ j₂ * k := congr_arg Prod.fst heq
      have h2 : p ^ j₁ = p ^ j₂ := mul_right_cancel₀ (Nat.ne_of_gt hk_pos) h1
      exact Nat.pow_right_injective hp.two_le h2
    · intro me hme
      rcases Finset.mem_filter.mp hme with ⟨hme_box, hm_odd, heq⟩
      rcases Finset.mem_product.mp hme_box with ⟨hm_icc, he_icc⟩
      rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, _⟩
      rcases Finset.mem_Icc.mp he_icc with ⟨he1, _⟩
      set j := me.1.factorization p
      have hm_ne0 : me.1 ≠ 0 := by omega
      have hfac_eq : 2 * j + me.2 = v := by
        have h := congr_arg (fun x => x.factorization p) heq
        rw [Nat.factorization_mul (pow_ne_zero 2 hm_ne0) (pow_ne_zero me.2 hp.ne_zero),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hp.factorization_pow, Finsupp.single_eq_same] at h
        exact h
      have hj_lt : j < (v + 1) / 2 := by omega
      have he_eq : me.2 = v - 2 * j := by omega
      have hm_eq : me.1 = p ^ j * k := by
        have hsq_eq : me.1 ^ 2 = (p ^ j * k) ^ 2 := by
          have h1 : me.1 ^ 2 * p ^ me.2 = (p ^ j * k) ^ 2 * p ^ me.2 := by
            rw [heq, he_eq]
            calc n = p ^ v * r := hnr.symm
              _ = p ^ (2 * j + (v - 2 * j)) * (k * k) := by
                  rw [show 2 * j + (v - 2 * j) = v by omega, hk]
              _ = (p ^ j * k) ^ 2 * p ^ (v - 2 * j) := by rw [pow_add]; ring
          exact mul_right_cancel₀ (pow_ne_zero me.2 hp.ne_zero) h1
        have hmul : me.1 * me.1 = (p ^ j * k) * (p ^ j * k) := by simpa [sq] using hsq_eq
        rcases lt_trichotomy me.1 (p ^ j * k) with hlt | heq' | hgt
        · exact absurd (Nat.mul_lt_mul_of_lt_of_lt hlt hlt) (by omega)
        · exact heq'
        · exact absurd (Nat.mul_lt_mul_of_lt_of_lt hgt hgt) (by omega)
      exact ⟨j, Finset.mem_range.mpr hj_lt, Prod.ext hm_eq.symm he_eq.symm⟩
  rw [← hbij, Finset.card_range]

/-- **Master Parity Theorem**: For ANY splitting predicate `P : ℕ → Prop` and ANY odd `n ≥ 1`,
if `2 * r + (if IsSquare n then 1 else 0) = idealNormCountP P n`, then
`r % 2 = rPowPred P n % 2`. -/
theorem parity_of_two_mul_add_sq_eq_idealNormCountP
    (P : ℕ → Prop) [DecidablePred P] {n r : ℕ} (hn_odd : Odd n)
    (hrel : 2 * r + (if IsSquare n then 1 else 0) = idealNormCountP P n) :
    r % 2 = rPowPred P n % 2 := by
  have hn_ne0 : n ≠ 0 := by rcases hn_odd with ⟨k, rfl⟩; omega
  have hrPow_eq : rPowPred P n =
      ∑ p ∈ n.primeFactors.filter P,
        ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
          (fun me => Odd me.1 ∧ me.1 ^ 2 * p ^ me.2 = n)).card := by
    unfold rPowPred
    let S := (Finset.Icc 1 n ×ˢ (Finset.Icc 3 n ×ˢ Finset.Icc 1 n)).filter
      (fun t => Odd t.1 ∧ t.2.1.Prime ∧ P t.2.1 ∧ t.1 ^ 2 * t.2.1 ^ t.2.2 = n)
    have hmap : ∀ t ∈ S, t.2.1 ∈ n.primeFactors.filter P := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_box, _, hp, hPp, heq⟩
      rcases Finset.mem_product.mp ht_box with ⟨_, hpe_box⟩
      rcases Finset.mem_product.mp hpe_box with ⟨_, he_icc⟩
      have he1 : 1 ≤ t.2.2 := (Finset.mem_Icc.mp he_icc).1
      have hp_dvd : t.2.1 ∣ n := by
        rw [← heq]
        exact dvd_mul_of_dvd_right (dvd_pow_self t.2.1 (by omega)) _
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hn_ne0⟩, hPp⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun p hp_mem => ?_
    have hp_pf := (Finset.mem_filter.mp hp_mem).1
    have hPp := (Finset.mem_filter.mp hp_mem).2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
    have hp_odd : Odd p := hn_odd.of_dvd_nat hp_dvd
    have hp_ge3 : 3 ≤ p := by
      have := hp.two_le; rcases hp_odd with ⟨k, hk⟩; omega
    have hp_le_n : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne0) hp_dvd
    refine Finset.card_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, htp⟩
      rcases Finset.mem_filter.mp htS with ⟨ht_box, hm_odd, _, _, heq⟩
      rcases Finset.mem_product.mp ht_box with ⟨hm_icc, hpe_box⟩
      rcases Finset.mem_product.mp hpe_box with ⟨_, he_icc⟩
      subst htp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm_icc, he_icc⟩, hm_odd, heq⟩
    · intro t₁ h₁ t₂ h₂ heq
      have hp1 : t₁.2.1 = p := (Finset.mem_filter.mp h₁).2
      have hp2 : t₂.2.1 = p := (Finset.mem_filter.mp h₂).2
      have hinj := Prod.mk.inj heq
      exact Prod.ext hinj.1 (Prod.ext (hp1.trans hp2.symm) hinj.2)
    · intro me hme
      rcases Finset.mem_filter.mp hme with ⟨hme_box, hm_odd, heq⟩
      rcases Finset.mem_product.mp hme_box with ⟨hm_icc, he_icc⟩
      refine ⟨(me.1, p, me.2), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hm_icc, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge3, hp_le_n⟩, he_icc⟩⟩,
          hm_odd, hp, hPp, heq⟩, rfl⟩
  have hfiber_zero : ∀ p ∈ n.primeFactors,
      (∃ q ∈ n.primeFactors, q ≠ p ∧ ¬ Even (n.factorization q)) →
      ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun me => Odd me.1 ∧ me.1 ^ 2 * p ^ me.2 = n)).card = 0 := by
    intro p hp_mem ⟨q, hq, hqp, hq_nodd⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro me hme
    rcases Finset.mem_filter.mp hme with ⟨hme_box, _, heq⟩
    have hm_ne0 : me.1 ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hme_box).1).1; omega
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hfac := congr_arg (fun x => x.factorization q) heq
    rw [Nat.factorization_mul (pow_ne_zero 2 hm_ne0) (pow_ne_zero me.2 hp_prime.ne_zero),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp_prime.factorization_pow, Finsupp.single_eq_of_ne hqp, add_zero] at hfac
    exact hq_nodd ⟨me.1.factorization q, by omega⟩
  set OddExp := n.primeFactors.filter (fun q => ¬ Even (n.factorization q))
  by_cases hcard0 : OddExp.card = 0
  · have hall_even : ∀ q ∈ n.primeFactors, Even (n.factorization q) := by
      intro q hq
      by_contra hne
      have hmem : q ∈ OddExp := Finset.mem_filter.mpr ⟨hq, hne⟩
      have := Finset.card_pos.mpr ⟨q, hmem⟩
      omega
    have hsq : IsSquare n := (isSquare_iff_forall_even_factorization hn_ne0).mpr hall_even
    simp only [hsq, ↓reduceIte] at hrel
    unfold idealNormCountP at hrel
    simp only [hn_ne0, ↓reduceIte] at hrel
    split_ifs at hrel
    have hprod_eq : ∏ p ∈ n.primeFactors.filter P, (n.factorization p + 1) =
        ∏ p ∈ n.primeFactors.filter P, (2 * (n.factorization p / 2) + 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rcases hall_even p (Finset.mem_filter.mp hp).1 with ⟨a, ha⟩
      omega
    rw [hprod_eq] at hrel
    have hmod4 := prod_two_mul_add_one_mod_four (n.primeFactors.filter P) (fun p => n.factorization p / 2)
    rw [← hrel] at hmod4
    have hrPow_val : rPowPred P n = ∑ p ∈ n.primeFactors.filter P, (n.factorization p / 2) := by
      rw [hrPow_eq]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpf := (Finset.mem_filter.mp hp).1
      rw [card_m_e_for_prime hn_odd (Nat.prime_of_mem_primeFactors hpf) (fun q hq _ => hall_even q hq)]
      rcases hall_even p hpf with ⟨a, ha⟩; omega
    rw [hrPow_val]
    omega
  · have hnsq : ¬ IsSquare n := by
      intro hsq
      have hall := (isSquare_iff_forall_even_factorization hn_ne0).mp hsq
      have hempty : OddExp = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        exact (Finset.mem_filter.mp hq).2 (hall q (Finset.mem_filter.mp hq).1)
      rw [hempty, Finset.card_empty] at hcard0
      exact hcard0 rfl
    simp only [hnsq, ↓reduceIte, add_zero] at hrel
    by_cases hcard1 : OddExp.card = 1
    · rcases Finset.card_eq_one.mp hcard1 with ⟨p₀, hp₀_eq⟩
      have hp₀_mem : p₀ ∈ OddExp := by rw [hp₀_eq]; exact Finset.mem_singleton_self p₀
      have hp₀_pf : p₀ ∈ n.primeFactors := (Finset.mem_filter.mp hp₀_mem).1
      have hp₀_nodd : ¬ Even (n.factorization p₀) := (Finset.mem_filter.mp hp₀_mem).2
      have hother_even : ∀ q ∈ n.primeFactors, q ≠ p₀ → Even (n.factorization q) := by
        intro q hq hqp
        by_contra hne
        have hmem : q ∈ OddExp := Finset.mem_filter.mpr ⟨hq, hne⟩
        rw [hp₀_eq, Finset.mem_singleton] at hmem
        exact hqp hmem
      by_cases hPp₀ : P p₀
      · have hall_inert : ∀ q ∈ n.primeFactors, ¬ P q → Even (n.factorization q) := by
          intro q hq hnq
          exact hother_even q hq (fun h => hnq (h ▸ hPp₀))
        unfold idealNormCountP at hrel
        simp only [hn_ne0, ↓reduceIte] at hrel
        split_ifs at hrel
        have hp₀_filt : p₀ ∈ n.primeFactors.filter P := Finset.mem_filter.mpr ⟨hp₀_pf, hPp₀⟩
        rw [← Finset.mul_prod_erase _ _ hp₀_filt] at hrel
        have hrest_odd : Odd (∏ q ∈ (n.primeFactors.filter P).erase p₀, (n.factorization q + 1)) := by
          have hprod_odd : ∀ s : Finset ℕ, (∀ q ∈ s, Odd (n.factorization q + 1)) →
              Odd (∏ q ∈ s, (n.factorization q + 1)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; exact ⟨0, rfl⟩
            | @insert a t ha ih =>
              intro hall
              rw [Finset.prod_insert ha]
              exact (hall a (Finset.mem_insert_self a t)).mul
                (ih fun q hq => hall q (Finset.mem_insert_of_mem hq))
          apply hprod_odd
          intro q hq
          rcases Finset.mem_erase.mp hq with ⟨hqp, hqfilt⟩
          rcases hother_even q (Finset.mem_filter.mp hqfilt).1 hqp with ⟨a, ha⟩
          exact ⟨a, by omega⟩
        have hvp_even : Even (n.factorization p₀ + 1) := by
          have : n.factorization p₀ % 2 = 1 := by
            by_contra h
            exact hp₀_nodd ⟨n.factorization p₀ / 2, by omega⟩
          exact ⟨(n.factorization p₀ + 1) / 2, by omega⟩
        have hrPow_val : rPowPred P n = (n.factorization p₀ + 1) / 2 := by
          rw [hrPow_eq, Finset.sum_eq_single p₀]
          · exact card_m_e_for_prime hn_odd (Nat.prime_of_mem_primeFactors hp₀_pf) hother_even
          · intro p hp hne
            exact hfiber_zero p (Finset.mem_filter.mp hp).1 ⟨p₀, hp₀_pf, hne.symm, hp₀_nodd⟩
          · intro h; exact absurd hp₀_filt h
        rw [hrPow_val]
        rcases hvp_even with ⟨k, hk⟩
        rcases hrest_odd with ⟨t, ht⟩
        have hdiv2 : r = k * (2 * t + 1) := by
          rw [hk, ht] at hrel
          have h2 : 2 * r = 2 * (k * (2 * t + 1)) := by
            calc 2 * r = (k + k) * (2 * t + 1) := hrel
              _ = 2 * (k * (2 * t + 1)) := by ring
          omega
        have hk_eq : (n.factorization p₀ + 1) / 2 = k := by omega
        rw [hdiv2, hk_eq, Nat.mul_mod]
        have hodd_mod : (2 * t + 1) % 2 = 1 := by omega
        rw [hodd_mod, mul_one, Nat.mod_mod]
      · have hfail : ¬ (∀ q ∈ n.primeFactors, ¬ P q → Even (n.factorization q)) := fun h =>
          hp₀_nodd (h p₀ hp₀_pf hPp₀)
        unfold idealNormCountP at hrel
        simp only [hn_ne0, hfail, ↓reduceIte] at hrel
        have hr0 : r = 0 := by omega
        have hrPow0 : rPowPred P n = 0 := by
          rw [hrPow_eq, Finset.sum_eq_zero]
          intro p hp
          have hne : p₀ ≠ p := fun h => hPp₀ (h ▸ (Finset.mem_filter.mp hp).2)
          exact hfiber_zero p (Finset.mem_filter.mp hp).1 ⟨p₀, hp₀_pf, hne, hp₀_nodd⟩
        rw [hr0, hrPow0]
    · have hcard_ge2 : 2 ≤ OddExp.card := by omega
      have hrPow0 : rPowPred P n = 0 := by
        rw [hrPow_eq, Finset.sum_eq_zero]
        intro p hp
        have hex : ∃ q ∈ OddExp, q ≠ p := by
          obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < OddExp.card)
          by_cases h : q₁ = p
          · exact ⟨q₂, hq₂, fun h2 => hne (h.trans h2.symm)⟩
          · exact ⟨q₁, hq₁, h⟩
        rcases hex with ⟨q, hq, hqp⟩
        exact hfiber_zero p (Finset.mem_filter.mp hp).1
          ⟨q, (Finset.mem_filter.mp hq).1, hqp, (Finset.mem_filter.mp hq).2⟩
      rw [hrPow0, Nat.zero_mod]
      unfold idealNormCountP at hrel
      split_ifs at hrel with h0 hall_inert
      · exact absurd h0 hn_ne0
      · obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < OddExp.card)
        have hq1_pf := (Finset.mem_filter.mp hq₁).1
        have hq2_pf := (Finset.mem_filter.mp hq₂).1
        have hq1_no := (Finset.mem_filter.mp hq₁).2
        have hq2_no := (Finset.mem_filter.mp hq₂).2
        have hPq1 : P q₁ := by by_contra h; exact hq1_no (hall_inert q₁ hq1_pf h)
        have hPq2 : P q₂ := by by_contra h; exact hq2_no (hall_inert q₂ hq2_pf h)
        have hsub : {q₁, q₂} ⊆ n.primeFactors.filter P := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Finset.mem_filter.mpr ⟨hq1_pf, hPq1⟩
          · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨hq2_pf, hPq2⟩
        have hdvd_prod : (n.factorization q₁ + 1) * (n.factorization q₂ + 1) ∣ 2 * r := by
          rw [hrel]
          have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun q => n.factorization q + 1) hsub
          rwa [Finset.prod_pair hne] at h1
        have h2_q1 : 2 ∣ n.factorization q₁ + 1 := by
          have : n.factorization q₁ % 2 = 1 := by
            by_contra h; exact hq1_no ⟨n.factorization q₁ / 2, by omega⟩
          omega
        have h2_q2 : 2 ∣ n.factorization q₂ + 1 := by
          have : n.factorization q₂ % 2 = 1 := by
            by_contra h; exact hq2_no ⟨n.factorization q₂ / 2, by omega⟩
          omega
        have h4_dvd : 4 ∣ 2 * r := dvd_trans (Nat.mul_dvd_mul h2_q1 h2_q2) hdvd_prod
        omega
      · omega

end ParityLemma

/-! ### 8. Harvey's Quadratic-Form Theorems (Theorem 3, Eqs. (3.4)–(3.5)) -/

section HarveyTheorems

lemma isSquare_neg_one_iff_mod4 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [ZMod.exists_sq_eq_neg_one_iff]
  rcases hp_odd with ⟨k, rfl⟩
  omega

lemma isSquare_neg_two_iff_mod8 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rcases hp_odd with ⟨k, rfl⟩; omega
  exact ZMod.exists_sq_eq_neg_two_iff hp2

lemma isSquare_two_iff_mod8 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rcases hp_odd with ⟨k, rfl⟩; omega
  exact ZMod.exists_sq_eq_two_iff hp2

/-- **Harvey `H₁` mod-2 identity (`d = -1`, `p ≡ 1 (mod 4)`):**
For every odd `n ≥ 1`,
`rH1 n % 2 = rPowPred (fun p => p % 4 = 1) n % 2`. -/
theorem harvey_h1_mod2 {n : ℕ} (hn_odd : Odd n) :
    rH1 n % 2 = rPowPred (fun p => p % 4 = 1) n % 2 := by
  have h1 := two_mul_rH1_add_sq hn_odd
  rw [canonSet_card_eq_idealNormCountP (Or.inl rfl) (fun p => p % 4 = 1)
    (fun p hp hp_odd => by simpa using (isSquare_neg_one_iff_mod4 hp hp_odd).symm) n hn_odd] at h1
  exact parity_of_two_mul_add_sq_eq_idealNormCountP (fun p => p % 4 = 1) hn_odd h1

/-- **Harvey `H₂` mod-2 identity (`d = -2`, `p ≡ 1, 3 (mod 8)`):**
For every odd `n ≥ 1`,
`rH2 n % 2 = rPowPred (fun p => p % 8 = 1 ∨ p % 8 = 3) n % 2`. -/
theorem harvey_h2_mod2 {n : ℕ} (hn_odd : Odd n) :
    rH2 n % 2 = rPowPred (fun p => p % 8 = 1 ∨ p % 8 = 3) n % 2 := by
  have h1 := two_mul_rH2_add_sq hn_odd
  rw [canonSet_card_eq_idealNormCountP (Or.inr (Or.inl rfl)) (fun p => p % 8 = 1 ∨ p % 8 = 3)
    (fun p hp hp_odd => by simpa using (isSquare_neg_two_iff_mod8 hp hp_odd).symm) n hn_odd] at h1
  exact parity_of_two_mul_add_sq_eq_idealNormCountP (fun p => p % 8 = 1 ∨ p % 8 = 3) hn_odd h1

/-- **Harvey `H₃` mod-2 identity (`d = 2`, `p ≡ 1, 7 (mod 8)`):**
For every odd `n ≥ 1`,
`rH3 n % 2 = rPowPred (fun p => p % 8 = 1 ∨ p % 8 = 7) n % 2`. -/
theorem harvey_h3_mod2 {n : ℕ} (hn_odd : Odd n) :
    rH3 n % 2 = rPowPred (fun p => p % 8 = 1 ∨ p % 8 = 7) n % 2 := by
  have h1 := two_mul_rH3_add_sq hn_odd
  rw [canonSet_card_eq_idealNormCountP (Or.inr (Or.inr rfl)) (fun p => p % 8 = 1 ∨ p % 8 = 7)
    (fun p hp hp_odd => by simpa using (isSquare_two_iff_mod8 hp hp_odd).symm) n hn_odd] at h1
  exact parity_of_two_mul_add_sq_eq_idealNormCountP (fun p => p % 8 = 1 ∨ p % 8 = 7) hn_odd h1

/-- **Theorem 3 (`harvey_total_identity`, Eq. (3.5) of `Paper/main.tex`, Theorem 2.6 of Harvey):**
For every odd positive integer `n`,
`(rH1 n + rH2 n + rH3 n) % 2 = rPow n % 2`. -/
theorem harvey_total_identity {n : ℕ} (hn_odd : Odd n) :
    (rH1 n + rH2 n + rH3 n) % 2 = rPow n % 2 := by
  have hmod : (rH1 n + rH2 n + rH3 n) % 2 =
      (rPowPred (fun p => p % 4 = 1) n +
       rPowPred (fun p => p % 8 = 1 ∨ p % 8 = 3) n +
       rPowPred (fun p => p % 8 = 1 ∨ p % 8 = 7) n) % 2 := by
    have h1 := harvey_h1_mod2 hn_odd
    have h2 := harvey_h2_mod2 hn_odd
    have h3 := harvey_h3_mod2 hn_odd
    omega
  rw [hmod]
  let base := (Finset.Icc 1 n ×ˢ (Finset.Icc 3 n ×ˢ Finset.Icc 1 n)).filter
    (fun t => Odd t.1 ∧ t.2.1.Prime ∧ t.1 ^ 2 * t.2.1 ^ t.2.2 = n)
  have hrPow_base : ∀ (P : ℕ → Prop) [DecidablePred P],
      rPowPred P n = (base.filter (fun t => P t.2.1)).card := by
    intro P _
    unfold rPowPred base
    congr 1; ext t; simp only [Finset.mem_filter]; tauto
  rw [hrPow_base, hrPow_base, hrPow_base, rPow, hrPow_base]
  simp only [Finset.filter_true]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum_mod : (∑ t ∈ base,
      ((if t.2.1 % 4 = 1 then 1 else 0) +
       (if t.2.1 % 8 = 1 ∨ t.2.1 % 8 = 3 then 1 else 0) +
       (if t.2.1 % 8 = 1 ∨ t.2.1 % 8 = 7 then 1 else 0))) % 2 =
      (∑ _t ∈ base, 1) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hprime : t.2.1.Prime := (Finset.mem_filter.mp ht).2.2.1
    have hge3 : 3 ≤ t.2.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp ht).1).2).1).1
    have hodd : t.2.1 % 2 = 1 := by
      have := hprime.eq_two_or_odd; omega
    have hmod8 : t.2.1 % 8 = 1 ∨ t.2.1 % 8 = 3 ∨ t.2.1 % 8 = 5 ∨ t.2.1 % 8 = 7 := by omega
    rcases hmod8 with h | h | h | h
    · have h4 : t.2.1 % 4 = 1 := by omega
      simp [h, h4]
    · have h4 : t.2.1 % 4 = 3 := by omega
      simp [h, h4]
    · have h4 : t.2.1 % 4 = 1 := by omega
      simp [h, h4]
    · have h4 : t.2.1 % 4 = 3 := by omega
      simp [h, h4]
  rw [hsum_mod, Finset.sum_const, smul_eq_mul, mul_one]

/-- **Prime Indicator Corollary (`harvey_prime_indicator`):**
If `n ≥ 3` is odd, not divisible by any odd square `m^2` (`m ≥ 3`), and not a proper prime
power `p^e` (`e ≥ 2`), then `(rH1 n + rH2 n + rH3 n) % 2 = if n.Prime then 1 else 0`. -/
theorem harvey_prime_indicator {n : ℕ} (hn_ge3 : 3 ≤ n) (hn_odd : Odd n)
    (hsqfree : ∀ m : ℕ, Odd m → 3 ≤ m → ¬ m ^ 2 ∣ n)
    (hnot_ppow : ∀ p e : ℕ, p.Prime → 2 ≤ e → p ^ e ≠ n) :
    (rH1 n + rH2 n + rH3 n) % 2 = if n.Prime then 1 else 0 := by
  rw [harvey_total_identity hn_odd]
  unfold rPow rPowPred
  by_cases hprime : n.Prime
  · simp only [hprime, ↓reduceIte]
    have hset : (Finset.Icc 1 n ×ˢ (Finset.Icc 3 n ×ˢ Finset.Icc 1 n)).filter
        (fun t => Odd t.1 ∧ t.2.1.Prime ∧ True ∧ t.1 ^ 2 * t.2.1 ^ t.2.2 = n) =
        {(1, n, 1)} := by
      ext ⟨m, p, e⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨⟨⟨hm1, _⟩, ⟨hp3, _⟩, ⟨he1, _⟩⟩, hm_odd, hp, heq⟩
        have hm_eq1 : m = 1 := by
          by_contra hne
          have hm3 : 3 ≤ m := by rcases hm_odd with ⟨k, rfl⟩; omega
          exact hsqfree m hm_odd hm3 ⟨p ^ e, heq.symm⟩
        subst hm_eq1
        simp only [one_pow, one_mul] at heq
        have he_eq1 : e = 1 := by
          by_contra hne
          exact hnot_ppow p e hp (by omega) heq
        subst he_eq1
        simp only [pow_one] at heq
        exact ⟨rfl, heq, rfl⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hn_ge3, le_refl p⟩, ⟨by omega, by omega⟩⟩,
          ⟨0, rfl⟩, hprime, by ring⟩
    rw [hset, Finset.card_singleton]
  · simp only [hprime, ↓reduceIte]
    have hempty : (Finset.Icc 1 n ×ˢ (Finset.Icc 3 n ×ˢ Finset.Icc 1 n)).filter
        (fun t => Odd t.1 ∧ t.2.1.Prime ∧ True ∧ t.1 ^ 2 * t.2.1 ^ t.2.2 = n) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨m, p, e⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, true_and] at ht
      rcases ht with ⟨⟨⟨hm1, _⟩, ⟨hp3, _⟩, ⟨he1, _⟩⟩, hm_odd, hp, heq⟩
      have hm_eq1 : m = 1 := by
        by_contra hne
        have hm3 : 3 ≤ m := by rcases hm_odd with ⟨k, rfl⟩; omega
        exact hsqfree m hm_odd hm3 ⟨p ^ e, heq.symm⟩
      subst hm_eq1
      simp only [one_pow, one_mul] at heq
      have he_eq1 : e = 1 := by
        by_contra hne
        exact hnot_ppow p e hp (by omega) heq
      subst he_eq1
      simp only [pow_one] at heq
      exact hprime (heq ▸ hp)
    rw [hempty, Finset.card_empty]

/-! ### 9. Pointwise Multiplicity Bounds (Lemma 4 of `Paper/main.tex`) -/

lemma idealNormCountP_le_tau (P : ℕ → Prop) [DecidablePred P] {n : ℕ} (hn_pos : 0 < n) :
    idealNormCountP P n ≤ tau n := by
  have hn_ne0 : n ≠ 0 := Nat.ne_of_gt hn_pos
  have htau : tau n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    unfold tau
    rw [Nat.card_divisors hn_ne0]
  unfold idealNormCountP
  simp only [hn_ne0, ↓reduceIte]
  rw [htau]
  split_ifs
  · exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset P n.primeFactors)
      (fun _ _ _ => Nat.succ_le_succ (Nat.zero_le _))
  · exact Nat.zero_le _

/-- Pointwise multiplicity bound `rH1 n ≤ tau n` for every odd `n ≥ 1`. -/
theorem rH1_le_tau {n : ℕ} (hn_odd : Odd n) : rH1 n ≤ tau n := by
  have hn_pos : 0 < n := by rcases hn_odd with ⟨k, rfl⟩; omega
  have h := two_mul_rH1_add_sq hn_odd
  rw [canonSet_card_eq_idealNormCountP (Or.inl rfl) (fun p => p % 4 = 1)
    (fun p hp hp_odd => by simpa using (isSquare_neg_one_iff_mod4 hp hp_odd).symm) n hn_odd] at h
  have hle := idealNormCountP_le_tau (fun p => p % 4 = 1) hn_pos
  omega

/-- Pointwise multiplicity bound `rH2 n ≤ tau n` for every odd `n ≥ 1`. -/
theorem rH2_le_tau {n : ℕ} (hn_odd : Odd n) : rH2 n ≤ tau n := by
  have hn_pos : 0 < n := by rcases hn_odd with ⟨k, rfl⟩; omega
  have h := two_mul_rH2_add_sq hn_odd
  rw [canonSet_card_eq_idealNormCountP (Or.inr (Or.inl rfl)) (fun p => p % 8 = 1 ∨ p % 8 = 3)
    (fun p hp hp_odd => by simpa using (isSquare_neg_two_iff_mod8 hp hp_odd).symm) n hn_odd] at h
  have hle := idealNormCountP_le_tau (fun p => p % 8 = 1 ∨ p % 8 = 3) hn_pos
  omega

/-- Pointwise multiplicity bound `rH3 n ≤ tau n` for every odd `n ≥ 1`. -/
theorem rH3_le_tau {n : ℕ} (hn_odd : Odd n) : rH3 n ≤ tau n := by
  have hn_pos : 0 < n := by rcases hn_odd with ⟨k, rfl⟩; omega
  have h := two_mul_rH3_add_sq hn_odd
  rw [canonSet_card_eq_idealNormCountP (Or.inr (Or.inr rfl)) (fun p => p % 8 = 1 ∨ p % 8 = 7)
    (fun p hp hp_odd => by simpa using (isSquare_two_iff_mod8 hp hp_odd).symm) n hn_odd] at h
  have hle := idealNormCountP_le_tau (fun p => p % 8 = 1 ∨ p % 8 = 7) hn_pos
  omega

end HarveyTheorems

end PrimeMTM
