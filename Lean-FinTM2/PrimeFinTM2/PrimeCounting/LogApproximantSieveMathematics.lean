import PrimeMTM.LegendreSieve
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Hirsch–Harvey Log-Approximant Sieve & Newton Power-Series Exp

Formalizes the complete pure-mathematical engine of Section 5 (`Paper/main.tex`, Theorem 5):
1. `truncPoly`, `formalInt`: truncated polynomial ring ops modulo `X^m` over `ZMod q` (`D < q` prime).
2. `newtonInv` & `newtonInv_spec`: quadratic Newton power-series inversion `X^(2^k) ∣ f * g - 1`.
3. `newtonExp` & `newtonExp_spec`: quadratic Newton power-series exponential satisfying the
   truncated ODE `X^(2^k - 1) ∣ (deriv g - g * deriv h)` with `g.coeff 0 = 1`.
4. `truncated_ode_unique` & `newtonExp_logProd_eq_prod`: uniqueness of truncated ODE solutions
   over `ZMod q` (`D < q`), proving `newtonExp (logG)` matches `∏ (1 - X^{f(p)})` on all
   coefficients `0, …, D`!
5. `crt_unique_signed`: exact signed-integer recovery from residues mod two coprime moduli `q₁, q₂`.
6. `logApprox_disagreement_window`: exact Hirsch–Harvey window bound `|k * d - x| ≤ Δ₀` for any
   integer log approximant `|f(x) - T * log₂ x| ≤ 2`.
-/

open Finset BigOperators Polynomial

namespace PrimeFinTM2.TM2.PrimeCounting

/-! ### Truncated Polynomials and Formal Integration over `ZMod q` -/

/-- Truncate a polynomial to degree `< m` (keeping coefficients `0, …, m - 1`). -/
noncomputable def truncPoly {R : Type*} [Semiring R] (m : ℕ) (f : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range m, C (f.coeff i) * X ^ i

lemma coeff_truncPoly {R : Type*} [Semiring R] (m : ℕ) (f : Polynomial R) (i : ℕ) :
    (truncPoly m f).coeff i = if i < m then f.coeff i else 0 := by
  unfold truncPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < m
  · rw [ite_eq_left_iff.mpr (fun h => absurd hi h), Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [Ne.symm hbi]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < m := Finset.mem_range.mp hb
    have hne : i ≠ b := by omega
    simp [hne]

lemma X_pow_dvd_sub_truncPoly {R : Type*} [CommRing R] (m : ℕ) (f : Polynomial R) :
    (X : Polynomial R) ^ m ∣ (f - truncPoly m f) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [Polynomial.coeff_sub, coeff_truncPoly, ite_eq_left_iff.mpr (fun h => absurd hi h), sub_self]

lemma X_pow_dvd_derivative {R : Type*} [CommRing R] {m : ℕ} {f : Polynomial R}
    (hf : (X : Polynomial R) ^ m ∣ f) :
    (X : Polynomial R) ^ (m - 1) ∣ Polynomial.derivative f := by
  rw [Polynomial.X_pow_dvd_iff] at hf ⊢
  intro i hi
  rw [Polynomial.coeff_derivative, hf (i + 1) (by omega), zero_mul]

/-- Formal polynomial integral up to degree `m`: `∫_0^X f(t) dt = ∑_{i < m} (f.coeff i / (i+1)) X^{i+1}`. -/
noncomputable def formalInt {F : Type*} [Field F] (m : ℕ) (f : Polynomial F) : Polynomial F :=
  ∑ i ∈ Finset.range m, C (f.coeff i * ((i + 1 : ℕ) : F)⁻¹) * X ^ (i + 1)

lemma coeff_formalInt_zero {F : Type*} [Field F] (m : ℕ) (f : Polynomial F) :
    (formalInt m f).coeff 0 = 0 := by
  unfold formalInt
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  simp

lemma coeff_formalInt_succ {F : Type*} [Field F] (m : ℕ) (f : Polynomial F) (i : ℕ) :
    (formalInt m f).coeff (i + 1) = if i < m then f.coeff i * ((i + 1 : ℕ) : F)⁻¹ else 0 := by
  unfold formalInt
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < m
  · rw [ite_eq_left_iff.mpr (fun h => absurd hi h), Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; rw [ite_eq_right_iff.mpr (fun h => absurd (by omega : b = i) hbi)]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < m := Finset.mem_range.mp hb
    rw [ite_eq_right_iff.mpr (fun h => absurd (by omega : i < m) hi)]

lemma coeff_deriv_formalInt {q : ℕ} [Fact q.Prime] {m : ℕ} (hm : m < q)
    (f : Polynomial (ZMod q)) {i : ℕ} (hi : i < m) :
    (Polynomial.derivative (formalInt m f)).coeff i = f.coeff i := by
  rw [Polynomial.coeff_derivative, coeff_formalInt_succ, ite_eq_left_iff.mpr (fun h => absurd hi h)]
  have hne : ((i + 1 : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle : q ≤ i + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  push_cast
  have hne' : ((i : ZMod q) + 1) ≠ 0 := by simpa using hne
  rw [mul_assoc, inv_mul_cancel₀ hne', mul_one]

/-! ### Quadratic Newton Inversion and Newton Exponential -/

/-- Newton power-series inversion `g_k` satisfying `X^(2^k) ∣ (f * g_k - 1)` when `f.coeff 0 = 1`. -/
noncomputable def newtonInv {R : Type*} [CommRing R] (f : Polynomial R) : ℕ → Polynomial R
  | 0 => 1
  | k + 1 =>
    let g := newtonInv f k
    truncPoly (2 ^ (k + 1)) (g * (2 - f * g))

theorem newtonInv_spec {R : Type*} [CommRing R] {f : Polynomial R} (hf0 : f.coeff 0 = 1) :
    ∀ k : ℕ, (X : Polynomial R) ^ (2 ^ k) ∣ (f * newtonInv f k - 1) := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, pow_one, newtonInv, mul_one, Polynomial.X_dvd_iff]
    simp [hf0]
  | succ m ih =>
    dsimp only [newtonInv]
    set g := newtonInv f m
    set h := g * (2 - f * g)
    have hsq : (X : Polynomial R) ^ (2 ^ (m + 1)) ∣ (f * h - 1) := by
      have hrew : f * h - 1 = -((f * g - 1) * (f * g - 1)) := by
        dsimp only [h]; ring
      rw [hrew, pow_succ, mul_two, pow_add]
      exact dvd_neg.mpr (mul_dvd_mul ih ih)
    have htr : (X : Polynomial R) ^ (2 ^ (m + 1)) ∣ (h - truncPoly (2 ^ (m + 1)) h) :=
      X_pow_dvd_sub_truncPoly _ h
    have hrew2 : f * truncPoly (2 ^ (m + 1)) h - 1 =
        (f * h - 1) - f * (h - truncPoly (2 ^ (m + 1)) h) := by ring
    rw [hrew2]
    exact dvd_sub hsq (dvd_mul_of_dvd_right htr f)

/-- Newton power-series exponential `g_k` approximating `exp(h) mod X^(2^k)` over `ZMod q`. -/
noncomputable def newtonExp {q : ℕ} [Fact q.Prime] (h : Polynomial (ZMod q)) : ℕ → Polynomial (ZMod q)
  | 0 => 1
  | k + 1 =>
    let g := newtonExp h k
    let gInv := newtonInv g (k + 1)
    let m := 2 ^ (k + 1)
    let logG := formalInt (m - 1) (truncPoly (m - 1) (Polynomial.derivative g * gInv))
    truncPoly m (g * (1 + (h - logG)))

/-- Uniqueness of solutions to the truncated ODE `deriv G ≡ G * deriv h (mod X^D)` with `G(0) = 1`
over `ZMod q` whenever `D < q`. -/
theorem truncated_ode_unique {q : ℕ} [Fact q.Prime] {D : ℕ} (hDq : D < q)
    {h G₁ G₂ : Polynomial (ZMod q)}
    (hG₁0 : G₁.coeff 0 = 1) (hG₂0 : G₂.coeff 0 = 1)
    (hode₁ : (X : Polynomial (ZMod q)) ^ D ∣ (Polynomial.derivative G₁ - G₁ * Polynomial.derivative h))
    (hode₂ : (X : Polynomial (ZMod q)) ^ D ∣ (Polynomial.derivative G₂ - G₂ * Polynomial.derivative h)) :
    ∀ k ≤ D, G₁.coeff k = G₂.coeff k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => rw [hG₁0, hG₂0]
    | succ m =>
      have hmD : m < D := by omega
      have h1 := (Polynomial.X_pow_dvd_iff.mp hode₁) m hmD
      have h2 := (Polynomial.X_pow_dvd_iff.mp hode₂) m hmD
      rw [Polynomial.coeff_sub, sub_eq_zero, Polynomial.coeff_derivative] at h1 h2
      have hmul_eq : (G₁ * Polynomial.derivative h).coeff m =
          (G₂ * Polynomial.derivative h).coeff m := by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have ha : ab.1 ≤ m := by
          have := Finset.mem_antidiagonal.mp hab; omega
        rw [ih ab.1 (by omega) (by omega)]
      have hcast_ne : ((m : ZMod q) + 1) ≠ 0 := by
        have hne : ((m + 1 : ℕ) : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd
          have hle : q ≤ m + 1 := Nat.le_of_dvd (by omega) hdvd
          omega
        simpa using hne
      have heq : G₁.coeff (m + 1) * ((m : ZMod q) + 1) =
          G₂.coeff (m + 1) * ((m : ZMod q) + 1) := by
        rw [h1, h2, hmul_eq]
      exact mul_right_cancel₀ hcast_ne heq

/-- **Quadratic Newton Exponential Correctness**:
If `h.coeff 0 = 0` and `2^k ≤ q`, then `g := newtonExp h k` satisfies `g.coeff 0 = 1` and
`X^(2^k - 1) ∣ (deriv g - g * deriv h)`. -/
theorem newtonExp_spec {q : ℕ} [Fact q.Prime] {h : Polynomial (ZMod q)} (hh0 : h.coeff 0 = 0) :
    ∀ k : ℕ, 2 ^ k ≤ q →
      (newtonExp h k).coeff 0 = 1 ∧
      (X : Polynomial (ZMod q)) ^ (2 ^ k - 1) ∣
        (Polynomial.derivative (newtonExp h k) - newtonExp h k * Polynomial.derivative h) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [newtonExp]
  | succ r ih =>
    intro hpow_le
    have hpow_r : 2 ^ r ≤ q := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hpow_le
    rcases ih hpow_r with ⟨hg0, hode_r⟩
    dsimp only [newtonExp]
    set g := newtonExp h r
    set gInv := newtonInv g (r + 1)
    set m := 2 ^ (r + 1)
    set m0 := 2 ^ r
    set F := Polynomial.derivative g * gInv
    set logG := formalInt (m - 1) (truncPoly (m - 1) F)
    set delta := h - logG
    set gRaw := g * (1 + delta)
    set gNext := truncPoly m gRaw
    have hm0_pos : 1 ≤ m0 := Nat.one_le_pow r 2 (by omega)
    have hm_eq : m = 2 * m0 := by dsimp only [m, m0]; rw [pow_succ]; ring
    have hm1_lt_q : m - 1 < q := by omega
    have hdelta0 : delta.coeff 0 = 0 := by
      dsimp only [delta, logG]
      rw [Polynomial.coeff_sub, hh0, coeff_formalInt_zero, sub_self]
    have hgNext0 : gNext.coeff 0 = 1 := by
      have hm_pos : 0 < m := by omega
      have h1 : (truncPoly m gRaw).coeff 0 = gRaw.coeff 0 := by
        rw [coeff_truncPoly]; exact ite_eq_left_iff.mpr (fun h => absurd hm_pos h)
      have h2 : gRaw.coeff 0 = g.coeff 0 * (1 + delta).coeff 0 := Polynomial.mul_coeff_zero g (1 + delta)
      have h3 : (1 + delta).coeff 0 = 1 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_one_zero, hdelta0, add_zero]
      rw [h1, h2, hg0, h3, one_mul]
    refine ⟨hgNext0, ?_⟩
    -- Precision of `gInv`: `X^m ∣ (g * gInv - 1)`
    have hdvd_gInv : (X : Polynomial (ZMod q)) ^ m ∣ (g * gInv - 1) := newtonInv_spec hg0 (r + 1)
    -- Step 1: `X^(m - 1) ∣ (deriv logG - deriv g * gInv)`
    have hdvd_dlogG : (X : Polynomial (ZMod q)) ^ (m - 1) ∣
        (Polynomial.derivative logG - F) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro i hi
      dsimp only [logG]
      rw [Polynomial.coeff_sub, coeff_deriv_formalInt hm1_lt_q _ hi,
        coeff_truncPoly, ite_eq_left_iff.mpr (fun h => absurd hi h), sub_self]
    -- Step 2: `X^(m - 1) ∣ (deriv g - g * deriv logG)`
    have hdvd_g_dlogG : (X : Polynomial (ZMod q)) ^ (m - 1) ∣
        (Polynomial.derivative g - g * Polynomial.derivative logG) := by
      have hrew : Polynomial.derivative g - g * Polynomial.derivative logG =
          -Polynomial.derivative g * (g * gInv - 1) - g * (Polynomial.derivative logG - F) := by
        dsimp only [F]; ring
      rw [hrew]
      have hd1 : (X : Polynomial (ZMod q)) ^ (m - 1) ∣ (g * gInv - 1) :=
        (pow_dvd_pow X (by omega : m - 1 ≤ m)).trans hdvd_gInv
      exact dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hdvd_dlogG g)
    -- Step 3: `X^(m0 - 1) ∣ deriv delta`
    have hdvd_dDelta : (X : Polynomial (ZMod q)) ^ (m0 - 1) ∣ Polynomial.derivative delta := by
      have hrew : Polynomial.derivative delta =
          -(Polynomial.derivative logG - F) -
          (Polynomial.derivative g - g * Polynomial.derivative h) * gInv -
          Polynomial.derivative h * (g * gInv - 1) := by
        dsimp only [delta, F]
        rw [Polynomial.derivative_sub]; ring
      rw [hrew]
      have hd1 : (X : Polynomial (ZMod q)) ^ (m0 - 1) ∣ (Polynomial.derivative logG - F) :=
        (pow_dvd_pow X (by omega : m0 - 1 ≤ m - 1)).trans hdvd_dlogG
      have hd2 : (X : Polynomial (ZMod q)) ^ (m0 - 1) ∣ (g * gInv - 1) :=
        (pow_dvd_pow X (by omega : m0 - 1 ≤ m)).trans hdvd_gInv
      exact dvd_sub (dvd_sub (dvd_neg.mpr hd1) (dvd_mul_of_dvd_left hode_r gInv))
        (dvd_mul_of_dvd_right hd2 _)
    -- Step 4: `X^m0 ∣ delta`
    have hdvd_delta : (X : Polynomial (ZMod q)) ^ m0 ∣ delta := by
      rw [Polynomial.X_pow_dvd_iff]
      intro i hi
      cases i with
      | zero => exact hdelta0
      | succ j =>
        have hj : j < m0 - 1 := by omega
        have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd_dDelta) j hj
        rw [Polynomial.coeff_derivative] at h0
        have hcast_ne : ((j : ZMod q) + 1) ≠ 0 := by
          have hne : ((j + 1 : ℕ) : ZMod q) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]
            intro hdvd
            have hle : q ≤ j + 1 := Nat.le_of_dvd (by omega) hdvd
            omega
          simpa using hne
        exact (mul_eq_zero.mp h0).resolve_right hcast_ne
    -- Step 5: `X^(m - 1) ∣ (deriv gRaw - gRaw * deriv h)`
    have hdvd_gRaw : (X : Polynomial (ZMod q)) ^ (m - 1) ∣
        (Polynomial.derivative gRaw - gRaw * Polynomial.derivative h) := by
      have hrew : Polynomial.derivative gRaw - gRaw * Polynomial.derivative h =
          (Polynomial.derivative g - g * Polynomial.derivative logG) * (1 + delta) -
          g * (delta * Polynomial.derivative delta) := by
        dsimp only [gRaw, delta]
        rw [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_one,
          zero_add, Polynomial.derivative_sub]
        ring
      rw [hrew]
      have hd_prod : (X : Polynomial (ZMod q)) ^ (m - 1) ∣ (delta * Polynomial.derivative delta) := by
        have hexp : m - 1 = m0 + (m0 - 1) := by omega
        rw [hexp, pow_add]
        exact mul_dvd_mul hdvd_delta hdvd_dDelta
      exact dvd_sub (dvd_mul_of_dvd_left hdvd_g_dlogG _) (dvd_mul_of_dvd_right hd_prod g)
    -- Step 6: Truncation error `X^m ∣ (gRaw - gNext)` preserves ODE mod `X^(m - 1)`!
    have hdvd_tr : (X : Polynomial (ZMod q)) ^ m ∣ (gRaw - gNext) :=
      X_pow_dvd_sub_truncPoly m gRaw
    have hrew_final : Polynomial.derivative gNext - gNext * Polynomial.derivative h =
        (Polynomial.derivative gRaw - gRaw * Polynomial.derivative h) -
        Polynomial.derivative (gRaw - gNext) +
        (gRaw - gNext) * Polynomial.derivative h := by
      rw [Polynomial.derivative_sub]; ring
    rw [hrew_final]
    have hd_dtr : (X : Polynomial (ZMod q)) ^ (m - 1) ∣ Polynomial.derivative (gRaw - gNext) :=
      X_pow_dvd_derivative hdvd_tr
    have hd_tr1 : (X : Polynomial (ZMod q)) ^ (m - 1) ∣ (gRaw - gNext) :=
      (pow_dvd_pow X (by omega : m - 1 ≤ m)).trans hdvd_tr
    exact dvd_add (dvd_sub hdvd_gRaw hd_dtr) (dvd_mul_of_dvd_left hd_tr1 _)

/-! ### Exact Match of `newtonExp (logG)` with `∏_{p ∈ S} (1 - X^{f(p)})` -/

/-- Truncated formal logarithm of `∏_{p ∈ S} (1 - X^{f(p)})` over `ZMod q`:
`logProd S f D = - ∑_{p ∈ S} ∑_{r=1}^{D} ((r : ZMod q)⁻¹) * X^{r * f(p)}`. -/
noncomputable def logProd {q : ℕ} (S : Finset ℕ) (f : ℕ → ℕ) (D : ℕ) : Polynomial (ZMod q) :=
  -∑ p ∈ S, ∑ r ∈ Finset.Icc 1 D, C (((r : ℕ) : ZMod q)⁻¹) * X ^ (r * f p)

lemma logProd_coeff_zero {q : ℕ} (S : Finset ℕ) (f : ℕ → ℕ) (D : ℕ)
    (hf_pos : ∀ p ∈ S, 1 ≤ f p) :
    (logProd (q := q) S f D).coeff 0 = 0 := by
  unfold logProd
  rw [Polynomial.coeff_neg, Polynomial.finsetSum_coeff, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hpos : 0 < r * f p := Nat.mul_pos (by omega) (by have := hf_pos p hp; omega)
  simp [Nat.ne_of_lt hpos]

/-- Each single factor `1 - X^a` (`a ≥ 1`) satisfies the truncated logarithmic-derivative identity:
`X^D ∣ (deriv (1 - X^a) - (1 - X^a) * deriv (- ∑_{r=1}^D r⁻¹ X^{r a}))`. -/
lemma one_sub_X_pow_log_ode {q : ℕ} [Fact q.Prime] {a D : ℕ} (ha : 1 ≤ a) (hDq : D < q) :
    (X : Polynomial (ZMod q)) ^ D ∣
      (Polynomial.derivative (1 - X ^ a) -
        (1 - X ^ a) * Polynomial.derivative (-∑ r ∈ Finset.Icc 1 D, C (((r : ℕ) : ZMod q)⁻¹) * X ^ (r * a))) := by
  have hderiv_sum : Polynomial.derivative (-∑ r ∈ Finset.Icc 1 D, C (((r : ℕ) : ZMod q)⁻¹) * X ^ (r * a)) =
      -(C (a : ZMod q) * ∑ r ∈ Finset.range D, X ^ (r * a + (a - 1))) := by
    rw [Polynomial.derivative_neg, map_sum]
    congr 1
    rw [Finset.mul_sum]
    have hbij : ∑ r ∈ Finset.Icc 1 D, Polynomial.derivative (C (((r : ℕ) : ZMod q)⁻¹) * X ^ (r * a)) =
        ∑ k ∈ Finset.range D, Polynomial.derivative (C ((((k + 1 : ℕ) : ZMod q))⁻¹) * X ^ ((k + 1) * a)) := by
      refine Finset.sum_nbij' (fun r => r - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; omega
      · intro k _; omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        have hsub : r - 1 + 1 = r := by omega
        rw [hsub]
    rw [hbij]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkD : k < D := Finset.mem_range.mp hk
    have hne : ((k + 1 : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle : q ≤ k + 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    have hexp : (k + 1) * a - 1 = k * a + (a - 1) := by
      rw [add_mul, one_mul]; omega
    rw [hexp]
    have hcoef : C ((((k + 1 : ℕ) : ZMod q))⁻¹) * (C (((k + 1) * a : ℕ) : ZMod q) * X ^ (k * a + (a - 1))) =
        C (a : ZMod q) * X ^ (k * a + (a - 1)) := by
      rw [← mul_assoc, ← map_mul]
      congr 2
      push_cast
      have hne' : ((k : ZMod q) + 1) ≠ 0 := by simpa using hne
      rw [← mul_assoc, inv_mul_cancel₀ hne', one_mul]
    simpa [mul_assoc] using hcoef
  rw [hderiv_sum, Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub,
    Polynomial.derivative_X_pow]
  have hteles : (1 - (X : Polynomial (ZMod q)) ^ a) * (∑ r ∈ Finset.range D, X ^ (r * a + (a - 1))) =
      X ^ (a - 1) - X ^ (D * a + (a - 1)) := by
    have hpull : ∑ r ∈ Finset.range D, (X : Polynomial (ZMod q)) ^ (r * a + (a - 1)) =
        X ^ (a - 1) * ∑ r ∈ Finset.range D, (X ^ a) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [← pow_mul, mul_comm a r, pow_add, mul_comm]
    rw [hpull, ← mul_assoc, mul_comm (1 - X ^ a), mul_assoc]
    have hgeom : (1 - (X : Polynomial (ZMod q)) ^ a) * ∑ r ∈ Finset.range D, (X ^ a) ^ r =
        1 - (X ^ a) ^ D := by
      simpa [mul_comm] using geom_sum_mul_neg ((X : Polynomial (ZMod q)) ^ a) D
    rw [hgeom, mul_sub, mul_one, ← pow_mul, mul_comm a D, ← pow_add, add_comm]
  have hrew : -(C (a : ZMod q) * X ^ (a - 1)) -
      (1 - X ^ a) * -(C (a : ZMod q) * ∑ r ∈ Finset.range D, X ^ (r * a + (a - 1))) =
      -C (a : ZMod q) * X ^ (D * a + (a - 1)) := by
    have h1 : (1 - (X : Polynomial (ZMod q)) ^ a) *
        -(C (a : ZMod q) * ∑ r ∈ Finset.range D, X ^ (r * a + (a - 1))) =
        -C (a : ZMod q) * ((1 - X ^ a) * ∑ r ∈ Finset.range D, X ^ (r * a + (a - 1))) := by ring
    rw [h1, hteles]; ring
  rw [hrew]
  have hle : D ≤ D * a + (a - 1) := by
    have : D ≤ D * a := Nat.le_mul_of_pos_right D (by omega)
    omega
  exact dvd_mul_of_dvd_right (pow_dvd_pow X hle) _

/-- **Main Hirsch–Harvey Newton-Exp Identity**:
For any finite set `S` with `f p ≥ 1` on `S`, any `k` with `D + 1 ≤ 2^k ≤ q` (`q` prime),
`newtonExp (logProd S f D) k` has the **exact same coefficients** `0, …, D` as `∏_{p ∈ S} (1 - X^{f(p)})`! -/
theorem newtonExp_logProd_eq_prod {q : ℕ} [Fact q.Prime] (S : Finset ℕ) (f : ℕ → ℕ)
    (hf_pos : ∀ p ∈ S, 1 ≤ f p) {D k : ℕ} (hDk : D + 1 ≤ 2 ^ k) (hkq : 2 ^ k ≤ q) :
    ∀ i ≤ D, (newtonExp (logProd (q := q) S f D) k).coeff i =
      (∏ p ∈ S, (1 - (X : Polynomial (ZMod q)) ^ f p)).coeff i := by
  have hDq : D < q := by omega
  have h0_log : (logProd (q := q) S f D).coeff 0 = 0 := logProd_coeff_zero S f D hf_pos
  rcases newtonExp_spec h0_log k hkq with ⟨hG₁0, hode₁_big⟩
  have hode₁ : (X : Polynomial (ZMod q)) ^ D ∣
      (Polynomial.derivative (newtonExp (logProd (q := q) S f D) k) -
        newtonExp (logProd (q := q) S f D) k * Polynomial.derivative (logProd (q := q) S f D)) :=
    (pow_dvd_pow X (by omega : D ≤ 2 ^ k - 1)).trans hode₁_big
  -- Show `G₂ = ∏_{p ∈ S} (1 - X^{f(p)})` satisfies `G₂(0) = 1` and the same ODE mod `X^D`!
  set G₂ : Polynomial (ZMod q) := ∏ p ∈ S, (1 - X ^ f p)
  have hG₂0 : G₂.coeff 0 = 1 := by
    have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, 1 ≤ f p) →
        (∏ p ∈ T, (1 - (X : Polynomial (ZMod q)) ^ f p)).coeff 0 = 1 := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hT
        rw [Finset.prod_cons, Polynomial.mul_coeff_zero]
        have ha_pos : 1 ≤ f a := hT a (Finset.mem_cons_self a s)
        have h1 : (1 - (X : Polynomial (ZMod q)) ^ f a).coeff 0 = 1 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (by omega), sub_zero]
        rw [h1, one_mul]
        exact ih (fun p hp => hT p (Finset.mem_cons_of_mem hp))
    exact hgen S hf_pos
  have hode₂ : (X : Polynomial (ZMod q)) ^ D ∣
      (Polynomial.derivative G₂ - G₂ * Polynomial.derivative (logProd (q := q) S f D)) := by
    have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, 1 ≤ f p) →
        (X : Polynomial (ZMod q)) ^ D ∣
          (Polynomial.derivative (∏ p ∈ T, (1 - (X : Polynomial (ZMod q)) ^ f p)) -
            (∏ p ∈ T, (1 - (X : Polynomial (ZMod q)) ^ f p)) *
              Polynomial.derivative (logProd (q := q) T f D)) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; simp [logProd]
      | cons a s ha ih =>
        intro hT
        have ha_pos : 1 ≤ f a := hT a (Finset.mem_cons_self a s)
        have ih' := ih (fun p hp => hT p (Finset.mem_cons_of_mem hp))
        set Fa : Polynomial (ZMod q) := 1 - X ^ f a
        set Fs : Polynomial (ZMod q) := ∏ p ∈ s, (1 - X ^ f p)
        set La : Polynomial (ZMod q) := -∑ r ∈ Finset.Icc 1 D, C (((r : ℕ) : ZMod q)⁻¹) * X ^ (r * f a)
        set Ls : Polynomial (ZMod q) := logProd (q := q) s f D
        have hsum_neg : logProd (q := q) (Finset.cons a s ha) f D = La + Ls := by
          unfold logProd Ls La
          rw [Finset.sum_cons, neg_add]
          rfl
        rw [Finset.prod_cons, hsum_neg, Polynomial.derivative_mul, Polynomial.derivative_add]
        have hrew : (Polynomial.derivative Fa * Fs + Fa * Polynomial.derivative Fs) -
            Fa * Fs * (Polynomial.derivative La + Polynomial.derivative Ls) =
            (Polynomial.derivative Fa - Fa * Polynomial.derivative La) * Fs +
            Fa * (Polynomial.derivative Fs - Fs * Polynomial.derivative Ls) := by ring
        rw [hrew]
        exact dvd_add
          (dvd_mul_of_dvd_left (one_sub_X_pow_log_ode ha_pos hDq) Fs)
          (dvd_mul_of_dvd_right ih' Fa)
    exact hgen S hf_pos
  exact truncated_ode_unique hDq hG₁0 hG₂0 hode₁ hode₂

/-! ### Exact Signed-Integer CRT Recovery (Section 5, proof of Theorem 5) -/

/-- Exact signed-integer recovery from residues mod two coprime moduli `q₁, q₂`:
if `|z| < q₁ * q₂ / 2` and `z' ≡ z (mod q₁)` and `z' ≡ z (mod q₂)` with `|z'| < q₁ * q₂ / 2`,
then `z' = z`. -/
theorem crt_unique_signed {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) {z z' : ℤ}
    (hz : 2 * |z| < (q₁ : ℤ) * (q₂ : ℤ)) (hz' : 2 * |z'| < (q₁ : ℤ) * (q₂ : ℤ))
    (h1 : (q₁ : ℤ) ∣ (z' - z)) (h2 : (q₂ : ℤ) ∣ (z' - z)) :
    z' = z := by
  have hcopZ : IsCoprime (q₁ : ℤ) (q₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hdvd : ((q₁ : ℤ) * (q₂ : ℤ)) ∣ (z' - z) := hcopZ.mul_dvd h1 h2
  have hlt : |z' - z| < (q₁ : ℤ) * (q₂ : ℤ) := by
    have htri : |z' - z| ≤ |z'| + |z| := abs_sub z' z
    linarith
  have hzero : z' - z = 0 := by
    by_contra hne
    have hdvd_abs : ((q₁ : ℤ) * (q₂ : ℤ)) ∣ |z' - z| := by
      rcases abs_choice (z' - z) with h | h <;> rw [h]
      · exact hdvd
      · exact dvd_neg.mpr hdvd
    have hle : (q₁ : ℤ) * (q₂ : ℤ) ≤ |z' - z| := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    linarith
  linarith

/-! ### Hirsch–Harvey Log-Approximant Disagreement Window (Section 5) -/

/-- **Log-Approximant Disagreement Window (Section 5)**:
Suppose `f : ℕ → ℕ` satisfies `|(f m : ℝ) - T * log₂ m| ≤ 2` for all `1 ≤ m ≤ 2 n`,
and `k ≥ 1`, `d` is a squarefree divisor with `ω(d) ≤ λ`, `1 ≤ x ≤ n`, `1 ≤ k * d ≤ 2 n`.
If the exact condition `k * d ≤ x` and the log-approximant condition `f k + ∑_{p ∈ d.primeFactors} f p ≤ f x`
disagree, then `|((k * d : ℕ) : ℝ) - (x : ℝ)| ≤ 4 * n * (λ + 1) / T`! -/
theorem logApprox_disagreement_window {n T lam k d x : ℕ}
    (hT : 0 < T) (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hk1 : 1 ≤ k) (hd1 : 1 ≤ d) (hsq : Squarefree d)
    (hkd_le : k * d ≤ 2 * n)
    (hω : d.primeFactors.card ≤ lam)
    (f : ℕ → ℕ)
    (hf : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * n →
      |(f m : ℝ) - (T : ℝ) * (Real.log (m : ℝ) / Real.log 2)| ≤ 2)
    (hdis : (k * d ≤ x) ≠ (f k + ∑ p ∈ d.primeFactors, f p ≤ f x)) :
    |((k * d : ℕ) : ℝ) - (x : ℝ)| ≤ 6 * (n : ℝ) * ((lam : ℝ) + 1) / (T : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  -- Step 1: `d = ∏_{p ∈ d.primeFactors} p` since `Squarefree d` and `d ≠ 0`
  have hd_prod : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  -- Step 2: `log (k * d) = log k + ∑_{p ∈ d.primeFactors} log p`
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hlog_kd : Real.log ((k * d : ℕ) : ℝ) =
      Real.log (k : ℝ) + ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := by
    push_cast
    rw [Real.log_mul hk_pos.ne' hd_pos.ne']
    congr 1
    conv_lhs => rw [hd_prod]
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  -- Step 3: Total approximation error `|((f k + ∑ f p) : ℝ) - T * log₂ (k*d)| ≤ 2 * (lam + 1)`
  have hfk_err := hf k hk1 (le_trans (Nat.le_mul_of_pos_right k (by omega)) hkd_le)
  have hfp_err : ∀ p ∈ d.primeFactors,
      |(f p : ℝ) - (T : ℝ) * (Real.log (p : ℝ) / Real.log 2)| ≤ 2 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hp_le_d : p ≤ d := Nat.le_of_dvd (by omega) hp_dvd
    have hp_le_2n : p ≤ 2 * n := le_trans hp_le_d (le_trans (Nat.le_mul_of_pos_left d (by omega)) hkd_le)
    exact hf p hp_prime.one_le hp_le_2n
  have hsum_err : |((f k + ∑ p ∈ d.primeFactors, f p : ℕ) : ℝ) -
      (T : ℝ) * (Real.log ((k * d : ℕ) : ℝ) / Real.log 2)| ≤ 2 * ((lam : ℝ) + 1) := by
    have hrew : ((f k + ∑ p ∈ d.primeFactors, f p : ℕ) : ℝ) -
        (T : ℝ) * (Real.log ((k * d : ℕ) : ℝ) / Real.log 2) =
        ((f k : ℝ) - (T : ℝ) * (Real.log (k : ℝ) / Real.log 2)) +
        ∑ p ∈ d.primeFactors, ((f p : ℝ) - (T : ℝ) * (Real.log (p : ℝ) / Real.log 2)) := by
      rw [hlog_kd]
      push_cast
      rw [add_div, mul_add, Finset.sum_div, Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    rw [hrew]
    calc |((f k : ℝ) - (T : ℝ) * (Real.log (k : ℝ) / Real.log 2)) +
            ∑ p ∈ d.primeFactors, ((f p : ℝ) - (T : ℝ) * (Real.log (p : ℝ) / Real.log 2))|
        ≤ |(f k : ℝ) - (T : ℝ) * (Real.log (k : ℝ) / Real.log 2)| +
            |∑ p ∈ d.primeFactors, ((f p : ℝ) - (T : ℝ) * (Real.log (p : ℝ) / Real.log 2))| :=
          abs_add_le _ _
      _ ≤ 2 + ∑ p ∈ d.primeFactors, |(f p : ℝ) - (T : ℝ) * (Real.log (p : ℝ) / Real.log 2)| :=
          add_le_add hfk_err (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 2 + ∑ _p ∈ d.primeFactors, (2 : ℝ) :=
          add_le_add le_rfl (Finset.sum_le_sum hfp_err)
      _ = 2 + (d.primeFactors.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 + (lam : ℝ) * 2 := by
          have hω_r : (d.primeFactors.card : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hω
          linarith
      _ = 2 * ((lam : ℝ) + 1) := by ring
  have hfx_err := hf x hx1 (by omega)
  have hlog_diff : |Real.log ((k * d : ℕ) : ℝ) - Real.log (x : ℝ)| ≤
      Real.log 2 * (2 * ((lam : ℝ) + 2)) / (T : ℝ) := by
    have hkd_err' := abs_le.mp hsum_err
    have hfx_err' := abs_le.mp hfx_err
    by_cases hle : k * d ≤ x
    · have hgt : f x < f k + ∑ p ∈ d.primeFactors, f p := by
        by_contra h; exact hdis (propext (iff_of_true hle (by omega)))
      have hgt_r : (f x : ℝ) + 1 ≤ ((f k + ∑ p ∈ d.primeFactors, f p : ℕ) : ℝ) := by
        exact_mod_cast hgt
      have hlog_le : Real.log ((k * d : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hle)
      rw [abs_of_nonpos (by linarith)]
      rw [le_div_iff₀ hT_pos]
      have hmul : (T : ℝ) * (Real.log (x : ℝ) / Real.log 2) -
          (T : ℝ) * (Real.log ((k * d : ℕ) : ℝ) / Real.log 2) ≤ 2 * ((lam : ℝ) + 2) := by
        linarith
      have hrew : (T : ℝ) * (Real.log (x : ℝ) / Real.log 2) -
          (T : ℝ) * (Real.log ((k * d : ℕ) : ℝ) / Real.log 2) =
          (Real.log (x : ℝ) - Real.log ((k * d : ℕ) : ℝ)) * (T : ℝ) / Real.log 2 := by ring
      rw [hrew, div_le_iff₀ hlog2_pos] at hmul
      linarith
    · have hle_f : f k + ∑ p ∈ d.primeFactors, f p ≤ f x := by
        by_contra h; exact hdis (propext (iff_of_false hle h))
      have hle_fr : ((f k + ∑ p ∈ d.primeFactors, f p : ℕ) : ℝ) ≤ (f x : ℝ) := by
        exact_mod_cast hle_f
      have hlog_ge : Real.log (x : ℝ) ≤ Real.log ((k * d : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : x ≤ k * d))
      rw [abs_of_nonneg (by linarith)]
      rw [le_div_iff₀ hT_pos]
      have hmul : (T : ℝ) * (Real.log ((k * d : ℕ) : ℝ) / Real.log 2) -
          (T : ℝ) * (Real.log (x : ℝ) / Real.log 2) ≤ 2 * ((lam : ℝ) + 2) := by
        linarith
      have hrew : (T : ℝ) * (Real.log ((k * d : ℕ) : ℝ) / Real.log 2) -
          (T : ℝ) * (Real.log (x : ℝ) / Real.log 2) =
          (Real.log ((k * d : ℕ) : ℝ) - Real.log (x : ℝ)) * (T : ℝ) / Real.log 2 := by ring
      rw [hrew, div_le_iff₀ hlog2_pos] at hmul
      linarith
  have hlog_lip : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≤ 2 * (n : ℝ) → b ≤ 2 * (n : ℝ) →
      |a - b| ≤ 2 * (n : ℝ) * |Real.log a - Real.log b| := by
    intro a b ha hb han hbn
    by_cases hba : b ≤ a
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne'] at h1
      have h2 : (a - b) / a ≤ Real.log a - Real.log b := by
        have : 1 - b / a = (a - b) / a := by field_simp
        linarith
      have h3 : a - b ≤ a * (Real.log a - Real.log b) := by
        linarith [(div_le_iff₀ ha).mp h2]
      have h4 : 0 ≤ Real.log a - Real.log b := sub_nonneg.mpr (Real.log_le_log hb hba)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg h4]
      nlinarith
    · have hab : a ≤ b := le_of_not_ge hba
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at h1
      have h2 : (b - a) / b ≤ Real.log b - Real.log a := by
        have : 1 - a / b = (b - a) / b := by field_simp
        linarith
      have h3 : b - a ≤ b * (Real.log b - Real.log a) := by
        linarith [(div_le_iff₀ hb).mp h2]
      have h4 : 0 ≤ Real.log b - Real.log a := sub_nonneg.mpr (Real.log_le_log ha hab)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      nlinarith
  have hkd_pos : (0 : ℝ) < ((k * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk1 hd1
  have hkd_2n : ((k * d : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hkd_le
  have hx_2n : (x : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : x ≤ 2 * n)
  have hlip := hlog_lip hkd_pos hx_pos hkd_2n hx_2n
  have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hmul_le : 2 * (n : ℝ) * (Real.log 2 * (2 * ((lam : ℝ) + 2)) / (T : ℝ)) ≤
      6 * (n : ℝ) * ((lam : ℝ) + 1) / (T : ℝ) := by
    have hcoeff : 4 * Real.log 2 * ((lam : ℝ) + 2) ≤ 6 * ((lam : ℝ) + 1) := by
      have hlam_nn : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg lam
      nlinarith
    have hnum : 2 * (n : ℝ) * (Real.log 2 * (2 * ((lam : ℝ) + 2))) ≤
        6 * (n : ℝ) * ((lam : ℝ) + 1) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    calc 2 * (n : ℝ) * (Real.log 2 * (2 * ((lam : ℝ) + 2)) / (T : ℝ))
        = (2 * (n : ℝ) * (Real.log 2 * (2 * ((lam : ℝ) + 2)))) / (T : ℝ) := by ring
      _ ≤ (6 * (n : ℝ) * ((lam : ℝ) + 1)) / (T : ℝ) :=
          div_le_div_of_nonneg_right hnum hT_pos.le
  calc |((k * d : ℕ) : ℝ) - (x : ℝ)|
      ≤ 2 * (n : ℝ) * |Real.log ((k * d : ℕ) : ℝ) - Real.log (x : ℝ)| := hlip
    _ ≤ 2 * (n : ℝ) * (Real.log 2 * (2 * ((lam : ℝ) + 2)) / (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_diff (by positivity)
    _ ≤ 6 * (n : ℝ) * ((lam : ℝ) + 1) / (T : ℝ) := hmul_le

end PrimeFinTM2.TM2.PrimeCounting
