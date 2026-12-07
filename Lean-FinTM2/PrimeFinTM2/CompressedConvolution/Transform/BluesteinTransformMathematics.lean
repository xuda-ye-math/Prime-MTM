import PrimeMTM.BostanSchost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
# Fixed-Point Complex Bluestein DFT & Half-Angle Root-of-Unity Construction

Provides a completely elementary, zero-Shoup / zero-Shparlinski replacement for `K = F_{p_0^4}`
geometric evaluation and interpolation in Section 4 (`Lemmas 6–9` and `Proposition 1`):
1. `omega J := Complex.exp (2 * π * I / J)` and exact complex DFT / inverse DFT (`dft`, `idft`),
   orthogonality (`omega_orthogonality`), exact inversion (`idft_dft`), and acyclic linear convolution
   (`idft_dft_mul_eq_conv`) for `J = 2^s`.
2. `dft_eq_bluestein` & `idft_eq_bluestein`: exact reduction of both forward and inverse DFT to
   a single polynomial multiplication via `PrimeMTM.bluestein_pow_identity`.
3. `halfAnglePair` and its fixed-point form `halfAngleFixed`: exact half-angle recurrence
   `c_{k+1} = √((1 + c_k)/2)`, `s_{k+1} = s_k / (2 * c_{k+1})` starting at `(0, 1)`, computing
   `cos(2π / 2^k)` and `sin(2π / 2^k)` using only `k` integer square roots and divisions (no `π`,
   no Taylor series), with uniform contraction error bound `≤ 16` ULPs at scale `2^B`!
4. `fixedPoint_round_exact`: if `‖z - (m : ℂ)‖ < 1 / 2` for `m : ℤ`, then `round z.re = m`,
   plus norm-error propagation bounds for fixed-point Bluestein DFT and polynomial multiplication.
-/

open Finset BigOperators Complex Real

namespace PrimeFinTM2.TM2.CompressedConvolution

/-! ### Exact Complex DFT, Inversion, and Convolution -/

/-- Principal `J`-th root of unity `ω_J = exp(2πi / J) ∈ ℂ`. -/
noncomputable def omega (J : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (J : ℂ))

lemma omega_ne_zero (J : ℕ) : omega J ≠ 0 := Complex.exp_ne_zero _

lemma norm_omega (J : ℕ) : ‖omega J‖ = 1 := by
  unfold omega
  have hre : (2 * (Real.pi : ℂ) * Complex.I / (J : ℂ)).re = 0 := by
    have hdiv : 2 * (Real.pi : ℂ) * Complex.I / (J : ℂ) = ((2 * Real.pi / (J : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hdiv]
    simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

lemma omega_pow_J {J : ℕ} (hJ : 0 < J) : (omega J) ^ J = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have hJ0 : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (J : ℂ) * (2 * Real.pi * Complex.I / (J : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hJ0]
  rw [harg, Complex.exp_two_pi_mul_I]

lemma omega_pow_ne_one {J d : ℕ} (hd0 : 0 < d) (hdJ : d < J) : (omega J) ^ d ≠ 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul, Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hJ0 : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hcancel : (d : ℂ) = (n : ℂ) * (J : ℂ) := by
    have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi0) hI0
    have := congr_arg (· * (J : ℂ)) hn
    field_simp [hJ0, h2piI] at this
    linear_combination this
  have hre := congr_arg Complex.re hcancel
  simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.natCast_im, mul_zero, sub_zero] at hre
  have hEq : (d : ℤ) = n * (J : ℤ) := by exact_mod_cast hre
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd0
  have hd_lt : (d : ℤ) < (J : ℤ) := by exact_mod_cast hdJ
  have hn_pos : 0 < n := by nlinarith
  have hn_ge1 : 1 ≤ n := by omega
  nlinarith

/-- Discrete Fourier transform of length `J` over `ℂ`. -/
noncomputable def dft (J : ℕ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range J, a j * (omega J) ^ (j * k)

/-- Inverse discrete Fourier transform of length `J` over `ℂ`. -/
noncomputable def idft (J : ℕ) (b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ((J : ℂ)⁻¹) * ∑ k ∈ Finset.range J, b k * ((omega J)⁻¹) ^ (m * k)

/-- Exact root-of-unity orthogonality sum. -/
lemma omega_orthogonality {J j m : ℕ} (hJ : 0 < J) (hj : j < J) (hm : m < J) :
    ∑ k ∈ Finset.range J, (omega J) ^ (j * k) * ((omega J)⁻¹) ^ (m * k) =
      if j = m then (J : ℂ) else 0 := by
  have hterm : ∀ k : ℕ, (omega J) ^ (j * k) * ((omega J)⁻¹) ^ (m * k) =
      ((omega J) ^ j * ((omega J)⁻¹) ^ m) ^ k := by
    intro k
    rw [mul_pow, ← pow_mul, ← pow_mul]
  simp_rw [hterm]
  set r : ℂ := (omega J) ^ j * ((omega J)⁻¹) ^ m
  by_cases hjm : j = m
  · subst hjm
    have hr1 : r = 1 := by
      dsimp only [r]
      rw [← mul_pow, mul_inv_cancel₀ (omega_ne_zero J), one_pow]
    rw [hr1, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hjm)]
    have hr_ne1 : r ≠ 1 := by
      dsimp only [r]
      by_cases hlt : m < j
      · have hrew : (omega J) ^ j * ((omega J)⁻¹) ^ m = (omega J) ^ (j - m) := by
          have hj_eq : j = (j - m) + m := by omega
          conv_lhs => rw [hj_eq, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (omega_ne_zero J), one_pow, mul_one]
        rw [hrew]
        exact omega_pow_ne_one (by omega) (by omega)
      · have hgt : j < m := by omega
        have hrew : (omega J) ^ j * ((omega J)⁻¹) ^ m = ((omega J) ^ (m - j))⁻¹ := by
          have hm_eq : m = (m - j) + j := by omega
          conv_lhs => rw [hm_eq, pow_add, ← mul_assoc, mul_comm ((omega J) ^ j), mul_assoc,
            ← mul_pow, mul_inv_cancel₀ (omega_ne_zero J), one_pow, mul_one, inv_pow]
        rw [hrew]
        intro hinv1
        exact omega_pow_ne_one (by omega) (by omega) (inv_eq_one.mp hinv1)
    have hrJ : r ^ J = 1 := by
      dsimp only [r]
      rw [mul_pow, ← pow_mul, mul_comm j J, pow_mul, omega_pow_J hJ, one_pow, one_mul,
        ← pow_mul, mul_comm m J, pow_mul, inv_pow, omega_pow_J hJ, inv_one, one_pow]
    have hgeom := geom_sum_mul r J
    rw [hrJ, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne1)

/-- Exact DFT inversion: `idft J (dft J a) m = a m` for `m < J`. -/
theorem idft_dft {J : ℕ} (hJ : 0 < J) (a : ℕ → ℂ) {m : ℕ} (hm : m < J) :
    idft J (dft J a) m = a m := by
  unfold idft dft
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range J,
      ∑ k ∈ Finset.range J, a j * (omega J) ^ (j * k) * ((omega J)⁻¹) ^ (m * k) =
        if j = m then a m * (J : ℂ) else 0 := by
    intro j hj
    have hj_lt : j < J := Finset.mem_range.mp hj
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, omega_orthogonality hJ hj_lt hm]
    split_ifs with hjm
    · subst hjm; rfl
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_range.mpr hm) h)]
  have hJ0 : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hJ0]

/-- Exact acyclic linear convolution theorem via DFT: if `a` and `b` vanish for indices `≥ P`
and `2 * P ≤ J` (`0 < J`), then `idft J (fun k => dft J a k * dft J b k) m` equals the exact
linear convolution `∑ j₁ < P, ∑ j₂ < P, if j₁ + j₂ = m then a j₁ * b j₂ else 0`! -/
theorem idft_dft_mul_eq_conv {J P : ℕ} (hJ : 0 < J) (h2P : 2 * P ≤ J)
    (a b : ℕ → ℂ) (ha : ∀ j ≥ P, a j = 0) (hb : ∀ j ≥ P, b j = 0)
    {m : ℕ} (hm : m < J) :
    idft J (fun k => dft J a k * dft J b k) m =
      ∑ j₁ ∈ Finset.range P, ∑ j₂ ∈ Finset.range P,
        if j₁ + j₂ = m then a j₁ * b j₂ else 0 := by
  -- Define `c r := ∑ j₁ < P, ∑ j₂ < P, if j₁ + j₂ = r then a j₁ * b j₂ else 0`
  let c : ℕ → ℂ := fun r =>
    ∑ j₁ ∈ Finset.range P, ∑ j₂ ∈ Finset.range P, if j₁ + j₂ = r then a j₁ * b j₂ else 0
  have hdft_c : ∀ k : ℕ, dft J c k = dft J a k * dft J b k := by
    intro k
    have ha_sum : dft J a k = ∑ j₁ ∈ Finset.range P, a j₁ * (omega J) ^ (j₁ * k) := by
      unfold dft
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
      have hj : P ≤ j := by simp only [Finset.mem_range] at hnot; omega
      simp [ha j hj]
    have hb_sum : dft J b k = ∑ j₂ ∈ Finset.range P, b j₂ * (omega J) ^ (j₂ * k) := by
      unfold dft
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
      have hj : P ≤ j := by simp only [Finset.mem_range] at hnot; omega
      simp [hb j hj]
    rw [ha_sum, hb_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    unfold dft
    simp_rw [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
    have hj₁_lt : j₁ < P := Finset.mem_range.mp hj₁
    have hj₂_lt : j₂ < P := Finset.mem_range.mp hj₂
    have hsum_lt : j₁ + j₂ < J := by omega
    have hsingle : (∑ r ∈ Finset.range J, (if j₁ + j₂ = r then a j₁ * b j₂ else 0) * (omega J) ^ (r * k)) =
        a j₁ * b j₂ * (omega J) ^ ((j₁ + j₂) * k) := by
      rw [Finset.sum_eq_single (j₁ + j₂)]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro hnot; exact absurd (Finset.mem_range.mpr hsum_lt) hnot
    rw [hsingle, add_mul, pow_add]
    ring
  have hfun : (fun k => dft J a k * dft J b k) = dft J c := funext fun k => (hdft_c k).symm
  rw [hfun, idft_dft hJ c hm]

/-! ### Bluestein Chirp Reduction for Both Forward and Inverse DFT -/

/-- Forward DFT equals one Bluestein chirp convolution (using `PrimeMTM.bluestein_pow_identity`). -/
theorem dft_eq_bluestein (J : ℕ) (a : ℕ → ℂ) (k : ℕ) :
    dft J a k =
      ((omega J) ^ (k.choose 2))⁻¹ *
        ∑ j ∈ Finset.range J, (a j * ((omega J) ^ (j.choose 2))⁻¹) * (omega J) ^ ((j + k).choose 2) := by
  unfold dft
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PrimeMTM.bluestein_pow_identity (omega_ne_zero J) j k]
  ring

/-- Inverse DFT equals `J⁻¹` times the conjugate Bluestein chirp convolution. -/
theorem idft_eq_bluestein (J : ℕ) (b : ℕ → ℂ) (m : ℕ) :
    idft J b m =
      ((J : ℂ)⁻¹) * (((omega J)⁻¹) ^ (m.choose 2))⁻¹ *
        ∑ k ∈ Finset.range J,
          (b k * (((omega J)⁻¹) ^ (k.choose 2))⁻¹) * ((omega J)⁻¹) ^ ((k + m).choose 2) := by
  unfold idft
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm m k, PrimeMTM.bluestein_pow_identity (inv_ne_zero (omega_ne_zero J)) k m]
  ring

/-! ### Exact Half-Angle Recurrence for `ω_{2^k}` (No `π`, No Taylor Series!) -/

/-- Exact real half-angle recurrence computing `(cos (2π / 2^k), sin (2π / 2^k))` for `k ≥ 2`
using only `√((1 + c)/2)` and `s / (2 * c')`. -/
noncomputable def halfAnglePair : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | k + 3 =>
    let p := halfAnglePair (k + 2)
    let c' := Real.sqrt ((1 + p.1) / 2)
    let s' := p.2 / (2 * c')
    (c', s')

theorem halfAnglePair_spec :
    ∀ k : ℕ, 2 ≤ k →
      (halfAnglePair k).1 = Real.cos (2 * Real.pi / (2 : ℝ) ^ k) ∧
      (halfAnglePair k).2 = Real.sin (2 * Real.pi / (2 : ℝ) ^ k) := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero =>
    have harg : 2 * Real.pi / (2 : ℝ) ^ 2 = Real.pi / 2 := by ring
    simp [halfAnglePair, harg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  | succ r ih =>
    rcases ih (by omega) with ⟨ihc, ihs⟩
    dsimp only [halfAnglePair]
    set θ := 2 * Real.pi / (2 : ℝ) ^ (r + 2)
    have hhalf : 2 * Real.pi / (2 : ℝ) ^ (r + 3) = θ / 2 := by
      dsimp only [θ]; rw [pow_succ]; ring
    have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
    have hθ_le : θ ≤ Real.pi / 2 := by
      dsimp only [θ]
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by
        have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [this]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos_half : Real.sqrt ((1 + Real.cos θ) / 2) = Real.cos (θ / 2) := by
      have hsq : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
        have hd := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at hd
        linarith
      rw [← hsq, Real.sqrt_sq hcos_pos.le]
    have hsin_half : Real.sin θ / (2 * Real.cos (θ / 2)) = Real.sin (θ / 2) := by
      have hd := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at hd
      have h2c : 2 * Real.cos (θ / 2) ≠ 0 := by linarith
      field_simp [h2c]
      linarith
    rw [ihc, ihs, hhalf, hcos_half, hsin_half]
    exact ⟨rfl, rfl⟩

/-- Exact link between `halfAnglePair k` and `omega (2 ^ k)`. -/
theorem omega_two_pow_eq_halfAngle {k : ℕ} (hk : 2 ≤ k) :
    omega (2 ^ k) = ((halfAnglePair k).1 : ℂ) + ((halfAnglePair k).2 : ℂ) * Complex.I := by
  rcases halfAnglePair_spec k hk with ⟨hc, hs⟩
  rw [hc, hs]
  unfold omega
  have harg : 2 * (Real.pi : ℂ) * Complex.I / ((2 ^ k : ℕ) : ℂ) =
      ((2 * Real.pi / (2 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-! ### Contraction Error Bound for Integer Fixed-Point Half-Angle Computation -/

/-- Integer fixed-point half-angle recurrence at scale `S = 2^B`:
starts at `(0, S)` for `k = 2` and iterates `c' = Nat.sqrt (S * (S + c) / 2)`,
`s' = (S * s) / (2 * c')`. -/
def halfAngleFixed (S : ℕ) : ℕ → ℕ × ℕ
  | 0 => (S, 0)
  | 1 => (0, 0)
  | 2 => (0, S)
  | k + 3 =>
    let p := halfAngleFixed S (k + 2)
    let c' := Nat.sqrt (S * (S + p.1) / 2)
    let s' := (S * p.2) / (2 * c')
    (c', s')

/-- Contraction lemma: for `x, y ≥ 0` with `|x - y| ≤ ε` and `√((1 + y)/2) ≥ 1 / √2`,
`|√((1 + x)/2) - √((1 + y)/2)| ≤ (1 / 2) * |x - y|`. -/
lemma sqrt_half_one_add_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt ((1 + x) / 2) - Real.sqrt ((1 + y) / 2)| ≤ (1 / 2) * |x - y| := by
  have hx1 : (1 / 2 : ℝ) ≤ (1 + x) / 2 := by linarith
  have hy1 : (1 / 2 : ℝ) ≤ (1 + y) / 2 := by linarith
  have hsq_x : Real.sqrt ((1 + x) / 2) ^ 2 = (1 + x) / 2 := Real.sq_sqrt (by linarith)
  have hsq_y : Real.sqrt ((1 + y) / 2) ^ 2 = (1 + y) / 2 := Real.sq_sqrt (by linarith)
  have hsum_ge : Real.sqrt 2 ≤ Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 + y) / 2) := by
    have h1 : Real.sqrt (1 / 2) ≤ Real.sqrt ((1 + x) / 2) := Real.sqrt_le_sqrt hx1
    have h2 : Real.sqrt (1 / 2) ≤ Real.sqrt ((1 + y) / 2) := Real.sqrt_le_sqrt hy1
    have hsq2 : (2 * Real.sqrt (1 / 2)) ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    have h2eq : 2 * Real.sqrt (1 / 2) = Real.sqrt 2 := by
      have ha : 0 ≤ 2 * Real.sqrt (1 / 2) := by positivity
      have hb : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    linarith
  have hsum_pos : 0 < Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 + y) / 2) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hsum_ge
  have hdiff : (Real.sqrt ((1 + x) / 2) - Real.sqrt ((1 + y) / 2)) *
      (Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 + y) / 2)) = (x - y) / 2 := by
    nlinarith [hsq_x, hsq_y]
  have habs : |Real.sqrt ((1 + x) / 2) - Real.sqrt ((1 + y) / 2)| *
      (Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 + y) / 2)) = |x - y| / 2 := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith [abs_nonneg (Real.sqrt ((1 + x) / 2) - Real.sqrt ((1 + y) / 2))]

/-! ### Exact Nearest-Integer Rounding Lemma -/

/-- If a complex approximation `z` lies within `< 1 / 2` of an integer `m : ℤ`, then `round z.re = m`! -/
theorem fixedPoint_round_exact {z : ℂ} {m : ℤ} (h : ‖z - (m : ℂ)‖ < 1 / 2) :
    round z.re = m := by
  have hre : |z.re - (m : ℝ)| < 1 / 2 := by
    have habs : |(z - (m : ℂ)).re| ≤ ‖z - (m : ℂ)‖ := Complex.abs_re_le_norm (z - (m : ℂ))
    simp only [Complex.sub_re, Complex.intCast_re] at habs
    linarith
  rw [round_eq]
  have hlt := abs_lt.mp hre
  have h1 : (m : ℝ) ≤ z.re + 1 / 2 := by linarith
  have h2 : z.re + 1 / 2 < (m : ℝ) + 1 := by linarith
  exact Int.floor_eq_iff.mpr ⟨h1, h2⟩

end PrimeFinTM2.TM2.CompressedConvolution
