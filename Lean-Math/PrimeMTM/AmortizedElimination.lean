import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Gap-Encoded Stream Bounds and Dyadic Geometric Elimination
(Section 6.2: Eq. (6.1), Lemma 11, Proposition 2; Section 6.3: Theorems 1 and 2)

Formalizes:
1. Unique factorization of odd square-primes (`odd_square_prime_unique`): `a₁² p₁ = a₂² p₂`
   implies `a₁ = a₂` and `p₁ = p₂`, guaranteeing pairwise disjoint runs `ℛ_a` and positive gaps.
2. Strict monotonicity of `t ↦ t * log(A / t + 1)` on `(0, ∞)` (`t_mul_log_strictMono`).
3. Elementary weighted Jensen inequality for `Real.log` (`weighted_log_jensen`), yielding
   the single-stream Jensen bound (`jensen_gap_stream_bound`, Eq. (6.1)) and the
   double-Jensen merge-space bound (`double_jensen_runs_bound`, Proposition 2).
4. Convergent dyadic and geometric sums (`dyadic_r_div_two_pow_lt_two`, `geometric_epoch_sum_le`).
5. Amortized borrow-counter merge potential bounds (`amortized_borrow_case1_bound`,
   `amortized_borrow_case2_bound`, Lemma 11) and exact stripped gap-counter reconstruction
   (`gap_counter_exact`, Section 6.3 Theorem 2).
-/

open Finset BigOperators Real

namespace PrimeMTM

/-- **Unique Factorization of Odd Square-Primes:**
If `a₁^2 * p₁ = a₂^2 * p₂` with `p₁, p₂` prime and `a₁, a₂ > 0`, then `a₁ = a₂` and `p₁ = p₂`. -/
theorem odd_square_prime_unique {a₁ a₂ p₁ p₂ : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (heq : a₁ ^ 2 * p₁ = a₂ ^ 2 * p₂) :
    a₁ = a₂ ∧ p₁ = p₂ := by
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    have hnotdvd : ¬ p₁ ∣ p₂ := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h)
    have hfac0 : p₂.factorization p₁ = 0 := Nat.factorization_eq_zero_of_not_dvd hnotdvd
    have hval := congr_arg (fun n => n.factorization p₁) heq
    rw [Nat.factorization_mul (pow_ne_zero 2 (Nat.ne_of_gt ha₁)) hp₁.ne_zero,
        Nat.factorization_mul (pow_ne_zero 2 (Nat.ne_of_gt ha₂)) hp₂.ne_zero] at hval
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, hp₁.factorization_self, hfac0, add_zero] at hval
    omega
  subst hp_eq
  have hsq : a₁ ^ 2 = a₂ ^ 2 := Nat.eq_of_mul_eq_mul_right hp₁.pos heq
  have ha_eq : a₁ = a₂ := by nlinarith
  exact ⟨ha_eq, rfl⟩

/-- Elementary inequality: for `u > 0`, `log (1 + u) > u / (1 + u)`. -/
lemma log_one_add_gt_div {u : ℝ} (hu : 0 < u) : u / (1 + u) < Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have hinv_pos : 0 < (1 + u)⁻¹ := inv_pos.mpr hpos
  have hinv_ne1 : (1 + u)⁻¹ ≠ 1 := by
    intro h
    have : 1 + u = 1 := inv_eq_one.mp h
    linarith
  have hlog := Real.log_lt_sub_one_of_pos hinv_pos hinv_ne1
  rw [Real.log_inv] at hlog
  have hrew : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
  linarith

/-- Self-contained weighted Jensen inequality for `Real.log` via `log(x / x̄) ≤ x / x̄ - 1`. -/
lemma weighted_log_jensen {ι : Type*} {s : Finset ι}
    (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hwsum : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, 0 < x i) :
    ∑ i ∈ s, w i * Real.log (x i) ≤ Real.log (∑ i ∈ s, w i * x i) := by
  set xbar := ∑ i ∈ s, w i * x i
  have hxbar_pos : 0 < xbar := by
    have hne : ∃ i ∈ s, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i ∈ s, w i = 0 :=
        Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw i hi)
      linarith
    rcases hne with ⟨i₀, hi₀, hw₀⟩
    exact lt_of_lt_of_le (mul_pos hw₀ (hx i₀ hi₀))
      (Finset.single_le_sum (fun i hi => mul_nonneg (hw i hi) (hx i hi).le) hi₀)
  have hpt : ∀ i ∈ s, w i * (Real.log (x i) - Real.log xbar) ≤ w i * (x i / xbar - 1) := by
    intro i hi
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hx i hi) hxbar_pos)
    rw [Real.log_div (ne_of_gt (hx i hi)) (ne_of_gt hxbar_pos)] at hlog
    exact mul_le_mul_of_nonneg_left hlog (hw i hi)
  have hsum := Finset.sum_le_sum hpt
  have hlhs : ∑ i ∈ s, w i * (Real.log (x i) - Real.log xbar) =
      (∑ i ∈ s, w i * Real.log (x i)) - Real.log xbar := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul]
  have hrhs : ∑ i ∈ s, w i * (x i / xbar - 1) = 0 := by
    simp_rw [mul_sub, mul_one, ← mul_div_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hwsum, div_self (ne_of_gt hxbar_pos), sub_self]
  linarith

/-- For any `A > 0`, the function `t ↦ t * log (A / t + 1)` is strictly increasing on `(0, ∞)`. -/
theorem t_mul_log_strictMono {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (fun t : ℝ => t * Real.log (A / t + 1)) (Set.Ioi 0) := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => x * Real.log (A / x + 1))
        (Real.log (A / t + 1) - (A / t) / (1 + A / t)) t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have harg_pos : 0 < A / t + 1 := by positivity
    have hdiv : HasDerivAt (fun x : ℝ => A / x + 1) (-A / t ^ 2) t := by
      have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht_ne
      have h2 : HasDerivAt (fun x : ℝ => A * x⁻¹ + 1) (A * -(t ^ 2)⁻¹) t :=
        (h1.const_mul A).add_const 1
      have hfun : (fun x : ℝ => A * x⁻¹ + 1) = (fun x : ℝ => A / x + 1) := by
        ext x; rw [div_eq_mul_inv]
      rw [hfun] at h2
      convert h2 using 1
      field_simp
    have hlog : HasDerivAt (fun x : ℝ => Real.log (A / x + 1)) ((-A / t ^ 2) / (A / t + 1)) t :=
      hdiv.log (ne_of_gt harg_pos)
    have hmul : HasDerivAt (fun x : ℝ => x * Real.log (A / x + 1))
        (1 * Real.log (A / t + 1) + t * ((-A / t ^ 2) / (A / t + 1))) t :=
      (hasDerivAt_id t).mul hlog
    have hval : 1 * Real.log (A / t + 1) + t * ((-A / t ^ 2) / (A / t + 1)) =
        Real.log (A / t + 1) - (A / t) / (1 + A / t) := by
      have h1 : (1 : ℝ) + A / t ≠ 0 := by positivity
      have h2 : A / t + 1 ≠ 0 := by positivity
      field_simp
      ring
    rwa [hval] at hmul
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hderiv t ht).deriv]
    have hu : 0 < A / t := div_pos hA ht
    have h := log_one_add_gt_div hu
    rw [add_comm]
    linarith

/-- **Section 6.2, Eq. (6.1) (Single-Stream Jensen Bound):**
For `m ≥ 1` nonnegative real gaps `δ_i ≥ 0` summing to at most `D`,
`∑ i ∈ s, log (δ i + 1) ≤ s.card * log (D / s.card + 1)`. -/
theorem jensen_gap_stream_bound {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (δ : ι → ℝ) (hδ : ∀ i ∈ s, 0 ≤ δ i) {D : ℝ} (hsum : ∑ i ∈ s, δ i ≤ D) :
    ∑ i ∈ s, Real.log (δ i + 1) ≤ (s.card : ℝ) * Real.log (D / (s.card : ℝ) + 1) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hj := weighted_log_jensen (s := s) (w := fun _ => (s.card : ℝ)⁻¹) (x := fun i => δ i + 1)
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne])
    (fun i hi => by have := hδ i hi; linarith)
  rw [← Finset.mul_sum] at hj
  have havg_eq : ∑ i ∈ s, (s.card : ℝ)⁻¹ * (δ i + 1) = (∑ i ∈ s, δ i) / (s.card : ℝ) + 1 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        mul_add, inv_mul_cancel₀ hcard_ne, div_eq_inv_mul]
  rw [havg_eq] at hj
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, δ i := Finset.sum_nonneg hδ
  have hlog_mono : Real.log ((∑ i ∈ s, δ i) / (s.card : ℝ) + 1) ≤ Real.log (D / (s.card : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    gcongr
  have h1 : (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.log (δ i + 1) ≤ Real.log (D / (s.card : ℝ) + 1) :=
    le_trans hj hlog_mono
  calc ∑ i ∈ s, Real.log (δ i + 1)
      = (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.log (δ i + 1)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
    _ ≤ (s.card : ℝ) * Real.log (D / (s.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left h1 hcard_pos.le

/-- **Proposition 2 (Double-Jensen Merge-Space Bound across `k` Nonempty Runs):**
For `k` nonempty runs of positive sizes `n_j > 0` summing to `m_r ≤ t₀`, and `A > 0`,
`∑ j ∈ s, n j * log (A / n j + 1) ≤ m_r * log (s.card * A / m_r + 1) ≤ t₀ * log (s.card * A / t₀ + 1)`. -/
theorem double_jensen_runs_bound {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (n : ι → ℝ) (hn : ∀ j ∈ s, 0 < n j) {A t₀ : ℝ} (hA : 0 < A)
    (hMt : ∑ j ∈ s, n j ≤ t₀) :
    ∑ j ∈ s, n j * Real.log (A / n j + 1) ≤
      t₀ * Real.log ((s.card : ℝ) * A / t₀ + 1) := by
  set M := ∑ j ∈ s, n j
  have hM_pos : 0 < M := Finset.sum_pos hn hs
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hj := weighted_log_jensen (s := s) (w := fun j => n j / M) (x := fun j => A / n j + 1)
    (fun j hj => div_nonneg (hn j hj).le hM_pos.le)
    (by rw [← Finset.sum_div, div_self hM_ne])
    (fun j hj => by have := hn j hj; positivity)
  have havg : ∑ j ∈ s, n j / M * (A / n j + 1) = (s.card : ℝ) * A / M + 1 := by
    have hterm : ∀ j ∈ s, n j / M * (A / n j + 1) = A / M + n j / M := by
      intro j hj
      have hnj : n j ≠ 0 := ne_of_gt (hn j hj)
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_div, div_self hM_ne, mul_div_assoc']
  rw [havg] at hj
  have hstep1 : ∑ j ∈ s, n j * Real.log (A / n j + 1) ≤ M * Real.log ((s.card : ℝ) * A / M + 1) := by
    have hrew : ∑ j ∈ s, n j / M * Real.log (A / n j + 1) =
        (∑ j ∈ s, n j * Real.log (A / n j + 1)) / M := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, div_le_iff₀ hM_pos] at hj
    linarith
  have hkA_pos : 0 < (s.card : ℝ) * A := mul_pos (Nat.cast_pos.mpr hs.card_pos) hA
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hM_pos hMt
  have hstep2 : M * Real.log ((s.card : ℝ) * A / M + 1) ≤
      t₀ * Real.log ((s.card : ℝ) * A / t₀ + 1) :=
    (t_mul_log_strictMono hkA_pos).monotoneOn hM_pos ht₀_pos hMt
  exact le_trans hstep1 hstep2

/-- **Proposition 2 (Convergent Dyadic Merge Sum):**
`∑_{r=0}^{m-1} (r : ℝ) / 2^r < 2` for every `m ∈ ℕ` (so `∑_{r=1}^{r₀} r / 2^r < 2`). -/
theorem dyadic_r_div_two_pow_lt_two (m : ℕ) :
    ∑ r ∈ Finset.range m, (r : ℝ) / (2 : ℝ) ^ r < 2 := by
  have hclosed : ∀ k : ℕ,
      ∑ r ∈ Finset.range (k + 1), (r : ℝ) / (2 : ℝ) ^ r =
        2 - ((k : ℝ) + 2) / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      field_simp
      ring
  rcases m with _ | k
  · norm_num
  · rw [hclosed k]
    have hpos : 0 < ((k : ℝ) + 2) / (2 : ℝ) ^ k := by positivity
    linarith

/-- **Section 6.3 (Geometric Epoch Sum):**
For any `X ≥ 0` and any number of geometric epochs `m` with ratio `4`,
`∑_{j=0}^{m-1} X / 4^j ≤ (4 / 3) * X`. -/
theorem geometric_epoch_sum_le {X : ℝ} (hX : 0 ≤ X) (m : ℕ) :
    ∑ j ∈ Finset.range m, X / (4 : ℝ) ^ j ≤ (4 / 3 : ℝ) * X := by
  have hgeom : ∑ j ∈ Finset.range m, ((1 / 4 : ℝ) ^ j) =
      ((1 / 4 : ℝ) ^ m - 1) / (1 / 4 - 1) := geom_sum_eq (by norm_num) m
  have hrew : ∑ j ∈ Finset.range m, X / (4 : ℝ) ^ j =
      X * ∑ j ∈ Finset.range m, ((1 / 4 : ℝ) ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [one_div, inv_pow, div_eq_mul_inv]
  rw [hrew, hgeom]
  have hpow_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
  have hfrac : ((1 / 4 : ℝ) ^ m - 1) / (1 / 4 - 1) ≤ 4 / 3 := by
    have hrew2 : ((1 / 4 : ℝ) ^ m - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ m) := by ring
    linarith
  nlinarith

/-- **Lemma 11 (Amortized Borrow-Counter Merge Potential Bound, Case 1: `δ < D₀`):**
With potential `Ψ(z, L) = C₁ * (z + L)` where `z` counts `0`-bits and `L` is the stripped
bit-length of `D₀`:
- updating the lowest `b_δ` bits takes `≤ C₁ * b_δ` steps and adds `≤ b_δ` zeros;
- a borrow chain visiting `t` bits above `b_δ` (`t - 1` flips `0 → 1` and one flip `1 → 0`)
  takes `≤ C₁ * t` steps and changes zeros by `2 - t`;
- stripping `u` MSB zeros takes `≤ C₁ * u` steps and reduces `L` by `u`.
Then `steps + (Ψ(z', L') - Ψ(z, L)) ≤ C₁ * (2 * b_δ + 2)`. -/
theorem amortized_borrow_case1_bound {C₁ b_δ t u z z' L L' steps : ℤ}
    (hC : 1 ≤ C₁)
    (hsteps : steps ≤ C₁ * (b_δ + t + u))
    (hz' : z' ≤ z + b_δ + 2 - t)
    (hL' : L' ≤ L - u) :
    steps + (C₁ * (z' + L') - C₁ * (z + L)) ≤ C₁ * (2 * b_δ + 2) := by
  have h1 : C₁ * (z' + L') ≤ C₁ * ((z + b_δ + 2 - t) + (L - u)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- **Lemma 11 (Amortized Borrow-Counter Merge Potential Bound, Case 2: `δ > D₀`):**
When the borrow hits the MSB sentinel at position `≤ b_δ`, the step takes `≤ C₁ * b_δ`
operations and overwrites `D₀` with `δ - d` of length `≤ b_δ`, increasing `Ψ` by at most
`2 * C₁ * b_δ`, so `steps + ΔΨ ≤ 3 * C₁ * b_δ`. -/
theorem amortized_borrow_case2_bound {C₁ b_δ z z' L L' steps : ℤ}
    (hC : 1 ≤ C₁) (hz : 0 ≤ z) (hL : 0 ≤ L)
    (hsteps : steps ≤ C₁ * b_δ)
    (hz' : z' ≤ b_δ) (hL' : L' ≤ b_δ) :
    steps + (C₁ * (z' + L') - C₁ * (z + L)) ≤ 3 * C₁ * b_δ := by
  have h1 : C₁ * (z' + L') ≤ C₁ * (2 * b_δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 0 ≤ C₁ * (z + L) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Section 6.3, Theorem 2, Eq. (6.7) (Exact Stripped Gap-Counter Identity):**
If the previous prime `p' = q₀ W₁ + u₀` and the current prime `p = (q₀ + ℓ) W₁ + u` satisfy
`p' < p` with `u₀, u < W₁`, then `u₀ < ℓ W₁ + u` (so subtraction in `ℕ` does not underflow)
and `ℓ W₁ + u - u₀ = p - p'`. -/
theorem gap_counter_exact {W1 q0 ℓ u u0 p p' : ℕ}
    (hp : p = (q0 + ℓ) * W1 + u) (hp' : p' = q0 * W1 + u0)
    (hlt : p' < p) :
    u0 < ℓ * W1 + u ∧ ℓ * W1 + u - u0 = p - p' := by
  have hmul : (q0 + ℓ) * W1 = q0 * W1 + ℓ * W1 := by ring
  omega

/-- **Section 6.3, Eq. (6.11) (Telescoping Bound on Odd Squared Reciprocals):**
For every `M : ℕ`, `∑_{k=1}^{M} 1 / (2 k + 1)^2 ≤ 5 / 18` (strictly below `1 / 3`). -/
theorem odd_recip_sq_sum_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤ 5 / 18 := by
  have haux : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤
        5 / 18 - 1 / (2 * (2 * (m : ℝ) + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
      norm_num
    | succ m hm ih =>
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsub, Finset.sum_insert hnotmem]
      have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have hm1_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hstep : (1 : ℝ) / ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
          1 / (2 * (2 * (m : ℝ) + 1)) - 1 / (2 * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
        push_cast
        have h1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
        have hdiff : 1 / (2 * (2 * (m : ℝ) + 1)) - 1 / (2 * (2 * (m : ℝ) + 3)) =
            1 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) := by
          field_simp
          ring
        have hrew : (2 * ((m : ℝ) + 1) + 1) = 2 * (m : ℝ) + 3 := by ring
        rw [hrew, hdiff]
        exact one_div_le_one_div_of_le (mul_pos h1 h2) (by nlinarith)
      linarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp; norm_num
  · have h := haux M hM
    have hpos : (0 : ℝ) < 1 / (2 * (2 * (M : ℝ) + 1)) := by positivity
    linarith

/-- **Section 6.3, Eq. (6.12) (Geometric Recursion Sum and Tuple Count Bound):**
First, `∑_{d < D} (5 / 18)^d ≤ 18 / 13`; second, if a finite set `S` of recursive tuples
satisfies `0 < M t`, `(M t)^2 < K`, and `∑_{t ∈ S} 1 / (M t)^2 ≤ 18 / 13`, then `|S| < 2 K`. -/
theorem recursive_tuple_count_bound {α : Type*} (D : ℕ) (S : Finset α)
    {M : α → ℝ} {K : ℝ} (hK : 0 < K)
    (hM_pos : ∀ t ∈ S, 0 < M t)
    (hM_lt : ∀ t ∈ S, (M t) ^ 2 < K)
    (hsum : ∑ t ∈ S, (1 : ℝ) / (M t) ^ 2 ≤ 18 / 13) :
    (∑ d ∈ Finset.range D, (5 / 18 : ℝ) ^ d ≤ 18 / 13) ∧ (S.card : ℝ) < 2 * K := by
  constructor
  · rw [geom_sum_eq (by norm_num : (5 / 18 : ℝ) ≠ 1)]
    have hnonneg : (0 : ℝ) ≤ (5 / 18 : ℝ) ^ D := by positivity
    have hrew : ((5 / 18 : ℝ) ^ D - 1) / (5 / 18 - 1) = (18 / 13 : ℝ) * (1 - (5 / 18 : ℝ) ^ D) := by ring
    linarith
  · have hcard : (S.card : ℝ) ≤ K * ∑ t ∈ S, (1 : ℝ) / (M t) ^ 2 := by
      rw [Finset.mul_sum]
      calc (S.card : ℝ) = ∑ _t ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ t ∈ S, K * ((1 : ℝ) / (M t) ^ 2) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hm2 : 0 < (M t) ^ 2 := sq_pos_of_pos (hM_pos t ht)
            have hlt := hM_lt t ht
            rw [mul_one_div, one_le_div hm2]
            exact hlt.le
    have hmul : K * ∑ t ∈ S, (1 : ℝ) / (M t) ^ 2 ≤ K * (18 / 13) :=
      mul_le_mul_of_nonneg_left hsum hK.le
    linarith

/-- **Section 6.3 (Recursion Stack Working-Space Geometric Bound):**
Across active recursion depths `d = 0, …, D - 1`, `∑_{d < D} (1 / 9)^d ≤ 9 / 8`. -/
theorem recursion_stack_space_sum_le (D : ℕ) :
    ∑ d ∈ Finset.range D, (1 / 9 : ℝ) ^ d ≤ 9 / 8 := by
  rw [geom_sum_eq (by norm_num : (1 / 9 : ℝ) ≠ 1)]
  have hnonneg : (0 : ℝ) ≤ (1 / 9 : ℝ) ^ D := by positivity
  have hrew : ((1 / 9 : ℝ) ^ D - 1) / (1 / 9 - 1) = (9 / 8 : ℝ) * (1 - (1 / 9 : ℝ) ^ D) := by ring
  linarith

end PrimeMTM
