import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Divisor Moments and Quadratic-Form Unit Uniqueness (Section 3.3, Lemmas 4 and 5)

Formalizes Lemmas 4 and 5 of `Paper/main.tex`:
1. `tau`: the divisor-counting function `τ(m) = (Nat.divisors m).card`.
2. `tau_mul_le_mul_tau`: submultiplicativity `τ(a * b) ≤ τ(a) * τ(b)` (used in Section 5, Theorem 5).
3. **Lemma 4 (Unit uniqueness for `H₁, H₂, H₃`)**:
   - `h1_first_quadrant_unit_unique`: among the four units `{±1, ±√-1}` of `ℤ[√-1]`, at most one
     places a generator in the open first quadrant `a > 0, b > 0`;
   - `h2_pos_unit_unique`: among `{±1}` of `ℤ[√-2]`, at most one has `a > 0`;
   - `h3_unit_ratio_mem_interval`: for `a > 2 b > 0`, `(a + b √2) / (a - b √2) ∈ (1, 3 + 2 √2)`;
   - `h3_unit_ratio_no_nontrivial_power`: no quotient of two elements of `(1, 3 + 2 √2)` equals
     `(3 + 2 √2)^(2 k)` for any nonzero `k : ℤ`.
4. **Lemma 5 (`sum_tau_sq_le`)**: for every `X ≥ 1`,
   `∑ m ∈ Finset.Icc 1 X, (tau m : ℝ) ^ 2 ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3`.
-/

open Finset Real

namespace PrimeMTM

/-- The divisor-counting function `τ(m) = ∑_{d ∣ m} 1`. -/
def tau (m : ℕ) : ℕ := (Nat.divisors m).card

/-- Submultiplicativity `τ(a * b) ≤ τ(a) * τ(b)` for all `a, b : ℕ` (used in Section 5, Theorem 5). -/
theorem tau_mul_le_mul_tau (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  by_cases ha : a = 0
  · subst ha; simp [tau]
  by_cases hb : b = 0
  · subst hb; simp [tau]
  unfold tau
  have hsub : (Nat.divisors (a * b)) ⊆
      (Nat.divisors a ×ˢ Nat.divisors b).image (fun p => p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases hd with ⟨hdvd, _⟩
    have hg : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
    have hg_d : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
    have hd2 : d / Nat.gcd d a ∣ b := by
      have hcop : Nat.Coprime (d / Nat.gcd d a) (a / Nat.gcd d a) :=
        Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha))
      have hmul : (d / Nat.gcd d a) * Nat.gcd d a ∣ (a / Nat.gcd d a) * Nat.gcd d a * b := by
        rwa [Nat.div_mul_cancel hg_d, Nat.div_mul_cancel hg]
      have hmul2 : (d / Nat.gcd d a) * Nat.gcd d a ∣ ((a / Nat.gcd d a) * b) * Nat.gcd d a := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
      have hdvd_ab : d / Nat.gcd d a ∣ (a / Nat.gcd d a) * b :=
        Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)) hmul2
      exact hcop.dvd_of_dvd_mul_left hdvd_ab
    refine Finset.mem_image.mpr ⟨(Nat.gcd d a, d / Nat.gcd d a), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg, ha⟩, Nat.mem_divisors.mpr ⟨hd2, hb⟩⟩
    · exact Nat.mul_div_cancel' hg_d
  calc (Nat.divisors (a * b)).card
      ≤ ((Nat.divisors a ×ˢ Nat.divisors b).image (fun p => p.1 * p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Nat.divisors a ×ˢ Nat.divisors b).card := Finset.card_image_le
    _ = (Nat.divisors a).card * (Nat.divisors b).card := Finset.card_product _ _

/-- **Lemma 4 (`H₁` unit uniqueness in `ℤ[i]`):**
If `(a₁, b₁)` and `(a₂, b₂)` both lie in the strict first quadrant (`a > 0, b > 0`) and differ
by one of the four Gaussian units `{±1, ±i}`, they are equal. -/
theorem h1_first_quadrant_unit_unique {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hunit : (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = -a₂ ∧ b₁ = -b₂) ∨
             (a₁ = -b₂ ∧ b₁ = a₂) ∨ (a₁ = b₂ ∧ b₁ = -a₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases hunit with h | h | h | h <;> omega

/-- **Lemma 4 (`H₂` unit uniqueness in `ℤ[√-2]`):**
If `a₁ > 0`, `a₂ > 0`, and `(a₁, b₁) = ±(a₂, b₂)`, then `(a₁, b₁) = (a₂, b₂)`. -/
theorem h2_pos_unit_unique {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hunit : (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = -a₂ ∧ b₁ = -b₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases hunit with h | h <;> omega

/-- **Lemma 4 (`H₃` fundamental-domain ratio bound in `ℤ[√2]`):**
For reals `a, b` with `0 < b` and `2 * b < a`, we have
`1 < (a + b * √2) / (a - b * √2) < 3 + 2 * √2`. -/
theorem h3_unit_ratio_mem_interval {a b : ℝ} (hb : 0 < b) (hab : 2 * b < a) :
    1 < (a + b * Real.sqrt 2) / (a - b * Real.sqrt 2) ∧
    (a + b * Real.sqrt 2) / (a - b * Real.sqrt 2) < 3 + 2 * Real.sqrt 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt_lt2 : Real.sqrt 2 < 2 := by
    nlinarith [hsq2]
  have hden_pos : 0 < a - b * Real.sqrt 2 := by nlinarith
  constructor
  · rw [one_lt_div hden_pos]
    nlinarith
  · rw [div_lt_iff₀ hden_pos]
    have hkey : (3 + 2 * Real.sqrt 2) * (a - b * Real.sqrt 2) - (a + b * Real.sqrt 2) =
        (2 + 2 * Real.sqrt 2) * (a - 2 * b) := by
      nlinarith [hsq2]
    have hpos : 0 < (2 + 2 * Real.sqrt 2) * (a - 2 * b) := by nlinarith
    linarith

/-- **Lemma 4 (`H₃` unit-power exclusion):**
Let `u := 3 + 2 * √2 > 1`. If `r₁, r₂ ∈ (1, u)` satisfy `r₁ = u ^ (2 * k) * r₂` for some `k : ℤ`,
then `k = 0` (and hence `r₁ = r₂`). -/
theorem h3_unit_ratio_no_nontrivial_power {r₁ r₂ : ℝ} {k : ℤ}
    (hr₁_lo : 1 < r₁) (hr₁_hi : r₁ < 3 + 2 * Real.sqrt 2)
    (hr₂_lo : 1 < r₂) (hr₂_hi : r₂ < 3 + 2 * Real.sqrt 2)
    (heq : r₁ = (3 + 2 * Real.sqrt 2) ^ (2 * k) * r₂) :
    k = 0 := by
  set u : ℝ := 3 + 2 * Real.sqrt 2
  have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu_gt1 : 1 < u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  by_contra hk
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · -- `k ≤ -1`, so `2 * k ≤ -2`, giving `u ^ (2 * k) ≤ u⁻¹`, hence `r₁ < 1`, contradiction.
    have hk_le : 2 * k ≤ -1 := by omega
    have hpow_le : u ^ (2 * k) ≤ u ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ hu_gt1.le hk_le
    rw [zpow_neg_one] at hpow_le
    have hr1_lt : r₁ < u⁻¹ * u := by
      calc r₁ = u ^ (2 * k) * r₂ := heq
        _ ≤ u⁻¹ * r₂ := mul_le_mul_of_nonneg_right hpow_le (by linarith)
        _ < u⁻¹ * u := mul_lt_mul_of_pos_left hr₂_hi (inv_pos.mpr hu_pos)
    rw [inv_mul_cancel₀ (ne_of_gt hu_pos)] at hr1_lt
    linarith
  · -- `k ≥ 1`, so `2 * k ≥ 1`, giving `u ≤ u ^ (2 * k)`, hence `u < r₁`, contradiction.
    have hk_ge : (1 : ℤ) ≤ 2 * k := by omega
    have hpow_ge : u ^ (1 : ℤ) ≤ u ^ (2 * k) :=
      zpow_le_zpow_right₀ hu_gt1.le hk_ge
    rw [zpow_one] at hpow_ge
    have hr1_gt : u < r₁ := by
      calc u = u * 1 := by ring
        _ < u * r₂ := mul_lt_mul_of_pos_left hr₂_lo hu_pos
        _ ≤ u ^ (2 * k) * r₂ := mul_le_mul_of_nonneg_right hpow_ge (by linarith)
        _ = r₁ := heq.symm
    linarith

/-- Elementary harmonic-sum upper bound: `∑_{k=1}^{X} 1 / k ≤ log X + 1` for every `X ≥ 1`. -/
lemma harmonic_sum_le_log_add_one {X : ℕ} (hX : 1 ≤ X) :
    ∑ k ∈ Finset.Icc 1 X, ((k : ℝ)⁻¹) ≤ Real.log (X : ℝ) + 1 := by
  induction X with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · simp
    · have hm1 : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hm1
      have hstep : ((m + 2 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
        have hratio_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) :=
          div_pos hm1_pos hm2_pos
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        rw [Real.log_div (ne_of_gt hm1_pos) (ne_of_gt hm2_pos)] at hlog
        have hsub : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -((m + 2 : ℕ) : ℝ)⁻¹ := by
          push_cast
          field_simp
          ring
        linarith
      linarith

/-- **Lemma 5 (Elementary Second Moment of the Divisor Function):**
For every integer `X ≥ 1`,
`∑ m ∈ Finset.Icc 1 X, (tau m : ℝ) ^ 2 ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3`. -/
theorem sum_tau_sq_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ m ∈ Finset.Icc 1 X, (tau m : ℝ) ^ 2 ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by
  -- Step 1: Natural-number counting bound `∑_{m=1}^X τ(m)² ≤ ∑_{g,a,b ∈ [1,X]} ⌊X / (g * a * b)⌋`.
  have hnat : ∑ m ∈ Finset.Icc 1 X, (tau m) ^ 2 ≤
      ∑ g ∈ Finset.Icc 1 X, ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X, X / (g * a * b) := by
    let S := Finset.Icc 1 X
    -- Left side is the cardinality of `{(m, (d₁, d₂)) : m ∈ S, d₁ ∣ m, d₂ ∣ m}`.
    let Lset : Finset (ℕ × ℕ × ℕ) :=
      S.biUnion fun m => (Nat.divisors m ×ˢ Nat.divisors m).image (fun p => (m, p.1, p.2))
    -- Right side is bounded by the cardinality of `{(q, (g, (a, b))) : g,a,b ∈ S, 1 ≤ q ≤ X/(g*a*b)}`.
    let Rset : Finset (ℕ × ℕ × ℕ × ℕ) :=
      (S ×ˢ (S ×ˢ S)).biUnion fun t =>
        (Finset.Icc 1 (X / (t.1 * t.2.1 * t.2.2))).image (fun q => (q, t))
    have hLcard : Lset.card = ∑ m ∈ S, (tau m) ^ 2 := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_product, sq]; rfl
        · intro p₁ p₂ h
          exact Prod.ext (congr_arg (fun x => x.2.1) h) (congr_arg (fun x => x.2.2) h)
      · intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨_, _, h2⟩
        exact hne (congr_arg Prod.fst h2).symm
    have hRcard : Rset.card =
        ∑ g ∈ S, ∑ a ∈ S, ∑ b ∈ S, X / (g * a * b) := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ t ∈ S ×ˢ (S ×ˢ S),
            ((Finset.Icc 1 (X / (t.1 * t.2.1 * t.2.2))).image (fun q => (q, t))).card =
              X / (t.1 * t.2.1 * t.2.2) := by
          intro t _
          rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => congr_arg Prod.fst h), Nat.card_Icc]
          exact Nat.add_sub_cancel _ 1
        rw [Finset.sum_congr rfl hterm, Finset.sum_product]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_product]
      · intro t₁ _ t₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨_, _, h2⟩
        exact hne (congr_arg Prod.snd h2).symm
    -- Inject `Lset` into `Rset` via `(m, d₁, d₂) ↦ (m / (g * a * b), (g, a, b))` where
    -- `g = gcd d₁ d₂`, `a = d₁ / g`, `b = d₂ / g`.
    have hcard_le : Lset.card ≤ Rset.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => let g := Nat.gcd x.2.1 x.2.2
                  let a := x.2.1 / g
                  let b := x.2.2 / g
                  (x.1 / (g * a * b), (g, a, b))) ?_ ?_
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨m, hmS, hxm⟩
        rcases Finset.mem_image.mp hxm with ⟨⟨d₁, d₂⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨hd₁, hd₂⟩
        rw [Finset.mem_Icc] at hmS
        rw [Nat.mem_divisors] at hd₁ hd₂
        set g := Nat.gcd d₁ d₂
        set a := d₁ / g
        set b := d₂ / g
        have hm_pos : 0 < m := by omega
        have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁.1 hm_pos
        have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂.1 hm_pos
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
        have hg_d1 : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
        have hg_d2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
        have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hd₁_pos hg_d1) hg_pos
        have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hd₂_pos hg_d2) hg_pos
        have hd₁_le : d₁ ≤ X := le_trans (Nat.le_of_dvd hm_pos hd₁.1) hmS.2
        have hd₂_le : d₂ ≤ X := le_trans (Nat.le_of_dvd hm_pos hd₂.1) hmS.2
        have hg_le : g ≤ X := le_trans (Nat.le_of_dvd hd₁_pos hg_d1) hd₁_le
        have ha_le : a ≤ X := le_trans (Nat.div_le_self d₁ g) hd₁_le
        have hb_le : b ≤ X := le_trans (Nat.div_le_self d₂ g) hd₂_le
        have hgab_eq_lcm : g * a * b = Nat.lcm d₁ d₂ := by
          have h1 : g * a = d₁ := Nat.mul_div_cancel' hg_d1
          have h2 : g * b = d₂ := Nat.mul_div_cancel' hg_d2
          have h3 : g * (g * a * b) = g * Nat.lcm d₁ d₂ := by
            calc g * (g * a * b) = (g * a) * (g * b) := by ring
              _ = d₁ * d₂ := by rw [h1, h2]
              _ = g * Nat.lcm d₁ d₂ := (Nat.gcd_mul_lcm d₁ d₂).symm
          exact Nat.eq_of_mul_eq_mul_left hg_pos h3
        have hgab_dvd_m : g * a * b ∣ m := by
          rw [hgab_eq_lcm]; exact Nat.lcm_dvd hd₁.1 hd₂.1
        have hgab_pos : 0 < g * a * b := Nat.mul_pos (Nat.mul_pos hg_pos ha_pos) hb_pos
        have hq_pos : 1 ≤ m / (g * a * b) :=
          Nat.div_pos (Nat.le_of_dvd hm_pos hgab_dvd_m) hgab_pos
        have hq_le : m / (g * a * b) ≤ X / (g * a * b) :=
          Nat.div_le_div_right hmS.2
        refine Finset.mem_biUnion.mpr ⟨(g, a, b), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩,
              Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩⟩
        · exact Finset.mem_image.mpr ⟨m / (g * a * b), Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, rfl⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases Finset.mem_biUnion.mp hx₁ with ⟨m₁, hm₁S, hxm₁⟩
        rcases Finset.mem_image.mp hxm₁ with ⟨⟨d₁, d₂⟩, hp₁, rfl⟩
        rcases Finset.mem_product.mp hp₁ with ⟨hd₁, hd₂⟩
        rcases Finset.mem_biUnion.mp hx₂ with ⟨m₂, hm₂S, hxm₂⟩
        rcases Finset.mem_image.mp hxm₂ with ⟨⟨e₁, e₂⟩, hp₂, rfl⟩
        rcases Finset.mem_product.mp hp₂ with ⟨he₁, he₂⟩
        rw [Nat.mem_divisors] at hd₁ hd₂ he₁ he₂
        dsimp only at heq
        have hq_eq : m₁ / (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂)) =
                     m₂ / (Nat.gcd e₁ e₂ * (e₁ / Nat.gcd e₁ e₂) * (e₂ / Nat.gcd e₁ e₂)) :=
          congr_arg Prod.fst heq
        have ht_eq := congr_arg Prod.snd heq
        have hg_eq : Nat.gcd d₁ d₂ = Nat.gcd e₁ e₂ := congr_arg Prod.fst ht_eq
        have ha_eq : d₁ / Nat.gcd d₁ d₂ = e₁ / Nat.gcd e₁ e₂ := congr_arg (fun p => p.2.1) ht_eq
        have hb_eq : d₂ / Nat.gcd d₁ d₂ = e₂ / Nat.gcd e₁ e₂ := congr_arg (fun p => p.2.2) ht_eq
        have hd1_eq : d₁ = e₁ := by
          calc d₁ = Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)).symm
            _ = Nat.gcd e₁ e₂ * (e₁ / Nat.gcd e₁ e₂) := by rw [ha_eq, hg_eq]
            _ = e₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left e₁ e₂)
        have hd2_eq : d₂ = e₂ := by
          calc d₂ = Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)).symm
            _ = Nat.gcd e₁ e₂ * (e₂ / Nat.gcd e₁ e₂) := by rw [hb_eq, hg_eq]
            _ = e₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right e₁ e₂)
        have hm_eq : m₁ = m₂ := by
          have hg1_pos : 0 < Nat.gcd d₁ d₂ := by
            rw [Finset.mem_Icc] at hm₁S
            exact Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_dvd_of_pos hd₁.1 (by omega))
          have h1 : Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂) = Nat.lcm d₁ d₂ := by
            have h3 : Nat.gcd d₁ d₂ * (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂)) =
                Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ := by
              calc Nat.gcd d₁ d₂ * (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂))
                  = (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂)) * (Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂)) := by ring
                _ = d₁ * d₂ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂),
                                       Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)]
                _ = Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ := (Nat.gcd_mul_lcm d₁ d₂).symm
            exact Nat.eq_of_mul_eq_mul_left hg1_pos h3
          have hdvd1 : Nat.lcm d₁ d₂ ∣ m₁ := Nat.lcm_dvd hd₁.1 hd₂.1
          have hdvd2 : Nat.lcm d₁ d₂ ∣ m₂ := by rw [hd1_eq, hd2_eq]; exact Nat.lcm_dvd he₁.1 he₂.1
          rw [← hd1_eq, ← hd2_eq, h1] at hq_eq
          calc m₁ = Nat.lcm d₁ d₂ * (m₁ / Nat.lcm d₁ d₂) := (Nat.mul_div_cancel' hdvd1).symm
            _ = Nat.lcm d₁ d₂ * (m₂ / Nat.lcm d₁ d₂) := by rw [hq_eq]
            _ = m₂ := Nat.mul_div_cancel' hdvd2
        rw [hm_eq, hd1_eq, hd2_eq]
    rw [← hLcard, ← hRcard]
    exact hcard_le
  -- Step 2: Cast to `ℝ` and apply `harmonic_sum_le_log_add_one`.
  have hcast : (∑ m ∈ Finset.Icc 1 X, (tau m : ℝ) ^ 2) ≤
      ∑ g ∈ Finset.Icc 1 X, ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
        ((X / (g * a * b) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hfloor : ∀ g ∈ Finset.Icc 1 X, ∀ a ∈ Finset.Icc 1 X, ∀ b ∈ Finset.Icc 1 X,
      ((X / (g * a * b) : ℕ) : ℝ) ≤ (X : ℝ) * ((g : ℝ)⁻¹ * ((a : ℝ)⁻¹ * (b : ℝ)⁻¹)) := by
    intro g hg a ha b hb
    rw [Finset.mem_Icc] at hg ha hb
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((X / (g * a * b) : ℕ) : ℝ) ≤ (X : ℝ) / ((g * a * b : ℕ) : ℝ) :=
      Nat.cast_div_le
    calc ((X / (g * a * b) : ℕ) : ℝ)
        ≤ (X : ℝ) / ((g * a * b : ℕ) : ℝ) := h1
      _ = (X : ℝ) * ((g : ℝ)⁻¹ * ((a : ℝ)⁻¹ * (b : ℝ)⁻¹)) := by
          push_cast; field_simp
  have hsum_le : ∑ g ∈ Finset.Icc 1 X, ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
      ((X / (g * a * b) : ℕ) : ℝ) ≤
      (X : ℝ) * (∑ k ∈ Finset.Icc 1 X, ((k : ℝ)⁻¹)) ^ 3 := by
    calc ∑ g ∈ Finset.Icc 1 X, ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
            ((X / (g * a * b) : ℕ) : ℝ)
        ≤ ∑ g ∈ Finset.Icc 1 X, ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
            (X : ℝ) * ((g : ℝ)⁻¹ * ((a : ℝ)⁻¹ * (b : ℝ)⁻¹)) := by
          refine Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun a ha =>
            Finset.sum_le_sum fun b hb => hfloor g hg a ha b hb
      _ = (X : ℝ) * (∑ k ∈ Finset.Icc 1 X, ((k : ℝ)⁻¹)) ^ 3 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
  have hharm := harmonic_sum_le_log_add_one hX
  have hharm_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 X, ((k : ℝ)⁻¹) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpow3 : (∑ k ∈ Finset.Icc 1 X, ((k : ℝ)⁻¹)) ^ 3 ≤ (Real.log (X : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ hharm_nonneg hharm 3
  exact le_trans (le_trans hcast hsum_le) (mul_le_mul_of_nonneg_left hpow3 (by positivity))

end PrimeMTM
