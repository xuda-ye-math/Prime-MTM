import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import PrimeMTM.Moduli

/-!
# Selberg Sieve Upper Bound and Short-Interval Prime Crowding (Lemma 2, Eq. (3.16))

Builds on Mathlib's `Mathlib.NumberTheory.SelbergSieve` (`BoundingSieve`, `SelbergSieve`)
and `Mathlib.NumberTheory.Chebyshev` / `Primorial` to formalize:

1. **Optimal Selberg Sieve Upper Bound (`selberg_sieve_upper_bound`)**:
   instantiates the optimal Selberg weights `λ_d` on `s : SelbergSieve`, proves `|λ_d| ≤ 1`,
   evaluates `mainSum (lambdaSquared λ) = (selbergG s)⁻¹`, and establishes
   `s.siftedSum ≤ s.totalMass / selbergG s + (∑_{d ∣ P, d ≤ y} η d)^2`
   whenever `|s.rem (lcm d₁ d₂)| ≤ η d₁ * η d₂`.
2. **Elementary Mertens Bounds** (using `Chebyshev.theta_le_log4_mul_x` and discrete Abel summation):
   - `mertens_inv_prod_le`: `∏_{p ≤ N} (1 - 1/p)⁻¹ ≤ 3.8 * log N` for every `N ≥ 19`.
   - `prod_one_add_k_div_prime_le`: `∏_{p ≤ N} (1 + k/p) ≤ (20 * log N)^k` for every `N ≥ 2`.
3. **Short-Interval Sifting Bound (`short_interval_sifted_le`, Eq. (3.22))**:
   for `W₁ ≥ 10^6` and any offset `a₀ : ℕ`,
   `#{m ∈ [a₀, a₀ + W₁) : gcd(m, primorial W₁) = 1} ≤ 3.2 * W₁ / log W₁`.
4. **Divisor-Power Lower Bound (`sigma0_lower_bound`, Eq. (3.20))**:
   for `W₁ ≥ 19`, `1 ≤ k ≤ √W₁ / 2`, and `y₁ ≥ 2`,
   `Σ₀ := ∑_{r ≤ y₁, μ²(r)=1, gcd(r, Π₁)=1} k^{ω(r)} / r ≥ (1/2) * (log y₁ / (3.8 * k * log W₁))^k`.
5. **Short-Interval Prime Crowding (`selberg_prime_crowding`, Lemma 2 / Eq. (3.16) of `Paper/main.tex`)**.
-/

open scoped ArithmeticFunction.Moebius
open Finset Real Nat ArithmeticFunction

namespace PrimeMTM

/-! ### 0. Elementary Real Big-Operator Helpers -/

section RealHelpers

lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)

lemma real_one_le_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := hf a (Finset.mem_insert_self a t)
    have ht1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

lemma real_prod_le_prod_of_subset {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf0 : ∀ i ∈ t, 0 ≤ f i) (hf1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (hst hi)
  have hsd_ge1 : 1 ≤ ∏ i ∈ t \ s, f i := real_one_le_prod fun i hi =>
    hf1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  calc ∏ i ∈ s, f i = 1 * ∏ i ∈ s, f i := (one_mul _).symm
    _ ≤ (∏ i ∈ t \ s, f i) * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right hsd_ge1 hs_nn

lemma real_sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : α → β) {f : α → ℝ} {g : β → ℝ}
    (hmaps : ∀ a ∈ s, e a ∈ t)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, e a₁ = e a₂ → a₁ = a₂)
    (hle : ∀ a ∈ s, f a ≤ g (e a))
    (hg0 : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image e, g b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b ∈ t, g b := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmaps) (fun b hb _ => hg0 b hb)

lemma sum_inv_mul_sub_one_Ico {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a (b + 1), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
      1 / ((a - 1 : ℕ) : ℝ) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hIco : Finset.Ico a (a + 1) = {a} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hIco, Finset.sum_singleton]
    have ha_ne : (a : ℝ) ≠ 0 := by positivity
    have ham1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    have ham1_ne : (a : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    rw [ham1]; field_simp; ring
  | succ k hk ih =>
    have hIco : Finset.Ico a (k + 2) = insert (k + 1) (Finset.Ico a (k + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]
    have hk_ne : (k : ℝ) ≠ 0 := by
      have : 1 ≤ k := by omega
      positivity
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsub1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [hsub1]; push_cast; field_simp; ring

end RealHelpers

/-! ### 1. Optimal Selberg Sieve Upper Bound -/

section SelbergUpperBound

variable (s : SelbergSieve)

/-- Divisors of `s.prodPrimes` at most `s.level`. -/
noncomputable def selbergDivs : Finset ℕ :=
  s.prodPrimes.divisors.filter (fun l => (l : ℝ) ≤ s.level)

/-- The Selberg denominator `G(y) = ∑_{l ∣ P, l ≤ y} g(l)`. -/
noncomputable def selbergG : ℝ :=
  ∑ l ∈ selbergDivs s, s.selbergTerms l

lemma mem_selbergDivs_iff {l : ℕ} :
    l ∈ selbergDivs s ↔ l ∣ s.prodPrimes ∧ (l : ℝ) ≤ s.level := by
  unfold selbergDivs
  rw [Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨⟨hd, _⟩, hl⟩ => ⟨hd, hl⟩, fun ⟨hd, hl⟩ => ⟨⟨hd, BoundingSieve.prodPrimes_ne_zero⟩, hl⟩⟩

lemma selbergG_pos : 0 < selbergG s := by
  unfold selbergG
  have h1_mem : 1 ∈ selbergDivs s :=
    (mem_selbergDivs_iff s).mpr ⟨one_dvd _, by simpa using s.one_le_level⟩
  have hnonneg : ∀ l ∈ selbergDivs s, 0 ≤ s.selbergTerms l := fun l hl =>
    (BoundingSieve.selbergTerms_pos ((mem_selbergDivs_iff s).mp hl).1).le
  have h1_pos : 0 < s.selbergTerms 1 :=
    BoundingSieve.selbergTerms_pos (one_dvd _)
  exact lt_of_lt_of_le h1_pos (Finset.single_le_sum hnonneg h1_mem)

/-- Optimal Selberg weights `λ_d` supported on `d ∣ P` with `d ≤ y`. -/
noncomputable def selbergWeights (d : ℕ) : ℝ :=
  if d ∈ selbergDivs s then
    ((μ d : ℝ) / (selbergG s * s.nu d)) *
      ∑ m ∈ (selbergDivs s).filter (fun m => d ∣ m), s.selbergTerms m
  else 0

lemma selbergWeights_one : selbergWeights s 1 = 1 := by
  unfold selbergWeights
  have h1 : 1 ∈ selbergDivs s :=
    (mem_selbergDivs_iff s).mpr ⟨one_dvd _, by simpa using s.one_le_level⟩
  simp only [h1, ↓reduceIte, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    s.nu_mult.map_one, mul_one, one_dvd, Finset.filter_true]
  change (1 / selbergG s) * selbergG s = 1
  exact one_div_mul_cancel (ne_of_gt (selbergG_pos s))

lemma selbergWeights_eq_zero_of_notMem {d : ℕ} (h : d ∉ selbergDivs s) :
    selbergWeights s d = 0 := by
  unfold selbergWeights
  simp [h]

/-- Helper: for squarefree `m` and `l ∣ m`, `∑_{d : l ∣ d ∣ m} μ(d) = if m = l then μ(l) else 0`. -/
lemma sum_moebius_between_divisors {l m : ℕ} (hm : Squarefree m) (hlm : l ∣ m) :
    (∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ)) = if m = l then (μ l : ℝ) else 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hlm
  set q := m / l
  have hml : l * q = m := Nat.mul_div_cancel' hlm
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hml; exact hm0 hml.symm
  have hcop : Nat.Coprime l q :=
    Nat.coprime_of_squarefree_mul (hml.symm ▸ hm)
  have hsum : (∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ)) =
      ∑ e ∈ q.divisors, (μ (l * e) : ℝ) := by
    refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdm, hld⟩
      rw [Nat.mem_divisors] at hdm ⊢
      refine ⟨?_, hq0⟩
      have h1 : l * (d / l) ∣ l * q := by rw [Nat.mul_div_cancel' hld, hml]; exact hdm.1
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hl0)).mp h1
    · intro d₁ h₁ d₂ h₂ heq
      have h1 := (Finset.mem_filter.mp h₁).2
      have h2 := (Finset.mem_filter.mp h₂).2
      calc d₁ = l * (d₁ / l) := (Nat.mul_div_cancel' h1).symm
        _ = l * (d₂ / l) := by rw [heq]
        _ = d₂ := Nat.mul_div_cancel' h2
    · intro e he
      rw [Nat.mem_divisors] at he
      refine ⟨l * e, ?_, Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hl0)⟩
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, hm0⟩, dvd_mul_right l e⟩
      rw [← hml]; exact Nat.mul_dvd_mul_left l he.1
    · intro d hd
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2]
  rw [hsum]
  have hfactor : (∑ e ∈ q.divisors, (μ (l * e) : ℝ)) =
      (μ l : ℝ) * ∑ e ∈ q.divisors, (μ e : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have heq : e ∣ q := Nat.dvd_of_mem_divisors he
    have hcop_le : Nat.Coprime l e := hcop.coprime_dvd_right heq
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_le, Int.cast_mul]
  rw [hfactor]
  have hmob : (∑ e ∈ q.divisors, (μ e : ℝ)) = if q = 1 then 1 else 0 := by
    have h1 := congr_arg (fun f : ArithmeticFunction ℝ => f q)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] at h1
    have h2 : ∑ x ∈ q.divisorsAntidiagonal, (μ x.1 : ℝ) * (if x.2 = 0 then (0 : ℝ) else 1) =
        ∑ e ∈ q.divisors, (μ e : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (μ a : ℝ) * (if b = 0 then (0 : ℝ) else 1))]
      refine Finset.sum_congr rfl fun e he => ?_
      have hdvd : e ∣ q := Nat.dvd_of_mem_divisors he
      have hdiv0 : q / e ≠ 0 := by
        intro h
        have : q = e * (q / e) := (Nat.mul_div_cancel' hdvd).symm
        rw [h, mul_zero] at this; exact hq0 this
      simp [hdiv0]
    rw [← h2]
    simpa using h1
  rw [hmob]
  have hq_iff : q = 1 ↔ m = l := by
    constructor
    · intro hq1; rw [hq1, mul_one] at hml; exact hml.symm
    · intro hml'; subst hml'; exact Nat.div_self (Nat.pos_of_ne_zero hl0)
  split_ifs
  · rw [mul_one]
  · exact absurd (hq_iff.mp ‹_›) ‹_›
  · exact absurd (hq_iff.mpr ‹_›) ‹_›
  · rw [mul_zero]

/-- Main-term diagonal evaluation for the optimal Selberg weights:
`s.mainSum (lambdaSquared (selbergWeights s)) = (selbergG s)⁻¹`. -/
theorem selbergWeights_mainSum :
    s.mainSum (BoundingSieve.lambdaSquared (selbergWeights s)) = (selbergG s)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG_ne : selbergG s ≠ 0 := ne_of_gt (selbergG_pos s)
  have hinner : ∀ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s d else 0) =
      if (l : ℝ) ≤ s.level then (selbergG s)⁻¹ * (μ l : ℝ) * s.selbergTerms l else 0 := by
    intro l hl
    have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
    have hstep1 : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s d else 0) =
        ∑ d ∈ (selbergDivs s).filter (fun d => l ∣ d),
          (selbergG s)⁻¹ * (μ d : ℝ) *
            ∑ m ∈ (selbergDivs s).filter (fun m => d ∣ m), s.selbergTerms m := by
      rw [← Finset.sum_filter]
      have hsub : (selbergDivs s).filter (fun d => l ∣ d) ⊆
          s.prodPrimes.divisors.filter (fun d => l ∣ d) := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdS, hld⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hdS).1, hld⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        rcases Finset.mem_filter.mp hd with ⟨hdS, _⟩
        have hdP : d ∣ s.prodPrimes := ((mem_selbergDivs_iff s).mp hdS).1
        have hnu_ne : s.nu d ≠ 0 := BoundingSieve.nu_ne_zero hdP
        unfold selbergWeights
        simp only [hdS, ↓reduceIte]
        field_simp
      · intro d hd hnot
        rcases Finset.mem_filter.mp hd with ⟨hd_div, hld⟩
        have hnotS : d ∉ selbergDivs s := fun h => hnot (Finset.mem_filter.mpr ⟨h, hld⟩)
        rw [selbergWeights_eq_zero_of_notMem s hnotS, mul_zero]
    rw [hstep1]
    have hswap : (∑ d ∈ (selbergDivs s).filter (fun d => l ∣ d),
          (selbergG s)⁻¹ * (μ d : ℝ) *
            ∑ m ∈ (selbergDivs s).filter (fun m => d ∣ m), s.selbergTerms m) =
        (selbergG s)⁻¹ * ∑ m ∈ (selbergDivs s).filter (fun m => l ∣ m),
          s.selbergTerms m * (∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ)) := by
      have hL : (∑ d ∈ (selbergDivs s).filter (fun d => l ∣ d),
            (selbergG s)⁻¹ * (μ d : ℝ) *
              ∑ m ∈ (selbergDivs s).filter (fun m => d ∣ m), s.selbergTerms m) =
          ∑ m ∈ selbergDivs s, ∑ d ∈ selbergDivs s,
            if l ∣ d ∧ d ∣ m then (selbergG s)⁻¹ * (μ d : ℝ) * s.selbergTerms m else 0 := by
        simp_rw [Finset.mul_sum, Finset.sum_filter, ite_sum_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> first | rfl | tauto
      have hR : ((selbergG s)⁻¹ * ∑ m ∈ (selbergDivs s).filter (fun m => l ∣ m),
            s.selbergTerms m * (∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ))) =
          ∑ m ∈ selbergDivs s, ∑ d ∈ selbergDivs s,
            if l ∣ d ∧ d ∣ m then (selbergG s)⁻¹ * (μ d : ℝ) * s.selbergTerms m else 0 := by
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m hm => ?_
        rcases (mem_selbergDivs_iff s).mp hm with ⟨hmP, hm_le⟩
        have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero hmP
        by_cases hlm : l ∣ m
        · simp only [hlm, ↓reduceIte]
          have hsub : m.divisors.filter (fun d => l ∣ d) =
              (selbergDivs s).filter (fun d => l ∣ d ∧ d ∣ m) := by
            ext d
            simp only [Finset.mem_filter, Nat.mem_divisors, mem_selbergDivs_iff]
            constructor
            · rintro ⟨⟨hdm, _⟩, hld⟩
              have hd_le : (d : ℝ) ≤ s.level :=
                le_trans (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm)) hm_le
              exact ⟨⟨dvd_trans hdm hmP, hd_le⟩, hld, hdm⟩
            · rintro ⟨_, hld, hdm⟩; exact ⟨⟨hdm, hm0⟩, hld⟩
          rw [← Finset.sum_filter, hsub, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> ring
        · simp only [hlm, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun d _ => ?_
          split_ifs with h
          · exact absurd (dvd_trans h.1 h.2) hlm
          · rfl
      rw [hL, hR]
    rw [hswap]
    have hcollapse : (∑ m ∈ (selbergDivs s).filter (fun m => l ∣ m),
          s.selbergTerms m * (∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ))) =
        if (l : ℝ) ≤ s.level then s.selbergTerms l * (μ l : ℝ) else 0 := by
      have hcongr : (∑ m ∈ (selbergDivs s).filter (fun m => l ∣ m),
            s.selbergTerms m * (∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ))) =
          ∑ m ∈ (selbergDivs s).filter (fun m => l ∣ m),
            if m = l then s.selbergTerms l * (μ l : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rcases Finset.mem_filter.mp hm with ⟨hmS, hlm⟩
        have hm_sq : Squarefree m := BoundingSieve.squarefree_of_dvd_prodPrimes ((mem_selbergDivs_iff s).mp hmS).1
        rw [sum_moebius_between_divisors hm_sq hlm]
        split_ifs with hml
        · subst hml; rfl
        · rw [mul_zero]
      rw [hcongr, Finset.sum_ite_eq']
      by_cases hle : (l : ℝ) ≤ s.level
      · have hmem : l ∈ (selbergDivs s).filter (fun m => l ∣ m) :=
          Finset.mem_filter.mpr ⟨(mem_selbergDivs_iff s).mpr ⟨hlP, hle⟩, dvd_refl l⟩
        simp [hmem, hle]
      · have hnmem : l ∉ (selbergDivs s).filter (fun m => l ∣ m) := by
          simp [mem_selbergDivs_iff, hle]
        simp [hnmem, hle]
    rw [hcollapse]
    split_ifs <;> ring
  have hsum_eq : (∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s d else 0) ^ 2) =
      ∑ l ∈ selbergDivs s, (selbergG s)⁻¹ ^ 2 * s.selbergTerms l := by
    unfold selbergDivs
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hinner l hl]
    split_ifs
    · have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
      have hsq_l : Squarefree l := BoundingSieve.squarefree_of_dvd_prodPrimes hlP
      have hμ2 : ((μ l : ℝ) ^ 2) = 1 := by
        have := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq_l
        exact_mod_cast this
      have hg_ne : s.selbergTerms l ≠ 0 := ne_of_gt (BoundingSieve.selbergTerms_pos hlP)
      calc (s.selbergTerms l)⁻¹ * ((selbergG s)⁻¹ * (μ l : ℝ) * s.selbergTerms l) ^ 2
          = (selbergG s)⁻¹ ^ 2 * (μ l : ℝ) ^ 2 * ((s.selbergTerms l)⁻¹ * s.selbergTerms l) *
              s.selbergTerms l := by ring
        _ = (selbergG s)⁻¹ ^ 2 * s.selbergTerms l := by
            rw [hμ2, inv_mul_cancel₀ hg_ne]; ring
    · simp
  rw [hsum_eq, ← Finset.mul_sum]
  change (selbergG s)⁻¹ ^ 2 * selbergG s = (selbergG s)⁻¹
  field_simp

/-- Selberg's classic weight bound: `|selbergWeights s d| ≤ 1` for every `d : ℕ`. -/
theorem abs_selbergWeights_le_one (d : ℕ) : |selbergWeights s d| ≤ 1 := by
  by_cases hdS : d ∈ selbergDivs s
  · rcases (mem_selbergDivs_iff s).mp hdS with ⟨hdP, hd_le⟩
    unfold selbergWeights
    simp only [hdS, ↓reduceIte]
    have hd_sq : Squarefree d := BoundingSieve.squarefree_of_dvd_prodPrimes hdP
    have hμ_abs : |(μ d : ℝ)| = 1 := by
      have := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd_sq
      exact_mod_cast this
    have hG_pos : 0 < selbergG s := selbergG_pos s
    have hnu_pos : 0 < s.nu d := BoundingSieve.nu_pos_of_dvd_prodPrimes hdP
    have hsum_nonneg : 0 ≤ ∑ m ∈ (selbergDivs s).filter (fun m => d ∣ m), s.selbergTerms m :=
      Finset.sum_nonneg fun m hm =>
        (BoundingSieve.selbergTerms_pos ((mem_selbergDivs_iff s).mp (Finset.mem_filter.mp hm).1).1).le
    rw [abs_mul, abs_div, hμ_abs, abs_of_pos (mul_pos hG_pos hnu_pos), abs_of_nonneg hsum_nonneg]
    have hbound : (s.nu d)⁻¹ *
        (∑ m ∈ (selbergDivs s).filter (fun m => d ∣ m), s.selbergTerms m) ≤ selbergG s := by
      have hd0 : d ≠ 0 := hd_sq.ne_zero
      let R := (s.prodPrimes / d).divisors.filter (fun r => ((d * r : ℕ) : ℝ) ≤ s.level)
      have hcop_Pd : Nat.Coprime d (s.prodPrimes / d) :=
        Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdP).symm ▸ s.prodPrimes_squarefree)
      have hreindex : (∑ m ∈ (selbergDivs s).filter (fun m => d ∣ m), s.selbergTerms m) =
          s.selbergTerms d * ∑ r ∈ R, s.selbergTerms r := by
        rw [Finset.mul_sum]
        refine (Finset.sum_bij (fun r _ => d * r) ?_ ?_ ?_ ?_).symm
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hr_div, hdr_le⟩
          rw [Nat.mem_divisors] at hr_div
          rw [Finset.mem_filter, mem_selbergDivs_iff]
          refine ⟨⟨?_, hdr_le⟩, dvd_mul_right d r⟩
          have h1 := Nat.mul_dvd_mul_left d hr_div.1
          rwa [Nat.mul_div_cancel' hdP] at h1
        · intro r₁ _ r₂ _ heq
          exact mul_left_cancel₀ hd0 heq
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmS, hdm⟩
          rcases (mem_selbergDivs_iff s).mp hmS with ⟨hmP, hm_le⟩
          refine ⟨m / d, ?_, Nat.mul_div_cancel' hdm⟩
          rw [Finset.mem_filter, Nat.mem_divisors]
          have hPd0 : s.prodPrimes / d ≠ 0 := by
            intro h
            have : s.prodPrimes = d * (s.prodPrimes / d) := (Nat.mul_div_cancel' hdP).symm
            rw [h, mul_zero] at this; exact BoundingSieve.prodPrimes_ne_zero this
          refine ⟨⟨?_, hPd0⟩, by rwa [Nat.mul_div_cancel' hdm]⟩
          have h1 : d * (m / d) ∣ d * (s.prodPrimes / d) := by
            rw [Nat.mul_div_cancel' hdm, Nat.mul_div_cancel' hdP]; exact hmP
          exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd0)).mp h1
        · intro r hr
          have hr_dvd : r ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
          have hcop_dr : Nat.Coprime d r := hcop_Pd.coprime_dvd_right hr_dvd
          exact (BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_dr).symm
      rw [hreindex, ← mul_assoc, mul_comm (s.nu d)⁻¹,
        ← BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
      rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd BoundingSieve.prodPrimes_ne_zero hdP,
        Finset.sum_mul_sum, ← Finset.sum_product']
      refine real_sum_le_sum_of_injOn (fun x => x.1 * x.2) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_product.mp hx with ⟨ht, hr⟩
        rcases Finset.mem_filter.mp hr with ⟨hr_div, hdr_le⟩
        have ht_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors ht
        have hr_dvd : x.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors hr_div
        have hmul_dvd : x.1 * x.2 ∣ s.prodPrimes := by
          have := Nat.mul_dvd_mul ht_dvd hr_dvd
          rwa [Nat.mul_div_cancel' hdP] at this
        have htr_le : ((x.1 * x.2 : ℕ) : ℝ) ≤ s.level := by
          have h1 : x.1 * x.2 ≤ d * x.2 := Nat.mul_le_mul_right x.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) ht_dvd)
          exact le_trans (Nat.cast_le.mpr h1) hdr_le
        exact (mem_selbergDivs_iff s).mpr ⟨hmul_dvd, htr_le⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases Finset.mem_product.mp hx₁ with ⟨ht₁, hr₁⟩
        rcases Finset.mem_product.mp hx₂ with ⟨ht₂, hr₂⟩
        have ht1_dvd : x₁.1 ∣ d := Nat.dvd_of_mem_divisors ht₁
        have ht2_dvd : x₂.1 ∣ d := Nat.dvd_of_mem_divisors ht₂
        have hr1_cop : Nat.Coprime d x₁.2 :=
          hcop_Pd.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₁).1)
        have hr2_cop : Nat.Coprime d x₂.2 :=
          hcop_Pd.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₂).1)
        have hfst : x₁.1 = x₂.1 := by
          have h1 : Nat.gcd (x₁.1 * x₁.2) d = x₁.1 := by
            rw [hr1_cop.symm.gcd_mul_right_cancel, Nat.gcd_eq_left ht1_dvd]
          have h2 : Nat.gcd (x₂.1 * x₂.2) d = x₂.1 := by
            rw [hr2_cop.symm.gcd_mul_right_cancel, Nat.gcd_eq_left ht2_dvd]
          rw [← h1, ← h2, heq]
        have ht1_ne : x₁.1 ≠ 0 := ne_zero_of_dvd_ne_zero hd0 ht1_dvd
        have hsnd : x₁.2 = x₂.2 := mul_left_cancel₀ ht1_ne (hfst ▸ heq)
        exact Prod.ext hfst hsnd
      · intro x hx
        rcases Finset.mem_product.mp hx with ⟨ht, hr⟩
        have ht_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors ht
        have hr_dvd : x.2 ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
        have hcop : Nat.Coprime x.1 x.2 := (hcop_Pd.coprime_dvd_left ht_dvd).coprime_dvd_right hr_dvd
        rw [BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hcop]
      · intro l hl
        exact (BoundingSieve.selbergTerms_pos ((mem_selbergDivs_iff s).mp hl).1).le
    calc 1 / (selbergG s * s.nu d) *
            ∑ m ∈ (selbergDivs s).filter (fun m => d ∣ m), s.selbergTerms m
        = (selbergG s)⁻¹ * ((s.nu d)⁻¹ *
            ∑ m ∈ (selbergDivs s).filter (fun m => d ∣ m), s.selbergTerms m) := by
          field_simp
      _ ≤ (selbergG s)⁻¹ * selbergG s := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hG_pos.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hG_pos)
  · rw [selbergWeights_eq_zero_of_notMem s hdS, abs_zero]; exact zero_le_one

/-- **Master Selberg Sieve Upper Bound (`selberg_sieve_upper_bound`):**
For any `s : SelbergSieve` and any nonnegative remainder bound `η : ℕ → ℝ` satisfying
`|s.rem (Nat.lcm d₁ d₂)| ≤ η d₁ * η d₂` for all `d₁, d₂ ∈ selbergDivs s`,
we have
`s.siftedSum ≤ s.totalMass / selbergG s + (∑ d ∈ selbergDivs s, η d) ^ 2`. -/
theorem selberg_sieve_upper_bound (η : ℕ → ℝ)
    (hrem : ∀ d₁ ∈ selbergDivs s, ∀ d₂ ∈ selbergDivs s,
      |s.rem (Nat.lcm d₁ d₂)| ≤ η d₁ * η d₂) :
    s.siftedSum ≤ s.totalMass / selbergG s + (∑ d ∈ selbergDivs s, η d) ^ 2 := by
  set w := selbergWeights s
  have hup := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := s.toBoundingSieve)
    (BoundingSieve.lambdaSquared w) (BoundingSieve.upperMoebius_lambdaSquared w (selbergWeights_one s))
  rw [selbergWeights_mainSum s, ← div_eq_mul_inv] at hup
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤ (∑ d ∈ selbergDivs s, η d) ^ 2 := by
    unfold BoundingSieve.errSum BoundingSieve.lambdaSquared
    have hstep1 : (∑ d ∈ s.prodPrimes.divisors,
          |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| *
            |s.rem d|) ≤
        ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero hdP
      have htri : |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| ≤
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d1 _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d2 _ => ?_)
        split_ifs
        · rw [abs_mul]
        · simp
      have hmul := mul_le_mul_of_nonneg_right htri (abs_nonneg (s.rem d))
      refine hmul.trans (le_of_eq ?_)
      simp_rw [Finset.sum_mul]
      have hsub : d.divisors ⊆ s.prodPrimes.divisors :=
        Nat.divisors_subset_of_dvd BoundingSieve.prodPrimes_ne_zero hdP
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun d2 _ => ?_
          split_ifs <;> ring
        · intro d2 _ hd2_not
          split_ifs with hlcm
          · exfalso; apply hd2_not
            rw [Nat.mem_divisors]
            exact ⟨hlcm ▸ Nat.dvd_lcm_right d1 d2, hd0⟩
          · simp
      · intro d1 _ hd1_not
        refine Finset.sum_eq_zero fun d2 _ => ?_
        split_ifs with hlcm
        · exfalso; apply hd1_not
          rw [Nat.mem_divisors]
          exact ⟨hlcm ▸ Nat.dvd_lcm_left d1 d2, hd0⟩
        · simp
    refine hstep1.trans ?_
    have hswap : (∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0) =
        ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
          |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d1 hd1 => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d2 hd2 => ?_
      have hlcm_mem : Nat.lcm d1 d2 ∈ s.prodPrimes.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd2),
          BoundingSieve.prodPrimes_ne_zero⟩
      rw [Finset.sum_ite_eq' _ _ (fun d => |w d1| * |w d2| * |s.rem d|)]
      simp [hlcm_mem]
    rw [hswap, sq, Finset.sum_mul_sum]
    unfold selbergDivs
    simp_rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun d1 hd1 => ?_
    have hd1P : d1 ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd1
    by_cases h1 : (d1 : ℝ) ≤ s.level
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_le_sum fun d2 hd2 => ?_
      have hd2P : d2 ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd2
      by_cases h2 : (d2 : ℝ) ≤ s.level
      · simp only [h2, ↓reduceIte]
        have hd1S : d1 ∈ selbergDivs s := (mem_selbergDivs_iff s).mpr ⟨hd1P, h1⟩
        have hd2S : d2 ∈ selbergDivs s := (mem_selbergDivs_iff s).mpr ⟨hd2P, h2⟩
        have hw1 : |w d1| ≤ 1 := abs_selbergWeights_le_one s d1
        have hw2 : |w d2| ≤ 1 := abs_selbergWeights_le_one s d2
        have hmul_w : |w d1| * |w d2| ≤ 1 := by
          calc |w d1| * |w d2| ≤ 1 * 1 := mul_le_mul hw1 hw2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)|
            ≤ 1 * |s.rem (Nat.lcm d1 d2)| := mul_le_mul_of_nonneg_right hmul_w (abs_nonneg _)
          _ = |s.rem (Nat.lcm d1 d2)| := one_mul _
          _ ≤ η d1 * η d2 := hrem d1 hd1S d2 hd2S
      · simp only [h2, ↓reduceIte]
        have hnot2 : d2 ∉ selbergDivs s := by simp [mem_selbergDivs_iff, h2]
        dsimp only [w]
        rw [selbergWeights_eq_zero_of_notMem s hnot2, abs_zero, mul_zero, zero_mul]
    · simp only [h1, ↓reduceIte]
      have hnot1 : d1 ∉ selbergDivs s := by simp [mem_selbergDivs_iff, h1]
      have hzero : ∑ d2 ∈ s.prodPrimes.divisors, |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)| = 0 := by
        refine Finset.sum_eq_zero fun d2 _ => ?_
        dsimp only [w]
        rw [selbergWeights_eq_zero_of_notMem s hnot1, abs_zero, zero_mul, zero_mul]
      rw [hzero]
  linarith

end SelbergUpperBound

/-! ### 2. Elementary Mertens Bounds via Chebyshev's `θ(x) ≤ (log 4) x` -/

section ElementaryMertens

/-- Elementary Stirling upper bound: `log (N!) ≤ N * log N - N + log N + 1` for `N ≥ 1`. -/
lemma log_factorial_le {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N ! : ℝ) ≤ (N : ℝ) * Real.log N - (N : ℝ) + Real.log N + 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · simp
    · have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hfac : Real.log (((m + 2)! : ℕ) : ℝ) =
          Real.log ((m + 2 : ℕ) : ℝ) + Real.log (((m + 1)! : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (ne_of_gt hm2_pos) (by positivity)]
      have hlog_step : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) *
          (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) := by
        have hratio := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm2_pos)
        rw [Real.log_div (ne_of_gt hm1_pos) (ne_of_gt hm2_pos)] at hratio
        have hsub : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -(((m + 2 : ℕ) : ℝ)⁻¹) := by
          push_cast; field_simp; ring
        rw [hsub] at hratio
        have h1 : ((m + 2 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hm2_pos.le
        rwa [mul_inv_cancel₀ (ne_of_gt hm2_pos)] at h2
      rw [hfac]
      have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hexpand : ((m + 2 : ℕ) : ℝ) * (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) =
          ((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) -
          ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        rw [hcast]; ring
      change Real.log ((m + 2 : ℕ) : ℝ) + Real.log (((m + 1)! : ℕ) : ℝ) ≤
          ((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) +
          Real.log ((m + 2 : ℕ) : ℝ) + 1
      linarith

/-- For every prime `p` and `N : ℕ`, `N / p ≤ (N!).factorization p`. -/
lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ (N !).factorization p := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply]
    by_cases hdvd : p ∣ n + 1
    · have hdiv : (n + 1) / p = n / p + 1 := by
        rcases hdvd with ⟨k, hk⟩
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk; omega
        have h1 : (n + 1) / p = k := by rw [hk, Nat.mul_div_cancel_left k hp.pos]
        have h2 : n / p = k - 1 := by
          have hn : n = p * (k - 1) + (p - 1) := by
            have : p * k = p * (k - 1) + p := by
              calc p * k = p * ((k - 1) + 1) := by congr 1; omega
                _ = p * (k - 1) + p := by ring
            have := hp.pos; omega
          rw [hn, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega), add_zero]
        omega
      have hfac1 : 1 ≤ (n + 1).factorization p :=
        (hp.dvd_iff_one_le_factorization (Nat.succ_ne_zero n)).mp hdvd
      rw [Nat.succ_eq_add_one]
      omega
    · have hdiv : (n + 1) / p = n / p := by
        have hmod : (n + 1) % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
        have h1 := Nat.div_add_mod (n + 1) p
        have h2 := Nat.div_add_mod n p
        have hlt1 := Nat.mod_lt (n + 1) hp.pos
        have hlt2 := Nat.mod_lt n hp.pos
        have hstep : (n + 1) % p = n % p + 1 := by
          have : (n + 1) % p = (n % p + 1) % p := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt hp.one_lt]
          by_cases hlt : n % p + 1 < p
          · rw [this, Nat.mod_eq_of_lt hlt]
          · have heq : n % p + 1 = p := by omega
            rw [this, heq, Nat.mod_self] at hmod
            exact absurd rfl hmod
        nlinarith
      rw [Nat.succ_eq_add_one]
      omega

/-- Mertens' first-theorem upper bound:
`∑_{p ≤ N} log p / p ≤ log N + (log 4 - 1) + (log N + 1) / N` for every `N ≥ 1`. -/
lemma sum_log_div_prime_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ) ≤
      Real.log N + (Real.log 4 - 1) + (Real.log N + 1) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog_fac : ∑ p ∈ Nat.primesLE N, (((N !).factorization p : ℕ) : ℝ) * Real.log p ≤
      Real.log (N ! : ℝ) := by
    have hprod_dvd : (∏ p ∈ Nat.primesLE N, p ^ ((N !).factorization p)) ∣ N ! := by
      have hsub : (Nat.primesLE N) ⊆ (N !).primeFactors := by
        intro p hp
        have hpp := Nat.prime_of_mem_primesLE hp
        have hle := Nat.le_of_mem_primesLE hp
        exact Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_factorial.mpr hle, Nat.factorial_ne_zero N⟩
      have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ ((N !).factorization p)) hsub
      rwa [← Nat.prod_factorization_eq_prod_primeFactors,
        Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero N)] at h1
    have hprod_pos : 0 < ∏ p ∈ Nat.primesLE N, p ^ ((N !).factorization p) :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
    have hle_nat : (∏ p ∈ Nat.primesLE N, p ^ ((N !).factorization p)) ≤ N ! :=
      Nat.le_of_dvd (Nat.factorial_pos N) hprod_dvd
    have hle_real : ((∏ p ∈ Nat.primesLE N, p ^ ((N !).factorization p) : ℕ) : ℝ) ≤ (N ! : ℝ) :=
      Nat.cast_le.mpr hle_nat
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hprod_pos) hle_real
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (Nat.prime_of_mem_primesLE hp).pos; positivity)] at hlog
    simpa [Real.log_pow] using hlog
  have hlower : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) - Chebyshev.theta N ≤
      ∑ p ∈ Nat.primesLE N, (((N !).factorization p : ℕ) : ℝ) * Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hdiv_ge : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have h1 : N < (N / p + 1) * p := by
        have := Nat.div_add_mod N p
        have := Nat.mod_lt N hpp.pos
        nlinarith
      have h2 : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    have hfac_ge : ((N / p : ℕ) : ℝ) ≤ (((N !).factorization p : ℕ) : ℝ) :=
      Nat.cast_le.mpr (div_le_factorization_factorial hpp N)
    calc (N : ℝ) * (Real.log p / (p : ℝ)) - Real.log p
        = ((N : ℝ) / (p : ℝ) - 1) * Real.log p := by ring
      _ ≤ (((N !).factorization p : ℕ) : ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_right (le_trans hdiv_ge hfac_ge) hlog_nn
  have htheta : Chebyshev.theta N ≤ Real.log 4 * (N : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
  have hfac := log_factorial_le hN
  have hcomb : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) ≤
      (N : ℝ) * (Real.log N + (Real.log 4 - 1) + (Real.log N + 1) / (N : ℝ)) := by
    have h1 : (N : ℝ) * (Real.log N + (Real.log 4 - 1) + (Real.log N + 1) / (N : ℝ)) =
        (N : ℝ) * Real.log N - (N : ℝ) + Real.log N + 1 + Real.log 4 * (N : ℝ) := by
      field_simp; ring
    linarith
  exact le_of_mul_le_mul_left hcomb hN_pos

/-- Helper: concrete numerical lower bound on `log p` from `2^a < p^b`. -/
lemma log_gt_mul_log_two {p a b : ℕ} (hb : 0 < b) (h : 2 ^ a < p ^ b) :
    ((a : ℝ) / (b : ℝ)) * Real.log 2 < Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    by_contra h0
    have hp0 : p = 0 := by
      have : (p : ℝ) ≤ 0 := not_lt.mp h0
      have : p ≤ 0 := by exact_mod_cast this
      omega
    subst hp0
    rw [zero_pow (Nat.ne_of_gt hb)] at h
    exact absurd h (not_lt_of_ge (Nat.zero_le _))
  have hreal : ((2 : ℝ) ^ a) < ((p : ℝ) ^ b) := by exact_mod_cast h
  have hlog := Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_mul_eq_mul_div, div_lt_iff₀ hb_pos]
  linarith

lemma primesLE_19_eq : Nat.primesLE 19 = {2, 3, 5, 7, 11, 13, 17, 19} := by decide

/-- Concrete lower bound `2.03 ≤ ∑_{p ≤ 19} log p / p`. -/
lemma sum_log_div_prime_19 :
    (2.03 : ℝ) ≤ ∑ p ∈ Nat.primesLE 19, Real.log p / (p : ℝ) := by
  rw [primesLE_19_eq]
  have hsum : ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), Real.log p / (p : ℝ) =
      Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 +
      Real.log 11 / 11 + Real.log 13 / 13 + Real.log 17 / 17 + Real.log 19 / 19 := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_ofNat]
    ring
  rw [hsum]
  have hlog2 : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3 : (11 / 7 : ℝ) * Real.log 2 < Real.log 3 := by
    simpa using log_gt_mul_log_two (p := 3) (a := 11) (b := 7) (by decide) (by decide)
  have h5 : (23 / 10 : ℝ) * Real.log 2 < Real.log 5 := by
    simpa using log_gt_mul_log_two (p := 5) (a := 23) (b := 10) (by decide) (by decide)
  have h7 : (14 / 5 : ℝ) * Real.log 2 < Real.log 7 := by
    simpa using log_gt_mul_log_two (p := 7) (a := 14) (b := 5) (by decide) (by decide)
  have h11 : (17 / 5 : ℝ) * Real.log 2 < Real.log 11 := by
    simpa using log_gt_mul_log_two (p := 11) (a := 17) (b := 5) (by decide) (by decide)
  have h13 : (11 / 3 : ℝ) * Real.log 2 < Real.log 13 := by
    simpa using log_gt_mul_log_two (p := 13) (a := 11) (b := 3) (by decide) (by decide)
  have h17 : (4 : ℝ) * Real.log 2 < Real.log 17 := by
    simpa using log_gt_mul_log_two (p := 17) (a := 4) (b := 1) (by decide) (by decide)
  have h19 : (21 / 5 : ℝ) * Real.log 2 < Real.log 19 := by
    simpa using log_gt_mul_log_two (p := 19) (a := 21) (b := 5) (by decide) (by decide)
  norm_num at h3 h5 h7 h11 h13 h17 h19 ⊢
  linarith

/-- Upper bound `Real.log 19 < 3.005` and lower bound `2.91 < Real.log 19`. -/
lemma log_19_bounds : (2.91 : ℝ) < Real.log 19 ∧ Real.log 19 < 3.005 := by
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
  constructor
  · have h19 : (21 / 5 : ℝ) * Real.log 2 < Real.log 19 := by
      simpa using log_gt_mul_log_two (p := 19) (a := 21) (b := 5) (by decide) (by decide)
    linarith
  · have hlt : (19 : ℝ) ^ 3 < (2 : ℝ) ^ 13 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    linarith

lemma prod_inv_one_sub_19_le :
    ∏ p ∈ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹ ≤ 5.8472 := by
  rw [primesLE_19_eq]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_ofNat]
  norm_num

/-- For every `k ≥ 19`, `S(k) - S(19) ≤ log k - 1.43`, where `S(k) = ∑_{p ≤ k} log p / p`. -/
lemma sum_log_div_prime_tail_le {k : ℕ} (hk : 19 ≤ k) :
    (∑ p ∈ Nat.primesLE k, Real.log p / (p : ℝ)) -
      (∑ p ∈ Nat.primesLE 19, Real.log p / (p : ℝ)) ≤ Real.log k - 1.43 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge19 : (19 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 := sum_log_div_prime_le (N := k) (by omega)
  have h19 := sum_log_div_prime_19
  have hlog4 : Real.log 4 < 1.3863 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hratio : (Real.log k + 1) / (k : ℝ) ≤ (Real.log 19 + 1) / 19 := by
    have hlog_step := Real.log_le_sub_one_of_pos (div_pos hk_pos (by norm_num : (0 : ℝ) < 19))
    rw [Real.log_div (ne_of_gt hk_pos) (by norm_num)] at hlog_step
    have hnum : Real.log k + 1 ≤ Real.log 19 + (k : ℝ) / 19 := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hk_pos.le
    have h19_le : Real.log 19 / (k : ℝ) ≤ Real.log 19 / 19 :=
      div_le_div_of_nonneg_left (by linarith [log_19_bounds.1]) (by norm_num) hk_ge19
    have hsimp : (Real.log 19 + (k : ℝ) / 19) / (k : ℝ) = Real.log 19 / (k : ℝ) + 1 / 19 := by
      field_simp
    linarith
  have h19_hi : (Real.log 19 + 1) / 19 < 0.211 := by linarith [log_19_bounds.2]
  linarith

/-- Discrete Abel summation upper bound on `∑_{19 < p ≤ N} 1 / p` for `N ≥ 19`. -/
lemma sum_inv_prime_gt_19_le {N : ℕ} (hN : 19 ≤ N) :
    ∑ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log N) - Real.log (Real.log 19) + 1 - 1.43 / Real.log 19 := by
  let S : ℕ → ℝ := fun k =>
    (∑ p ∈ Nat.primesLE k, Real.log p / (p : ℝ)) - (∑ p ∈ Nat.primesLE 19, Real.log p / (p : ℝ))
  have hS19 : S 19 = 0 := sub_self _
  have hS_step : ∀ k ≥ 19,
      S (k + 1) - S k = if (k + 1).Prime then Real.log (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) else 0 := by
    intro k hk
    dsimp only [S]
    have hprimes : Nat.primesLE (k + 1) =
        if (k + 1).Prime then insert (k + 1) (Nat.primesLE k) else Nat.primesLE k := by
      ext x
      split_ifs with hp
      · simp only [Finset.mem_insert, Nat.mem_primesLE]
        constructor
        · rintro ⟨hle, hx⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨by omega, hx⟩
        · rintro (rfl | ⟨hle, hx⟩)
          · exact ⟨le_refl _, hp⟩
          · exact ⟨by omega, hx⟩
      · simp only [Nat.mem_primesLE]
        constructor
        · rintro ⟨hle, hx⟩
          have hne : x ≠ k + 1 := fun h => hp (h ▸ hx)
          exact ⟨by omega, hx⟩
        · rintro ⟨hle, hx⟩; exact ⟨by omega, hx⟩
    rw [hprimes]
    split_ifs with hp
    · have hnot : k + 1 ∉ Nat.primesLE k := by
        intro h; have := Nat.le_of_mem_primesLE h; omega
      rw [Finset.sum_insert hnot]; ring
    · ring
  have habel : ∀ M : ℕ, 19 ≤ M →
      ∑ p ∈ Nat.primesLE M \ Nat.primesLE 19, (1 : ℝ) / (p : ℝ) =
      S M / Real.log M +
      ∑ k ∈ Finset.Ico 19 M, S k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp [hS19]
    | succ m hm ih =>
      have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hlogm1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
      have hIco : Finset.Ico 19 (m + 1) = insert m (Finset.Ico 19 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hsplit : Nat.primesLE (m + 1) \ Nat.primesLE 19 =
          if (m + 1).Prime then insert (m + 1) (Nat.primesLE m \ Nat.primesLE 19)
          else Nat.primesLE m \ Nat.primesLE 19 := by
        ext x
        split_ifs with hp
        · simp only [Finset.mem_insert, Finset.mem_sdiff, Nat.mem_primesLE]
          constructor
          · rintro ⟨⟨hle, hx⟩, hnot⟩
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨by omega, hx⟩, hnot⟩
          · rintro (rfl | ⟨⟨hle, hx⟩, hnot⟩)
            · exact ⟨⟨le_refl _, hp⟩, fun h => by omega⟩
            · exact ⟨⟨by omega, hx⟩, hnot⟩
        · simp only [Finset.mem_sdiff, Nat.mem_primesLE]
          constructor
          · rintro ⟨⟨hle, hx⟩, hnot⟩
            have hne : x ≠ m + 1 := fun h => hp (h ▸ hx)
            exact ⟨⟨by omega, hx⟩, hnot⟩
          · rintro ⟨⟨hle, hx⟩, hnot⟩; exact ⟨⟨by omega, hx⟩, hnot⟩
      rw [hsplit]
      have hstep := hS_step m hm
      split_ifs with hp
      · have hnot : m + 1 ∉ Nat.primesLE m \ Nat.primesLE 19 := by
          intro h; have := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp h).1; omega
        rw [Finset.sum_insert hnot, ih]
        simp only [hp, ↓reduceIte] at hstep
        have hSm1 : S (m + 1) = S m + Real.log (m + 1 : ℕ) / ((m + 1 : ℕ) : ℝ) := by linarith
        rw [hSm1]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hlm_ne : Real.log (m : ℝ) ≠ 0 := ne_of_gt hlogm_pos
        have hlm1_ne : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hlogm1_pos
        field_simp
        ring
      · rw [ih]
        simp only [hp, ↓reduceIte] at hstep
        have hSm1 : S (m + 1) = S m := by linarith
        rw [hSm1]; ring
  rw [habel N hN]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog19_pos : 0 < Real.log (19 : ℝ) := by linarith [log_19_bounds.1]
  have hmain : S N / Real.log N +
      ∑ k ∈ Finset.Ico 19 N, S k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤
      (Real.log N - 1.43) / Real.log N +
      ∑ k ∈ Finset.Ico 19 N, (Real.log k - 1.43) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
    refine add_le_add (div_le_div_of_nonneg_right (sum_log_div_prime_tail_le hN) hlogN_pos.le) ?_
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hdiff_nn : 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
      rw [sub_nonneg]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      exact one_div_le_one_div_of_le hlogk_pos
        (Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k))
    exact mul_le_mul_of_nonneg_right (sum_log_div_prime_tail_le hk.1) hdiff_nn
  refine hmain.trans ?_
  have hsplit_sum : ∑ k ∈ Finset.Ico 19 N,
        (Real.log k - 1.43) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
      (∑ k ∈ Finset.Ico 19 N, (1 - Real.log k / Real.log (k + 1 : ℕ))) -
      1.43 * ∑ k ∈ Finset.Ico 19 N, (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hlk_ne : Real.log (k : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
    have hlk1_ne : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1)))
    field_simp
  have htelesc1 : ∑ k ∈ Finset.Ico 19 N, (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
      1 / Real.log 19 - 1 / Real.log N := by
    clear hmain hsplit_sum habel hS_step hS19 S hlogN_pos hlog19_pos
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIco : Finset.Ico 19 (m + 1) = insert m (Finset.Ico 19 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]; ring
  have htelesc2 : ∑ k ∈ Finset.Ico 19 N, (1 - Real.log k / Real.log (k + 1 : ℕ)) ≤
      Real.log (Real.log N) - Real.log (Real.log 19) := by
    have hterm : ∀ k ∈ Finset.Ico 19 N,
        1 - Real.log k / Real.log (k + 1 : ℕ) ≤
        Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have h := Real.log_le_sub_one_of_pos (div_pos hlk_pos hlk1_pos)
      rw [Real.log_div (ne_of_gt hlk_pos) (ne_of_gt hlk1_pos)] at h
      linarith
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    clear hterm hmain hsplit_sum htelesc1 habel hS_step hS19 S hlogN_pos hlog19_pos
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIco : Finset.Ico 19 (m + 1) = insert m (Finset.Ico 19 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]; ring
  rw [hsplit_sum, htelesc1]
  have h1 : (Real.log N - 1.43) / Real.log N = 1 - 1.43 / Real.log N := by
    have := ne_of_gt hlogN_pos; field_simp
  rw [h1]
  have h2 : 1.43 * (1 / Real.log 19 - 1 / Real.log N) = 1.43 / Real.log 19 - 1.43 / Real.log N := by ring
  linarith

/-- Helper: `exp x ≤ (1 - x)⁻¹` for `x < 1` (from `add_one_le_exp (-x)`). -/
lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  rw [Real.exp_neg] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos x))] at h2
  rw [← one_div, le_div_iff₀ hpos]
  linarith

/-- **Mertens Product Upper Bound (`mertens_inv_prod_le`):**
For every `N ≥ 19`,
`∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹ ≤ 3.8 * Real.log N`. -/
theorem mertens_inv_prod_le {N : ℕ} (hN : 19 ≤ N) :
    ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹ ≤ 3.8 * Real.log N := by
  have hsub : Nat.primesLE 19 ⊆ Nat.primesLE N := fun p hp =>
    Nat.mem_primesLE.mpr ⟨le_trans (Nat.le_of_mem_primesLE hp) hN, Nat.prime_of_mem_primesLE hp⟩
  rw [← Finset.prod_sdiff hsub]
  have hsmall := prod_inv_one_sub_19_le
  have htail_log : ∏ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹ ≤
      Real.exp ((∑ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 : ℝ) / (p : ℝ)) + 1 / 19) := by
    have hfactor : ∀ p ∈ Nat.primesLE N \ Nat.primesLE 19,
        (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        linarith
      have heq : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by field_simp; ring
      rw [heq]
      have h1 : 1 + 1 / ((p : ℝ) - 1) ≤ Real.exp (1 / ((p : ℝ) - 1)) := by
        linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
      have h2 : 1 / ((p : ℝ) - 1) = (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp; ring
      rwa [← h2]
    have hprod_le : ∏ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹ ≤
        ∏ p ∈ Nat.primesLE N \ Nat.primesLE 19,
          Real.exp ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      refine real_prod_le_prod (fun p hp => ?_) hfactor
      have hpp := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      exact inv_nonneg.mpr (by linarith)
    rw [← Real.exp_sum, Finset.sum_add_distrib] at hprod_le
    have htail_sq : ∑ p ∈ Nat.primesLE N \ Nat.primesLE 19,
        (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 19 := by
      by_cases hN20 : 20 ≤ N
      · have hsub_ico : Nat.primesLE N \ Nat.primesLE 19 ⊆ Finset.Ico 20 (N + 1) := by
          intro p hp
          rcases Finset.mem_sdiff.mp hp with ⟨hpN, hp19⟩
          have hpp := Nat.prime_of_mem_primesLE hpN
          have hle := Nat.le_of_mem_primesLE hpN
          have hgt : 19 < p := by
            by_contra h
            exact hp19 (Nat.mem_primesLE.mpr ⟨by omega, hpp⟩)
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hle1 : (∑ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
            ∑ m ∈ Finset.Ico 20 (N + 1), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun m hm _ => ?_
          have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
          have hpos1 : (0 : ℝ) < (m : ℝ) := by linarith
          have hpos2 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
          positivity
        have htel := sum_inv_mul_sub_one_Ico (a := 20) (b := N) (by omega) hN20
        have h19eq : ((20 - 1 : ℕ) : ℝ) = 19 := by norm_num
        rw [h19eq] at htel
        have hN_inv : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith
      · have hN19 : N = 19 := by omega
        subst hN19; simp
    exact hprod_le.trans (Real.exp_le_exp.mpr (by linarith))
  have hsum_inv := sum_inv_prime_gt_19_le hN
  have hconst_exp : 1 - 1.43 / Real.log 19 + 1 / 19 ≤ 0.577 := by
    have h19_hi : Real.log 19 < 3.005 := log_19_bounds.2
    have h19_pos : 0 < Real.log 19 := by linarith [log_19_bounds.1]
    have hdiv : 1.43 / 3.005 ≤ 1.43 / Real.log 19 :=
      div_le_div_of_nonneg_left (by norm_num) h19_pos h19_hi.le
    linarith
  have hexp_bound : Real.exp (0.577 : ℝ) ≤ 1.875 := by
    have h4 : Real.exp (0.577 : ℝ) = (Real.exp (0.577 / 4)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h4]
    have hstep : Real.exp (0.577 / 4) ≤ (1 - 0.577 / 4)⁻¹ := exp_le_inv_one_sub (by norm_num)
    calc (Real.exp (0.577 / 4)) ^ 4
        ≤ ((1 - 0.577 / 4)⁻¹) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 4
      _ ≤ 1.875 := by norm_num
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog19_pos : 0 < Real.log (19 : ℝ) := by linarith [log_19_bounds.1]
  have htail_final : ∏ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹ ≤
      1.875 * (Real.log N / Real.log 19) := by
    calc ∏ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹
        ≤ Real.exp ((∑ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 : ℝ) / (p : ℝ)) + 1 / 19) := htail_log
      _ ≤ Real.exp (Real.log (Real.log N) - Real.log (Real.log 19) + 0.577) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (Real.log N) - Real.log (Real.log 19)) * Real.exp 0.577 :=
          Real.exp_add _ _
      _ = (Real.log N / Real.log 19) * Real.exp 0.577 := by
          rw [Real.exp_sub, Real.exp_log hlogN_pos, Real.exp_log hlog19_pos]
      _ ≤ (Real.log N / Real.log 19) * 1.875 :=
          mul_le_mul_of_nonneg_left hexp_bound (div_nonneg hlogN_pos.le hlog19_pos.le)
      _ = 1.875 * (Real.log N / Real.log 19) := by ring
  have hsmall_nn : 0 ≤ ∏ p ∈ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹ := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    exact inv_nonneg.mpr (by linarith)
  have hprod_comb :
      (∏ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹) *
        (∏ p ∈ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹) ≤
      (1.875 * (Real.log N / Real.log 19)) * 5.8472 :=
    mul_le_mul htail_final hsmall hsmall_nn (by positivity)
  have hratio_const : 1.875 * 5.8472 / Real.log 19 ≤ 3.8 := by
    rw [div_le_iff₀ hlog19_pos]
    linarith [log_19_bounds.1]
  calc (∏ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹) *
          (∏ p ∈ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹)
      ≤ (1.875 * (Real.log N / Real.log 19)) * 5.8472 := hprod_comb
    _ = (1.875 * 5.8472 / Real.log 19) * Real.log N := by ring
    _ ≤ 3.8 * Real.log N := mul_le_mul_of_nonneg_right hratio_const hlogN_pos.le

/-- **Mertens Remainder Product Bound (`prod_one_add_k_div_prime_le`):**
For every `N ≥ 2` and `k : ℕ`,
`∏ p ∈ Nat.primesLE N, (1 + (k : ℝ) / p) ≤ (20 * Real.log N) ^ k`. -/
theorem prod_one_add_k_div_prime_le {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ∏ p ∈ Nat.primesLE N, (1 + (k : ℝ) / (p : ℝ)) ≤ (20 * Real.log N) ^ k := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hexp_sum : Real.exp (∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ)) ≤ 20 * Real.log N := by
    have hstep : Real.exp (∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ)) ≤
        ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [Real.exp_sum]
      refine real_prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
      have hpp := Nat.prime_of_mem_primesLE hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      rw [one_div]
      exact exp_le_inv_one_sub (by rw [inv_lt_one_iff₀]; right; linarith)
    refine hstep.trans ?_
    by_cases h19 : 19 ≤ N
    · exact (mertens_inv_prod_le h19).trans (by linarith)
    · have hsub : Nat.primesLE N ⊆ Nat.primesLE 19 := fun p hp =>
        Nat.mem_primesLE.mpr ⟨by have := Nat.le_of_mem_primesLE hp; omega, Nat.prime_of_mem_primesLE hp⟩
      have hle1 : ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹ ≤
          ∏ p ∈ Nat.primesLE 19, (1 - (p : ℝ)⁻¹)⁻¹ := by
        refine real_prod_le_prod_of_subset hsub (fun p hp => ?_) (fun p hp _ => ?_)
        · have hpp := Nat.prime_of_mem_primesLE hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
          have : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
          exact inv_nonneg.mpr (by linarith)
        · have hpp := Nat.prime_of_mem_primesLE hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
          have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
            have : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
            linarith
          rw [one_le_inv₀ hpos]
          have : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
          linarith
      have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN)
      linarith [prod_inv_one_sub_19_le, Real.log_two_gt_d9]
  calc ∏ p ∈ Nat.primesLE N, (1 + (k : ℝ) / (p : ℝ))
      ≤ ∏ p ∈ Nat.primesLE N, Real.exp ((k : ℝ) / (p : ℝ)) := by
        refine real_prod_le_prod (fun p _ => by positivity) fun p _ => ?_
        linarith [Real.add_one_le_exp ((k : ℝ) / (p : ℝ))]
    _ = Real.exp (∑ p ∈ Nat.primesLE N, (k : ℝ) / (p : ℝ)) := (Real.exp_sum _ _).symm
    _ = (Real.exp (∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ))) ^ k := by
        rw [← Real.exp_nat_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (20 * Real.log N) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hexp_sum k

end ElementaryMertens

/-! ### 3. Short-Interval Sifting Bound `N(a)` (Eq. (3.22)) -/

section ShortIntervalSift

/-- Elementary harmonic lower bound: `Real.log (z + 1) ≤ ∑_{m ∈ Icc 1 z} 1 / m`. -/
lemma log_add_one_le_harmonic_sum (z : ℕ) :
    Real.log ((z + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) := by
  induction z with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      rw [Real.log_div (ne_of_gt hk2_pos) (ne_of_gt hk1_pos)] at h
      have hsub : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Euler-product upper bound on smooth reciprocals:
`∑_{s ∈ Icc 1 z, s.primeFactors ⊆ P} 1 / s ≤ ∏_{p ∈ P} (1 - 1/p)⁻¹`. -/
lemma sum_smooth_inv_le_euler_prod (z : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ s ∈ (Finset.Icc 1 z).filter (fun s => s.primeFactors ⊆ P), (1 : ℝ) / (s : ℝ) ≤
      ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ := by
  induction P using Finset.induction_on with
  | empty =>
    have hsub : (Finset.Icc 1 z).filter (fun s => s.primeFactors ⊆ ∅) ⊆ {1} := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hs_icc, hpf⟩
      rw [Finset.mem_Icc] at hs_icc
      rw [Finset.mem_singleton]
      by_contra hne
      have hp_mem : s.minFac ∈ s.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd s, by omega⟩
      exact Finset.notMem_empty _ (hpf hp_mem)
    calc ∑ s ∈ (Finset.Icc 1 z).filter (fun s => s.primeFactors ⊆ ∅), (1 : ℝ) / (s : ℝ)
        ≤ ∑ s ∈ ({1} : Finset ℕ), (1 : ℝ) / (s : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 - (p : ℝ)⁻¹)⁻¹ := by simp
  | @insert p Q hpQ ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p Q)
    have hQ : ∀ q ∈ Q, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpQ]
    let E := Finset.range (z + 1)
    let T := (Finset.Icc 1 z).filter (fun t => t.primeFactors ⊆ Q)
    have hle_prod : (∑ s ∈ (Finset.Icc 1 z).filter (fun s => s.primeFactors ⊆ insert p Q),
          (1 : ℝ) / (s : ℝ)) ≤
        (∑ e ∈ E, ((p : ℝ)⁻¹) ^ e) * (∑ t ∈ T, (1 : ℝ) / (t : ℝ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine real_sum_le_sum_of_injOn
        (fun s => (s.factorization p, s / p ^ (s.factorization p))) ?_ ?_ ?_ ?_
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hs_icc, hpf⟩
        rw [Finset.mem_Icc] at hs_icc
        have hs0 : s ≠ 0 := by omega
        set e := s.factorization p
        set t := s / p ^ e
        have hst : p ^ e * t = s := Nat.mul_div_cancel' (Nat.ordProj_dvd s p)
        have he_le : e < z + 1 := by
          have h1 : e < 2 ^ e := Nat.lt_two_pow_self
          have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
          have h3 : p ^ e ≤ s := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd s p)
          omega
        have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at hst; exact hs0 hst.symm
        have ht_le : t ≤ z := le_trans (Nat.div_le_self s _) hs_icc.2
        have ht_pf : t.primeFactors ⊆ Q := by
          intro q hq
          have hqp : q ≠ p := by
            intro heq
            rw [heq] at hq
            have h1 : p ^ (e + 1) ∣ s := by
              rcases Nat.dvd_of_mem_primeFactors hq with ⟨r, hr⟩
              exact ⟨r, by rw [← hst, hr]; ring⟩
            have := (hp.pow_dvd_iff_le_factorization hs0).mp h1; omega
          have hqm : q ∈ s.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
              dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd (Nat.ordProj_dvd s p)), hs0⟩
          rcases Finset.mem_insert.mp (hpf hqm) with rfl | hqQ
          · exact absurd rfl hqp
          · exact hqQ
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_le,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩, ht_pf⟩⟩
      · intro s₁ _ s₂ _ heq
        have h1 : s₁.factorization p = s₂.factorization p := congr_arg Prod.fst heq
        have h2 : s₁ / p ^ (s₁.factorization p) = s₂ / p ^ (s₂.factorization p) := congr_arg Prod.snd heq
        calc s₁ = p ^ (s₁.factorization p) * (s₁ / p ^ (s₁.factorization p)) :=
              (Nat.mul_div_cancel' (Nat.ordProj_dvd s₁ p)).symm
          _ = p ^ (s₂.factorization p) * (s₂ / p ^ (s₂.factorization p)) :=
              congr_arg₂ (· * ·) (congr_arg (p ^ ·) h1) h2
          _ = s₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd s₂ p)
      · intro s _
        have hst : (s : ℝ) = ((p : ℝ) ^ (s.factorization p)) * ((s / p ^ (s.factorization p) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd s p)).symm
        rw [hst, one_div, mul_inv, inv_pow, one_div]
      · intro x _; positivity
    have hgeom : ∑ e ∈ E, ((p : ℝ)⁻¹) ^ e ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hlt1 : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      have hpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
      rw [geom_sum_eq (ne_of_lt hlt1)]
      have hnum : (((p : ℝ)⁻¹) ^ (z + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
          (1 - ((p : ℝ)⁻¹) ^ (z + 1)) / (1 - (p : ℝ)⁻¹) := by
        rw [← neg_sub 1 (((p : ℝ)⁻¹) ^ (z + 1)), ← neg_sub 1 ((p : ℝ)⁻¹), neg_div_neg_eq]
      rw [hnum, div_eq_mul_inv]
      have hpow_nn : 0 ≤ ((p : ℝ)⁻¹) ^ (z + 1) := by positivity
      calc (1 - ((p : ℝ)⁻¹) ^ (z + 1)) * (1 - (p : ℝ)⁻¹)⁻¹
          ≤ 1 * (1 - (p : ℝ)⁻¹)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
        _ = (1 - (p : ℝ)⁻¹)⁻¹ := one_mul _
    have hT_nn : 0 ≤ ∑ t ∈ T, (1 : ℝ) / (t : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hinv_nn : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hlt1 : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      exact inv_nonneg.mpr (by linarith)
    exact hle_prod.trans (mul_le_mul hgeom (ih hQ) hT_nn hinv_nn)

/-- Lower bound `∑_{m ∈ Icc 1 z} 1 / m ≤ ∑_{d ∣ primorial z, d ≤ z} 1 / φ(d)` (display before Eq. (3.22)). -/
lemma harmonic_sum_le_sum_inv_totient (z : ℕ) :
    ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) ≤
      ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ z), (1 : ℝ) / (Nat.totient d : ℝ) := by
  let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
  have hrad_mem : ∀ m ∈ Finset.Icc 1 z,
      rad m ∈ (primorial z).divisors.filter (fun d => d ≤ z) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_filter, Nat.mem_divisors]
    have hrad_dvd_m : rad m ∣ m := Nat.prod_primeFactors_dvd m
    have hrad_le_m : rad m ≤ m := Nat.le_of_dvd (by omega) hrad_dvd_m
    have hrad_dvd_P : rad m ∣ primorial z := by
      rw [primorial_eq_prod_primesLE]
      refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
      exact Nat.mem_primesLE.mpr ⟨le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hm.2,
        Nat.prime_of_mem_primeFactors hp⟩
    exact ⟨⟨hrad_dvd_P, primorial_ne_zero z⟩, le_trans hrad_le_m hm.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  refine Finset.sum_le_sum fun d hd => ?_
  rcases Finset.mem_filter.mp hd with ⟨hd_div, _⟩
  have hdP : d ∣ primorial z := Nat.dvd_of_mem_divisors hd_div
  have hd_sq : Squarefree d := (squarefree_primorial z).squarefree_of_dvd hdP
  have hd0 : d ≠ 0 := hd_sq.ne_zero
  have hinv_tot : (1 : ℝ) / (Nat.totient d : ℝ) =
      (1 : ℝ) / (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have htot : (Nat.totient d : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have h1 : (Nat.totient d : ℚ) = (d : ℚ) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) :=
        Nat.totient_eq_mul_prod_factors d
      have h2 := congr_arg (Rat.cast (K := ℝ)) h1
      simpa using h2
    rw [htot, one_div, mul_inv, ← Finset.prod_inv_distrib, one_div]
  rw [hinv_tot]
  let S_d := (Finset.Icc 1 z).filter (fun s => s.primeFactors ⊆ d.primeFactors)
  have hfiber_le : (∑ m ∈ (Finset.Icc 1 z).filter (fun m => rad m = d), (1 : ℝ) / (m : ℝ)) ≤
      (1 : ℝ) / (d : ℝ) * ∑ s ∈ S_d, (1 : ℝ) / (s : ℝ) := by
    rw [Finset.mul_sum]
    refine real_sum_le_sum_of_injOn (fun m => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm_icc, hrad_eq⟩
      rw [Finset.mem_Icc] at hm_icc
      have hd_dvd_m : d ∣ m := hrad_eq ▸ Nat.prod_primeFactors_dvd m
      have hq_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_m) (Nat.pos_of_ne_zero hd0)
      have hq_le : m / d ≤ z := le_trans (Nat.div_le_self m d) hm_icc.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, ?_⟩
      intro p hp
      have hp_dvd_q := Nat.dvd_of_mem_primeFactors hp
      have hp_dvd_m : p ∣ m := dvd_trans hp_dvd_q (Nat.div_dvd_of_dvd hd_dvd_m)
      have hp_mem_m : p ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hp_dvd_m, by omega⟩
      have hp_dvd_d : p ∣ d := hrad_eq ▸ Finset.dvd_prod_of_mem id hp_mem_m
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hp_dvd_d, hd0⟩
    · intro m₁ h₁ m₂ h₂ heq
      have h1 : d ∣ m₁ := (Finset.mem_filter.mp h₁).2 ▸ Nat.prod_primeFactors_dvd m₁
      have h2 : d ∣ m₂ := (Finset.mem_filter.mp h₂).2 ▸ Nat.prod_primeFactors_dvd m₂
      calc m₁ = d * (m₁ / d) := (Nat.mul_div_cancel' h1).symm
        _ = d * (m₂ / d) := by rw [heq]
        _ = m₂ := Nat.mul_div_cancel' h2
    · intro m hm
      have hd_dvd_m : d ∣ m := (Finset.mem_filter.mp hm).2 ▸ Nat.prod_primeFactors_dvd m
      have hm_eq : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd_dvd_m).symm
      rw [hm_eq]; ring_nf; rfl
    · intro s _; positivity
  exact hfiber_le.trans (mul_le_mul_of_nonneg_left
    (sum_smooth_inv_le_euler_prod z d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp))
    (by positivity))

/-- Counting multiples of `d ≥ 1` in a half-open interval `[a₀, a₀ + W₁)`:
`|#{m ∈ Ico a₀ (a₀ + W₁) | d ∣ m} - W₁ / d| ≤ 1`. -/
lemma abs_card_multiples_Ico_sub_le_one (a₀ W₁ : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((Finset.Ico a₀ (a₀ + W₁)).filter (fun m => d ∣ m)).card : ℝ) - (W₁ : ℝ) / (d : ℝ)| ≤ 1 := by
  set lo := (a₀ + d - 1) / d
  set hi := (a₀ + W₁ + d - 1) / d
  have hcard : ((Finset.Ico a₀ (a₀ + W₁)).filter (fun m => d ∣ m)).card = hi - lo := by
    have hbij : ((Finset.Ico a₀ (a₀ + W₁)).filter (fun m => d ∣ m)).card = (Finset.Ico lo hi).card := by
      refine Finset.card_bij (fun m _ => m / d) ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm_ico, hdm⟩
        rw [Finset.mem_Ico] at hm_ico ⊢
        rcases hdm with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k hd]
        constructor
        · have h1 : a₀ + d - 1 < d * (k + 1) := by
            have : a₀ + d - 1 + 1 = a₀ + d := by omega
            have : d * (k + 1) = d * k + d := by ring
            omega
          have h2 : (a₀ + d - 1) / d < k + 1 := Nat.div_lt_of_lt_mul h1
          omega
        · have h1 : (k + 1) * d ≤ a₀ + W₁ + d - 1 := by
            have : (k + 1) * d = d * k + d := by ring
            omega
          have h2 : k + 1 ≤ (a₀ + W₁ + d - 1) / d := (Nat.le_div_iff_mul_le hd).mpr h1
          omega
      · intro m₁ h₁ m₂ h₂ heq
        have hd1 := (Finset.mem_filter.mp h₁).2
        have hd2 := (Finset.mem_filter.mp h₂).2
        calc m₁ = d * (m₁ / d) := (Nat.mul_div_cancel' hd1).symm
          _ = d * (m₂ / d) := by rw [heq]
          _ = m₂ := Nat.mul_div_cancel' hd2
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd⟩
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
        · have h1 : d * lo + (a₀ + d - 1) % d = a₀ + d - 1 := Nat.div_add_mod (a₀ + d - 1) d
          have h2 : (a₀ + d - 1) % d < d := Nat.mod_lt (a₀ + d - 1) hd
          have h3 : d * lo ≤ d * k := Nat.mul_le_mul_left d hk.1
          omega
        · have h1 : d * (k + 1) ≤ d * hi := Nat.mul_le_mul_left d hk.2
          have h2 : d * hi ≤ a₀ + W₁ + d - 1 := by
            rw [mul_comm]; exact Nat.div_mul_le_self (a₀ + W₁ + d - 1) d
          have : d * (k + 1) = d * k + d := by ring
          omega
    rw [hbij, Nat.card_Ico]
  rw [hcard]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlo_le_hi : lo ≤ hi := Nat.div_le_div_right (by omega)
  have hcast : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hlo_le_hi
  rw [hcast]
  have hlo_ub : (lo : ℝ) * (d : ℝ) ≤ ((a₀ + d - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a₀ + d - 1) d
  have hlo_lb : ((a₀ + d - 1 : ℕ) : ℝ) < ((lo : ℝ) + 1) * (d : ℝ) := by
    have h1 : a₀ + d - 1 < (lo + 1) * d := by
      have hdm : d * lo + (a₀ + d - 1) % d = a₀ + d - 1 := Nat.div_add_mod (a₀ + d - 1) d
      have hlt : (a₀ + d - 1) % d < d := Nat.mod_lt (a₀ + d - 1) hd
      have : (lo + 1) * d = d * lo + d := by ring
      omega
    exact_mod_cast h1
  have hhi_ub : (hi : ℝ) * (d : ℝ) ≤ ((a₀ + W₁ + d - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a₀ + W₁ + d - 1) d
  have hhi_lb : ((a₀ + W₁ + d - 1 : ℕ) : ℝ) < ((hi : ℝ) + 1) * (d : ℝ) := by
    have h1 : a₀ + W₁ + d - 1 < (hi + 1) * d := by
      have hdm : d * hi + (a₀ + W₁ + d - 1) % d = a₀ + W₁ + d - 1 := Nat.div_add_mod (a₀ + W₁ + d - 1) d
      have hlt : (a₀ + W₁ + d - 1) % d < d := Nat.mod_lt (a₀ + W₁ + d - 1) hd
      have : (hi + 1) * d = d * hi + d := by ring
      omega
    exact_mod_cast h1
  have hdiff_cast : ((a₀ + W₁ + d - 1 : ℕ) : ℝ) - ((a₀ + d - 1 : ℕ) : ℝ) = (W₁ : ℝ) := by
    have h1 : a₀ + d - 1 + W₁ = a₀ + W₁ + d - 1 := by omega
    have h2 : ((a₀ + d - 1 : ℕ) : ℝ) + (W₁ : ℝ) = ((a₀ + W₁ + d - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  rw [abs_le]
  constructor
  · have h1 : (W₁ : ℝ) - (d : ℝ) < ((hi : ℝ) - (lo : ℝ)) * (d : ℝ) := by linarith
    have h2 : (W₁ : ℝ) / (d : ℝ) - 1 < (hi : ℝ) - (lo : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
    linarith
  · have h1 : ((hi : ℝ) - (lo : ℝ)) * (d : ℝ) < (W₁ : ℝ) + (d : ℝ) := by linarith
    have h2 : (hi : ℝ) - (lo : ℝ) < (W₁ : ℝ) / (d : ℝ) + 1 := by
      have : ((hi : ℝ) - (lo : ℝ) - 1) * (d : ℝ) < (W₁ : ℝ) := by linarith
      have : (hi : ℝ) - (lo : ℝ) - 1 < (W₁ : ℝ) / (d : ℝ) := (lt_div_iff₀ hd_pos).mpr this
      linarith
    linarith

/-- **Short-Interval Sifting Bound (`short_interval_sifted_le`, Eq. (3.22) of `Paper/main.tex`):**
For every `W₁ ≥ 10^6` and every offset `a₀ : ℕ`,
`#{m ∈ [a₀, a₀ + W₁) : Nat.Coprime m (primorial W₁)} ≤ 3.2 * W₁ / Real.log W₁`. -/
theorem short_interval_sifted_le {W₁ : ℕ} (hW₁ : 10 ^ 6 ≤ W₁) (a₀ : ℕ) :
    (((Finset.Ico a₀ (a₀ + W₁)).filter (fun m => Nat.Coprime m (primorial W₁))).card : ℝ) ≤
      3.2 * (W₁ : ℝ) / Real.log W₁ := by
  have hW₁_pos : (0 : ℝ) < (W₁ : ℝ) := by positivity
  set z : ℕ := ⌊(W₁ : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hz_ge100 : 100 ≤ z := by
    refine Nat.le_floor ?_
    have h1 : ((100 : ℝ) ^ (3 : ℕ)) ≤ (W₁ : ℝ) := by
      have : (1000000 : ℝ) ≤ (W₁ : ℝ) := by exact_mod_cast hW₁
      norm_num; linarith
    calc (100 : ℝ) = ((100 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (W₁ : ℝ) ^ ((1 : ℝ) / 3) := by
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          simpa [Real.rpow_natCast] using h1
  have hz_le_rpow : (z : ℝ) ≤ (W₁ : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hrpow_lt_z1 : (W₁ : ℝ) ^ ((1 : ℝ) / 3) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hz_le_W1 : z ≤ W₁ := by
    have h1 : (W₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ (W₁ : ℝ) := by
      calc (W₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ (W₁ : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ W₁)) (by norm_num)
        _ = (W₁ : ℝ) := Real.rpow_one _
    have h2 : (z : ℝ) ≤ (W₁ : ℝ) := le_trans hz_le_rpow h1
    exact_mod_cast h2
  let nu_inv : ArithmeticFunction ℝ :=
    { toFun := fun d => if d = 0 then 0 else (d : ℝ)⁻¹
      map_zero' := by simp }
  have hnu_mult : nu_inv.IsMultiplicative := by
    refine ⟨by simp [nu_inv], fun {m n} _ => ?_⟩
    by_cases hm : m = 0
    · simp [nu_inv, hm]
    · by_cases hn : n = 0
      · simp [nu_inv, hn]
      · simp only [nu_inv, ArithmeticFunction.coe_mk, mul_eq_zero, hm, hn, or_self, ↓reduceIte,
          Nat.cast_mul, mul_inv_rev]
        ring
  let S : SelbergSieve :=
    { support := Finset.Ico a₀ (a₀ + W₁)
      prodPrimes := primorial z
      prodPrimes_squarefree := squarefree_primorial z
      weights := fun _ => 1
      weights_nonneg := fun _ => zero_le_one
      totalMass := (W₁ : ℝ)
      nu := nu_inv
      nu_mult := hnu_mult
      nu_pos_of_prime := fun p hp _ => by
        simp only [nu_inv, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
        exact inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
      nu_lt_one_of_prime := fun p hp _ => by
        simp only [nu_inv, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
        rw [inv_lt_one_iff₀]; right; exact_mod_cast hp.one_lt
      level := (z : ℝ)
      one_le_level := by exact_mod_cast (by omega : 1 ≤ z) }
  have hsift_ge : (((Finset.Ico a₀ (a₀ + W₁)).filter (fun m => Nat.Coprime m (primorial W₁))).card : ℝ) ≤
      S.siftedSum := by
    unfold BoundingSieve.siftedSum
    simp only [S, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    exact_mod_cast Finset.card_le_card fun m hm => by
      rcases Finset.mem_filter.mp hm with ⟨hm_ico, hcop⟩
      refine Finset.mem_filter.mpr ⟨hm_ico, ?_⟩
      exact (hcop.coprime_dvd_right (primorial_dvd_primorial hz_le_W1)).symm
  have hselb := selberg_sieve_upper_bound S (fun _ => 1) fun d₁ hd₁ d₂ hd₂ => by
    have hd1P := ((mem_selbergDivs_iff S).mp hd₁).1
    have hd2P := ((mem_selbergDivs_iff S).mp hd₂).1
    have hlcm_dvd : Nat.lcm d₁ d₂ ∣ primorial z := Nat.lcm_dvd hd1P hd2P
    have hlcm_pos : 0 < Nat.lcm d₁ d₂ :=
      Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hlcm_dvd)
    have hmult : S.multSum (Nat.lcm d₁ d₂) =
        (((Finset.Ico a₀ (a₀ + W₁)).filter (fun m => Nat.lcm d₁ d₂ ∣ m)).card : ℝ) := by
      unfold BoundingSieve.multSum
      simp [S]
    have hnu : S.nu (Nat.lcm d₁ d₂) * S.totalMass = (W₁ : ℝ) / (Nat.lcm d₁ d₂ : ℝ) := by
      simp [S, nu_inv, Nat.ne_of_gt hlcm_pos, div_eq_inv_mul]
    rw [BoundingSieve.rem, hmult, hnu, mul_one]
    exact abs_card_multiples_Ico_sub_le_one a₀ W₁ hlcm_pos
  have hG_lb : Real.log W₁ / 3 ≤ selbergG S := by
    have hterm_eq : ∀ d ∈ (primorial z).divisors, S.selbergTerms d = (1 : ℝ) / (Nat.totient d : ℝ) := by
      intro d hd
      have hdP : d ∣ primorial z := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hdP
      rw [BoundingSieve.selbergTerms_apply]
      have htot : (Nat.totient d : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
        have h1 : (Nat.totient d : ℚ) = (d : ℚ) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) :=
          Nat.totient_eq_mul_prod_factors d
        have h2 := congr_arg (Rat.cast (K := ℝ)) h1
        simpa using h2
      rw [htot, one_div, mul_inv, ← Finset.prod_inv_distrib]
      simp only [S, nu_inv, ArithmeticFunction.coe_mk, hd0, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
      simp [hp0]
    have hG_eq : selbergG S = ∑ d ∈ (primorial z).divisors.filter (fun d => d ≤ z), (1 : ℝ) / (Nat.totient d : ℝ) := by
      unfold selbergG
      have hfilt : selbergDivs S = (primorial z).divisors.filter (fun l => l ≤ z) := by
        ext l
        rw [mem_selbergDivs_iff, Finset.mem_filter, Nat.mem_divisors]
        simp [S, primorial_ne_zero z]
      rw [hfilt]
      exact Finset.sum_congr rfl fun d hd => hterm_eq d (Finset.mem_filter.mp hd).1
    rw [hG_eq]
    have hlog_lb : Real.log W₁ / 3 ≤ Real.log ((z + 1 : ℕ) : ℝ) := by
      have h1 : Real.log ((W₁ : ℝ) ^ ((1 : ℝ) / 3)) ≤ Real.log ((z + 1 : ℕ) : ℝ) := by
        apply Real.log_le_log (by positivity)
        push_cast; exact hrpow_lt_z1.le
      rw [Real.log_rpow hW₁_pos] at h1
      linarith
    exact le_trans hlog_lb (le_trans (log_add_one_le_harmonic_sum z) (harmonic_sum_le_sum_inv_totient z))
  have herr_ub : (∑ _d ∈ selbergDivs S, (1 : ℝ)) ^ 2 ≤ (z : ℝ) ^ 2 := by
    have hcard : ((selbergDivs S).card : ℝ) ≤ (z : ℝ) := by
      have hsub : selbergDivs S ⊆ Finset.Icc 1 z := by
        intro d hd
        rcases (mem_selbergDivs_iff S).mp hd with ⟨hdP, hd_le⟩
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hdP
        have hle : d ≤ z := Nat.cast_le.mp (show (d : ℝ) ≤ (z : ℝ) from hd_le)
        exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      exact_mod_cast (by omega : (selbergDivs S).card ≤ z)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
  have hlogW_pos : 0 < Real.log (W₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < W₁))
  have hmain_le : S.totalMass / selbergG S ≤ 3 * (W₁ : ℝ) / Real.log W₁ := by
    change (W₁ : ℝ) / selbergG S ≤ 3 * (W₁ : ℝ) / Real.log W₁
    have h1 := div_le_div_of_nonneg_left hW₁_pos.le (by positivity : 0 < Real.log W₁ / 3) hG_lb
    linarith [show (W₁ : ℝ) / (Real.log W₁ / 3) = 3 * (W₁ : ℝ) / Real.log W₁ by field_simp]
  have hz2_le : (z : ℝ) ^ 2 ≤ 0.2 * (W₁ : ℝ) / Real.log W₁ := by
    rw [le_div_iff₀ hlogW_pos]
    have hw3_ge100 : (100 : ℝ) ≤ (W₁ : ℝ) ^ ((1 : ℝ) / 3) := by
      have : (100 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge100
      linarith
    set u := (W₁ : ℝ) ^ ((1 : ℝ) / 3)
    have hu_pos : 0 < u := by positivity
    have hlog100 : Real.log 100 < 5 := by
      have h1 : (100 : ℝ) < 2 ^ 7 := by norm_num
      have h2 := Real.log_lt_log (by norm_num) h1
      rw [Real.log_pow] at h2
      norm_num at h2
      linarith [Real.log_two_lt_d9]
    have hlog_u : Real.log u ≤ 0.05 * u := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos (by norm_num : (0 : ℝ) < 100))
      rw [Real.log_div (ne_of_gt hu_pos) (by norm_num)] at h1
      linarith
    have hlogW_eq : Real.log W₁ = 3 * Real.log u := by
      dsimp only [u]; rw [Real.log_rpow hW₁_pos]; ring
    have hlogW_le : Real.log W₁ ≤ 0.2 * u := by linarith
    have hu3 : u ^ 3 = (W₁ : ℝ) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hW₁_pos.le]; norm_num
    have hz2_u2 : (z : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_rpow 2
    calc (z : ℝ) ^ 2 * Real.log W₁
        ≤ u ^ 2 * (0.2 * u) := mul_le_mul hz2_u2 hlogW_le hlogW_pos.le (by positivity)
      _ = 0.2 * u ^ 3 := by ring
      _ = 0.2 * (W₁ : ℝ) := by rw [hu3]
  have htot_le : S.totalMass / selbergG S + (∑ _d ∈ selbergDivs S, (1 : ℝ)) ^ 2 ≤
      3.2 * (W₁ : ℝ) / Real.log W₁ := by
    have : 3 * (W₁ : ℝ) / Real.log W₁ + 0.2 * (W₁ : ℝ) / Real.log W₁ = 3.2 * (W₁ : ℝ) / Real.log W₁ := by ring
    linarith
  exact le_trans hsift_ge (le_trans hselb htot_le)

end ShortIntervalSift

/-! ### 4. Divisor-Power Lower Bound `Σ₀` (Eq. (3.20)) -/

section Sigma0Bound

/-- `k`-fold divisor function `τ_k(d)` counting ordered `k`-tuples of positive integers multiplying to `d`. -/
def tauK : ℕ → ℕ → ℕ
  | 0, d => if d = 1 then 1 else 0
  | k + 1, d => ∑ a ∈ d.divisors, tauK k (d / a)

lemma tauK_zero_right (k : ℕ) : tauK k 0 = 0 := by
  cases k <;> simp [tauK]

lemma tauK_one (k : ℕ) : tauK k 1 = 1 := by
  induction k with
  | zero => simp [tauK]
  | succ k ih => simp [tauK, ih]

lemma tauK_mul_of_coprime (k : ℕ) :
    ∀ {a b : ℕ}, Nat.Coprime a b → tauK k (a * b) = tauK k a * tauK k b := by
  induction k with
  | zero =>
    intro a b _
    simp only [tauK]
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have : a * b ≠ 1 := fun h => ha (Nat.eq_one_of_mul_eq_one_right h)
      simp [ha, hb, this]
  | succ k ih =>
    intro a b hcop
    by_cases ha0 : a = 0
    · subst ha0; simp [tauK_zero_right]
    by_cases hb0 : b = 0
    · subst hb0; simp [tauK_zero_right]
    simp only [tauK]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors h1)
        (Nat.dvd_of_mem_divisors h2), mul_ne_zero ha0 hb0⟩
    · intro p₁ h₁ p₂ h₂ heq
      rcases Finset.mem_product.mp h₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_product.mp h₂ with ⟨h2a, h2b⟩
      have hd1a := Nat.dvd_of_mem_divisors h1a
      have hd2a := Nat.dvd_of_mem_divisors h2a
      have hcop1 : Nat.Coprime a p₁.2 := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors h1b)
      have hcop2 : Nat.Coprime a p₂.2 := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors h2b)
      have hfst : p₁.1 = p₂.1 := by
        have g1 : Nat.gcd (p₁.1 * p₁.2) a = p₁.1 := by
          rw [hcop1.symm.gcd_mul_right_cancel, Nat.gcd_eq_left hd1a]
        have g2 : Nat.gcd (p₂.1 * p₂.2) a = p₂.1 := by
          rw [hcop2.symm.gcd_mul_right_cancel, Nat.gcd_eq_left hd2a]
        rw [← g1, ← g2, heq]
      have hp1_ne : p₁.1 ≠ 0 := ne_zero_of_dvd_ne_zero ha0 hd1a
      exact Prod.ext hfst (mul_left_cancel₀ hp1_ne (hfst ▸ heq))
    · intro d hd
      have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩
      · rw [← hcop.gcd_mul d, Nat.gcd_eq_left hd_dvd]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have hd1 := Nat.dvd_of_mem_divisors h1
      have hd2 := Nat.dvd_of_mem_divisors h2
      have hdiv : (a * b) / (p.1 * p.2) = (a / p.1) * (b / p.2) := by
        have hpos : 0 < p.1 * p.2 :=
          Nat.mul_pos (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ha0 hd1))
            (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hb0 hd2))
        refine Nat.div_eq_of_eq_mul_left hpos ?_
        calc a * b = (a / p.1 * p.1) * (b / p.2 * p.2) := by
              rw [Nat.div_mul_cancel hd1, Nat.div_mul_cancel hd2]
          _ = (a / p.1 * (b / p.2)) * (p.1 * p.2) := by ring
      have hcop_q : Nat.Coprime (a / p.1) (b / p.2) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
      rw [hdiv, ih hcop_q]

/-- `tauK k (p ^ e) = Nat.choose (k + e - 1) e` for every prime `p` and `k ≥ 1`. -/
lemma tauK_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ k ≥ 1, ∀ e : ℕ, tauK k (p ^ e) = Nat.choose (k + e - 1) e := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro e
    simp only [tauK, Nat.add_sub_cancel_left, Nat.choose_self]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsum : ∑ x ∈ Finset.range (e + 1), (if p ^ e / p ^ x = 1 then 1 else 0) = 1 := by
      have hcongr : ∑ x ∈ Finset.range (e + 1), (if p ^ e / p ^ x = 1 then 1 else 0) =
          ∑ x ∈ Finset.range (e + 1), (if x = e then 1 else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hle : x ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have hdiv : p ^ e / p ^ x = p ^ (e - x) := Nat.pow_div hle hp.pos
        rw [hdiv]
        have hp1 : p ≠ 1 := hp.ne_one
        have hiff : p ^ (e - x) = 1 ↔ x = e := by
          constructor
          · intro h1
            have : e - x = 0 := by
              by_contra hne
              have := one_lt_pow₀ hp.one_lt hne; omega
            omega
          · rintro rfl; simp
        simp only [hiff]
      rw [hcongr, Finset.sum_ite_eq']
      simp
    exact hsum
  | succ m hm ih =>
    intro e
    induction e with
    | zero => simp [tauK_one]
    | succ r ihr =>
      -- `tauK (m + 1) (p ^ (r + 1)) = ∑_{j=0}^{r+1} tauK m (p ^ (r + 1 - j))`
      have hexpand : ∀ n : ℕ, tauK (m + 1) (p ^ n) = ∑ j ∈ Finset.range (n + 1), tauK m (p ^ j) := by
        intro n
        simp only [tauK]
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        refine Finset.sum_bij (fun x _ => n - x) ?_ ?_ ?_ ?_
        · intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
        · intro x₁ h₁ x₂ h₂ heq
          have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega
        · intro j hj
          have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro x hx
          rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]
      rw [hexpand (r + 1), Finset.sum_range_succ, ← hexpand r, ihr, ih (r + 1)]
      have h1 : m + (r + 1) - 1 = m + r := by omega
      have h2 : m + 1 + r - 1 = m + r := by omega
      have h3 : m + 1 + (r + 1) - 1 = m + r + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ, add_comm]

/-- `tauK k d ≤ ∏ p ∈ d.primeFactors, k ^ (d.factorization p)` for `k ≥ 1`, `d ≥ 1`. -/
lemma tauK_le_prod_pow {k : ℕ} (hk : 1 ≤ k) :
    ∀ {d : ℕ}, 0 < d → tauK k d ≤ ∏ p ∈ d.primeFactors, k ^ (d.factorization p) := by
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hfac : tauK k d = ∏ p ∈ d.primeFactors, tauK k (p ^ (d.factorization p)) := by
    have hprod : d = ∏ p ∈ d.primeFactors, p ^ (d.factorization p) := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hd0]
    conv_lhs => rw [hprod]
    -- Multiplicativity over a finset of distinct primes.
    have hmult : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ s, p.Prime) →
        tauK k (∏ p ∈ s, p ^ f p) = ∏ p ∈ s, tauK k (p ^ f p) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => intro _; simp [tauK_one]
      | @insert a t ha ih =>
        intro hall
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_p := hall a (Finset.mem_insert_self a t)
        have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ t, p ^ f p) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hq_p := hall q (Finset.mem_insert_of_mem hq)
          have hne : a ≠ q := fun h => ha (h ▸ hq)
          exact ((Nat.coprime_primes ha_p hq_p).mpr hne).pow (f a) (f q)
        rw [tauK_mul_of_coprime k hcop, ih (fun q hq => hall q (Finset.mem_insert_of_mem hq))]
    exact hmult d.primeFactors (fun p => d.factorization p) (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [hfac]
  refine Finset.prod_le_prod fun p hp => ?_
  rw [tauK_prime_pow (Nat.prime_of_mem_primeFactors hp) k hk]
  exact choose_add_sub_one_le_pow hk (d.factorization p)

lemma tauK_of_squarefree {k r : ℕ} (hk : 1 ≤ k) (hr : Squarefree r) :
    tauK k r = k ^ r.primeFactors.card := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hprod : r = ∏ p ∈ r.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hr).symm
  conv_lhs => rw [hprod]
  have hmult : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → tauK k (∏ p ∈ s, p) = k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [tauK_one]
    | @insert a t ha ih =>
      intro hall
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have ha_p := hall a (Finset.mem_insert_self a t)
      have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_p := hall q (Finset.mem_insert_of_mem hq)
        exact (Nat.coprime_primes ha_p hq_p).mpr (fun h => ha (h ▸ hq))
      rw [tauK_mul_of_coprime k hcop, ih (fun q hq => hall q (Finset.mem_insert_of_mem hq))]
      have ha1 : tauK k a = k := by
        have := tauK_prime_pow ha_p k hk 1
        simp only [pow_one, Nat.add_sub_cancel, Nat.choose_one_right] at this
        exact this
      rw [ha1]
  exact hmult r.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

/-- The squarefree coprime sum `Σ₀(W₁, k, y₁) = ∑_{r ≤ y₁, μ²(r)=1, gcd(r, Π₁)=1} k^{ω(r)} / r`. -/
noncomputable def sigma0 (W₁ k : ℕ) (y₁ : ℝ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 ⌊y₁⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r (primorial W₁)),
    ((k : ℝ) ^ r.primeFactors.card) / (r : ℝ)

/-- **Divisor-Power Lower Bound (`sigma0_lower_bound`, Eq. (3.20) of `Paper/main.tex`):**
For every `W₁ ≥ 19`, `1 ≤ k`, `(k : ℝ) ≤ Real.sqrt W₁ / 2`, and `2 ≤ y₁`,
`(1 / 2) * (Real.log y₁ / (3.8 * (k : ℝ) * Real.log W₁)) ^ k ≤ sigma0 W₁ k y₁`. -/
theorem sigma0_lower_bound {W₁ k : ℕ} {y₁ : ℝ}
    (hW₁ : 19 ≤ W₁) (hk : 1 ≤ k) (hk_le : (k : ℝ) ≤ Real.sqrt W₁ / 2) (hy₁ : 2 ≤ y₁) :
    (1 / 2 : ℝ) * (Real.log y₁ / (3.8 * (k : ℝ) * Real.log W₁)) ^ k ≤ sigma0 W₁ k y₁ := by
  set M := ⌊y₁⌋₊
  have hM_ge2 : 2 ≤ M := Nat.le_floor hy₁
  set P₁ := primorial W₁
  -- Step 1: Upper bound `∑_{d ≤ M, Coprime d P₁} tauK k d / d ≤ 2 * sigma0 W₁ k y₁`.
  let Dset := (Finset.Icc 1 M).filter (fun d => Nat.Coprime d P₁)
  let Rset := (Finset.Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r P₁)
  let P_hi := Nat.primesLE M \ Nat.primesLE W₁
  let Tset := (Finset.Icc 1 M).filter (fun t =>
    t.primeFactors ⊆ P_hi ∧ ∀ p ∈ t.primeFactors, 2 ≤ t.factorization p)
  have hstep1 : (∑ d ∈ Dset, (tauK k d : ℝ) / (d : ℝ)) ≤
      sigma0 W₁ k y₁ * ∑ t ∈ Tset, (∏ p ∈ t.primeFactors, (k : ℝ) ^ (t.factorization p)) / (t : ℝ) := by
    unfold sigma0
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let sqfreePart : ℕ → ℕ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => d.factorization p = 1), p
    let sqfullPart : ℕ → ℕ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 ≤ d.factorization p), p ^ (d.factorization p)
    have hsplit : ∀ d ∈ Dset, sqfreePart d * sqfullPart d = d ∧
        Nat.Coprime (sqfreePart d) (sqfullPart d) ∧
        Squarefree (sqfreePart d) ∧
        sqfreePart d ∈ Rset ∧ sqfullPart d ∈ Tset := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_icc, hd_cop⟩
      rw [Finset.mem_Icc] at hd_icc
      have hd0 : d ≠ 0 := by omega
      have hdisj : Disjoint (d.primeFactors.filter (fun p => d.factorization p = 1))
          (d.primeFactors.filter (fun p => 2 ≤ d.factorization p)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      have hunion : d.primeFactors.filter (fun p => d.factorization p = 1) ∪
          d.primeFactors.filter (fun p => 2 ≤ d.factorization p) = d.primeFactors := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          have hpos : 1 ≤ d.factorization p :=
            (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hp)
          by_cases h1 : d.factorization p = 1
          · exact Or.inl ⟨hp, h1⟩
          · exact Or.inr ⟨hp, by omega⟩
      have hprod_eq : sqfreePart d * sqfullPart d = d := by
        have h1 : sqfreePart d = ∏ p ∈ d.primeFactors.filter (fun p => d.factorization p = 1), p ^ (d.factorization p) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2, pow_one]
        rw [h1]
        dsimp only [sqfullPart]
        rw [← Finset.prod_union hdisj, hunion, ← Nat.prod_factorization_eq_prod_primeFactors,
          Nat.prod_factorization_pow_eq_self hd0]
      have hcop_rt : Nat.Coprime (sqfreePart d) (sqfullPart d) := by
        refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hne : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hq)
        exact ((Nat.coprime_primes hpp hqp).mpr hne).pow_right _
      have hr_sq : Squarefree (sqfreePart d) :=
        squarefree_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hr_dvd : sqfreePart d ∣ d := ⟨sqfullPart d, hprod_eq.symm⟩
      have ht_dvd : sqfullPart d ∣ d := ⟨sqfreePart d, by rw [mul_comm]; exact hprod_eq.symm⟩
      have hr_pos : 1 ≤ sqfreePart d := Nat.pos_of_ne_zero hr_sq.ne_zero
      have ht_pos : 1 ≤ sqfullPart d :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
      have hr_mem : sqfreePart d ∈ Rset := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr_pos, Nat.le_of_dvd (by omega) hr_dvd |> fun h => le_trans h hd_icc.2⟩,
          hr_sq, hd_cop.coprime_dvd_left hr_dvd⟩
      have ht_pf : (sqfullPart d).primeFactors = d.primeFactors.filter (fun p => 2 ≤ d.factorization p) := by
        ext q
        simp only [Nat.mem_primeFactors, Finset.mem_filter]
        constructor
        · rintro ⟨hq, hq_dvd, _⟩
          have hq_d : q ∣ d := dvd_trans hq_dvd ht_dvd
          have hq_mem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_d, hd0⟩
          have hnot1 : d.factorization q ≠ 1 := by
            intro h1
            have hq_r : q ∣ sqfreePart d := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hq_mem, h1⟩)
            exact hq.not_dvd_one (hcop_rt.gcd_eq_one ▸ Nat.dvd_gcd hq_r hq_dvd)
          have hpos : 1 ≤ d.factorization q := hq.factorization_pos_of_dvd hd0 hq_d
          exact ⟨⟨hq, hq_d, hd0⟩, by omega⟩
        · rintro ⟨⟨hqp, hq_d, _⟩, hge2⟩
          have hq_mem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hq_d, hd0⟩
          refine ⟨hqp, ?_, Nat.ne_of_gt ht_pos⟩
          exact dvd_trans (dvd_pow_self q (by omega))
            (Finset.dvd_prod_of_mem (fun p => p ^ (d.factorization p)) (Finset.mem_filter.mpr ⟨hq_mem, hge2⟩))
      have ht_mem : sqfullPart d ∈ Tset := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨ht_pos, le_trans (Nat.le_of_dvd (by omega) ht_dvd) hd_icc.2⟩, ?_, ?_⟩
        · intro q hq
          rw [ht_pf] at hq
          have hq_d := (Finset.mem_filter.mp hq).1
          have hqp := Nat.prime_of_mem_primeFactors hq_d
          have hq_le : q ≤ M := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq_d)) hd_icc.2
          rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
          refine ⟨⟨hq_le, hqp⟩, fun hleW => ?_⟩
          have hq_dvd_P : q ∣ P₁ := hqp.dvd_primorial_iff.mpr hleW.1
          exact hqp.not_dvd_one (hd_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq_d) hq_dvd_P)
        · intro q hq
          have hq' : q ∈ d.primeFactors.filter (fun p => 2 ≤ d.factorization p) := ht_pf ▸ hq
          have hq_d := (Finset.mem_filter.mp hq').1
          have hge2 := (Finset.mem_filter.mp hq').2
          have hqp := Nat.prime_of_mem_primeFactors hq_d
          have hfac_eq : (sqfullPart d).factorization q = d.factorization q := by
            have h1 := congr_arg (fun x => x.factorization q) hprod_eq
            rw [Nat.factorization_mul hr_sq.ne_zero (Nat.ne_of_gt ht_pos), Finsupp.add_apply] at h1
            have hr_q : (sqfreePart d).factorization q = 0 := by
              rw [Nat.factorization_eq_zero_iff]
              right; left; intro hq_r
              exact hqp.not_dvd_one (hcop_rt.gcd_eq_one ▸ Nat.dvd_gcd hq_r (Nat.dvd_of_mem_primeFactors hq))
            omega
          omega
      exact ⟨hprod_eq, hcop_rt, hr_sq, hr_mem, ht_mem⟩
    refine real_sum_le_sum_of_injOn (fun d => (sqfreePart d, sqfullPart d)) ?_ ?_ ?_ ?_
    · intro d hd
      rcases hsplit d hd with ⟨_, _, _, hr, ht⟩
      exact Finset.mem_product.mpr ⟨hr, ht⟩
    · intro d₁ h₁ d₂ h₂ heq
      have h1 := (hsplit d₁ h₁).1
      have h2 := (hsplit d₂ h₂).1
      have hinj := Prod.mk.inj heq
      rw [← h1, ← h2, hinj.1, hinj.2]
    · intro d hd
      rcases hsplit d hd with ⟨hprod_eq, hcop_rt, hr_sq, _, ht_mem⟩
      have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have ht_pos : 0 < sqfullPart d := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht_mem).1).1
      have htau_eq : tauK k d = k ^ (sqfreePart d).primeFactors.card * tauK k (sqfullPart d) := by
        conv_lhs => rw [← hprod_eq]
        rw [tauK_mul_of_coprime k hcop_rt, tauK_of_squarefree hk hr_sq]
      have htau_le : (tauK k d : ℝ) ≤
          (k : ℝ) ^ (sqfreePart d).primeFactors.card *
            ∏ p ∈ (sqfullPart d).primeFactors, (k : ℝ) ^ ((sqfullPart d).factorization p) := by
        have hnat : tauK k d ≤ k ^ (sqfreePart d).primeFactors.card *
            ∏ p ∈ (sqfullPart d).primeFactors, k ^ ((sqfullPart d).factorization p) := by
          rw [htau_eq]; exact Nat.mul_le_mul_left _ (tauK_le_prod_pow hk ht_pos)
        have hcast : ((tauK k d : ℕ) : ℝ) ≤
            ((k ^ (sqfreePart d).primeFactors.card *
              ∏ p ∈ (sqfullPart d).primeFactors, k ^ ((sqfullPart d).factorization p) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using hcast
      have hd_cast : (d : ℝ) = (sqfreePart d : ℝ) * (sqfullPart d : ℝ) := by
        exact_mod_cast hprod_eq.symm
      rw [hd_cast, ← mul_div_mul_comm]
      exact div_le_div_of_nonneg_right htau_le (by positivity)
    · intro x _; positivity
  -- Step 2: Bound the squarefull sum `≤ 2` via Euler product over `P_hi`.
  have hsqfull_le_two :
      ∑ t ∈ Tset, (∏ p ∈ t.primeFactors, (k : ℝ) ^ (t.factorization p)) / (t : ℝ) ≤ 2 := by
    have heuler_sqfull : ∀ P : Finset ℕ, P ⊆ P_hi →
        ∑ t ∈ (Finset.Icc 1 M).filter (fun t =>
            t.primeFactors ⊆ P ∧ ∀ p ∈ t.primeFactors, 2 ≤ t.factorization p),
          (∏ p ∈ t.primeFactors, (k : ℝ) ^ (t.factorization p)) / (t : ℝ) ≤
        ∏ p ∈ P, (1 + 2 * (k : ℝ) ^ 2 / (p : ℝ) ^ 2) := by
      intro P
      induction P using Finset.induction_on with
      | empty =>
        intro _
        have hsub : (Finset.Icc 1 M).filter (fun t =>
            t.primeFactors ⊆ ∅ ∧ ∀ p ∈ t.primeFactors, 2 ≤ t.factorization p) ⊆ {1} := by
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨ht_icc, hpf, _⟩
          rw [Finset.mem_Icc] at ht_icc
          rw [Finset.mem_singleton]
          by_contra hne
          exact Finset.notMem_empty _ (hpf (Nat.mem_primeFactors.mpr
            ⟨Nat.minFac_prime hne, Nat.minFac_dvd t, by omega⟩))
        calc _ ≤ ∑ t ∈ ({1} : Finset ℕ), (∏ p ∈ t.primeFactors, (k : ℝ) ^ (t.factorization p)) / (t : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = 1 := by simp
          _ = ∏ p ∈ (∅ : Finset ℕ), (1 + 2 * (k : ℝ) ^ 2 / (p : ℝ) ^ 2) := by simp
      | @insert p Q hpQ ih =>
        intro hsub_hi
        have hp_hi : p ∈ P_hi := hsub_hi (Finset.mem_insert_self p Q)
        have hQ_hi : Q ⊆ P_hi := fun q hq => hsub_hi (Finset.mem_insert_of_mem hq)
        have hpp : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp_hi).1
        have hp_gtW : W₁ < p := by
          by_contra h
          exact (Finset.mem_sdiff.mp hp_hi).2 (Nat.mem_primesLE.mpr ⟨by omega, hpp⟩)
        rw [Finset.prod_insert hpQ]
        let E := insert 0 (Finset.Icc 2 M)
        let T' := (Finset.Icc 1 M).filter (fun t =>
          t.primeFactors ⊆ Q ∧ ∀ q ∈ t.primeFactors, 2 ≤ t.factorization q)
        have hle_prod : (∑ t ∈ (Finset.Icc 1 M).filter (fun t =>
              t.primeFactors ⊆ insert p Q ∧ ∀ q ∈ t.primeFactors, 2 ≤ t.factorization q),
              (∏ q ∈ t.primeFactors, (k : ℝ) ^ (t.factorization q)) / (t : ℝ)) ≤
            (∑ e ∈ E, ((k : ℝ) / (p : ℝ)) ^ e) *
              (∑ t ∈ T', (∏ q ∈ t.primeFactors, (k : ℝ) ^ (t.factorization q)) / (t : ℝ)) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine real_sum_le_sum_of_injOn
            (fun t => (t.factorization p, t / p ^ (t.factorization p))) ?_ ?_ ?_ ?_
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨ht_icc, hpf, hge2⟩
            rw [Finset.mem_Icc] at ht_icc
            have ht0 : t ≠ 0 := by omega
            set e := t.factorization p
            set u := t / p ^ e
            have htu : p ^ e * u = t := Nat.mul_div_cancel' (Nat.ordProj_dvd t p)
            have he_mem : e ∈ E := by
              by_cases he0 : e = 0
              · rw [he0]; exact Finset.mem_insert_self 0 _
              · apply Finset.mem_insert_of_mem
                have hp_mem_t : p ∈ t.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hpp, (hpp.dvd_iff_one_le_factorization ht0).mpr (by omega), ht0⟩
                have he_ge2 : 2 ≤ e := hge2 p hp_mem_t
                have he_le : e ≤ M := by
                  have h1 : e < 2 ^ e := Nat.lt_two_pow_self
                  have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hpp.two_le e
                  have h3 : p ^ e ≤ t := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd t p)
                  omega
                exact Finset.mem_Icc.mpr ⟨he_ge2, he_le⟩
            have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h => by
              rw [h, mul_zero] at htu; exact ht0 htu.symm
            have hu_le : u ≤ M := le_trans (Nat.div_le_self t _) ht_icc.2
            have hp_not_dvd_u : ¬ p ∣ u := by
              intro h
              have h1 : p ^ (e + 1) ∣ t := by rcases h with ⟨r, hr⟩; exact ⟨r, by rw [← htu, hr]; ring⟩
              have := (hpp.pow_dvd_iff_le_factorization ht0).mp h1; omega
            have hu_pf : u.primeFactors ⊆ Q := by
              intro q hq
              have hqp : q ≠ p := fun h => hp_not_dvd_u (h ▸ Nat.dvd_of_mem_primeFactors hq)
              have hqt : q ∈ t.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
                  dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd (Nat.ordProj_dvd t p)), ht0⟩
              rcases Finset.mem_insert.mp (hpf hqt) with rfl | hqQ
              · exact absurd rfl hqp
              · exact hqQ
            have hu_ge2 : ∀ q ∈ u.primeFactors, 2 ≤ u.factorization q := by
              intro q hq
              have hqp : q ≠ p := fun h => hp_not_dvd_u (h ▸ Nat.dvd_of_mem_primeFactors hq)
              have hqt : q ∈ t.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
                  dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd (Nat.ordProj_dvd t p)), ht0⟩
              have hfac : t.factorization q = u.factorization q := by
                rw [← htu, Nat.factorization_mul (pow_ne_zero e hpp.ne_zero) (Nat.ne_of_gt hu_pos),
                  Finsupp.add_apply, hpp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
              rw [← hfac]; exact hge2 q hqt
            exact Finset.mem_product.mpr ⟨he_mem,
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩, hu_pf, hu_ge2⟩⟩
          · intro t₁ _ t₂ _ heq
            have hinj := Prod.mk.inj heq
            calc t₁ = p ^ (t₁.factorization p) * (t₁ / p ^ (t₁.factorization p)) :=
                  (Nat.mul_div_cancel' (Nat.ordProj_dvd t₁ p)).symm
              _ = p ^ (t₂.factorization p) * (t₂ / p ^ (t₂.factorization p)) :=
                  congr_arg₂ (· * ·) (congr_arg (p ^ ·) hinj.1) hinj.2
              _ = t₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd t₂ p)
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨ht_icc, _, _⟩
            have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht_icc).1; omega
            set e := t.factorization p
            set u := t / p ^ e
            have htu : p ^ e * u = t := Nat.mul_div_cancel' (Nat.ordProj_dvd t p)
            have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at htu; exact ht0 htu.symm
            have hp_not_dvd_u : ¬ p ∣ u := by
              intro h
              have h1 : p ^ (e + 1) ∣ t := by rcases h with ⟨r, hr⟩; exact ⟨r, by rw [← htu, hr]; ring⟩
              have := (hpp.pow_dvd_iff_le_factorization ht0).mp h1; omega
            have hpf_eq : t.primeFactors = if e = 0 then u.primeFactors else insert p u.primeFactors := by
              rw [← htu, Nat.primeFactors_mul (pow_ne_zero e hpp.ne_zero) hu0]
              by_cases he0 : e = 0
              · simp [he0]
              · simp [he0, Nat.primeFactors_pow p he0, hpp.primeFactors]
            have hp_not_u : p ∉ u.primeFactors := fun h => hp_not_dvd_u (Nat.dvd_of_mem_primeFactors h)
            have hfac_u : ∀ q ∈ u.primeFactors, t.factorization q = u.factorization q := by
              intro q hq
              have hqp : q ≠ p := fun h => hp_not_u (h ▸ hq)
              rw [← htu, Nat.factorization_mul (pow_ne_zero e hpp.ne_zero) hu0, Finsupp.add_apply,
                hpp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
            have hnum : (∏ q ∈ t.primeFactors, (k : ℝ) ^ (t.factorization q)) =
                (k : ℝ) ^ e * ∏ q ∈ u.primeFactors, (k : ℝ) ^ (u.factorization q) := by
              rw [hpf_eq]
              by_cases he0 : e = 0
              · simp only [he0, ↓reduceIte, pow_zero, one_mul]
                exact Finset.prod_congr rfl fun q hq => by rw [hfac_u q hq]
              · simp only [he0, ↓reduceIte]
                rw [Finset.prod_insert hp_not_u]
                congr 1
                exact Finset.prod_congr rfl fun q hq => by rw [hfac_u q hq]
            have hden : (t : ℝ) = (p : ℝ) ^ e * (u : ℝ) := by exact_mod_cast htu.symm
            rw [hnum, hden, div_pow, ← mul_div_mul_comm]
          · intro x _; positivity
        -- Bound `∑ e ∈ E, (k/p)^e ≤ 1 + 2 * k^2 / p^2`.
        have hgeom_sqfull : ∑ e ∈ E, ((k : ℝ) / (p : ℝ)) ^ e ≤ 1 + 2 * (k : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
          have h0_not : (0 : ℕ) ∉ Finset.Icc 2 M := by simp
          rw [Finset.sum_insert h0_not, pow_zero]
          have hkp_le_half : (k : ℝ) / (p : ℝ) ≤ 1 / 2 := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
            have hW_pos : (0 : ℝ) < (W₁ : ℝ) := by positivity
            have hsqrt_le : Real.sqrt (W₁ : ℝ) ≤ (W₁ : ℝ) := by
              have h1 : (1 : ℝ) ≤ (W₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ W₁)
              nlinarith [Real.sq_sqrt hW_pos.le, Real.sqrt_nonneg (W₁ : ℝ)]
            have hp_ge : (W₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hp_gtW)
            rw [div_le_iff₀ hp_pos]; linarith
          have hkp_nn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
          have htail : ∑ e ∈ Finset.Icc 2 M, ((k : ℝ) / (p : ℝ)) ^ e ≤
              2 * ((k : ℝ) / (p : ℝ)) ^ 2 := by
            have hsub_range : ∑ e ∈ Finset.Icc 2 M, ((k : ℝ) / (p : ℝ)) ^ e =
                ((k : ℝ) / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (M - 1), ((k : ℝ) / (p : ℝ)) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun e _ => e - 2) ?_ ?_ ?_ ?_
              · intro e he; rw [Finset.mem_Icc] at he; exact Finset.mem_range.mpr (by omega)
              · intro e₁ h₁ e₂ h₂ heq
                rw [Finset.mem_Icc] at h₁ h₂; omega
              · intro j hj
                rw [Finset.mem_range] at hj
                exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro e he
                rw [Finset.mem_Icc] at he
                rw [← pow_add, show 2 + (e - 2) = e by omega]
            rw [hsub_range]
            have hlt1 : (k : ℝ) / (p : ℝ) < 1 := by linarith
            have hgeom : ∑ j ∈ Finset.range (M - 1), ((k : ℝ) / (p : ℝ)) ^ j ≤ 2 := by
              rw [geom_sum_eq (ne_of_lt hlt1)]
              have hnum : (((k : ℝ) / (p : ℝ)) ^ (M - 1) - 1) / ((k : ℝ) / (p : ℝ) - 1) =
                  (1 - ((k : ℝ) / (p : ℝ)) ^ (M - 1)) / (1 - (k : ℝ) / (p : ℝ)) := by
                rw [← neg_sub 1 (((k : ℝ) / (p : ℝ)) ^ (M - 1)), ← neg_sub 1 ((k : ℝ) / (p : ℝ)), neg_div_neg_eq]
              rw [hnum, div_le_iff₀ (by linarith)]
              have hpow_nn : 0 ≤ ((k : ℝ) / (p : ℝ)) ^ (M - 1) := by positivity
              linarith
            nlinarith [sq_nonneg ((k : ℝ) / (p : ℝ))]
          rw [div_pow, ← mul_div_assoc] at htail
          linarith
        have hT'_nn : 0 ≤ ∑ t ∈ T', (∏ q ∈ t.primeFactors, (k : ℝ) ^ (t.factorization q)) / (t : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact hle_prod.trans (mul_le_mul hgeom_sqfull (ih hQ_hi) hT'_nn (by positivity))
    refine (heuler_sqfull P_hi (subset_refl _)).trans ?_
    have hexp_le : ∏ p ∈ P_hi, (1 + 2 * (k : ℝ) ^ 2 / (p : ℝ) ^ 2) ≤
        Real.exp (2 * (k : ℝ) ^ 2 * ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2) := by
      calc ∏ p ∈ P_hi, (1 + 2 * (k : ℝ) ^ 2 / (p : ℝ) ^ 2)
          ≤ ∏ p ∈ P_hi, Real.exp (2 * (k : ℝ) ^ 2 / (p : ℝ) ^ 2) := by
            refine real_prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
            linarith [Real.add_one_le_exp (2 * (k : ℝ) ^ 2 / (p : ℝ) ^ 2)]
        _ = Real.exp (∑ p ∈ P_hi, 2 * (k : ℝ) ^ 2 / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
        _ = Real.exp (2 * (k : ℝ) ^ 2 * ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2) := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    have hsum_sq_le : ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (W₁ : ℝ) := by
      by_cases hMW : W₁ + 1 ≤ M
      · have hsub_ico : P_hi ⊆ Finset.Ico (W₁ + 1) (M + 1) := by
          intro p hp
          rcases Finset.mem_sdiff.mp hp with ⟨hpM, hpW⟩
          have hpp := Nat.prime_of_mem_primesLE hpM
          have hle := Nat.le_of_mem_primesLE hpM
          have hgt : W₁ < p := by
            by_contra h; exact hpW (Nat.mem_primesLE.mpr ⟨by omega, hpp⟩)
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hterm : ∀ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          intro p hp
          have hpp := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
          refine one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        have hle1 : ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2 ≤
            ∑ m ∈ Finset.Ico (W₁ + 1) (M + 1), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
          (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun m hm _ => by
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ico.mp hm).1; omega : 2 ≤ m)
            have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
            have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
            positivity)
        have htel := sum_inv_mul_sub_one_Ico (a := W₁ + 1) (b := M) (by omega) hMW
        have hsubW : W₁ + 1 - 1 = W₁ := by omega
        rw [hsubW] at htel
        have hM_inv : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
        linarith
      · have hemp : P_hi = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          rcases Finset.mem_sdiff.mp hp with ⟨hpM, hpW⟩
          exact hpW (Nat.mem_primesLE.mpr ⟨by have := Nat.le_of_mem_primesLE hpM; omega,
            Nat.prime_of_mem_primesLE hpM⟩)
        rw [hemp, Finset.sum_empty]; positivity
    have h2k2_le : 2 * (k : ℝ) ^ 2 * (1 / (W₁ : ℝ)) ≤ 1 / 2 := by
      have hW_pos : (0 : ℝ) < (W₁ : ℝ) := by positivity
      have hk2 : (k : ℝ) ^ 2 ≤ (W₁ : ℝ) / 4 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
        rw [div_pow, Real.sq_sqrt hW_pos.le] at h1
        linarith
      rw [mul_one_div, div_le_iff₀ hW_pos]
      linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := exp_le_inv_one_sub (x := (1 / 2 : ℝ)) (by norm_num)
      norm_num at h
      exact h
    refine hexp_le.trans (le_trans (Real.exp_le_exp.mpr ?_) hexp_half)
    calc 2 * (k : ℝ) ^ 2 * ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ 2 * (k : ℝ) ^ 2 * (1 / (W₁ : ℝ)) := mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)
      _ ≤ 1 / 2 := h2k2_le
  have hD_le_2sigma : (∑ d ∈ Dset, (tauK k d : ℝ) / (d : ℝ)) ≤ 2 * sigma0 W₁ k y₁ := by
    have hsigma_nn : 0 ≤ sigma0 W₁ k y₁ := Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ d ∈ Dset, (tauK k d : ℝ) / (d : ℝ)
        ≤ sigma0 W₁ k y₁ * ∑ t ∈ Tset, (∏ p ∈ t.primeFactors, (k : ℝ) ^ (t.factorization p)) / (t : ℝ) := hstep1
      _ ≤ sigma0 W₁ k y₁ * 2 := mul_le_mul_of_nonneg_left hsqfull_le_two hsigma_nn
      _ = 2 * sigma0 W₁ k y₁ := mul_comm _ _
  -- Step 3: Lower bound `∑_{d ∈ Dset} tauK k d / d ≥ (∑_{a ≤ X, Coprime a Π₁} 1 / a) ^ k`
  -- where `X = ⌊y₁ ^ (1 / k)⌋₊`.
  set X : ℕ := ⌊y₁ ^ ((1 : ℝ) / (k : ℝ))⌋₊
  have hX_ge1 : 1 ≤ X := by
    refine Nat.le_floor ?_
    simpa using Real.one_le_rpow (by linarith : (1 : ℝ) ≤ y₁) (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
  have hXk_le_M : X ^ k ≤ M := by
    refine Nat.le_floor ?_
    have hX_le : (X : ℝ) ≤ y₁ ^ ((1 : ℝ) / (k : ℝ)) := Nat.floor_le (by positivity)
    calc ((X ^ k : ℕ) : ℝ) = (X : ℝ) ^ k := by push_cast; rfl
      _ ≤ (y₁ ^ ((1 : ℝ) / (k : ℝ))) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg X) hX_le k
      _ = y₁ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          have hk_ne : (k : ℝ) ≠ 0 := by positivity
          rw [one_div_mul_cancel hk_ne, Real.rpow_one]
  let Aset := (Finset.Icc 1 X).filter (fun a => Nat.Coprime a P₁)
  have hpow_le : ∀ j : ℕ, (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) ^ j ≤
      ∑ d ∈ (Finset.Icc 1 (X ^ j)).filter (fun d => Nat.Coprime d P₁), (tauK j d : ℝ) / (d : ℝ) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, Finset.Icc_self]
      have h1 : ({1} : Finset ℕ).filter (fun d => Nat.Coprime d P₁) = {1} := by simp
      rw [h1, Finset.sum_singleton, tauK_one]; norm_num
    | succ j ih =>
      rw [_root_.pow_succ']
      have hA_nn : 0 ≤ ∑ a ∈ Aset, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      calc (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) * (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) ^ j
          ≤ (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) *
              (∑ d ∈ (Finset.Icc 1 (X ^ j)).filter (fun d => Nat.Coprime d P₁), (tauK j d : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left ih hA_nn
        _ = ∑ p ∈ Aset ×ˢ ((Finset.Icc 1 (X ^ j)).filter (fun d => Nat.Coprime d P₁)),
              ((1 : ℝ) / (p.1 : ℝ)) * ((tauK j p.2 : ℝ) / (p.2 : ℝ)) := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
        _ ≤ ∑ m ∈ (Finset.Icc 1 (X ^ (j + 1))).filter (fun d => Nat.Coprime d P₁),
              (tauK (j + 1) m : ℝ) / (m : ℝ) := by
            let Bset := (Finset.Icc 1 (X ^ j)).filter (fun d => Nat.Coprime d P₁)
            let Cset := (Finset.Icc 1 (X ^ (j + 1))).filter (fun d => Nat.Coprime d P₁)
            have hmaps : ∀ p ∈ Aset ×ˢ Bset, p.1 * p.2 ∈ Cset := by
              intro p hp
              rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
              rcases Finset.mem_filter.mp h1 with ⟨h1_icc, h1_cop⟩
              rcases Finset.mem_filter.mp h2 with ⟨h2_icc, h2_cop⟩
              rw [Finset.mem_Icc] at h1_icc h2_icc
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, h1_cop.mul_left h2_cop⟩
              rw [_root_.pow_succ']
              exact Nat.mul_le_mul h1_icc.2 h2_icc.2
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
            have hfiber_le : (∑ p ∈ (Aset ×ˢ Bset).filter (fun p => p.1 * p.2 = m),
                  ((1 : ℝ) / (p.1 : ℝ)) * ((tauK j p.2 : ℝ) / (p.2 : ℝ))) ≤
                (∑ a ∈ m.divisors, (tauK j (m / a) : ℝ)) / (m : ℝ) := by
              rw [Finset.sum_div]
              refine real_sum_le_sum_of_injOn (fun p => p.1) ?_ ?_ ?_ ?_
              · intro p hp
                rcases Finset.mem_filter.mp hp with ⟨_, hmul⟩
                exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, Nat.ne_of_gt hm_pos⟩
              · intro p₁ h₁ p₂ h₂ heq
                have hm1 := (Finset.mem_filter.mp h₁).2
                have hm2 := (Finset.mem_filter.mp h₂).2
                have hp1_pos : 0 < p₁.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp
                  (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1).1).1
                have h2 : p₁.2 = p₂.2 := mul_left_cancel₀ (Nat.ne_of_gt hp1_pos) (by rw [hm1, ← hm2, heq])
                exact Prod.ext heq h2
              · intro p hp
                have hmul := (Finset.mem_filter.mp hp).2
                have hp1_pos : 0 < p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp
                  (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1).1
                have hp2_eq : m / p.1 = p.2 := by rw [← hmul, Nat.mul_div_cancel_left p.2 hp1_pos]
                have hm_cast : (m : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by exact_mod_cast hmul.symm
                rw [hp2_eq, hm_cast]; ring_nf; rfl
              · intro a _; positivity
            refine hfiber_le.trans (le_of_eq ?_)
            simp only [tauK, Nat.cast_sum]
  have hpow_le_D : (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) ^ k ≤ ∑ d ∈ Dset, (tauK k d : ℝ) / (d : ℝ) := by
    refine (hpow_le k).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_icc, hd_cop⟩
    rw [Finset.mem_Icc] at hd_icc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_icc.1, le_trans hd_icc.2 hXk_le_M⟩, hd_cop⟩
  -- Step 4: Lower bound `∑_{a ∈ Aset} 1 / a ≥ log y₁ / (3.8 * k * log W₁)`.
  let SmSet := (Finset.Icc 1 X).filter (fun s => s.primeFactors ⊆ Nat.primesLE W₁)
  have hharm_le : ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ) ≤
      (∑ s ∈ SmSet, (1 : ℝ) / (s : ℝ)) * (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let smoothPart : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors.filter (fun p => p ≤ W₁), p ^ (m.factorization p)
    let roughPart : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors.filter (fun p => W₁ < p), p ^ (m.factorization p)
    have hfac_m : ∀ m ∈ Finset.Icc 1 X, smoothPart m * roughPart m = m ∧
        smoothPart m ∈ SmSet ∧ roughPart m ∈ Aset := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      have hdisj : Disjoint (m.primeFactors.filter (fun p => p ≤ W₁))
          (m.primeFactors.filter (fun p => W₁ < p)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hunion : m.primeFactors.filter (fun p => p ≤ W₁) ∪
          m.primeFactors.filter (fun p => W₁ < p) = m.primeFactors := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp; by_cases h : p ≤ W₁ <;> [left; right] <;> exact ⟨hp, by omega⟩
      have hprod : smoothPart m * roughPart m = m := by
        dsimp only [smoothPart, roughPart]
        rw [← Finset.prod_union hdisj, hunion, ← Nat.prod_factorization_eq_prod_primeFactors,
          Nat.prod_factorization_pow_eq_self hm0]
      have hs_pos : 1 ≤ smoothPart m :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
      have ha_pos : 1 ≤ roughPart m :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
      have hs_le : smoothPart m ≤ X := le_trans (Nat.le_of_dvd (by omega) ⟨roughPart m, hprod.symm⟩) hm.2
      have ha_le : roughPart m ≤ X := le_trans (Nat.le_of_dvd (by omega) ⟨smoothPart m, by rw [mul_comm]; exact hprod.symm⟩) hm.2
      have hs_pf : (smoothPart m).primeFactors ⊆ Nat.primesLE W₁ := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_mem_filter : p ∈ m.primeFactors.filter (fun q => q ≤ W₁) := by
          rw [Prime.dvd_finsetProd_iff hpp.prime] at hp_dvd
          rcases hp_dvd with ⟨q, hq, hpq⟩
          have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
          exact heq ▸ hq
        exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp_mem_filter).2, hpp⟩
      have ha_cop : Nat.Coprime (roughPart m) P₁ := by
        refine Nat.Coprime.prod_left fun q hq => ?_
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hq_gt : W₁ < q := (Finset.mem_filter.mp hq).2
        have hnotdvd : ¬ q ∣ P₁ := fun h => by
          have := hqp.dvd_primorial_iff.mp h; omega
        exact (hqp.coprime_iff_not_dvd.mpr hnotdvd).pow_left _
      exact ⟨hprod, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, hs_pf⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_cop⟩⟩
    refine real_sum_le_sum_of_injOn (fun m => (smoothPart m, roughPart m)) ?_ ?_ ?_ ?_
    · intro m hm; rcases hfac_m m hm with ⟨_, hs, ha⟩; exact Finset.mem_product.mpr ⟨hs, ha⟩
    · intro m₁ h₁ m₂ h₂ heq
      have hinj := Prod.mk.inj heq
      rw [← (hfac_m m₁ h₁).1, ← (hfac_m m₂ h₂).1, hinj.1, hinj.2]
    · intro m hm
      have hcast : (m : ℝ) = (smoothPart m : ℝ) * (roughPart m : ℝ) := by
        exact_mod_cast (hfac_m m hm).1.symm
      rw [hcast]; ring_nf; rfl
    · intro x _; positivity
  have hsm_le : ∑ s ∈ SmSet, (1 : ℝ) / (s : ℝ) ≤ 3.8 * Real.log W₁ :=
    (sum_smooth_inv_le_euler_prod X (Nat.primesLE W₁) (fun p hp => Nat.prime_of_mem_primesLE hp)).trans
      (mertens_inv_prod_le hW₁)
  have hlogX1_ge : Real.log y₁ / (k : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) := by
    have hlt : y₁ ^ ((1 : ℝ) / (k : ℝ)) < ((X + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hlog := Real.log_le_log (by positivity) hlt.le
    rw [Real.log_rpow (by linarith), one_div_mul_eq_div] at hlog
    exact hlog
  have hA_nn : 0 ≤ ∑ a ∈ Aset, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hlogW_pos : 0 < Real.log (W₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < W₁))
  have hA_lb : Real.log y₁ / (3.8 * (k : ℝ) * Real.log W₁) ≤ ∑ a ∈ Aset, (1 : ℝ) / (a : ℝ) := by
    have h1 : Real.log y₁ / (k : ℝ) ≤ (3.8 * Real.log W₁) * ∑ a ∈ Aset, (1 : ℝ) / (a : ℝ) :=
      le_trans hlogX1_ge (le_trans (log_add_one_le_harmonic_sum X)
        (hharm_le.trans (mul_le_mul_of_nonneg_right hsm_le hA_nn)))
    rw [div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (k : ℝ))
    have hsimp : Real.log y₁ / (k : ℝ) * (k : ℝ) = Real.log y₁ :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  have hfinal : (Real.log y₁ / (3.8 * (k : ℝ) * Real.log W₁)) ^ k ≤ 2 * sigma0 W₁ k y₁ := by
    have hbase_nn : 0 ≤ Real.log y₁ / (3.8 * (k : ℝ) * Real.log W₁) :=
      div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    exact le_trans (pow_le_pow_left₀ hbase_nn hA_lb k) (le_trans hpow_le_D hD_le_2sigma)
  linarith

end Sigma0Bound

/-! ### 5. Short-Interval Prime Crowding (Lemma 2, Eq. (3.16) of `Paper/main.tex`) -/

section PrimeCrowding

/-- Elementary Stirling lower bound: `(k / e) ^ k ≤ k!`. -/
lemma div_exp_pow_le_factorial (k : ℕ) : ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hterm : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hsingle : (k : ℝ) ^ k / (k ! : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i ! : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i ! : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact le_trans hsingle hsum
  rw [div_pow, ← Real.exp_nat_mul, mul_one]
  rw [div_le_iff₀ (Real.exp_pos _)]
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (k ! : ℝ))).mp hterm
  linarith

/-- Binomial upper bound: `k! * Nat.choose m k ≤ m ^ k`. -/
lemma factorial_mul_choose_le_pow (m k : ℕ) : k ! * Nat.choose m k ≤ m ^ k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow m k

/-- Residue classes `r ∈ [0, d)` where `d ∣ ∏_{u ∈ H} (r * W₁ + u)`. -/
def validResidues (W₁ : ℕ) (H : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun r => d ∣ ∏ u ∈ H, (r * W₁ + u))

/-- Local root count `η_H(p)` at a prime `p`. -/
def etaH (W₁ : ℕ) (H : Finset ℕ) (p : ℕ) : ℕ :=
  (validResidues W₁ H p).card

lemma validResidues_one (W₁ : ℕ) (H : Finset ℕ) : (validResidues W₁ H 1).card = 1 := by
  unfold validResidues
  simp

lemma modEq_prod_linear (W₁ : ℕ) (H : Finset ℕ) {a b d : ℕ} (h : a ≡ b [MOD d]) :
    (∏ u ∈ H, (a * W₁ + u)) ≡ (∏ u ∈ H, (b * W₁ + u)) [MOD d] := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [Nat.ModEq.refl]
  | @insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.prod_insert hu]
    exact ((h.mul_right W₁).add_right u).mul ih

/-- CRT multiplicativity of `validResidues`: for coprime `a, b ≥ 1`,
`#(validResidues W₁ H (a * b)) = #(validResidues W₁ H a) * #(validResidues W₁ H b)`. -/
lemma card_validResidues_mul (W₁ : ℕ) (H : Finset ℕ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (validResidues W₁ H (a * b)).card =
      (validResidues W₁ H a).card * (validResidues W₁ H b).card := by
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun r _ => (r % a, r % b)) ?_ ?_ ?_)
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hdvd⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r ha), ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hb), ?_⟩⟩
    · have hmod := modEq_prod_linear W₁ H (Nat.mod_modEq r a)
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl a)).mpr (dvd_trans (dvd_mul_right a b) hdvd)
    · have hmod := modEq_prod_linear W₁ H (Nat.mod_modEq r b)
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl b)).mpr (dvd_trans (dvd_mul_left b a) hdvd)
  · intro r₁ h₁ r₂ h₂ heq
    have hr1 : r₁ < a * b := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have hr2 : r₂ < a * b := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
    have hinj := Prod.mk.inj heq
    have hma : r₁ ≡ r₂ [MOD a] := hinj.1
    have hmb : r₁ ≡ r₂ [MOD b] := hinj.2
    have hmab : r₁ ≡ r₂ [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hma, hmb⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmab
    exact hmab
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hr1, hd1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hr2, hd2⟩
    have hr1_lt : p.1 < a := Finset.mem_range.mp hr1
    have hr2_lt : p.2 < b := Finset.mem_range.mp hr2
    set c := Nat.chineseRemainder hcop p.1 p.2
    have hc_lt : c.val % (a * b) < a * b := Nat.mod_lt c.val (Nat.mul_pos ha hb)
    have hca : c.val % (a * b) ≡ p.1 [MOD a] :=
      ((Nat.mod_modEq c.val (a * b)).of_dvd (dvd_mul_right a b)).trans c.prop.1
    have hcb : c.val % (a * b) ≡ p.2 [MOD b] :=
      ((Nat.mod_modEq c.val (a * b)).of_dvd (dvd_mul_left b a)).trans c.prop.2
    refine ⟨c.val % (a * b), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, ?_⟩
      have hd_a : a ∣ ∏ u ∈ H, ((c.val % (a * b)) * W₁ + u) :=
        (Nat.ModEq.dvd_iff (modEq_prod_linear W₁ H hca) (dvd_refl a)).mpr hd1
      have hd_b : b ∣ ∏ u ∈ H, ((c.val % (a * b)) * W₁ + u) :=
        (Nat.ModEq.dvd_iff (modEq_prod_linear W₁ H hcb) (dvd_refl b)).mpr hd2
      exact hcop.mul_dvd_of_dvd_of_dvd hd_a hd_b
    · ext
      · exact hca.trans (by rw [Nat.ModEq, Nat.mod_eq_of_lt hr1_lt]) |> fun h => by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hr1_lt] using h
      · exact hcb.trans (by rw [Nat.ModEq, Nat.mod_eq_of_lt hr2_lt]) |> fun h => by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hr2_lt] using h

/-- For squarefree `d`, `#(validResidues W₁ H d) = ∏ p ∈ d.primeFactors, etaH W₁ H p`. -/
lemma card_validResidues_of_squarefree (W₁ : ℕ) (H : Finset ℕ) {d : ℕ} (hd : Squarefree d) :
    (validResidues W₁ H d).card = ∏ p ∈ d.primeFactors, etaH W₁ H p := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hprod : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
  conv_lhs => rw [hprod]
  have hmult : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (validResidues W₁ H (∏ p ∈ s, p)).card = ∏ p ∈ s, etaH W₁ H p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [validResidues_one]
    | @insert a t ha ih =>
      intro hall
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_p := hall a (Finset.mem_insert_self a t)
      have ht_pos : 0 < ∏ p ∈ t, p := Finset.prod_pos fun q hq => (hall q (Finset.mem_insert_of_mem hq)).pos
      have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_p := hall q (Finset.mem_insert_of_mem hq)
        exact (Nat.coprime_primes ha_p hq_p).mpr (fun h => ha (h ▸ hq))
      rw [card_validResidues_mul W₁ H ha_p.pos ht_pos hcop,
        ih (fun q hq => hall q (Finset.mem_insert_of_mem hq))]
      rfl
  exact hmult d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

/-- Counting `j ∈ Ico Jlo Jhi` with `d ∣ ∏ u ∈ H, (j * W₁ + u)` up to error `#(validResidues W₁ H d)`. -/
lemma abs_card_poly_multiples_Ico_sub_le (W₁ : ℕ) (H : Finset ℕ) (Jlo Jhi : ℕ)
    {d : ℕ} (hd : 0 < d) :
    |(((Finset.Ico Jlo Jhi).filter (fun j => d ∣ ∏ u ∈ H, (j * W₁ + u))).card : ℝ) -
      ((validResidues W₁ H d).card : ℝ) / (d : ℝ) * ((Finset.Ico Jlo Jhi).card : ℝ)| ≤
      ((validResidues W₁ H d).card : ℝ) := by
  let S := (Finset.Ico Jlo Jhi).filter (fun j => d ∣ ∏ u ∈ H, (j * W₁ + u))
  have hmaps : ∀ j ∈ S, j % d ∈ validResidues W₁ H d := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hdvd⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hd), ?_⟩
    exact (Nat.ModEq.dvd_iff (modEq_prod_linear W₁ H (Nat.mod_modEq j d)) (dvd_refl d)).mpr hdvd
  have hcard_eq : S.card = ∑ r ∈ validResidues W₁ H d, (S.filter (fun j => j % d = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber_eq : ∀ r ∈ validResidues W₁ H d,
      (S.filter (fun j => j % d = r)).card =
      ((Finset.Ico (Jlo + (d - r)) (Jlo + (d - r) + (Jhi - Jlo))).filter (fun m => d ∣ m)).card := by
    intro r hr
    have hr_lt : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr_dvd : d ∣ ∏ u ∈ H, (r * W₁ + u) := (Finset.mem_filter.mp hr).2
    refine Finset.card_bij (fun j _ => j + (d - r)) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjS, hmod⟩
      have hj_ico := (Finset.mem_filter.mp hjS).1
      rw [Finset.mem_Ico] at hj_ico
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have h1 : j = d * (j / d) + r := by rw [← hmod]; exact (Nat.div_add_mod j d).symm
      exact ⟨j / d + 1, by rw [mul_add, mul_one]; omega⟩
    · intro j₁ _ j₂ _ heq; omega
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm_ico, hdm⟩
      rw [Finset.mem_Ico] at hm_ico
      set j := m - (d - r)
      have hj_add : j + (d - r) = m := by omega
      have hj_mod : j % d = r := by
        rcases hdm with ⟨q, hq⟩
        have hq_pos : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        have hj_eq : j = d * (q - 1) + r := by
          have : d * q = d * (q - 1) + d := by
            calc d * q = d * ((q - 1) + 1) := by congr 1; omega
              _ = d * (q - 1) + d := by ring
          omega
        rw [hj_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, hj_mod⟩, hj_add⟩
      have hmod_eq : j ≡ r [MOD d] := by rw [Nat.ModEq, hj_mod, Nat.mod_eq_of_lt hr_lt]
      exact (Nat.ModEq.dvd_iff (modEq_prod_linear W₁ H hmod_eq) (dvd_refl d)).mpr hr_dvd
  have hcast_S : (S.card : ℝ) = ∑ r ∈ validResidues W₁ H d, ((S.filter (fun j => j % d = r)).card : ℝ) := by
    rw [hcard_eq, Nat.cast_sum]
  have hcast_main : ((validResidues W₁ H d).card : ℝ) / (d : ℝ) * ((Finset.Ico Jlo Jhi).card : ℝ) =
      ∑ _r ∈ validResidues W₁ H d, ((Jhi - Jlo : ℕ) : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]; ring
  rw [hcast_S, hcast_main, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r ∈ validResidues W₁ H d, |((S.filter (fun j => j % d = r)).card : ℝ) - ((Jhi - Jlo : ℕ) : ℝ) / (d : ℝ)|
      ≤ ∑ _r ∈ validResidues W₁ H d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [hfiber_eq r hr]
        exact abs_card_multiples_Ico_sub_le_one (Jlo + (d - r)) (Jhi - Jlo) hd
    _ = ((validResidues W₁ H d).card : ℝ) := by simp

/-- Properties of `etaH W₁ H p` at primes `p ∤ W₁`:
`1 ≤ etaH ≤ min k p`, and `etaH = k` whenever `p > W₁` (for `H ⊆ range W₁` of card `k ≥ 1`). -/
lemma etaH_bounds {W₁ k p : ℕ} {H : Finset ℕ}
    (hH_sub : H ⊆ Finset.range W₁) (hH_card : H.card = k) (hk : 1 ≤ k)
    (hp : p.Prime) (hpW : ¬ p ∣ W₁) :
    1 ≤ etaH W₁ H p ∧ etaH W₁ H p ≤ k ∧ etaH W₁ H p ≤ p ∧ (W₁ < p → etaH W₁ H p = k) := by
  have hcop : Nat.Coprime W₁ p := (hp.coprime_iff_not_dvd.mpr hpW).symm
  -- In `ZMod p`, `W₁` is nonzero, hence invertible!
  have _ : Fact p.Prime := ⟨hp⟩
  have hW_ne : (W₁ : ZMod p) ≠ 0 := by
    intro h; exact hpW ((ZMod.natCast_eq_zero_iff W₁ p).mp h)
  -- Express `validResidues W₁ H p` via image of `H` under `u ↦ (-(u : ZMod p) * (W₁ : ZMod p)⁻¹).val`.
  let rootOf : ℕ → ℕ := fun u => ((-(u : ZMod p) * (W₁ : ZMod p)⁻¹ : ZMod p).val)
  have hvalid_eq : validResidues W₁ H p = H.image rootOf := by
    ext r
    simp only [validResidues, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr_lt, hdvd⟩
      rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
      rcases hdvd with ⟨u, huH, hpu⟩
      refine ⟨u, huH, ?_⟩
      have h0 : ((r : ZMod p) * (W₁ : ZMod p) + (u : ZMod p)) = 0 := by
        have := (ZMod.natCast_eq_zero_iff (r * W₁ + u) p).mpr hpu
        simpa using this
      have hr_zmod : (r : ZMod p) = -(u : ZMod p) * (W₁ : ZMod p)⁻¹ := by
        have h1 : (r : ZMod p) * (W₁ : ZMod p) = -(u : ZMod p) := eq_neg_of_add_eq_zero_left h0
        calc (r : ZMod p) = ((r : ZMod p) * (W₁ : ZMod p)) * (W₁ : ZMod p)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hW_ne, mul_one]
          _ = -(u : ZMod p) * (W₁ : ZMod p)⁻¹ := by rw [h1]
      dsimp only [rootOf]
      rw [← hr_zmod, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
    · rintro ⟨u, huH, rfl⟩
      refine ⟨ZMod.val_lt _, ?_⟩
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun v => rootOf u * W₁ + v) huH)
      rw [← ZMod.natCast_eq_zero_iff]
      simp only [Nat.cast_add, Nat.cast_mul, rootOf, ZMod.natCast_zmod_val]
      rw [mul_assoc, inv_mul_cancel₀ hW_ne, mul_one, neg_add_cancel]
  have heta_eq : etaH W₁ H p = (H.image rootOf).card := by unfold etaH; rw [hvalid_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heta_eq]
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    exact Finset.card_pos.mpr ⟨rootOf u₀, Finset.mem_image_of_mem rootOf hu₀⟩
  · rw [heta_eq, ← hH_card]; exact Finset.card_image_le
  · unfold etaH
    exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
  · intro hWp
    rw [heta_eq, Finset.card_image_of_injOn, hH_card]
    intro u₁ hu₁ u₂ hu₂ heq
    have hu1_lt : u₁ < p := lt_trans (Finset.mem_range.mp (hH_sub hu₁)) hWp
    have hu2_lt : u₂ < p := lt_trans (Finset.mem_range.mp (hH_sub hu₂)) hWp
    have hz : (-(u₁ : ZMod p) * (W₁ : ZMod p)⁻¹ : ZMod p) = -(u₂ : ZMod p) * (W₁ : ZMod p)⁻¹ := by
      rw [← ZMod.natCast_zmod_val (-(u₁ : ZMod p) * (W₁ : ZMod p)⁻¹),
          ← ZMod.natCast_zmod_val (-(u₂ : ZMod p) * (W₁ : ZMod p)⁻¹)]
      exact congr_arg (fun m : ℕ => (m : ZMod p)) heq
    have hu_z : (u₁ : ZMod p) = (u₂ : ZMod p) := by
      have h1 := congr_arg (fun z : ZMod p => -(z * (W₁ : ZMod p))) hz
      simpa [mul_assoc, inv_mul_cancel₀ hW_ne] using h1
    have hval := congr_arg ZMod.val hu_z
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hu1_lt, Nat.mod_eq_of_lt hu2_lt] using hval

/-- CRT density sum bound (Eqs. (3.21)–(3.22) of `Paper/main.tex`):
for squarefree `W₁ ≥ 10^6`, `U = {u < W₁ | Coprime u W₁}`, and `P_tilde = primorial W₁ / W₁`,
`∑_{H ∈ U.powersetCard k} ∏_{p ∣ P_tilde} (1 - η_H(p)/p) ≤ (3.2 * W₁ / log W₁)^k / k!`. -/
lemma sum_local_density_le {W₁ k : ℕ} (hW₁_sq : Squarefree W₁) (hW₁ : 10 ^ 6 ≤ W₁) :
    let U := (Finset.range W₁).filter (fun u => Nat.Coprime u W₁)
    let P_tilde := primorial W₁ / W₁
    ∑ H ∈ U.powersetCard k,
        ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ)) ≤
      (3.2 * (W₁ : ℝ) / Real.log W₁) ^ k / (k ! : ℝ) := by
  intro U P_tilde
  have hW₁_dvd : W₁ ∣ primorial W₁ := hW₁_sq.dvd_primorial
  have hP_mul : W₁ * P_tilde = primorial W₁ := Nat.mul_div_cancel' hW₁_dvd
  have hPt_sq : Squarefree P_tilde := (squarefree_primorial W₁).squarefree_of_dvd (Nat.div_dvd_of_dvd hW₁_dvd)
  have hPt_pos : 0 < P_tilde := Nat.pos_of_ne_zero hPt_sq.ne_zero
  have hcop_WPt : Nat.Coprime W₁ P_tilde :=
    Nat.coprime_of_squarefree_mul (hP_mul.symm ▸ squarefree_primorial W₁)
  -- Helper: for any `H` and prime `p ∈ P_tilde.primeFactors`,
  -- `p - etaH W₁ H p = #{a ∈ range p | ∀ u ∈ H, ¬ p ∣ (a + u)}`.
  have hlocal_card : ∀ (H : Finset ℕ), ∀ p ∈ P_tilde.primeFactors,
      (p : ℝ) * (1 - (etaH W₁ H p : ℝ) / (p : ℝ)) =
      (((Finset.range p).filter (fun a => ∀ u ∈ H, ¬ p ∣ (a + u))).card : ℝ) := by
    intro H p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd_Pt : p ∣ P_tilde := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_not_dvd_W : ¬ p ∣ W₁ := fun h =>
      hp.not_dvd_one (hcop_WPt.gcd_eq_one ▸ Nat.dvd_gcd h hp_dvd_Pt)
    have hcop_Wp : Nat.Coprime W₁ p := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_W).symm
    have hcomp : p - etaH W₁ H p =
        ((Finset.range p).filter (fun r => ¬ p ∣ ∏ u ∈ H, (r * W₁ + u))).card := by
      unfold etaH validResidues
      have hsum : ((Finset.range p).filter (fun r => p ∣ ∏ u ∈ H, (r * W₁ + u))).card +
          ((Finset.range p).filter (fun r => ¬ p ∣ ∏ u ∈ H, (r * W₁ + u))).card =
          (Finset.range p).card := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
        congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [Finset.card_range] at hsum
      omega
    have hbij : ((Finset.range p).filter (fun r => ¬ p ∣ ∏ u ∈ H, (r * W₁ + u))).card =
        ((Finset.range p).filter (fun a => ∀ u ∈ H, ¬ p ∣ (a + u))).card := by
      refine Finset.card_bij (fun r _ => (r * W₁) % p) ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨_, hndvd⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), fun u hu hpu => ?_⟩
        apply hndvd
        refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun v => r * W₁ + v) hu)
        have hmod : (r * W₁) % p + u ≡ r * W₁ + u [MOD p] := (Nat.mod_modEq (r * W₁) p).add_right u
        exact (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mp hpu
      · intro r₁ h₁ r₂ h₂ heq
        have hr1 : r₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
        have hr2 : r₂ < p := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
        have hmod : r₁ * W₁ ≡ r₂ * W₁ [MOD p] := heq
        have hmod' : r₁ ≡ r₂ [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop_Wp.symm hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod'
        exact hmod'
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha_lt, hndvd⟩
        have ha_lt' : a < p := Finset.mem_range.mp ha_lt
        have _ : Fact p.Prime := ⟨hp⟩
        have hW_ne : (W₁ : ZMod p) ≠ 0 := fun h => hp_not_dvd_W ((ZMod.natCast_eq_zero_iff W₁ p).mp h)
        set r := ((a : ZMod p) * (W₁ : ZMod p)⁻¹).val
        have hr_lt : r < p := ZMod.val_lt _
        have hmod : (r * W₁) % p = a := by
          have hz : ((r * W₁ : ℕ) : ZMod p) = (a : ZMod p) := by
            simp only [Nat.cast_mul, r, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hW_ne, mul_one]
          have hval := congr_arg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt'] at hval
          exact hval
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_⟩, hmod⟩
        intro hdvd
        rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
        rcases hdvd with ⟨u, huH, hpu⟩
        have hmod_u : (r * W₁) % p + u ≡ r * W₁ + u [MOD p] := (Nat.mod_modEq (r * W₁) p).add_right u
        rw [hmod] at hmod_u
        exact hndvd u huH ((Nat.ModEq.dvd_iff hmod_u (dvd_refl p)).mpr hpu)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have heta_le : etaH W₁ H p ≤ p := by
      unfold etaH; exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    have hsub_cast : ((p - etaH W₁ H p : ℕ) : ℝ) = (p : ℝ) - (etaH W₁ H p : ℝ) := Nat.cast_sub heta_le
    rw [← hbij, ← hcomp, hsub_cast]
    field_simp
  -- CRT product identity for `∏_{p ∈ P_tilde.primeFactors} #{a < p | ∀ u ∈ H, ¬ p ∣ (a + u)}`:
  have hcrt_surv : ∀ (H : Finset ℕ) (d : ℕ), Squarefree d →
      ∏ p ∈ d.primeFactors, ((Finset.range p).filter (fun a => ∀ u ∈ H, ¬ p ∣ (a + u))).card =
      ((Finset.range d).filter (fun a => ∀ u ∈ H, Nat.Coprime (a + u) d)).card := by
    intro H d hd_sq
    have hprod : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd_sq).symm
    conv_rhs => rw [hprod]
    have hmult : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        ∏ p ∈ s, ((Finset.range p).filter (fun a => ∀ u ∈ H, ¬ p ∣ (a + u))).card =
        ((Finset.range (∏ p ∈ s, p)).filter (fun a => ∀ u ∈ H, Nat.Coprime (a + u) (∏ p ∈ s, p))).card := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert p t hp_not ih =>
        intro hall
        rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not,
          ih (fun q hq => hall q (Finset.mem_insert_of_mem hq))]
        have hpp : p.Prime := hall p (Finset.mem_insert_self p t)
        set Q := ∏ q ∈ t, q
        have hQ_pos : 0 < Q := Finset.prod_pos fun q hq => (hall q (Finset.mem_insert_of_mem hq)).pos
        have hcop : Nat.Coprime p Q := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          exact (Nat.coprime_primes hpp (hall q (Finset.mem_insert_of_mem hq))).mpr (fun h => hp_not (h ▸ hq))
        rw [← Finset.card_product]
        refine (Finset.card_bij (fun a _ => (a % p, a % Q)) ?_ ?_ ?_).symm
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨_, hcop_a⟩
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hpp.pos),
            fun u hu hpu => ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hQ_pos),
            fun u hu => ?_⟩⟩
          · have hcop_p : Nat.Coprime (a + u) p := (hcop_a u hu).coprime_dvd_right (dvd_mul_right p Q)
            have hmod : a % p + u ≡ a + u [MOD p] := (Nat.mod_modEq a p).add_right u
            have hpau : p ∣ a + u := (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mp hpu
            exact hpp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd hpau (dvd_refl p))
          · have hcop_Q : Nat.Coprime (a + u) Q := (hcop_a u hu).coprime_dvd_right (dvd_mul_left Q p)
            have hmod : a % Q + u ≡ a + u [MOD Q] := (Nat.mod_modEq a Q).add_right u
            rwa [Nat.Coprime, hmod.gcd_eq]
        · intro a₁ h₁ a₂ h₂ heq
          have ha1 : a₁ < p * Q := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
          have ha2 : a₂ < p * Q := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
          have hinj := Prod.mk.inj heq
          have hm : a₁ ≡ a₂ [MOD p * Q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hinj.1, hinj.2⟩
          rw [Nat.ModEq, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hm
          exact hm
        · intro x hx
          rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
          rcases Finset.mem_filter.mp hx1 with ⟨hx1_lt, hx1_nd⟩
          rcases Finset.mem_filter.mp hx2 with ⟨hx2_lt, hx2_cop⟩
          have h1lt : x.1 < p := Finset.mem_range.mp hx1_lt
          have h2lt : x.2 < Q := Finset.mem_range.mp hx2_lt
          set c := Nat.chineseRemainder hcop x.1 x.2
          have hc_lt : c.val % (p * Q) < p * Q := Nat.mod_lt c.val (Nat.mul_pos hpp.pos hQ_pos)
          have hcp : c.val % (p * Q) ≡ x.1 [MOD p] :=
            ((Nat.mod_modEq c.val (p * Q)).of_dvd (dvd_mul_right p Q)).trans c.prop.1
          have hcQ : c.val % (p * Q) ≡ x.2 [MOD Q] :=
            ((Nat.mod_modEq c.val (p * Q)).of_dvd (dvd_mul_left Q p)).trans c.prop.2
          refine ⟨c.val % (p * Q), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, fun u hu => ?_⟩, ?_⟩
          · refine Nat.Coprime.mul_right ?_ ?_
            · rw [Nat.coprime_comm, hpp.coprime_iff_not_dvd]; intro hdvd
              exact hx1_nd u hu ((Nat.ModEq.dvd_iff (hcp.add_right u) (dvd_refl p)).mp hdvd)
            · rw [Nat.Coprime, (hcQ.add_right u).gcd_eq]; exact hx2_cop u hu
          · ext
            · simpa [Nat.ModEq, Nat.mod_eq_of_lt h1lt] using hcp
            · simpa [Nat.ModEq, Nat.mod_eq_of_lt h2lt] using hcQ
    exact hmult d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  -- Express each `∏_{p ∣ P_tilde} (1 - η_H(p)/p)` as `(1 / P_tilde) * #{a < P_tilde | ∀ u ∈ H, Coprime (a+u) P_tilde}`.
  have hprod_eq : ∀ H ∈ U.powersetCard k,
      ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ)) =
      (((Finset.range P_tilde).filter (fun a => ∀ u ∈ H, Nat.Coprime (a + u) P_tilde)).card : ℝ) /
        (P_tilde : ℝ) := by
    intro H _
    have hPt_prod : (P_tilde : ℝ) = ∏ p ∈ P_tilde.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hPt_sq]
    have hmul_eq : (P_tilde : ℝ) * ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ)) =
        (((Finset.range P_tilde).filter (fun a => ∀ u ∈ H, Nat.Coprime (a + u) P_tilde)).card : ℝ) := by
      rw [hPt_prod, ← Finset.prod_mul_distrib]
      have hcongr : ∏ p ∈ P_tilde.primeFactors, (p : ℝ) * (1 - (etaH W₁ H p : ℝ) / (p : ℝ)) =
          ∏ p ∈ P_tilde.primeFactors, (((Finset.range p).filter (fun a => ∀ u ∈ H, ¬ p ∣ (a + u))).card : ℝ) :=
        Finset.prod_congr rfl fun p hp => hlocal_card H p hp
      rw [hcongr, ← Nat.cast_prod, hcrt_surv H P_tilde hPt_sq]
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hPt_sq.ne_zero), mul_comm]
    exact hmul_eq
  -- Swap sum over `H` and `a ∈ range P_tilde`, then bound each fiber by `N(c')^k / k!`.
  rw [Finset.sum_congr rfl hprod_eq, ← Finset.sum_div]
  have hswap : (∑ H ∈ U.powersetCard k,
        (((Finset.range P_tilde).filter (fun a => ∀ u ∈ H, Nat.Coprime (a + u) P_tilde)).card : ℝ)) =
      ∑ a ∈ Finset.range P_tilde,
        (((U.filter (fun u => Nat.Coprime (a + u) P_tilde)).powersetCard k).card : ℝ) := by
    norm_cast
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext H
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hHU, hcard⟩, hall⟩
      exact ⟨fun u hu => Finset.mem_filter.mpr ⟨hHU hu, hall u hu⟩, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨fun u hu => (Finset.mem_filter.mp (hsub hu)).1, hcard⟩,
        fun u hu => (Finset.mem_filter.mp (hsub hu)).2⟩
  rw [hswap, div_le_iff₀ (Nat.cast_pos.mpr hPt_pos)]
  calc ∑ a ∈ Finset.range P_tilde,
          (((U.filter (fun u => Nat.Coprime (a + u) P_tilde)).powersetCard k).card : ℝ)
      ≤ ∑ _a ∈ Finset.range P_tilde, (3.2 * (W₁ : ℝ) / Real.log W₁) ^ k / (k ! : ℝ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.card_powersetCard]
        set S_a := U.filter (fun u => Nat.Coprime (a + u) P_tilde)
        set c := (Nat.chineseRemainder hcop_WPt 0 a).val
        have hcW : W₁ ∣ c := Nat.dvd_of_mod_eq_zero (Nat.chineseRemainder hcop_WPt 0 a).prop.1
        have hcPt : c ≡ a [MOD P_tilde] := (Nat.chineseRemainder hcop_WPt 0 a).prop.2
        have hSa_le : S_a.card ≤
            ((Finset.Ico c (c + W₁)).filter (fun m => Nat.Coprime m (primorial W₁))).card := by
          refine Finset.card_le_card_of_injOn (fun u => c + u) ?_ ?_
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huU, huPt⟩
            rcases Finset.mem_filter.mp huU with ⟨hu_lt, huW⟩
            have hu_lt' : u < W₁ := Finset.mem_range.mp hu_lt
            dsimp only
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [← hP_mul]
            refine Nat.Coprime.mul_right ?_ ?_
            · have hmod : c + u ≡ u [MOD W₁] := by
                have h0 : c ≡ 0 [MOD W₁] := (Nat.chineseRemainder hcop_WPt 0 a).prop.1
                simpa using h0.add_right u
              rw [Nat.Coprime, hmod.gcd_eq]; exact huW
            · have hmod : c + u ≡ a + u [MOD P_tilde] := hcPt.add_right u
              rw [Nat.Coprime, hmod.gcd_eq]; exact huPt
          · intro u₁ _ u₂ _ heq; dsimp only at heq; omega
        have hN_le : (S_a.card : ℝ) ≤ 3.2 * (W₁ : ℝ) / Real.log W₁ :=
          le_trans (Nat.cast_le.mpr hSa_le) (short_interval_sifted_le hW₁ c)
        have hchoose_le : (Nat.choose S_a.card k : ℝ) ≤ (S_a.card : ℝ) ^ k / (k ! : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have hnat : Nat.choose S_a.card k * k ! ≤ S_a.card ^ k := by
            rw [mul_comm]; exact factorial_mul_choose_le_pow S_a.card k
          exact_mod_cast hnat
        exact le_trans hchoose_le (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le k) (by positivity))
    _ = (3.2 * (W₁ : ℝ) / Real.log W₁) ^ k / (k ! : ℝ) * (P_tilde : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Single-tuple Selberg sieve bound (Eqs. (3.18)–(3.19) of `Paper/main.tex`). -/
lemma sieve_tuple_bound {n W₁ k Jlo Jhi : ℕ} {H : Finset ℕ}
    (hW₁_sq : Squarefree W₁) (hW₁ : 10 ^ 6 ≤ W₁) (hW₁_log : (W₁ : ℝ) ≤ Real.log n / 12)
    (hk : 1 ≤ k) (hk_le : (k : ℝ) ≤ Real.sqrt W₁ / 2)
    (hH_sub : H ⊆ Finset.range W₁) (hH_card : H.card = k) :
    let y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    let P_H : ℕ := ∏ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p => ¬ p ∣ W₁), p
    let P_tilde := primorial W₁ / W₁
    let y₁ : ℝ := y / (primorial W₁ : ℝ)
    (((Finset.Ico Jlo Jhi).filter (fun j => Nat.Coprime (∏ u ∈ H, (j * W₁ + u)) P_H)).card : ℝ) ≤
      ((Finset.Ico Jlo Jhi).card : ℝ) / sigma0 W₁ k y₁ *
        (∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))) +
      (y * (20 * Real.log n) ^ k) ^ 2 := by
  intro y P_H P_tilde y₁
  -- Useful scale inequalities from `10^6 ≤ W₁ ≤ log n / 12`.
  have hlogn_ge : (12 * 10 ^ 6 : ℝ) ≤ Real.log n := by
    have : (10 ^ 6 : ℝ) ≤ (W₁ : ℝ) := by exact_mod_cast hW₁
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h0
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := not_lt.mp h0
      have : n ≤ 0 := by exact_mod_cast this
      omega
    subst hn0; simp at hlogn_ge; norm_num at hlogn_ge
  have hlogy : Real.log y = Real.log n / 3 := by
    dsimp only [y]; rw [Real.log_rpow hn_pos]; ring
  have hy_ge2 : (2 : ℝ) ≤ y := by
    have hlog2 : Real.log 2 ≤ Real.log y := by
      linarith [Real.log_two_lt_d9]
    have h1 := Real.exp_le_exp.mpr hlog2
    rw [Real.exp_log (by norm_num), Real.exp_log (by positivity : 0 < y)] at h1
    exact h1
  have hfloor_y_ge2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy_ge2
  have hW₁_le_y : W₁ ≤ ⌊y⌋₊ := by
    refine Nat.le_floor ?_
    -- `W₁ ≤ log n / 12 ≤ log y`, and `log y ≤ y`!
    have h1 : (W₁ : ℝ) ≤ Real.log y := by linarith
    have h2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hprim_le : (primorial W₁ : ℝ) ≤ (4 : ℝ) ^ W₁ := by exact_mod_cast primorial_le_four_pow W₁
  have hlog_prim_le : Real.log (primorial W₁ : ℝ) ≤ (7 / 60 : ℝ) * Real.log n := by
    have h1 : Real.log (primorial W₁ : ℝ) ≤ (W₁ : ℝ) * Real.log 4 := by
      have h := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos W₁)) hprim_le
      rwa [Real.log_pow] at h
    have hlog4 : Real.log (4 : ℝ) ≤ 1.4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    have hW_nn : (0 : ℝ) ≤ (W₁ : ℝ) := by positivity
    calc Real.log (primorial W₁ : ℝ) ≤ (W₁ : ℝ) * Real.log 4 := h1
      _ ≤ (W₁ : ℝ) * 1.4 := mul_le_mul_of_nonneg_left hlog4 hW_nn
      _ ≤ (Real.log n / 12) * 1.4 := by linarith
      _ = (7 / 60 : ℝ) * Real.log n := by ring
  have hlogy1_ge : (13 / 60 : ℝ) * Real.log n ≤ Real.log y₁ := by
    dsimp only [y₁]
    rw [Real.log_div (by positivity) (Nat.cast_ne_zero.mpr (primorial_ne_zero W₁))]
    linarith
  have hy1_ge2 : (2 : ℝ) ≤ y₁ := by
    have hlog2 : Real.log 2 ≤ Real.log y₁ := by linarith [Real.log_two_lt_d9]
    have hy1_pos : 0 < y₁ := div_pos (by positivity) (Nat.cast_pos.mpr (primorial_pos W₁))
    have h1 := Real.exp_le_exp.mpr hlog2
    rw [Real.exp_log (by norm_num), Real.exp_log hy1_pos] at h1
    exact h1
  have hsigma0_pos : 0 < sigma0 W₁ k y₁ := by
    have hlb := sigma0_lower_bound (by omega : 19 ≤ W₁) hk hk_le hy1_ge2
    have hlogW_pos : 0 < Real.log (W₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < W₁))
    have hlogy1_pos : 0 < Real.log y₁ := Real.log_pos (by linarith)
    have hpos : 0 < (1 / 2 : ℝ) * (Real.log y₁ / (3.8 * (k : ℝ) * Real.log W₁)) ^ k := by positivity
    linarith
  -- Case split: does some prime `p ∣ P_tilde` cover ALL residues (`etaH W₁ H p = p`)?
  by_cases hcover : ∃ p ∈ P_tilde.primeFactors, etaH W₁ H p = p
  · -- If `etaH W₁ H p = p`, then EVERY `j` has `p ∣ F(j)`, so the sifted count is 0!
    rcases hcover with ⟨p₀, hp₀_mem, hp₀_eq⟩
    have hp₀ : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
    have hW₁_dvd : W₁ ∣ primorial W₁ := hW₁_sq.dvd_primorial
    have hP_mul : W₁ * P_tilde = primorial W₁ := Nat.mul_div_cancel' hW₁_dvd
    have hcop_WPt : Nat.Coprime W₁ P_tilde :=
      Nat.coprime_of_squarefree_mul (hP_mul.symm ▸ squarefree_primorial W₁)
    have hp₀_dvd_Pt : p₀ ∣ P_tilde := Nat.dvd_of_mem_primeFactors hp₀_mem
    have hp₀_not_W : ¬ p₀ ∣ W₁ := fun h =>
      hp₀.not_dvd_one (hcop_WPt.gcd_eq_one ▸ Nat.dvd_gcd h hp₀_dvd_Pt)
    have hp₀_le_W : p₀ ≤ W₁ :=
      hp₀.dvd_primorial_iff.mp (dvd_trans hp₀_dvd_Pt (Nat.div_dvd_of_dvd hW₁_dvd))
    have hp₀_dvd_PH : p₀ ∣ P_H :=
      Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨le_trans hp₀_le_W hW₁_le_y, hp₀⟩, hp₀_not_W⟩)
    have hemp : (Finset.Ico Jlo Jhi).filter (fun j => Nat.Coprime (∏ u ∈ H, (j * W₁ + u)) P_H) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hcop_j : Nat.Coprime (∏ u ∈ H, (j * W₁ + u)) P_H := (Finset.mem_filter.mp hj).2
      have hfull : validResidues W₁ H p₀ = Finset.range p₀ := by
        apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        rw [Finset.card_range]; exact le_of_eq hp₀_eq.symm
      have hr_mem : j % p₀ ∈ validResidues W₁ H p₀ := by
        rw [hfull]; exact Finset.mem_range.mpr (Nat.mod_lt j hp₀.pos)
      have hp_dvd_mod : p₀ ∣ ∏ u ∈ H, ((j % p₀) * W₁ + u) := (Finset.mem_filter.mp hr_mem).2
      have hp_dvd_j : p₀ ∣ ∏ u ∈ H, (j * W₁ + u) :=
        (Nat.ModEq.dvd_iff (modEq_prod_linear W₁ H (Nat.mod_modEq j p₀)) (dvd_refl p₀)).mp hp_dvd_mod
      exact hp₀.not_dvd_one (hcop_j.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_j hp₀_dvd_PH)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hprod_nn : 0 ≤ ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have heta_le : etaH W₁ H p ≤ p := by
        unfold etaH; exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
      have : (etaH W₁ H p : ℝ) / (p : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hpp.pos)]; exact_mod_cast heta_le
      linarith
    positivity
  · -- Main case: for every prime `p ∣ P_H`, `1 ≤ etaH W₁ H p < p`!
    push Not at hcover
    have hPH_sq : Squarefree P_H :=
      squarefree_prod_primes fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hPH_pf : P_H.primeFactors = (Nat.primesLE ⌊y⌋₊).filter (fun p => ¬ p ∣ W₁) :=
      Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have heta_strict : ∀ p : ℕ, p.Prime → p ∣ P_H → 1 ≤ etaH W₁ H p ∧ etaH W₁ H p < p := by
      intro p hp hpPH
      have hp_mem : p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun q => ¬ q ∣ W₁) := by
        rw [← hPH_pf]; exact Nat.mem_primeFactors.mpr ⟨hp, hpPH, hPH_sq.ne_zero⟩
      have hp_not_W : ¬ p ∣ W₁ := (Finset.mem_filter.mp hp_mem).2
      have hb := etaH_bounds hH_sub hH_card hk hp hp_not_W
      refine ⟨hb.1, ?_⟩
      by_cases hpW : p ≤ W₁
      · have hW₁_dvd : W₁ ∣ primorial W₁ := hW₁_sq.dvd_primorial
        have hP_mul : W₁ * P_tilde = primorial W₁ := Nat.mul_div_cancel' hW₁_dvd
        have hp_dvd_prim : p ∣ primorial W₁ := hp.dvd_primorial_iff.mpr hpW
        have hp_dvd_Pt : p ∣ P_tilde := by
          rw [← hP_mul] at hp_dvd_prim
          exact ((hp.coprime_iff_not_dvd.mpr hp_not_W).dvd_mul_left).mp hp_dvd_prim
        have hne : etaH W₁ H p ≠ p :=
          hcover p (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_Pt, (squarefree_primorial W₁ |>.squarefree_of_dvd (Nat.div_dvd_of_dvd hW₁_dvd)).ne_zero⟩)
        omega
      · have hgt : W₁ < p := by omega
        rw [hb.2.2.2 hgt]
        have hk_lt_W : k < W₁ := by
          have hW_pos : (0 : ℝ) < (W₁ : ℝ) := by positivity
          have hsqrt_le : Real.sqrt (W₁ : ℝ) ≤ (W₁ : ℝ) := by
            have : (1 : ℝ) ≤ (W₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ W₁)
            nlinarith [Real.sq_sqrt hW_pos.le, Real.sqrt_nonneg (W₁ : ℝ)]
          have : (k : ℝ) < (W₁ : ℝ) := by linarith
          exact_mod_cast this
        omega
    -- Construct the `SelbergSieve` instance with pushforward support `J.image F`.
    let J := Finset.Ico Jlo Jhi
    let F : ℕ → ℕ := fun j => ∏ u ∈ H, (j * W₁ + u)
    let nu_H : ArithmeticFunction ℝ :=
      ArithmeticFunction.prodPrimeFactors fun p => (etaH W₁ H p : ℝ) / (p : ℝ)
    have hnu_mult : nu_H.IsMultiplicative := by
      constructor
      · dsimp only [nu_H]
        rw [ArithmeticFunction.prodPrimeFactors_apply one_ne_zero, Nat.primeFactors_one, Finset.prod_empty]
      · intro a b hab
        by_cases ha : a = 0
        · subst ha; simp [nu_H]
        by_cases hb : b = 0
        · subst hb; simp [nu_H]
        dsimp only [nu_H]
        rw [ArithmeticFunction.prodPrimeFactors_apply (mul_ne_zero ha hb),
            ArithmeticFunction.prodPrimeFactors_apply ha,
            ArithmeticFunction.prodPrimeFactors_apply hb,
            Nat.primeFactors_mul ha hb,
            Finset.prod_union hab.disjoint_primeFactors]
    let S : SelbergSieve :=
      { support := J.image F
        prodPrimes := P_H
        prodPrimes_squarefree := hPH_sq
        weights := fun m => ((J.filter (fun j => F j = m)).card : ℝ)
        weights_nonneg := fun _ => Nat.cast_nonneg _
        totalMass := (J.card : ℝ)
        nu := nu_H
        nu_mult := hnu_mult
        nu_pos_of_prime := fun p hp hpPH => by
          have h1 := (heta_strict p hp hpPH).1
          have happly : nu_H p = (etaH W₁ H p : ℝ) / (p : ℝ) := by
            dsimp only [nu_H]
            rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
          rw [happly]
          exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hp.pos)
        nu_lt_one_of_prime := fun p hp hpPH => by
          have h2 := (heta_strict p hp hpPH).2
          have happly : nu_H p = (etaH W₁ H p : ℝ) / (p : ℝ) := by
            dsimp only [nu_H]
            rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
          rw [happly, div_lt_one (Nat.cast_pos.mpr hp.pos)]
          exact_mod_cast h2
        level := y
        one_le_level := by linarith }
    -- Step A: `S.siftedSum = #{j ∈ J | Coprime (F j) P_H}`.
    have hsift_eq : S.siftedSum =
        ((J.filter (fun j => Nat.Coprime (F j) P_H)).card : ℝ) := by
      unfold BoundingSieve.siftedSum
      simp only [S]
      rw [← Finset.sum_filter, ← Nat.cast_sum]
      congr 1
      have hmaps : ∀ j ∈ J.filter (fun j => Nat.Coprime (F j) P_H),
          F j ∈ (J.image F).filter (fun m => Nat.Coprime P_H m) := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjJ, hcop⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem F hjJ, hcop.symm⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hcop_m : Nat.Coprime m P_H := (Finset.mem_filter.mp hm).2.symm
      congr 1; ext j; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hjJ, rfl⟩; exact ⟨⟨hjJ, hcop_m⟩, rfl⟩
      · rintro ⟨⟨hjJ, _⟩, rfl⟩; exact ⟨hjJ, rfl⟩
    -- Step B: `S.multSum d = #{j ∈ J | d ∣ F j}` and `S.nu d = #(validResidues W₁ H d) / d` for `d ∣ P_H`.
    have hmult_eq : ∀ d : ℕ, S.multSum d = ((J.filter (fun j => d ∣ F j)).card : ℝ) := by
      intro d
      unfold BoundingSieve.multSum
      simp only [S]
      rw [← Finset.sum_filter, ← Nat.cast_sum]
      congr 1
      have hmaps : ∀ j ∈ J.filter (fun j => d ∣ F j), F j ∈ (J.image F).filter (fun m => d ∣ m) := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjJ, hdvd⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem F hjJ, hdvd⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hdvd_m : d ∣ m := (Finset.mem_filter.mp hm).2
      congr 1; ext j; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hjJ, rfl⟩; exact ⟨⟨hjJ, hdvd_m⟩, rfl⟩
      · rintro ⟨⟨hjJ, _⟩, rfl⟩; exact ⟨hjJ, rfl⟩
    have hnu_eq : ∀ d : ℕ, d ∣ P_H →
        S.nu d = ((validResidues W₁ H d).card : ℝ) / (d : ℝ) := by
      intro d hdP
      have hd_sq : Squarefree d := hPH_sq.squarefree_of_dvd hdP
      have hd0 : d ≠ 0 := hd_sq.ne_zero
      change nu_H d = _
      dsimp only [nu_H]
      rw [ArithmeticFunction.prodPrimeFactors_apply hd0, Finset.prod_div_distrib,
        ← Nat.cast_prod, ← Nat.cast_prod, card_validResidues_of_squarefree W₁ H hd_sq,
        Nat.prod_primeFactors_of_squarefree hd_sq]
    -- Step C: Apply `selberg_sieve_upper_bound` with `η d := (k : ℝ) ^ d.primeFactors.card`.
    have hselb := selberg_sieve_upper_bound S (fun d => (k : ℝ) ^ d.primeFactors.card) fun d₁ hd₁ d₂ hd₂ => by
      have hd1P := ((mem_selbergDivs_iff S).mp hd₁).1
      have hd2P := ((mem_selbergDivs_iff S).mp hd₂).1
      set d := Nat.lcm d₁ d₂
      have hdP : d ∣ P_H := Nat.lcm_dvd hd1P hd2P
      have hd_sq : Squarefree d := hPH_sq.squarefree_of_dvd hdP
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
      rw [BoundingSieve.rem, hmult_eq d, hnu_eq d hdP]
      have hrem_le := abs_card_poly_multiples_Ico_sub_le W₁ H Jlo Jhi hd_pos
      refine hrem_le.trans ?_
      rw [card_validResidues_of_squarefree W₁ H hd_sq, Nat.cast_prod]
      have hprod_le : ∏ p ∈ d.primeFactors, (etaH W₁ H p : ℝ) ≤ (k : ℝ) ^ d.primeFactors.card := by
        calc ∏ p ∈ d.primeFactors, (etaH W₁ H p : ℝ)
            ≤ ∏ _p ∈ d.primeFactors, (k : ℝ) := by
              refine real_prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
              have hpp := Nat.prime_of_mem_primeFactors hp
              have hpPH : p ∣ P_H := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdP
              have hp_mem : p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun q => ¬ q ∣ W₁) := by
                rw [← hPH_pf]; exact Nat.mem_primeFactors.mpr ⟨hpp, hpPH, hPH_sq.ne_zero⟩
              exact_mod_cast (etaH_bounds hH_sub hH_card hk hpp (Finset.mem_filter.mp hp_mem).2).2.1
          _ = (k : ℝ) ^ d.primeFactors.card := by rw [Finset.prod_const]
      refine hprod_le.trans ?_
      have hcard_le : d.primeFactors.card ≤ d₁.primeFactors.card + d₂.primeFactors.card := by
        have hsub : d.primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors := by
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hdvd_lcm := Nat.dvd_of_mem_primeFactors hp
          have hdvd_mul : p ∣ d₁ * d₂ := dvd_trans hdvd_lcm (Nat.lcm_dvd_mul d₁ d₂)
          rcases hpp.dvd_mul.mp hdvd_mul with h1 | h2
          · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpp, h1, (hPH_sq.squarefree_of_dvd hd1P).ne_zero⟩)
          · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpp, h2, (hPH_sq.squarefree_of_dvd hd2P).ne_zero⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rw [← pow_add]
      exact pow_le_pow_right₀ (by exact_mod_cast hk) hcard_le
    -- Step D: Remainder sum bound `(∑_{d ∈ selbergDivs S} k^{ω(d)})^2 ≤ (y * (20 * log n)^k)^2`.
    have herr_le : (∑ d ∈ selbergDivs S, (k : ℝ) ^ d.primeFactors.card) ≤ y * (20 * Real.log n) ^ k := by
      have h1 : ∑ d ∈ selbergDivs S, (k : ℝ) ^ d.primeFactors.card ≤
          y * ∑ d ∈ selbergDivs S, (k : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        rcases (mem_selbergDivs_iff S).mp hd with ⟨hdP, hd_le⟩
        have hd_pos : (0 : ℝ) < (d : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hPH_sq.ne_zero hdP))
        have hle1 : (1 : ℝ) ≤ y / (d : ℝ) := (one_le_div hd_pos).mpr hd_le
        calc (k : ℝ) ^ d.primeFactors.card
            = (k : ℝ) ^ d.primeFactors.card * 1 := (mul_one _).symm
          _ ≤ (k : ℝ) ^ d.primeFactors.card * (y / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = y * ((k : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by ring
      -- Bound `∑_{d ∈ selbergDivs S} k^{ω(d)} / d ≤ ∏_{p ∈ primesLE ⌊y⌋₊} (1 + k / p)`.
      have h2 : ∑ d ∈ selbergDivs S, (k : ℝ) ^ d.primeFactors.card / (d : ℝ) ≤
          ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + (k : ℝ) / (p : ℝ)) := by
        have hsub_div : selbergDivs S ⊆ (primorial ⌊y⌋₊).divisors := by
          intro d hd
          have hdP : d ∣ P_H := ((mem_selbergDivs_iff S).mp hd).1
          have hPH_dvd : P_H ∣ primorial ⌊y⌋₊ := by
            rw [primorial_eq_prod_primesLE]
            exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
          exact Nat.mem_divisors.mpr ⟨dvd_trans hdP hPH_dvd, primorial_ne_zero ⌊y⌋₊⟩
        have hle_prim : ∑ d ∈ selbergDivs S, (k : ℝ) ^ d.primeFactors.card / (d : ℝ) ≤
            ∑ d ∈ (primorial ⌊y⌋₊).divisors, (k : ℝ) ^ d.primeFactors.card / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun _ _ _ => by positivity
        -- Exact expansion of `∏_{p ∈ s} (1 + k / p) = ∑_{d ∣ ∏ s} k^{ω(d)} / d`.
        have hexpand : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
            ∑ d ∈ (∏ p ∈ s, p).divisors, (k : ℝ) ^ d.primeFactors.card / (d : ℝ) =
            ∏ p ∈ s, (1 + (k : ℝ) / (p : ℝ)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert p t hp_not ih =>
            intro hall
            have hpp := hall p (Finset.mem_insert_self p t)
            have ht_all : ∀ q ∈ t, q.Prime := fun q hq => hall q (Finset.mem_insert_of_mem hq)
            set Q := ∏ q ∈ t, q
            have hQ_sq : Squarefree Q := squarefree_prod_primes ht_all
            have hcop : Nat.Coprime p Q := by
              refine Nat.Coprime.prod_right fun q hq => ?_
              exact (Nat.coprime_primes hpp (ht_all q hq)).mpr (fun h => hp_not (h ▸ hq))
            rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, ← ih ht_all]
            -- Split divisors of `p * Q` into `d ∣ Q` and `p * d` with `d ∣ Q`.
            have hdiv_union : (p * Q).divisors = Q.divisors ∪ Q.divisors.image (fun d => p * d) := by
              ext m
              simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
              constructor
              · rintro ⟨hm_dvd, _⟩
                by_cases hpm : p ∣ m
                · right
                  rcases hpm with ⟨d, rfl⟩
                  refine ⟨d, ⟨?_, hQ_sq.ne_zero⟩, rfl⟩
                  exact (Nat.mul_dvd_mul_iff_left hpp.pos).mp hm_dvd
                · left
                  exact ⟨(hpp.coprime_iff_not_dvd.mpr hpm).symm.dvd_of_dvd_mul_left hm_dvd, hQ_sq.ne_zero⟩
              · rintro (⟨hmQ, _⟩ | ⟨d, ⟨hdQ, _⟩, rfl⟩)
                · exact ⟨dvd_mul_of_dvd_right hmQ p, mul_ne_zero hpp.ne_zero hQ_sq.ne_zero⟩
                · exact ⟨Nat.mul_dvd_mul_left p hdQ, mul_ne_zero hpp.ne_zero hQ_sq.ne_zero⟩
            have hdisj : Disjoint Q.divisors (Q.divisors.image (fun d => p * d)) := by
              rw [Finset.disjoint_left]
              intro m hmQ hm_im
              rcases Finset.mem_image.mp hm_im with ⟨d, _, rfl⟩
              have hpQ : p ∣ Q := dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hmQ)
              exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hpQ)
            rw [hdiv_union, Finset.sum_union hdisj,
              Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hpp.ne_zero h)]
            have hsecond : ∑ d ∈ Q.divisors, (k : ℝ) ^ (p * d).primeFactors.card / ((p * d : ℕ) : ℝ) =
                ((k : ℝ) / (p : ℝ)) * ∑ d ∈ Q.divisors, (k : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hdQ : d ∣ Q := Nat.dvd_of_mem_divisors hd
              have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hQ_sq.ne_zero hdQ
              have hp_not_d : p ∉ d.primeFactors := fun h =>
                hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (dvd_trans (Nat.dvd_of_mem_primeFactors h) hdQ))
              rw [Nat.primeFactors_mul hpp.ne_zero hd0, hpp.primeFactors, Finset.singleton_union,
                Finset.card_insert_of_notMem hp_not_d, _root_.pow_succ', Nat.cast_mul]
              ring
            rw [hsecond]; ring
        refine hle_prim.trans (le_of_eq ?_)
        rw [primorial_eq_prod_primesLE]
        exact hexpand (Nat.primesLE ⌊y⌋₊) (fun p hp => Nat.prime_of_mem_primesLE hp)
      have h3 : ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + (k : ℝ) / (p : ℝ)) ≤ (20 * Real.log n) ^ k := by
        refine (prod_one_add_k_div_prime_le hfloor_y_ge2 k).trans ?_
        apply pow_le_pow_left₀ (by positivity)
        have hfloor_le_n : ((⌊y⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
          have h1 : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le (by positivity)
          have h2 : y ≤ (n : ℝ) := by
            dsimp only [y]
            calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by
                    have : Real.log (1 : ℝ) < Real.log (n : ℝ) := by simp; linarith
                    have h1n := Real.exp_lt_exp.mpr this
                    rw [Real.exp_log zero_lt_one, Real.exp_log hn_pos] at h1n; linarith) (by norm_num)
              _ = (n : ℝ) := Real.rpow_one _
          linarith
        have hlog_le : Real.log ((⌊y⌋₊ : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by positivity) hfloor_le_n
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
    -- Step E: Main term lower bound `selbergG S ≥ (∏_{p ∣ P_tilde} (1 - η_H(p)/p)⁻¹) * sigma0 W₁ k y₁`.
    have hG_lb : (∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))⁻¹) * sigma0 W₁ k y₁ ≤
        selbergG S := by
      have hW₁_dvd : W₁ ∣ primorial W₁ := hW₁_sq.dvd_primorial
      have hP_mul : W₁ * P_tilde = primorial W₁ := Nat.mul_div_cancel' hW₁_dvd
      have hPt_sq : Squarefree P_tilde := (squarefree_primorial W₁).squarefree_of_dvd (Nat.div_dvd_of_dvd hW₁_dvd)
      have hcop_WPt : Nat.Coprime W₁ P_tilde :=
        Nat.coprime_of_squarefree_mul (hP_mul.symm ▸ squarefree_primorial W₁)
      have hPt_dvd_PH : P_tilde ∣ P_H := by
        rw [← Nat.prod_primeFactors_of_squarefree hPt_sq]
        refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_Pt := Nat.dvd_of_mem_primeFactors hp
        have hp_le_W : p ≤ W₁ := hpp.dvd_primorial_iff.mp (dvd_trans hp_Pt (Nat.div_dvd_of_dvd hW₁_dvd))
        have hp_not_W : ¬ p ∣ W₁ := fun h =>
          hpp.not_dvd_one (hcop_WPt.gcd_eq_one ▸ Nat.dvd_gcd h hp_Pt)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le_trans hp_le_W hW₁_le_y, hpp⟩, hp_not_W⟩
      -- Expand `∏_{p ∣ P_tilde} (1 - η_H(p)/p)⁻¹ = ∑_{d₁ ∣ P_tilde} S.selbergTerms d₁`.
      have hPt_sum : ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))⁻¹ =
          ∑ d₁ ∈ P_tilde.divisors, S.selbergTerms d₁ := by
        have hterm_p : ∀ p ∈ P_tilde.primeFactors,
            (1 - (etaH W₁ H p : ℝ) / (p : ℝ))⁻¹ = 1 + S.selbergTerms p := by
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp_Pt : p ∣ P_tilde := Nat.dvd_of_mem_primeFactors hp
          have hp_PH : p ∣ P_H := dvd_trans hp_Pt hPt_dvd_PH
          have hnu_p : S.nu p = (etaH W₁ H p : ℝ) / (p : ℝ) := by
            change nu_H p = _
            dsimp only [nu_H]
            rw [ArithmeticFunction.prodPrimeFactors_apply hpp.ne_zero, hpp.primeFactors, Finset.prod_singleton]
          rw [BoundingSieve.selbergTerms_apply, hpp.primeFactors, Finset.prod_singleton, hnu_p]
          have hlt1 : (etaH W₁ H p : ℝ) / (p : ℝ) < 1 := by
            rw [div_lt_one (Nat.cast_pos.mpr hpp.pos)]; exact_mod_cast (heta_strict p hpp hp_PH).2
          have hne : 1 - (etaH W₁ H p : ℝ) / (p : ℝ) ≠ 0 := by linarith
          field_simp; ring
        rw [Finset.prod_congr rfl hterm_p]
        have hprod_eq : P_tilde = ∏ p ∈ P_tilde.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hPt_sq).symm
        conv_rhs => rw [hprod_eq]
        have hexp : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
            ∏ p ∈ s, (1 + S.selbergTerms p) = ∑ d₁ ∈ (∏ p ∈ s, p).divisors, S.selbergTerms d₁ := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp [BoundingSieve.selbergTerms_isMultiplicative.map_one]
          | @insert p t hp_not ih =>
            intro hall
            have hpp := hall p (Finset.mem_insert_self p t)
            have ht_all : ∀ q ∈ t, q.Prime := fun q hq => hall q (Finset.mem_insert_of_mem hq)
            set Q := ∏ q ∈ t, q
            have hQ_sq : Squarefree Q := squarefree_prod_primes ht_all
            have hcop : Nat.Coprime p Q := by
              refine Nat.Coprime.prod_right fun q hq => ?_
              exact (Nat.coprime_primes hpp (ht_all q hq)).mpr (fun h => hp_not (h ▸ hq))
            rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, ih ht_all]
            have hdiv_union : (p * Q).divisors = Q.divisors ∪ Q.divisors.image (fun d => p * d) := by
              ext m
              simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
              constructor
              · rintro ⟨hm_dvd, _⟩
                by_cases hpm : p ∣ m
                · right; rcases hpm with ⟨d, rfl⟩
                  exact ⟨d, ⟨(Nat.mul_dvd_mul_iff_left hpp.pos).mp hm_dvd, hQ_sq.ne_zero⟩, rfl⟩
                · left; exact ⟨(hpp.coprime_iff_not_dvd.mpr hpm).symm.dvd_of_dvd_mul_left hm_dvd, hQ_sq.ne_zero⟩
              · rintro (⟨hmQ, _⟩ | ⟨d, ⟨hdQ, _⟩, rfl⟩)
                · exact ⟨dvd_mul_of_dvd_right hmQ p, mul_ne_zero hpp.ne_zero hQ_sq.ne_zero⟩
                · exact ⟨Nat.mul_dvd_mul_left p hdQ, mul_ne_zero hpp.ne_zero hQ_sq.ne_zero⟩
            have hdisj : Disjoint Q.divisors (Q.divisors.image (fun d => p * d)) := by
              rw [Finset.disjoint_left]; intro m hmQ hm_im
              rcases Finset.mem_image.mp hm_im with ⟨d, _, rfl⟩
              exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p)
                (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hmQ)))
            rw [hdiv_union, Finset.sum_union hdisj,
              Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hpp.ne_zero h)]
            have hmul : ∑ d ∈ Q.divisors, S.selbergTerms (p * d) =
                S.selbergTerms p * ∑ d ∈ Q.divisors, S.selbergTerms d := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              exact BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime
                (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd))
            rw [hmul]; ring
        exact hexp P_tilde.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      rw [hPt_sum]
      unfold sigma0 selbergG
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let Rset := (Finset.Icc 1 ⌊y₁⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r (primorial W₁))
      refine real_sum_le_sum_of_injOn (fun x => x.1 * x.2) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_product.mp hx with ⟨hd1, hr⟩
        rcases Finset.mem_filter.mp hr with ⟨hr_icc, hr_sq, hr_cop⟩
        rw [Finset.mem_Icc] at hr_icc
        have hd1_Pt : x.1 ∣ P_tilde := Nat.dvd_of_mem_divisors hd1
        have hcop_12 : Nat.Coprime x.1 x.2 :=
          (hr_cop.coprime_dvd_right (dvd_trans hd1_Pt (Nat.div_dvd_of_dvd hW₁_dvd))).symm
        -- Show `x.2 ∣ P_H`.
        have hr_dvd_PH : x.2 ∣ P_H := by
          rw [← Nat.prod_primeFactors_of_squarefree hr_sq]
          refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp_r := Nat.dvd_of_mem_primeFactors hp
          have hp_le_y1 : p ≤ ⌊y₁⌋₊ := le_trans (Nat.le_of_dvd (by omega) hp_r) hr_icc.2
          have hy1_le_y : y₁ ≤ y := by
            dsimp only [y₁]
            exact div_le_self (by positivity) (by exact_mod_cast primorial_pos W₁)
          have hp_le_y : p ≤ ⌊y⌋₊ := le_trans hp_le_y1 (Nat.floor_mono hy1_le_y)
          have hp_not_W : ¬ p ∣ W₁ := fun h =>
            hpp.not_dvd_one (hr_cop.gcd_eq_one ▸ Nat.dvd_gcd hp_r (dvd_trans h hW₁_dvd))
          exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le_y, hpp⟩, hp_not_W⟩
        have hmul_dvd : x.1 * x.2 ∣ P_H := hcop_12.mul_dvd_of_dvd_of_dvd (dvd_trans hd1_Pt hPt_dvd_PH) hr_dvd_PH
        have hmul_le : ((x.1 * x.2 : ℕ) : ℝ) ≤ y := by
          have hd1_le : (x.1 : ℝ) ≤ (primorial W₁ : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (primorial_pos W₁) (dvd_trans hd1_Pt (Nat.div_dvd_of_dvd hW₁_dvd))
          have hr_le : (x.2 : ℝ) ≤ y₁ :=
            le_trans (Nat.cast_le.mpr hr_icc.2) (Nat.floor_le (by positivity))
          calc ((x.1 * x.2 : ℕ) : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := Nat.cast_mul _ _
            _ ≤ (primorial W₁ : ℝ) * y₁ := mul_le_mul hd1_le hr_le (Nat.cast_nonneg _) (by positivity)
            _ = y := mul_div_cancel₀ y (Nat.cast_ne_zero.mpr (primorial_ne_zero W₁))
        exact (mem_selbergDivs_iff S).mpr ⟨hmul_dvd, hmul_le⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases Finset.mem_product.mp hx₁ with ⟨hd1, hr1⟩
        rcases Finset.mem_product.mp hx₂ with ⟨hd2, hr2⟩
        have h1_Pt : x₁.1 ∣ P_tilde := Nat.dvd_of_mem_divisors hd1
        have h2_Pt : x₂.1 ∣ P_tilde := Nat.dvd_of_mem_divisors hd2
        have hr1_cop : Nat.Coprime x₁.2 P_tilde :=
          (Finset.mem_filter.mp hr1).2.2.coprime_dvd_right (Nat.div_dvd_of_dvd hW₁_dvd)
        have hr2_cop : Nat.Coprime x₂.2 P_tilde :=
          (Finset.mem_filter.mp hr2).2.2.coprime_dvd_right (Nat.div_dvd_of_dvd hW₁_dvd)
        have hfst : x₁.1 = x₂.1 := by
          have g1 : Nat.gcd (x₁.1 * x₁.2) P_tilde = x₁.1 := by
            rw [hr1_cop.gcd_mul_right_cancel, Nat.gcd_eq_left h1_Pt]
          have g2 : Nat.gcd (x₂.1 * x₂.2) P_tilde = x₂.1 := by
            rw [hr2_cop.gcd_mul_right_cancel, Nat.gcd_eq_left h2_Pt]
          rw [← g1, ← g2, heq]
        have hx1_ne : x₁.1 ≠ 0 := ne_zero_of_dvd_ne_zero hPt_sq.ne_zero h1_Pt
        exact Prod.ext hfst (mul_left_cancel₀ hx1_ne (hfst ▸ heq))
      · intro x hx
        rcases Finset.mem_product.mp hx with ⟨hd1, hr⟩
        rcases Finset.mem_filter.mp hr with ⟨hr_icc, hr_sq, hr_cop⟩
        have hd1_Pt : x.1 ∣ P_tilde := Nat.dvd_of_mem_divisors hd1
        have hcop_12 : Nat.Coprime x.1 x.2 :=
          (hr_cop.coprime_dvd_right (dvd_trans hd1_Pt (Nat.div_dvd_of_dvd hW₁_dvd))).symm
        rw [BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_12]
        have hg_d1_nn : 0 ≤ S.selbergTerms x.1 :=
          (BoundingSieve.selbergTerms_pos (dvd_trans hd1_Pt hPt_dvd_PH)).le
        refine mul_le_mul_of_nonneg_left ?_ hg_d1_nn
        -- For `r = x.2` squarefree coprime to `primorial W₁`, every `p ∣ r` has `p > W₁`, so `etaH = k`,
        -- hence `S.selbergTerms r = ∏_{p ∣ r} k / (p - k) ≥ k^{ω(r)} / r`.
        rw [BoundingSieve.selbergTerms_apply]
        have hr0 : x.2 ≠ 0 := hr_sq.ne_zero
        have hnu_r : S.nu x.2 = (k : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ) := by
          change nu_H x.2 = _
          dsimp only [nu_H]
          rw [ArithmeticFunction.prodPrimeFactors_apply hr0, Finset.prod_div_distrib]
          have hnum : ∏ p ∈ x.2.primeFactors, (etaH W₁ H p : ℝ) = (k : ℝ) ^ x.2.primeFactors.card := by
            rw [← Finset.prod_const]
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hp_r := Nat.dvd_of_mem_primeFactors hp
            have hp_gt_W : W₁ < p := by
              by_contra hle
              exact hpp.not_dvd_one (hr_cop.gcd_eq_one ▸ Nat.dvd_gcd hp_r (hpp.dvd_primorial_iff.mpr (by omega)))
            have hp_not_W : ¬ p ∣ W₁ := fun h => by
              have := Nat.le_of_dvd (by omega) h; omega
            exact_mod_cast (etaH_bounds hH_sub hH_card hk hpp hp_not_W).2.2.2 hp_gt_W
          have hden : ∏ p ∈ x.2.primeFactors, (p : ℝ) = (x.2 : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr_sq]
          rw [hnum, hden]
        rw [hnu_r]
        have hprod_ge1 : 1 ≤ ∏ p ∈ x.2.primeFactors, (1 - S.nu p)⁻¹ := by
          refine real_one_le_prod fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp_r := Nat.dvd_of_mem_primeFactors hp
          have hp_gt_W : W₁ < p := by
            by_contra hle
            exact hpp.not_dvd_one (hr_cop.gcd_eq_one ▸ Nat.dvd_gcd hp_r (hpp.dvd_primorial_iff.mpr (by omega)))
          have hp_not_W : ¬ p ∣ W₁ := fun h => by
            have := Nat.le_of_dvd (by omega) h; omega
          have hnu_p : S.nu p = (k : ℝ) / (p : ℝ) := by
            change nu_H p = _
            dsimp only [nu_H]
            rw [ArithmeticFunction.prodPrimeFactors_apply hpp.ne_zero, hpp.primeFactors, Finset.prod_singleton]
            congr 1; exact_mod_cast (etaH_bounds hH_sub hH_card hk hpp hp_not_W).2.2.2 hp_gt_W
          rw [hnu_p]
          have hkp_lt1 : (k : ℝ) / (p : ℝ) < 1 := by
            rw [div_lt_one (Nat.cast_pos.mpr hpp.pos)]
            have hW_pos : (0 : ℝ) < (W₁ : ℝ) := by positivity
            have hsqrt_le : Real.sqrt (W₁ : ℝ) ≤ (W₁ : ℝ) := by
              have : (1 : ℝ) ≤ (W₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ W₁)
              nlinarith [Real.sq_sqrt hW_pos.le, Real.sqrt_nonneg (W₁ : ℝ)]
            have hp_ge : (W₁ : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt_W
            linarith
          rw [one_le_inv₀ (by linarith)]
          have : (0 : ℝ) ≤ (k : ℝ) / (p : ℝ) := by positivity
          linarith
        calc (k : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)
            = ((k : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) * 1 := (mul_one _).symm
          _ ≤ ((k : ℝ) ^ x.2.primeFactors.card / (x.2 : ℝ)) * ∏ p ∈ x.2.primeFactors, (1 - S.nu p)⁻¹ :=
              mul_le_mul_of_nonneg_left hprod_ge1 (by positivity)
      · intro l hl
        exact (BoundingSieve.selbergTerms_pos ((mem_selbergDivs_iff S).mp hl).1).le
    -- Step F: Assemble `hsift_eq`, `hselb`, `herr_le`, and `hG_lb`!
    rw [← hsift_eq]
    refine hselb.trans ?_
    have hinv_prod_pos : 0 < ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))⁻¹ := by
      refine Finset.prod_pos fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hW₁_dvd : W₁ ∣ primorial W₁ := hW₁_sq.dvd_primorial
      have hP_mul : W₁ * P_tilde = primorial W₁ := Nat.mul_div_cancel' hW₁_dvd
      have hcop_WPt : Nat.Coprime W₁ P_tilde :=
        Nat.coprime_of_squarefree_mul (hP_mul.symm ▸ squarefree_primorial W₁)
      have hp_Pt := Nat.dvd_of_mem_primeFactors hp
      have hp_not_W : ¬ p ∣ W₁ := fun h =>
        hpp.not_dvd_one (hcop_WPt.gcd_eq_one ▸ Nat.dvd_gcd h hp_Pt)
      have hp_le_W : p ≤ W₁ := hpp.dvd_primorial_iff.mp (dvd_trans hp_Pt (Nat.div_dvd_of_dvd hW₁_dvd))
      have hp_PH : p ∣ P_H := Finset.dvd_prod_of_mem id
        (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le_trans hp_le_W hW₁_le_y, hpp⟩, hp_not_W⟩)
      have hlt1 : (etaH W₁ H p : ℝ) / (p : ℝ) < 1 := by
        rw [div_lt_one (Nat.cast_pos.mpr hpp.pos)]; exact_mod_cast (heta_strict p hpp hp_PH).2
      exact inv_pos.mpr (by linarith)
    have hmain_part : S.totalMass / selbergG S ≤
        ((Finset.Ico Jlo Jhi).card : ℝ) / sigma0 W₁ k y₁ *
          (∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))) := by
      change (J.card : ℝ) / selbergG S ≤ _
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg J.card)
        (mul_pos hinv_prod_pos hsigma0_pos) hG_lb
      refine hdiv.trans (le_of_eq ?_)
      have hinv_eq : (∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))⁻¹)⁻¹ =
          ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ)) := by
        rw [← Finset.prod_inv_distrib]; simp_rw [inv_inv]
      rw [div_mul_eq_div_div, div_eq_mul_inv (J.card : ℝ), hinv_eq, div_eq_mul_inv]
      change _ = (J.card : ℝ) * (sigma0 W₁ k y₁)⁻¹ * _
      ring
    have herr_part : (∑ d ∈ selbergDivs S, (k : ℝ) ^ d.primeFactors.card) ^ 2 ≤
        (y * (20 * Real.log n) ^ k) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) herr_le 2
    linarith

/-- **Lemma 2 (`selberg_prime_crowding`, Eq. (3.16) of `Paper/main.tex`):**
There exist absolute constants `W₀ ≥ 256` and `C₀ > 0` such that for all `n ≥ N₀`, every
squarefree integer `W₁` with `W₀ ≤ W₁ ≤ (log n) / 12` and `W₁ ∣ n`, and every integer `k` with
`1 ≤ k ≤ √W₁ / 2`, the number of blocks `[j W₁, (j + 1) W₁) ⊂ [√n, n)` containing at least `k`
primes is at most
`2 * (n / W₁) * (60 * e * W₁ / log n)^k + W₁^k * n^(2/3) * (C₀ * log n)^(2 k)`. -/
theorem selberg_prime_crowding :
    ∃ (W₀ : ℕ) (C₀ : ℝ), 256 ≤ W₀ ∧ 0 < C₀ ∧
    ∃ N₀ : ℕ, ∀ (n W₁ k : ℕ), N₀ ≤ n →
      Squarefree W₁ → W₀ ≤ W₁ → (W₁ : ℝ) ≤ Real.log n / 12 → W₁ ∣ n →
      1 ≤ k → (k : ℝ) ≤ Real.sqrt W₁ / 2 →
      (((Finset.range (n / W₁)).filter (fun j : ℕ =>
          Real.sqrt n ≤ (j : ℝ) * (W₁ : ℝ) ∧
          k ≤ ((Finset.Ico (j * W₁) ((j + 1) * W₁)).filter Nat.Prime).card)).card : ℝ) ≤
        2 * (n : ℝ) / (W₁ : ℝ) * (60 * Real.exp 1 * (W₁ : ℝ) / Real.log n) ^ k +
        (W₁ : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3) * (C₀ * Real.log n) ^ (2 * k) := by
  refine ⟨10 ^ 6, 20, by decide, by norm_num, 2, ?_⟩
  intro n W₁ k hn2 hW₁_sq hW₁ hW₁_log hW₁_dvd_n hk hk_le
  set y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  set P_H : ℕ := ∏ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p => ¬ p ∣ W₁), p
  set P_tilde := primorial W₁ / W₁
  set y₁ : ℝ := y / (primorial W₁ : ℝ)
  set Jlo : ℕ := ⌈Real.sqrt n / (W₁ : ℝ)⌉₊
  set Jhi : ℕ := n / W₁
  let J := Finset.Ico Jlo Jhi
  let U := (Finset.range W₁).filter (fun u => Nat.Coprime u W₁)
  have hW₁_pos : 0 < W₁ := by omega
  have hW₁_pos_r : (0 : ℝ) < (W₁ : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_ge : (12 * 10 ^ 6 : ℝ) ≤ Real.log n := by
    have : (10 ^ 6 : ℝ) ≤ (W₁ : ℝ) := by exact_mod_cast hW₁
    linarith
  have hlogn_pos : 0 < Real.log n := by linarith
  have hlogW_pos : 0 < Real.log (W₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < W₁))
  -- Step 1: Every crowded block `j` lies in `J` and contributes to at least one `H ∈ U.powersetCard k`.
  let Crowded := (Finset.range (n / W₁)).filter (fun j : ℕ =>
    Real.sqrt n ≤ (j : ℝ) * (W₁ : ℝ) ∧
    k ≤ ((Finset.Ico (j * W₁) ((j + 1) * W₁)).filter Nat.Prime).card)
  have hsqrt_gt_y : y < Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
  have hsqrt_gt_W₁ : (W₁ : ℝ) < Real.sqrt n := by
    have h1 : (W₁ : ℝ) ≤ Real.log n / 12 := hW₁_log
    have h2 : Real.log n / 2 = Real.log (Real.sqrt n) := (Real.log_sqrt hn_pos.le).symm
    have h3 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    linarith
  have hcrowded_sub : Crowded ⊆ (U.powersetCard k).biUnion
      (fun H => J.filter (fun j => Nat.Coprime (∏ u ∈ H, (j * W₁ + u)) P_H)) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj_range, hj_ge, hk_primes⟩
    have hj_lt : j < Jhi := Finset.mem_range.mp hj_range
    have hj_ge_lo : Jlo ≤ j := by
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ hW₁_pos_r]
      exact hj_ge
    have hj_J : j ∈ J := Finset.mem_Ico.mpr ⟨hj_ge_lo, hj_lt⟩
    -- Map each prime `p ∈ [j W₁, (j+1) W₁)` to `u = p - j W₁ ∈ U`.
    let P_j := (Finset.Ico (j * W₁) ((j + 1) * W₁)).filter Nat.Prime
    let U_j := P_j.image (fun p => p - j * W₁)
    have hUj_card : U_j.card = P_j.card := by
      refine Finset.card_image_of_injOn fun p₁ h₁ p₂ h₂ heq => ?_
      have hp1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₁).1).1
      have hp2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₂).1).1
      omega
    have hUj_sub : U_j ⊆ U := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_ico, hpp⟩
      rw [Finset.mem_Ico] at hp_ico
      have hp_gt_W : W₁ < p := by
        have h1 : (j * W₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ico.1
        have h2 : (W₁ : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast h2
      have hp_not_W : ¬ p ∣ W₁ := fun h => by
        have := Nat.le_of_dvd hW₁_pos h; omega
      have hcop_pW : Nat.Coprime p W₁ := hpp.coprime_iff_not_dvd.mpr hp_not_W
      have hmod : p - j * W₁ ≡ p [MOD W₁] := by
        have hsum : (p - j * W₁) + j * W₁ = p := by omega
        have h0 : (p - j * W₁) + 0 ≡ (p - j * W₁) + j * W₁ [MOD W₁] :=
          ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left W₁ j)).add_left (p - j * W₁)).symm
        simpa [hsum] using h0
      have hp_lt_add : p < j * W₁ + W₁ := by linarith [hp_ico.2]
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.Coprime, hmod.gcd_eq]; exact hcop_pW
    -- Extract a `k`-subset `H ⊆ U_j ⊆ U`.
    obtain ⟨H, hH_sub_Uj, hH_card⟩ := Finset.exists_subset_card_eq (hUj_card ▸ hk_primes : k ≤ U_j.card)
    refine Finset.mem_biUnion.mpr ⟨H, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hH_sub_Uj hUj_sub, hH_card⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨hj_J, ?_⟩
    refine Nat.Coprime.prod_left fun u hu => ?_
    rcases Finset.mem_image.mp (hH_sub_Uj hu) with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, hpp⟩
    rw [Finset.mem_Ico] at hp_ico
    have hadd : j * W₁ + (p - j * W₁) = p := by omega
    rw [hadd]
    have hp_gt_y : ⌊y⌋₊ < p := by
      have h1 : (j * W₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ico.1
      have h2 : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le (by positivity)
      have h3 : ((⌊y⌋₊ : ℕ) : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast h3
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hqp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1
    have hq_le := Nat.le_of_mem_primesLE (Finset.mem_filter.mp hq).1
    exact (Nat.coprime_primes hpp hqp).mpr (by omega)
  -- Step 2: Sum `sieve_tuple_bound` over `H ∈ U.powersetCard k`.
  have hcrowded_le_sum : (Crowded.card : ℝ) ≤
      ∑ H ∈ U.powersetCard k,
        ((J.filter (fun j => Nat.Coprime (∏ u ∈ H, (j * W₁ + u)) P_H)).card : ℝ) := by
    have hnat : Crowded.card ≤
        ∑ H ∈ U.powersetCard k, (J.filter (fun j => Nat.Coprime (∏ u ∈ H, (j * W₁ + u)) P_H)).card :=
      le_trans (Finset.card_le_card hcrowded_sub) Finset.card_biUnion_le
    exact_mod_cast hnat
  have hsum_sieve : (∑ H ∈ U.powersetCard k,
        ((J.filter (fun j => Nat.Coprime (∏ u ∈ H, (j * W₁ + u)) P_H)).card : ℝ)) ≤
      ((J.card : ℝ) / sigma0 W₁ k y₁) *
        (∑ H ∈ U.powersetCard k, ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))) +
      ((U.powersetCard k).card : ℝ) * (y * (20 * Real.log n) ^ k) ^ 2 := by
    have hterm : ∀ H ∈ U.powersetCard k,
        ((J.filter (fun j => Nat.Coprime (∏ u ∈ H, (j * W₁ + u)) P_H)).card : ℝ) ≤
        ((J.card : ℝ) / sigma0 W₁ k y₁) *
          (∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))) +
        (y * (20 * Real.log n) ^ k) ^ 2 := by
      intro H hH
      rcases Finset.mem_powersetCard.mp hH with ⟨hHU, hH_card⟩
      have hH_sub : H ⊆ Finset.range W₁ := fun u hu => (Finset.mem_filter.mp (hHU hu)).1
      exact sieve_tuple_bound hW₁_sq hW₁ hW₁_log hk hk_le hH_sub hH_card
    calc ∑ H ∈ U.powersetCard k, ((J.filter (fun j => Nat.Coprime (∏ u ∈ H, (j * W₁ + u)) P_H)).card : ℝ)
        ≤ ∑ H ∈ U.powersetCard k, (((J.card : ℝ) / sigma0 W₁ k y₁) *
            (∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))) +
            (y * (20 * Real.log n) ^ k) ^ 2) := Finset.sum_le_sum hterm
      _ = ((J.card : ℝ) / sigma0 W₁ k y₁) *
            (∑ H ∈ U.powersetCard k, ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))) +
          ((U.powersetCard k).card : ℝ) * (y * (20 * Real.log n) ^ k) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  -- Step 3: Bound the remainder term `≤ W₁^k * n^(2/3) * (20 * log n)^(2 k)`.
  have herr_final : ((U.powersetCard k).card : ℝ) * (y * (20 * Real.log n) ^ k) ^ 2 ≤
      (W₁ : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3) * (20 * Real.log n) ^ (2 * k) := by
    have hcard_le : ((U.powersetCard k).card : ℝ) ≤ (W₁ : ℝ) ^ k := by
      rw [Finset.card_powersetCard]
      have hU_le : U.card ≤ W₁ := le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
      have h1 : Nat.choose U.card k ≤ U.card ^ k := by
        have h := factorial_mul_choose_le_pow U.card k
        have hpos : 1 ≤ k ! := Nat.factorial_pos k
        nlinarith
      have h2 : Nat.choose U.card k ≤ W₁ ^ k := le_trans h1 (Nat.pow_le_pow_left hU_le k)
      exact_mod_cast h2
    have hy2 : y ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hpow2 : ((20 * Real.log n) ^ k) ^ 2 = (20 * Real.log n) ^ (2 * k) := by
      rw [← pow_mul, mul_comm k 2]
    rw [mul_pow, hy2, hpow2]
    have hnn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * (20 * Real.log n) ^ (2 * k) := by positivity
    calc ((U.powersetCard k).card : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (20 * Real.log n) ^ (2 * k))
        ≤ (W₁ : ℝ) ^ k * ((n : ℝ) ^ ((2 : ℝ) / 3) * (20 * Real.log n) ^ (2 * k)) :=
          mul_le_mul_of_nonneg_right hcard_le hnn
      _ = (W₁ : ℝ) ^ k * (n : ℝ) ^ ((2 : ℝ) / 3) * (20 * Real.log n) ^ (2 * k) := by ring
  -- Step 4: Bound the main term `≤ 2 * (n / W₁) * (60 * e * W₁ / log n)^k`.
  have hlogy1_ge : (13 / 60 : ℝ) * Real.log n ≤ Real.log y₁ := by
    have hprim_le : (primorial W₁ : ℝ) ≤ (4 : ℝ) ^ W₁ := by exact_mod_cast primorial_le_four_pow W₁
    have hlog_prim_le : Real.log (primorial W₁ : ℝ) ≤ (7 / 60 : ℝ) * Real.log n := by
      have h1 : Real.log (primorial W₁ : ℝ) ≤ (W₁ : ℝ) * Real.log 4 := by
        have h := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos W₁)) hprim_le
        rwa [Real.log_pow] at h
      have hlog4 : Real.log (4 : ℝ) ≤ 1.4 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
      calc Real.log (primorial W₁ : ℝ) ≤ (W₁ : ℝ) * Real.log 4 := h1
        _ ≤ (W₁ : ℝ) * 1.4 := mul_le_mul_of_nonneg_left hlog4 hW₁_pos_r.le
        _ ≤ (Real.log n / 12) * 1.4 := by linarith
        _ = (7 / 60 : ℝ) * Real.log n := by ring
    dsimp only [y₁, y]
    rw [Real.log_div (by positivity) (Nat.cast_ne_zero.mpr (primorial_ne_zero W₁)), Real.log_rpow hn_pos]
    linarith
  have hy1_ge2 : (2 : ℝ) ≤ y₁ := by
    have hlog2 : Real.log 2 ≤ Real.log y₁ := by linarith [Real.log_two_lt_d9]
    have hy1_pos : 0 < y₁ := div_pos (by positivity) (Nat.cast_pos.mpr (primorial_pos W₁))
    have h1 := Real.exp_le_exp.mpr hlog2
    rw [Real.exp_log (by norm_num), Real.exp_log hy1_pos] at h1
    exact h1
  have hsigma0_lb := sigma0_lower_bound (by omega : 19 ≤ W₁) hk hk_le hy1_ge2
  have hsigma0_lb' : (1 / 2 : ℝ) * ((13 / 60 : ℝ) * Real.log n / (3.8 * (k : ℝ) * Real.log W₁)) ^ k ≤
      sigma0 W₁ k y₁ := by
    refine le_trans ?_ hsigma0_lb
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (by norm_num)
    exact div_le_div_of_nonneg_right hlogy1_ge (by positivity)
  have hsigma0_pos : 0 < sigma0 W₁ k y₁ := lt_of_lt_of_le (by positivity) hsigma0_lb'
  have hJ_le : (J.card : ℝ) ≤ (n : ℝ) / (W₁ : ℝ) := by
    rw [Nat.card_Ico]
    have h1 : Jhi - Jlo ≤ n / W₁ := Nat.sub_le _ _
    have h2 : ((n / W₁ : ℕ) : ℝ) = (n : ℝ) / (W₁ : ℝ) :=
      Nat.cast_div hW₁_dvd_n (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hW₁_pos))
    rw [← h2]; exact_mod_cast h1
  have hmain_final : ((J.card : ℝ) / sigma0 W₁ k y₁) *
      (∑ H ∈ U.powersetCard k, ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))) ≤
      2 * (n : ℝ) / (W₁ : ℝ) * (60 * Real.exp 1 * (W₁ : ℝ) / Real.log n) ^ k := by
    have hdens := sum_local_density_le (k := k) hW₁_sq hW₁
    have hstep1 : ((J.card : ℝ) / sigma0 W₁ k y₁) *
        (∑ H ∈ U.powersetCard k, ∏ p ∈ P_tilde.primeFactors, (1 - (etaH W₁ H p : ℝ) / (p : ℝ))) ≤
        ((n : ℝ) / (W₁ : ℝ) / ((1 / 2 : ℝ) * ((13 / 60 : ℝ) * Real.log n / (3.8 * (k : ℝ) * Real.log W₁)) ^ k)) *
        ((3.2 * (W₁ : ℝ) / Real.log W₁) ^ k / (k ! : ℝ)) := by
      refine mul_le_mul ?_ hdens ?_ (by positivity)
      · exact div_le_div₀ (by positivity) hJ_le (by positivity) hsigma0_lb'
      · refine Finset.sum_nonneg fun H _ => Finset.prod_nonneg fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have heta_le : etaH W₁ H p ≤ p := by
          unfold etaH; exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
        have : (etaH W₁ H p : ℝ) / (p : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr hpp.pos)]; exact_mod_cast heta_le
        linarith
    refine hstep1.trans ?_
    have hfac := div_exp_pow_le_factorial k
    have hdiv_fac : (3.2 * (W₁ : ℝ) / Real.log W₁) ^ k / (k ! : ℝ) ≤
        (3.2 * (W₁ : ℝ) / Real.log W₁) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    have hstep2 : ((n : ℝ) / (W₁ : ℝ) / ((1 / 2 : ℝ) * ((13 / 60 : ℝ) * Real.log n / (3.8 * (k : ℝ) * Real.log W₁)) ^ k)) *
          ((3.2 * (W₁ : ℝ) / Real.log W₁) ^ k / (k ! : ℝ)) ≤
        ((n : ℝ) / (W₁ : ℝ) / ((1 / 2 : ℝ) * ((13 / 60 : ℝ) * Real.log n / (3.8 * (k : ℝ) * Real.log W₁)) ^ k)) *
          ((3.2 * (W₁ : ℝ) / Real.log W₁) ^ k / ((k : ℝ) / Real.exp 1) ^ k) :=
      mul_le_mul_of_nonneg_left hdiv_fac (by positivity)
    refine hstep2.trans ?_
    have halg : ((n : ℝ) / (W₁ : ℝ) / ((1 / 2 : ℝ) * ((13 / 60 : ℝ) * Real.log n / (3.8 * (k : ℝ) * Real.log W₁)) ^ k)) *
          ((3.2 * (W₁ : ℝ) / Real.log W₁) ^ k / ((k : ℝ) / Real.exp 1) ^ k) =
        2 * (n : ℝ) / (W₁ : ℝ) * ((3.2 * 3.8 * 60 / 13) * Real.exp 1 * (W₁ : ℝ) / Real.log n) ^ k := by
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hlogW_ne : Real.log (W₁ : ℝ) ≠ 0 := ne_of_gt hlogW_pos
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn_pos
      have hexp_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      have hbase : (3.2 * (W₁ : ℝ) / Real.log W₁) /
            (((13 / 60 : ℝ) * Real.log n / (3.8 * (k : ℝ) * Real.log W₁)) * ((k : ℝ) / Real.exp 1)) =
          (3.2 * 3.8 * 60 / 13) * Real.exp 1 * (W₁ : ℝ) / Real.log n := by
        field_simp
      have hpow_alg : ∀ (x a b c : ℝ), b ≠ 0 → c ≠ 0 →
          (x / ((1 / 2 : ℝ) * b ^ k)) * (a ^ k / c ^ k) = 2 * x * (a / (b * c)) ^ k := by
        intro x a b c hb hc
        rw [div_pow, mul_pow]
        have hbk : b ^ k ≠ 0 := pow_ne_zero k hb
        have hck : c ^ k ≠ 0 := pow_ne_zero k hc
        field_simp
      rw [← hbase]
      have h1 := hpow_alg ((n : ℝ) / (W₁ : ℝ))
        (3.2 * (W₁ : ℝ) / Real.log W₁)
        ((13 / 60 : ℝ) * Real.log n / (3.8 * (k : ℝ) * Real.log W₁))
        ((k : ℝ) / Real.exp 1)
        (by positivity) (by positivity)
      rw [h1]; ring
    rw [halg]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
    have hconst : (3.2 * 3.8 * 60 / 13 : ℝ) ≤ 60 := by norm_num
    have hfac_nn : 0 ≤ Real.exp 1 * (W₁ : ℝ) / Real.log n := by positivity
    calc (3.2 * 3.8 * 60 / 13 : ℝ) * Real.exp 1 * (W₁ : ℝ) / Real.log n
        = (3.2 * 3.8 * 60 / 13 : ℝ) * (Real.exp 1 * (W₁ : ℝ) / Real.log n) := by ring
      _ ≤ 60 * (Real.exp 1 * (W₁ : ℝ) / Real.log n) := mul_le_mul_of_nonneg_right hconst hfac_nn
      _ = 60 * Real.exp 1 * (W₁ : ℝ) / Real.log n := by ring
  exact le_trans hcrowded_le_sum (le_trans hsum_sieve (add_le_add hmain_final herr_final))

end PrimeCrowding

end PrimeMTM
