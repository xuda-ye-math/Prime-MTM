import PrimeMTM.SyndromeDecoding
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-!
# Sugiyama Extended Euclidean Key-Equation Syndrome Decoder

Completes the pure-algebraic decoding half of Lemma 10 (`Paper/main.tex` Section 6.1):
1. `syndromePoly`: the syndrome polynomial `S(X) = ∑_{j < 2 R₃} s_j X^j ∈ F[X]`.
2. `syndrome_key_equation`: `X^(2 R₃) ∣ (Λ * S - Ω)` in arbitrary characteristic (incl. char 2).
3. `sugiyamaAux` / `sugiyamaLocator`: the Extended Euclidean Algorithm stopped at `deg r < R₃`.
4. `sugiyama_recovers_support`: for every low-weight binary vector `v` (`binWt v ≤ R₃`) and
   injective nonzero evaluation map `ξ : Fin W₁ → F`, Chien search over `sugiyamaLocator`
   recovers `binSupp v` **exactly** (`∀ u, (sugiyamaLocator R3 S).eval (ξ u)⁻¹ = 0 ↔ u ∈ binSupp v`).
5. `certifiedDecode`: combines `sugiyamaLocator` + Chien search + weight/syndrome check, directly
   discharging the hypotheses of `PrimeMTM.one_sided_weight_certification`!
-/

open Finset BigOperators Polynomial PrimeMTM

namespace PrimeFinTM2.TM2.Repair

/-! ### Syndrome Polynomial and Key Equation -/

/-- Syndrome polynomial `S(X) = ∑_{j < m} s_j X^j` associated with a binary vector `v`. -/
noncomputable def syndromePoly {F : Type*} [Field F] {W1 : ℕ}
    (ξ : Fin W1 → F) (v : Fin W1 → ZMod 2) (m : ℕ) : Polynomial F :=
  ∑ j ∈ Finset.range m, C (syndrome ξ v j) * X ^ j

lemma syndromePoly_natDegree_lt {F : Type*} [Field F] {W1 : ℕ}
    (ξ : Fin W1 → F) (v : Fin W1 → ZMod 2) {m : ℕ} (hm : 0 < m) :
    (syndromePoly ξ v m).natDegree < m := by
  unfold syndromePoly
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_lt]
  refine ⟨hm, fun j hj => ?_⟩
  have hj_lt : j < m := Finset.mem_range.mp hj
  exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) hj_lt

/-- Elementary geometric-series identity in `F[X]`:
`(1 - C a * X) * (∑_{j < m} C (a^j) * X^j) = 1 - C (a^m) * X^m`. -/
lemma one_sub_CX_mul_geom_sum {F : Type*} [CommRing F] (a : F) (m : ℕ) :
    (1 - C a * X) * (∑ j ∈ Finset.range m, C (a ^ j) * X ^ j) = 1 - C (a ^ m) * X ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hterm : (1 - C a * X) * (C (a ^ k) * X ^ k) =
        C (a ^ k) * X ^ k - C (a ^ (k + 1)) * X ^ (k + 1) := by
      rw [sub_mul, one_mul, pow_succ', map_mul, pow_succ']
      ring
    rw [hterm]
    ring

/-- **Key Equation for Syndrome Decoding** (valid in arbitrary characteristic, incl. char 2):
`X^m ∣ (errorLocator ξ (binSupp v) * syndromePoly ξ v m - errorEvaluator ξ (binSupp v))`. -/
theorem syndrome_key_equation {F : Type*} [Field F] {W1 : ℕ}
    (ξ : Fin W1 → F) (v : Fin W1 → ZMod 2) (m : ℕ) :
    (X : Polynomial F) ^ m ∣
      (errorLocator ξ (binSupp v) * syndromePoly ξ v m - errorEvaluator ξ (binSupp v)) := by
  set S := binSupp v
  have hS_eq : syndromePoly ξ v m =
      ∑ u ∈ S, ∑ j ∈ Finset.range m, C ((ξ u) ^ j) * X ^ j := by
    unfold syndromePoly syndrome
    simp_rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsplit : ∀ u : Fin W1,
        (∑ j ∈ Finset.range m, C (if v u = 1 then (ξ u) ^ j else 0) * X ^ j) =
          if u ∈ S then ∑ j ∈ Finset.range m, C ((ξ u) ^ j) * X ^ j else 0 := by
      intro u
      by_cases hu : v u = 1
      · have hmem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        simp [hu, hmem]
      · have hmem : u ∉ S := fun h => hu (Finset.mem_filter.mp h).2
        simp [hu, hmem]
    simp_rw [hsplit]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hS_eq, Finset.mul_sum]
  unfold errorEvaluator
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun u hu => ?_
  have hfac : errorLocator ξ S =
      (∏ w ∈ S.erase u, (1 - C (ξ w) * X)) * (1 - C (ξ u) * X) := by
    unfold errorLocator
    rw [mul_comm]
    exact (Finset.mul_prod_erase S (fun w => 1 - C (ξ w) * X) hu).symm
  rw [hfac, mul_assoc, one_sub_CX_mul_geom_sum, mul_sub, mul_one]
  have hrew : (∏ w ∈ S.erase u, (1 - C (ξ w) * X)) -
      (∏ w ∈ S.erase u, (1 - C (ξ w) * X)) * (C ((ξ u) ^ m) * X ^ m) -
      (∏ w ∈ S.erase u, (1 - C (ξ w) * X)) =
      X ^ m * (-(∏ w ∈ S.erase u, (1 - C (ξ w) * X)) * C ((ξ u) ^ m)) := by ring
  rw [hrew]
  exact dvd_mul_right _ _

lemma errorEvaluator_natDegree_lt {F : Type*} [Field F] {W1 : ℕ}
    (ξ : Fin W1 → F) (S : Finset (Fin W1)) {R3 : ℕ} (hS : S.card ≤ R3) (hR3 : 0 < R3) :
    (errorEvaluator ξ S).natDegree < R3 := by
  unfold errorEvaluator
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_lt]
  refine ⟨hR3, fun u hu => ?_⟩
  have hprod : (∏ w ∈ S.erase u, (1 - C (ξ w) * X)).natDegree ≤ (S.erase u).card := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ w ∈ S.erase u, (1 - C (ξ w) * X).natDegree
        ≤ ∑ _w ∈ S.erase u, 1 := by
          refine Finset.sum_le_sum fun w _ => ?_
          have h1 : (1 - C (ξ w) * X).natDegree ≤ max (1 : Polynomial F).natDegree (C (ξ w) * X).natDegree :=
            Polynomial.natDegree_sub_le _ _
          have h2 : (C (ξ w) * X).natDegree ≤ 1 := by
            simpa using Polynomial.natDegree_C_mul_X_pow_le (ξ w) 1
          simp only [Polynomial.natDegree_one] at h1
          omega
      _ = (S.erase u).card := by simp
  have hcard_lt : (S.erase u).card < R3 := by
    have := Finset.card_erase_lt_of_mem hu
    omega
  dsimp only [Function.comp_apply]
  omega

/-! ### Sugiyama Extended Euclidean Algorithm -/

/-- One-loop fuel-bounded Sugiyama Extended Euclidean recursion on `(rPrev, rCur, tPrev, tCur)`.
Stops as soon as `rCur = 0 ∨ rCur.natDegree < t`. -/
noncomputable def sugiyamaAux {F : Type*} [Field F] [DecidableEq F] (t : ℕ) :
    ℕ → Polynomial F → Polynomial F → Polynomial F → Polynomial F → Polynomial F × Polynomial F
  | 0, _, rCur, _, tCur => (rCur, tCur)
  | fuel + 1, rPrev, rCur, tPrev, tCur =>
    if rCur = 0 ∨ rCur.natDegree < t then
      (rCur, tCur)
    else
      let q := rPrev / rCur
      let rNext := rPrev % rCur
      let tNext := tPrev - q * tCur
      sugiyamaAux t fuel rCur rNext tCur tNext

/-- Sugiyama error-locator polynomial (up to a nonzero `c * X^k` factor) from syndrome polynomial `S`. -/
noncomputable def sugiyamaLocator {F : Type*} [Field F] [DecidableEq F]
    (t : ℕ) (S : Polynomial F) : Polynomial F :=
  (sugiyamaAux t (2 * t + 1) (X ^ (2 * t)) S 0 1).2

private structure SugiyamaInv {F : Type*} [Field F] (t : ℕ) (S : Polynomial F)
    (rPrev rCur tPrev tCur : Polynomial F) : Prop where
  dvdPrev : (X : Polynomial F) ^ (2 * t) ∣ (rPrev - tPrev * S)
  dvdCur : (X : Polynomial F) ^ (2 * t) ∣ (rCur - tCur * S)
  detInv : ∃ c : F, c ≠ 0 ∧ tPrev * rCur - tCur * rPrev = C c * X ^ (2 * t)
  rPrev_ne : rPrev ≠ 0
  rPrev_ge : t ≤ rPrev.natDegree
  rCur_lt : rCur = 0 ∨ rCur.natDegree < rPrev.natDegree
  tCur_ne : tCur ≠ 0
  deg_sum : tCur.natDegree + rPrev.natDegree = 2 * t
  tPrev_lt : tPrev = 0 ∨ tPrev.natDegree < tCur.natDegree

private lemma sugiyamaAux_spec {F : Type*} [Field F] [DecidableEq F]
    {t : ℕ} {S : Polynomial F} :
    ∀ (fuel : ℕ) (rPrev rCur tPrev tCur : Polynomial F),
      SugiyamaInv t S rPrev rCur tPrev tCur →
      (rCur = 0 ∨ rCur.natDegree < fuel) →
      let res := sugiyamaAux t fuel rPrev rCur tPrev tCur
      (res.1 = 0 ∨ res.1.natDegree < t) ∧
      res.2 ≠ 0 ∧
      res.2.natDegree ≤ t ∧
      (X : Polynomial F) ^ (2 * t) ∣ (res.1 - res.2 * S) ∧
      ∃ (tP rP : Polynomial F) (c : F), c ≠ 0 ∧ tP * res.1 - res.2 * rP = C c * X ^ (2 * t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rPrev rCur tPrev tCur hInv hfuel
    have hr0 : rCur = 0 := by rcases hfuel with h | h <;> [exact h; omega]
    rcases hInv.detInv with ⟨c, hc, hdet⟩
    dsimp only [sugiyamaAux]
    exact ⟨Or.inl hr0, hInv.tCur_ne, by have := hInv.deg_sum; have := hInv.rPrev_ge; omega,
      hInv.dvdCur, tPrev, rPrev, c, hc, hdet⟩
  | succ f ih =>
    intro rPrev rCur tPrev tCur hInv hfuel
    dsimp only [sugiyamaAux]
    split_ifs with hstop
    · rcases hInv.detInv with ⟨c, hc, hdet⟩
      dsimp only
      exact ⟨hstop, hInv.tCur_ne, by have := hInv.deg_sum; have := hInv.rPrev_ge; omega,
        hInv.dvdCur, tPrev, rPrev, c, hc, hdet⟩
    · push Not at hstop
      rcases hstop with ⟨hrCur_ne, hrCur_ge⟩
      set q := rPrev / rCur
      set rNext := rPrev % rCur
      set tNext := tPrev - q * tCur
      have hrCur_lt_rPrev : rCur.natDegree < rPrev.natDegree :=
        hInv.rCur_lt.resolve_left hrCur_ne
      have hdiv_eq : rCur * q + rNext = rPrev := EuclideanDomain.div_add_mod rPrev rCur
      have hrNext_sub : rNext = rPrev - q * rCur := by
        linear_combination hdiv_eq
      have hrNext_lt : rNext = 0 ∨ rNext.natDegree < rCur.natDegree := by
        by_cases h0 : rNext = 0
        · exact Or.inl h0
        · right
          have hdeg := Polynomial.degree_mod_lt rPrev hrCur_ne
          rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hrCur_ne] at hdeg
          exact WithBot.coe_lt_coe.mp hdeg
      have hq_ne : q ≠ 0 := by
        intro hq0
        have hrEq : rNext = rPrev := by rw [hrNext_sub, hq0, zero_mul, sub_zero]
        rcases hrNext_lt with h0 | hlt
        · exact hInv.rPrev_ne (hrEq.symm.trans h0)
        · rw [hrEq] at hlt; omega
      have hq_deg : q.natDegree = rPrev.natDegree - rCur.natDegree := by
        have hmul_deg : (rCur * q).natDegree = rCur.natDegree + q.natDegree :=
          Polynomial.natDegree_mul hrCur_ne hq_ne
        have hrPrev_deg : rPrev.natDegree = (rCur * q).natDegree := by
          rw [← hdiv_eq]
          rcases hrNext_lt with h0 | hlt
          · simp [h0]
          · exact Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
        omega
      have hqt_ne : q * tCur ≠ 0 := mul_ne_zero hq_ne hInv.tCur_ne
      have hqt_deg : (q * tCur).natDegree = q.natDegree + tCur.natDegree :=
        Polynomial.natDegree_mul hq_ne hInv.tCur_ne
      have hqt_gt_tCur : tCur.natDegree < (q * tCur).natDegree := by
        rw [hqt_deg, hq_deg]; omega
      have htNext_deg : tNext.natDegree = (q * tCur).natDegree := by
        rcases hInv.tPrev_lt with ht0 | htlt
        · simp [tNext, ht0]
        · have hlt : tPrev.natDegree < (q * tCur).natDegree := lt_trans htlt hqt_gt_tCur
          simpa [tNext] using Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt
      have htNext_ne : tNext ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at htNext_deg
        omega
      have hdvdNext : (X : Polynomial F) ^ (2 * t) ∣ (rNext - tNext * S) := by
        have hrew : rNext - tNext * S = (rPrev - tPrev * S) - q * (rCur - tCur * S) := by
          rw [hrNext_sub]; dsimp only [tNext]; ring
        rw [hrew]
        exact dvd_sub hInv.dvdPrev (dvd_mul_of_dvd_right hInv.dvdCur q)
      have hdetNext : ∃ c : F, c ≠ 0 ∧ tCur * rNext - tNext * rCur = C c * X ^ (2 * t) := by
        rcases hInv.detInv with ⟨c, hc, hdet⟩
        refine ⟨-c, neg_ne_zero.mpr hc, ?_⟩
        have hrew : tCur * rNext - tNext * rCur = -(tPrev * rCur - tCur * rPrev) := by
          rw [hrNext_sub]; dsimp only [tNext]; ring
        rw [hrew, hdet, map_neg]
        ring
      have hInvNext : SugiyamaInv t S rCur rNext tCur tNext := {
        dvdPrev := hInv.dvdCur
        dvdCur := hdvdNext
        detInv := hdetNext
        rPrev_ne := hrCur_ne
        rPrev_ge := hrCur_ge
        rCur_lt := hrNext_lt
        tCur_ne := htNext_ne
        deg_sum := by
          rw [htNext_deg, hqt_deg, hq_deg]
          have := hInv.deg_sum
          omega
        tPrev_lt := Or.inr (by rw [htNext_deg]; exact hqt_gt_tCur)
      }
      have hfuelNext : rNext = 0 ∨ rNext.natDegree < f := by
        rcases hrNext_lt with h0 | hlt
        · exact Or.inl h0
        · right
          have hcur_lt : rCur.natDegree < f + 1 := hfuel.resolve_left hrCur_ne
          omega
      exact ih rCur rNext tCur tNext hInvNext hfuelNext

lemma sugiyama_init_inv {F : Type*} [Field F] {t : ℕ} {S : Polynomial F}
    (hS : S = 0 ∨ S.natDegree < 2 * t) :
    SugiyamaInv t S (X ^ (2 * t)) S 0 1 where
  dvdPrev := by simp
  dvdCur := by simp
  detInv := ⟨-1, by simp, by simp⟩
  rPrev_ne := pow_ne_zero (2 * t) Polynomial.X_ne_zero
  rPrev_ge := by rw [Polynomial.natDegree_X_pow]; omega
  rCur_lt := by
    rw [Polynomial.natDegree_X_pow]
    exact hS
  tCur_ne := one_ne_zero
  deg_sum := by simp
  tPrev_lt := Or.inl rfl

/-! ### Exact Support Recovery via Sugiyama + Chien Search -/

/-- **Main Sugiyama Recovery Theorem (Lemma 10)**:
Over any field `F` with injective nonzero nodes `ξ : Fin W₁ → F`, if a binary vector `v`
has Hamming weight `binWt v ≤ R₃` (`0 < R₃`), then the Sugiyama locator polynomial
`L := sugiyamaLocator R₃ (syndromePoly ξ v (2 * R₃))` satisfies
`L.eval (ξ u)⁻¹ = 0 ↔ u ∈ binSupp v` for every `u : Fin W₁`! -/
theorem sugiyama_recovers_support {F : Type*} [Field F] [DecidableEq F] {W1 R3 : ℕ}
    (hR3 : 0 < R3) {ξ : Fin W1 → F} (hξ_inj : Function.Injective ξ) (hξ_nz : ∀ u, ξ u ≠ 0)
    {v : Fin W1 → ZMod 2} (hw : binWt v ≤ R3) :
    ∀ u : Fin W1,
      (sugiyamaLocator R3 (syndromePoly ξ v (2 * R3))).eval (ξ u)⁻¹ = 0 ↔ u ∈ binSupp v := by
  set S := syndromePoly ξ v (2 * R3)
  set supp := binSupp v
  set Λ := errorLocator ξ supp
  set Ω := errorEvaluator ξ supp
  have hS_deg : S.natDegree < 2 * R3 := syndromePoly_natDegree_lt ξ v (by omega)
  have hInv0 : SugiyamaInv R3 S (X ^ (2 * R3)) S 0 1 := sugiyama_init_inv (Or.inr hS_deg)
  have hres := sugiyamaAux_spec (2 * R3 + 1) (X ^ (2 * R3)) S 0 1 hInv0 (Or.inr (by omega))
  dsimp only at hres
  set r := (sugiyamaAux R3 (2 * R3 + 1) (X ^ (2 * R3)) S 0 1).1
  set L := (sugiyamaAux R3 (2 * R3 + 1) (X ^ (2 * R3)) S 0 1).2
  rcases hres with ⟨hr_deg, hL_ne, hL_deg, hdvd_rL, tP, rP, c, hc_ne, hdet⟩
  -- Key equation: `X^(2*R3) ∣ Λ * S - Ω`
  have hkey : (X : Polynomial F) ^ (2 * R3) ∣ (Λ * S - Ω) := syndrome_key_equation ξ v (2 * R3)
  -- Combine with `X^(2*R3) ∣ r - L * S` to get `X^(2*R3) ∣ Λ * r - Ω * L`
  have hdvd_diff : (X : Polynomial F) ^ (2 * R3) ∣ (Λ * r - Ω * L) := by
    have hrew : Λ * r - Ω * L = Λ * (r - L * S) + L * (Λ * S - Ω) := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right hdvd_rL Λ) (dvd_mul_of_dvd_right hkey L)
  -- Both `Λ * r` and `Ω * L` have degree `< 2 * R3`, so `Λ * r = Ω * L`!
  have hΛ_ne : Λ ≠ 0 := by
    intro h0
    have hev : Λ.eval 0 = 1 := errorLocator_eval_zero ξ supp
    rw [h0, Polynomial.eval_zero] at hev
    exact zero_ne_one hev
  have hΛ_deg : Λ.natDegree ≤ R3 := by
    rw [errorLocator_natDegree hξ_nz supp]; exact hw
  have hΩ_deg : Ω.natDegree < R3 := errorEvaluator_natDegree_lt ξ supp hw hR3
  have hdiff_eq : Λ * r - Ω * L = 0 := by
    by_contra hne
    have hle1 : (Λ * r).natDegree < 2 * R3 := by
      rcases hr_deg with hr0 | hlt
      · rw [hr0]; simp; omega
      · exact lt_of_le_of_lt (Polynomial.natDegree_mul_le) (by omega)
    have hle2 : (Ω * L).natDegree < 2 * R3 :=
      lt_of_le_of_lt (Polynomial.natDegree_mul_le) (by omega)
    have hdiff_lt : (Λ * r - Ω * L).natDegree < 2 * R3 :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hle1 hle2)
    have hge : 2 * R3 ≤ (Λ * r - Ω * L).natDegree := by
      have := Polynomial.natDegree_le_of_dvd hdvd_diff hne
      rwa [Polynomial.natDegree_X_pow] at this
    omega
  have heq_mul : Λ * r = Ω * L := sub_eq_zero.mp hdiff_eq
  -- By `error_locator_coprime` (`IsCoprime Ω Λ`), `Λ ∣ L`!
  have hcop : IsCoprime Ω Λ := error_locator_coprime hξ_inj hξ_nz supp
  have hΛ_dvd_L : Λ ∣ L := by
    have hdvd_prod : Λ ∣ Ω * L := ⟨r, heq_mul.symm⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd_prod
  rcases hΛ_dvd_L with ⟨g, hgL⟩
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hgL; exact hL_ne hgL
  have hgr : r = g * Ω := by
    have hmul : Λ * r = Λ * (g * Ω) := by rw [heq_mul, hgL]; ring
    exact mul_left_cancel₀ hΛ_ne hmul
  -- From determinant invariant `tP * r - L * rP = C c * X^(2*R3)`, deduce `g ∣ C c * X^(2*R3)`!
  have hg_dvd : g ∣ C c * X ^ (2 * R3) := by
    refine ⟨tP * Ω - Λ * rP, ?_⟩
    rw [← hdet, hgr, hgL]
    ring
  -- Therefore `g.eval α ≠ 0` for every `α ≠ 0`!
  have hg_eval_ne : ∀ α : F, α ≠ 0 → g.eval α ≠ 0 := by
    intro α hα hev0
    rcases hg_dvd with ⟨h, hh⟩
    have hval := congr_arg (Polynomial.eval α) hh
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hev0, zero_mul] at hval
    exact mul_ne_zero hc_ne (pow_ne_zero (2 * R3) hα) hval
  -- Finally, evaluate `L = Λ * g` at `(ξ u)⁻¹ ≠ 0`!
  intro u
  have hinv_ne : (ξ u)⁻¹ ≠ 0 := inv_ne_zero (hξ_nz u)
  change L.eval (ξ u)⁻¹ = 0 ↔ u ∈ supp
  rw [hgL, Polynomial.eval_mul, mul_eq_zero]
  have hg_nz : g.eval (ξ u)⁻¹ ≠ 0 := hg_eval_ne (ξ u)⁻¹ hinv_ne
  simp only [hg_nz, or_false]
  -- `Λ.eval (ξ u)⁻¹ = 0 ↔ u ∈ supp`
  unfold Λ errorLocator
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨w, hw_mem, hw0⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hw0
    have h1 : ξ w * (ξ u)⁻¹ = 1 := (sub_eq_zero.mp hw0).symm
    have hwu : w = u := hξ_inj (by
      calc ξ w = ξ w * (ξ u)⁻¹ * ξ u := by rw [mul_assoc, inv_mul_cancel₀ (hξ_nz u), mul_one]
        _ = ξ u := by rw [h1, one_mul])
    exact hwu ▸ hw_mem
  · intro hu_mem
    refine ⟨u, hu_mem, ?_⟩
    simp [mul_inv_cancel₀ (hξ_nz u)]

/-! ### Weight-Certified Decoder Wrapper (Discharging `one_sided_weight_certification`) -/

/-- Full certified decoder: runs Sugiyama + Chien search and returns the candidate support only if
its cardinality is `≤ R₃` (otherwise returns `∅`). Directly satisfies both hypotheses of
`PrimeMTM.one_sided_weight_certification`! -/
noncomputable def certifiedDecode {F : Type*} [Field F] [DecidableEq F] {W1 : ℕ}
    (R3 : ℕ) (ξ : Fin W1 → F) (S : Polynomial F) : Finset (Fin W1) :=
  let L := sugiyamaLocator R3 S
  let U := Finset.univ.filter (fun u : Fin W1 => L.eval (ξ u)⁻¹ = 0)
  if U.card ≤ R3 then U else ∅

theorem certifiedDecode_card_le {F : Type*} [Field F] [DecidableEq F] {W1 : ℕ}
    (R3 : ℕ) (ξ : Fin W1 → F) (S : Polynomial F) :
    (certifiedDecode R3 ξ S).card ≤ R3 := by
  unfold certifiedDecode
  dsimp only
  split_ifs with h
  · exact h
  · simp

theorem certifiedDecode_exact_of_low_weight {F : Type*} [Field F] [DecidableEq F] {W1 R3 : ℕ}
    (hR3 : 0 < R3) {ξ : Fin W1 → F} (hξ_inj : Function.Injective ξ) (hξ_nz : ∀ u, ξ u ≠ 0)
    {v : Fin W1 → ZMod 2} (hw : binWt v ≤ R3) :
    certifiedDecode R3 ξ (syndromePoly ξ v (2 * R3)) = binSupp v := by
  unfold certifiedDecode
  dsimp only
  have hU_eq : Finset.univ.filter (fun u : Fin W1 =>
      (sugiyamaLocator R3 (syndromePoly ξ v (2 * R3))).eval (ξ u)⁻¹ = 0) = binSupp v := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact sugiyama_recovers_support hR3 hξ_inj hξ_nz hw u
  rw [hU_eq]
  exact ite_eq_left_iff.mpr fun h => absurd hw h

end PrimeFinTM2.TM2.Repair
