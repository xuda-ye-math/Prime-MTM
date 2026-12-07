import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Primorial Wheel Moduli and Square Residue Count (Section 3.2, Lemma 1 & Section 3.3, Lemma 2)

Formalizes the wheel-modulus and combinatorial sieve foundations of `Paper/main.tex`:
1. The quadratic-residue count `rho U = ∏ p ∈ U.primeFactors, (p + 1) / 2` and the exact
   count of squares in `ZMod p` for any odd prime `p` (`card_squares_zmod_odd_prime`).
2. **Lemma 1 (`exists_block_modulus_W1`)**: using Bertrand's postulate on `⌊r⌋`, constructs a
   squarefree odd divisor `W1 ∣ U1` of an odd-prime primorial `U1 = oddPrimorial pk ≥ T`
   (with `U1 / pk < T`) satisfying `T ≤ W1 ≤ 4 * T` and `rho W1 / W1 ≤ 2 * (rho U1 / U1)`.
3. **Lemma 1 (`exists_decoupled_verification_modulus`)**: extends `W1 ∣ oddPrimorial pk` to the
   decoupled verification modulus chain `W1 ∣ W2 ∣ W3`.
4. **Lemma 2 (`choose_add_sub_one_le_pow`)**: `Nat.choose (k + e - 1) e ≤ k ^ e` for `k ≥ 1`.
-/

open Finset BigOperators

namespace PrimeMTM

/-- The number of squares modulo an odd squarefree integer `U`: `∏_{p ∣ U} (p + 1) / 2`. -/
def rho (U : ℕ) : ℕ :=
  ∏ p ∈ U.primeFactors, (p + 1) / 2

/-- For any odd prime `p`, the set of squares `{x : ZMod p | ∃ a, a^2 = x}` has
exact cardinality `(p + 1) / 2`. -/
theorem card_squares_zmod_odd_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Finset.univ.image (fun a : ZMod p => a ^ 2)).card = (p + 1) / 2 := by
  have hp_odd : p % 2 = 1 := by
    have := (Fact.out : p.Prime).eq_two_or_odd
    omega
  let f : ZMod p → ZMod p := fun a => a ^ 2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have h0_mem : (0 : ZMod p) ∈ Finset.univ.image f :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f]⟩
  have hfiber_zero : (Finset.univ.filter (fun a : ZMod p => f a = 0)).card = 1 := by
    have hset : Finset.univ.filter (fun a : ZMod p => f a = 0) = {0} := by
      ext a
      simp [f]
    rw [hset, Finset.card_singleton]
  have hfiber_nz : ∀ y ∈ (Finset.univ.image f).erase 0,
      (Finset.univ.filter (fun a : ZMod p => f a = y)).card = 2 := by
    intro y hy
    rcases Finset.mem_erase.mp hy with ⟨hy0, hyim⟩
    rcases Finset.mem_image.mp hyim with ⟨a, -, rfl⟩
    have ha0 : a ≠ 0 := by
      intro h
      apply hy0
      simp [f, h]
    have hne : a ≠ -a := by
      intro h
      have : (2 : ZMod p) * a = 0 := by
        calc (2 : ZMod p) * a = a + a := two_mul a
          _ = a + (-a) := by rw [← h]
          _ = 0 := add_neg_cancel a
      rcases mul_eq_zero.mp this with h2 | ha
      · exact h2ne h2
      · exact ha0 ha
    have hset : Finset.univ.filter (fun x : ZMod p => f x = f a) = {a, -a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f]
      constructor
      · intro hx
        have hdiff : (x - a) * (x + a) = 0 := by ring_nf; exact sub_eq_zero.mpr hx
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      · rintro (rfl | rfl) <;> ring
    rw [hset, Finset.card_pair hne]
  have hsum : (Finset.univ : Finset (ZMod p)).card =
      ∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun a : ZMod p => f a = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨f a, ⟨a, rfl⟩, rfl⟩
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter] at ha1 ha2
      exact hxy (ha1.2.symm.trans ha2.2)
  change Fintype.card (ZMod p) = _ at hsum
  rw [ZMod.card, ← Finset.add_sum_erase _ _ h0_mem, hfiber_zero,
      Finset.sum_congr rfl hfiber_nz, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem h0_mem] at hsum
  have hpos_card : 1 ≤ (Finset.univ.image f).card := Finset.one_le_card.mpr ⟨0, h0_mem⟩
  change (Finset.univ.image f).card = (p + 1) / 2
  omega

/-- Product of all odd primes `≤ y`. -/
def oddPrimorial (y : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ p ≠ 2), p

lemma oddPrimorial_pos (y : ℕ) : 0 < oddPrimorial y := by
  unfold oddPrimorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos

lemma prod_odd_of_forall_odd {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p) : Odd (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (hs a (Finset.mem_insert_self a t)).mul
      (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))

lemma oddPrimorial_odd (y : ℕ) : Odd (oddPrimorial y) := by
  unfold oddPrimorial
  apply prod_odd_of_forall_odd
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨_, hprime, hne2⟩
  exact hprime.odd_of_ne_two hne2

lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht_sq : Squarefree (∏ p ∈ t, p) := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := hs p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ht_sq⟩

lemma oddPrimorial_squarefree (y : ℕ) : Squarefree (oddPrimorial y) := by
  unfold oddPrimorial
  exact squarefree_prod_primes fun p hp => (Finset.mem_filter.mp hp).2.1

lemma dvd_oddPrimorial_of_odd_prime {p y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpy : p ≤ y) :
    p ∣ oddPrimorial y := by
  unfold oddPrimorial
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2⟩)

lemma primeFactors_div_prime_of_squarefree {U p : ℕ} (hsq : Squarefree U)
    (hp : p.Prime) (hdvd : p ∣ U) :
    (U / p).primeFactors = U.primeFactors.erase p := by
  have hU0 : U ≠ 0 := hsq.ne_zero
  have hnotdvd : ¬ p ∣ U / p := by
    intro h
    have hmul : p * p ∣ U := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc U = p * (U / p) := (Nat.mul_div_cancel' hdvd).symm
        _ = p * (p * k) := by rw [hk]
        _ = p * p * k := by ring
    exact hp.not_isUnit (hsq p hmul)
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨hq, hqdiv, -⟩
    have hqp : q ≠ p := by
      rintro rfl
      exact hnotdvd hqdiv
    exact ⟨hqp, hq, dvd_trans hqdiv (Nat.div_dvd_of_dvd hdvd), hU0⟩
  · rintro ⟨hqp, hq, hqU, -⟩
    have hqdiv : q ∣ U / p := by
      have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hqp
      have : q ∣ p * (U / p) := by rwa [Nat.mul_div_cancel' hdvd]
      exact (hcop.dvd_mul_left).mp this
    have hdiv0 : U / p ≠ 0 := by
      intro h0
      have : U = 0 := by
        calc U = p * (U / p) := (Nat.mul_div_cancel' hdvd).symm
          _ = 0 := by rw [h0, mul_zero]
      exact hU0 this
    exact ⟨hq, hqdiv, hdiv0⟩

lemma rho_div_ratio_le_two {U p : ℕ} (hsq : Squarefree U) (hp : p.Prime)
    (hp2 : p ≠ 2) (hdvd : p ∣ U) :
    ((rho (U / p) : ℝ) / ((U / p : ℕ) : ℝ)) ≤ 2 * ((rho U : ℝ) / (U : ℝ)) := by
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero)
  have hUdiv_eq : ((U / p : ℕ) : ℝ) = (U : ℝ) / (p : ℝ) := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hp.ne_zero)]
  have hp_mem : p ∈ U.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hsq.ne_zero⟩
  have hrho_eq : rho U = ((p + 1) / 2) * rho (U / p) := by
    unfold rho
    rw [primeFactors_div_prime_of_squarefree hsq hp hdvd, ← Finset.mul_prod_erase _ _ hp_mem]
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; omega
  have hhalf : (2 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) + 1 := by
    have : 2 * ((p + 1) / 2) = p + 1 := by omega
    exact_mod_cast this
  rw [hUdiv_eq, div_div_eq_mul_div]
  have hrho_cast : (rho U : ℝ) = (((p + 1) / 2 : ℕ) : ℝ) * (rho (U / p) : ℝ) := by
    exact_mod_cast hrho_eq
  rw [hrho_cast]
  have h2mul : (p : ℝ) ≤ 2 * (((p + 1) / 2 : ℕ) : ℝ) := by linarith
  have hrho_nonneg : (0 : ℝ) ≤ (rho (U / p) : ℝ) := Nat.cast_nonneg _
  calc (rho (U / p) : ℝ) * (p : ℝ) / (U : ℝ)
      ≤ (rho (U / p) : ℝ) * (2 * (((p + 1) / 2 : ℕ) : ℝ)) / (U : ℝ) := by
        apply div_le_div_of_nonneg_right _ hUpos.le
        exact mul_le_mul_of_nonneg_left h2mul hrho_nonneg
    _ = 2 * ((((p + 1) / 2 : ℕ) : ℝ) * (rho (U / p) : ℝ) / (U : ℝ)) := by ring

/-- **Lemma 1 (Squarefree Block Modulus `W₁` Construction):**
Given any real `T ≥ 1` and an odd-prime primorial `U₁ = oddPrimorial pk` with `pk` an odd
prime such that `T ≤ U₁` and `(U₁ : ℝ) / pk < T`, there exists a squarefree odd divisor
`W1 ∣ U₁` satisfying `T ≤ W1 ≤ 4 * T` and `rho W1 / W1 ≤ 2 * (rho U₁ / U₁)`. -/
theorem exists_block_modulus_W1 {T : ℝ} {pk : ℕ}
    (hT : 1 ≤ T) (hpk : pk.Prime) (_hpk2 : pk ≠ 2)
    (hge : T ≤ (oddPrimorial pk : ℝ))
    (hmin : (oddPrimorial pk : ℝ) / (pk : ℝ) < T) :
    ∃ W1 : ℕ, W1 ∣ oddPrimorial pk ∧ Squarefree W1 ∧ Odd W1 ∧
      T ≤ (W1 : ℝ) ∧ (W1 : ℝ) ≤ 4 * T ∧
      ((rho W1 : ℝ) / (W1 : ℝ)) ≤ 2 * ((rho (oddPrimorial pk) : ℝ) / (oddPrimorial pk : ℝ)) := by
  set U₁ := oddPrimorial pk
  have hU₁_sq : Squarefree U₁ := oddPrimorial_squarefree pk
  have hU₁_odd : Odd U₁ := oddPrimorial_odd pk
  have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT
  by_cases hle : (U₁ : ℝ) ≤ 4 * T
  · refine ⟨U₁, dvd_refl U₁, hU₁_sq, hU₁_odd, hge, hle, ?_⟩
    have hnonneg : (0 : ℝ) ≤ (rho U₁ : ℝ) / (U₁ : ℝ) := by positivity
    linarith
  · push Not at hle
    -- Here `4 * T < U₁`, so `r := U₁ / (2 * T)` satisfies `2 < r < pk / 2`.
    set r : ℝ := (U₁ : ℝ) / (2 * T)
    have hr_gt2 : 2 < r := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hr_lt : 2 * r < (pk : ℝ) := by
      have hpk_pos : (0 : ℝ) < (pk : ℝ) := Nat.cast_pos.mpr hpk.pos
      have h1 : (U₁ : ℝ) < T * (pk : ℝ) := (div_lt_iff₀ hpk_pos).mp hmin
      have h2 : 2 * r = (U₁ : ℝ) / T := by
        dsimp [r]; field_simp
      rw [h2, div_lt_iff₀ hT_pos]
      linarith
    -- Apply Bertrand's postulate to the integer `m := ⌊r⌋ ≥ 2`.
    set m : ℕ := ⌊r⌋₊
    have hm_ge2 : 2 ≤ m := by
      exact Nat.le_floor (le_of_lt hr_gt2)
    have hm_ne0 : m ≠ 0 := by omega
    obtain ⟨p, hp_prime, hm_lt_p, hp_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne0
    have hp_gt2 : 2 < p := lt_of_le_of_lt hm_ge2 hm_lt_p
    have hp_ne2 : p ≠ 2 := by omega
    have hr_lt_p : r < (p : ℝ) := by
      have h1 : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
      have h2 : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hm_lt_p
      linarith
    have hp_lt_2r : (p : ℝ) < 2 * r := by
      have hp_lt_2m : p < 2 * m := by
        have hodd : p % 2 = 1 := by
          have := hp_prime.eq_two_or_odd; omega
        omega
      have h2m_le : (2 * m : ℝ) ≤ 2 * r := by
        have : (m : ℝ) ≤ r := Nat.floor_le (by linarith)
        linarith
      have hp_lt_2m_real : (p : ℝ) < (2 * m : ℝ) := by exact_mod_cast hp_lt_2m
      linarith
    have hp_lt_pk : p < pk := by
      have : (p : ℝ) < (pk : ℝ) := lt_trans hp_lt_2r hr_lt
      exact_mod_cast this
    have hp_dvd : p ∣ U₁ := dvd_oddPrimorial_of_odd_prime hp_prime hp_ne2 (le_of_lt hp_lt_pk)
    refine ⟨U₁ / p, Nat.div_dvd_of_dvd hp_dvd, ?_, ?_, ?_, ?_, ?_⟩
    · exact hU₁_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd)
    · exact hU₁_odd.of_dvd_nat (Nat.div_dvd_of_dvd hp_dvd)
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      rw [Nat.cast_div hp_dvd (Nat.cast_ne_zero.mpr hp_prime.ne_zero), le_div_iff₀ hp_pos]
      have h2r_eq : 2 * r * T = (U₁ : ℝ) := by
        dsimp [r]; field_simp
      nlinarith
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      rw [Nat.cast_div hp_dvd (Nat.cast_ne_zero.mpr hp_prime.ne_zero), div_le_iff₀ hp_pos]
      have hr_eq : r * (2 * T) = (U₁ : ℝ) := by
        dsimp [r]; field_simp
      nlinarith
    · exact rho_div_ratio_le_two hU₁_sq hp_prime hp_ne2 hp_dvd

/-- Helper: `oddPrimorial a ∣ oddPrimorial b` whenever `a ≤ b`. -/
lemma oddPrimorial_dvd_oddPrimorial {a b : ℕ} (hab : a ≤ b) :
    oddPrimorial a ∣ oddPrimorial b := by
  unfold oddPrimorial
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

/-- **Lemma 1 (Decoupled Verification Modulus Chain `W₁ ∣ W₂ ∣ W₃`):**
Given a squarefree odd divisor `W1 ∣ oddPrimorial pk` and any bounds `pk ≤ pm ≤ y`,
extending `W1` by all primes in `(pk, pm]` yields `W2 := W1 * (oddPrimorial pm / oddPrimorial pk)`
which is squarefree, odd, and satisfies `W1 ∣ W2`, `W2 ∣ oddPrimorial pm`, and
`W2 ∣ oddPrimorial y` (where `W3 := oddPrimorial y`). -/
theorem exists_decoupled_verification_modulus {W1 pk pm y : ℕ}
    (hW1_dvd : W1 ∣ oddPrimorial pk) (hpk_pm : pk ≤ pm) (hpm_y : pm ≤ y) :
    ∃ W2 : ℕ, W1 ∣ W2 ∧ W2 ∣ oddPrimorial pm ∧ W2 ∣ oddPrimorial y ∧
      Squarefree W2 ∧ Odd W2 := by
  have hd1 : oddPrimorial pk ∣ oddPrimorial pm := oddPrimorial_dvd_oddPrimorial hpk_pm
  have hd2 : oddPrimorial pm ∣ oddPrimorial y := oddPrimorial_dvd_oddPrimorial hpm_y
  set Q2 := oddPrimorial pm / oddPrimorial pk
  refine ⟨W1 * Q2, dvd_mul_right W1 Q2, ?_, ?_, ?_, ?_⟩
  · have hmul : W1 * Q2 ∣ oddPrimorial pk * Q2 := Nat.mul_dvd_mul_right hW1_dvd Q2
    rwa [Nat.mul_div_cancel' hd1] at hmul
  · have hmul : W1 * Q2 ∣ oddPrimorial pk * Q2 := Nat.mul_dvd_mul_right hW1_dvd Q2
    rw [Nat.mul_div_cancel' hd1] at hmul
    exact dvd_trans hmul hd2
  · have hmul : W1 * Q2 ∣ oddPrimorial pm := by
      have h := Nat.mul_dvd_mul_right hW1_dvd Q2
      rwa [Nat.mul_div_cancel' hd1] at h
    exact (oddPrimorial_squarefree pm).squarefree_of_dvd hmul
  · have hmul : W1 * Q2 ∣ oddPrimorial pm := by
      have h := Nat.mul_dvd_mul_right hW1_dvd Q2
      rwa [Nat.mul_div_cancel' hd1] at h
    exact (oddPrimorial_odd pm).of_dvd_nat hmul

/-- **Lemma 2 (Combinatorial Divisor-Power Bound for Selberg Sieve):**
For every `k ≥ 1` and every `e : ℕ`, `Nat.choose (k + e - 1) e ≤ k ^ e`.
Used in Lemma 2 (`lem:crowding`) to bound `τ_k(p^e) ≤ k^e`. -/
theorem choose_add_sub_one_le_pow {k : ℕ} (hk : 1 ≤ k) :
    ∀ e : ℕ, Nat.choose (k + e - 1) e ≤ k ^ e := by
  intro e
  induction e with
  | zero => simp
  | succ m ih =>
    have hmul : (m + 1) * Nat.choose (k + m) (m + 1) = (k + m) * Nat.choose (k + m - 1) m := by
      have h1 := Nat.add_one_mul_choose_eq (k + m - 1) m
      have hsub : k + m - 1 + 1 = k + m := by omega
      rw [hsub] at h1
      linarith
    have hstep : (k + m) ≤ (m + 1) * k := by nlinarith
    have h1 : (m + 1) * Nat.choose (k + (m + 1) - 1) (m + 1) ≤ (m + 1) * k ^ (m + 1) := by
      have hsub2 : k + (m + 1) - 1 = k + m := by omega
      rw [hsub2, hmul, pow_succ']
      calc (k + m) * Nat.choose (k + m - 1) m
          ≤ ((m + 1) * k) * k ^ m := Nat.mul_le_mul hstep ih
        _ = (m + 1) * (k * k ^ m) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos m)

end PrimeMTM
