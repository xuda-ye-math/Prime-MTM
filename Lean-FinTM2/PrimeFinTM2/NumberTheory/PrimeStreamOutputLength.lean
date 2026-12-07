import PrimeFinTM2.Model.PrimeListEncoding
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Elementary Chebyshev Bounds, Prime-Stream Output Lengths, and Smooth Primorials

Proves unconditional elementary Chebyshev estimates and output bit-length bounds connecting
`PrimeFinTM2.Model.PrimeListEncoding` to `Mathlib.NumberTheory.Chebyshev` and `Mathlib.NumberTheory.Primorial`:

1. **Chebyshev's `θ(N)` bounds**: `∃ c₁ > 0, ∃ c₂ > 0, ∀ N ≥ 2, c₁ * N ≤ θ N ∧ θ N ≤ c₂ * N`.
2. **Prime-counting `π(N)` bounds**:
   `∃ c₁ > 0, ∃ c₂ > 0, ∀ N ≥ 2, c₁ * N / log N ≤ (primesUpTo N).length ≤ c₂ * N / log N`.
3. **Eq. (1.1) prime-stream output bit-length bounds** for `encodeNatList (primesUpTo N)`:
   - Lower bound (`Ω(N)`): `∃ c₁ > 0, ∀ N ≥ 4, c₁ * N ≤ (encodeNatList (primesUpTo N)).length`.
   - Upper bound (`O(N)`): `∃ c₂ > 0, ∀ N ≥ 2, (encodeNatList (primesUpTo N)).length ≤ c₂ * N`.
4. **Gap-encoded prime stream: output bit-length upper bound** for `encodeNatList (primeGapsUpTo N)`:
   - `∃ c > 0, ∀ N ≥ 4, (encodeNatList (primeGapsUpTo N)).length ≤ c * N * log (log N) / log N`
     via concavity of `log` (`log t ≤ t - 1`) on the telescoping prime gaps.
5. **Primorial / squarefree smooth modulus bounds** (for the odd squarefree moduli `W₁ ∣ W₂ ∣ W₃` of `lem:moduli`):
   - Exponential growth `exp (c₁ * x) ≤ primorial x ≤ exp (c₂ * x)` for `x ≥ 2`.
   - For any `B ≥ 2`, existence of a squarefree smooth primorial `W = primorial x` with
     `B ≤ W ≤ B * x`, `W ≤ B ^ 2`, and every prime factor `p ∣ W` satisfying `p ≤ C * log B`
     (plus an odd squarefree variant `W = primorial x / 2`).
-/

open Computability Finset Real
open PrimeFinTM2.Model

namespace PrimeFinTM2.NumberTheory

/-! ### 1. Bridges between `primesUpTo`, `Nat.primesLE`, `Chebyshev.theta`, and `encodingNatBool` -/

lemma primesUpTo_nodup (N : ℕ) : (primesUpTo N).Nodup := by
  unfold primesUpTo
  exact List.Nodup.filter _ List.nodup_range

lemma primesUpTo_toFinset (N : ℕ) : (primesUpTo N).toFinset = Nat.primesLE N := by
  ext p
  simp only [List.mem_toFinset, mem_primesUpTo, Nat.mem_primesLE]

lemma primesUpTo_length_eq_primeCounting (N : ℕ) :
    (primesUpTo N).length = Nat.primeCounting N := by
  rw [← List.toFinset_card_of_nodup (primesUpTo_nodup N), primesUpTo_toFinset,
    Nat.primesLE_card_eq_primeCounting]

lemma sum_primesUpTo_eq_finset_sum (N : ℕ) (f : ℕ → ℝ) :
    ((primesUpTo N).map f).sum = ∑ p ∈ Nat.primesLE N, f p := by
  have hnodup := primesUpTo_nodup N
  rw [← primesUpTo_toFinset N, List.sum_toFinset _ hnodup]

lemma sum_log_primesUpTo_eq_theta (N : ℕ) :
    ((primesUpTo N).map (fun (p : ℕ) => Real.log (p : ℝ))).sum = Chebyshev.theta N := by
  rw [sum_primesUpTo_eq_finset_sum, Chebyshev.theta_eq_sum_primesLE_log]

private lemma encodePosNum_length_bounds :
    ∀ p : PosNum,
      1 ≤ (Computability.encodePosNum p).length ∧
      2 ^ ((Computability.encodePosNum p).length - 1) ≤ (p : ℕ) ∧
      (p : ℕ) < 2 ^ (Computability.encodePosNum p).length
  | PosNum.one => by
    simp [Computability.encodePosNum]
  | PosNum.bit0 m => by
    rcases encodePosNum_length_bounds m with ⟨h1, hlo, hhi⟩
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit0]
    have hsub : (Computability.encodePosNum m).length + 1 - 1 =
        (Computability.encodePosNum m).length := by omega
    have hpow_lo : 2 ^ (Computability.encodePosNum m).length =
        2 * 2 ^ ((Computability.encodePosNum m).length - 1) := by
      cases hlen : (Computability.encodePosNum m).length with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    refine ⟨by omega, ?_, ?_⟩
    · rw [hsub, hpow_lo]; omega
    · rw [pow_succ]; omega
  | PosNum.bit1 m => by
    rcases encodePosNum_length_bounds m with ⟨h1, hlo, hhi⟩
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit1]
    have hsub : (Computability.encodePosNum m).length + 1 - 1 =
        (Computability.encodePosNum m).length := by omega
    have hpow_lo : 2 ^ (Computability.encodePosNum m).length =
        2 * 2 ^ ((Computability.encodePosNum m).length - 1) := by
      cases hlen : (Computability.encodePosNum m).length with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    refine ⟨by omega, ?_, ?_⟩
    · rw [hsub, hpow_lo]; omega
    · rw [pow_succ]; omega

lemma encodeNatBool_length_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (encodingNatBool.encode n).length ∧
    2 ^ ((encodingNatBool.encode n).length - 1) ≤ n ∧
    n < 2 ^ (encodingNatBool.encode n).length := by
  change 1 ≤ (Computability.encodeNum (n : Num)).length ∧
    2 ^ ((Computability.encodeNum (n : Num)).length - 1) ≤ n ∧
    n < 2 ^ (Computability.encodeNum (n : Num)).length
  have hcast : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases hnum : (n : Num) with
  | zero =>
    rw [hnum] at hcast
    change 0 = n at hcast
    omega
  | pos p =>
    rw [hnum] at hcast
    change (p : ℕ) = n at hcast
    rw [← hcast]
    exact encodePosNum_length_bounds p

lemma log_div_log2_le_encodeNatBool_length {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) / Real.log 2 ≤ ((encodingNatBool.encode n).length : ℝ) := by
  have hhi : (n : ℝ) < (2 : ℝ) ^ (encodingNatBool.encode n).length := by
    exact_mod_cast (encodeNatBool_length_bounds hn).2.2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  have hlog_lt : Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (encodingNatBool.encode n).length) :=
    Real.log_lt_log (by positivity) hhi
  rw [Real.log_pow] at hlog_lt
  exact hlog_lt.le

lemma encodeNatBool_length_le_log_div_log2_add_one {n : ℕ} (hn : 1 ≤ n) :
    ((encodingNatBool.encode n).length : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  rcases encodeNatBool_length_bounds hn with ⟨h1, hlo, _⟩
  have hloR : (2 : ℝ) ^ ((encodingNatBool.encode n).length - 1) ≤ (n : ℝ) := by
    exact_mod_cast hlo
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log ((2 : ℝ) ^ ((encodingNatBool.encode n).length - 1)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hloR
  rw [Real.log_pow, Nat.cast_sub h1, Nat.cast_one] at hlog_le
  have hdiv : ((encodingNatBool.encode n).length : ℝ) - 1 ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  linarith

/-! ### 2. Explicit Elementary Chebyshev Bounds for `θ(N)` and `π(N)` -/

/-- Elementary bound `log x ≤ 2 * √x` for all `x > 0`. -/
lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  linarith

/-- Chebyshev upper bound on `θ(N)` for all `N : ℕ`. -/
theorem theta_upper_bound (N : ℕ) : Chebyshev.theta N ≤ Real.log 4 * (N : ℝ) :=
  Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)

/-- Chebyshev lower bound on `θ(N)` for all `N ≥ 2`. -/
theorem theta_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 2 ≤ N → c₁ * (N : ℝ) ≤ Chebyshev.theta N := by
  obtain ⟨C₀, hC₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set C : ℝ := max 0 C₀
  have hC_nonneg : 0 ≤ C := le_max_left 0 C₀
  have hdiff : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ C * Real.sqrt x := fun x =>
    (hC₀ x).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C₀) (Real.sqrt_nonneg x))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := (C + 4) / (Real.log 2 / 2)
  have hK_nonneg : 0 ≤ K := by positivity
  set N₀ : ℕ := Nat.ceil (K ^ 2) + 2
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  refine ⟨min (Real.log 2 / 2) (Real.log 2 / (N₀ : ℝ)), ?_, ?_⟩
  · exact lt_min (by positivity) (by positivity)
  · intro N hN
    by_cases hbig : N₀ ≤ N
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hK_le_sqrt : K ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt hK_nonneg hN_pos.le]
        have hceil : K ^ 2 ≤ (Nat.ceil (K ^ 2) : ℝ) := Nat.le_ceil _
        have hN₀_le : (Nat.ceil (K ^ 2) : ℝ) ≤ (N : ℝ) := by
          have : Nat.ceil (K ^ 2) ≤ N := le_trans (Nat.le_add_right _ 2) hbig
          exact_mod_cast this
        exact hceil.trans hN₀_le
      have hlog_succ : Real.log ((N : ℝ) + 1) ≤ 4 * Real.sqrt (N : ℝ) := by
        have h1 : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) :=
          log_le_two_mul_sqrt (by positivity)
        have h2 : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt (N : ℝ) := by
          have hle : (N : ℝ) + 1 ≤ 4 * (N : ℝ) := by
            have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            linarith
          calc Real.sqrt ((N : ℝ) + 1)
              ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt hle
            _ = Real.sqrt 4 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) _
            _ = 2 * Real.sqrt (N : ℝ) := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have hpsi : (N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1) ≤ Chebyshev.psi N :=
        Chebyshev.psi_ge N
      have hpsi_sub := hdiff (N : ℝ)
      have herr : (C + 4) * Real.sqrt (N : ℝ) ≤ (Real.log 2 / 2) * (N : ℝ) := by
        have hKmul : C + 4 = (Real.log 2 / 2) * K := by
          dsimp [K]
          field_simp [hlog2_pos.ne']
        calc (C + 4) * Real.sqrt (N : ℝ)
            = (Real.log 2 / 2) * K * Real.sqrt (N : ℝ) := by rw [hKmul]
          _ ≤ (Real.log 2 / 2) * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
              have h1 : (Real.log 2 / 2) * K ≤ (Real.log 2 / 2) * Real.sqrt (N : ℝ) :=
                mul_le_mul_of_nonneg_left hK_le_sqrt (by positivity)
              exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = (Real.log 2 / 2) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
          _ = (Real.log 2 / 2) * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
      have htheta_half : (Real.log 2 / 2) * (N : ℝ) ≤ Chebyshev.theta N := by linarith
      calc min (Real.log 2 / 2) (Real.log 2 / (N₀ : ℝ)) * (N : ℝ)
          ≤ (Real.log 2 / 2) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)
        _ ≤ Chebyshev.theta N := htheta_half
    · have hlt : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_of_not_ge hbig)
      have htheta2 : Real.log 2 ≤ Chebyshev.theta N := by
        have h2 : Chebyshev.theta 2 = Real.log 2 := by
          rw [Chebyshev.theta_eq_log_primorial]
          simp [primorial_two]
        have hmono : Chebyshev.theta 2 ≤ Chebyshev.theta N :=
          Chebyshev.theta_mono (by exact_mod_cast hN)
        linarith
      calc min (Real.log 2 / 2) (Real.log 2 / (N₀ : ℝ)) * (N : ℝ)
          ≤ (Real.log 2 / (N₀ : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N)
        _ ≤ (Real.log 2 / (N₀ : ℝ)) * (N₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hlt (by positivity)
        _ = Real.log 2 := div_mul_cancel₀ _ hN₀_pos.ne'
        _ ≤ Chebyshev.theta N := htheta2

/-- Combined elementary Chebyshev lower and upper bounds for `θ(N)` for all `N ≥ 2`. -/
theorem chebyshev_theta_bounds :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ N : ℕ, 2 ≤ N → c₁ * (N : ℝ) ≤ Chebyshev.theta N ∧ Chebyshev.theta N ≤ c₂ * (N : ℝ) := by
  obtain ⟨c₁, hc₁, hlo⟩ := theta_lower_bound
  refine ⟨c₁, hc₁, Real.log 4, Real.log_pos (by norm_num), fun N hN => ?_⟩
  exact ⟨hlo N hN, theta_upper_bound N⟩

/-- Explicit elementary Chebyshev upper bound on `π(N) = (primesUpTo N).length` for all `N ≥ 2`. -/
theorem primeCounting_upper_bound {N : ℕ} (hN : 2 ≤ N) :
    ((primesUpTo N).length : ℝ) ≤ (2 * Real.log 4 + 2) * (N : ℝ) / Real.log (N : ℝ) := by
  rw [primesUpTo_length_eq_primeCounting]
  have h1lt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos h1lt
  have hpi := Chebyshev.pi_le_log4_mul_div (x := (N : ℝ)) h1lt
  rw [Nat.floor_natCast, Real.log_sqrt hN_pos.le] at hpi
  have hterm1 : Real.log 4 * (N : ℝ) / (Real.log (N : ℝ) / 2) =
      2 * Real.log 4 * (N : ℝ) / Real.log (N : ℝ) := by
    field_simp [hlogN_pos.ne']
  have hterm2 : Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN_pos]
    have hlog := log_le_two_mul_sqrt hN_pos
    calc Real.sqrt (N : ℝ) * Real.log (N : ℝ)
        ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = 2 * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
  calc (Nat.primeCounting N : ℝ)
      ≤ Real.log 4 * (N : ℝ) / (Real.log (N : ℝ) / 2) + Real.sqrt (N : ℝ) := hpi
    _ ≤ 2 * Real.log 4 * (N : ℝ) / Real.log (N : ℝ) + 2 * (N : ℝ) / Real.log (N : ℝ) := by
        rw [hterm1]; linarith
    _ = (2 * Real.log 4 + 2) * (N : ℝ) / Real.log (N : ℝ) := by ring

/-- Elementary Chebyshev lower bound on `π(N) = (primesUpTo N).length` for all `N ≥ 2`. -/
theorem primeCounting_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 2 ≤ N →
      c₁ * (N : ℝ) / Real.log (N : ℝ) ≤ ((primesUpTo N).length : ℝ) := by
  obtain ⟨c₁, hc₁, hlo⟩ := theta_lower_bound
  refine ⟨c₁, hc₁, fun N hN => ?_⟩
  rw [primesUpTo_length_eq_primeCounting]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [div_le_iff₀ hlogN_pos]
  exact (hlo N hN).trans (Chebyshev.theta_le_pi_mul_log N)

/-- Combined elementary Chebyshev lower and upper bounds for `π(N) = (primesUpTo N).length`. -/
theorem chebyshev_primeCounting_bounds :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ N : ℕ, 2 ≤ N →
        c₁ * (N : ℝ) / Real.log (N : ℝ) ≤ ((primesUpTo N).length : ℝ) ∧
        ((primesUpTo N).length : ℝ) ≤ c₂ * (N : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨c₁, hc₁, hlo⟩ := primeCounting_lower_bound
  have hc₂ : 0 < 2 * Real.log 4 + 2 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  exact ⟨c₁, hc₁, 2 * Real.log 4 + 2, hc₂, fun N hN => ⟨hlo N hN, primeCounting_upper_bound hN⟩⟩

/-! ### 3. Eq. (1.1) Output Bit-Length Lower and Upper Bounds for `encodeNatList (primesUpTo N)` -/

lemma encodeNatList_length_cast (L : List ℕ) :
    ((encodeNatList L).length : ℝ) =
      (L.map (fun x => ((encodingNatBool.encode x).length : ℝ) + 1)).sum := by
  rw [encodeNatList_length]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Lower comparison: `(encodeNatList (primesUpTo N)).length ≥ θ(N) / log 2`. -/
theorem theta_div_log2_le_encodeNatList_primesUpTo (N : ℕ) :
    Chebyshev.theta N / Real.log 2 ≤ ((encodeNatList (primesUpTo N)).length : ℝ) := by
  rw [encodeNatList_length_cast, sum_primesUpTo_eq_finset_sum,
    Chebyshev.theta_eq_sum_primesLE_log, Finset.sum_div]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primesLE hp).one_le
  linarith [log_div_log2_le_encodeNatBool_length hp1]

/-- Upper comparison: `(encodeNatList (primesUpTo N)).length ≤ 3 * θ(N) / log 2`. -/
theorem encodeNatList_primesUpTo_le_three_theta_div_log2 (N : ℕ) :
    ((encodeNatList (primesUpTo N)).length : ℝ) ≤ 3 * Chebyshev.theta N / Real.log 2 := by
  rw [encodeNatList_length_cast, sum_primesUpTo_eq_finset_sum,
    Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, Finset.sum_div]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Finset.sum_le_sum fun p hp => ?_
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesLE hp).two_le
  have hp1 : 1 ≤ p := le_trans (by decide) hp2
  have h1le : 1 ≤ Real.log (p : ℝ) / Real.log 2 := by
    rw [one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hp2)
  have hlen := encodeNatBool_length_le_log_div_log2_add_one hp1
  have hmul : 3 * Real.log (p : ℝ) / Real.log 2 = 3 * (Real.log (p : ℝ) / Real.log 2) := by ring
  linarith

/-- Eq. (1.1) output bit-length `Ω(N)` lower bound for all `N ≥ 2`. -/
theorem encodeNatList_primesUpTo_lower_bound_ge_two :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 2 ≤ N →
      c₁ * (N : ℝ) ≤ ((encodeNatList (primesUpTo N)).length : ℝ) := by
  obtain ⟨c₁, hc₁, hlo⟩ := theta_lower_bound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c₁ / Real.log 2, by positivity, fun N hN => ?_⟩
  calc (c₁ / Real.log 2) * (N : ℝ)
      = (c₁ * (N : ℝ)) / Real.log 2 := by ring
    _ ≤ Chebyshev.theta N / Real.log 2 :=
        div_le_div_of_nonneg_right (hlo N hN) hlog2_pos.le
    _ ≤ ((encodeNatList (primesUpTo N)).length : ℝ) :=
        theta_div_log2_le_encodeNatList_primesUpTo N

/-- Eq. (1.1) output bit-length `Ω(N)` lower bound for all `N ≥ 4` (Theorem 1 lower bound). -/
theorem encodeNatList_primesUpTo_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 4 ≤ N →
      c₁ * (N : ℝ) ≤ ((encodeNatList (primesUpTo N)).length : ℝ) := by
  obtain ⟨c₁, hc₁, hlo⟩ := encodeNatList_primesUpTo_lower_bound_ge_two
  exact ⟨c₁, hc₁, fun N hN => hlo N (by omega)⟩

/-- Eq. (1.1) output bit-length `O(N)` upper bound with explicit constant `6` for all `N ≥ 2`. -/
theorem encodeNatList_primesUpTo_le_six_mul (N : ℕ) :
    ((encodeNatList (primesUpTo N)).length : ℝ) ≤ 6 * (N : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  calc ((encodeNatList (primesUpTo N)).length : ℝ)
      ≤ 3 * Chebyshev.theta N / Real.log 2 :=
        encodeNatList_primesUpTo_le_three_theta_div_log2 N
    _ ≤ 3 * (Real.log 4 * (N : ℝ)) / Real.log 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (theta_upper_bound N) (by norm_num)) hlog2_pos.le
    _ = 6 * (N : ℝ) := by rw [hlog4]; field_simp [hlog2_pos.ne']; ring

/-- Eq. (1.1) output bit-length `O(N)` upper bound for all `N ≥ 2`. -/
theorem encodeNatList_primesUpTo_upper_bound :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ N : ℕ, 2 ≤ N →
      ((encodeNatList (primesUpTo N)).length : ℝ) ≤ c₂ * (N : ℝ) :=
  ⟨6, by norm_num, fun N _ => encodeNatList_primesUpTo_le_six_mul N⟩

/-! ### 4. Gap-Encoded Prime Stream: Output Bit-Length Upper Bound `O(N log log N / log N)` -/

private lemma gapEncodeAux_length (prev : ℕ) :
    ∀ xs : List ℕ, (gapEncodeAux prev xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [gapEncodeAux, List.length_cons]
    rw [gapEncodeAux_length x xs]

/-- `primeGapsUpTo N` has the exact same length as `primesUpTo N` (namely `π(N)`). -/
theorem primeGapsUpTo_length (N : ℕ) :
    (primeGapsUpTo N).length = (primesUpTo N).length := by
  unfold primeGapsUpTo
  cases h : primesUpTo N with
  | nil => rfl
  | cons p ps =>
    simp only [List.length_cons]
    rw [gapEncodeAux_length]

private lemma gapEncodeAux_pos :
    ∀ (prev : ℕ) (xs : List ℕ),
      xs.Pairwise (· < ·) → (∀ x ∈ xs, prev < x) →
      ∀ g ∈ gapEncodeAux prev xs, 1 ≤ g
  | _, [], _, _, _, hg => by simp [gapEncodeAux] at hg
  | prev, x :: xs, hpw, hgt, g, hg => by
    simp only [gapEncodeAux, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · have hpx : prev < x := hgt x (by simp)
      omega
    · exact gapEncodeAux_pos x xs (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1 g hg'

/-- Every entry in `primeGapsUpTo N` is strictly positive (`≥ 1`). -/
theorem primeGapsUpTo_pos {N g : ℕ} (hg : g ∈ primeGapsUpTo N) : 1 ≤ g := by
  unfold primeGapsUpTo at hg
  have hpw := primesUpTo_pairwise_lt N
  cases h : primesUpTo N with
  | nil =>
    rw [h] at hg
    simp at hg
  | cons p ps =>
    rw [h] at hg hpw
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg'
    · have hg_mem : g ∈ primesUpTo N := by rw [h]; simp
      exact (mem_primesUpTo.mp hg_mem).2.one_le
    · exact gapEncodeAux_pos p ps (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1 g hg'

private lemma add_sum_gapEncodeAux_le :
    ∀ (prev : ℕ) (xs : List ℕ) (N : ℕ),
      prev ≤ N → xs.Pairwise (· < ·) → (∀ x ∈ xs, prev < x) → (∀ x ∈ xs, x ≤ N) →
      prev + (gapEncodeAux prev xs).sum ≤ N
  | prev, [], _, hprev, _, _, _ => by
    simp [gapEncodeAux, hprev]
  | prev, x :: xs, N, _, hpw, hgt, hle => by
    have hpx : prev < x := hgt x (by simp)
    have hxN : x ≤ N := hle x (by simp)
    have hxs_le : ∀ y ∈ xs, y ≤ N := fun y hy => hle y (by simp [hy])
    have ih := add_sum_gapEncodeAux_le x xs N hxN
      (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1 hxs_le
    simp only [gapEncodeAux, List.sum_cons]
    omega

/-- The entries of `primeGapsUpTo N` telescope to the largest prime `≤ N`, hence sum to `≤ N`. -/
theorem primeGapsUpTo_sum_le (N : ℕ) : (primeGapsUpTo N).sum ≤ N := by
  unfold primeGapsUpTo
  have hpw := primesUpTo_pairwise_lt N
  cases h : primesUpTo N with
  | nil => simp
  | cons p ps =>
    rw [h] at hpw
    have hp_le : p ≤ N := (mem_primesUpTo.mp (by rw [h]; simp)).1
    have hps_le : ∀ x ∈ ps, x ≤ N := fun x hx => (mem_primesUpTo.mp (by rw [h]; simp [hx])).1
    simp only [List.sum_cons]
    exact add_sum_gapEncodeAux_le p ps N hp_le
      (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1 hps_le

private lemma list_map_le_sum {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private lemma list_sum_const_add_div (L : List ℕ) (a μ : ℝ) :
    (L.map (fun (g : ℕ) => a + (g : ℝ) / μ)).sum =
      (L.length : ℝ) * a + (L.sum : ℝ) / μ := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- Concavity / Jensen upper bound for `∑_{g ∈ L} log g` via the tangent inequality
`log (g / μ) ≤ g / μ - 1` at `μ = S / L.length`. -/
theorem sum_log_le_mul_log_div (L : List ℕ) (S : ℝ)
    (hL_ne : L ≠ []) (hL_pos : ∀ g ∈ L, 1 ≤ g)
    (hS_pos : 0 < S) (hsum : (L.sum : ℝ) ≤ S) :
    (L.map (fun (g : ℕ) => Real.log (g : ℝ))).sum ≤
      (L.length : ℝ) * Real.log (S / (L.length : ℝ)) := by
  have hk_pos : (0 : ℝ) < (L.length : ℝ) := by
    exact_mod_cast List.length_pos_of_ne_nil hL_ne
  set μ : ℝ := S / (L.length : ℝ)
  have hμ_pos : 0 < μ := div_pos hS_pos hk_pos
  have hpt : ∀ g ∈ L, Real.log (g : ℝ) ≤ (Real.log μ - 1) + (g : ℝ) / μ := by
    intro g hg
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by have := hL_pos g hg; omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hg_pos hμ_pos)
    rw [Real.log_div hg_pos.ne' hμ_pos.ne'] at hlog
    linarith
  have hsum_le := list_map_le_sum L (fun (g : ℕ) => Real.log (g : ℝ))
    (fun (g : ℕ) => (Real.log μ - 1) + (g : ℝ) / μ) hpt
  rw [list_sum_const_add_div] at hsum_le
  have hdiv_le : (L.sum : ℝ) / μ ≤ (L.length : ℝ) := by
    calc (L.sum : ℝ) / μ
        ≤ S / μ := div_le_div_of_nonneg_right hsum hμ_pos.le
      _ = (L.length : ℝ) := by
          dsimp [μ]
          field_simp [hk_pos.ne', hS_pos.ne']
  linarith

/-- Theorem 2 output bit-length upper bound:
`((encodeNatList (primeGapsUpTo N)).length : ℝ) ≤ c * N * log (log N) / log N` for all `N ≥ 4`. -/
theorem encodeNatList_primeGapsUpTo_upper_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 4 ≤ N →
      ((encodeNatList (primeGapsUpTo N)).length : ℝ) ≤
        c * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hpi⟩ := chebyshev_primeCounting_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hone_lt_log4 : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  set δ : ℝ := Real.log (Real.log 4)
  have hδ_pos : 0 < δ := Real.log_pos hone_lt_log4
  set A : ℝ := |Real.log c₁| / Real.log 2 + 2
  have hA_nonneg : 0 ≤ A := by positivity
  set C : ℝ := c₂ * (1 / Real.log 2 + A / δ)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog4_le : Real.log 4 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by linarith) hlog4_le
  have hδ_le_loglogN : δ ≤ Real.log (Real.log (N : ℝ)) :=
    Real.log_le_log (by linarith) hlog4_le
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le hδ_pos hδ_le_loglogN
  set G := primeGapsUpTo N
  have hG_len : G.length = (primesUpTo N).length := primeGapsUpTo_length N
  have hpi_lo : c₁ * (N : ℝ) / Real.log (N : ℝ) ≤ (G.length : ℝ) := by
    rw [hG_len]; exact (hpi N hN2).1
  have hpi_hi : (G.length : ℝ) ≤ c₂ * (N : ℝ) / Real.log (N : ℝ) := by
    rw [hG_len]; exact (hpi N hN2).2
  have hk_pos : (0 : ℝ) < (G.length : ℝ) :=
    lt_of_lt_of_le (by positivity) hpi_lo
  have hG_ne : G ≠ [] := by
    intro hnil
    rw [hnil] at hk_pos
    simp at hk_pos
  -- Step 1: Bound `encodeNatList G` length in terms of `∑ log g + 2 * k`.
  have hlen_le : ((encodeNatList G).length : ℝ) ≤
      (G.map (fun (g : ℕ) => Real.log (g : ℝ))).sum / Real.log 2 + 2 * (G.length : ℝ) := by
    rw [encodeNatList_length_cast]
    have hpt : ∀ g ∈ G,
        ((encodingNatBool.encode g).length : ℝ) + 1 ≤
          2 + Real.log (g : ℝ) / Real.log 2 := by
      intro g hg
      have := encodeNatBool_length_le_log_div_log2_add_one (primeGapsUpTo_pos hg)
      linarith
    have hsum1 := list_map_le_sum G
      (fun (g : ℕ) => ((encodingNatBool.encode g).length : ℝ) + 1)
      (fun (g : ℕ) => 2 + Real.log (g : ℝ) / Real.log 2) hpt
    have hsum_eq : (G.map (fun (g : ℕ) => 2 + Real.log (g : ℝ) / Real.log 2)).sum =
        2 * (G.length : ℝ) + (G.map (fun (g : ℕ) => Real.log (g : ℝ))).sum / Real.log 2 := by
      clear hsum1 hpt
      induction G with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [ih]
        ring
    linarith
  -- Step 2: Apply concavity (`sum_log_le_mul_log_div`) with `S = N`.
  have hjensen : (G.map (fun (g : ℕ) => Real.log (g : ℝ))).sum ≤
      (G.length : ℝ) * Real.log ((N : ℝ) / (G.length : ℝ)) :=
    sum_log_le_mul_log_div G (N : ℝ) hG_ne (fun g hg => primeGapsUpTo_pos hg) hN_pos
      (by exact_mod_cast primeGapsUpTo_sum_le N)
  -- Step 3: Upper-bound `log (N / k)` using the lower bound `k ≥ c₁ * N / log N`.
  have hratio_le : (N : ℝ) / (G.length : ℝ) ≤ Real.log (N : ℝ) / c₁ := by
    rw [div_le_div_iff₀ hk_pos hc₁]
    have hmul : c₁ * (N : ℝ) ≤ (G.length : ℝ) * Real.log (N : ℝ) :=
      (div_le_iff₀ hlogN_pos).mp hpi_lo
    linarith
  have hlog_ratio : Real.log ((N : ℝ) / (G.length : ℝ)) ≤
      Real.log (Real.log (N : ℝ)) + |Real.log c₁| := by
    have h1 : Real.log ((N : ℝ) / (G.length : ℝ)) ≤ Real.log (Real.log (N : ℝ) / c₁) :=
      Real.log_le_log (div_pos hN_pos hk_pos) hratio_le
    rw [Real.log_div hlogN_pos.ne' hc₁.ne'] at h1
    have hneg : -Real.log c₁ ≤ |Real.log c₁| := neg_le_abs _
    linarith
  -- Step 4: Absorb the additive constant `A` into `(A / δ) * log (log N)`.
  have hfactor : Real.log ((N : ℝ) / (G.length : ℝ)) / Real.log 2 + 2 ≤
      (1 / Real.log 2 + A / δ) * Real.log (Real.log (N : ℝ)) := by
    have h1 : Real.log ((N : ℝ) / (G.length : ℝ)) / Real.log 2 + 2 ≤
        Real.log (Real.log (N : ℝ)) / Real.log 2 + A := by
      dsimp [A]
      have hdiv := div_le_div_of_nonneg_right hlog_ratio hlog2_pos.le
      rw [add_div] at hdiv
      linarith
    have hA_le : A ≤ (A / δ) * Real.log (Real.log (N : ℝ)) := by
      have : 1 ≤ Real.log (Real.log (N : ℝ)) / δ := (one_le_div hδ_pos).mpr hδ_le_loglogN
      calc A = A * 1 := (mul_one A).symm
        _ ≤ A * (Real.log (Real.log (N : ℝ)) / δ) := mul_le_mul_of_nonneg_left this hA_nonneg
        _ = (A / δ) * Real.log (Real.log (N : ℝ)) := by ring
    calc Real.log ((N : ℝ) / (G.length : ℝ)) / Real.log 2 + 2
        ≤ Real.log (Real.log (N : ℝ)) / Real.log 2 + A := h1
      _ ≤ Real.log (Real.log (N : ℝ)) / Real.log 2 + (A / δ) * Real.log (Real.log (N : ℝ)) := by
          linarith
      _ = (1 / Real.log 2 + A / δ) * Real.log (Real.log (N : ℝ)) := by ring
  -- Step 5: Combine with `k ≤ c₂ * N / log N`.
  calc ((encodeNatList G).length : ℝ)
      ≤ (G.map (fun (g : ℕ) => Real.log (g : ℝ))).sum / Real.log 2 + 2 * (G.length : ℝ) := hlen_le
    _ ≤ ((G.length : ℝ) * Real.log ((N : ℝ) / (G.length : ℝ))) / Real.log 2 +
          2 * (G.length : ℝ) := by
        linarith [div_le_div_of_nonneg_right hjensen hlog2_pos.le]
    _ = (G.length : ℝ) * (Real.log ((N : ℝ) / (G.length : ℝ)) / Real.log 2 + 2) := by ring
    _ ≤ (G.length : ℝ) * ((1 / Real.log 2 + A / δ) * Real.log (Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hfactor hk_pos.le
    _ ≤ (c₂ * (N : ℝ) / Real.log (N : ℝ)) *
          ((1 / Real.log 2 + A / δ) * Real.log (Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hpi_hi (by positivity)
    _ = C * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
        dsimp [C]; ring

/-! ### 5. Primorial Growth and Squarefree Smooth Modulus Construction Bounds -/

/-- The primorial `primorial x = ∏_{p ≤ x} p` grows exponentially as `exp (Θ(x))` for `x ≥ 2`. -/
theorem primorial_exp_bounds :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ x : ℕ, 2 ≤ x →
        Real.exp (c₁ * (x : ℝ)) ≤ (primorial x : ℝ) ∧
        (primorial x : ℝ) ≤ Real.exp (c₂ * (x : ℝ)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, htheta⟩ := chebyshev_theta_bounds
  refine ⟨c₁, hc₁, c₂, hc₂, fun x hx => ?_⟩
  have hlog : Chebyshev.theta x = Real.log (primorial x : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hpos : (0 : ℝ) < (primorial x : ℝ) := by exact_mod_cast primorial_pos x
  rcases htheta x hx with ⟨hlo, hhi⟩
  rw [hlog] at hlo hhi
  constructor
  · calc Real.exp (c₁ * (x : ℝ))
        ≤ Real.exp (Real.log (primorial x : ℝ)) := Real.exp_le_exp.mpr hlo
      _ = (primorial x : ℝ) := Real.exp_log hpos
  · calc (primorial x : ℝ)
        = Real.exp (Real.log (primorial x : ℝ)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (c₂ * (x : ℝ)) := Real.exp_le_exp.mpr hhi

private lemma primorial_succ_eq_ite (n : ℕ) :
    primorial (n + 1) = if (n + 1).Prime then primorial n * (n + 1) else primorial n := by
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rfl

/-- Squarefree smooth primorial modulus construction:
there is a universal constant `C > 0` such that for every target `B ≥ 2`, there exists a prime `x`
such that `W = primorial x` is squarefree, `B ≤ W ≤ B * x`, `W ≤ B ^ 2`, and every prime factor
`p ∣ W` satisfies `p ≤ x ≤ C * log B`. -/
theorem exists_squarefree_smooth_primorial :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B →
      ∃ x : ℕ, x.Prime ∧
        let W := primorial x
        Squarefree W ∧ B ≤ W ∧ W ≤ B * x ∧ W ≤ B ^ 2 ∧
        (x : ℝ) ≤ C * Real.log (B : ℝ) ∧
        (∀ p : ℕ, p.Prime → p ∣ W → p ≤ x ∧ (p : ℝ) ≤ C * Real.log (B : ℝ)) := by
  classical
  obtain ⟨c₁, hc₁, hlo⟩ := theta_lower_bound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := max (2 / Real.log 2) (2 / c₁)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun B hB => ?_⟩
  have hex : ∃ m : ℕ, B ≤ primorial m := ⟨B, le_primorial_self⟩
  set x : ℕ := Nat.find hex
  have hx_ge : B ≤ primorial x := Nat.find_spec hex
  have hx_le_B : x ≤ B := Nat.find_min' hex le_primorial_self
  have hx2 : 2 ≤ x := by
    by_contra hlt
    have hx_cases : x = 0 ∨ x = 1 := by omega
    rcases hx_cases with h0 | h1
    · rw [h0, primorial_zero] at hx_ge; omega
    · rw [h1, primorial_one] at hx_ge; omega
  have hpred_lt : primorial (x - 1) < B := by
    have := Nat.find_min hex (show x - 1 < x by omega)
    omega
  have hx_succ : primorial x = primorial (x - 1) * x ∧ x.Prime := by
    have hstep := primorial_succ_eq_ite (x - 1)
    rw [Nat.sub_add_cancel (by omega)] at hstep
    by_cases hp : x.Prime
    · simp only [hp, ↓reduceIte] at hstep
      exact ⟨hstep, hp⟩
    · simp only [hp, ↓reduceIte] at hstep
      omega
  have hx_prime : x.Prime := hx_succ.2
  have hW_le_Bx : primorial x ≤ B * x := by
    rw [hx_succ.1]
    exact Nat.mul_le_mul_right x hpred_lt.le
  have hW_le_Bsq : primorial x ≤ B ^ 2 := by
    calc primorial x ≤ B * x := hW_le_Bx
      _ ≤ B * B := Nat.mul_le_mul_left B hx_le_B
      _ = B ^ 2 := (sq B).symm
  have hx_smooth : (x : ℝ) ≤ C * Real.log (B : ℝ) := by
    have hlogB_ge : Real.log 2 ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hB)
    by_cases hx_eq2 : x = 2
    · rw [hx_eq2]
      calc ((2 : ℕ) : ℝ)
          = (2 / Real.log 2) * Real.log 2 := by
              push_cast; field_simp [hlog2_pos.ne']
        _ ≤ (2 / Real.log 2) * Real.log (B : ℝ) :=
            mul_le_mul_of_nonneg_left hlogB_ge (by positivity)
        _ ≤ C * Real.log (B : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (le_trans hlog2_pos.le hlogB_ge)
    · have hxm1_ge2 : 2 ≤ x - 1 := by omega
      have htheta_pred : c₁ * ((x - 1 : ℕ) : ℝ) ≤ Chebyshev.theta ((x - 1 : ℕ) : ℝ) :=
        hlo (x - 1) hxm1_ge2
      have htheta_log : Chebyshev.theta ((x - 1 : ℕ) : ℝ) = Real.log (primorial (x - 1) : ℝ) := by
        rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
      have hlog_lt : Real.log (primorial (x - 1) : ℝ) < Real.log (B : ℝ) :=
        Real.log_lt_log (by exact_mod_cast primorial_pos (x - 1)) (by exact_mod_cast hpred_lt)
      have hhalf : (x : ℝ) ≤ 2 * ((x - 1 : ℕ) : ℝ) := by
        have : x ≤ 2 * (x - 1) := by omega
        exact_mod_cast this
      have hcx : (c₁ / 2) * (x : ℝ) ≤ Real.log (B : ℝ) := by
        calc (c₁ / 2) * (x : ℝ)
            ≤ (c₁ / 2) * (2 * ((x - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
          _ = c₁ * ((x - 1 : ℕ) : ℝ) := by ring
          _ ≤ Real.log (primorial (x - 1) : ℝ) := by rwa [← htheta_log]
          _ ≤ Real.log (B : ℝ) := hlog_lt.le
      have hx_le : (x : ℝ) ≤ (2 / c₁) * Real.log (B : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hcx (show 0 ≤ 2 / c₁ by positivity)
        have h2 : (2 / c₁) * ((c₁ / 2) * (x : ℝ)) = (x : ℝ) := by field_simp [hc₁.ne']
        linarith
      exact hx_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans hlog2_pos.le hlogB_ge))
  refine ⟨x, hx_prime, squarefree_primorial x, hx_ge, hW_le_Bx, hW_le_Bsq, hx_smooth, ?_⟩
  intro p hp hdvd
  have hpx : p ≤ x := hp.dvd_primorial_iff.mp hdvd
  exact ⟨hpx, (by exact_mod_cast hpx : (p : ℝ) ≤ (x : ℝ)).trans hx_smooth⟩

/-- Odd squarefree smooth primorial variant (`W = primorial x / 2 = ∏_{3 ≤ p ≤ x} p`),
useful for constructing the odd moduli `W₁ ∣ W₂ ∣ W₃` of `lem:moduli`. -/
theorem exists_odd_squarefree_smooth_primorial :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B →
      ∃ x : ℕ, x.Prime ∧ x ≠ 2 ∧
        let W := primorial x / 2
        Odd W ∧ Squarefree W ∧ B ≤ W ∧ W ≤ B * x ∧
        (x : ℝ) ≤ C * Real.log (B : ℝ) ∧
        (∀ p : ℕ, p.Prime → p ∣ W → p ≠ 2 ∧ p ≤ x ∧ (p : ℝ) ≤ C * Real.log (B : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hprim⟩ := exists_squarefree_smooth_primorial
  refine ⟨2 * C₀, by positivity, fun B hB => ?_⟩
  obtain ⟨x, hx_prime, hsq, h2B_le, hle_2Bx, _, hx_smooth, hdvd_bound⟩ :=
    hprim (2 * B) (by omega)
  have hx_ne2 : x ≠ 2 := by
    intro h2
    rw [h2, primorial_two] at h2B_le
    omega
  have hx_ge3 : 3 ≤ x := by
    have := hx_prime.two_le
    omega
  have h2_dvd : 2 ∣ primorial x := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  set W := primorial x / 2
  have h2W : 2 * W = primorial x := Nat.mul_div_cancel' h2_dvd
  have hW_dvd : W ∣ primorial x := ⟨2, by omega⟩
  have hW_sq : Squarefree W := hsq.squarefree_of_dvd hW_dvd
  have hW_odd : Odd W := by
    rw [Nat.odd_iff]
    by_contra hne
    have heven : 2 ∣ W := Nat.dvd_of_mod_eq_zero (by omega)
    have h4 : 2 * 2 ∣ primorial x := by
      rcases heven with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hunit : IsUnit (2 : ℕ) := hsq 2 h4
    exact (by decide : ¬ IsUnit (2 : ℕ)) hunit
  have hB_le_W : B ≤ W := by omega
  have hW_le_Bx : W ≤ B * x := by
    have hle' : 2 * W ≤ 2 * (B * x) := by
      rw [h2W, ← mul_assoc]
      exact hle_2Bx
    exact Nat.le_of_mul_le_mul_left hle' (by decide)
  have hlog2B_le : Real.log ((2 * B : ℕ) : ℝ) ≤ 2 * Real.log (B : ℝ) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hle : ((2 * B : ℕ) : ℝ) ≤ (B : ℝ) ^ 2 := by
      have : 2 * B ≤ B * B := Nat.mul_le_mul_right B hB
      simpa [sq] using (by exact_mod_cast this : ((2 * B : ℕ) : ℝ) ≤ ((B * B : ℕ) : ℝ))
    calc Real.log ((2 * B : ℕ) : ℝ)
        ≤ Real.log ((B : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (B : ℝ) := by rw [Real.log_pow]; ring
  have hx_smooth' : (x : ℝ) ≤ (2 * C₀) * Real.log (B : ℝ) := by
    calc (x : ℝ)
        ≤ C₀ * Real.log ((2 * B : ℕ) : ℝ) := hx_smooth
      _ ≤ C₀ * (2 * Real.log (B : ℝ)) := mul_le_mul_of_nonneg_left hlog2B_le hC₀.le
      _ = (2 * C₀) * Real.log (B : ℝ) := by ring
  refine ⟨x, hx_prime, hx_ne2, hW_odd, hW_sq, hB_le_W, hW_le_Bx, hx_smooth', ?_⟩
  intro p hp hpW
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hpW
    rcases hW_odd with ⟨k, hk⟩
    rcases hpW with ⟨m, hm⟩
    omega
  have hpx : p ≤ x := (hdvd_bound p hp (dvd_trans hpW hW_dvd)).1
  exact ⟨hp_ne2, hpx, (by exact_mod_cast hpx : (p : ℝ) ≤ (x : ℝ)).trans hx_smooth'⟩

end PrimeFinTM2.NumberTheory
