import PrimeFinTM2.GapEnumeration.AsymptoticsConvolutionOverAllSegments
import PrimeFinTM2.NumberTheory.PrimeStreamOutputLength

/-!
# Theorem 2: Interval List, Gap-Stream Size and Dyadic-Band Bounds of the Amortized Elimination

Proves explicit real-analytic upper bounds on `elimTimeBound M 3 X (X + L) P_gaps` and
`elimSpaceBound M 3 X (X + L) P_gaps` for any strictly increasing prime gap stream `P_gaps`
and any interval `[X, X + L)` with `10^6 * (Nat.sqrt (X + L) + 1) ≤ L` and `X + L ≤ 2 * N`.
The sums over `thm2AllIntervals (computeSieveParams N)` are in
`AsymptoticsEliminationOverAllIntervals.lean`.
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section ElimAsympIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

/-- Length bound on `oddRange lo hi`: `(oddRange lo hi).length ≤ (hi - lo) / 2 + 1` and `≤ hi + 1`. -/
lemma elim_oddRange_length_le (lo hi : ℕ) :
    (oddRange lo hi).length ≤ (hi - lo) / 2 + 1 ∧ (oddRange lo hi).length ≤ hi + 1 := by
  have haux : ∀ (k a b : ℕ), (oddRangeAux a b k).length ≤ k := by
    intro k; induction k with
    | zero => intro _ _; simp [oddRangeAux]
    | succ k ih =>
      intro a b; unfold oddRangeAux; split_ifs
      · simp only [List.length_cons]; have := ih (a + 2) b; omega
      · simp
  unfold oddRange; dsimp only; split_ifs with hle
  · have h1 := haux ((hi - oddStart lo) / 2 + 1) (oddStart lo) hi
    have h2 : lo ≤ oddStart lo := by unfold oddStart; split_ifs <;> omega
    omega
  · simp

/-- Bit-width bound `(thm2ConvBitN p : ℝ) ≤ 4 * log1 N` derived from `c.hn_hi`. -/
lemma ctx_bitN_hi
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ') :
    (thm2ConvBitN (computeSieveParams N) : ℝ) ≤ 4 * log1 (N : ℝ) := by
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hl1]
  have h1 := scNatEnc_length_real_le_log2 p.n
  have h2 : (p.n : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by
    have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
    nlinarith only [c.hn_hi, hN1000]
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlog; dsimp only [l1, log1] at hl1_pos ⊢; push_cast at hlog
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hdiv : Real.log ((p.n : ℝ) + 1) / Real.log 2 ≤ 4 * Real.log (N : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog, hlog2_ge, hl1_pos]
  unfold thm2ConvBitN; push_cast
  have hcast : ((natEnc p.n).length : ℝ) = ((scNatEnc p.n).length : ℝ) := rfl
  rw [hcast]
  have h4 : (20000 : ℝ) ≤ Real.log (N : ℝ) := by have := c.hl1; dsimp only [log1] at this; linarith only [this]
  -- Wait: `hdiv` gives `≤ 4 * l1` and `h1` adds `+ 1`, plus `+ 1` from `thm2ConvBitN = length + 1`!
  -- Actually `log(2N + 1) ≤ log N + 2`, divided by `log 2 ≥ 0.693` is `≤ 1.5 * log N + 4 ≤ 4 * log N`!
  have hlog_tight : Real.log ((p.n : ℝ) + 1) ≤ Real.log (N : ℝ) + 2 := by
    have hle : (p.n : ℝ) + 1 ≤ (N : ℝ) * Real.exp 2 := by
      have he : (3 : ℝ) ≤ Real.exp 2 := by
        have h2' : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2' 2
        rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith only [hsq]
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
      nlinarith only [c.hn_hi, he, hN1000]
    have h3 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul hN_pos.ne' (Real.exp_pos 2).ne', Real.log_exp] at h3
    exact h3
  have hdiv2 : Real.log ((p.n : ℝ) + 1) / Real.log 2 ≤ 2 * (Real.log (N : ℝ) + 2) := by
    rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog_tight, hlog2_ge, hl1_pos]
  linarith only [h1, hdiv2, h4]

/-- Extract `thm2SmallCutoffN0` bounds cleanly from `c.hguard`. -/
lemma ctx_n0_spec
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ') :
    let p := computeSieveParams N
    3 ≤ thm2SmallCutoffN0 p ∧ Nat.sqrt p.n + 1 ≤ thm2SmallCutoffN0 p ∧ thm2SmallCutoffN0 p < p.L1 := by
  have hg := (thm2FastGuard_eq_true_iff N (computeSieveParams N)).mp c.hguard
  rcases hg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, _⟩
  exact ⟨h1, h2, h3⟩

/-! ## Section 1: Interval List `thm2AllIntervals` & Structural Properties -/

/-- All verification intervals `(X, L)` processed by Theorem 2:
the ascending geometric epochs of `S₀ = [n₀, L₁)` followed by the `R₁ - 1` full segments
`S_s = [s * L₁, (s + 1) * L₁)` for `1 ≤ s < R₁`. -/
def thm2AllIntervals (p : SieveParams) : List (ℕ × ℕ) :=
  (thm2S0Epochs (thm2SmallCutoffN0 p) p.L1).map (fun ab => (ab.1, ab.2 - ab.1)) ++
  (List.range (p.R1 - 1)).map (fun i => ((i + 1) * p.L1, p.L1))

/-- Auxiliary lower bound on epoch widths `b - a`: when `5 * lo < L1` on the initial call (or
`4 * lo_prev = lo` with `5 * lo_prev < L1`), every epoch `(a, b)` in `thm2S0EpochsRevAux lo L1 fuel`
satisfies `b ≤ 20 * (b - a)` (i.e. `b - a ≥ b / 20`). -/
private lemma thm2S0EpochsRevAux_width_ge (L1 : ℕ) :
    ∀ (fuel lo : ℕ), 1 ≤ lo → lo < L1 → 4 * L1 ≥ 5 * lo →
      ∀ ab ∈ thm2S0EpochsRevAux lo L1 fuel, ab.2 ≤ 20 * (ab.2 - ab.1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro lo hlo hlt h45 ab hab
    unfold thm2S0EpochsRevAux at hab
    have hcond : ¬ (lo = 0 ∨ L1 ≤ lo) := by omega
    simp only [hcond, ↓reduceIte] at hab
    by_cases h5 : L1 ≤ 5 * lo
    · simp only [h5, ↓reduceIte, List.mem_singleton] at hab
      subst hab; omega
    · simp only [h5, ↓reduceIte, List.mem_append, List.mem_singleton] at hab
      rcases hab with hrec | rfl
      · exact ih (4 * lo) (by omega) (by omega) (by omega) ab hrec
      · omega

/-- Sum of upper endpoints `∑ ab.2` over `thm2S0EpochsRevAux lo L1 fuel` is `≤ 6 * L1`. -/
private lemma thm2S0EpochsRevAux_sum_snd_le (W3 L1 : ℕ) (fuel lo : ℕ)
    (hlo : 1 ≤ lo) (hlt : lo < L1) (hd1 : W3 ∣ lo) (hd2 : W3 ∣ L1) (hpow : L1 < lo * 4 ^ fuel) :
    ((thm2S0EpochsRevAux lo L1 fuel).map Prod.snd).sum ≤ 6 * L1 := by
  set es := thm2S0EpochsRevAux lo L1 fuel
  have hspec := thm2S0EpochsRevAux_full W3 L1 fuel lo hlo hlt hd1 hd2 hpow
  have hdec := hspec.2.2.2.2.2
  have hsum_R : (((es.map Prod.snd).sum : ℕ) : ℝ) ≤ 6 * (L1 : ℝ) := by
    have heq : (((es.map Prod.snd).sum : ℕ) : ℝ) = ∑ i ∈ Finset.range es.length, ((es.getD i (0, 0)).2 : ℝ) := by
      have hgen : ∀ (l : List (ℕ × ℕ)), (((l.map Prod.snd).sum : ℕ) : ℝ) =
          ∑ i ∈ Finset.range l.length, ((l.getD i (0, 0)).2 : ℝ) := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Finset.sum_range_succ']
          rw [ih]; simp; ring
      exact hgen es
    rw [heq]
    have hpt : ∀ i ∈ Finset.range es.length, ((es.getD i (0, 0)).2 : ℝ) ≤ 4 * (L1 : ℝ) * ((1 / 4 : ℝ) ^ i) := by
      intro i hi
      have hle : ((es.getD i (0, 0)).2 : ℝ) * (4 : ℝ) ^ i ≤ 4 * (L1 : ℝ) := by
        have hnat := hdec i (Finset.mem_range.mp hi)
        exact_mod_cast hnat
      have h4p : (0 : ℝ) < (4 : ℝ) ^ i := by positivity
      have hinv : (1 / 4 : ℝ) ^ i = ((4 : ℝ) ^ i)⁻¹ := by rw [one_div, inv_pow]
      rw [hinv, ← div_eq_mul_inv, le_div_iff₀ h4p]
      exact hle
    have hgeom : ∑ i ∈ Finset.range es.length, ((1 / 4 : ℝ) ^ i) ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ es.length := by positivity
      have hrew : ((1 / 4 : ℝ) ^ es.length - 1) / (1 / 4 - 1) = 4 / 3 * (1 - (1 / 4 : ℝ) ^ es.length) := by ring
      linarith only [hrew, hnn]
    calc ∑ i ∈ Finset.range es.length, ((es.getD i (0, 0)).2 : ℝ)
        ≤ ∑ i ∈ Finset.range es.length, 4 * (L1 : ℝ) * ((1 / 4 : ℝ) ^ i) := Finset.sum_le_sum hpt
      _ = 4 * (L1 : ℝ) * ∑ i ∈ Finset.range es.length, ((1 / 4 : ℝ) ^ i) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (L1 : ℝ) * (4 / 3) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 6 * (L1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) L1]
  exact_mod_cast hsum_R

/-- Sum of lengths `∑ (ab.2 - ab.1)` over `thm2S0Epochs n0 L1` equals `L1 - n0`. -/
private lemma thm2S0Epochs_sum_width (W3 n0 L1 : ℕ)
    (hn0 : 1 ≤ n0) (hlt : n0 < L1) (hd1 : W3 ∣ n0) (hd2 : W3 ∣ L1) :
    ((thm2S0Epochs n0 L1).map (fun ab => ab.2 - ab.1)).sum = L1 - n0 := by
  have hpow : L1 < n0 * 4 ^ ((natEnc L1).length + 2) := by
    have h1 := TapeSubroutines.lt_two_pow_natEnc_length L1
    have h2 : 2 ^ (natEnc L1).length ≤ 4 ^ ((natEnc L1).length + 2) := by
      calc 2 ^ (natEnc L1).length ≤ 4 ^ (natEnc L1).length := Nat.pow_le_pow_left (by decide) _
        _ ≤ 4 ^ ((natEnc L1).length + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 4 ^ ((natEnc L1).length + 2) ≤ n0 * 4 ^ ((natEnc L1).length + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hflat := (thm2S0EpochsRevAux_full W3 L1 ((natEnc L1).length + 2) n0 hn0 hlt hd1 hd2 hpow).2.2.2.2.1
  have hlen := congrArg List.length hflat
  simp only [List.length_flatten, List.map_map, Function.comp_def, List.length_range'] at hlen
  simpa only [thm2S0Epochs, thm2S0EpochsRev] using hlen

/-- Master structural properties of `thm2AllIntervals p` under `Thm2ConvCtx`. -/
lemma thm2AllIntervals_spec
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ') :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    let ivs := thm2AllIntervals p
    (ivs.length : ℝ) ≤ 6 * l1 ∧
    (((ivs.map Prod.snd).sum : ℕ) : ℝ) ≤ 2 * (N : ℝ) ∧
    (((ivs.map (fun iv => iv.1 + iv.2)).sum : ℕ) : ℝ) ≤ 6 * (N : ℝ) * l2 ∧
    ∀ iv ∈ ivs,
      let X := iv.1; let L := iv.2; let X' := X + L
      thm2SmallCutoffN0 p ≤ X ∧ 1 ≤ L ∧ X' ≤ p.n ∧ X' ≤ 5 * X ∧
      p.W3 ∣ X ∧ p.W3 ∣ L ∧ p.W2 ∣ X ∧ p.W2 ∣ L ∧ p.W1 ∣ X ∧ p.W1 ∣ L ∧
      L ≤ p.L1 ∧
      10 ^ 6 * (Nat.sqrt X' + 1) ≤ L ∧
      l1 / 8 ≤ Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) := by
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  set n0 := thm2SmallCutoffN0 p
  set s0 := (thm2S0Epochs n0 p.L1).map (fun ab => (ab.1, ab.2 - ab.1))
  set sr := (List.range (p.R1 - 1)).map (fun i => ((i + 1) * p.L1, p.L1))
  have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hl2]
  have hW1_pos : 1 ≤ p.W1 := hg.2.2.2.1
  have hW3_pos : 1 ≤ p.W3 := hg.2.2.2.2.2.1
  have hR1_pos : 1 ≤ p.R1 := hg.2.2.2.2.2.2.2.1
  have hL1_ge2 : 2 ≤ p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn_eq : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn0_ge3 : 3 ≤ n0 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn0_sqrt : Nat.sqrt p.n + 1 ≤ n0 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn0_lt_L1 : n0 < p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2B2W3_L1 : 2 * p.B2 * p.W3 ∣ p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW3_L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) h2B2W3_L1
  have hW3_n0 : p.W3 ∣ n0 := by
    dsimp only [n0, thm2SmallCutoffN0]; simp only [Nat.ne_of_gt hW3_pos, ↓reduceIte]; exact dvd_mul_left _ _
  have hW1_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
  have hW2_W3 : p.W2 ∣ p.W3 := computeSieveParams_W2_dvd_W3 N
  have hW1_W3 : p.W1 ∣ p.W3 := dvd_trans hW1_W2 hW2_W3
  have hL1_le_n : p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.le_mul_of_pos_left p.L1 hR1_pos
  have hpow_L1 : p.L1 < n0 * 4 ^ ((natEnc p.L1).length + 2) := by
    have h1 := TapeSubroutines.lt_two_pow_natEnc_length p.L1
    have h2 : 2 ^ (natEnc p.L1).length ≤ 4 ^ ((natEnc p.L1).length + 2) :=
      le_trans (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 4 ^ ((natEnc p.L1).length + 2) ≤ n0 * 4 ^ ((natEnc p.L1).length + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hs0_spec := thm2S0EpochsRevAux_full p.W3 p.L1 ((natEnc p.L1).length + 2) n0 (by omega) hn0_lt_L1 hW3_n0 hW3_L1 hpow_L1
  -- Lower bound `p.L1 ≥ N / (2 * l2)` and upper bound `n0 ≤ 4 * N^(9/16)`
  have hL1_lo : (N : ℝ) / (2 * l2) ≤ (p.L1 : ℝ) := by
    have hnR : (p.n : ℝ) = (p.R1 : ℝ) * (p.L1 : ℝ) := by exact_mod_cast hn_eq
    have hR1_pos_R : (0 : ℝ) < (p.R1 : ℝ) := by exact_mod_cast (show 0 < p.R1 by omega)
    rw [div_le_iff₀ (by positivity : 0 < 2 * l2)]
    have h1 : (p.R1 : ℝ) * (p.L1 : ℝ) ≤ 2 * l2 * (p.L1 : ℝ) :=
      mul_le_mul_of_nonneg_right c.hR1_hi (Nat.cast_nonneg _)
    linarith only [c.hn_lo, hnR, h1]
  have hn0_hi : (n0 : ℝ) ≤ 4 * (N : ℝ) ^ ((9 : ℝ) / 16) := by
    have hnat : n0 ≤ Nat.sqrt p.n + 3 + p.W3 := by
      dsimp only [n0, thm2SmallCutoffN0]; simp only [Nat.ne_of_gt hW3_pos, ↓reduceIte]
      have h1 := Nat.div_mul_le_self (max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) p.W3
      omega
    have hcast : (n0 : ℝ) ≤ (Nat.sqrt p.n : ℝ) + 3 + (p.W3 : ℝ) := by exact_mod_cast hnat
    have hsq : (Nat.sqrt p.n : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := natSqrt_cast_le_realSqrt p.n
      have h2 : Real.sqrt (p.n : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt c.hn_hi
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h2
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hm := mul_le_mul_of_nonneg_right hsq2 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
      linarith only [h1, h2, hm]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
    have h12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h16 : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hN3 : (3 : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) := by
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
      have hsq3 : (3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow (N : ℝ), Real.le_sqrt (by norm_num) hN_pos.le]; linarith only [hN1000]
      linarith only [hsq3, h12]
    linarith only [hcast, hsq, c.hW3_N, h12, h16, hN3]
  have hN14_ge : (10 ^ 20 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (10 ^ 20 : ℝ) ≤ l1 ^ 150 := by
      have h2 : (10 : ℝ) ≤ l1 := by linarith only [c.hl1]
      calc (10 ^ 20 : ℝ) ≤ (10 : ℝ) ^ 150 := by norm_num
        _ ≤ l1 ^ 150 := pow_le_pow_left₀ (by norm_num) h2 150
    linarith only [h1, c.h150]
  have h5n0_lt_L1 : 5 * n0 < p.L1 := by
    have hR : (5 * (n0 : ℝ)) < (p.L1 : ℝ) := by
      have h1 : 2 * l2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have h2 : 2 * l2 ≤ l1 ^ 150 := by
          have hl1_150 : l1 ≤ l1 ^ 150 := le_self_pow₀ (by linarith only [c.hl1]) (by decide)
          have h2l : 2 * l1 ≤ l1 ^ 150 := by
            have hsq : l1 ^ 2 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
            nlinarith only [c.hl1, hsq]
          linarith only [c.hl2_le_l1, h2l]
        linarith only [h2, c.h150]
      have h2 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) / (2 * l2) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
        have hadd : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        linarith only [hmul, hadd]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
      have h316 : (10 ^ 10 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 16) := by
        have h4 : (10 ^ 10 : ℝ) ^ ((4 : ℝ) / 3) ≤ ((N : ℝ) ^ ((3 : ℝ) / 16)) ^ ((4 : ℝ) / 3) := by
          rw [← Real.rpow_mul hN_pos.le]; norm_num
          have : (10 ^ 10 : ℝ) ^ ((4 : ℝ) / 3) ≤ (10 ^ 20 : ℝ) := by
            calc (10 ^ 10 : ℝ) ^ ((4 : ℝ) / 3) ≤ (10 ^ 10 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = (10 ^ 20 : ℝ) := by norm_num
          linarith only [this, hN14_ge]
        by_contra hlt; push Not at hlt
        have hlt' := Real.rpow_lt_rpow (Real.rpow_nonneg hN_pos.le _) hlt (by norm_num : (0 : ℝ) < 4 / 3)
        linarith only [h4, hlt']
      have h5n : 20 * (N : ℝ) ^ ((9 : ℝ) / 16) < (N : ℝ) ^ ((3 : ℝ) / 4) := by
        have hadd : (N : ℝ) ^ ((9 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 16) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        have hm := mul_le_mul_of_nonneg_left h316 (Real.rpow_nonneg hN_pos.le ((9 : ℝ) / 16))
        have h916 : (1 : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) := Real.one_le_rpow hN1 (by norm_num)
        linarith only [hm, hadd, h916]
      linarith only [hn0_hi, h5n, h2, hL1_lo]
    exact_mod_cast hR
  -- Length, width sum, endpoint sum
  have hlen : ((thm2AllIntervals p).length : ℝ) ≤ 6 * l1 := by
    have hs0_len : (thm2S0Epochs n0 p.L1).length ≤ (natEnc p.L1).length + 2 := by
      unfold thm2S0Epochs thm2S0EpochsRev; rw [List.length_reverse]; exact hs0_spec.1
    have hL1_enc : (natEnc p.L1).length ≤ thm2ConvBitN p := by
      unfold thm2ConvBitN; have := natEnc_length_mono hL1_le_n; omega
    have hnat : (thm2AllIntervals p).length ≤ thm2ConvBitN p + 2 + p.R1 := by
      unfold thm2AllIntervals; simp only [List.length_append, List.length_map, List.length_range]; dsimp only [n0] at hs0_len; omega
    have hcast : ((thm2AllIntervals p).length : ℝ) ≤ (thm2ConvBitN p : ℝ) + 2 + (p.R1 : ℝ) := by exact_mod_cast hnat
    have hl2_sub : l2 ≤ l1 - 1 := Real.log_le_sub_one_of_pos hl1_pos
    linarith only [hcast, ctx_bitN_hi c, c.hR1_hi, hl2_sub]
  have hsumL : ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have hs0_w : (s0.map Prod.snd).sum = p.L1 - n0 := by
      dsimp only [s0]; rw [List.map_map]; exact thm2S0Epochs_sum_width p.W3 n0 p.L1 (by omega) hn0_lt_L1 hW3_n0 hW3_L1
    have hsr_w : (sr.map Prod.snd).sum = (p.R1 - 1) * p.L1 := by
      dsimp only [sr]; rw [List.map_map]
      have hconst : (List.range (p.R1 - 1)).map (Prod.snd ∘ fun i => ((i + 1) * p.L1, p.L1)) =
          List.replicate (p.R1 - 1) p.L1 := by
        calc (List.range (p.R1 - 1)).map (Prod.snd ∘ fun i => ((i + 1) * p.L1, p.L1))
            = (List.range (p.R1 - 1)).map (fun _ => p.L1) := rfl
          _ = List.replicate (List.range (p.R1 - 1)).length p.L1 := List.map_const'
          _ = List.replicate (p.R1 - 1) p.L1 := by rw [List.length_range]
      rw [hconst, List.sum_replicate, smul_eq_mul]
    have hnat : ((thm2AllIntervals p).map Prod.snd).sum ≤ p.n := by
      have happ : ((thm2AllIntervals p).map Prod.snd).sum = (s0.map Prod.snd).sum + (sr.map Prod.snd).sum := by
        unfold thm2AllIntervals; rw [List.map_append, List.sum_append]
      rw [happ, hs0_w, hsr_w, hn_eq]
      have : p.L1 + (p.R1 - 1) * p.L1 = p.R1 * p.L1 := by
        cases hR : p.R1 with
        | zero => omega
        | succ k => simp [Nat.succ_mul]; omega
      omega
    have hcast : ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) ≤ (p.n : ℝ) := by exact_mod_cast hnat
    linarith only [hcast, c.hn_hi]
  have hsumX' : ((((thm2AllIntervals p).map (fun iv => iv.1 + iv.2)).sum : ℕ) : ℝ) ≤ 6 * (N : ℝ) * l2 := by
    have hs0_e : (s0.map (fun iv => iv.1 + iv.2)).sum ≤ 6 * p.L1 := by
      dsimp only [s0]; rw [List.map_map]
      have hle : ∀ ab ∈ thm2S0Epochs n0 p.L1, ((fun iv : ℕ × ℕ => iv.1 + iv.2) ∘ fun ab : ℕ × ℕ => (ab.1, ab.2 - ab.1)) ab = ab.2 := fun ab hab => by
        dsimp only [Function.comp_def]
        unfold thm2S0Epochs thm2S0EpochsRev at hab
        have h := hs0_spec.2.2.2.1 ab (List.mem_reverse.mp hab); omega
      rw [List.map_congr_left hle]
      unfold thm2S0Epochs thm2S0EpochsRev
      rw [List.map_reverse, List.sum_reverse]
      exact thm2S0EpochsRevAux_sum_snd_le p.W3 p.L1 ((natEnc p.L1).length + 2) n0 (by omega) hn0_lt_L1 hW3_n0 hW3_L1 hpow_L1
    have hsr_e : (sr.map (fun iv => iv.1 + iv.2)).sum ≤ p.R1 * p.n := by
      dsimp only [sr]; rw [List.map_map]
      have hpt : ∀ x ∈ List.range (p.R1 - 1), ((fun iv : ℕ × ℕ => iv.1 + iv.2) ∘ fun i => ((i + 1) * p.L1, p.L1)) x ≤ p.n := by
        intro x hx; dsimp only [Function.comp_def]
        have hxlt : x < p.R1 - 1 := List.mem_range.mp hx
        have h1 : (x + 1) * p.L1 + p.L1 = (x + 2) * p.L1 := by ring
        rw [h1, hn_eq]; exact Nat.mul_le_mul_right p.L1 (by omega)
      have hsum_le : ∀ (f : ℕ → ℕ) (ls : List ℕ), (∀ x ∈ ls, f x ≤ p.n) →
          (ls.map f).sum ≤ ls.length * p.n := by
        intro f ls; induction ls with
        | nil => intro _; simp
        | cons a as ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := h a List.mem_cons_self
          have h2 := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
          omega
      have h1 := hsum_le _ (List.range (p.R1 - 1)) hpt
      rw [List.length_range] at h1
      exact le_trans h1 (Nat.mul_le_mul_right p.n (by omega))
    have hnat : ((thm2AllIntervals p).map (fun iv => iv.1 + iv.2)).sum ≤ 6 * p.L1 + p.R1 * p.n := by
      have happ : ((thm2AllIntervals p).map (fun iv => iv.1 + iv.2)).sum =
          (s0.map (fun iv => iv.1 + iv.2)).sum + (sr.map (fun iv => iv.1 + iv.2)).sum := by
        unfold thm2AllIntervals; rw [List.map_append, List.sum_append]
      rw [happ]; omega
    have hcast : ((((thm2AllIntervals p).map (fun iv => iv.1 + iv.2)).sum : ℕ) : ℝ) ≤ 6 * (p.L1 : ℝ) + (p.R1 : ℝ) * (p.n : ℝ) := by
      exact_mod_cast hnat
    have h1 : 6 * (p.L1 : ℝ) ≤ 2 * (N : ℝ) * l2 := by
      have hL1N : (p.L1 : ℝ) ≤ 2 * (N : ℝ) := by
        have : 4 * (N : ℝ) / l2 ≤ 2 * (N : ℝ) := by rw [div_le_iff₀ hl2_pos]; nlinarith only [c.hl2, hN_pos]
        linarith only [c.hL1_hi, this]
      nlinarith only [hL1N, c.hl2, hN_pos]
    have h2 : (p.R1 : ℝ) * (p.n : ℝ) ≤ 4 * (N : ℝ) * l2 := by
      have hm := mul_le_mul c.hR1_hi c.hn_hi (Nat.cast_nonneg _) (by positivity)
      linarith only [hm, show 2 * l2 * (2 * (N : ℝ)) = 4 * (N : ℝ) * l2 by ring]
    linarith only [hcast, h1, h2]
  refine ⟨hlen, hsumL, hsumX', fun iv hiv => ?_⟩
  -- Common `L / (√X' + 1)` log lower bound helper: whenever `(N : ℝ)^(3/16) ≤ L / (√X' + 1)`, both bounds hold!
  have hlog_from_rpow : ∀ (X' L : ℕ),
      (N : ℝ) ^ ((3 : ℝ) / 16) ≤ (L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ) →
      10 ^ 6 * (Nat.sqrt X' + 1) ≤ L ∧
      l1 / 8 ≤ Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) := by
    intro X' L hge
    have h316_big : (10 ^ 6 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 16) := by
      have h4 : (10 ^ 6 : ℝ) ^ ((4 : ℝ) / 3) ≤ ((N : ℝ) ^ ((3 : ℝ) / 16)) ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_mul hN_pos.le]; norm_num
        have : (10 ^ 6 : ℝ) ^ ((4 : ℝ) / 3) ≤ (10 ^ 20 : ℝ) := by
          calc (10 ^ 6 : ℝ) ^ ((4 : ℝ) / 3) ≤ (10 ^ 6 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = (10 ^ 12 : ℝ) := by norm_num
            _ ≤ (10 ^ 20 : ℝ) := by norm_num
        linarith only [this, hN14_ge]
      by_contra hlt; push Not at hlt
      have hlt' := Real.rpow_lt_rpow (Real.rpow_nonneg hN_pos.le _) hlt (by norm_num : (0 : ℝ) < 4 / 3)
      linarith only [h4, hlt']
    have h1 : 10 ^ 6 * (Nat.sqrt X' + 1) ≤ L := by
      have hR : (10 ^ 6 : ℝ) * ((Nat.sqrt X' + 1 : ℕ) : ℝ) ≤ (L : ℝ) :=
        (le_div_iff₀ (by positivity)).mp (le_trans h316_big hge)
      exact_mod_cast hR
    have h2 : l1 / 8 ≤ Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) := by
      have hlog_ge := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hge
      rw [Real.log_rpow hN_pos] at hlog_ge
      dsimp only [l1, log1] at hl1_pos ⊢; linarith only [hlog_ge, hl1_pos]
    exact ⟨h1, h2⟩
  unfold thm2AllIntervals at hiv
  rcases List.mem_append.mp hiv with hs0m | hsrm
  · rcases List.mem_map.mp hs0m with ⟨ab, hab, rfl⟩
    unfold thm2S0Epochs thm2S0EpochsRev at hab
    have hab' := List.mem_reverse.mp hab
    have hprop := hs0_spec.2.2.2.1 ab hab'
    have hwid := thm2S0EpochsRevAux_width_ge p.L1 ((natEnc p.L1).length + 2) n0 (by omega) hn0_lt_L1 (by omega) ab hab'
    have hX'eq : ab.1 + (ab.2 - ab.1) = ab.2 := by omega
    have hW3_L : p.W3 ∣ ab.2 - ab.1 := Nat.dvd_sub hprop.2.2.2.2.2 hprop.2.2.2.2.1
    have hratio : (N : ℝ) ^ ((3 : ℝ) / 16) ≤ ((ab.2 - ab.1 : ℕ) : ℝ) / ((Nat.sqrt ab.2 + 1 : ℕ) : ℝ) := by
      have hsq_le : ((Nat.sqrt ab.2 + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (ab.2 : ℝ) := by
        have h1 := natSqrt_cast_le_realSqrt ab.2
        have hab1 : (1 : ℝ) ≤ Real.sqrt (ab.2 : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast (show 1 ≤ ab.2 by omega)
        push_cast; linarith only [h1, hab1]
      have hwidR : (ab.2 : ℝ) ≤ 20 * ((ab.2 - ab.1 : ℕ) : ℝ) := by exact_mod_cast hwid
      have hab_pos : (0 : ℝ) < (ab.2 : ℝ) := by exact_mod_cast (show 0 < ab.2 by omega)
      have hab_ge_sqrtN : Real.sqrt (N : ℝ) ≤ (ab.2 : ℝ) := by
        have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt (p.n : ℝ) := Real.sqrt_le_sqrt c.hn_lo.le
        have h2 : Real.sqrt (p.n : ℝ) ≤ (Nat.sqrt p.n + 1 : ℕ) := by
          rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          have := Nat.lt_succ_sqrt p.n; have : p.n < (Nat.sqrt p.n + 1) ^ 2 := by nlinarith
          exact_mod_cast this.le
        have h3 : ((Nat.sqrt p.n + 1 : ℕ) : ℝ) ≤ (ab.2 : ℝ) := by exact_mod_cast (show Nat.sqrt p.n + 1 ≤ ab.2 by omega)
        linarith only [h1, h2, h3]
      have hN14_le_sq : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (ab.2 : ℝ) := by
        have h1 := Real.sqrt_le_sqrt hab_ge_sqrtN
        rw [Real.sqrt_eq_rpow (N : ℝ), Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le] at h1
        norm_num at h1; exact h1
      have h40_le : 40 * (N : ℝ) ^ ((3 : ℝ) / 16) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have hN116 : (40 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
          have h4 : (40 : ℝ) ^ (4 : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ (4 : ℝ) := by
            rw [← Real.rpow_mul hN_pos.le]; norm_num; linarith only [hN14_ge]
          by_contra hlt; push Not at hlt
          have hlt' := Real.rpow_lt_rpow (Real.rpow_nonneg hN_pos.le _) hlt (by norm_num : (0 : ℝ) < 4)
          linarith only [h4, hlt']
        have hadd : (N : ℝ) ^ ((3 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 16) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        have hm := mul_le_mul_of_nonneg_left hN116 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 16))
        linarith only [hm, hadd]
      rw [le_div_iff₀ (by positivity)]
      have hsq_pos : 0 < Real.sqrt (ab.2 : ℝ) := Real.sqrt_pos.mpr hab_pos
      have hm := mul_le_mul_of_nonneg_right (le_trans h40_le hN14_le_sq) hsq_pos.le
      rw [Real.mul_self_sqrt hab_pos.le] at hm
      have h1 := mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 16))
      linarith only [h1, hm, hwidR]
    have ⟨hbig, hlog⟩ := hlog_from_rpow ab.2 (ab.2 - ab.1) hratio
    dsimp only; rw [hX'eq]
    exact ⟨hprop.1, by omega, by omega, hprop.2.2.2.1, hprop.2.2.2.2.1, hW3_L,
      dvd_trans hW2_W3 hprop.2.2.2.2.1, dvd_trans hW2_W3 hW3_L,
      dvd_trans hW1_W3 hprop.2.2.2.2.1, dvd_trans hW1_W3 hW3_L, by omega, hbig, hlog⟩
  · rcases List.mem_map.mp hsrm with ⟨i, hi, rfl⟩
    have hi_lt : i < p.R1 - 1 := List.mem_range.mp hi
    have hX'le : (i + 1) * p.L1 + p.L1 ≤ p.n := by
      have : (i + 1) * p.L1 + p.L1 = (i + 2) * p.L1 := by ring
      rw [this, hn_eq]; exact Nat.mul_le_mul_right p.L1 (by omega)
    have hX'5 : (i + 1) * p.L1 + p.L1 ≤ 5 * ((i + 1) * p.L1) := by
      have : p.L1 ≤ (i + 1) * p.L1 := Nat.le_mul_of_pos_left p.L1 (Nat.succ_pos i); omega
    have hratio : (N : ℝ) ^ ((3 : ℝ) / 16) ≤ (p.L1 : ℝ) / ((Nat.sqrt ((i + 1) * p.L1 + p.L1) + 1 : ℕ) : ℝ) := by
      have hsq_le : ((Nat.sqrt ((i + 1) * p.L1 + p.L1) + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 := natSqrt_cast_le_realSqrt ((i + 1) * p.L1 + p.L1)
        have h2 : (((i + 1) * p.L1 + p.L1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) :=
          le_trans (by exact_mod_cast hX'le) c.hn_hi
        have h3 := Real.sqrt_le_sqrt h2
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h3
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        have hm := mul_le_mul_of_nonneg_right hsq2 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
        have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
        push_cast; linarith only [h1, h3, hm, hN12]
      have h6l2 : 6 * l2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : 6 * l2 ≤ l1 ^ 150 := by
          have hsq : l1 ^ 2 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          nlinarith only [c.hl2_le_l1, c.hl1, hsq]
        linarith only [h1, c.h150]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
      have h16 : (N : ℝ) ^ ((11 : ℝ) / 16) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 16))
      have hadd1 : (N : ℝ) ^ ((3 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((11 : ℝ) / 16) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have h3N : 3 * (N : ℝ) ^ ((11 : ℝ) / 16) ≤ (N : ℝ) / (2 * l2) := by
        rw [le_div_iff₀ (by positivity)]
        have hm := mul_le_mul h16 h6l2 (by positivity) (Real.rpow_nonneg hN_pos.le _)
        have hadd2 : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        linarith only [hm, hadd2, show 3 * (N : ℝ) ^ ((11 : ℝ) / 16) * (2 * l2) = (N : ℝ) ^ ((11 : ℝ) / 16) * (6 * l2) by ring]
      linarith only [h1, hadd1, h3N, hL1_lo, show (N : ℝ) ^ ((3 : ℝ) / 16) * (3 * (N : ℝ) ^ ((1 : ℝ) / 2)) = 3 * ((N : ℝ) ^ ((3 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 2)) by ring]
    have ⟨hbig, hlog⟩ := hlog_from_rpow ((i + 1) * p.L1 + p.L1) p.L1 hratio
    have hW3_X : p.W3 ∣ (i + 1) * p.L1 := dvd_mul_of_dvd_right hW3_L1 (i + 1)
    have hn0_le : n0 ≤ (i + 1) * p.L1 :=
      le_trans (le_of_lt hn0_lt_L1) (Nat.le_mul_of_pos_left p.L1 (Nat.succ_pos i))
    exact ⟨hn0_le, by omega, hX'le, hX'5, hW3_X, hW3_L1,
      dvd_trans hW2_W3 hW3_X, dvd_trans hW2_W3 hW3_L1,
      dvd_trans hW1_W3 hW3_X, dvd_trans hW1_W3 hW3_L1, le_rfl, hbig, hlog⟩

/-! ## Section 2: General Prime Gap-Stream Bit-Size Bound -/

/-- Any strictly ascending gap stream `gs` whose decoded elements are all primes `< U` (for `U ≥ 4`)
satisfies `gapStreamBits gs ≤ C * (U * log(log U + 2) / log U + log U + 1)` with a universal constant `C`. -/
lemma gapStreamBits_primes_le :
    ∃ Cp : ℝ, 1 ≤ Cp ∧ ∀ (U : ℕ) (gs : List ℕ), 4 ≤ U →
      (gapDecode gs).Pairwise (· < ·) →
      (∀ p ∈ gapDecode gs, p.Prime ∧ p < U) →
      (gapStreamBits gs : ℝ) ≤ Cp * ((U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) + Real.log (U : ℝ) + 1) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hpi⟩ := chebyshev_primeCounting_bounds
  set Cp : ℝ := max 1 (10 * (c₂ + 1) * (|Real.log c₂| + 10))
  refine ⟨Cp, le_max_left _ _, fun U gs hU hpw hmem => ?_⟩
  have hU_pos : (0 : ℝ) < (U : ℝ) := by positivity
  have hlogU_ge1 : (1 : ℝ) < Real.log (U : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hU_pos]
    exact lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)) (by exact_mod_cast hU)
  have hlogU_pos : 0 < Real.log (U : ℝ) := by linarith only [hlogU_ge1]
  have hll_ge : (1 : ℝ) ≤ Real.log (Real.log (U : ℝ) + 2) := by
    have : Real.exp 1 ≤ Real.log (U : ℝ) + 2 := by linarith only [Real.exp_one_lt_d9, hlogU_ge1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (U : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) this
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  cases gs with
  | nil =>
    simp only [gapStreamBits_nil, Nat.cast_zero]
    have hCp : 0 ≤ Cp := by linarith only [le_max_left 1 (10 * (c₂ + 1) * (|Real.log c₂| + 10))]
    positivity
  | cons x0 rest =>
    have hmem' : ∀ x ∈ gapDecode (x0 :: rest), 0 ≤ x ∧ x < U := fun x hx => ⟨Nat.zero_le x, (hmem x hx).2⟩
    have hlen_le_pi : (x0 :: rest).length ≤ (primesUpTo U).length := by
      have hnodup : (gapDecode (x0 :: rest)).Nodup := hpw.imp (fun {a b} h => Nat.ne_of_lt h)
      have hsub : (gapDecode (x0 :: rest)).toFinset ⊆ (primesUpTo U).toFinset := by
        intro p hp
        have h1 := hmem p (List.mem_toFinset.mp hp)
        rw [List.mem_toFinset, mem_primesUpTo]; exact ⟨h1.2.le, h1.1⟩
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup (primesUpTo_nodup U), gapDecode_length] at hcard
      exact hcard
    have ht0_ge : ((x0 :: rest).length : ℝ) ≤ c₂ * (U : ℝ) / Real.log (U : ℝ) :=
      le_trans (by exact_mod_cast hlen_le_pi) (hpi U (by omega)).2
    have hx0_len : ((scNatEnc x0).length : ℝ) ≤ 2 * Real.log (U : ℝ) + 2 := by
      have hx0_lt : x0 < U := (hmem x0 (by simp [gapDecode])).2
      have h1 := scNatEnc_length_real_le_log2 x0
      have h2 : Real.log ((x0 : ℝ) + 1) ≤ Real.log (U : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hx0_lt)
      have h3 : Real.log (U : ℝ) / Real.log 2 ≤ 2 * Real.log (U : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_ge, hlogU_pos]
      have h4 : Real.log ((x0 : ℝ) + 1) / Real.log 2 ≤ Real.log (U : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right h2 hlog2_pos.le
      linarith only [h1, h3, h4]
    cases rest with
    | nil =>
      have hgb : (gapStreamBits [x0] : ℝ) = ((scNatEnc x0).length : ℝ) + 1 := by simp [gapStreamBits]
      rw [hgb]
      have hCp10 : (10 : ℝ) ≤ Cp := by
        have : (10 : ℝ) ≤ 10 * (c₂ + 1) * (|Real.log c₂| + 10) := by nlinarith only [hc₂, abs_nonneg (Real.log c₂)]
        exact le_trans this (le_max_right _ _)
      have hterm_nn : 0 ≤ (U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) := by positivity
      nlinarith only [hx0_len, hCp10, hlogU_pos, hterm_nn]
    | cons g0 gs' =>
      have hj := gapStreamBits_le_jensen (x₀ := x0) (gs := g0 :: gs') (X := 0) (X' := U) (by simp) hmem'
      simp only [Nat.sub_zero] at hj
      set m : ℝ := ((g0 :: gs').length : ℝ)
      have hm_pos : 0 < m := Nat.cast_pos.mpr (by simp)
      set t0 : ℝ := c₂ * (U : ℝ) / Real.log (U : ℝ)
      have ht0_pos : 0 < t0 := by positivity
      have hm_le : m ≤ t0 := by
        have hlen_lt : ((g0 :: gs').length : ℝ) ≤ ((x0 :: g0 :: gs').length : ℝ) := by
          exact_mod_cast (show (g0 :: gs').length ≤ (x0 :: g0 :: gs').length by simp)
        exact le_trans hlen_lt ht0_ge
      have hmono := (PrimeMTM.t_mul_log_strictMono hU_pos).monotoneOn hm_pos ht0_pos hm_le
      have hratio : (U : ℝ) / t0 + 1 ≤ (Real.log (U : ℝ) + 2) * (1 / c₂ + 1) := by
        have h1 : (U : ℝ) / t0 = Real.log (U : ℝ) / c₂ := by
          dsimp only [t0]; field_simp [hU_pos.ne', hlogU_pos.ne', hc₂.ne']
        rw [h1]
        have h2 : (1 : ℝ) ≤ (Real.log (U : ℝ) + 2) * 1 := by linarith only [hlogU_ge1]
        have h3 : Real.log (U : ℝ) / c₂ ≤ (Real.log (U : ℝ) + 2) * (1 / c₂) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hc₂.le
        linarith only [h2, h3, show (Real.log (U : ℝ) + 2) * (1 / c₂ + 1) = (Real.log (U : ℝ) + 2) * (1 / c₂) + (Real.log (U : ℝ) + 2) * 1 by ring]
      have hlog_r : Real.log ((U : ℝ) / t0 + 1) ≤ Real.log (Real.log (U : ℝ) + 2) + |Real.log c₂| + 2 := by
        have h1 := Real.log_le_log (by positivity) hratio
        rw [Real.log_mul (by positivity) (by positivity)] at h1
        have h2 : Real.log (1 / c₂ + 1) ≤ |Real.log c₂| + 2 := by
          by_cases hc : 1 ≤ c₂
          · have hle2 : 1 / c₂ + 1 ≤ 2 := by
              have : 1 / c₂ ≤ 1 := (div_le_one hc₂).mpr hc
              linarith
            have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            have h := Real.log_le_log (by positivity) hle2
            linarith only [h, hlog2_le, abs_nonneg (Real.log c₂)]
          · push Not at hc
            have hle : 1 / c₂ + 1 ≤ 2 / c₂ := by
              have : 1 ≤ 1 / c₂ := (one_le_div hc₂).mpr hc.le
              linarith only [this, show 2 / c₂ = 1 / c₂ + 1 / c₂ by ring]
            have h := Real.log_le_log (by positivity) hle
            rw [Real.log_div (by norm_num) hc₂.ne'] at h
            have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            have hneg : -Real.log c₂ ≤ |Real.log c₂| := neg_le_abs _
            linarith only [h, hlog2_le, hneg]
        linarith only [h1, h2]
      have hdiv_mono : m * Real.log ((U : ℝ) / m + 1) / Real.log 2 ≤
          2 * t0 * (Real.log (Real.log (U : ℝ) + 2) + |Real.log c₂| + 2) := by
        have h1 : m * Real.log ((U : ℝ) / m + 1) / Real.log 2 ≤ t0 * Real.log ((U : ℝ) / t0 + 1) / Real.log 2 :=
          div_le_div_of_nonneg_right hmono hlog2_pos.le
        have h2 : t0 * Real.log ((U : ℝ) / t0 + 1) / Real.log 2 ≤ 2 * (t0 * Real.log ((U : ℝ) / t0 + 1)) := by
          have hnn : 0 ≤ t0 * Real.log ((U : ℝ) / t0 + 1) :=
            mul_nonneg ht0_pos.le (Real.log_nonneg (by linarith [div_nonneg hU_pos.le ht0_pos.le]))
          rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_ge, hnn]
        have h3 := mul_le_mul_of_nonneg_left hlog_r (show 0 ≤ 2 * t0 by positivity)
        linarith only [h1, h2, h3, show 2 * (t0 * Real.log ((U : ℝ) / t0 + 1)) = 2 * t0 * Real.log ((U : ℝ) / t0 + 1) by ring]
      have htot : (gapStreamBits (x0 :: g0 :: gs') : ℝ) ≤
          2 * Real.log (U : ℝ) + 5 + 2 * t0 * (Real.log (Real.log (U : ℝ) + 2) + |Real.log c₂| + 3) := by
        have hrew : m * (Real.log ((U : ℝ) / m + 1) / Real.log 2 + 2) =
            m * Real.log ((U : ℝ) / m + 1) / Real.log 2 + 2 * m := by ring
        rw [hrew] at hj
        linarith only [hj, hx0_len, hdiv_mono, hm_le]
      have hll_abs : Real.log (Real.log (U : ℝ) + 2) + |Real.log c₂| + 3 ≤
          (|Real.log c₂| + 4) * Real.log (Real.log (U : ℝ) + 2) := by
        nlinarith only [hll_ge, abs_nonneg (Real.log c₂)]
      have h1 := mul_le_mul_of_nonneg_left hll_abs (show 0 ≤ 2 * t0 by positivity)
      have h2 : 2 * t0 * ((|Real.log c₂| + 4) * Real.log (Real.log (U : ℝ) + 2)) =
          (2 * c₂ * (|Real.log c₂| + 4)) * ((U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ)) := by
        dsimp only [t0]; ring
      have hCp_ge1 : 2 * c₂ * (|Real.log c₂| + 4) ≤ Cp := by
        have : 2 * c₂ * (|Real.log c₂| + 4) ≤ 10 * (c₂ + 1) * (|Real.log c₂| + 10) := by
          nlinarith only [hc₂, abs_nonneg (Real.log c₂)]
        exact le_trans this (le_max_right _ _)
      have hCp_ge5 : (5 : ℝ) ≤ Cp := by
        have : (5 : ℝ) ≤ 10 * (c₂ + 1) * (|Real.log c₂| + 10) := by
          nlinarith only [hc₂, abs_nonneg (Real.log c₂)]
        exact le_trans this (le_max_right _ _)
      have hterm_nn : 0 ≤ (U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) := by positivity
      have h3 := mul_le_mul_of_nonneg_right hCp_ge1 hterm_nn
      nlinarith only [htot, h1, h2, h3, hCp_ge5, hlogU_pos]

/-! ## Section 3: Per-Interval Bounds for `elimTimeBound` & `elimSpaceBound` -/

/-- Sum of `a^2 * p ∈ [X, X')` for `a ∈ oddRange lo hi` and `p ∈ gapDecode P` is bounded via
`short_interval_primes_le`. -/
private lemma extractBandRuns_counts_and_bits
    {lo hi X X' : ℕ} {P : List ℕ}
    (hlo : 1 ≤ lo) (hhi : hi ≤ 2 * lo - 1) (hX : X < X')
    (hhi_sq : hi * hi ≤ Nat.sqrt X')
    (hL_big : 10 ^ 6 * (Nat.sqrt X' + 1) ≤ X' - X)
    (hpw : (gapDecode P).Pairwise (· < ·))
    (hPrime : ∀ p ∈ gapDecode P, p.Prime) :
    let Δ : ℕ := X' - X
    let L0 : ℝ := (Δ : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)
    let runs := extractBandRuns lo hi X X' P
    let mBand := (runs.map List.length).sum
    runs.length ≤ lo ∧
    (mBand : ℝ) ≤ 40 * ((Δ : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log L0 ∧
    (runsGapBits runs : ℝ) ≤
      (lo : ℝ) * (((scNatEnc X').length : ℝ) + 4) +
      (40 * ((Δ : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log L0 + 1) *
        (Real.log ((lo : ℝ) ^ 2 * Real.log L0 + 1) / Real.log 2 + 2) := by
  intro Δ L0 runs mBand
  have hlo_pos : (0 : ℝ) < (lo : ℝ) := by positivity
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have hL0_ge : (10 ^ 6 : ℝ) ≤ L0 := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast hL_big
  have hlogL0_pos : 0 < Real.log L0 := Real.log_pos (by linarith)
  have hodd_len : (oddRange lo hi).length ≤ lo := by
    have h1 := (elim_oddRange_length_le lo hi).1
    omega
  have hruns_len : runs.length ≤ lo := by
    dsimp only [runs, extractBandRuns]
    rw [List.length_map]; exact hodd_len
  -- Per-`a` run length bound via `short_interval_primes_le`
  have hrun_len : ∀ a ∈ oddRange lo hi,
      ((extractRunGaps a X X' P).length : ℝ) ≤ 20 * ((Δ : ℝ) / ((lo : ℝ) ^ 2) + 1) / Real.log L0 := by
    intro a ha
    have ha_mem := mem_oddRange.mp ha
    have ha_ge : lo ≤ a := ha_mem.2.1
    have ha_le : a ≤ hi := ha_mem.2.2
    have ha2_pos : 0 < a * a := by nlinarith
    have ha2_le : a * a ≤ Nat.sqrt X' := le_trans (Nat.mul_le_mul ha_le ha_le) hhi_sq
    have ha_ne : a ≠ 0 := by omega
    have hdec_eq : gapDecode (extractRunGaps a X X' P) =
        ((gapDecode P).filter (fun p => decide (max 1 (ceilDiv X (a * a)) ≤ p ∧ p < ceilDiv X' (a * a)))).map (a * a * ·) := by
      unfold extractRunGaps; simp only [ha_ne, ↓reduceIte]; rw [gapDecode_scale, gapDecode_scanRangeGaps]
    have hlen_eq : (extractRunGaps a X X' P).length =
        ((gapDecode P).filter (fun p => decide (max 1 (ceilDiv X (a * a)) ≤ p ∧ p < ceilDiv X' (a * a)))).length := by
      rw [← gapDecode_length, hdec_eq, List.length_map]
    set S_a := (gapDecode P).filter (fun p => decide (max 1 (ceilDiv X (a * a)) ≤ p ∧ p < ceilDiv X' (a * a)))
    have hnodup : S_a.Nodup := (hpw.imp (fun {x y} h => Nat.ne_of_lt h)).filter _
    have hsub : S_a.toFinset ⊆ (Finset.Ico (ceilDiv X (a * a)) (ceilDiv X' (a * a))).filter Nat.Prime := by
      intro p hp
      have hp' := List.mem_filter.mp (List.mem_toFinset.mp hp)
      rw [Finset.mem_filter, Finset.mem_Ico]
      have hcond := of_decide_eq_true hp'.2
      exact ⟨⟨le_trans (le_max_right _ _) hcond.1, hcond.2⟩, hPrime p hp'.1⟩
    have hcard : S_a.length ≤ ((Finset.Ico (ceilDiv X (a * a)) (ceilDiv X' (a * a))).filter Nat.Prime).card := by
      rw [← List.toFinset_card_of_nodup hnodup]; exact Finset.card_le_card hsub
    set La' : ℕ := Δ / (a * a) + 1
    have hLa_le : ceilDiv X' (a * a) ≤ ceilDiv X (a * a) + La' := by
      dsimp only [La', ceilDiv]
      have hd1 := Nat.div_add_mod (X + a * a - 1) (a * a)
      have hd2 := Nat.div_add_mod Δ (a * a)
      have hm1 := Nat.mod_lt (X + a * a - 1) ha2_pos
      have hm2 := Nat.mod_lt Δ ha2_pos
      have hsum : X' + a * a - 1 < (a * a) * ((X + a * a - 1) / (a * a) + Δ / (a * a) + 2) := by
        have : (a * a) * ((X + a * a - 1) / (a * a) + Δ / (a * a) + 2) =
            (a * a) * ((X + a * a - 1) / (a * a)) + (a * a) * (Δ / (a * a)) + 2 * (a * a) := by ring
        omega
      have := Nat.div_lt_of_lt_mul hsum; omega
    have hLa'_ge : 10 ^ 6 ≤ La' := by
      have : 10 ^ 6 ≤ Δ / (a * a) := (Nat.le_div_iff_mul_le ha2_pos).mpr
        (le_trans (Nat.mul_le_mul_left _ (by omega : a * a ≤ Nat.sqrt X' + 1)) hL_big)
      omega
    have hbt := short_interval_primes_le hLa'_ge (ceilDiv X (a * a))
    have hsub2 : Finset.Ico (ceilDiv X (a * a)) (ceilDiv X' (a * a)) ⊆
        Finset.Ico (ceilDiv X (a * a)) (ceilDiv X (a * a) + La') := by
      intro p hp; rw [Finset.mem_Ico] at hp ⊢; omega
    have hcard_R : ((extractRunGaps a X X' P).length : ℝ) ≤ 20 * (La' : ℝ) / Real.log (La' : ℝ) := by
      rw [hlen_eq]
      exact le_trans (by exact_mod_cast le_trans hcard (Finset.card_le_card (Finset.filter_subset_filter _ hsub2))) hbt
    have hL0_le_La' : L0 ≤ (La' : ℝ) := by
      have ha2_lt : ((a * a : ℕ) : ℝ) ≤ ((Nat.sqrt X' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a * a ≤ Nat.sqrt X' + 1)
      have h1 : L0 ≤ (Δ : ℝ) / ((a * a : ℕ) : ℝ) := div_le_div_of_nonneg_left hΔ_pos.le (by positivity) ha2_lt
      have h2 : (Δ : ℝ) / ((a * a : ℕ) : ℝ) ≤ (La' : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hlt : Δ < (Δ / (a * a) + 1) * (a * a) := by
          have := Nat.div_add_mod Δ (a * a); have := Nat.mod_lt Δ ha2_pos
          have hmul : (Δ / (a * a) + 1) * (a * a) = (a * a) * (Δ / (a * a)) + a * a := by ring
          omega
        exact_mod_cast hlt.le
      exact le_trans h1 h2
    have hlog_le : Real.log L0 ≤ Real.log (La' : ℝ) := Real.log_le_log (by linarith) hL0_le_La'
    have hLa'_R : (La' : ℝ) ≤ (Δ : ℝ) / ((lo : ℝ) ^ 2) + 1 := by
      have h1 : ((Δ / (a * a) : ℕ) : ℝ) ≤ (Δ : ℝ) / ((a * a : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self Δ (a * a)
      have h2 : (Δ : ℝ) / ((a * a : ℕ) : ℝ) ≤ (Δ : ℝ) / ((lo : ℝ) ^ 2) := by
        refine div_le_div_of_nonneg_left hΔ_pos.le (sq_pos_of_pos hlo_pos) ?_
        have : lo * lo ≤ a * a := Nat.mul_le_mul ha_ge ha_ge
        have hcast : ((lo * lo : ℕ) : ℝ) ≤ ((a * a : ℕ) : ℝ) := by exact_mod_cast this
        simpa [sq] using hcast
      dsimp only [La']; push_cast; linarith only [h1, h2]
    calc ((extractRunGaps a X X' P).length : ℝ)
        ≤ 20 * (La' : ℝ) / Real.log (La' : ℝ) := hcard_R
      _ ≤ 20 * (La' : ℝ) / Real.log L0 := div_le_div_of_nonneg_left (by positivity) hlogL0_pos hlog_le
      _ ≤ 20 * ((Δ : ℝ) / ((lo : ℝ) ^ 2) + 1) / Real.log L0 :=
          div_le_div_of_nonneg_right (by linarith only [hLa'_R]) hlogL0_pos.le
  -- Sum over `runs`
  have hmBand_le : (mBand : ℝ) ≤ 40 * ((Δ : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log L0 := by
    have hsum_eq : mBand = ((oddRange lo hi).map (fun a => (extractRunGaps a X X' P).length)).sum := by
      dsimp only [mBand, runs, extractBandRuns]; rw [List.map_map]; rfl
    have hsum_bd : (((oddRange lo hi).map (fun a => (extractRunGaps a X X' P).length)).sum : ℝ) ≤
        ((oddRange lo hi).length : ℝ) * (20 * ((Δ : ℝ) / ((lo : ℝ) ^ 2) + 1) / Real.log L0) := by
      have hgen : ∀ (l : List ℕ) (B : ℝ), (∀ a ∈ l, ((extractRunGaps a X X' P).length : ℝ) ≤ B) →
          (((l.map (fun a => (extractRunGaps a X X' P).length)).sum : ℕ) : ℝ) ≤ (l.length : ℝ) * B := by
        intro l B; induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := h x List.mem_cons_self
          have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
          linarith
      exact hgen (oddRange lo hi) _ hrun_len
    have hoddR : ((oddRange lo hi).length : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hodd_len
    have hprod := mul_le_mul_of_nonneg_right hoddR (show 0 ≤ 20 * ((Δ : ℝ) / ((lo : ℝ) ^ 2) + 1) / Real.log L0 by positivity)
    have hrew : (lo : ℝ) * (20 * ((Δ : ℝ) / ((lo : ℝ) ^ 2) + 1) / Real.log L0) =
        20 * ((Δ : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log L0 := by field_simp [hlo_pos.ne']
    have hnn : 0 ≤ 20 * ((Δ : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log L0 := by positivity
    have h2x : 40 * ((Δ : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log L0 = 2 * (20 * ((Δ : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log L0) := by ring
    rw [hsum_eq]; linarith only [hsum_bd, hprod, hrew, hnn, h2x]
  -- Bound `runsGapBits runs` via `double_jensen_gapStreams_bound` on `runs_ne := runs.filter (!·.isEmpty)`
  refine ⟨hruns_len, hmBand_le, ?_⟩
  set runs_ne := runs.filter (fun r => !r.isEmpty)
  have hbits_eq : runsGapBits runs = (runs_ne.map gapStreamBits).sum + runs.length := by
    unfold runsGapBits; dsimp only [runs_ne]
    clear * -
    induction runs with
    | nil => simp
    | cons r rs ih =>
      cases r with
      | nil => simp [gapStreamBits] at ih ⊢; omega
      | cons x xs => simp only [List.map_cons, List.sum_cons, List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.length_cons] at ih ⊢; omega
  have hruns_lenR : (runs.length : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hruns_len
  rw [hbits_eq, Nat.cast_add]
  by_cases hne : runs_ne = []
  · rw [hne]; simp only [List.map_nil, List.sum_nil, Nat.cast_zero, zero_add]
    have hnn1 : 0 ≤ (lo : ℝ) * (((scNatEnc X').length : ℝ) + 3) := by positivity
    have hnn2 : 0 ≤ (40 * ((Δ : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log L0 + 1) *
        (Real.log ((lo : ℝ) ^ 2 * Real.log L0 + 1) / Real.log 2 + 2) := by
      refine mul_nonneg (by positivity) (add_nonneg (div_nonneg (Real.log_nonneg ?_) (Real.log_pos (by norm_num)).le) (by norm_num))
      have : 0 ≤ (lo : ℝ) ^ 2 * Real.log L0 := by positivity
      linarith
    linarith only [hruns_lenR, hnn1, hnn2,
      show (lo : ℝ) * (((scNatEnc X').length : ℝ) + 4) = (lo : ℝ) * (((scNatEnc X').length : ℝ) + 3) + (lo : ℝ) by ring]
  · set t0 : ℝ := 40 * ((Δ : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log L0 + 1
    have hne_each : ∀ r ∈ runs_ne, r ≠ [] := by
      intro r hr; have h := (List.mem_filter.mp hr).2
      cases r with
      | nil => simp at h
      | cons _ _ => simp
    have hmem_each : ∀ r ∈ runs_ne, ∀ x ∈ gapDecode r, X ≤ x ∧ x < X' := by
      intro r hr x hx
      have hr' := (List.mem_filter.mp hr).1
      dsimp only [runs, extractBandRuns] at hr'
      rcases List.mem_map.mp hr' with ⟨a, ha, rfl⟩
      have ha1 : 1 ≤ a := le_trans hlo (mem_oddRange.mp ha).2.1
      have ha_ne : a ≠ 0 := by omega
      have ha2 : 0 < a * a := by nlinarith
      unfold extractRunGaps at hx; simp only [ha_ne, ↓reduceIte] at hx
      rw [gapDecode_scale, gapDecode_scanRangeGaps, List.mem_map] at hx
      rcases hx with ⟨p, hp, rfl⟩
      have hcond := of_decide_eq_true (List.mem_filter.mp hp).2
      exact ⟨(ceilDiv_le_iff ha2).mp (le_trans (le_max_right _ _) hcond.1), (lt_ceilDiv_iff ha2).mp hcond.2⟩
    have hne_len_sum : (runs_ne.map List.length).sum ≤ mBand := by
      dsimp only [runs_ne, mBand]
      clear * -
      induction runs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.filter_cons]; split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega
    have hdj := double_jensen_gapStreams_bound hne hX hne_each hmem_each
      (show ((runs_ne.map List.length).sum : ℝ) ≤ t0 by
        have hcast : ((runs_ne.map List.length).sum : ℝ) ≤ (mBand : ℝ) := by exact_mod_cast hne_len_sum
        dsimp only [t0]; linarith only [hcast, hmBand_le])
    have hruns_ne_len : runs_ne.length ≤ lo := le_trans (List.length_filter_le _ _) hruns_len
    have hratio : (runs_ne.length : ℝ) * (Δ : ℝ) / t0 ≤ (lo : ℝ) ^ 2 * Real.log L0 := by
      have ht0_lo : (Δ : ℝ) / ((lo : ℝ) * Real.log L0) ≤ t0 := by
        dsimp only [t0]
        have h1 : 40 * ((Δ : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log L0 =
            40 * ((Δ : ℝ) / ((lo : ℝ) * Real.log L0)) + 40 * (lo : ℝ) / Real.log L0 := by
          field_simp [hlo_pos.ne', hlogL0_pos.ne']
        have hnn1 : 0 ≤ (Δ : ℝ) / ((lo : ℝ) * Real.log L0) := by positivity
        have hnn2 : 0 ≤ 40 * (lo : ℝ) / Real.log L0 := by positivity
        linarith only [h1, hnn1, hnn2]
      have ht0_pos : 0 < t0 := by positivity
      have hrl : (runs_ne.length : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hruns_ne_len
      rw [div_le_iff₀ ht0_pos]
      have hm := mul_le_mul_of_nonneg_left ht0_lo (show 0 ≤ (lo : ℝ) ^ 2 * Real.log L0 by positivity)
      have hrew : (lo : ℝ) ^ 2 * Real.log L0 * ((Δ : ℝ) / ((lo : ℝ) * Real.log L0)) = (lo : ℝ) * (Δ : ℝ) := by
        field_simp [hlo_pos.ne', hlogL0_pos.ne']
      have h2 := mul_le_mul_of_nonneg_right hrl hΔ_pos.le
      linarith only [hm, hrew, h2]
    have hlog_le : Real.log ((runs_ne.length : ℝ) * (Δ : ℝ) / t0 + 1) ≤ Real.log ((lo : ℝ) ^ 2 * Real.log L0 + 1) :=
      Real.log_le_log (by positivity) (by linarith only [hratio])
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hrl : (runs_ne.length : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hruns_ne_len
    have h1 := mul_le_mul_of_nonneg_right hrl (show 0 ≤ ((scNatEnc X').length : ℝ) + 3 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right hlog_le hlog2_pos.le) 2) (show 0 ≤ t0 by positivity)
    linarith only [hdj, h1, h2, hruns_lenR,
      show (lo : ℝ) * (((scNatEnc X').length : ℝ) + 4) = (lo : ℝ) * (((scNatEnc X').length : ℝ) + 3) + (lo : ℝ) by ring]

/-- General bound on `foldMergeCost` of a list `rs`: each element at reverse-index `j` (0 at end)
is paid `(j + 1)` times. Formally, `foldMergeCost 0 (xs ++ [y]) = foldMergeCost 0 xs + runsGapBits xs + gapStreamBits y + 1`. -/
private lemma foldMergeCost_append_singleton (acc : ℕ) (xs : List (List ℕ)) (y : List ℕ) :
    foldMergeCost acc (xs ++ [y]) ≤
      foldMergeCost acc xs + (acc + runsGapBits xs + gapStreamBits y + 1) := by
  induction xs generalizing acc with
  | nil => simp [foldMergeCost, runsGapBits]
  | cons r rest ih =>
    simp only [List.cons_append, foldMergeCost, runsGapBits_cons]
    have h := ih (acc + gapStreamBits r)
    omega

/-- Geometric series bound `∑_{j=0}^{k-1} (j + 1)^2 / 2^j ≤ 12`. -/
private lemma sum_sq_div_two_pow_le (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j ≤ 12 := by
  have haux : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j =
      12 - (2 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12) / (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h2p : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
      have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      push_cast; rw [h2p]; field_simp [h2ne]; ring
  rw [haux k]
  have hnn : 0 ≤ (2 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 12) / (2 : ℝ) ^ k := by positivity
  linarith

/-- Geometric series bound `∑_{j=0}^{k-1} 1 / 2^j ≤ 2`. -/
private lemma sum_inv_two_pow_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ j ≤ 2 := by
  have hrew : ∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ j = ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ j) := by
    refine Finset.sum_congr rfl fun j _ => by rw [div_pow, one_pow]
  rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hrew2 : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) := by ring
  linarith only [hrew2, hnn]

/-- Monotonicity of `dyadicSpaceMaxGen` in the step-space function `S`. -/
private lemma dyadicSpaceMaxGen_mono
    {S1 S2 : ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) → ℕ}
    (hS : ∀ y, S1 y ≤ S2 y) :
    ∀ (fuel lo bCut X X' : ℕ) (P : List ℕ),
      dyadicSpaceMaxGen S1 lo bCut X X' P fuel ≤ dyadicSpaceMaxGen S2 lo bCut X X' P fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; simp [dyadicSpaceMaxGen]
  | succ fuel ih =>
    intro lo bCut X X' P
    unfold dyadicSpaceMaxGen; dsimp only
    split_ifs
    · exact hS _
    · exact hS _
    · exact max_le_max (hS _) (ih _ _ _ _ _)

private lemma runsGapBits_append (xs ys : List (List ℕ)) :
    runsGapBits (xs ++ ys) = runsGapBits xs + runsGapBits ys := by
  unfold runsGapBits; rw [List.map_append, List.sum_append]

set_option maxHeartbeats 2000000 in
/-- Single-band step bounds on `dyadicStepTimeOf`, `dyadicStepSpaceBound`, and merged band bit-length
at depth `r` (`lo = 3 * 2^r ≤ smallHi`). -/
private lemma dyadicBand_step_bounds
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    {X L : ℕ} {P_full P_r : List ℕ} {r : ℕ}
    (hX_lo : thm2SmallCutoffN0 (computeSieveParams N) ≤ X)
    (hL_pos : 1 ≤ L) (hX'_le : X + L ≤ (computeSieveParams N).n)
    (hL_big : 10 ^ 6 * (Nat.sqrt (X + L) + 1) ≤ L)
    (hlogL0 : log1 (N : ℝ) / 8 ≤ Real.log ((L : ℝ) / ((Nat.sqrt (X + L) + 1 : ℕ) : ℝ)))
    (hpw : (gapDecode P_full).Pairwise (· < ·))
    (hPrime : ∀ p ∈ gapDecode P_full, p.Prime)
    {Cp : ℝ} (hCp1 : 1 ≤ Cp)
    (hCp : ∀ (U : ℕ) (gs : List ℕ), 4 ≤ U → (gapDecode gs).Pairwise (· < ·) →
      (∀ p ∈ gapDecode gs, p.Prime ∧ p < U) →
      (gapStreamBits gs : ℝ) ≤ Cp * ((U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) + Real.log (U : ℝ) + 1))
    {K : ℕ} (hK_le : (K : ℝ) ≤ 2 * Cm * log2 (N : ℝ))
    (hK_mul : ∀ k ≤ 16 * (natEnc (X + L)).length + 16, mulTimeBound M k ≤ K * (k + 1))
    (hlo_sm : 3 * 2 ^ r ≤ min (max 3 (Nat.sqrt (Nat.sqrt (X + L)))) (Nat.sqrt (X + L)))
    (hPr : gapDecode P_r = (gapDecode P_full).filter (fun p => decide (0 ≤ p ∧ p < ceilDiv (X + L) ((3 * 2 ^ r) * (3 * 2 ^ r))))) :
    let X' := X + L
    let smallHi := min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')
    let lo := 3 * 2 ^ r
    let hi := min (2 * lo - 1) smallHi
    let G_r := mergeGapRuns (extractBandRuns lo hi X X' P_r)
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) : ℝ) ≤
      10 ^ 20 * Cp * Cm *
        ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
         ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) +
         (2 : ℝ) ^ r * l1 ^ 3) ∧
    (dyadicStepSpaceBound M lo smallHi X X' P_r : ℝ) ≤
      10 ^ 12 * Cp * Cm * Mp * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) ∧
    (gapStreamBits G_r : ℝ) ≤
      5000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) := by
  set X' := X + L
  set smallHi := min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hl2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
  have hX'_R : (X' : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hX'_le) c.hn_hi
  have hX'_ge_sqrtN : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (X' : ℝ) := by
    have hsq := (ctx_n0_spec c).2.1
    have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt ((computeSieveParams N).n : ℝ) := Real.sqrt_le_sqrt c.hn_lo.le
    have h2 : Real.sqrt ((computeSieveParams N).n : ℝ) ≤ (Nat.sqrt (computeSieveParams N).n + 1 : ℕ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have := Nat.lt_succ_sqrt (computeSieveParams N).n
      exact_mod_cast (by nlinarith : (computeSieveParams N).n ≤ (Nat.sqrt (computeSieveParams N).n + 1) ^ 2)
    have h3 : ((Nat.sqrt (computeSieveParams N).n + 1 : ℕ) : ℝ) ≤ (X' : ℝ) := by exact_mod_cast (show _ ≤ X' by omega)
    rw [← Real.sqrt_eq_rpow (N : ℝ)]; linarith only [h1, h2, h3]
  have hsmallHi_le_4 : (smallHi : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : smallHi ≤ max 3 (Nat.sqrt (Nat.sqrt X')) := min_le_left _ _
    have hsq4 : (Nat.sqrt (Nat.sqrt X') : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have ha := natSqrt_cast_le_realSqrt (Nat.sqrt X')
      have hb := Real.sqrt_le_sqrt (natSqrt_cast_le_realSqrt X')
      have hc := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hX'_R)
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Real.sqrt_nonneg 2)] at hc
      have h4 : Real.sqrt (Real.sqrt 2) ≤ 2 := by
        rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
        rw [Real.sqrt_le_iff]; norm_num
      rw [Real.sqrt_eq_rpow (N : ℝ), Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le] at hc
      norm_num at hc
      have hm := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4))
      linarith only [ha, hb, hc, hm]
    have hN14 : (3 : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
      have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) := by rw [show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]; linarith only [h1000]
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; linarith only [h2]
    rcases max_choice 3 (Nat.sqrt (Nat.sqrt X')) with hm | hm
    · have : smallHi ≤ 3 := by omega
      linarith only [show (smallHi : ℝ) ≤ 3 by exact_mod_cast this, hN14]
    · have : smallHi ≤ Nat.sqrt (Nat.sqrt X') := by omega
      linarith only [show (smallHi : ℝ) ≤ (Nat.sqrt (Nat.sqrt X') : ℝ) by exact_mod_cast this, hsq4]
  have hsmallHi_sq : smallHi * smallHi ≤ Nat.sqrt X' := by
    have h1 : smallHi ≤ max 3 (Nat.sqrt (Nat.sqrt X')) := min_le_left _ _
    have h2 : Nat.sqrt (Nat.sqrt X') * Nat.sqrt (Nat.sqrt X') ≤ Nat.sqrt X' := Nat.sqrt_le _
    have h3 : 9 ≤ Nat.sqrt X' := by
      have hN1000 : (10000 : ℝ) ≤ (X' : ℝ) := by
        have h150 := c.h150
        have hN4 : (10000 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
          have : (10000 : ℝ) ≤ l1 ^ 150 := by
            calc (10000 : ℝ) ≤ (10 : ℝ) ^ 150 := by norm_num
              _ ≤ l1 ^ 150 := pow_le_pow_left₀ (by norm_num) (by linarith only [c.hl1]) 150
          linarith only [this, h150]
        have h42 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        linarith only [hN4, h42, hX'_ge_sqrtN]
      have hX'100 : 100 ≤ X' := by exact_mod_cast (by linarith only [hN1000] : (100 : ℝ) ≤ (X' : ℝ))
      rw [Nat.le_sqrt]; omega
    rcases max_choice 3 (Nat.sqrt (Nat.sqrt X')) with hm | hm
    · have : smallHi ≤ 3 := by omega
      nlinarith only [this, h3]
    · have : smallHi ≤ Nat.sqrt (Nat.sqrt X') := by omega
      exact le_trans (Nat.mul_le_mul this this) h2
  have hlenX' : ((natEnc X').length : ℝ) ≤ 4 * l1 := by
    have h1 : (natEnc X').length ≤ thm2ConvBitN (computeSieveParams N) := by
      unfold thm2ConvBitN; have := natEnc_length_mono hX'_le; omega
    exact le_trans (by exact_mod_cast h1) (ctx_bitN_hi c)
  have hlenX'_sc : ((scNatEnc X').length : ℝ) ≤ 4 * l1 := by exact hlenX'
  have hmulSpace_bd : (mulSpaceBound M (16 * (natEnc X').length + 16) : ℝ) ≤ 10 ^ 5 * Cm * Mp * l1 * l2 := by
    have h2 : mulTimeBound M (16 * (natEnc X').length + 16) ≤ K * (16 * (natEnc X').length + 17) :=
      hK_mul _ le_rfl
    have h3 : (mulTimeBound M (16 * (natEnc X').length + 16) : ℝ) ≤ (K : ℝ) * (16 * (natEnc X').length + 17) := by
      exact_mod_cast h2
    have h4 : (K : ℝ) * (16 * ((natEnc X').length : ℝ) + 17) ≤ 200 * Cm * l1 * l2 := by
      have ha : 16 * ((natEnc X').length : ℝ) + 17 ≤ 65 * l1 := by linarith only [hlenX', c.hl1]
      have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
      have hm := mul_le_mul hK_le ha (by positivity) (by positivity)
      linarith only [hm, show 2 * Cm * l2 * (65 * l1) = 130 * Cm * l1 * l2 by ring,
        show 0 ≤ Cm * l1 * l2 by have := c.hCm1; positivity]
    unfold mulSpaceBound; push_cast
    have hm := mul_le_mul (le_trans h3 h4) c.hMp_ge (Nat.cast_nonneg _) (by have := c.hCm1; positivity)
    have h1l : l1 ≤ Cm * Mp * l1 * l2 := by
      have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hCm1 c.hMp1
      have h12 : l1 ≤ l1 * l2 := le_mul_of_one_le_right hl1_pos.le (by linarith only [c.hl2])
      have h3' := le_mul_of_one_le_left (mul_nonneg hl1_pos.le hl2_pos.le) hCM
      linarith only [h12, h3', show Cm * Mp * (l1 * l2) = Cm * Mp * l1 * l2 by ring]
    linarith only [hm, hlenX', h1l, c.hl1, show 200 * Cm * l1 * l2 * Mp = 200 * Cm * Mp * l1 * l2 by ring,
      show 0 ≤ Cm * Mp * l1 * l2 by have := c.hCm1; have := c.hMp1; positivity]
  set lo := 3 * 2 ^ r
  set hi := min (2 * lo - 1) smallHi
  set runs := extractBandRuns lo hi X X' P_r
  set G_r := mergeGapRuns runs
  set mBand := (runs.map List.length).sum
  have hlo_pos : 1 ≤ lo := by dsimp only [lo]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
  have hlo_ne : lo ≠ 0 := by omega
  have hlo_R : (lo : ℝ) = 3 * (2 : ℝ) ^ r := by dsimp only [lo]; push_cast; ring
  have hlo_pos_R : (0 : ℝ) < (lo : ℝ) := by positivity
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hhi_le_sm : hi ≤ smallHi := min_le_right _ _
  have hhi_le_2lo : hi ≤ 2 * lo - 1 := min_le_left _ _
  have hhi_sq : hi * hi ≤ Nat.sqrt X' := le_trans (Nat.mul_le_mul hhi_le_sm hhi_le_sm) hsmallHi_sq
  have hlo_le_X' : lo ≤ X' := le_trans hlo_sm (le_trans (min_le_right _ _) (Nat.sqrt_le_self X'))
  have hsm_le_X' : smallHi ≤ X' := le_trans (min_le_right _ _) (Nat.sqrt_le_self X')
  have hhi_le_X' : hi ≤ X' := le_trans hhi_le_sm hsm_le_X'
  have hLbit_le : (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 17 * l1 := by
    have h1 : (natEnc lo).length ≤ (natEnc X').length := natEnc_length_mono hlo_le_X'
    have h2 : (natEnc smallHi).length ≤ (natEnc X').length := natEnc_length_mono hsm_le_X'
    have h3 : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
    have hnat : (natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 ≤ 4 * (natEnc X').length + 1 := by omega
    have hcast : (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 4 * ((natEnc X').length : ℝ) + 1 := by exact_mod_cast hnat
    linarith only [hcast, hlenX', c.hl1]
  have hLbit_hi : (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 17 * l1 := by
    have h1 : (natEnc hi).length ≤ (natEnc smallHi).length := natEnc_length_mono hhi_le_sm
    have h2 : (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤
        (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : _ ≤ _)
    linarith only [h2, hLbit_le]
  -- Bit-length bound on `P_r`
  have hPr_bits : (gapStreamBits P_r : ℝ) ≤
      20 * Cp * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1 + l1) := by
    set U := max 4 (ceilDiv X' (lo * lo))
    have hPr_pw : (gapDecode P_r).Pairwise (· < ·) := by rw [hPr]; exact hpw.filter _
    have hPr_mem : ∀ p ∈ gapDecode P_r, p.Prime ∧ p < U := by
      intro p hp; rw [hPr] at hp
      have h1 := List.mem_filter.mp hp
      exact ⟨hPrime p h1.1, lt_of_lt_of_le (of_decide_eq_true h1.2).2 (le_max_right _ _)⟩
    have hgb := hCp U P_r (le_max_left _ _) hPr_pw hPr_mem
    by_cases hU_small : ceilDiv X' (lo * lo) ≤ 4
    · have hU4 : U = 4 := max_eq_left hU_small
      rw [hU4] at hgb
      have h4 : (4 : ℝ) * Real.log (Real.log 4 + 2) / Real.log 4 + Real.log 4 + 1 ≤ l1 := by
        have hlog4_ge1 : (1 : ℝ) < Real.log 4 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith only [Real.exp_one_lt_d9]
        have hlog4_le2 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h4' : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
            rw [← Real.exp_nat_mul] at h4'; norm_num at h4'; linarith only [h4']
          calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
            _ = 2 := Real.log_exp 2
        have hll4 : Real.log (Real.log 4 + 2) ≤ 4 := by
          linarith only [Real.log_le_sub_one_of_pos (show 0 < Real.log 4 + 2 by linarith), hlog4_le2]
        have hdiv : (4 : ℝ) * Real.log (Real.log 4 + 2) / Real.log 4 ≤ 16 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith only [hll4, hlog4_ge1]
        linarith only [hdiv, hlog4_le2, c.hl1]
      have hCp_nn0 : 0 ≤ Cp := by linarith only [hCp1]
      have hnn : 0 ≤ Cp * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) := by positivity
      have hnn2 : 0 ≤ Cp * l1 := by positivity
      have hm := mul_le_mul_of_nonneg_left h4 hCp_nn0
      linarith only [hgb, hm, hnn, hnn2,
        show 20 * Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) =
          20 * (Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1)) + 20 * (Cp * l1) by ring]
    · push Not at hU_small
      have hU_eq : U = ceilDiv X' (lo * lo) := max_eq_right hU_small.le
      have hU_le : (U : ℝ) ≤ 2 * (X' : ℝ) / ((lo : ℝ) ^ 2) := by
        rw [hU_eq]
        have h1 : ceilDiv X' (lo * lo) ≤ X' / (lo * lo) + 1 := by
          unfold ceilDiv; have hd := Nat.div_add_mod X' (lo * lo)
          have hlo2 : 0 < lo * lo := by nlinarith
          have hm := Nat.mod_lt X' hlo2
          have : X' + lo * lo - 1 < (lo * lo) * (X' / (lo * lo) + 2) := by
            have hr : (lo * lo) * (X' / (lo * lo) + 2) = (lo * lo) * (X' / (lo * lo)) + 2 * (lo * lo) := by ring
            omega
          have := Nat.div_lt_of_lt_mul this; omega
        have h3 : ceilDiv X' (lo * lo) ≤ 2 * (X' / (lo * lo)) := by omega
        have h4 : ((X' / (lo * lo) : ℕ) : ℝ) ≤ (X' : ℝ) / ((lo : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have := Nat.div_mul_le_self X' (lo * lo)
          have hcast : ((X' / (lo * lo) : ℕ) : ℝ) * ((lo * lo : ℕ) : ℝ) ≤ (X' : ℝ) := by exact_mod_cast this
          simpa [sq] using hcast
        have h5 : (ceilDiv X' (lo * lo) : ℝ) ≤ 2 * ((X' / (lo * lo) : ℕ) : ℝ) := by exact_mod_cast h3
        linarith only [h4, h5, show 2 * ((X' : ℝ) / (lo : ℝ) ^ 2) = 2 * (X' : ℝ) / (lo : ℝ) ^ 2 by ring]
      have hU_le_2N : (U : ℝ) ≤ 2 * (N : ℝ) := by
        have : U ≤ X' := by
          rw [hU_eq]; unfold ceilDiv
          have hlo2 : 1 ≤ lo * lo := by nlinarith
          have hle1 : X' + lo * lo ≤ (lo * lo) * (X' + 1) := by nlinarith
          have hlt1 : X' + lo * lo - 1 < (lo * lo) * (X' + 1) := by omega
          have := Nat.div_lt_of_lt_mul hlt1; omega
        exact le_trans (by exact_mod_cast this) hX'_R
      have hlogU_le : Real.log (U : ℝ) ≤ 2 * l1 := by
        have hN2 : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
          have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
          nlinarith only [h1000]
        have h1 := Real.log_le_log (by positivity) (le_trans hU_le_2N hN2)
        rw [Real.log_pow] at h1; push_cast at h1; dsimp only [l1, log1]; linarith only [h1]
      have hllU_le : Real.log (Real.log (U : ℝ) + 2) ≤ 2 * l2 := by
        have h1 : Real.log (U : ℝ) + 2 ≤ l1 ^ 2 := by nlinarith only [hlogU_le, c.hl1]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; change _ ≤ 2 * Real.log l1; push_cast at h2; linarith only [h2]
      have hlo_sq_le : lo * lo ≤ Nat.sqrt X' := le_trans (Nat.mul_le_mul hlo_sm hlo_sm) hsmallHi_sq
      have hU_ge : (N : ℝ) ^ ((1 : ℝ) / 4) / 2 ≤ (U : ℝ) := by
        have h1 : (X' : ℝ) / ((lo : ℝ) ^ 2) ≤ (U : ℝ) := by
          rw [hU_eq, div_le_iff₀ (by positivity)]
          have h2 : X' ≤ (lo * lo) * ceilDiv X' (lo * lo) := (ceilDiv_le_iff (by nlinarith)).mp le_rfl
          have hcast : (X' : ℝ) ≤ ((lo * lo : ℕ) : ℝ) * (ceilDiv X' (lo * lo) : ℝ) := by exact_mod_cast h2
          simpa [sq, mul_comm] using hcast
        have h2 : ((lo : ℝ) ^ 2) ≤ Real.sqrt (X' : ℝ) := by
          have hcast : ((lo * lo : ℕ) : ℝ) ≤ (Nat.sqrt X' : ℝ) := by exact_mod_cast hlo_sq_le
          have hsq : (lo : ℝ) ^ 2 = ((lo * lo : ℕ) : ℝ) := by push_cast; ring
          linarith only [hcast, hsq, natSqrt_cast_le_realSqrt X']
        have hX'_pos : (0 : ℝ) < (X' : ℝ) := lt_of_lt_of_le (by positivity) hX'_ge_sqrtN
        have h3 : Real.sqrt (X' : ℝ) ≤ (X' : ℝ) / ((lo : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hm := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (X' : ℝ))
          rw [Real.mul_self_sqrt hX'_pos.le] at hm; exact hm
        have h4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (X' : ℝ) := by
          have := Real.sqrt_le_sqrt hX'_ge_sqrtN
          rw [Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le] at this
          norm_num at this; exact this
        linarith only [h1, h3, h4, Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4)]
      have hlogU_ge5 : l1 / 5 ≤ Real.log (U : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hU_ge
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hN_pos] at h1
        have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hl1_eq : Real.log (N : ℝ) = l1 := rfl
        rw [hl1_eq] at h1
        linarith only [h1, hlog2_le, c.hl1]
      have htot : (U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) + Real.log (U : ℝ) + 1 ≤
          20 * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1 + l1) := by
        have hnum := mul_le_mul hU_le hllU_le (Real.log_nonneg (by linarith only [hlogU_ge5, c.hl1])) (by positivity)
        have hdiv5 := div_le_div₀ (by positivity) hnum (by linarith only [hl1_pos]) hlogU_ge5
        have hrew5 : (2 * (X' : ℝ) / (lo : ℝ) ^ 2 * (2 * l2)) / (l1 / 5) =
            20 * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1) := by field_simp [hl1_pos.ne', hlo_pos_R.ne']; ring
        linarith only [hdiv5, hrew5, hlogU_le, c.hl1]
      have h1 := mul_le_mul_of_nonneg_left htot (by linarith only [hCp1] : 0 ≤ Cp)
      linarith only [hgb, h1, show Cp * (20 * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1)) =
        20 * Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) by ring]
  -- Band run counts and bit-lengths via `extractBandRuns_counts_and_bits`
  have hPr_pw : (gapDecode P_r).Pairwise (· < ·) := by rw [hPr]; exact hpw.filter _
  have hPr_prime : ∀ p ∈ gapDecode P_r, p.Prime := fun p hp => by rw [hPr] at hp; exact hPrime p (List.mem_filter.mp hp).1
  have hEB := extractBandRuns_counts_and_bits hlo_pos hhi_le_2lo (by omega : X < X') hhi_sq
    (by dsimp only [X']; rw [Nat.add_sub_cancel_left]; exact hL_big) hPr_pw hPr_prime
  have hΔeq : X' - X = L := by dsimp only [X']; omega
  rw [hΔeq] at hEB
  have hL_pos_R : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlogL0_pos : 0 < Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) := by linarith only [hlogL0, hl1_pos]
  have hlogL0_le : Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) ≤ 2 * l1 := by
    have h1 : (L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) :=
      le_trans (div_le_self (Nat.cast_nonneg L) (by exact_mod_cast (show 1 ≤ Nat.sqrt X' + 1 by omega)))
        (le_trans (by exact_mod_cast (Nat.le_add_left L X)) hX'_R)
    have hN2 : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
      nlinarith only [h1000]
    have h2 := Real.log_le_log (by positivity) (le_trans h1 hN2)
    rw [Real.log_pow] at h2; push_cast at h2
    have hcast_eq : ((Nat.sqrt X' + 1 : ℕ) : ℝ) = (Nat.sqrt X' : ℝ) + 1 := by push_cast; ring
    have hl1_eq : Real.log (N : ℝ) = l1 := rfl
    rw [hcast_eq, ← hl1_eq]; exact h2
  have hmBand_bd : (mBand : ℝ) ≤ 320 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / l1 := by
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ 40 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) by positivity)
      (by linarith only [hl1_pos] : 0 < l1 / 8) hlogL0
    have hrew : 40 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / (l1 / 8) =
        320 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / l1 := by field_simp [hl1_pos.ne', hlo_pos_R.ne']; ring
    linarith only [hEB.2.1, h1, hrew]
  have hlog_band : Real.log ((lo : ℝ) ^ 2 * Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1) / Real.log 2 + 2 ≤
      10 * (((r : ℝ) + 2) * l2) := by
    have harg : (lo : ℝ) ^ 2 * Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1 ≤
        (2 : ℝ) ^ (2 * r + 5) * l1 := by
      have h1 : (lo : ℝ) ^ 2 = 9 * (2 : ℝ) ^ (2 * r) := by
        rw [hlo_R, mul_pow, ← pow_mul, mul_comm r 2]; norm_num
      have h2 : (2 : ℝ) ^ (2 * r + 5) = 32 * (2 : ℝ) ^ (2 * r) := by rw [pow_add]; norm_num; ring
      have hm := mul_le_mul_of_nonneg_left hlogL0_le (sq_nonneg (lo : ℝ))
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * r) := one_le_pow₀ (by norm_num)
      nlinarith only [h1, h2, hm, h2p, c.hl1]
    have harg_pos : 0 < (lo : ℝ) ^ 2 * Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1 := by
      have := mul_pos (sq_pos_of_pos hlo_pos_R) hlogL0_pos; linarith
    have hlog1 := Real.log_le_log harg_pos harg
    rw [Real.log_mul (by positivity) hl1_pos.ne', Real.log_pow] at hlog1
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hdiv : (((2 * r + 5 : ℕ) : ℝ) * Real.log 2 + Real.log l1) / Real.log 2 ≤
        2 * (r : ℝ) + 5 + 2 * l2 := by
      rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
      have h2l : Real.log l1 / Real.log 2 ≤ 2 * l2 := by
        change l2 / Real.log 2 ≤ 2 * l2; rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_ge, hl2_pos]
      push_cast; linarith only [h2l]
    have hle := div_le_div_of_nonneg_right hlog1 hlog2_pos.le
    have hcomb : 2 * (r : ℝ) + 5 + 2 * l2 + 2 ≤ 10 * (((r : ℝ) + 2) * l2) := by
      nlinarith only [c.hl2, Nat.cast_nonneg (α := ℝ) r]
    linarith only [hle, hdiv, hcomb]
  have hrunsBits_bd : (runsGapBits runs : ℝ) ≤
      5000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) := by
    have h1 : (lo : ℝ) * (((scNatEnc X').length : ℝ) + 4) ≤ 15 * ((2 : ℝ) ^ r * l1) := by
      have ha : ((scNatEnc X').length : ℝ) + 4 ≤ 5 * l1 := by linarith only [hlenX'_sc, c.hl1]
      have hm := mul_le_mul_of_nonneg_left ha hlo_pos_R.le
      rw [hlo_R] at hm ⊢; linarith only [hm, show 3 * (2 : ℝ) ^ r * (5 * l1) = 15 * ((2 : ℝ) ^ r * l1) by ring]
    have hr_le_2l1 : (r : ℝ) ≤ 2 * l1 := by
      have h2r_le : (2 : ℝ) ^ r ≤ (N : ℝ) := by
        have h1 : (lo : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hlo_le_X') hX'_R
        rw [hlo_R] at h1; linarith only [h1, h2r_pos]
      have hlog2r := Real.log_le_log h2r_pos h2r_le
      rw [Real.log_pow] at hlog2r
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      change (r : ℝ) * Real.log 2 ≤ l1 at hlog2r
      nlinarith only [hlog2r, hlog2_ge, Nat.cast_nonneg (α := ℝ) r]
    have hlo_term : (320 * ((lo : ℝ) / l1) + 1) * (10 * (((r : ℝ) + 2) * l2)) ≤ 4000 * ((2 : ℝ) ^ r * l1) := by
      have hrl2 : ((r : ℝ) + 2) * l2 / l1 ≤ 3 * l2 := by
        rw [div_le_iff₀ hl1_pos]; nlinarith only [hr_le_2l1, c.hl1, hl2_pos]
      have h1 : 320 * ((lo : ℝ) / l1) * (10 * (((r : ℝ) + 2) * l2)) ≤ 3200 * (3 * (2 : ℝ) ^ r) * (3 * l2) := by
        have hrew : 320 * ((lo : ℝ) / l1) * (10 * (((r : ℝ) + 2) * l2)) =
            3200 * (lo : ℝ) * (((r : ℝ) + 2) * l2 / l1) := by field_simp [hl1_pos.ne']; ring
        rw [hrew, hlo_R]
        exact mul_le_mul_of_nonneg_left hrl2 (by positivity)
      have h3200 : 3200 * (3 * (2 : ℝ) ^ r) * (3 * l2) ≤ 3000 * ((2 : ℝ) ^ r * l1) := by
        -- Wait: `3200 * 9 = 28800`, so `l2 ≤ l1 / 10` gives `2880 * 2^r * l1`!
        have hl2_10 : l2 ≤ l1 / 10 := by
          have h100 : Real.log 100 ≤ 5 := by
            have : (100 : ℝ) ≤ Real.exp 5 := by
              have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
              have h5 : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
              rw [← Real.exp_nat_mul] at h5; norm_num at h5; linarith only [h5]
            calc Real.log 100 ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) this
              _ = 5 := Real.log_exp 5
          have hdiv : l2 = Real.log (l1 / 100) + Real.log 100 := by
            have heq : l1 = (l1 / 100) * 100 := by ring
            change Real.log l1 = _; conv_lhs => rw [heq]
            rw [Real.log_mul (by linarith only [c.hl1]) (by norm_num)]
          have hle := Real.log_le_sub_one_of_pos (show 0 < l1 / 100 by linarith only [c.hl1])
          linarith only [hdiv, hle, h100, c.hl1]
        have hm := mul_le_mul_of_nonneg_left hl2_10 (show 0 ≤ 28800 * (2 : ℝ) ^ r by positivity)
        linarith only [hm, show 3200 * (3 * (2 : ℝ) ^ r) * (3 * l2) = 28800 * (2 : ℝ) ^ r * l2 by ring,
          show 28800 * (2 : ℝ) ^ r * (l1 / 10) = 2880 * ((2 : ℝ) ^ r * l1) by ring,
          show 0 ≤ (2 : ℝ) ^ r * l1 by positivity]
      have h2 : 10 * (((r : ℝ) + 2) * l2) ≤ 1000 * ((2 : ℝ) ^ r * l1) := by
        have hr2 : (r : ℝ) + 2 ≤ 3 * (2 : ℝ) ^ r := by
          have hnat : r + 2 ≤ 3 * 2 ^ r := by
            have := Nat.lt_two_pow_self (n := r); omega
          exact_mod_cast hnat
        have hm := mul_le_mul hr2 c.hl2_le_l1 hl2_pos.le (by positivity)
        linarith only [hm, show 3 * (2 : ℝ) ^ r * l1 = 3 * ((2 : ℝ) ^ r * l1) by ring,
          show 0 ≤ (2 : ℝ) ^ r * l1 by positivity]
      linarith only [h1, h3200, h2]
    have hL_term : 320 * ((L : ℝ) / ((3 * (2 : ℝ) ^ r) * l1)) * (10 * (((r : ℝ) + 2) * l2)) ≤
        2000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1)) := by
      have hrew : 320 * ((L : ℝ) / ((3 * (2 : ℝ) ^ r) * l1)) * (10 * (((r : ℝ) + 2) * l2)) =
          (3200 / 3) * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1)) := by
        field_simp [hl1_pos.ne', h2r_pos.ne']; ring
      have hnn : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
      linarith only [hrew, hnn]
    have hbd1 : (40 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1) ≤
        320 * ((L : ℝ) / ((3 * (2 : ℝ) ^ r) * l1)) + (320 * ((lo : ℝ) / l1) + 1) := by
      have ha : 40 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) ≤
          320 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / l1 := by
        have := div_le_div_of_nonneg_left (show 0 ≤ 40 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) by positivity)
          (by linarith only [hl1_pos] : 0 < l1 / 8) hlogL0
        have hrew : 40 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / (l1 / 8) = 320 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / l1 := by
          field_simp [hl1_pos.ne', hlo_pos_R.ne']; ring
        linarith only [this, hrew]
      have hrew : 320 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / l1 =
          320 * ((L : ℝ) / ((3 * (2 : ℝ) ^ r) * l1)) + 320 * ((lo : ℝ) / l1) := by
        rw [hlo_R]; field_simp [hl1_pos.ne', h2r_pos.ne']
      linarith only [ha, hrew]
    have hlog_b_nn : 0 ≤ Real.log ((lo : ℝ) ^ 2 * Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1) / Real.log 2 + 2 := by
      have hgt1 : (1 : ℝ) < (lo : ℝ) ^ 2 * Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1 := by
        have := mul_pos (sq_pos_of_pos hlo_pos_R) hlogL0_pos; linarith
      have hlp := Real.log_pos hgt1
      have h2p : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hprod := mul_le_mul hbd1 hlog_band hlog_b_nn (by positivity)
    have hnn1 : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ r * l1 := by positivity
    linarith only [hEB.2.2, h1, hprod, hL_term, hlo_term, hnn1, hnn2,
      show (320 * ((L : ℝ) / (3 * (2 : ℝ) ^ r * l1)) + (320 * ((lo : ℝ) / l1) + 1)) * (10 * (((r : ℝ) + 2) * l2)) =
        320 * ((L : ℝ) / (3 * (2 : ℝ) ^ r * l1)) * (10 * (((r : ℝ) + 2) * l2)) +
        (320 * ((lo : ℝ) / l1) + 1) * (10 * (((r : ℝ) + 2) * l2)) by ring]
  -- Bit-length of `hi` is `≤ r + 5`, and `Nat.log 2 (runs.length + 1) + 2 ≤ r + 6`
  have hhi_len_R : (2 * ((natEnc hi).length : ℝ) + 1) ≤ 4 * ((r : ℝ) + 2) := by
    have hlt : hi < 2 ^ (r + 3) := by
      have : 2 * lo - 1 < 6 * 2 ^ r := by dsimp only [lo]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
      have : 6 * 2 ^ r < 2 ^ (r + 3) := by rw [pow_add]; norm_num; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
      omega
    have hsz : (natEnc hi).length ≤ r + 3 := by rw [natEnc_length, Nat.size_le]; exact hlt
    have hcast : ((natEnc hi).length : ℝ) ≤ (r : ℝ) + 3 := by exact_mod_cast hsz
    linarith only [hcast]
  have hlogRuns_R : ((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) + 2 ≤ 3 * ((r : ℝ) + 2) := by
    have hlt : runs.length + 1 < 2 ^ (r + 3) := by
      have h1 : runs.length ≤ lo := hEB.1
      have h2 : lo + 1 < 2 ^ (r + 3) := by dsimp only [lo]; rw [pow_add]; norm_num; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
      omega
    have hlog : Nat.log 2 (runs.length + 1) ≤ r + 3 := by
      by_contra hgt; push Not at hgt
      have h1 : 2 ^ (r + 3) ≤ 2 ^ Nat.log 2 (runs.length + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero runs.length)
      have h3 := le_trans h1 h2
      omega
    have hcast : ((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) ≤ (r : ℝ) + 3 := by exact_mod_cast hlog
    linarith only [hcast]
  -- Step time bound `dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r)))`
  have hW_arg : ∀ a ∈ oddRange lo hi,
      2 * (natEnc a).length + maxBitLen (scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P_r) ≤
        16 * (natEnc X').length + 16 := by
    intro a ha
    have ha_le : a ≤ X' := le_trans (mem_oddRange.mp ha).2.2 hhi_le_X'
    have h1 : (natEnc a).length ≤ (natEnc X').length := natEnc_length_mono ha_le
    set sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv X' (a * a)) P_r
    have hsc_le : ∀ x ∈ sc, (natEnc x).length ≤ (natEnc X').length := by
      have hdec_le : ∀ x ∈ gapDecode sc, x ≤ X' := by
        intro x hx; dsimp only [sc] at hx; rw [gapDecode_scanRangeGaps] at hx
        have hcond := of_decide_eq_true (List.mem_filter.mp hx).2
        have ha2 : 1 ≤ a * a := by have := (mem_oddRange.mp ha).2.1; nlinarith
        have hcd : ceilDiv X' (a * a) ≤ X' := by
          unfold ceilDiv
          have hle1 : X' + a * a ≤ (a * a) * (X' + 1) := by nlinarith
          have hlt1 : X' + a * a - 1 < (a * a) * (X' + 1) := by omega
          have := Nat.div_lt_of_lt_mul hlt1; omega
        omega
      cases hsc : sc with
      | nil => intro _ h; cases h
      | cons p0 ds =>
        have hdec' : ∀ x ∈ gapDecode (p0 :: ds), x ≤ X' := by simpa [hsc] using hdec_le
        have hp0 : p0 ≤ X' := hdec' p0 (by simp [gapDecode])
        have hsum : ds.sum ≤ X' := by
          have hgen2 : ∀ (acc : ℕ) (ls : List ℕ), acc ≤ X' → (∀ x ∈ gapDecodeAux acc ls, x ≤ X') → acc + ls.sum ≤ X' := by
            intro acc ls; induction ls generalizing acc with
            | nil => intro ha' _; simp; exact ha'
            | cons d rest ihr =>
              intro _ hall
              have hd_le : acc + d ≤ X' := hall (acc + d) (by simp [gapDecodeAux])
              have hrest := ihr (acc + d) hd_le (fun y hy => hall y (by simp [gapDecodeAux, hy]))
              simp only [List.sum_cons]; omega
          have := hgen2 p0 ds hp0 (fun y hy => hdec' y (by simp [gapDecode, hy]))
          omega
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hds
        · exact natEnc_length_mono hp0
        · exact natEnc_length_mono (le_trans (List.le_sum_of_mem hds) hsum)
    have hmb : Repair.maxBitLen sc ≤ (natEnc X').length := by
      unfold Repair.maxBitLen
      have hfold : ∀ (a : ℕ) (ls : List ℕ), a ≤ (natEnc X').length →
          (∀ k ∈ ls, k ≤ (natEnc X').length) → ls.foldl max a ≤ (natEnc X').length := by
        intro a ls; induction ls generalizing a with
        | nil => intro ha _; exact ha
        | cons z zs ih => intro ha hall; exact ih (max a z) (max_le ha (hall z List.mem_cons_self)) (fun w hw => hall w (List.mem_cons_of_mem z hw))
      refine hfold 0 _ (Nat.zero_le _) fun k hk => ?_
      rcases List.mem_map.mp hk with ⟨x, hx, rfl⟩
      exact hsc_le x hx
    omega
  have hCpCm : 1 ≤ Cp * Cm := one_le_mul_of_one_le_of_one_le hCp1 c.hCm1
  have hCp_nn : 0 ≤ Cp := by linarith only [hCp1]
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hMp1]
  have hstepT : (dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) : ℝ) ≤
      10 ^ 20 * Cp * Cm *
        ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
         ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) +
         (2 : ℝ) ^ r * l1 ^ 3) := by
    have hstop : ¬ (lo = 0 ∨ smallHi < lo) := by omega
    have hBE := bandExtractTimeSum_le_linear M lo hi X X' P_r (16 * (natEnc X').length + 16) K hK_mul hW_arg
    have hBE_R : (bandExtractTimeSum M lo hi X X' P_r : ℝ) ≤
        10 ^ 16 * Cp * Cm *
          ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
           ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) +
           (2 : ℝ) ^ r * l1 ^ 3) := by
      have hcast : (bandExtractTimeSum M lo hi X X' P_r : ℝ) ≤
          (((oddRange lo hi).length : ℝ) + 1) *
            (10 ^ 16 * (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 +
             3 * 10 ^ 10 * ((gapStreamBits P_r : ℝ) + 1) +
             3 * 10 ^ 6 * (K : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1)) +
          (3 * 10 ^ 6 * (K : ℝ) + 6 * 10 ^ 7) * ((mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ)) := by
        have h := Nat.cast_le (α := ℝ).mpr hBE
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h ⊢
        dsimp only [mBand, runs]
        linarith only [h]
      have hodd_R : ((oddRange lo hi).length : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ r := by
        have h1 : (oddRange lo hi).length ≤ lo := (elim_oddRange_length_le lo hi).1.trans (by omega)
        have h2 : ((oddRange lo hi).length : ℝ) ≤ 3 * (2 : ℝ) ^ r := by rw [← hlo_R]; exact_mod_cast h1
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        linarith only [h2, h2p]
      have hPart1 : (((oddRange lo hi).length : ℝ) + 1) *
          (10 ^ 16 * (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 +
           3 * 10 ^ 10 * ((gapStreamBits P_r : ℝ) + 1) +
           3 * 10 ^ 6 * (K : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1)) ≤
          5 * 10 ^ 15 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) := by
        have ha1 : 10 ^ 16 * (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤
            1.5 * 10 ^ 14 * l1 ^ 3 := by
          have hsq : (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤ 289 * l1 ^ 2 := by
            have hnn : 0 ≤ (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith only [hLbit_hi, hnn, hl1_pos]
          have hl23 : 20000 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
          nlinarith only [hsq, hl23]
        have ha2 : 3 * 10 ^ 10 * ((gapStreamBits P_r : ℝ) + 1) ≤
            7 * 10 ^ 11 * Cp * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1 + l1) := by
          have h1l : (1 : ℝ) ≤ Cp * l1 := by nlinarith only [hCp1, c.hl1]
          have hnn : 0 ≤ Cp * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) := by positivity
          linarith only [hPr_bits, h1l, hnn, show 20 * Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) =
            20 * (Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1)) + 20 * (Cp * l1) by ring]
        have ha3 : 3 * 10 ^ 6 * (K : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) ≤ 10 ^ 9 * Cm * l1 ^ 3 := by
          have hhi_l : 2 * ((natEnc hi).length : ℝ) + 1 ≤ 9 * l1 := by
            have : (natEnc hi).length ≤ (natEnc X').length := natEnc_length_mono hhi_le_X'
            have hcast : ((natEnc hi).length : ℝ) ≤ ((natEnc X').length : ℝ) := by exact_mod_cast this
            linarith only [hcast, hlenX', c.hl1]
          have hm := mul_le_mul hK_le hhi_l (by positivity) (by positivity)
          have h23 : l2 * l1 ≤ l1 ^ 3 := by
            have h1 : l2 * l1 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
            have h2 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
            linarith only [h1, h2]
          have h3 := mul_le_mul_of_nonneg_left h23 hCm_nn
          have hnnC : 0 ≤ Cm * l1 ^ 3 := by positivity
          linarith only [hm, h3, hnnC,
            show 3 * 10 ^ 6 * (K : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) =
              3 * 10 ^ 6 * ((K : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1)) by ring,
            show 2 * Cm * l2 * (9 * l1) = 18 * (Cm * (l2 * l1)) by ring,
            show 10 ^ 9 * Cm * l1 ^ 3 = 10 ^ 9 * (Cm * l1 ^ 3) by ring]
        have hsum_in : 10 ^ 16 * (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 +
            3 * 10 ^ 10 * ((gapStreamBits P_r : ℝ) + 1) +
            3 * 10 ^ 6 * (K : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) ≤
            Cp * Cm * (7 * 10 ^ 11 * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) + 2 * 10 ^ 14 * l1 ^ 3) := by
          have hl13 : l1 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
          have h1 := mul_le_mul_of_nonneg_right hCpCm (pow_nonneg hl1_pos.le 3)
          have h2 := mul_le_mul_of_nonneg_left c.hCm1 (show 0 ≤ Cp * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) by positivity)
          have h3 := mul_le_mul_of_nonneg_left (le_trans hl13 (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) c.hCm1)) hCp_nn
          have h4 := mul_le_mul_of_nonneg_right hCp1 (mul_nonneg hCm_nn (pow_nonneg hl1_pos.le 3))
          have hnnA : 0 ≤ Cp * Cm * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) := by positivity
          have hnnB : 0 ≤ Cp * Cm * l1 ^ 3 := by positivity
          linarith only [ha1, ha2, ha3, h1, h2, h3, h4, hnnA, hnnB,
            show Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1) * Cm = Cp * Cm * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1) by ring,
            show Cp * (Cm * l1 ^ 3) = Cp * Cm * l1 ^ 3 by ring,
            show 7 * 10 ^ 11 * Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) =
              7 * 10 ^ 11 * (Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1)) + 7 * 10 ^ 11 * (Cp * l1) by ring,
            show Cp * Cm * (7 * 10 ^ 11 * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1) + 2 * 10 ^ 14 * l1 ^ 3) =
              7 * 10 ^ 11 * (Cp * Cm * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1)) + 2 * 10 ^ 14 * (Cp * Cm * l1 ^ 3) by ring]
        have hmul := mul_le_mul hodd_R hsum_in (by positivity) (by positivity)
        have hrew : 4 * (2 : ℝ) ^ r * (Cp * Cm * (7 * 10 ^ 11 * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) + 2 * 10 ^ 14 * l1 ^ 3)) =
            (2.8 * 10 ^ 12 / 9) * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
            8 * 10 ^ 14 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3)) := by
          rw [hlo_R]; field_simp [h2r_pos.ne', hl1_pos.ne']; ring
        have hnnA : 0 ≤ Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1)) := by positivity
        have hnnB : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by positivity
        linarith only [hmul, hrew, hnnA, hnnB,
          show 5 * 10 ^ 15 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) =
            5 * 10 ^ 15 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
            5 * 10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3)) by ring]
      have hPart2 : (3 * 10 ^ 6 * (K : ℝ) + 6 * 10 ^ 7) * ((mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ)) ≤
          5 * 10 ^ 15 * Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) := by
        have hcoef : 3 * 10 ^ 6 * (K : ℝ) + 6 * 10 ^ 7 ≤ 10 ^ 8 * Cm * l2 := by
          have h1 : (6 * 10 ^ 7 : ℝ) ≤ 6 * 10 ^ 7 * (Cm * l2) := by nlinarith only [c.hCm1, c.hl2]
          linarith only [hK_le, h1]
        have hmH : (mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) ≤
            2000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) := by
          have hm := mul_le_mul hmBand_bd hhi_len_R (by positivity) (by positivity)
          have hrew : 320 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / l1 * (4 * ((r : ℝ) + 2)) =
              (1280 / 3) * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) / l1)) +
              3840 * ((2 : ℝ) ^ r * (((r : ℝ) + 2) / l1)) := by
            rw [hlo_R]; field_simp [h2r_pos.ne', hl1_pos.ne']; ring
          have hL_l2 : (L : ℝ) / l1 ≤ (L : ℝ) * l2 / l1 := by
            have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hl2]) (div_nonneg (Nat.cast_nonneg L) hl1_pos.le)
            linarith only [this, show (L : ℝ) / l1 * l2 = (L : ℝ) * l2 / l1 by ring]
          have hr_l1 : ((r : ℝ) + 2) / l1 ≤ 3 := by
            have h2r_le : (2 : ℝ) ^ r ≤ (N : ℝ) := by
              have h1 : (lo : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hlo_le_X') hX'_R
              rw [hlo_R] at h1; linarith only [h1, h2r_pos]
            have hlog2r := Real.log_le_log h2r_pos h2r_le
            rw [Real.log_pow] at hlog2r
            have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
            change (r : ℝ) * Real.log 2 ≤ l1 at hlog2r
            rw [div_le_iff₀ hl1_pos]; nlinarith only [hlog2r, hlog2_ge, c.hl1, Nat.cast_nonneg (α := ℝ) r]
          have h1 := mul_le_mul_of_nonneg_left hL_l2 (show 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r by positivity)
          have h2 := mul_le_mul_of_nonneg_left (le_trans hr_l1 (show (3 : ℝ) ≤ l1 / 1000 by linarith only [c.hl1])) h2r_pos.le
          have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
          have hnnB : 0 ≤ (2 : ℝ) ^ r * l1 := by positivity
          linarith only [hm, hrew, h1, h2, hnnA, hnnB,
            show (2 : ℝ) ^ r * (l1 / 1000) = (1 / 1000) * ((2 : ℝ) ^ r * l1) by ring]
        have hsum2 : (mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ) ≤
            7000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) := by
          linarith only [hmH, hrunsBits_bd]
        have hprod := mul_le_mul hcoef hsum2 (by positivity) (by positivity)
        have hrew : 10 ^ 8 * Cm * l2 * (7000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1)) =
            7 * 10 ^ 11 * (Cm * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1))) +
            7 * 10 ^ 11 * (Cm * ((2 : ℝ) ^ r * (l1 * l2))) := by ring
        have hr_sq : ((r : ℝ) + 2) / (2 : ℝ) ^ r ≤ ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r := by
          refine div_le_div_of_nonneg_right ?_ h2r_pos.le
          nlinarith only [Nat.cast_nonneg (α := ℝ) r]
        have hl12 : l1 * l2 ≤ l1 ^ 3 := by
          have h1 : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
          have h2 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
          linarith only [h1, h2]
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_sq (show 0 ≤ (L : ℝ) * l2 ^ 2 / l1 by positivity)) hCm_nn
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl12 h2r_pos.le) hCm_nn
        have h3 := mul_le_mul_of_nonneg_right hCp1 (show 0 ≤ Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1)) by positivity)
        have h4 := mul_le_mul_of_nonneg_right hCp1 (show 0 ≤ Cm * ((2 : ℝ) ^ r * l1 ^ 3) by positivity)
        have hnnA : 0 ≤ Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1)) := by positivity
        have hnnB : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by positivity
        linarith only [hprod, hrew, h1, h2, h3, h4, hnnA, hnnB,
          show 5 * 10 ^ 15 * Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) =
            5 * 10 ^ 15 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1))) +
            5 * 10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3)) by ring]
      have hnn1 : 0 ≤ Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1)) := by positivity
      have hnn2 : 0 ≤ Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1)) := by positivity
      have hnn3 : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by positivity
      linarith only [hcast, hPart1, hPart2, hnn1, hnn2, hnn3,
        show 5 * 10 ^ 15 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) =
          5 * 10 ^ 15 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
          5 * 10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3)) by ring,
        show 5 * 10 ^ 15 * Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) =
          5 * 10 ^ 15 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1))) +
          5 * 10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3)) by ring,
        show 10 ^ 16 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
            ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) =
          10 ^ 16 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
          10 ^ 16 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1))) +
          10 ^ 16 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3)) by ring]
    -- Combine `dyadicStepTimeOf ≤ 2 * dyadicStepTimeBound + O(runsGapBits + L + gapStreamBits P_r)`
    have hstep_nat : dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) ≤
        2 * dyadicStepTimeBound M lo smallHi X X' P_r +
        16 * runsGapBits runs + 200 * ((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1) +
        20 * (gapStreamBits P_r + 1) + 200 := by
      unfold dyadicStepTimeOf
      have h1 := tmDyadicStep_timeOf_le M lo smallHi X X' P_r
      have hGr_len : (listBitEnc natListEnc [G_r]).length ≤ 4 * runsGapBits runs + 2 := by
        simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
        rw [natListEnc_length_eq]
        have hgm := gapStreamBits_mergeGapRuns_le runs
        dsimp only [G_r]; omega
      have hNext_len : (bandInEnc ((2 * lo, smallHi), (X, (X', scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P_r)))).length ≤
          16 * ((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1) +
          2 * (gapStreamBits P_r + 1) + 20 := by
        dsimp only [bandInEnc, nat2Enc]
        rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, natListEnc_length_eq]
        dsimp only
        have h2lo : (natEnc (2 * lo)).length ≤ (natEnc lo).length + 1 := by
          have hadd : lo + lo = 2 * lo := by ring
          rw [← hadd]
          have := natEnc_length_add_le lo lo; omega
        have hsr := gapStreamBits_scanRangeGaps_le 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P_r
        omega
      dsimp only [dyadicStepFn]
      simp only [hstop, ↓reduceIte]
      split_ifs
      · dsimp only [G_r, runs, hi] at hGr_len ⊢; omega
      · dsimp only [G_r, runs, hi] at hGr_len hNext_len ⊢; omega
    have hds_unfold : dyadicStepTimeBound M lo smallHi X X' P_r =
        1000000000000000 * ((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1) ^ 2 +
        100000 * mulTimeBound M (2 * ((natEnc lo).length + 2)) +
        1000000000 * (gapStreamBits P_r + 1) +
        3000 * bandExtractTimeSum M lo hi X X' P_r +
        12000000 * (Nat.log 2 (runs.length + 1) + 2) * (runsGapBits runs + 1) := by
      unfold dyadicStepTimeBound; simp only [hstop, ↓reduceIte]; rfl
    have hcast_step : (dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) : ℝ) ≤
        2 * 10 ^ 15 * (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 +
        2 * 10 ^ 5 * (mulTimeBound M (2 * ((natEnc lo).length + 2)) : ℝ) +
        3 * 10 ^ 9 * ((gapStreamBits P_r : ℝ) + 1) +
        6000 * (bandExtractTimeSum M lo hi X X' P_r : ℝ) +
        3 * 10 ^ 7 * (((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) + 2) * ((runsGapBits runs : ℝ) + 1) +
        200 * (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) + 200 := by
      rw [hds_unfold] at hstep_nat
      have h := Nat.cast_le (α := ℝ).mpr hstep_nat
      push_cast at h ⊢
      have hnn1 : (0 : ℝ) ≤ (gapStreamBits P_r : ℝ) + 1 := by positivity
      have hnn2 : (0 : ℝ) ≤ (runsGapBits runs : ℝ) + 1 := by positivity
      have hnn3 : (0 : ℝ) ≤ ((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [h, hnn1, hnn2, hnn3]
    have hT1 : 2 * 10 ^ 15 * (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 +
        200 * (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) + 200 ≤
        10 ^ 15 * Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by
      have hsq : (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤ 289 * l1 ^ 2 := by
        have hnn : 0 ≤ (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith only [hLbit_le, hnn, hl1_pos]
      have hl23 : 20000 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have h1 : l1 ^ 3 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) :=
        le_trans (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) h2p)
          (le_mul_of_one_le_left (mul_nonneg h2r_pos.le (pow_nonneg hl1_pos.le 3)) hCpCm)
      have hnn : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by positivity
      nlinarith only [hsq, hl23, hLbit_le, c.hl1, h1, hnn]
    have hT2 : 2 * 10 ^ 5 * (mulTimeBound M (2 * ((natEnc lo).length + 2)) : ℝ) ≤
        10 ^ 15 * Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by
      have hle : 2 * ((natEnc lo).length + 2) ≤ 16 * (natEnc X').length + 16 := by
        have := natEnc_length_mono hlo_le_X'; omega
      have h1 : mulTimeBound M (2 * ((natEnc lo).length + 2)) ≤ K * (2 * ((natEnc lo).length + 2) + 1) := hK_mul _ hle
      have hcast : (mulTimeBound M (2 * ((natEnc lo).length + 2)) : ℝ) ≤ (K : ℝ) * (2 * (((natEnc lo).length : ℝ) + 2) + 1) := by exact_mod_cast h1
      have hlen_lo : 2 * (((natEnc lo).length : ℝ) + 2) + 1 ≤ 9 * l1 := by
        have : ((natEnc lo).length : ℝ) ≤ ((natEnc X').length : ℝ) := by exact_mod_cast natEnc_length_mono hlo_le_X'
        linarith only [this, hlenX', c.hl1]
      have hm := mul_le_mul hK_le hlen_lo (by positivity) (by positivity)
      have h23 : l2 * l1 ≤ l1 ^ 3 := by
        have h1' : l2 * l1 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
        have h2' : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
        linarith only [h1', h2']
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have h3 : Cm * (l2 * l1) ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by
        calc Cm * (l2 * l1) ≤ Cm * l1 ^ 3 := mul_le_mul_of_nonneg_left h23 hCm_nn
          _ ≤ Cm * ((2 : ℝ) ^ r * l1 ^ 3) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) h2p) hCm_nn
          _ ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by
              have := mul_le_mul_of_nonneg_right hCp1 (show 0 ≤ Cm * ((2 : ℝ) ^ r * l1 ^ 3) by positivity)
              linarith only [this, show Cp * (Cm * ((2 : ℝ) ^ r * l1 ^ 3)) = Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) by ring]
      have hnn : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by positivity
      linarith only [hcast, hm, h3, hnn, show 2 * Cm * l2 * (9 * l1) = 18 * (Cm * (l2 * l1)) by ring]
    have hT3 : 3 * 10 ^ 9 * ((gapStreamBits P_r : ℝ) + 1) ≤
        10 ^ 15 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) := by
      have h1l : (1 : ℝ) ≤ Cp * l1 := by nlinarith only [hCp1, c.hl1]
      have h1 : (X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1 ≤ (1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) := by
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        have hlo_sq : (2 : ℝ) ^ r ≤ (lo : ℝ) ^ 2 := by rw [hlo_R]; nlinarith only [h2p]
        have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg X') h2r_pos hlo_sq
        have hmul := mul_le_mul_of_nonneg_right hdiv (div_nonneg hl2_pos.le hl1_pos.le)
        have hrew1 : (X' : ℝ) / (lo : ℝ) ^ 2 * (l2 / l1) = (X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 := by ring
        have hrew2 : (X' : ℝ) / (2 : ℝ) ^ r * (l2 / l1) = (1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) := by ring
        linarith only [hmul, hrew1, hrew2]
      have hl13 : l1 ≤ (2 : ℝ) ^ r * l1 ^ 3 := by
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        have h13 : l1 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
        exact le_trans h13 (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) h2p)
      have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 hl13) hCp_nn
      have h3 := le_mul_of_one_le_right (show 0 ≤ Cp * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) by positivity) c.hCm1
      have h1c : Cp * l1 ≤ Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) :=
        mul_le_mul_of_nonneg_left (by linarith only [show 0 ≤ (X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 by positivity]) hCp_nn
      have hnn : 0 ≤ Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) := by positivity
      linarith only [hPr_bits, h1l, h1c, h2, h3, hnn,
        show Cp * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) * Cm =
          Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) by ring,
        show 20 * Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) =
          20 * (Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1)) by ring]
    have hT4 : 3 * 10 ^ 7 * (((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) + 2) * ((runsGapBits runs : ℝ) + 1) ≤
        10 ^ 15 * Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) := by
      have hrb1 : (runsGapBits runs : ℝ) + 1 ≤
          5001 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) := by
        have h1l : (1 : ℝ) ≤ (2 : ℝ) ^ r * l1 := by
          have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
          nlinarith only [h2p, c.hl1]
        have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
        linarith only [hrunsBits_bd, h1l, hnnA]
      have hm := mul_le_mul hlogRuns_R hrb1 (by positivity) (by positivity)
      have hrew : 3 * ((r : ℝ) + 2) * (5001 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1)) =
          15003 * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1)) +
          15003 * ((2 : ℝ) ^ r * (((r : ℝ) + 2) * l1)) := by ring
      have hL_l2 : (L : ℝ) * l2 / l1 ≤ (L : ℝ) * l2 ^ 2 / l1 := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hl2]) (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
        linarith only [this, show (L : ℝ) * l2 / l1 * l2 = (L : ℝ) * l2 ^ 2 / l1 by ring]
      have hr_l1 : ((r : ℝ) + 2) * l1 ≤ 3 * l1 ^ 3 := by
        have h2r_le : (2 : ℝ) ^ r ≤ (N : ℝ) := by
          have h1 : (lo : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hlo_le_X') hX'_R
          rw [hlo_R] at h1; linarith only [h1, h2r_pos]
        have hlog2r := Real.log_le_log h2r_pos h2r_le
        rw [Real.log_pow] at hlog2r
        have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        change (r : ℝ) * Real.log 2 ≤ l1 at hlog2r
        have hr2 : (r : ℝ) + 2 ≤ 3 * l1 := by nlinarith only [hlog2r, hlog2_ge, c.hl1, Nat.cast_nonneg (α := ℝ) r]
        have hsq : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
        nlinarith only [hr2, hsq, hl1_pos]
      have h1 := mul_le_mul_of_nonneg_left hL_l2 (show 0 ≤ ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r by positivity)
      have h2 := mul_le_mul_of_nonneg_left hr_l1 h2r_pos.le
      have h3 := le_mul_of_one_le_left (show 0 ≤ ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3 by positivity) hCpCm
      have hnnA : 0 ≤ Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1)) := by positivity
      have hnnB : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by positivity
      have hnnA0 : 0 ≤ ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) := by positivity
      have hnnB0 : 0 ≤ (2 : ℝ) ^ r * l1 ^ 3 := by positivity
      linarith only [hm, hrew, h1, h2, h3, hnnA, hnnB, hnnA0, hnnB0,
        show 3 * 10 ^ 7 * (((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) + 2) * ((runsGapBits runs : ℝ) + 1) =
          3 * 10 ^ 7 * ((((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) + 2) * ((runsGapBits runs : ℝ) + 1)) by ring,
        show Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) =
          Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1)) +
          Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) by ring]
    have hnn1 : 0 ≤ Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1)) := by positivity
    have hnn2 : 0 ≤ Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1)) := by positivity
    have hnn3 : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3) := by positivity
    linarith only [hcast_step, hT1, hT2, hT3, hT4, hBE_R, hnn1, hnn2, hnn3,
      show 10 ^ 15 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) =
        10 ^ 15 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
        10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3)) by ring,
      show 10 ^ 15 * Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) =
        10 ^ 15 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1))) +
        10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3)) by ring,
      show 10 ^ 16 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
          ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) =
        10 ^ 16 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
        10 ^ 16 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1))) +
        10 ^ 16 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3)) by ring,
      show 10 ^ 20 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
          ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) =
        10 ^ 20 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
        10 ^ 20 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1))) +
        10 ^ 20 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 3)) by ring]
  -- Step space bound `dyadicStepSpaceBound M lo smallHi X X' P_r`
  have hstepS : (dyadicStepSpaceBound M lo smallHi X X' P_r : ℝ) ≤
      10 ^ 12 * Cp * Cm * Mp * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) := by
    have hstop : ¬ (lo = 0 ∨ smallHi < lo) := by omega
    have hES := bandExtractSpaceMax_le M lo hi X X' P_r (16 * (natEnc X').length + 16) hW_arg
    have h2lo_W : 2 * ((natEnc lo).length + 2) ≤ 16 * (natEnc X').length + 16 := by
      have := natEnc_length_mono hlo_le_X'; omega
    have hms_mono : mulSpaceBound M (2 * ((natEnc lo).length + 2)) ≤ mulSpaceBound M (16 * (natEnc X').length + 16) := by
      unfold mulSpaceBound; have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M h2lo_W); omega
    have hcast2 : (dyadicStepSpaceBound M lo smallHi X X' P_r : ℝ) ≤
        5 * 10 ^ 7 * (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) +
        1100 * (mulSpaceBound M (16 * (natEnc X').length + 16) : ℝ) +
        4 * 10 ^ 5 * ((gapStreamBits P_r : ℝ) + 1) +
        5 * 10 ^ 4 * ((mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ) + (16 * ((natEnc X').length : ℝ) + 16)) := by
      have hhi_le_s : (natEnc hi).length ≤ (natEnc smallHi).length := natEnc_length_mono hhi_le_sm
      have hcomb : dyadicStepSpaceBound M lo smallHi X X' P_r ≤
          42000000 * ((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1) +
          1010 * mulSpaceBound M (16 * (natEnc X').length + 16) +
          320000 * (gapStreamBits P_r + 1) +
          42000 * (mBand * (2 * (natEnc hi).length + 1) + runsGapBits runs + (16 * (natEnc X').length + 16)) + 2000 := by
        unfold dyadicStepSpaceBound
        simp only [hstop, ↓reduceIte]
        dsimp only [runs, mBand, hi] at hES hhi_le_s ⊢
        clear * - hES hms_mono hhi_le_s
        omega
      have h := Nat.cast_le (α := ℝ).mpr hcomb
      push_cast at h ⊢
      have hL1 : (1 : ℝ) ≤ ((natEnc lo).length : ℝ) + ((natEnc smallHi).length : ℝ) + ((natEnc X).length : ℝ) + ((natEnc X').length : ℝ) + 1 := by
        linarith only [Nat.cast_nonneg (α := ℝ) (natEnc lo).length, Nat.cast_nonneg (α := ℝ) (natEnc smallHi).length,
          Nat.cast_nonneg (α := ℝ) (natEnc X).length, Nat.cast_nonneg (α := ℝ) (natEnc X').length]
      have hnn1 : (0 : ℝ) ≤ (mulSpaceBound M (16 * (natEnc X').length + 16) : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ (gapStreamBits P_r : ℝ) + 1 := by positivity
      have hnn3 : (0 : ℝ) ≤ (mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ) + (16 * ((natEnc X').length : ℝ) + 16) := by positivity
      linarith only [h, hL1, hnn1, hnn2, hnn3]
    -- Bound each of the 4 terms by `Cp * Cm * Mp * (X'*l2/l1 + L*l2/l1 + N^(1/4)*l1^2)`
    have h2r_le_N14 : (2 : ℝ) ^ r ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (lo : ℝ) ≤ (smallHi : ℝ) := by exact_mod_cast hlo_sm
      rw [hlo_R] at h1; linarith only [h1, hsmallHi_le_4, h2r_pos]
    have hr_div_2r : ((r : ℝ) + 2) / (2 : ℝ) ^ r ≤ 4 := by
      have hnat : r + 2 ≤ 4 * 2 ^ r := by have := Nat.lt_two_pow_self (n := r); omega
      have hR : (r : ℝ) + 2 ≤ 4 * (2 : ℝ) ^ r := by exact_mod_cast hnat
      exact (div_le_iff₀ h2r_pos).mpr hR
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    have hCCM : 1 ≤ Cp * Cm * Mp := one_le_mul_of_one_le_of_one_le hCpCm c.hMp1
    have hS1 : (gapStreamBits P_r : ℝ) + 1 ≤ 21 * Cp * ((X' : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) := by
      have hlo1 : (1 : ℝ) ≤ (lo : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hlo_pos)
      have h1 : (X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1 ≤ (X' : ℝ) * l2 / l1 := by
        have := div_le_self (Nat.cast_nonneg X') hlo1
        have hm := mul_le_mul_of_nonneg_right this (div_nonneg hl2_pos.le hl1_pos.le)
        linarith only [hm, show (X' : ℝ) / (lo : ℝ) ^ 2 * (l2 / l1) = (X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 by ring,
          show (X' : ℝ) * (l2 / l1) = (X' : ℝ) * l2 / l1 by ring]
      have h2 : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 := by
        have hl12 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
        exact le_trans hl12 (le_mul_of_one_le_left (sq_nonneg l1) hN14_ge1)
      have h1c : (1 : ℝ) ≤ Cp * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) := by
        nlinarith only [hCp1, h2, c.hl1]
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCp_nn
      have hnn : 0 ≤ Cp * ((X' : ℝ) * l2 / l1) := by positivity
      linarith only [hPr_bits, h3, h1c, hnn,
        show 20 * Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) = 20 * (Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1)) by ring,
        show 21 * Cp * ((X' : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) =
          21 * (Cp * ((X' : ℝ) * l2 / l1)) + 21 * (Cp * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2)) by ring]
    have hS2 : (mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ) + (16 * ((natEnc X').length : ℝ) + 16) ≤
        30000 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) := by
      have hmH : (mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) ≤
          2000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) := by
        have hm := mul_le_mul hmBand_bd hhi_len_R (by positivity) (by positivity)
        have hrew : 320 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / l1 * (4 * ((r : ℝ) + 2)) =
            (1280 / 3) * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) / l1)) +
            3840 * ((2 : ℝ) ^ r * (((r : ℝ) + 2) / l1)) := by
          rw [hlo_R]; field_simp [h2r_pos.ne', hl1_pos.ne']; ring
        have hL_l2 : (L : ℝ) / l1 ≤ (L : ℝ) * l2 / l1 := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hl2]) (div_nonneg (Nat.cast_nonneg L) hl1_pos.le)
          linarith only [this, show (L : ℝ) / l1 * l2 = (L : ℝ) * l2 / l1 by ring]
        have hr_l1 : ((r : ℝ) + 2) / l1 ≤ 3 := by
          have h2r_le : (2 : ℝ) ^ r ≤ (N : ℝ) := by
            have h1 : (lo : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hlo_le_X') hX'_R
            rw [hlo_R] at h1; linarith only [h1, h2r_pos]
          have hlog2r := Real.log_le_log h2r_pos h2r_le
          rw [Real.log_pow] at hlog2r
          have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          change (r : ℝ) * Real.log 2 ≤ l1 at hlog2r
          rw [div_le_iff₀ hl1_pos]; nlinarith only [hlog2r, hlog2_ge, c.hl1, Nat.cast_nonneg (α := ℝ) r]
        have h1 := mul_le_mul_of_nonneg_left hL_l2 (show 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r by positivity)
        have h2 := mul_le_mul_of_nonneg_left (le_trans hr_l1 (show (3 : ℝ) ≤ l1 / 1000 by linarith only [c.hl1])) h2r_pos.le
        have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
        have hnnB : 0 ≤ (2 : ℝ) ^ r * l1 := by positivity
        linarith only [hm, hrew, h1, h2, hnnA, hnnB, show (2 : ℝ) ^ r * (l1 / 1000) = (1 / 1000) * ((2 : ℝ) ^ r * l1) by ring]
      have h1 := mul_le_mul_of_nonneg_right hr_div_2r (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
      have h2 : (2 : ℝ) ^ r * l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 := by
        have hl12 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
        exact mul_le_mul h2r_le_N14 hl12 hl1_pos.le (Real.rpow_nonneg hN_pos.le _)
      have h3 : 16 * ((natEnc X').length : ℝ) + 16 ≤ 65 * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) := by
        have hl12 : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 :=
          le_trans (by nlinarith only [c.hl1]) (le_mul_of_one_le_left (sq_nonneg l1) hN14_ge1)
        linarith only [hlenX', hl12, c.hl1]
      have hnnL : 0 ≤ (L : ℝ) * l2 / l1 := by positivity
      have hnnN : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 := by positivity
      linarith only [hmH, hrunsBits_bd, h1, h2, h3, hnnL, hnnN]
    have hS3 : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 :=
      le_trans (by nlinarith only [c.hl1]) (le_mul_of_one_le_left (sq_nonneg l1) hN14_ge1)
    have hS4 : l1 * l2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 :=
      le_trans (by nlinarith only [c.hl2_le_l1, hl1_pos]) (le_mul_of_one_le_left (sq_nonneg l1) hN14_ge1)
    set St := (X' : ℝ) * l2 / l1 + (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2
    have hX'l_nn : 0 ≤ (X' : ℝ) * l2 / l1 := div_nonneg (mul_nonneg (Nat.cast_nonneg X') hl2_pos.le) hl1_pos.le
    have hLl_nn : 0 ≤ (L : ℝ) * l2 / l1 := div_nonneg (mul_nonneg (Nat.cast_nonneg L) hl2_pos.le) hl1_pos.le
    have hNl_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 := mul_nonneg (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4)) (sq_nonneg l1)
    have hSt_nn : 0 ≤ St := add_nonneg (add_nonneg hX'l_nn hLl_nn) hNl_nn
    have hA : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 ≤ St := by dsimp only [St]; linarith only [hX'l_nn, hLl_nn]
    have hB : (X' : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 ≤ St := by dsimp only [St]; linarith only [hLl_nn]
    have hC : (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 ≤ St := by dsimp only [St]; linarith only [hX'l_nn]
    have hSt_ccm : St ≤ Cp * Cm * Mp * St := le_mul_of_one_le_left hSt_nn hCCM
    have hCmMp_nn : 0 ≤ Cm * Mp := mul_nonneg hCm_nn hMp_nn
    have hCmMp : Cm * Mp * St ≤ Cp * Cm * Mp * St := by
      have := mul_le_mul_of_nonneg_right hCp1 (mul_nonneg hCmMp_nn hSt_nn)
      linarith only [this, show Cp * (Cm * Mp * St) = Cp * Cm * Mp * St by ring]
    have hCpS : Cp * St ≤ Cp * Cm * Mp * St := by
      have := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le c.hCm1 c.hMp1) (mul_nonneg hCp_nn hSt_nn)
      linarith only [this, show Cp * St * (Cm * Mp) = Cp * Cm * Mp * St by ring]
    have hM4 : (mulSpaceBound M (16 * (natEnc X').length + 16) : ℝ) ≤ 10 ^ 5 * (Cm * Mp * St) := by
      have := mul_le_mul_of_nonneg_left (le_trans hS4 hA) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 5) hCm_nn) hMp_nn)
      linarith only [hmulSpace_bd, this, show 10 ^ 5 * Cm * Mp * St = 10 ^ 5 * (Cm * Mp * St) by ring]
    have hP4 : (gapStreamBits P_r : ℝ) + 1 ≤ 21 * (Cp * St) :=
      le_trans hS1 (by
        have := mul_le_mul_of_nonneg_left hB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 21) hCp_nn)
        linarith only [this, show 21 * Cp * St = 21 * (Cp * St) by ring])
    have hCCMSt : 0 ≤ Cp * Cm * Mp * St := mul_nonneg (mul_nonneg (mul_nonneg hCp_nn hCm_nn) hMp_nn) hSt_nn
    linarith only [hcast2, hLbit_le, hS3, hA, hC, hM4, hP4, hS2, hSt_ccm, hCmMp, hCpS, hCCMSt,
      show 10 ^ 12 * Cp * Cm * Mp * St = 10 ^ 12 * (Cp * Cm * Mp * St) by ring]
  -- Now split on `smallHi < 2 * lo` (last band) vs recursive call
  have hstop : ¬ (lo = 0 ∨ smallHi < lo) := by omega
  have hGr_bits : (gapStreamBits G_r : ℝ) ≤
      5000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) :=
    le_trans (by exact_mod_cast gapStreamBits_mergeGapRuns_le runs) hrunsBits_bd
  exact ⟨hstepT, hstepS, hGr_bits⟩

set_option maxHeartbeats 1200000 in
/-- Joint induction bounding `dyadicTimeSum`, `dyadicSpaceMax`, `runsGapBits (dyadicBandStreamsAux ...)`,
and `foldMergeCost 0 (dyadicBandStreamsAux ...)` across all dyadic bands `lo = 3 * 2^r ≤ smallHi`. -/
lemma dyadicBands_joint_bounds
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    {X L : ℕ} {P_full : List ℕ}
    (hX_lo : thm2SmallCutoffN0 (computeSieveParams N) ≤ X)
    (hL_pos : 1 ≤ L) (hX'_le : X + L ≤ (computeSieveParams N).n)
    (hL_big : 10 ^ 6 * (Nat.sqrt (X + L) + 1) ≤ L)
    (hlogL0 : log1 (N : ℝ) / 8 ≤ Real.log ((L : ℝ) / ((Nat.sqrt (X + L) + 1 : ℕ) : ℝ)))
    (hpw : (gapDecode P_full).Pairwise (· < ·))
    (hPrime : ∀ p ∈ gapDecode P_full, p.Prime)
    {Cp : ℝ} (hCp1 : 1 ≤ Cp)
    (hCp : ∀ (U : ℕ) (gs : List ℕ), 4 ≤ U → (gapDecode gs).Pairwise (· < ·) →
      (∀ p ∈ gapDecode gs, p.Prime ∧ p < U) →
      (gapStreamBits gs : ℝ) ≤ Cp * ((U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) + Real.log (U : ℝ) + 1))
    {K : ℕ} (hK_le : (K : ℝ) ≤ 2 * Cm * log2 (N : ℝ))
    (hK_mul : ∀ k ≤ 16 * (natEnc (X + L)).length + 16, mulTimeBound M k ≤ K * (k + 1)) :
    let X' := X + L
    let smallHi := min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')
    let P_0 := scanRangeGaps 0 (ceilDiv X' 9) P_full
    let fuel := Nat.log 2 (smallHi + 1) + 2
    let bands := dyadicBandStreamsAux 3 smallHi X X' P_0 fuel
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (dyadicTimeSum M 3 smallHi X X' P_0 fuel : ℝ) ≤
      10 ^ 22 * Cp * Cm * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) ∧
    (runsGapBits bands : ℝ) ≤
      10 ^ 7 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) ∧
    (foldMergeCost 0 bands : ℝ) ≤
      10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) ∧
    (dyadicSpaceMax M 3 smallHi X X' P_0 fuel : ℝ) ≤
      10 ^ 12 * Cp * Cm * Mp * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) := by
  set X' := X + L
  set smallHi := min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')
  set P_0 := scanRangeGaps 0 (ceilDiv X' 9) P_full
  set fuel0 := Nat.log 2 (smallHi + 1) + 2
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hl2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
  have hX'_R : (X' : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hX'_le) c.hn_hi
  have hX'_ge_sqrtN : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (X' : ℝ) := by
    have hsq := (ctx_n0_spec c).2.1
    have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt ((computeSieveParams N).n : ℝ) := Real.sqrt_le_sqrt c.hn_lo.le
    have h2 : Real.sqrt ((computeSieveParams N).n : ℝ) ≤ (Nat.sqrt (computeSieveParams N).n + 1 : ℕ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have := Nat.lt_succ_sqrt (computeSieveParams N).n
      exact_mod_cast (by nlinarith : (computeSieveParams N).n ≤ (Nat.sqrt (computeSieveParams N).n + 1) ^ 2)
    have h3 : ((Nat.sqrt (computeSieveParams N).n + 1 : ℕ) : ℝ) ≤ (X' : ℝ) := by exact_mod_cast (show _ ≤ X' by omega)
    rw [← Real.sqrt_eq_rpow (N : ℝ)]; linarith only [h1, h2, h3]
  have hsmallHi_le_4 : (smallHi : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : smallHi ≤ max 3 (Nat.sqrt (Nat.sqrt X')) := min_le_left _ _
    have hsq4 : (Nat.sqrt (Nat.sqrt X') : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have ha := natSqrt_cast_le_realSqrt (Nat.sqrt X')
      have hb := Real.sqrt_le_sqrt (natSqrt_cast_le_realSqrt X')
      have hc := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hX'_R)
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Real.sqrt_nonneg 2)] at hc
      have h4 : Real.sqrt (Real.sqrt 2) ≤ 2 := by
        rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
        rw [Real.sqrt_le_iff]; norm_num
      rw [Real.sqrt_eq_rpow (N : ℝ), Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le] at hc
      norm_num at hc
      have hm := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4))
      linarith only [ha, hb, hc, hm]
    have hN14 : (3 : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
      have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) := by rw [show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]; linarith only [h1000]
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; linarith only [h2]
    rcases max_choice 3 (Nat.sqrt (Nat.sqrt X')) with hm | hm
    · have : smallHi ≤ 3 := by omega
      linarith only [show (smallHi : ℝ) ≤ 3 by exact_mod_cast this, hN14]
    · have : smallHi ≤ Nat.sqrt (Nat.sqrt X') := by omega
      linarith only [show (smallHi : ℝ) ≤ (Nat.sqrt (Nat.sqrt X') : ℝ) by exact_mod_cast this, hsq4]
  have hsmallHi_sq : smallHi * smallHi ≤ Nat.sqrt X' := by
    have h1 : smallHi ≤ max 3 (Nat.sqrt (Nat.sqrt X')) := min_le_left _ _
    have h2 : Nat.sqrt (Nat.sqrt X') * Nat.sqrt (Nat.sqrt X') ≤ Nat.sqrt X' := Nat.sqrt_le _
    have h3 : 9 ≤ Nat.sqrt X' := by
      have hN1000 : (10000 : ℝ) ≤ (X' : ℝ) := by
        have h150 := c.h150
        have hN4 : (10000 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
          have : (10000 : ℝ) ≤ l1 ^ 150 := by
            calc (10000 : ℝ) ≤ (10 : ℝ) ^ 150 := by norm_num
              _ ≤ l1 ^ 150 := pow_le_pow_left₀ (by norm_num) (by linarith only [c.hl1]) 150
          linarith only [this, h150]
        have h42 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        linarith only [hN4, h42, hX'_ge_sqrtN]
      have hX'100 : 100 ≤ X' := by exact_mod_cast (by linarith only [hN1000] : (100 : ℝ) ≤ (X' : ℝ))
      rw [Nat.le_sqrt]; omega
    rcases max_choice 3 (Nat.sqrt (Nat.sqrt X')) with hm | hm
    · have : smallHi ≤ 3 := by omega
      nlinarith only [this, h3]
    · have : smallHi ≤ Nat.sqrt (Nat.sqrt X') := by omega
      exact le_trans (Nat.mul_le_mul this this) h2
  have hlenX' : ((natEnc X').length : ℝ) ≤ 4 * l1 := by
    have h1 : (natEnc X').length ≤ thm2ConvBitN (computeSieveParams N) := by
      unfold thm2ConvBitN; have := natEnc_length_mono hX'_le; omega
    exact le_trans (by exact_mod_cast h1) (ctx_bitN_hi c)
  have hlenX'_sc : ((scNatEnc X').length : ℝ) ≤ 4 * l1 := by exact hlenX'
  have hmulSpace_bd : (mulSpaceBound M (16 * (natEnc X').length + 16) : ℝ) ≤ 10 ^ 5 * Cm * Mp * l1 * l2 := by
    have h2 : mulTimeBound M (16 * (natEnc X').length + 16) ≤ K * (16 * (natEnc X').length + 17) :=
      hK_mul _ le_rfl
    have h3 : (mulTimeBound M (16 * (natEnc X').length + 16) : ℝ) ≤ (K : ℝ) * (16 * (natEnc X').length + 17) := by
      exact_mod_cast h2
    have h4 : (K : ℝ) * (16 * ((natEnc X').length : ℝ) + 17) ≤ 200 * Cm * l1 * l2 := by
      have ha : 16 * ((natEnc X').length : ℝ) + 17 ≤ 65 * l1 := by linarith only [hlenX', c.hl1]
      have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
      have hm := mul_le_mul hK_le ha (by positivity) (by positivity)
      linarith only [hm, show 2 * Cm * l2 * (65 * l1) = 130 * Cm * l1 * l2 by ring,
        show 0 ≤ Cm * l1 * l2 by have := c.hCm1; positivity]
    unfold mulSpaceBound; push_cast
    have hm := mul_le_mul (le_trans h3 h4) c.hMp_ge (Nat.cast_nonneg _) (by have := c.hCm1; positivity)
    have h1l : l1 ≤ Cm * Mp * l1 * l2 := by
      have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hCm1 c.hMp1
      have h12 : l1 ≤ l1 * l2 := le_mul_of_one_le_right hl1_pos.le (by linarith only [c.hl2])
      have h3' := le_mul_of_one_le_left (mul_nonneg hl1_pos.le hl2_pos.le) hCM
      linarith only [h12, h3', show Cm * Mp * (l1 * l2) = Cm * Mp * l1 * l2 by ring]
    linarith only [hm, hlenX', h1l, c.hl1, show 200 * Cm * l1 * l2 * Mp = 200 * Cm * Mp * l1 * l2 by ring,
      show 0 ≤ Cm * Mp * l1 * l2 by have := c.hCm1; have := c.hMp1; positivity]
  -- Core recursive bound at depth `r`, `lo = 3 * 2^r` (maintaining invariant `lo ≤ smallHi`)
  have hrec : ∀ (fuel r : ℕ) (P_r : List ℕ),
      3 * 2 ^ r ≤ smallHi →
      smallHi < (3 * 2 ^ r) * 2 ^ fuel →
      (gapDecode P_r = (gapDecode P_full).filter (fun p => decide (0 ≤ p ∧ p < ceilDiv X' ((3 * 2 ^ r) * (3 * 2 ^ r))))) →
      (dyadicTimeSum M (3 * 2 ^ r) smallHi X X' P_r fuel : ℝ) ≤
        10 ^ 20 * Cp * Cm *
          ((∑ j ∈ Finset.range fuel, (1 : ℝ) / (2 : ℝ) ^ (r + j)) * ((X' : ℝ) * l2 / l1) +
           (∑ j ∈ Finset.range fuel, ((r + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + j)) * ((L : ℝ) * l2 ^ 2 / l1) +
           (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + j)) * l1 ^ 3) ∧
      (runsGapBits (dyadicBandStreamsAux (3 * 2 ^ r) smallHi X X' P_r fuel) : ℝ) ≤
        10 ^ 5 *
          ((∑ j ∈ Finset.range fuel, ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) * ((L : ℝ) * l2 / l1) +
           (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + j)) * l1) ∧
      (foldMergeCost 0 (dyadicBandStreamsAux (3 * 2 ^ r) smallHi X X' P_r fuel) : ℝ) ≤
        10 ^ 6 *
          ((∑ j ∈ Finset.range fuel, ((j : ℝ) + 1) * ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) * ((L : ℝ) * l2 / l1) +
           ((fuel : ℝ) + 1) * (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + j)) * l1) ∧
      (dyadicSpaceMaxGen (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) (3 * 2 ^ r) smallHi X X' P_r fuel : ℝ) ≤
        10 ^ 12 * Cp * Cm * Mp * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) := by
    intro fuel
    induction fuel with
    | zero =>
      intro r _ hle hlt _
      simp only [pow_zero, mul_one] at hlt; omega
    | succ fuel ih =>
      intro r P_r hlo_sm hfuel hPr
      set lo := 3 * 2 ^ r
      set hi := min (2 * lo - 1) smallHi
      set G_r := mergeGapRuns (extractBandRuns lo hi X X' P_r)
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hlo_pos : 1 ≤ lo := by dsimp only [lo]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
      have hstop : ¬ (lo = 0 ∨ smallHi < lo) := by omega
      have hst := dyadicBand_step_bounds c hX_lo hL_pos hX'_le hL_big hlogL0 hpw hPrime hCp1 hCp hK_le hK_mul hlo_sm hPr
      have hstepT : (dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) : ℝ) ≤
          10 ^ 20 * Cp * Cm *
            ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
             ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) +
             (2 : ℝ) ^ r * l1 ^ 3) := hst.1
      have hstepS : (dyadicStepSpaceBound M lo smallHi X X' P_r : ℝ) ≤
          10 ^ 12 * Cp * Cm * Mp * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) := hst.2.1
      have hGr_bits : (gapStreamBits G_r : ℝ) ≤
          5000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) := hst.2.2
      by_cases hdone : smallHi < 2 * lo
      · -- Base (last) band: `dyadicBandStreamsAux` returns `[G_r]`
        have hb_eq : dyadicBandStreamsAux lo smallHi X X' P_r (fuel + 1) = [G_r] := by
          unfold dyadicBandStreamsAux; simp only [hstop, hdone, ↓reduceIte]; rfl
        have ht_eq : dyadicTimeSum M lo smallHi X X' P_r (fuel + 1) = dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) := by
          unfold dyadicTimeSum dyadicTimeSumGen; simp only [hstop, hdone, ↓reduceIte]
        have hs_eq : dyadicSpaceMaxGen (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) lo smallHi X X' P_r (fuel + 1) =
            dyadicStepSpaceBound M lo smallHi X X' P_r := by
          unfold dyadicSpaceMaxGen; simp only [hstop, hdone, ↓reduceIte]
        rw [hb_eq, ht_eq, hs_eq]
        have hsum_ge0 : ∀ (f : ℕ → ℝ), (∀ j, 0 ≤ f j) → f 0 ≤ ∑ j ∈ Finset.range (fuel + 1), f j := fun f hf => by
          rw [Finset.sum_range_succ']
          have hnn : 0 ≤ ∑ j ∈ Finset.range fuel, f (j + 1) := Finset.sum_nonneg fun j _ => hf (j + 1)
          linarith only [hnn]
        refine ⟨?_, ?_, ?_, hstepS⟩
        · have h1 := hsum_ge0 (fun j => (1 : ℝ) / (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          have h2 := hsum_ge0 (fun j => ((r + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          have h3 := hsum_ge0 (fun j => (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          simp only [add_zero, Nat.cast_zero] at h1 h2 h3
          have hm1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (X' : ℝ) * l2 / l1 by positivity)
          have hm2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (L : ℝ) * l2 ^ 2 / l1 by positivity)
          have hm3 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hl1_pos.le 3)
          have hCp_nn0 : 0 ≤ Cp := by linarith only [hCp1]
          have hCm_nn0 : 0 ≤ Cm := by linarith only [c.hCm1]
          exact le_trans hstepT (mul_le_mul_of_nonneg_left (by linarith only [hm1, hm2, hm3]) (by positivity))
        · simp only [runsGapBits_cons, runsGapBits_nil, add_zero, Nat.cast_add, Nat.cast_one]
          have h1 := hsum_ge0 (fun j => ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          have h2 := hsum_ge0 (fun j => (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          simp only [add_zero, Nat.cast_zero] at h1 h2
          have h1l : (1 : ℝ) ≤ (2 : ℝ) ^ r * l1 := by
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
            nlinarith only [h2p, c.hl1]
          have hm1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
          have hm2 := mul_le_mul_of_nonneg_right h2 hl1_pos.le
          have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
          have hnn : 0 ≤ (∑ j ∈ Finset.range (fuel + 1), ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) * ((L : ℝ) * l2 / l1) +
              (∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j)) * l1 := by positivity
          linarith only [hGr_bits, h1l, hnnA, hm1, hm2, hnn]
        · simp only [foldMergeCost, zero_add, add_zero, Nat.cast_add, Nat.cast_one]
          have h1 := hsum_ge0 (fun j => ((j : ℝ) + 1) * ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          have h2 := hsum_ge0 (fun j => (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          simp only [add_zero, Nat.cast_zero, zero_add, one_mul] at h1 h2
          have h1l : (1 : ℝ) ≤ (2 : ℝ) ^ r * l1 := by
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
            nlinarith only [h2p, c.hl1]
          have hfl : (1 : ℝ) ≤ ((fuel : ℝ) + 1 + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) fuel]
          have hm1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
          have hm2 : (2 : ℝ) ^ r * l1 ≤ ((fuel : ℝ) + 1 + 1) * (∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j)) * l1 := by
            have ha := mul_le_mul_of_nonneg_right h2 hl1_pos.le
            have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j) := Finset.sum_nonneg fun _ _ => by positivity
            have hb := le_mul_of_one_le_left (mul_nonneg hsum_nn hl1_pos.le) hfl
            linarith only [ha, hb, show ((fuel : ℝ) + 1 + 1) * ((∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j)) * l1) =
              ((fuel : ℝ) + 1 + 1) * (∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j)) * l1 by ring]
          have hnnA : 0 ≤ (∑ j ∈ Finset.range (fuel + 1), ((j : ℝ) + 1) * ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) * ((L : ℝ) * l2 / l1) := by positivity
          have hnnB : 0 ≤ ((fuel : ℝ) + 1 + 1) * (∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j)) * l1 := by positivity
          linarith only [hGr_bits, h1l, hm1, hm2, hnnA, hnnB]
      · -- Recursive step: `lo' = 2 * lo = 3 * 2^(r + 1) ≤ smallHi`
        push Not at hdone
        set P' := scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P_r
        have hlo'_eq : 2 * lo = 3 * 2 ^ (r + 1) := by dsimp only [lo]; rw [pow_succ]; ring
        have hfuel' : smallHi < (3 * 2 ^ (r + 1)) * 2 ^ fuel := by
          have : (3 * 2 ^ (r + 1)) * 2 ^ fuel = lo * 2 ^ (fuel + 1) := by dsimp only [lo]; rw [pow_succ, pow_succ]; ring
          omega
        have hPr' : gapDecode P' = (gapDecode P_full).filter (fun p => decide (0 ≤ p ∧ p < ceilDiv X' ((3 * 2 ^ (r + 1)) * (3 * 2 ^ (r + 1))))) := by
          dsimp only [P']; rw [gapDecode_scanRangeGaps, hPr, hlo'_eq, List.filter_filter]
          refine List.filter_congr fun p _ => ?_
          have hcd_le : ceilDiv X' ((3 * 2 ^ (r + 1)) * (3 * 2 ^ (r + 1))) ≤ ceilDiv X' (lo * lo) := by
            have h1 : lo * lo ≤ (3 * 2 ^ (r + 1)) * (3 * 2 ^ (r + 1)) := by rw [← hlo'_eq]; nlinarith
            have h2 : 0 < lo * lo := by nlinarith
            have h3 : 0 < (3 * 2 ^ (r + 1)) * (3 * 2 ^ (r + 1)) := by omega
            refine (ceilDiv_le_iff h3).mpr ?_
            have h4 : X' ≤ (lo * lo) * ceilDiv X' (lo * lo) := (ceilDiv_le_iff h2).mp le_rfl
            exact le_trans h4 (Nat.mul_le_mul_right _ h1)
          by_cases h : p < ceilDiv X' ((3 * 2 ^ (r + 1)) * (3 * 2 ^ (r + 1)))
          · simp [h, lt_of_lt_of_le h hcd_le]
          · simp [h]
        have hih := ih (r + 1) P' (by omega) hfuel' hPr'
        have hnotlt : ¬ smallHi < 2 * lo := by omega
        have hb_eq : dyadicBandStreamsAux lo smallHi X X' P_r (fuel + 1) =
            dyadicBandStreamsAux (3 * 2 ^ (r + 1)) smallHi X X' P' fuel ++ [G_r] := by
          conv_lhs => unfold dyadicBandStreamsAux; dsimp only
          simp only [hstop, hnotlt, ↓reduceIte]
          dsimp only [P', G_r, hi]; simp only [hlo'_eq]
        have ht_eq : dyadicTimeSum M lo smallHi X X' P_r (fuel + 1) =
            dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) +
            dyadicTimeSum M (3 * 2 ^ (r + 1)) smallHi X X' P' fuel := by
          unfold dyadicTimeSum
          conv_lhs => unfold dyadicTimeSumGen; dsimp only
          simp only [hstop, hnotlt, ↓reduceIte]
          dsimp only [P']; simp only [hlo'_eq]
        have hs_eq : dyadicSpaceMaxGen (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) lo smallHi X X' P_r (fuel + 1) =
            max (dyadicStepSpaceBound M lo smallHi X X' P_r)
              (dyadicSpaceMaxGen (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) (3 * 2 ^ (r + 1)) smallHi X X' P' fuel) := by
          conv_lhs => unfold dyadicSpaceMaxGen; dsimp only
          simp only [hstop, hnotlt, ↓reduceIte]
          dsimp only [P']; simp only [hlo'_eq]
        rw [hb_eq, ht_eq, hs_eq]
        -- Helper: shift `Finset.sum_range_succ'` cleanly
        have hshift1 : (1 : ℝ) / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, (1 : ℝ) / (2 : ℝ) ^ (r + 1 + j) =
            ∑ j ∈ Finset.range (fuel + 1), (1 : ℝ) / (2 : ℝ) ^ (r + j) := by
          rw [Finset.sum_range_succ', add_comm]; congr 1
          refine Finset.sum_congr rfl fun j _ => by congr 2; omega
        have hshift2 : ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j) =
            ∑ j ∈ Finset.range (fuel + 1), ((r + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + j) := by
          rw [Finset.sum_range_succ', add_comm]; congr 1
          · refine Finset.sum_congr rfl fun j _ => by
              have h1 : ((r + 1 + j : ℕ) : ℝ) = ((r + (j + 1) : ℕ) : ℝ) := by congr 1; omega
              have h2 : r + 1 + j = r + (j + 1) := by omega
              push_cast at h1 ⊢; rw [h2]; ring
          · simp
        have hshift3 : (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j) =
            ∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j) := by
          rw [Finset.sum_range_succ', add_comm]; congr 1
          refine Finset.sum_congr rfl fun j _ => by congr 1; omega
        have hshift4 : ((r : ℝ) + 2) / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j) =
            ∑ j ∈ Finset.range (fuel + 1), ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j) := by
          rw [Finset.sum_range_succ', add_comm]; congr 1
          · refine Finset.sum_congr rfl fun j _ => by
              have h2 : r + 1 + j = r + (j + 1) := by omega
              push_cast; rw [h2]; ring
          · simp
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Nat.cast_add]
          have hsum_t := add_le_add hstepT hih.1
          have hrew : 10 ^ 20 * Cp * Cm *
                ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) +
              10 ^ 20 * Cp * Cm *
                ((∑ j ∈ Finset.range fuel, (1 : ℝ) / (2 : ℝ) ^ (r + 1 + j)) * ((X' : ℝ) * l2 / l1) +
                 (∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 ^ 2 / l1) +
                 (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 3) =
              10 ^ 20 * Cp * Cm *
                (((1 : ℝ) / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, (1 : ℝ) / (2 : ℝ) ^ (r + 1 + j)) * ((X' : ℝ) * l2 / l1) +
                 (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j)) * ((L : ℝ) * l2 ^ 2 / l1) +
                 ((2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 3) := by
            have heq_j : ∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j)) =
                ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j) :=
              Finset.sum_congr rfl fun j _ => by push_cast; ring
            rw [heq_j]; ring
          rw [hshift1, hshift2, hshift3] at hrew
          have hsum_t' : (dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) : ℝ) +
              (dyadicTimeSum M (3 * 2 ^ (r + 1)) smallHi X X' P' fuel : ℝ) ≤
              10 ^ 20 * Cp * Cm *
                ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 3) +
              10 ^ 20 * Cp * Cm *
                ((∑ j ∈ Finset.range fuel, (1 : ℝ) / (2 : ℝ) ^ (r + 1 + j)) * ((X' : ℝ) * l2 / l1) +
                 (∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 ^ 2 / l1) +
                 (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 3) := by
            have hih1 := hih.1
            have heq_t : ∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ)) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j) =
                ∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j)) := rfl
            exact hsum_t
          rw [hrew] at hsum_t'
          exact hsum_t'
        · rw [runsGapBits_append, runsGapBits_cons, runsGapBits_nil, add_zero]
          push_cast
          have h1l : (1 : ℝ) ≤ (2 : ℝ) ^ r * l1 := by
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num); nlinarith only [h2p, c.hl1]
          have hGr' : (gapStreamBits G_r : ℝ) + 1 ≤ 10 ^ 5 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) := by
            have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
            have hnnB : 0 ≤ (2 : ℝ) ^ r * l1 := by positivity
            linarith only [hGr_bits, h1l, hnnA, hnnB]
          have hsum_r := add_le_add hih.2.1 hGr'
          have heq_j : ∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j)) =
              ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j) :=
            Finset.sum_congr rfl fun j _ => by push_cast; ring
          have hrew : 10 ^ 5 * ((∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 / l1) +
                (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1) +
              10 ^ 5 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) =
              10 ^ 5 * ((((r : ℝ) + 2) / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j)) * ((L : ℝ) * l2 / l1) +
                ((2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1) := by rw [heq_j]; ring
          rw [hshift4, hshift3] at hrew
          linarith only [hsum_r, hrew]
        · have hfm := foldMergeCost_append_singleton 0 (dyadicBandStreamsAux (3 * 2 ^ (r + 1)) smallHi X X' P' fuel) G_r
          rw [zero_add] at hfm
          refine le_trans (Nat.cast_le.mpr hfm) ?_
          push_cast
          have h1l : (1 : ℝ) ≤ (2 : ℝ) ^ r * l1 := by
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num); nlinarith only [h2p, c.hl1]
          have hGr1 : (gapStreamBits G_r : ℝ) + 1 ≤
              10 ^ 6 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) := by
            have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
            have hnnB : 0 ≤ (2 : ℝ) ^ r * l1 := by positivity
            linarith only [hGr_bits, h1l, hnnA, hnnB]
          have hshift5 : ((r : ℝ) + 2) / (2 : ℝ) ^ r +
              (∑ j ∈ Finset.range fuel, ((j : ℝ) + 1) * ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j)) +
              (∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j)) =
              ∑ j ∈ Finset.range (fuel + 1), ((j : ℝ) + 1) * ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j) := by
            rw [Finset.sum_range_succ', add_assoc, ← Finset.sum_add_distrib]
            have h1 : ∑ j ∈ Finset.range fuel, (((j : ℝ) + 1) * ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j) +
                ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j)) =
                ∑ j ∈ Finset.range fuel, ((((j + 1 : ℕ) : ℝ) + 1) * ((r + (j + 1 : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (r + (j + 1))) := by
              refine Finset.sum_congr rfl fun j _ => by
                have h2 : r + 1 + j = r + (j + 1) := by omega
                rw [h2]; push_cast; ring
            rw [h1]; simp; ring
          have h2_bound : (((fuel : ℝ) + 1) * (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) +
              (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) + (2 : ℝ) ^ r) ≤
              (((fuel : ℝ) + 1 + 1) * (∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j))) := by
            rw [← hshift3]
            have hnn_f : 0 ≤ (fuel : ℝ) := Nat.cast_nonneg fuel
            nlinarith only [hnn_f, h2r_pos]
          have hih_r6 : (runsGapBits (dyadicBandStreamsAux (3 * 2 ^ (r + 1)) smallHi X X' P' fuel) : ℝ) ≤
              10 ^ 6 * ((∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 / l1) +
                (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1) := by
            have hnn1 : 0 ≤ ∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j)) :=
              Finset.sum_nonneg fun j _ => div_nonneg (by positivity) (by positivity)
            have hnn2 : 0 ≤ ∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j) :=
              Finset.sum_nonneg fun j _ => by positivity
            have hnn : 0 ≤ (∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 / l1) +
                (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 :=
              add_nonneg (mul_nonneg hnn1 (div_nonneg (mul_nonneg (Nat.cast_nonneg L) hl2_pos.le) hl1_pos.le))
                (mul_nonneg hnn2 hl1_pos.le)
            linarith only [hih.2.1, hnn]
          have hsum_f := add_le_add (add_le_add hih.2.2.1 hih_r6) hGr1
          have hm2 := mul_le_mul_of_nonneg_right h2_bound hl1_pos.le
          have hrew : 10 ^ 6 * ((∑ j ∈ Finset.range fuel, ((j : ℝ) + 1) * ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j)) * ((L : ℝ) * l2 / l1) +
                ((fuel : ℝ) + 1) * (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1) +
              10 ^ 6 * ((∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j)) * ((L : ℝ) * l2 / l1) +
                (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1) +
              10 ^ 6 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1) =
              10 ^ 6 * ((((r : ℝ) + 2) / (2 : ℝ) ^ r +
                (∑ j ∈ Finset.range fuel, ((j : ℝ) + 1) * ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j)) +
                (∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 / l1) +
                (((fuel : ℝ) + 1) * (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) +
                  (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) + (2 : ℝ) ^ r) * l1) := by ring
          rw [hshift5] at hrew
          linarith only [hsum_f, hrew, hm2]
        · rw [Nat.cast_max]; exact max_le hstepS hih.2.2.2
  -- Instantiate `hrec` at `r = 0`, `fuel = fuel0`!
  have h3_sm : 3 ≤ smallHi := by
    have h9 : 9 ≤ Nat.sqrt X' := by
      have h100 : (100 : ℝ) ≤ (X' : ℝ) := by
        have h1 : (100 : ℝ) ≤ l1 ^ 150 := by
          calc (100 : ℝ) ≤ (10 : ℝ) ^ 150 := by norm_num
            _ ≤ l1 ^ 150 := pow_le_pow_left₀ (by norm_num) (by linarith only [c.hl1]) 150
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        linarith only [h1, c.h150, h2, hX'_ge_sqrtN]
      have h100n : 100 ≤ X' := by exact_mod_cast h100
      rw [Nat.le_sqrt]; omega
    dsimp only [smallHi]; omega
  have hfuel0_lt : smallHi < (3 * 2 ^ 0) * 2 ^ fuel0 := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (smallHi + 1)
    have h2 : 2 ^ (Nat.log 2 (smallHi + 1) + 1) ≤ 2 ^ fuel0 := Nat.pow_le_pow_right (by decide) (by dsimp only [fuel0]; omega)
    simp only [pow_zero, mul_one]; omega
  have hP0_eq : gapDecode P_0 = (gapDecode P_full).filter (fun p => decide (0 ≤ p ∧ p < ceilDiv X' ((3 * 2 ^ 0) * (3 * 2 ^ 0)))) := by
    dsimp only [P_0]; rw [gapDecode_scanRangeGaps]; simp
  have h0 := hrec fuel0 0 P_0 (by simpa using h3_sm) hfuel0_lt hP0_eq
  simp only [pow_zero, mul_one, zero_add, Nat.cast_zero] at h0
  -- Bound the geometric sums at `r = 0`!
  have hsum_inv : ∑ j ∈ Finset.range fuel0, (1 : ℝ) / (2 : ℝ) ^ j ≤ 2 := sum_inv_two_pow_le fuel0
  have hsum_sq : ∑ j ∈ Finset.range fuel0, ((j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ j ≤ 48 := by
    have hpt : ∀ j ∈ Finset.range fuel0, ((j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ j ≤ 4 * (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) := by
      intro j _; rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith only [Nat.cast_nonneg (α := ℝ) j]
    calc ∑ j ∈ Finset.range fuel0, ((j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ j
        ≤ ∑ j ∈ Finset.range fuel0, 4 * (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) := Finset.sum_le_sum hpt
      _ = 4 * ∑ j ∈ Finset.range fuel0, ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * 12 := by linarith only [sum_sq_div_two_pow_le fuel0]
      _ = 48 := by norm_num
  have hsum_lin : ∑ j ∈ Finset.range fuel0, ((j : ℝ) + 2) / (2 : ℝ) ^ j ≤ 48 := by
    refine le_trans (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (by positivity)) hsum_sq
    nlinarith only [Nat.cast_nonneg (α := ℝ) j]
  have hsum_prod : ∑ j ∈ Finset.range fuel0, ((j : ℝ) + 1) * ((j : ℝ) + 2) / (2 : ℝ) ^ j ≤ 48 := by
    refine le_trans (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (by positivity)) hsum_sq
    nlinarith only [Nat.cast_nonneg (α := ℝ) j]
  have h2_fuel0 : ∑ j ∈ Finset.range fuel0, (2 : ℝ) ^ j ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    have hpow : (2 : ℕ) ^ fuel0 ≤ 4 * (smallHi + 1) := by
      dsimp only [fuel0]; rw [pow_add]
      have h1 := Nat.pow_log_le_self 2 (by omega : smallHi + 1 ≠ 0)
      have h22 : (2 : ℕ) ^ 2 = 4 := rfl
      rw [h22]; omega
    have hpowR : (2 : ℝ) ^ fuel0 ≤ 4 * ((smallHi : ℝ) + 1) := by exact_mod_cast hpow
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    linarith only [hpowR, hsmallHi_le_4, hN14_ge1]
  have hfuel0_le : (fuel0 : ℝ) + 1 ≤ 5 * l1 := by
    have h1 : Nat.log 2 (smallHi + 1) ≤ (natEnc X').length := by
      have hle : smallHi + 1 ≤ X' := by
        have hsm : smallHi ≤ Nat.sqrt X' := min_le_right _ _
        have hsq : Nat.sqrt X' * Nat.sqrt X' ≤ X' := Nat.sqrt_le X'
        have hX4 : 4 ≤ X' := by have := (ctx_n0_spec c).1; omega
        by_cases h2 : 2 ≤ Nat.sqrt X'
        · nlinarith
        · omega
      have hlt : smallHi + 1 < 2 ^ (natEnc X').length := lt_of_le_of_lt hle (TapeSubroutines.lt_two_pow_natEnc_length X')
      by_contra hgt; push Not at hgt
      have h2 := Nat.pow_log_le_self 2 (by omega : smallHi + 1 ≠ 0)
      have h3 : 2 ^ (natEnc X').length ≤ 2 ^ Nat.log 2 (smallHi + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h4 := le_trans h3 h2
      omega
    have hcast : (fuel0 : ℝ) + 1 ≤ ((natEnc X').length : ℝ) + 3 := by dsimp only [fuel0]; exact_mod_cast (by omega : _ ≤ _)
    linarith only [hcast, hlenX', c.hl1]
  have hCp_nn : 0 ≤ Cp := by linarith only [hCp1]
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
  have hCpCm_nn : 0 ≤ Cp * Cm := mul_nonneg hCp_nn hCm_nn
  have hsp_final : (dyadicSpaceMax M 3 smallHi X X' P_0 fuel0 : ℝ) ≤
      10 ^ 12 * Cp * Cm * Mp * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) := by
    have hmono : dyadicSpaceMax M 3 smallHi X X' P_0 fuel0 ≤
        dyadicSpaceMaxGen (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) 3 smallHi X X' P_0 fuel0 :=
      dyadicSpaceMaxGen_mono (fun y => tmDyadicStep_spaceOf_le M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) fuel0 3 smallHi X X' P_0
    exact le_trans (by exact_mod_cast hmono) h0.2.2.2
  refine ⟨?_, ?_, ?_, hsp_final⟩
  · have h1 := mul_le_mul_of_nonneg_right hsum_inv (show 0 ≤ (X' : ℝ) * l2 / l1 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hsum_sq (show 0 ≤ (L : ℝ) * l2 ^ 2 / l1 by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2_fuel0 (pow_nonneg hl1_pos.le 3)
    have hl34 : l1 ^ 3 ≤ l1 ^ 4 := by nlinarith only [c.hl1, pow_nonneg hl1_pos.le 3]
    have h3' := mul_le_mul_of_nonneg_left hl34 (show 0 ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 4) by positivity)
    have hsum_le : (∑ j ∈ Finset.range fuel0, (1 : ℝ) / (2 : ℝ) ^ j) * ((X' : ℝ) * l2 / l1) +
        (∑ j ∈ Finset.range fuel0, ((j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ j) * ((L : ℝ) * l2 ^ 2 / l1) +
        (∑ j ∈ Finset.range fuel0, (2 : ℝ) ^ j) * l1 ^ 3 ≤
        48 * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) := by
      have hnn1 : 0 ≤ (X' : ℝ) * l2 / l1 := by positivity
      have hnn2 : 0 ≤ (L : ℝ) * l2 ^ 2 / l1 := by positivity
      have hnn3 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 := by positivity
      linarith only [h1, h2, h3, h3', hnn1, hnn2, hnn3,
        show 16 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 = 16 * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) by ring]
    have hm := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 10 ^ 20 * Cp * Cm by positivity)
    linarith only [h0.1, hm,
      show 10 ^ 20 * Cp * Cm * (48 * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4)) =
        48 * 10 ^ 20 * (Cp * Cm * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4)) by ring,
      show 10 ^ 22 * Cp * Cm * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) =
        10 ^ 22 * (Cp * Cm * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4)) by ring,
      show 0 ≤ Cp * Cm * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) by positivity]
  · have h1 := mul_le_mul_of_nonneg_right hsum_lin (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
    have h2 := mul_le_mul_of_nonneg_right h2_fuel0 hl1_pos.le
    have hl12 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
    have h2' := mul_le_mul_of_nonneg_left hl12 (show 0 ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 4) by positivity)
    have hnn1 : 0 ≤ (L : ℝ) * l2 / l1 := by positivity
    have hnn2 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 := by positivity
    linarith only [h0.2.1, h1, h2, h2', hnn1, hnn2,
      show 16 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 = 16 * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) by ring]
  · have h1 := mul_le_mul_of_nonneg_right hsum_prod (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
    have h2 := mul_le_mul hfuel0_le h2_fuel0 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 hl1_pos.le
    have hl23 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
    have h3' := mul_le_mul_of_nonneg_left hl23 (show 0 ≤ 80 * (N : ℝ) ^ ((1 : ℝ) / 4) by positivity)
    have hnn1 : 0 ≤ (L : ℝ) * l2 / l1 := by positivity
    have hnn2 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by positivity
    linarith only [h0.2.2.1, h1, h3, h3', hnn1, hnn2,
      show 5 * l1 * (16 * (N : ℝ) ^ ((1 : ℝ) / 4)) * l1 = 80 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 by ring,
      show 80 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 = 80 * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) by ring]

end ElimAsympIrreducible

end PrimeFinTM2.TM2.Main
