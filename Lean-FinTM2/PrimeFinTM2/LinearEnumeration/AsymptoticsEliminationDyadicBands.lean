import PrimeFinTM2.LinearEnumeration.AsymptoticsConvolutionPerRecursionNode
import PrimeFinTM2.GapEnumeration.AsymptoticsEliminationOverAllIntervals

/-!
# Theorem 1: Node Geometry and Dyadic-Band Bounds of the Amortized Elimination

Establishes the Theorem 1 interval-geometry facts for `tmEliminateOddSquaresFrom M` on any
recursive node `(X, L) = recNodeInterval p s t` with multiplier cutoff `A = thm1AM p.K t.prod`,
and proves the dyadic-band step and joint bounds (`thm1_dyadicBand_step_bounds`,
`thm1_dyadicBands_joint_bounds`) with working space `O(N * l2^2 / (K₀ * l1) + N^(1/4) * l1^3)`
by exploiting `gapDecode P_base ⊆ [0, 2 * L₀)`.
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section Thm1ElimAIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

/-! ## Section 1: Pure Helpers & Node Geometry Facts -/

/-- Sum of `a^2 * p ∈ [X, X')` for `a ∈ oddRange lo hi` and `p ∈ gapDecode P` is bounded via
`short_interval_primes_le`. -/
lemma thm1_extractBandRuns_counts_and_bits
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
    have h1 := (elim_oddRange_length_le lo hi).1; omega
  have hruns_len : runs.length ≤ lo := by
    dsimp only [runs, extractBandRuns]; rw [List.length_map]; exact hodd_len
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

lemma thm1_foldMergeCost_append_singleton (acc : ℕ) (xs : List (List ℕ)) (y : List ℕ) :
    foldMergeCost acc (xs ++ [y]) ≤
      foldMergeCost acc xs + (acc + runsGapBits xs + gapStreamBits y + 1) := by
  induction xs generalizing acc with
  | nil => simp [foldMergeCost, runsGapBits]
  | cons r rest ih =>
    simp only [List.cons_append, foldMergeCost, runsGapBits_cons]
    have h := ih (acc + gapStreamBits r); omega

lemma thm1_sum_sq_div_two_pow_le (k : ℕ) :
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

lemma thm1_sum_inv_two_pow_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ j ≤ 2 := by
  have hrew : ∑ j ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ j = ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ j) :=
    Finset.sum_congr rfl fun j _ => by rw [div_pow, one_pow]
  rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hrew2 : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) := by ring
  linarith only [hrew2, hnn]

lemma thm1_runsGapBits_append (xs ys : List (List ℕ)) :
    runsGapBits (xs ++ ys) = runsGapBits xs + runsGapBits ys := by
  unfold runsGapBits; rw [List.map_append, List.sum_append]

/-- Uniform geometric/numeric facts for any recursive node `(X, L)` with `RecInv p s d X L M_val`
and multiplier cutoff `A = thm1AM p.K M_val`. -/
lemma thm1_elim_interval_facts
    {M : MulSpec} {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val) :
    let p := computeSieveParams N
    let X' := X + L
    let A := thm1AM p.K M_val
    let aStart := oddStart A
    let smallHi := min (max aStart (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')
    let l1 := log1 (N : ℝ)
    1 ≤ L ∧ X' ≤ thm1NPrime p ∧ (X' : ℝ) ≤ 2 * (N : ℝ) ∧
    (L : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) ∧
    (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (L : ℝ) ∧
    (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (X' : ℝ) ∧
    10 ^ 6 * (Nat.sqrt X' + 1) ≤ L ∧
    l1 / 8 ≤ Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) ∧
    3 ≤ aStart ∧ (aStart : ℝ) ≤ 2 * l1 ∧
    aStart ≤ Nat.sqrt (Nat.sqrt X') ∧
    max aStart (Nat.sqrt (Nat.sqrt X')) = Nat.sqrt (Nat.sqrt X') ∧
    aStart ≤ smallHi ∧ (smallHi : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) ∧
    smallHi * smallHi ≤ Nat.sqrt X' ∧
    ((natEnc X').length : ℝ) ≤ 4 * l1 := by
  set p := computeSieveParams N
  set X' := X + L
  set A := thm1AM p.K M_val
  set aStart := oddStart A
  set smallHi := min (max aStart (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hc2.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hc2.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hc2.hl2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hc2.hN; exact_mod_cast (show 1 ≤ N by omega)
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := c.hK4; positivity
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have h1 : (7 : ℝ) * l2 ^ 6 ≥ 1 := by
      have : (1 : ℝ) ≤ l2 ^ 6 := one_le_pow₀ (by linarith only [c.hc2.hl2])
      linarith
    exact le_trans c.hK_hi (div_le_self hl1_pos.le h1)
  have hL_pos : 1 ≤ L := by
    have hL0p : 0 < p.L0 := by
      have : (0 : ℝ) < (p.L0 : ℝ) := lt_of_lt_of_le (div_pos hN_pos hK_pos) c.hL0_lo
      exact_mod_cast this
    have h1 := hinv.hL_ge_L0_div_K
    by_contra h0; push Not at h0
    have hL0' : L = 0 := by omega
    rw [hL0', zero_mul] at h1; omega
  have hX'_le : X' ≤ thm1NPrime p := hinv.hXL_le_n'
  have hX'_R : (X' : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hX'_le) c.hn'_hi
  have hL_4NK : (L : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := by
    have h1 : L ≤ 2 * p.L0 :=
      le_trans (Nat.le_mul_of_pos_right L (Nat.mul_pos hinv.hM_pos hinv.hM_pos))
        (hinv.hL_le_two_L0 (by dsimp only [p]; have := c.hK4; omega))
    have h2 : (L : ℝ) ≤ 2 * (p.L0 : ℝ) := by exact_mod_cast h1
    linarith only [h2, c.hL0_hi, show 2 * (2 * (N : ℝ) / (p.K : ℝ)) = 4 * (N : ℝ) / (p.K : ℝ) by ring]
  have hL_ge_N34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (L : ℝ) := by
    have h1 : p.L0 ≤ L * p.K := hinv.hL_ge_L0_div_K
    have h2 : (p.L0 : ℝ) ≤ (L : ℝ) * (p.K : ℝ) := by exact_mod_cast h1
    have h3 : (N : ℝ) / (p.K : ℝ) ^ 2 ≤ (L : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hK_pos)]
      have h4 := (div_le_iff₀ hK_pos).mp c.hL0_lo
      have h5 := mul_le_mul_of_nonneg_right h2 hK_pos.le
      nlinarith only [h4, h5]
    have hK2 : (p.K : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have hsq : (p.K : ℝ) ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hK_pos.le hK_le_l1 2
      have h2150 : l1 ^ 2 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
      linarith only [hsq, h2150, c.h150]
    have hdiv : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) / (p.K : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hN_pos.le (sq_pos_of_pos hK_pos) hK2
    have hrpow : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos]; norm_num
    linarith only [h3, hdiv, hrpow]
  have hX'_ge_N12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (X' : ℝ) := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h2 : (L : ℝ) ≤ (X' : ℝ) := by exact_mod_cast Nat.le_add_left L X
    linarith only [h1, hL_ge_N34, h2]
  have hsqX'_le : ((Nat.sqrt X' + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := natSqrt_cast_le_realSqrt X'
    have h2 := Real.sqrt_le_sqrt hX'_R
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h2
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hm := mul_le_mul_of_nonneg_right hsq2 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
    have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
    push_cast; linarith only [h1, h2, hm, hN12]
  have hratio : (N : ℝ) ^ ((3 : ℝ) / 16) ≤ (L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hsqX'_le (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 16))
    have hadd : (N : ℝ) ^ ((3 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((11 : ℝ) / 16) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have h3N : 3 * (N : ℝ) ^ ((11 : ℝ) / 16) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have h3_16 : (3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
        have h16 : (3 : ℝ) ^ 4 ≤ l1 ^ 150 := by
          calc (3 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 150 := by norm_num
            _ ≤ l1 ^ 150 := pow_le_pow_left₀ (by norm_num) (by linarith only [c.hc2.hl1]) 150
        have h4 := Real.rpow_le_rpow (by positivity) (le_trans h16 c.h150) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_mul hN_pos.le] at h4; norm_num at h4
        have h3eq : ((3 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith only [h4, h3eq]
      have hm := mul_le_mul_of_nonneg_right h3_16 (Real.rpow_nonneg hN_pos.le ((11 : ℝ) / 16))
      have hadd2 : (N : ℝ) ^ ((1 : ℝ) / 16) * (N : ℝ) ^ ((11 : ℝ) / 16) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      linarith only [hm, hadd2]
    linarith only [h1, hadd, h3N, hL_ge_N34,
      show (N : ℝ) ^ ((3 : ℝ) / 16) * (3 * (N : ℝ) ^ ((1 : ℝ) / 2)) =
        3 * ((N : ℝ) ^ ((3 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 2)) by ring]
  have hN316_ge : (10 ^ 6 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 16) := by
    have h1 : (10 ^ 8 : ℝ) ≤ l1 ^ 150 := by
      calc (10 ^ 8 : ℝ) ≤ (10 : ℝ) ^ 150 := by norm_num
        _ ≤ l1 ^ 150 := pow_le_pow_left₀ (by norm_num) (by linarith only [c.hc2.hl1]) 150
    have h2 := Real.rpow_le_rpow (by positivity) (le_trans h1 c.h150) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul hN_pos.le] at h2; norm_num at h2
    have h10 : ((10 ^ 8 : ℝ)) ^ ((3 : ℝ) / 4) = 10 ^ 6 := by
      have : (10 ^ 8 : ℝ) = ((10 : ℝ) ^ (8 : ℕ)) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h2, h10]
  have hL_big : 10 ^ 6 * (Nat.sqrt X' + 1) ≤ L := by
    have hR : (10 ^ 6 : ℝ) * ((Nat.sqrt X' + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      have h1 := (le_div_iff₀ (by positivity)).mp (le_trans hN316_ge hratio)
      exact h1
    exact_mod_cast hR
  have hlogL0 : l1 / 8 ≤ Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hratio
    rw [Real.log_rpow hN_pos] at h1
    change (3 : ℝ) / 16 * l1 ≤ _ at h1; linarith only [h1, hl1_pos]
  have haStart3 : 3 ≤ aStart := by
    have hA3 : 3 ≤ A := thm1AM_ge_three p.K M_val
    dsimp only [aStart]; unfold oddStart; split_ifs <;> omega
  have haStart_le_2l1 : (aStart : ℝ) ≤ 2 * l1 := by
    have hA_le : A ≤ p.K + 4 := by
      dsimp only [A]; unfold thm1AM; split_ifs with hM0
      · omega
      · have hcs : thm1CeilSqrt p.K ≤ p.K + 1 := le_trans (thm1CeilSqrt_le p.K) (by have := Nat.sqrt_le_self p.K; omega)
        have hM1 : 1 ≤ M_val := Nat.pos_of_ne_zero hM0
        have hdiv : (thm1CeilSqrt p.K + M_val - 1) / M_val ≤ thm1CeilSqrt p.K := by
          have h1 : (thm1CeilSqrt p.K + M_val - 1) / M_val ≤ (thm1CeilSqrt p.K + M_val - 1) / 1 :=
            Nat.div_le_div_left hM1 (by decide)
          have h2 : M_val * thm1CeilSqrt p.K + M_val - 1 < M_val * (thm1CeilSqrt p.K + 1) := by
            have hr : M_val * (thm1CeilSqrt p.K + 1) = M_val * thm1CeilSqrt p.K + M_val := by ring
            omega
          have h3 : thm1CeilSqrt p.K + M_val - 1 < M_val * (thm1CeilSqrt p.K + 1) := by
            have : thm1CeilSqrt p.K ≤ M_val * thm1CeilSqrt p.K := Nat.le_mul_of_pos_left _ hM1
            omega
          have := Nat.div_lt_of_lt_mul h3; omega
        omega
    have ha_le : aStart ≤ A + 1 := by dsimp only [aStart]; unfold oddStart; split_ifs <;> omega
    have hcast : (aStart : ℝ) ≤ (p.K : ℝ) + 5 := by exact_mod_cast (show aStart ≤ p.K + 5 by omega)
    linarith only [hcast, hK_le_l1, c.hc2.hl1]
  have haStart_le_sq4 : aStart ≤ Nat.sqrt (Nat.sqrt X') := by
    have hN316_ge_sq : (2 * l1 + 1) ^ 4 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 : (2 * l1 + 1) ^ 4 ≤ l1 ^ 150 := by
        have h21 : 2 * l1 + 1 ≤ 3 * l1 := by linarith only [c.hc2.hl1]
        have h4 : (2 * l1 + 1) ^ 4 ≤ (3 * l1) ^ 4 := pow_le_pow_left₀ (by positivity) h21 4
        have h34 : (3 : ℝ) ^ 4 ≤ l1 ^ 146 := by
          calc (3 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 146 := by norm_num
            _ ≤ l1 ^ 146 := pow_le_pow_left₀ (by norm_num) (by linarith only [c.hc2.hl1]) 146
        have hm := mul_le_mul_of_nonneg_right h34 (pow_nonneg hl1_pos.le 4)
        linarith only [h4, hm, show (3 * l1) ^ 4 = (3 : ℝ) ^ 4 * l1 ^ 4 by ring,
          show l1 ^ 146 * l1 ^ 4 = l1 ^ 150 by ring]
      have h43 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      linarith only [h1, c.h150, h43]
    have hpow4 : (aStart : ℝ) ^ 4 ≤ (X' : ℝ) := by
      have h1 : (aStart : ℝ) ^ 4 ≤ (2 * l1 + 1) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg aStart) (by linarith only [haStart_le_2l1]) 4
      have h2 : (L : ℝ) ≤ (X' : ℝ) := by exact_mod_cast Nat.le_add_left L X
      linarith only [h1, hN316_ge_sq, hL_ge_N34, h2]
    have hnat4 : (aStart * aStart) * (aStart * aStart) ≤ X' := by
      have : ((aStart * aStart * (aStart * aStart) : ℕ) : ℝ) ≤ (X' : ℝ) := by
        have heq : ((aStart * aStart * (aStart * aStart) : ℕ) : ℝ) = (aStart : ℝ) ^ 4 := by push_cast; ring
        rw [heq]; exact hpow4
      exact_mod_cast this
    have hsq1 : aStart * aStart ≤ Nat.sqrt X' := Nat.le_sqrt.mpr hnat4
    exact Nat.le_sqrt.mpr hsq1
  have hmax_eq : max aStart (Nat.sqrt (Nat.sqrt X')) = Nat.sqrt (Nat.sqrt X') := max_eq_right haStart_le_sq4
  have haStart_le_sm : aStart ≤ smallHi := by
    dsimp only [smallHi]; rw [hmax_eq]
    exact le_min haStart_le_sq4 (le_trans haStart_le_sq4 (Nat.sqrt_le_self _))
  have hsm_le_N14 : (smallHi : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : smallHi ≤ Nat.sqrt (Nat.sqrt X') := by dsimp only [smallHi]; rw [hmax_eq]; exact min_le_left _ _
    have ha := natSqrt_cast_le_realSqrt (Nat.sqrt X')
    have hb := Real.sqrt_le_sqrt (natSqrt_cast_le_realSqrt X')
    have hc := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hX'_R)
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Real.sqrt_nonneg 2)] at hc
    have h4 : Real.sqrt (Real.sqrt 2) ≤ 2 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; rw [Real.sqrt_le_iff]; norm_num
    rw [Real.sqrt_eq_rpow (N : ℝ), Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le] at hc
    norm_num at hc
    have hm := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4))
    have hcast : (smallHi : ℝ) ≤ (Nat.sqrt (Nat.sqrt X') : ℝ) := by exact_mod_cast h1
    linarith only [hcast, ha, hb, hc, hm]
  have hsm_sq : smallHi * smallHi ≤ Nat.sqrt X' := by
    have h1 : smallHi ≤ Nat.sqrt (Nat.sqrt X') := by dsimp only [smallHi]; rw [hmax_eq]; exact min_le_left _ _
    exact le_trans (Nat.mul_le_mul h1 h1) (Nat.sqrt_le _)
  have hlenX' : ((natEnc X').length : ℝ) ≤ 4 * l1 := by
    have h1 : (natEnc X').length ≤ thm1ConvBitN p := le_trans (natEnc_length_mono hX'_le) (Nat.le_succ _)
    exact le_trans (by exact_mod_cast h1) c.hbitN_hi
  exact ⟨hL_pos, hX'_le, hX'_R, hL_4NK, hL_ge_N34, hX'_ge_N12, hL_big, hlogL0,
    haStart3, haStart_le_2l1, haStart_le_sq4, hmax_eq, haStart_le_sm, hsm_le_N14, hsm_sq, hlenX'⟩

/-- Base-prime gap-stream bit-length bound for any sub-stream `P` of primes `< 2 * p.L0`. -/
lemma thm1_basePrimeStream_bits_le
    {M : MulSpec} {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm1ConvCtx M N Cm Mp κ')
    {Cp : ℝ} (hCp1 : 1 ≤ Cp)
    (hCp : ∀ (U : ℕ) (gs : List ℕ), 4 ≤ U → (gapDecode gs).Pairwise (· < ·) →
      (∀ p ∈ gapDecode gs, p.Prime ∧ p < U) →
      (gapStreamBits gs : ℝ) ≤ Cp * ((U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) + Real.log (U : ℝ) + 1))
    {P : List ℕ} (hpw : (gapDecode P).Pairwise (· < ·))
    (hmem : ∀ q ∈ gapDecode P, q.Prime ∧ q < 2 * (computeSieveParams N).L0) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (gapStreamBits P : ℝ) ≤ 100 * Cp * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1) := by
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hc2.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hc2.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hc2.hl2]
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := c.hK4; positivity
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have h1 : (7 : ℝ) * l2 ^ 6 ≥ 1 := by
      have : (1 : ℝ) ≤ l2 ^ 6 := one_le_pow₀ (by linarith only [c.hc2.hl2]); linarith
    exact le_trans c.hK_hi (div_le_self hl1_pos.le h1)
  have h2L0_ge4 : 4 ≤ 2 * p.L0 := ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.1
  have h2L0_le_N : 2 * p.L0 ≤ N := ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.1
  have hgb := hCp (2 * p.L0) P h2L0_ge4 hpw hmem
  have h2L0_hi : ((2 * p.L0 : ℕ) : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := by
    push_cast; linarith only [c.hL0_hi, show 2 * (2 * (N : ℝ) / (p.K : ℝ)) = 4 * (N : ℝ) / (p.K : ℝ) by ring]
  have h2L0_lo : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ ((2 * p.L0 : ℕ) : ℝ) := by
    have hK_N14 : (p.K : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : l1 ≤ l1 ^ 150 := by
        have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 150); simpa using this
      linarith only [hK_le_l1, h1, c.h150]
    have h1 : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) / (p.K : ℝ) :=
      div_le_div_of_nonneg_left hN_pos.le hK_pos hK_N14
    have hrpow : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos]; norm_num
    push_cast; linarith only [h1, hrpow, c.hL0_lo, show (0 : ℝ) ≤ (p.L0 : ℝ) by positivity]
  have hlog_lo : l1 / 2 ≤ Real.log ((2 * p.L0 : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) h2L0_lo
    rw [Real.log_rpow hN_pos] at h1; change (3 : ℝ) / 4 * l1 ≤ _ at h1; linarith only [h1, hl1_pos]
  have hlog_hi : Real.log ((2 * p.L0 : ℕ) : ℝ) ≤ l1 := by
    have hpos : (0 : ℝ) < ((2 * p.L0 : ℕ) : ℝ) := by positivity
    exact Real.log_le_log hpos (by exact_mod_cast h2L0_le_N)
  have hll_hi : Real.log (Real.log ((2 * p.L0 : ℕ) : ℝ) + 2) ≤ 2 * l2 := by
    have h1 : Real.log ((2 * p.L0 : ℕ) : ℝ) + 2 ≤ l1 ^ 2 := by nlinarith only [hlog_hi, c.hc2.hl1]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Nat.cast_ofNat] at h2; change _ ≤ 2 * l2 at h2; exact h2
  have hdiv : ((2 * p.L0 : ℕ) : ℝ) * Real.log (Real.log ((2 * p.L0 : ℕ) : ℝ) + 2) / Real.log ((2 * p.L0 : ℕ) : ℝ) ≤
      16 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
    have hnum := mul_le_mul h2L0_hi hll_hi (Real.log_nonneg (by linarith only [hlog_lo, c.hc2.hl1])) (by positivity)
    have hd := div_le_div₀ (by positivity) hnum (by linarith only [hl1_pos]) hlog_lo
    have hrew : 4 * (N : ℝ) / (p.K : ℝ) * (2 * l2) / (l1 / 2) = 16 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
      field_simp [hK_pos.ne', hl1_pos.ne']; ring
    linarith only [hd, hrew]
  have htot : ((2 * p.L0 : ℕ) : ℝ) * Real.log (Real.log ((2 * p.L0 : ℕ) : ℝ) + 2) / Real.log ((2 * p.L0 : ℕ) : ℝ) +
      Real.log ((2 * p.L0 : ℕ) : ℝ) + 1 ≤ 100 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1) := by
    have hnn : 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by positivity
    linarith only [hdiv, hlog_hi, c.hc2.hl1, hnn]
  have hm := mul_le_mul_of_nonneg_left htot (by linarith only [hCp1] : 0 ≤ Cp)
  linarith only [hgb, hm,
    show Cp * (100 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1)) =
      100 * Cp * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1) by ring]

/-! ## Section 2: Dyadic-Band Step & Joint Bounds for Arbitrary `aStart` -/

set_option maxHeartbeats 2400000 in
/-- Single-band step bounds on `dyadicStepTimeOf`, `dyadicStepSpaceBound`, and merged band bit-length
at depth `r` (`lo = aStart * 2^r ≤ smallHi`), where `P_full` consists of primes `< 2 * p.L0`. -/
private lemma thm1_dyadicBand_step_bounds
    {M : MulSpec} {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val)
    {P_full P_r : List ℕ} {r : ℕ}
    (hpw : (gapDecode P_full).Pairwise (· < ·))
    (hPrime : ∀ q ∈ gapDecode P_full, q.Prime ∧ q < 2 * (computeSieveParams N).L0)
    {Cp : ℝ} (hCp1 : 1 ≤ Cp)
    (hCp : ∀ (U : ℕ) (gs : List ℕ), 4 ≤ U → (gapDecode gs).Pairwise (· < ·) →
      (∀ p ∈ gapDecode gs, p.Prime ∧ p < U) →
      (gapStreamBits gs : ℝ) ≤ Cp * ((U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) + Real.log (U : ℝ) + 1))
    {K : ℕ} (hK_le : (K : ℝ) ≤ 2 * Cm * log2 (N : ℝ))
    (hK_mul : ∀ k ≤ 16 * (natEnc (X + L)).length + 16, mulTimeBound M k ≤ K * (k + 1))
    (hlo_sm : oddStart (thm1AM (computeSieveParams N).K M_val) * 2 ^ r ≤
      min (max (oddStart (thm1AM (computeSieveParams N).K M_val)) (Nat.sqrt (Nat.sqrt (X + L)))) (Nat.sqrt (X + L)))
    (hPr : gapDecode P_r = (gapDecode P_full).filter
      (fun q => decide (0 ≤ q ∧ q < ceilDiv (X + L)
        ((oddStart (thm1AM (computeSieveParams N).K M_val) * 2 ^ r) *
         (oddStart (thm1AM (computeSieveParams N).K M_val) * 2 ^ r))))) :
    let p := computeSieveParams N
    let X' := X + L
    let aStart := oddStart (thm1AM p.K M_val)
    let smallHi := min (max aStart (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')
    let lo := aStart * 2 ^ r
    let hi := min (2 * lo - 1) smallHi
    let G_r := mergeGapRuns (extractBandRuns lo hi X X' P_r)
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) : ℝ) ≤
      10 ^ 20 * Cp * Cm *
        ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
         ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) +
         (2 : ℝ) ^ r * l1 ^ 4) ∧
    (dyadicStepSpaceBound M lo smallHi X X' P_r : ℝ) ≤
      10 ^ 13 * Cp * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) ∧
    (gapStreamBits G_r : ℝ) ≤
      5000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 2) := by
  set p := computeSieveParams N
  set X' := X + L
  set aStart := oddStart (thm1AM p.K M_val)
  set smallHi := min (max aStart (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')
  set lo := aStart * 2 ^ r
  set hi := min (2 * lo - 1) smallHi
  set runs := extractBandRuns lo hi X X' P_r
  set G_r := mergeGapRuns runs
  set mBand := (runs.map List.length).sum
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hf := thm1_elim_interval_facts c hinv
  dsimp only at hf
  rcases hf with ⟨hL_pos, hX'_le, hX'_R, hL_4NK, hL_ge_N34, hX'_ge_sqrtN, hL_big, hlogL0,
    haStart3, haStart_le_2l1, haStart_le_sq4, hmax_eq, haStart_le_sm, hsmallHi_le_4, hsmallHi_sq, hlenX'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hc2.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hc2.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hc2.hl2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hc2.hN; exact_mod_cast (show 1 ≤ N by omega)
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := c.hK4; positivity
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h2p1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have haStart_R3 : (3 : ℝ) ≤ (aStart : ℝ) := by exact_mod_cast haStart3
  have haStart_pos_R : (0 : ℝ) < (aStart : ℝ) := by linarith
  have hlo_R : (lo : ℝ) = (aStart : ℝ) * (2 : ℝ) ^ r := by dsimp only [lo]; push_cast; ring
  have hlo_ge_3 : 3 * (2 : ℝ) ^ r ≤ (lo : ℝ) := by rw [hlo_R]; nlinarith only [haStart_R3, h2r_pos]
  have hlo_le_2l1 : (lo : ℝ) ≤ 2 * l1 * (2 : ℝ) ^ r := by rw [hlo_R]; nlinarith only [haStart_le_2l1, h2r_pos]
  have hlo_pos : 1 ≤ lo := by dsimp only [lo]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; nlinarith
  have hlo_pos_R : (0 : ℝ) < (lo : ℝ) := by positivity
  have hhi_le_sm : hi ≤ smallHi := min_le_right _ _
  have hhi_le_2lo : hi ≤ 2 * lo - 1 := min_le_left _ _
  have hhi_sq : hi * hi ≤ Nat.sqrt X' := le_trans (Nat.mul_le_mul hhi_le_sm hhi_le_sm) hsmallHi_sq
  have hlo_le_X' : lo ≤ X' := le_trans hlo_sm (le_trans (min_le_right _ _) (Nat.sqrt_le_self X'))
  have hsm_le_X' : smallHi ≤ X' := le_trans (min_le_right _ _) (Nat.sqrt_le_self X')
  have hhi_le_X' : hi ≤ X' := le_trans hhi_le_sm hsm_le_X'
  have hlenX'_sc : ((scNatEnc X').length : ℝ) ≤ 4 * l1 := hlenX'
  have hCpCm : 1 ≤ Cp * Cm := one_le_mul_of_one_le_of_one_le hCp1 c.hc2.hCm1
  have hCp_nn : 0 ≤ Cp := by linarith only [hCp1]
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hc2.hMp1]
  have hCCM : 1 ≤ Cp * Cm * Mp := one_le_mul_of_one_le_of_one_le hCpCm c.hc2.hMp1
  have hLbit_le : (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 17 * l1 := by
    have h1 : (natEnc lo).length ≤ (natEnc X').length := natEnc_length_mono hlo_le_X'
    have h2 : (natEnc smallHi).length ≤ (natEnc X').length := natEnc_length_mono hsm_le_X'
    have h3 : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
    have hcast : (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤
        4 * ((natEnc X').length : ℝ) + 1 := by exact_mod_cast (by omega : _ ≤ _)
    linarith only [hcast, hlenX', c.hc2.hl1]
  have hLbit_hi : (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 17 * l1 := by
    have h1 : (natEnc hi).length ≤ (natEnc smallHi).length := natEnc_length_mono hhi_le_sm
    have h2 : (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤
        (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : _ ≤ _)
    linarith only [h2, hLbit_le]
  have hmulSpace_bd : (mulSpaceBound M (16 * (natEnc X').length + 16) : ℝ) ≤ 10 ^ 5 * Cm * Mp * l1 * l2 := by
    have h2 := hK_mul (16 * (natEnc X').length + 16) le_rfl
    have h3 : (mulTimeBound M (16 * (natEnc X').length + 16) : ℝ) ≤ (K : ℝ) * (16 * ((natEnc X').length : ℝ) + 17) := by
      exact_mod_cast h2
    have h4 : (K : ℝ) * (16 * ((natEnc X').length : ℝ) + 17) ≤ 200 * Cm * l1 * l2 := by
      have ha : 16 * ((natEnc X').length : ℝ) + 17 ≤ 65 * l1 := by linarith only [hlenX', c.hc2.hl1]
      have hm := mul_le_mul hK_le ha (by positivity) (by positivity)
      linarith only [hm, show 2 * Cm * l2 * (65 * l1) = 130 * Cm * l1 * l2 by ring,
        show 0 ≤ Cm * l1 * l2 by positivity]
    unfold mulSpaceBound; push_cast
    have hm := mul_le_mul (le_trans h3 h4) c.hc2.hMp_ge (Nat.cast_nonneg _) (by positivity)
    have h1l : l1 ≤ Cm * Mp * l1 * l2 := by
      have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hc2.hCm1 c.hc2.hMp1
      have h12 : l1 ≤ l1 * l2 := le_mul_of_one_le_right hl1_pos.le (by linarith only [c.hc2.hl2])
      have h3' := le_mul_of_one_le_left (mul_nonneg hl1_pos.le hl2_pos.le) hCM
      linarith only [h12, h3', show Cm * Mp * (l1 * l2) = Cm * Mp * l1 * l2 by ring]
    linarith only [hm, hlenX', h1l, c.hc2.hl1, show 200 * Cm * l1 * l2 * Mp = 200 * Cm * Mp * l1 * l2 by ring,
      show 0 ≤ Cm * Mp * l1 * l2 by positivity]
  -- Two bit-length bounds on `P_r`: (1) time bound `≤ 20 Cp ((X'/lo^2) l2/l1 + l1)`, (2) space bound `≤ 100 Cp (N l2/(K l1) + l1)`!
  have hPr_pw : (gapDecode P_r).Pairwise (· < ·) := by rw [hPr]; exact hpw.filter _
  have hPr_prime2L0 : ∀ q ∈ gapDecode P_r, q.Prime ∧ q < 2 * p.L0 := fun q hq => by
    rw [hPr] at hq; exact hPrime q (List.mem_filter.mp hq).1
  have hPr_bits_space : (gapStreamBits P_r : ℝ) ≤ 100 * Cp * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1) :=
    thm1_basePrimeStream_bits_le c hCp1 hCp hPr_pw hPr_prime2L0
  have hPr_bits : (gapStreamBits P_r : ℝ) ≤ 20 * Cp * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1 + l1) := by
    set U := max 4 (ceilDiv X' (lo * lo))
    have hPr_mem : ∀ q ∈ gapDecode P_r, q.Prime ∧ q < U := by
      intro q hq; rw [hPr] at hq
      have h1 := List.mem_filter.mp hq
      exact ⟨(hPrime q h1.1).1, lt_of_lt_of_le (of_decide_eq_true h1.2).2 (le_max_right _ _)⟩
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
        linarith only [hdiv, hlog4_le2, c.hc2.hl1]
      have hnn : 0 ≤ Cp * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) := by positivity
      have hnn2 : 0 ≤ Cp * l1 := by positivity
      have hm := mul_le_mul_of_nonneg_left h4 hCp_nn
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
          have hcast : ((X' / (lo * lo) : ℕ) : ℝ) * ((lo * lo : ℕ) : ℝ) ≤ (X' : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self X' (lo * lo)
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
          have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hc2.hN
          nlinarith only [h1000]
        have h1 := Real.log_le_log (by positivity) (le_trans hU_le_2N hN2)
        rw [Real.log_pow] at h1; push_cast at h1; dsimp only [l1, log1]; linarith only [h1]
      have hllU_le : Real.log (Real.log (U : ℝ) + 2) ≤ 2 * l2 := by
        have h1 : Real.log (U : ℝ) + 2 ≤ l1 ^ 2 := by nlinarith only [hlogU_le, c.hc2.hl1]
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
          have h' := Real.sqrt_le_sqrt hX'_ge_sqrtN
          rw [Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le,
            show ((1 : ℝ) / 2) * (1 / 2) = 1 / 4 by norm_num] at h'
          exact h'
        linarith only [h1, h3, h4, Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4)]
      have hlogU_ge5 : l1 / 5 ≤ Real.log (U : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hU_ge
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hN_pos] at h1
        have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hl1_eq : Real.log (N : ℝ) = l1 := rfl
        rw [hl1_eq] at h1; linarith only [h1, hlog2_le, c.hc2.hl1]
      have htot : (U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) + Real.log (U : ℝ) + 1 ≤
          20 * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1 + l1) := by
        have hnum := mul_le_mul hU_le hllU_le (Real.log_nonneg (by linarith only [hlogU_ge5, c.hc2.hl1])) (by positivity)
        have hdiv5 := div_le_div₀ (by positivity) hnum (by linarith only [hl1_pos]) hlogU_ge5
        have hrew5 : (2 * (X' : ℝ) / (lo : ℝ) ^ 2 * (2 * l2)) / (l1 / 5) =
            20 * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1) := by field_simp [hl1_pos.ne', hlo_pos_R.ne']; ring
        linarith only [hdiv5, hrew5, hlogU_le, c.hc2.hl1]
      have h1 := mul_le_mul_of_nonneg_left htot hCp_nn
      linarith only [hgb, h1, show Cp * (20 * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1)) =
        20 * Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) by ring]
  -- Band run counts and bit-lengths
  have hEB := thm1_extractBandRuns_counts_and_bits hlo_pos hhi_le_2lo (by omega : X < X') hhi_sq
    (by dsimp only [X']; rw [Nat.add_sub_cancel_left]; exact hL_big) hPr_pw (fun q hq => (hPr_prime2L0 q hq).1)
  have hΔeq : X' - X = L := by dsimp only [X']; omega
  rw [hΔeq] at hEB
  have hL_pos_R : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlogL0_pos : 0 < Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) := by linarith only [hlogL0, hl1_pos]
  have hlogL0_le : Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) ≤ 2 * l1 := by
    have h1 : (L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) :=
      le_trans (div_le_self (Nat.cast_nonneg L) (by exact_mod_cast (show 1 ≤ Nat.sqrt X' + 1 by omega)))
        (le_trans (by exact_mod_cast (Nat.le_add_left L X)) hX'_R)
    have hN2 : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hc2.hN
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
  have hr_le_2l1 : (r : ℝ) ≤ 2 * l1 := by
    have h2r_le : (2 : ℝ) ^ r ≤ (N : ℝ) := by
      have h1 : (lo : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hlo_le_X') hX'_R
      linarith only [h1, hlo_ge_3, h2r_pos]
    have hlog2r := Real.log_le_log h2r_pos h2r_le
    rw [Real.log_pow] at hlog2r
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    change (r : ℝ) * Real.log 2 ≤ l1 at hlog2r
    nlinarith only [hlog2r, hlog2_ge, Nat.cast_nonneg (α := ℝ) r]
  have hlog_band : Real.log ((lo : ℝ) ^ 2 * Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1) / Real.log 2 + 2 ≤
      12 * (((r : ℝ) + 2) * l2) := by
    have harg : (lo : ℝ) ^ 2 * Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1 ≤
        (2 : ℝ) ^ (2 * r + 4) * l1 ^ 3 := by
      have h1 : (lo : ℝ) ^ 2 ≤ 4 * l1 ^ 2 * (2 : ℝ) ^ (2 * r) := by
        have hsq := pow_le_pow_left₀ hlo_pos_R.le hlo_le_2l1 2
        have hr : (2 * l1 * (2 : ℝ) ^ r) ^ 2 = 4 * l1 ^ 2 * (2 : ℝ) ^ (2 * r) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm r 2]; norm_num
        linarith only [hsq, hr]
      have h2 : (2 : ℝ) ^ (2 * r + 4) = 16 * (2 : ℝ) ^ (2 * r) := by rw [pow_add]; norm_num; ring
      have hm := mul_le_mul h1 hlogL0_le hlogL0_pos.le (by positivity)
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * r) := one_le_pow₀ (by norm_num)
      have hl3 : (1 : ℝ) ≤ l1 ^ 3 := one_le_pow₀ (by linarith only [c.hc2.hl1])
      have h8 : 4 * l1 ^ 2 * (2 : ℝ) ^ (2 * r) * (2 * l1) = 8 * (2 : ℝ) ^ (2 * r) * l1 ^ 3 := by ring
      nlinarith only [hm, h2, h2p, hl3, h8]
    have harg_pos : 0 < (lo : ℝ) ^ 2 * Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1 := by
      have := mul_pos (sq_pos_of_pos hlo_pos_R) hlogL0_pos; linarith
    have hlog1 := Real.log_le_log harg_pos harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog1
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hdiv : (((2 * r + 4 : ℕ) : ℝ) * Real.log 2 + 3 * Real.log l1) / Real.log 2 ≤
        2 * (r : ℝ) + 4 + 6 * l2 := by
      rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
      have h6l : 3 * Real.log l1 / Real.log 2 ≤ 6 * l2 := by
        change 3 * l2 / Real.log 2 ≤ 6 * l2; rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_ge, hl2_pos]
      push_cast; linarith only [h6l]
    have hle := div_le_div_of_nonneg_right hlog1 hlog2_pos.le
    rw [Nat.cast_ofNat] at hle
    have hcomb : 2 * (r : ℝ) + 4 + 6 * l2 + 2 ≤ 12 * (((r : ℝ) + 2) * l2) := by
      nlinarith only [c.hc2.hl2, Nat.cast_nonneg (α := ℝ) r]
    linarith only [hle, hdiv, hcomb]
  have hrunsBits_bd : (runsGapBits runs : ℝ) ≤
      5000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 2) := by
    have h1 : (lo : ℝ) * (((scNatEnc X').length : ℝ) + 4) ≤ 10 * ((2 : ℝ) ^ r * l1 ^ 2) := by
      have ha : ((scNatEnc X').length : ℝ) + 4 ≤ 5 * l1 := by linarith only [hlenX'_sc, c.hc2.hl1]
      have hm := mul_le_mul hlo_le_2l1 ha (by positivity) (by positivity)
      linarith only [hm, show 2 * l1 * (2 : ℝ) ^ r * (5 * l1) = 10 * ((2 : ℝ) ^ r * l1 ^ 2) by ring]
    have hlo_term : (320 * ((lo : ℝ) / l1) + 1) * (12 * (((r : ℝ) + 2) * l2)) ≤ 4000 * ((2 : ℝ) ^ r * l1 ^ 2) := by
      have hrl2 : ((r : ℝ) + 2) * l2 ≤ 3 * l1 * l2 := by nlinarith only [hr_le_2l1, c.hc2.hl1, hl2_pos]
      have hlo_div : (lo : ℝ) / l1 ≤ 2 * (2 : ℝ) ^ r := by
        rw [div_le_iff₀ hl1_pos]; linarith only [hlo_le_2l1, show 2 * (2 : ℝ) ^ r * l1 = 2 * l1 * (2 : ℝ) ^ r by ring]
      have h1' : 320 * ((lo : ℝ) / l1) * (12 * (((r : ℝ) + 2) * l2)) ≤ 23040 * ((2 : ℝ) ^ r * (l1 * l2)) := by
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hlo_div (by norm_num : (0 : ℝ) ≤ 320))
          (mul_le_mul_of_nonneg_left hrl2 (by norm_num : (0 : ℝ) ≤ 12)) (by positivity) (by positivity)
        linarith only [hm, show 320 * (2 * (2 : ℝ) ^ r) * (12 * (3 * l1 * l2)) = 23040 * ((2 : ℝ) ^ r * (l1 * l2)) by ring]
      have hl2_10 : l2 ≤ l1 / 10 := by
        have h100 : Real.log 100 ≤ 5 := by
          have : (100 : ℝ) ≤ Real.exp 5 := by
            have h5 : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
            rw [← Real.exp_nat_mul] at h5; norm_num at h5; linarith only [h5]
          calc Real.log 100 ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) this
            _ = 5 := Real.log_exp 5
        have hdiv : l2 = Real.log (l1 / 100) + Real.log 100 := by
          have heq : l1 = (l1 / 100) * 100 := by ring
          change Real.log l1 = _; conv_lhs => rw [heq]
          rw [Real.log_mul (by linarith only [c.hc2.hl1]) (by norm_num)]
        have hle := Real.log_le_sub_one_of_pos (show 0 < l1 / 100 by linarith only [c.hc2.hl1])
        linarith only [hdiv, hle, h100, c.hc2.hl1]
      have h23k : 23040 * ((2 : ℝ) ^ r * (l1 * l2)) ≤ 3000 * ((2 : ℝ) ^ r * l1 ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hl2_10 (show 0 ≤ 23040 * (2 : ℝ) ^ r * l1 by positivity)
        linarith only [hm, show 23040 * (2 : ℝ) ^ r * l1 * l2 = 23040 * ((2 : ℝ) ^ r * (l1 * l2)) by ring,
          show 23040 * (2 : ℝ) ^ r * l1 * (l1 / 10) = 2304 * ((2 : ℝ) ^ r * l1 ^ 2) by ring,
          show 0 ≤ (2 : ℝ) ^ r * l1 ^ 2 by positivity]
      have h2' : 12 * (((r : ℝ) + 2) * l2) ≤ 1000 * ((2 : ℝ) ^ r * l1 ^ 2) := by
        have ha : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]
        have hb : l1 ^ 2 ≤ (2 : ℝ) ^ r * l1 ^ 2 := le_mul_of_one_le_left (sq_nonneg l1) h2p1
        have hnn : 0 ≤ (2 : ℝ) ^ r * l1 ^ 2 := by positivity
        linarith only [hrl2, ha, hb, hnn, show 3 * l1 * l2 = 3 * (l1 * l2) by ring]
      linarith only [h1', h23k, h2',
        show (320 * ((lo : ℝ) / l1) + 1) * (12 * (((r : ℝ) + 2) * l2)) =
          320 * ((lo : ℝ) / l1) * (12 * (((r : ℝ) + 2) * l2)) + 12 * (((r : ℝ) + 2) * l2) by ring]
    have hL_term : 320 * ((L : ℝ) / ((3 * (2 : ℝ) ^ r) * l1)) * (12 * (((r : ℝ) + 2) * l2)) ≤
        2000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1)) := by
      have hrew : 320 * ((L : ℝ) / ((3 * (2 : ℝ) ^ r) * l1)) * (12 * (((r : ℝ) + 2) * l2)) =
          1280 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1)) := by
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
      have hlo_divL : (L : ℝ) / ((lo : ℝ) * l1) ≤ (L : ℝ) / ((3 * (2 : ℝ) ^ r) * l1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity)
          (mul_le_mul_of_nonneg_right hlo_ge_3 hl1_pos.le)
      have hrew : 320 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / l1 =
          320 * ((L : ℝ) / ((lo : ℝ) * l1)) + 320 * ((lo : ℝ) / l1) := by
        field_simp [hl1_pos.ne', hlo_pos_R.ne']
      linarith only [ha, hrew, hlo_divL]
    have hlog_b_nn : 0 ≤ Real.log ((lo : ℝ) ^ 2 * Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1) / Real.log 2 + 2 := by
      have hgt1 : (1 : ℝ) < (lo : ℝ) ^ 2 * Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 1 := by
        have := mul_pos (sq_pos_of_pos hlo_pos_R) hlogL0_pos; linarith
      have hlp := Real.log_pos hgt1
      have h2p : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hprod := mul_le_mul hbd1 hlog_band hlog_b_nn (by positivity)
    have hnn1 : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ r * l1 ^ 2 := by positivity
    linarith only [hEB.2.2, h1, hprod, hL_term, hlo_term, hnn1, hnn2,
      show (320 * ((L : ℝ) / (3 * (2 : ℝ) ^ r * l1)) + (320 * ((lo : ℝ) / l1) + 1)) * (12 * (((r : ℝ) + 2) * l2)) =
        320 * ((L : ℝ) / (3 * (2 : ℝ) ^ r * l1)) * (12 * (((r : ℝ) + 2) * l2)) +
        (320 * ((lo : ℝ) / l1) + 1) * (12 * (((r : ℝ) + 2) * l2)) by ring]
  -- Bit-length of `hi` and `log 2 (runs.length + 1)`: bounded by `6 * (r + 2) * l2`!
  have hhi_len_R : (2 * ((natEnc hi).length : ℝ) + 1) ≤ 8 * ((r : ℝ) + 2) * l2 := by
    have h1 := scNatEnc_length_real_le_log2 hi
    have hhi_R : (hi : ℝ) + 1 ≤ 4 * l1 * (2 : ℝ) ^ r := by
      have : hi + 1 ≤ 2 * lo := by omega
      have hcast : (hi : ℝ) + 1 ≤ 2 * (lo : ℝ) := by exact_mod_cast this
      linarith only [hcast, hlo_le_2l1]
    have hlog := Real.log_le_log (by positivity) hhi_R
    rw [Real.log_mul (by positivity) h2r_pos.ne', Real.log_mul (by norm_num) hl1_pos.ne', Real.log_pow] at hlog
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hlog4 : Real.log 4 ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h4' := pow_le_pow_left₀ (by norm_num) h2 2
        rw [← Real.exp_nat_mul] at h4'; norm_num at h4'; linarith only [h4']
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
        _ = 2 := Real.log_exp 2
    have hdiv : Real.log ((hi : ℝ) + 1) / Real.log 2 ≤ 4 + 2 * l2 + (r : ℝ) := by
      have hdiv1 := div_le_div_of_nonneg_right hlog hlog2_pos.le
      have hrew : (Real.log 4 + Real.log l1 + (r : ℝ) * Real.log 2) / Real.log 2 =
          (Real.log 4 + l2) / Real.log 2 + (r : ℝ) := by
        change (Real.log 4 + l2 + (r : ℝ) * Real.log 2) / Real.log 2 = _; field_simp [hlog2_pos.ne']
      have h2x : (Real.log 4 + l2) / Real.log 2 ≤ 2 * (2 + l2) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog4, hlog2_ge, hl2_pos]
      linarith only [hdiv1, hrew, h2x]
    have hlen_hi : ((natEnc hi).length : ℝ) ≤ 5 + 2 * l2 + (r : ℝ) := by
      have heq : ((natEnc hi).length : ℝ) = ((scNatEnc hi).length : ℝ) := rfl
      rw [heq]; linarith only [h1, hdiv]
    nlinarith only [hlen_hi, c.hc2.hl2, Nat.cast_nonneg (α := ℝ) r]
  have hlogRuns_R : ((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) + 2 ≤ 6 * ((r : ℝ) + 2) * l2 := by
    have hrun_le : (runs.length : ℝ) + 1 ≤ 4 * l1 * (2 : ℝ) ^ r := by
      have h1 : (runs.length : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hEB.1
      have h1l : (1 : ℝ) ≤ 2 * l1 * (2 : ℝ) ^ r := by nlinarith only [c.hc2.hl1, h2p1]
      linarith only [h1, hlo_le_2l1, h1l]
    have h2p : (2 : ℝ) ^ Nat.log 2 (runs.length + 1) ≤ (runs.length : ℝ) + 1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero runs.length)
    have hlog := Real.log_le_log (by positivity) (le_trans h2p hrun_le)
    rw [Real.log_pow, Real.log_mul (by positivity) h2r_pos.ne', Real.log_mul (by norm_num) hl1_pos.ne', Real.log_pow] at hlog
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hlog4 : Real.log 4 ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h4' := pow_le_pow_left₀ (by norm_num) h2 2
        rw [← Real.exp_nat_mul] at h4'; norm_num at h4'; linarith only [h4']
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
        _ = 2 := Real.log_exp 2
    have hlog_le : ((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) ≤ 4 + 2 * l2 + (r : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hlog hlog2_pos.le
      rw [mul_div_cancel_right₀ _ hlog2_pos.ne'] at hdiv
      have hrew : (Real.log 4 + Real.log l1 + (r : ℝ) * Real.log 2) / Real.log 2 =
          (Real.log 4 + l2) / Real.log 2 + (r : ℝ) := by
        change (Real.log 4 + l2 + (r : ℝ) * Real.log 2) / Real.log 2 = _; field_simp [hlog2_pos.ne']
      have h2x : (Real.log 4 + l2) / Real.log 2 ≤ 2 * (2 + l2) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog4, hlog2_ge, hl2_pos]
      linarith only [hdiv, hrew, h2x]
    nlinarith only [hlog_le, c.hc2.hl2, Nat.cast_nonneg (α := ℝ) r]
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
  -- Shared bound on `mBand * (2 * (natEnc hi).length + 1)`
  have hmH_bd : (mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) ≤
      6000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 2) := by
    have hm := mul_le_mul hmBand_bd hhi_len_R (by positivity) (by positivity)
    have hL_part : 320 * ((L : ℝ) / (lo : ℝ)) / l1 * (8 * ((r : ℝ) + 2) * l2) ≤
        1000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1)) := by
      have hdivL : (L : ℝ) / (lo : ℝ) ≤ (L : ℝ) / (3 * (2 : ℝ) ^ r) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity) hlo_ge_3
      have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdivL (by norm_num : (0 : ℝ) ≤ 320)) hl1_pos.le)
        (show 0 ≤ 8 * ((r : ℝ) + 2) * l2 by positivity)
      have hrew : 320 * ((L : ℝ) / (3 * (2 : ℝ) ^ r)) / l1 * (8 * ((r : ℝ) + 2) * l2) =
          (2560 / 3) * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1)) := by
        field_simp [h2r_pos.ne', hl1_pos.ne']; ring
      have hl2_sq : (L : ℝ) * l2 / l1 ≤ (L : ℝ) * l2 ^ 2 / l1 := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
        linarith only [this, show (L : ℝ) * l2 / l1 * l2 = (L : ℝ) * l2 ^ 2 / l1 by ring]
      have h2 := mul_le_mul_of_nonneg_left hl2_sq (show 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r by positivity)
      have hnn : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) := by positivity
      linarith only [h1, hrew, h2, hnn]
    have hlo_part : 320 * (lo : ℝ) / l1 * (8 * ((r : ℝ) + 2) * l2) ≤ 6000 * ((2 : ℝ) ^ r * l1 ^ 2) := by
      have hlo_div : (lo : ℝ) / l1 ≤ 2 * (2 : ℝ) ^ r := by
        rw [div_le_iff₀ hl1_pos]; linarith only [hlo_le_2l1, show 2 * (2 : ℝ) ^ r * l1 = 2 * l1 * (2 : ℝ) ^ r by ring]
      have hr2 : ((r : ℝ) + 2) * l2 ≤ 3 * l1 * l2 := by nlinarith only [hr_le_2l1, c.hc2.hl1, hl2_pos]
      have hl2_10 : l2 ≤ l1 / 10 := by
        have h100 : Real.log 100 ≤ 5 := by
          have : (100 : ℝ) ≤ Real.exp 5 := by
            have h5 : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
            rw [← Real.exp_nat_mul] at h5; norm_num at h5; linarith only [h5]
          calc Real.log 100 ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) this
            _ = 5 := Real.log_exp 5
        have hdiv : l2 = Real.log (l1 / 100) + Real.log 100 := by
          have heq : l1 = (l1 / 100) * 100 := by ring
          change Real.log l1 = _; conv_lhs => rw [heq]
          rw [Real.log_mul (by linarith only [c.hc2.hl1]) (by norm_num)]
        have hle := Real.log_le_sub_one_of_pos (show 0 < l1 / 100 by linarith only [c.hc2.hl1])
        linarith only [hdiv, hle, h100, c.hc2.hl1]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hlo_div (by norm_num : (0 : ℝ) ≤ 320))
        (mul_le_mul_of_nonneg_left hr2 (by norm_num : (0 : ℝ) ≤ 8)) (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hl2_10 (show 0 ≤ 15360 * (2 : ℝ) ^ r * l1 by positivity)
      have hnn : 0 ≤ (2 : ℝ) ^ r * l1 ^ 2 := by positivity
      linarith only [h1, h2, hnn,
        show 320 * (lo : ℝ) / l1 * (8 * ((r : ℝ) + 2) * l2) = 320 * ((lo : ℝ) / l1) * (8 * (((r : ℝ) + 2) * l2)) by ring,
        show 320 * (2 * (2 : ℝ) ^ r) * (8 * (3 * l1 * l2)) = 15360 * (2 : ℝ) ^ r * l1 * l2 by ring,
        show 15360 * (2 : ℝ) ^ r * l1 * (l1 / 10) = 1536 * ((2 : ℝ) ^ r * l1 ^ 2) by ring]
    have hsplit : 320 * ((L : ℝ) / (lo : ℝ) + (lo : ℝ)) / l1 * (8 * ((r : ℝ) + 2) * l2) =
        320 * ((L : ℝ) / (lo : ℝ)) / l1 * (8 * ((r : ℝ) + 2) * l2) +
        320 * (lo : ℝ) / l1 * (8 * ((r : ℝ) + 2) * l2) := by ring
    have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) := by positivity
    linarith only [hm, hsplit, hL_part, hlo_part, hnnA]
  -- 1. Step time bound `dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r)))`
  have hstepT : (dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) : ℝ) ≤
      10 ^ 20 * Cp * Cm *
        ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
         ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) +
         (2 : ℝ) ^ r * l1 ^ 4) := by
    have hstop : ¬ (lo = 0 ∨ smallHi < lo) := by omega
    have hBE := bandExtractTimeSum_le_linear M lo hi X X' P_r (16 * (natEnc X').length + 16) K hK_mul hW_arg
    have hBE_R : (bandExtractTimeSum M lo hi X X' P_r : ℝ) ≤
        10 ^ 16 * Cp * Cm *
          ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
           ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) +
           (2 : ℝ) ^ r * l1 ^ 4) := by
      have hcast : (bandExtractTimeSum M lo hi X X' P_r : ℝ) ≤
          (((oddRange lo hi).length : ℝ) + 1) *
            (10 ^ 16 * (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 +
             3 * 10 ^ 10 * ((gapStreamBits P_r : ℝ) + 1) +
             3 * 10 ^ 6 * (K : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1)) +
          (3 * 10 ^ 6 * (K : ℝ) + 6 * 10 ^ 7) * ((mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ)) := by
        have h := Nat.cast_le (α := ℝ).mpr hBE
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h ⊢
        dsimp only [mBand, runs]; linarith only [h]
      have hodd_R : ((oddRange lo hi).length : ℝ) + 1 ≤ 2 * (lo : ℝ) := by
        have h1 : (oddRange lo hi).length ≤ lo := (elim_oddRange_length_le lo hi).1.trans (by omega)
        have h2 : ((oddRange lo hi).length : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h1
        have h1lo : (1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo_pos
        linarith only [h2, h1lo]
      have hPart1 : (((oddRange lo hi).length : ℝ) + 1) *
          (10 ^ 16 * (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 +
           3 * 10 ^ 10 * ((gapStreamBits P_r : ℝ) + 1) +
           3 * 10 ^ 6 * (K : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1)) ≤
          5 * 10 ^ 15 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 4) := by
        have ha1 : 10 ^ 16 * (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤
            1.5 * 10 ^ 14 * l1 ^ 3 := by
          have hsq : (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤ 289 * l1 ^ 2 := by
            have hnn : 0 ≤ (((natEnc lo).length + (natEnc hi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith only [hLbit_hi, hnn, hl1_pos]
          have hl23 : 20000 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
          nlinarith only [hsq, hl23]
        have ha2 : 3 * 10 ^ 10 * ((gapStreamBits P_r : ℝ) + 1) ≤
            7 * 10 ^ 11 * Cp * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1 + l1) := by
          have h1l : (1 : ℝ) ≤ Cp * l1 := by nlinarith only [hCp1, c.hc2.hl1]
          have hnn : 0 ≤ Cp * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) := by positivity
          linarith only [hPr_bits, h1l, hnn, show 20 * Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) =
            20 * (Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1)) + 20 * (Cp * l1) by ring]
        have ha3 : 3 * 10 ^ 6 * (K : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) ≤ 10 ^ 9 * Cm * l1 ^ 3 := by
          have hhi_l : 2 * ((natEnc hi).length : ℝ) + 1 ≤ 9 * l1 := by
            have : ((natEnc hi).length : ℝ) ≤ ((natEnc X').length : ℝ) := by exact_mod_cast natEnc_length_mono hhi_le_X'
            linarith only [this, hlenX', c.hc2.hl1]
          have hm := mul_le_mul hK_le hhi_l (by positivity) (by positivity)
          have h23 : l2 * l1 ≤ l1 ^ 3 := by
            have h1 : l2 * l1 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]
            have h2 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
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
          have hl13 : l1 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
          have h1 := mul_le_mul_of_nonneg_right hCpCm (pow_nonneg hl1_pos.le 3)
          have h2 := mul_le_mul_of_nonneg_left c.hc2.hCm1 (show 0 ≤ Cp * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) by positivity)
          have h3 := mul_le_mul_of_nonneg_left (le_trans hl13 (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) c.hc2.hCm1)) hCp_nn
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
        have hT1_lo : 2 * (lo : ℝ) * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) ≤ (1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) := by
          have hrew : 2 * (lo : ℝ) * ((X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1) =
              (2 / (lo : ℝ)) * ((X' : ℝ) * l2 / l1) := by field_simp [hlo_pos_R.ne', hl1_pos.ne']
          rw [hrew]
          have h2lo : 2 / (lo : ℝ) ≤ 1 / (2 : ℝ) ^ r := by
            rw [div_le_div_iff₀ hlo_pos_R h2r_pos]; linarith only [hlo_ge_3, h2r_pos]
          exact mul_le_mul_of_nonneg_right h2lo (by positivity)
        have hT2_lo : 2 * (lo : ℝ) * l1 ^ 3 ≤ 4 * ((2 : ℝ) ^ r * l1 ^ 4) := by
          have hm := mul_le_mul_of_nonneg_right hlo_le_2l1 (pow_nonneg hl1_pos.le 3)
          linarith only [hm, show 2 * (2 * l1 * (2 : ℝ) ^ r * l1 ^ 3) = 4 * ((2 : ℝ) ^ r * l1 ^ 4) by ring,
            show 2 * (lo : ℝ) * l1 ^ 3 = 2 * ((lo : ℝ) * l1 ^ 3) by ring]
        have h1m := mul_le_mul_of_nonneg_left hT1_lo (show 0 ≤ 7 * 10 ^ 11 * (Cp * Cm) by positivity)
        have h2m := mul_le_mul_of_nonneg_left hT2_lo (show 0 ≤ 2 * 10 ^ 14 * (Cp * Cm) by positivity)
        have hnnA : 0 ≤ Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1)) := by positivity
        have hnnB : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by positivity
        linarith only [hmul, h1m, h2m, hnnA, hnnB,
          show 2 * (lo : ℝ) * (Cp * Cm * (7 * 10 ^ 11 * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1) + 2 * 10 ^ 14 * l1 ^ 3)) =
            7 * 10 ^ 11 * (Cp * Cm) * (2 * (lo : ℝ) * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1)) +
            2 * 10 ^ 14 * (Cp * Cm) * (2 * (lo : ℝ) * l1 ^ 3) by ring,
          show 7 * 10 ^ 11 * (Cp * Cm) * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1)) =
            7 * 10 ^ 11 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) by ring,
          show 2 * 10 ^ 14 * (Cp * Cm) * (4 * ((2 : ℝ) ^ r * l1 ^ 4)) =
            8 * 10 ^ 14 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4)) by ring,
          show 5 * 10 ^ 15 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 4) =
            5 * 10 ^ 15 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
            5 * 10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4)) by ring]
      have hPart2 : (3 * 10 ^ 6 * (K : ℝ) + 6 * 10 ^ 7) * ((mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ)) ≤
          5 * 10 ^ 15 * Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4) := by
        have hcoef : 3 * 10 ^ 6 * (K : ℝ) + 6 * 10 ^ 7 ≤ 10 ^ 8 * Cm * l2 := by
          have h1 : (6 * 10 ^ 7 : ℝ) ≤ 6 * 10 ^ 7 * (Cm * l2) := by nlinarith only [c.hc2.hCm1, c.hc2.hl2]
          linarith only [hK_le, h1]
        have hL_l2 : (L : ℝ) * l2 / l1 ≤ (L : ℝ) * l2 ^ 2 / l1 := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
          linarith only [this, show (L : ℝ) * l2 / l1 * l2 = (L : ℝ) * l2 ^ 2 / l1 by ring]
        have hsum2 : (mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ) ≤
            11000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hL_l2 (show 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r by positivity)
          linarith only [hmH_bd, hrunsBits_bd, h1]
        have hprod := mul_le_mul hcoef hsum2 (by positivity) (by positivity)
        have hrew : 10 ^ 8 * Cm * l2 * (11000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1) + (2 : ℝ) ^ r * l1 ^ 2)) =
            1.1 * 10 ^ 12 * (Cm * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1))) +
            1.1 * 10 ^ 12 * (Cm * ((2 : ℝ) ^ r * (l1 ^ 2 * l2))) := by ring
        have hr_sq : ((r : ℝ) + 2) / (2 : ℝ) ^ r ≤ ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r := by
          refine div_le_div_of_nonneg_right ?_ h2r_pos.le; nlinarith only [Nat.cast_nonneg (α := ℝ) r]
        have hl24 : l1 ^ 2 * l2 ≤ l1 ^ 4 := by
          have h1 : l1 ^ 2 * l2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl2_le_l1, sq_nonneg l1]
          have h2 : l1 ^ 3 ≤ l1 ^ 4 := by nlinarith only [c.hc2.hl1, pow_nonneg hl1_pos.le 3]
          linarith only [h1, h2]
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_sq (show 0 ≤ (L : ℝ) * l2 ^ 3 / l1 by positivity)) hCm_nn
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl24 h2r_pos.le) hCm_nn
        have h3 := mul_le_mul_of_nonneg_right hCp1 (show 0 ≤ Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1)) by positivity)
        have h4 := mul_le_mul_of_nonneg_right hCp1 (show 0 ≤ Cm * ((2 : ℝ) ^ r * l1 ^ 4) by positivity)
        have hnnA : 0 ≤ Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1)) := by positivity
        have hnnB : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by positivity
        linarith only [hprod, hrew, h1, h2, h3, h4, hnnA, hnnB,
          show 5 * 10 ^ 15 * Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4) =
            5 * 10 ^ 15 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1))) +
            5 * 10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4)) by ring]
      have hnn1 : 0 ≤ Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1)) := by positivity
      have hnn2 : 0 ≤ Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1)) := by positivity
      have hnn3 : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by positivity
      linarith only [hcast, hPart1, hPart2, hnn1, hnn2, hnn3,
        show 5 * 10 ^ 15 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 4) =
          5 * 10 ^ 15 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
          5 * 10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4)) by ring,
        show 5 * 10 ^ 15 * Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4) =
          5 * 10 ^ 15 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1))) +
          5 * 10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4)) by ring,
        show 10 ^ 16 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
            ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4) =
          10 ^ 16 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
          10 ^ 16 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1))) +
          10 ^ 16 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4)) by ring]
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
          rw [← hadd]; have := natEnc_length_add_le lo lo; omega
        have hsr := gapStreamBits_scanRangeGaps_le 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P_r
        omega
      dsimp only [dyadicStepFn]; simp only [hstop, ↓reduceIte]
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
    have hl34 : l1 ^ 3 ≤ l1 ^ 4 := by nlinarith only [c.hc2.hl1, pow_nonneg hl1_pos.le 3]
    have hT1 : 2 * 10 ^ 15 * (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 +
        200 * (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) + 200 ≤
        10 ^ 15 * Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by
      have hsq : (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤ 289 * l1 ^ 2 := by
        have hnn : 0 ≤ (((natEnc lo).length + (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith only [hLbit_le, hnn, hl1_pos]
      have hl23 : 20000 * l1 ^ 2 ≤ l1 ^ 4 := by
        have : 20000 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
        linarith only [this, hl34]
      have h1 : l1 ^ 4 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) :=
        le_trans (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 4) h2p1)
          (le_mul_of_one_le_left (mul_nonneg h2r_pos.le (pow_nonneg hl1_pos.le 4)) hCpCm)
      have hnn : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by positivity
      nlinarith only [hsq, hl23, hLbit_le, c.hc2.hl1, h1, hnn]
    have hT2 : 2 * 10 ^ 5 * (mulTimeBound M (2 * ((natEnc lo).length + 2)) : ℝ) ≤
        10 ^ 15 * Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by
      have hle : 2 * ((natEnc lo).length + 2) ≤ 16 * (natEnc X').length + 16 := by
        have := natEnc_length_mono hlo_le_X'; omega
      have h1 := hK_mul _ hle
      have hcast : (mulTimeBound M (2 * ((natEnc lo).length + 2)) : ℝ) ≤ (K : ℝ) * (2 * (((natEnc lo).length : ℝ) + 2) + 1) := by exact_mod_cast h1
      have hlen_lo : 2 * (((natEnc lo).length : ℝ) + 2) + 1 ≤ 9 * l1 := by
        have : ((natEnc lo).length : ℝ) ≤ ((natEnc X').length : ℝ) := by exact_mod_cast natEnc_length_mono hlo_le_X'
        linarith only [this, hlenX', c.hc2.hl1]
      have hm := mul_le_mul hK_le hlen_lo (by positivity) (by positivity)
      have h24 : l2 * l1 ≤ l1 ^ 4 := by
        have h1' : l2 * l1 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]
        have h2' : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
        linarith only [h1', h2', hl34]
      have h3 : Cm * (l2 * l1) ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by
        calc Cm * (l2 * l1) ≤ Cm * l1 ^ 4 := mul_le_mul_of_nonneg_left h24 hCm_nn
          _ ≤ Cm * ((2 : ℝ) ^ r * l1 ^ 4) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 4) h2p1) hCm_nn
          _ ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by
              have := mul_le_mul_of_nonneg_right hCp1 (show 0 ≤ Cm * ((2 : ℝ) ^ r * l1 ^ 4) by positivity)
              linarith only [this, show Cp * (Cm * ((2 : ℝ) ^ r * l1 ^ 4)) = Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) by ring]
      have hnn : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by positivity
      linarith only [hcast, hm, h3, hnn, show 2 * Cm * l2 * (9 * l1) = 18 * (Cm * (l2 * l1)) by ring]
    have hT3 : 3 * 10 ^ 9 * ((gapStreamBits P_r : ℝ) + 1) ≤
        10 ^ 15 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 4) := by
      have h1l : (1 : ℝ) ≤ Cp * l1 := by nlinarith only [hCp1, c.hc2.hl1]
      have h1 : (X' : ℝ) / ((lo : ℝ) ^ 2) * l2 / l1 ≤ (1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) := by
        have hlo_sq : (2 : ℝ) ^ r ≤ (lo : ℝ) ^ 2 := by nlinarith only [hlo_ge_3, h2p1]
        have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg X') h2r_pos hlo_sq
        have hmul := mul_le_mul_of_nonneg_right hdiv (div_nonneg hl2_pos.le hl1_pos.le)
        have hrew1 : (X' : ℝ) / (lo : ℝ) ^ 2 * (l2 / l1) = (X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 := by ring
        have hrew2 : (X' : ℝ) / (2 : ℝ) ^ r * (l2 / l1) = (1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) := by ring
        linarith only [hmul, hrew1, hrew2]
      have hl14 : l1 ≤ (2 : ℝ) ^ r * l1 ^ 4 := by
        have h13 : l1 ≤ l1 ^ 4 := by
          have : l1 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
          linarith only [this, hl34]
        exact le_trans h13 (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 4) h2p1)
      have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 hl14) hCp_nn
      have h3 := le_mul_of_one_le_right (show 0 ≤ Cp * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 4) by positivity) c.hc2.hCm1
      have h1c : Cp * l1 ≤ Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) :=
        mul_le_mul_of_nonneg_left (by linarith only [show 0 ≤ (X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 by positivity]) hCp_nn
      have hnn : 0 ≤ Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 4) := by positivity
      linarith only [hPr_bits, h1l, h1c, h2, h3, hnn,
        show Cp * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 4) * Cm =
          Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 4) by ring,
        show 20 * Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1) =
          20 * (Cp * ((X' : ℝ) / (lo : ℝ) ^ 2 * l2 / l1 + l1)) by ring]
    have hT4 : 3 * 10 ^ 7 * (((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) + 2) * ((runsGapBits runs : ℝ) + 1) ≤
        10 ^ 15 * Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4) := by
      have hrb1 : (runsGapBits runs : ℝ) + 1 ≤
          5001 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 2) := by
        have h1l : (1 : ℝ) ≤ (2 : ℝ) ^ r * l1 ^ 2 := by nlinarith only [h2p1, c.hc2.hl1]
        have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
        linarith only [hrunsBits_bd, h1l, hnnA]
      have hm := mul_le_mul hlogRuns_R hrb1 (by positivity) (by positivity)
      have hrew : 6 * ((r : ℝ) + 2) * l2 * (5001 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 2)) =
          30006 * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 2 / l1)) +
          30006 * ((2 : ℝ) ^ r * (((r : ℝ) + 2) * l2 * l1 ^ 2)) := by ring
      have hL_l2 : (L : ℝ) * l2 ^ 2 / l1 ≤ (L : ℝ) * l2 ^ 3 / l1 := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (L : ℝ) * l2 ^ 2 / l1 by positivity)
        linarith only [this, show (L : ℝ) * l2 ^ 2 / l1 * l2 = (L : ℝ) * l2 ^ 3 / l1 by ring]
      have hr_l1 : ((r : ℝ) + 2) * l2 * l1 ^ 2 ≤ 3 * l1 ^ 4 := by
        have hr2 : (r : ℝ) + 2 ≤ 3 * l1 := by linarith only [hr_le_2l1, c.hc2.hl1]
        have ha : ((r : ℝ) + 2) * l2 ≤ 3 * l1 ^ 2 := by nlinarith only [hr2, c.hc2.hl2_le_l1, hl1_pos, hl2_pos]
        have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg l1)
        linarith only [hb, show 3 * l1 ^ 2 * l1 ^ 2 = 3 * l1 ^ 4 by ring]
      have h1 := mul_le_mul_of_nonneg_left hL_l2 (show 0 ≤ ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r by positivity)
      have h2 := mul_le_mul_of_nonneg_left hr_l1 h2r_pos.le
      have h3 := le_mul_of_one_le_left (show 0 ≤ ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4 by positivity) hCpCm
      have hnnA : 0 ≤ Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1)) := by positivity
      have hnnB : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by positivity
      have hnnA0 : 0 ≤ ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) := by positivity
      have hnnB0 : 0 ≤ (2 : ℝ) ^ r * l1 ^ 4 := by positivity
      linarith only [hm, hrew, h1, h2, h3, hnnA, hnnB, hnnA0, hnnB0,
        show 3 * 10 ^ 7 * (((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) + 2) * ((runsGapBits runs : ℝ) + 1) =
          3 * 10 ^ 7 * ((((Nat.log 2 (runs.length + 1) : ℕ) : ℝ) + 2) * ((runsGapBits runs : ℝ) + 1)) by ring,
        show Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4) =
          Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1)) +
          Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) by ring]
    have hnn1 : 0 ≤ Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1)) := by positivity
    have hnn2 : 0 ≤ Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1)) := by positivity
    have hnn3 : 0 ≤ Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4) := by positivity
    linarith only [hcast_step, hT1, hT2, hT3, hT4, hBE_R, hnn1, hnn2, hnn3,
      show 10 ^ 15 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 4) =
        10 ^ 15 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
        10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4)) by ring,
      show 10 ^ 15 * Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4) =
        10 ^ 15 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1))) +
        10 ^ 15 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4)) by ring,
      show 10 ^ 16 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
          ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4) =
        10 ^ 16 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
        10 ^ 16 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1))) +
        10 ^ 16 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4)) by ring,
      show 10 ^ 20 * Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) +
          ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4) =
        10 ^ 20 * (Cp * Cm * ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1))) +
        10 ^ 20 * (Cp * Cm * (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1))) +
        10 ^ 20 * (Cp * Cm * ((2 : ℝ) ^ r * l1 ^ 4)) by ring]
  -- 2. Step space bound `dyadicStepSpaceBound M lo smallHi X X' P_r`
  have hstepS : (dyadicStepSpaceBound M lo smallHi X X' P_r : ℝ) ≤
      10 ^ 13 * Cp * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) := by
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
        unfold dyadicStepSpaceBound; simp only [hstop, ↓reduceIte]
        dsimp only [runs, mBand, hi] at hES hhi_le_s ⊢; clear * - hES hms_mono hhi_le_s; omega
      have h := Nat.cast_le (α := ℝ).mpr hcomb
      push_cast at h ⊢
      have hL1 : (1 : ℝ) ≤ ((natEnc lo).length : ℝ) + ((natEnc smallHi).length : ℝ) + ((natEnc X).length : ℝ) + ((natEnc X').length : ℝ) + 1 := by
        linarith only [Nat.cast_nonneg (α := ℝ) (natEnc lo).length, Nat.cast_nonneg (α := ℝ) (natEnc smallHi).length,
          Nat.cast_nonneg (α := ℝ) (natEnc X).length, Nat.cast_nonneg (α := ℝ) (natEnc X').length]
      have hnn1 : (0 : ℝ) ≤ (mulSpaceBound M (16 * (natEnc X').length + 16) : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ (gapStreamBits P_r : ℝ) + 1 := by positivity
      have hnn3 : (0 : ℝ) ≤ (mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ) + (16 * ((natEnc X').length : ℝ) + 16) := by positivity
      linarith only [h, hL1, hnn1, hnn2, hnn3]
    have h2r_le_N14 : (2 : ℝ) ^ r ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (lo : ℝ) ≤ (smallHi : ℝ) := by exact_mod_cast hlo_sm
      linarith only [h1, hlo_ge_3, hsmallHi_le_4, h2r_pos]
    have hr_div_2r : ((r : ℝ) + 2) / (2 : ℝ) ^ r ≤ 4 := by
      have hnat : r + 2 ≤ 4 * 2 ^ r := by have := Nat.lt_two_pow_self (n := r); omega
      exact (div_le_iff₀ h2r_pos).mpr (by exact_mod_cast hnat)
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    set St := (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3
    have hSt_nn : 0 ≤ St := by dsimp only [St]; positivity
    have hl1_St : l1 ≤ St := by
      have h1 : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by
        have h13 : l1 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
        exact le_trans h13 (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) hN14_ge1)
      have hnn : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
      dsimp only [St]; linarith only [h1, hnn]
    have hl1l2_St : l1 * l2 ≤ St := by
      have h1 : l1 * l2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by
        have h12 : l1 * l2 ≤ l1 ^ 3 := by
          have ha : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]
          have hb : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
          linarith only [ha, hb]
        exact le_trans h12 (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) hN14_ge1)
      have hnn : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
      dsimp only [St]; linarith only [h1, hnn]
    have hL_l2sq_St : (L : ℝ) * l2 ^ 2 / l1 ≤ 4 * St := by
      have hm := mul_le_mul_of_nonneg_right hL_4NK (div_nonneg (sq_nonneg l2) hl1_pos.le)
      have hrew : 4 * (N : ℝ) / (p.K : ℝ) * (l2 ^ 2 / l1) = 4 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) := by
        field_simp [hK_pos.ne', hl1_pos.ne']
      have hnn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by positivity
      dsimp only [St]; linarith only [hm, hrew, hnn, show (L : ℝ) * (l2 ^ 2 / l1) = (L : ℝ) * l2 ^ 2 / l1 by ring]
    have hL_l2_St : (L : ℝ) * l2 / l1 ≤ 4 * St := by
      have h1 : (L : ℝ) * l2 / l1 ≤ (L : ℝ) * l2 ^ 2 / l1 := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
        linarith only [this, show (L : ℝ) * l2 / l1 * l2 = (L : ℝ) * l2 ^ 2 / l1 by ring]
      linarith only [h1, hL_l2sq_St]
    have h2r_l1sq_St : (2 : ℝ) ^ r * l1 ^ 2 ≤ St := by
      have h1 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
      have hm := mul_le_mul h2r_le_N14 h1 (sq_nonneg l1) (Real.rpow_nonneg hN_pos.le _)
      have hnn : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
      dsimp only [St]; linarith only [hm, hnn]
    have hS1 : (gapStreamBits P_r : ℝ) + 1 ≤ 101 * Cp * St := by
      have hN_l2_St : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ St := by
        have h1 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) by positivity)
          linarith only [this, show (N : ℝ) * l2 / ((p.K : ℝ) * l1) * l2 = (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
        have hnn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by positivity
        dsimp only [St]; linarith only [h1, hnn]
      have h1St : (1 : ℝ) ≤ Cp * St := by
        have : (1 : ℝ) ≤ St := by linarith only [hl1_St, c.hc2.hl1]
        nlinarith only [hCp1, this]
      have hm := mul_le_mul_of_nonneg_left (add_le_add hN_l2_St hl1_St) hCp_nn
      -- `100 * Cp * (N*l2/(K*l1) + l1) ≤ 200 * Cp * St` — wait, tighten: `N*l2/(K*l1) + l1 ≤ St` directly!
      have hsum_le : (N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1 ≤ St := by
        have h1 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) by positivity)
          linarith only [this, show (N : ℝ) * l2 / ((p.K : ℝ) * l1) * l2 = (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
        have h2 : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by
          have h13 : l1 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
          exact le_trans h13 (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) hN14_ge1)
        dsimp only [St]; linarith only [h1, h2]
      have hm2 := mul_le_mul_of_nonneg_left hsum_le hCp_nn
      linarith only [hPr_bits_space, hm2, h1St,
        show 100 * Cp * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1) = 100 * (Cp * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1)) by ring,
        show 101 * Cp * St = 100 * (Cp * St) + Cp * St by ring]
    have hS2 : (mBand : ℝ) * (2 * ((natEnc hi).length : ℝ) + 1) + (runsGapBits runs : ℝ) + (16 * ((natEnc X').length : ℝ) + 16) ≤
        2 * 10 ^ 5 * St := by
      have h1 := mul_le_mul hr_div_2r hL_l2sq_St (by positivity) (by positivity)
      have h2 := mul_le_mul hr_div_2r hL_l2_St (by positivity) (by positivity)
      have h3 : 16 * ((natEnc X').length : ℝ) + 16 ≤ 65 * St := by linarith only [hlenX', hl1_St, c.hc2.hl1]
      linarith only [hmH_bd, hrunsBits_bd, h1, h2, h2r_l1sq_St, h3, hSt_nn]
    have hSt_ccm : St ≤ Cp * Cm * Mp * St := le_mul_of_one_le_left hSt_nn hCCM
    have hCmMp : Cm * Mp * St ≤ Cp * Cm * Mp * St := by
      have := mul_le_mul_of_nonneg_right hCp1 (mul_nonneg (mul_nonneg hCm_nn hMp_nn) hSt_nn)
      linarith only [this, show Cp * (Cm * Mp * St) = Cp * Cm * Mp * St by ring]
    have hCpS : Cp * St ≤ Cp * Cm * Mp * St := by
      have := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le c.hc2.hCm1 c.hc2.hMp1) (mul_nonneg hCp_nn hSt_nn)
      linarith only [this, show Cp * St * (Cm * Mp) = Cp * Cm * Mp * St by ring]
    have hM4 : (mulSpaceBound M (16 * (natEnc X').length + 16) : ℝ) ≤ 10 ^ 5 * (Cm * Mp * St) := by
      have := mul_le_mul_of_nonneg_left hl1l2_St (show 0 ≤ 10 ^ 5 * Cm * Mp by positivity)
      linarith only [hmulSpace_bd, this, show 10 ^ 5 * Cm * Mp * (l1 * l2) = 10 ^ 5 * Cm * Mp * l1 * l2 by ring,
        show 10 ^ 5 * Cm * Mp * St = 10 ^ 5 * (Cm * Mp * St) by ring]
    have hCCMSt : 0 ≤ Cp * Cm * Mp * St := by positivity
    linarith only [hcast2, hLbit_le, hl1_St, hM4, hS1, hS2, hSt_ccm, hCmMp, hCpS, hCCMSt,
      show 101 * Cp * St = 101 * (Cp * St) by ring,
      show 10 ^ 13 * Cp * Cm * Mp * St = 10 ^ 13 * (Cp * Cm * Mp * St) by ring]
  have hGr_bits : (gapStreamBits G_r : ℝ) ≤
      5000 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 2) :=
    le_trans (by exact_mod_cast gapStreamBits_mergeGapRuns_le runs) hrunsBits_bd
  exact ⟨hstepT, hstepS, hGr_bits⟩

set_option maxHeartbeats 1600000 in
/-- Joint induction bounding `dyadicTimeSum`, `runsGapBits (dyadicBandStreamsAux ...)`,
`foldMergeCost 0 (dyadicBandStreamsAux ...)`, and `dyadicSpaceMax` across all dyadic bands
`lo = aStart * 2^r ≤ smallHi` for any Theorem 1 recursive node `(X, L)`. -/
lemma thm1_dyadicBands_joint_bounds
    {M : MulSpec} {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val)
    {P_full : List ℕ}
    (hpw : (gapDecode P_full).Pairwise (· < ·))
    (hPrime : ∀ q ∈ gapDecode P_full, q.Prime ∧ q < 2 * (computeSieveParams N).L0)
    {Cp : ℝ} (hCp1 : 1 ≤ Cp)
    (hCp : ∀ (U : ℕ) (gs : List ℕ), 4 ≤ U → (gapDecode gs).Pairwise (· < ·) →
      (∀ p ∈ gapDecode gs, p.Prime ∧ p < U) →
      (gapStreamBits gs : ℝ) ≤ Cp * ((U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) + Real.log (U : ℝ) + 1))
    {K : ℕ} (hK_le : (K : ℝ) ≤ 2 * Cm * log2 (N : ℝ))
    (hK_mul : ∀ k ≤ 16 * (natEnc (X + L)).length + 16, mulTimeBound M k ≤ K * (k + 1)) :
    let p := computeSieveParams N
    let X' := X + L
    let aStart := oddStart (thm1AM p.K M_val)
    let smallHi := min (max aStart (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')
    let P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P_full
    let fuel := Nat.log 2 (smallHi + 1) + 2
    let bands := dyadicBandStreamsAux aStart smallHi X X' P_0 fuel
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (dyadicTimeSum M aStart smallHi X X' P_0 fuel : ℝ) ≤
      10 ^ 22 * Cp * Cm * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 3 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 5) ∧
    (runsGapBits bands : ℝ) ≤
      10 ^ 7 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) ∧
    (foldMergeCost 0 bands : ℝ) ≤
      10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) ∧
    (dyadicSpaceMax M aStart smallHi X X' P_0 fuel : ℝ) ≤
      10 ^ 13 * Cp * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) := by
  set p := computeSieveParams N
  set X' := X + L
  set aStart := oddStart (thm1AM p.K M_val)
  set smallHi := min (max aStart (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')
  set P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P_full
  set fuel0 := Nat.log 2 (smallHi + 1) + 2
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hf := thm1_elim_interval_facts c hinv
  dsimp only at hf
  rcases hf with ⟨hL_pos, hX'_le, hX'_R, _, _, hX'_ge_sqrtN, _, _, haStart3, _, _, _, haStart_le_sm, hsmallHi_le_4, _, hlenX'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hc2.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hc2.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hc2.hl2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hc2.hN; exact_mod_cast (show 1 ≤ N by omega)
  have hCp_nn : 0 ≤ Cp := by linarith only [hCp1]
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hc2.hMp1]
  have hrec : ∀ (fuel r : ℕ) (P_r : List ℕ),
      aStart * 2 ^ r ≤ smallHi →
      smallHi < (aStart * 2 ^ r) * 2 ^ fuel →
      (gapDecode P_r = (gapDecode P_full).filter (fun q => decide (0 ≤ q ∧ q < ceilDiv X' ((aStart * 2 ^ r) * (aStart * 2 ^ r))))) →
      (dyadicTimeSum M (aStart * 2 ^ r) smallHi X X' P_r fuel : ℝ) ≤
        10 ^ 20 * Cp * Cm *
          ((∑ j ∈ Finset.range fuel, (1 : ℝ) / (2 : ℝ) ^ (r + j)) * ((X' : ℝ) * l2 / l1) +
           (∑ j ∈ Finset.range fuel, ((r + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + j)) * ((L : ℝ) * l2 ^ 3 / l1) +
           (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + j)) * l1 ^ 4) ∧
      (runsGapBits (dyadicBandStreamsAux (aStart * 2 ^ r) smallHi X X' P_r fuel) : ℝ) ≤
        10 ^ 5 *
          ((∑ j ∈ Finset.range fuel, ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) * ((L : ℝ) * l2 / l1) +
           (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + j)) * l1 ^ 2) ∧
      (foldMergeCost 0 (dyadicBandStreamsAux (aStart * 2 ^ r) smallHi X X' P_r fuel) : ℝ) ≤
        10 ^ 6 *
          ((∑ j ∈ Finset.range fuel, ((j : ℝ) + 1) * ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) * ((L : ℝ) * l2 / l1) +
           ((fuel : ℝ) + 1) * (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + j)) * l1 ^ 2) ∧
      (dyadicSpaceMaxGen (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) (aStart * 2 ^ r) smallHi X X' P_r fuel : ℝ) ≤
        10 ^ 13 * Cp * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) := by
    intro fuel
    induction fuel with
    | zero => intro r _ hle hlt _; simp only [pow_zero, mul_one] at hlt; omega
    | succ fuel ih =>
      intro r P_r hlo_sm hfuel hPr
      set lo := aStart * 2 ^ r
      set hi := min (2 * lo - 1) smallHi
      set G_r := mergeGapRuns (extractBandRuns lo hi X X' P_r)
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hlo_pos : 1 ≤ lo := by dsimp only [lo]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; nlinarith
      have hstop : ¬ (lo = 0 ∨ smallHi < lo) := by omega
      have hst := thm1_dyadicBand_step_bounds c hinv hpw hPrime hCp1 hCp hK_le hK_mul hlo_sm hPr
      have hstepT := hst.1
      have hstepS := hst.2.1
      have hGr_bits := hst.2.2
      by_cases hdone : smallHi < 2 * lo
      · have hb_eq : dyadicBandStreamsAux lo smallHi X X' P_r (fuel + 1) = [G_r] := by
          unfold dyadicBandStreamsAux; simp only [hstop, hdone, ↓reduceIte]; rfl
        have ht_eq : dyadicTimeSum M lo smallHi X X' P_r (fuel + 1) = dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) := by
          unfold dyadicTimeSum dyadicTimeSumGen; simp only [hstop, hdone, ↓reduceIte]
        have hs_eq : dyadicSpaceMaxGen (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) lo smallHi X X' P_r (fuel + 1) =
            dyadicStepSpaceBound M lo smallHi X X' P_r := by
          unfold dyadicSpaceMaxGen; simp only [hstop, hdone, ↓reduceIte]
        rw [hb_eq, ht_eq, hs_eq]
        have hsum_ge0 : ∀ (f : ℕ → ℝ), (∀ j, 0 ≤ f j) → f 0 ≤ ∑ j ∈ Finset.range (fuel + 1), f j := fun f hf0 => by
          rw [Finset.sum_range_succ']
          have hnn : 0 ≤ ∑ j ∈ Finset.range fuel, f (j + 1) := Finset.sum_nonneg fun j _ => hf0 (j + 1)
          linarith only [hnn]
        refine ⟨?_, ?_, ?_, hstepS⟩
        · have h1 := hsum_ge0 (fun j => (1 : ℝ) / (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          have h2 := hsum_ge0 (fun j => ((r + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          have h3 := hsum_ge0 (fun j => (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          simp only [add_zero, Nat.cast_zero] at h1 h2 h3
          have hm1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (X' : ℝ) * l2 / l1 by positivity)
          have hm2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (L : ℝ) * l2 ^ 3 / l1 by positivity)
          have hm3 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hl1_pos.le 4)
          exact le_trans hstepT (mul_le_mul_of_nonneg_left (by linarith only [hm1, hm2, hm3]) (by positivity))
        · simp only [runsGapBits_cons, runsGapBits_nil, add_zero, Nat.cast_add, Nat.cast_one]
          have h1 := hsum_ge0 (fun j => ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          have h2 := hsum_ge0 (fun j => (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          simp only [add_zero, Nat.cast_zero] at h1 h2
          have h1l : (1 : ℝ) ≤ (2 : ℝ) ^ r * l1 ^ 2 := by
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num); nlinarith only [h2p, c.hc2.hl1]
          have hm1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
          have hm2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg l1)
          have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
          have hnn : 0 ≤ (∑ j ∈ Finset.range (fuel + 1), ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) * ((L : ℝ) * l2 / l1) +
              (∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j)) * l1 ^ 2 := by positivity
          linarith only [hGr_bits, h1l, hnnA, hm1, hm2, hnn]
        · simp only [foldMergeCost, zero_add, add_zero, Nat.cast_add, Nat.cast_one]
          have h1 := hsum_ge0 (fun j => ((j : ℝ) + 1) * ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          have h2 := hsum_ge0 (fun j => (2 : ℝ) ^ (r + j)) (fun _ => by positivity)
          simp only [add_zero, Nat.cast_zero, zero_add, one_mul] at h1 h2
          have h1l : (1 : ℝ) ≤ (2 : ℝ) ^ r * l1 ^ 2 := by
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num); nlinarith only [h2p, c.hc2.hl1]
          have hfl : (1 : ℝ) ≤ ((fuel : ℝ) + 1 + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) fuel]
          have hm1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
          have hm2 : (2 : ℝ) ^ r * l1 ^ 2 ≤ ((fuel : ℝ) + 1 + 1) * (∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j)) * l1 ^ 2 := by
            have ha := mul_le_mul_of_nonneg_right h2 (sq_nonneg l1)
            have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j) := Finset.sum_nonneg fun _ _ => by positivity
            have hb := le_mul_of_one_le_left (mul_nonneg hsum_nn (sq_nonneg l1)) hfl
            linarith only [ha, hb, show ((fuel : ℝ) + 1 + 1) * ((∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j)) * l1 ^ 2) =
              ((fuel : ℝ) + 1 + 1) * (∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j)) * l1 ^ 2 by ring]
          have hnnA : 0 ≤ (∑ j ∈ Finset.range (fuel + 1), ((j : ℝ) + 1) * ((r + j : ℝ) + 2) / (2 : ℝ) ^ (r + j)) * ((L : ℝ) * l2 / l1) := by positivity
          have hnnB : 0 ≤ ((fuel : ℝ) + 1 + 1) * (∑ j ∈ Finset.range (fuel + 1), (2 : ℝ) ^ (r + j)) * l1 ^ 2 := by positivity
          linarith only [hGr_bits, h1l, hm1, hm2, hnnA, hnnB]
      · push Not at hdone
        set P' := scanRangeGaps 0 (ceilDiv X' ((2 * lo) * (2 * lo))) P_r
        have hlo'_eq : 2 * lo = aStart * 2 ^ (r + 1) := by dsimp only [lo]; rw [pow_succ]; ring
        have hfuel' : smallHi < (aStart * 2 ^ (r + 1)) * 2 ^ fuel := by
          have : (aStart * 2 ^ (r + 1)) * 2 ^ fuel = lo * 2 ^ (fuel + 1) := by dsimp only [lo]; rw [pow_succ, pow_succ]; ring
          omega
        have hPr' : gapDecode P' = (gapDecode P_full).filter (fun q => decide (0 ≤ q ∧ q < ceilDiv X' ((aStart * 2 ^ (r + 1)) * (aStart * 2 ^ (r + 1))))) := by
          dsimp only [P']; rw [gapDecode_scanRangeGaps, hPr, hlo'_eq, List.filter_filter]
          refine List.filter_congr fun q _ => ?_
          have hcd_le : ceilDiv X' ((aStart * 2 ^ (r + 1)) * (aStart * 2 ^ (r + 1))) ≤ ceilDiv X' (lo * lo) := by
            have h1 : lo * lo ≤ (aStart * 2 ^ (r + 1)) * (aStart * 2 ^ (r + 1)) := by rw [← hlo'_eq]; nlinarith
            have h2 : 0 < lo * lo := by nlinarith
            have h3 : 0 < (aStart * 2 ^ (r + 1)) * (aStart * 2 ^ (r + 1)) := by omega
            refine (ceilDiv_le_iff h3).mpr ?_
            exact le_trans ((ceilDiv_le_iff h2).mp le_rfl) (Nat.mul_le_mul_right _ h1)
          by_cases h : q < ceilDiv X' ((aStart * 2 ^ (r + 1)) * (aStart * 2 ^ (r + 1)))
          · simp [h, lt_of_lt_of_le h hcd_le]
          · simp [h]
        have hih := ih (r + 1) P' (by omega) hfuel' hPr'
        have hnotlt : ¬ smallHi < 2 * lo := by omega
        have hb_eq : dyadicBandStreamsAux lo smallHi X X' P_r (fuel + 1) =
            dyadicBandStreamsAux (aStart * 2 ^ (r + 1)) smallHi X X' P' fuel ++ [G_r] := by
          conv_lhs => unfold dyadicBandStreamsAux; dsimp only
          simp only [hstop, hnotlt, ↓reduceIte]; dsimp only [P', G_r, hi]; simp only [hlo'_eq]
        have ht_eq : dyadicTimeSum M lo smallHi X X' P_r (fuel + 1) =
            dyadicStepTimeOf M ((lo, smallHi), (X, (X', P_r))) +
            dyadicTimeSum M (aStart * 2 ^ (r + 1)) smallHi X X' P' fuel := by
          unfold dyadicTimeSum; conv_lhs => unfold dyadicTimeSumGen; dsimp only
          simp only [hstop, hnotlt, ↓reduceIte]; dsimp only [P']; simp only [hlo'_eq]
        have hs_eq : dyadicSpaceMaxGen (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) lo smallHi X X' P_r (fuel + 1) =
            max (dyadicStepSpaceBound M lo smallHi X X' P_r)
              (dyadicSpaceMaxGen (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) (aStart * 2 ^ (r + 1)) smallHi X X' P' fuel) := by
          conv_lhs => unfold dyadicSpaceMaxGen; dsimp only
          simp only [hstop, hnotlt, ↓reduceIte]; dsimp only [P']; simp only [hlo'_eq]
        rw [hb_eq, ht_eq, hs_eq]
        have hshift1 : (1 : ℝ) / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, (1 : ℝ) / (2 : ℝ) ^ (r + 1 + j) =
            ∑ j ∈ Finset.range (fuel + 1), (1 : ℝ) / (2 : ℝ) ^ (r + j) := by
          rw [Finset.sum_range_succ', add_comm]; congr 1
          refine Finset.sum_congr rfl fun j _ => by congr 2; omega
        have hshift2 : ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j) =
            ∑ j ∈ Finset.range (fuel + 1), ((r + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + j) := by
          rw [Finset.sum_range_succ', add_comm]; congr 1
          · refine Finset.sum_congr rfl fun j _ => by
              have h2 : r + 1 + j = r + (j + 1) := by omega
              push_cast; rw [h2]; ring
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
          have heq_j : ∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j)) =
              ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j) :=
            Finset.sum_congr rfl fun j _ => by push_cast; ring
          have hrew : 10 ^ 20 * Cp * Cm *
                ((1 : ℝ) / (2 : ℝ) ^ r * ((X' : ℝ) * l2 / l1) + ((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r * ((L : ℝ) * l2 ^ 3 / l1) + (2 : ℝ) ^ r * l1 ^ 4) +
              10 ^ 20 * Cp * Cm *
                ((∑ j ∈ Finset.range fuel, (1 : ℝ) / (2 : ℝ) ^ (r + 1 + j)) * ((X' : ℝ) * l2 / l1) +
                 (∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 ^ 3 / l1) +
                 (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 4) =
              10 ^ 20 * Cp * Cm *
                (((1 : ℝ) / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, (1 : ℝ) / (2 : ℝ) ^ (r + 1 + j)) * ((X' : ℝ) * l2 / l1) +
                 (((r : ℝ) + 2) ^ 2 / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (r + 1 + j)) * ((L : ℝ) * l2 ^ 3 / l1) +
                 ((2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 4) := by rw [heq_j]; ring
          rw [hshift1, hshift2, hshift3] at hrew
          linarith only [hsum_t, hrew]
        · rw [thm1_runsGapBits_append, runsGapBits_cons, runsGapBits_nil, add_zero]; push_cast
          have h1l : (1 : ℝ) ≤ (2 : ℝ) ^ r * l1 ^ 2 := by
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num); nlinarith only [h2p, c.hc2.hl1]
          have hGr' : (gapStreamBits G_r : ℝ) + 1 ≤ 10 ^ 5 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 2) := by
            have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
            have hnnB : 0 ≤ (2 : ℝ) ^ r * l1 ^ 2 := by positivity
            linarith only [hGr_bits, h1l, hnnA, hnnB]
          have hsum_r := add_le_add hih.2.1 hGr'
          have heq_j : ∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j)) =
              ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j) :=
            Finset.sum_congr rfl fun j _ => by push_cast; ring
          have hrew : 10 ^ 5 * ((∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 / l1) +
                (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 2) +
              10 ^ 5 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 2) =
              10 ^ 5 * ((((r : ℝ) + 2) / (2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, ((r + 1 + j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j)) * ((L : ℝ) * l2 / l1) +
                ((2 : ℝ) ^ r + ∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 2) := by rw [heq_j]; ring
          rw [hshift4, hshift3] at hrew
          linarith only [hsum_r, hrew]
        · have hfm := thm1_foldMergeCost_append_singleton 0 (dyadicBandStreamsAux (aStart * 2 ^ (r + 1)) smallHi X X' P' fuel) G_r
          rw [zero_add] at hfm
          refine le_trans (Nat.cast_le.mpr hfm) ?_; push_cast
          have h1l : (1 : ℝ) ≤ (2 : ℝ) ^ r * l1 ^ 2 := by
            have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num); nlinarith only [h2p, c.hc2.hl1]
          have hGr1 : (gapStreamBits G_r : ℝ) + 1 ≤
              10 ^ 6 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 2) := by
            have hnnA : 0 ≤ ((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) := by positivity
            have hnnB : 0 ≤ (2 : ℝ) ^ r * l1 ^ 2 := by positivity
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
          have hih_r6 : (runsGapBits (dyadicBandStreamsAux (aStart * 2 ^ (r + 1)) smallHi X X' P' fuel) : ℝ) ≤
              10 ^ 6 * ((∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 / l1) +
                (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 2) := by
            have hnn1 : 0 ≤ ∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j)) :=
              Finset.sum_nonneg fun j _ => div_nonneg (by positivity) (by positivity)
            have hnn2 : 0 ≤ ∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j) :=
              Finset.sum_nonneg fun j _ => by positivity
            have hnn : 0 ≤ (∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ) + 2) / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 / l1) +
                (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 2 :=
              add_nonneg (mul_nonneg hnn1 (div_nonneg (mul_nonneg (Nat.cast_nonneg L) hl2_pos.le) hl1_pos.le))
                (mul_nonneg hnn2 (sq_nonneg l1))
            linarith only [hih.2.1, hnn]
          have hsum_f := add_le_add (add_le_add hih.2.2.1 hih_r6) hGr1
          have hm2 := mul_le_mul_of_nonneg_right h2_bound (sq_nonneg l1)
          have hrew : 10 ^ 6 * ((∑ j ∈ Finset.range fuel, ((j : ℝ) + 1) * ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j)) * ((L : ℝ) * l2 / l1) +
                ((fuel : ℝ) + 1) * (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 2) +
              10 ^ 6 * ((∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j)) * ((L : ℝ) * l2 / l1) +
                (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) * l1 ^ 2) +
              10 ^ 6 * (((r : ℝ) + 2) / (2 : ℝ) ^ r * ((L : ℝ) * l2 / l1) + (2 : ℝ) ^ r * l1 ^ 2) =
              10 ^ 6 * ((((r : ℝ) + 2) / (2 : ℝ) ^ r +
                (∑ j ∈ Finset.range fuel, ((j : ℝ) + 1) * ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j)) +
                (∑ j ∈ Finset.range fuel, ((↑(r + 1) + (j : ℝ)) + 2) / (2 : ℝ) ^ (r + 1 + j))) * ((L : ℝ) * l2 / l1) +
                (((fuel : ℝ) + 1) * (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) +
                  (∑ j ∈ Finset.range fuel, (2 : ℝ) ^ (r + 1 + j)) + (2 : ℝ) ^ r) * l1 ^ 2) := by ring
          rw [hshift5] at hrew
          linarith only [hsum_f, hrew, hm2]
        · rw [Nat.cast_max]; exact max_le hstepS hih.2.2.2
  have hfuel0_lt : smallHi < (aStart * 2 ^ 0) * 2 ^ fuel0 := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (smallHi + 1)
    have h2 : 2 ^ (Nat.log 2 (smallHi + 1) + 1) ≤ 2 ^ fuel0 := Nat.pow_le_pow_right (by decide) (by dsimp only [fuel0]; omega)
    have h3 : 2 ^ fuel0 ≤ aStart * 2 ^ fuel0 := Nat.le_mul_of_pos_left _ (by dsimp only [aStart, p]; omega)
    simp only [pow_zero, mul_one]; omega
  have hP0_eq : gapDecode P_0 = (gapDecode P_full).filter (fun q => decide (0 ≤ q ∧ q < ceilDiv X' ((aStart * 2 ^ 0) * (aStart * 2 ^ 0)))) := by
    dsimp only [P_0]; rw [gapDecode_scanRangeGaps]; simp
  have h0 := hrec fuel0 0 P_0 (by simpa only [pow_zero, mul_one] using haStart_le_sm) hfuel0_lt hP0_eq
  simp only [pow_zero, mul_one, zero_add, Nat.cast_zero] at h0
  have hsum_inv : ∑ j ∈ Finset.range fuel0, (1 : ℝ) / (2 : ℝ) ^ j ≤ 2 := thm1_sum_inv_two_pow_le fuel0
  have hsum_sq : ∑ j ∈ Finset.range fuel0, ((j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ j ≤ 48 := by
    have hpt : ∀ j ∈ Finset.range fuel0, ((j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ j ≤ 4 * (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) := by
      intro j _; rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith only [Nat.cast_nonneg (α := ℝ) j]
    calc ∑ j ∈ Finset.range fuel0, ((j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ j
        ≤ ∑ j ∈ Finset.range fuel0, 4 * (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) := Finset.sum_le_sum hpt
      _ = 4 * ∑ j ∈ Finset.range fuel0, ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * 12 := by linarith only [thm1_sum_sq_div_two_pow_le fuel0]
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
      have h22 : (2 : ℕ) ^ 2 = 4 := rfl; rw [h22]; omega
    have hpowR : (2 : ℝ) ^ fuel0 ≤ 4 * ((smallHi : ℝ) + 1) := by exact_mod_cast hpow
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    linarith only [hpowR, hsmallHi_le_4, hN14_ge1]
  have hfuel0_le : (fuel0 : ℝ) + 1 ≤ 5 * l1 := by
    have h1 : Nat.log 2 (smallHi + 1) ≤ (natEnc X').length := by
      have hle : smallHi + 1 ≤ X' := by
        have hsm : smallHi ≤ Nat.sqrt X' := min_le_right _ _
        have hsq : Nat.sqrt X' * Nat.sqrt X' ≤ X' := Nat.sqrt_le X'
        have hX4 : 4 ≤ X' := by
          have h4R : (4 : ℝ) ≤ (X' : ℝ) := by
            have h16 : (16 : ℝ) ≤ (N : ℝ) := by have := c.hc2.hN; exact_mod_cast (show 16 ≤ N by omega)
            have hsq4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hN_pos.le]; linarith only [h16]
            linarith only [hsq4, hX'_ge_sqrtN]
          exact_mod_cast h4R
        by_cases h2 : 2 ≤ Nat.sqrt X'
        · nlinarith
        · omega
      have hlt : smallHi + 1 < 2 ^ (natEnc X').length := lt_of_le_of_lt hle (TapeSubroutines.lt_two_pow_natEnc_length X')
      by_contra hgt; push Not at hgt
      have h2 := Nat.pow_log_le_self 2 (by omega : smallHi + 1 ≠ 0)
      have h3 : 2 ^ (natEnc X').length ≤ 2 ^ Nat.log 2 (smallHi + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hcast : (fuel0 : ℝ) + 1 ≤ ((natEnc X').length : ℝ) + 3 := by dsimp only [fuel0]; exact_mod_cast (by omega : _ ≤ _)
    linarith only [hcast, hlenX', c.hc2.hl1]
  have hSp_mono : dyadicSpaceMax M aStart smallHi X X' P_0 fuel0 ≤
      dyadicSpaceMaxGen (fun y => dyadicStepSpaceBound M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) aStart smallHi X X' P_0 fuel0 := by
    have hgen : ∀ {S1 S2 : ((ℕ × ℕ) × (ℕ × (ℕ × List ℕ))) → ℕ}, (∀ y, S1 y ≤ S2 y) →
        ∀ (f lo b X1 X2 : ℕ) (P1 : List ℕ),
          dyadicSpaceMaxGen S1 lo b X1 X2 P1 f ≤ dyadicSpaceMaxGen S2 lo b X1 X2 P1 f := by
      intro S1 S2 hS f; induction f with
      | zero => intro _ _ _ _ _; simp [dyadicSpaceMaxGen]
      | succ f ihf =>
        intro lo b X1 X2 P1; unfold dyadicSpaceMaxGen; dsimp only
        split_ifs
        · exact hS _
        · exact hS _
        · exact max_le_max (hS _) (ihf _ _ _ _ _)
    exact hgen (fun y => tmDyadicStep_spaceOf_le M y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) fuel0 aStart smallHi X X' P_0
  refine ⟨?_, ?_, ?_, le_trans (by exact_mod_cast hSp_mono) h0.2.2.2⟩
  · have hm1 := mul_le_mul_of_nonneg_right hsum_inv (show 0 ≤ (X' : ℝ) * l2 / l1 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hsum_sq (show 0 ≤ (L : ℝ) * l2 ^ 3 / l1 by positivity)
    have hm3 := mul_le_mul_of_nonneg_right h2_fuel0 (pow_nonneg hl1_pos.le 4)
    have h14_5 : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 5 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [c.hc2.hl1, pow_nonneg hl1_pos.le 4]) (Real.rpow_nonneg hN_pos.le _)
    have hnnA : 0 ≤ (X' : ℝ) * l2 / l1 := by positivity
    have hnnB : 0 ≤ (L : ℝ) * l2 ^ 3 / l1 := by positivity
    have hnnC : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 5 := by positivity
    have hsum_le : (∑ j ∈ Finset.range fuel0, (1 : ℝ) / (2 : ℝ) ^ j) * ((X' : ℝ) * l2 / l1) +
        (∑ j ∈ Finset.range fuel0, ((j : ℝ) + 2) ^ 2 / (2 : ℝ) ^ j) * ((L : ℝ) * l2 ^ 3 / l1) +
        (∑ j ∈ Finset.range fuel0, (2 : ℝ) ^ j) * l1 ^ 4 ≤
        100 * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 3 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 5) := by
      linarith only [hm1, hm2, hm3, h14_5, hnnA, hnnB, hnnC,
        show 16 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 = 16 * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) by ring]
    have hprod := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 10 ^ 20 * Cp * Cm by positivity)
    linarith only [h0.1, hprod,
      show 10 ^ 20 * Cp * Cm * (100 * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 3 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 5)) =
        10 ^ 22 * Cp * Cm * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 3 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 5) by ring]
  · have hm1 := mul_le_mul_of_nonneg_right hsum_lin (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right h2_fuel0 (sq_nonneg l1)
    have h12_3 : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [c.hc2.hl1, sq_nonneg l1]) (Real.rpow_nonneg hN_pos.le _)
    have hnnA : 0 ≤ (L : ℝ) * l2 / l1 := by positivity
    have hnnB : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by positivity
    linarith only [h0.2.1, hm1, hm2, h12_3, hnnA, hnnB,
      show 16 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 = 16 * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2) by ring]
  · have hm1 := mul_le_mul_of_nonneg_right hsum_prod (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
    have hm2 := mul_le_mul hfuel0_le h2_fuel0 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hm3 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg l1)
    have h13_4 : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [c.hc2.hl1, pow_nonneg hl1_pos.le 3]) (Real.rpow_nonneg hN_pos.le _)
    have hnnA : 0 ≤ (L : ℝ) * l2 / l1 := by positivity
    have hnnB : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 := by positivity
    linarith only [h0.2.2.1, hm1, hm3, h13_4, hnnA, hnnB,
      show 5 * l1 * (16 * (N : ℝ) ^ ((1 : ℝ) / 4)) * l1 ^ 2 = 80 * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) by ring]

end Thm1ElimAIrreducible

end PrimeFinTM2.TM2.Main
