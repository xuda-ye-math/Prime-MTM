import PrimeFinTM2.GapEnumeration.AsymptoticsTargetsAndPrecomputationPhases

/-!
# Theorem 2: Overflow Count and Per-Segment Budgets of the Outer Convolutions

Proves the overflow-count bound and the per-segment time and space budgets of the outer shifted
convolutions of `tmEvalCompressedSegment M`; the near-diagonal part is in
`AsymptoticsNearDiagonalH3.lean` and the sums over all segments are in
`AsymptoticsConvolutionOverAllSegments.lean`:

1. **`stage4BadBases` & `evalIntervalNumBad` Markov Bound (`Section 1`)**:
   - `stage4BadBases_length_le_four_mul_witnesses`: instantiates `stage4_overflow_witness_bound`
     at `W2 = 1, X = 0, L = Lbig` so every `j < 2 B₂` survives `filterMap`, yielding
     `(stage4BadBases ...).length ≤ 4 * witnesses.card`.
   - `evalIntervalNumBad_le_witnesses`: under `EvalIntervalPrec`, bounds
     `evalIntervalNumBad ≤ (20 + 8 * 2^e) * #{m ∈ [1, 2n] : 2^R₄ ≤ W₁ τ(m)} + 2 * 2^e + 1`.
2. **Modular Real-Valued Per-Segment Bounds (`Section 2`)**:
   - `Thm2ConvCtx`: clean bundle of real bounds on `p = computeSieveParams N`, `cp`, `cpNear`,
     `TmW`, `TmS1`, `TmS2`, `dyadicMaxLevelMulTime`, `dyadicMaxLevelMulSpace`, and `numBad`.
   - `thm2_mcTimeBudget_le`, `thm2_mcSpaceBudget_le`.
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: `stage4BadBases` & `evalIntervalNumBad` Markov Witness Bound -/

/-- Exact witness bound for `stage4BadBases`: instantiates `stage4_overflow_witness_bound` on an
enclosing window `[0, Lbig)` where every offset `j < 2 * B2` is retained, yielding
`(stage4BadBases ...).length ≤ 4 * witnesses.card`. -/
lemma stage4BadBases_length_le_four_mul_witnesses
    {W1 Q B1 B2 R2 P_f2 R4 P J x0 : ℕ}
    (hW1 : 1 ≤ W1) (hQ : 1 ≤ Q) (hB2 : 1 ≤ B2) (hR4 : 1 ≤ R4)
    (pairs : List (List ℕ × List ℕ))
    (hpairs : ∀ p ∈ pairs,
      (∀ a ∈ p.1, a < P * B2 * (Q * W1)) ∧ (∀ b ∈ p.2, b < P * B2 * (Q * W1)))
    (I_comp E_comp : List ℕ)
    (hIcomp : ∀ r < 2 * Q, ∀ k < J,
      I_comp.getD (r * J + k) 0 =
        ∑ j ∈ Finset.range (2 * B2),
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j * (2 ^ R4) ^ j)
    (hEcomp : ∀ r < 2 * Q, ∀ k < J,
      E_comp.getD (r * J + k) 0 =
        ∑ j ∈ Finset.range (2 * B2),
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j) :
    let W3 := Q * W1
    let witnesses := (Finset.range (2 * P * B2 * W3)).filter
      (fun d => 2 ^ R4 ≤ W1 * multiPairConv pairs d)
    (stage4BadBases W1 Q B2 R4 J x0 I_comp E_comp).length ≤ 4 * witnesses.card := by
  intro W3 witnesses
  set Lbig := x0 + (J * B2 + 2 * B2 + 2) * W3 + W3
  have hW3_pos : 1 ≤ W3 := Nat.mul_pos hQ hW1
  have hlen_eq :
      (stage4FlagsFromCompanion W1 1 Q B2 R4 J 0 Lbig x0 I_comp E_comp).length =
        2 * B2 * (stage4BadBases W1 Q B2 R4 J x0 I_comp E_comp).length := by
    unfold stage4FlagsFromCompanion stage4BadBases
    rw [List.length_flatMap, List.length_flatMap]
    have hmul_sum : ∀ (l : List ℕ) (f g : ℕ → ℕ),
        (∀ x ∈ l, f x = 2 * B2 * g x) → (l.map f).sum = 2 * B2 * (l.map g).sum := by
      intro l f g hfg
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [hfg a List.mem_cons_self, ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))]
        ring
    refine hmul_sum (List.range (2 * Q)) _ _ fun r hr => ?_
    have hr' : r < 2 * Q := List.mem_range.mp hr
    rw [List.length_flatMap, List.length_flatMap]
    refine hmul_sum (List.range J) _ _ fun k hk => ?_
    have hk' : k < J := List.mem_range.mp hk
    dsimp only
    split_ifs with hbad
    · rw [List.length_singleton, mul_one]
      have hfm : ((List.range (2 * B2)).filterMap fun j =>
          let pos := x0 + (k * B2 + j + r / Q) * W3 + (r % Q) * W1
          if 0 ≤ pos ∧ pos < 0 + Lbig then some (pos / 1) else none) =
          (List.range (2 * B2)).map (fun j =>
            (x0 + (k * B2 + j + r / Q) * W3 + (r % Q) * W1) / 1) := by
        have haux : ∀ (ls : List ℕ), (∀ j ∈ ls, j < 2 * B2) →
            (ls.filterMap fun j =>
              let pos := x0 + (k * B2 + j + r / Q) * W3 + (r % Q) * W1
              if 0 ≤ pos ∧ pos < 0 + Lbig then some (pos / 1) else none) =
            ls.map (fun j => (x0 + (k * B2 + j + r / Q) * W3 + (r % Q) * W1) / 1) := by
          intro ls hls
          induction ls with
          | nil => rfl
          | cons j tl ih =>
            have hj : j < 2 * B2 := hls j List.mem_cons_self
            have hpos_lt : x0 + (k * B2 + j + r / Q) * W3 + (r % Q) * W1 < 0 + Lbig := by
              have hrq : r / Q ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
              have hrm : (r % Q) * W1 < W3 := by
                have h1 : r % Q < Q := Nat.mod_lt r hQ
                have h2 : (r % Q + 1) * W1 ≤ Q * W1 := Nat.mul_le_mul_right W1 h1
                have h3 : (r % Q + 1) * W1 = (r % Q) * W1 + W1 := by ring
                dsimp only [W3]; omega
              have hkj : k * B2 + j + r / Q ≤ J * B2 + 2 * B2 + 2 := by
                have hk1 : k * B2 ≤ J * B2 := Nat.mul_le_mul_right B2 (le_of_lt hk')
                omega
              have hmul := Nat.mul_le_mul_right W3 hkj
              dsimp only [Lbig]; omega
            rw [List.filterMap_cons, List.map_cons, ih (fun j' hj' => hls j' (List.mem_cons_of_mem _ hj'))]
            simp only [Nat.zero_le, hpos_lt, and_self, ↓reduceIte]
        exact haux (List.range (2 * B2)) (fun j hj => List.mem_range.mp hj)
      rw [hfm, List.length_map, List.length_range]
    · simp
  have hov := stage4_overflow_witness_bound (W2 := 1) (X := 0) (L := Lbig) (x0 := x0)
    hW1 hQ hB2 hR4 pairs hpairs I_comp E_comp hIcomp hEcomp
  dsimp only at hov
  rw [hlen_eq] at hov
  have h8 : 8 * B2 * witnesses.card = 2 * B2 * (4 * witnesses.card) := by ring
  rw [h8] at hov
  exact Nat.le_of_mul_le_mul_left hov (by omega : 0 < 2 * B2)

private lemma rH1_le_tau_all' (m : ℕ) : PrimeMTM.rH1 m ≤ PrimeMTM.tau m := by
  by_cases ho : Odd m
  · exact PrimeMTM.rH1_le_tau ho
  · have hev : Even m := Nat.not_odd_iff_even.mp ho
    have h0 : PrimeMTM.rH1 m = 0 := by
      unfold PrimeMTM.rH1; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp; rcases hp.1 with ⟨k, hk⟩; rcases hev with ⟨r, hr⟩
      have hsq : p.1 ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
      omega
    rw [h0]; exact Nat.zero_le _

private lemma rH2_le_tau_all' (m : ℕ) : PrimeMTM.rH2 m ≤ PrimeMTM.tau m := by
  by_cases ho : Odd m
  · exact PrimeMTM.rH2_le_tau ho
  · have hev : Even m := Nat.not_odd_iff_even.mp ho
    have h0 : PrimeMTM.rH2 m = 0 := by
      unfold PrimeMTM.rH2; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp; rcases hp.1 with ⟨k, hk⟩; rcases hev with ⟨r, hr⟩
      have hsq : p.1 ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
      omega
    rw [h0]; exact Nat.zero_le _

private lemma rH3_le_tau_all' (m : ℕ) : PrimeMTM.rH3 m ≤ PrimeMTM.tau m := by
  by_cases ho : Odd m
  · exact PrimeMTM.rH3_le_tau ho
  · have hev : Even m := Nat.not_odd_iff_even.mp ho
    have h0 : PrimeMTM.rH3 m = 0 := by
      unfold PrimeMTM.rH3; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp; rcases hp.1 with ⟨k, hk⟩; rcases hev with ⟨r, hr⟩
      have hsq : p.1 ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
      have h4 : 4 * p.2 ^ 2 ≤ p.1 ^ 2 := by nlinarith only [hp.2.1]
      omega
    rw [h0]; exact Nat.zero_le _

private lemma pairConv_overflow_card_le' {pairs : List (List ℕ × List ℕ)} {f : ℕ → ℕ}
    {R W1 R4 x0 N : ℕ}
    (hle : ∀ d, multiPairConv pairs d ≤ f (x0 + d))
    (hdom : ∀ d, 1 ≤ multiPairConv pairs d → 1 ≤ x0 + d ∧ x0 + d ≤ N)
    (htau : ∀ m, f m ≤ PrimeMTM.tau m) :
    ((Finset.range R).filter (fun d => 2 ^ R4 ≤ W1 * multiPairConv pairs d)).card ≤
      ((Finset.Icc 1 N).filter (fun m => 2 ^ R4 ≤ W1 * PrimeMTM.tau m)).card := by
  refine Finset.card_le_card_of_injOn (fun d => x0 + d) ?_ ?_
  · intro d hd
    have hcond : 2 ^ R4 ≤ W1 * multiPairConv pairs d := (Finset.mem_filter.mp hd).2
    have hpos : 1 ≤ multiPairConv pairs d := by
      have h2R : 1 ≤ 2 ^ R4 := Nat.one_le_two_pow
      by_contra h0
      have hz : multiPairConv pairs d = 0 := by omega
      rw [hz, mul_zero] at hcond; omega
    have hrg := hdom d hpos
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨hrg, le_trans hcond (Nat.mul_le_mul_left W1 (le_trans (hle d) (htau (x0 + d))))⟩
  · intro d1 _ d2 _ heq; dsimp only at heq; omega

private lemma mcNumBad_le_witnesses (cp : ConvParams) (x0 A : ℕ) (pairs : List (List ℕ × List ℕ))
    (hpairs : ∀ p ∈ pairs,
      (∀ a ∈ p.1, a < cpP cp * cpB2 cp * cpW3 cp) ∧ (∀ b ∈ p.2, b < cpP cp * cpB2 cp * cpW3 cp))
    (hPrec : MultiConvPrec cp pairs A) :
    mcNumBad cp x0 pairs ≤
      4 * ((Finset.range (2 * cpP cp * cpB2 cp * cpW3 cp)).filter
        (fun d => 2 ^ cpR4 cp ≤ cpW1 cp * multiPairConv pairs d)).card := by
  have h123 := multiConv_stage123_exact cp pairs A hpairs hPrec
  dsimp only at h123
  exact stage4BadBases_length_le_four_mul_witnesses hPrec.hW1 hPrec.hQ hPrec.hB2 hPrec.hR4
    pairs hpairs _ _ (h123.1 (cpB1 cp) le_rfl).2 h123.2.2

/-- **Master `evalIntervalNumBad` Markov Bound:**
Under `EvalIntervalPrec`, the total bad-base count across all 6 stages of `evalCompressedIntervalFn`
is bounded by `(20 + 8 * 2^e) * #{m ∈ [1, 2n] : 2^R₄ ≤ W₁ τ(m)} + 2 * 2^e + 1`. -/
theorem evalIntervalNumBad_le_witnesses
    (cp cpNear : ConvParams) (X L e L2 n A A_near A_sum : ℕ)
    (hP : EvalIntervalPrec cp cpNear X L e L2 n A A_near A_sum) :
    evalIntervalNumBad cp cpNear X L e L2 ≤
      (20 + 8 * 2 ^ e) *
        ((Finset.Icc 1 (2 * n)).filter (fun m => 2 ^ cpR4 cp ≤ cpW1 cp * PrimeMTM.tau m)).card +
      2 * 2 ^ e + 1 := by
  set W1 := cpW1 cp; set Q := cpQ cp; set W3 := cpW3 cp
  set B1 := cpB1 cp; set B2 := cpB2 cp; set R4 := cpR4 cp
  set Wset := (Finset.Icc 1 (2 * n)).filter (fun m => 2 ^ R4 ≤ W1 * PrimeMTM.tau m)
  set jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  set yI := jLimit * L
  have h1 : (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0) ≤ 4 * Wset.card := by
    split_ifs with hLX
    · have hpairs : ∀ p ∈ h12InteriorPairs 4 X L,
          (∀ a ∈ p.1, a < cpP cp * B2 * W3) ∧ (∀ b ∈ p.2, b < cpP cp * B2 * W3) := fun p hp =>
        ⟨fun a ha => lt_of_lt_of_le ((h12InteriorPairs_elem_lt (by decide) p hp).1 a ha).2 hP.h2L_le_cap,
         fun b hb => lt_of_lt_of_le ((h12InteriorPairs_elem_lt (by decide) p hp).2.1 b hb) hP.h2L_le_cap⟩
      refine le_trans (mcNumBad_le_witnesses cp (X - L) A _ hpairs (hP.hPrec_H1Int hLX))
        (Nat.mul_le_mul_left 4 (pairConv_overflow_card_le' (f := PrimeMTM.rH1) (x0 := X - L) (N := 2 * n)
          (fun d => by rw [← rH12_four]; exact (h12InteriorPairs_conv_le (c := 4) (by decide) (by have := hP.hL; omega) hLX).1)
          (fun d hd => by
            have hlt := (h12InteriorPairs_conv_le (c := 4) (by decide) (by have := hP.hL; omega) hLX).2 hd
            have hpos : 1 ≤ X - L + d := by
              by_contra h0; have hz : X - L + d = 0 := by omega
              have hle := (h12InteriorPairs_conv_le (c := 4) (d := d) (by decide) (by have := hP.hL; omega) hLX).1
              rw [hz, rH12_zero] at hle; omega
            exact ⟨hpos, by have := hP.hXL_le_n; omega⟩)
          rH1_le_tau_all'))
    · exact Nat.zero_le _
  have h2 : mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) ≤ 4 * Wset.card := by
    have hpairs : ∀ p ∈ h12BoundaryPair 4 X L,
        (∀ a ∈ p.1, a < cpP cp * B2 * W3) ∧ (∀ b ∈ p.2, b < cpP cp * B2 * W3) := fun p hp =>
      ⟨fun a ha => lt_of_lt_of_le ((h12BoundaryPair_elem_lt (by decide) (by have := hP.hL; omega) p hp).1 a ha) hP.h2L_le_cap,
       fun b hb => lt_of_lt_of_le ((h12BoundaryPair_elem_lt (by decide) (by have := hP.hL; omega) p hp).2.1 b hb) hP.h2L_le_cap⟩
    refine le_trans (mcNumBad_le_witnesses cp ((X / L) * L) A _ hpairs hP.hPrec_H1Bnd)
      (Nat.mul_le_mul_left 4 (pairConv_overflow_card_le' (f := PrimeMTM.rH1) (x0 := (X / L) * L) (N := 2 * n)
        (fun d => by rw [← rH12_four]; exact (h12BoundaryPair_conv_le (c := 4) (by decide) (by have := hP.hL; omega)).1)
        (fun d hd => by
          have hlt := (h12BoundaryPair_conv_le (c := 4) (by decide) (by have := hP.hL; omega)).2 hd
          have hpos : 1 ≤ (X / L) * L + d := by
            by_contra h0; have hz : (X / L) * L + d = 0 := by omega
            have hle := (h12BoundaryPair_conv_le (c := 4) (X := X) (L := L) (d := d) (by decide) (by have := hP.hL; omega)).1
            rw [hz, rH12_zero] at hle; omega
          exact ⟨hpos, by have := hP.hXL_le_n; omega⟩)
        rH1_le_tau_all'))
  have h3 : (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0) ≤ 4 * Wset.card := by
    split_ifs with hLX
    · have hpairs : ∀ p ∈ h12InteriorPairs 2 X L,
          (∀ a ∈ p.1, a < cpP cp * B2 * W3) ∧ (∀ b ∈ p.2, b < cpP cp * B2 * W3) := fun p hp =>
        ⟨fun a ha => lt_of_lt_of_le ((h12InteriorPairs_elem_lt (by decide) p hp).1 a ha).2 hP.h2L_le_cap,
         fun b hb => lt_of_lt_of_le ((h12InteriorPairs_elem_lt (by decide) p hp).2.1 b hb) hP.h2L_le_cap⟩
      refine le_trans (mcNumBad_le_witnesses cp (X - L) A _ hpairs (hP.hPrec_H2Int hLX))
        (Nat.mul_le_mul_left 4 (pairConv_overflow_card_le' (f := PrimeMTM.rH2) (x0 := X - L) (N := 2 * n)
          (fun d => by rw [← rH12_two]; exact (h12InteriorPairs_conv_le (c := 2) (by decide) (by have := hP.hL; omega) hLX).1)
          (fun d hd => by
            have hlt := (h12InteriorPairs_conv_le (c := 2) (by decide) (by have := hP.hL; omega) hLX).2 hd
            have hpos : 1 ≤ X - L + d := by
              by_contra h0; have hz : X - L + d = 0 := by omega
              have hle := (h12InteriorPairs_conv_le (c := 2) (d := d) (by decide) (by have := hP.hL; omega) hLX).1
              rw [hz, rH12_zero] at hle; omega
            exact ⟨hpos, by have := hP.hXL_le_n; omega⟩)
          rH2_le_tau_all'))
    · exact Nat.zero_le _
  have h4 : mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) ≤ 4 * Wset.card := by
    have hpairs : ∀ p ∈ h12BoundaryPair 2 X L,
        (∀ a ∈ p.1, a < cpP cp * B2 * W3) ∧ (∀ b ∈ p.2, b < cpP cp * B2 * W3) := fun p hp =>
      ⟨fun a ha => lt_of_lt_of_le ((h12BoundaryPair_elem_lt (by decide) (by have := hP.hL; omega) p hp).1 a ha) hP.h2L_le_cap,
       fun b hb => lt_of_lt_of_le ((h12BoundaryPair_elem_lt (by decide) (by have := hP.hL; omega) p hp).2.1 b hb) hP.h2L_le_cap⟩
    refine le_trans (mcNumBad_le_witnesses cp ((X / L) * L) A _ hpairs hP.hPrec_H2Bnd)
      (Nat.mul_le_mul_left 4 (pairConv_overflow_card_le' (f := PrimeMTM.rH2) (x0 := (X / L) * L) (N := 2 * n)
        (fun d => by rw [← rH12_two]; exact (h12BoundaryPair_conv_le (c := 2) (by decide) (by have := hP.hL; omega)).1)
        (fun d hd => by
          have hlt := (h12BoundaryPair_conv_le (c := 2) (by decide) (by have := hP.hL; omega)).2 hd
          have hpos : 1 ≤ (X / L) * L + d := by
            by_contra h0; have hz : (X / L) * L + d = 0 := by omega
            have hle := (h12BoundaryPair_conv_le (c := 2) (X := X) (L := L) (d := d) (by decide) (by have := hP.hL; omega)).1
            rw [hz, rH12_zero] at hle; omega
          exact ⟨hpos, by have := hP.hXL_le_n; omega⟩)
        rH2_le_tau_all'))
  have h5 : (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) ≤ 4 * Wset.card := by
    split_ifs with h2LX
    · have hpairs : ∀ p ∈ h3OffDiagPairs X L,
          (∀ a ∈ p.1, a < cpP cp * B2 * W3) ∧ (∀ b ∈ p.2, b < cpP cp * B2 * W3) := fun p hp =>
        ⟨fun a ha => lt_of_lt_of_le ((h3OffDiagPairs_elem_lt hP.hL_ev p hp).1 a ha) hP.h2L_le_cap,
         fun b hb => lt_of_lt_of_le ((h3OffDiagPairs_elem_lt hP.hL_ev p hp).2.1 b hb) hP.h2L_le_cap⟩
      refine le_trans (mcNumBad_le_witnesses cp (X - L / 2) A _ hpairs (hP.hPrec_H3Off h2LX))
        (Nat.mul_le_mul_left 4 (pairConv_overflow_card_le' (f := PrimeMTM.rH3) (x0 := X - L / 2) (N := 2 * n)
          (fun d => (h3OffDiagPairs_conv_le hP.hL hP.hL_ev h2LX).1)
          (fun d hd => by
            have hrg := (h3OffDiagPairs_conv_le hP.hL hP.hL_ev h2LX).2 hd
            exact ⟨hrg.1, by have := hP.hXL_le_n; omega⟩)
          rH3_le_tau_all'))
    · exact Nat.zero_le _
  have h6 : h3NearNumBad cpNear X L yI e L2 ≤ 8 * 2 ^ e * Wset.card := by
    set h := 2 ^ e
    set ω := omegaOfCp cpNear
    set us := h3NearUsFn (((yI, L2), (X, L)), h)
    set vs := h3NearVsFn ((yI, L2), h)
    set s1Out := h3DyadicStage1Fn ((cpNear, (X, (L, yI))), (e, (L2, ω)))
    set alphas := s1Out.1.1
    set uW := s1Out.1.2.1; set vW := s1Out.1.2.2
    set uU := s1Out.2.1; set vU := s1Out.2.2
    have hW1n : 1 ≤ cpW1 cpNear := by rw [hP.hcpNear_W1]; exact hP.hW1
    have hQn : 1 ≤ cpQ cpNear := by rw [hP.hcpNear_Q]; exact hP.hQ
    have hB2n : 1 ≤ cpB2 cpNear := by rw [hP.hcpNear_B2]; exact hP.hB2
    have hR4n : 1 ≤ cpR4 cpNear := by rw [hP.hcpNear_R4]; exact hP.hR4
    have hyI_ev : 2 ∣ yI := dvd_mul_of_dvd_right hP.hL_ev jLimit
    have hL2_ev : 2 ∣ L2 := dvd_trans (dvd_mul_right 2 (cpW3 cpNear)) hP.h2W3L2
    have hus_lt : ∀ σ < h, ∀ a ∈ us.getD σ [], a < cpP cpNear * cpB2 cpNear * cpW3 cpNear := fun σ hσ a ha =>
      hP.hL2_eq ▸ h3NearUs_mem_lt X L yI h L2 σ hσ a ha
    have hvs_lt : ∀ σ' < h, ∀ b ∈ vs.getD σ' [], b < cpP cpNear * cpB2 cpNear * cpW3 cpNear := fun σ' hσ' b hb =>
      hP.hL2_eq ▸ h3NearVs_mem_lt yI h L2 σ' hσ' hyI_ev hL2_ev b hb
    have hallTags_lt : ∀ tl ∈ (dyadicS1HalfBuildFn (((cpNear, (true, true)), (ω, h)), us)).1 ++
        (dyadicS1HalfBuildFn (((cpNear, (true, false)), (ω, h)), us)).1,
        ∀ tag ∈ tl, tag < cpQ cpNear * cpW1 cpNear := by
      intro tl htl tag htag
      rcases List.mem_append.mp htl with ha | hb
      · rcases List.mem_map.mp ha with ⟨s, hs, rfl⟩
        rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
        rcases List.mem_iff_getElem.mp hxs with ⟨σ, hσ, rfl⟩
        have hσ' : σ < h := by rw [← h3NearUsFn_length ((yI, L2), (X, L)) h]; exact hσ
        have hget : us.getD σ [] = us[σ]'hσ := by simp [List.getD_eq_getElem?_getD, hσ]
        exact stage1HalfFastFn_tags_lt cpNear true true ω _ hW1n hQn hB2n hP.hP_near hP.hPJ_near
          (fun x hx => hus_lt σ hσ' x (hget ▸ hx)) tag htag
      · rcases List.mem_map.mp hb with ⟨s, hs, rfl⟩
        rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
        rcases List.mem_iff_getElem.mp hxs with ⟨σ, hσ, rfl⟩
        have hσ' : σ < h := by rw [← h3NearUsFn_length ((yI, L2), (X, L)) h]; exact hσ
        have hget : us.getD σ [] = us[σ]'hσ := by simp [List.getD_eq_getElem?_getD, hσ]
        exact stage1HalfFastFn_tags_lt cpNear true false ω _ hW1n hQn hB2n hP.hP_near hP.hPJ_near
          (fun x hx => hus_lt σ hσ' x (hget ▸ hx)) tag htag
    obtain ⟨hal_pw, hal_lt, hal_all⟩ := dyadicCollectAlphas_spec (cpQ cpNear) (cpW1 cpNear) hQn _ hallTags_lt
    have hal_cov : ∀ (isW : Bool) (σ : ℕ), σ < h →
        ∀ tag ∈ (stage1HalfFastFn ((cpNear, (true, isW)), (ω, us.getD σ []))).1, tag / cpQ cpNear ∈ alphas := by
      intro isW σ hσ tag htag
      have hlt : σ < us.length := by rw [h3NearUsFn_length]; exact hσ
      have hmem : us.getD σ [] ∈ us := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
      refine hal_all _ ?_ tag htag
      cases isW
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, rfl⟩)
    have h123 := dyadic_stage123_exact cpNear e A_near A_sum us vs
      (h3NearUsFn_length _ h) (h3NearVsFn_length _ h)
      hus_lt hvs_lt hP.hus_A hP.hvs_A hP.hus_sum hP.hvs_sum hP.hPrec_H3Near alphas hal_pw hal_lt hal_cov
    dsimp only at h123
    have hchunk_mem_len : ∀ (xs : List NodePairs), xs.length = cpJ cpNear * h →
        ∀ row ∈ chunkExactFast (cpJ cpNear) h xs, row.length = h := by
      intro xs hxs row hrow
      rw [chunkExactFast_eq_chunkExact xs hxs] at hrow
      unfold chunkExact at hrow
      rcases List.mem_map.mp hrow with ⟨k, hk, rfl⟩
      have hk' := List.mem_range.mp hk
      rw [List.length_take, List.length_drop, hxs]
      have : (k + 1) * h ≤ cpJ cpNear * h := Nat.mul_le_mul_right h hk'
      have : k * h + h ≤ cpJ cpNear * h := by linarith
      omega
    have hZW_eq : dyadicStage2FastFn cpNear e (cpB1 cpNear) alphas uW vW =
        dyadicStage2Fn cpNear e (cpB1 cpNear) alphas uW vW :=
      dyadicStage2FastFn_eq cpNear e (cpB1 cpNear) alphas uW vW hP.he
        (hchunk_mem_len _ (matTransposeD_length _ _ _ _)) (hchunk_mem_len _ (matTransposeD_length _ _ _ _))
    have hZU_eq : dyadicStage2FastFn cpNear e (cpB1 cpNear) alphas uU vU =
        dyadicStage2Fn cpNear e (cpB1 cpNear) alphas uU vU :=
      dyadicStage2FastFn_eq cpNear e (cpB1 cpNear) alphas uU vU hP.he
        (hchunk_mem_len _ (matTransposeD_length _ _ _ _)) (hchunk_mem_len _ (matTransposeD_length _ _ _ _))
    have hterm : ∀ w ∈ List.range (2 * h),
        (stage4BadBases (cpW1 cpNear) (cpQ cpNear) (cpB2 cpNear) (cpR4 cpNear) (cpJ cpNear) (x0OfW yI L2 w)
          (stage3Fn ((cpNear, ω), (dyadicStage2FastFn cpNear e (cpB1 cpNear) alphas uW vW).getD w []))
          (stage3Fn ((cpNear, ω), (dyadicStage2FastFn cpNear e (cpB1 cpNear) alphas uU vU).getD w []))).length ≤
          4 * Wset.card := by
      intro w hw
      have hw' : w < 2 * h := List.mem_range.mp hw
      have hpair_lt : ∀ p ∈ dyadicPairsForW h w us vs,
          (∀ a ∈ p.1, a < cpP cpNear * cpB2 cpNear * cpW3 cpNear) ∧
          (∀ b ∈ p.2, b < cpP cpNear * cpB2 cpNear * cpW3 cpNear) := fun p hp => by
        unfold dyadicPairsForW at hp
        rcases List.mem_flatMap.mp hp with ⟨σ, hσ, hp1⟩
        rcases List.mem_filterMap.mp hp1 with ⟨σ', hσ', hp2⟩
        split_ifs at hp2 with hw_eq
        have hp_eq : (us.getD σ [], vs.getD σ' []) = p := Option.some.inj hp2
        rw [← hp_eq]
        have hσ_lt := List.mem_range.mp hσ
        have hσ'_lt := List.mem_range.mp hσ'
        exact ⟨hus_lt σ hσ_lt, hvs_lt σ' (lt_trans hσ'_lt hσ_lt)⟩
      have hbd := stage4BadBases_length_le_four_mul_witnesses (x0 := x0OfW yI L2 w) hW1n hQn hB2n hR4n
        (dyadicPairsForW h w us vs) hpair_lt
        (stage3Fn ((cpNear, ω), (dyadicStage2FastFn cpNear e (cpB1 cpNear) alphas uW vW).getD w []))
        (stage3Fn ((cpNear, ω), (dyadicStage2FastFn cpNear e (cpB1 cpNear) alphas uU vU).getD w []))
        (by rw [hZW_eq]; exact ((h123.1 (cpB1 cpNear) le_rfl).2 w hw').2)
        (by rw [hZU_eq]; exact (h123.2.2 w hw').2)
      dsimp only at hbd
      refine le_trans hbd (Nat.mul_le_mul_left 4 ?_)
      rw [hP.hcpNear_R4, hP.hcpNear_W1]
      refine pairConv_overflow_card_le' (f := PrimeMTM.rH3) (x0 := x0OfW yI L2 w) (N := 2 * n) ?_ ?_ rH3_le_tau_all'
      · intro d
        exact (dyadicPairsForW_le_rH3 (X := X) (L := L) (yI := yI) (h := h) (L2 := L2) (w := w) (d := d) hyI_ev hL2_ev).1
      · intro d hd
        have hlt := (dyadicPairsForW_le_rH3 (X := X) (L := L) (yI := yI) (h := h) (L2 := L2) (w := w) (d := d) hyI_ev hL2_ev).2 hd
        have hpos : 1 ≤ x0OfW yI L2 w + d := by
          by_contra h0; have hz : x0OfW yI L2 w + d = 0 := by omega
          have hle := (dyadicPairsForW_le_rH3 (X := X) (L := L) (yI := yI) (h := h) (L2 := L2) (w := w) (d := d) hyI_ev hL2_ev).1
          rw [hz, rH3_zero] at hle
          change multiPairConv (dyadicPairsForW h w us vs) d ≤ 0 at hle
          omega
        exact ⟨hpos, by have := hP.hXL_le_n; omega⟩
    have hsum_le : ∀ (ls : List ℕ) (f : ℕ → ℕ) (B : ℕ), (∀ x ∈ ls, f x ≤ B) → (ls.map f).sum ≤ ls.length * B := by
      intro ls f B hf
      induction ls with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := hf a List.mem_cons_self
        have := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        omega
    have h6' := hsum_le (List.range (2 * h)) _ (4 * Wset.card) hterm
    rw [List.length_range] at h6'
    have h8 : 2 * h * (4 * Wset.card) = 8 * h * Wset.card := by ring
    exact le_trans h6' (le_of_eq h8)
  unfold evalIntervalNumBad
  dsimp only [yI, jLimit] at h6 ⊢
  have hsum : 4 * Wset.card + 4 * Wset.card + 4 * Wset.card + 4 * Wset.card + 4 * Wset.card +
      8 * 2 ^ e * Wset.card = (20 + 8 * 2 ^ e) * Wset.card := by ring
  linarith only [h1, h2, h3, h4, h5, h6, hsum]

/-! ## Section 2: Per-Segment Real-Valued Bounds for `evalIntervalBT` and `evalIntervalBS` -/

/-- Uniform real-valued context bundling all concrete parameter bounds for Phase 5 (`tmEvalCompressedSegment`)
at a large `N`, so each sub-budget lemma (`mcTimeBudget`, `mcSpaceBudget`, `h3NearBT`, `h3NearBS`)
can be proved cleanly and modularly. -/
structure Thm2ConvCtx
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (N : ℕ) (Cm Mp κ' : ℝ) : Prop where
  hN : 1000 ≤ N
  hl1 : 20000 ≤ log1 (N : ℝ)
  hl2 : 1000 ≤ log2 (N : ℝ)
  hl3 : 200 ≤ log3 (N : ℝ)
  hl2_le_l1 : log2 (N : ℝ) ≤ log1 (N : ℝ)
  hl3_le_l2 : log3 (N : ℝ) ≤ log2 (N : ℝ)
  hCm1 : 1 ≤ Cm
  hMp1 : 1 ≤ Mp
  hMp_ge : (maxPushCount M.tm : ℝ) ≤ Mp
  hκ'_pos : 0 < κ'
  hκ'_le : κ' ≤ 1 / 2
  h150 : (log1 (N : ℝ)) ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4)
  hguard : thm2FastGuard N (computeSieveParams N) = true
  hn_lo : (N : ℝ) < ((computeSieveParams N).n : ℝ)
  hn_hi : ((computeSieveParams N).n : ℝ) ≤ 2 * (N : ℝ)
  hR1_lo : log2 (N : ℝ) / 2 ≤ ((computeSieveParams N).R1 : ℝ)
  hR1_hi : ((computeSieveParams N).R1 : ℝ) ≤ 2 * log2 (N : ℝ)
  hR2_hi : ((computeSieveParams N).R2 : ℝ) ≤ 4 * log2 (N : ℝ)
  hR3_hi : ((computeSieveParams N).R3 : ℝ) ≤ 1000 * log2 (N : ℝ)
  hR4_hi : ((computeSieveParams N).R4 : ℝ) ≤ 1000 * log2 (N : ℝ)
  hB1_hi : ((computeSieveParams N).B1 : ℝ) ≤ 10000 * (log2 (N : ℝ)) ^ 2
  hB2_lo : log1 (N : ℝ) / (50000 * log2 (N : ℝ)) ≤ ((computeSieveParams N).B2 : ℝ)
  hB2_hi : ((computeSieveParams N).B2 : ℝ) ≤ log1 (N : ℝ)
  hW1_lo : log1 (N : ℝ) / 2000 ≤ ((computeSieveParams N).W1 : ℝ)
  hW1_hi : ((computeSieveParams N).W1 : ℝ) ≤ log1 (N : ℝ) / 500
  hW3_lo : Real.exp (20 * log2 (N : ℝ) * log3 (N : ℝ)) ≤ ((computeSieveParams N).W3 : ℝ)
  hW3_hi : ((computeSieveParams N).W3 : ℝ) ≤ Real.exp (45 * log2 (N : ℝ) * log3 (N : ℝ))
  hW3_N : ((computeSieveParams N).W3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16)
  hL1_hi : ((computeSieveParams N).L1 : ℝ) ≤ 4 * (N : ℝ) / log2 (N : ℝ)
  hW_hi : (thm2WorkW (computeSieveParams N) : ℝ) ≤ 4000 * log1 (N : ℝ)
  he_hi : (thm2NearE (computeSieveParams N) : ℝ) ≤ 40 * log2 (N : ℝ)
  h2e_lo : (log1 (N : ℝ) / 2) ^ 10 ≤ ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ)
  h2e_hi : ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) ≤ 8192 * (2 * log1 (N : ℝ)) ^ 10
  hrho3 : ((PrimeMTM.rho (computeSieveParams N).W3 : ℝ) / ((computeSieveParams N).W3 : ℝ)) ≤
    (log1 (N : ℝ)) ^ (-12 : ℤ)
  hB3_hi : (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) ≤ 300 * log1 (N : ℝ)
  hB3_near_hi : (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) ≤ 300 * log1 (N : ℝ)
  hS_hi : (cpS (thm2OuterConvParams (computeSieveParams N)) : ℝ) ≤ 4 * log1 (N : ℝ)
  hS_near_hi : (cpS (thm2NearConvParams (computeSieveParams N)) : ℝ) ≤ 4 * log1 (N : ℝ)
  hJ_hi : (cpJ (thm2OuterConvParams (computeSieveParams N)) : ℝ) ≤
    10 * ((computeSieveParams N).L1 : ℝ) / (((computeSieveParams N).B2 : ℝ) * ((computeSieveParams N).W3 : ℝ)) + 4
  hJ_near_hi : ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) *
      (cpJ (thm2NearConvParams (computeSieveParams N)) : ℝ) ≤
    32 * ((computeSieveParams N).L1 : ℝ) / (((computeSieveParams N).B2 : ℝ) * ((computeSieveParams N).W3 : ℝ)) +
    16 * ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ)
  hL2_hi : (thm2NearL2 (computeSieveParams N) : ℝ) ≤
    8 * ((computeSieveParams N).L1 : ℝ) / ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) +
    4 * ((computeSieveParams N).B2 : ℝ) * ((computeSieveParams N).W3 : ℝ)
  hChMax_hi : (stage2ChCostMax (computeSieveParams N).W1 (computeSieveParams N).B1
    (computeSieveParams N).R2 (computeSieveParams N).irredF2 : ℝ) ≤ 10 ^ 6 * (log1 (N : ℝ)) ^ 2
  hTmW_hi : (mulTimeBound M (6000 * thm2WorkW (computeSieveParams N)) : ℝ) ≤
    10 ^ 9 * Cm * log1 (N : ℝ) * log2 (N : ℝ)
  hTmS2_hi : (mulTimeBound M (2 * (computeSieveParams N).Q * cpB3 (thm2OuterConvParams (computeSieveParams N))) : ℝ) ≤
    10 ^ 5 * Cm * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) *
      log2 (N : ℝ) * log3 (N : ℝ)
  hTmS1_hi : (mulTimeBound M (3 * cpJ (thm2OuterConvParams (computeSieveParams N)) *
      cpB3 (thm2OuterConvParams (computeSieveParams N))) : ℝ) ≤
    20 * Cm * (cpJ (thm2OuterConvParams (computeSieveParams N)) : ℝ) *
      (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ')
  hTmS1_near_hi : (mulTimeBound M (3 * cpJ (thm2NearConvParams (computeSieveParams N)) *
      cpB3 (thm2NearConvParams (computeSieveParams N))) : ℝ) ≤
    20 * Cm * (cpJ (thm2NearConvParams (computeSieveParams N)) : ℝ) *
      (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ')
  hDyMulT_hi : (dyadicMaxLevelMulTime M (computeSieveParams N).Q (thm2NearE (computeSieveParams N))
      (cpB3 (thm2NearConvParams (computeSieveParams N))) : ℝ) ≤
    10 ^ 5 * Cm * ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) *
      (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)
  hDyMulS_hi : (dyadicMaxLevelMulSpace M (computeSieveParams N).Q (thm2NearE (computeSieveParams N))
      (cpB3 (thm2NearConvParams (computeSieveParams N))) : ℝ) ≤
    10 ^ 5 * Cm * Mp * ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) *
      (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)
  hHP_hi : ((genHigherPowerTriples (computeSieveParams N).n).length : ℝ) ≤
    24 * (N : ℝ) ^ ((1 : ℝ) / 2) * log1 (N : ℝ)
  hWset_hi : (((Finset.Icc 1 (2 * (computeSieveParams N).n)).filter
      (fun m => 2 ^ (computeSieveParams N).R4 ≤ (computeSieveParams N).W1 * PrimeMTM.tau m)).card : ℝ) ≤
    (N : ℝ) / (log1 (N : ℝ)) ^ 150

/-- Elementary helper: `2 ^ (natEnc (2 * P)).length ≤ 4 * P` whenever `1 ≤ P`, hence
`cpJ cp ≤ 4 * cpP cp` whenever `1 ≤ cpP cp`. -/
lemma two_pow_max_natEnc_two_mul_le {P : ℕ} (hP : 1 ≤ P) :
    2 ^ max 2 (natEnc (2 * P)).length ≤ 4 * P := by
  by_cases hle : (natEnc (2 * P)).length ≤ 2
  · have hm : max 2 (natEnc (2 * P)).length = 2 := max_eq_left hle
    rw [hm]; omega
  · have hm : max 2 (natEnc (2 * P)).length = (natEnc (2 * P)).length := max_eq_right (by omega)
    rw [hm]
    have h2P : 1 ≤ 2 * P := by omega
    have hb := PrimeFinTM2.NumberTheory.encodeNatBool_length_bounds h2P
    have hlen1 : 1 ≤ (natEnc (2 * P)).length := hb.1
    have hlo : 2 ^ ((natEnc (2 * P)).length - 1) ≤ 2 * P := hb.2.1
    have hrew : 2 ^ (natEnc (2 * P)).length = 2 * 2 ^ ((natEnc (2 * P)).length - 1) := by
      conv_lhs => rw [show (natEnc (2 * P)).length = ((natEnc (2 * P)).length - 1) + 1 by omega, pow_succ, mul_comm]
    omega

/-- Elementary helper: `1 ≤ PrimeMTM.rho U` for every `U : ℕ`. -/
lemma one_le_rho (U : ℕ) : 1 ≤ PrimeMTM.rho U := by
  unfold PrimeMTM.rho
  exact Finset.one_le_prod fun p hp => by
    have hp2 := (Nat.mem_primeFactors.mp hp).1.two_le
    omega

/-- Elementary helper: `PrimeMTM.rho U ≤ U` for every `1 ≤ U`. -/
lemma rho_le_self {U : ℕ} (hU : 1 ≤ U) : PrimeMTM.rho U ≤ U := by
  unfold PrimeMTM.rho
  have h1 : ∏ p ∈ U.primeFactors, (p + 1) / 2 ≤ ∏ p ∈ U.primeFactors, p :=
    Finset.prod_le_prod fun p hp => by
      have hp2 := (Nat.mem_primeFactors.mp hp).1.two_le
      omega
  exact le_trans h1 (Nat.le_of_dvd hU (Nat.prod_primeFactors_dvd U))

lemma computeSieveParams_R4_eq (N : ℕ) :
    (computeSieveParams N).R4 = (3 * cParam + 22) * (computeSieveParams N).R1 := rfl

lemma computeSieveParams_N2hat_le_R1 (N : ℕ) :
    (computeSieveParams N).N2hat ≤ (computeSieveParams N).R1 := le_max_right _ _

lemma computeSieveParams_N1hat_ge_log1 {N : ℕ} (hN : 1 ≤ N) :
    log1 (N : ℝ) ≤ ((computeSieveParams N).N1hat : ℝ) := (approxLog_bounds hN).1

lemma computeSieveParams_N1hat_le_two_log1 {N : ℕ} (hN : 1000 ≤ N) :
    ((computeSieveParams N).N1hat : ℝ) ≤ 2 * log1 (N : ℝ) := by
  have h6 : (6 : ℝ) ≤ log1 (N : ℝ) := by
    have he6 : Real.exp 6 ≤ (N : ℝ) := by
      have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have hpow : (Real.exp 1) ^ 6 ≤ (3 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 6
      rw [← Real.exp_nat_mul] at hpow
      have h6eq : ((6 : ℕ) : ℝ) * 1 = 6 := by norm_num
      rw [h6eq] at hpow
      have hN' : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h729 : (3 : ℝ) ^ 6 ≤ 1000 := by norm_num
      linarith only [hpow, h729, hN']
    calc (6 : ℝ) = Real.log (Real.exp 6) := (Real.log_exp 6).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 6) he6
  have h2 := (approxLog_bounds (x := N) (by omega)).2
  change ((computeSieveParams N).N1hat : ℝ) ≤ 1.0013 * log1 (N : ℝ) + 2 at h2
  linarith only [h6, h2]

lemma computeSieveParams_N2hat_ge_log {N : ℕ} (hN1 : 1 ≤ (computeSieveParams N).N1hat) :
    Real.log ((computeSieveParams N).N1hat : ℝ) ≤ ((computeSieveParams N).N2hat : ℝ) := (approxLog_bounds hN1).1

section ConvAsympIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

/-- Under `Thm2ConvCtx`, a collection of small derived algebraic bounds (`1 / W1`, `1 / B2`, `N^(1/2)`,
`W3`, `L1 / l1`, etc.) used by all four budget lemmas. -/
lemma ctx_derived {M N Cm Mp κ'} (c : Thm2ConvCtx M N Cm Mp κ') :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ); let l3 := log3 (N : ℝ)
    let h := ((2 ^ thm2NearE p : ℕ) : ℝ)
    (0 : ℝ) < (N : ℝ) ∧ 0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧
    (0 : ℝ) < (p.W1 : ℝ) ∧ (0 : ℝ) < (p.Q : ℝ) ∧ (0 : ℝ) < (p.B2 : ℝ) ∧ (0 : ℝ) < (p.W3 : ℝ) ∧
    (0 : ℝ) < h ∧
    (p.Q : ℝ) = (p.W3 : ℝ) / (p.W1 : ℝ) ∧
    (1 : ℝ) / (p.B2 : ℝ) ≤ 50000 * l2 / l1 ∧
    (1 : ℝ) / (p.W1 : ℝ) ≤ 2000 / l1 ∧
    (l1 : ℝ) ^ 20 ≤ (p.W3 : ℝ) ∧
    (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / l1 ^ 150 ∧
    (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) / l1 ^ 150 ∧
    (1 : ℝ) ≤ (N : ℝ) / l1 ^ 150 ∧
    (l1 : ℝ) ^ κ' ≤ l1 ∧
    (p.L1 : ℝ) / l1 ≤ (p.L1 : ℝ) / l1 ^ κ' ∧
    (PrimeMTM.rho p.W1 : ℝ) + 1 ≤ 2 * (PrimeMTM.rho p.W1 : ℝ) ∧
    (PrimeMTM.rho p.W1 : ℝ) ≤ (p.W1 : ℝ) ∧
    (PrimeMTM.rho p.W3 : ℝ) + 1 ≤ 2 * (p.W3 : ℝ) / l1 ^ 12 := by
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set h := ((2 ^ thm2NearE p : ℕ) : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)
  have hl1_pos : 0 < l1 := by linarith [c.hl1]
  have hl2_pos : 0 < l2 := by linarith [c.hl2]
  have hl3_pos : 0 < l3 := by linarith [c.hl3]
  have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
  have hW1_pos : (0 : ℝ) < (p.W1 : ℝ) := by exact_mod_cast hg.2.2.2.1
  have hQ_pos : (0 : ℝ) < (p.Q : ℝ) := by exact_mod_cast hg.2.2.2.2.2.2.1
  have hB2_pos : (0 : ℝ) < (p.B2 : ℝ) := by exact_mod_cast hg.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW3_pos : (0 : ℝ) < (p.W3 : ℝ) := by exact_mod_cast hg.2.2.2.2.2.1
  have hh_pos : (0 : ℝ) < h := by dsimp only [h]; positivity
  have hQ_eq : (p.Q : ℝ) = (p.W3 : ℝ) / (p.W1 : ℝ) := by
    have hmul : p.Q * p.W1 = p.W3 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcast : (p.Q : ℝ) * (p.W1 : ℝ) = (p.W3 : ℝ) := by exact_mod_cast hmul
    rw [eq_div_iff hW1_pos.ne']; exact hcast
  have hB2_inv : (1 : ℝ) / (p.B2 : ℝ) ≤ 50000 * l2 / l1 := by
    rw [div_le_div_iff₀ hB2_pos hl1_pos, one_mul]
    have := (div_le_iff₀ (by positivity : 0 < 50000 * l2)).mp c.hB2_lo
    linarith
  have hW1_inv : (1 : ℝ) / (p.W1 : ℝ) ≤ 2000 / l1 := by
    rw [div_le_div_iff₀ hW1_pos hl1_pos, one_mul]
    linarith [c.hW1_lo]
  have hW3_20 : l1 ^ 20 ≤ (p.W3 : ℝ) := by
    have h1 : l1 ^ 20 = Real.exp (20 * l2) := by
      have : l1 ^ 20 = Real.exp (Real.log (l1 ^ 20)) := (Real.exp_log (by positivity)).symm
      rw [this, Real.log_pow]; dsimp only [l2, log2, l1, log1]; push_cast; ring_nf
    rw [h1]
    refine le_trans (Real.exp_le_exp.mpr ?_) c.hW3_lo
    nlinarith only [c.hl3, c.hl2]
  have hN12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / l1 ^ 150 := by
    rw [le_div_iff₀ (by positivity)]
    calc (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 150
        ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left c.h150 (by positivity)
      _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hN_pos]; norm_num
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hN16 : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) / l1 ^ 150 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) hN12
  have h1_div : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 150 :=
    le_trans (Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 1 / 2)) hN12
  have hl1_k : l1 ^ κ' ≤ l1 := by
    calc l1 ^ κ' ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [c.hl1]) (by linarith [c.hκ'_le])
      _ = l1 := Real.rpow_one _
  have hL1_k : (p.L1 : ℝ) / l1 ≤ (p.L1 : ℝ) / l1 ^ κ' :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hl1_pos _) hl1_k
  have hrho1_1 : (PrimeMTM.rho p.W1 : ℝ) + 1 ≤ 2 * (PrimeMTM.rho p.W1 : ℝ) := by
    have : (1 : ℝ) ≤ (PrimeMTM.rho p.W1 : ℝ) := by exact_mod_cast one_le_rho p.W1
    linarith
  have hrho1_le : (PrimeMTM.rho p.W1 : ℝ) ≤ (p.W1 : ℝ) := by
    exact_mod_cast rho_le_self hg.2.2.2.1
  have hrho3_1 : (PrimeMTM.rho p.W3 : ℝ) + 1 ≤ 2 * (p.W3 : ℝ) / l1 ^ 12 := by
    have h1 : (PrimeMTM.rho p.W3 : ℝ) ≤ (p.W3 : ℝ) / l1 ^ 12 := by
      have ha : (PrimeMTM.rho p.W3 : ℝ) / (p.W3 : ℝ) ≤ l1 ^ (-(12 : ℤ)) := c.hrho3
      rw [show (-(12 : ℤ)) = -((12 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, div_le_iff₀ hW3_pos] at ha
      calc (PrimeMTM.rho p.W3 : ℝ) ≤ (l1 ^ 12)⁻¹ * (p.W3 : ℝ) := ha
        _ = (p.W3 : ℝ) / l1 ^ 12 := by rw [div_eq_inv_mul]
    have h2 : (1 : ℝ) ≤ (p.W3 : ℝ) / l1 ^ 12 := by
      rw [one_le_div (pow_pos hl1_pos 12)]
      exact le_trans (pow_le_pow_right₀ (by linarith [c.hl1]) (by decide : 12 ≤ 20)) hW3_20
    have hrew : 2 * (p.W3 : ℝ) / l1 ^ 12 = 2 * ((p.W3 : ℝ) / l1 ^ 12) := by ring
    linarith only [h1, h2, hrew]
  exact ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, hQ_pos, hB2_pos, hW3_pos, hh_pos,
    hQ_eq, hB2_inv, hW1_inv, hW3_20, hN12, hN16, h1_div, hl1_k, hL1_k, hrho1_1, hrho1_le, hrho3_1⟩

/-- Extract clean named guard inequalities from `thm2FastGuard N p = true` (avoids long `.2` chains). -/
lemma ctx_guard_facts {M N Cm Mp κ'} (c : Thm2ConvCtx M N Cm Mp κ') :
    let p := computeSieveParams N
    2 ^ thm2NearE p ≤ p.n ∧
    thm2NearL2 p ≤ 2 * p.L1 ∧
    2 ^ thm2NearE p * thm2NearL2 p ≤ 16 * p.L1 ∧
    cpJ (thm2OuterConvParams p) ≤ 4 * p.n ∧
    cpJ (thm2NearConvParams p) ≤ 4 * p.n := by
  have hg := (thm2FastGuard_eq_true_iff N (computeSieveParams N)).mp c.hguard
  rcases hg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    he_pow, hL2_le, h2eL2_le, hJ_le, hJn_le, _⟩
  exact ⟨he_pow, hL2_le, h2eL2_le, hJ_le, hJn_le⟩

/-- Helper: `Nat.log 2 x + 2 ≤ 10 * l1` whenever `x ≤ N^4` and `20000 ≤ l1`. -/
lemma natLog2_add_le_four_l1 {N x : ℕ} (hl1 : 20000 ≤ log1 (N : ℝ))
    (hx : (x : ℝ) ≤ (N : ℝ) ^ 4) :
    ((Nat.log 2 x : ℝ) + 2) ≤ 10 * log1 (N : ℝ) := by
  have h1 := natLog2_le_two_mul_log_add (x := x)
  have hN_ge : (10 : ℝ) ≤ (N : ℝ) := by
    have : (1 : ℝ) < log1 (N : ℝ) := by linarith
    have hpos : (0 : ℝ) < (N : ℝ) := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := by
        have : (N : ℝ) ≤ 0 := h0; exact_mod_cast Nat.eq_zero_of_le_zero (by exact_mod_cast h0)
      subst hN0; simp [log1] at this; linarith
    have hexp : Real.exp (log1 (N : ℝ)) = (N : ℝ) := Real.exp_log hpos
    have : Real.exp 10 ≤ Real.exp (log1 (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have h10 : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    linarith
  have hx2 : ((x : ℝ) + 2) ^ 2 ≤ (N : ℝ) ^ 9 := by
    have hN4 : (2 : ℝ) ≤ (N : ℝ) ^ 4 := by
      have : (10 : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hN_ge 4
      linarith
    have hx_2N4 : (x : ℝ) + 2 ≤ 2 * (N : ℝ) ^ 4 := by linarith only [hx, hN4]
    have hsq : ((x : ℝ) + 2) ^ 2 ≤ 4 * (N : ℝ) ^ 8 := by
      have h := pow_le_pow_left₀ (by positivity) hx_2N4 2
      linarith only [h, show (2 * (N : ℝ) ^ 4) ^ 2 = 4 * (N : ℝ) ^ 8 by ring]
    have h49 : 4 * (N : ℝ) ^ 8 ≤ (N : ℝ) ^ 9 := by
      have : (N : ℝ) ^ 9 = (N : ℝ) * (N : ℝ) ^ 8 := by ring
      have hnn : 0 ≤ (N : ℝ) ^ 8 := pow_nonneg (by linarith only [hN_ge]) 8
      nlinarith only [hN_ge, hnn, this]
    linarith only [hsq, h49]
  have hlog : 2 * Real.log ((x : ℝ) + 2) ≤ 9 * log1 (N : ℝ) := by
    have hpos : (0 : ℝ) < ((x : ℝ) + 2) ^ 2 := by positivity
    have h := Real.log_le_log hpos hx2
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have hmon : (Nat.log 2 x : ℝ) ≤ (Nat.log 2 (x + 1) : ℝ) := Nat.cast_le.mpr (Nat.log_mono_right (Nat.le_succ _))
  linarith only [h1, hlog, hmon, hl1]

/-- Helper: `Nat.log 2 (Q + 1) + 4 ≤ 100 * l2 * l3` and `L_out ≤ 100 * l2 * l3` under `Thm2ConvCtx`. -/
lemma ctx_logQ_Lout_le {M N Cm Mp κ'} (c : Thm2ConvCtx M N Cm Mp κ') :
    let p := computeSieveParams N
    let l2 := log2 (N : ℝ); let l3 := log3 (N : ℝ)
    ((Nat.log 2 (p.Q + 1) : ℝ) + 4) ≤ 100 * l2 * l3 ∧
    (((natEnc p.B1).length : ℝ) + ((natEnc p.Q).length : ℝ) + 4) ≤ 100 * l2 * l3 ∧
    ((Nat.log 2 (PrimeMTM.rho p.W1 + 1) : ℝ) + 2) ≤ 4 * l2 := by
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  have hd := ctx_derived c; dsimp only at hd
  rcases hd with ⟨_, hl1_pos, hl2_pos, hl3_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrho1_le, _⟩
  have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
  have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
    have : p.Q ≤ p.W3 := by rw [← hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_mul_of_pos_right p.Q hg.2.2.2.1
    exact_mod_cast this
  have hlogQ : Real.log ((p.Q : ℝ) + 3) ≤ 46 * l2 * l3 := by
    have h1 : (p.Q : ℝ) + 3 ≤ 2 * Real.exp (45 * l2 * l3) := by
      have : (3 : ℝ) ≤ Real.exp (45 * l2 * l3) := by
        have := Real.add_one_le_exp (45 * l2 * l3); nlinarith only [this, c.hl2, c.hl3]
      linarith only [hQ_le_W3, c.hW3_hi, this]
    calc Real.log ((p.Q : ℝ) + 3) ≤ Real.log (2 * Real.exp (45 * l2 * l3)) :=
          Real.log_le_log (by linarith only [Nat.cast_nonneg (α := ℝ) p.Q]) h1
      _ = Real.log 2 + 45 * l2 * l3 := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ 46 * l2 * l3 := by have := Real.log_two_lt_d9; nlinarith only [this, c.hl2, c.hl3]
  have h1 : ((Nat.log 2 (p.Q + 1) : ℝ) + 4) ≤ 100 * l2 * l3 := by
    have ha := natLog2_le_two_mul_log_add (x := p.Q)
    have hlog23 : Real.log ((p.Q : ℝ) + 2) ≤ Real.log ((p.Q : ℝ) + 3) :=
      Real.log_le_log (by linarith only [Nat.cast_nonneg (α := ℝ) p.Q]) (by linarith only [])
    nlinarith only [ha, hlog23, hlogQ, c.hl2, c.hl3]
  have h2 : (((natEnc p.B1).length : ℝ) + ((natEnc p.Q).length : ℝ) + 4) ≤ 100 * l2 * l3 := by
    have hB1_len : ((natEnc p.B1).length : ℝ) ≤ 4 * l2 := by
      have hb := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hg.2.2.2.2.2.2.2.2.2.2.2.1
      have hlogB1 : Real.log (p.B1 : ℝ) ≤ 2 * l2 := by
        have h1' : (p.B1 : ℝ) ≤ Real.exp (2 * l2) := by
          have hl2_div : 100 * l2 ≤ l1 := by
            have h3 : l2 ≤ 3 * l1 ^ ((1 : ℝ) / 3) := by
              have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hl1_pos ((1 : ℝ) / 3))
              rw [Real.log_rpow hl1_pos] at h
              change Real.log l1 ≤ 3 * l1 ^ ((1 : ℝ) / 3); linarith only [h]
            have hcube : (300 * l1 ^ ((1 : ℝ) / 3)) ^ 3 ≤ l1 ^ 3 := by
              have hc : (300 * l1 ^ ((1 : ℝ) / 3)) ^ 3 = 27 * 10 ^ 6 * l1 := by
                rw [mul_pow, ← Real.rpow_natCast (l1 ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hl1_pos.le]
                norm_num; ring
              rw [hc]
              have hsq : (27 * 10 ^ 6 : ℝ) ≤ l1 ^ 2 := by nlinarith only [c.hl1]
              nlinarith only [hsq, hl1_pos]
            have h300 : 300 * l1 ^ ((1 : ℝ) / 3) ≤ l1 := by
              by_contra hlt
              push Not at hlt
              have hsq : l1 ^ 2 < (300 * l1 ^ ((1 : ℝ) / 3)) ^ 2 := by nlinarith only [hlt, hl1_pos]
              have hlt3 : l1 ^ 3 < (300 * l1 ^ ((1 : ℝ) / 3)) ^ 3 := by nlinarith only [hsq, hlt, hl1_pos]
              linarith only [hcube, hlt3]
            linarith only [h3, h300]
          have hB1_sq : (p.B1 : ℝ) ≤ l1 ^ 2 := by nlinarith only [c.hB1_hi, hl2_div, c.hl2, c.hl1]
          have h2' : l1 ^ 2 = Real.exp (2 * l2) := by
            calc l1 ^ 2 = Real.exp (Real.log (l1 ^ 2)) := (Real.exp_log (sq_pos_of_pos hl1_pos)).symm
              _ = Real.exp (2 * l2) := by rw [Real.log_pow]; dsimp only [l2, log2, l1, log1]; norm_num
          linarith only [hB1_sq, h2']
        calc Real.log (p.B1 : ℝ) ≤ Real.log (Real.exp (2 * l2)) :=
              Real.log_le_log (by exact_mod_cast hg.2.2.2.2.2.2.2.2.2.2.2.1) h1'
          _ = 2 * l2 := Real.log_exp _
      have hdiv : Real.log (p.B1 : ℝ) / Real.log 2 ≤ 4 * l2 - 2 := by
        rw [div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
        have := Real.log_two_gt_d9; nlinarith only [hlogB1, this, c.hl2]
      change ((natEnc p.B1).length : ℝ) ≤ _ at hb; linarith only [hb, hdiv]
    have hQ_len : ((natEnc p.Q).length : ℝ) ≤ 92 * l2 * l3 + 2 := by
      have hq := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hg.2.2.2.2.2.2.1
      have hlogQ' : Real.log (p.Q : ℝ) ≤ 46 * l2 * l3 :=
        le_trans (Real.log_le_log (by exact_mod_cast hg.2.2.2.2.2.2.1) (by linarith only [])) hlogQ
      have hdiv : Real.log (p.Q : ℝ) / Real.log 2 ≤ 92 * l2 * l3 := by
        rw [div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
        have := Real.log_two_gt_d9
        have hl23 : 0 ≤ l2 * l3 := mul_nonneg hl2_pos.le hl3_pos.le
        nlinarith only [hlogQ', this, hl23]
      change ((natEnc p.Q).length : ℝ) ≤ _ at hq; linarith only [hq, hdiv]
    nlinarith only [hB1_len, hQ_len, c.hl2, c.hl3]
  have h3 : ((Nat.log 2 (PrimeMTM.rho p.W1 + 1) : ℝ) + 2) ≤ 4 * l2 := by
    have ha := natLog2_le_two_mul_log_add (x := PrimeMTM.rho p.W1)
    have hrho_le : (PrimeMTM.rho p.W1 : ℝ) + 2 ≤ l1 := by
      linarith only [hrho1_le, c.hW1_hi, c.hl1]
    have hlog : Real.log ((PrimeMTM.rho p.W1 : ℝ) + 2) ≤ l2 := by
      dsimp only [l2, log2, l1, log1]
      exact Real.log_le_log (by linarith only [Nat.cast_nonneg (α := ℝ) (PrimeMTM.rho p.W1)]) hrho_le
    linarith only [ha, hlog, c.hl2]
  exact ⟨h1, h2, h3⟩

set_option maxHeartbeats 2400000 in
/-- Master bound on `mcTimeBudget` for any outer pair list with `K ≤ 5 * l2`, `Ntot ≤ 20 * l2 * N^(1/2)`,
and `numBad ≤ 10^10 * (N / l1^140 + l1^10)`. -/
lemma thm2_mcTimeBudget_le
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    (x0 : ℕ) (pairs : List (List ℕ × List ℕ))
    (hK : (pairs.length : ℝ) ≤ 5 * log2 (N : ℝ))
    (hNtot : (((pairs.map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
      20 * log2 (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2))
    (hNB : (mcNumBad (thm2OuterConvParams (computeSieveParams N)) x0 pairs : ℝ) ≤
      10 ^ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 140 + (log1 (N : ℝ)) ^ 10)) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ); let l3 := log3 (N : ℝ)
    (mcTimeBudget M (thm2OuterConvParams p) p.L1 x0 pairs (thm2WorkW p)
      (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) : ℝ) ≤
      10 ^ 32 * Cm * ((p.L1 : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
        (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3) := by
  set p := computeSieveParams N
  set cp := thm2OuterConvParams p
  set W := thm2WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set Tgt := (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3
  have hd := ctx_derived c; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, hQ_pos, hB2_pos, hW3_pos, _,
    hQ_eq, hB2_inv, hW1_inv, hW3_20, hN12, hN16, h1_div, hl1_k, hL1_k, hrho1_1, hrho1_le, hrho3_1⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hl2_ne : l2 ≠ 0 := ne_of_gt hl2_pos
  have hW1_ne : (p.W1 : ℝ) ≠ 0 := ne_of_gt hW1_pos
  have hW3_ne : (p.W3 : ℝ) ≠ 0 := ne_of_gt hW3_pos
  have hB2_ne : (p.B2 : ℝ) ≠ 0 := ne_of_gt hB2_pos
  have hlq := ctx_logQ_Lout_le c; dsimp only at hlq
  have hTgt_nn : 0 ≤ Tgt := by positivity
  have hT3_le : (N : ℝ) / l1 ^ 3 ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by positivity
    linarith
  have hT2_le : (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 := by positivity
    have : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
    linarith
  have hT1_le : (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3 := by positivity
    linarith
  have hPow_to_3 : ∀ d : ℕ, 3 ≤ d → (N : ℝ) / l1 ^ d ≤ (N : ℝ) / l1 ^ 3 := fun d hd =>
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith [c.hl1]) hd)
  -- Useful composite ratios:
  have hJ_W3 : (cpJ cp : ℝ) * (p.W3 : ℝ) ≤ 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right c.hJ_hi hW3_pos.le
    have h2 : (10 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 4) * (p.W3 : ℝ) =
        10 * (p.L1 : ℝ) * (1 / (p.B2 : ℝ)) + 4 * (p.W3 : ℝ) := by field_simp [hW3_ne, hB2_ne]
    rw [h2] at h1
    have h3 : 10 * (p.L1 : ℝ) * (1 / (p.B2 : ℝ)) ≤ 10 * (p.L1 : ℝ) * (50000 * l2 / l1) :=
      mul_le_mul_of_nonneg_left hB2_inv (by positivity)
    linarith only [h1, h3, show 10 * (p.L1 : ℝ) * (50000 * l2 / l1) = 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 by ring]
  have hQJ_le : (p.Q : ℝ) * (cpJ cp : ℝ) ≤ 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ) := by
    have h1 : (p.Q : ℝ) * (cpJ cp : ℝ) = ((cpJ cp : ℝ) * (p.W3 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne]; ring
    rw [h1]
    have h2 := mul_le_mul hJ_W3 hW1_inv (by positivity) (by positivity)
    have h3 : (5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) * (2000 / l1) =
        10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 8000 * (p.W3 : ℝ) / l1 := by field_simp [hl1_ne]; ring
    have h4 : 8000 * (p.W3 : ℝ) / l1 ≤ 4 * (p.W3 : ℝ) := by
      rw [div_le_iff₀ hl1_pos]; nlinarith only [c.hl1, hW3_pos]
    linarith only [h2, h3, h4]
  have hW3_poly : (p.W3 : ℝ) * l1 ^ 15 ≤ (N : ℝ) / l1 ^ 3 := by
    have h1 : (p.W3 : ℝ) * l1 ^ 15 ≤ (N : ℝ) / l1 ^ 150 * l1 ^ 15 :=
      mul_le_mul_of_nonneg_right (le_trans c.hW3_N hN16) (pow_nonneg hl1_pos.le 15)
    have h2 : (N : ℝ) / l1 ^ 150 * l1 ^ 15 = (N : ℝ) / l1 ^ 135 := by field_simp [hl1_ne]
    rw [h2] at h1
    exact le_trans h1 (hPow_to_3 135 (by decide))
  have hL1_le_N : (p.L1 : ℝ) ≤ 2 * (N : ℝ) := by
    have h1 : (p.L1 : ℝ) ≤ 4 * (N : ℝ) / l2 := c.hL1_hi
    have h2 : 4 * (N : ℝ) / l2 ≤ 2 * (N : ℝ) := by rw [div_le_iff₀ hl2_pos]; nlinarith only [c.hl2, hN_pos]
    linarith only [h1, h2]
  -- Cast `mcTimeBudget` (definitionally `mcBT`):
  set K := pairs.length
  set Ntot := (pairs.map fun pr => pr.1.length + pr.2.length).sum
  set numW3 := p.L1 / p.W3; set numW1 := p.L1 / p.W1
  set numBad := mcNumBad cp x0 pairs
  set chMax := stage2ChCostMax p.W1 p.B1 p.R2 p.irredF2
  set L_N := Nat.log 2 (Ntot + 1) + 2
  set L_r1 := Nat.log 2 (ρ1 + 1) + 2
  set L_rJ := Nat.log 2 (cpJ cp + 1) + Nat.log 2 (ρ3 + 1) + 2
  set L_QJ := Nat.log 2 (p.Q + 1) + 4
  set L_fl := Nat.log 2 (2 * p.B2 * numBad + 1) + 2
  set L_out := (natEnc p.B1).length + (natEnc p.Q).length + 4
  set TmS1 := mulTimeBound M (3 * cpJ cp * cpB3 cp)
  set TmS2 := mulTimeBound M (2 * p.Q * cpB3 cp)
  set TmW := mulTimeBound M (6000 * W)
  have hLr1 : (L_r1 : ℝ) ≤ 4 * l2 := by dsimp only [L_r1]; push_cast; exact hlq.2.2
  have hLQJ : (L_QJ : ℝ) ≤ 100 * l2 * l3 := by dsimp only [L_QJ]; push_cast; exact hlq.1
  have hLout : (L_out : ℝ) ≤ 100 * l2 * l3 := by dsimp only [L_out]; push_cast; exact hlq.2.1
  have hK1 : (K : ℝ) + 1 ≤ 6 * l2 := by linarith only [hK, c.hl2]
  have hB11 : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [c.hB1_hi, c.hl2]
  have hnumW1 : (numW1 : ℝ) ≤ 2000 * (p.L1 : ℝ) / l1 := by
    have h1 : (numW1 : ℝ) ≤ (p.L1 : ℝ) / (p.W1 : ℝ) := by
      rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W1
    have h2 : (p.L1 : ℝ) / (p.W1 : ℝ) = (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) := by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg p.L1)
    linarith only [h1, h3, show (p.L1 : ℝ) * (2000 / l1) = 2000 * (p.L1 : ℝ) / l1 by ring]
  have hnumW3 : (numW3 : ℝ) ≤ (p.L1 : ℝ) / (p.W3 : ℝ) := by
    rw [le_div_iff₀ hW3_pos]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W3
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hMp1]
  have hN10 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
  have hLN : (L_N : ℝ) ≤ 10 * l1 := by
    dsimp only [L_N]; push_cast
    refine natLog2_add_le_four_l1 c.hl1 ?_
    have h1 : ((Ntot + 1 : ℕ) : ℝ) ≤ 20 * l2 * (N : ℝ) ^ ((1 : ℝ) / 2) + 1 := by push_cast; linarith only [hNtot]
    have h2 : l2 ≤ (N : ℝ) := by
      have h := Real.add_one_le_exp l1
      have heq : Real.exp l1 = (N : ℝ) := Real.exp_log hN_pos
      have hl21 : l2 ≤ l1 := c.hl2_le_l1
      linarith only [h, heq, hl21]
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have h23 : l2 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) * (N : ℝ) :=
      mul_le_mul h2 h3 (Real.rpow_nonneg hN_pos.le _) hN_pos.le
    have hN2 : 20 * (N : ℝ) * (N : ℝ) + 1 ≤ (N : ℝ) ^ 4 := by
      have hsq : (1000 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hN10]
      nlinarith only [hsq, hN10]
    linarith only [h1, h23, hN2]
  have hLrJ : (L_rJ : ℝ) ≤ 20 * l1 := by
    have hW3_ge1 : 1 ≤ p.W3 := ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.1
    have hJ4n : (cpJ cp : ℝ) + 1 ≤ (N : ℝ) ^ 4 := by
      have hJ4 : (cpJ cp : ℝ) ≤ 4 * (p.n : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.2.2.1
      have hcast : (cpJ cp : ℝ) ≤ 8 * (N : ℝ) := by
        have hn : (p.n : ℝ) ≤ 2 * (N : ℝ) := c.hn_hi
        linarith only [hJ4, hn]
      have hsq : (1000 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hN10]
      have hcb : (1000 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by nlinarith only [hsq, hN10]
      nlinarith only [hcast, hcb, hN10]
    have hR3n : (ρ3 : ℝ) + 1 ≤ (N : ℝ) ^ 4 := by
      have hρW : (ρ3 : ℝ) ≤ (p.W3 : ℝ) := by exact_mod_cast rho_le_self hW3_ge1
      have hWN : (p.W3 : ℝ) ≤ (N : ℝ) := le_trans c.hW3_N (by
        calc (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _)
      have hsq : (1000 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hN10]
      have hcb : (1000 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by nlinarith only [hsq, hN10]
      nlinarith only [hρW, hWN, hcb, hN10]
    have ha := natLog2_add_le_four_l1 c.hl1 (x := cpJ cp + 1) (by push_cast; exact hJ4n)
    have hb := natLog2_add_le_four_l1 c.hl1 (x := ρ3 + 1) (by push_cast; exact hR3n)
    dsimp only [L_rJ]; push_cast; linarith only [ha, hb]
  have hLfl : (L_fl : ℝ) ≤ 10 * l1 := by
    dsimp only [L_fl]; push_cast
    refine natLog2_add_le_four_l1 c.hl1 ?_
    have hnb_N : (numBad : ℝ) ≤ 2 * 10 ^ 10 * (N : ℝ) := by
      have ha : (N : ℝ) / l1 ^ 140 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hl1]))
      have hb : l1 ^ 10 ≤ (N : ℝ) := by
        have h1 : l1 ^ 10 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
        linarith only [h1, h150, h2]
      have hNB' : (numBad : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := hNB
      linarith only [hNB', ha, hb]
    have hl1_N : l1 ≤ (N : ℝ) := by
      have h := Real.add_one_le_exp l1
      have heq : Real.exp l1 = (N : ℝ) := Real.exp_log hN_pos
      linarith only [h, heq]
    have hprod : 2 * (p.B2 : ℝ) * (numBad : ℝ) + 1 ≤ 4 * 10 ^ 10 * (N : ℝ) ^ 2 + 1 := by
      have ha : (p.B2 : ℝ) ≤ (N : ℝ) := le_trans c.hB2_hi hl1_N
      have hb := mul_le_mul ha hnb_N (Nat.cast_nonneg _) hN_pos.le
      nlinarith only [hb]
    have hNbig : (10 ^ 12 : ℝ) ≤ (N : ℝ) := by
      have h20 : (10 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp (10 : ℝ)]
      have hp : (10 : ℝ) ^ 20 ≤ (Real.exp 10) ^ 20 := pow_le_pow_left₀ (by norm_num) h20 20
      rw [← Real.exp_nat_mul] at hp
      have hp' : (10 : ℝ) ^ 20 ≤ Real.exp 200 := by
        have : ((20 : ℕ) : ℝ) * 10 = 200 := by norm_num
        rwa [this] at hp
      have he : Real.exp 200 ≤ Real.exp 20000 := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp 20000 ≤ (N : ℝ) := le_trans (Real.exp_le_exp.mpr c.hl1) (le_of_eq (Real.exp_log hN_pos))
      have h3 : (10 ^ 12 : ℝ) ≤ 10 ^ 20 := by norm_num
      linarith only [h3, hp', he, h2]
    have hNsq : (10 ^ 12 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hNbig]
    have hNcb : (10 ^ 12 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by nlinarith only [hNsq, hNbig]
    have hN4 : 4 * 10 ^ 10 * (N : ℝ) ^ 2 + 1 ≤ (N : ℝ) ^ 4 := by nlinarith only [hNsq, hNcb, hNbig]
    push_cast; linarith only [hprod, hN4]
  -- Bound the 8 summands of `mcTimeBudget`:
  -- Term 1: `(K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ)`
  have hT1 : ((K : ℝ) + 1) * ((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_rJ : ℝ)) ≤
      10 ^ 24 * Cm * ((N : ℝ) / l1 ^ 3) := by
    have hTmS1' : (TmS1 : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 := by
      have ha : l1 ^ (1 - κ') ≤ l1 := by
        calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [c.hl1]) (by linarith only [c.hκ'_pos])
          _ = l1 := Real.rpow_one _
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left c.hB3_hi (by positivity : 0 ≤ 20 * Cm * (cpJ cp : ℝ))) ha (Real.rpow_nonneg hl1_pos.le _) (by positivity)
      have hTm : (TmS1 : ℝ) ≤ 20 * Cm * (cpJ cp : ℝ) * (cpB3 cp : ℝ) * l1 ^ (1 - κ') := c.hTmS1_hi
      linarith only [hTm, hb, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring]
    have hJW : (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_rJ : ℝ) ≤ 3 * 10 ^ 10 * Cm * (cpJ cp : ℝ) * l1 ^ 3 := by
      have hTmW' : (TmW : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 := c.hTmW_hi
      have hW' : (W : ℝ) ≤ 4000 * l1 := c.hW_hi
      have hl21 : l2 ≤ l1 := c.hl2_le_l1
      have ha : (TmW : ℝ) + (W : ℝ) ≤ 1.5 * 10 ^ 9 * Cm * l1 ^ 2 := by
        have hpre : 0 ≤ 10 ^ 9 * Cm * l1 := mul_nonneg (mul_nonneg (by norm_num) hCm_nn) hl1_pos.le
        have h1 : 10 ^ 9 * Cm * l1 * l2 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by nlinarith only [hl21, hpre]
        have h2 : 4000 * l1 ≤ 0.5 * 10 ^ 9 * Cm * l1 ^ 2 := by nlinarith only [c.hCm1, c.hl1]
        linarith only [hTmW', hW', h1, h2]
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (cpJ cp))) hLrJ
        (Nat.cast_nonneg L_rJ)
        (mul_nonneg (Nat.cast_nonneg (cpJ cp)) (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (sq_nonneg l1)))
      linarith only [hb, show (cpJ cp : ℝ) * (1.5 * 10 ^ 9 * Cm * l1 ^ 2) * (20 * l1) = 3 * 10 ^ 10 * Cm * (cpJ cp : ℝ) * l1 ^ 3 by ring]
    have hbr : (TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_rJ : ℝ) ≤ 4 * 10 ^ 10 * Cm * (cpJ cp : ℝ) * l1 ^ 3 := by
      have hl23 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1]
      have h1 : 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 3 :=
        mul_le_mul_of_nonneg_left hl23 (by positivity)
      have h2 : 0 ≤ Cm * (cpJ cp : ℝ) * l1 ^ 3 := by positivity
      linarith only [hTmS1', hJW, h1, h2]
    have hprod : ((K : ℝ) + 1) * ((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_rJ : ℝ)) ≤
        4.8 * 10 ^ 11 * Cm * ((cpJ cp : ℝ) * (p.W3 : ℝ)) * l2 / l1 ^ 9 := by
      have ha := mul_le_mul (mul_le_mul hK1 hrho3_1 (by positivity) (by positivity)) hbr (by positivity) (by positivity)
      have hrew : 6 * l2 * (2 * (p.W3 : ℝ) / l1 ^ 12) * (4 * 10 ^ 10 * Cm * (cpJ cp : ℝ) * l1 ^ 3) =
          4.8 * 10 ^ 11 * Cm * ((cpJ cp : ℝ) * (p.W3 : ℝ)) * l2 / l1 ^ 9 := by field_simp [hl1_ne]; ring
      linarith
    have hJW3' : ((cpJ cp : ℝ) * (p.W3 : ℝ)) * l2 / l1 ^ 9 ≤ 10 ^ 6 * (N : ℝ) / l1 ^ 8 + 4 * (N : ℝ) / l1 ^ 3 := by
      have ha := mul_le_mul_of_nonneg_right hJ_W3 (show 0 ≤ l2 / l1 ^ 9 by positivity)
      have hb : (5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) * (l2 / l1 ^ 9) =
          5 * 10 ^ 5 * (p.L1 : ℝ) * l2 ^ 2 / l1 ^ 10 + 4 * (p.W3 : ℝ) * l2 / l1 ^ 9 := by field_simp [hl1_ne]
      have hc : 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 ^ 2 / l1 ^ 10 ≤ 10 ^ 6 * (N : ℝ) / l1 ^ 8 := by
        have h1 : (p.L1 : ℝ) * l2 ^ 2 ≤ 2 * (N : ℝ) * l1 ^ 2 := by
          have hl2sq : l2 ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 2
          exact mul_le_mul hL1_le_N hl2sq (sq_nonneg l2) (mul_nonneg (by norm_num) hN_pos.le)
        have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5 * 10 ^ 5)) (pow_nonneg hl1_pos.le 10)
        have h3 : 5 * 10 ^ 5 * (2 * (N : ℝ) * l1 ^ 2) / l1 ^ 10 = 10 ^ 6 * (N : ℝ) / l1 ^ 8 := by field_simp [hl1_ne]; ring
        have h4 : 5 * 10 ^ 5 * ((p.L1 : ℝ) * l2 ^ 2) / l1 ^ 10 = 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 ^ 2 / l1 ^ 10 := by ring
        linarith only [h2, h3, h4]
      have hd' : 4 * (p.W3 : ℝ) * l2 / l1 ^ 9 ≤ 4 * (N : ℝ) / l1 ^ 3 := by
        have h1 : (p.W3 : ℝ) * l2 / l1 ^ 9 ≤ (p.W3 : ℝ) * l1 ^ 15 := by
          rw [div_le_iff₀ (pow_pos hl1_pos 9)]
          have h24 : l2 ≤ l1 ^ 24 := le_trans c.hl2_le_l1 (by
            have h := pow_le_pow_right₀ (by linarith only [c.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 24)
            simpa only [pow_one] using h)
          have hmul := mul_le_mul_of_nonneg_left h24 hW3_pos.le
          linarith only [hmul, show (p.W3 : ℝ) * l1 ^ 15 * l1 ^ 9 = (p.W3 : ℝ) * l1 ^ 24 by ring]
        linarith only [h1, hW3_poly,
          show 4 * (p.W3 : ℝ) * l2 / l1 ^ 9 = 4 * ((p.W3 : ℝ) * l2 / l1 ^ 9) by ring,
          show 4 * (N : ℝ) / l1 ^ 3 = 4 * ((N : ℝ) / l1 ^ 3) by ring]
      have hha : ((cpJ cp : ℝ) * (p.W3 : ℝ)) * (l2 / l1 ^ 9) = ((cpJ cp : ℝ) * (p.W3 : ℝ)) * l2 / l1 ^ 9 := by ring
      linarith only [ha, hha, hb, hc, hd']
    have h8to3 : (N : ℝ) / l1 ^ 8 ≤ (N : ℝ) / l1 ^ 3 := hPow_to_3 8 (by decide)
    have hcomb := mul_le_mul_of_nonneg_left hJW3' (mul_nonneg (by norm_num) hCm_nn : 0 ≤ 4.8 * 10 ^ 11 * Cm)
    have hrew2 : 4.8 * 10 ^ 11 * Cm * ((cpJ cp : ℝ) * (p.W3 : ℝ) * l2 / l1 ^ 9) =
        4.8 * 10 ^ 11 * Cm * ((cpJ cp : ℝ) * (p.W3 : ℝ)) * l2 / l1 ^ 9 := by ring
    have hsum1 : 10 ^ 6 * (N : ℝ) / l1 ^ 8 + 4 * (N : ℝ) / l1 ^ 3 ≤ (10 ^ 6 + 4) * ((N : ℝ) / l1 ^ 3) := by
      linarith only [h8to3,
        show 10 ^ 6 * (N : ℝ) / l1 ^ 8 = 10 ^ 6 * ((N : ℝ) / l1 ^ 8) by ring,
        show 4 * (N : ℝ) / l1 ^ 3 = 4 * ((N : ℝ) / l1 ^ 3) by ring]
    have hcomb2 := mul_le_mul_of_nonneg_left hsum1 (mul_nonneg (by norm_num) hCm_nn : 0 ≤ 4.8 * 10 ^ 11 * Cm)
    have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
    linarith only [hprod, hcomb, hrew2, hcomb2, hN3_nn,
      show 4.8 * 10 ^ 11 * Cm * ((10 ^ 6 + 4) * ((N : ℝ) / l1 ^ 3)) = 4.8 * 10 ^ 11 * (10 ^ 6 + 4) * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 24 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 24 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
  -- Term 2: `(Ntot + K + 1) * (L_N * W^2 + TmW)`
  have hT2 : ((Ntot : ℝ) + (K : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ)) ≤
      10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
    have ha : (Ntot : ℝ) + (K : ℝ) + 1 ≤ 26 * l1 * ((N : ℝ) / l1 ^ 150) := by
      have h1 : 20 * l2 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 20 * l1 * ((N : ℝ) / l1 ^ 150) :=
        mul_le_mul (by linarith [c.hl2_le_l1]) hN12 (by positivity) (by positivity)
      have h2 : (K : ℝ) + 1 ≤ 6 * l1 * ((N : ℝ) / l1 ^ 150) := by
        have := mul_le_mul (by linarith [c.hl2_le_l1] : (K : ℝ) + 1 ≤ 6 * l1) h1_div (by positivity) (by positivity)
        linarith
      linarith
    have hb : (L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 ^ 3 := by
      have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
      have h1 := mul_le_mul hLN hW2 (by positivity) (by positivity)
      have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
      have h1cm : (L_N : ℝ) * (W : ℝ) ^ 2 ≤ 1.6 * 10 ^ 8 * Cm * l1 ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left c.hCm1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.6 * 10 ^ 8) hl3_nn)
        linarith only [h1, hm, show 10 * l1 * (16 * 10 ^ 6 * l1 ^ 2) = 1.6 * 10 ^ 8 * l1 ^ 3 by ring,
          show 1.6 * 10 ^ 8 * l1 ^ 3 * Cm = 1.6 * 10 ^ 8 * Cm * l1 ^ 3 by ring]
      have h2 : (TmW : ℝ) ≤ 10 ^ 9 * Cm * l1 ^ 3 := by
        have hl2l1 : l1 * l2 ≤ l1 ^ 3 := by
          have ha' : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
          have hb' : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1]
          linarith only [ha', hb']
        have hm := mul_le_mul_of_nonneg_left hl2l1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hCm_nn)
        linarith only [c.hTmW_hi, hm, show 10 ^ 9 * Cm * (l1 * l2) = 10 ^ 9 * Cm * l1 * l2 by ring]
      have hCml3 : 0 ≤ Cm * l1 ^ 3 := mul_nonneg hCm_nn hl3_nn
      linarith only [h1cm, h2, hCml3]
    have hc := mul_le_mul ha hb (by positivity) (by positivity)
    have hrew : 26 * l1 * ((N : ℝ) / l1 ^ 150) * (2 * 10 ^ 9 * Cm * l1 ^ 3) =
        52 * 10 ^ 9 * Cm * ((N : ℝ) / l1 ^ 146) := by field_simp [hl1_ne]; ring
    have h146 := mul_le_mul_of_nonneg_left (hPow_to_3 146 (by decide)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 52 * 10 ^ 9) hCm_nn)
    have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
    linarith only [hc, hrew, h146, hN3_nn,
      show 52 * 10 ^ 9 * Cm * ((N : ℝ) / l1 ^ 3) = 52 * 10 ^ 9 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
  -- Term 3: `(B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W^2 + chMax) + TmW * L_r1)`
  have hT3 : ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) *
      ((TmS2 : ℝ) + (p.Q : ℝ) * (W : ℝ) * (L_r1 : ℝ) + ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
        (TmW : ℝ) * (L_r1 : ℝ)) ≤
      10 ^ 25 * Cm * Tgt := by
    have hpre : ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * ((ρ1 : ℝ) + 1) ≤ 2 * 10 ^ 5 * l2 ^ 3 * (ρ1 : ℝ) := by
      have ha := mul_le_mul hB11 hK1 (by positivity) (by positivity)
      have hb := mul_le_mul ha hrho1_1 (by positivity) (by positivity)
      have hnn : 0 ≤ l2 ^ 3 * (ρ1 : ℝ) := by positivity
      linarith only [hb, hnn, show 10001 * l2 ^ 2 * (6 * l2) * (2 * (ρ1 : ℝ)) = 120012 * (l2 ^ 3 * (ρ1 : ℝ)) by ring,
        show 2 * 10 ^ 5 * l2 ^ 3 * (ρ1 : ℝ) = 2 * 10 ^ 5 * (l2 ^ 3 * (ρ1 : ℝ)) by ring]
    -- Bound the 4 subterms inside `(...)` individually multiplied by `J * (2 * 10^5 * l2^3 * ρ1)`:
    have hA : (TmS2 : ℝ) + (p.Q : ℝ) * (W : ℝ) * (L_r1 : ℝ) ≤ 4 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3 := by
      have h1 : (TmS2 : ℝ) ≤ 3 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.hB3_hi (show 0 ≤ 10 ^ 5 * Cm * (p.Q : ℝ) by positivity)) (show 0 ≤ l2 * l3 by positivity)
        linarith [c.hTmS2_hi, show 10 ^ 5 * Cm * (p.Q : ℝ) * (300 * l1) * (l2 * l3) = 3 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3 by ring]
      have h2 : (p.Q : ℝ) * (W : ℝ) * (L_r1 : ℝ) ≤ 16000 * Cm * (p.Q : ℝ) * l1 * l2 * l3 := by
        have ha := mul_le_mul (mul_le_mul_of_nonneg_left c.hW_hi hQ_pos.le) hLr1 (by positivity) (by positivity)
        have hcm : (1 : ℝ) ≤ Cm * l3 := by nlinarith only [c.hCm1, c.hl3]
        have hb := mul_le_mul_of_nonneg_left hcm (show 0 ≤ (p.Q : ℝ) * (4000 * l1) * (4 * l2) by positivity)
        linarith only [ha, hb, show (p.Q : ℝ) * (4000 * l1) * (4 * l2) * (Cm * l3) = 16000 * Cm * (p.Q : ℝ) * l1 * l2 * l3 by ring]
      linarith
    have hB : ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) + (TmW : ℝ) * (L_r1 : ℝ) ≤
        4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10 := by
      have hW2c : (W : ℝ) ^ 2 + (chMax : ℝ) ≤ 1.7 * 10 ^ 7 * l1 ^ 2 := by nlinarith only [c.hW_hi, c.hChMax_hi, Nat.cast_nonneg (α := ℝ) W]
      have h1 := mul_le_mul hrho3_1 hW2c (by positivity) (by positivity)
      have h1' : 2 * (p.W3 : ℝ) / l1 ^ 12 * (1.7 * 10 ^ 7 * l1 ^ 2) = 3.4 * 10 ^ 7 * (p.W3 : ℝ) / l1 ^ 10 := by
        field_simp [hl1_ne]; ring
      have h2 : (TmW : ℝ) * (L_r1 : ℝ) ≤ 4 * 10 ^ 9 * Cm * l1 * l2 ^ 2 := by
        have := mul_le_mul c.hTmW_hi hLr1 (by positivity) (by positivity)
        linarith only [this, show 10 ^ 9 * Cm * l1 * l2 * (4 * l2) = 4 * 10 ^ 9 * Cm * l1 * l2 ^ 2 by ring]
      have h3 : 4 * 10 ^ 9 * Cm * l1 * l2 ^ 2 ≤ 10 ^ 6 * Cm * (p.W3 : ℝ) / l1 ^ 10 := by
        rw [le_div_iff₀ (by positivity)]
        have ha : l1 ^ 13 ≤ l1 ^ 20 / 20000 ^ 7 := by
          rw [le_div_iff₀ (by positivity)]
          have : (20000 : ℝ) ^ 7 ≤ l1 ^ 7 := pow_le_pow_left₀ (by norm_num) c.hl1 7
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ l1 ^ 13)
          linarith [show l1 ^ 13 * l1 ^ 7 = l1 ^ 20 by ring]
        have hb : 4 * 10 ^ 9 * l1 * l2 ^ 2 * l1 ^ 10 ≤ 10 ^ 6 * l1 ^ 20 := by
          have hl2l1 : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
          have h13 : l1 * l2 ^ 2 * l1 ^ 10 ≤ l1 ^ 13 := by
            have := mul_le_mul_of_nonneg_left hl2l1 (by positivity : 0 ≤ l1)
            have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ l1 ^ 10)
            linarith [show l1 * l1 ^ 2 * l1 ^ 10 = l1 ^ 13 by ring]
          have hnum : (4 * 10 ^ 9 : ℝ) ≤ 10 ^ 6 * (20000 : ℝ) ^ 7 := by norm_num
          have h7 : (4 * 10 ^ 9 : ℝ) ≤ 10 ^ 6 * l1 ^ 7 := le_trans hnum (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) c.hl1 7) (by positivity))
          have := mul_le_mul h7 h13 (by positivity) (by positivity)
          linarith [show 10 ^ 6 * l1 ^ 7 * l1 ^ 13 = 10 ^ 6 * l1 ^ 20 by ring]
        have hc := mul_le_mul_of_nonneg_left (le_trans hb (mul_le_mul_of_nonneg_left hW3_20 (by positivity))) (show 0 ≤ Cm by positivity)
        linarith
      have hW310_nn : 0 ≤ (p.W3 : ℝ) / l1 ^ 10 := by positivity
      have h1cm : 3.4 * 10 ^ 7 * (p.W3 : ℝ) / l1 ^ 10 ≤ 3.4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10 := by
        have hm := mul_le_mul_of_nonneg_left c.hCm1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.4 * 10 ^ 7) hW310_nn)
        linarith only [hm, show 3.4 * 10 ^ 7 * ((p.W3 : ℝ) / l1 ^ 10) * 1 = 3.4 * 10 ^ 7 * (p.W3 : ℝ) / l1 ^ 10 by ring,
          show 3.4 * 10 ^ 7 * ((p.W3 : ℝ) / l1 ^ 10) * Cm = 3.4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10 by ring]
      have hCmW310 : 0 ≤ Cm * (p.W3 : ℝ) / l1 ^ 10 := by positivity
      linarith only [h1, h1', h1cm, h2, h3, hCmW310,
        show 3.4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10 = 3.4 * 10 ^ 7 * (Cm * (p.W3 : ℝ) / l1 ^ 10) by ring,
        show 10 ^ 6 * Cm * (p.W3 : ℝ) / l1 ^ 10 = 10 ^ 6 * (Cm * (p.W3 : ℝ) / l1 ^ 10) by ring,
        show 4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10 = 4 * 10 ^ 7 * (Cm * (p.W3 : ℝ) / l1 ^ 10) by ring]
    -- Now multiply `2 * 10^5 * l2^3 * ρ1 * J` by `hA` and `hB`:
    have hP1 : (2 * 10 ^ 5 * l2 ^ 3 * (ρ1 : ℝ)) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3) ≤
        5 * 10 ^ 18 * Cm * Tgt := by
      have hrew : (2 * 10 ^ 5 * l2 ^ 3 * (ρ1 : ℝ)) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3) =
          8 * 10 ^ 12 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) * ((cpJ cp : ℝ) * (p.W3 : ℝ)) * l1 * l2 ^ 4 * l3 := by
        rw [hQ_eq]; field_simp [hW1_ne]; ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_W3 (show 0 ≤ 8 * 10 ^ 12 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) by positivity)) (show 0 ≤ l1 * l2 ^ 4 * l3 by positivity)
      have h2 : 8 * 10 ^ 12 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) * (5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) * (l1 * l2 ^ 4 * l3) =
          4 * 10 ^ 18 * Cm * ((p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3) +
          3.2 * 10 ^ 13 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 := by
        field_simp [hl1_ne]; ring
      have h3 : 3.2 * 10 ^ 13 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 ≤
          3.2 * 10 ^ 13 * Cm * ((N : ℝ) / l1 ^ 3) := by
        have hrat : (ρ1 : ℝ) / (p.W1 : ℝ) ≤ 1 := (div_le_one hW1_pos).mpr hrho1_le
        have hpoly : l1 * l2 ^ 4 * l3 ≤ l1 ^ 15 := by
          have ha : l2 ^ 4 ≤ l1 ^ 4 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 4
          have hb : l3 ≤ l1 := le_trans c.hl3_le_l2 c.hl2_le_l1
          have hc : l1 * l2 ^ 4 * l3 ≤ l1 ^ 6 := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left ha hl1_pos.le) hb hl3_pos.le (by positivity)
            linarith [show l1 * l1 ^ 4 * l1 = l1 ^ 6 by ring]
          exact le_trans hc (pow_le_pow_right₀ (by linarith [c.hl1]) (by decide))
        have hd1 : ((ρ1 : ℝ) / (p.W1 : ℝ)) * (p.W3 : ℝ) * (l1 * l2 ^ 4 * l3) ≤ (p.W3 : ℝ) * l1 ^ 15 := by
          calc ((ρ1 : ℝ) / (p.W1 : ℝ)) * (p.W3 : ℝ) * (l1 * l2 ^ 4 * l3)
              ≤ 1 * (p.W3 : ℝ) * l1 ^ 15 := mul_le_mul (mul_le_mul_of_nonneg_right hrat hW3_pos.le) hpoly (by positivity) (by positivity)
            _ = (p.W3 : ℝ) * l1 ^ 15 := by ring
        have := mul_le_mul_of_nonneg_left (le_trans hd1 hW3_poly) (show 0 ≤ 3.2 * 10 ^ 13 * Cm by positivity)
        linarith [show 3.2 * 10 ^ 13 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ) * (p.W3 : ℝ) * (l1 * l2 ^ 4 * l3)) =
          3.2 * 10 ^ 13 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 by ring]
      have hT1m := mul_le_mul_of_nonneg_left hT1_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 18) hCm_nn)
      have hT3m := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.2 * 10 ^ 13) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [h1, h2, h3, hT1m, hT3m, hCmT,
        show 8 * 10 ^ 12 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) * ((cpJ cp : ℝ) * (p.W3 : ℝ)) * (l1 * l2 ^ 4 * l3) =
          8 * 10 ^ 12 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) * ((cpJ cp : ℝ) * (p.W3 : ℝ)) * l1 * l2 ^ 4 * l3 by ring,
        show 4 * 10 ^ 18 * Cm * Tgt = 4 * 10 ^ 18 * (Cm * Tgt) by ring,
        show 3.2 * 10 ^ 13 * Cm * Tgt = 3.2 * 10 ^ 13 * (Cm * Tgt) by ring,
        show 5 * 10 ^ 18 * Cm * Tgt = 5 * 10 ^ 18 * (Cm * Tgt) by ring]
    have hP2 : (2 * 10 ^ 5 * l2 ^ 3 * (ρ1 : ℝ)) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10) ≤
        10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hrew : (2 * 10 ^ 5 * l2 ^ 3 * (ρ1 : ℝ)) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10) =
          8 * 10 ^ 12 * Cm * l2 ^ 3 * (ρ1 : ℝ) * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 10 := by ring
      rw [hrew]
      have hrho_l1 : (ρ1 : ℝ) ≤ l1 := le_trans hrho1_le (by linarith [c.hW1_hi, c.hl1])
      have h1 : l2 ^ 3 * (ρ1 : ℝ) * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 10 ≤
          10 ^ 6 * (N : ℝ) / l1 ^ 6 + 4 * (N : ℝ) / l1 ^ 3 := by
        have ha := mul_le_mul (mul_le_mul_of_nonneg_left hrho_l1 (by positivity : 0 ≤ l2 ^ 3)) hJ_W3 (by positivity) (by positivity)
        have hb := div_le_div_of_nonneg_right ha (show 0 ≤ l1 ^ 10 by positivity)
        have hc : l2 ^ 3 * l1 * (5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) / l1 ^ 10 =
            5 * 10 ^ 5 * (p.L1 : ℝ) * l2 ^ 4 / l1 ^ 10 + 4 * (p.W3 : ℝ) * l2 ^ 3 / l1 ^ 9 := by
          field_simp [hl1_ne]
        have hd1 : 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 ^ 4 / l1 ^ 10 ≤ 10 ^ 6 * (N : ℝ) / l1 ^ 6 := by
          have h4 : l2 ^ 4 ≤ l1 ^ 4 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 4
          have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hL1_le_N h4 (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 5 * 10 ^ 5)) (show 0 ≤ l1 ^ 10 by positivity)
          have hrew' : 5 * 10 ^ 5 * (2 * (N : ℝ) * l1 ^ 4) / l1 ^ 10 = 10 ^ 6 * (N : ℝ) / l1 ^ 6 := by field_simp [hl1_ne]; ring
          linarith only [hm, hrew', show 5 * 10 ^ 5 * ((p.L1 : ℝ) * l2 ^ 4) / l1 ^ 10 = 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 ^ 4 / l1 ^ 10 by ring]
        have hd2 : 4 * (p.W3 : ℝ) * l2 ^ 3 / l1 ^ 9 ≤ 4 * (N : ℝ) / l1 ^ 3 := by
          have h1' : (p.W3 : ℝ) * l2 ^ 3 / l1 ^ 9 ≤ (p.W3 : ℝ) * l1 ^ 15 := by
            rw [div_le_iff₀ (by positivity)]
            have : l2 ^ 3 ≤ l1 ^ 24 := le_trans (pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 3) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
            have := mul_le_mul_of_nonneg_left this hW3_pos.le
            linarith only [this, show (p.W3 : ℝ) * l1 ^ 15 * l1 ^ 9 = (p.W3 : ℝ) * l1 ^ 24 by ring]
          linarith only [h1', hW3_poly,
            show 4 * (p.W3 : ℝ) * l2 ^ 3 / l1 ^ 9 = 4 * ((p.W3 : ℝ) * l2 ^ 3 / l1 ^ 9) by ring,
            show 4 * (N : ℝ) / l1 ^ 3 = 4 * ((N : ℝ) / l1 ^ 3) by ring]
        linarith only [hb, hc, hd1, hd2]
      have h6to3 := hPow_to_3 6 (by decide)
      have h1' : l2 ^ 3 * (ρ1 : ℝ) * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 10 ≤ (10 ^ 6 + 4) * ((N : ℝ) / l1 ^ 3) := by
        linarith only [h1, h6to3, show 10 ^ 6 * (N : ℝ) / l1 ^ 6 = 10 ^ 6 * ((N : ℝ) / l1 ^ 6) by ring,
          show 4 * (N : ℝ) / l1 ^ 3 = 4 * ((N : ℝ) / l1 ^ 3) by ring]
      have hm := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 8 * 10 ^ 12 * Cm by positivity)
      have hrew' : 8 * 10 ^ 12 * Cm * (l2 ^ 3 * (ρ1 : ℝ) * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 10) =
          8 * 10 ^ 12 * Cm * l2 ^ 3 * (ρ1 : ℝ) * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 10 := by ring
      have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [hm, hrew', hN3_nn,
        show 8 * 10 ^ 12 * Cm * ((10 ^ 6 + 4) * ((N : ℝ) / l1 ^ 3)) = 8 * 10 ^ 12 * (10 ^ 6 + 4) * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hfull := mul_le_mul
      (mul_le_mul_of_nonneg_right hpre (Nat.cast_nonneg (cpJ cp)))
      (add_le_add hA hB) (by positivity) (by positivity)
    have hrew_l : ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) =
        ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * ((ρ1 : ℝ) + 1) * (cpJ cp : ℝ) := by ring
    have hrew_r : 2 * 10 ^ 5 * l2 ^ 3 * (ρ1 : ℝ) * (cpJ cp : ℝ) *
        (4 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3 + 4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10) =
        (2 * 10 ^ 5 * l2 ^ 3 * (ρ1 : ℝ)) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3) +
        (2 * 10 ^ 5 * l2 ^ 3 * (ρ1 : ℝ)) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10) := by ring
    rw [hrew_l]
    have hT3m := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 20) hCm_nn)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    linarith only [hfull, hrew_r, hP1, hP2, hT3m, hCmT,
      show 5 * 10 ^ 18 * Cm * Tgt = 5 * 10 ^ 18 * (Cm * Tgt) by ring,
      show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring,
      show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring]
  -- Term 4: `(B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ)`
  have hT4 : ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) ≤
      2 * 10 ^ 25 * Cm * Tgt := by
    have h1 : (TmS1 : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.hB3_hi (show 0 ≤ 20 * Cm * (cpJ cp : ℝ) by positivity)) (Real.rpow_nonneg hl1_pos.le (1 - κ'))
      linarith [c.hTmS1_hi, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 ^ (1 - κ') = 6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') by ring]
    have h2 : (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ) ≤ 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3 := by
      have ha : (TmW : ℝ) + (W : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 * l2 := by
        have h4 : (4000 : ℝ) ≤ 10 ^ 9 * Cm * l2 := by nlinarith only [c.hCm1, c.hl2]
        have hW' : (W : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 := by
          have hm := mul_le_mul_of_nonneg_right h4 hl1_pos.le
          linarith only [c.hW_hi, hm, show 10 ^ 9 * Cm * l2 * l1 = 10 ^ 9 * Cm * l1 * l2 by ring]
        linarith only [c.hTmW_hi, hW']
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (cpJ cp))) hLQJ (by positivity) (by positivity)
      linarith only [hb, show (cpJ cp : ℝ) * (2 * 10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) = 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3 by ring]
    have hQJT1 : ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) ≤
        10 ^ 18 * Cm * Tgt := by
      have hrew : ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) =
          6000 * Cm * ((p.B1 : ℝ) + 1) * ((p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l1 ^ (1 - κ') := by ring
      rw [hrew]
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hB11 (show 0 ≤ 6000 * Cm by positivity)) hQJ_le (by positivity) (by positivity)) (show 0 ≤ l1 * l1 ^ (1 - κ') by positivity)
      have hb : 6000 * Cm * (10001 * l2 ^ 2) * (10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ)) * (l1 * l1 ^ (1 - κ')) =
          60006 * 10 ^ 12 * Cm * ((p.L1 : ℝ) * l2 ^ 3 * (l1 ^ (1 - κ') / l1)) +
          240024 * 10 ^ 3 * Cm * (p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ') := by
        field_simp [hl1_ne]; ring
      have hpow_simp : l1 ^ (1 - κ') / l1 = 1 / l1 ^ κ' := by
        have hl1_p : 0 < l1 := hl1_pos
        rw [Real.rpow_sub hl1_p, Real.rpow_one]; field_simp [hl1_ne, (Real.rpow_pos_of_pos hl1_p κ').ne']
      have hc : (p.L1 : ℝ) * l2 ^ 3 * (l1 ^ (1 - κ') / l1) ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
        rw [hpow_simp, mul_one_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [c.hl2]) (by decide : 3 ≤ 6)) (Nat.cast_nonneg _)) (Real.rpow_nonneg hl1_pos.le _)
      have hd' : (p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ') ≤ (N : ℝ) / l1 ^ 3 := by
        have h1' : l1 ^ (1 - κ') ≤ l1 := by
          calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [c.hl1]) (by linarith [c.hκ'_pos])
            _ = l1 := Real.rpow_one _
        have h2' : l2 ^ 2 * l1 * l1 ^ (1 - κ') ≤ l1 ^ 15 := by
          have : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
          have : l2 ^ 2 * l1 * l1 ^ (1 - κ') ≤ l1 ^ 4 := by
            have := mul_le_mul (mul_le_mul_of_nonneg_right this hl1_pos.le) h1' (Real.rpow_nonneg hl1_pos.le _) (by positivity)
            linarith [show l1 ^ 2 * l1 * l1 = l1 ^ 4 by ring]
          exact le_trans this (pow_le_pow_right₀ (by linarith [c.hl1]) (by decide))
        exact le_trans (by
          have := mul_le_mul_of_nonneg_left h2' hW3_pos.le
          linarith [show (p.W3 : ℝ) * (l2 ^ 2 * l1 * l1 ^ (1 - κ')) = (p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ') by ring]) hW3_poly
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hT2_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 60006 * 10 ^ 12) hCm_nn)
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 240024 * 10 ^ 3) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [ha, hb, hcm, hdm, hCmT,
        show 6000 * Cm * ((p.B1 : ℝ) + 1) * ((p.Q : ℝ) * (cpJ cp : ℝ)) * (l1 * l1 ^ (1 - κ')) =
          6000 * Cm * ((p.B1 : ℝ) + 1) * ((p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l1 ^ (1 - κ') by ring,
        show 240024 * 10 ^ 3 * Cm * ((p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ')) =
          240024 * 10 ^ 3 * Cm * (p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ') by ring,
        show 60006 * 10 ^ 12 * Cm * Tgt = 60006 * 10 ^ 12 * (Cm * Tgt) by ring,
        show 240024 * 10 ^ 3 * Cm * Tgt = 240024 * 10 ^ 3 * (Cm * Tgt) by ring,
        show 10 ^ 18 * Cm * Tgt = 10 ^ 18 * (Cm * Tgt) by ring]
    have hQJT2 : ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) ≤
        10 ^ 25 * Cm * Tgt := by
      have hrew : ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) =
          2 * 10 ^ 11 * Cm * ((p.B1 : ℝ) + 1) * ((p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l2 ^ 2 * l3 := by ring
      rw [hrew]
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hB11 (show 0 ≤ 2 * 10 ^ 11 * Cm by positivity)) hQJ_le (by positivity) (by positivity)) (show 0 ≤ l1 * l2 ^ 2 * l3 by positivity)
      have hb : 2 * 10 ^ 11 * Cm * (10001 * l2 ^ 2) * (10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ)) * (l1 * l2 ^ 2 * l3) =
          20002 * 10 ^ 20 * Cm * ((p.L1 : ℝ) * l2 ^ 5 * l3 / l1) +
          80008 * 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 := by
        field_simp [hl1_ne]; ring
      have hc : (p.L1 : ℝ) * l2 ^ 5 * l3 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
        have hnum : (p.L1 : ℝ) * l2 ^ 5 * l3 ≤ (p.L1 : ℝ) * l2 ^ 6 := by
          have := mul_le_mul_of_nonneg_left c.hl3_le_l2 (show 0 ≤ (p.L1 : ℝ) * l2 ^ 5 by positivity)
          linarith [show (p.L1 : ℝ) * l2 ^ 5 * l2 = (p.L1 : ℝ) * l2 ^ 6 by ring]
        calc (p.L1 : ℝ) * l2 ^ 5 * l3 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 := div_le_div_of_nonneg_right hnum hl1_pos.le
          _ ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl1_pos _) hl1_k
      have hd' : (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 ≤ (N : ℝ) / l1 ^ 3 := by
        have hpoly : l1 * l2 ^ 4 * l3 ≤ l1 ^ 15 := by
          have ha' : l2 ^ 4 ≤ l1 ^ 4 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 4
          have hb' : l3 ≤ l1 := le_trans c.hl3_le_l2 c.hl2_le_l1
          have hc' := mul_le_mul (mul_le_mul_of_nonneg_left ha' hl1_pos.le) hb' hl3_pos.le (by positivity)
          exact le_trans (by linarith [show l1 * l1 ^ 4 * l1 = l1 ^ 6 by ring]) (pow_le_pow_right₀ (by linarith [c.hl1]) (by decide : 6 ≤ 15))
        exact le_trans (by
          have := mul_le_mul_of_nonneg_left hpoly hW3_pos.le
          linarith [show (p.W3 : ℝ) * (l1 * l2 ^ 4 * l3) = (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 by ring]) hW3_poly
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hT2_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20002 * 10 ^ 20) hCm_nn)
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 80008 * 10 ^ 11) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [ha, hb, hcm, hdm, hCmT,
        show 2 * 10 ^ 11 * Cm * ((p.B1 : ℝ) + 1) * ((p.Q : ℝ) * (cpJ cp : ℝ)) * (l1 * l2 ^ 2 * l3) =
          2 * 10 ^ 11 * Cm * ((p.B1 : ℝ) + 1) * ((p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l2 ^ 2 * l3 by ring,
        show 80008 * 10 ^ 11 * Cm * ((p.W3 : ℝ) * l1 * l2 ^ 4 * l3) =
          80008 * 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 by ring,
        show 20002 * 10 ^ 20 * Cm * Tgt = 20002 * 10 ^ 20 * (Cm * Tgt) by ring,
        show 80008 * 10 ^ 11 * Cm * Tgt = 80008 * 10 ^ 11 * (Cm * Tgt) by ring,
        show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring]
    have hsum := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ ((p.B1 : ℝ) + 1) * (p.Q : ℝ) by positivity)
    rw [mul_add] at hsum
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    linarith only [hsum, hQJT1, hQJT2, hCmT,
      show ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) =
        ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (TmS1 : ℝ) + ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * ((cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) by ring,
      show ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') + 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) =
        ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) +
        ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) by ring,
      show 10 ^ 18 * Cm * Tgt = 10 ^ 18 * (Cm * Tgt) by ring,
      show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring,
      show 2 * 10 ^ 25 * Cm * Tgt = 2 * 10 ^ 25 * (Cm * Tgt) by ring]
  -- Term 5: Stage 4 + `B1 * numW1 * L_out` + `numBad` + `(cpS + 1) * W^2`
  have hT5 : ((p.B1 : ℝ) + 1) *
        ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
            (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
          ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
          (W : ℝ) ^ 2) +
      ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) +
      ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
      ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 ≤
      10 ^ 26 * Cm * Tgt := by
    have hB2R4 : (p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ) ≤ 6000 * l1 := by
      have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
      have ha : (p.B2 : ℝ) * (p.R4 : ℝ) ≤ (p.N1hat : ℝ) := by
        exact_mod_cast hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      clear hg
      have hN1h : (p.N1hat : ℝ) ≤ 2 * l1 := computeSieveParams_N1hat_le_two_log1 c.hN
      have hB2' : (p.B2 : ℝ) ≤ l1 := c.hB2_hi
      have hR4' : (p.R4 : ℝ) ≤ 1000 * l2 := c.hR4_hi
      have hW' : (W : ℝ) ≤ 4000 * l1 := c.hW_hi
      have hl21 : l2 ≤ l1 := c.hl2_le_l1
      linarith only [ha, hN1h, hB2', hR4', hW', hl21,
        show (p.B2 : ℝ) * ((p.R4 : ℝ) + 1) = (p.B2 : ℝ) * (p.R4 : ℝ) + (p.B2 : ℝ) by ring]
    have hB2len : (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) ≤ 10 * l1 ^ 2 := by
      have hl : ((natEnc p.B2).length : ℝ) + 1 ≤ 10 * l1 := by
        have hB2_1 : 1 ≤ p.B2 := ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.1
        have hb := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hB2_1
        have hlog : Real.log (p.B2 : ℝ) ≤ l2 := by
          dsimp only [l2, log2, l1, log1]; exact Real.log_le_log (by positivity) c.hB2_hi
        have hdiv : Real.log (p.B2 : ℝ) / Real.log 2 ≤ 2 * l2 := by
          rw [div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
          have hlt2 := Real.log_two_gt_d9
          nlinarith only [hlog, hlt2, c.hl2]
        change ((natEnc p.B2).length : ℝ) ≤ _ at hb
        linarith only [hb, hdiv, c.hl2_le_l1, c.hl1]
      have hB2' : (p.B2 : ℝ) ≤ l1 := c.hB2_hi
      have hm := mul_le_mul hB2' hl (by positivity) hl1_pos.le
      linarith only [hm, show l1 * (10 * l1) = 10 * l1 ^ 2 by ring]
    have hQnumW3 : (p.Q : ℝ) * (numW3 : ℝ) ≤ 2000 * (p.L1 : ℝ) / l1 := by
      have ha := mul_le_mul_of_nonneg_left hnumW3 hQ_pos.le
      have hb : (p.Q : ℝ) * ((p.L1 : ℝ) / (p.W3 : ℝ)) = (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) := by
        rw [hQ_eq]; field_simp [hW1_ne, hW3_ne]; ring
      rw [hb] at ha
      have hc := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg p.L1)
      linarith only [ha, hc, show (p.L1 : ℝ) * (2000 / l1) = 2000 * (p.L1 : ℝ) / l1 by ring]
    have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
      have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
      have : p.Q ≤ p.W3 := by rw [← hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_mul_of_pos_right p.Q hg.2.2.2.1
      exact_mod_cast this
    have hW3_ge1 : (1 : ℝ) ≤ (p.W3 : ℝ) := by
      exact_mod_cast ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.1
    have hinner : (p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
            (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
          ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
          (W : ℝ) ^ 2 ≤
        10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 + (p.W3 : ℝ) * l1 ^ 5) := by
      have ha : (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) ≤
          6 * 10 ^ 12 * (p.L1 : ℝ) * l2 / l1 + 24000 * (p.W3 : ℝ) * l1 := by
        have h1 := mul_le_mul hQJ_le hB2R4 (by positivity) (by positivity)
        have hrew : (10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ)) * (6000 * l1) =
            6 * 10 ^ 12 * (p.L1 : ℝ) * l2 / l1 + 24000 * (p.W3 : ℝ) * l1 := by field_simp [hl1_ne]; ring
        linarith only [h1, hrew]
      have hb : (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) * (L_out : ℝ) ≤
          4 * 10 ^ 14 * (p.L1 : ℝ) * l2 ^ 3 / l1 + 1.6 * 10 ^ 6 * (p.W3 : ℝ) * l1 ^ 3 := by
        have h1 := mul_le_mul (mul_le_mul hQJ_le c.hW_hi (by positivity) (by positivity)) hLout (by positivity) (by positivity)
        have hrew : (10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ)) * (4000 * l1) * (100 * l2 * l3) =
            4 * 10 ^ 14 * ((p.L1 : ℝ) * l2 ^ 2 * l3 / l1) + 1.6 * 10 ^ 6 * ((p.W3 : ℝ) * l1 * l2 * l3) := by
          field_simp [hl1_ne]; ring
        have h2 : (p.L1 : ℝ) * l2 ^ 2 * l3 / l1 ≤ (p.L1 : ℝ) * l2 ^ 3 / l1 :=
          div_le_div_of_nonneg_right (by nlinarith only [c.hl3_le_l2, show 0 ≤ (p.L1 : ℝ) * l2 ^ 2 by positivity]) hl1_pos.le
        have h3 : (p.W3 : ℝ) * l1 * l2 * l3 ≤ (p.W3 : ℝ) * l1 ^ 3 := by
          have : l2 * l3 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl3_le_l2, c.hl2, c.hl3]
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ (p.W3 : ℝ) * l1 by positivity)
          linarith only [this, show (p.W3 : ℝ) * l1 * (l2 * l3) = (p.W3 : ℝ) * l1 * l2 * l3 by ring,
            show (p.W3 : ℝ) * l1 * l1 ^ 2 = (p.W3 : ℝ) * l1 ^ 3 by ring]
        linarith only [h1, hrew, h2, h3,
          show 4 * 10 ^ 14 * ((p.L1 : ℝ) * l2 ^ 3 / l1) = 4 * 10 ^ 14 * (p.L1 : ℝ) * l2 ^ 3 / l1 by ring,
          show 1.6 * 10 ^ 6 * ((p.W3 : ℝ) * l1 ^ 3) = 1.6 * 10 ^ 6 * (p.W3 : ℝ) * l1 ^ 3 by ring]
      have hc : 2 * ((p.Q : ℝ) * (numW3 : ℝ)) * (L_out : ℝ) ≤ 4 * 10 ^ 5 * (p.L1 : ℝ) * l2 ^ 2 / l1 := by
        have h1 := mul_le_mul (by linarith only [hQnumW3, show 2 * (2000 * (p.L1 : ℝ) / l1) = 4000 * (p.L1 : ℝ) / l1 by ring] : 2 * ((p.Q : ℝ) * (numW3 : ℝ)) ≤ 4000 * (p.L1 : ℝ) / l1) hLout (by positivity) (by positivity)
        have h2 : 4000 * (p.L1 : ℝ) / l1 * (100 * l2 * l3) ≤ 4 * 10 ^ 5 * (p.L1 : ℝ) * l2 ^ 2 / l1 := by
          have : l2 * l3 ≤ l2 ^ 2 := by nlinarith only [c.hl3_le_l2, c.hl2]
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * 10 ^ 5 * (p.L1 : ℝ) / l1 by positivity)
          linarith only [this, show 4 * 10 ^ 5 * (p.L1 : ℝ) / l1 * (l2 * l3) = 4000 * (p.L1 : ℝ) / l1 * (100 * l2 * l3) by ring,
                    show 4 * 10 ^ 5 * (p.L1 : ℝ) / l1 * l2 ^ 2 = 4 * 10 ^ 5 * (p.L1 : ℝ) * l2 ^ 2 / l1 by ring]
        linarith only [h1, h2]
      have hd1 : (p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) +
          (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) + (W : ℝ) ^ 2 ≤ 10 ^ 12 * Cm * (p.W3 : ℝ) * l1 ^ 5 := by
        have h1 : (p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) ≤ 110 * (p.W3 : ℝ) * l1 ^ 2 := by
          have : (L_out : ℝ) ≤ 100 * l1 ^ 2 := by nlinarith only [hLout, c.hl2_le_l1, c.hl3_le_l2, c.hl2, c.hl3]
          exact le_trans (mul_le_mul hQ_le_W3 (by linarith only [hB2len, this] : _ ≤ 110 * l1 ^ 2) (by positivity) hW3_pos.le) (by ring_nf; exact le_rfl)
        have h2 : (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) ≤ 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 4 := by
          have ha' := mul_le_mul (mul_le_mul hQ_le_W3 c.hTmW_hi (by positivity) hW3_pos.le) hLout (by positivity) (by positivity)
          have hb' : l1 * l2 * (l2 * l3) ≤ l1 ^ 4 := by
            have : l2 * (l2 * l3) ≤ l1 ^ 3 := by
              have : l2 * l3 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl3_le_l2, c.hl2, c.hl3]
              have := mul_le_mul c.hl2_le_l1 this (by positivity) hl1_pos.le
              linarith only [this, show l1 * l1 ^ 2 = l1 ^ 3 by ring]
            have := mul_le_mul_of_nonneg_left this hl1_pos.le
            linarith only [this, show l1 * l1 ^ 3 = l1 ^ 4 by ring]
          have := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 10 ^ 11 * Cm * (p.W3 : ℝ) by positivity)
          linarith only [ha', this, show 10 ^ 11 * Cm * (p.W3 : ℝ) * (l1 * l2 * (l2 * l3)) = (p.W3 : ℝ) * (10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) by ring]
        have h3 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * (p.W3 : ℝ) * l1 ^ 2 := by
          have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
          have hm := mul_le_mul_of_nonneg_right hW3_ge1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 * 10 ^ 6) (sq_nonneg l1))
          linarith only [hW2, hm, show (p.W3 : ℝ) * (16 * 10 ^ 6 * l1 ^ 2) = 16 * 10 ^ 6 * (p.W3 : ℝ) * l1 ^ 2 by ring]
        have hl25 : l1 ^ 2 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        have hl45 : l1 ^ 4 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        have ha5 : (p.W3 : ℝ) * l1 ^ 2 ≤ (p.W3 : ℝ) * l1 ^ 5 := mul_le_mul_of_nonneg_left hl25 hW3_pos.le
        have hb5 : (p.W3 : ℝ) * l1 ^ 4 ≤ (p.W3 : ℝ) * l1 ^ 5 := mul_le_mul_of_nonneg_left hl45 hW3_pos.le
        have hW35_nn : 0 ≤ (p.W3 : ℝ) * l1 ^ 5 := by positivity
        have hcm1 : (p.W3 : ℝ) * l1 ^ 5 ≤ Cm * ((p.W3 : ℝ) * l1 ^ 5) := le_mul_of_one_le_left hW35_nn c.hCm1
        have hhb5m := mul_le_mul_of_nonneg_left hb5 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 11) hCm_nn)
        have hCmW35 : 0 ≤ Cm * (p.W3 : ℝ) * l1 ^ 5 := by positivity
        linarith only [h1, h2, h3, ha5, hhb5m, hcm1, hCmW35,
          show 10 ^ 11 * Cm * ((p.W3 : ℝ) * l1 ^ 4) = 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 4 by ring,
          show 10 ^ 11 * Cm * ((p.W3 : ℝ) * l1 ^ 5) = 10 ^ 11 * (Cm * (p.W3 : ℝ) * l1 ^ 5) by ring,
          show Cm * ((p.W3 : ℝ) * l1 ^ 5) = Cm * (p.W3 : ℝ) * l1 ^ 5 by ring,
          show 10 ^ 12 * Cm * (p.W3 : ℝ) * l1 ^ 5 = 10 ^ 12 * (Cm * (p.W3 : ℝ) * l1 ^ 5) by ring]
      have hsub1 : (p.L1 : ℝ) * l2 / l1 ≤ (p.L1 : ℝ) * l2 ^ 3 / l1 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by have : l2 ^ 1 ≤ l2 ^ 3 := pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide); simpa only [pow_one] using this) (Nat.cast_nonneg _)) hl1_pos.le
      have hsub2 : (p.L1 : ℝ) * l2 ^ 2 / l1 ≤ (p.L1 : ℝ) * l2 ^ 3 / l1 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide : 2 ≤ 3)) (Nat.cast_nonneg _)) hl1_pos.le
      have hsub3 : (p.W3 : ℝ) * l1 ≤ (p.W3 : ℝ) * l1 ^ 5 :=
        mul_le_mul_of_nonneg_left (by have : l1 ^ 1 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide); simpa using this) hW3_pos.le
      have hsub4 : (p.W3 : ℝ) * l1 ^ 3 ≤ (p.W3 : ℝ) * l1 ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)) hW3_pos.le
      have hrew : (p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
              (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
            ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
            (W : ℝ) ^ 2 =
          (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
          (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) * (L_out : ℝ) +
          2 * ((p.Q : ℝ) * (numW3 : ℝ)) * (L_out : ℝ) +
          ((p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) +
            (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) + (W : ℝ) ^ 2) := by ring
      have hL1_cm : (p.L1 : ℝ) * l2 ^ 3 / l1 ≤ Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1) := le_mul_of_one_le_left (by positivity) c.hCm1
      have hW3_cm : (p.W3 : ℝ) * l1 ^ 5 ≤ Cm * ((p.W3 : ℝ) * l1 ^ 5) := le_mul_of_one_le_left (by positivity) c.hCm1
      have hL1_nn : 0 ≤ Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1) := by positivity
      have hW3_nn : 0 ≤ Cm * ((p.W3 : ℝ) * l1 ^ 5) := by positivity
      rw [hrew]
      linarith only [ha, hb, hc, hd1, hsub1, hsub2, hsub3, hsub4, hL1_cm, hW3_cm, hL1_nn, hW3_nn,
        show 6 * 10 ^ 12 * (p.L1 : ℝ) * l2 / l1 = 6 * 10 ^ 12 * ((p.L1 : ℝ) * l2 / l1) by ring,
        show 4 * 10 ^ 14 * (p.L1 : ℝ) * l2 ^ 3 / l1 = 4 * 10 ^ 14 * ((p.L1 : ℝ) * l2 ^ 3 / l1) by ring,
        show 4 * 10 ^ 5 * (p.L1 : ℝ) * l2 ^ 2 / l1 = 4 * 10 ^ 5 * ((p.L1 : ℝ) * l2 ^ 2 / l1) by ring,
        show 24000 * (p.W3 : ℝ) * l1 = 24000 * ((p.W3 : ℝ) * l1) by ring,
        show 1.6 * 10 ^ 6 * (p.W3 : ℝ) * l1 ^ 3 = 1.6 * 10 ^ 6 * ((p.W3 : ℝ) * l1 ^ 3) by ring,
        show 10 ^ 12 * Cm * (p.W3 : ℝ) * l1 ^ 5 = 10 ^ 12 * (Cm * ((p.W3 : ℝ) * l1 ^ 5)) by ring,
        show 10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 + (p.W3 : ℝ) * l1 ^ 5) =
          10 ^ 16 * (Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1)) + 10 ^ 16 * (Cm * ((p.W3 : ℝ) * l1 ^ 5)) by ring]
    have hP5a : ((p.B1 : ℝ) + 1) * (10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 + (p.W3 : ℝ) * l1 ^ 5)) ≤
        3 * 10 ^ 20 * Cm * Tgt := by
      have h1 := mul_le_mul_of_nonneg_right hB11 (show 0 ≤ 10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 + (p.W3 : ℝ) * l1 ^ 5) by positivity)
      have hrew : 10001 * l2 ^ 2 * (10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 + (p.W3 : ℝ) * l1 ^ 5)) =
          10001 * 10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 5 / l1) + 10001 * 10 ^ 16 * Cm * ((p.W3 : ℝ) * l2 ^ 2 * l1 ^ 5) := by ring
      have hb : (p.L1 : ℝ) * l2 ^ 5 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
        calc (p.L1 : ℝ) * l2 ^ 5 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide : 5 ≤ 6)) (Nat.cast_nonneg _)) hl1_pos.le
          _ ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl1_pos _) hl1_k
      have hc : (p.W3 : ℝ) * l2 ^ 2 * l1 ^ 5 ≤ (N : ℝ) / l1 ^ 3 := by
        have : l2 ^ 2 * l1 ^ 5 ≤ l1 ^ 15 := by
          have : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
          have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ l1 ^ 5)
          exact le_trans (by linarith only [this, show l1 ^ 2 * l1 ^ 5 = l1 ^ 7 by ring]) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 7 ≤ 15))
        exact le_trans (by have := mul_le_mul_of_nonneg_left this hW3_pos.le; linarith only [this, show (p.W3 : ℝ) * (l2 ^ 2 * l1 ^ 5) = (p.W3 : ℝ) * l2 ^ 2 * l1 ^ 5 by ring]) hW3_poly
      have hbm := mul_le_mul_of_nonneg_left (le_trans hb hT2_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10001 * 10 ^ 16) hCm_nn)
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10001 * 10 ^ 16) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [h1, hrew, hbm, hcm, hCmT,
        show 10001 * 10 ^ 16 * Cm * Tgt = 10001 * 10 ^ 16 * (Cm * Tgt) by ring,
        show 3 * 10 ^ 20 * Cm * Tgt = 3 * 10 ^ 20 * (Cm * Tgt) by ring]
    have hP5b : ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) ≤ 10 ^ 16 * Cm * Tgt := by
      have ha : (p.B1 : ℝ) * (numW1 : ℝ) ≤ 2 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 := by
        have := mul_le_mul c.hB1_hi hnumW1 (by positivity) (by positivity)
        linarith only [this, show 10000 * l2 ^ 2 * (2000 * (p.L1 : ℝ) / l1) = 2 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 by ring]
      have hb := mul_le_mul (add_le_add ha c.hTmW_hi) hLout (by positivity) (by positivity)
      have hrew : (2 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 + 10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) =
          2 * 10 ^ 9 * ((p.L1 : ℝ) * l2 ^ 3 * l3 / l1) + 10 ^ 11 * Cm * (l1 * l2 ^ 2 * l3) := by ring
      have hc : (p.L1 : ℝ) * l2 ^ 3 * l3 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
        have h1 : l2 ^ 3 * l3 ≤ l2 ^ 6 := by
          have : l2 ^ 3 * l3 ≤ l2 ^ 4 := by nlinarith only [c.hl3_le_l2, show 0 ≤ l2 ^ 3 by positivity]
          exact le_trans this (pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide : 4 ≤ 6))
        calc (p.L1 : ℝ) * l2 ^ 3 * l3 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 :=
              div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p.L1); linarith only [this, show (p.L1 : ℝ) * (l2 ^ 3 * l3) = (p.L1 : ℝ) * l2 ^ 3 * l3 by ring]) hl1_pos.le
          _ ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl1_pos _) hl1_k
      have hd' : l1 * l2 ^ 2 * l3 ≤ (N : ℝ) / l1 ^ 3 := by
        have h1 : l1 * l2 ^ 2 * l3 ≤ l1 ^ 4 := by
          have h23 : l2 ^ 2 * l3 ≤ l1 ^ 3 := by
            have hl2sq : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
            have hm := mul_le_mul hl2sq (le_trans c.hl3_le_l2 c.hl2_le_l1) hl3_pos.le (sq_nonneg l1)
            linarith only [hm, show l1 ^ 2 * l1 = l1 ^ 3 by ring]
          have hm := mul_le_mul_of_nonneg_left h23 hl1_pos.le
          linarith only [hm, show l1 * (l2 ^ 2 * l3) = l1 * l2 ^ 2 * l3 by ring, show l1 * l1 ^ 3 = l1 ^ 4 by ring]
        have h2 : l1 ^ 4 ≤ (N : ℝ) / l1 ^ 3 := by
          rw [le_div_iff₀ (by positivity)]
          have : l1 ^ 4 * l1 ^ 3 ≤ l1 ^ 150 := by
            rw [show l1 ^ 4 * l1 ^ 3 = l1 ^ 7 by ring]; exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          linarith only [this, c.h150, hN4]
        linarith only [h1, h2]
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hT2_le) (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 9)
      have hcm2 : 2 * 10 ^ 9 * Tgt ≤ 2 * 10 ^ 9 * Cm * Tgt := by
        have hm := mul_le_mul_of_nonneg_left c.hCm1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 9) hTgt_nn)
        linarith only [hm, show 2 * 10 ^ 9 * Tgt * Cm = 2 * 10 ^ 9 * Cm * Tgt by ring]
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 11) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [hb, hrew, hcm, hcm2, hdm, hCmT,
        show 2 * 10 ^ 9 * Cm * Tgt = 2 * 10 ^ 9 * (Cm * Tgt) by ring,
        show 10 ^ 11 * Cm * Tgt = 10 ^ 11 * (Cm * Tgt) by ring,
        show 10 ^ 16 * Cm * Tgt = 10 ^ 16 * (Cm * Tgt) by ring]
    have hP5c : ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
        ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have ha : (numBad : ℝ) + 1 ≤ 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hl1])
        have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
        linarith only [hNB, h1l, hN140]
      have hb : ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) ≤ 4 * 10 ^ 7 * l1 ^ 3 := by
        have h1 : (p.B2 : ℝ) + 1 ≤ 2 * l1 := by linarith only [c.hB2_hi, c.hl1]
        have h2 : (W : ℝ) + (L_fl : ℝ) ≤ 4010 * l1 := by linarith only [c.hW_hi, hLfl]
        have h3 := mul_le_mul (mul_le_mul h1 c.hW_hi (by positivity) (by positivity)) h2 (by positivity) (by positivity)
        have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
        linarith only [h3, hl3_nn, show 2 * l1 * (4000 * l1) * (4010 * l1) = 3208 * 10 ^ 4 * l1 ^ 3 by ring]
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      have hrew : 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (4 * 10 ^ 7 * l1 ^ 3) =
          8 * 10 ^ 17 * ((N : ℝ) / l1 ^ 137 + l1 ^ 13) := by field_simp [hl1_ne]; ring
      have h13 : l1 ^ 13 ≤ (N : ℝ) / l1 ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have : l1 ^ 13 * l1 ^ 3 ≤ l1 ^ 150 := by
          rw [show l1 ^ 13 * l1 ^ 3 = l1 ^ 16 by ring]; exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [this, c.h150, hN4]
      have h137 := hPow_to_3 137 (by decide)
      have hd' : ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 10 ^ 8 * ((N : ℝ) / l1 ^ 3) := by
        have h1 : (cpS cp : ℝ) + 1 ≤ 5 * l1 := by linarith only [c.hS_hi, c.hl1]
        have h2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h4 : l1 ^ 3 ≤ l1 ^ 13 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
        linarith only [h3, h4, h13, hN3_nn, show 5 * l1 * (16 * 10 ^ 6 * l1 ^ 2) = 8 * 10 ^ 7 * l1 ^ 3 by ring]
      have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left hN3_nn c.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn hN3_nn
      linarith only [hc, hrew, h13, h137, hd', hN3_cm, hCmN3,
        show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have h5a := mul_le_mul_of_nonneg_left hinner (show 0 ≤ (p.B1 : ℝ) + 1 by positivity)
    have hT3m := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 20) hCm_nn)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    linarith only [h5a, hP5a, hP5b, hP5c, hT3m, hCmT,
      show 3 * 10 ^ 20 * Cm * Tgt = 3 * 10 ^ 20 * (Cm * Tgt) by ring,
      show 10 ^ 16 * Cm * Tgt = 10 ^ 16 * (Cm * Tgt) by ring,
      show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring,
      show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring]
  -- Combine all 5 groups!
  have hcast : (mcTimeBudget M cp p.L1 x0 pairs W ρ1 ρ3 : ℝ) =
      ((K : ℝ) + 1) * ((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_rJ : ℝ)) +
      ((Ntot : ℝ) + (K : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ)) +
      ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) *
        ((TmS2 : ℝ) + (p.Q : ℝ) * (W : ℝ) * (L_r1 : ℝ) + ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
          (TmW : ℝ) * (L_r1 : ℝ)) +
      ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) +
      (((p.B1 : ℝ) + 1) *
          ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
              (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
            ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
            (W : ℝ) ^ 2) +
        ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) +
        ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
        ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2) := by
    unfold mcTimeBudget
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpQ : cpQ cp = p.Q := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    have hcpR2 : cpR2 cp = p.R2 := rfl
    have hcpPf2 : cpPf2 cp = p.irredF2 := rfl
    have hcpR4 : cpR4 cp = p.R4 := rfl
    have hcpW3 : cpW3 cp = p.W3 := ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [K, Ntot, numW3, numW1, numBad, mcNumBad, chMax, L_N, L_r1, L_rJ, L_QJ, L_fl, L_out, TmS1, TmS2, TmW]
    rw [hcpW1, hcpQ, hcpB1, hcpB2, hcpR2, hcpPf2, hcpR4, hcpW3]
    push_cast; ring
  dsimp only; rw [hcast]
  change _ ≤ 10 ^ 32 * Cm * Tgt
  have hT3m := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 24 + 10 ^ 20) hCm_nn)
  have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
  linarith only [hT1, hT2, hT3, hT4, hT5, hT3m, hCmT,
    show 10 ^ 24 * Cm * ((N : ℝ) / l1 ^ 3) + 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = (10 ^ 24 + 10 ^ 20) * Cm * ((N : ℝ) / l1 ^ 3) by ring,
    show (10 ^ 24 + 10 ^ 20) * Cm * Tgt = (10 ^ 24 + 10 ^ 20) * (Cm * Tgt) by ring,
    show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring,
    show 2 * 10 ^ 25 * Cm * Tgt = 2 * 10 ^ 25 * (Cm * Tgt) by ring,
    show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring,
    show 10 ^ 32 * Cm * Tgt = 10 ^ 32 * (Cm * Tgt) by ring]

set_option maxHeartbeats 1200000 in
/-- Master bound on `mcSpaceBudget` for any outer pair list. -/
lemma thm2_mcSpaceBudget_le
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    (x0 : ℕ) (pairs : List (List ℕ × List ℕ))
    (hK : (pairs.length : ℝ) ≤ 5 * log2 (N : ℝ))
    (hNtot : (((pairs.map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
      20 * log2 (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2))
    (hNB : (mcNumBad (thm2OuterConvParams (computeSieveParams N)) x0 pairs : ℝ) ≤
      10 ^ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 140 + (log1 (N : ℝ)) ^ 10)) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (mcSpaceBudget M (thm2OuterConvParams p) p.L1 x0 pairs (thm2WorkW p)
      (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) : ℝ) ≤
      10 ^ 20 * Cm * Mp * ((N : ℝ) * l2 / l1) := by
  set p := computeSieveParams N
  set cp := thm2OuterConvParams p
  set W := thm2WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set Stgt := (N : ℝ) * l2 / l1
  have hd := ctx_derived c; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, hQ_pos, hB2_pos, hW3_pos, _,
    hQ_eq, hB2_inv, hW1_inv, hW3_20, hN12, hN16, h1_div, _, _, _, hrho1_le, hrho3_1⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hl2_ne : l2 ≠ 0 := ne_of_gt hl2_pos
  have hW1_ne : (p.W1 : ℝ) ≠ 0 := ne_of_gt hW1_pos
  have hW3_ne : (p.W3 : ℝ) ≠ 0 := ne_of_gt hW3_pos
  have hB2_ne : (p.B2 : ℝ) ≠ 0 := ne_of_gt hB2_pos
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hMp1]
  have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
    have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
    have : p.Q ≤ p.W3 := by rw [← hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_mul_of_pos_right p.Q hg.2.2.2.1
    exact_mod_cast this
  have hS_nn : 0 ≤ Stgt := by positivity
  have hN_div_l1_le : (N : ℝ) / l1 ^ 3 ≤ Stgt := by
    have hl1_3 : l1 ≤ l1 ^ 3 := by
      calc l1 = l1 ^ 1 := (pow_one l1).symm
        _ ≤ l1 ^ 3 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
    have h1 : (N : ℝ) / l1 ^ 3 ≤ (N : ℝ) / l1 := div_le_div_of_nonneg_left hN_pos.le hl1_pos hl1_3
    have h2 : (N : ℝ) / l1 ≤ Stgt := by
      rw [show Stgt = ((N : ℝ) / l1) * l2 by dsimp only [Stgt]; ring]
      exact le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (by linarith only [c.hl2])
    linarith only [h1, h2]
  have hW3_poly : (p.W3 : ℝ) * l1 ^ 15 ≤ Stgt := by
    have h1 : (p.W3 : ℝ) * l1 ^ 15 ≤ (N : ℝ) / l1 ^ 150 * l1 ^ 15 :=
      mul_le_mul_of_nonneg_right (le_trans c.hW3_N hN16) (pow_nonneg hl1_pos.le 15)
    have h2 : (N : ℝ) / l1 ^ 150 * l1 ^ 15 = (N : ℝ) / l1 ^ 135 := by field_simp [hl1_ne]
    have h3 : (N : ℝ) / l1 ^ 135 ≤ (N : ℝ) / l1 ^ 3 :=
      div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
    linarith only [h1, h2, h3, hN_div_l1_le]
  have hJ_W3 : (cpJ cp : ℝ) * (p.W3 : ℝ) ≤ 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right c.hJ_hi hW3_pos.le
    have h2 : (10 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 4) * (p.W3 : ℝ) =
        10 * (p.L1 : ℝ) * (1 / (p.B2 : ℝ)) + 4 * (p.W3 : ℝ) := by field_simp [hW3_ne, hB2_ne]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hB2_inv (show 0 ≤ 10 * (p.L1 : ℝ) by positivity)
    linarith only [h1, h3, show 10 * (p.L1 : ℝ) * (50000 * l2 / l1) = 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 by ring]
  have hQJ_le : (p.Q : ℝ) * (cpJ cp : ℝ) ≤ 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ) := by
    have h1 : (p.Q : ℝ) * (cpJ cp : ℝ) = ((cpJ cp : ℝ) * (p.W3 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne]; ring
    rw [h1]
    have h2 := mul_le_mul hJ_W3 hW1_inv (by positivity) (by positivity)
    have h3 : (5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) * (2000 / l1) =
        10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 8000 * (p.W3 : ℝ) / l1 := by field_simp [hl1_ne]; ring
    have h4 : 8000 * (p.W3 : ℝ) / l1 ≤ 4 * (p.W3 : ℝ) := by rw [div_le_iff₀ hl1_pos]; nlinarith only [c.hl1, hW3_pos]
    linarith only [h2, h3, h4]
  have hL1_le : (p.L1 : ℝ) * l2 ≤ 4 * (N : ℝ) := by
    have := (le_div_iff₀ hl2_pos).mp c.hL1_hi; linarith only [this]
  have hW_hi : (W : ℝ) ≤ 4000 * l1 := c.hW_hi
  have hQJW : (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) ≤ 2 * 10 ^ 13 * Stgt := by
    have h1 := mul_le_mul hQJ_le hW_hi (Nat.cast_nonneg _) (by positivity)
    have hrew : (10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ)) * (4000 * l1) =
        4 * 10 ^ 12 * ((p.L1 : ℝ) * l2 / l1) + 16000 * (p.W3 : ℝ) * l1 := by field_simp [hl1_ne]; ring
    have h2 : (p.L1 : ℝ) * l2 / l1 ≤ 4 * Stgt := by
      have ha : (p.L1 : ℝ) * l2 / l1 ≤ 4 * (N : ℝ) / l1 := div_le_div_of_nonneg_right hL1_le hl1_pos.le
      have hb : (N : ℝ) / l1 ≤ Stgt := by
        rw [show Stgt = ((N : ℝ) / l1) * l2 by dsimp only [Stgt]; ring]
        exact le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (by linarith only [c.hl2])
      linarith only [ha, hb, show 4 * (N : ℝ) / l1 = 4 * ((N : ℝ) / l1) by ring]
    have h3 : (p.W3 : ℝ) * l1 ≤ Stgt := le_trans (mul_le_mul_of_nonneg_left (by have : l1 ^ 1 ≤ l1 ^ 15 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide); simpa using this) hW3_pos.le) hW3_poly
    linarith only [h1, hrew, h2, h3, hS_nn]
  have hKρ3JW : ((pairs.length : ℝ) + 1) * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ) ≤ 10 ^ 12 * Stgt := by
    have hK1 : (pairs.length : ℝ) + 1 ≤ 6 * l2 := by linarith only [hK, c.hl2]
    have hrho3_1' : (ρ3 : ℝ) + 1 ≤ 2 * (p.W3 : ℝ) / l1 ^ 12 := hrho3_1
    have h1 := mul_le_mul (mul_le_mul hK1 hrho3_1' (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left hW_hi (Nat.cast_nonneg (cpJ cp))) (by positivity) (by positivity)
    have hrew : 6 * l2 * (2 * (p.W3 : ℝ) / l1 ^ 12) * ((cpJ cp : ℝ) * (4000 * l1)) =
        48000 * l2 * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 11 := by field_simp [hl1_ne]; ring
    have h2 := mul_le_mul_of_nonneg_left hJ_W3 (show 0 ≤ 48000 * l2 / l1 ^ 11 by positivity)
    have hrew2 : 48000 * l2 / l1 ^ 11 * (5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) =
        2.4 * 10 ^ 10 * (((p.L1 : ℝ) * l2) * l2 / l1 ^ 12) + 192000 * ((p.W3 : ℝ) * l2 / l1 ^ 11) := by
      field_simp [hl1_ne]; ring
    have h3 : ((p.L1 : ℝ) * l2) * l2 / l1 ^ 12 ≤ 4 * Stgt := by
      have ha : ((p.L1 : ℝ) * l2) * l2 / l1 ^ 12 ≤ 4 * (N : ℝ) * l2 / l1 ^ 12 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL1_le hl2_pos.le) (pow_nonneg hl1_pos.le 12)
      have h12 : l1 ≤ l1 ^ 12 := by
        have h := pow_le_pow_right₀ (by linarith only [c.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 12)
        simpa only [pow_one] using h
      have hb : 4 * (N : ℝ) * l2 / l1 ^ 12 ≤ 4 * Stgt := by
        rw [show 4 * (N : ℝ) * l2 / l1 ^ 12 = 4 * ((N : ℝ) * l2 / l1 ^ 12) by ring,
            show 4 * Stgt = 4 * ((N : ℝ) * l2 / l1) by dsimp only [Stgt]]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg hN_pos.le hl2_pos.le) hl1_pos h12) (by norm_num)
      linarith only [ha, hb]
    have h4 : (p.W3 : ℝ) * l2 / l1 ^ 11 ≤ Stgt := by
      have h4a : (p.W3 : ℝ) * l2 / l1 ^ 11 ≤ (p.W3 : ℝ) * l1 ^ 15 := by
        rw [div_le_iff₀ (pow_pos hl1_pos 11)]
        have h26 : l2 ≤ l1 ^ 26 := le_trans c.hl2_le_l1 (by
          have h := pow_le_pow_right₀ (by linarith only [c.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 26)
          simpa only [pow_one] using h)
        have hmul := mul_le_mul_of_nonneg_left h26 hW3_pos.le
        linarith only [hmul, show (p.W3 : ℝ) * l1 ^ 15 * l1 ^ 11 = (p.W3 : ℝ) * l1 ^ 26 by ring]
      linarith only [h4a, hW3_poly]
    have hrew3 : ((pairs.length : ℝ) + 1) * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ) =
        ((pairs.length : ℝ) + 1) * ((ρ3 : ℝ) + 1) * ((cpJ cp : ℝ) * (W : ℝ)) := by ring
    have hrew4 : 48000 * l2 * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 11 =
        48000 * l2 / l1 ^ 11 * ((cpJ cp : ℝ) * (p.W3 : ℝ)) := by ring
    rw [hrew3]
    linarith only [h1, hrew, hrew4, h2, hrew2, h3, h4, hS_nn]
  have hB1numW1 : (p.B1 : ℝ) * ((p.L1 / p.W1 : ℕ) : ℝ) ≤ 8 * 10 ^ 7 * Stgt := by
    have hnum : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ 2000 * (p.L1 : ℝ) / l1 := by
      have h1 : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ (p.L1 : ℝ) / (p.W1 : ℝ) := by
        rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W1
      have h2 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg p.L1)
      have h2' : (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) ≤ (p.L1 : ℝ) * (2000 / l1) := h2
      linarith only [h1, h2',
        show (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) = (p.L1 : ℝ) / (p.W1 : ℝ) by ring,
        show (p.L1 : ℝ) * (2000 / l1) = 2000 * (p.L1 : ℝ) / l1 by ring]
    have hB1' : (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 := c.hB1_hi
    have h1 := mul_le_mul hB1' hnum (Nat.cast_nonneg _) (by positivity)
    have hrew : 10000 * l2 ^ 2 * (2000 * (p.L1 : ℝ) / l1) = 2 * 10 ^ 7 * (((p.L1 : ℝ) * l2) * l2 / l1) := by ring
    have h2 : ((p.L1 : ℝ) * l2) * l2 / l1 ≤ 4 * Stgt := by
      have h2a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL1_le hl2_pos.le) hl1_pos.le
      linarith only [h2a, show 4 * (N : ℝ) * l2 / l1 = 4 * Stgt by dsimp only [Stgt]; ring]
    linarith only [h1, hrew, h2, hS_nn]
  have hJB2 : (cpJ cp : ℝ) * (p.B2 : ℝ) ≤ 10 * (N : ℝ) / l1 ^ 3 + 4 * Stgt := by
    have h1 := mul_le_mul_of_nonneg_right c.hJ_hi hB2_pos.le
    have hrew : (10 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 4) * (p.B2 : ℝ) =
        10 * (p.L1 : ℝ) / (p.W3 : ℝ) + 4 * (p.B2 : ℝ) := by field_simp [hB2_ne]
    have h2 : 10 * (p.L1 : ℝ) / (p.W3 : ℝ) ≤ 10 * (N : ℝ) / l1 ^ 3 := by
      have hL1N : (p.L1 : ℝ) ≤ (N : ℝ) := by
        have ha : (p.L1 : ℝ) * l2 ≤ 4 * (N : ℝ) := hL1_le
        have hb : (4 : ℝ) ≤ l2 := by linarith only [c.hl2]
        nlinarith only [ha, hb, Nat.cast_nonneg (α := ℝ) p.L1]
      have hW3_3 : l1 ^ 3 ≤ (p.W3 : ℝ) := le_trans (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 20)) hW3_20
      exact div_le_div₀ (by positivity) (by linarith only [hL1N]) (pow_pos hl1_pos 3) hW3_3
    have h3 : (p.B2 : ℝ) ≤ Stgt := by
      have hl1_N3 : l1 ≤ (N : ℝ) / l1 ^ 3 := by
        rw [le_div_iff₀ (pow_pos hl1_pos 3)]
        have h4_150 : l1 * l1 ^ 3 ≤ l1 ^ 150 := by
          rw [show l1 * l1 ^ 3 = l1 ^ 4 by ring]
          exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
        linarith only [h4_150, h150, hN4]
      have hB2' : (p.B2 : ℝ) ≤ l1 := c.hB2_hi
      linarith only [hB2', hl1_N3, hN_div_l1_le]
    linarith only [h1, hrew, h2, h3]
  have hQnumW3 : (p.Q : ℝ) * ((p.L1 / p.W3 : ℕ) : ℝ) ≤ 8000 * Stgt := by
    have hnum : ((p.L1 / p.W3 : ℕ) : ℝ) ≤ (p.L1 : ℝ) / (p.W3 : ℝ) := by
      rw [le_div_iff₀ hW3_pos]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W3
    have h1 := mul_le_mul_of_nonneg_left hnum hQ_pos.le
    have hrew : (p.Q : ℝ) * ((p.L1 : ℝ) / (p.W3 : ℝ)) = (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne, hW3_ne]; ring
    have h2 : (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) ≤ (p.L1 : ℝ) * (2000 / l1) :=
      mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg p.L1)
    have h3 : (p.L1 : ℝ) / l1 ≤ Stgt := by
      have hL1Nl2 : (p.L1 : ℝ) ≤ (N : ℝ) * l2 := by
        have hb : (4 : ℝ) ≤ l2 := by linarith only [c.hl2]
        have hL1N : (p.L1 : ℝ) ≤ (N : ℝ) := by nlinarith only [hL1_le, hb, Nat.cast_nonneg (α := ℝ) p.L1]
        nlinarith only [hL1N, hb, hN_pos]
      exact div_le_div_of_nonneg_right hL1Nl2 hl1_pos.le
    linarith only [h1, hrew, h2, h3, show (p.L1 : ℝ) * (2000 / l1) = 2000 * ((p.L1 : ℝ) / l1) by ring, hS_nn]
  have hSmAll : ((mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) +
      (mulTimeBound M (2 * p.Q * cpB3 cp) : ℝ) +
      (mulTimeBound M (6000 * W) : ℝ)) * (maxPushCount M.tm : ℝ) ≤ 10 ^ 16 * Cm * Mp * Stgt := by
    have h1 : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 10 ^ 10 * Cm * Stgt := by
      have ha : l1 ^ (1 - κ') ≤ l1 := by
        calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [c.hl1]) (by linarith [c.hκ'_pos])
          _ = l1 := Real.rpow_one _
      have hb : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left c.hB3_hi (show 0 ≤ 20 * Cm * (cpJ cp : ℝ) by positivity)) ha (by positivity) (by positivity)
        linarith [c.hTmS1_hi, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring]
      have hc : (cpJ cp : ℝ) * l1 ^ 2 ≤ 5 * 10 ^ 5 * (N : ℝ) / l1 ^ 3 + 4 * Stgt := by
        have hW3_18 : l1 ^ 20 ≤ (p.W3 : ℝ) := hW3_20
        have hJ_le : (cpJ cp : ℝ) ≤ 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 ^ 21 + 4 := by
          have ha' : (cpJ cp : ℝ) = ((cpJ cp : ℝ) * (p.W3 : ℝ)) / (p.W3 : ℝ) := by field_simp [hW3_ne]
          rw [ha']
          have hb' := div_le_div_of_nonneg_right hJ_W3 hW3_pos.le
          have hc' : (5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) / (p.W3 : ℝ) =
              5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / (l1 * (p.W3 : ℝ)) + 4 := by field_simp [hW3_ne, hl1_ne]
          have hd' : 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / (l1 * (p.W3 : ℝ)) ≤ 5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 ^ 21 := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have := mul_le_mul_of_nonneg_left hW3_18 hl1_pos.le
            linarith [show l1 * l1 ^ 20 = l1 ^ 21 by ring]
          linarith
        have hmul := mul_le_mul_of_nonneg_right hJ_le (show 0 ≤ l1 ^ 2 by positivity)
        have hrew : (5 * 10 ^ 5 * (p.L1 : ℝ) * l2 / l1 ^ 21 + 4) * l1 ^ 2 =
            5 * 10 ^ 5 * ((p.L1 : ℝ) * l2) / l1 ^ 19 + 4 * l1 ^ 2 := by field_simp [hl1_ne]
        have h19 : ((p.L1 : ℝ) * l2) / l1 ^ 19 ≤ 4 * (N : ℝ) / l1 ^ 19 := div_le_div_of_nonneg_right hL1_le (pow_nonneg hl1_pos.le 19)
        have h19_3 : (N : ℝ) / l1 ^ 19 ≤ (N : ℝ) / l1 ^ 3 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
        have hl2_S : l1 ^ 2 ≤ Stgt := by
          have hl2N : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 3 := by
            rw [le_div_iff₀ (pow_pos hl1_pos 3)]
            have h5 : l1 ^ 2 * l1 ^ 3 ≤ l1 ^ 150 := by
              rw [show l1 ^ 2 * l1 ^ 3 = l1 ^ 5 by ring]
              exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
            have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
              calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
                _ = (N : ℝ) := Real.rpow_one _
            have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
            linarith only [h5, h150, hN4]
          linarith only [hl2N, hN_div_l1_le]
        have h5rew : 5 * 10 ^ 5 * ((p.L1 : ℝ) * l2) / l1 ^ 19 = 5 * 10 ^ 5 * (((p.L1 : ℝ) * l2) / l1 ^ 19) := by ring
        have h4rew : 4 * (N : ℝ) / l1 ^ 19 = 4 * ((N : ℝ) / l1 ^ 19) := by ring
        have hN3_rew : 5 * 10 ^ 5 * (N : ℝ) / l1 ^ 3 = 5 * 10 ^ 5 * ((N : ℝ) / l1 ^ 3) := by ring
        have h20 : 5 * 10 ^ 5 * (((p.L1 : ℝ) * l2) / l1 ^ 19) ≤ 20 * 10 ^ 5 * ((N : ℝ) / l1 ^ 3) := by
          linarith only [h19, h4rew, h19_3]
        -- Note: `20 * 10^5 = 2 * 10^6`, wait `hc` says `≤ 5 * 10^5 * N / l1^3 + 4 * Stgt`! Wait: `5*10^5 * 4 = 20*10^5` > `5*10^5`!
        have h20' : 20 * 10 ^ 5 * ((N : ℝ) / l1 ^ 19) ≤ 5 * 10 ^ 5 * ((N : ℝ) / l1 ^ 3) := by
          have h4_16 : (4 : ℝ) * l1 ^ 3 ≤ l1 ^ 19 := by
            have h16 : (4 : ℝ) ≤ l1 ^ 16 := le_trans (by norm_num : (4 : ℝ) ≤ (20000 : ℝ) ^ 16) (pow_le_pow_left₀ (by norm_num) c.hl1 16)
            have hmul := mul_le_mul_of_nonneg_right h16 (pow_nonneg hl1_pos.le 3)
            linarith only [hmul, show l1 ^ 16 * l1 ^ 3 = l1 ^ 19 by ring]
          have hdiv : (N : ℝ) / l1 ^ 19 ≤ (N : ℝ) / (4 * l1 ^ 3) :=
            div_le_div_of_nonneg_left hN_pos.le (mul_pos (by norm_num) (pow_pos hl1_pos 3)) h4_16
          have h4q : 20 * 10 ^ 5 * ((N : ℝ) / (4 * l1 ^ 3)) = 5 * 10 ^ 5 * ((N : ℝ) / l1 ^ 3) := by ring
          linarith only [mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 20 * 10 ^ 5), h4q]
        linarith only [hmul, hrew, h5rew, h19, h4rew, h20', hN3_rew, hl2_S]
      have h1a : 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 ≤ 6000 * Cm * (5 * 10 ^ 5 * (N : ℝ) / l1 ^ 3 + 4 * Stgt) := by
        rw [show 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 = 6000 * Cm * ((cpJ cp : ℝ) * l1 ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hc (by positivity)
      have hN3_rew : 5 * 10 ^ 5 * (N : ℝ) / l1 ^ 3 = 5 * 10 ^ 5 * ((N : ℝ) / l1 ^ 3) := by ring
      have h1b : 5 * 10 ^ 5 * (N : ℝ) / l1 ^ 3 + 4 * Stgt ≤ (5 * 10 ^ 5 + 4) * Stgt := by
        linarith only [hN_div_l1_le, hN3_rew]
      have h1c := mul_le_mul_of_nonneg_left h1b (show 0 ≤ 6000 * Cm by positivity)
      have hCmS : 0 ≤ Cm * Stgt := mul_nonneg hCm_nn hS_nn
      linarith only [hb, h1a, h1c, hCmS]
    have h2 : (mulTimeBound M (2 * p.Q * cpB3 cp) : ℝ) ≤ 10 ^ 9 * Cm * Stgt := by
      have ha : (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 ≤ 300 * (p.W3 : ℝ) * l1 ^ 15 := by
        have h1' : (cpB3 cp : ℝ) * l2 * l3 ≤ 300 * l1 ^ 3 := by
          have hl23 : l2 * l3 ≤ l1 ^ 2 := by
            rw [sq]; exact mul_le_mul c.hl2_le_l1 (le_trans c.hl3_le_l2 c.hl2_le_l1) hl3_pos.le hl1_pos.le
          have hm := mul_le_mul c.hB3_hi hl23 (mul_nonneg hl2_pos.le hl3_pos.le) (mul_nonneg (by norm_num) hl1_pos.le)
          linarith only [hm, show (cpB3 cp : ℝ) * (l2 * l3) = (cpB3 cp : ℝ) * l2 * l3 by ring,
            show 300 * l1 * l1 ^ 2 = 300 * l1 ^ 3 by ring]
        have h2' := mul_le_mul hQ_le_W3 (le_trans h1' (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 15)) (by norm_num : (0 : ℝ) ≤ 300)))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hl2_pos.le) hl3_pos.le) hW3_pos.le
        linarith only [h2', show (p.Q : ℝ) * ((cpB3 cp : ℝ) * l2 * l3) = (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 by ring,
                  show (p.W3 : ℝ) * (300 * l1 ^ 15) = 300 * (p.W3 : ℝ) * l1 ^ 15 by ring]
      have haS : (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 ≤ 300 * Stgt := by
        linarith only [ha, hW3_poly, show 300 * (p.W3 : ℝ) * l1 ^ 15 = 300 * ((p.W3 : ℝ) * l1 ^ 15) by ring]
      have hmul := mul_le_mul_of_nonneg_left haS (mul_nonneg (by norm_num) hCm_nn : 0 ≤ 10 ^ 5 * Cm)
      have hTmS2' : (mulTimeBound M (2 * p.Q * cpB3 cp) : ℝ) ≤ 10 ^ 5 * Cm * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 := c.hTmS2_hi
      have hCmS : 0 ≤ Cm * Stgt := mul_nonneg hCm_nn hS_nn
      linarith only [hTmS2', hmul, hCmS, show 10 ^ 5 * Cm * ((p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3) =
        10 ^ 5 * Cm * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 by ring]
    have h3 : (mulTimeBound M (6000 * W) : ℝ) ≤ 10 ^ 9 * Cm * Stgt := by
      have hl12 : l1 * l2 ≤ Stgt := by
        have hl12N : l1 * l2 ≤ (N : ℝ) / l1 ^ 3 := by
          rw [le_div_iff₀ (pow_pos hl1_pos 3)]
          have h1 : l1 * l2 * l1 ^ 3 ≤ l1 ^ 5 := by
            have h := mul_le_mul_of_nonneg_left c.hl2_le_l1 (pow_nonneg hl1_pos.le 4)
            linarith only [h, show l1 * l2 * l1 ^ 3 = l1 ^ 4 * l2 by ring, show l1 ^ 4 * l1 = l1 ^ 5 by ring]
          have h5 : l1 ^ 5 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
          linarith only [h1, h5, h150, hN4]
        linarith only [hl12N, hN_div_l1_le]
      have hmul := mul_le_mul_of_nonneg_left hl12 (mul_nonneg (by norm_num) hCm_nn : 0 ≤ 10 ^ 9 * Cm)
      have hTmW' : (mulTimeBound M (6000 * W) : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 := c.hTmW_hi
      linarith only [hTmW', hmul, show 10 ^ 9 * Cm * (l1 * l2) = 10 ^ 9 * Cm * l1 * l2 by ring]
    have hCmS : 0 ≤ Cm * Stgt := mul_nonneg hCm_nn hS_nn
    have hsum_le : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) + (mulTimeBound M (2 * p.Q * cpB3 cp) : ℝ) +
        (mulTimeBound M (6000 * W) : ℝ) ≤ 2 * 10 ^ 10 * Cm * Stgt := by
      linarith only [h1, h2, h3, hCmS]
    have hsum := mul_le_mul hsum_le c.hMp_ge (Nat.cast_nonneg _) (by positivity)
    have hCMpS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hS_nn
    linarith only [hsum, hCMpS, show 2 * 10 ^ 10 * Cm * Stgt * Mp = 2 * 10 ^ 10 * Cm * Mp * Stgt by ring]
  -- Remaining small space terms (`(ρ1 + 1) * Q * W`, `B1 * |B1|`, `R4`, `numBad * B2 * W`, `(Ntot + K + 1) * W`):
  have hRest : ((ρ1 : ℝ) + 1) * (p.Q : ℝ) * (W : ℝ) +
      (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) +
      ((mcNumBad cp x0 pairs : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) +
      ((((pairs.map fun pr => pr.1.length + pr.2.length).sum : ℕ) : ℝ) + (pairs.length : ℝ) + 1) * (W : ℝ) ≤
      10 ^ 16 * Stgt := by
    have h1 : ((ρ1 : ℝ) + 1) * (p.Q : ℝ) * (W : ℝ) ≤ 8000 * Stgt := by
      have ha : ((ρ1 : ℝ) + 1) * (p.Q : ℝ) * (W : ℝ) ≤ 8000 * (p.W3 : ℝ) * l1 ^ 2 := by
        have hrho : (ρ1 : ℝ) + 1 ≤ 2 * l1 := by linarith only [hrho1_le, c.hW1_hi, c.hl1]
        have hm := mul_le_mul (mul_le_mul hrho hQ_le_W3 hQ_pos.le (by linarith only [hl1_pos])) hW_hi (Nat.cast_nonneg _) (by positivity)
        linarith only [hm, show 2 * l1 * (p.W3 : ℝ) * (4000 * l1) = 8000 * (p.W3 : ℝ) * l1 ^ 2 by ring]
      have hb : (p.W3 : ℝ) * l1 ^ 2 ≤ (p.W3 : ℝ) * l1 ^ 15 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)) hW3_pos.le
      linarith only [ha, hb, hW3_poly]
    have h2 : (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) ≤ 2 * 10 ^ 6 * Stgt := by
      have hlen : ((natEnc p.B1).length : ℝ) + 1 ≤ 100 * l1 ^ 2 := by
        have hL := (ctx_logQ_Lout_le c).2.1
        nlinarith only [hL, c.hl2_le_l1, c.hl3_le_l2, c.hl2, c.hl3, Nat.cast_nonneg (α := ℝ) (natEnc p.Q).length]
      have ha : (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) ≤ 10 ^ 6 * l1 ^ 4 + 1000 * l1 := by
        have hB1_l1 : (p.B1 : ℝ) ≤ 10000 * l1 ^ 2 := by
          have hl2sq : l2 ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 2
          have hB1' : (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 := c.hB1_hi
          linarith only [hB1', hl2sq]
        have h1' := mul_le_mul hB1_l1 hlen (by positivity) (by positivity)
        have hR4' : (p.R4 : ℝ) ≤ 1000 * l2 := c.hR4_hi
        have hl21 : l2 ≤ l1 := c.hl2_le_l1
        linarith only [h1', hR4', hl21, show 10000 * l1 ^ 2 * (100 * l1 ^ 2) = 10 ^ 6 * l1 ^ 4 by ring]
      have hb : l1 ^ 4 ≤ Stgt := by
        have h4N : l1 ^ 4 ≤ (N : ℝ) / l1 ^ 3 := by
          rw [le_div_iff₀ (pow_pos hl1_pos 3)]
          have h7 : l1 ^ 4 * l1 ^ 3 ≤ l1 ^ 150 := by
            rw [show l1 ^ 4 * l1 ^ 3 = l1 ^ 7 by ring]
            exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
          linarith only [h7, h150, hN4]
        linarith only [h4N, hN_div_l1_le]
      have hc : l1 ≤ l1 ^ 4 := by
        have h := pow_le_pow_right₀ (by linarith only [c.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 4)
        simpa only [pow_one] using h
      linarith only [ha, hb, hc, hS_nn]
    have h3 : ((mcNumBad cp x0 pairs : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 15 * Stgt := by
      have ha : (mcNumBad cp x0 pairs : ℝ) + 1 ≤ 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hl1])
        have hNB' : (mcNumBad cp x0 pairs : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := hNB
        have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
        linarith only [hNB', h1l, hN140]
      have hb : ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 8000 * l1 ^ 2 := by
        have hB2' : (p.B2 : ℝ) + 1 ≤ 2 * l1 := by have h := c.hB2_hi; linarith only [h, c.hl1]
        have hm := mul_le_mul hB2' hW_hi (Nat.cast_nonneg W) (by linarith only [hl1_pos])
        linarith only [hm, show 2 * l1 * (4000 * l1) = 8000 * l1 ^ 2 by ring]
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      have hrew : 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (8000 * l1 ^ 2) =
          1.6 * 10 ^ 14 * ((N : ℝ) / l1 ^ 138 + l1 ^ 12) := by field_simp [hl1_ne]; ring
      have h138 : (N : ℝ) / l1 ^ 138 ≤ Stgt :=
        le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 138))) hN_div_l1_le
      have h12 : l1 ^ 12 ≤ Stgt := by
        have h12N : l1 ^ 12 ≤ (N : ℝ) / l1 ^ 3 := by
          rw [le_div_iff₀ (pow_pos hl1_pos 3)]
          have h15 : l1 ^ 12 * l1 ^ 3 ≤ l1 ^ 150 := by
            rw [show l1 ^ 12 * l1 ^ 3 = l1 ^ 15 by ring]
            exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
          linarith only [h15, h150, hN4]
        linarith only [h12N, hN_div_l1_le]
      have hrew_l : ((mcNumBad cp x0 pairs : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) =
          ((mcNumBad cp x0 pairs : ℝ) + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ)) := by ring
      linarith only [hrew_l, hc, hrew, h138, h12, hS_nn]
    have h4 : ((((pairs.map fun pr => pr.1.length + pr.2.length).sum : ℕ) : ℝ) + (pairs.length : ℝ) + 1) * (W : ℝ) ≤
        10 ^ 6 * Stgt := by
      have ha : ((((pairs.map fun pr => pr.1.length + pr.2.length).sum : ℕ) : ℝ) + (pairs.length : ℝ) + 1) ≤
          26 * l1 * ((N : ℝ) / l1 ^ 150) := by
        have h1' : 20 * l2 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 20 * l1 * ((N : ℝ) / l1 ^ 150) :=
          mul_le_mul (by have := c.hl2_le_l1; linarith only [this]) hN12 (Real.rpow_nonneg hN_pos.le _) (by linarith only [hl1_pos])
        have h2' : (pairs.length : ℝ) + 1 ≤ 6 * l1 * ((N : ℝ) / l1 ^ 150) := by
          have hK' : (pairs.length : ℝ) + 1 ≤ 6 * l1 := by
            have hl21 : l2 ≤ l1 := c.hl2_le_l1
            linarith only [hK, c.hl2, hl21]
          have hm := mul_le_mul hK' h1_div (by norm_num) (by linarith only [hl1_pos])
          linarith only [hm]
        linarith only [hNtot, h1', h2']
      have hb := mul_le_mul ha hW_hi (Nat.cast_nonneg W) (by positivity)
      have hrew : 26 * l1 * ((N : ℝ) / l1 ^ 150) * (4000 * l1) = 104000 * ((N : ℝ) / l1 ^ 148) := by
        field_simp [hl1_ne]; ring
      have h148 : (N : ℝ) / l1 ^ 148 ≤ Stgt :=
        le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 148))) hN_div_l1_le
      linarith only [hb, hrew, h148, hS_nn]
    linarith only [h1, h2, h3, h4, hS_nn]
  have hcast : (mcSpaceBudget M cp p.L1 x0 pairs W ρ1 ρ3 : ℝ) =
      2 * (((pairs.length : ℝ) + 1) * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ)) +
      2 * ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ)) +
      (cpJ cp : ℝ) * (p.B2 : ℝ) +
      (p.Q : ℝ) * ((p.L1 / p.W3 : ℕ) : ℝ) +
      (p.B1 : ℝ) * ((p.L1 / p.W1 : ℕ) : ℝ) +
      (((ρ1 : ℝ) + 1) * (p.Q : ℝ) * (W : ℝ) +
        (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) +
        ((mcNumBad cp x0 pairs : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) +
        ((((pairs.map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) + (pairs.length : ℝ) + 1) * (W : ℝ)) +
      ((mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) +
        (mulTimeBound M (2 * p.Q * cpB3 cp) : ℝ) +
        (mulTimeBound M (6000 * W) : ℝ)) * (maxPushCount M.tm : ℝ) := by
    unfold mcSpaceBudget
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpQ : cpQ cp = p.Q := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    have hcpR4 : cpR4 cp = p.R4 := rfl
    have hcpW3 : cpW3 cp = p.W3 := ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [mcNumBad]
    rw [hcpW1, hcpQ, hcpB1, hcpB2, hcpR4, hcpW3]
    push_cast; ring
  dsimp only; rw [hcast]
  change _ ≤ 10 ^ 20 * Cm * Mp * Stgt
  have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hCm1, c.hMp1]
  have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hS_nn hCM
  have hCmS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hS_nn
  linarith only [hKρ3JW, hQJW, hJB2, hQnumW3, hB1numW1, hRest, hSmAll, hN_div_l1_le, hS_cm, hCmS,
    show 10 * (N : ℝ) / l1 ^ 3 = 10 * ((N : ℝ) / l1 ^ 3) by ring,
    show 10 ^ 16 * Cm * Mp * Stgt = 10 ^ 16 * (Cm * Mp * Stgt) by ring,
    show 10 ^ 20 * Cm * Mp * Stgt = 10 ^ 20 * (Cm * Mp * Stgt) by ring]

end ConvAsympIrreducible

end PrimeFinTM2.TM2.Main
