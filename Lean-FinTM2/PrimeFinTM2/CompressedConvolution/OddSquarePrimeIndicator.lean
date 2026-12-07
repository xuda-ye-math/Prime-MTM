import PrimeFinTM2.CompressedConvolution.Generators.IntervalPairLists
import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.ComplexityBounds

/-!
# Compressed Evaluation of the Odd Square-Prime Indicator `A`

Formalizes **Proposition 1** and **Remark 4** of `Paper/main.tex`
Section 4.3 on Mathlib's `Turing.FinTM2`:

1. **Pure Pipeline, Exact Correctness & Markov Overflow Bound (Section 1)**:
   - `evalCompressedIntervalFn` (Remark 4: arbitrary `2 B₂ W₃`-aligned interval `[X, X + L)`),
     combining:
     * `H₁` (`a² + 4 b²`): `O(r + 1)` interior pairs accumulated in Fourier space via a single
       `tmMultiPairConvXor` call + 1 collapsed boundary pair,
     * `H₂` (`a² + 2 b²`): `O(r + 1)` interior pairs accumulated in Fourier space via a single
       `tmMultiPairConvXor` call + 1 collapsed boundary pair,
     * `H₃` (`a² - 2 b²`, `a ≥ 2 b`): off-diagonal `j < jLimit` accumulated in a single
       `tmMultiPairConvXor` call + near-diagonal off-diagonal dyadic convolution (`tmH3NearOffDiag`)
       + near-diagonal diagonal pairs (`tmH3DiagPoints` + `tmXorPointsIntoTape`),
     * Higher-power triples (`genHigherPowerTriples n`, generated once via `tmGenHigherPowerTriples`)
       streamed in one linear pass via `tmXorPointsIntoTape`.
   - `evalCompressedSegmentFn` (Proposition 1: specialization to `S_s = [s L₁, (s + 1) L₁)`).
   - `tmEvalCompressedInterval_correct` & `tmEvalCompressedSegment_correct`:
     for every non-flagged `W₂`-block `j ∉ F_I`, every `W₁`-subblock `i` inside `B_j` and channel
     `t < B₁`, the output syndrome tape equals the exact `Φ`-syndrome of `oddSquarePrimeIndicator`
     (`fun m => decide (∃ a p, Odd a ∧ p.Prime ∧ p ≠ 2 ∧ m = a^2 * p)`).
   - `tmEvalCompressedInterval_overflow_le` & `tmEvalCompressedSegment_overflow_le`:
     explicit Markov bound `|F_I| ≤ 72 * B₂ * ((2 * n) * (log(2 * n) + 1)³) / (2^R₄ / W₁)²`
     (via `rH1_le_tau`, `rH2_le_tau`, `rH3_le_tau` and `PrimeMTM.sum_tau_sq_le`, with zero
     integer-division rounding loss and zero `r` amplification).

2. **`FinTM2` Implementation (Section 2)**:
   - 5 small irreducible stage machines (`tmStageH12Int`, `tmStageH12Bnd`, `tmStageH3Off`,
     `tmStageH3Near`, `tmStageHP`) and the pure merge `merge6FlagsFn`,
   - Top-level `tmEvalCompressedInterval M` (Remark 4) and `tmEvalCompressedSegment M` (Proposition 1).

3. **Explicit Time & Working-Space Bounds (Section 3)**:
   - `tmEvalCompressedInterval_bounds`, `tmEvalCompressedInterval_timeOf_le`,
     `tmEvalCompressedInterval_spaceOf_le`,
   - `tmEvalCompressedSegment_bounds`, `tmEvalCompressedSegment_timeOf_le`,
     `tmEvalCompressedSegment_spaceOf_le`.
-/

namespace PrimeFinTM2.TM2.CompressedConvolution

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields
open Computability

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatShiftL tmNatDiv tmNatAdd tmNatSub
  tmNatLe tmNatEq tmListFlatten tmMultiPairConvXor

/-! ## Section 1: Pure Specification, Exact Correctness & Markov Overflow Bound -/

/-- Input type for `tmEvalCompressedInterval M`:
`(((cp, cpNear), ((X, L), (e, L2))), hpTriples)` where:
- `cp`: outer convolution parameters (covering length `2 * L`),
- `cpNear`: inner `H₃` near-diagonal dyadic parameters (covering block length `L2`),
- `(X, L)`: aligned target interval `[X, X + L)`,
- `(e, L2)`: dyadic split `h = 2 ^ e` blocks of length `L2` covering the near-diagonal window,
- `hpTriples`: pre-generated higher-power triples (`genHigherPowerTriples n`). -/
abbrev EvalIntervalIn := ((ConvParams × ConvParams) × ((ℕ × ℕ) × (ℕ × ℕ))) × List ℕ
abbrev evalIntervalInEnc : EvalIntervalIn → List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc convParamsEnc convParamsEnc) (pairBitEnc nat2Enc nat2Enc))
    (listBitEnc natEnc)

/-- Input type for `tmEvalCompressedSegment M` (Proposition 1):
`(((cp, cpNear), ((s, L1), (e, L2))), hpTriples)` representing segment `S_s = [s * L1, (s + 1) * L1)`. -/
abbrev EvalSegmentIn := EvalIntervalIn
abbrev evalSegmentInEnc : EvalSegmentIn → List Bool := evalIntervalInEnc

/-- Output type `(T_I, F_I)` (flat compressed syndrome tape + strictly ascending flagged `W₂`-blocks). -/
abbrev EvalIntervalOut := MultiConvOut
abbrev evalIntervalOutEnc : EvalIntervalOut → List Bool := multiConvOutEnc

/-- Pure stage 1/3 (`H₁` / `H₂` interior pairs, `c = 4` or `c = 2`). -/
def stageH12IntFn (c : ℕ) (inp : FlatSyndromeTape × (ConvParams × (ℕ × ℕ))) : MultiConvOut :=
  let T_in := inp.1; let cp := inp.2.1; let X := inp.2.2.1; let L := inp.2.2.2
  if decide (L ≤ X) then
    multiPairConvXorFn (T_in, ((cp, (X, (L, X - L))), h12InteriorPairs c X L))
  else
    (T_in, [])

/-- Pure stage 2/4 (`H₁` / `H₂` single collapsed boundary pair, `c = 4` or `c = 2`). -/
def stageH12BndFn (c : ℕ) (inp : FlatSyndromeTape × (ConvParams × (ℕ × ℕ))) : MultiConvOut :=
  let T_in := inp.1; let cp := inp.2.1; let X := inp.2.2.1; let L := inp.2.2.2
  multiPairConvXorFn (T_in, ((cp, (X, (L, (X / L) * L))), h12BoundaryPair c X L))

/-- Pure stage 5 (`H₃` off-diagonal pairs `j < jLimit`, common shift `X - L / 2`). -/
def stageH3OffFn (inp : FlatSyndromeTape × (ConvParams × (ℕ × ℕ))) : MultiConvOut :=
  let T_in := inp.1; let cp := inp.2.1; let X := inp.2.2.1; let L := inp.2.2.2
  if decide (2 * L ≤ 2 * X) then
    multiPairConvXorFn (T_in, ((cp, (X, (L, X - L / 2))), h3OffDiagPairs X L))
  else
    (T_in, [])

/-- Pure stage 6 (`H₃` near-diagonal off-diagonal dyadic convolution + diagonal point XOR). -/
def stageH3NearFn (inp : FlatSyndromeTape × ((ConvParams × (ℕ × ℕ)) × (ℕ × ℕ))) : MultiConvOut :=
  let T_in := inp.1
  let cpNear := inp.2.1.1; let X := inp.2.1.2.1; let L := inp.2.1.2.2
  let e := inp.2.2.1; let L2 := inp.2.2.2
  let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  let yI := jLimit * L
  let nearRes := h3NearOffDiagFn (T_in, ((cpNear, (X, (L, yI))), (e, L2)))
  let diagPts := h3DiagPoints X L yI (2 ^ e) L2
  let T_out := xorPointsIntoTapeFn
    (nearRes.1, (((X, (L, cpW1 cpNear)), (cpB1 cpNear, (cpR2 cpNear, cpPf2 cpNear))), diagPts))
  (T_out, nearRes.2)

/-- Pure stage 7 (linear-pass XOR of pre-sorted higher-power triples into `T_I`). -/
def stageHPFn (inp : FlatSyndromeTape × ((ConvParams × (ℕ × ℕ)) × List ℕ)) : FlatSyndromeTape :=
  let T_in := inp.1; let cp := inp.2.1.1; let X := inp.2.1.2.1; let L := inp.2.1.2.2
  let hpTriples := inp.2.2
  xorPointsIntoTapeFn (T_in, (((X, (L, cpW1 cp)), (cpB1 cp, (cpR2 cp, cpPf2 cp))), hpTriples))

/-- Pure flag merger: sorts and deduplicates the concatenated stage flag lists. -/
def merge6FlagsFn (F1 F2 F3 F4 F5 F6 : List ℕ) : List ℕ :=
  sortDedupNat (((((([] ++ F1) ++ F2) ++ F3) ++ F4) ++ F5) ++ F6)

/-- **Full Pure Specification of Remark 4 (`evalCompressedIntervalFn`):**
Evaluates the compressed `Φ`-syndrome tape `T_I` and overflow flag list `F_I` of the odd
square-prime indicator `A` on any `2 B₂ W₃`-aligned interval `[X, X + L)`. -/
def evalCompressedIntervalFn (inp : EvalIntervalIn) : EvalIntervalOut :=
  let cp := inp.1.1.1; let cpNear := inp.1.1.2
  let X := inp.1.2.1.1; let L := inp.1.2.1.2
  let e := inp.1.2.2.1; let L2 := inp.1.2.2.2
  let hpTriples := inp.2
  let T0 := List.replicate ((L / cpW1 cp) * cpB1 cp) false
  let r1 := stageH12IntFn 4 (T0, (cp, (X, L)))
  let r2 := stageH12BndFn 4 (r1.1, (cp, (X, L)))
  let r3 := stageH12IntFn 2 (r2.1, (cp, (X, L)))
  let r4 := stageH12BndFn 2 (r3.1, (cp, (X, L)))
  let r5 := stageH3OffFn (r4.1, (cp, (X, L)))
  let r6 := stageH3NearFn (r5.1, ((cpNear, (X, L)), (e, L2)))
  let T7 := stageHPFn (r6.1, ((cp, (X, L)), hpTriples))
  let F_I := merge6FlagsFn r1.2 r2.2 r3.2 r4.2 r5.2 r6.2
  (T7, F_I)

/-- **Full Pure Specification of Proposition 1 (`evalCompressedSegmentFn`):**
Specializes `evalCompressedIntervalFn` to segment `S_s = [s * L1, (s + 1) * L1)`. -/
def evalCompressedSegmentFn (inp : EvalSegmentIn) : EvalIntervalOut :=
  let cp := inp.1.1.1; let cpNear := inp.1.1.2
  let s := inp.1.2.1.1; let L1 := inp.1.2.1.2
  let e := inp.1.2.2.1; let L2 := inp.1.2.2.2
  let hpTriples := inp.2
  evalCompressedIntervalFn (((cp, cpNear), ((s * L1, L1), (e, L2))), hpTriples)

/-! ### Pure Algebraic & Markov Overflow Helpers -/

/-- Linearity of `syndromeBit` over Boolean XOR. -/
lemma syndromeBit_xor (W1 R2 P_f2 t : ℕ) (f g : ℕ → Bool) :
    xor (syndromeBit W1 R2 P_f2 t f) (syndromeBit W1 R2 P_f2 t g) =
      syndromeBit W1 R2 P_f2 t (fun u => xor (f u) (g u)) := by
  unfold syndromeBit
  have hmod : ∀ (s : Finset ℕ),
      ((∑ u ∈ s, if f u && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0) +
       (∑ u ∈ s, if g u && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0)) % 2 =
      (∑ u ∈ s, if xor (f u) (g u) && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0) % 2 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      set A := ∑ u ∈ s, if f u && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0
      set B := ∑ u ∈ s, if g u && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0
      set C := ∑ u ∈ s, if xor (f u) (g u) && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0
      cases f a <;> cases g a <;> cases evalChannelPhi ((a, t), (R2, P_f2)) <;> simp <;> omega
  have h := hmod (Finset.range W1)
  set A := ∑ u ∈ Finset.range W1, if f u && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0
  set B := ∑ u ∈ Finset.range W1, if g u && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0
  set C := ∑ u ∈ Finset.range W1, if xor (f u) (g u) && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0
  rcases Nat.mod_two_eq_zero_or_one A with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one B with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one C with hc | hc <;>
    rw [ha, hb, hc] <;> first | rfl | omega

private lemma rH1_le_tau_all (m : ℕ) : PrimeMTM.rH1 m ≤ PrimeMTM.tau m := by
  by_cases ho : Odd m
  · exact PrimeMTM.rH1_le_tau ho
  · have hev : Even m := Nat.not_odd_iff_even.mp ho
    have h0 : PrimeMTM.rH1 m = 0 := by
      unfold PrimeMTM.rH1; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp; rcases hp.1 with ⟨k, hk⟩; rcases hev with ⟨r, hr⟩
      have hsq : p.1 ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
      omega
    rw [h0]; exact Nat.zero_le _

private lemma rH2_le_tau_all (m : ℕ) : PrimeMTM.rH2 m ≤ PrimeMTM.tau m := by
  by_cases ho : Odd m
  · exact PrimeMTM.rH2_le_tau ho
  · have hev : Even m := Nat.not_odd_iff_even.mp ho
    have h0 : PrimeMTM.rH2 m = 0 := by
      unfold PrimeMTM.rH2; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp; rcases hp.1 with ⟨k, hk⟩; rcases hev with ⟨r, hr⟩
      have hsq : p.1 ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
      omega
    rw [h0]; exact Nat.zero_le _

private lemma rH3_le_tau_all (m : ℕ) : PrimeMTM.rH3 m ≤ PrimeMTM.tau m := by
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

/-- Exact real-valued Markov overflow witness bound with **zero integer-division rounding loss**:
`#{m ∈ [1, N] : 2^R4 ≤ W1 * τ(m)} ≤ N * (log N + 1)^3 / (2^R4 / W1)^2`. -/
theorem tau_overflow_witness_card_le_real {N W1 R4 : ℕ} (hN : 1 ≤ N) (hW1 : 1 ≤ W1) :
    (((Finset.Icc 1 N).filter (fun m => 2 ^ R4 ≤ W1 * PrimeMTM.tau m)).card : ℝ) ≤
      (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 / ((2 ^ R4 : ℝ) / (W1 : ℝ)) ^ 2 := by
  have hW1_pos : (0 : ℝ) < (W1 : ℝ) := by exact_mod_cast hW1
  have h2R_pos : (0 : ℝ) < (2 ^ R4 : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (2 ^ R4 : ℝ) / (W1 : ℝ) := div_pos h2R_pos hW1_pos
  have hT2_pos : (0 : ℝ) < ((2 ^ R4 : ℝ) / (W1 : ℝ)) ^ 2 := sq_pos_of_pos hT_pos
  rw [le_div_iff₀ hT2_pos]
  set S := (Finset.Icc 1 N).filter (fun m => 2 ^ R4 ≤ W1 * PrimeMTM.tau m)
  calc (S.card : ℝ) * ((2 ^ R4 : ℝ) / (W1 : ℝ)) ^ 2
      = ∑ _m ∈ S, ((2 ^ R4 : ℝ) / (W1 : ℝ)) ^ 2 := by simp
    _ ≤ ∑ m ∈ S, (PrimeMTM.tau m : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hnat : 2 ^ R4 ≤ W1 * PrimeMTM.tau m := (Finset.mem_filter.mp hm).2
        have hr : (2 ^ R4 : ℝ) ≤ (W1 : ℝ) * (PrimeMTM.tau m : ℝ) := by exact_mod_cast hnat
        have hdiv : (2 ^ R4 : ℝ) / (W1 : ℝ) ≤ (PrimeMTM.tau m : ℝ) := (div_le_iff₀' hW1_pos).mpr hr
        nlinarith only [hdiv, hT_pos]
    _ ≤ ∑ m ∈ Finset.Icc 1 N, (PrimeMTM.tau m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 3 := PrimeMTM.sum_tau_sq_le hN

lemma rH12_zero (c : ℕ) : rH12 c 0 = 0 := by
  unfold rH12; simp

lemma rH3_zero : PrimeMTM.rH3 0 = 0 := by
  unfold PrimeMTM.rH3; simp

/-- Generic witness-injection lemma: if `multiPairConv pairs d ≤ f (x0 + d)` with `f ≤ τ`,
and every nonzero `multiPairConv pairs d` lies in `[1, N]`, then the overflow-witness count
over `Finset.range R` is bounded by `#(Icc 1 N | 2^R4 ≤ W1 * τ m)`. -/
private lemma pairConv_overflow_card_le {pairs : List (List ℕ × List ℕ)} {f : ℕ → ℕ}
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

/-- Every flag emitted by `stage4FlagsFromCompanion` lies strictly below `X + L`. -/
lemma stage4FlagsFromCompanion_lt {W1 W2 Q B2 R4 J X L x0 : ℕ} {I E : List ℕ}
    (_hW2 : 1 ≤ W2) :
    ∀ f ∈ stage4FlagsFromCompanion W1 W2 Q B2 R4 J X L x0 I E, f < X + L := by
  intro f hf
  unfold stage4FlagsFromCompanion at hf
  rcases List.mem_flatMap.mp hf with ⟨r, _, hf1⟩
  rcases List.mem_flatMap.mp hf1 with ⟨k, _, hf2⟩
  dsimp only at hf2
  split_ifs at hf2
  swap; · simp at hf2
  rcases List.mem_filterMap.mp hf2 with ⟨j, _, hopt⟩
  split_ifs at hopt with hpos
  have hf_eq : (x0 + (k * B2 + j + r / Q) * (Q * W1) + r % Q * W1) / W2 = f := Option.some.inj hopt
  rw [← hf_eq]
  exact lt_of_le_of_lt (Nat.div_le_self _ W2) hpos.2

/-- Clean precision & alignment hypothesis bundle for **Remark 4** (`tmEvalCompressedInterval_correct`
and `tmEvalCompressedInterval_overflow_le`). -/
structure EvalIntervalPrec (cp cpNear : ConvParams) (X L e L2 n A A_near A_sum : ℕ) : Prop where
  hcpNear_W1 : cpW1 cpNear = cpW1 cp
  hcpNear_W2 : cpW2 cpNear = cpW2 cp
  hcpNear_Q : cpQ cpNear = cpQ cp
  hcpNear_B1 : cpB1 cpNear = cpB1 cp
  hcpNear_B2 : cpB2 cpNear = cpB2 cp
  hcpNear_R2 : cpR2 cpNear = cpR2 cp
  hcpNear_Pf2 : cpPf2 cpNear = cpPf2 cp
  hcpNear_R4 : cpR4 cpNear = cpR4 cp
  hn : 1 ≤ n
  hXL_le_n : X + L ≤ n
  hL : 2 ≤ L
  hL_ev : 2 ∣ L
  hW1 : 1 ≤ cpW1 cp
  hQ : 1 ≤ cpQ cp
  hB1 : 1 ≤ cpB1 cp
  hB2 : 1 ≤ cpB2 cp
  hR4 : 1 ≤ cpR4 cp
  hW1W2 : cpW1 cp ∣ cpW2 cp
  hW2W3 : cpW2 cp ∣ cpW3 cp
  hW3X : cpW3 cp ∣ X
  h2W3L : 2 * cpW3 cp ∣ L
  h2L_le_cap : 2 * L ≤ cpP cp * cpB2 cp * cpW3 cp
  he : 1 ≤ e
  hP_near : 1 ≤ cpP cpNear
  hPJ_near : cpP cpNear ≤ cpJ cpNear
  h2W3L2 : 2 * cpW3 cpNear ∣ L2
  hL2_eq : L2 = cpP cpNear * cpB2 cpNear * cpW3 cpNear
  hNear_cover : (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L + 2 ^ e * L2 ≥ 2 * X + 2 * L
  hPrec_H1Int : L ≤ X → MultiConvPrec cp (h12InteriorPairs 4 X L) A
  hPrec_H1Bnd : MultiConvPrec cp (h12BoundaryPair 4 X L) A
  hPrec_H2Int : L ≤ X → MultiConvPrec cp (h12InteriorPairs 2 X L) A
  hPrec_H2Bnd : MultiConvPrec cp (h12BoundaryPair 2 X L) A
  hPrec_H3Off : 2 * L ≤ 2 * X → MultiConvPrec cp (h3OffDiagPairs X L) A
  hPrec_H3Near : DyadicConvPrec cpNear e A_near A_sum
  hus_A : let yI := (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L
    ∀ σ < 2 ^ e, ∀ u < cpW3 cpNear, ∀ k < cpP cpNear,
      packWeightedCoeff (cpB2 cpNear) (cpW3 cpNear) (cpR4 cpNear) ((h3NearUsFn (((yI, L2), (X, L)), 2 ^ e)).getD σ []) u k ≤ A_near ∧
      packUnweightedCoeff (cpB2 cpNear) (cpW3 cpNear) ((h3NearUsFn (((yI, L2), (X, L)), 2 ^ e)).getD σ []) u k ≤ A_near
  hvs_A : let yI := (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L
    ∀ σ' < 2 ^ e, ∀ v < cpW3 cpNear, ∀ k < cpP cpNear,
      packWeightedCoeff (cpB2 cpNear) (cpW3 cpNear) (cpR4 cpNear) ((h3NearVsFn ((yI, L2), 2 ^ e)).getD σ' []) v k ≤ A_near ∧
      packUnweightedCoeff (cpB2 cpNear) (cpW3 cpNear) ((h3NearVsFn ((yI, L2), 2 ^ e)).getD σ' []) v k ≤ A_near
  hus_sum : let yI := (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L
    ∀ σ < 2 ^ e,
      (((h3NearUsFn (((yI, L2), (X, L)), 2 ^ e)).getD σ []).map fun x => 2 ^ (cpR4 cpNear * ((x / cpW3 cpNear) % cpB2 cpNear))).sum ≤ A_sum ∧
      ((h3NearUsFn (((yI, L2), (X, L)), 2 ^ e)).getD σ []).length ≤ A_sum
  hvs_sum : let yI := (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L
    ∀ σ' < 2 ^ e,
      (((h3NearVsFn ((yI, L2), 2 ^ e)).getD σ' []).map fun x => 2 ^ (cpR4 cpNear * ((x / cpW3 cpNear) % cpB2 cpNear))).sum ≤ A_sum ∧
      ((h3NearVsFn ((yI, L2), 2 ^ e)).getD σ' []).length ≤ A_sum

attribute [local irreducible] multiPairConvXorFn h3NearOffDiagFn xorPointsIntoTapeFn

set_option maxHeartbeats 600000 in
/-- Combined correctness + integer overflow-count core theorem for `evalCompressedIntervalFn`. -/
private theorem evalCompressedIntervalFn_core
    (cp cpNear : ConvParams) (X L e L2 n A A_near A_sum : ℕ) (hpTriples : List ℕ)
    (hP : EvalIntervalPrec cp cpNear X L e L2 n A A_near A_sum)
    (hhp : ∀ m < X + L, hpTriples.count m = higherPowerCount m) :
    let out := evalCompressedIntervalFn (((cp, cpNear), ((X, L), (e, L2))), hpTriples)
    out.2.Pairwise (· < ·) ∧
    out.2.length ≤ 72 * cpB2 cp *
      ((Finset.Icc 1 (2 * n)).filter (fun m => 2 ^ cpR4 cp ≤ cpW1 cp * PrimeMTM.tau m)).card ∧
    out.1.length = (L / cpW1 cp) * cpB1 cp ∧
    (∀ i < L / cpW1 cp, (X + i * cpW1 cp) / cpW2 cp ∉ out.2 → ∀ t < cpB1 cp,
      out.1.getD (i * cpB1 cp + t) false =
        syndromeBit (cpW1 cp) (cpR2 cp) (cpPf2 cp) t
          (fun u => oddSquarePrimeIndicator (X + i * cpW1 cp + u))) := by
  intro out
  have hL := hP.hL
  have hL_ev := hP.hL_ev
  set W1 := cpW1 cp; set W2 := cpW2 cp; set Q := cpQ cp; set W3 := cpW3 cp
  set B1 := cpB1 cp; set B2 := cpB2 cp; set R2 := cpR2 cp; set P_f2 := cpPf2 cp; set R4 := cpR4 cp
  set numW1 := L / W1
  set jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  set yI := jLimit * L
  set Wset := (Finset.Icc 1 (2 * n)).filter (fun m => 2 ^ R4 ≤ W1 * PrimeMTM.tau m)
  have hW3L : W3 ∣ L := dvd_trans (dvd_mul_left W3 2) hP.h2W3L
  have hW1W3 : W1 ∣ W3 := dvd_mul_left W1 Q
  have hW1L : W1 ∣ L := dvd_trans hW1W3 hW3L
  have hW3_L2 : W3 ∣ L / 2 := by
    rcases hP.h2W3L with ⟨q, hq⟩; refine ⟨q, ?_⟩
    rw [hq, mul_assoc, Nat.mul_div_right _ (by decide)]
  have hW3_near : cpW3 cpNear = W3 := by dsimp only [cpW3, W3, Q, W1]; rw [hP.hcpNear_Q, hP.hcpNear_W1]
  have h2W3yI : 2 * cpW3 cpNear ∣ yI := by
    rw [hW3_near]; exact dvd_mul_of_dvd_right hP.h2W3L jLimit
  have hyI_ev : 2 ∣ yI := dvd_trans (dvd_mul_right 2 (cpW3 cpNear)) h2W3yI
  have hL2_ev : 2 ∣ L2 := dvd_trans (dvd_mul_right 2 (cpW3 cpNear)) hP.h2W3L2
  have hL2_pos : 1 ≤ L2 := by
    rw [hP.hL2_eq]; exact Nat.mul_pos (Nat.mul_pos hP.hP_near (by rw [hP.hcpNear_B2]; exact hP.hB2)) (by rw [hW3_near]; exact Nat.mul_pos hP.hQ hP.hW1)
  have hyI_le_2X : yI ≤ 2 * X := by
    dsimp only [yI, jLimit]; split_ifs
    · calc ((2 * X) / L - 1) * L ≤ ((2 * X) / L) * L := Nat.mul_le_mul_right L (Nat.sub_le _ 1)
        _ ≤ 2 * X := Nat.div_mul_le_self (2 * X) L
    · omega
  have hShift_le : X ≤ yI / 2 + L := by
    dsimp only [yI, jLimit]; split_ifs with h2LX
    · have hdiv_ge : 2 * X < ((2 * X) / L + 1) * L := by
        have hdm := Nat.div_add_mod (2 * X) L; have hml := Nat.mod_lt (2 * X) (by omega : 0 < L)
        have hmul : ((2 * X) / L + 1) * L = L * ((2 * X) / L) + L := by ring
        omega
      have h1 : 1 ≤ (2 * X) / L := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by omega)
      have h2 : ((2 * X) / L - 1) * L + 2 * L = ((2 * X) / L + 1) * L := by
        have : (2 * X) / L - 1 + 2 = (2 * X) / L + 1 := by omega
        calc ((2 * X) / L - 1) * L + 2 * L = ((2 * X) / L - 1 + 2) * L := by ring
          _ = ((2 * X) / L + 1) * L := by rw [this]
      have hev : 2 ∣ ((2 * X) / L - 1) * L := dvd_mul_of_dvd_right hL_ev _
      omega
    · omega
  -- Intermediate tapes & flags of `evalCompressedIntervalFn`:
  set T0 := List.replicate (numW1 * B1) false
  set r1 := stageH12IntFn 4 (T0, (cp, (X, L)))
  set r2 := stageH12BndFn 4 (r1.1, (cp, (X, L)))
  set r3 := stageH12IntFn 2 (r2.1, (cp, (X, L)))
  set r4 := stageH12BndFn 2 (r3.1, (cp, (X, L)))
  set r5 := stageH3OffFn (r4.1, (cp, (X, L)))
  set r6 := stageH3NearFn (r5.1, ((cpNear, (X, L)), (e, L2)))
  set T7 := stageHPFn (r6.1, ((cp, (X, L)), hpTriples))
  set F_I := merge6FlagsFn r1.2 r2.2 r3.2 r4.2 r5.2 r6.2
  have hT0_len : T0.length = numW1 * B1 := List.length_replicate ..
  -- Stage 1 (`H₁` interior)
  have h1 : r1.2.length ≤ 8 * B2 * Wset.card ∧ r1.1.length = numW1 * B1 ∧
      (∀ i < numW1, (X + i * W1) / W2 ∉ r1.2 → ∀ t < B1,
        r1.1.getD (i * B1 + t) false =
          xor (T0.getD (i * B1 + t) false)
            (syndromeBit W1 R2 P_f2 t (fun u =>
              decide ((if L ≤ X then multiPairConv (h12InteriorPairs 4 X L) (X + i * W1 + u - (X - L)) else 0) % 2 = 1)))) := by
    dsimp only [r1, stageH12IntFn]
    by_cases hLX : L ≤ X
    · simp only [hLX, decide_true, ↓reduceIte]
      have hW3x0 : W3 ∣ (X - L) := Nat.dvd_sub hP.hW3X hW3L
      have hpairs : ∀ p ∈ h12InteriorPairs 4 X L,
          (∀ a ∈ p.1, a < cpP cp * B2 * W3) ∧ (∀ b ∈ p.2, b < cpP cp * B2 * W3) := fun p hp =>
        ⟨fun a ha => lt_of_lt_of_le ((h12InteriorPairs_elem_lt (by decide) p hp).1 a ha).2 hP.h2L_le_cap,
         fun b hb => lt_of_lt_of_le ((h12InteriorPairs_elem_lt (by decide) p hp).2.1 b hb) hP.h2L_le_cap⟩
      have hmc := tmMultiPairConvXor_correct cp X L (X - L) A (h12InteriorPairs 4 X L) T0 hT0_len
        hP.hB1 hP.hW1W2 hP.hW2W3 hP.hW3X hW3L hW3x0 (Nat.sub_le X L) hpairs (hP.hPrec_H1Int hLX)
      refine ⟨le_trans hmc.2.1 (Nat.mul_le_mul_left _ (pairConv_overflow_card_le
        (f := PrimeMTM.rH1) (x0 := X - L) (N := 2 * n)
        (fun d => by rw [← rH12_four]; exact (h12InteriorPairs_conv_le (c := 4) (by decide) (by omega) hLX).1)
        (fun d hd => by
          have hlt := (h12InteriorPairs_conv_le (c := 4) (by decide) (by omega) hLX).2 hd
          have hpos : 1 ≤ X - L + d := by
            by_contra h0; have hz : X - L + d = 0 := by omega
            have hle := (h12InteriorPairs_conv_le (c := 4) (d := d) (by decide) (by omega) hLX).1
            rw [hz, rH12_zero] at hle; omega
          exact ⟨hpos, by have := hP.hXL_le_n; omega⟩)
        rH1_le_tau_all)), hmc.2.2.1, hmc.2.2.2⟩
    · simp only [hLX, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, hT0_len, fun i _ _ t _ => ?_⟩
      have hsb0 : syndromeBit W1 R2 P_f2 t (fun _ => false) = false := by unfold syndromeBit; simp
      simpa [Bool.xor_false] using (congrArg (xor (T0.getD (i * B1 + t) false)) hsb0).symm
  -- Stage 2 (`H₁` boundary)
  have h2 : r2.2.length ≤ 8 * B2 * Wset.card ∧ r2.1.length = numW1 * B1 ∧
      (∀ i < numW1, (X + i * W1) / W2 ∉ r2.2 → ∀ t < B1,
        r2.1.getD (i * B1 + t) false =
          xor (r1.1.getD (i * B1 + t) false)
            (syndromeBit W1 R2 P_f2 t (fun u =>
              decide (multiPairConv (h12BoundaryPair 4 X L) (X + i * W1 + u - (X / L) * L) % 2 = 1)))) := by
    dsimp only [r2, stageH12BndFn]
    have hW3x0 : W3 ∣ (X / L) * L := dvd_mul_of_dvd_right hW3L (X / L)
    have hpairs : ∀ p ∈ h12BoundaryPair 4 X L,
        (∀ a ∈ p.1, a < cpP cp * B2 * W3) ∧ (∀ b ∈ p.2, b < cpP cp * B2 * W3) := fun p hp =>
      ⟨fun a ha => lt_of_lt_of_le ((h12BoundaryPair_elem_lt (by decide) (by omega) p hp).1 a ha) hP.h2L_le_cap,
       fun b hb => lt_of_lt_of_le ((h12BoundaryPair_elem_lt (by decide) (by omega) p hp).2.1 b hb) hP.h2L_le_cap⟩
    have hmc := tmMultiPairConvXor_correct cp X L ((X / L) * L) A (h12BoundaryPair 4 X L) r1.1 h1.2.1
      hP.hB1 hP.hW1W2 hP.hW2W3 hP.hW3X hW3L hW3x0 (Nat.div_mul_le_self X L) hpairs hP.hPrec_H1Bnd
    refine ⟨le_trans hmc.2.1 (Nat.mul_le_mul_left _ (pairConv_overflow_card_le
      (f := PrimeMTM.rH1) (x0 := (X / L) * L) (N := 2 * n)
      (fun d => by rw [← rH12_four]; exact (h12BoundaryPair_conv_le (c := 4) (by decide) (by omega)).1)
      (fun d hd => by
        have hlt := (h12BoundaryPair_conv_le (c := 4) (by decide) (by omega)).2 hd
        have hpos : 1 ≤ (X / L) * L + d := by
          by_contra h0; have hz : (X / L) * L + d = 0 := by omega
          have hle := (h12BoundaryPair_conv_le (c := 4) (X := X) (L := L) (d := d) (by decide) (by omega)).1
          rw [hz, rH12_zero] at hle; omega
        exact ⟨hpos, by have := hP.hXL_le_n; omega⟩)
      rH1_le_tau_all)), hmc.2.2.1, hmc.2.2.2⟩
  -- Stage 3 (`H₂` interior)
  have h3 : r3.2.length ≤ 8 * B2 * Wset.card ∧ r3.1.length = numW1 * B1 ∧
      (∀ i < numW1, (X + i * W1) / W2 ∉ r3.2 → ∀ t < B1,
        r3.1.getD (i * B1 + t) false =
          xor (r2.1.getD (i * B1 + t) false)
            (syndromeBit W1 R2 P_f2 t (fun u =>
              decide ((if L ≤ X then multiPairConv (h12InteriorPairs 2 X L) (X + i * W1 + u - (X - L)) else 0) % 2 = 1)))) := by
    dsimp only [r3, stageH12IntFn]
    by_cases hLX : L ≤ X
    · simp only [hLX, decide_true, ↓reduceIte]
      have hW3x0 : W3 ∣ (X - L) := Nat.dvd_sub hP.hW3X hW3L
      have hpairs : ∀ p ∈ h12InteriorPairs 2 X L,
          (∀ a ∈ p.1, a < cpP cp * B2 * W3) ∧ (∀ b ∈ p.2, b < cpP cp * B2 * W3) := fun p hp =>
        ⟨fun a ha => lt_of_lt_of_le ((h12InteriorPairs_elem_lt (by decide) p hp).1 a ha).2 hP.h2L_le_cap,
         fun b hb => lt_of_lt_of_le ((h12InteriorPairs_elem_lt (by decide) p hp).2.1 b hb) hP.h2L_le_cap⟩
      have hmc := tmMultiPairConvXor_correct cp X L (X - L) A (h12InteriorPairs 2 X L) r2.1 h2.2.1
        hP.hB1 hP.hW1W2 hP.hW2W3 hP.hW3X hW3L hW3x0 (Nat.sub_le X L) hpairs (hP.hPrec_H2Int hLX)
      refine ⟨le_trans hmc.2.1 (Nat.mul_le_mul_left _ (pairConv_overflow_card_le
        (f := PrimeMTM.rH2) (x0 := X - L) (N := 2 * n)
        (fun d => by rw [← rH12_two]; exact (h12InteriorPairs_conv_le (c := 2) (by decide) (by omega) hLX).1)
        (fun d hd => by
          have hlt := (h12InteriorPairs_conv_le (c := 2) (by decide) (by omega) hLX).2 hd
          have hpos : 1 ≤ X - L + d := by
            by_contra h0; have hz : X - L + d = 0 := by omega
            have hle := (h12InteriorPairs_conv_le (c := 2) (d := d) (by decide) (by omega) hLX).1
            rw [hz, rH12_zero] at hle; omega
          exact ⟨hpos, by have := hP.hXL_le_n; omega⟩)
        rH2_le_tau_all)), hmc.2.2.1, hmc.2.2.2⟩
    · simp only [hLX, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, h2.2.1, fun i _ _ t _ => ?_⟩
      have hsb0 : syndromeBit W1 R2 P_f2 t (fun _ => false) = false := by unfold syndromeBit; simp
      simpa [Bool.xor_false] using (congrArg (xor (r2.1.getD (i * B1 + t) false)) hsb0).symm
  -- Stage 4 (`H₂` boundary)
  have h4 : r4.2.length ≤ 8 * B2 * Wset.card ∧ r4.1.length = numW1 * B1 ∧
      (∀ i < numW1, (X + i * W1) / W2 ∉ r4.2 → ∀ t < B1,
        r4.1.getD (i * B1 + t) false =
          xor (r3.1.getD (i * B1 + t) false)
            (syndromeBit W1 R2 P_f2 t (fun u =>
              decide (multiPairConv (h12BoundaryPair 2 X L) (X + i * W1 + u - (X / L) * L) % 2 = 1)))) := by
    dsimp only [r4, stageH12BndFn]
    have hW3x0 : W3 ∣ (X / L) * L := dvd_mul_of_dvd_right hW3L (X / L)
    have hpairs : ∀ p ∈ h12BoundaryPair 2 X L,
        (∀ a ∈ p.1, a < cpP cp * B2 * W3) ∧ (∀ b ∈ p.2, b < cpP cp * B2 * W3) := fun p hp =>
      ⟨fun a ha => lt_of_lt_of_le ((h12BoundaryPair_elem_lt (by decide) (by omega) p hp).1 a ha) hP.h2L_le_cap,
       fun b hb => lt_of_lt_of_le ((h12BoundaryPair_elem_lt (by decide) (by omega) p hp).2.1 b hb) hP.h2L_le_cap⟩
    have hmc := tmMultiPairConvXor_correct cp X L ((X / L) * L) A (h12BoundaryPair 2 X L) r3.1 h3.2.1
      hP.hB1 hP.hW1W2 hP.hW2W3 hP.hW3X hW3L hW3x0 (Nat.div_mul_le_self X L) hpairs hP.hPrec_H2Bnd
    refine ⟨le_trans hmc.2.1 (Nat.mul_le_mul_left _ (pairConv_overflow_card_le
      (f := PrimeMTM.rH2) (x0 := (X / L) * L) (N := 2 * n)
      (fun d => by rw [← rH12_two]; exact (h12BoundaryPair_conv_le (c := 2) (by decide) (by omega)).1)
      (fun d hd => by
        have hlt := (h12BoundaryPair_conv_le (c := 2) (by decide) (by omega)).2 hd
        have hpos : 1 ≤ (X / L) * L + d := by
          by_contra h0; have hz : (X / L) * L + d = 0 := by omega
          have hle := (h12BoundaryPair_conv_le (c := 2) (X := X) (L := L) (d := d) (by decide) (by omega)).1
          rw [hz, rH12_zero] at hle; omega
        exact ⟨hpos, by have := hP.hXL_le_n; omega⟩)
      rH2_le_tau_all)), hmc.2.2.1, hmc.2.2.2⟩
  -- Stage 5 (`H₃` off-diagonal)
  have h5 : r5.2.length ≤ 8 * B2 * Wset.card ∧ r5.1.length = numW1 * B1 ∧
      (∀ i < numW1, (X + i * W1) / W2 ∉ r5.2 → ∀ t < B1,
        r5.1.getD (i * B1 + t) false =
          xor (r4.1.getD (i * B1 + t) false)
            (syndromeBit W1 R2 P_f2 t (fun u =>
              decide ((if 2 * L ≤ 2 * X then multiPairConv (h3OffDiagPairs X L) (X + i * W1 + u - (X - L / 2)) else 0) % 2 = 1)))) := by
    dsimp only [r5, stageH3OffFn]
    by_cases h2LX : 2 * L ≤ 2 * X
    · simp only [h2LX, decide_true, ↓reduceIte]
      have hW3x0 : W3 ∣ (X - L / 2) := Nat.dvd_sub hP.hW3X hW3_L2
      have hpairs : ∀ p ∈ h3OffDiagPairs X L,
          (∀ a ∈ p.1, a < cpP cp * B2 * W3) ∧ (∀ b ∈ p.2, b < cpP cp * B2 * W3) := fun p hp =>
        ⟨fun a ha => lt_of_lt_of_le ((h3OffDiagPairs_elem_lt hP.hL_ev p hp).1 a ha) hP.h2L_le_cap,
         fun b hb => lt_of_lt_of_le ((h3OffDiagPairs_elem_lt hP.hL_ev p hp).2.1 b hb) hP.h2L_le_cap⟩
      have hmc := tmMultiPairConvXor_correct cp X L (X - L / 2) A (h3OffDiagPairs X L) r4.1 h4.2.1
        hP.hB1 hP.hW1W2 hP.hW2W3 hP.hW3X hW3L hW3x0 (Nat.sub_le X (L / 2)) hpairs (hP.hPrec_H3Off h2LX)
      refine ⟨le_trans hmc.2.1 (Nat.mul_le_mul_left _ (pairConv_overflow_card_le
        (f := PrimeMTM.rH3) (x0 := X - L / 2) (N := 2 * n)
        (fun d => (h3OffDiagPairs_conv_le hP.hL hP.hL_ev h2LX).1)
        (fun d hd => by
          have hrg := (h3OffDiagPairs_conv_le hP.hL hP.hL_ev h2LX).2 hd
          exact ⟨hrg.1, by have := hP.hXL_le_n; omega⟩)
        rH3_le_tau_all)), hmc.2.2.1, hmc.2.2.2⟩
    · simp only [h2LX, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, h4.2.1, fun i _ _ t _ => ?_⟩
      have hsb0 : syndromeBit W1 R2 P_f2 t (fun _ => false) = false := by unfold syndromeBit; simp
      simpa [Bool.xor_false] using (congrArg (xor (r4.1.getD (i * B1 + t) false)) hsb0).symm
  -- Stage 6 (`H₃` near-diagonal off-diagonal + diagonal)
  let nearOffDiagCount : ℕ → ℕ := fun m =>
    ∑ w ∈ Finset.range (2 * 2 ^ e),
      ∑ σ ∈ Finset.range (2 ^ e), ∑ σ' ∈ Finset.range (2 ^ e),
        if σ' < σ ∧ 2 * σ - σ' - 1 = w ∧ (yI + w * L2) / 2 ≤ m then
          listConv
            (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L)))
            (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2))
            (m - (yI + w * L2) / 2)
        else 0
  have h6 : r6.2.length ≤ 32 * B2 * Wset.card ∧ r6.1.length = numW1 * B1 ∧
      (∀ i < numW1, (X + i * W1) / W2 ∉ r6.2 → ∀ t < B1,
        r6.1.getD (i * B1 + t) false =
          xor (r5.1.getD (i * B1 + t) false)
            (syndromeBit W1 R2 P_f2 t (fun u =>
              decide ((nearOffDiagCount (X + i * W1 + u) +
                (h3DiagPoints X L yI (2 ^ e) L2).count (X + i * W1 + u)) % 2 = 1)))) := by
    have hnear := h3NearOffDiagFn_correct cpNear X L yI e L2 A_near A_sum r5.1
      (by rw [hP.hcpNear_W1, hP.hcpNear_B1]; exact h5.2.1)
      (by rw [hP.hcpNear_W1]; exact hP.hW1) (by rw [hP.hcpNear_Q]; exact hP.hQ)
      (by rw [hP.hcpNear_B2]; exact hP.hB2)
      hP.hP_near hP.hPJ_near hP.he
      (by rw [hP.hcpNear_W1, hP.hcpNear_W2]; exact hP.hW1W2)
      (by rw [hP.hcpNear_W2, hW3_near]; exact hP.hW2W3)
      (by rw [hW3_near]; exact hP.hW3X) (by rw [hW3_near]; exact hW3L) h2W3yI hP.h2W3L2
      hyI_le_2X hP.hL2_eq hP.hus_A hP.hvs_A hP.hus_sum hP.hvs_sum hP.hPrec_H3Near
    dsimp only at hnear
    set nearRes := h3NearOffDiagFn (r5.1, ((cpNear, (X, (L, yI))), (e, L2)))
    have hdiag := tmXorPointsIntoTape_correct X L (cpW1 cpNear) (cpB1 cpNear) (cpR2 cpNear) (cpPf2 cpNear)
      (by rw [hP.hcpNear_W1]; exact hP.hW1) (by rw [hP.hcpNear_W1]; exact hW1L) nearRes.1 hnear.2.2.1 (h3DiagPoints X L yI (2 ^ e) L2)
    dsimp only at hdiag
    have hr6_1 : r6.1 = xorPointsIntoTapeFn (nearRes.1, (((X, (L, cpW1 cpNear)), (cpB1 cpNear, (cpR2 cpNear, cpPf2 cpNear))), h3DiagPoints X L yI (2 ^ e) L2)) := rfl
    have hr6_2 : r6.2 = nearRes.2 := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hr6_2]
      have hcard_le : ((Finset.range (2 * X + 2 * L)).filter (fun m0 => 2 ^ cpR4 cpNear ≤ cpW1 cpNear * PrimeMTM.rH3 m0)).card ≤ Wset.card := by
        refine Finset.card_le_card fun m0 hm0 => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hm0
        rw [hP.hcpNear_R4, hP.hcpNear_W1] at hm0
        have hm1 : 1 ≤ m0 := by
          by_contra h0; have hz : m0 = 0 := by omega
          have h2R : 1 ≤ 2 ^ cpR4 cp := Nat.one_le_two_pow
          rw [hz, rH3_zero, mul_zero] at hm0; omega
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm1, by have := hP.hXL_le_n; omega⟩,
          le_trans hm0.2 (Nat.mul_le_mul_left W1 (rH3_le_tau_all m0))⟩
      rw [hP.hcpNear_B2] at hnear
      exact le_trans hnear.2.1 (Nat.mul_le_mul_left (32 * B2) hcard_le)
    · rw [hr6_1, hdiag.1, hP.hcpNear_W1, hP.hcpNear_B1]
    · intro i hi hunf t ht
      rw [hr6_1]
      have hd := hdiag.2 i (by rw [hP.hcpNear_W1]; exact hi) t (by rw [hP.hcpNear_B1]; exact ht)
      have hn' := hnear.2.2.2 i (by rw [hP.hcpNear_W1]; exact hi)
        (by rw [hP.hcpNear_W1, hP.hcpNear_W2]; exact hunf) t (by rw [hP.hcpNear_B1]; exact ht)
      have hidx : i * B1 + t = i * cpB1 cpNear + t := by rw [hP.hcpNear_B1]
      rw [hidx, hd, hn', Bool.xor_assoc, hP.hcpNear_W1, hP.hcpNear_B1, hP.hcpNear_R2, hP.hcpNear_Pf2, syndromeBit_xor]
      congr 2; funext u; exact xor_decide_mod2 _ _
  -- Stage 7 (Higher-power triples XOR)
  have h7 := tmXorPointsIntoTape_correct X L W1 B1 R2 P_f2 hP.hW1 hW1L r6.1 h6.2.1 hpTriples
  dsimp only at h7
  -- Combine all 7 stages!
  have hF_strict : F_I.Pairwise (· < ·) := sortDedupNat_strict _
  have hF_len : F_I.length ≤ 72 * B2 * Wset.card := by
    dsimp only [F_I, merge6FlagsFn]
    refine le_trans (sortDedupNat_length_le _) ?_
    simp only [List.length_append, List.nil_append]
    have hsum : 8 * B2 * Wset.card + 8 * B2 * Wset.card + 8 * B2 * Wset.card + 8 * B2 * Wset.card +
        8 * B2 * Wset.card + 32 * B2 * Wset.card = 72 * B2 * Wset.card := by ring
    linarith only [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, hsum]
  refine ⟨hF_strict, hF_len, h7.1, fun i hi hunf t ht => ?_⟩
  have hmem_F : ∀ x, x ∈ F_I ↔ x ∈ r1.2 ∨ x ∈ r2.2 ∨ x ∈ r3.2 ∨ x ∈ r4.2 ∨ x ∈ r5.2 ∨ x ∈ r6.2 := fun x => by
    dsimp only [F_I, merge6FlagsFn]
    rw [sortDedupNat_mem]; simp only [List.mem_append, List.nil_append]; tauto
  have hnot : (X + i * W1) / W2 ∉ r1.2 ∧ (X + i * W1) / W2 ∉ r2.2 ∧ (X + i * W1) / W2 ∉ r3.2 ∧
      (X + i * W1) / W2 ∉ r4.2 ∧ (X + i * W1) / W2 ∉ r5.2 ∧ (X + i * W1) / W2 ∉ r6.2 := by
    have h := (hmem_F ((X + i * W1) / W2)).not.mp hunf; tauto
  have hT0_false : T0.getD (i * B1 + t) false = false := by
    dsimp only [T0]; rw [List.getD_eq_getElem?_getD]
    by_cases hlt : i * B1 + t < numW1 * B1
    · simp [hlt]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  change (stageHPFn (r6.1, ((cp, (X, L)), hpTriples))).getD (i * B1 + t) false = _
  dsimp only [stageHPFn]
  rw [h7.2 i hi t ht, h6.2.2 i hi hnot.2.2.2.2.2 t ht, h5.2.2 i hi hnot.2.2.2.2.1 t ht,
      h4.2.2 i hi hnot.2.2.2.1 t ht, h3.2.2 i hi hnot.2.2.1 t ht, h2.2.2 i hi hnot.2.1 t ht,
      h1.2.2 i hi hnot.1 t ht, hT0_false, Bool.false_xor]
  rw [syndromeBit_xor, syndromeBit_xor, syndromeBit_xor, syndromeBit_xor, syndromeBit_xor, syndromeBit_xor]
  unfold syndromeBit
  refine congrArg (fun k => decide (k % 2 = 1)) (Finset.sum_congr rfl fun u hu => ?_)
  have hu_lt : u < W1 := Finset.mem_range.mp hu
  set m := X + i * W1 + u
  have hm_lo : X ≤ m := by dsimp only [m]; omega
  have hm_hi : m < X + L := by
    have h1' : (i + 1) * W1 ≤ numW1 * W1 := Nat.mul_le_mul_right W1 hi
    have h2' : numW1 * W1 ≤ L := Nat.div_mul_le_self L W1
    have h3' : (i + 1) * W1 = i * W1 + W1 := by ring
    dsimp only [m]; omega
  have hbit : xor (xor (xor (xor (xor
      (decide ((if L ≤ X then multiPairConv (h12InteriorPairs 4 X L) (m - (X - L)) else 0) % 2 = 1))
      (decide (multiPairConv (h12BoundaryPair 4 X L) (m - (X / L) * L) % 2 = 1)))
      (decide ((if L ≤ X then multiPairConv (h12InteriorPairs 2 X L) (m - (X - L)) else 0) % 2 = 1)))
      (decide (multiPairConv (h12BoundaryPair 2 X L) (m - (X / L) * L) % 2 = 1)))
      (decide ((if 2 * L ≤ 2 * X then multiPairConv (h3OffDiagPairs X L) (m - (X - L / 2)) else 0) % 2 = 1)))
      (xor (decide ((nearOffDiagCount m + (h3DiagPoints X L yI (2 ^ e) L2).count m) % 2 = 1))
           (decide (hpTriples.count m % 2 = 1))) = oddSquarePrimeIndicator m := by
    rw [xor_decide_mod2, xor_decide_mod2, xor_decide_mod2, xor_decide_mod2, xor_decide_mod2, xor_decide_mod2]
    have hH1 : (if L ≤ X then multiPairConv (h12InteriorPairs 4 X L) (m - (X - L)) else 0) +
        multiPairConv (h12BoundaryPair 4 X L) (m - (X / L) * L) = PrimeMTM.rH1 m := by
      rw [← rH12_four]; exact h12_single_boundary_partition (by decide) (by omega) hm_lo hm_hi
    have hH2 : (if L ≤ X then multiPairConv (h12InteriorPairs 2 X L) (m - (X - L)) else 0) +
        multiPairConv (h12BoundaryPair 2 X L) (m - (X / L) * L) = PrimeMTM.rH2 m := by
      rw [← rH12_two]; exact h12_single_boundary_partition (by decide) (by omega) hm_lo hm_hi
    have hH3 : (if 2 * L ≤ 2 * X then multiPairConv (h3OffDiagPairs X L) (m - (X - L / 2)) else 0) +
        (nearOffDiagCount m + (h3DiagPoints X L yI (2 ^ e) L2).count m) = PrimeMTM.rH3 m := by
      rw [h3DiagPoints_count hyI_ev hL2_ev hm_lo hm_hi, ← add_assoc]
      exact h3_interval_partition hP.hL hP.hL_ev hL2_pos hL2_ev hm_lo hm_hi hP.hNear_cover
    have htot : ((if L ≤ X then multiPairConv (h12InteriorPairs 4 X L) (m - (X - L)) else 0) +
          multiPairConv (h12BoundaryPair 4 X L) (m - (X / L) * L) +
          (if L ≤ X then multiPairConv (h12InteriorPairs 2 X L) (m - (X - L)) else 0) +
          multiPairConv (h12BoundaryPair 2 X L) (m - (X / L) * L) +
          (if 2 * L ≤ 2 * X then multiPairConv (h3OffDiagPairs X L) (m - (X - L / 2)) else 0) +
          (nearOffDiagCount m + (h3DiagPoints X L yI (2 ^ e) L2).count m + hpTriples.count m)) =
        PrimeMTM.rH1 m + PrimeMTM.rH2 m + PrimeMTM.rH3 m + higherPowerCount m := by
      rw [hhp m hm_hi]; linarith only [hH1, hH2, hH3]
    rw [htot, harvey_oddSquarePrime_mod2 m]
    cases oddSquarePrimeIndicator m <;> rfl
  -- Note `xor` nesting from `syndromeBit_xor` is left-associated across the 6 steps!
  have hbit' : xor (xor (xor (xor (xor (xor
      (decide ((if L ≤ X then multiPairConv (h12InteriorPairs 4 X L) (m - (X - L)) else 0) % 2 = 1))
      (decide (multiPairConv (h12BoundaryPair 4 X L) (m - (X / L) * L) % 2 = 1)))
      (decide ((if L ≤ X then multiPairConv (h12InteriorPairs 2 X L) (m - (X - L)) else 0) % 2 = 1)))
      (decide (multiPairConv (h12BoundaryPair 2 X L) (m - (X / L) * L) % 2 = 1)))
      (decide ((if 2 * L ≤ 2 * X then multiPairConv (h3OffDiagPairs X L) (m - (X - L / 2)) else 0) % 2 = 1)))
      (decide ((nearOffDiagCount m + (h3DiagPoints X L yI (2 ^ e) L2).count m) % 2 = 1)))
      (decide (hpTriples.count m % 2 = 1)) = oddSquarePrimeIndicator m := by
    rw [← Bool.xor_assoc] at hbit; exact hbit
  dsimp only [m] at hbit'
  dsimp only
  simp only [hbit']

/-- **Headline Correctness Theorem (Remark 4 — Arbitrary Aligned Interval `[X, X + L)`):**
For every `W₂`-block `j ∉ F_I` inside `[X, X + L)` and every `W₁`-subblock `i` inside `B_j`
and channel `t < B₁`, the output syndrome bit equals the exact `Φ`-syndrome of
`oddSquarePrimeIndicator` (`A(m) = [∃ a odd, p odd prime, m = a^2 * p]`) on `[X + i W₁, X + (i+1) W₁)`. -/
theorem tmEvalCompressedInterval_correct
    (cp cpNear : ConvParams) (X L e L2 n A A_near A_sum : ℕ) (hpTriples : List ℕ)
    (hP : EvalIntervalPrec cp cpNear X L e L2 n A A_near A_sum)
    (hhp : ∀ m < X + L, hpTriples.count m = higherPowerCount m) :
    let out := evalCompressedIntervalFn (((cp, cpNear), ((X, L), (e, L2))), hpTriples)
    out.2.Pairwise (· < ·) ∧
    out.1.length = (L / cpW1 cp) * cpB1 cp ∧
    (∀ i < L / cpW1 cp, (X + i * cpW1 cp) / cpW2 cp ∉ out.2 → ∀ t < cpB1 cp,
      out.1.getD (i * cpB1 cp + t) false =
        syndromeBit (cpW1 cp) (cpR2 cp) (cpPf2 cp) t
          (fun u => oddSquarePrimeIndicator (X + i * cpW1 cp + u))) := by
  have h := evalCompressedIntervalFn_core cp cpNear X L e L2 n A A_near A_sum hpTriples hP hhp
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- **Headline Markov Overflow Bound (Remark 4 — Eq. (4.17)):**
The number of flagged `W₂`-blocks `|F_I|` is bounded by
`72 * B₂ * ((2 * n) * (log(2 * n) + 1)^3) / (2^R₄ / W₁)^2`
(using `rH1_le_tau`, `rH2_le_tau`, `rH3_le_tau`, and `PrimeMTM.sum_tau_sq_le`). -/
theorem tmEvalCompressedInterval_overflow_le
    (cp cpNear : ConvParams) (X L e L2 n A A_near A_sum : ℕ) (hpTriples : List ℕ)
    (hP : EvalIntervalPrec cp cpNear X L e L2 n A A_near A_sum)
    (hhp : ∀ m < X + L, hpTriples.count m = higherPowerCount m) :
    let out := evalCompressedIntervalFn (((cp, cpNear), ((X, L), (e, L2))), hpTriples)
    (out.2.length : ℝ) ≤
      72 * (cpB2 cp : ℝ) * ((2 * n : ℝ) * (Real.log (2 * n : ℝ) + 1) ^ 3) /
        ((2 ^ cpR4 cp : ℝ) / (cpW1 cp : ℝ)) ^ 2 := by
  have h := evalCompressedIntervalFn_core cp cpNear X L e L2 n A A_near A_sum hpTriples hP hhp
  have hnat : ((evalCompressedIntervalFn (((cp, cpNear), ((X, L), (e, L2))), hpTriples)).2.length : ℝ) ≤
      72 * (cpB2 cp : ℝ) *
        (((Finset.Icc 1 (2 * n)).filter (fun m => 2 ^ cpR4 cp ≤ cpW1 cp * PrimeMTM.tau m)).card : ℝ) := by
    exact_mod_cast h.2.1
  have hmk := tau_overflow_witness_card_le_real (N := 2 * n) (W1 := cpW1 cp) (R4 := cpR4 cp)
    (by have := hP.hn; omega) hP.hW1
  have hcast : ((2 * n : ℕ) : ℝ) = (2 * n : ℝ) := by push_cast; rfl
  rw [hcast] at hmk
  have hnn : (0 : ℝ) ≤ 72 * (cpB2 cp : ℝ) := by positivity
  calc ((evalCompressedIntervalFn (((cp, cpNear), ((X, L), (e, L2))), hpTriples)).2.length : ℝ)
      ≤ 72 * (cpB2 cp : ℝ) *
          (((Finset.Icc 1 (2 * n)).filter (fun m => 2 ^ cpR4 cp ≤ cpW1 cp * PrimeMTM.tau m)).card : ℝ) := hnat
    _ ≤ 72 * (cpB2 cp : ℝ) *
          (((2 * n : ℝ) * (Real.log (2 * n : ℝ) + 1) ^ 3) / ((2 ^ cpR4 cp : ℝ) / (cpW1 cp : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hmk hnn
    _ = 72 * (cpB2 cp : ℝ) * ((2 * n : ℝ) * (Real.log (2 * n : ℝ) + 1) ^ 3) /
          ((2 ^ cpR4 cp : ℝ) / (cpW1 cp : ℝ)) ^ 2 := by ring

/-- **Headline Correctness Theorem (Proposition 1 — Segment `S_s = [s L₁, (s + 1) L₁)`):** -/
theorem tmEvalCompressedSegment_correct
    (cp cpNear : ConvParams) (s L1 e L2 n A A_near A_sum : ℕ) (hpTriples : List ℕ)
    (hP : EvalIntervalPrec cp cpNear (s * L1) L1 e L2 n A A_near A_sum)
    (hhp : ∀ m < s * L1 + L1, hpTriples.count m = higherPowerCount m) :
    let out := evalCompressedSegmentFn (((cp, cpNear), ((s, L1), (e, L2))), hpTriples)
    out.2.Pairwise (· < ·) ∧
    out.1.length = (L1 / cpW1 cp) * cpB1 cp ∧
    (∀ i < L1 / cpW1 cp, (s * L1 + i * cpW1 cp) / cpW2 cp ∉ out.2 → ∀ t < cpB1 cp,
      out.1.getD (i * cpB1 cp + t) false =
        syndromeBit (cpW1 cp) (cpR2 cp) (cpPf2 cp) t
          (fun u => oddSquarePrimeIndicator (s * L1 + i * cpW1 cp + u))) :=
  tmEvalCompressedInterval_correct cp cpNear (s * L1) L1 e L2 n A A_near A_sum hpTriples hP hhp

/-- **Headline Markov Overflow Bound (Proposition 1 — Segment `S_s`):** -/
theorem tmEvalCompressedSegment_overflow_le
    (cp cpNear : ConvParams) (s L1 e L2 n A A_near A_sum : ℕ) (hpTriples : List ℕ)
    (hP : EvalIntervalPrec cp cpNear (s * L1) L1 e L2 n A A_near A_sum)
    (hhp : ∀ m < s * L1 + L1, hpTriples.count m = higherPowerCount m) :
    let out := evalCompressedSegmentFn (((cp, cpNear), ((s, L1), (e, L2))), hpTriples)
    (out.2.length : ℝ) ≤
      72 * (cpB2 cp : ℝ) * ((2 * n : ℝ) * (Real.log (2 * n : ℝ) + 1) ^ 3) /
        ((2 ^ cpR4 cp : ℝ) / (cpW1 cp : ℝ)) ^ 2 :=
  tmEvalCompressedInterval_overflow_le cp cpNear (s * L1) L1 e L2 n A A_near A_sum hpTriples hP hhp

/-! ## Section 2: `FinTM2` Stage Machines, `tmEvalCompressedInterval`, and `tmEvalCompressedSegment` -/

/-- Encoding for outer stage inputs `(T_in, (cp, (X, L)))`. -/
abbrev OuterStageIn := FlatSyndromeTape × (ConvParams × (ℕ × ℕ))
abbrev outerStageInEnc : OuterStageIn → List Bool :=
  pairBitEnc flatSyndromeTapeEnc (pairBitEnc convParamsEnc nat2Enc)

-- Stage 1/3: `tmStageH12Int c M`
noncomputable def sh12i_mTin := TM2Spec.fst flatSyndromeTapeEnc (pairBitEnc convParamsEnc nat2Enc)
noncomputable def sh12i_mArg := TM2Spec.snd flatSyndromeTapeEnc (pairBitEnc convParamsEnc nat2Enc)
noncomputable def sh12i_mCp := TM2Spec.comp sh12i_mArg (TM2Spec.fst convParamsEnc nat2Enc)
noncomputable def sh12i_mXL := TM2Spec.comp sh12i_mArg (TM2Spec.snd convParamsEnc nat2Enc)
noncomputable def sh12i_mX := TM2Spec.comp sh12i_mXL (TM2Spec.fst natEnc natEnc)
noncomputable def sh12i_mL := TM2Spec.comp sh12i_mXL (TM2Spec.snd natEnc natEnc)
noncomputable def sh12i_mCond := TM2Spec.comp (TM2Spec.pair sh12i_mL sh12i_mX) tmNatLe
noncomputable def sh12i_mX0 := TM2Spec.comp (TM2Spec.pair sh12i_mX sh12i_mL) tmNatSub
noncomputable def sh12i_mParams := TM2Spec.pair sh12i_mCp (TM2Spec.pair sh12i_mX (TM2Spec.pair sh12i_mL sh12i_mX0))
noncomputable def sh12i_mPairs (c : ℕ) (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.const outerStageInEnc natEnc c) sh12i_mXL) (tmGenH12InteriorPairs M)
noncomputable def sh12i_mThen (c : ℕ) (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair sh12i_mTin (TM2Spec.pair sh12i_mParams (sh12i_mPairs c M))) (tmMultiPairConvXor M)
noncomputable def sh12i_mElse := TM2Spec.pair sh12i_mTin (TM2Spec.const outerStageInEnc (listBitEnc natEnc) [])

noncomputable def tmStageH12Int (c : ℕ)
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec outerStageInEnc multiConvOutEnc (stageH12IntFn c) :=
  tmSpecCongr (TM2Spec.cond sh12i_mCond (sh12i_mThen c M) sh12i_mElse) (fun _ => rfl)

attribute [irreducible] tmStageH12Int

-- Stage 2/4: `tmStageH12Bnd c M`
noncomputable def sh12b_mK := TM2Spec.comp (TM2Spec.pair sh12i_mX sh12i_mL) tmNatDiv
noncomputable def sh12b_mX0 (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair sh12b_mK sh12i_mL) (tmNatMul M)
noncomputable def sh12b_mParams (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.pair sh12i_mCp (TM2Spec.pair sh12i_mX (TM2Spec.pair sh12i_mL (sh12b_mX0 M)))
noncomputable def sh12b_mPairs (c : ℕ) (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.const outerStageInEnc natEnc c) sh12i_mXL) (tmGenH12BoundaryPair M)

noncomputable def tmStageH12Bnd (c : ℕ)
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec outerStageInEnc multiConvOutEnc (stageH12BndFn c) :=
  tmSpecCongr
    (TM2Spec.comp (TM2Spec.pair sh12i_mTin (TM2Spec.pair (sh12b_mParams M) (sh12b_mPairs c M)))
      (tmMultiPairConvXor M))
    (fun _ => rfl)

attribute [irreducible] tmStageH12Bnd

-- Stage 5: `tmStageH3Off M`
noncomputable def sh3o_m2X := TM2Spec.comp (TM2Spec.pair sh12i_mX sh12i_mX) tmNatAdd
noncomputable def sh3o_m2L := TM2Spec.comp (TM2Spec.pair sh12i_mL sh12i_mL) tmNatAdd
noncomputable def sh3o_mCond := TM2Spec.comp (TM2Spec.pair sh3o_m2L sh3o_m2X) tmNatLe
noncomputable def sh3o_mL2 := TM2Spec.comp sh12i_mL tmNatShiftR1
noncomputable def sh3o_mX0 := TM2Spec.comp (TM2Spec.pair sh12i_mX sh3o_mL2) tmNatSub
noncomputable def sh3o_mParams := TM2Spec.pair sh12i_mCp (TM2Spec.pair sh12i_mX (TM2Spec.pair sh12i_mL sh3o_mX0))
noncomputable def sh3o_mPairs (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp sh12i_mXL (tmGenH3OffDiagPairs M)
noncomputable def sh3o_mThen (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair sh12i_mTin (TM2Spec.pair sh3o_mParams (sh3o_mPairs M))) (tmMultiPairConvXor M)

noncomputable def tmStageH3Off
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec outerStageInEnc multiConvOutEnc stageH3OffFn :=
  tmSpecCongr (TM2Spec.cond sh3o_mCond (sh3o_mThen M) sh12i_mElse) (fun q => by
    dsimp only [stageH3OffFn, sh3o_mCond, sh3o_m2L, sh3o_m2X, sh3o_mThen, sh3o_mParams, sh3o_mX0,
      sh3o_mL2, sh3o_mPairs, sh12i_mElse, sh12i_mTin, sh12i_mArg, sh12i_mCp, sh12i_mXL, sh12i_mX, sh12i_mL]
    rw [show q.2.2.2 + q.2.2.2 = 2 * q.2.2.2 by omega, show q.2.2.1 + q.2.2.1 = 2 * q.2.2.1 by omega])

attribute [irreducible] tmStageH3Off

-- Stage 6: `tmStageH3Near M`
abbrev NearStageIn := FlatSyndromeTape × ((ConvParams × (ℕ × ℕ)) × (ℕ × ℕ))
abbrev nearStageInEnc : NearStageIn → List Bool :=
  pairBitEnc flatSyndromeTapeEnc (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) nat2Enc)

noncomputable def sh3n_mTin := TM2Spec.fst flatSyndromeTapeEnc (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) nat2Enc)
noncomputable def sh3n_mArg := TM2Spec.snd flatSyndromeTapeEnc (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) nat2Enc)
noncomputable def sh3n_mCpXL := TM2Spec.comp sh3n_mArg (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) nat2Enc)
noncomputable def sh3n_mEL2 := TM2Spec.comp sh3n_mArg (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) nat2Enc)
noncomputable def sh3n_mCp := TM2Spec.comp sh3n_mCpXL (TM2Spec.fst convParamsEnc nat2Enc)
noncomputable def sh3n_mXL := TM2Spec.comp sh3n_mCpXL (TM2Spec.snd convParamsEnc nat2Enc)
noncomputable def sh3n_mX := TM2Spec.comp sh3n_mXL (TM2Spec.fst natEnc natEnc)
noncomputable def sh3n_mL := TM2Spec.comp sh3n_mXL (TM2Spec.snd natEnc natEnc)
noncomputable def sh3n_mE := TM2Spec.comp sh3n_mEL2 (TM2Spec.fst natEnc natEnc)
noncomputable def sh3n_mL2 := TM2Spec.comp sh3n_mEL2 (TM2Spec.snd natEnc natEnc)
noncomputable def sh3n_m2X := TM2Spec.comp (TM2Spec.pair sh3n_mX sh3n_mX) tmNatAdd
noncomputable def sh3n_m2L := TM2Spec.comp (TM2Spec.pair sh3n_mL sh3n_mL) tmNatAdd
noncomputable def sh3n_mCond := TM2Spec.comp (TM2Spec.pair sh3n_m2L sh3n_m2X) tmNatLe
noncomputable def sh3n_m1 := TM2Spec.const nearStageInEnc natEnc 1
noncomputable def sh3n_m0 := TM2Spec.const nearStageInEnc natEnc 0
noncomputable def sh3n_mSub := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair sh3n_m2X sh3n_mL) tmNatDiv) sh3n_m1) tmNatSub
noncomputable def sh3n_mJLim := TM2Spec.cond sh3n_mCond sh3n_mSub sh3n_m0
noncomputable def sh3n_mYI (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair sh3n_mJLim sh3n_mL) (tmNatMul M)
noncomputable def sh3n_mNearIn (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.pair sh3n_mTin (TM2Spec.pair (TM2Spec.pair sh3n_mCp (TM2Spec.pair sh3n_mX (TM2Spec.pair sh3n_mL (sh3n_mYI M)))) sh3n_mEL2)
noncomputable def sh3n_mNearRes (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (sh3n_mNearIn M) (tmH3NearOffDiag M)
noncomputable def sh3n_mTmid (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (sh3n_mNearRes M) (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
noncomputable def sh3n_mFnear (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (sh3n_mNearRes M) (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
noncomputable def sh3n_mH := TM2Spec.comp (TM2Spec.pair sh3n_mE sh3n_m1) tmNatShiftL
noncomputable def sh3n_mDiagPts (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair sh3n_mX (TM2Spec.pair sh3n_mL (TM2Spec.pair (sh3n_mYI M) sh3n_mL2))) sh3n_mH) (tmH3DiagPoints M)
noncomputable def sh3n_mW1 := TM2Spec.comp sh3n_mCp tmCpW1
noncomputable def sh3n_mB1 := TM2Spec.comp sh3n_mCp tmCpB1
noncomputable def sh3n_mR2 := TM2Spec.comp sh3n_mCp tmCpR2
noncomputable def sh3n_mPf2 := TM2Spec.comp sh3n_mCp tmCpPf2
noncomputable def sh3n_mPXPar :=
  TM2Spec.pair (TM2Spec.pair sh3n_mX (TM2Spec.pair sh3n_mL sh3n_mW1))
    (TM2Spec.pair sh3n_mB1 (TM2Spec.pair sh3n_mR2 sh3n_mPf2))
noncomputable def sh3n_mTout (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (sh3n_mTmid M) (TM2Spec.pair sh3n_mPXPar (sh3n_mDiagPts M))) tmXorPointsIntoTape

noncomputable def tmStageH3Near
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nearStageInEnc multiConvOutEnc stageH3NearFn :=
  tmSpecCongr (TM2Spec.pair (sh3n_mTout M) (sh3n_mFnear M)) (fun q => by
    dsimp only [stageH3NearFn, sh3n_mTout, sh3n_mFnear, sh3n_mPXPar, sh3n_mPf2, sh3n_mR2,
      sh3n_mB1, sh3n_mW1, sh3n_mDiagPts, sh3n_mH, sh3n_mTmid, sh3n_mNearRes, sh3n_mNearIn,
      sh3n_mYI, sh3n_mJLim, sh3n_mSub, sh3n_m0, sh3n_m1, sh3n_mCond, sh3n_m2L, sh3n_m2X,
      sh3n_mL2, sh3n_mE, sh3n_mL, sh3n_mX, sh3n_mXL, sh3n_mCp, sh3n_mEL2, sh3n_mCpXL, sh3n_mArg, sh3n_mTin]
    rw [show q.2.1.2.2 + q.2.1.2.2 = 2 * q.2.1.2.2 by omega,
        show q.2.1.2.1 + q.2.1.2.1 = 2 * q.2.1.2.1 by omega,
        one_mul]
    by_cases h : 2 * q.2.1.2.2 ≤ 2 * q.2.1.2.1 <;> simp [h])

attribute [irreducible] tmStageH3Near

-- Stage 7: `tmStageHP`
abbrev HPStageIn := FlatSyndromeTape × ((ConvParams × (ℕ × ℕ)) × List ℕ)
abbrev hpStageInEnc : HPStageIn → List Bool :=
  pairBitEnc flatSyndromeTapeEnc (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))

noncomputable def shp_mTin := TM2Spec.fst flatSyndromeTapeEnc (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
noncomputable def shp_mArg := TM2Spec.snd flatSyndromeTapeEnc (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
noncomputable def shp_mCpXL := TM2Spec.comp shp_mArg (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
noncomputable def shp_mPts := TM2Spec.comp shp_mArg (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
noncomputable def shp_mCp := TM2Spec.comp shp_mCpXL (TM2Spec.fst convParamsEnc nat2Enc)
noncomputable def shp_mXL := TM2Spec.comp shp_mCpXL (TM2Spec.snd convParamsEnc nat2Enc)
noncomputable def shp_mX := TM2Spec.comp shp_mXL (TM2Spec.fst natEnc natEnc)
noncomputable def shp_mL := TM2Spec.comp shp_mXL (TM2Spec.snd natEnc natEnc)
noncomputable def shp_mW1 := TM2Spec.comp shp_mCp tmCpW1
noncomputable def shp_mB1 := TM2Spec.comp shp_mCp tmCpB1
noncomputable def shp_mR2 := TM2Spec.comp shp_mCp tmCpR2
noncomputable def shp_mPf2 := TM2Spec.comp shp_mCp tmCpPf2
noncomputable def shp_mPXPar :=
  TM2Spec.pair (TM2Spec.pair shp_mX (TM2Spec.pair shp_mL shp_mW1))
    (TM2Spec.pair shp_mB1 (TM2Spec.pair shp_mR2 shp_mPf2))

noncomputable def tmStageHP : TM2Spec hpStageInEnc flatSyndromeTapeEnc stageHPFn :=
  tmSpecCongr
    (TM2Spec.comp (TM2Spec.pair shp_mTin (TM2Spec.pair shp_mPXPar shp_mPts)) tmXorPointsIntoTape)
    (fun _ => rfl)

attribute [irreducible] tmStageHP

-- Linear-threaded state `((T, F_acc), inp)` so each of the 6 stages executes ONCE!
abbrev EciState := MultiConvOut × EvalIntervalIn
abbrev eciStateEnc : EciState → List Bool := pairBitEnc multiConvOutEnc evalIntervalInEnc

/-- Generic threader: given a stage machine `Mst : (T, arg) ↦ (T', F_new)` and an extractor
`Mext : EvalIntervalIn ↦ arg`, builds `((T, F_acc), inp) ↦ ((T', F_acc ++ F_new), inp)`
executing `Mst` **strictly once**! -/
noncomputable def tmThreadStage {α : Type} (ea : α → List Bool)
    (fext : EvalIntervalIn → α) (Mext : TM2Spec evalIntervalInEnc ea fext)
    (fstg : FlatSyndromeTape × α → MultiConvOut)
    (Mstg : TM2Spec (pairBitEnc flatSyndromeTapeEnc ea) multiConvOutEnc fstg) :
    TM2Spec eciStateEnc eciStateEnc
      (fun st => let r := fstg (st.1.1, fext st.2); ((r.1, st.1.2 ++ r.2), st.2)) :=
  let mTF := TM2Spec.fst multiConvOutEnc evalIntervalInEnc
  let mInp := TM2Spec.snd multiConvOutEnc evalIntervalInEnc
  let mT := TM2Spec.comp mTF (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mF := TM2Spec.comp mTF (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  let mArg := TM2Spec.comp mInp Mext
  let mRes := TM2Spec.comp (TM2Spec.pair mT mArg) Mstg
  let mT' := TM2Spec.comp mRes (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mFnew := TM2Spec.comp mRes (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  -- Wait: use `mRes` only ONCE by passing `(mRes, (mF, mInp))` into a tiny combine machine!
  let mComb : TM2Spec (pairBitEnc multiConvOutEnc (pairBitEnc (listBitEnc natEnc) evalIntervalInEnc)) eciStateEnc
      (fun q => ((q.1.1, q.2.1 ++ q.1.2), q.2.2)) :=
    let cR := TM2Spec.fst multiConvOutEnc (pairBitEnc (listBitEnc natEnc) evalIntervalInEnc)
    let cFI := TM2Spec.snd multiConvOutEnc (pairBitEnc (listBitEnc natEnc) evalIntervalInEnc)
    let cT' := TM2Spec.comp cR (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
    let cFn := TM2Spec.comp cR (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
    let cF := TM2Spec.comp cFI (TM2Spec.fst (listBitEnc natEnc) evalIntervalInEnc)
    let cI := TM2Spec.comp cFI (TM2Spec.snd (listBitEnc natEnc) evalIntervalInEnc)
    let cApp := TM2Spec.comp (TM2Spec.pair cF cFn) (tmListAppend natEnc)
    TM2Spec.pair (TM2Spec.pair cT' cApp) cI
  let _ := mT'; let _ := mFnew
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mRes (TM2Spec.pair mF mInp)) mComb) (fun _ => rfl)

attribute [irreducible] tmThreadStage

-- Extractors on `EvalIntervalIn`:
noncomputable def eci_mMeta :=
  TM2Spec.fst (pairBitEnc (pairBitEnc convParamsEnc convParamsEnc) (pairBitEnc nat2Enc nat2Enc)) (listBitEnc natEnc)
noncomputable def eci_mHP :=
  TM2Spec.snd (pairBitEnc (pairBitEnc convParamsEnc convParamsEnc) (pairBitEnc nat2Enc nat2Enc)) (listBitEnc natEnc)
noncomputable def eci_mCps :=
  TM2Spec.comp eci_mMeta (TM2Spec.fst (pairBitEnc convParamsEnc convParamsEnc) (pairBitEnc nat2Enc nat2Enc))
noncomputable def eci_mCoords :=
  TM2Spec.comp eci_mMeta (TM2Spec.snd (pairBitEnc convParamsEnc convParamsEnc) (pairBitEnc nat2Enc nat2Enc))
noncomputable def eci_mCp := TM2Spec.comp eci_mCps (TM2Spec.fst convParamsEnc convParamsEnc)
noncomputable def eci_mCpNear := TM2Spec.comp eci_mCps (TM2Spec.snd convParamsEnc convParamsEnc)
noncomputable def eci_mXL := TM2Spec.comp eci_mCoords (TM2Spec.fst nat2Enc nat2Enc)
noncomputable def eci_mEL2 := TM2Spec.comp eci_mCoords (TM2Spec.snd nat2Enc nat2Enc)
noncomputable def eci_mL := TM2Spec.comp eci_mXL (TM2Spec.snd natEnc natEnc)
noncomputable def eci_mCpXL := TM2Spec.pair eci_mCp eci_mXL
noncomputable def eci_mCpNearXLEL2 := TM2Spec.pair (TM2Spec.pair eci_mCpNear eci_mXL) eci_mEL2
noncomputable def eci_mW1 := TM2Spec.comp eci_mCp tmCpW1
noncomputable def eci_mB1 := TM2Spec.comp eci_mCp tmCpB1
noncomputable def eci_mNumW1 := TM2Spec.comp (TM2Spec.pair eci_mL eci_mW1) tmNatDiv
noncomputable def eci_mT0 := TM2Spec.comp (TM2Spec.pair eci_mNumW1 eci_mB1) tmZeroTape
noncomputable def eci_mInit : TM2Spec evalIntervalInEnc eciStateEnc
    (fun inp => ((List.replicate ((inp.1.2.1.2 / cpW1 inp.1.1.1) * cpB1 inp.1.1.1) false, []), inp)) :=
  TM2Spec.pair (TM2Spec.pair eci_mT0 (TM2Spec.const evalIntervalInEnc (listBitEnc natEnc) [])) (TM2Spec.id evalIntervalInEnc)

noncomputable def eci_mFin : TM2Spec eciStateEnc evalIntervalOutEnc
    (fun st => (stageHPFn (st.1.1, ((st.2.1.1.1, st.2.1.2.1), st.2.2)), sortDedupNat st.1.2)) :=
  let mTF := TM2Spec.fst multiConvOutEnc evalIntervalInEnc
  let mInp := TM2Spec.snd multiConvOutEnc evalIntervalInEnc
  let mT := TM2Spec.comp mTF (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mF := TM2Spec.comp mTF (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  let mHpArg := TM2Spec.comp mInp (TM2Spec.pair eci_mCpXL eci_mHP)
  TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mT mHpArg) tmStageHP) (TM2Spec.comp mF tmSortDedupNat)

noncomputable def eci_s1 (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  tmThreadStage (pairBitEnc convParamsEnc nat2Enc) _ eci_mCpXL (stageH12IntFn 4) (tmStageH12Int 4 M)
noncomputable def eci_s2 (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  tmThreadStage (pairBitEnc convParamsEnc nat2Enc) _ eci_mCpXL (stageH12BndFn 4) (tmStageH12Bnd 4 M)
noncomputable def eci_s3 (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  tmThreadStage (pairBitEnc convParamsEnc nat2Enc) _ eci_mCpXL (stageH12IntFn 2) (tmStageH12Int 2 M)
noncomputable def eci_s4 (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  tmThreadStage (pairBitEnc convParamsEnc nat2Enc) _ eci_mCpXL (stageH12BndFn 2) (tmStageH12Bnd 2 M)
noncomputable def eci_s5 (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  tmThreadStage (pairBitEnc convParamsEnc nat2Enc) _ eci_mCpXL stageH3OffFn (tmStageH3Off M)
noncomputable def eci_s6 (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  tmThreadStage (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) nat2Enc) _ eci_mCpNearXLEL2 stageH3NearFn (tmStageH3Near M)

/-- **Top-Level Remark 4 `FinTM2` Machine (`tmEvalCompressedInterval M`):**
Evaluates the compressed `Φ`-syndrome tape `T_I` and overflow flag list `F_I` of the odd
square-prime indicator `A` on any aligned interval `[X, X + L)`, executing each of the 6
convolution/dyadic stages **strictly once** in linear sequence. -/
noncomputable def tmEvalCompressedInterval
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec evalIntervalInEnc evalIntervalOutEnc evalCompressedIntervalFn :=
  tmSpecCongr
    (TM2Spec.comp eci_mInit
      (TM2Spec.comp (eci_s1 M)
        (TM2Spec.comp (eci_s2 M)
          (TM2Spec.comp (eci_s3 M)
            (TM2Spec.comp (eci_s4 M)
              (TM2Spec.comp (eci_s5 M)
                (TM2Spec.comp (eci_s6 M) eci_mFin)))))))
    (fun _ => rfl)

attribute [irreducible] tmEvalCompressedInterval eci_mInit eci_mFin eci_s1 eci_s2 eci_s3 eci_s4 eci_s5 eci_s6

private lemma tmEvalCompressedInterval_timeOf_eq
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (inp : EvalIntervalIn) :
    (tmEvalCompressedInterval M).timeOf inp =
      (TM2Spec.comp eci_mInit (TM2Spec.comp (eci_s1 M) (TM2Spec.comp (eci_s2 M)
        (TM2Spec.comp (eci_s3 M) (TM2Spec.comp (eci_s4 M) (TM2Spec.comp (eci_s5 M)
          (TM2Spec.comp (eci_s6 M) eci_mFin))))))).timeOf inp := by
  unfold tmEvalCompressedInterval; exact tmSpecCongr_timeOf _ _ inp

private lemma tmEvalCompressedInterval_spaceOf_eq
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (inp : EvalIntervalIn) :
    (tmEvalCompressedInterval M).spaceOf inp =
      (TM2Spec.comp eci_mInit (TM2Spec.comp (eci_s1 M) (TM2Spec.comp (eci_s2 M)
        (TM2Spec.comp (eci_s3 M) (TM2Spec.comp (eci_s4 M) (TM2Spec.comp (eci_s5 M)
          (TM2Spec.comp (eci_s6 M) eci_mFin))))))).spaceOf inp := by
  unfold tmEvalCompressedInterval; exact tmSpecCongr_spaceOf _ _ inp

-- Top-level Proposition 1 machine: `tmEvalCompressedSegment M`
noncomputable def ecs_mS := TM2Spec.comp eci_mXL (TM2Spec.fst natEnc natEnc)
noncomputable def ecs_mX (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair ecs_mS eci_mL) (tmNatMul M)
noncomputable def ecs_mMap (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.pair (TM2Spec.pair eci_mCps (TM2Spec.pair (TM2Spec.pair (ecs_mX M) eci_mL) eci_mEL2)) eci_mHP

/-- **Top-Level Proposition 1 `FinTM2` Machine (`tmEvalCompressedSegment M`):**
Specializes `tmEvalCompressedInterval M` to segment `S_s = [s * L1, (s + 1) * L1)`. -/
noncomputable def tmEvalCompressedSegment
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec evalSegmentInEnc evalIntervalOutEnc evalCompressedSegmentFn :=
  tmSpecCongr (TM2Spec.comp (ecs_mMap M) (tmEvalCompressedInterval M)) (fun _ => rfl)

attribute [irreducible] tmEvalCompressedSegment

/-! ## Section 3: Explicit Time & Working-Space Bounds (Proposition 1 & Remark 4) -/

/-- Number of bad companion base pairs for an outer multi-pair convolution call. -/
def mcNumBad (cp : ConvParams) (x0 : ℕ) (pairs : List (List ℕ × List ℕ)) : ℕ :=
  let ω := omegaOfCp cp
  let s1W := multiStage1Fn (((cp, true), ω), pairs)
  let s1U := multiStage1Fn (((cp, false), ω), pairs)
  let I_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1W)
  let E_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1U)
  (stage4BadBases (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpJ cp) x0 I_comp E_comp).length

/-- Flat time budget for `tmMultiPairConvXor M`, matching `tmMultiPairConvXor_bounds` verbatim. -/
def mcTimeBudget
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp : ConvParams) (L x0 : ℕ) (pairs : List (List ℕ × List ℕ)) (W ρ1 ρ3 : ℕ) : ℕ :=
  let K := pairs.length
  let Ntot := (pairs.map fun pr => pr.1.length + pr.2.length).sum
  let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp; let B2 := cpB2 cp
  let R4 := cpR4 cp; let J := cpJ cp; let B3 := cpB3 cp
  let numW3 := L / cpW3 cp; let numW1 := L / W1
  let numBad := mcNumBad cp x0 pairs
  let chMax := stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)
  let L_N := Nat.log 2 (Ntot + 1) + 2
  let L_r1 := Nat.log 2 (ρ1 + 1) + 2
  let L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2
  let L_QJ := Nat.log 2 (Q + 1) + 4
  let L_fl := Nat.log 2 (2 * B2 * numBad + 1) + 2
  let L_out := (natEnc B1).length + (natEnc Q).length + 4
  let TmS1 := mulTimeBound M (3 * J * B3)
  let TmS2 := mulTimeBound M (2 * Q * B3)
  let TmW := mulTimeBound M (6000 * W)
  (K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) +
  (Ntot + K + 1) * (L_N * W ^ 2 + TmW) +
  (B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
  (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
  (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
    (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) +
  (B1 * numW1 + TmW) * L_out +
  (numBad + 1) * (B2 + 1) * W * (W + L_fl) +
  (cpS cp + 1) * W ^ 2

/-- Flat working-space budget for `tmMultiPairConvXor M`, matching `tmMultiPairConvXor_bounds` verbatim. -/
def mcSpaceBudget
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp : ConvParams) (L x0 : ℕ) (pairs : List (List ℕ × List ℕ)) (W ρ1 ρ3 : ℕ) : ℕ :=
  let K := pairs.length
  let Ntot := (pairs.map fun pr => pr.1.length + pr.2.length).sum
  let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp; let B2 := cpB2 cp
  let R4 := cpR4 cp; let J := cpJ cp; let B3 := cpB3 cp
  let numW3 := L / cpW3 cp; let numW1 := L / W1
  let numBad := mcNumBad cp x0 pairs
  let TmS1 := mulTimeBound M (3 * J * B3)
  let TmS2 := mulTimeBound M (2 * Q * B3)
  let TmW := mulTimeBound M (6000 * W)
  (K + 1) * (ρ3 + 1) * J * W +
  ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W +
  Q * J * W + J * B2 + Q * numW3 + B1 * numW1 + B1 * ((natEnc B1).length + 1) + R4 +
  (numBad + 1) * (B2 + 1) * W + (Ntot + K + 1) * W +
  (TmS1 + TmS2 + TmW) * maxPushCount M.tm

private lemma cp_fields_enc_le (cp : ConvParams) (W : ℕ) (h : (convParamsEnc cp).length ≤ W) :
    (natEnc (cpW1 cp)).length ≤ W ∧ (natEnc (cpQ cp)).length ≤ W ∧
    (natEnc (cpB2 cp)).length ≤ W ∧ (natEnc (cpB1 cp)).length ≤ W ∧
    (natEnc (cpR4 cp)).length ≤ W ∧ (natEnc (cpR2 cp)).length ≤ W ∧
    (natEnc (cpPf2 cp)).length ≤ W := by
  dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpW1, cpQ, cpB2, cpB1, cpR4, cpR2, cpPf2] at h ⊢
  simp only [pairBitEnc_length] at h
  omega

private lemma flatSyndromeTapeEnc_len_le {T : FlatSyndromeTape} {a b : ℕ} (h : T.length = a * b) :
    (flatSyndromeTapeEnc T).length ≤ 4 * (b * a) + 1 := by
  dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, h, mul_comm a b]; omega

/-- Output tape length & flag encoding/length bounds for `multiPairConvXorFn`. -/
private lemma multiPairConvXor_out_bounds
    (cp : ConvParams) (X L x0 W ρ1 ρ3 : ℕ) (pairs : List (List ℕ × List ℕ))
    (T_in : FlatSyndromeTape)
    (hH : MultiConvSizeHyp cp X L x0 pairs W ρ1 ρ3)
    (hTin : T_in.length = (L / cpW1 cp) * cpB1 cp) :
    let out := multiPairConvXorFn (T_in, ((cp, (X, (L, x0))), pairs))
    out.1.length = (L / cpW1 cp) * cpB1 cp ∧
    (flatSyndromeTapeEnc out.1).length ≤ 4 * (cpB1 cp * (L / cpW1 cp)) + 1 ∧
    out.2.length ≤ 2 * cpB2 cp * mcNumBad cp x0 pairs ∧
    (∀ f ∈ out.2, (natEnc f).length ≤ W) ∧
    (listBitEnc natEnc out.2).length ≤ 16 * ((mcNumBad cp x0 pairs + 1) * (cpB2 cp + 1) * W) := by
  intro out
  have hW : 1 ≤ W := by have := hH.hW_base; omega
  have hraw := stage4Flags_raw_bounds cp X L x0 W
    (stage3Fn ((cp, omegaOfCp cp), stage2AccumFn (cp, cpB1 cp) (multiStage1Fn (((cp, true), omegaOfCp cp), pairs))))
    (stage3Fn ((cp, omegaOfCp cp), stage2AccumFn (cp, cpB1 cp) (multiStage1Fn (((cp, false), omegaOfCp cp), pairs))))
    hW hH.hXhi_W (stage3Fn_length_eq _) (stage3Fn_length_eq _)
  dsimp only at hraw
  have h1_len : out.1.length = (L / cpW1 cp) * cpB1 cp := by
    dsimp only [out]; unfold multiPairConvXorFn multiPairConvFn multiSyndromeTapeFn; dsimp only
    rw [xorBoolLists_length, hTin]
    split_ifs with h0 h1
    · exfalso; simp only [decide_eq_true_eq] at h0; have := hH.hB1; omega
    · simp only [decide_eq_true_eq] at h1; simp [h1]
    · rw [matTransposeD_length, min_self]
  have h1_enc : (flatSyndromeTapeEnc out.1).length ≤ 4 * (cpB1 cp * (L / cpW1 cp)) + 1 := by
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, h1_len, mul_comm (L / cpW1 cp)]; omega
  have h2_eq : out.2 = sortDedupNat (stage4CompanionFn (stage4CompParamsOf (cp, (X, (L, x0))),
      (stage3Fn ((cp, omegaOfCp cp), stage2AccumFn (cp, cpB1 cp) (multiStage1Fn (((cp, true), omegaOfCp cp), pairs))),
       stage3Fn ((cp, omegaOfCp cp), stage2AccumFn (cp, cpB1 cp) (multiStage1Fn (((cp, false), omegaOfCp cp), pairs)))))) := by
    dsimp only [out]; unfold multiPairConvXorFn multiPairConvFn multiCompanionFn; rfl
  refine ⟨h1_len, h1_enc, ?_, ?_, ?_⟩
  · rw [h2_eq]; exact le_trans (sortDedupNat_length_le _) hraw.1
  · intro f hf; rw [h2_eq, sortDedupNat_mem] at hf; exact hraw.2.1 f hf
  · rw [h2_eq]; exact hraw.2.2.2

/-- Tight output tape length & flag length/element bounds for `h3NearOffDiagFn`. -/
private lemma h3NearOffDiag_out_bounds
    (cp : ConvParams) (X L yI e L2 W ρ1 ρ3 : ℕ) (T_in : FlatSyndromeTape)
    (hH : H3DyadicSizeHyp cp X L yI e L2 W ρ1 ρ3)
    (hTin : T_in.length = (L / cpW1 cp) * cpB1 cp) :
    let out := h3NearOffDiagFn (T_in, ((cp, (X, (L, yI))), (e, L2)))
    out.1.length = (L / cpW1 cp) * cpB1 cp ∧
    out.2.length ≤ 2 * cpB2 cp * h3NearNumBad cp X L yI e L2 ∧
    (∀ f ∈ out.2, (natEnc f).length ≤ W) := by
  intro out
  have hW : 1 ≤ W := by have := hH.hW_base; omega
  set ω := omegaOfCp cp; set h := 2 ^ e
  set s1Out := h3DyadicStage1Fn ((cp, (X, (L, yI))), (e, (L2, ω)))
  set ZW := dyadicStage2FastFn cp e (cpB1 cp) s1Out.1.1 s1Out.1.2.1 s1Out.1.2.2
  set ZU := dyadicStage2FastFn cp e (cpB1 cp) s1Out.1.1 s1Out.2.1 s1Out.2.2
  have h1_len : out.1.length = (L / cpW1 cp) * cpB1 cp := by
    dsimp only [out]; unfold h3NearOffDiagFn; dsimp only
    rw [xorBoolLists_length, hTin]
    split_ifs with h0
    · simp only [decide_eq_true_eq] at h0; simp [h0]
    · rw [matTransposeD_length, min_self]
  set items := (List.range (2 * h)).zip (ZW.zip ZU)
  set ctx : H3CompWCtx := ((cp, (X, (L, yI))), (L2, ω))
  have h2_eq : out.2 = sortDedupNat (items.map (h3NearCompWStepFn ctx)).flatten := by
    dsimp only [out]; unfold h3NearOffDiagFn h3NearCompanionFn; rfl
  have hstep : ∀ it ∈ items,
      (h3NearCompWStepFn ctx it).length ≤
        2 * cpB2 cp * (stage4BadBases (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpJ cp) (x0OfW yI L2 it.1)
          (stage3Fn ((cp, ω), it.2.1)) (stage3Fn ((cp, ω), it.2.2))).length ∧
      (∀ f ∈ h3NearCompWStepFn ctx it, (natEnc f).length ≤ W) := fun it _ => by
    have hr := stage4Flags_raw_bounds cp X L (x0OfW yI L2 it.1) W
      (stage3Fn ((cp, ω), it.2.1)) (stage3Fn ((cp, ω), it.2.2))
      hW hH.hXhi_W (stage3Fn_length_eq _) (stage3Fn_length_eq _)
    exact ⟨hr.1, hr.2.1⟩
  have hlen_raw : (items.map (h3NearCompWStepFn ctx)).flatten.length ≤
      2 * cpB2 cp * h3NearNumBad cp X L yI e L2 := by
    rw [List.length_flatten, List.map_map]
    have hidx_sum : ∀ (ls : List H3CompWItem) (f : H3CompWItem → ℕ),
        (ls.map f).sum = ∑ k ∈ Finset.range ls.length, f (ls.getD k (0, ([], []))) := by
      intro ls f; induction ls with
      | nil => simp
      | cons a tl ih => rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]; simp [add_comm]
    rw [hidx_sum]
    have hit_len : items.length ≤ 2 * h := by dsimp only [items]; simp
    have hsub_rng : Finset.range items.length ⊆ Finset.range (2 * h) := Finset.range_mono hit_len
    have hterm : ∀ k ∈ Finset.range items.length,
        (h3NearCompWStepFn ctx (items.getD k (0, ([], [])))).length ≤
        2 * cpB2 cp * (stage4BadBases (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpJ cp) (x0OfW yI L2 k)
          (stage3Fn ((cp, ω), ZW.getD k [])) (stage3Fn ((cp, ω), ZU.getD k []))).length := by
      intro k hk
      have hk_lt : k < items.length := Finset.mem_range.mp hk
      have hk_2h : k < 2 * h := lt_of_lt_of_le hk_lt hit_len
      have hk_ZW : k < ZW.length := by dsimp only [items] at hk_lt; simp at hk_lt; omega
      have hk_ZU : k < ZU.length := by dsimp only [items] at hk_lt; simp at hk_lt; omega
      have hget : items.getD k (0, ([], [])) = (k, (ZW.getD k [], ZU.getD k [])) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
        dsimp only [items]; rw [List.getElem_zip, List.getElem_range, List.getElem_zip]
        simp [List.getD_eq_getElem?_getD, hk_ZW, hk_ZU]
      have hmem : items.getD k (0, ([], [])) ∈ items := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]; exact List.getElem_mem hk_lt
      have hs := (hstep _ hmem).1
      simpa only [hget] using hs
    have hsum_le := le_trans (Finset.sum_le_sum hterm)
      (Finset.sum_le_sum_of_subset hsub_rng)
    rw [← Finset.mul_sum] at hsum_le
    have hrng_eq : ∀ (n : ℕ) (f : ℕ → ℕ), ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    rw [hrng_eq] at hsum_le
    exact hsum_le
  refine ⟨h1_len, ?_, ?_⟩
  · rw [h2_eq]; exact le_trans (sortDedupNat_length_le _) hlen_raw
  · intro f hf; rw [h2_eq, sortDedupNat_mem, List.mem_flatten] at hf
    rcases hf with ⟨l, hl, hfl⟩
    rcases List.mem_map.mp hl with ⟨it, hit, rfl⟩
    exact (hstep it hit).2 f hfl

/-- Generic flat time/space composition lemma for `tmThreadStage`. -/
private lemma tmThreadStage_ts {α : Type} (ea : α → List Bool)
    (fext : EvalIntervalIn → α) (Mext : TM2Spec evalIntervalInEnc ea fext)
    (fstg : FlatSyndromeTape × α → MultiConvOut)
    (Mstg : TM2Spec (pairBitEnc flatSyndromeTapeEnc ea) multiConvOutEnc fstg)
    (st : EciState) (LT LF Linp Larg LT' LFn Te Se Ts Ss : ℕ)
    (h1_T : 1 ≤ LT) (h1_I : 1 ≤ Linp)
    (hT : (flatSyndromeTapeEnc st.1.1).length ≤ LT)
    (hF : (listBitEnc natEnc st.1.2).length ≤ LF)
    (hInp : (evalIntervalInEnc st.2).length ≤ Linp)
    (hArg : (ea (fext st.2)).length ≤ Larg)
    (hT' : (flatSyndromeTapeEnc (fstg (st.1.1, fext st.2)).1).length ≤ LT')
    (hFn : (listBitEnc natEnc (fstg (st.1.1, fext st.2)).2).length ≤ LFn)
    (hExt_t : Mext.timeOf st.2 ≤ Te) (hExt_s : Mext.spaceOf st.2 ≤ Se)
    (hStg_t : Mstg.timeOf (st.1.1, fext st.2) ≤ Ts) (hStg_s : Mstg.spaceOf (st.1.1, fext st.2) ≤ Ss) :
    let K := LT + LF + Linp + Larg + LT' + LFn
    (tmThreadStage ea fext Mext fstg Mstg).timeOf st ≤ 10 ^ 7 * (Te + Ts + K) ∧
    (tmThreadStage ea fext Mext fstg Mstg).spaceOf st ≤ 10 ^ 7 * (Se + Ss + K) := by
  intro K
  have h1_K : 1 ≤ K := by dsimp only [K]; omega
  have hTFL : (multiConvOutEnc st.1).length ≤ 3 * (LT + LF) + 2 := by
    unfold multiConvOutEnc; rw [pairBitEnc_length]; omega
  have hStL : (eciStateEnc st).length ≤ 8 * (LT + LF + Linp) + 6 := by
    unfold eciStateEnc; rw [pairBitEnc_length]; omega
  set T := st.1.1; set F := st.1.2; set inp := st.2
  set arg := fext inp; set res := fstg (T, arg)
  have hResL : (multiConvOutEnc res).length ≤ 3 * (LT' + LFn) + 2 := by
    unfold multiConvOutEnc; rw [pairBitEnc_length]; dsimp only [res, T, arg, inp] at hT' hFn ⊢; omega
  have hAppL : (listBitEnc natEnc (F ++ res.2)).length ≤ LF + LFn := by
    rw [listBitEnc_append_len]; dsimp only [F, res, T, arg, inp] at hF hFn ⊢; omega
  have hOutL : (eciStateEnc ((res.1, F ++ res.2), inp)).length ≤ 10 * K := by
    unfold eciStateEnc multiConvOutEnc
    rw [pairBitEnc_length, pairBitEnc_length]; dsimp only [K, res, F, T, arg, inp] at hT' hAppL hInp ⊢; omega
  -- Sub-machines of `tmThreadStage`:
  let mTF := TM2Spec.fst multiConvOutEnc evalIntervalInEnc
  let mInp := TM2Spec.snd multiConvOutEnc evalIntervalInEnc
  let mT := TM2Spec.comp mTF (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mF := TM2Spec.comp mTF (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  let mArg := TM2Spec.comp mInp Mext
  let mRes := TM2Spec.comp (TM2Spec.pair mT mArg) Mstg
  let cR := TM2Spec.fst multiConvOutEnc (pairBitEnc (listBitEnc natEnc) evalIntervalInEnc)
  let cFI := TM2Spec.snd multiConvOutEnc (pairBitEnc (listBitEnc natEnc) evalIntervalInEnc)
  let cT' := TM2Spec.comp cR (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let cFn := TM2Spec.comp cR (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  let cF := TM2Spec.comp cFI (TM2Spec.fst (listBitEnc natEnc) evalIntervalInEnc)
  let cI := TM2Spec.comp cFI (TM2Spec.snd (listBitEnc natEnc) evalIntervalInEnc)
  let cApp := TM2Spec.comp (TM2Spec.pair cF cFn) (tmListAppend natEnc)
  let mComb := TM2Spec.pair (TM2Spec.pair cT' cApp) cI
  have ⟨hTF_t, hTF_s⟩ := tm_fst_ts multiConvOutEnc evalIntervalInEnc st hTFL hInp
  have ⟨hI_t, hI_s⟩ := tm_snd_ts multiConvOutEnc evalIntervalInEnc st hTFL hInp
  have ⟨hTf_t, hTf_s⟩ := tm_fst_ts flatSyndromeTapeEnc (listBitEnc natEnc) st.1 hT hF
  have ⟨hFf_t, hFf_s⟩ := tm_snd_ts flatSyndromeTapeEnc (listBitEnc natEnc) st.1 hT hF
  have ⟨hTm_t, hTm_s⟩ := tm_comp_ts mTF (TM2Spec.fst _ _) st hTF_t hTF_s hTf_t hTf_s hStL hTFL hT
  have ⟨hFm_t, hFm_s⟩ := tm_comp_ts mTF (TM2Spec.snd _ _) st hTF_t hTF_s hFf_t hFf_s hStL hTFL hF
  have ⟨hArg_t, hArg_s⟩ := tm_comp_ts mInp Mext st hI_t hI_s hExt_t hExt_s hStL hInp hArg
  have ⟨hRp_t, hRp_s, hRp_o⟩ := tm_pair_ts mT mArg st hTm_t hTm_s hArg_t hArg_s hStL hT hArg
  have ⟨hRes_t, hRes_s⟩ := tm_comp_ts _ Mstg st hRp_t hRp_s hStg_t hStg_s hStL hRp_o hResL
  have ⟨hFI_t, hFI_s, hFI_o⟩ := tm_pair_ts mF mInp st hFm_t hFm_s hI_t hI_s hStL hF hInp
  have ⟨hTop_t, hTop_s, hTop_o⟩ := tm_pair_ts mRes (TM2Spec.pair mF mInp) st hRes_t hRes_s hFI_t hFI_s hStL hResL hFI_o
  -- Bound `mComb` on `q := (res, (F, inp))`:
  set q := (res, (F, inp))
  have hFIqL : (pairBitEnc (listBitEnc natEnc) evalIntervalInEnc (F, inp)).length ≤ 3 * (LF + Linp) + 2 := by
    rw [pairBitEnc_length]; dsimp only [F, inp] at hF hInp ⊢; omega
  have hqL : (pairBitEnc multiConvOutEnc (pairBitEnc (listBitEnc natEnc) evalIntervalInEnc) q).length ≤ 10 * K + 10 := by
    rw [pairBitEnc_length]; dsimp only [q, K]; omega
  have ⟨hcR_t, hcR_s⟩ := tm_fst_ts multiConvOutEnc _ q hResL hFIqL
  have ⟨hcFI_t, hcFI_s⟩ := tm_snd_ts multiConvOutEnc _ q hResL hFIqL
  have ⟨hcT'f_t, hcT'f_s⟩ := tm_fst_ts flatSyndromeTapeEnc (listBitEnc natEnc) res hT' hFn
  have ⟨hcFnf_t, hcFnf_s⟩ := tm_snd_ts flatSyndromeTapeEnc (listBitEnc natEnc) res hT' hFn
  have ⟨hcT'_t, hcT'_s⟩ := tm_comp_ts cR (TM2Spec.fst _ _) q hcR_t hcR_s hcT'f_t hcT'f_s hqL hResL hT'
  have ⟨hcFn_t, hcFn_s⟩ := tm_comp_ts cR (TM2Spec.snd _ _) q hcR_t hcR_s hcFnf_t hcFnf_s hqL hResL hFn
  have ⟨hcFf_t, hcFf_s⟩ := tm_fst_ts (listBitEnc natEnc) evalIntervalInEnc (F, inp) hF hInp
  have ⟨hcIf_t, hcIf_s⟩ := tm_snd_ts (listBitEnc natEnc) evalIntervalInEnc (F, inp) hF hInp
  have ⟨hcF_t, hcF_s⟩ := tm_comp_ts cFI (TM2Spec.fst _ _) q hcFI_t hcFI_s hcFf_t hcFf_s hqL hFIqL hF
  have ⟨hcI_t, hcI_s⟩ := tm_comp_ts cFI (TM2Spec.snd _ _) q hcFI_t hcFI_s hcIf_t hcIf_s hqL hFIqL hInp
  have ⟨hcAppP_t, hcAppP_s, hcAppP_o⟩ := tm_pair_ts cF cFn q hcF_t hcF_s hcFn_t hcFn_s hqL hF hFn
  have hApp_t : (tmListAppend natEnc).timeOf (F, res.2) ≤ 40 * K := by
    have h0 := tmListAppend_timeOf_le natEnc (F, res.2); dsimp only [K, F, res, T, arg, inp] at *; omega
  have hApp_s : (tmListAppend natEnc).spaceOf (F, res.2) ≤ 40 * K := by
    have h0 := tmListAppend_spaceOf_le natEnc (F, res.2); dsimp only [K, F, res, T, arg, inp] at *; omega
  have ⟨hcApp_t, hcApp_s⟩ := tm_comp_ts _ (tmListAppend natEnc) q hcAppP_t hcAppP_s hApp_t hApp_s hqL hcAppP_o hAppL
  have ⟨hcTF_t, hcTF_s, hcTF_o⟩ := tm_pair_ts cT' cApp q hcT'_t hcT'_s hcApp_t hcApp_s hqL hT' hAppL
  have ⟨hComb_t0, hComb_s0, _⟩ := tm_pair_ts _ cI q hcTF_t hcTF_s hcI_t hcI_s hqL hcTF_o hInp
  have hComb_t : mComb.timeOf q ≤ 10 ^ 6 * K := by dsimp only [K] at hComb_t0 h1_K ⊢; linarith only [hComb_t0, h1_K]
  have hComb_s : mComb.spaceOf q ≤ 10 ^ 6 * K := by dsimp only [K] at hComb_s0 h1_K ⊢; linarith only [hComb_s0, h1_K]
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ mComb st hTop_t hTop_s hComb_t hComb_s hStL hTop_o hOutL
  have hEqT : (tmThreadStage ea fext Mext fstg Mstg).timeOf st = (TM2Spec.comp (TM2Spec.pair mRes (TM2Spec.pair mF mInp)) mComb).timeOf st := by
    unfold tmThreadStage; exact tmSpecCongr_timeOf _ _ st
  have hEqS : (tmThreadStage ea fext Mext fstg Mstg).spaceOf st = (TM2Spec.comp (TM2Spec.pair mRes (TM2Spec.pair mF mInp)) mComb).spaceOf st := by
    unfold tmThreadStage; exact tmSpecCongr_spaceOf _ _ st
  exact ⟨by rw [hEqT]; dsimp only [K] at hAll_t h1_K ⊢; linarith only [hAll_t, h1_K],
         by rw [hEqS]; dsimp only [K] at hAll_s h1_K ⊢; linarith only [hAll_s, h1_K]⟩

/-! ### Stage-Level Complexity Bounds -/

private lemma tmStageH12Int_bounds (c : ℕ)
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L W ρ1 ρ3 : ℕ) (T_in : FlatSyndromeTape),
      1 ≤ c → 1 ≤ L → 100 ≤ W →
      (natEnc c).length ≤ W → (convParamsEnc cp).length ≤ W → (natEnc (X + L)).length ≤ W →
      T_in.length = (L / cpW1 cp) * cpB1 cp →
      (L ≤ X → MultiConvSizeHyp cp X L (X - L) (h12InteriorPairs c X L) W ρ1 ρ3) →
      let q : OuterStageIn := (T_in, (cp, (X, L)))
      let S := Nat.sqrt (X + L) + X / L + 1
      let BT := (cpB1 cp * (L / cpW1 cp) + 1) +
        (S * (mulTimeBound M (8 * W) + W) + (X / L + 1) * W ^ 2) +
        (if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs c X L) W ρ1 ρ3 else 0)
      let BS := (cpB1 cp * (L / cpW1 cp) + 1) +
        (S * W + mulTimeBound M (8 * W) * maxPushCount M.tm) +
        (if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs c X L) W ρ1 ρ3 else 0)
      (tmStageH12Int c M).timeOf q ≤ C * BT ∧
      (tmStageH12Int c M).spaceOf q ≤ C * BS ∧
      (stageH12IntFn c q).1.length = (L / cpW1 cp) * cpB1 cp ∧
      (stageH12IntFn c q).2.length ≤ (if L ≤ X then 2 * cpB2 cp * mcNumBad cp (X - L) (h12InteriorPairs c X L) else 0) ∧
      (∀ f ∈ (stageH12IntFn c q).2, (natEnc f).length ≤ W) ∧
      (listBitEnc natEnc (stageH12IntFn c q).2).length ≤
        (if L ≤ X then 16 * ((mcNumBad cp (X - L) (h12InteriorPairs c X L) + 1) * (cpB2 cp + 1) * W) else 0) := by
  obtain ⟨Cgen, hCgen⟩ := tmGenH12InteriorPairs_bounds M
  obtain ⟨Cmc, hCmc⟩ := tmMultiPairConvXor_bounds M
  set C0 := Cgen + Cmc + 1
  refine ⟨10 ^ 8 * C0, fun cp X L W ρ1 ρ3 T_in hc hL hW hcl hcpL hXLL hTin hH => ?_⟩
  set q : OuterStageIn := (T_in, (cp, (X, L)))
  set numW1 := L / cpW1 cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set S := Nat.sqrt (X + L) + X / L + 1
  set BT := (B1 * numW1 + 1) + (S * (mulTimeBound M (8 * W) + W) + (X / L + 1) * W ^ 2) +
    (if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs c X L) W ρ1 ρ3 else 0)
  set BS := (B1 * numW1 + 1) + (S * W + mulTimeBound M (8 * W) * maxPushCount M.tm) +
    (if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs c X L) W ρ1 ρ3 else 0)
  have hW_pos : 1 ≤ W := by omega
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hSW_BT : S * W ≤ BT := by
    have h1 : S * W ≤ S * (mulTimeBound M (8 * W) + W) := Nat.mul_le_mul_left S (Nat.le_add_left W _)
    dsimp only [BT]; omega
  have hSW_BS : S * W ≤ BS := by dsimp only [BS]; omega
  have hW_BT : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W hS1) hSW_BT
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W hS1) hSW_BS
  have hBN_BT : B1 * numW1 ≤ BT := by dsimp only [BT]; omega
  have hBN_BS : B1 * numW1 ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW_pos hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW_pos hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hXL : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) hXLL
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) hXLL
  have hX0L : (natEnc (X - L)).length ≤ W := le_trans (natEnc_length_sub_le X L) hXL
  have hXLL2 : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hArgL : (pairBitEnc convParamsEnc nat2Enc (cp, (X, L))).length ≤ 9 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hTinL : (flatSyndromeTapeEnc T_in).length ≤ 4 * (B1 * numW1) + 1 := flatSyndromeTapeEnc_len_le hTin
  have hInL : (outerStageInEnc q).length ≤ 8 * (B1 * numW1) + 12 * W := by
    dsimp only [outerStageInEnc, q]; rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hTin_t, hTin_s⟩ := tm_fst_ts flatSyndromeTapeEnc _ q hTinL hArgL
  have ⟨hArg_t, hArg_s⟩ := tm_snd_ts flatSyndromeTapeEnc _ q hTinL hArgL
  have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc nat2Enc (cp, (X, L)) hcpL hXLL2
  have ⟨hXLf_t, hXLf_s⟩ := tm_snd_ts convParamsEnc nat2Enc (cp, (X, L)) hcpL hXLL2
  have ⟨hCp_t, hCp_s⟩ := tm_comp_ts sh12i_mArg (TM2Spec.fst _ _) q hArg_t hArg_s hCpf_t hCpf_s hInL hArgL hcpL
  have ⟨hXLm_t, hXLm_s⟩ := tm_comp_ts sh12i_mArg (TM2Spec.snd _ _) q hArg_t hArg_s hXLf_t hXLf_s hInL hArgL hXLL2
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hX_t, hX_s⟩ := tm_comp_ts sh12i_mXL (TM2Spec.fst _ _) q hXLm_t hXLm_s hXf_t hXf_s hInL hXLL2 hXL
  have ⟨hL_t, hL_s⟩ := tm_comp_ts sh12i_mXL (TM2Spec.snd _ _) q hXLm_t hXLm_s hLf_t hLf_s hInL hXLL2 hLL
  have ⟨hCondP_t, hCondP_s, hCondP_o⟩ := tm_pair_ts sh12i_mL sh12i_mX q hL_t hL_s hX_t hX_s hInL hLL hXL
  have hle_t : tmNatLe.timeOf (L, X) ≤ 80 * W := by have h := tmNatLe_timeOf_le (L, X); dsimp only at h; omega
  have hle_s : tmNatLe.spaceOf (L, X) ≤ 80 * W := by have h := tmNatLe_spaceOf_le (L, X); dsimp only at h; omega
  have ⟨hCond_t0, hCond_s0⟩ := tm_comp_ts _ tmNatLe q hCondP_t hCondP_s hle_t hle_s hInL hCondP_o (by simp [boolBitEnc] : (boolBitEnc _).length ≤ 1)
  have hCond_t : sh12i_mCond.timeOf q ≤ 10 ^ 4 * BT := by dsimp only [sh12i_mCond]; linarith only [hCond_t0, hBN_BT, hW_BT, h1_BT]
  have hCond_s : sh12i_mCond.spaceOf q ≤ 10 ^ 4 * BS := by dsimp only [sh12i_mCond]; linarith only [hCond_s0, hBN_BS, hW_BS, h1_BS]
  -- Case split on `L ≤ X` for both output bounds and branch time/space!
  have hOut_and_br :
      (if decide (L ≤ X) then (sh12i_mThen c M).timeOf q else sh12i_mElse.timeOf q) ≤ 10 ^ 7 * (C0 * BT) ∧
      (if decide (L ≤ X) then (sh12i_mThen c M).spaceOf q else sh12i_mElse.spaceOf q) ≤ 10 ^ 7 * (C0 * BS) ∧
      (multiConvOutEnc (stageH12IntFn c q)).length ≤ 100 * BT ∧
      (multiConvOutEnc (stageH12IntFn c q)).length ≤ 100 * BS ∧
      (stageH12IntFn c q).1.length = numW1 * B1 ∧
      (stageH12IntFn c q).2.length ≤ (if L ≤ X then 2 * B2 * mcNumBad cp (X - L) (h12InteriorPairs c X L) else 0) ∧
      (∀ f ∈ (stageH12IntFn c q).2, (natEnc f).length ≤ W) ∧
      (listBitEnc natEnc (stageH12IntFn c q).2).length ≤
        (if L ≤ X then 16 * ((mcNumBad cp (X - L) (h12InteriorPairs c X L) + 1) * (B2 + 1) * W) else 0) := by
    by_cases hLX : L ≤ X
    · simp only [hLX, decide_true, ↓reduceIte]
      have hH' := hH hLX
      have hgen := hCgen c X L W hc hL hW_pos hcl hXLL; dsimp only at hgen
      have hmc := hCmc cp X L (X - L) W ρ1 ρ3 (h12InteriorPairs c X L) T_in hH' (le_of_eq hTin)
      have hout := multiPairConvXor_out_bounds cp X L (X - L) W ρ1 ρ3 (h12InteriorPairs c X L) T_in hH' hTin
      dsimp only at hout
      set pairs := h12InteriorPairs c X L
      have hGen_t : (tmGenH12InteriorPairs M).timeOf (c, (X, L)) ≤ C0 * BT :=
        le_trans hgen.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, S]; omega))
      have hGen_s : (tmGenH12InteriorPairs M).spaceOf (c, (X, L)) ≤ C0 * BS :=
        le_trans hgen.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, S]; omega))
      have hMc_t : (tmMultiPairConvXor M).timeOf (T_in, ((cp, (X, (L, X - L))), pairs)) ≤ C0 * BT :=
        le_trans hmc.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, mcTimeBudget, mcNumBad, pairs]; simp only [hLX, ↓reduceIte]; omega))
      have hMc_s : (tmMultiPairConvXor M).spaceOf (T_in, ((cp, (X, (L, X - L))), pairs)) ≤ C0 * BS :=
        le_trans hmc.2 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, mcSpaceBudget, mcNumBad, pairs]; simp only [hLX, ↓reduceIte]; omega))
      have hBadW_BT : (mcNumBad cp (X - L) pairs + 1) * (B2 + 1) * W ≤ BT := by
        have h1 : (mcNumBad cp (X - L) pairs + 1) * (B2 + 1) * W ≤
            (mcNumBad cp (X - L) pairs + 1) * (B2 + 1) * W * (W + (Nat.log 2 (2 * B2 * mcNumBad cp (X - L) pairs + 1) + 2)) :=
          Nat.le_mul_of_pos_right _ (by omega)
        dsimp only [BT, mcTimeBudget]; simp only [hLX, ↓reduceIte]; dsimp only [B2, pairs] at h1 ⊢; omega
      have hBadW_BS : (mcNumBad cp (X - L) pairs + 1) * (B2 + 1) * W ≤ BS := by
        dsimp only [BS, mcSpaceBudget]; simp only [hLX, ↓reduceIte]; dsimp only [B2, pairs]; omega
      have hOutEnc_T : (multiConvOutEnc (stageH12IntFn c q)).length ≤ 100 * BT := by
        dsimp only [stageH12IntFn, q, multiConvOutEnc]; simp only [hLX, decide_true, ↓reduceIte]
        rw [pairBitEnc_length]
        have hBN' : cpB1 cp * (L / cpW1 cp) ≤ BT := hBN_BT
        have hBad' : (mcNumBad cp (X - L) (h12InteriorPairs c X L) + 1) * (cpB2 cp + 1) * W ≤ BT := hBadW_BT
        linarith only [hout.2.1, hout.2.2.2.2, hBN', hBad', h1_BT]
      have hOutEnc_S : (multiConvOutEnc (stageH12IntFn c q)).length ≤ 100 * BS := by
        dsimp only [stageH12IntFn, q, multiConvOutEnc]; simp only [hLX, decide_true, ↓reduceIte]
        rw [pairBitEnc_length]
        have hBN' : cpB1 cp * (L / cpW1 cp) ≤ BS := hBN_BS
        have hBad' : (mcNumBad cp (X - L) (h12InteriorPairs c X L) + 1) * (cpB2 cp + 1) * W ≤ BS := hBadW_BS
        linarith only [hout.2.1, hout.2.2.2.2, hBN', hBad', h1_BS]
      have hOutEnc_raw : (multiConvOutEnc (multiPairConvXorFn (T_in, ((cp, (X, (L, X - L))), pairs)))).length ≤ 100 * BT := by
        simpa only [stageH12IntFn, q, hLX, decide_true, ↓reduceIte] using hOutEnc_T
      have hOutEnc_rawS : (multiConvOutEnc (multiPairConvXorFn (T_in, ((cp, (X, (L, X - L))), pairs)))).length ≤ 100 * BS := by
        simpa only [stageH12IntFn, q, hLX, decide_true, ↓reduceIte] using hOutEnc_S
      have hPrL : (pairListEnc pairs).length ≤ 140 * (S * W) := hgen.2.2
      have ⟨hSubP_t, hSubP_s, hSubP_o⟩ := tm_pair_ts sh12i_mX sh12i_mL q hX_t hX_s hL_t hL_s hInL hXL hLL
      have hsub_t : tmNatSub.timeOf (X, L) ≤ 80 * W := by have h := tmNatSub_timeOf_le (X, L); dsimp only at h; omega
      have hsub_s : tmNatSub.spaceOf (X, L) ≤ 80 * W := by have h := tmNatSub_spaceOf_le (X, L); dsimp only at h; omega
      have ⟨hX0_t, hX0_s⟩ := tm_comp_ts _ tmNatSub q hSubP_t hSubP_s hsub_t hsub_s hInL hSubP_o hX0L
      have ⟨hP1_t, hP1_s, hP1_o⟩ := tm_pair_ts sh12i_mL sh12i_mX0 q hL_t hL_s hX0_t hX0_s hInL hLL hX0L
      have ⟨hP2_t, hP2_s, hP2_o⟩ := tm_pair_ts sh12i_mX _ q hX_t hX_s hP1_t hP1_s hInL hXL hP1_o
      have ⟨hPar_t, hPar_s, hPar_o⟩ := tm_pair_ts sh12i_mCp _ q hCp_t hCp_s hP2_t hP2_s hInL hcpL hP2_o
      have ⟨hC_t, hC_s⟩ := tm_const_ts outerStageInEnc natEnc c q hInL hcl
      have ⟨hGp_t, hGp_s, hGp_o⟩ := tm_pair_ts (TM2Spec.const outerStageInEnc natEnc c) sh12i_mXL q hC_t hC_s hXLm_t hXLm_s hInL hcl hXLL2
      have ⟨hPr_t0, hPr_s0⟩ := tm_comp_ts _ (tmGenH12InteriorPairs M) q hGp_t hGp_s hGen_t hGen_s hInL hGp_o hPrL
      have hPr_t : (sh12i_mPairs c M).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by dsimp only [sh12i_mPairs]; linarith only [hPr_t0, hBN_BT, hSW_BT, hW_BT, hBT_C, h1_BT]
      have hPr_s : (sh12i_mPairs c M).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by dsimp only [sh12i_mPairs]; linarith only [hPr_s0, hBN_BS, hSW_BS, hW_BS, hBS_C, h1_BS]
      have ⟨hQ_t, hQ_s, hQ_o⟩ := tm_pair_ts sh12i_mParams (sh12i_mPairs c M) q hPar_t hPar_s hPr_t hPr_s hInL hPar_o hPrL
      have ⟨hAllP_t, hAllP_s, hAllP_o⟩ := tm_pair_ts sh12i_mTin _ q hTin_t hTin_s hQ_t hQ_s hInL hTinL hQ_o
      have ⟨hTh_t0, _⟩ := tm_comp_ts _ (tmMultiPairConvXor M) q hAllP_t hAllP_s hMc_t hMc_s hInL hAllP_o hOutEnc_raw
      have ⟨_, hTh_s0⟩ := tm_comp_ts _ (tmMultiPairConvXor M) q hAllP_t hAllP_s hMc_t hMc_s hInL hAllP_o hOutEnc_rawS
      refine ⟨by dsimp only [sh12i_mThen]; linarith only [hTh_t0, hBN_BT, hSW_BT, hW_BT, hBT_C, h1_BT],
              by dsimp only [sh12i_mThen]; linarith only [hTh_s0, hBN_BS, hSW_BS, hW_BS, hBS_C, h1_BS],
              hOutEnc_T, hOutEnc_S, ?_, ?_, ?_, ?_⟩
      · dsimp only [stageH12IntFn, q]; simp only [hLX, decide_true, ↓reduceIte]; exact hout.1
      · dsimp only [stageH12IntFn, q]; simp only [hLX, decide_true, ↓reduceIte]; exact hout.2.2.1
      · intro f hf; dsimp only [stageH12IntFn, q] at hf; simp only [hLX, decide_true, ↓reduceIte] at hf; exact hout.2.2.2.1 f hf
      · dsimp only [stageH12IntFn, q]; simp only [hLX, decide_true, ↓reduceIte]; exact hout.2.2.2.2
    · simp only [hLX, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hNilL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 1 := by simp [listBitEnc]
      have ⟨hNil_t, hNil_s⟩ := tm_const_ts outerStageInEnc (listBitEnc natEnc) [] q hInL hNilL
      have ⟨hEl_t, hEl_s, _⟩ := tm_pair_ts sh12i_mTin _ q hTin_t hTin_s hNil_t hNil_s hInL hTinL hNilL
      have hOutEnc_T : (multiConvOutEnc (stageH12IntFn c q)).length ≤ 100 * BT := by
        dsimp only [stageH12IntFn, q, multiConvOutEnc]; simp only [hLX, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [pairBitEnc_length]; simp only [listBitEnc, List.length_nil]; linarith only [hTinL, hBN_BT, h1_BT]
      have hOutEnc_S : (multiConvOutEnc (stageH12IntFn c q)).length ≤ 100 * BS := by
        dsimp only [stageH12IntFn, q, multiConvOutEnc]; simp only [hLX, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [pairBitEnc_length]; simp only [listBitEnc, List.length_nil]; linarith only [hTinL, hBN_BS, h1_BS]
      refine ⟨by dsimp only [sh12i_mElse]; linarith only [hEl_t, hBN_BT, hW_BT, hBT_C, h1_BT],
              by dsimp only [sh12i_mElse]; linarith only [hEl_s, hBN_BS, hW_BS, hBS_C, h1_BS],
              hOutEnc_T, hOutEnc_S, ?_, ?_, ?_, ?_⟩
      · dsimp only [stageH12IntFn, q]; simp [hLX, hTin]
      · dsimp only [stageH12IntFn, q]; simp [hLX]
      · intro f hf; dsimp only [stageH12IntFn, q] at hf; simp [hLX] at hf
      · dsimp only [stageH12IntFn, q]; simp [hLX, listBitEnc]
  have hct := tm2Spec_cond_timeOf sh12i_mCond (sh12i_mThen c M) sh12i_mElse q
  have hcs := tm2Spec_cond_spaceOf_le sh12i_mCond (sh12i_mThen c M) sh12i_mElse q
  have hEqT : (tmStageH12Int c M).timeOf q = (TM2Spec.cond sh12i_mCond (sh12i_mThen c M) sh12i_mElse).timeOf q := by
    unfold tmStageH12Int; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmStageH12Int c M).spaceOf q = (TM2Spec.cond sh12i_mCond (sh12i_mThen c M) sh12i_mElse).spaceOf q := by
    unfold tmStageH12Int; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 8 * C0 * BT = 10 ^ 8 * (C0 * BT) := by ring
  have hmS : 10 ^ 8 * C0 * BS = 10 ^ 8 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOut_and_br.2.2.2.2.1, hOut_and_br.2.2.2.2.2.1, hOut_and_br.2.2.2.2.2.2.1, hOut_and_br.2.2.2.2.2.2.2⟩
  · change (tmStageH12Int c M).timeOf q ≤ 10 ^ 8 * C0 * BT
    rw [hEqT]
    have hOutC : (multiConvOutEnc (if decide (L ≤ X) then multiPairConvXorFn (T_in, ((cp, (X, (L, X - L))), h12InteriorPairs c X L)) else (T_in, []))).length ≤ 100 * BT := hOut_and_br.2.2.1
    linarith only [hct, hCond_t, hOut_and_br.1, hInL, hOutC, hBN_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change (tmStageH12Int c M).spaceOf q ≤ 10 ^ 8 * C0 * BS
    rw [hEqS]
    have hOutC : (multiConvOutEnc (if decide (L ≤ X) then multiPairConvXorFn (T_in, ((cp, (X, (L, X - L))), h12InteriorPairs c X L)) else (T_in, []))).length ≤ 100 * BS := hOut_and_br.2.2.2.1
    linarith only [hcs, hCond_s, hOut_and_br.2.1, hInL, hOutC, hBN_BS, hW_BS, hBS_C, h1_BS, hmS]

private lemma tmStageH12Bnd_bounds (c : ℕ)
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L W ρ1 ρ3 : ℕ) (T_in : FlatSyndromeTape),
      1 ≤ c → 1 ≤ L → 100 ≤ W →
      (natEnc c).length ≤ W → (convParamsEnc cp).length ≤ W → (natEnc (X + L)).length ≤ W →
      T_in.length = (L / cpW1 cp) * cpB1 cp →
      MultiConvSizeHyp cp X L ((X / L) * L) (h12BoundaryPair c X L) W ρ1 ρ3 →
      let q : OuterStageIn := (T_in, (cp, (X, L)))
      let S := Nat.sqrt (X + L) + 2
      let BT := (cpB1 cp * (L / cpW1 cp) + 1) +
        (S * (mulTimeBound M (8 * W) + W) + W ^ 2) +
        mcTimeBudget M cp L ((X / L) * L) (h12BoundaryPair c X L) W ρ1 ρ3
      let BS := (cpB1 cp * (L / cpW1 cp) + 1) +
        (S * W + mulTimeBound M (8 * W) * maxPushCount M.tm) +
        mcSpaceBudget M cp L ((X / L) * L) (h12BoundaryPair c X L) W ρ1 ρ3
      (tmStageH12Bnd c M).timeOf q ≤ C * BT ∧
      (tmStageH12Bnd c M).spaceOf q ≤ C * BS ∧
      (stageH12BndFn c q).1.length = (L / cpW1 cp) * cpB1 cp ∧
      (stageH12BndFn c q).2.length ≤ 2 * cpB2 cp * mcNumBad cp ((X / L) * L) (h12BoundaryPair c X L) ∧
      (∀ f ∈ (stageH12BndFn c q).2, (natEnc f).length ≤ W) ∧
      (listBitEnc natEnc (stageH12BndFn c q).2).length ≤
        16 * ((mcNumBad cp ((X / L) * L) (h12BoundaryPair c X L) + 1) * (cpB2 cp + 1) * W) := by
  obtain ⟨Cgen, hCgen⟩ := tmGenH12BoundaryPair_bounds M
  obtain ⟨Cmc, hCmc⟩ := tmMultiPairConvXor_bounds M
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  set C0 := Cgen + Cmc + Cdiv + 1
  refine ⟨10 ^ 8 * C0, fun cp X L W ρ1 ρ3 T_in hc hL hW hcl hcpL hXLL hTin hH => ?_⟩
  set q : OuterStageIn := (T_in, (cp, (X, L)))
  set numW1 := L / cpW1 cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set S := Nat.sqrt (X + L) + 2; set pairs := h12BoundaryPair c X L
  set BT := (B1 * numW1 + 1) + (S * (mulTimeBound M (8 * W) + W) + W ^ 2) +
    mcTimeBudget M cp L ((X / L) * L) pairs W ρ1 ρ3
  set BS := (B1 * numW1 + 1) + (S * W + mulTimeBound M (8 * W) * maxPushCount M.tm) +
    mcSpaceBudget M cp L ((X / L) * L) pairs W ρ1 ρ3
  have hW_pos : 1 ≤ W := by omega
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hSW_BT : S * W ≤ BT := by
    have h1 : S * W ≤ S * (mulTimeBound M (8 * W) + W) := Nat.mul_le_mul_left S (Nat.le_add_left W _)
    dsimp only [BT]; omega
  have hSW_BS : S * W ≤ BS := by dsimp only [BS]; omega
  have hW_BT : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W hS1) hSW_BT
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W hS1) hSW_BS
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hTm_BT : mulTimeBound M (8 * W) ≤ BT := le_trans (Nat.le_add_right _ W) (le_trans (Nat.le_mul_of_pos_left _ hS1) (by dsimp only [BT]; omega))
  have hSm_BS : mulTimeBound M (8 * W) * maxPushCount M.tm ≤ BS := by dsimp only [BS]; omega
  have hBN_BT : B1 * numW1 ≤ BT := by dsimp only [BT]; omega
  have hBN_BS : B1 * numW1 ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW_pos hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW_pos hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hXL : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) hXLL
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) hXLL
  have hkL : (natEnc (X / L)).length ≤ W := le_trans (natEnc_length_div_le X L) hXL
  have hX0L : (natEnc ((X / L) * L)).length ≤ W := le_trans (natEnc_length_mono (Nat.div_mul_le_self X L)) hXL
  have hXLL2 : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hArgL : (pairBitEnc convParamsEnc nat2Enc (cp, (X, L))).length ≤ 9 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hTinL : (flatSyndromeTapeEnc T_in).length ≤ 4 * (B1 * numW1) + 1 := flatSyndromeTapeEnc_len_le hTin
  have hInL : (outerStageInEnc q).length ≤ 8 * (B1 * numW1) + 12 * W := by
    dsimp only [outerStageInEnc, q]; rw [pairBitEnc_length]; dsimp only; omega
  have hgen := hCgen c X L W hc hL hW_pos hcl hXLL; dsimp only at hgen
  have hmc := hCmc cp X L ((X / L) * L) W ρ1 ρ3 pairs T_in hH (le_of_eq hTin)
  have hout := multiPairConvXor_out_bounds cp X L ((X / L) * L) W ρ1 ρ3 pairs T_in hH hTin
  dsimp only at hout
  have hGen_t : (tmGenH12BoundaryPair M).timeOf (c, (X, L)) ≤ C0 * BT :=
    le_trans hgen.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, S]; omega))
  have hGen_s : (tmGenH12BoundaryPair M).spaceOf (c, (X, L)) ≤ C0 * BS :=
    le_trans hgen.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, S]; omega))
  have hMc_t : (tmMultiPairConvXor M).timeOf (T_in, ((cp, (X, (L, (X / L) * L))), pairs)) ≤ C0 * BT :=
    le_trans hmc.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, mcTimeBudget, mcNumBad]; omega))
  have hMc_s : (tmMultiPairConvXor M).spaceOf (T_in, ((cp, (X, (L, (X / L) * L))), pairs)) ≤ C0 * BS :=
    le_trans hmc.2 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, mcSpaceBudget, mcNumBad]; omega))
  have hBadW_BT : (mcNumBad cp ((X / L) * L) pairs + 1) * (B2 + 1) * W ≤ BT := by
    have h1 : (mcNumBad cp ((X / L) * L) pairs + 1) * (B2 + 1) * W ≤
        (mcNumBad cp ((X / L) * L) pairs + 1) * (B2 + 1) * W * (W + (Nat.log 2 (2 * B2 * mcNumBad cp ((X / L) * L) pairs + 1) + 2)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [BT, mcTimeBudget]; dsimp only [B2] at h1 ⊢; omega
  have hBadW_BS : (mcNumBad cp ((X / L) * L) pairs + 1) * (B2 + 1) * W ≤ BS := by
    dsimp only [BS, mcSpaceBudget, B2]; omega
  have hOutEnc_T : (multiConvOutEnc (multiPairConvXorFn (T_in, ((cp, (X, (L, (X / L) * L))), pairs)))).length ≤ 100 * BT := by
    dsimp only [multiConvOutEnc]; rw [pairBitEnc_length]
    have hBN' : cpB1 cp * (L / cpW1 cp) ≤ BT := hBN_BT
    have hBad' : (mcNumBad cp ((X / L) * L) pairs + 1) * (cpB2 cp + 1) * W ≤ BT := hBadW_BT
    linarith only [hout.2.1, hout.2.2.2.2, hBN', hBad', h1_BT]
  have hOutEnc_S : (multiConvOutEnc (multiPairConvXorFn (T_in, ((cp, (X, (L, (X / L) * L))), pairs)))).length ≤ 100 * BS := by
    dsimp only [multiConvOutEnc]; rw [pairBitEnc_length]
    have hBN' : cpB1 cp * (L / cpW1 cp) ≤ BS := hBN_BS
    have hBad' : (mcNumBad cp ((X / L) * L) pairs + 1) * (cpB2 cp + 1) * W ≤ BS := hBadW_BS
    linarith only [hout.2.1, hout.2.2.2.2, hBN', hBad', h1_BS]
  have hPrL : (pairListEnc pairs).length ≤ 40 * (S * W) := hgen.2.2
  have hdiv := hCdiv (X, L) trivial; dsimp only at hdiv
  have hdiv_t : tmNatDiv.timeOf (X, L) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc X).length + (natEnc L).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [h1, h2, hW2_BT] : ((natEnc X).length + (natEnc L).length + 1) ^ 2 ≤ 9 * BT)
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv.1 (h4 ▸ h3)
  have hdiv_s : tmNatDiv.spaceOf (X, L) ≤ 3 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [hXL, hLL, hW_BS, hW_pos] : (natEnc X).length + (natEnc L).length + 1 ≤ 3 * BS)
    have h2 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv.2.1 (h2 ▸ h1)
  have hmul := tmNatMul_bounds_simple M (X / L) L W hW_pos hkL hLL
  have hmul_t : (tmNatMul M).timeOf (X / L, L) ≤ 200 * (mulTimeBound M (8 * W) + W) := by
    have := mulTimeBound_mono M (by omega : 2 * W ≤ 8 * W); linarith only [hmul.1, this]
  have hmul_s : (tmNatMul M).spaceOf (X / L, L) ≤ 200 * (mulTimeBound M (8 * W) * maxPushCount M.tm + W) := by
    have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (by omega : 2 * W ≤ 8 * W)); linarith only [hmul.2, this]
  have ⟨hTin_t, hTin_s⟩ := tm_fst_ts flatSyndromeTapeEnc _ q hTinL hArgL
  have ⟨hArg_t, hArg_s⟩ := tm_snd_ts flatSyndromeTapeEnc _ q hTinL hArgL
  have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc nat2Enc (cp, (X, L)) hcpL hXLL2
  have ⟨hXLf_t, hXLf_s⟩ := tm_snd_ts convParamsEnc nat2Enc (cp, (X, L)) hcpL hXLL2
  have ⟨hCp_t, hCp_s⟩ := tm_comp_ts sh12i_mArg (TM2Spec.fst _ _) q hArg_t hArg_s hCpf_t hCpf_s hInL hArgL hcpL
  have ⟨hXLm_t, hXLm_s⟩ := tm_comp_ts sh12i_mArg (TM2Spec.snd _ _) q hArg_t hArg_s hXLf_t hXLf_s hInL hArgL hXLL2
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hX_t, hX_s⟩ := tm_comp_ts sh12i_mXL (TM2Spec.fst _ _) q hXLm_t hXLm_s hXf_t hXf_s hInL hXLL2 hXL
  have ⟨hL_t, hL_s⟩ := tm_comp_ts sh12i_mXL (TM2Spec.snd _ _) q hXLm_t hXLm_s hLf_t hLf_s hInL hXLL2 hLL
  have ⟨hKp_t, hKp_s, hKp_o⟩ := tm_pair_ts sh12i_mX sh12i_mL q hX_t hX_s hL_t hL_s hInL hXL hLL
  have ⟨hK_t0, hK_s0⟩ := tm_comp_ts _ tmNatDiv q hKp_t hKp_s hdiv_t hdiv_s hInL hKp_o hkL
  have hK_t : sh12b_mK.timeOf q ≤ 2 * 10 ^ 4 * (C0 * BT) := by dsimp only [sh12b_mK]; linarith only [hK_t0, hBN_BT, hW_BT, hBT_C, h1_BT]
  have hK_s : sh12b_mK.spaceOf q ≤ 2 * 10 ^ 4 * (C0 * BS) := by dsimp only [sh12b_mK]; linarith only [hK_s0, hBN_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hX0p_t, hX0p_s, hX0p_o⟩ := tm_pair_ts sh12b_mK sh12i_mL q hK_t hK_s hL_t hL_s hInL hkL hLL
  have ⟨hX0_t0, hX0_s0⟩ := tm_comp_ts _ (tmNatMul M) q hX0p_t hX0p_s hmul_t hmul_s hInL hX0p_o hX0L
  have hX0_t : (sh12b_mX0 M).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by dsimp only [sh12b_mX0]; linarith only [hX0_t0, hTm_BT, hBN_BT, hW_BT, hBT_C, h1_BT]
  have hX0_s : (sh12b_mX0 M).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by dsimp only [sh12b_mX0]; linarith only [hX0_s0, hSm_BS, hBN_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hP1_t, hP1_s, hP1_o⟩ := tm_pair_ts sh12i_mL (sh12b_mX0 M) q hL_t hL_s hX0_t hX0_s hInL hLL hX0L
  have ⟨hP2_t, hP2_s, hP2_o⟩ := tm_pair_ts sh12i_mX _ q hX_t hX_s hP1_t hP1_s hInL hXL hP1_o
  have ⟨hPar_t, hPar_s, hPar_o⟩ := tm_pair_ts sh12i_mCp _ q hCp_t hCp_s hP2_t hP2_s hInL hcpL hP2_o
  have ⟨hC_t, hC_s⟩ := tm_const_ts outerStageInEnc natEnc c q hInL hcl
  have ⟨hGp_t, hGp_s, hGp_o⟩ := tm_pair_ts (TM2Spec.const outerStageInEnc natEnc c) sh12i_mXL q hC_t hC_s hXLm_t hXLm_s hInL hcl hXLL2
  have ⟨hPr_t0, hPr_s0⟩ := tm_comp_ts _ (tmGenH12BoundaryPair M) q hGp_t hGp_s hGen_t hGen_s hInL hGp_o hPrL
  have hPr_t : (sh12b_mPairs c M).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by dsimp only [sh12b_mPairs]; linarith only [hPr_t0, hBN_BT, hSW_BT, hW_BT, hBT_C, h1_BT]
  have hPr_s : (sh12b_mPairs c M).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by dsimp only [sh12b_mPairs]; linarith only [hPr_s0, hBN_BS, hSW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hQ_t, hQ_s, hQ_o⟩ := tm_pair_ts (sh12b_mParams M) (sh12b_mPairs c M) q hPar_t hPar_s hPr_t hPr_s hInL hPar_o hPrL
  have ⟨hAllP_t, hAllP_s, hAllP_o⟩ := tm_pair_ts sh12i_mTin _ q hTin_t hTin_s hQ_t hQ_s hInL hTinL hQ_o
  have ⟨hAll_t, _⟩ := tm_comp_ts _ (tmMultiPairConvXor M) q hAllP_t hAllP_s hMc_t hMc_s hInL hAllP_o hOutEnc_T
  have ⟨_, hAll_s⟩ := tm_comp_ts _ (tmMultiPairConvXor M) q hAllP_t hAllP_s hMc_t hMc_s hInL hAllP_o hOutEnc_S
  have hEqT : (tmStageH12Bnd c M).timeOf q = (TM2Spec.comp (TM2Spec.pair sh12i_mTin (TM2Spec.pair (sh12b_mParams M) (sh12b_mPairs c M))) (tmMultiPairConvXor M)).timeOf q := by
    unfold tmStageH12Bnd; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmStageH12Bnd c M).spaceOf q = (TM2Spec.comp (TM2Spec.pair sh12i_mTin (TM2Spec.pair (sh12b_mParams M) (sh12b_mPairs c M))) (tmMultiPairConvXor M)).spaceOf q := by
    unfold tmStageH12Bnd; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 8 * C0 * BT = 10 ^ 8 * (C0 * BT) := by ring
  have hmS : 10 ^ 8 * C0 * BS = 10 ^ 8 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hout.1, hout.2.2.1, hout.2.2.2.1, hout.2.2.2.2⟩
  · change (tmStageH12Bnd c M).timeOf q ≤ 10 ^ 8 * C0 * BT
    rw [hEqT]; linarith only [hAll_t, hBN_BT, hSW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change (tmStageH12Bnd c M).spaceOf q ≤ 10 ^ 8 * C0 * BS
    rw [hEqS]; linarith only [hAll_s, hBN_BS, hSW_BS, hW_BS, hBS_C, h1_BS, hmS]

private lemma tmStageH3Off_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L W ρ1 ρ3 : ℕ) (T_in : FlatSyndromeTape),
      2 ≤ L → 2 ∣ L → 100 ≤ W →
      (convParamsEnc cp).length ≤ W → (natEnc (2 * X + 2 * L)).length ≤ W →
      T_in.length = (L / cpW1 cp) * cpB1 cp →
      (2 * L ≤ 2 * X → MultiConvSizeHyp cp X L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3) →
      let q : OuterStageIn := (T_in, (cp, (X, L)))
      let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
      let S := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
      let BT := (cpB1 cp * (L / cpW1 cp) + 1) +
        (S * (mulTimeBound M (4 * W) + W) + (jLimit + 1) * W ^ 2) +
        (if 2 * L ≤ 2 * X then mcTimeBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0)
      let BS := (cpB1 cp * (L / cpW1 cp) + 1) +
        (S * W + mulTimeBound M (4 * W) * maxPushCount M.tm) +
        (if 2 * L ≤ 2 * X then mcSpaceBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0)
      (tmStageH3Off M).timeOf q ≤ C * BT ∧
      (tmStageH3Off M).spaceOf q ≤ C * BS ∧
      (stageH3OffFn q).1.length = (L / cpW1 cp) * cpB1 cp ∧
      (stageH3OffFn q).2.length ≤ (if 2 * L ≤ 2 * X then 2 * cpB2 cp * mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) ∧
      (∀ f ∈ (stageH3OffFn q).2, (natEnc f).length ≤ W) ∧
      (listBitEnc natEnc (stageH3OffFn q).2).length ≤
        (if 2 * L ≤ 2 * X then 16 * ((mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) + 1) * (cpB2 cp + 1) * W) else 0) := by
  obtain ⟨Cgen, hCgen⟩ := tmGenH3OffDiagPairs_bounds M
  obtain ⟨Cmc, hCmc⟩ := tmMultiPairConvXor_bounds M
  set C0 := Cgen + Cmc + 1
  refine ⟨10 ^ 8 * C0, fun cp X L W ρ1 ρ3 T_in hL hL_ev hW hcpL h2XLL hTin hH => ?_⟩
  set q : OuterStageIn := (T_in, (cp, (X, L)))
  set numW1 := L / cpW1 cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  set S := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
  set BT := (B1 * numW1 + 1) + (S * (mulTimeBound M (4 * W) + W) + (jLimit + 1) * W ^ 2) +
    (if 2 * L ≤ 2 * X then mcTimeBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0)
  set BS := (B1 * numW1 + 1) + (S * W + mulTimeBound M (4 * W) * maxPushCount M.tm) +
    (if 2 * L ≤ 2 * X then mcSpaceBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0)
  have hW_pos : 1 ≤ W := by omega
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hSW_BT : S * W ≤ BT := by
    have h1 : S * W ≤ S * (mulTimeBound M (4 * W) + W) := Nat.mul_le_mul_left S (Nat.le_add_left W _)
    dsimp only [BT]; omega
  have hSW_BS : S * W ≤ BS := by dsimp only [BS]; omega
  have hW_BT : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W hS1) hSW_BT
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W hS1) hSW_BS
  have hBN_BT : B1 * numW1 ≤ BT := by dsimp only [BT]; omega
  have hBN_BS : B1 * numW1 ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW_pos hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW_pos hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hXL : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (by omega : X ≤ 2 * X + 2 * L)) h2XLL
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (by omega : L ≤ 2 * X + 2 * L)) h2XLL
  have h2XL : (natEnc (X + X)).length ≤ W := le_trans (natEnc_length_mono (by omega : X + X ≤ 2 * X + 2 * L)) h2XLL
  have h2LL : (natEnc (L + L)).length ≤ W := le_trans (natEnc_length_mono (by omega : L + L ≤ 2 * X + 2 * L)) h2XLL
  have hL2L : (natEnc (L / 2)).length ≤ W := le_trans (natEnc_length_div_le L 2) hLL
  have hX0L : (natEnc (X - L / 2)).length ≤ W := le_trans (natEnc_length_sub_le X (L / 2)) hXL
  have hXLL2 : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hArgL : (pairBitEnc convParamsEnc nat2Enc (cp, (X, L))).length ≤ 9 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hTinL : (flatSyndromeTapeEnc T_in).length ≤ 4 * (B1 * numW1) + 1 := flatSyndromeTapeEnc_len_le hTin
  have hInL : (outerStageInEnc q).length ≤ 8 * (B1 * numW1) + 12 * W := by
    dsimp only [outerStageInEnc, q]; rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hTin_t, hTin_s⟩ := tm_fst_ts flatSyndromeTapeEnc _ q hTinL hArgL
  have ⟨hArg_t, hArg_s⟩ := tm_snd_ts flatSyndromeTapeEnc _ q hTinL hArgL
  have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc nat2Enc (cp, (X, L)) hcpL hXLL2
  have ⟨hXLf_t, hXLf_s⟩ := tm_snd_ts convParamsEnc nat2Enc (cp, (X, L)) hcpL hXLL2
  have ⟨hCp_t, hCp_s⟩ := tm_comp_ts sh12i_mArg (TM2Spec.fst _ _) q hArg_t hArg_s hCpf_t hCpf_s hInL hArgL hcpL
  have ⟨hXLm_t, hXLm_s⟩ := tm_comp_ts sh12i_mArg (TM2Spec.snd _ _) q hArg_t hArg_s hXLf_t hXLf_s hInL hArgL hXLL2
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hX_t, hX_s⟩ := tm_comp_ts sh12i_mXL (TM2Spec.fst _ _) q hXLm_t hXLm_s hXf_t hXf_s hInL hXLL2 hXL
  have ⟨hL_t, hL_s⟩ := tm_comp_ts sh12i_mXL (TM2Spec.snd _ _) q hXLm_t hXLm_s hLf_t hLf_s hInL hXLL2 hLL
  have ⟨h2Xp_t, h2Xp_s, h2Xp_o⟩ := tm_pair_ts sh12i_mX sh12i_mX q hX_t hX_s hX_t hX_s hInL hXL hXL
  have haX_t : tmNatAdd.timeOf (X, X) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (X, X); dsimp only at h; omega
  have haX_s : tmNatAdd.spaceOf (X, X) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (X, X); dsimp only at h; omega
  have ⟨h2X_t, h2X_s⟩ := tm_comp_ts _ tmNatAdd q h2Xp_t h2Xp_s haX_t haX_s hInL h2Xp_o h2XL
  have ⟨h2Lp_t, h2Lp_s, h2Lp_o⟩ := tm_pair_ts sh12i_mL sh12i_mL q hL_t hL_s hL_t hL_s hInL hLL hLL
  have haL_t : tmNatAdd.timeOf (L, L) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (L, L); dsimp only at h; omega
  have haL_s : tmNatAdd.spaceOf (L, L) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (L, L); dsimp only at h; omega
  have ⟨h2L_t, h2L_s⟩ := tm_comp_ts _ tmNatAdd q h2Lp_t h2Lp_s haL_t haL_s hInL h2Lp_o h2LL
  have ⟨hCondP_t, hCondP_s, hCondP_o⟩ := tm_pair_ts sh3o_m2L sh3o_m2X q h2L_t h2L_s h2X_t h2X_s hInL h2LL h2XL
  have hle_t : tmNatLe.timeOf (L + L, X + X) ≤ 80 * W := by have h := tmNatLe_timeOf_le (L + L, X + X); dsimp only at h; omega
  have hle_s : tmNatLe.spaceOf (L + L, X + X) ≤ 80 * W := by have h := tmNatLe_spaceOf_le (L + L, X + X); dsimp only at h; omega
  have ⟨hCond_t0, hCond_s0⟩ := tm_comp_ts _ tmNatLe q hCondP_t hCondP_s hle_t hle_s hInL hCondP_o (by simp [boolBitEnc] : (boolBitEnc _).length ≤ 1)
  have hCond_t : sh3o_mCond.timeOf q ≤ 10 ^ 5 * BT := by dsimp only [sh3o_mCond]; linarith only [hCond_t0, hBN_BT, hW_BT, h1_BT]
  have hCond_s : sh3o_mCond.spaceOf q ≤ 10 ^ 5 * BS := by dsimp only [sh3o_mCond]; linarith only [hCond_s0, hBN_BS, hW_BS, h1_BS]
  have hcond_eq : decide (L + L ≤ X + X) = decide (2 * L ≤ 2 * X) := by
    rw [show L + L = 2 * L by omega, show X + X = 2 * X by omega]
  have hOut_and_br :
      (if decide (L + L ≤ X + X) then (sh3o_mThen M).timeOf q else sh12i_mElse.timeOf q) ≤ 10 ^ 7 * (C0 * BT) ∧
      (if decide (L + L ≤ X + X) then (sh3o_mThen M).spaceOf q else sh12i_mElse.spaceOf q) ≤ 10 ^ 7 * (C0 * BS) ∧
      (multiConvOutEnc (stageH3OffFn q)).length ≤ 100 * BT ∧
      (multiConvOutEnc (stageH3OffFn q)).length ≤ 100 * BS ∧
      (stageH3OffFn q).1.length = numW1 * B1 ∧
      (stageH3OffFn q).2.length ≤ (if 2 * L ≤ 2 * X then 2 * B2 * mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) ∧
      (∀ f ∈ (stageH3OffFn q).2, (natEnc f).length ≤ W) ∧
      (listBitEnc natEnc (stageH3OffFn q).2).length ≤
        (if 2 * L ≤ 2 * X then 16 * ((mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) + 1) * (B2 + 1) * W) else 0) := by
    rw [hcond_eq]
    by_cases h2LX : 2 * L ≤ 2 * X
    · simp only [h2LX, decide_true, ↓reduceIte]
      have hH' := hH h2LX
      have hgen := hCgen X L W hL hL_ev hW_pos h2XLL; dsimp only at hgen
      have hmc := hCmc cp X L (X - L / 2) W ρ1 ρ3 (h3OffDiagPairs X L) T_in hH' (le_of_eq hTin)
      have hout := multiPairConvXor_out_bounds cp X L (X - L / 2) W ρ1 ρ3 (h3OffDiagPairs X L) T_in hH' hTin
      dsimp only at hout
      set pairs := h3OffDiagPairs X L
      have hGen_t : (tmGenH3OffDiagPairs M).timeOf (X, L) ≤ C0 * BT :=
        le_trans hgen.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, S, jLimit]; omega))
      have hGen_s : (tmGenH3OffDiagPairs M).spaceOf (X, L) ≤ C0 * BS :=
        le_trans hgen.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, S, jLimit]; omega))
      have hMc_t : (tmMultiPairConvXor M).timeOf (T_in, ((cp, (X, (L, X - L / 2))), pairs)) ≤ C0 * BT :=
        le_trans hmc.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, mcTimeBudget, mcNumBad, pairs]; simp only [h2LX, ↓reduceIte]; omega))
      have hMc_s : (tmMultiPairConvXor M).spaceOf (T_in, ((cp, (X, (L, X - L / 2))), pairs)) ≤ C0 * BS :=
        le_trans hmc.2 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, mcSpaceBudget, mcNumBad, pairs]; simp only [h2LX, ↓reduceIte]; omega))
      have hBadW_BT : (mcNumBad cp (X - L / 2) pairs + 1) * (B2 + 1) * W ≤ BT := by
        have h1 : (mcNumBad cp (X - L / 2) pairs + 1) * (B2 + 1) * W ≤
            (mcNumBad cp (X - L / 2) pairs + 1) * (B2 + 1) * W * (W + (Nat.log 2 (2 * B2 * mcNumBad cp (X - L / 2) pairs + 1) + 2)) :=
          Nat.le_mul_of_pos_right _ (by omega)
        dsimp only [BT, mcTimeBudget]; simp only [h2LX, ↓reduceIte]; dsimp only [B2, pairs] at h1 ⊢; omega
      have hBadW_BS : (mcNumBad cp (X - L / 2) pairs + 1) * (B2 + 1) * W ≤ BS := by
        dsimp only [BS, mcSpaceBudget]; simp only [h2LX, ↓reduceIte]; dsimp only [B2, pairs]; omega
      have hOutEnc_T : (multiConvOutEnc (stageH3OffFn q)).length ≤ 100 * BT := by
        dsimp only [stageH3OffFn, q, multiConvOutEnc]; simp only [h2LX, decide_true, ↓reduceIte]
        rw [pairBitEnc_length]
        have hBN' : cpB1 cp * (L / cpW1 cp) ≤ BT := hBN_BT
        have hBad' : (mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) + 1) * (cpB2 cp + 1) * W ≤ BT := hBadW_BT
        linarith only [hout.2.1, hout.2.2.2.2, hBN', hBad', h1_BT]
      have hOutEnc_S : (multiConvOutEnc (stageH3OffFn q)).length ≤ 100 * BS := by
        dsimp only [stageH3OffFn, q, multiConvOutEnc]; simp only [h2LX, decide_true, ↓reduceIte]
        rw [pairBitEnc_length]
        have hBN' : cpB1 cp * (L / cpW1 cp) ≤ BS := hBN_BS
        have hBad' : (mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) + 1) * (cpB2 cp + 1) * W ≤ BS := hBadW_BS
        linarith only [hout.2.1, hout.2.2.2.2, hBN', hBad', h1_BS]
      have hOutEnc_raw : (multiConvOutEnc (multiPairConvXorFn (T_in, ((cp, (X, (L, X - L / 2))), pairs)))).length ≤ 100 * BT := by
        simpa only [stageH3OffFn, q, h2LX, decide_true, ↓reduceIte] using hOutEnc_T
      have hOutEnc_rawS : (multiConvOutEnc (multiPairConvXorFn (T_in, ((cp, (X, (L, X - L / 2))), pairs)))).length ≤ 100 * BS := by
        simpa only [stageH3OffFn, q, h2LX, decide_true, ↓reduceIte] using hOutEnc_S
      have hPrL : (pairListEnc pairs).length ≤ 140 * (S * W) := hgen.2.2
      have hsh_t : tmNatShiftR1.timeOf L ≤ 20 * W := by have := tmNatShiftR1_timeOf_le L; omega
      have hsh_s : tmNatShiftR1.spaceOf L ≤ 20 * W := by have := tmNatShiftR1_spaceOf_le L; omega
      have ⟨hL2_t, hL2_s⟩ := tm_comp_ts sh12i_mL tmNatShiftR1 q hL_t hL_s hsh_t hsh_s hInL hLL hL2L
      have ⟨hSubP_t, hSubP_s, hSubP_o⟩ := tm_pair_ts sh12i_mX sh3o_mL2 q hX_t hX_s hL2_t hL2_s hInL hXL hL2L
      have hsub_t : tmNatSub.timeOf (X, L / 2) ≤ 80 * W := by have h := tmNatSub_timeOf_le (X, L / 2); dsimp only at h; omega
      have hsub_s : tmNatSub.spaceOf (X, L / 2) ≤ 80 * W := by have h := tmNatSub_spaceOf_le (X, L / 2); dsimp only at h; omega
      have ⟨hX0_t, hX0_s⟩ := tm_comp_ts _ tmNatSub q hSubP_t hSubP_s hsub_t hsub_s hInL hSubP_o hX0L
      have ⟨hP1_t, hP1_s, hP1_o⟩ := tm_pair_ts sh12i_mL sh3o_mX0 q hL_t hL_s hX0_t hX0_s hInL hLL hX0L
      have ⟨hP2_t, hP2_s, hP2_o⟩ := tm_pair_ts sh12i_mX _ q hX_t hX_s hP1_t hP1_s hInL hXL hP1_o
      have ⟨hPar_t, hPar_s, hPar_o⟩ := tm_pair_ts sh12i_mCp _ q hCp_t hCp_s hP2_t hP2_s hInL hcpL hP2_o
      have ⟨hPr_t0, hPr_s0⟩ := tm_comp_ts sh12i_mXL (tmGenH3OffDiagPairs M) q hXLm_t hXLm_s hGen_t hGen_s hInL hXLL2 hPrL
      have hPr_t : (sh3o_mPairs M).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by dsimp only [sh3o_mPairs]; linarith only [hPr_t0, hBN_BT, hSW_BT, hW_BT, hBT_C, h1_BT]
      have hPr_s : (sh3o_mPairs M).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by dsimp only [sh3o_mPairs]; linarith only [hPr_s0, hBN_BS, hSW_BS, hW_BS, hBS_C, h1_BS]
      have ⟨hQ_t, hQ_s, hQ_o⟩ := tm_pair_ts sh3o_mParams (sh3o_mPairs M) q hPar_t hPar_s hPr_t hPr_s hInL hPar_o hPrL
      have ⟨hAllP_t, hAllP_s, hAllP_o⟩ := tm_pair_ts sh12i_mTin _ q hTin_t hTin_s hQ_t hQ_s hInL hTinL hQ_o
      have ⟨hTh_t0, _⟩ := tm_comp_ts _ (tmMultiPairConvXor M) q hAllP_t hAllP_s hMc_t hMc_s hInL hAllP_o hOutEnc_raw
      have ⟨_, hTh_s0⟩ := tm_comp_ts _ (tmMultiPairConvXor M) q hAllP_t hAllP_s hMc_t hMc_s hInL hAllP_o hOutEnc_rawS
      refine ⟨by dsimp only [sh3o_mThen]; linarith only [hTh_t0, hBN_BT, hSW_BT, hW_BT, hBT_C, h1_BT],
              by dsimp only [sh3o_mThen]; linarith only [hTh_s0, hBN_BS, hSW_BS, hW_BS, hBS_C, h1_BS],
              hOutEnc_T, hOutEnc_S, ?_, ?_, ?_, ?_⟩
      · dsimp only [stageH3OffFn, q]; simp only [h2LX, decide_true, ↓reduceIte]; exact hout.1
      · dsimp only [stageH3OffFn, q]; simp only [h2LX, decide_true, ↓reduceIte]; exact hout.2.2.1
      · intro f hf; dsimp only [stageH3OffFn, q] at hf; simp only [h2LX, decide_true, ↓reduceIte] at hf; exact hout.2.2.2.1 f hf
      · dsimp only [stageH3OffFn, q]; simp only [h2LX, decide_true, ↓reduceIte]; exact hout.2.2.2.2
    · simp only [h2LX, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hNilL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 1 := by simp [listBitEnc]
      have ⟨hNil_t, hNil_s⟩ := tm_const_ts outerStageInEnc (listBitEnc natEnc) [] q hInL hNilL
      have ⟨hEl_t, hEl_s, _⟩ := tm_pair_ts sh12i_mTin _ q hTin_t hTin_s hNil_t hNil_s hInL hTinL hNilL
      have hOutEnc_T : (multiConvOutEnc (stageH3OffFn q)).length ≤ 100 * BT := by
        dsimp only [stageH3OffFn, q, multiConvOutEnc]; simp only [h2LX, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [pairBitEnc_length]; simp only [listBitEnc, List.length_nil]; linarith only [hTinL, hBN_BT, h1_BT]
      have hOutEnc_S : (multiConvOutEnc (stageH3OffFn q)).length ≤ 100 * BS := by
        dsimp only [stageH3OffFn, q, multiConvOutEnc]; simp only [h2LX, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [pairBitEnc_length]; simp only [listBitEnc, List.length_nil]; linarith only [hTinL, hBN_BS, h1_BS]
      refine ⟨by dsimp only [sh12i_mElse]; linarith only [hEl_t, hBN_BT, hW_BT, hBT_C, h1_BT],
              by dsimp only [sh12i_mElse]; linarith only [hEl_s, hBN_BS, hW_BS, hBS_C, h1_BS],
              hOutEnc_T, hOutEnc_S, ?_, ?_, ?_, ?_⟩
      · dsimp only [stageH3OffFn, q]; simp [h2LX, hTin]
      · dsimp only [stageH3OffFn, q]; simp [h2LX]
      · intro f hf; dsimp only [stageH3OffFn, q] at hf; simp [h2LX] at hf
      · dsimp only [stageH3OffFn, q]; simp [h2LX, listBitEnc]
  have hct := tm2Spec_cond_timeOf sh3o_mCond (sh3o_mThen M) sh12i_mElse q
  have hcs := tm2Spec_cond_spaceOf_le sh3o_mCond (sh3o_mThen M) sh12i_mElse q
  have hEqT : (tmStageH3Off M).timeOf q = (TM2Spec.cond sh3o_mCond (sh3o_mThen M) sh12i_mElse).timeOf q := by
    unfold tmStageH3Off; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmStageH3Off M).spaceOf q = (TM2Spec.cond sh3o_mCond (sh3o_mThen M) sh12i_mElse).spaceOf q := by
    unfold tmStageH3Off; exact tmSpecCongr_spaceOf _ _ q
  have hfn_eq : (if decide (L + L ≤ X + X) then multiPairConvXorFn (T_in, ((cp, (X, (L, X - L / 2))), h3OffDiagPairs X L)) else (T_in, [])) =
      stageH3OffFn q := by
    dsimp only [stageH3OffFn, q]; rw [hcond_eq]
  have hmT : 10 ^ 8 * C0 * BT = 10 ^ 8 * (C0 * BT) := by ring
  have hmS : 10 ^ 8 * C0 * BS = 10 ^ 8 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOut_and_br.2.2.2.2.1, hOut_and_br.2.2.2.2.2.1, hOut_and_br.2.2.2.2.2.2.1, hOut_and_br.2.2.2.2.2.2.2⟩
  · change (tmStageH3Off M).timeOf q ≤ 10 ^ 8 * C0 * BT
    rw [hEqT]
    have hOutC : (multiConvOutEnc (if decide (L + L ≤ X + X) then multiPairConvXorFn (T_in, ((cp, (X, (L, X - L / 2))), h3OffDiagPairs X L)) else (T_in, []))).length ≤ 100 * BT := by
      rw [hfn_eq]; exact hOut_and_br.2.2.1
    linarith only [hct, hCond_t, hOut_and_br.1, hInL, hOutC, hBN_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change (tmStageH3Off M).spaceOf q ≤ 10 ^ 8 * C0 * BS
    rw [hEqS]
    have hOutC : (multiConvOutEnc (if decide (L + L ≤ X + X) then multiPairConvXorFn (T_in, ((cp, (X, (L, X - L / 2))), h3OffDiagPairs X L)) else (T_in, []))).length ≤ 100 * BS := by
      rw [hfn_eq]; exact hOut_and_br.2.2.2.1
    linarith only [hcs, hCond_s, hOut_and_br.2.1, hInL, hOutC, hBN_BS, hW_BS, hBS_C, h1_BS, hmS]

set_option maxHeartbeats 800000 in
private lemma tmStageH3Near_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cpNear : ConvParams) (X L e L2 W ρ1 ρ3 : ℕ) (T_in : FlatSyndromeTape),
      let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
      let yI := jLimit * L
      let h := 2 ^ e
      let D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1
      let Pdiag := 32 * D + 1
      H3DyadicSizeHyp cpNear X L yI e L2 W ρ1 ρ3 →
      T_in.length = (L / cpW1 cpNear) * cpB1 cpNear →
      let q : NearStageIn := (T_in, ((cpNear, (X, L)), (e, L2)))
      let BT := h3NearBT M cpNear X L yI e L2 W ρ1 ρ3 +
        (D * (mulTimeBound M (4 * W) + W) + (h + 1) * W ^ 2) +
        ((L / cpW1 cpNear + 1) * (cpB1 cpNear + 1) + Pdiag * ((cpB1 cpNear + 1) * W ^ 3 + W * (Nat.log 2 Pdiag + 2)) + W)
      let BS := h3NearBS M cpNear X L yI e L2 W ρ1 ρ3 +
        (D * W + mulTimeBound M (4 * W) * maxPushCount M.tm) +
        ((L / cpW1 cpNear + 1) * (cpB1 cpNear + 1) + Pdiag * (cpB1 cpNear + W) + (cpB1 cpNear + 1) * W)
      (tmStageH3Near M).timeOf q ≤ C * BT ∧
      (tmStageH3Near M).spaceOf q ≤ C * BS ∧
      (stageH3NearFn q).1.length = (L / cpW1 cpNear) * cpB1 cpNear ∧
      (stageH3NearFn q).2.length ≤ 2 * cpB2 cpNear * h3NearNumBad cpNear X L yI e L2 ∧
      (∀ f ∈ (stageH3NearFn q).2, (natEnc f).length ≤ W) ∧
      (listBitEnc natEnc (stageH3NearFn q).2).length ≤
        16 * ((h3NearNumBad cpNear X L yI e L2 + 2 * h + 1) * (cpB2 cpNear + 1) * W) := by
  obtain ⟨Cnear, hCnear⟩ := tmH3NearOffDiag_bounds M
  obtain ⟨Cdiag, hCdiag⟩ := tmH3DiagPoints_bounds M
  obtain ⟨Cpx, hCpx⟩ := tmXorPointsIntoTape_bounds
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Cw1, hCw1⟩ := isLinM_tmCpW1
  obtain ⟨Cb1, hCb1⟩ := isLinM_tmCpB1
  obtain ⟨Cr2, hCr2⟩ := isLinM_tmCpR2
  obtain ⟨Cp2, hCp2⟩ := isLinM_tmCpPf2
  set C0 := Cnear + Cdiag + Cpx + Cdiv + Cw1 + Cb1 + Cr2 + Cp2 + 1
  refine ⟨10 ^ 13 * C0, fun cpNear X L e L2 W ρ1 ρ3 T_in hH hTin => ?_⟩
  set jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  set yI := jLimit * L; set h := 2 ^ e
  set W1 := cpW1 cpNear; set B1 := cpB1 cpNear; set B2 := cpB2 cpNear
  set R2 := cpR2 cpNear; set P_f2 := cpPf2 cpNear
  set numW1 := L / W1; set D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1; set Pdiag := 32 * D + 1
  set q : NearStageIn := (T_in, ((cpNear, (X, L)), (e, L2)))
  set BT := h3NearBT M cpNear X L yI e L2 W ρ1 ρ3 +
    (D * (mulTimeBound M (4 * W) + W) + (h + 1) * W ^ 2) +
    ((numW1 + 1) * (B1 + 1) + Pdiag * ((B1 + 1) * W ^ 3 + W * (Nat.log 2 Pdiag + 2)) + W)
  set BS := h3NearBS M cpNear X L yI e L2 W ρ1 ρ3 +
    (D * W + mulTimeBound M (4 * W) * maxPushCount M.tm) +
    ((numW1 + 1) * (B1 + 1) + Pdiag * (B1 + W) + (B1 + 1) * W)
  have hW100 : 100 ≤ W := by have := hH.hW_base; omega
  have hW_pos : 1 ≤ W := by omega
  have hD1 : 1 ≤ D := Nat.succ_pos _
  have hDW_BT : D * W ≤ BT := by
    have h1 : D * W ≤ D * (mulTimeBound M (4 * W) + W) := Nat.mul_le_mul_left D (Nat.le_add_left W _)
    dsimp only [BT]; omega
  have hDW_BS : D * W ≤ BS := by dsimp only [BS]; omega
  have hW_BT : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W hD1) hDW_BT
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W hD1) hDW_BS
  have hW2_BT : W ^ 2 ≤ BT := by
    have h1 : W ^ 2 ≤ (h + 1) * W ^ 2 := Nat.le_mul_of_pos_left (W ^ 2) (Nat.zero_lt_succ h)
    dsimp only [BT]; omega
  have hTm4_BT : mulTimeBound M (4 * W) ≤ BT := by
    have h1 : mulTimeBound M (4 * W) ≤ D * (mulTimeBound M (4 * W) + W) :=
      le_trans (Nat.le_add_right _ W) (Nat.le_mul_of_pos_left _ hD1)
    dsimp only [BT]; omega
  have hSm4_BS : mulTimeBound M (4 * W) * maxPushCount M.tm ≤ BS := by dsimp only [BS]; omega
  have hBN_BT : B1 * numW1 ≤ BT := by
    have h1 : B1 * numW1 ≤ (numW1 + 1) * (B1 + 1) := by
      have := Nat.mul_le_mul (Nat.le_succ numW1) (Nat.le_succ B1); rw [mul_comm] at this; exact this
    dsimp only [BT]; omega
  have hBN_BS : B1 * numW1 ≤ BS := by
    have h1 : B1 * numW1 ≤ (numW1 + 1) * (B1 + 1) := by
      have := Nat.mul_le_mul (Nat.le_succ numW1) (Nat.le_succ B1); rw [mul_comm] at this; exact this
    dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW_pos hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW_pos hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hcpL : (convParamsEnc cpNear).length ≤ W := by have := hH.hW_base; omega
  rcases cp_fields_enc_le cpNear W hcpL with ⟨hW1L, _, _, hB1L, _, hR2L, hPf2L⟩
  have hXL := hH.hX_W; have hLL := hH.hL_W; have hyIL := hH.hyI_W
  have heL := hH.he_W; have hL2L := hH.hL2_W; have h2XLL := hH.h2XLL_W; have hXhiL := hH.hXhi_W
  have hHL : (natEnc h).length ≤ W := by have := hH.hW_base; dsimp only [h]; omega
  have h2XL : (natEnc (X + X)).length ≤ W := le_trans (natEnc_length_mono (by omega : X + X ≤ 2 * X + 2 * L)) h2XLL
  have h2LL : (natEnc (L + L)).length ≤ W := le_trans (natEnc_length_mono (by omega : L + L ≤ 2 * X + 2 * L)) h2XLL
  have hDivL : (natEnc ((X + X) / L)).length ≤ W := le_trans (natEnc_length_div_le (X + X) L) h2XL
  have hSubL : (natEnc ((X + X) / L - 1)).length ≤ W := le_trans (natEnc_length_sub_le _ 1) hDivL
  have h0L : (natEnc 0).length ≤ W := by simp [natEnc_zero]
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have hjLimL : (natEnc jLimit).length ≤ W := by
    dsimp only [jLimit]; split_ifs
    · rw [show 2 * X = X + X by omega]; exact hSubL
    · exact h0L
  have hXLL2 : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hEL2L : (nat2Enc (e, L2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hCpXLL : (pairBitEnc convParamsEnc nat2Enc (cpNear, (X, L))).length ≤ 9 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hArgL : (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) nat2Enc ((cpNear, (X, L)), (e, L2))).length ≤ 25 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hTinL : (flatSyndromeTapeEnc T_in).length ≤ 4 * (B1 * numW1) + 1 := flatSyndromeTapeEnc_len_le hTin
  have hInL : (nearStageInEnc q).length ≤ 8 * (B1 * numW1) + 30 * W := by
    dsimp only [nearStageInEnc, q]; rw [pairBitEnc_length]; dsimp only; omega
  -- Pure sub-calls: `h3NearOffDiag`, `h3DiagPoints`, `xorPointsIntoTape`:
  have hnear_b := hCnear cpNear X L yI e L2 W ρ1 ρ3 T_in hH hTin; dsimp only at hnear_b
  have hnear_o := h3NearOffDiag_out_bounds cpNear X L yI e L2 W ρ1 ρ3 T_in hH hTin; dsimp only at hnear_o
  have hdiag_b := hCdiag X L yI h L2 W hW_pos hXL hLL hyIL hHL hL2L hH.hyhL_W h2XLL; dsimp only at hdiag_b
  set nearRes := h3NearOffDiagFn (T_in, ((cpNear, (X, (L, yI))), (e, L2)))
  set diagPts := h3DiagPoints X L yI h L2
  have hdiag_len : diagPts.length ≤ 32 * D := h3DiagPoints_length_le X L yI h L2
  have hdiag_mem : ∀ x ∈ diagPts, (natEnc x).length ≤ W := fun x hx => by
    -- Every element of `h3DiagPoints` lies in `[X, X + L)`, hence `< X + L`!
    have hlt : x < X + L := by
      dsimp only [diagPts, h3DiagPoints] at hx
      rcases List.mem_flatten.mp hx with ⟨blk, hblk, hx1⟩
      rcases List.mem_map.mp hblk with ⟨σ, _, rfl⟩
      dsimp only [h3DiagBlock] at hx1
      rcases List.mem_flatten.mp hx1 with ⟨row, hrow, hx2⟩
      rcases List.mem_map.mp hrow with ⟨u, _, rfl⟩
      rcases List.mem_flatten.mp hx2 with ⟨cell, hcell, hx3⟩
      rcases List.mem_map.mp hcell with ⟨v, _, rfl⟩
      split_ifs at hx3 with hc1 hc2 hc3
      · simp at hx3; subst hx3; exact of_decide_eq_true hc3
      · simp at hx3
      · simp at hx3
      · simp at hx3
    exact le_trans (natEnc_length_mono (le_of_lt hlt)) hXhiL
  have hW1L_near : W1 ∣ L := dvd_trans (dvd_mul_left W1 (cpQ cpNear)) hH.hW3_L
  have hpx_b := hCpx X L W1 B1 R2 P_f2 W nearRes.1 diagPts hW_pos hH.hW1 hW1L_near hnear_o.1
    hXL hLL hXhiL hW1L hB1L hR2L hPf2L hdiag_mem
  dsimp only at hpx_b
  have hpx_cor := tmXorPointsIntoTape_correct X L W1 B1 R2 P_f2 hH.hW1 hW1L_near nearRes.1 hnear_o.1 diagPts
  dsimp only at hpx_cor
  have hNear_t : (tmH3NearOffDiag M).timeOf (T_in, ((cpNear, (X, (L, yI))), (e, L2))) ≤ C0 * BT :=
    le_trans hnear_b.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT]; omega))
  have hNear_s : (tmH3NearOffDiag M).spaceOf (T_in, ((cpNear, (X, (L, yI))), (e, L2))) ≤ C0 * BS :=
    le_trans hnear_b.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS]; omega))
  have hDiag_t : (tmH3DiagPoints M).timeOf ((X, (L, (yI, L2))), h) ≤ C0 * BT :=
    le_trans hdiag_b.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, D, h]; omega))
  have hDiag_s : (tmH3DiagPoints M).spaceOf ((X, (L, (yI, L2))), h) ≤ C0 * BS :=
    le_trans hdiag_b.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, D]; omega))
  have hPx_t : tmXorPointsIntoTape.timeOf (nearRes.1, (((X, (L, W1)), (B1, (R2, P_f2))), diagPts)) ≤ C0 * BT := by
    have hP_le : diagPts.length + 1 ≤ Pdiag := by dsimp only [Pdiag]; omega
    have hlog_le : Nat.log 2 (diagPts.length + 1) + 2 ≤ Nat.log 2 Pdiag + 2 :=
      Nat.add_le_add_right (Nat.log_mono_right hP_le) 2
    have h1 := Nat.mul_le_mul hP_le (Nat.add_le_add_left (Nat.mul_le_mul_left W hlog_le) ((B1 + 1) * W ^ 3))
    exact le_trans hpx_b.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, numW1, W1, B1, Pdiag] at h1 ⊢; omega))
  have hPx_s : tmXorPointsIntoTape.spaceOf (nearRes.1, (((X, (L, W1)), (B1, (R2, P_f2))), diagPts)) ≤ C0 * BS := by
    have hP_le : diagPts.length + 1 ≤ Pdiag := by dsimp only [Pdiag]; omega
    have h1 := Nat.mul_le_mul_right (B1 + W) hP_le
    exact le_trans hpx_b.2 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, numW1, W1, B1, Pdiag] at h1 ⊢; omega))
  have hFl_BT : (h3NearNumBad cpNear X L yI e L2 + 2 * 2 ^ e + 1) * (cpB2 cpNear + 1) * W ≤ 2 * BT := by
    have h1 : (h3NearNumBad cpNear X L yI e L2 + h + 1) * (B2 + 1) * W ≤ h3NearBT M cpNear X L yI e L2 W ρ1 ρ3 := by
      have ha : (h3NearNumBad cpNear X L yI e L2 + h + 1) * (B2 + 1) * W ≤
          (h3NearNumBad cpNear X L yI e L2 + h + 1) * (B2 + 1) * W *
            (W + (Nat.log 2 (2 * B2 * h3NearNumBad cpNear X L yI e L2 + 1) + 2)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [h3NearBT, h, B2] at ha ⊢; omega
    have h2 : (h3NearNumBad cpNear X L yI e L2 + 2 * h + 1) * (B2 + 1) * W ≤
        2 * ((h3NearNumBad cpNear X L yI e L2 + h + 1) * (B2 + 1) * W) := by
      have := Nat.mul_le_mul_right ((B2 + 1) * W) (by omega : h3NearNumBad cpNear X L yI e L2 + 2 * h + 1 ≤ 2 * (h3NearNumBad cpNear X L yI e L2 + h + 1))
      linarith only [this]
    dsimp only [BT, h, B2] at h1 h2 ⊢; omega
  have hFl_BS : (h3NearNumBad cpNear X L yI e L2 + 2 * 2 ^ e + 1) * (cpB2 cpNear + 1) * W ≤ 2 * BS := by
    have h1 : (h3NearNumBad cpNear X L yI e L2 + h + 1) * (B2 + 1) * W ≤ h3NearBS M cpNear X L yI e L2 W ρ1 ρ3 := by
      dsimp only [h3NearBS, h, B2]; omega
    have h2 : (h3NearNumBad cpNear X L yI e L2 + 2 * h + 1) * (B2 + 1) * W ≤
        2 * ((h3NearNumBad cpNear X L yI e L2 + h + 1) * (B2 + 1) * W) := by
      have := Nat.mul_le_mul_right ((B2 + 1) * W) (by omega : h3NearNumBad cpNear X L yI e L2 + 2 * h + 1 ≤ 2 * (h3NearNumBad cpNear X L yI e L2 + h + 1))
      linarith only [this]
    dsimp only [BS, h, B2] at h1 h2 ⊢; omega
  have hFnearL_T : (listBitEnc natEnc nearRes.2).length ≤ 32 * BT := by linarith only [hnear_b.2.2.2, hFl_BT]
  have hFnearL_S : (listBitEnc natEnc nearRes.2).length ≤ 32 * BS := by linarith only [hnear_b.2.2.2, hFl_BS]
  have hTmidL : (flatSyndromeTapeEnc nearRes.1).length ≤ 4 * (B1 * numW1) + 1 := flatSyndromeTapeEnc_len_le hnear_o.1
  have hToutL : (flatSyndromeTapeEnc (xorPointsIntoTapeFn (nearRes.1, (((X, (L, W1)), (B1, (R2, P_f2))), diagPts)))).length ≤ 4 * (B1 * numW1) + 1 :=
    flatSyndromeTapeEnc_len_le hpx_cor.1
  have hNearResL_T : (multiConvOutEnc nearRes).length ≤ 50 * BT := by
    unfold multiConvOutEnc; rw [pairBitEnc_length]; linarith only [hTmidL, hFnearL_T, hBN_BT, h1_BT]
  have hNearResL_S : (multiConvOutEnc nearRes).length ≤ 50 * BS := by
    unfold multiConvOutEnc; rw [pairBitEnc_length]; linarith only [hTmidL, hFnearL_S, hBN_BS, h1_BS]
  -- Wire sub-machines of `tmStageH3Near M`:
  have ⟨hTin_t, hTin_s⟩ := tm_fst_ts flatSyndromeTapeEnc _ q hTinL hArgL
  have ⟨hArg_t, hArg_s⟩ := tm_snd_ts flatSyndromeTapeEnc _ q hTinL hArgL
  have ⟨hCpXLf_t, hCpXLf_s⟩ := tm_fst_ts _ nat2Enc q.2 hCpXLL hEL2L
  have ⟨hEL2f_t, hEL2f_s⟩ := tm_snd_ts _ nat2Enc q.2 hCpXLL hEL2L
  have ⟨hCpXL_t, hCpXL_s⟩ := tm_comp_ts sh3n_mArg (TM2Spec.fst _ _) q hArg_t hArg_s hCpXLf_t hCpXLf_s hInL hArgL hCpXLL
  have ⟨hEL2_t, hEL2_s⟩ := tm_comp_ts sh3n_mArg (TM2Spec.snd _ _) q hArg_t hArg_s hEL2f_t hEL2f_s hInL hArgL hEL2L
  have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc nat2Enc (cpNear, (X, L)) hcpL hXLL2
  have ⟨hXLf_t, hXLf_s⟩ := tm_snd_ts convParamsEnc nat2Enc (cpNear, (X, L)) hcpL hXLL2
  have ⟨hCp_t, hCp_s⟩ := tm_comp_ts sh3n_mCpXL (TM2Spec.fst _ _) q hCpXL_t hCpXL_s hCpf_t hCpf_s hInL hCpXLL hcpL
  have ⟨hXLm_t, hXLm_s⟩ := tm_comp_ts sh3n_mCpXL (TM2Spec.snd _ _) q hCpXL_t hCpXL_s hXLf_t hXLf_s hInL hCpXLL hXLL2
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hX_t, hX_s⟩ := tm_comp_ts sh3n_mXL (TM2Spec.fst _ _) q hXLm_t hXLm_s hXf_t hXf_s hInL hXLL2 hXL
  have ⟨hL_t, hL_s⟩ := tm_comp_ts sh3n_mXL (TM2Spec.snd _ _) q hXLm_t hXLm_s hLf_t hLf_s hInL hXLL2 hLL
  have ⟨hEf_t, hEf_s⟩ := tm_fst_ts natEnc natEnc (e, L2) heL hL2L
  have ⟨hL2f_t, hL2f_s⟩ := tm_snd_ts natEnc natEnc (e, L2) heL hL2L
  have ⟨hE_t, hE_s⟩ := tm_comp_ts sh3n_mEL2 (TM2Spec.fst _ _) q hEL2_t hEL2_s hEf_t hEf_s hInL hEL2L heL
  have ⟨hL2_t, hL2_s⟩ := tm_comp_ts sh3n_mEL2 (TM2Spec.snd _ _) q hEL2_t hEL2_s hL2f_t hL2f_s hInL hEL2L hL2L
  -- `jLimit` and `yI`:
  have ⟨h2Xp_t, h2Xp_s, h2Xp_o⟩ := tm_pair_ts sh3n_mX sh3n_mX q hX_t hX_s hX_t hX_s hInL hXL hXL
  have haX_t : tmNatAdd.timeOf (X, X) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (X, X); dsimp only at h; omega
  have haX_s : tmNatAdd.spaceOf (X, X) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (X, X); dsimp only at h; omega
  have ⟨h2X_t, h2X_s⟩ := tm_comp_ts _ tmNatAdd q h2Xp_t h2Xp_s haX_t haX_s hInL h2Xp_o h2XL
  have ⟨h2Lp_t, h2Lp_s, h2Lp_o⟩ := tm_pair_ts sh3n_mL sh3n_mL q hL_t hL_s hL_t hL_s hInL hLL hLL
  have haL_t : tmNatAdd.timeOf (L, L) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (L, L); dsimp only at h; omega
  have haL_s : tmNatAdd.spaceOf (L, L) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (L, L); dsimp only at h; omega
  have ⟨h2L_t, h2L_s⟩ := tm_comp_ts _ tmNatAdd q h2Lp_t h2Lp_s haL_t haL_s hInL h2Lp_o h2LL
  have ⟨hCp_le_t, hCp_le_s, hCp_le_o⟩ := tm_pair_ts sh3n_m2L sh3n_m2X q h2L_t h2L_s h2X_t h2X_s hInL h2LL h2XL
  have hle_t : tmNatLe.timeOf (L + L, X + X) ≤ 80 * W := by have h := tmNatLe_timeOf_le (L + L, X + X); dsimp only at h; omega
  have hle_s : tmNatLe.spaceOf (L + L, X + X) ≤ 80 * W := by have h := tmNatLe_spaceOf_le (L + L, X + X); dsimp only at h; omega
  have ⟨hCond_t0, hCond_s0⟩ := tm_comp_ts _ tmNatLe q hCp_le_t hCp_le_s hle_t hle_s hInL hCp_le_o (by simp [boolBitEnc] : (boolBitEnc _).length ≤ 1)
  have hCond_t : sh3n_mCond.timeOf q ≤ 2 * 10 ^ 6 * (C0 * BT) := by dsimp only [sh3n_mCond]; linarith only [hCond_t0, hBN_BT, hW_BT, hBT_C, h1_BT]
  have hCond_s : sh3n_mCond.spaceOf q ≤ 2 * 10 ^ 6 * (C0 * BS) := by dsimp only [sh3n_mCond]; linarith only [hCond_s0, hBN_BS, hW_BS, hBS_C, h1_BS]
  have ⟨h1_t, h1_s⟩ := tm_const_ts nearStageInEnc natEnc 1 q hInL h1L
  have ⟨h0_t, h0_s⟩ := tm_const_ts nearStageInEnc natEnc 0 q hInL h0L
  have hdiv := hCdiv (X + X, L) trivial; dsimp only at hdiv
  have hdiv_t : tmNatDiv.timeOf (X + X, L) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc (X + X)).length + (natEnc L).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [h1, h2, hW2_BT] : ((natEnc (X + X)).length + (natEnc L).length + 1) ^ 2 ≤ 9 * BT)
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv.1 (h4 ▸ h3)
  have hdiv_s : tmNatDiv.spaceOf (X + X, L) ≤ 3 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [h2XL, hLL, hW_BS, hW_pos] : (natEnc (X + X)).length + (natEnc L).length + 1 ≤ 3 * BS)
    have h2 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv.2.1 (h2 ▸ h1)
  have ⟨hDp_t, hDp_s, hDp_o⟩ := tm_pair_ts sh3n_m2X sh3n_mL q h2X_t h2X_s hL_t hL_s hInL h2XL hLL
  have ⟨hDv_t0, hDv_s0⟩ := tm_comp_ts _ tmNatDiv q hDp_t hDp_s hdiv_t hdiv_s hInL hDp_o hDivL
  have hDv_t : (TM2Spec.comp (TM2Spec.pair sh3n_m2X sh3n_mL) tmNatDiv).timeOf q ≤ 10 ^ 6 * (C0 * BT) := by linarith only [hDv_t0, hBN_BT, hW_BT, hBT_C, h1_BT]
  have hDv_s : (TM2Spec.comp (TM2Spec.pair sh3n_m2X sh3n_mL) tmNatDiv).spaceOf q ≤ 10 ^ 6 * (C0 * BS) := by linarith only [hDv_s0, hBN_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hSp_t, hSp_s, hSp_o⟩ := tm_pair_ts _ sh3n_m1 q hDv_t hDv_s h1_t h1_s hInL hDivL h1L
  have hsub_t : tmNatSub.timeOf ((X + X) / L, 1) ≤ 80 * W := by have h := tmNatSub_timeOf_le ((X + X) / L, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hsub_s : tmNatSub.spaceOf ((X + X) / L, 1) ≤ 80 * W := by have h := tmNatSub_spaceOf_le ((X + X) / L, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have ⟨hSub_t0, hSub_s0⟩ := tm_comp_ts _ tmNatSub q hSp_t hSp_s hsub_t hsub_s hInL hSp_o hSubL
  have hSub_t : sh3n_mSub.timeOf q ≤ 5 * 10 ^ 6 * (C0 * BT) := by dsimp only [sh3n_mSub]; linarith only [hSub_t0, hBN_BT, hW_BT, hBT_C, h1_BT]
  have hSub_s : sh3n_mSub.spaceOf q ≤ 5 * 10 ^ 6 * (C0 * BS) := by dsimp only [sh3n_mSub]; linarith only [hSub_s0, hBN_BS, hW_BS, hBS_C, h1_BS]
  have hJL_ts := tm_cond_ts3 sh3n_mCond sh3n_mSub sh3n_m0 q hCond_t hCond_s hSub_t hSub_s h0_t h0_s hInL hSubL h0L
  have hJL_t : sh3n_mJLim.timeOf q ≤ 2 * 10 ^ 7 * (C0 * BT) := by dsimp only [sh3n_mJLim]; linarith only [hJL_ts.1, hBN_BT, hW_BT, hBT_C, h1_BT]
  have hJL_s : sh3n_mJLim.spaceOf q ≤ 2 * 10 ^ 7 * (C0 * BS) := by dsimp only [sh3n_mJLim]; linarith only [hJL_ts.2.1, hBN_BS, hW_BS, hBS_C, h1_BS]
  have hJLim_eq : (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) = jLimit := by
    dsimp only [jLimit]; rw [show L + L = 2 * L by omega, show X + X = 2 * X by omega]; by_cases h : 2 * L ≤ 2 * X <;> simp [h]
  have hjLimL' : (natEnc (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0)).length ≤ W := by rw [hJLim_eq]; exact hjLimL
  have ⟨hYIp_t, hYIp_s, hYIp_o⟩ := tm_pair_ts sh3n_mJLim sh3n_mL q hJL_t hJL_s hL_t hL_s hInL hjLimL' hLL
  have hmul := tmNatMul_bounds_simple M jLimit L W hW_pos hjLimL hLL
  have hmul_t : (tmNatMul M).timeOf (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0, L) ≤ 200 * (mulTimeBound M (4 * W) + W) := by
    rw [hJLim_eq]; have := mulTimeBound_mono M (by omega : 2 * W ≤ 4 * W); linarith only [hmul.1, this]
  have hmul_s : (tmNatMul M).spaceOf (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0, L) ≤ 200 * (mulTimeBound M (4 * W) * maxPushCount M.tm + W) := by
    rw [hJLim_eq]; have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (by omega : 2 * W ≤ 4 * W)); linarith only [hmul.2, this]
  have hyIL' : (natEnc ((if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L)).length ≤ W := by rw [hJLim_eq]; exact hyIL
  have ⟨hYI_t0, hYI_s0⟩ := tm_comp_ts _ (tmNatMul M) q hYIp_t hYIp_s hmul_t hmul_s hInL hYIp_o hyIL'
  have hYI_t : (sh3n_mYI M).timeOf q ≤ 10 ^ 8 * (C0 * BT) := by dsimp only [sh3n_mYI]; linarith only [hYI_t0, hTm4_BT, hBN_BT, hW_BT, hBT_C, h1_BT]
  have hYI_s : (sh3n_mYI M).spaceOf q ≤ 10 ^ 8 * (C0 * BS) := by dsimp only [sh3n_mYI]; linarith only [hYI_s0, hSm4_BS, hBN_BS, hW_BS, hBS_C, h1_BS]
  -- `sh3n_mNearRes`, `sh3n_mTmid`, `sh3n_mFnear`:
  have ⟨hLYI_t, hLYI_s, hLYI_o⟩ := tm_pair_ts sh3n_mL (sh3n_mYI M) q hL_t hL_s hYI_t hYI_s hInL hLL hyIL'
  have ⟨hXLYI_t, hXLYI_s, hXLYI_o⟩ := tm_pair_ts sh3n_mX _ q hX_t hX_s hLYI_t hLYI_s hInL hXL hLYI_o
  have ⟨hN1_t, hN1_s, hN1_o⟩ := tm_pair_ts sh3n_mCp _ q hCp_t hCp_s hXLYI_t hXLYI_s hInL hcpL hXLYI_o
  have ⟨hN2_t, hN2_s, hN2_o⟩ := tm_pair_ts _ sh3n_mEL2 q hN1_t hN1_s hEL2_t hEL2_s hInL hN1_o hEL2L
  have ⟨hNIn_t, hNIn_s, hNIn_o⟩ := tm_pair_ts sh3n_mTin _ q hTin_t hTin_s hN2_t hN2_s hInL hTinL hN2_o
  have hNear_t' : (tmH3NearOffDiag M).timeOf (T_in, ((cpNear, (X, (L, (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L))), (e, L2))) ≤ C0 * BT := by
    rw [hJLim_eq]; exact hNear_t
  have hNear_s' : (tmH3NearOffDiag M).spaceOf (T_in, ((cpNear, (X, (L, (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L))), (e, L2))) ≤ C0 * BS := by
    rw [hJLim_eq]; exact hNear_s
  have hNResL_T' : (multiConvOutEnc (h3NearOffDiagFn (T_in, ((cpNear, (X, (L, (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L))), (e, L2))))).length ≤ 50 * BT := by
    rw [hJLim_eq]; exact hNearResL_T
  have hNResL_S' : (multiConvOutEnc (h3NearOffDiagFn (T_in, ((cpNear, (X, (L, (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L))), (e, L2))))).length ≤ 50 * BS := by
    rw [hJLim_eq]; exact hNearResL_S
  have ⟨hNR_t0, _⟩ := tm_comp_ts (sh3n_mNearIn M) (tmH3NearOffDiag M) q hNIn_t hNIn_s hNear_t' hNear_s' hInL hNIn_o hNResL_T'
  have ⟨_, hNR_s0⟩ := tm_comp_ts (sh3n_mNearIn M) (tmH3NearOffDiag M) q hNIn_t hNIn_s hNear_t' hNear_s' hInL hNIn_o hNResL_S'
  have hNR_t : (sh3n_mNearRes M).timeOf q ≤ 10 ^ 10 * (C0 * BT) := by dsimp only [sh3n_mNearRes]; linarith only [hNR_t0, hBN_BT, hW_BT, hBT_C, h1_BT]
  have hNR_s : (sh3n_mNearRes M).spaceOf q ≤ 10 ^ 10 * (C0 * BS) := by dsimp only [sh3n_mNearRes]; linarith only [hNR_s0, hBN_BS, hW_BS, hBS_C, h1_BS]
  have hTmidL' : (flatSyndromeTapeEnc (h3NearOffDiagFn (T_in, ((cpNear, (X, (L, (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L))), (e, L2)))).1).length ≤ 4 * (B1 * numW1) + 1 := by
    rw [hJLim_eq]; exact hTmidL
  have hFnearL_T' : (listBitEnc natEnc (h3NearOffDiagFn (T_in, ((cpNear, (X, (L, (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L))), (e, L2)))).2).length ≤ 32 * BT := by
    rw [hJLim_eq]; exact hFnearL_T
  have hFnearL_S' : (listBitEnc natEnc (h3NearOffDiagFn (T_in, ((cpNear, (X, (L, (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L))), (e, L2)))).2).length ≤ 32 * BS := by
    rw [hJLim_eq]; exact hFnearL_S
  have ⟨hTmf_t, _⟩ := tm_fst_ts flatSyndromeTapeEnc (listBitEnc natEnc) _ hTmidL' hFnearL_T'
  have ⟨_, hTmf_s⟩ := tm_fst_ts flatSyndromeTapeEnc (listBitEnc natEnc) _ hTmidL' hFnearL_S'
  have ⟨hFnf_t, _⟩ := tm_snd_ts flatSyndromeTapeEnc (listBitEnc natEnc) _ hTmidL' hFnearL_T'
  have ⟨_, hFnf_s⟩ := tm_snd_ts flatSyndromeTapeEnc (listBitEnc natEnc) _ hTmidL' hFnearL_S'
  have ⟨hTmid_t0, _⟩ := tm_comp_ts (sh3n_mNearRes M) (TM2Spec.fst _ _) q hNR_t hNR_s hTmf_t hTmf_s hInL hNResL_T' hTmidL'
  have ⟨_, hTmid_s0⟩ := tm_comp_ts (sh3n_mNearRes M) (TM2Spec.fst _ _) q hNR_t hNR_s hTmf_t hTmf_s hInL hNResL_S' hTmidL'
  have hTmid_t : (sh3n_mTmid M).timeOf q ≤ 5 * 10 ^ 10 * (C0 * BT) := by dsimp only [sh3n_mTmid]; linarith only [hTmid_t0, hBN_BT, hW_BT, hBT_C, h1_BT]
  have hTmid_s : (sh3n_mTmid M).spaceOf q ≤ 5 * 10 ^ 10 * (C0 * BS) := by dsimp only [sh3n_mTmid]; linarith only [hTmid_s0, hBN_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hFn_t0, _⟩ := tm_comp_ts (sh3n_mNearRes M) (TM2Spec.snd _ _) q hNR_t hNR_s hFnf_t hFnf_s hInL hNResL_T' hFnearL_T'
  have ⟨_, hFn_s0⟩ := tm_comp_ts (sh3n_mNearRes M) (TM2Spec.snd _ _) q hNR_t hNR_s hFnf_t hFnf_s hInL hNResL_S' hFnearL_S'
  have hFn_t : (sh3n_mFnear M).timeOf q ≤ 5 * 10 ^ 10 * (C0 * BT) := by dsimp only [sh3n_mFnear]; linarith only [hFn_t0, hBN_BT, hW_BT, hBT_C, h1_BT]
  have hFn_s : (sh3n_mFnear M).spaceOf q ≤ 5 * 10 ^ 10 * (C0 * BS) := by dsimp only [sh3n_mFnear]; linarith only [hFn_s0, hBN_BS, hW_BS, hBS_C, h1_BS]
  -- `sh3n_mH`, `sh3n_mDiagPts`, `sh3n_mPXPar`, `sh3n_mTout`:
  have ⟨hHp_t, hHp_s, hHp_o⟩ := tm_pair_ts sh3n_mE sh3n_m1 q hE_t hE_s h1_t h1_s hInL heL h1L
  have he_le_W : e ≤ W := by
    have h1 : (natEnc (2 ^ e)).length = e + 1 := by rw [natEnc_length, Nat.size_pow]
    dsimp only [h] at hHL; omega
  have hshl_t : tmNatShiftL.timeOf (e, 1) ≤ 80 * W := by
    have h := tmNatShiftL_timeOf_le (e, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hshl_s : tmNatShiftL.spaceOf (e, 1) ≤ 80 * W := by
    have h := tmNatShiftL_spaceOf_le (e, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hHL' : (natEnc (1 * 2 ^ e)).length ≤ W := by rw [one_mul]; exact hHL
  have ⟨hH_t, hH_s⟩ := tm_comp_ts _ tmNatShiftL q hHp_t hHp_s hshl_t hshl_s hInL hHp_o hHL'
  have ⟨hYIL2_t, hYIL2_s, hYIL2_o⟩ := tm_pair_ts (sh3n_mYI M) sh3n_mL2 q hYI_t hYI_s hL2_t hL2_s hInL hyIL' hL2L
  have ⟨hLYIL2_t, hLYIL2_s, hLYIL2_o⟩ := tm_pair_ts sh3n_mL _ q hL_t hL_s hYIL2_t hYIL2_s hInL hLL hYIL2_o
  have ⟨hDctx_t, hDctx_s, hDctx_o⟩ := tm_pair_ts sh3n_mX _ q hX_t hX_s hLYIL2_t hLYIL2_s hInL hXL hLYIL2_o
  have ⟨hDin_t, hDin_s, hDin_o⟩ := tm_pair_ts _ sh3n_mH q hDctx_t hDctx_s hH_t hH_s hInL hDctx_o hHL'
  have hDiag_t' : (tmH3DiagPoints M).timeOf ((X, (L, ((if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L, L2))), 1 * 2 ^ e) ≤ C0 * BT := by
    rw [hJLim_eq, one_mul]; exact hDiag_t
  have hDiag_s' : (tmH3DiagPoints M).spaceOf ((X, (L, ((if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L, L2))), 1 * 2 ^ e) ≤ C0 * BS := by
    rw [hJLim_eq, one_mul]; exact hDiag_s
  have hDiagL' : (listBitEnc natEnc (h3DiagPoints X L ((if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L) (1 * 2 ^ e) L2)).length ≤ 128 * (D * W) := by
    rw [hJLim_eq, one_mul]; exact hdiag_b.2.2
  have ⟨hDg_t0, hDg_s0⟩ := tm_comp_ts _ (tmH3DiagPoints M) q hDin_t hDin_s hDiag_t' hDiag_s' hInL hDin_o hDiagL'
  have hDg_t : (sh3n_mDiagPts M).timeOf q ≤ 5 * 10 ^ 9 * (C0 * BT) := by dsimp only [sh3n_mDiagPts]; linarith only [hDg_t0, hBN_BT, hDW_BT, hW_BT, hBT_C, h1_BT]
  have hDg_s : (sh3n_mDiagPts M).spaceOf q ≤ 5 * 10 ^ 9 * (C0 * BS) := by dsimp only [sh3n_mDiagPts]; linarith only [hDg_s0, hBN_BS, hDW_BS, hW_BS, hBS_C, h1_BS]
  -- Field extractors `W1, B1, R2, P_f2` on `cpNear`:
  have hFext : ∀ (f : ConvParams → ℕ) (Mf : TM2Spec convParamsEnc natEnc f) (Cf : ℕ),
      Cf ≤ C0 → (∀ x, True → Mf.timeOf x ≤ Cf * ((convParamsEnc x).length + 1) ∧ Mf.spaceOf x ≤ Cf * ((convParamsEnc x).length + 1) ∧ True) →
      (natEnc (f cpNear)).length ≤ W →
      (TM2Spec.comp sh3n_mCp Mf).timeOf q ≤ 10 ^ 4 * (C0 * BT) ∧ (TM2Spec.comp sh3n_mCp Mf).spaceOf q ≤ 10 ^ 4 * (C0 * BS) := fun f Mf Cf hCf hMf hfL => by
    have h := hMf cpNear trivial
    have h1 : Cf * ((convParamsEnc cpNear).length + 1) ≤ 2 * (C0 * BT) := by
      have ha := Nat.mul_le_mul hCf (by linarith only [hcpL, hW_BT, h1_BT] : (convParamsEnc cpNear).length + 1 ≤ 2 * BT)
      have hb : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
      omega
    have h2 : Cf * ((convParamsEnc cpNear).length + 1) ≤ 2 * (C0 * BS) := by
      have ha := Nat.mul_le_mul hCf (by linarith only [hcpL, hW_BS, h1_BS] : (convParamsEnc cpNear).length + 1 ≤ 2 * BS)
      have hb : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
      omega
    have ⟨ht, hs⟩ := tm_comp_ts sh3n_mCp Mf q hCp_t hCp_s (le_trans h.1 h1) (le_trans h.2.1 h2) hInL hcpL hfL
    exact ⟨by linarith only [ht, hBN_BT, hW_BT, hBT_C, h1_BT], by linarith only [hs, hBN_BS, hW_BS, hBS_C, h1_BS]⟩
  have ⟨hW1_t, hW1_s⟩ := hFext cpW1 tmCpW1 Cw1 (by dsimp only [C0]; omega) (fun x _ => ⟨(hCw1 x trivial).1, (hCw1 x trivial).2.1, trivial⟩) hW1L
  have ⟨hB1_t, hB1_s⟩ := hFext cpB1 tmCpB1 Cb1 (by dsimp only [C0]; omega) (fun x _ => ⟨(hCb1 x trivial).1, (hCb1 x trivial).2.1, trivial⟩) hB1L
  have ⟨hR2_t, hR2_s⟩ := hFext cpR2 tmCpR2 Cr2 (by dsimp only [C0]; omega) (fun x _ => ⟨(hCr2 x trivial).1, (hCr2 x trivial).2.1, trivial⟩) hR2L
  have ⟨hP2_t, hP2_s⟩ := hFext cpPf2 tmCpPf2 Cp2 (by dsimp only [C0]; omega) (fun x _ => ⟨(hCp2 x trivial).1, (hCp2 x trivial).2.1, trivial⟩) hPf2L
  have ⟨hLW1_t, hLW1_s, hLW1_o⟩ := tm_pair_ts sh3n_mL sh3n_mW1 q hL_t hL_s hW1_t hW1_s hInL hLL hW1L
  have ⟨hXLW_t, hXLW_s, hXLW_o⟩ := tm_pair_ts sh3n_mX _ q hX_t hX_s hLW1_t hLW1_s hInL hXL hLW1_o
  have ⟨hRP_t, hRP_s, hRP_o⟩ := tm_pair_ts sh3n_mR2 sh3n_mPf2 q hR2_t hR2_s hP2_t hP2_s hInL hR2L hPf2L
  have ⟨hBRP_t, hBRP_s, hBRP_o⟩ := tm_pair_ts sh3n_mB1 _ q hB1_t hB1_s hRP_t hRP_s hInL hB1L hRP_o
  have ⟨hPXp_t, hPXp_s, hPXp_o⟩ := tm_pair_ts _ _ q hXLW_t hXLW_s hBRP_t hBRP_s hInL hXLW_o hBRP_o
  have ⟨hPX2_t, hPX2_s, hPX2_o⟩ := tm_pair_ts sh3n_mPXPar (sh3n_mDiagPts M) q hPXp_t hPXp_s hDg_t hDg_s hInL hPXp_o hDiagL'
  have ⟨hPXin_t, hPXin_s, hPXin_o⟩ := tm_pair_ts (sh3n_mTmid M) _ q hTmid_t hTmid_s hPX2_t hPX2_s hInL hTmidL' hPX2_o
  have hPx_t' : tmXorPointsIntoTape.timeOf ((h3NearOffDiagFn (T_in, ((cpNear, (X, (L, (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L))), (e, L2)))).1,
      (((X, (L, W1)), (B1, (R2, P_f2))), h3DiagPoints X L ((if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L) (1 * 2 ^ e) L2)) ≤ C0 * BT := by
    rw [hJLim_eq, one_mul]; exact hPx_t
  have hPx_s' : tmXorPointsIntoTape.spaceOf ((h3NearOffDiagFn (T_in, ((cpNear, (X, (L, (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L))), (e, L2)))).1,
      (((X, (L, W1)), (B1, (R2, P_f2))), h3DiagPoints X L ((if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L) (1 * 2 ^ e) L2)) ≤ C0 * BS := by
    rw [hJLim_eq, one_mul]; exact hPx_s
  have hToutL' : (flatSyndromeTapeEnc (xorPointsIntoTapeFn ((h3NearOffDiagFn (T_in, ((cpNear, (X, (L, (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L))), (e, L2)))).1,
      (((X, (L, W1)), (B1, (R2, P_f2))), h3DiagPoints X L ((if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) * L) (1 * 2 ^ e) L2)))).length ≤ 4 * (B1 * numW1) + 1 := by
    rw [hJLim_eq, one_mul]; exact hToutL
  have ⟨hTo_t0, hTo_s0⟩ := tm_comp_ts _ tmXorPointsIntoTape q hPXin_t hPXin_s hPx_t' hPx_s' hInL hPXin_o hToutL'
  have hTo_t : (sh3n_mTout M).timeOf q ≤ 10 ^ 12 * (C0 * BT) := by dsimp only [sh3n_mTout]; linarith only [hTo_t0, hBN_BT, hDW_BT, hW_BT, hBT_C, h1_BT]
  have hTo_s : (sh3n_mTout M).spaceOf q ≤ 10 ^ 12 * (C0 * BS) := by dsimp only [sh3n_mTout]; linarith only [hTo_s0, hBN_BS, hDW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hAll_t, _, _⟩ := tm_pair_ts (sh3n_mTout M) (sh3n_mFnear M) q hTo_t hTo_s hFn_t hFn_s hInL hToutL' hFnearL_T'
  have ⟨_, hAll_s, _⟩ := tm_pair_ts (sh3n_mTout M) (sh3n_mFnear M) q hTo_t hTo_s hFn_t hFn_s hInL hToutL' hFnearL_S'
  have hEqT : (tmStageH3Near M).timeOf q = (TM2Spec.pair (sh3n_mTout M) (sh3n_mFnear M)).timeOf q := by
    unfold tmStageH3Near; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmStageH3Near M).spaceOf q = (TM2Spec.pair (sh3n_mTout M) (sh3n_mFnear M)).spaceOf q := by
    unfold tmStageH3Near; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 13 * C0 * BT = 10 ^ 13 * (C0 * BT) := by ring
  have hmS : 10 ^ 13 * C0 * BS = 10 ^ 13 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hpx_cor.1, hnear_o.2.1, hnear_o.2.2, hnear_b.2.2.2⟩
  · rw [hEqT]; linarith only [hAll_t, hBN_BT, hDW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · rw [hEqS]; linarith only [hAll_s, hBN_BS, hDW_BS, hW_BS, hBS_C, h1_BS, hmS]

private lemma tmStageHP_bounds :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L W : ℕ) (T_in : FlatSyndromeTape) (pts : List ℕ),
      1 ≤ W → 1 ≤ cpW1 cp → cpW1 cp ∣ L →
      (convParamsEnc cp).length ≤ W → (natEnc (X + L)).length ≤ W →
      T_in.length = (L / cpW1 cp) * cpB1 cp →
      (∀ x ∈ pts, (natEnc x).length ≤ W) →
      let q : HPStageIn := (T_in, ((cp, (X, L)), pts))
      let N := L / cpW1 cp + 1; let P := pts.length + 1
      let BT := N * (cpB1 cp + 1) + P * ((cpB1 cp + 1) * W ^ 3 + W * (Nat.log 2 P + 2)) + W
      let BS := N * (cpB1 cp + 1) + P * (cpB1 cp + W) + (cpB1 cp + 1) * W
      tmStageHP.timeOf q ≤ C * BT ∧ tmStageHP.spaceOf q ≤ C * BS ∧
      (stageHPFn q).length = (L / cpW1 cp) * cpB1 cp := by
  obtain ⟨Cpx, hCpx⟩ := tmXorPointsIntoTape_bounds
  obtain ⟨Cw1, hCw1⟩ := isLinM_tmCpW1
  obtain ⟨Cb1, hCb1⟩ := isLinM_tmCpB1
  obtain ⟨Cr2, hCr2⟩ := isLinM_tmCpR2
  obtain ⟨Cp2, hCp2⟩ := isLinM_tmCpPf2
  set C0 := Cpx + Cw1 + Cb1 + Cr2 + Cp2 + 1
  refine ⟨10 ^ 7 * C0, fun cp X L W T_in pts hW hW1 hW1L hcpL hXLL hTin hpts => ?_⟩
  set W1 := cpW1 cp; set B1 := cpB1 cp; set R2 := cpR2 cp; set P_f2 := cpPf2 cp
  set N := L / W1 + 1; set P := pts.length + 1
  set q : HPStageIn := (T_in, ((cp, (X, L)), pts))
  set BT := N * (B1 + 1) + P * ((B1 + 1) * W ^ 3 + W * (Nat.log 2 P + 2)) + W
  set BS := N * (B1 + 1) + P * (B1 + W) + (B1 + 1) * W
  have hN1 : 1 ≤ N := Nat.succ_pos _; have hP1 : 1 ≤ P := Nat.succ_pos _
  have hNBW_BT : N * (B1 + 1) ≤ BT := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hNBW_BS : N * (B1 + 1) ≤ BS := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hPW_BT : P * W ≤ BT := by
    have h1 : W ≤ (B1 + 1) * W ^ 3 + W * (Nat.log 2 P + 2) :=
      le_trans (Nat.le_mul_of_pos_right W (by omega)) (Nat.le_add_left _ _)
    exact le_trans (Nat.mul_le_mul_left P h1) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hPW_BS : P * W ≤ BS := le_trans (Nat.mul_le_mul_left P (Nat.le_add_left W B1)) (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hW_BT : W ≤ BT := Nat.le_add_left W _
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (Nat.succ_pos B1)) (Nat.le_add_left _ _)
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT; have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  rcases cp_fields_enc_le cp W hcpL with ⟨hW1L_e, _, _, hB1L, _, hR2L, hPf2L⟩
  have hXL : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) hXLL
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) hXLL
  have hXLL2 : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hCpXLL : (pairBitEnc convParamsEnc nat2Enc (cp, (X, L))).length ≤ 9 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hPtsL : (listBitEnc natEnc pts).length ≤ 4 * (P * W) := by
    have h1 := listBitEnc_natEnc_length_le hW hpts
    have h2 : pts.length * W ≤ P * W := Nat.mul_le_mul_right W (by dsimp only [P]; omega)
    omega
  have hArgL : (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc) ((cp, (X, L)), pts)).length ≤ 4 * (P * W) + 20 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hTinL : (flatSyndromeTapeEnc T_in).length ≤ 4 * (N * (B1 + 1)) := by
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, hTin]
    have : (L / W1) * B1 ≤ N * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ B1)
    omega
  have hInL : (hpStageInEnc q).length ≤ 10 * (N * (B1 + 1)) + 6 * (P * W) + 25 * W := by
    dsimp only [hpStageInEnc, q]; rw [pairBitEnc_length]; dsimp only; omega
  have hpx := hCpx X L W1 B1 R2 P_f2 W T_in pts hW hW1 hW1L hTin hXL hLL hXLL hW1L_e hB1L hR2L hPf2L hpts
  dsimp only at hpx
  have hcor := tmXorPointsIntoTape_correct X L W1 B1 R2 P_f2 hW1 hW1L T_in hTin pts
  dsimp only at hcor
  have hOutL : (flatSyndromeTapeEnc (stageHPFn q)).length ≤ 4 * (N * (B1 + 1)) := by
    dsimp only [flatSyndromeTapeEnc, stageHPFn, q]; rw [listBitEnc_boolBitEnc_length, hcor.1]
    have : (L / W1) * B1 ≤ N * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ B1)
    omega
  have ⟨hTin_t, hTin_s⟩ := tm_fst_ts flatSyndromeTapeEnc _ q hTinL hArgL
  have ⟨hArg_t, hArg_s⟩ := tm_snd_ts flatSyndromeTapeEnc _ q hTinL hArgL
  have ⟨hCpXLf_t, hCpXLf_s⟩ := tm_fst_ts _ (listBitEnc natEnc) q.2 hCpXLL hPtsL
  have ⟨hPtsf_t, hPtsf_s⟩ := tm_snd_ts _ (listBitEnc natEnc) q.2 hCpXLL hPtsL
  have ⟨hCpXL_t, hCpXL_s⟩ := tm_comp_ts shp_mArg (TM2Spec.fst _ _) q hArg_t hArg_s hCpXLf_t hCpXLf_s hInL hArgL hCpXLL
  have ⟨hPts_t, hPts_s⟩ := tm_comp_ts shp_mArg (TM2Spec.snd _ _) q hArg_t hArg_s hPtsf_t hPtsf_s hInL hArgL hPtsL
  have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc nat2Enc (cp, (X, L)) hcpL hXLL2
  have ⟨hXLf_t, hXLf_s⟩ := tm_snd_ts convParamsEnc nat2Enc (cp, (X, L)) hcpL hXLL2
  have ⟨hCp_t, hCp_s⟩ := tm_comp_ts shp_mCpXL (TM2Spec.fst _ _) q hCpXL_t hCpXL_s hCpf_t hCpf_s hInL hCpXLL hcpL
  have ⟨hXLm_t, hXLm_s⟩ := tm_comp_ts shp_mCpXL (TM2Spec.snd _ _) q hCpXL_t hCpXL_s hXLf_t hXLf_s hInL hCpXLL hXLL2
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hX_t, hX_s⟩ := tm_comp_ts shp_mXL (TM2Spec.fst _ _) q hXLm_t hXLm_s hXf_t hXf_s hInL hXLL2 hXL
  have ⟨hL_t, hL_s⟩ := tm_comp_ts shp_mXL (TM2Spec.snd _ _) q hXLm_t hXLm_s hLf_t hLf_s hInL hXLL2 hLL
  have hFext : ∀ (f : ConvParams → ℕ) (Mf : TM2Spec convParamsEnc natEnc f) (Cf : ℕ),
      Cf ≤ C0 → (∀ x, True → Mf.timeOf x ≤ Cf * ((convParamsEnc x).length + 1) ∧ Mf.spaceOf x ≤ Cf * ((convParamsEnc x).length + 1) ∧ True) →
      (natEnc (f cp)).length ≤ W →
      (TM2Spec.comp shp_mCp Mf).timeOf q ≤ 4000 * (C0 * BT) ∧ (TM2Spec.comp shp_mCp Mf).spaceOf q ≤ 4000 * (C0 * BS) := fun f Mf Cf hCf hMf hfL => by
    have h := hMf cp trivial
    have h1 : Cf * ((convParamsEnc cp).length + 1) ≤ 2 * (C0 * BT) := by
      have ha := Nat.mul_le_mul hCf (by linarith only [hcpL, hW_BT, h1_BT] : (convParamsEnc cp).length + 1 ≤ 2 * BT)
      have hb : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
      omega
    have h2 : Cf * ((convParamsEnc cp).length + 1) ≤ 2 * (C0 * BS) := by
      have ha := Nat.mul_le_mul hCf (by linarith only [hcpL, hW_BS, h1_BS] : (convParamsEnc cp).length + 1 ≤ 2 * BS)
      have hb : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
      omega
    have ⟨ht, hs⟩ := tm_comp_ts shp_mCp Mf q hCp_t hCp_s (le_trans h.1 h1) (le_trans h.2.1 h2) hInL hcpL hfL
    exact ⟨by linarith only [ht, hNBW_BT, hPW_BT, hW_BT, hBT_C, h1_BT], by linarith only [hs, hNBW_BS, hPW_BS, hW_BS, hBS_C, h1_BS]⟩
  have ⟨hW1_t, hW1_s⟩ := hFext cpW1 tmCpW1 Cw1 (by dsimp only [C0]; omega) (fun x _ => ⟨(hCw1 x trivial).1, (hCw1 x trivial).2.1, trivial⟩) hW1L_e
  have ⟨hB1_t, hB1_s⟩ := hFext cpB1 tmCpB1 Cb1 (by dsimp only [C0]; omega) (fun x _ => ⟨(hCb1 x trivial).1, (hCb1 x trivial).2.1, trivial⟩) hB1L
  have ⟨hR2_t, hR2_s⟩ := hFext cpR2 tmCpR2 Cr2 (by dsimp only [C0]; omega) (fun x _ => ⟨(hCr2 x trivial).1, (hCr2 x trivial).2.1, trivial⟩) hR2L
  have ⟨hP2_t, hP2_s⟩ := hFext cpPf2 tmCpPf2 Cp2 (by dsimp only [C0]; omega) (fun x _ => ⟨(hCp2 x trivial).1, (hCp2 x trivial).2.1, trivial⟩) hPf2L
  have ⟨hLW1_t, hLW1_s, hLW1_o⟩ := tm_pair_ts shp_mL shp_mW1 q hL_t hL_s hW1_t hW1_s hInL hLL hW1L_e
  have ⟨hXLW_t, hXLW_s, hXLW_o⟩ := tm_pair_ts shp_mX _ q hX_t hX_s hLW1_t hLW1_s hInL hXL hLW1_o
  have ⟨hRP_t, hRP_s, hRP_o⟩ := tm_pair_ts shp_mR2 shp_mPf2 q hR2_t hR2_s hP2_t hP2_s hInL hR2L hPf2L
  have ⟨hBRP_t, hBRP_s, hBRP_o⟩ := tm_pair_ts shp_mB1 _ q hB1_t hB1_s hRP_t hRP_s hInL hB1L hRP_o
  have ⟨hPXp_t, hPXp_s, hPXp_o⟩ := tm_pair_ts _ _ q hXLW_t hXLW_s hBRP_t hBRP_s hInL hXLW_o hBRP_o
  have ⟨hPX2_t, hPX2_s, hPX2_o⟩ := tm_pair_ts shp_mPXPar shp_mPts q hPXp_t hPXp_s hPts_t hPts_s hInL hPXp_o hPtsL
  have ⟨hPXin_t, hPXin_s, hPXin_o⟩ := tm_pair_ts shp_mTin _ q hTin_t hTin_s hPX2_t hPX2_s hInL hTinL hPX2_o
  have hPx_t : tmXorPointsIntoTape.timeOf (T_in, (((X, (L, W1)), (B1, (R2, P_f2))), pts)) ≤ C0 * BT :=
    le_trans hpx.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (Nat.le_add_right _ W))
  have hPx_s : tmXorPointsIntoTape.spaceOf (T_in, (((X, (L, W1)), (B1, (R2, P_f2))), pts)) ≤ C0 * BS :=
    le_trans hpx.2 (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega))
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ tmXorPointsIntoTape q hPXin_t hPXin_s hPx_t hPx_s hInL hPXin_o hOutL
  have hEqT : tmStageHP.timeOf q = (TM2Spec.comp (TM2Spec.pair shp_mTin (TM2Spec.pair shp_mPXPar shp_mPts)) tmXorPointsIntoTape).timeOf q := by
    unfold tmStageHP; exact tmSpecCongr_timeOf _ _ q
  have hEqS : tmStageHP.spaceOf q = (TM2Spec.comp (TM2Spec.pair shp_mTin (TM2Spec.pair shp_mPXPar shp_mPts)) tmXorPointsIntoTape).spaceOf q := by
    unfold tmStageHP; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 7 * C0 * BT = 10 ^ 7 * (C0 * BT) := by ring
  have hmS : 10 ^ 7 * C0 * BS = 10 ^ 7 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hcor.1⟩
  · change tmStageHP.timeOf q ≤ 10 ^ 7 * C0 * BT
    rw [hEqT]; linarith only [hAll_t, hNBW_BT, hPW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change tmStageHP.spaceOf q ≤ 10 ^ 7 * C0 * BS
    rw [hEqS]; linarith only [hAll_s, hNBW_BS, hPW_BS, hW_BS, hBS_C, h1_BS, hmS]

/-! ### Top-Level Size Hypotheses, Flat Budgets & Master Bounds (Proposition 1 & Remark 4) -/

/-- Uniform bit-width & sparsity hypothesis bundle for `tmEvalCompressedInterval_bounds` (Remark 4). -/
structure EvalIntervalSizeHyp
    (cp cpNear : ConvParams) (X L e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ) : Prop where
  hcpNear_W1 : cpW1 cpNear = cpW1 cp
  hcpNear_B1 : cpB1 cpNear = cpB1 cp
  hcpNear_B2 : cpB2 cpNear = cpB2 cp
  hcpNear_R2 : cpR2 cpNear = cpR2 cp
  hcpNear_Pf2 : cpPf2 cpNear = cpPf2 cp
  hL : 2 ≤ L
  hL_ev : 2 ∣ L
  hW1 : 1 ≤ cpW1 cp
  hB1 : 1 ≤ cpB1 cp
  hB2 : 1 ≤ cpB2 cp
  hW1L : cpW1 cp ∣ L
  he : 1 ≤ e
  hW : 100 ≤ W
  hcp_W : (convParamsEnc cp).length ≤ W
  hcpNear_W : (convParamsEnc cpNear).length ≤ W
  h2XLL_W : (natEnc (2 * X + 2 * L)).length ≤ W
  hhp_W : ∀ x ∈ hpTriples, (natEnc x).length ≤ W
  hH1Int : L ≤ X → MultiConvSizeHyp cp X L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3
  hH1Bnd : MultiConvSizeHyp cp X L ((X / L) * L) (h12BoundaryPair 4 X L) W ρ1 ρ3
  hH2Int : L ≤ X → MultiConvSizeHyp cp X L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3
  hH2Bnd : MultiConvSizeHyp cp X L ((X / L) * L) (h12BoundaryPair 2 X L) W ρ1 ρ3
  hH3Off : 2 * L ≤ 2 * X → MultiConvSizeHyp cp X L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3
  hH3Near : H3DyadicSizeHyp cpNear X L ((if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L) e L2 W ρ1 ρ3

/-- Total bad companion base count across all 6 stages of `evalCompressedIntervalFn`. -/
def evalIntervalNumBad (cp cpNear : ConvParams) (X L e L2 : ℕ) : ℕ :=
  let yI := (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L
  (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0) +
  mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) +
  (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0) +
  mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) +
  (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) +
  h3NearNumBad cpNear X L yI e L2 + 2 * 2 ^ e + 1

/-- **Flat Time Budget for Remark 4 (`evalIntervalBT`):**
Matches Paper Eq. (4.18) cleanly, summing:
- Outer `H₁` / `H₂` / `H₃` pair generation (telescoping `O((√(X+L) + r) M(W) + r W²)`) +
  5 Fourier-accumulated `tmMultiPairConvXor` calls,
- `H₃` near-diagonal off-diagonal dyadic convolution (`h3NearBT`, zero extra `h` factor) +
  diagonal pair generation & point-XOR (`O(L₂ log h)`),
- Pre-sorted higher-power triples linear-pass XOR (`O(|hpTriples| · B₁ W³)`),
- Final flag deduplication (`O((numBad + 1) B₂ W log(...))`). -/
def evalIntervalBT
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp cpNear : ConvParams) (X L e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ) : ℕ :=
  let W1 := cpW1 cp; let B1 := cpB1 cp; let B2 := cpB2 cp
  let numW1 := L / W1
  let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  let yI := jLimit * L
  let h := 2 ^ e
  let S12 := Nat.sqrt (X + L) + X / L + 1
  let S3 := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
  let D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1
  let Pdiag := 32 * D + 1
  let Php := hpTriples.length + 1
  let numBad := evalIntervalNumBad cp cpNear X L e L2
  ((numW1 + 1) * (B1 + 1) + (B1 + 1) * W) +
  (S12 * (mulTimeBound M (8 * W) + W) + (X / L + 1) * W ^ 2) +
  (S3 * (mulTimeBound M (4 * W) + W) + (jLimit + 1) * W ^ 2) +
  (if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0) +
  mcTimeBudget M cp L ((X / L) * L) (h12BoundaryPair 4 X L) W ρ1 ρ3 +
  (if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0) +
  mcTimeBudget M cp L ((X / L) * L) (h12BoundaryPair 2 X L) W ρ1 ρ3 +
  (if 2 * L ≤ 2 * X then mcTimeBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0) +
  h3NearBT M cpNear X L yI e L2 W ρ1 ρ3 +
  (D * (mulTimeBound M (4 * W) + W) + (h + 1) * W ^ 2) +
  Pdiag * ((B1 + 1) * W ^ 3 + W * (Nat.log 2 Pdiag + 2)) +
  Php * ((B1 + 1) * W ^ 3 + W * (Nat.log 2 Php + 2)) +
  (numBad + 1) * (B2 + 1) * W * (Nat.log 2 ((numBad + 1) * (B2 + 1) + 1) + 2)

/-- **Flat Working-Space Budget for Remark 4 (`evalIntervalBS`):**
Matches Paper Eq. (4.18) cleanly (zero `B₁` blowup on convolution working space!). -/
def evalIntervalBS
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp cpNear : ConvParams) (X L e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ) : ℕ :=
  let W1 := cpW1 cp; let B1 := cpB1 cp; let B2 := cpB2 cp
  let numW1 := L / W1
  let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  let yI := jLimit * L
  let h := 2 ^ e
  let S12 := Nat.sqrt (X + L) + X / L + 1
  let S3 := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
  let D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1
  let Pdiag := 32 * D + 1
  let Php := hpTriples.length + 1
  let numBad := evalIntervalNumBad cp cpNear X L e L2
  ((numW1 + 1) * (B1 + 1) + (B1 + 1) * W) +
  (S12 * W + S3 * W + mulTimeBound M (8 * W) * maxPushCount M.tm) +
  (if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0) +
  mcSpaceBudget M cp L ((X / L) * L) (h12BoundaryPair 4 X L) W ρ1 ρ3 +
  (if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0) +
  mcSpaceBudget M cp L ((X / L) * L) (h12BoundaryPair 2 X L) W ρ1 ρ3 +
  (if 2 * L ≤ 2 * X then mcSpaceBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0) +
  h3NearBS M cpNear X L yI e L2 W ρ1 ρ3 +
  (D * W + Pdiag * (B1 + W) + Php * (B1 + W) + (B1 + 1) * W) +
  (numBad + 1) * (B2 + 1) * W

attribute [local irreducible] stageH12IntFn stageH12BndFn stageH3OffFn stageH3NearFn stageHPFn
  evalIntervalBT evalIntervalBS

private lemma tm_comp_ts_eq2 {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M1 : TM2Spec ea eb f) (M2 : TM2Spec eb ec g)
    {x : α} {y : β} {z : γ} (hy : f x = y) (hz : g y = z)
    {T1 S1 T2 S2 LiT LmT LoT LiS LmS LoS : ℕ}
    (ht1 : M1.timeOf x ≤ T1) (hs1 : M1.spaceOf x ≤ S1)
    (ht2 : M2.timeOf y ≤ T2) (hs2 : M2.spaceOf y ≤ S2)
    (hLiT : (ea x).length ≤ LiT) (hLmT : (eb y).length ≤ LmT) (hLoT : (ec z).length ≤ LoT)
    (hLiS : (ea x).length ≤ LiS) (hLmS : (eb y).length ≤ LmS) (hLoS : (ec z).length ≤ LoS) :
    (TM2Spec.comp M1 M2).timeOf x ≤ 2 * T1 + 2 * T2 + 4 * LiT + 4 * LmT + 4 * LoT + 18 ∧
    (TM2Spec.comp M1 M2).spaceOf x ≤ S1 + S2 + 2 * LiS + LmS + 2 * LoS + 1 := by
  subst hy; subst hz
  exact ⟨(tm_comp_ts M1 M2 x ht1 hs1 ht2 hs2 hLiT hLmT hLoT).1,
         (tm_comp_ts M1 M2 x ht1 hs1 ht2 hs2 hLiS hLmS hLoS).2⟩

private lemma tm_chain7_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f0 : α → β} {f1 f2 f3 f4 f5 f6 : β → β} {f7 : β → γ}
    (M0 : TM2Spec ea eb f0) (M1 : TM2Spec eb eb f1) (M2 : TM2Spec eb eb f2) (M3 : TM2Spec eb eb f3)
    (M4 : TM2Spec eb eb f4) (M5 : TM2Spec eb eb f5) (M6 : TM2Spec eb eb f6) (M7 : TM2Spec eb ec f7)
    {x : α} {s0 s1 s2 s3 s4 s5 s6 : β} {z : γ}
    (h0 : f0 x = s0) (h1 : f1 s0 = s1) (h2 : f2 s1 = s2) (h3 : f3 s2 = s3)
    (h4 : f4 s3 = s4) (h5 : f5 s4 = s5) (h6 : f6 s5 = s6) (h7 : f7 s6 = z)
    {T S LT LS : ℕ} (hLT : 1 ≤ LT) (hLS : 1 ≤ LS)
    (ht0 : M0.timeOf x ≤ T) (hs0 : M0.spaceOf x ≤ S)
    (ht1 : M1.timeOf s0 ≤ T) (hs1 : M1.spaceOf s0 ≤ S)
    (ht2 : M2.timeOf s1 ≤ T) (hs2 : M2.spaceOf s1 ≤ S)
    (ht3 : M3.timeOf s2 ≤ T) (hs3 : M3.spaceOf s2 ≤ S)
    (ht4 : M4.timeOf s3 ≤ T) (hs4 : M4.spaceOf s3 ≤ S)
    (ht5 : M5.timeOf s4 ≤ T) (hs5 : M5.spaceOf s4 ≤ S)
    (ht6 : M6.timeOf s5 ≤ T) (hs6 : M6.spaceOf s5 ≤ S)
    (ht7 : M7.timeOf s6 ≤ T) (hs7 : M7.spaceOf s6 ≤ S)
    (hLxT : (ea x).length ≤ LT) (hLs0T : (eb s0).length ≤ LT) (hLs1T : (eb s1).length ≤ LT)
    (hLs2T : (eb s2).length ≤ LT) (hLs3T : (eb s3).length ≤ LT) (hLs4T : (eb s4).length ≤ LT)
    (hLs5T : (eb s5).length ≤ LT) (hLs6T : (eb s6).length ≤ LT) (hLzT : (ec z).length ≤ LT)
    (hLxS : (ea x).length ≤ LS) (hLs0S : (eb s0).length ≤ LS) (hLs1S : (eb s1).length ≤ LS)
    (hLs2S : (eb s2).length ≤ LS) (hLs3S : (eb s3).length ≤ LS) (hLs4S : (eb s4).length ≤ LS)
    (hLs5S : (eb s5).length ≤ LS) (hLs6S : (eb s6).length ≤ LS) (hLzS : (ec z).length ≤ LS) :
    (TM2Spec.comp M0 (TM2Spec.comp M1 (TM2Spec.comp M2 (TM2Spec.comp M3 (TM2Spec.comp M4 (TM2Spec.comp M5 (TM2Spec.comp M6 M7))))))).timeOf x ≤
      500 * T + 8000 * LT ∧
    (TM2Spec.comp M0 (TM2Spec.comp M1 (TM2Spec.comp M2 (TM2Spec.comp M3 (TM2Spec.comp M4 (TM2Spec.comp M5 (TM2Spec.comp M6 M7))))))).spaceOf x ≤
      8 * S + 100 * LS := by
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  have ⟨t6, s6⟩ := tm_comp_ts_eq2 M6 M7 rfl rfl ht6 hs6 ht7 hs7 hLs5T hLs6T hLzT hLs5S hLs6S hLzS
  have ⟨t5, s5⟩ := tm_comp_ts_eq2 M5 _ rfl rfl ht5 hs5 t6 s6 hLs4T hLs5T hLzT hLs4S hLs5S hLzS
  have ⟨t4, s4⟩ := tm_comp_ts_eq2 M4 _ rfl rfl ht4 hs4 t5 s5 hLs3T hLs4T hLzT hLs3S hLs4S hLzS
  have ⟨t3, s3⟩ := tm_comp_ts_eq2 M3 _ rfl rfl ht3 hs3 t4 s4 hLs2T hLs3T hLzT hLs2S hLs3S hLzS
  have ⟨t2, s2⟩ := tm_comp_ts_eq2 M2 _ rfl rfl ht2 hs2 t3 s3 hLs1T hLs2T hLzT hLs1S hLs2S hLzS
  have ⟨t1, s1⟩ := tm_comp_ts_eq2 M1 _ rfl rfl ht1 hs1 t2 s2 hLs0T hLs1T hLzT hLs0S hLs1S hLzS
  have ⟨t0, s0⟩ := tm_comp_ts_eq2 M0 _ rfl rfl ht0 hs0 t1 s1 hLxT hLs0T hLzT hLxS hLs0S hLzS
  exact ⟨by omega, by omega⟩

private lemma eci_fin_bounds (st6 : EciState) (T7S LTF6 Linp LT6 LF6 LhpArg LT7 LFout T7_t T7_s Tsd_t Tsd_s ThpArg_t ThpArg_s LstT LstS BT BS C0 : ℕ)
    (hBT_C : BT ≤ C0 * BT) (hBS_C : BS ≤ C0 * BS) (h1_BT : 1 ≤ BT) (h1_BS : 1 ≤ BS)
    (hTF6_T : LTF6 ≤ 200 * BT) (hTF6_S : LTF6 ≤ 200 * BS)
    (hInp_T : Linp ≤ 70 * BT) (hInp_S : Linp ≤ 70 * BS)
    (hT6_T : LT6 ≤ 10 * BT) (hT6_S : LT6 ≤ 10 * BS)
    (hF6_T : LF6 ≤ 100 * BT) (hF6_S : LF6 ≤ 100 * BS)
    (hHpA_T : LhpArg ≤ 30 * BT) (hHpA_S : LhpArg ≤ 30 * BS)
    (hT7_T : LT7 ≤ 10 * BT) (hT7_S : LT7 ≤ 10 * BS)
    (hFo_T : LFout ≤ 20 * BT) (hFo_S : LFout ≤ 20 * BS)
    (hSt_T : LstT ≤ 400 * BT) (hSt_S : LstS ≤ 400 * BS)
    (hT7t_le : T7_t ≤ C0 * BT) (hT7s_le : T7_s ≤ C0 * BS)
    (hSdt_le : Tsd_t ≤ 8 * (C0 * BT)) (hSds_le : Tsd_s ≤ 3 * (C0 * BS))
    (hHAt_le : ThpArg_t ≤ 10 ^ 5 * BT) (hHAs_le : ThpArg_s ≤ 10 ^ 5 * BS)
    (hTF6L : (multiConvOutEnc st6.1).length ≤ LTF6)
    (hInpL : (evalIntervalInEnc st6.2).length ≤ Linp)
    (hT6L : (flatSyndromeTapeEnc st6.1.1).length ≤ LT6)
    (hF6L : (listBitEnc natEnc st6.1.2).length ≤ LF6)
    (hHpArgL : (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc) ((st6.2.1.1.1, st6.2.1.2.1), st6.2.2)).length ≤ LhpArg)
    (hT7L : (flatSyndromeTapeEnc (stageHPFn (st6.1.1, ((st6.2.1.1.1, st6.2.1.2.1), st6.2.2)))).length ≤ LT7)
    (hFoutL : (listBitEnc natEnc (sortDedupNat st6.1.2)).length ≤ LFout)
    (hSt6L_T : (eciStateEnc st6).length ≤ LstT) (hSt6L_S : (eciStateEnc st6).length ≤ LstS)
    (hHpArg_t : (TM2Spec.pair eci_mCpXL eci_mHP).timeOf st6.2 ≤ ThpArg_t)
    (hHpArg_s : (TM2Spec.pair eci_mCpXL eci_mHP).spaceOf st6.2 ≤ ThpArg_s)
    (hS7_t : tmStageHP.timeOf (st6.1.1, ((st6.2.1.1.1, st6.2.1.2.1), st6.2.2)) ≤ T7_t)
    (hS7_s : tmStageHP.spaceOf (st6.1.1, ((st6.2.1.1.1, st6.2.1.2.1), st6.2.2)) ≤ T7_s)
    (hsd_t : tmSortDedupNat.timeOf st6.1.2 ≤ Tsd_t)
    (hsd_s : tmSortDedupNat.spaceOf st6.1.2 ≤ Tsd_s) :
    eci_mFin.timeOf st6 ≤ 10 ^ 8 * (C0 * BT) ∧ eci_mFin.spaceOf st6 ≤ 10 ^ 8 * (C0 * BS) := by
  let _ := T7S
  let mTF := TM2Spec.fst multiConvOutEnc evalIntervalInEnc
  let mInp := TM2Spec.snd multiConvOutEnc evalIntervalInEnc
  let mT := TM2Spec.comp mTF (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mF := TM2Spec.comp mTF (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  let mHpArg := TM2Spec.comp mInp (TM2Spec.pair eci_mCpXL eci_mHP)
  have ⟨hTF_t, hTF_s⟩ := tm_fst_ts multiConvOutEnc evalIntervalInEnc st6 hTF6L hInpL
  have ⟨hI_t, hI_s⟩ := tm_snd_ts multiConvOutEnc evalIntervalInEnc st6 hTF6L hInpL
  have ⟨hTf_t, hTf_s⟩ := tm_fst_ts flatSyndromeTapeEnc (listBitEnc natEnc) st6.1 hT6L hF6L
  have ⟨hFf_t, hFf_s⟩ := tm_snd_ts flatSyndromeTapeEnc (listBitEnc natEnc) st6.1 hT6L hF6L
  have ⟨hTm_t, _⟩ := tm_comp_ts mTF (TM2Spec.fst _ _) st6 hTF_t hTF_s hTf_t hTf_s hSt6L_T hTF6L hT6L
  have ⟨_, hTm_s⟩ := tm_comp_ts mTF (TM2Spec.fst _ _) st6 hTF_t hTF_s hTf_t hTf_s hSt6L_S hTF6L hT6L
  have ⟨hFm_t, _⟩ := tm_comp_ts mTF (TM2Spec.snd _ _) st6 hTF_t hTF_s hFf_t hFf_s hSt6L_T hTF6L hF6L
  have ⟨_, hFm_s⟩ := tm_comp_ts mTF (TM2Spec.snd _ _) st6 hTF_t hTF_s hFf_t hFf_s hSt6L_S hTF6L hF6L
  have ⟨hHpA_t, _⟩ := tm_comp_ts mInp (TM2Spec.pair eci_mCpXL eci_mHP) st6 hI_t hI_s hHpArg_t hHpArg_s hSt6L_T hInpL hHpArgL
  have ⟨_, hHpA_s⟩ := tm_comp_ts mInp (TM2Spec.pair eci_mCpXL eci_mHP) st6 hI_t hI_s hHpArg_t hHpArg_s hSt6L_S hInpL hHpArgL
  have ⟨hHPp_t, _, hHPp_o⟩ := tm_pair_ts mT mHpArg st6 hTm_t hTm_s hHpA_t hHpA_s hSt6L_T hT6L hHpArgL
  have ⟨_, hHPp_s, _⟩ := tm_pair_ts mT mHpArg st6 hTm_t hTm_s hHpA_t hHpA_s hSt6L_S hT6L hHpArgL
  have ⟨hHPc_t, _⟩ := tm_comp_ts _ tmStageHP st6 hHPp_t hHPp_s hS7_t hS7_s hSt6L_T hHPp_o hT7L
  have ⟨_, hHPc_s⟩ := tm_comp_ts _ tmStageHP st6 hHPp_t hHPp_s hS7_t hS7_s hSt6L_S hHPp_o hT7L
  have ⟨hSDc_t, _⟩ := tm_comp_ts mF tmSortDedupNat st6 hFm_t hFm_s hsd_t hsd_s hSt6L_T hF6L hFoutL
  have ⟨_, hSDc_s⟩ := tm_comp_ts mF tmSortDedupNat st6 hFm_t hFm_s hsd_t hsd_s hSt6L_S hF6L hFoutL
  have ⟨hFin_t, _, _⟩ := tm_pair_ts _ _ st6 hHPc_t hHPc_s hSDc_t hSDc_s hSt6L_T hT7L hFoutL
  have ⟨_, hFin_s, _⟩ := tm_pair_ts _ _ st6 hHPc_t hHPc_s hSDc_t hSDc_s hSt6L_S hT7L hFoutL
  exact ⟨by unfold eci_mFin; linarith only [hFin_t, hTF6_T, hInp_T, hT6_T, hF6_T, hHpA_T, hT7_T, hFo_T, hSt_T, hT7t_le, hSdt_le, hHAt_le, hBT_C, h1_BT],
         by unfold eci_mFin; linarith only [hFin_s, hTF6_S, hInp_S, hT6_S, hF6_S, hHpA_S, hT7_S, hFo_S, hSt_S, hT7s_le, hSds_le, hHAs_le, hBS_C, h1_BS]⟩

private lemma eci_sd_bounds (F6 : List ℕ) (numBad B2 W Csd C0 BT BS : ℕ)
    (hW : 1 ≤ W) (hCsd_le : Csd ≤ C0)
    (hF6_len : F6.length ≤ 2 * ((numBad + 1) * (B2 + 1)))
    (hF6_mem : ∀ f ∈ F6, (natEnc f).length ≤ W)
    (hbt : (numBad + 1) * (B2 + 1) * W * (Nat.log 2 ((numBad + 1) * (B2 + 1) + 1) + 2) ≤ BT)
    (hBadW_BS : (numBad + 1) * (B2 + 1) * W ≤ BS)
    (hsd : tmSortDedupNat.timeOf F6 ≤ Csd * ((F6.length + 1) * W * (Nat.log 2 (F6.length + 1) + 2)) ∧
      tmSortDedupNat.spaceOf F6 ≤ Csd * ((F6.length + 1) * W) ∧
      (listBitEnc natEnc (sortDedupNat F6)).length ≤ 4 * ((F6.length + 1) * W)) :
    tmSortDedupNat.timeOf F6 ≤ 8 * (C0 * BT) ∧
    tmSortDedupNat.spaceOf F6 ≤ 3 * (C0 * BS) ∧
    (listBitEnc natEnc (sortDedupNat F6)).length ≤ 12 * ((numBad + 1) * (B2 + 1) * W) := by
  let _ := hW; let _ := hF6_mem
  have hN1 : F6.length + 1 ≤ 3 * ((numBad + 1) * (B2 + 1)) := by
    have : 1 ≤ (numBad + 1) * (B2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  have hlog : Nat.log 2 (F6.length + 1) + 2 ≤ 2 * (Nat.log 2 ((numBad + 1) * (B2 + 1) + 1) + 2) := by
    have h1 : F6.length + 1 ≤ 2 ^ 2 * ((numBad + 1) * (B2 + 1) + 1) := by omega
    have h2 := Nat.log_mono_right (b := 2) h1
    have h3 : Nat.log 2 (2 ^ 2 * ((numBad + 1) * (B2 + 1) + 1)) ≤ 2 + Nat.log 2 ((numBad + 1) * (B2 + 1) + 1) := by
      rw [show 2 ^ 2 * ((numBad + 1) * (B2 + 1) + 1) = (((numBad + 1) * (B2 + 1) + 1) * 2) * 2 by ring,
          Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) (by omega)]
      omega
    omega
  have hmul1 : (F6.length + 1) * W * (Nat.log 2 (F6.length + 1) + 2) ≤
      6 * ((numBad + 1) * (B2 + 1) * W * (Nat.log 2 ((numBad + 1) * (B2 + 1) + 1) + 2)) := by
    have ha := Nat.mul_le_mul (Nat.mul_le_mul_right W hN1) hlog
    have hb : 3 * ((numBad + 1) * (B2 + 1)) * W * (2 * (Nat.log 2 ((numBad + 1) * (B2 + 1) + 1) + 2)) =
        6 * ((numBad + 1) * (B2 + 1) * W * (Nat.log 2 ((numBad + 1) * (B2 + 1) + 1) + 2)) := by ring
    omega
  have h2t := Nat.mul_le_mul hCsd_le (le_trans hmul1 (Nat.mul_le_mul_left 6 hbt))
  have h3t : C0 * (6 * BT) = 6 * (C0 * BT) := by ring
  have ha := Nat.mul_le_mul_right W hN1
  have hb : 3 * ((numBad + 1) * (B2 + 1)) * W = 3 * ((numBad + 1) * (B2 + 1) * W) := by ring
  have h2s := Nat.mul_le_mul hCsd_le (by linarith only [ha, hb, hBadW_BS] : (F6.length + 1) * W ≤ 3 * BS)
  have h3s : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
  exact ⟨le_trans hsd.1 (by omega),
         le_trans hsd.2.1 (h3s ▸ h2s),
         by linarith only [hsd.2.2, ha, hb]⟩

private lemma evalIntervalNumBad_parts (cp cpNear : ConvParams) (X L e L2 : ℕ) :
    let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
    let yI := jLimit * L
    let nb := evalIntervalNumBad cp cpNear X L e L2
    (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0) ≤ nb ∧
    mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) ≤ nb ∧
    (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0) ≤ nb ∧
    mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) ≤ nb ∧
    (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) ≤ nb ∧
    h3NearNumBad cpNear X L yI e L2 + 2 * 2 ^ e ≤ nb ∧
    (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0) +
      mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) +
      (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0) +
      mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) +
      (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) +
      h3NearNumBad cpNear X L yI e L2 ≤ nb := by
  dsimp only [evalIntervalNumBad]
  generalize (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0) = a1
  generalize mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) = a2
  generalize (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0) = a3
  generalize mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) = a4
  generalize (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) = a5
  generalize h3NearNumBad cpNear X L ((if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L) e L2 = a6
  generalize 2 * 2 ^ e = a7
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma evalIntervalBT_parts
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp cpNear : ConvParams) (X L e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ) (hW : 1 ≤ W) :
    let W1 := cpW1 cp; let B1 := cpB1 cp; let B2 := cpB2 cp; let numW1 := L / W1
    let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
    let yI := jLimit * L; let h := 2 ^ e
    let S12 := Nat.sqrt (X + L) + X / L + 1
    let S3 := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
    let D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1
    let Pdiag := 32 * D + 1; let Php := hpTriples.length + 1
    let numBad := evalIntervalNumBad cp cpNear X L e L2
    let BT := evalIntervalBT M cp cpNear X L e L2 W ρ1 ρ3 hpTriples
    ((numW1 + 1) * (B1 + 1) + (B1 + 1) * W) ≤ BT ∧
    W ^ 2 ≤ BT ∧
    Php * W ≤ BT ∧
    (numBad + 1) * (B2 + 1) * W ≤ BT ∧
    ((B1 * numW1 + 1) + (S12 * (mulTimeBound M (8 * W) + W) + (X / L + 1) * W ^ 2) +
      (if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0)) ≤ BT ∧
    ((B1 * numW1 + 1) + ((Nat.sqrt (X + L) + 2) * (mulTimeBound M (8 * W) + W) + W ^ 2) +
      mcTimeBudget M cp L ((X / L) * L) (h12BoundaryPair 4 X L) W ρ1 ρ3) ≤ 2 * BT ∧
    ((B1 * numW1 + 1) + (S12 * (mulTimeBound M (8 * W) + W) + (X / L + 1) * W ^ 2) +
      (if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0)) ≤ BT ∧
    ((B1 * numW1 + 1) + ((Nat.sqrt (X + L) + 2) * (mulTimeBound M (8 * W) + W) + W ^ 2) +
      mcTimeBudget M cp L ((X / L) * L) (h12BoundaryPair 2 X L) W ρ1 ρ3) ≤ 2 * BT ∧
    ((B1 * numW1 + 1) + (S3 * (mulTimeBound M (4 * W) + W) + (jLimit + 1) * W ^ 2) +
      (if 2 * L ≤ 2 * X then mcTimeBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0)) ≤ BT ∧
    (h3NearBT M cpNear X L yI e L2 W ρ1 ρ3 +
      (D * (mulTimeBound M (4 * W) + W) + (h + 1) * W ^ 2) +
      ((numW1 + 1) * (B1 + 1) + Pdiag * ((B1 + 1) * W ^ 3 + W * (Nat.log 2 Pdiag + 2)) + W)) ≤ BT ∧
    ((numW1 + 1) * (B1 + 1) + Php * ((B1 + 1) * W ^ 3 + W * (Nat.log 2 Php + 2)) + W) ≤ BT ∧
    (numBad + 1) * (B2 + 1) * W * (Nat.log 2 ((numBad + 1) * (B2 + 1) + 1) + 2) ≤ BT := by
  intro W1 B1 B2 numW1 jLimit yI h S12 S3 D Pdiag Php numBad BT
  have hBN1 : B1 * numW1 + 1 ≤ (numW1 + 1) * (B1 + 1) := by
    have : (numW1 + 1) * (B1 + 1) = B1 * numW1 + numW1 + B1 + 1 := by ring
    rw [this]
    exact Nat.add_le_add_right (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) 1
  have hW_g0b : W ≤ (B1 + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos B1)
  have hW2 : W ^ 2 ≤ (X / L + 1) * W ^ 2 := Nat.le_mul_of_pos_left (W ^ 2) (Nat.zero_lt_succ _)
  have hS_le : (Nat.sqrt (X + L) + 2) * (mulTimeBound M (8 * W) + W) ≤ 2 * (S12 * (mulTimeBound M (8 * W) + W)) := by
    have h1 : Nat.sqrt (X + L) + 2 ≤ 2 * S12 :=
      (show ∀ a b : ℕ, a + 2 ≤ 2 * (a + b + 1) by intro a b; omega) (Nat.sqrt (X + L)) (X / L)
    have h2 := Nat.mul_le_mul_right (mulTimeBound M (8 * W) + W) h1
    have h3 : 2 * S12 * (mulTimeBound M (8 * W) + W) = 2 * (S12 * (mulTimeBound M (8 * W) + W)) := by ring
    omega
  have hPhp : Php * W ≤ Php * ((B1 + 1) * W ^ 3 + W * (Nat.log 2 Php + 2)) := by
    have h1 : W ≤ (B1 + 1) * W ^ 3 + W * (Nat.log 2 Php + 2) :=
      le_trans (Nat.le_mul_of_pos_right W (by omega : 0 < Nat.log 2 Php + 2)) (Nat.le_add_left _ _)
    exact Nat.mul_le_mul_left Php h1
  have hBad : (numBad + 1) * (B2 + 1) * W ≤ (numBad + 1) * (B2 + 1) * W * (Nat.log 2 ((numBad + 1) * (B2 + 1) + 1) + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  dsimp only [BT]; unfold evalIntervalBT; dsimp only
  -- Abstract EVERY complex summand into a plain `ℕ` variable so `omega` is instant!
  generalize (L / cpW1 cp + 1) * (cpB1 cp + 1) = g0 at hBN1 ⊢
  generalize (cpB1 cp + 1) * W = g0b at hW_g0b ⊢
  generalize (Nat.sqrt (X + L) + X / L + 1) * (mulTimeBound M (8 * W) + W) = g1 at hS_le ⊢
  generalize (X / L + 1) * W ^ 2 = g1b at hW2 ⊢
  generalize (Nat.sqrt (2 * X + 2 * L) + (if 2 * L ≤ 2 * X then 2 * X / L - 1 else 0) + 1) * (mulTimeBound M (4 * W) + W) + ((if 2 * L ≤ 2 * X then 2 * X / L - 1 else 0) + 1) * W ^ 2 = g2
  generalize (if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0) = g3
  generalize mcTimeBudget M cp L (X / L * L) (h12BoundaryPair 4 X L) W ρ1 ρ3 = g4
  generalize (if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0) = g5
  generalize mcTimeBudget M cp L (X / L * L) (h12BoundaryPair 2 X L) W ρ1 ρ3 = g6
  generalize (if 2 * L ≤ 2 * X then mcTimeBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0) = g7
  generalize h3NearBT M cpNear X L ((if 2 * L ≤ 2 * X then 2 * X / L - 1 else 0) * L) e L2 W ρ1 ρ3 = g8
  generalize (L2 * (Nat.log 2 (2 ^ e + 1) + 2) + 2 ^ e + 1) * (mulTimeBound M (4 * W) + W) + (2 ^ e + 1) * W ^ 2 = g9
  generalize (32 * (L2 * (Nat.log 2 (2 ^ e + 1) + 2) + 2 ^ e + 1) + 1) * ((cpB1 cp + 1) * W ^ 3 + W * (Nat.log 2 (32 * (L2 * (Nat.log 2 (2 ^ e + 1) + 2) + 2 ^ e + 1) + 1) + 2)) = g10
  generalize (hpTriples.length + 1) * ((cpB1 cp + 1) * W ^ 3 + W * (Nat.log 2 (hpTriples.length + 1) + 2)) = g11 at hPhp ⊢
  generalize (evalIntervalNumBad cp cpNear X L e L2 + 1) * (cpB2 cp + 1) * W * (Nat.log 2 ((evalIntervalNumBad cp cpNear X L e L2 + 1) * (cpB2 cp + 1) + 1) + 2) = g12 at hBad ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma evalIntervalBS_parts
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp cpNear : ConvParams) (X L e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ) (hW : 1 ≤ W) :
    let W1 := cpW1 cp; let B1 := cpB1 cp; let B2 := cpB2 cp; let numW1 := L / W1
    let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
    let yI := jLimit * L; let h := 2 ^ e
    let S12 := Nat.sqrt (X + L) + X / L + 1
    let S3 := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
    let D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1
    let Pdiag := 32 * D + 1; let Php := hpTriples.length + 1
    let numBad := evalIntervalNumBad cp cpNear X L e L2
    let BS := evalIntervalBS M cp cpNear X L e L2 W ρ1 ρ3 hpTriples
    ((numW1 + 1) * (B1 + 1) + (B1 + 1) * W) ≤ BS ∧
    Php * W ≤ BS ∧
    (numBad + 1) * (B2 + 1) * W ≤ BS ∧
    ((B1 * numW1 + 1) + (S12 * W + mulTimeBound M (8 * W) * maxPushCount M.tm) +
      (if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0)) ≤ BS ∧
    ((B1 * numW1 + 1) + ((Nat.sqrt (X + L) + 2) * W + mulTimeBound M (8 * W) * maxPushCount M.tm) +
      mcSpaceBudget M cp L ((X / L) * L) (h12BoundaryPair 4 X L) W ρ1 ρ3) ≤ 2 * BS ∧
    ((B1 * numW1 + 1) + (S12 * W + mulTimeBound M (8 * W) * maxPushCount M.tm) +
      (if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0)) ≤ BS ∧
    ((B1 * numW1 + 1) + ((Nat.sqrt (X + L) + 2) * W + mulTimeBound M (8 * W) * maxPushCount M.tm) +
      mcSpaceBudget M cp L ((X / L) * L) (h12BoundaryPair 2 X L) W ρ1 ρ3) ≤ 2 * BS ∧
    ((B1 * numW1 + 1) + (S3 * W + mulTimeBound M (4 * W) * maxPushCount M.tm) +
      (if 2 * L ≤ 2 * X then mcSpaceBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0)) ≤ BS ∧
    (h3NearBS M cpNear X L yI e L2 W ρ1 ρ3 +
      (D * W + mulTimeBound M (4 * W) * maxPushCount M.tm) +
      ((numW1 + 1) * (B1 + 1) + Pdiag * (B1 + W) + (B1 + 1) * W)) ≤ BS ∧
    ((numW1 + 1) * (B1 + 1) + Php * (B1 + W) + (B1 + 1) * W) ≤ BS := by
  intro W1 B1 B2 numW1 jLimit yI h S12 S3 D Pdiag Php numBad BS
  have hBN1 : B1 * numW1 + 1 ≤ (numW1 + 1) * (B1 + 1) := by
    have : (numW1 + 1) * (B1 + 1) = B1 * numW1 + numW1 + B1 + 1 := by ring
    rw [this]
    exact Nat.add_le_add_right (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) 1
  have hS_le : (Nat.sqrt (X + L) + 2) * W ≤ 2 * (S12 * W) := by
    have h1 : Nat.sqrt (X + L) + 2 ≤ 2 * S12 :=
      (show ∀ a b : ℕ, a + 2 ≤ 2 * (a + b + 1) by intro a b; omega) (Nat.sqrt (X + L)) (X / L)
    have h2 := Nat.mul_le_mul_right W h1
    have h3 : 2 * S12 * W = 2 * (S12 * W) := by ring
    omega
  have hPhp : Php * W ≤ Php * (B1 + W) := Nat.mul_le_mul_left Php (Nat.le_add_left W B1)
  have hSm4 : mulTimeBound M (4 * W) * maxPushCount M.tm ≤ mulTimeBound M (8 * W) * maxPushCount M.tm :=
    Nat.mul_le_mul_right _ (mulTimeBound_mono M (by omega))
  dsimp only [BS]; unfold evalIntervalBS; dsimp only
  generalize (L / cpW1 cp + 1) * (cpB1 cp + 1) = g0 at hBN1 ⊢
  generalize (cpB1 cp + 1) * W = g0b
  generalize (Nat.sqrt (X + L) + X / L + 1) * W = g1 at hS_le ⊢
  generalize (Nat.sqrt (2 * X + 2 * L) + (if 2 * L ≤ 2 * X then 2 * X / L - 1 else 0) + 1) * W = g1b
  generalize mulTimeBound M (8 * W) * maxPushCount M.tm = g2 at hSm4 ⊢
  generalize (if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0) = g3
  generalize mcSpaceBudget M cp L (X / L * L) (h12BoundaryPair 4 X L) W ρ1 ρ3 = g4
  generalize (if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0) = g5
  generalize mcSpaceBudget M cp L (X / L * L) (h12BoundaryPair 2 X L) W ρ1 ρ3 = g6
  generalize (if 2 * L ≤ 2 * X then mcSpaceBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0) = g7
  generalize h3NearBS M cpNear X L ((if 2 * L ≤ 2 * X then 2 * X / L - 1 else 0) * L) e L2 W ρ1 ρ3 = g8
  generalize (L2 * (Nat.log 2 (2 ^ e + 1) + 2) + 2 ^ e + 1) * W = g9
  generalize (32 * (L2 * (Nat.log 2 (2 ^ e + 1) + 2) + 2 ^ e + 1) + 1) * (cpB1 cp + W) = g10
  generalize (hpTriples.length + 1) * (cpB1 cp + W) = g11 at hPhp ⊢
  generalize (cpB1 cp + 1) * W = g11b
  generalize (evalIntervalNumBad cp cpNear X L e L2 + 1) * (cpB2 cp + 1) * W = g12
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 2000000 in
private theorem tmEvalCompressedInterval_bounds_full
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp cpNear : ConvParams) (X L e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ),
      EvalIntervalSizeHyp cp cpNear X L e L2 W ρ1 ρ3 hpTriples →
      let inp : EvalIntervalIn := (((cp, cpNear), ((X, L), (e, L2))), hpTriples)
      (tmEvalCompressedInterval M).timeOf inp ≤ C * evalIntervalBT M cp cpNear X L e L2 W ρ1 ρ3 hpTriples ∧
      (tmEvalCompressedInterval M).spaceOf inp ≤ C * evalIntervalBS M cp cpNear X L e L2 W ρ1 ρ3 hpTriples ∧
      (evalIntervalOutEnc (evalCompressedIntervalFn inp)).length ≤
        50 * evalIntervalBT M cp cpNear X L e L2 W ρ1 ρ3 hpTriples ∧
      (evalIntervalOutEnc (evalCompressedIntervalFn inp)).length ≤
        50 * evalIntervalBS M cp cpNear X L e L2 W ρ1 ρ3 hpTriples := by
  obtain ⟨Cz, hCz⟩ := tmZeroTape_bounds
  obtain ⟨Ch1i, hCh1i⟩ := tmStageH12Int_bounds 4 M
  obtain ⟨Ch1b, hCh1b⟩ := tmStageH12Bnd_bounds 4 M
  obtain ⟨Ch2i, hCh2i⟩ := tmStageH12Int_bounds 2 M
  obtain ⟨Ch2b, hCh2b⟩ := tmStageH12Bnd_bounds 2 M
  obtain ⟨Ch3o, hCh3o⟩ := tmStageH3Off_bounds M
  obtain ⟨Ch3n, hCh3n⟩ := tmStageH3Near_bounds M
  obtain ⟨Chp, hChp⟩ := tmStageHP_bounds
  obtain ⟨Csd, hCsd⟩ := tmSortDedupNat_bounds
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Cw1, hCw1⟩ := isLinM_tmCpW1
  obtain ⟨Cb1, hCb1⟩ := isLinM_tmCpB1
  set C0 := Cz + Ch1i + Ch1b + Ch2i + Ch2b + Ch3o + Ch3n + Chp + Csd + Cdiv + Cw1 + Cb1 + 1
  refine ⟨10 ^ 16 * C0, fun cp cpNear X L e L2 W ρ1 ρ3 hpTriples hH => ?_⟩
  dsimp only
  set inp : EvalIntervalIn := (((cp, cpNear), ((X, L), (e, L2))), hpTriples)
  set W1 := cpW1 cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set numW1 := L / W1
  set jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  set yI := jLimit * L; set h := 2 ^ e
  set S12 := Nat.sqrt (X + L) + X / L + 1
  set S3 := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
  set D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1
  set Pdiag := 32 * D + 1; set Php := hpTriples.length + 1
  set numBad := evalIntervalNumBad cp cpNear X L e L2
  set BT := evalIntervalBT M cp cpNear X L e L2 W ρ1 ρ3 hpTriples
  set BS := evalIntervalBS M cp cpNear X L e L2 W ρ1 ρ3 hpTriples
  have hW100 : 100 ≤ W := hH.hW; have hW_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW_pos]
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hBTp := evalIntervalBT_parts M cp cpNear X L e L2 W ρ1 ρ3 hpTriples hW_pos; dsimp only at hBTp
  have hBSp := evalIntervalBS_parts M cp cpNear X L e L2 W ρ1 ρ3 hpTriples hW_pos; dsimp only at hBSp
  have hNBp := evalIntervalNumBad_parts cp cpNear X L e L2; dsimp only at hNBp
  have hZero_BT : (numW1 + 1) * (B1 + 1) + W ≤ BT := by
    have h1 : W ≤ (B1 + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos B1)
    have h2 : (numW1 + 1) * (B1 + 1) + (B1 + 1) * W ≤ BT := hBTp.1
    omega
  have hZero_BS : (numW1 + 1) * (B1 + 1) + W ≤ BS := by
    have h1 : W ≤ (B1 + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos B1)
    have h2 : (numW1 + 1) * (B1 + 1) + (B1 + 1) * W ≤ BS := hBSp.1
    omega
  have hBN_BT : B1 * numW1 ≤ BT := by
    have h1 : B1 * numW1 ≤ (numW1 + 1) * (B1 + 1) := by
      have := Nat.mul_le_mul (Nat.le_succ numW1) (Nat.le_succ B1); rw [mul_comm] at this; exact this
    omega
  have hBN_BS : B1 * numW1 ≤ BS := by
    have h1 : B1 * numW1 ≤ (numW1 + 1) * (B1 + 1) := by
      have := Nat.mul_le_mul (Nat.le_succ numW1) (Nat.le_succ B1); rw [mul_comm] at this; exact this
    omega
  have hW_BT : W ≤ BT := by omega
  have hW_BS : W ≤ BS := by omega
  have hW2_BT : W ^ 2 ≤ BT := hBTp.2.1
  have hPhpW_BT : Php * W ≤ BT := hBTp.2.2.1
  have hPhpW_BS : Php * W ≤ BS := hBSp.2.1
  have hBadW_BT : (numBad + 1) * (B2 + 1) * W ≤ BT := hBTp.2.2.2.1
  have hBadW_BS : (numBad + 1) * (B2 + 1) * W ≤ BS := hBSp.2.2.1
  have h1_BT : 1 ≤ BT := le_trans hW_pos hW_BT; have h1_BS : 1 ≤ BS := le_trans hW_pos hW_BS
  -- Bit-length bounds on `inp` components:
  have hcpL : (convParamsEnc cp).length ≤ W := hH.hcp_W
  have hcpNearL : (convParamsEnc cpNear).length ≤ W := hH.hcpNear_W
  rcases cp_fields_enc_le cp W hcpL with ⟨hW1L, _, _, hB1L, _, _, _⟩
  have hXhiL : (natEnc (X + L)).length ≤ W := le_trans (natEnc_length_mono (by omega : X + L ≤ 2 * X + 2 * L)) hH.h2XLL_W
  have hXL : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) hXhiL
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) hXhiL
  have hNumW1L : (natEnc numW1).length ≤ W := le_trans (natEnc_length_div_le L W1) hLL
  have heL : (natEnc e).length ≤ W := hH.hH3Near.he_W
  have hL2L : (natEnc L2).length ≤ W := hH.hH3Near.hL2_W
  have h4L : (natEnc 4).length ≤ W := by
    rw [natEnc_length]; have : (4 : ℕ).size = 3 := by decide
    omega
  have h2L : (natEnc 2).length ≤ W := by
    rw [natEnc_length]; have : (2 : ℕ).size = 2 := by decide
    omega
  have hCpsL : (pairBitEnc convParamsEnc convParamsEnc (cp, cpNear)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hXLL2 : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hEL2L : (nat2Enc (e, L2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hCoordsL : (pairBitEnc nat2Enc nat2Enc ((X, L), (e, L2))).length ≤ 17 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hMetaL : (pairBitEnc (pairBitEnc convParamsEnc convParamsEnc) (pairBitEnc nat2Enc nat2Enc) ((cp, cpNear), ((X, L), (e, L2)))).length ≤ 30 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hHPL : (listBitEnc natEnc hpTriples).length ≤ 4 * (Php * W) := by
    have h1 := listBitEnc_natEnc_length_le hW_pos hH.hhp_W
    have h2 : hpTriples.length * W ≤ Php * W := Nat.mul_le_mul_right W (Nat.le_succ _)
    omega
  have hInpL : (evalIntervalInEnc inp).length ≤ 4 * (Php * W) + 64 * W := by
    dsimp only [evalIntervalInEnc, inp]; rw [pairBitEnc_length]; dsimp only; omega
  have hInpL_T : (evalIntervalInEnc inp).length ≤ 70 * BT := by linarith only [hInpL, hPhpW_BT, hW_BT]
  have hInpL_S : (evalIntervalInEnc inp).length ≤ 70 * BS := by linarith only [hInpL, hPhpW_BS, hW_BS]
  have hCpXLL : (pairBitEnc convParamsEnc nat2Enc (cp, (X, L))).length ≤ 10 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hCpNearArgL : (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) nat2Enc ((cpNear, (X, L)), (e, L2))).length ≤ 30 * W := by
    rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
  have hHpArgL : (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc) ((cp, (X, L)), hpTriples)).length ≤ 4 * (Php * W) + 25 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  -- Bound extractors on `inp` (`eci_mCpXL`, `eci_mCpNearXLEL2`, `eci_mInit`):
  have ⟨hMeta_t, hMeta_s⟩ := tm_fst_ts _ (listBitEnc natEnc) inp hMetaL hHPL
  have ⟨hHP_t, hHP_s⟩ := tm_snd_ts _ (listBitEnc natEnc) inp hMetaL hHPL
  have ⟨hCpsf_t, hCpsf_s⟩ := tm_fst_ts _ (pairBitEnc nat2Enc nat2Enc) inp.1 hCpsL hCoordsL
  have ⟨hCrdf_t, hCrdf_s⟩ := tm_snd_ts _ (pairBitEnc nat2Enc nat2Enc) inp.1 hCpsL hCoordsL
  have ⟨hCps_t, hCps_s⟩ := tm_comp_ts eci_mMeta (TM2Spec.fst _ _) inp hMeta_t hMeta_s hCpsf_t hCpsf_s hInpL hMetaL hCpsL
  have ⟨hCrd_t, hCrd_s⟩ := tm_comp_ts eci_mMeta (TM2Spec.snd _ _) inp hMeta_t hMeta_s hCrdf_t hCrdf_s hInpL hMetaL hCoordsL
  have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc convParamsEnc (cp, cpNear) hcpL hcpNearL
  have ⟨hCpNf_t, hCpNf_s⟩ := tm_snd_ts convParamsEnc convParamsEnc (cp, cpNear) hcpL hcpNearL
  have ⟨hCp_t, hCp_s⟩ := tm_comp_ts eci_mCps (TM2Spec.fst _ _) inp hCps_t hCps_s hCpf_t hCpf_s hInpL hCpsL hcpL
  have ⟨hCpN_t, hCpN_s⟩ := tm_comp_ts eci_mCps (TM2Spec.snd _ _) inp hCps_t hCps_s hCpNf_t hCpNf_s hInpL hCpsL hcpNearL
  have ⟨hXLf_t, hXLf_s⟩ := tm_fst_ts nat2Enc nat2Enc ((X, L), (e, L2)) hXLL2 hEL2L
  have ⟨hEL2f_t, hEL2f_s⟩ := tm_snd_ts nat2Enc nat2Enc ((X, L), (e, L2)) hXLL2 hEL2L
  have ⟨hXL_t, hXL_s⟩ := tm_comp_ts eci_mCoords (TM2Spec.fst _ _) inp hCrd_t hCrd_s hXLf_t hXLf_s hInpL hCoordsL hXLL2
  have ⟨hEL2_t, hEL2_s⟩ := tm_comp_ts eci_mCoords (TM2Spec.snd _ _) inp hCrd_t hCrd_s hEL2f_t hEL2f_s hInpL hCoordsL hEL2L
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hL_t, hL_s⟩ := tm_comp_ts eci_mXL (TM2Spec.snd _ _) inp hXL_t hXL_s hLf_t hLf_s hInpL hXLL2 hLL
  have ⟨hCpXL_t0, hCpXL_s0, _⟩ := tm_pair_ts eci_mCp eci_mXL inp hCp_t hCp_s hXL_t hXL_s hInpL hcpL hXLL2
  have hCpXL_t : eci_mCpXL.timeOf inp ≤ 2 * 10 ^ 4 * BT := by dsimp only [eci_mCpXL]; linarith only [hCpXL_t0, hPhpW_BT, hW_BT, h1_BT]
  have hCpXL_s : eci_mCpXL.spaceOf inp ≤ 2 * 10 ^ 4 * BS := by dsimp only [eci_mCpXL]; linarith only [hCpXL_s0, hPhpW_BS, hW_BS, h1_BS]
  have ⟨hCpNXL_t, hCpNXL_s, hCpNXL_o⟩ := tm_pair_ts eci_mCpNear eci_mXL inp hCpN_t hCpN_s hXL_t hXL_s hInpL hcpNearL hXLL2
  have ⟨hCpNArg_t0, hCpNArg_s0, _⟩ := tm_pair_ts _ eci_mEL2 inp hCpNXL_t hCpNXL_s hEL2_t hEL2_s hInpL hCpNXL_o hEL2L
  have hCpNArg_t : eci_mCpNearXLEL2.timeOf inp ≤ 6 * 10 ^ 4 * BT := by dsimp only [eci_mCpNearXLEL2]; linarith only [hCpNArg_t0, hPhpW_BT, hW_BT, h1_BT]
  have hCpNArg_s : eci_mCpNearXLEL2.spaceOf inp ≤ 6 * 10 ^ 4 * BS := by dsimp only [eci_mCpNearXLEL2]; linarith only [hCpNArg_s0, hPhpW_BS, hW_BS, h1_BS]
  have ⟨hHpArg_t0, hHpArg_s0, _⟩ := tm_pair_ts eci_mCpXL eci_mHP inp hCpXL_t hCpXL_s hHP_t hHP_s hInpL hCpXLL hHPL
  have hHpArg_t : (TM2Spec.pair eci_mCpXL eci_mHP).timeOf inp ≤ 10 ^ 5 * BT := by linarith only [hHpArg_t0, hPhpW_BT, hW_BT, h1_BT]
  have hHpArg_s : (TM2Spec.pair eci_mCpXL eci_mHP).spaceOf inp ≤ 10 ^ 5 * BS := by linarith only [hHpArg_s0, hPhpW_BS, hW_BS, h1_BS]
  -- Bound `eci_mInit`:
  have hw1 := hCw1 cp trivial; have hb1 := hCb1 cp trivial
  have hw1_t : tmCpW1.timeOf cp ≤ 2 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (show Cw1 ≤ C0 by dsimp only [C0]; omega) (by linarith only [hcpL, hW_BT, h1_BT] : (convParamsEnc cp).length + 1 ≤ 2 * BT)
    have h2 : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
    exact le_trans hw1.1 (h2 ▸ h1)
  have hw1_s : tmCpW1.spaceOf cp ≤ 2 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cw1 ≤ C0 by dsimp only [C0]; omega) (by linarith only [hcpL, hW_BS, h1_BS] : (convParamsEnc cp).length + 1 ≤ 2 * BS)
    have h2 : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
    exact le_trans hw1.2.1 (h2 ▸ h1)
  have hb1_t : tmCpB1.timeOf cp ≤ 2 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (show Cb1 ≤ C0 by dsimp only [C0]; omega) (by linarith only [hcpL, hW_BT, h1_BT] : (convParamsEnc cp).length + 1 ≤ 2 * BT)
    have h2 : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
    exact le_trans hb1.1 (h2 ▸ h1)
  have hb1_s : tmCpB1.spaceOf cp ≤ 2 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cb1 ≤ C0 by dsimp only [C0]; omega) (by linarith only [hcpL, hW_BS, h1_BS] : (convParamsEnc cp).length + 1 ≤ 2 * BS)
    have h2 : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
    exact le_trans hb1.2.1 (h2 ▸ h1)
  have ⟨hW1m_t, hW1m_s⟩ := tm_comp_ts eci_mCp tmCpW1 inp hCp_t hCp_s hw1_t hw1_s hInpL hcpL hW1L
  have ⟨hB1m_t, hB1m_s⟩ := tm_comp_ts eci_mCp tmCpB1 inp hCp_t hCp_s hb1_t hb1_s hInpL hcpL hB1L
  have ⟨hNmP_t, hNmP_s, hNmP_o⟩ := tm_pair_ts eci_mL eci_mW1 inp hL_t hL_s hW1m_t hW1m_s hInpL hLL hW1L
  have hdiv := hCdiv (L, W1) trivial; dsimp only at hdiv
  have hdiv_t : tmNatDiv.timeOf (L, W1) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc L).length + (natEnc W1).length + 1) ^ 2 ≤ (3 * W) ^ 2 :=
      Nat.pow_le_pow_left (by change (natEnc L).length + (natEnc (cpW1 cp)).length + 1 ≤ 3 * W; omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [h1, h2, hW2_BT] : ((natEnc L).length + (natEnc W1).length + 1) ^ 2 ≤ 9 * BT)
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv.1 (h4 ▸ h3)
  have hdiv_s : tmNatDiv.spaceOf (L, W1) ≤ 3 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [hLL, hW1L, hW_BS, hW_pos] : (natEnc L).length + (natEnc W1).length + 1 ≤ 3 * BS)
    have h2 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv.2.1 (h2 ▸ h1)
  have ⟨hNm_t, hNm_s⟩ := tm_comp_ts _ tmNatDiv inp hNmP_t hNmP_s hdiv_t hdiv_s hInpL hNmP_o hNumW1L
  have ⟨hZTp_t, hZTp_s, hZTp_o⟩ := tm_pair_ts eci_mNumW1 eci_mB1 inp hNm_t hNm_s hB1m_t hB1m_s hInpL hNumW1L hB1L
  have hz := hCz numW1 B1 W hW_pos hNumW1L hB1L; dsimp only at hz
  have hz_t : tmZeroTape.timeOf (numW1, B1) ≤ C0 * BT := le_trans hz.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) hZero_BT)
  have hz_s : tmZeroTape.spaceOf (numW1, B1) ≤ C0 * BS := le_trans hz.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) hZero_BS)
  have hT0L : (flatSyndromeTapeEnc (List.replicate (numW1 * B1) false)).length ≤ 4 * (B1 * numW1) + 1 :=
    flatSyndromeTapeEnc_len_le (List.length_replicate ..)
  have ⟨hT0_t, hT0_s⟩ := tm_comp_ts _ tmZeroTape inp hZTp_t hZTp_s hz_t hz_s hInpL hZTp_o hT0L
  have hNilL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 1 := by simp [listBitEnc]
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts evalIntervalInEnc (listBitEnc natEnc) [] inp hInpL hNilL
  have ⟨hTF0_t, hTF0_s, hTF0_o⟩ := tm_pair_ts eci_mT0 _ inp hT0_t hT0_s hNil_t hNil_s hInpL hT0L hNilL
  have ⟨hId_t, hId_s⟩ := tm_id_ts evalIntervalInEnc inp hInpL
  have ⟨hInit_t0, hInit_s0, _⟩ := tm_pair_ts _ (TM2Spec.id evalIntervalInEnc) inp hTF0_t hTF0_s hId_t hId_s hInpL hTF0_o hInpL
  have hInit_t : eci_mInit.timeOf inp ≤ 10 ^ 6 * (C0 * BT) := by unfold eci_mInit; linarith only [hInit_t0, hBN_BT, hPhpW_BT, hW_BT, hBT_C, h1_BT]
  have hInit_s : eci_mInit.spaceOf inp ≤ 10 ^ 6 * (C0 * BS) := by unfold eci_mInit; linarith only [hInit_s0, hBN_BS, hPhpW_BS, hW_BS, hBS_C, h1_BS]
  -- Define the 7 threaded states `st0 .. st6` and bound each stage!
  set T0 := List.replicate (numW1 * B1) false
  set r1 := stageH12IntFn 4 (T0, (cp, (X, L)))
  set r2 := stageH12BndFn 4 (r1.1, (cp, (X, L)))
  set r3 := stageH12IntFn 2 (r2.1, (cp, (X, L)))
  set r4 := stageH12BndFn 2 (r3.1, (cp, (X, L)))
  set r5 := stageH3OffFn (r4.1, (cp, (X, L)))
  set r6 := stageH3NearFn (r5.1, ((cpNear, (X, L)), (e, L2)))
  set st0 : EciState := ((T0, []), inp)
  set st1 : EciState := ((r1.1, [] ++ r1.2), inp)
  set st2 : EciState := ((r2.1, ([] ++ r1.2) ++ r2.2), inp)
  set st3 : EciState := ((r3.1, (([] ++ r1.2) ++ r2.2) ++ r3.2), inp)
  set st4 : EciState := ((r4.1, ((([] ++ r1.2) ++ r2.2) ++ r3.2) ++ r4.2), inp)
  set st5 : EciState := ((r5.1, (((([] ++ r1.2) ++ r2.2) ++ r3.2) ++ r4.2) ++ r5.2), inp)
  set st6 : EciState := ((r6.1, ((((([] ++ r1.2) ++ r2.2) ++ r3.2) ++ r4.2) ++ r5.2) ++ r6.2), inp)
  have hT0_len : T0.length = numW1 * B1 := List.length_replicate ..
  -- Invoke the 6 stage bounds lemmas:
  have hs1 := hCh1i cp X L W ρ1 ρ3 T0 (by decide) (by have := hH.hL; omega) hW100 h4L hcpL hXhiL hT0_len hH.hH1Int; dsimp only at hs1
  have hs2 := hCh1b cp X L W ρ1 ρ3 r1.1 (by decide) (by have := hH.hL; omega) hW100 h4L hcpL hXhiL hs1.2.2.1 hH.hH1Bnd; dsimp only at hs2
  have hs3 := hCh2i cp X L W ρ1 ρ3 r2.1 (by decide) (by have := hH.hL; omega) hW100 h2L hcpL hXhiL hs2.2.2.1 hH.hH2Int; dsimp only at hs3
  have hs4 := hCh2b cp X L W ρ1 ρ3 r3.1 (by decide) (by have := hH.hL; omega) hW100 h2L hcpL hXhiL hs3.2.2.1 hH.hH2Bnd; dsimp only at hs4
  have hs5 := hCh3o cp X L W ρ1 ρ3 r4.1 hH.hL hH.hL_ev hW100 hcpL hH.h2XLL_W hs4.2.2.1 hH.hH3Off; dsimp only at hs5
  have hs6 := hCh3n cpNear X L e L2 W ρ1 ρ3 r5.1 hH.hH3Near (by rw [hH.hcpNear_W1, hH.hcpNear_B1]; exact hs5.2.2.1); dsimp only at hs6
  have hr6_len : r6.1.length = numW1 * B1 := by have := hs6.2.2.1; rw [hH.hcpNear_W1, hH.hcpNear_B1] at this; exact this
  have hs7 := hChp cp X L W r6.1 hpTriples hW_pos hH.hW1 hH.hW1L hcpL hXhiL hr6_len hH.hhp_W; dsimp only at hs7
  -- Compress all 7 stage times/spaces into `≤ C0 * BT` / `≤ C0 * BS` via `hBTp` / `hBSp` (instant!):
  have hS1_t : (tmStageH12Int 4 M).timeOf (T0, (cp, (X, L))) ≤ C0 * BT :=
    le_trans hs1.1 (Nat.mul_le_mul (by dsimp only [C0]; linarith only []) hBTp.2.2.2.2.1)
  have hS1_s : (tmStageH12Int 4 M).spaceOf (T0, (cp, (X, L))) ≤ C0 * BS :=
    le_trans hs1.2.1 (Nat.mul_le_mul (by dsimp only [C0]; linarith only []) hBSp.2.2.2.1)
  have hS2_t : (tmStageH12Bnd 4 M).timeOf (r1.1, (cp, (X, L))) ≤ 2 * (C0 * BT) := by
    have h2 := Nat.mul_le_mul (show Ch1b ≤ C0 by dsimp only [C0]; linarith only []) hBTp.2.2.2.2.2.1
    have h3 : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
    exact le_trans hs2.1 (h3 ▸ h2)
  have hS2_s : (tmStageH12Bnd 4 M).spaceOf (r1.1, (cp, (X, L))) ≤ 2 * (C0 * BS) := by
    have h2 := Nat.mul_le_mul (show Ch1b ≤ C0 by dsimp only [C0]; linarith only []) hBSp.2.2.2.2.1
    have h3 : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
    exact le_trans hs2.2.1 (h3 ▸ h2)
  have hS3_t : (tmStageH12Int 2 M).timeOf (r2.1, (cp, (X, L))) ≤ C0 * BT :=
    le_trans hs3.1 (Nat.mul_le_mul (by dsimp only [C0]; linarith only []) hBTp.2.2.2.2.2.2.1)
  have hS3_s : (tmStageH12Int 2 M).spaceOf (r2.1, (cp, (X, L))) ≤ C0 * BS :=
    le_trans hs3.2.1 (Nat.mul_le_mul (by dsimp only [C0]; linarith only []) hBSp.2.2.2.2.2.1)
  have hS4_t : (tmStageH12Bnd 2 M).timeOf (r3.1, (cp, (X, L))) ≤ 2 * (C0 * BT) := by
    have h2 := Nat.mul_le_mul (show Ch2b ≤ C0 by dsimp only [C0]; linarith only []) hBTp.2.2.2.2.2.2.2.1
    have h3 : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
    exact le_trans hs4.1 (h3 ▸ h2)
  have hS4_s : (tmStageH12Bnd 2 M).spaceOf (r3.1, (cp, (X, L))) ≤ 2 * (C0 * BS) := by
    have h2 := Nat.mul_le_mul (show Ch2b ≤ C0 by dsimp only [C0]; linarith only []) hBSp.2.2.2.2.2.2.1
    have h3 : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
    exact le_trans hs4.2.1 (h3 ▸ h2)
  have hS5_t : (tmStageH3Off M).timeOf (r4.1, (cp, (X, L))) ≤ C0 * BT :=
    le_trans hs5.1 (Nat.mul_le_mul (by dsimp only [C0]; linarith only []) hBTp.2.2.2.2.2.2.2.2.1)
  have hS5_s : (tmStageH3Off M).spaceOf (r4.1, (cp, (X, L))) ≤ C0 * BS :=
    le_trans hs5.2.1 (Nat.mul_le_mul (by dsimp only [C0]; linarith only []) hBSp.2.2.2.2.2.2.2.1)
  have hS6_t : (tmStageH3Near M).timeOf (r5.1, ((cpNear, (X, L)), (e, L2))) ≤ C0 * BT := by
    rw [hH.hcpNear_W1, hH.hcpNear_B1] at hs6
    exact le_trans hs6.1 (Nat.mul_le_mul (by dsimp only [C0]; linarith only []) hBTp.2.2.2.2.2.2.2.2.2.1)
  have hS6_s : (tmStageH3Near M).spaceOf (r5.1, ((cpNear, (X, L)), (e, L2))) ≤ C0 * BS := by
    rw [hH.hcpNear_W1, hH.hcpNear_B1] at hs6
    exact le_trans hs6.2.1 (Nat.mul_le_mul (by dsimp only [C0]; linarith only []) hBSp.2.2.2.2.2.2.2.2.1)
  have hS7_t : tmStageHP.timeOf (r6.1, ((cp, (X, L)), hpTriples)) ≤ C0 * BT :=
    le_trans hs7.1 (Nat.mul_le_mul (by dsimp only [C0]; linarith only []) hBTp.2.2.2.2.2.2.2.2.2.2.1)
  have hS7_s : tmStageHP.spaceOf (r6.1, ((cp, (X, L)), hpTriples)) ≤ C0 * BS :=
    le_trans hs7.2.1 (Nat.mul_le_mul (by dsimp only [C0]; linarith only []) hBSp.2.2.2.2.2.2.2.2.2)
  -- Flag encoding lengths for `r1.2 .. r6.2` and cumulative `st0 .. st6` via `hNBp`:
  have hFn1L : (listBitEnc natEnc r1.2).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) := by
    refine le_trans hs1.2.2.2.2.2 ?_; split_ifs with hLX
    · have hle := hNBp.1; simp only [hLX, ↓reduceIte] at hle
      exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right W (Nat.mul_le_mul_right (B2 + 1) (Nat.add_le_add_right hle 1)))
    · exact Nat.zero_le _
  have hFn2L : (listBitEnc natEnc r2.2).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) :=
    le_trans hs2.2.2.2.2.2 (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right W (Nat.mul_le_mul_right (B2 + 1) (Nat.add_le_add_right hNBp.2.1 1))))
  have hFn3L : (listBitEnc natEnc r3.2).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) := by
    refine le_trans hs3.2.2.2.2.2 ?_; split_ifs with hLX
    · have hle := hNBp.2.2.1; simp only [hLX, ↓reduceIte] at hle
      exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right W (Nat.mul_le_mul_right (B2 + 1) (Nat.add_le_add_right hle 1)))
    · exact Nat.zero_le _
  have hFn4L : (listBitEnc natEnc r4.2).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) :=
    le_trans hs4.2.2.2.2.2 (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right W (Nat.mul_le_mul_right (B2 + 1) (Nat.add_le_add_right hNBp.2.2.2.1 1))))
  have hFn5L : (listBitEnc natEnc r5.2).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) := by
    refine le_trans hs5.2.2.2.2.2 ?_; split_ifs with h2LX
    · have hle := hNBp.2.2.2.2.1; simp only [h2LX, ↓reduceIte] at hle
      exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right W (Nat.mul_le_mul_right (B2 + 1) (Nat.add_le_add_right hle 1)))
    · exact Nat.zero_le _
  have hFn6L : (listBitEnc natEnc r6.2).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) := by
    have h6' := hs6.2.2.2.2.2; rw [hH.hcpNear_B2] at h6'
    exact le_trans h6' (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right W (Nat.mul_le_mul_right (B2 + 1) (Nat.add_le_add_right hNBp.2.2.2.2.2.1 1))))
  have hT_enc : ∀ (T : FlatSyndromeTape), T.length = numW1 * B1 → (flatSyndromeTapeEnc T).length ≤ 4 * (B1 * numW1) + 1 := fun T hT => by
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, hT, mul_comm numW1 B1]; omega
  have hT1L := hT_enc r1.1 hs1.2.2.1; have hT2L := hT_enc r2.1 hs2.2.2.1
  have hT3L := hT_enc r3.1 hs3.2.2.1; have hT4L := hT_enc r4.1 hs4.2.2.1
  have hT5L := hT_enc r5.1 hs5.2.2.1; have hT6L := hT_enc r6.1 hr6_len
  have hT7L := hT_enc (stageHPFn (r6.1, ((cp, (X, L)), hpTriples))) hs7.2.2
  have hF0L : (listBitEnc natEnc st0.1.2).length ≤ 100 * ((numBad + 1) * (B2 + 1) * W) := by simp [st0, listBitEnc]
  have hF1L : (listBitEnc natEnc st1.1.2).length ≤ 100 * ((numBad + 1) * (B2 + 1) * W) := by
    dsimp only [st1]; rw [listBitEnc_append_len]; simp only [listBitEnc, List.length_nil]; linarith only [hFn1L]
  have hF2L : (listBitEnc natEnc st2.1.2).length ≤ 100 * ((numBad + 1) * (B2 + 1) * W) := by
    dsimp only [st2]; rw [listBitEnc_append_len, listBitEnc_append_len]; simp only [listBitEnc, List.length_nil]; linarith only [hFn1L, hFn2L]
  have hF3L : (listBitEnc natEnc st3.1.2).length ≤ 100 * ((numBad + 1) * (B2 + 1) * W) := by
    dsimp only [st3]; repeat rw [listBitEnc_append_len]
    simp only [listBitEnc, List.length_nil]; linarith only [hFn1L, hFn2L, hFn3L]
  have hF4L : (listBitEnc natEnc st4.1.2).length ≤ 100 * ((numBad + 1) * (B2 + 1) * W) := by
    dsimp only [st4]; repeat rw [listBitEnc_append_len]
    simp only [listBitEnc, List.length_nil]; linarith only [hFn1L, hFn2L, hFn3L, hFn4L]
  have hF5L : (listBitEnc natEnc st5.1.2).length ≤ 100 * ((numBad + 1) * (B2 + 1) * W) := by
    dsimp only [st5]; repeat rw [listBitEnc_append_len]
    simp only [listBitEnc, List.length_nil]; linarith only [hFn1L, hFn2L, hFn3L, hFn4L, hFn5L]
  have hF6L : (listBitEnc natEnc st6.1.2).length ≤ 100 * ((numBad + 1) * (B2 + 1) * W) := by
    dsimp only [st6]; repeat rw [listBitEnc_append_len]
    simp only [listBitEnc, List.length_nil]; linarith only [hFn1L, hFn2L, hFn3L, hFn4L, hFn5L, hFn6L]
  have hStEnc : ∀ (st : EciState),
      (flatSyndromeTapeEnc st.1.1).length ≤ 4 * (B1 * numW1) + 1 →
      (listBitEnc natEnc st.1.2).length ≤ 100 * ((numBad + 1) * (B2 + 1) * W) →
      st.2 = inp →
      (eciStateEnc st).length ≤ 400 * BT ∧ (eciStateEnc st).length ≤ 400 * BS := fun st hT hF hI => by
    unfold eciStateEnc multiConvOutEnc; rw [pairBitEnc_length, pairBitEnc_length, hI]
    exact ⟨by linarith only [hT, hF, hInpL_T, hBN_BT, hBadW_BT, h1_BT],
           by linarith only [hT, hF, hInpL_S, hBN_BS, hBadW_BS, h1_BS]⟩
  have ⟨hSt0L_T, hSt0L_S⟩ := hStEnc st0 hT0L hF0L rfl
  have ⟨hSt1L_T, hSt1L_S⟩ := hStEnc st1 hT1L hF1L rfl
  have ⟨hSt2L_T, hSt2L_S⟩ := hStEnc st2 hT2L hF2L rfl
  have ⟨hSt3L_T, hSt3L_S⟩ := hStEnc st3 hT3L hF3L rfl
  have ⟨hSt4L_T, hSt4L_S⟩ := hStEnc st4 hT4L hF4L rfl
  have ⟨hSt5L_T, hSt5L_S⟩ := hStEnc st5 hT5L hF5L rfl
  have ⟨hSt6L_T, hSt6L_S⟩ := hStEnc st6 hT6L hF6L rfl
  -- Bound the 6 threaded stage steps via `tmThreadStage_ts`!
  have h1_4BN : 1 ≤ 4 * (B1 * numW1) + 1 := Nat.succ_pos _
  have h1_4PW : 1 ≤ 4 * (Php * W) + 64 * W :=
    le_trans hW_pos (le_trans (Nat.le_mul_of_pos_left W (by decide : 0 < 64)) (Nat.le_add_left _ _))
  have hTh1 := tmThreadStage_ts _ _ eci_mCpXL (stageH12IntFn 4) (tmStageH12Int 4 M) st0
    (4 * (B1 * numW1) + 1) (100 * ((numBad + 1) * (B2 + 1) * W)) (4 * (Php * W) + 64 * W) (10 * W)
    (4 * (B1 * numW1) + 1) (16 * ((numBad + 1) * (B2 + 1) * W))
    (2 * 10 ^ 4 * BT) (2 * 10 ^ 4 * BS) (C0 * BT) (C0 * BS)
    h1_4BN h1_4PW hT0L hF0L hInpL hCpXLL hT1L hFn1L hCpXL_t hCpXL_s hS1_t hS1_s
  have hTh2 := tmThreadStage_ts _ _ eci_mCpXL (stageH12BndFn 4) (tmStageH12Bnd 4 M) st1
    (4 * (B1 * numW1) + 1) (100 * ((numBad + 1) * (B2 + 1) * W)) (4 * (Php * W) + 64 * W) (10 * W)
    (4 * (B1 * numW1) + 1) (16 * ((numBad + 1) * (B2 + 1) * W))
    (2 * 10 ^ 4 * BT) (2 * 10 ^ 4 * BS) (2 * (C0 * BT)) (2 * (C0 * BS))
    h1_4BN h1_4PW hT1L hF1L hInpL hCpXLL hT2L hFn2L hCpXL_t hCpXL_s hS2_t hS2_s
  have hTh3 := tmThreadStage_ts _ _ eci_mCpXL (stageH12IntFn 2) (tmStageH12Int 2 M) st2
    (4 * (B1 * numW1) + 1) (100 * ((numBad + 1) * (B2 + 1) * W)) (4 * (Php * W) + 64 * W) (10 * W)
    (4 * (B1 * numW1) + 1) (16 * ((numBad + 1) * (B2 + 1) * W))
    (2 * 10 ^ 4 * BT) (2 * 10 ^ 4 * BS) (C0 * BT) (C0 * BS)
    h1_4BN h1_4PW hT2L hF2L hInpL hCpXLL hT3L hFn3L hCpXL_t hCpXL_s hS3_t hS3_s
  have hTh4 := tmThreadStage_ts _ _ eci_mCpXL (stageH12BndFn 2) (tmStageH12Bnd 2 M) st3
    (4 * (B1 * numW1) + 1) (100 * ((numBad + 1) * (B2 + 1) * W)) (4 * (Php * W) + 64 * W) (10 * W)
    (4 * (B1 * numW1) + 1) (16 * ((numBad + 1) * (B2 + 1) * W))
    (2 * 10 ^ 4 * BT) (2 * 10 ^ 4 * BS) (2 * (C0 * BT)) (2 * (C0 * BS))
    h1_4BN h1_4PW hT3L hF3L hInpL hCpXLL hT4L hFn4L hCpXL_t hCpXL_s hS4_t hS4_s
  have hTh5 := tmThreadStage_ts _ _ eci_mCpXL stageH3OffFn (tmStageH3Off M) st4
    (4 * (B1 * numW1) + 1) (100 * ((numBad + 1) * (B2 + 1) * W)) (4 * (Php * W) + 64 * W) (10 * W)
    (4 * (B1 * numW1) + 1) (16 * ((numBad + 1) * (B2 + 1) * W))
    (2 * 10 ^ 4 * BT) (2 * 10 ^ 4 * BS) (C0 * BT) (C0 * BS)
    h1_4BN h1_4PW hT4L hF4L hInpL hCpXLL hT5L hFn5L hCpXL_t hCpXL_s hS5_t hS5_s
  have hTh6 := tmThreadStage_ts _ _ eci_mCpNearXLEL2 stageH3NearFn (tmStageH3Near M) st5
    (4 * (B1 * numW1) + 1) (100 * ((numBad + 1) * (B2 + 1) * W)) (4 * (Php * W) + 64 * W) (30 * W)
    (4 * (B1 * numW1) + 1) (16 * ((numBad + 1) * (B2 + 1) * W))
    (6 * 10 ^ 4 * BT) (6 * 10 ^ 4 * BS) (C0 * BT) (C0 * BS)
    h1_4BN h1_4PW hT5L hF5L hInpL hCpNearArgL hT6L hFn6L hCpNArg_t hCpNArg_s hS6_t hS6_s
  have hS1_bt : (eci_s1 M).timeOf st0 ≤ 10 ^ 13 * (C0 * BT) ∧ (eci_s1 M).spaceOf st0 ≤ 10 ^ 13 * (C0 * BS) :=
    ⟨by unfold eci_s1; linarith only [hTh1.1, hBN_BT, hBadW_BT, hPhpW_BT, hW_BT, hBT_C, h1_BT],
     by unfold eci_s1; linarith only [hTh1.2, hBN_BS, hBadW_BS, hPhpW_BS, hW_BS, hBS_C, h1_BS]⟩
  have hS2_bt : (eci_s2 M).timeOf st1 ≤ 10 ^ 13 * (C0 * BT) ∧ (eci_s2 M).spaceOf st1 ≤ 10 ^ 13 * (C0 * BS) :=
    ⟨by unfold eci_s2; linarith only [hTh2.1, hBN_BT, hBadW_BT, hPhpW_BT, hW_BT, hBT_C, h1_BT],
     by unfold eci_s2; linarith only [hTh2.2, hBN_BS, hBadW_BS, hPhpW_BS, hW_BS, hBS_C, h1_BS]⟩
  have hS3_bt : (eci_s3 M).timeOf st2 ≤ 10 ^ 13 * (C0 * BT) ∧ (eci_s3 M).spaceOf st2 ≤ 10 ^ 13 * (C0 * BS) :=
    ⟨by unfold eci_s3; linarith only [hTh3.1, hBN_BT, hBadW_BT, hPhpW_BT, hW_BT, hBT_C, h1_BT],
     by unfold eci_s3; linarith only [hTh3.2, hBN_BS, hBadW_BS, hPhpW_BS, hW_BS, hBS_C, h1_BS]⟩
  have hS4_bt : (eci_s4 M).timeOf st3 ≤ 10 ^ 13 * (C0 * BT) ∧ (eci_s4 M).spaceOf st3 ≤ 10 ^ 13 * (C0 * BS) :=
    ⟨by unfold eci_s4; linarith only [hTh4.1, hBN_BT, hBadW_BT, hPhpW_BT, hW_BT, hBT_C, h1_BT],
     by unfold eci_s4; linarith only [hTh4.2, hBN_BS, hBadW_BS, hPhpW_BS, hW_BS, hBS_C, h1_BS]⟩
  have hS5_bt : (eci_s5 M).timeOf st4 ≤ 10 ^ 13 * (C0 * BT) ∧ (eci_s5 M).spaceOf st4 ≤ 10 ^ 13 * (C0 * BS) :=
    ⟨by unfold eci_s5; linarith only [hTh5.1, hBN_BT, hBadW_BT, hPhpW_BT, hW_BT, hBT_C, h1_BT],
     by unfold eci_s5; linarith only [hTh5.2, hBN_BS, hBadW_BS, hPhpW_BS, hW_BS, hBS_C, h1_BS]⟩
  have hS6_bt : (eci_s6 M).timeOf st5 ≤ 10 ^ 13 * (C0 * BT) ∧ (eci_s6 M).spaceOf st5 ≤ 10 ^ 13 * (C0 * BS) :=
    ⟨by unfold eci_s6; linarith only [hTh6.1, hBN_BT, hBadW_BT, hPhpW_BT, hW_BT, hBT_C, h1_BT],
     by unfold eci_s6; linarith only [hTh6.2, hBN_BS, hBadW_BS, hPhpW_BS, hW_BS, hBS_C, h1_BS]⟩
  -- Bound `eci_mFin` on `st6`:
  have hF6_len : st6.1.2.length ≤ 2 * ((numBad + 1) * (B2 + 1)) := by
    dsimp only [st6]; simp only [List.length_append, List.nil_append]
    have h6len : r6.2.length ≤ 2 * B2 * h3NearNumBad cpNear X L yI e L2 := by
      have := hs6.2.2.2.1; rw [hH.hcpNear_B2] at this; exact this
    have hsum : r1.2.length + r2.2.length + r3.2.length + r4.2.length + r5.2.length + r6.2.length ≤
        2 * B2 * numBad := by
      have h1' : r1.2.length ≤ 2 * B2 * (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0) := by
        refine le_trans hs1.2.2.2.1 ?_; by_cases h : L ≤ X <;> simp [h, B2]
      have h2' : r2.2.length ≤ 2 * B2 * mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) := hs2.2.2.2.1
      have h3' : r3.2.length ≤ 2 * B2 * (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0) := by
        refine le_trans hs3.2.2.2.1 ?_; by_cases h : L ≤ X <;> simp [h, B2]
      have h4' : r4.2.length ≤ 2 * B2 * mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) := hs4.2.2.2.1
      have h5' : r5.2.length ≤ 2 * B2 * (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) := by
        refine le_trans hs5.2.2.2.1 ?_; by_cases h : 2 * L ≤ 2 * X <;> simp [h, B2]
      have hdist : 2 * B2 * numBad ≥ 2 * B2 * (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0) +
          2 * B2 * mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) +
          2 * B2 * (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0) +
          2 * B2 * mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) +
          2 * B2 * (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) +
          2 * B2 * h3NearNumBad cpNear X L yI e L2 := by
        have hnb : (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0) +
            mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) +
            (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0) +
            mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) +
            (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) +
            h3NearNumBad cpNear X L yI e L2 ≤ numBad := hNBp.2.2.2.2.2.2
        have := Nat.mul_le_mul_left (2 * B2) hnb
        linarith only [this]
      linarith only [h1', h2', h3', h4', h5', h6len, hdist]
    have hmul : 2 * B2 * numBad ≤ 2 * ((numBad + 1) * (B2 + 1)) := by
      have h1 : B2 * numBad ≤ (numBad + 1) * (B2 + 1) := by
        rw [mul_comm B2 numBad]; exact Nat.mul_le_mul (Nat.le_succ numBad) (Nat.le_succ B2)
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h1
    linarith only [hsum, hmul]
  have hF6_mem : ∀ f ∈ st6.1.2, (natEnc f).length ≤ W := fun f hf => by
    dsimp only [st6] at hf
    rcases List.mem_append.mp hf with hf5 | h6
    · rcases List.mem_append.mp hf5 with hf4 | h5
      · rcases List.mem_append.mp hf4 with hf3 | h4
        · rcases List.mem_append.mp hf3 with hf2 | h3
          · rcases List.mem_append.mp hf2 with hf1 | h2
            · rcases List.mem_append.mp hf1 with h0 | h1
              · exact absurd h0 (List.not_mem_nil)
              · exact hs1.2.2.2.2.1 f h1
            · exact hs2.2.2.2.2.1 f h2
          · exact hs3.2.2.2.2.1 f h3
        · exact hs4.2.2.2.2.1 f h4
      · exact hs5.2.2.2.2.1 f h5
    · exact hs6.2.2.2.2.1 f h6
  have hsd := hCsd st6.1.2 W hW_pos hF6_mem; dsimp only at hsd
  have ⟨hsd_t, hsd_s, hFoutL⟩ := eci_sd_bounds st6.1.2 numBad B2 W Csd C0 BT BS
    hW_pos (by dsimp only [C0]; linarith only []) hF6_len hF6_mem hBTp.2.2.2.2.2.2.2.2.2.2.2 hBadW_BS hsd
  have hTF6L : (multiConvOutEnc st6.1).length ≤ 10 * (B1 * numW1) + 105 * ((numBad + 1) * (B2 + 1) * W) := by
    unfold multiConvOutEnc; rw [pairBitEnc_length]
    have h1_bad : 1 ≤ (numBad + 1) * (B2 + 1) * W :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hW_pos
    linarith only [hT6L, hF6L, h1_bad]
  have hFin_bt : eci_mFin.timeOf st6 ≤ 10 ^ 8 * (C0 * BT) ∧ eci_mFin.spaceOf st6 ≤ 10 ^ 8 * (C0 * BS) :=
    eci_fin_bounds st6 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BT BS C0
      hBT_C hBS_C h1_BT h1_BS
      (by linarith only [hBN_BT, hBadW_BT]) (by linarith only [hBN_BS, hBadW_BS])
      (by linarith only [hPhpW_BT, hW_BT]) (by linarith only [hPhpW_BS, hW_BS])
      (by linarith only [hBN_BT, h1_BT]) (by linarith only [hBN_BS, h1_BS])
      (by linarith only [hBadW_BT]) (by linarith only [hBadW_BS])
      (by linarith only [hPhpW_BT, hW_BT]) (by linarith only [hPhpW_BS, hW_BS])
      (by linarith only [hBN_BT, h1_BT]) (by linarith only [hBN_BS, h1_BS])
      (by linarith only [hBadW_BT]) (by linarith only [hBadW_BS])
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      hTF6L hInpL hT6L hF6L hHpArgL hT7L hFoutL hSt6L_T hSt6L_S
      hHpArg_t hHpArg_s hS7_t hS7_s hsd_t hsd_s
  set outFinal : EvalIntervalOut := (stageHPFn (r6.1, ((cp, (X, L)), hpTriples)), sortDedupNat st6.1.2)
  have hOutEq : outFinal = evalCompressedIntervalFn inp := by
    unfold evalCompressedIntervalFn merge6FlagsFn
    change (stageHPFn (r6.1, ((cp, (X, L)), hpTriples)), sortDedupNat (((((([] ++ r1.2) ++ r2.2) ++ r3.2) ++ r4.2) ++ r5.2) ++ r6.2)) =
      (stageHPFn (r6.1, ((cp, (X, L)), hpTriples)), sortDedupNat (((((r1.2 ++ r2.2) ++ r3.2) ++ r4.2) ++ r5.2) ++ r6.2))
    rw [List.nil_append]
  have hOutFinal_T' : (evalIntervalOutEnc outFinal).length ≤ 50 * BT := by
    unfold evalIntervalOutEnc multiConvOutEnc; rw [pairBitEnc_length]
    dsimp only [outFinal]; linarith only [hT7L, hFoutL, hBN_BT, hBadW_BT, h1_BT]
  have hOutFinal_S' : (evalIntervalOutEnc outFinal).length ≤ 50 * BS := by
    unfold evalIntervalOutEnc multiConvOutEnc; rw [pairBitEnc_length]
    dsimp only [outFinal]; linarith only [hT7L, hFoutL, hBN_BS, hBadW_BS, h1_BS]
  have hOutFinal_T : (evalIntervalOutEnc (evalCompressedIntervalFn inp)).length ≤ 50 * BT := hOutEq ▸ hOutFinal_T'
  have hOutFinal_S : (evalIntervalOutEnc (evalCompressedIntervalFn inp)).length ≤ 50 * BS := hOutEq ▸ hOutFinal_S'
  -- Chain all 8 stages via ONE call to abstract `tm_chain7_ts`:
  have ⟨hAll_t, hAll_s⟩ := tm_chain7_ts eci_mInit (eci_s1 M) (eci_s2 M) (eci_s3 M) (eci_s4 M) (eci_s5 M) (eci_s6 M) eci_mFin
    (x := inp) (s0 := st0) (s1 := st1) (s2 := st2) (s3 := st3) (s4 := st4) (s5 := st5) (s6 := st6) (z := outFinal)
    rfl rfl rfl rfl rfl rfl rfl rfl
    (LT := 400 * BT) (LS := 400 * BS) (by linarith only [h1_BT]) (by linarith only [h1_BS])
    (T := 10 ^ 13 * (C0 * BT)) (S := 10 ^ 13 * (C0 * BS))
    (by linarith only [hInit_t, hBT_C, h1_BT]) (by linarith only [hInit_s, hBS_C, h1_BS])
    hS1_bt.1 hS1_bt.2 hS2_bt.1 hS2_bt.2 hS3_bt.1 hS3_bt.2 hS4_bt.1 hS4_bt.2 hS5_bt.1 hS5_bt.2 hS6_bt.1 hS6_bt.2
    (by linarith only [hFin_bt.1, hBT_C, h1_BT]) (by linarith only [hFin_bt.2, hBS_C, h1_BS])
    (by linarith only [hInpL_T]) hSt0L_T hSt1L_T hSt2L_T hSt3L_T hSt4L_T hSt5L_T hSt6L_T (by linarith only [hOutFinal_T'])
    (by linarith only [hInpL_S]) hSt0L_S hSt1L_S hSt2L_S hSt3L_S hSt4L_S hSt5L_S hSt6L_S (by linarith only [hOutFinal_S'])
  have hEqT := tmEvalCompressedInterval_timeOf_eq M inp
  have hEqS := tmEvalCompressedInterval_spaceOf_eq M inp
  have hmT : 10 ^ 16 * C0 * BT = 10 ^ 16 * (C0 * BT) := by ring
  have hmS : 10 ^ 16 * C0 * BS = 10 ^ 16 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutFinal_T, hOutFinal_S⟩
  · rw [hEqT]; linarith only [hAll_t, hBT_C, h1_BT, hmT]
  · rw [hEqS]; linarith only [hAll_s, hBS_C, h1_BS, hmS]

/-- **Master Time & Working-Space Theorem (Remark 4 — Arbitrary Aligned Interval `[X, X + L)`):**
Proves flat time and working-space bounds for `tmEvalCompressedInterval M` matching Paper Eqs.
(4.13)–(4.16) (with every stage executing strictly once via linear state threading). -/
theorem tmEvalCompressedInterval_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp cpNear : ConvParams) (X L e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ),
      EvalIntervalSizeHyp cp cpNear X L e L2 W ρ1 ρ3 hpTriples →
      let inp : EvalIntervalIn := (((cp, cpNear), ((X, L), (e, L2))), hpTriples)
      (tmEvalCompressedInterval M).timeOf inp ≤ C * evalIntervalBT M cp cpNear X L e L2 W ρ1 ρ3 hpTriples ∧
      (tmEvalCompressedInterval M).spaceOf inp ≤ C * evalIntervalBS M cp cpNear X L e L2 W ρ1 ρ3 hpTriples := by
  obtain ⟨C, hC⟩ := tmEvalCompressedInterval_bounds_full M
  exact ⟨C, fun cp cpNear X L e L2 W ρ1 ρ3 hpTriples hH =>
    ⟨(hC cp cpNear X L e L2 W ρ1 ρ3 hpTriples hH).1,
     (hC cp cpNear X L e L2 W ρ1 ρ3 hpTriples hH).2.1⟩⟩

/-- **Headline Time Bound (Remark 4 — Arbitrary Aligned Interval `[X, X + L)`):** -/
theorem tmEvalCompressedInterval_timeOf_le
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp cpNear : ConvParams) (X L e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ),
      EvalIntervalSizeHyp cp cpNear X L e L2 W ρ1 ρ3 hpTriples →
      (tmEvalCompressedInterval M).timeOf (((cp, cpNear), ((X, L), (e, L2))), hpTriples) ≤
        C * evalIntervalBT M cp cpNear X L e L2 W ρ1 ρ3 hpTriples := by
  obtain ⟨C, hC⟩ := tmEvalCompressedInterval_bounds M
  exact ⟨C, fun cp cpNear X L e L2 W ρ1 ρ3 hpTriples hH => (hC cp cpNear X L e L2 W ρ1 ρ3 hpTriples hH).1⟩

/-- **Headline Working-Space Bound (Remark 4 — Arbitrary Aligned Interval `[X, X + L)`):** -/
theorem tmEvalCompressedInterval_spaceOf_le
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp cpNear : ConvParams) (X L e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ),
      EvalIntervalSizeHyp cp cpNear X L e L2 W ρ1 ρ3 hpTriples →
      (tmEvalCompressedInterval M).spaceOf (((cp, cpNear), ((X, L), (e, L2))), hpTriples) ≤
        C * evalIntervalBS M cp cpNear X L e L2 W ρ1 ρ3 hpTriples := by
  obtain ⟨C, hC⟩ := tmEvalCompressedInterval_bounds M
  exact ⟨C, fun cp cpNear X L e L2 W ρ1 ρ3 hpTriples hH => (hC cp cpNear X L e L2 W ρ1 ρ3 hpTriples hH).2⟩

/-- **Master Time & Working-Space Theorem (Proposition 1 — Segment `S_s = [s L₁, (s + 1) L₁)`):** -/
theorem tmEvalCompressedSegment_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp cpNear : ConvParams) (s L1 e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ),
      EvalIntervalSizeHyp cp cpNear (s * L1) L1 e L2 W ρ1 ρ3 hpTriples →
      (natEnc s).length ≤ W →
      let inp : EvalSegmentIn := (((cp, cpNear), ((s, L1), (e, L2))), hpTriples)
      (tmEvalCompressedSegment M).timeOf inp ≤ C * evalIntervalBT M cp cpNear (s * L1) L1 e L2 W ρ1 ρ3 hpTriples ∧
      (tmEvalCompressedSegment M).spaceOf inp ≤ C * evalIntervalBS M cp cpNear (s * L1) L1 e L2 W ρ1 ρ3 hpTriples := by
  obtain ⟨Cint, hCint⟩ := tmEvalCompressedInterval_bounds_full M
  set C0 := Cint + 1
  refine ⟨10 ^ 7 * C0, fun cp cpNear s L1 e L2 W ρ1 ρ3 hpTriples hH hsL => ?_⟩
  dsimp only
  set inp : EvalSegmentIn := (((cp, cpNear), ((s, L1), (e, L2))), hpTriples)
  set inp' : EvalIntervalIn := (((cp, cpNear), ((s * L1, L1), (e, L2))), hpTriples)
  set BT := evalIntervalBT M cp cpNear (s * L1) L1 e L2 W ρ1 ρ3 hpTriples
  set BS := evalIntervalBS M cp cpNear (s * L1) L1 e L2 W ρ1 ρ3 hpTriples
  have hW100 : 100 ≤ W := hH.hW; have hW_pos : 1 ≤ W := by omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  set Php := hpTriples.length + 1
  have hW_BT : W ≤ BT := by
    have h1 : W ≤ (cpB1 cp + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
    dsimp only [BT]; unfold evalIntervalBT; dsimp only; omega
  have hW_BS : W ≤ BS := by
    have h1 : W ≤ (cpB1 cp + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
    dsimp only [BS]; unfold evalIntervalBS; dsimp only; omega
  have h1_BT : 1 ≤ BT := le_trans hW_pos hW_BT; have h1_BS : 1 ≤ BS := le_trans hW_pos hW_BS
  have hTm8_BT : mulTimeBound M (8 * W) ≤ BT := by
    have h1 : mulTimeBound M (8 * W) ≤ (Nat.sqrt (s * L1 + L1) + (s * L1) / L1 + 1) * (mulTimeBound M (8 * W) + W) :=
      le_trans (Nat.le_add_right _ W) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [BT]; unfold evalIntervalBT; dsimp only; omega
  have hSm8_BS : mulTimeBound M (8 * W) * maxPushCount M.tm ≤ BS := by
    dsimp only [BS]; unfold evalIntervalBS; dsimp only; omega
  have hPhpW_BT : Php * W ≤ BT := by
    have h1 : W ≤ (cpB1 cp + 1) * W ^ 3 + W * (Nat.log 2 Php + 2) :=
      le_trans (Nat.le_mul_of_pos_right W (by omega : 0 < Nat.log 2 Php + 2)) (Nat.le_add_left _ _)
    have h2 : Php * W ≤ Php * ((cpB1 cp + 1) * W ^ 3 + W * (Nat.log 2 Php + 2)) := Nat.mul_le_mul_left Php h1
    dsimp only [BT]; unfold evalIntervalBT; dsimp only [Php] at h2 ⊢; omega
  have hPhpW_BS : Php * W ≤ BS := by
    have h1 : Php * W ≤ Php * (cpB1 cp + W) := Nat.mul_le_mul_left Php (Nat.le_add_left W _)
    dsimp only [BS]; unfold evalIntervalBS; dsimp only [Php] at h1 ⊢; omega
  have hcpL := hH.hcp_W; have hcpNearL := hH.hcpNear_W
  have hXL : (natEnc (s * L1)).length ≤ W := le_trans (natEnc_length_mono (by omega : s * L1 ≤ 2 * (s * L1) + 2 * L1)) hH.h2XLL_W
  have hL1L : (natEnc L1).length ≤ W := le_trans (natEnc_length_mono (by omega : L1 ≤ 2 * (s * L1) + 2 * L1)) hH.h2XLL_W
  have heL := hH.hH3Near.he_W; have hL2L := hH.hH3Near.hL2_W
  have hCpsL : (pairBitEnc convParamsEnc convParamsEnc (cp, cpNear)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hsL1L : (nat2Enc (s, L1)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hXL1L : (nat2Enc (s * L1, L1)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hEL2L : (nat2Enc (e, L2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hCrdL : (pairBitEnc nat2Enc nat2Enc ((s, L1), (e, L2))).length ≤ 17 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hCrd'L : (pairBitEnc nat2Enc nat2Enc ((s * L1, L1), (e, L2))).length ≤ 17 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hMetaL : (pairBitEnc (pairBitEnc convParamsEnc convParamsEnc) (pairBitEnc nat2Enc nat2Enc) ((cp, cpNear), ((s, L1), (e, L2)))).length ≤ 30 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hMeta'L : (pairBitEnc (pairBitEnc convParamsEnc convParamsEnc) (pairBitEnc nat2Enc nat2Enc) ((cp, cpNear), ((s * L1, L1), (e, L2)))).length ≤ 30 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hHPL : (listBitEnc natEnc hpTriples).length ≤ 4 * (Php * W) := by
    have h1 := listBitEnc_natEnc_length_le hW_pos hH.hhp_W
    have h2 : hpTriples.length * W ≤ Php * W := Nat.mul_le_mul_right W (Nat.le_succ _)
    omega
  have hInL : (evalSegmentInEnc inp).length ≤ 4 * (Php * W) + 64 * W := by
    dsimp only [evalSegmentInEnc, evalIntervalInEnc, inp]; rw [pairBitEnc_length]; dsimp only; omega
  have hIn'L : (evalIntervalInEnc inp').length ≤ 4 * (Php * W) + 64 * W := by
    dsimp only [evalIntervalInEnc, inp']; rw [pairBitEnc_length]; dsimp only; omega
  have hint := hCint cp cpNear (s * L1) L1 e L2 W ρ1 ρ3 hpTriples hH; dsimp only at hint
  have hInt_t : (tmEvalCompressedInterval M).timeOf inp' ≤ C0 * BT := le_trans hint.1 (Nat.mul_le_mul_right BT (by dsimp only [C0]; omega))
  have hInt_s : (tmEvalCompressedInterval M).spaceOf inp' ≤ C0 * BS := le_trans hint.2.1 (Nat.mul_le_mul_right BS (by dsimp only [C0]; omega))
  have hOutL_T : (evalIntervalOutEnc (evalCompressedIntervalFn inp')).length ≤ 50 * BT := hint.2.2.1
  have hOutL_S : (evalIntervalOutEnc (evalCompressedIntervalFn inp')).length ≤ 50 * BS := hint.2.2.2
  have hmul := tmNatMul_bounds_simple M s L1 W hW_pos hsL hL1L
  have hmul_t : (tmNatMul M).timeOf (s, L1) ≤ 200 * (mulTimeBound M (8 * W) + W) := by
    have := mulTimeBound_mono M (by omega : 2 * W ≤ 8 * W); linarith only [hmul.1, this]
  have hmul_s : (tmNatMul M).spaceOf (s, L1) ≤ 200 * (mulTimeBound M (8 * W) * maxPushCount M.tm + W) := by
    have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (by omega : 2 * W ≤ 8 * W)); linarith only [hmul.2, this]
  have ⟨hMeta_t, hMeta_s⟩ := tm_fst_ts _ (listBitEnc natEnc) inp hMetaL hHPL
  have ⟨hHP_t, hHP_s⟩ := tm_snd_ts _ (listBitEnc natEnc) inp hMetaL hHPL
  have ⟨hCpsf_t, hCpsf_s⟩ := tm_fst_ts _ (pairBitEnc nat2Enc nat2Enc) inp.1 hCpsL hCrdL
  have ⟨hCrdf_t, hCrdf_s⟩ := tm_snd_ts _ (pairBitEnc nat2Enc nat2Enc) inp.1 hCpsL hCrdL
  have ⟨hCps_t, hCps_s⟩ := tm_comp_ts eci_mMeta (TM2Spec.fst _ _) inp hMeta_t hMeta_s hCpsf_t hCpsf_s hInL hMetaL hCpsL
  have ⟨hCrd_t, hCrd_s⟩ := tm_comp_ts eci_mMeta (TM2Spec.snd _ _) inp hMeta_t hMeta_s hCrdf_t hCrdf_s hInL hMetaL hCrdL
  have ⟨hXLf_t, hXLf_s⟩ := tm_fst_ts nat2Enc nat2Enc ((s, L1), (e, L2)) hsL1L hEL2L
  have ⟨hEL2f_t, hEL2f_s⟩ := tm_snd_ts nat2Enc nat2Enc ((s, L1), (e, L2)) hsL1L hEL2L
  have ⟨hXL_t, hXL_s⟩ := tm_comp_ts eci_mCoords (TM2Spec.fst _ _) inp hCrd_t hCrd_s hXLf_t hXLf_s hInL hCrdL hsL1L
  have ⟨hEL2_t, hEL2_s⟩ := tm_comp_ts eci_mCoords (TM2Spec.snd _ _) inp hCrd_t hCrd_s hEL2f_t hEL2f_s hInL hCrdL hEL2L
  have ⟨hSf_t, hSf_s⟩ := tm_fst_ts natEnc natEnc (s, L1) hsL hL1L
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc (s, L1) hsL hL1L
  have ⟨hS_t, hS_s⟩ := tm_comp_ts eci_mXL (TM2Spec.fst _ _) inp hXL_t hXL_s hSf_t hSf_s hInL hsL1L hsL
  have ⟨hL_t, hL_s⟩ := tm_comp_ts eci_mXL (TM2Spec.snd _ _) inp hXL_t hXL_s hLf_t hLf_s hInL hsL1L hL1L
  have ⟨hXp_t, hXp_s, hXp_o⟩ := tm_pair_ts ecs_mS eci_mL inp hS_t hS_s hL_t hL_s hInL hsL hL1L
  have ⟨hX_t, hX_s⟩ := tm_comp_ts _ (tmNatMul M) inp hXp_t hXp_s hmul_t hmul_s hInL hXp_o hXL
  have ⟨hXL'_t, hXL'_s, hXL'_o⟩ := tm_pair_ts (ecs_mX M) eci_mL inp hX_t hX_s hL_t hL_s hInL hXL hL1L
  have ⟨hCrd'_t, hCrd'_s, hCrd'_o⟩ := tm_pair_ts _ eci_mEL2 inp hXL'_t hXL'_s hEL2_t hEL2_s hInL hXL'_o hEL2L
  have ⟨hMet'_t, hMet'_s, hMet'_o⟩ := tm_pair_ts eci_mCps _ inp hCps_t hCps_s hCrd'_t hCrd'_s hInL hCpsL hCrd'_o
  have ⟨hMap_t0, hMap_s0, _⟩ := tm_pair_ts _ eci_mHP inp hMet'_t hMet'_s hHP_t hHP_s hInL hMet'_o hHPL
  have hMap_t : (ecs_mMap M).timeOf inp ≤ 10 ^ 6 * (C0 * BT) := by dsimp only [ecs_mMap]; linarith only [hMap_t0, hTm8_BT, hPhpW_BT, hW_BT, hBT_C, h1_BT]
  have hMap_s : (ecs_mMap M).spaceOf inp ≤ 10 ^ 6 * (C0 * BS) := by dsimp only [ecs_mMap]; linarith only [hMap_s0, hSm8_BS, hPhpW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hAll_t, _⟩ := tm_comp_ts (ecs_mMap M) (tmEvalCompressedInterval M) inp hMap_t hMap_s hInt_t hInt_s hInL hIn'L hOutL_T
  have ⟨_, hAll_s⟩ := tm_comp_ts (ecs_mMap M) (tmEvalCompressedInterval M) inp hMap_t hMap_s hInt_t hInt_s hInL hIn'L hOutL_S
  have hEqT : (tmEvalCompressedSegment M).timeOf inp = (TM2Spec.comp (ecs_mMap M) (tmEvalCompressedInterval M)).timeOf inp := by
    unfold tmEvalCompressedSegment; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : (tmEvalCompressedSegment M).spaceOf inp = (TM2Spec.comp (ecs_mMap M) (tmEvalCompressedInterval M)).spaceOf inp := by
    unfold tmEvalCompressedSegment; exact tmSpecCongr_spaceOf _ _ inp
  have hmT : 10 ^ 7 * C0 * BT = 10 ^ 7 * (C0 * BT) := by ring
  have hmS : 10 ^ 7 * C0 * BS = 10 ^ 7 * (C0 * BS) := by ring
  refine ⟨?_, ?_⟩
  · rw [hEqT]; linarith only [hAll_t, hPhpW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · rw [hEqS]; linarith only [hAll_s, hPhpW_BS, hW_BS, hBS_C, h1_BS, hmS]

/-- **Headline Time Bound (Proposition 1 — Segment `S_s = [s L₁, (s + 1) L₁)`):** -/
theorem tmEvalCompressedSegment_timeOf_le
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp cpNear : ConvParams) (s L1 e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ),
      EvalIntervalSizeHyp cp cpNear (s * L1) L1 e L2 W ρ1 ρ3 hpTriples →
      (natEnc s).length ≤ W →
      (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, L1), (e, L2))), hpTriples) ≤
        C * evalIntervalBT M cp cpNear (s * L1) L1 e L2 W ρ1 ρ3 hpTriples := by
  obtain ⟨C, hC⟩ := tmEvalCompressedSegment_bounds M
  exact ⟨C, fun cp cpNear s L1 e L2 W ρ1 ρ3 hpTriples hH hsL => (hC cp cpNear s L1 e L2 W ρ1 ρ3 hpTriples hH hsL).1⟩

/-- **Headline Working-Space Bound (Proposition 1 — Segment `S_s = [s L₁, (s + 1) L₁)`):** -/
theorem tmEvalCompressedSegment_spaceOf_le
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp cpNear : ConvParams) (s L1 e L2 W ρ1 ρ3 : ℕ) (hpTriples : List ℕ),
      EvalIntervalSizeHyp cp cpNear (s * L1) L1 e L2 W ρ1 ρ3 hpTriples →
      (natEnc s).length ≤ W →
      (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((s, L1), (e, L2))), hpTriples) ≤
        C * evalIntervalBS M cp cpNear (s * L1) L1 e L2 W ρ1 ρ3 hpTriples := by
  obtain ⟨C, hC⟩ := tmEvalCompressedSegment_bounds M
  exact ⟨C, fun cp cpNear s L1 e L2 W ρ1 ρ3 hpTriples hH hsL => (hC cp cpNear s L1 e L2 W ρ1 ρ3 hpTriples hH hsL).2⟩

end PrimeFinTM2.TM2.CompressedConvolution

