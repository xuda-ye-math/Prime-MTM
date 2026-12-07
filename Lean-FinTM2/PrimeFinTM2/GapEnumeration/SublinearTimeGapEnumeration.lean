import PrimeFinTM2.GapEnumeration.MachineAsymptoticTimeAndSpace
import PrimeFinTM2.StackMachine.StrictInputOutput

/-!
# Theorem 2 on `Turing.FinTM2`

Proves the reduction to a sub-`n log n` multiplier

```lean
theorem sublinearTimeGapEnumeration_of_multiplier : PrimeFinTM2.Model.SublinearTimeGapEnumerationOfMultiplier
```

proving Theorem 2 (`thm:gap`, Eq. (2.2)) of `Paper/main.tex` on Mathlib's deterministic
multi-stack Turing machine model `Turing.FinTM2`:

Given any `κ > 0` and any `FinTM2` integer multiplier running in time `O(n (log n)^{1 - κ})`, there
exists a `FinTM2` with the strict input and output discipline (`TM2IODiscipline`) that, given `N` in
binary, outputs the ascending gap-encoded prime stream `(2, p₂ - p₁, p₃ - p₂, …)`
(`encodeNatList (primeGapsUpTo N)`) with worst-case cost, for every `ε > 0`:
- time `O(N · exp(-(log 2 - ε) · log log N / log log log N))` bit operations, and
- space `O(N · log log N / log N)` bits, which bounds the total size of all stacks, input and
  output included, at every step.
-/

open Turing Computability StateTransition Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.PrimeCounting

namespace PrimeFinTM2.TM2.Main

/-- Converts any `TM2Spec ea eb f` with worst-case input-length time and total-space bounds
into a genuine `PrimeFinTM2.Model.TM2ComputableInTimeSpace ea eb f`. -/
noncomputable def tm2SpecToComputableInTimeSpace
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2Spec ea eb f) (time space : ℕ → ℕ)
    (hT : ∀ a, M.timeOf a ≤ time (ea a).length)
    (hS : ∀ a, M.spaceOf a ≤ space (ea a).length) :
    TM2ComputableInTimeSpace ea eb f where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := time
  space := space
  outputsFun a := by
    letI := M.tm.kDecidableEq
    letI := M.tm.kFin
    let h := Classical.choose (M.runs a)
    have hsp := Classical.choose_spec (M.runs a)
    refine ⟨⟨⟨h.steps, h.evals_in_steps⟩, le_trans h.steps_le_m (hT a)⟩, fun i hi c hc => ?_⟩
    have hws : workSpaceCfg M.tm c ≤ totalSubSpace M.tm c.stk :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact le_trans hws (le_trans (hsp i hi c hc) (hS a))

/-- Full `FinTM2` specification for Theorem 2 emitting the exact `encodeNatList (primeGapsUpTo N)`
tape over `Option Bool` from the binary input `encodingNatBool.encode N`. -/
noncomputable def tmTheorem2Output (M : MulSpec) :
    TM2Spec encodingNatBool.encode encodeNatList primeGapsUpTo :=
  let raw : TM2Spec natEnc _root_.id (fun N => encodeNatList (primeGapsUpTo N)) :=
    TM2Spec.comp (tmTheorem2Gaps M) tmEncodeNatListChunk
  { tm := raw.tm
    inputAlphabet := raw.inputAlphabet
    outputAlphabet := raw.outputAlphabet
    timeOf := raw.timeOf
    spaceOf := raw.spaceOf
    runs := raw.runs }

private lemma natEnc_add_const_isBigO_thm2Space (C : ℕ) :
    (fun N : ℕ => (((natEnc N).length + C : ℕ) : ℝ)) =O[atTop] thm2SpaceTarget := by
  have hSub := isBigO_N_rpow_polyLog_div_logSq (α := 1 / 4) (β := 2) (by norm_num)
  have hDiv : (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) =O[atTop] thm2SpaceTarget := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N _ hl1 hl2
    dsimp only [thm2SpaceTarget]
    have hl1_pos : 0 < log1 (N : ℝ) := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    have h1 : (N : ℝ) / (log1 (N : ℝ)) ^ 2 ≤ (N : ℝ) / log1 (N : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) hl1_pos (by nlinarith)
    have h2 : (N : ℝ) / log1 (N : ℝ) ≤ (N : ℝ) * log2 (N : ℝ) / log1 (N : ℝ) := by
      have := le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg N) hl1_pos.le) (by linarith : (1 : ℝ) ≤ log2 (N : ℝ))
      linarith [show (N : ℝ) / log1 (N : ℝ) * log2 (N : ℝ) = (N : ℝ) * log2 (N : ℝ) / log1 (N : ℝ) by ring]
    linarith
  refine IsBigO.trans (IsBigO.trans (IsBigO.of_bound ((C : ℝ) + 10) ?_) hSub) hDiv
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N hN hl1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN14 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
  have hL : ((natEnc N).length : ℝ) ≤ 4 * log1 (N : ℝ) := by
    have h1 := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega : 1 ≤ N)
    have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : log1 (N : ℝ) / Real.log 2 ≤ 2 * log1 (N : ℝ) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    dsimp only [log1] at hdiv hl1 ⊢
    linarith
  have hB : log1 (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (log1 (N : ℝ)) ^ 2 := by
    have h1 : log1 (N : ℝ) ≤ (log1 (N : ℝ)) ^ 2 := by nlinarith
    exact le_trans h1 (le_mul_of_one_le_left (sq_nonneg _) hN14)
  have hB1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (log1 (N : ℝ)) ^ 2 := le_trans (by linarith) hB
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) C]

private lemma thm2SpaceTarget_isBigO_thm2TimeTarget {ε : ℝ} (hε : 0 < ε) :
    thm2SpaceTarget =O[atTop] thm2TimeTarget ε := by
  have h1 := isBigO_N_div_polyLog_gapTime (a := 1) (b := 1) (by norm_num) hε
  refine IsBigO.trans ?_ h1
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N _ _ _
  dsimp only [thm2SpaceTarget]
  rw [Real.rpow_one, Real.rpow_one, one_mul]

private lemma encodeNatList_primeGapsUpTo_isBigO_thm2Space :
    (fun N : ℕ => ((encodeNatList (primeGapsUpTo N)).length : ℝ)) =O[atTop] thm2SpaceTarget := by
  obtain ⟨c0, hc0, h0⟩ := PrimeFinTM2.NumberTheory.encodeNatList_primeGapsUpTo_upper_bound
  refine IsBigO.of_bound c0 ?_
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N hN hl1 hl2
  have h1 := h0 N (by omega)
  dsimp only [thm2SpaceTarget, log1, log2] at hl1 hl2 ⊢
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hrew : c0 * ((N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) =
      c0 * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by ring
  linarith only [h1, hrew]

/-- Pointwise time complexity of `tmTheorem2Output M`: `O(thm2TimeTarget ε)` for every `ε > 0`. -/
theorem tmTheorem2Output_time_isBigO {κ : ℝ} (hκ : 0 < κ) {M : MulSpec}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => ((tmTheorem2Output M).timeOf N : ℝ)) =O[atTop] thm2TimeTarget ε := by
  have hGaps := tmTheorem2Gaps_time_isBigO hκ hM hε
  have hSpT := thm2SpaceTarget_isBigO_thm2TimeTarget hε
  have hEnc := encodeNatList_primeGapsUpTo_isBigO_thm2Space.trans hSpT
  have hNat := (natEnc_add_const_isBigO_thm2Space 30).trans hSpT
  have hSum : (fun N : ℕ => ((tmTheorem2Gaps M).timeOf N : ℝ) +
      ((encodeNatList (primeGapsUpTo N)).length : ℝ) +
      (((natEnc N).length + 30 : ℕ) : ℝ)) =O[atTop] thm2TimeTarget ε :=
    (hGaps.add hEnc).add hNat
  refine IsBigO.trans (IsBigO.of_bound 30 ?_) hSum
  filter_upwards with N
  have hcomp : (tmTheorem2Output M).timeOf N =
      2 * (tmTheorem2Gaps M).timeOf N + 2 * tmEncodeNatListChunk.timeOf (primeGapsUpTo N) +
      4 * (natEnc N).length + 4 * (listBitEnc natEnc (primeGapsUpTo N)).length +
      4 * (encodeNatList (primeGapsUpTo N)).length + 18 :=
    tm2Spec_comp_timeOf (tmTheorem2Gaps M) tmEncodeNatListChunk N
  have hch := tmEncodeNatListChunk_timeOf_le (primeGapsUpTo N)
  have h2 := listBitEnc_natEnc_length_eq_two_mul_encodeNatList (primeGapsUpTo N)
  have hle : (tmTheorem2Output M).timeOf N ≤
      30 * ((tmTheorem2Gaps M).timeOf N + (encodeNatList (primeGapsUpTo N)).length +
        ((natEnc N).length + 30)) := by omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by apply_rules [add_nonneg, Nat.cast_nonneg])]
  have hc := Nat.cast_le (α := ℝ).mpr hle
  push_cast at hc ⊢; exact hc

/-- Pointwise working-space complexity of `tmTheorem2Output M`: `O(thm2SpaceTarget)`. -/
theorem tmTheorem2Output_space_isBigO {κ : ℝ} (hκ : 0 < κ) {M : MulSpec}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((tmTheorem2Output M).spaceOf N : ℝ)) =O[atTop] thm2SpaceTarget := by
  have hGaps := tmTheorem2Gaps_space_isBigO hκ hM
  have hEnc := encodeNatList_primeGapsUpTo_isBigO_thm2Space
  have hNat := natEnc_add_const_isBigO_thm2Space 10
  have hSum : (fun N : ℕ => ((tmTheorem2Gaps M).spaceOf N : ℝ) +
      ((encodeNatList (primeGapsUpTo N)).length : ℝ) +
      (((natEnc N).length + 10 : ℕ) : ℝ)) =O[atTop] thm2SpaceTarget :=
    (hGaps.add hEnc).add hNat
  refine IsBigO.trans (IsBigO.of_bound 20 ?_) hSum
  filter_upwards with N
  have hcomp : (tmTheorem2Output M).spaceOf N ≤
      (tmTheorem2Gaps M).spaceOf N + tmEncodeNatListChunk.spaceOf (primeGapsUpTo N) +
      2 * (natEnc N).length + (listBitEnc natEnc (primeGapsUpTo N)).length +
      2 * (encodeNatList (primeGapsUpTo N)).length + 1 :=
    tm2Spec_comp_spaceOf_le (tmTheorem2Gaps M) tmEncodeNatListChunk N
  have hch := tmEncodeNatListChunk_spaceOf_le (primeGapsUpTo N)
  have h2 := listBitEnc_natEnc_length_eq_two_mul_encodeNatList (primeGapsUpTo N)
  have hle : (tmTheorem2Output M).spaceOf N ≤
      20 * ((tmTheorem2Gaps M).spaceOf N + (encodeNatList (primeGapsUpTo N)).length +
        ((natEnc N).length + 10)) := by omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by apply_rules [add_nonneg, Nat.cast_nonneg])]
  have hc := Nat.cast_le (α := ℝ).mpr hle
  push_cast at hc ⊢; exact hc

/-- **Theorem 2 on `Turing.FinTM2` (parametric in `SubNLogNMul`):**
if there exist `κ > 0` and a `FinTM2` integer multiplier running in time `O(n (log n)^{1 - κ})`,
then there exists a `FinTM2` with the strict input and output discipline (`TM2IODiscipline`) that,
given `N` in binary, outputs the ascending gap-encoded prime stream `(2, p₂ - p₁, p₃ - p₂, …)`
for all primes `p ≤ N` with worst-case cost, for every `ε > 0`: time
`O(N · exp(-(log 2 - ε) · log log N / log log log N))` bit operations and space
`O(N · log log N / log N)` bits. The space bounds the total size of all stacks at every step
(including `k₀` and `k₁`). -/
theorem sublinearTimeGapEnumeration_of_multiplier : PrimeFinTM2.Model.SublinearTimeGapEnumerationOfMultiplier := by
  rintro ⟨κ, hκ, hMul⟩
  obtain ⟨M, hM⟩ := mulInTime_gives_mulTimeBound hκ hMul
  let rawT : ℕ → ℕ := fun N =>
    2 * (tmTheorem2Output M).timeOf N + 4 * (encodingNatBool.encode N).length +
      4 * (encodeNatList (primeGapsUpTo N)).length + 12
  let rawS : ℕ → ℕ := fun N =>
    max ((tmTheorem2Output M).spaceOf N)
      (max (encodingNatBool.encode N).length (encodeNatList (primeGapsUpTo N)).length) + 1 +
      (encodingNatBool.encode N).length + (encodeNatList (primeGapsUpTo N)).length
  let time : ℕ → ℕ := fun k => (Finset.range (2 ^ k)).sup rawT
  let space : ℕ → ℕ := fun k => (Finset.range (2 ^ k)).sup rawS
  have hMem : ∀ N : ℕ, N ∈ Finset.range (2 ^ (encodingNatBool.encode N).length) := fun N =>
    Finset.mem_range.mpr (TapeSubroutines.lt_two_pow_natEnc_length N)
  let res := tm2SpecToStrictIOComputable (tmTheorem2Output M) time space
    (fun N => Finset.le_sup (f := rawT) (hMem N))
    (fun N => Finset.le_sup (f := rawS) (hMem N))
  refine ⟨res.1, res.2.down.1, res.2.down.2, ?_, ?_⟩
  · refine isBigO_sup_range_two_pow_gapTime (fun ε hε => ?_)
    have hOutT := tmTheorem2Output_time_isBigO hκ hM hε
    have hSpT := thm2SpaceTarget_isBigO_thm2TimeTarget hε
    have hEnc := encodeNatList_primeGapsUpTo_isBigO_thm2Space.trans hSpT
    have hNat := (natEnc_add_const_isBigO_thm2Space 12).trans hSpT
    have hSum := (hOutT.add hEnc).add hNat
    refine IsBigO.trans (IsBigO.of_bound 4 ?_) hSum
    filter_upwards with N
    dsimp only [rawT]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by apply_rules [add_nonneg, Nat.cast_nonneg])]
    have hle : 2 * (tmTheorem2Output M).timeOf N + 4 * (encodingNatBool.encode N).length +
        4 * (encodeNatList (primeGapsUpTo N)).length + 12 ≤
        4 * ((tmTheorem2Output M).timeOf N + (encodeNatList (primeGapsUpTo N)).length +
          ((natEnc N).length + 12)) := by
      change 2 * (tmTheorem2Output M).timeOf N + 4 * (natEnc N).length +
        4 * (encodeNatList (primeGapsUpTo N)).length + 12 ≤ _
      omega
    have hc := Nat.cast_le (α := ℝ).mpr hle
    push_cast at hc ⊢; exact hc
  · refine isBigO_sup_range_two_pow_thm2Space ?_
    have hOutS := tmTheorem2Output_space_isBigO hκ hM
    have hEnc := encodeNatList_primeGapsUpTo_isBigO_thm2Space
    have hNat := natEnc_add_const_isBigO_thm2Space 1
    have hSum := (hOutS.add hEnc).add hNat
    refine IsBigO.trans (IsBigO.of_bound 3 ?_) hSum
    filter_upwards with N
    dsimp only [rawS]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by apply_rules [add_nonneg, Nat.cast_nonneg])]
    have hle : max ((tmTheorem2Output M).spaceOf N)
        (max (encodingNatBool.encode N).length (encodeNatList (primeGapsUpTo N)).length) + 1 +
        (encodingNatBool.encode N).length + (encodeNatList (primeGapsUpTo N)).length ≤
        3 * ((tmTheorem2Output M).spaceOf N + (encodeNatList (primeGapsUpTo N)).length +
          ((natEnc N).length + 1)) := by
      change max ((tmTheorem2Output M).spaceOf N)
        (max (natEnc N).length (encodeNatList (primeGapsUpTo N)).length) + 1 +
        (natEnc N).length + (encodeNatList (primeGapsUpTo N)).length ≤ _
      omega
    have hc := Nat.cast_le (α := ℝ).mpr hle
    push_cast at hc ⊢; exact hc

end PrimeFinTM2.TM2.Main
