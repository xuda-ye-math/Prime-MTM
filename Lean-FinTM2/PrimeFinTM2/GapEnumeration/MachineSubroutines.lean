import PrimeFinTM2.GapEnumeration.AsymptoticsXorAndRepairPhases
import PrimeFinTM2.GapEnumeration.LinearTimeChunker
import PrimeFinTM2.GapEnumeration.StreamOutputBridges

/-!
# Theorem 2 Machine Subroutines

Provides the pure correctness theorems and modular `FinTM2` sub-machines used to assemble
`tmTheorem2Gaps M` in `MachineAndCorrectness.lean`:
1. **Pure correctness lemmas**:
   - `oddSquarePrimeIndicator_xor_elimOddSquares_eq_prime`: exact odd-prime-tape XOR identity
     on `[X, X + L)` when `3 ≤ X`, `X + L ≤ 9 * X`, and `gapDecode P_odd` is all odd primes `< X`.
   - `evalCompressedIntervalFn_flags_bitlen_le` & `evalCompressedSegmentFn_flags_bitlen_le`:
     every overflow flag emitted by `evalCompressedIntervalFn` / `evalCompressedSegmentFn`
     has bit-length `≤ W` whenever `(natEnc (X + L)).length ≤ W`.
   - `chunkLinear_headD_tail_flatten`, `s0Tape_slice_correct`, `s0PeelScan_spec`: exactness
     of right-to-left geometric `W₂`-block peeling of `T₀` across `thm2S0EpochsRev n0 L1`.
   - `gapDecode_append_fromPrev` & `finishGaps_correct`: exact gap-tape append invariant and
     final clipping + prepending `2` to yield `primeGapsUpTo N`.
2. **`FinTM2` sub-machines with explicit time & working-space bounds**:
   - Zero-overhead `SieveParams` tuple extractors (`tmSpN1`, `tmSpW1`, ..., `tmSpIrred`);
   - `tmThm2DerivedParams M`: computes `(thm2BatchT, thm2SmallCutoffN0, thm2OuterConvParams,
     thm2NearConvParams, thm2NearE, thm2NearL2)` in `O(W^3 + mulTimeBound M (8*W))` time;
   - `tmThm2S0EpochsRev`: computes `thm2S0EpochsRev n0 L1` in `O(W^3)` time, `O(W^2)` space;
   - `tmSliceS0Tape M`: right-to-left geometric slicing of `T₀` in `O(N * l2^2 / l1)` time
     and `O(N * l2 / l1)` space;
   - `tmThm2FinishGaps`: clips odd-prime gap tape to `≤ N` and prepends `2` in `O(|P| + |N|)`
     time and space;
   - `tmThm2Fallback`: exact small-input fallback computing `primeGapsUpTo N` for all `N : ℕ`.
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: Pure Correctness Lemmas -/

/-- **Exact Odd-Prime-Tape XOR Identity**:
If `P_odd` gap-encodes all odd primes `< X` (with `3 ≤ X` and `X + L ≤ 9 * X`), then XORing
`oddSquarePrimeIndicator m` with the parity of `(gapDecode (elimOddSquares X (X + L) P_odd)).count m`
recovers `decide m.Prime` for every `m ∈ [X, X + L)`. -/
theorem oddSquarePrimeIndicator_xor_elimOddSquares_eq_prime
    {X L : ℕ} {P_odd : List ℕ}
    (hX3 : 3 ≤ X) (hXL9 : X + L ≤ 9 * X)
    (hP : gapDecode P_odd = (List.range' 3 (X - 3)).filter Nat.Prime) :
    ∀ m, X ≤ m → m < X + L →
      xor (oddSquarePrimeIndicator m)
          (decide ((gapDecode (elimOddSquares X (X + L) P_odd)).count m % 2 = 1)) =
        decide m.Prime := by
  intro m hXm hmXL
  have hP_pw : (gapDecode P_odd).Pairwise (· < ·) := by
    rw [hP]
    have hrg : ∀ a n, (List.range' a n).Pairwise (· < ·) := by
      intro a n; induction n generalizing a with
      | zero => simp
      | succ n ih =>
        rw [List.range'_succ, List.pairwise_cons]
        refine ⟨fun b hb => ?_, ih (a + 1)⟩
        rw [List.mem_range'] at hb; rcases hb with ⟨k, _, rfl⟩; omega
    exact List.Pairwise.filter _ (hrg 3 (X - 3))
  have hP_mem : ∀ p, p ∈ gapDecode P_odd ↔ 3 ≤ p ∧ p < X ∧ p.Prime := by
    intro p; rw [hP, List.mem_filter, List.mem_range']
    simp only [one_mul, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hp⟩; exact ⟨by omega, by omega, hp⟩
    · rintro ⟨h3, hX, hp⟩; exact ⟨⟨p - 3, by omega, by omega⟩, hp⟩
  have hP_pr : ∀ p ∈ gapDecode P_odd, p.Prime := fun p hp => (hP_mem p).mp hp |>.2.2
  have hdec : gapDecode (elimOddSquares X (X + L) P_odd) = oddSquarePrimesIn 3 X (X + L) (gapDecode P_odd) :=
    gapDecode_elimOddSquaresFrom 3 X (X + L) P_odd
  have hE_pw : (oddSquarePrimesIn 3 X (X + L) (gapDecode P_odd)).Pairwise (· < ·) :=
    oddSquarePrimesIn_pairwise_lt (hP_pw.imp ne_of_lt) hP_pr
  have hE_nd : (oddSquarePrimesIn 3 X (X + L) (gapDecode P_odd)).Nodup :=
    hE_pw.imp ne_of_lt
  have hcnt : decide ((gapDecode (elimOddSquares X (X + L) P_odd)).count m % 2 = 1) =
      decide (m ∈ oddSquarePrimesIn 3 X (X + L) (gapDecode P_odd)) := by
    rw [hdec]
    by_cases hm : m ∈ oddSquarePrimesIn 3 X (X + L) (gapDecode P_odd)
    · rw [List.Nodup.count hE_nd]; simp [hm]
    · rw [List.Nodup.count hE_nd]; simp [hm]
  rw [hcnt]
  have hE_iff : m ∈ oddSquarePrimesIn 3 X (X + L) (gapDecode P_odd) ↔
      ∃ a p, Odd a ∧ 3 ≤ a ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p := by
    rw [mem_oddSquarePrimesIn]
    constructor
    · rintro ⟨a, p, haOdd, ha3, hpMem, _, _, _, rfl⟩
      have hp := (hP_mem p).mp hpMem
      exact ⟨a, p, haOdd, ha3, hp.2.2, by omega, rfl⟩
    · rintro ⟨a, p, haOdd, ha3, hpPr, hpNe2, rfl⟩
      have hp3 : 3 ≤ p := by have := hpPr.two_le; omega
      have h9p : 9 * p ≤ a ^ 2 * p := Nat.mul_le_mul_right p (by nlinarith)
      have hpX : p < X := by omega
      exact ⟨a, p, haOdd, ha3, (hP_mem p).mpr ⟨hp3, hpX, hpPr⟩, by omega, hXm, hmXL, rfl⟩
  by_cases hmp : m.Prime
  · have hA : oddSquarePrimeIndicator m = true := by
      unfold oddSquarePrimeIndicator
      simp only [decide_eq_true_eq]
      exact ⟨1, m, ⟨0, rfl⟩, hmp, by omega, by ring⟩
    have hE : decide (m ∈ oddSquarePrimesIn 3 X (X + L) (gapDecode P_odd)) = false := by
      simp only [decide_eq_false_iff_not]
      intro hmE
      rcases hE_iff.mp hmE with ⟨a, p, _, ha3, hpPr, _, heq⟩
      have hdvd : a ^ 2 ∣ m := ⟨p, heq⟩
      rcases hmp.eq_one_or_self_of_dvd (a ^ 2) hdvd with h1 | h2
      · nlinarith
      · have hp2 : 2 ≤ p := hpPr.two_le
        have hpos : 0 < a ^ 2 := by nlinarith
        nlinarith
    rw [hA, hE]; simp [hmp]
  · have hiff : (∃ a p, Odd a ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p) ↔
        (m ∈ oddSquarePrimesIn 3 X (X + L) (gapDecode P_odd)) := by
      rw [hE_iff]
      constructor
      · rintro ⟨a, p, haOdd, hpPr, hpNe2, rfl⟩
        rcases haOdd with ⟨k, rfl⟩
        by_cases hk0 : k = 0
        · subst hk0; simp at hmp; exact absurd hpPr hmp
        · exact ⟨2 * k + 1, p, ⟨k, rfl⟩, by omega, hpPr, hpNe2, rfl⟩
      · rintro ⟨a, p, haOdd, _, hpPr, hpNe2, rfl⟩
        exact ⟨a, p, haOdd, hpPr, hpNe2, rfl⟩
    unfold oddSquarePrimeIndicator
    simp only [hiff, hmp, decide_false]
    cases decide (m ∈ oddSquarePrimesIn 3 X (X + L) (gapDecode P_odd)) <;> rfl

/-- Every overflow flag emitted by `evalCompressedIntervalFn` has bit-length `≤ W`
whenever `1 ≤ W` and `(natEnc (X + L)).length ≤ W`. -/
theorem evalCompressedIntervalFn_flags_bitlen_le
    (cp cpNear : ConvParams) (X L e L2 W : ℕ) (hpTriples : List ℕ)
    (hW : 1 ≤ W) (hXhi : (natEnc (X + L)).length ≤ W) :
    ∀ f ∈ (evalCompressedIntervalFn (((cp, cpNear), ((X, L), (e, L2))), hpTriples)).2,
      (natEnc f).length ≤ W := by
  have hmc : ∀ (T_in : FlatSyndromeTape) (x0 : ℕ) (pairs : List (List ℕ × List ℕ)) (f : ℕ),
      f ∈ (multiPairConvXorFn (T_in, ((cp, (X, (L, x0))), pairs))).2 → (natEnc f).length ≤ W := by
    intro T_in x0 pairs f hf
    set s1 := stage3Fn ((cp, omegaOfCp cp), stage2AccumFn (cp, cpB1 cp) (multiStage1Fn (((cp, true), omegaOfCp cp), pairs)))
    set s2 := stage3Fn ((cp, omegaOfCp cp), stage2AccumFn (cp, cpB1 cp) (multiStage1Fn (((cp, false), omegaOfCp cp), pairs)))
    have hf' : f ∈ sortDedupNat (stage4CompanionFn (stage4CompParamsOf (cp, (X, (L, x0))), (s1, s2))) := hf
    rw [sortDedupNat_mem] at hf'
    have hr := stage4Flags_raw_bounds cp X L x0 W s1 s2 hW hXhi (stage3Fn_length_eq _) (stage3Fn_length_eq _)
    exact hr.2.1 f hf'
  have hnear : ∀ (T_in : FlatSyndromeTape) (f : ℕ),
      f ∈ (stageH3NearFn (T_in, ((cpNear, (X, L)), (e, L2)))).2 → (natEnc f).length ≤ W := by
    intro T_in f hf
    unfold stageH3NearFn h3NearOffDiagFn h3NearCompanionFn at hf
    dsimp only at hf
    rw [sortDedupNat_mem] at hf
    rcases List.mem_flatten.mp hf with ⟨lst, hlst, hf_lst⟩
    rcases List.mem_map.mp hlst with ⟨it, _, rfl⟩
    have hr := stage4Flags_raw_bounds cpNear X L
      (x0OfW ((if 2 * L ≤ 2 * X then 2 * X / L - 1 else 0) * L) L2 it.1) W
      (stage3Fn ((cpNear, omegaOfCp cpNear), it.2.1))
      (stage3Fn ((cpNear, omegaOfCp cpNear), it.2.2))
      hW hXhi (stage3Fn_length_eq _) (stage3Fn_length_eq _)
    exact hr.2.1 f hf_lst
  intro f hf
  unfold evalCompressedIntervalFn merge6FlagsFn at hf
  dsimp only at hf
  rw [sortDedupNat_mem] at hf
  rcases List.mem_append.mp hf with hf5 | h6
  · rcases List.mem_append.mp hf5 with hf4 | h5
    · rcases List.mem_append.mp hf4 with hf3 | h4
      · rcases List.mem_append.mp hf3 with hf2 | h3
        · rcases List.mem_append.mp hf2 with hf1 | h2
          · rcases List.mem_append.mp hf1 with h0 | h1
            · exact absurd h0 List.not_mem_nil
            · unfold stageH12IntFn at h1; dsimp only at h1; split_ifs at h1
              · exact hmc _ _ _ f h1
              · exact absurd h1 List.not_mem_nil
          · exact hmc _ _ _ f h2
        · unfold stageH12IntFn at h3; dsimp only at h3; split_ifs at h3
          · exact hmc _ _ _ f h3
          · exact absurd h3 List.not_mem_nil
      · exact hmc _ _ _ f h4
    · unfold stageH3OffFn at h5; dsimp only at h5; split_ifs at h5
      · exact hmc _ _ _ f h5
      · exact absurd h5 List.not_mem_nil
  · exact hnear _ f h6

theorem evalCompressedSegmentFn_flags_bitlen_le
    (cp cpNear : ConvParams) (s L1 e L2 W : ℕ) (hpTriples : List ℕ)
    (hW : 1 ≤ W) (hXhi : (natEnc (s * L1 + L1)).length ≤ W) :
    ∀ f ∈ (evalCompressedSegmentFn (((cp, cpNear), ((s, L1), (e, L2))), hpTriples)).2,
      (natEnc f).length ≤ W :=
  evalCompressedIntervalFn_flags_bitlen_le cp cpNear (s * L1) L1 e L2 W hpTriples hW hXhi

/-- For `1 ≤ k ≤ xs.length`, `chunkLinear k xs` splits `xs` into `headD = xs.take k` and
`tail.flatten = xs.drop k`. -/
lemma chunkLinear_headD_tail_flatten {α : Type} {k : ℕ} {xs : List α}
    (hk : 1 ≤ k) (hle : k ≤ xs.length) :
    (chunkLinear k xs).headD [] = xs.take k ∧
    ((chunkLinear k xs).tail).flatten = xs.drop k := by
  have hne : xs ≠ [] := fun h => by subst h; simp at hle; omega
  have hstep : chunkLinear k xs = xs.take k :: chunkLinear k (xs.drop k) :=
    chunkLinear_of_pos_ne_nil (by omega) hne
  rw [hstep]
  simp only [List.headD_cons, List.tail_cons]
  exact ⟨trivial, chunkLinear_flatten (by omega) (xs.drop k)⟩

/-- Helper: `chunkLinear` of a list of length `m * c` yields `m` chunks of length `c`,
and `((chunkLinear c T).drop p |>.take q).flatten = (T.drop (p * c)).take (q * c)`. -/
lemma chunkLinear_drop_take_flatten {α : Type} {c m : ℕ} {T : List α}
    (hc : 1 ≤ c) (hT : T.length = m * c) :
    (chunkLinear c T).length = m ∧
    (∀ blk ∈ chunkLinear c T, blk.length = c) ∧
    (∀ p q, p + q ≤ m →
      (((chunkLinear c T).drop p).take q).flatten = (T.drop (p * c)).take (q * c)) := by
  have h1 : (chunkLinear c T).length = m ∧ ∀ blk ∈ chunkLinear c T, blk.length = c := by
    induction m generalizing T with
    | zero =>
      have hnil : T = [] := List.eq_nil_of_length_eq_zero (by simpa using hT)
      subst hnil; simp [chunkLinear_nil]
    | succ m ih =>
      have hne : T ≠ [] := fun h => by subst h; simp at hT; omega
      have hstep : chunkLinear c T = T.take c :: chunkLinear c (T.drop c) :=
        chunkLinear_of_pos_ne_nil (by omega) hne
      have hdrop_len : (T.drop c).length = m * c := by
        rw [List.length_drop, hT, Nat.succ_mul]; omega
      have hrec := ih hdrop_len
      rw [hstep]
      refine ⟨by simp [hrec.1], fun blk hblk => ?_⟩
      rcases List.mem_cons.mp hblk with rfl | htl
      · rw [List.length_take, hT, Nat.succ_mul]; omega
      · exact hrec.2 blk htl
  refine ⟨h1.1, h1.2, fun p q hpq => ?_⟩
  have hflat_all : (chunkLinear c T).flatten = T := chunkLinear_flatten (by omega) T
  have htake_len : ∀ k ≤ m, ((chunkLinear c T).take k).flatten.length = k * c := by
    intro k hk
    have hlen_each : ∀ blk ∈ (chunkLinear c T).take k, blk.length = c :=
      fun blk hblk => h1.2 blk (List.mem_of_mem_take hblk)
    rw [List.length_flatten]
    have hmap : ((chunkLinear c T).take k).map List.length =
        List.replicate ((chunkLinear c T).take k).length c :=
      List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
        rcases List.mem_map.mp hx with ⟨blk, hblk, rfl⟩; exact hlen_each blk hblk⟩
    rw [hmap, List.sum_replicate, smul_eq_mul, List.length_take, h1.1, min_eq_left hk]
  have hsplit : chunkLinear c T =
      (chunkLinear c T).take p ++ (((chunkLinear c T).drop p).take q ++ (chunkLinear c T).drop (p + q)) := by
    have hdd : (chunkLinear c T).drop (p + q) = ((chunkLinear c T).drop p).drop q := by
      rw [List.drop_drop, Nat.add_comm]
    rw [hdd, List.take_append_drop, List.take_append_drop]
  have hT_eq : T = ((chunkLinear c T).take p).flatten ++
      ((((chunkLinear c T).drop p).take q).flatten ++ ((chunkLinear c T).drop (p + q)).flatten) := by
    calc T = (chunkLinear c T).flatten := hflat_all.symm
      _ = ((chunkLinear c T).take p ++ (((chunkLinear c T).drop p).take q ++ (chunkLinear c T).drop (p + q))).flatten := by
          rw [← hsplit]
      _ = ((chunkLinear c T).take p).flatten ++
          ((((chunkLinear c T).drop p).take q).flatten ++ ((chunkLinear c T).drop (p + q)).flatten) := by
          simp only [List.flatten_append]
  have hp_len : ((chunkLinear c T).take p).flatten.length = p * c := htake_len p (by omega)
  have hq_len : (((chunkLinear c T).drop p).take q).flatten.length = q * c := by
    have hlen_each : ∀ blk ∈ ((chunkLinear c T).drop p).take q, blk.length = c :=
      fun blk hblk => h1.2 blk (List.mem_of_mem_drop (List.mem_of_mem_take hblk))
    rw [List.length_flatten]
    have hmap : (((chunkLinear c T).drop p).take q).map List.length =
        List.replicate (((chunkLinear c T).drop p).take q).length c :=
      List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
        rcases List.mem_map.mp hx with ⟨blk, hblk, rfl⟩; exact hlen_each blk hblk⟩
    rw [hmap, List.sum_replicate, smul_eq_mul, List.length_take, List.length_drop, h1.1]
    rw [min_eq_left (by omega)]
  have hdrop_eq : T.drop (p * c) = (((chunkLinear c T).drop p).take q).flatten ++
      ((chunkLinear c T).drop (p + q)).flatten := by
    conv_lhs => rw [hT_eq]
    rw [List.drop_left' hp_len]
  rw [hdrop_eq, List.take_left' hq_len]

/-- **S₀ Tape-Slicing Soundness**:
If `T₀` is a valid compressed syndrome tape for `[0, L₁)` with flags `F₀`, then for any
`W₂`-aligned subinterval `[a, b) ⊆ [0, L₁)`, the `W₂`-chunk slice
`((chunkLinear ((W₂ / W₁) * B₁) T₀).drop (a / W₂) |>.take ((b - a) / W₂)).flatten`
is a valid compressed syndrome tape for `[a, b)` with the exact same flags `F₀`. -/
theorem s0Tape_slice_correct
    {L1 W1 W2 B1 R2 P_f2 a b : ℕ} {T0 : FlatSyndromeTape} {F0 : List ℕ}
    (hW1 : 1 ≤ W1) (hB1 : 1 ≤ B1) (hW1W2 : W1 ∣ W2) (hW2_pos : 1 ≤ W2)
    (hW2L1 : W2 ∣ L1) (hW2a : W2 ∣ a) (hW2b : W2 ∣ b) (hab : a < b) (hbL1 : b ≤ L1)
    (hT0_len : T0.length = (L1 / W1) * B1)
    (hT0_cor : ∀ i < L1 / W1, (i * W1) / W2 ∉ F0 → ∀ t < B1,
      T0.getD (i * B1 + t) false =
        syndromeBit W1 R2 P_f2 t (fun u => oddSquarePrimeIndicator (i * W1 + u))) :
    let cW2 := (W2 / W1) * B1
    let T_sl := (((chunkLinear cW2 T0).drop (a / W2)).take ((b - a) / W2)).flatten
    T_sl.length = ((b - a) / W1) * B1 ∧
    (∀ i < (b - a) / W1, (a + i * W1) / W2 ∉ F0 → ∀ t < B1,
      T_sl.getD (i * B1 + t) false =
        syndromeBit W1 R2 P_f2 t (fun u => oddSquarePrimeIndicator (a + i * W1 + u))) := by
  intro cW2 T_sl
  have hq_pos : 1 ≤ W2 / W1 := Nat.div_pos (Nat.le_of_dvd hW2_pos hW1W2) hW1
  have hc_pos : 1 ≤ cW2 := Nat.mul_pos hq_pos hB1
  have hqW1 : (W2 / W1) * W1 = W2 := Nat.div_mul_cancel hW1W2
  have hdiv_eq : ∀ x, W2 ∣ x → x / W1 = (x / W2) * (W2 / W1) := by
    intro x hx
    have h1 : x = (x / W2) * (W2 / W1) * W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hx]
    conv_lhs => rw [h1]
    exact Nat.mul_div_cancel _ hW1
  have hT0_m : T0.length = (L1 / W2) * cW2 := by
    rw [hT0_len, hdiv_eq L1 hW2L1]; dsimp only [cW2]; ring
  have hcl := chunkLinear_drop_take_flatten hc_pos hT0_m
  have hpq : a / W2 + (b - a) / W2 ≤ L1 / W2 := by
    have hba : W2 ∣ b - a := Nat.dvd_sub hW2b hW2a
    have hsum : (a / W2 + (b - a) / W2) * W2 = b := by
      rw [Nat.add_mul, Nat.div_mul_cancel hW2a, Nat.div_mul_cancel hba]; omega
    calc a / W2 + (b - a) / W2 = ((a / W2 + (b - a) / W2) * W2) / W2 := (Nat.mul_div_cancel _ hW2_pos).symm
      _ = b / W2 := by rw [hsum]
      _ ≤ L1 / W2 := Nat.div_le_div_right hbL1
  have hTsl_eq : T_sl = (T0.drop ((a / W1) * B1)).take (((b - a) / W1) * B1) := by
    have h1 := hcl.2.2 (a / W2) ((b - a) / W2) hpq
    have ha_mul : (a / W2) * cW2 = (a / W1) * B1 := by rw [hdiv_eq a hW2a]; dsimp only [cW2]; ring
    have hba_mul : ((b - a) / W2) * cW2 = ((b - a) / W1) * B1 := by
      rw [hdiv_eq (b - a) (Nat.dvd_sub hW2b hW2a)]; dsimp only [cW2]; ring
    rw [ha_mul, hba_mul] at h1; exact h1
  have hW1_a : W1 ∣ a := dvd_trans hW1W2 hW2a
  have hW1_ba : W1 ∣ b - a := dvd_trans hW1W2 (Nat.dvd_sub hW2b hW2a)
  have hdiv_sum : a / W1 + (b - a) / W1 ≤ L1 / W1 := by
    have hsum : (a / W1 + (b - a) / W1) * W1 = b := by
      rw [Nat.add_mul, Nat.div_mul_cancel hW1_a, Nat.div_mul_cancel hW1_ba]; omega
    calc a / W1 + (b - a) / W1 = ((a / W1 + (b - a) / W1) * W1) / W1 := (Nat.mul_div_cancel _ hW1).symm
      _ = b / W1 := by rw [hsum]
      _ ≤ L1 / W1 := Nat.div_le_div_right hbL1
  have hlen : T_sl.length = ((b - a) / W1) * B1 := by
    rw [hTsl_eq, List.length_take, List.length_drop, hT0_len]
    have : (a / W1) * B1 + ((b - a) / W1) * B1 ≤ (L1 / W1) * B1 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right B1 hdiv_sum
    omega
  refine ⟨hlen, fun i hi hnotF t ht => ?_⟩
  have hidx_lt : i * B1 + t < ((b - a) / W1) * B1 := by
    have h1 : (i + 1) * B1 ≤ ((b - a) / W1) * B1 := Nat.mul_le_mul_right B1 hi
    linarith [show (i + 1) * B1 = i * B1 + B1 by ring]
  have hT0_idx_lt : (a / W1 + i) * B1 + t < T0.length := by
    rw [hT0_len]
    have h1 : (a / W1 + i + 1) * B1 ≤ (L1 / W1) * B1 := Nat.mul_le_mul_right B1 (by omega)
    linarith [show (a / W1 + i + 1) * B1 = (a / W1 + i) * B1 + B1 by ring]
  have hget : T_sl.getD (i * B1 + t) false = T0.getD ((a / W1 + i) * B1 + t) false := by
    have hlt1 : i * B1 + t < T_sl.length := by omega
    rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hT0_idx_lt]
    simp only [hTsl_eq, List.getElem_take, List.getElem_drop]
    congr 1; ring
  rw [hget]
  have haW1_eq : (a / W1 + i) * W1 = a + i * W1 := by rw [Nat.add_mul, Nat.div_mul_cancel hW1_a]
  have hcor := hT0_cor (a / W1 + i) (by omega) (by rw [haW1_eq]; exact hnotF) t ht
  simpa only [haW1_eq] using hcor

/-- Pure right-to-left peeling step used by `tmSliceS0Tape`. -/
def s0PeelStepFn (q : (ℕ × List FlatSyndromeTape) × (ℕ × ℕ)) :
    (ℕ × List FlatSyndromeTape) × ((ℕ × ℕ) × FlatSyndromeTape) :=
  let W2 := q.1.1; let cur := q.1.2
  let a := q.2.1; let b := q.2.2
  let chunks := chunkLinear (a / W2) cur
  ((W2, chunks.headD []), ((a, b - a), chunks.tail.flatten.flatten))

/-- Exact specification of right-to-left peeling over `thm2S0EpochsRev n0 L1`:
the reversed `listScanMap` output pairs each `(a, b) ∈ thm2S0Epochs n0 L1` with the exact
`W₂`-chunk slice of `T0`, AND for any per-step cost function `f`, the `listScanTime` and
`listScanSpace` evaluate `f` exclusively at states `(W2, T0_w2.take (b / W2))`! -/
theorem s0PeelScan_spec {W2 n0 L1 : ℕ} {T0_w2 : List FlatSyndromeTape}
    (hW2 : 1 ≤ W2) (hn0_ge : W2 ≤ n0) (hlt : n0 < L1) (hW2n0 : W2 ∣ n0) (hW2L1 : W2 ∣ L1)
    (hLen : T0_w2.length = L1 / W2) :
    let esRev := thm2S0EpochsRev n0 L1
    (listScanMap s0PeelStepFn (W2, T0_w2) esRev).reverse =
      (thm2S0Epochs n0 L1).map (fun ab =>
        ((ab.1, ab.2 - ab.1), ((T0_w2.drop (ab.1 / W2)).take ((ab.2 - ab.1) / W2)).flatten)) ∧
    (∀ f : ((ℕ × List FlatSyndromeTape) × (ℕ × ℕ)) → ℕ,
      CompressedConvolution.listScanTime s0PeelStepFn f (W2, T0_w2) esRev =
        (esRev.map fun ab => f ((W2, T0_w2.take (ab.2 / W2)), ab)).sum) ∧
    (∀ f : ((ℕ × List FlatSyndromeTape) × (ℕ × ℕ)) → ℕ,
      CompressedConvolution.listScanSpace s0PeelStepFn f (W2, T0_w2) esRev =
        (esRev.map fun ab => f ((W2, T0_w2.take (ab.2 / W2)), ab)).foldl max 0) := by
  have hscan_app : ∀ (ys zs : List (ℕ × ℕ)) (st : ℕ × List FlatSyndromeTape),
      listScanMap s0PeelStepFn st (ys ++ zs) =
        listScanMap s0PeelStepFn st ys ++
          listScanMap s0PeelStepFn (ys.foldl (fun s a => (s0PeelStepFn (s, a)).1) st) zs := by
    intro ys zs; induction ys with
    | nil => intro st; simp [listScanMap]
    | cons y yt ih => intro st; simp only [List.cons_append, listScanMap, List.foldl_cons, ih]
  have htime_app : ∀ (f : ((ℕ × List FlatSyndromeTape) × (ℕ × ℕ)) → ℕ)
      (ys zs : List (ℕ × ℕ)) (st : ℕ × List FlatSyndromeTape),
      CompressedConvolution.listScanTime s0PeelStepFn f st (ys ++ zs) =
        CompressedConvolution.listScanTime s0PeelStepFn f st ys +
          CompressedConvolution.listScanTime s0PeelStepFn f (ys.foldl (fun s a => (s0PeelStepFn (s, a)).1) st) zs := by
    intro f ys zs; induction ys with
    | nil => intro st; simp [CompressedConvolution.listScanTime]
    | cons y yt ih =>
      intro st; simp only [List.cons_append, CompressedConvolution.listScanTime, List.foldl_cons, ih]; ring
  have hspace_app : ∀ (f : ((ℕ × List FlatSyndromeTape) × (ℕ × ℕ)) → ℕ)
      (ys zs : List (ℕ × ℕ)) (st : ℕ × List FlatSyndromeTape),
      CompressedConvolution.listScanSpace s0PeelStepFn f st (ys ++ zs) =
        max (CompressedConvolution.listScanSpace s0PeelStepFn f st ys)
          (CompressedConvolution.listScanSpace s0PeelStepFn f (ys.foldl (fun s a => (s0PeelStepFn (s, a)).1) st) zs) := by
    intro f ys zs; induction ys with
    | nil => intro st; simp [CompressedConvolution.listScanSpace]
    | cons y yt ih =>
      intro st; simp only [List.cons_append, CompressedConvolution.listScanSpace, List.foldl_cons, ih, max_assoc]
  have hfold_max_app : ∀ (a : ℕ) (xs ys : List ℕ),
      (xs ++ ys).foldl max a = max (xs.foldl max a) (ys.foldl max 0) := by
    intro a xs ys
    rw [List.foldl_append]
    have hshift : ∀ (b c : ℕ) (ls : List ℕ), ls.foldl max (max b c) = max b (ls.foldl max c) := by
      intro b c ls; induction ls generalizing c with
      | nil => rfl
      | cons x xs ih => simp only [List.foldl_cons, max_assoc, ih]
    simpa [Nat.zero_max] using hshift (xs.foldl max a) 0 ys
  have hdiv_sub : ∀ a b : ℕ, W2 ∣ a → W2 ∣ b → a ≤ b → b / W2 - a / W2 = (b - a) / W2 := by
    intro a b ha hb hab
    have h1 : (b - a) / W2 * W2 = b - a := Nat.div_mul_cancel (Nat.dvd_sub hb ha)
    have h2 : b / W2 * W2 = b := Nat.div_mul_cancel hb
    have h3 : a / W2 * W2 = a := Nat.div_mul_cancel ha
    have h4 : (b / W2 - a / W2) * W2 = (b - a) / W2 * W2 := by rw [Nat.sub_mul, h2, h3, h1]
    exact Nat.eq_of_mul_eq_mul_right hW2 h4
  have hT0_take : T0_w2.take (L1 / W2) = T0_w2 := List.take_of_length_le (le_of_eq hLen)
  have hgen : ∀ (fuel lo : ℕ), W2 ≤ lo → lo < L1 → W2 ∣ lo → L1 < lo * 4 ^ fuel →
      let es := thm2S0EpochsRevAux lo L1 fuel
      (listScanMap s0PeelStepFn (W2, T0_w2) es).reverse =
        es.reverse.map (fun ab =>
          ((ab.1, ab.2 - ab.1), ((T0_w2.drop (ab.1 / W2)).take ((ab.2 - ab.1) / W2)).flatten)) ∧
      es.foldl (fun s a => (s0PeelStepFn (s, a)).1) (W2, T0_w2) = (W2, T0_w2.take (lo / W2)) ∧
      (∀ f, CompressedConvolution.listScanTime s0PeelStepFn f (W2, T0_w2) es =
        (es.map fun ab => f ((W2, T0_w2.take (ab.2 / W2)), ab)).sum) ∧
      (∀ f, CompressedConvolution.listScanSpace s0PeelStepFn f (W2, T0_w2) es =
        (es.map fun ab => f ((W2, T0_w2.take (ab.2 / W2)), ab)).foldl max 0) := by
    intro fuel; induction fuel with
    | zero =>
      intro lo _ _ _ hpow; simp only [pow_zero, mul_one] at hpow; omega
    | succ fuel ih =>
      intro lo hWlo hlt' hW2lo hpow
      have hne0 : ¬ (lo = 0 ∨ L1 ≤ lo) := by omega
      dsimp only [thm2S0EpochsRevAux]; simp only [hne0, ↓reduceIte]
      have hdiv_lo : 1 ≤ lo / W2 := Nat.div_pos hWlo hW2
      have hlo_le : lo / W2 ≤ T0_w2.length := by rw [hLen]; exact Nat.div_le_div_right hlt'.le
      by_cases h5 : L1 ≤ 5 * lo
      · simp only [h5, ↓reduceIte]
        have hch := chunkLinear_headD_tail_flatten hdiv_lo hlo_le
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [listScanMap, List.reverse_singleton, List.map_singleton]
          dsimp only [s0PeelStepFn]; rw [hch.2]
          have hsub : T0_w2.drop (lo / W2) = (T0_w2.drop (lo / W2)).take ((L1 - lo) / W2) := by
            rw [List.take_of_length_le]; rw [List.length_drop, hLen, hdiv_sub lo L1 hW2lo hW2L1 hlt'.le]
          rw [← hsub]
        · simp only [List.foldl_cons, List.foldl_nil]; dsimp only [s0PeelStepFn]; rw [hch.1]
        · intro f; simp only [CompressedConvolution.listScanTime, List.map_singleton, List.sum_singleton, add_zero, hT0_take]
        · intro f; simp only [CompressedConvolution.listScanSpace, List.map_singleton, List.foldl_cons, List.foldl_nil,
            Nat.max_zero, Nat.zero_max, hT0_take]
      · simp only [h5, ↓reduceIte]
        have h4lo_lt : 4 * lo < L1 := by omega
        have hW24lo : W2 ∣ 4 * lo := dvd_mul_of_dvd_right hW2lo 4
        have hpow' : L1 < (4 * lo) * 4 ^ fuel := by
          have : (4 * lo) * 4 ^ fuel = lo * 4 ^ (fuel + 1) := by rw [pow_succ]; ring
          omega
        have hrec := ih (4 * lo) (by omega) h4lo_lt hW24lo hpow'
        set rest := thm2S0EpochsRevAux (4 * lo) L1 fuel
        have h4lo_le : 4 * lo / W2 ≤ T0_w2.length := by rw [hLen]; exact Nat.div_le_div_right h4lo_lt.le
        have hch := chunkLinear_headD_tail_flatten hdiv_lo
          (by rw [List.length_take, min_eq_left h4lo_le]; exact Nat.div_le_div_right (by omega : lo ≤ 4 * lo) :
            lo / W2 ≤ (T0_w2.take (4 * lo / W2)).length)
        have hstep_fst : (s0PeelStepFn ((W2, T0_w2.take (4 * lo / W2)), (lo, 4 * lo))).1 =
            (W2, T0_w2.take (lo / W2)) := by
          dsimp only [s0PeelStepFn]
          rw [hch.1, List.take_take, min_eq_left (Nat.div_le_div_right (by omega))]
        have hstep_snd : (s0PeelStepFn ((W2, T0_w2.take (4 * lo / W2)), (lo, 4 * lo))).2 =
            ((lo, 4 * lo - lo), ((T0_w2.drop (lo / W2)).take ((4 * lo - lo) / W2)).flatten) := by
          dsimp only [s0PeelStepFn]
          rw [hch.2, List.drop_take, hdiv_sub lo (4 * lo) hW2lo hW24lo (by omega)]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hscan_app, hrec.2.1, List.reverse_append, hrec.1, List.reverse_append,
            List.reverse_singleton, List.singleton_append, List.map_cons]
          simp only [listScanMap, List.reverse_singleton, List.singleton_append, hstep_snd]
        · rw [List.foldl_append, hrec.2.1]; simp only [List.foldl_cons, List.foldl_nil, hstep_fst]
        · intro f
          rw [htime_app, hrec.2.2.1 f, hrec.2.1, List.map_append, List.sum_append]
          simp only [CompressedConvolution.listScanTime, List.map_singleton, List.sum_singleton, add_zero]
        · intro f
          rw [hspace_app, hrec.2.2.2 f, hrec.2.1, List.map_append, hfold_max_app]
          simp only [CompressedConvolution.listScanSpace, List.map_singleton, List.foldl_cons, List.foldl_nil,
            Nat.max_zero, Nat.zero_max]
  have hpow : L1 < n0 * 4 ^ ((natEnc L1).length + 2) := by
    have h1 : L1 < 2 ^ (natEnc L1).length := TapeSubroutines.lt_two_pow_natEnc_length L1
    have h2 : 2 ^ (natEnc L1).length ≤ 4 ^ ((natEnc L1).length + 2) := by
      calc 2 ^ (natEnc L1).length ≤ 2 ^ ((natEnc L1).length + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 4 ^ ((natEnc L1).length + 2) := Nat.pow_le_pow_left (by decide) _
    have h3 : 4 ^ ((natEnc L1).length + 2) ≤ n0 * 4 ^ ((natEnc L1).length + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h := hgen ((natEnc L1).length + 2) n0 hn0_ge hlt hW2n0 hpow
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Exactness of appending a gap chunk from `prev` onto an existing gap-encoded stream `P_odd`. -/
lemma gapDecode_append_fromPrev {P_odd ps_new : List ℕ} {prev : ℕ}
    (hP_ne : P_odd ≠ [])
    (hprev : prev = (gapDecode P_odd).getLastD 0)
    (hps_pw : ps_new.Pairwise (· < ·))
    (hps_gt : ∀ x ∈ ps_new, prev < x) :
    let res := gapEncodeFromPrev prev ps_new
    gapDecode (P_odd ++ res.2) = gapDecode P_odd ++ ps_new ∧
    res.1 = (gapDecode (P_odd ++ res.2)).getLastD 0 := by
  have hgl_cc : ∀ (d x y : ℕ) (ys : List ℕ), (x :: y :: ys).getLastD d = (y :: ys).getLastD d := fun _ _ _ _ => rfl
  have haux_app : ∀ (acc : ℕ) (xs ys : List ℕ),
      gapDecodeAux acc (xs ++ ys) =
        gapDecodeAux acc xs ++ gapDecodeAux ((acc :: gapDecodeAux acc xs).getLastD 0) ys := by
    intro acc xs; induction xs generalizing acc with
    | nil => intro ys; simp [gapDecodeAux]
    | cons g gs ih =>
      intro ys; simp only [List.cons_append, gapDecodeAux, ih (acc + g), hgl_cc]
  have hdec_aux : ∀ (p : ℕ) (ys : List ℕ),
      ys.Pairwise (· < ·) → (∀ y ∈ ys, p < y) →
      gapDecodeAux p (gapEncodeAux p ys) = ys := by
    intro p ys; induction ys generalizing p with
    | nil => intro _ _; rfl
    | cons y rest ih =>
      intro hpw hgt
      have hpy : p < y := hgt y List.mem_cons_self
      have hrec := ih y (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1
      simp only [gapEncodeAux, gapDecodeAux, Nat.add_sub_cancel' hpy.le]
      exact congrArg (y :: ·) hrec
  have hdec_fromPrev : ∀ (p : ℕ) (ys : List ℕ),
      ys.Pairwise (· < ·) → (∀ y ∈ ys, p < y) →
      gapDecodeAux p (gapEncodeFromPrev p ys).2 = ys ∧
      (gapEncodeFromPrev p ys).1 = (p :: ys).getLastD 0 := by
    intro p ys hpw hgt
    cases ys with
    | nil => simp [gapEncodeFromPrev, gapDecodeAux]
    | cons y rest =>
      have hpy : p < y := hgt y List.mem_cons_self
      simp only [gapEncodeFromPrev, gapDecodeAux, Nat.add_sub_cancel' hpy.le]
      refine ⟨congrArg (y :: ·) (hdec_aux y rest (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1), ?_⟩
      have hgl_d : ∀ (x : ℕ) (r : List ℕ), r.getLastD x = (p :: x :: r).getLastD 0 := by
        intro x r; induction r generalizing x with
        | nil => rfl
        | cons z zs ih =>
          have h1 : (z :: zs).getLastD x = zs.getLastD z := by
            cases zs <;> simp [List.getLastD]
          have h2 : (p :: x :: z :: zs).getLastD 0 = (p :: z :: zs).getLastD 0 := by
            cases zs <;> simp [List.getLastD]
          rw [h1, h2]; exact ih z
      exact hgl_d y rest
  cases hP : P_odd with
  | nil => exact absurd hP hP_ne
  | cons p0 gs =>
    rw [hP] at hprev
    dsimp only [gapDecode] at hprev
    have hcons : gapDecode ((p0 :: gs) ++ (gapEncodeFromPrev prev ps_new).2) =
        p0 :: gapDecodeAux p0 (gs ++ (gapEncodeFromPrev prev ps_new).2) := rfl
    have hrec := hdec_fromPrev prev ps_new hps_pw hps_gt
    have heq : gapDecode ((p0 :: gs) ++ (gapEncodeFromPrev prev ps_new).2) =
        gapDecode (p0 :: gs) ++ ps_new := by
      rw [hcons, haux_app p0 gs (gapEncodeFromPrev prev ps_new).2, ← hprev, hrec.1]
      rfl
    refine ⟨heq, ?_⟩
    rw [heq, hrec.2]
    cases ps_new with
    | nil => simp [hprev, gapDecode]
    | cons y ys =>
      have hgl_app : ∀ (as bs : List ℕ) (b : ℕ), (as ++ (b :: bs)).getLastD 0 = (b :: bs).getLastD 0 := by
        intro as bs b; induction as with
        | nil => rfl
        | cons a as ih =>
          cases as with
          | nil => rfl
          | cons a2 as2 => exact ih
      rw [hgl_app, hgl_cc]

/-- **Final Clip & Prepend-2 Correctness**:
If `3 ≤ N < n` and `gapDecode P_odd = (List.range' 3 (n - 3)).filter Nat.Prime`, then
`2 :: 1 :: (scanRangeGaps 0 (N + 1) P_odd).tail = primeGapsUpTo N`. -/
theorem finishGaps_correct {N n : ℕ} {P_odd : List ℕ}
    (hN3 : 3 ≤ N) (hNn : N < n)
    (hP : gapDecode P_odd = (List.range' 3 (n - 3)).filter Nat.Prime) :
    2 :: 1 :: (scanRangeGaps 0 (N + 1) P_odd).tail = primeGapsUpTo N := by
  have hrg_pw : ∀ a m, (List.range' a m).Pairwise (· < ·) := by
    intro a m; induction m generalizing a with
    | zero => simp
    | succ m ih =>
      rw [List.range'_succ, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih (a + 1)⟩
      rw [List.mem_range'] at hb; rcases hb with ⟨k, _, rfl⟩; omega
  have hsc_dec : gapDecode (scanRangeGaps 0 (N + 1) P_odd) =
      (gapDecode P_odd).filter (fun p => decide (0 ≤ p ∧ p < N + 1)) :=
    gapDecode_scanRangeGaps 0 (N + 1) P_odd
  have hfilt_eq : (gapDecode P_odd).filter (fun p => decide (0 ≤ p ∧ p < N + 1)) =
      (List.range' 3 (N + 1 - 3)).filter Nat.Prime := by
    rw [hP]
    have hsplit : List.range' 3 (n - 3) = List.range' 3 (N + 1 - 3) ++ List.range' (N + 1) (n - (N + 1)) := by
      have h1 := List.range'_append (s := 3) (m := N + 1 - 3) (n := n - (N + 1)) (step := 1)
      have ha : 3 + 1 * (N + 1 - 3) = N + 1 := by omega
      have hb : N + 1 - 3 + (n - (N + 1)) = n - 3 := by omega
      rw [ha, hb] at h1; exact h1.symm
    rw [hsplit, List.filter_append, List.filter_append]
    have hleft : ((List.range' 3 (N + 1 - 3)).filter Nat.Prime).filter (fun p => decide (0 ≤ p ∧ p < N + 1)) =
        (List.range' 3 (N + 1 - 3)).filter Nat.Prime := by
      refine List.filter_eq_self.mpr fun p hp => ?_
      have hr := (List.mem_range'.mp (List.mem_filter.mp hp).1)
      rcases hr with ⟨k, hk, rfl⟩
      simp only [decide_eq_true_eq]; omega
    have hright : ((List.range' (N + 1) (n - (N + 1))).filter Nat.Prime).filter (fun p => decide (0 ≤ p ∧ p < N + 1)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun p hp => ?_
      have hr := (List.mem_range'.mp (List.mem_filter.mp hp).1)
      rcases hr with ⟨k, _, rfl⟩
      simp only [decide_eq_true_eq]; omega
    rw [hleft, hright, List.append_nil]
  rw [hfilt_eq] at hsc_dec
  have hprimes_eq : primesUpTo N = 2 :: (List.range' 3 (N + 1 - 3)).filter Nat.Prime := by
    unfold primesUpTo
    have hrg : List.range (N + 1) = [0, 1, 2] ++ List.range' 3 (N + 1 - 3) := by
      have h0 : List.range (N + 1) = List.range' 0 (N + 1) := by
        rw [List.range_eq_range']
      rw [h0]
      have h1 := List.range'_append (s := 0) (m := 3) (n := N + 1 - 3) (step := 1)
      have ha : 0 + 1 * 3 = 3 := rfl
      have hb : 3 + (N + 1 - 3) = N + 1 := by omega
      rw [ha, hb] at h1
      rw [← h1]; rfl
    rw [hrg, List.filter_append]
    have h012 : ([0, 1, 2] : List ℕ).filter (fun p => decide p.Prime) = [2] := by decide
    rw [h012]; rfl
  have hodd_cons : ∃ rest, (List.range' 3 (N + 1 - 3)).filter Nat.Prime = 3 :: rest := by
    have h1 : N + 1 - 3 = (N - 3) + 1 := by omega
    rw [h1, List.range'_succ, List.filter_cons]
    have h3 : Nat.Prime 3 := by decide
    simp [h3]
  rcases hodd_cons with ⟨rest, hrest⟩
  have hsc_ne : scanRangeGaps 0 (N + 1) P_odd ≠ [] := by
    intro hnil; rw [hnil, hrest] at hsc_dec; simp [gapDecode] at hsc_dec
  cases hsc : scanRangeGaps 0 (N + 1) P_odd with
  | nil => exact absurd hsc hsc_ne
  | cons g0 gs =>
    rw [hsc, hrest, gapDecode] at hsc_dec
    have hg0 : g0 = 3 := (List.cons.inj hsc_dec).1
    have hgs : gapDecodeAux 3 gs = rest := by rw [← hg0]; exact (List.cons.inj hsc_dec).2
    have hrest_pw : (3 :: rest).Pairwise (· < ·) := by
      rw [← hrest]; exact List.Pairwise.filter _ (hrg_pw 3 (N + 1 - 3))
    have hgs_eq : gs = gapEncodeAux 3 rest := by
      have hgen : ∀ (p : ℕ) (xs : List ℕ), (gapDecodeAux p xs).Pairwise (· < ·) →
          (∀ y ∈ gapDecodeAux p xs, p < y) → gapEncodeAux p (gapDecodeAux p xs) = xs := by
        intro p xs; induction xs generalizing p with
        | nil => intro _ _; rfl
        | cons d ds ih =>
          intro hpw hgt
          simp only [gapDecodeAux] at hpw hgt ⊢
          have hpd : p < p + d := hgt (p + d) List.mem_cons_self
          have hsub : p + d - p = d := by omega
          simp only [gapEncodeAux, hsub]
          congr 1
          exact ih (p + d) (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1
      rw [← hgs]
      exact (hgen 3 gs (by rw [hgs]; exact (List.pairwise_cons.mp hrest_pw).2)
        (by rw [hgs]; exact (List.pairwise_cons.mp hrest_pw).1)).symm
    simp only [List.tail_cons, primeGapsUpTo, hprimes_eq, hrest, gapEncodeAux]
    rw [hgs_eq]

/-! ## Section 2: Zero-Overhead `SieveParams` Extractors & `tmThm2DerivedParams M` -/

-- Linear field extractors for `SieveParams`
private abbrev spEncG12 := pairBitEnc TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc
private abbrev spEncG34 := pairBitEnc TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc
private abbrev spEncL := pairBitEnc spEncG12 spEncG34
private abbrev spEncR := pairBitEnc TapeSubroutines.nat4Enc natEnc

/-- Zero-overhead bijection `paramsEnc p = pairBitEnc spEncL spEncR (paramsToTuple p)`. -/
noncomputable def tmSpToTuple : TM2Spec paramsEnc (pairBitEnc spEncL spEncR) paramsToTuple where
  tm := (TM2Spec.id paramsEnc).tm
  inputAlphabet := (TM2Spec.id paramsEnc).inputAlphabet
  outputAlphabet := (TM2Spec.id paramsEnc).outputAlphabet
  timeOf := (TM2Spec.id paramsEnc).timeOf
  spaceOf := (TM2Spec.id paramsEnc).spaceOf
  runs p := (TM2Spec.id paramsEnc).runs p

lemma isLinM_tmSpToTuple : IsLinM tmSpToTuple := hasTSO_id paramsEnc

private lemma isLinM_comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {M1 : TM2Spec ea eb f} {M2 : TM2Spec eb ec g}
    (h1 : IsLinM M1) (h2 : IsLinM M2) : IsLinM (TM2Spec.comp M1 M2) := by
  rcases h1 with ⟨C1, hC1⟩; rcases h2 with ⟨C2, hC2⟩
  refine ⟨(4 * C1 + 4 * C2 + 24) * (C1 + C2 + 4), fun x _ => ?_⟩
  rcases hC1 x trivial with ⟨ht1, hs1, ho1⟩
  rcases hC2 (f x) trivial with ⟨ht2, hs2, ho2⟩
  dsimp only at ht1 hs1 ho1 ht2 hs2 ho2 ⊢
  have hct := tm2Spec_comp_timeOf M1 M2 x
  have hcs := tm2Spec_comp_spaceOf_le M1 M2 x
  have hL : 1 ≤ (ea x).length + 1 := Nat.succ_pos _
  have hC1_le : (eb (f x)).length + 1 ≤ (C1 + 1) * ((ea x).length + 1) := by
    have : C1 * ((ea x).length + 1) + 1 ≤ (C1 + 1) * ((ea x).length + 1) := by nlinarith
    omega
  have hC2_le : (ec (g (f x))).length ≤ C2 * (C1 + 1) * ((ea x).length + 1) := by
    calc (ec (g (f x))).length ≤ C2 * ((eb (f x)).length + 1) := ho2
      _ ≤ C2 * ((C1 + 1) * ((ea x).length + 1)) := Nat.mul_le_mul_left C2 hC1_le
      _ = C2 * (C1 + 1) * ((ea x).length + 1) := by ring
  have hT2_le : M2.timeOf (f x) ≤ C2 * (C1 + 1) * ((ea x).length + 1) := by
    calc M2.timeOf (f x) ≤ C2 * ((eb (f x)).length + 1) := ht2
      _ ≤ C2 * ((C1 + 1) * ((ea x).length + 1)) := Nat.mul_le_mul_left C2 hC1_le
      _ = C2 * (C1 + 1) * ((ea x).length + 1) := by ring
  have hS2_le : M2.spaceOf (f x) ≤ C2 * (C1 + 1) * ((ea x).length + 1) := by
    calc M2.spaceOf (f x) ≤ C2 * ((eb (f x)).length + 1) := hs2
      _ ≤ C2 * ((C1 + 1) * ((ea x).length + 1)) := Nat.mul_le_mul_left C2 hC1_le
      _ = C2 * (C1 + 1) * ((ea x).length + 1) := by ring
  set L := (ea x).length + 1
  have hB1 : 6 * C1 + 6 * (C2 * (C1 + 1)) + 22 ≤ (4 * C1 + 4 * C2 + 24) * (C1 + C2 + 4) := by nlinarith
  have hB2 : 2 * C1 + 3 * (C2 * (C1 + 1)) + 5 ≤ (4 * C1 + 4 * C2 + 24) * (C1 + C2 + 4) := by nlinarith
  have hB3 : C2 * (C1 + 1) ≤ (4 * C1 + 4 * C2 + 24) * (C1 + C2 + 4) := by nlinarith
  have hM1 := Nat.mul_le_mul_right L hB1
  have hM2 := Nat.mul_le_mul_right L hB2
  have hM3 := Nat.mul_le_mul_right L hB3
  have hE1 : (6 * C1 + 6 * (C2 * (C1 + 1)) + 22) * L = 6 * (C1 * L) + 6 * (C2 * (C1 + 1) * L) + 22 * L := by ring
  have hE2 : (2 * C1 + 3 * (C2 * (C1 + 1)) + 5) * L = 2 * (C1 * L) + 3 * (C2 * (C1 + 1) * L) + 5 * L := by ring
  have hea : (ea x).length ≤ L := Nat.le_succ _
  have h1L : 18 ≤ 18 * L := by omega
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hct, ht1, ho1, hC2_le, hT2_le, hea, h1L, hE1, hM1]
  · linarith only [hcs, hs1, ho1, hC2_le, hS2_le, hea, hL, hE2, hM2]
  · linarith only [hC2_le, hM3]

private noncomputable def tmSpL := TM2Spec.comp tmSpToTuple (TM2Spec.fst spEncL spEncR)
private noncomputable def tmSpR := TM2Spec.comp tmSpToTuple (TM2Spec.snd spEncL spEncR)
private noncomputable def tmSpG12 := TM2Spec.comp tmSpL (TM2Spec.fst spEncG12 spEncG34)
private noncomputable def tmSpG34 := TM2Spec.comp tmSpL (TM2Spec.snd spEncG12 spEncG34)
private noncomputable def tmSpG1 := TM2Spec.comp tmSpG12 (TM2Spec.fst TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc)
private noncomputable def tmSpG2 := TM2Spec.comp tmSpG12 (TM2Spec.snd TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc)
private noncomputable def tmSpG3 := TM2Spec.comp tmSpG34 (TM2Spec.fst TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc)
private noncomputable def tmSpG4 := TM2Spec.comp tmSpG34 (TM2Spec.snd TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc)

noncomputable def tmSpN1 : TM2Spec paramsEnc natEnc (fun p => p.N1hat) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG1 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpW1 : TM2Spec paramsEnc natEnc (fun p => p.W1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG2 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpW2 : TM2Spec paramsEnc natEnc (fun p => p.W2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG2 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpW3 : TM2Spec paramsEnc natEnc (fun p => p.W3) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG2 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpQ : TM2Spec paramsEnc natEnc (fun p => p.Q) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG2 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpR1 : TM2Spec paramsEnc natEnc (fun p => p.R1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG3 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpR2 : TM2Spec paramsEnc natEnc (fun p => p.R2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG3 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpR3 : TM2Spec paramsEnc natEnc (fun p => p.R3) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG3 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpR4 : TM2Spec paramsEnc natEnc (fun p => p.R4) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG3 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpB1 : TM2Spec paramsEnc natEnc (fun p => p.B1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG4 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpB2 : TM2Spec paramsEnc natEnc (fun p => p.B2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG4 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpL1 : TM2Spec paramsEnc natEnc (fun p => p.L1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG4 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpn : TM2Spec paramsEnc natEnc (fun p => p.n) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG4 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmSpIrred : TM2Spec paramsEnc natEnc (fun p => p.irredF2) :=
  tmSpecCongr (TM2Spec.comp tmSpR (TM2Spec.snd TapeSubroutines.nat4Enc natEnc)) (fun _ => rfl)

private lemma isLinM_tmSpG1 : IsLinM tmSpG1 :=
  isLinM_comp (isLinM_comp (isLinM_comp isLinM_tmSpToTuple (hasTSO_fst _ _)) (hasTSO_fst _ _)) (hasTSO_fst _ _)
private lemma isLinM_tmSpG2 : IsLinM tmSpG2 :=
  isLinM_comp (isLinM_comp (isLinM_comp isLinM_tmSpToTuple (hasTSO_fst _ _)) (hasTSO_fst _ _)) (hasTSO_snd _ _)
private lemma isLinM_tmSpG3 : IsLinM tmSpG3 :=
  isLinM_comp (isLinM_comp (isLinM_comp isLinM_tmSpToTuple (hasTSO_fst _ _)) (hasTSO_snd _ _)) (hasTSO_fst _ _)
private lemma isLinM_tmSpG4 : IsLinM tmSpG4 :=
  isLinM_comp (isLinM_comp (isLinM_comp isLinM_tmSpToTuple (hasTSO_fst _ _)) (hasTSO_snd _ _)) (hasTSO_snd _ _)

lemma isLinM_tmSpN1 : IsLinM tmSpN1 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG1 (hasTSO_fst _ _)) (hasTSO_snd _ _))
lemma isLinM_tmSpW1 : IsLinM tmSpW1 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG2 (hasTSO_fst _ _)) (hasTSO_fst _ _))
lemma isLinM_tmSpW2 : IsLinM tmSpW2 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG2 (hasTSO_fst _ _)) (hasTSO_snd _ _))
lemma isLinM_tmSpW3 : IsLinM tmSpW3 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG2 (hasTSO_snd _ _)) (hasTSO_fst _ _))
lemma isLinM_tmSpQ : IsLinM tmSpQ := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG2 (hasTSO_snd _ _)) (hasTSO_snd _ _))
lemma isLinM_tmSpR1 : IsLinM tmSpR1 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG3 (hasTSO_fst _ _)) (hasTSO_fst _ _))
lemma isLinM_tmSpR2 : IsLinM tmSpR2 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG3 (hasTSO_fst _ _)) (hasTSO_snd _ _))
lemma isLinM_tmSpR3 : IsLinM tmSpR3 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG3 (hasTSO_snd _ _)) (hasTSO_fst _ _))
lemma isLinM_tmSpR4 : IsLinM tmSpR4 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG3 (hasTSO_snd _ _)) (hasTSO_snd _ _))
lemma isLinM_tmSpB1 : IsLinM tmSpB1 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG4 (hasTSO_fst _ _)) (hasTSO_fst _ _))
lemma isLinM_tmSpB2 : IsLinM tmSpB2 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG4 (hasTSO_fst _ _)) (hasTSO_snd _ _))
lemma isLinM_tmSpL1 : IsLinM tmSpL1 := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG4 (hasTSO_snd _ _)) (hasTSO_fst _ _))
lemma isLinM_tmSpn : IsLinM tmSpn := hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpG4 (hasTSO_snd _ _)) (hasTSO_snd _ _))
lemma isLinM_tmSpIrred : IsLinM tmSpIrred :=
  hasTSOOn_congr _ _ (isLinM_comp (isLinM_comp isLinM_tmSpToTuple (hasTSO_snd _ _)) (hasTSO_snd _ _))

attribute [irreducible] tmSpN1 tmSpW1 tmSpW2 tmSpW3 tmSpQ tmSpR1 tmSpR2 tmSpR3 tmSpR4
  tmSpB1 tmSpB2 tmSpL1 tmSpn tmSpIrred

/-- Derived Theorem 2 parameter bundle:
`((thm2BatchT p, thm2SmallCutoffN0 p), ((thm2OuterConvParams p, thm2NearConvParams p), (thm2NearE p, thm2NearL2 p)))`. -/
abbrev Thm2Derived := (ℕ × ℕ) × ((ConvParams × ConvParams) × (ℕ × ℕ))
abbrev thm2DerivedEnc : Thm2Derived → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc (pairBitEnc convParamsEnc convParamsEnc) nat2Enc)

def thm2DerivedFn (p : SieveParams) : Thm2Derived :=
  ((thm2BatchT p, thm2SmallCutoffN0 p),
    ((thm2OuterConvParams p, thm2NearConvParams p), (thm2NearE p, thm2NearL2 p)))

-- Clean `HasTSO` combinator algebra on `paramsEnc` with budgets `(DpT M, DpS M, DpO)`
private def dpL (p : SieveParams) : ℕ := (paramsEnc p).length + 1
private def dpT (M : MulSpec) (p : SieveParams) : ℕ :=
  (dpL p) ^ 2 + mulTimeBound M (200 * dpL p)
private def dpS (M : MulSpec) (p : SieveParams) : ℕ :=
  dpL p + mulTimeBound M (200 * dpL p) * maxPushCount M.tm

private abbrev DpMach (M : MulSpec) {β : Type} (eb : β → List Bool) (f : SieveParams → β) :=
  { m : TM2Spec paramsEnc eb f // HasTSO (dpT M) (dpS M) dpL m }

private lemma dpL_le_dpT (M : MulSpec) (p : SieveParams) : dpL p ≤ dpT M p := by
  have h1 : 1 ≤ dpL p := Nat.succ_pos _
  have hsq : dpL p ≤ (dpL p) ^ 2 := by nlinarith
  dsimp only [dpT]; omega

private lemma dpL_le_dpS (M : MulSpec) (p : SieveParams) : dpL p ≤ dpS M p := by
  dsimp only [dpS]; omega

private noncomputable def dp_of_isLin (M : MulSpec) {β : Type} {eb : β → List Bool} {f : SieveParams → β}
    (m : TM2Spec paramsEnc eb f) (hm : IsLinM m) : DpMach M eb f :=
  ⟨m, hasTSOOn_mono 1 (fun _ _ => trivial) (fun p _ => by simpa [dpL] using dpL_le_dpT M p)
    (fun p _ => by simpa [dpL] using dpL_le_dpS M p) (fun _ _ => by simp [dpL]) hm⟩

private noncomputable def dpConst (M : MulSpec) (c : ℕ) : DpMach M natEnc (fun _ => c) :=
  ⟨TM2Spec.const paramsEnc natEnc c,
    hasTSOOn_mono ((natEnc c).length + 1) (fun _ _ => trivial)
      (fun p _ => by
        have h1 := dpL_le_dpT M p; have h2 : 1 ≤ dpL p := Nat.succ_pos _
        dsimp only [dpL] at h1 h2 ⊢; nlinarith)
      (fun p _ => by
        have h1 := dpL_le_dpS M p; have h2 : 1 ≤ dpL p := Nat.succ_pos _
        dsimp only [dpL] at h1 h2 ⊢; nlinarith)
      (fun p _ => by have h2 : 1 ≤ dpL p := Nat.succ_pos _; nlinarith)
      (hasTSO_const paramsEnc natEnc c)⟩

private noncomputable def dpPair {M : MulSpec} {β γ : Type} {eb : β → List Bool} {ec : γ → List Bool}
    {f : SieveParams → β} {g : SieveParams → γ}
    (mf : DpMach M eb f) (mg : DpMach M ec g) :
    DpMach M (pairBitEnc eb ec) (fun p => (f p, g p)) :=
  ⟨TM2Spec.pair mf.1 mg.1,
    hasTSOOn_mono 8 (fun _ _ => trivial)
      (fun p _ => by have := dpL_le_dpT M p; have : 1 ≤ dpL p := Nat.succ_pos _; dsimp only [dpL] at *; omega)
      (fun p _ => by have := dpL_le_dpS M p; have : 1 ≤ dpL p := Nat.succ_pos _; dsimp only [dpL] at *; omega)
      (fun p _ => by have : 1 ≤ dpL p := Nat.succ_pos _; omega)
      (hasTSOOn_pair mf.2 mg.2)⟩

private noncomputable def dpCompLin {M : MulSpec} {β γ : Type} {eb : β → List Bool} {ec : γ → List Bool}
    {f : SieveParams → β} {g : β → γ}
    (mf : DpMach M eb f) (mg : TM2Spec eb ec g) (hg : IsLinM mg) :
    DpMach M ec (fun p => g (f p)) :=
  ⟨TM2Spec.comp mf.1 mg, by
    rcases mf.2 with ⟨Cf, hCf⟩
    refine hasTSOOn_mono (4 * Cf + 8) (fun _ _ => trivial) ?_ ?_ ?_
      (hasTSOOn_comp (fun _ _ => trivial) ⟨Cf, hCf⟩ hg)
    · intro p _
      have ho := (hCf p trivial).2.2
      have h1 := dpL_le_dpT M p; have h2 : 1 ≤ dpL p := Nat.succ_pos _
      dsimp only [dpL] at h1 h2 ho ⊢; nlinarith
    · intro p _
      have ho := (hCf p trivial).2.2
      have h1 := dpL_le_dpS M p; have h2 : 1 ≤ dpL p := Nat.succ_pos _
      dsimp only [dpL] at h1 h2 ho ⊢; nlinarith
    · intro p _
      have ho := (hCf p trivial).2.2; have h2 : 1 ≤ dpL p := Nat.succ_pos _; nlinarith⟩

private noncomputable def dpAdd {M : MulSpec} {f g : SieveParams → ℕ}
    (mf : DpMach M natEnc f) (mg : DpMach M natEnc g) : DpMach M natEnc (fun p => f p + g p) :=
  dpCompLin (dpPair mf mg) tmNatAdd hasTSO_tmNatAdd

private noncomputable def dpSub {M : MulSpec} {f g : SieveParams → ℕ}
    (mf : DpMach M natEnc f) (mg : DpMach M natEnc g) : DpMach M natEnc (fun p => f p - g p) :=
  dpCompLin (dpPair mf mg) tmNatSub hasTSO_tmNatSub

private noncomputable def dpBitLen {M : MulSpec} {f : SieveParams → ℕ}
    (mf : DpMach M natEnc f) : DpMach M natEnc (fun p => (natEnc (f p)).length) :=
  dpCompLin (g := fun n => (natEnc n).length) mf tmNatBitLen hasTSO_tmNatBitLen

private noncomputable def dpCond {M : MulSpec} {β : Type} {eb : β → List Bool}
    {c : SieveParams → Bool} {f g : SieveParams → β}
    (mc : DpMach M boolBitEnc c) (mf : DpMach M eb f) (mg : DpMach M eb g) :
    DpMach M eb (fun p => if c p then f p else g p) :=
  ⟨TM2Spec.cond mc.1 mf.1 mg.1, by
    have hmf : HasTSOOn (fun p => True ∧ c p = true) (dpT M) (dpS M) dpL mf.1 :=
      hasTSOOn_mono 1 (fun _ h => h.1) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) mf.2
    have hmg : HasTSOOn (fun p => True ∧ c p = false) (dpT M) (dpS M) dpL mg.1 :=
      hasTSOOn_mono 1 (fun _ h => h.1) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) mg.2
    exact hasTSOOn_mono 8 (fun _ _ => trivial)
      (fun p _ => by
        have := dpL_le_dpT M p; have : 1 ≤ dpL p := Nat.succ_pos _
        dsimp only [dpL] at *; split_ifs <;> omega)
      (fun p _ => by
        have := dpL_le_dpS M p; have : 1 ≤ dpL p := Nat.succ_pos _
        dsimp only [dpL] at *; split_ifs <;> omega)
      (fun p _ => by split_ifs <;> omega)
      (hasTSOOn_cond mc.2 hmf hmg)⟩

private noncomputable def dpMax {M : MulSpec} {f g : SieveParams → ℕ}
    (mf : DpMach M natEnc f) (mg : DpMach M natEnc g) : DpMach M natEnc (fun p => max (f p) (g p)) :=
  let mLe := dpCompLin (dpPair mf mg) tmNatLe hasTSO_tmNatLe
  let raw := dpCond mLe mg mf
  ⟨tmSpecCongr raw.1 (fun p => by
    dsimp only; by_cases h : f p ≤ g p
    · rw [decide_eq_true h, max_eq_right h]; rfl
    · rw [decide_eq_false h]; simp [max_eq_left (le_of_not_ge h)]),
    hasTSOOn_congr _ _ raw.2⟩

private noncomputable def dpMin {M : MulSpec} {f g : SieveParams → ℕ}
    (mf : DpMach M natEnc f) (mg : DpMach M natEnc g) : DpMach M natEnc (fun p => min (f p) (g p)) :=
  let mLe := dpCompLin (dpPair mf mg) tmNatLe hasTSO_tmNatLe
  let raw := dpCond mLe mf mg
  ⟨tmSpecCongr raw.1 (fun p => by
    dsimp only; by_cases h : f p ≤ g p
    · rw [decide_eq_true h, min_eq_left h]; rfl
    · rw [decide_eq_false h]; simp [min_eq_right (le_of_not_ge h)]),
    hasTSOOn_congr _ _ raw.2⟩

private noncomputable def dpDiv {M : MulSpec} {f g : SieveParams → ℕ}
    (mf : DpMach M natEnc f) (mg : DpMach M natEnc g) : DpMach M natEnc (fun p => f p / g p) :=
  let mPair := dpPair mf mg
  ⟨TM2Spec.comp mPair.1 tmNatDiv, by
    have hDivTSO : HasTSO (fun q : ℕ × ℕ => ((natEnc q.1).length + (natEnc q.2).length + 1) ^ 2)
        (fun q : ℕ × ℕ => (natEnc q.1).length + (natEnc q.2).length + 1)
        (fun q : ℕ × ℕ => (natEnc q.1).length + (natEnc q.2).length + 1) tmNatDiv := by
      refine ⟨10 ^ 9, fun q _ => ?_⟩
      dsimp only
      have ht := tmNatDiv_timeOf_le q
      have hs := tmNatDiv_spaceOf_le q
      have ho := natEnc_length_div_le q.1 q.2
      have h1 : 1 ≤ ((natEnc q.1).length + (natEnc q.2).length + 1) ^ 2 := by nlinarith
      exact ⟨by omega, by omega, by omega⟩
    rcases mf.2 with ⟨Cf, hCf⟩; rcases mg.2 with ⟨Cg, hCg⟩
    refine hasTSOOn_mono ((Cf + Cg + 4) ^ 2 + 4) (fun _ _ => trivial) ?_ ?_ ?_
      (hasTSOOn_comp (fun _ _ => trivial) mPair.2 hDivTSO)
    · intro p _
      have hof := (hCf p trivial).2.2; have hog := (hCg p trivial).2.2
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _
      have hL2 : dpL p ≤ (dpL p) ^ 2 := by nlinarith
      have hsum : (natEnc (f p)).length + (natEnc (g p)).length + 1 ≤ (Cf + Cg + 1) * dpL p := by nlinarith
      have hsq : ((natEnc (f p)).length + (natEnc (g p)).length + 1) ^ 2 ≤ (Cf + Cg + 1) ^ 2 * (dpL p) ^ 2 := by
        calc _ ≤ ((Cf + Cg + 1) * dpL p) ^ 2 := Nat.pow_le_pow_left hsum 2
          _ = (Cf + Cg + 1) ^ 2 * (dpL p) ^ 2 := by ring
      have hLT := dpL_le_dpT M p
      dsimp only [dpT, dpL] at hLT hL1 hL2 hsum hsq ⊢
      nlinarith
    · intro p _
      have hof := (hCf p trivial).2.2; have hog := (hCg p trivial).2.2
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _
      have hLS := dpL_le_dpS M p
      dsimp only [dpS, dpL] at hLS hL1 hof hog ⊢
      nlinarith
    · intro p _
      have hof := (hCf p trivial).2.2; have hog := (hCg p trivial).2.2
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _
      dsimp only; nlinarith⟩

private noncomputable def dpMul {M : MulSpec} {f g : SieveParams → ℕ}
    (hf_len : ∀ p, (natEnc (f p)).length + (natEnc (g p)).length + 2 ≤ 200 * dpL p)
    (mf : DpMach M natEnc f) (mg : DpMach M natEnc g) : DpMach M natEnc (fun p => f p * g p) :=
  let mPair := dpPair mf mg
  ⟨TM2Spec.comp mPair.1 (tmNatMul M), by
    rcases mf.2 with ⟨Cf, hCf⟩; rcases mg.2 with ⟨Cg, hCg⟩
    refine hasTSOOn_mono (4 * Cf + 4 * Cg + 16) (fun _ _ => trivial) ?_ ?_ ?_
      (hasTSOOn_comp (fun _ _ => trivial) mPair.2 (hasTSO_tmNatMul M))
    · intro p _
      have hof := (hCf p trivial).2.2; have hog := (hCg p trivial).2.2
      have hmo : mulTimeBound M ((natEnc (f p)).length + (natEnc (g p)).length) ≤ mulTimeBound M (200 * dpL p) :=
        mulTimeBound_mono M (by have := hf_len p; omega)
      have hLT := dpL_le_dpT M p; have hL1 : 1 ≤ dpL p := Nat.succ_pos _
      have hfgT : (natEnc (f p)).length + (natEnc (g p)).length ≤ (Cf + Cg) * dpT M p := by
        calc _ ≤ (Cf + Cg) * dpL p := by linarith
          _ ≤ (Cf + Cg) * dpT M p := Nat.mul_le_mul_left _ hLT
      have hmulT : (4 * Cf + 4 * Cg + 16) * dpT M p = 4 * ((Cf + Cg) * dpT M p) + 16 * dpT M p := by ring
      have hpe : (paramsEnc p).length ≤ dpL p := Nat.le_succ _
      have hmoT : mulTimeBound M ((natEnc (f p)).length + (natEnc (g p)).length) ≤ dpT M p :=
        le_trans hmo (by dsimp only [dpT]; omega)
      linarith only [hLT, hL1, hpe, hmoT, hfgT, hmulT]
    · intro p _
      have hof := (hCf p trivial).2.2; have hog := (hCg p trivial).2.2
      have hmo : mulTimeBound M ((natEnc (f p)).length + (natEnc (g p)).length) * maxPushCount M.tm ≤
          mulTimeBound M (200 * dpL p) * maxPushCount M.tm :=
        Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (by have := hf_len p; omega))
      have hLS := dpL_le_dpS M p; have hL1 : 1 ≤ dpL p := Nat.succ_pos _
      have hfgS : (natEnc (f p)).length + (natEnc (g p)).length ≤ (Cf + Cg) * dpS M p := by
        calc _ ≤ (Cf + Cg) * dpL p := by linarith
          _ ≤ (Cf + Cg) * dpS M p := Nat.mul_le_mul_left _ hLS
      have hmulS : (4 * Cf + 4 * Cg + 16) * dpS M p = 4 * ((Cf + Cg) * dpS M p) + 16 * dpS M p := by ring
      have hpe : (paramsEnc p).length ≤ dpL p := Nat.le_succ _
      have hmoS : mulTimeBound M ((natEnc (f p)).length + (natEnc (g p)).length) * maxPushCount M.tm ≤ dpS M p :=
        le_trans hmo (by dsimp only [dpS]; omega)
      linarith only [hLS, hL1, hpe, hmoS, hfgS, hmulS]
    · intro p _
      have hof := (hCf p trivial).2.2; have hog := (hCg p trivial).2.2
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _; dsimp only; linarith⟩

private noncomputable def dpISqrt {M : MulSpec} {f : SieveParams → ℕ}
    (mf : DpMach M natEnc f) : DpMach M natEnc (fun p => Nat.sqrt (f p)) :=
  ⟨TM2Spec.comp mf.1 tmNatISqrt, by
    have hSqTSO : HasTSO (fun n : ℕ => ((natEnc n).length + 1) ^ 2)
        (fun n : ℕ => (natEnc n).length + 1) (fun n : ℕ => (natEnc n).length + 1) tmNatISqrt := by
      refine ⟨10 ^ 9, fun n _ => ?_⟩
      dsimp only
      have ht := tmNatISqrt_timeOf_le n; have hs := tmNatISqrt_spaceOf_le n
      have ho : (natEnc (Nat.sqrt n)).length ≤ (natEnc n).length := natEnc_length_mono (Nat.sqrt_le_self n)
      have h1 : 1 ≤ ((natEnc n).length + 1) ^ 2 := by nlinarith
      exact ⟨by omega, by omega, by omega⟩
    rcases mf.2 with ⟨Cf, hCf⟩
    refine hasTSOOn_mono ((Cf + 4) ^ 2 + 4) (fun _ _ => trivial) ?_ ?_ ?_
      (hasTSOOn_comp (fun _ _ => trivial) mf.2 hSqTSO)
    · intro p _
      have hof := (hCf p trivial).2.2; have hL1 : 1 ≤ dpL p := Nat.succ_pos _
      have hsum : (natEnc (f p)).length + 1 ≤ (Cf + 1) * dpL p := by nlinarith
      have hsq : ((natEnc (f p)).length + 1) ^ 2 ≤ (Cf + 1) ^ 2 * (dpL p) ^ 2 := by
        calc _ ≤ ((Cf + 1) * dpL p) ^ 2 := Nat.pow_le_pow_left hsum 2
          _ = (Cf + 1) ^ 2 * (dpL p) ^ 2 := by ring
      have hLT := dpL_le_dpT M p
      dsimp only [dpT, dpL] at hLT hL1 hsum hsq ⊢; nlinarith
    · intro p _
      have hof := (hCf p trivial).2.2; have hL1 : 1 ≤ dpL p := Nat.succ_pos _
      have hLS := dpL_le_dpS M p; dsimp only [dpS, dpL] at hLS hL1 hof ⊢; nlinarith
    · intro p _
      have hof := (hCf p trivial).2.2; have hL1 : 1 ≤ dpL p := Nat.succ_pos _; nlinarith⟩

private noncomputable def dpTwoPow {M : MulSpec} {f : SieveParams → ℕ}
    (hf_val : ∀ p, f p ≤ 80 * dpL p)
    (mf : DpMach M natEnc f) : DpMach M natEnc (fun p => 2 ^ f p) :=
  let mPair := dpPair mf (dpConst M 1)
  let raw := TM2Spec.comp mPair.1 tmNatShiftL
  ⟨tmSpecCongr raw (fun p => by dsimp only [raw]; exact one_mul _), by
    rcases mf.2 with ⟨Cf, hCf⟩
    have hraw : HasTSO (dpT M) (dpS M) dpL raw :=
      hasTSOOn_mono (4 * Cf + 200) (fun _ _ => trivial)
        (fun p _ => by
          have hv := hf_val p; have hof := (hCf p trivial).2.2
          have h1 : (natEnc 1).length = 1 := natEnc_length_one
          have hLT := dpL_le_dpT M p; have hL1 : 1 ≤ dpL p := Nat.succ_pos _
          have hofT : (natEnc (f p)).length ≤ Cf * dpT M p := le_trans hof (Nat.mul_le_mul_left Cf hLT)
          have hvT : f p ≤ 80 * dpT M p := le_trans hv (Nat.mul_le_mul_left 80 hLT)
          dsimp only [dpL] at hLT hL1 hof hv hofT hvT ⊢; linarith)
        (fun p _ => by
          have hv := hf_val p; have hof := (hCf p trivial).2.2
          have h1 : (natEnc 1).length = 1 := natEnc_length_one
          have hLS := dpL_le_dpS M p; have hL1 : 1 ≤ dpL p := Nat.succ_pos _
          have hofS : (natEnc (f p)).length ≤ Cf * dpS M p := le_trans hof (Nat.mul_le_mul_left Cf hLS)
          have hvS : f p ≤ 80 * dpS M p := le_trans hv (Nat.mul_le_mul_left 80 hLS)
          dsimp only [dpL] at hLS hL1 hof hv hofS hvS ⊢; linarith)
        (fun p _ => by
          have hv := hf_val p; have hof := (hCf p trivial).2.2
          have h1 : (natEnc 1).length = 1 := natEnc_length_one
          have hL1 : 1 ≤ dpL p := Nat.succ_pos _; linarith)
        (hasTSOOn_comp (fun _ _ => trivial) mPair.2 hasTSO_tmNatShiftL)
    exact hasTSOOn_congr _ _ hraw⟩

private lemma sp_field_len_le_dpL (p : SieveParams) :
    (natEnc p.N1hat).length ≤ dpL p ∧ (natEnc p.W1).length ≤ dpL p ∧ (natEnc p.W2).length ≤ dpL p ∧
    (natEnc p.W3).length ≤ dpL p ∧ (natEnc p.Q).length ≤ dpL p ∧ (natEnc p.R1).length ≤ dpL p ∧
    (natEnc p.R2).length ≤ dpL p ∧ (natEnc p.R3).length ≤ dpL p ∧ (natEnc p.R4).length ≤ dpL p ∧
    (natEnc p.B1).length ≤ dpL p ∧ (natEnc p.B2).length ≤ dpL p ∧ (natEnc p.L1).length ≤ dpL p ∧
    (natEnc p.n).length ≤ dpL p ∧ (natEnc p.irredF2).length ≤ dpL p := by
  dsimp only [dpL, paramsEnc, paramsTupleEnc, paramsToTuple, TapeSubroutines.nat4Enc, nat2Enc]
  simp only [pairBitEnc_length]
  omega

/-- Single-pass bundled construction of `tmThm2DerivedParams M` with flat unconditional `HasTSO`! -/
private noncomputable def tmThm2DerivedParamsBundled (M : MulSpec) :
    DpMach M thm2DerivedEnc thm2DerivedFn := by
  let mN1 := dp_of_isLin M tmSpN1 isLinM_tmSpN1
  let mW1 := dp_of_isLin M tmSpW1 isLinM_tmSpW1
  let mW2 := dp_of_isLin M tmSpW2 isLinM_tmSpW2
  let mW3 := dp_of_isLin M tmSpW3 isLinM_tmSpW3
  let mQ := dp_of_isLin M tmSpQ isLinM_tmSpQ
  let mR2 := dp_of_isLin M tmSpR2 isLinM_tmSpR2
  let mR4 := dp_of_isLin M tmSpR4 isLinM_tmSpR4
  let mB1 := dp_of_isLin M tmSpB1 isLinM_tmSpB1
  let mB2 := dp_of_isLin M tmSpB2 isLinM_tmSpB2
  let mL1 := dp_of_isLin M tmSpL1 isLinM_tmSpL1
  let mn := dp_of_isLin M tmSpn isLinM_tmSpn
  let mIr := dp_of_isLin M tmSpIrred isLinM_tmSpIrred
  -- `bitN = |p.n| + 1`, `lenN1 = |p.N1hat|`
  let mBitN : DpMach M natEnc thm2ConvBitN := dpAdd (dpBitLen mn) (dpConst M 1)
  let mLenN1 := dpBitLen mN1
  -- `thm2BatchT p`
  let mExp60 := dpMul (fun p => by
      have h60 : (natEnc 60).length ≤ 6 := by decide
      have h1 := (sp_field_len_le_dpL p).1
      have h2 := natEnc_length_le_self (natEnc p.N1hat).length
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _; omega) (dpConst M 60) mLenN1
  let mDenomT := dpTwoPow (fun p => by
      have h1 := (sp_field_len_le_dpL p).1; omega) mExp60
  let m2L4 := dpAdd (dpAdd mBitN mBitN) (dpConst M 4)
  let mBatchT : DpMach M natEnc thm2BatchT :=
    let raw := dpMin mn (dpMax m2L4 (dpAdd (dpDiv mn mDenomT) (dpConst M 1)))
    ⟨tmSpecCongr raw.1 (fun p => by unfold thm2BatchT; simp [two_mul]), hasTSOOn_congr _ _ raw.2⟩
  -- `thm2SmallCutoffN0 p`
  let mW3Eq0 := dpCompLin (dpPair mW3 (dpConst M 0)) tmNatEq hasTSO_tmNatEq
  let mTgt := dpMax (dpConst M 3) (dpAdd (dpISqrt mn) (dpConst M 1))
  let mQ0 := dpDiv (dpSub (dpAdd mTgt mW3) (dpConst M 1)) mW3
  let mN0Else := dpMul (fun p => by
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _
      have hW3 := (sp_field_len_le_dpL p).2.2.2.1
      have hn := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.2.2.2.2.1
      have hsq : (natEnc (Nat.sqrt p.n)).length ≤ dpL p := le_trans (natEnc_length_mono (Nat.sqrt_le_self _)) hn
      have h3 : (natEnc 3).length ≤ 2 := by decide
      have ht : (natEnc (max 3 (Nat.sqrt p.n + 1))).length ≤ dpL p + 2 := by
        by_cases h : 3 ≤ Nat.sqrt p.n + 1
        · rw [max_eq_right h]; have := natEnc_length_add_le (Nat.sqrt p.n) 1; rw [natEnc_length_one] at this; omega
        · rw [max_eq_left (by omega)]; omega
      have hadd := natEnc_length_add_le (max 3 (Nat.sqrt p.n + 1)) p.W3
      have hsub := natEnc_length_sub_le (max 3 (Nat.sqrt p.n + 1) + p.W3) 1
      have hdiv := natEnc_length_div_le (max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) p.W3
      omega) mQ0 mW3
  let mN0 : DpMach M natEnc thm2SmallCutoffN0 :=
    let raw := dpCond mW3Eq0 (dpConst M 0) mN0Else
    ⟨tmSpecCongr raw.1 (fun p => by unfold thm2SmallCutoffN0; by_cases h : p.W3 = 0 <;> simp [h]),
      hasTSOOn_congr _ _ raw.2⟩
  -- Common `B2 * R4`, `thm2ConvB`, `thm2ConvB3`
  let mB2R4 := dpMul (fun p => by
      have h1 := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.2.2.1
      have h2 := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.1
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _; omega) mB2 mR4
  let mB2R4_len : ∀ p, (natEnc (p.B2 * p.R4)).length ≤ 2 * dpL p := fun p => by
    have := natEnc_length_mul_le p.B2 p.R4
    have h1 := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.2.2.1
    have h2 := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.1; omega
  let m12BitN := dpMul (fun p => by
      have h12 : (natEnc 12).length ≤ 4 := by decide
      have hn := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.2.2.2.2.1
      have ha := natEnc_length_add_le (natEnc p.n).length 1
      have hl := natEnc_length_le_self (natEnc p.n).length
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _; rw [natEnc_length_one] at ha; unfold thm2ConvBitN; omega) (dpConst M 12) mBitN
  let mConvB : DpMach M natEnc thm2ConvB :=
    let raw := dpAdd (dpAdd m12BitN (dpAdd mB2R4 mB2R4)) (dpConst M 80)
    ⟨tmSpecCongr raw.1 (fun p => by unfold thm2ConvB; ring), hasTSOOn_congr _ _ raw.2⟩
  let m20BitN := dpMul (fun p => by
      have h20 : (natEnc 20).length ≤ 5 := by decide
      have hn := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.2.2.2.2.1
      have ha := natEnc_length_add_le (natEnc p.n).length 1
      have hl := natEnc_length_le_self (natEnc p.n).length
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _; rw [natEnc_length_one] at ha; unfold thm2ConvBitN; omega) (dpConst M 20) mBitN
  let m4B2R4 := dpAdd (dpAdd mB2R4 mB2R4) (dpAdd mB2R4 mB2R4)
  let mConvB3 : DpMach M natEnc thm2ConvB3 :=
    let raw := dpAdd (dpAdd (dpAdd (dpAdd mConvB mConvB) m20BitN) m4B2R4) (dpConst M 100)
    ⟨tmSpecCongr raw.1 (fun p => by unfold thm2ConvB3; ring), hasTSOOn_congr _ _ raw.2⟩
  -- `B2 * W3` and `thm2OuterConvParams`
  let mB2W3 := dpMul (fun p => by
      have h1 := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.2.2.1
      have h2 := (sp_field_len_le_dpL p).2.2.2.1
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _; omega) mB2 mW3
  let mOutP := dpCond (dpCompLin (dpPair mB2W3 (dpConst M 0)) tmNatEq hasTSO_tmNatEq)
    (dpConst M 1) (dpMax (dpConst M 1) (dpDiv (dpAdd mL1 mL1) mB2W3))
  let mOutS := dpMax (dpConst M 2) (dpBitLen (dpAdd mOutP mOutP))
  let mG12 := dpPair (dpPair mW1 mQ) (dpPair mB2 mR4)
  let mTail := dpPair (dpPair mB1 mR2) (dpPair mIr mW2)
  let mOuterCp : DpMach M convParamsEnc thm2OuterConvParams :=
    let raw := dpPair (dpPair mG12 (dpPair (dpPair mOutP mOutS) (dpPair mConvB mConvB3))) mTail
    ⟨tmSpecCongr raw.1 (fun p => by
      unfold thm2OuterConvParams; dsimp only; rw [← two_mul p.L1]
      by_cases h : p.B2 * p.W3 = 0 <;> simp [h, two_mul]), hasTSOOn_congr _ _ raw.2⟩
  -- `thm2NearE`, `thm2NearP`, `thm2NearL2`, `thm2NearConvParams`
  let m10LenN1 := dpMul (fun p => by
      have h10 : (natEnc 10).length ≤ 4 := by decide
      have h1 := (sp_field_len_le_dpL p).1
      have h2 := natEnc_length_le_self (natEnc p.N1hat).length
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _; omega) (dpConst M 10) mLenN1
  let mNearE : DpMach M natEnc thm2NearE := dpMax (dpConst M 1) (dpAdd m10LenN1 (dpConst M 2))
  let mTwoE := dpTwoPow (fun p => by
      have h1 := (sp_field_len_le_dpL p).1; have hL1 : 1 ≤ dpL p := Nat.succ_pos _
      unfold thm2NearE; omega) mNearE
  let mTwoE_len : ∀ p, (natEnc (2 ^ thm2NearE p)).length ≤ 14 * dpL p := fun p => by
    have h1 := (sp_field_len_le_dpL p).1; have hL1 : 1 ≤ dpL p := Nat.succ_pos _
    rw [natEnc_length_eq_log2_add_one (by positivity), Nat.log_pow (by decide : 1 < 2)]
    unfold thm2NearE; omega
  let m2TwoE := dpAdd mTwoE mTwoE
  let mUnit := dpMul (fun p => by
      have ha := natEnc_length_add_le (2 ^ thm2NearE p) (2 ^ thm2NearE p)
      have hb := natEnc_length_mul_le p.B2 p.W3
      have h1 := mTwoE_len p
      have h2 := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.2.2.1
      have h3 := (sp_field_len_le_dpL p).2.2.2.1
      have hL1 : 1 ≤ dpL p := Nat.succ_pos _; omega) m2TwoE mB2W3
  let m4L1 := dpAdd (dpAdd mL1 mL1) (dpAdd mL1 mL1)
  let mNearP_q := dpMax (dpConst M 1) (dpDiv (dpSub (dpAdd m4L1 mUnit) (dpConst M 1)) mUnit)
  let mNearP : DpMach M natEnc thm2NearP :=
    let raw := dpCond (dpCompLin (dpPair mUnit (dpConst M 0)) tmNatEq hasTSO_tmNatEq)
      (dpConst M 2) (dpAdd mNearP_q mNearP_q)
    ⟨tmSpecCongr raw.1 (fun p => by
      unfold thm2NearP; dsimp only
      have h4 : p.L1 + p.L1 + (p.L1 + p.L1) = 4 * p.L1 := by ring
      have hu : (2 ^ thm2NearE p + 2 ^ thm2NearE p) * (p.B2 * p.W3) = 2 * 2 ^ thm2NearE p * p.B2 * p.W3 := by ring
      rw [h4, hu]; by_cases h : 2 * 2 ^ thm2NearE p * p.B2 * p.W3 = 0
      · simp [h]
      · simp [h, ← two_mul]),
      hasTSOOn_congr _ _ raw.2⟩
  let mNearS := dpMax (dpConst M 2) (dpBitLen (dpAdd mNearP mNearP))
  let mNearCp : DpMach M convParamsEnc thm2NearConvParams :=
    let raw := dpPair (dpPair mG12 (dpPair (dpPair mNearP mNearS) (dpPair mConvB mConvB3))) mTail
    ⟨tmSpecCongr raw.1 (fun p => by unfold thm2NearConvParams; dsimp only; rw [← two_mul]),
      hasTSOOn_congr _ _ raw.2⟩
  let mNearL2 : DpMach M natEnc thm2NearL2 :=
    let raw := dpMul (fun p => by
        have hL1 : 1 ≤ dpL p := Nat.succ_pos _
        have hL1_l := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.2.2.2.1
        have hB2_l := (sp_field_len_le_dpL p).2.2.2.2.2.2.2.2.2.2.1
        have hW3_l := (sp_field_len_le_dpL p).2.2.2.1
        have hBW := natEnc_length_mul_le p.B2 p.W3
        have hP_l : (natEnc (thm2NearP p)).length ≤ 25 * dpL p := by
          unfold thm2NearP; dsimp only; split_ifs
          · have : (natEnc 2).length = 2 := rfl; omega
          · set u := 2 * 2 ^ thm2NearE p * p.B2 * p.W3
            have hu_l : (natEnc u).length ≤ 20 * dpL p := by
              have h1 := mTwoE_len p
              have hm1 := natEnc_length_mul_le 2 (2 ^ thm2NearE p)
              have hm2 := natEnc_length_mul_le (2 * 2 ^ thm2NearE p) p.B2
              have hm3 := natEnc_length_mul_le (2 * 2 ^ thm2NearE p * p.B2) p.W3
              have h2l : (natEnc 2).length = 2 := rfl
              dsimp only [u]; omega
            have h4l : (natEnc (4 * p.L1)).length ≤ dpL p + 3 := by
              have hm := natEnc_length_mul_le 4 p.L1; have h4 : (natEnc 4).length = 3 := rfl; omega
            have hdiv := natEnc_length_div_le (4 * p.L1 + u - 1) u
            have hsub := natEnc_length_sub_le (4 * p.L1 + u) 1
            have hadd := natEnc_length_add_le (4 * p.L1) u
            have hm2 := natEnc_length_mul_le 2 (max 1 ((4 * p.L1 + u - 1) / u))
            have h2l : (natEnc 2).length = 2 := rfl
            by_cases h1 : 1 ≤ (4 * p.L1 + u - 1) / u
            · rw [max_eq_right h1] at hm2 ⊢; omega
            · rw [max_eq_left (by omega)] at hm2 ⊢; rw [natEnc_length_one] at hm2; omega
        omega) mNearP mB2W3
    ⟨tmSpecCongr raw.1 (fun p => by unfold thm2NearL2; ring), hasTSOOn_congr _ _ raw.2⟩
  exact dpPair (dpPair mBatchT mN0) (dpPair (dpPair mOuterCp mNearCp) (dpPair mNearE mNearL2))

/-- Deterministic `FinTM2` machine computing all derived Theorem 2 parameters from `p : SieveParams`. -/
noncomputable def tmThm2DerivedParams (M : MulSpec) :
    TM2Spec paramsEnc thm2DerivedEnc thm2DerivedFn :=
  (tmThm2DerivedParamsBundled M).1

theorem tmThm2DerivedParams_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ p : SieveParams,
      let L := (paramsEnc p).length + 1
      (tmThm2DerivedParams M).timeOf p ≤ C * (L ^ 2 + mulTimeBound M (200 * L)) ∧
      (tmThm2DerivedParams M).spaceOf p ≤ C * (L + mulTimeBound M (200 * L) * maxPushCount M.tm) ∧
      (thm2DerivedEnc (thm2DerivedFn p)).length ≤ C * L := by
  rcases (tmThm2DerivedParamsBundled M).2 with ⟨C, hC⟩
  exact ⟨C, fun p => hC p trivial⟩

attribute [irreducible] tmThm2DerivedParams

/-! ## Section 3: `tmThm2S0EpochsRev`, `tmSliceS0Tape`, `tmThm2FinishGaps`, `tmThm2Fallback` -/

-- Shared clean composition/pair accounting lemmas (matching `tm2Spec_pair_timeOf` & `tm2Spec_comp_timeOf`)
lemma th2_pair_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M1 : TM2Spec ea eb f) (M2 : TM2Spec ea ec g) (x : α)
    {t1 s1 t2 s2 lx l1 l2 : ℕ}
    (ht1 : M1.timeOf x ≤ t1) (hs1 : M1.spaceOf x ≤ s1) (ht2 : M2.timeOf x ≤ t2) (hs2 : M2.spaceOf x ≤ s2)
    (hlx : (ea x).length ≤ lx) (hl1 : (eb (f x)).length ≤ l1) (hl2 : (ec (g x)).length ≤ l2) :
    (TM2Spec.pair M1 M2).timeOf x ≤ 4 * t1 + 4 * t2 + 12 * lx + 12 * l1 + 12 * l2 + 50 ∧
    (TM2Spec.pair M1 M2).spaceOf x ≤ 2 * s1 + 2 * s2 + 4 * lx + 4 * l1 + 4 * l2 + 20 ∧
    (pairBitEnc eb ec (f x, g x)).length ≤ 2 * l1 + l2 + 2 := by
  have hpt := tm2Spec_pair_timeOf M1 M2 x
  have hps := tm2Spec_pair_spaceOf_le M1 M2 x
  have hpl := pairBitEnc_length eb ec (f x, g x)
  dsimp only at hpl
  exact ⟨by rw [hpt]; omega, by omega, by omega⟩

lemma th2_comp_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M1 : TM2Spec ea eb f) (M2 : TM2Spec eb ec g) (x : α)
    {t1 s1 t2 s2 lx l1 l2 : ℕ}
    (ht1 : M1.timeOf x ≤ t1) (hs1 : M1.spaceOf x ≤ s1) (ht2 : M2.timeOf (f x) ≤ t2) (hs2 : M2.spaceOf (f x) ≤ s2)
    (hlx : (ea x).length ≤ lx) (hl1 : (eb (f x)).length ≤ l1) (hl2 : (ec (g (f x))).length ≤ l2) :
    (TM2Spec.comp M1 M2).timeOf x ≤ 2 * t1 + 2 * t2 + 4 * lx + 4 * l1 + 4 * l2 + 20 ∧
    (TM2Spec.comp M1 M2).spaceOf x ≤ s1 + s2 + 2 * lx + 2 * l1 + 2 * l2 + 10 := by
  have hct := tm2Spec_comp_timeOf M1 M2 x
  have hcs := tm2Spec_comp_spaceOf_le M1 M2 x
  exact ⟨by rw [hct]; omega, by omega⟩

lemma th2_fst_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β)
    {L : ℕ} (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.fst ea eb).timeOf p ≤ 8 * L + 20 ∧ (TM2Spec.fst ea eb).spaceOf p ≤ 8 * L + 20 := by
  have hp := pairBitEnc_length ea eb p
  rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; omega

lemma th2_snd_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β)
    {L : ℕ} (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.snd ea eb).timeOf p ≤ 8 * L + 20 ∧ (TM2Spec.snd ea eb).spaceOf p ≤ 8 * L + 20 := by
  have hp := pairBitEnc_length ea eb p
  rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; omega

lemma th2_const_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) (x : α)
    {lx lc : ℕ} (hlx : (ea x).length ≤ lx) (hlc : (eb c).length ≤ lc) :
    (TM2Spec.const ea eb c).timeOf x ≤ 8 * lx + 8 * lc + 20 ∧
    (TM2Spec.const ea eb c).spaceOf x ≤ 8 * lx + 8 * lc + 20 := by
  rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]; omega

-- Pure fold step computing `thm2S0EpochsRevAux` from `n0` upwards, prepending to `acc`!
private abbrev EpFoldSt := (Bool × ℕ) × (ℕ × List (ℕ × ℕ))
private abbrev epFoldStEnc : EpFoldSt → List Bool :=
  pairBitEnc (pairBitEnc boolBitEnc natEnc) (pairBitEnc natEnc (listBitEnc nat2Enc))

private def epStepFn (q : EpFoldSt × ℕ) : EpFoldSt :=
  let st := q.1
  let done := st.1.1; let L1 := st.1.2
  let lo := st.2.1; let acc := st.2.2
  if done || decide (lo = 0) || decide (L1 ≤ lo) then st
  else if decide (L1 ≤ 5 * lo) then ((true, L1), (lo, (lo, L1) :: acc))
  else ((false, L1), (4 * lo, (lo, 4 * lo) :: acc))

private lemma epFold_eq_thm2S0EpochsRevAux :
    ∀ (fuel lo L1 : ℕ) (acc : List (ℕ × ℕ)),
      ((List.range fuel).foldl (fun st i => epStepFn (st, i)) ((false, L1), (lo, acc))).2.2 =
        thm2S0EpochsRevAux lo L1 fuel ++ acc := by
  intro fuel; induction fuel with
  | zero => intro lo L1 acc; simp [thm2S0EpochsRevAux]
  | succ fuel ih =>
    intro lo L1 acc
    rw [list_range_succ', List.foldl_cons]
    have hmap_ind : ∀ (xs : List ℕ) (f : ℕ → ℕ) (st : EpFoldSt),
        (xs.map f).foldl (fun s i => epStepFn (s, i)) st = xs.foldl (fun s i => epStepFn (s, i)) st := by
      intro xs f; induction xs with
      | nil => intro _; rfl
      | cons _ tl ih2 => intro st; simp only [List.map_cons, List.foldl_cons]; exact ih2 _
    rw [hmap_ind]
    dsimp only [thm2S0EpochsRevAux]
    by_cases hstop : lo = 0 ∨ L1 ≤ lo
    · have hc : (false || decide (lo = 0) || decide (L1 ≤ lo)) = true := by
        rcases hstop with h1 | h2
        · simp [h1]
        · simp [h2]
      have hst0 : epStepFn (((false, L1), (lo, acc)), 0) = ((false, L1), (lo, acc)) := by
        dsimp only [epStepFn]; rw [hc]; rfl
      rw [hst0]; simp only [hstop, ↓reduceIte, List.nil_append]
      have hconst : ∀ (xs : List ℕ), (xs.foldl (fun s i => epStepFn (s, i)) ((false, L1), (lo, acc))).2.2 = acc := by
        intro xs; induction xs with
        | nil => rfl
        | cons x tl ih3 =>
          simp only [List.foldl_cons]
          have hsx : epStepFn (((false, L1), (lo, acc)), x) = ((false, L1), (lo, acc)) := by
            dsimp only [epStepFn]; rw [hc]; rfl
          rw [hsx]; exact ih3
      exact hconst _
    · have hc : (false || decide (lo = 0) || decide (L1 ≤ lo)) = false := by
        push Not at hstop; simp [hstop.1, Nat.not_le.mpr hstop.2]
      simp only [hstop, ↓reduceIte]
      by_cases h5 : L1 ≤ 5 * lo
      · have hst0 : epStepFn (((false, L1), (lo, acc)), 0) = ((true, L1), (lo, (lo, L1) :: acc)) := by
          dsimp only [epStepFn]; rw [hc, decide_eq_true h5]; rfl
        rw [hst0]; simp only [h5, ↓reduceIte, List.singleton_append]
        have hdone : ∀ (xs : List ℕ) (a : List (ℕ × ℕ)),
            (xs.foldl (fun s i => epStepFn (s, i)) ((true, L1), (lo, a))).2.2 = a := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons x tl ih3 =>
            intro a; simp only [List.foldl_cons]
            have hsx : epStepFn (((true, L1), (lo, a)), x) = ((true, L1), (lo, a)) := by
              dsimp only [epStepFn]; simp
            rw [hsx]; exact ih3 a
        exact hdone _ _
      · have hst0 : epStepFn (((false, L1), (lo, acc)), 0) = ((false, L1), (4 * lo, (lo, 4 * lo) :: acc)) := by
          dsimp only [epStepFn]; rw [hc, decide_eq_false h5]; rfl
        rw [hst0]; simp only [h5, ↓reduceIte]
        rw [ih (4 * lo) L1 ((lo, 4 * lo) :: acc)]; simp [List.append_assoc]

private noncomputable def tmEpStep : TM2Spec (pairBitEnc epFoldStEnc natEnc) epFoldStEnc epStepFn :=
  let eIn := pairBitEnc epFoldStEnc natEnc
  let mSt := TM2Spec.fst epFoldStEnc natEnc
  let mDL := TM2Spec.comp mSt (TM2Spec.fst (pairBitEnc boolBitEnc natEnc) (pairBitEnc natEnc (listBitEnc nat2Enc)))
  let mLA := TM2Spec.comp mSt (TM2Spec.snd (pairBitEnc boolBitEnc natEnc) (pairBitEnc natEnc (listBitEnc nat2Enc)))
  let mDone := TM2Spec.comp mDL (TM2Spec.fst boolBitEnc natEnc)
  let mL1 := TM2Spec.comp mDL (TM2Spec.snd boolBitEnc natEnc)
  let mLo := TM2Spec.comp mLA (TM2Spec.fst natEnc (listBitEnc nat2Enc))
  let mAcc := TM2Spec.comp mLA (TM2Spec.snd natEnc (listBitEnc nat2Enc))
  let mLo0 := TM2Spec.comp (TM2Spec.pair mLo (TM2Spec.const eIn natEnc 0)) tmNatEq
  let mL1Lo := TM2Spec.comp (TM2Spec.pair mL1 mLo) tmNatLe
  let m2Lo := TM2Spec.comp (TM2Spec.pair mLo mLo) tmNatAdd
  let m4Lo := TM2Spec.comp (TM2Spec.pair m2Lo m2Lo) tmNatAdd
  let m5Lo := TM2Spec.comp (TM2Spec.pair m4Lo mLo) tmNatAdd
  let mLe5 := TM2Spec.comp (TM2Spec.pair mL1 m5Lo) tmNatLe
  let mBr5 := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const eIn boolBitEnc true) mL1)
    (TM2Spec.pair mLo (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mLo mL1) mAcc) (tmListCons nat2Enc)))
  let mBr4 := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const eIn boolBitEnc false) mL1)
    (TM2Spec.pair m4Lo (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mLo m4Lo) mAcc) (tmListCons nat2Enc)))
  let mActive := TM2Spec.cond mLe5 mBr5 mBr4
  let raw := TM2Spec.cond mDone mSt (TM2Spec.cond mLo0 mSt (TM2Spec.cond mL1Lo mSt mActive))
  tmSpecCongr raw (fun q => by
    change (if q.1.1.1 = true then q.1
      else if decide (q.1.2.1 = 0) = true then q.1
      else if decide (q.1.1.2 ≤ q.1.2.1) = true then q.1
      else if decide (q.1.1.2 ≤ q.1.2.1 + q.1.2.1 + (q.1.2.1 + q.1.2.1) + q.1.2.1) = true then
        ((true, q.1.1.2), (q.1.2.1, (q.1.2.1, q.1.1.2) :: q.1.2.2))
      else ((false, q.1.1.2), (q.1.2.1 + q.1.2.1 + (q.1.2.1 + q.1.2.1),
        (q.1.2.1, q.1.2.1 + q.1.2.1 + (q.1.2.1 + q.1.2.1)) :: q.1.2.2))) = epStepFn q
    dsimp only [epStepFn]
    have h4 : q.1.2.1 + q.1.2.1 + (q.1.2.1 + q.1.2.1) = 4 * q.1.2.1 := by ring
    have h5 : q.1.2.1 + q.1.2.1 + (q.1.2.1 + q.1.2.1) + q.1.2.1 = 5 * q.1.2.1 := by ring
    rw [h5, h4]
    cases q.1.1.1 <;> by_cases h0 : q.1.2.1 = 0 <;> by_cases hl : q.1.1.2 ≤ q.1.2.1 <;>
      by_cases h5c : q.1.1.2 ≤ 5 * q.1.2.1 <;> simp [h0, hl, h5c])

private lemma isLinM_tmEpStep : IsLinM tmEpStep := by
  unfold tmEpStep
  refine hasTSOOn_congr _ _ ?_
  have hSt : IsLinM (TM2Spec.fst epFoldStEnc natEnc) := hasTSO_fst _ _
  have hDL := isLinM_comp hSt (hasTSO_fst _ _)
  have hLA := isLinM_comp hSt (hasTSO_snd _ _)
  have hDone := isLinM_comp hDL (hasTSO_fst _ _)
  have hL1 := isLinM_comp hDL (hasTSO_snd _ _)
  have hLo := isLinM_comp hLA (hasTSO_fst _ _)
  have hAcc := isLinM_comp hLA (hasTSO_snd _ _)
  have hPairLin : ∀ {β γ : Type} {eb : β → List Bool} {ec : γ → List Bool}
      {f : EpFoldSt × ℕ → β} {g : EpFoldSt × ℕ → γ}
      {Mf : TM2Spec (pairBitEnc epFoldStEnc natEnc) eb f}
      {Mg : TM2Spec (pairBitEnc epFoldStEnc natEnc) ec g},
      IsLinM Mf → IsLinM Mg → IsLinM (TM2Spec.pair Mf Mg) := by
    intro β γ eb ec f g Mf Mg hf hg
    exact hasTSOOn_mono 8 (fun _ _ => trivial) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)
      (hasTSOOn_pair hf hg)
  have hConstLin : ∀ {β : Type} (eb : β → List Bool) (b : β),
      IsLinM (TM2Spec.const (pairBitEnc epFoldStEnc natEnc) eb b) := by
    intro β eb b
    exact hasTSOOn_mono ((eb b).length + 1) (fun _ _ => trivial)
      (fun x _ => by have : 1 ≤ (pairBitEnc epFoldStEnc natEnc x).length + 1 := Nat.succ_pos _; nlinarith)
      (fun x _ => by have : 1 ≤ (pairBitEnc epFoldStEnc natEnc x).length + 1 := Nat.succ_pos _; nlinarith)
      (fun x _ => by have : 1 ≤ (pairBitEnc epFoldStEnc natEnc x).length + 1 := Nat.succ_pos _; nlinarith)
      (hasTSO_const _ eb b)
  have hCondLin : ∀ {β : Type} {eb : β → List Bool} {p : EpFoldSt × ℕ → Bool} {f g : EpFoldSt × ℕ → β}
      {Mp : TM2Spec (pairBitEnc epFoldStEnc natEnc) boolBitEnc p}
      {Mf : TM2Spec (pairBitEnc epFoldStEnc natEnc) eb f}
      {Mg : TM2Spec (pairBitEnc epFoldStEnc natEnc) eb g},
      IsLinM Mp → IsLinM Mf → IsLinM Mg → IsLinM (TM2Spec.cond Mp Mf Mg) := by
    intro β eb p f g Mp Mf Mg hp hf hg
    have hmf : HasTSOOn (fun x => True ∧ p x = true)
        (fun x => (pairBitEnc epFoldStEnc natEnc x).length + 1)
        (fun x => (pairBitEnc epFoldStEnc natEnc x).length + 1)
        (fun x => (pairBitEnc epFoldStEnc natEnc x).length + 1) Mf :=
      hasTSOOn_mono 1 (fun _ h => h.1) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) hf
    have hmg : HasTSOOn (fun x => True ∧ p x = false)
        (fun x => (pairBitEnc epFoldStEnc natEnc x).length + 1)
        (fun x => (pairBitEnc epFoldStEnc natEnc x).length + 1)
        (fun x => (pairBitEnc epFoldStEnc natEnc x).length + 1) Mg :=
      hasTSOOn_mono 1 (fun _ h => h.1) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) hg
    exact hasTSOOn_mono 8 (fun _ _ => trivial)
      (fun _ _ => by split_ifs <;> omega) (fun _ _ => by split_ifs <;> omega)
      (fun _ _ => by split_ifs <;> omega)
      (hasTSOOn_cond hp hmf hmg)
  have hLo0 := isLinM_comp (hPairLin hLo (hConstLin natEnc 0)) hasTSO_tmNatEq
  have hL1Lo := isLinM_comp (hPairLin hL1 hLo) hasTSO_tmNatLe
  have h2Lo := isLinM_comp (hPairLin hLo hLo) hasTSO_tmNatAdd
  have h4Lo := isLinM_comp (hPairLin h2Lo h2Lo) hasTSO_tmNatAdd
  have h5Lo := isLinM_comp (hPairLin h4Lo hLo) hasTSO_tmNatAdd
  have hLe5 := isLinM_comp (hPairLin hL1 h5Lo) hasTSO_tmNatLe
  have hBr5 := hPairLin (hPairLin (hConstLin boolBitEnc true) hL1)
    (hPairLin hLo (isLinM_comp (hPairLin (hPairLin hLo hL1) hAcc) (hasTSO_tmListCons nat2Enc)))
  have hBr4 := hPairLin (hPairLin (hConstLin boolBitEnc false) hL1)
    (hPairLin h4Lo (isLinM_comp (hPairLin (hPairLin hLo h4Lo) hAcc) (hasTSO_tmListCons nat2Enc)))
  exact hCondLin hDone hSt (hCondLin hLo0 hSt (hCondLin hL1Lo hSt (hCondLin hLe5 hBr5 hBr4)))

attribute [irreducible] tmEpStep

/-- Deterministic `FinTM2` machine computing `(n0, L1) ↦ thm2S0EpochsRev n0 L1` in `O(W^3)` time
and `O(W^2)` space. -/
noncomputable def tmThm2S0EpochsRev :
    TM2Spec nat2Enc (listBitEnc nat2Enc) (fun q => thm2S0EpochsRev q.1 q.2) :=
  let mN0 := TM2Spec.fst natEnc natEnc
  let mL1 := TM2Spec.snd natEnc natEnc
  let mSt0 := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc false) mL1)
    (TM2Spec.pair mN0 (TM2Spec.const nat2Enc (listBitEnc nat2Enc) []))
  let mFuel := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mL1 tmNatBitLen) (TM2Spec.const nat2Enc natEnc 2)) tmNatAdd
  let mRng := TM2Spec.comp mFuel tmRange
  let mFold := TM2Spec.comp (TM2Spec.pair mSt0 mRng) (tmListFoldl epFoldStEnc natEnc epStepFn tmEpStep)
  let mOut := TM2Spec.comp (TM2Spec.comp mFold (TM2Spec.snd (pairBitEnc boolBitEnc natEnc) (pairBitEnc natEnc (listBitEnc nat2Enc))))
    (TM2Spec.snd natEnc (listBitEnc nat2Enc))
  tmSpecCongr mOut (fun q => by
    dsimp only [mOut, mFold, mRng, mFuel, mSt0, mN0, mL1, thm2S0EpochsRev]
    simpa using epFold_eq_thm2S0EpochsRevAux ((natEnc q.2).length + 2) q.1 q.2 [])

theorem tmThm2S0EpochsRev_bounds :
    ∃ C : ℕ, ∀ (n0 L1 W : ℕ), 1 ≤ W → (natEnc n0).length ≤ W → (natEnc L1).length ≤ W →
      tmThm2S0EpochsRev.timeOf (n0, L1) ≤ C * W ^ 3 ∧
      tmThm2S0EpochsRev.spaceOf (n0, L1) ≤ C * W ^ 2 ∧
      (listBitEnc nat2Enc (thm2S0EpochsRev n0 L1)).length ≤ C * W ^ 2 := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmEpStep
  obtain ⟨Cr, hCr⟩ := hasTSO_tmRange
  refine ⟨10 ^ 11 * (Cs + Cr + 10), fun n0 L1 W hW hn0 hL1 => ?_⟩
  set q := (n0, L1)
  set fuel := (natEnc L1).length + 2
  have hfuel_W : fuel ≤ 3 * W := by dsimp only [fuel]; omega
  -- State invariant: after `k ≤ fuel` steps, `st.1.2 = L1`, `st.2.1 ≤ max n0 (4 * L1)`, `st.2.2.length ≤ k`,
  -- every pair `(a, b) ∈ st.2.2` has `a ≤ max n0 (4 * L1)` and `b ≤ max n0 (4 * L1)`.
  set Mval := max n0 (4 * L1)
  have hMval_len : (natEnc Mval).length ≤ W + 4 := by
    dsimp only [Mval]
    by_cases h : n0 ≤ 4 * L1
    · rw [max_eq_right h]
      have hm := natEnc_length_mul_le 4 L1; have h4 : (natEnc 4).length = 3 := rfl; omega
    · rw [max_eq_left (by omega)]; omega
  have hStInv : ∀ k ≤ fuel,
      let st := ((List.range fuel).take k).foldl (fun s i => epStepFn (s, i)) ((false, L1), (n0, []))
      st.1.2 = L1 ∧ st.2.1 ≤ Mval ∧ st.2.2.length ≤ k ∧
      (∀ ab ∈ st.2.2, ab.1 ≤ Mval ∧ ab.2 ≤ Mval) := by
    intro k hk; induction k with
    | zero => simp [Mval]
    | succ k ih =>
      have hk' : k < fuel := by omega
      have htake : (List.range fuel).take (k + 1) = (List.range fuel).take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp [hk']), List.getElem_range]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih (by omega) with ⟨hL1_eq, hlo_le, hlen_le, hmem_le⟩
      set st := ((List.range fuel).take k).foldl (fun s i => epStepFn (s, i)) ((false, L1), (n0, []))
      dsimp only [epStepFn]
      split_ifs with hc1 hc2
      · exact ⟨hL1_eq, hlo_le, by omega, hmem_le⟩
      · refine ⟨hL1_eq, hlo_le, by simp; omega, fun ab hab => ?_⟩
        rcases List.mem_cons.mp hab with rfl | htl
        · exact ⟨hlo_le, by rw [hL1_eq]; dsimp only [Mval]; omega⟩
        · exact hmem_le ab htl
      · have hnotL1 : st.2.1 < L1 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
          omega
        have h4lo_le : 4 * st.2.1 ≤ Mval := by dsimp only [Mval]; omega
        refine ⟨hL1_eq, h4lo_le, by simp; omega, fun ab hab => ?_⟩
        rcases List.mem_cons.mp hab with rfl | htl
        · exact ⟨hlo_le, h4lo_le⟩
        · exact hmem_le ab htl
  have hStLen : ∀ k ≤ fuel,
      (epFoldStEnc (((List.range fuel).take k).foldl (fun s i => epStepFn (s, i)) ((false, L1), (n0, [])))).length ≤
        200 * W ^ 2 := by
    intro k hk
    rcases hStInv k hk with ⟨hL1_eq, hlo_le, hlen_le, hmem_le⟩
    set st := ((List.range fuel).take k).foldl (fun s i => epStepFn (s, i)) ((false, L1), (n0, []))
    have hacc_L : (listBitEnc nat2Enc st.2.2).length ≤ st.2.2.length * (2 * (3 * (W + 4) + 2) + 2) := by
      refine listBitEnc_length_le_uniform nat2Enc (3 * (W + 4) + 2) st.2.2 fun ab hab => ?_
      have h1 := hmem_le ab hab
      have ha := le_trans (natEnc_length_mono h1.1) hMval_len
      have hb := le_trans (natEnc_length_mono h1.2) hMval_len
      rw [pairBitEnc_length]; omega
    have hlo_L : (natEnc st.2.1).length ≤ W + 4 := le_trans (natEnc_length_mono hlo_le) hMval_len
    have hW1 : W ≤ W ^ 2 := by nlinarith
    have h1W : 1 ≤ W ^ 2 := by nlinarith
    have hacc_W2 : (listBitEnc nat2Enc st.2.2).length ≤ 150 * W ^ 2 := by
      have hkW : st.2.2.length ≤ 3 * W := by omega
      have hprod := Nat.mul_le_mul hkW (show 2 * (3 * (W + 4) + 2) + 2 ≤ 40 * W by omega)
      have hr : 3 * W * (40 * W) = 120 * W ^ 2 := by ring
      omega
    dsimp only [epFoldStEnc]; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, hL1_eq]
    omega
  have hOutLen : (listBitEnc nat2Enc (thm2S0EpochsRev n0 L1)).length ≤ 200 * W ^ 2 := by
    have h1 := hStLen fuel le_rfl
    have heq : ((((List.range fuel).take fuel).foldl (fun s i => epStepFn (s, i)) ((false, L1), (n0, []))).2.2) =
        thm2S0EpochsRev n0 L1 := by
      rw [List.take_of_length_le (by simp)]; simpa [thm2S0EpochsRev, fuel] using epFold_eq_thm2S0EpochsRevAux fuel n0 L1 []
    have h2 : (listBitEnc nat2Enc ((((List.range fuel).take fuel).foldl (fun s i => epStepFn (s, i)) ((false, L1), (n0, []))).2.2)).length ≤
        (epFoldStEnc (((List.range fuel).take fuel).foldl (fun s i => epStepFn (s, i)) ((false, L1), (n0, [])))).length := by
      dsimp only [epFoldStEnc]; simp only [pairBitEnc_length]; omega
    rw [heq] at h2; omega
  -- Bound the `tmListFoldl` call using `tmListFoldl_timeOf_le` & `tmListFoldl_spaceOf_le`
  set L_st := 200 * W ^ 2
  set T_step := Cs * (405 * W ^ 2 + 10)
  have hFoldInv : ∀ (k : ℕ) (s : EpFoldSt) (a : ℕ) (hk : k < (List.range fuel).length),
      s = ((List.range fuel).take k).foldl (fun st x => epStepFn (st, x)) ((false, L1), (n0, [])) →
      a = (List.range fuel)[k] →
      tmEpStep.timeOf (s, a) ≤ T_step ∧ (epFoldStEnc s).length ≤ L_st ∧ (epFoldStEnc (epStepFn (s, a))).length ≤ L_st := by
    intro k s a hk hs ha
    rw [List.length_range] at hk
    have ha_eq : a = k := by rw [ha, List.getElem_range]
    have ha_len : (natEnc a).length ≤ 3 * W := by rw [ha_eq]; exact le_trans (natEnc_length_le_self k) (by omega)
    have hsL : (epFoldStEnc s).length ≤ L_st := by rw [hs]; exact hStLen k (by omega)
    have hs'L : (epFoldStEnc (epStepFn (s, a))).length ≤ L_st := by
      have htake : (List.range fuel).take (k + 1) = (List.range fuel).take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp [hk]), List.getElem_range]
      have heq : epStepFn (s, a) = ((List.range fuel).take (k + 1)).foldl (fun st x => epStepFn (st, x)) ((false, L1), (n0, [])) := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs, ← ha_eq]
      rw [heq]; exact hStLen (k + 1) (by omega)
    have hst := (hCs (s, a) trivial).1; dsimp only at hst
    have hinL : (pairBitEnc epFoldStEnc natEnc (s, a)).length + 1 ≤ 405 * W ^ 2 + 10 := by
      rw [pairBitEnc_length]; dsimp only; have : W ≤ W ^ 2 := by nlinarith
      dsimp only [L_st] at hsL; omega
    exact ⟨le_trans hst (Nat.mul_le_mul_left Cs hinL), hsL, hs'L⟩
  have hFoldInvS : ∀ (k : ℕ) (s : EpFoldSt) (a : ℕ) (hk : k < (List.range fuel).length),
      s = ((List.range fuel).take k).foldl (fun st x => epStepFn (st, x)) ((false, L1), (n0, [])) →
      a = (List.range fuel)[k] →
      tmEpStep.spaceOf (s, a) ≤ T_step ∧ (epFoldStEnc s).length ≤ L_st ∧ (natEnc a).length ≤ 3 * W ∧
        (epFoldStEnc (epStepFn (s, a))).length ≤ L_st := by
    intro k s a hk hs ha
    have h0 := hFoldInv k s a hk hs ha
    rw [List.length_range] at hk
    have ha_eq : a = k := by rw [ha, List.getElem_range]
    have ha_len : (natEnc a).length ≤ 3 * W := by rw [ha_eq]; exact le_trans (natEnc_length_le_self k) (by omega)
    have hst := (hCs (s, a) trivial).2.1; dsimp only at hst
    have hinL : (pairBitEnc epFoldStEnc natEnc (s, a)).length + 1 ≤ 405 * W ^ 2 + 10 := by
      rw [pairBitEnc_length]; dsimp only; have : W ≤ W ^ 2 := by nlinarith
      dsimp only [L_st] at h0; omega
    exact ⟨le_trans hst (Nat.mul_le_mul_left Cs hinL), h0.2.1, ha_len, h0.2.2⟩
  have hFoldT := tmListFoldl_timeOf_le epFoldStEnc natEnc epStepFn tmEpStep ((false, L1), (n0, []))
    (List.range fuel) T_step L_st (by simpa using hStLen 0 (Nat.zero_le _)) hFoldInv
  have hFoldS := tmListFoldl_spaceOf_le epFoldStEnc natEnc epStepFn tmEpStep ((false, L1), (n0, []))
    (List.range fuel) T_step L_st (3 * W) (by simpa using hStLen 0 (Nat.zero_le _)) hFoldInvS
  have hRngL : (listBitEnc natEnc (List.range fuel)).length ≤ 30 * W ^ 2 := by
    have h1 := listBitEnc_length_le_uniform natEnc (3 * W) (List.range fuel) fun x hx =>
      le_trans (natEnc_length_le_self x) (by have := List.mem_range.mp hx; omega)
    rw [List.length_range] at h1
    have h2 : fuel * (2 * (3 * W) + 2) ≤ (3 * W) * (8 * W) := Nat.mul_le_mul hfuel_W (by omega)
    have hr : (3 * W) * (8 * W) = 24 * W ^ 2 := by ring
    omega
  have hW1 : W ≤ W ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_left W hW
  have hW2 : W ^ 2 ≤ W ^ 3 := by
    have : W ^ 3 = W * W ^ 2 := by ring
    rw [this]; exact Nat.le_mul_of_pos_left _ hW
  have h1W2 : 1 ≤ W ^ 2 := le_trans hW hW1
  have h1W3 : 1 ≤ W ^ 3 := le_trans h1W2 hW2
  have hT_le : T_step ≤ 415 * ((Cs + 1) * W ^ 2) := by
    dsimp only [T_step]
    have h1 : Cs * (405 * W ^ 2 + 10) ≤ (Cs + 1) * (415 * W ^ 2) :=
      Nat.mul_le_mul (Nat.le_succ Cs) (by omega)
    have hr : (Cs + 1) * (415 * W ^ 2) = 415 * ((Cs + 1) * W ^ 2) := by ring
    omega
  have hW2_Cs : W ^ 2 ≤ (Cs + 1) * W ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hW3_Cs : W ^ 3 ≤ (Cs + 1) * W ^ 3 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hFoldT_bd : (tmListFoldl epFoldStEnc natEnc epStepFn tmEpStep).timeOf (((false, L1), (n0, [])), List.range fuel) ≤
      10 ^ 6 * ((Cs + 1) * W ^ 3) := by
    rw [List.length_range] at hFoldT
    have h1 : T_step + 40 * L_st + 80 ≤ 9000 * ((Cs + 1) * W ^ 2) := by
      dsimp only [L_st]; linarith only [hT_le, hW2_Cs, h1W2]
    have hmul : 8 * fuel * (T_step + 40 * L_st + 80) ≤ (24 * W) * (9000 * ((Cs + 1) * W ^ 2)) :=
      Nat.mul_le_mul (by omega) h1
    have hrew : (24 * W) * (9000 * ((Cs + 1) * W ^ 2)) = 216000 * ((Cs + 1) * W ^ 3) := by ring
    have h3 : 200 * (listBitEnc natEnc (List.range fuel)).length + 100 * L_st + 400 ≤ 50000 * ((Cs + 1) * W ^ 3) := by
      dsimp only [L_st]; linarith only [hRngL, hW2, h1W3, hW3_Cs]
    linarith only [hFoldT, hmul, hrew, h3]
  have hFoldS_bd : (tmListFoldl epFoldStEnc natEnc epStepFn tmEpStep).spaceOf (((false, L1), (n0, [])), List.range fuel) ≤
      10 ^ 5 * ((Cs + 1) * W ^ 2) := by
    dsimp only [L_st] at hFoldS
    linarith only [hFoldS, hT_le, hRngL, hW1, h1W2, hW2_Cs]
  -- Bound the small wrapper steps around `tmListFoldl`
  have hInL : (nat2Enc q).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only [q]; omega
  have hSt0L : (epFoldStEnc ((false, L1), (n0, []))).length ≤ 20 * W := by
    dsimp only [epFoldStEnc]; simp only [pairBitEnc_length, boolBitEnc, listBitEnc, List.length_singleton, List.length_nil]
    omega
  have hFuelL : (natEnc fuel).length ≤ 3 * W := le_trans (natEnc_length_le_self fuel) (by omega)
  have hRngC := hCr fuel trivial; dsimp only at hRngC
  have hRngT : tmRange.timeOf fuel ≤ 20 * (Cr * W ^ 2) := by
    have h1 : (fuel + 1) * ((natEnc fuel).length + 1) ≤ (4 * W) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
    have hr : (4 * W) * (4 * W) = 16 * W ^ 2 := by ring
    have h2 : Cr * ((fuel + 1) * ((natEnc fuel).length + 1)) ≤ Cr * (16 * W ^ 2) := Nat.mul_le_mul_left Cr (by omega)
    have hr2 : Cr * (16 * W ^ 2) = 16 * (Cr * W ^ 2) := by ring
    linarith only [hRngC.1, h2, hr2]
  have hRngS : tmRange.spaceOf fuel ≤ 20 * (Cr * W ^ 2) := by
    have h1 : (fuel + 1) * ((natEnc fuel).length + 1) ≤ (4 * W) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
    have hr : (4 * W) * (4 * W) = 16 * W ^ 2 := by ring
    have h2 : Cr * ((fuel + 1) * ((natEnc fuel).length + 1)) ≤ Cr * (16 * W ^ 2) := Nat.mul_le_mul_left Cr (by omega)
    have hr2 : Cr * (16 * W ^ 2) = 16 * (Cr * W ^ 2) := by ring
    linarith only [hRngC.2.1, h2, hr2]
  -- Unfold `tmThm2S0EpochsRev` and compose with `th2_pair_ts` / `th2_comp_ts`
  unfold tmThm2S0EpochsRev
  rw [tmSpecCongr_timeOf, tmSpecCongr_spaceOf]
  have hN0_t : (TM2Spec.fst natEnc natEnc).timeOf q ≤ 100 * W := by rw [tm2Spec_fst_timeOf]; dsimp only [q] at hInL ⊢; omega
  have hN0_s : (TM2Spec.fst natEnc natEnc).spaceOf q ≤ 100 * W := by rw [tm2Spec_fst_spaceOf]; dsimp only [q] at hInL ⊢; omega
  have hL1_t : (TM2Spec.snd natEnc natEnc).timeOf q ≤ 100 * W := by rw [tm2Spec_snd_timeOf]; dsimp only [q] at hInL ⊢; omega
  have hL1_s : (TM2Spec.snd natEnc natEnc).spaceOf q ≤ 100 * W := by rw [tm2Spec_snd_spaceOf]; dsimp only [q] at hInL ⊢; omega
  have hC0_t : (TM2Spec.const nat2Enc boolBitEnc false).timeOf q ≤ 100 * W := by rw [tm2Spec_const_timeOf]; omega
  have hC0_s : (TM2Spec.const nat2Enc boolBitEnc false).spaceOf q ≤ 100 * W := by
    rw [tm2Spec_const_spaceOf]; have : (boolBitEnc false).length = 1 := rfl; omega
  have hCN_t : (TM2Spec.const nat2Enc (listBitEnc nat2Enc) []).timeOf q ≤ 100 * W := by rw [tm2Spec_const_timeOf]; omega
  have hCN_s : (TM2Spec.const nat2Enc (listBitEnc nat2Enc) []).spaceOf q ≤ 100 * W := by
    rw [tm2Spec_const_spaceOf]; have : (listBitEnc nat2Enc []).length = 0 := rfl; omega
  have hC2_t : (TM2Spec.const nat2Enc natEnc 2).timeOf q ≤ 100 * W := by rw [tm2Spec_const_timeOf]; omega
  have hC2_s : (TM2Spec.const nat2Enc natEnc 2).spaceOf q ≤ 100 * W := by
    rw [tm2Spec_const_spaceOf]; have : (natEnc 2).length = 2 := rfl; omega
  have hBL_t : tmNatBitLen.timeOf L1 ≤ 100 * W := by have := tmNatBitLen_timeOf_le L1; omega
  have hBL_s : tmNatBitLen.spaceOf L1 ≤ 100 * W := by have := tmNatBitLen_spaceOf_le L1; omega
  have hAdd_t : tmNatAdd.timeOf ((natEnc L1).length, 2) ≤ 10 ^ 4 * W := by
    have h0 := tmNatAdd_timeOf_le ((natEnc L1).length, 2); dsimp only at h0
    have := natEnc_length_le_self (natEnc L1).length
    have : (natEnc 2).length = 2 := rfl; omega
  have hAdd_s : tmNatAdd.spaceOf ((natEnc L1).length, 2) ≤ 10 ^ 3 * W := by
    have h0 := tmNatAdd_spaceOf_le ((natEnc L1).length, 2); dsimp only at h0
    have := natEnc_length_le_self (natEnc L1).length
    have : (natEnc 2).length = 2 := rfl; omega
  have hBL_len : (natEnc (natEnc L1).length).length ≤ W := le_trans (natEnc_length_le_self _) hL1
  set endSt := (List.range fuel).foldl (fun st i => epStepFn (st, i)) ((false, L1), (n0, []))
  have hEndStL : (epFoldStEnc endSt).length ≤ L_st := by
    have := hStLen fuel le_rfl; rwa [List.take_of_length_le (by simp)] at this
  have hEndSndL : (pairBitEnc natEnc (listBitEnc nat2Enc) endSt.2).length ≤ L_st := by
    have h1 := hEndStL; dsimp only [epFoldStEnc] at h1; rw [pairBitEnc_length] at h1; omega
  have hOutL_eq : (listBitEnc nat2Enc endSt.2.2).length ≤ L_st := by
    have h1 := hEndSndL; rw [pairBitEnc_length] at h1; omega
  have hDL0 := th2_pair_ts (TM2Spec.const nat2Enc boolBitEnc false) (TM2Spec.snd natEnc natEnc) q hC0_t hC0_s hL1_t hL1_s hInL (show (boolBitEnc false).length ≤ 1 by rfl) hL1
  have hLA0 := th2_pair_ts (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc (listBitEnc nat2Enc) []) q hN0_t hN0_s hCN_t hCN_s hInL hn0 (show (listBitEnc nat2Enc []).length ≤ 0 by rfl)
  have hSt0 := th2_pair_ts _ _ q hDL0.1 hDL0.2.1 hLA0.1 hLA0.2.1 hInL hDL0.2.2 hLA0.2.2
  have hBL := th2_comp_ts (TM2Spec.snd natEnc natEnc) tmNatBitLen q hL1_t hL1_s hBL_t hBL_s hInL hL1 hBL_len
  have hFP := th2_pair_ts _ (TM2Spec.const nat2Enc natEnc 2) q hBL.1 hBL.2 hC2_t hC2_s hInL hBL_len (show (natEnc 2).length ≤ 2 by rfl)
  have hFuel := th2_comp_ts _ tmNatAdd q hFP.1 hFP.2.1 hAdd_t hAdd_s hInL hFP.2.2 hFuelL
  have hRng := th2_comp_ts _ tmRange q hFuel.1 hFuel.2 hRngT hRngS hInL hFuelL hRngL
  have hFIn := th2_pair_ts _ _ q hSt0.1 hSt0.2.1 hRng.1 hRng.2 hInL hSt0.2.2 hRngL
  have hFold := th2_comp_ts _ (tmListFoldl epFoldStEnc natEnc epStepFn tmEpStep) q hFIn.1 hFIn.2.1 hFoldT_bd hFoldS_bd hInL hFIn.2.2 hEndStL
  have hEndStL_p : (pairBitEnc (pairBitEnc boolBitEnc natEnc) (pairBitEnc natEnc (listBitEnc nat2Enc)) endSt).length ≤ L_st := hEndStL
  have hS1_raw := th2_snd_ts (pairBitEnc boolBitEnc natEnc) (pairBitEnc natEnc (listBitEnc nat2Enc)) endSt hEndStL_p
  have hSnd1 := th2_comp_ts _ (TM2Spec.snd (pairBitEnc boolBitEnc natEnc) (pairBitEnc natEnc (listBitEnc nat2Enc))) q hFold.1 hFold.2
    hS1_raw.1 hS1_raw.2 hInL hEndStL_p hEndSndL
  have hS2_raw := th2_snd_ts natEnc (listBitEnc nat2Enc) endSt.2 hEndSndL
  have hAll := th2_comp_ts _ (TM2Spec.snd natEnc (listBitEnc nat2Enc)) q hSnd1.1 hSnd1.2
    hS2_raw.1 hS2_raw.2 hInL hEndSndL hOutL_eq
  have hC_ge1 : 1 ≤ Cs + Cr + 10 := by omega
  have hW2_le : (Cs + 1) * W ^ 2 ≤ (Cs + Cr + 10) * W ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hW3_le : (Cs + 1) * W ^ 3 ≤ (Cs + Cr + 10) * W ^ 3 := Nat.mul_le_mul_right _ (by omega)
  have hCr2_le : Cr * W ^ 2 ≤ (Cs + Cr + 10) * W ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hCr3_le : Cr * W ^ 2 ≤ (Cs + Cr + 10) * W ^ 3 := le_trans hCr2_le (Nat.mul_le_mul_left _ hW2)
  have hW2_C : W ^ 2 ≤ (Cs + Cr + 10) * W ^ 2 := Nat.le_mul_of_pos_left _ hC_ge1
  have hW3_C : W ^ 3 ≤ (Cs + Cr + 10) * W ^ 3 := Nat.le_mul_of_pos_left _ hC_ge1
  have hW_W3 : W ≤ W ^ 3 := le_trans hW1 hW2
  have hA1 : 10 ^ 11 * (Cs + Cr + 10) * W ^ 3 = 10 ^ 11 * ((Cs + Cr + 10) * W ^ 3) := by ring
  have hA2 : 10 ^ 11 * (Cs + Cr + 10) * W ^ 2 = 10 ^ 11 * ((Cs + Cr + 10) * W ^ 2) := by ring
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans hAll.1 (by dsimp only [L_st]; linarith only [hW_W3, hW2, h1W3, hW3_le, hCr3_le, hW3_C, hA1])
  · exact le_trans hAll.2 (by dsimp only [L_st]; linarith only [hW1, h1W2, hW2_le, hCr2_le, hW2_C, hA2])
  · exact le_trans hOutLen (by rw [hA2]; omega)

attribute [irreducible] tmThm2S0EpochsRev

/-! ### Right-to-Left Geometric `T₀` Slicer (`tmSliceS0Tape`) -/

private abbrev PeelStEnc := pairBitEnc natEnc (listBitEnc flatSyndromeTapeEnc)
private abbrev PeelOutEnc := pairBitEnc nat2Enc flatSyndromeTapeEnc

private abbrev PeelIn := (ℕ × List FlatSyndromeTape) × (ℕ × ℕ)
private abbrev peelInEnc : PeelIn → List Bool := pairBitEnc PeelStEnc nat2Enc

private noncomputable def peelW2 : TM2Spec peelInEnc natEnc (fun q => q.1.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.fst PeelStEnc nat2Enc) (TM2Spec.fst natEnc (listBitEnc flatSyndromeTapeEnc))) (fun _ => rfl)
private noncomputable def peelCur : TM2Spec peelInEnc (listBitEnc flatSyndromeTapeEnc) (fun q => q.1.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.fst PeelStEnc nat2Enc) (TM2Spec.snd natEnc (listBitEnc flatSyndromeTapeEnc))) (fun _ => rfl)
private noncomputable def peelA : TM2Spec peelInEnc natEnc (fun q => q.2.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.snd PeelStEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
private noncomputable def peelB : TM2Spec peelInEnc natEnc (fun q => q.2.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.snd PeelStEnc nat2Enc) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
private noncomputable def peelChunks :
    TM2Spec peelInEnc (listBitEnc (listBitEnc flatSyndromeTapeEnc)) (fun q => chunkLinear (q.2.1 / q.1.1) q.1.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair peelA peelW2) tmNatDiv) peelCur)
    (tmChunkLinear flatSyndromeTapeEnc)) (fun _ => rfl)

private noncomputable def tmS0PeelStep :
    TM2Spec peelInEnc (pairBitEnc PeelStEnc PeelOutEnc) s0PeelStepFn :=
  let mHead := TM2Spec.comp peelChunks (tmListHeadD (listBitEnc flatSyndromeTapeEnc) [] rfl)
  let mTail := TM2Spec.comp peelChunks (tmListTail (listBitEnc flatSyndromeTapeEnc) [] rfl)
  let mSlice := TM2Spec.comp (TM2Spec.comp mTail (tmListFlatten flatSyndromeTapeEnc)) (tmListFlatten boolBitEnc)
  let mLen := TM2Spec.comp (TM2Spec.pair peelB peelA) tmNatSub
  tmSpecCongr (TM2Spec.pair (TM2Spec.pair peelW2 mHead) (TM2Spec.pair (TM2Spec.pair peelA mLen) mSlice)) (fun _ => rfl)

private lemma tmS0PeelStep_bounds :
    ∃ C : ℕ, ∀ (W2 a b W : ℕ) (cur : List FlatSyndromeTape),
      1 ≤ W → (natEnc W2).length ≤ W → (natEnc a).length ≤ W → (natEnc b).length ≤ W →
      let Lc := (listBitEnc flatSyndromeTapeEnc cur).length + 1
      tmS0PeelStep.timeOf ((W2, cur), (a, b)) ≤ C * (Lc + cur.length * W + W ^ 2) ∧
      tmS0PeelStep.spaceOf ((W2, cur), (a, b)) ≤ C * (Lc + W) := by
  obtain ⟨Chd, hChd⟩ := isLin_tmListHeadD (listBitEnc flatSyndromeTapeEnc) [] rfl
  obtain ⟨Ctl, hCtl⟩ := isLin_tmListTail (listBitEnc flatSyndromeTapeEnc) [] rfl
  obtain ⟨Cfl1, hCfl1⟩ := hasTSO_tmListFlatten flatSyndromeTapeEnc
  obtain ⟨Cfl2, hCfl2⟩ := hasTSO_tmListFlatten boolBitEnc
  set C0 := Chd + Ctl + Cfl1 + Cfl2 + 10
  refine ⟨10 ^ 15 * C0, fun W2 a b W cur hW hW2 ha hb => ?_⟩
  set q := ((W2, cur), (a, b))
  set Lc := (listBitEnc flatSyndromeTapeEnc cur).length + 1
  set k := a / W2
  set chunks := chunkLinear k cur
  have hkW : (natEnc k).length ≤ W := le_trans (natEnc_length_div_le a W2) ha
  have hbaW : (natEnc (b - a)).length ≤ W := le_trans (natEnc_length_sub_le b a) hb
  have hcurLen_Lc : cur.length ≤ Lc := by
    have := listBitEnc_length_ge_two_mul_len flatSyndromeTapeEnc cur; dsimp only [Lc]; omega
  have hChL : (listBitEnc (listBitEnc flatSyndromeTapeEnc) chunks).length ≤ 6 * Lc := by
    have h1 := listBitEnc_chunkLinear_length_le flatSyndromeTapeEnc k cur
    dsimp only [chunks, Lc] at h1 ⊢; omega
  have hHdL : (listBitEnc flatSyndromeTapeEnc (chunks.headD [])).length ≤ 6 * Lc := by
    cases hch : chunks with
    | nil => simp [listBitEnc]
    | cons hd tl =>
      have hmem : hd ∈ chunks := by rw [hch]; exact List.mem_cons_self
      exact le_trans (elem_length_le_listBitEnc_of_mem _ hmem) hChL
  have hTlL : (listBitEnc (listBitEnc flatSyndromeTapeEnc) chunks.tail).length ≤ 6 * Lc := by
    cases hch : chunks with
    | nil => simp [listBitEnc]
    | cons hd tl =>
      rw [hch] at hChL
      simp only [List.tail_cons, listBitEnc_length, List.map_cons, List.sum_cons] at hChL ⊢; omega
  have hSlW2L : (listBitEnc flatSyndromeTapeEnc chunks.tail.flatten).length ≤ 6 * Lc := by
    have h1 : ∀ (ls : List (List FlatSyndromeTape)),
        (listBitEnc flatSyndromeTapeEnc ls.flatten).length ≤ (listBitEnc (listBitEnc flatSyndromeTapeEnc) ls).length := by
      intro ls; induction ls with
      | nil => exact le_rfl
      | cons x xs ih =>
        rw [List.flatten_cons, listBitEnc_append_len]
        have hlen : (listBitEnc (listBitEnc flatSyndromeTapeEnc) (x :: xs)).length =
            2 * (listBitEnc flatSyndromeTapeEnc x).length + 2 + (listBitEnc (listBitEnc flatSyndromeTapeEnc) xs).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        omega
    exact le_trans (h1 _) hTlL
  have hSlL : (flatSyndromeTapeEnc chunks.tail.flatten.flatten).length ≤ 6 * Lc := by
    have h1 : ∀ (ls : List FlatSyndromeTape),
        (flatSyndromeTapeEnc ls.flatten).length ≤ (listBitEnc flatSyndromeTapeEnc ls).length := by
      intro ls; induction ls with
      | nil => exact le_rfl
      | cons x xs ih =>
        dsimp only [flatSyndromeTapeEnc] at ih ⊢
        rw [List.flatten_cons, listBitEnc_append_len]
        have hlen : (listBitEnc (listBitEnc boolBitEnc) (x :: xs)).length =
            2 * (listBitEnc boolBitEnc x).length + 2 + (listBitEnc (listBitEnc boolBitEnc) xs).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        omega
    exact le_trans (h1 _) hSlW2L
  have hInL : (pairBitEnc PeelStEnc nat2Enc q).length ≤ 4 * Lc + 12 * W := by
    dsimp only [PeelStEnc, q]; simp only [pairBitEnc_length]; dsimp only [Lc]; omega
  have hChT : (tmChunkLinear flatSyndromeTapeEnc).timeOf (k, cur) ≤ 20 * Lc + 50 * (cur.length * W) + 40 * W := by
    have h0 := tmChunkLinear_timeOf_le flatSyndromeTapeEnc k cur
    have hm : cur.length * (10 * (natEnc k).length + 38) ≤ cur.length * (48 * W) :=
      Nat.mul_le_mul_left _ (by omega)
    have hr : cur.length * (48 * W) = 48 * (cur.length * W) := by ring
    dsimp only [Lc]; omega
  have hChS : (tmChunkLinear flatSyndromeTapeEnc).spaceOf (k, cur) ≤ 20 * Lc + 10 * W := by
    have h0 := tmChunkLinear_spaceOf_le flatSyndromeTapeEnc k cur
    dsimp only [Lc] at hcurLen_Lc ⊢; omega
  have hW_W2 : W ≤ W ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_left W hW
  have h1_W2 : 1 ≤ W ^ 2 := le_trans hW hW_W2
  have hDivT : tmNatDiv.timeOf (a, W2) ≤ 3 * 10 ^ 9 * W ^ 2 := by
    have h0 := tmNatDiv_timeOf_le (a, W2); dsimp only at h0
    have hsq : ((natEnc a).length + (natEnc W2).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hr : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    omega
  have hDivS : tmNatDiv.spaceOf (a, W2) ≤ 10 ^ 6 * W := by
    have h0 := tmNatDiv_spaceOf_le (a, W2); dsimp only at h0; omega
  have hSubT : tmNatSub.timeOf (b, a) ≤ 10 ^ 4 * W := by have h0 := tmNatSub_timeOf_le (b, a); dsimp only at h0; omega
  have hSubS : tmNatSub.spaceOf (b, a) ≤ 10 ^ 4 * W := by have h0 := tmNatSub_spaceOf_le (b, a); dsimp only at h0; omega
  have hHdC := hChd chunks; dsimp only at hHdC
  have hTlC := hCtl chunks; dsimp only at hTlC
  have hFl1C := hCfl1 chunks.tail trivial; dsimp only at hFl1C
  have hFl2C := hCfl2 chunks.tail.flatten trivial; dsimp only at hFl2C
  have h1_Lc : 1 ≤ Lc := Nat.succ_pos _
  -- Assemble bounds using local time/space budget `BT` and `BS`
  set BT := Lc + cur.length * W + W ^ 2
  set BS := Lc + W
  have hC0_ge1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hLc_BT : Lc ≤ BT := by dsimp only [BT]; omega
  have hW_BT : W ≤ BT := by dsimp only [BT]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hLc_BS : Lc ≤ BS := by dsimp only [BS]; omega
  have hW_BS : W ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans h1_Lc hLc_BT
  have h1_BS : 1 ≤ BS := le_trans h1_Lc hLc_BS
  have hBS_BT : BS ≤ BT := by dsimp only [BS, BT]; omega
  have hChd_le : Chd ≤ C0 := by dsimp only [C0]; omega
  have hCtl_le : Ctl ≤ C0 := by dsimp only [C0]; omega
  have hCfl1_le : Cfl1 ≤ C0 := by dsimp only [C0]; omega
  have hCfl2_le : Cfl2 ≤ C0 := by dsimp only [C0]; omega
  -- Direct composition accounting via `th2_pair_ts` / `th2_comp_ts`
  have hStL : (PeelStEnc (W2, cur)).length ≤ 2 * Lc + 3 * W := by dsimp only [PeelStEnc]; rw [pairBitEnc_length]; dsimp only [Lc]; omega
  have hABL : (nat2Enc (a, b)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hSt_ts := th2_fst_ts PeelStEnc nat2Enc q hInL
  have hAB_ts := th2_snd_ts PeelStEnc nat2Enc q hInL
  have hW2_raw := th2_fst_ts natEnc (listBitEnc flatSyndromeTapeEnc) (W2, cur) hStL
  have hCur_raw := th2_snd_ts natEnc (listBitEnc flatSyndromeTapeEnc) (W2, cur) hStL
  have hA_raw := th2_fst_ts natEnc natEnc (a, b) hABL
  have hB_raw := th2_snd_ts natEnc natEnc (a, b) hABL
  have hW2_ts : peelW2.timeOf q ≤ 200 * Lc + 600 * W + 200 ∧ peelW2.spaceOf q ≤ 200 * Lc + 600 * W + 200 := by
    have h := th2_comp_ts (TM2Spec.fst PeelStEnc nat2Enc) (TM2Spec.fst natEnc (listBitEnc flatSyndromeTapeEnc)) q
      hSt_ts.1 hSt_ts.2 hW2_raw.1 hW2_raw.2 hInL hStL hW2
    dsimp only [peelW2, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hCur_ts : peelCur.timeOf q ≤ 200 * Lc + 600 * W + 200 ∧ peelCur.spaceOf q ≤ 200 * Lc + 600 * W + 200 := by
    have h := th2_comp_ts (TM2Spec.fst PeelStEnc nat2Enc) (TM2Spec.snd natEnc (listBitEnc flatSyndromeTapeEnc)) q
      hSt_ts.1 hSt_ts.2 hCur_raw.1 hCur_raw.2 hInL hStL (show (listBitEnc flatSyndromeTapeEnc cur).length ≤ Lc by dsimp only [Lc]; omega)
    dsimp only [peelCur, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hA_ts : peelA.timeOf q ≤ 200 * Lc + 600 * W + 200 ∧ peelA.spaceOf q ≤ 200 * Lc + 600 * W + 200 := by
    have h := th2_comp_ts (TM2Spec.snd PeelStEnc nat2Enc) (TM2Spec.fst natEnc natEnc) q
      hAB_ts.1 hAB_ts.2 hA_raw.1 hA_raw.2 hInL hABL ha
    dsimp only [peelA, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hB_ts : peelB.timeOf q ≤ 200 * Lc + 600 * W + 200 ∧ peelB.spaceOf q ≤ 200 * Lc + 600 * W + 200 := by
    have h := th2_comp_ts (TM2Spec.snd PeelStEnc nat2Enc) (TM2Spec.snd natEnc natEnc) q
      hAB_ts.1 hAB_ts.2 hB_raw.1 hB_raw.2 hInL hABL hb
    dsimp only [peelB, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hCh_ts : peelChunks.timeOf q ≤ 10 ^ 11 * BT ∧ peelChunks.spaceOf q ≤ 10 ^ 8 * BS := by
    have hAW2 := th2_pair_ts peelA peelW2 q hA_ts.1 hA_ts.2 hW2_ts.1 hW2_ts.2 hInL ha hW2
    have hK := th2_comp_ts _ tmNatDiv q hAW2.1 hAW2.2.1 hDivT hDivS hInL hAW2.2.2 hkW
    have hKCur := th2_pair_ts _ peelCur q hK.1 hK.2 hCur_ts.1 hCur_ts.2 hInL hkW (show (listBitEnc flatSyndromeTapeEnc cur).length ≤ Lc by dsimp only [Lc]; omega)
    have hCh := th2_comp_ts _ (tmChunkLinear flatSyndromeTapeEnc) q hKCur.1 hKCur.2.1 hChT hChS hInL hKCur.2.2 hChL
    dsimp only [peelChunks, tmSpecCongr]
    have hCW_BT : cur.length * W ≤ BT := by dsimp only [BT]; omega
    exact ⟨le_trans hCh.1 (by linarith only [hLc_BT, hW_BT, hW2_BT, h1_BT, hCW_BT]),
      le_trans hCh.2 (by linarith only [hLc_BS, hW_BS, h1_BS])⟩
  have hC0BS_BT : C0 * BS ≤ C0 * BT := Nat.mul_le_mul_left C0 hBS_BT
  have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC0_ge1
  have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC0_ge1
  have hC0BS_8 : C0 * (8 * BS) = 8 * (C0 * BS) := by ring
  have hHd_t : (tmListHeadD (listBitEnc flatSyndromeTapeEnc) [] rfl).timeOf chunks ≤ 8 * (C0 * BS) :=
    le_trans hHdC.1 (hC0BS_8 ▸ Nat.mul_le_mul hChd_le (by omega))
  have hHd_s : (tmListHeadD (listBitEnc flatSyndromeTapeEnc) [] rfl).spaceOf chunks ≤ 8 * (C0 * BS) :=
    le_trans hHdC.2.1 (hC0BS_8 ▸ Nat.mul_le_mul hChd_le (by omega))
  have hTl_t : (tmListTail (listBitEnc flatSyndromeTapeEnc) [] rfl).timeOf chunks ≤ 8 * (C0 * BS) :=
    le_trans hTlC.1 (hC0BS_8 ▸ Nat.mul_le_mul hCtl_le (by omega))
  have hTl_s : (tmListTail (listBitEnc flatSyndromeTapeEnc) [] rfl).spaceOf chunks ≤ 8 * (C0 * BS) :=
    le_trans hTlC.2.1 (hC0BS_8 ▸ Nat.mul_le_mul hCtl_le (by omega))
  have hFl1_t : (tmListFlatten flatSyndromeTapeEnc).timeOf chunks.tail ≤ 8 * (C0 * BS) :=
    le_trans hFl1C.1 (hC0BS_8 ▸ Nat.mul_le_mul hCfl1_le (by omega))
  have hFl1_s : (tmListFlatten flatSyndromeTapeEnc).spaceOf chunks.tail ≤ 8 * (C0 * BS) :=
    le_trans hFl1C.2.1 (hC0BS_8 ▸ Nat.mul_le_mul hCfl1_le (by omega))
  have hFl2_t : (tmListFlatten boolBitEnc).timeOf chunks.tail.flatten ≤ 8 * (C0 * BS) :=
    le_trans hFl2C.1 (hC0BS_8 ▸ Nat.mul_le_mul hCfl2_le (by dsimp only [flatSyndromeTapeEnc] at hSlW2L; omega))
  have hFl2_s : (tmListFlatten boolBitEnc).spaceOf chunks.tail.flatten ≤ 8 * (C0 * BS) :=
    le_trans hFl2C.2.1 (hC0BS_8 ▸ Nat.mul_le_mul hCfl2_le (by dsimp only [flatSyndromeTapeEnc] at hSlW2L; omega))
  have hHead_r := th2_comp_ts peelChunks (tmListHeadD (listBitEnc flatSyndromeTapeEnc) [] rfl) q hCh_ts.1 hCh_ts.2 hHd_t hHd_s hInL hChL hHdL
  have hHead_t : _ ≤ 10 ^ 12 * (C0 * BT) := le_trans hHead_r.1 (by linarith only [hLc_BT, hW_BT, h1_BT, hC0BS_BT, hBT_C0])
  have hHead_s : _ ≤ 10 ^ 9 * (C0 * BS) := le_trans hHead_r.2 (by linarith only [hLc_BS, hW_BS, h1_BS, hBS_C0])
  have hTail_r := th2_comp_ts peelChunks (tmListTail (listBitEnc flatSyndromeTapeEnc) [] rfl) q hCh_ts.1 hCh_ts.2 hTl_t hTl_s hInL hChL hTlL
  have hTail_t : _ ≤ 10 ^ 12 * (C0 * BT) := le_trans hTail_r.1 (by linarith only [hLc_BT, hW_BT, h1_BT, hC0BS_BT, hBT_C0])
  have hTail_s : _ ≤ 10 ^ 9 * (C0 * BS) := le_trans hTail_r.2 (by linarith only [hLc_BS, hW_BS, h1_BS, hBS_C0])
  have hSlW2_r := th2_comp_ts _ (tmListFlatten flatSyndromeTapeEnc) q hTail_t hTail_s hFl1_t hFl1_s hInL hTlL hSlW2L
  have hSlW2_t : _ ≤ 3 * 10 ^ 12 * (C0 * BT) := le_trans hSlW2_r.1 (by linarith only [hLc_BT, hW_BT, h1_BT, hC0BS_BT, hBT_C0])
  have hSlW2_s : _ ≤ 2 * 10 ^ 9 * (C0 * BS) := le_trans hSlW2_r.2 (by linarith only [hLc_BS, hW_BS, h1_BS, hBS_C0])
  have hSl_r := th2_comp_ts _ (tmListFlatten boolBitEnc) q hSlW2_t hSlW2_s hFl2_t hFl2_s hInL hSlW2L hSlL
  have hSl_t : _ ≤ 7 * 10 ^ 12 * (C0 * BT) := le_trans hSl_r.1 (by linarith only [hLc_BT, hW_BT, h1_BT, hC0BS_BT, hBT_C0])
  have hSl_s : _ ≤ 3 * 10 ^ 9 * (C0 * BS) := le_trans hSl_r.2 (by linarith only [hLc_BS, hW_BS, h1_BS, hBS_C0])
  have hBA_r := th2_pair_ts peelB peelA q hB_ts.1 hB_ts.2 hA_ts.1 hA_ts.2 hInL hb ha
  have hLen_r := th2_comp_ts _ tmNatSub q hBA_r.1 hBA_r.2.1 hSubT hSubS hInL hBA_r.2.2 hbaW
  have hLen_t : _ ≤ 10 ^ 6 * (C0 * BT) := le_trans hLen_r.1 (by linarith only [hLc_BT, hW_BT, h1_BT, hBT_C0])
  have hLen_s : _ ≤ 10 ^ 6 * (C0 * BS) := le_trans hLen_r.2 (by linarith only [hLc_BS, hW_BS, h1_BS, hBS_C0])
  have hSt'_r := th2_pair_ts peelW2 _ q hW2_ts.1 hW2_ts.2 hHead_t hHead_s hInL hW2 hHdL
  have hSt'_t : _ ≤ 5 * 10 ^ 12 * (C0 * BT) := le_trans hSt'_r.1 (by linarith only [hLc_BT, hW_BT, h1_BT, hBT_C0])
  have hSt'_s : _ ≤ 3 * 10 ^ 9 * (C0 * BS) := le_trans hSt'_r.2.1 (by linarith only [hLc_BS, hW_BS, h1_BS, hBS_C0])
  have hAL_r := th2_pair_ts peelA _ q hA_ts.1 hA_ts.2 hLen_t hLen_s hInL ha hbaW
  have hAL_t : _ ≤ 10 ^ 7 * (C0 * BT) := le_trans hAL_r.1 (by linarith only [hLc_BT, hW_BT, h1_BT, hBT_C0])
  have hAL_s : _ ≤ 10 ^ 7 * (C0 * BS) := le_trans hAL_r.2.1 (by linarith only [hLc_BS, hW_BS, h1_BS, hBS_C0])
  have hOut_r := th2_pair_ts _ _ q hAL_t hAL_s hSl_t hSl_s hInL hAL_r.2.2 hSlL
  have hOut_t : _ ≤ 3 * 10 ^ 13 * (C0 * BT) := le_trans hOut_r.1 (by linarith only [hLc_BT, hW_BT, h1_BT, hBT_C0])
  have hOut_s : _ ≤ 7 * 10 ^ 9 * (C0 * BS) := le_trans hOut_r.2.1 (by linarith only [hLc_BS, hW_BS, h1_BS, hBS_C0])
  have hAll_ts := th2_pair_ts _ _ q hSt'_t hSt'_s hOut_t hOut_s hInL hSt'_r.2.2 hOut_r.2.2
  have hAT : 10 ^ 15 * C0 * BT = 10 ^ 15 * (C0 * BT) := by ring
  have hAS : 10 ^ 15 * C0 * BS = 10 ^ 15 * (C0 * BS) := by ring
  dsimp only [tmS0PeelStep, tmSpecCongr]
  refine ⟨?_, ?_⟩
  · change _ ≤ 10 ^ 15 * C0 * BT
    exact le_trans hAll_ts.1 (by linarith only [hLc_BT, hW_BT, h1_BT, hBT_C0, hAT])
  · change _ ≤ 10 ^ 15 * C0 * BS
    exact le_trans hAll_ts.2.1 (by linarith only [hLc_BS, hW_BS, h1_BS, hBS_C0, hAS])

attribute [irreducible] tmS0PeelStep

/-- Input type for `tmSliceS0Tape M`: `(((W1, W2), B1), (T0, esRev))`. -/
abbrev SliceS0In := ((ℕ × ℕ) × ℕ) × (FlatSyndromeTape × List (ℕ × ℕ))
abbrev sliceS0InEnc : SliceS0In → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc) (pairBitEnc flatSyndromeTapeEnc (listBitEnc nat2Enc))

/-- Pure function computing the ascending list of `((X, L), T_slice)` pairs for `S₀` epochs. -/
def sliceS0TapeFn (inp : SliceS0In) : List ((ℕ × ℕ) × FlatSyndromeTape) :=
  let W1 := inp.1.1.1; let W2 := inp.1.1.2; let B1 := inp.1.2
  let T0 := inp.2.1; let esRev := inp.2.2
  let cW2 := (W2 / W1) * B1
  let T0_w2 := chunkLinear cW2 T0
  (listScanMap s0PeelStepFn (W2, T0_w2) esRev).reverse

private def sliceS0PrepFn (inp : SliceS0In) : (ℕ × List FlatSyndromeTape) × List (ℕ × ℕ) :=
  ((inp.1.1.2, chunkLinear ((inp.1.1.2 / inp.1.1.1) * inp.1.2) inp.2.1), inp.2.2)

private noncomputable def s0PrepW12 : TM2Spec sliceS0InEnc nat2Enc (fun inp => inp.1.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.fst (pairBitEnc nat2Enc natEnc) (pairBitEnc flatSyndromeTapeEnc (listBitEnc nat2Enc)))
    (TM2Spec.fst nat2Enc natEnc)) (fun _ => rfl)
private noncomputable def s0PrepB1 : TM2Spec sliceS0InEnc natEnc (fun inp => inp.1.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.fst (pairBitEnc nat2Enc natEnc) (pairBitEnc flatSyndromeTapeEnc (listBitEnc nat2Enc)))
    (TM2Spec.snd nat2Enc natEnc)) (fun _ => rfl)
private noncomputable def s0PrepW1 : TM2Spec sliceS0InEnc natEnc (fun inp => inp.1.1.1) :=
  tmSpecCongr (TM2Spec.comp s0PrepW12 (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
private noncomputable def s0PrepW2 : TM2Spec sliceS0InEnc natEnc (fun inp => inp.1.1.2) :=
  tmSpecCongr (TM2Spec.comp s0PrepW12 (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
private noncomputable def s0PrepT0 : TM2Spec sliceS0InEnc flatSyndromeTapeEnc (fun inp => inp.2.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.snd (pairBitEnc nat2Enc natEnc) (pairBitEnc flatSyndromeTapeEnc (listBitEnc nat2Enc)))
    (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc nat2Enc))) (fun _ => rfl)
private noncomputable def s0PrepEs : TM2Spec sliceS0InEnc (listBitEnc nat2Enc) (fun inp => inp.2.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.snd (pairBitEnc nat2Enc natEnc) (pairBitEnc flatSyndromeTapeEnc (listBitEnc nat2Enc)))
    (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc nat2Enc))) (fun _ => rfl)
private noncomputable def s0PrepQ : TM2Spec sliceS0InEnc natEnc (fun inp => inp.1.1.2 / inp.1.1.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair s0PrepW2 s0PrepW1) tmNatDiv) (fun _ => rfl)
private noncomputable def s0PrepC (M : MulSpec) :
    TM2Spec sliceS0InEnc natEnc (fun inp => (inp.1.1.2 / inp.1.1.1) * inp.1.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair s0PrepQ s0PrepB1) (tmNatMul M)) (fun _ => rfl)
private noncomputable def s0PrepT0w2 (M : MulSpec) :
    TM2Spec sliceS0InEnc (listBitEnc flatSyndromeTapeEnc)
      (fun inp => chunkLinear ((inp.1.1.2 / inp.1.1.1) * inp.1.2) inp.2.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (s0PrepC M) s0PrepT0) (tmChunkLinear boolBitEnc)) (fun _ => rfl)

private noncomputable def tmSliceS0Prep (M : MulSpec) :
    TM2Spec sliceS0InEnc (pairBitEnc PeelStEnc (listBitEnc nat2Enc)) sliceS0PrepFn :=
  tmSpecCongr (TM2Spec.pair (TM2Spec.pair s0PrepW2 (s0PrepT0w2 M)) s0PrepEs) (fun _ => rfl)

/-- Deterministic `FinTM2` machine slicing `T₀` across `esRev = thm2S0EpochsRev n0 L1` in
`O(|T₀| * |W2/W1 * B1| + (L1 / W2) * |L1| + |esRev| * W^2)` time and `O(|T₀| + W^2)` space! -/
noncomputable def tmSliceS0Tape (M : MulSpec) :
    TM2Spec sliceS0InEnc (listBitEnc PeelOutEnc) sliceS0TapeFn :=
  let mScan := TM2Spec.comp (tmSliceS0Prep M)
    (tmListScanMap PeelStEnc nat2Enc PeelOutEnc s0PeelStepFn tmS0PeelStep)
  tmSpecCongr (TM2Spec.comp mScan (tmListReverse PeelOutEnc)) (fun _ => rfl)

set_option maxHeartbeats 400000 in
theorem tmSliceS0Tape_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (W1 W2 B1 n0 L1 W Wloc : ℕ) (T0 : FlatSyndromeTape),
      1 ≤ W1 → 1 ≤ B1 → W1 ∣ W2 → 1 ≤ W2 → W2 ≤ n0 → n0 < L1 → W2 ∣ n0 → W2 ∣ L1 →
      T0.length = (L1 / W1) * B1 →
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W1).length ≤ W → (natEnc W2).length ≤ W → (natEnc B1).length ≤ W →
      (natEnc L1).length ≤ W → (natEnc ((W2 / W1) * B1)).length ≤ Wloc →
      let inp : SliceS0In := (((W1, W2), B1), (T0, thm2S0EpochsRev n0 L1))
      (tmSliceS0Tape M).timeOf inp ≤
        C * ((T0.length + 1) * Wloc + (L1 / W2 + 1) * W + W ^ 3 + mulTimeBound M (2 * W)) ∧
      (tmSliceS0Tape M).spaceOf inp ≤
        C * (T0.length + W ^ 2 + mulTimeBound M (2 * W) * maxPushCount M.tm) := by
  obtain ⟨Cp, hCp⟩ := tmS0PeelStep_bounds
  obtain ⟨Crev, hCrev⟩ := hasTSO_tmListReverse PeelOutEnc
  set C0 := Cp + Crev + 10
  refine ⟨10 ^ 16 * C0, fun W1 W2 B1 n0 L1 W Wloc T0 hW1 hB1 hW1W2 hW2 hn0 hlt hW2n0 hW2L1 hT0_len
    hWloc hWW hW1L hW2L hB1L hL1L hcL => ?_⟩
  set esRev := thm2S0EpochsRev n0 L1
  set inp : SliceS0In := (((W1, W2), B1), (T0, esRev))
  set cW2 := (W2 / W1) * B1
  set T0_w2 := chunkLinear cW2 T0
  have hq_pos : 1 ≤ W2 / W1 := Nat.div_pos (Nat.le_of_dvd hW2 hW1W2) hW1
  have hc_pos : 1 ≤ cW2 := Nat.mul_pos hq_pos hB1
  have hqW1 : (W2 / W1) * W1 = W2 := Nat.div_mul_cancel hW1W2
  have hT0_m : T0.length = (L1 / W2) * cW2 := by
    have hdiv : L1 / W1 = (L1 / W2) * (W2 / W1) := by
      have h1 : L1 = (L1 / W2) * (W2 / W1) * W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L1]
      conv_lhs => rw [h1]
      exact Nat.mul_div_cancel _ hW1
    rw [hT0_len, hdiv]; dsimp only [cW2]; ring
  have hcl := chunkLinear_drop_take_flatten hc_pos hT0_m
  have hT0w2_len : T0_w2.length = L1 / W2 := hcl.1
  have hes_spec := thm2S0EpochsRev_spec (by omega : 1 ≤ n0) hlt hW2n0 hW2L1
  have hpeel := s0PeelScan_spec hW2 hn0 hlt hW2n0 hW2L1 hT0w2_len
  -- Geometric sum bound on `esRev`: `(esRev.map fun ab => ab.2 / W2).sum ≤ 6 * (L1 / W2)`
  have hgeom_sum : (esRev.map fun ab => ab.2 / W2).sum ≤ 6 * (L1 / W2) := by
    have hL1_eq : (L1 / W2) * W2 = L1 := Nat.div_mul_cancel hW2L1
    have hterm : ∀ i < esRev.length, ((esRev.getD i (0, 0)).2 / W2) * 4 ^ i ≤ 4 * (L1 / W2) := by
      intro i hi
      have h1 := hes_spec.2.2.2.2 i hi
      have h2 : ((esRev.getD i (0, 0)).2 / W2 * 4 ^ i) * W2 ≤ (4 * (L1 / W2)) * W2 := by
        calc ((esRev.getD i (0, 0)).2 / W2 * 4 ^ i) * W2
            = ((esRev.getD i (0, 0)).2 / W2 * W2) * 4 ^ i := by ring
          _ ≤ (esRev.getD i (0, 0)).2 * 4 ^ i := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
          _ ≤ 4 * L1 := h1
          _ = (4 * (L1 / W2)) * W2 := by
            conv_lhs => rw [← hL1_eq]
            ring
      exact Nat.le_of_mul_le_mul_right h2 hW2
    have hsum_getD : ∀ (ls : List (ℕ × ℕ)),
        (ls.map fun ab => ab.2 / W2).sum = ∑ i ∈ Finset.range ls.length, (ls.getD i (0, 0)).2 / W2 := by
      intro ls; induction ls with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]
    have hsum_eq := hsum_getD esRev
    have hreal : (((esRev.map fun ab => ab.2 / W2).sum : ℕ) : ℝ) ≤ ((6 * (L1 / W2) : ℕ) : ℝ) := by
      rw [hsum_eq, Nat.cast_sum]
      have hle : ∑ i ∈ Finset.range esRev.length, (((esRev.getD i (0, 0)).2 / W2 : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.range esRev.length, (4 * ((L1 / W2 : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i < esRev.length := Finset.mem_range.mp hi
        have hti : ((((esRev.getD i (0, 0)).2 / W2 : ℕ) : ℝ)) * (4 : ℝ) ^ i ≤ 4 * ((L1 / W2 : ℕ) : ℝ) := by
          exact_mod_cast hterm i hi'
        have hpos4 : (0 : ℝ) < (4 : ℝ) ^ i := by positivity
        have hpow : (1 / 4 : ℝ) ^ i = ((4 : ℝ) ^ i)⁻¹ := by rw [one_div, inv_pow]
        rw [hpow, ← div_eq_mul_inv, le_div_iff₀ hpos4]
        exact hti
      have hgs : ∑ i ∈ Finset.range esRev.length, (1 / 4 : ℝ) ^ i ≤ 4 / 3 := by
        rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ esRev.length := by positivity
        rw [show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num]
        linarith
      have hL1_nn : (0 : ℝ) ≤ ((L1 / W2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcast6 : ((6 * (L1 / W2) : ℕ) : ℝ) = 6 * ((L1 / W2 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast6]
      calc ∑ i ∈ Finset.range esRev.length, (((esRev.getD i (0, 0)).2 / W2 : ℕ) : ℝ)
          ≤ ∑ i ∈ Finset.range esRev.length, (4 * ((L1 / W2 : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ i := hle
        _ = (4 * ((L1 / W2 : ℕ) : ℝ)) * ∑ i ∈ Finset.range esRev.length, (1 / 4 : ℝ) ^ i := by
            rw [← Finset.mul_sum]
        _ ≤ (4 * ((L1 / W2 : ℕ) : ℝ)) * (4 / 3) :=
            mul_le_mul_of_nonneg_left hgs (by positivity)
        _ ≤ 6 * ((L1 / W2 : ℕ) : ℝ) := by linarith
    exact_mod_cast hreal
  -- Helper encoding length formulas
  have hsum_mono : ∀ {α : Type} (ls : List α) (f g : α → ℕ), (∀ x ∈ ls, f x ≤ g x) → (ls.map f).sum ≤ (ls.map g).sum := by
    intro α ls f g hfg; induction ls with
    | nil => exact le_rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hfg x List.mem_cons_self) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
  have hflat_len : ∀ bs : FlatSyndromeTape, (flatSyndromeTapeEnc bs).length = 4 * bs.length := by
    intro bs; induction bs with
    | nil => rfl
    | cons b bs ih =>
      dsimp only [flatSyndromeTapeEnc] at ih ⊢
      rw [listBitEnc_length] at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hb : (boolBitEnc b).length = 1 := rfl
      omega
  have hT0w2_blk : ∀ blk ∈ T0_w2, blk.length = cW2 := fun blk hblk => hcl.2.1 blk hblk
  have htake_enc : ∀ m : ℕ, m ≤ L1 / W2 →
      (listBitEnc flatSyndromeTapeEnc (T0_w2.take m)).length ≤ m * (8 * cW2 + 2) := by
    intro m hm
    have h1 : (listBitEnc flatSyndromeTapeEnc (T0_w2.take m)).length ≤
        (T0_w2.take m).length * (2 * (4 * cW2) + 2) := by
      refine listBitEnc_length_le_uniform flatSyndromeTapeEnc (4 * cW2) (T0_w2.take m) fun blk hblk => ?_
      rw [hflat_len, hT0w2_blk blk (List.mem_of_mem_take hblk)]
    rw [List.length_take, hT0w2_len, min_eq_left hm] at h1
    simpa only [show 2 * (4 * cW2) + 2 = 8 * cW2 + 2 by ring] using h1
  have h1_W : 1 ≤ W := le_trans hWloc hWW
  have hes_len_W : esRev.length ≤ 3 * W := by have h1 := hes_spec.1; dsimp only [esRev]; omega
  have hW_W2 : W ≤ W ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_left W h1_W
  have hW2_W3 : W ^ 2 ≤ W ^ 3 := by
    have : W ^ 3 = W * W ^ 2 := by ring
    rw [this]; exact Nat.le_mul_of_pos_left _ h1_W
  have h1_W2 : 1 ≤ W ^ 2 := le_trans h1_W hW_W2
  have h1_W3 : 1 ≤ W ^ 3 := le_trans h1_W2 hW2_W3
  -- Per-element length bounds for `esRev`
  have hab_len : ∀ ab ∈ esRev, (natEnc ab.1).length ≤ W ∧ (natEnc ab.2).length ≤ W ∧
      (nat2Enc ab).length ≤ 5 * W ∧ ab.2 / W2 ≤ L1 / W2 := by
    intro ab hab
    have hp := hes_spec.2.2.1 ab hab
    have ha : (natEnc ab.1).length ≤ W := le_trans (natEnc_length_mono (by omega : ab.1 ≤ L1)) hL1L
    have hb : (natEnc ab.2).length ≤ W := le_trans (natEnc_length_mono hp.2.2.1) hL1L
    refine ⟨ha, hb, by rw [pairBitEnc_length]; omega, Nat.div_le_div_right hp.2.2.1⟩
  have hEs_enc : (listBitEnc nat2Enc esRev).length ≤ 40 * W ^ 2 := by
    have h1 := listBitEnc_length_le_uniform nat2Enc (5 * W) esRev fun ab hab => (hab_len ab hab).2.2.1
    have h2 : esRev.length * (2 * (5 * W) + 2) ≤ (3 * W) * (12 * W) := Nat.mul_le_mul hes_len_W (by omega)
    have hr : (3 * W) * (12 * W) = 36 * W ^ 2 := by ring
    omega
  -- Per-step state and output length bounds on `s0PeelStepFn`
  have hT0_enc : (flatSyndromeTapeEnc T0).length = 4 * T0.length := hflat_len T0
  have hT0w2_enc : (listBitEnc flatSyndromeTapeEnc T0_w2).length ≤ 8 * T0.length + 2 * (L1 / W2) := by
    have h1 := htake_enc (L1 / W2) le_rfl
    rw [List.take_of_length_le (le_of_eq hT0w2_len)] at h1
    have h2 : (L1 / W2) * (8 * cW2 + 2) = 8 * ((L1 / W2) * cW2) + 2 * (L1 / W2) := by ring
    rw [h2, ← hT0_m] at h1; exact h1
  have hL1div_le_T0 : L1 / W2 ≤ T0.length := by
    rw [hT0_m]; exact Nat.le_mul_of_pos_right _ hc_pos
  have hSt0_enc : (PeelStEnc (W2, T0_w2)).length ≤ 20 * T0.length + 4 * W + 4 := by
    dsimp only [PeelStEnc]; rw [pairBitEnc_length]; dsimp only; omega
  -- Output size bound of `listScanMap s0PeelStepFn (W2, T0_w2) esRev`
  have hOut_enc : (listBitEnc PeelOutEnc (listScanMap s0PeelStepFn (W2, T0_w2) esRev)).length ≤
      100 * T0.length + 100 * W ^ 2 := by
    have hrev_len : (listBitEnc PeelOutEnc (listScanMap s0PeelStepFn (W2, T0_w2) esRev)).length =
        (listBitEnc PeelOutEnc (listScanMap s0PeelStepFn (W2, T0_w2) esRev).reverse).length := by
      rw [listBitEnc_length, listBitEnc_length, List.map_reverse, List.sum_reverse]
    rw [hrev_len, hpeel.1, listBitEnc_length, List.map_map]
    unfold thm2S0Epochs
    rw [List.map_reverse, List.sum_reverse]
    have hsum_le : (esRev.map fun ab =>
        2 * (PeelOutEnc ((ab.1, ab.2 - ab.1),
          ((T0_w2.drop (ab.1 / W2)).take ((ab.2 - ab.1) / W2)).flatten)).length + 2).sum ≤
        (esRev.map fun ab => 8 * ((ab.2 / W2) * cW2) + 26 * W).sum := by
      refine hsum_mono esRev _ _ fun ab hab => ?_
      have hl := hab_len ab hab
      have hba : (natEnc (ab.2 - ab.1)).length ≤ W := le_trans (natEnc_length_sub_le ab.2 ab.1) hl.2.1
      have hflat_sub : (((T0_w2.drop (ab.1 / W2)).take ((ab.2 - ab.1) / W2)).flatten).length ≤ (ab.2 / W2) * cW2 := by
        have hlen_each : ∀ blk ∈ (T0_w2.drop (ab.1 / W2)).take ((ab.2 - ab.1) / W2), blk.length ≤ cW2 :=
          fun blk hblk => le_of_eq (hT0w2_blk blk (List.mem_of_mem_drop (List.mem_of_mem_take hblk)))
        have hfl : ∀ ls : List FlatSyndromeTape, (∀ b ∈ ls, b.length ≤ cW2) → ls.flatten.length ≤ ls.length * cW2 := by
          intro ls; induction ls with
          | nil => intro _; simp
          | cons x xs ih =>
            intro hall; simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
            have hx := hall x List.mem_cons_self
            have hxs := ih fun b hb => hall b (List.mem_cons_of_mem _ hb)
            omega
        have h1 := hfl _ hlen_each
        have h2 : ((T0_w2.drop (ab.1 / W2)).take ((ab.2 - ab.1) / W2)).length ≤ ab.2 / W2 :=
          le_trans (List.length_take_le _ _) (Nat.div_le_div_right (Nat.sub_le _ _))
        exact le_trans h1 (Nat.mul_le_mul_right cW2 h2)
      dsimp only [PeelOutEnc]; rw [pairBitEnc_length, pairBitEnc_length, hflat_len]; dsimp only
      omega
    have hsum_split : (esRev.map fun ab => 8 * ((ab.2 / W2) * cW2) + 26 * W).sum =
        8 * ((esRev.map fun ab => ab.2 / W2).sum * cW2) + esRev.length * (26 * W) := by
      induction esRev with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    have h1 : 8 * ((esRev.map fun ab => ab.2 / W2).sum * cW2) ≤ 48 * T0.length := by
      rw [hT0_m]
      have hm := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right cW2 hgeom_sum)
      have hr : 8 * (6 * (L1 / W2) * cW2) = 48 * ((L1 / W2) * cW2) := by ring
      omega
    have h2 : esRev.length * (26 * W) ≤ 78 * W ^ 2 := by
      have hm := Nat.mul_le_mul hes_len_W (le_refl (26 * W))
      have hr : (3 * W) * (26 * W) = 78 * W ^ 2 := by ring
      omega
    exact le_trans hsum_le (by rw [hsum_split]; omega)
  -- Per-step bound on the scan time & space integrands using `hpeel.2.1` & `hpeel.2.2`
  have hStepBounds : ∀ ab ∈ esRev,
      let cur := T0_w2.take (ab.2 / W2)
      let q := ((W2, cur), ab)
      let st' := (s0PeelStepFn q).1
      let out' := (s0PeelStepFn q).2
      let m := ab.2 / W2
      (PeelStEnc (W2, cur)).length ≤ 10 * (m * cW2) + 4 * m + 5 * W ∧
      (PeelStEnc st').length ≤ 10 * (m * cW2) + 4 * m + 5 * W ∧
      (PeelOutEnc out').length ≤ 10 * (m * cW2) + 4 * m + 12 * W ∧
      tmS0PeelStep.timeOf q ≤ Cp * (10 * (m * cW2) + 4 * (m * W) + 2 * W ^ 2) ∧
      tmS0PeelStep.spaceOf q ≤ Cp * (10 * T0.length + 4 * W) := by
    intro ab hab
    have hl := hab_len ab hab
    have hp := hes_spec.2.2.1 ab hab
    set m := ab.2 / W2
    set cur := T0_w2.take m
    have hcur_len : cur.length = m := by rw [List.length_take, hT0w2_len, min_eq_left hl.2.2.2]
    have hcur_enc : (listBitEnc flatSyndromeTapeEnc cur).length ≤ m * (8 * cW2 + 2) := htake_enc m hl.2.2.2
    have hcur_enc2 : (listBitEnc flatSyndromeTapeEnc cur).length ≤ 8 * (m * cW2) + 2 * m := by
      have hr : m * (8 * cW2 + 2) = 8 * (m * cW2) + 2 * m := by ring
      omega
    have hm_le_T0 : m * cW2 ≤ T0.length := by rw [hT0_m]; exact Nat.mul_le_mul_right cW2 hl.2.2.2
    have hm_le_mc : m ≤ m * cW2 := Nat.le_mul_of_pos_right m hc_pos
    have hst_enc : (PeelStEnc (W2, cur)).length ≤ 10 * (m * cW2) + 4 * m + 5 * W := by
      dsimp only [PeelStEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hch := chunkLinear_headD_tail_flatten (Nat.div_pos (le_trans hn0 hp.1) hW2)
      (by rw [hcur_len]; exact Nat.div_le_div_right hp.2.1.le : ab.1 / W2 ≤ cur.length)
    have hst'_eq : (s0PeelStepFn ((W2, cur), ab)).1 = (W2, T0_w2.take (ab.1 / W2)) := by
      dsimp only [s0PeelStepFn]
      rw [hch.1, List.take_take, min_eq_left (Nat.div_le_div_right hp.2.1.le)]
    have hst'_enc : (PeelStEnc (s0PeelStepFn ((W2, cur), ab)).1).length ≤ 10 * (m * cW2) + 4 * m + 5 * W := by
      rw [hst'_eq]; dsimp only [PeelStEnc]; rw [pairBitEnc_length]; dsimp only
      have h1 := htake_enc (ab.1 / W2) (le_trans (Nat.div_le_div_right hp.2.1.le) hl.2.2.2)
      have h2 : ab.1 / W2 ≤ m := Nat.div_le_div_right hp.2.1.le
      have h3 : (ab.1 / W2) * (8 * cW2 + 2) ≤ m * (8 * cW2 + 2) := Nat.mul_le_mul_right _ h2
      have hr : m * (8 * cW2 + 2) = 8 * (m * cW2) + 2 * m := by ring
      omega
    have hout'_enc : (PeelOutEnc (s0PeelStepFn ((W2, cur), ab)).2).length ≤ 10 * (m * cW2) + 4 * m + 12 * W := by
      dsimp only [s0PeelStepFn, PeelOutEnc]; rw [hch.2, pairBitEnc_length, pairBitEnc_length, hflat_len]; dsimp only
      have hba : (natEnc (ab.2 - ab.1)).length ≤ W := le_trans (natEnc_length_sub_le ab.2 ab.1) hl.2.1
      have hfl_len : (cur.drop (ab.1 / W2)).flatten.length ≤ m * cW2 := by
        have hfl : ∀ ls : List FlatSyndromeTape, (∀ b ∈ ls, b.length ≤ cW2) → ls.flatten.length ≤ ls.length * cW2 := by
          intro ls; induction ls with
          | nil => intro _; simp
          | cons x xs ih =>
            intro hall; simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
            have hx := hall x List.mem_cons_self
            have hxs := ih fun b hb => hall b (List.mem_cons_of_mem _ hb)
            omega
        have h1 := hfl (cur.drop (ab.1 / W2)) fun blk hblk =>
          le_of_eq (hT0w2_blk blk (List.mem_of_mem_take (List.mem_of_mem_drop hblk)))
        have h2 : (cur.drop (ab.1 / W2)).length ≤ m := by rw [List.length_drop, hcur_len]; exact Nat.sub_le _ _
        exact le_trans h1 (Nat.mul_le_mul_right cW2 h2)
      omega
    have hstep := hCp W2 ab.1 ab.2 W cur h1_W hW2L hl.1 hl.2.1
    refine ⟨hst_enc, hst'_enc, hout'_enc, ?_, ?_⟩
    · refine le_trans hstep.1 (Nat.mul_le_mul_left Cp ?_)
      rw [hcur_len]; omega
    · refine le_trans hstep.2 (Nat.mul_le_mul_left Cp ?_)
      omega
  -- Bound `tmListScanMap` time & space
  set BT := (T0.length + 1) * Wloc + (L1 / W2 + 1) * W + W ^ 3 + mulTimeBound M (2 * W)
  set BS := T0.length + W ^ 2 + mulTimeBound M (2 * W) * maxPushCount M.tm
  have hT0_BT : T0.length ≤ BT := by
    have : T0.length ≤ (T0.length + 1) * Wloc := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hWloc)
    dsimp only [BT]; omega
  have h1_BT : 1 ≤ BT := by dsimp only [BT]; omega
  have hW_BT : W ≤ BT := by dsimp only [BT]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hW3_BT : W ^ 3 ≤ BT := by dsimp only [BT]; omega
  have hT0_BS : T0.length ≤ BS := by dsimp only [BS]; omega
  have h1_BS : 1 ≤ BS := by dsimp only [BS]; omega
  have hW_BS : W ≤ BS := by dsimp only [BS]; omega
  have hW2_BS : W ^ 2 ≤ BS := by dsimp only [BS]; omega
  have hC0_ge10 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hCp_le : Cp ≤ C0 := by dsimp only [C0]; omega
  have hScan_t : (tmListScanMap PeelStEnc nat2Enc PeelOutEnc s0PeelStepFn tmS0PeelStep).timeOf ((W2, T0_w2), esRev) ≤
      10 ^ 5 * (C0 * BT) := by
    have h0 := tmListScanMap_timeOf_le PeelStEnc nat2Enc PeelOutEnc s0PeelStepFn tmS0PeelStep ((W2, T0_w2), esRev)
    dsimp only at h0
    rw [hpeel.2.1] at h0
    have hsum_le : (esRev.map fun ab =>
        2 * tmS0PeelStep.timeOf ((W2, T0_w2.take (ab.2 / W2)), ab) +
        6 * (PeelStEnc (W2, T0_w2.take (ab.2 / W2))).length +
        8 * (nat2Enc ab).length +
        18 * (PeelStEnc (s0PeelStepFn ((W2, T0_w2.take (ab.2 / W2)), ab)).1).length +
        6 * (PeelOutEnc (s0PeelStepFn ((W2, T0_w2.take (ab.2 / W2)), ab)).2).length + 52).sum ≤
        (esRev.map fun ab => 800 * C0 * ((ab.2 / W2) * cW2 + (ab.2 / W2) * W + W ^ 2)).sum := by
      refine hsum_mono esRev _ _ fun ab hab => ?_
      have hb := hStepBounds ab hab
      have hl := hab_len ab hab
      have hmc : ab.2 / W2 ≤ (ab.2 / W2) * cW2 := Nat.le_mul_of_pos_right _ hc_pos
      have ht : tmS0PeelStep.timeOf ((W2, T0_w2.take (ab.2 / W2)), ab) ≤
          C0 * (10 * ((ab.2 / W2) * cW2) + 4 * ((ab.2 / W2) * W) + 2 * W ^ 2) :=
        le_trans hb.2.2.2.1 (Nat.mul_le_mul_right _ hCp_le)
      set U := (ab.2 / W2) * cW2 + (ab.2 / W2) * W + W ^ 2
      have hU_C0 : U ≤ C0 * U := Nat.le_mul_of_pos_left U (by omega)
      have hU_10 : C0 * (10 * U) = 10 * (C0 * U) := by ring
      have htU : tmS0PeelStep.timeOf ((W2, T0_w2.take (ab.2 / W2)), ab) ≤ 10 * (C0 * U) :=
        le_trans ht (hU_10 ▸ Nat.mul_le_mul_left C0 (by dsimp only [U]; omega))
      have h1U : (PeelStEnc (W2, T0_w2.take (ab.2 / W2))).length ≤ 19 * U := by dsimp only [U]; omega
      have h2U : (PeelStEnc (s0PeelStepFn ((W2, T0_w2.take (ab.2 / W2)), ab)).1).length ≤ 19 * U := by dsimp only [U]; omega
      have h3U : (PeelOutEnc (s0PeelStepFn ((W2, T0_w2.take (ab.2 / W2)), ab)).2).length ≤ 26 * U := by dsimp only [U]; omega
      have h4U : (nat2Enc ab).length ≤ 5 * U := by dsimp only [U]; omega
      have h5U : 52 ≤ 52 * U := by dsimp only [U]; omega
      have hmul : 800 * C0 * U = 800 * (C0 * U) := by ring
      linarith only [htU, h1U, h2U, h3U, h4U, h5U, hU_C0, hmul]
    have hsum_eval : (esRev.map fun ab => 800 * C0 * ((ab.2 / W2) * cW2 + (ab.2 / W2) * W + W ^ 2)).sum =
        800 * C0 * ((esRev.map fun ab => ab.2 / W2).sum * cW2 + (esRev.map fun ab => ab.2 / W2).sum * W + esRev.length * W ^ 2) := by
      induction esRev with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    have hS1 : (esRev.map fun ab => ab.2 / W2).sum * cW2 ≤ 6 * T0.length := by
      rw [hT0_m]; have hm := Nat.mul_le_mul_right cW2 hgeom_sum; rw [mul_assoc] at hm; exact hm
    have hS2 : (esRev.map fun ab => ab.2 / W2).sum * W ≤ 6 * ((L1 / W2) * W) := by
      have hm := Nat.mul_le_mul_right W hgeom_sum
      have hr : 6 * (L1 / W2) * W = 6 * ((L1 / W2) * W) := by ring
      omega
    have hS3 : esRev.length * W ^ 2 ≤ 3 * W ^ 3 := by
      have hm := Nat.mul_le_mul_right (W ^ 2) hes_len_W
      have hr : (3 * W) * W ^ 2 = 3 * W ^ 3 := by ring
      omega
    have hS_BT : (esRev.map fun ab => ab.2 / W2).sum * cW2 + (esRev.map fun ab => ab.2 / W2).sum * W + esRev.length * W ^ 2 ≤
        15 * BT := by
      have hlw : (L1 / W2) * W ≤ BT :=
        le_trans (Nat.mul_le_mul_right W (show L1 / W2 ≤ L1 / W2 + 1 by omega)) (by dsimp only [BT]; omega)
      omega
    have hSum_bd : 800 * C0 * ((esRev.map fun ab => ab.2 / W2).sum * cW2 + (esRev.map fun ab => ab.2 / W2).sum * W + esRev.length * W ^ 2) ≤
        12000 * (C0 * BT) := by
      have hm := Nat.mul_le_mul_left (800 * C0) hS_BT
      have hr : 800 * C0 * (15 * BT) = 12000 * (C0 * BT) := by ring
      omega
    have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
    linarith only [h0, hsum_le, hsum_eval, hSum_bd, hSt0_enc, hOut_enc, hT0_BT, hW_BT, hW2_BT, h1_BT, hBT_C0]
  have hScan_s : (tmListScanMap PeelStEnc nat2Enc PeelOutEnc s0PeelStepFn tmS0PeelStep).spaceOf ((W2, T0_w2), esRev) ≤
      10 ^ 5 * (C0 * BS) := by
    have h0 := tmListScanMap_spaceOf_le PeelStEnc nat2Enc PeelOutEnc s0PeelStepFn tmS0PeelStep ((W2, T0_w2), esRev)
    dsimp only at h0
    rw [hpeel.2.2] at h0
    have hfold_le : ∀ (ls : List ℕ) (acc B : ℕ), acc ≤ B → (∀ x ∈ ls, x ≤ B) → ls.foldl max acc ≤ B := by
      intro ls; induction ls with
      | nil => intro acc B h _; exact h
      | cons x xs ih =>
        intro acc B ha hall
        simp only [List.foldl_cons]
        exact ih (max acc x) B (max_le ha (hall x List.mem_cons_self)) fun y hy => hall y (List.mem_cons_of_mem _ hy)
    have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
    have hsp_le : (esRev.map fun ab =>
        tmS0PeelStep.spaceOf ((W2, T0_w2.take (ab.2 / W2)), ab) +
        4 * (PeelStEnc (W2, T0_w2.take (ab.2 / W2))).length +
        2 * (nat2Enc ab).length +
        4 * (PeelStEnc (s0PeelStepFn ((W2, T0_w2.take (ab.2 / W2)), ab)).1).length +
        2 * (PeelOutEnc (s0PeelStepFn ((W2, T0_w2.take (ab.2 / W2)), ab)).2).length + 12).foldl max 0 ≤
        400 * (C0 * BS) := by
      refine hfold_le _ 0 (400 * (C0 * BS)) (Nat.zero_le _) fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨ab, hab, rfl⟩
      have hb := hStepBounds ab hab
      have hl := hab_len ab hab
      have hm_le_T0 : (ab.2 / W2) * cW2 ≤ T0.length := by rw [hT0_m]; exact Nat.mul_le_mul_right cW2 hl.2.2.2
      have hm_le_mc : ab.2 / W2 ≤ (ab.2 / W2) * cW2 := Nat.le_mul_of_pos_right _ hc_pos
      have hBS_14 : C0 * (14 * BS) = 14 * (C0 * BS) := by ring
      have hsp : tmS0PeelStep.spaceOf ((W2, T0_w2.take (ab.2 / W2)), ab) ≤ 14 * (C0 * BS) :=
        le_trans hb.2.2.2.2 (hBS_14 ▸ Nat.mul_le_mul hCp_le (by omega))
      have h1B : (PeelStEnc (W2, T0_w2.take (ab.2 / W2))).length ≤ 19 * BS := by omega
      have h2B : (PeelStEnc (s0PeelStepFn ((W2, T0_w2.take (ab.2 / W2)), ab)).1).length ≤ 19 * BS := by omega
      have h3B : (PeelOutEnc (s0PeelStepFn ((W2, T0_w2.take (ab.2 / W2)), ab)).2).length ≤ 26 * BS := by omega
      have h4B : (nat2Enc ab).length ≤ 5 * BS := by omega
      linarith only [hsp, h1B, h2B, h3B, h4B, h1_BS, hBS_C0]
    have hPairL : (pairBitEnc PeelStEnc (listBitEnc nat2Enc) ((W2, T0_w2), esRev)).length ≤ 40 * T0.length + 50 * W ^ 2 + 20 := by
      rw [pairBitEnc_length]; dsimp only; omega
    linarith only [h0, hsp_le, hPairL, hSt0_enc, hOut_enc, hT0_BS, hW_BS, hW2_BS, h1_BS, hBS_C0]
  -- Bound the remaining steps of `tmSliceS0Tape`: `tmNatDiv`, `tmNatMul`, `tmChunkLinear boolBitEnc`, `tmListReverse`
  have hQ_len : (natEnc (W2 / W1)).length ≤ W := le_trans (natEnc_length_div_le W2 W1) hW2L
  have hDivT : tmNatDiv.timeOf (W2, W1) ≤ 3 * 10 ^ 9 * W ^ 2 := by
    have h0 := tmNatDiv_timeOf_le (W2, W1); dsimp only at h0
    have hsq : ((natEnc W2).length + (natEnc W1).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hr : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    omega
  have hDivS : tmNatDiv.spaceOf (W2, W1) ≤ 10 ^ 6 * W := by have h0 := tmNatDiv_spaceOf_le (W2, W1); dsimp only at h0; omega
  have hMulT : (tmNatMul M).timeOf (W2 / W1, B1) ≤ 100 * mulTimeBound M (2 * W) + 200 * W := by
    have h0 := tmNatMul_timeOf_le M (W2 / W1, B1); dsimp only at h0
    have hm := le_mulTimeBound M (show (natEnc (W2 / W1)).length + (natEnc B1).length ≤ 2 * W by omega)
    omega
  have hMulS : (tmNatMul M).spaceOf (W2 / W1, B1) ≤ 100 * (mulTimeBound M (2 * W) * maxPushCount M.tm) + 200 * W := by
    have h0 := tmNatMul_spaceOf_le M (W2 / W1, B1); dsimp only at h0
    have hm := le_mulTimeBound M (show (natEnc (W2 / W1)).length + (natEnc B1).length ≤ 2 * W by omega)
    have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hm
    omega
  have hCh0T : (tmChunkLinear boolBitEnc).timeOf (cW2, T0) ≤ 200 * ((T0.length + 1) * Wloc) + 100 * Wloc := by
    have h0 := tmChunkLinear_timeOf_le boolBitEnc cW2 T0
    have h1 : T0.length * (10 * (natEnc cW2).length + 38) ≤ T0.length * (48 * Wloc) :=
      Nat.mul_le_mul_left _ (by omega)
    have hr : T0.length * (48 * Wloc) = 48 * (T0.length * Wloc) := by ring
    have hT0w : T0.length ≤ (T0.length + 1) * Wloc := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hWloc)
    have hT0w2 : T0.length * Wloc ≤ (T0.length + 1) * Wloc := Nat.mul_le_mul_right Wloc (Nat.le_succ _)
    have hr2 : (flatSyndromeTapeEnc T0).length = (listBitEnc boolBitEnc T0).length := rfl
    omega
  have hCh0S : (tmChunkLinear boolBitEnc).spaceOf (cW2, T0) ≤ 100 * T0.length + 20 * W := by
    have h0 := tmChunkLinear_spaceOf_le boolBitEnc cW2 T0
    have hr2 : (flatSyndromeTapeEnc T0).length = (listBitEnc boolBitEnc T0).length := rfl
    omega
  have hRevC := hCrev (listScanMap s0PeelStepFn (W2, T0_w2) esRev) trivial; dsimp only at hRevC
  have hRevT : (tmListReverse PeelOutEnc).timeOf (listScanMap s0PeelStepFn (W2, T0_w2) esRev) ≤ 205 * (C0 * BT) := by
    have hC : Crev ≤ C0 := by dsimp only [C0]; omega
    have h1 : (listBitEnc PeelOutEnc (listScanMap s0PeelStepFn (W2, T0_w2) esRev)).length + 1 ≤ 205 * BT := by omega
    have hm := Nat.mul_le_mul hC h1
    have hr : C0 * (205 * BT) = 205 * (C0 * BT) := by ring
    exact le_trans hRevC.1 (hr ▸ hm)
  have hRevS : (tmListReverse PeelOutEnc).spaceOf (listScanMap s0PeelStepFn (W2, T0_w2) esRev) ≤ 205 * (C0 * BS) := by
    have hC : Crev ≤ C0 := by dsimp only [C0]; omega
    have h1 : (listBitEnc PeelOutEnc (listScanMap s0PeelStepFn (W2, T0_w2) esRev)).length + 1 ≤ 205 * BS := by omega
    have hm := Nat.mul_le_mul hC h1
    have hr : C0 * (205 * BS) = 205 * (C0 * BS) := by ring
    exact le_trans hRevC.2.1 (hr ▸ hm)
  -- Encoding lengths of input components (bounded by `Blen := T0.length + W ^ 2 ≤ min BT BS`)
  set Blen := T0.length + W ^ 2
  have hBlen_BT : Blen ≤ BT := by
    have hT0w : T0.length ≤ (T0.length + 1) * Wloc := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hWloc)
    dsimp only [Blen, BT]; omega
  have hBlen_BS : Blen ≤ BS := by dsimp only [Blen, BS]; omega
  have h1_Blen : 1 ≤ Blen := by dsimp only [Blen]; omega
  have hParL : (pairBitEnc nat2Enc natEnc ((W1, W2), B1)).length ≤ 14 * W := by
    simp only [pairBitEnc_length]; omega
  have hDatL : (pairBitEnc flatSyndromeTapeEnc (listBitEnc nat2Enc) (T0, esRev)).length ≤ 8 * T0.length + 42 * W ^ 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (sliceS0InEnc inp).length ≤ 16 * T0.length + 84 * W ^ 2 + 30 * W := by
    dsimp only [sliceS0InEnc, inp]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL_B : (sliceS0InEnc inp).length ≤ 140 * Blen := by dsimp only [Blen]; omega
  have hW12L : (nat2Enc (W1, W2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hT0w2_B : (listBitEnc flatSyndromeTapeEnc T0_w2).length ≤ 10 * Blen := by dsimp only [Blen]; omega
  have hOut_B : (listBitEnc PeelOutEnc (listScanMap s0PeelStepFn (W2, T0_w2) esRev)).length ≤ 100 * Blen := by
    dsimp only [Blen]; omega
  have hRevOut_B : (listBitEnc PeelOutEnc (listScanMap s0PeelStepFn (W2, T0_w2) esRev).reverse).length ≤ 100 * Blen := by
    have hrev_len : (listBitEnc PeelOutEnc (listScanMap s0PeelStepFn (W2, T0_w2) esRev).reverse).length =
        (listBitEnc PeelOutEnc (listScanMap s0PeelStepFn (W2, T0_w2) esRev)).length := by
      rw [listBitEnc_length, listBitEnc_length, List.map_reverse, List.sum_reverse]
    rw [hrev_len]; exact hOut_B
  -- Bound `tmSliceS0Prep M` cleanly without unfolding `tmSliceS0Tape` into one huge term
  have hDatL_B : (pairBitEnc flatSyndromeTapeEnc (listBitEnc nat2Enc) (T0, esRev)).length ≤ 50 * Blen := by
    dsimp only [Blen]; omega
  have hT0L_B : (flatSyndromeTapeEnc T0).length ≤ 4 * Blen := by dsimp only [Blen]; omega
  have hPrep : (tmSliceS0Prep M).timeOf inp ≤ 10 ^ 14 * BT ∧ (tmSliceS0Prep M).spaceOf inp ≤ 10 ^ 13 * BS := by
    have hPar_ts := th2_fst_ts (pairBitEnc nat2Enc natEnc) (pairBitEnc flatSyndromeTapeEnc (listBitEnc nat2Enc)) inp hInL_B
    have hDat_ts := th2_snd_ts (pairBitEnc nat2Enc natEnc) (pairBitEnc flatSyndromeTapeEnc (listBitEnc nat2Enc)) inp hInL_B
    have hW12_r := th2_fst_ts nat2Enc natEnc ((W1, W2), B1) hParL
    have hB1_r := th2_snd_ts nat2Enc natEnc ((W1, W2), B1) hParL
    have hW1_r := th2_fst_ts natEnc natEnc (W1, W2) hW12L
    have hW2_r := th2_snd_ts natEnc natEnc (W1, W2) hW12L
    have hT0_r := th2_fst_ts flatSyndromeTapeEnc (listBitEnc nat2Enc) (T0, esRev) hDatL_B
    have hEs_r := th2_snd_ts flatSyndromeTapeEnc (listBitEnc nat2Enc) (T0, esRev) hDatL_B
    have hW12 : s0PrepW12.timeOf inp ≤ 10 ^ 4 * Blen ∧ s0PrepW12.spaceOf inp ≤ 10 ^ 4 * Blen := by
      have h := th2_comp_ts _ (TM2Spec.fst nat2Enc natEnc) inp hPar_ts.1 hPar_ts.2 hW12_r.1 hW12_r.2 hInL_B hParL hW12L
      dsimp only [s0PrepW12, tmSpecCongr]; exact ⟨by dsimp only [Blen]; omega, by dsimp only [Blen]; omega⟩
    have hB1 : s0PrepB1.timeOf inp ≤ 10 ^ 4 * Blen ∧ s0PrepB1.spaceOf inp ≤ 10 ^ 4 * Blen := by
      have h := th2_comp_ts _ (TM2Spec.snd nat2Enc natEnc) inp hPar_ts.1 hPar_ts.2 hB1_r.1 hB1_r.2 hInL_B hParL hB1L
      dsimp only [s0PrepB1, tmSpecCongr]; exact ⟨by dsimp only [Blen]; omega, by dsimp only [Blen]; omega⟩
    have hW1 : s0PrepW1.timeOf inp ≤ 10 ^ 5 * Blen ∧ s0PrepW1.spaceOf inp ≤ 10 ^ 5 * Blen := by
      have h := th2_comp_ts s0PrepW12 (TM2Spec.fst natEnc natEnc) inp hW12.1 hW12.2 hW1_r.1 hW1_r.2 hInL_B hW12L hW1L
      dsimp only [s0PrepW1, tmSpecCongr]; exact ⟨by dsimp only [Blen]; omega, by dsimp only [Blen]; omega⟩
    have hW2 : s0PrepW2.timeOf inp ≤ 10 ^ 5 * Blen ∧ s0PrepW2.spaceOf inp ≤ 10 ^ 5 * Blen := by
      have h := th2_comp_ts s0PrepW12 (TM2Spec.snd natEnc natEnc) inp hW12.1 hW12.2 hW2_r.1 hW2_r.2 hInL_B hW12L hW2L
      dsimp only [s0PrepW2, tmSpecCongr]; exact ⟨by dsimp only [Blen]; omega, by dsimp only [Blen]; omega⟩
    have hT0 : s0PrepT0.timeOf inp ≤ 10 ^ 4 * Blen ∧ s0PrepT0.spaceOf inp ≤ 10 ^ 4 * Blen := by
      have h := th2_comp_ts _ (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc nat2Enc)) inp hDat_ts.1 hDat_ts.2 hT0_r.1 hT0_r.2 hInL_B hDatL_B hT0L_B
      dsimp only [s0PrepT0, tmSpecCongr]; exact ⟨by dsimp only [Blen]; omega, by dsimp only [Blen]; omega⟩
    have hEs : s0PrepEs.timeOf inp ≤ 10 ^ 4 * Blen ∧ s0PrepEs.spaceOf inp ≤ 10 ^ 4 * Blen := by
      have h := th2_comp_ts _ (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc nat2Enc)) inp hDat_ts.1 hDat_ts.2 hEs_r.1 hEs_r.2 hInL_B hDatL_B hEs_enc
      dsimp only [s0PrepEs, tmSpecCongr]; exact ⟨by dsimp only [Blen]; omega, by dsimp only [Blen]; omega⟩
    have hWloc_BT : Wloc ≤ BT := le_trans hWW hW_BT
    have hMulT_BT : mulTimeBound M (2 * W) ≤ BT := by dsimp only [BT]; omega
    have hMulS_BS : mulTimeBound M (2 * W) * maxPushCount M.tm ≤ BS := by dsimp only [BS]; omega
    have hT0Wloc_BT : (T0.length + 1) * Wloc ≤ BT := by dsimp only [BT]; omega
    have hQ : s0PrepQ.timeOf inp ≤ 10 ^ 10 * BT ∧ s0PrepQ.spaceOf inp ≤ 10 ^ 7 * BS := by
      have hW21_r := th2_pair_ts s0PrepW2 s0PrepW1 inp hW2.1 hW2.2 hW1.1 hW1.2 hInL_B hW2L hW1L
      have hW21_t : _ ≤ 10 ^ 6 * BT := le_trans hW21_r.1 (by linarith only [hBlen_BT, hW_BT, h1_BT])
      have hW21_s : _ ≤ 10 ^ 6 * BS := le_trans hW21_r.2.1 (by linarith only [hBlen_BS, hW_BS, h1_BS])
      have hQ_r := th2_comp_ts _ tmNatDiv inp hW21_t hW21_s hDivT hDivS hInL_B hW21_r.2.2 hQ_len
      dsimp only [s0PrepQ, tmSpecCongr]
      exact ⟨le_trans hQ_r.1 (by linarith only [hBlen_BT, hW_BT, hW2_BT, h1_BT]),
        le_trans hQ_r.2 (by linarith only [hBlen_BS, hW_BS, h1_BS])⟩
    have hC : (s0PrepC M).timeOf inp ≤ 2 * 10 ^ 11 * BT ∧ (s0PrepC M).spaceOf inp ≤ 10 ^ 8 * BS := by
      have hQB1_r := th2_pair_ts s0PrepQ s0PrepB1 inp hQ.1 hQ.2 hB1.1 hB1.2 hInL_B hQ_len hB1L
      have hQB1_t : _ ≤ 5 * 10 ^ 10 * BT := le_trans hQB1_r.1 (by linarith only [hBlen_BT, hW_BT, h1_BT])
      have hQB1_s : _ ≤ 5 * 10 ^ 7 * BS := le_trans hQB1_r.2.1 (by linarith only [hBlen_BS, hW_BS, h1_BS])
      have hC_r := th2_comp_ts _ (tmNatMul M) inp hQB1_t hQB1_s hMulT hMulS hInL_B hQB1_r.2.2 (le_trans hcL hWW)
      dsimp only [s0PrepC, tmSpecCongr]
      exact ⟨le_trans hC_r.1 (by linarith only [hBlen_BT, hW_BT, h1_BT, hMulT_BT]),
        le_trans hC_r.2 (by linarith only [hBlen_BS, hW_BS, h1_BS, hMulS_BS])⟩
    have hT0w2 : (s0PrepT0w2 M).timeOf inp ≤ 3 * 10 ^ 12 * BT ∧ (s0PrepT0w2 M).spaceOf inp ≤ 10 ^ 9 * BS := by
      have hCT0_r := th2_pair_ts (s0PrepC M) s0PrepT0 inp hC.1 hC.2 hT0.1 hT0.2 hInL_B (le_trans hcL hWW) hT0L_B
      have hCT0_t : _ ≤ 10 ^ 12 * BT := le_trans hCT0_r.1 (by linarith only [hBlen_BT, hW_BT, h1_BT])
      have hCT0_s : _ ≤ 5 * 10 ^ 8 * BS := le_trans hCT0_r.2.1 (by linarith only [hBlen_BS, hW_BS, h1_BS])
      have hT0w2_r := th2_comp_ts _ (tmChunkLinear boolBitEnc) inp hCT0_t hCT0_s hCh0T hCh0S hInL_B hCT0_r.2.2 hT0w2_B
      dsimp only [s0PrepT0w2, tmSpecCongr]
      exact ⟨le_trans hT0w2_r.1 (by linarith only [hBlen_BT, hW_BT, hWloc_BT, h1_BT, hT0Wloc_BT]),
        le_trans hT0w2_r.2 (by linarith only [hBlen_BS, hT0_BS, hW_BS, h1_BS])⟩
    have hSt0_r := th2_pair_ts s0PrepW2 (s0PrepT0w2 M) inp hW2.1 hW2.2 hT0w2.1 hT0w2.2 hInL_B hW2L hT0w2_B
    have hSt0_t : _ ≤ 2 * 10 ^ 13 * BT := le_trans hSt0_r.1 (by linarith only [hBlen_BT, hW_BT, h1_BT])
    have hSt0_s : _ ≤ 5 * 10 ^ 9 * BS := le_trans hSt0_r.2.1 (by linarith only [hBlen_BS, hW_BS, h1_BS])
    have hScIn := th2_pair_ts _ s0PrepEs inp hSt0_t hSt0_s hEs.1 hEs.2 hInL_B hSt0_r.2.2 hEs_enc
    dsimp only [tmSliceS0Prep, tmSpecCongr]
    exact ⟨le_trans hScIn.1 (by linarith only [hBlen_BT, hW_BT, hW2_BT, h1_BT]),
      le_trans hScIn.2.1 (by linarith only [hBlen_BS, hW_BS, hW2_BS, h1_BS])⟩
  have hScInL : (pairBitEnc PeelStEnc (listBitEnc nat2Enc) (sliceS0PrepFn inp)).length ≤ 100 * Blen := by
    change (pairBitEnc PeelStEnc (listBitEnc nat2Enc) ((W2, T0_w2), esRev)).length ≤ 100 * Blen
    rw [pairBitEnc_length]; dsimp only [Blen]
    clear * - hSt0_enc hEs_enc hW_W2 h1_W2; omega
  dsimp only [tmSliceS0Tape, tmSpecCongr]
  have hScan := th2_comp_ts (tmSliceS0Prep M) (tmListScanMap PeelStEnc nat2Enc PeelOutEnc s0PeelStepFn tmS0PeelStep) inp
    hPrep.1 hPrep.2 hScan_t hScan_s hInL_B hScInL hOut_B
  have hAll := th2_comp_ts _ (tmListReverse PeelOutEnc) inp hScan.1 hScan.2 hRevT hRevS hInL_B hOut_B hRevOut_B
  have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by clear * - hC0_ge10; omega)
  have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by clear * - hC0_ge10; omega)
  have hAT : 10 ^ 16 * C0 * BT = 10 ^ 16 * (C0 * BT) := by ring
  have hAS : 10 ^ 16 * C0 * BS = 10 ^ 16 * (C0 * BS) := by ring
  refine ⟨?_, ?_⟩
  · exact le_trans hAll.1 (by linarith only [hBlen_BT, h1_BT, hBT_C0, hAT])
  · exact le_trans hAll.2 (by linarith only [hBlen_BS, h1_BS, hBS_C0, hAS])

attribute [irreducible] tmSliceS0Tape

/-- Linear-time, linear-space final gap clipper + prepend `2 :: 1 :: ...`. -/
noncomputable def tmThm2FinishGaps :
    TM2Spec (pairBitEnc natEnc (listBitEnc natEnc)) (listBitEnc natEnc)
      (fun q => 2 :: 1 :: (scanRangeGaps 0 (q.1 + 1) q.2).tail) :=
  let eIn := pairBitEnc natEnc (listBitEnc natEnc)
  let mN := TM2Spec.fst natEnc (listBitEnc natEnc)
  let mP := TM2Spec.snd natEnc (listBitEnc natEnc)
  let mN1 := TM2Spec.comp (TM2Spec.pair mN (TM2Spec.const eIn natEnc 1)) tmNatAdd
  let mScan := TM2Spec.comp (TM2Spec.pair (TM2Spec.const eIn natEnc 0) (TM2Spec.pair mN1 mP)) tmScanRangeGaps
  let mTail := TM2Spec.comp mScan (tmListTail natEnc 0 rfl)
  let mC1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const eIn natEnc 1) mTail) (tmListCons natEnc)
  let mC2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const eIn natEnc 2) mC1) (tmListCons natEnc)
  tmSpecCongr mC2 (fun _ => rfl)

theorem tmThm2FinishGaps_bounds :
    ∃ C : ℕ, ∀ (N : ℕ) (P_odd : List ℕ),
      tmThm2FinishGaps.timeOf (N, P_odd) ≤ C * ((natEnc N).length + gapStreamBits P_odd + 1) ∧
      tmThm2FinishGaps.spaceOf (N, P_odd) ≤ C * ((natEnc N).length + gapStreamBits P_odd + 1) := by
  obtain ⟨Ctl, hCtl⟩ := isLin_tmListTail natEnc 0 rfl
  refine ⟨10 ^ 13 * (Ctl + 10), fun N P_odd => ?_⟩
  set q := (N, P_odd)
  set B := (natEnc N).length + gapStreamBits P_odd + 1
  have hP_len : (listBitEnc natEnc P_odd).length = 2 * gapStreamBits P_odd := natListEnc_length_eq P_odd
  have hSc_gb : gapStreamBits (scanRangeGaps 0 (N + 1) P_odd) ≤ gapStreamBits P_odd + 1 :=
    gapStreamBits_scanRangeGaps_le 0 (N + 1) P_odd
  have hSc_len : (listBitEnc natEnc (scanRangeGaps 0 (N + 1) P_odd)).length ≤ 2 * B := by
    have h1 : (listBitEnc natEnc (scanRangeGaps 0 (N + 1) P_odd)).length =
        2 * gapStreamBits (scanRangeGaps 0 (N + 1) P_odd) := natListEnc_length_eq _
    dsimp only [B]; omega
  have hTl_len : (listBitEnc natEnc (scanRangeGaps 0 (N + 1) P_odd).tail).length ≤ 2 * B := by
    cases h : scanRangeGaps 0 (N + 1) P_odd with
    | nil => simp [listBitEnc]
    | cons _ _ =>
      rw [h] at hSc_len
      simp only [List.tail_cons, listBitEnc_length, List.map_cons, List.sum_cons] at hSc_len ⊢; omega
  have hN1_len : (natEnc (N + 1)).length ≤ B + 2 := by
    have := natEnc_length_add_le N 1; rw [natEnc_length_one] at this; dsimp only [B]; omega
  have hInL : (pairBitEnc natEnc (listBitEnc natEnc) q).length ≤ 4 * B := by
    rw [pairBitEnc_length]; dsimp only [q, B] at hP_len ⊢; omega
  have hScT := tmScanRangeGaps_timeOf_le 0 (N + 1) P_odd
  have hScS := tmScanRangeGaps_spaceOf_le 0 (N + 1) P_odd
  have h0_l : (scNatEnc 0).length = 0 := rfl
  have hN1_sc : (scNatEnc (N + 1)).length ≤ B + 2 := hN1_len
  have hTlC := hCtl (scanRangeGaps 0 (N + 1) P_odd); dsimp only at hTlC
  have hC1_len : (listBitEnc natEnc (1 :: (scanRangeGaps 0 (N + 1) P_odd).tail)).length ≤ 2 * B + 4 := by
    rw [listBitEnc_length] at hTl_len ⊢
    simp only [List.map_cons, List.sum_cons, natEnc_length_one]
    omega
  have hC2_len : (listBitEnc natEnc (2 :: 1 :: (scanRangeGaps 0 (N + 1) P_odd).tail)).length ≤ 2 * B + 10 := by
    rw [listBitEnc_length] at hC1_len ⊢
    simp only [List.map_cons, List.sum_cons] at hC1_len ⊢
    have : (natEnc 2).length = 2 := rfl
    omega
  have hB1 : 1 ≤ B := Nat.succ_pos _
  unfold tmThm2FinishGaps
  rw [tmSpecCongr_timeOf, tmSpecCongr_spaceOf]
  have hN_t : (TM2Spec.fst natEnc (listBitEnc natEnc)).timeOf q ≤ 40 * B := by
    rw [tm2Spec_fst_timeOf]; dsimp only [q, B] at hInL hP_len ⊢; omega
  have hN_s : (TM2Spec.fst natEnc (listBitEnc natEnc)).spaceOf q ≤ 40 * B := by
    rw [tm2Spec_fst_spaceOf]; dsimp only [q, B] at hInL hP_len ⊢; omega
  have hP_t : (TM2Spec.snd natEnc (listBitEnc natEnc)).timeOf q ≤ 40 * B := by
    rw [tm2Spec_snd_timeOf]; dsimp only [q, B] at hInL hP_len ⊢; omega
  have hP_s : (TM2Spec.snd natEnc (listBitEnc natEnc)).spaceOf q ≤ 40 * B := by
    rw [tm2Spec_snd_spaceOf]; dsimp only [q, B] at hInL hP_len ⊢; omega
  have hC0_t : (TM2Spec.const (pairBitEnc natEnc (listBitEnc natEnc)) natEnc 0).timeOf q ≤ 40 * B := by
    rw [tm2Spec_const_timeOf]; omega
  have hC0_s : (TM2Spec.const (pairBitEnc natEnc (listBitEnc natEnc)) natEnc 0).spaceOf q ≤ 40 * B := by
    rw [tm2Spec_const_spaceOf]; have : (natEnc 0).length = 0 := natEnc_length_zero; omega
  have hC1_t : (TM2Spec.const (pairBitEnc natEnc (listBitEnc natEnc)) natEnc 1).timeOf q ≤ 40 * B := by
    rw [tm2Spec_const_timeOf]; omega
  have hC1_s : (TM2Spec.const (pairBitEnc natEnc (listBitEnc natEnc)) natEnc 1).spaceOf q ≤ 40 * B := by
    rw [tm2Spec_const_spaceOf]; have : (natEnc 1).length = 1 := natEnc_length_one; omega
  have hC2_t : (TM2Spec.const (pairBitEnc natEnc (listBitEnc natEnc)) natEnc 2).timeOf q ≤ 40 * B := by
    rw [tm2Spec_const_timeOf]; omega
  have hC2_s : (TM2Spec.const (pairBitEnc natEnc (listBitEnc natEnc)) natEnc 2).spaceOf q ≤ 40 * B := by
    rw [tm2Spec_const_spaceOf]; have : (natEnc 2).length = 2 := rfl; omega
  have hN1p := th2_pair_ts _ _ q hN_t hN_s hC1_t hC1_s hInL (show (natEnc N).length ≤ B by dsimp only [B]; omega) (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
  have hAddT : tmNatAdd.timeOf (N, 1) ≤ 10 ^ 4 * B := by have h0 := tmNatAdd_timeOf_le (N, 1); dsimp only at h0; rw [natEnc_length_one] at h0; dsimp only [B]; omega
  have hAddS : tmNatAdd.spaceOf (N, 1) ≤ 10 ^ 3 * B := by have h0 := tmNatAdd_spaceOf_le (N, 1); dsimp only at h0; rw [natEnc_length_one] at h0; dsimp only [B]; omega
  have hN1 := th2_comp_ts _ tmNatAdd q hN1p.1 hN1p.2.1 hAddT hAddS hInL hN1p.2.2 hN1_len
  have hN1P := th2_pair_ts _ _ q hN1.1 hN1.2 hP_t hP_s hInL hN1_len (show (listBitEnc natEnc P_odd).length ≤ 2 * B by dsimp only [B]; omega)
  have hScIn := th2_pair_ts _ _ q hC0_t hC0_s hN1P.1 hN1P.2.1 hInL (show (natEnc 0).length ≤ 0 by simp [natEnc_zero]) hN1P.2.2
  have hSc := th2_comp_ts _ tmScanRangeGaps q hScIn.1 hScIn.2.1
    (le_trans hScT (by dsimp only [B]; omega) : _ ≤ 4 * 10 ^ 6 * B)
    (le_trans hScS (by dsimp only [B]; omega) : _ ≤ 2 * 10 ^ 4 * B) hInL hScIn.2.2 hSc_len
  have hTl := th2_comp_ts _ (tmListTail natEnc 0 rfl) q hSc.1 hSc.2
    (le_trans hTlC.1 (by have := Nat.mul_le_mul_left Ctl (show (listBitEnc natEnc (scanRangeGaps 0 (N + 1) P_odd)).length + 1 ≤ 3 * B by omega); linarith) : _ ≤ 3 * (Ctl * B))
    (le_trans hTlC.2.1 (by have := Nat.mul_le_mul_left Ctl (show (listBitEnc natEnc (scanRangeGaps 0 (N + 1) P_odd)).length + 1 ≤ 3 * B by omega); linarith) : _ ≤ 3 * (Ctl * B))
    hInL hSc_len hTl_len
  have h1Tl := th2_pair_ts _ _ q hC1_t hC1_s hTl.1 hTl.2 hInL (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one]) hTl_len
  have hCons1T : (tmListCons natEnc).timeOf (1, (scanRangeGaps 0 (N + 1) P_odd).tail) ≤ 10 ^ 3 * B := by
    have h0 := tmListCons_timeOf_le natEnc (1, (scanRangeGaps 0 (N + 1) P_odd).tail); dsimp only at h0; rw [natEnc_length_one] at h0; omega
  have hCons1S : (tmListCons natEnc).spaceOf (1, (scanRangeGaps 0 (N + 1) P_odd).tail) ≤ 10 ^ 3 * B := by
    have h0 := tmListCons_spaceOf_le natEnc (1, (scanRangeGaps 0 (N + 1) P_odd).tail); dsimp only at h0; rw [natEnc_length_one] at h0; omega
  have hC1 := th2_comp_ts _ (tmListCons natEnc) q h1Tl.1 h1Tl.2.1 hCons1T hCons1S hInL h1Tl.2.2 hC1_len
  have h2C1 := th2_pair_ts _ _ q hC2_t hC2_s hC1.1 hC1.2 hInL (show (natEnc 2).length ≤ 2 by rfl) hC1_len
  have hCons2T : (tmListCons natEnc).timeOf (2, 1 :: (scanRangeGaps 0 (N + 1) P_odd).tail) ≤ 10 ^ 3 * B := by
    have h0 := tmListCons_timeOf_le natEnc (2, 1 :: (scanRangeGaps 0 (N + 1) P_odd).tail); dsimp only at h0
    have : (natEnc 2).length = 2 := rfl; omega
  have hCons2S : (tmListCons natEnc).spaceOf (2, 1 :: (scanRangeGaps 0 (N + 1) P_odd).tail) ≤ 10 ^ 3 * B := by
    have h0 := tmListCons_spaceOf_le natEnc (2, 1 :: (scanRangeGaps 0 (N + 1) P_odd).tail); dsimp only at h0
    have : (natEnc 2).length = 2 := rfl; omega
  have hAll := th2_comp_ts _ (tmListCons natEnc) q h2C1.1 h2C1.2.1 hCons2T hCons2S hInL h2C1.2.2 hC2_len
  have hC_ge10 : 10 ≤ Ctl + 10 := by omega
  have hCtlB : Ctl * B ≤ (Ctl + 10) * B := Nat.mul_le_mul_right B (by omega)
  have hB_C : B ≤ (Ctl + 10) * B := Nat.le_mul_of_pos_left B (by omega)
  have hA : 10 ^ 13 * (Ctl + 10) * B = 10 ^ 13 * ((Ctl + 10) * B) := by ring
  refine ⟨?_, ?_⟩
  · exact le_trans hAll.1 (by linarith only [hB1, hCtlB, hB_C, hA])
  · exact le_trans hAll.2 (by linarith only [hB1, hCtlB, hB_C, hA])

attribute [irreducible] tmThm2FinishGaps

/-- Exact small-input fallback machine computing `N ↦ primeGapsUpTo N` for ALL `N : ℕ`
via `tmPrimesUpToSmall` followed by `tmGapEncodeChunk` on `(none, primesUpTo N)`. -/
noncomputable def tmThm2Fallback : TM2Spec natEnc (listBitEnc natEnc) primeGapsUpTo :=
  let mRaw := TM2Spec.comp
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc optNatEnc none) tmPrimesUpToSmall) tmGapEncodeChunk)
    (TM2Spec.snd optNatEnc (listBitEnc natEnc))
  tmSpecCongr mRaw (fun N => by
    dsimp only [mRaw, gapEncodeChunk]
    cases h : primesUpTo N with
    | nil => simp [primeGapsUpTo, h]
    | cons p ps => simp only [primeGapsUpTo, h])

attribute [irreducible] tmThm2Fallback

/-- Per-step sum version of `tmListFoldl_timeOf_le`, summing step times and per-step state sizes
without inflating by `xs.length * max_state_size` (critical for geometric `S₀` epochs!). -/
lemma tmListFoldl_timeOf_le_sum {σ α : Type}
    (es : σ → List Bool) (ea : α → List Bool) (step : σ × α → σ)
    (M_step : TM2Spec (pairBitEnc es ea) es step)
    (s0 : σ) (xs : List α) (T_k L_k : ℕ → ℕ)
    (hs0 : (es s0).length ≤ L_k 0)
    (hInv : ∀ (k : ℕ) (s : σ) (a : α) (hk : k < xs.length),
      s = (xs.take k).foldl (fun st x => step (st, x)) s0 →
      a = xs[k] →
      M_step.timeOf (s, a) ≤ T_k k ∧ (es s).length ≤ L_k k ∧ (es (step (s, a))).length ≤ L_k (k + 1)) :
    (tmListFoldl es ea step M_step).timeOf (s0, xs) ≤
      ((List.range xs.length).map fun k => 8 * T_k k + 240 * L_k k + 240 * L_k (k + 1) + 600).sum +
        200 * (listBitEnc ea xs).length + 100 * L_k 0 + 100 * L_k xs.length + 400 := by
  set mStep : TM2Spec (pairBitEnc es ea) (pairBitEnc (listBitEnc unitBitEnc) es)
      (fun q => ([], step q)) :=
    TM2Spec.pair (TM2Spec.const (pairBitEnc es ea) (listBitEnc unitBitEnc) []) M_step
  have hEq : ∀ (s : σ) (ys : List α),
      (PrimeCounting.listScanRev (fun q : σ × α => (([] : List Unit), step q)) s ys).1 =
        ys.foldl (fun st x => step (st, x)) s ∧
      (PrimeCounting.listScanRev (fun q : σ × α => (([] : List Unit), step q)) s ys).2 = [] := by
    intro s ys; induction ys generalizing s with
    | nil => simp [PrimeCounting.listScanRev]
    | cons y rest ih =>
      simp only [PrimeCounting.listScanRev, List.foldl_cons]
      rcases ih (step (s, y)) with ⟨h1, h2⟩
      exact ⟨h1, by simp [h2]⟩
  have hStepT : ∀ q : σ × α, mStep.timeOf q ≤
      2 * M_step.timeOf q + 24 * (es q.1).length + 12 * (ea q.2).length +
        8 * (es (step q)).length + 60 := by
    intro q; dsimp only [mStep]
    rw [tm2Spec_pair_timeOf, tm2Spec_const_timeOf]
    simp only [pairBitEnc_length, listBitEnc, List.length_nil]; omega
  have hScanT := tmListScanStream_timeOf_le mStep (s0, xs)
  have hSum : PrimeCounting.listScanTime es ea unitBitEnc
      (fun q => ([], step q)) mStep.timeOf s0 xs ≤
      ((List.range xs.length).map fun k => 4 * T_k k + 120 * L_k k + 120 * L_k (k + 1) + 300).sum +
        40 * (listBitEnc ea xs).length := by
    have hL : ∀ (off : ℕ) (s : σ) (ys : List α),
        (∀ (k : ℕ) s' a (hk : k < ys.length),
          s' = (ys.take k).foldl (fun st x => step (st, x)) s → a = ys[k] →
          M_step.timeOf (s', a) ≤ T_k (off + k) ∧ (es s').length ≤ L_k (off + k) ∧
            (es (step (s', a))).length ≤ L_k (off + k + 1)) →
        PrimeCounting.listScanTime es ea unitBitEnc (fun q => ([], step q)) mStep.timeOf s ys ≤
          ((List.range ys.length).map fun k => 4 * T_k (off + k) + 120 * L_k (off + k) + 120 * L_k (off + k + 1) + 300).sum +
            40 * (listBitEnc ea ys).length := by
      intro off s ys
      induction ys generalizing off s with
      | nil => intro _; simp [PrimeCounting.listScanTime]
      | cons y rest ih =>
        intro hI
        have h0 := hI 0 s y (by simp) (by simp) rfl
        have hst := hStepT (s, y); dsimp only at hst
        have hr := ih (off + 1) (step (s, y)) (fun k s' a hk hs' ha => by
          have h1 := hI (k + 1) s' a (by simp; omega) (by simpa [List.take_succ_cons] using hs') ha
          have heq1 : off + (k + 1) = off + 1 + k := by omega
          rw [heq1] at h1; exact h1)
        simp only [PrimeCounting.listScanTime, List.length_cons, listBitEnc_length,
          List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hr ⊢
        rw [list_range_succ', List.map_cons, List.sum_cons, List.map_map]
        have hcongr : (List.range rest.length).map ((fun k => 4 * T_k (off + k) + 120 * L_k (off + k) + 120 * L_k (off + k + 1) + 300) ∘ (· + 1)) =
            (List.range rest.length).map (fun k => 4 * T_k (off + 1 + k) + 120 * L_k (off + 1 + k) + 120 * L_k (off + 1 + k + 1) + 300) := by
          refine List.map_congr_left fun k _ => ?_
          have h1 : off + (k + 1) = off + 1 + k := by omega
          simp only [Function.comp_apply, h1]
        rw [hcongr]
        simp only [Nat.add_zero] at h0 ⊢
        omega
    simpa only [Nat.zero_add] using hL 0 s0 xs (by simpa only [Nat.zero_add] using hInv)
  have hfin : (es (xs.foldl (fun st x => step (st, x)) s0)).length ≤ L_k xs.length := by
    cases hlen : xs.length with
    | zero => rw [List.length_eq_zero_iff.mp hlen]; exact hs0
    | succ m =>
      have hlast := hInv m ((xs.take m).foldl (fun st x => step (st, x)) s0) xs[m] (by omega) rfl rfl
      have htake : xs = xs.take m ++ [xs[m]] := by
        have h1 := List.take_append_drop m xs
        have h2 : xs.drop m = [xs[m]] := by
          rw [List.drop_eq_getElem_cons (by omega)]
          have : xs.drop (m + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [this]
        rw [h2] at h1; exact h1.symm
      conv_lhs => rw [htake, List.foldl_append]
      exact hlast.2.2
  have hdbl : 2 * ((List.range xs.length).map fun k => 4 * T_k k + 120 * L_k k + 120 * L_k (k + 1) + 300).sum =
      ((List.range xs.length).map fun k => 8 * T_k k + 240 * L_k k + 240 * L_k (k + 1) + 600).sum := by
    induction (List.range xs.length) with
    | nil => simp
    | cons x ls ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]; ring
  dsimp only [tmListFoldl, tmSpecCongr]
  rw [tm2Spec_comp_timeOf, tm2Spec_fst_timeOf, pairBitEnc_length]
  dsimp only [mStep] at hScanT hSum ⊢
  have hpair_eq : PrimeCounting.listScanRev (fun q : σ × α => (([] : List Unit), step q)) s0 xs =
      (xs.foldl (fun st x => step (st, x)) s0, []) :=
    Prod.ext (hEq s0 xs).1 (hEq s0 xs).2
  rw [hpair_eq] at hScanT ⊢
  simp only [pairBitEnc_length, listBitEnc, List.length_nil] at hScanT ⊢
  omega

end PrimeFinTM2.TM2.Main
