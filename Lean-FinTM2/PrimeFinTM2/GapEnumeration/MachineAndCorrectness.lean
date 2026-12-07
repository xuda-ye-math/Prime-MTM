import PrimeFinTM2.GapEnumeration.MachineSubroutines

/-!
# Theorem 2 End-to-End `FinTM2` Machine & Functional Correctness

Constructs the concrete deterministic `Turing.FinTM2` machine `tmTheorem2Gaps M`
computing `N ↦ primeGapsUpTo N` for all `N : ℕ` (parametric in any `FinTM2` multiplier `M`),
proves exact functional correctness for all `N : ℕ` (combining the small-input fallback
`tmThm2Fallback` for `N < thm2ThresholdN0` with the fast compressed-sieve pipeline
`tmThm2FastPath M` for `N ≥ thm2ThresholdN0`), and establishes flat deterministic `ℕ`
time and working-space bounds for every submachine in terms of its constituent oracle calls.

The machine `tmTheorem2Gaps`, its parts `tmThm2StepInterval` and `tmThm2InitOddPrimes`, and the
threshold `thm2ThresholdN0` are used by `MachineAsymptoticTimeAndSpace.lean`.
-/

open Turing Computability Asymptotics Filter Real
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.PrimeCounting PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: Threshold `thm2ThresholdN0` & Pure `gapEncodeFromPrev` Algebra -/

/-- Pure threshold `N₀` (independent of the multiplier `M`) above which `eventually_thm2Params_basic`
and all Theorem 2 fast-path preconditions hold unconditionally. -/
noncomputable def thm2ThresholdN0 : ℕ :=
  Classical.choose (eventually_atTop.mp eventually_thm2Params_basic)

lemma thm2ThresholdN0_spec {N : ℕ} (hN : thm2ThresholdN0 ≤ N) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ)
    let l2 := log2 (N : ℝ)
    let l3 := log3 (N : ℝ)
    1000 ≤ N ∧ 20000 ≤ l1 ∧ 1000 ≤ l2 ∧ 200 ≤ l3 ∧
    thm2FastGuard N p = true ∧
    (N : ℝ) < (p.n : ℝ) ∧ (p.n : ℝ) ≤ 2 * (N : ℝ) ∧
    l1 / 2 ≤ (p.N1hat : ℝ) ∧ (p.N1hat : ℝ) ≤ 2 * l1 ∧
    l2 / 2 ≤ (p.R1 : ℝ) ∧ (p.R1 : ℝ) ≤ 2 * l2 ∧
    (p.R2 : ℝ) ≤ 4 * l2 ∧ (p.R3 : ℝ) ≤ 1000 * l2 ∧ (p.R4 : ℝ) ≤ 1000 * l2 ∧
    (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 ∧
    l1 / (50000 * l2) ≤ (p.B2 : ℝ) ∧ (p.B2 : ℝ) ≤ l1 ∧
    l1 / 2000 ≤ (p.W1 : ℝ) ∧ (p.W1 : ℝ) ≤ l1 / 500 ∧
    l1 ^ (2 * cParam + 11) ≤ (p.W2 : ℝ) ∧ (p.W2 : ℝ) ≤ l1 ^ (2 * cParam + 12) ∧
    Real.exp (20 * l2 * l3) ≤ (p.W3 : ℝ) ∧ (p.W3 : ℝ) ≤ Real.exp (45 * l2 * l3) ∧
    (p.L1 : ℝ) ≤ 4 * (N : ℝ) / l2 ∧
    (thm2ConvBitN p : ℝ) ≤ 4 * l1 ∧
    (thm2WorkW p : ℝ) ≤ 4000 * l1 ∧
    (thm2NearE p : ℝ) ≤ 40 * l2 ∧
    ((2 ^ thm2NearE p : ℕ) : ℝ) ≤ 8192 * (2 * l1) ^ 10 ∧
    ((PrimeMTM.rho p.W3 : ℝ) / (p.W3 : ℝ)) ≤ l1 ^ (-12 : ℤ) ∧
    (p.W2.divisors.card : ℝ) ≤ l1 ∧
    (p.W3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) :=
  Classical.choose_spec (eventually_atTop.mp eventually_thm2Params_basic) N hN

/-- Canonical odd-prime list in `[3, X)` for any `X : ℕ`. -/
def thm2OddPrimesBelow (X : ℕ) : List ℕ :=
  (List.range' 3 (X - 3)).filter Nat.Prime

/-- Canonical `(prev, P_odd)` state for odd primes `< X`. -/
def thm2OddPrimeState (X : ℕ) : ℕ × List ℕ :=
  gapEncodeFromPrev 0 (thm2OddPrimesBelow X)

lemma thm2OddPrimesBelow_pairwise_lt (X : ℕ) :
    (thm2OddPrimesBelow X).Pairwise (· < ·) := by
  have hrg : ∀ s k, (List.range' s k).Pairwise (· < ·) := by
    intro s k; induction k generalizing s with
    | zero => simp
    | succ k ih =>
      rw [List.range'_succ, List.pairwise_cons]
      exact ⟨fun y hy => by have := List.mem_range'.mp hy; omega, ih (s + 1)⟩
  exact (hrg 3 (X - 3)).filter _

lemma thm2OddPrimesBelow_mem_iff {X q : ℕ} :
    q ∈ thm2OddPrimesBelow X ↔ q.Prime ∧ 3 ≤ q ∧ q < X := by
  simp only [thm2OddPrimesBelow, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨hp, h1, by omega⟩
  · rintro ⟨hp, h1, h2⟩; exact ⟨⟨h1, by omega⟩, hp⟩

lemma thm2OddPrimesBelow_append {X L : ℕ} (hX3 : 3 ≤ X) :
    thm2OddPrimesBelow X ++ (List.range' X L).filter Nat.Prime =
      thm2OddPrimesBelow (X + L) := by
  unfold thm2OddPrimesBelow
  have h1 : 3 + (X - 3) = X := by omega
  have h2 : X + L - 3 = (X - 3) + L := by omega
  rw [h2, ← List.range'_append, Nat.one_mul, h1, List.filter_append]

lemma gapDecode_gapEncodeFromPrev_zero {ps : List ℕ}
    (hpw : ps.Pairwise (· < ·)) (hpos : ∀ x ∈ ps, 0 < x) :
    gapDecode (gapEncodeFromPrev 0 ps).2 = ps := by
  have hdec_aux : ∀ (p : ℕ) (ys : List ℕ),
      ys.Pairwise (· < ·) → (∀ y ∈ ys, p < y) →
      gapDecodeAux p (gapEncodeAux p ys) = ys := by
    intro p ys; induction ys generalizing p with
    | nil => intro _ _; rfl
    | cons y rest ih =>
      intro hpw' hgt
      have hpy : p < y := hgt y List.mem_cons_self
      have hrec := ih y (List.pairwise_cons.mp hpw').2 (List.pairwise_cons.mp hpw').1
      simp only [gapEncodeAux, gapDecodeAux, Nat.add_sub_cancel' hpy.le]
      exact congrArg (y :: ·) hrec
  cases ps with
  | nil => rfl
  | cons p rest =>
    simp only [gapEncodeFromPrev, gapDecode]
    have hpw' := List.pairwise_cons.mp hpw
    exact congrArg (p :: ·) (hdec_aux p rest hpw'.2 hpw'.1)

lemma gapDecode_thm2OddPrimeState (X : ℕ) :
    gapDecode (thm2OddPrimeState X).2 = thm2OddPrimesBelow X :=
  gapDecode_gapEncodeFromPrev_zero (thm2OddPrimesBelow_pairwise_lt X)
    (fun q hq => by have := thm2OddPrimesBelow_mem_iff.mp hq; omega)

lemma thm2OddPrimeState_fst_le (X : ℕ) : (thm2OddPrimeState X).1 ≤ X := by
  unfold thm2OddPrimeState
  cases h : thm2OddPrimesBelow X with
  | nil => simp [gapEncodeFromPrev]
  | cons p rest =>
    simp only [gapEncodeFromPrev]
    have hmem : (p :: rest).getLastD p ∈ thm2OddPrimesBelow X := by
      rw [h]
      have hgl : ∀ (a : ℕ) (ls : List ℕ), (a :: ls).getLastD a ∈ a :: ls := by
        intro a ls; induction ls generalizing a with
        | nil => simp
        | cons b bs ih =>
          have heq : (a :: b :: bs).getLastD a = (b :: bs).getLastD b := by
            cases bs <;> rfl
          rw [heq]; exact List.mem_cons_of_mem a (ih b)
      exact hgl p rest
    have hlt := (thm2OddPrimesBelow_mem_iff.mp hmem).2.2
    have hgl_eq : rest.getLastD p = (p :: rest).getLastD p := by cases rest <;> rfl
    rw [hgl_eq]
    exact Nat.le_of_lt hlt

private lemma pairwise_lt_eq_of_mem_iff : ∀ {l1 l2 : List ℕ},
    l1.Pairwise (· < ·) → l2.Pairwise (· < ·) → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr List.mem_cons_self) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).mp List.mem_cons_self) (by simp)
  | x :: xs, y :: ys, h1, h2, h => by
    have hx_in : x ∈ y :: ys := (h x).mp List.mem_cons_self
    have hy_in : y ∈ x :: xs := (h y).mpr List.mem_cons_self
    have h1' := List.pairwise_cons.mp h1
    have h2' := List.pairwise_cons.mp h2
    have hxy : x = y := by
      rcases List.mem_cons.mp hx_in with rfl | hxs
      · rfl
      · rcases List.mem_cons.mp hy_in with rfl | hys
        · rfl
        · have := h1'.1 y hys; have := h2'.1 x hxs; omega
    subst hxy
    refine congrArg (x :: ·) (pairwise_lt_eq_of_mem_iff h1'.2 h2'.2 fun z => ?_)
    constructor
    · intro hz
      have hlt := h1'.1 z hz
      rcases List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem x hz)) with rfl | hzy
      · omega
      · exact hzy
    · intro hz
      have hlt := h2'.1 z hz
      rcases List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem x hz)) with rfl | hzx
      · omega
      · exact hzx

lemma primesUpTo_tail_eq_thm2OddPrimesBelow {n0 : ℕ} (hn0 : 3 ≤ n0) :
    (primesUpTo (n0 - 1)).tail = thm2OddPrimesBelow n0 := by
  have hmem : ∀ q, q ∈ primesUpTo (n0 - 1) ↔ q.Prime ∧ q < n0 := by
    intro q; rw [spec_primesUpTo_mem_iff]
    constructor
    · rintro ⟨hp, hle⟩; exact ⟨hp, by omega⟩
    · rintro ⟨hp, hlt⟩; exact ⟨hp, by omega⟩
  have h2 : 2 ∈ primesUpTo (n0 - 1) := (hmem 2).mpr ⟨Nat.prime_two, by omega⟩
  have hpw := primesUpTo_pairwise_lt (n0 - 1)
  cases hp : primesUpTo (n0 - 1) with
  | nil => rw [hp] at h2; cases h2
  | cons p0 rest =>
    rw [hp] at h2 hpw hmem
    have hp0_mem := (hmem p0).mp List.mem_cons_self
    have hp0_ge2 : 2 ≤ p0 := hp0_mem.1.two_le
    have hp0_eq2 : p0 = 2 := by
      rcases List.mem_cons.mp h2 with rfl | h2r
      · rfl
      · have := (List.pairwise_cons.mp hpw).1 2 h2r; omega
    subst hp0_eq2
    simp only [List.tail_cons]
    refine pairwise_lt_eq_of_mem_iff (List.pairwise_cons.mp hpw).2
      (thm2OddPrimesBelow_pairwise_lt n0) (fun q => ?_)
    rw [thm2OddPrimesBelow_mem_iff]
    constructor
    · intro hq
      have hlt : 2 < q := (List.pairwise_cons.mp hpw).1 q hq
      have hq' := (hmem q).mp (List.mem_cons_of_mem 2 hq)
      exact ⟨hq'.1, by omega, hq'.2⟩
    · rintro ⟨hpr, hq3, hqlt⟩
      have hq' := (hmem q).mpr ⟨hpr, hqlt⟩
      rcases List.mem_cons.mp hq' with rfl | hqr
      · omega
      · exact hqr

/-! ## Section 2: Small-Prime Initialization Machine (`tmThm2InitOddPrimes`) -/

/-- Pure function computing `(prev0, P_odd0) = gapEncodeFromPrev 0 (primesUpTo (n0 - 1)).tail`. -/
def thm2InitOddPrimesFn (n0 : ℕ) : ℕ × List ℕ :=
  encodeLocalOffsets ((0, 0), (primesUpTo (n0 - 1)).tail)

lemma thm2InitOddPrimesFn_eq {n0 : ℕ} (hn0 : 3 ≤ n0) :
    thm2InitOddPrimesFn n0 = thm2OddPrimeState n0 := by
  unfold thm2InitOddPrimesFn thm2OddPrimeState
  rw [primesUpTo_tail_eq_thm2OddPrimesBelow hn0, encodeLocalOffsets_eq]
  have hmap : (thm2OddPrimesBelow n0).map (0 + ·) = thm2OddPrimesBelow n0 := by
    simp
  rw [hmap]

private noncomputable def tmInitSub1 : TM2Spec natEnc natEnc (fun n0 => n0 - 1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub)
    (fun _ => rfl)

private noncomputable def tmInitPrimesTail :
    TM2Spec natEnc (listBitEnc natEnc) (fun n0 => (primesUpTo (n0 - 1)).tail) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmInitSub1 tmPrimesUpToSmall) (tmListTail natEnc 0 rfl))
    (fun _ => rfl)

/-- Deterministic `FinTM2` machine computing `(prev0, P_odd0)` for all odd primes `< n0`. -/
noncomputable def tmThm2InitOddPrimes :
    TM2Spec natEnc (pairBitEnc natEnc (listBitEnc natEnc)) thm2InitOddPrimesFn :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc nat2Enc (0, 0)) tmInitPrimesTail)
    tmEncodeLocalOffsets) (fun _ => rfl)

theorem tmThm2InitOddPrimes_bounds :
    ∃ C : ℕ, ∀ (n0 W : ℕ), 1 ≤ W → (natEnc n0).length ≤ W →
      tmThm2InitOddPrimes.timeOf n0 ≤ C * (tmPrimesUpToSmall.timeOf (n0 - 1) + (n0 + 1) * W) ∧
      tmThm2InitOddPrimes.spaceOf n0 ≤ C * (tmPrimesUpToSmall.spaceOf (n0 - 1) + (n0 + 1) * W) ∧
      (pairBitEnc natEnc (listBitEnc natEnc) (thm2InitOddPrimesFn n0)).length ≤ C * ((n0 + 1) * W) := by
  obtain ⟨Ctl, hCtl⟩ := isLin_tmListTail natEnc 0 rfl
  obtain ⟨Cel, hCel⟩ := tmEncodeLocalOffsets_bounds
  set C0 := Ctl + Cel + 10
  refine ⟨10 ^ 8 * C0, fun n0 W hW hn0W => ?_⟩
  set ps := primesUpTo (n0 - 1)
  set psT := ps.tail
  set n1 := n0 - 1
  have hn1W : (natEnc n1).length ≤ W := le_trans (natEnc_length_mono (Nat.sub_le n0 1)) hn0W
  have hps_elem : ∀ p ∈ ps, (natEnc p).length ≤ W := fun p hp =>
    le_trans (natEnc_length_mono (by have := (spec_primesUpTo_mem_iff.mp hp).2; omega : p ≤ n0)) hn0W
  have hps_len : ps.length ≤ n0 + 1 := by
    dsimp only [ps, primesUpTo]
    have h1 := List.length_filter_le (fun k => decide k.Prime) (List.range (n0 - 1 + 1))
    rw [List.length_range] at h1; omega
  have hps_enc : (listBitEnc natEnc ps).length ≤ 4 * ((n0 + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W ps hps_elem
    have h2 : ps.length * (2 * W + 2) ≤ (n0 + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
    have hr : (n0 + 1) * (4 * W) = 4 * ((n0 + 1) * W) := by ring
    omega
  have hpsT_len : psT.length ≤ n0 + 1 := by
    dsimp only [psT]; rw [List.length_tail]; omega
  have hpsT_elem : ∀ p ∈ psT, (natEnc p).length ≤ W := fun p hp =>
    hps_elem p (List.mem_of_mem_tail hp)
  have hpsT_enc : (listBitEnc natEnc psT).length ≤ 4 * ((n0 + 1) * W) := by
    cases h : ps with
    | nil => simp [psT, h, listBitEnc]
    | cons a as =>
      rw [h] at hps_enc; dsimp only [psT]; rw [h]
      simp only [List.tail_cons, listBitEnc_length, List.map_cons, List.sum_cons] at hps_enc ⊢; omega
  have hOut_enc : (pairBitEnc natEnc (listBitEnc natEnc) (thm2InitOddPrimesFn n0)).length ≤ 16 * ((n0 + 1) * W) := by
    dsimp only [thm2InitOddPrimesFn]
    rw [encodeLocalOffsets_eq]
    have hmap : psT.map (0 + ·) = psT := by simp
    rw [hmap]
    cases h : psT with
    | nil =>
      simp only [gapEncodeFromPrev, pairBitEnc_length, natEnc_length_zero, listBitEnc, List.length_nil]
      have : 1 ≤ (n0 + 1) * W := Nat.mul_pos (Nat.succ_pos _) hW; omega
    | cons r0 rs =>
      simp only [gapEncodeFromPrev, pairBitEnc_length]
      have hr0_mem : r0 ∈ psT := by rw [h]; exact List.mem_cons_self
      have hlast_mem : (r0 :: rs).getLastD r0 ∈ psT := by
        rw [h]
        have hgl : ∀ (a : ℕ) (ls : List ℕ), (a :: ls).getLastD a ∈ a :: ls := by
          intro a ls; induction ls generalizing a with
          | nil => simp
          | cons b bs ih =>
            have heq : (a :: b :: bs).getLastD a = (b :: bs).getLastD b := by cases bs <;> rfl
            rw [heq]; exact List.mem_cons_of_mem a (ih b)
        exact hgl r0 rs
      have hlastW : (natEnc ((r0 :: rs).getLastD r0)).length ≤ W := hpsT_elem _ hlast_mem
      have haux_elem : ∀ (pr : ℕ) (ys : List ℕ), (∀ y ∈ ys, (natEnc y).length ≤ W) →
          ∀ g ∈ gapEncodeAux pr ys, (natEnc g).length ≤ W := by
        intro pr ys; induction ys generalizing pr with
        | nil => intro _ _ hg; cases hg
        | cons y rest ih =>
          intro hall g hg
          simp only [gapEncodeAux, List.mem_cons] at hg
          rcases hg with rfl | hrest
          · exact le_trans (natEnc_length_sub_le y pr) (hall y List.mem_cons_self)
          · exact ih y (fun z hz => hall z (List.mem_cons_of_mem y hz)) g hrest
      have haux_len : ∀ (pr : ℕ) (ys : List ℕ), (gapEncodeAux pr ys).length = ys.length := by
        intro pr ys; induction ys generalizing pr with | nil => rfl | cons _ _ ih => simp [gapEncodeAux, ih]
      have hge_len : (listBitEnc natEnc (gapEncodeAux 0 (r0 :: rs))).length ≤ 4 * ((n0 + 1) * W) := by
        have h1 := listBitEnc_length_le_uniform natEnc W (gapEncodeAux 0 (r0 :: rs))
          (haux_elem 0 (r0 :: rs) (fun y hy => hpsT_elem y (by rw [h]; exact hy)))
        have hlen_eq : (gapEncodeAux 0 (r0 :: rs)).length = psT.length := by rw [haux_len, h]
        rw [hlen_eq] at h1
        have h2 : psT.length * (2 * W + 2) ≤ (n0 + 1) * (4 * W) := Nat.mul_le_mul hpsT_len (by omega)
        have hr : (n0 + 1) * (4 * W) = 4 * ((n0 + 1) * W) := by ring
        omega
      have hW_n0W : W ≤ (n0 + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
      have h1_n0W : 1 ≤ (n0 + 1) * W := le_trans hW hW_n0W
      have hgl_eq : rs.getLastD r0 = (r0 :: rs).getLastD r0 := by cases rs <;> rfl
      dsimp only [gapEncodeAux] at hge_len
      rw [hgl_eq]
      omega
  set NW := (n0 + 1) * W
  set BT := tmPrimesUpToSmall.timeOf n1 + NW
  set BS := tmPrimesUpToSmall.spaceOf n1 + NW
  have hW_NW : W ≤ NW := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have h1_NW : 1 ≤ NW := le_trans hW hW_NW
  have hNW_BT : NW ≤ BT := by dsimp only [BT]; omega
  have hNW_BS : NW ≤ BS := by dsimp only [BS]; omega
  have hSub1 : tmInitSub1.timeOf n0 ≤ 10 ^ 5 * W ∧ tmInitSub1.spaceOf n0 ≤ 10 ^ 5 * W := by
    have hId_t : (TM2Spec.id natEnc).timeOf n0 ≤ 4 * W + 10 := by rw [tm2Spec_id_timeOf]; omega
    have hId_s : (TM2Spec.id natEnc).spaceOf n0 ≤ 4 * W + 10 := by rw [tm2Spec_id_spaceOf]; omega
    have hC1 := th2_const_ts natEnc natEnc 1 n0 hn0W (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
    have hP := th2_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n0
      hId_t hId_s hC1.1 hC1.2 hn0W hn0W (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
    have hST : tmNatSub.timeOf (n0, 1) ≤ 10 ^ 4 * W := by
      have h0 := tmNatSub_timeOf_le (n0, 1); dsimp only at h0; rw [natEnc_length_one] at h0; omega
    have hSS : tmNatSub.spaceOf (n0, 1) ≤ 10 ^ 4 * W := by
      have h0 := tmNatSub_spaceOf_le (n0, 1); dsimp only at h0; rw [natEnc_length_one] at h0; omega
    have hComp := th2_comp_ts _ tmNatSub n0 hP.1 hP.2.1 hST hSS hn0W hP.2.2 hn1W
    dsimp only [tmInitSub1, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hPrT : tmInitPrimesTail.timeOf n0 ≤ 10 ^ 6 * (C0 * BT) ∧ tmInitPrimesTail.spaceOf n0 ≤ 10 ^ 6 * (C0 * BS) := by
    have hP1 := th2_comp_ts tmInitSub1 tmPrimesUpToSmall n0 hSub1.1 hSub1.2
      (le_refl (tmPrimesUpToSmall.timeOf n1)) (le_refl (tmPrimesUpToSmall.spaceOf n1)) hn0W hn1W hps_enc
    have hTlC := hCtl ps; dsimp only at hTlC
    have hCtl_le : Ctl ≤ C0 := by dsimp only [C0]; omega
    have hC0_5 : C0 * (5 * NW) = 5 * (C0 * NW) := by ring
    have hTlT : (tmListTail natEnc 0 rfl).timeOf ps ≤ 5 * (C0 * NW) :=
      le_trans hTlC.1 (hC0_5 ▸ Nat.mul_le_mul hCtl_le (by omega))
    have hTlS : (tmListTail natEnc 0 rfl).spaceOf ps ≤ 5 * (C0 * NW) :=
      le_trans hTlC.2.1 (hC0_5 ▸ Nat.mul_le_mul hCtl_le (by omega))
    have hP2 := th2_comp_ts _ (tmListTail natEnc 0 rfl) n0 hP1.1 hP1.2 hTlT hTlS hn0W hps_enc hpsT_enc
    have hC0_10 : 10 ≤ C0 := by dsimp only [C0]; omega
    have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
    have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
    have hC0NW_BT : C0 * NW ≤ C0 * BT := Nat.mul_le_mul_left C0 hNW_BT
    have hC0NW_BS : C0 * NW ≤ C0 * BS := Nat.mul_le_mul_left C0 hNW_BS
    have hPT_BT : tmPrimesUpToSmall.timeOf n1 ≤ BT := by dsimp only [BT]; omega
    have hPS_BS : tmPrimesUpToSmall.spaceOf n1 ≤ BS := by dsimp only [BS]; omega
    dsimp only [tmInitPrimesTail, tmSpecCongr]
    exact ⟨le_trans hP2.1 (by linarith only [hBT_C, hC0NW_BT, hW_NW, h1_NW, hNW_BT, hPT_BT]),
      le_trans hP2.2 (by linarith only [hBS_C, hC0NW_BS, hW_NW, h1_NW, hNW_BS, hPS_BS])⟩
  have hC00 := th2_const_ts natEnc nat2Enc (0, 0) n0 hn0W
    (show (nat2Enc (0, 0)).length ≤ 2 by rw [pairBitEnc_length]; simp [natEnc_length_zero])
  have hPair := th2_pair_ts (TM2Spec.const natEnc nat2Enc (0, 0)) tmInitPrimesTail n0
    hC00.1 hC00.2 hPrT.1 hPrT.2 hn0W
    (show (nat2Enc (0, 0)).length ≤ 2 by rw [pairBitEnc_length]; simp [natEnc_length_zero]) hpsT_enc
  have hEl := hCel 0 0 W W psT hW le_rfl (by simp [natEnc_length_zero]) (by simp [natEnc_length_zero])
    (fun r hr => ⟨hpsT_elem r hr, by simpa using hpsT_elem r hr⟩)
  have hCel_le : Cel ≤ C0 := by dsimp only [C0]; omega
  have hEl_len : W + (psT.length + 1) * W ≤ 3 * NW := by
    have h1 : (psT.length + 1) * W ≤ (n0 + 2) * W := Nat.mul_le_mul_right W (by omega)
    have h2 : (n0 + 2) * W = NW + W := by dsimp only [NW]; ring
    omega
  have hC0_3 : C0 * (3 * NW) = 3 * (C0 * NW) := by ring
  have hElT : tmEncodeLocalOffsets.timeOf ((0, 0), psT) ≤ 3 * (C0 * NW) :=
    le_trans hEl.1 (le_trans (Nat.mul_le_mul hCel_le hEl_len) (le_of_eq hC0_3))
  have hElS : tmEncodeLocalOffsets.spaceOf ((0, 0), psT) ≤ 3 * (C0 * NW) :=
    le_trans hEl.2 (le_trans (Nat.mul_le_mul hCel_le hEl_len) (le_of_eq hC0_3))
  have hAll := th2_comp_ts _ tmEncodeLocalOffsets n0 hPair.1 hPair.2.1 hElT hElS hn0W hPair.2.2 hOut_enc
  have hC0_10 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hNW_C : NW ≤ C0 * NW := Nat.le_mul_of_pos_left NW (by omega)
  have hC0NW_BT : C0 * NW ≤ C0 * BT := Nat.mul_le_mul_left C0 hNW_BT
  have hC0NW_BS : C0 * NW ≤ C0 * BS := Nat.mul_le_mul_left C0 hNW_BS
  have hAT : 10 ^ 8 * C0 * BT = 10 ^ 8 * (C0 * BT) := by ring
  have hAS : 10 ^ 8 * C0 * BS = 10 ^ 8 * (C0 * BS) := by ring
  have hAO : 10 ^ 8 * C0 * NW = 10 ^ 8 * (C0 * NW) := by ring
  dsimp only [tmThm2InitOddPrimes, tmSpecCongr]
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans hAll.1 (by linarith only [hW_NW, h1_NW, hNW_BT, hBT_C, hC0NW_BT, hAT])
  · exact le_trans hAll.2 (by linarith only [hW_NW, h1_NW, hNW_BS, hBS_C, hC0NW_BS, hAS])
  · exact le_trans hOut_enc (by linarith only [hNW_C, hAO])

attribute [irreducible] tmThm2InitOddPrimes

/-! ## Section 3: Interval Step Machine (`tmThm2StepInterval`) -/

/-- State carried across interval steps (both `S₀` geometric epochs and `s ≥ 1` segments):
`((p, (F, piBnd)), (prev, P_odd))`. -/
abbrev Thm2IvState := (SieveParams × (List ℕ × List ℕ)) × (ℕ × List ℕ)
abbrev thm2IvStateEnc : Thm2IvState → List Bool :=
  pairBitEnc (pairBitEnc paramsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
    (pairBitEnc natEnc (listBitEnc natEnc))

/-- Interval item `( (X, L), T_iv )` matching `tmSliceS0Tape`'s `PeelOutEnc`. -/
abbrev Thm2IvItem := (ℕ × ℕ) × FlatSyndromeTape
abbrev thm2IvItemEnc : Thm2IvItem → List Bool :=
  pairBitEnc nat2Enc flatSyndromeTapeEnc

abbrev Thm2IvIn := Thm2IvState × Thm2IvItem
abbrev thm2IvInEnc : Thm2IvIn → List Bool := pairBitEnc thm2IvStateEnc thm2IvItemEnc

/-- Pure interval update function: eliminates odd-square primes in `[X, X + L)`, XORs them into
`T_iv`, decodes & certifies all primes in `[X, X + L)` (clipped to `≤ p.n`), and appends the
certified gaps onto `P_odd`. -/
def thm2StepIntervalFn (q : Thm2IvIn) : Thm2IvState :=
  let p := q.1.1.1; let F := q.1.1.2.1; let piBnd := q.1.1.2.2
  let prev := q.1.2.1; let P_odd := q.1.2.2
  let X := q.2.1.1; let L := q.2.1.2; let T_iv := q.2.2
  let E := elimOddSquares X (X + L) P_odd
  let T' := xorGapStreamIntoTapeFn (T_iv, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))
  let dec := decodeCertifyInterval
    ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))), ((T', F), (piBnd, prev)))
  ((p, (F, piBnd)), (dec.1, P_odd ++ dec.2))

-- Explicit projections on `Thm2IvIn` (kept flat so `isDefEq` is instant!)
private noncomputable def ivSt : TM2Spec thm2IvInEnc thm2IvStateEnc (fun q => q.1) :=
  TM2Spec.fst thm2IvStateEnc thm2IvItemEnc
private noncomputable def ivIt : TM2Spec thm2IvInEnc thm2IvItemEnc (fun q => q.2) :=
  TM2Spec.snd thm2IvStateEnc thm2IvItemEnc
private noncomputable def ivCfg :
    TM2Spec thm2IvInEnc (pairBitEnc paramsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))) (fun q => q.1.1) :=
  tmSpecCongr (TM2Spec.comp ivSt (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def ivP : TM2Spec thm2IvInEnc paramsEnc (fun q => q.1.1.1) :=
  tmSpecCongr (TM2Spec.comp ivCfg (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def ivFPi :
    TM2Spec thm2IvInEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (fun q => q.1.1.2) :=
  tmSpecCongr (TM2Spec.comp ivCfg (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def ivF : TM2Spec thm2IvInEnc (listBitEnc natEnc) (fun q => q.1.1.2.1) :=
  tmSpecCongr (TM2Spec.comp ivFPi (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def ivPi : TM2Spec thm2IvInEnc (listBitEnc natEnc) (fun q => q.1.1.2.2) :=
  tmSpecCongr (TM2Spec.comp ivFPi (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def ivPrP : TM2Spec thm2IvInEnc (pairBitEnc natEnc (listBitEnc natEnc)) (fun q => q.1.2) :=
  tmSpecCongr (TM2Spec.comp ivSt (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def ivPrev : TM2Spec thm2IvInEnc natEnc (fun q => q.1.2.1) :=
  tmSpecCongr (TM2Spec.comp ivPrP (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def ivPodd : TM2Spec thm2IvInEnc (listBitEnc natEnc) (fun q => q.1.2.2) :=
  tmSpecCongr (TM2Spec.comp ivPrP (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def ivXL : TM2Spec thm2IvInEnc nat2Enc (fun q => q.2.1) :=
  tmSpecCongr (TM2Spec.comp ivIt (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def ivX : TM2Spec thm2IvInEnc natEnc (fun q => q.2.1.1) :=
  tmSpecCongr (TM2Spec.comp ivXL (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def ivL : TM2Spec thm2IvInEnc natEnc (fun q => q.2.1.2) :=
  tmSpecCongr (TM2Spec.comp ivXL (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def ivT : TM2Spec thm2IvInEnc flatSyndromeTapeEnc (fun q => q.2.2) :=
  tmSpecCongr (TM2Spec.comp ivIt (TM2Spec.snd _ _)) (fun _ => rfl)

private noncomputable def ivElim (M : MulSpec) :
    TM2Spec thm2IvInEnc (listBitEnc natEnc) (fun q => elimOddSquares q.2.1.1 (q.2.1.1 + q.2.1.2) q.1.2.2) :=
  let mXLsum := TM2Spec.comp ivXL tmNatAdd
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair ivX (TM2Spec.pair mXLsum ivPodd)) (tmEliminateOddSquares M)) (fun _ => rfl)

private noncomputable def ivXor (M : MulSpec) :
    TM2Spec thm2IvInEnc flatSyndromeTapeEnc
      (fun q => xorGapStreamIntoTapeFn (q.2.2, (((q.2.1.1, (q.2.1.2, q.1.1.1.W1)),
        (q.1.1.1.B1, (q.1.1.1.R2, q.1.1.1.irredF2))),
        elimOddSquares q.2.1.1 (q.2.1.1 + q.2.1.2) q.1.2.2))) :=
  let mW1 := TM2Spec.comp ivP tmSpW1
  let mB1 := TM2Spec.comp ivP tmSpB1
  let mR2 := TM2Spec.comp ivP tmSpR2
  let mIr := TM2Spec.comp ivP tmSpIrred
  let mPar := TM2Spec.pair (TM2Spec.pair ivX (TM2Spec.pair ivL mW1))
    (TM2Spec.pair mB1 (TM2Spec.pair mR2 mIr))
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair ivT (TM2Spec.pair mPar (ivElim M))) tmXorGapStreamIntoTape) (fun _ => rfl)

private noncomputable def ivDec (M : MulSpec) :
    TM2Spec thm2IvInEnc (pairBitEnc natEnc (listBitEnc natEnc))
      (fun q =>
        let p := q.1.1.1; let X := q.2.1.1; let L := q.2.1.2
        let E := elimOddSquares X (X + L) q.1.2.2
        let T' := xorGapStreamIntoTapeFn (q.2.2, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))
        decodeCertifyInterval ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
          ((T', q.1.1.2.1), (q.1.1.2.2, q.1.2.1)))) :=
  let mW12 := TM2Spec.pair (TM2Spec.comp ivP tmSpW1) (TM2Spec.comp ivP tmSpW2)
  let mR23 := TM2Spec.pair (TM2Spec.comp ivP tmSpR2) (TM2Spec.comp ivP tmSpR3)
  let mIrn := TM2Spec.pair (TM2Spec.comp ivP tmSpIrred) (TM2Spec.comp ivP tmSpn)
  let mCfg := TM2Spec.pair (TM2Spec.pair ivXL mW12) (TM2Spec.pair mR23 mIrn)
  let mDat := TM2Spec.pair (TM2Spec.pair (ivXor M) ivF) (TM2Spec.pair ivPi ivPrev)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mCfg mDat) (tmDecodeCertifyInterval M)) (fun _ => rfl)

/-- Deterministic `FinTM2` interval step machine (elim + XOR + block repair + append). -/
noncomputable def tmThm2StepInterval (M : MulSpec) :
    TM2Spec thm2IvInEnc thm2IvStateEnc thm2StepIntervalFn :=
  let mNewPrev := TM2Spec.comp (ivDec M) (TM2Spec.fst natEnc (listBitEnc natEnc))
  let mNewGaps := TM2Spec.comp (ivDec M) (TM2Spec.snd natEnc (listBitEnc natEnc))
  let mPodd' := TM2Spec.comp (TM2Spec.pair ivPodd mNewGaps) (tmListAppend natEnc)
  tmSpecCongr (TM2Spec.pair ivCfg (TM2Spec.pair mNewPrev mPodd')) (fun _ => rfl)

private lemma thm2_proj_lin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : TM2Spec ea eb f) (h : IsLinM M) :
    ∃ C : ℕ, ∀ x, M.timeOf x ≤ C * ((ea x).length + 1) ∧
      M.spaceOf x ≤ C * ((ea x).length + 1) ∧ (eb (f x)).length ≤ C * ((ea x).length + 1) := by
  rcases h with ⟨C, hC⟩; exact ⟨C, fun x => hC x trivial⟩

lemma pairBitEnc_fst_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (ea p.1).length ≤ (pairBitEnc ea eb p).length := by
  rw [pairBitEnc_length]; omega

lemma pairBitEnc_snd_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (eb p.2).length ≤ (pairBitEnc ea eb p).length := by
  rw [pairBitEnc_length]; omega

private lemma iv_proj_bounds (q : Thm2IvIn) :
    let L := (thm2IvInEnc q).length + 1
    ivCfg.timeOf q ≤ 200 * L ∧ ivCfg.spaceOf q ≤ 200 * L ∧
    ivP.timeOf q ≤ 1000 * L ∧ ivP.spaceOf q ≤ 1000 * L ∧
    ivF.timeOf q ≤ 2000 * L ∧ ivF.spaceOf q ≤ 2000 * L ∧
    ivPi.timeOf q ≤ 2000 * L ∧ ivPi.spaceOf q ≤ 2000 * L ∧
    ivPrev.timeOf q ≤ 1000 * L ∧ ivPrev.spaceOf q ≤ 1000 * L ∧
    ivPodd.timeOf q ≤ 1000 * L ∧ ivPodd.spaceOf q ≤ 1000 * L ∧
    ivXL.timeOf q ≤ 200 * L ∧ ivXL.spaceOf q ≤ 200 * L ∧
    ivX.timeOf q ≤ 1000 * L ∧ ivX.spaceOf q ≤ 1000 * L ∧
    ivL.timeOf q ≤ 1000 * L ∧ ivL.spaceOf q ≤ 1000 * L ∧
    ivT.timeOf q ≤ 200 * L ∧ ivT.spaceOf q ≤ 200 * L ∧
    (thm2IvStateEnc q.1).length ≤ L ∧ (thm2IvItemEnc q.2).length ≤ L ∧
    (paramsEnc q.1.1.1).length ≤ L ∧ (listBitEnc natEnc q.1.1.2.1).length ≤ L ∧
    (listBitEnc natEnc q.1.1.2.2).length ≤ L ∧ (natEnc q.1.2.1).length ≤ L ∧
    (listBitEnc natEnc q.1.2.2).length ≤ L ∧ (nat2Enc q.2.1).length ≤ L ∧
    (natEnc q.2.1.1).length ≤ L ∧ (natEnc q.2.1.2).length ≤ L ∧
    (flatSyndromeTapeEnc q.2.2).length ≤ L := by
  set L := (thm2IvInEnc q).length + 1
  have hIn : (thm2IvInEnc q).length ≤ L := Nat.le_succ _
  have h1L : 1 ≤ L := Nat.succ_pos _
  have hSt_l : (thm2IvStateEnc q.1).length ≤ L := le_trans (pairBitEnc_fst_le thm2IvStateEnc thm2IvItemEnc q) hIn
  have hIt_l : (thm2IvItemEnc q.2).length ≤ L := le_trans (pairBitEnc_snd_le thm2IvStateEnc thm2IvItemEnc q) hIn
  have hCfg_l : (pairBitEnc paramsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) q.1.1).length ≤ L :=
    le_trans (pairBitEnc_fst_le _ _ q.1) hSt_l
  have hPrP_l : (pairBitEnc natEnc (listBitEnc natEnc) q.1.2).length ≤ L :=
    le_trans (pairBitEnc_snd_le _ _ q.1) hSt_l
  have hP_l : (paramsEnc q.1.1.1).length ≤ L := le_trans (pairBitEnc_fst_le _ _ q.1.1) hCfg_l
  have hFPi_l : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) q.1.1.2).length ≤ L :=
    le_trans (pairBitEnc_snd_le _ _ q.1.1) hCfg_l
  have hF_l : (listBitEnc natEnc q.1.1.2.1).length ≤ L := le_trans (pairBitEnc_fst_le _ _ q.1.1.2) hFPi_l
  have hPi_l : (listBitEnc natEnc q.1.1.2.2).length ≤ L := le_trans (pairBitEnc_snd_le _ _ q.1.1.2) hFPi_l
  have hPrev_l : (natEnc q.1.2.1).length ≤ L := le_trans (pairBitEnc_fst_le _ _ q.1.2) hPrP_l
  have hPodd_l : (listBitEnc natEnc q.1.2.2).length ≤ L := le_trans (pairBitEnc_snd_le _ _ q.1.2) hPrP_l
  have hXL_l : (nat2Enc q.2.1).length ≤ L := le_trans (pairBitEnc_fst_le _ _ q.2) hIt_l
  have hT_l : (flatSyndromeTapeEnc q.2.2).length ≤ L := le_trans (pairBitEnc_snd_le _ _ q.2) hIt_l
  have hX_l : (natEnc q.2.1.1).length ≤ L := le_trans (pairBitEnc_fst_le natEnc natEnc q.2.1) hXL_l
  have hL_l : (natEnc q.2.1.2).length ≤ L := le_trans (pairBitEnc_snd_le natEnc natEnc q.2.1) hXL_l
  have hSt := th2_fst_ts thm2IvStateEnc thm2IvItemEnc q hIn
  have hIt := th2_snd_ts thm2IvStateEnc thm2IvItemEnc q hIn
  have hCfg : ivCfg.timeOf q ≤ 200 * L ∧ ivCfg.spaceOf q ≤ 200 * L := by
    have h := th2_comp_ts ivSt (TM2Spec.fst _ _) q hSt.1 hSt.2
      (th2_fst_ts _ _ q.1 hSt_l).1 (th2_fst_ts _ _ q.1 hSt_l).2 hIn hSt_l hCfg_l
    dsimp only [ivCfg, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hPrP : ivPrP.timeOf q ≤ 200 * L ∧ ivPrP.spaceOf q ≤ 200 * L := by
    have h := th2_comp_ts ivSt (TM2Spec.snd _ _) q hSt.1 hSt.2
      (th2_snd_ts _ _ q.1 hSt_l).1 (th2_snd_ts _ _ q.1 hSt_l).2 hIn hSt_l hPrP_l
    dsimp only [ivPrP, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hP : ivP.timeOf q ≤ 1000 * L ∧ ivP.spaceOf q ≤ 1000 * L := by
    have h := th2_comp_ts ivCfg (TM2Spec.fst _ _) q hCfg.1 hCfg.2
      (th2_fst_ts _ _ q.1.1 hCfg_l).1 (th2_fst_ts _ _ q.1.1 hCfg_l).2 hIn hCfg_l hP_l
    dsimp only [ivP, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hFPi : ivFPi.timeOf q ≤ 600 * L ∧ ivFPi.spaceOf q ≤ 600 * L := by
    have h := th2_comp_ts ivCfg (TM2Spec.snd _ _) q hCfg.1 hCfg.2
      (th2_snd_ts _ _ q.1.1 hCfg_l).1 (th2_snd_ts _ _ q.1.1 hCfg_l).2 hIn hCfg_l hFPi_l
    dsimp only [ivFPi, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hF : ivF.timeOf q ≤ 2000 * L ∧ ivF.spaceOf q ≤ 2000 * L := by
    have h := th2_comp_ts ivFPi (TM2Spec.fst _ _) q hFPi.1 hFPi.2
      (th2_fst_ts _ _ q.1.1.2 hFPi_l).1 (th2_fst_ts _ _ q.1.1.2 hFPi_l).2 hIn hFPi_l hF_l
    dsimp only [ivF, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hPi : ivPi.timeOf q ≤ 2000 * L ∧ ivPi.spaceOf q ≤ 2000 * L := by
    have h := th2_comp_ts ivFPi (TM2Spec.snd _ _) q hFPi.1 hFPi.2
      (th2_snd_ts _ _ q.1.1.2 hFPi_l).1 (th2_snd_ts _ _ q.1.1.2 hFPi_l).2 hIn hFPi_l hPi_l
    dsimp only [ivPi, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hPrev : ivPrev.timeOf q ≤ 1000 * L ∧ ivPrev.spaceOf q ≤ 1000 * L := by
    have h := th2_comp_ts ivPrP (TM2Spec.fst _ _) q hPrP.1 hPrP.2
      (th2_fst_ts _ _ q.1.2 hPrP_l).1 (th2_fst_ts _ _ q.1.2 hPrP_l).2 hIn hPrP_l hPrev_l
    dsimp only [ivPrev, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hPodd : ivPodd.timeOf q ≤ 1000 * L ∧ ivPodd.spaceOf q ≤ 1000 * L := by
    have h := th2_comp_ts ivPrP (TM2Spec.snd _ _) q hPrP.1 hPrP.2
      (th2_snd_ts _ _ q.1.2 hPrP_l).1 (th2_snd_ts _ _ q.1.2 hPrP_l).2 hIn hPrP_l hPodd_l
    dsimp only [ivPodd, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hXL : ivXL.timeOf q ≤ 200 * L ∧ ivXL.spaceOf q ≤ 200 * L := by
    have h := th2_comp_ts ivIt (TM2Spec.fst _ _) q hIt.1 hIt.2
      (th2_fst_ts _ _ q.2 hIt_l).1 (th2_fst_ts _ _ q.2 hIt_l).2 hIn hIt_l hXL_l
    dsimp only [ivXL, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hT : ivT.timeOf q ≤ 200 * L ∧ ivT.spaceOf q ≤ 200 * L := by
    have h := th2_comp_ts ivIt (TM2Spec.snd _ _) q hIt.1 hIt.2
      (th2_snd_ts _ _ q.2 hIt_l).1 (th2_snd_ts _ _ q.2 hIt_l).2 hIn hIt_l hT_l
    dsimp only [ivT, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hX : ivX.timeOf q ≤ 1000 * L ∧ ivX.spaceOf q ≤ 1000 * L := by
    have h := th2_comp_ts ivXL (TM2Spec.fst _ _) q hXL.1 hXL.2
      (th2_fst_ts _ _ q.2.1 hXL_l).1 (th2_fst_ts _ _ q.2.1 hXL_l).2 hIn hXL_l hX_l
    dsimp only [ivX, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hL : ivL.timeOf q ≤ 1000 * L ∧ ivL.spaceOf q ≤ 1000 * L := by
    have h := th2_comp_ts ivXL (TM2Spec.snd _ _) q hXL.1 hXL.2
      (th2_snd_ts _ _ q.2.1 hXL_l).1 (th2_snd_ts _ _ q.2.1 hXL_l).2 hIn hXL_l hL_l
    dsimp only [ivL, tmSpecCongr]; exact ⟨by omega, by omega⟩
  exact ⟨hCfg.1, hCfg.2, hP.1, hP.2, hF.1, hF.2, hPi.1, hPi.2, hPrev.1, hPrev.2,
    hPodd.1, hPodd.2, hXL.1, hXL.2, hX.1, hX.2, hL.1, hL.2, hT.1, hT.2,
    hSt_l, hIt_l, hP_l, hF_l, hPi_l, hPrev_l, hPodd_l, hXL_l, hX_l, hL_l, hT_l⟩

/-- Transparent flat bounds for `tmThm2StepInterval M` expressed directly in terms of the three
sub-oracle calls (`tmEliminateOddSquares`, `tmXorGapStreamIntoTape`, `tmDecodeCertifyInterval`)
plus linear input/output encoding lengths! -/
theorem tmThm2StepInterval_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (q : Thm2IvIn),
      let p := q.1.1.1; let F := q.1.1.2.1; let piBnd := q.1.1.2.2
      let prev := q.1.2.1; let P_odd := q.1.2.2
      let X := q.2.1.1; let L := q.2.1.2; let T_iv := q.2.2
      let E := elimOddSquares X (X + L) P_odd
      let xIn : PointXorIn := (T_iv, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))
      let T' := xorGapStreamIntoTapeFn xIn
      let dIn : DecodeIntervalInput :=
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))), ((T', F), (piBnd, prev)))
      let dec := decodeCertifyInterval dIn
      let Len := (thm2IvInEnc q).length + (listBitEnc natEnc E).length +
        (flatSyndromeTapeEnc T').length + (pairBitEnc natEnc (listBitEnc natEnc) dec).length + 1
      (tmThm2StepInterval M).timeOf q ≤
        C * ((tmEliminateOddSquares M).timeOf (X, (X + L, P_odd)) +
             tmXorGapStreamIntoTape.timeOf xIn +
             (tmDecodeCertifyInterval M).timeOf dIn + Len) ∧
      (tmThm2StepInterval M).spaceOf q ≤
        C * ((tmEliminateOddSquares M).spaceOf (X, (X + L, P_odd)) +
             tmXorGapStreamIntoTape.spaceOf xIn +
             (tmDecodeCertifyInterval M).spaceOf dIn + Len) := by
  obtain ⟨Cw1, hCw1⟩ := thm2_proj_lin tmSpW1 isLinM_tmSpW1
  obtain ⟨Cw2, hCw2⟩ := thm2_proj_lin tmSpW2 isLinM_tmSpW2
  obtain ⟨Cr2, hCr2⟩ := thm2_proj_lin tmSpR2 isLinM_tmSpR2
  obtain ⟨Cr3, hCr3⟩ := thm2_proj_lin tmSpR3 isLinM_tmSpR3
  obtain ⟨Cb1, hCb1⟩ := thm2_proj_lin tmSpB1 isLinM_tmSpB1
  obtain ⟨Cn, hCn⟩ := thm2_proj_lin tmSpn isLinM_tmSpn
  obtain ⟨Cir, hCir⟩ := thm2_proj_lin tmSpIrred isLinM_tmSpIrred
  set C0 := Cw1 + Cw2 + Cr2 + Cr3 + Cb1 + Cn + Cir + 10
  refine ⟨10 ^ 15 * C0, fun q => ?_⟩
  intro p F piBnd prev P_odd X L T_iv E xIn T' dIn dec Len
  set Lin := (thm2IvInEnc q).length + 1
  rcases iv_proj_bounds q with ⟨hCfg_t0, hCfg_s0, hP_t0, hP_s0, hF_t0, hF_s0, hPi_t0, hPi_s0,
    hPr_t0, hPr_s0, hPodd_t0, hPodd_s0, hXL_t0, hXL_s0, hX_t0, hX_s0, hL_t0, hL_s0, hT_t0, hT_s0,
    hSt_l0, _hIt_l0, hP_l0, hF_l0, hPi_l0, hPr_l0, hPodd_l0, hXL_l0, hX_l0, hL_l0, hT_l0⟩
  have hIn : (thm2IvInEnc q).length ≤ Lin := Nat.le_succ _
  have hLin_Len : Lin ≤ Len := by dsimp only [Lin, Len]; omega
  have h1_Len : 1 ≤ Len := by dsimp only [Len]; omega
  have hE_Len : (listBitEnc natEnc E).length ≤ Len := by dsimp only [Len]; omega
  have hT'_Len : (flatSyndromeTapeEnc T').length ≤ Len := by dsimp only [Len]; omega
  have hDec_Len : (pairBitEnc natEnc (listBitEnc natEnc) dec).length ≤ Len := by dsimp only [Len]; omega
  have hNewPrev_Len : (natEnc dec.1).length ≤ Len := by
    have h1 := hDec_Len; rw [pairBitEnc_length] at h1; omega
  have hNewGaps_Len : (listBitEnc natEnc dec.2).length ≤ Len := by
    have h1 := hDec_Len; rw [pairBitEnc_length] at h1; omega
  have hPodd_Len : (listBitEnc natEnc P_odd).length ≤ Len := le_trans hPodd_l0 hLin_Len
  have hP_Len : (paramsEnc p).length + 1 ≤ 2 * Len := by
    have h1 : (paramsEnc p).length ≤ Len := le_trans hP_l0 hLin_Len; omega
  have hX_Len : (natEnc X).length ≤ Len := le_trans hX_l0 hLin_Len
  have hL_Len : (natEnc L).length ≤ Len := le_trans hL_l0 hLin_Len
  have hXL_Len : (natEnc (X + L)).length ≤ 2 * Len := by
    have := natEnc_length_add_le X L; omega
  have hC0_10 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hLen_C0 : Len ≤ C0 * Len := Nat.le_mul_of_pos_left Len (by omega)
  -- Helper for extracting any `SieveParams` field from `ivP`
  have hSp : ∀ (f : SieveParams → ℕ)
      (Msp : TM2Spec paramsEnc natEnc f) (Cf : ℕ), Cf ≤ C0 →
      (Msp.timeOf p ≤ Cf * ((paramsEnc p).length + 1) ∧
       Msp.spaceOf p ≤ Cf * ((paramsEnc p).length + 1) ∧
       (natEnc (f p)).length ≤ Cf * ((paramsEnc p).length + 1)) →
      (TM2Spec.comp ivP Msp).timeOf q ≤ 10 ^ 4 * (C0 * Len) ∧
      (TM2Spec.comp ivP Msp).spaceOf q ≤ 10 ^ 4 * (C0 * Len) ∧
      (natEnc (f p)).length ≤ 2 * (C0 * Len) := by
    intro f Msp Cf hCf hM
    have hr : C0 * (2 * Len) = 2 * (C0 * Len) := by ring
    have h1 : Cf * ((paramsEnc p).length + 1) ≤ 2 * (C0 * Len) :=
      le_trans (Nat.mul_le_mul hCf hP_Len) (le_of_eq hr)
    have hP_t : ivP.timeOf q ≤ 1000 * Len := le_trans hP_t0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hP_s : ivP.spaceOf q ≤ 1000 * Len := le_trans hP_s0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hP_l : (paramsEnc p).length ≤ Len := le_trans hP_l0 hLin_Len
    have hc := th2_comp_ts ivP Msp q hP_t hP_s (le_trans hM.1 h1) (le_trans hM.2.1 h1)
      (le_trans hIn hLin_Len) hP_l (le_trans hM.2.2 h1)
    exact ⟨le_trans hc.1 (by linarith only [hLen_C0, h1_Len]),
      le_trans hc.2 (by linarith only [hLen_C0, h1_Len]), le_trans hM.2.2 h1⟩
  have hW1 := hSp _ tmSpW1 Cw1 (by dsimp only [C0]; omega) (hCw1 p)
  have hW2 := hSp _ tmSpW2 Cw2 (by dsimp only [C0]; omega) (hCw2 p)
  have hR2 := hSp _ tmSpR2 Cr2 (by dsimp only [C0]; omega) (hCr2 p)
  have hR3 := hSp _ tmSpR3 Cr3 (by dsimp only [C0]; omega) (hCr3 p)
  have hB1 := hSp _ tmSpB1 Cb1 (by dsimp only [C0]; omega) (hCb1 p)
  have hN := hSp _ tmSpn Cn (by dsimp only [C0]; omega) (hCn p)
  have hIr := hSp _ tmSpIrred Cir (by dsimp only [C0]; omega) (hCir p)
  -- Step budgets
  set TE := (tmEliminateOddSquares M).timeOf (X, (X + L, P_odd))
  set SE := (tmEliminateOddSquares M).spaceOf (X, (X + L, P_odd))
  set TX := tmXorGapStreamIntoTape.timeOf xIn
  set SX := tmXorGapStreamIntoTape.spaceOf xIn
  set TD := (tmDecodeCertifyInterval M).timeOf dIn
  set SD := (tmDecodeCertifyInterval M).spaceOf dIn
  set BT := TE + TX + TD + Len
  set BS := SE + SX + SD + Len
  have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hLen_BT : Len ≤ BT := by dsimp only [BT]; omega
  have hLen_BS : Len ≤ BS := by dsimp only [BS]; omega
  have hC0Len_BT : C0 * Len ≤ C0 * BT := Nat.mul_le_mul_left C0 hLen_BT
  have hC0Len_BS : C0 * Len ≤ C0 * BS := Nat.mul_le_mul_left C0 hLen_BS
  -- 1. `ivElim M`
  have hElim : (ivElim M).timeOf q ≤ 10 ^ 6 * BT ∧ (ivElim M).spaceOf q ≤ 10 ^ 6 * BS := by
    have hXL_t : ivXL.timeOf q ≤ 200 * Len := le_trans hXL_t0 (Nat.mul_le_mul_left 200 hLin_Len)
    have hXL_s : ivXL.spaceOf q ≤ 200 * Len := le_trans hXL_s0 (Nat.mul_le_mul_left 200 hLin_Len)
    have hAddT : tmNatAdd.timeOf (X, L) ≤ 10 ^ 4 * Len := by
      have h0 := tmNatAdd_timeOf_le (X, L); dsimp only at h0; omega
    have hAddS : tmNatAdd.spaceOf (X, L) ≤ 10 ^ 3 * Len := by
      have h0 := tmNatAdd_spaceOf_le (X, L); dsimp only at h0; omega
    have hSum := th2_comp_ts ivXL tmNatAdd q hXL_t hXL_s hAddT hAddS
      (le_trans hIn hLin_Len) (le_trans hXL_l0 hLin_Len) hXL_Len
    have hPodd_t : ivPodd.timeOf q ≤ 1000 * Len := le_trans hPodd_t0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hPodd_s : ivPodd.spaceOf q ≤ 1000 * Len := le_trans hPodd_s0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hX_t : ivX.timeOf q ≤ 1000 * Len := le_trans hX_t0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hX_s : ivX.spaceOf q ≤ 1000 * Len := le_trans hX_s0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hP1 := th2_pair_ts _ ivPodd q hSum.1 hSum.2 hPodd_t hPodd_s (le_trans hIn hLin_Len) hXL_Len hPodd_Len
    have hP2 := th2_pair_ts ivX _ q hX_t hX_s hP1.1 hP1.2.1 (le_trans hIn hLin_Len) hX_Len hP1.2.2
    have hEl := th2_comp_ts _ (tmEliminateOddSquares M) q hP2.1 hP2.2.1 (le_refl TE) (le_refl SE)
      (le_trans hIn hLin_Len) hP2.2.2 hE_Len
    dsimp only [ivElim, tmSpecCongr]
    exact ⟨le_trans hEl.1 (by dsimp only [BT] at hLen_BT ⊢; linarith only [hLen_BT, h1_Len]),
      le_trans hEl.2 (by dsimp only [BS] at hLen_BS ⊢; linarith only [hLen_BS, h1_Len])⟩
  -- 2. `ivXor M`
  have hXor : (ivXor M).timeOf q ≤ 10 ^ 9 * (C0 * BT) ∧ (ivXor M).spaceOf q ≤ 10 ^ 9 * (C0 * BS) := by
    have hX_t : ivX.timeOf q ≤ 1000 * Len := le_trans hX_t0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hX_s : ivX.spaceOf q ≤ 1000 * Len := le_trans hX_s0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hL_t : ivL.timeOf q ≤ 1000 * Len := le_trans hL_t0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hL_s : ivL.spaceOf q ≤ 1000 * Len := le_trans hL_s0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hT_t : ivT.timeOf q ≤ 200 * Len := le_trans hT_t0 (Nat.mul_le_mul_left 200 hLin_Len)
    have hT_s : ivT.spaceOf q ≤ 200 * Len := le_trans hT_s0 (Nat.mul_le_mul_left 200 hLin_Len)
    have hT_l : (flatSyndromeTapeEnc T_iv).length ≤ Len := le_trans hT_l0 hLin_Len
    have hLW1 := th2_pair_ts ivL _ q hL_t hL_s hW1.1 hW1.2.1 (le_trans hIn hLin_Len) hL_Len hW1.2.2
    have hXLW1 := th2_pair_ts ivX _ q hX_t hX_s hLW1.1 hLW1.2.1 (le_trans hIn hLin_Len) hX_Len hLW1.2.2
    have hR2Ir := th2_pair_ts _ _ q hR2.1 hR2.2.1 hIr.1 hIr.2.1 (le_trans hIn hLin_Len) hR2.2.2 hIr.2.2
    have hBR2Ir := th2_pair_ts _ _ q hB1.1 hB1.2.1 hR2Ir.1 hR2Ir.2.1 (le_trans hIn hLin_Len) hB1.2.2 hR2Ir.2.2
    have hPar_r := th2_pair_ts _ _ q hXLW1.1 hXLW1.2.1 hBR2Ir.1 hBR2Ir.2.1 (le_trans hIn hLin_Len) hXLW1.2.2 hBR2Ir.2.2
    have hPar_t : _ ≤ 10 ^ 7 * (C0 * Len) := le_trans hPar_r.1 (by linarith only [hLen_C0, h1_Len])
    have hPar_s : _ ≤ 10 ^ 7 * (C0 * Len) := le_trans hPar_r.2.1 (by linarith only [hLen_C0, h1_Len])
    have hPar_l : _ ≤ 100 * (C0 * Len) := le_trans hPar_r.2.2 (by linarith only [hLen_C0, h1_Len])
    have hPE_r := th2_pair_ts _ (ivElim M) q hPar_t hPar_s hElim.1 hElim.2 (le_trans hIn hLin_Len) hPar_l hE_Len
    have hPE_t : _ ≤ 5 * 10 ^ 7 * (C0 * BT) := le_trans hPE_r.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
    have hPE_s : _ ≤ 5 * 10 ^ 7 * (C0 * BS) := le_trans hPE_r.2.1 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
    have hPE_l : _ ≤ 300 * (C0 * Len) := le_trans hPE_r.2.2 (by linarith only [hLen_C0, h1_Len])
    have hTPE_r := th2_pair_ts ivT _ q hT_t hT_s hPE_t hPE_s (le_trans hIn hLin_Len) hT_l hPE_l
    have hTPE_t : _ ≤ 3 * 10 ^ 8 * (C0 * BT) := le_trans hTPE_r.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
    have hTPE_s : _ ≤ 2 * 10 ^ 8 * (C0 * BS) := le_trans hTPE_r.2.1 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
    have hTPE_l : _ ≤ 400 * (C0 * Len) := le_trans hTPE_r.2.2 (by linarith only [hLen_C0, h1_Len])
    have hX_r := th2_comp_ts _ tmXorGapStreamIntoTape q hTPE_t hTPE_s (le_refl TX) (le_refl SX)
      (le_trans hIn hLin_Len) hTPE_l hT'_Len
    dsimp only [ivXor, tmSpecCongr]
    have hTX_BT : TX ≤ BT := by dsimp only [BT]; omega
    have hSX_BS : SX ≤ BS := by dsimp only [BS]; omega
    exact ⟨le_trans hX_r.1 (by linarith only [hTX_BT, hLen_BT, h1_Len, hBT_C0, hC0Len_BT]),
      le_trans hX_r.2 (by linarith only [hSX_BS, hLen_BS, h1_Len, hBS_C0, hC0Len_BS])⟩
  -- 3. `ivDec M`
  have hDec : (ivDec M).timeOf q ≤ 10 ^ 12 * (C0 * BT) ∧ (ivDec M).spaceOf q ≤ 10 ^ 12 * (C0 * BS) := by
    have hXL_t : ivXL.timeOf q ≤ 200 * Len := le_trans hXL_t0 (Nat.mul_le_mul_left 200 hLin_Len)
    have hXL_s : ivXL.spaceOf q ≤ 200 * Len := le_trans hXL_s0 (Nat.mul_le_mul_left 200 hLin_Len)
    have hXL_l : (nat2Enc (X, L)).length ≤ Len := le_trans hXL_l0 hLin_Len
    have hF_t : ivF.timeOf q ≤ 2000 * Len := le_trans hF_t0 (Nat.mul_le_mul_left 2000 hLin_Len)
    have hF_s : ivF.spaceOf q ≤ 2000 * Len := le_trans hF_s0 (Nat.mul_le_mul_left 2000 hLin_Len)
    have hF_l : (listBitEnc natEnc F).length ≤ Len := le_trans hF_l0 hLin_Len
    have hPi_t : ivPi.timeOf q ≤ 2000 * Len := le_trans hPi_t0 (Nat.mul_le_mul_left 2000 hLin_Len)
    have hPi_s : ivPi.spaceOf q ≤ 2000 * Len := le_trans hPi_s0 (Nat.mul_le_mul_left 2000 hLin_Len)
    have hPi_l : (listBitEnc natEnc piBnd).length ≤ Len := le_trans hPi_l0 hLin_Len
    have hPr_t : ivPrev.timeOf q ≤ 1000 * Len := le_trans hPr_t0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hPr_s : ivPrev.spaceOf q ≤ 1000 * Len := le_trans hPr_s0 (Nat.mul_le_mul_left 1000 hLin_Len)
    have hPr_l : (natEnc prev).length ≤ Len := le_trans hPr_l0 hLin_Len
    have hW12 := th2_pair_ts _ _ q hW1.1 hW1.2.1 hW2.1 hW2.2.1 (le_trans hIn hLin_Len) hW1.2.2 hW2.2.2
    have hR23 := th2_pair_ts _ _ q hR2.1 hR2.2.1 hR3.1 hR3.2.1 (le_trans hIn hLin_Len) hR2.2.2 hR3.2.2
    have hIrn := th2_pair_ts _ _ q hIr.1 hIr.2.1 hN.1 hN.2.1 (le_trans hIn hLin_Len) hIr.2.2 hN.2.2
    have hC1 := th2_pair_ts ivXL _ q hXL_t hXL_s hW12.1 hW12.2.1 (le_trans hIn hLin_Len) hXL_l hW12.2.2
    have hC2 := th2_pair_ts _ _ q hR23.1 hR23.2.1 hIrn.1 hIrn.2.1 (le_trans hIn hLin_Len) hR23.2.2 hIrn.2.2
    have hCfg_r := th2_pair_ts _ _ q hC1.1 hC1.2.1 hC2.1 hC2.2.1 (le_trans hIn hLin_Len) hC1.2.2 hC2.2.2
    have hCfg_t : _ ≤ 10 ^ 7 * (C0 * Len) := le_trans hCfg_r.1 (by linarith only [hLen_C0, h1_Len])
    have hCfg_s : _ ≤ 10 ^ 7 * (C0 * Len) := le_trans hCfg_r.2.1 (by linarith only [hLen_C0, h1_Len])
    have hCfg_l : _ ≤ 200 * (C0 * Len) := le_trans hCfg_r.2.2 (by linarith only [hLen_C0, h1_Len])
    have hTF_r := th2_pair_ts (ivXor M) ivF q hXor.1 hXor.2 hF_t hF_s (le_trans hIn hLin_Len) hT'_Len hF_l
    have hTF_t : _ ≤ 5 * 10 ^ 9 * (C0 * BT) := le_trans hTF_r.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
    have hTF_s : _ ≤ 3 * 10 ^ 9 * (C0 * BS) := le_trans hTF_r.2.1 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
    have hPiPr_r := th2_pair_ts ivPi ivPrev q hPi_t hPi_s hPr_t hPr_s (le_trans hIn hLin_Len) hPi_l hPr_l
    have hDat_r := th2_pair_ts _ _ q hTF_t hTF_s hPiPr_r.1 hPiPr_r.2.1 (le_trans hIn hLin_Len) hTF_r.2.2 hPiPr_r.2.2
    have hDat_t : _ ≤ 3 * 10 ^ 10 * (C0 * BT) := le_trans hDat_r.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
    have hDat_s : _ ≤ 10 ^ 10 * (C0 * BS) := le_trans hDat_r.2.1 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
    have hDat_l : _ ≤ 20 * Len := le_trans hDat_r.2.2 (by omega)
    have hInD_r := th2_pair_ts _ _ q hCfg_t hCfg_s hDat_t hDat_s (le_trans hIn hLin_Len) hCfg_l hDat_l
    have hInD_t : _ ≤ 2 * 10 ^ 11 * (C0 * BT) := le_trans hInD_r.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
    have hInD_s : _ ≤ 3 * 10 ^ 10 * (C0 * BS) := le_trans hInD_r.2.1 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
    have hInD_l : _ ≤ 500 * (C0 * Len) := le_trans hInD_r.2.2 (by linarith only [hLen_C0, h1_Len])
    have hDec_r := th2_comp_ts _ (tmDecodeCertifyInterval M) q hInD_t hInD_s (le_refl TD) (le_refl SD)
      (le_trans hIn hLin_Len) hInD_l hDec_Len
    dsimp only [ivDec, tmSpecCongr]
    have hTD_BT : TD ≤ BT := by dsimp only [BT]; omega
    have hSD_BS : SD ≤ BS := by dsimp only [BS]; omega
    exact ⟨le_trans hDec_r.1 (by linarith only [hTD_BT, hLen_BT, h1_Len, hBT_C0, hC0Len_BT]),
      le_trans hDec_r.2 (by linarith only [hSD_BS, hLen_BS, h1_Len, hBS_C0, hC0Len_BS])⟩
  -- 4. Assemble `tmThm2StepInterval M`
  have hCfg_t : ivCfg.timeOf q ≤ 200 * Len := le_trans hCfg_t0 (Nat.mul_le_mul_left 200 hLin_Len)
  have hCfg_s : ivCfg.spaceOf q ≤ 200 * Len := le_trans hCfg_s0 (Nat.mul_le_mul_left 200 hLin_Len)
  have hCfg_l : (pairBitEnc paramsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (p, (F, piBnd))).length ≤ Len :=
    le_trans (pairBitEnc_fst_le _ _ q.1) (le_trans hSt_l0 hLin_Len)
  have hPodd_t : ivPodd.timeOf q ≤ 1000 * Len := le_trans hPodd_t0 (Nat.mul_le_mul_left 1000 hLin_Len)
  have hPodd_s : ivPodd.spaceOf q ≤ 1000 * Len := le_trans hPodd_s0 (Nat.mul_le_mul_left 1000 hLin_Len)
  have hNP_r := th2_comp_ts (ivDec M) (TM2Spec.fst natEnc (listBitEnc natEnc)) q hDec.1 hDec.2
    (th2_fst_ts natEnc (listBitEnc natEnc) dec hDec_Len).1
    (th2_fst_ts natEnc (listBitEnc natEnc) dec hDec_Len).2 (le_trans hIn hLin_Len) hDec_Len hNewPrev_Len
  have hNG_r := th2_comp_ts (ivDec M) (TM2Spec.snd natEnc (listBitEnc natEnc)) q hDec.1 hDec.2
    (th2_snd_ts natEnc (listBitEnc natEnc) dec hDec_Len).1
    (th2_snd_ts natEnc (listBitEnc natEnc) dec hDec_Len).2 (le_trans hIn hLin_Len) hDec_Len hNewGaps_Len
  have hApp_in := th2_pair_ts ivPodd _ q hPodd_t hPodd_s hNG_r.1 hNG_r.2 (le_trans hIn hLin_Len) hPodd_Len hNewGaps_Len
  have hApp_len : (listBitEnc natEnc (P_odd ++ dec.2)).length ≤ 2 * Len := by
    rw [listBitEnc_append_len]; omega
  have hApp_t : (tmListAppend natEnc).timeOf (P_odd, dec.2) ≤ 20 * Len := by
    have := tmListAppend_timeOf_le natEnc (P_odd, dec.2); dsimp only at this; omega
  have hApp_s : (tmListAppend natEnc).spaceOf (P_odd, dec.2) ≤ 20 * Len := by
    have := tmListAppend_spaceOf_le natEnc (P_odd, dec.2); dsimp only at this; omega
  have hPodd'_r := th2_comp_ts _ (tmListAppend natEnc) q hApp_in.1 hApp_in.2.1 hApp_t hApp_s
    (le_trans hIn hLin_Len) hApp_in.2.2 hApp_len
  have hPrP'_r := th2_pair_ts _ _ q hNP_r.1 hNP_r.2 hPodd'_r.1 hPodd'_r.2
    (le_trans hIn hLin_Len) hNewPrev_Len hApp_len
  have hAll := th2_pair_ts ivCfg _ q hCfg_t hCfg_s hPrP'_r.1 hPrP'_r.2.1
    (le_trans hIn hLin_Len) hCfg_l hPrP'_r.2.2
  have hAT : 10 ^ 15 * C0 * BT = 10 ^ 15 * (C0 * BT) := by ring
  have hAS : 10 ^ 15 * C0 * BS = 10 ^ 15 * (C0 * BS) := by ring
  dsimp only [tmThm2StepInterval, tmSpecCongr]
  refine ⟨?_, ?_⟩
  · exact le_trans hAll.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT, hAT])
  · exact le_trans hAll.2.1 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS, hAS])

attribute [irreducible] tmThm2StepInterval

/-! ## Section 4: Segment State, `tmThm2RunS0`, and `tmThm2StepSegment` -/

/-- State carried across segments `s = 0, 1, ..., R₁ - 1`:
`(((p, hp), (piBnd, derived)), (prev, P_odd))`. -/
abbrev Thm2SegState :=
  ((SieveParams × List ℕ) × (List ℕ × Thm2Derived)) × (ℕ × List ℕ)

abbrev thm2SegStateEnc : Thm2SegState → List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc paramsEnc (listBitEnc natEnc))
      (pairBitEnc (listBitEnc natEnc) thm2DerivedEnc))
    (pairBitEnc natEnc (listBitEnc natEnc))

/-- Pure `S₀` segment handler: evaluates `S₀`, slices `T₀` along `thm2S0EpochsRev n0 p.L1`,
folds `thm2StepIntervalFn` across all `S₀` epochs, and discards `(T₀, F₀, s0Slices)`. -/
def thm2RunS0Fn (st : Thm2SegState) : Thm2SegState :=
  let p := st.1.1.1; let hp := st.1.1.2; let piBnd := st.1.2.1; let der := st.1.2.2
  let n0 := der.1.2; let cp := der.2.1.1; let cpNear := der.2.1.2
  let e := der.2.2.1; let L2 := der.2.2.2
  let seg0 := evalCompressedSegmentFn (((cp, cpNear), ((0, p.L1), (e, L2))), hp)
  let esRev := thm2S0EpochsRev n0 p.L1
  let slices := sliceS0TapeFn (((p.W1, p.W2), p.B1), (seg0.1, esRev))
  let iv0 : Thm2IvState := ((p, (seg0.2, piBnd)), st.2)
  let ivEnd := slices.foldl (fun s it => thm2StepIntervalFn (s, it)) iv0
  (st.1, ivEnd.2)

-- Explicit flat projections on `Thm2SegState`
private noncomputable def sgCfg :
    TM2Spec thm2SegStateEnc
      (pairBitEnc (pairBitEnc paramsEnc (listBitEnc natEnc)) (pairBitEnc (listBitEnc natEnc) thm2DerivedEnc))
      (fun st => st.1) :=
  TM2Spec.fst _ _
private noncomputable def sgPrP :
    TM2Spec thm2SegStateEnc (pairBitEnc natEnc (listBitEnc natEnc)) (fun st => st.2) :=
  TM2Spec.snd _ _
private noncomputable def sgPHp :
    TM2Spec thm2SegStateEnc (pairBitEnc paramsEnc (listBitEnc natEnc)) (fun st => st.1.1) :=
  tmSpecCongr (TM2Spec.comp sgCfg (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def sgPiDer :
    TM2Spec thm2SegStateEnc (pairBitEnc (listBitEnc natEnc) thm2DerivedEnc) (fun st => st.1.2) :=
  tmSpecCongr (TM2Spec.comp sgCfg (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def sgP : TM2Spec thm2SegStateEnc paramsEnc (fun st => st.1.1.1) :=
  tmSpecCongr (TM2Spec.comp sgPHp (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def sgHp : TM2Spec thm2SegStateEnc (listBitEnc natEnc) (fun st => st.1.1.2) :=
  tmSpecCongr (TM2Spec.comp sgPHp (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def sgPi : TM2Spec thm2SegStateEnc (listBitEnc natEnc) (fun st => st.1.2.1) :=
  tmSpecCongr (TM2Spec.comp sgPiDer (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def sgDer : TM2Spec thm2SegStateEnc thm2DerivedEnc (fun st => st.1.2.2) :=
  tmSpecCongr (TM2Spec.comp sgPiDer (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def sgN0 : TM2Spec thm2SegStateEnc natEnc (fun st => st.1.2.2.1.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp sgDer (TM2Spec.fst _ _)) (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def sgConvP :
    TM2Spec thm2SegStateEnc (pairBitEnc convParamsEnc convParamsEnc) (fun st => st.1.2.2.2.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp sgDer (TM2Spec.snd _ _)) (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def sgEL2 : TM2Spec thm2SegStateEnc nat2Enc (fun st => st.1.2.2.2.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp sgDer (TM2Spec.snd _ _)) (TM2Spec.snd _ _)) (fun _ => rfl)

private noncomputable def s0EvalSeg (M : MulSpec) :
    TM2Spec thm2SegStateEnc evalIntervalOutEnc
      (fun st => evalCompressedSegmentFn
        (((st.1.2.2.2.1, ((0, st.1.1.1.L1), st.1.2.2.2.2)), st.1.1.2))) :=
  let m0L1 := TM2Spec.pair (TM2Spec.const thm2SegStateEnc natEnc 0) (TM2Spec.comp sgP tmSpL1)
  let mIn := TM2Spec.pair (TM2Spec.pair sgConvP (TM2Spec.pair m0L1 sgEL2)) sgHp
  tmSpecCongr (TM2Spec.comp mIn (tmEvalCompressedSegment M)) (fun _ => rfl)

private noncomputable def s0SlicesMach (M : MulSpec) :
    TM2Spec thm2SegStateEnc (listBitEnc thm2IvItemEnc)
      (fun st =>
        let p := st.1.1.1
        let seg0 := evalCompressedSegmentFn (((st.1.2.2.2.1, ((0, p.L1), st.1.2.2.2.2)), st.1.1.2))
        sliceS0TapeFn (((p.W1, p.W2), p.B1), (seg0.1, thm2S0EpochsRev st.1.2.2.1.2 p.L1))) :=
  let mW12 := TM2Spec.pair (TM2Spec.comp sgP tmSpW1) (TM2Spec.comp sgP tmSpW2)
  let mPar := TM2Spec.pair mW12 (TM2Spec.comp sgP tmSpB1)
  let mT0 := TM2Spec.comp (s0EvalSeg M) (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mEs := TM2Spec.comp (TM2Spec.pair sgN0 (TM2Spec.comp sgP tmSpL1)) tmThm2S0EpochsRev
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mPar (TM2Spec.pair mT0 mEs)) (tmSliceS0Tape M)) (fun _ => rfl)

private noncomputable def s0IvInit (M : MulSpec) :
    TM2Spec thm2SegStateEnc thm2IvStateEnc
      (fun st =>
        let seg0 := evalCompressedSegmentFn (((st.1.2.2.2.1, ((0, st.1.1.1.L1), st.1.2.2.2.2)), st.1.1.2))
        ((st.1.1.1, (seg0.2, st.1.2.1)), st.2)) :=
  let mF0 := TM2Spec.comp (s0EvalSeg M) (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  tmSpecCongr (TM2Spec.pair (TM2Spec.pair sgP (TM2Spec.pair mF0 sgPi)) sgPrP) (fun _ => rfl)

/-- Deterministic `FinTM2` machine executing all geometric epochs on segment `S₀` and discarding
`(T₀, F₀, s0Slices)` afterward. -/
noncomputable def tmThm2RunS0 (M : MulSpec) :
    TM2Spec thm2SegStateEnc thm2SegStateEnc thm2RunS0Fn :=
  let mFold := TM2Spec.comp (TM2Spec.pair (s0IvInit M) (s0SlicesMach M))
    (tmListFoldl thm2IvStateEnc thm2IvItemEnc thm2StepIntervalFn (tmThm2StepInterval M))
  let mPrP' := TM2Spec.comp mFold (TM2Spec.snd _ _)
  tmSpecCongr (TM2Spec.pair sgCfg mPrP') (fun _ => rfl)

/-- Flat deterministic time & working-space bounds for `tmThm2RunS0 M` (using per-step sum
`tmListFoldl_timeOf_le_sum` so geometric `S₀` epoch state sizes sum cleanly!). -/
theorem tmThm2RunS0_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (st : Thm2SegState) (T_k L_k : ℕ → ℕ) (S_max L_st_max L_it_max : ℕ),
      let p := st.1.1.1; let hp := st.1.1.2; let piBnd := st.1.2.1; let der := st.1.2.2
      let n0 := der.1.2; let cp := der.2.1.1; let cpNear := der.2.1.2
      let e := der.2.2.1; let L2 := der.2.2.2
      let segIn : EvalSegmentIn := (((cp, cpNear), ((0, p.L1), (e, L2))), hp)
      let seg0 := evalCompressedSegmentFn segIn
      let esRev := thm2S0EpochsRev n0 p.L1
      let slIn : SliceS0In := (((p.W1, p.W2), p.B1), (seg0.1, esRev))
      let slices := sliceS0TapeFn slIn
      let iv0 : Thm2IvState := ((p, (seg0.2, piBnd)), st.2)
      (thm2IvStateEnc iv0).length ≤ L_k 0 →
      (thm2IvStateEnc iv0).length ≤ L_st_max →
      (∀ (k : ℕ) (s : Thm2IvState) (it : Thm2IvItem) (hk : k < slices.length),
        s = (slices.take k).foldl (fun a b => thm2StepIntervalFn (a, b)) iv0 →
        it = slices[k] →
        (tmThm2StepInterval M).timeOf (s, it) ≤ T_k k ∧
        (tmThm2StepInterval M).spaceOf (s, it) ≤ S_max ∧
        (thm2IvStateEnc s).length ≤ L_k k ∧
        (thm2IvStateEnc (thm2StepIntervalFn (s, it))).length ≤ L_k (k + 1) ∧
        (thm2IvStateEnc s).length ≤ L_st_max ∧
        (thm2IvItemEnc it).length ≤ L_it_max ∧
        (thm2IvStateEnc (thm2StepIntervalFn (s, it))).length ≤ L_st_max) →
      let BaseLen := (thm2SegStateEnc st).length + (evalIntervalOutEnc seg0).length +
        (listBitEnc nat2Enc esRev).length + (listBitEnc thm2IvItemEnc slices).length + 1
      (tmThm2RunS0 M).timeOf st ≤
        C * ((tmEvalCompressedSegment M).timeOf segIn +
             tmThm2S0EpochsRev.timeOf (n0, p.L1) +
             (tmSliceS0Tape M).timeOf slIn +
             ((List.range slices.length).map fun k => T_k k + L_k k + L_k (k + 1) + 1).sum +
             L_k 0 + L_k slices.length + BaseLen) ∧
      (tmThm2RunS0 M).spaceOf st ≤
        C * ((tmEvalCompressedSegment M).spaceOf segIn +
             tmThm2S0EpochsRev.spaceOf (n0, p.L1) +
             (tmSliceS0Tape M).spaceOf slIn +
             S_max + L_st_max + L_it_max + BaseLen) := by
  obtain ⟨Cw1, hCw1⟩ := thm2_proj_lin tmSpW1 isLinM_tmSpW1
  obtain ⟨Cw2, hCw2⟩ := thm2_proj_lin tmSpW2 isLinM_tmSpW2
  obtain ⟨Cb1, hCb1⟩ := thm2_proj_lin tmSpB1 isLinM_tmSpB1
  obtain ⟨Cl1, hCl1⟩ := thm2_proj_lin tmSpL1 isLinM_tmSpL1
  set C0 := Cw1 + Cw2 + Cb1 + Cl1 + 10
  refine ⟨10 ^ 13 * C0, fun st T_k L_k S_max L_st_max L_it_max hLk0 hLstm0 hInv => ?_⟩
  intro BaseLen
  set p := st.1.1.1; set hp := st.1.1.2; set piBnd := st.1.2.1; set der := st.1.2.2
  set n0 := der.1.2; set cp := der.2.1.1; set cpNear := der.2.1.2
  set e := der.2.2.1; set L2 := der.2.2.2
  set segIn : EvalSegmentIn := (((cp, cpNear), ((0, p.L1), (e, L2))), hp)
  set seg0 := evalCompressedSegmentFn segIn
  set esRev := thm2S0EpochsRev n0 p.L1
  set slIn : SliceS0In := (((p.W1, p.W2), p.B1), (seg0.1, esRev))
  set slices := sliceS0TapeFn slIn
  set iv0 : Thm2IvState := ((p, (seg0.2, piBnd)), st.2)
  have hStL : (thm2SegStateEnc st).length ≤ BaseLen := by dsimp only [BaseLen]; omega
  have h1B : 1 ≤ BaseLen := by dsimp only [BaseLen]; omega
  have hSeg0L : (evalIntervalOutEnc seg0).length ≤ BaseLen := by
    change (evalIntervalOutEnc seg0).length ≤ _ + (evalIntervalOutEnc seg0).length + _ + _ + 1; omega
  have hEsL : (listBitEnc nat2Enc esRev).length ≤ BaseLen := by
    change (listBitEnc nat2Enc esRev).length ≤ _ + _ + (listBitEnc nat2Enc esRev).length + _ + 1; omega
  have hSlL : (listBitEnc thm2IvItemEnc slices).length ≤ BaseLen := by
    change (listBitEnc thm2IvItemEnc slices).length ≤ _ + _ + _ + (listBitEnc thm2IvItemEnc slices).length + 1; omega
  have hT0L : (flatSyndromeTapeEnc seg0.1).length ≤ BaseLen := le_trans (pairBitEnc_fst_le _ _ seg0) hSeg0L
  have hF0L : (listBitEnc natEnc seg0.2).length ≤ BaseLen := le_trans (pairBitEnc_snd_le _ _ seg0) hSeg0L
  have hCfgL : (pairBitEnc (pairBitEnc paramsEnc (listBitEnc natEnc))
      (pairBitEnc (listBitEnc natEnc) thm2DerivedEnc) st.1).length ≤ BaseLen :=
    le_trans (pairBitEnc_fst_le _ _ st) hStL
  have hPrPL : (pairBitEnc natEnc (listBitEnc natEnc) st.2).length ≤ BaseLen :=
    le_trans (pairBitEnc_snd_le _ _ st) hStL
  have hPHpL : (pairBitEnc paramsEnc (listBitEnc natEnc) st.1.1).length ≤ BaseLen :=
    le_trans (pairBitEnc_fst_le _ _ st.1) hCfgL
  have hPiDerL : (pairBitEnc (listBitEnc natEnc) thm2DerivedEnc st.1.2).length ≤ BaseLen :=
    le_trans (pairBitEnc_snd_le _ _ st.1) hCfgL
  have hPL : (paramsEnc p).length ≤ BaseLen := le_trans (pairBitEnc_fst_le _ _ st.1.1) hPHpL
  have hHpL : (listBitEnc natEnc hp).length ≤ BaseLen := le_trans (pairBitEnc_snd_le _ _ st.1.1) hPHpL
  have hPiL : (listBitEnc natEnc piBnd).length ≤ BaseLen := le_trans (pairBitEnc_fst_le _ _ st.1.2) hPiDerL
  have hDerL : (thm2DerivedEnc der).length ≤ BaseLen := le_trans (pairBitEnc_snd_le _ _ st.1.2) hPiDerL
  have hD1L : (nat2Enc der.1).length ≤ BaseLen := le_trans (pairBitEnc_fst_le _ _ der) hDerL
  have hD2L : (pairBitEnc (pairBitEnc convParamsEnc convParamsEnc) nat2Enc der.2).length ≤ BaseLen :=
    le_trans (pairBitEnc_snd_le _ _ der) hDerL
  have hN0L : (natEnc n0).length ≤ BaseLen := le_trans (pairBitEnc_snd_le natEnc natEnc der.1) hD1L
  have hConvPL : (pairBitEnc convParamsEnc convParamsEnc (cp, cpNear)).length ≤ BaseLen :=
    le_trans (pairBitEnc_fst_le _ _ der.2) hD2L
  have hEL2L : (nat2Enc (e, L2)).length ≤ BaseLen := le_trans (pairBitEnc_snd_le _ _ der.2) hD2L
  -- Projection bounds
  have hCfg_ts := th2_fst_ts _ _ st hStL
  have hPrP_ts := th2_snd_ts _ _ st hStL
  have hPHp_ts : sgPHp.timeOf st ≤ 200 * BaseLen ∧ sgPHp.spaceOf st ≤ 200 * BaseLen := by
    have h := th2_comp_ts sgCfg (TM2Spec.fst _ _) st hCfg_ts.1 hCfg_ts.2
      (th2_fst_ts _ _ st.1 hCfgL).1 (th2_fst_ts _ _ st.1 hCfgL).2 hStL hCfgL hPHpL
    dsimp only [sgPHp, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hPiDer_ts : sgPiDer.timeOf st ≤ 200 * BaseLen ∧ sgPiDer.spaceOf st ≤ 200 * BaseLen := by
    have h := th2_comp_ts sgCfg (TM2Spec.snd _ _) st hCfg_ts.1 hCfg_ts.2
      (th2_snd_ts _ _ st.1 hCfgL).1 (th2_snd_ts _ _ st.1 hCfgL).2 hStL hCfgL hPiDerL
    dsimp only [sgPiDer, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hP_ts : sgP.timeOf st ≤ 1000 * BaseLen ∧ sgP.spaceOf st ≤ 1000 * BaseLen := by
    have h := th2_comp_ts sgPHp (TM2Spec.fst _ _) st hPHp_ts.1 hPHp_ts.2
      (th2_fst_ts _ _ st.1.1 hPHpL).1 (th2_fst_ts _ _ st.1.1 hPHpL).2 hStL hPHpL hPL
    dsimp only [sgP, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hHp_ts : sgHp.timeOf st ≤ 1000 * BaseLen ∧ sgHp.spaceOf st ≤ 1000 * BaseLen := by
    have h := th2_comp_ts sgPHp (TM2Spec.snd _ _) st hPHp_ts.1 hPHp_ts.2
      (th2_snd_ts _ _ st.1.1 hPHpL).1 (th2_snd_ts _ _ st.1.1 hPHpL).2 hStL hPHpL hHpL
    dsimp only [sgHp, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hPi_ts : sgPi.timeOf st ≤ 1000 * BaseLen ∧ sgPi.spaceOf st ≤ 1000 * BaseLen := by
    have h := th2_comp_ts sgPiDer (TM2Spec.fst _ _) st hPiDer_ts.1 hPiDer_ts.2
      (th2_fst_ts _ _ st.1.2 hPiDerL).1 (th2_fst_ts _ _ st.1.2 hPiDerL).2 hStL hPiDerL hPiL
    dsimp only [sgPi, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hDer_ts : sgDer.timeOf st ≤ 1000 * BaseLen ∧ sgDer.spaceOf st ≤ 1000 * BaseLen := by
    have h := th2_comp_ts sgPiDer (TM2Spec.snd _ _) st hPiDer_ts.1 hPiDer_ts.2
      (th2_snd_ts _ _ st.1.2 hPiDerL).1 (th2_snd_ts _ _ st.1.2 hPiDerL).2 hStL hPiDerL hDerL
    dsimp only [sgDer, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hN0_ts : sgN0.timeOf st ≤ 10 ^ 4 * BaseLen ∧ sgN0.spaceOf st ≤ 10 ^ 4 * BaseLen := by
    have h1 := th2_comp_ts sgDer (TM2Spec.fst _ _) st hDer_ts.1 hDer_ts.2
      (th2_fst_ts _ _ der hDerL).1 (th2_fst_ts _ _ der hDerL).2 hStL hDerL hD1L
    have h2 := th2_comp_ts _ (TM2Spec.snd _ _) st h1.1 h1.2
      (th2_snd_ts _ _ der.1 hD1L).1 (th2_snd_ts _ _ der.1 hD1L).2 hStL hD1L hN0L
    dsimp only [sgN0, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hConvP_ts : sgConvP.timeOf st ≤ 10 ^ 4 * BaseLen ∧ sgConvP.spaceOf st ≤ 10 ^ 4 * BaseLen := by
    have h1 := th2_comp_ts sgDer (TM2Spec.snd _ _) st hDer_ts.1 hDer_ts.2
      (th2_snd_ts _ _ der hDerL).1 (th2_snd_ts _ _ der hDerL).2 hStL hDerL hD2L
    have h2 := th2_comp_ts _ (TM2Spec.fst _ _) st h1.1 h1.2
      (th2_fst_ts _ _ der.2 hD2L).1 (th2_fst_ts _ _ der.2 hD2L).2 hStL hD2L hConvPL
    dsimp only [sgConvP, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hEL2_ts : sgEL2.timeOf st ≤ 10 ^ 4 * BaseLen ∧ sgEL2.spaceOf st ≤ 10 ^ 4 * BaseLen := by
    have h1 := th2_comp_ts sgDer (TM2Spec.snd _ _) st hDer_ts.1 hDer_ts.2
      (th2_snd_ts _ _ der hDerL).1 (th2_snd_ts _ _ der hDerL).2 hStL hDerL hD2L
    have h2 := th2_comp_ts _ (TM2Spec.snd _ _) st h1.1 h1.2
      (th2_snd_ts _ _ der.2 hD2L).1 (th2_snd_ts _ _ der.2 hD2L).2 hStL hD2L hEL2L
    dsimp only [sgEL2, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hC0_10 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hB_C0 : BaseLen ≤ C0 * BaseLen := Nat.le_mul_of_pos_left BaseLen (by omega)
  have hSp : ∀ (f : SieveParams → ℕ) (Msp : TM2Spec paramsEnc natEnc f) (Cf : ℕ), Cf ≤ C0 →
      (Msp.timeOf p ≤ Cf * ((paramsEnc p).length + 1) ∧
       Msp.spaceOf p ≤ Cf * ((paramsEnc p).length + 1) ∧
       (natEnc (f p)).length ≤ Cf * ((paramsEnc p).length + 1)) →
      (TM2Spec.comp sgP Msp).timeOf st ≤ 10 ^ 4 * (C0 * BaseLen) ∧
      (TM2Spec.comp sgP Msp).spaceOf st ≤ 10 ^ 4 * (C0 * BaseLen) ∧
      (natEnc (f p)).length ≤ 2 * (C0 * BaseLen) := by
    intro f Msp Cf hCf hM
    have hr : C0 * (2 * BaseLen) = 2 * (C0 * BaseLen) := by ring
    have h1 : Cf * ((paramsEnc p).length + 1) ≤ 2 * (C0 * BaseLen) :=
      le_trans (Nat.mul_le_mul hCf (by omega)) (le_of_eq hr)
    have hc := th2_comp_ts sgP Msp st hP_ts.1 hP_ts.2 (le_trans hM.1 h1) (le_trans hM.2.1 h1) hStL hPL (le_trans hM.2.2 h1)
    exact ⟨le_trans hc.1 (by linarith only [hB_C0, h1B]),
      le_trans hc.2 (by linarith only [hB_C0, h1B]), le_trans hM.2.2 h1⟩
  have hW1 := hSp _ tmSpW1 Cw1 (by dsimp only [C0]; omega) (hCw1 p)
  have hW2 := hSp _ tmSpW2 Cw2 (by dsimp only [C0]; omega) (hCw2 p)
  have hB1 := hSp _ tmSpB1 Cb1 (by dsimp only [C0]; omega) (hCb1 p)
  have hL1 := hSp _ tmSpL1 Cl1 (by dsimp only [C0]; omega) (hCl1 p)
  -- Overall budgets
  set TSum := ((List.range slices.length).map fun k => T_k k + L_k k + L_k (k + 1) + 1).sum
  set BT := (tmEvalCompressedSegment M).timeOf segIn + tmThm2S0EpochsRev.timeOf (n0, p.L1) +
    (tmSliceS0Tape M).timeOf slIn + TSum + L_k 0 + L_k slices.length + BaseLen
  set BS := (tmEvalCompressedSegment M).spaceOf segIn + tmThm2S0EpochsRev.spaceOf (n0, p.L1) +
    (tmSliceS0Tape M).spaceOf slIn + S_max + L_st_max + L_it_max + BaseLen
  have hB_BT : BaseLen ≤ BT := by dsimp only [BT]; omega
  have hB_BS : BaseLen ≤ BS := by dsimp only [BS]; omega
  have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hC0B_BT : C0 * BaseLen ≤ C0 * BT := Nat.mul_le_mul_left C0 hB_BT
  have hC0B_BS : C0 * BaseLen ≤ C0 * BS := Nat.mul_le_mul_left C0 hB_BS
  -- 1. `s0EvalSeg M`
  have hSeg0 : (s0EvalSeg M).timeOf st ≤ 10 ^ 7 * (C0 * BT) ∧ (s0EvalSeg M).spaceOf st ≤ 10 ^ 7 * (C0 * BS) := by
    have hC0 := th2_const_ts thm2SegStateEnc natEnc 0 st hStL (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero])
    have h0L1 := th2_pair_ts _ _ st hC0.1 hC0.2 hL1.1 hL1.2.1 hStL (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero]) hL1.2.2
    have hP1 := th2_pair_ts _ sgEL2 st h0L1.1 h0L1.2.1 hEL2_ts.1 hEL2_ts.2 hStL h0L1.2.2 hEL2L
    have hP2 := th2_pair_ts sgConvP _ st hConvP_ts.1 hConvP_ts.2 hP1.1 hP1.2.1 hStL hConvPL hP1.2.2
    have hIn_r := th2_pair_ts _ sgHp st hP2.1 hP2.2.1 hHp_ts.1 hHp_ts.2 hStL hP2.2.2 hHpL
    have hIn_t : _ ≤ 4 * 10 ^ 6 * (C0 * BaseLen) := le_trans hIn_r.1 (by linarith only [hB_C0, h1B])
    have hIn_s : _ ≤ 2 * 10 ^ 6 * (C0 * BaseLen) := le_trans hIn_r.2.1 (by linarith only [hB_C0, h1B])
    have hIn_l : _ ≤ 100 * (C0 * BaseLen) := le_trans hIn_r.2.2 (by linarith only [hB_C0, h1B])
    have hE := th2_comp_ts _ (tmEvalCompressedSegment M) st hIn_t hIn_s
      (le_refl ((tmEvalCompressedSegment M).timeOf segIn)) (le_refl ((tmEvalCompressedSegment M).spaceOf segIn))
      hStL hIn_l hSeg0L
    dsimp only [s0EvalSeg, tmSpecCongr]
    have hET : (tmEvalCompressedSegment M).timeOf segIn ≤ BT := by dsimp only [BT]; omega
    have hES : (tmEvalCompressedSegment M).spaceOf segIn ≤ BS := by dsimp only [BS]; omega
    exact ⟨le_trans hE.1 (by linarith only [hET, hB_BT, h1B, hBT_C0, hC0B_BT]),
      le_trans hE.2 (by linarith only [hES, hB_BS, h1B, hBS_C0, hC0B_BS])⟩
  -- 2. `s0SlicesMach M`
  have hSl : (s0SlicesMach M).timeOf st ≤ 10 ^ 10 * (C0 * BT) ∧ (s0SlicesMach M).spaceOf st ≤ 10 ^ 10 * (C0 * BS) := by
    have hW12 := th2_pair_ts _ _ st hW1.1 hW1.2.1 hW2.1 hW2.2.1 hStL hW1.2.2 hW2.2.2
    have hPar_r := th2_pair_ts _ _ st hW12.1 hW12.2.1 hB1.1 hB1.2.1 hStL hW12.2.2 hB1.2.2
    have hPar_t : _ ≤ 10 ^ 6 * (C0 * BaseLen) := le_trans hPar_r.1 (by linarith only [hB_C0, h1B])
    have hPar_s : _ ≤ 10 ^ 6 * (C0 * BaseLen) := le_trans hPar_r.2.1 (by linarith only [hB_C0, h1B])
    have hPar_l : _ ≤ 20 * (C0 * BaseLen) := le_trans hPar_r.2.2 (by linarith only [hB_C0, h1B])
    have hT0_r := th2_comp_ts (s0EvalSeg M) (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc)) st hSeg0.1 hSeg0.2
      (th2_fst_ts _ _ seg0 hSeg0L).1 (th2_fst_ts _ _ seg0 hSeg0L).2 hStL hSeg0L hT0L
    have hT0_t : _ ≤ 3 * 10 ^ 7 * (C0 * BT) := le_trans hT0_r.1 (by linarith only [hB_BT, h1B, hBT_C0, hC0B_BT])
    have hT0_s : _ ≤ 2 * 10 ^ 7 * (C0 * BS) := le_trans hT0_r.2 (by linarith only [hB_BS, h1B, hBS_C0, hC0B_BS])
    have hNL1 := th2_pair_ts sgN0 _ st hN0_ts.1 hN0_ts.2 hL1.1 hL1.2.1 hStL hN0L hL1.2.2
    have hEs_r := th2_comp_ts _ tmThm2S0EpochsRev st hNL1.1 hNL1.2.1
      (le_refl (tmThm2S0EpochsRev.timeOf (n0, p.L1))) (le_refl (tmThm2S0EpochsRev.spaceOf (n0, p.L1)))
      hStL hNL1.2.2 hEsL
    have hEsT : tmThm2S0EpochsRev.timeOf (n0, p.L1) ≤ BT := by dsimp only [BT]; omega
    have hEsS : tmThm2S0EpochsRev.spaceOf (n0, p.L1) ≤ BS := by dsimp only [BS]; omega
    have hEs_t : _ ≤ 10 ^ 6 * (C0 * BT) := le_trans hEs_r.1 (by linarith only [hEsT, hB_BT, h1B, hBT_C0, hC0B_BT])
    have hEs_s : _ ≤ 10 ^ 6 * (C0 * BS) := le_trans hEs_r.2 (by linarith only [hEsS, hB_BS, h1B, hBS_C0, hC0B_BS])
    have hDat_r := th2_pair_ts _ _ st hT0_t hT0_s hEs_t hEs_s hStL hT0L hEsL
    have hDat_t : _ ≤ 2 * 10 ^ 8 * (C0 * BT) := le_trans hDat_r.1 (by linarith only [hB_BT, h1B, hBT_C0, hC0B_BT])
    have hDat_s : _ ≤ 10 ^ 8 * (C0 * BS) := le_trans hDat_r.2.1 (by linarith only [hB_BS, h1B, hBS_C0, hC0B_BS])
    have hIn_r := th2_pair_ts _ _ st hPar_t hPar_s hDat_t hDat_s hStL hPar_l hDat_r.2.2
    have hIn_t : _ ≤ 9 * 10 ^ 8 * (C0 * BT) := le_trans hIn_r.1 (by linarith only [hB_BT, h1B, hBT_C0, hC0B_BT])
    have hIn_s : _ ≤ 3 * 10 ^ 8 * (C0 * BS) := le_trans hIn_r.2.1 (by linarith only [hB_BS, h1B, hBS_C0, hC0B_BS])
    have hIn_l : _ ≤ 60 * (C0 * BaseLen) := le_trans hIn_r.2.2 (by linarith only [hB_C0, h1B])
    have hAll := th2_comp_ts _ (tmSliceS0Tape M) st hIn_t hIn_s
      (le_refl ((tmSliceS0Tape M).timeOf slIn)) (le_refl ((tmSliceS0Tape M).spaceOf slIn))
      hStL hIn_l hSlL
    dsimp only [s0SlicesMach, tmSpecCongr]
    have hSlT : (tmSliceS0Tape M).timeOf slIn ≤ BT := by dsimp only [BT]; omega
    have hSlS : (tmSliceS0Tape M).spaceOf slIn ≤ BS := by dsimp only [BS]; omega
    exact ⟨le_trans hAll.1 (by linarith only [hSlT, hB_BT, h1B, hBT_C0, hC0B_BT]),
      le_trans hAll.2 (by linarith only [hSlS, hB_BS, h1B, hBS_C0, hC0B_BS])⟩
  -- 3. `s0IvInit M`
  have hIv0L : (thm2IvStateEnc iv0).length ≤ 30 * BaseLen := by
    dsimp only [thm2IvStateEnc, iv0]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
    dsimp only; omega
  have hIv0 : (s0IvInit M).timeOf st ≤ 10 ^ 10 * (C0 * BT) ∧ (s0IvInit M).spaceOf st ≤ 10 ^ 10 * (C0 * BS) := by
    have hF0_r := th2_comp_ts (s0EvalSeg M) (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc)) st hSeg0.1 hSeg0.2
      (th2_snd_ts _ _ seg0 hSeg0L).1 (th2_snd_ts _ _ seg0 hSeg0L).2 hStL hSeg0L hF0L
    have hF0_t : _ ≤ 3 * 10 ^ 7 * (C0 * BT) := le_trans hF0_r.1 (by linarith only [hB_BT, h1B, hBT_C0, hC0B_BT])
    have hF0_s : _ ≤ 2 * 10 ^ 7 * (C0 * BS) := le_trans hF0_r.2 (by linarith only [hB_BS, h1B, hBS_C0, hC0B_BS])
    have hFPi := th2_pair_ts _ sgPi st hF0_t hF0_s hPi_ts.1 hPi_ts.2 hStL hF0L hPiL
    have hPFPi := th2_pair_ts sgP _ st hP_ts.1 hP_ts.2 hFPi.1 hFPi.2.1 hStL hPL hFPi.2.2
    have hAll := th2_pair_ts _ sgPrP st hPFPi.1 hPFPi.2.1 hPrP_ts.1 hPrP_ts.2 hStL hPFPi.2.2 hPrPL
    dsimp only [s0IvInit, tmSpecCongr]
    exact ⟨le_trans hAll.1 (by linarith only [hB_BT, h1B, hBT_C0, hC0B_BT]),
      le_trans hAll.2.1 (by linarith only [hB_BS, h1B, hBS_C0, hC0B_BS])⟩
  -- 4. Fold `tmThm2StepInterval M` over `slices`
  have hFoldT : (tmListFoldl thm2IvStateEnc thm2IvItemEnc thm2StepIntervalFn (tmThm2StepInterval M)).timeOf (iv0, slices) ≤
      10 ^ 4 * BT := by
    have h0 := tmListFoldl_timeOf_le_sum thm2IvStateEnc thm2IvItemEnc thm2StepIntervalFn (tmThm2StepInterval M)
      iv0 slices T_k L_k hLk0 (fun k s it hk hs hit =>
        let h := hInv k s it hk hs hit; ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
    have hsum_le : ((List.range slices.length).map fun k => 8 * T_k k + 240 * L_k k + 240 * L_k (k + 1) + 600).sum ≤
        600 * TSum := by
      have hmul : 600 * TSum = ((List.range slices.length).map fun k => 600 * (T_k k + L_k k + L_k (k + 1) + 1)).sum := by
        dsimp only [TSum]
        induction (List.range slices.length) with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
      rw [hmul]
      have hmono : ∀ (ls : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ ls, f x ≤ g x) → (ls.map f).sum ≤ (ls.map g).sum := by
        intro ls f g hfg; induction ls with
        | nil => exact le_rfl
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hfg x List.mem_cons_self) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
      exact hmono _ _ _ fun k _ => by omega
    dsimp only [BT] at hSlL ⊢; omega
  have hFoldS : (tmListFoldl thm2IvStateEnc thm2IvItemEnc thm2StepIntervalFn (tmThm2StepInterval M)).spaceOf (iv0, slices) ≤
      10 ^ 4 * BS := by
    have h0 := tmListFoldl_spaceOf_le thm2IvStateEnc thm2IvItemEnc thm2StepIntervalFn (tmThm2StepInterval M)
      iv0 slices S_max L_st_max L_it_max hLstm0 (fun k s it hk hs hit =>
        let h := hInv k s it hk hs hit; ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
    dsimp only [BS] at hSlL ⊢; omega
  set ivEnd := slices.foldl (fun s it => thm2StepIntervalFn (s, it)) iv0
  have hEndT : (thm2IvStateEnc ivEnd).length ≤ L_k slices.length := by
    cases hlen : slices.length with
    | zero => dsimp only [ivEnd]; rw [List.length_eq_zero_iff.mp hlen]; exact hLk0
    | succ m =>
      have hm_lt : m < slices.length := by omega
      have hlast := hInv m ((slices.take m).foldl (fun a b => thm2StepIntervalFn (a, b)) iv0) (slices[m]'hm_lt) hm_lt rfl rfl
      have htake : slices = slices.take m ++ [slices[m]'hm_lt] := by
        have h1 := List.take_append_drop m slices
        have h2 : slices.drop m = [slices[m]'hm_lt] := by
          rw [List.drop_eq_getElem_cons hm_lt, List.drop_eq_nil_of_le (by omega)]
        rw [h2] at h1; exact h1.symm
      dsimp only [ivEnd]; conv_lhs => rw [htake, List.foldl_append]
      exact hlast.2.2.2.1
  have hEndS : (thm2IvStateEnc ivEnd).length ≤ L_st_max := by
    cases hlen : slices.length with
    | zero => dsimp only [ivEnd]; rw [List.length_eq_zero_iff.mp hlen]; exact hLstm0
    | succ m =>
      have hm_lt : m < slices.length := by omega
      have hlast := hInv m ((slices.take m).foldl (fun a b => thm2StepIntervalFn (a, b)) iv0) (slices[m]'hm_lt) hm_lt rfl rfl
      have htake : slices = slices.take m ++ [slices[m]'hm_lt] := by
        have h1 := List.take_append_drop m slices
        have h2 : slices.drop m = [slices[m]'hm_lt] := by
          rw [List.drop_eq_getElem_cons hm_lt, List.drop_eq_nil_of_le (by omega)]
        rw [h2] at h1; exact h1.symm
      dsimp only [ivEnd]; conv_lhs => rw [htake, List.foldl_append]
      exact hlast.2.2.2.2.2.2
  have hEnd2T : (pairBitEnc natEnc (listBitEnc natEnc) ivEnd.2).length ≤ L_k slices.length :=
    le_trans (pairBitEnc_snd_le _ _ ivEnd) hEndT
  have hEnd2S : (pairBitEnc natEnc (listBitEnc natEnc) ivEnd.2).length ≤ L_st_max :=
    le_trans (pairBitEnc_snd_le _ _ ivEnd) hEndS
  have hFIn := th2_pair_ts (s0IvInit M) (s0SlicesMach M) st hIv0.1 hIv0.2 hSl.1 hSl.2 hStL hIv0L hSlL
  have hFIn_t : _ ≤ 9 * 10 ^ 10 * (C0 * BT) := le_trans hFIn.1 (by linarith only [hB_BT, h1B, hBT_C0, hC0B_BT])
  have hFIn_s : _ ≤ 5 * 10 ^ 10 * (C0 * BS) := le_trans hFIn.2.1 (by linarith only [hB_BS, h1B, hBS_C0, hC0B_BS])
  have hFIn_l : _ ≤ 100 * BaseLen := le_trans hFIn.2.2 (by omega)
  have hFold_t := (th2_comp_ts _ (tmListFoldl thm2IvStateEnc thm2IvItemEnc thm2StepIntervalFn (tmThm2StepInterval M)) st
    hFIn_t hFIn_s hFoldT hFoldS hStL hFIn_l hEndT).1
  have hFold_s := (th2_comp_ts _ (tmListFoldl thm2IvStateEnc thm2IvItemEnc thm2StepIntervalFn (tmThm2StepInterval M)) st
    hFIn_t hFIn_s hFoldT hFoldS hStL hFIn_l hEndS).2
  have hPrP'_t := (th2_comp_ts _ (TM2Spec.snd _ _) st hFold_t hFold_s
    (th2_snd_ts _ _ ivEnd hEndT).1 (th2_snd_ts _ _ ivEnd hEndS).2 hStL hEndT hEnd2T).1
  have hPrP'_s := (th2_comp_ts _ (TM2Spec.snd _ _) st hFold_t hFold_s
    (th2_snd_ts _ _ ivEnd hEndT).1 (th2_snd_ts _ _ ivEnd hEndS).2 hStL hEndS hEnd2S).2
  have hAll_t := (th2_pair_ts sgCfg _ st hCfg_ts.1 hCfg_ts.2 hPrP'_t hPrP'_s hStL hCfgL hEnd2T).1
  have hAll_s := (th2_pair_ts sgCfg _ st hCfg_ts.1 hCfg_ts.2 hPrP'_t hPrP'_s hStL hCfgL hEnd2S).2.1
  have hLkEnd_BT : L_k slices.length ≤ BT := by dsimp only [BT]; omega
  have hLstm_BS : L_st_max ≤ BS := by dsimp only [BS]; omega
  have hAT : 10 ^ 13 * C0 * BT = 10 ^ 13 * (C0 * BT) := by ring
  have hAS : 10 ^ 13 * C0 * BS = 10 ^ 13 * (C0 * BS) := by ring
  dsimp only [tmThm2RunS0, tmSpecCongr]
  refine ⟨?_, ?_⟩
  · exact le_trans hAll_t (by linarith only [hB_BT, hLkEnd_BT, h1B, hBT_C0, hC0B_BT, hAT])
  · exact le_trans hAll_s (by linarith only [hB_BS, hLstm_BS, h1B, hBS_C0, hC0B_BS, hAS])

attribute [irreducible] tmThm2RunS0

/-! ### Segment Step Machine (`tmThm2StepSegment`) for `s = i + 1` (`i < R₁ - 1`) -/

abbrev Thm2SegStepIn := Thm2SegState × ℕ
abbrev thm2SegStepInEnc : Thm2SegStepIn → List Bool := pairBitEnc thm2SegStateEnc natEnc

/-- Pure step function for segment `s = i + 1`: computes `(T_s, F_s)` via `evalCompressedSegmentFn`,
applies `thm2StepIntervalFn` to `((s * p.L1, p.L1), T_s)`, and discards `(T_s, F_s)`! -/
def thm2StepSegmentFn (q : Thm2SegStepIn) : Thm2SegState :=
  let st := q.1; let s := q.2 + 1
  let p := st.1.1.1; let hp := st.1.1.2; let piBnd := st.1.2.1; let der := st.1.2.2
  let cp := der.2.1.1; let cpNear := der.2.1.2; let e := der.2.2.1; let L2 := der.2.2.2
  let seg := evalCompressedSegmentFn (((cp, cpNear), ((s, p.L1), (e, L2))), hp)
  let ivOut := thm2StepIntervalFn (((p, (seg.2, piBnd)), st.2), ((s * p.L1, p.L1), seg.1))
  (st.1, ivOut.2)

private noncomputable def ssSt : TM2Spec thm2SegStepInEnc thm2SegStateEnc (fun q => q.1) :=
  TM2Spec.fst thm2SegStateEnc natEnc
private noncomputable def ssI : TM2Spec thm2SegStepInEnc natEnc (fun q => q.2) :=
  TM2Spec.snd thm2SegStateEnc natEnc
private noncomputable def ssS : TM2Spec thm2SegStepInEnc natEnc (fun q => q.2 + 1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair ssI (TM2Spec.const thm2SegStepInEnc natEnc 1)) tmNatAdd) (fun _ => rfl)
private noncomputable def ssL1 : TM2Spec thm2SegStepInEnc natEnc (fun q => q.1.1.1.1.L1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp ssSt sgP) tmSpL1) (fun _ => rfl)
private noncomputable def ssX (M : MulSpec) : TM2Spec thm2SegStepInEnc natEnc (fun q => (q.2 + 1) * q.1.1.1.1.L1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair ssS ssL1) (tmNatMul M)) (fun _ => rfl)
private noncomputable def ssEvalSeg (M : MulSpec) :
    TM2Spec thm2SegStepInEnc evalIntervalOutEnc
      (fun q => evalCompressedSegmentFn
        (((q.1.1.2.2.2.1, ((q.2 + 1, q.1.1.1.1.L1), q.1.1.2.2.2.2)), q.1.1.1.2))) :=
  let mConvP := TM2Spec.comp ssSt sgConvP
  let mEL2 := TM2Spec.comp ssSt sgEL2
  let mHp := TM2Spec.comp ssSt sgHp
  let mIn := TM2Spec.pair (TM2Spec.pair mConvP (TM2Spec.pair (TM2Spec.pair ssS ssL1) mEL2)) mHp
  tmSpecCongr (TM2Spec.comp mIn (tmEvalCompressedSegment M)) (fun _ => rfl)

/-- Deterministic `FinTM2` segment step machine for `s = i + 1`. -/
noncomputable def tmThm2StepSegment (M : MulSpec) :
    TM2Spec thm2SegStepInEnc thm2SegStateEnc thm2StepSegmentFn :=
  let mP := TM2Spec.comp ssSt sgP
  let mPi := TM2Spec.comp ssSt sgPi
  let mPrP := TM2Spec.comp ssSt sgPrP
  let mT := TM2Spec.comp (ssEvalSeg M) (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mF := TM2Spec.comp (ssEvalSeg M) (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  let mIvSt := TM2Spec.pair (TM2Spec.pair mP (TM2Spec.pair mF mPi)) mPrP
  let mIvIt := TM2Spec.pair (TM2Spec.pair (ssX M) ssL1) mT
  let mIvOut := TM2Spec.comp (TM2Spec.pair mIvSt mIvIt) (tmThm2StepInterval M)
  let mPrP' := TM2Spec.comp mIvOut (TM2Spec.snd _ _)
  tmSpecCongr (TM2Spec.pair (TM2Spec.comp ssSt sgCfg) mPrP') (fun _ => rfl)

/-- Flat deterministic time & working-space bounds for `tmThm2StepSegment M`. -/
theorem tmThm2StepSegment_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (st : Thm2SegState) (i W : ℕ),
      let s := i + 1
      let p := st.1.1.1; let hp := st.1.1.2; let piBnd := st.1.2.1; let der := st.1.2.2
      let cp := der.2.1.1; let cpNear := der.2.1.2; let e := der.2.2.1; let L2 := der.2.2.2
      1 ≤ W → (natEnc s).length ≤ W → (natEnc p.L1).length ≤ W → (natEnc (s * p.L1)).length ≤ W →
      let segIn : EvalSegmentIn := (((cp, cpNear), ((s, p.L1), (e, L2))), hp)
      let seg := evalCompressedSegmentFn segIn
      let ivIn : Thm2IvIn := (((p, (seg.2, piBnd)), st.2), ((s * p.L1, p.L1), seg.1))
      let ivOut := thm2StepIntervalFn ivIn
      let Len := (thm2SegStateEnc st).length + (evalIntervalOutEnc seg).length +
        (thm2IvStateEnc ivOut).length + W + 1
      (tmThm2StepSegment M).timeOf (st, i) ≤
        C * ((tmEvalCompressedSegment M).timeOf segIn +
             (tmThm2StepInterval M).timeOf ivIn +
             mulTimeBound M (2 * W) + Len) ∧
      (tmThm2StepSegment M).spaceOf (st, i) ≤
        C * ((tmEvalCompressedSegment M).spaceOf segIn +
             (tmThm2StepInterval M).spaceOf ivIn +
             mulTimeBound M (2 * W) * maxPushCount M.tm + Len) := by
  obtain ⟨Cl1, hCl1⟩ := thm2_proj_lin tmSpL1 isLinM_tmSpL1
  set C0 := Cl1 + 10
  refine ⟨10 ^ 13 * C0, fun st i W hW hsW hL1W hXW => ?_⟩
  intro segIn seg ivIn ivOut Len
  set s := i + 1
  set p := st.1.1.1; set hp := st.1.1.2; set piBnd := st.1.2.1; set der := st.1.2.2
  set cp := der.2.1.1; set cpNear := der.2.1.2; set e := der.2.2.1; set L2 := der.2.2.2
  set q : Thm2SegStepIn := (st, i)
  have hiW : (natEnc i).length ≤ W := le_trans (natEnc_length_mono (Nat.le_succ i)) hsW
  have hStL : (thm2SegStateEnc st).length ≤ Len := by dsimp only [Len]; omega
  have hW_Len : W ≤ Len := by dsimp only [Len]; omega
  have h1_Len : 1 ≤ Len := le_trans hW hW_Len
  have hInL : (thm2SegStepInEnc q).length ≤ 4 * Len := by
    have hp := pairBitEnc_length thm2SegStateEnc natEnc q; dsimp only [thm2SegStepInEnc, q] at hp ⊢; omega
  have hSegL : (evalIntervalOutEnc seg).length ≤ Len := by dsimp only [Len]; omega
  have hIvOutL : (thm2IvStateEnc ivOut).length ≤ Len := by dsimp only [Len]; omega
  have hTL : (flatSyndromeTapeEnc seg.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ seg) hSegL
  have hFL : (listBitEnc natEnc seg.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ seg) hSegL
  have hCfgL : (pairBitEnc (pairBitEnc paramsEnc (listBitEnc natEnc))
      (pairBitEnc (listBitEnc natEnc) thm2DerivedEnc) st.1).length ≤ Len :=
    le_trans (pairBitEnc_fst_le _ _ st) hStL
  have hPrPL : (pairBitEnc natEnc (listBitEnc natEnc) st.2).length ≤ Len :=
    le_trans (pairBitEnc_snd_le _ _ st) hStL
  have hPHpL : (pairBitEnc paramsEnc (listBitEnc natEnc) st.1.1).length ≤ Len :=
    le_trans (pairBitEnc_fst_le _ _ st.1) hCfgL
  have hPiDerL : (pairBitEnc (listBitEnc natEnc) thm2DerivedEnc st.1.2).length ≤ Len :=
    le_trans (pairBitEnc_snd_le _ _ st.1) hCfgL
  have hPL : (paramsEnc p).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ st.1.1) hPHpL
  have hHpL : (listBitEnc natEnc hp).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ st.1.1) hPHpL
  have hPiL : (listBitEnc natEnc piBnd).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ st.1.2) hPiDerL
  have hDerL : (thm2DerivedEnc der).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ st.1.2) hPiDerL
  have hD2L : (pairBitEnc (pairBitEnc convParamsEnc convParamsEnc) nat2Enc der.2).length ≤ Len :=
    le_trans (pairBitEnc_snd_le _ _ der) hDerL
  have hConvPL : (pairBitEnc convParamsEnc convParamsEnc (cp, cpNear)).length ≤ Len :=
    le_trans (pairBitEnc_fst_le _ _ der.2) hD2L
  have hEL2L : (nat2Enc (e, L2)).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ der.2) hD2L
  -- State projections on `st`
  have hSt_ts := th2_fst_ts thm2SegStateEnc natEnc q hInL
  have hI_ts := th2_snd_ts thm2SegStateEnc natEnc q hInL
  have hCfg_s0 := th2_fst_ts _ _ st hStL
  have hPrP_s0 := th2_snd_ts _ _ st hStL
  have hPHp_s0 := th2_comp_ts sgCfg (TM2Spec.fst _ _) st hCfg_s0.1 hCfg_s0.2
    (th2_fst_ts _ _ st.1 hCfgL).1 (th2_fst_ts _ _ st.1 hCfgL).2 hStL hCfgL hPHpL
  have hPiDer_s0 := th2_comp_ts sgCfg (TM2Spec.snd _ _) st hCfg_s0.1 hCfg_s0.2
    (th2_snd_ts _ _ st.1 hCfgL).1 (th2_snd_ts _ _ st.1 hCfgL).2 hStL hCfgL hPiDerL
  have hP_s0 : sgP.timeOf st ≤ 1000 * Len ∧ sgP.spaceOf st ≤ 1000 * Len := by
    have h := th2_comp_ts sgPHp (TM2Spec.fst _ _) st hPHp_s0.1 hPHp_s0.2
      (th2_fst_ts _ _ st.1.1 hPHpL).1 (th2_fst_ts _ _ st.1.1 hPHpL).2 hStL hPHpL hPL
    dsimp only [sgP, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hHp_s0 : sgHp.timeOf st ≤ 1000 * Len ∧ sgHp.spaceOf st ≤ 1000 * Len := by
    have h := th2_comp_ts sgPHp (TM2Spec.snd _ _) st hPHp_s0.1 hPHp_s0.2
      (th2_snd_ts _ _ st.1.1 hPHpL).1 (th2_snd_ts _ _ st.1.1 hPHpL).2 hStL hPHpL hHpL
    dsimp only [sgHp, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hPi_s0 : sgPi.timeOf st ≤ 1000 * Len ∧ sgPi.spaceOf st ≤ 1000 * Len := by
    have h := th2_comp_ts sgPiDer (TM2Spec.fst _ _) st hPiDer_s0.1 hPiDer_s0.2
      (th2_fst_ts _ _ st.1.2 hPiDerL).1 (th2_fst_ts _ _ st.1.2 hPiDerL).2 hStL hPiDerL hPiL
    dsimp only [sgPi, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hDer_s0 : sgDer.timeOf st ≤ 1000 * Len ∧ sgDer.spaceOf st ≤ 1000 * Len := by
    have h := th2_comp_ts sgPiDer (TM2Spec.snd _ _) st hPiDer_s0.1 hPiDer_s0.2
      (th2_snd_ts _ _ st.1.2 hPiDerL).1 (th2_snd_ts _ _ st.1.2 hPiDerL).2 hStL hPiDerL hDerL
    dsimp only [sgDer, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hConvP_s0 : sgConvP.timeOf st ≤ 10 ^ 4 * Len ∧ sgConvP.spaceOf st ≤ 10 ^ 4 * Len := by
    have h1 := th2_comp_ts sgDer (TM2Spec.snd _ _) st hDer_s0.1 hDer_s0.2
      (th2_snd_ts _ _ der hDerL).1 (th2_snd_ts _ _ der hDerL).2 hStL hDerL hD2L
    have h2 := th2_comp_ts _ (TM2Spec.fst _ _) st h1.1 h1.2
      (th2_fst_ts _ _ der.2 hD2L).1 (th2_fst_ts _ _ der.2 hD2L).2 hStL hD2L hConvPL
    dsimp only [sgConvP, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hEL2_s0 : sgEL2.timeOf st ≤ 10 ^ 4 * Len ∧ sgEL2.spaceOf st ≤ 10 ^ 4 * Len := by
    have h1 := th2_comp_ts sgDer (TM2Spec.snd _ _) st hDer_s0.1 hDer_s0.2
      (th2_snd_ts _ _ der hDerL).1 (th2_snd_ts _ _ der hDerL).2 hStL hDerL hD2L
    have h2 := th2_comp_ts _ (TM2Spec.snd _ _) st h1.1 h1.2
      (th2_snd_ts _ _ der.2 hD2L).1 (th2_snd_ts _ _ der.2 hD2L).2 hStL hD2L hEL2L
    dsimp only [sgEL2, tmSpecCongr]; exact ⟨by omega, by omega⟩
  -- Budgets
  set BT := (tmEvalCompressedSegment M).timeOf segIn + (tmThm2StepInterval M).timeOf ivIn +
    mulTimeBound M (2 * W) + Len
  set BS := (tmEvalCompressedSegment M).spaceOf segIn + (tmThm2StepInterval M).spaceOf ivIn +
    mulTimeBound M (2 * W) * maxPushCount M.tm + Len
  have hC0_10 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hLen_BT : Len ≤ BT := by dsimp only [BT]; omega
  have hLen_BS : Len ≤ BS := by dsimp only [BS]; omega
  have hLen_C0 : Len ≤ C0 * Len := Nat.le_mul_of_pos_left Len (by omega)
  have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hC0Len_BT : C0 * Len ≤ C0 * BT := Nat.mul_le_mul_left C0 hLen_BT
  have hC0Len_BS : C0 * Len ≤ C0 * BS := Nat.mul_le_mul_left C0 hLen_BS
  -- Lifted projections on `q = (st, i)`
  have hCfg_q := th2_comp_ts ssSt sgCfg q hSt_ts.1 hSt_ts.2 hCfg_s0.1 hCfg_s0.2 hInL hStL hCfgL
  have hP_q := th2_comp_ts ssSt sgP q hSt_ts.1 hSt_ts.2 hP_s0.1 hP_s0.2 hInL hStL hPL
  have hHp_q := th2_comp_ts ssSt sgHp q hSt_ts.1 hSt_ts.2 hHp_s0.1 hHp_s0.2 hInL hStL hHpL
  have hPi_q := th2_comp_ts ssSt sgPi q hSt_ts.1 hSt_ts.2 hPi_s0.1 hPi_s0.2 hInL hStL hPiL
  have hPrP_q := th2_comp_ts ssSt sgPrP q hSt_ts.1 hSt_ts.2 hPrP_s0.1 hPrP_s0.2 hInL hStL hPrPL
  have hConvP_q := th2_comp_ts ssSt sgConvP q hSt_ts.1 hSt_ts.2 hConvP_s0.1 hConvP_s0.2 hInL hStL hConvPL
  have hEL2_q := th2_comp_ts ssSt sgEL2 q hSt_ts.1 hSt_ts.2 hEL2_s0.1 hEL2_s0.2 hInL hStL hEL2L
  have hS_q : ssS.timeOf q ≤ 10 ^ 5 * Len ∧ ssS.spaceOf q ≤ 10 ^ 4 * Len := by
    have hC1 := th2_const_ts thm2SegStepInEnc natEnc 1 q hInL (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
    have hP1 := th2_pair_ts ssI _ q hI_ts.1 hI_ts.2 hC1.1 hC1.2 hInL (le_trans hiW hW_Len) (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
    have hAT : tmNatAdd.timeOf (i, 1) ≤ 10 ^ 4 * Len := by
      have h0 := tmNatAdd_timeOf_le (i, 1); dsimp only at h0; rw [natEnc_length_one] at h0; omega
    have hAS : tmNatAdd.spaceOf (i, 1) ≤ 10 ^ 3 * Len := by
      have h0 := tmNatAdd_spaceOf_le (i, 1); dsimp only at h0; rw [natEnc_length_one] at h0; omega
    have hAdd := th2_comp_ts _ tmNatAdd q hP1.1 hP1.2.1 hAT hAS hInL hP1.2.2 (le_trans hsW hW_Len)
    dsimp only [ssS, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hL1_q : ssL1.timeOf q ≤ 10 ^ 4 * (C0 * Len) ∧ ssL1.spaceOf q ≤ 10 ^ 4 * (C0 * Len) := by
    have h1 := hCl1 p
    have hr : C0 * (2 * Len) = 2 * (C0 * Len) := by ring
    have h2 : Cl1 * ((paramsEnc p).length + 1) ≤ 2 * (C0 * Len) :=
      le_trans (Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)) (le_of_eq hr)
    have hc := th2_comp_ts (TM2Spec.comp ssSt sgP) tmSpL1 q hP_q.1 hP_q.2
      (le_trans h1.1 h2) (le_trans h1.2.1 h2) hInL hPL (le_trans hL1W hW_Len)
    dsimp only [ssL1, tmSpecCongr]; exact ⟨le_trans hc.1 (by linarith only [hLen_C0, h1_Len]),
      le_trans hc.2 (by linarith only [hLen_C0, h1_Len])⟩
  have hX_q : (ssX M).timeOf q ≤ 10 ^ 6 * (C0 * BT) ∧ (ssX M).spaceOf q ≤ 10 ^ 6 * (C0 * BS) := by
    have hP1 := th2_pair_ts ssS ssL1 q hS_q.1 hS_q.2 hL1_q.1 hL1_q.2 hInL (le_trans hsW hW_Len) (le_trans hL1W hW_Len)
    have hMT : (tmNatMul M).timeOf (s, p.L1) ≤ 100 * mulTimeBound M (2 * W) + 200 * W := by
      have h0 := tmNatMul_timeOf_le M (s, p.L1); dsimp only at h0
      have hm := le_mulTimeBound M (show (natEnc s).length + (natEnc p.L1).length ≤ 2 * W by omega); omega
    have hMS : (tmNatMul M).spaceOf (s, p.L1) ≤ 100 * (mulTimeBound M (2 * W) * maxPushCount M.tm) + 200 * W := by
      have h0 := tmNatMul_spaceOf_le M (s, p.L1); dsimp only at h0
      have hm := le_mulTimeBound M (show (natEnc s).length + (natEnc p.L1).length ≤ 2 * W by omega)
      have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hm; omega
    have hc := th2_comp_ts _ (tmNatMul M) q hP1.1 hP1.2.1 hMT hMS hInL hP1.2.2 (le_trans hXW hW_Len)
    dsimp only [ssX, tmSpecCongr]
    have hMulT_BT : mulTimeBound M (2 * W) ≤ BT := by dsimp only [BT]; omega
    have hMulS_BS : mulTimeBound M (2 * W) * maxPushCount M.tm ≤ BS := by dsimp only [BS]; omega
    exact ⟨le_trans hc.1 (by linarith only [hMulT_BT, hW_Len, hLen_BT, h1_Len, hBT_C0, hC0Len_BT]),
      le_trans hc.2 (by linarith only [hMulS_BS, hW_Len, hLen_BS, h1_Len, hBS_C0, hC0Len_BS])⟩
  have hEval_q : (ssEvalSeg M).timeOf q ≤ 10 ^ 8 * (C0 * BT) ∧ (ssEvalSeg M).spaceOf q ≤ 10 ^ 8 * (C0 * BS) := by
    have hSL1 := th2_pair_ts ssS ssL1 q hS_q.1 hS_q.2 hL1_q.1 hL1_q.2 hInL (le_trans hsW hW_Len) (le_trans hL1W hW_Len)
    have hSL1E := th2_pair_ts _ _ q hSL1.1 hSL1.2.1 hEL2_q.1 hEL2_q.2 hInL hSL1.2.2 hEL2L
    have hP2 := th2_pair_ts _ _ q hConvP_q.1 hConvP_q.2 hSL1E.1 hSL1E.2.1 hInL hConvPL hSL1E.2.2
    have hInS := th2_pair_ts _ _ q hP2.1 hP2.2.1 hHp_q.1 hHp_q.2 hInL hP2.2.2 hHpL
    have hInS_t : _ ≤ 4 * 10 ^ 7 * (C0 * Len) := le_trans hInS.1 (by linarith only [hLen_C0, h1_Len])
    have hInS_s : _ ≤ 2 * 10 ^ 7 * (C0 * Len) := le_trans hInS.2.1 (by linarith only [hLen_C0, h1_Len])
    have hInS_l : _ ≤ 100 * Len := le_trans hInS.2.2 (by omega)
    have hE := th2_comp_ts _ (tmEvalCompressedSegment M) q hInS_t hInS_s
      (le_refl ((tmEvalCompressedSegment M).timeOf segIn)) (le_refl ((tmEvalCompressedSegment M).spaceOf segIn))
      hInL hInS_l hSegL
    dsimp only [ssEvalSeg, tmSpecCongr]
    have hET : (tmEvalCompressedSegment M).timeOf segIn ≤ BT := by dsimp only [BT]; omega
    have hES : (tmEvalCompressedSegment M).spaceOf segIn ≤ BS := by dsimp only [BS]; omega
    exact ⟨le_trans hE.1 (by linarith only [hET, hLen_BT, h1_Len, hBT_C0, hC0Len_BT]),
      le_trans hE.2 (by linarith only [hES, hLen_BS, h1_Len, hBS_C0, hC0Len_BS])⟩
  -- Assemble `tmThm2StepSegment M`
  have hT_r := th2_comp_ts (ssEvalSeg M) (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc)) q hEval_q.1 hEval_q.2
    (th2_fst_ts _ _ seg hSegL).1 (th2_fst_ts _ _ seg hSegL).2 hInL hSegL hTL
  have hT_t : _ ≤ 3 * 10 ^ 8 * (C0 * BT) := le_trans hT_r.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
  have hT_s : _ ≤ 2 * 10 ^ 8 * (C0 * BS) := le_trans hT_r.2 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
  have hF_r := th2_comp_ts (ssEvalSeg M) (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc)) q hEval_q.1 hEval_q.2
    (th2_snd_ts _ _ seg hSegL).1 (th2_snd_ts _ _ seg hSegL).2 hInL hSegL hFL
  have hF_t : _ ≤ 3 * 10 ^ 8 * (C0 * BT) := le_trans hF_r.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
  have hF_s : _ ≤ 2 * 10 ^ 8 * (C0 * BS) := le_trans hF_r.2 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
  have hFPi := th2_pair_ts _ _ q hF_t hF_s hPi_q.1 hPi_q.2 hInL hFL hPiL
  have hPFPi := th2_pair_ts _ _ q hP_q.1 hP_q.2 hFPi.1 hFPi.2.1 hInL hPL hFPi.2.2
  have hIvSt_r := th2_pair_ts _ _ q hPFPi.1 hPFPi.2.1 hPrP_q.1 hPrP_q.2 hInL hPFPi.2.2 hPrPL
  have hIvSt_t : _ ≤ 2 * 10 ^ 10 * (C0 * BT) := le_trans hIvSt_r.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
  have hIvSt_s : _ ≤ 2 * 10 ^ 9 * (C0 * BS) := le_trans hIvSt_r.2.1 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
  have hIvSt_l : _ ≤ 40 * Len := le_trans hIvSt_r.2.2 (by omega)
  have hXL := th2_pair_ts (ssX M) ssL1 q hX_q.1 hX_q.2 hL1_q.1 hL1_q.2 hInL (le_trans hXW hW_Len) (le_trans hL1W hW_Len)
  have hIvIt_r := th2_pair_ts _ _ q hXL.1 hXL.2.1 hT_t hT_s hInL hXL.2.2 hTL
  have hIvIt_t : _ ≤ 2 * 10 ^ 9 * (C0 * BT) := le_trans hIvIt_r.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
  have hIvIt_s : _ ≤ 5 * 10 ^ 8 * (C0 * BS) := le_trans hIvIt_r.2.1 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
  have hIvIt_l : _ ≤ 20 * Len := le_trans hIvIt_r.2.2 (by omega)
  have hIvIn_r := th2_pair_ts _ _ q hIvSt_t hIvSt_s hIvIt_t hIvIt_s hInL hIvSt_l hIvIt_l
  have hIvIn_t : _ ≤ 9 * 10 ^ 10 * (C0 * BT) := le_trans hIvIn_r.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
  have hIvIn_s : _ ≤ 6 * 10 ^ 9 * (C0 * BS) := le_trans hIvIn_r.2.1 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
  have hIvIn_l : _ ≤ 120 * Len := le_trans hIvIn_r.2.2 (by omega)
  have hIvOut_r := th2_comp_ts _ (tmThm2StepInterval M) q hIvIn_t hIvIn_s
    (le_refl ((tmThm2StepInterval M).timeOf ivIn)) (le_refl ((tmThm2StepInterval M).spaceOf ivIn))
    hInL hIvIn_l hIvOutL
  have hIvT_BT : (tmThm2StepInterval M).timeOf ivIn ≤ BT := by dsimp only [BT]; omega
  have hIvS_BS : (tmThm2StepInterval M).spaceOf ivIn ≤ BS := by dsimp only [BS]; omega
  have hIvOut_t : _ ≤ 2 * 10 ^ 11 * (C0 * BT) := le_trans hIvOut_r.1 (by linarith only [hIvT_BT, hLen_BT, h1_Len, hBT_C0, hC0Len_BT])
  have hIvOut_s : _ ≤ 10 ^ 10 * (C0 * BS) := le_trans hIvOut_r.2 (by linarith only [hIvS_BS, hLen_BS, h1_Len, hBS_C0, hC0Len_BS])
  have hOut2L : (pairBitEnc natEnc (listBitEnc natEnc) ivOut.2).length ≤ Len := by
    have h1 := hIvOutL; dsimp only [thm2IvStateEnc] at h1; rw [pairBitEnc_length] at h1; omega
  have hPrP'_r := th2_comp_ts _ (TM2Spec.snd _ _) q hIvOut_t hIvOut_s
    (th2_snd_ts _ _ ivOut hIvOutL).1 (th2_snd_ts _ _ ivOut hIvOutL).2 hInL hIvOutL hOut2L
  have hAll := th2_pair_ts _ _ q hCfg_q.1 hCfg_q.2 hPrP'_r.1 hPrP'_r.2 hInL hCfgL hOut2L
  have hAT : 10 ^ 13 * C0 * BT = 10 ^ 13 * (C0 * BT) := by ring
  have hAS : 10 ^ 13 * C0 * BS = 10 ^ 13 * (C0 * BS) := by ring
  dsimp only [tmThm2StepSegment, tmSpecCongr]
  refine ⟨?_, ?_⟩
  · exact le_trans hAll.1 (by linarith only [hLen_BT, h1_Len, hBT_C0, hC0Len_BT, hAT])
  · exact le_trans hAll.2.1 (by linarith only [hLen_BS, h1_Len, hBS_C0, hC0Len_BS, hAS])

attribute [irreducible] tmThm2StepSegment

/-! ## Section 5: Full Fast-Path Machine (`tmThm2FastPath`), Correctness, & `tmTheorem2Gaps` -/

/-- Pure fast-path state after setup (before `S₀` and segments `1..R₁-1`). -/
noncomputable def thm2InitSegStateFn (N : ℕ) : Thm2SegState :=
  let p := computeSieveParams N
  let der := thm2DerivedFn p
  let piBnd := batchPrimeCountsRun p.n p.W2 der.1.1
  let hp := genHigherPowerTriples p.n
  let prP0 := thm2InitOddPrimesFn der.1.2
  (((p, hp), (piBnd, der)), prP0)

/-- Pure fast-path function computing `primeGapsUpTo N` for all `N ≥ thm2ThresholdN0`. -/
noncomputable def thm2FastPathFn (N : ℕ) : List ℕ :=
  let st0 := thm2InitSegStateFn N
  let st1 := thm2RunS0Fn st0
  let stEnd := (List.range (st0.1.1.1.R1 - 1)).foldl (fun s i => thm2StepSegmentFn (s, i)) st1
  2 :: 1 :: (scanRangeGaps 0 (N + 1) stEnd.2.2).tail

private noncomputable def fpP (M : MulSpec) : TM2Spec natEnc paramsEnc computeSieveParams :=
  tmComputeSieveParams M
private noncomputable def fpDer (M : MulSpec) :
    TM2Spec natEnc thm2DerivedEnc (fun N => thm2DerivedFn (computeSieveParams N)) :=
  tmSpecCongr (TM2Spec.comp (fpP M) (tmThm2DerivedParams M)) (fun _ => rfl)
private noncomputable def fpPi (M : MulSpec) :
    TM2Spec natEnc (listBitEnc natEnc)
      (fun N => let p := computeSieveParams N; batchPrimeCountsRun p.n p.W2 (thm2BatchT p)) :=
  let mN := TM2Spec.comp (fpP M) tmSpn
  let mW2 := TM2Spec.comp (fpP M) tmSpW2
  let mT := TM2Spec.comp (TM2Spec.comp (fpDer M) (TM2Spec.fst _ _)) (TM2Spec.fst _ _)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mN (TM2Spec.pair mW2 mT)) (tmBatchPrimeCount M)) (fun _ => rfl)
private noncomputable def fpHp (M : MulSpec) :
    TM2Spec natEnc (listBitEnc natEnc) (fun N => genHigherPowerTriples (computeSieveParams N).n) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp (fpP M) tmSpn) (tmGenHigherPowerTriples M)) (fun _ => rfl)
private noncomputable def fpPrP0 (M : MulSpec) :
    TM2Spec natEnc (pairBitEnc natEnc (listBitEnc natEnc))
      (fun N => thm2InitOddPrimesFn (thm2SmallCutoffN0 (computeSieveParams N))) :=
  let mN0 := TM2Spec.comp (TM2Spec.comp (fpDer M) (TM2Spec.fst _ _)) (TM2Spec.snd _ _)
  tmSpecCongr (TM2Spec.comp mN0 tmThm2InitOddPrimes) (fun _ => rfl)

noncomputable def tmThm2InitSegState (M : MulSpec) :
    TM2Spec natEnc thm2SegStateEnc thm2InitSegStateFn :=
  tmSpecCongr (TM2Spec.pair
    (TM2Spec.pair (TM2Spec.pair (fpP M) (fpHp M)) (TM2Spec.pair (fpPi M) (fpDer M)))
    (fpPrP0 M)) (fun _ => rfl)

private noncomputable def tmThm2SegRange (M : MulSpec) :
    TM2Spec natEnc (listBitEnc natEnc) (fun N => List.range ((computeSieveParams N).R1 - 1)) :=
  let mR1 := TM2Spec.comp (fpP M) tmSpR1
  let mR1m := TM2Spec.comp (TM2Spec.pair mR1 (TM2Spec.const natEnc natEnc 1)) tmNatSub
  tmSpecCongr (TM2Spec.comp mR1m tmRange) (fun _ => rfl)

/-- Deterministic `FinTM2` fast-path machine for `N ≥ thm2ThresholdN0`. -/
noncomputable def tmThm2FastPath (M : MulSpec) :
    TM2Spec natEnc (listBitEnc natEnc) thm2FastPathFn :=
  let mSt1 := TM2Spec.comp (tmThm2InitSegState M) (tmThm2RunS0 M)
  let mEnd := TM2Spec.comp (TM2Spec.pair mSt1 (tmThm2SegRange M))
    (tmListFoldl thm2SegStateEnc natEnc thm2StepSegmentFn (tmThm2StepSegment M))
  let mPodd := TM2Spec.comp (TM2Spec.comp mEnd (TM2Spec.snd _ _)) (TM2Spec.snd _ _)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) mPodd) tmThm2FinishGaps)
    (fun N => by
      change 2 :: 1 :: (scanRangeGaps 0 (N + 1)
        (((List.range ((computeSieveParams N).R1 - 1)).foldl (fun s i => thm2StepSegmentFn (s, i))
          (thm2RunS0Fn (thm2InitSegStateFn N))).2.2)).tail = thm2FastPathFn N
      rfl)

/-! ### Exact Functional Correctness for ALL `N ≥ thm2ThresholdN0` -/

lemma thm2ThresholdN0_guard_facts {N : ℕ} (hN : thm2ThresholdN0 ≤ N) :
    1000 ≤ N ∧ N < (computeSieveParams N).n ∧
    1 ≤ (computeSieveParams N).W1 ∧ 2 ≤ (computeSieveParams N).W2 ∧ 1 ≤ (computeSieveParams N).W3 ∧
    1 ≤ (computeSieveParams N).R1 ∧ 2 ≤ (computeSieveParams N).R2 ∧ 1 ≤ (computeSieveParams N).R3 ∧
    1 ≤ (computeSieveParams N).B1 ∧ 2 ≤ (computeSieveParams N).L1 ∧
    (computeSieveParams N).B1 = 2 * (computeSieveParams N).R2 * (computeSieveParams N).R3 ∧
    (computeSieveParams N).n = (computeSieveParams N).R1 * (computeSieveParams N).L1 ∧
    3 ≤ thm2SmallCutoffN0 (computeSieveParams N) ∧
    thm2SmallCutoffN0 (computeSieveParams N) < (computeSieveParams N).L1 ∧
    2 * (computeSieveParams N).B2 * (computeSieveParams N).W3 ∣ (computeSieveParams N).L1 := by
  have hB := thm2ThresholdN0_spec hN
  rcases (thm2FastGuard_eq_true_iff N (computeSieveParams N)).mp hB.2.2.2.2.1 with
    ⟨_, hNn, _, hW1, hW2, hW3, _, hR1, hR2, hR3, _, hB1, _, hL1, _, hB1eq, hneq, _, _, _, _,
      hn0_3, _, hn0_L1, hdvd, _⟩
  exact ⟨hB.1, hNn, hW1, hW2, hW3, hR1, hR2, hR3, hB1, hL1, hB1eq, hneq, hn0_3, hn0_L1, hdvd⟩

/-- Single-interval induction invariant for `thm2StepIntervalFn`. -/
lemma thm2StepIntervalFn_preserves_state
    {N X L : ℕ} (hN : thm2ThresholdN0 ≤ N)
    {F : List ℕ} {T_iv : FlatSyndromeTape}
    (hX3 : 3 ≤ X) (hXL9 : X + L ≤ 9 * X) (hXLn : X + L ≤ (computeSieveParams N).n)
    (hW2X : (computeSieveParams N).W2 ∣ X) (hW2L : (computeSieveParams N).W2 ∣ L)
    (hF_pw : F.Pairwise (· < ·))
    (hT_len : T_iv.length = (L / (computeSieveParams N).W1) * (computeSieveParams N).B1)
    (hT_cor : ∀ i < L / (computeSieveParams N).W1, (X + i * (computeSieveParams N).W1) / (computeSieveParams N).W2 ∉ F →
      ∀ t < (computeSieveParams N).B1,
        T_iv.getD (i * (computeSieveParams N).B1 + t) false =
          syndromeBit (computeSieveParams N).W1 (computeSieveParams N).R2 (computeSieveParams N).irredF2 t
            (fun u => oddSquarePrimeIndicator (X + i * (computeSieveParams N).W1 + u))) :
    let p := computeSieveParams N
    let piBnd := batchPrimeCountsRun p.n p.W2 (thm2BatchT p)
    let st := ((p, (F, piBnd)), thm2OddPrimeState X)
    thm2StepIntervalFn (st, ((X, L), T_iv)) = ((p, (F, piBnd)), thm2OddPrimeState (X + L)) := by
  intro p piBnd st
  have hB := thm2ThresholdN0_spec hN
  rcases thm2ThresholdN0_guard_facts hN with
    ⟨_, _, hW1_pos, hW2_2, _, _, hR2_2, hR3, _, _, hB1_eq, _, _, _, _⟩
  change 1 ≤ p.W1 at hW1_pos; change 2 ≤ p.W2 at hW2_2; change 2 ≤ p.R2 at hR2_2
  change 1 ≤ p.R3 at hR3; change p.B1 = 2 * p.R2 * p.R3 at hB1_eq
  have hBpre := thm2FastGuard_implies_batch_preconds N p hB.2.2.2.2.1
  have hPiEq : piBnd = (List.range (p.n / p.W2)).map (fun i => PrimeMTM.primePi ((i + 1) * p.W2 - 1)) :=
    batchPrimeCountsRun_eq hBpre.1 hBpre.2.1 hBpre.2.2.2.1 hBpre.2.2.2.2.1 hBpre.2.2.2.2.2
  have hW1_dvd_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
  have hW1_le : p.W1 ≤ 2 ^ p.R2 - 1 := computeSieveParams_W1_le_two_pow_R2_sub_one N
  have hIrr := computeSieveParams_irredF2_spec N
  have hW2_pos : 1 ≤ p.W2 := by omega
  have hR2 : 1 ≤ p.R2 := by omega
  have hW1L : p.W1 ∣ L := dvd_trans hW1_dvd_W2 hW2L
  set P_odd := (thm2OddPrimeState X).2
  set prev := (thm2OddPrimeState X).1
  set E := elimOddSquares X (X + L) P_odd
  set T' := xorGapStreamIntoTapeFn (T_iv, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))
  have hP_dec : gapDecode P_odd = (List.range' 3 (X - 3)).filter Nat.Prime := gapDecode_thm2OddPrimeState X
  have hE_range : ∀ x ∈ gapDecode E, X ≤ x ∧ x < X + L := by
    intro x hx
    rw [tmEliminateOddSquares_output_spec] at hx
    rcases mem_oddSquarePrimesIn.mp hx with ⟨_, _, _, _, _, _, hlo, hhi, _⟩
    exact ⟨hlo, hhi⟩
  have hXor := tmXorGapStreamIntoTape_correct X L p.W1 p.B1 p.R2 p.irredF2 hW1_pos hW1L T_iv hT_len E hE_range
  have hT'_len : T'.length = (L / p.W1) * (2 * p.R2 * p.R3) := by rw [← hB1_eq]; exact hXor.1
  have hqW1 : (p.W2 / p.W1) * p.W1 = p.W2 := Nat.div_mul_cancel hW1_dvd_W2
  have hT'_sound : ∀ k < L / p.W2, X / p.W2 + k ∉ F →
      ∀ i < p.W2 / p.W1, ∀ t < 2 * p.R2 * p.R3,
        T'.getD ((k * (p.W2 / p.W1) + i) * (2 * p.R2 * p.R3) + t) false =
          syndromeBit p.W1 p.R2 p.irredF2 t (fun u => decide (X + (k * (p.W2 / p.W1) + i) * p.W1 + u).Prime) := by
    intro k hk hnotF i hi t ht
    set idx := k * (p.W2 / p.W1) + i
    have hLdiv : L / p.W1 = (L / p.W2) * (p.W2 / p.W1) := by
      have h1 : L = (L / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L]
      conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
    have hidx_lt : idx < L / p.W1 := by
      rw [hLdiv]
      have h1 : k * (p.W2 / p.W1) + i < (k + 1) * (p.W2 / p.W1) := by
        have : (k + 1) * (p.W2 / p.W1) = k * (p.W2 / p.W1) + p.W2 / p.W1 := by ring
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hk)
    have hblk_eq : (X + idx * p.W1) / p.W2 = X / p.W2 + k := by
      have hXeq : X = (X / p.W2) * p.W2 := (Nat.div_mul_cancel hW2X).symm
      have hidxW1 : idx * p.W1 = k * p.W2 + i * p.W1 := by
        dsimp only [idx]; rw [Nat.add_mul, mul_assoc, hqW1]
      have hsum : X + idx * p.W1 = (X / p.W2 + k) * p.W2 + i * p.W1 := by
        rw [hidxW1]; conv_lhs => rw [hXeq]
        ring
      have hiW1_lt : i * p.W1 < p.W2 := by
        have h1 : i + 1 ≤ p.W2 / p.W1 := hi
        have h2 := Nat.mul_le_mul_right p.W1 h1
        rw [hqW1] at h2; have h3 : (i + 1) * p.W1 = i * p.W1 + p.W1 := by ring
        omega
      rw [hsum, mul_comm (X / p.W2 + k) p.W2, Nat.mul_add_div hW2_pos, Nat.div_eq_of_lt hiW1_lt, add_zero]
    rw [← hB1_eq] at ht ⊢
    rw [hXor.2 idx hidx_lt t ht, hT_cor idx hidx_lt (by rw [hblk_eq]; exact hnotF) t ht, syndromeBit_xor]
    unfold syndromeBit
    refine congrArg (fun k => decide (k % 2 = 1)) (Finset.sum_congr rfl fun u hu => ?_)
    have hu_lt : u < p.W1 := Finset.mem_range.mp hu
    have hm_ge : X ≤ X + idx * p.W1 + u := by omega
    have hm_lt : X + idx * p.W1 + u < X + L := by
      have h1 : (idx + 1) * p.W1 ≤ L := by
        have := Nat.mul_le_mul_right p.W1 (show idx + 1 ≤ L / p.W1 by omega)
        rwa [Nat.div_mul_cancel hW1L] at this
      have h2 : (idx + 1) * p.W1 = idx * p.W1 + p.W1 := by ring
      omega
    have hbit := oddSquarePrimeIndicator_xor_elimOddSquares_eq_prime hX3 hXL9 hP_dec (X + idx * p.W1 + u) hm_ge hm_lt
    dsimp only [E]
    exact congrArg (fun b => if b && FiniteFields.evalChannelPhi ((u, t), (p.R2, p.irredF2)) then 1 else 0) hbit
  have hPi_len : X / p.W2 + L / p.W2 ≤ piBnd.length := by
    rw [hPiEq, List.length_map, List.length_range]
    have hsum : (X / p.W2 + L / p.W2) * p.W2 = X + L := by
      rw [Nat.add_mul, Nat.div_mul_cancel hW2X, Nat.div_mul_cancel hW2L]
    have hdiv : X / p.W2 + L / p.W2 = (X + L) / p.W2 := by
      rw [← hsum, Nat.mul_div_cancel _ hW2_pos]
    rw [hdiv]; exact Nat.div_le_div_right hXLn
  have hPi_exact : ∀ j < piBnd.length, piBnd.getD j 0 = PrimeMTM.primePi ((j + 1) * p.W2 - 1) := by
    intro j hj; rw [hPiEq] at hj ⊢
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  have hDec := (tmDecodeCertifyInterval_correct (clipN := p.n) (prev := prev) hIrr.2.2.1 hIrr.2.2.2 hR2 hR3 hW1_pos hW1_le
    hW1_dvd_W2 hW2_pos hW2X hW2L hT'_len hT'_sound hF_pw hPi_len hPi_exact).1
  have hmin : min (X + L) (p.n + 1) - X = L := by dsimp only [p] at *; omega
  rw [hmin] at hDec
  have happ := gapEncodeFromPrev_append 0 (thm2OddPrimesBelow X) ((List.range' X L).filter Nat.Prime)
  rw [thm2OddPrimesBelow_append hX3] at happ
  dsimp only [thm2StepIntervalFn, st, P_odd, prev, E, T', thm2OddPrimeState] at hDec happ ⊢
  rw [hDec, ← happ]

/-- Exact correctness of the `S₀` geometric-epoch fold (`thm2RunS0Fn`). -/
theorem thm2RunS0Fn_correct {N : ℕ} (hN : thm2ThresholdN0 ≤ N) :
    let st0 := thm2InitSegStateFn N
    thm2RunS0Fn st0 = (st0.1, thm2OddPrimeState (computeSieveParams N).L1) := by
  intro st0
  have hB := thm2ThresholdN0_spec hN
  rcases thm2ThresholdN0_guard_facts hN with
    ⟨_, _, hW1_pos, hW2_2, hW3_pos, hR1_pos, _, _, hB1_pos, _, _, hn_eq, hn0_ge3, hn0_lt_L1, hdvdL1⟩
  set p := computeSieveParams N
  set n0 := thm2SmallCutoffN0 p
  have hW2_pos : 1 ≤ p.W2 := by omega
  have hW1_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
  have hW2_W3 : p.W2 ∣ p.W3 := computeSieveParams_W2_dvd_W3 N
  have hW3_L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hdvdL1
  have hW2_L1 : p.W2 ∣ p.L1 := dvd_trans hW2_W3 hW3_L1
  have hW3_n0 : p.W3 ∣ n0 := by
    dsimp only [n0, thm2SmallCutoffN0]
    have hne : p.W3 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; exact dvd_mul_left _ _
  have hW2_n0 : p.W2 ∣ n0 := dvd_trans hW2_W3 hW3_n0
  have hn0_ge_W3 : p.W3 ≤ n0 := by
    dsimp only [n0, thm2SmallCutoffN0]
    have hne : p.W3 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hq : 1 ≤ (max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) / p.W3 :=
      Nat.div_pos (by omega) hW3_pos
    exact Nat.le_mul_of_pos_left p.W3 hq
  have hn0_ge_W2 : p.W2 ≤ n0 := le_trans (Nat.le_of_dvd hW3_pos hW2_W3) hn0_ge_W3
  have hL1_le_n : p.L1 ≤ p.n := by
    rw [hn_eq]; exact Nat.le_mul_of_pos_left p.L1 hR1_pos
  have hPrec := thm2FastGuard_implies_evalPrec N hB.2.2.2.2.1 0 hR1_pos
  have hhp : ∀ m < 0 * p.L1 + p.L1, (genHigherPowerTriples p.n).count m = higherPowerCount m :=
    fun m hm => genHigherPowerTriples_count (by omega : m < p.n)
  have hSeg0 := tmEvalCompressedSegment_correct (thm2OuterConvParams p) (thm2NearConvParams p)
    0 p.L1 (thm2NearE p) (thm2NearL2 p) p.n _ _ _ (genHigherPowerTriples p.n) hPrec hhp
  set seg0 := evalCompressedSegmentFn
    (((thm2OuterConvParams p, thm2NearConvParams p), ((0, p.L1), (thm2NearE p, thm2NearL2 p))),
      genHigherPowerTriples p.n)
  have hT0_len : seg0.1.length = (p.L1 / p.W1) * p.B1 := hSeg0.2.1
  have hqW1 : (p.W2 / p.W1) * p.W1 = p.W2 := Nat.div_mul_cancel hW1_W2
  have hcW2_pos : 1 ≤ (p.W2 / p.W1) * p.B1 := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hW2_pos hW1_W2) hW1_pos) hB1_pos
  have hT0_m : seg0.1.length = (p.L1 / p.W2) * ((p.W2 / p.W1) * p.B1) := by
    have hdiv : p.L1 / p.W1 = (p.L1 / p.W2) * (p.W2 / p.W1) := by
      have h1 : p.L1 = (p.L1 / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2_L1]
      conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
    rw [hT0_len, hdiv]; ring
  have hT0w2_len : (chunkLinear ((p.W2 / p.W1) * p.B1) seg0.1).length = p.L1 / p.W2 :=
    (chunkLinear_drop_take_flatten hcW2_pos hT0_m).1
  have hPeel := (s0PeelScan_spec hW2_pos hn0_ge_W2 hn0_lt_L1 hW2_n0 hW2_L1 hT0w2_len).1
  have hEs := thm2S0EpochsRev_spec (by omega : 1 ≤ n0) hn0_lt_L1 hW3_n0 hW3_L1
  -- Chain property of `thm2S0Epochs n0 p.L1` via `List.range'` partition!
  have hChain : ∀ (es : List (ℕ × ℕ)) (lo hi : ℕ),
      (∀ ab ∈ es, lo ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ hi) →
      (es.map fun ab => List.range' ab.1 (ab.2 - ab.1)).flatten = List.range' lo (hi - lo) →
      lo < hi →
      (∀ k < es.length, (es.getD k (0, 0)).1 = if k = 0 then lo else (es.getD (k - 1) (0, 0)).2) ∧
      (es ≠ [] → (es.getLastD (0, 0)).2 = hi) := by
    intro es; induction es with
    | nil =>
      intro lo hi _ hfl hlt
      simp only [List.map_nil, List.flatten_nil] at hfl
      have := congrArg List.length hfl; simp at this; omega
    | cons ab rest ih =>
      intro lo hi hall hfl hlt
      have hab := hall ab List.mem_cons_self
      have hne_ab : List.range' ab.1 (ab.2 - ab.1) ≠ [] := by
        intro h0; have := congrArg List.length h0; simp at this; omega
      have hne_lo : List.range' lo (hi - lo) ≠ [] := by
        intro h0; have := congrArg List.length h0; simp at this; omega
      simp only [List.map_cons, List.flatten_cons] at hfl
      have hab1 : ab.1 = lo := by
        have hhd := congrArg List.head? hfl
        rw [List.head?_append_of_ne_nil _ hne_ab] at hhd
        have h1 : (List.range' ab.1 (ab.2 - ab.1)).head? = some ab.1 := by
          cases h : ab.2 - ab.1 with
          | zero => omega
          | succ m => simp [List.range'_succ]
        have h2 : (List.range' lo (hi - lo)).head? = some lo := by
          cases h : hi - lo with
          | zero => omega
          | succ m => simp [List.range'_succ]
        rw [h1, h2] at hhd; exact Option.some.inj hhd
      have hsplit : List.range' lo (hi - lo) = List.range' ab.1 (ab.2 - ab.1) ++ List.range' ab.2 (hi - ab.2) := by
        rw [show hi - lo = (ab.2 - ab.1) + (hi - ab.2) by omega, ← hab1, ← List.range'_append]
        simp only [Nat.one_mul, show ab.1 + (ab.2 - ab.1) = ab.2 by omega]
      rw [hsplit] at hfl
      have hrest_fl := List.append_cancel_left hfl
      cases rest with
      | nil =>
        simp only [List.map_nil, List.flatten_nil] at hrest_fl
        have hlen := congrArg List.length hrest_fl; simp at hlen
        have hab2 : ab.2 = hi := by omega
        refine ⟨fun k hk => ?_, fun _ => by simp [hab2]⟩
        simp only [List.length_singleton] at hk
        have hk0 : k = 0 := by omega
        subst hk0; simp [hab1]
      | cons cd rest' =>
        have hlt2 : ab.2 < hi := by
          have hcd := hall cd (List.mem_cons_of_mem _ List.mem_cons_self)
          have hne_r : ((cd :: rest').map fun x => List.range' x.1 (x.2 - x.1)).flatten ≠ [] := by
            simp only [List.map_cons, List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
            intro h0; have := congrArg List.length h0; simp at this; omega
          rw [hrest_fl] at hne_r
          by_contra hge; push Not at hge
          have : hi - ab.2 = 0 := by omega
          rw [this] at hne_r; exact hne_r rfl
        have hall_r : ∀ x ∈ cd :: rest', ab.2 ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ hi := by
          intro x hx
          have hx0 := hall x (List.mem_cons_of_mem _ hx)
          have hx_mem : x.1 ∈ List.range' ab.2 (hi - ab.2) := by
            rw [← hrest_fl, List.mem_flatten]
            exact ⟨List.range' x.1 (x.2 - x.1), List.mem_map.mpr ⟨x, hx, rfl⟩,
              List.mem_range'_1.mpr ⟨le_rfl, by omega⟩⟩
          exact ⟨(List.mem_range'_1.mp hx_mem).1, hx0.2.1, hx0.2.2⟩
        have hrec := ih ab.2 hi hall_r hrest_fl hlt2
        refine ⟨fun k hk => ?_, fun _ => ?_⟩
        · cases k with
          | zero => simp [hab1]
          | succ m =>
            have hm_lt : m < (cd :: rest').length := by simp only [List.length_cons] at hk ⊢; omega
            have hm := hrec.1 m hm_lt
            cases m with
            | zero => simpa using hm
            | succ m' => simpa using hm
        · have hgl : (ab :: cd :: rest').getLastD (0, 0) = (cd :: rest').getLastD (0, 0) := by
            cases rest' <;> rfl
          rw [hgl]; exact hrec.2 (List.cons_ne_nil _ _)
  set es := thm2S0Epochs n0 p.L1
  have hes_mem : ∀ ab ∈ es, n0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ p.L1 ∧ ab.2 ≤ 5 * ab.1 ∧ p.W3 ∣ ab.1 ∧ p.W3 ∣ ab.2 := by
    intro ab hab; exact hEs.2.2.1 ab (List.mem_reverse.mp hab)
  have hCh := hChain es n0 p.L1 (fun ab hab => let h := hes_mem ab hab; ⟨h.1, h.2.1, h.2.2.1⟩) hEs.2.2.2.1 hn0_lt_L1
  have hes_ne : es ≠ [] := by dsimp only [es, thm2S0Epochs]; simpa using hEs.2.1
  -- Fold induction over `k ≤ es.length`
  set piBnd := batchPrimeCountsRun p.n p.W2 (thm2BatchT p)
  set slices := sliceS0TapeFn (((p.W1, p.W2), p.B1), (seg0.1, thm2S0EpochsRev n0 p.L1))
  have hslices_eq : slices = es.map (fun ab =>
      ((ab.1, ab.2 - ab.1), (((chunkLinear ((p.W2 / p.W1) * p.B1) seg0.1).drop (ab.1 / p.W2)).take ((ab.2 - ab.1) / p.W2)).flatten)) :=
    hPeel
  have hFold_ind : ∀ k ≤ es.length,
      (slices.take k).foldl (fun s it => thm2StepIntervalFn (s, it)) ((p, (seg0.2, piBnd)), thm2OddPrimeState n0) =
        ((p, (seg0.2, piBnd)), thm2OddPrimeState (if k = 0 then n0 else (es.getD (k - 1) (0, 0)).2)) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_lt : k < slices.length := by rw [hslices_eq, List.length_map]; omega
      have htake : slices.take (k + 1) = slices.take k ++ [slices[k]'hk_lt] :=
        List.take_succ_eq_append_getElem hk_lt
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      set ab := es.getD k (0, 0)
      have hab_eq : es[k]'(by omega) = ab := by
        dsimp only [ab]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hab_mem : ab ∈ es := by rw [← hab_eq]; exact List.getElem_mem _
      have hab := hes_mem ab hab_mem
      have hab1_eq : (if k = 0 then n0 else (es.getD (k - 1) (0, 0)).2) = ab.1 := (hCh.1 k (by omega)).symm
      rw [hab1_eq]
      have hsl_k : slices[k]'hk_lt = ((ab.1, ab.2 - ab.1),
          (((chunkLinear ((p.W2 / p.W1) * p.B1) seg0.1).drop (ab.1 / p.W2)).take ((ab.2 - ab.1) / p.W2)).flatten) := by
        simp only [hslices_eq, List.getElem_map, hab_eq]
      rw [hsl_k]
      have hSlCor := s0Tape_slice_correct hW1_pos hB1_pos hW1_W2 hW2_pos hW2_L1
        (dvd_trans hW2_W3 hab.2.2.2.2.1) (dvd_trans hW2_W3 hab.2.2.2.2.2) hab.2.1 hab.2.2.1 hT0_len
        (by
          intro i hi hnotF t ht
          have h1 := hSeg0.2.2 i hi (by simpa only [thm2OuterConvParams, cpW1, cpW2, Nat.zero_mul, Nat.zero_add] using hnotF) t ht
          simpa only [thm2OuterConvParams, cpW1, cpB1, cpR2, cpPf2, Nat.zero_mul, Nat.zero_add] using h1)
      have hab_le_n : ab.1 + (ab.2 - ab.1) ≤ (computeSieveParams N).n := by
        change ab.1 + (ab.2 - ab.1) ≤ p.n; omega
      have hStep := thm2StepIntervalFn_preserves_state hN (X := ab.1) (L := ab.2 - ab.1)
        (by omega) (by omega) hab_le_n (dvd_trans hW2_W3 hab.2.2.2.2.1)
        (Nat.dvd_sub (dvd_trans hW2_W3 hab.2.2.2.2.2) (dvd_trans hW2_W3 hab.2.2.2.2.1))
        hSeg0.1 hSlCor.1 hSlCor.2
      have hsum : ab.1 + (ab.2 - ab.1) = ab.2 := by omega
      rw [hsum] at hStep
      simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hStep
  have hEnd := hFold_ind es.length le_rfl
  rw [show slices.take es.length = slices by rw [List.take_of_length_le (by rw [hslices_eq, List.length_map])]] at hEnd
  have hlen_ne : es.length ≠ 0 := by intro h0; exact hes_ne (List.length_eq_zero_iff.mp h0)
  have hLast : (es.getD (es.length - 1) (0, 0)).2 = p.L1 := by
    have hgetLast : ∀ (ls : List (ℕ × ℕ)), ls ≠ [] → ls.getD (ls.length - 1) (0, 0) = ls.getLastD (0, 0) := by
      intro ls; induction ls with
      | nil => intro h; exact absurd rfl h
      | cons x xs ih =>
        intro _
        cases xs with
        | nil => simp
        | cons y ys =>
          have hgl : (x :: y :: ys).getLastD (0, 0) = (y :: ys).getLastD (0, 0) := by cases ys <;> rfl
          rw [hgl, ← ih (List.cons_ne_nil _ _)]
          rfl
    rw [hgetLast es hes_ne]; exact hCh.2 hes_ne
  simp only [hlen_ne, ↓reduceIte, hLast] at hEnd
  dsimp only [thm2RunS0Fn]
  change (st0.1, (slices.foldl (fun s it => thm2StepIntervalFn (s, it)) ((p, (seg0.2, piBnd)), thm2InitOddPrimesFn n0)).2) = _
  rw [thm2InitOddPrimesFn_eq hn0_ge3, hEnd]

/-- Exact correctness of the segment fold for `s = 1, ..., R₁ - 1` and full `thm2FastPathFn`! -/
theorem thm2FastPathFn_correct {N : ℕ} (hN : thm2ThresholdN0 ≤ N) :
    thm2FastPathFn N = primeGapsUpTo N := by
  have hB := thm2ThresholdN0_spec hN
  rcases thm2ThresholdN0_guard_facts hN with
    ⟨hN1000, hN_lt_n, _, _, _, hR1_pos, _, _, _, _, _, hn_eq, hn0_3, hn0_L1, hdvdL1⟩
  set p := computeSieveParams N
  set st0 := thm2InitSegStateFn N
  have hN3 : 3 ≤ N := by omega
  have hL1_ge3 : 3 ≤ p.L1 := by omega
  have hW2_W3 : p.W2 ∣ p.W3 := computeSieveParams_W2_dvd_W3 N
  have hW3_L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hdvdL1
  have hW2_L1 : p.W2 ∣ p.L1 := dvd_trans hW2_W3 hW3_L1
  have hS0 := thm2RunS0Fn_correct hN
  have hSeg_ind : ∀ k ≤ p.R1 - 1,
      ((List.range (p.R1 - 1)).take k).foldl (fun s i => thm2StepSegmentFn (s, i)) (st0.1, thm2OddPrimeState p.L1) =
        (st0.1, thm2OddPrimeState ((k + 1) * p.L1)) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_lt : k < (List.range (p.R1 - 1)).length := by rw [List.length_range]; omega
      have htake : (List.range (p.R1 - 1)).take (k + 1) = (List.range (p.R1 - 1)).take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem hk_lt, List.getElem_range]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      set s := k + 1
      have hs_lt : s < p.R1 := by omega
      have hPrec := thm2FastGuard_implies_evalPrec N hB.2.2.2.2.1 s hs_lt
      have hXLn : s * p.L1 + p.L1 ≤ p.n := by
        rw [hn_eq]; have : s * p.L1 + p.L1 = (s + 1) * p.L1 := by ring
        rw [this]; exact Nat.mul_le_mul_right p.L1 hs_lt
      have hhp : ∀ m < s * p.L1 + p.L1, (genHigherPowerTriples p.n).count m = higherPowerCount m :=
        fun m hm => genHigherPowerTriples_count (by omega : m < p.n)
      have hSeg := tmEvalCompressedSegment_correct (thm2OuterConvParams p) (thm2NearConvParams p)
        s p.L1 (thm2NearE p) (thm2NearL2 p) p.n _ _ _ (genHigherPowerTriples p.n) hPrec hhp
      have hStep := thm2StepIntervalFn_preserves_state hN (X := s * p.L1) (L := p.L1)
        (by have := Nat.le_mul_of_pos_left p.L1 (show 1 ≤ s by omega); omega)
        (by have := Nat.le_mul_of_pos_left p.L1 (show 1 ≤ s by omega); omega)
        hXLn (dvd_mul_of_dvd_right hW2_L1 s) hW2_L1 hSeg.1 hSeg.2.1 hSeg.2.2
      have hadd : s * p.L1 + p.L1 = (k + 1 + 1) * p.L1 := by dsimp only [s]; ring
      rw [hadd] at hStep
      dsimp only [thm2StepSegmentFn]
      set segS := evalCompressedSegmentFn
        (((thm2OuterConvParams p, thm2NearConvParams p), ((s, p.L1), (thm2NearE p, thm2NearL2 p))),
          genHigherPowerTriples p.n)
      have hStep' : thm2StepIntervalFn (((p, (segS.2, batchPrimeCountsRun p.n p.W2 (thm2BatchT p))),
          thm2OddPrimeState (s * p.L1)), ((s * p.L1, p.L1), segS.1)) =
          ((p, (segS.2, batchPrimeCountsRun p.n p.W2 (thm2BatchT p))), thm2OddPrimeState ((k + 1 + 1) * p.L1)) := hStep
      change (st0.1, (thm2StepIntervalFn (((p, (segS.2, batchPrimeCountsRun p.n p.W2 (thm2BatchT p))),
        thm2OddPrimeState (s * p.L1)), ((s * p.L1, p.L1), segS.1))).2) = _
      rw [hStep']
  have hEnd := hSeg_ind (p.R1 - 1) le_rfl
  rw [List.take_of_length_le (by simp)] at hEnd
  have hR1_eq : (p.R1 - 1 + 1) * p.L1 = p.n := by rw [hn_eq, Nat.sub_add_cancel hR1_pos]
  rw [hR1_eq] at hEnd
  dsimp only [thm2FastPathFn]
  change 2 :: 1 :: (scanRangeGaps 0 (N + 1)
    (((List.range (p.R1 - 1)).foldl (fun s i => thm2StepSegmentFn (s, i)) (thm2RunS0Fn st0)).2.2)).tail = _
  rw [hS0, hEnd]
  exact finishGaps_correct hN3 hN_lt_n (gapDecode_thm2OddPrimeState p.n)

/-! ### Full Unconditional `tmTheorem2Gaps M` (All `N : ℕ`) -/

private noncomputable def tmThm2CondGuard :
    TM2Spec natEnc boolBitEnc (fun N => decide (thm2ThresholdN0 ≤ N)) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc thm2ThresholdN0) (TM2Spec.id natEnc)) tmNatLe)
    (fun _ => rfl)

/-- **Headline `FinTM2` Gap-Stream Machine (`tmTheorem2Gaps M`)**:
Computes `N ↦ primeGapsUpTo N` unconditionally for ALL `N : ℕ` (branching on `thm2ThresholdN0 ≤ N`
between `tmThm2FastPath M` and `tmThm2Fallback`). -/
noncomputable def tmTheorem2Gaps (M : MulSpec) :
    TM2Spec natEnc (listBitEnc natEnc) primeGapsUpTo :=
  tmSpecCongr (TM2Spec.cond tmThm2CondGuard (tmThm2FastPath M) tmThm2Fallback) (fun N => by
    by_cases h : thm2ThresholdN0 ≤ N
    · simp only [h, decide_true, ↓reduceIte]; exact thm2FastPathFn_correct h
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte])

/-! ### Top-Level Flat Time & Space Bounds for `tmTheorem2Gaps M` (`N ≥ thm2ThresholdN0`) -/

theorem tmThm2InitSegState_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (N : ℕ), thm2ThresholdN0 ≤ N →
      let p := computeSieveParams N
      let n0 := thm2SmallCutoffN0 p
      let piBnd := batchPrimeCountsRun p.n p.W2 (thm2BatchT p)
      let hp := genHigherPowerTriples p.n
      let der := thm2DerivedFn p
      let prP0 := thm2InitOddPrimesFn n0
      let W := (natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc der).length + 1
      let OutL := (listBitEnc natEnc piBnd).length + (listBitEnc natEnc hp).length +
        (pairBitEnc natEnc (listBitEnc natEnc) prP0).length + W
      (tmThm2InitSegState M).timeOf N ≤
        C * ((tmComputeSieveParams M).timeOf N + (tmThm2DerivedParams M).timeOf p +
             (tmBatchPrimeCount M).timeOf (p.n, (p.W2, thm2BatchT p)) +
             (tmGenHigherPowerTriples M).timeOf p.n +
             tmThm2InitOddPrimes.timeOf n0 + OutL) ∧
      (tmThm2InitSegState M).spaceOf N ≤
        C * ((tmComputeSieveParams M).spaceOf N + (tmThm2DerivedParams M).spaceOf p +
             (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) +
             (tmGenHigherPowerTriples M).spaceOf p.n +
             tmThm2InitOddPrimes.spaceOf n0 + OutL) := by
  obtain ⟨Cn, hCn⟩ := thm2_proj_lin tmSpn isLinM_tmSpn
  obtain ⟨Cw2, hCw2⟩ := thm2_proj_lin tmSpW2 isLinM_tmSpW2
  set C0 := Cn + Cw2 + 10
  refine ⟨10 ^ 10 * C0, fun N hN => ?_⟩
  intro p n0 piBnd hp der prP0 W OutL
  have hNL : (natEnc N).length ≤ W := by dsimp only [W]; omega
  have hPL : (paramsEnc p).length ≤ W := by dsimp only [W]; omega
  have hDerL : (thm2DerivedEnc der).length ≤ W := by dsimp only [W]; omega
  have h1W : 1 ≤ W := by dsimp only [W]; omega
  have hW_O : W ≤ OutL := by dsimp only [OutL]; omega
  have h1O : 1 ≤ OutL := le_trans h1W hW_O
  have hPiL : (listBitEnc natEnc piBnd).length ≤ OutL := by dsimp only [OutL]; omega
  have hHpL : (listBitEnc natEnc hp).length ≤ OutL := by dsimp only [OutL]; omega
  have hPr0L : (pairBitEnc natEnc (listBitEnc natEnc) prP0).length ≤ OutL := by dsimp only [OutL]; omega
  have hD1L : (nat2Enc der.1).length ≤ W := le_trans (pairBitEnc_fst_le _ _ der) hDerL
  have hTL : (natEnc (thm2BatchT p)).length ≤ W := le_trans (pairBitEnc_fst_le natEnc natEnc der.1) hD1L
  have hN0L : (natEnc n0).length ≤ W := le_trans (pairBitEnc_snd_le natEnc natEnc der.1) hD1L
  set BT := (tmComputeSieveParams M).timeOf N + (tmThm2DerivedParams M).timeOf p +
    (tmBatchPrimeCount M).timeOf (p.n, (p.W2, thm2BatchT p)) +
    (tmGenHigherPowerTriples M).timeOf p.n + tmThm2InitOddPrimes.timeOf n0 + OutL
  set BS := (tmComputeSieveParams M).spaceOf N + (tmThm2DerivedParams M).spaceOf p +
    (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) +
    (tmGenHigherPowerTriples M).spaceOf p.n + tmThm2InitOddPrimes.spaceOf n0 + OutL
  have hC0_10 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hO_BT : OutL ≤ BT := by dsimp only [BT]; omega
  have hO_BS : OutL ≤ BS := by dsimp only [BS]; omega
  have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hO_C0 : OutL ≤ C0 * OutL := Nat.le_mul_of_pos_left OutL (by omega)
  have hC0O_BT : C0 * OutL ≤ C0 * BT := Nat.mul_le_mul_left C0 hO_BT
  have hC0O_BS : C0 * OutL ≤ C0 * BS := Nat.mul_le_mul_left C0 hO_BS
  have hP_t : (fpP M).timeOf N ≤ BT := by dsimp only [fpP, BT]; omega
  have hP_s : (fpP M).spaceOf N ≤ BS := by dsimp only [fpP, BS]; omega
  have hDer_r := th2_comp_ts (fpP M) (tmThm2DerivedParams M) N hP_t hP_s
    (show (tmThm2DerivedParams M).timeOf p ≤ BT by dsimp only [BT]; omega)
    (show (tmThm2DerivedParams M).spaceOf p ≤ BS by dsimp only [BS]; omega) hNL hPL hDerL
  have hDer_t : (fpDer M).timeOf N ≤ 100 * BT := by dsimp only [fpDer, tmSpecCongr]; omega
  have hDer_s : (fpDer M).spaceOf N ≤ 100 * BS := by dsimp only [fpDer, tmSpecCongr]; omega
  have hN_sp := hCn p; have hW2_sp := hCw2 p
  have hrW : C0 * (2 * W) = 2 * (C0 * W) := by ring
  have hN_b : Cn * ((paramsEnc p).length + 1) ≤ 2 * (C0 * W) :=
    le_trans (Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)) (le_of_eq hrW)
  have hW2_b : Cw2 * ((paramsEnc p).length + 1) ≤ 2 * (C0 * W) :=
    le_trans (Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)) (le_of_eq hrW)
  have hC0W_BT : C0 * W ≤ C0 * BT := Nat.mul_le_mul_left C0 (le_trans hW_O hO_BT)
  have hC0W_BS : C0 * W ≤ C0 * BS := Nat.mul_le_mul_left C0 (le_trans hW_O hO_BS)
  have hSpN := th2_comp_ts (fpP M) tmSpn N hP_t hP_s (le_trans hN_sp.1 hN_b) (le_trans hN_sp.2.1 hN_b) hNL hPL (le_trans hN_sp.2.2 hN_b)
  have hSpW2 := th2_comp_ts (fpP M) tmSpW2 N hP_t hP_s (le_trans hW2_sp.1 hW2_b) (le_trans hW2_sp.2.1 hW2_b) hNL hPL (le_trans hW2_sp.2.2 hW2_b)
  have hD1_r := th2_comp_ts (fpDer M) (TM2Spec.fst _ _) N hDer_t hDer_s
    (th2_fst_ts _ _ der hDerL).1 (th2_fst_ts _ _ der hDerL).2 hNL hDerL hD1L
  have hT_r := th2_comp_ts _ (TM2Spec.fst _ _) N hD1_r.1 hD1_r.2
    (th2_fst_ts _ _ der.1 hD1L).1 (th2_fst_ts _ _ der.1 hD1L).2 hNL hD1L hTL
  have hN0_r := th2_comp_ts _ (TM2Spec.snd _ _) N hD1_r.1 hD1_r.2
    (th2_snd_ts _ _ der.1 hD1L).1 (th2_snd_ts _ _ der.1 hD1L).2 hNL hD1L hN0L
  have hW2T := th2_pair_ts _ _ N hSpW2.1 hSpW2.2 hT_r.1 hT_r.2 hNL (le_trans hW2_sp.2.2 hW2_b) hTL
  have hNW2T := th2_pair_ts _ _ N hSpN.1 hSpN.2 hW2T.1 hW2T.2.1 hNL (le_trans hN_sp.2.2 hN_b) hW2T.2.2
  have hPi_r := th2_comp_ts _ (tmBatchPrimeCount M) N hNW2T.1 hNW2T.2.1
    (show (tmBatchPrimeCount M).timeOf (p.n, (p.W2, thm2BatchT p)) ≤ BT by dsimp only [BT]; omega)
    (show (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) ≤ BS by dsimp only [BS]; omega)
    hNL hNW2T.2.2 hPiL
  have hPi_t : (fpPi M).timeOf N ≤ 10 ^ 6 * (C0 * BT) := by
    dsimp only [fpPi, tmSpecCongr]; exact le_trans hPi_r.1 (by linarith only [hW_O, hO_BT, h1O, hBT_C0, hC0W_BT, hC0O_BT])
  have hPi_s : (fpPi M).spaceOf N ≤ 10 ^ 6 * (C0 * BS) := by
    dsimp only [fpPi, tmSpecCongr]; exact le_trans hPi_r.2 (by linarith only [hW_O, hO_BS, h1O, hBS_C0, hC0W_BS, hC0O_BS])
  have hHp_r := th2_comp_ts _ (tmGenHigherPowerTriples M) N hSpN.1 hSpN.2
    (show (tmGenHigherPowerTriples M).timeOf p.n ≤ BT by dsimp only [BT]; omega)
    (show (tmGenHigherPowerTriples M).spaceOf p.n ≤ BS by dsimp only [BS]; omega)
    hNL (le_trans hN_sp.2.2 hN_b) hHpL
  have hHp_t : (fpHp M).timeOf N ≤ 10 ^ 4 * (C0 * BT) := by
    dsimp only [fpHp, tmSpecCongr]; exact le_trans hHp_r.1 (by linarith only [hW_O, hO_BT, h1O, hBT_C0, hC0W_BT, hC0O_BT])
  have hHp_s : (fpHp M).spaceOf N ≤ 10 ^ 4 * (C0 * BS) := by
    dsimp only [fpHp, tmSpecCongr]; exact le_trans hHp_r.2 (by linarith only [hW_O, hO_BS, h1O, hBS_C0, hC0W_BS, hC0O_BS])
  have hPr0_r := th2_comp_ts _ tmThm2InitOddPrimes N hN0_r.1 hN0_r.2
    (show tmThm2InitOddPrimes.timeOf n0 ≤ BT by dsimp only [BT]; omega)
    (show tmThm2InitOddPrimes.spaceOf n0 ≤ BS by dsimp only [BS]; omega)
    hNL hN0L hPr0L
  have hPr0_t : (fpPrP0 M).timeOf N ≤ 10 ^ 5 * BT := by
    dsimp only [fpPrP0, tmSpecCongr]; exact le_trans hPr0_r.1 (by linarith only [hW_O, hO_BT, h1O])
  have hPr0_s : (fpPrP0 M).spaceOf N ≤ 10 ^ 5 * BS := by
    dsimp only [fpPrP0, tmSpecCongr]; exact le_trans hPr0_r.2 (by linarith only [hW_O, hO_BS, h1O])
  have hPHp := th2_pair_ts (fpP M) (fpHp M) N hP_t hP_s hHp_t hHp_s hNL hPL hHpL
  have hPiDer := th2_pair_ts (fpPi M) (fpDer M) N hPi_t hPi_s hDer_t hDer_s hNL hPiL hDerL
  have hCfg := th2_pair_ts _ _ N hPHp.1 hPHp.2.1 hPiDer.1 hPiDer.2.1 hNL hPHp.2.2 hPiDer.2.2
  have hAll := th2_pair_ts _ (fpPrP0 M) N hCfg.1 hCfg.2.1 hPr0_t hPr0_s hNL hCfg.2.2 hPr0L
  have hAT : 10 ^ 10 * C0 * BT = 10 ^ 10 * (C0 * BT) := by ring
  have hAS : 10 ^ 10 * C0 * BS = 10 ^ 10 * (C0 * BS) := by ring
  dsimp only [tmThm2InitSegState, tmSpecCongr]
  exact ⟨le_trans hAll.1 (by linarith only [hW_O, hO_BT, h1O, hBT_C0, hC0O_BT, hAT]),
    le_trans hAll.2.1 (by linarith only [hW_O, hO_BS, h1O, hBS_C0, hC0O_BS, hAS])⟩

attribute [irreducible] tmThm2InitSegState

/-- Master flat deterministic time & working-space bound for `tmTheorem2Gaps M` on `N ≥ thm2ThresholdN0`! -/
theorem tmTheorem2Gaps_fast_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (N : ℕ) (T_seg L_seg : ℕ → ℕ) (S_seg_max L_seg_max : ℕ),
      thm2ThresholdN0 ≤ N →
      let p := computeSieveParams N
      let st0 := thm2InitSegStateFn N
      let st1 := thm2RunS0Fn st0
      let xs := List.range (p.R1 - 1)
      let stEnd := xs.foldl (fun s i => thm2StepSegmentFn (s, i)) st1
      (thm2SegStateEnc st1).length ≤ L_seg 0 →
      (thm2SegStateEnc st1).length ≤ L_seg_max →
      (∀ (k : ℕ) (s : Thm2SegState), k < xs.length →
        s = (xs.take k).foldl (fun a b => thm2StepSegmentFn (a, b)) st1 →
        (tmThm2StepSegment M).timeOf (s, k) ≤ T_seg k ∧
        (tmThm2StepSegment M).spaceOf (s, k) ≤ S_seg_max ∧
        (thm2SegStateEnc s).length ≤ L_seg k ∧
        (thm2SegStateEnc (thm2StepSegmentFn (s, k))).length ≤ L_seg (k + 1) ∧
        (thm2SegStateEnc s).length ≤ L_seg_max ∧
        (thm2SegStateEnc (thm2StepSegmentFn (s, k))).length ≤ L_seg_max) →
      let Base := (natEnc N).length + (natEnc thm2ThresholdN0).length +
        (thm2SegStateEnc st0).length + (thm2SegStateEnc st1).length +
        (listBitEnc natEnc xs).length + (listBitEnc natEnc (primeGapsUpTo N)).length + 1
      (tmTheorem2Gaps M).timeOf N ≤
        C * ((tmThm2InitSegState M).timeOf N +
             (tmThm2RunS0 M).timeOf st0 +
             (tmComputeSieveParams M).timeOf N +
             (p.R1 + 1) * ((natEnc p.R1).length + 1) +
             ((List.range xs.length).map fun k => T_seg k + L_seg k + L_seg (k + 1) + 1).sum +
             L_seg 0 + L_seg xs.length +
             tmThm2FinishGaps.timeOf (N, stEnd.2.2) + Base) ∧
      (tmTheorem2Gaps M).spaceOf N ≤
        C * ((tmThm2InitSegState M).spaceOf N +
             (tmThm2RunS0 M).spaceOf st0 +
             (tmComputeSieveParams M).spaceOf N +
             (p.R1 + 1) * ((natEnc p.R1).length + 1) +
             S_seg_max + L_seg_max + (natEnc p.R1).length +
             tmThm2FinishGaps.spaceOf (N, stEnd.2.2) + Base) := by
  obtain ⟨Cr1, hCr1⟩ := thm2_proj_lin tmSpR1 isLinM_tmSpR1
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  set C0 := Cr1 + Crng + 10
  refine ⟨10 ^ 12 * C0, fun N T_seg L_seg S_seg_max L_seg_max hN hLs0 hLsm0 hInv => ?_⟩
  intro Base
  set p := computeSieveParams N
  set st0 := thm2InitSegStateFn N
  set st1 := thm2RunS0Fn st0
  set xs := List.range (p.R1 - 1)
  set stEnd := xs.foldl (fun s i => thm2StepSegmentFn (s, i)) st1
  have hNL : (natEnc N).length ≤ Base := by dsimp only [Base]; omega
  have hThrL : (natEnc thm2ThresholdN0).length ≤ Base := by dsimp only [Base]; omega
  have hSt0L : (thm2SegStateEnc st0).length ≤ Base := by
    change (thm2SegStateEnc st0).length ≤ _ + _ + (thm2SegStateEnc st0).length + _ + _ + _ + 1; omega
  have hSt1L : (thm2SegStateEnc st1).length ≤ Base := by
    change (thm2SegStateEnc st1).length ≤ _ + _ + _ + (thm2SegStateEnc st1).length + _ + _ + 1; omega
  have hXsL : (listBitEnc natEnc xs).length ≤ Base := by
    change (listBitEnc natEnc xs).length ≤ _ + _ + _ + _ + (listBitEnc natEnc xs).length + _ + 1; omega
  have hOutL : (listBitEnc natEnc (primeGapsUpTo N)).length ≤ Base := by dsimp only [Base]; omega
  have h1B : 1 ≤ Base := by dsimp only [Base]; omega
  have hPL : (paramsEnc p).length ≤ Base :=
    le_trans (pairBitEnc_fst_le _ _ st0.1.1)
      (le_trans (pairBitEnc_fst_le _ _ st0.1) (le_trans (pairBitEnc_fst_le _ _ st0) hSt0L))
  have hR1mL : (natEnc (p.R1 - 1)).length ≤ (natEnc p.R1).length := natEnc_length_mono (Nat.sub_le _ _)
  have hR1_rng : (p.R1 - 1 + 1) * ((natEnc (p.R1 - 1)).length + 1) ≤ (p.R1 + 1) * ((natEnc p.R1).length + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hR1_len_le : (natEnc p.R1).length ≤ (p.R1 + 1) * ((natEnc p.R1).length + 1) :=
    le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  set TSum := ((List.range xs.length).map fun k => T_seg k + L_seg k + L_seg (k + 1) + 1).sum
  set BT := (tmThm2InitSegState M).timeOf N + (tmThm2RunS0 M).timeOf st0 +
    (tmComputeSieveParams M).timeOf N + (p.R1 + 1) * ((natEnc p.R1).length + 1) +
    TSum + L_seg 0 + L_seg xs.length + tmThm2FinishGaps.timeOf (N, stEnd.2.2) + Base
  set BS := (tmThm2InitSegState M).spaceOf N + (tmThm2RunS0 M).spaceOf st0 +
    (tmComputeSieveParams M).spaceOf N + (p.R1 + 1) * ((natEnc p.R1).length + 1) +
    S_seg_max + L_seg_max + (natEnc p.R1).length + tmThm2FinishGaps.spaceOf (N, stEnd.2.2) + Base
  have hC0_10 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hB_BT : Base ≤ BT := by dsimp only [BT]; omega
  have hB_BS : Base ≤ BS := by dsimp only [BS]; omega
  have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hC0B_BT : C0 * Base ≤ C0 * BT := Nat.mul_le_mul_left C0 hB_BT
  have hC0B_BS : C0 * Base ≤ C0 * BS := Nat.mul_le_mul_left C0 hB_BS
  -- 1. `tmThm2SegRange M`
  have hSegRng : (tmThm2SegRange M).timeOf N ≤ 10 ^ 7 * (C0 * BT) ∧ (tmThm2SegRange M).spaceOf N ≤ 10 ^ 7 * (C0 * BS) := by
    have hP_t : (fpP M).timeOf N ≤ BT := by dsimp only [fpP, BT]; omega
    have hP_s : (fpP M).spaceOf N ≤ BS := by dsimp only [fpP, BS]; omega
    have hR1_sp := hCr1 p
    have hrB : C0 * (2 * Base) = 2 * (C0 * Base) := by ring
    have hR1_b : Cr1 * ((paramsEnc p).length + 1) ≤ 2 * (C0 * Base) :=
      le_trans (Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)) (le_of_eq hrB)
    have hR1_r := th2_comp_ts (fpP M) tmSpR1 N hP_t hP_s (le_trans hR1_sp.1 hR1_b) (le_trans hR1_sp.2.1 hR1_b) hNL hPL (le_trans hR1_sp.2.2 hR1_b)
    have hC1 := th2_const_ts natEnc natEnc 1 N hNL (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
    have hP1 := th2_pair_ts _ _ N hR1_r.1 hR1_r.2 hC1.1 hC1.2 hNL (le_trans hR1_sp.2.2 hR1_b) (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
    have hSubT : tmNatSub.timeOf (p.R1, 1) ≤ 10 ^ 4 * (C0 * Base) := by
      have h0 := tmNatSub_timeOf_le (p.R1, 1); dsimp only at h0; rw [natEnc_length_one] at h0
      have := le_trans hR1_sp.2.2 hR1_b; have := Nat.le_mul_of_pos_left Base (show 1 ≤ C0 by omega); omega
    have hSubS : tmNatSub.spaceOf (p.R1, 1) ≤ 10 ^ 4 * (C0 * Base) := by
      have h0 := tmNatSub_spaceOf_le (p.R1, 1); dsimp only at h0; rw [natEnc_length_one] at h0
      have := le_trans hR1_sp.2.2 hR1_b; have := Nat.le_mul_of_pos_left Base (show 1 ≤ C0 by omega); omega
    have hR1m_r := th2_comp_ts _ tmNatSub N hP1.1 hP1.2.1 hSubT hSubS hNL hP1.2.2 (le_trans hR1mL (le_trans hR1_sp.2.2 hR1_b))
    have hRngC := hCrng (p.R1 - 1) trivial; dsimp only at hRngC
    have hRngT : tmRange.timeOf (p.R1 - 1) ≤ C0 * BT :=
      le_trans hRngC.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (le_trans hR1_rng (by dsimp only [BT]; omega)))
    have hRngS : tmRange.spaceOf (p.R1 - 1) ≤ C0 * BS :=
      le_trans hRngC.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (le_trans hR1_rng (by dsimp only [BS]; omega)))
    have hAll := th2_comp_ts _ tmRange N hR1m_r.1 hR1m_r.2 hRngT hRngS hNL (le_trans hR1mL (le_trans hR1_sp.2.2 hR1_b)) hXsL
    dsimp only [tmThm2SegRange, tmSpecCongr]
    exact ⟨le_trans hAll.1 (by linarith only [hB_BT, h1B, hBT_C0, hC0B_BT]),
      le_trans hAll.2 (by linarith only [hB_BS, h1B, hBS_C0, hC0B_BS])⟩
  -- 2. `tmThm2FastPath M`
  have hSt1 := th2_comp_ts (tmThm2InitSegState M) (tmThm2RunS0 M) N
    (show (tmThm2InitSegState M).timeOf N ≤ BT by dsimp only [BT]; omega)
    (show (tmThm2InitSegState M).spaceOf N ≤ BS by dsimp only [BS]; omega)
    (show (tmThm2RunS0 M).timeOf st0 ≤ BT by dsimp only [BT]; omega)
    (show (tmThm2RunS0 M).spaceOf st0 ≤ BS by dsimp only [BS]; omega) hNL hSt0L hSt1L
  have hFoldT : (tmListFoldl thm2SegStateEnc natEnc thm2StepSegmentFn (tmThm2StepSegment M)).timeOf (st1, xs) ≤ 10 ^ 4 * BT := by
    have h0 := tmListFoldl_timeOf_le_sum thm2SegStateEnc natEnc thm2StepSegmentFn (tmThm2StepSegment M)
      st1 xs T_seg L_seg hLs0 (fun k s a hk hs ha => by
        have ha_eq : a = k := by rw [ha]; dsimp only [xs]; exact List.getElem_range hk
        rw [ha_eq]; have h := hInv k s hk hs; exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
    have hsum_le : ((List.range xs.length).map fun k => 8 * T_seg k + 240 * L_seg k + 240 * L_seg (k + 1) + 600).sum ≤ 600 * TSum := by
      have hmul : 600 * TSum = ((List.range xs.length).map fun k => 600 * (T_seg k + L_seg k + L_seg (k + 1) + 1)).sum := by
        dsimp only [TSum]; induction (List.range xs.length) with | nil => simp | cons x ls ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
      rw [hmul]
      have hmono : ∀ (ls : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ ls, f x ≤ g x) → (ls.map f).sum ≤ (ls.map g).sum := by
        intro ls f g hfg; induction ls with | nil => exact le_rfl | cons x ls ih =>
          simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hfg x List.mem_cons_self) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
      exact hmono _ _ _ fun k _ => by omega
    dsimp only [BT] at hXsL ⊢; omega
  have hFoldS : (tmListFoldl thm2SegStateEnc natEnc thm2StepSegmentFn (tmThm2StepSegment M)).spaceOf (st1, xs) ≤ 10 ^ 4 * BS := by
    have h0 := tmListFoldl_spaceOf_le thm2SegStateEnc natEnc thm2StepSegmentFn (tmThm2StepSegment M)
      st1 xs S_seg_max L_seg_max (natEnc p.R1).length hLsm0 (fun k s a hk hs ha => by
        have ha_eq : a = k := by rw [ha]; dsimp only [xs]; exact List.getElem_range hk
        have hk_lt : k < p.R1 := by dsimp only [xs] at hk; rw [List.length_range] at hk; omega
        rw [ha_eq]; have h := hInv k s hk hs
        exact ⟨h.2.1, h.2.2.2.2.1, natEnc_length_mono hk_lt.le, h.2.2.2.2.2⟩)
    dsimp only [BS] at hXsL ⊢; omega
  have hEndT : (thm2SegStateEnc stEnd).length ≤ L_seg xs.length := by
    cases hlen : xs.length with
    | zero => dsimp only [stEnd]; rw [List.length_eq_zero_iff.mp hlen]; exact hLs0
    | succ m =>
      have hm_lt : m < xs.length := by omega
      have hlast := hInv m ((xs.take m).foldl (fun a b => thm2StepSegmentFn (a, b)) st1) hm_lt rfl
      have htake : xs = xs.take m ++ [m] := by
        have h1 := List.take_append_drop m xs
        have h2 : xs.drop m = [xs[m]'hm_lt] := by
          rw [List.drop_eq_getElem_cons hm_lt, List.drop_eq_nil_of_le (by omega)]
        have h3 : xs[m]'hm_lt = m := by dsimp only [xs]; exact List.getElem_range hm_lt
        rw [h2, h3] at h1; exact h1.symm
      dsimp only [stEnd]; conv_lhs => rw [htake, List.foldl_append]
      exact hlast.2.2.2.1
  have hEndS : (thm2SegStateEnc stEnd).length ≤ L_seg_max := by
    cases hlen : xs.length with
    | zero => dsimp only [stEnd]; rw [List.length_eq_zero_iff.mp hlen]; exact hLsm0
    | succ m =>
      have hm_lt : m < xs.length := by omega
      have hlast := hInv m ((xs.take m).foldl (fun a b => thm2StepSegmentFn (a, b)) st1) hm_lt rfl
      have htake : xs = xs.take m ++ [m] := by
        have h1 := List.take_append_drop m xs
        have h2 : xs.drop m = [xs[m]'hm_lt] := by
          rw [List.drop_eq_getElem_cons hm_lt, List.drop_eq_nil_of_le (by omega)]
        have h3 : xs[m]'hm_lt = m := by dsimp only [xs]; exact List.getElem_range hm_lt
        rw [h2, h3] at h1; exact h1.symm
      dsimp only [stEnd]; conv_lhs => rw [htake, List.foldl_append]
      exact hlast.2.2.2.2.2
  have hEnd2T : (pairBitEnc natEnc (listBitEnc natEnc) stEnd.2).length ≤ L_seg xs.length :=
    le_trans (pairBitEnc_snd_le _ _ stEnd) hEndT
  have hEnd2S : (pairBitEnc natEnc (listBitEnc natEnc) stEnd.2).length ≤ L_seg_max :=
    le_trans (pairBitEnc_snd_le _ _ stEnd) hEndS
  have hEndPoddT : (listBitEnc natEnc stEnd.2.2).length ≤ L_seg xs.length :=
    le_trans (pairBitEnc_snd_le natEnc (listBitEnc natEnc) stEnd.2) hEnd2T
  have hEndPoddS : (listBitEnc natEnc stEnd.2.2).length ≤ L_seg_max :=
    le_trans (pairBitEnc_snd_le natEnc (listBitEnc natEnc) stEnd.2) hEnd2S
  have hLsEnd_BT : L_seg xs.length ≤ BT := by dsimp only [BT]; omega
  have hLsm_BS : L_seg_max ≤ BS := by dsimp only [BS]; omega
  have hFast : (tmThm2FastPath M).timeOf N ≤ 10 ^ 10 * (C0 * BT) ∧ (tmThm2FastPath M).spaceOf N ≤ 10 ^ 10 * (C0 * BS) := by
    have hFIn := th2_pair_ts _ (tmThm2SegRange M) N hSt1.1 hSt1.2 hSegRng.1 hSegRng.2 hNL hSt1L hXsL
    have hFIn_t : _ ≤ 5 * 10 ^ 7 * (C0 * BT) := le_trans hFIn.1 (by linarith only [hB_BT, h1B, hBT_C0, hC0B_BT])
    have hFIn_s : _ ≤ 3 * 10 ^ 7 * (C0 * BS) := le_trans hFIn.2.1 (by linarith only [hB_BS, h1B, hBS_C0, hC0B_BS])
    have hFIn_l : _ ≤ 5 * Base := le_trans hFIn.2.2 (by omega)
    have hEnd_t := (th2_comp_ts _ (tmListFoldl thm2SegStateEnc natEnc thm2StepSegmentFn (tmThm2StepSegment M)) N
      hFIn_t hFIn_s hFoldT hFoldS hNL hFIn_l hEndT).1
    have hEnd_s := (th2_comp_ts _ (tmListFoldl thm2SegStateEnc natEnc thm2StepSegmentFn (tmThm2StepSegment M)) N
      hFIn_t hFIn_s hFoldT hFoldS hNL hFIn_l hEndS).2
    have hE2_t := (th2_comp_ts _ (TM2Spec.snd _ _) N hEnd_t hEnd_s
      (th2_snd_ts _ _ stEnd hEndT).1 (th2_snd_ts _ _ stEnd hEndS).2 hNL hEndT hEnd2T).1
    have hE2_s := (th2_comp_ts _ (TM2Spec.snd _ _) N hEnd_t hEnd_s
      (th2_snd_ts _ _ stEnd hEndT).1 (th2_snd_ts _ _ stEnd hEndS).2 hNL hEndS hEnd2S).2
    have hEP_t := (th2_comp_ts _ (TM2Spec.snd _ _) N hE2_t hE2_s
      (th2_snd_ts _ _ stEnd.2 hEnd2T).1 (th2_snd_ts _ _ stEnd.2 hEnd2S).2 hNL hEnd2T hEndPoddT).1
    have hEP_s := (th2_comp_ts _ (TM2Spec.snd _ _) N hE2_t hE2_s
      (th2_snd_ts _ _ stEnd.2 hEnd2T).1 (th2_snd_ts _ _ stEnd.2 hEnd2S).2 hNL hEnd2S hEndPoddS).2
    have hId_t : (TM2Spec.id natEnc).timeOf N ≤ 4 * Base + 10 := by rw [tm2Spec_id_timeOf]; omega
    have hId_s : (TM2Spec.id natEnc).spaceOf N ≤ 4 * Base + 10 := by rw [tm2Spec_id_spaceOf]; omega
    have hNP_t := (th2_pair_ts (TM2Spec.id natEnc) _ N hId_t hId_s hEP_t hEP_s hNL hNL hEndPoddT).1
    have hNP_s := (th2_pair_ts (TM2Spec.id natEnc) _ N hId_t hId_s hEP_t hEP_s hNL hNL hEndPoddS).2.1
    have hNP_lT := (th2_pair_ts (TM2Spec.id natEnc) _ N hId_t hId_s hEP_t hEP_s hNL hNL hEndPoddT).2.2
    have hNP_lS := (th2_pair_ts (TM2Spec.id natEnc) _ N hId_t hId_s hEP_t hEP_s hNL hNL hEndPoddS).2.2
    have hFinOutL : (listBitEnc natEnc (thm2FastPathFn N)).length ≤ Base := by
      rw [thm2FastPathFn_correct hN]; exact hOutL
    have hAll_t := (th2_comp_ts _ tmThm2FinishGaps N hNP_t hNP_s
      (show tmThm2FinishGaps.timeOf (N, stEnd.2.2) ≤ BT by dsimp only [BT]; omega)
      (show tmThm2FinishGaps.spaceOf (N, stEnd.2.2) ≤ BS by dsimp only [BS]; omega) hNL hNP_lT hFinOutL).1
    have hAll_s := (th2_comp_ts _ tmThm2FinishGaps N hNP_t hNP_s
      (show tmThm2FinishGaps.timeOf (N, stEnd.2.2) ≤ BT by dsimp only [BT]; omega)
      (show tmThm2FinishGaps.spaceOf (N, stEnd.2.2) ≤ BS by dsimp only [BS]; omega) hNL hNP_lS hFinOutL).2
    dsimp only [tmThm2FastPath, tmSpecCongr]
    exact ⟨le_trans hAll_t (by linarith only [hB_BT, hLsEnd_BT, h1B, hBT_C0, hC0B_BT]),
      le_trans hAll_s (by linarith only [hB_BS, hLsm_BS, h1B, hBS_C0, hC0B_BS])⟩
  -- 3. Conditional wrapper `tmTheorem2Gaps M` (`thm2ThresholdN0 ≤ N` takes the true branch!)
  have hGuard : tmThm2CondGuard.timeOf N ≤ 10 ^ 5 * Base ∧ tmThm2CondGuard.spaceOf N ≤ 10 ^ 5 * Base := by
    have hC := th2_const_ts natEnc natEnc thm2ThresholdN0 N hNL hThrL
    have hId_t : (TM2Spec.id natEnc).timeOf N ≤ 4 * Base + 10 := by rw [tm2Spec_id_timeOf]; omega
    have hId_s : (TM2Spec.id natEnc).spaceOf N ≤ 4 * Base + 10 := by rw [tm2Spec_id_spaceOf]; omega
    have hP := th2_pair_ts _ (TM2Spec.id natEnc) N hC.1 hC.2 hId_t hId_s hNL hThrL hNL
    have hLeT : tmNatLe.timeOf (thm2ThresholdN0, N) ≤ 10 ^ 4 * Base := by
      have h0 := tmNatLe_timeOf_le (thm2ThresholdN0, N); dsimp only at h0; omega
    have hLeS : tmNatLe.spaceOf (thm2ThresholdN0, N) ≤ 10 ^ 4 * Base := by
      have h0 := tmNatLe_spaceOf_le (thm2ThresholdN0, N); dsimp only at h0; omega
    have hc := th2_comp_ts _ tmNatLe N hP.1 hP.2.1 hLeT hLeS hNL hP.2.2
      (show (boolBitEnc (decide (thm2ThresholdN0 ≤ N))).length ≤ 1 by simp [boolBitEnc])
    dsimp only [tmThm2CondGuard, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hCondT := tm2Spec_cond_timeOf tmThm2CondGuard (tmThm2FastPath M) tmThm2Fallback N
  have hCondS := tm2Spec_cond_spaceOf_le tmThm2CondGuard (tmThm2FastPath M) tmThm2Fallback N
  have hdec : decide (thm2ThresholdN0 ≤ N) = true := decide_eq_true hN
  simp only [hdec, ↓reduceIte] at hCondT hCondS
  have hFinOutL : (listBitEnc natEnc (thm2FastPathFn N)).length ≤ Base := by
    rw [thm2FastPathFn_correct hN]; exact hOutL
  have hAT : 10 ^ 13 * C0 * BT = 10 ^ 13 * (C0 * BT) := by ring
  have hAS : 10 ^ 13 * C0 * BS = 10 ^ 13 * (C0 * BS) := by ring
  dsimp only [tmTheorem2Gaps, tmSpecCongr]
  refine ⟨?_, ?_⟩
  · rw [hCondT]; linarith only [hGuard.1, hFast.1, hNL, hFinOutL, hB_BT, h1B, hBT_C0, hC0B_BT, hAT]
  · linarith only [hCondS, hGuard.2, hFast.2, hNL, hFinOutL, hB_BS, h1B, hBS_C0, hC0B_BS, hAS]

attribute [irreducible] tmThm2FastPath tmTheorem2Gaps

end PrimeFinTM2.TM2.Main
