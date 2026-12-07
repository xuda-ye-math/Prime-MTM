import PrimeFinTM2.PrimeCounting.IntegerLogApproximant

/-!
# Polynomial `H(Z)` by Binary Search (`buildH`, `tmBuildH`)

The coefficient list `buildH` of the polynomial `H(Z)` of Eq. (5.5) of `Paper/main.tex`, computed
with the binary search `kMaxBin`, and the `FinTM2` machines `tmKMax` and `tmBuildH`.
-/

open Finset BigOperators Turing Computability StateTransition PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.PrimeCounting

section BuildHSection

/-! ### Pure Binary Search `kMaxBin` and Polynomial `buildH` -/

/-- Exact binary-search termination measure `d ↦ if d = 0 then 0 else Nat.log 2 d + 1`. -/
def binMeasure (d : ℕ) : ℕ :=
  if d = 0 then 0 else Nat.log 2 d + 1

lemma binMeasure_zero : binMeasure 0 = 0 := rfl

lemma binMeasure_mono {a b : ℕ} (h : a ≤ b) : binMeasure a ≤ binMeasure b := by
  unfold binMeasure
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]
    exact Nat.add_le_add_right (Nat.log_mono_right h) 1

lemma binMeasure_le_natEnc_length (d : ℕ) : binMeasure d ≤ (natEnc d).length := by
  unfold binMeasure
  by_cases hd : d = 0
  · subst hd; simp [natEnc_length_zero]
  · simp only [hd, ↓reduceIte]
    have hpos : 0 < (natEnc d).length := natEnc_length_pos_iff.mpr hd
    have hlog := natLog2_eq_natEnc_length_sub_one d
    omega

lemma binMeasure_div2_lt {d : ℕ} (hd : 0 < d) : binMeasure (d / 2) < binMeasure d := by
  unfold binMeasure
  have hd0 : d ≠ 0 := by omega
  simp only [hd0, ↓reduceIte]
  by_cases h1 : d = 1
  · subst h1; simp
  · have hdiv0 : d / 2 ≠ 0 := by omega
    simp only [hdiv0, ↓reduceIte]
    have hlog : Nat.log 2 (d / 2) + 1 = Nat.log 2 d := by
      rw [Nat.log_div_base]
      have hge1 : 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by omega) (by omega)
      omega
    omega

/-- Binary search for `max {k ∈ [lo, hi] : logApprox L T k ≤ v}`. -/
def kMaxBinAux (L T v lo hi : ℕ) : ℕ :=
  if h : hi ≤ lo then lo
  else
    let mid := (lo + hi + 1) / 2
    if logApprox L T mid ≤ v then kMaxBinAux L T v mid hi
    else kMaxBinAux L T v lo (mid - 1)
termination_by hi - lo
decreasing_by all_goals omega

/-- Largest `k ≤ n` with `logApprox L T k ≤ v` (returns `0` when `n = 0`). -/
def kMaxBin (L T n v : ℕ) : ℕ :=
  kMaxBinAux L T v 0 n

private lemma kMaxBinAux_spec (L T n v : ℕ) :
    ∀ (d lo hi : ℕ), hi - lo = d → lo ≤ hi → hi ≤ n →
      logApprox L T lo ≤ v →
      (∀ k, hi < k → k ≤ n → v < logApprox L T k) →
      let r := kMaxBinAux L T v lo hi
      lo ≤ r ∧ r ≤ hi ∧ logApprox L T r ≤ v ∧
      (∀ k, k ≤ n → (logApprox L T k ≤ v ↔ k ≤ r)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro lo hi hd hle hhin hlo hhi
    rw [kMaxBinAux]
    by_cases hdone : hi ≤ lo
    · simp only [hdone, ↓reduceDIte]
      have heq : lo = hi := by omega
      subst heq
      refine ⟨le_rfl, le_rfl, hlo, fun k hkn => ⟨fun hk => ?_, fun hk => le_trans (logApprox_mono L T hk) hlo⟩⟩
      by_contra hgt
      have := hhi k (by omega) hkn
      omega
    · simp only [hdone, ↓reduceDIte]
      set mid := (lo + hi + 1) / 2
      have hmid_gt : lo < mid := by omega
      have hmid_le : mid ≤ hi := by omega
      split_ifs with hmid
      · have hsub : hi - mid < d := by omega
        rcases ih (hi - mid) hsub mid hi rfl hmid_le hhin hmid hhi with ⟨h1, h2, h3, h4⟩
        exact ⟨by omega, h2, h3, h4⟩
      · have hsub : (mid - 1) - lo < d := by omega
        have hhi' : ∀ k, mid - 1 < k → k ≤ n → v < logApprox L T k := fun k hk _ =>
          lt_of_lt_of_le (by omega) (logApprox_mono L T (by omega : mid ≤ k))
        rcases ih ((mid - 1) - lo) hsub lo (mid - 1) rfl (by omega) (by omega) hlo hhi' with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, by omega, h3, h4⟩

lemma kMaxBin_spec (L T n v : ℕ) :
    kMaxBin L T n v ≤ n ∧
    logApprox L T (kMaxBin L T n v) ≤ v ∧
    ∀ k, k ≤ n → (logApprox L T k ≤ v ↔ k ≤ kMaxBin L T n v) := by
  have h := kMaxBinAux_spec L T n v n 0 n (by omega) (by omega) le_rfl
    (by rw [logApprox_zero]; omega) (fun k hk hkn => by omega)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

lemma kMaxBin_le (L T n v : ℕ) : kMaxBin L T n v ≤ n := (kMaxBin_spec L T n v).1

lemma kMaxBin_mono (L T n : ℕ) {v₁ v₂ : ℕ} (hv : v₁ ≤ v₂) :
    kMaxBin L T n v₁ ≤ kMaxBin L T n v₂ := by
  rcases kMaxBin_spec L T n v₁ with ⟨hle1, hf1, _⟩
  rcases kMaxBin_spec L T n v₂ with ⟨_, _, hiff2⟩
  exact (hiff2 (kMaxBin L T n v₁) hle1).mp (le_trans hf1 hv)

/-- Coefficient list of `H(Z) = ∑_{k=1}^n Z^{logApprox L T k}` of length `logApprox L T n + 1`. -/
def buildH (L T n : ℕ) : List ℕ :=
  (List.range (logApprox L T n + 1)).map (fun v =>
    if v = 0 then kMaxBin L T n 0 else kMaxBin L T n v - kMaxBin L T n (v - 1))

lemma buildH_length (L T n : ℕ) : (buildH L T n).length = logApprox L T n + 1 := by
  simp [buildH]

lemma buildH_mem_le {L T n c : ℕ} (hc : c ∈ buildH L T n) : c ≤ n := by
  simp only [buildH, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨v, _, rfl⟩
  split_ifs
  · exact kMaxBin_le L T n 0
  · exact le_trans (Nat.sub_le _ _) (kMaxBin_le L T n v)

lemma buildH_getD (L T n v : ℕ) :
    (buildH L T n).getD v 0 = ((Finset.Icc 1 n).filter (fun k => logApprox L T k = v)).card := by
  by_cases hv : v < logApprox L T n + 1
  · have hlen : v < (buildH L T n).length := by rw [buildH_length]; exact hv
    rw [List.getD_eq_getElem _ _ hlen]
    simp only [buildH, List.getElem_map, List.getElem_range]
    by_cases hv0 : v = 0
    · subst hv0
      simp only [↓reduceIte]
      have hset : (Finset.Icc 1 n).filter (fun k => logApprox L T k = 0) =
          Finset.Icc 1 (kMaxBin L T n 0) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hle0 := kMaxBin_le L T n 0
        constructor
        · rintro ⟨⟨hk1, hkn⟩, hfk⟩
          exact ⟨hk1, ((kMaxBin_spec L T n 0).2.2 k hkn).mp (by omega)⟩
        · rintro ⟨hk1, hkr⟩
          have hkn : k ≤ n := le_trans hkr hle0
          have hle := ((kMaxBin_spec L T n 0).2.2 k hkn).mpr hkr
          exact ⟨⟨hk1, hkn⟩, by omega⟩
      rw [hset, Nat.card_Icc]; omega
    · simp only [hv0, ↓reduceIte]
      have hset : (Finset.Icc 1 n).filter (fun k => logApprox L T k = v) =
          Finset.Icc (kMaxBin L T n (v - 1) + 1) (kMaxBin L T n v) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hle_v := kMaxBin_le L T n v
        have hmono := kMaxBin_mono L T n (show v - 1 ≤ v by omega)
        constructor
        · rintro ⟨⟨hk1, hkn⟩, hfk⟩
          have hle_r := ((kMaxBin_spec L T n v).2.2 k hkn).mp (by omega)
          have hgt_p : ¬ k ≤ kMaxBin L T n (v - 1) := by
            intro hle_p
            have := ((kMaxBin_spec L T n (v - 1)).2.2 k hkn).mpr hle_p
            omega
          omega
        · rintro ⟨hgt_p, hle_r⟩
          have hkn : k ≤ n := le_trans hle_r hle_v
          have hle_f := ((kMaxBin_spec L T n v).2.2 k hkn).mpr hle_r
          have hgt_f : ¬ logApprox L T k ≤ v - 1 := by
            intro hf_p
            have := ((kMaxBin_spec L T n (v - 1)).2.2 k hkn).mp hf_p
            omega
          exact ⟨⟨by omega, hkn⟩, by omega⟩
      rw [hset, Nat.card_Icc]
      have hmono := kMaxBin_mono L T n (show v - 1 ≤ v by omega)
      omega
  · have hlen : (buildH L T n).length ≤ v := by rw [buildH_length]; omega
    rw [List.getD_eq_default _ _ hlen]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hfk := logApprox_mono L T hkn
    omega

/-! ### FinTM2 Compilation of `kMaxBin` (`tmKMax`) -/

/-- State of binary search loop: `((L, (T, v)), (lo, hi))`. -/
private abbrev KMaxSt := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)
private abbrev kMaxStEnc : KMaxSt → List Bool := pairBitEnc nat3Enc nat2Enc

private lemma kMaxStEnc_length (s : KMaxSt) :
    (kMaxStEnc s).length =
      4 * (natEnc s.1.1).length + 4 * (natEnc s.1.2.1).length +
      2 * (natEnc s.1.2.2).length + 2 * (natEnc s.2.1).length +
      (natEnc s.2.2).length + 12 := by
  simp only [kMaxStEnc, pairBitEnc_length]; omega

private def kMaxStepFn (s : KMaxSt) : KMaxSt ⊕ ℕ :=
  if decide (s.2.2 ≤ s.2.1) then Sum.inr s.2.1
  else
    let mid := (s.2.1 + s.2.2 + 1) / 2
    if decide (logApprox s.1.1 s.1.2.1 mid ≤ s.1.2.2) then
      Sum.inl (s.1, (mid, s.2.2))
    else
      Sum.inl (s.1, (s.2.1, mid - 1))

private noncomputable def tmKMaxMid :
    TM2Spec kMaxStEnc natEnc (fun s => (s.2.1 + s.2.2 + 1) / 2) :=
  let mSum := TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) tmNatAdd
  let mSum1 := TM2Spec.comp (TM2Spec.pair mSum (TM2Spec.const kMaxStEnc natEnc 1)) tmNatAdd
  let mRaw := TM2Spec.comp mSum1 tmNatShiftR1
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmKMaxMid_cost (s : KMaxSt) :
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.1.2.2).length + 1
    tmKMaxMid.timeOf s ≤ 12000 * (W + Lv) ∧
    tmKMaxMid.spaceOf s ≤ 400 * (W + Lv) := by
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.1.2.2).length + 1
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hInL : (kMaxStEnc s).length ≤ 14 * (W + Lv) := by
    rw [kMaxStEnc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hInL' : (pairBitEnc nat3Enc nat2Enc s).length ≤ 14 * (W + Lv) := hInL
  have hSumL : (natEnc (s.2.1 + s.2.2)).length ≤ W + 1 :=
    le_trans (natEnc_length_add_le _ _) (by dsimp only [W]; omega)
  have hSum1L : (natEnc (s.2.1 + s.2.2 + 1)).length ≤ W + 2 :=
    le_trans (natEnc_length_succ_le _) (by omega)
  have hMidL : (natEnc ((s.2.1 + s.2.2 + 1) / 2)).length ≤ W + 2 :=
    le_trans (natEnc_length_div_le _ 2) hSum1L
  have hSndT : (TM2Spec.snd nat3Enc nat2Enc).timeOf s ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hSndS : (TM2Spec.snd nat3Enc nat2Enc).spaceOf s ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hConst1T : (TM2Spec.const kMaxStEnc natEnc 1).timeOf s ≤ 80 * (W + Lv) := by
    simp only [tm2Spec_const_timeOf]; omega
  have hConst1S : (TM2Spec.const kMaxStEnc natEnc 1).spaceOf s ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_const_spaceOf]; omega
  dsimp only [tmKMaxMid, TM2Spec.weaken]
  constructor
  · have hSumT : (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) tmNatAdd).timeOf s ≤ 600 * (W + Lv) := by
      refine le_trans (comp_t _ tmNatAdd s hSndT (tmNatAdd_timeOf_le s.2) (l := 20 * (W + Lv)) ?_) ?_
      · rw [nat2Enc_length]; dsimp only [W, Lv] at hInL' hSumL ⊢; omega
      · dsimp only [W, Lv]; omega
    have hPairT : (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) tmNatAdd)
        (TM2Spec.const kMaxStEnc natEnc 1)).timeOf s ≤ 1800 * (W + Lv) := by
      refine le_trans (pair_t _ _ s hSumT hConst1T (l := 20 * (W + Lv)) ?_) (by omega)
      rw [h1L]; omega
    have hAdd1T : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) tmNatAdd)
        (TM2Spec.const kMaxStEnc natEnc 1)) tmNatAdd).timeOf s ≤ 5000 * (W + Lv) := by
      refine le_trans (comp_t _ tmNatAdd s hPairT (tmNatAdd_timeOf_le (s.2.1 + s.2.2, 1)) (l := 20 * (W + Lv)) ?_) ?_
      · rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega
      · dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega
    have hShT := comp_t _ tmNatShiftR1 s hAdd1T (tmNatShiftR1_timeOf_le (s.2.1 + s.2.2 + 1)) (l := 20 * (W + Lv))
      (by dsimp only [Prod.fst, Prod.snd]; omega)
    exact le_trans hShT (by omega)
  · have hSumS := comp_s_flat _ tmNatAdd s hSndS (tmNatAdd_spaceOf_le s.2)
      (l := 20 * (W + Lv)) (s := 80 * (W + Lv))
      (by rw [nat2Enc_length]; dsimp only [W, Lv] at hInL' hSumL ⊢; omega)
      (by omega) (by dsimp only [W, Lv]; omega)
    have hPairS := pair_s_flat _ (TM2Spec.const kMaxStEnc natEnc 1) s hSumS hConst1S
      (l := 20 * (W + Lv)) (s := 180 * (W + Lv))
      (by rw [h1L]; omega) (by omega) (by omega)
    have hAdd1S := comp_s_flat _ tmNatAdd s hPairS (tmNatAdd_spaceOf_le (s.2.1 + s.2.2, 1))
      (l := 20 * (W + Lv)) (s := 240 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    exact comp_s_flat _ tmNatShiftR1 s hAdd1S (tmNatShiftR1_spaceOf_le (s.2.1 + s.2.2 + 1))
      (l := 20 * (W + Lv)) (s := 400 * (W + Lv)) (by omega) (by omega) (by omega)

attribute [irreducible] tmKMaxMid

private noncomputable def tmKMaxCondLe :
    TM2Spec kMaxStEnc boolBitEnc (fun s => decide (s.2.2 ≤ s.2.1)) :=
  let mSwap := TM2Spec.pair
    (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc))
    (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc))
  let mRaw := TM2Spec.comp mSwap tmNatLe
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmKMaxCondLe_cost (s : KMaxSt) :
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.1.2.2).length + 1
    tmKMaxCondLe.timeOf s ≤ 8000 * (W + Lv) ∧
    tmKMaxCondLe.spaceOf s ≤ 300 * (W + Lv) := by
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.1.2.2).length + 1
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hLoL : (natEnc s.2.1).length ≤ W := by dsimp only [W]; omega
  have hHiL : (natEnc s.2.2).length ≤ W := by dsimp only [W]; omega
  have hInL : (kMaxStEnc s).length ≤ 14 * (W + Lv) := by
    rw [kMaxStEnc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hInL' : (pairBitEnc nat3Enc nat2Enc s).length ≤ 14 * (W + Lv) := hInL
  have hS2L' : (pairBitEnc natEnc natEnc s.2).length ≤ 4 * (W + Lv) := by
    rw [pairBitEnc_length natEnc natEnc]; omega
  have hS2L : (nat2Enc s.2).length ≤ 4 * (W + Lv) := hS2L'
  have hSndT : (TM2Spec.snd nat3Enc nat2Enc).timeOf s ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hSndS : (TM2Spec.snd nat3Enc nat2Enc).spaceOf s ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hHi0T : (TM2Spec.snd natEnc natEnc).timeOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf]; omega
  have hLo0T : (TM2Spec.fst natEnc natEnc).timeOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf]; omega
  have hHi0S : (TM2Spec.snd natEnc natEnc).spaceOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf]; omega
  have hLo0S : (TM2Spec.fst natEnc natEnc).spaceOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf]; omega
  dsimp only [tmKMaxCondLe, TM2Spec.weaken]
  constructor
  · have hHiT : (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf s ≤ 600 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc) s hSndT hHi0T (l := 20 * (W + Lv)) (by omega)) (by omega)
    have hLoT : (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf s ≤ 600 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc) s hSndT hLo0T (l := 20 * (W + Lv)) (by omega)) (by omega)
    have hSwT := pair_t _ _ s hHiT hLoT (l := 20 * (W + Lv)) (by omega)
    refine le_trans (comp_t _ tmNatLe s hSwT (tmNatLe_timeOf_le (s.2.2, s.2.1)) (l := 20 * (W + Lv)) ?_) ?_
    · rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]
      simp only [boolBitEnc, List.length_singleton]; omega
    · dsimp only [Prod.fst, Prod.snd]; omega
  · have hHiS := comp_s_flat (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc) s hSndS hHi0S
      (l := 20 * (W + Lv)) (s := 80 * (W + Lv)) (by omega) (by omega) (by omega)
    have hLoS := comp_s_flat (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc) s hSndS hLo0S
      (l := 20 * (W + Lv)) (s := 80 * (W + Lv)) (by omega) (by omega) (by omega)
    have hSwS := pair_s_flat _ _ s hHiS hLoS (l := 20 * (W + Lv)) (s := 180 * (W + Lv)) (by omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatLe s hSwS (tmNatLe_spaceOf_le (s.2.2, s.2.1))
      (l := 20 * (W + Lv)) (s := 300 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]
          simp only [boolBitEnc, List.length_singleton]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)

attribute [irreducible] tmKMaxCondLe

private noncomputable def tmKMaxLogLe (M : MulSpec) :
    TM2Spec kMaxStEnc boolBitEnc
      (fun s => decide (logApprox s.1.1 s.1.2.1 ((s.2.1 + s.2.2 + 1) / 2) ≤ s.1.2.2)) :=
  let mL := TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.fst natEnc nat2Enc)
  let mT := TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc)
    (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc))
  let mV := TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc)
    (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc))
  let mLog := TM2Spec.comp (TM2Spec.pair mL (TM2Spec.pair mT tmKMaxMid)) (tmLogApprox M)
  let mRaw := TM2Spec.comp (TM2Spec.pair mLog mV) tmNatLe
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmKMaxLogLe_cost (M : MulSpec) (s : KMaxSt) (hle : s.2.1 ≤ s.2.2) :
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.1.2.2).length + 1
    (tmKMaxLogLe M).timeOf s ≤
      10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 600000 * (W + Lv) ∧
    (tmKMaxLogLe M).spaceOf s ≤
      12000 * mulSpace M (10 * W + 60) + 12 * 10 ^ 9 * W ^ 2 + 2000 * (W + Lv) := by
  set L := s.1.1; set T := s.1.2.1; set v := s.1.2.2; set lo := s.2.1; set hi := s.2.2
  set W := max L (max (natEnc T).length (max (natEnc lo).length (natEnc hi).length)) + 1
  set Lv := (natEnc v).length + 1
  set mid := (lo + hi + 1) / 2
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hL1 : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hTL : (natEnc T).length ≤ W := by dsimp only [W]; omega
  have hVL : (natEnc v).length ≤ Lv := by dsimp only [Lv]; omega
  have hLoL : (natEnc lo).length ≤ W := by dsimp only [W]; omega
  have hHiL : (natEnc hi).length ≤ W := by dsimp only [W]; omega
  have hMid_le : mid ≤ hi := by dsimp only [mid, lo, hi] at hle ⊢; omega
  have hMidL : (natEnc mid).length ≤ (natEnc hi).length := natEnc_length_mono hMid_le
  have hMidLW : (natEnc mid).length ≤ W := le_trans hMidL hHiL
  have hWlog : max L (max (natEnc T).length (natEnc mid).length) + 1 ≤ W := by dsimp only [W]; omega
  have hLogLe : logApprox L T mid ≤ T * (Nat.log 2 mid + 1) := logApprox_le_T_mul_log2_succ L T mid
  have hLogL : (natEnc (logApprox L T mid)).length ≤ 2 * W := by
    have h1 := natEnc_length_mono hLogLe
    have h2 := natEnc_length_mul_le T (Nat.log 2 mid + 1)
    have h3 : Nat.log 2 mid ≤ (natEnc mid).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 mid + 1)).length ≤ (natEnc mid).length + 1 :=
      le_trans (natEnc_length_le_self _) (by omega)
    omega
  have hInL : (kMaxStEnc s).length ≤ 14 * (W + Lv) := by
    rw [kMaxStEnc_length]; dsimp only [L, T, v, lo, hi] at hL1 hTL hVL hLoL hHiL; omega
  have hInL' : (pairBitEnc nat3Enc nat2Enc s).length ≤ 14 * (W + Lv) := hInL
  have hN3L : (nat3Enc s.1).length ≤ 10 * (W + Lv) := by
    rw [nat3Enc_length]; dsimp only [L, T, v] at hL1 hTL hVL; omega
  have hN3L' : (pairBitEnc natEnc nat2Enc s.1).length ≤ 10 * (W + Lv) := hN3L
  have hN2L : (nat2Enc s.1.2).length ≤ 4 * (W + Lv) := by
    rw [nat2Enc_length]; dsimp only [T, v] at hTL hVL; omega
  have hN2L' : (pairBitEnc natEnc natEnc s.1.2).length ≤ 4 * (W + Lv) := hN2L
  have hFstT : (TM2Spec.fst nat3Enc nat2Enc).timeOf s ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf, nat3Enc_length, nat2Enc_length]; dsimp only [L, T, v, lo, hi] at hL1 hTL hVL hLoL hHiL; omega
  have hFstS : (TM2Spec.fst nat3Enc nat2Enc).spaceOf s ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf, nat3Enc_length, nat2Enc_length]; dsimp only [L, T, v, lo, hi] at hL1 hTL hVL hLoL hHiL; omega
  have hSnd3T : (TM2Spec.snd natEnc nat2Enc).timeOf s.1 ≤ 40 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf, nat2Enc_length]; dsimp only [L, T, v] at hL1 hTL hVL; omega
  have hSnd3S : (TM2Spec.snd natEnc nat2Enc).spaceOf s.1 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length]; dsimp only [L, T, v] at hL1 hTL hVL; omega
  have hFst3T : (TM2Spec.fst natEnc nat2Enc).timeOf s.1 ≤ 40 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf, nat2Enc_length]; dsimp only [L, T, v] at hL1 hTL hVL; omega
  have hFst3S : (TM2Spec.fst natEnc nat2Enc).spaceOf s.1 ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf, nat2Enc_length]; dsimp only [L, T, v] at hL1 hTL hVL; omega
  have hFst2T : (TM2Spec.fst natEnc natEnc).timeOf s.1.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf]; dsimp only [T, v] at hTL hVL; omega
  have hFst2S : (TM2Spec.fst natEnc natEnc).spaceOf s.1.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf]; dsimp only [T, v] at hTL hVL; omega
  have hSnd2T : (TM2Spec.snd natEnc natEnc).timeOf s.1.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf]; dsimp only [T, v] at hTL hVL; omega
  have hSnd2S : (TM2Spec.snd natEnc natEnc).spaceOf s.1.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf]; dsimp only [T, v] at hTL hVL; omega
  have hLog_t_raw : (tmLogApprox M).timeOf (L, (T, mid)) ≤ 10 ^ 23 * W ^ 2 * (M0 + W ^ 2) := by
    have ht := tmLogApprox_timeOf_le M (L, (T, mid))
    dsimp only at ht
    set W1 := max L (max (natEnc T).length (natEnc mid).length) + 1
    have hW1_le : W1 ≤ W := hWlog
    have hsq : W1 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hW1_le 2
    have hmul : mulTimeBound M (10 * W1 + 60) ≤ M0 := mulTimeBound_mono M (by omega)
    have hprod : W1 ^ 2 * (mulTimeBound M (10 * W1 + 60) + W1 ^ 2) ≤ W ^ 2 * (M0 + W ^ 2) :=
      Nat.mul_le_mul hsq (by omega)
    have hr1 : 10 ^ 23 * W1 ^ 2 * (mulTimeBound M (10 * W1 + 60) + W1 ^ 2) =
        10 ^ 23 * (W1 ^ 2 * (mulTimeBound M (10 * W1 + 60) + W1 ^ 2)) := by ring
    have hr2 : 10 ^ 23 * W ^ 2 * (M0 + W ^ 2) = 10 ^ 23 * (W ^ 2 * (M0 + W ^ 2)) := by ring
    rw [hr1] at ht; rw [hr2]
    exact le_trans ht (Nat.mul_le_mul_left _ hprod)
  have hLog_s_raw : (tmLogApprox M).spaceOf (L, (T, mid)) ≤ 10000 * MS + 10 ^ 10 * W ^ 2 := by
    have hs := tmLogApprox_spaceOf_le M (L, (T, mid))
    dsimp only at hs
    set W1 := max L (max (natEnc T).length (natEnc mid).length) + 1
    have hW1_le : W1 ≤ W := hWlog
    have hsq : W1 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hW1_le 2
    have hms : mulSpace M (10 * W1 + 60) ≤ MS := mulSpace_mono M (by omega)
    exact le_trans hs (by nlinarith only [hsq, hms])
  have hMidCost := tmKMaxMid_cost s
  have hMidT : tmKMaxMid.timeOf s ≤ 12000 * (W + Lv) := hMidCost.1
  have hMidS : tmKMaxMid.spaceOf s ≤ 400 * (W + Lv) := hMidCost.2
  dsimp only [L, T, v, lo, hi, mid] at hL1 hTL hVL hLoL hHiL hMidLW hLogL
  dsimp only [tmKMaxLogLe, TM2Spec.weaken]
  constructor
  · have hLT : (TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.fst natEnc nat2Enc)).timeOf s ≤ 700 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.fst natEnc nat2Enc) s hFstT hFst3T (l := 25 * (W + Lv)) (by omega)) (by omega)
    have hTVt1 : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf s.1 ≤ 500 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) s.1 hSnd3T hFst2T (l := 16 * (W + Lv)) (by omega)) (by omega)
    have hTT : (TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc)
        (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc))).timeOf s ≤ 1700 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.fst nat3Enc nat2Enc) _ s hFstT hTVt1 (l := 25 * (W + Lv)) (by omega)) (by omega)
    have hVVt1 : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf s.1 ≤ 500 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) s.1 hSnd3T hSnd2T (l := 16 * (W + Lv)) (by omega)) (by omega)
    have hVT : (TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc)
        (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc))).timeOf s ≤ 1700 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.fst nat3Enc nat2Enc) _ s hFstT hVVt1 (l := 25 * (W + Lv)) (by omega)) (by omega)
    have hTMt : (TM2Spec.pair _ tmKMaxMid).timeOf s ≤ 30000 * (W + Lv) :=
      le_trans (pair_t _ tmKMaxMid s hTT hMidT (l := 20 * (W + Lv)) (by omega)) (by omega)
    have hLTMt : (TM2Spec.pair _ _).timeOf s ≤ 65000 * (W + Lv) :=
      le_trans (pair_t _ _ s hLT hTMt (l := 22 * (W + Lv))
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)) (by omega)
    have hLogT := comp_t _ (tmLogApprox M) s hLTMt hLog_t_raw (l := 28 * (W + Lv))
      (by rw [pairBitEnc_length natEnc nat2Enc, pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
    have hPVt := pair_t _ _ s hLogT hVT (l := 22 * (W + Lv)) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hFinal := comp_t _ tmNatLe s hPVt (tmNatLe_timeOf_le (logApprox L T mid, v)) (l := 24 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]
          simp only [boolBitEnc, List.length_singleton]; omega)
    have hr1 : 10 ^ 23 * W ^ 2 * (M0 + W ^ 2) = 10 ^ 23 * (W ^ 2 * (M0 + W ^ 2)) := by ring
    have hr2 : 10 ^ 24 * W ^ 2 * (M0 + W ^ 2) = 10 ^ 24 * (W ^ 2 * (M0 + W ^ 2)) := by ring
    rw [hr1] at hFinal; rw [hr2]
    exact le_trans hFinal (by dsimp only [Prod.fst, Prod.snd, L, T, v, lo, hi, mid]; omega)
  · have hLS := comp_s_flat (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.fst natEnc nat2Enc) s hFstS hFst3S (l := 25 * (W + Lv)) (s := 100 * (W + Lv))
      (by omega) (by omega) (by omega)
    have hTVs1 := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) s.1 hSnd3S hFst2S (l := 16 * (W + Lv)) (s := 60 * (W + Lv))
      (by omega) (by omega) (by omega)
    have hTS := comp_s_flat (TM2Spec.fst nat3Enc nat2Enc) _ s hFstS hTVs1 (l := 25 * (W + Lv)) (s := 120 * (W + Lv))
      (by omega) (by omega) (by omega)
    have hVVs1 := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) s.1 hSnd3S hSnd2S (l := 16 * (W + Lv)) (s := 60 * (W + Lv))
      (by omega) (by omega) (by omega)
    have hVS := comp_s_flat (TM2Spec.fst nat3Enc nat2Enc) _ s hFstS hVVs1 (l := 25 * (W + Lv)) (s := 120 * (W + Lv))
      (by omega) (by omega) (by omega)
    have hTMs := pair_s_flat _ tmKMaxMid s hTS hMidS (l := 20 * (W + Lv)) (s := 520 * (W + Lv))
      (by omega) (by omega) (by omega)
    have hLTMs := pair_s_flat _ _ s hLS hTMs (l := 22 * (W + Lv)) (s := 650 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hLogS := comp_s_flat _ (tmLogApprox M) s hLTMs hLog_s_raw (l := 28 * (W + Lv))
      (s := 11000 * MS + 11 * 10 ^ 9 * W ^ 2 + 800 * (W + Lv))
      (by rw [pairBitEnc_length natEnc nat2Enc, pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hPVs := pair_s_flat _ _ s hLogS hVS (l := 22 * (W + Lv))
      (s := 11500 * MS + 115 * 10 ^ 8 * W ^ 2 + 1200 * (W + Lv))
      (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatLe s hPVs (tmNatLe_spaceOf_le (logApprox L T mid, v))
      (l := 24 * (W + Lv)) (s := 12000 * MS + 12 * 10 ^ 9 * W ^ 2 + 2000 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]
          simp only [boolBitEnc, List.length_singleton]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd, L, T, v, lo, hi, mid]; omega)

attribute [irreducible] tmKMaxLogLe

private noncomputable def tmKMaxBranchTrue :
    TM2Spec kMaxStEnc (sumBitEnc kMaxStEnc natEnc)
      (fun s => Sum.inl (s.1, ((s.2.1 + s.2.2 + 1) / 2, s.2.2))) :=
  let mHi := TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mSt := TM2Spec.pair (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.pair tmKMaxMid mHi)
  let mRaw := TM2Spec.comp mSt (tmInl kMaxStEnc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmKMaxBranchTrue_cost (s : KMaxSt) (hle : s.2.1 ≤ s.2.2) :
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.1.2.2).length + 1
    tmKMaxBranchTrue.timeOf s ≤ 120000 * (W + Lv) ∧
    tmKMaxBranchTrue.spaceOf s ≤ 1200 * (W + Lv) := by
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.1.2.2).length + 1
  set mid := (s.2.1 + s.2.2 + 1) / 2
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hMidL : (natEnc mid).length ≤ (natEnc s.2.2).length := natEnc_length_mono (by dsimp only [mid]; omega)
  have hInL : (kMaxStEnc s).length ≤ 14 * (W + Lv) := by
    rw [kMaxStEnc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hNextL : (kMaxStEnc (s.1, ((s.2.1 + s.2.2 + 1) / 2, s.2.2))).length ≤ 14 * (W + Lv) := by
    rw [kMaxStEnc_length]; dsimp only [mid, W, Lv] at hL1 hMidL ⊢; omega
  have hSndT : (TM2Spec.snd nat3Enc nat2Enc).timeOf s ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hSndS : (TM2Spec.snd nat3Enc nat2Enc).spaceOf s ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hFstT : (TM2Spec.fst nat3Enc nat2Enc).timeOf s ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hFstS : (TM2Spec.fst nat3Enc nat2Enc).spaceOf s ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hMidC := tmKMaxMid_cost s
  have hHi0T : (TM2Spec.snd natEnc natEnc).timeOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf]; dsimp only [W, Lv]; omega
  dsimp only [tmKMaxBranchTrue, TM2Spec.weaken]
  constructor
  · have hHiT : (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf s ≤ 600 * (W + Lv) :=
      le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) s hSndT hHi0T (l := 20 * (W + Lv))
        (by change (kMaxStEnc s).length + (nat2Enc s.2).length + (natEnc s.2.2).length + 1 ≤ _; rw [nat2Enc_length]; dsimp only [W, Lv] at hInL ⊢; omega))
        (by omega)
    have hP1 := pair_t tmKMaxMid _ s hMidC.1 hHiT (l := 20 * (W + Lv))
      (by change (kMaxStEnc s).length + (natEnc mid).length + (natEnc s.2.2).length + 1 ≤ _; dsimp only [mid, W, Lv] at hInL hMidL ⊢; omega)
    have hP2 := pair_t (TM2Spec.fst nat3Enc nat2Enc) _ s hFstT hP1 (l := 30 * (W + Lv))
      (by change (kMaxStEnc s).length + (nat3Enc s.1).length + (nat2Enc (mid, s.2.2)).length + 1 ≤ _
          rw [nat3Enc_length, nat2Enc_length]; dsimp only [mid, W, Lv] at hL1 hInL hMidL ⊢; omega)
    refine le_trans (comp_t _ (tmInl kMaxStEnc natEnc) s hP2 (tmInl_timeOf_le kMaxStEnc natEnc _) (l := 45 * (W + Lv)) ?_) ?_
    · change (kMaxStEnc s).length + (kMaxStEnc (s.1, (mid, s.2.2))).length +
        (sumBitEnc kMaxStEnc natEnc (Sum.inl (s.1, (mid, s.2.2)))).length + 1 ≤ _
      simp only [sumBitEnc, List.length_cons]; dsimp only [mid]; omega
    · omega
  · have hHiS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) s hSndS le_rfl (l := 20 * (W + Lv)) (s := 80 * (W + Lv))
      (by change (kMaxStEnc s).length + (nat2Enc s.2).length + (natEnc s.2.2).length + 1 ≤ _; rw [nat2Enc_length]; dsimp only [W, Lv] at hInL ⊢; omega)
      (by omega) (by simp only [tm2Spec_snd_spaceOf]; dsimp only [W, Lv]; omega)
    have hP1 := pair_s_flat tmKMaxMid _ s hMidC.2 hHiS (l := 20 * (W + Lv)) (s := 500 * (W + Lv))
      (by change (kMaxStEnc s).length + (natEnc mid).length + (natEnc s.2.2).length + 1 ≤ _; dsimp only [mid, W, Lv] at hInL hMidL ⊢; omega)
      (by omega) (by omega)
    have hP2 := pair_s_flat (TM2Spec.fst nat3Enc nat2Enc) _ s hFstS hP1 (l := 30 * (W + Lv)) (s := 700 * (W + Lv))
      (by change (kMaxStEnc s).length + (nat3Enc s.1).length + (nat2Enc (mid, s.2.2)).length + 1 ≤ _
          rw [nat3Enc_length, nat2Enc_length]; dsimp only [mid, W, Lv] at hL1 hInL hMidL ⊢; omega)
      (by omega) (by omega)
    exact comp_s_flat _ (tmInl kMaxStEnc natEnc) s hP2 (tmInl_spaceOf_le kMaxStEnc natEnc _)
      (l := 45 * (W + Lv)) (s := 1200 * (W + Lv))
      (by change (kMaxStEnc s).length + (kMaxStEnc (s.1, (mid, s.2.2))).length +
            (sumBitEnc kMaxStEnc natEnc (Sum.inl (s.1, (mid, s.2.2)))).length + 1 ≤ _
          simp only [sumBitEnc, List.length_cons]; dsimp only [mid]; omega)
      (by omega) (by omega)

attribute [irreducible] tmKMaxBranchTrue

private noncomputable def tmKMaxBranchFalse :
    TM2Spec kMaxStEnc (sumBitEnc kMaxStEnc natEnc)
      (fun s => Sum.inl (s.1, (s.2.1, (s.2.1 + s.2.2 + 1) / 2 - 1))) :=
  let mLo := TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mMidPred := TM2Spec.comp (TM2Spec.pair tmKMaxMid (TM2Spec.const kMaxStEnc natEnc 1)) tmNatSub
  let mSt := TM2Spec.pair (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.pair mLo mMidPred)
  let mRaw := TM2Spec.comp mSt (tmInl kMaxStEnc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmKMaxBranchFalse_cost (s : KMaxSt) (hle : s.2.1 ≤ s.2.2) :
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.1.2.2).length + 1
    tmKMaxBranchFalse.timeOf s ≤ 450000 * (W + Lv) ∧
    tmKMaxBranchFalse.spaceOf s ≤ 2000 * (W + Lv) := by
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.1.2.2).length + 1
  set mid := (s.2.1 + s.2.2 + 1) / 2
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hMidL : (natEnc mid).length ≤ (natEnc s.2.2).length := natEnc_length_mono (by dsimp only [mid]; omega)
  have hMidPL : (natEnc (mid - 1)).length ≤ (natEnc s.2.2).length :=
    le_trans (natEnc_length_sub_le mid 1) hMidL
  have hInL : (kMaxStEnc s).length ≤ 14 * (W + Lv) := by
    rw [kMaxStEnc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hNextL : (kMaxStEnc (s.1, (s.2.1, (s.2.1 + s.2.2 + 1) / 2 - 1))).length ≤ 14 * (W + Lv) := by
    rw [kMaxStEnc_length]; dsimp only [mid, W, Lv] at hL1 hMidPL ⊢; omega
  have hSndT : (TM2Spec.snd nat3Enc nat2Enc).timeOf s ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hSndS : (TM2Spec.snd nat3Enc nat2Enc).spaceOf s ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hFstT : (TM2Spec.fst nat3Enc nat2Enc).timeOf s ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hFstS : (TM2Spec.fst nat3Enc nat2Enc).spaceOf s ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hLo0T : (TM2Spec.fst natEnc natEnc).timeOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf]; dsimp only [W, Lv]; omega
  have hConst1T : (TM2Spec.const kMaxStEnc natEnc 1).timeOf s ≤ 80 * (W + Lv) := by
    simp only [tm2Spec_const_timeOf]; omega
  have hConst1S : (TM2Spec.const kMaxStEnc natEnc 1).spaceOf s ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_const_spaceOf, h1L]; omega
  have hMidC := tmKMaxMid_cost s
  dsimp only [tmKMaxBranchFalse, TM2Spec.weaken]
  constructor
  · have hLoT : (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf s ≤ 600 * (W + Lv) :=
      le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) s hSndT hLo0T (l := 20 * (W + Lv))
        (by change (kMaxStEnc s).length + (nat2Enc s.2).length + (natEnc s.2.1).length + 1 ≤ _; rw [nat2Enc_length]; dsimp only [W, Lv] at hInL ⊢; omega))
        (by omega)
    have hPM : (TM2Spec.pair tmKMaxMid (TM2Spec.const kMaxStEnc natEnc 1)).timeOf s ≤ 26000 * (W + Lv) :=
      le_trans (pair_t tmKMaxMid (TM2Spec.const kMaxStEnc natEnc 1) s hMidC.1 hConst1T (l := 20 * (W + Lv))
        (by rw [h1L]; dsimp only [mid, W, Lv] at hInL hMidL ⊢; omega))
        (by omega)
    have hMPt : (TM2Spec.comp (TM2Spec.pair tmKMaxMid (TM2Spec.const kMaxStEnc natEnc 1)) tmNatSub).timeOf s ≤ 54000 * (W + Lv) := by
      refine le_trans (comp_t _ tmNatSub s hPM (tmNatSub_timeOf_le (mid, 1)) (l := 20 * (W + Lv)) ?_) ?_
      · change (kMaxStEnc s).length + (pairBitEnc natEnc natEnc (mid, 1)).length + (natEnc (mid - 1)).length + 1 ≤ _
        rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]
        dsimp only [mid, W, Lv] at hInL hMidL hMidPL ⊢; omega
      · dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [mid, W, Lv] at hMidL ⊢; omega
    have hP1 := pair_t _ _ s hLoT hMPt (l := 20 * (W + Lv))
      (by change (kMaxStEnc s).length + (natEnc s.2.1).length + (natEnc (mid - 1)).length + 1 ≤ _; dsimp only [mid, W, Lv] at hInL hMidPL ⊢; omega)
    have hP2 := pair_t (TM2Spec.fst nat3Enc nat2Enc) _ s hFstT hP1 (l := 30 * (W + Lv))
      (by change (kMaxStEnc s).length + (nat3Enc s.1).length + (nat2Enc (s.2.1, mid - 1)).length + 1 ≤ _
          rw [nat3Enc_length, nat2Enc_length]; dsimp only [mid, W, Lv] at hL1 hInL hMidPL ⊢; omega)
    refine le_trans (comp_t _ (tmInl kMaxStEnc natEnc) s hP2 (tmInl_timeOf_le kMaxStEnc natEnc _) (l := 45 * (W + Lv)) ?_) ?_
    · change (kMaxStEnc s).length + (kMaxStEnc (s.1, (s.2.1, mid - 1))).length +
        (sumBitEnc kMaxStEnc natEnc (Sum.inl (s.1, (s.2.1, mid - 1)))).length + 1 ≤ _
      simp only [sumBitEnc, List.length_cons]; dsimp only [mid]; omega
    · omega
  · have hLoS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) s hSndS le_rfl (l := 20 * (W + Lv)) (s := 80 * (W + Lv))
      (by change (kMaxStEnc s).length + (nat2Enc s.2).length + (natEnc s.2.1).length + 1 ≤ _; rw [nat2Enc_length]; dsimp only [W, Lv] at hInL ⊢; omega)
      (by omega) (by simp only [tm2Spec_fst_spaceOf]; dsimp only [W, Lv]; omega)
    have hPMs := pair_s_flat tmKMaxMid (TM2Spec.const kMaxStEnc natEnc 1) s hMidC.2 hConst1S
      (l := 20 * (W + Lv)) (s := 500 * (W + Lv))
      (by change (kMaxStEnc s).length + (natEnc mid).length + (natEnc 1).length + 1 ≤ _; rw [h1L]; dsimp only [mid, W, Lv] at hInL hMidL ⊢; omega)
      (by omega) (by omega)
    have hMPs := comp_s_flat _ tmNatSub s hPMs (tmNatSub_spaceOf_le (mid, 1))
      (l := 20 * (W + Lv)) (s := 600 * (W + Lv))
      (by change (kMaxStEnc s).length + (pairBitEnc natEnc natEnc (mid, 1)).length + (natEnc (mid - 1)).length + 1 ≤ _
          rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]
          dsimp only [mid, W, Lv] at hInL hMidL hMidPL ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [mid, W, Lv] at hMidL ⊢; omega)
    have hP1 := pair_s_flat _ _ s hLoS hMPs (l := 20 * (W + Lv)) (s := 750 * (W + Lv))
      (by change (kMaxStEnc s).length + (natEnc s.2.1).length + (natEnc (mid - 1)).length + 1 ≤ _; dsimp only [mid, W, Lv] at hInL hMidPL ⊢; omega)
      (by omega) (by omega)
    have hP2 := pair_s_flat (TM2Spec.fst nat3Enc nat2Enc) _ s hFstS hP1 (l := 30 * (W + Lv)) (s := 950 * (W + Lv))
      (by change (kMaxStEnc s).length + (nat3Enc s.1).length + (nat2Enc (s.2.1, mid - 1)).length + 1 ≤ _
          rw [nat3Enc_length, nat2Enc_length]; dsimp only [mid, W, Lv] at hL1 hInL hMidPL ⊢; omega)
      (by omega) (by omega)
    exact comp_s_flat _ (tmInl kMaxStEnc natEnc) s hP2 (tmInl_spaceOf_le kMaxStEnc natEnc _)
      (l := 45 * (W + Lv)) (s := 2000 * (W + Lv))
      (by change (kMaxStEnc s).length + (kMaxStEnc (s.1, (s.2.1, mid - 1))).length +
            (sumBitEnc kMaxStEnc natEnc (Sum.inl (s.1, (s.2.1, mid - 1)))).length + 1 ≤ _
          simp only [sumBitEnc, List.length_cons]; dsimp only [mid]; omega)
      (by omega) (by omega)

attribute [irreducible] tmKMaxBranchFalse

private noncomputable def tmKMaxStep (M : MulSpec) :
    TM2Spec kMaxStEnc (sumBitEnc kMaxStEnc natEnc) kMaxStepFn :=
  let mDone := TM2Spec.comp
    (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc))
    (tmInr kMaxStEnc natEnc)
  let mCont := TM2Spec.cond (tmKMaxLogLe M) tmKMaxBranchTrue tmKMaxBranchFalse
  let mRaw := TM2Spec.cond tmKMaxCondLe mDone mCont
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmKMaxStep_cost (M : MulSpec) (s : KMaxSt) :
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.1.2.2).length + 1
    (tmKMaxStep M).timeOf s ≤
      5 * 10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 5 * 10 ^ 6 * (W + Lv) ∧
    (tmKMaxStep M).spaceOf s ≤
      15000 * mulSpace M (10 * W + 60) + 15 * 10 ^ 9 * W ^ 2 + 6000 * (W + Lv) := by
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.1.2.2).length + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  set mid := (s.2.1 + s.2.2 + 1) / 2
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hLoL : (natEnc s.2.1).length ≤ W := by dsimp only [W]; omega
  have hHiL : (natEnc s.2.2).length ≤ W := by dsimp only [W]; omega
  have hInL : (kMaxStEnc s).length ≤ 14 * (W + Lv) := by
    rw [kMaxStEnc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hInL' : (pairBitEnc nat3Enc nat2Enc s).length ≤ 14 * (W + Lv) := hInL
  have hS2L : (nat2Enc s.2).length ≤ 4 * (W + Lv) := by
    rw [nat2Enc_length]; omega
  have hS2L' : (pairBitEnc natEnc natEnc s.2).length ≤ 4 * (W + Lv) := hS2L
  have hOutL_all : (sumBitEnc kMaxStEnc natEnc (kMaxStepFn s)).length ≤ 15 * (W + Lv) := by
    dsimp only [kMaxStepFn]
    split_ifs with h1
    · simp only [sumBitEnc, List.length_cons]; omega
    · have hlt : s.2.1 < s.2.2 := by
        have hnot : ¬ s.2.2 ≤ s.2.1 := by simpa [decide_eq_true_eq] using h1
        omega
      have hm : (natEnc ((s.2.1 + s.2.2 + 1) / 2)).length ≤ (natEnc s.2.2).length := natEnc_length_mono (by omega)
      simp only [sumBitEnc, List.length_cons]; rw [kMaxStEnc_length]; dsimp only [W, Lv] at hL1 hm ⊢; omega
    · have hlt : s.2.1 < s.2.2 := by
        have hnot : ¬ s.2.2 ≤ s.2.1 := by simpa [decide_eq_true_eq] using h1
        omega
      have hm : (natEnc ((s.2.1 + s.2.2 + 1) / 2 - 1)).length ≤ (natEnc s.2.2).length := natEnc_length_mono (by omega)
      simp only [sumBitEnc, List.length_cons]; rw [kMaxStEnc_length]; dsimp only [W, Lv] at hL1 hm ⊢; omega
  have hCondC := tmKMaxCondLe_cost s
  have hSndT : (TM2Spec.snd nat3Enc nat2Enc).timeOf s ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hSndS : (TM2Spec.snd nat3Enc nat2Enc).spaceOf s ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf, nat3Enc_length, nat2Enc_length]; dsimp only [W, Lv] at hL1 ⊢; omega
  have hLo0T : (TM2Spec.fst natEnc natEnc).timeOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf]; omega
  have hLo0S : (TM2Spec.fst natEnc natEnc).spaceOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf]; omega
  dsimp only [tmKMaxStep, TM2Spec.weaken]
  constructor
  · have hLoT : (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf s ≤ 600 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc) s hSndT hLo0T (l := 20 * (W + Lv))
        (by omega)) (by omega)
    have hDoneT : (TM2Spec.comp _ (tmInr kMaxStEnc natEnc)).timeOf s ≤ 2000 * (W + Lv) :=
      le_trans (comp_t _ (tmInr kMaxStEnc natEnc) s hLoT (tmInr_timeOf_le kMaxStEnc natEnc _) (l := 20 * (W + Lv))
        (by simp only [sumBitEnc, List.length_cons]; omega)) (by omega)
    have hAll := cond_t tmKMaxCondLe _ _ s hCondC.1
      (t1 := 2 * (10 ^ 24 * W ^ 2 * (M0 + W ^ 2) + 600000 * (W + Lv)) + 2 * (450000 * (W + Lv)) + 20 * (30 * (W + Lv)))
      (by split_ifs with hd
          · exact le_trans hDoneT (by omega)
          · have hle : s.2.1 ≤ s.2.2 := by
              have hnot : ¬ s.2.2 ≤ s.2.1 := by simpa [decide_eq_true_eq] using hd
              omega
            have hLogC := tmKMaxLogLe_cost M s hle
            have hBrT := tmKMaxBranchTrue_cost s hle
            have hBrF := tmKMaxBranchFalse_cost s hle
            have hMidL : (natEnc mid).length ≤ (natEnc s.2.2).length := natEnc_length_mono (by dsimp only [mid]; omega)
            have hMidPL : (natEnc (mid - 1)).length ≤ (natEnc s.2.2).length := le_trans (natEnc_length_sub_le _ 1) hMidL
            have hN1L : (kMaxStEnc (s.1, ((s.2.1 + s.2.2 + 1) / 2, s.2.2))).length ≤ 14 * (W + Lv) := by
              rw [kMaxStEnc_length]; dsimp only [mid, W, Lv] at hL1 hMidL ⊢; omega
            have hN2L : (kMaxStEnc (s.1, (s.2.1, (s.2.1 + s.2.2 + 1) / 2 - 1))).length ≤ 14 * (W + Lv) := by
              rw [kMaxStEnc_length]; dsimp only [mid, W, Lv] at hL1 hMidPL ⊢; omega
            exact cond_t (tmKMaxLogLe M) tmKMaxBranchTrue tmKMaxBranchFalse s hLogC.1
              (t1 := 450000 * (W + Lv))
              (by split_ifs; exact le_trans hBrT.1 (by omega); exact hBrF.1)
              (l := 30 * (W + Lv))
              (by split_ifs <;> (simp only [sumBitEnc, List.length_cons]; omega)))
      (l := 30 * (W + Lv)) (by change (kMaxStEnc s).length + (sumBitEnc kMaxStEnc natEnc (kMaxStepFn s)).length + 1 ≤ _; omega)
    have hr1 : 10 ^ 24 * W ^ 2 * (M0 + W ^ 2) = 10 ^ 24 * (W ^ 2 * (M0 + W ^ 2)) := by ring
    have hr5 : 5 * 10 ^ 24 * W ^ 2 * (M0 + W ^ 2) = 5 * 10 ^ 24 * (W ^ 2 * (M0 + W ^ 2)) := by ring
    rw [hr1] at hAll; rw [hr5]
    exact le_trans hAll (by omega)
  · have hLoS := comp_s_flat (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc) s hSndS hLo0S (l := 20 * (W + Lv)) (s := 80 * (W + Lv))
      (by omega) (by omega) (by omega)
    have hDoneS := comp_s_flat _ (tmInr kMaxStEnc natEnc) s hLoS (tmInr_spaceOf_le kMaxStEnc natEnc _)
      (l := 20 * (W + Lv)) (s := 200 * (W + Lv))
      (by simp only [sumBitEnc, List.length_cons]; omega) (by omega) (by omega)
    exact cond_s_flat tmKMaxCondLe _ _ s hCondC.2
      (sb := 13000 * MS + 13 * 10 ^ 9 * W ^ 2 + 4000 * (W + Lv))
      (by split_ifs with hd
          · exact le_trans hDoneS (by omega)
          · have hle : s.2.1 ≤ s.2.2 := by
              have hnot : ¬ s.2.2 ≤ s.2.1 := by simpa [decide_eq_true_eq] using hd
              omega
            have hLogC := tmKMaxLogLe_cost M s hle
            have hLogS : (tmKMaxLogLe M).spaceOf s ≤ 12000 * MS + 12 * 10 ^ 9 * W ^ 2 + 2000 * (W + Lv) := hLogC.2
            have hBrT := tmKMaxBranchTrue_cost s hle
            have hBrF := tmKMaxBranchFalse_cost s hle
            have hMidL : (natEnc mid).length ≤ (natEnc s.2.2).length := natEnc_length_mono (by dsimp only [mid]; omega)
            have hMidPL : (natEnc (mid - 1)).length ≤ (natEnc s.2.2).length := le_trans (natEnc_length_sub_le _ 1) hMidL
            have hN1L : (kMaxStEnc (s.1, ((s.2.1 + s.2.2 + 1) / 2, s.2.2))).length ≤ 14 * (W + Lv) := by
              rw [kMaxStEnc_length]; dsimp only [mid, W, Lv] at hL1 hMidL ⊢; omega
            have hN2L : (kMaxStEnc (s.1, (s.2.1, (s.2.1 + s.2.2 + 1) / 2 - 1))).length ≤ 14 * (W + Lv) := by
              rw [kMaxStEnc_length]; dsimp only [mid, W, Lv] at hL1 hMidPL ⊢; omega
            exact cond_s_flat (tmKMaxLogLe M) tmKMaxBranchTrue tmKMaxBranchFalse s hLogS
              (sb := 2000 * (W + Lv))
              (by split_ifs; exact le_trans hBrT.2 (by omega); exact hBrF.2)
              (l := 30 * (W + Lv)) (s := 13000 * MS + 13 * 10 ^ 9 * W ^ 2 + 4000 * (W + Lv))
              (by split_ifs <;> (simp only [sumBitEnc, List.length_cons]; omega))
              (by omega) (by omega))
      (l := 30 * (W + Lv)) (s := 15000 * MS + 15 * 10 ^ 9 * W ^ 2 + 6000 * (W + Lv))
      (by change (kMaxStEnc s).length + (sumBitEnc kMaxStEnc natEnc (kMaxStepFn s)).length + 1 ≤ _; omega)
      (by omega) (by omega)

attribute [irreducible] tmKMaxStep

private lemma kMax_time_comb {a b c x y : ℕ} (ha : a ≤ 5 * 10 ^ 24 * x + 5 * 10 ^ 6 * y)
    (hb : b ≤ 14 * y) (hc : c + 1 ≤ 15 * y) (hy : 2 ≤ y) :
    2 * a + 4 * b + 4 * c + 12 ≤ 2 * 10 ^ 25 * x + 2 * 10 ^ 7 * y := by omega

private lemma kMax_space_comb {a b c m w y : ℕ}
    (ha : a ≤ 15000 * m + 15 * 10 ^ 9 * w + 6000 * y)
    (hb : b ≤ 14 * y) (hc : c + 1 ≤ 15 * y) :
    max a (max b c) ≤ 30000 * m + 3 * 10 ^ 10 * w + 15000 * y := by omega

private lemma kMaxStepFn_outL (s q : KMaxSt)
    (hq1 : q.1 = s.1) (hqlo : q.2.1 ≤ max s.2.1 s.2.2) (hqhi : q.2.2 ≤ max s.2.1 s.2.2) :
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.1.2.2).length + 1
    (sumBitEnc kMaxStEnc natEnc (kMaxStepFn q)).length ≤ 15 * (W + Lv) := by
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.1.2.2).length + 1
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hmaxL : (natEnc (max s.2.1 s.2.2)).length ≤ max (natEnc s.2.1).length (natEnc s.2.2).length := by
    rcases le_total s.2.1 s.2.2 with h | h
    · rw [max_eq_right h, max_eq_right (natEnc_length_mono h)]
    · rw [max_eq_left h, max_eq_left (natEnc_length_mono h)]
  have hqloL : (natEnc q.2.1).length ≤ max (natEnc s.2.1).length (natEnc s.2.2).length :=
    le_trans (natEnc_length_mono hqlo) hmaxL
  have hqhiL : (natEnc q.2.2).length ≤ max (natEnc s.2.1).length (natEnc s.2.2).length :=
    le_trans (natEnc_length_mono hqhi) hmaxL
  dsimp only [kMaxStepFn]
  split_ifs with hd
  · simp only [sumBitEnc, List.length_cons]; dsimp only [W, Lv] at hqloL ⊢; omega
  · simp only [sumBitEnc, List.length_cons]; rw [kMaxStEnc_length, hq1]
    have hm : (natEnc ((q.2.1 + q.2.2 + 1) / 2)).length ≤ max (natEnc s.2.1).length (natEnc s.2.2).length :=
      le_trans (natEnc_length_mono (by omega : (q.2.1 + q.2.2 + 1) / 2 ≤ max s.2.1 s.2.2)) hmaxL
    dsimp only [W, Lv] at hL1 hqhiL hm ⊢; omega
  · simp only [sumBitEnc, List.length_cons]; rw [kMaxStEnc_length, hq1]
    have hm : (natEnc ((q.2.1 + q.2.2 + 1) / 2 - 1)).length ≤ max (natEnc s.2.1).length (natEnc s.2.2).length :=
      le_trans (natEnc_length_mono (by omega : (q.2.1 + q.2.2 + 1) / 2 - 1 ≤ max s.2.1 s.2.2)) hmaxL
    dsimp only [W, Lv] at hL1 hqloL hm ⊢; omega

private lemma kMaxStepFn_corr (s q : KMaxSt)
    (hq1 : q.1 = s.1) (hqlo : q.2.1 ≤ max s.2.1 s.2.2) (hqhi : q.2.2 ≤ max s.2.1 s.2.2) :
    match kMaxStepFn q with
    | .inr b => b = kMaxBinAux q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2
    | .inl q' =>
        (q'.1 = s.1 ∧ q'.2.1 ≤ max s.2.1 s.2.2 ∧ q'.2.2 ≤ max s.2.1 s.2.2) ∧
        kMaxBinAux q'.1.1 q'.1.2.1 q'.1.2.2 q'.2.1 q'.2.2 = kMaxBinAux q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 ∧
        binMeasure (q'.2.2 - q'.2.1) < binMeasure (q.2.2 - q.2.1) := by
  dsimp only [kMaxStepFn]
  by_cases hd : q.2.2 ≤ q.2.1
  · have hdd : decide (q.2.2 ≤ q.2.1) = true := decide_eq_true hd
    simp only [hdd, ↓reduceIte]
    rw [kMaxBinAux]; simp only [hd, ↓reduceDIte]
  · have hdd : decide (q.2.2 ≤ q.2.1) = false := decide_eq_false hd
    simp only [hdd, Bool.false_eq_true, ↓reduceIte]
    have hdpos : 0 < q.2.2 - q.2.1 := by omega
    split_ifs with hlog
    · refine ⟨⟨hq1, by dsimp only [Prod.fst, Prod.snd]; omega, hqhi⟩, ?_, ?_⟩
      · conv_rhs => rw [kMaxBinAux]
        have hlog' : logApprox q.1.1 q.1.2.1 ((q.2.1 + q.2.2 + 1) / 2) ≤ q.1.2.2 :=
          of_decide_eq_true hlog
        simp only [hd, ↓reduceDIte, hlog', ↓reduceIte]
      · have hgap : q.2.2 - (q.2.1 + q.2.2 + 1) / 2 = (q.2.2 - q.2.1) / 2 := by omega
        dsimp only [Prod.fst, Prod.snd]; rw [hgap]; exact binMeasure_div2_lt hdpos
    · refine ⟨⟨hq1, hqlo, by dsimp only [Prod.fst, Prod.snd]; omega⟩, ?_, ?_⟩
      · conv_rhs => rw [kMaxBinAux]
        have hlog' : ¬ logApprox q.1.1 q.1.2.1 ((q.2.1 + q.2.2 + 1) / 2) ≤ q.1.2.2 := by
          simpa [decide_eq_true_eq] using hlog
        simp only [hd, ↓reduceDIte, hlog', ↓reduceIte]
      · have hgap : ((q.2.1 + q.2.2 + 1) / 2 - 1) - q.2.1 ≤ (q.2.2 - q.2.1) / 2 := by omega
        dsimp only [Prod.fst, Prod.snd]
        exact lt_of_le_of_lt (binMeasure_mono hgap) (binMeasure_div2_lt hdpos)

private noncomputable def tmKMaxLoop (M : MulSpec) :
    TM2Spec kMaxStEnc natEnc (fun s => kMaxBinAux s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2) :=
  tmLoopBounded (fun s => kMaxBinAux s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2) (tmKMaxStep M)
    (fun s =>
      let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
      let Lv := (natEnc s.1.2.2).length + 1
      (binMeasure (s.2.2 - s.2.1) + 1) *
        (2 * 10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 2 * 10 ^ 7 * (W + Lv)))
    (fun s =>
      let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
      let Lv := (natEnc s.1.2.2).length + 1
      30000 * mulSpace M (10 * W + 60) + 3 * 10 ^ 10 * W ^ 2 + 15000 * (W + Lv))
    (fun s => by
      set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
      set Lv := (natEnc s.1.2.2).length + 1
      set M0 := mulTimeBound M (10 * W + 60)
      set MS := mulSpace M (10 * W + 60)
      set stepT := 2 * 10 ^ 25 * W ^ 2 * (M0 + W ^ 2) + 2 * 10 ^ 7 * (W + Lv)
      set stepS := 30000 * MS + 3 * 10 ^ 10 * W ^ 2 + 15000 * (W + Lv)
      have hW1 : 1 ≤ W := by dsimp only [W]; omega
      have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
      have hWLv2 : 2 ≤ W + Lv := by omega
      have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
      refine loopTrace_of_measure
        (fun q : KMaxSt => q.1 = s.1 ∧ q.2.1 ≤ max s.2.1 s.2.2 ∧ q.2.2 ≤ max s.2.1 s.2.2)
        (fun q => binMeasure (q.2.2 - q.2.1))
        (fun q => kMaxBinAux q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
        stepT stepS
        (fun q ⟨hq1, hqlo, hqhi⟩ => by
          have hmaxL : (natEnc (max s.2.1 s.2.2)).length ≤ max (natEnc s.2.1).length (natEnc s.2.2).length := by
            rcases le_total s.2.1 s.2.2 with h | h
            · rw [max_eq_right h, max_eq_right (natEnc_length_mono h)]
            · rw [max_eq_left h, max_eq_left (natEnc_length_mono h)]
          have hqloL : (natEnc q.2.1).length ≤ max (natEnc s.2.1).length (natEnc s.2.2).length :=
            le_trans (natEnc_length_mono hqlo) hmaxL
          have hqhiL : (natEnc q.2.2).length ≤ max (natEnc s.2.1).length (natEnc s.2.2).length :=
            le_trans (natEnc_length_mono hqhi) hmaxL
          have hWq_le : max q.1.1 (max (natEnc q.1.2.1).length (max (natEnc q.2.1).length (natEnc q.2.2).length)) + 1 ≤ W := by
            rw [hq1]; dsimp only [W]; omega
          have hLvq : (natEnc q.1.2.2).length + 1 = Lv := by rw [hq1]
          have hst := tmKMaxStep_cost M q
          dsimp only at hst
          set Wq := max q.1.1 (max (natEnc q.1.2.1).length (max (natEnc q.2.1).length (natEnc q.2.2).length)) + 1
          have hsq : Wq ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWq_le 2
          have hmq : mulTimeBound M (10 * Wq + 60) ≤ M0 := mulTimeBound_mono M (by omega)
          have hmsq : mulSpace M (10 * Wq + 60) ≤ MS := mulSpace_mono M (by omega)
          have hstT : (tmKMaxStep M).timeOf q ≤ 5 * 10 ^ 24 * (W ^ 2 * (M0 + W ^ 2)) + 5 * 10 ^ 6 * (W + Lv) := by
            have hprod : Wq ^ 2 * (mulTimeBound M (10 * Wq + 60) + Wq ^ 2) ≤ W ^ 2 * (M0 + W ^ 2) :=
              Nat.mul_le_mul hsq (by omega)
            have hr1 : 5 * 10 ^ 24 * Wq ^ 2 * (mulTimeBound M (10 * Wq + 60) + Wq ^ 2) =
                5 * 10 ^ 24 * (Wq ^ 2 * (mulTimeBound M (10 * Wq + 60) + Wq ^ 2)) := by ring
            rw [hr1, hLvq] at hst
            have := Nat.mul_le_mul_left (5 * 10 ^ 24) hprod
            omega
          have hstS : (tmKMaxStep M).spaceOf q ≤ 15000 * MS + 15 * 10 ^ 9 * W ^ 2 + 6000 * (W + Lv) := by
            have h2 : (tmKMaxStep M).spaceOf q ≤ 15000 * mulSpace M (10 * Wq + 60) + 15 * 10 ^ 9 * Wq ^ 2 + 6000 * (Wq + Lv) := by
              rw [← hLvq]; exact hst.2
            nlinarith only [h2, hsq, hmsq, hWq_le]
          have hqInL : (kMaxStEnc q).length ≤ 14 * (W + Lv) := by
            rw [kMaxStEnc_length, hq1]; dsimp only [W, Lv] at hL1 hqloL hqhiL ⊢; omega
          have hqOutL : (sumBitEnc kMaxStEnc natEnc (kMaxStepFn q)).length ≤ 15 * (W + Lv) :=
            kMaxStepFn_outL s q hq1 hqlo hqhi
          have hr20 : 2 * 10 ^ 25 * W ^ 2 * (M0 + W ^ 2) = 2 * 10 ^ 25 * (W ^ 2 * (M0 + W ^ 2)) := by ring
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [stepT]; rw [hr20]
            cases hst_eq : kMaxStepFn q with
            | inl x' =>
              dsimp only; rw [hst_eq] at hqOutL; simp only [sumBitEnc, List.length_cons] at hqOutL
              exact kMax_time_comb hstT hqInL hqOutL hWLv2
            | inr b =>
              dsimp only; rw [hst_eq] at hqOutL; simp only [sumBitEnc, List.length_cons] at hqOutL
              exact kMax_time_comb hstT hqInL hqOutL hWLv2
          · dsimp only [stepS]
            cases hst_eq : kMaxStepFn q with
            | inl x' =>
              dsimp only; rw [hst_eq] at hqOutL; simp only [sumBitEnc, List.length_cons] at hqOutL
              exact kMax_space_comb hstS hqInL hqOutL
            | inr b =>
              dsimp only; rw [hst_eq] at hqOutL; simp only [sumBitEnc, List.length_cons] at hqOutL
              exact kMax_space_comb hstS hqInL hqOutL
          · have hcorr := kMaxStepFn_corr s q hq1 hqlo hqhi
            cases hst_eq : kMaxStepFn q with
            | inl x' => rw [hst_eq] at hcorr; exact hcorr
            | inr b => rw [hst_eq] at hcorr; exact hcorr)
        s ⟨rfl, le_max_left _ _, le_max_right _ _⟩)

private lemma tmKMaxLoop_timeOf (M : MulSpec) (s : KMaxSt) :
    (tmKMaxLoop M).timeOf s =
      4 * (kMaxStEnc s).length +
        (let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
         let Lv := (natEnc s.1.2.2).length + 1
         (binMeasure (s.2.2 - s.2.1) + 1) *
           (2 * 10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 2 * 10 ^ 7 * (W + Lv))) +
        4 * (natEnc (kMaxBinAux s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2)).length + 14 := rfl

private lemma tmKMaxLoop_spaceOf (M : MulSpec) (s : KMaxSt) :
    (tmKMaxLoop M).spaceOf s =
      max (let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.2.1).length (natEnc s.2.2).length)) + 1
           let Lv := (natEnc s.1.2.2).length + 1
           30000 * mulSpace M (10 * W + 60) + 3 * 10 ^ 10 * W ^ 2 + 15000 * (W + Lv))
        (max (kMaxStEnc s).length (natEnc (kMaxBinAux s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2)).length) + 1 +
        (kMaxStEnc s).length + (natEnc (kMaxBinAux s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2)).length := rfl

attribute [irreducible] tmKMaxLoop

/-- Binary search `((L, (T, v)), n) ↦ kMaxBin L T n v` on `FinTM2`. -/
noncomputable def tmKMax (M : MulSpec) :
    TM2Spec (pairBitEnc nat3Enc natEnc) natEnc (fun p => kMaxBin p.1.1 p.1.2.1 p.2 p.1.2.2) :=
  let mPrep := TM2Spec.pair
    (TM2Spec.fst nat3Enc natEnc)
    (TM2Spec.pair (TM2Spec.const (pairBitEnc nat3Enc natEnc) natEnc 0) (TM2Spec.snd nat3Enc natEnc))
  let mRaw := TM2Spec.comp mPrep (tmKMaxLoop M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmKMax_cost (M : MulSpec) (p : (ℕ × (ℕ × ℕ)) × ℕ) :
    let W := max p.1.1 (max (natEnc p.1.2.1).length (natEnc p.2).length) + 1
    let Lv := (natEnc p.1.2.2).length + 1
    (tmKMax M).timeOf p ≤
      10 ^ 26 * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 6 * 10 ^ 7 * W * (W + Lv) ∧
    (tmKMax M).spaceOf p ≤
      40000 * mulSpace M (10 * W + 60) + 4 * 10 ^ 10 * W ^ 2 + 25000 * (W + Lv) := by
  set L := p.1.1; set T := p.1.2.1; set v := p.1.2.2; set n := p.2
  set W := max L (max (natEnc T).length (natEnc n).length) + 1
  set Lv := (natEnc v).length + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hL1 : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hInL : (pairBitEnc nat3Enc natEnc p).length ≤ 14 * (W + Lv) := by
    rw [pairBitEnc_length nat3Enc natEnc, nat3Enc_length]; dsimp only [L, T, v, n, W, Lv] at hL1 ⊢; omega
  have hStL : (kMaxStEnc (p.1, (0, n))).length ≤ 14 * (W + Lv) := by
    rw [kMaxStEnc_length, h0L]; dsimp only [L, T, v, n, W, Lv] at hL1 ⊢; omega
  have hOutL : (natEnc (kMaxBin L T n v)).length ≤ W :=
    le_trans (natEnc_length_mono (kMaxBin_le L T n v)) (by dsimp only [W]; omega)
  have hW_eq : max L (max (natEnc T).length (max (natEnc 0).length (natEnc n).length)) + 1 = W := by
    rw [h0L]; dsimp only [W]; omega
  have hBM : binMeasure (n - 0) + 1 ≤ W := by
    rw [Nat.sub_zero]; exact le_trans (Nat.add_le_add_right (binMeasure_le_natEnc_length n) 1) (by dsimp only [W]; omega)
  have hLoopT : (tmKMaxLoop M).timeOf (p.1, (0, n)) ≤
      4 * 10 ^ 25 * W ^ 3 * (M0 + W ^ 2) + 25 * 10 ^ 6 * W * (W + Lv) := by
    rw [tmKMaxLoop_timeOf]
    dsimp only [Prod.fst, Prod.snd]
    have hLv_eq : (natEnc p.1.2.2).length + 1 = Lv := rfl
    rw [hW_eq, hLv_eq]
    have hmul : (binMeasure (n - 0) + 1) * (2 * 10 ^ 25 * W ^ 2 * (M0 + W ^ 2) + 2 * 10 ^ 7 * (W + Lv)) ≤
        W * (2 * 10 ^ 25 * W ^ 2 * (M0 + W ^ 2) + 2 * 10 ^ 7 * (W + Lv)) :=
      Nat.mul_le_mul_right _ hBM
    have hr1 : W * (2 * 10 ^ 25 * W ^ 2 * (M0 + W ^ 2) + 2 * 10 ^ 7 * (W + Lv)) =
        2 * 10 ^ 25 * (W ^ 3 * (M0 + W ^ 2)) + 2 * 10 ^ 7 * (W * (W + Lv)) := by ring
    have hr2 : 4 * 10 ^ 25 * W ^ 3 * (M0 + W ^ 2) + 25 * 10 ^ 6 * W * (W + Lv) =
        4 * 10 ^ 25 * (W ^ 3 * (M0 + W ^ 2)) + 25 * 10 ^ 6 * (W * (W + Lv)) := by ring
    have hWLv : W + Lv ≤ W * (W + Lv) := Nat.le_mul_of_pos_left _ hW1
    rw [hr1] at hmul; rw [hr2]
    dsimp only [kMaxBin, L, T, v, n] at hStL hOutL ⊢
    have hmul' : (binMeasure (p.2 - 0) + 1) * (2 * 10 ^ 25 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 2 * 10 ^ 7 * (W + Lv)) ≤
        2 * 10 ^ 25 * (W ^ 3 * (M0 + W ^ 2)) + 2 * 10 ^ 7 * (W * (W + Lv)) := hmul
    omega
  have hLoopS : (tmKMaxLoop M).spaceOf (p.1, (0, n)) ≤
      30000 * MS + 3 * 10 ^ 10 * W ^ 2 + 18000 * (W + Lv) := by
    rw [tmKMaxLoop_spaceOf]
    dsimp only [Prod.fst, Prod.snd]
    have hLv_eq : (natEnc p.1.2.2).length + 1 = Lv := rfl
    have hMS_eq : mulSpace M (10 * W + 60) = MS := rfl
    rw [hW_eq, hLv_eq, hMS_eq]
    dsimp only [kMaxBin, L, T, v, n] at hStL hOutL ⊢
    have hmax : max (30000 * MS + 3 * 10 ^ 10 * W ^ 2 + 15000 * (W + Lv))
        (max (kMaxStEnc (p.1, (0, p.2))).length (natEnc (kMaxBinAux p.1.1 p.1.2.1 p.1.2.2 0 p.2)).length) =
        30000 * MS + 3 * 10 ^ 10 * W ^ 2 + 15000 * (W + Lv) :=
      max_eq_left (max_le (by omega) (by omega))
    rw [hmax]; omega
  have hFstT : (TM2Spec.fst nat3Enc natEnc).timeOf p ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf, nat3Enc_length]; dsimp only [L, T, v, n, W, Lv] at hL1 ⊢; omega
  have hFstS : (TM2Spec.fst nat3Enc natEnc).spaceOf p ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf, nat3Enc_length]; dsimp only [L, T, v, n, W, Lv] at hL1 ⊢; omega
  have hSndT : (TM2Spec.snd nat3Enc natEnc).timeOf p ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf, nat3Enc_length]; dsimp only [L, T, v, n, W, Lv] at hL1 ⊢; omega
  have hSndS : (TM2Spec.snd nat3Enc natEnc).spaceOf p ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf, nat3Enc_length]; dsimp only [L, T, v, n, W, Lv] at hL1 ⊢; omega
  dsimp only [tmKMax, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t (TM2Spec.const (pairBitEnc nat3Enc natEnc) natEnc 0) (TM2Spec.snd nat3Enc natEnc) p le_rfl hSndT
      (l := 16 * (W + Lv)) (by rw [h0L]; dsimp only [n, W, Lv] at hInL ⊢; omega)
    simp only [tm2Spec_const_timeOf] at hP1
    have hP1' : (TM2Spec.pair _ _).timeOf p ≤ 800 * (W + Lv) := le_trans hP1 (by omega)
    have hPrepT := pair_t (TM2Spec.fst nat3Enc natEnc) _ p hFstT hP1' (l := 28 * (W + Lv))
      (by rw [nat3Enc_length, nat2Enc_length, h0L]; dsimp only [L, T, v, n, W, Lv] at hL1 hInL ⊢; omega)
    have hC := comp_t _ (tmKMaxLoop M) p hPrepT hLoopT (l := 30 * (W + Lv))
      (by change (pairBitEnc nat3Enc natEnc p).length + (kMaxStEnc (p.1, (0, n))).length + (natEnc (kMaxBin L T n v)).length + 1 ≤ _
          dsimp only [L, T, v, n] at hInL hStL hOutL ⊢; omega)
    have hWLv : W + Lv ≤ W * (W + Lv) := Nat.le_mul_of_pos_left _ hW1
    have hr1 : 4 * 10 ^ 25 * W ^ 3 * (M0 + W ^ 2) + 25 * 10 ^ 6 * W * (W + Lv) =
        4 * 10 ^ 25 * (W ^ 3 * (M0 + W ^ 2)) + 25 * 10 ^ 6 * (W * (W + Lv)) := by ring
    have hr2 : 10 ^ 26 * W ^ 3 * (M0 + W ^ 2) + 6 * 10 ^ 7 * W * (W + Lv) =
        10 ^ 26 * (W ^ 3 * (M0 + W ^ 2)) + 6 * 10 ^ 7 * (W * (W + Lv)) := by ring
    rw [hr1] at hC; rw [hr2]
    exact le_trans hC (by omega)
  · have hP1 := pair_s_flat (TM2Spec.const (pairBitEnc nat3Enc natEnc) natEnc 0) (TM2Spec.snd nat3Enc natEnc) p le_rfl hSndS
      (l := 16 * (W + Lv)) (s := 120 * (W + Lv))
      (by rw [h0L]; dsimp only [n, W, Lv] at hInL ⊢; omega)
      (by simp only [tm2Spec_const_spaceOf, h0L]; omega) (by omega)
    have hPrepS := pair_s_flat (TM2Spec.fst nat3Enc natEnc) _ p hFstS hP1
      (l := 28 * (W + Lv)) (s := 300 * (W + Lv))
      (by rw [nat3Enc_length, nat2Enc_length, h0L]; dsimp only [L, T, v, n, W, Lv] at hL1 hInL ⊢; omega)
      (by omega) (by omega)
    exact comp_s_flat _ (tmKMaxLoop M) p hPrepS hLoopS
      (l := 30 * (W + Lv)) (s := 40000 * MS + 4 * 10 ^ 10 * W ^ 2 + 25000 * (W + Lv))
      (by change (pairBitEnc nat3Enc natEnc p).length + (kMaxStEnc (p.1, (0, n))).length + (natEnc (kMaxBin L T n v)).length + 1 ≤ _
          dsimp only [L, T, v, n] at hInL hStL hOutL ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmKMax

/-! ### FinTM2 Compilation of `buildH` (`tmBuildH`) -/

/-- State for streaming `buildH`: `((L, (T, n)), (v, prevKMax))`. -/
private abbrev BuildHSt := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)
private abbrev buildHStEnc : BuildHSt → List Bool := pairBitEnc nat3Enc nat2Enc

private def buildHStepFn (q : BuildHSt × Unit) : List ℕ × BuildHSt :=
  let s := q.1
  let cur := kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1
  ([cur - s.2.2], (s.1, (s.2.1 + 1, cur)))

private lemma listScanFwd_buildHStep (L T n : ℕ) :
    ∀ (m v₀ prev₀ : ℕ),
      (v₀ = 0 → prev₀ = 0) →
      (0 < v₀ → prev₀ = kMaxBin L T n (v₀ - 1)) →
      (listScanFwd buildHStepFn ((L, (T, n)), (v₀, prev₀)) (List.replicate m ())).2 =
        (List.range m).map (fun i =>
          if v₀ + i = 0 then kMaxBin L T n 0
          else kMaxBin L T n (v₀ + i) - kMaxBin L T n (v₀ + i - 1)) := by
  intro m
  induction m with
  | zero => intro _ _ _ _; simp [listScanFwd]
  | succ m ih =>
    intro v₀ prev₀ h0 hpos
    rw [List.replicate_succ, listScanFwd]
    dsimp only [buildHStepFn]
    have hhead : kMaxBin L T n v₀ - prev₀ =
        if v₀ = 0 then kMaxBin L T n 0 else kMaxBin L T n v₀ - kMaxBin L T n (v₀ - 1) := by
      by_cases hv : v₀ = 0
      · subst hv; simp [h0 rfl]
      · simp [hv, hpos (by omega)]
    have hrest := ih (v₀ + 1) (kMaxBin L T n v₀) (by omega) (fun _ => by simp)
    rw [hrest, List.range_succ_eq_map, List.map_cons, List.map_map, hhead]
    simp only [List.singleton_append, List.cons.injEq, add_zero, true_and]
    refine List.map_congr_left fun i _ => ?_
    have ha : v₀ + 1 + i = v₀ + (i + 1) := by omega
    simp only [Function.comp, ha]

private lemma listScanRev_buildHStep_eq (L T n : ℕ) :
    (listScanRev buildHStepFn ((L, (T, n)), (0, 0)) (List.replicate (logApprox L T n + 1) ())).2.reverse =
      buildH L T n := by
  have hrev := (listScanRev_eq_fwd_reverse_of_len_le_one (step := buildHStepFn)
    (fun _ _ => by simp [buildHStepFn]) (List.replicate (logApprox L T n + 1) ()) ((L, (T, n)), (0, 0))).2
  rw [hrev, listScanFwd_buildHStep L T n _ 0 0 (fun _ => rfl) (by omega)]
  unfold buildH
  refine List.map_congr_left fun i _ => by simp

private noncomputable def tmBuildHProjL :
    TM2Spec (pairBitEnc buildHStEnc unitEnc) natEnc (fun q => q.1.1.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst buildHStEnc unitEnc)
    (TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.fst natEnc nat2Enc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmBuildHProjT :
    TM2Spec (pairBitEnc buildHStEnc unitEnc) natEnc (fun q => q.1.1.2.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst buildHStEnc unitEnc)
    (TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc)
      (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmBuildHProjN :
    TM2Spec (pairBitEnc buildHStEnc unitEnc) natEnc (fun q => q.1.1.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst buildHStEnc unitEnc)
    (TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc)
      (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmBuildHProjV :
    TM2Spec (pairBitEnc buildHStEnc unitEnc) natEnc (fun q => q.1.2.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst buildHStEnc unitEnc)
    (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmBuildHProjPrev :
    TM2Spec (pairBitEnc buildHStEnc unitEnc) natEnc (fun q => q.1.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst buildHStEnc unitEnc)
    (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmBuildHProjParam :
    TM2Spec (pairBitEnc buildHStEnc unitEnc) nat3Enc (fun q => q.1.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst buildHStEnc unitEnc) (TM2Spec.fst nat3Enc nat2Enc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBuildHProjs_cost (q : BuildHSt × Unit) :
    let s := q.1
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.2.1).length + 1
    (tmBuildHProjL.timeOf q ≤ 2500 * (W + Lv) ∧ tmBuildHProjL.spaceOf q ≤ 250 * (W + Lv)) ∧
    (tmBuildHProjT.timeOf q ≤ 4500 * (W + Lv) ∧ tmBuildHProjT.spaceOf q ≤ 250 * (W + Lv)) ∧
    (tmBuildHProjN.timeOf q ≤ 4500 * (W + Lv) ∧ tmBuildHProjN.spaceOf q ≤ 250 * (W + Lv)) ∧
    (tmBuildHProjV.timeOf q ≤ 2500 * (W + Lv) ∧ tmBuildHProjV.spaceOf q ≤ 250 * (W + Lv)) ∧
    (tmBuildHProjPrev.timeOf q ≤ 2500 * (W + Lv) ∧ tmBuildHProjPrev.spaceOf q ≤ 250 * (W + Lv)) ∧
    (tmBuildHProjParam.timeOf q ≤ 1500 * (W + Lv) ∧ tmBuildHProjParam.spaceOf q ≤ 250 * (W + Lv)) := by
  set s := q.1
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.2.1).length + 1
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hTL : (natEnc s.1.2.1).length ≤ W := by dsimp only [W]; omega
  have hNL : (natEnc s.1.2.2).length ≤ W := by dsimp only [W]; omega
  have hVL : (natEnc s.2.1).length ≤ Lv := by dsimp only [Lv]; omega
  have hPrevL : (natEnc s.2.2).length ≤ W := by dsimp only [W]; omega
  have hStL : (buildHStEnc s).length ≤ 14 * (W + Lv) := by
    change (kMaxStEnc s).length ≤ _; rw [kMaxStEnc_length]; omega
  have hStL' : (pairBitEnc nat3Enc nat2Enc s).length ≤ 14 * (W + Lv) := hStL
  have hInL : (pairBitEnc buildHStEnc unitEnc q).length ≤ 30 * (W + Lv) := by
    rw [pairBitEnc_length buildHStEnc unitEnc]; simp only [unitEnc, List.length_nil]; dsimp only [s] at hStL ⊢; omega
  have hN3L : (nat3Enc s.1).length ≤ 10 * (W + Lv) := by rw [nat3Enc_length]; omega
  have hN3L' : (pairBitEnc natEnc nat2Enc s.1).length ≤ 10 * (W + Lv) := hN3L
  have hN2L : (nat2Enc s.1.2).length ≤ 4 * (W + Lv) := by rw [nat2Enc_length]; omega
  have hN2L' : (pairBitEnc natEnc natEnc s.1.2).length ≤ 4 * (W + Lv) := hN2L
  have hS2L : (nat2Enc s.2).length ≤ 4 * (W + Lv) := by rw [nat2Enc_length]; omega
  have hS2L' : (pairBitEnc natEnc natEnc s.2).length ≤ 4 * (W + Lv) := hS2L
  have hST : (TM2Spec.fst buildHStEnc unitEnc).timeOf q ≤ 80 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf, unitEnc, List.length_nil]; dsimp only [s] at hStL ⊢; omega
  have hSS : (TM2Spec.fst buildHStEnc unitEnc).spaceOf q ≤ 80 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf, unitEnc, List.length_nil]; dsimp only [s] at hStL ⊢; omega
  have hFstST : (TM2Spec.fst nat3Enc nat2Enc).timeOf s ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf, nat3Enc_length, nat2Enc_length]; omega
  have hFstSS : (TM2Spec.fst nat3Enc nat2Enc).spaceOf s ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf, nat3Enc_length, nat2Enc_length]; omega
  have hSndST : (TM2Spec.snd nat3Enc nat2Enc).timeOf s ≤ 60 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf, nat3Enc_length, nat2Enc_length]; omega
  have hSndSS : (TM2Spec.snd nat3Enc nat2Enc).spaceOf s ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf, nat3Enc_length, nat2Enc_length]; omega
  have hFst3T : (TM2Spec.fst natEnc nat2Enc).timeOf s.1 ≤ 40 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf, nat2Enc_length]; omega
  have hFst3S : (TM2Spec.fst natEnc nat2Enc).spaceOf s.1 ≤ 30 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf, nat2Enc_length]; omega
  have hSnd3T : (TM2Spec.snd natEnc nat2Enc).timeOf s.1 ≤ 40 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf, nat2Enc_length]; omega
  have hSnd3S : (TM2Spec.snd natEnc nat2Enc).spaceOf s.1 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length]; omega
  have hFst2T : (TM2Spec.fst natEnc natEnc).timeOf s.1.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf]; omega
  have hFst2S : (TM2Spec.fst natEnc natEnc).spaceOf s.1.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf]; omega
  have hSnd2T : (TM2Spec.snd natEnc natEnc).timeOf s.1.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf]; omega
  have hSnd2S : (TM2Spec.snd natEnc natEnc).spaceOf s.1.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf]; omega
  have hV0T : (TM2Spec.fst natEnc natEnc).timeOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_timeOf]; omega
  have hV0S : (TM2Spec.fst natEnc natEnc).spaceOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_fst_spaceOf]; omega
  have hPr0T : (TM2Spec.snd natEnc natEnc).timeOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_timeOf]; omega
  have hPr0S : (TM2Spec.snd natEnc natEnc).spaceOf s.2 ≤ 20 * (W + Lv) := by
    simp only [tm2Spec_snd_spaceOf]; omega
  have hL1q : (natEnc q.1.1.1).length ≤ W := hL1
  have hTLq : (natEnc q.1.1.2.1).length ≤ W := hTL
  have hNLq : (natEnc q.1.1.2.2).length ≤ W := hNL
  have hVLq : (natEnc q.1.2.1).length ≤ Lv := hVL
  have hPrevLq : (natEnc q.1.2.2).length ≤ W := hPrevL
  have hStLq : (buildHStEnc q.1).length ≤ 14 * (W + Lv) := hStL
  have hN3Lq : (nat3Enc q.1.1).length ≤ 10 * (W + Lv) := hN3L
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [tmBuildHProjL, TM2Spec.weaken]
    have h0 : (TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.fst natEnc nat2Enc)).timeOf s ≤ 700 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.fst natEnc nat2Enc) s hFstST hFst3T (l := 25 * (W + Lv)) (by omega)) (by omega)
    exact le_trans (comp_t (TM2Spec.fst buildHStEnc unitEnc) _ q hST h0 (l := 50 * (W + Lv)) (by omega)) (by omega)
  · dsimp only [tmBuildHProjL, TM2Spec.weaken]
    have h0 := comp_s_flat (TM2Spec.fst nat3Enc nat2Enc) (TM2Spec.fst natEnc nat2Enc) s hFstSS hFst3S (l := 25 * (W + Lv)) (s := 100 * (W + Lv))
      (by omega) (by omega) (by omega)
    exact comp_s_flat (TM2Spec.fst buildHStEnc unitEnc) _ q hSS h0 (l := 50 * (W + Lv)) (s := 250 * (W + Lv))
      (by omega) (by omega) (by omega)
  · dsimp only [tmBuildHProjT, TM2Spec.weaken]
    have h1 : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf s.1 ≤ 500 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) s.1 hSnd3T hFst2T (l := 16 * (W + Lv)) (by omega)) (by omega)
    have h0 : (TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) _).timeOf s ≤ 1700 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.fst nat3Enc nat2Enc) _ s hFstST h1 (l := 25 * (W + Lv)) (by omega)) (by omega)
    exact le_trans (comp_t (TM2Spec.fst buildHStEnc unitEnc) _ q hST h0 (l := 50 * (W + Lv)) (by omega)) (by omega)
  · dsimp only [tmBuildHProjT, TM2Spec.weaken]
    have h1 := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) s.1 hSnd3S hFst2S (l := 16 * (W + Lv)) (s := 60 * (W + Lv))
      (by omega) (by omega) (by omega)
    have h0 := comp_s_flat (TM2Spec.fst nat3Enc nat2Enc) _ s hFstSS h1 (l := 25 * (W + Lv)) (s := 120 * (W + Lv))
      (by omega) (by omega) (by omega)
    exact comp_s_flat (TM2Spec.fst buildHStEnc unitEnc) _ q hSS h0 (l := 50 * (W + Lv)) (s := 250 * (W + Lv))
      (by omega) (by omega) (by omega)
  · dsimp only [tmBuildHProjN, TM2Spec.weaken]
    have h1 : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf s.1 ≤ 500 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) s.1 hSnd3T hSnd2T (l := 16 * (W + Lv)) (by omega)) (by omega)
    have h0 : (TM2Spec.comp (TM2Spec.fst nat3Enc nat2Enc) _).timeOf s ≤ 1700 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.fst nat3Enc nat2Enc) _ s hFstST h1 (l := 25 * (W + Lv)) (by omega)) (by omega)
    exact le_trans (comp_t (TM2Spec.fst buildHStEnc unitEnc) _ q hST h0 (l := 50 * (W + Lv)) (by omega)) (by omega)
  · dsimp only [tmBuildHProjN, TM2Spec.weaken]
    have h1 := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) s.1 hSnd3S hSnd2S (l := 16 * (W + Lv)) (s := 60 * (W + Lv))
      (by omega) (by omega) (by omega)
    have h0 := comp_s_flat (TM2Spec.fst nat3Enc nat2Enc) _ s hFstSS h1 (l := 25 * (W + Lv)) (s := 120 * (W + Lv))
      (by omega) (by omega) (by omega)
    exact comp_s_flat (TM2Spec.fst buildHStEnc unitEnc) _ q hSS h0 (l := 50 * (W + Lv)) (s := 250 * (W + Lv))
      (by omega) (by omega) (by omega)
  · dsimp only [tmBuildHProjV, TM2Spec.weaken]
    have h0 : (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf s ≤ 700 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc) s hSndST hV0T (l := 25 * (W + Lv)) (by omega)) (by omega)
    exact le_trans (comp_t (TM2Spec.fst buildHStEnc unitEnc) _ q hST h0 (l := 50 * (W + Lv)) (by omega)) (by omega)
  · dsimp only [tmBuildHProjV, TM2Spec.weaken]
    have h0 := comp_s_flat (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.fst natEnc natEnc) s hSndSS hV0S (l := 25 * (W + Lv)) (s := 100 * (W + Lv))
      (by omega) (by omega) (by omega)
    exact comp_s_flat (TM2Spec.fst buildHStEnc unitEnc) _ q hSS h0 (l := 50 * (W + Lv)) (s := 250 * (W + Lv))
      (by omega) (by omega) (by omega)
  · dsimp only [tmBuildHProjPrev, TM2Spec.weaken]
    have h0 : (TM2Spec.comp (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf s ≤ 700 * (W + Lv) :=
      le_trans (comp_t (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc) s hSndST hPr0T (l := 25 * (W + Lv)) (by omega)) (by omega)
    exact le_trans (comp_t (TM2Spec.fst buildHStEnc unitEnc) _ q hST h0 (l := 50 * (W + Lv)) (by omega)) (by omega)
  · dsimp only [tmBuildHProjPrev, TM2Spec.weaken]
    have h0 := comp_s_flat (TM2Spec.snd nat3Enc nat2Enc) (TM2Spec.snd natEnc natEnc) s hSndSS hPr0S (l := 25 * (W + Lv)) (s := 100 * (W + Lv))
      (by omega) (by omega) (by omega)
    exact comp_s_flat (TM2Spec.fst buildHStEnc unitEnc) _ q hSS h0 (l := 50 * (W + Lv)) (s := 250 * (W + Lv))
      (by omega) (by omega) (by omega)
  · dsimp only [tmBuildHProjParam, TM2Spec.weaken]
    exact le_trans (comp_t (TM2Spec.fst buildHStEnc unitEnc) (TM2Spec.fst nat3Enc nat2Enc) q hST hFstST (l := 55 * (W + Lv)) (by omega)) (by omega)
  · dsimp only [tmBuildHProjParam, TM2Spec.weaken]
    exact comp_s_flat (TM2Spec.fst buildHStEnc unitEnc) (TM2Spec.fst nat3Enc nat2Enc) q hSS hFstSS (l := 55 * (W + Lv)) (s := 250 * (W + Lv))
      (by omega) (by omega) (by omega)

attribute [irreducible] tmBuildHProjL tmBuildHProjT tmBuildHProjN tmBuildHProjV tmBuildHProjPrev tmBuildHProjParam

private noncomputable def tmBuildHCur (M : MulSpec) :
    TM2Spec (pairBitEnc buildHStEnc unitEnc) natEnc (fun q => kMaxBin q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1) :=
  let mArg := TM2Spec.pair (TM2Spec.pair tmBuildHProjL (TM2Spec.pair tmBuildHProjT tmBuildHProjV)) tmBuildHProjN
  let mRaw := TM2Spec.comp mArg (tmKMax M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBuildHCur_cost (M : MulSpec) (q : BuildHSt × Unit) :
    let s := q.1
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.2.1).length + 1
    (tmBuildHCur M).timeOf q ≤
      3 * 10 ^ 26 * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 2 * 10 ^ 8 * W * (W + Lv) ∧
    (tmBuildHCur M).spaceOf q ≤
      50000 * mulSpace M (10 * W + 60) + 5 * 10 ^ 10 * W ^ 2 + 30000 * (W + Lv) := by
  set s := q.1
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.2.1).length + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hWLv : W + Lv ≤ W * (W + Lv) := Nat.le_mul_of_pos_left _ hW1
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hTL : (natEnc s.1.2.1).length ≤ W := by dsimp only [W]; omega
  have hNL : (natEnc s.1.2.2).length ≤ W := by dsimp only [W]; omega
  have hVL : (natEnc s.2.1).length ≤ Lv := by dsimp only [Lv]; omega
  have hPrevL : (natEnc s.2.2).length ≤ W := by dsimp only [W]; omega
  have hStL : (buildHStEnc s).length ≤ 14 * (W + Lv) := by
    change (kMaxStEnc s).length ≤ _; rw [kMaxStEnc_length]; omega
  have hInL : (pairBitEnc buildHStEnc unitEnc q).length ≤ 30 * (W + Lv) := by
    rw [pairBitEnc_length buildHStEnc unitEnc]; simp only [unitEnc, List.length_nil]; dsimp only [s] at hStL ⊢; omega
  have hArgL : (pairBitEnc nat3Enc natEnc ((s.1.1, (s.1.2.1, s.2.1)), s.1.2.2)).length ≤ 14 * (W + Lv) := by
    rw [pairBitEnc_length nat3Enc natEnc, nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hOutL : (natEnc (kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1)).length ≤ W :=
    le_trans (natEnc_length_mono (kMaxBin_le s.1.1 s.1.2.1 s.1.2.2 s.2.1)) hNL
  have hKMaxC := tmKMax_cost M ((s.1.1, (s.1.2.1, s.2.1)), s.1.2.2)
  dsimp only at hKMaxC
  set Wk := max s.1.1 (max (natEnc s.1.2.1).length (natEnc s.1.2.2).length) + 1
  have hWk_le : Wk ≤ W := by dsimp only [Wk, W]; omega
  have hKMaxT : (tmKMax M).timeOf ((s.1.1, (s.1.2.1, s.2.1)), s.1.2.2) ≤
      10 ^ 26 * W ^ 3 * (M0 + W ^ 2) + 6 * 10 ^ 7 * W * (W + Lv) := by
    have h3 : Wk ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left hWk_le 3
    have h2 : Wk ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWk_le 2
    have hm : mulTimeBound M (10 * Wk + 60) ≤ M0 := mulTimeBound_mono M (by omega)
    have hp1 : Wk ^ 3 * (mulTimeBound M (10 * Wk + 60) + Wk ^ 2) ≤ W ^ 3 * (M0 + W ^ 2) :=
      Nat.mul_le_mul h3 (by omega)
    have hp2 : Wk * (Wk + Lv) ≤ W * (W + Lv) := Nat.mul_le_mul hWk_le (by omega)
    have hr1 : 10 ^ 26 * Wk ^ 3 * (mulTimeBound M (10 * Wk + 60) + Wk ^ 2) + 6 * 10 ^ 7 * Wk * (Wk + Lv) =
        10 ^ 26 * (Wk ^ 3 * (mulTimeBound M (10 * Wk + 60) + Wk ^ 2)) + 6 * 10 ^ 7 * (Wk * (Wk + Lv)) := by ring
    have hr2 : 10 ^ 26 * W ^ 3 * (M0 + W ^ 2) + 6 * 10 ^ 7 * W * (W + Lv) =
        10 ^ 26 * (W ^ 3 * (M0 + W ^ 2)) + 6 * 10 ^ 7 * (W * (W + Lv)) := by ring
    rw [hr1] at hKMaxC; rw [hr2]
    have := Nat.mul_le_mul_left (10 ^ 26) hp1
    have := Nat.mul_le_mul_left (6 * 10 ^ 7) hp2
    omega
  have hKMaxS : (tmKMax M).spaceOf ((s.1.1, (s.1.2.1, s.2.1)), s.1.2.2) ≤
      40000 * MS + 4 * 10 ^ 10 * W ^ 2 + 25000 * (W + Lv) := by
    have h2 : Wk ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWk_le 2
    have hms : mulSpace M (10 * Wk + 60) ≤ MS := mulSpace_mono M (by omega)
    have hK2 : (tmKMax M).spaceOf ((s.1.1, (s.1.2.1, s.2.1)), s.1.2.2) ≤
        40000 * mulSpace M (10 * Wk + 60) + 4 * 10 ^ 10 * Wk ^ 2 + 25000 * (Wk + Lv) := hKMaxC.2
    nlinarith only [hK2, h2, hms, hWk_le]
  have hProjs := tmBuildHProjs_cost q
  have hLT : tmBuildHProjL.timeOf q ≤ 2500 * (W + Lv) := hProjs.1.1
  have hLS : tmBuildHProjL.spaceOf q ≤ 250 * (W + Lv) := hProjs.1.2
  have hTT : tmBuildHProjT.timeOf q ≤ 4500 * (W + Lv) := hProjs.2.1.1
  have hTS : tmBuildHProjT.spaceOf q ≤ 250 * (W + Lv) := hProjs.2.1.2
  have hNT : tmBuildHProjN.timeOf q ≤ 4500 * (W + Lv) := hProjs.2.2.1.1
  have hNS : tmBuildHProjN.spaceOf q ≤ 250 * (W + Lv) := hProjs.2.2.1.2
  have hVT : tmBuildHProjV.timeOf q ≤ 2500 * (W + Lv) := hProjs.2.2.2.1.1
  have hVS : tmBuildHProjV.spaceOf q ≤ 250 * (W + Lv) := hProjs.2.2.2.1.2
  dsimp only [s] at hL1 hTL hNL hVL hPrevL hStL hArgL hOutL
  dsimp only [tmBuildHCur, TM2Spec.weaken]
  constructor
  · have hTVt := pair_t tmBuildHProjT tmBuildHProjV q hTT hVT (l := 35 * (W + Lv)) (by omega)
    have hLTVt := pair_t tmBuildHProjL _ q hLT hTVt (l := 40 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
    have hArgt := pair_t _ tmBuildHProjN q hLTVt hNT (l := 45 * (W + Lv))
      (by rw [pairBitEnc_length natEnc nat2Enc, pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
    have hAll := comp_t _ (tmKMax M) q hArgt hKMaxT (l := 50 * (W + Lv))
      (by change (pairBitEnc buildHStEnc unitEnc q).length +
            (pairBitEnc nat3Enc natEnc ((q.1.1.1, (q.1.1.2.1, q.1.2.1)), q.1.1.2.2)).length +
            (natEnc (kMaxBin q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1)).length + 1 ≤ _; omega)
    have hr1 : 10 ^ 26 * W ^ 3 * (M0 + W ^ 2) + 6 * 10 ^ 7 * W * (W + Lv) =
        10 ^ 26 * (W ^ 3 * (M0 + W ^ 2)) + 6 * 10 ^ 7 * (W * (W + Lv)) := by ring
    have hr3 : 3 * 10 ^ 26 * W ^ 3 * (M0 + W ^ 2) + 2 * 10 ^ 8 * W * (W + Lv) =
        3 * 10 ^ 26 * (W ^ 3 * (M0 + W ^ 2)) + 2 * 10 ^ 8 * (W * (W + Lv)) := by ring
    rw [hr1] at hAll; rw [hr3]
    exact le_trans hAll (by omega)
  · have hTVs := pair_s_flat tmBuildHProjT tmBuildHProjV q hTS hVS (l := 35 * (W + Lv)) (s := 450 * (W + Lv))
      (by omega) (by omega) (by omega)
    have hLTVs := pair_s_flat tmBuildHProjL _ q hLS hTVs (l := 40 * (W + Lv)) (s := 650 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hArgs := pair_s_flat _ tmBuildHProjN q hLTVs hNS (l := 45 * (W + Lv)) (s := 900 * (W + Lv))
      (by rw [pairBitEnc_length natEnc nat2Enc, pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    exact comp_s_flat _ (tmKMax M) q hArgs hKMaxS (l := 50 * (W + Lv))
      (s := 50000 * MS + 5 * 10 ^ 10 * W ^ 2 + 30000 * (W + Lv))
      (by change (pairBitEnc buildHStEnc unitEnc q).length +
            (pairBitEnc nat3Enc natEnc ((q.1.1.1, (q.1.1.2.1, q.1.2.1)), q.1.1.2.2)).length +
            (natEnc (kMaxBin q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1)).length + 1 ≤ _; omega)
      (by omega) (by omega)

attribute [irreducible] tmBuildHCur

private noncomputable def tmBuildHEmit (M : MulSpec) :
    TM2Spec (pairBitEnc buildHStEnc unitEnc) (listBitEnc natEnc)
      (fun q => [kMaxBin q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 - q.1.2.2]) :=
  let mRaw := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair (tmBuildHCur M) tmBuildHProjPrev) tmNatSub) (tmSingleton natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmBuildHNextSt (M : MulSpec) :
    TM2Spec (pairBitEnc buildHStEnc unitEnc) buildHStEnc
      (fun q => (q.1.1, (q.1.2.1 + 1, kMaxBin q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1))) :=
  let mV1 := TM2Spec.comp (TM2Spec.pair tmBuildHProjV (TM2Spec.const (pairBitEnc buildHStEnc unitEnc) natEnc 1)) tmNatAdd
  let mRaw := TM2Spec.pair tmBuildHProjParam (TM2Spec.pair mV1 (tmBuildHCur M))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBuildHEmit_cost (M : MulSpec) (q : BuildHSt × Unit) :
    let s := q.1
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.2.1).length + 1
    (tmBuildHEmit M).timeOf q ≤
      4 * 10 ^ 27 * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 2 * 10 ^ 9 * W * (W + Lv) ∧
    (tmBuildHEmit M).spaceOf q ≤
      56000 * mulSpace M (10 * W + 60) + 56 * 10 ^ 9 * W ^ 2 + 36000 * (W + Lv) := by
  set s := q.1
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.2.1).length + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hWLv : W + Lv ≤ W * (W + Lv) := Nat.le_mul_of_pos_left _ hW1
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hTL : (natEnc s.1.2.1).length ≤ W := by dsimp only [W]; omega
  have hNL : (natEnc s.1.2.2).length ≤ W := by dsimp only [W]; omega
  have hVL : (natEnc s.2.1).length ≤ Lv := by dsimp only [Lv]; omega
  have hPrevL : (natEnc s.2.2).length ≤ W := by dsimp only [W]; omega
  have hCurL : (natEnc (kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1)).length ≤ W :=
    le_trans (natEnc_length_mono (kMaxBin_le s.1.1 s.1.2.1 s.1.2.2 s.2.1)) hNL
  have hDiffL : (natEnc (kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1 - s.2.2)).length ≤ W :=
    le_trans (natEnc_length_sub_le _ _) hCurL
  have hStL : (buildHStEnc s).length ≤ 14 * (W + Lv) := by
    change (kMaxStEnc s).length ≤ _; rw [kMaxStEnc_length]; omega
  have hInL : (pairBitEnc buildHStEnc unitEnc q).length ≤ 30 * (W + Lv) := by
    rw [pairBitEnc_length buildHStEnc unitEnc]; simp only [unitEnc, List.length_nil]; dsimp only [s] at hStL ⊢; omega
  have hEmitL : (listBitEnc natEnc [kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1 - s.2.2]).length ≤ 4 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hCurC := tmBuildHCur_cost M q
  have hCurT : (tmBuildHCur M).timeOf q ≤ 3 * 10 ^ 26 * W ^ 3 * (M0 + W ^ 2) + 2 * 10 ^ 8 * W * (W + Lv) := hCurC.1
  have hCurS : (tmBuildHCur M).spaceOf q ≤ 50000 * MS + 5 * 10 ^ 10 * W ^ 2 + 30000 * (W + Lv) := hCurC.2
  have hProjs := tmBuildHProjs_cost q
  have hPrT : tmBuildHProjPrev.timeOf q ≤ 2500 * (W + Lv) := hProjs.2.2.2.2.1.1
  have hPrS : tmBuildHProjPrev.spaceOf q ≤ 250 * (W + Lv) := hProjs.2.2.2.2.1.2
  dsimp only [s] at hL1 hTL hNL hVL hPrevL hCurL hDiffL hStL hEmitL
  dsimp only [tmBuildHEmit, TM2Spec.weaken]
  constructor
  · have hSubP := pair_t (tmBuildHCur M) tmBuildHProjPrev q hCurT hPrT (l := 35 * (W + Lv)) (by omega)
    have hSubT := comp_t _ tmNatSub q hSubP (tmNatSub_timeOf_le (kMaxBin q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1, q.1.2.2)) (l := 40 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
    have hAll := comp_t _ (tmSingleton natEnc) q hSubT (tmSingleton_cost natEnc (kMaxBin q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 - q.1.2.2)).1 (l := 40 * (W + Lv))
      (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hr3 : 3 * 10 ^ 26 * W ^ 3 * (M0 + W ^ 2) + 2 * 10 ^ 8 * W * (W + Lv) =
        3 * 10 ^ 26 * (W ^ 3 * (M0 + W ^ 2)) + 2 * 10 ^ 8 * (W * (W + Lv)) := by ring
    have hr4 : 4 * 10 ^ 27 * W ^ 3 * (M0 + W ^ 2) + 2 * 10 ^ 9 * W * (W + Lv) =
        4 * 10 ^ 27 * (W ^ 3 * (M0 + W ^ 2)) + 2 * 10 ^ 9 * (W * (W + Lv)) := by ring
    rw [hr3] at hAll; rw [hr4]
    exact le_trans hAll (by dsimp only [Prod.fst, Prod.snd]; omega)
  · have hSubP := pair_s_flat (tmBuildHCur M) tmBuildHProjPrev q hCurS hPrS (l := 35 * (W + Lv))
      (s := 52000 * MS + 52 * 10 ^ 9 * W ^ 2 + 32000 * (W + Lv)) (by omega) (by omega) (by omega)
    have hSubS := comp_s_flat _ tmNatSub q hSubP (tmNatSub_spaceOf_le (kMaxBin q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1, q.1.2.2)) (l := 40 * (W + Lv))
      (s := 54000 * MS + 54 * 10 ^ 9 * W ^ 2 + 34000 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
    exact comp_s_flat _ (tmSingleton natEnc) q hSubS (tmSingleton_cost natEnc (kMaxBin q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 - q.1.2.2)).2 (l := 40 * (W + Lv))
      (s := 56000 * MS + 56 * 10 ^ 9 * W ^ 2 + 36000 * (W + Lv))
      (by omega) (by omega) (by omega)

private lemma tmBuildHNextSt_cost (M : MulSpec) (q : BuildHSt × Unit) :
    let s := q.1
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.2.1).length + 1
    (tmBuildHNextSt M).timeOf q ≤
      4 * 10 ^ 27 * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 2 * 10 ^ 9 * W * (W + Lv) ∧
    (tmBuildHNextSt M).spaceOf q ≤
      56000 * mulSpace M (10 * W + 60) + 56 * 10 ^ 9 * W ^ 2 + 36000 * (W + Lv) := by
  set s := q.1
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.2.1).length + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hWLv : W + Lv ≤ W * (W + Lv) := Nat.le_mul_of_pos_left _ hW1
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hTL : (natEnc s.1.2.1).length ≤ W := by dsimp only [W]; omega
  have hNL : (natEnc s.1.2.2).length ≤ W := by dsimp only [W]; omega
  have hVL : (natEnc s.2.1).length ≤ Lv := by dsimp only [Lv]; omega
  have hPrevL : (natEnc s.2.2).length ≤ W := by dsimp only [W]; omega
  have hCurL : (natEnc (kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1)).length ≤ W :=
    le_trans (natEnc_length_mono (kMaxBin_le s.1.1 s.1.2.1 s.1.2.2 s.2.1)) hNL
  have hV1L : (natEnc (s.2.1 + 1)).length ≤ Lv := le_trans (natEnc_length_succ_le s.2.1) (by dsimp only [Lv]; omega)
  have hStL : (buildHStEnc s).length ≤ 14 * (W + Lv) := by
    change (kMaxStEnc s).length ≤ _; rw [kMaxStEnc_length]; omega
  have hInL : (pairBitEnc buildHStEnc unitEnc q).length ≤ 30 * (W + Lv) := by
    rw [pairBitEnc_length buildHStEnc unitEnc]; simp only [unitEnc, List.length_nil]; dsimp only [s] at hStL ⊢; omega
  have hN3L : (nat3Enc s.1).length ≤ 10 * (W + Lv) := by rw [nat3Enc_length]; omega
  have hConst1T : (TM2Spec.const (pairBitEnc buildHStEnc unitEnc) natEnc 1).timeOf q ≤ 150 * (W + Lv) := by
    simp only [tm2Spec_const_timeOf]; omega
  have hConst1S : (TM2Spec.const (pairBitEnc buildHStEnc unitEnc) natEnc 1).spaceOf q ≤ 40 * (W + Lv) := by
    simp only [tm2Spec_const_spaceOf, h1L]; omega
  have hCurC := tmBuildHCur_cost M q
  have hCurT : (tmBuildHCur M).timeOf q ≤ 3 * 10 ^ 26 * W ^ 3 * (M0 + W ^ 2) + 2 * 10 ^ 8 * W * (W + Lv) := hCurC.1
  have hCurS : (tmBuildHCur M).spaceOf q ≤ 50000 * MS + 5 * 10 ^ 10 * W ^ 2 + 30000 * (W + Lv) := hCurC.2
  have hProjs := tmBuildHProjs_cost q
  have hVT : tmBuildHProjV.timeOf q ≤ 2500 * (W + Lv) := hProjs.2.2.2.1.1
  have hVS : tmBuildHProjV.spaceOf q ≤ 250 * (W + Lv) := hProjs.2.2.2.1.2
  have hParT : tmBuildHProjParam.timeOf q ≤ 1500 * (W + Lv) := hProjs.2.2.2.2.2.1
  have hParS : tmBuildHProjParam.spaceOf q ≤ 250 * (W + Lv) := hProjs.2.2.2.2.2.2
  dsimp only [s] at hL1 hTL hNL hVL hPrevL hCurL hV1L hStL hN3L
  dsimp only [tmBuildHNextSt, TM2Spec.weaken]
  constructor
  · have hV1p : (TM2Spec.pair tmBuildHProjV (TM2Spec.const (pairBitEnc buildHStEnc unitEnc) natEnc 1)).timeOf q ≤ 7000 * (W + Lv) :=
      le_trans (pair_t tmBuildHProjV (TM2Spec.const (pairBitEnc buildHStEnc unitEnc) natEnc 1) q hVT hConst1T (l := 35 * (W + Lv))
        (by rw [h1L]; omega)) (by omega)
    have hV1T : (TM2Spec.comp (TM2Spec.pair tmBuildHProjV (TM2Spec.const (pairBitEnc buildHStEnc unitEnc) natEnc 1)) tmNatAdd).timeOf q ≤ 16000 * (W + Lv) := by
      refine le_trans (comp_t _ tmNatAdd q hV1p (tmNatAdd_timeOf_le (q.1.2.1, 1)) (l := 40 * (W + Lv)) ?_) ?_
      · rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega
      · dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega
    have hNSt1 := pair_t _ (tmBuildHCur M) q hV1T hCurT (l := 35 * (W + Lv)) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hAll := pair_t tmBuildHProjParam _ q hParT hNSt1 (l := 50 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
    have hr3 : 3 * 10 ^ 26 * W ^ 3 * (M0 + W ^ 2) + 2 * 10 ^ 8 * W * (W + Lv) =
        3 * 10 ^ 26 * (W ^ 3 * (M0 + W ^ 2)) + 2 * 10 ^ 8 * (W * (W + Lv)) := by ring
    have hr4 : 4 * 10 ^ 27 * W ^ 3 * (M0 + W ^ 2) + 2 * 10 ^ 9 * W * (W + Lv) =
        4 * 10 ^ 27 * (W ^ 3 * (M0 + W ^ 2)) + 2 * 10 ^ 9 * (W * (W + Lv)) := by ring
    rw [hr3] at hAll; rw [hr4]
    exact le_trans hAll (by omega)
  · have hV1p := pair_s_flat tmBuildHProjV (TM2Spec.const (pairBitEnc buildHStEnc unitEnc) natEnc 1) q hVS hConst1S
      (l := 35 * (W + Lv)) (s := 450 * (W + Lv)) (by rw [h1L]; omega) (by omega) (by omega)
    have hV1S := comp_s_flat _ tmNatAdd q hV1p (tmNatAdd_spaceOf_le (q.1.2.1, 1))
      (l := 40 * (W + Lv)) (s := 600 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    have hNSt1 := pair_s_flat _ (tmBuildHCur M) q hV1S hCurS (l := 35 * (W + Lv))
      (s := 52000 * MS + 52 * 10 ^ 9 * W ^ 2 + 32000 * (W + Lv)) (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    exact pair_s_flat tmBuildHProjParam _ q hParS hNSt1 (l := 50 * (W + Lv))
      (s := 56000 * MS + 56 * 10 ^ 9 * W ^ 2 + 36000 * (W + Lv))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)

attribute [irreducible] tmBuildHEmit tmBuildHNextSt

private noncomputable def tmBuildHStep (M : MulSpec) :
    TM2Spec (pairBitEnc buildHStEnc unitEnc) (pairBitEnc (listBitEnc natEnc) buildHStEnc) buildHStepFn :=
  let mRaw := TM2Spec.pair (tmBuildHEmit M) (tmBuildHNextSt M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBuildHStep_cost (M : MulSpec) (q : BuildHSt × Unit) :
    let s := q.1
    let W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1
    let Lv := (natEnc s.2.1).length + 1
    (tmBuildHStep M).timeOf q ≤
      2 * 10 ^ 28 * W ^ 3 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 10 ^ 10 * W * (W + Lv) ∧
    (tmBuildHStep M).spaceOf q ≤
      60000 * mulSpace M (10 * W + 60) + 6 * 10 ^ 10 * W ^ 2 + 40000 * (W + Lv) := by
  set s := q.1
  set W := max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1
  set Lv := (natEnc s.2.1).length + 1
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hLv1 : 1 ≤ Lv := by dsimp only [Lv]; omega
  have hWLv : W + Lv ≤ W * (W + Lv) := Nat.le_mul_of_pos_left _ hW1
  have hL1 : (natEnc s.1.1).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hTL : (natEnc s.1.2.1).length ≤ W := by dsimp only [W]; omega
  have hNL : (natEnc s.1.2.2).length ≤ W := by dsimp only [W]; omega
  have hVL : (natEnc s.2.1).length ≤ Lv := by dsimp only [Lv]; omega
  have hPrevL : (natEnc s.2.2).length ≤ W := by dsimp only [W]; omega
  have hCurL : (natEnc (kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1)).length ≤ W :=
    le_trans (natEnc_length_mono (kMaxBin_le s.1.1 s.1.2.1 s.1.2.2 s.2.1)) hNL
  have hDiffL : (natEnc (kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1 - s.2.2)).length ≤ W :=
    le_trans (natEnc_length_sub_le _ _) hCurL
  have hV1L : (natEnc (s.2.1 + 1)).length ≤ Lv := le_trans (natEnc_length_succ_le s.2.1) (by dsimp only [Lv]; omega)
  have hStL : (buildHStEnc s).length ≤ 14 * (W + Lv) := by
    change (kMaxStEnc s).length ≤ _; rw [kMaxStEnc_length]; omega
  have hNextStL : (buildHStEnc (s.1, (s.2.1 + 1, kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1))).length ≤ 16 * (W + Lv) := by
    change (kMaxStEnc _).length ≤ _; rw [kMaxStEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hEmitL : (listBitEnc natEnc [kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1 - s.2.2]).length ≤ 4 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hInL : (pairBitEnc buildHStEnc unitEnc q).length ≤ 30 * (W + Lv) := by
    rw [pairBitEnc_length buildHStEnc unitEnc]; simp only [unitEnc, List.length_nil]; dsimp only [s] at hStL ⊢; omega
  have hEmC := tmBuildHEmit_cost M q
  have hNsC := tmBuildHNextSt_cost M q
  have hEmT : (tmBuildHEmit M).timeOf q ≤ 4 * 10 ^ 27 * W ^ 3 * (M0 + W ^ 2) + 2 * 10 ^ 9 * W * (W + Lv) := hEmC.1
  have hEmS : (tmBuildHEmit M).spaceOf q ≤ 56000 * MS + 56 * 10 ^ 9 * W ^ 2 + 36000 * (W + Lv) := hEmC.2
  have hNsT : (tmBuildHNextSt M).timeOf q ≤ 4 * 10 ^ 27 * W ^ 3 * (M0 + W ^ 2) + 2 * 10 ^ 9 * W * (W + Lv) := hNsC.1
  have hNsS : (tmBuildHNextSt M).spaceOf q ≤ 56000 * MS + 56 * 10 ^ 9 * W ^ 2 + 36000 * (W + Lv) := hNsC.2
  dsimp only [s] at hL1 hTL hNL hVL hPrevL hCurL hDiffL hV1L hStL hNextStL hEmitL
  dsimp only [tmBuildHStep, TM2Spec.weaken]
  constructor
  · have hAll := pair_t (tmBuildHEmit M) (tmBuildHNextSt M) q hEmT hNsT (l := 55 * (W + Lv)) (by omega)
    have hr4 : 4 * 10 ^ 27 * W ^ 3 * (M0 + W ^ 2) + 2 * 10 ^ 9 * W * (W + Lv) =
        4 * 10 ^ 27 * (W ^ 3 * (M0 + W ^ 2)) + 2 * 10 ^ 9 * (W * (W + Lv)) := by ring
    have hr10 : 2 * 10 ^ 28 * W ^ 3 * (M0 + W ^ 2) + 10 ^ 10 * W * (W + Lv) =
        2 * 10 ^ 28 * (W ^ 3 * (M0 + W ^ 2)) + 10 ^ 10 * (W * (W + Lv)) := by ring
    rw [hr4] at hAll; rw [hr10]
    exact le_trans hAll (by omega)
  · exact pair_s_flat (tmBuildHEmit M) (tmBuildHNextSt M) q hEmS hNsS (l := 55 * (W + Lv))
      (s := 60000 * MS + 6 * 10 ^ 10 * W ^ 2 + 40000 * (W + Lv))
      (by omega) (by omega) (by omega)

attribute [irreducible] tmBuildHStep

private noncomputable def tmBuildHPrep (M : MulSpec) :
    TM2Spec nat3Enc (pairBitEnc buildHStEnc (listBitEnc unitEnc))
      (fun p => ((p, (0, 0)), List.replicate (logApprox p.1 p.2.1 p.2.2 + 1) ())) :=
  let mInitSt := TM2Spec.pair (TM2Spec.id nat3Enc) (TM2Spec.const nat3Enc nat2Enc (0, 0))
  let mD1 := TM2Spec.comp (TM2Spec.pair (tmLogApprox M) (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd
  let mUnits := TM2Spec.comp mD1 tmNatToUnits
  let mRaw := TM2Spec.pair mInitSt mUnits
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBuildHPrep_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
    let D := logApprox p.1 p.2.1 p.2.2
    (tmBuildHPrep M).timeOf p ≤
      2 * 10 ^ 24 * W ^ 2 * (mulTimeBound M (10 * W + 60) + W ^ 2) + 500000 * (D + 2) * W ∧
    (tmBuildHPrep M).spaceOf p ≤
      15000 * mulSpace M (10 * W + 60) + 15 * 10 ^ 9 * W ^ 2 + 100 * (D + 2) := by
  set L := p.1; set T := p.2.1; set n := p.2.2
  set W := max L (max (natEnc T).length (natEnc n).length) + 1
  set D := logApprox L T n
  set M0 := mulTimeBound M (10 * W + 60)
  set MS := mulSpace M (10 * W + 60)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hL1 : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hDL : (natEnc D).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T n)
    have h2 := natEnc_length_mul_le T (Nat.log 2 n + 1)
    have h3 : Nat.log 2 n ≤ (natEnc n).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 n + 1)).length ≤ (natEnc n).length + 1 :=
      le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [D, W]; omega
  have hD1L : (natEnc (D + 1)).length ≤ 3 * W :=
    le_trans (natEnc_length_succ_le D) (by omega)
  have hInL : (nat3Enc p).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [L, T, n, W] at hL1 ⊢; omega
  have hStL : (buildHStEnc (p, (0, 0))).length ≤ 24 * W := by
    change (kMaxStEnc (p, (0, 0))).length ≤ _; rw [kMaxStEnc_length, h0L]; dsimp only [L, T, n, W] at hL1 ⊢; omega
  have hUL : (listBitEnc unitEnc (List.replicate (D + 1) ())).length = 2 * (D + 1) :=
    listBitEnc_unitEnc_replicate (D + 1)
  have hD2W : D + 2 ≤ (D + 2) * W := Nat.le_mul_of_pos_right _ hW1
  have hW_D2W : W ≤ (D + 2) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hLogT : (tmLogApprox M).timeOf p ≤ 10 ^ 23 * W ^ 2 * (M0 + W ^ 2) := tmLogApprox_timeOf_le M p
  have hLogS : (tmLogApprox M).spaceOf p ≤ 10000 * MS + 10 ^ 10 * W ^ 2 := tmLogApprox_spaceOf_le M p
  dsimp only [tmBuildHPrep, TM2Spec.weaken]
  constructor
  · have hInitT : (TM2Spec.pair (TM2Spec.id nat3Enc) (TM2Spec.const nat3Enc nat2Enc (0, 0))).timeOf p ≤ 800 * W := by
      have hp := pair_t (TM2Spec.id nat3Enc) (TM2Spec.const nat3Enc nat2Enc (0, 0)) p le_rfl le_rfl (l := 25 * W)
        (by rw [nat2Enc_length, h0L]; dsimp only [W] at hInL ⊢; omega)
      simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf] at hp
      exact le_trans hp (by omega)
    have hC1T : (TM2Spec.const nat3Enc natEnc 1).timeOf p ≤ 60 * W := by
      simp only [tm2Spec_const_timeOf]; omega
    have hD1p := pair_t (tmLogApprox M) (TM2Spec.const nat3Enc natEnc 1) p hLogT hC1T (l := 16 * W)
      (by rw [h1L]; dsimp only [D, L, T, n, W] at hInL hDL ⊢; omega)
    have hD1T := comp_t _ tmNatAdd p hD1p (tmNatAdd_timeOf_le (D, 1)) (l := 25 * W)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]
          dsimp only [D, L, T, n, W] at hInL hDL hD1L ⊢; omega)
    have hUT_raw : tmNatToUnits.timeOf (D + 1) ≤ 104000 * (D + 2) * W := by
      have ht := tmNatToUnits_timeOf_le (D + 1)
      have h1 : (D + 1 + 1) * ((natEnc (D + 1)).length + 1) ≤ (D + 2) * (4 * W) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hr1 : 26000 * (D + 1 + 1) * ((natEnc (D + 1)).length + 1) =
          26000 * ((D + 1 + 1) * ((natEnc (D + 1)).length + 1)) := by ring
      have hr2 : 104000 * (D + 2) * W = 26000 * ((D + 2) * (4 * W)) := by ring
      rw [hr1] at ht; rw [hr2]; exact le_trans ht (Nat.mul_le_mul_left _ h1)
    have hUT := comp_t _ tmNatToUnits p hD1T hUT_raw (l := 20 * W + 2 * (D + 2))
      (by dsimp only [D, L, T, n] at hInL hD1L hUL ⊢; rw [hUL]; omega)
    have hAll := pair_t _ _ p hInitT hUT (l := 40 * W + 2 * (D + 2))
      (by change (nat3Enc p).length + (buildHStEnc (p, (0, 0))).length + (listBitEnc unitEnc (List.replicate (D + 1) ())).length + 1 ≤ _
          rw [hUL]; omega)
    have hr1 : 10 ^ 23 * W ^ 2 * (M0 + W ^ 2) = 10 ^ 23 * (W ^ 2 * (M0 + W ^ 2)) := by ring
    have hr2 : 2 * 10 ^ 24 * W ^ 2 * (M0 + W ^ 2) = 2 * 10 ^ 24 * (W ^ 2 * (M0 + W ^ 2)) := by ring
    have hr3 : 104000 * (D + 2) * W = 104000 * ((D + 2) * W) := by ring
    have hr4 : 500000 * (D + 2) * W = 500000 * ((D + 2) * W) := by ring
    rw [hr1, hr3] at hAll; rw [hr2, hr4]
    exact le_trans hAll (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
  · have hInitS := pair_s_flat (TM2Spec.id nat3Enc) (TM2Spec.const nat3Enc nat2Enc (0, 0)) p le_rfl le_rfl
      (l := 25 * W) (s := 150 * W)
      (by rw [nat2Enc_length, h0L]; dsimp only [W] at hInL ⊢; omega)
      (by simp only [tm2Spec_id_spaceOf]; omega)
      (by simp only [tm2Spec_const_spaceOf, nat2Enc_length, h0L]; omega)
    have hC1S : (TM2Spec.const nat3Enc natEnc 1).spaceOf p ≤ 20 * W := by
      simp only [tm2Spec_const_spaceOf, h1L]; omega
    have hD1p := pair_s_flat (tmLogApprox M) (TM2Spec.const nat3Enc natEnc 1) p hLogS hC1S
      (l := 16 * W) (s := 11000 * MS + 11 * 10 ^ 9 * W ^ 2)
      (by rw [h1L]; dsimp only [D, L, T, n, W] at hInL hDL ⊢; omega)
      (by omega) (by omega)
    have hD1S := comp_s_flat _ tmNatAdd p hD1p (tmNatAdd_spaceOf_le (D, 1))
      (l := 25 * W) (s := 12000 * MS + 12 * 10 ^ 9 * W ^ 2)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]
          dsimp only [D, L, T, n, W] at hInL hDL hD1L ⊢; omega)
      (by omega) (by dsimp only [D, L, T, n] at hDL ⊢; rw [h1L]; omega)
    have hUS_raw : tmNatToUnits.spaceOf (D + 1) ≤ 2500 * W + 4 * (D + 2) := by
      have hs := tmNatToUnits_spaceOf_le (D + 1); omega
    have hUS := comp_s_flat _ tmNatToUnits p hD1S hUS_raw
      (l := 20 * W + 2 * (D + 2)) (s := 13000 * MS + 13 * 10 ^ 9 * W ^ 2 + 20 * (D + 2))
      (by dsimp only [D, L, T, n] at hInL hD1L hUL ⊢; rw [hUL]; omega)
      (by omega) (by omega)
    exact pair_s_flat _ _ p hInitS hUS
      (l := 40 * W + 2 * (D + 2)) (s := 15000 * MS + 15 * 10 ^ 9 * W ^ 2 + 100 * (D + 2))
      (by change (nat3Enc p).length + (buildHStEnc (p, (0, 0))).length + (listBitEnc unitEnc (List.replicate (D + 1) ())).length + 1 ≤ _
          rw [hUL]; omega)
      (by omega) (by omega)

attribute [irreducible] tmBuildHPrep

/-- Compute the coefficient list `buildH L T n` of `H(Z) = ∑_{k=1}^n Z^{logApprox L T k}` on `FinTM2`
in `O((D + 1) * W^3 * (mulTimeBound M (10*W+60) + W^2))` time and
`O((D + 1) * W + mulSpace M (10*W+60) + W^2)` space. -/
noncomputable def tmBuildH (M : MulSpec) :
    TM2Spec nat3Enc (listBitEnc natEnc) (fun p => buildH p.1 p.2.1 p.2.2) :=
  let mScan := TM2Spec.comp (tmBuildHPrep M) (tmListScanStream (tmBuildHStep M))
  let mRev := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd buildHStEnc (listBitEnc natEnc)))
    (tmListReverse natEnc)
  mRev.weaken (fun p => by
    change (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (logApprox p.1 p.2.1 p.2.2 + 1) ())).2.reverse =
      buildH p.1 p.2.1 p.2.2
    exact listScanRev_buildHStep_eq p.1 p.2.1 p.2.2)
    mRev.timeOf mRev.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmBuildH_timeOf_le (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
    (tmBuildH M).timeOf p ≤
      10 ^ 30 * (logApprox p.1 p.2.1 p.2.2 + 1) * W ^ 3 *
        (mulTimeBound M (10 * W + 60) + W ^ 2) := by
  set L := p.1; set T := p.2.1; set n := p.2.2
  set W := max L (max (natEnc T).length (natEnc n).length) + 1
  set D := logApprox L T n
  set M0 := mulTimeBound M (10 * W + 60)
  set U := W ^ 3 * (M0 + W ^ 2)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW1, hWleW2]
  have hW2_U : W ^ 2 * (M0 + W ^ 2) ≤ U := Nat.mul_le_mul_right _ hW2leW3
  have hW3_U : W ^ 3 ≤ U := le_trans (by omega) (Nat.mul_le_mul_left (W ^ 3) (show 1 ≤ M0 + W ^ 2 by nlinarith only [hW1]))
  have hW2_le_U : W ^ 2 ≤ U := le_trans hW2leW3 hW3_U
  have hW_le_U : W ≤ U := le_trans hWleW2 hW2_le_U
  have hL1 : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hDL : (natEnc D).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T n)
    have h2 := natEnc_length_mul_le T (Nat.log 2 n + 1)
    have h3 : Nat.log 2 n ≤ (natEnc n).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 n + 1)).length ≤ (natEnc n).length + 1 :=
      le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [D, W]; omega
  have hD1L : (natEnc (D + 1)).length ≤ 3 * W := le_trans (natEnc_length_succ_le D) (by omega)
  have hInL : (nat3Enc p).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [L, T, n, W] at hL1 ⊢; omega
  have hUL : (listBitEnc unitEnc (List.replicate (D + 1) ())).length = 2 * (D + 1) :=
    listBitEnc_unitEnc_replicate (D + 1)
  have hOutL : (listBitEnc natEnc (buildH L T n)).length ≤ (D + 1) * (2 * W + 2) := by
    have h := listBitEnc_length_le_mul natEnc (xs := buildH L T n) (W := W)
      (fun c hc => le_trans (natEnc_length_mono (buildH_mem_le hc)) (by dsimp only [W]; omega))
    rw [buildH_length] at h; exact h
  have hRevEq : (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).2.reverse = buildH L T n :=
    listScanRev_buildHStep_eq L T n
  have hRevL : (listBitEnc natEnc (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).2).length ≤
      (D + 1) * (2 * W + 2) := by
    rw [← listBitEnc_reverse_length, hRevEq]; exact hOutL
  have hInv : ∀ (m : ℕ) (s : BuildHSt),
      s.1 = p → s.2.1 + m ≤ D + 1 → s.2.2 ≤ n →
      let sf := (listScanRev buildHStepFn s (List.replicate m ())).1
      sf.1 = p ∧ sf.2.1 = s.2.1 + m ∧ sf.2.2 ≤ n := by
    intro m; induction m with
    | zero => intro s h1 _ h3; simp [listScanRev, h1, h3]
    | succ m ih =>
      intro s h1 h2 h3
      rw [List.replicate_succ, listScanRev]
      have hnext : (buildHStepFn (s, ())).2 = (s.1, (s.2.1 + 1, kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1)) := rfl
      rw [hnext]
      have hkm : kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1 ≤ n := by rw [h1]; exact kMaxBin_le L T n _
      rcases ih (s.1, (s.2.1 + 1, kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1)) h1 (by dsimp only [Prod.fst, Prod.snd]; omega) hkm with ⟨ha, hb, hc⟩
      exact ⟨ha, by dsimp only [Prod.fst, Prod.snd] at hb ⊢; omega, hc⟩
  have hSf := hInv (D + 1) (p, (0, 0)) rfl (by dsimp only [Prod.fst, Prod.snd]; omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
  have hSfL : (buildHStEnc (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).1).length ≤ 30 * W := by
    change (kMaxStEnc _).length ≤ _; rw [kMaxStEnc_length, hSf.1, hSf.2.1]
    have hprevL : (natEnc (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).1.2.2).length ≤ (natEnc n).length :=
      natEnc_length_mono hSf.2.2
    dsimp only [Prod.fst, Prod.snd] at hprevL ⊢
    rw [zero_add]
    dsimp only [L, T, n, W] at hL1 hD1L hprevL ⊢; omega
  have hInitStL : (buildHStEnc (p, (0, 0))).length ≤ 24 * W := by
    change (kMaxStEnc (p, (0, 0))).length ≤ _; rw [kMaxStEnc_length, h0L]; dsimp only [L, T, n, W] at hL1 ⊢; omega
  have hScanStep := listScanTime_le_indexed buildHStEnc unitEnc natEnc buildHStepFn (tmBuildHStep M).timeOf
    (fun k s => s.1 = p ∧ s.2.1 + k ≤ D + 1 ∧ s.2.2 ≤ n)
    (5 * 10 ^ 28 * U)
    (fun k s () ⟨hs1, hsv, hsprev⟩ => by
      have hst := tmBuildHStep_cost M (s, ())
      dsimp only at hst
      have hprevL : (natEnc s.2.2).length ≤ (natEnc n).length := natEnc_length_mono hsprev
      have hWs : max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1 = W := by
        rw [hs1]; dsimp only [L, T, n, W] at hprevL ⊢; omega
      have hLvs : (natEnc s.2.1).length + 1 ≤ 4 * W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (by omega : s.2.1 ≤ D + 1)) 1) (by omega)
      have hcur : kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1 ≤ n := by rw [hs1]; exact kMaxBin_le L T n _
      have hStsL : (buildHStEnc s).length ≤ 34 * W := by
        change (kMaxStEnc s).length ≤ _; rw [kMaxStEnc_length, hs1]; dsimp only [L, T, n, W] at hL1 hprevL hLvs ⊢; omega
      have hV1L : (natEnc (s.2.1 + 1)).length ≤ 4 * W :=
        le_trans (natEnc_length_succ_le s.2.1) (by omega)
      have hNStL : (buildHStEnc (buildHStepFn (s, ())).2).length ≤ 34 * W := by
        dsimp only [buildHStepFn]; change (kMaxStEnc _).length ≤ _; rw [kMaxStEnc_length, hs1]
        have hcL : (natEnc (kMaxBin L T n s.2.1)).length ≤ (natEnc n).length := natEnc_length_mono (kMaxBin_le L T n _)
        dsimp only [L, T, n, W] at hL1 hV1L hcL ⊢; omega
      have hEmL : (listBitEnc natEnc (buildHStepFn (s, ())).1).length ≤ 4 * W := by
        dsimp only [buildHStepFn]; rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        have hdL : (natEnc (kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1 - s.2.2)).length ≤ W :=
          le_trans (natEnc_length_sub_le _ _) (le_trans (natEnc_length_mono hcur) (by dsimp only [W]; omega))
        omega
      refine ⟨⟨hs1, by dsimp only [buildHStepFn]; omega, hcur⟩, ?_⟩
      rw [hWs] at hst
      have hWLv : W * (W + ((natEnc s.2.1).length + 1)) ≤ 5 * W ^ 2 := by nlinarith only [hW1, hLvs]
      have hstT : (tmBuildHStep M).timeOf (s, ()) ≤ 2 * 10 ^ 28 * U + 5 * 10 ^ 10 * W ^ 2 := by
        have hr1 : 2 * 10 ^ 28 * W ^ 3 * (M0 + W ^ 2) + 10 ^ 10 * W * (W + ((natEnc s.2.1).length + 1)) =
            2 * 10 ^ 28 * U + 10 ^ 10 * (W * (W + ((natEnc s.2.1).length + 1))) := by dsimp only [U, M0]; ring
        rw [hr1] at hst; exact le_trans hst.1 (by omega)
      simp only [unitEnc, List.length_nil]; omega)
    (List.replicate (D + 1) ()) (p, (0, 0)) (by simp)
  rw [List.length_replicate] at hScanStep
  have hD1U : (D + 1) * W ≤ (D + 1) * U := Nat.mul_le_mul_left _ hW_le_U
  have hD1_U : D + 1 ≤ (D + 1) * U := le_trans (Nat.le_mul_of_pos_right _ hW1) hD1U
  have hU_D1U : U ≤ (D + 1) * U := Nat.le_mul_of_pos_left _ (by omega)
  have hPrepT : (tmBuildHPrep M).timeOf p ≤ 3 * 10 ^ 24 * ((D + 1) * U) := by
    have hp : (tmBuildHPrep M).timeOf p ≤ 2 * 10 ^ 24 * W ^ 2 * (M0 + W ^ 2) + 500000 * (D + 2) * W :=
      (tmBuildHPrep_cost M p).1
    have h1 : 2 * 10 ^ 24 * W ^ 2 * (M0 + W ^ 2) ≤ 2 * 10 ^ 24 * U := by
      have hr : 2 * 10 ^ 24 * W ^ 2 * (M0 + W ^ 2) = 2 * 10 ^ 24 * (W ^ 2 * (M0 + W ^ 2)) := by ring
      rw [hr]; exact Nat.mul_le_mul_left _ hW2_U
    have h2 : (D + 2) * W ≤ 2 * ((D + 1) * W) := by nlinarith only [hW1]
    have hr3 : 500000 * (D + 2) * W = 500000 * ((D + 2) * W) := by ring
    rw [hr3] at hp; omega
  have hScanRawT : (tmListScanStream (tmBuildHStep M)).timeOf ((p, (0, 0)), List.replicate (D + 1) ()) ≤
      6 * 10 ^ 28 * ((D + 1) * U) := by
    have hs := tmListScanStream_timeOf_le (tmBuildHStep M) ((p, (0, 0)), List.replicate (D + 1) ())
    dsimp only [Prod.fst, Prod.snd] at hs
    rw [hUL] at hs
    have hr : (D + 1) * (5 * 10 ^ 28 * U) = 5 * 10 ^ 28 * ((D + 1) * U) := by ring
    rw [hr] at hScanStep
    omega
  have hOutW : (D + 1) * (2 * W + 2) ≤ 4 * ((D + 1) * W) := by nlinarith only [hW1]
  have hPrepOutL : (pairBitEnc buildHStEnc (listBitEnc unitEnc)
      ((p, (0, 0)), List.replicate (D + 1) ())).length ≤ 50 * W + 2 * (D + 1) + 4 := by
    rw [pairBitEnc_length buildHStEnc (listBitEnc unitEnc)]; dsimp only [Prod.fst, Prod.snd]; rw [hUL]; omega
  have hScanOutL : (pairBitEnc buildHStEnc (listBitEnc natEnc)
      (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ()))).length ≤
      60 * W + 4 * ((D + 1) * W) + 4 := by
    rw [pairBitEnc_length buildHStEnc (listBitEnc natEnc)]; omega
  dsimp only [tmBuildH, TM2Spec.weaken]
  have hW_DW : W ≤ (D + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hD1_DW : D + 1 ≤ (D + 1) * W := Nat.le_mul_of_pos_right _ hW1
  have hC1 := comp_t (tmBuildHPrep M) (tmListScanStream (tmBuildHStep M)) p hPrepT hScanRawT
    (l := 200 * ((D + 1) * W))
    (by dsimp only [D, L, T, n] at hInL hPrepOutL hScanOutL hW_DW hD1_DW ⊢; omega)
  have hSndT : (TM2Spec.snd buildHStEnc (listBitEnc natEnc)).timeOf
      (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())) ≤ 200 * ((D + 1) * W) := by
    simp only [tm2Spec_snd_timeOf]; omega
  have hC2 := comp_t _ (TM2Spec.snd buildHStEnc (listBitEnc natEnc)) p hC1 hSndT
    (l := 200 * ((D + 1) * W))
    (by dsimp only [D, L, T, n] at hInL hScanOutL hRevL hOutW hW_DW ⊢; omega)
  have hRevT : (tmListReverse natEnc).timeOf
      (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).2 ≤ 40 * ((D + 1) * W) := by
    have hr := tmListReverse_timeOf_le natEnc (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).2
    omega
  have hC3 := comp_t _ (tmListReverse natEnc) p hC2 hRevT
    (l := 200 * ((D + 1) * W))
    (by dsimp only [D, L, T, n] at hInL hRevL hRevEq hOutL hOutW hW_DW ⊢; rw [hRevEq]; omega)
  have hrFinal : 10 ^ 30 * (D + 1) * W ^ 3 * (M0 + W ^ 2) = 10 ^ 30 * ((D + 1) * U) := by
    dsimp only [U]; ring
  change _ ≤ 10 ^ 30 * (D + 1) * W ^ 3 * (M0 + W ^ 2)
  rw [hrFinal]
  exact le_trans hC3 (by omega)

lemma tmBuildH_spaceOf_le (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let W := max p.1 (max (natEnc p.2.1).length (natEnc p.2.2).length) + 1
    (tmBuildH M).spaceOf p ≤
      10 ^ 6 * ((logApprox p.1 p.2.1 p.2.2 + 1) * W +
        mulSpace M (10 * W + 60) + 10 ^ 6 * W ^ 2) := by
  set L := p.1; set T := p.2.1; set n := p.2.2
  set W := max L (max (natEnc T).length (natEnc n).length) + 1
  set D := logApprox L T n
  set MS := mulSpace M (10 * W + 60)
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hL1 : (natEnc L).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hDL : (natEnc D).length ≤ 2 * W := by
    have h1 := natEnc_length_mono (logApprox_le_T_mul_log2_succ L T n)
    have h2 := natEnc_length_mul_le T (Nat.log 2 n + 1)
    have h3 : Nat.log 2 n ≤ (natEnc n).length := by rw [natLog2_eq_natEnc_length_sub_one]; omega
    have h4 : (natEnc (Nat.log 2 n + 1)).length ≤ (natEnc n).length + 1 :=
      le_trans (natEnc_length_le_self _) (by omega)
    dsimp only [D, W]; omega
  have hD1L : (natEnc (D + 1)).length ≤ 3 * W := le_trans (natEnc_length_succ_le D) (by omega)
  have hInL : (nat3Enc p).length ≤ 10 * W := by rw [nat3Enc_length]; dsimp only [L, T, n, W] at hL1 ⊢; omega
  have hUL : (listBitEnc unitEnc (List.replicate (D + 1) ())).length = 2 * (D + 1) :=
    listBitEnc_unitEnc_replicate (D + 1)
  have hOutL : (listBitEnc natEnc (buildH L T n)).length ≤ (D + 1) * (2 * W + 2) := by
    have h := listBitEnc_length_le_mul natEnc (xs := buildH L T n) (W := W)
      (fun c hc => le_trans (natEnc_length_mono (buildH_mem_le hc)) (by dsimp only [W]; omega))
    rw [buildH_length] at h; exact h
  have hRevEq : (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).2.reverse = buildH L T n :=
    listScanRev_buildHStep_eq L T n
  have hRevL : (listBitEnc natEnc (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).2).length ≤
      (D + 1) * (2 * W + 2) := by
    rw [← listBitEnc_reverse_length, hRevEq]; exact hOutL
  have hInv : ∀ (m : ℕ) (s : BuildHSt),
      s.1 = p → s.2.1 + m ≤ D + 1 → s.2.2 ≤ n →
      let sf := (listScanRev buildHStepFn s (List.replicate m ())).1
      sf.1 = p ∧ sf.2.1 = s.2.1 + m ∧ sf.2.2 ≤ n := by
    intro m; induction m with
    | zero => intro s h1 _ h3; simp [listScanRev, h1, h3]
    | succ m ih =>
      intro s h1 h2 h3
      rw [List.replicate_succ, listScanRev]
      have hnext : (buildHStepFn (s, ())).2 = (s.1, (s.2.1 + 1, kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1)) := rfl
      rw [hnext]
      have hkm : kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1 ≤ n := by rw [h1]; exact kMaxBin_le L T n _
      rcases ih (s.1, (s.2.1 + 1, kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1)) h1 (by dsimp only [Prod.fst, Prod.snd]; omega) hkm with ⟨ha, hb, hc⟩
      exact ⟨ha, by dsimp only [Prod.fst, Prod.snd] at hb ⊢; omega, hc⟩
  have hSf := hInv (D + 1) (p, (0, 0)) rfl (by dsimp only [Prod.fst, Prod.snd]; omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
  have hSfL : (buildHStEnc (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).1).length ≤ 30 * W := by
    change (kMaxStEnc _).length ≤ _; rw [kMaxStEnc_length, hSf.1, hSf.2.1]
    have hprevL : (natEnc (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).1.2.2).length ≤ (natEnc n).length :=
      natEnc_length_mono hSf.2.2
    dsimp only [Prod.fst, Prod.snd] at hprevL ⊢
    rw [zero_add]
    dsimp only [L, T, n, W] at hL1 hD1L hprevL ⊢; omega
  have hInitStL : (buildHStEnc (p, (0, 0))).length ≤ 24 * W := by
    change (kMaxStEnc (p, (0, 0))).length ≤ _; rw [kMaxStEnc_length, h0L]; dsimp only [L, T, n, W] at hL1 ⊢; omega
  have hScanStep := listScanSpace_le_indexed buildHStEnc unitEnc natEnc buildHStepFn (tmBuildHStep M).spaceOf
    (fun k s => s.1 = p ∧ s.2.1 + k ≤ D + 1 ∧ s.2.2 ≤ n)
    (70000 * MS + 7 * 10 ^ 10 * W ^ 2)
    (fun s ⟨hs1, hsv, hsprev⟩ => by
      have hprevL : (natEnc s.2.2).length ≤ (natEnc n).length := natEnc_length_mono hsprev
      have hLvs : (natEnc s.2.1).length ≤ 3 * W := le_trans (natEnc_length_mono (by omega : s.2.1 ≤ D + 1)) hD1L
      have hStsL : (buildHStEnc s).length ≤ 34 * W := by
        change (kMaxStEnc s).length ≤ _; rw [kMaxStEnc_length, hs1]; dsimp only [L, T, n, W] at hL1 hprevL hLvs ⊢; omega
      omega)
    (fun k s () ⟨hs1, hsv, hsprev⟩ => by
      have hst := tmBuildHStep_cost M (s, ())
      dsimp only at hst
      have hprevL : (natEnc s.2.2).length ≤ (natEnc n).length := natEnc_length_mono hsprev
      have hWs : max s.1.1 (max (natEnc s.1.2.1).length (max (natEnc s.1.2.2).length (natEnc s.2.2).length)) + 1 = W := by
        rw [hs1]; dsimp only [L, T, n, W] at hprevL ⊢; omega
      have hLvs : (natEnc s.2.1).length + 1 ≤ 4 * W :=
        le_trans (Nat.add_le_add_right (natEnc_length_mono (by omega : s.2.1 ≤ D + 1)) 1) (by omega)
      have hcur : kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1 ≤ n := by rw [hs1]; exact kMaxBin_le L T n _
      have hStsL : (buildHStEnc s).length ≤ 34 * W := by
        change (kMaxStEnc s).length ≤ _; rw [kMaxStEnc_length, hs1]; dsimp only [L, T, n, W] at hL1 hprevL hLvs ⊢; omega
      have hV1L : (natEnc (s.2.1 + 1)).length ≤ 4 * W :=
        le_trans (natEnc_length_succ_le s.2.1) (by omega)
      have hNStL : (buildHStEnc (buildHStepFn (s, ())).2).length ≤ 34 * W := by
        dsimp only [buildHStepFn]; change (kMaxStEnc _).length ≤ _; rw [kMaxStEnc_length, hs1]
        have hcL : (natEnc (kMaxBin L T n s.2.1)).length ≤ (natEnc n).length := natEnc_length_mono (kMaxBin_le L T n _)
        dsimp only [L, T, n, W] at hL1 hV1L hcL ⊢; omega
      have hEmL : (listBitEnc natEnc (buildHStepFn (s, ())).1).length ≤ 4 * W := by
        dsimp only [buildHStepFn]; rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        have hdL : (natEnc (kMaxBin s.1.1 s.1.2.1 s.1.2.2 s.2.1 - s.2.2)).length ≤ W :=
          le_trans (natEnc_length_sub_le _ _) (le_trans (natEnc_length_mono hcur) (by dsimp only [W]; omega))
        omega
      rw [hWs] at hst
      refine ⟨⟨hs1, by dsimp only [buildHStepFn]; omega, hcur⟩, ?_, ?_⟩
      · exact le_trans hst.2 (by omega)
      · simp only [unitEnc, List.length_nil]; omega)
    (List.replicate (D + 1) ()) (p, (0, 0)) (by simp)
  have hOutW : (D + 1) * (2 * W + 2) ≤ 4 * ((D + 1) * W) := by nlinarith only [hW1]
  have hD2_DW : D + 2 ≤ 2 * ((D + 1) * W) := by nlinarith only [hW1]
  have hW_DW : W ≤ (D + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hPrepOutL : (pairBitEnc buildHStEnc (listBitEnc unitEnc)
      ((p, (0, 0)), List.replicate (D + 1) ())).length ≤ 50 * W + 2 * (D + 1) + 4 := by
    rw [pairBitEnc_length buildHStEnc (listBitEnc unitEnc)]; dsimp only [Prod.fst, Prod.snd]; rw [hUL]; omega
  have hScanOutL : (pairBitEnc buildHStEnc (listBitEnc natEnc)
      (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ()))).length ≤
      60 * W + 4 * ((D + 1) * W) + 4 := by
    rw [pairBitEnc_length buildHStEnc (listBitEnc natEnc)]; omega
  have hPrepS : (tmBuildHPrep M).spaceOf p ≤ 15000 * MS + 15 * 10 ^ 9 * W ^ 2 + 200 * ((D + 1) * W) := by
    have hp : (tmBuildHPrep M).spaceOf p ≤ 15000 * MS + 15 * 10 ^ 9 * W ^ 2 + 100 * (D + 2) :=
      (tmBuildHPrep_cost M p).2
    omega
  have hD1_DW : D + 1 ≤ (D + 1) * W := Nat.le_mul_of_pos_right _ hW1
  have hScanRawS : (tmListScanStream (tmBuildHStep M)).spaceOf ((p, (0, 0)), List.replicate (D + 1) ()) ≤
      70000 * MS + 7 * 10 ^ 10 * W ^ 2 + 250 * ((D + 1) * W) := by
    have hs := tmListScanStream_spaceOf_le (tmBuildHStep M) ((p, (0, 0)), List.replicate (D + 1) ())
    dsimp only [Prod.fst, Prod.snd] at hs; rw [hUL] at hs; omega
  dsimp only [tmBuildH, TM2Spec.weaken]
  have hC1 := comp_s_flat (tmBuildHPrep M) (tmListScanStream (tmBuildHStep M)) p hPrepS hScanRawS
    (l := 200 * ((D + 1) * W)) (s := 70000 * MS + 7 * 10 ^ 10 * W ^ 2 + 800 * ((D + 1) * W))
    (by dsimp only [D, L, T, n] at hInL hPrepOutL hScanOutL hW_DW hD1_DW ⊢; omega)
    (by omega) (by omega)
  have hSndS : (TM2Spec.snd buildHStEnc (listBitEnc natEnc)).spaceOf
      (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())) ≤ 200 * ((D + 1) * W) := by
    simp only [tm2Spec_snd_spaceOf]; omega
  have hC2 := comp_s_flat _ (TM2Spec.snd buildHStEnc (listBitEnc natEnc)) p hC1 hSndS
    (l := 200 * ((D + 1) * W)) (s := 70000 * MS + 7 * 10 ^ 10 * W ^ 2 + 1400 * ((D + 1) * W))
    (by dsimp only [D, L, T, n] at hInL hScanOutL hRevL hOutW hW_DW ⊢; omega)
    (by omega) (by omega)
  have hRevS : (tmListReverse natEnc).spaceOf
      (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).2 ≤ 40 * ((D + 1) * W) := by
    have hr := tmListReverse_spaceOf_le natEnc (listScanRev buildHStepFn (p, (0, 0)) (List.replicate (D + 1) ())).2
    omega
  exact comp_s_flat _ (tmListReverse natEnc) p hC2 hRevS
    (l := 200 * ((D + 1) * W)) (s := 10 ^ 6 * ((D + 1) * W + MS + 10 ^ 6 * W ^ 2))
    (by dsimp only [D, L, T, n] at hInL hRevL hRevEq hOutL hOutW hW_DW ⊢; rw [hRevEq]; omega)
    (by omega) (by omega)

attribute [irreducible] tmBuildH

end BuildHSection

end PrimeFinTM2.TM2.PrimeCounting
