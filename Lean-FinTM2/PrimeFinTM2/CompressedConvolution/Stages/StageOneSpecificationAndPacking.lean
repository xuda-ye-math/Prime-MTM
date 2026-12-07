import PrimeFinTM2.CompressedConvolution.Stages.StageOneAndTwoHelpers

/-!
# Stage 1 of Compressed Shifted Convolution (Lemma 9)

This module formalizes `ConvParams` and Stage 1 of the horizontal-compressed shifted convolution
algorithm (`Paper/main.tex` Section 4.3, Lemma 9):
1. `ConvParams`: 12-parameter bundle `((W1, Q), (B2, R4)) × ((P, s), (B, B3)) × ((B1, R2), (P_f2, W2))`
   with linear-time `TM2Spec` field extractors.
2. `tmStage1MakeRecs M`: maps sparse indices `x ∈ xs` in `[0, P * B2 * W3)` to `(key, weight)`
   where `key = tag * P + k` (`tag = (u % W1) * Q + (u / W1)` for `isX = true`, else `tag = u`)
   and `weight = 2^(R4 * j)` (weighted) or `1` (unweighted).
3. `tmStage1Collapse`: sorts records by `key` via `tmMergeSortNatPair` and collapses equal keys
   in one linear-state `tmListScanStream` pass.
4. `tmStage1PackTags` and `tmStage1PackFlat`: extract strictly ascending occupied tags `tags` (`|tags| ≤ ρ(W3)`) and
   flat length-`(|tags| * P)` zero-padded columns in one `O(|m|)`-state `tmListScanStream` pass.
5. `stage1HalfFn`, the pure specification of `tmConvStage1Half M` and `tmConvStage1Pair M`
   (`StageOneAssembly.lean`): chunks via `tmListChunkFast M`, converts to
   length-`J = 2^s` fixed-point vectors (`tmNatListToFx`), applies `tmBluesteinDFT M` on each
   occupied column, transposes `r × J → J × r` via `tmFloydTransposeTyped`, and re-chunks into
   `J` node slices of length `r`.
-/

namespace PrimeFinTM2.TM2.CompressedConvolution

open Turing
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

/-! ## Section 1: Convolution Parameter Bundle `ConvParams` -/

abbrev ConvParams1 := (ℕ × ℕ) × (ℕ × ℕ)
abbrev ConvParams2 := (ℕ × ℕ) × (ℕ × ℕ)
abbrev ConvParams3 := (ℕ × ℕ) × (ℕ × ℕ)
abbrev ConvParams := (ConvParams1 × ConvParams2) × ConvParams3

abbrev nat4Enc : ((ℕ × ℕ) × (ℕ × ℕ)) → List Bool := pairBitEnc nat2Enc nat2Enc
abbrev convParamsEnc : ConvParams → List Bool :=
  pairBitEnc (pairBitEnc nat4Enc nat4Enc) nat4Enc

def cpW1 (cp : ConvParams) : ℕ := cp.1.1.1.1
def cpQ  (cp : ConvParams) : ℕ := cp.1.1.1.2
def cpB2 (cp : ConvParams) : ℕ := cp.1.1.2.1
def cpR4 (cp : ConvParams) : ℕ := cp.1.1.2.2
def cpP  (cp : ConvParams) : ℕ := cp.1.2.1.1
def cpS  (cp : ConvParams) : ℕ := cp.1.2.1.2
def cpB  (cp : ConvParams) : ℕ := cp.1.2.2.1
def cpB3 (cp : ConvParams) : ℕ := cp.1.2.2.2
def cpB1 (cp : ConvParams) : ℕ := cp.2.1.1
def cpR2 (cp : ConvParams) : ℕ := cp.2.1.2
def cpPf2 (cp : ConvParams) : ℕ := cp.2.2.1
def cpW2 (cp : ConvParams) : ℕ := cp.2.2.2
def cpW3 (cp : ConvParams) : ℕ := cpQ cp * cpW1 cp
def cpJ  (cp : ConvParams) : ℕ := 2 ^ cpS cp

private noncomputable def tmCp1 : TM2Spec convParamsEnc nat4Enc (fun cp : ConvParams => cp.1.1) :=
  TM2Spec.comp (TM2Spec.fst (pairBitEnc nat4Enc nat4Enc) nat4Enc) (TM2Spec.fst nat4Enc nat4Enc)

private noncomputable def tmCp2 : TM2Spec convParamsEnc nat4Enc (fun cp : ConvParams => cp.1.2) :=
  TM2Spec.comp (TM2Spec.fst (pairBitEnc nat4Enc nat4Enc) nat4Enc) (TM2Spec.snd nat4Enc nat4Enc)

private noncomputable def tmCp3 : TM2Spec convParamsEnc nat4Enc (fun cp : ConvParams => cp.2) :=
  TM2Spec.snd (pairBitEnc nat4Enc nat4Enc) nat4Enc

noncomputable def tmCpW1 : TM2Spec convParamsEnc natEnc cpW1 :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp1 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpQ : TM2Spec convParamsEnc natEnc cpQ :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp1 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpB2 : TM2Spec convParamsEnc natEnc cpB2 :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp1 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpR4 : TM2Spec convParamsEnc natEnc cpR4 :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp1 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpP : TM2Spec convParamsEnc natEnc cpP :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp2 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpS : TM2Spec convParamsEnc natEnc cpS :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp2 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpB : TM2Spec convParamsEnc natEnc cpB :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp2 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpB3 : TM2Spec convParamsEnc natEnc cpB3 :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp2 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpB1 : TM2Spec convParamsEnc natEnc cpB1 :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp3 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpR2 : TM2Spec convParamsEnc natEnc cpR2 :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp3 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpPf2 : TM2Spec convParamsEnc natEnc cpPf2 :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp3 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
noncomputable def tmCpW2 : TM2Spec convParamsEnc natEnc cpW2 :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmCp3 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)

private lemma isLinM_comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {M1 : TM2Spec ea eb f} {M2 : TM2Spec eb ec g}
    (h1 : IsLinM M1) (h2 : IsLinM M2) : IsLinM (TM2Spec.comp M1 M2) := by
  rcases h1 with ⟨C1, hC1⟩
  rcases h2 with ⟨C2, hC2⟩
  refine ⟨10 * C1 * C2 + 20 * C1 + 20 * C2 + 40, fun x _ => ?_⟩
  have h1x := hC1 x trivial
  have h2x := hC2 (f x) trivial
  dsimp only at h1x h2x ⊢
  have hct := tm2Spec_comp_timeOf M1 M2 x
  have hcs := tm2Spec_comp_spaceOf_le M1 M2 x
  have hpos : 1 ≤ (ea x).length + 1 := by omega
  have h2t : M2.timeOf (f x) ≤ C2 * (C1 * ((ea x).length + 1) + 1) :=
    le_trans h2x.1 (Nat.mul_le_mul_left C2 (by omega))
  have h2s : M2.spaceOf (f x) ≤ C2 * (C1 * ((ea x).length + 1) + 1) :=
    le_trans h2x.2.1 (Nat.mul_le_mul_left C2 (by omega))
  have h2o : (ec (g (f x))).length ≤ C2 * (C1 * ((ea x).length + 1) + 1) :=
    le_trans h2x.2.2 (Nat.mul_le_mul_left C2 (by omega))
  have hmul_le : C2 * (C1 * ((ea x).length + 1) + 1) ≤ (C1 * C2 + C2) * ((ea x).length + 1) := by
    have h1' : C2 * (C1 * ((ea x).length + 1) + 1) = C1 * C2 * ((ea x).length + 1) + C2 := by ring
    have h2' : (C1 * C2 + C2) * ((ea x).length + 1) = C1 * C2 * ((ea x).length + 1) + C2 * ((ea x).length + 1) := by ring
    have h3' : C2 ≤ C2 * ((ea x).length + 1) := Nat.le_mul_of_pos_right C2 (by omega)
    omega
  have hC1_le : C1 * ((ea x).length + 1) ≤ (C1 * C2 + C1 + C2 + 1) * ((ea x).length + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hC2_le : (C1 * C2 + C2) * ((ea x).length + 1) ≤ (C1 * C2 + C1 + C2 + 1) * ((ea x).length + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hA : (10 * C1 * C2 + 20 * C1 + 20 * C2 + 40) * ((ea x).length + 1) =
      10 * ((C1 * C2 + C2) * ((ea x).length + 1)) + 20 * (C1 * ((ea x).length + 1)) +
      10 * (C2 * ((ea x).length + 1)) + 40 * ((ea x).length + 1) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; omega
  · rw [hA]; omega
  · rw [hA]; omega

private lemma isLinM_tmCp1 : IsLinM tmCp1 :=
  isLinM_comp (hasTSO_fst _ _) (hasTSO_fst _ _)
private lemma isLinM_tmCp2 : IsLinM tmCp2 :=
  isLinM_comp (hasTSO_fst _ _) (hasTSO_snd _ _)
private lemma isLinM_tmCp3 : IsLinM tmCp3 :=
  hasTSO_snd _ _

lemma isLinM_tmCpW1 : IsLinM tmCpW1 :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp1 (hasTSO_fst _ _)) (hasTSO_fst _ _))
lemma isLinM_tmCpQ : IsLinM tmCpQ :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp1 (hasTSO_fst _ _)) (hasTSO_snd _ _))
lemma isLinM_tmCpB2 : IsLinM tmCpB2 :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp1 (hasTSO_snd _ _)) (hasTSO_fst _ _))
lemma isLinM_tmCpR4 : IsLinM tmCpR4 :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp1 (hasTSO_snd _ _)) (hasTSO_snd _ _))
lemma isLinM_tmCpP : IsLinM tmCpP :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp2 (hasTSO_fst _ _)) (hasTSO_fst _ _))
lemma isLinM_tmCpS : IsLinM tmCpS :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp2 (hasTSO_fst _ _)) (hasTSO_snd _ _))
lemma isLinM_tmCpB : IsLinM tmCpB :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp2 (hasTSO_snd _ _)) (hasTSO_fst _ _))
lemma isLinM_tmCpB3 : IsLinM tmCpB3 :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp2 (hasTSO_snd _ _)) (hasTSO_snd _ _))
lemma isLinM_tmCpB1 : IsLinM tmCpB1 :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp3 (hasTSO_fst _ _)) (hasTSO_fst _ _))
lemma isLinM_tmCpR2 : IsLinM tmCpR2 :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp3 (hasTSO_fst _ _)) (hasTSO_snd _ _))
lemma isLinM_tmCpPf2 : IsLinM tmCpPf2 :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp3 (hasTSO_snd _ _)) (hasTSO_fst _ _))
lemma isLinM_tmCpW2 : IsLinM tmCpW2 :=
  hasTSOOn_congr _ (fun _ => rfl) (isLinM_comp (isLinM_comp isLinM_tmCp3 (hasTSO_snd _ _)) (hasTSO_snd _ _))

lemma convParamsEnc_length_le (cp : ConvParams) (Bp : ℕ)
    (h1 : (natEnc (cpW1 cp)).length ≤ Bp) (h2 : (natEnc (cpQ cp)).length ≤ Bp)
    (h3 : (natEnc (cpB2 cp)).length ≤ Bp) (h4 : (natEnc (cpR4 cp)).length ≤ Bp)
    (h5 : (natEnc (cpP cp)).length ≤ Bp) (h6 : (natEnc (cpS cp)).length ≤ Bp)
    (h7 : (natEnc (cpB cp)).length ≤ Bp) (h8 : (natEnc (cpB3 cp)).length ≤ Bp)
    (h9 : (natEnc (cpB1 cp)).length ≤ Bp) (h10 : (natEnc (cpR2 cp)).length ≤ Bp)
    (h11 : (natEnc (cpPf2 cp)).length ≤ Bp) (h12 : (natEnc (cpW2 cp)).length ≤ Bp) :
    (convParamsEnc cp).length ≤ 64 * Bp + 100 := by
  dsimp only [convParamsEnc, nat4Enc, nat2Enc]
  simp only [pairBitEnc_length]
  dsimp only [cpW1, cpQ, cpB2, cpR4, cpP, cpS, cpB, cpB3, cpB1, cpR2, cpPf2, cpW2] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  omega

attribute [irreducible] tmCp1 tmCp2 tmCp3 tmCpW1 tmCpQ tmCpB2 tmCpR4 tmCpP tmCpS tmCpB tmCpB3
  tmCpB1 tmCpR2 tmCpPf2 tmCpW2

/-! ## Section 2: Pure Stage 1 Specification and Exactness Proofs -/

/-- Residue tag bijection on `[0, Q * W1)`:
for `isX = true`, maps `u = i * W1 + α` to `α * Q + i` (groups by `α` for Stage 2 `U_α`);
for `isX = false`, keeps `v = j * W1 + β` as `v` (groups by `j` for Stage 2 `V_{α, t, η}`). -/
def stage1Tag (isX : Bool) (W1 Q u : ℕ) : ℕ :=
  if isX then (u % W1) * Q + u / W1 else u

lemma stage1Tag_lt {isX : Bool} {W1 Q u : ℕ} (hW1 : 1 ≤ W1) (hu : u < Q * W1) :
    stage1Tag isX W1 Q u < Q * W1 := by
  unfold stage1Tag
  cases isX
  · simpa using hu
  · simp only [↓reduceIte]
    have hmod : u % W1 < W1 := Nat.mod_lt u (Nat.lt_of_lt_of_le Nat.zero_lt_one hW1)
    have hdiv : u / W1 < Q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hmul : (u % W1 + 1) * Q ≤ W1 * Q := Nat.mul_le_mul_right Q hmod
    have hcomm : W1 * Q = Q * W1 := Nat.mul_comm W1 Q
    have hexp : (u % W1 + 1) * Q = (u % W1) * Q + Q := by ring
    omega

lemma stage1Tag_inj {isX : Bool} {W1 Q u1 u2 : ℕ} (_hW1 : 1 ≤ W1) (hQ : 1 ≤ Q)
    (hu1 : u1 < Q * W1) (hu2 : u2 < Q * W1)
    (heq : stage1Tag isX W1 Q u1 = stage1Tag isX W1 Q u2) : u1 = u2 := by
  unfold stage1Tag at heq
  cases isX
  · simpa using heq
  · simp only [↓reduceIte] at heq
    have hd1 : u1 / W1 < Q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hd2 : u2 / W1 < Q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hmod_eq : u1 % W1 = u2 % W1 := by
      have h1 : ((u1 % W1) * Q + u1 / W1) / Q = u1 % W1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd1, add_zero]
      have h2 : ((u2 % W1) * Q + u2 / W1) / Q = u2 % W1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd2, add_zero]
      rw [← h1, ← h2, heq]
    have hdiv_eq : u1 / W1 = u2 / W1 := by
      have : (u1 % W1) * Q = (u2 % W1) * Q := by rw [hmod_eq]
      omega
    have h1 := Nat.div_add_mod u1 W1
    have h2 := Nat.div_add_mod u2 W1
    rw [hmod_eq, hdiv_eq] at h1
    omega

/-- Per-element record `(tag * P + k, weight)` emitted by Stage 1 before sorting. -/
def stage1MakeRec (W1 Q B2 R4 P : ℕ) (isX isWeighted : Bool) (x : ℕ) : ℕ × ℕ :=
  let W3 := Q * W1
  let q1 := x / W3
  let u := x % W3
  let k := q1 / B2
  let j := q1 % B2
  let tag := stage1Tag isX W1 Q u
  (tag * P + k, if isWeighted then 2 ^ (R4 * j) else 1)

/-- Linear-state key-collapsing scan step: merges consecutive equal keys by summing their values. -/
def stage1CollapseStep (q : (Bool × (ℕ × ℕ)) × (ℕ × ℕ)) : List (ℕ × ℕ) × (Bool × (ℕ × ℕ)) :=
  let hasCur := q.1.1; let curK := q.1.2.1; let curV := q.1.2.2
  let k := q.2.1; let v := q.2.2
  if !hasCur then ([], (true, (k, v)))
  else if k = curK then ([], (true, (curK, curV + v)))
  else ([(curK, curV)], (true, (k, v)))

/-- Collapse consecutive equal keys in a sorted `(key, val)` list into a strictly ascending list. -/
def stage1Collapse (recs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let res := PrimeCounting.listScanRev stage1CollapseStep (false, (0, 0)) recs
  let withLast := if res.1.1 then res.1.2 :: res.2 else res.2
  withLast.reverse

/-- Value lookup in a `(key, val)` association list (returns `0` if absent). -/
def kvSumForKey (recs : List (ℕ × ℕ)) (key : ℕ) : ℕ :=
  (recs.map fun p => if p.1 = key then p.2 else 0).sum

lemma kvSumForKey_append (l1 l2 : List (ℕ × ℕ)) (key : ℕ) :
    kvSumForKey (l1 ++ l2) key = kvSumForKey l1 key + kvSumForKey l2 key := by
  simp [kvSumForKey, List.map_append, List.sum_append]

lemma kvSumForKey_reverse (l : List (ℕ × ℕ)) (key : ℕ) :
    kvSumForKey l.reverse key = kvSumForKey l key := by
  simp [kvSumForKey, List.map_reverse, List.sum_reverse]

lemma kvSumForKey_perm {l1 l2 : List (ℕ × ℕ)} (h : l1.Perm l2) (key : ℕ) :
    kvSumForKey l1 key = kvSumForKey l2 key := by
  unfold kvSumForKey
  exact (h.map _).sum_eq

/-- Exact invariant for `stage1Collapse`: on any ascending list `recs`, `stage1Collapse recs`
has strictly ascending keys, positive-or-summed values matching `kvSumForKey recs`, and all
keys appearing in `stage1Collapse recs` come from `recs`. -/
lemma stage1Collapse_spec (recs : List (ℕ × ℕ)) (hsort : recs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (stage1Collapse recs).Pairwise (fun a b => a.1 < b.1) ∧
    (∀ p ∈ stage1Collapse recs, ∃ q ∈ recs, q.1 = p.1) ∧
    (∀ key : ℕ, kvSumForKey (stage1Collapse recs) key = kvSumForKey recs key) := by
  -- Prove by generalized induction over the scan state `(hasCur, curK, curV)`!
  have hgen : ∀ (xs : List (ℕ × ℕ)) (hasCur : Bool) (curK curV : ℕ),
      xs.Pairwise (fun a b => a.1 ≤ b.1) →
      (hasCur = true → ∀ p ∈ xs, curK ≤ p.1) →
      let res := PrimeCounting.listScanRev stage1CollapseStep (hasCur, (curK, curV)) xs
      let out := (if res.1.1 then res.1.2 :: res.2 else res.2).reverse
      out.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ p ∈ out, (hasCur = true ∧ p.1 = curK) ∨ ∃ q ∈ xs, q.1 = p.1) ∧
      (hasCur = true → ∀ p ∈ out, curK ≤ p.1) ∧
      (∀ key : ℕ, kvSumForKey out key = (if hasCur = true ∧ curK = key then curV else 0) + kvSumForKey xs key) := by
    intro xs
    induction xs with
    | nil =>
      intro hasCur curK curV _ _
      cases hasCur
      · simp [PrimeCounting.listScanRev, kvSumForKey]
      · refine ⟨by simp [PrimeCounting.listScanRev], ?_, ?_, ?_⟩
        · intro p hp; simp [PrimeCounting.listScanRev] at hp; left; exact ⟨rfl, hp ▸ rfl⟩
        · intro _ p hp; simp [PrimeCounting.listScanRev] at hp; subst hp; exact le_rfl
        · intro key; simp [PrimeCounting.listScanRev, kvSumForKey]
    | cons x rest ih =>
      intro hasCur curK curV hpw hcur
      obtain ⟨hx_le, hpw_rest⟩ := List.pairwise_cons.mp hpw
      cases hasCur
      · -- `hasCur = false`: state becomes `(true, (x.1, x.2))`, emitted `[]`
        have hrec := ih true x.1 x.2 hpw_rest (fun _ p hp => hx_le p hp)
        simp only [PrimeCounting.listScanRev, stage1CollapseStep, Bool.not_false, ↓reduceIte,
          List.append_nil] at hrec ⊢
        refine ⟨hrec.1, ?_, fun h => Bool.noConfusion h, ?_⟩
        · intro p hp
          rcases hrec.2.1 p hp with ⟨_, hp1⟩ | ⟨q, hq, hq1⟩
          · right; exact ⟨x, List.mem_cons_self .., hp1.symm⟩
          · right; exact ⟨q, List.mem_cons_of_mem x hq, hq1⟩
        · intro key
          have h4 := hrec.2.2.2 key
          simp only [kvSumForKey, List.map_cons, List.sum_cons, Bool.false_eq_true, false_and,
            ↓reduceIte, zero_add, true_and] at h4 ⊢
          exact h4
      · -- `hasCur = true`
        have hcx : curK ≤ x.1 := hcur rfl x (List.mem_cons_self ..)
        by_cases heq : x.1 = curK
        · -- Same key: state becomes `(true, (curK, curV + x.2))`, emitted `[]`
          have hrec := ih true curK (curV + x.2) hpw_rest (fun _ p hp => hcur rfl p (List.mem_cons_of_mem x hp))
          simp only [PrimeCounting.listScanRev, stage1CollapseStep, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, heq, List.append_nil] at hrec ⊢
          refine ⟨hrec.1, ?_, hrec.2.2.1, ?_⟩
          · intro p hp
            rcases hrec.2.1 p hp with ⟨_, hpk⟩ | ⟨q, hq, hq1⟩
            · left; exact ⟨trivial, hpk⟩
            · right; exact ⟨q, List.mem_cons_of_mem x hq, hq1⟩
          · intro key
            have h4 := hrec.2.2.2 key
            simp only [kvSumForKey, List.map_cons, List.sum_cons, true_and, heq] at h4 ⊢
            by_cases hck : curK = key <;> simp [hck] at h4 ⊢ <;> omega
        · -- Strictly larger key: emit `(curK, curV)` and transition to `(true, (x.1, x.2))`
          have hlt : curK < x.1 := by omega
          have hrec := ih true x.1 x.2 hpw_rest (fun _ p hp => hx_le p hp)
          simp only [PrimeCounting.listScanRev, stage1CollapseStep, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, heq] at hrec ⊢
          set res := PrimeCounting.listScanRev stage1CollapseStep (true, (x.1, x.2)) rest
          have hrev_eq : (if res.1.1 then res.1.2 :: (res.2 ++ [(curK, curV)]) else res.2 ++ [(curK, curV)]).reverse =
              (curK, curV) :: (if res.1.1 then res.1.2 :: res.2 else res.2).reverse := by
            cases res.1.1 <;> simp
          rw [hrev_eq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine List.pairwise_cons.mpr ⟨fun p hp => ?_, hrec.1⟩
            have hxp : x.1 ≤ p.1 := hrec.2.2.1 trivial p hp
            omega
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · left; exact ⟨trivial, rfl⟩
            · rcases hrec.2.1 p hp' with ⟨_, hp1⟩ | ⟨q, hq, hq1⟩
              · right; exact ⟨x, List.mem_cons_self .., hp1.symm⟩
              · right; exact ⟨q, List.mem_cons_of_mem x hq, hq1⟩
          · intro _ p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact le_rfl
            · exact le_trans (le_of_lt hlt) (hrec.2.2.1 trivial p hp')
          · intro key
            have h4 := hrec.2.2.2 key
            simp only [kvSumForKey, List.map_cons, List.sum_cons, true_and] at h4 ⊢
            by_cases hck : curK = key <;> by_cases hxk : x.1 = key <;>
              simp [hck, hxk] at h4 ⊢ <;> omega
  have h := hgen recs false 0 0 hsort (fun h => by cases h)
  refine ⟨h.1, fun p hp => ?_, fun key => ?_⟩
  · rcases h.2.1 p hp with ⟨hf, _⟩ | hq
    · cases hf
    · exact hq
  · simpa [stage1Collapse] using h.2.2.2 key

/-- Lookup in a strictly ascending `(key, val)` list equals `kvSumForKey`. -/
lemma kvSumForKey_of_mem_strict {kv : List (ℕ × ℕ)} (hpw : kv.Pairwise (fun a b => a.1 < b.1))
    {p : ℕ × ℕ} (hmem : p ∈ kv) : kvSumForKey kv p.1 = p.2 := by
  induction kv with
  | nil => cases hmem
  | cons q rest ih =>
    obtain ⟨hq_lt, hpw_r⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hmem with rfl | hp_r
    · have hzero : kvSumForKey rest p.1 = 0 := by
        unfold kvSumForKey
        refine List.sum_eq_zero fun v hv => ?_
        rcases List.mem_map.mp hv with ⟨r, hr, rfl⟩
        have hlt := hq_lt r hr
        simp [Nat.ne_of_gt hlt]
      simp only [kvSumForKey, List.map_cons, List.sum_cons, ↓reduceIte]
      change p.2 + kvSumForKey rest p.1 = p.2
      rw [hzero, add_zero]
    · have hlt := hq_lt p hp_r
      have hne : q.1 ≠ p.1 := Nat.ne_of_lt hlt
      simp only [kvSumForKey, List.map_cons, List.sum_cons, hne, ↓reduceIte, zero_add]
      exact ih hpw_r hp_r

lemma kvSumForKey_eq_zero_of_not_mem {kv : List (ℕ × ℕ)} {key : ℕ}
    (hnot : ∀ p ∈ kv, p.1 ≠ key) : kvSumForKey kv key = 0 := by
  unfold kvSumForKey
  refine List.sum_eq_zero fun v hv => ?_
  rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
  simp [hnot p hp]

/-- Exact bridge from `kvSumForKey (xs.map (stage1MakeRec ...))` to `packWeightedCoeff` /
`packUnweightedCoeff`! -/
lemma kvSumForKey_stage1MakeRec_eq {W1 Q B2 R4 P : ℕ} (hW1 : 1 ≤ W1) (hQ : 1 ≤ Q) (hB2 : 1 ≤ B2)
    (hP : 1 ≤ P) (isX isWeighted : Bool) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x < P * B2 * (Q * W1))
    {u k : ℕ} (hu : u < Q * W1) (hk : k < P) :
    kvSumForKey (xs.map (stage1MakeRec W1 Q B2 R4 P isX isWeighted)) (stage1Tag isX W1 Q u * P + k) =
      if isWeighted then packWeightedCoeff B2 (Q * W1) R4 xs u k
      else packUnweightedCoeff B2 (Q * W1) xs u k := by
  set W3 := Q * W1
  have hW3 : 1 ≤ W3 := Nat.mul_pos hQ hW1
  have hrec_iff : ∀ x ∈ xs,
      (stage1MakeRec W1 Q B2 R4 P isX isWeighted x).1 = stage1Tag isX W1 Q u * P + k ↔
      ∃ j < B2, x = (k * B2 + j) * W3 + u := by
    intro x hx
    have hx_lt := hxs x hx
    dsimp only [stage1MakeRec]
    have hq1_lt : x / W3 < P * B2 := by
      have : x < (P * B2) * W3 := hx_lt
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hk_x : (x / W3) / B2 < P := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hu_x : x % W3 < W3 := Nat.mod_lt x (by omega)
    constructor
    · intro heq
      have htag_eq : stage1Tag isX W1 Q (x % W3) = stage1Tag isX W1 Q u := by
        have h1 : (stage1Tag isX W1 Q (x % W3) * P + (x / W3) / B2) / P = stage1Tag isX W1 Q (x % W3) := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk_x, add_zero]
        have h2 : (stage1Tag isX W1 Q u * P + k) / P = stage1Tag isX W1 Q u := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
        rw [← h1, ← h2, heq]
      have hu_eq : x % W3 = u := stage1Tag_inj hW1 hQ hu_x hu htag_eq
      have htag_mul : stage1Tag isX W1 Q (x % W3) * P = stage1Tag isX W1 Q u * P := by rw [htag_eq]
      have hW3_eq : Q * W1 = W3 := rfl
      rw [hW3_eq] at heq
      have hk_eq : (x / W3) / B2 = k := by omega
      refine ⟨(x / W3) % B2, Nat.mod_lt _ (by omega), ?_⟩
      have h1 := Nat.div_add_mod x W3
      have h2 := Nat.div_add_mod (x / W3) B2
      rw [hk_eq] at h2
      have hmul : W3 * (x / W3) = (k * B2 + (x / W3) % B2) * W3 := by
        rw [Nat.mul_comm W3]; congr 1; linarith
      omega
    · rintro ⟨j, hj, rfl⟩
      have hdiv_x : ((k * B2 + j) * W3 + u) / W3 = k * B2 + j := by
        rw [Nat.mul_comm (k * B2 + j), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero]
      have hmod_x : ((k * B2 + j) * W3 + u) % W3 = u := by
        rw [Nat.mul_comm (k * B2 + j), Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      have hk_x' : (k * B2 + j) / B2 = k := by
        rw [Nat.mul_comm k B2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
      rw [hdiv_x, hmod_x, hk_x']
  -- Prove by induction on `xs`!
  induction xs with
  | nil =>
    cases isWeighted <;> simp [kvSumForKey, packWeightedCoeff, packUnweightedCoeff]
  | cons x rest ih =>
    have hx_mem : x ∈ x :: rest := List.mem_cons_self ..
    have hx_lt := hxs x hx_mem
    have hrest_lt : ∀ y ∈ rest, y < P * B2 * W3 := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have hrec_x := hrec_iff x hx_mem
    have hih := ih hrest_lt (fun y hy => hrec_iff y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, kvSumForKey, List.sum_cons] at hih ⊢
    rw [hih]
    -- Compare the contribution of `x` on both sides!
    have hcnt_step : ∀ j < B2,
        (x :: rest).count ((k * B2 + j) * W3 + u) =
        (if x = (k * B2 + j) * W3 + u then 1 else 0) + rest.count ((k * B2 + j) * W3 + u) := by
      intro j _
      rw [List.count_cons]
      by_cases h : x = (k * B2 + j) * W3 + u
      · subst h; simp [Nat.add_comm]
      · have hne : ((k * B2 + j) * W3 + u == x) = false := beq_false_of_ne (Ne.symm h)
        simp [h]
    cases isWeighted
    · simp only [Bool.false_eq_true, ↓reduceIte, packUnweightedCoeff]
      have hsum_split : (∑ j ∈ Finset.range B2, (x :: rest).count ((k * B2 + j) * W3 + u)) =
          (∑ j ∈ Finset.range B2, if x = (k * B2 + j) * W3 + u then 1 else 0) +
          (∑ j ∈ Finset.range B2, rest.count ((k * B2 + j) * W3 + u)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => hcnt_step j (Finset.mem_range.mp hj)
      rw [hsum_split]
      congr 1
      by_cases hmatch : (stage1MakeRec W1 Q B2 R4 P isX false x).1 = stage1Tag isX W1 Q u * P + k
      · simp only [hmatch, ↓reduceIte]
        have hval : (stage1MakeRec W1 Q B2 R4 P isX false x).2 = 1 := by simp [stage1MakeRec]
        rw [hval]
        obtain ⟨j0, hj0, hxeq⟩ := hrec_x.mp hmatch
        symm
        rw [Finset.sum_eq_single j0]
        · simp [hxeq]
        · intro j _ hne
          have : x ≠ (k * B2 + j) * W3 + u := by
            rw [hxeq]; intro heq
            have : (k * B2 + j0) * W3 = (k * B2 + j) * W3 := by omega
            have : k * B2 + j0 = k * B2 + j := Nat.eq_of_mul_eq_mul_right (by omega) this
            omega
          simp [this]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj0) hnot
      · simp only [hmatch, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : x ≠ (k * B2 + j) * W3 + u := fun h => hmatch (hrec_x.mpr ⟨j, Finset.mem_range.mp hj, h⟩)
        simp [hne]
    · simp only [↓reduceIte, packWeightedCoeff]
      have hsum_split : (∑ j ∈ Finset.range B2, (x :: rest).count ((k * B2 + j) * W3 + u) * (2 ^ R4) ^ j) =
          (∑ j ∈ Finset.range B2, (if x = (k * B2 + j) * W3 + u then 1 else 0) * (2 ^ R4) ^ j) +
          (∑ j ∈ Finset.range B2, rest.count ((k * B2 + j) * W3 + u) * (2 ^ R4) ^ j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hcnt_step j (Finset.mem_range.mp hj), Nat.add_mul]
      rw [hsum_split]
      congr 1
      by_cases hmatch : (stage1MakeRec W1 Q B2 R4 P isX true x).1 = stage1Tag isX W1 Q u * P + k
      · simp only [hmatch, ↓reduceIte]
        obtain ⟨j0, hj0, hxeq⟩ := hrec_x.mp hmatch
        have hj_eq : (x / W3) % B2 = j0 := by
          rw [hxeq, Nat.mul_comm (k * B2 + j0), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero,
              Nat.mul_comm k B2, Nat.mul_add_mod, Nat.mod_eq_of_lt hj0]
        have hval : (stage1MakeRec W1 Q B2 R4 P isX true x).2 = (2 ^ R4) ^ j0 := by
          dsimp only [stage1MakeRec]
          simp only [↓reduceIte]
          change 2 ^ (R4 * ((x / W3) % B2)) = (2 ^ R4) ^ j0
          rw [hj_eq, ← Nat.pow_mul]
        rw [hval]
        symm
        rw [Finset.sum_eq_single j0]
        · simp [hxeq]
        · intro j _ hne
          have : x ≠ (k * B2 + j) * W3 + u := by
            rw [hxeq]; intro heq
            have : (k * B2 + j0) * W3 = (k * B2 + j) * W3 := by omega
            have : k * B2 + j0 = k * B2 + j := Nat.eq_of_mul_eq_mul_right (by omega) this
            omega
          simp [this]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj0) hnot
      · simp only [hmatch, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : x ≠ (k * B2 + j) * W3 + u := fun h => hmatch (hrec_x.mpr ⟨j, Finset.mem_range.mp hj, h⟩)
        simp [hne]

/-- Step function for `stage1PackTags` (extracts strictly ascending distinct `tag = key / P`). -/
def stage1PackTagStep (q : (ℕ × (Bool × ℕ)) × (ℕ × ℕ)) : List ℕ × (ℕ × (Bool × ℕ)) :=
  let P := q.1.1; let hasCur := q.1.2.1; let curTag := q.1.2.2
  let tag := q.2.1 / P
  if !hasCur then ([tag], (P, (true, tag)))
  else if tag = curTag then ([], (P, (true, curTag)))
  else ([tag], (P, (true, tag)))

def stage1PackTags (P : ℕ) (kv : List (ℕ × ℕ)) : List ℕ :=
  (PrimeCounting.listScanRev stage1PackTagStep (P, (false, 0)) kv).2.reverse

/-- Step function for `stage1PackFlat` (emits flat length-`r * P` padded columns in reverse). -/
def stage1PackFlatStep (q : (ℕ × (Bool × (ℕ × ℕ))) × (ℕ × ℕ)) :
    List ℕ × (ℕ × (Bool × (ℕ × ℕ))) :=
  let P := q.1.1; let hasCur := q.1.2.1; let curTag := q.1.2.2.1; let nextK := q.1.2.2.2
  let tag := q.2.1 / P; let k := q.2.1 % P; let val := q.2.2
  if !hasCur then
    (val :: List.replicate k 0, (P, (true, (tag, k + 1))))
  else if tag = curTag then
    (val :: List.replicate (k - nextK) 0, (P, (true, (curTag, k + 1))))
  else
    (val :: List.replicate ((P - nextK) + k) 0, (P, (true, (tag, k + 1))))

def stage1PackFlat (P : ℕ) (kv : List (ℕ × ℕ)) : List ℕ :=
  let res := PrimeCounting.listScanRev stage1PackFlatStep (P, (false, (0, 0))) kv
  let withTail := if res.1.2.1 then List.replicate (P - res.1.2.2.2) 0 ++ res.2 else res.2
  withTail.reverse

/-- Exact specification of `stage1PackTags` & `stage1PackFlat`:
on any strictly ascending `kv : List (ℕ × ℕ)` (with `P ≥ 1`), `tags := stage1PackTags P kv` is
strictly ascending, `flat := stage1PackFlat P kv` has length `tags.length * P`, and for every
`tag` and `k < P`:
- if `tags[idx]? = some tag`, then `flat.getD (idx * P + k) 0 = kvSumForKey kv (tag * P + k)`;
- if `tag ∉ tags`, then `kvSumForKey kv (tag * P + k) = 0`. -/
lemma stage1Pack_spec {P : ℕ} (hP : 1 ≤ P) (kv : List (ℕ × ℕ))
    (hpw : kv.Pairwise (fun a b => a.1 < b.1)) :
    let tags := stage1PackTags P kv
    let flat := stage1PackFlat P kv
    tags.Pairwise (· < ·) ∧
    (∀ t ∈ tags, ∃ p ∈ kv, p.1 / P = t) ∧
    (∀ p ∈ kv, p.1 / P ∈ tags) ∧
    flat.length = tags.length * P ∧
    (∀ idx < tags.length, ∀ k < P,
      flat.getD (idx * P + k) 0 = kvSumForKey kv (tags.getD idx 0 * P + k)) := by
  -- Helper: flat array built directly from `tags` and `kv`
  let specFlat : List ℕ → List (ℕ × ℕ) → List ℕ := fun ts kv' =>
    ts.flatMap fun t => (List.range P).map fun k => kvSumForKey kv' (t * P + k)
  -- First prove the tag scan spec by generalized induction!
  have hTagGen : ∀ (xs : List (ℕ × ℕ)) (hasCur : Bool) (curTag : ℕ),
      xs.Pairwise (fun a b => a.1 < b.1) →
      (hasCur = true → ∀ p ∈ xs, curTag ≤ p.1 / P) →
      let out := (PrimeCounting.listScanRev stage1PackTagStep (P, (hasCur, curTag)) xs).2.reverse
      out.Pairwise (· < ·) ∧
      (hasCur = true → ∀ t ∈ out, curTag < t) ∧
      (∀ t ∈ out, ∃ p ∈ xs, p.1 / P = t) ∧
      (∀ p ∈ xs, (hasCur = true ∧ p.1 / P = curTag) ∨ p.1 / P ∈ out) := by
    intro xs; induction xs with
    | nil => intro hasCur curTag _ _; simp [PrimeCounting.listScanRev]
    | cons x rest ih =>
      intro hasCur curTag hpw_x hcur
      obtain ⟨hx_lt, hpw_r⟩ := List.pairwise_cons.mp hpw_x
      have hdiv_le : ∀ p ∈ rest, x.1 / P ≤ p.1 / P := fun p hp => Nat.div_le_div_right (le_of_lt (hx_lt p hp))
      have hrec_x := ih true (x.1 / P) hpw_r (fun _ p hp => hdiv_le p hp)
      cases hasCur
      · simp only [PrimeCounting.listScanRev, stage1PackTagStep, Bool.not_false, ↓reduceIte] at hrec_x ⊢
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        refine ⟨List.pairwise_cons.mpr ⟨hrec_x.2.1 trivial, hrec_x.1⟩, fun h => Bool.noConfusion h, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ⟨x, List.mem_cons_self .., rfl⟩
          · rcases hrec_x.2.2.1 t ht' with ⟨p, hp, rfl⟩
            exact ⟨p, List.mem_cons_of_mem x hp, rfl⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · right; exact List.mem_cons_self ..
          · rcases hrec_x.2.2.2 p hp' with ⟨_, hEq⟩ | hMem
            · right; rw [hEq]; exact List.mem_cons_self ..
            · right; exact List.mem_cons_of_mem _ hMem
      · have hcx : curTag ≤ x.1 / P := hcur rfl x (List.mem_cons_self ..)
        by_cases heq : x.1 / P = curTag
        · have hrec := ih true curTag hpw_r (fun _ p hp => hcur rfl p (List.mem_cons_of_mem x hp))
          simp only [PrimeCounting.listScanRev, stage1PackTagStep, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, heq, List.append_nil] at hrec ⊢
          refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
          · intro t ht
            rcases hrec.2.2.1 t ht with ⟨p, hp, rfl⟩
            exact ⟨p, List.mem_cons_of_mem x hp, rfl⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · left; exact ⟨trivial, heq⟩
            · exact hrec.2.2.2 p hp'
        · have hlt : curTag < x.1 / P := by omega
          simp only [PrimeCounting.listScanRev, stage1PackTagStep, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, heq] at hrec_x ⊢
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
          refine ⟨List.pairwise_cons.mpr ⟨hrec_x.2.1 trivial, hrec_x.1⟩, ?_, ?_, ?_⟩
          · intro _ t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hlt
            · exact lt_trans hlt (hrec_x.2.1 trivial t ht')
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact ⟨x, List.mem_cons_self .., rfl⟩
            · rcases hrec_x.2.2.1 t ht' with ⟨p, hp, rfl⟩
              exact ⟨p, List.mem_cons_of_mem x hp, rfl⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · right; exact List.mem_cons_self ..
            · rcases hrec_x.2.2.2 p hp' with ⟨_, hEq⟩ | hMem
              · right; rw [hEq]; exact List.mem_cons_self ..
              · right; exact List.mem_cons_of_mem _ hMem
  have hT := hTagGen kv false 0 hpw (fun h => by cases h)
  -- Now prove that `stage1PackFlat P kv = specFlat (stage1PackTags P kv) kv`!
  -- Generalize over `(hasCur, curTag, nextK)`:
  have hFlatGen : ∀ (xs : List (ℕ × ℕ)) (hasCur : Bool) (curTag nextK : ℕ),
      xs.Pairwise (fun a b => a.1 < b.1) →
      (hasCur = true → nextK ≤ P) →
      (hasCur = true → ∀ p ∈ xs, curTag * P + nextK ≤ p.1) →
      let res := PrimeCounting.listScanRev stage1PackFlatStep (P, (hasCur, (curTag, nextK))) xs
      let flat := (if res.1.2.1 then List.replicate (P - res.1.2.2.2) 0 ++ res.2 else res.2).reverse
      let remTags := (PrimeCounting.listScanRev stage1PackTagStep (P, (hasCur, curTag)) xs).2.reverse
      flat =
        (if hasCur then (List.range (P - nextK)).map (fun d => kvSumForKey xs (curTag * P + (nextK + d))) else []) ++
        specFlat remTags xs := by
    intro xs; induction xs with
    | nil =>
      intro hasCur curTag nextK _ hnk _
      cases hasCur
      · simp [PrimeCounting.listScanRev, specFlat]
      · simp only [PrimeCounting.listScanRev, ↓reduceIte, List.append_nil, List.reverse_replicate,
          List.reverse_nil, specFlat, List.flatMap_nil, List.append_nil]
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp [kvSumForKey]
    | cons x rest ih =>
      intro hasCur curTag nextK hpw_x hnk hcur
      obtain ⟨hx_lt, hpw_r⟩ := List.pairwise_cons.mp hpw_x
      set tx := x.1 / P
      set kx := x.1 % P
      have hkx_lt : kx < P := Nat.mod_lt x.1 (by omega)
      have hx_eq : tx * P + kx = x.1 := by
        have := Nat.div_add_mod x.1 P; rw [Nat.mul_comm] at this; exact this
      have hrest_ge : ∀ p ∈ rest, tx * P + (kx + 1) ≤ p.1 := fun p hp => by
        have := hx_lt p hp; omega
      have hih_x := ih true tx (kx + 1) hpw_r (fun _ => by omega) (fun _ => hrest_ge)
      -- Helper: for any `key < x.1`, `kvSumForKey (x :: rest) key = 0`
      have hkv_lt : ∀ key, key < x.1 → kvSumForKey (x :: rest) key = 0 := fun key hlt => by
        refine kvSumForKey_eq_zero_of_not_mem fun p hp => ?_
        rcases List.mem_cons.mp hp with rfl | hp'
        · omega
        · have := hx_lt p hp'; omega
      -- Helper: for any `key > x.1`, `kvSumForKey (x :: rest) key = kvSumForKey rest key`
      have hkv_gt : ∀ key, x.1 < key → kvSumForKey (x :: rest) key = kvSumForKey rest key := fun key hgt => by
        simp [kvSumForKey, Nat.ne_of_lt hgt]
      -- Helper: `kvSumForKey (x :: rest) x.1 = x.2`
      have hkv_eq : kvSumForKey (x :: rest) x.1 = x.2 := kvSumForKey_of_mem_strict hpw_x (List.mem_cons_self ..)
      -- Helper: `specFlat remTags (x :: rest) = specFlat remTags rest` whenever `∀ t ∈ remTags, tx < t`
      have hspec_gt : ∀ ts : List ℕ, (∀ t ∈ ts, tx < t) →
          specFlat ts (x :: rest) = specFlat ts rest := fun ts hts => by
        unfold specFlat
        refine List.flatMap_congr fun t ht => ?_
        refine List.map_congr_left fun k _ => ?_
        have htt := hts t ht
        have hgt : x.1 < t * P + k := by
          have : (tx + 1) * P ≤ t * P := Nat.mul_le_mul_right P htt
          have : (tx + 1) * P = tx * P + P := by ring
          omega
        exact hkv_gt _ hgt
      -- Helper: the scan state `.1.2.1` after stepping into `hasCur = true` is always `true`!
      have hhasCur_true : ∀ (ys : List (ℕ × ℕ)) (ct nk : ℕ),
          (PrimeCounting.listScanRev stage1PackFlatStep (P, (true, (ct, nk))) ys).1.2.1 = true := by
        intro ys; induction ys with
        | nil => intro _ _; rfl
        | cons y yr ihy =>
          intro ct nk
          dsimp only [PrimeCounting.listScanRev, stage1PackFlatStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases h : y.1 / P = ct <;> simp [h, ihy]
      -- Helper: splitting `(List.range P).map ...` around `kx`:
      have hcol_x : List.replicate kx 0 ++ x.2 ::
            (List.range (P - (kx + 1))).map (fun d => kvSumForKey rest (tx * P + (kx + 1 + d))) =
          (List.range P).map (fun k => kvSumForKey (x :: rest) (tx * P + k)) := by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
        have hiP : i < P := by simp at hi2; exact hi2
        simp only [List.getElem_map, List.getElem_range]
        by_cases h1 : i < kx
        · rw [List.getElem_append_left (by simp [h1])]
          simp only [List.getElem_replicate]
          symm; exact hkv_lt _ (by omega)
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate]
          by_cases h2 : i = kx
          · subst h2; simp only [Nat.sub_self, List.getElem_cons_zero, hx_eq, hkv_eq]
          · rw [List.getElem_cons]
            split_ifs with hzero
            · omega
            · simp only [List.getElem_map, List.getElem_range]
              have heq_idx : tx * P + (kx + 1 + (i - kx - 1)) = tx * P + i := by omega
              rw [heq_idx]; symm; exact hkv_gt _ (by omega)
      have hT_rest := hTagGen rest true tx hpw_r (fun _ p hp => Nat.div_le_div_right (le_of_lt (hx_lt p hp)))
      cases hasCur
      · simp only [PrimeCounting.listScanRev, stage1PackFlatStep, stage1PackTagStep,
          Bool.not_false, ↓reduceIte] at hih_x ⊢
        have htx_def : x.1 / P = tx := rfl
        have hkx_def : x.1 % P = kx := rfl
        rw [htx_def, hkx_def]
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        have htr := hhasCur_true rest tx (kx + 1)
        simp only [htr, ↓reduceIte] at hih_x ⊢
        rw [← List.append_assoc, List.reverse_append, hih_x, List.reverse_cons, List.reverse_replicate]
        simp only [List.append_assoc, List.singleton_append, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [← List.cons_append, ← List.append_assoc, hcol_x, ← hspec_gt _ (hT_rest.2.1 rfl)]
        simp [specFlat]
      · have hcx_key : curTag * P + nextK ≤ x.1 := hcur rfl x (List.mem_cons_self ..)
        have hnk_le : nextK ≤ P := hnk rfl
        have hct_le : curTag ≤ tx := by
          have : curTag * P ≤ x.1 := by omega
          have := Nat.div_le_div_right (c := P) this
          rwa [Nat.mul_div_cancel _ (by omega)] at this
        have htx_def : x.1 / P = tx := rfl
        have hkx_def : x.1 % P = kx := rfl
        by_cases heq : tx = curTag
        · -- Same tag (`tx = curTag`, `nextK ≤ kx < P`)
          have hnk_kx : nextK ≤ kx := by rw [← heq] at hcx_key; omega
          have htr := hhasCur_true rest curTag (kx + 1)
          have hih_x' : (List.replicate (P - (PrimeCounting.listScanRev stage1PackFlatStep (P, (true, (curTag, kx + 1))) rest).1.2.2.2) 0 ++
              (PrimeCounting.listScanRev stage1PackFlatStep (P, (true, (curTag, kx + 1))) rest).2).reverse =
              (List.range (P - (kx + 1))).map (fun d => kvSumForKey rest (curTag * P + (kx + 1 + d))) ++
              specFlat (PrimeCounting.listScanRev stage1PackTagStep (P, (true, curTag)) rest).2.reverse rest := by
            rw [← heq] at htr ⊢
            simpa [htr] using hih_x
          simp only [PrimeCounting.listScanRev, stage1PackFlatStep, stage1PackTagStep,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, htx_def, hkx_def, heq, List.append_nil]
          simp only [htr, ↓reduceIte]
          rw [← List.append_assoc, List.reverse_append, hih_x', List.reverse_cons, List.reverse_replicate,
              List.append_assoc, List.singleton_append, ← List.cons_append, ← List.append_assoc]
          have hseg : List.replicate (kx - nextK) 0 ++ x.2 ::
                (List.range (P - (kx + 1))).map (fun d => kvSumForKey rest (curTag * P + (kx + 1 + d))) =
              (List.range (P - nextK)).map (fun d => kvSumForKey (x :: rest) (curTag * P + (nextK + d))) := by
            refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
            have hi_lt : i < P - nextK := by simp at hi2; exact hi2
            simp only [List.getElem_map, List.getElem_range]
            by_cases h1 : i < kx - nextK
            · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
              symm; exact hkv_lt _ (by rw [← hx_eq, heq]; omega)
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_replicate]
              by_cases h2 : i = kx - nextK
              · subst h2; simp only [Nat.sub_self, List.getElem_cons_zero]
                have : curTag * P + (nextK + (kx - nextK)) = x.1 := by rw [← hx_eq, heq]; omega
                rw [this, hkv_eq]
              · rw [List.getElem_cons]
                split_ifs with hzero
                · omega
                · simp only [List.getElem_map, List.getElem_range]
                  have heq_idx : curTag * P + (kx + 1 + (i - (kx - nextK) - 1)) = curTag * P + (nextK + i) := by omega
                  rw [heq_idx]; symm; exact hkv_gt _ (by rw [← hx_eq, heq]; omega)
          rw [hseg, hspec_gt _ (by rw [← heq]; exact hT_rest.2.1 rfl)]
        · -- Strictly greater tag (`curTag < tx`)
          have hlt_tag : curTag < tx := by omega
          have htr := hhasCur_true rest tx (kx + 1)
          simp only [PrimeCounting.listScanRev, stage1PackFlatStep, stage1PackTagStep,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, htx_def, hkx_def, heq]
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
          simp only [htr, ↓reduceIte] at hih_x ⊢
          rw [← List.append_assoc, List.reverse_append, hih_x, List.reverse_cons, List.reverse_replicate]
          have hrep_split : List.replicate (P - nextK + kx) 0 =
              List.replicate (P - nextK) 0 ++ List.replicate kx 0 := List.replicate_add (P - nextK) kx 0
          rw [hrep_split]
          have htail_zero : List.replicate (P - nextK) 0 =
              (List.range (P - nextK)).map (fun d => kvSumForKey (x :: rest) (curTag * P + (nextK + d))) := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
            have hi_lt : i < P - nextK := by simp at hi1; exact hi1
            simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
            symm
            apply hkv_lt
            have hmul : (curTag + 1) * P ≤ tx * P := Nat.mul_le_mul_right P hlt_tag
            have hexp : (curTag + 1) * P = curTag * P + P := by ring
            omega
          simp only [List.append_assoc, List.singleton_append]
          rw [htail_zero]; congr 1
          rw [← List.cons_append, ← List.append_assoc, hcol_x, ← hspec_gt _ (hT_rest.2.1 rfl)]
          simp [specFlat]
  have hF := hFlatGen kv false 0 0 hpw (fun h => by cases h) (fun h => by cases h)
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hF
  -- Read off all 5 parts directly from `hT` and `hF`!
  refine ⟨hT.1, hT.2.2.1, fun p hp => ?_, ?_, ?_⟩
  · rcases hT.2.2.2 p hp with ⟨hf, _⟩ | hmem
    · cases hf
    · exact hmem
  · dsimp only [stage1PackFlat, stage1PackTags]
    rw [hF]
    unfold specFlat
    rw [List.length_flatMap]
    have hmap_const : (stage1PackTags P kv).map (fun t => ((List.range P).map fun k => kvSumForKey kv (t * P + k)).length) =
        List.replicate (stage1PackTags P kv).length P := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp [List.getElem_replicate]
    dsimp only [stage1PackTags] at hmap_const
    rw [hmap_const, List.sum_replicate, smul_eq_mul]
  · intro idx hidx k hk
    dsimp only [stage1PackFlat, stage1PackTags] at hF ⊢
    rw [hF]
    unfold specFlat
    -- `flatMap` of constant-length `P` lists: entry `idx * P + k` is entry `k` of chunk `idx`!
    have hflat_get : ∀ (ts : List ℕ) (f : ℕ → List ℕ), (∀ t ∈ ts, (f t).length = P) →
        ∀ j < ts.length, ∀ r < P, (ts.flatMap f).getD (j * P + r) 0 = (f (ts.getD j 0)).getD r 0 := by
      intro ts f hfl; induction ts with
      | nil => intro j hj; simp at hj
      | cons t tr ih =>
        intro j hj r hr
        have htl : (f t).length = P := hfl t (List.mem_cons_self ..)
        cases j with
        | zero =>
          simp only [Nat.zero_mul, zero_add, List.flatMap_cons, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : r < (f t).length), List.getElem?_cons_zero, Option.getD_some]
        | succ j' =>
          have hj' : j' < tr.length := by simp at hj; omega
          have hge : P ≤ (j' + 1) * P + r := by
            have : (j' + 1) * P = j' * P + P := by ring
            omega
          have hsub : (j' + 1) * P + r - P = j' * P + r := by
            have : (j' + 1) * P = j' * P + P := by ring
            omega
          simp only [List.flatMap_cons, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : (f t).length ≤ (j' + 1) * P + r), htl, hsub,
            List.getElem?_cons_succ]
          exact ih (fun u hu => hfl u (List.mem_cons_of_mem t hu)) j' hj' r hr
    rw [hflat_get _ _ (fun _ _ => by simp) idx (by simpa [stage1PackTags] using hidx) k hk]
    simp [List.getD_eq_getElem?_getD, hk]

/-- Zero-column lemma: `bluesteinDFTFixed` of the all-zero vector is the all-zero vector! -/
lemma bluesteinDFTFixed_replicate_zero (B : ℕ) (ω_fx : FxComplex) (J : ℕ) :
    bluesteinDFTFixed B ω_fx (List.replicate J ((0, 0) : FxComplex)) = List.replicate J ((0, 0) : FxComplex) := by
  unfold bluesteinDFTFixed
  have hlen : (List.replicate J ((0, 0) : FxComplex)).length = J := List.length_replicate
  simp only [hlen]
  have hu_zero : ∀ j < J, fxMul B ((List.replicate J ((0, 0) : FxComplex)).getD j (0, 0)) (fxConj (chirpFixed B ω_fx j)) = (0, 0) := by
    intro j hj
    have hget : (List.replicate J ((0, 0) : FxComplex)).getD j (0, 0) = (0, 0) := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [hget]; simp [fxMul, intDivPow2]
  have hu_eq_rep : ((List.range J).map fun j => fxMul B ((List.replicate J ((0, 0) : FxComplex)).getD j (0, 0)) (fxConj (chirpFixed B ω_fx j))) =
      List.replicate J ((0, 0) : FxComplex) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact hu_zero j (by simp at hj2; exact hj2)
  have hpoly_zero : ∀ r : ℕ,
      polyMulFxCoeff (List.replicate J ((0, 0) : FxComplex)).reverse
        ((List.range (2 * J)).map fun r => chirpFixed B ω_fx r) r = (0, 0) := by
    intro r
    have hrev_zero : ∀ i,
        ((List.replicate J ((0, 0) : FxComplex)).reverse.map Prod.fst).getD i 0 = 0 ∧
        ((List.replicate J ((0, 0) : FxComplex)).reverse.map Prod.snd).getD i 0 = 0 := by
      intro i
      rw [List.reverse_replicate]
      by_cases hi : i < J <;> simp [List.getD_eq_getElem?_getD, hi]
    have hp1 : ∀ (v : List ℤ),
        polyMulIntCoeff ((List.replicate J ((0, 0) : FxComplex)).reverse.map Prod.fst) v r = 0 := by
      intro v; unfold polyMulIntCoeff
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have h0 := (hrev_zero i).1
      split_ifs
      · rw [h0, zero_mul]
      · rfl
    have hp2 : ∀ (v : List ℤ),
        polyMulIntCoeff ((List.replicate J ((0, 0) : FxComplex)).reverse.map Prod.snd) v r = 0 := by
      intro v; unfold polyMulIntCoeff
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have h0 := (hrev_zero i).2
      split_ifs
      · rw [h0, zero_mul]
      · rfl
    unfold polyMulFxCoeff
    rw [hp1, hp1, hp2, hp2]; simp
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  have hkJ : k < J := by simp at hk2; exact hk2
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, hu_eq_rep]
  have hconv_zero : ((((List.range ((List.replicate J ((0, 0) : FxComplex)).length +
      ((List.range (2 * J)).map fun r => chirpFixed B ω_fx r).length)).map
      (polyMulFxCoeff (List.replicate J ((0, 0) : FxComplex)).reverse
        ((List.range (2 * J)).map fun r => chirpFixed B ω_fx r))).drop (J - 1)).take J).getD k (0, 0) = (0, 0) := by
    simp only [List.length_replicate, List.length_map, List.length_range]
    have hlt : k < ((((List.range (J + 2 * J)).map
        (polyMulFxCoeff (List.replicate J ((0, 0) : FxComplex)).reverse
          ((List.range (2 * J)).map fun r => chirpFixed B ω_fx r))).drop (J - 1)).take J).length := by
      simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    exact hpoly_zero _
  rw [hconv_zero]; simp [intDivPow2, fxMul]

lemma natListToFx_replicate_zero (B J P : ℕ) :
    natListToFx B J (List.replicate P 0) = List.replicate J (0, 0) := by
  unfold natListToFx
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  have hjJ : j < J := by simp at hj2; exact hj2
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  by_cases hjP : j < P <;> simp [List.getD_eq_getElem?_getD, hjP]

/-- Sparse lookup of a tag in `(tags, vals)` (returns `(0, 0)` if `tag ∉ tags`). -/
def stage1Lookup : List ℕ → List FxComplex → ℕ → FxComplex
  | [], _, _ => (0, 0)
  | _, [], _ => (0, 0)
  | t :: ts, v :: vs, key => if t = key then v else stage1Lookup ts vs key

lemma stage1Lookup_of_getElem {tags : List ℕ} {vals : List FxComplex}
    (hnd : tags.Pairwise (· < ·)) (hlen : tags.length = vals.length)
    {idx : ℕ} (hidx : idx < tags.length) :
    stage1Lookup tags vals (tags.getD idx 0) = vals.getD idx (0, 0) := by
  induction tags generalizing vals idx with
  | nil => simp at hidx
  | cons t ts ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      obtain ⟨ht_lt, hpw⟩ := List.pairwise_cons.mp hnd
      cases idx with
      | zero => simp [stage1Lookup]
      | succ j =>
        have hj : j < ts.length := by simp at hidx; omega
        have hmem : ts.getD j 0 ∈ ts := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact List.getElem_mem hj
        have hne : t ≠ ts.getD j 0 := Nat.ne_of_lt (ht_lt _ hmem)
        simp only [List.getD_cons_succ, stage1Lookup, hne, ↓reduceIte]
        exact ih hpw (by simp at hlen; omega) hj

lemma stage1Lookup_eq_zero_of_not_mem {tags : List ℕ} {vals : List FxComplex} {key : ℕ}
    (hnot : key ∉ tags) : stage1Lookup tags vals key = (0, 0) := by
  induction tags generalizing vals with
  | nil => simp [stage1Lookup]
  | cons t ts ih =>
    cases vals with
    | nil => simp [stage1Lookup]
    | cons v vs =>
      have hne : t ≠ key := fun h => hnot (h ▸ List.mem_cons_self ..)
      have hnot' : key ∉ ts := fun h => hnot (List.mem_cons_of_mem t h)
      simp only [stage1Lookup, hne, ↓reduceIte]
      exact ih hnot'

/-- Pure function computed by `tmConvStage1Half M`: returns `(tags, slices)` where
`tags` is strictly ascending of length `r ≤ ρ(W3)`, `slices` has length `J = 2^s`, and
each slice `slices[k]` has length `r` holding the `k`-th Bluestein DFT evaluation of every
occupied residue column! -/
def stage1HalfFn (cp : ConvParams) (isX isWeighted : Bool) (ω : FxComplex) (xs : List ℕ) :
    List ℕ × List (List FxComplex) :=
  let W1 := cpW1 cp; let Q := cpQ cp; let B2 := cpB2 cp; let R4 := cpR4 cp
  let P := cpP cp; let J := cpJ cp; let B := cpB cp; let B3 := cpB3 cp
  let recs := xs.map (stage1MakeRec W1 Q B2 R4 P isX isWeighted)
  let sorted := mergeSortNatPair recs
  let kv := stage1Collapse sorted
  let tags := stage1PackTags P kv
  let flatCols := stage1PackFlat P kv
  let r := tags.length
  let cols := chunkExactFast r P flatCols
  let dftCols := cols.map fun col => bluesteinDFTFn (B, (B3, (ω, natListToFx B J col)))
  let flatDFT := dftCols.flatten
  let transDFT := matTransposeD (0, 0) r J flatDFT
  let slices := chunkExactFast J r transDFT
  (tags, slices)

/-- **Master Exactness Theorem for Stage 1 (`stage1HalfFn_spec`):**
Under standard parameter & packing hypotheses (`bluesteinDFTFn` exact via `tmBluesteinDFT_exact`),
for EVERY residue `u < Q * W1` and EVERY DFT node `k < J = 2^s`, looking up `stage1Tag isX W1 Q u`
in `(tags, slices[k])` equals the exact `k`-th Bluestein DFT evaluation of the packed column
`packWeightedCol` (if `isWeighted = true`) or `packUnweightedCol` (if `isWeighted = false`)! -/
theorem stage1HalfFn_spec (cp : ConvParams) (isX isWeighted : Bool) (ω : FxComplex) (xs : List ℕ)
    (hW1 : 1 ≤ cpW1 cp) (hQ : 1 ≤ cpQ cp) (hB2 : 1 ≤ cpB2 cp) (hP : 1 ≤ cpP cp)
    (hxs : ∀ x ∈ xs, x < cpP cp * cpB2 cp * cpW3 cp)
    (hDFT_exact : ∀ col : List ℕ, col.length = cpP cp →
      (∀ k < cpP cp, col.getD k 0 ≤
        if isWeighted then (xs.map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum
        else xs.length) →
      bluesteinDFTFn (cpB cp, (cpB3 cp, (ω, natListToFx (cpB cp) (cpJ cp) col))) =
      bluesteinDFTFixed (cpB cp) ω (natListToFx (cpB cp) (cpJ cp) col)) :
    let res := stage1HalfFn cp isX isWeighted ω xs
    res.1.Pairwise (· < ·) ∧
    (∀ t ∈ res.1, t < cpW3 cp) ∧
    res.2.length = cpJ cp ∧
    (∀ sl ∈ res.2, sl.length = res.1.length) ∧
    (∀ u < cpW3 cp, ∀ k < cpJ cp,
      stage1Lookup res.1 (res.2.getD k []) (stage1Tag isX (cpW1 cp) (cpQ cp) u) =
        (bluesteinDFTFixed (cpB cp) ω
          (natListToFx (cpB cp) (cpJ cp)
            (if isWeighted then packWeightedCol (cpB2 cp) (cpW3 cp) (cpR4 cp) (cpP cp) xs u
             else packUnweightedCol (cpB2 cp) (cpW3 cp) (cpP cp) xs u))).getD k (0, 0)) := by
  set W1 := cpW1 cp; set Q := cpQ cp; set W3 := cpW3 cp; set B2 := cpB2 cp
  set R4 := cpR4 cp; set P := cpP cp; set J := cpJ cp; set B := cpB cp; set B3 := cpB3 cp
  set recs := xs.map (stage1MakeRec W1 Q B2 R4 P isX isWeighted)
  set sorted := mergeSortNatPair recs
  set kv := stage1Collapse sorted
  set tags := stage1PackTags P kv
  set flatCols := stage1PackFlat P kv
  set r := tags.length
  set cols := chunkExactFast r P flatCols
  set dftCols := cols.map fun col => bluesteinDFTFn (B, (B3, (ω, natListToFx B J col)))
  set flatDFT := dftCols.flatten
  set transDFT := matTransposeD (0, 0) r J flatDFT
  set slices := chunkExactFast J r transDFT
  have hperm : sorted.Perm recs := mergeSortNatPair_perm recs
  have hsort : sorted.Pairwise (fun a b => a.1 ≤ b.1) := mergeSortNatPair_sorted recs
  obtain ⟨hkv_pw, hkv_mem, hkv_sum⟩ := stage1Collapse_spec sorted hsort
  obtain ⟨htags_pw, htags_mem, htags_cover, hflat_len, hflat_get⟩ := stage1Pack_spec hP kv hkv_pw
  have hr_def : tags.length = r := rfl
  rw [hr_def] at hflat_len
  have hcols_eq : cols = chunkExact r P flatCols := chunkExactFast_eq_chunkExact flatCols hflat_len
  have hcols_len : cols.length = r := by rw [hcols_eq]; exact chunkExact_length r P flatCols
  have hcols_sub : ∀ col ∈ cols, col.length = P := by
    intro col hcol; rw [hcols_eq] at hcol
    rcases List.mem_map.mp hcol with ⟨idx, hidx, rfl⟩
    have hi := List.mem_range.mp hidx
    rw [List.length_take, List.length_drop, hflat_len]
    have h1 : (idx + 1) * P ≤ r * P := Nat.mul_le_mul_right P (by omega)
    have h2 : (idx + 1) * P = idx * P + P := by ring
    omega
  -- Every `col ∈ cols` matches `hDFT_exact`'s value bound!
  have hkv_le_sum : ∀ key : ℕ, kvSumForKey kv key ≤
      if isWeighted then (xs.map fun x => 2 ^ (R4 * ((x / W3) % B2))).sum else xs.length := by
    intro key
    rw [hkv_sum key, kvSumForKey_perm hperm key]
    unfold kvSumForKey
    have hmap_le : ∀ ys : List ℕ,
        ((ys.map (stage1MakeRec W1 Q B2 R4 P isX isWeighted)).map fun p => if p.1 = key then p.2 else 0).sum ≤
        if isWeighted then (ys.map fun x => 2 ^ (R4 * ((x / W3) % B2))).sum else ys.length := by
      intro ys; induction ys with
      | nil => cases isWeighted <;> simp
      | cons y yr ihy =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        cases isWeighted
        · simp only [Bool.false_eq_true, ↓reduceIte] at ihy ⊢
          by_cases h : (stage1MakeRec W1 Q B2 R4 P isX false y).1 = key
          · simp only [h, ↓reduceIte]
            have h2 : (stage1MakeRec W1 Q B2 R4 P isX false y).2 = 1 := by simp [stage1MakeRec]
            rw [h2]; omega
          · simp only [h, ↓reduceIte]; omega
        · simp only [↓reduceIte] at ihy ⊢
          by_cases h : (stage1MakeRec W1 Q B2 R4 P isX true y).1 = key
          · simp only [h, ↓reduceIte]
            have h2 : (stage1MakeRec W1 Q B2 R4 P isX true y).2 = 2 ^ (R4 * ((y / W3) % B2)) := rfl
            rw [h2]; exact Nat.add_le_add_left ihy _
          · simp only [h, ↓reduceIte, zero_add]; exact le_trans ihy (Nat.le_add_left _ _)
    exact hmap_le xs
  have hcol_get_eq : ∀ idx < r, ∀ k < P,
      (cols.getD idx []).getD k 0 = kvSumForKey kv (tags.getD idx 0 * P + k) := by
    intro idx hidx k hk
    rw [hcols_eq]
    have hget_col : (chunkExact r P flatCols).getD idx [] = (flatCols.drop (idx * P)).take P := by
      unfold chunkExact; simp [List.getD_eq_getElem?_getD, hidx]
    rw [hget_col]
    have h1 : (idx + 1) * P ≤ r * P := Nat.mul_le_mul_right P (by omega)
    have h2 : (idx + 1) * P = idx * P + P := by ring
    have hlt : idx * P + k < flatCols.length := by rw [hflat_len]; omega
    have hlt2 : k < ((flatCols.drop (idx * P)).take P).length := by
      rw [List.length_take, List.length_drop, hflat_len]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
        List.getElem_take, List.getElem_drop]
    have := hflat_get idx hidx k hk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at this
  have hdft_eq : ∀ idx < r,
      dftCols.getD idx [] = bluesteinDFTFixed B ω (natListToFx B J (cols.getD idx [])) := by
    intro idx hidx
    have hidx_c : idx < cols.length := by rw [hcols_len]; exact hidx
    have hget_d : dftCols.getD idx [] = bluesteinDFTFn (B, (B3, (ω, natListToFx B J (cols.getD idx [])))) := by
      dsimp only [dftCols]
      simp [List.getD_eq_getElem?_getD, hidx_c]
    rw [hget_d]
    apply hDFT_exact
    · exact hcols_sub _ (by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_c, Option.getD_some]
        exact List.getElem_mem hidx_c)
    · intro k hk; rw [hcol_get_eq idx hidx k hk]; exact hkv_le_sum _
  have hdft_len : dftCols.length = r := by dsimp only [dftCols]; rw [List.length_map, hcols_len]
  have hdft_sub_len : ∀ d ∈ dftCols, d.length = J := by
    intro d hd
    rcases List.mem_iff_getElem.mp hd with ⟨idx, hidx, rfl⟩
    have hidx_r : idx < r := by rw [← hdft_len]; exact hidx
    have hget : dftCols.getD idx [] = dftCols[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
    rw [← hget, hdft_eq idx hidx_r]
    simp [bluesteinDFTFixed, natListToFx]
  have hflatDFT_len : flatDFT.length = r * J := by
    dsimp only [flatDFT]
    rw [List.length_flatten]
    have hmap_const : dftCols.map List.length = List.replicate r J := by
      refine List.ext_getElem (by simp [hdft_len]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hdft_sub_len _ (List.getElem_mem (by simp at hi1; exact hi1))
    rw [hmap_const, List.sum_replicate, smul_eq_mul]
  have htrans_len : transDFT.length = J * r := by
    dsimp only [transDFT]
    rw [matTransposeD_length]
  have hslices_eq : slices = chunkExact J r transDFT := chunkExactFast_eq_chunkExact transDFT htrans_len
  have htags_lt : ∀ t ∈ tags, t < W3 := by
    intro t ht
    rcases htags_mem t ht with ⟨p, hp_kv, rfl⟩
    rcases hkv_mem p hp_kv with ⟨q, hq_sort, hq1⟩
    have hq_recs : q ∈ recs := hperm.subset hq_sort
    rcases List.mem_map.mp hq_recs with ⟨x, hx, rfl⟩
    have hx_lt := hxs x hx
    dsimp only [stage1MakeRec] at hq1
    have hW3_def : Q * W1 = W3 := rfl
    have hq1_lt : x / W3 < P * B2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hk_lt : (x / W3) / B2 < P := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hu_lt : x % W3 < W3 := Nat.mod_lt x (Nat.mul_pos hQ hW1)
    have hdiv : p.1 / P = stage1Tag isX W1 Q (x % W3) := by
      rw [← hq1, hW3_def, Nat.mul_comm _ P, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk_lt, add_zero]
    rw [hdiv]
    exact stage1Tag_lt hW1 hu_lt
  have hslices_len : slices.length = J := by rw [hslices_eq]; exact chunkExact_length J r transDFT
  have hslices_sub : ∀ sl ∈ slices, sl.length = r := by
    intro sl hsl; rw [hslices_eq] at hsl
    rcases List.mem_map.mp hsl with ⟨k, hk, rfl⟩
    have hkJ := List.mem_range.mp hk
    rw [List.length_take, List.length_drop, htrans_len]
    have h1 : (k + 1) * r ≤ J * r := Nat.mul_le_mul_right r hkJ
    have h2 : (k + 1) * r = k * r + r := by ring
    omega
  dsimp only [stage1HalfFn]
  refine ⟨htags_pw, htags_lt, hslices_len, hslices_sub, ?_⟩
  intro u hu k hk
  set tag := stage1Tag isX W1 Q u
  -- Helper: `flatDFT.getD (idx * J + k) (0, 0) = (dftCols.getD idx []).getD k (0, 0)`
  have hflatDFT_get : ∀ idx < r,
      flatDFT.getD (idx * J + k) (0, 0) = (dftCols.getD idx []).getD k (0, 0) := by
    intro idx hidx
    have hgen : ∀ (ds : List (List FxComplex)), (∀ d ∈ ds, d.length = J) →
        ∀ j < ds.length, (ds.flatten).getD (j * J + k) (0, 0) = (ds.getD j []).getD k (0, 0) := by
      intro ds hdl; induction ds with
      | nil => intro j hj; simp at hj
      | cons d dr ih =>
        intro j hj
        have hdl0 : d.length = J := hdl d (List.mem_cons_self ..)
        cases j with
        | zero =>
          simp only [Nat.zero_mul, zero_add, List.flatten_cons, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : k < d.length), List.getElem?_cons_zero, Option.getD_some]
        | succ j' =>
          have hj' : j' < dr.length := by simp at hj; omega
          have hge : d.length ≤ (j' + 1) * J + k := by
            have : (j' + 1) * J = j' * J + J := by ring
            omega
          have hsub : (j' + 1) * J + k - d.length = j' * J + k := by
            have : (j' + 1) * J = j' * J + J := by ring
            omega
          simp only [List.flatten_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
            hsub, List.getElem?_cons_succ]
          have := ih (fun e he => hdl e (List.mem_cons_of_mem d he)) j' hj'
          simpa [List.getD_eq_getElem?_getD] using this
    exact hgen dftCols hdft_sub_len idx (by rw [hdft_len]; exact hidx)
  by_cases hmem_tag : tag ∈ tags
  · rcases List.mem_iff_getElem.mp hmem_tag with ⟨idx, hidx, htag_eq⟩
    have hidx_r : idx < r := hidx
    have htag_get : tags.getD idx 0 = tag := by
      simp [List.getD_eq_getElem?_getD, hidx, htag_eq]
    have hsl_len : (slices.getD k []).length = r := by
      have hk_s : k < slices.length := by rw [hslices_len]; exact hk
      have hmem_sl : slices.getD k [] ∈ slices := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_s, Option.getD_some]
        exact List.getElem_mem hk_s
      exact hslices_sub _ hmem_sl
    change stage1Lookup tags (slices.getD k []) tag = _
    rw [← htag_get, stage1Lookup_of_getElem htags_pw (by rw [hsl_len]) hidx_r]
    -- Unfold `slices.getD k []` → `transDFT.getD (k * r + idx) (0, 0)` → `flatDFT.getD (idx * J + k) (0, 0)`!
    have hsl_get : (slices.getD k []).getD idx (0, 0) = transDFT.getD (k * r + idx) (0, 0) := by
      rw [hslices_eq]
      have h1 : (chunkExact J r transDFT).getD k [] = (transDFT.drop (k * r)).take r := by
        unfold chunkExact; simp [List.getD_eq_getElem?_getD, hk]
      rw [h1]
      have h1' : (k + 1) * r ≤ J * r := Nat.mul_le_mul_right r (by omega)
      have h2' : (k + 1) * r = k * r + r := by ring
      have hkr_lt : k * r + idx < transDFT.length := by rw [htrans_len]; omega
      have hlt2 : idx < ((transDFT.drop (k * r)).take r).length := by
        rw [List.length_take, List.length_drop, htrans_len]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
          List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hkr_lt, Option.getD_some]
    rw [hsl_get]
    have htr_get : transDFT.getD (k * r + idx) (0, 0) = flatDFT.getD (idx * J + k) (0, 0) :=
      matTransposeD_getD (0, 0) r J flatDFT hk hidx_r
    rw [htr_get, hflatDFT_get idx hidx_r, hdft_eq idx hidx_r]
    -- Finally show `cols.getD idx [] = packCol`!
    have hcol_eq_pack : cols.getD idx [] =
        if isWeighted then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u := by
      have hcol_len : (cols.getD idx []).length = P := by
        have hidx_c : idx < cols.length := by rw [hcols_len]; exact hidx_r
        exact hcols_sub _ (by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_c, Option.getD_some]
          exact List.getElem_mem hidx_c)
      have hpack_len : (if isWeighted then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u).length = P := by
        cases isWeighted <;> simp [packWeightedCol_length, packUnweightedCol_length]
      refine List.ext_getElem (by rw [hcol_len, hpack_len]) fun j hj1 hj2 => ?_
      have hjP : j < P := by rw [hcol_len] at hj1; exact hj1
      have hlhs : (cols.getD idx [])[j] = (cols.getD idx []).getD j 0 := by
        symm; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
      have hrhs : (if isWeighted then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u)[j] =
          (if isWeighted then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u).getD j 0 := by
        symm; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
      rw [hlhs, hrhs, hcol_get_eq idx hidx_r j hjP, htag_get, hkv_sum, kvSumForKey_perm hperm,
          kvSumForKey_stage1MakeRec_eq hW1 hQ hB2 hP isX isWeighted xs hxs hu hjP]
      cases isWeighted
      · simp only [Bool.false_eq_true, ↓reduceIte, packUnweightedCol_getD xs u j hjP]; rfl
      · simp only [↓reduceIte, packWeightedCol_getD xs u j hjP]; rfl
    rw [hcol_eq_pack]
  · -- `tag ∉ tags`: lookup returns `(0, 0)`, and packed column is all zeros!
    change stage1Lookup tags (slices.getD k []) tag = _
    rw [stage1Lookup_eq_zero_of_not_mem hmem_tag]
    have hcol_zero : (if isWeighted then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u) =
        List.replicate P 0 := by
      have hpack_len : (if isWeighted then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u).length = P := by
        cases isWeighted <;> simp [packWeightedCol_length, packUnweightedCol_length]
      refine List.ext_getElem (by rw [hpack_len, List.length_replicate]) fun j hj1 hj2 => ?_
      have hjP : j < P := by rw [hpack_len] at hj1; exact hj1
      simp only [List.getElem_replicate]
      have hlhs : (if isWeighted then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u)[j] =
          (if isWeighted then packWeightedCoeff B2 (Q * W1) R4 xs u j else packUnweightedCoeff B2 (Q * W1) xs u j) := by
        cases isWeighted
        · simp only [Bool.false_eq_true, ↓reduceIte, packUnweightedCol, List.getElem_map, List.getElem_range]; rfl
        · simp only [↓reduceIte, packWeightedCol, List.getElem_map, List.getElem_range]; rfl
      rw [hlhs]
      rw [← kvSumForKey_stage1MakeRec_eq hW1 hQ hB2 hP isX isWeighted xs hxs hu hjP,
          ← kvSumForKey_perm hperm, ← hkv_sum]
      refine kvSumForKey_eq_zero_of_not_mem fun p hp heq => ?_
      have hdiv : p.1 / P = tag := by
        rw [heq, Nat.mul_comm _ P, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hjP, add_zero]
      exact hmem_tag (hdiv ▸ htags_cover p hp)
    rw [hcol_zero, natListToFx_replicate_zero, bluesteinDFTFixed_replicate_zero]
    simp [List.getD_eq_getElem?_getD, hk]

/-! ## Section 3: TM2Spec Machines & Complexity Bounds for Stage 1 -/

/-! ### 3.0: Generic Constant-State Scan-Map Bounds (`tmListScanMap_constState_bounds`) -/

lemma listScanMap_constState_eq {σ α β : Type} (g : σ → α → β) (s : σ) (xs : List α) :
    listScanMap (fun q : σ × α => (q.1, g q.1 q.2)) s xs = xs.map (g s) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [listScanMap, ih]

/-- Universal time, space, and output-size bounds for `tmListScanMap` when the state `s : σ`
is read-only (constant across all elements of `xs`). -/
lemma tmListScanMap_constState_bounds {σ α β : Type}
    (es : σ → List Bool) (ea : α → List Bool) (eb : β → List Bool)
    (g : σ → α → β)
    (M_step : TM2Spec (pairBitEnc es ea) (pairBitEnc es eb) (fun q : σ × α => (q.1, g q.1 q.2)))
    (s : σ) (xs : List α)
    (T_el O_el : α → ℕ) (S_max : ℕ)
    (hT : ∀ a ∈ xs, M_step.timeOf (s, a) ≤ T_el a)
    (hS : ∀ a ∈ xs, M_step.spaceOf (s, a) ≤ S_max)
    (hO : ∀ a ∈ xs, (eb (g s a)).length ≤ O_el a) :
    (tmListScanMap es ea eb (fun q => (q.1, g q.1 q.2)) M_step).timeOf (s, xs) ≤
      2 * (xs.map T_el).sum + 24 * (xs.length + 1) * ((es s).length + 3) +
        4 * (listBitEnc ea xs).length + 10 * (xs.map O_el).sum + 4 * xs.length + 30 ∧
    (tmListScanMap es ea eb (fun q => (q.1, g q.1 q.2)) M_step).spaceOf (s, xs) ≤
      S_max + 12 * (es s).length + 2 * (listBitEnc ea xs).length +
        6 * (xs.map O_el).sum + 4 * xs.length + 20 ∧
    (listBitEnc eb (xs.map (g s))).length ≤ 2 * (xs.map O_el).sum + 2 * xs.length := by
  have hout : (listBitEnc eb (xs.map (g s))).length ≤ 2 * (xs.map O_el).sum + 2 * xs.length := by
    have hgen : ∀ ys : List α, (∀ a ∈ ys, (eb (g s a)).length ≤ O_el a) →
        (listBitEnc eb (ys.map (g s))).length ≤ 2 * (ys.map O_el).sum + 2 * ys.length := by
      intro ys; induction ys with
      | nil => intro _; simp [listBitEnc]
      | cons a rest ih =>
        intro hy
        have ha := hy a (List.mem_cons_self ..)
        have hr := ih fun b hb => hy b (List.mem_cons_of_mem a hb)
        have hc : (listBitEnc eb (g s a :: rest.map (g s))).length =
            2 * (eb (g s a)).length + 2 + (listBitEnc eb (rest.map (g s))).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    exact hgen xs hO
  let step : σ × α → σ × β := fun q => (q.1, g q.1 q.2)
  have hT_sum : listScanTime step (fun q => 2 * M_step.timeOf q + 6 * (es q.1).length + 8 * (ea q.2).length +
        18 * (es (step q).1).length + 6 * (eb (step q).2).length + 52) s xs ≤
      2 * (xs.map T_el).sum + 24 * xs.length * ((es s).length + 3) +
        4 * (listBitEnc ea xs).length + 6 * (xs.map O_el).sum := by
    have hgen : ∀ ys : List α, (∀ a ∈ ys, M_step.timeOf (s, a) ≤ T_el a) →
        (∀ a ∈ ys, (eb (g s a)).length ≤ O_el a) →
        listScanTime step (fun q => 2 * M_step.timeOf q + 6 * (es q.1).length + 8 * (ea q.2).length +
            18 * (es (step q).1).length + 6 * (eb (step q).2).length + 52) s ys ≤
          2 * (ys.map T_el).sum + 24 * ys.length * ((es s).length + 3) +
            4 * (listBitEnc ea ys).length + 6 * (ys.map O_el).sum := by
      intro ys; induction ys with
      | nil => intro _ _; simp [listScanTime]
      | cons a rest ih =>
        intro hTy hOy
        have haT := hTy a (List.mem_cons_self ..)
        have haO := hOy a (List.mem_cons_self ..)
        have hr := ih (fun b hb => hTy b (List.mem_cons_of_mem a hb))
          (fun b hb => hOy b (List.mem_cons_of_mem a hb))
        have hlc : (listBitEnc ea (a :: rest)).length = 2 * (ea a).length + 2 + (listBitEnc ea rest).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        simp only [listScanTime, step, List.map_cons, List.sum_cons, List.length_cons] at hr ⊢
        have hmul : 24 * (rest.length + 1) * ((es s).length + 3) =
            24 * rest.length * ((es s).length + 3) + 24 * (es s).length + 72 := by ring
        omega
    exact hgen xs hT hO
  have hS_max : listScanSpace step (fun q => M_step.spaceOf q + 4 * (es q.1).length + 2 * (ea q.2).length +
        4 * (es (step q).1).length + 2 * (eb (step q).2).length + 12) s xs ≤
      S_max + 8 * (es s).length + (listBitEnc ea xs).length + 2 * (xs.map O_el).sum + 12 := by
    have hgen : ∀ ys : List α, (∀ a ∈ ys, M_step.spaceOf (s, a) ≤ S_max) →
        (∀ a ∈ ys, (eb (g s a)).length ≤ O_el a) →
        listScanSpace step (fun q => M_step.spaceOf q + 4 * (es q.1).length + 2 * (ea q.2).length +
            4 * (es (step q).1).length + 2 * (eb (step q).2).length + 12) s ys ≤
          S_max + 8 * (es s).length + (listBitEnc ea ys).length + 2 * (ys.map O_el).sum + 12 := by
      intro ys; induction ys with
      | nil => intro _ _; simp [listScanSpace]
      | cons a rest ih =>
        intro hSy hOy
        have haS := hSy a (List.mem_cons_self ..)
        have haO := hOy a (List.mem_cons_self ..)
        have hr := ih (fun b hb => hSy b (List.mem_cons_of_mem a hb))
          (fun b hb => hOy b (List.mem_cons_of_mem a hb))
        have hlc : (listBitEnc ea (a :: rest)).length = 2 * (ea a).length + 2 + (listBitEnc ea rest).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        simp only [listScanSpace, step, List.map_cons, List.sum_cons] at hr ⊢
        exact max_le (by omega) (by omega)
    exact hgen xs hS hO
  have hT0 := tmListScanMap_timeOf_le es ea eb step M_step (s, xs)
  have hS0 := tmListScanMap_spaceOf_le es ea eb step M_step (s, xs)
  dsimp only [step] at hT0 hS0 hT_sum hS_max
  rw [listScanMap_constState_eq] at hT0 hS0
  have hp_len := pairBitEnc_length es (listBitEnc ea) (s, xs)
  dsimp only at hp_len
  have hmul_s : 24 * (xs.length + 1) * ((es s).length + 3) =
      24 * xs.length * ((es s).length + 3) + 24 * (es s).length + 72 := by ring
  exact ⟨by omega, by omega, hout⟩

/-! ### 3.1: `tmNatToFx` and `tmNatListToFx` -/

/-- Convert `(B, a) : ℕ × ℕ` to `(((a * 2 ^ B : ℕ) : ℤ), 0) : FxComplex`. -/
noncomputable def tmNatToFx :
    TM2Spec nat2Enc fxComplexEnc (fun p : ℕ × ℕ => (((p.2 * 2 ^ p.1 : ℕ) : ℤ), (0 : ℤ))) :=
  let mInt := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc false) tmNatShiftL)
    tmSignMagToInt
  tmSpecCongr (TM2Spec.pair mInt (TM2Spec.const nat2Enc intBitEnc (0 : ℤ))) (fun p => by
    dsimp only [signMagToInt]; simp)

lemma hasTSO_tmNatToFx :
    HasTSO (fun p : ℕ × ℕ => p.1 + (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => p.1 + (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => p.1 + (natEnc p.2).length + 1) tmNatToFx := by
  have hSM : IsLinM tmSignMagToInt := by
    refine ⟨40, fun q _ => ?_⟩
    dsimp only
    have ht := tmSignMagToInt_timeOf_le q
    have hs := tmSignMagToInt_spaceOf_le q
    have hp := pairBitEnc_length boolBitEnc natEnc q
    have hb : (boolBitEnc q.1).length = 1 := rfl
    have ho : (intBitEnc (signMagToInt q)).length = (natEnc q.2).length + 1 := by
      rw [intBitEnc_length, signMagToInt_natAbs]
    exact ⟨by omega, by omega, by omega⟩
  have hInt := hasTSOOn_comp (P := fun _ => True) (fun _ _ => trivial)
    (hasTSOOn_pair (hasTSOOn_of_hasTSO (hasTSO_const nat2Enc boolBitEnc false))
      (hasTSOOn_of_hasTSO hasTSO_tmNatShiftL))
    hSM
  have hAll := hasTSOOn_pair hInt (hasTSOOn_of_hasTSO (hasTSO_const nat2Enc intBitEnc (0 : ℤ)))
  unfold tmNatToFx
  refine hasTSOOn_congr _ (fun p => by dsimp only [signMagToInt]; simp)
    (hasTSOOn_mono 80 (fun _ _ => trivial) ?_ ?_ ?_ hAll) <;>
  · intro ⟨b, a⟩ _
    have hb : (boolBitEnc false).length = 1 := rfl
    have h0 : (intBitEnc (0 : ℤ)).length = 1 := rfl
    have hsh : (natEnc (a * 2 ^ b)).length ≤ b + (natEnc a).length + 1 := by
      by_cases ha : a = 0
      · subst ha; simp [natEnc_length]
      · rw [natEnc_length, natEnc_length]
        have hlt : a * 2 ^ b < 2 ^ (b + a.size) := by
          rw [pow_add, Nat.mul_comm (2 ^ b)]
          exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)
        have := Nat.size_le.mpr hlt; omega
    have hi : (intBitEnc (signMagToInt (false, a * 2 ^ b))).length = (natEnc (a * 2 ^ b)).length + 1 := by
      rw [intBitEnc_length, signMagToInt_natAbs]
    dsimp only [nat2Enc]
    simp only [pairBitEnc_length, hb, h0]
    omega

/-- Fast linear-pass version of `natListToFx B J col` (agrees with `natListToFx` whenever `col.length ≤ J`). -/
def natListToFxFast (B J : ℕ) (col : List ℕ) : List FxComplex :=
  (col.map fun a => (((a * 2 ^ B : ℕ) : ℤ), (0 : ℤ))) ++ List.replicate (J - col.length) ((0, 0) : FxComplex)

lemma natListToFxFast_eq_natListToFx {B J : ℕ} {col : List ℕ} (hlen : col.length ≤ J) :
    natListToFxFast B J col = natListToFx B J col := by
  unfold natListToFxFast natListToFx
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  have hjJ : j < J := by simp at hj2; exact hj2
  simp only [List.getElem_map, List.getElem_range]
  by_cases hjc : j < col.length
  · rw [List.getElem_append_left (by simp [hjc])]
    simp only [List.getElem_map]
    have hget : col.getD j 0 = col[j] := by simp [List.getD_eq_getElem?_getD, hjc]
    rw [hget]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_replicate]
    have hget : col.getD j 0 = 0 := by simp [List.getD_eq_getElem?_getD, show ¬ j < col.length by omega]
    rw [hget]
    simp

private noncomputable def tmNatToFxStep :
    TM2Spec nat2Enc (pairBitEnc natEnc fxComplexEnc) (fun p : ℕ × ℕ => (p.1, (((p.2 * 2 ^ p.1 : ℕ) : ℤ), (0 : ℤ)))) :=
  TM2Spec.pair (TM2Spec.fst natEnc natEnc) tmNatToFx

/-- `TM2Spec` computing `natListToFxFast B J col` in `O(|col| + J * (B + 1))` time & space. -/
noncomputable def tmNatListToFx :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc)) (listBitEnc fxComplexEnc)
      (fun p : (ℕ × ℕ) × List ℕ => natListToFxFast p.1.1 p.1.2 p.2) :=
  let inEnc := pairBitEnc nat2Enc (listBitEnc natEnc)
  let mB := TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc natEnc)) (TM2Spec.fst natEnc natEnc)
  let mJ := TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc natEnc)) (TM2Spec.snd natEnc natEnc)
  let mCol := TM2Spec.snd nat2Enc (listBitEnc natEnc)
  let mMapped := TM2Spec.comp (TM2Spec.pair mB mCol) (tmListScanMap natEnc natEnc fxComplexEnc _ tmNatToFxStep)
  let mPadLen := TM2Spec.comp (TM2Spec.pair mJ (TM2Spec.comp mCol (tmListLen natEnc))) tmNatSub
  let mPad := TM2Spec.comp (TM2Spec.pair mPadLen (TM2Spec.const inEnc fxComplexEnc (0, 0))) (tmReplicate fxComplexEnc)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mMapped mPad) (tmListAppend fxComplexEnc)) (fun p => by
    rcases p with ⟨⟨B, J⟩, col⟩
    dsimp only [natListToFxFast]
    congr 1
    exact listScanMap_constState_eq (fun B' a => (((a * 2 ^ B' : ℕ) : ℤ), (0 : ℤ))) B col)

lemma hasTSOOn_tmNatListToFx :
    HasTSOOn (fun p : (ℕ × ℕ) × List ℕ => p.2.length ≤ p.1.2)
      (fun p => (listBitEnc natEnc p.2).length + (p.1.2 + 1) * (p.1.1 + (natEnc p.1.1).length + (natEnc p.1.2).length + 1))
      (fun p => (listBitEnc natEnc p.2).length + (p.1.2 + 1) * (p.1.1 + (natEnc p.1.1).length + (natEnc p.1.2).length + 1))
      (fun p => (listBitEnc natEnc p.2).length + (p.1.2 + 1) * (p.1.1 + 1))
      tmNatListToFx := by
  have hStep : HasTSO (fun p : ℕ × ℕ => p.1 + (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => p.1 + (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => p.1 + (natEnc p.1).length + (natEnc p.2).length + 1) tmNatToFxStep := by
    have h := hasTSOOn_pair (P := fun _ => True)
      (hasTSOOn_of_hasTSO (hasTSO_fst natEnc natEnc)) (hasTSOOn_of_hasTSO hasTSO_tmNatToFx)
    unfold tmNatToFxStep
    refine hasTSOOn_mono 40 (fun _ _ => trivial) ?_ ?_ ?_ h <;>
    · intro p _; simp only [pairBitEnc_length]; omega
  rcases hStep with ⟨Cst, hCst⟩
  have hScanTSO : HasTSO (fun q : ℕ × List ℕ =>
        (listBitEnc natEnc q.2).length + (q.2.length + 1) * (q.1 + (natEnc q.1).length + 1))
      (fun q => (listBitEnc natEnc q.2).length + (q.2.length + 1) * (q.1 + (natEnc q.1).length + 1))
      (fun q => (listBitEnc natEnc q.2).length + (q.2.length + 1) * (q.1 + 1))
      (tmListScanMap natEnc natEnc fxComplexEnc _ tmNatToFxStep) := by
    refine ⟨4 * Cst + 500, fun q _ => ?_⟩
    rcases q with ⟨B, col⟩
    dsimp only
    have hfx_a : ∀ a : ℕ, (fxComplexEnc ((((a * 2 ^ B : ℕ) : ℤ), (0 : ℤ)))).length ≤ 2 * (B + (natEnc a).length) + 10 := by
      intro a
      have hsh : (natEnc (a * 2 ^ B)).length ≤ B + (natEnc a).length + 1 := by
        by_cases ha : a = 0
        · subst ha; simp [natEnc_length]
        · rw [natEnc_length, natEnc_length]
          have hlt : a * 2 ^ B < 2 ^ (B + a.size) := by
            rw [pow_add, Nat.mul_comm (2 ^ B)]
            exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)
          have := Nat.size_le.mpr hlt; omega
      have h0 : (intBitEnc (0 : ℤ)).length = 1 := rfl
      have h1 : (intBitEnc ((a * 2 ^ B : ℕ) : ℤ)).length = (natEnc (a * 2 ^ B)).length + 1 := by
        rw [intBitEnc_length, Int.natAbs_natCast]
      dsimp only [fxComplexEnc]
      rw [pairBitEnc_length]; dsimp only; rw [h0, h1]; omega
    have hSc := tmListScanMap_constState_bounds natEnc natEnc fxComplexEnc
      (fun B' a => (((a * 2 ^ B' : ℕ) : ℤ), (0 : ℤ))) tmNatToFxStep B col
      (fun a => Cst * (B + (natEnc B).length + (natEnc a).length + 1))
      (fun a => 2 * (B + (natEnc a).length) + 10)
      (Cst * (B + (natEnc B).length + (listBitEnc natEnc col).length + 1))
      (fun a _ => (hCst (B, a) trivial).1)
      (fun a ha => le_trans (hCst (B, a) trivial).2.1 (Nat.mul_le_mul_left Cst (by
        have := elem_length_le_listBitEnc_of_mem natEnc ha; dsimp only; omega)))
      (fun a _ => hfx_a a)
    have hsum_el : (col.map fun a => (natEnc a).length).sum ≤ (listBitEnc natEnc col).length := by
      have hgen : ∀ ys : List ℕ, (ys.map fun a => (natEnc a).length).sum ≤ (listBitEnc natEnc ys).length := by
        intro ys; induction ys with
        | nil => simp [listBitEnc]
        | cons a rest ih =>
          have hc : (listBitEnc natEnc (a :: rest)).length = 2 * (natEnc a).length + 2 + (listBitEnc natEnc rest).length := by
            simp only [listBitEnc_length, List.map_cons, List.sum_cons]
          simp only [List.map_cons, List.sum_cons]; omega
      exact hgen col
    have hsum_T : (col.map fun a => Cst * (B + (natEnc B).length + (natEnc a).length + 1)).sum =
        Cst * ((col.map fun a => (natEnc a).length).sum + col.length * (B + (natEnc B).length + 1)) := by
      have hgen : ∀ ys : List ℕ,
          (ys.map fun a => Cst * (B + (natEnc B).length + (natEnc a).length + 1)).sum =
          Cst * ((ys.map fun a => (natEnc a).length).sum + ys.length * (B + (natEnc B).length + 1)) := by
        intro ys; induction ys with
        | nil => simp
        | cons a rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
      exact hgen col
    have hsum_O : (col.map fun a => 2 * (B + (natEnc a).length) + 10).sum =
        2 * (col.map fun a => (natEnc a).length).sum + col.length * (2 * B + 10) := by
      have hgen : ∀ ys : List ℕ,
          (ys.map fun a => 2 * (B + (natEnc a).length) + 10).sum =
          2 * (ys.map fun a => (natEnc a).length).sum + ys.length * (2 * B + 10) := by
        intro ys; induction ys with
        | nil => simp
        | cons a rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
      exact hgen col
    set Lc := (listBitEnc natEnc col).length
    set M := Lc + (col.length + 1) * (B + (natEnc B).length + 1)
    have hB_M : B + (natEnc B).length + 1 ≤ (col.length + 1) * (B + (natEnc B).length + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hcl_M : col.length ≤ (col.length + 1) * (B + (natEnc B).length + 1) := by
      have := Nat.le_mul_of_pos_right (col.length + 1) (show 1 ≤ B + (natEnc B).length + 1 by omega); omega
    have h1_M : 1 ≤ M := by omega
    have hT_le : Cst * ((col.map fun a => (natEnc a).length).sum + col.length * (B + (natEnc B).length + 1)) ≤ Cst * M :=
      Nat.mul_le_mul_left Cst (by
        have h1 : col.length * (B + (natEnc B).length + 1) ≤ (col.length + 1) * (B + (natEnc B).length + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_succ col.length)
        omega)
    have hS_le : Cst * (B + (natEnc B).length + Lc + 1) ≤ Cst * M :=
      Nat.mul_le_mul_left Cst (by omega)
    have h24 : 24 * (col.length + 1) * ((natEnc B).length + 3) ≤ 72 * ((col.length + 1) * (B + (natEnc B).length + 1)) := by
      have h1 : (natEnc B).length + 3 ≤ 3 * (B + (natEnc B).length + 1) := by omega
      calc 24 * (col.length + 1) * ((natEnc B).length + 3)
          ≤ 24 * (col.length + 1) * (3 * (B + (natEnc B).length + 1)) := Nat.mul_le_mul_left _ h1
        _ = 72 * ((col.length + 1) * (B + (natEnc B).length + 1)) := by ring
    have h2B10 : col.length * (2 * B + 10) ≤ 10 * ((col.length + 1) * (B + (natEnc B).length + 1)) := by
      have h1 : 2 * B + 10 ≤ 10 * (B + (natEnc B).length + 1) := by omega
      calc col.length * (2 * B + 10) ≤ col.length * (10 * (B + (natEnc B).length + 1)) := Nat.mul_le_mul_left _ h1
        _ = 10 * (col.length * (B + (natEnc B).length + 1)) := by ring
        _ ≤ 10 * ((col.length + 1) * (B + (natEnc B).length + 1)) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have h2B10' : col.length * (2 * B + 10) ≤ 10 * ((col.length + 1) * (B + 1)) := by
      have h1 : 2 * B + 10 ≤ 10 * (B + 1) := by omega
      calc col.length * (2 * B + 10) ≤ col.length * (10 * (B + 1)) := Nat.mul_le_mul_left _ h1
        _ = 10 * (col.length * (B + 1)) := by ring
        _ ≤ 10 * ((col.length + 1) * (B + 1)) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hdist : (4 * Cst + 500) * M = 4 * (Cst * M) + 500 * M := by ring
    have hdistO : (4 * Cst + 500) * (Lc + (col.length + 1) * (B + 1)) =
        4 * (Cst * (Lc + (col.length + 1) * (B + 1))) + 500 * (Lc + (col.length + 1) * (B + 1)) := by ring
    have hcl_O : col.length ≤ (col.length + 1) * (B + 1) := by
      have := Nat.le_mul_of_pos_right (col.length + 1) (show 1 ≤ B + 1 by omega); omega
    rw [listScanMap_constState_eq (fun B' a => (((a * 2 ^ B' : ℕ) : ℤ), (0 : ℤ)))]
    rw [hsum_T, hsum_O] at hSc
    refine ⟨by rw [hdist]; omega, by rw [hdist]; omega, by rw [hdistO]; omega⟩
  -- Now compose `tmNatListToFx` in 10 lines via `hasTSOOn_comp` + `hasTSOOn_pair`!
  let P := fun p : (ℕ × ℕ) × List ℕ => p.2.length ≤ p.1.2
  let inEnc := pairBitEnc nat2Enc (listBitEnc natEnc)
  have hB := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_of_hasTSO (P := P) (hasTSO_fst nat2Enc (listBitEnc natEnc))) (hasTSO_fst natEnc natEnc)
  have hJ := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_of_hasTSO (P := P) (hasTSO_fst nat2Enc (listBitEnc natEnc))) (hasTSO_snd natEnc natEnc)
  have hCol := hasTSOOn_of_hasTSO (P := P) (hasTSO_snd nat2Enc (listBitEnc natEnc))
  have hMapped := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hB hCol) hScanTSO
  have hPadLen := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair hJ (hasTSOOn_comp (fun _ _ => trivial) hCol (hasTSO_tmListLen natEnc))) hasTSO_tmNatSub
  have hPad := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair hPadLen (hasTSOOn_of_hasTSO (P := P) (hasTSO_const inEnc fxComplexEnc (0, 0))))
    (hasTSO_tmReplicate fxComplexEnc)
  have hAll := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hMapped hPad) (hasTSO_tmListAppend fxComplexEnc)
  unfold tmNatListToFx
  refine hasTSOOn_congr _ (fun p => by
      rcases p with ⟨⟨B, J⟩, col⟩; dsimp only [natListToFxFast]; congr 1
      exact listScanMap_constState_eq (fun B' a => (((a * 2 ^ B' : ℕ) : ℤ), (0 : ℤ))) B col)
    (hasTSOOn_mono 1000 (fun _ h => h) ?_ ?_ ?_ hAll) <;>
  · intro ⟨⟨B, J⟩, col⟩ hp; dsimp only [P, inEnc, nat2Enc] at hp ⊢
    have h0fx : (fxComplexEnc (0, 0)).length = 5 := by
      dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl
    have hcol_Lc : 2 * col.length ≤ (listBitEnc natEnc col).length := listBitEnc_length_ge_two_mul_len natEnc col
    have hcol_bits : (natEnc col.length).length ≤ (listBitEnc natEnc col).length :=
      le_trans (natEnc_length_le_self col.length) (by omega)
    have hsub_bits : (natEnc (J - col.length)).length ≤ (natEnc J).length := natEnc_length_mono (Nat.sub_le J col.length)
    have hJ_mul : (col.length + 1) * (B + (natEnc B).length + 1) ≤ (J + 1) * (B + (natEnc B).length + (natEnc J).length + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hJ_mul2 : (col.length + 1) * (B + 1) ≤ (J + 1) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
    have hB_le : B + (natEnc B).length + (natEnc J).length + 1 ≤ (J + 1) * (B + (natEnc B).length + (natEnc J).length + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hB1_le : (J + 1) * (B + 1) ≤ (J + 1) * (B + (natEnc B).length + (natEnc J).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hrep1 : (J - col.length + 1) * ((natEnc (J - col.length)).length + 5 + 1) ≤
        6 * ((J + 1) * (B + (natEnc B).length + (natEnc J).length + 1)) := by
      have h1 : J - col.length + 1 ≤ J + 1 := by omega
      have h2 : (natEnc (J - col.length)).length + 5 + 1 ≤ 6 * (B + (natEnc B).length + (natEnc J).length + 1) := by omega
      calc (J - col.length + 1) * ((natEnc (J - col.length)).length + 5 + 1)
          ≤ (J + 1) * (6 * (B + (natEnc B).length + (natEnc J).length + 1)) := Nat.mul_le_mul h1 h2
        _ = 6 * ((J + 1) * (B + (natEnc B).length + (natEnc J).length + 1)) := by ring
    have hrep2 : (J - col.length + 1) * (5 + 1) ≤ 6 * ((J + 1) * (B + 1)) := by
      have h1 : J - col.length + 1 ≤ J + 1 := by omega
      have h2 : (J + 1) * 1 ≤ (J + 1) * (B + 1) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hmap_len : (listBitEnc fxComplexEnc (listScanMap (fun q : ℕ × ℕ => (q.1, (((q.2 * 2 ^ q.1 : ℕ) : ℤ), (0 : ℤ)))) B col)).length ≤
        2 * (listBitEnc natEnc col).length + 22 * ((J + 1) * (B + 1)) := by
      rw [listScanMap_constState_eq (fun B' a => (((a * 2 ^ B' : ℕ) : ℤ), (0 : ℤ)))]
      have hgen : ∀ ys : List ℕ,
          (listBitEnc fxComplexEnc (ys.map fun a => (((a * 2 ^ B : ℕ) : ℤ), (0 : ℤ)))).length ≤
          2 * (listBitEnc natEnc ys).length + ys.length * (4 * B + 22) := by
        intro ys; induction ys with
        | nil => simp [listBitEnc]
        | cons a yr ih =>
          have hsh : (natEnc (a * 2 ^ B)).length ≤ B + (natEnc a).length + 1 := by
            by_cases ha : a = 0
            · subst ha; simp [natEnc_length]
            · rw [natEnc_length, natEnc_length]
              have hlt : a * 2 ^ B < 2 ^ (B + a.size) := by
                rw [pow_add, Nat.mul_comm (2 ^ B)]
                exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)
              have := Nat.size_le.mpr hlt; omega
          have hfx : (fxComplexEnc ((((a * 2 ^ B : ℕ) : ℤ), (0 : ℤ)))).length ≤ 2 * (B + (natEnc a).length) + 10 := by
            have h0 : (intBitEnc (0 : ℤ)).length = 1 := rfl
            have h1 : (intBitEnc ((a * 2 ^ B : ℕ) : ℤ)).length = (natEnc (a * 2 ^ B)).length + 1 := by
              rw [intBitEnc_length, Int.natAbs_natCast]
            dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; dsimp only; rw [h0, h1]; omega
          have h1 : (listBitEnc fxComplexEnc ((a :: yr).map fun x => (((x * 2 ^ B : ℕ) : ℤ), (0 : ℤ)))).length =
              2 * (fxComplexEnc ((((a * 2 ^ B : ℕ) : ℤ), (0 : ℤ)))).length + 2 +
              (listBitEnc fxComplexEnc (yr.map fun x => (((x * 2 ^ B : ℕ) : ℤ), (0 : ℤ)))).length := by
            simp only [List.map_cons, listBitEnc_length, List.sum_cons]
          have h2 : (listBitEnc natEnc (a :: yr)).length = 2 * (natEnc a).length + 2 + (listBitEnc natEnc yr).length := by
            simp only [listBitEnc_length, List.map_cons, List.sum_cons]
          have h4 : (yr.length + 1) * (4 * B + 22) = yr.length * (4 * B + 22) + (4 * B + 22) := by ring
          simp only [List.length_cons]; omega
      have h1 := hgen col
      have h2 : col.length * (4 * B + 22) ≤ 22 * ((J + 1) * (B + 1)) := by
        have ha : 4 * B + 22 ≤ 22 * (B + 1) := by omega
        calc col.length * (4 * B + 22) ≤ J * (22 * (B + 1)) := Nat.mul_le_mul hp ha
          _ = 22 * (J * (B + 1)) := by ring
          _ ≤ 22 * ((J + 1) * (B + 1)) := Nat.mul_le_mul_left 22 (Nat.mul_le_mul_right _ (Nat.le_succ _))
      omega
    have hpad_len : (listBitEnc fxComplexEnc (List.replicate (J - col.length) ((0, 0) : FxComplex))).length ≤
        12 * ((J + 1) * (B + 1)) := by
      rw [listBitEnc_length, List.map_replicate, List.sum_replicate, smul_eq_mul, h0fx]
      have h1 : (J - col.length) * 12 ≤ J * 12 := Nat.mul_le_mul_right 12 (Nat.sub_le _ _)
      have h2 : J * 1 ≤ (J + 1) * (B + 1) := by
        have := Nat.mul_le_mul (Nat.le_succ J) (show 1 ≤ B + 1 by omega); omega
      nlinarith
    have h1_JB : 1 ≤ (J + 1) * (B + 1) := Nat.mul_pos (by omega) (by omega)
    simp only [pairBitEnc_length, h0fx] at hrep1 hrep2 ⊢
    omega

attribute [irreducible] tmNatToFx tmNatToFxStep tmNatListToFx

/-! ### 3.2: `tmStage1MakeRec` and `tmStage1MakeRecs` -/

abbrev Stage1RecCtx := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (Bool × Bool))
abbrev stage1RecCtxEnc : Stage1RecCtx → List Bool :=
  pairBitEnc nat4Enc (pairBitEnc natEnc (pairBitEnc boolBitEnc boolBitEnc))

/-- Extract `Stage1RecCtx` from `(cp, (isX, isWeighted))`. -/
def mkStage1RecCtx (p : ConvParams × (Bool × Bool)) : Stage1RecCtx :=
  (((cpW1 p.1, cpQ p.1), (cpB2 p.1, cpR4 p.1)), (cpP p.1, p.2))

noncomputable def tmMkStage1RecCtx :
    TM2Spec (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) stage1RecCtxEnc mkStage1RecCtx :=
  let mCp := TM2Spec.fst convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)
  let mFlags := TM2Spec.snd convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)
  let m1 := TM2Spec.comp mCp tmCp1
  let mP := TM2Spec.comp mCp tmCpP
  tmSpecCongr (TM2Spec.pair m1 (TM2Spec.pair mP mFlags)) (fun _ => rfl)

lemma isLinM_tmMkStage1RecCtx : IsLinM tmMkStage1RecCtx := by
  have h1 := isLinM_comp (hasTSO_fst convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) isLinM_tmCp1
  have hP := isLinM_comp (hasTSO_fst convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) isLinM_tmCpP
  have hF := hasTSO_snd convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)
  have hPF := hasTSOOn_pair (P := fun _ => True) hP hF
  have hAll := hasTSOOn_pair (P := fun _ => True) h1 hPF
  unfold tmMkStage1RecCtx
  refine hasTSOOn_congr _ (fun _ => rfl) (hasTSOOn_mono 20 (fun _ _ => trivial) ?_ ?_ ?_ hAll) <;>
  · intro q _; simp only [pairBitEnc_length]; omega

/-- Single-element Stage 1 record mapper (preserves read-only context `ctx : Stage1RecCtx`). -/
noncomputable def tmStage1MakeRecStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc stage1RecCtxEnc natEnc) (pairBitEnc stage1RecCtxEnc nat2Enc)
      (fun q : Stage1RecCtx × ℕ =>
        (q.1, stage1MakeRec q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) :=
  let inEnc := pairBitEnc stage1RecCtxEnc natEnc
  let mCtx := TM2Spec.fst stage1RecCtxEnc natEnc
  let mX := TM2Spec.snd stage1RecCtxEnc natEnc
  let mC1 := TM2Spec.comp mCtx (TM2Spec.fst nat4Enc (pairBitEnc natEnc (pairBitEnc boolBitEnc boolBitEnc)))
  let mC2 := TM2Spec.comp mCtx (TM2Spec.snd nat4Enc (pairBitEnc natEnc (pairBitEnc boolBitEnc boolBitEnc)))
  let mW1 := TM2Spec.comp (TM2Spec.comp mC1 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mQ  := TM2Spec.comp (TM2Spec.comp mC1 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mB2 := TM2Spec.comp (TM2Spec.comp mC1 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mR4 := TM2Spec.comp (TM2Spec.comp mC1 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mP  := TM2Spec.comp mC2 (TM2Spec.fst natEnc (pairBitEnc boolBitEnc boolBitEnc))
  let mFlags := TM2Spec.comp mC2 (TM2Spec.snd natEnc (pairBitEnc boolBitEnc boolBitEnc))
  let mIsX := TM2Spec.comp mFlags (TM2Spec.fst boolBitEnc boolBitEnc)
  let mIsW := TM2Spec.comp mFlags (TM2Spec.snd boolBitEnc boolBitEnc)
  let mW3 := TM2Spec.comp (TM2Spec.pair mQ mW1) (tmNatMul M)
  let mDM1 := TM2Spec.comp (TM2Spec.pair mX mW3) tmNatDivMod
  let mQ1 := TM2Spec.comp mDM1 (TM2Spec.fst natEnc natEnc)
  let mU  := TM2Spec.comp mDM1 (TM2Spec.snd natEnc natEnc)
  let mDM2 := TM2Spec.comp (TM2Spec.pair mQ1 mB2) tmNatDivMod
  let mK  := TM2Spec.comp mDM2 (TM2Spec.fst natEnc natEnc)
  let mJ  := TM2Spec.comp mDM2 (TM2Spec.snd natEnc natEnc)
  let mDM3 := TM2Spec.comp (TM2Spec.pair mU mW1) tmNatDivMod
  let mUDiv := TM2Spec.comp mDM3 (TM2Spec.fst natEnc natEnc)
  let mUMod := TM2Spec.comp mDM3 (TM2Spec.snd natEnc natEnc)
  let mTagX := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mUMod mQ) (tmNatMul M)) mUDiv) tmNatAdd
  let mTag := TM2Spec.cond mIsX mTagX mU
  let mKey := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mTag mP) (tmNatMul M)) mK) tmNatAdd
  let mShift := TM2Spec.comp (TM2Spec.pair mR4 mJ) (tmNatMul M)
  let mWTrue := TM2Spec.comp (TM2Spec.pair mShift (TM2Spec.const inEnc natEnc 1)) tmNatShiftL
  let mVal := TM2Spec.cond mIsW mWTrue (TM2Spec.const inEnc natEnc 1)
  tmSpecCongr (TM2Spec.pair mCtx (TM2Spec.pair mKey mVal)) (fun q => by
    rcases q with ⟨⟨⟨⟨W1, Q⟩, ⟨B2, R4⟩⟩, ⟨P, ⟨isX, isW⟩⟩⟩, x⟩
    dsimp only [stage1MakeRec, stage1Tag]
    cases isX <;> cases isW <;> simp)

lemma hasTSOOn_tmStage1MakeRecStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSOOn (fun q : Stage1RecCtx × ℕ => 1 ≤ q.1.1.2.1)
      (fun q =>
        let S := (stage1RecCtxEnc q.1).length + (natEnc q.2).length + 1
        let Wv := q.1.1.2.1 * q.1.1.2.2 + 1
        S ^ 2 + mulTimeBound M (4 * S) + Wv)
      (fun q =>
        let S := (stage1RecCtxEnc q.1).length + (natEnc q.2).length + 1
        let Wv := q.1.1.2.1 * q.1.1.2.2 + 1
        S + mulTimeBound M (4 * S) * maxPushCount M.tm + Wv)
      (fun q =>
        let S := (stage1RecCtxEnc q.1).length + (natEnc q.2).length + 1
        let Wv := q.1.1.2.1 * q.1.1.2.2 + 1
        S + Wv)
      (tmStage1MakeRecStep M) := by
  let Pred := fun q : Stage1RecCtx × ℕ => 1 ≤ q.1.1.2.1
  let inEnc := pairBitEnc stage1RecCtxEnc natEnc
  let Sf : Stage1RecCtx × ℕ → ℕ := fun q => (stage1RecCtxEnc q.1).length + (natEnc q.2).length + 1
  let Tf : Stage1RecCtx × ℕ → ℕ := fun q => Sf q ^ 2 + mulTimeBound M (4 * Sf q)
  let Spf : Stage1RecCtx × ℕ → ℕ := fun q => Sf q + mulTimeBound M (4 * Sf q) * maxPushCount M.tm
  have hlen_ctx : ∀ q : Stage1RecCtx × ℕ,
      (natEnc q.1.1.1.1).length + (natEnc q.1.1.1.2).length + (natEnc q.1.1.2.1).length +
      (natEnc q.1.1.2.2).length + (natEnc q.1.2.1).length ≤ (stage1RecCtxEnc q.1).length := by
    intro ⟨⟨⟨⟨W1, Q⟩, ⟨B2, R4⟩⟩, ⟨P, ⟨isX, isW⟩⟩⟩, x⟩
    dsimp only [stage1RecCtxEnc, nat4Enc, nat2Enc]
    simp only [pairBitEnc_length]; omega
  have hS_pos : ∀ q : Stage1RecCtx × ℕ, 1 ≤ Sf q := fun q => by dsimp only [Sf]; omega
  have hS_sq : ∀ q : Stage1RecCtx × ℕ, Sf q ≤ Sf q ^ 2 := fun q => by
    have h1 := hS_pos q
    calc Sf q = Sf q * 1 := (Nat.mul_one _).symm
      _ ≤ Sf q * Sf q := Nat.mul_le_mul_left _ h1
      _ = Sf q ^ 2 := (sq _).symm
  have hIn_S : ∀ q : Stage1RecCtx × ℕ, (pairBitEnc stage1RecCtxEnc natEnc q).length ≤ 2 * Sf q := fun q => by
    dsimp only [Sf]; rw [pairBitEnc_length]; omega
  have hCtx := hasTSOOn_of_hasTSO (P := Pred) (hasTSO_fst stage1RecCtxEnc natEnc)
  have hX := hasTSOOn_of_hasTSO (P := Pred) (hasTSO_snd stage1RecCtxEnc natEnc)
  have hC1 := hasTSOOn_comp (fun _ _ => trivial) hCtx (hasTSO_fst nat4Enc _)
  have hC2 := hasTSOOn_comp (fun _ _ => trivial) hCtx (hasTSO_snd nat4Enc _)
  have hW1_0 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_comp (fun _ _ => trivial) hC1 (hasTSO_fst nat2Enc nat2Enc)) (hasTSO_fst natEnc natEnc)
  have hQ_0  := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_comp (fun _ _ => trivial) hC1 (hasTSO_fst nat2Enc nat2Enc)) (hasTSO_snd natEnc natEnc)
  have hB2_0 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_comp (fun _ _ => trivial) hC1 (hasTSO_snd nat2Enc nat2Enc)) (hasTSO_fst natEnc natEnc)
  have hR4_0 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_comp (fun _ _ => trivial) hC1 (hasTSO_snd nat2Enc nat2Enc)) (hasTSO_snd natEnc natEnc)
  have hP_0  := hasTSOOn_comp (fun _ _ => trivial) hC2 (hasTSO_fst natEnc _)
  have hFlags_0 := hasTSOOn_comp (fun _ _ => trivial) hC2 (hasTSO_snd natEnc _)
  have hIsX_0 := hasTSOOn_comp (fun _ _ => trivial) hFlags_0 (hasTSO_fst boolBitEnc boolBitEnc)
  have hIsW_0 := hasTSOOn_comp (fun _ _ => trivial) hFlags_0 (hasTSO_snd boolBitEnc boolBitEnc)
  have hW1 : HasTSOOn Pred Sf Sf Sf _ := hasTSOOn_mono 30 (fun _ h => h)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega) hW1_0
  have hQ : HasTSOOn Pred Sf Sf Sf _ := hasTSOOn_mono 30 (fun _ h => h)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega) hQ_0
  have hB2 : HasTSOOn Pred Sf Sf Sf _ := hasTSOOn_mono 30 (fun _ h => h)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega) hB2_0
  have hR4 : HasTSOOn Pred Sf Sf Sf _ := hasTSOOn_mono 30 (fun _ h => h)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega) hR4_0
  have hP : HasTSOOn Pred Sf Sf Sf _ := hasTSOOn_mono 30 (fun _ h => h)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega) hP_0
  have hIsX : HasTSOOn Pred Sf Sf Sf _ := hasTSOOn_mono 30 (fun _ h => h)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hS_pos q; have : ∀ b, (boolBitEnc b).length = 1 := fun _ => rfl; dsimp only [Sf] at *; simp only [pairBitEnc_length, this] at *; omega) hIsX_0
  have hIsW : HasTSOOn Pred Sf Sf Sf _ := hasTSOOn_mono 30 (fun _ h => h)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hIn_S q; have := hlen_ctx q; have := hS_pos q; dsimp only [Sf, stage1RecCtxEnc, nat4Enc, nat2Enc] at *; simp only [pairBitEnc_length] at *; omega)
    (fun q _ => by have := hS_pos q; have : ∀ b, (boolBitEnc b).length = 1 := fun _ => rfl; dsimp only [Sf] at *; simp only [pairBitEnc_length, this] at *; omega) hIsW_0
  have hX' : HasTSOOn Pred Sf Sf Sf _ := hasTSOOn_mono 10 (fun _ h => h)
    (fun q _ => by have := hIn_S q; have := hS_pos q; omega)
    (fun q _ => by have := hIn_S q; have := hS_pos q; omega)
    (fun q _ => by have := hIn_S q; have := hS_pos q; omega) hX
  have hCtx' : HasTSOOn Pred Sf Sf Sf _ := hasTSOOn_mono 10 (fun _ h => h)
    (fun q _ => by have := hIn_S q; have := hS_pos q; omega)
    (fun q _ => by have := hIn_S q; have := hS_pos q; omega)
    (fun q _ => by have := hIn_S q; have := hS_pos q; omega) hCtx
  clear hC1 hC2 hW1_0 hQ_0 hB2_0 hR4_0 hP_0 hFlags_0 hIsX_0 hIsW_0 hX hCtx
  -- Helper: compress any binary Nat mul/divmod/add with Sf-bounded inputs into (Tf, Spf, Sf).
  have hmul_step : ∀ {f1 f2 : Stage1RecCtx × ℕ → ℕ} {m1 : TM2Spec inEnc natEnc f1} {m2 : TM2Spec inEnc natEnc f2},
      HasTSOOn Pred Tf Spf Sf m1 → HasTSOOn Pred Tf Spf Sf m2 →
      (∀ q, (natEnc (f1 q)).length + (natEnc (f2 q)).length ≤ 4 * Sf q) →
      HasTSOOn Pred Tf Spf Sf (TM2Spec.comp (TM2Spec.pair m1 m2) (tmNatMul M)) := by
    intro f1 f2 m1 m2 hm1 hm2 hlen
    have hcomp := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hm1 hm2) (hasTSO_tmNatMul M)
    refine hasTSOOn_mono 40 (fun _ h => h) ?_ ?_ ?_ hcomp
    · intro q _
      have hsq := hS_sq q; have h1 := hS_pos q; have hin := hIn_S q
      have hmb := mulTimeBound_mono M (hlen q)
      have hl := hlen q
      dsimp only [inEnc, Tf] at *; omega
    · intro q _
      have h1 := hS_pos q; have hin := hIn_S q
      have hmb := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (hlen q))
      have hl := hlen q
      dsimp only [inEnc, Spf] at *; omega
    · intro q _; have h1 := hS_pos q; have hl := hlen q; dsimp only at *; omega
  have hdiv_step : ∀ {f1 f2 : Stage1RecCtx × ℕ → ℕ} {m1 : TM2Spec inEnc natEnc f1} {m2 : TM2Spec inEnc natEnc f2},
      HasTSOOn Pred Tf Spf Sf m1 → HasTSOOn Pred Tf Spf Sf m2 →
      (∀ q, (natEnc (f1 q)).length + (natEnc (f2 q)).length ≤ 3 * Sf q) →
      HasTSOOn Pred Tf Spf Sf (TM2Spec.comp (TM2Spec.pair m1 m2) tmNatDivMod) := by
    intro f1 f2 m1 m2 hm1 hm2 hlen
    have hcomp := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hm1 hm2) hasTSO_tmNatDivMod
    refine hasTSOOn_mono 40 (fun _ h => h) ?_ ?_ ?_ hcomp
    · intro q _
      have hsq := hS_sq q; have h1 := hS_pos q; have hin := hIn_S q; have hl := hlen q
      have hsq2 : ((natEnc (f1 q)).length + (natEnc (f2 q)).length + 1) ^ 2 ≤ 16 * Sf q ^ 2 := by
        calc ((natEnc (f1 q)).length + (natEnc (f2 q)).length + 1) ^ 2
            ≤ (4 * Sf q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 16 * Sf q ^ 2 := by ring
      dsimp only [inEnc, Tf] at *; omega
    · intro q _; have h1 := hS_pos q; have hin := hIn_S q; have hl := hlen q; dsimp only [inEnc, Spf] at *; omega
    · intro q _; have h1 := hS_pos q; have hl := hlen q; dsimp only at *; omega
  have hadd_step : ∀ {f1 f2 : Stage1RecCtx × ℕ → ℕ} {m1 : TM2Spec inEnc natEnc f1} {m2 : TM2Spec inEnc natEnc f2},
      HasTSOOn Pred Tf Spf Sf m1 → HasTSOOn Pred Tf Spf Sf m2 →
      (∀ q, (natEnc (f1 q)).length + (natEnc (f2 q)).length ≤ 4 * Sf q) →
      HasTSOOn Pred Tf Spf Sf (TM2Spec.comp (TM2Spec.pair m1 m2) tmNatAdd) := by
    intro f1 f2 m1 m2 hm1 hm2 hlen
    have hcomp := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hm1 hm2) hasTSO_tmNatAdd
    refine hasTSOOn_mono 40 (fun _ h => h) ?_ ?_ ?_ hcomp
    · intro q _; have hsq := hS_sq q; have h1 := hS_pos q; have hin := hIn_S q; have hl := hlen q
      dsimp only [inEnc, Tf, nat2Enc] at *; simp only [pairBitEnc_length] at hin ⊢; omega
    · intro q _; have h1 := hS_pos q; have hin := hIn_S q; have hl := hlen q
      dsimp only [inEnc, Spf, nat2Enc] at *; simp only [pairBitEnc_length] at hin ⊢; omega
    · intro q _; have h1 := hS_pos q; have hl := hlen q
      dsimp only [nat2Enc] at *; simp only [pairBitEnc_length]; omega
  have hlift : ∀ {β} {eb : β → List Bool} {f : Stage1RecCtx × ℕ → β} {m : TM2Spec inEnc eb f},
      HasTSOOn Pred Sf Sf Sf m → HasTSOOn Pred Tf Spf Sf m := fun hm =>
    hasTSOOn_mono 1 (fun _ h => h)
      (fun q _ => by have := hS_sq q; dsimp only [Tf]; omega)
      (fun q _ => by dsimp only [Spf]; omega)
      (fun q _ => by omega) hm
  have hfst_step : ∀ {f : Stage1RecCtx × ℕ → ℕ × ℕ} {m : TM2Spec inEnc nat2Enc f},
      HasTSOOn Pred Tf Spf Sf m →
      (∀ q, (natEnc (f q).1).length + (natEnc (f q).2).length ≤ 3 * Sf q) →
      HasTSOOn Pred Tf Spf Sf (TM2Spec.comp m (TM2Spec.fst natEnc natEnc)) := by
    intro f m hm hlen
    have hcomp := hasTSOOn_comp (fun _ _ => trivial) hm (hasTSO_fst natEnc natEnc)
    refine hasTSOOn_mono 40 (fun _ h => h) ?_ ?_ ?_ hcomp
    · intro q _; have hsq := hS_sq q; have h1 := hS_pos q; have hin := hIn_S q; have hl := hlen q
      dsimp only [inEnc, Tf, nat2Enc] at *; simp only [pairBitEnc_length] at hin ⊢; omega
    · intro q _; have h1 := hS_pos q; have hin := hIn_S q; have hl := hlen q
      dsimp only [inEnc, Spf, nat2Enc] at *; simp only [pairBitEnc_length] at hin ⊢; omega
    · intro q _; have h1 := hS_pos q; have hl := hlen q; dsimp only [nat2Enc] at *; simp only [pairBitEnc_length]; omega
  have hsnd_step : ∀ {f : Stage1RecCtx × ℕ → ℕ × ℕ} {m : TM2Spec inEnc nat2Enc f},
      HasTSOOn Pred Tf Spf Sf m →
      (∀ q, (natEnc (f q).1).length + (natEnc (f q).2).length ≤ 3 * Sf q) →
      HasTSOOn Pred Tf Spf Sf (TM2Spec.comp m (TM2Spec.snd natEnc natEnc)) := by
    intro f m hm hlen
    have hcomp := hasTSOOn_comp (fun _ _ => trivial) hm (hasTSO_snd natEnc natEnc)
    refine hasTSOOn_mono 40 (fun _ h => h) ?_ ?_ ?_ hcomp
    · intro q _; have hsq := hS_sq q; have h1 := hS_pos q; have hin := hIn_S q; have hl := hlen q
      dsimp only [inEnc, Tf, nat2Enc] at *; simp only [pairBitEnc_length] at hin ⊢; omega
    · intro q _; have h1 := hS_pos q; have hin := hIn_S q; have hl := hlen q
      dsimp only [inEnc, Spf, nat2Enc] at *; simp only [pairBitEnc_length] at hin ⊢; omega
    · intro q _; have h1 := hS_pos q; have hl := hlen q; dsimp only [nat2Enc] at *; simp only [pairBitEnc_length]; omega
  have hW3 := hmul_step (hlift hQ) (hlift hW1) (fun q => by have := hlen_ctx q; dsimp only [Sf]; omega)
  have hDM1 := hdiv_step (hlift hX') hW3 (fun q => by
    have := hlen_ctx q; have hm := natEnc_length_mul_le q.1.1.1.2 q.1.1.1.1; dsimp only [Sf]; omega)
  have hDM1_len : ∀ q : Stage1RecCtx × ℕ,
      (natEnc (q.2 / (q.1.1.1.2 * q.1.1.1.1))).length + (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1))).length ≤ 3 * Sf q := fun q => by
    have h1 := natEnc_length_div_le q.2 (q.1.1.1.2 * q.1.1.1.1)
    have h2 : (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1))).length ≤ (natEnc q.2).length := natEnc_length_mono (Nat.mod_le _ _)
    dsimp only [Sf]; omega
  have hQ1 := hfst_step hDM1 hDM1_len
  have hU  := hsnd_step hDM1 hDM1_len
  have hDM2 := hdiv_step hQ1 (hlift hB2) (fun q => by
    have := hlen_ctx q; have := natEnc_length_div_le q.2 (q.1.1.1.2 * q.1.1.1.1); dsimp only [Sf] at *; omega)
  have hDM2_len : ∀ q : Stage1RecCtx × ℕ,
      (natEnc (q.2 / (q.1.1.1.2 * q.1.1.1.1) / q.1.1.2.1)).length +
      (natEnc (q.2 / (q.1.1.1.2 * q.1.1.1.1) % q.1.1.2.1)).length ≤ 3 * Sf q := fun q => by
    have h1 := natEnc_length_div_le (q.2 / (q.1.1.1.2 * q.1.1.1.1)) q.1.1.2.1
    have h2 : (natEnc (q.2 / (q.1.1.1.2 * q.1.1.1.1) % q.1.1.2.1)).length ≤ (natEnc (q.2 / (q.1.1.1.2 * q.1.1.1.1))).length :=
      natEnc_length_mono (Nat.mod_le _ _)
    have h3 := natEnc_length_div_le q.2 (q.1.1.1.2 * q.1.1.1.1)
    dsimp only [Sf]; omega
  have hK := hfst_step hDM2 hDM2_len
  have hJ := hsnd_step hDM2 hDM2_len
  have hDM3 := hdiv_step hU (hlift hW1) (fun q => by
    have := hlen_ctx q; have : (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1))).length ≤ (natEnc q.2).length := natEnc_length_mono (Nat.mod_le _ _)
    dsimp only [Sf] at *; omega)
  have hDM3_len : ∀ q : Stage1RecCtx × ℕ,
      (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1) / q.1.1.1.1)).length +
      (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1) % q.1.1.1.1)).length ≤ 3 * Sf q := fun q => by
    have h1 := natEnc_length_div_le (q.2 % (q.1.1.1.2 * q.1.1.1.1)) q.1.1.1.1
    have h2 : (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1) % q.1.1.1.1)).length ≤ (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1))).length :=
      natEnc_length_mono (Nat.mod_le _ _)
    have h3 : (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1))).length ≤ (natEnc q.2).length := natEnc_length_mono (Nat.mod_le _ _)
    dsimp only [Sf]; omega
  have hUDiv := hfst_step hDM3 hDM3_len
  have hUMod := hsnd_step hDM3 hDM3_len
  have hUMQ := hmul_step hUMod (hlift hQ) (fun q => by
    have := hlen_ctx q; have := hDM3_len q; dsimp only [Sf] at *; omega)
  have hTagX := hadd_step hUMQ hUDiv (fun q => by
    have := hlen_ctx q; have := hDM3_len q
    have hm := natEnc_length_mul_le (q.2 % (q.1.1.1.2 * q.1.1.1.1) % q.1.1.1.1) q.1.1.1.2
    have h3 : (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1))).length ≤ (natEnc q.2).length := natEnc_length_mono (Nat.mod_le _ _)
    have h4 : (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1) % q.1.1.1.1)).length ≤ (natEnc q.2).length :=
      le_trans (natEnc_length_mono (Nat.mod_le _ _)) h3
    have h5 := natEnc_length_div_le (q.2 % (q.1.1.1.2 * q.1.1.1.1)) q.1.1.1.1
    dsimp only [Sf] at *; omega)
  have hTagX' : HasTSOOn (fun q => Pred q ∧ q.1.2.2.1 = true) Tf Spf Sf _ :=
    ⟨hTagX.choose, fun q hq => hTagX.choose_spec q hq.1⟩
  have hU' : HasTSOOn (fun q => Pred q ∧ q.1.2.2.1 = false) Tf Spf Sf _ :=
    ⟨hU.choose, fun q hq => hU.choose_spec q hq.1⟩
  have hTag : HasTSOOn Pred Tf Spf Sf _ :=
    hasTSOOn_mono 10 (fun _ h => h)
      (fun q _ => by have := hS_sq q; have := hS_pos q; have := hIn_S q; cases q.1.2.2.1 <;> dsimp only [inEnc, Tf] at * <;> simp <;> omega)
      (fun q _ => by have := hS_pos q; have := hIn_S q; cases q.1.2.2.1 <;> dsimp only [inEnc, Spf] at * <;> simp <;> omega)
      (fun q _ => by cases q.1.2.2.1 <;> simp <;> omega)
      (hasTSOOn_cond (hlift hIsX) hTagX' hU')
  have hTag_len : ∀ q : Stage1RecCtx × ℕ,
      (natEnc (if q.1.2.2.1 = true then q.2 % (q.1.1.1.2 * q.1.1.1.1) % q.1.1.1.1 * q.1.1.1.2 +
        q.2 % (q.1.1.1.2 * q.1.1.1.1) / q.1.1.1.1 else q.2 % (q.1.1.1.2 * q.1.1.1.1))).length ≤ 2 * Sf q + 1 := fun q => by
    have := hlen_ctx q
    have h3 : (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1))).length ≤ (natEnc q.2).length := natEnc_length_mono (Nat.mod_le _ _)
    have h4 : (natEnc (q.2 % (q.1.1.1.2 * q.1.1.1.1) % q.1.1.1.1)).length ≤ (natEnc q.2).length :=
      le_trans (natEnc_length_mono (Nat.mod_le _ _)) h3
    have h5 := natEnc_length_div_le (q.2 % (q.1.1.1.2 * q.1.1.1.1)) q.1.1.1.1
    have hm := natEnc_length_mul_le (q.2 % (q.1.1.1.2 * q.1.1.1.1) % q.1.1.1.1) q.1.1.1.2
    have ha := natEnc_length_add_le (q.2 % (q.1.1.1.2 * q.1.1.1.1) % q.1.1.1.1 * q.1.1.1.2)
      (q.2 % (q.1.1.1.2 * q.1.1.1.1) / q.1.1.1.1)
    cases q.1.2.2.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [Sf] at * <;> omega
  have hTagP := hmul_step hTag (hlift hP) (fun q => by
    have := hTag_len q; have := hlen_ctx q; dsimp only [Sf] at *; omega)
  have hKey := hadd_step hTagP hK (fun q => by
    have := hTag_len q; have := hlen_ctx q
    have hm := natEnc_length_mul_le
      (if q.1.2.2.1 = true then q.2 % (q.1.1.1.2 * q.1.1.1.1) % q.1.1.1.1 * q.1.1.1.2 +
        q.2 % (q.1.1.1.2 * q.1.1.1.1) / q.1.1.1.1 else q.2 % (q.1.1.1.2 * q.1.1.1.1)) q.1.2.1
    have h1 := natEnc_length_div_le (q.2 / (q.1.1.1.2 * q.1.1.1.1)) q.1.1.2.1
    have h2 := natEnc_length_div_le q.2 (q.1.1.1.2 * q.1.1.1.1)
    dsimp only [Sf] at *; omega)
  have hShift := hmul_step (hlift hR4) hJ (fun q => by
    have := hlen_ctx q
    have h1 := natEnc_length_div_le q.2 (q.1.1.1.2 * q.1.1.1.1)
    have h2 : (natEnc (q.2 / (q.1.1.1.2 * q.1.1.1.1) % q.1.1.2.1)).length ≤ (natEnc q.2).length :=
      le_trans (natEnc_length_mono (Nat.mod_le _ _)) h1
    dsimp only [Sf] at *; omega)
  have hConst1 : HasTSOOn Pred Sf Sf Sf (TM2Spec.const inEnc natEnc 1) :=
    hasTSOOn_mono 10 (fun _ h => h)
      (fun q _ => by have := hIn_S q; have := hS_pos q; have h1e : (natEnc 1).length = 1 := (by simp [natEnc_length]); dsimp only [inEnc] at *; omega)
      (fun q _ => by have := hIn_S q; have := hS_pos q; have h1e : (natEnc 1).length = 1 := (by simp [natEnc_length]); dsimp only [inEnc] at *; omega)
      (fun q _ => by have := hS_pos q; have h1e : (natEnc 1).length = 1 := (by simp [natEnc_length]); omega)
      (hasTSOOn_of_hasTSO (P := Pred) (hasTSO_const inEnc natEnc 1))
  let Wvf : Stage1RecCtx × ℕ → ℕ := fun q => q.1.1.2.1 * q.1.1.2.2 + 1
  have hWTrue_0 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hShift (hlift hConst1)) hasTSO_tmNatShiftL
  have hWTrue : HasTSOOn Pred (fun q => Tf q + Wvf q) (fun q => Spf q + Wvf q) (fun q => Sf q + Wvf q) _ :=
    hasTSOOn_mono 20 (fun _ h => h)
      (fun q hq => by
        have hsq := hS_sq q; have := hlen_ctx q; have := hS_pos q; have := hIn_S q
        have h1 := natEnc_length_div_le q.2 (q.1.1.1.2 * q.1.1.1.1)
        have h2 : (natEnc (q.2 / (q.1.1.1.2 * q.1.1.1.1) % q.1.1.2.1)).length ≤ (natEnc q.2).length :=
          le_trans (natEnc_length_mono (Nat.mod_le _ _)) h1
        have hsh_len := natEnc_length_mul_le q.1.1.2.2 (q.2 / (q.1.1.1.2 * q.1.1.1.1) % q.1.1.2.1)
        have hsh_le : q.1.1.2.2 * (q.2 / (q.1.1.1.2 * q.1.1.1.1) % q.1.1.2.1) ≤ q.1.1.2.1 * q.1.1.2.2 := by
          rw [Nat.mul_comm q.1.1.2.2]
          exact Nat.mul_le_mul_right _ (le_of_lt (Nat.mod_lt _ (by dsimp only [Pred] at hq; omega)))
        have h1e : (natEnc 1).length = 1 := by simp [natEnc_length]
        dsimp only [inEnc, Tf, Wvf, Sf] at *; omega)
      (fun q hq => by
        have := hlen_ctx q; have := hS_pos q; have := hIn_S q
        have h1 := natEnc_length_div_le q.2 (q.1.1.1.2 * q.1.1.1.1)
        have h2 : (natEnc (q.2 / (q.1.1.1.2 * q.1.1.1.1) % q.1.1.2.1)).length ≤ (natEnc q.2).length :=
          le_trans (natEnc_length_mono (Nat.mod_le _ _)) h1
        have hsh_len := natEnc_length_mul_le q.1.1.2.2 (q.2 / (q.1.1.1.2 * q.1.1.1.1) % q.1.1.2.1)
        have hsh_le : q.1.1.2.2 * (q.2 / (q.1.1.1.2 * q.1.1.1.1) % q.1.1.2.1) ≤ q.1.1.2.1 * q.1.1.2.2 := by
          rw [Nat.mul_comm q.1.1.2.2]
          exact Nat.mul_le_mul_right _ (le_of_lt (Nat.mod_lt _ (by dsimp only [Pred] at hq; omega)))
        have h1e : (natEnc 1).length = 1 := by simp [natEnc_length]
        dsimp only [inEnc, Spf, Wvf, Sf] at *; omega)
      (fun q hq => by
        have := hS_pos q
        have hsh_le : q.1.1.2.2 * (q.2 / (q.1.1.1.2 * q.1.1.1.1) % q.1.1.2.1) ≤ q.1.1.2.1 * q.1.1.2.2 := by
          rw [Nat.mul_comm q.1.1.2.2]
          exact Nat.mul_le_mul_right _ (le_of_lt (Nat.mod_lt _ (by dsimp only [Pred] at hq; omega)))
        have h1e : (natEnc 1).length = 1 := by simp [natEnc_length]
        dsimp only [Wvf, Sf] at *; omega)
      hWTrue_0
  have hWT' : HasTSOOn (fun q => Pred q ∧ q.1.2.2.2 = true) (fun q => Tf q + Wvf q) (fun q => Spf q + Wvf q) (fun q => Sf q + Wvf q) _ :=
    ⟨hWTrue.choose, fun q hq => hWTrue.choose_spec q hq.1⟩
  have hWF' : HasTSOOn (fun q => Pred q ∧ q.1.2.2.2 = false) (fun q => Tf q + Wvf q) (fun q => Spf q + Wvf q) (fun q => Sf q + Wvf q) (TM2Spec.const inEnc natEnc 1) := by
    have h0 := hlift hConst1
    exact ⟨h0.choose, fun q hq => by
      have h := h0.choose_spec q hq.1
      dsimp only at h ⊢
      exact ⟨le_trans h.1 (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),
             le_trans h.2.1 (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),
             le_trans h.2.2 (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))⟩⟩
  have hVal : HasTSOOn Pred (fun q => Tf q + Wvf q) (fun q => Spf q + Wvf q) (fun q => Sf q + Wvf q) _ :=
    hasTSOOn_mono 10 (fun _ h => h)
      (fun q _ => by have := hS_sq q; have := hS_pos q; have := hIn_S q; cases q.1.2.2.2 <;> dsimp only [inEnc, Tf, Wvf] at * <;> simp <;> omega)
      (fun q _ => by have := hS_pos q; have := hIn_S q; cases q.1.2.2.2 <;> dsimp only [inEnc, Spf, Wvf] at * <;> simp <;> omega)
      (fun q _ => by cases q.1.2.2.2 <;> simp <;> omega)
      (hasTSOOn_cond (hlift hIsW) hWT' hWF')
  have hAll := hasTSOOn_pair (hlift hCtx') (hasTSOOn_pair hKey hVal)
  unfold tmStage1MakeRecStep
  refine hasTSOOn_congr _ (fun q => by
      rcases q with ⟨⟨⟨⟨W1, Q⟩, ⟨B2, R4⟩⟩, ⟨P, ⟨isX, isW⟩⟩⟩, x⟩
      dsimp only [stage1MakeRec, stage1Tag]
      cases isX <;> cases isW <;> simp)
    (hasTSOOn_mono 20 (fun _ h => h) ?_ ?_ ?_ hAll) <;>
  · intro q _; have := hS_sq q; have := hS_pos q; have := hIn_S q; dsimp only [inEnc, Tf, Spf, Wvf, Sf] at *; omega

/-- Map a sparse index list `xs` to Stage 1 records `xs.map (stage1MakeRec ...)`. -/
noncomputable def tmStage1MakeRecs
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc stage1RecCtxEnc (listBitEnc natEnc)) (listBitEnc nat2Enc)
      (fun p : Stage1RecCtx × List ℕ =>
        p.2.map (stage1MakeRec p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2)) :=
  tmSpecCongr (tmListScanMap stage1RecCtxEnc natEnc nat2Enc _ (tmStage1MakeRecStep M)) (fun p =>
    listScanMap_constState_eq
      (fun c : Stage1RecCtx => stage1MakeRec c.1.1.1 c.1.1.2 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2)
      p.1 p.2)

attribute [irreducible] tmMkStage1RecCtx tmStage1MakeRecStep tmStage1MakeRecs

/-! ### 3.3: `tmStage1Collapse` (Linear-State Key Collapse) -/

abbrev CollapseSt := Bool × (ℕ × ℕ)
abbrev collapseStEnc : CollapseSt → List Bool := pairBitEnc boolBitEnc nat2Enc

private noncomputable def tmStage1CollapseStep :
    TM2Spec (pairBitEnc collapseStEnc nat2Enc) (pairBitEnc (listBitEnc nat2Enc) collapseStEnc)
      stage1CollapseStep :=
  let inEnc := pairBitEnc collapseStEnc nat2Enc
  let mSt := TM2Spec.fst collapseStEnc nat2Enc
  let mRec := TM2Spec.snd collapseStEnc nat2Enc
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc nat2Enc)
  let mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc nat2Enc)
  let mCurK := TM2Spec.comp mCur (TM2Spec.fst natEnc natEnc)
  let mCurV := TM2Spec.comp mCur (TM2Spec.snd natEnc natEnc)
  let mK := TM2Spec.comp mRec (TM2Spec.fst natEnc natEnc)
  let mV := TM2Spec.comp mRec (TM2Spec.snd natEnc natEnc)
  let mEq := TM2Spec.comp (TM2Spec.pair mK mCurK) tmNatEq
  let mNil := TM2Spec.const inEnc (listBitEnc nat2Enc) []
  let mTrue := TM2Spec.const inEnc boolBitEnc true
  let mBrInit := TM2Spec.pair mNil (TM2Spec.pair mTrue mRec)
  let mBrSame := TM2Spec.pair mNil (TM2Spec.pair mTrue (TM2Spec.pair mCurK (TM2Spec.comp (TM2Spec.pair mCurV mV) tmNatAdd)))
  let mEmitCur := TM2Spec.comp (TM2Spec.pair mCur mNil) (tmListCons nat2Enc)
  let mBrDiff := TM2Spec.pair mEmitCur (TM2Spec.pair mTrue mRec)
  let mHasTrue := TM2Spec.cond mEq mBrSame mBrDiff
  tmSpecCongr (TM2Spec.cond mHas mHasTrue mBrInit) (fun q => by
    rcases q with ⟨⟨hasCur, ⟨curK, curV⟩⟩, ⟨k, v⟩⟩
    dsimp only [stage1CollapseStep]
    cases hasCur
    · simp
    · by_cases h : k = curK <;> simp [h])

private lemma isLinM_tmStage1CollapseStep : IsLinM tmStage1CollapseStep := by
  let inEnc := pairBitEnc collapseStEnc nat2Enc
  have hSt := hasTSO_fst collapseStEnc nat2Enc
  have hRec := hasTSO_snd collapseStEnc nat2Enc
  have hHas := isLinM_comp hSt (hasTSO_fst boolBitEnc nat2Enc)
  have hCur := isLinM_comp hSt (hasTSO_snd boolBitEnc nat2Enc)
  have hCurK := isLinM_comp hCur (hasTSO_fst natEnc natEnc)
  have hCurV := isLinM_comp hCur (hasTSO_snd natEnc natEnc)
  have hK := isLinM_comp hRec (hasTSO_fst natEnc natEnc)
  have hV := isLinM_comp hRec (hasTSO_snd natEnc natEnc)
  have hEq := hasTSOOn_comp (P := fun _ => True) (fun _ _ => trivial) (hasTSOOn_pair hK hCurK) hasTSO_tmNatEq
  have hNil := hasTSO_const inEnc (listBitEnc nat2Enc) []
  have hTrue := hasTSO_const inEnc boolBitEnc true
  have hBrInit := hasTSOOn_pair (P := fun _ => True) hNil (hasTSOOn_pair hTrue hRec)
  have hBrSame := hasTSOOn_pair (P := fun _ => True) hNil
    (hasTSOOn_pair hTrue (hasTSOOn_pair hCurK (hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hCurV hV) hasTSO_tmNatAdd)))
  have hEmitCur := hasTSOOn_comp (P := fun _ => True) (fun _ _ => trivial) (hasTSOOn_pair hCur hNil) (hasTSO_tmListCons nat2Enc)
  have hBrDiff := hasTSOOn_pair (P := fun _ => True) hEmitCur (hasTSOOn_pair hTrue hRec)
  have hBS' : HasTSOOn (fun q : CollapseSt × (ℕ × ℕ) => True ∧ decide (q.2.1 = q.1.2.1) = true) _ _ _ _ := ⟨hBrSame.choose, fun q _ => hBrSame.choose_spec q trivial⟩
  have hBD' : HasTSOOn (fun q : CollapseSt × (ℕ × ℕ) => True ∧ decide (q.2.1 = q.1.2.1) = false) _ _ _ _ := ⟨hBrDiff.choose, fun q _ => hBrDiff.choose_spec q trivial⟩
  have hHasTrue := hasTSOOn_cond hEq hBS' hBD'
  have hHT' : HasTSOOn (fun q : CollapseSt × (ℕ × ℕ) => True ∧ q.1.1 = true) _ _ _ _ := ⟨hHasTrue.choose, fun q _ => hHasTrue.choose_spec q trivial⟩
  have hBI' : HasTSOOn (fun q : CollapseSt × (ℕ × ℕ) => True ∧ q.1.1 = false) _ _ _ _ := ⟨hBrInit.choose, fun q _ => hBrInit.choose_spec q trivial⟩
  have hAll := hasTSOOn_cond hHas hHT' hBI'
  unfold tmStage1CollapseStep
  refine hasTSOOn_congr _ (fun q => by
      rcases q with ⟨⟨hasCur, ⟨curK, curV⟩⟩, ⟨k, v⟩⟩
      dsimp only [stage1CollapseStep]
      cases hasCur
      · simp
      · by_cases h : k = curK <;> simp [h])
    (hasTSOOn_mono 200 (fun _ _ => trivial) ?_ ?_ ?_ hAll) <;>
  · intro ⟨⟨hasCur, ⟨curK, curV⟩⟩, ⟨k, v⟩⟩ _
    dsimp only [inEnc, collapseStEnc, nat2Enc]
    have hbool : ∀ b : Bool, (boolBitEnc b).length = 1 := fun _ => rfl
    have hnil : (listBitEnc (pairBitEnc natEnc natEnc) []).length = 0 := rfl
    have hadd := natEnc_length_add_le curV v
    have hsing : (listBitEnc (pairBitEnc natEnc natEnc) [(curK, curV)]).length =
        2 * (2 * (natEnc curK).length + (natEnc curV).length + 2) + 2 := by
      simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, pairBitEnc_length]
      omega
    cases hasCur
    · simp only [Bool.false_eq_true, ↓reduceIte, pairBitEnc_length, hbool, hnil]; omega
    · cases decide (k = curK) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, pairBitEnc_length, hbool, hnil] <;>
        omega

/-- `TM2Spec` computing `stage1Collapse recs`. -/
noncomputable def tmStage1Collapse :
    TM2Spec (listBitEnc nat2Enc) (listBitEnc nat2Enc) stage1Collapse :=
  let mScan := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const (listBitEnc nat2Enc) collapseStEnc (false, (0, 0))) (TM2Spec.id (listBitEnc nat2Enc)))
    (tmListScanStream tmStage1CollapseStep)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst collapseStEnc (listBitEnc nat2Enc))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd collapseStEnc (listBitEnc nat2Enc))
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc nat2Enc)
  let mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc nat2Enc)
  let mWithLast := TM2Spec.cond mHas (TM2Spec.comp (TM2Spec.pair mCur mOut) (tmListCons nat2Enc)) mOut
  tmSpecCongr (TM2Spec.comp mWithLast (tmListReverse nat2Enc)) (fun _ => rfl)

attribute [irreducible] tmStage1CollapseStep tmStage1Collapse

/-! ### 3.4: `tmStage1PackTags` and `tmStage1PackFlat` -/

abbrev PackTagSt := ℕ × (Bool × ℕ)
abbrev packTagStEnc : PackTagSt → List Bool := pairBitEnc natEnc (pairBitEnc boolBitEnc natEnc)

private noncomputable def tmStage1PackTagStep :
    TM2Spec (pairBitEnc packTagStEnc nat2Enc) (pairBitEnc (listBitEnc natEnc) packTagStEnc)
      stage1PackTagStep :=
  let inEnc := pairBitEnc packTagStEnc nat2Enc
  let mSt := TM2Spec.fst packTagStEnc nat2Enc
  let mRec := TM2Spec.snd packTagStEnc nat2Enc
  let mP := TM2Spec.comp mSt (TM2Spec.fst natEnc (pairBitEnc boolBitEnc natEnc))
  let mCurSt := TM2Spec.comp mSt (TM2Spec.snd natEnc (pairBitEnc boolBitEnc natEnc))
  let mHas := TM2Spec.comp mCurSt (TM2Spec.fst boolBitEnc natEnc)
  let mCurTag := TM2Spec.comp mCurSt (TM2Spec.snd boolBitEnc natEnc)
  let mKey := TM2Spec.comp mRec (TM2Spec.fst natEnc natEnc)
  let mTag := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mKey mP) tmNatDivMod) (TM2Spec.fst natEnc natEnc)
  let mEq := TM2Spec.comp (TM2Spec.pair mTag mCurTag) tmNatEq
  let mNil := TM2Spec.const inEnc (listBitEnc natEnc) []
  let mTrue := TM2Spec.const inEnc boolBitEnc true
  let mEmitTag := TM2Spec.comp (TM2Spec.pair mTag mNil) (tmListCons natEnc)
  let mBrNew := TM2Spec.pair mEmitTag (TM2Spec.pair mP (TM2Spec.pair mTrue mTag))
  let mBrSame := TM2Spec.pair mNil (TM2Spec.pair mP (TM2Spec.pair mTrue mCurTag))
  let mHasTrue := TM2Spec.cond mEq mBrSame mBrNew
  tmSpecCongr (TM2Spec.cond mHas mHasTrue mBrNew) (fun q => by
    rcases q with ⟨⟨P, ⟨hasCur, curTag⟩⟩, ⟨k, v⟩⟩
    dsimp only [stage1PackTagStep]
    cases hasCur
    · simp
    · by_cases h : k / P = curTag <;> simp [h])

noncomputable def tmStage1PackTags :
    TM2Spec (pairBitEnc natEnc (listBitEnc nat2Enc)) (listBitEnc natEnc)
      (fun p : ℕ × List (ℕ × ℕ) => stage1PackTags p.1 p.2) :=
  let inEnc := pairBitEnc natEnc (listBitEnc nat2Enc)
  let mP := TM2Spec.fst natEnc (listBitEnc nat2Enc)
  let mKv := TM2Spec.snd natEnc (listBitEnc nat2Enc)
  let mInitSt := TM2Spec.pair mP (TM2Spec.const inEnc (pairBitEnc boolBitEnc natEnc) (false, 0))
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mKv) (tmListScanStream tmStage1PackTagStep)
  let mRev := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd packTagStEnc (listBitEnc natEnc))) (tmListReverse natEnc)
  tmSpecCongr mRev (fun _ => rfl)

abbrev PackFlatSt := ℕ × (Bool × (ℕ × ℕ))
abbrev packFlatStEnc : PackFlatSt → List Bool := pairBitEnc natEnc (pairBitEnc boolBitEnc nat2Enc)

private noncomputable def tmStage1PackFlatStep :
    TM2Spec (pairBitEnc packFlatStEnc nat2Enc) (pairBitEnc (listBitEnc natEnc) packFlatStEnc)
      stage1PackFlatStep :=
  let inEnc := pairBitEnc packFlatStEnc nat2Enc
  let mSt := TM2Spec.fst packFlatStEnc nat2Enc
  let mRec := TM2Spec.snd packFlatStEnc nat2Enc
  let mP := TM2Spec.comp mSt (TM2Spec.fst natEnc (pairBitEnc boolBitEnc nat2Enc))
  let mRest := TM2Spec.comp mSt (TM2Spec.snd natEnc (pairBitEnc boolBitEnc nat2Enc))
  let mHas := TM2Spec.comp mRest (TM2Spec.fst boolBitEnc nat2Enc)
  let mTN := TM2Spec.comp mRest (TM2Spec.snd boolBitEnc nat2Enc)
  let mCurTag := TM2Spec.comp mTN (TM2Spec.fst natEnc natEnc)
  let mNextK := TM2Spec.comp mTN (TM2Spec.snd natEnc natEnc)
  let mKey := TM2Spec.comp mRec (TM2Spec.fst natEnc natEnc)
  let mVal := TM2Spec.comp mRec (TM2Spec.snd natEnc natEnc)
  let mDM := TM2Spec.comp (TM2Spec.pair mKey mP) tmNatDivMod
  let mTag := TM2Spec.comp mDM (TM2Spec.fst natEnc natEnc)
  let mK := TM2Spec.comp mDM (TM2Spec.snd natEnc natEnc)
  let mK1 := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const inEnc natEnc 1)) tmNatAdd
  let mEq := TM2Spec.comp (TM2Spec.pair mTag mCurTag) tmNatEq
  let mGapSame := TM2Spec.comp (TM2Spec.pair mK mNextK) tmNatSub
  let mGapDiff := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mP mNextK) tmNatSub) mK) tmNatAdd
  let mGap := TM2Spec.cond mHas (TM2Spec.cond mEq mGapSame mGapDiff) mK
  let mZeros := TM2Spec.comp (TM2Spec.pair mGap (TM2Spec.const inEnc natEnc 0)) (tmReplicate natEnc)
  let mEmit := TM2Spec.comp (TM2Spec.pair mVal mZeros) (tmListCons natEnc)
  let mTrue := TM2Spec.const inEnc boolBitEnc true
  let mNewTag := TM2Spec.cond mHas (TM2Spec.cond mEq mCurTag mTag) mTag
  let mNewSt := TM2Spec.pair mP (TM2Spec.pair mTrue (TM2Spec.pair mNewTag mK1))
  tmSpecCongr (TM2Spec.pair mEmit mNewSt) (fun q => by
    rcases q with ⟨⟨P, ⟨hasCur, ⟨curTag, nextK⟩⟩⟩, ⟨key, val⟩⟩
    dsimp only [stage1PackFlatStep]
    cases hasCur
    · simp
    · by_cases h : key / P = curTag <;> simp [h])

noncomputable def tmStage1PackFlat :
    TM2Spec (pairBitEnc natEnc (listBitEnc nat2Enc)) (listBitEnc natEnc)
      (fun p : ℕ × List (ℕ × ℕ) => stage1PackFlat p.1 p.2) :=
  let inEnc := pairBitEnc natEnc (listBitEnc nat2Enc)
  let mP := TM2Spec.fst natEnc (listBitEnc nat2Enc)
  let mKv := TM2Spec.snd natEnc (listBitEnc nat2Enc)
  let mInitSt := TM2Spec.pair mP (TM2Spec.const inEnc (pairBitEnc boolBitEnc nat2Enc) (false, (0, 0)))
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mKv) (tmListScanStream tmStage1PackFlatStep)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst packFlatStEnc (listBitEnc natEnc))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd packFlatStEnc (listBitEnc natEnc))
  let mRest := TM2Spec.comp mSt (TM2Spec.snd natEnc (pairBitEnc boolBitEnc nat2Enc))
  let mHas := TM2Spec.comp mRest (TM2Spec.fst boolBitEnc nat2Enc)
  let mNextK := TM2Spec.comp (TM2Spec.comp mRest (TM2Spec.snd boolBitEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mTailLen := TM2Spec.comp (TM2Spec.pair mP mNextK) tmNatSub
  let mTail := TM2Spec.comp (TM2Spec.pair mTailLen (TM2Spec.const inEnc natEnc 0)) (tmReplicate natEnc)
  let mWithTail := TM2Spec.cond mHas (TM2Spec.comp (TM2Spec.pair mTail mOut) (tmListAppend natEnc)) mOut
  tmSpecCongr (TM2Spec.comp mWithTail (tmListReverse natEnc)) (fun _ => rfl)

attribute [irreducible] tmStage1PackTagStep tmStage1PackTags tmStage1PackFlatStep tmStage1PackFlat

/-! ### 3.4b: Complexity Bounds for `tmStage1MakeRecs`, `tmStage1Collapse`, `tmStage1PackTags`, `tmStage1PackFlat` -/

/-- Uniform bit-length and complexity bounds for `tmStage1MakeRecs M`. -/
lemma tmStage1MakeRecs_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (ctx : Stage1RecCtx) (xs : List ℕ) (Lx : ℕ),
      1 ≤ ctx.1.2.1 →
      (∀ x ∈ xs, (natEnc x).length ≤ Lx) →
      let S := (stage1RecCtxEnc ctx).length + Lx + 1
      let Wv := ctx.1.2.1 * ctx.1.2.2 + 1
      let out := xs.map (stage1MakeRec ctx.1.1.1 ctx.1.1.2 ctx.1.2.1 ctx.1.2.2 ctx.2.1 ctx.2.2.1 ctx.2.2.2)
      (tmStage1MakeRecs M).timeOf (ctx, xs) ≤
        C * ((xs.length + 1) * (S ^ 2 + mulTimeBound M (4 * S) + Wv)) ∧
      (tmStage1MakeRecs M).spaceOf (ctx, xs) ≤
        C * ((xs.length + 1) * (S + Wv) + mulTimeBound M (4 * S) * maxPushCount M.tm) ∧
      (listBitEnc nat2Enc out).length ≤ C * (xs.length * (S + Wv)) ∧
      (∀ p ∈ out, (natEnc p.1).length ≤ 4 * S + 2 ∧ (natEnc p.2).length ≤ Wv + 1) := by
  obtain ⟨Cs, hCs⟩ := hasTSOOn_tmStage1MakeRecStep M
  refine ⟨1000 * Cs + 2000, fun ctx xs Lx hB2 hLx => ?_⟩
  rcases ctx with ⟨⟨⟨W1, Q⟩, ⟨B2, R4⟩⟩, ⟨P, ⟨isX, isW⟩⟩⟩
  dsimp only at hB2
  set ctx : Stage1RecCtx := (((W1, Q), (B2, R4)), (P, (isX, isW)))
  set S := (stage1RecCtxEnc ctx).length + Lx + 1
  set Wv := B2 * R4 + 1
  set f : ℕ → ℕ × ℕ := stage1MakeRec W1 Q B2 R4 P isX isW
  have hS_pos : 1 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := by
    calc S = S * 1 := (Nat.mul_one S).symm
      _ ≤ S * S := Nat.mul_le_mul_left S hS_pos
      _ = S ^ 2 := (sq S).symm
  have hctx_parts : (natEnc W1).length + (natEnc Q).length + (natEnc B2).length +
      (natEnc R4).length + (natEnc P).length ≤ (stage1RecCtxEnc ctx).length := by
    dsimp only [stage1RecCtxEnc, ctx, nat4Enc, nat2Enc]
    simp only [pairBitEnc_length]; omega
  have hel_bound : ∀ x ∈ xs, (natEnc (f x).1).length ≤ 4 * S + 2 ∧ (natEnc (f x).2).length ≤ Wv + 1 := by
    intro x hx
    have hxl := hLx x hx
    dsimp only [f, stage1MakeRec, stage1Tag]
    have hW3 : (natEnc (Q * W1)).length ≤ 2 * S := le_trans (natEnc_length_mul_le Q W1) (by omega)
    have hq1 : (natEnc (x / (Q * W1))).length ≤ S := le_trans (natEnc_length_div_le _ _) (by omega)
    have hu : (natEnc (x % (Q * W1))).length ≤ S := le_trans (natEnc_length_mono (Nat.mod_le _ _)) (by omega)
    have hk : (natEnc (x / (Q * W1) / B2)).length ≤ S := le_trans (natEnc_length_div_le _ _) (by omega)
    have hud : (natEnc (x % (Q * W1) / W1)).length ≤ S := le_trans (natEnc_length_div_le _ _) (by omega)
    have hum : (natEnc (x % (Q * W1) % W1)).length ≤ S := le_trans (natEnc_length_mono (Nat.mod_le _ _)) (by omega)
    have humQ : (natEnc (x % (Q * W1) % W1 * Q)).length ≤ 2 * S := le_trans (natEnc_length_mul_le _ _) (by omega)
    have htagX : (natEnc (x % (Q * W1) % W1 * Q + x % (Q * W1) / W1)).length ≤ 2 * S + 1 := by
      have ha := natEnc_length_add_le (x % (Q * W1) % W1 * Q) (x % (Q * W1) / W1); omega
    have hj_lt : x / (Q * W1) % B2 < B2 := Nat.mod_lt _ (by omega)
    have hsh_le : R4 * (x / (Q * W1) % B2) ≤ B2 * R4 := by
      rw [Nat.mul_comm R4]; exact Nat.mul_le_mul_right R4 (le_of_lt hj_lt)
    have hvalT : (natEnc (2 ^ (R4 * (x / (Q * W1) % B2)))).length ≤ Wv + 1 := by
      rw [natEnc_length]
      have : (2 ^ (R4 * (x / (Q * W1) % B2))).size = R4 * (x / (Q * W1) % B2) + 1 := Nat.size_pow
      omega
    have h1e : (natEnc 1).length = 1 := by simp [natEnc_length]
    constructor
    · cases isX <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have hm := natEnc_length_mul_le (x % (Q * W1)) P
        have ha := natEnc_length_add_le (x % (Q * W1) * P) (x / (Q * W1) / B2)
        omega
      · have hm := natEnc_length_mul_le (x % (Q * W1) % W1 * Q + x % (Q * W1) / W1) P
        have ha := natEnc_length_add_le ((x % (Q * W1) % W1 * Q + x % (Q * W1) / W1) * P) (x / (Q * W1) / B2)
        omega
    · cases isW <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hstep := tmListScanMap_constState_bounds stage1RecCtxEnc natEnc nat2Enc
    (fun c : Stage1RecCtx => stage1MakeRec c.1.1.1 c.1.1.2 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2)
    (tmStage1MakeRecStep M) ctx xs
    (fun _ => Cs * (S ^ 2 + mulTimeBound M (4 * S) + Wv))
    (fun _ => 12 * S + Wv + 10)
    (Cs * (S + mulTimeBound M (4 * S) * maxPushCount M.tm + Wv))
    (fun x hx => by
      have hspec := hCs (ctx, x) hB2
      have hxl := hLx x hx
      dsimp only [ctx] at hspec
      set Sx := (stage1RecCtxEnc (((W1, Q), (B2, R4)), (P, (isX, isW)))).length + (natEnc x).length + 1
      have hSx_le : Sx ≤ S := by dsimp only [Sx, S, ctx]; omega
      have hsq_le : Sx ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hSx_le 2
      have hmb_le : mulTimeBound M (4 * Sx) ≤ mulTimeBound M (4 * S) := mulTimeBound_mono M (by omega)
      exact le_trans hspec.1 (Nat.mul_le_mul_left Cs (by dsimp only [Wv]; omega)))
    (fun x hx => by
      have hspec := hCs (ctx, x) hB2
      have hxl := hLx x hx
      dsimp only [ctx] at hspec
      set Sx := (stage1RecCtxEnc (((W1, Q), (B2, R4)), (P, (isX, isW)))).length + (natEnc x).length + 1
      have hSx_le : Sx ≤ S := by dsimp only [Sx, S, ctx]; omega
      have hsm_le : mulTimeBound M (4 * Sx) * maxPushCount M.tm ≤ mulTimeBound M (4 * S) * maxPushCount M.tm :=
        Nat.mul_le_mul_right _ (mulTimeBound_mono M (by omega))
      exact le_trans hspec.2.1 (Nat.mul_le_mul_left Cs (by dsimp only [Wv]; omega)))
    (fun x hx => by
      have h1 := hel_bound x hx
      dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only [f, ctx] at h1 ⊢; omega)
  unfold tmStage1MakeRecs
  rw [tmSpecCongr_timeOf, tmSpecCongr_spaceOf]
  have hxs_l : (listBitEnc natEnc xs).length ≤ xs.length * (2 * Lx + 2) :=
    listBitEnc_length_le_uniform natEnc Lx xs hLx
  have hsumT : (xs.map fun _ : ℕ => Cs * (S ^ 2 + mulTimeBound M (4 * S) + Wv)).sum =
      xs.length * (Cs * (S ^ 2 + mulTimeBound M (4 * S) + Wv)) := by simp [List.sum_replicate]
  have hsumO : (xs.map fun _ : ℕ => 12 * S + Wv + 10).sum = xs.length * (12 * S + Wv + 10) := by
    simp [List.sum_replicate]
  have hxs_S : xs.length * (2 * Lx + 2) ≤ 2 * ((xs.length + 1) * (S + Wv)) := by
    calc xs.length * (2 * Lx + 2) ≤ (xs.length + 1) * (2 * (S + Wv)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * ((xs.length + 1) * (S + Wv)) := by ring
  have hO_S : xs.length * (12 * S + Wv + 10) ≤ 22 * ((xs.length + 1) * (S + Wv)) := by
    calc xs.length * (12 * S + Wv + 10) ≤ (xs.length + 1) * (22 * (S + Wv)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 22 * ((xs.length + 1) * (S + Wv)) := by ring
  have hctx_S : (xs.length + 1) * ((stage1RecCtxEnc ctx).length + 3) ≤ 4 * ((xs.length + 1) * (S + Wv)) := by
    calc (xs.length + 1) * ((stage1RecCtxEnc ctx).length + 3)
        ≤ (xs.length + 1) * (4 * (S + Wv)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * ((xs.length + 1) * (S + Wv)) := by ring
  have hctx_1 : (stage1RecCtxEnc ctx).length ≤ (xs.length + 1) * (S + Wv) :=
    le_trans (by omega : (stage1RecCtxEnc ctx).length ≤ S + Wv) (Nat.le_mul_of_pos_left _ (by omega))
  have hxlen_S : xs.length ≤ (xs.length + 1) * (S + Wv) :=
    le_trans (by omega : xs.length ≤ xs.length + 1) (Nat.le_mul_of_pos_right _ (by omega))
  have h2_mul : (xs.length + 1) * (S + Wv) ≤ (xs.length + 1) * (S ^ 2 + mulTimeBound M (4 * S) + Wv) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3_mul : 2 * (xs.length * (12 * S + Wv + 10)) + 2 * xs.length ≤ 46 * (xs.length * (S + Wv)) := by
    calc 2 * (xs.length * (12 * S + Wv + 10)) + 2 * xs.length
        = xs.length * (2 * (12 * S + Wv + 10) + 2) := by ring
      _ ≤ xs.length * (46 * (S + Wv)) := Nat.mul_le_mul_left _ (by omega)
      _ = 46 * (xs.length * (S + Wv)) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht := hstep.1; rw [hsumT, hsumO] at ht
    have h4 : xs.length * (Cs * (S ^ 2 + mulTimeBound M (4 * S) + Wv)) ≤
        Cs * ((xs.length + 1) * (S ^ 2 + mulTimeBound M (4 * S) + Wv)) := by
      calc xs.length * (Cs * (S ^ 2 + mulTimeBound M (4 * S) + Wv))
          = Cs * (xs.length * (S ^ 2 + mulTimeBound M (4 * S) + Wv)) := by ring
        _ ≤ Cs * ((xs.length + 1) * (S ^ 2 + mulTimeBound M (4 * S) + Wv)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have h5 : 1 ≤ (xs.length + 1) * (S ^ 2 + mulTimeBound M (4 * S) + Wv) :=
      Nat.mul_pos (by omega) (by omega)
    nlinarith only [ht, hxs_l, hxs_S, hO_S, hctx_S, hxlen_S, h2_mul, h4, h5]
  · have hs := hstep.2.1; rw [hsumO] at hs
    have h4 : Cs * (S + mulTimeBound M (4 * S) * maxPushCount M.tm + Wv) ≤
        Cs * ((xs.length + 1) * (S + Wv) + mulTimeBound M (4 * S) * maxPushCount M.tm) := by
      have : S + Wv ≤ (xs.length + 1) * (S + Wv) := Nat.le_mul_of_pos_left _ (by omega)
      exact Nat.mul_le_mul_left Cs (by omega)
    have h5 : 1 ≤ (xs.length + 1) * (S + Wv) + mulTimeBound M (4 * S) * maxPushCount M.tm := by
      have : 1 ≤ (xs.length + 1) * (S + Wv) := Nat.mul_pos (by omega) (by omega)
      omega
    nlinarith only [hs, hxs_l, hxs_S, hO_S, hctx_1, hxlen_S, h4, h5]
  · have ho := hstep.2.2; rw [hsumO] at ho
    nlinarith only [ho, h3_mul]
  · exact fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hel_bound x hx

/-- Uniform complexity and output-bit-length bounds for `tmStage1Collapse`. -/
lemma tmStage1Collapse_bounds :
    ∃ C : ℕ, ∀ (recs : List (ℕ × ℕ)) (Bk Bv : ℕ),
      (∀ p ∈ recs, (natEnc p.1).length ≤ Bk) →
      (natEnc (recs.map Prod.snd).sum).length ≤ Bv →
      let W := Bk + Bv + 1
      (tmStage1Collapse).timeOf recs ≤ C * ((recs.length + 1) * W) ∧
      (tmStage1Collapse).spaceOf recs ≤ C * ((recs.length + 1) * W) ∧
      (stage1Collapse recs).length ≤ recs.length ∧
      (∀ p ∈ stage1Collapse recs, (natEnc p.1).length ≤ Bk ∧ (natEnc p.2).length ≤ Bv) ∧
      (listBitEnc nat2Enc (stage1Collapse recs)).length ≤ recs.length * (6 * W) := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmStage1CollapseStep
  -- Scan invariants for `PrimeCounting.listScanRev stage1CollapseStep`.
  have hscan_inv : ∀ (ys : List (ℕ × ℕ)) (has : Bool) (curK curV Vtot Bk Bv : ℕ),
      (∀ p ∈ ys, (natEnc p.1).length ≤ Bk) →
      (natEnc curK).length ≤ Bk →
      curV + (ys.map Prod.snd).sum ≤ Vtot →
      (natEnc Vtot).length ≤ Bv →
      let res := PrimeCounting.listScanRev stage1CollapseStep (has, (curK, curV)) ys
      let W := Bk + Bv + 1
      res.2.length + (if res.1.1 then 1 else 0) ≤ ys.length + (if has then 1 else 0) ∧
      (∀ p ∈ res.2, (natEnc p.1).length ≤ Bk ∧ (natEnc p.2).length ≤ Bv) ∧
      (natEnc res.1.2.1).length ≤ Bk ∧
      (natEnc res.1.2.2).length ≤ Bv ∧
      PrimeCounting.listScanTime collapseStEnc nat2Enc nat2Enc stage1CollapseStep tmStage1CollapseStep.timeOf
        (has, (curK, curV)) ys ≤ (40 * Cs + 600) * (ys.length * W) ∧
      PrimeCounting.listScanSpace collapseStEnc nat2Enc nat2Enc stage1CollapseStep tmStage1CollapseStep.spaceOf
        (has, (curK, curV)) ys ≤ (40 * Cs + 600) * W := by
    intro ys
    induction ys with
    | nil =>
      intro has curK curV Vtot Bk Bv _ hck hsum hV
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_nil,
        List.map_nil, List.sum_nil, add_zero, zero_mul, Nat.zero_le, List.not_mem_nil, false_implies,
        implies_true, true_and] at hsum ⊢
      have hcv : (natEnc curV).length ≤ Bv := le_trans (natEnc_length_mono hsum) hV
      have hst_len : (collapseStEnc (has, (curK, curV))).length ≤ 6 * (Bk + Bv + 1) := by
        dsimp only [collapseStEnc, nat2Enc]; simp only [pairBitEnc_length]
        have hbool : (boolBitEnc has).length = 1 := rfl; omega
      have h600 : 600 * (Bk + Bv + 1) ≤ (40 * Cs + 600) * (Bk + Bv + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact ⟨le_rfl, hck, hcv, by omega⟩
    | cons y rest ih =>
      intro has curK curV Vtot Bk Bv hys hck hsum hV
      rcases y with ⟨k, v⟩
      have hk : (natEnc k).length ≤ Bk := hys (k, v) (List.mem_cons_self ..)
      have hrest : ∀ p ∈ rest, (natEnc p.1).length ≤ Bk := fun p hp => hys p (List.mem_cons_of_mem _ hp)
      simp only [List.map_cons, List.sum_cons] at hsum
      have hcv : (natEnc curV).length ≤ Bv := le_trans (natEnc_length_mono (by omega : curV ≤ Vtot)) hV
      have hv : (natEnc v).length ≤ Bv := le_trans (natEnc_length_mono (by omega : v ≤ Vtot)) hV
      set W := Bk + Bv + 1
      have hW_pos : 1 ≤ W := by omega
      have hst_len : (collapseStEnc (has, (curK, curV))).length ≤ 6 * W := by
        dsimp only [collapseStEnc, nat2Enc]; simp only [pairBitEnc_length]
        have hbool : (boolBitEnc has).length = 1 := rfl; omega
      have hy_len : (nat2Enc (k, v)).length ≤ 3 * W := by
        dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; omega
      have hstep_b := hCs ((has, (curK, curV)), (k, v)) trivial
      dsimp only at hstep_b
      have hin_len : (pairBitEnc collapseStEnc nat2Enc ((has, (curK, curV)), (k, v))).length ≤ 17 * W := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hstep_t : tmStage1CollapseStep.timeOf ((has, (curK, curV)), (k, v)) ≤ 18 * (Cs * W) := by
        have := hstep_b.1
        calc tmStage1CollapseStep.timeOf ((has, (curK, curV)), (k, v))
            ≤ Cs * (18 * W) := le_trans this (Nat.mul_le_mul_left Cs (by omega))
          _ = 18 * (Cs * W) := by ring
      have hstep_s : tmStage1CollapseStep.spaceOf ((has, (curK, curV)), (k, v)) ≤ 18 * (Cs * W) := by
        have := hstep_b.2.1
        calc tmStage1CollapseStep.spaceOf ((has, (curK, curV)), (k, v))
            ≤ Cs * (18 * W) := le_trans this (Nat.mul_le_mul_left Cs (by omega))
          _ = 18 * (Cs * W) := by ring
      have hmul_succ : ∀ a : ℕ × ℕ, (40 * Cs + 600) * ((a :: rest).length * W) =
          (40 * Cs + 600) * (rest.length * W) + 40 * (Cs * W) + 600 * W := fun a => by
        simp only [List.length_cons]; ring
      have h40Cs : 40 * (Cs * W) + 600 * W = (40 * Cs + 600) * W := by ring
      have hst_len_any : ∀ (b : Bool) (ak av : ℕ), (natEnc ak).length ≤ Bk → (natEnc av).length ≤ Bv →
          (collapseStEnc (b, (ak, av))).length ≤ 6 * W := fun b ak av hak hav => by
        dsimp only [collapseStEnc, nat2Enc]; simp only [pairBitEnc_length]
        have hbool : (boolBitEnc b).length = 1 := rfl; omega
      have hW_eq : Bk + Bv + 1 = W := rfl
      cases has
      · -- has = false: emits [], new state (true, (k, v))
        have hih := ih true k v Vtot Bk Bv hrest hk (by omega) hV
        have hst'_len := hst_len_any true k v hk hv
        dsimp only at hih ⊢
        rw [hW_eq] at hih
        simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
          stage1CollapseStep, Bool.not_false, ↓reduceIte, List.append_nil] at hih ⊢
        have hnil : (listBitEnc nat2Enc []).length = 0 := rfl
        have h1 := hih.1
        refine ⟨by simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte]; omega, hih.2.1, hih.2.2.1, hih.2.2.2.1, ?_, ?_⟩
        · have ht := hih.2.2.2.2.1
          rw [hmul_succ]; omega
        · have hs := hih.2.2.2.2.2
          exact max_le (max_le (by rw [← h40Cs]; omega) (by rw [← h40Cs]; omega)) hs
      · -- has = true
        by_cases heq : k = curK
        · -- Same key: emits [], new state (true, (curK, curV + v))
          have hih := ih true curK (curV + v) Vtot Bk Bv hrest hck (by omega) hV
          have hcv2 : (natEnc (curV + v)).length ≤ Bv := le_trans (natEnc_length_mono (by omega : curV + v ≤ Vtot)) hV
          have hst'_len := hst_len_any true curK (curV + v) hck hcv2
          dsimp only at hih ⊢
          rw [hW_eq] at hih
          simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
            stage1CollapseStep, Bool.not_true, Bool.false_eq_true, heq, ↓reduceIte, List.append_nil] at hih ⊢
          have hnil : (listBitEnc nat2Enc []).length = 0 := rfl
          have h1 := hih.1
          refine ⟨by simp only [List.length_cons]; omega, hih.2.1, hih.2.2.1, hih.2.2.2.1, ?_, ?_⟩
          · have ht := hih.2.2.2.2.1
            rw [heq] at hstep_t hy_len
            rw [hmul_succ]; omega
          · have hs := hih.2.2.2.2.2
            rw [heq] at hstep_s hy_len
            exact max_le (max_le (by rw [← h40Cs]; omega) (by rw [← h40Cs]; omega)) hs
        · -- Different key: emits [(curK, curV)], new state (true, (k, v))
          have hih := ih true k v Vtot Bk Bv hrest hk (by omega) hV
          have hst'_len := hst_len_any true k v hk hv
          dsimp only at hih ⊢
          rw [hW_eq] at hih
          simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
            stage1CollapseStep, Bool.not_true, Bool.false_eq_true, heq, ↓reduceIte,
            List.length_append, List.length_singleton] at hih ⊢
          have hsing : (listBitEnc nat2Enc [(curK, curV)]).length ≤ 8 * W := by
            dsimp only [nat2Enc]; simp only [listBitEnc_length, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, pairBitEnc_length]; omega
          have h1 := hih.1
          refine ⟨by simp only [List.length_cons]; omega, ?_, hih.2.2.1, hih.2.2.2.1, ?_, ?_⟩
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact hih.2.1 p hp1
            · rw [List.mem_singleton.mp hp2]; exact ⟨hck, hcv⟩
          · have ht := hih.2.2.2.2.1
            rw [hmul_succ]; omega
          · have hs := hih.2.2.2.2.2
            exact max_le (max_le (by rw [← h40Cs]; omega) (by rw [← h40Cs]; omega)) hs
  -- Assemble bounds for `tmStage1Collapse` using the scan invariants.
  refine ⟨100000 * Cs + 700000, fun recs Bk Bv hBk hBv => ?_⟩
  set W := Bk + Bv + 1
  set RW := (recs.length + 1) * W
  have hW_pos : 1 ≤ W := by omega
  have hW_mul : W ≤ RW := Nat.le_mul_of_pos_left W (by omega)
  have hrW_mul : recs.length * W ≤ RW := Nat.mul_le_mul_right W (by omega)
  have h1_mul : 1 ≤ RW := Nat.mul_pos (by omega) hW_pos
  have hrecs_el : ∀ p ∈ recs, (nat2Enc p).length ≤ 2 * Bk + Bv + 2 := fun p hp => by
    have hk := hBk p hp
    have hv_le : p.2 ≤ (recs.map Prod.snd).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hv : (natEnc p.2).length ≤ Bv := le_trans (natEnc_length_mono hv_le) hBv
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; omega
  have hrecs_l : (listBitEnc nat2Enc recs).length ≤ 6 * RW := by
    have h1 := listBitEnc_length_le_uniform nat2Enc (2 * Bk + Bv + 2) recs hrecs_el
    have h2 : recs.length * (2 * (2 * Bk + Bv + 2) + 2) ≤ 6 * (recs.length * W) := by
      calc recs.length * (2 * (2 * Bk + Bv + 2) + 2)
          ≤ recs.length * (6 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (recs.length * W) := by ring
    omega
  have hinv := hscan_inv recs false 0 0 (recs.map Prod.snd).sum Bk Bv hBk
    (by simp [natEnc_length]) (by omega) hBv
  dsimp only at hinv
  set scanRes := PrimeCounting.listScanRev stage1CollapseStep (false, (0, 0)) recs
  have hcol_len : (stage1Collapse recs).length ≤ recs.length := by
    unfold stage1Collapse
    rw [List.length_reverse]
    change (if scanRes.1.1 then scanRes.1.2 :: scanRes.2 else scanRes.2).length ≤ recs.length
    have h1 := hinv.1
    cases h : scanRes.1.1 <;> simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h1 ⊢ <;> omega
  have hcol_el : ∀ p ∈ stage1Collapse recs, (natEnc p.1).length ≤ Bk ∧ (natEnc p.2).length ≤ Bv := by
    intro p hp
    unfold stage1Collapse at hp
    rw [List.mem_reverse] at hp
    change p ∈ (if scanRes.1.1 then scanRes.1.2 :: scanRes.2 else scanRes.2) at hp
    cases h : scanRes.1.1
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hp; exact hinv.2.1 p hp
    · simp only [h, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨hinv.2.2.1, hinv.2.2.2.1⟩
      · exact hinv.2.1 p hp'
  have hcol_l : (listBitEnc nat2Enc (stage1Collapse recs)).length ≤ recs.length * (6 * W) := by
    have h1 := listBitEnc_length_le_uniform nat2Enc (2 * Bk + Bv + 2) (stage1Collapse recs)
      (fun p hp => by
        have := hcol_el p hp; dsimp only [nat2Enc]; rw [pairBitEnc_length]; omega)
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hcol_len) (Nat.mul_le_mul_left _ (by omega)))
  have hscanOut_l : (listBitEnc nat2Enc scanRes.2).length ≤ 6 * RW := by
    have hlen_le : scanRes.2.length ≤ recs.length := by
      have := hinv.1; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at this; omega
    have h1 := listBitEnc_length_le_uniform nat2Enc (2 * Bk + Bv + 2) scanRes.2
      (fun p hp => by have := hinv.2.1 p hp; dsimp only [nat2Enc]; rw [pairBitEnc_length]; omega)
    have h2 : scanRes.2.length * (2 * (2 * Bk + Bv + 2) + 2) ≤ 6 * (recs.length * W) := by
      calc scanRes.2.length * (2 * (2 * Bk + Bv + 2) + 2)
          ≤ recs.length * (6 * W) := Nat.mul_le_mul hlen_le (by omega)
        _ = 6 * (recs.length * W) := by ring
    omega
  have hscanSt_l : (collapseStEnc scanRes.1).length ≤ 6 * W := by
    have h1 := hinv.2.2.1; have h2 := hinv.2.2.2.1
    dsimp only [collapseStEnc, nat2Enc]; simp only [pairBitEnc_length]
    have hbool : (boolBitEnc scanRes.1.1).length = 1 := rfl; omega
  have hinitSt_l : (collapseStEnc (false, (0, 0))).length = 6 := by
    dsimp only [collapseStEnc, nat2Enc]; simp [pairBitEnc_length, boolBitEnc, natEnc_length]
  have hscan_t : (tmListScanStream tmStage1CollapseStep).timeOf ((false, (0, 0)), recs) ≤
      (400 * Cs + 2400) * RW := by
    have ht := tmListScanStream_timeOf_le tmStage1CollapseStep ((false, (0, 0)), recs)
    dsimp only at ht; dsimp only [scanRes] at hscanSt_l hscanOut_l
    have h1 : PrimeCounting.listScanTime collapseStEnc nat2Enc nat2Enc stage1CollapseStep tmStage1CollapseStep.timeOf
        (false, (0, 0)) recs ≤ (40 * Cs + 600) * RW :=
      le_trans hinv.2.2.2.2.1 (Nat.mul_le_mul_left _ hrW_mul)
    have hle : (40 * Cs + 600) * RW + 1000 * RW ≤ (400 * Cs + 2400) * RW := by
      have : (40 * Cs + 600) * RW + 1000 * RW = (40 * Cs + 1600) * RW := by ring
      rw [this]; exact Nat.mul_le_mul_right RW (by omega)
    omega
  have hscan_s : (tmListScanStream tmStage1CollapseStep).spaceOf ((false, (0, 0)), recs) ≤
      (200 * Cs + 1200) * RW := by
    have hs := tmListScanStream_spaceOf_le tmStage1CollapseStep ((false, (0, 0)), recs)
    dsimp only at hs; dsimp only [scanRes] at hscanSt_l hscanOut_l
    have h1 : PrimeCounting.listScanSpace collapseStEnc nat2Enc nat2Enc stage1CollapseStep tmStage1CollapseStep.spaceOf
        (false, (0, 0)) recs ≤ (40 * Cs + 600) * RW :=
      le_trans hinv.2.2.2.2.2 (Nat.mul_le_mul_left _ hW_mul)
    have hle : (40 * Cs + 600) * RW + 400 * RW ≤ (200 * Cs + 1200) * RW := by
      have : (40 * Cs + 600) * RW + 400 * RW = (40 * Cs + 1000) * RW := by ring
      rw [this]; exact Nat.mul_le_mul_right RW (by omega)
    omega
  -- Finish the outer wrapper around `tmListScanStream` cleanly (using `omega` on `RW`!).
  set mInit := TM2Spec.pair (TM2Spec.const (listBitEnc nat2Enc) collapseStEnc (false, (0, 0))) (TM2Spec.id (listBitEnc nat2Enc))
  set mScan := TM2Spec.comp mInit (tmListScanStream tmStage1CollapseStep)
  set mSt := TM2Spec.comp mScan (TM2Spec.fst collapseStEnc (listBitEnc nat2Enc))
  set mOut := TM2Spec.comp mScan (TM2Spec.snd collapseStEnc (listBitEnc nat2Enc))
  set mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc nat2Enc)
  set mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc nat2Enc)
  set mWithLast := TM2Spec.cond mHas (TM2Spec.comp (TM2Spec.pair mCur mOut) (tmListCons nat2Enc)) mOut
  have hmInit_o : (pairBitEnc collapseStEnc (listBitEnc nat2Enc) ((false, (0, 0)), recs)).length ≤ 20 * RW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hscanRes_o : (pairBitEnc collapseStEnc (listBitEnc nat2Enc) scanRes).length ≤ 20 * RW := by
    rw [pairBitEnc_length]; omega
  have hmInit_t : mInit.timeOf recs ≤ 200 * RW := by
    dsimp only [mInit]; rw [tm2Spec_pair_timeOf, tm2Spec_const_timeOf, tm2Spec_id_timeOf]; omega
  have hmInit_s : mInit.spaceOf recs ≤ 100 * RW := by
    dsimp only [mInit]; have h := tm2Spec_pair_spaceOf_le (TM2Spec.const (listBitEnc nat2Enc) collapseStEnc (false, (0, 0))) (TM2Spec.id (listBitEnc nat2Enc)) recs
    rw [tm2Spec_const_spaceOf, tm2Spec_id_spaceOf] at h; omega
  have hmScan_t : mScan.timeOf recs ≤ (800 * Cs + 5600) * RW := by
    dsimp only [mScan]; rw [tm2Spec_comp_timeOf]; dsimp only; dsimp only [scanRes] at hscanRes_o
    have hle : 2 * (200 * RW) + 2 * ((400 * Cs + 2400) * RW) + 400 * RW = (800 * Cs + 5600) * RW := by ring
    omega
  have hmScan_s : mScan.spaceOf recs ≤ (200 * Cs + 1500) * RW := by
    dsimp only [mScan]; have h := tm2Spec_comp_spaceOf_le mInit (tmListScanStream tmStage1CollapseStep) recs
    dsimp only at h; dsimp only [scanRes] at hscanRes_o
    have hle : 100 * RW + (200 * Cs + 1200) * RW + 200 * RW = (200 * Cs + 1500) * RW := by ring
    omega
  have hmSt_t : mSt.timeOf recs ≤ (1600 * Cs + 11600) * RW := by
    dsimp only [mSt]; rw [tm2Spec_comp_timeOf, tm2Spec_fst_timeOf]; dsimp only [scanRes] at hscanRes_o hscanSt_l hscanOut_l
    have hle : 2 * ((800 * Cs + 5600) * RW) + 400 * RW = (1600 * Cs + 11600) * RW := by ring
    omega
  have hmSt_s : mSt.spaceOf recs ≤ (200 * Cs + 1800) * RW := by
    dsimp only [mSt]; have h := tm2Spec_comp_spaceOf_le mScan (TM2Spec.fst collapseStEnc (listBitEnc nat2Enc)) recs
    rw [tm2Spec_fst_spaceOf] at h; dsimp only at h; dsimp only [scanRes] at hscanRes_o hscanSt_l hscanOut_l
    have hle : (200 * Cs + 1500) * RW + 300 * RW = (200 * Cs + 1800) * RW := by ring
    omega
  have hmOut_t : mOut.timeOf recs ≤ (1600 * Cs + 11600) * RW := by
    dsimp only [mOut]; rw [tm2Spec_comp_timeOf, tm2Spec_snd_timeOf]; dsimp only [scanRes] at hscanRes_o hscanSt_l hscanOut_l
    have hle : 2 * ((800 * Cs + 5600) * RW) + 400 * RW = (1600 * Cs + 11600) * RW := by ring
    omega
  have hmOut_s : mOut.spaceOf recs ≤ (200 * Cs + 1800) * RW := by
    dsimp only [mOut]; have h := tm2Spec_comp_spaceOf_le mScan (TM2Spec.snd collapseStEnc (listBitEnc nat2Enc)) recs
    rw [tm2Spec_snd_spaceOf] at h; dsimp only at h; dsimp only [scanRes] at hscanRes_o hscanSt_l hscanOut_l
    have hle : (200 * Cs + 1500) * RW + 300 * RW = (200 * Cs + 1800) * RW := by ring
    omega
  have hcur_l : (nat2Enc scanRes.1.2).length ≤ 4 * W := by
    have h1 := hinv.2.2.1; have h2 := hinv.2.2.2.1
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; omega
  have hbool_l : (boolBitEnc scanRes.1.1).length = 1 := rfl
  have hmHas_t : mHas.timeOf recs ≤ (3200 * Cs + 23600) * RW := by
    dsimp only [mHas]; rw [tm2Spec_comp_timeOf, tm2Spec_fst_timeOf]; dsimp only [scanRes] at hscanSt_l hbool_l hcur_l
    have hle : 2 * ((1600 * Cs + 11600) * RW) + 400 * RW = (3200 * Cs + 23600) * RW := by ring
    omega
  have hmHas_s : mHas.spaceOf recs ≤ (200 * Cs + 2000) * RW := by
    dsimp only [mHas]; have h := tm2Spec_comp_spaceOf_le mSt (TM2Spec.fst boolBitEnc nat2Enc) recs
    rw [tm2Spec_fst_spaceOf] at h; dsimp only at h; dsimp only [scanRes] at hscanSt_l hbool_l hcur_l
    have hle : (200 * Cs + 1800) * RW + 200 * RW = (200 * Cs + 2000) * RW := by ring
    omega
  have hmCur_t : mCur.timeOf recs ≤ (3200 * Cs + 23600) * RW := by
    dsimp only [mCur]; rw [tm2Spec_comp_timeOf, tm2Spec_snd_timeOf]; dsimp only [scanRes] at hscanSt_l hbool_l hcur_l
    have hle : 2 * ((1600 * Cs + 11600) * RW) + 400 * RW = (3200 * Cs + 23600) * RW := by ring
    omega
  have hmCur_s : mCur.spaceOf recs ≤ (200 * Cs + 2000) * RW := by
    dsimp only [mCur]; have h := tm2Spec_comp_spaceOf_le mSt (TM2Spec.snd boolBitEnc nat2Enc) recs
    rw [tm2Spec_snd_spaceOf] at h; dsimp only at h; dsimp only [scanRes] at hscanSt_l hbool_l hcur_l
    have hle : (200 * Cs + 1800) * RW + 200 * RW = (200 * Cs + 2000) * RW := by ring
    omega
  have hcons_o : (listBitEnc nat2Enc (scanRes.1.2 :: scanRes.2)).length ≤ 16 * RW := by
    simp only [listBitEnc_length, List.map_cons, List.sum_cons]
    have : (listBitEnc nat2Enc scanRes.2).length = (scanRes.2.map fun x => 2 * (nat2Enc x).length + 2).sum := by
      simp [listBitEnc_length]
    omega
  have hmCons_t : (TM2Spec.comp (TM2Spec.pair mCur mOut) (tmListCons nat2Enc)).timeOf recs ≤
      (19200 * Cs + 142400) * RW := by
    rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf]; dsimp only
    have hc := tmListCons_timeOf_le nat2Enc (scanRes.1.2, scanRes.2)
    have hp := pairBitEnc_length nat2Enc (listBitEnc nat2Enc) (scanRes.1.2, scanRes.2)
    dsimp only [scanRes] at hc hp hcur_l hscanOut_l hcons_o
    have hle : 2 * (2 * ((3200 * Cs + 23600) * RW) + 2 * ((1600 * Cs + 11600) * RW) + 200 * RW) + 1200 * RW =
        (19200 * Cs + 142400) * RW := by ring
    omega
  have hmCons_s : (TM2Spec.comp (TM2Spec.pair mCur mOut) (tmListCons nat2Enc)).spaceOf recs ≤
      (400 * Cs + 4400) * RW := by
    have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair mCur mOut) (tmListCons nat2Enc) recs
    have h2 := tm2Spec_pair_spaceOf_le mCur mOut recs
    have hc := tmListCons_spaceOf_le nat2Enc (scanRes.1.2, scanRes.2)
    have hp := pairBitEnc_length nat2Enc (listBitEnc nat2Enc) (scanRes.1.2, scanRes.2)
    dsimp only at h1 h2; dsimp only [scanRes] at h1 h2 hc hp hcur_l hscanOut_l hcons_o
    have hle : (200 * Cs + 2000) * RW + (200 * Cs + 1800) * RW + 600 * RW = (400 * Cs + 4400) * RW := by ring
    omega
  have hmWL_o : (listBitEnc nat2Enc (if scanRes.1.1 then scanRes.1.2 :: scanRes.2 else scanRes.2)).length ≤ 16 * RW := by
    rcases Bool.eq_false_or_eq_true scanRes.1.1 with hflag | hflag
    · simp only [hflag, ↓reduceIte]; exact hcons_o
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte]; omega
  have hmWL_t : mWithLast.timeOf recs ≤ (44800 * Cs + 332800) * RW := by
    dsimp only [mWithLast]; rw [tm2Spec_cond_timeOf]
    have hle1 : 2 * ((3200 * Cs + 23600) * RW) + 2 * ((1600 * Cs + 11600) * RW) + 400 * RW ≤ (44800 * Cs + 332800) * RW := by
      have : 2 * ((3200 * Cs + 23600) * RW) + 2 * ((1600 * Cs + 11600) * RW) + 400 * RW = (9600 * Cs + 70800) * RW := by ring
      rw [this]; exact Nat.mul_le_mul_right RW (by clear * -; omega)
    have hle2 : 2 * ((3200 * Cs + 23600) * RW) + 2 * ((19200 * Cs + 142400) * RW) + 400 * RW ≤ (44800 * Cs + 332800) * RW := by
      have : 2 * ((3200 * Cs + 23600) * RW) + 2 * ((19200 * Cs + 142400) * RW) + 400 * RW = (44800 * Cs + 332400) * RW := by ring
      rw [this]; exact Nat.mul_le_mul_right RW (by clear * -; omega)
    dsimp only [scanRes] at hscanOut_l hcons_o
    rcases Bool.eq_false_or_eq_true (PrimeCounting.listScanRev stage1CollapseStep (false, (0, 0)) recs).1.1 with hflag | hflag
    · simp only [hflag, ↓reduceIte]; omega
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte]; omega
  have hmWL_s : mWithLast.spaceOf recs ≤ (600 * Cs + 7000) * RW := by
    dsimp only [mWithLast]
    have h := tm2Spec_cond_spaceOf_le mHas (TM2Spec.comp (TM2Spec.pair mCur mOut) (tmListCons nat2Enc)) mOut recs
    dsimp only at h
    have hle1 : (200 * Cs + 2000) * RW + (200 * Cs + 1800) * RW + 400 * RW ≤ (600 * Cs + 7000) * RW := by
      have : (200 * Cs + 2000) * RW + (200 * Cs + 1800) * RW + 400 * RW = (400 * Cs + 4200) * RW := by ring
      rw [this]; exact Nat.mul_le_mul_right RW (by clear * -; omega)
    have hle2 : (200 * Cs + 2000) * RW + (400 * Cs + 4400) * RW + 400 * RW ≤ (600 * Cs + 7000) * RW := by
      have : (200 * Cs + 2000) * RW + (400 * Cs + 4400) * RW + 400 * RW = (600 * Cs + 6800) * RW := by ring
      rw [this]; exact Nat.mul_le_mul_right RW (by clear * -; omega)
    dsimp only [scanRes] at hscanOut_l hcons_o
    rcases Bool.eq_false_or_eq_true (PrimeCounting.listScanRev stage1CollapseStep (false, (0, 0)) recs).1.1 with hflag | hflag
    · simp only [hflag, ↓reduceIte] at h; omega
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte] at h; omega
  have hrev_t := tmListReverse_timeOf_le nat2Enc (if scanRes.1.1 then scanRes.1.2 :: scanRes.2 else scanRes.2)
  have hrev_s := tmListReverse_spaceOf_le nat2Enc (if scanRes.1.1 then scanRes.1.2 :: scanRes.2 else scanRes.2)
  have hrev_o : (listBitEnc nat2Enc (if scanRes.1.1 then scanRes.1.2 :: scanRes.2 else scanRes.2).reverse).length ≤ 16 * RW := by
    rw [listBitEnc_reverse_len]; exact hmWL_o
  refine ⟨?_, ?_, hcol_len, hcol_el, hcol_l⟩
  · unfold tmStage1Collapse
    change (TM2Spec.comp mWithLast (tmListReverse nat2Enc)).timeOf recs ≤ (100000 * Cs + 700000) * RW
    rw [tm2Spec_comp_timeOf]; dsimp only; dsimp only [scanRes] at hrev_t hmWL_o hrev_o
    have hle : 2 * ((44800 * Cs + 332800) * RW) + 1200 * RW ≤ (100000 * Cs + 700000) * RW := by
      have : 2 * ((44800 * Cs + 332800) * RW) + 1200 * RW = (89600 * Cs + 666800) * RW := by ring
      rw [this]; exact Nat.mul_le_mul_right RW (by clear * -; omega)
    omega
  · unfold tmStage1Collapse
    change (TM2Spec.comp mWithLast (tmListReverse nat2Enc)).spaceOf recs ≤ (100000 * Cs + 700000) * RW
    have h := tm2Spec_comp_spaceOf_le mWithLast (tmListReverse nat2Enc) recs
    dsimp only at h; dsimp only [scanRes] at h hrev_s hmWL_o hrev_o
    have hle : (600 * Cs + 7000) * RW + 1200 * RW ≤ (100000 * Cs + 700000) * RW := by
      have : (600 * Cs + 7000) * RW + 1200 * RW = (600 * Cs + 8200) * RW := by ring
      rw [this]; exact Nat.mul_le_mul_right RW (by clear * -; omega)
    omega

private lemma hasTSO_tmStage1PackTagStep :
    HasTSO
      (fun q => ((pairBitEnc packTagStEnc nat2Enc q).length + 1) ^ 2)
      (fun q => (pairBitEnc packTagStEnc nat2Enc q).length + 1)
      (fun q => (pairBitEnc packTagStEnc nat2Enc q).length + 1)
      tmStage1PackTagStep := by
  let inEnc := pairBitEnc packTagStEnc nat2Enc
  let Sf : PackTagSt × (ℕ × ℕ) → ℕ := fun q => (inEnc q).length + 1
  let Tf : PackTagSt × (ℕ × ℕ) → ℕ := fun q => Sf q ^ 2
  have hS_pos : ∀ q, 1 ≤ Sf q := fun _ => by dsimp only [Sf]; omega
  have hS_sq : ∀ q, Sf q ≤ Tf q := fun q => by
    have h1 := hS_pos q
    calc Sf q = Sf q * 1 := (Nat.mul_one _).symm
      _ ≤ Sf q * Sf q := Nat.mul_le_mul_left _ h1
      _ = Tf q := (sq _).symm
  have hparts : ∀ q : PackTagSt × (ℕ × ℕ),
      (natEnc q.1.1).length + (natEnc q.1.2.2).length + (natEnc q.2.1).length + (natEnc q.2.2).length ≤ Sf q := by
    intro ⟨⟨P, ⟨has, ct⟩⟩, ⟨k, v⟩⟩
    dsimp only [Sf, inEnc, packTagStEnc, nat2Enc]
    simp only [pairBitEnc_length]; omega
  have hSt := hasTSO_fst packTagStEnc nat2Enc
  have hRec := hasTSO_snd packTagStEnc nat2Enc
  have hP0 := isLinM_comp hSt (hasTSO_fst natEnc (pairBitEnc boolBitEnc natEnc))
  have hCurSt := isLinM_comp hSt (hasTSO_snd natEnc (pairBitEnc boolBitEnc natEnc))
  have hHas0 := isLinM_comp hCurSt (hasTSO_fst boolBitEnc natEnc)
  have hCurTag0 := isLinM_comp hCurSt (hasTSO_snd boolBitEnc natEnc)
  have hKey0 := isLinM_comp hRec (hasTSO_fst natEnc natEnc)
  have hlift : ∀ {β} {eb : β → List Bool} {f : PackTagSt × (ℕ × ℕ) → β} {m : TM2Spec inEnc eb f},
      IsLinM m → HasTSO Tf Sf Sf m := by
    intro β eb f m hm
    dsimp only [IsLinM] at hm
    exact hasTSOOn_mono 1 (fun _ _ => trivial)
      (fun q _ => by have := hS_sq q; dsimp only [Tf, Sf] at *; omega)
      (fun q _ => by dsimp only [Sf]; omega)
      (fun q _ => by dsimp only [Sf]; omega) hm
  have hDM_0 := hasTSOOn_comp (P := fun _ => True) (fun _ _ => trivial)
    (hasTSOOn_pair hKey0 hP0) hasTSO_tmNatDivMod
  have hDM : HasTSO Tf Sf Sf _ := hasTSOOn_mono 60 (fun _ _ => trivial)
    (fun q _ => by
      have hsq := hS_sq q; have h1 := hS_pos q; have hp := hparts q
      have hsq2 : ((natEnc q.2.1).length + (natEnc q.1.1).length + 1) ^ 2 ≤ 4 * Tf q := by
        calc ((natEnc q.2.1).length + (natEnc q.1.1).length + 1) ^ 2
            ≤ (2 * Sf q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * Tf q := by dsimp only [Tf]; ring
      dsimp only [inEnc, Sf, Tf] at *; omega)
    (fun q _ => by have hp := hparts q; have h1 := hS_pos q; dsimp only [inEnc, Sf] at *; omega)
    (fun q _ => by have hp := hparts q; have h1 := hS_pos q; dsimp only [Sf] at *; omega) hDM_0
  have hTag_0 := hasTSOOn_comp (fun _ _ => trivial) hDM (hasTSO_fst natEnc natEnc)
  have hTag : HasTSO Tf Sf Sf _ := hasTSOOn_mono 40 (fun _ _ => trivial)
    (fun q _ => by
      have hsq := hS_sq q; have hp := hparts q; have h1 := hS_pos q
      have hd := natEnc_length_div_le q.2.1 q.1.1
      have hm : (natEnc (q.2.1 % q.1.1)).length ≤ (natEnc q.2.1).length := natEnc_length_mono (Nat.mod_le _ _)
      have hpe := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1, q.2.1 % q.1.1)
      dsimp only [inEnc, Sf, Tf, nat2Enc] at hsq h1 hp hpe ⊢; omega)
    (fun q _ => by
      have hp := hparts q; have h1 := hS_pos q
      have hd := natEnc_length_div_le q.2.1 q.1.1
      have hm : (natEnc (q.2.1 % q.1.1)).length ≤ (natEnc q.2.1).length := natEnc_length_mono (Nat.mod_le _ _)
      have hpe := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1, q.2.1 % q.1.1)
      dsimp only [inEnc, Sf, nat2Enc] at h1 hp hpe ⊢; omega)
    (fun q _ => by
      have hp := hparts q; have h1 := hS_pos q
      have hd := natEnc_length_div_le q.2.1 q.1.1
      have hm : (natEnc (q.2.1 % q.1.1)).length ≤ (natEnc q.2.1).length := natEnc_length_mono (Nat.mod_le _ _)
      have hpe := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1, q.2.1 % q.1.1)
      dsimp only [Sf, nat2Enc] at h1 hp hpe ⊢; omega) hTag_0
  have hEq_0 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hTag (hlift hCurTag0)) hasTSO_tmNatEq
  have hEq : HasTSO Tf Sf Sf _ := hasTSOOn_mono 40 (fun _ _ => trivial)
    (fun q _ => by
      have hsq := hS_sq q; have hp := hparts q; have h1 := hS_pos q
      have hd := natEnc_length_div_le q.2.1 q.1.1
      have hpe := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1, q.1.2.2)
      dsimp only [inEnc, Sf, Tf, nat2Enc] at hsq h1 hp hpe ⊢; omega)
    (fun q _ => by
      have hp := hparts q; have h1 := hS_pos q; have hd := natEnc_length_div_le q.2.1 q.1.1
      have hpe := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1, q.1.2.2)
      dsimp only [inEnc, Sf, nat2Enc] at h1 hp hpe ⊢; omega)
    (fun q _ => by
      have hp := hparts q; have h1 := hS_pos q; have hd := natEnc_length_div_le q.2.1 q.1.1
      have hpe := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1, q.1.2.2)
      dsimp only [Sf, nat2Enc] at h1 hp hpe ⊢; omega) hEq_0
  have hNil : HasTSO Tf Sf Sf (TM2Spec.const inEnc (listBitEnc natEnc) []) :=
    hasTSOOn_mono 4 (fun _ _ => trivial)
      (fun q _ => by have := hS_sq q; have hnil : (listBitEnc natEnc []).length = 0 := rfl; dsimp only [inEnc, Sf, Tf] at *; omega)
      (fun q _ => by have hnil : (listBitEnc natEnc []).length = 0 := rfl; dsimp only [inEnc, Sf] at *; omega)
      (fun q _ => by have hnil : (listBitEnc natEnc []).length = 0 := rfl; dsimp only [Sf] at *; omega)
      (hasTSO_const inEnc (listBitEnc natEnc) [])
  have hTrue : HasTSO Tf Sf Sf (TM2Spec.const inEnc boolBitEnc true) :=
    hasTSOOn_mono 4 (fun _ _ => trivial)
      (fun q _ => by have := hS_sq q; have : (boolBitEnc true).length = 1 := rfl; dsimp only [inEnc, Sf, Tf] at *; omega)
      (fun q _ => by have : (boolBitEnc true).length = 1 := rfl; dsimp only [inEnc, Sf] at *; omega)
      (fun q _ => by have : (boolBitEnc true).length = 1 := rfl; dsimp only [Sf] at *; omega)
      (hasTSO_const inEnc boolBitEnc true)
  have hEmit_0 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hTag hNil) (hasTSO_tmListCons natEnc)
  have hEmit : HasTSO Tf Sf Sf _ := hasTSOOn_mono 40 (fun _ _ => trivial)
    (fun q _ => by
      have hsq := hS_sq q; have hp := hparts q; have h1 := hS_pos q; have hd := natEnc_length_div_le q.2.1 q.1.1
      have hnil : (listBitEnc natEnc []).length = 0 := rfl
      have hpe := pairBitEnc_length natEnc (listBitEnc natEnc) (q.2.1 / q.1.1, [])
      dsimp only [inEnc, Sf, Tf] at hsq h1 hp hpe ⊢; omega)
    (fun q _ => by
      have hp := hparts q; have h1 := hS_pos q; have hd := natEnc_length_div_le q.2.1 q.1.1
      have hnil : (listBitEnc natEnc []).length = 0 := rfl
      have hpe := pairBitEnc_length natEnc (listBitEnc natEnc) (q.2.1 / q.1.1, [])
      dsimp only [inEnc, Sf] at h1 hp hpe ⊢; omega)
    (fun q _ => by
      have hp := hparts q; have h1 := hS_pos q; have hd := natEnc_length_div_le q.2.1 q.1.1
      have hnil : (listBitEnc natEnc []).length = 0 := rfl
      have hpe := pairBitEnc_length natEnc (listBitEnc natEnc) (q.2.1 / q.1.1, [])
      dsimp only [Sf] at h1 hp hpe ⊢; omega) hEmit_0
  have hPairS : ∀ {β γ} {eb : β → List Bool} {ec : γ → List Bool}
      {f : PackTagSt × (ℕ × ℕ) → β} {g : PackTagSt × (ℕ × ℕ) → γ}
      {m1 : TM2Spec inEnc eb f} {m2 : TM2Spec inEnc ec g},
      HasTSO Tf Sf Sf m1 → HasTSO Tf Sf Sf m2 → HasTSO Tf Sf Sf (TM2Spec.pair m1 m2) := fun h1 h2 =>
    hasTSOOn_mono 10 (fun _ _ => trivial)
      (fun q _ => by have := hS_sq q; dsimp only [inEnc, Sf, Tf] at *; omega)
      (fun q _ => by dsimp only [inEnc, Sf] at *; omega)
      (fun q _ => by have := hS_pos q; omega) (hasTSOOn_pair h1 h2)
  have hBrNew := hPairS hEmit (hPairS (hlift hP0) (hPairS hTrue hTag))
  have hBrSame := hPairS hNil (hPairS (hlift hP0) (hPairS hTrue (hlift hCurTag0)))
  have hCondS : ∀ {β} {eb : β → List Bool} {p : PackTagSt × (ℕ × ℕ) → Bool}
      {f g : PackTagSt × (ℕ × ℕ) → β}
      {mp : TM2Spec inEnc boolBitEnc p} {mt : TM2Spec inEnc eb f} {mf : TM2Spec inEnc eb g},
      HasTSO Tf Sf Sf mp → HasTSO Tf Sf Sf mt → HasTSO Tf Sf Sf mf →
      HasTSO Tf Sf Sf (TM2Spec.cond mp mt mf) := by
    intro β eb p f g mp mt mf hp ht hf
    exact hasTSOOn_mono 10 (fun _ _ => trivial)
      (fun q _ => by have := hS_sq q; cases p q <;> simp <;> dsimp only [inEnc, Sf, Tf] at * <;> omega)
      (fun q _ => by cases p q <;> simp <;> dsimp only [inEnc, Sf] at * <;> omega)
      (fun q _ => by cases p q <;> simp <;> omega)
      (hasTSOOn_cond hp ⟨ht.choose, fun q _ => ht.choose_spec q trivial⟩ ⟨hf.choose, fun q _ => hf.choose_spec q trivial⟩)
  have hHasTrue := hCondS hEq hBrSame hBrNew
  have hAll := hCondS (hlift hHas0) hHasTrue hBrNew
  clear hSt hRec hP0 hCurSt hHas0 hCurTag0 hKey0 hlift hDM_0 hDM hTag_0 hTag hEq_0 hEq
    hNil hTrue hEmit_0 hEmit hPairS hBrNew hBrSame hCondS hHasTrue
  unfold tmStage1PackTagStep
  exact hasTSOOn_congr _ (fun q => by
    rcases q with ⟨⟨P, ⟨has, ct⟩⟩, ⟨k, v⟩⟩
    dsimp only [stage1PackTagStep]
    cases has
    · simp
    · by_cases h : k / P = ct <;> simp [h]) hAll

/-- Complexity and output bounds for `tmStage1PackTags`. -/
lemma tmStage1PackTags_bounds :
    ∃ C : ℕ, ∀ (P : ℕ) (kv : List (ℕ × ℕ)) (Bk Bv : ℕ),
      (∀ p ∈ kv, (natEnc p.1).length ≤ Bk ∧ (natEnc p.2).length ≤ Bv) →
      let W := (natEnc P).length + Bk + Bv + 1
      tmStage1PackTags.timeOf (P, kv) ≤ C * ((kv.length + 1) * W ^ 2) ∧
      tmStage1PackTags.spaceOf (P, kv) ≤ C * ((kv.length + 1) * W) ∧
      (stage1PackTags P kv).length ≤ kv.length ∧
      (∀ t ∈ stage1PackTags P kv, (natEnc t).length ≤ Bk) ∧
      (listBitEnc natEnc (stage1PackTags P kv)).length ≤ (stage1PackTags P kv).length * (2 * Bk + 2) := by
  obtain ⟨Cs, hCs⟩ := hasTSO_tmStage1PackTagStep
  have hscan_inv : ∀ (ys : List (ℕ × ℕ)) (P : ℕ) (has : Bool) (ct : ℕ) (Bk Bv : ℕ),
      (∀ p ∈ ys, (natEnc p.1).length ≤ Bk ∧ (natEnc p.2).length ≤ Bv) →
      (natEnc ct).length ≤ Bk →
      let res := PrimeCounting.listScanRev stage1PackTagStep (P, (has, ct)) ys
      let W := (natEnc P).length + Bk + Bv + 1
      res.2.length ≤ ys.length ∧
      (∀ t ∈ res.2, (natEnc t).length ≤ Bk) ∧
      res.1.1 = P ∧
      (natEnc res.1.2.2).length ≤ Bk ∧
      PrimeCounting.listScanTime packTagStEnc nat2Enc natEnc stage1PackTagStep tmStage1PackTagStep.timeOf
        (P, (has, ct)) ys ≤ (700 * Cs + 600) * (ys.length * W ^ 2) ∧
      PrimeCounting.listScanSpace packTagStEnc nat2Enc natEnc stage1PackTagStep tmStage1PackTagStep.spaceOf
        (P, (has, ct)) ys ≤ (80 * Cs + 600) * W := by
    intro ys
    induction ys with
    | nil =>
      intro P has ct Bk Bv _ hct
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_nil,
        zero_mul, Nat.zero_le, List.not_mem_nil, false_implies, implies_true, true_and]
      have hst_l : (packTagStEnc (P, (has, ct))).length ≤ 6 * ((natEnc P).length + Bk + Bv + 1) := by
        dsimp only [packTagStEnc]; simp only [pairBitEnc_length]
        have : (boolBitEnc has).length = 1 := rfl; omega
      have h600 : 600 * ((natEnc P).length + Bk + Bv + 1) ≤ (80 * Cs + 600) * ((natEnc P).length + Bk + Bv + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact ⟨hct, by omega⟩
    | cons y rest ih =>
      intro P has ct Bk Bv hys hct
      rcases y with ⟨k, v⟩
      obtain ⟨hk, hv⟩ := hys (k, v) (List.mem_cons_self ..)
      dsimp only at hk hv
      have hrest : ∀ p ∈ rest, (natEnc p.1).length ≤ Bk ∧ (natEnc p.2).length ≤ Bv :=
        fun p hp => hys p (List.mem_cons_of_mem _ hp)
      set W := (natEnc P).length + Bk + Bv + 1
      have hW_eq : (natEnc P).length + Bk + Bv + 1 = W := rfl
      have hW_pos : 1 ≤ W := by omega
      have hW_sq : W ≤ W ^ 2 := by
        calc W = W * 1 := (Nat.mul_one W).symm
          _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
          _ = W ^ 2 := (sq W).symm
      have htag : (natEnc (k / P)).length ≤ Bk := le_trans (natEnc_length_div_le k P) hk
      have hst_len_any : ∀ (b : Bool) (c : ℕ), (natEnc c).length ≤ Bk →
          (packTagStEnc (P, (b, c))).length ≤ 6 * W := fun b c hc => by
        dsimp only [packTagStEnc]; simp only [pairBitEnc_length]
        have : (boolBitEnc b).length = 1 := rfl; omega
      have hst_l := hst_len_any has ct hct
      have hy_l : (nat2Enc (k, v)).length ≤ 3 * W := by
        dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; omega
      have hin_l : (pairBitEnc packTagStEnc nat2Enc ((P, (has, ct)), (k, v))).length + 1 ≤ 18 * W := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hstep_b := hCs ((P, (has, ct)), (k, v)) trivial
      dsimp only at hstep_b
      have hin_sq : ((pairBitEnc packTagStEnc nat2Enc ((P, (has, ct)), (k, v))).length + 1) ^ 2 ≤ 324 * W ^ 2 := by
        calc ((pairBitEnc packTagStEnc nat2Enc ((P, (has, ct)), (k, v))).length + 1) ^ 2
            ≤ (18 * W) ^ 2 := Nat.pow_le_pow_left hin_l 2
          _ = 324 * W ^ 2 := by ring
      have hstep_t : tmStage1PackTagStep.timeOf ((P, (has, ct)), (k, v)) ≤ 324 * (Cs * W ^ 2) :=
        le_trans hstep_b.1 (by calc Cs * _ ≤ Cs * (324 * W ^ 2) := Nat.mul_le_mul_left Cs hin_sq
          _ = 324 * (Cs * W ^ 2) := by ring)
      have hstep_s : tmStage1PackTagStep.spaceOf ((P, (has, ct)), (k, v)) ≤ 18 * (Cs * W) :=
        le_trans hstep_b.2.1 (by calc Cs * _ ≤ Cs * (18 * W) := Nat.mul_le_mul_left Cs hin_l
          _ = 18 * (Cs * W) := by ring)
      have hmul_succ : ∀ a : ℕ × ℕ, (700 * Cs + 600) * ((a :: rest).length * W ^ 2) =
          (700 * Cs + 600) * (rest.length * W ^ 2) + 700 * (Cs * W ^ 2) + 600 * W ^ 2 := fun a => by
        simp only [List.length_cons]; ring
      have h80Cs : 80 * (Cs * W) + 600 * W = (80 * Cs + 600) * W := by ring
      have hnil : (listBitEnc natEnc []).length = 0 := rfl
      have hsing : (listBitEnc natEnc [k / P]).length ≤ 4 * W := by
        simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
      cases has
      · have hih := ih P true (k / P) Bk Bv hrest htag
        have hst'_l := hst_len_any true (k / P) htag
        dsimp only at hih ⊢
        rw [hW_eq] at hih
        simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
          stage1PackTagStep, Bool.not_false, ↓reduceIte, List.length_append, List.length_singleton] at hih ⊢
        have h1 := hih.1
        refine ⟨by simp only [List.length_cons]; omega, ?_, hih.2.2.1, hih.2.2.2.1, ?_, ?_⟩
        · intro t ht; rcases List.mem_append.mp ht with h1 | h2
          · exact hih.2.1 t h1
          · rw [List.mem_singleton.mp h2]; exact htag
        · have ht := hih.2.2.2.2.1
          rw [hmul_succ]; omega
        · have hs := hih.2.2.2.2.2
          exact max_le (max_le (by rw [← h80Cs]; omega) (by rw [← h80Cs]; omega)) hs
      · by_cases heq : k / P = ct
        · have hih := ih P true ct Bk Bv hrest hct
          have hst'_l := hst_len_any true ct hct
          dsimp only at hih ⊢
          rw [hW_eq] at hih
          simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
            stage1PackTagStep, Bool.not_true, Bool.false_eq_true, heq, ↓reduceIte, List.append_nil] at hih ⊢
          have h1 := hih.1
          refine ⟨by simp only [List.length_cons]; omega, hih.2.1, hih.2.2.1, hih.2.2.2.1, ?_, ?_⟩
          · have ht := hih.2.2.2.2.1
            rw [hmul_succ]; omega
          · have hs := hih.2.2.2.2.2
            exact max_le (max_le (by rw [← h80Cs]; omega) (by rw [← h80Cs]; omega)) hs
        · have hih := ih P true (k / P) Bk Bv hrest htag
          have hst'_l := hst_len_any true (k / P) htag
          dsimp only at hih ⊢
          rw [hW_eq] at hih
          simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
            stage1PackTagStep, Bool.not_true, Bool.false_eq_true, heq, ↓reduceIte,
            List.length_append, List.length_singleton] at hih ⊢
          have h1 := hih.1
          refine ⟨by simp only [List.length_cons]; omega, ?_, hih.2.2.1, hih.2.2.2.1, ?_, ?_⟩
          · intro t ht; rcases List.mem_append.mp ht with h1 | h2
            · exact hih.2.1 t h1
            · rw [List.mem_singleton.mp h2]; exact htag
          · have ht := hih.2.2.2.2.1
            rw [hmul_succ]; omega
          · have hs := hih.2.2.2.2.2
            exact max_le (max_le (by rw [← h80Cs]; omega) (by rw [← h80Cs]; omega)) hs
  refine ⟨20000 * Cs + 40000, fun P kv Bk Bv hkv => ?_⟩
  set W := (natEnc P).length + Bk + Bv + 1
  set KW := (kv.length + 1) * W
  set KW2 := (kv.length + 1) * W ^ 2
  have hW_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
      _ = W ^ 2 := (sq W).symm
  have hmul_W : KW ≤ KW2 := Nat.mul_le_mul_left _ hW_sq
  have hmul_kW : kv.length * W ≤ KW := Nat.mul_le_mul_right W (by omega)
  have hmul_kW2 : kv.length * W ^ 2 ≤ KW2 := Nat.mul_le_mul_right _ (by omega)
  have hmul_1W : W ≤ KW := Nat.le_mul_of_pos_left W (by omega)
  have h1_mul : 1 ≤ KW := Nat.mul_pos (by omega) hW_pos
  have hinv := hscan_inv kv P false 0 Bk Bv hkv (by simp [natEnc_length])
  dsimp only at hinv
  set scanRes := PrimeCounting.listScanRev stage1PackTagStep (P, (false, 0)) kv
  have htags_len : (stage1PackTags P kv).length ≤ kv.length := by
    unfold stage1PackTags; rw [List.length_reverse]; exact hinv.1
  have htags_el : ∀ t ∈ stage1PackTags P kv, (natEnc t).length ≤ Bk := by
    intro t ht; unfold stage1PackTags at ht; rw [List.mem_reverse] at ht; exact hinv.2.1 t ht
  have htags_l : (listBitEnc natEnc (stage1PackTags P kv)).length ≤ (stage1PackTags P kv).length * (2 * Bk + 2) :=
    listBitEnc_length_le_uniform natEnc Bk (stage1PackTags P kv) htags_el
  have hkv_l : (listBitEnc nat2Enc kv).length ≤ 6 * KW := by
    have h1 := listBitEnc_length_le_uniform nat2Enc (2 * Bk + Bv + 2) kv
      (fun p hp => by obtain ⟨h1, h2⟩ := hkv p hp; dsimp only [nat2Enc]; rw [pairBitEnc_length]; omega)
    have h2 : kv.length * (2 * (2 * Bk + Bv + 2) + 2) ≤ 6 * (kv.length * W) := by
      calc kv.length * (2 * (2 * Bk + Bv + 2) + 2)
          ≤ kv.length * (6 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (kv.length * W) := by ring
    omega
  have hout_l : (listBitEnc natEnc scanRes.2).length ≤ 2 * KW := by
    have h1 := listBitEnc_length_le_uniform natEnc Bk scanRes.2 hinv.2.1
    have h2 : scanRes.2.length * (2 * Bk + 2) ≤ 2 * (kv.length * W) := by
      calc scanRes.2.length * (2 * Bk + 2)
          ≤ kv.length * (2 * W) := Nat.mul_le_mul hinv.1 (by omega)
        _ = 2 * (kv.length * W) := by ring
    omega
  have hinit_l : (packTagStEnc (P, (false, 0))).length ≤ 6 * W := by
    dsimp only [packTagStEnc]; simp only [pairBitEnc_length]
    have h0 : (natEnc 0).length = 0 := by simp [natEnc_length]
    have hb : (boolBitEnc false).length = 1 := rfl; omega
  have hst_l : (packTagStEnc scanRes.1).length ≤ 6 * W := by
    dsimp only [packTagStEnc]; simp only [pairBitEnc_length]
    have h1 := hinv.2.2.1; have h2 := hinv.2.2.2.1; have hb : (boolBitEnc scanRes.1.2.1).length = 1 := rfl
    rw [h1]; omega
  have hin_l : (pairBitEnc natEnc (listBitEnc nat2Enc) (P, kv)).length ≤ 10 * KW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hscan_t : (tmListScanStream tmStage1PackTagStep).timeOf ((P, (false, 0)), kv) ≤
      (1600 * Cs + 2400) * KW2 := by
    have ht := tmListScanStream_timeOf_le tmStage1PackTagStep ((P, (false, 0)), kv)
    dsimp only at ht; dsimp only [scanRes] at hst_l hout_l
    have h1 : PrimeCounting.listScanTime packTagStEnc nat2Enc natEnc stage1PackTagStep tmStage1PackTagStep.timeOf
        (P, (false, 0)) kv ≤ (700 * Cs + 600) * KW2 :=
      le_trans hinv.2.2.2.2.1 (Nat.mul_le_mul_left _ hmul_kW2)
    have hle : (700 * Cs + 600) * KW2 + 1000 * KW2 ≤ (1600 * Cs + 2400) * KW2 := by
      have : (700 * Cs + 600) * KW2 + 1000 * KW2 = (700 * Cs + 1600) * KW2 := by ring
      rw [this]; exact Nat.mul_le_mul_right KW2 (by omega)
    omega
  have hscan_s : (tmListScanStream tmStage1PackTagStep).spaceOf ((P, (false, 0)), kv) ≤
      (200 * Cs + 1200) * KW := by
    have hs := tmListScanStream_spaceOf_le tmStage1PackTagStep ((P, (false, 0)), kv)
    dsimp only at hs; dsimp only [scanRes] at hst_l hout_l
    have h1 : PrimeCounting.listScanSpace packTagStEnc nat2Enc natEnc stage1PackTagStep tmStage1PackTagStep.spaceOf
        (P, (false, 0)) kv ≤ (80 * Cs + 600) * KW :=
      le_trans hinv.2.2.2.2.2 (Nat.mul_le_mul_left _ hmul_1W)
    have hle : (80 * Cs + 600) * KW + 400 * KW ≤ (200 * Cs + 1200) * KW := by
      have : (80 * Cs + 600) * KW + 400 * KW = (80 * Cs + 1000) * KW := by ring
      rw [this]; exact Nat.mul_le_mul_right KW (by omega)
    omega
  set inEnc := pairBitEnc natEnc (listBitEnc nat2Enc)
  have hin_l_raw : (pairBitEnc natEnc (listBitEnc nat2Enc) (P, kv)).length ≤ 10 * KW := hin_l
  set mP := TM2Spec.fst natEnc (listBitEnc nat2Enc)
  set mKv := TM2Spec.snd natEnc (listBitEnc nat2Enc)
  set mInitSt := TM2Spec.pair mP (TM2Spec.const inEnc (pairBitEnc boolBitEnc natEnc) (false, 0))
  set mPair := TM2Spec.pair mInitSt mKv
  set mScan := TM2Spec.comp mPair (tmListScanStream tmStage1PackTagStep)
  set mSnd := TM2Spec.comp mScan (TM2Spec.snd packTagStEnc (listBitEnc natEnc))
  have hc0_l : (pairBitEnc boolBitEnc natEnc (false, 0)).length = 4 := by
    simp [pairBitEnc_length, boolBitEnc, natEnc_length]
  have hpair_o : (pairBitEnc packTagStEnc (listBitEnc nat2Enc) ((P, (false, 0)), kv)).length ≤ 24 * KW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hscan_o : (pairBitEnc packTagStEnc (listBitEnc natEnc) scanRes).length ≤ 24 * KW := by
    rw [pairBitEnc_length]; omega
  have hmInit_t : mInitSt.timeOf (P, kv) ≤ 300 * KW := by
    dsimp only [mInitSt, mP]; rw [tm2Spec_pair_timeOf, tm2Spec_fst_timeOf, tm2Spec_const_timeOf]; dsimp only; omega
  have hmInit_s : mInitSt.spaceOf (P, kv) ≤ 100 * KW := by
    dsimp only [mInitSt]
    have h := tm2Spec_pair_spaceOf_le mP (TM2Spec.const inEnc (pairBitEnc boolBitEnc natEnc) (false, 0)) (P, kv)
    rw [tm2Spec_fst_spaceOf, tm2Spec_const_spaceOf] at h; dsimp only at h; omega
  have hmPair_t : mPair.timeOf (P, kv) ≤ 900 * KW := by
    dsimp only [mPair, mKv]; rw [tm2Spec_pair_timeOf, tm2Spec_snd_timeOf]; dsimp only
    have hpe : (pairBitEnc natEnc (pairBitEnc boolBitEnc natEnc) (P, (false, 0))).length ≤ 6 * W := hinit_l
    omega
  have hmPair_s : mPair.spaceOf (P, kv) ≤ 300 * KW := by
    dsimp only [mPair]
    have h := tm2Spec_pair_spaceOf_le mInitSt mKv (P, kv)
    rw [tm2Spec_snd_spaceOf] at h; dsimp only at h
    have hpe : (pairBitEnc natEnc (pairBitEnc boolBitEnc natEnc) (P, (false, 0))).length ≤ 6 * W := hinit_l
    omega
  have hmScan_t : mScan.timeOf (P, kv) ≤ (3200 * Cs + 7200) * KW2 := by
    dsimp only [mScan]; rw [tm2Spec_comp_timeOf]; dsimp only
    dsimp only [scanRes, packTagStEnc] at hpair_o hscan_o
    have hle : 2 * (900 * KW2) + 2 * ((1600 * Cs + 2400) * KW2) + 600 * KW2 = (3200 * Cs + 7200) * KW2 := by ring
    omega
  have hmScan_s : mScan.spaceOf (P, kv) ≤ (200 * Cs + 1700) * KW := by
    dsimp only [mScan]
    have h := tm2Spec_comp_spaceOf_le mPair (tmListScanStream tmStage1PackTagStep) (P, kv)
    dsimp only at h; dsimp only [scanRes, packTagStEnc] at hpair_o hscan_o
    have hle : 300 * KW + (200 * Cs + 1200) * KW + 200 * KW = (200 * Cs + 1700) * KW := by ring
    omega
  have hmSnd_t : mSnd.timeOf (P, kv) ≤ (6400 * Cs + 15000) * KW2 := by
    dsimp only [mSnd]; rw [tm2Spec_comp_timeOf, tm2Spec_snd_timeOf]; dsimp only
    dsimp only [scanRes, packTagStEnc] at hscan_o; dsimp only [scanRes] at hst_l hout_l
    have hle : 2 * ((3200 * Cs + 7200) * KW2) + 600 * KW2 = (6400 * Cs + 15000) * KW2 := by ring
    omega
  have hmSnd_s : mSnd.spaceOf (P, kv) ≤ (200 * Cs + 2000) * KW := by
    dsimp only [mSnd]
    have h := tm2Spec_comp_spaceOf_le mScan (TM2Spec.snd packTagStEnc (listBitEnc natEnc)) (P, kv)
    rw [tm2Spec_snd_spaceOf] at h; dsimp only at h
    dsimp only [scanRes, packTagStEnc] at hscan_o; dsimp only [scanRes] at hst_l hout_l
    have hle : (200 * Cs + 1700) * KW + 300 * KW = (200 * Cs + 2000) * KW := by ring
    omega
  have hrev_t := tmListReverse_timeOf_le natEnc scanRes.2
  have hrev_s := tmListReverse_spaceOf_le natEnc scanRes.2
  have hrev_o : (listBitEnc natEnc scanRes.2.reverse).length ≤ 2 * KW := by
    rw [listBitEnc_reverse_len]; exact hout_l
  refine ⟨?_, ?_, htags_len, htags_el, htags_l⟩
  · unfold tmStage1PackTags
    change (TM2Spec.comp mSnd (tmListReverse natEnc)).timeOf (P, kv) ≤ (20000 * Cs + 40000) * KW2
    rw [tm2Spec_comp_timeOf]; dsimp only; dsimp only [scanRes] at hrev_t hout_l hrev_o
    have hle : 2 * ((6400 * Cs + 15000) * KW2) + 400 * KW2 ≤ (20000 * Cs + 40000) * KW2 := by
      have : 2 * ((6400 * Cs + 15000) * KW2) + 400 * KW2 = (12800 * Cs + 30400) * KW2 := by ring
      rw [this]; exact Nat.mul_le_mul_right KW2 (by clear * -; omega)
    omega
  · unfold tmStage1PackTags
    change (TM2Spec.comp mSnd (tmListReverse natEnc)).spaceOf (P, kv) ≤ (20000 * Cs + 40000) * KW
    have h := tm2Spec_comp_spaceOf_le mSnd (tmListReverse natEnc) (P, kv)
    dsimp only at h; dsimp only [scanRes] at h hrev_s hout_l hrev_o
    have hle : (200 * Cs + 2000) * KW + 400 * KW ≤ (20000 * Cs + 40000) * KW := by
      have : (200 * Cs + 2000) * KW + 400 * KW = (200 * Cs + 2400) * KW := by ring
      rw [this]; exact Nat.mul_le_mul_right KW (by clear * -; omega)
    omega

private lemma hasTSO_tmStage1PackFlatStep :
    HasTSO
      (fun q =>
        let S := (pairBitEnc packFlatStEnc nat2Enc q).length + 1
        let G := (stage1PackFlatStep q).1.length
        S ^ 2 + G * S)
      (fun q =>
        let S := (pairBitEnc packFlatStEnc nat2Enc q).length + 1
        let G := (stage1PackFlatStep q).1.length
        G * S)
      (fun q =>
        let S := (pairBitEnc packFlatStEnc nat2Enc q).length + 1
        let G := (stage1PackFlatStep q).1.length
        S + G)
      tmStage1PackFlatStep := by
  let inEnc := pairBitEnc packFlatStEnc nat2Enc
  let Sf : PackFlatSt × (ℕ × ℕ) → ℕ := fun q => (inEnc q).length + 1
  let Gf : PackFlatSt × (ℕ × ℕ) → ℕ := fun q => (stage1PackFlatStep q).1.length
  let Tf : PackFlatSt × (ℕ × ℕ) → ℕ := fun q => Sf q ^ 2 + Gf q * Sf q
  let Spf : PackFlatSt × (ℕ × ℕ) → ℕ := fun q => Gf q * Sf q
  let Of : PackFlatSt × (ℕ × ℕ) → ℕ := fun q => Sf q + Gf q
  have hS_pos : ∀ q, 1 ≤ Sf q := fun _ => by dsimp only [Sf]; omega
  have hG_pos : ∀ q, 1 ≤ Gf q := fun q => by
    rcases q with ⟨⟨P, ⟨has, ⟨ct, nk⟩⟩⟩, ⟨k, v⟩⟩
    dsimp only [Gf, stage1PackFlatStep]
    cases has
    · simp
    · by_cases h : k / P = ct <;> simp [h]
  have hS_Sp : ∀ q, Sf q ≤ Spf q := fun q => by
    dsimp only [Spf]; exact Nat.le_mul_of_pos_left _ (hG_pos q)
  have hS_sq : ∀ q, Sf q ≤ Sf q ^ 2 := fun q => by
    have h1 := hS_pos q
    calc Sf q = Sf q * 1 := (Nat.mul_one _).symm
      _ ≤ Sf q * Sf q := Nat.mul_le_mul_left _ h1
      _ = Sf q ^ 2 := (sq _).symm
  have hparts : ∀ q : PackFlatSt × (ℕ × ℕ),
      (natEnc q.1.1).length + (natEnc q.1.2.2.1).length + (natEnc q.1.2.2.2).length +
      (natEnc q.2.1).length + (natEnc q.2.2).length ≤ Sf q := by
    intro ⟨⟨P, ⟨has, ⟨ct, nk⟩⟩⟩, ⟨k, v⟩⟩
    dsimp only [Sf, inEnc, packFlatStEnc, nat2Enc]
    simp only [pairBitEnc_length]; omega
  have hSt := hasTSO_fst packFlatStEnc nat2Enc
  have hRec := hasTSO_snd packFlatStEnc nat2Enc
  have hP0 := isLinM_comp hSt (hasTSO_fst natEnc (pairBitEnc boolBitEnc nat2Enc))
  have hRest := isLinM_comp hSt (hasTSO_snd natEnc (pairBitEnc boolBitEnc nat2Enc))
  have hHas0 := isLinM_comp hRest (hasTSO_fst boolBitEnc nat2Enc)
  have hTN := isLinM_comp hRest (hasTSO_snd boolBitEnc nat2Enc)
  have hCurTag0 := isLinM_comp hTN (hasTSO_fst natEnc natEnc)
  have hNextK0 := isLinM_comp hTN (hasTSO_snd natEnc natEnc)
  have hKey0 := isLinM_comp hRec (hasTSO_fst natEnc natEnc)
  have hVal0 := isLinM_comp hRec (hasTSO_snd natEnc natEnc)
  have hlift : ∀ {β} {eb : β → List Bool} {f : PackFlatSt × (ℕ × ℕ) → β} {m : TM2Spec inEnc eb f},
      IsLinM m → HasTSO Tf Spf Sf m := by
    intro β eb f m hm
    dsimp only [IsLinM] at hm
    exact hasTSOOn_mono 1 (fun _ _ => trivial)
      (fun q _ => by have := hS_sq q; dsimp only [Tf, Sf] at *; omega)
      (fun q _ => by have := hS_Sp q; dsimp only [Spf, Sf] at *; omega)
      (fun q _ => by dsimp only [Sf]; omega) hm
  have hDM_0 := hasTSOOn_comp (P := fun _ => True) (fun _ _ => trivial)
    (hasTSOOn_pair hKey0 hP0) hasTSO_tmNatDivMod
  have hDM : HasTSO Tf Spf Sf _ := hasTSOOn_mono 60 (fun _ _ => trivial)
    (fun q _ => by
      have hsq := hS_sq q; have h1 := hS_pos q; have hp := hparts q
      have hsq2 : ((natEnc q.2.1).length + (natEnc q.1.1).length + 1) ^ 2 ≤ 4 * Sf q ^ 2 := by
        calc ((natEnc q.2.1).length + (natEnc q.1.1).length + 1) ^ 2
            ≤ (2 * Sf q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 4 * Sf q ^ 2 := by ring
      dsimp only [inEnc, Sf, Tf] at *; omega)
    (fun q _ => by have hp := hparts q; have h1 := hS_pos q; have hs := hS_Sp q; dsimp only [inEnc, Sf, Spf] at *; omega)
    (fun q _ => by have hp := hparts q; have h1 := hS_pos q; dsimp only [Sf] at *; omega) hDM_0
  have hProjDM : ∀ {f : ℕ × ℕ → ℕ} {m : TM2Spec nat2Enc natEnc f},
      IsLinM m → HasTSO Tf Spf Sf (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd packFlatStEnc nat2Enc) (TM2Spec.fst natEnc natEnc))
        (TM2Spec.comp (TM2Spec.fst packFlatStEnc nat2Enc) (TM2Spec.fst natEnc (pairBitEnc boolBitEnc nat2Enc)))) tmNatDivMod) m) := by
    intro f m hm
    have hc := hasTSOOn_comp (fun _ _ => trivial) hDM hm
    refine hasTSOOn_mono 40 (fun _ _ => trivial) ?_ ?_ ?_ hc <;>
    · intro q _
      have hsq := hS_sq q; have hp := hparts q; have hs := hS_Sp q; have h1 := hS_pos q
      have hd := natEnc_length_div_le q.2.1 q.1.1
      have hmod : (natEnc (q.2.1 % q.1.1)).length ≤ (natEnc q.2.1).length := natEnc_length_mono (Nat.mod_le _ _)
      have hpe := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1, q.2.1 % q.1.1)
      dsimp only [inEnc, Sf, Tf, Spf, nat2Enc] at hsq hp hs h1 hpe ⊢; omega
  have hTag := hProjDM (hasTSO_fst natEnc natEnc)
  have hK := hProjDM (hasTSO_snd natEnc natEnc)
  have hConstNat : ∀ c : ℕ, (natEnc c).length ≤ 1 → HasTSO Tf Spf Sf (TM2Spec.const inEnc natEnc c) := fun c hc =>
    hasTSOOn_mono 4 (fun _ _ => trivial)
      (fun q _ => by have := hS_sq q; dsimp only [inEnc, Sf, Tf] at *; omega)
      (fun q _ => by have := hS_Sp q; dsimp only [inEnc, Sf, Spf] at *; omega)
      (fun q _ => by have := hS_pos q; dsimp only [Sf] at *; omega)
      (hasTSO_const inEnc natEnc c)
  have hBinLin : ∀ {f1 f2 : PackFlatSt × (ℕ × ℕ) → ℕ} {g : ℕ × ℕ → ℕ}
      {m1 : TM2Spec inEnc natEnc f1} {m2 : TM2Spec inEnc natEnc f2} {mg : TM2Spec nat2Enc natEnc g},
      HasTSO Tf Spf Sf m1 → HasTSO Tf Spf Sf m2 → IsLinM mg →
      (∀ q, (natEnc (f1 q)).length + (natEnc (f2 q)).length ≤ 3 * Sf q) →
      HasTSO Tf Spf Sf (TM2Spec.comp (TM2Spec.pair m1 m2) mg) := by
    intro f1 f2 g m1 m2 mg h1 h2 hmg hlen
    have hc := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair h1 h2) hmg
    refine hasTSOOn_mono 40 (fun _ _ => trivial) ?_ ?_ ?_ hc <;>
    · intro q _; have hsq := hS_sq q; have hs := hS_Sp q; have hpos := hS_pos q; have hl := hlen q
      have hpe := pairBitEnc_length natEnc natEnc (f1 q, f2 q)
      dsimp only [inEnc, Sf, Tf, Spf, nat2Enc] at hsq hs hpos hl hpe ⊢; omega
  have hK1 := hBinLin hK (hConstNat 1 (by simp [natEnc_length])) hasTSO_tmNatAdd (fun q => by
    have hp := hparts q; have hm : (natEnc (q.2.1 % q.1.1)).length ≤ (natEnc q.2.1).length := natEnc_length_mono (Nat.mod_le _ _)
    have h1 : (natEnc 1).length = 1 := (by simp [natEnc_length])
    dsimp only [Sf] at *; omega)
  have hEq_0 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hTag (hlift hCurTag0)) hasTSO_tmNatEq
  have hEq : HasTSO Tf Spf Sf _ := hasTSOOn_mono 40 (fun _ _ => trivial)
    (fun q _ => by
      have hsq := hS_sq q; have hp := hparts q; have h1 := hS_pos q; have hd := natEnc_length_div_le q.2.1 q.1.1
      have hpe := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1, q.1.2.2.1)
      dsimp only [inEnc, Sf, Tf, nat2Enc] at hsq hp h1 hpe ⊢; omega)
    (fun q _ => by
      have hs := hS_Sp q; have hp := hparts q; have h1 := hS_pos q; have hd := natEnc_length_div_le q.2.1 q.1.1
      have hpe := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1, q.1.2.2.1)
      dsimp only [inEnc, Sf, Spf, nat2Enc] at hs hp h1 hpe ⊢; omega)
    (fun q _ => by
      have hp := hparts q; have h1 := hS_pos q; have hd := natEnc_length_div_le q.2.1 q.1.1
      have hpe := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1, q.1.2.2.1)
      dsimp only [Sf, nat2Enc] at hp h1 hpe ⊢; omega) hEq_0
  have hGapSame := hBinLin hK (hlift hNextK0) hasTSO_tmNatSub (fun q => by
    have hp := hparts q; have hm : (natEnc (q.2.1 % q.1.1)).length ≤ (natEnc q.2.1).length := natEnc_length_mono (Nat.mod_le _ _)
    dsimp only [Sf] at *; omega)
  have hPSub := hBinLin (hlift hP0) (hlift hNextK0) hasTSO_tmNatSub (fun q => by have hp := hparts q; omega)
  have hGapDiff := hBinLin hPSub hK hasTSO_tmNatAdd (fun q => by
    have hp := hparts q
    have hs : (natEnc (q.1.1 - q.1.2.2.2)).length ≤ (natEnc q.1.1).length := natEnc_length_mono (Nat.sub_le _ _)
    have hm : (natEnc (q.2.1 % q.1.1)).length ≤ (natEnc q.2.1).length := natEnc_length_mono (Nat.mod_le _ _)
    dsimp only; omega)
  have hCondS : ∀ {β} {eb : β → List Bool} {p : PackFlatSt × (ℕ × ℕ) → Bool}
      {f g : PackFlatSt × (ℕ × ℕ) → β}
      {mp : TM2Spec inEnc boolBitEnc p} {mt : TM2Spec inEnc eb f} {mf : TM2Spec inEnc eb g},
      HasTSO Tf Spf Sf mp → HasTSO Tf Spf Sf mt → HasTSO Tf Spf Sf mf →
      HasTSO Tf Spf Sf (TM2Spec.cond mp mt mf) := by
    intro β eb p f g mp mt mf hp ht hf
    exact hasTSOOn_mono 10 (fun _ _ => trivial)
      (fun q _ => by have := hS_sq q; cases p q <;> simp <;> dsimp only [inEnc, Sf, Tf] at * <;> omega)
      (fun q _ => by have := hS_Sp q; cases p q <;> simp <;> dsimp only [inEnc, Sf, Spf] at * <;> omega)
      (fun q _ => by cases p q <;> simp <;> omega)
      (hasTSOOn_cond hp ⟨ht.choose, fun q _ => ht.choose_spec q trivial⟩ ⟨hf.choose, fun q _ => hf.choose_spec q trivial⟩)
  have hGap := hCondS (hlift hHas0) (hCondS hEq hGapSame hGapDiff) hK
  -- Replicate `gap` zeros: note `gap + 1 = Gf q`!
  have hgap_eq : ∀ q : PackFlatSt × (ℕ × ℕ),
      (if q.1.2.1 = true then
        if decide (q.2.1 / q.1.1 = q.1.2.2.1) = true then q.2.1 % q.1.1 - q.1.2.2.2
        else q.1.1 - q.1.2.2.2 + q.2.1 % q.1.1
      else q.2.1 % q.1.1) + 1 = Gf q := by
    intro ⟨⟨P, ⟨has, ⟨ct, nk⟩⟩⟩, ⟨k, v⟩⟩
    dsimp only [Gf, stage1PackFlatStep]
    cases has
    · simp
    · by_cases h : k / P = ct <;> simp [h]
  have hgap_len : ∀ q : PackFlatSt × (ℕ × ℕ),
      (natEnc (if q.1.2.1 = true then
        if decide (q.2.1 / q.1.1 = q.1.2.2.1) = true then q.2.1 % q.1.1 - q.1.2.2.2
        else q.1.1 - q.1.2.2.2 + q.2.1 % q.1.1
      else q.2.1 % q.1.1)).length ≤ 2 * Sf q := by
    intro ⟨⟨P, ⟨has, ⟨ct, nk⟩⟩⟩, ⟨k, v⟩⟩
    have hp := hparts ((P, (has, (ct, nk))), (k, v))
    have h1 := hS_pos ((P, (has, (ct, nk))), (k, v))
    dsimp only at hp
    have hm : (natEnc (k % P)).length ≤ (natEnc k).length := natEnc_length_mono (Nat.mod_le _ _)
    have hs1 : (natEnc (k % P - nk)).length ≤ (natEnc (k % P)).length := natEnc_length_mono (Nat.sub_le _ _)
    have hs2 : (natEnc (P - nk)).length ≤ (natEnc P).length := natEnc_length_mono (Nat.sub_le _ _)
    have ha := natEnc_length_add_le (P - nk) (k % P)
    cases has
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · cases decide (k / P = ct) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hZeros_0 := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair hGap (hConstNat 0 (by simp [natEnc_length]))) (hasTSO_tmReplicate natEnc)
  have hZeros : HasTSO Tf Spf Of _ := hasTSOOn_mono 40 (fun _ _ => trivial)
    (fun q _ => by
      have hsq := hS_sq q; have hg := hgap_eq q; have hgl := hgap_len q; have h1 := hS_pos q
      have h0e : (natEnc 0).length = 0 := by simp [natEnc_length]
      have hmul : Gf q * (2 * Sf q + 1) ≤ 3 * (Gf q * Sf q) := by
        calc Gf q * (2 * Sf q + 1) ≤ Gf q * (3 * Sf q) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * (Gf q * Sf q) := by ring
      dsimp only
      rw [hg]
      have h2 : Gf q * ((natEnc (if q.1.2.1 = true then if decide (q.2.1 / q.1.1 = q.1.2.2.1) = true then q.2.1 % q.1.1 - q.1.2.2.2 else q.1.1 - q.1.2.2.2 + q.2.1 % q.1.1 else q.2.1 % q.1.1)).length + (natEnc 0).length + 1) ≤ 3 * (Gf q * Sf q) := by
        rw [h0e]; calc Gf q * (_ + 0 + 1) ≤ Gf q * (2 * Sf q + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 3 * (Gf q * Sf q) := hmul
      have h3 : Gf q * ((natEnc 0).length + 1) = Gf q := by rw [h0e]; ring
      have h4 : Gf q ≤ Gf q * Sf q := Nat.le_mul_of_pos_right _ h1
      dsimp only [inEnc, Sf, Tf, Of] at hsq h1 h2 h3 h4 ⊢; omega)
    (fun q _ => by
      have hs := hS_Sp q; have hg := hgap_eq q; have hgl := hgap_len q; have h1 := hS_pos q
      have h0e : (natEnc 0).length = 0 := by simp [natEnc_length]
      dsimp only
      rw [hg]
      have h2 : Gf q * ((natEnc (if q.1.2.1 = true then if decide (q.2.1 / q.1.1 = q.1.2.2.1) = true then q.2.1 % q.1.1 - q.1.2.2.2 else q.1.1 - q.1.2.2.2 + q.2.1 % q.1.1 else q.2.1 % q.1.1)).length + (natEnc 0).length + 1) ≤ 3 * (Gf q * Sf q) := by
        rw [h0e]; calc Gf q * (_ + 0 + 1) ≤ Gf q * (3 * Sf q) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * (Gf q * Sf q) := by ring
      have h3 : Gf q * ((natEnc 0).length + 1) = Gf q := by rw [h0e]; ring
      have h4 : Gf q ≤ Gf q * Sf q := Nat.le_mul_of_pos_right _ h1
      dsimp only [inEnc, Sf, Spf] at hs h1 h2 h3 h4 ⊢; omega)
    (fun q _ => by
      have hg := hgap_eq q; have h0e : (natEnc 0).length = 0 := by simp [natEnc_length]
      dsimp only [Of]; rw [hg, h0e]; ring_nf; omega) hZeros_0
  have hVal0_O : HasTSO Tf Spf Of _ := hasTSOOn_mono 1 (fun _ _ => trivial)
    (fun q _ => by dsimp only [Tf]; omega) (fun q _ => by dsimp only [Spf]; omega)
    (fun q _ => by dsimp only [Of]; omega) (hlift hVal0)
  have hEmit_0 := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair hVal0_O hZeros) (hasTSO_tmListCons natEnc)
  have hEmit : HasTSO Tf Spf Of _ := hasTSOOn_mono 40 (fun _ _ => trivial)
    (fun q _ => by
      have hsq := hS_sq q; have hp := hparts q; have hg := hgap_eq q; have h1 := hS_pos q
      set g := if q.1.2.1 = true then if decide (q.2.1 / q.1.1 = q.1.2.2.1) = true then q.2.1 % q.1.1 - q.1.2.2.2 else q.1.1 - q.1.2.2.2 + q.2.1 % q.1.1 else q.2.1 % q.1.1
      have hrep_l : (listBitEnc natEnc (List.replicate g 0)).length ≤ 2 * Gf q := by
        have h1' := listBitEnc_length_le_uniform natEnc 0 (List.replicate g 0)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp [natEnc_length])
        rw [List.length_replicate] at h1'; omega
      have h4 : Gf q ≤ Gf q * Sf q := Nat.le_mul_of_pos_right _ h1
      have hpe := pairBitEnc_length natEnc (listBitEnc natEnc) (q.2.2, List.replicate g 0)
      dsimp only [inEnc, Sf, Tf, Of] at hsq hp h1 hrep_l h4 hpe ⊢; omega)
    (fun q _ => by
      have hs := hS_Sp q; have hp := hparts q; have hg := hgap_eq q; have h1 := hS_pos q
      set g := if q.1.2.1 = true then if decide (q.2.1 / q.1.1 = q.1.2.2.1) = true then q.2.1 % q.1.1 - q.1.2.2.2 else q.1.1 - q.1.2.2.2 + q.2.1 % q.1.1 else q.2.1 % q.1.1
      have hrep_l : (listBitEnc natEnc (List.replicate g 0)).length ≤ 2 * Gf q := by
        have h1' := listBitEnc_length_le_uniform natEnc 0 (List.replicate g 0)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp [natEnc_length])
        rw [List.length_replicate] at h1'; omega
      have h4 : Gf q ≤ Gf q * Sf q := Nat.le_mul_of_pos_right _ h1
      have hpe := pairBitEnc_length natEnc (listBitEnc natEnc) (q.2.2, List.replicate g 0)
      dsimp only [inEnc, Sf, Spf, Of] at hs hp h1 hrep_l h4 hpe ⊢; omega)
    (fun q _ => by
      have hp := hparts q; have hg := hgap_eq q; have h1 := hS_pos q
      set g := if q.1.2.1 = true then if decide (q.2.1 / q.1.1 = q.1.2.2.1) = true then q.2.1 % q.1.1 - q.1.2.2.2 else q.1.1 - q.1.2.2.2 + q.2.1 % q.1.1 else q.2.1 % q.1.1
      have hrep_l : (listBitEnc natEnc (List.replicate g 0)).length ≤ 2 * Gf q := by
        have h1' := listBitEnc_length_le_uniform natEnc 0 (List.replicate g 0)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp [natEnc_length])
        rw [List.length_replicate] at h1'; omega
      have hpe := pairBitEnc_length natEnc (listBitEnc natEnc) (q.2.2, List.replicate g 0)
      dsimp only [Of] at hp h1 hrep_l hpe ⊢; omega) hEmit_0
  have hTrue : HasTSO Tf Spf Sf (TM2Spec.const inEnc boolBitEnc true) :=
    hasTSOOn_mono 4 (fun _ _ => trivial)
      (fun q _ => by have := hS_sq q; have : (boolBitEnc true).length = 1 := rfl; dsimp only [inEnc, Sf, Tf] at *; omega)
      (fun q _ => by have := hS_Sp q; have : (boolBitEnc true).length = 1 := rfl; dsimp only [inEnc, Sf, Spf] at *; omega)
      (fun q _ => by have := hS_pos q; have : (boolBitEnc true).length = 1 := rfl; dsimp only [Sf] at *; omega)
      (hasTSO_const inEnc boolBitEnc true)
  have hNewTag := hCondS (hlift hHas0) (hCondS hEq (hlift hCurTag0) hTag) hTag
  have hPairS : ∀ {β γ} {eb : β → List Bool} {ec : γ → List Bool}
      {f : PackFlatSt × (ℕ × ℕ) → β} {g : PackFlatSt × (ℕ × ℕ) → γ}
      {m1 : TM2Spec inEnc eb f} {m2 : TM2Spec inEnc ec g},
      HasTSO Tf Spf Sf m1 → HasTSO Tf Spf Sf m2 → HasTSO Tf Spf Sf (TM2Spec.pair m1 m2) := fun h1 h2 =>
    hasTSOOn_mono 10 (fun _ _ => trivial)
      (fun q _ => by have := hS_sq q; dsimp only [inEnc, Sf, Tf] at *; omega)
      (fun q _ => by have := hS_Sp q; dsimp only [inEnc, Sf, Spf] at *; omega)
      (fun q _ => by have := hS_pos q; omega) (hasTSOOn_pair h1 h2)
  have hNewSt := hPairS (hlift hP0) (hPairS hTrue (hPairS hNewTag hK1))
  have hNewSt_O : HasTSO Tf Spf Of _ := hasTSOOn_mono 1 (fun _ _ => trivial)
    (fun q _ => by dsimp only [Tf]; omega) (fun q _ => by dsimp only [Spf]; omega)
    (fun q _ => by dsimp only [Of]; omega) hNewSt
  have hAll_0 := hasTSOOn_pair hEmit hNewSt_O
  have hAll : HasTSO
      (fun q => let S := (pairBitEnc packFlatStEnc nat2Enc q).length + 1; let G := (stage1PackFlatStep q).1.length; S ^ 2 + G * S)
      (fun q => let S := (pairBitEnc packFlatStEnc nat2Enc q).length + 1; let G := (stage1PackFlatStep q).1.length; G * S)
      (fun q => let S := (pairBitEnc packFlatStEnc nat2Enc q).length + 1; let G := (stage1PackFlatStep q).1.length; S + G)
      _ := hasTSOOn_mono 10 (fun _ _ => trivial)
    (fun q _ => by have := hS_sq q; have := hS_pos q; have : Gf q ≤ Gf q * Sf q := Nat.le_mul_of_pos_right _ (hS_pos q); dsimp only [inEnc, Sf, Tf, Of, Gf] at *; omega)
    (fun q _ => by have := hS_Sp q; have : Gf q ≤ Gf q * Sf q := Nat.le_mul_of_pos_right _ (hS_pos q); dsimp only [inEnc, Sf, Spf, Of, Gf] at *; omega)
    (fun q _ => by have := hS_pos q; dsimp only [inEnc, Sf, Of, Gf] at *; omega) hAll_0
  clear hS_pos hG_pos hS_Sp hS_sq hparts hSt hRec hP0 hRest hHas0 hTN hCurTag0 hNextK0 hKey0 hVal0
    hlift hDM_0 hDM hProjDM hTag hK hConstNat hBinLin hK1 hEq_0 hEq hGapSame hPSub hGapDiff hCondS
    hGap hgap_eq hgap_len hZeros_0 hZeros hVal0_O hEmit_0 hEmit hTrue hNewTag hPairS hNewSt hNewSt_O hAll_0
  unfold tmStage1PackFlatStep
  exact hasTSOOn_congr _ (fun q => by
    rcases q with ⟨⟨P, ⟨has, ⟨ct, nk⟩⟩⟩, ⟨k, v⟩⟩
    dsimp only [stage1PackFlatStep]
    cases has
    · simp
    · by_cases h : k / P = ct <;> simp [h]) hAll

/-- Complexity and output bounds for `tmStage1PackFlat`:
total time `O((|kv| + 1) * W^2 + (r * P + 1) * W)` and working space `O((r * P + |kv| + 1) * W)`,
where `r * P = (stage1PackFlat P kv).length`! -/
lemma tmStage1PackFlat_bounds :
    ∃ C : ℕ, ∀ (P : ℕ) (kv : List (ℕ × ℕ)) (Bk Bv : ℕ),
      (∀ p ∈ kv, (natEnc p.1).length ≤ Bk ∧ (natEnc p.2).length ≤ Bv) →
      let W := (natEnc P).length + Bk + Bv + 1
      let Lout := (stage1PackFlat P kv).length
      tmStage1PackFlat.timeOf (P, kv) ≤ C * ((kv.length + 1) * W ^ 2 + (Lout + 1) * W) ∧
      tmStage1PackFlat.spaceOf (P, kv) ≤ C * ((Lout + kv.length + 1) * W) ∧
      (∀ x ∈ stage1PackFlat P kv, (natEnc x).length ≤ Bv) ∧
      (listBitEnc natEnc (stage1PackFlat P kv)).length ≤ Lout * (2 * Bv + 2) := by
  obtain ⟨Cs, hCs⟩ := hasTSO_tmStage1PackFlatStep
  have hscan_inv : ∀ (ys : List (ℕ × ℕ)) (P : ℕ) (has : Bool) (ct nk : ℕ) (Bk Bv : ℕ),
      (∀ p ∈ ys, (natEnc p.1).length ≤ Bk ∧ (natEnc p.2).length ≤ Bv) →
      (natEnc ct).length ≤ Bk → (natEnc nk).length ≤ Bk + 2 →
      let res := PrimeCounting.listScanRev stage1PackFlatStep (P, (has, (ct, nk))) ys
      let W := (natEnc P).length + Bk + Bv + 1
      (∀ x ∈ res.2, (natEnc x).length ≤ Bv) ∧
      res.1.1 = P ∧
      (natEnc res.1.2.2.1).length ≤ Bk ∧
      (natEnc res.1.2.2.2).length ≤ Bk + 2 ∧
      PrimeCounting.listScanTime packFlatStEnc nat2Enc natEnc stage1PackFlatStep tmStage1PackFlatStep.timeOf
        (P, (has, (ct, nk))) ys ≤ (2000 * Cs + 800) * (ys.length * W ^ 2 + res.2.length * W) ∧
      PrimeCounting.listScanSpace packFlatStEnc nat2Enc natEnc stage1PackFlatStep tmStage1PackFlatStep.spaceOf
        (P, (has, (ct, nk))) ys ≤ (100 * Cs + 800) * ((res.2.length + 1) * W) := by
    intro ys
    induction ys with
    | nil =>
      intro P has ct nk Bk Bv _ hct hnk
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_nil,
        zero_mul, add_zero, Nat.zero_le, List.not_mem_nil, false_implies, implies_true, true_and]
      have hst_l : (packFlatStEnc (P, (has, (ct, nk)))).length ≤ 12 * ((natEnc P).length + Bk + Bv + 1) := by
        dsimp only [packFlatStEnc, nat2Enc]; simp only [pairBitEnc_length]
        have : (boolBitEnc has).length = 1 := rfl; omega
      have h800 : 800 * ((natEnc P).length + Bk + Bv + 1) ≤ (100 * Cs + 800) * ((natEnc P).length + Bk + Bv + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [zero_add, one_mul]
      exact ⟨hct, hnk, by omega⟩
    | cons y rest ih =>
      intro P has ct nk Bk Bv hys hct hnk
      rcases y with ⟨k, v⟩
      obtain ⟨hk, hv⟩ := hys (k, v) (List.mem_cons_self ..)
      dsimp only at hk hv
      have hrest : ∀ p ∈ rest, (natEnc p.1).length ≤ Bk ∧ (natEnc p.2).length ≤ Bv :=
        fun p hp => hys p (List.mem_cons_of_mem _ hp)
      set W := (natEnc P).length + Bk + Bv + 1
      have hW_eq : (natEnc P).length + Bk + Bv + 1 = W := rfl
      have hW_pos : 1 ≤ W := by omega
      have hW_sq : W ≤ W ^ 2 := by
        calc W = W * 1 := (Nat.mul_one W).symm
          _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
          _ = W ^ 2 := (sq W).symm
      set step := stage1PackFlatStep ((P, (has, (ct, nk))), (k, v))
      have htag : (natEnc (k / P)).length ≤ Bk := le_trans (natEnc_length_div_le k P) hk
      have hk1 : (natEnc (k % P + 1)).length ≤ Bk + 2 := by
        have hm : (natEnc (k % P)).length ≤ (natEnc k).length := natEnc_length_mono (Nat.mod_le _ _)
        have ha := natEnc_length_add_le (k % P) 1
        have h1 : (natEnc 1).length = 1 := by simp [natEnc_length]
        omega
      have hst'_eq : step.2.1 = P ∧ (natEnc step.2.2.2.1).length ≤ Bk ∧ (natEnc step.2.2.2.2).length ≤ Bk + 2 := by
        dsimp only [step, stage1PackFlatStep]
        cases has
        · simp only [Bool.not_false, ↓reduceIte]; exact ⟨trivial, htag, hk1⟩
        · by_cases heq : k / P = ct <;> simp only [Bool.not_true, Bool.false_eq_true, heq, ↓reduceIte]
          · exact ⟨trivial, hct, hk1⟩
          · exact ⟨trivial, htag, hk1⟩
      have hemit_el : ∀ x ∈ step.1, (natEnc x).length ≤ Bv := by
        intro x hx; dsimp only [step, stage1PackFlatStep] at hx
        cases has
        · simp only [Bool.not_false, ↓reduceIte, List.mem_cons] at hx
          rcases hx with rfl | hx'; · exact hv
          · rw [List.eq_of_mem_replicate hx']; simp [natEnc_length]
        · by_cases heq : k / P = ct
          · simp only [Bool.not_true, Bool.false_eq_true, heq, ↓reduceIte, List.mem_cons] at hx
            rcases hx with rfl | hx'; · exact hv
            · rw [List.eq_of_mem_replicate hx']; simp [natEnc_length]
          · simp only [Bool.not_true, Bool.false_eq_true, heq, ↓reduceIte, List.mem_cons] at hx
            rcases hx with rfl | hx'; · exact hv
            · rw [List.eq_of_mem_replicate hx']; simp [natEnc_length]
      have hst_len_any : ∀ (st : PackFlatSt), st.1 = P → (natEnc st.2.2.1).length ≤ Bk →
          (natEnc st.2.2.2).length ≤ Bk + 2 → (packFlatStEnc st).length ≤ 12 * W := fun st h1 h2 h3 => by
        dsimp only [packFlatStEnc, nat2Enc]; simp only [pairBitEnc_length]
        have : (boolBitEnc st.2.1).length = 1 := rfl; rw [h1]; omega
      have hst_l := hst_len_any (P, (has, (ct, nk))) rfl hct hnk
      have hst'_l := hst_len_any step.2 hst'_eq.1 hst'_eq.2.1 hst'_eq.2.2
      have hy_l : (nat2Enc (k, v)).length ≤ 3 * W := by
        dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; omega
      have hin_l : (pairBitEnc packFlatStEnc nat2Enc ((P, (has, (ct, nk))), (k, v))).length + 1 ≤ 30 * W := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hstep_b := hCs ((P, (has, (ct, nk))), (k, v)) trivial
      dsimp only at hstep_b
      have hin_sq : ((pairBitEnc packFlatStEnc nat2Enc ((P, (has, (ct, nk))), (k, v))).length + 1) ^ 2 ≤ 900 * W ^ 2 := by
        calc _ ≤ (30 * W) ^ 2 := Nat.pow_le_pow_left hin_l 2
          _ = 900 * W ^ 2 := by ring
      have hG_mul : step.1.length * ((pairBitEnc packFlatStEnc nat2Enc ((P, (has, (ct, nk))), (k, v))).length + 1) ≤
          30 * (step.1.length * W) := by
        calc step.1.length * _ ≤ step.1.length * (30 * W) := Nat.mul_le_mul_left _ hin_l
          _ = 30 * (step.1.length * W) := by ring
      have hstep_t : tmStage1PackFlatStep.timeOf ((P, (has, (ct, nk))), (k, v)) ≤
          900 * (Cs * W ^ 2) + 30 * (Cs * (step.1.length * W)) := by
        have h1 : Cs * (900 * W ^ 2 + 30 * (step.1.length * W)) = 900 * (Cs * W ^ 2) + 30 * (Cs * (step.1.length * W)) := by ring
        rw [← h1]
        have h2 : ((pairBitEnc packFlatStEnc nat2Enc ((P, (has, (ct, nk))), (k, v))).length + 1) ^ 2 +
            step.1.length * ((pairBitEnc packFlatStEnc nat2Enc ((P, (has, (ct, nk))), (k, v))).length + 1) ≤
            900 * W ^ 2 + 30 * (step.1.length * W) := Nat.add_le_add hin_sq hG_mul
        exact le_trans hstep_b.1 (Nat.mul_le_mul_left Cs h2)
      have hstep_s : tmStage1PackFlatStep.spaceOf ((P, (has, (ct, nk))), (k, v)) ≤
          30 * (Cs * (step.1.length * W)) :=
        le_trans hstep_b.2.1 (by calc Cs * _ ≤ Cs * (30 * (step.1.length * W)) := Nat.mul_le_mul_left Cs hG_mul
          _ = 30 * (Cs * (step.1.length * W)) := by ring)
      have hemit_l : (listBitEnc natEnc step.1).length ≤ 2 * (step.1.length * W) := by
        have h1 := listBitEnc_length_le_uniform natEnc Bv step.1 hemit_el
        calc (listBitEnc natEnc step.1).length ≤ step.1.length * (2 * Bv + 2) := h1
          _ ≤ step.1.length * (2 * W) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (step.1.length * W) := by ring
      have hih := ih step.2.1 step.2.2.1 step.2.2.2.1 step.2.2.2.2 Bk Bv hrest hst'_eq.2.1 hst'_eq.2.2
      dsimp only at hih
      have hst2_eta : (step.2.1, (step.2.2.1, (step.2.2.2.1, step.2.2.2.2))) = step.2 := rfl
      rw [hst2_eta, hst'_eq.1, hW_eq] at hih
      set resR := PrimeCounting.listScanRev stage1PackFlatStep step.2 rest
      have hlen_tot : (resR.2 ++ step.1).length = resR.2.length + step.1.length := List.length_append
      have hst_def : stage1PackFlatStep ((P, (has, (ct, nk))), (k, v)) = step := rfl
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, hst_def] at hih ⊢
      refine ⟨?_, hih.2.1, hih.2.2.1, hih.2.2.2.1, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hih.1 x h1
        · exact hemit_el x h2
      · have ht := hih.2.2.2.2.1
        have hmul_tot : (2000 * Cs + 800) * (((k, v) :: rest).length * W ^ 2 + (resR.2 ++ step.1).length * W) =
            (2000 * Cs + 800) * (rest.length * W ^ 2 + resR.2.length * W) +
            2000 * (Cs * W ^ 2) + 800 * W ^ 2 + 2000 * (Cs * (step.1.length * W)) + 800 * (step.1.length * W) := by
          simp only [List.length_cons, hlen_tot]; ring
        rw [hmul_tot]
        omega
      · have hs := hih.2.2.2.2.2
        set totW := ((resR.2 ++ step.1).length + 1) * W
        have h1 : (100 * Cs + 800) * ((resR.2.length + 1) * W) ≤ (100 * Cs + 800) * totW :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W (by rw [hlen_tot]; omega))
        have h2 : step.1.length * W ≤ totW :=
          Nat.mul_le_mul_right W (by rw [hlen_tot]; omega)
        have h3 : W ≤ totW := Nat.le_mul_of_pos_left W (by omega)
        have h4 : 30 * (Cs * (step.1.length * W)) ≤ (100 * Cs + 800) * totW := by
          have h30 : 30 * (Cs * (step.1.length * W)) = (30 * Cs) * (step.1.length * W) := by ring
          rw [h30]
          calc (30 * Cs) * (step.1.length * W)
              ≤ (100 * Cs + 800) * (step.1.length * W) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ (100 * Cs + 800) * totW := Nat.mul_le_mul_left _ h2
        have h5 : 800 * totW ≤ (100 * Cs + 800) * totW :=
          Nat.mul_le_mul_right totW (Nat.le_add_left 800 (100 * Cs))
        exact max_le (max_le (le_trans hstep_s h4) (by omega)) (le_trans hs h1)
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate natEnc
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend natEnc
  refine ⟨30000000 * Cs + 100 * Crep + 100 * Capp + 40000000, fun P kv Bk Bv hkv => ?_⟩
  set W := (natEnc P).length + Bk + Bv + 1
  have hW_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
      _ = W ^ 2 := (sq W).symm
  have hinv := hscan_inv kv P false 0 0 Bk Bv hkv (by simp [natEnc_length]) (by simp [natEnc_length])
  dsimp only at hinv
  set scanRes := PrimeCounting.listScanRev stage1PackFlatStep (P, (false, (0, 0))) kv
  set Lout := (stage1PackFlat P kv).length
  set Btime := (kv.length + 1) * W ^ 2 + (Lout + 1) * W
  set Bspace := (Lout + kv.length + 1) * W
  have hW_Bs : W ≤ Bspace := Nat.le_mul_of_pos_left W (by omega)
  have h1_Bs : 1 ≤ Bspace := Nat.mul_pos (by omega) hW_pos
  have hkW_Bs : kv.length * W ≤ Bspace := Nat.mul_le_mul_right W (by omega)
  have hLW_Bs : Lout * W ≤ Bspace := Nat.mul_le_mul_right W (by omega)
  have hL1W_Bs : (Lout + 1) * W ≤ Bspace := Nat.mul_le_mul_right W (by omega)
  have hBs_Bt : Bspace ≤ Btime := by
    have h1 : (kv.length + 1) * W ≤ (kv.length + 1) * W ^ 2 := Nat.mul_le_mul_left _ hW_sq
    have h2 : Bspace ≤ (kv.length + 1) * W + (Lout + 1) * W := by
      dsimp only [Bspace]; nlinarith only [hW_pos]
    omega
  have hflat_el : ∀ x ∈ stage1PackFlat P kv, (natEnc x).length ≤ Bv := by
    intro x hx; unfold stage1PackFlat at hx; rw [List.mem_reverse] at hx
    change x ∈ (if scanRes.1.2.1 then List.replicate (P - scanRes.1.2.2.2) 0 ++ scanRes.2 else scanRes.2) at hx
    cases h : scanRes.1.2.1
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx; exact hinv.1 x hx
    · simp only [h, ↓reduceIte, List.mem_append] at hx
      rcases hx with hx1 | hx2
      · rw [List.eq_of_mem_replicate hx1]; simp [natEnc_length]
      · exact hinv.1 x hx2
  have hflat_l : (listBitEnc natEnc (stage1PackFlat P kv)).length ≤ Lout * (2 * Bv + 2) :=
    listBitEnc_length_le_uniform natEnc Bv (stage1PackFlat P kv) hflat_el
  have hscanOut_len_le : scanRes.2.length ≤ Lout := by
    dsimp only [Lout]; unfold stage1PackFlat; rw [List.length_reverse]
    change scanRes.2.length ≤ (if scanRes.1.2.1 then List.replicate (P - scanRes.1.2.2.2) 0 ++ scanRes.2 else scanRes.2).length
    cases scanRes.1.2.1 <;> simp
  have htail_len_le : (if scanRes.1.2.1 then P - scanRes.1.2.2.2 else 0) ≤ Lout := by
    dsimp only [Lout]; unfold stage1PackFlat; rw [List.length_reverse]
    change (if scanRes.1.2.1 then P - scanRes.1.2.2.2 else 0) ≤
      (if scanRes.1.2.1 then List.replicate (P - scanRes.1.2.2.2) 0 ++ scanRes.2 else scanRes.2).length
    cases scanRes.1.2.1 <;> simp
  have hkv_l : (listBitEnc nat2Enc kv).length ≤ 6 * Bspace := by
    have h1 := listBitEnc_length_le_uniform nat2Enc (2 * Bk + Bv + 2) kv
      (fun p hp => by obtain ⟨h1, h2⟩ := hkv p hp; dsimp only [nat2Enc]; rw [pairBitEnc_length]; omega)
    have h2 : kv.length * (2 * (2 * Bk + Bv + 2) + 2) ≤ 6 * (kv.length * W) := by
      calc kv.length * (2 * (2 * Bk + Bv + 2) + 2)
          ≤ kv.length * (6 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (kv.length * W) := by ring
    omega
  have hout_l : (listBitEnc natEnc scanRes.2).length ≤ 2 * Bspace := by
    have h1 := listBitEnc_length_le_uniform natEnc Bv scanRes.2 hinv.1
    have h2 : scanRes.2.length * (2 * Bv + 2) ≤ 2 * (Lout * W) := by
      calc scanRes.2.length * (2 * Bv + 2)
          ≤ Lout * (2 * W) := Nat.mul_le_mul hscanOut_len_le (by omega)
        _ = 2 * (Lout * W) := by ring
    omega
  have hinit_l : (packFlatStEnc (P, (false, (0, 0)))).length ≤ 12 * W := by
    dsimp only [packFlatStEnc, nat2Enc]; simp only [pairBitEnc_length]
    have h0 : (natEnc 0).length = 0 := by simp [natEnc_length]
    have hb : (boolBitEnc false).length = 1 := rfl; omega
  have hst_l : (packFlatStEnc scanRes.1).length ≤ 12 * W := by
    dsimp only [packFlatStEnc, nat2Enc]; simp only [pairBitEnc_length]
    have h1 := hinv.2.1; have h2 := hinv.2.2.1; have h3 := hinv.2.2.2.1
    have hb : (boolBitEnc scanRes.1.2.1).length = 1 := rfl; rw [h1]; omega
  have hin_l : (pairBitEnc natEnc (listBitEnc nat2Enc) (P, kv)).length ≤ 10 * Bspace := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hscan_t : (tmListScanStream tmStage1PackFlatStep).timeOf ((P, (false, (0, 0))), kv) ≤
      (2500 * Cs + 2400) * Btime := by
    have ht := tmListScanStream_timeOf_le tmStage1PackFlatStep ((P, (false, (0, 0))), kv)
    dsimp only at ht; dsimp only [scanRes] at hst_l hout_l
    have h2 : kv.length * W ^ 2 + scanRes.2.length * W ≤ Btime := by
      have ha : kv.length * W ^ 2 ≤ (kv.length + 1) * W ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have hb : scanRes.2.length * W ≤ (Lout + 1) * W := Nat.mul_le_mul_right _ (by omega)
      omega
    have h1 : PrimeCounting.listScanTime packFlatStEnc nat2Enc natEnc stage1PackFlatStep tmStage1PackFlatStep.timeOf
        (P, (false, (0, 0))) kv ≤ (2000 * Cs + 800) * Btime :=
      le_trans hinv.2.2.2.2.1 (Nat.mul_le_mul_left _ h2)
    have hle : (2000 * Cs + 800) * Btime + 1000 * Btime ≤ (2500 * Cs + 2400) * Btime := by
      have : (2000 * Cs + 800) * Btime + 1000 * Btime = (2000 * Cs + 1800) * Btime := by ring
      rw [this]; exact Nat.mul_le_mul_right Btime (by omega)
    omega
  have hscan_s : (tmListScanStream tmStage1PackFlatStep).spaceOf ((P, (false, (0, 0))), kv) ≤
      (200 * Cs + 1500) * Bspace := by
    have hs := tmListScanStream_spaceOf_le tmStage1PackFlatStep ((P, (false, (0, 0))), kv)
    dsimp only at hs; dsimp only [scanRes] at hst_l hout_l
    have h2 : (scanRes.2.length + 1) * W ≤ Bspace := Nat.mul_le_mul_right W (by omega)
    have h1 : PrimeCounting.listScanSpace packFlatStEnc nat2Enc natEnc stage1PackFlatStep tmStage1PackFlatStep.spaceOf
        (P, (false, (0, 0))) kv ≤ (100 * Cs + 800) * Bspace :=
      le_trans hinv.2.2.2.2.2 (Nat.mul_le_mul_left _ h2)
    have hle : (100 * Cs + 800) * Bspace + 400 * Bspace ≤ (200 * Cs + 1500) * Bspace := by
      have : (100 * Cs + 800) * Bspace + 400 * Bspace = (100 * Cs + 1200) * Bspace := by ring
      rw [this]; exact Nat.mul_le_mul_right Bspace (by omega)
    omega
  set inEnc := pairBitEnc natEnc (listBitEnc nat2Enc)
  have hin_l_raw : (pairBitEnc natEnc (listBitEnc nat2Enc) (P, kv)).length ≤ 10 * Bspace := hin_l
  set mP := TM2Spec.fst natEnc (listBitEnc nat2Enc)
  set mKv := TM2Spec.snd natEnc (listBitEnc nat2Enc)
  set mInitSt := TM2Spec.pair mP (TM2Spec.const inEnc (pairBitEnc boolBitEnc nat2Enc) (false, (0, 0)))
  set mPair := TM2Spec.pair mInitSt mKv
  set mScan := TM2Spec.comp mPair (tmListScanStream tmStage1PackFlatStep)
  set mSt := TM2Spec.comp mScan (TM2Spec.fst packFlatStEnc (listBitEnc natEnc))
  set mOut := TM2Spec.comp mScan (TM2Spec.snd packFlatStEnc (listBitEnc natEnc))
  set mRest := TM2Spec.comp mSt (TM2Spec.snd natEnc (pairBitEnc boolBitEnc nat2Enc))
  set mHas := TM2Spec.comp mRest (TM2Spec.fst boolBitEnc nat2Enc)
  set mNextK := TM2Spec.comp (TM2Spec.comp mRest (TM2Spec.snd boolBitEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  set mTailLen := TM2Spec.comp (TM2Spec.pair mP mNextK) tmNatSub
  set mTail := TM2Spec.comp (TM2Spec.pair mTailLen (TM2Spec.const inEnc natEnc 0)) (tmReplicate natEnc)
  set mWithTail := TM2Spec.cond mHas (TM2Spec.comp (TM2Spec.pair mTail mOut) (tmListAppend natEnc)) mOut
  have hc0_l : (pairBitEnc boolBitEnc nat2Enc (false, (0, 0))).length = 6 := by
    dsimp only [nat2Enc]; simp [pairBitEnc_length, boolBitEnc, natEnc_length]
  have hpair_o : (pairBitEnc packFlatStEnc (listBitEnc nat2Enc) ((P, (false, (0, 0))), kv)).length ≤ 36 * Bspace := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hscan_o : (pairBitEnc packFlatStEnc (listBitEnc natEnc) scanRes).length ≤ 36 * Bspace := by
    rw [pairBitEnc_length]; omega
  have hmInit_t : mInitSt.timeOf (P, kv) ≤ 300 * Bspace := by
    dsimp only [mInitSt, mP]; rw [tm2Spec_pair_timeOf, tm2Spec_fst_timeOf, tm2Spec_const_timeOf]; dsimp only; omega
  have hmInit_s : mInitSt.spaceOf (P, kv) ≤ 100 * Bspace := by
    dsimp only [mInitSt]
    have h := tm2Spec_pair_spaceOf_le mP (TM2Spec.const inEnc (pairBitEnc boolBitEnc nat2Enc) (false, (0, 0))) (P, kv)
    rw [tm2Spec_fst_spaceOf, tm2Spec_const_spaceOf] at h; dsimp only at h; omega
  have hmPair_t : mPair.timeOf (P, kv) ≤ 900 * Bspace := by
    dsimp only [mPair, mKv]; rw [tm2Spec_pair_timeOf, tm2Spec_snd_timeOf]; dsimp only
    have hpe : (pairBitEnc natEnc (pairBitEnc boolBitEnc nat2Enc) (P, (false, (0, 0)))).length ≤ 12 * W := hinit_l
    omega
  have hmPair_s : mPair.spaceOf (P, kv) ≤ 300 * Bspace := by
    dsimp only [mPair]
    have h := tm2Spec_pair_spaceOf_le mInitSt mKv (P, kv)
    rw [tm2Spec_snd_spaceOf] at h; dsimp only at h
    have hpe : (pairBitEnc natEnc (pairBitEnc boolBitEnc nat2Enc) (P, (false, (0, 0)))).length ≤ 12 * W := hinit_l
    omega
  have hmScan_t : mScan.timeOf (P, kv) ≤ (5000 * Cs + 7200) * Btime := by
    dsimp only [mScan]; rw [tm2Spec_comp_timeOf]; dsimp only
    dsimp only [scanRes, packFlatStEnc] at hpair_o hscan_o
    have hle : 2 * (900 * Btime) + 2 * ((2500 * Cs + 2400) * Btime) + 600 * Btime = (5000 * Cs + 7200) * Btime := by ring
    omega
  have hmScan_s : mScan.spaceOf (P, kv) ≤ (200 * Cs + 2000) * Bspace := by
    dsimp only [mScan]
    have h := tm2Spec_comp_spaceOf_le mPair (tmListScanStream tmStage1PackFlatStep) (P, kv)
    dsimp only at h; dsimp only [scanRes, packFlatStEnc] at hpair_o hscan_o
    have hle : 300 * Bspace + (200 * Cs + 1500) * Bspace + 200 * Bspace = (200 * Cs + 2000) * Bspace := by ring
    omega
  have hmSt_t : mSt.timeOf (P, kv) ≤ (10000 * Cs + 15000) * Btime := by
    dsimp only [mSt]; rw [tm2Spec_comp_timeOf, tm2Spec_fst_timeOf]; dsimp only
    dsimp only [scanRes, packFlatStEnc] at hscan_o; dsimp only [scanRes] at hst_l hout_l
    have hle : 2 * ((5000 * Cs + 7200) * Btime) + 600 * Btime = (10000 * Cs + 15000) * Btime := by ring
    omega
  have hmSt_s : mSt.spaceOf (P, kv) ≤ (200 * Cs + 2300) * Bspace := by
    dsimp only [mSt]
    have h := tm2Spec_comp_spaceOf_le mScan (TM2Spec.fst packFlatStEnc (listBitEnc natEnc)) (P, kv)
    rw [tm2Spec_fst_spaceOf] at h; dsimp only at h
    dsimp only [scanRes, packFlatStEnc] at hscan_o; dsimp only [scanRes] at hst_l hout_l
    have hle : (200 * Cs + 2000) * Bspace + 300 * Bspace = (200 * Cs + 2300) * Bspace := by ring
    omega
  have hmOut_t : mOut.timeOf (P, kv) ≤ (10000 * Cs + 15000) * Btime := by
    dsimp only [mOut]; rw [tm2Spec_comp_timeOf, tm2Spec_snd_timeOf]; dsimp only
    dsimp only [scanRes, packFlatStEnc] at hscan_o; dsimp only [scanRes] at hst_l hout_l
    have hle : 2 * ((5000 * Cs + 7200) * Btime) + 600 * Btime = (10000 * Cs + 15000) * Btime := by ring
    omega
  have hmOut_s : mOut.spaceOf (P, kv) ≤ (200 * Cs + 2300) * Bspace := by
    dsimp only [mOut]
    have h := tm2Spec_comp_spaceOf_le mScan (TM2Spec.snd packFlatStEnc (listBitEnc natEnc)) (P, kv)
    rw [tm2Spec_snd_spaceOf] at h; dsimp only at h
    dsimp only [scanRes, packFlatStEnc] at hscan_o; dsimp only [scanRes] at hst_l hout_l
    have hle : (200 * Cs + 2000) * Bspace + 300 * Bspace = (200 * Cs + 2300) * Bspace := by ring
    omega
  have hrest_l : (pairBitEnc boolBitEnc nat2Enc scanRes.1.2).length ≤ 10 * W := by
    dsimp only [nat2Enc]; simp only [pairBitEnc_length]
    have h2 := hinv.2.2.1; have h3 := hinv.2.2.2.1; have hb : (boolBitEnc scanRes.1.2.1).length = 1 := rfl; omega
  have htn_l : (nat2Enc scanRes.1.2.2).length ≤ 6 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; have h2 := hinv.2.2.1; have h3 := hinv.2.2.2.1; omega
  have hnk_l : (natEnc scanRes.1.2.2.2).length ≤ 3 * W := by have := hinv.2.2.2.1; omega
  have hct_l : (natEnc scanRes.1.2.2.1).length ≤ W := by have := hinv.2.2.1; omega
  have hst1_l : (natEnc scanRes.1.1).length ≤ W := by rw [hinv.2.1]; omega
  have hmRest_t : mRest.timeOf (P, kv) ≤ (20000 * Cs + 30400) * Btime := by
    dsimp only [mRest]; rw [tm2Spec_comp_timeOf, tm2Spec_snd_timeOf]; dsimp only
    dsimp only [scanRes] at hst_l hrest_l hst1_l
    have hle : 2 * ((10000 * Cs + 15000) * Btime) + 400 * Btime = (20000 * Cs + 30400) * Btime := by ring
    omega
  have hmRest_s : mRest.spaceOf (P, kv) ≤ (200 * Cs + 2500) * Bspace := by
    dsimp only [mRest]
    have h := tm2Spec_comp_spaceOf_le mSt (TM2Spec.snd natEnc (pairBitEnc boolBitEnc nat2Enc)) (P, kv)
    rw [tm2Spec_snd_spaceOf] at h; dsimp only at h; dsimp only [scanRes] at hst_l hrest_l hst1_l
    have hle : (200 * Cs + 2300) * Bspace + 200 * Bspace = (200 * Cs + 2500) * Bspace := by ring
    omega
  have hmHas_t : mHas.timeOf (P, kv) ≤ (40000 * Cs + 61200) * Btime := by
    dsimp only [mHas]; rw [tm2Spec_comp_timeOf, tm2Spec_fst_timeOf]; dsimp only
    dsimp only [scanRes] at hrest_l htn_l
    have hb : (boolBitEnc (PrimeCounting.listScanRev stage1PackFlatStep (P, (false, (0, 0))) kv).1.2.1).length = 1 := rfl
    have hle : 2 * ((20000 * Cs + 30400) * Btime) + 400 * Btime = (40000 * Cs + 61200) * Btime := by ring
    omega
  have hmHas_s : mHas.spaceOf (P, kv) ≤ (200 * Cs + 2700) * Bspace := by
    dsimp only [mHas]
    have h := tm2Spec_comp_spaceOf_le mRest (TM2Spec.fst boolBitEnc nat2Enc) (P, kv)
    rw [tm2Spec_fst_spaceOf] at h; dsimp only at h; dsimp only [scanRes] at hrest_l htn_l
    have hb : (boolBitEnc (PrimeCounting.listScanRev stage1PackFlatStep (P, (false, (0, 0))) kv).1.2.1).length = 1 := rfl
    have hle : (200 * Cs + 2500) * Bspace + 200 * Bspace = (200 * Cs + 2700) * Bspace := by ring
    omega
  have hmTN_t : (TM2Spec.comp mRest (TM2Spec.snd boolBitEnc nat2Enc)).timeOf (P, kv) ≤ (40000 * Cs + 61200) * Btime := by
    rw [tm2Spec_comp_timeOf, tm2Spec_snd_timeOf]; dsimp only; dsimp only [scanRes] at hrest_l htn_l
    have hb : (boolBitEnc (PrimeCounting.listScanRev stage1PackFlatStep (P, (false, (0, 0))) kv).1.2.1).length = 1 := rfl
    have hle : 2 * ((20000 * Cs + 30400) * Btime) + 400 * Btime = (40000 * Cs + 61200) * Btime := by ring
    omega
  have hmTN_s : (TM2Spec.comp mRest (TM2Spec.snd boolBitEnc nat2Enc)).spaceOf (P, kv) ≤ (200 * Cs + 2700) * Bspace := by
    have h := tm2Spec_comp_spaceOf_le mRest (TM2Spec.snd boolBitEnc nat2Enc) (P, kv)
    rw [tm2Spec_snd_spaceOf] at h; dsimp only at h; dsimp only [scanRes] at hrest_l htn_l
    have hb : (boolBitEnc (PrimeCounting.listScanRev stage1PackFlatStep (P, (false, (0, 0))) kv).1.2.1).length = 1 := rfl
    have hle : (200 * Cs + 2500) * Bspace + 200 * Bspace = (200 * Cs + 2700) * Bspace := by ring
    omega
  have hmNextK_t : mNextK.timeOf (P, kv) ≤ (80000 * Cs + 122800) * Btime := by
    dsimp only [mNextK]; rw [tm2Spec_comp_timeOf, tm2Spec_snd_timeOf]; dsimp only
    dsimp only [scanRes] at htn_l hct_l hnk_l
    have hle : 2 * ((40000 * Cs + 61200) * Btime) + 400 * Btime = (80000 * Cs + 122800) * Btime := by ring
    omega
  have hmNextK_s : mNextK.spaceOf (P, kv) ≤ (200 * Cs + 2900) * Bspace := by
    dsimp only [mNextK]
    have h := tm2Spec_comp_spaceOf_le (TM2Spec.comp mRest (TM2Spec.snd boolBitEnc nat2Enc)) (TM2Spec.snd natEnc natEnc) (P, kv)
    rw [tm2Spec_snd_spaceOf] at h; dsimp only at h; dsimp only [scanRes] at htn_l hct_l hnk_l
    have hle : (200 * Cs + 2700) * Bspace + 200 * Bspace = (200 * Cs + 2900) * Bspace := by ring
    omega
  have htl_l : (natEnc (P - scanRes.1.2.2.2)).length ≤ W :=
    le_trans (natEnc_length_mono (Nat.sub_le _ _)) (by omega)
  have hmTailLen_t : mTailLen.timeOf (P, kv) ≤ (320000 * Cs + 492800) * Btime := by
    dsimp only [mTailLen]; rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf]; dsimp only [mP]
    rw [tm2Spec_fst_timeOf]; dsimp only
    have hs := tmNatSub_timeOf_le (P, scanRes.1.2.2.2)
    have hp := pairBitEnc_length natEnc natEnc (P, scanRes.1.2.2.2)
    dsimp only [scanRes] at hs hp hnk_l htl_l
    have hle : 2 * (2 * ((80000 * Cs + 122800) * Btime) + 400 * Btime) + 800 * Btime = (320000 * Cs + 492800) * Btime := by ring
    omega
  have hmTailLen_s : mTailLen.spaceOf (P, kv) ≤ (200 * Cs + 3300) * Bspace := by
    dsimp only [mTailLen, mP]
    have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair mP mNextK) tmNatSub (P, kv)
    have h2 := tm2Spec_pair_spaceOf_le mP mNextK (P, kv)
    dsimp only [mP] at h1 h2; rw [tm2Spec_fst_spaceOf] at h2; dsimp only at h1 h2
    have hs := tmNatSub_spaceOf_le (P, scanRes.1.2.2.2)
    have hp := pairBitEnc_length natEnc natEnc (P, scanRes.1.2.2.2)
    dsimp only [scanRes] at h1 h2 hs hp hnk_l htl_l
    have hle : (200 * Cs + 2900) * Bspace + 400 * Bspace = (200 * Cs + 3300) * Bspace := by ring
    omega
  -- Bound the `then` branch (`scanRes.1.2.1 = true`, so `P - scanRes.1.2.2.2 ≤ Lout`)!
  have hthen_bounds : scanRes.1.2.1 = true →
      (TM2Spec.comp (TM2Spec.pair mTail mOut) (tmListAppend natEnc)).timeOf (P, kv) ≤
        (5200000 * Cs + 16 * Crep + 20 * Capp + 8000000) * Btime ∧
      (TM2Spec.comp (TM2Spec.pair mTail mOut) (tmListAppend natEnc)).spaceOf (P, kv) ≤
        (500 * Cs + 4 * Crep + 16 * Capp + 7000) * Bspace ∧
      (listBitEnc natEnc (List.replicate (P - scanRes.1.2.2.2) 0 ++ scanRes.2)).length ≤ 6 * Bspace := by
    intro htrue
    have htl_le : P - scanRes.1.2.2.2 ≤ Lout := by simpa [htrue] using htail_len_le
    have hrep := hCrep (P - scanRes.1.2.2.2, 0) trivial
    dsimp only at hrep
    have h0e : (natEnc 0).length = 0 := by simp [natEnc_length]
    have htail_o : (listBitEnc natEnc (List.replicate (P - scanRes.1.2.2.2) 0)).length ≤ 2 * Lout := by
      have h1 := listBitEnc_length_le_uniform natEnc 0 (List.replicate (P - scanRes.1.2.2.2) 0)
        (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp [natEnc_length])
      rw [List.length_replicate] at h1; omega
    have htail_o_Bs : (listBitEnc natEnc (List.replicate (P - scanRes.1.2.2.2) 0)).length ≤ 2 * Bspace := by
      have : Lout ≤ Lout * W := Nat.le_mul_of_pos_right _ hW_pos; omega
    have hrep_arg : (P - scanRes.1.2.2.2 + 1) * ((natEnc (P - scanRes.1.2.2.2)).length + (natEnc 0).length + 1) ≤ 2 * Bspace := by
      rw [h0e]
      calc (P - scanRes.1.2.2.2 + 1) * ((natEnc (P - scanRes.1.2.2.2)).length + 0 + 1)
          ≤ (Lout + 1) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * ((Lout + 1) * W) := by ring
        _ ≤ 2 * Bspace := by omega
    have hrep_t : (tmReplicate natEnc).timeOf (P - scanRes.1.2.2.2, 0) ≤ 2 * Crep * Bspace :=
      le_trans hrep.1 (by calc Crep * _ ≤ Crep * (2 * Bspace) := Nat.mul_le_mul_left Crep hrep_arg
        _ = 2 * Crep * Bspace := by ring)
    have hrep_t_Bt : (tmReplicate natEnc).timeOf (P - scanRes.1.2.2.2, 0) ≤ (2 * Crep) * Btime :=
      le_trans hrep_t (by rw [show 2 * Crep * Bspace = (2 * Crep) * Bspace by ring]; exact Nat.mul_le_mul_left _ hBs_Bt)
    have hrep_s : (tmReplicate natEnc).spaceOf (P - scanRes.1.2.2.2, 0) ≤ (2 * Crep) * Bspace :=
      le_trans hrep.2.1 (by calc Crep * _ ≤ Crep * (2 * Bspace) := Nat.mul_le_mul_left Crep hrep_arg
        _ = (2 * Crep) * Bspace := by ring)
    have hpairTL_o : (pairBitEnc natEnc natEnc (P - scanRes.1.2.2.2, 0)).length ≤ 4 * Bspace := by
      rw [pairBitEnc_length]; dsimp only; rw [h0e]; omega
    have hmTail_t : mTail.timeOf (P, kv) ≤ (1280000 * Cs + 4 * Crep + 1973200) * Btime := by
      dsimp only [mTail]; rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tm2Spec_const_timeOf]; dsimp only
      dsimp only [scanRes] at hrep_t_Bt htl_l hpairTL_o htail_o_Bs
      have hle : 2 * (2 * ((320000 * Cs + 492800) * Btime) + 600 * Btime) + 2 * ((2 * Crep) * Btime) + 800 * Btime =
          (1280000 * Cs + 4 * Crep + 1973200) * Btime := by ring
      omega
    have hmTail_s : mTail.spaceOf (P, kv) ≤ (200 * Cs + 2 * Crep + 3700) * Bspace := by
      dsimp only [mTail]
      have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair mTailLen (TM2Spec.const inEnc natEnc 0)) (tmReplicate natEnc) (P, kv)
      have h2 := tm2Spec_pair_spaceOf_le mTailLen (TM2Spec.const inEnc natEnc 0) (P, kv)
      rw [tm2Spec_const_spaceOf] at h2; dsimp only at h1 h2
      dsimp only [scanRes] at h1 h2 hrep_s htl_l hpairTL_o htail_o_Bs
      have hle : (200 * Cs + 3300) * Bspace + (2 * Crep) * Bspace + 400 * Bspace = (200 * Cs + 2 * Crep + 3700) * Bspace := by ring
      omega
    have happ_o : (listBitEnc natEnc (List.replicate (P - scanRes.1.2.2.2) 0 ++ scanRes.2)).length ≤ 6 * Bspace := by
      rw [listBitEnc_append_len]; omega
    have hpairTO_o : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)
        (List.replicate (P - scanRes.1.2.2.2) 0, scanRes.2)).length ≤ 8 * Bspace := by
      rw [pairBitEnc_length]; dsimp only; omega
    have happ_b := hCapp (List.replicate (P - scanRes.1.2.2.2) 0, scanRes.2) trivial
    dsimp only at happ_b
    have happ_t_Bt : (tmListAppend natEnc).timeOf (List.replicate (P - scanRes.1.2.2.2) 0, scanRes.2) ≤ (9 * Capp) * Btime :=
      le_trans happ_b.1 (by calc Capp * _ ≤ Capp * (9 * Bspace) := Nat.mul_le_mul_left Capp (by omega)
        _ = (9 * Capp) * Bspace := by ring
        _ ≤ (9 * Capp) * Btime := Nat.mul_le_mul_left _ hBs_Bt)
    have happ_s : (tmListAppend natEnc).spaceOf (List.replicate (P - scanRes.1.2.2.2) 0, scanRes.2) ≤ (9 * Capp) * Bspace :=
      le_trans happ_b.2.1 (by calc Capp * _ ≤ Capp * (9 * Bspace) := Nat.mul_le_mul_left Capp (by omega)
        _ = (9 * Capp) * Bspace := by ring)
    refine ⟨?_, ?_, happ_o⟩
    · rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf]; dsimp only
      dsimp only [scanRes] at happ_t_Bt htail_o_Bs hout_l hpairTO_o happ_o
      have hle : 2 * (2 * ((1280000 * Cs + 4 * Crep + 1973200) * Btime) + 2 * ((10000 * Cs + 15000) * Btime) + 400 * Btime) +
          2 * ((9 * Capp) * Btime) + 400 * Btime ≤
          (5200000 * Cs + 16 * Crep + 20 * Capp + 8000000) * Btime := by
        have : 2 * (2 * ((1280000 * Cs + 4 * Crep + 1973200) * Btime) + 2 * ((10000 * Cs + 15000) * Btime) + 400 * Btime) +
            2 * ((9 * Capp) * Btime) + 400 * Btime =
            (5160000 * Cs + 16 * Crep + 18 * Capp + 7954000) * Btime := by ring
        rw [this]; exact Nat.mul_le_mul_right Btime (by clear * -; omega)
      omega
    · have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair mTail mOut) (tmListAppend natEnc) (P, kv)
      have h2 := tm2Spec_pair_spaceOf_le mTail mOut (P, kv)
      dsimp only at h1 h2
      dsimp only [scanRes] at h1 h2 happ_s htail_o_Bs hout_l hpairTO_o happ_o
      have hle : (200 * Cs + 2 * Crep + 3700) * Bspace + (200 * Cs + 2300) * Bspace + (9 * Capp) * Bspace + 400 * Bspace ≤
          (500 * Cs + 4 * Crep + 16 * Capp + 7000) * Bspace := by
        have : (200 * Cs + 2 * Crep + 3700) * Bspace + (200 * Cs + 2300) * Bspace + (9 * Capp) * Bspace + 400 * Bspace =
            (400 * Cs + 2 * Crep + 9 * Capp + 6400) * Bspace := by ring
        rw [this]; exact Nat.mul_le_mul_right Bspace (by clear * -; omega)
      omega
  have hmWT_o : (listBitEnc natEnc (if scanRes.1.2.1 then List.replicate (P - scanRes.1.2.2.2) 0 ++ scanRes.2 else scanRes.2)).length ≤ 6 * Bspace := by
    rcases Bool.eq_false_or_eq_true scanRes.1.2.1 with hflag | hflag
    · simp only [hflag, ↓reduceIte]; exact (hthen_bounds hflag).2.2
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte]; omega
  have hmWT_t : mWithTail.timeOf (P, kv) ≤ (11000000 * Cs + 40 * Crep + 40 * Capp + 17000000) * Btime := by
    dsimp only [mWithTail]; rw [tm2Spec_cond_timeOf]
    have hle1 : 2 * ((40000 * Cs + 61200) * Btime) + 2 * ((10000 * Cs + 15000) * Btime) + 400 * Btime ≤
        (11000000 * Cs + 40 * Crep + 40 * Capp + 17000000) * Btime := by
      have : 2 * ((40000 * Cs + 61200) * Btime) + 2 * ((10000 * Cs + 15000) * Btime) + 400 * Btime = (100000 * Cs + 152800) * Btime := by ring
      rw [this]; exact Nat.mul_le_mul_right Btime (by clear * -; omega)
    have hle2 : 2 * ((40000 * Cs + 61200) * Btime) + 2 * ((5200000 * Cs + 16 * Crep + 20 * Capp + 8000000) * Btime) + 400 * Btime ≤
        (11000000 * Cs + 40 * Crep + 40 * Capp + 17000000) * Btime := by
      have : 2 * ((40000 * Cs + 61200) * Btime) + 2 * ((5200000 * Cs + 16 * Crep + 20 * Capp + 8000000) * Btime) + 400 * Btime =
          (10480000 * Cs + 32 * Crep + 40 * Capp + 16122800) * Btime := by ring
      rw [this]; exact Nat.mul_le_mul_right Btime (by clear * -; omega)
    dsimp only [scanRes] at hout_l hthen_bounds
    rcases Bool.eq_false_or_eq_true (PrimeCounting.listScanRev stage1PackFlatStep (P, (false, (0, 0))) kv).1.2.1 with hflag | hflag
    · simp only [hflag, ↓reduceIte]; have hb := hthen_bounds hflag; omega
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte]; omega
  have hmWT_s : mWithTail.spaceOf (P, kv) ≤ (800 * Cs + 4 * Crep + 16 * Capp + 11000) * Bspace := by
    dsimp only [mWithTail]
    have h := tm2Spec_cond_spaceOf_le mHas (TM2Spec.comp (TM2Spec.pair mTail mOut) (tmListAppend natEnc)) mOut (P, kv)
    dsimp only at h
    have hle1 : (200 * Cs + 2700) * Bspace + (200 * Cs + 2300) * Bspace + 400 * Bspace ≤
        (800 * Cs + 4 * Crep + 16 * Capp + 11000) * Bspace := by
      have : (200 * Cs + 2700) * Bspace + (200 * Cs + 2300) * Bspace + 400 * Bspace = (400 * Cs + 5400) * Bspace := by ring
      rw [this]; exact Nat.mul_le_mul_right Bspace (by clear * -; omega)
    have hle2 : (200 * Cs + 2700) * Bspace + (500 * Cs + 4 * Crep + 16 * Capp + 7000) * Bspace + 400 * Bspace ≤
        (800 * Cs + 4 * Crep + 16 * Capp + 11000) * Bspace := by
      have : (200 * Cs + 2700) * Bspace + (500 * Cs + 4 * Crep + 16 * Capp + 7000) * Bspace + 400 * Bspace =
          (700 * Cs + 4 * Crep + 16 * Capp + 10100) * Bspace := by ring
      rw [this]; exact Nat.mul_le_mul_right Bspace (by clear * -; omega)
    dsimp only [scanRes] at hout_l hthen_bounds
    rcases Bool.eq_false_or_eq_true (PrimeCounting.listScanRev stage1PackFlatStep (P, (false, (0, 0))) kv).1.2.1 with hflag | hflag
    · simp only [hflag, ↓reduceIte] at h; have hb := hthen_bounds hflag; omega
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte] at h; omega
  have hrev_t := tmListReverse_timeOf_le natEnc (if scanRes.1.2.1 then List.replicate (P - scanRes.1.2.2.2) 0 ++ scanRes.2 else scanRes.2)
  have hrev_s := tmListReverse_spaceOf_le natEnc (if scanRes.1.2.1 then List.replicate (P - scanRes.1.2.2.2) 0 ++ scanRes.2 else scanRes.2)
  have hrev_o : (listBitEnc natEnc (if scanRes.1.2.1 then List.replicate (P - scanRes.1.2.2.2) 0 ++ scanRes.2 else scanRes.2).reverse).length ≤ 6 * Bspace := by
    rw [listBitEnc_reverse_len]; exact hmWT_o
  refine ⟨?_, ?_, hflat_el, hflat_l⟩
  · unfold tmStage1PackFlat
    change (TM2Spec.comp mWithTail (tmListReverse natEnc)).timeOf (P, kv) ≤
      (30000000 * Cs + 100 * Crep + 100 * Capp + 40000000) * Btime
    rw [tm2Spec_comp_timeOf]; dsimp only; dsimp only [scanRes] at hrev_t hmWT_o hrev_o
    have hle : 2 * ((11000000 * Cs + 40 * Crep + 40 * Capp + 17000000) * Btime) + 1200 * Btime ≤
        (30000000 * Cs + 100 * Crep + 100 * Capp + 40000000) * Btime := by
      have : 2 * ((11000000 * Cs + 40 * Crep + 40 * Capp + 17000000) * Btime) + 1200 * Btime =
          (22000000 * Cs + 80 * Crep + 80 * Capp + 34001200) * Btime := by ring
      rw [this]; exact Nat.mul_le_mul_right Btime (by clear * -; omega)
    omega
  · unfold tmStage1PackFlat
    change (TM2Spec.comp mWithTail (tmListReverse natEnc)).spaceOf (P, kv) ≤
      (30000000 * Cs + 100 * Crep + 100 * Capp + 40000000) * Bspace
    have h := tm2Spec_comp_spaceOf_le mWithTail (tmListReverse natEnc) (P, kv)
    dsimp only at h; dsimp only [scanRes] at h hrev_s hmWT_o hrev_o
    have hle : (800 * Cs + 4 * Crep + 16 * Capp + 11000) * Bspace + 1200 * Bspace ≤
        (30000000 * Cs + 100 * Crep + 100 * Capp + 40000000) * Bspace := by
      have : (800 * Cs + 4 * Crep + 16 * Capp + 11000) * Bspace + 1200 * Bspace =
          (800 * Cs + 4 * Crep + 16 * Capp + 12200) * Bspace := by ring
      rw [this]; exact Nat.mul_le_mul_right Bspace (by clear * -; omega)
    omega

end PrimeFinTM2.TM2.CompressedConvolution
