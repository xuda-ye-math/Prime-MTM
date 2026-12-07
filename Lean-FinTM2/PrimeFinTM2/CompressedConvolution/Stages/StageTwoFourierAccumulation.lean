/-
Copyright (c) 2026 Prime-MTM Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrimeFinTM2.CompressedConvolution.Stages.StageOneAssembly

/-!
# Stage 2: Sparse Horizontal-Compressed Fourier-Space Accumulation on `Turing.FinTM2`

Implements Stage 2 of Lemma 9 (Eq. (4.10)) and Remark 4 (multi-pair Fourier-space accumulation
across `K` shifted pairs sharing a shift `x₀` before a single Stage 3 + Stage 4) on `TM2Spec`:

1. `tmStage2PackUTags` & `tmStage2PackUFlat`: extracts the `r₁ ≤ ρ(W₁)` occupied residue classes
   `α < W₁` and packs their degree-`< Q` polynomials `U_α(X)` from Stage-1 `(uTags, uSlice)` in one
   linear pass.
2. `tmStage2BuildV01`: builds both `V_{α, t, 0}(X)` and `V_{α, t, 1}(X)` simultaneously in a
   single linear scan over `(vTags, vSlice)` using on-the-fly channel evaluation `tmChannelPhi`.
3. `tmPolyMulFxScaledPair M`: computes `fxShiftR B (U_α * V_0) + X * fxShiftR B (U_α * V_1)` via
   two calls to `tmPolyMulFx M`.
4. `tmConvStage2NodePair M` & `tmConvStage2Accum M`: accumulates `Z_{t, k}(X)` across all occupied
   `α` and all `K` Stage-1 pair evaluations, proven identically equal to `stage2AccumCoeff`
   under Kronecker non-overflow bounds, with explicit Lemma 9 / Remark 4 time and space bounds.
-/

namespace PrimeFinTM2.TM2.CompressedConvolution

open Turing
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

attribute [local irreducible] tmPolyMulFx tmEvalChannelPhi tmChannelPhi tmFxAdd tmFxAddLists
  TM2Spec.cond TM2Spec.comp TM2Spec.pair TM2Spec.fst TM2Spec.snd TM2Spec.const TM2Spec.id

/-! ## Section 1: Pure Stage 2 Functions & Exact Equivalence to `stage2AccumCoeff` -/

/-- Step function for `stage2PackUTags`: extracts strictly ascending distinct `α = tag / Q`. -/
def stage2PackUTagStep (q : (ℕ × (Bool × ℕ)) × ℕ) : List ℕ × (ℕ × (Bool × ℕ)) :=
  let Q := q.1.1; let hasCur := q.1.2.1; let curAlpha := q.1.2.2
  let α := q.2 / Q
  if !hasCur then ([α], (Q, (true, α)))
  else if α = curAlpha then ([], (Q, (true, curAlpha)))
  else ([α], (Q, (true, α)))

def stage2PackUTags (Q : ℕ) (uTags : List ℕ) : List ℕ :=
  (PrimeCounting.listScanRev stage2PackUTagStep (Q, (false, 0)) uTags).2.reverse

/-- Step function for `stage2PackUFlat`: emits flat length-`r1 * Q` complex coefficients in reverse. -/
def stage2PackUFlatStep (q : (ℕ × (Bool × (ℕ × ℕ))) × (ℕ × FxComplex)) :
    List FxComplex × (ℕ × (Bool × (ℕ × ℕ))) :=
  let Q := q.1.1; let hasCur := q.1.2.1; let curAlpha := q.1.2.2.1; let nextI := q.1.2.2.2
  let α := q.2.1 / Q; let i := q.2.1 % Q; let val := q.2.2
  if !hasCur then
    (val :: List.replicate i (0, 0), (Q, (true, (α, i + 1))))
  else if α = curAlpha then
    (val :: List.replicate (i - nextI) (0, 0), (Q, (true, (curAlpha, i + 1))))
  else
    (val :: List.replicate ((Q - nextI) + i) (0, 0), (Q, (true, (α, i + 1))))

def stage2PackUFlat (Q : ℕ) (uPairs : List (ℕ × FxComplex)) : List FxComplex :=
  let res := PrimeCounting.listScanRev stage2PackUFlatStep (Q, (false, (0, 0))) uPairs
  let withTail := if res.1.2.1 then List.replicate (Q - res.1.2.2.2) (0, 0) ++ res.2 else res.2
  withTail.reverse

/-- Exact specification of `stage2PackUTags` and `stage2PackUFlat`:
for strictly ascending `uTags` (`< Q * W1`) and `uSlice` of equal length, `alphas` is the
strictly ascending list of occupied `α = tag / Q < W1`, `uFlat` has length `alphas.length * Q`,
and chunk `idx` of `uFlat` equals `stage2BuildU W1 Q F_k (alphas.getD idx 0)`! -/
lemma stage2PackU_spec {W1 Q : ℕ} (hW1 : 1 ≤ W1) (hQ : 1 ≤ Q)
    (uTags : List ℕ) (uSlice : List FxComplex)
    (hpw : uTags.Pairwise (· < ·))
    (hlt : ∀ t ∈ uTags, t < Q * W1)
    (hlen : uSlice.length = uTags.length) :
    let alphas := stage2PackUTags Q uTags
    let uFlat := stage2PackUFlat Q (uTags.zip uSlice)
    let F_k : ℕ → FxComplex := fun u => stage1Lookup uTags uSlice (stage1Tag true W1 Q u)
    alphas.Pairwise (· < ·) ∧
    (∀ α ∈ alphas, α < W1) ∧
    (∀ t ∈ uTags, t / Q ∈ alphas) ∧
    (∀ α ∈ alphas, ∃ t ∈ uTags, t / Q = α) ∧
    uFlat.length = alphas.length * Q ∧
    (∀ idx < alphas.length,
      (chunkExactFast alphas.length Q uFlat).getD idx [] =
        stage2BuildU W1 Q F_k (alphas.getD idx 0)) ∧
    (∀ α < W1, α ∉ alphas → stage2BuildU W1 Q F_k α = List.replicate Q (0, 0)) := by
  -- Helper: lookup by key in a list of `(ℕ × FxComplex)` pairs
  let pairLookup : List (ℕ × FxComplex) → ℕ → FxComplex := fun ps k =>
    stage1Lookup (ps.map Prod.fst) (ps.map Prod.snd) k
  have hzip_fst : (uTags.zip uSlice).map Prod.fst = uTags := by
    rw [List.map_fst_zip]; simp [hlen]
  have hzip_snd : (uTags.zip uSlice).map Prod.snd = uSlice := by
    rw [List.map_snd_zip]; simp [hlen]
  -- 1. Generalized induction for `stage2PackUTags`
  have hTagGen : ∀ (xs : List ℕ) (hasCur : Bool) (curA : ℕ),
      xs.Pairwise (· < ·) →
      (hasCur = true → ∀ t ∈ xs, curA ≤ t / Q) →
      let out := (PrimeCounting.listScanRev stage2PackUTagStep (Q, (hasCur, curA)) xs).2.reverse
      out.Pairwise (· < ·) ∧
      (hasCur = true → ∀ α ∈ out, curA < α) ∧
      (∀ α ∈ out, ∃ t ∈ xs, t / Q = α) ∧
      (∀ t ∈ xs, (hasCur = true ∧ t / Q = curA) ∨ t / Q ∈ out) := by
    intro xs; induction xs with
    | nil => intro hasCur curA _ _; simp [PrimeCounting.listScanRev]
    | cons x rest ih =>
      intro hasCur curA hpw_x hcur
      obtain ⟨hx_lt, hpw_r⟩ := List.pairwise_cons.mp hpw_x
      have hdiv_le : ∀ t ∈ rest, x / Q ≤ t / Q := fun t ht => Nat.div_le_div_right (le_of_lt (hx_lt t ht))
      cases hasCur
      · have hih := ih true (x / Q) hpw_r (fun _ t ht => hdiv_le t ht)
        dsimp only at hih ⊢
        simp only [PrimeCounting.listScanRev, stage2PackUTagStep, Bool.not_false, ↓reduceIte,
          List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        refine ⟨List.pairwise_cons.mpr ⟨hih.2.1 rfl, hih.1⟩, (fun h => by cases h), ?_, ?_⟩
        · intro α hα; rcases List.mem_cons.mp hα with rfl | hα'
          · exact ⟨x, List.mem_cons_self .., rfl⟩
          · obtain ⟨t, ht, hteq⟩ := hih.2.2.1 α hα'; exact ⟨t, List.mem_cons_of_mem x ht, hteq⟩
        · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
          · exact Or.inr (List.mem_cons_self ..)
          · rcases hih.2.2.2 t ht' with ⟨_, heq⟩ | hmem
            · exact Or.inr (heq ▸ List.mem_cons_self ..)
            · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · have hx_ge : curA ≤ x / Q := hcur rfl x (List.mem_cons_self ..)
        by_cases heq : x / Q = curA
        · have hih := ih true curA hpw_r (fun _ t ht => le_trans (by omega) (hdiv_le t ht))
          dsimp only at hih ⊢
          simp only [PrimeCounting.listScanRev, stage2PackUTagStep, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, heq, List.append_nil]
          refine ⟨hih.1, (fun _ => hih.2.1 rfl), ?_, ?_⟩
          · intro α hα; obtain ⟨t, ht, hteq⟩ := hih.2.2.1 α hα; exact ⟨t, List.mem_cons_of_mem x ht, hteq⟩
          · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
            · exact Or.inl ⟨trivial, heq⟩
            · simpa using hih.2.2.2 t ht'
        · have hih := ih true (x / Q) hpw_r (fun _ t ht => hdiv_le t ht)
          dsimp only at hih ⊢
          simp only [PrimeCounting.listScanRev, stage2PackUTagStep, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, heq, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append]
          refine ⟨List.pairwise_cons.mpr ⟨hih.2.1 rfl, hih.1⟩, ?_, ?_, ?_⟩
          · intro _ α hα; rcases List.mem_cons.mp hα with rfl | hα'
            · omega
            · exact lt_trans (by omega) (hih.2.1 rfl α hα')
          · intro α hα; rcases List.mem_cons.mp hα with rfl | hα'
            · exact ⟨x, List.mem_cons_self .., rfl⟩
            · obtain ⟨t, ht, hteq⟩ := hih.2.2.1 α hα'; exact ⟨t, List.mem_cons_of_mem x ht, hteq⟩
          · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
            · exact Or.inr (List.mem_cons_self ..)
            · rcases hih.2.2.2 t ht' with ⟨_, hteq⟩ | hmem
              · exact Or.inr (hteq ▸ List.mem_cons_self ..)
              · exact Or.inr (List.mem_cons_of_mem _ hmem)
  have hT := hTagGen uTags false 0 hpw (fun h => by cases h)
  dsimp only at hT
  have htags_pw : (stage2PackUTags Q uTags).Pairwise (· < ·) := hT.1
  have htags_lt : ∀ α ∈ stage2PackUTags Q uTags, α < W1 := by
    intro α hα; obtain ⟨t, ht, rfl⟩ := hT.2.2.1 α hα
    exact Nat.div_lt_of_lt_mul (hlt t ht)
  have htags_mem : ∀ t ∈ uTags, t / Q ∈ stage2PackUTags Q uTags := fun t ht => by
    rcases hT.2.2.2 t ht with ⟨hc, _⟩ | hmem
    · cases hc
    · exact hmem
  have htags_ex : ∀ α ∈ stage2PackUTags Q uTags, ∃ t ∈ uTags, t / Q = α := hT.2.2.1
  -- 2. Generalized induction for `stage2PackUFlat` showing exact equality to `specFlat`!
  let specFlat : List ℕ → List (ℕ × FxComplex) → List FxComplex := fun alphas ps =>
    alphas.flatMap fun α => (List.range Q).map fun i => pairLookup ps (α * Q + i)
  have hlookup_nil : ∀ k, pairLookup [] k = (0, 0) := fun _ => rfl
  have hlookup_cons : ∀ (p : ℕ × FxComplex) (ps : List (ℕ × FxComplex)) (k : ℕ),
      pairLookup (p :: ps) k = if p.1 = k then p.2 else pairLookup ps k := fun p ps k => by
    simp only [pairLookup, List.map_cons, stage1Lookup]
  have hlookup_none : ∀ (ps : List (ℕ × FxComplex)) (k : ℕ),
      (∀ p ∈ ps, p.1 ≠ k) → pairLookup ps k = (0, 0) := by
    intro ps; induction ps with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro k hne
      rw [hlookup_cons]
      have h1 : p.1 ≠ k := hne p (List.mem_cons_self ..)
      simp only [h1, ↓reduceIte]
      exact ih k fun q hq => hne q (List.mem_cons_of_mem p hq)
  have hrep_zero : ∀ (m : ℕ), List.replicate m ((0, 0) : FxComplex) =
      (List.range m).map (fun _ => ((0, 0) : FxComplex)) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ', List.range_succ, List.map_append, List.map_singleton, ih]
  have hFlatGen : ∀ (ps : List (ℕ × FxComplex)) (hasCur : Bool) (curA nextI : ℕ),
      (ps.map Prod.fst).Pairwise (· < ·) →
      (hasCur = true → nextI ≤ Q ∧ ∀ p ∈ ps, curA * Q + nextI ≤ p.1) →
      let res := PrimeCounting.listScanRev stage2PackUFlatStep (Q, (hasCur, (curA, nextI))) ps
      let withTail := if res.1.2.1 then List.replicate (Q - res.1.2.2.2) (0, 0) ++ res.2 else res.2
      let newAlphas := (PrimeCounting.listScanRev stage2PackUTagStep (Q, (hasCur, curA)) (ps.map Prod.fst)).2.reverse
      withTail.reverse =
        (if hasCur then (List.range (Q - nextI)).map (fun d => pairLookup ps (curA * Q + (nextI + d))) else []) ++
        specFlat newAlphas ps := by
    intro ps; induction ps with
    | nil =>
      intro hasCur curA nextI _ _
      cases hasCur
      · simp [PrimeCounting.listScanRev, specFlat]
      · simp only [PrimeCounting.listScanRev, List.map_nil, List.reverse_nil, ↓reduceIte,
          List.append_nil, List.reverse_replicate, specFlat, List.flatMap_nil]
        rw [hrep_zero]
        refine List.map_congr_left fun d _ => ?_
        rfl
    | cons p rest ih =>
      intro hasCur curA nextI hpw_p hcur
      rcases p with ⟨k0, v0⟩
      simp only [List.map_cons] at hpw_p ⊢
      obtain ⟨hk_lt, hpw_r⟩ := List.pairwise_cons.mp hpw_p
      set α0 := k0 / Q
      set i0 := k0 % Q
      have hi0_lt : i0 < Q := Nat.mod_lt k0 hQ
      have hk0_eq : α0 * Q + i0 = k0 := by
        dsimp only [α0, i0]; rw [Nat.mul_comm]; exact Nat.div_add_mod k0 Q
      have hrest_ge : ∀ q ∈ rest, α0 * Q + (i0 + 1) ≤ q.1 := by
        intro q hq
        have hq_mem : q.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨q, hq, rfl⟩
        have := hk_lt q.1 hq_mem
        omega
      have hih := ih true α0 (i0 + 1) hpw_r (fun _ => ⟨by omega, hrest_ge⟩)
      dsimp only at hih
      have hspec_cons : ∀ (ts : List ℕ), (∀ t ∈ ts, α0 < t) →
          specFlat ts ((k0, v0) :: rest) = specFlat ts rest := by
        intro ts hts; dsimp only [specFlat]
        refine List.flatMap_congr fun t ht => List.map_congr_left fun i _ => ?_
        rw [hlookup_cons]
        have ht_gt : α0 < t := hts t ht
        have hne : k0 ≠ t * Q + i := by
          have : (α0 + 1) * Q ≤ t * Q := Nat.mul_le_mul_right Q ht_gt
          have : (α0 + 1) * Q = α0 * Q + Q := by ring
          omega
        simp [hne]
      have htail_cons :
          (List.range (Q - (i0 + 1))).map (fun d => pairLookup ((k0, v0) :: rest) (α0 * Q + (i0 + 1 + d))) =
          (List.range (Q - (i0 + 1))).map (fun d => pairLookup rest (α0 * Q + (i0 + 1 + d))) := by
        refine List.map_congr_left fun d _ => ?_
        rw [hlookup_cons]
        have hne : k0 ≠ α0 * Q + (i0 + 1 + d) := by omega
        simp [hne]
      have hrange_split : ∀ (start len : ℕ) (f : ℕ → FxComplex),
          (List.range (len + 1)).map (fun d => f (start + d)) =
            f start :: (List.range len).map (fun d => f (start + 1 + d)) := by
        intro start len f
        rw [List.range_succ_eq_map, List.map_cons, add_zero]
        congr 1; rw [List.map_map]
        refine List.map_congr_left fun d _ => ?_; dsimp only [Function.comp_def]; congr 1; omega
      have hrange_add : ∀ (a b : ℕ) (f : ℕ → FxComplex),
          (List.range (a + b)).map f =
            (List.range a).map f ++ (List.range b).map (fun d => f (a + d)) := by
        intro a b f
        rw [List.range_add, List.map_append, List.map_map]; rfl
      have hzeros_before : ∀ (m : ℕ), m ≤ i0 →
          List.replicate (i0 - m) ((0, 0) : FxComplex) ++ [v0] =
            (List.range (i0 - m + 1)).map (fun d => pairLookup ((k0, v0) :: rest) (α0 * Q + (m + d))) := by
        intro m hm
        rw [hrange_add (i0 - m) 1, List.range_one, List.map_singleton]
        congr 1
        · rw [hrep_zero]
          refine List.map_congr_left fun d hd => ?_
          have hd' : d < i0 - m := List.mem_range.mp hd
          symm
          exact hlookup_none ((k0, v0) :: rest) (α0 * Q + (m + d)) (fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · dsimp only; omega
            · have := hrest_ge q hq'; omega)
        · rw [hlookup_cons]
          have heq : k0 = α0 * Q + (m + (i0 - m + 0)) := by omega
          simp [heq]
      have hTag_r := hTagGen (rest.map Prod.fst) true α0 hpw_r (fun _ t ht => by
        rcases List.mem_map.mp ht with ⟨q, hq, rfl⟩
        exact Nat.div_le_div_right (le_trans (by omega) (hrest_ge q hq)))
      have hgt_r : ∀ t ∈ (PrimeCounting.listScanRev stage2PackUTagStep (Q, (true, α0)) (rest.map Prod.fst)).2.reverse, α0 < t :=
        hTag_r.2.1 rfl
      cases hasCur
      · -- `hasCur = false`:
        have hstep_f : stage2PackUFlatStep ((Q, (false, (curA, nextI))), (k0, v0)) =
            (v0 :: List.replicate i0 (0, 0), (Q, (true, (α0, i0 + 1)))) := rfl
        have hstep_t : stage2PackUTagStep ((Q, (false, curA)), k0) = ([α0], (Q, (true, α0))) := rfl
        simp only [PrimeCounting.listScanRev, hstep_f, hstep_t, Bool.false_eq_true, ↓reduceIte,
          List.nil_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.singleton_append]
        -- Goal LHS has `(withTail_rest ++ (v0 :: replicate i0 0)).reverse`
        set res_r := PrimeCounting.listScanRev stage2PackUFlatStep (Q, (true, (α0, i0 + 1))) rest
        have hrew_if : (if res_r.1.2.1 = true then List.replicate (Q - res_r.1.2.2.2) (0, 0) ++ (res_r.2 ++ v0 :: List.replicate i0 (0, 0))
            else res_r.2 ++ v0 :: List.replicate i0 (0, 0)) =
            (if res_r.1.2.1 = true then List.replicate (Q - res_r.1.2.2.2) (0, 0) ++ res_r.2 else res_r.2) ++
              (v0 :: List.replicate i0 (0, 0)) := by
          cases res_r.1.2.1 <;> simp [List.append_assoc]
        rw [hrew_if, List.reverse_append, hih, List.reverse_cons, List.reverse_replicate]
        simp only [↓reduceIte]
        rw [← hspec_cons _ hgt_r, ← htail_cons]
        simp only [specFlat, List.flatMap_cons]
        have hQ_eq : Q = (i0 + 1) + (Q - (i0 + 1)) := by omega
        have hfull : (List.range Q).map (fun i => pairLookup ((k0, v0) :: rest) (α0 * Q + i)) =
            (List.replicate i0 (0, 0) ++ [v0]) ++
            (List.range (Q - (i0 + 1))).map (fun d => pairLookup ((k0, v0) :: rest) (α0 * Q + (i0 + 1 + d))) := by
          conv_lhs => arg 2; rw [hQ_eq]
          rw [hrange_add]
          congr 1
          have hz := hzeros_before 0 (Nat.zero_le i0)
          simp only [Nat.sub_zero, zero_add] at hz
          exact hz.symm
        simp only [hfull, List.append_assoc]
      · -- `hasCur = true`:
        obtain ⟨hni_le, hcur_ge⟩ := hcur rfl
        have hk0_ge : curA * Q + nextI ≤ k0 := hcur_ge (k0, v0) (List.mem_cons_self ..)
        have hα0_ge : curA ≤ α0 := by
          have : curA * Q ≤ k0 := by omega
          calc curA = curA * Q / Q := (Nat.mul_div_cancel curA hQ).symm
            _ ≤ k0 / Q := Nat.div_le_div_right this
        by_cases heq : α0 = curA
        · -- Same `α0 = curA`:
          have hni_le_i0 : nextI ≤ i0 := by
            have h1 : k0 = curA * Q + i0 := by
              rw [← heq]; dsimp only [α0, i0]; have := Nat.div_add_mod k0 Q; nlinarith
            omega
          have hstep_f : stage2PackUFlatStep ((Q, (true, (curA, nextI))), (k0, v0)) =
              (v0 :: List.replicate (i0 - nextI) (0, 0), (Q, (true, (curA, i0 + 1)))) := by
            simp only [stage2PackUFlatStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, α0, i0, heq]
          have hstep_t : stage2PackUTagStep ((Q, (true, curA)), k0) = ([], (Q, (true, curA))) := by
            simp only [stage2PackUTagStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, α0, heq]
          simp only [PrimeCounting.listScanRev, hstep_f, hstep_t, List.append_nil, ↓reduceIte]
          rw [← heq]
          set res_r := PrimeCounting.listScanRev stage2PackUFlatStep (Q, (true, (α0, i0 + 1))) rest
          have hrew_if : (if res_r.1.2.1 = true then List.replicate (Q - res_r.1.2.2.2) (0, 0) ++ (res_r.2 ++ v0 :: List.replicate (i0 - nextI) (0, 0))
              else res_r.2 ++ v0 :: List.replicate (i0 - nextI) (0, 0)) =
              (if res_r.1.2.1 = true then List.replicate (Q - res_r.1.2.2.2) (0, 0) ++ res_r.2 else res_r.2) ++
                (v0 :: List.replicate (i0 - nextI) (0, 0)) := by
            cases res_r.1.2.1 <;> simp [List.append_assoc]
          rw [hrew_if, List.reverse_append, hih, List.reverse_cons, List.reverse_replicate]
          simp only [↓reduceIte]
          rw [← hspec_cons _ hgt_r, ← htail_cons]
          have hQ_sub : Q - nextI = (i0 - nextI + 1) + (Q - (i0 + 1)) := by omega
          have hfull : (List.range (Q - nextI)).map (fun d => pairLookup ((k0, v0) :: rest) (α0 * Q + (nextI + d))) =
              (List.replicate (i0 - nextI) (0, 0) ++ [v0]) ++
              (List.range (Q - (i0 + 1))).map (fun d => pairLookup ((k0, v0) :: rest) (α0 * Q + (i0 + 1 + d))) := by
            conv_lhs => rw [hQ_sub, hrange_add]
            congr 1
            · exact (hzeros_before nextI hni_le_i0).symm
            · refine List.map_congr_left fun d _ => ?_; congr 1; omega
          simp only [hfull, List.append_assoc]
        · -- New `α0 > curA`:
          have hα0_gt : curA < α0 := by omega
          have hstep_f : stage2PackUFlatStep ((Q, (true, (curA, nextI))), (k0, v0)) =
              (v0 :: List.replicate ((Q - nextI) + i0) (0, 0), (Q, (true, (α0, i0 + 1)))) := by
            simp only [stage2PackUFlatStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, α0, i0, heq]
          have hstep_t : stage2PackUTagStep ((Q, (true, curA)), k0) = ([α0], (Q, (true, α0))) := by
            simp only [stage2PackUTagStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, α0, heq]
          simp only [PrimeCounting.listScanRev, hstep_f, hstep_t, ↓reduceIte, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
          set res_r := PrimeCounting.listScanRev stage2PackUFlatStep (Q, (true, (α0, i0 + 1))) rest
          have hrew_if : (if res_r.1.2.1 = true then List.replicate (Q - res_r.1.2.2.2) (0, 0) ++ (res_r.2 ++ v0 :: List.replicate ((Q - nextI) + i0) (0, 0))
              else res_r.2 ++ v0 :: List.replicate ((Q - nextI) + i0) (0, 0)) =
              (if res_r.1.2.1 = true then List.replicate (Q - res_r.1.2.2.2) (0, 0) ++ res_r.2 else res_r.2) ++
                (v0 :: List.replicate ((Q - nextI) + i0) (0, 0)) := by
            cases res_r.1.2.1 <;> simp [List.append_assoc]
          rw [hrew_if, List.reverse_append, hih, List.reverse_cons, List.reverse_replicate]
          simp only [↓reduceIte]
          rw [← hspec_cons _ hgt_r, ← htail_cons]
          simp only [specFlat, List.flatMap_cons]
          have hcur_zeros : List.replicate (Q - nextI) ((0, 0) : FxComplex) =
              (List.range (Q - nextI)).map (fun d => pairLookup ((k0, v0) :: rest) (curA * Q + (nextI + d))) := by
            rw [hrep_zero]
            refine List.map_congr_left fun d hd => ?_
            have hd' : d < Q - nextI := List.mem_range.mp hd
            symm
            exact hlookup_none ((k0, v0) :: rest) (curA * Q + (nextI + d)) (fun q hq => by
              have hq_ge : k0 ≤ q.1 := by
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact le_rfl
                · exact le_of_lt (hk_lt q.1 (List.mem_map.mpr ⟨q, hq', rfl⟩))
              have hlt1 : curA * Q + (nextI + d) < (curA + 1) * Q := by
                have : (curA + 1) * Q = curA * Q + Q := by ring
                omega
              have hle2 : (curA + 1) * Q ≤ α0 * Q := Nat.mul_le_mul_right Q hα0_gt
              omega)
          have hQ_eq : Q = (i0 + 1) + (Q - (i0 + 1)) := by omega
          have hfull : (List.range Q).map (fun i => pairLookup ((k0, v0) :: rest) (α0 * Q + i)) =
              (List.replicate i0 (0, 0) ++ [v0]) ++
              (List.range (Q - (i0 + 1))).map (fun d => pairLookup ((k0, v0) :: rest) (α0 * Q + (i0 + 1 + d))) := by
            conv_lhs => arg 2; rw [hQ_eq]
            rw [hrange_add]
            congr 1
            have hz := hzeros_before 0 (Nat.zero_le i0)
            simp only [Nat.sub_zero, zero_add] at hz
            exact hz.symm
          rw [List.replicate_add, hcur_zeros, hfull]
          simp only [List.append_assoc]
  have hFlat := hFlatGen (uTags.zip uSlice) false 0 0 (by rwa [hzip_fst]) (fun h => by cases h)
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, hzip_fst] at hFlat
  have hFlat_eq : stage2PackUFlat Q (uTags.zip uSlice) =
      (stage2PackUTags Q uTags).flatMap fun α =>
        (List.range Q).map fun i => stage1Lookup uTags uSlice (α * Q + i) := by
    simpa [stage2PackUFlat, stage2PackUTags, specFlat, pairLookup, hzip_fst, hzip_snd] using hFlat
  have hFlat_len : (stage2PackUFlat Q (uTags.zip uSlice)).length = (stage2PackUTags Q uTags).length * Q := by
    rw [hFlat_eq, List.length_flatMap]
    have hmap : ((stage2PackUTags Q uTags).map fun α =>
        ((List.range Q).map fun i => stage1Lookup uTags uSlice (α * Q + i)).length) =
        List.replicate (stage2PackUTags Q uTags).length Q := by
      refine List.ext_getElem (by simp) fun i hi _ => by simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
  -- Helper: `stage1Tag true W1 Q (i * W1 + α) = α * Q + i` when `α < W1`
  have htag_eq : ∀ α < W1, ∀ i, stage1Tag true W1 Q (i * W1 + α) = α * Q + i := by
    intro α hα i
    unfold stage1Tag
    simp only [↓reduceIte]
    have hm : (i * W1 + α) % W1 = α := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hα]
    have hd : (i * W1 + α) / W1 = i := by
      rw [add_comm, Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt hα, zero_add]
    rw [hm, hd]
  refine ⟨htags_pw, htags_lt, htags_mem, htags_ex, hFlat_len, ?_, ?_⟩
  · intro idx hidx
    rw [chunkExactFast_eq_chunkExact _ hFlat_len]
    dsimp only [chunkExact]
    rw [List.getD_eq_getElem?_getD]
    have hidx' : idx < ((List.range (stage2PackUTags Q uTags).length).map fun i =>
        ((stage2PackUFlat Q (uTags.zip uSlice)).drop (i * Q)).take Q).length := by simp [hidx]
    simp only [List.getElem?_eq_getElem hidx', Option.getD_some, List.getElem_map, List.getElem_range]
    -- Show `(uFlat.drop (idx * Q)).take Q = stage2BuildU W1 Q F_k (alphas.getD idx 0)`
    have hα_lt : (stage2PackUTags Q uTags).getD idx 0 < W1 := by
      apply htags_lt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact List.getElem_mem hidx
    refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
    · rw [List.length_take, List.length_drop, hFlat_len]
      have h1 : (idx + 1) * Q ≤ (stage2PackUTags Q uTags).length * Q := Nat.mul_le_mul_right Q hidx
      have h2 : (idx + 1) * Q = idx * Q + Q := by ring
      simp [stage2BuildU]; omega
    · simp only [stage2BuildU, List.length_map, List.length_range] at hi2
      simp only [stage2BuildU]
      rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
      -- Compute `(uFlat)[idx * Q + i]` from `hFlat_eq`
      have hflat_get : ∀ (ts : List ℕ) (f : ℕ → ℕ → FxComplex) (a b : ℕ) (ha : a < ts.length) (hb : b < Q),
          (ts.flatMap fun t => (List.range Q).map (f t)).getD (a * Q + b) (0, 0) = f (ts.getD a 0) b := by
        intro ts f; induction ts with
        | nil => intro a _ ha; simp at ha
        | cons t rest ih =>
          intro a b ha hb
          simp only [List.flatMap_cons]
          cases a with
          | zero =>
            simp only [zero_mul, zero_add, List.getD_cons_zero]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hb]),
                List.getElem?_eq_getElem (by simp [hb]), Option.getD_some, List.getElem_map, List.getElem_range]
          | succ a' =>
            have ha' : a' < rest.length := by simp at ha; omega
            have hge : ((List.range Q).map (f t)).length ≤ (a' + 1) * Q + b := by
              simp only [List.length_map, List.length_range]; nlinarith
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
            have hsub : (a' + 1) * Q + b - ((List.range Q).map (f t)).length = a' * Q + b := by
              simp only [List.length_map, List.length_range]; ring_nf; omega
            rw [hsub, ← List.getD_eq_getElem?_getD, ih a' b ha' hb, List.getD_cons_succ]
      have hidx_flat : idx * Q + i < (stage2PackUFlat Q (uTags.zip uSlice)).length := by
        rw [hFlat_len]
        have h1 : (idx + 1) * Q ≤ (stage2PackUTags Q uTags).length * Q := Nat.mul_le_mul_right Q hidx
        have h2 : (idx + 1) * Q = idx * Q + Q := by ring
        omega
      have hget_eq : (stage2PackUFlat Q (uTags.zip uSlice))[idx * Q + i] =
          (stage2PackUFlat Q (uTags.zip uSlice)).getD (idx * Q + i) (0, 0) := by
        simp [List.getD_eq_getElem?_getD, hidx_flat]
      rw [hget_eq, hFlat_eq, hflat_get _ (fun α i => stage1Lookup uTags uSlice (α * Q + i)) idx i hidx hi2]
      rw [htag_eq _ hα_lt i]
  · intro α hα hnot
    dsimp only [stage2BuildU]
    rw [hrep_zero]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < Q := List.mem_range.mp hi
    rw [htag_eq α hα i]
    have hnot_mem : α * Q + i ∉ uTags := by
      intro hmem
      have hdiv := htags_mem (α * Q + i) hmem
      have hd : (α * Q + i) / Q = α := by
        rw [add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hi', zero_add]
      rw [hd] at hdiv; exact hnot hdiv
    -- `stage1Lookup uTags uSlice k = (0, 0)` when `k ∉ uTags`
    have hlook0 : ∀ (ks : List ℕ) (vs : List FxComplex) (k : ℕ), k ∉ ks → stage1Lookup ks vs k = (0, 0) := by
      intro ks; induction ks with
      | nil => intro vs k _; cases vs <;> rfl
      | cons k' rest ih =>
        intro vs k hnm
        cases vs with
        | nil => rfl
        | cons v vs' =>
          have hne : k' ≠ k := fun h => hnm (h ▸ List.mem_cons_self ..)
          simp only [stage1Lookup, hne, ↓reduceIte]
          exact ih vs' k fun h => hnm (List.mem_cons_of_mem k' h)
    exact hlook0 uTags uSlice (α * Q + i) hnot_mem

/-- Context for `stage2BuildV01`: `(((W1, Q), (B1, R2)), ((P_f2, t), α))`. -/
abbrev Stage2VCtx := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)
abbrev stage2VCtxEnc : Stage2VCtx → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc natEnc)

/-- State for `stage2BuildV01` scan: `(ctx, (curJ, (acc0, acc1)))`. -/
abbrev Stage2VSt := Stage2VCtx × (ℕ × (FxComplex × FxComplex))
abbrev stage2VStEnc : Stage2VSt → List Bool :=
  pairBitEnc stage2VCtxEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc fxComplexEnc))

/-- Step function for `stage2BuildV01`: single pass over ascending `(vTag, val)` pairs accumulating
both `η = 0` and `η = 1` coefficients for each `j < Q` simultaneously. -/
def stage2BuildVStep (q : Stage2VSt × (ℕ × FxComplex)) : List (FxComplex × FxComplex) × Stage2VSt :=
  let ctx := q.1.1
  let W1 := ctx.1.1.1; let B1 := ctx.1.2.1; let R2 := ctx.1.2.2
  let P_f2 := ctx.2.1.1; let t := ctx.2.1.2; let α := ctx.2.2
  let curJ := q.1.2.1; let acc0 := q.1.2.2.1; let acc1 := q.1.2.2.2
  let vTag := q.2.1; let val := q.2.2
  let j := vTag / W1; let β := vTag % W1
  let s := α + β
  let isCarry := decide (W1 ≤ s)
  let w := if isCarry then s - W1 else s
  let b := channelPhi B1 R2 P_f2 t w
  let d0 : FxComplex := if b then (if isCarry then (0, 0) else val) else (0, 0)
  let d1 : FxComplex := if b then (if isCarry then val else (0, 0)) else (0, 0)
  if j = curJ then
    ([], (ctx, (curJ, (fxAdd acc0 d0, fxAdd acc1 d1))))
  else
    (List.replicate (j - curJ - 1) ((0, 0), (0, 0)) ++ [(acc0, acc1)],
      (ctx, (j, (d0, d1))))

/-- Pure Stage-2 builder for `(V_{α, t, 0}, V_{α, t, 1})` from sparse `(vTags, vSlice)`. -/
def stage2BuildV01Pairs (ctx : Stage2VCtx) (vPairs : List (ℕ × FxComplex)) : List (FxComplex × FxComplex) :=
  let Q := ctx.1.1.2
  let res := PrimeCounting.listScanRev stage2BuildVStep (ctx, (0, ((0, 0), (0, 0)))) vPairs
  let curJ := res.1.2.1
  let acc := res.1.2.2
  (List.replicate (Q - 1 - curJ) ((0, 0), (0, 0)) ++ (acc :: res.2)).reverse

def stage2BuildV01 (ctx : Stage2VCtx) (vPairs : List (ℕ × FxComplex)) : List FxComplex × List FxComplex :=
  let ps := stage2BuildV01Pairs ctx vPairs
  (ps.map Prod.fst, ps.map Prod.snd)

/-- Exact specification of `stage2BuildV01`: matches `(stage2BuildV ... 0, stage2BuildV ... 1)`
identically on every strictly ascending `vTags` (`< Q * W1`)! -/
lemma stage2BuildV01_spec {W1 Q B1 R2 P_f2 t α : ℕ} (hW1 : 1 ≤ W1) (hQ : 1 ≤ Q) (hα : α < W1)
    (vTags : List ℕ) (vSlice : List FxComplex)
    (hpw : vTags.Pairwise (· < ·))
    (hlt : ∀ v ∈ vTags, v < Q * W1)
    (hlen : vSlice.length = vTags.length) :
    let ctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), α))
    let G_k : ℕ → FxComplex := fun v => stage1Lookup vTags vSlice v
    stage2BuildV01 ctx (vTags.zip vSlice) =
      (stage2BuildV W1 Q B1 R2 P_f2 t G_k α 0, stage2BuildV W1 Q B1 R2 P_f2 t G_k α 1) := by
  set ctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), α))
  -- Helper: `fxAdd` on pair of `FxComplex`
  let pAdd : (FxComplex × FxComplex) → (FxComplex × FxComplex) → (FxComplex × FxComplex) :=
    fun a b => (fxAdd a.1 b.1, fxAdd a.2 b.2)
  have hpAdd_zero_r : ∀ a, pAdd a ((0, 0), (0, 0)) = a := fun ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ => by
    simp [pAdd, fxAdd]
  have hpAdd_zero_l : ∀ a, pAdd ((0, 0), (0, 0)) a = a := fun ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ => by
    simp [pAdd, fxAdd]
  have hpAdd_assoc : ∀ a b c, pAdd (pAdd a b) c = pAdd a (pAdd b c) := fun a b c => by
    simp only [pAdd, fxAdd]; ext <;> ring
  have hcontrib : ∀ (β : ℕ) (val : FxComplex), β < W1 →
      let s := α + β
      let isCarry := decide (W1 ≤ s)
      let w := if isCarry then s - W1 else s
      let b := channelPhi B1 R2 P_f2 t w
      (if b then (if isCarry then ((0, 0) : FxComplex) else val) else (0, 0),
       if b then (if isCarry then val else ((0, 0) : FxComplex)) else (0, 0)) =
      (if (α + β) / W1 = 0 ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then val else (0, 0),
       if (α + β) / W1 = 1 ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then val else (0, 0)) := by
    intro β val hβ
    by_cases hltW : α + β < W1
    · have hnot : ¬ (W1 ≤ α + β) := by omega
      have hdiv : (α + β) / W1 = 0 := Nat.div_eq_of_lt hltW
      have hmod : (α + β) % W1 = α + β := Nat.mod_eq_of_lt hltW
      simp [hnot, hdiv, hmod]
    · have hge : W1 ≤ α + β := by omega
      have hlt2 : α + β < 2 * W1 := by omega
      have hdiv : (α + β) / W1 = 1 := by
        have h1 : α + β = W1 + (α + β - W1) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_div_left _ hW1, Nat.div_eq_of_lt (by omega)]
      have hmod : (α + β) % W1 = α + β - W1 := by
        have h1 : α + β = W1 + (α + β - W1) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp [hge, hdiv, hmod]
  -- Pair contribution for a single `(vTag, val)` at index `j`:
  let elemTerm : ℕ → (ℕ × FxComplex) → FxComplex × FxComplex := fun j p =>
    if p.1 / W1 = j then
      let β := p.1 % W1
      (if (α + β) / W1 = 0 ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then p.2 else (0, 0),
       if (α + β) / W1 = 1 ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then p.2 else (0, 0))
    else ((0, 0), (0, 0))
  let listSumJ : List (ℕ × FxComplex) → ℕ → FxComplex × FxComplex := fun ps j =>
    ps.foldl (fun acc p => pAdd acc (elemTerm j p)) ((0, 0), (0, 0))
  have hfold_shift : ∀ (ps : List (ℕ × FxComplex)) (acc : FxComplex × FxComplex) (j : ℕ),
      ps.foldl (fun a p => pAdd a (elemTerm j p)) acc = pAdd acc (listSumJ ps j) := by
    intro ps; induction ps with
    | nil => intro acc j; simp [listSumJ, hpAdd_zero_r]
    | cons p rest ih =>
      intro acc j
      simp only [listSumJ, List.foldl_cons, hpAdd_zero_l]
      rw [ih (pAdd acc (elemTerm j p)) j, ih (elemTerm j p) j, hpAdd_assoc]
  have hlistSumJ_zero : ∀ (ps : List (ℕ × FxComplex)) (j : ℕ),
      (∀ p ∈ ps, p.1 / W1 ≠ j) → listSumJ ps j = ((0, 0), (0, 0)) := by
    intro ps; induction ps with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro j hne
      simp only [listSumJ, List.foldl_cons, hpAdd_zero_l]
      have h1 : p.1 / W1 ≠ j := hne p (List.mem_cons_self ..)
      have he : elemTerm j p = ((0, 0), (0, 0)) := by simp [elemTerm, h1]
      rw [he]
      exact ih j fun q hq => hne q (List.mem_cons_of_mem p hq)
  -- Generalized scan invariant!
  have hScanGen : ∀ (ps : List (ℕ × FxComplex)) (curJ : ℕ) (acc : FxComplex × FxComplex),
      curJ < Q →
      (ps.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ ps, curJ ≤ p.1 / W1 ∧ p.1 / W1 < Q) →
      let res := PrimeCounting.listScanRev stage2BuildVStep (ctx, (curJ, acc)) ps
      (List.replicate (Q - 1 - res.1.2.1) ((0, 0), (0, 0)) ++ (res.1.2.2 :: res.2)).reverse =
        pAdd acc (listSumJ ps curJ) ::
        (List.range (Q - 1 - curJ)).map (fun d => listSumJ ps (curJ + 1 + d)) := by
    intro ps; induction ps with
    | nil =>
      intro curJ acc hcur _ _
      simp only [PrimeCounting.listScanRev, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.reverse_replicate, listSumJ, List.foldl_nil, hpAdd_zero_r]
      congr 1
      have hrep : ∀ m, List.replicate m (((0, 0) : FxComplex), ((0, 0) : FxComplex)) =
          (List.range m).map (fun _ => ((0, 0), (0, 0))) := by
        intro m; induction m with
        | zero => rfl
        | succ m ih' => rw [List.replicate_succ', List.range_succ, List.map_append, List.map_singleton, ih']
      exact hrep (Q - 1 - curJ)
    | cons p rest ih =>
      intro curJ acc hcur hpw_p hrange
      rcases p with ⟨vTag, val⟩
      simp only [List.map_cons] at hpw_p
      obtain ⟨hv_lt, hpw_r⟩ := List.pairwise_cons.mp hpw_p
      have hp_rg := hrange (vTag, val) (List.mem_cons_self ..)
      dsimp only at hp_rg
      set j := vTag / W1
      set β := vTag % W1
      have hβ_lt : β < W1 := Nat.mod_lt vTag hW1
      have hrest_rg : ∀ q ∈ rest, j ≤ q.1 / W1 ∧ q.1 / W1 < Q := by
        intro q hq
        have hq_lt := hv_lt q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        exact ⟨Nat.div_le_div_right (le_of_lt hq_lt), (hrange q (List.mem_cons_of_mem _ hq)).2⟩
      have hd_eq := hcontrib β val hβ_lt
      dsimp only at hd_eq
      set dpair : FxComplex × FxComplex :=
        (if (α + β) / W1 = 0 ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then val else (0, 0),
         if (α + β) / W1 = 1 ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then val else (0, 0))
      have helem_j : elemTerm j (vTag, val) = dpair := by simp [elemTerm, j, β, dpair]
      have hlistSum_cons : ∀ j', listSumJ ((vTag, val) :: rest) j' =
          if j = j' then pAdd dpair (listSumJ rest j') else listSumJ rest j' := by
        intro j'; simp only [listSumJ, List.foldl_cons, hpAdd_zero_l]
        by_cases hj : j = j'
        · simp only [hj, ↓reduceIte, elemTerm, j, β, dpair]
          rw [hfold_shift]
        · have : elemTerm j' (vTag, val) = ((0, 0), (0, 0)) := by simp [elemTerm, j, hj]
          simp only [hj, ↓reduceIte, this]
      by_cases hj : j = curJ
      · -- Same `j = curJ`:
        have hstep : stage2BuildVStep ((ctx, (curJ, acc)), (vTag, val)) =
            ([], (ctx, (curJ, pAdd acc dpair))) := by
          unfold stage2BuildVStep
          dsimp only [ctx]
          have hj' : vTag / W1 = curJ := hj
          have hβ' : vTag % W1 = β := rfl
          rw [hj', hβ']
          simp only [↓reduceIte, pAdd, dpair]
          have hd1 := congrArg Prod.fst hd_eq
          have hd2 := congrArg Prod.snd hd_eq
          dsimp only at hd1 hd2
          rw [hd1, hd2]
        have hih := ih curJ (pAdd acc dpair) hcur hpw_r (by simpa [hj] using hrest_rg)
        simp only [PrimeCounting.listScanRev, hstep, List.append_nil]
        rw [hih, hlistSum_cons curJ, hpAdd_assoc]
        simp only [hj, ↓reduceIte]
        congr 1
        refine List.map_congr_left fun d _ => ?_
        have hne : j ≠ curJ + 1 + d := by omega
        rw [hlistSum_cons (curJ + 1 + d)]
        simp only [hne, ↓reduceIte]
      · -- Advancing `curJ < j < Q`:
        have hj_gt : curJ < j := by omega
        have hstep : stage2BuildVStep ((ctx, (curJ, acc)), (vTag, val)) =
            (List.replicate (j - curJ - 1) ((0, 0), (0, 0)) ++ [acc], (ctx, (j, dpair))) := by
          unfold stage2BuildVStep
          dsimp only [ctx]
          have hj' : vTag / W1 = j := rfl
          have hβ' : vTag % W1 = β := rfl
          rw [hj', hβ']
          simp only [hj, ↓reduceIte, dpair]
          have hd1 := congrArg Prod.fst hd_eq
          have hd2 := congrArg Prod.snd hd_eq
          dsimp only at hd1 hd2
          rw [hd1, hd2]
        have hih := ih j dpair hp_rg.2 hpw_r hrest_rg
        simp only [PrimeCounting.listScanRev, hstep]
        set res_r := PrimeCounting.listScanRev stage2BuildVStep (ctx, (j, dpair)) rest
        have hassoc : List.replicate (Q - 1 - res_r.1.2.1) ((0, 0), (0, 0)) ++
            res_r.1.2.2 :: (res_r.2 ++ (List.replicate (j - curJ - 1) ((0, 0), (0, 0)) ++ [acc])) =
            (List.replicate (Q - 1 - res_r.1.2.1) ((0, 0), (0, 0)) ++ res_r.1.2.2 :: res_r.2) ++
              (List.replicate (j - curJ - 1) ((0, 0), (0, 0)) ++ [acc]) := by
          simp [List.append_assoc]
        rw [hassoc, List.reverse_append, hih, List.reverse_append, List.reverse_singleton,
            List.reverse_replicate, List.singleton_append, List.cons_append]
        have hcur_zero : listSumJ ((vTag, val) :: rest) curJ = ((0, 0), (0, 0)) := by
          exact hlistSumJ_zero _ curJ fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hj
            · have := (hrest_rg q hq').1; omega
        rw [hcur_zero, hpAdd_zero_r]
        congr 1
        -- Split `range (Q - 1 - curJ)` at `(j - curJ - 1) + 1 + (Q - 1 - j)`:
        have hsplit : Q - 1 - curJ = (j - curJ - 1) + (1 + (Q - 1 - j)) := by omega
        conv_rhs => rw [hsplit, List.range_add, List.map_append]
        congr 1
        · have hrep : ∀ m, List.replicate m (((0, 0) : FxComplex), ((0, 0) : FxComplex)) =
              (List.range m).map (fun _ => ((0, 0), (0, 0))) := by
            intro m; induction m with
            | zero => rfl
            | succ m ih' => rw [List.replicate_succ', List.range_succ, List.map_append, List.map_singleton, ih']
          rw [hrep]
          refine List.map_congr_left fun d hd => ?_
          have hd' : d < j - curJ - 1 := List.mem_range.mp hd
          symm
          exact hlistSumJ_zero _ (curJ + 1 + d) fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · dsimp only [j] at *; omega
            · have := (hrest_rg q hq').1; omega
        · rw [List.map_map, List.range_add, List.map_append, List.range_one, List.map_singleton, List.singleton_append]
          dsimp only [Function.comp_def]
          have hj_eq : curJ + 1 + (j - curJ - 1 + 0) = j := by omega
          rw [hj_eq, hlistSum_cons j]
          simp only [↓reduceIte]
          congr 1
          rw [List.map_map]
          refine List.map_congr_left fun d _ => ?_
          dsimp only [Function.comp_def]
          have hidx_eq : curJ + 1 + (j - curJ - 1 + (1 + d)) = j + 1 + d := by omega
          have hne : j ≠ j + 1 + d := by omega
          rw [hidx_eq, hlistSum_cons (j + 1 + d)]
          simp only [hne, ↓reduceIte]
  have hzip_fst : (vTags.zip vSlice).map Prod.fst = vTags := by rw [List.map_fst_zip]; simp [hlen]
  have hzip_snd : (vTags.zip vSlice).map Prod.snd = vSlice := by rw [List.map_snd_zip]; simp [hlen]
  have hMain := hScanGen (vTags.zip vSlice) 0 ((0, 0), (0, 0)) hQ (by rwa [hzip_fst]) (fun p hp => by
    have hp1 : p.1 ∈ vTags := hzip_fst ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
    exact ⟨Nat.zero_le _, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt p.1 hp1)⟩)
  dsimp only [stage2BuildV01Pairs] at hMain ⊢
  rw [hpAdd_zero_l] at hMain
  have hPairs_eq : stage2BuildV01Pairs ctx (vTags.zip vSlice) =
      (List.range Q).map (listSumJ (vTags.zip vSlice)) := by
    dsimp only [stage2BuildV01Pairs]
    rw [hMain]
    have hQ1 : Q = (Q - 1) + 1 := by omega
    conv_rhs => rw [hQ1, List.range_succ_eq_map, List.map_cons]
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun d _ => ?_
    dsimp only [Function.comp_def]; congr 1; omega
  -- Connect `listSumJ (vTags.zip vSlice) j` to `(stage2BuildV ... 0)[j]` and `(stage2BuildV ... 1)[j]`!
  have hListSum_eq_finset : ∀ j < Q,
      (listSumJ (vTags.zip vSlice) j).1 =
        (Finset.range W1).fold fxAdd (0, 0) (fun β =>
          if (α + β) / W1 = 0 ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then
            stage1Lookup vTags vSlice (j * W1 + β)
          else (0, 0)) ∧
      (listSumJ (vTags.zip vSlice) j).2 =
        (Finset.range W1).fold fxAdd (0, 0) (fun β =>
          if (α + β) / W1 = 1 ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then
            stage1Lookup vTags vSlice (j * W1 + β)
          else (0, 0)) := by
    intro j _
    -- Prove by induction on `(ks, vs)` with `ks.Pairwise (· < ·)` and `vs.length = ks.length`!
    have hGen : ∀ (ks : List ℕ) (vs : List FxComplex),
        ks.Pairwise (· < ·) → vs.length = ks.length →
        (listSumJ (ks.zip vs) j).1 =
          (Finset.range W1).fold fxAdd (0, 0) (fun β =>
            if (α + β) / W1 = 0 ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then
              stage1Lookup ks vs (j * W1 + β)
            else (0, 0)) ∧
        (listSumJ (ks.zip vs) j).2 =
          (Finset.range W1).fold fxAdd (0, 0) (fun β =>
            if (α + β) / W1 = 1 ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then
              stage1Lookup ks vs (j * W1 + β)
            else (0, 0)) := by
      intro ks; induction ks with
      | nil =>
        intro vs _ hlen'
        cases vs with
        | nil =>
          have h0 : (Finset.range W1).fold fxAdd (0, 0) (fun _ => ((0, 0) : FxComplex)) = (0, 0) := by
            classical
            induction (Finset.range W1) using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih' => rw [Finset.fold_insert ha, ih']; rfl
          constructor <;> (simpa [listSumJ, stage1Lookup] using h0.symm)
        | cons _ _ => simp at hlen'
      | cons k0 ks' ih =>
        intro vs hpw' hlen'
        cases vs with
        | nil => simp at hlen'
        | cons v0 vs' =>
          obtain ⟨hk0_lt, hpw_r⟩ := List.pairwise_cons.mp hpw'
          have hlen_r : vs'.length = ks'.length := by simpa using hlen'
          have hih := ih vs' hpw_r hlen_r
          have hfold_upd : ∀ (η : ℕ) (f1 f2 : ℕ → FxComplex),
              (∀ β < W1, f1 β = fxAdd (if k0 = j * W1 + β then
                  (if (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then v0 else (0, 0))
                else (0, 0)) (f2 β)) →
              (Finset.range W1).fold fxAdd (0, 0) f1 =
                fxAdd (if k0 / W1 = j then
                    (if (α + k0 % W1) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + k0 % W1) % W1) = true then v0 else (0, 0))
                  else (0, 0))
                  ((Finset.range W1).fold fxAdd (0, 0) f2) := by
            intro η f1 f2 hf
            -- Use `fxAdd` linearity over `Finset.fold`!
            have hadd_fold : ∀ (s : Finset ℕ) (g1 g2 : ℕ → FxComplex),
                s.fold fxAdd (0, 0) (fun x => fxAdd (g1 x) (g2 x)) =
                fxAdd (s.fold fxAdd (0, 0) g1) (s.fold fxAdd (0, 0) g2) := by
              intro s g1 g2; classical
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s' ha ih' =>
                rw [Finset.fold_insert ha, Finset.fold_insert ha, Finset.fold_insert ha, ih']
                simp only [fxAdd]; ext <;> ring
            have hcongr_fold : ∀ (s : Finset ℕ) (g1 g2 : ℕ → FxComplex), (∀ x ∈ s, g1 x = g2 x) →
                s.fold fxAdd (0, 0) g1 = s.fold fxAdd (0, 0) g2 := by
              intro s g1 g2 hfg; classical
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s' ha ih' =>
                rw [Finset.fold_insert ha, Finset.fold_insert ha, hfg a (Finset.mem_insert_self a s'),
                    ih' (fun x hx => hfg x (Finset.mem_insert_of_mem hx))]
            rw [hcongr_fold _ _ _ fun β hβ => hf β (Finset.mem_range.mp hβ), hadd_fold]
            congr 1
            have hzero_fold : ∀ (s : Finset ℕ) (g : ℕ → FxComplex), (∀ x ∈ s, g x = (0, 0)) →
                s.fold fxAdd (0, 0) g = (0, 0) := by
              intro s g hg; classical
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s' ha ih' =>
                rw [Finset.fold_insert ha, hg a (Finset.mem_insert_self a s'),
                    ih' (fun x hx => hg x (Finset.mem_insert_of_mem hx))]; rfl
            by_cases hkj : k0 / W1 = j
            · simp only [hkj, ↓reduceIte]
              have hmem : k0 % W1 ∈ Finset.range W1 := Finset.mem_range.mpr (Nat.mod_lt k0 hW1)
              have herase : Finset.range W1 = insert (k0 % W1) ((Finset.range W1).erase (k0 % W1)) :=
                (Finset.insert_erase hmem).symm
              rw [herase, Finset.fold_insert (Finset.notMem_erase _ _)]
              have hself : k0 = j * W1 + k0 % W1 := by
                rw [← hkj, Nat.mul_comm]; exact (Nat.div_add_mod k0 W1).symm
              have hrest0 : ((Finset.range W1).erase (k0 % W1)).fold fxAdd (0, 0)
                  (fun β => if k0 = j * W1 + β then
                    if (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then v0 else (0, 0)
                  else (0, 0)) = (0, 0) := by
                refine hzero_fold _ _ fun β hβ => ?_
                have hne : β ≠ k0 % W1 := (Finset.mem_erase.mp hβ).1
                have hne2 : k0 ≠ j * W1 + β := by omega
                simp [hne2]
              have hself_ite : (if k0 = j * W1 + k0 % W1 then
                  (if (α + k0 % W1) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + k0 % W1) % W1) = true then v0 else (0, 0))
                else (0, 0)) =
                  (if (α + k0 % W1) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + k0 % W1) % W1) = true then v0 else (0, 0)) :=
                ite_eq_left_iff.mpr fun h => absurd hself h
              rw [hself_ite, hrest0]
              cases (if (α + k0 % W1) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + k0 % W1) % W1) = true then v0 else (0, 0))
              simp [fxAdd]
            · simp only [hkj, ↓reduceIte]
              refine hzero_fold _ _ fun β hβ => ?_
              have hβ' : β < W1 := Finset.mem_range.mp hβ
              have hne : k0 ≠ j * W1 + β := by
                intro heq; apply hkj
                rw [heq, add_comm, Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt hβ', zero_add]
              simp [hne]
          have hstep_sum : listSumJ ((k0, v0) :: ks'.zip vs') j =
              pAdd (elemTerm j (k0, v0)) (listSumJ (ks'.zip vs') j) := by
            simp only [listSumJ, List.foldl_cons, hpAdd_zero_l]
            exact hfold_shift _ _ _
          have hlook_step : ∀ (η : ℕ) (β : ℕ), β < W1 →
              (if (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then
                stage1Lookup (k0 :: ks') (v0 :: vs') (j * W1 + β)
              else (0, 0)) =
              fxAdd (if k0 = j * W1 + β then
                (if (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then v0 else (0, 0))
              else (0, 0))
                (if (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then
                  stage1Lookup ks' vs' (j * W1 + β)
                else (0, 0)) := by
            intro η β _
            simp only [stage1Lookup]
            by_cases hkeq : k0 = j * W1 + β
            · have hnot : j * W1 + β ∉ ks' := fun h => by have := hk0_lt _ h; omega
              have hlook0 : ∀ (as : List ℕ) (bs : List FxComplex) (k : ℕ), k ∉ as → stage1Lookup as bs k = (0, 0) := by
                intro as; induction as with
                | nil => intro bs _ _; cases bs <;> rfl
                | cons a as' iha =>
                  intro bs k hnm; cases bs with
                  | nil => rfl
                  | cons b bs' =>
                    have hne : a ≠ k := fun h => hnm (h ▸ List.mem_cons_self ..)
                    simp only [stage1Lookup, hne, ↓reduceIte]
                    exact iha bs' k fun h => hnm (List.mem_cons_of_mem a h)
              simp only [hkeq, ↓reduceIte]
              rw [hlook0 ks' vs' (j * W1 + β) hnot]
              split_ifs <;> simp [fxAdd]
            · simp only [hkeq, ↓reduceIte]
              split_ifs <;> simp [fxAdd]
          simp only [List.zip_cons_cons, hstep_sum, pAdd]
          constructor
          · rw [hih.1]
            have h1 := (hfold_upd 0 _ _ (hlook_step 0)).symm
            dsimp only [elemTerm] at ⊢
            by_cases hkj : k0 / W1 = j <;> simpa [hkj] using h1
          · rw [hih.2]
            have h2 := (hfold_upd 1 _ _ (hlook_step 1)).symm
            dsimp only [elemTerm] at ⊢
            by_cases hkj : k0 / W1 = j <;> simpa [hkj] using h2
    exact hGen vTags vSlice hpw hlen
  unfold stage2BuildV01 stage2BuildV
  dsimp only
  rw [hPairs_eq, List.map_map, List.map_map]
  apply Prod.ext
  · refine List.map_congr_left fun j hj => (hListSum_eq_finset j (List.mem_range.mp hj)).1
  · refine List.map_congr_left fun j hj => (hListSum_eq_finset j (List.mem_range.mp hj)).2

/-- Scaled complex polynomial pair product: `fxShiftR B (u * v0) + X * fxShiftR B (u * v1)`,
of length `2 * Q` when `u.length = v0.length = v1.length = Q`. -/
def polyMulFxScaledPairFn (p : (ℕ × ℕ) × (List FxComplex × (List FxComplex × List FxComplex))) :
    List FxComplex :=
  let B := p.1.1; let B3 := p.1.2
  let u := p.2.1; let v0 := p.2.2.1; let v1 := p.2.2.2
  let s0 := (polyMulFxFn (B3, (u, v0))).map (fxShiftR B)
  let s1 := (polyMulFxFn (B3, (u, v1))).map (fxShiftR B)
  fxAddLists (s0, (0, 0) :: s1)

lemma polyMulFxScaledPairFn_length (B B3 : ℕ) (u v0 v1 : List FxComplex)
    (hv : v0.length = v1.length) :
    (polyMulFxScaledPairFn ((B, B3), (u, (v0, v1)))).length = u.length + v0.length := by
  simp only [polyMulFxScaledPairFn, fxAddLists_length, List.length_map, List.length_cons,
    polyMulFxFn_length, hv]
  omega

lemma polyMulFxScaledPairFn_spec {B B3 Q : ℕ} (u v0 v1 : List FxComplex)
    (hu_len : u.length = Q) (hv0_len : v0.length = Q) (hv1_len : v1.length = Q)
    (hB3_u : ∀ z ∈ u, z.1.natAbs < 2 ^ (B3 / 2) ∧ z.2.natAbs < 2 ^ (B3 / 2))
    (hB3_v0 : ∀ w ∈ v0, w.1.natAbs < 2 ^ (B3 / 2) ∧ w.2.natAbs < 2 ^ (B3 / 2))
    (hB3_v1 : ∀ w ∈ v1, w.1.natAbs < 2 ^ (B3 / 2) ∧ w.2.natAbs < 2 ^ (B3 / 2))
    (hB3_Q : Q * (2 ^ (B3 / 2)) ^ 2 < 2 ^ B3) :
    ∀ r < 2 * Q,
      (polyMulFxScaledPairFn ((B, B3), (u, (v0, v1)))).getD r (0, 0) =
        fxAdd ((polyMulFxScaledShift B Q 0 u v0).getD r (0, 0))
              ((polyMulFxScaledShift B Q 1 u v1).getD r (0, 0)) := by
  intro r hr
  have hQ2 : u.length + v0.length = 2 * Q := by omega
  have hQ2' : u.length + v1.length = 2 * Q := by omega
  have hp0 := tmPolyMulFx_exact B3 u v0 hB3_u hB3_v0 (by rwa [hu_len])
  have hp1 := tmPolyMulFx_exact B3 u v1 hB3_u hB3_v1 (by rwa [hu_len])
  rw [hQ2] at hp0; rw [hQ2'] at hp1
  unfold polyMulFxScaledPairFn
  dsimp only
  rw [hp0, hp1, fxAddLists_getD _ _ (by simp [hr]) (by simp; omega)]
  have hget0 : (((List.range (2 * Q)).map (polyMulFxCoeff u v0)).map (fxShiftR B)).getD r (0, 0) =
      (polyMulFxScaledShift B Q 0 u v0).getD r (0, 0) := by
    simp [polyMulFxScaledShift, List.getD_eq_getElem?_getD, hr]
  have hget1 : ((0, 0) :: ((List.range (2 * Q)).map (polyMulFxCoeff u v1)).map (fxShiftR B)).getD r (0, 0) =
      (polyMulFxScaledShift B Q 1 u v1).getD r (0, 0) := by
    cases r with
    | zero => simp [polyMulFxScaledShift, List.getD_eq_getElem?_getD, hr]
    | succ r' =>
      have hr' : r' < 2 * Q := by omega
      simp [polyMulFxScaledShift, List.getD_eq_getElem?_getD, hr, hr']
  rw [hget0, hget1]

/-- Stage-2 pure node-pair function: computes `Z_{t, k}^{(q)}` (length `2 * Q`) for one pair `q`
at one DFT node `k`. -/
def stage2NodePairFn (ctx : ConvParams × ℕ)
    (nodeData : (List ℕ × List FxComplex) × (List ℕ × List FxComplex)) : List FxComplex :=
  let cp := ctx.1; let t := ctx.2
  let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp; let R2 := cpR2 cp
  let P_f2 := cpPf2 cp; let B := cpB cp; let B3 := cpB3 cp
  let uTags := nodeData.1.1; let uSlice := nodeData.1.2
  let vTags := nodeData.2.1; let vSlice := nodeData.2.2
  let alphas := stage2PackUTags Q uTags
  let r1 := alphas.length
  let uFlat := stage2PackUFlat Q (uTags.zip uSlice)
  let uPolys := chunkExactFast r1 Q uFlat
  let alphaUs := alphas.zip uPolys
  let vPairs := vTags.zip vSlice
  let z0 := List.replicate (2 * Q) ((0, 0) : FxComplex)
  alphaUs.foldl (fun acc au =>
    let vCtx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), au.1))
    let v01 := stage2BuildV01 vCtx vPairs
    let prod := polyMulFxScaledPairFn ((B, B3), (au.2, v01))
    fxAddLists (acc, prod)) z0

/-- Stage-2 pure multi-pair accumulator across `K` Stage-1 pair outputs for channel `t`:
returns a `J × (2 * Q)` matrix `Z_{t, k}[r]`. -/
def stage2AccumFn (ctx : ConvParams × ℕ) (stage1Pairs : List Stage1PairOut) :
    List (List FxComplex) :=
  let cp := ctx.1
  let Q := cpQ cp; let J := cpJ cp
  let zInit : List (List FxComplex) := List.replicate J (List.replicate (2 * Q) (0, 0))
  stage1Pairs.foldl (fun Zmat sp =>
    let uTags := sp.1.1; let uSlices := sp.1.2
    let vTags := sp.2.1; let vSlices := sp.2.2
    (Zmat.zip (uSlices.zip vSlices)).map fun item =>
      let curRow := item.1
      let uSl := item.2.1; let vSl := item.2.2
      fxAddLists (curRow, stage2NodePairFn ctx ((uTags, uSl), (vTags, vSl)))) zInit

/-- Helper: `polyMulFxScaledShift` with an all-zero polynomial `U` is all-zero. -/
private lemma polyMulFxScaledShift_replicate_zero (B Q η : ℕ) (v : List FxComplex) (r : ℕ) :
    (polyMulFxScaledShift B Q η (List.replicate Q (0, 0)) v).getD r (0, 0) = (0, 0) := by
  by_cases hr : r < 2 * Q
  · simp only [polyMulFxScaledShift, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hr, Option.map_some, Option.getD_some]
    split_ifs
    · rfl
    · have hz : ∀ (a : List ℤ), (∀ x ∈ a, x = 0) → ∀ (b : List ℤ) (k : ℕ), polyMulIntCoeff a b k = 0 := by
        intro a ha b k; unfold polyMulIntCoeff
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
        have hi' : i < a.length := Finset.mem_range.mp hi
        have hget : a.getD i 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
          exact ha _ (List.getElem_mem hi')
        rw [hget]; simp
      have h1 : ∀ x ∈ (List.replicate Q ((0, 0) : FxComplex)).map Prod.fst, x = 0 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; rw [List.eq_of_mem_replicate hz]
      have h2 : ∀ x ∈ (List.replicate Q ((0, 0) : FxComplex)).map Prod.snd, x = 0 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; rw [List.eq_of_mem_replicate hz]
      have hcoeff : polyMulFxCoeff (List.replicate Q (0, 0)) v (r - η) = (0, 0) := by
        unfold polyMulFxCoeff
        rw [hz _ h1, hz _ h2, hz _ h1, hz _ h2]; simp
      rw [hcoeff]; simp [fxShiftR, intDivPow2]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [polyMulFxScaledShift]; omega)]; rfl

/-- **Master Exactness Theorem for Stage 2 (`stage2AccumFn_exact`):**
Under Kronecker non-overflow bounds on `B3`, for EVERY DFT node `k < J` and EVERY subblock index
`r < 2 * Q`, `((stage2AccumFn (cp, t) stage1Pairs).getD k []).getD r (0, 0)` equals
`stage2AccumCoeff (cpB cp) (cpW1 cp) (cpQ cp) (cpB1 cp) (cpR2 cp) (cpPf2 cp) t (pairEvalsAt k) r`
identically! -/
theorem stage2AccumFn_exact (cp : ConvParams) (t : ℕ) (stage1Pairs : List Stage1PairOut)
    (hW1 : 1 ≤ cpW1 cp) (hQ : 1 ≤ cpQ cp)
    (hPairs : ∀ sp ∈ stage1Pairs,
      sp.1.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.1.1, tag < cpW3 cp) ∧
      sp.1.2.length = cpJ cp ∧ (∀ sl ∈ sp.1.2, sl.length = sp.1.1.length) ∧
      sp.2.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.2.1, tag < cpW3 cp) ∧
      sp.2.2.length = cpJ cp ∧ (∀ sl ∈ sp.2.2, sl.length = sp.2.1.length) ∧
      (∀ sl ∈ sp.1.2, ∀ z ∈ sl, z.1.natAbs < 2 ^ (cpB3 cp / 2) ∧ z.2.natAbs < 2 ^ (cpB3 cp / 2)) ∧
      (∀ sl ∈ sp.2.2, ∀ z ∈ sl, cpW1 cp * z.1.natAbs < 2 ^ (cpB3 cp / 2) ∧ cpW1 cp * z.2.natAbs < 2 ^ (cpB3 cp / 2)))
    (hB3_Q : cpQ cp * (2 ^ (cpB3 cp / 2)) ^ 2 < 2 ^ cpB3 cp) :
    let Zmat := stage2AccumFn (cp, t) stage1Pairs
    Zmat.length = cpJ cp ∧
    (∀ row ∈ Zmat, row.length = 2 * cpQ cp) ∧
    (∀ k < cpJ cp, ∀ r < 2 * cpQ cp,
      (Zmat.getD k []).getD r (0, 0) =
        stage2AccumCoeff (cpB cp) (cpW1 cp) (cpQ cp) (cpB1 cp) (cpR2 cp) (cpPf2 cp) t
          (stage1Pairs.map fun sp =>
            (fun u => stage1Lookup sp.1.1 (sp.1.2.getD k []) (stage1Tag true (cpW1 cp) (cpQ cp) u),
             fun v => stage1Lookup sp.2.1 (sp.2.2.getD k []) v)) r) := by
  set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp; set R2 := cpR2 cp
  set P_f2 := cpPf2 cp; set B := cpB cp; set B3 := cpB3 cp; set J := cpJ cp
  -- Helper: single `stage2NodePairFn` exactness!
  have hNodeExact : ∀ (uTags : List ℕ) (uSl : List FxComplex) (vTags : List ℕ) (vSl : List FxComplex),
      uTags.Pairwise (· < ·) → (∀ tag ∈ uTags, tag < Q * W1) → uSl.length = uTags.length →
      vTags.Pairwise (· < ·) → (∀ tag ∈ vTags, tag < Q * W1) → vSl.length = vTags.length →
      (∀ z ∈ uSl, z.1.natAbs < 2 ^ (B3 / 2) ∧ z.2.natAbs < 2 ^ (B3 / 2)) →
      (∀ z ∈ vSl, W1 * z.1.natAbs < 2 ^ (B3 / 2) ∧ W1 * z.2.natAbs < 2 ^ (B3 / 2)) →
      let F_k : ℕ → FxComplex := fun u => stage1Lookup uTags uSl (stage1Tag true W1 Q u)
      let G_k : ℕ → FxComplex := fun v => stage1Lookup vTags vSl v
      (stage2NodePairFn (cp, t) ((uTags, uSl), (vTags, vSl))).length = 2 * Q ∧
      (∀ r < 2 * Q,
        (stage2NodePairFn (cp, t) ((uTags, uSl), (vTags, vSl))).getD r (0, 0) =
          fxSumList ((List.range W1).flatMap fun α => (List.range 2).map fun η =>
            (polyMulFxScaledShift B Q η (stage2BuildU W1 Q F_k α)
              (stage2BuildV W1 Q B1 R2 P_f2 t G_k α η)).getD r (0, 0))) := by
    intro uTags uSl vTags vSl hupw hult hulen hvpw hvlt hvlen hu_bd hv_bd F_k G_k
    have hU := stage2PackU_spec hW1 hQ uTags uSl hupw hult hulen
    dsimp only at hU
    set alphas := stage2PackUTags Q uTags
    set uFlat := stage2PackUFlat Q (uTags.zip uSl)
    set uPolys := chunkExactFast alphas.length Q uFlat
    have huPolys_len : uPolys.length = alphas.length := by
      dsimp only [uPolys]; rw [chunkExactFast_eq_chunkExact _ hU.2.2.2.2.1]; exact chunkExact_length _ _ _
    -- Bound every element of `stage2BuildU` and `stage2BuildV`:
    have hlookup_mem : ∀ (ks : List ℕ) (vs : List FxComplex) (k : ℕ),
        stage1Lookup ks vs k = (0, 0) ∨ stage1Lookup ks vs k ∈ vs := by
      intro ks; induction ks with
      | nil => intro vs _; cases vs <;> exact Or.inl rfl
      | cons k' ks' ih =>
        intro vs k; cases vs with
        | nil => exact Or.inl rfl
        | cons v vs' =>
          simp only [stage1Lookup]
          split_ifs
          · exact Or.inr (List.mem_cons_self ..)
          · rcases ih vs' k with h0 | hm
            · exact Or.inl h0
            · exact Or.inr (List.mem_cons_of_mem v hm)
    have hU_bd : ∀ α, ∀ z ∈ stage2BuildU W1 Q F_k α,
        z.1.natAbs < 2 ^ (B3 / 2) ∧ z.2.natAbs < 2 ^ (B3 / 2) := by
      intro α z hz
      rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
      rcases hlookup_mem uTags uSl (((i * W1 + α) % W1) * Q + (i * W1 + α) / W1) with h0 | hm
      · have h0' : F_k (i * W1 + α) = (0, 0) := h0
        rw [h0']; exact ⟨Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)), Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))⟩
      · exact hu_bd _ hm
    have hV_bd : ∀ α η, ∀ w ∈ stage2BuildV W1 Q B1 R2 P_f2 t G_k α η,
        w.1.natAbs < 2 ^ (B3 / 2) ∧ w.2.natAbs < 2 ^ (B3 / 2) := by
      intro α η w hw
      rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
      have hsum_natAbs : ∀ (s : Finset ℕ) (f : ℕ → FxComplex),
          (s.fold fxAdd (0, 0) f).1.natAbs ≤ ∑ x ∈ s, (f x).1.natAbs ∧
          (s.fold fxAdd (0, 0) f).2.natAbs ≤ ∑ x ∈ s, (f x).2.natAbs := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.fold_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
          exact ⟨le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih.1 _),
                 le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih.2 _)⟩
      let gv : ℕ → FxComplex := fun β =>
        if (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then G_k (j * W1 + β) else (0, 0)
      have h1 := hsum_natAbs (Finset.range W1) gv
      have hpow_pos : 0 < 2 ^ (B3 / 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
      have hterm_bd : ∀ β ∈ Finset.range W1,
          W1 * (gv β).1.natAbs < 2 ^ (B3 / 2) ∧
          W1 * (gv β).2.natAbs < 2 ^ (B3 / 2) := by
        intro β _
        dsimp only [gv]
        split_ifs
        · rcases hlookup_mem vTags vSl (j * W1 + β) with h0 | hm
          · have h0' : G_k (j * W1 + β) = (0, 0) := h0
            rw [h0']; exact ⟨by simp [hpow_pos], by simp [hpow_pos]⟩
          · exact hv_bd _ hm
        · exact ⟨by simp [hpow_pos], by simp [hpow_pos]⟩
      have hW1_mul1 : W1 * ((Finset.range W1).fold fxAdd (0, 0) gv).1.natAbs < W1 * 2 ^ (B3 / 2) := by
        calc W1 * ((Finset.range W1).fold fxAdd (0, 0) gv).1.natAbs
            ≤ W1 * ∑ β ∈ Finset.range W1, (gv β).1.natAbs := Nat.mul_le_mul_left W1 h1.1
          _ = ∑ β ∈ Finset.range W1, W1 * (gv β).1.natAbs := Finset.mul_sum ..
          _ < ∑ _β ∈ Finset.range W1, 2 ^ (B3 / 2) :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun β hβ => (hterm_bd β hβ).1
          _ = W1 * 2 ^ (B3 / 2) := by simp
      have hW1_mul2 : W1 * ((Finset.range W1).fold fxAdd (0, 0) gv).2.natAbs < W1 * 2 ^ (B3 / 2) := by
        calc W1 * ((Finset.range W1).fold fxAdd (0, 0) gv).2.natAbs
            ≤ W1 * ∑ β ∈ Finset.range W1, (gv β).2.natAbs := Nat.mul_le_mul_left W1 h1.2
          _ = ∑ β ∈ Finset.range W1, W1 * (gv β).2.natAbs := Finset.mul_sum ..
          _ < ∑ _β ∈ Finset.range W1, 2 ^ (B3 / 2) :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun β hβ => (hterm_bd β hβ).2
          _ = W1 * 2 ^ (B3 / 2) := by simp
      exact ⟨Nat.lt_of_mul_lt_mul_left hW1_mul1, Nat.lt_of_mul_lt_mul_left hW1_mul2⟩
    -- Fold invariant for `stage2NodePairFn`:
    let stepFn : List FxComplex → (ℕ × List FxComplex) → List FxComplex := fun acc au =>
      let vCtx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), au.1))
      let v01 := stage2BuildV01 vCtx (vTags.zip vSl)
      let prod := polyMulFxScaledPairFn ((B, B3), (au.2, v01))
      fxAddLists (acc, prod)
    have hfold_inv : ∀ (aus : List (ℕ × List FxComplex)) (acc : List FxComplex),
        acc.length = 2 * Q →
        (∀ au ∈ aus, au.1 < W1 ∧ au.2 = stage2BuildU W1 Q F_k au.1) →
        (aus.foldl stepFn acc).length = 2 * Q ∧
        (∀ r < 2 * Q, (aus.foldl stepFn acc).getD r (0, 0) =
          fxAdd (acc.getD r (0, 0))
            (fxSumList ((aus.map Prod.fst).flatMap fun α => (List.range 2).map fun η =>
              (polyMulFxScaledShift B Q η (stage2BuildU W1 Q F_k α)
                (stage2BuildV W1 Q B1 R2 P_f2 t G_k α η)).getD r (0, 0)))) := by
      intro aus; induction aus with
      | nil =>
        intro acc hacc _
        refine ⟨hacc, fun r _ => ?_⟩
        simp only [List.foldl_nil, List.map_nil, List.flatMap_nil, fxSumList]
        cases acc.getD r (0, 0); simp [fxAdd]
      | cons au rest ih =>
        intro acc hacc haus
        obtain ⟨hα_lt, hU_eq⟩ := haus au (List.mem_cons_self ..)
        have hV01 := stage2BuildV01_spec (B1 := B1) (R2 := R2) (P_f2 := P_f2) (t := t) hW1 hQ hα_lt
          vTags vSl hvpw hvlt hvlen
        dsimp only at hV01
        have hU_len : au.2.length = Q := by rw [hU_eq]; simp [stage2BuildU]
        have hV0_len : (stage2BuildV W1 Q B1 R2 P_f2 t G_k au.1 0).length = Q := by simp [stage2BuildV]
        have hV1_len : (stage2BuildV W1 Q B1 R2 P_f2 t G_k au.1 1).length = Q := by simp [stage2BuildV]
        have hprod_len : (polyMulFxScaledPairFn ((B, B3), (au.2, stage2BuildV01 (((W1, Q), (B1, R2)), ((P_f2, t), au.1)) (vTags.zip vSl)))).length = 2 * Q := by
          rw [hV01, polyMulFxScaledPairFn_length _ _ _ _ _ (by rw [hV0_len, hV1_len]), hU_len, hV0_len]; omega
        have hacc'_len : (stepFn acc au).length = 2 * Q := by
          dsimp only [stepFn]; rw [fxAddLists_length, hacc, hprod_len]; omega
        have hih := ih (stepFn acc au) hacc'_len (fun x hx => haus x (List.mem_cons_of_mem au hx))
        refine ⟨hih.1, fun r hr => ?_⟩
        simp only [List.foldl_cons, List.map_cons, List.flatMap_cons]
        rw [hih.2 r hr]
        have hstep_get : (stepFn acc au).getD r (0, 0) =
            fxAdd (acc.getD r (0, 0))
              (fxAdd ((polyMulFxScaledShift B Q 0 (stage2BuildU W1 Q F_k au.1)
                (stage2BuildV W1 Q B1 R2 P_f2 t G_k au.1 0)).getD r (0, 0))
                ((polyMulFxScaledShift B Q 1 (stage2BuildU W1 Q F_k au.1)
                  (stage2BuildV W1 Q B1 R2 P_f2 t G_k au.1 1)).getD r (0, 0))) := by
          dsimp only [stepFn]
          rw [fxAddLists_getD _ _ (by omega) (by omega), hV01, hU_eq,
              polyMulFxScaledPairFn_spec _ _ _ (by simp [stage2BuildU]) hV0_len hV1_len
                (hU_bd au.1) (hV_bd au.1 0) (hV_bd au.1 1) hB3_Q r hr]
        rw [hstep_get]
        -- Expand `fxSumList ([t0, t1] ++ rest)`!
        have hsum_app : ∀ (a b : List FxComplex), fxSumList (a ++ b) = fxAdd (fxSumList a) (fxSumList b) := by
          intro a b
          have hsh : ∀ (xs : List FxComplex) (s : FxComplex), xs.foldl fxAdd s = fxAdd s (fxSumList xs) := by
            intro xs; induction xs with
            | nil => intro s; cases s; simp [fxSumList, fxAdd]
            | cons x xs' ihx =>
              intro s; simp only [fxSumList, List.foldl_cons]
              rw [ihx (fxAdd s x), ihx (fxAdd (0, 0) x)]
              simp only [fxAdd]; ext <;> ring
          change (a ++ b).foldl fxAdd (0, 0) = fxAdd (a.foldl fxAdd (0, 0)) (fxSumList b)
          rw [List.foldl_append, hsh]
        rw [hsum_app]
        have hrange2 : List.range 2 = [0, 1] := rfl
        rw [hrange2]
        simp only [List.map_cons, List.map_nil, fxSumList, List.foldl_cons, List.foldl_nil, fxAdd]
        ext <;> ring
    have haus_prop : ∀ au ∈ alphas.zip uPolys, au.1 < W1 ∧ au.2 = stage2BuildU W1 Q F_k au.1 := by
      intro au hau
      rcases List.mem_iff_getElem.mp hau with ⟨idx, hidx, rfl⟩
      have hidx_a : idx < alphas.length := by simp [huPolys_len] at hidx; omega
      rw [List.getElem_zip]
      have h1 : alphas[idx] = alphas.getD idx 0 := by simp [List.getD_eq_getElem?_getD, hidx_a]
      have h2 : uPolys[idx] = uPolys.getD idx [] := by simp [List.getD_eq_getElem?_getD, huPolys_len, hidx_a]
      rw [h1, h2]
      exact ⟨hU.2.1 _ (by rw [← h1]; exact List.getElem_mem hidx_a), hU.2.2.2.2.2.1 idx hidx_a⟩
    have hF := hfold_inv (alphas.zip uPolys) (List.replicate (2 * Q) (0, 0)) (List.length_replicate ..) haus_prop
    refine ⟨hF.1, fun r hr => ?_⟩
    dsimp only [stage2NodePairFn]
    rw [hF.2 r hr]
    have hrep_get : (List.replicate (2 * Q) ((0, 0) : FxComplex)).getD r (0, 0) = (0, 0) := by
      simp [List.getD_eq_getElem?_getD, hr]
    have hzip_fst_a : (alphas.zip uPolys).map Prod.fst = alphas := by rw [List.map_fst_zip]; simp [huPolys_len]
    rw [hrep_get, hzip_fst_a]
    have h0_l : ∀ z : FxComplex, fxAdd (0, 0) z = z := fun ⟨a, b⟩ => by simp [fxAdd]
    rw [h0_l]
    -- Compare `fxSumList` over `alphas` (strictly ascending subset of `List.range W1`) vs `List.range W1`:
    -- Every `α ∈ List.range W1 \ alphas` has `stage2BuildU = replicate Q (0, 0)`, hence contributes `(0, 0)`!
    let termOf : ℕ → FxComplex := fun α =>
      fxAdd ((polyMulFxScaledShift B Q 0 (stage2BuildU W1 Q F_k α) (stage2BuildV W1 Q B1 R2 P_f2 t G_k α 0)).getD r (0, 0))
            ((polyMulFxScaledShift B Q 1 (stage2BuildU W1 Q F_k α) (stage2BuildV W1 Q B1 R2 P_f2 t G_k α 1)).getD r (0, 0))
    have hflat_eq_fold : ∀ (ls : List ℕ),
        fxSumList (ls.flatMap fun α => (List.range 2).map fun η =>
          (polyMulFxScaledShift B Q η (stage2BuildU W1 Q F_k α)
            (stage2BuildV W1 Q B1 R2 P_f2 t G_k α η)).getD r (0, 0)) =
        ls.foldl (fun acc α => fxAdd acc (termOf α)) (0, 0) := by
      intro ls
      have hgen : ∀ (s : FxComplex) (xs : List ℕ),
          (xs.flatMap fun α => (List.range 2).map fun η =>
            (polyMulFxScaledShift B Q η (stage2BuildU W1 Q F_k α)
              (stage2BuildV W1 Q B1 R2 P_f2 t G_k α η)).getD r (0, 0)).foldl fxAdd s =
          xs.foldl (fun acc α => fxAdd acc (termOf α)) s := by
        intro s xs; induction xs generalizing s with
        | nil => rfl
        | cons x xs' ihx =>
          simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
          have hr2 : List.range 2 = [0, 1] := rfl
          rw [hr2]; simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
          have hassoc : fxAdd (fxAdd s ((polyMulFxScaledShift B Q 0 (stage2BuildU W1 Q F_k x)
                (stage2BuildV W1 Q B1 R2 P_f2 t G_k x 0)).getD r (0, 0)))
              ((polyMulFxScaledShift B Q 1 (stage2BuildU W1 Q F_k x)
                (stage2BuildV W1 Q B1 R2 P_f2 t G_k x 1)).getD r (0, 0)) = fxAdd s (termOf x) := by
            simp only [termOf, fxAdd]; ext <;> ring
          rw [hassoc]; exact ihx _
      exact hgen (0, 0) ls
    rw [hflat_eq_fold alphas, hflat_eq_fold (List.range W1)]
    -- Both lists are nodup, so their `foldl fxAdd` equals `Finset.fold fxAdd` over `toFinset`!
    have hfold_toFinset : ∀ (ls : List ℕ), ls.Nodup →
        ls.foldl (fun acc α => fxAdd acc (termOf α)) (0, 0) =
        ls.toFinset.fold fxAdd (0, 0) termOf := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a rest ih =>
        intro hnd
        obtain ⟨ha_not, hnd_r⟩ := List.nodup_cons.mp hnd
        have hsh : ∀ (xs : List ℕ) (s : FxComplex),
            xs.foldl (fun acc α => fxAdd acc (termOf α)) s =
            fxAdd s (xs.foldl (fun acc α => fxAdd acc (termOf α)) (0, 0)) := by
          intro xs; induction xs with
          | nil => intro s; cases s; simp [fxAdd]
          | cons x xs' ihx =>
            intro s; simp only [List.foldl_cons]
            rw [ihx (fxAdd s (termOf x)), ihx (fxAdd (0, 0) (termOf x))]
            simp only [fxAdd]; ext <;> ring
        simp only [List.foldl_cons, List.toFinset_cons]
        rw [hsh rest (fxAdd (0, 0) (termOf a)), ih hnd_r,
            Finset.fold_insert (by simpa using ha_not), h0_l]
    rw [hfold_toFinset alphas (List.Pairwise.imp (fun h => ne_of_lt h) hU.1),
        hfold_toFinset (List.range W1) List.nodup_range]
    have hsub : alphas.toFinset ⊆ (List.range W1).toFinset := by
      intro α hα; simp only [List.mem_toFinset, List.mem_range] at hα ⊢
      exact hU.2.1 α hα
    have hzero_diff : ∀ α ∈ (List.range W1).toFinset, α ∉ alphas.toFinset → termOf α = (0, 0) := by
      intro α hα hnot
      simp only [List.mem_toFinset, List.mem_range] at hα hnot
      have hrep := hU.2.2.2.2.2.2 α hα hnot
      dsimp only [termOf]
      rw [hrep, polyMulFxScaledShift_replicate_zero, polyMulFxScaledShift_replicate_zero]; rfl
    -- `s1 ⊆ s2` and `f = 0` on `s2 \ s1` implies `s1.fold = s2.fold`:
    have hfold_sub : ∀ (s2 s1 : Finset ℕ), s1 ⊆ s2 → (∀ x ∈ s2, x ∉ s1 → termOf x = (0, 0)) →
        s1.fold fxAdd (0, 0) termOf = s2.fold fxAdd (0, 0) termOf := by
      intro s2; classical
      induction s2 using Finset.induction_on with
      | empty =>
        intro s1 hs _; rw [Finset.subset_empty.mp hs]
      | insert a s' ha ih =>
        intro s1 hs hz
        by_cases has1 : a ∈ s1
        · have h1 : s1 = insert a (s1.erase a) := (Finset.insert_erase has1).symm
          have hsub' : s1.erase a ⊆ s' := fun x hx => by
            have hne := (Finset.mem_erase.mp hx).1
            have hx1 := hs (Finset.mem_erase.mp hx).2
            exact (Finset.mem_insert.mp hx1).resolve_left hne
          rw [h1, Finset.fold_insert (Finset.notMem_erase a s1), Finset.fold_insert ha]
          congr 1
          exact ih (s1.erase a) hsub' fun x hx hnot =>
            hz x (Finset.mem_insert_of_mem hx) fun hx1 =>
              hnot (Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hx), hx1⟩)
        · have hsub' : s1 ⊆ s' := fun x hx =>
            (Finset.mem_insert.mp (hs hx)).resolve_left fun h => has1 (h ▸ hx)
          rw [Finset.fold_insert ha, hz a (Finset.mem_insert_self a s') has1, h0_l]
          exact ih s1 hsub' fun x hx hnot => hz x (Finset.mem_insert_of_mem hx) hnot
    exact hfold_sub _ _ hsub hzero_diff
  -- Now induct over `stage1Pairs` for `stage2AccumFn`!
  let outerStep : List (List FxComplex) → Stage1PairOut → List (List FxComplex) := fun Zmat sp =>
    (Zmat.zip (sp.1.2.zip sp.2.2)).map fun item =>
      fxAddLists (item.1, stage2NodePairFn (cp, t) ((sp.1.1, item.2.1), (sp.2.1, item.2.2)))
  have hOuter : ∀ (sps : List Stage1PairOut) (Z0 : List (List FxComplex)),
      Z0.length = J → (∀ row ∈ Z0, row.length = 2 * Q) →
      (∀ sp ∈ sps,
        sp.1.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.1.1, tag < cpW3 cp) ∧
        sp.1.2.length = J ∧ (∀ sl ∈ sp.1.2, sl.length = sp.1.1.length) ∧
        sp.2.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.2.1, tag < cpW3 cp) ∧
        sp.2.2.length = J ∧ (∀ sl ∈ sp.2.2, sl.length = sp.2.1.length) ∧
        (∀ sl ∈ sp.1.2, ∀ z ∈ sl, z.1.natAbs < 2 ^ (B3 / 2) ∧ z.2.natAbs < 2 ^ (B3 / 2)) ∧
        (∀ sl ∈ sp.2.2, ∀ z ∈ sl, W1 * z.1.natAbs < 2 ^ (B3 / 2) ∧ W1 * z.2.natAbs < 2 ^ (B3 / 2))) →
      let Zout := sps.foldl outerStep Z0
      Zout.length = J ∧ (∀ row ∈ Zout, row.length = 2 * Q) ∧
      (∀ k < J, ∀ r < 2 * Q,
        (Zout.getD k []).getD r (0, 0) =
          fxAdd ((Z0.getD k []).getD r (0, 0))
            (stage2AccumCoeff B W1 Q B1 R2 P_f2 t
              (sps.map fun sp =>
                (fun u => stage1Lookup sp.1.1 (sp.1.2.getD k []) (stage1Tag true W1 Q u),
                 fun v => stage1Lookup sp.2.1 (sp.2.2.getD k []) v)) r)) := by
    intro sps; induction sps with
    | nil =>
      intro Z0 hZ0_len hZ0_sub _
      refine ⟨hZ0_len, hZ0_sub, fun k _ r _ => ?_⟩
      simp only [List.foldl_nil, List.map_nil, stage2AccumCoeff, List.flatMap_nil, fxSumList]
      cases (Z0.getD k []).getD r (0, 0); simp [fxAdd]
    | cons sp rest ih =>
      intro Z0 hZ0_len hZ0_sub hsps
      obtain ⟨hupw, hult, huJ, husl, hvpw, hvlt, hvJ, hvsl, hubd, hvbd⟩ := hsps sp (List.mem_cons_self ..)
      have hZ1_len : (outerStep Z0 sp).length = J := by
        simp [outerStep, hZ0_len, huJ, hvJ]
      have hZ1_sub : ∀ row ∈ outerStep Z0 sp, row.length = 2 * Q := by
        intro row hrow
        rcases List.mem_map.mp hrow with ⟨⟨curRow, uSl, vSl⟩, hmem, rfl⟩
        have hcur_mem : curRow ∈ Z0 := (List.of_mem_zip hmem).1
        have huv_mem := (List.of_mem_zip hmem).2
        have hu_mem : uSl ∈ sp.1.2 := (List.of_mem_zip huv_mem).1
        have hv_mem : vSl ∈ sp.2.2 := (List.of_mem_zip huv_mem).2
        have hne := hNodeExact sp.1.1 uSl sp.2.1 vSl hupw hult (husl uSl hu_mem)
          hvpw hvlt (hvsl vSl hv_mem) (hubd uSl hu_mem) (hvbd vSl hv_mem)
        rw [fxAddLists_length, hZ0_sub curRow hcur_mem, hne.1]; omega
      have hih := ih (outerStep Z0 sp) hZ1_len hZ1_sub (fun q hq => hsps q (List.mem_cons_of_mem sp hq))
      refine ⟨hih.1, hih.2.1, fun k hk r hr => ?_⟩
      simp only [List.foldl_cons]
      rw [hih.2.2 k hk r hr]
      have hu_mem : sp.1.2.getD k [] ∈ sp.1.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem (by omega)
      have hv_mem : sp.2.2.getD k [] ∈ sp.2.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem (by omega)
      have hcur_mem : Z0.getD k [] ∈ Z0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem (by omega)
      have hne := hNodeExact sp.1.1 (sp.1.2.getD k []) sp.2.1 (sp.2.2.getD k [])
        hupw hult (husl _ hu_mem) hvpw hvlt (hvsl _ hv_mem) (hubd _ hu_mem) (hvbd _ hv_mem)
      have hZ1_get : (outerStep Z0 sp).getD k [] =
          fxAddLists (Z0.getD k [], stage2NodePairFn (cp, t) ((sp.1.1, sp.1.2.getD k []), (sp.2.1, sp.2.2.getD k []))) := by
        dsimp only [outerStep]
        have hk1 : k < Z0.length := by omega
        have hk2 : k < sp.1.2.length := by omega
        have hk3 : k < sp.2.2.length := by omega
        simp [List.getD_eq_getElem?_getD, hk1, hk2, hk3]
      rw [hZ1_get, fxAddLists_getD _ _ (by rw [hZ0_sub _ hcur_mem]; exact hr) (by rw [hne.1]; exact hr), hne.2 r hr]
      -- Expand `stage2AccumCoeff` for `sp :: rest`!
      have hsum_app : ∀ (a b : List FxComplex), fxSumList (a ++ b) = fxAdd (fxSumList a) (fxSumList b) := by
        intro a b
        have hsh : ∀ (xs : List FxComplex) (s : FxComplex), xs.foldl fxAdd s = fxAdd s (fxSumList xs) := by
          intro xs; induction xs with
          | nil => intro s; cases s; simp [fxSumList, fxAdd]
          | cons x xs' ihx =>
            intro s; simp only [fxSumList, List.foldl_cons]
            rw [ihx (fxAdd s x), ihx (fxAdd (0, 0) x)]
            simp only [fxAdd]; ext <;> ring
        change (a ++ b).foldl fxAdd (0, 0) = fxAdd (a.foldl fxAdd (0, 0)) (fxSumList b)
        rw [List.foldl_append, hsh]
      simp only [stage2AccumCoeff, List.map_cons, List.flatMap_cons, hsum_app]
      simp only [fxAdd]; ext <;> ring
  have hMain := hOuter stage1Pairs (List.replicate J (List.replicate (2 * Q) (0, 0)))
    (List.length_replicate ..)
    (fun row hrow => by rw [List.eq_of_mem_replicate hrow]; exact List.length_replicate ..)
    hPairs
  refine ⟨hMain.1, hMain.2.1, fun k hk r hr => ?_⟩
  dsimp only [stage2AccumFn]
  rw [hMain.2.2 k hk r hr]
  have h0 : ((List.replicate J (List.replicate (2 * Q) ((0, 0) : FxComplex))).getD k []).getD r (0, 0) = (0, 0) := by
    simp [List.getD_eq_getElem?_getD, hk, hr]
  rw [h0]; cases stage2AccumCoeff B W1 Q B1 R2 P_f2 t _ r; simp [fxAdd]

/-! ## Section 2: `tmStage2PackUTags` and `tmStage2PackUFlat` -/

abbrev Stage2UTagSt := ℕ × (Bool × ℕ)
abbrev stage2UTagStEnc : Stage2UTagSt → List Bool :=
  pairBitEnc natEnc (pairBitEnc boolBitEnc natEnc)

noncomputable def tmStage2PackUTagStep :
    TM2Spec (pairBitEnc stage2UTagStEnc natEnc) (pairBitEnc (listBitEnc natEnc) stage2UTagStEnc)
      stage2PackUTagStep :=
  let mSt := TM2Spec.fst stage2UTagStEnc natEnc
  let mTag := TM2Spec.snd stage2UTagStEnc natEnc
  let mQ := TM2Spec.comp mSt (TM2Spec.fst natEnc (pairBitEnc boolBitEnc natEnc))
  let mHC := TM2Spec.comp mSt (TM2Spec.snd natEnc (pairBitEnc boolBitEnc natEnc))
  let mHas := TM2Spec.comp mHC (TM2Spec.fst boolBitEnc natEnc)
  let mCur := TM2Spec.comp mHC (TM2Spec.snd boolBitEnc natEnc)
  let mAlpha := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mTag mQ) tmNatDivMod) (TM2Spec.fst natEnc natEnc)
  let mEq := TM2Spec.comp (TM2Spec.pair mAlpha mCur) tmNatEq
  let mT := TM2Spec.const (pairBitEnc stage2UTagStEnc natEnc) boolBitEnc true
  let mNil := TM2Spec.const (pairBitEnc stage2UTagStEnc natEnc) (listBitEnc natEnc) []
  let mSing := TM2Spec.comp (TM2Spec.pair mAlpha mNil) (tmListCons natEnc)
  let mEmitNew := TM2Spec.pair mSing (TM2Spec.pair mQ (TM2Spec.pair mT mAlpha))
  let mSame := TM2Spec.pair mNil (TM2Spec.pair mQ (TM2Spec.pair mT mCur))
  let mElse := TM2Spec.cond mEq mSame mEmitNew
  tmSpecCongr (TM2Spec.cond mHas mElse mEmitNew) (fun q => by
    dsimp only [stage2PackUTagStep]
    cases q.1.2.1
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h : q.2 / q.1.1 = q.1.2.2 <;> simp [h])

private lemma hasTSOOn_cond_true {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β} {P : α → Prop}
    {Tp Sp Op Tt St Ot Tf Sf Of : α → ℕ}
    {Mp : TM2Spec ea boolBitEnc p} {Mt : TM2Spec ea eb f} {Mf : TM2Spec ea eb g}
    (hp : HasTSOOn P Tp Sp Op Mp)
    (ht : HasTSOOn P Tt St Ot Mt)
    (hf : HasTSOOn P Tf Sf Of Mf) :
    HasTSOOn P
      (fun x => Tp x + (if p x then Tt x else Tf x) + (ea x).length +
        (if p x then Ot x else Of x) + 1)
      (fun x => Sp x + (if p x then St x else Sf x) + (ea x).length +
        (if p x then Ot x else Of x) + 1)
      (fun x => if p x then Ot x else Of x)
      (TM2Spec.cond Mp Mt Mf) :=
  hasTSOOn_cond hp
    (hasTSOOn_mono 1 (fun _ h => h.1) (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) ht)
    (hasTSOOn_mono 1 (fun _ h => h.1) (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) hf)

private lemma hasTSO_tmStage2PackUTagStep :
    HasTSO
      (fun q => ((pairBitEnc stage2UTagStEnc natEnc q).length + 1) ^ 2)
      (fun q => (pairBitEnc stage2UTagStEnc natEnc q).length + 1)
      (fun q => (pairBitEnc stage2UTagStEnc natEnc q).length + 1) tmStage2PackUTagStep := by
  have hSt := hasTSO_fst stage2UTagStEnc natEnc
  have hTag := hasTSO_snd stage2UTagStEnc natEnc
  have hQ := hasTSOOn_comp (fun _ _ => trivial) hSt (hasTSO_fst natEnc (pairBitEnc boolBitEnc natEnc))
  have hHC := hasTSOOn_comp (fun _ _ => trivial) hSt (hasTSO_snd natEnc (pairBitEnc boolBitEnc natEnc))
  have hHas := hasTSOOn_comp (fun _ _ => trivial) hHC (hasTSO_fst boolBitEnc natEnc)
  have hCur := hasTSOOn_comp (fun _ _ => trivial) hHC (hasTSO_snd boolBitEnc natEnc)
  have hDM := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hTag hQ) hasTSO_tmNatDivMod
  have hAlpha := hasTSOOn_comp (fun _ _ => trivial) hDM (hasTSO_fst natEnc natEnc)
  have hEq := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hAlpha hCur) hasTSO_tmNatEq
  have hT := hasTSO_const (pairBitEnc stage2UTagStEnc natEnc) boolBitEnc true
  have hNil := hasTSO_const (pairBitEnc stage2UTagStEnc natEnc) (listBitEnc natEnc) []
  have hSing := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hAlpha hNil) (hasTSO_tmListCons natEnc)
  have hEmitNew := hasTSOOn_pair hSing (hasTSOOn_pair hQ (hasTSOOn_pair hT hAlpha))
  have hSame := hasTSOOn_pair hNil (hasTSOOn_pair hQ (hasTSOOn_pair hT hCur))
  have hElse := hasTSOOn_cond_true hEq hSame hEmitNew
  have hAll := hasTSOOn_cond_true hHas hElse hEmitNew
  refine hasTSOOn_congr _ (fun q => by
      dsimp only [stage2PackUTagStep]
      cases q.1.2.1
      · simp
      · by_cases h : q.2 / q.1.1 = q.1.2.2 <;> simp [h])
    (hasTSOOn_mono 2000 (fun _ _ => trivial) ?_ ?_ ?_ hAll) <;>
  · intro q _
    dsimp only [stage2UTagStEnc]
    have h1 := natEnc_length_div_le q.2 q.1.1
    have h2 : (natEnc (q.2 % q.1.1)).length ≤ (natEnc q.2).length := natEnc_length_mono (Nat.mod_le _ _)
    have h3 : (natEnc q.2).length + (natEnc q.1.1).length + 1 ≤ (pairBitEnc stage2UTagStEnc natEnc q).length + 1 := by
      dsimp only [stage2UTagStEnc]; simp only [pairBitEnc_length]; omega
    have hsq1 : ((natEnc q.2).length + (natEnc q.1.1).length + 1) ^ 2 ≤
        ((pairBitEnc stage2UTagStEnc natEnc q).length + 1) ^ 2 := Nat.pow_le_pow_left h3 2
    have hsq2 : (pairBitEnc stage2UTagStEnc natEnc q).length + 1 ≤
        ((pairBitEnc stage2UTagStEnc natEnc q).length + 1) ^ 2 := by nlinarith
    cases q.1.2.1 <;>
    · simp only [pairBitEnc_length, boolBitEnc, listBitEnc, List.length_singleton, List.length_nil,
        Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 hsq1 hsq2 ⊢
      try split_ifs
      all_goals omega

noncomputable def tmStage2PackUTags :
    TM2Spec (pairBitEnc natEnc (listBitEnc natEnc)) (listBitEnc natEnc) (fun p => stage2PackUTags p.1 p.2) :=
  let mQ := TM2Spec.fst natEnc (listBitEnc natEnc)
  let mTags := TM2Spec.snd natEnc (listBitEnc natEnc)
  let mInitSt := TM2Spec.pair mQ (TM2Spec.const _ (pairBitEnc boolBitEnc natEnc) (false, 0))
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mTags) (tmListScanStream tmStage2PackUTagStep)
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd stage2UTagStEnc (listBitEnc natEnc)))
    (tmListReverse natEnc)) (fun _ => rfl)

lemma tmStage2PackUTags_bounds :
    ∃ C : ℕ, ∀ (Q : ℕ) (uTags : List ℕ) (W : ℕ),
      (natEnc Q).length + 1 ≤ W →
      (∀ t ∈ uTags, (natEnc t).length ≤ W) →
      tmStage2PackUTags.timeOf (Q, uTags) ≤ C * ((uTags.length + 1) * W ^ 2) ∧
      tmStage2PackUTags.spaceOf (Q, uTags) ≤ C * ((uTags.length + 1) * W) ∧
      (stage2PackUTags Q uTags).length ≤ uTags.length ∧
      (∀ α ∈ stage2PackUTags Q uTags, (natEnc α).length ≤ W) ∧
      (listBitEnc natEnc (stage2PackUTags Q uTags)).length ≤ (stage2PackUTags Q uTags).length * (2 * W + 2) := by
  obtain ⟨Cs, hCs⟩ := hasTSO_tmStage2PackUTagStep
  have hscan : ∀ (ys : List ℕ) (Q : ℕ) (has : Bool) (ca : ℕ) (W : ℕ),
      (natEnc Q).length + 1 ≤ W → (natEnc ca).length ≤ W → (∀ t ∈ ys, (natEnc t).length ≤ W) →
      let res := PrimeCounting.listScanRev stage2PackUTagStep (Q, (has, ca)) ys
      res.2.length ≤ ys.length ∧ (∀ α ∈ res.2, (natEnc α).length ≤ W) ∧
      res.1.1 = Q ∧ (natEnc res.1.2.2).length ≤ W ∧
      PrimeCounting.listScanTime stage2UTagStEnc natEnc natEnc stage2PackUTagStep tmStage2PackUTagStep.timeOf
        (Q, (has, ca)) ys ≤ (900 * Cs + 600) * (ys.length * W ^ 2) ∧
      PrimeCounting.listScanSpace stage2UTagStEnc natEnc natEnc stage2PackUTagStep tmStage2PackUTagStep.spaceOf
        (Q, (has, ca)) ys ≤ (80 * Cs + 600) * W := by
    intro ys; induction ys with
    | nil =>
      intro Q has ca W hQW hca _
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_nil,
        zero_mul, Nat.zero_le, List.not_mem_nil, false_implies, implies_true, true_and]
      have hst : (stage2UTagStEnc (Q, (has, ca))).length ≤ 8 * W := by
        dsimp only [stage2UTagStEnc]; simp only [pairBitEnc_length]
        have : (boolBitEnc has).length = 1 := rfl; omega
      have h600 : 600 * W ≤ (80 * Cs + 600) * W := Nat.mul_le_mul_right W (by omega)
      exact ⟨hca, by omega⟩
    | cons y rest ih =>
      intro Q has ca W hQW hca hys
      have hy := hys y (List.mem_cons_self ..)
      have hrest : ∀ t ∈ rest, (natEnc t).length ≤ W := fun t ht => hys t (List.mem_cons_of_mem y ht)
      have hW_pos : 1 ≤ W := by omega
      have hW_sq : W ≤ W ^ 2 := by
        calc W = W * 1 := (Nat.mul_one W).symm
          _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
          _ = W ^ 2 := (sq W).symm
      have hα : (natEnc (y / Q)).length ≤ W := le_trans (natEnc_length_div_le y Q) hy
      have hst_any : ∀ (b : Bool) (c : ℕ), (natEnc c).length ≤ W → (stage2UTagStEnc (Q, (b, c))).length ≤ 8 * W := fun b c hc => by
        dsimp only [stage2UTagStEnc]; simp only [pairBitEnc_length]
        have : (boolBitEnc b).length = 1 := rfl; omega
      have hst_l := hst_any has ca hca
      have hin_l : (pairBitEnc stage2UTagStEnc natEnc ((Q, (has, ca)), y)).length + 1 ≤ 20 * W := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hstep_b := hCs ((Q, (has, ca)), y) trivial; dsimp only at hstep_b
      have hstep_t : tmStage2PackUTagStep.timeOf ((Q, (has, ca)), y) ≤ 400 * (Cs * W ^ 2) := by
        have hsq : ((pairBitEnc stage2UTagStEnc natEnc ((Q, (has, ca)), y)).length + 1) ^ 2 ≤ 400 * W ^ 2 := by
          calc _ ≤ (20 * W) ^ 2 := Nat.pow_le_pow_left hin_l 2
            _ = 400 * W ^ 2 := by ring
        calc _ ≤ Cs * (400 * W ^ 2) := le_trans hstep_b.1 (Nat.mul_le_mul_left Cs hsq)
          _ = 400 * (Cs * W ^ 2) := by ring
      have hstep_s : tmStage2PackUTagStep.spaceOf ((Q, (has, ca)), y) ≤ 20 * (Cs * W) := by
        calc _ ≤ Cs * (20 * W) := le_trans hstep_b.2.1 (Nat.mul_le_mul_left Cs hin_l)
          _ = 20 * (Cs * W) := by ring
      have hmul_s : (900 * Cs + 600) * ((rest.length + 1) * W ^ 2) =
          (900 * Cs + 600) * (rest.length * W ^ 2) + 900 * (Cs * W ^ 2) + 600 * W ^ 2 := by ring
      have h80 : 80 * (Cs * W) + 600 * W = (80 * Cs + 600) * W := by ring
      have hnil : (listBitEnc natEnc []).length = 0 := rfl
      have hsing : (listBitEnc natEnc [y / Q]).length ≤ 4 * W := by
        simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
      cases has
      · have hih := ih Q true (y / Q) W hQW hα hrest
        have hst'_l := hst_any true (y / Q) hα
        simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
          stage2PackUTagStep, Bool.not_false, ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at hih ⊢
        refine ⟨by omega, fun a ha => ?_, hih.2.2.1, hih.2.2.2.1, by omega, by omega⟩
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hih.2.1 a ha1
        · rw [List.mem_singleton.mp ha2]; exact hα
      · by_cases heq : y / Q = ca
        · have hih := ih Q true ca W hQW hca hrest
          have hst'_l := hst_any true ca hca
          simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
            stage2PackUTagStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heq, List.append_nil, List.length_cons] at hih ⊢
          exact ⟨by omega, hih.2.1, hih.2.2.1, hih.2.2.2.1, by omega, by omega⟩
        · have hih := ih Q true (y / Q) W hQW hα hrest
          have hst'_l := hst_any true (y / Q) hα
          simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
            stage2PackUTagStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heq,
            List.length_append, List.length_cons, List.length_nil] at hih ⊢
          refine ⟨by omega, fun a ha => ?_, hih.2.2.1, hih.2.2.2.1, by omega, by omega⟩
          rcases List.mem_append.mp ha with ha1 | ha2
          · exact hih.2.1 a ha1
          · rw [List.mem_singleton.mp ha2]; exact hα
  refine ⟨100000 * Cs + 100000, fun Q uTags W hQW hu => ?_⟩
  set N := uTags.length
  have hW_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
      _ = W ^ 2 := (sq W).symm
  have hNW_NW2 : (N + 1) * W ≤ (N + 1) * W ^ 2 := Nat.mul_le_mul_left _ hW_sq
  have hW_NW : W ≤ (N + 1) * W := Nat.le_mul_of_pos_left W (by omega)
  have h0_l : (natEnc 0).length = 0 := by simp [natEnc_length]
  have hs := hscan uTags Q false 0 W hQW (by omega) hu
  set scanRes := PrimeCounting.listScanRev stage2PackUTagStep (Q, (false, 0)) uTags
  have htags_len : (stage2PackUTags Q uTags).length ≤ N := by
    dsimp only [stage2PackUTags]; rw [List.length_reverse]; exact hs.1
  have htags_el : ∀ α ∈ stage2PackUTags Q uTags, (natEnc α).length ≤ W := fun α hα =>
    hs.2.1 α (List.mem_reverse.mp hα)
  have htags_l : (listBitEnc natEnc (stage2PackUTags Q uTags)).length ≤ (stage2PackUTags Q uTags).length * (2 * W + 2) :=
    listBitEnc_length_le_uniform natEnc W _ htags_el
  have hu_l : (listBitEnc natEnc uTags).length ≤ 4 * ((N + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W uTags hu
    calc _ ≤ N * (2 * W + 2) := h1
      _ ≤ (N + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * ((N + 1) * W) := by ring
  have hQ_l : (natEnc Q).length ≤ W := by omega
  have hin_l : (pairBitEnc natEnc (listBitEnc natEnc) (Q, uTags)).length ≤ 10 * ((N + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hout_l : (listBitEnc natEnc scanRes.2).length ≤ 4 * ((N + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W scanRes.2 hs.2.1
    calc _ ≤ scanRes.2.length * (2 * W + 2) := h1
      _ ≤ (N + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * ((N + 1) * W) := by ring
  have h1_NW : 1 ≤ (N + 1) * W := le_trans hW_pos hW_NW
  have hst_l : (stage2UTagStEnc scanRes.1).length ≤ 10 * W := by
    dsimp only [stage2UTagStEnc]; simp only [pairBitEnc_length]
    have h1 : (natEnc scanRes.1.1).length ≤ W := by rw [hs.2.2.1]; omega
    have h2 : (natEnc scanRes.1.2.2).length ≤ W := hs.2.2.2.1
    have h3 : (boolBitEnc scanRes.1.2.1).length = 1 := rfl; omega
  have hscan_o : (pairBitEnc stage2UTagStEnc (listBitEnc natEnc) scanRes).length ≤ 28 * ((N + 1) * W) := by
    have hpe := pairBitEnc_length stage2UTagStEnc (listBitEnc natEnc) scanRes; omega
  have hinit_l : (stage2UTagStEnc (Q, (false, 0))).length ≤ 10 * W := by
    dsimp only [stage2UTagStEnc]; simp only [pairBitEnc_length]
    have : (boolBitEnc false).length = 1 := rfl; omega
  have hpair_o : (pairBitEnc stage2UTagStEnc (listBitEnc natEnc) ((Q, (false, 0)), uTags)).length ≤ 28 * ((N + 1) * W) := by
    have hpe := pairBitEnc_length stage2UTagStEnc (listBitEnc natEnc) ((Q, (false, 0)), uTags); dsimp only at hpe; omega
  have hres_def : PrimeCounting.listScanRev stage2PackUTagStep (Q, (false, 0)) uTags = scanRes := rfl
  have hsc_t : (tmListScanStream tmStage2PackUTagStep).timeOf ((Q, (false, 0)), uTags) ≤
      (2000 * Cs + 2000) * ((N + 1) * W ^ 2) := by
    have h0 := tmListScanStream_timeOf_le tmStage2PackUTagStep ((Q, (false, 0)), uTags)
    dsimp only at h0; rw [hres_def] at h0
    have h1 : (900 * Cs + 600) * (N * W ^ 2) ≤ (900 * Cs + 600) * ((N + 1) * W ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have h2 : 2 * ((900 * Cs + 600) * ((N + 1) * W ^ 2)) + 600 * ((N + 1) * W ^ 2) ≤
        (2000 * Cs + 2000) * ((N + 1) * W ^ 2) := by
      have : 2 * ((900 * Cs + 600) * ((N + 1) * W ^ 2)) + 600 * ((N + 1) * W ^ 2) =
          (1800 * Cs + 1800) * ((N + 1) * W ^ 2) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by clear * -; omega)
    have h3 : (900 * Cs + 600) * (uTags.length * W ^ 2) ≤ (900 * Cs + 600) * ((N + 1) * W ^ 2) := h1
    omega
  have hsc_s : (tmListScanStream tmStage2PackUTagStep).spaceOf ((Q, (false, 0)), uTags) ≤
      (200 * Cs + 1000) * ((N + 1) * W) := by
    have h0 := tmListScanStream_spaceOf_le tmStage2PackUTagStep ((Q, (false, 0)), uTags)
    dsimp only at h0; rw [hres_def] at h0
    have h1 : (80 * Cs + 600) * W ≤ (80 * Cs + 600) * ((N + 1) * W) := Nat.mul_le_mul_left _ hW_NW
    have h2 : (80 * Cs + 600) * ((N + 1) * W) + 200 * ((N + 1) * W) ≤ (200 * Cs + 1000) * ((N + 1) * W) := by
      have : (80 * Cs + 600) * ((N + 1) * W) + 200 * ((N + 1) * W) = (80 * Cs + 800) * ((N + 1) * W) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by clear * -; omega)
    omega
  let mQ := TM2Spec.fst natEnc (listBitEnc natEnc)
  let mTags := TM2Spec.snd natEnc (listBitEnc natEnc)
  let mInitSt := TM2Spec.pair mQ (TM2Spec.const _ (pairBitEnc boolBitEnc natEnc) (false, 0))
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mTags) (tmListScanStream tmStage2PackUTagStep)
  let mSnd := TM2Spec.comp mScan (TM2Spec.snd stage2UTagStEnc (listBitEnc natEnc))
  have ⟨hQ_t, hQ_s⟩ := tm_fst_ts natEnc (listBitEnc natEnc) (Q, uTags) hQ_l hu_l
  have ⟨hT_t, hT_s⟩ := tm_snd_ts natEnc (listBitEnc natEnc) (Q, uTags) hQ_l hu_l
  have hcf_l : (pairBitEnc boolBitEnc natEnc (false, 0)).length ≤ 4 := by
    rw [pairBitEnc_length]; dsimp only; have : (boolBitEnc false).length = 1 := rfl; omega
  have ⟨hCF_t, hCF_s⟩ := tm_const_ts (pairBitEnc natEnc (listBitEnc natEnc)) (pairBitEnc boolBitEnc natEnc) (false, 0) (Q, uTags) hin_l hcf_l
  have ⟨hInit_t, hInit_s, _⟩ := tm_pair_ts mQ _ (Q, uTags) hQ_t hQ_s hCF_t hCF_s hin_l hQ_l hcf_l
  have ⟨hPr_t, hPr_s, _⟩ := tm_pair_ts mInitSt mTags (Q, uTags) hInit_t hInit_s hT_t hT_s hin_l hinit_l hu_l
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts (TM2Spec.pair mInitSt mTags) (tmListScanStream tmStage2PackUTagStep) (Q, uTags)
    hPr_t hPr_s hsc_t hsc_s hin_l hpair_o hscan_o
  have ⟨hSndF_t, hSndF_s⟩ := tm_snd_ts stage2UTagStEnc (listBitEnc natEnc) scanRes hst_l hout_l
  have ⟨hSnd_t, hSnd_s⟩ := tm_comp_ts mScan (TM2Spec.snd stage2UTagStEnc (listBitEnc natEnc)) (Q, uTags)
    hSc_t hSc_s hSndF_t hSndF_s hin_l hscan_o hout_l
  have hrev_t := tmListReverse_timeOf_le natEnc scanRes.2
  have hrev_s := tmListReverse_spaceOf_le natEnc scanRes.2
  have hrev_o : (listBitEnc natEnc scanRes.2.reverse).length ≤ 4 * ((N + 1) * W) := by
    rw [listBitEnc_reverse_len]; exact hout_l
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mSnd (tmListReverse natEnc) (Q, uTags) hSnd_t hSnd_s hrev_t hrev_s hin_l hout_l hrev_o
  have hdistT : (100000 * Cs + 100000) * ((N + 1) * W ^ 2) =
      100000 * (Cs * ((N + 1) * W ^ 2)) + 100000 * ((N + 1) * W ^ 2) := by ring
  have hdistS : (100000 * Cs + 100000) * ((N + 1) * W) =
      100000 * (Cs * ((N + 1) * W)) + 100000 * ((N + 1) * W) := by ring
  have hscT_exp : (2000 * Cs + 2000) * ((N + 1) * W ^ 2) =
      2000 * (Cs * ((N + 1) * W ^ 2)) + 2000 * ((N + 1) * W ^ 2) := by ring
  have hscS_exp : (200 * Cs + 1000) * ((N + 1) * W) =
      200 * (Cs * ((N + 1) * W)) + 1000 * ((N + 1) * W) := by ring
  refine ⟨?_, ?_, htags_len, htags_el, htags_l⟩
  · unfold tmStage2PackUTags
    change (TM2Spec.comp mSnd (tmListReverse natEnc)).timeOf (Q, uTags) ≤ (100000 * Cs + 100000) * ((N + 1) * W ^ 2)
    exact le_trans hAll_t (by omega)
  · unfold tmStage2PackUTags
    change (TM2Spec.comp mSnd (tmListReverse natEnc)).spaceOf (Q, uTags) ≤ (100000 * Cs + 100000) * ((N + 1) * W)
    exact le_trans hAll_s (by omega)

attribute [irreducible] tmStage2PackUTagStep tmStage2PackUTags

abbrev Stage2UFlatSt := ℕ × (Bool × (ℕ × ℕ))
abbrev stage2UFlatStEnc : Stage2UFlatSt → List Bool :=
  pairBitEnc natEnc (pairBitEnc boolBitEnc nat2Enc)
abbrev natFxEnc : ℕ × FxComplex → List Bool := pairBitEnc natEnc fxComplexEnc

noncomputable def tmStage2PackUFlatStep :
    TM2Spec (pairBitEnc stage2UFlatStEnc natFxEnc) (pairBitEnc (listBitEnc fxComplexEnc) stage2UFlatStEnc)
      stage2PackUFlatStep :=
  let mSt := TM2Spec.fst stage2UFlatStEnc natFxEnc
  let mKV := TM2Spec.snd stage2UFlatStEnc natFxEnc
  let mQ := TM2Spec.comp mSt (TM2Spec.fst natEnc (pairBitEnc boolBitEnc nat2Enc))
  let mHCN := TM2Spec.comp mSt (TM2Spec.snd natEnc (pairBitEnc boolBitEnc nat2Enc))
  let mHas := TM2Spec.comp mHCN (TM2Spec.fst boolBitEnc nat2Enc)
  let mCN := TM2Spec.comp mHCN (TM2Spec.snd boolBitEnc nat2Enc)
  let mCur := TM2Spec.comp mCN (TM2Spec.fst natEnc natEnc)
  let mNext := TM2Spec.comp mCN (TM2Spec.snd natEnc natEnc)
  let mTag := TM2Spec.comp mKV (TM2Spec.fst natEnc fxComplexEnc)
  let mVal := TM2Spec.comp mKV (TM2Spec.snd natEnc fxComplexEnc)
  let mDM := TM2Spec.comp (TM2Spec.pair mTag mQ) tmNatDivMod
  let mAlpha := TM2Spec.comp mDM (TM2Spec.fst natEnc natEnc)
  let mI := TM2Spec.comp mDM (TM2Spec.snd natEnc natEnc)
  let mI1 := TM2Spec.comp (TM2Spec.pair mI (TM2Spec.const _ natEnc 1)) tmNatAdd
  let mEq := TM2Spec.comp (TM2Spec.pair mAlpha mCur) tmNatEq
  let mZ := TM2Spec.const (pairBitEnc stage2UFlatStEnc natFxEnc) fxComplexEnc (0, 0)
  let mT := TM2Spec.const (pairBitEnc stage2UFlatStEnc natFxEnc) boolBitEnc true
  let mRep1 := TM2Spec.comp (TM2Spec.pair mI mZ) (tmReplicate fxComplexEnc)
  let mBr1 := TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mVal mRep1) (tmListCons fxComplexEnc))
    (TM2Spec.pair mQ (TM2Spec.pair mT (TM2Spec.pair mAlpha mI1)))
  let mGap2 := TM2Spec.comp (TM2Spec.pair mI mNext) tmNatSub
  let mRep2 := TM2Spec.comp (TM2Spec.pair mGap2 mZ) (tmReplicate fxComplexEnc)
  let mBr2 := TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mVal mRep2) (tmListCons fxComplexEnc))
    (TM2Spec.pair mQ (TM2Spec.pair mT (TM2Spec.pair mCur mI1)))
  let mTail := TM2Spec.comp (TM2Spec.pair mQ mNext) tmNatSub
  let mGap3 := TM2Spec.comp (TM2Spec.pair mTail mI) tmNatAdd
  let mRep3 := TM2Spec.comp (TM2Spec.pair mGap3 mZ) (tmReplicate fxComplexEnc)
  let mBr3 := TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mVal mRep3) (tmListCons fxComplexEnc))
    (TM2Spec.pair mQ (TM2Spec.pair mT (TM2Spec.pair mAlpha mI1)))
  tmSpecCongr (TM2Spec.cond mHas (TM2Spec.cond mEq mBr2 mBr3) mBr1) (fun q => by
    dsimp only [stage2PackUFlatStep]
    cases q.1.2.1
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h : q.2.1 / q.1.1 = q.1.2.2.1 <;> simp [h])

set_option maxHeartbeats 400000 in
private lemma hasTSO_tmStage2PackUFlatStep :
    HasTSO
      (fun q =>
        let S := (pairBitEnc stage2UFlatStEnc natFxEnc q).length + 1
        let L := (stage2PackUFlatStep q).1.length
        S ^ 2 + (L + 1) * S)
      (fun q =>
        let S := (pairBitEnc stage2UFlatStEnc natFxEnc q).length + 1
        let L := (stage2PackUFlatStep q).1.length
        (L + 1) * S)
      (fun q =>
        let S := (pairBitEnc stage2UFlatStEnc natFxEnc q).length + 1
        let L := (stage2PackUFlatStep q).1.length
        (L + 1) * S) tmStage2PackUFlatStep := by
  have hSt := hasTSO_fst stage2UFlatStEnc natFxEnc
  have hKV := hasTSO_snd stage2UFlatStEnc natFxEnc
  have hQ := hasTSOOn_comp (fun _ _ => trivial) hSt (hasTSO_fst natEnc (pairBitEnc boolBitEnc nat2Enc))
  have hHCN := hasTSOOn_comp (fun _ _ => trivial) hSt (hasTSO_snd natEnc (pairBitEnc boolBitEnc nat2Enc))
  have hHas := hasTSOOn_comp (fun _ _ => trivial) hHCN (hasTSO_fst boolBitEnc nat2Enc)
  have hCN := hasTSOOn_comp (fun _ _ => trivial) hHCN (hasTSO_snd boolBitEnc nat2Enc)
  have hCur := hasTSOOn_comp (fun _ _ => trivial) hCN (hasTSO_fst natEnc natEnc)
  have hNext := hasTSOOn_comp (fun _ _ => trivial) hCN (hasTSO_snd natEnc natEnc)
  have hTag := hasTSOOn_comp (fun _ _ => trivial) hKV (hasTSO_fst natEnc fxComplexEnc)
  have hVal := hasTSOOn_comp (fun _ _ => trivial) hKV (hasTSO_snd natEnc fxComplexEnc)
  have hDM := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hTag hQ) hasTSO_tmNatDivMod
  have hAlpha := hasTSOOn_comp (fun _ _ => trivial) hDM (hasTSO_fst natEnc natEnc)
  have hI := hasTSOOn_comp (fun _ _ => trivial) hDM (hasTSO_snd natEnc natEnc)
  have hI1 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hI (hasTSO_const _ natEnc 1)) hasTSO_tmNatAdd
  have hEq := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hAlpha hCur) hasTSO_tmNatEq
  have hZ := hasTSO_const (pairBitEnc stage2UFlatStEnc natFxEnc) fxComplexEnc (0, 0)
  have hT := hasTSO_const (pairBitEnc stage2UFlatStEnc natFxEnc) boolBitEnc true
  have hRep1 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hI hZ) (hasTSO_tmReplicate fxComplexEnc)
  have hBr1 := hasTSOOn_pair (hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hVal hRep1) (hasTSO_tmListCons fxComplexEnc))
    (hasTSOOn_pair hQ (hasTSOOn_pair hT (hasTSOOn_pair hAlpha hI1)))
  have hGap2 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hI hNext) hasTSO_tmNatSub
  have hRep2 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hGap2 hZ) (hasTSO_tmReplicate fxComplexEnc)
  have hBr2 := hasTSOOn_pair (hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hVal hRep2) (hasTSO_tmListCons fxComplexEnc))
    (hasTSOOn_pair hQ (hasTSOOn_pair hT (hasTSOOn_pair hCur hI1)))
  have hTail := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hQ hNext) hasTSO_tmNatSub
  have hGap3 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hTail hI) hasTSO_tmNatAdd
  have hRep3 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hGap3 hZ) (hasTSO_tmReplicate fxComplexEnc)
  have hBr3 := hasTSOOn_pair (hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hVal hRep3) (hasTSO_tmListCons fxComplexEnc))
    (hasTSOOn_pair hQ (hasTSOOn_pair hT (hasTSOOn_pair hAlpha hI1)))
  have hAll := hasTSOOn_cond_true hHas (hasTSOOn_cond_true hEq hBr2 hBr3) hBr1
  refine hasTSOOn_congr _ (fun q => by
      dsimp only [stage2PackUFlatStep]
      cases q.1.2.1
      · simp
      · by_cases h : q.2.1 / q.1.1 = q.1.2.2.1 <;> simp [h])
    (hasTSOOn_mono 2000 (fun _ _ => trivial) ?_ ?_ ?_ hAll) <;>
  · intro q _
    set S := (pairBitEnc stage2UFlatStEnc natFxEnc q).length + 1
    have hS_pos : 1 ≤ S := by omega
    have hS_sq : S ≤ S ^ 2 := by
      calc S = S * 1 := (Nat.mul_one S).symm
        _ ≤ S * S := Nat.mul_le_mul_left S hS_pos
        _ = S ^ 2 := (sq S).symm
    have hQ_l : (natEnc q.1.1).length ≤ S := by dsimp only [S, stage2UFlatStEnc]; simp only [pairBitEnc_length]; omega
    have hT_l : (natEnc q.2.1).length ≤ S := by dsimp only [S, natFxEnc]; simp only [pairBitEnc_length]; omega
    have hV_l : (fxComplexEnc q.2.2).length ≤ S := by dsimp only [S, natFxEnc]; simp only [pairBitEnc_length]; omega
    have hN_l : (natEnc q.1.2.2.2).length ≤ S := by dsimp only [S, stage2UFlatStEnc, nat2Enc]; simp only [pairBitEnc_length]; omega
    have hC_l : (natEnc q.1.2.2.1).length ≤ S := by dsimp only [S, stage2UFlatStEnc, nat2Enc]; simp only [pairBitEnc_length]; omega
    have hA_l : (natEnc (q.2.1 / q.1.1)).length ≤ S := le_trans (natEnc_length_div_le _ _) hT_l
    have hI_l : (natEnc (q.2.1 % q.1.1)).length ≤ S := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hT_l
    have h1_l : (natEnc 1).length = 1 := by simp [natEnc_length]
    have hI1_l : (natEnc (q.2.1 % q.1.1 + 1)).length ≤ S + 1 := by
      have := natEnc_length_add_le (q.2.1 % q.1.1) 1; omega
    have hZ_l : (fxComplexEnc (0, 0)).length = 5 := by dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl
    have hdm_sq : ((natEnc q.2.1).length + (natEnc q.1.1).length + 1) ^ 2 ≤ 9 * S ^ 2 := by
      have : (natEnc q.2.1).length + (natEnc q.1.1).length + 1 ≤ 3 * S := by omega
      calc _ ≤ (3 * S) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 9 * S ^ 2 := by ring
    have hgap2_l : (natEnc (q.2.1 % q.1.1 - q.1.2.2.2)).length ≤ S := le_trans (natEnc_length_sub_le _ _) hI_l
    have htail_l : (natEnc (q.1.1 - q.1.2.2.2)).length ≤ S := le_trans (natEnc_length_sub_le _ _) hQ_l
    have hgap3_l : (natEnc ((q.1.1 - q.1.2.2.2) + q.2.1 % q.1.1)).length ≤ S + 1 := by
      have := natEnc_length_add_le (q.1.1 - q.1.2.2.2) (q.2.1 % q.1.1); omega
    have hV1_l : (intBitEnc q.2.2.1).length ≤ S := by
      dsimp only [fxComplexEnc] at hV_l; rw [pairBitEnc_length] at hV_l; omega
    have hV2_l : (intBitEnc q.2.2.2).length ≤ S := by
      dsimp only [fxComplexEnc] at hV_l; rw [pairBitEnc_length] at hV_l; omega
    have hrep_len_fx : ∀ (m : ℕ), (listBitEnc fxComplexEnc (List.replicate m (0, 0))).length ≤ m * 12 := fun m => by
      have h1 := listBitEnc_length_le_uniform fxComplexEnc 5 (List.replicate m (0, 0))
        (fun z hz => by rw [List.eq_of_mem_replicate hz, hZ_l])
      rw [List.length_replicate] at h1; exact h1
    have hcons_len_fx : ∀ (z : FxComplex) (zs : List FxComplex),
        (listBitEnc fxComplexEnc (z :: zs)).length = 2 * (fxComplexEnc z).length + 2 + (listBitEnc fxComplexEnc zs).length := fun z zs => by
      simp [listBitEnc_length]
    dsimp only [stage2PackUFlatStep]
    have hbl : ∀ b, (boolBitEnc b).length = 1 := fun _ => rfl
    have hS_def' : (pairBitEnc stage2UFlatStEnc natFxEnc q).length = S - 1 := by omega
    cases hhas : q.1.2.1
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_replicate,
        h1_l, hZ_l]
      try rw [hS_def']
      simp only [pairBitEnc_length, h1_l, hbl]
      have hrl := hrep_len_fx (q.2.1 % q.1.1)
      have hmul1 : (q.2.1 % q.1.1 + 1) * ((natEnc (q.2.1 % q.1.1)).length + 5 + 1) ≤ 7 * ((q.2.1 % q.1.1 + 1 + 1) * S) := by
        calc _ ≤ (q.2.1 % q.1.1 + 1 + 1) * (7 * S) := Nat.mul_le_mul (by omega) (by omega)
          _ = 7 * ((q.2.1 % q.1.1 + 1 + 1) * S) := by ring
      have hmul2 : S ≤ (q.2.1 % q.1.1 + 1 + 1) * S := Nat.le_mul_of_pos_left S (by omega)
      have hmul3 : q.2.1 % q.1.1 * 12 ≤ 12 * ((q.2.1 % q.1.1 + 1 + 1) * S) := by
        calc q.2.1 % q.1.1 * 12 ≤ (q.2.1 % q.1.1 + 1 + 1) * (12 * S) := Nat.mul_le_mul (by omega) (by omega)
          _ = 12 * ((q.2.1 % q.1.1 + 1 + 1) * S) := by ring
      have hmul4 : (q.2.1 % q.1.1 + 1) * 12 ≤ 12 * ((q.2.1 % q.1.1 + 1 + 1) * S) := by
        calc _ ≤ (q.2.1 % q.1.1 + 1 + 1) * (12 * S) := Nat.mul_le_mul (by omega) (by omega)
          _ = 12 * ((q.2.1 % q.1.1 + 1 + 1) * S) := by ring
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : q.2.1 / q.1.1 = q.1.2.2.1
      · simp only [heq, decide_true, ↓reduceIte, List.length_cons, List.length_replicate,
          h1_l, hZ_l]
        try rw [hS_def']
        simp only [pairBitEnc_length, h1_l, hbl]
        set g := q.2.1 % q.1.1 - q.1.2.2.2
        have hrl := hrep_len_fx g
        have hmul1 : (g + 1) * ((natEnc g).length + 5 + 1) ≤ 7 * ((g + 1 + 1) * S) := by
          calc _ ≤ (g + 1 + 1) * (7 * S) := Nat.mul_le_mul (by omega) (by omega)
            _ = 7 * ((g + 1 + 1) * S) := by ring
        have hmul2 : S ≤ (g + 1 + 1) * S := Nat.le_mul_of_pos_left S (by omega)
        have hmul3 : g * 12 ≤ 12 * ((g + 1 + 1) * S) := by
          calc g * 12 ≤ (g + 1 + 1) * (12 * S) := Nat.mul_le_mul (by omega) (by omega)
            _ = 12 * ((g + 1 + 1) * S) := by ring
        have hmul4 : (g + 1) * 12 ≤ 12 * ((g + 1 + 1) * S) := by
          calc _ ≤ (g + 1 + 1) * (12 * S) := Nat.mul_le_mul (by omega) (by omega)
            _ = 12 * ((g + 1 + 1) * S) := by ring
        omega
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_replicate,
          h1_l, hZ_l]
        try rw [hS_def']
        simp only [pairBitEnc_length, h1_l, hbl]
        set g := (q.1.1 - q.1.2.2.2) + q.2.1 % q.1.1
        have hrl := hrep_len_fx g
        have hmul1 : (g + 1) * ((natEnc g).length + 5 + 1) ≤ 8 * ((g + 1 + 1) * S) := by
          calc _ ≤ (g + 1 + 1) * (8 * S) := Nat.mul_le_mul (by omega) (by omega)
            _ = 8 * ((g + 1 + 1) * S) := by ring
        have hmul2 : S ≤ (g + 1 + 1) * S := Nat.le_mul_of_pos_left S (by omega)
        have hmul3 : g * 12 ≤ 12 * ((g + 1 + 1) * S) := by
          calc g * 12 ≤ (g + 1 + 1) * (12 * S) := Nat.mul_le_mul (by omega) (by omega)
            _ = 12 * ((g + 1 + 1) * S) := by ring
        have hmul4 : (g + 1) * 12 ≤ 12 * ((g + 1 + 1) * S) := by
          calc _ ≤ (g + 1 + 1) * (12 * S) := Nat.mul_le_mul (by omega) (by omega)
            _ = 12 * ((g + 1 + 1) * S) := by ring
        omega

noncomputable def tmStage2PackUFlat :
    TM2Spec (pairBitEnc natEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc)
      (fun p => stage2PackUFlat p.1 p.2) :=
  let mQ := TM2Spec.fst natEnc (listBitEnc natFxEnc)
  let mPs := TM2Spec.snd natEnc (listBitEnc natFxEnc)
  let mInitSt := TM2Spec.pair mQ (TM2Spec.const _ (pairBitEnc boolBitEnc nat2Enc) (false, (0, 0)))
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mPs) (tmListScanStream tmStage2PackUFlatStep)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst stage2UFlatStEnc (listBitEnc fxComplexEnc))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd stage2UFlatStEnc (listBitEnc fxComplexEnc))
  let mHCN := TM2Spec.comp mSt (TM2Spec.snd natEnc (pairBitEnc boolBitEnc nat2Enc))
  let mHas := TM2Spec.comp mHCN (TM2Spec.fst boolBitEnc nat2Enc)
  let mNext := TM2Spec.comp (TM2Spec.comp mHCN (TM2Spec.snd boolBitEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mTailLen := TM2Spec.comp (TM2Spec.pair mQ mNext) tmNatSub
  let mZ := TM2Spec.const (pairBitEnc natEnc (listBitEnc natFxEnc)) fxComplexEnc (0, 0)
  let mTail := TM2Spec.comp (TM2Spec.pair mTailLen mZ) (tmReplicate fxComplexEnc)
  let mWithTail := TM2Spec.cond mHas (TM2Spec.comp (TM2Spec.pair mTail mOut) (tmListAppend fxComplexEnc)) mOut
  tmSpecCongr (TM2Spec.comp mWithTail (tmListReverse fxComplexEnc)) (fun _ => rfl)

lemma tmStage2PackUFlat_bounds :
    ∃ C : ℕ, ∀ (Q : ℕ) (uPairs : List (ℕ × FxComplex)) (W : ℕ),
      (natEnc Q).length + 10 ≤ W →
      (∀ p ∈ uPairs, (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      let flat := stage2PackUFlat Q uPairs
      tmStage2PackUFlat.timeOf (Q, uPairs) ≤ C * ((uPairs.length + 1) * W ^ 2 + (flat.length + 1) * W) ∧
      tmStage2PackUFlat.spaceOf (Q, uPairs) ≤ C * ((flat.length + uPairs.length + 1) * W) ∧
      (∀ z ∈ flat, (fxComplexEnc z).length ≤ W) ∧
      (listBitEnc fxComplexEnc flat).length ≤ flat.length * (2 * W + 2) := by
  obtain ⟨Cs, hCs⟩ := hasTSO_tmStage2PackUFlatStep
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxComplexEnc
  have hZ_l : (fxComplexEnc (0, 0)).length = 5 := by dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl
  have hscan : ∀ (ys : List (ℕ × FxComplex)) (Q : ℕ) (has : Bool) (ca ni : ℕ) (W : ℕ),
      (natEnc Q).length + 10 ≤ W → (natEnc ca).length ≤ W → (natEnc ni).length ≤ W + 1 →
      (∀ p ∈ ys, (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      let res := PrimeCounting.listScanRev stage2PackUFlatStep (Q, (has, (ca, ni))) ys
      (∀ z ∈ res.2, (fxComplexEnc z).length ≤ W) ∧
      res.1.1 = Q ∧ (natEnc res.1.2.2.1).length ≤ W ∧ (natEnc res.1.2.2.2).length ≤ W + 1 ∧
      PrimeCounting.listScanTime stage2UFlatStEnc natFxEnc fxComplexEnc stage2PackUFlatStep tmStage2PackUFlatStep.timeOf
        (Q, (has, (ca, ni))) ys ≤ (3500 * Cs + 500) * (ys.length * W ^ 2 + res.2.length * W) ∧
      PrimeCounting.listScanSpace stage2UFlatStEnc natFxEnc fxComplexEnc stage2PackUFlatStep tmStage2PackUFlatStep.spaceOf
        (Q, (has, (ca, ni))) ys ≤ (100 * Cs + 500) * ((res.2.length + 1) * W) := by
    intro ys; induction ys with
    | nil =>
      intro Q has ca ni W hQW hca hni _
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_nil,
        zero_mul, add_zero, Nat.zero_le, List.not_mem_nil, false_implies, implies_true, true_and]
      have hst : (stage2UFlatStEnc (Q, (has, (ca, ni)))).length ≤ 14 * W := by
        dsimp only [stage2UFlatStEnc, nat2Enc]; simp only [pairBitEnc_length]
        have : (boolBitEnc has).length = 1 := rfl; omega
      have h500 : 500 * W ≤ (100 * Cs + 500) * (1 * W) := by rw [one_mul]; exact Nat.mul_le_mul_right W (by omega)
      have h0_1 : (0 + 1) * W = 1 * W := by ring
      have h0_le : (0 : ℕ) ≤ 100 * Cs := Nat.zero_le _
      exact ⟨hca, hni, by rw [h0_1]; omega⟩
    | cons y rest ih =>
      intro Q has ca ni W hQW hca hni hys
      rcases y with ⟨k0, v0⟩
      obtain ⟨hk0, hv0⟩ := hys (k0, v0) (List.mem_cons_self ..)
      have hrest : ∀ p ∈ rest, (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W :=
        fun p hp => hys p (List.mem_cons_of_mem _ hp)
      have hW_pos : 1 ≤ W := by omega
      have hW_sq : W ≤ W ^ 2 := by
        calc W = W * 1 := (Nat.mul_one W).symm
          _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
          _ = W ^ 2 := (sq W).symm
      have hα : (natEnc (k0 / Q)).length ≤ W := le_trans (natEnc_length_div_le k0 Q) hk0
      have hi : (natEnc (k0 % Q)).length ≤ W := le_trans (natEnc_length_mono (Nat.mod_le k0 Q)) hk0
      have h1_l : (natEnc 1).length = 1 := by simp [natEnc_length]
      have hi1 : (natEnc (k0 % Q + 1)).length ≤ W + 1 := by
        have := natEnc_length_add_le (k0 % Q) 1; omega
      have hst_any : ∀ (b : Bool) (c n' : ℕ), (natEnc c).length ≤ W → (natEnc n').length ≤ W + 1 →
          (stage2UFlatStEnc (Q, (b, (c, n')))).length ≤ 14 * W := fun b c n' hc hn => by
        dsimp only [stage2UFlatStEnc, nat2Enc]; simp only [pairBitEnc_length]
        have : (boolBitEnc b).length = 1 := rfl; omega
      have hst_l := hst_any has ca ni hca hni
      have hy_l : (natFxEnc (k0, v0)).length ≤ 5 * W := by dsimp only [natFxEnc]; rw [pairBitEnc_length]; omega
      have hin_l : (pairBitEnc stage2UFlatStEnc natFxEnc ((Q, (has, (ca, ni))), (k0, v0))).length + 1 ≤ 40 * W := by
        have hpe := pairBitEnc_length stage2UFlatStEnc natFxEnc ((Q, (has, (ca, ni))), (k0, v0)); dsimp only at hpe; omega
      set stepRes := stage2PackUFlatStep ((Q, (has, (ca, ni))), (k0, v0))
      set L0 := stepRes.1.length
      have hstep_el : ∀ z ∈ stepRes.1, (fxComplexEnc z).length ≤ W := by
        intro z hz; dsimp only [stepRes, stage2PackUFlatStep] at hz
        cases has
        · simp only [Bool.not_false, ↓reduceIte, List.mem_cons] at hz
          rcases hz with rfl | hz'; exact hv0; rw [List.eq_of_mem_replicate hz', hZ_l]; omega
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz
          split_ifs at hz
          · rcases List.mem_cons.mp hz with rfl | hz'; exact hv0; rw [List.eq_of_mem_replicate hz', hZ_l]; omega
          · rcases List.mem_cons.mp hz with rfl | hz'; exact hv0; rw [List.eq_of_mem_replicate hz', hZ_l]; omega
      have hstep_out_l : (listBitEnc fxComplexEnc stepRes.1).length ≤ 3 * (L0 * W) := by
        have h1 := listBitEnc_length_le_uniform fxComplexEnc W stepRes.1 hstep_el
        calc _ ≤ L0 * (2 * W + 2) := h1
          _ ≤ L0 * (3 * W) := Nat.mul_le_mul_left L0 (by omega)
          _ = 3 * (L0 * W) := by ring
      have hstep_b := hCs ((Q, (has, (ca, ni))), (k0, v0)) trivial; dsimp only at hstep_b
      have hstep_t : tmStage2PackUFlatStep.timeOf ((Q, (has, (ca, ni))), (k0, v0)) ≤
          1600 * (Cs * W ^ 2) + 40 * (Cs * ((L0 + 1) * W)) := by
        have h1 : ((pairBitEnc stage2UFlatStEnc natFxEnc ((Q, (has, (ca, ni))), (k0, v0))).length + 1) ^ 2 ≤ 1600 * W ^ 2 := by
          calc _ ≤ (40 * W) ^ 2 := Nat.pow_le_pow_left hin_l 2
            _ = 1600 * W ^ 2 := by ring
        have h2 : (L0 + 1) * ((pairBitEnc stage2UFlatStEnc natFxEnc ((Q, (has, (ca, ni))), (k0, v0))).length + 1) ≤
            40 * ((L0 + 1) * W) := by
          calc _ ≤ (L0 + 1) * (40 * W) := Nat.mul_le_mul_left _ hin_l
            _ = 40 * ((L0 + 1) * W) := by ring
        have hL0_def : (stage2PackUFlatStep ((Q, (has, (ca, ni))), (k0, v0))).1.length = L0 := rfl
        rw [hL0_def] at hstep_b
        calc _ ≤ Cs * (1600 * W ^ 2 + 40 * ((L0 + 1) * W)) := le_trans hstep_b.1 (Nat.mul_le_mul_left Cs (by omega))
          _ = 1600 * (Cs * W ^ 2) + 40 * (Cs * ((L0 + 1) * W)) := by ring
      have hstep_s : tmStage2PackUFlatStep.spaceOf ((Q, (has, (ca, ni))), (k0, v0)) ≤ 40 * (Cs * ((L0 + 1) * W)) := by
        have h2 : (L0 + 1) * ((pairBitEnc stage2UFlatStEnc natFxEnc ((Q, (has, (ca, ni))), (k0, v0))).length + 1) ≤
            40 * ((L0 + 1) * W) := by
          calc _ ≤ (L0 + 1) * (40 * W) := Nat.mul_le_mul_left _ hin_l
            _ = 40 * ((L0 + 1) * W) := by ring
        have hL0_def : (stage2PackUFlatStep ((Q, (has, (ca, ni))), (k0, v0))).1.length = L0 := rfl
        rw [hL0_def] at hstep_b
        calc _ ≤ Cs * (40 * ((L0 + 1) * W)) := le_trans hstep_b.2.1 (Nat.mul_le_mul_left Cs h2)
          _ = 40 * (Cs * ((L0 + 1) * W)) := by ring
      have hst'_p : stepRes.2.1 = Q ∧ (natEnc stepRes.2.2.2.1).length ≤ W ∧ (natEnc stepRes.2.2.2.2).length ≤ W + 1 := by
        dsimp only [stepRes, stage2PackUFlatStep]
        cases has
        · exact ⟨rfl, hα, hi1⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact ⟨rfl, hca, hi1⟩
          · exact ⟨rfl, hα, hi1⟩
      have hst'_l : (stage2UFlatStEnc stepRes.2).length ≤ 14 * W := by
        have h1 := hst_any stepRes.2.2.1 stepRes.2.2.2.1 stepRes.2.2.2.2 hst'_p.2.1 hst'_p.2.2
        have heq_st : (Q, (stepRes.2.2.1, (stepRes.2.2.2.1, stepRes.2.2.2.2))) = stepRes.2 := by
          rw [← hst'_p.1]
        rwa [heq_st] at h1
      have hih := ih stepRes.2.1 stepRes.2.2.1 stepRes.2.2.2.1 stepRes.2.2.2.2 W
        (by rw [hst'_p.1]; exact hQW) hst'_p.2.1 hst'_p.2.2 hrest
      set restRes := PrimeCounting.listScanRev stage2PackUFlatStep stepRes.2 rest
      have hL_tot : (restRes.2 ++ stepRes.1).length = restRes.2.length + L0 := List.length_append
      have hT_all : (3500 * Cs + 500) * (((k0, v0) :: rest).length * W ^ 2 + (restRes.2.length + L0) * W) =
          (3500 * Cs + 500) * (rest.length * W ^ 2 + restRes.2.length * W) +
            3500 * (Cs * W ^ 2) + 500 * W ^ 2 + 3500 * (Cs * (L0 * W)) + 500 * (L0 * W) := by
        simp only [List.length_cons]; ring
      have hL0_exp : Cs * ((L0 + 1) * W) = Cs * (L0 * W) + Cs * W := by ring
      have hCsW_sq : Cs * W ≤ Cs * W ^ 2 := Nat.mul_le_mul_left Cs hW_sq
      have hS_mon1 : (100 * Cs + 500) * ((restRes.2.length + 1) * W) ≤
          (100 * Cs + 500) * ((restRes.2.length + L0 + 1) * W) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W (by omega))
      have hS_mon2 : (L0 + 1) * W ≤ (restRes.2.length + L0 + 1) * W :=
        Nat.mul_le_mul_right W (by omega)
      have hS_exp : (100 * Cs + 500) * ((restRes.2.length + L0 + 1) * W) =
          100 * (Cs * ((restRes.2.length + L0 + 1) * W)) + 500 * ((restRes.2.length + L0 + 1) * W) := by ring
      have hCs_mon : Cs * ((L0 + 1) * W) ≤ Cs * ((restRes.2.length + L0 + 1) * W) := Nat.mul_le_mul_left Cs hS_mon2
      have hW_mon : W ≤ (restRes.2.length + L0 + 1) * W := Nat.le_mul_of_pos_left W (by omega)
      have hL0W_mon : L0 * W ≤ (restRes.2.length + L0 + 1) * W := Nat.mul_le_mul_right W (by omega)
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace] at hih ⊢
      have hstep_eq_fold : stage2PackUFlatStep ((Q, (has, (ca, ni))), (k0, v0)) = stepRes := rfl
      have hst_eq : (stepRes.2.1, (stepRes.2.2.1, (stepRes.2.2.2.1, stepRes.2.2.2.2))) = stepRes.2 := rfl
      rw [hst_eq] at hih
      rw [hstep_eq_fold]
      refine ⟨fun z hz => ?_, by rw [hih.2.1, hst'_p.1], hih.2.2.1, hih.2.2.2.1, ?_, ?_⟩
      · rcases List.mem_append.mp hz with hz1 | hz2
        · exact hih.1 z hz1
        · exact hstep_el z hz2
      · have hlen_g : (restRes.2 ++ stepRes.1).length = restRes.2.length + L0 := hL_tot
        change _ ≤ (3500 * Cs + 500) * (((k0, v0) :: rest).length * W ^ 2 + (restRes.2 ++ stepRes.1).length * W)
        rw [hlen_g, hT_all]; omega
      · have hlen_g : (restRes.2 ++ stepRes.1).length = restRes.2.length + L0 := hL_tot
        change _ ≤ (100 * Cs + 500) * (((restRes.2 ++ stepRes.1).length + 1) * W)
        rw [hlen_g]; omega
  refine ⟨2 * 10 ^ 8 * Cs + 2 * 10 ^ 8 * Crep + 2 * 10 ^ 8, fun Q uPairs W hQW hu => ?_⟩
  set N := uPairs.length
  set scanRes := PrimeCounting.listScanRev stage2PackUFlatStep (Q, (false, (0, 0))) uPairs
  set flat := stage2PackUFlat Q uPairs
  have hflat_def : flat = (if scanRes.1.2.1 then List.replicate (Q - scanRes.1.2.2.2) (0, 0) ++ scanRes.2 else scanRes.2).reverse := rfl
  have hW_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
      _ = W ^ 2 := (sq W).symm
  have h0_l : (natEnc 0).length = 0 := by simp [natEnc_length]
  have hs := hscan uPairs Q false 0 0 W hQW (by omega) (by omega) hu
  set R := flat.length
  have hscan_len_le : scanRes.2.length ≤ R := by
    dsimp only [R]; rw [hflat_def, List.length_reverse]
    cases scanRes.1.2.1 <;> simp
  have htail_len_le : (if scanRes.1.2.1 then Q - scanRes.1.2.2.2 else 0) ≤ R := by
    dsimp only [R]; rw [hflat_def, List.length_reverse]
    cases scanRes.1.2.1 <;> simp
  have hflat_el : ∀ z ∈ flat, (fxComplexEnc z).length ≤ W := by
    intro z hz; rw [hflat_def] at hz
    have hz' := List.mem_reverse.mp hz
    cases h : scanRes.1.2.1
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hz'; exact hs.1 z hz'
    · simp only [h, ↓reduceIte, List.mem_append] at hz'
      rcases hz' with h1 | h2
      · rw [List.eq_of_mem_replicate h1, hZ_l]; omega
      · exact hs.1 z h2
  have hflat_l : (listBitEnc fxComplexEnc flat).length ≤ R * (2 * W + 2) :=
    listBitEnc_length_le_uniform fxComplexEnc W flat hflat_el
  set BT := (N + 1) * W ^ 2 + (R + 1) * W
  set BS := (R + N + 1) * W
  have hW_BS : W ≤ BS := Nat.le_mul_of_pos_left W (by omega)
  have hNW_BS : (N + 1) * W ≤ BS := Nat.mul_le_mul_right W (by omega)
  have hRW_BS : (R + 1) * W ≤ BS := Nat.mul_le_mul_right W (by omega)
  have hBS_BT : BS ≤ BT := by
    have h1 : (N + 1) * W ≤ (N + 1) * W ^ 2 := Nat.mul_le_mul_left _ hW_sq
    have h2 : BS = N * W + (R + 1) * W := by dsimp only [BS]; ring
    have h3 : N * W ≤ (N + 1) * W := Nat.mul_le_mul_right W (by omega)
    omega
  have hQ_l : (natEnc Q).length ≤ W := by omega
  have hu_l : (listBitEnc natFxEnc uPairs).length ≤ 12 * BS := by
    have h1 := listBitEnc_length_le_uniform natFxEnc (5 * W) uPairs (fun p hp => by
      have := hu p hp; dsimp only [natFxEnc]; rw [pairBitEnc_length]; omega)
    calc _ ≤ N * (2 * (5 * W) + 2) := h1
      _ ≤ (R + N + 1) * (12 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 12 * BS := by dsimp only [BS]; ring
  have hin_l : (pairBitEnc natEnc (listBitEnc natFxEnc) (Q, uPairs)).length ≤ 18 * BS := by
    have hpe := pairBitEnc_length natEnc (listBitEnc natFxEnc) (Q, uPairs); dsimp only at hpe; omega
  have hout_l : (listBitEnc fxComplexEnc scanRes.2).length ≤ 3 * BS := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W scanRes.2 hs.1
    calc _ ≤ scanRes.2.length * (2 * W + 2) := h1
      _ ≤ (R + N + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * BS := by dsimp only [BS]; ring
  have hflat_l' : (listBitEnc fxComplexEnc flat).length ≤ 3 * BS := by
    calc _ ≤ R * (2 * W + 2) := hflat_l
      _ ≤ (R + N + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * BS := by dsimp only [BS]; ring
  have hst_l : (stage2UFlatStEnc scanRes.1).length ≤ 14 * W := by
    dsimp only [stage2UFlatStEnc, nat2Enc]; simp only [pairBitEnc_length]
    have h1 : (natEnc scanRes.1.1).length ≤ W := by rw [hs.2.1]; omega
    have h2 : (natEnc scanRes.1.2.2.1).length ≤ W := hs.2.2.1
    have h3 : (natEnc scanRes.1.2.2.2).length ≤ W + 1 := hs.2.2.2.1
    have h4 : (boolBitEnc scanRes.1.2.1).length = 1 := rfl; omega
  have hscan_o : (pairBitEnc stage2UFlatStEnc (listBitEnc fxComplexEnc) scanRes).length ≤ 34 * BS := by
    rw [pairBitEnc_length]; omega
  have hinit_l : (stage2UFlatStEnc (Q, (false, (0, 0)))).length ≤ 10 * W := by
    dsimp only [stage2UFlatStEnc, nat2Enc]; simp only [pairBitEnc_length]
    have : (boolBitEnc false).length = 1 := rfl; omega
  have hpair_o : (pairBitEnc stage2UFlatStEnc (listBitEnc natFxEnc) ((Q, (false, (0, 0))), uPairs)).length ≤ 36 * BS := by
    have hpe := pairBitEnc_length stage2UFlatStEnc (listBitEnc natFxEnc) ((Q, (false, (0, 0))), uPairs); dsimp only at hpe; omega
  have hres_def : PrimeCounting.listScanRev stage2PackUFlatStep (Q, (false, (0, 0))) uPairs = scanRes := rfl
  have hsc_t : (tmListScanStream tmStage2PackUFlatStep).timeOf ((Q, (false, (0, 0))), uPairs) ≤
      (8000 * Cs + 2000) * BT := by
    have h0 := tmListScanStream_timeOf_le tmStage2PackUFlatStep ((Q, (false, (0, 0))), uPairs)
    dsimp only at h0; rw [hres_def] at h0
    have h1 : N * W ^ 2 + scanRes.2.length * W ≤ BT := by
      have ha : N * W ^ 2 ≤ (N + 1) * W ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have hb : scanRes.2.length * W ≤ (R + 1) * W := Nat.mul_le_mul_right W (by omega)
      omega
    have h2 := le_trans hs.2.2.2.2.1 (Nat.mul_le_mul_left _ h1)
    have h3 : 2 * ((3500 * Cs + 500) * BT) + 600 * BT = (7000 * Cs + 1600) * BT := by ring
    have h4 : (7000 * Cs + 1600) * BT ≤ (8000 * Cs + 2000) * BT := Nat.mul_le_mul_right BT (by clear * -; omega)
    omega
  have hsc_s : (tmListScanStream tmStage2PackUFlatStep).spaceOf ((Q, (false, (0, 0))), uPairs) ≤
      (200 * Cs + 1000) * BS := by
    have h0 := tmListScanStream_spaceOf_le tmStage2PackUFlatStep ((Q, (false, (0, 0))), uPairs)
    dsimp only at h0; rw [hres_def] at h0
    have h1 : (scanRes.2.length + 1) * W ≤ BS := Nat.mul_le_mul_right W (by omega)
    have h2 := le_trans hs.2.2.2.2.2 (Nat.mul_le_mul_left _ h1)
    have h3 : (100 * Cs + 500) * BS + 200 * BS = (100 * Cs + 700) * BS := by ring
    have h4 : (100 * Cs + 700) * BS ≤ (200 * Cs + 1000) * BS := Nat.mul_le_mul_right BS (by clear * -; omega)
    omega
  let mQ := TM2Spec.fst natEnc (listBitEnc natFxEnc)
  let mPs := TM2Spec.snd natEnc (listBitEnc natFxEnc)
  let mInitSt := TM2Spec.pair mQ (TM2Spec.const _ (pairBitEnc boolBitEnc nat2Enc) (false, (0, 0)))
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mPs) (tmListScanStream tmStage2PackUFlatStep)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst stage2UFlatStEnc (listBitEnc fxComplexEnc))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd stage2UFlatStEnc (listBitEnc fxComplexEnc))
  let mHCN := TM2Spec.comp mSt (TM2Spec.snd natEnc (pairBitEnc boolBitEnc nat2Enc))
  let mHas := TM2Spec.comp mHCN (TM2Spec.fst boolBitEnc nat2Enc)
  let mNext := TM2Spec.comp (TM2Spec.comp mHCN (TM2Spec.snd boolBitEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mTailLen := TM2Spec.comp (TM2Spec.pair mQ mNext) tmNatSub
  let mZ := TM2Spec.const (pairBitEnc natEnc (listBitEnc natFxEnc)) fxComplexEnc (0, 0)
  let mTail := TM2Spec.comp (TM2Spec.pair mTailLen mZ) (tmReplicate fxComplexEnc)
  let mWithTail := TM2Spec.cond mHas (TM2Spec.comp (TM2Spec.pair mTail mOut) (tmListAppend fxComplexEnc)) mOut
  have ⟨hQ_t, hQ_s⟩ := tm_fst_ts natEnc (listBitEnc natFxEnc) (Q, uPairs) hQ_l hu_l
  have ⟨hP_t, hP_s⟩ := tm_snd_ts natEnc (listBitEnc natFxEnc) (Q, uPairs) hQ_l hu_l
  have hcf_l : (pairBitEnc boolBitEnc nat2Enc (false, (0, 0))).length ≤ 10 := by
    dsimp only [nat2Enc]; simp only [pairBitEnc_length]
    rw [h0_l]; have : (boolBitEnc false).length = 1 := rfl; omega
  have ⟨hCF_t, hCF_s⟩ := tm_const_ts (pairBitEnc natEnc (listBitEnc natFxEnc)) (pairBitEnc boolBitEnc nat2Enc) (false, (0, 0)) (Q, uPairs) hin_l hcf_l
  have ⟨hInit_t, hInit_s, _⟩ := tm_pair_ts mQ _ (Q, uPairs) hQ_t hQ_s hCF_t hCF_s hin_l hQ_l hcf_l
  have ⟨hPr_t, hPr_s, _⟩ := tm_pair_ts mInitSt mPs (Q, uPairs) hInit_t hInit_s hP_t hP_s hin_l hinit_l hu_l
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts (TM2Spec.pair mInitSt mPs) (tmListScanStream tmStage2PackUFlatStep) (Q, uPairs)
    hPr_t hPr_s hsc_t hsc_s hin_l hpair_o hscan_o
  have ⟨hStF_t, hStF_s⟩ := tm_fst_ts stage2UFlatStEnc (listBitEnc fxComplexEnc) scanRes hst_l hout_l
  have ⟨hSt_t, hSt_s⟩ := tm_comp_ts mScan (TM2Spec.fst _ _) (Q, uPairs) hSc_t hSc_s hStF_t hStF_s hin_l hscan_o hst_l
  have ⟨hOutF_t, hOutF_s⟩ := tm_snd_ts stage2UFlatStEnc (listBitEnc fxComplexEnc) scanRes hst_l hout_l
  have ⟨hOut_t, hOut_s⟩ := tm_comp_ts mScan (TM2Spec.snd _ _) (Q, uPairs) hSc_t hSc_s hOutF_t hOutF_s hin_l hscan_o hout_l
  have hHCN_l : (pairBitEnc boolBitEnc nat2Enc scanRes.1.2).length ≤ 6 * W := by
    dsimp only [nat2Enc]; simp only [pairBitEnc_length]
    have h2 : (natEnc scanRes.1.2.2.1).length ≤ W := hs.2.2.1
    have h3 : (natEnc scanRes.1.2.2.2).length ≤ W + 1 := hs.2.2.2.1
    have h4 : (boolBitEnc scanRes.1.2.1).length = 1 := rfl; omega
  have hsr1_l : (natEnc scanRes.1.1).length ≤ W := by rw [hs.2.1]; omega
  have ⟨hHCNF_t, hHCNF_s⟩ := tm_snd_ts natEnc (pairBitEnc boolBitEnc nat2Enc) scanRes.1 hsr1_l hHCN_l
  have ⟨hHCN_t, hHCN_s⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) (Q, uPairs) hSt_t hSt_s hHCNF_t hHCNF_s hin_l hst_l hHCN_l
  have hCN_l : (nat2Enc scanRes.1.2.2).length ≤ 4 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]
    have h2 : (natEnc scanRes.1.2.2.1).length ≤ W := hs.2.2.1
    have h3 : (natEnc scanRes.1.2.2.2).length ≤ W + 1 := hs.2.2.2.1; omega
  have hHas_l : (boolBitEnc scanRes.1.2.1).length ≤ 1 := le_rfl
  have ⟨hHasF_t, hHasF_s⟩ := tm_fst_ts boolBitEnc nat2Enc scanRes.1.2 hHas_l hCN_l
  have ⟨hHas_t, hHas_s⟩ := tm_comp_ts mHCN (TM2Spec.fst _ _) (Q, uPairs) hHCN_t hHCN_s hHasF_t hHasF_s hin_l hHCN_l hHas_l
  have hwt_l : (listBitEnc fxComplexEnc (if scanRes.1.2.1 then List.replicate (Q - scanRes.1.2.2.2) (0, 0) ++ scanRes.2 else scanRes.2)).length ≤ 3 * BS := by
    have : (listBitEnc fxComplexEnc (if scanRes.1.2.1 then List.replicate (Q - scanRes.1.2.2.2) (0, 0) ++ scanRes.2 else scanRes.2)).length =
        (listBitEnc fxComplexEnc flat).length := by
      dsimp only [flat, stage2PackUFlat]; rw [listBitEnc_reverse_len]
    omega
  -- Bound `if scanRes.1.2.1 then mTailApp else mOut` cleanly!
  have hbr_ts : (if scanRes.1.2.1 then (TM2Spec.comp (TM2Spec.pair mTail mOut) (tmListAppend fxComplexEnc)).timeOf (Q, uPairs) else mOut.timeOf (Q, uPairs)) ≤
      (2 * 10 ^ 7 * Cs + 10 ^ 5 * Crep + 2 * 10 ^ 7) * BT ∧
      (if scanRes.1.2.1 then (TM2Spec.comp (TM2Spec.pair mTail mOut) (tmListAppend fxComplexEnc)).spaceOf (Q, uPairs) else mOut.spaceOf (Q, uPairs)) ≤
      (5 * 10 ^ 5 * Cs + 10 ^ 5 * Crep + 5 * 10 ^ 5) * BS := by
    rcases Bool.eq_false_or_eq_true scanRes.1.2.1 with hflag | hflag
    · simp only [hflag, ↓reduceIte]
      have h1 : (8000 * Cs + 2000) * BT = 8000 * (Cs * BT) + 2000 * BT := by ring
      have h2 : (2 * 10 ^ 7 * Cs + 10 ^ 5 * Crep + 2 * 10 ^ 7) * BT =
          2 * 10 ^ 7 * (Cs * BT) + 10 ^ 5 * (Crep * BT) + 2 * 10 ^ 7 * BT := by ring
      have h3 : (200 * Cs + 1000) * BS = 200 * (Cs * BS) + 1000 * BS := by ring
      have h4 : (5 * 10 ^ 5 * Cs + 10 ^ 5 * Crep + 5 * 10 ^ 5) * BS =
          5 * 10 ^ 5 * (Cs * BS) + 10 ^ 5 * (Crep * BS) + 5 * 10 ^ 5 * BS := by ring
      -- `hflag = true` branch!
      have htl_le : Q - scanRes.1.2.2.2 ≤ R := by simpa [hflag] using htail_len_le
      have ⟨hCNF_t, hCNF_s⟩ := tm_snd_ts boolBitEnc nat2Enc scanRes.1.2 hHas_l hCN_l
      have ⟨hCN_t, hCN_s⟩ := tm_comp_ts mHCN (TM2Spec.snd _ _) (Q, uPairs) hHCN_t hHCN_s hCNF_t hCNF_s hin_l hHCN_l hCN_l
      have hNext_l : (natEnc scanRes.1.2.2.2).length ≤ 2 * W := by
        have h3' : (natEnc scanRes.1.2.2.2).length ≤ W + 1 := hs.2.2.2.1; omega
      have hCur_l : (natEnc scanRes.1.2.2.1).length ≤ W := hs.2.2.1
      have ⟨hNF_t, hNF_s⟩ := tm_snd_ts natEnc natEnc scanRes.1.2.2 hCur_l hNext_l
      have ⟨hNext_t, hNext_s⟩ := tm_comp_ts (TM2Spec.comp mHCN (TM2Spec.snd _ _)) (TM2Spec.snd _ _) (Q, uPairs)
        hCN_t hCN_s hNF_t hNF_s hin_l hCN_l hNext_l
      have ⟨hQN_t, hQN_s, hQN_o⟩ := tm_pair_ts mQ mNext (Q, uPairs) hQ_t hQ_s hNext_t hNext_s hin_l hQ_l hNext_l
      have hsub_t : tmNatSub.timeOf (Q, scanRes.1.2.2.2) ≤ 200 * BS := by
        have h0 := tmNatSub_timeOf_le (Q, scanRes.1.2.2.2)
        have hpe := pairBitEnc_length natEnc natEnc (Q, scanRes.1.2.2.2)
        dsimp only at h0 hpe; omega
      have hsub_s : tmNatSub.spaceOf (Q, scanRes.1.2.2.2) ≤ 200 * BS := by
        have h0 := tmNatSub_spaceOf_le (Q, scanRes.1.2.2.2)
        have hpe := pairBitEnc_length natEnc natEnc (Q, scanRes.1.2.2.2)
        dsimp only at h0 hpe; omega
      have htl_l : (natEnc (Q - scanRes.1.2.2.2)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hQ_l
      have ⟨hTL_t, hTL_s⟩ := tm_comp_ts (TM2Spec.pair mQ mNext) tmNatSub (Q, uPairs) hQN_t hQN_s hsub_t hsub_s hin_l hQN_o htl_l
      have ⟨hZ_t, hZ_s⟩ := tm_const_ts (pairBitEnc natEnc (listBitEnc natFxEnc)) fxComplexEnc (0, 0) (Q, uPairs) hin_l (by omega : (fxComplexEnc (0, 0)).length ≤ 5)
      have ⟨hTZ_t, hTZ_s, hTZ_o⟩ := tm_pair_ts mTailLen mZ (Q, uPairs) hTL_t hTL_s hZ_t hZ_s hin_l htl_l (by omega : (fxComplexEnc (0, 0)).length ≤ 5)
      have hrep_b := hCrep (Q - scanRes.1.2.2.2, (0, 0)) trivial; dsimp only at hrep_b
      have hrep_arg : (Q - scanRes.1.2.2.2 + 1) * ((natEnc (Q - scanRes.1.2.2.2)).length + 5 + 1) ≤ 2 * BS := by
        calc _ ≤ (R + N + 1) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ = 2 * BS := by dsimp only [BS]; ring
      have hrep_t : (tmReplicate fxComplexEnc).timeOf (Q - scanRes.1.2.2.2, (0, 0)) ≤ 2 * (Crep * BT) :=
        le_trans hrep_b.1 (by
          rw [hZ_l]
          calc Crep * _ ≤ Crep * (2 * BT) := Nat.mul_le_mul_left Crep (le_trans hrep_arg (by omega))
            _ = 2 * (Crep * BT) := by ring)
      have hrep_s : (tmReplicate fxComplexEnc).spaceOf (Q - scanRes.1.2.2.2, (0, 0)) ≤ 2 * (Crep * BS) :=
        le_trans hrep_b.2.1 (by
          rw [hZ_l]
          calc Crep * _ ≤ Crep * (2 * BS) := Nat.mul_le_mul_left Crep hrep_arg
            _ = 2 * (Crep * BS) := by ring)
      have htail_o : (listBitEnc fxComplexEnc (List.replicate (Q - scanRes.1.2.2.2) (0, 0))).length ≤ 2 * BS := by
        have h1' := listBitEnc_length_le_uniform fxComplexEnc 5 (List.replicate (Q - scanRes.1.2.2.2) (0, 0))
          (fun z hz => by rw [List.eq_of_mem_replicate hz, hZ_l])
        rw [List.length_replicate] at h1'
        calc _ ≤ R * 12 := by omega
          _ ≤ (R + N + 1) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ = 2 * BS := by dsimp only [BS]; ring
      have ⟨hTail_t, hTail_s⟩ := tm_comp_ts (TM2Spec.pair mTailLen mZ) (tmReplicate fxComplexEnc) (Q, uPairs)
        hTZ_t hTZ_s hrep_t hrep_s hin_l hTZ_o htail_o
      have ⟨hTO_t, hTO_s, hTO_o⟩ := tm_pair_ts mTail mOut (Q, uPairs) hTail_t hTail_s hOut_t hOut_s hin_l htail_o hout_l
      have happ_t : (tmListAppend fxComplexEnc).timeOf (List.replicate (Q - scanRes.1.2.2.2) (0, 0), scanRes.2) ≤ 200 * BS := by
        have h0 := tmListAppend_timeOf_le fxComplexEnc (List.replicate (Q - scanRes.1.2.2.2) (0, 0), scanRes.2)
        have hpe := pairBitEnc_length (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (List.replicate (Q - scanRes.1.2.2.2) (0, 0), scanRes.2)
        dsimp only at h0 hpe; omega
      have happ_s : (tmListAppend fxComplexEnc).spaceOf (List.replicate (Q - scanRes.1.2.2.2) (0, 0), scanRes.2) ≤ 200 * BS := by
        have h0 := tmListAppend_spaceOf_le fxComplexEnc (List.replicate (Q - scanRes.1.2.2.2) (0, 0), scanRes.2)
        have hpe := pairBitEnc_length (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (List.replicate (Q - scanRes.1.2.2.2) (0, 0), scanRes.2)
        dsimp only at h0 hpe; omega
      have happ_o : (listBitEnc fxComplexEnc (List.replicate (Q - scanRes.1.2.2.2) (0, 0) ++ scanRes.2)).length ≤ 5 * BS := by
        rw [listBitEnc_append_len]; omega
      have ⟨hApp_t, hApp_s⟩ := tm_comp_ts (TM2Spec.pair mTail mOut) (tmListAppend fxComplexEnc) (Q, uPairs)
        hTO_t hTO_s happ_t happ_s hin_l hTO_o happ_o
      exact ⟨le_trans hApp_t (by omega), le_trans hApp_s (by omega)⟩
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte]
      have h1 : (8000 * Cs + 2000) * BT = 8000 * (Cs * BT) + 2000 * BT := by ring
      have h2 : (2 * 10 ^ 7 * Cs + 10 ^ 5 * Crep + 2 * 10 ^ 7) * BT =
          2 * 10 ^ 7 * (Cs * BT) + 10 ^ 5 * (Crep * BT) + 2 * 10 ^ 7 * BT := by ring
      have h3 : (200 * Cs + 1000) * BS = 200 * (Cs * BS) + 1000 * BS := by ring
      have h4 : (5 * 10 ^ 5 * Cs + 10 ^ 5 * Crep + 5 * 10 ^ 5) * BS =
          5 * 10 ^ 5 * (Cs * BS) + 10 ^ 5 * (Crep * BS) + 5 * 10 ^ 5 * BS := by ring
      exact ⟨le_trans hOut_t (by omega), le_trans hOut_s (by omega)⟩
  have ⟨hWT_t, hWT_s⟩ := tm_cond_ts mHas (TM2Spec.comp (TM2Spec.pair mTail mOut) (tmListAppend fxComplexEnc)) mOut
    (Q, uPairs) hHas_t hHas_s hbr_ts.1 hbr_ts.2 hin_l hwt_l
  have hrev_t := tmListReverse_timeOf_le fxComplexEnc
    (if scanRes.1.2.1 then List.replicate (Q - scanRes.1.2.2.2) (0, 0) ++ scanRes.2 else scanRes.2)
  have hrev_s := tmListReverse_spaceOf_le fxComplexEnc
    (if scanRes.1.2.1 then List.replicate (Q - scanRes.1.2.2.2) (0, 0) ++ scanRes.2 else scanRes.2)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mWithTail (tmListReverse fxComplexEnc) (Q, uPairs)
    hWT_t hWT_s hrev_t hrev_s hin_l hwt_l hflat_l'
  have h1 : (8000 * Cs + 2000) * BT = 8000 * (Cs * BT) + 2000 * BT := by ring
  have h2 : (2 * 10 ^ 7 * Cs + 10 ^ 5 * Crep + 2 * 10 ^ 7) * BT =
      2 * 10 ^ 7 * (Cs * BT) + 10 ^ 5 * (Crep * BT) + 2 * 10 ^ 7 * BT := by ring
  have h3 : (200 * Cs + 1000) * BS = 200 * (Cs * BS) + 1000 * BS := by ring
  have h4 : (5 * 10 ^ 5 * Cs + 10 ^ 5 * Crep + 5 * 10 ^ 5) * BS =
      5 * 10 ^ 5 * (Cs * BS) + 10 ^ 5 * (Crep * BS) + 5 * 10 ^ 5 * BS := by ring
  have h5 : (2 * 10 ^ 8 * Cs + 2 * 10 ^ 8 * Crep + 2 * 10 ^ 8) * BT =
      2 * 10 ^ 8 * (Cs * BT) + 2 * 10 ^ 8 * (Crep * BT) + 2 * 10 ^ 8 * BT := by ring
  have h6 : (2 * 10 ^ 8 * Cs + 2 * 10 ^ 8 * Crep + 2 * 10 ^ 8) * BS =
      2 * 10 ^ 8 * (Cs * BS) + 2 * 10 ^ 8 * (Crep * BS) + 2 * 10 ^ 8 * BS := by ring
  refine ⟨?_, ?_, hflat_el, hflat_l⟩
  · unfold tmStage2PackUFlat
    change (TM2Spec.comp mWithTail (tmListReverse fxComplexEnc)).timeOf (Q, uPairs) ≤ (2 * 10 ^ 8 * Cs + 2 * 10 ^ 8 * Crep + 2 * 10 ^ 8) * BT
    exact le_trans hAll_t (by omega)
  · unfold tmStage2PackUFlat
    change (TM2Spec.comp mWithTail (tmListReverse fxComplexEnc)).spaceOf (Q, uPairs) ≤ (2 * 10 ^ 8 * Cs + 2 * 10 ^ 8 * Crep + 2 * 10 ^ 8) * BS
    exact le_trans hAll_s (by omega)

attribute [irreducible] tmStage2PackUFlatStep tmStage2PackUFlat

/-! ## Section 3: `tmStage2BuildV01` and `tmPolyMulFxScaledPair M` -/

abbrev fxPairEnc : FxComplex × FxComplex → List Bool := pairBitEnc fxComplexEnc fxComplexEnc

noncomputable def tmStage2BuildVStep :
    TM2Spec (pairBitEnc stage2VStEnc natFxEnc) (pairBitEnc (listBitEnc fxPairEnc) stage2VStEnc)
      stage2BuildVStep :=
  let mSt := TM2Spec.fst stage2VStEnc natFxEnc
  let mKV := TM2Spec.snd stage2VStEnc natFxEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst stage2VCtxEnc (pairBitEnc natEnc fxPairEnc))
  let mCurAcc := TM2Spec.comp mSt (TM2Spec.snd stage2VCtxEnc (pairBitEnc natEnc fxPairEnc))
  let mCurJ := TM2Spec.comp mCurAcc (TM2Spec.fst natEnc fxPairEnc)
  let mAcc := TM2Spec.comp mCurAcc (TM2Spec.snd natEnc fxPairEnc)
  let mAcc0 := TM2Spec.comp mAcc (TM2Spec.fst fxComplexEnc fxComplexEnc)
  let mAcc1 := TM2Spec.comp mAcc (TM2Spec.snd fxComplexEnc fxComplexEnc)
  -- Extract ctx fields: `(((W1, Q), (B1, R2)), ((P_f2, t), α))`
  let mCtxL := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc natEnc))
  let mCtxR := TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc natEnc))
  let mW1 := TM2Spec.comp (TM2Spec.comp mCtxL (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mB1R2 := TM2Spec.comp mCtxL (TM2Spec.snd nat2Enc nat2Enc)
  let mPf2T := TM2Spec.comp mCtxR (TM2Spec.fst nat2Enc natEnc)
  let mAlpha := TM2Spec.comp mCtxR (TM2Spec.snd nat2Enc natEnc)
  let mVTag := TM2Spec.comp mKV (TM2Spec.fst natEnc fxComplexEnc)
  let mVal := TM2Spec.comp mKV (TM2Spec.snd natEnc fxComplexEnc)
  let mDM := TM2Spec.comp (TM2Spec.pair mVTag mW1) tmNatDivMod
  let mJ := TM2Spec.comp mDM (TM2Spec.fst natEnc natEnc)
  let mBeta := TM2Spec.comp mDM (TM2Spec.snd natEnc natEnc)
  let mS := TM2Spec.comp (TM2Spec.pair mAlpha mBeta) tmNatAdd
  let mCarry := TM2Spec.comp (TM2Spec.pair mW1 mS) tmNatLe
  let mW := TM2Spec.cond mCarry (TM2Spec.comp (TM2Spec.pair mS mW1) tmNatSub) mS
  let mPhi := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mB1R2 mPf2T) mW) tmChannelPhi
  let mZ := TM2Spec.const (pairBitEnc stage2VStEnc natFxEnc) fxComplexEnc (0, 0)
  let mD0 := TM2Spec.cond mPhi (TM2Spec.cond mCarry mZ mVal) mZ
  let mD1 := TM2Spec.cond mPhi (TM2Spec.cond mCarry mVal mZ) mZ
  let mEqJ := TM2Spec.comp (TM2Spec.pair mJ mCurJ) tmNatEq
  -- Same-j branch
  let mAdd0 := TM2Spec.comp (TM2Spec.pair mAcc0 mD0) tmFxAdd
  let mAdd1 := TM2Spec.comp (TM2Spec.pair mAcc1 mD1) tmFxAdd
  let mNil := TM2Spec.const (pairBitEnc stage2VStEnc natFxEnc) (listBitEnc fxPairEnc) []
  let mSame := TM2Spec.pair mNil (TM2Spec.pair mCtx (TM2Spec.pair mCurJ (TM2Spec.pair mAdd0 mAdd1)))
  -- New-j branch
  let mGap1 := TM2Spec.comp (TM2Spec.pair mJ mCurJ) tmNatSub
  let mGap := TM2Spec.comp (TM2Spec.pair mGap1 (TM2Spec.const _ natEnc 1)) tmNatSub
  let mZZ := TM2Spec.const (pairBitEnc stage2VStEnc natFxEnc) fxPairEnc ((0, 0), (0, 0))
  let mRep := TM2Spec.comp (TM2Spec.pair mGap mZZ) (tmReplicate fxPairEnc)
  let mSingAcc := TM2Spec.comp (TM2Spec.pair mAcc mNil) (tmListCons fxPairEnc)
  let mEmit := TM2Spec.comp (TM2Spec.pair mRep mSingAcc) (tmListAppend fxPairEnc)
  let mNew := TM2Spec.pair mEmit (TM2Spec.pair mCtx (TM2Spec.pair mJ (TM2Spec.pair mD0 mD1)))
  tmSpecCongr (TM2Spec.cond mEqJ mSame mNew) (fun q => by
    dsimp only [stage2BuildVStep]
    by_cases h : q.2.1 / q.1.1.1.1.1 = q.1.2.1 <;> simp [h])

/-- Channel evaluation cost helper for `Stage2VCtx`. -/
def stage2ChCost (W1 R2 P_f2 t : ℕ) : ℕ :=
  ((natEnc t).length + 1) * ((natEnc W1).length + (natEnc R2).length + (natEnc P_f2).length + 2) ^ 2 +
    ((natEnc t).length + 1) ^ 2 + 1

set_option maxHeartbeats 1200000 in
private lemma hasTSOOn_tmStage2BuildVStep :
    HasTSOOn (fun q : Stage2VSt × (ℕ × FxComplex) => q.1.1.2.2 < q.1.1.1.1.1)
      (fun q =>
        let S := (pairBitEnc stage2VStEnc natFxEnc q).length + 1
        let L := (stage2BuildVStep q).1.length
        let ch := stage2ChCost q.1.1.1.1.1 q.1.1.1.2.2 q.1.1.2.1.1 q.1.1.2.1.2
        S ^ 2 + ch + (L + 1) * S)
      (fun q =>
        let S := (pairBitEnc stage2VStEnc natFxEnc q).length + 1
        let L := (stage2BuildVStep q).1.length
        (L + 1) * S)
      (fun q =>
        let S := (pairBitEnc stage2VStEnc natFxEnc q).length + 1
        let L := (stage2BuildVStep q).1.length
        (L + 1) * S) tmStage2BuildVStep := by
  have hSt := hasTSO_fst stage2VStEnc natFxEnc
  have hKV := hasTSO_snd stage2VStEnc natFxEnc
  have hCtx := hasTSOOn_comp (fun _ _ => trivial) hSt (hasTSO_fst stage2VCtxEnc (pairBitEnc natEnc fxPairEnc))
  have hCurAcc := hasTSOOn_comp (fun _ _ => trivial) hSt (hasTSO_snd stage2VCtxEnc (pairBitEnc natEnc fxPairEnc))
  have hCurJ := hasTSOOn_comp (fun _ _ => trivial) hCurAcc (hasTSO_fst natEnc fxPairEnc)
  have hAcc := hasTSOOn_comp (fun _ _ => trivial) hCurAcc (hasTSO_snd natEnc fxPairEnc)
  have hAcc0 := hasTSOOn_comp (fun _ _ => trivial) hAcc (hasTSO_fst fxComplexEnc fxComplexEnc)
  have hAcc1 := hasTSOOn_comp (fun _ _ => trivial) hAcc (hasTSO_snd fxComplexEnc fxComplexEnc)
  have hCtxL := hasTSOOn_comp (fun _ _ => trivial) hCtx (hasTSO_fst (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc natEnc))
  have hCtxR := hasTSOOn_comp (fun _ _ => trivial) hCtx (hasTSO_snd (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc natEnc))
  have hW1 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_comp (fun _ _ => trivial) hCtxL (hasTSO_fst nat2Enc nat2Enc)) (hasTSO_fst natEnc natEnc)
  have hB1R2 := hasTSOOn_comp (fun _ _ => trivial) hCtxL (hasTSO_snd nat2Enc nat2Enc)
  have hPf2T := hasTSOOn_comp (fun _ _ => trivial) hCtxR (hasTSO_fst nat2Enc natEnc)
  have hAlpha := hasTSOOn_comp (fun _ _ => trivial) hCtxR (hasTSO_snd nat2Enc natEnc)
  have hVTag := hasTSOOn_comp (fun _ _ => trivial) hKV (hasTSO_fst natEnc fxComplexEnc)
  have hVal := hasTSOOn_comp (fun _ _ => trivial) hKV (hasTSO_snd natEnc fxComplexEnc)
  have hDM := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hVTag hW1) hasTSO_tmNatDivMod
  have hJ := hasTSOOn_comp (fun _ _ => trivial) hDM (hasTSO_fst natEnc natEnc)
  have hBeta := hasTSOOn_comp (fun _ _ => trivial) hDM (hasTSO_snd natEnc natEnc)
  have hS := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hAlpha hBeta) hasTSO_tmNatAdd
  have hCarry := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hW1 hS) hasTSO_tmNatLe
  have hW_raw := hasTSOOn_cond_true hCarry
    (hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hS hW1) hasTSO_tmNatSub)
    hS
  -- Collapse `hW`, `hPhi`, `hD0`, `hD1` to flat bounds so `hAll` has ZERO exponential blowup!
  let Sq : Stage2VSt × (ℕ × FxComplex) → ℕ := fun q => (pairBitEnc stage2VStEnc natFxEnc q).length + 1
  let Chq : Stage2VSt × (ℕ × FxComplex) → ℕ := fun q =>
    stage2ChCost q.1.1.1.1.1 q.1.1.1.2.2 q.1.1.2.1.1 q.1.1.2.1.2
  have hParts_fn : ∀ q : Stage2VSt × (ℕ × FxComplex),
      (natEnc q.1.1.1.1.1).length + (natEnc q.1.1.1.1.2).length +
      (natEnc q.1.1.1.2.1).length + (natEnc q.1.1.1.2.2).length +
      (natEnc q.1.1.2.1.1).length + (natEnc q.1.1.2.1.2).length + (natEnc q.1.1.2.2).length +
      (natEnc q.1.2.1).length + (natEnc q.2.1).length + (fxComplexEnc q.2.2).length +
      (fxComplexEnc q.1.2.2.1).length + (fxComplexEnc q.1.2.2.2).length +
      (stage2VCtxEnc q.1.1).length + (fxPairEnc q.1.2.2).length ≤ 6 * Sq q := fun q => by
    dsimp only [Sq, stage2VStEnc, stage2VCtxEnc, natFxEnc, fxPairEnc, nat2Enc]
    simp only [pairBitEnc_length]; omega
  have hSq_sq : ∀ q, Sq q ≤ Sq q ^ 2 := fun q => by
    have h1 : 1 ≤ Sq q := Nat.succ_pos _
    calc Sq q = Sq q * 1 := (Nat.mul_one _).symm
      _ ≤ Sq q * Sq q := Nat.mul_le_mul_left _ h1
      _ = Sq q ^ 2 := (sq _).symm
  have hParts_int : ∀ q : Stage2VSt × (ℕ × FxComplex),
      (intBitEnc q.2.2.1).length + (intBitEnc q.2.2.2).length +
      (intBitEnc q.1.2.2.1.1).length + (intBitEnc q.1.2.2.1.2).length +
      (intBitEnc q.1.2.2.2.1).length + (intBitEnc q.1.2.2.2.2).length ≤ 6 * Sq q := fun q => by
    dsimp only [Sq, stage2VStEnc, stage2VCtxEnc, natFxEnc, fxPairEnc, fxComplexEnc, nat2Enc]
    simp only [pairBitEnc_length]; omega
  have hSub_le : ∀ q : Stage2VSt × (ℕ × FxComplex),
      (pairBitEnc stage2VCtxEnc (pairBitEnc natEnc fxPairEnc) q.1).length ≤ Sq q ∧
      (pairBitEnc natEnc fxComplexEnc q.2).length ≤ Sq q ∧
      (pairBitEnc (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc natEnc) q.1.1).length ≤ Sq q ∧
      (pairBitEnc natEnc fxPairEnc q.1.2).length ≤ Sq q ∧
      (pairBitEnc nat2Enc nat2Enc q.1.1.1).length ≤ Sq q ∧
      (pairBitEnc nat2Enc natEnc q.1.1.2).length ≤ Sq q ∧
      (pairBitEnc natEnc natEnc q.1.1.1.1).length ≤ Sq q ∧
      (nat2Enc q.1.1.1.2).length ≤ Sq q ∧
      (nat2Enc q.1.1.2.1).length ≤ Sq q ∧
      (natEnc q.1.1.1.1.1).length ≤ Sq q ∧ (natEnc q.1.1.2.2).length ≤ Sq q ∧
      (natEnc q.1.2.1).length ≤ Sq q ∧
      (pairBitEnc fxComplexEnc fxComplexEnc q.1.2.2).length ≤ Sq q ∧
      (fxComplexEnc q.1.2.2.1).length ≤ Sq q ∧ (fxComplexEnc q.1.2.2.2).length ≤ Sq q ∧
      (natEnc q.2.1).length ≤ Sq q ∧ (fxComplexEnc q.2.2).length ≤ Sq q := fun q => by
    have h0 : (pairBitEnc stage2VCtxEnc (pairBitEnc natEnc fxPairEnc) q.1).length ≤ Sq q ∧
        (pairBitEnc natEnc fxComplexEnc q.2).length ≤ Sq q := by
      have hp := pairBitEnc_length stage2VStEnc natFxEnc q
      dsimp only [Sq]
      exact ⟨by change (stage2VStEnc q.1).length ≤ _; omega, by change (natFxEnc q.2).length ≤ _; omega⟩
    have h1 : (pairBitEnc (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc natEnc) q.1.1).length ≤ Sq q ∧
        (pairBitEnc natEnc fxPairEnc q.1.2).length ≤ Sq q := by
      have hp := pairBitEnc_length stage2VCtxEnc (pairBitEnc natEnc fxPairEnc) q.1
      exact ⟨by change (stage2VCtxEnc q.1.1).length ≤ Sq q; omega, by omega⟩
    have h2 : (pairBitEnc nat2Enc nat2Enc q.1.1.1).length ≤ Sq q ∧ (pairBitEnc nat2Enc natEnc q.1.1.2).length ≤ Sq q := by
      have hp := pairBitEnc_length (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc natEnc) q.1.1; omega
    have h3 : (pairBitEnc natEnc natEnc q.1.1.1.1).length ≤ Sq q ∧ (nat2Enc q.1.1.1.2).length ≤ Sq q := by
      have hp := pairBitEnc_length nat2Enc nat2Enc q.1.1.1
      exact ⟨by change (nat2Enc q.1.1.1.1).length ≤ Sq q; omega, by omega⟩
    have h4 : (nat2Enc q.1.1.2.1).length ≤ Sq q ∧ (natEnc q.1.1.2.2).length ≤ Sq q := by
      have hp := pairBitEnc_length nat2Enc natEnc q.1.1.2; omega
    have h5 : (natEnc q.1.1.1.1.1).length ≤ Sq q := by
      have hp := pairBitEnc_length natEnc natEnc q.1.1.1.1; omega
    have h6 : (natEnc q.1.2.1).length ≤ Sq q ∧ (pairBitEnc fxComplexEnc fxComplexEnc q.1.2.2).length ≤ Sq q := by
      have hp := pairBitEnc_length natEnc fxPairEnc q.1.2
      exact ⟨by omega, by change (fxPairEnc q.1.2.2).length ≤ Sq q; omega⟩
    have h7 : (fxComplexEnc q.1.2.2.1).length ≤ Sq q ∧ (fxComplexEnc q.1.2.2.2).length ≤ Sq q := by
      have hp := pairBitEnc_length fxComplexEnc fxComplexEnc q.1.2.2; omega
    have h8 : (natEnc q.2.1).length ≤ Sq q ∧ (fxComplexEnc q.2.2).length ≤ Sq q := by
      have hp := pairBitEnc_length natEnc fxComplexEnc q.2; omega
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h5, h4.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2⟩
  let Pα : Stage2VSt × (ℕ × FxComplex) → Prop := fun q => q.1.1.2.2 < q.1.1.1.1.1
  have hZ_l : (fxComplexEnc (0, 0)).length = 5 := by dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl
  have hZZ_l : (fxPairEnc ((0, 0), (0, 0))).length = 17 := by dsimp only [fxPairEnc]; rw [pairBitEnc_length, hZ_l]
  have hW := hasTSOOn_mono (P' := Pα) (T' := fun q => Sq q ^ 2) (S' := Sq)
    (O' := Sq) 600 (fun _ _ => trivial)
    (fun q _ => by
      obtain ⟨hs1, hs2, hs3, _, hs4, hs5, hs6, _, _, hs9, hs10, _, _, _, _, hs11, _⟩ := hSub_le q
      have hsq := hSq_sq q; have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_div_le _ _) hs11
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      have hSl : (natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)).length ≤ 2 * Sq q + 1 := by
        have := natEnc_length_add_le q.1.1.2.2 (q.2.1 % q.1.1.1.1.1); omega
      have hSubl : (natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1 - q.1.1.1.1.1)).length ≤ 2 * Sq q + 1 :=
        le_trans (natEnc_length_sub_le _ _) hSl
      have hdm : ((natEnc q.2.1).length + (natEnc q.1.1.1.1.1).length + 1) ^ 2 ≤ 9 * Sq q ^ 2 := by
        calc _ ≤ (3 * Sq q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 9 * Sq q ^ 2 := by ring
      have hp1 := pairBitEnc_length natEnc natEnc (q.2.1, q.1.1.1.1.1)
      have hp2 := pairBitEnc_length natEnc natEnc (q.1.1.2.2, q.2.1 % q.1.1.1.1.1)
      have hp3 := pairBitEnc_length natEnc natEnc (q.1.1.1.1.1, q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)
      have hp4 := pairBitEnc_length natEnc natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1, q.1.1.1.1.1)
      have hp5 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.2.1 % q.1.1.1.1.1)
      dsimp only at hp1 hp2 hp3 hp4 hp5 ⊢
      have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl
      split_ifs <;> omega)
    (fun q _ => by
      obtain ⟨hs1, hs2, hs3, _, hs4, hs5, hs6, _, _, hs9, hs10, _, _, _, _, hs11, _⟩ := hSub_le q
      have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_div_le _ _) hs11
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      have hSl : (natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)).length ≤ 2 * Sq q + 1 := by
        have := natEnc_length_add_le q.1.1.2.2 (q.2.1 % q.1.1.1.1.1); omega
      have hSubl : (natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1 - q.1.1.1.1.1)).length ≤ 2 * Sq q + 1 :=
        le_trans (natEnc_length_sub_le _ _) hSl
      have hp1 := pairBitEnc_length natEnc natEnc (q.2.1, q.1.1.1.1.1)
      have hp2 := pairBitEnc_length natEnc natEnc (q.1.1.2.2, q.2.1 % q.1.1.1.1.1)
      have hp3 := pairBitEnc_length natEnc natEnc (q.1.1.1.1.1, q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)
      have hp4 := pairBitEnc_length natEnc natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1, q.1.1.1.1.1)
      have hp5 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.2.1 % q.1.1.1.1.1)
      dsimp only at hp1 hp2 hp3 hp4 hp5 ⊢
      have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl
      split_ifs <;> omega)
    (fun q _ => by
      obtain ⟨_, _, _, _, _, _, _, _, _, hs9, hs10, _, _, _, _, hs11, _⟩ := hSub_le q
      have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      have hSl : (natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)).length ≤ 2 * Sq q + 1 := by
        have := natEnc_length_add_le q.1.1.2.2 (q.2.1 % q.1.1.1.1.1); omega
      have hp2 := pairBitEnc_length natEnc natEnc (q.1.1.2.2, q.2.1 % q.1.1.1.1.1)
      have hp4 := pairBitEnc_length natEnc natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1, q.1.1.1.1.1)
      dsimp only at hp2 hp4 ⊢
      split_ifs <;> omega) hW_raw
  have hB1R2_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := Sq) 60 (fun _ _ => trivial)
    (fun q _ => by obtain ⟨hs1, _, hs3, _, hs4, _, _, hs7, _, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨hs1, _, hs3, _, hs4, _, _, hs7, _, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨_, _, _, _, hs4, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; omega) hB1R2
  have hPf2T_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := Sq) 60 (fun _ _ => trivial)
    (fun q _ => by obtain ⟨hs1, _, hs3, _, _, hs5, _, _, hs8, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨hs1, _, hs3, _, _, hs5, _, _, hs8, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨_, _, _, _, _, hs5, _, _, _, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; omega) hPf2T
  have hPhi_raw := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair (hasTSOOn_pair hB1R2_on hPf2T_on) hW) hasTSO_tmChannelPhi
  have hPhi := hasTSOOn_mono (P' := Pα) (T' := fun q => Sq q ^ 2 + Chq q) (S' := Sq) (O' := fun _ => 1) 200 (fun _ h => h)
    (fun q hq => by
      have hP := hParts_fn q; have hsq := hSq_sq q; have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hW1_pos : 0 < q.1.1.1.1.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
      have hβ_lt : q.2.1 % q.1.1.1.1.1 < q.1.1.1.1.1 := Nat.mod_lt _ hW1_pos
      have hw_l : (natEnc (if decide (q.1.1.1.1.1 ≤ q.1.1.2.2 + q.2.1 % q.1.1.1.1.1) then
          q.1.1.2.2 + q.2.1 % q.1.1.1.1.1 - q.1.1.1.1.1 else q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)).length ≤ (natEnc q.1.1.1.1.1).length := by
        apply natEnc_length_mono; apply le_of_lt
        split_ifs with hc <;> simp only [decide_eq_true_eq] at hc <;> omega
      have hch : ((natEnc q.1.1.2.1.2).length + 1) *
          ((natEnc (if decide (q.1.1.1.1.1 ≤ q.1.1.2.2 + q.2.1 % q.1.1.1.1.1) then
            q.1.1.2.2 + q.2.1 % q.1.1.1.1.1 - q.1.1.1.1.1 else q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)).length +
            (natEnc q.1.1.1.2.2).length + (natEnc q.1.1.2.1.1).length + 1) ^ 2 +
          ((natEnc q.1.1.2.1.2).length + 1) ^ 2 + (natEnc q.1.1.1.2.1).length + 1 ≤
          6 * Sq q + Chq q := by
        dsimp only [Chq, stage2ChCost]
        have hbase : (natEnc (if decide (q.1.1.1.1.1 ≤ q.1.1.2.2 + q.2.1 % q.1.1.1.1.1) then
              q.1.1.2.2 + q.2.1 % q.1.1.1.1.1 - q.1.1.1.1.1 else q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)).length +
              (natEnc q.1.1.1.2.2).length + (natEnc q.1.1.2.1.1).length + 1 ≤
            (natEnc q.1.1.1.1.1).length + (natEnc q.1.1.1.2.2).length + (natEnc q.1.1.2.1.1).length + 2 := by omega
        have h1 := Nat.mul_le_mul_left ((natEnc q.1.1.2.1.2).length + 1) (Nat.pow_le_pow_left hbase 2)
        omega
      have hSq_def' : (pairBitEnc stage2VStEnc natFxEnc q).length = Sq q - 1 := by dsimp only [Sq]; omega
      simp only [hSq_def']; omega)
    (fun q hq => by
      have hP := hParts_fn q; have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hW1_pos : 0 < q.1.1.1.1.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
      have hβ_lt : q.2.1 % q.1.1.1.1.1 < q.1.1.1.1.1 := Nat.mod_lt _ hW1_pos
      have hw_l : (natEnc (if decide (q.1.1.1.1.1 ≤ q.1.1.2.2 + q.2.1 % q.1.1.1.1.1) then
          q.1.1.2.2 + q.2.1 % q.1.1.1.1.1 - q.1.1.1.1.1 else q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)).length ≤ (natEnc q.1.1.1.1.1).length := by
        apply natEnc_length_mono; apply le_of_lt
        split_ifs with hc <;> simp only [decide_eq_true_eq] at hc <;> omega
      have hSq_def' : (pairBitEnc stage2VStEnc natFxEnc q).length = Sq q - 1 := by dsimp only [Sq]; omega
      simp only [hSq_def']; omega)
    (fun q _ => by omega) hPhi_raw
  have hCarry_on := hasTSOOn_mono (P' := Pα) (T' := fun q => Sq q ^ 2) (S' := Sq) (O' := Sq) 400 (fun _ _ => trivial)
    (fun q _ => by
      obtain ⟨hs1, hs2, hs3, _, hs4, hs5, hs6, _, _, hs9, hs10, _, _, _, _, hs11, _⟩ := hSub_le q
      have hsq := hSq_sq q; have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_div_le _ _) hs11
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      have hSl : (natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)).length ≤ 2 * Sq q + 1 := by
        have := natEnc_length_add_le q.1.1.2.2 (q.2.1 % q.1.1.1.1.1); omega
      have hdm : ((natEnc q.2.1).length + (natEnc q.1.1.1.1.1).length + 1) ^ 2 ≤ 9 * Sq q ^ 2 := by
        calc _ ≤ (3 * Sq q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 9 * Sq q ^ 2 := by ring
      have hp1 := pairBitEnc_length natEnc natEnc (q.2.1, q.1.1.1.1.1)
      have hp2 := pairBitEnc_length natEnc natEnc (q.1.1.2.2, q.2.1 % q.1.1.1.1.1)
      have hp3 := pairBitEnc_length natEnc natEnc (q.1.1.1.1.1, q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)
      have hp5 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.2.1 % q.1.1.1.1.1)
      dsimp only at hp1 hp2 hp3 hp5 ⊢
      have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl
      omega)
    (fun q _ => by
      obtain ⟨hs1, hs2, hs3, _, hs4, hs5, hs6, _, _, hs9, hs10, _, _, _, _, hs11, _⟩ := hSub_le q
      have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_div_le _ _) hs11
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      have hSl : (natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)).length ≤ 2 * Sq q + 1 := by
        have := natEnc_length_add_le q.1.1.2.2 (q.2.1 % q.1.1.1.1.1); omega
      have hp1 := pairBitEnc_length natEnc natEnc (q.2.1, q.1.1.1.1.1)
      have hp2 := pairBitEnc_length natEnc natEnc (q.1.1.2.2, q.2.1 % q.1.1.1.1.1)
      have hp3 := pairBitEnc_length natEnc natEnc (q.1.1.1.1.1, q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)
      have hp5 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.2.1 % q.1.1.1.1.1)
      dsimp only at hp1 hp2 hp3 hp5 ⊢
      have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl
      omega)
    (fun q _ => by
      obtain ⟨_, _, _, _, _, _, _, _, _, hs9, hs10, _, _, _, _, hs11, _⟩ := hSub_le q
      have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      have hSl : (natEnc (q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)).length ≤ 2 * Sq q + 1 := by
        have := natEnc_length_add_le q.1.1.2.2 (q.2.1 % q.1.1.1.1.1); omega
      have hp3 := pairBitEnc_length natEnc natEnc (q.1.1.1.1.1, q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)
      dsimp only at hp3 ⊢; omega) hCarry
  have hZ_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := fun _ => 5) 20 (fun _ _ => trivial)
    (fun q _ => by have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; rw [hZ_l]; omega)
    (fun q _ => by have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; rw [hZ_l]; omega)
    (fun _ _ => by rw [hZ_l]; omega)
    (hasTSO_const (pairBitEnc stage2VStEnc natFxEnc) fxComplexEnc (0, 0))
  have hVal_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := Sq) 40 (fun _ _ => trivial)
    (fun q _ => by obtain ⟨_, hs2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs12⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨_, hs2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs12⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨_, hs2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; omega) hVal
  have hD0 := hasTSOOn_mono (P' := Pα) (T' := fun q => Sq q ^ 2 + Chq q) (S' := Sq) (O' := Sq) 40 (fun _ h => h)
    (fun q _ => by have := hSq_sq q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; split_ifs <;> omega)
    (fun q _ => by have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; split_ifs <;> omega)
    (fun q _ => by have : 1 ≤ Sq q := Nat.succ_pos _; split_ifs <;> omega)
    (hasTSOOn_cond_true hPhi (hasTSOOn_cond_true hCarry_on hZ_on hVal_on) hZ_on)
  have hD1 := hasTSOOn_mono (P' := Pα) (T' := fun q => Sq q ^ 2 + Chq q) (S' := Sq) (O' := Sq) 40 (fun _ h => h)
    (fun q _ => by have := hSq_sq q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; split_ifs <;> omega)
    (fun q _ => by have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; split_ifs <;> omega)
    (fun q _ => by have : 1 ≤ Sq q := Nat.succ_pos _; split_ifs <;> omega)
    (hasTSOOn_cond_true hPhi (hasTSOOn_cond_true hCarry_on hVal_on hZ_on) hZ_on)
  have hEqJ_on := hasTSOOn_mono (P' := Pα) (T' := fun q => Sq q ^ 2) (S' := Sq) (O' := Sq) 200 (fun _ _ => trivial)
    (fun q _ => by
      obtain ⟨hs1, hs2, hs3, hs3b, hs4, _, hs6, _, _, hs9, _, hcj, _, _, _, hs11, _⟩ := hSub_le q
      have hsq := hSq_sq q; have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_div_le _ _) hs11
      have hdm : ((natEnc q.2.1).length + (natEnc q.1.1.1.1.1).length + 1) ^ 2 ≤ 9 * Sq q ^ 2 := by
        calc _ ≤ (3 * Sq q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 9 * Sq q ^ 2 := by ring
      have hp1 := pairBitEnc_length natEnc natEnc (q.2.1, q.1.1.1.1.1)
      have hp5 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.2.1 % q.1.1.1.1.1)
      have hp6 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.1.2.1)
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      dsimp only at hp1 hp5 hp6 ⊢
      have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl
      omega)
    (fun q _ => by
      obtain ⟨hs1, hs2, hs3, hs3b, hs4, _, hs6, _, _, hs9, _, hcj, _, _, _, hs11, _⟩ := hSub_le q
      have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_div_le _ _) hs11
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      have hp1 := pairBitEnc_length natEnc natEnc (q.2.1, q.1.1.1.1.1)
      have hp5 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.2.1 % q.1.1.1.1.1)
      have hp6 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.1.2.1)
      dsimp only at hp1 hp5 hp6 ⊢
      have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl
      omega)
    (fun q _ => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcj, _, _, _, hs11, _⟩ := hSub_le q
      have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_div_le _ _) hs11
      have hp6 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.1.2.1)
      dsimp only at hp6 ⊢; omega)
    (hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hJ hCurJ) hasTSO_tmNatEq)
  have hCtx_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := Sq) 40 (fun _ _ => trivial)
    (fun q _ => by obtain ⟨hs1, _, hs3, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨hs1, _, hs3, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨hs1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; omega) hCtx
  have hCurJ_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := Sq) 40 (fun _ _ => trivial)
    (fun q _ => by obtain ⟨hs1, _, _, hs3b, _, _, _, _, _, _, _, hcj, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨hs1, _, _, hs3b, _, _, _, _, _, _, _, hcj, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨_, _, _, hs3b, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; omega) hCurJ
  have hAcc0_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := Sq) 40 (fun _ _ => trivial)
    (fun q _ => by obtain ⟨hs1, _, _, hs3b, _, _, _, _, _, _, _, _, hacc, ha0, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨hs1, _, _, hs3b, _, _, _, _, _, _, _, _, hacc, ha0, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hacc, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; omega) hAcc0
  have hAcc1_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := Sq) 40 (fun _ _ => trivial)
    (fun q _ => by obtain ⟨hs1, _, _, hs3b, _, _, _, _, _, _, _, _, hacc, _, ha1, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨hs1, _, _, hs3b, _, _, _, _, _, _, _, _, hacc, _, ha1, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hacc, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; omega) hAcc1
  have hJ_on := hasTSOOn_mono (P' := Pα) (T' := fun q => Sq q ^ 2) (S' := Sq) (O' := Sq) 200 (fun _ _ => trivial)
    (fun q _ => by
      obtain ⟨hs1, hs2, hs3, _, hs4, _, hs6, _, _, hs9, _, _, _, _, _, hs11, _⟩ := hSub_le q
      have hsq := hSq_sq q; have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_div_le _ _) hs11
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      have hdm : ((natEnc q.2.1).length + (natEnc q.1.1.1.1.1).length + 1) ^ 2 ≤ 9 * Sq q ^ 2 := by
        calc _ ≤ (3 * Sq q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 9 * Sq q ^ 2 := by ring
      have hp1 := pairBitEnc_length natEnc natEnc (q.2.1, q.1.1.1.1.1)
      have hp5 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.2.1 % q.1.1.1.1.1)
      dsimp only at hp1 hp5 ⊢
      have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl
      omega)
    (fun q _ => by
      obtain ⟨hs1, hs2, hs3, _, hs4, _, hs6, _, _, hs9, _, _, _, _, _, hs11, _⟩ := hSub_le q
      have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_div_le _ _) hs11
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      have hp1 := pairBitEnc_length natEnc natEnc (q.2.1, q.1.1.1.1.1)
      have hp5 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.2.1 % q.1.1.1.1.1)
      dsimp only at hp1 hp5 ⊢
      have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl
      omega)
    (fun q _ => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs11, _⟩ := hSub_le q
      have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _
      have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_div_le _ _) hs11
      have hB : (natEnc (q.2.1 % q.1.1.1.1.1)).length ≤ Sq q := le_trans (natEnc_length_mono (Nat.mod_le _ _)) hs11
      have hp5 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.2.1 % q.1.1.1.1.1)
      dsimp only at hp5 ⊢; omega) hJ
  have hAdd0 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hAcc0_on hD0) hasTSO_tmFxAdd
  have hAdd1 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hAcc1_on hD1) hasTSO_tmFxAdd
  have hNil_l : (listBitEnc fxPairEnc []).length = 0 := rfl
  have hNil_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := fun _ => 1) 20 (fun _ _ => trivial)
    (fun q _ => by have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; rw [hNil_l]; omega)
    (fun q _ => by have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; rw [hNil_l]; omega)
    (fun _ _ => by rw [hNil_l]; omega)
    (hasTSO_const (pairBitEnc stage2VStEnc natFxEnc) (listBitEnc fxPairEnc) [])
  have hSame := hasTSOOn_pair hNil_on (hasTSOOn_pair hCtx_on (hasTSOOn_pair hCurJ_on (hasTSOOn_pair hAdd0 hAdd1)))
  have hGap1 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hJ_on hCurJ_on) hasTSO_tmNatSub
  have h1_l : (natEnc 1).length = 1 := by simp [natEnc_length]
  have h1_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := fun _ => 1) 20 (fun _ _ => trivial)
    (fun q _ => by have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; rw [h1_l]; omega)
    (fun q _ => by have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; rw [h1_l]; omega)
    (fun _ _ => by rw [h1_l]; omega)
    (hasTSO_const (pairBitEnc stage2VStEnc natFxEnc) natEnc 1)
  have hGap := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hGap1 h1_on) hasTSO_tmNatSub
  have hZZ_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := fun _ => 17) 20 (fun _ _ => trivial)
    (fun q _ => by have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; rw [hZZ_l]; omega)
    (fun q _ => by have hSq_pos : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; rw [hZZ_l]; omega)
    (fun _ _ => by rw [hZZ_l]; omega)
    (hasTSO_const (pairBitEnc stage2VStEnc natFxEnc) fxPairEnc ((0, 0), (0, 0)))
  have hRep := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hGap hZZ_on) (hasTSO_tmReplicate fxPairEnc)
  have hAcc_on := hasTSOOn_mono (P' := Pα) (T' := Sq) (S' := Sq) (O' := Sq) 40 (fun _ _ => trivial)
    (fun q _ => by obtain ⟨hs1, _, _, hs3b, _, _, _, _, _, _, _, _, hacc, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨hs1, _, _, hs3b, _, _, _, _, _, _, _, _, hacc, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; have hSq_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = Sq q := rfl; omega)
    (fun q _ => by obtain ⟨_, _, _, hs3b, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hSub_le q; have : 1 ≤ Sq q := Nat.succ_pos _; omega) hAcc
  have hSingAcc := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hAcc_on hNil_on) (hasTSO_tmListCons fxPairEnc)
  have hEmit := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hRep hSingAcc) (hasTSO_tmListAppend fxPairEnc)
  have hNew := hasTSOOn_pair hEmit (hasTSOOn_pair hCtx_on (hasTSOOn_pair hJ_on (hasTSOOn_pair hD0 hD1)))
  have hAll := hasTSOOn_cond_true hEqJ_on hSame hNew
  refine hasTSOOn_congr _ (fun q => by dsimp only [stage2BuildVStep]; by_cases h : q.2.1 / q.1.1.1.1.1 = q.1.2.1 <;> simp [h])
    (hasTSOOn_mono 2000 (fun _ h => h) ?_ ?_ ?_ hAll) <;>
  · intro q hq
    set S := Sq q
    have hS_pos : 1 ≤ S := Nat.succ_pos _
    have hS_sq : S ≤ S ^ 2 := hSq_sq q
    have hS_def : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = S := rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcj, hacc, ha0, ha1, hs11, hval⟩ := hSub_le q
    have hJl : (natEnc (q.2.1 / q.1.1.1.1.1)).length ≤ S := le_trans (natEnc_length_div_le _ _) hs11
    have hgap1_l : (natEnc (q.2.1 / q.1.1.1.1.1 - q.1.2.1)).length ≤ S := le_trans (natEnc_length_sub_le _ _) hJl
    have hgap_l : (natEnc (q.2.1 / q.1.1.1.1.1 - q.1.2.1 - 1)).length ≤ S := le_trans (natEnc_length_sub_le _ _) hgap1_l
    have hd_l : ∀ b c : Bool, (fxComplexEnc (if b then if c then (0, 0) else q.2.2 else (0, 0))).length ≤ S + 5 ∧
        (fxComplexEnc (if b then if c then q.2.2 else (0, 0) else (0, 0))).length ≤ S + 5 := fun b c => by
      split_ifs <;> simp [hZ_l] <;> omega
    have hrep_len : ∀ g : ℕ, (listBitEnc fxPairEnc (List.replicate g ((0, 0), (0, 0)))).length ≤ g * 36 := fun g => by
      have h1 := listBitEnc_length_le_uniform fxPairEnc 17 (List.replicate g ((0, 0), (0, 0)))
        (fun z hz => by rw [List.eq_of_mem_replicate hz, hZZ_l])
      rw [List.length_replicate] at h1; exact h1
    have hsing_len : (listBitEnc fxPairEnc [q.1.2.2]).length ≤ 2 * S + 2 := by
      simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      dsimp only [fxPairEnc]; omega
    dsimp only [stage2BuildVStep, Chq]
    have hSq_eq' : (pairBitEnc stage2VStEnc natFxEnc q).length + 1 = S := rfl
    simp only [hSq_eq']
    let bPhi := channelPhi q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2.1.1 q.1.1.2.1.2
      (if decide (q.1.1.1.1.1 ≤ q.1.1.2.2 + q.2.1 % q.1.1.1.1.1) then q.1.1.2.2 + q.2.1 % q.1.1.1.1.1 - q.1.1.1.1.1 else q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)
    let bCar := decide (q.1.1.1.1.1 ≤ q.1.1.2.2 + q.2.1 % q.1.1.1.1.1)
    by_cases heq : q.2.1 / q.1.1.1.1.1 = q.1.2.1
    · simp only [heq, decide_true, ↓reduceIte, List.length_nil, zero_add, one_mul]
      have hd01 := hd_l bPhi bCar
      have hp_a0 := pairBitEnc_length fxComplexEnc fxComplexEnc (q.1.2.2.1, if bPhi then if bCar then (0, 0) else q.2.2 else (0, 0))
      have hp_a1 := pairBitEnc_length fxComplexEnc fxComplexEnc (q.1.2.2.2, if bPhi then if bCar then q.2.2 else (0, 0) else (0, 0))
      dsimp only [bPhi, bCar] at hd01 hp_a0 hp_a1
      omega
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_replicate, List.length_singleton, hZZ_l]
      set g := q.2.1 / q.1.1.1.1.1 - q.1.2.1 - 1
      have hrl := hrep_len g
      have hp_g1 := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1, q.1.2.1)
      have hp_g := pairBitEnc_length natEnc natEnc (q.2.1 / q.1.1.1.1.1 - q.1.2.1, 1)
      have hp_sn : (pairBitEnc fxPairEnc (listBitEnc fxPairEnc) (q.1.2.2, [])).length ≤ 2 * S + 2 := by
        have hp := pairBitEnc_length fxPairEnc (listBitEnc fxPairEnc) (q.1.2.2, [])
        have h1 : (fxPairEnc q.1.2.2).length ≤ S := hacc
        have h2 : (listBitEnc fxPairEnc []).length = 0 := rfl
        dsimp only at hp; omega
      have hp_em := pairBitEnc_length (listBitEnc fxPairEnc) (listBitEnc fxPairEnc) (List.replicate g ((0, 0), (0, 0)), [q.1.2.2])
      dsimp only at hp_g1 hp_g hp_em
      rw [h1_l] at hp_g
      have hmul1 : (g + 1) * ((natEnc g).length + 17 + 1) ≤ 25 * ((g + 1 + 1) * S) := by
        calc _ ≤ (g + 1 + 1) * (25 * S) := Nat.mul_le_mul (by omega) (by omega)
          _ = 25 * ((g + 1 + 1) * S) := by ring
      have hmul2 : S ≤ (g + 1 + 1) * S := Nat.le_mul_of_pos_left S (by omega)
      have hmul3 : g * 36 ≤ 36 * ((g + 1 + 1) * S) := by
        calc g * 36 ≤ (g + 1 + 1) * (36 * S) := Nat.mul_le_mul (by omega) (by omega)
          _ = 36 * ((g + 1 + 1) * S) := by ring
      have hmul4 : (g + 1) * (2 * 17 + 2) ≤ 36 * ((g + 1 + 1) * S) := by
        calc _ ≤ (g + 1 + 1) * (36 * S) := Nat.mul_le_mul (by omega) (by omega)
          _ = 36 * ((g + 1 + 1) * S) := by ring
      have hmul5 : g * (2 * 17 + 2) ≤ 36 * ((g + 1 + 1) * S) := by
        calc _ ≤ (g + 1 + 1) * (36 * S) := Nat.mul_le_mul (by omega) (by omega)
          _ = 36 * ((g + 1 + 1) * S) := by ring
      omega

attribute [irreducible] tmStage2BuildVStep

/-- `tmStage2BuildV01`: single-pass `TM2Spec` builder of `(V_{α, t, 0}, V_{α, t, 1})`. -/
noncomputable def tmStage2BuildV01 :
    TM2Spec (pairBitEnc stage2VCtxEnc (listBitEnc natFxEnc))
      (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
      (fun p => stage2BuildV01 p.1 p.2) :=
  let mCtx := TM2Spec.fst stage2VCtxEnc (listBitEnc natFxEnc)
  let mPs := TM2Spec.snd stage2VCtxEnc (listBitEnc natFxEnc)
  let mQ := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mCtx
    (TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc natEnc)))
    (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mInitSt := TM2Spec.pair mCtx
    (TM2Spec.const (pairBitEnc stage2VCtxEnc (listBitEnc natFxEnc)) (pairBitEnc natEnc fxPairEnc) (0, ((0, 0), (0, 0))))
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mPs) (tmListScanStream tmStage2BuildVStep)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst stage2VStEnc (listBitEnc fxPairEnc))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd stage2VStEnc (listBitEnc fxPairEnc))
  let mCurAcc := TM2Spec.comp mSt (TM2Spec.snd stage2VCtxEnc (pairBitEnc natEnc fxPairEnc))
  let mCurJ := TM2Spec.comp mCurAcc (TM2Spec.fst natEnc fxPairEnc)
  let mAcc := TM2Spec.comp mCurAcc (TM2Spec.snd natEnc fxPairEnc)
  let mQm1 := TM2Spec.comp (TM2Spec.pair mQ (TM2Spec.const _ natEnc 1)) tmNatSub
  let mTailLen := TM2Spec.comp (TM2Spec.pair mQm1 mCurJ) tmNatSub
  let mZZ := TM2Spec.const (pairBitEnc stage2VCtxEnc (listBitEnc natFxEnc)) fxPairEnc ((0, 0), (0, 0))
  let mTail := TM2Spec.comp (TM2Spec.pair mTailLen mZZ) (tmReplicate fxPairEnc)
  let mCons := TM2Spec.comp (TM2Spec.pair mAcc mOut) (tmListCons fxPairEnc)
  let mAllPairs := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mTail mCons) (tmListAppend fxPairEnc))
    (tmListReverse fxPairEnc)
  let mV0 := TM2Spec.comp mAllPairs (tmListMap fxPairEnc fxComplexEnc Prod.fst (TM2Spec.fst fxComplexEnc fxComplexEnc))
  let mV1 := TM2Spec.comp mAllPairs (tmListMap fxPairEnc fxComplexEnc Prod.snd (TM2Spec.snd fxComplexEnc fxComplexEnc))
  tmSpecCongr (TM2Spec.pair mV0 mV1) (fun _ => rfl)

private lemma fxComplexEnc_length_of_natAbs_le {z : FxComplex} {M : ℕ}
    (h1 : z.1.natAbs ≤ M) (h2 : z.2.natAbs ≤ M) :
    (fxComplexEnc z).length ≤ 3 * (natEnc M).length + 8 := by
  dsimp only [fxComplexEnc]
  rw [pairBitEnc_length]
  have ha : (intBitEnc z.1).length ≤ (natEnc M).length + 1 := by
    rw [intBitEnc_length]; have := natEnc_length_mono h1; omega
  have hb : (intBitEnc z.2).length ≤ (natEnc M).length + 1 := by
    rw [intBitEnc_length]; have := natEnc_length_mono h2; omega
  omega

private lemma stage2VStEnc_length (ctx : Stage2VCtx) (j : ℕ) (acc : FxComplex × FxComplex) :
    (stage2VStEnc (ctx, (j, acc))).length =
      2 * (stage2VCtxEnc ctx).length + (2 * (natEnc j).length + (fxPairEnc acc).length + 2) + 2 := by
  dsimp only [stage2VStEnc]
  rw [pairBitEnc_length stage2VCtxEnc (pairBitEnc natEnc fxPairEnc) (ctx, (j, acc)),
      pairBitEnc_length natEnc fxPairEnc (j, acc)]
  dsimp only
  omega

set_option maxHeartbeats 600000 in
lemma tmStage2BuildV01_bounds :
    ∃ C : ℕ, ∀ (W1 Q B1 R2 P_f2 t α : ℕ) (vPairs : List (ℕ × FxComplex)) (A W : ℕ),
      1 ≤ W1 → 1 ≤ Q → α < W1 →
      (stage2VCtxEnc (((W1, Q), (B1, R2)), ((P_f2, t), α))).length + 20 ≤ W →
      3 * (natEnc (W1 * A)).length + 20 ≤ W →
      (vPairs.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ vPairs, p.1 < Q * W1 ∧ (natEnc p.1).length ≤ W ∧ p.2.1.natAbs ≤ A ∧ p.2.2.natAbs ≤ A) →
      let ctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), α))
      let res := stage2BuildV01 ctx vPairs
      tmStage2BuildV01.timeOf (ctx, vPairs) ≤
        C * ((vPairs.length + 1) * (W ^ 2 + stage2ChCost W1 R2 P_f2 t) + Q * W) ∧
      tmStage2BuildV01.spaceOf (ctx, vPairs) ≤ C * ((vPairs.length + Q + 1) * W) ∧
      res.1.length = Q ∧ res.2.length = Q ∧
      (∀ z ∈ res.1, z.1.natAbs ≤ W1 * A ∧ z.2.natAbs ≤ W1 * A ∧ (fxComplexEnc z).length ≤ W) ∧
      (∀ z ∈ res.2, z.1.natAbs ≤ W1 * A ∧ z.2.natAbs ≤ W1 * A ∧ (fxComplexEnc z).length ≤ W) := by
  obtain ⟨Cs, hCs⟩ := hasTSOOn_tmStage2BuildVStep
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxPairEnc
  have hZ_l : (fxComplexEnc (0, 0)).length = 5 := by dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl
  have hZZ_l : (fxPairEnc ((0, 0), (0, 0))).length = 17 := by dsimp only [fxPairEnc]; rw [pairBitEnc_length, hZ_l]
  -- Scan invariant tracking `nextBeta` so `acc0.natAbs, acc1.natAbs ≤ nextBeta * A ≤ W1 * A`!
  have hscan : ∀ (ys : List (ℕ × FxComplex)) (W1 Q B1 R2 Pf2 t α curJ nextBeta A W : ℕ)
      (acc : FxComplex × FxComplex),
      let ctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((Pf2, t), α))
      1 ≤ W1 → 1 ≤ Q → α < W1 → curJ < Q → nextBeta ≤ W1 →
      (stage2VCtxEnc ctx).length + 20 ≤ W →
      3 * (natEnc (W1 * A)).length + 20 ≤ W →
      (natEnc curJ).length ≤ W →
      acc.1.1.natAbs ≤ nextBeta * A → acc.1.2.natAbs ≤ nextBeta * A →
      acc.2.1.natAbs ≤ nextBeta * A → acc.2.2.natAbs ≤ nextBeta * A →
      (ys.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ ys, p.1 < Q * W1 ∧ curJ ≤ p.1 / W1 ∧ (p.1 / W1 = curJ → nextBeta ≤ p.1 % W1) ∧
        (natEnc p.1).length ≤ W ∧ p.2.1.natAbs ≤ A ∧ p.2.2.natAbs ≤ A) →
      let res := PrimeCounting.listScanRev stage2BuildVStep (ctx, (curJ, acc)) ys
      res.1.1 = ctx ∧ res.1.2.1 < Q ∧ res.2.length + curJ = res.1.2.1 ∧
      (∀ ab ∈ res.2, ab.1.1.natAbs ≤ W1 * A ∧ ab.1.2.natAbs ≤ W1 * A ∧
        ab.2.1.natAbs ≤ W1 * A ∧ ab.2.2.natAbs ≤ W1 * A) ∧
      res.1.2.2.1.1.natAbs ≤ W1 * A ∧ res.1.2.2.1.2.natAbs ≤ W1 * A ∧
      res.1.2.2.2.1.natAbs ≤ W1 * A ∧ res.1.2.2.2.2.natAbs ≤ W1 * A ∧
      PrimeCounting.listScanTime stage2VStEnc natFxEnc fxPairEnc stage2BuildVStep tmStage2BuildVStep.timeOf
        (ctx, (curJ, acc)) ys ≤ (20000 * Cs + 5000) * (ys.length * (W ^ 2 + stage2ChCost W1 R2 Pf2 t) + res.2.length * W) ∧
      PrimeCounting.listScanSpace stage2VStEnc natFxEnc fxPairEnc stage2BuildVStep tmStage2BuildVStep.spaceOf
        (ctx, (curJ, acc)) ys ≤ (500 * Cs + 2000) * ((res.2.length + 1) * W) := by
    intro ys; induction ys with
    | nil =>
      intro W1 Q B1 R2 Pf2 t α curJ nextBeta A W acc ctx hW1 hQ hα hcur hnb hctxW hMW hcurL
        ha01 ha02 ha11 ha12 _ _
      have hnbA : nextBeta * A ≤ W1 * A := Nat.mul_le_mul_right A hnb
      have ha0_l : (fxComplexEnc acc.1).length ≤ W :=
        le_trans (fxComplexEnc_length_of_natAbs_le (le_trans ha01 hnbA) (le_trans ha02 hnbA)) (by omega)
      have ha1_l : (fxComplexEnc acc.2).length ≤ W :=
        le_trans (fxComplexEnc_length_of_natAbs_le (le_trans ha11 hnbA) (le_trans ha12 hnbA)) (by omega)
      have hst_l : (stage2VStEnc (ctx, (curJ, acc))).length ≤ 14 * W := by
        rw [stage2VStEnc_length]
        have hf : (fxPairEnc acc).length ≤ 3 * W + 2 := by
          dsimp only [fxPairEnc]; rw [pairBitEnc_length]; omega
        omega
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_nil,
        zero_mul, add_zero, zero_add, Nat.zero_le, List.not_mem_nil, false_implies, implies_true, true_and]
      have h2000 : 2000 * W ≤ (500 * Cs + 2000) * (1 * W) := by rw [one_mul]; exact Nat.mul_le_mul_right W (by omega)
      exact ⟨hcur, le_trans ha01 hnbA, le_trans ha02 hnbA, le_trans ha11 hnbA, le_trans ha12 hnbA, by omega⟩
    | cons y rest ih =>
      intro W1 Q B1 R2 Pf2 t α curJ nextBeta A W acc ctx hW1 hQ hα hcur hnb hctxW hMW hcurL
        ha01 ha02 ha11 ha12 hpw hys
      rcases y with ⟨vTag, val⟩
      simp only [List.map_cons] at hpw
      obtain ⟨hv_lt, hpw_r⟩ := List.pairwise_cons.mp hpw
      obtain ⟨hv_rg, hv_ge, hv_nb, hv_l, hv1, hv2⟩ := hys (vTag, val) (List.mem_cons_self ..)
      have hW_pos : 1 ≤ W := by omega
      have hW_sq : W ≤ W ^ 2 := by
        calc W = W * 1 := (Nat.mul_one W).symm
          _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
          _ = W ^ 2 := (sq W).symm
      set j := vTag / W1
      set β := vTag % W1
      have hj_lt : j < Q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv_rg)
      have hβ_lt : β < W1 := Nat.mod_lt vTag hW1
      have hj_l : (natEnc j).length ≤ W := le_trans (natEnc_length_div_le vTag W1) hv_l
      have hnbA : nextBeta * A ≤ W1 * A := Nat.mul_le_mul_right A hnb
      have hA_le : A ≤ W1 * A := Nat.le_mul_of_pos_left A hW1
      have hval_l : (fxComplexEnc val).length ≤ W :=
        le_trans (fxComplexEnc_length_of_natAbs_le (le_trans hv1 hA_le) (le_trans hv2 hA_le)) (by omega)
      have ha0_l : (fxComplexEnc acc.1).length ≤ W :=
        le_trans (fxComplexEnc_length_of_natAbs_le (le_trans ha01 hnbA) (le_trans ha02 hnbA)) (by omega)
      have ha1_l : (fxComplexEnc acc.2).length ≤ W :=
        le_trans (fxComplexEnc_length_of_natAbs_le (le_trans ha11 hnbA) (le_trans ha12 hnbA)) (by omega)
      have hst_l : (stage2VStEnc (ctx, (curJ, acc))).length ≤ 14 * W := by
        rw [stage2VStEnc_length]
        have hf : (fxPairEnc acc).length ≤ 3 * W + 2 := by
          dsimp only [fxPairEnc]; rw [pairBitEnc_length]; omega
        omega
      have hy_l : (natFxEnc (vTag, val)).length ≤ 5 * W := by
        dsimp only [natFxEnc]; rw [pairBitEnc_length]; dsimp only at hv_l ⊢; omega
      have hin_l : (pairBitEnc stage2VStEnc natFxEnc ((ctx, (curJ, acc)), (vTag, val))).length + 1 ≤ 40 * W := by
        have hpe := pairBitEnc_length stage2VStEnc natFxEnc ((ctx, (curJ, acc)), (vTag, val))
        dsimp only at hpe; omega
      set stepRes := stage2BuildVStep ((ctx, (curJ, acc)), (vTag, val))
      set L0 := stepRes.1.length
      set ch := stage2ChCost W1 R2 Pf2 t
      have hstep_b := hCs ((ctx, (curJ, acc)), (vTag, val)) hα
      dsimp only at hstep_b
      have hch_def : stage2ChCost ctx.1.1.1 ctx.1.2.2 ctx.2.1.1 ctx.2.1.2 = ch := rfl
      have hL0_def : (stage2BuildVStep ((ctx, (curJ, acc)), (vTag, val))).1.length = L0 := rfl
      rw [hL0_def, hch_def] at hstep_b
      have hstep_t : tmStage2BuildVStep.timeOf ((ctx, (curJ, acc)), (vTag, val)) ≤
          1600 * (Cs * (W ^ 2 + ch)) + 40 * (Cs * ((L0 + 1) * W)) := by
        have h1 : ((pairBitEnc stage2VStEnc natFxEnc ((ctx, (curJ, acc)), (vTag, val))).length + 1) ^ 2 ≤ 1600 * W ^ 2 := by
          calc _ ≤ (40 * W) ^ 2 := Nat.pow_le_pow_left hin_l 2
            _ = 1600 * W ^ 2 := by ring
        have h2 : (L0 + 1) * ((pairBitEnc stage2VStEnc natFxEnc ((ctx, (curJ, acc)), (vTag, val))).length + 1) ≤
            40 * ((L0 + 1) * W) := by
          calc _ ≤ (L0 + 1) * (40 * W) := Nat.mul_le_mul_left _ hin_l
            _ = 40 * ((L0 + 1) * W) := by ring
        calc _ ≤ Cs * (1600 * (W ^ 2 + ch) + 40 * ((L0 + 1) * W)) := le_trans hstep_b.1 (Nat.mul_le_mul_left Cs (by omega))
          _ = 1600 * (Cs * (W ^ 2 + ch)) + 40 * (Cs * ((L0 + 1) * W)) := by ring
      have hstep_s : tmStage2BuildVStep.spaceOf ((ctx, (curJ, acc)), (vTag, val)) ≤ 40 * (Cs * ((L0 + 1) * W)) := by
        have h2 : (L0 + 1) * ((pairBitEnc stage2VStEnc natFxEnc ((ctx, (curJ, acc)), (vTag, val))).length + 1) ≤
            40 * ((L0 + 1) * W) := by
          calc _ ≤ (L0 + 1) * (40 * W) := Nat.mul_le_mul_left _ hin_l
            _ = 40 * ((L0 + 1) * W) := by ring
        calc _ ≤ Cs * (40 * ((L0 + 1) * W)) := le_trans hstep_b.2.1 (Nat.mul_le_mul_left Cs h2)
          _ = 40 * (Cs * ((L0 + 1) * W)) := by ring
      -- Next-state bounds (`curJ' = j`, `nextBeta' = β + 1 ≤ W1`)
      have hrest_hyp : ∀ p ∈ rest, p.1 < Q * W1 ∧ j ≤ p.1 / W1 ∧ (p.1 / W1 = j → β + 1 ≤ p.1 % W1) ∧
          (natEnc p.1).length ≤ W ∧ p.2.1.natAbs ≤ A ∧ p.2.2.natAbs ≤ A := by
        intro p hp
        obtain ⟨h1, _, _, h4, h5, h6⟩ := hys p (List.mem_cons_of_mem _ hp)
        have hlt_p : vTag < p.1 := hv_lt p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        refine ⟨h1, Nat.div_le_div_right (le_of_lt hlt_p), fun hdiv => ?_, h4, h5, h6⟩
        have hdm1 := Nat.div_add_mod vTag W1
        have hdm2 := Nat.div_add_mod p.1 W1
        have hdeq : vTag / W1 = p.1 / W1 := hdiv.symm
        rw [hdeq] at hdm1
        dsimp only [β]; omega
      -- Bound `d0, d1` natAbs `≤ A`
      set s := α + β; set isCarry := decide (W1 ≤ s); set w := if isCarry then s - W1 else s
      set b := channelPhi B1 R2 Pf2 t w
      set d0 : FxComplex := if b then (if isCarry then (0, 0) else val) else (0, 0)
      set d1 : FxComplex := if b then (if isCarry then val else (0, 0)) else (0, 0)
      have hd_bd : d0.1.natAbs ≤ A ∧ d0.2.natAbs ≤ A ∧ d1.1.natAbs ≤ A ∧ d1.2.natAbs ≤ A := by
        dsimp only [d0, d1]; split_ifs <;> simp [hv1, hv2]
      have hst'_acc_bd : stepRes.2.1 = ctx ∧ stepRes.2.2.1 = j ∧
          stepRes.2.2.2.1.1.natAbs ≤ (β + 1) * A ∧ stepRes.2.2.2.1.2.natAbs ≤ (β + 1) * A ∧
          stepRes.2.2.2.2.1.natAbs ≤ (β + 1) * A ∧ stepRes.2.2.2.2.2.natAbs ≤ (β + 1) * A := by
        dsimp only [stepRes, stage2BuildVStep]
        by_cases heq : j = curJ
        · have hnb_le_β : nextBeta ≤ β := hv_nb heq
          have hmul : nextBeta * A + A ≤ (β + 1) * A := by
            have : (nextBeta + 1) * A = nextBeta * A + A := by ring
            rw [← this]; exact Nat.mul_le_mul_right A (by omega)
          have hj' : vTag / ctx.1.1.1 = curJ := heq
          simp only [hj', ↓reduceIte, fxAdd]
          refine ⟨trivial, heq.symm,
            le_trans (Int.natAbs_add_le _ _) (by change acc.1.1.natAbs + d0.1.natAbs ≤ _; omega),
            le_trans (Int.natAbs_add_le _ _) (by change acc.1.2.natAbs + d0.2.natAbs ≤ _; omega),
            le_trans (Int.natAbs_add_le _ _) (by change acc.2.1.natAbs + d1.1.natAbs ≤ _; omega),
            le_trans (Int.natAbs_add_le _ _) (by change acc.2.2.natAbs + d1.2.natAbs ≤ _; omega)⟩
        · have h1A : A ≤ (β + 1) * A := Nat.le_mul_of_pos_left A (by omega)
          have hj' : vTag / ctx.1.1.1 ≠ curJ := heq
          simp only [hj', ↓reduceIte]
          exact ⟨trivial, rfl, le_trans hd_bd.1 h1A, le_trans hd_bd.2.1 h1A, le_trans hd_bd.2.2.1 h1A, le_trans hd_bd.2.2.2 h1A⟩
      have hL0_eq : L0 + curJ = j := by
        dsimp only [L0, stepRes, stage2BuildVStep]
        by_cases heq : j = curJ
        · simp [ctx, j, heq]
        · simp only [ctx, j, heq, ↓reduceIte, List.length_append, List.length_replicate, List.length_singleton]; omega
      have hstep_el : ∀ ab ∈ stepRes.1, ab.1.1.natAbs ≤ W1 * A ∧ ab.1.2.natAbs ≤ W1 * A ∧
          ab.2.1.natAbs ≤ W1 * A ∧ ab.2.2.natAbs ≤ W1 * A := by
        intro ab hab; dsimp only [stepRes, stage2BuildVStep] at hab
        by_cases heq : j = curJ
        · simp [ctx, j, heq] at hab
        · simp only [ctx, j, heq, ↓reduceIte, List.mem_append, List.mem_singleton] at hab
          rcases hab with h1 | rfl
          · rw [List.eq_of_mem_replicate h1]; simp
          · exact ⟨le_trans ha01 hnbA, le_trans ha02 hnbA, le_trans ha11 hnbA, le_trans ha12 hnbA⟩
      have hstep_out_l : (listBitEnc fxPairEnc stepRes.1).length ≤ 10 * (L0 * W) := by
        have h1 := listBitEnc_length_le_uniform fxPairEnc (4 * W) stepRes.1 (fun ab hab => by
          obtain ⟨a1, a2, b1, b2⟩ := hstep_el ab hab
          have hl1 := le_trans (fxComplexEnc_length_of_natAbs_le a1 a2) (by omega : 3 * (natEnc (W1 * A)).length + 8 ≤ W)
          have hl2 := le_trans (fxComplexEnc_length_of_natAbs_le b1 b2) (by omega : 3 * (natEnc (W1 * A)).length + 8 ≤ W)
          dsimp only [fxPairEnc]; rw [pairBitEnc_length]; omega)
        calc _ ≤ L0 * (2 * (4 * W) + 2) := h1
          _ ≤ L0 * (10 * W) := Nat.mul_le_mul_left L0 (by omega)
          _ = 10 * (L0 * W) := by ring
      have hst'_l : (stage2VStEnc stepRes.2).length ≤ 14 * W := by
        have hβ1A : (β + 1) * A ≤ W1 * A := Nat.mul_le_mul_right A (by omega)
        have hl1 := le_trans (fxComplexEnc_length_of_natAbs_le (le_trans hst'_acc_bd.2.2.1 hβ1A) (le_trans hst'_acc_bd.2.2.2.1 hβ1A)) (by omega : 3 * (natEnc (W1 * A)).length + 8 ≤ W)
        have hl2 := le_trans (fxComplexEnc_length_of_natAbs_le (le_trans hst'_acc_bd.2.2.2.2.1 hβ1A) (le_trans hst'_acc_bd.2.2.2.2.2 hβ1A)) (by omega : 3 * (natEnc (W1 * A)).length + 8 ≤ W)
        have hst_eq' : stepRes.2 = (ctx, (j, stepRes.2.2.2)) :=
          Prod.ext hst'_acc_bd.1 (Prod.ext hst'_acc_bd.2.1 rfl)
        rw [hst_eq', stage2VStEnc_length]
        have hf : (fxPairEnc stepRes.2.2.2).length ≤ 3 * W + 2 := by
          dsimp only [fxPairEnc]; rw [pairBitEnc_length]; omega
        omega
      have hih := ih W1 Q B1 R2 Pf2 t α j (β + 1) A W stepRes.2.2.2 hW1 hQ hα hj_lt (by omega) hctxW hMW hj_l
        hst'_acc_bd.2.2.1 hst'_acc_bd.2.2.2.1 hst'_acc_bd.2.2.2.2.1 hst'_acc_bd.2.2.2.2.2 hpw_r hrest_hyp
      have hst'_eq : stepRes.2 = (ctx, (j, stepRes.2.2.2)) := by
        apply Prod.ext
        · exact hst'_acc_bd.1
        · apply Prod.ext
          · exact hst'_acc_bd.2.1
          · rfl
      set restRes := PrimeCounting.listScanRev stage2BuildVStep (ctx, (j, stepRes.2.2.2)) rest
      have hL_tot : (restRes.2 ++ stepRes.1).length = restRes.2.length + L0 := List.length_append
      have hT_all : (20000 * Cs + 5000) * (((vTag, val) :: rest).length * (W ^ 2 + ch) + (restRes.2.length + L0) * W) =
          (20000 * Cs + 5000) * (rest.length * (W ^ 2 + ch) + restRes.2.length * W) +
            20000 * (Cs * (W ^ 2 + ch)) + 5000 * (W ^ 2 + ch) + 20000 * (Cs * (L0 * W)) + 5000 * (L0 * W) := by
        simp only [List.length_cons]; ring
      have hL0_exp : Cs * ((L0 + 1) * W) = Cs * (L0 * W) + Cs * W := by ring
      have hCsW_sq : Cs * W ≤ Cs * (W ^ 2 + ch) := Nat.mul_le_mul_left Cs (by omega)
      have hS_mon1 : (500 * Cs + 2000) * ((restRes.2.length + 1) * W) ≤
          (500 * Cs + 2000) * ((restRes.2.length + L0 + 1) * W) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W (by omega))
      have hS_mon2 : (L0 + 1) * W ≤ (restRes.2.length + L0 + 1) * W := Nat.mul_le_mul_right W (by omega)
      have hS_exp : (500 * Cs + 2000) * ((restRes.2.length + L0 + 1) * W) =
          500 * (Cs * ((restRes.2.length + L0 + 1) * W)) + 2000 * ((restRes.2.length + L0 + 1) * W) := by ring
      have hCs_mon : Cs * ((L0 + 1) * W) ≤ Cs * ((restRes.2.length + L0 + 1) * W) := Nat.mul_le_mul_left Cs hS_mon2
      have hW_mon : W ≤ (restRes.2.length + L0 + 1) * W := Nat.le_mul_of_pos_left W (by omega)
      have hL0W_mon : L0 * W ≤ (restRes.2.length + L0 + 1) * W := Nat.mul_le_mul_right W (by omega)
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace] at hih ⊢
      have hstep_eq_fold : stage2BuildVStep ((ctx, (curJ, acc)), (vTag, val)) = stepRes := rfl
      have hrr : PrimeCounting.listScanRev stage2BuildVStep (ctx, (j, stepRes.2.2.2)) rest = restRes := rfl
      rw [hstep_eq_fold, hst'_eq, hrr]
      refine ⟨hih.1, hih.2.1, by rw [hL_tot]; omega, fun ab hab => ?_,
        hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1, ?_, ?_⟩
      · rcases List.mem_append.mp hab with h1 | h2
        · exact hih.2.2.2.1 ab h1
        · exact hstep_el ab h2
      · rw [hst'_eq] at hst'_l
        have hih_t : PrimeCounting.listScanTime stage2VStEnc natFxEnc fxPairEnc stage2BuildVStep tmStage2BuildVStep.timeOf
            (ctx, (j, stepRes.2.2.2)) rest ≤ (20000 * Cs + 5000) * (rest.length * (W ^ 2 + ch) + restRes.2.length * W) :=
          hih.2.2.2.2.2.2.2.2.1
        change _ ≤ (20000 * Cs + 5000) * (((vTag, val) :: rest).length * (W ^ 2 + ch) + (restRes.2 ++ stepRes.1).length * W)
        rw [hL_tot, hT_all]; omega
      · rw [hst'_eq] at hst'_l
        have hih_s : PrimeCounting.listScanSpace stage2VStEnc natFxEnc fxPairEnc stage2BuildVStep tmStage2BuildVStep.spaceOf
            (ctx, (j, stepRes.2.2.2)) rest ≤ (500 * Cs + 2000) * ((restRes.2.length + 1) * W) :=
          hih.2.2.2.2.2.2.2.2.2
        change _ ≤ (500 * Cs + 2000) * (((restRes.2 ++ stepRes.1).length + 1) * W)
        rw [hL_tot]; omega
  refine ⟨10 ^ 10 * (Cs + Crep + 1), fun W1 Q B1 R2 Pf2 t α vPairs A W hW1 hQ hα hctxW hMW hpw hv => ?_⟩
  set ctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((Pf2, t), α))
  set N := vPairs.length
  set ch := stage2ChCost W1 R2 Pf2 t
  set BT := (N + 1) * (W ^ 2 + ch) + Q * W
  set BS := (N + Q + 1) * W
  have hW_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
      _ = W ^ 2 := (sq W).symm
  have hW_BS : W ≤ BS := Nat.le_mul_of_pos_left W (by omega)
  have hQW_BS : Q * W ≤ BS := Nat.mul_le_mul_right W (by omega)
  have hNW_BS : (N + 1) * W ≤ BS := Nat.mul_le_mul_right W (by omega)
  have hBS_BT : BS ≤ BT := by
    have h1 : (N + 1) * W ≤ (N + 1) * (W ^ 2 + ch) := Nat.mul_le_mul_left _ (by omega)
    have h2 : BS = (N + 1) * W + Q * W := by dsimp only [BS]; ring
    omega
  have h0_l : (natEnc 0).length = 0 := by simp [natEnc_length]
  have hs := hscan vPairs W1 Q B1 R2 Pf2 t α 0 0 A W ((0, 0), (0, 0)) hW1 hQ hα hQ (Nat.zero_le W1) hctxW hMW
    (by omega) (by simp) (by simp) (by simp) (by simp) hpw
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hv p hp
      exact ⟨h1, Nat.zero_le _, fun _ => Nat.zero_le _, h2, h3, h4⟩)
  set scanRes := PrimeCounting.listScanRev stage2BuildVStep (ctx, (0, ((0, 0), (0, 0)))) vPairs
  set allPairs := stage2BuildV01Pairs ctx vPairs
  have hcurJ_lt : scanRes.1.2.1 < Q := hs.2.1
  have hout_len : scanRes.2.length = scanRes.1.2.1 := by have := hs.2.2.1; omega
  have hall_len : allPairs.length = Q := by
    have hall_def : allPairs = (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)) ++ (scanRes.1.2.2 :: scanRes.2)).reverse := rfl
    rw [hall_def, List.length_reverse, List.length_append, List.length_replicate, List.length_cons, hout_len]; omega
  have hall_bd : ∀ ab ∈ allPairs, ab.1.1.natAbs ≤ W1 * A ∧ ab.1.2.natAbs ≤ W1 * A ∧
      ab.2.1.natAbs ≤ W1 * A ∧ ab.2.2.natAbs ≤ W1 * A := by
    intro ab hab
    have hall_def : allPairs = (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)) ++ (scanRes.1.2.2 :: scanRes.2)).reverse := rfl
    rw [hall_def] at hab
    rcases List.mem_append.mp (List.mem_reverse.mp hab) with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; simp
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩
      · exact hs.2.2.2.1 ab h3
  have hab_el_l : ∀ ab : FxComplex × FxComplex,
      ab.1.1.natAbs ≤ W1 * A → ab.1.2.natAbs ≤ W1 * A → ab.2.1.natAbs ≤ W1 * A → ab.2.2.natAbs ≤ W1 * A →
      (fxComplexEnc ab.1).length ≤ W ∧ (fxComplexEnc ab.2).length ≤ W ∧ (fxPairEnc ab).length ≤ 4 * W := by
    intro ab a1 a2 b1 b2
    have h1 := le_trans (fxComplexEnc_length_of_natAbs_le a1 a2) (by omega : 3 * (natEnc (W1 * A)).length + 8 ≤ W)
    have h2 := le_trans (fxComplexEnc_length_of_natAbs_le b1 b2) (by omega : 3 * (natEnc (W1 * A)).length + 8 ≤ W)
    exact ⟨h1, h2, by dsimp only [fxPairEnc]; rw [pairBitEnc_length]; omega⟩
  have hQ_l : (natEnc Q).length ≤ W := by
    have : (natEnc Q).length ≤ (stage2VCtxEnc ctx).length := by
      dsimp only [stage2VCtxEnc, ctx, nat2Enc]; simp only [pairBitEnc_length]; omega
    omega
  have hctx_l : (stage2VCtxEnc ctx).length ≤ W := by omega
  have hv_l : (listBitEnc natFxEnc vPairs).length ≤ 10 * BS := by
    have h1 := listBitEnc_length_le_uniform natFxEnc (4 * W) vPairs (fun p hp => by
      obtain ⟨_, h2, h3, h4⟩ := hv p hp
      have hA_le : A ≤ W1 * A := Nat.le_mul_of_pos_left A hW1
      have hfx := le_trans (fxComplexEnc_length_of_natAbs_le (le_trans h3 hA_le) (le_trans h4 hA_le)) (by omega : 3 * (natEnc (W1 * A)).length + 8 ≤ W)
      dsimp only [natFxEnc]; rw [pairBitEnc_length]; omega)
    calc _ ≤ N * (2 * (4 * W) + 2) := h1
      _ ≤ (N + Q + 1) * (10 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 10 * BS := by dsimp only [BS]; ring
  have hin_l : (pairBitEnc stage2VCtxEnc (listBitEnc natFxEnc) (ctx, vPairs)).length ≤ 14 * BS := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hcurJ_l : (natEnc scanRes.1.2.1).length ≤ W := le_trans (natEnc_length_mono (le_of_lt hcurJ_lt)) hQ_l
  have hacc_l : (fxPairEnc scanRes.1.2.2).length ≤ 4 * W :=
    (hab_el_l _ hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1).2.2
  have hst_l : (stage2VStEnc scanRes.1).length ≤ 14 * W := by
    have hst_eq' : scanRes.1 = (ctx, (scanRes.1.2.1, scanRes.1.2.2)) := Prod.ext hs.1 rfl
    rw [hst_eq', stage2VStEnc_length]; omega
  have hout_l : (listBitEnc fxPairEnc scanRes.2).length ≤ 10 * BS := by
    have h1 := listBitEnc_length_le_uniform fxPairEnc (4 * W) scanRes.2 (fun ab hab => by
      obtain ⟨a1, a2, b1, b2⟩ := hs.2.2.2.1 ab hab; exact (hab_el_l ab a1 a2 b1 b2).2.2)
    calc _ ≤ scanRes.2.length * (2 * (4 * W) + 2) := h1
      _ ≤ (N + Q + 1) * (10 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 10 * BS := by dsimp only [BS]; ring
  have hall_l : (listBitEnc fxPairEnc allPairs).length ≤ 10 * BS := by
    have h1 := listBitEnc_length_le_uniform fxPairEnc (4 * W) allPairs (fun ab hab => by
      obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab; exact (hab_el_l ab a1 a2 b1 b2).2.2)
    calc _ ≤ Q * (2 * (4 * W) + 2) := by rw [← hall_len]; exact h1
      _ ≤ (N + Q + 1) * (10 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 10 * BS := by dsimp only [BS]; ring
  have hinit_l : (stage2VStEnc (ctx, (0, ((0, 0), (0, 0))))).length ≤ 4 * W := by
    rw [stage2VStEnc_length, h0_l, hZZ_l]; omega
  have hres_def : PrimeCounting.listScanRev stage2BuildVStep (ctx, (0, ((0, 0), (0, 0)))) vPairs = scanRes := rfl
  have hN_def : vPairs.length = N := rfl
  have hsc_t : (tmListScanStream tmStage2BuildVStep).timeOf ((ctx, (0, ((0, 0), (0, 0)))), vPairs) ≤
      (40000 * Cs + 15000) * BT := by
    have h0 := tmListScanStream_timeOf_le tmStage2BuildVStep ((ctx, (0, ((0, 0), (0, 0)))), vPairs)
    dsimp only at h0; rw [hres_def] at h0
    have h1 : N * (W ^ 2 + ch) + scanRes.2.length * W ≤ BT := by
      have ha : N * (W ^ 2 + ch) ≤ (N + 1) * (W ^ 2 + ch) := Nat.mul_le_mul_right _ (by omega)
      have hb : scanRes.2.length * W ≤ Q * W := Nat.mul_le_mul_right W (by omega)
      omega
    have h2 : PrimeCounting.listScanTime stage2VStEnc natFxEnc fxPairEnc stage2BuildVStep tmStage2BuildVStep.timeOf
        (ctx, (0, ((0, 0), (0, 0)))) vPairs ≤ (20000 * Cs + 5000) * BT := by
      have hs1 : PrimeCounting.listScanTime stage2VStEnc natFxEnc fxPairEnc stage2BuildVStep tmStage2BuildVStep.timeOf
          (ctx, (0, ((0, 0), (0, 0)))) vPairs ≤ (20000 * Cs + 5000) * (N * (W ^ 2 + ch) + scanRes.2.length * W) :=
        hs.2.2.2.2.2.2.2.2.1
      exact le_trans hs1 (Nat.mul_le_mul_left _ h1)
    have h3 : 2 * ((20000 * Cs + 5000) * BT) + 5000 * BT = (40000 * Cs + 15000) * BT := by ring
    omega
  have hsc_s : (tmListScanStream tmStage2BuildVStep).spaceOf ((ctx, (0, ((0, 0), (0, 0)))), vPairs) ≤
      (500 * Cs + 3000) * BS := by
    have h0 := tmListScanStream_spaceOf_le tmStage2BuildVStep ((ctx, (0, ((0, 0), (0, 0)))), vPairs)
    dsimp only at h0; rw [hres_def] at h0
    have h1 : (scanRes.2.length + 1) * W ≤ BS := Nat.mul_le_mul_right W (by omega)
    have h2 : PrimeCounting.listScanSpace stage2VStEnc natFxEnc fxPairEnc stage2BuildVStep tmStage2BuildVStep.spaceOf
        (ctx, (0, ((0, 0), (0, 0)))) vPairs ≤ (500 * Cs + 2000) * BS := by
      have hs2 : PrimeCounting.listScanSpace stage2VStEnc natFxEnc fxPairEnc stage2BuildVStep tmStage2BuildVStep.spaceOf
          (ctx, (0, ((0, 0), (0, 0)))) vPairs ≤ (500 * Cs + 2000) * ((scanRes.2.length + 1) * W) :=
        hs.2.2.2.2.2.2.2.2.2
      exact le_trans hs2 (Nat.mul_le_mul_left _ h1)
    have h3 : (500 * Cs + 2000) * BS + 1000 * BS = (500 * Cs + 3000) * BS := by ring
    omega
  -- Chain `tmStage2BuildV01` cleanly with flat combinators!
  let mCtx := TM2Spec.fst stage2VCtxEnc (listBitEnc natFxEnc)
  let mPs := TM2Spec.snd stage2VCtxEnc (listBitEnc natFxEnc)
  let mQ := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mCtx
    (TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc natEnc)))
    (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mInitSt := TM2Spec.pair mCtx
    (TM2Spec.const (pairBitEnc stage2VCtxEnc (listBitEnc natFxEnc)) (pairBitEnc natEnc fxPairEnc) (0, ((0, 0), (0, 0))))
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mPs) (tmListScanStream tmStage2BuildVStep)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst stage2VStEnc (listBitEnc fxPairEnc))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd stage2VStEnc (listBitEnc fxPairEnc))
  let mCurAcc := TM2Spec.comp mSt (TM2Spec.snd stage2VCtxEnc (pairBitEnc natEnc fxPairEnc))
  let mCurJ := TM2Spec.comp mCurAcc (TM2Spec.fst natEnc fxPairEnc)
  let mAcc := TM2Spec.comp mCurAcc (TM2Spec.snd natEnc fxPairEnc)
  let mQm1 := TM2Spec.comp (TM2Spec.pair mQ (TM2Spec.const _ natEnc 1)) tmNatSub
  let mTailLen := TM2Spec.comp (TM2Spec.pair mQm1 mCurJ) tmNatSub
  let mZZ := TM2Spec.const (pairBitEnc stage2VCtxEnc (listBitEnc natFxEnc)) fxPairEnc ((0, 0), (0, 0))
  let mTail := TM2Spec.comp (TM2Spec.pair mTailLen mZZ) (tmReplicate fxPairEnc)
  let mCons := TM2Spec.comp (TM2Spec.pair mAcc mOut) (tmListCons fxPairEnc)
  let mAllPairs := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mTail mCons) (tmListAppend fxPairEnc))
    (tmListReverse fxPairEnc)
  let mV0 := TM2Spec.comp mAllPairs (tmListMap fxPairEnc fxComplexEnc Prod.fst (TM2Spec.fst fxComplexEnc fxComplexEnc))
  let mV1 := TM2Spec.comp mAllPairs (tmListMap fxPairEnc fxComplexEnc Prod.snd (TM2Spec.snd fxComplexEnc fxComplexEnc))
  have ⟨hCtx_t, hCtx_s⟩ := tm_fst_ts stage2VCtxEnc (listBitEnc natFxEnc) (ctx, vPairs) hctx_l hv_l
  have ⟨hPs_t, hPs_s⟩ := tm_snd_ts stage2VCtxEnc (listBitEnc natFxEnc) (ctx, vPairs) hctx_l hv_l
  have hctxL_l : (pairBitEnc nat2Enc nat2Enc ctx.1).length ≤ W := by
    dsimp only [stage2VCtxEnc] at hctxW; rw [pairBitEnc_length] at hctxW; omega
  have hctxR_l : (pairBitEnc nat2Enc natEnc ctx.2).length ≤ W := by
    dsimp only [stage2VCtxEnc] at hctxW; rw [pairBitEnc_length] at hctxW; omega
  have hW1Q_l : (nat2Enc ctx.1.1).length ≤ W := by rw [pairBitEnc_length] at hctxL_l; omega
  have hB1R2_l : (nat2Enc ctx.1.2).length ≤ W := by rw [pairBitEnc_length] at hctxL_l; omega
  have hW1_l : (natEnc W1).length ≤ W := by
    have : (natEnc W1).length ≤ (stage2VCtxEnc ctx).length := by
      dsimp only [stage2VCtxEnc, ctx, nat2Enc]; simp only [pairBitEnc_length]; omega
    omega
  have ⟨hCL_f_t, hCL_f_s⟩ := tm_fst_ts _ _ ctx hctxL_l hctxR_l
  have ⟨hCL_t, hCL_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) (ctx, vPairs) hCtx_t hCtx_s hCL_f_t hCL_f_s hin_l hctx_l hctxL_l
  have ⟨hW1Q_f_t, hW1Q_f_s⟩ := tm_fst_ts _ _ ctx.1 hW1Q_l hB1R2_l
  have ⟨hW1Q_t, hW1Q_s⟩ := tm_comp_ts _ (TM2Spec.fst _ _) (ctx, vPairs) hCL_t hCL_s hW1Q_f_t hW1Q_f_s hin_l hctxL_l hW1Q_l
  have ⟨hQ_f_t, hQ_f_s⟩ := tm_snd_ts natEnc natEnc ctx.1.1 hW1_l hQ_l
  have ⟨hQ_t, hQ_s⟩ := tm_comp_ts _ (TM2Spec.snd _ _) (ctx, vPairs) hW1Q_t hW1Q_s hQ_f_t hQ_f_s hin_l hW1Q_l hQ_l
  have hc0_l : (pairBitEnc natEnc fxPairEnc (0, ((0, 0), (0, 0)))).length ≤ 20 := by
    rw [pairBitEnc_length]; dsimp only; rw [h0_l, hZZ_l]; omega
  have ⟨hC0_t, hC0_s⟩ := tm_const_ts (pairBitEnc stage2VCtxEnc (listBitEnc natFxEnc)) (pairBitEnc natEnc fxPairEnc) (0, ((0, 0), (0, 0))) (ctx, vPairs) hin_l hc0_l
  have ⟨hInit_t, hInit_s, _⟩ := tm_pair_ts mCtx _ (ctx, vPairs) hCtx_t hCtx_s hC0_t hC0_s hin_l hctx_l hc0_l
  have ⟨hPr_t, hPr_s, hPr_o⟩ := tm_pair_ts mInitSt mPs (ctx, vPairs) hInit_t hInit_s hPs_t hPs_s hin_l hinit_l hv_l
  have hscan_o : (pairBitEnc stage2VStEnc (listBitEnc fxPairEnc) scanRes).length ≤ 40 * BS := by
    rw [pairBitEnc_length]; omega
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts (TM2Spec.pair mInitSt mPs) (tmListScanStream tmStage2BuildVStep) (ctx, vPairs)
    hPr_t hPr_s hsc_t hsc_s hin_l hPr_o hscan_o
  have hSc_T : mScan.timeOf (ctx, vPairs) ≤ 80000 * (Cs * BT) + 40000 * BT := by
    have : (40000 * Cs + 15000) * BT = 40000 * (Cs * BT) + 15000 * BT := by ring
    exact le_trans hSc_t (by omega)
  have hSc_S : mScan.spaceOf (ctx, vPairs) ≤ 500 * (Cs * BS) + 5000 * BS := by
    have : (500 * Cs + 3000) * BS = 500 * (Cs * BS) + 3000 * BS := by ring
    exact le_trans hSc_s (by omega)
  have hW_BT : W ≤ BT := le_trans hW_BS hBS_BT
  have ⟨hStF_t, hStF_s⟩ := tm_fst_ts stage2VStEnc (listBitEnc fxPairEnc) scanRes hst_l hout_l
  have ⟨hSt_t0, hSt_s0⟩ := tm_comp_ts mScan (TM2Spec.fst _ _) (ctx, vPairs) hSc_T hSc_S hStF_t hStF_s hin_l hscan_o hst_l
  have hSt_t : mSt.timeOf (ctx, vPairs) ≤ 2 * 10 ^ 5 * (Cs * BT) + 2 * 10 ^ 5 * BT := le_trans hSt_t0 (by omega)
  have hSt_s : mSt.spaceOf (ctx, vPairs) ≤ 10 ^ 3 * (Cs * BS) + 10 ^ 4 * BS := le_trans hSt_s0 (by omega)
  have ⟨hOutF_t, hOutF_s⟩ := tm_snd_ts stage2VStEnc (listBitEnc fxPairEnc) scanRes hst_l hout_l
  have ⟨hOut_t0, hOut_s0⟩ := tm_comp_ts mScan (TM2Spec.snd _ _) (ctx, vPairs) hSc_T hSc_S hOutF_t hOutF_s hin_l hscan_o hout_l
  have hOut_t : mOut.timeOf (ctx, vPairs) ≤ 2 * 10 ^ 5 * (Cs * BT) + 2 * 10 ^ 5 * BT := le_trans hOut_t0 (by omega)
  have hOut_s : mOut.spaceOf (ctx, vPairs) ≤ 10 ^ 3 * (Cs * BS) + 10 ^ 4 * BS := le_trans hOut_s0 (by omega)
  have hCA_l : (pairBitEnc natEnc fxPairEnc scanRes.1.2).length ≤ 8 * W := by rw [pairBitEnc_length]; omega
  have hsr1_l : (stage2VCtxEnc scanRes.1.1).length ≤ W := by rw [hs.1]; exact hctx_l
  have ⟨hCAF_t, hCAF_s⟩ := tm_snd_ts stage2VCtxEnc (pairBitEnc natEnc fxPairEnc) scanRes.1 hsr1_l hCA_l
  have ⟨hCA_t0, hCA_s0⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) (ctx, vPairs) hSt_t hSt_s hCAF_t hCAF_s hin_l hst_l hCA_l
  have hCA_t : mCurAcc.timeOf (ctx, vPairs) ≤ 5 * 10 ^ 5 * (Cs * BT) + 5 * 10 ^ 5 * BT := le_trans hCA_t0 (by omega)
  have hCA_s : mCurAcc.spaceOf (ctx, vPairs) ≤ 2 * 10 ^ 3 * (Cs * BS) + 2 * 10 ^ 4 * BS := le_trans hCA_s0 (by omega)
  have ⟨hCJF_t, hCJF_s⟩ := tm_fst_ts natEnc fxPairEnc scanRes.1.2 hcurJ_l hacc_l
  have ⟨hCJ_t0, hCJ_s0⟩ := tm_comp_ts mCurAcc (TM2Spec.fst _ _) (ctx, vPairs) hCA_t hCA_s hCJF_t hCJF_s hin_l hCA_l hcurJ_l
  have hCJ_t : mCurJ.timeOf (ctx, vPairs) ≤ 2 * 10 ^ 6 * (Cs * BT) + 2 * 10 ^ 6 * BT := le_trans hCJ_t0 (by omega)
  have hCJ_s : mCurJ.spaceOf (ctx, vPairs) ≤ 4 * 10 ^ 3 * (Cs * BS) + 4 * 10 ^ 4 * BS := le_trans hCJ_s0 (by omega)
  have ⟨hAccF_t, hAccF_s⟩ := tm_snd_ts natEnc fxPairEnc scanRes.1.2 hcurJ_l hacc_l
  have ⟨hAcc_t0, hAcc_s0⟩ := tm_comp_ts mCurAcc (TM2Spec.snd _ _) (ctx, vPairs) hCA_t hCA_s hAccF_t hAccF_s hin_l hCA_l hacc_l
  have hAcc_t : mAcc.timeOf (ctx, vPairs) ≤ 2 * 10 ^ 6 * (Cs * BT) + 2 * 10 ^ 6 * BT := le_trans hAcc_t0 (by omega)
  have hAcc_s : mAcc.spaceOf (ctx, vPairs) ≤ 4 * 10 ^ 3 * (Cs * BS) + 4 * 10 ^ 4 * BS := le_trans hAcc_s0 (by omega)
  have h1_l : (natEnc 1).length ≤ 1 := by simp [natEnc_length]
  have ⟨hC1_t, hC1_s⟩ := tm_const_ts (pairBitEnc stage2VCtxEnc (listBitEnc natFxEnc)) natEnc 1 (ctx, vPairs) hin_l h1_l
  have ⟨hQ1_t, hQ1_s, hQ1_o⟩ := tm_pair_ts mQ (TM2Spec.const _ natEnc 1) (ctx, vPairs) hQ_t hQ_s hC1_t hC1_s hin_l hQ_l h1_l
  have hsub1_t : tmNatSub.timeOf (Q, 1) ≤ 60 * W := by
    have h0 := tmNatSub_timeOf_le (Q, 1); dsimp only at h0; omega
  have hsub1_s : tmNatSub.spaceOf (Q, 1) ≤ 60 * W := by
    have h0 := tmNatSub_spaceOf_le (Q, 1); dsimp only at h0; omega
  have hQm1_l : (natEnc (Q - 1)).length ≤ W := le_trans (natEnc_length_sub_le Q 1) hQ_l
  have ⟨hQm1_t0, hQm1_s0⟩ := tm_comp_ts (TM2Spec.pair mQ _) tmNatSub (ctx, vPairs) hQ1_t hQ1_s hsub1_t hsub1_s hin_l hQ1_o hQm1_l
  have hQm1_t : mQm1.timeOf (ctx, vPairs) ≤ 10 ^ 5 * BT := le_trans hQm1_t0 (by omega)
  have hQm1_s : mQm1.spaceOf (ctx, vPairs) ≤ 10 ^ 4 * BS := le_trans hQm1_s0 (by omega)
  have ⟨hTLp_t, hTLp_s, hTLp_o⟩ := tm_pair_ts mQm1 mCurJ (ctx, vPairs) hQm1_t hQm1_s hCJ_t hCJ_s hin_l hQm1_l hcurJ_l
  have hsub2_t : tmNatSub.timeOf (Q - 1, scanRes.1.2.1) ≤ 60 * W := by
    have h0 := tmNatSub_timeOf_le (Q - 1, scanRes.1.2.1); dsimp only at h0; omega
  have hsub2_s : tmNatSub.spaceOf (Q - 1, scanRes.1.2.1) ≤ 60 * W := by
    have h0 := tmNatSub_spaceOf_le (Q - 1, scanRes.1.2.1); dsimp only at h0; omega
  have hTL_l : (natEnc (Q - 1 - scanRes.1.2.1)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hQm1_l
  have ⟨hTL_t0, hTL_s0⟩ := tm_comp_ts (TM2Spec.pair mQm1 mCurJ) tmNatSub (ctx, vPairs) hTLp_t hTLp_s hsub2_t hsub2_s hin_l hTLp_o hTL_l
  have hTL_t : mTailLen.timeOf (ctx, vPairs) ≤ 10 ^ 7 * (Cs * BT) + 10 ^ 7 * BT := le_trans hTL_t0 (by omega)
  have hTL_s : mTailLen.spaceOf (ctx, vPairs) ≤ 10 ^ 4 * (Cs * BS) + 10 ^ 5 * BS := le_trans hTL_s0 (by omega)
  have ⟨hZZ_t, hZZ_s⟩ := tm_const_ts (pairBitEnc stage2VCtxEnc (listBitEnc natFxEnc)) fxPairEnc ((0, 0), (0, 0)) (ctx, vPairs) hin_l (by omega : (fxPairEnc ((0, 0), (0, 0))).length ≤ 17)
  have ⟨hTZ_t, hTZ_s, hTZ_o⟩ := tm_pair_ts mTailLen mZZ (ctx, vPairs) hTL_t hTL_s hZZ_t hZZ_s hin_l hTL_l (by omega : (fxPairEnc ((0, 0), (0, 0))).length ≤ 17)
  have hrep_b := hCrep (Q - 1 - scanRes.1.2.1, ((0, 0), (0, 0))) trivial; dsimp only at hrep_b
  have hrep_arg : (Q - 1 - scanRes.1.2.1 + 1) * ((natEnc (Q - 1 - scanRes.1.2.1)).length + 17 + 1) ≤ 2 * BS := by
    calc _ ≤ (N + Q + 1) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * BS := by dsimp only [BS]; ring
  have hrep_t : (tmReplicate fxPairEnc).timeOf (Q - 1 - scanRes.1.2.1, ((0, 0), (0, 0))) ≤ 2 * (Crep * BT) :=
    le_trans hrep_b.1 (by
      rw [hZZ_l]
      calc Crep * _ ≤ Crep * (2 * BT) := Nat.mul_le_mul_left Crep (le_trans hrep_arg (by omega))
        _ = 2 * (Crep * BT) := by ring)
  have hrep_s : (tmReplicate fxPairEnc).spaceOf (Q - 1 - scanRes.1.2.1, ((0, 0), (0, 0))) ≤ 2 * (Crep * BS) :=
    le_trans hrep_b.2.1 (by
      rw [hZZ_l]
      calc Crep * _ ≤ Crep * (2 * BS) := Nat.mul_le_mul_left Crep hrep_arg
        _ = 2 * (Crep * BS) := by ring)
  have htail_o : (listBitEnc fxPairEnc (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)))).length ≤ 2 * BS := by
    have h1' := listBitEnc_length_le_uniform fxPairEnc 17 (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)))
      (fun ab hab => by rw [List.eq_of_mem_replicate hab, hZZ_l])
    rw [List.length_replicate] at h1'
    calc _ ≤ Q * 36 := by omega
      _ ≤ (N + Q + 1) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * BS := by dsimp only [BS]; ring
  have ⟨hTail_t0, hTail_s0⟩ := tm_comp_ts (TM2Spec.pair mTailLen mZZ) (tmReplicate fxPairEnc) (ctx, vPairs)
    hTZ_t hTZ_s hrep_t hrep_s hin_l hTZ_o htail_o
  have hTail_t : mTail.timeOf (ctx, vPairs) ≤ 5 * 10 ^ 7 * (Cs * BT) + 10 * (Crep * BT) + 5 * 10 ^ 7 * BT := le_trans hTail_t0 (by omega)
  have hTail_s : mTail.spaceOf (ctx, vPairs) ≤ 2 * 10 ^ 4 * (Cs * BS) + 10 * (Crep * BS) + 2 * 10 ^ 5 * BS := le_trans hTail_s0 (by omega)
  have ⟨hAO_t, hAO_s, hAO_o⟩ := tm_pair_ts mAcc mOut (ctx, vPairs) hAcc_t hAcc_s hOut_t hOut_s hin_l hacc_l hout_l
  have hcons_t : (tmListCons fxPairEnc).timeOf (scanRes.1.2.2, scanRes.2) ≤ 400 * BS := by
    have h0 := tmListCons_timeOf_le fxPairEnc (scanRes.1.2.2, scanRes.2); dsimp only at h0; omega
  have hcons_s : (tmListCons fxPairEnc).spaceOf (scanRes.1.2.2, scanRes.2) ≤ 400 * BS := by
    have h0 := tmListCons_spaceOf_le fxPairEnc (scanRes.1.2.2, scanRes.2); dsimp only at h0; omega
  have hcons_o : (listBitEnc fxPairEnc (scanRes.1.2.2 :: scanRes.2)).length ≤ 20 * BS := by
    simp only [listBitEnc_length, List.map_cons, List.sum_cons]; rw [← listBitEnc_length]; omega
  have ⟨hCons_t0, hCons_s0⟩ := tm_comp_ts (TM2Spec.pair mAcc mOut) (tmListCons fxPairEnc) (ctx, vPairs)
    hAO_t hAO_s hcons_t hcons_s hin_l hAO_o hcons_o
  have hCons_t : mCons.timeOf (ctx, vPairs) ≤ 2 * 10 ^ 7 * (Cs * BT) + 2 * 10 ^ 7 * BT := le_trans hCons_t0 (by omega)
  have hCons_s : mCons.spaceOf (ctx, vPairs) ≤ 2 * 10 ^ 4 * (Cs * BS) + 2 * 10 ^ 5 * BS := le_trans hCons_s0 (by omega)
  have ⟨hTC_t, hTC_s, hTC_o⟩ := tm_pair_ts mTail mCons (ctx, vPairs) hTail_t hTail_s hCons_t hCons_s hin_l htail_o hcons_o
  have happ_t : (tmListAppend fxPairEnc).timeOf (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)), scanRes.1.2.2 :: scanRes.2) ≤ 600 * BS := by
    have h0 := tmListAppend_timeOf_le fxPairEnc (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)), scanRes.1.2.2 :: scanRes.2)
    dsimp only at h0; omega
  have happ_s : (tmListAppend fxPairEnc).spaceOf (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)), scanRes.1.2.2 :: scanRes.2) ≤ 600 * BS := by
    have h0 := tmListAppend_spaceOf_le fxPairEnc (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)), scanRes.1.2.2 :: scanRes.2)
    dsimp only at h0; omega
  have happ_o : (listBitEnc fxPairEnc (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)) ++ scanRes.1.2.2 :: scanRes.2)).length ≤ 10 * BS := by
    have : (listBitEnc fxPairEnc (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)) ++ scanRes.1.2.2 :: scanRes.2)).length =
        (listBitEnc fxPairEnc allPairs).length := by
      dsimp only [allPairs, stage2BuildV01Pairs]; rw [listBitEnc_reverse_len]
    omega
  have ⟨hApp_t0, hApp_s0⟩ := tm_comp_ts (TM2Spec.pair mTail mCons) (tmListAppend fxPairEnc) (ctx, vPairs)
    hTC_t hTC_s happ_t happ_s hin_l hTC_o happ_o
  have hApp_t : (TM2Spec.comp (TM2Spec.pair mTail mCons) (tmListAppend fxPairEnc)).timeOf (ctx, vPairs) ≤
      3 * 10 ^ 8 * (Cs * BT) + 50 * (Crep * BT) + 3 * 10 ^ 8 * BT := le_trans hApp_t0 (by omega)
  have hApp_s : (TM2Spec.comp (TM2Spec.pair mTail mCons) (tmListAppend fxPairEnc)).spaceOf (ctx, vPairs) ≤
      5 * 10 ^ 4 * (Cs * BS) + 20 * (Crep * BS) + 5 * 10 ^ 5 * BS := le_trans hApp_s0 (by omega)
  have hrev_t : (tmListReverse fxPairEnc).timeOf (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)) ++ scanRes.1.2.2 :: scanRes.2) ≤ 600 * BS :=
    le_trans (tmListReverse_timeOf_le fxPairEnc _) (by omega)
  have hrev_s : (tmListReverse fxPairEnc).spaceOf (List.replicate (Q - 1 - scanRes.1.2.1) ((0, 0), (0, 0)) ++ scanRes.1.2.2 :: scanRes.2) ≤ 600 * BS :=
    le_trans (tmListReverse_spaceOf_le fxPairEnc _) (by omega)
  have ⟨hAP_t0, hAP_s0⟩ := tm_comp_ts _ (tmListReverse fxPairEnc) (ctx, vPairs) hApp_t hApp_s hrev_t hrev_s hin_l happ_o hall_l
  have hAP_t : mAllPairs.timeOf (ctx, vPairs) ≤ 7 * 10 ^ 8 * (Cs * BT) + 200 * (Crep * BT) + 7 * 10 ^ 8 * BT := le_trans hAP_t0 (by omega)
  have hAP_s : mAllPairs.spaceOf (ctx, vPairs) ≤ 6 * 10 ^ 4 * (Cs * BS) + 30 * (Crep * BS) + 6 * 10 ^ 5 * BS := le_trans hAP_s0 (by omega)
  -- Bound the two `tmListMap` projections (`Prod.fst` and `Prod.snd`)!
  have hQ_BS : Q ≤ BS := by
    have h1 : Q ≤ (N + Q + 1) * W := by
      calc Q ≤ N + Q + 1 := by omega
        _ ≤ (N + Q + 1) * W := Nat.le_mul_of_pos_right _ hW_pos
    exact h1
  have hmap_fst_t : (tmListMap fxPairEnc fxComplexEnc Prod.fst (TM2Spec.fst fxComplexEnc fxComplexEnc)).timeOf allPairs ≤ 30000 * BS := by
    have h0 := tmListMap_timeOf_le_linear fxPairEnc fxComplexEnc Prod.fst (TM2Spec.fst fxComplexEnc fxComplexEnc) 8 1 10 0 allPairs
      (fun ab _ => by rw [tm2Spec_fst_timeOf]; have hpe := pairBitEnc_length fxComplexEnc fxComplexEnc ab; dsimp only [fxPairEnc] at hpe ⊢; omega)
      (fun ab _ => by have hpe := pairBitEnc_length fxComplexEnc fxComplexEnc ab; dsimp only [fxPairEnc] at hpe ⊢; omega)
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W (allPairs.map Prod.fst) (fun z hz => by
      rcases List.mem_map.mp hz with ⟨ab, hab, rfl⟩; obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab; exact (hab_el_l ab a1 a2 b1 b2).1)
    rw [List.length_map, hall_len] at h1
    have h2 : (listBitEnc fxComplexEnc (allPairs.map Prod.fst)).length ≤ 3 * BS := by
      calc _ ≤ Q * (2 * W + 2) := h1
        _ ≤ (N + Q + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3 * BS := by dsimp only [BS]; ring
    omega
  have hmap_fst_s : (tmListMap fxPairEnc fxComplexEnc Prod.fst (TM2Spec.fst fxComplexEnc fxComplexEnc)).spaceOf allPairs ≤ 1000 * BS := by
    have h0 := tmListMap_spaceOf_le fxPairEnc fxComplexEnc Prod.fst (TM2Spec.fst fxComplexEnc fxComplexEnc) allPairs (20 * W)
      (fun ab hab => by
        rw [tm2Spec_fst_spaceOf]; obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab
        have := hab_el_l ab a1 a2 b1 b2; omega)
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W (allPairs.map Prod.fst) (fun z hz => by
      rcases List.mem_map.mp hz with ⟨ab, hab, rfl⟩; obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab; exact (hab_el_l ab a1 a2 b1 b2).1)
    rw [List.length_map, hall_len] at h1
    have h2 : (listBitEnc fxComplexEnc (allPairs.map Prod.fst)).length ≤ 3 * BS := by
      calc _ ≤ Q * (2 * W + 2) := h1
        _ ≤ (N + Q + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3 * BS := by dsimp only [BS]; ring
    omega
  have hmap_snd_t : (tmListMap fxPairEnc fxComplexEnc Prod.snd (TM2Spec.snd fxComplexEnc fxComplexEnc)).timeOf allPairs ≤ 30000 * BS := by
    have h0 := tmListMap_timeOf_le_linear fxPairEnc fxComplexEnc Prod.snd (TM2Spec.snd fxComplexEnc fxComplexEnc) 8 1 10 0 allPairs
      (fun ab _ => by rw [tm2Spec_snd_timeOf]; have hpe := pairBitEnc_length fxComplexEnc fxComplexEnc ab; dsimp only [fxPairEnc] at hpe ⊢; omega)
      (fun ab _ => by have hpe := pairBitEnc_length fxComplexEnc fxComplexEnc ab; dsimp only [fxPairEnc] at hpe ⊢; omega)
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W (allPairs.map Prod.snd) (fun z hz => by
      rcases List.mem_map.mp hz with ⟨ab, hab, rfl⟩; obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab; exact (hab_el_l ab a1 a2 b1 b2).2.1)
    rw [List.length_map, hall_len] at h1
    have h2 : (listBitEnc fxComplexEnc (allPairs.map Prod.snd)).length ≤ 3 * BS := by
      calc _ ≤ Q * (2 * W + 2) := h1
        _ ≤ (N + Q + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3 * BS := by dsimp only [BS]; ring
    omega
  have hmap_snd_s : (tmListMap fxPairEnc fxComplexEnc Prod.snd (TM2Spec.snd fxComplexEnc fxComplexEnc)).spaceOf allPairs ≤ 1000 * BS := by
    have h0 := tmListMap_spaceOf_le fxPairEnc fxComplexEnc Prod.snd (TM2Spec.snd fxComplexEnc fxComplexEnc) allPairs (20 * W)
      (fun ab hab => by
        rw [tm2Spec_snd_spaceOf]; obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab
        have := hab_el_l ab a1 a2 b1 b2; omega)
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W (allPairs.map Prod.snd) (fun z hz => by
      rcases List.mem_map.mp hz with ⟨ab, hab, rfl⟩; obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab; exact (hab_el_l ab a1 a2 b1 b2).2.1)
    rw [List.length_map, hall_len] at h1
    have h2 : (listBitEnc fxComplexEnc (allPairs.map Prod.snd)).length ≤ 3 * BS := by
      calc _ ≤ Q * (2 * W + 2) := h1
        _ ≤ (N + Q + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3 * BS := by dsimp only [BS]; ring
    omega
  have hv0_o : (listBitEnc fxComplexEnc (allPairs.map Prod.fst)).length ≤ 3 * BS := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W (allPairs.map Prod.fst) (fun z hz => by
      rcases List.mem_map.mp hz with ⟨ab, hab, rfl⟩; obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab; exact (hab_el_l ab a1 a2 b1 b2).1)
    rw [List.length_map, hall_len] at h1
    calc _ ≤ Q * (2 * W + 2) := h1
      _ ≤ (N + Q + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * BS := by dsimp only [BS]; ring
  have hv1_o : (listBitEnc fxComplexEnc (allPairs.map Prod.snd)).length ≤ 3 * BS := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W (allPairs.map Prod.snd) (fun z hz => by
      rcases List.mem_map.mp hz with ⟨ab, hab, rfl⟩; obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab; exact (hab_el_l ab a1 a2 b1 b2).2.1)
    rw [List.length_map, hall_len] at h1
    calc _ ≤ Q * (2 * W + 2) := h1
      _ ≤ (N + Q + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * BS := by dsimp only [BS]; ring
  have ⟨hV0_t0, hV0_s0⟩ := tm_comp_ts mAllPairs _ (ctx, vPairs) hAP_t hAP_s hmap_fst_t hmap_fst_s hin_l hall_l hv0_o
  have hV0_t : mV0.timeOf (ctx, vPairs) ≤ 2 * 10 ^ 9 * (Cs * BT) + 500 * (Crep * BT) + 2 * 10 ^ 9 * BT := le_trans hV0_t0 (by omega)
  have hV0_s : mV0.spaceOf (ctx, vPairs) ≤ 10 ^ 5 * (Cs * BS) + 50 * (Crep * BS) + 10 ^ 6 * BS := le_trans hV0_s0 (by omega)
  have ⟨hV1_t0, hV1_s0⟩ := tm_comp_ts mAllPairs _ (ctx, vPairs) hAP_t hAP_s hmap_snd_t hmap_snd_s hin_l hall_l hv1_o
  have hV1_t : mV1.timeOf (ctx, vPairs) ≤ 2 * 10 ^ 9 * (Cs * BT) + 500 * (Crep * BT) + 2 * 10 ^ 9 * BT := le_trans hV1_t0 (by omega)
  have hV1_s : mV1.spaceOf (ctx, vPairs) ≤ 10 ^ 5 * (Cs * BS) + 50 * (Crep * BS) + 10 ^ 6 * BS := le_trans hV1_s0 (by omega)
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mV0 mV1 (ctx, vPairs) hV0_t hV0_s hV1_t hV1_s hin_l hv0_o hv1_o
  have hdistT : 10 ^ 10 * (Cs + Crep + 1) * BT = 10 ^ 10 * (Cs * BT) + 10 ^ 10 * (Crep * BT) + 10 ^ 10 * BT := by ring
  have hdistS : 10 ^ 10 * (Cs + Crep + 1) * BS = 10 ^ 10 * (Cs * BS) + 10 ^ 10 * (Crep * BS) + 10 ^ 10 * BS := by ring
  have hAll_t' : (TM2Spec.pair mV0 mV1).timeOf (ctx, vPairs) ≤ 10 ^ 10 * (Cs + Crep + 1) * BT := by
    exact le_trans hAll_t (by omega)
  have hAll_s' : (TM2Spec.pair mV0 mV1).spaceOf (ctx, vPairs) ≤ 10 ^ 10 * (Cs + Crep + 1) * BS := by
    exact le_trans hAll_s (by omega)
  refine ⟨?_, ?_, by dsimp only [stage2BuildV01]; change (allPairs.map Prod.fst).length = Q; rw [List.length_map, hall_len],
    by dsimp only [stage2BuildV01]; change (allPairs.map Prod.snd).length = Q; rw [List.length_map, hall_len], ?_, ?_⟩
  · unfold tmStage2BuildV01; exact hAll_t'
  · unfold tmStage2BuildV01; exact hAll_s'
  · intro z hz; rcases List.mem_map.mp hz with ⟨ab, hab, rfl⟩
    obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab
    exact ⟨a1, a2, (hab_el_l ab a1 a2 b1 b2).1⟩
  · intro z hz; rcases List.mem_map.mp hz with ⟨ab, hab, rfl⟩
    obtain ⟨a1, a2, b1, b2⟩ := hall_bd ab hab
    exact ⟨b1, b2, (hab_el_l ab a1 a2 b1 b2).2.1⟩

attribute [irreducible] tmStage2BuildV01

/-! ## Section 4: `tmPolyMulFxScaledPair M` -/

abbrev PolyMulPairIn := (ℕ × ℕ) × (List FxComplex × (List FxComplex × List FxComplex))
abbrev polyMulPairInEnc : PolyMulPairIn → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))

noncomputable def tmPolyMulFxScaledPair
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec polyMulPairInEnc (listBitEnc fxComplexEnc) polyMulFxScaledPairFn :=
  let mBB3 := TM2Spec.fst nat2Enc (pairBitEnc (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mUV := TM2Spec.snd nat2Enc (pairBitEnc (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mB := TM2Spec.comp mBB3 (TM2Spec.fst natEnc natEnc)
  let mB3 := TM2Spec.comp mBB3 (TM2Spec.snd natEnc natEnc)
  let mU := TM2Spec.comp mUV (TM2Spec.fst (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mV01 := TM2Spec.comp mUV (TM2Spec.snd (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mV0 := TM2Spec.comp mV01 (TM2Spec.fst (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
  let mV1 := TM2Spec.comp mV01 (TM2Spec.snd (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
  let mP0 := TM2Spec.comp (TM2Spec.pair mB3 (TM2Spec.pair mU mV0)) (tmPolyMulFx M)
  let mP1 := TM2Spec.comp (TM2Spec.pair mB3 (TM2Spec.pair mU mV1)) (tmPolyMulFx M)
  let mS0 := TM2Spec.comp (TM2Spec.pair mB mP0) tmListShiftRFx
  let mS1 := TM2Spec.comp (TM2Spec.pair mB mP1) tmListShiftRFx
  let mZ := TM2Spec.const polyMulPairInEnc fxComplexEnc (0, 0)
  let mS1Shift := TM2Spec.comp (TM2Spec.pair mZ mS1) (tmListCons fxComplexEnc)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mS0 mS1Shift) tmFxAddLists) (fun _ => rfl)

private lemma fxComplex_natAbs_lt_of_enc_le {z : FxComplex} {L : ℕ}
    (h : (fxComplexEnc z).length ≤ L) :
    z.1.natAbs < 2 ^ L ∧ z.2.natAbs < 2 ^ L := by
  dsimp only [fxComplexEnc] at h
  rw [pairBitEnc_length, intBitEnc_length, intBitEnc_length] at h
  have h1 : z.1.natAbs.size ≤ L := by rw [natEnc_length] at h; omega
  have h2 : z.2.natAbs.size ≤ L := by rw [natEnc_length, natEnc_length] at h; omega
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by decide) h1),
         Nat.lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by decide) h2)⟩

private lemma fxAdd_enc_le {z w : FxComplex} {L1 L2 : ℕ}
    (hz : (fxComplexEnc z).length ≤ L1) (hw : (fxComplexEnc w).length ≤ L2) :
    (fxComplexEnc (fxAdd z w)).length ≤ L1 + L2 + 12 := by
  dsimp only [fxComplexEnc, fxAdd] at hz hw ⊢
  rw [pairBitEnc_length] at hz hw ⊢; dsimp only at hz hw ⊢
  have h1 := intBitEnc_add_le z.1 w.1
  have h2 := intBitEnc_add_le z.2 w.2
  omega

set_option maxHeartbeats 400000 in
lemma tmPolyMulFxScaledPair_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B B3 Q : ℕ) (u v0 v1 : List FxComplex) (W : ℕ),
      1 ≤ Q → u.length = Q → v0.length = Q → v1.length = Q →
      B + (natEnc B).length + B3 + (natEnc B3).length + 3 * B3 + 30 ≤ W →
      (∀ z ∈ u, (fxComplexEnc z).length ≤ W) →
      (∀ z ∈ v0, (fxComplexEnc z).length ≤ W) →
      (∀ z ∈ v1, (fxComplexEnc z).length ≤ W) →
      let q : PolyMulPairIn := ((B, B3), (u, (v0, v1)))
      let res := polyMulFxScaledPairFn q
      (tmPolyMulFxScaledPair M).timeOf q ≤
        C * (mulTimeBound M (2 * Q * B3) + Q * W) ∧
      (tmPolyMulFxScaledPair M).spaceOf q ≤
        C * (mulTimeBound M (2 * Q * B3) * maxPushCount M.tm + Q * W) ∧
      res.length = 2 * Q ∧
      (∀ z ∈ res, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24) ∧
        (fxComplexEnc z).length ≤ 6 * B3 + 52) := by
  obtain ⟨Cadd, hCadd⟩ := hasTSO_tmFxAddLists
  refine ⟨10 ^ 16 + 1000 * Cadd, fun B B3 Q u v0 v1 W hQ hu hv0 hv1 hW hu_el hv0_el hv1_el => ?_⟩
  set q : PolyMulPairIn := ((B, B3), (u, (v0, v1)))
  set Tp := mulTimeBound M (2 * Q * B3)
  set Sp := Tp * maxPushCount M.tm
  set p0 := polyMulFxFn (B3, (u, v0))
  set p1 := polyMulFxFn (B3, (u, v1))
  set s0 := p0.map (fxShiftR B)
  set s1 := p1.map (fxShiftR B)
  have hQ_W : W ≤ Q * W := Nat.le_mul_of_pos_left W hQ
  have hB3_le_W : 3 * B3 + 14 ≤ W := by omega
  have hp0_len : p0.length = 2 * Q := by rw [polyMulFxFn_length, hu, hv0]; omega
  have hp1_len : p1.length = 2 * Q := by rw [polyMulFxFn_length, hu, hv1]; omega
  have hp0_el : ∀ z ∈ p0, (fxComplexEnc z).length ≤ W := fun z hz => le_trans (polyMulFxFn_elem_bitLen_le B3 u v0 z hz) hB3_le_W
  have hp1_el : ∀ z ∈ p1, (fxComplexEnc z).length ≤ W := fun z hz => le_trans (polyMulFxFn_elem_bitLen_le B3 u v1 z hz) hB3_le_W
  have hs0_el : ∀ z ∈ s0, (fxComplexEnc z).length ≤ 3 * B3 + 20 := by
    intro z hz; rcases List.mem_map.mp hz with ⟨z0, hz0, rfl⟩
    dsimp only [fxShiftR]
    have h1 := fxComplexEnc_shiftR_length_le B z0
    have h2 := polyMulFxFn_elem_bitLen_le B3 u v0 z0 hz0; omega
  have hs1_el : ∀ z ∈ s1, (fxComplexEnc z).length ≤ 3 * B3 + 20 := by
    intro z hz; rcases List.mem_map.mp hz with ⟨z0, hz0, rfl⟩
    dsimp only [fxShiftR]
    have h1 := fxComplexEnc_shiftR_length_le B z0
    have h2 := polyMulFxFn_elem_bitLen_le B3 u v1 z0 hz0; omega
  have hres_len : (polyMulFxScaledPairFn q).length = 2 * Q := by
    rw [polyMulFxScaledPairFn_length B B3 u v0 v1 (by omega), hu, hv0]; omega
  have hZ_l : (fxComplexEnc (0, 0)).length = 5 := by dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl
  have hres_el : ∀ z ∈ polyMulFxScaledPairFn q, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24) ∧
      (fxComplexEnc z).length ≤ 6 * B3 + 52 := by
    intro z hz; dsimp only [polyMulFxScaledPairFn, fxAddLists] at hz
    rcases List.mem_map.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    have ha := hs0_el a (List.of_mem_zip hab).1
    have hb : (fxComplexEnc b).length ≤ 3 * B3 + 20 := by
      rcases List.mem_cons.mp (List.of_mem_zip hab).2 with rfl | hb'
      · omega
      · exact hs1_el b hb'
    have h1 := fxComplex_natAbs_lt_of_enc_le ha
    have h2 := fxComplex_natAbs_lt_of_enc_le hb
    have hpow : 2 ^ (3 * B3 + 20) + 2 ^ (3 * B3 + 20) ≤ 2 ^ (3 * B3 + 24) := by
      have : 2 ^ (3 * B3 + 24) = 16 * 2 ^ (3 * B3 + 20) := by ring
      omega
    have hfx_enc := fxAdd_enc_le ha hb
    dsimp only [fxAdd]
    refine ⟨lt_of_le_of_lt (Int.natAbs_add_le _ _) (by omega),
            lt_of_le_of_lt (Int.natAbs_add_le _ _) (by omega), le_trans hfx_enc (by omega)⟩
  -- List bit-length bounds
  have hu_l : (listBitEnc fxComplexEnc u).length ≤ 3 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W u hu_el
    rw [hu] at h1;
      calc _ ≤ Q * (3 * W) := le_trans h1 (Nat.mul_le_mul_left Q (by omega))
        _ = 3 * (Q * W) := by ring
  have hv0_l : (listBitEnc fxComplexEnc v0).length ≤ 3 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W v0 hv0_el
    rw [hv0] at h1;
      calc _ ≤ Q * (3 * W) := le_trans h1 (Nat.mul_le_mul_left Q (by omega))
        _ = 3 * (Q * W) := by ring
  have hv1_l : (listBitEnc fxComplexEnc v1).length ≤ 3 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W v1 hv1_el
    rw [hv1] at h1;
      calc _ ≤ Q * (3 * W) := le_trans h1 (Nat.mul_le_mul_left Q (by omega))
        _ = 3 * (Q * W) := by ring
  have hp0_l : (listBitEnc fxComplexEnc p0).length ≤ 6 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W p0 hp0_el
    rw [hp0_len] at h1;
      calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 6 * (Q * W) := by ring
  have hp1_l : (listBitEnc fxComplexEnc p1).length ≤ 6 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W p1 hp1_el
    rw [hp1_len] at h1;
      calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 6 * (Q * W) := by ring
  have hs0_l : (listBitEnc fxComplexEnc s0).length ≤ 6 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W s0 (fun z hz => le_trans (hs0_el z hz) (by omega))
    rw [List.length_map, hp0_len] at h1;
      calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 6 * (Q * W) := by ring
  have hs1_l : (listBitEnc fxComplexEnc s1).length ≤ 6 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W s1 (fun z hz => le_trans (hs1_el z hz) (by omega))
    rw [List.length_map, hp1_len] at h1;
      calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 6 * (Q * W) := by ring
  have hs1sh_l : (listBitEnc fxComplexEnc ((0, 0) :: s1)).length ≤ 7 * (Q * W) := by
    have hcons : (listBitEnc fxComplexEnc ((0, 0) :: s1)).length =
        2 * (fxComplexEnc (0, 0)).length + 2 + (listBitEnc fxComplexEnc s1).length := by
      simp [listBitEnc_length]
    omega
  have hres_l : (listBitEnc fxComplexEnc (polyMulFxScaledPairFn q)).length ≤ 10 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc (2 * W) (polyMulFxScaledPairFn q) (fun z hz => le_trans (hres_el z hz).2.2 (by omega))
    rw [hres_len] at h1;
      calc _ ≤ (2 * Q) * (5 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 10 * (Q * W) := by ring
  have hB_l : (natEnc B).length ≤ W := by omega
  have hB3_l : (natEnc B3).length ≤ W := by omega
  have hBB3_l : (nat2Enc (B, B3)).length ≤ 4 * W := by dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; omega
  have hV01_l : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (v0, v1)).length ≤ 10 * (Q * W) := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hUV_l : (pairBitEnc (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)) (u, (v0, v1))).length ≤ 17 * (Q * W) := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hin_l : (polyMulPairInEnc q).length ≤ 26 * (Q * W) := by
    dsimp only [polyMulPairInEnc, q]; rw [pairBitEnc_length]; dsimp only; omega
  -- Bound the two `tmPolyMulFx M` calls, two `tmListShiftRFx` calls, and `tmFxAddLists`!
  have hpm_arg : (Q + Q) * B3 ≤ 2 * Q * B3 := by ring_nf; exact le_rfl
  have hpm0_t : (tmPolyMulFx M).timeOf (B3, (u, v0)) ≤ 4194304 * Tp + 10 ^ 13 * (Q * W) := by
    have h0 := tmPolyMulFx_timeOf_le M (B3, (u, v0)); dsimp only at h0
    rw [hu, hv0] at h0
    have h1 : (Q + Q) * B3 = 2 * Q * B3 := by ring
    have h2 : 2 * Q * B3 ≤ 2 * (Q * W) := by
      calc 2 * Q * B3 = 2 * (Q * B3) := by ring
        _ ≤ 2 * (Q * W) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Q (by omega))
    have h3 : Q + Q ≤ Q * W := by
      calc Q + Q = Q * 2 := by ring
        _ ≤ Q * W := Nat.mul_le_mul_left Q (by omega)
    rw [h1] at h0; omega
  have hpm0_s : (tmPolyMulFx M).spaceOf (B3, (u, v0)) ≤ 160 * Sp + 10 ^ 9 * (Q * W) := by
    have h0 := tmPolyMulFx_spaceOf_le M (B3, (u, v0)); dsimp only at h0
    rw [hu, hv0] at h0
    have h1 : (Q + Q) * B3 = 2 * Q * B3 := by ring
    have h2 : 2 * Q * B3 ≤ 2 * (Q * W) := by
      calc 2 * Q * B3 = 2 * (Q * B3) := by ring
        _ ≤ 2 * (Q * W) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Q (by omega))
    have h3 : Q + Q ≤ Q * W := by
      calc Q + Q = Q * 2 := by ring
        _ ≤ Q * W := Nat.mul_le_mul_left Q (by omega)
    have h160 : 160 * Tp * maxPushCount M.tm = 160 * Sp := Nat.mul_assoc _ _ _
    rw [h1, h160] at h0; omega
  have hpm1_t : (tmPolyMulFx M).timeOf (B3, (u, v1)) ≤ 4194304 * Tp + 10 ^ 13 * (Q * W) := by
    have h0 := tmPolyMulFx_timeOf_le M (B3, (u, v1)); dsimp only at h0
    rw [hu, hv1] at h0
    have h1 : (Q + Q) * B3 = 2 * Q * B3 := by ring
    have h2 : 2 * Q * B3 ≤ 2 * (Q * W) := by
      calc 2 * Q * B3 = 2 * (Q * B3) := by ring
        _ ≤ 2 * (Q * W) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Q (by omega))
    have h3 : Q + Q ≤ Q * W := by
      calc Q + Q = Q * 2 := by ring
        _ ≤ Q * W := Nat.mul_le_mul_left Q (by omega)
    rw [h1] at h0; omega
  have hpm1_s : (tmPolyMulFx M).spaceOf (B3, (u, v1)) ≤ 160 * Sp + 10 ^ 9 * (Q * W) := by
    have h0 := tmPolyMulFx_spaceOf_le M (B3, (u, v1)); dsimp only at h0
    rw [hu, hv1] at h0
    have h1 : (Q + Q) * B3 = 2 * Q * B3 := by ring
    have h2 : 2 * Q * B3 ≤ 2 * (Q * W) := by
      calc 2 * Q * B3 = 2 * (Q * B3) := by ring
        _ ≤ 2 * (Q * W) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Q (by omega))
    have h3 : Q + Q ≤ Q * W := by
      calc Q + Q = Q * 2 := by ring
        _ ≤ Q * W := Nat.mul_le_mul_left Q (by omega)
    have h160 : 160 * Tp * maxPushCount M.tm = 160 * Sp := Nat.mul_assoc _ _ _
    rw [h1, h160] at h0; omega
  have hsh0_t : tmListShiftRFx.timeOf (B, p0) ≤ 2 * 10 ^ 6 * (Q * W) := by
    have h0 := tmListShiftRFx_timeOf_le (B, p0); dsimp only at h0; rw [hp0_len] at h0
    have h1 : (2 * Q) * (B + (natEnc B).length + 3) ≤ 2 * (Q * W) := by
      calc (2 * Q) * (B + (natEnc B).length + 3) ≤ (2 * Q) * W := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (Q * W) := by ring
    omega
  have hsh0_s : tmListShiftRFx.spaceOf (B, p0) ≤ 10 ^ 4 * (Q * W) := by
    have h0 := tmListShiftRFx_spaceOf_le (B, p0); dsimp only at h0; omega
  have hsh1_t : tmListShiftRFx.timeOf (B, p1) ≤ 2 * 10 ^ 6 * (Q * W) := by
    have h0 := tmListShiftRFx_timeOf_le (B, p1); dsimp only at h0; rw [hp1_len] at h0
    have h1 : (2 * Q) * (B + (natEnc B).length + 3) ≤ 2 * (Q * W) := by
      calc (2 * Q) * (B + (natEnc B).length + 3) ≤ (2 * Q) * W := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (Q * W) := by ring
    omega
  have hsh1_s : tmListShiftRFx.spaceOf (B, p1) ≤ 10 ^ 4 * (Q * W) := by
    have h0 := tmListShiftRFx_spaceOf_le (B, p1); dsimp only at h0; omega
  have hadd_b := hCadd (s0, (0, 0) :: s1) trivial; dsimp only at hadd_b
  have hadd_in : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (s0, (0, 0) :: s1)).length + 1 ≤ 20 * (Q * W) := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hadd_t : tmFxAddLists.timeOf (s0, (0, 0) :: s1) ≤ 20 * (Cadd * (Q * W)) := by
    calc _ ≤ Cadd * (20 * (Q * W)) := le_trans hadd_b.1 (Nat.mul_le_mul_left Cadd hadd_in)
      _ = 20 * (Cadd * (Q * W)) := by ring
  have hadd_s : tmFxAddLists.spaceOf (s0, (0, 0) :: s1) ≤ 20 * (Cadd * (Q * W)) := by
    calc _ ≤ Cadd * (20 * (Q * W)) := le_trans hadd_b.2.1 (Nat.mul_le_mul_left Cadd hadd_in)
      _ = 20 * (Cadd * (Q * W)) := by ring
  -- Chain `tmPolyMulFxScaledPair M` with flat combinators!
  let mBB3 := TM2Spec.fst nat2Enc (pairBitEnc (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mUV := TM2Spec.snd nat2Enc (pairBitEnc (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mB := TM2Spec.comp mBB3 (TM2Spec.fst natEnc natEnc)
  let mB3 := TM2Spec.comp mBB3 (TM2Spec.snd natEnc natEnc)
  let mU := TM2Spec.comp mUV (TM2Spec.fst (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mV01 := TM2Spec.comp mUV (TM2Spec.snd (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mV0 := TM2Spec.comp mV01 (TM2Spec.fst (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
  let mV1 := TM2Spec.comp mV01 (TM2Spec.snd (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
  let mP0 := TM2Spec.comp (TM2Spec.pair mB3 (TM2Spec.pair mU mV0)) (tmPolyMulFx M)
  let mP1 := TM2Spec.comp (TM2Spec.pair mB3 (TM2Spec.pair mU mV1)) (tmPolyMulFx M)
  let mS0 := TM2Spec.comp (TM2Spec.pair mB mP0) tmListShiftRFx
  let mS1 := TM2Spec.comp (TM2Spec.pair mB mP1) tmListShiftRFx
  let mZ := TM2Spec.const polyMulPairInEnc fxComplexEnc (0, 0)
  let mS1Shift := TM2Spec.comp (TM2Spec.pair mZ mS1) (tmListCons fxComplexEnc)
  have ⟨hBB3_t, hBB3_s⟩ := tm_fst_ts _ _ q hBB3_l hUV_l
  have ⟨hUV_t, hUV_s⟩ := tm_snd_ts _ _ q hBB3_l hUV_l
  have ⟨hBf_t, hBf_s⟩ := tm_fst_ts natEnc natEnc (B, B3) hB_l hB3_l
  have ⟨hB_t, hB_s⟩ := tm_comp_ts mBB3 (TM2Spec.fst _ _) q hBB3_t hBB3_s hBf_t hBf_s hin_l hBB3_l hB_l
  have ⟨hB3f_t, hB3f_s⟩ := tm_snd_ts natEnc natEnc (B, B3) hB_l hB3_l
  have ⟨hB3_t, hB3_s⟩ := tm_comp_ts mBB3 (TM2Spec.snd _ _) q hBB3_t hBB3_s hB3f_t hB3f_s hin_l hBB3_l hB3_l
  have ⟨hUf_t, hUf_s⟩ := tm_fst_ts _ _ (u, (v0, v1)) hu_l hV01_l
  have ⟨hU_t, hU_s⟩ := tm_comp_ts mUV (TM2Spec.fst _ _) q hUV_t hUV_s hUf_t hUf_s hin_l hUV_l hu_l
  have ⟨hV01f_t, hV01f_s⟩ := tm_snd_ts _ _ (u, (v0, v1)) hu_l hV01_l
  have ⟨hV01_t, hV01_s⟩ := tm_comp_ts mUV (TM2Spec.snd _ _) q hUV_t hUV_s hV01f_t hV01f_s hin_l hUV_l hV01_l
  have ⟨hV0f_t, hV0f_s⟩ := tm_fst_ts _ _ (v0, v1) hv0_l hv1_l
  have ⟨hV0_t, hV0_s⟩ := tm_comp_ts mV01 (TM2Spec.fst _ _) q hV01_t hV01_s hV0f_t hV0f_s hin_l hV01_l hv0_l
  have ⟨hV1f_t, hV1f_s⟩ := tm_snd_ts _ _ (v0, v1) hv0_l hv1_l
  have ⟨hV1_t, hV1_s⟩ := tm_comp_ts mV01 (TM2Spec.snd _ _) q hV01_t hV01_s hV1f_t hV1f_s hin_l hV01_l hv1_l
  have ⟨hUV0_t, hUV0_s, hUV0_o⟩ := tm_pair_ts mU mV0 q hU_t hU_s hV0_t hV0_s hin_l hu_l hv0_l
  have ⟨hUV1_t, hUV1_s, hUV1_o⟩ := tm_pair_ts mU mV1 q hU_t hU_s hV1_t hV1_s hin_l hu_l hv1_l
  have ⟨hI0_t, hI0_s, hI0_o⟩ := tm_pair_ts mB3 (TM2Spec.pair mU mV0) q hB3_t hB3_s hUV0_t hUV0_s hin_l hB3_l hUV0_o
  have ⟨hI1_t, hI1_s, hI1_o⟩ := tm_pair_ts mB3 (TM2Spec.pair mU mV1) q hB3_t hB3_s hUV1_t hUV1_s hin_l hB3_l hUV1_o
  have ⟨hP0_t, hP0_s⟩ := tm_comp_ts _ (tmPolyMulFx M) q hI0_t hI0_s hpm0_t hpm0_s hin_l hI0_o hp0_l
  have ⟨hP1_t, hP1_s⟩ := tm_comp_ts _ (tmPolyMulFx M) q hI1_t hI1_s hpm1_t hpm1_s hin_l hI1_o hp1_l
  have ⟨hBP0_t, hBP0_s, hBP0_o⟩ := tm_pair_ts mB mP0 q hB_t hB_s hP0_t hP0_s hin_l hB_l hp0_l
  have ⟨hBP1_t, hBP1_s, hBP1_o⟩ := tm_pair_ts mB mP1 q hB_t hB_s hP1_t hP1_s hin_l hB_l hp1_l
  have ⟨hS0_t, hS0_s⟩ := tm_comp_ts _ tmListShiftRFx q hBP0_t hBP0_s hsh0_t hsh0_s hin_l hBP0_o hs0_l
  have ⟨hS1_t, hS1_s⟩ := tm_comp_ts _ tmListShiftRFx q hBP1_t hBP1_s hsh1_t hsh1_s hin_l hBP1_o hs1_l
  have ⟨hZ_t, hZ_s⟩ := tm_const_ts polyMulPairInEnc fxComplexEnc (0, 0) q hin_l (by omega : (fxComplexEnc (0, 0)).length ≤ 5)
  have ⟨hZS1_t, hZS1_s, hZS1_o⟩ := tm_pair_ts mZ mS1 q hZ_t hZ_s hS1_t hS1_s hin_l (by omega : (fxComplexEnc (0, 0)).length ≤ 5) hs1_l
  have h1_QW : 1 ≤ Q * W := Nat.mul_pos hQ (by omega)
  have hcons_t : (tmListCons fxComplexEnc).timeOf ((0, 0), s1) ≤ 1000 * (Q * W) := by
    have h0 := tmListCons_timeOf_le fxComplexEnc ((0, 0), s1)
    have hpe := pairBitEnc_length fxComplexEnc (listBitEnc fxComplexEnc) ((0, 0), s1)
    dsimp only at h0 hpe; omega
  have hcons_s : (tmListCons fxComplexEnc).spaceOf ((0, 0), s1) ≤ 1000 * (Q * W) := by
    have h0 := tmListCons_spaceOf_le fxComplexEnc ((0, 0), s1)
    have hpe := pairBitEnc_length fxComplexEnc (listBitEnc fxComplexEnc) ((0, 0), s1)
    dsimp only at h0 hpe; omega
  have ⟨hS1S_t, hS1S_s⟩ := tm_comp_ts _ (tmListCons fxComplexEnc) q hZS1_t hZS1_s hcons_t hcons_s hin_l hZS1_o hs1sh_l
  have ⟨hPair_t, hPair_s, hPair_o⟩ := tm_pair_ts mS0 mS1Shift q hS0_t hS0_s hS1S_t hS1S_s hin_l hs0_l hs1sh_l
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair mS0 mS1Shift) tmFxAddLists q hPair_t hPair_s hadd_t hadd_s hin_l hPair_o hres_l
  have hdistT : (10 ^ 16 + 1000 * Cadd) * (Tp + Q * W) =
      10 ^ 16 * Tp + 1000 * (Cadd * Tp) + 10 ^ 16 * (Q * W) + 1000 * (Cadd * (Q * W)) := by ring
  have hdistS : (10 ^ 16 + 1000 * Cadd) * (Sp + Q * W) =
      10 ^ 16 * Sp + 1000 * (Cadd * Sp) + 10 ^ 16 * (Q * W) + 1000 * (Cadd * (Q * W)) := by ring
  refine ⟨?_, ?_, hres_len, hres_el⟩
  · unfold tmPolyMulFxScaledPair
    change (TM2Spec.comp (TM2Spec.pair mS0 mS1Shift) tmFxAddLists).timeOf q ≤ (10 ^ 16 + 1000 * Cadd) * (Tp + Q * W)
    exact le_trans hAll_t (by omega)
  · unfold tmPolyMulFxScaledPair
    change (TM2Spec.comp (TM2Spec.pair mS0 mS1Shift) tmFxAddLists).spaceOf q ≤ (10 ^ 16 + 1000 * Cadd) * (Sp + Q * W)
    exact le_trans hAll_s (by omega)

attribute [irreducible] tmPolyMulFxScaledPair

/-! ## Section 5: `tmConvStage2NodePair M` and `tmConvStage2Accum M` -/

abbrev Stage2Ctx := ConvParams × ℕ
abbrev stage2CtxEnc : Stage2Ctx → List Bool := pairBitEnc convParamsEnc natEnc
abbrev Stage2NodeData := (List ℕ × List FxComplex) × (List ℕ × List FxComplex)
abbrev stage2NodeDataEnc : Stage2NodeData → List Bool :=
  pairBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc))
    (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc))
abbrev Stage2AlphaFoldSt := (Stage2Ctx × List (ℕ × FxComplex)) × List FxComplex
abbrev stage2AlphaFoldStEnc : Stage2AlphaFoldSt → List Bool :=
  pairBitEnc (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc)

/-- Step function for folding over `(α, U_α)` inside `tmConvStage2NodePair M`. -/
def stage2AlphaFoldStep (q : Stage2AlphaFoldSt × (ℕ × List FxComplex)) : Stage2AlphaFoldSt :=
  let ctx := q.1.1.1; let vPairs := q.1.1.2; let acc := q.1.2
  let cp := ctx.1; let t := ctx.2
  let vCtx : Stage2VCtx := (((cpW1 cp, cpQ cp), (cpB1 cp, cpR2 cp)), ((cpPf2 cp, t), q.2.1))
  let v01 := stage2BuildV01 vCtx vPairs
  let prod := polyMulFxScaledPairFn ((cpB cp, cpB3 cp), (q.2.2, v01))
  ((ctx, vPairs), fxAddLists (acc, prod))

noncomputable def tmStage2AlphaFoldStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc)))
      stage2AlphaFoldStEnc stage2AlphaFoldStep :=
  let mSt := TM2Spec.fst stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc))
  let mAU := TM2Spec.snd stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc))
  let mCV := TM2Spec.comp mSt (TM2Spec.fst (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc))
  let mAcc := TM2Spec.comp mSt (TM2Spec.snd (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc))
  let mCtx := TM2Spec.comp mCV (TM2Spec.fst stage2CtxEnc (listBitEnc natFxEnc))
  let mVP := TM2Spec.comp mCV (TM2Spec.snd stage2CtxEnc (listBitEnc natFxEnc))
  let mCp := TM2Spec.comp mCtx (TM2Spec.fst convParamsEnc natEnc)
  let mT := TM2Spec.comp mCtx (TM2Spec.snd convParamsEnc natEnc)
  let mAlpha := TM2Spec.comp mAU (TM2Spec.fst natEnc (listBitEnc fxComplexEnc))
  let mU := TM2Spec.comp mAU (TM2Spec.snd natEnc (listBitEnc fxComplexEnc))
  let mW1 := TM2Spec.comp mCp tmCpW1; let mQ := TM2Spec.comp mCp tmCpQ
  let mB1 := TM2Spec.comp mCp tmCpB1; let mR2 := TM2Spec.comp mCp tmCpR2
  let mPf2 := TM2Spec.comp mCp tmCpPf2; let mB := TM2Spec.comp mCp tmCpB
  let mB3 := TM2Spec.comp mCp tmCpB3
  let mVCtx := TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mW1 mQ) (TM2Spec.pair mB1 mR2))
    (TM2Spec.pair (TM2Spec.pair mPf2 mT) mAlpha)
  let mV01 := TM2Spec.comp (TM2Spec.pair mVCtx mVP) tmStage2BuildV01
  let mProd := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mB mB3) (TM2Spec.pair mU mV01)) (tmPolyMulFxScaledPair M)
  let mNewAcc := TM2Spec.comp (TM2Spec.pair mAcc mProd) tmFxAddLists
  tmSpecCongr (TM2Spec.pair mCV mNewAcc) (fun _ => rfl)

/-- Helper 1 for `tmConvStage2NodePair`: computes `alphaUs` (`(α, U_α)` list) for one node. -/
private noncomputable def tmNodeAlphaUs
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc stage2CtxEnc stage2NodeDataEnc)
      (listBitEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc)))
      (fun p =>
        let Q := cpQ p.1.1
        let alphas := stage2PackUTags Q p.2.1.1
        let uFlat := stage2PackUFlat Q (p.2.1.1.zip p.2.1.2)
        alphas.zip (chunkExactFast alphas.length Q uFlat)) :=
  let mCtx := TM2Spec.fst stage2CtxEnc stage2NodeDataEnc
  let mData := TM2Spec.snd stage2CtxEnc stage2NodeDataEnc
  let mCp := TM2Spec.comp mCtx (TM2Spec.fst convParamsEnc natEnc)
  let mQ := TM2Spec.comp mCp tmCpQ
  let mUD := TM2Spec.comp mData (TM2Spec.fst (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc))
    (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc)))
  let mUTags := TM2Spec.comp mUD (TM2Spec.fst (listBitEnc natEnc) (listBitEnc fxComplexEnc))
  let mAlphas := TM2Spec.comp (TM2Spec.pair mQ mUTags) tmStage2PackUTags
  let mR1 := TM2Spec.comp mAlphas (tmListLen natEnc)
  let mUPairs := TM2Spec.comp mUD (tmZipList natEnc fxComplexEnc)
  let mUFlat := TM2Spec.comp (TM2Spec.pair mQ mUPairs) tmStage2PackUFlat
  let mUPolys := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR1 mQ) mUFlat) (tmListChunkFast fxComplexEnc M)
  TM2Spec.comp (TM2Spec.pair mAlphas mUPolys) (tmZipList natEnc (listBitEnc fxComplexEnc))

/-- Helper 2 for `tmConvStage2NodePair`: computes initial fold state `((ctx, vPairs), replicate (Q+Q) (0,0))`. -/
private noncomputable def tmNodeInitSt :
    TM2Spec (pairBitEnc stage2CtxEnc stage2NodeDataEnc) stage2AlphaFoldStEnc
      (fun p => ((p.1, p.2.2.1.zip p.2.2.2), List.replicate (cpQ p.1.1 + cpQ p.1.1) ((0, 0) : FxComplex))) :=
  let mCtx := TM2Spec.fst stage2CtxEnc stage2NodeDataEnc
  let mData := TM2Spec.snd stage2CtxEnc stage2NodeDataEnc
  let mCp := TM2Spec.comp mCtx (TM2Spec.fst convParamsEnc natEnc)
  let mQ := TM2Spec.comp mCp tmCpQ
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let mVD := TM2Spec.comp mData (TM2Spec.snd (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc))
    (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc)))
  let mVPairs := TM2Spec.comp mVD (tmZipList natEnc fxComplexEnc)
  let mZ := TM2Spec.const (pairBitEnc stage2CtxEnc stage2NodeDataEnc) fxComplexEnc (0, 0)
  let mZ0 := TM2Spec.comp (TM2Spec.pair m2Q mZ) (tmReplicate fxComplexEnc)
  TM2Spec.pair (TM2Spec.pair mCtx mVPairs) mZ0

/-- `tmConvStage2NodePair M`: computes `Z_{t, k}^{(q)}` (length `2 * Q`) for one pair `q` at one node `k`. -/
noncomputable def tmConvStage2NodePair
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc stage2CtxEnc stage2NodeDataEnc) (listBitEnc fxComplexEnc)
      (fun p => stage2NodePairFn p.1 p.2) :=
  let mFold := TM2Spec.comp (TM2Spec.pair tmNodeInitSt (tmNodeAlphaUs M))
    (tmListFoldl stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc))
      stage2AlphaFoldStep (tmStage2AlphaFoldStep M))
  tmSpecCongr (TM2Spec.comp mFold (TM2Spec.snd (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc)))
    (fun p => by
      dsimp only [stage2NodePairFn]
      have h2q : cpQ p.1.1 + cpQ p.1.1 = 2 * cpQ p.1.1 := by omega
      rw [h2q]
      have hgen : ∀ (xs : List (ℕ × List FxComplex)) (cv : Stage2Ctx × List (ℕ × FxComplex)) (acc : List FxComplex),
          (xs.foldl (fun st au => stage2AlphaFoldStep (st, au)) (cv, acc)).2 =
            xs.foldl (fun a au =>
              let vCtx : Stage2VCtx := (((cpW1 cv.1.1, cpQ cv.1.1), (cpB1 cv.1.1, cpR2 cv.1.1)), ((cpPf2 cv.1.1, cv.1.2), au.1))
              fxAddLists (a, polyMulFxScaledPairFn ((cpB cv.1.1, cpB3 cv.1.1), (au.2, stage2BuildV01 vCtx cv.2)))) acc := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons x rest ih => intro cv acc; simp only [List.foldl_cons, stage2AlphaFoldStep]; exact ih cv _
      exact hgen _ _ _)

/-- Row-update step for `tmConvStage2Accum M` (constant state `((ctx, uTags), vTags)`). -/
abbrev Stage2NodeCtx := (Stage2Ctx × List ℕ) × List ℕ
abbrev stage2NodeCtxEnc : Stage2NodeCtx → List Bool :=
  pairBitEnc (pairBitEnc stage2CtxEnc (listBitEnc natEnc)) (listBitEnc natEnc)
abbrev Stage2NodeItem := List FxComplex × (List FxComplex × List FxComplex)
abbrev stage2NodeItemEnc : Stage2NodeItem → List Bool :=
  pairBitEnc (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))

noncomputable def tmStage2NodeUpdateStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc stage2NodeCtxEnc stage2NodeItemEnc)
      (pairBitEnc stage2NodeCtxEnc (listBitEnc fxComplexEnc))
      (fun q => (q.1, fxAddLists (q.2.1, stage2NodePairFn q.1.1.1 ((q.1.1.2, q.2.2.1), (q.1.2, q.2.2.2))))) :=
  let mNC := TM2Spec.fst stage2NodeCtxEnc stage2NodeItemEnc
  let mIt := TM2Spec.snd stage2NodeCtxEnc stage2NodeItemEnc
  let mCtxUT := TM2Spec.comp mNC (TM2Spec.fst (pairBitEnc stage2CtxEnc (listBitEnc natEnc)) (listBitEnc natEnc))
  let mVTags := TM2Spec.comp mNC (TM2Spec.snd (pairBitEnc stage2CtxEnc (listBitEnc natEnc)) (listBitEnc natEnc))
  let mCtx := TM2Spec.comp mCtxUT (TM2Spec.fst stage2CtxEnc (listBitEnc natEnc))
  let mUTags := TM2Spec.comp mCtxUT (TM2Spec.snd stage2CtxEnc (listBitEnc natEnc))
  let mCur := TM2Spec.comp mIt (TM2Spec.fst (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mUV := TM2Spec.comp mIt (TM2Spec.snd (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mUSl := TM2Spec.comp mUV (TM2Spec.fst (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
  let mVSl := TM2Spec.comp mUV (TM2Spec.snd (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
  let mNode := TM2Spec.comp (TM2Spec.pair mCtx (TM2Spec.pair (TM2Spec.pair mUTags mUSl) (TM2Spec.pair mVTags mVSl)))
    (tmConvStage2NodePair M)
  tmSpecCongr (TM2Spec.pair mNC (TM2Spec.comp (TM2Spec.pair mCur mNode) tmFxAddLists)) (fun _ => rfl)

/-- Outer pair-fold step for `tmConvStage2Accum M`. -/
abbrev Stage2AccumSt := Stage2Ctx × List (List FxComplex)
abbrev stage2AccumStEnc : Stage2AccumSt → List Bool :=
  pairBitEnc stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc))

def stage2AccumStep (q : Stage2AccumSt × Stage1PairOut) : Stage2AccumSt :=
  let ctx := q.1.1; let Zmat := q.1.2; let sp := q.2
  (ctx, (Zmat.zip (sp.1.2.zip sp.2.2)).map fun item =>
    fxAddLists (item.1, stage2NodePairFn ctx ((sp.1.1, item.2.1), (sp.2.1, item.2.2))))

noncomputable def tmStage2AccumStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc stage2AccumStEnc stage1PairOutEnc) stage2AccumStEnc stage2AccumStep :=
  let mSt := TM2Spec.fst stage2AccumStEnc stage1PairOutEnc
  let mSP := TM2Spec.snd stage2AccumStEnc stage1PairOutEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc)))
  let mZmat := TM2Spec.comp mSt (TM2Spec.snd stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc)))
  let mH1 := TM2Spec.comp mSP (TM2Spec.fst stage1HalfOutEnc stage1HalfOutEnc)
  let mH2 := TM2Spec.comp mSP (TM2Spec.snd stage1HalfOutEnc stage1HalfOutEnc)
  let mUTags := TM2Spec.comp mH1 (TM2Spec.fst (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc)))
  let mUSlices := TM2Spec.comp mH1 (TM2Spec.snd (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc)))
  let mVTags := TM2Spec.comp mH2 (TM2Spec.fst (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc)))
  let mVSlices := TM2Spec.comp mH2 (TM2Spec.snd (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc)))
  let mNC := TM2Spec.pair (TM2Spec.pair mCtx mUTags) mVTags
  let mUVSl := TM2Spec.comp (TM2Spec.pair mUSlices mVSlices)
    (tmZipList (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
  let mItems := TM2Spec.comp (TM2Spec.pair mZmat mUVSl)
    (tmZipList (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
  let mNewZ := TM2Spec.comp (TM2Spec.pair mNC mItems)
    (tmListScanMap stage2NodeCtxEnc stage2NodeItemEnc (listBitEnc fxComplexEnc) _ (tmStage2NodeUpdateStep M))
  tmSpecCongr (TM2Spec.pair mCtx mNewZ) (fun q => by
    dsimp only [stage2AccumStep]
    rw [listScanMap_constState_eq (fun (ctx : Stage2NodeCtx) (it : Stage2NodeItem) =>
      fxAddLists (it.1, stage2NodePairFn ctx.1.1 ((ctx.1.2, it.2.1), (ctx.2, it.2.2))))])

/-- **`tmConvStage2Accum M` (Lemma 9 & Remark 4 Stage 2):**
Accumulates `Z_{t, k}(X)` across `K` Stage-1 pair evaluations for channel `t` on `Turing.FinTM2`. -/
noncomputable def tmConvStage2Accum
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc stage2CtxEnc (listBitEnc stage1PairOutEnc)) (listBitEnc (listBitEnc fxComplexEnc))
      (fun p => stage2AccumFn p.1 p.2) :=
  let mCtx := TM2Spec.fst stage2CtxEnc (listBitEnc stage1PairOutEnc)
  let mSPs := TM2Spec.snd stage2CtxEnc (listBitEnc stage1PairOutEnc)
  let mCp := TM2Spec.comp mCtx (TM2Spec.fst convParamsEnc natEnc)
  let mQ := TM2Spec.comp mCp tmCpQ
  let mJ := TM2Spec.comp mCp tmCpJ
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let mZ := TM2Spec.const (pairBitEnc stage2CtxEnc (listBitEnc stage1PairOutEnc)) fxComplexEnc (0, 0)
  let mRow0 := TM2Spec.comp (TM2Spec.pair m2Q mZ) (tmReplicate fxComplexEnc)
  let mZ0 := TM2Spec.comp (TM2Spec.pair mJ mRow0) (tmReplicate (listBitEnc fxComplexEnc))
  let mFold := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCtx mZ0) mSPs)
    (tmListFoldl stage2AccumStEnc stage1PairOutEnc stage2AccumStep (tmStage2AccumStep M))
  tmSpecCongr (TM2Spec.comp mFold (TM2Spec.snd stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc))))
    (fun p => by
      dsimp only [stage2AccumFn]
      have h2q : cpQ p.1.1 + cpQ p.1.1 = 2 * cpQ p.1.1 := by omega
      rw [h2q]
      have hgen : ∀ (sps : List Stage1PairOut) (ctx : Stage2Ctx) (Z0 : List (List FxComplex)),
          (sps.foldl (fun st sp => stage2AccumStep (st, sp)) (ctx, Z0)).2 =
            sps.foldl (fun Zmat sp =>
              (Zmat.zip (sp.1.2.zip sp.2.2)).map fun item =>
                fxAddLists (item.1, stage2NodePairFn ctx ((sp.1.1, item.2.1), (sp.2.1, item.2.2)))) Z0 := by
        intro sps; induction sps with
        | nil => intro _ _; rfl
        | cons sp rest ih => intro ctx Z0; simp only [List.foldl_cons, stage2AccumStep]; exact ih ctx _
      exact hgen _ _ _)

attribute [local irreducible] tmReplicate tmZipList tmListLen tmListFoldl tmListScanMap tmCpJ

set_option maxHeartbeats 600000 in
/-- Helper: bit-length bound for `stage2AlphaFoldStep`. -/
lemma tmStage2AlphaFoldStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (t α : ℕ) (vPairs : List (ℕ × FxComplex))
      (acc u : List FxComplex) (A W : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → α < cpW1 cp →
      u.length = cpQ cp → acc.length = 2 * cpQ cp →
      (convParamsEnc cp).length + (natEnc t).length + cpB cp + cpB3 cp + 6 * cpB3 cp + 80 ≤ W →
      3 * (natEnc (cpW1 cp * A)).length + 20 ≤ W →
      (vPairs.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ vPairs, p.1 < cpW3 cp ∧ (natEnc p.1).length ≤ W ∧ p.2.1.natAbs ≤ A ∧ p.2.2.natAbs ≤ A) →
      (∀ z ∈ u, (fxComplexEnc z).length ≤ W) →
      (∀ z ∈ acc, (fxComplexEnc z).length ≤ W) →
      let q : Stage2AlphaFoldSt × (ℕ × List FxComplex) := ((((cp, t), vPairs), acc), (α, u))
      let res := stage2AlphaFoldStep q
      let Q := cpQ cp; let B3 := cpB3 cp; let ch := stage2ChCost (cpW1 cp) (cpR2 cp) (cpPf2 cp) t
      (tmStage2AlphaFoldStep M).timeOf q ≤
        C * (mulTimeBound M (2 * Q * B3) + Q * W + (vPairs.length + 1) * (W ^ 2 + ch)) ∧
      (tmStage2AlphaFoldStep M).spaceOf q ≤
        C * (mulTimeBound M (2 * Q * B3) * maxPushCount M.tm + (vPairs.length + Q + 1) * W) ∧
      res.2.length = 2 * Q ∧
      (∀ r < 2 * Q,
        (res.2.getD r (0, 0)).1.natAbs ≤ (acc.getD r (0, 0)).1.natAbs + 2 ^ (3 * B3 + 24) ∧
        (res.2.getD r (0, 0)).2.natAbs ≤ (acc.getD r (0, 0)).2.natAbs + 2 ^ (3 * B3 + 24)) := by
  obtain ⟨Cv, hCv⟩ := tmStage2BuildV01_bounds
  obtain ⟨Cpm, hCpm⟩ := tmPolyMulFxScaledPair_bounds M
  obtain ⟨Cadd, hCadd⟩ := hasTSO_tmFxAddLists
  obtain ⟨Cw1, hCw1⟩ := isLinM_tmCpW1; obtain ⟨Cq, hCq⟩ := isLinM_tmCpQ
  obtain ⟨Cb1, hCb1⟩ := isLinM_tmCpB1; obtain ⟨Cr2, hCr2⟩ := isLinM_tmCpR2
  obtain ⟨Cpf2, hCpf2⟩ := isLinM_tmCpPf2; obtain ⟨Cb, hCb⟩ := isLinM_tmCpB
  obtain ⟨Cb3, hCb3⟩ := isLinM_tmCpB3
  let Cbase := Cv + Cpm + Cadd + Cw1 + Cq + Cb1 + Cr2 + Cpf2 + Cb + Cb3 + 1
  refine ⟨10 ^ 10 * Cbase, fun cp t α vPairs acc u A W hW1 hQ hα hu hacc hW hMA hvpw hv hu_el hacc_el => ?_⟩
  set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp; set R2 := cpR2 cp
  set Pf2 := cpPf2 cp; set B := cpB cp; set B3 := cpB3 cp
  set N := vPairs.length; set ch := stage2ChCost W1 R2 Pf2 t
  set Tp := mulTimeBound M (2 * Q * B3); set Sp := Tp * maxPushCount M.tm
  set BT := Tp + Q * W + (N + 1) * (W ^ 2 + ch)
  set BS := Sp + (N + Q + 1) * W
  set q : Stage2AlphaFoldSt × (ℕ × List FxComplex) := ((((cp, t), vPairs), acc), (α, u))
  have hW_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
      _ = W ^ 2 := (sq W).symm
  have hQ_W : W ≤ Q * W := Nat.le_mul_of_pos_left W hQ
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (by omega)) (by omega : (N + Q + 1) * W ≤ BS)
  have hQW_BS : Q * W ≤ BS := le_trans (Nat.mul_le_mul_right W (by omega : Q ≤ N + Q + 1)) (by omega : (N + Q + 1) * W ≤ BS)
  have hNW_BS : (N + 1) * W ≤ BS := le_trans (Nat.mul_le_mul_right W (by omega : N + 1 ≤ N + Q + 1)) (by omega : (N + Q + 1) * W ≤ BS)
  have hNQW_BT : (N + Q + 1) * W ≤ BT := by
    have h1 : (N + 1) * W ≤ (N + 1) * (W ^ 2 + ch) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (N + Q + 1) * W = (N + 1) * W + Q * W := by ring
    omega
  have hW_BT : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W (by omega)) hNQW_BT
  have hcp_l : (convParamsEnc cp).length ≤ W := by omega
  have hcp_parts : (natEnc W1).length + (natEnc Q).length + (natEnc B1).length + (natEnc R2).length +
      (natEnc Pf2).length + (natEnc B).length + (natEnc B3).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, W1, Q, B1, R2, Pf2, B, B3,
      cpW1, cpQ, cpB1, cpR2, cpPf2, cpB, cpB3]
    simp only [pairBitEnc_length]; omega
  have hα_l : (natEnc α).length ≤ (natEnc W1).length := natEnc_length_mono (le_of_lt hα)
  have ht_l : (natEnc t).length ≤ W := by omega
  set vCtx : Stage2VCtx := (((W1, Q), (B1, R2)), ((Pf2, t), α))
  have hvCtx_l : (stage2VCtxEnc vCtx).length + 20 ≤ 20 * W := by
    dsimp only [stage2VCtxEnc, vCtx, nat2Enc]; simp only [pairBitEnc_length]; omega
  -- Use `W' = 20 * W` for `tmStage2BuildV01` so `(stage2VCtxEnc vCtx).length + 20 ≤ W'` holds unconditionally!
  -- Actually even cleaner: `(stage2VCtxEnc vCtx).length ≤ 16 * ((natEnc W1).length + ... + (natEnc t).length) + 40`,
  -- wait: `hW` has `(convParamsEnc cp).length`, and `stage2VCtxEnc vCtx` has `pairBitEnc` doubling!
  -- Let's check: `stage2VCtxEnc` = `pair (pair (pair W1 Q) (pair B1 R2)) (pair (pair Pf2 t) α)`,
  -- max depth 3, so coeff of each field is `≤ 8`! With `W1' := 20 * W`, `W1' ^ 2 = 400 * W ^ 2`!
  have hv_b := hCv W1 Q B1 R2 Pf2 t α vPairs A (20 * W) hW1 hQ hα hvCtx_l (by omega) hvpw
    (fun p hp => by obtain ⟨h1, h2, h3, h4⟩ := hv p hp; exact ⟨h1, by omega, h3, h4⟩)
  dsimp only at hv_b
  set v01 := stage2BuildV01 vCtx vPairs
  have hv0_el : ∀ z ∈ v01.1, (fxComplexEnc z).length ≤ W := fun z hz => by
    obtain ⟨a1, a2, _⟩ := hv_b.2.2.2.2.1 z hz
    exact le_trans (fxComplexEnc_length_of_natAbs_le a1 a2) (by omega)
  have hv1_el : ∀ z ∈ v01.2, (fxComplexEnc z).length ≤ W := fun z hz => by
    obtain ⟨a1, a2, _⟩ := hv_b.2.2.2.2.2 z hz
    exact le_trans (fxComplexEnc_length_of_natAbs_le a1 a2) (by omega)
  have hpm_b := hCpm B B3 Q u v01.1 v01.2 W hQ hu hv_b.2.2.1 hv_b.2.2.2.1 (by omega) hu_el hv0_el hv1_el
  dsimp only at hpm_b
  set prod := polyMulFxScaledPairFn ((B, B3), (u, v01))
  have hprod_el : ∀ z ∈ prod, (fxComplexEnc z).length ≤ W := fun z hz => le_trans (hpm_b.2.2.2 z hz).2.2 (by omega)
  have hnewAcc_len : (fxAddLists (acc, prod)).length = 2 * Q := by
    rw [fxAddLists_length, hacc, hpm_b.2.2.1]; omega
  have hnewAcc_el : ∀ z ∈ fxAddLists (acc, prod), (fxComplexEnc z).length ≤ 3 * W := by
    intro z hz; dsimp only [fxAddLists] at hz
    rcases List.mem_map.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    have ha := hacc_el a (List.of_mem_zip hab).1
    have hb := hprod_el b (List.of_mem_zip hab).2
    exact le_trans (fxAdd_enc_le ha hb) (by omega)
  -- Encoded bit-lengths
  have hctx_l : (stage2CtxEnc (cp, t)).length ≤ 4 * W := by dsimp only [stage2CtxEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have hvp_l : (listBitEnc natFxEnc vPairs).length ≤ 10 * ((N + Q + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natFxEnc (4 * W) vPairs (fun p hp => by
      obtain ⟨_, h2, h3, h4⟩ := hv p hp
      have hA_le : A ≤ W1 * A := Nat.le_mul_of_pos_left A hW1
      have hfx := le_trans (fxComplexEnc_length_of_natAbs_le (le_trans h3 hA_le) (le_trans h4 hA_le)) (by omega : 3 * (natEnc (W1 * A)).length + 8 ≤ W)
      dsimp only [natFxEnc]; rw [pairBitEnc_length]; omega)
    calc _ ≤ N * (2 * (4 * W) + 2) := h1
      _ ≤ (N + Q + 1) * (10 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 10 * ((N + Q + 1) * W) := by ring
  have hcv_l : (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc) ((cp, t), vPairs)).length ≤ 20 * ((N + Q + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only
    have : W ≤ (N + Q + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
  have hacc_l : (listBitEnc fxComplexEnc acc).length ≤ 6 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W acc hacc_el
    rw [hacc] at h1;
      calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 6 * (Q * W) := by ring
  have hu_l : (listBitEnc fxComplexEnc u).length ≤ 3 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W u hu_el
    rw [hu] at h1;
      calc _ ≤ Q * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 3 * (Q * W) := by ring
  have hv0_l : (listBitEnc fxComplexEnc v01.1).length ≤ 3 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W v01.1 hv0_el
    rw [hv_b.2.2.1] at h1;
      calc _ ≤ Q * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 3 * (Q * W) := by ring
  have hv1_l : (listBitEnc fxComplexEnc v01.2).length ≤ 3 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W v01.2 hv1_el
    rw [hv_b.2.2.2.1] at h1;
      calc _ ≤ Q * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 3 * (Q * W) := by ring
  have hv01_l : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) v01).length ≤ 10 * (Q * W) := by
    rw [pairBitEnc_length]; omega
  have hprod_l : (listBitEnc fxComplexEnc prod).length ≤ 6 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W prod hprod_el
    rw [hpm_b.2.2.1] at h1;
      calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 6 * (Q * W) := by ring
  have hnewAcc_l : (listBitEnc fxComplexEnc (fxAddLists (acc, prod))).length ≤ 14 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc (3 * W) (fxAddLists (acc, prod)) hnewAcc_el
    rw [hnewAcc_len] at h1;
      calc _ ≤ (2 * Q) * (7 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 14 * (Q * W) := by ring
  have hst_l : (stage2AlphaFoldStEnc (((cp, t), vPairs), acc)).length ≤ 50 * ((N + Q + 1) * W) := by
    dsimp only [stage2AlphaFoldStEnc]; rw [pairBitEnc_length]; dsimp only
    have h1 : Q * W ≤ (N + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
    have h2 : W ≤ (N + Q + 1) * W := Nat.le_mul_of_pos_left W (by omega)
    omega
  have hau_l : (pairBitEnc natEnc (listBitEnc fxComplexEnc) (α, u)).length ≤ 6 * (Q * W) := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hin_l : (pairBitEnc stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc)) q).length ≤ 110 * ((N + Q + 1) * W) := by
    dsimp only [q]; rw [pairBitEnc_length]; dsimp only
    have h1 : Q * W ≤ (N + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
    have h2 : W ≤ (N + Q + 1) * W := Nat.le_mul_of_pos_left W (by omega)
    omega
  -- Bounds on the 3 subroutines (`tmStage2BuildV01`, `tmPolyMulFxScaledPair M`, `tmFxAddLists`)
  have hCv_BT : Cv * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
  have hCv_BS : Cv * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
  have hCpm_BT : Cpm * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
  have hCpm_BS : Cpm * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
  have hCadd_BT : Cadd * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
  have hCadd_BS : Cadd * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
  have h1_BT : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT (by omega)
  have h1_BS : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hv_t : tmStage2BuildV01.timeOf (vCtx, vPairs) ≤ 400 * (Cbase * BT) := by
    have harg : (N + 1) * ((20 * W) ^ 2 + ch) + Q * (20 * W) ≤ 400 * BT := by
      have ha : (N + 1) * ((20 * W) ^ 2 + ch) ≤ 400 * ((N + 1) * (W ^ 2 + ch)) := by
        have hsq20 : (20 * W) ^ 2 = 400 * W ^ 2 := by ring
        have : (20 * W) ^ 2 + ch ≤ 400 * (W ^ 2 + ch) := by rw [hsq20]; omega
        calc _ ≤ (N + 1) * (400 * (W ^ 2 + ch)) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      have hb : Q * (20 * W) = 20 * (Q * W) := by ring
      omega
    calc _ ≤ Cv * (400 * BT) := le_trans hv_b.1 (Nat.mul_le_mul_left Cv harg)
      _ = 400 * (Cv * BT) := by ring
      _ ≤ 400 * (Cbase * BT) := Nat.mul_le_mul_left 400 hCv_BT
  have hv_s : tmStage2BuildV01.spaceOf (vCtx, vPairs) ≤ 20 * (Cbase * BS) := by
    have harg : (N + Q + 1) * (20 * W) = 20 * ((N + Q + 1) * W) := by ring
    calc _ ≤ Cv * (20 * BS) := le_trans hv_b.2.1 (Nat.mul_le_mul_left Cv (by rw [harg]; omega))
      _ = 20 * (Cv * BS) := by ring
      _ ≤ 20 * (Cbase * BS) := Nat.mul_le_mul_left 20 hCv_BS
  have hQW_NQW : Q * W ≤ (N + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
  have hpm_t : (tmPolyMulFxScaledPair M).timeOf ((B, B3), (u, v01)) ≤ Cbase * BT :=
    le_trans hpm_b.1 (le_trans (Nat.mul_le_mul_left Cpm (by omega)) hCpm_BT)
  have hpm_s : (tmPolyMulFxScaledPair M).spaceOf ((B, B3), (u, v01)) ≤ Cbase * BS :=
    le_trans hpm_b.2.1 (le_trans (Nat.mul_le_mul_left Cpm (Nat.add_le_add_left hQW_NQW Sp)) hCpm_BS)
  have hadd_b := hCadd (acc, prod) trivial; dsimp only at hadd_b
  have hadd_in : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (acc, prod)).length + 1 ≤ 20 * (Q * W) := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hadd_in_BT : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (acc, prod)).length + 1 ≤ 20 * BT :=
    le_trans hadd_in (Nat.mul_le_mul_left 20 (by omega))
  have hadd_in_BS : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (acc, prod)).length + 1 ≤ 20 * BS :=
    le_trans hadd_in (Nat.mul_le_mul_left 20 hQW_BS)
  have hadd_t : tmFxAddLists.timeOf (acc, prod) ≤ 20 * (Cbase * BT) :=
    le_trans hadd_b.1 (le_trans (Nat.mul_le_mul_left Cadd hadd_in_BT) (by
      calc Cadd * (20 * BT) = 20 * (Cadd * BT) := by ring
        _ ≤ 20 * (Cbase * BT) := Nat.mul_le_mul_left 20 hCadd_BT))
  have hadd_s : tmFxAddLists.spaceOf (acc, prod) ≤ 20 * (Cbase * BS) :=
    le_trans hadd_b.2.1 (le_trans (Nat.mul_le_mul_left Cadd hadd_in_BS) (by
      calc Cadd * (20 * BS) = 20 * (Cadd * BS) := by ring
        _ ≤ 20 * (Cbase * BS) := Nat.mul_le_mul_left 20 hCadd_BS))
  -- Chain `tmStage2AlphaFoldStep M` using flat combinators!
  let mSt := TM2Spec.fst stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc))
  let mAU := TM2Spec.snd stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc))
  let mCV := TM2Spec.comp mSt (TM2Spec.fst (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc))
  let mAcc := TM2Spec.comp mSt (TM2Spec.snd (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc))
  let mCtx := TM2Spec.comp mCV (TM2Spec.fst stage2CtxEnc (listBitEnc natFxEnc))
  let mVP := TM2Spec.comp mCV (TM2Spec.snd stage2CtxEnc (listBitEnc natFxEnc))
  let mCp := TM2Spec.comp mCtx (TM2Spec.fst convParamsEnc natEnc)
  let mT := TM2Spec.comp mCtx (TM2Spec.snd convParamsEnc natEnc)
  let mAlpha := TM2Spec.comp mAU (TM2Spec.fst natEnc (listBitEnc fxComplexEnc))
  let mU := TM2Spec.comp mAU (TM2Spec.snd natEnc (listBitEnc fxComplexEnc))
  let mW1 := TM2Spec.comp mCp tmCpW1; let mQ := TM2Spec.comp mCp tmCpQ
  let mB1 := TM2Spec.comp mCp tmCpB1; let mR2 := TM2Spec.comp mCp tmCpR2
  let mPf2 := TM2Spec.comp mCp tmCpPf2; let mB := TM2Spec.comp mCp tmCpB
  let mB3 := TM2Spec.comp mCp tmCpB3
  let mVCtx := TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mW1 mQ) (TM2Spec.pair mB1 mR2))
    (TM2Spec.pair (TM2Spec.pair mPf2 mT) mAlpha)
  let mV01 := TM2Spec.comp (TM2Spec.pair mVCtx mVP) tmStage2BuildV01
  let mProd := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mB mB3) (TM2Spec.pair mU mV01)) (tmPolyMulFxScaledPair M)
  let mNewAcc := TM2Spec.comp (TM2Spec.pair mAcc mProd) tmFxAddLists
  have ⟨hSt_t, hSt_s⟩ := tm_fst_ts _ _ q hst_l hau_l
  have ⟨hAU_t, hAU_s⟩ := tm_snd_ts _ _ q hst_l hau_l
  have ⟨hCVf_t, hCVf_s⟩ := tm_fst_ts _ _ (((cp, t), vPairs), acc) hcv_l hacc_l
  have ⟨hCV_t, hCV_s⟩ := tm_comp_ts mSt (TM2Spec.fst _ _) q hSt_t hSt_s hCVf_t hCVf_s hin_l hst_l hcv_l
  have ⟨hAccf_t, hAccf_s⟩ := tm_snd_ts _ _ (((cp, t), vPairs), acc) hcv_l hacc_l
  have ⟨hAcc_t, hAcc_s⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) q hSt_t hSt_s hAccf_t hAccf_s hin_l hst_l hacc_l
  have ⟨hCtxf_t, hCtxf_s⟩ := tm_fst_ts _ _ ((cp, t), vPairs) hctx_l hvp_l
  have ⟨hCtx_t, hCtx_s⟩ := tm_comp_ts mCV (TM2Spec.fst _ _) q hCV_t hCV_s hCtxf_t hCtxf_s hin_l hcv_l hctx_l
  have ⟨hVPf_t, hVPf_s⟩ := tm_snd_ts _ _ ((cp, t), vPairs) hctx_l hvp_l
  have ⟨hVP_t, hVP_s⟩ := tm_comp_ts mCV (TM2Spec.snd _ _) q hCV_t hCV_s hVPf_t hVPf_s hin_l hcv_l hvp_l
  have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc natEnc (cp, t) hcp_l ht_l
  have ⟨hCp_t, hCp_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCtx_t hCtx_s hCpf_t hCpf_s hin_l hctx_l hcp_l
  have ⟨hTf_t, hTf_s⟩ := tm_snd_ts convParamsEnc natEnc (cp, t) hcp_l ht_l
  have ⟨hT_t, hT_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCtx_t hCtx_s hTf_t hTf_s hin_l hctx_l ht_l
  have hα_l' : (natEnc α).length ≤ W := by omega
  have ⟨hAf_t, hAf_s⟩ := tm_fst_ts natEnc (listBitEnc fxComplexEnc) (α, u) hα_l' hu_l
  have ⟨hA_t, hA_s⟩ := tm_comp_ts mAU (TM2Spec.fst _ _) q hAU_t hAU_s hAf_t hAf_s hin_l hau_l hα_l'
  have ⟨hUf_t, hUf_s⟩ := tm_snd_ts natEnc (listBitEnc fxComplexEnc) (α, u) hα_l' hu_l
  have ⟨hU_t, hU_s⟩ := tm_comp_ts mAU (TM2Spec.snd _ _) q hAU_t hAU_s hUf_t hUf_s hin_l hau_l hu_l
  have hCp_lin : ∀ (f : ConvParams → ℕ) (mf : TM2Spec convParamsEnc natEnc f) (Cf : ℕ),
      Cf ≤ Cbase → mf.timeOf cp ≤ Cf * ((convParamsEnc cp).length + 1) →
      mf.spaceOf cp ≤ Cf * ((convParamsEnc cp).length + 1) → (natEnc (f cp)).length ≤ W →
      (TM2Spec.comp mCp mf).timeOf q ≤ 4 * (Cbase * BT) + 40000 * BT ∧
      (TM2Spec.comp mCp mf).spaceOf q ≤ 2 * (Cbase * BS) + 10000 * BS := fun f mf Cf hCf hmt hms hmo => by
    have ⟨ht, hs⟩ := tm_comp_ts mCp mf q hCp_t hCp_s hmt hms hin_l hcp_l hmo
    have h2 : 2 * (Cf * ((convParamsEnc cp).length + 1)) ≤ 4 * (Cbase * BT) := by
      calc _ ≤ 2 * (Cbase * (2 * W)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hCf (by omega))
        _ = 4 * (Cbase * W) := by ring
        _ ≤ 4 * (Cbase * BT) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left Cbase hW_BT)
    have h3 : Cf * ((convParamsEnc cp).length + 1) ≤ 2 * (Cbase * BS) := by
      calc _ ≤ Cbase * (2 * W) := Nat.mul_le_mul hCf (by omega)
        _ = 2 * (Cbase * W) := by ring
        _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Cbase hW_BS)
    have hQ_NQ : Q * W ≤ (N + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
    exact ⟨by omega, by omega⟩
  have hW1_l : (natEnc W1).length ≤ W := by omega
  have hQ_l : (natEnc Q).length ≤ W := by omega
  have hB1_l : (natEnc B1).length ≤ W := by omega
  have hR2_l : (natEnc R2).length ≤ W := by omega
  have hPf2_l : (natEnc Pf2).length ≤ W := by omega
  have hB_l : (natEnc B).length ≤ W := by omega
  have hB3_l : (natEnc B3).length ≤ W := by omega
  have ⟨hW1_t, hW1_s⟩ := hCp_lin cpW1 tmCpW1 Cw1 (by omega) (hCw1 cp trivial).1 (hCw1 cp trivial).2.1 hW1_l
  have ⟨hQ_t, hQ_s⟩ := hCp_lin cpQ tmCpQ Cq (by omega) (hCq cp trivial).1 (hCq cp trivial).2.1 hQ_l
  have ⟨hB1_t, hB1_s⟩ := hCp_lin cpB1 tmCpB1 Cb1 (by omega) (hCb1 cp trivial).1 (hCb1 cp trivial).2.1 hB1_l
  have ⟨hR2_t, hR2_s⟩ := hCp_lin cpR2 tmCpR2 Cr2 (by omega) (hCr2 cp trivial).1 (hCr2 cp trivial).2.1 hR2_l
  have ⟨hPf2_t, hPf2_s⟩ := hCp_lin cpPf2 tmCpPf2 Cpf2 (by omega) (hCpf2 cp trivial).1 (hCpf2 cp trivial).2.1 hPf2_l
  have ⟨hB_t, hB_s⟩ := hCp_lin cpB tmCpB Cb (by omega) (hCb cp trivial).1 (hCb cp trivial).2.1 hB_l
  have ⟨hB3_t, hB3_s⟩ := hCp_lin cpB3 tmCpB3 Cb3 (by omega) (hCb3 cp trivial).1 (hCb3 cp trivial).2.1 hB3_l
  have ⟨h1_t, h1_s, h1_o⟩ := tm_pair_ts mW1 mQ q hW1_t hW1_s hQ_t hQ_s hin_l hW1_l hQ_l
  have ⟨h2_t, h2_s, h2_o⟩ := tm_pair_ts mB1 mR2 q hB1_t hB1_s hR2_t hR2_s hin_l hB1_l hR2_l
  have ⟨hL_t, hL_s, hL_o⟩ := tm_pair_ts _ _ q h1_t h1_s h2_t h2_s hin_l h1_o h2_o
  have ⟨h3_t, h3_s, h3_o⟩ := tm_pair_ts mPf2 mT q hPf2_t hPf2_s hT_t hT_s hin_l hPf2_l ht_l
  have ⟨hR_t, hR_s, hR_o⟩ := tm_pair_ts _ mAlpha q h3_t h3_s hA_t hA_s hin_l h3_o hα_l'
  have ⟨hVC_t, hVC_s, hVC_o⟩ := tm_pair_ts _ _ q hL_t hL_s hR_t hR_s hin_l hL_o hR_o
  have hVC_T : mVCtx.timeOf q ≤ 10 ^ 7 * (Cbase * BT) := le_trans hVC_t (by omega)
  have hVC_S : mVCtx.spaceOf q ≤ 10 ^ 6 * (Cbase * BS) := le_trans hVC_s (by omega)
  have ⟨hVCP_t, hVCP_s, hVCP_o⟩ := tm_pair_ts mVCtx mVP q hVC_T hVC_S hVP_t hVP_s hin_l hVC_o hvp_l
  have ⟨hV01_t, hV01_s⟩ := tm_comp_ts _ tmStage2BuildV01 q hVCP_t hVCP_s hv_t hv_s hin_l hVCP_o hv01_l
  have hV01_T : mV01.timeOf q ≤ 10 ^ 8 * (Cbase * BT) := le_trans hV01_t (by omega)
  have hV01_S : mV01.spaceOf q ≤ 10 ^ 7 * (Cbase * BS) := le_trans hV01_s (by omega)
  have ⟨hBB3_t, hBB3_s, hBB3_o⟩ := tm_pair_ts mB mB3 q hB_t hB_s hB3_t hB3_s hin_l hB_l hB3_l
  have ⟨hUV_t, hUV_s, hUV_o⟩ := tm_pair_ts mU mV01 q hU_t hU_s hV01_T hV01_S hin_l hu_l hv01_l
  have ⟨hPMi_t, hPMi_s, hPMi_o⟩ := tm_pair_ts _ _ q hBB3_t hBB3_s hUV_t hUV_s hin_l hBB3_o hUV_o
  have ⟨hPM_t, hPM_s⟩ := tm_comp_ts _ (tmPolyMulFxScaledPair M) q hPMi_t hPMi_s hpm_t hpm_s hin_l hPMi_o hprod_l
  have hPM_T : mProd.timeOf q ≤ 10 ^ 9 * (Cbase * BT) := le_trans hPM_t (by omega)
  have hPM_S : mProd.spaceOf q ≤ 10 ^ 8 * (Cbase * BS) := le_trans hPM_s (by omega)
  have ⟨hAP_t, hAP_s, hAP_o⟩ := tm_pair_ts mAcc mProd q hAcc_t hAcc_s hPM_T hPM_S hin_l hacc_l hprod_l
  have ⟨hNA_t, hNA_s⟩ := tm_comp_ts _ tmFxAddLists q hAP_t hAP_s hadd_t hadd_s hin_l hAP_o hnewAcc_l
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCV mNewAcc q hCV_t hCV_s hNA_t hNA_s hin_l hcv_l hnewAcc_l
  have hQ_NQ : Q * W ≤ (N + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
  have hdistT : 10 ^ 10 * Cbase * BT = 10 ^ 10 * (Cbase * BT) := by ring
  have hdistS : 10 ^ 10 * Cbase * BS = 10 ^ 10 * (Cbase * BS) := by ring
  refine ⟨?_, ?_, hnewAcc_len, fun r hr => ?_⟩
  · unfold tmStage2AlphaFoldStep
    change (TM2Spec.pair mCV mNewAcc).timeOf q ≤ 10 ^ 10 * Cbase * BT
    exact le_trans hAll_t (by omega)
  · unfold tmStage2AlphaFoldStep
    change (TM2Spec.pair mCV mNewAcc).spaceOf q ≤ 10 ^ 10 * Cbase * BS
    exact le_trans hAll_s (by omega)
  · dsimp only [stage2AlphaFoldStep, q]
    rw [fxAddLists_getD _ _ (by omega) (by rw [hpm_b.2.2.1]; exact hr)]
    have hmem : prod.getD r (0, 0) ∈ prod := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hpm_b.2.2.1]; exact hr), Option.getD_some]
      exact List.getElem_mem (by rw [hpm_b.2.2.1]; exact hr)
    have hp := hpm_b.2.2.2 _ hmem
    dsimp only [fxAdd]
    rw [show cpB3 cp = B3 from rfl]
    exact ⟨le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left (le_of_lt hp.1) _),
      le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left (le_of_lt hp.2.1) _)⟩

attribute [irreducible] tmStage2AlphaFoldStep

set_option maxHeartbeats 600000 in
/-- **Complexity & Output Bounds for `tmConvStage2NodePair M`:** -/
lemma tmConvStage2NodePair_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (t : ℕ) (uTags : List ℕ) (uSl : List FxComplex)
      (vTags : List ℕ) (vSl : List FxComplex) (A W ρ1 ρ3 : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp →
      uTags.Pairwise (· < ·) → (∀ tag ∈ uTags, tag < cpW3 cp ∧ (natEnc tag).length ≤ W) → uSl.length = uTags.length →
      vTags.Pairwise (· < ·) → (∀ tag ∈ vTags, tag < cpW3 cp ∧ (natEnc tag).length ≤ W) → vSl.length = vTags.length →
      (stage2PackUTags (cpQ cp) uTags).length ≤ ρ1 →
      uTags.length ≤ ρ3 → vTags.length ≤ ρ3 →
      (convParamsEnc cp).length + (natEnc t).length + cpB cp + cpB3 cp + 12 * cpB3 cp + 6 * (natEnc (cpW1 cp + 1)).length + 120 ≤ W →
      3 * (natEnc (cpW1 cp * A)).length + 20 ≤ W →
      (∀ z ∈ uSl, (fxComplexEnc z).length ≤ W) →
      (∀ z ∈ vSl, z.1.natAbs ≤ A ∧ z.2.natAbs ≤ A) →
      let q : Stage2Ctx × Stage2NodeData := ((cp, t), ((uTags, uSl), (vTags, vSl)))
      let res := stage2NodePairFn q.1 q.2
      let Q := cpQ cp; let B3 := cpB3 cp; let ch := stage2ChCost (cpW1 cp) (cpR2 cp) (cpPf2 cp) t
      let L_r1 := Nat.log 2 (ρ1 + 1) + 2
      (tmConvStage2NodePair M).timeOf q ≤
        C * ((ρ1 + 1) * (mulTimeBound M (2 * Q * B3) + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) +
          mulTimeBound M (2 * W) * L_r1)) ∧
      (tmConvStage2NodePair M).spaceOf q ≤
        C * (mulTimeBound M (2 * Q * B3) * maxPushCount M.tm +
          mulTimeBound M (2 * W) * maxPushCount M.tm + ((ρ1 + 1) * Q + ρ3 + 1) * W) ∧
      res.length = 2 * Q ∧
      (∀ z ∈ res, z.1.natAbs ≤ cpW1 cp * 2 ^ (3 * B3 + 24) ∧ z.2.natAbs ≤ cpW1 cp * 2 ^ (3 * B3 + 24)) := by
  obtain ⟨Cst, hCst⟩ := tmStage2AlphaFoldStep_bounds M
  obtain ⟨Cut, hCut⟩ := tmStage2PackUTags_bounds
  obtain ⟨Cuf, hCuf⟩ := tmStage2PackUFlat_bounds
  obtain ⟨Cchk, hCchk⟩ := hasTSOOn_tmListChunkFast fxComplexEnc M
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxComplexEnc
  obtain ⟨Cq, hCq⟩ := isLinM_tmCpQ
  let Cbase := Cst + Cut + Cuf + Cchk + Crep + Cq + 1
  refine ⟨10 ^ 10 * Cbase, fun cp t uTags uSl vTags vSl A W ρ1 ρ3 hW1 hQ hupw hult hulen hvpw hvlt hvlen hr1 hru hrv hW hMA husl hvsl => ?_⟩
  set W1 := cpW1 cp; set Q := cpQ cp; set B3 := cpB3 cp; set ch := stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t
  set L_r1 := Nat.log 2 (ρ1 + 1) + 2
  set Tp := mulTimeBound M (2 * Q * B3); set T2 := mulTimeBound M (2 * W)
  set Sp := Tp * maxPushCount M.tm; set S2 := T2 * maxPushCount M.tm
  set BT := (ρ1 + 1) * (Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1)
  set BS := Sp + S2 + ((ρ1 + 1) * Q + ρ3 + 1) * W
  set q : Stage2Ctx × Stage2NodeData := ((cp, t), ((uTags, uSl), (vTags, vSl)))
  have hW_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
      _ = W ^ 2 := (sq W).symm
  have hQ_l10 : (natEnc Q).length + 10 ≤ W := by
    have : (natEnc Q).length ≤ (convParamsEnc cp).length := by
      dsimp only [convParamsEnc, nat4Enc, nat2Enc, Q, cpQ]; simp only [pairBitEnc_length]; omega
    omega
  have hQ_l : (natEnc Q).length ≤ W := by omega
  have hW1_l : (natEnc W1).length ≤ (natEnc (W1 + 1)).length := natEnc_length_mono (Nat.le_succ W1)
  have hU_spec := stage2PackU_spec hW1 hQ uTags uSl hupw (fun tag ht => (hult tag ht).1) hulen
  dsimp only at hU_spec
  set alphas := stage2PackUTags Q uTags
  set r1 := alphas.length
  set uPairs := uTags.zip uSl
  set uFlat := stage2PackUFlat Q uPairs
  set uPolys := chunkExactFast r1 Q uFlat
  set alphaUs := alphas.zip uPolys
  set vPairs := vTags.zip vSl
  have hr1_le_W1 : r1 ≤ W1 := by
    have hnd : alphas.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hU_spec.1
    have hsub : alphas.toFinset ⊆ Finset.range W1 := fun α hα => Finset.mem_range.mpr (hU_spec.2.1 α (List.mem_toFinset.mp hα))
    calc r1 = alphas.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.range W1).card := Finset.card_le_card hsub
      _ = W1 := Finset.card_range W1
  have huFlat_len : uFlat.length = r1 * Q := hU_spec.2.2.2.2.1
  have huPolys_len : uPolys.length = r1 := by
    dsimp only [uPolys]; rw [chunkExactFast_eq_chunkExact _ huFlat_len]; exact chunkExact_length r1 Q uFlat
  have halphaUs_len : alphaUs.length = r1 := by simp [alphaUs, huPolys_len, r1]
  have hZ_l : (fxComplexEnc (0, 0)).length = 5 := by dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl
  -- Bound fold invariant over `alphaUs`: after `k ≤ r1 ≤ W1` steps, every entry has `natAbs ≤ k * 2^(3*B3+24)`!
  have hfold_natAbs_enc : ∀ k ≤ W1, ∀ z : FxComplex,
      z.1.natAbs ≤ k * 2 ^ (3 * B3 + 24) → z.2.natAbs ≤ k * 2 ^ (3 * B3 + 24) →
      (fxComplexEnc z).length ≤ W := by
    have hgen : ∀ (e k : ℕ), k ≤ W1 → ∀ z : FxComplex,
        z.1.natAbs ≤ k * 2 ^ e → z.2.natAbs ≤ k * 2 ^ e →
        (fxComplexEnc z).length ≤ 3 * ((natEnc (W1 + 1)).length + e) + 8 := by
      intro e k hk z h1 h2
      have hk_le : k * 2 ^ e ≤ W1 * 2 ^ e := Nat.mul_le_mul_right _ hk
      have hlt : W1 * 2 ^ e < 2 ^ ((natEnc (W1 + 1)).length + e) := by
        rw [pow_add, natEnc_length]
        exact Nat.mul_lt_mul_of_pos_right (lt_trans (Nat.lt_succ_self W1) (Nat.lt_size_self (W1 + 1)))
          (Nat.pow_pos (by omega : 0 < 2))
      have hsz : (natEnc (W1 * 2 ^ e)).length ≤ (natEnc (W1 + 1)).length + e := by
        rw [natEnc_length]; exact Nat.size_le.mpr hlt
      have hfx := fxComplexEnc_length_of_natAbs_le (le_trans h1 hk_le) (le_trans h2 hk_le)
      exact le_trans hfx (by omega)
    intro k hk z h1 h2
    exact le_trans (hgen (3 * B3 + 24) k hk z h1 h2) (by omega)
  have huFlat_el : ∀ z ∈ uFlat, (fxComplexEnc z).length ≤ W := (hCuf Q uPairs W (by omega) (fun p hp => by
    have h1 := List.of_mem_zip hp; exact ⟨(hult p.1 h1.1).2, husl p.2 h1.2⟩)).2.2.1
  have huPolys_el : ∀ poly ∈ uPolys, poly.length = Q ∧ ∀ z ∈ poly, (fxComplexEnc z).length ≤ W := by
    intro poly hpoly; dsimp only [uPolys] at hpoly; rw [chunkExactFast_eq_chunkExact _ huFlat_len] at hpoly
    rcases List.mem_map.mp hpoly with ⟨idx, hidx, rfl⟩
    have hi := List.mem_range.mp hidx
    refine ⟨?_, fun z hz => huFlat_el z (List.mem_of_mem_drop (List.mem_of_mem_take hz))⟩
    rw [List.length_take, List.length_drop, huFlat_len]
    have h1 : (idx + 1) * Q ≤ r1 * Q := Nat.mul_le_mul_right Q hi
    have h2 : (idx + 1) * Q = idx * Q + Q := by ring
    omega
  have hvp_pw : (vPairs.map Prod.fst).Pairwise (· < ·) := by
    rwa [show vPairs.map Prod.fst = vTags from by rw [List.map_fst_zip]; simp [hvlen]]
  have hvp_el : ∀ p ∈ vPairs, p.1 < cpW3 cp ∧ (natEnc p.1).length ≤ W ∧ p.2.1.natAbs ≤ A ∧ p.2.2.natAbs ≤ A := by
    intro p hp; have h1 := List.of_mem_zip hp
    exact ⟨(hvlt p.1 h1.1).1, (hvlt p.1 h1.1).2, (hvsl p.2 h1.2).1, (hvsl p.2 h1.2).2⟩
  -- Common `BT` / `BS` domination lemmas
  have hr1QW_BT : (ρ1 + 1) * Q * W ≤ BT := by
    have ha : Q * W ≤ Q * W * L_r1 := Nat.le_mul_of_pos_right _ (by omega)
    have hb : (ρ1 + 1) * (Q * W) ≤ BT := Nat.mul_le_mul_left _ (by omega)
    have hc : (ρ1 + 1) * Q * W = (ρ1 + 1) * (Q * W) := by ring
    omega
  have hr3W2_BT : (ρ3 + 1) * (W ^ 2 + ch) ≤ BT := by
    have ha : 1 * ((ρ3 + 1) * (W ^ 2 + ch)) ≤ (ρ1 + 1) * (Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hBS_noS : ((ρ1 + 1) * Q + ρ3 + 1) * W ≤ BT := by
    have h1 : ((ρ1 + 1) * Q + ρ3 + 1) * W = (ρ1 + 1) * (Q * W) + (ρ3 + 1) * W := by ring
    have h2 : (ρ3 + 1) * W ≤ (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + ch)) := by
      calc (ρ3 + 1) * W ≤ (ρ3 + 1) * (W ^ 2 + ch) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + ch)) := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : (ρ1 + 1) * (Q * W) + (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + ch)) =
        (ρ1 + 1) * (Q * W + (ρ3 + 1) * (W ^ 2 + ch)) := by ring
    have h4 : (ρ1 + 1) * (Q * W + (ρ3 + 1) * (W ^ 2 + ch)) ≤ BT :=
      Nat.mul_le_mul_left _ (by have : Q * W ≤ Q * W * L_r1 := Nat.le_mul_of_pos_right _ (by omega); omega)
    omega
  have hSW_BS : ((ρ1 + 1) * Q + ρ3 + 1) * W ≤ BS := by dsimp only [BS]; omega
  have hQW_BS : Q * W ≤ ((ρ1 + 1) * Q + ρ3 + 1) * W := Nat.mul_le_mul_right W (by
    calc Q = 1 * Q := (one_mul Q).symm
      _ ≤ (ρ1 + 1) * Q := Nat.mul_le_mul_right Q (by omega)
      _ ≤ _ := by omega)
  have hQW_BS' : Q * W ≤ BS := le_trans hQW_BS hSW_BS
  have hr3W_BS : (ρ3 + 1) * W ≤ ((ρ1 + 1) * Q + ρ3 + 1) * W := Nat.mul_le_mul_right W (by omega)
  have hW_BS : W ≤ ((ρ1 + 1) * Q + ρ3 + 1) * W := Nat.le_mul_of_pos_left W (by omega)
  have hW_BT : W ≤ BT := le_trans hW_BS hBS_noS
  -- Fold invariant on `alphaUs`!
  set st0 : Stage2AlphaFoldSt := (((cp, t), vPairs), List.replicate (2 * Q) (0, 0))
  have hFoldInv : ∀ k ≤ alphaUs.length,
      let st := (alphaUs.take k).foldl (fun s au => stage2AlphaFoldStep (s, au)) st0
      st.1 = ((cp, t), vPairs) ∧ st.2.length = 2 * Q ∧
      (∀ r < 2 * Q, (st.2.getD r (0, 0)).1.natAbs ≤ k * 2 ^ (3 * B3 + 24) ∧
        (st.2.getD r (0, 0)).2.natAbs ≤ k * 2 ^ (3 * B3 + 24)) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨rfl, List.length_replicate .., fun r hr => ?_⟩
      simp [st0, List.getD_eq_getElem?_getD, hr]
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have htake : alphaUs.take (k + 1) = alphaUs.take k ++ [alphaUs[k]] := List.take_succ_eq_append_getElem hk
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (alphaUs.take k).foldl (fun s au => stage2AlphaFoldStep (s, au)) st0
      have hk_r1 : k < r1 := by omega
      have hau_mem : alphaUs[k] ∈ alphaUs := List.getElem_mem hk
      have hα_lt : alphaUs[k].1 < W1 := hU_spec.2.1 _ (List.of_mem_zip hau_mem).1
      have hu_p := huPolys_el _ (List.of_mem_zip hau_mem).2
      have hacc_el : ∀ z ∈ st.2, (fxComplexEnc z).length ≤ W := fun z hz => by
        rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
        have hr' : r < 2 * Q := by rw [← hih.2.1]; exact hr
        have hget : st.2[r] = st.2.getD r (0, 0) := by simp [List.getD_eq_getElem?_getD, hr]
        rw [hget]
        exact hfold_natAbs_enc k (by omega) _ (hih.2.2 r hr').1 (hih.2.2 r hr').2
      have hst_eq : st = (((cp, t), vPairs), st.2) := Prod.ext hih.1 rfl
      rw [hst_eq]
      have hstep := hCst cp t alphaUs[k].1 vPairs st.2 alphaUs[k].2 A W hW1 hQ hα_lt hu_p.1 hih.2.1
        (by omega) hMA hvp_pw hvp_el hu_p.2 hacc_el
      refine ⟨rfl, hstep.2.2.1, fun r hr => ?_⟩
      have h1 := hstep.2.2.2 r hr; have h2 := hih.2.2 r hr
      rw [show cpB3 cp = B3 from rfl] at h1
      have hmul : (k + 1) * 2 ^ (3 * B3 + 24) = k * 2 ^ (3 * B3 + 24) + 2 ^ (3 * B3 + 24) := by ring
      rw [hmul]
      exact ⟨le_trans h1.1 (Nat.add_le_add_right h2.1 _), le_trans h1.2 (Nat.add_le_add_right h2.2 _)⟩
  -- Bound the fold time & space via `tmListFoldl_timeOf_le` & `tmListFoldl_spaceOf_le`!
  have hst_len_any : ∀ acc : List FxComplex, acc.length = 2 * Q → (∀ z ∈ acc, (fxComplexEnc z).length ≤ W) →
      (stage2AlphaFoldStEnc (((cp, t), vPairs), acc)).length ≤ 50 * ((ρ3 + 1) * W + Q * W) := fun acc ha hae => by
    have hctx_l : (stage2CtxEnc (cp, t)).length ≤ 4 * W := by dsimp only [stage2CtxEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hvp_l : (listBitEnc natFxEnc vPairs).length ≤ 10 * ((ρ3 + 1) * W) := by
      have h1 := listBitEnc_length_le_uniform natFxEnc (4 * W) vPairs (fun p hp => by
        obtain ⟨_, h2, h3, h4⟩ := hvp_el p hp
        have hA_le : A ≤ W1 * A := Nat.le_mul_of_pos_left A hW1
        have hfx := le_trans (fxComplexEnc_length_of_natAbs_le (le_trans h3 hA_le) (le_trans h4 hA_le)) (by omega : 3 * (natEnc (W1 * A)).length + 8 ≤ W)
        dsimp only [natFxEnc]; rw [pairBitEnc_length]; omega)
      have hvlen' : vPairs.length ≤ ρ3 := by simp [vPairs, hvlen]; omega
      calc _ ≤ vPairs.length * (2 * (4 * W) + 2) := h1
        _ ≤ (ρ3 + 1) * (10 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 10 * ((ρ3 + 1) * W) := by ring
    have hacc_l : (listBitEnc fxComplexEnc acc).length ≤ 6 * (Q * W) := by
      have h1 := listBitEnc_length_le_uniform fxComplexEnc W acc hae
      rw [ha] at h1;
        calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
          _ = 6 * (Q * W) := by ring
    dsimp only [stage2AlphaFoldStEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
    have : W ≤ (ρ3 + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
  have hau_l_each : ∀ au ∈ alphaUs, (pairBitEnc natEnc (listBitEnc fxComplexEnc) au).length ≤ 6 * (Q * W) := by
    intro au hau
    have h1 := (huPolys_el au.2 (List.of_mem_zip hau).2)
    have h2 : (natEnc au.1).length ≤ W := by
      have := hU_spec.2.1 au.1 (List.of_mem_zip hau).1
      exact le_trans (natEnc_length_mono (le_of_lt this)) (by omega)
    have h3 : (listBitEnc fxComplexEnc au.2).length ≤ 3 * (Q * W) := by
      have := listBitEnc_length_le_uniform fxComplexEnc W au.2 h1.2
      rw [h1.1] at this;
        calc _ ≤ Q * (3 * W) := le_trans this (Nat.mul_le_mul_left Q (by omega))
          _ = 3 * (Q * W) := by ring
    rw [pairBitEnc_length]; have : W ≤ Q * W := Nat.le_mul_of_pos_left W hQ; omega
  have halphaUs_l : (listBitEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc)) alphaUs).length ≤ 14 * ((ρ1 + 1) * Q * W) := by
    have h1 := listBitEnc_length_le_uniform _ (6 * (Q * W)) alphaUs hau_l_each
    rw [halphaUs_len] at h1
    calc _ ≤ r1 * (14 * (Q * W)) := le_trans h1 (Nat.mul_le_mul_left r1 (by have : 1 ≤ Q * W := Nat.mul_pos hQ hW_pos; omega))
      _ ≤ (ρ1 + 1) * (14 * (Q * W)) := Nat.mul_le_mul_right _ (by omega)
      _ = 14 * ((ρ1 + 1) * Q * W) := by ring
  set Lst := 50 * ((ρ3 + 1) * W + Q * W)
  set Tstep := Cst * (Tp + Q * W + (ρ3 + 1) * (W ^ 2 + ch))
  set Sstep := Cst * (Sp + (ρ3 + Q + 1) * W)
  have hfold_t_raw := tmListFoldl_timeOf_le stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc))
    stage2AlphaFoldStep (tmStage2AlphaFoldStep M) st0 alphaUs Tstep Lst
    (hst_len_any _ (List.length_replicate ..) (fun z hz => by rw [List.eq_of_mem_replicate hz, hZ_l]; omega))
    (fun k s a hk hs ha => by
      subst hs; subst ha
      have hinv := hFoldInv k (by omega)
      have hinv1 := hFoldInv (k + 1) (by omega)
      have htake : alphaUs.take (k + 1) = alphaUs.take k ++ [alphaUs[k]] := List.take_succ_eq_append_getElem hk
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil] at hinv1
      set st := (alphaUs.take k).foldl (fun s au => stage2AlphaFoldStep (s, au)) st0
      have hst_eq : st = (((cp, t), vPairs), st.2) := Prod.ext hinv.1 rfl
      have hacc_el : ∀ z ∈ st.2, (fxComplexEnc z).length ≤ W := fun z hz => by
        rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
        have hr' : r < 2 * Q := by rw [← hinv.2.1]; exact hr
        have hget : st.2[r] = st.2.getD r (0, 0) := by simp [List.getD_eq_getElem?_getD, hr]
        rw [hget]; exact hfold_natAbs_enc k (by omega) _ (hinv.2.2 r hr').1 (hinv.2.2 r hr').2
      have hacc1_el : ∀ z ∈ (stage2AlphaFoldStep (st, alphaUs[k])).2, (fxComplexEnc z).length ≤ W := fun z hz => by
        rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
        have hr' : r < 2 * Q := by rw [← hinv1.2.1]; exact hr
        have hget : (stage2AlphaFoldStep (st, alphaUs[k])).2[r] = (stage2AlphaFoldStep (st, alphaUs[k])).2.getD r (0, 0) := by
          simp [List.getD_eq_getElem?_getD, hr]
        rw [hget]; exact hfold_natAbs_enc (k + 1) (by omega) _ (hinv1.2.2 r hr').1 (hinv1.2.2 r hr').2
      have hau_mem : alphaUs[k] ∈ alphaUs := List.getElem_mem hk
      have hu_p := huPolys_el _ (List.of_mem_zip hau_mem).2
      have hsb := hCst cp t alphaUs[k].1 vPairs st.2 alphaUs[k].2 A W hW1 hQ (hU_spec.2.1 _ (List.of_mem_zip hau_mem).1)
        hu_p.1 hinv.2.1 (by omega) hMA hvp_pw hvp_el hu_p.2 hacc_el
      have hvp_len : vPairs.length ≤ ρ3 := by simp [vPairs, hvlen]; omega
      have hst1_eq : stage2AlphaFoldStep (st, alphaUs[k]) = (((cp, t), vPairs), (stage2AlphaFoldStep (st, alphaUs[k])).2) :=
        Prod.ext hinv1.1 rfl
      refine ⟨?_, ?_, ?_⟩
      · have hsb1 : (tmStage2AlphaFoldStep M).timeOf ((((cp, t), vPairs), st.2), alphaUs[k]) ≤
            Cst * (Tp + Q * W + (vPairs.length + 1) * (W ^ 2 + ch)) := hsb.1
        rw [hst_eq]; exact le_trans hsb1 (Nat.mul_le_mul_left Cst (by
          have : (vPairs.length + 1) * (W ^ 2 + ch) ≤ (ρ3 + 1) * (W ^ 2 + ch) := Nat.mul_le_mul_right _ (by omega); omega))
      · rw [hst_eq]; exact hst_len_any _ hinv.2.1 hacc_el
      · rw [hst1_eq]; exact hst_len_any _ hinv1.2.1 hacc1_el)
  have hfold_s_raw := tmListFoldl_spaceOf_le stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc))
    stage2AlphaFoldStep (tmStage2AlphaFoldStep M) st0 alphaUs Sstep Lst (6 * (Q * W))
    (hst_len_any _ (List.length_replicate ..) (fun z hz => by rw [List.eq_of_mem_replicate hz, hZ_l]; omega))
    (fun k s a hk hs ha => by
      subst hs; subst ha
      have hinv := hFoldInv k (by omega)
      have hinv1 := hFoldInv (k + 1) (by omega)
      have htake : alphaUs.take (k + 1) = alphaUs.take k ++ [alphaUs[k]] := List.take_succ_eq_append_getElem hk
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil] at hinv1
      set st := (alphaUs.take k).foldl (fun s au => stage2AlphaFoldStep (s, au)) st0
      have hst_eq : st = (((cp, t), vPairs), st.2) := Prod.ext hinv.1 rfl
      have hacc_el : ∀ z ∈ st.2, (fxComplexEnc z).length ≤ W := fun z hz => by
        rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
        have hr' : r < 2 * Q := by rw [← hinv.2.1]; exact hr
        have hget : st.2[r] = st.2.getD r (0, 0) := by simp [List.getD_eq_getElem?_getD, hr]
        rw [hget]; exact hfold_natAbs_enc k (by omega) _ (hinv.2.2 r hr').1 (hinv.2.2 r hr').2
      have hacc1_el : ∀ z ∈ (stage2AlphaFoldStep (st, alphaUs[k])).2, (fxComplexEnc z).length ≤ W := fun z hz => by
        rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
        have hr' : r < 2 * Q := by rw [← hinv1.2.1]; exact hr
        have hget : (stage2AlphaFoldStep (st, alphaUs[k])).2[r] = (stage2AlphaFoldStep (st, alphaUs[k])).2.getD r (0, 0) := by
          simp [List.getD_eq_getElem?_getD, hr]
        rw [hget]; exact hfold_natAbs_enc (k + 1) (by omega) _ (hinv1.2.2 r hr').1 (hinv1.2.2 r hr').2
      have hau_mem : alphaUs[k] ∈ alphaUs := List.getElem_mem hk
      have hu_p := huPolys_el _ (List.of_mem_zip hau_mem).2
      have hsb := hCst cp t alphaUs[k].1 vPairs st.2 alphaUs[k].2 A W hW1 hQ (hU_spec.2.1 _ (List.of_mem_zip hau_mem).1)
        hu_p.1 hinv.2.1 (by omega) hMA hvp_pw hvp_el hu_p.2 hacc_el
      have hvp_len : vPairs.length ≤ ρ3 := by simp [vPairs, hvlen]; omega
      have hst1_eq : stage2AlphaFoldStep (st, alphaUs[k]) = (((cp, t), vPairs), (stage2AlphaFoldStep (st, alphaUs[k])).2) :=
        Prod.ext hinv1.1 rfl
      refine ⟨?_, ?_, hau_l_each _ hau_mem, ?_⟩
      · have hsb2 : (tmStage2AlphaFoldStep M).spaceOf ((((cp, t), vPairs), st.2), alphaUs[k]) ≤
            Cst * (Sp + (vPairs.length + Q + 1) * W) := hsb.2.1
        rw [hst_eq]; exact le_trans hsb2 (Nat.mul_le_mul_left Cst (by
          have : (vPairs.length + Q + 1) * W ≤ (ρ3 + Q + 1) * W := Nat.mul_le_mul_right W (by omega); omega))
      · rw [hst_eq]; exact hst_len_any _ hinv.2.1 hacc_el
      · rw [hst1_eq]; exact hst_len_any _ hinv1.2.1 hacc1_el)
  -- Final output property from `hFoldInv alphaUs.length le_rfl`:
  have hFinal := hFoldInv alphaUs.length le_rfl
  rw [List.take_length] at hFinal
  have hres_eq : stage2NodePairFn (cp, t) ((uTags, uSl), (vTags, vSl)) =
      (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2 := by
    have hgen : ∀ (xs : List (ℕ × List FxComplex)) (cv : Stage2Ctx × List (ℕ × FxComplex)) (acc : List FxComplex),
        (xs.foldl (fun s au => stage2AlphaFoldStep (s, au)) (cv, acc)).2 =
          xs.foldl (fun a au =>
            let vCtx : Stage2VCtx := (((cpW1 cv.1.1, cpQ cv.1.1), (cpB1 cv.1.1, cpR2 cv.1.1)), ((cpPf2 cv.1.1, cv.1.2), au.1))
            fxAddLists (a, polyMulFxScaledPairFn ((cpB cv.1.1, cpB3 cv.1.1), (au.2, stage2BuildV01 vCtx cv.2)))) acc := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons x rest ih => intro cv acc; simp only [List.foldl_cons, stage2AlphaFoldStep]; exact ih cv _
    exact (hgen alphaUs ((cp, t), vPairs) (List.replicate (2 * Q) (0, 0))).symm
  have hres_len : (stage2NodePairFn (cp, t) ((uTags, uSl), (vTags, vSl))).length = 2 * Q := by
    rw [hres_eq]; exact hFinal.2.1
  have hres_bd : ∀ z ∈ stage2NodePairFn (cp, t) ((uTags, uSl), (vTags, vSl)),
      z.1.natAbs ≤ W1 * 2 ^ (3 * B3 + 24) ∧ z.2.natAbs ≤ W1 * 2 ^ (3 * B3 + 24) := by
    intro z hz; rw [hres_eq] at hz
    rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
    have hr' : r < 2 * Q := by rw [← hFinal.2.1]; exact hr
    have hget : (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2[r] =
        (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2.getD r (0, 0) := by
      simp [List.getD_eq_getElem?_getD, hr]
    rw [hget]
    have h1 := hFinal.2.2 r hr'
    have hmul : alphaUs.length * 2 ^ (3 * B3 + 24) ≤ W1 * 2 ^ (3 * B3 + 24) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨le_trans h1.1 hmul, le_trans h1.2 hmul⟩
  -- Collapse fold time/space + prefix machines (`tmStage2PackUTags`, `tmStage2PackUFlat`, `tmListChunkFast`, `tmReplicate`)
  have hfold_t : (tmListFoldl stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc))
      stage2AlphaFoldStep (tmStage2AlphaFoldStep M)).timeOf (st0, alphaUs) ≤ 50000 * (Cbase * BT) := by
    have h1 : r1 * Tstep ≤ Cbase * BT := by
      calc r1 * Tstep = Cst * (r1 * (Tp + Q * W + (ρ3 + 1) * (W ^ 2 + ch))) := by dsimp only [Tstep]; ring
        _ ≤ Cbase * BT := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by
            have : Q * W ≤ Q * W * L_r1 := Nat.le_mul_of_pos_right _ (by omega); omega))
    have h2 : r1 * (40 * Lst + 80) ≤ 2500 * BT := by
      have ha : 40 * Lst + 80 ≤ 2500 * ((ρ3 + 1) * W + Q * W) := by
        have : 1 ≤ Q * W := Nat.mul_pos hQ hW_pos; dsimp only [Lst]; omega
      have hb : (ρ3 + 1) * W + Q * W ≤ Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) := by
        have : Q * W ≤ Q * W * L_r1 := Nat.le_mul_of_pos_right _ (by omega)
        have : (ρ3 + 1) * W ≤ (ρ3 + 1) * (W ^ 2 + ch) := Nat.mul_le_mul_left _ (by omega); omega
      calc r1 * (40 * Lst + 80) ≤ (ρ1 + 1) * (2500 * (Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch))) :=
            Nat.mul_le_mul (by omega) (le_trans ha (Nat.mul_le_mul_left 2500 hb))
        _ = 2500 * ((ρ1 + 1) * (Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch))) := by ring
        _ ≤ 2500 * BT := Nat.mul_le_mul_left 2500 (Nat.mul_le_mul_left _ (by omega))
    have h3 : 8 * r1 * (Tstep + 40 * Lst + 80) = 8 * (r1 * Tstep) + 8 * (r1 * (40 * Lst + 80)) := by ring
    have h4 : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT (by omega)
    have h5 : Lst ≤ 100 * BT := by dsimp only [Lst]; omega
    have h6 : 1 ≤ BT := le_trans hW_pos hW_BT
    have h7 : (listBitEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc)) alphaUs).length ≤ 14 * BT :=
      le_trans halphaUs_l (Nat.mul_le_mul_left 14 hr1QW_BT)
    rw [halphaUs_len] at hfold_t_raw; omega
  have hfold_s : (tmListFoldl stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc))
      stage2AlphaFoldStep (tmStage2AlphaFoldStep M)).spaceOf (st0, alphaUs) ≤ 15000 * (Cbase * BS) := by
    have h1 : Sstep ≤ Cbase * BS := by
      have ha : (ρ3 + Q + 1) * W ≤ ((ρ1 + 1) * Q + ρ3 + 1) * W := Nat.mul_le_mul_right W (by
        have : Q ≤ (ρ1 + 1) * Q := Nat.le_mul_of_pos_left Q (by omega); omega)
      exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : Lst ≤ 100 * BS := by dsimp only [Lst]; omega
    have h3 : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS (by omega)
    have h4 : (ρ1 + 1) * Q * W ≤ BS := by
      have : (ρ1 + 1) * Q * W ≤ ((ρ1 + 1) * Q + ρ3 + 1) * W := Nat.mul_le_mul_right W (by omega); omega
    have h5 : 1 ≤ BS := le_trans hW_pos (le_trans hW_BS hSW_BS)
    have h6 : (listBitEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc)) alphaUs).length ≤ 14 * BS :=
      le_trans halphaUs_l (Nat.mul_le_mul_left 14 h4)
    have h7 : Q * W ≤ BS := hQW_BS'
    omega
  -- Encoded lengths of inputs & intermediates (all `≤ C * ((ρ1 + 1) * Q + ρ3 + 1) * W`)
  set SW := ((ρ1 + 1) * Q + ρ3 + 1) * W
  have hcp_l : (convParamsEnc cp).length ≤ W := by omega
  have ht_l : (natEnc t).length ≤ W := by omega
  have hctx_l : (stage2CtxEnc (cp, t)).length ≤ 4 * W := by dsimp only [stage2CtxEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have huTags_l : (listBitEnc natEnc uTags).length ≤ 3 * SW := by
    have h1 := listBitEnc_length_le_uniform natEnc W uTags (fun tag ht => (hult tag ht).2)
    calc _ ≤ uTags.length * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (ρ3 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((ρ3 + 1) * W) := by ring
      _ ≤ 3 * SW := Nat.mul_le_mul_left 3 hr3W_BS
  have huSl_l : (listBitEnc fxComplexEnc uSl).length ≤ 3 * SW := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W uSl husl
    rw [hulen] at h1
    calc _ ≤ uTags.length * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (ρ3 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((ρ3 + 1) * W) := by ring
      _ ≤ 3 * SW := Nat.mul_le_mul_left 3 hr3W_BS
  have hvTags_l : (listBitEnc natEnc vTags).length ≤ 3 * SW := by
    have h1 := listBitEnc_length_le_uniform natEnc W vTags (fun tag ht => (hvlt tag ht).2)
    calc _ ≤ vTags.length * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (ρ3 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((ρ3 + 1) * W) := by ring
      _ ≤ 3 * SW := Nat.mul_le_mul_left 3 hr3W_BS
  have hvSl_l : (listBitEnc fxComplexEnc vSl).length ≤ 3 * SW := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W vSl (fun z hz => by
      have hA_le : A ≤ W1 * A := Nat.le_mul_of_pos_left A hW1
      exact le_trans (fxComplexEnc_length_of_natAbs_le (le_trans (hvsl z hz).1 hA_le) (le_trans (hvsl z hz).2 hA_le)) (by omega))
    rw [hvlen] at h1
    calc _ ≤ vTags.length * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (ρ3 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((ρ3 + 1) * W) := by ring
      _ ≤ 3 * SW := Nat.mul_le_mul_left 3 hr3W_BS
  have hUD_l : (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc) (uTags, uSl)).length ≤ 10 * SW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hVD_l : (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc) (vTags, vSl)).length ≤ 10 * SW := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hData_l : (stage2NodeDataEnc ((uTags, uSl), (vTags, vSl))).length ≤ 32 * SW := by
    dsimp only [stage2NodeDataEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have hin_l : (pairBitEnc stage2CtxEnc stage2NodeDataEnc q).length ≤ 42 * SW := by
    dsimp only [q]; rw [pairBitEnc_length]; dsimp only; omega
  have halphas_l : (listBitEnc natEnc alphas).length ≤ 3 * SW := by
    have h1 := (hCut Q uTags W (by omega) (fun tag ht => (hult tag ht).2)).2.2.2.2
    calc _ ≤ r1 * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (ρ1 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (ρ1 + 1) * (3 * (Q * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left W hQ))
      _ = 3 * ((ρ1 + 1) * Q * W) := by ring
      _ ≤ 3 * SW := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right W (by omega))
  have hr1_l : (natEnc r1).length ≤ W := le_trans (natEnc_length_mono hr1_le_W1) (by omega)
  have huPairs_l : (listBitEnc natFxEnc uPairs).length ≤ 15 * SW := by
    dsimp only [uPairs, natFxEnc]
    have h1 := listBitEnc_zip_length_le natEnc fxComplexEnc uTags uSl
    have h2 : uTags.length ≤ SW := le_trans (by omega : uTags.length ≤ ρ3 + 1) (le_trans (Nat.le_mul_of_pos_right _ hW_pos) hr3W_BS)
    omega
  have hvPairs_l : (listBitEnc natFxEnc vPairs).length ≤ 15 * SW := by
    dsimp only [vPairs, natFxEnc]
    have h1 := listBitEnc_zip_length_le natEnc fxComplexEnc vTags vSl
    have h2 : vTags.length ≤ SW := le_trans (by omega : vTags.length ≤ ρ3 + 1) (le_trans (Nat.le_mul_of_pos_right _ hW_pos) hr3W_BS)
    omega
  have huFlat_l : (listBitEnc fxComplexEnc uFlat).length ≤ 3 * SW := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W uFlat huFlat_el
    rw [huFlat_len] at h1
    calc _ ≤ (r1 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ ((ρ1 + 1) * Q) * (3 * W) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Q (by omega))
      _ = 3 * ((ρ1 + 1) * Q * W) := by ring
      _ ≤ 3 * SW := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right W (by omega))
  have huPolys_l : (listBitEnc (listBitEnc fxComplexEnc) uPolys).length ≤ 8 * SW := by
    dsimp only [uPolys]; rw [chunkExactFast_eq_chunkExact _ huFlat_len]
    have h1 := listBitEnc_chunkExact_le fxComplexEnc r1 Q uFlat huFlat_len
    have hr1_SW : r1 ≤ SW := by
      calc r1 ≤ ρ1 + 1 := by omega
        _ ≤ (ρ1 + 1) * Q := Nat.le_mul_of_pos_right _ hQ
        _ ≤ ((ρ1 + 1) * Q + ρ3 + 1) * W := le_trans (by omega) (Nat.le_mul_of_pos_right _ hW_pos)
    omega
  have hz0_l : (listBitEnc fxComplexEnc (List.replicate (2 * Q) (0, 0))).length ≤ 2 * SW := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc 5 (List.replicate (2 * Q) (0, 0))
      (fun z hz => by rw [List.eq_of_mem_replicate hz, hZ_l])
    rw [List.length_replicate] at h1
    calc _ ≤ (2 * Q) * W := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ = 2 * (Q * W) := by ring
      _ ≤ 2 * SW := Nat.mul_le_mul_left 2 hQW_BS
  have hst0_l : (stage2AlphaFoldStEnc st0).length ≤ 100 * SW := by
    dsimp only [st0]
    have := hst_len_any (List.replicate (2 * Q) (0, 0)) (List.length_replicate ..)
      (fun z hz => by rw [List.eq_of_mem_replicate hz, hZ_l]; omega)
    have : (ρ3 + 1) * W + Q * W ≤ 2 * SW := by omega
    omega
  have hfin_st_l : (stage2AlphaFoldStEnc (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0)).length ≤ 100 * SW := by
    have hfin_eq : alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0 =
        (((cp, t), vPairs), (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2) :=
      Prod.ext hFinal.1 rfl
    rw [hfin_eq]
    have hfin_el : ∀ z ∈ (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2, (fxComplexEnc z).length ≤ W := fun z hz => by
      rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
      have hr' : r < 2 * Q := by rw [← hFinal.2.1]; exact hr
      have hget : (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2[r] =
          (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2.getD r (0, 0) := by
        simp [List.getD_eq_getElem?_getD, hr]
      rw [hget]; exact hfold_natAbs_enc alphaUs.length (by omega) _ (hFinal.2.2 r hr').1 (hFinal.2.2 r hr').2
    have := hst_len_any _ hFinal.2.1 hfin_el
    have : (ρ3 + 1) * W + Q * W ≤ 2 * SW := by omega
    omega
  have hres_l : (listBitEnc fxComplexEnc (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2).length ≤ 6 * SW := by
    have hfin_el : ∀ z ∈ (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2, (fxComplexEnc z).length ≤ W := fun z hz => by
      rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
      have hr' : r < 2 * Q := by rw [← hFinal.2.1]; exact hr
      have hget : (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2[r] =
          (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).2.getD r (0, 0) := by
        simp [List.getD_eq_getElem?_getD, hr]
      rw [hget]; exact hfold_natAbs_enc alphaUs.length (by omega) _ (hFinal.2.2 r hr').1 (hFinal.2.2 r hr').2
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W _ hfin_el
    rw [hFinal.2.1] at h1
    calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ = 6 * (Q * W) := by ring
      _ ≤ 6 * SW := Nat.mul_le_mul_left 6 hQW_BS
  -- Subroutine bounds for prefix (`tmStage2PackUTags`, `tmStage2PackUFlat`, `tmListChunkFast`, `tmReplicate`)
  have hut_b := hCut Q uTags W (by omega) (fun tag ht => (hult tag ht).2)
  have hut_t : tmStage2PackUTags.timeOf (Q, uTags) ≤ Cbase * BT :=
    le_trans hut_b.1 (Nat.mul_le_mul (by omega) (le_trans (Nat.mul_le_mul (by omega) (by omega)) hr3W2_BT))
  have hut_s : tmStage2PackUTags.spaceOf (Q, uTags) ≤ Cbase * BS :=
    le_trans hut_b.2.1 (Nat.mul_le_mul (by omega) (le_trans (Nat.mul_le_mul_right W (by omega)) (by omega : (ρ3 + 1) * W ≤ BS)))
  have huf_b := hCuf Q uPairs W (by omega) (fun p hp => by have h1 := List.of_mem_zip hp; exact ⟨(hult p.1 h1.1).2, husl p.2 h1.2⟩)
  dsimp only at huf_b
  have huf_t : tmStage2PackUFlat.timeOf (Q, uPairs) ≤ 3 * (Cbase * BT) := by
    have h1 : (uPairs.length + 1) * W ^ 2 + (uFlat.length + 1) * W ≤ 3 * BT := by
      have ha : uPairs.length ≤ ρ3 := by simp [uPairs, hulen]; omega
      have hb : (uPairs.length + 1) * W ^ 2 ≤ (ρ3 + 1) * (W ^ 2 + ch) := Nat.mul_le_mul (by omega) (by omega)
      have hc : (uFlat.length + 1) * W ≤ (ρ1 + 1) * Q * W + W := by
        rw [huFlat_len]; have : r1 * Q ≤ (ρ1 + 1) * Q := Nat.mul_le_mul_right Q (by omega)
        have : (r1 * Q + 1) * W = r1 * Q * W + W := by ring
        have : r1 * Q * W ≤ (ρ1 + 1) * Q * W := Nat.mul_le_mul_right W (by omega); omega
      omega
    calc _ ≤ Cuf * (3 * BT) := le_trans huf_b.1 (Nat.mul_le_mul_left Cuf h1)
      _ = 3 * (Cuf * BT) := by ring
      _ ≤ 3 * (Cbase * BT) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right BT (by omega))
  have huf_s : tmStage2PackUFlat.spaceOf (Q, uPairs) ≤ 2 * (Cbase * BS) := by
    have h1 : (uFlat.length + uPairs.length + 1) * W ≤ 2 * BS := by
      have ha : uPairs.length ≤ ρ3 := by simp [uPairs, hulen]; omega
      have hb : uFlat.length ≤ (ρ1 + 1) * Q := by rw [huFlat_len]; exact Nat.mul_le_mul_right Q (by omega)
      have hc : (uFlat.length + uPairs.length + 1) * W ≤ ((ρ1 + 1) * Q + ρ3 + 1) * W := Nat.mul_le_mul_right W (by omega)
      omega
    calc _ ≤ Cuf * (2 * BS) := le_trans huf_b.2.1 (Nat.mul_le_mul_left Cuf h1)
      _ = 2 * (Cuf * BS) := by ring
      _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BS (by omega))
  have hchk_b := hCchk ((r1, Q), uFlat) huFlat_len
  dsimp only at hchk_b
  have hnr1_log : (natEnc r1).length + 1 ≤ L_r1 := by
    rw [natEnc_length]
    have h1 : r1.size ≤ Nat.log 2 (ρ1 + 1) + 1 := Nat.size_le.mpr
      (lt_of_le_of_lt (by omega : r1 ≤ ρ1) (lt_of_lt_of_le (Nat.lt_succ_self ρ1) (le_of_lt (Nat.lt_pow_succ_log_self (by omega) (ρ1 + 1)))))
    omega
  have htm_r1Q : mulTimeBound M ((natEnc r1).length + (natEnc Q).length) ≤ T2 := mulTimeBound_mono M (by omega)
  have hchk_t : (tmListChunkFast fxComplexEnc M).timeOf ((r1, Q), uFlat) ≤ 10 * (Cbase * BT) := by
    have h1 : (listBitEnc fxComplexEnc uFlat).length + (r1 + 1) * ((natEnc r1).length + (natEnc Q).length + 1 +
        mulTimeBound M ((natEnc r1).length + (natEnc Q).length)) ≤
        3 * ((ρ1 + 1) * Q * W) + 3 * ((ρ1 + 1) * Q * W) + (ρ1 + 1) * T2 := by
      have ha : (listBitEnc fxComplexEnc uFlat).length ≤ 3 * ((ρ1 + 1) * Q * W) := by
        have := listBitEnc_length_le_uniform fxComplexEnc W uFlat huFlat_el; rw [huFlat_len] at this
        calc _ ≤ (r1 * Q) * (3 * W) := le_trans this (Nat.mul_le_mul_left _ (by omega))
          _ ≤ ((ρ1 + 1) * Q) * (3 * W) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right Q (by omega))
          _ = 3 * ((ρ1 + 1) * Q * W) := by ring
      have hb : (r1 + 1) * ((natEnc r1).length + (natEnc Q).length + 1) ≤ 3 * ((ρ1 + 1) * Q * W) := by
        calc _ ≤ (ρ1 + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (ρ1 + 1) * (3 * (Q * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left W hQ))
          _ = 3 * ((ρ1 + 1) * Q * W) := by ring
      have hc : (r1 + 1) * mulTimeBound M ((natEnc r1).length + (natEnc Q).length) ≤ (ρ1 + 1) * T2 :=
        Nat.mul_le_mul (by omega) htm_r1Q
      have hd : (r1 + 1) * ((natEnc r1).length + (natEnc Q).length + 1 + mulTimeBound M ((natEnc r1).length + (natEnc Q).length)) =
          (r1 + 1) * ((natEnc r1).length + (natEnc Q).length + 1) + (r1 + 1) * mulTimeBound M ((natEnc r1).length + (natEnc Q).length) := by ring
      omega
    have h2 : L_r1 * (6 * ((ρ1 + 1) * Q * W) + (ρ1 + 1) * T2) ≤ 7 * BT := by
      have ha : L_r1 * (6 * ((ρ1 + 1) * Q * W) + (ρ1 + 1) * T2) =
          6 * ((ρ1 + 1) * (Q * W * L_r1)) + (ρ1 + 1) * (T2 * L_r1) := by ring
      have hb : (ρ1 + 1) * (Q * W * L_r1) ≤ BT := Nat.mul_le_mul_left _ (by omega)
      have hc : (ρ1 + 1) * (T2 * L_r1) ≤ BT := Nat.mul_le_mul_left _ (by omega)
      omega
    calc _ ≤ Cchk * (7 * BT) := le_trans hchk_b.1 (Nat.mul_le_mul_left Cchk (le_trans (Nat.mul_le_mul hnr1_log (by omega)) h2))
      _ = 7 * (Cchk * BT) := by ring
      _ ≤ 10 * (Cbase * BT) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right BT (by omega))
  have hchk_s : (tmListChunkFast fxComplexEnc M).spaceOf ((r1, Q), uFlat) ≤ 10 * (Cbase * BS) := by
    have h1 : (r1 + 1) * ((natEnc r1).length + (natEnc Q).length + 1) ≤ 3 * SW := by
      calc _ ≤ (ρ1 + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (ρ1 + 1) * (3 * (Q * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left W hQ))
        _ = 3 * ((ρ1 + 1) * Q * W) := by ring
        _ ≤ 3 * SW := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right W (by omega))
    have h2 : mulTimeBound M ((natEnc r1).length + (natEnc Q).length) * maxPushCount M.tm ≤ S2 :=
      Nat.mul_le_mul_right _ htm_r1Q
    calc _ ≤ Cchk * (10 * BS) := le_trans hchk_b.2.1 (Nat.mul_le_mul_left Cchk (by omega))
      _ = 10 * (Cchk * BS) := by ring
      _ ≤ 10 * (Cbase * BS) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right BS (by omega))
  have h2Q_l : (natEnc (Q + Q)).length ≤ W + 1 := by have := natEnc_length_add_le Q Q; omega
  have hrep_b := hCrep (Q + Q, (0, 0)) trivial; dsimp only at hrep_b
  have hrep_arg : (Q + Q + 1) * ((natEnc (Q + Q)).length + 5 + 1) ≤ 6 * (Q * W) := by
    calc _ ≤ (3 * Q) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (Q * W) := by ring
  have hrep_t : (tmReplicate fxComplexEnc).timeOf (Q + Q, (0, 0)) ≤ 6 * (Cbase * BT) := by
    rw [hZ_l] at hrep_b
    calc _ ≤ Crep * (6 * BT) := le_trans hrep_b.1 (Nat.mul_le_mul_left Crep (le_trans hrep_arg (by omega)))
      _ = 6 * (Crep * BT) := by ring
      _ ≤ 6 * (Cbase * BT) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right BT (by omega))
  have hrep_s : (tmReplicate fxComplexEnc).spaceOf (Q + Q, (0, 0)) ≤ 6 * (Cbase * BS) := by
    rw [hZ_l] at hrep_b
    calc _ ≤ Crep * (6 * BS) := le_trans hrep_b.2.1 (Nat.mul_le_mul_left Crep (le_trans hrep_arg (by omega)))
      _ = 6 * (Crep * BS) := by ring
      _ ≤ 6 * (Cbase * BS) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right BS (by omega))
  -- Collapse intermediate `tm_comp_ts` / `tm_pair_ts` bounds with `linarith only` so each takes <1ms!
  have hCbase_pos : 1 ≤ Cbase := by clear * -; dsimp only [Cbase]; omega
  have hCq_le : Cq ≤ Cbase := by clear * -; dsimp only [Cbase]; omega
  have hSW_BT : SW ≤ BT := by
    have h1 : (ρ1 + 1) * Q * W ≤ (ρ1 + 1) * (Q * W * L_r1) := by
      have ha : Q * W ≤ Q * W * L_r1 := Nat.le_mul_of_pos_right _ (by clear * -; dsimp only [L_r1]; omega)
      have hmul := Nat.mul_le_mul_left (ρ1 + 1) ha
      have heq : (ρ1 + 1) * Q * W = (ρ1 + 1) * (Q * W) := by ring
      linarith only [hmul, heq]
    have h2 : (ρ3 + 1) * W ≤ (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + ch)) := by
      have ha : (ρ3 + 1) * W ≤ (ρ3 + 1) * (W ^ 2 + ch) := Nat.mul_le_mul_left _ (by clear * - hW_sq; omega)
      exact le_trans ha (Nat.le_mul_of_pos_left _ (by clear * -; omega))
    have h3 : (ρ1 + 1) * (Q * W * L_r1) + (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + ch)) ≤ BT := by
      have ha : Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) ≤ Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1 := by clear * -; omega
      have hmul := Nat.mul_le_mul_left (ρ1 + 1) ha
      have heq : (ρ1 + 1) * (Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch)) =
          (ρ1 + 1) * (Q * W * L_r1) + (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + ch)) := by ring
      dsimp only [BT]
      linarith only [hmul, heq]
    have h4 : SW = (ρ1 + 1) * Q * W + (ρ3 + 1) * W := by dsimp only [SW]; ring
    linarith only [h1, h2, h3, h4]
  have h1_BT : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT hCbase_pos
  have h1_BS : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS hCbase_pos
  have h1_SW : 1 ≤ SW := le_trans hW_pos hW_BS
  -- Define prefix machines right here (after all `omega` calls) so no `omega` scans them!
  let mCtx := TM2Spec.fst stage2CtxEnc stage2NodeDataEnc
  let mData := TM2Spec.snd stage2CtxEnc stage2NodeDataEnc
  let mCp := TM2Spec.comp mCtx (TM2Spec.fst convParamsEnc natEnc)
  let mQ := TM2Spec.comp mCp tmCpQ
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let mUD := TM2Spec.comp mData (TM2Spec.fst (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc))
    (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc)))
  let mVD := TM2Spec.comp mData (TM2Spec.snd (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc))
    (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc)))
  let mUTags := TM2Spec.comp mUD (TM2Spec.fst (listBitEnc natEnc) (listBitEnc fxComplexEnc))
  let mAlphas := TM2Spec.comp (TM2Spec.pair mQ mUTags) tmStage2PackUTags
  let mR1 := TM2Spec.comp mAlphas (tmListLen natEnc)
  let mUPairs := TM2Spec.comp mUD (tmZipList natEnc fxComplexEnc)
  let mUFlat := TM2Spec.comp (TM2Spec.pair mQ mUPairs) tmStage2PackUFlat
  let mUPolys := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR1 mQ) mUFlat) (tmListChunkFast fxComplexEnc M)
  let mAlphaUs := TM2Spec.comp (TM2Spec.pair mAlphas mUPolys) (tmZipList natEnc (listBitEnc fxComplexEnc))
  let mVPairs := TM2Spec.comp mVD (tmZipList natEnc fxComplexEnc)
  let mZ := TM2Spec.const (pairBitEnc stage2CtxEnc stage2NodeDataEnc) fxComplexEnc (0, 0)
  let mZ0 := TM2Spec.comp (TM2Spec.pair m2Q mZ) (tmReplicate fxComplexEnc)
  let mInitSt := TM2Spec.pair (TM2Spec.pair mCtx mVPairs) mZ0
  have ⟨hCtx_t, hCtx_s⟩ := tm_fst_ts _ _ q hctx_l hData_l
  have ⟨hData_t, hData_s⟩ := tm_snd_ts _ _ q hctx_l hData_l
  have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc natEnc (cp, t) hcp_l ht_l
  have ⟨hCp_t0, hCp_s0⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCtx_t hCtx_s hCpf_t hCpf_s hin_l hctx_l hcp_l
  have hCp_t : mCp.timeOf q ≤ 2000 * SW := by linarith only [hCp_t0, hW_BS, h1_SW]
  have hCp_s : mCp.spaceOf q ≤ 1000 * SW := by linarith only [hCp_s0, hW_BS, h1_SW]
  have hCq_cp := hCq cp trivial; dsimp only at hCq_cp
  have hQf_t : tmCpQ.timeOf cp ≤ 2 * (Cbase * BT) := by
    calc _ ≤ Cq * (2 * W) := le_trans hCq_cp.1 (Nat.mul_le_mul_left Cq (by clear * - hcp_l hW_pos; omega))
      _ = 2 * (Cq * W) := by ring
      _ ≤ 2 * (Cbase * BT) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hCq_le (le_trans hW_BS hSW_BT))
  have hQf_s : tmCpQ.spaceOf cp ≤ 2 * (Cbase * BS) := by
    calc _ ≤ Cq * (2 * W) := le_trans hCq_cp.2.1 (Nat.mul_le_mul_left Cq (by clear * - hcp_l hW_pos; omega))
      _ = 2 * (Cq * W) := by ring
      _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hCq_le (le_trans hW_BS hSW_BS))
  have ⟨hQ_t0, hQ_s0⟩ := tm_comp_ts mCp tmCpQ q hCp_t hCp_s hQf_t hQf_s hin_l hcp_l hQ_l
  have hQ_t : mQ.timeOf q ≤ 5000 * (Cbase * BT) := by linarith only [hQ_t0, hW_BS, hSW_BT, h1_BT, h1_SW]
  have hQ_s : mQ.spaceOf q ≤ 2000 * (Cbase * BS) := by linarith only [hQ_s0, hW_BS, hSW_BS, h1_BS, h1_SW]
  have ⟨hQQ_t, hQQ_s, hQQ_o⟩ := tm_pair_ts mQ mQ q hQ_t hQ_s hQ_t hQ_s hin_l hQ_l hQ_l
  have haddQ_t : tmNatAdd.timeOf (Q, Q) ≤ 100 * SW := by
    have h0 := tmNatAdd_timeOf_le (Q, Q); dsimp only at h0; linarith only [h0, hQ_l, hW_BS, h1_SW]
  have haddQ_s : tmNatAdd.spaceOf (Q, Q) ≤ 100 * SW := by
    have h0 := tmNatAdd_spaceOf_le (Q, Q); dsimp only at h0; linarith only [h0, hQ_l, hW_BS, h1_SW]
  have ⟨h2Q_t0, h2Q_s0⟩ := tm_comp_ts _ tmNatAdd q hQQ_t hQQ_s haddQ_t haddQ_s hin_l hQQ_o h2Q_l
  have h2Q_t : m2Q.timeOf q ≤ 50000 * (Cbase * BT) := by linarith only [h2Q_t0, hW_BS, hSW_BT, h1_BT, h1_SW]
  have h2Q_s : m2Q.spaceOf q ≤ 10000 * (Cbase * BS) := by linarith only [h2Q_s0, hW_BS, hSW_BS, h1_BS, h1_SW]
  have ⟨hUDf_t, hUDf_s⟩ := tm_fst_ts _ _ ((uTags, uSl), (vTags, vSl)) hUD_l hVD_l
  have ⟨hUD_t0, hUD_s0⟩ := tm_comp_ts mData (TM2Spec.fst _ _) q hData_t hData_s hUDf_t hUDf_s hin_l hData_l hUD_l
  have hUD_t : mUD.timeOf q ≤ 5000 * SW := by linarith only [hUD_t0, hW_BS, h1_SW]
  have hUD_s : mUD.spaceOf q ≤ 2000 * SW := by linarith only [hUD_s0, hW_BS, h1_SW]
  have ⟨hVDf_t, hVDf_s⟩ := tm_snd_ts _ _ ((uTags, uSl), (vTags, vSl)) hUD_l hVD_l
  have ⟨hVD_t0, hVD_s0⟩ := tm_comp_ts mData (TM2Spec.snd _ _) q hData_t hData_s hVDf_t hVDf_s hin_l hData_l hVD_l
  have hVD_t : mVD.timeOf q ≤ 5000 * SW := by linarith only [hVD_t0, hW_BS, h1_SW]
  have hVD_s : mVD.spaceOf q ≤ 2000 * SW := by linarith only [hVD_s0, hW_BS, h1_SW]
  have ⟨hUTf_t, hUTf_s⟩ := tm_fst_ts _ _ (uTags, uSl) huTags_l huSl_l
  have ⟨hUT_t0, hUT_s0⟩ := tm_comp_ts mUD (TM2Spec.fst _ _) q hUD_t hUD_s hUTf_t hUTf_s hin_l hUD_l huTags_l
  have hUT_t : mUTags.timeOf q ≤ 20000 * SW := by linarith only [hUT_t0, hW_BS, h1_SW]
  have hUT_s : mUTags.spaceOf q ≤ 5000 * SW := by linarith only [hUT_s0, hW_BS, h1_SW]
  have ⟨hQUT_t, hQUT_s, hQUT_o⟩ := tm_pair_ts mQ mUTags q hQ_t hQ_s hUT_t hUT_s hin_l hQ_l huTags_l
  have ⟨hAlp_t0, hAlp_s0⟩ := tm_comp_ts _ tmStage2PackUTags q hQUT_t hQUT_s hut_t hut_s hin_l hQUT_o halphas_l
  have hAlp_t : mAlphas.timeOf q ≤ 2 * 10 ^ 5 * (Cbase * BT) := by linarith only [hAlp_t0, hW_BS, hSW_BT, h1_BT, h1_SW]
  have hAlp_s : mAlphas.spaceOf q ≤ 2 * 10 ^ 4 * (Cbase * BS) := by linarith only [hAlp_s0, hW_BS, hSW_BS, h1_BS, h1_SW]
  have hlen_t : (tmListLen natEnc).timeOf alphas ≤ 500 * SW :=
    le_trans (tmListLen_timeOf_le natEnc alphas) (by linarith only [halphas_l, h1_SW])
  have hlen_s : (tmListLen natEnc).spaceOf alphas ≤ 500 * SW :=
    le_trans (tmListLen_spaceOf_le natEnc alphas) (by linarith only [halphas_l, h1_SW])
  have ⟨hR1_t0, hR1_s0⟩ := tm_comp_ts mAlphas (tmListLen natEnc) q hAlp_t hAlp_s hlen_t hlen_s hin_l halphas_l hr1_l
  have hR1_t : mR1.timeOf q ≤ 5 * 10 ^ 5 * (Cbase * BT) := by linarith only [hR1_t0, hW_BS, hSW_BT, h1_BT, h1_SW]
  have hR1_s : mR1.spaceOf q ≤ 5 * 10 ^ 4 * (Cbase * BS) := by linarith only [hR1_s0, hW_BS, hSW_BS, h1_BS, h1_SW]
  have hzu_t : (tmZipList natEnc fxComplexEnc).timeOf (uTags, uSl) ≤ 500 * SW := by
    have h0 := tmZipList_timeOf_le natEnc fxComplexEnc (uTags, uSl); dsimp only at h0; linarith only [h0, huTags_l, huSl_l, h1_SW]
  have hzu_s : (tmZipList natEnc fxComplexEnc).spaceOf (uTags, uSl) ≤ 500 * SW := by
    have h0 := tmZipList_spaceOf_le natEnc fxComplexEnc (uTags, uSl); dsimp only at h0; linarith only [h0, huTags_l, huSl_l, h1_SW]
  have ⟨hUP_t0, hUP_s0⟩ := tm_comp_ts mUD (tmZipList natEnc fxComplexEnc) q hUD_t hUD_s hzu_t hzu_s hin_l hUD_l huPairs_l
  have hUP_t : mUPairs.timeOf q ≤ 20000 * SW := by linarith only [hUP_t0, hW_BS, h1_SW]
  have hUP_s : mUPairs.spaceOf q ≤ 5000 * SW := by linarith only [hUP_s0, hW_BS, h1_SW]
  have ⟨hQUP_t, hQUP_s, hQUP_o⟩ := tm_pair_ts mQ mUPairs q hQ_t hQ_s hUP_t hUP_s hin_l hQ_l huPairs_l
  have ⟨hUF_t0, hUF_s0⟩ := tm_comp_ts _ tmStage2PackUFlat q hQUP_t hQUP_s huf_t huf_s hin_l hQUP_o huFlat_l
  have hUF_t : mUFlat.timeOf q ≤ 2 * 10 ^ 5 * (Cbase * BT) := by linarith only [hUF_t0, hW_BS, hSW_BT, h1_BT, h1_SW]
  have hUF_s : mUFlat.spaceOf q ≤ 2 * 10 ^ 4 * (Cbase * BS) := by linarith only [hUF_s0, hW_BS, hSW_BS, h1_BS, h1_SW]
  have ⟨hR1Q_t, hR1Q_s, hR1Q_o⟩ := tm_pair_ts mR1 mQ q hR1_t hR1_s hQ_t hQ_s hin_l hr1_l hQ_l
  have ⟨hR1QF_t, hR1QF_s, hR1QF_o⟩ := tm_pair_ts _ mUFlat q hR1Q_t hR1Q_s hUF_t hUF_s hin_l hR1Q_o huFlat_l
  have ⟨hUPo_t0, hUPo_s0⟩ := tm_comp_ts _ (tmListChunkFast fxComplexEnc M) q hR1QF_t hR1QF_s hchk_t hchk_s hin_l hR1QF_o huPolys_l
  have hUPo_t : mUPolys.timeOf q ≤ 10 ^ 7 * (Cbase * BT) := by linarith only [hUPo_t0, hW_BS, hSW_BT, h1_BT, h1_SW]
  have hUPo_s : mUPolys.spaceOf q ≤ 2 * 10 ^ 5 * (Cbase * BS) := by linarith only [hUPo_s0, hW_BS, hSW_BS, h1_BS, h1_SW]
  have ⟨hAUP_t, hAUP_s, hAUP_o⟩ := tm_pair_ts mAlphas mUPolys q hAlp_t hAlp_s hUPo_t hUPo_s hin_l halphas_l huPolys_l
  have hza_t : (tmZipList natEnc (listBitEnc fxComplexEnc)).timeOf (alphas, uPolys) ≤ 1000 * SW := by
    have h0 := tmZipList_timeOf_le natEnc (listBitEnc fxComplexEnc) (alphas, uPolys); dsimp only at h0; linarith only [h0, halphas_l, huPolys_l, h1_SW]
  have hza_s : (tmZipList natEnc (listBitEnc fxComplexEnc)).spaceOf (alphas, uPolys) ≤ 1000 * SW := by
    have h0 := tmZipList_spaceOf_le natEnc (listBitEnc fxComplexEnc) (alphas, uPolys); dsimp only at h0; linarith only [h0, halphas_l, huPolys_l, h1_SW]
  have halphaUs_l' : (listBitEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc)) alphaUs).length ≤ 14 * SW :=
    le_trans halphaUs_l (Nat.mul_le_mul_left 14 (Nat.mul_le_mul_right W (by clear * -; omega)))
  have ⟨hAUS_t0, hAUS_s0⟩ := tm_comp_ts _ (tmZipList natEnc (listBitEnc fxComplexEnc)) q hAUP_t hAUP_s hza_t hza_s hin_l hAUP_o halphaUs_l'
  have hAUS_t : mAlphaUs.timeOf q ≤ 5 * 10 ^ 7 * (Cbase * BT) := by linarith only [hAUS_t0, hW_BS, hSW_BT, h1_BT, h1_SW]
  have hAUS_s : mAlphaUs.spaceOf q ≤ 5 * 10 ^ 5 * (Cbase * BS) := by linarith only [hAUS_s0, hW_BS, hSW_BS, h1_BS, h1_SW]
  have hzv_t : (tmZipList natEnc fxComplexEnc).timeOf (vTags, vSl) ≤ 500 * SW := by
    have h0 := tmZipList_timeOf_le natEnc fxComplexEnc (vTags, vSl); dsimp only at h0; linarith only [h0, hvTags_l, hvSl_l, h1_SW]
  have hzv_s : (tmZipList natEnc fxComplexEnc).spaceOf (vTags, vSl) ≤ 500 * SW := by
    have h0 := tmZipList_spaceOf_le natEnc fxComplexEnc (vTags, vSl); dsimp only at h0; linarith only [h0, hvTags_l, hvSl_l, h1_SW]
  have ⟨hVP_t0, hVP_s0⟩ := tm_comp_ts mVD (tmZipList natEnc fxComplexEnc) q hVD_t hVD_s hzv_t hzv_s hin_l hVD_l hvPairs_l
  have hVP_t : mVPairs.timeOf q ≤ 20000 * SW := by linarith only [hVP_t0, hW_BS, h1_SW]
  have hVP_s : mVPairs.spaceOf q ≤ 5000 * SW := by linarith only [hVP_s0, hW_BS, h1_SW]
  have ⟨hZ_t, hZ_s⟩ := tm_const_ts _ fxComplexEnc (0, 0) q hin_l (by rw [hZ_l] : (fxComplexEnc (0, 0)).length ≤ 5)
  have ⟨h2QZ_t, h2QZ_s, h2QZ_o⟩ := tm_pair_ts m2Q mZ q h2Q_t h2Q_s hZ_t hZ_s hin_l h2Q_l (by rw [hZ_l] : (fxComplexEnc (0, 0)).length ≤ 5)
  have h2q_eq : Q + Q = 2 * Q := by clear * -; omega
  have hz0_l' : (listBitEnc fxComplexEnc (List.replicate (Q + Q) (0, 0))).length ≤ 2 * SW := by rw [h2q_eq]; exact hz0_l
  have hst0_l' : (stage2AlphaFoldStEnc (((cp, t), vPairs), List.replicate (Q + Q) (0, 0))).length ≤ 100 * SW := by rw [h2q_eq]; exact hst0_l
  have hfin_st_l' : (stage2AlphaFoldStEnc (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) (((cp, t), vPairs), List.replicate (Q + Q) (0, 0)))).length ≤ 100 * SW := by rw [h2q_eq]; exact hfin_st_l
  have hres_l' : (listBitEnc fxComplexEnc (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) (((cp, t), vPairs), List.replicate (Q + Q) (0, 0))).2).length ≤ 6 * SW := by rw [h2q_eq]; exact hres_l
  have ⟨hZ0_t0, hZ0_s0⟩ := tm_comp_ts _ (tmReplicate fxComplexEnc) q h2QZ_t h2QZ_s hrep_t hrep_s hin_l h2QZ_o hz0_l'
  have hZ0_t : mZ0.timeOf q ≤ 3 * 10 ^ 5 * (Cbase * BT) := by linarith only [hZ0_t0, hW_BS, hSW_BT, h1_BT, h1_SW]
  have hZ0_s : mZ0.spaceOf q ≤ 2 * 10 ^ 4 * (Cbase * BS) := by linarith only [hZ0_s0, hW_BS, hSW_BS, h1_BS, h1_SW]
  have ⟨hCV_t, hCV_s, hCV_o⟩ := tm_pair_ts mCtx mVPairs q hCtx_t hCtx_s hVP_t hVP_s hin_l hctx_l hvPairs_l
  have ⟨hInS_t0, hInS_s0, _⟩ := tm_pair_ts _ mZ0 q hCV_t hCV_s hZ0_t hZ0_s hin_l hCV_o hz0_l'
  have hInS_t : mInitSt.timeOf q ≤ 10 ^ 6 * (Cbase * BT) := by linarith only [hInS_t0, hW_BS, hSW_BT, h1_BT, h1_SW]
  have hInS_s : mInitSt.spaceOf q ≤ 5 * 10 ^ 4 * (Cbase * BS) := by linarith only [hInS_s0, hW_BS, hSW_BS, h1_BS, h1_SW]
  have hAUS_t' : (tmNodeAlphaUs M).timeOf q ≤ 5 * 10 ^ 7 * (Cbase * BT) := hAUS_t
  have hAUS_s' : (tmNodeAlphaUs M).spaceOf q ≤ 5 * 10 ^ 5 * (Cbase * BS) := hAUS_s
  have hInS_t' : tmNodeInitSt.timeOf q ≤ 10 ^ 6 * (Cbase * BT) := hInS_t
  have hInS_s' : tmNodeInitSt.spaceOf q ≤ 5 * 10 ^ 4 * (Cbase * BS) := hInS_s
  let mFoldSpec := tmListFoldl stage2AlphaFoldStEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc))
    stage2AlphaFoldStep (tmStage2AlphaFoldStep M)
  let mFold' := TM2Spec.comp (TM2Spec.pair tmNodeInitSt (tmNodeAlphaUs M)) mFoldSpec
  have harg_eq : (((cp, t), uTags.zip uSl |> fun _ => vTags.zip vSl), List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex)) = st0 ∧
      ((stage2PackUTags (cpQ cp) uTags).zip
        (chunkExactFast (stage2PackUTags (cpQ cp) uTags).length (cpQ cp) (stage2PackUFlat (cpQ cp) (uTags.zip uSl)))) = alphaUs := by
    refine ⟨?_, rfl⟩
    dsimp only [st0, vPairs]; rw [show cpQ cp = Q from rfl, h2q_eq]
  have hpair_f_eq : ((((cp, t), vTags.zip vSl), List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex)),
      (stage2PackUTags (cpQ cp) uTags).zip
        (chunkExactFast (stage2PackUTags (cpQ cp) uTags).length (cpQ cp) (stage2PackUFlat (cpQ cp) (uTags.zip uSl)))) =
      (st0, alphaUs) := Prod.ext harg_eq.1 harg_eq.2
  have ⟨hFI_t, hFI_s, hFI_o⟩ := tm_pair_ts tmNodeInitSt (tmNodeAlphaUs M) q hInS_t' hInS_s' hAUS_t' hAUS_s' hin_l hst0_l' halphaUs_l'
  have hfold_t' : mFoldSpec.timeOf ((((cp, t), vTags.zip vSl), List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex)),
      (stage2PackUTags (cpQ cp) uTags).zip
        (chunkExactFast (stage2PackUTags (cpQ cp) uTags).length (cpQ cp) (stage2PackUFlat (cpQ cp) (uTags.zip uSl)))) ≤ 50000 * (Cbase * BT) := by
    rw [hpair_f_eq]; exact hfold_t
  have hfold_s' : mFoldSpec.spaceOf ((((cp, t), vTags.zip vSl), List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex)),
      (stage2PackUTags (cpQ cp) uTags).zip
        (chunkExactFast (stage2PackUTags (cpQ cp) uTags).length (cpQ cp) (stage2PackUFlat (cpQ cp) (uTags.zip uSl)))) ≤ 15000 * (Cbase * BS) := by
    rw [hpair_f_eq]; exact hfold_s
  have hfin_st_l'' : (stage2AlphaFoldStEnc ((stage2PackUTags (cpQ cp) uTags).zip
      (chunkExactFast (stage2PackUTags (cpQ cp) uTags).length (cpQ cp) (stage2PackUFlat (cpQ cp) (uTags.zip uSl)))
      |>.foldl (fun s au => stage2AlphaFoldStep (s, au))
        (((cp, t), vTags.zip vSl), List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex)))).length ≤ 100 * SW := by
    rw [harg_eq.1, harg_eq.2]; exact hfin_st_l
  have hres_l'' : (listBitEnc fxComplexEnc ((stage2PackUTags (cpQ cp) uTags).zip
      (chunkExactFast (stage2PackUTags (cpQ cp) uTags).length (cpQ cp) (stage2PackUFlat (cpQ cp) (uTags.zip uSl)))
      |>.foldl (fun s au => stage2AlphaFoldStep (s, au))
        (((cp, t), vTags.zip vSl), List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex))).2).length ≤ 6 * SW := by
    rw [harg_eq.1, harg_eq.2]; exact hres_l
  have ⟨hFd_t0, hFd_s0⟩ := tm_comp_ts (TM2Spec.pair tmNodeInitSt (tmNodeAlphaUs M)) mFoldSpec q hFI_t hFI_s
    hfold_t' hfold_s' hin_l hFI_o hfin_st_l''
  have hFd_t : mFold'.timeOf q ≤ 10 ^ 9 * (Cbase * BT) := by linarith only [hFd_t0, hW_BS, hSW_BT, h1_BT, h1_SW]
  have hFd_s : mFold'.spaceOf q ≤ 5 * 10 ^ 6 * (Cbase * BS) := by linarith only [hFd_s0, hW_BS, hSW_BS, h1_BS, h1_SW]
  have hfin_cv_l : (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc) (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0).1).length ≤ 30 * SW := by
    rw [hFinal.1, pairBitEnc_length]; dsimp only; linarith only [hctx_l, hvPairs_l, hW_BS, h1_SW]
  have ⟨hSndF_t, hSndF_s⟩ := tm_snd_ts (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc)
    (alphaUs.foldl (fun s au => stage2AlphaFoldStep (s, au)) st0) hfin_cv_l hres_l
  have hSndF_t' : (TM2Spec.snd (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc)).timeOf
      ((stage2PackUTags (cpQ cp) uTags).zip
        (chunkExactFast (stage2PackUTags (cpQ cp) uTags).length (cpQ cp) (stage2PackUFlat (cpQ cp) (uTags.zip uSl)))
        |>.foldl (fun s au => stage2AlphaFoldStep (s, au))
          (((cp, t), vTags.zip vSl), List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex))) ≤ 2 * (30 * SW) + 4 * (6 * SW) + 10 := by
    rw [harg_eq.1, harg_eq.2]; exact hSndF_t
  have hSndF_s' : (TM2Spec.snd (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc)).spaceOf
      ((stage2PackUTags (cpQ cp) uTags).zip
        (chunkExactFast (stage2PackUTags (cpQ cp) uTags).length (cpQ cp) (stage2PackUFlat (cpQ cp) (uTags.zip uSl)))
        |>.foldl (fun s au => stage2AlphaFoldStep (s, au))
          (((cp, t), vTags.zip vSl), List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex))) ≤ 2 * (30 * SW) + 3 * (6 * SW) + 3 := by
    rw [harg_eq.1, harg_eq.2]; exact hSndF_s
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mFold' (TM2Spec.snd (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc)) q
    hFd_t hFd_s hSndF_t' hSndF_s' hin_l hfin_st_l'' hres_l''
  have hdistT : 10 ^ 10 * Cbase * BT = 10 ^ 10 * (Cbase * BT) := by ring
  have hdistS : 10 ^ 10 * Cbase * BS = 10 ^ 10 * (Cbase * BS) := by ring
  refine ⟨?_, ?_, hres_len, hres_bd⟩
  · have ht : (tmConvStage2NodePair M).timeOf q =
        (TM2Spec.comp mFold' (TM2Spec.snd (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc))).timeOf q := rfl
    change (tmConvStage2NodePair M).timeOf q ≤ 10 ^ 10 * Cbase * BT
    rw [ht]; linarith only [hAll_t, hdistT, hW_BS, hSW_BT, h1_BT, h1_SW]
  · have hs : (tmConvStage2NodePair M).spaceOf q =
        (TM2Spec.comp mFold' (TM2Spec.snd (pairBitEnc stage2CtxEnc (listBitEnc natFxEnc)) (listBitEnc fxComplexEnc))).spaceOf q := rfl
    change (tmConvStage2NodePair M).spaceOf q ≤ 10 ^ 10 * Cbase * BS
    rw [hs]; linarith only [hAll_s, hdistS, hW_BS, hSW_BS, h1_BS, h1_SW]

attribute [irreducible] tmConvStage2NodePair

set_option maxHeartbeats 800000 in
/-- **Master Complexity & Output Bounds for `tmConvStage2Accum M` (Lemma 9 & Remark 4 Stage 2):**
Given `K = stage1Pairs.length` Stage-1 pair outputs with at most `ρ1` occupied residues mod `W1`
and `ρ3` occupied residues mod `W3` per half, parameter width `W` covering `cp, t, B3, log(K * W1 + 1)`:
- Time: `O((K + 1) * J * (ρ1 + 1) * (mulTimeBound M (2 * Q * B3) + Q * W * log(ρ1 + 1) +
    (ρ3 + 1) * (W^2 + chCost) + mulTimeBound M (2 * W) * log(ρ1 + 1)))`
- Space: `O(mulTimeBound M (2 * Q * B3) * maxPushCount M.tm + mulTimeBound M (2 * W) * maxPushCount M.tm +
    ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W)` -/
theorem tmConvStage2Accum_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (t : ℕ) (stage1Pairs : List Stage1PairOut) (A W ρ1 ρ3 : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp →
      (convParamsEnc cp).length + (natEnc t).length + cpB cp + cpB3 cp + cpS cp + 12 * cpB3 cp +
        6 * (natEnc ((stage1Pairs.length + 1) * cpW1 cp + 1)).length + 120 ≤ W →
      3 * (natEnc (cpW1 cp * A)).length + 20 ≤ W →
      (∀ sp ∈ stage1Pairs,
        sp.1.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.1.1, tag < cpW3 cp ∧ (natEnc tag).length ≤ W) ∧
        sp.1.2.length = cpJ cp ∧ (∀ sl ∈ sp.1.2, sl.length = sp.1.1.length ∧ ∀ z ∈ sl, (fxComplexEnc z).length ≤ W) ∧
        sp.2.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.2.1, tag < cpW3 cp ∧ (natEnc tag).length ≤ W) ∧
        sp.2.2.length = cpJ cp ∧ (∀ sl ∈ sp.2.2, sl.length = sp.2.1.length ∧ ∀ z ∈ sl, z.1.natAbs ≤ A ∧ z.2.natAbs ≤ A) ∧
        (stage2PackUTags (cpQ cp) sp.1.1).length ≤ ρ1 ∧ sp.1.1.length ≤ ρ3 ∧ sp.2.1.length ≤ ρ3) →
      let q : Stage2Ctx × List Stage1PairOut := ((cp, t), stage1Pairs)
      let Zmat := stage2AccumFn q.1 q.2
      let K := stage1Pairs.length; let J := cpJ cp; let Q := cpQ cp; let B3 := cpB3 cp
      let ch := stage2ChCost (cpW1 cp) (cpR2 cp) (cpPf2 cp) t
      let L_r1 := Nat.log 2 (ρ1 + 1) + 2
      (tmConvStage2Accum M).timeOf q ≤
        C * ((K + 1) * J * (ρ1 + 1) * (mulTimeBound M (2 * Q * B3) + Q * W * L_r1 +
          (ρ3 + 1) * (W ^ 2 + ch) + mulTimeBound M (2 * W) * L_r1)) ∧
      (tmConvStage2Accum M).spaceOf q ≤
        C * (mulTimeBound M (2 * Q * B3) * maxPushCount M.tm +
          mulTimeBound M (2 * W) * maxPushCount M.tm +
          ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W) ∧
      Zmat.length = J ∧
      (∀ row ∈ Zmat, row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W) := by
  obtain ⟨Cn, hCn⟩ := tmConvStage2NodePair_bounds M
  obtain ⟨Cadd, hCadd⟩ := hasTSO_tmFxAddLists
  obtain ⟨Crep1, hCrep1⟩ := hasTSO_tmReplicate fxComplexEnc
  obtain ⟨Crep2, hCrep2⟩ := hasTSO_tmReplicate (listBitEnc fxComplexEnc)
  obtain ⟨Cq, hCq⟩ := isLinM_tmCpQ
  obtain ⟨Cj, hCj⟩ := hasTSO_tmCpJ
  let Cbase := Cn + Cadd + Crep1 + Crep2 + Cq + Cj + 1
  refine ⟨10 ^ 12 * Cbase, fun cp t stage1Pairs A W ρ1 ρ3 hW1 hQ hW hMA hSPs => ?_⟩
  set W1 := cpW1 cp; set Q := cpQ cp; set J := cpJ cp; set B3 := cpB3 cp; set K := stage1Pairs.length
  set ch := stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t
  set L_r1 := Nat.log 2 (ρ1 + 1) + 2
  set Tp := mulTimeBound M (2 * Q * B3); set T2 := mulTimeBound M (2 * W)
  set Sp := Tp * maxPushCount M.tm; set S2 := T2 * maxPushCount M.tm
  set nodeBT := (ρ1 + 1) * (Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1)
  set BT := (K + 1) * J * nodeBT
  set BS := Sp + S2 + ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W
  set q : Stage2Ctx × List Stage1PairOut := ((cp, t), stage1Pairs)
  have hJ1 : 1 ≤ J := by dsimp only [J, cpJ]; exact Nat.one_le_two_pow
  have hW_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * W := Nat.mul_le_mul_left W hW_pos
      _ = W ^ 2 := (sq W).symm
  have hZ_l : (fxComplexEnc (0, 0)).length = 5 := by dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl
  have hW1_nat : (natEnc (W1 + 1)).length ≤ (natEnc ((K + 1) * W1 + 1)).length :=
    natEnc_length_mono (by have : W1 ≤ (K + 1) * W1 := Nat.le_mul_of_pos_left W1 (by omega); omega)
  have hW_cn : (convParamsEnc cp).length + (natEnc t).length + cpB cp + cpB3 cp + 12 * cpB3 cp +
      6 * (natEnc (cpW1 cp + 1)).length + 120 ≤ W := by
    have h1 : (natEnc (cpW1 cp + 1)).length ≤ (natEnc ((K + 1) * W1 + 1)).length := hW1_nat
    have h2 : (convParamsEnc cp).length + (natEnc t).length + cpB cp + cpB3 cp + cpS cp + 12 * cpB3 cp +
        6 * (natEnc ((K + 1) * W1 + 1)).length + 120 ≤ W := hW
    omega
  have hZ_natAbs_enc : ∀ k ≤ K, ∀ z : FxComplex,
      z.1.natAbs ≤ k * (W1 * 2 ^ (3 * B3 + 24)) → z.2.natAbs ≤ k * (W1 * 2 ^ (3 * B3 + 24)) →
      (fxComplexEnc z).length ≤ W := by
    have hgen : ∀ (e k : ℕ), k ≤ K → ∀ z : FxComplex,
        z.1.natAbs ≤ k * (W1 * 2 ^ e) → z.2.natAbs ≤ k * (W1 * 2 ^ e) →
        (fxComplexEnc z).length ≤ 3 * ((natEnc ((K + 1) * W1 + 1)).length + e) + 8 := by
      intro e k hk z h1 h2
      have hle : k * (W1 * 2 ^ e) ≤ ((K + 1) * W1) * 2 ^ e := by
        have : k * (W1 * 2 ^ e) = (k * W1) * 2 ^ e := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right W1 (by omega))
      have hlt : ((K + 1) * W1) * 2 ^ e < 2 ^ ((natEnc ((K + 1) * W1 + 1)).length + e) := by
        rw [pow_add, natEnc_length]
        exact Nat.mul_lt_mul_of_pos_right (lt_trans (Nat.lt_succ_self _) (Nat.lt_size_self _))
          (Nat.pow_pos (by omega : 0 < 2))
      have hsz : (natEnc (((K + 1) * W1) * 2 ^ e)).length ≤ (natEnc ((K + 1) * W1 + 1)).length + e := by
        rw [natEnc_length]; exact Nat.size_le.mpr hlt
      have hfx := fxComplexEnc_length_of_natAbs_le (le_trans h1 hle) (le_trans h2 hle)
      exact le_trans hfx (by omega)
    intro k hk z h1 h2
    exact le_trans (hgen (3 * B3 + 24) k hk z h1 h2) (by omega)
  -- Helper: size bounds for `Zmat` and each `Stage1PairOut`
  have hZmat_l : ∀ Z : List (List FxComplex), Z.length = J → (∀ r ∈ Z, r.length = 2 * Q ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ W) →
      (listBitEnc (listBitEnc fxComplexEnc) Z).length ≤ 14 * (J * Q * W) := fun Z hZl hZr => by
    have h1 := listBitEnc_length_le_uniform (listBitEnc fxComplexEnc) (6 * (Q * W)) Z (fun r hr => by
      have := listBitEnc_length_le_uniform fxComplexEnc W r (hZr r hr).2
      rw [(hZr r hr).1] at this;
        calc _ ≤ (2 * Q) * (3 * W) := le_trans this (Nat.mul_le_mul_left _ (by omega))
          _ = 6 * (Q * W) := by ring)
    rw [hZl] at h1
    have h1QW : 1 ≤ Q * W := Nat.mul_pos hQ hW_pos
    calc _ ≤ J * (14 * (Q * W)) := le_trans h1 (Nat.mul_le_mul_left J (by omega))
      _ = 14 * (J * Q * W) := by ring
  have hSP_l : ∀ sp ∈ stage1Pairs, (stage1PairOutEnc sp).length ≤ 50 * (J * (ρ3 + 1) * W) := by
    intro sp hsp
    obtain ⟨_, hult, huJ, husl, _, hvlt, hvJ, hvsl, _, hru, hrv⟩ := hSPs sp hsp
    have hhalf_l : ∀ (tags : List ℕ) (sls : List (List FxComplex)),
        tags.length ≤ ρ3 → (∀ tag ∈ tags, (natEnc tag).length ≤ W) →
        sls.length = J → (∀ sl ∈ sls, sl.length = tags.length ∧ ∀ z ∈ sl, (fxComplexEnc z).length ≤ W) →
        (stage1HalfOutEnc (tags, sls)).length ≤ 16 * (J * (ρ3 + 1) * W) := fun tags sls htr htl hslJ hsls => by
      have ht_l : (listBitEnc natEnc tags).length ≤ 3 * (J * (ρ3 + 1) * W) := by
        have h1 := listBitEnc_length_le_uniform natEnc W tags htl
        calc _ ≤ tags.length * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
          _ ≤ (ρ3 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
          _ = 3 * (1 * (ρ3 + 1) * W) := by ring
          _ ≤ 3 * (J * (ρ3 + 1) * W) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ hJ1))
      have hs_l : (listBitEnc (listBitEnc fxComplexEnc) sls).length ≤ 8 * (J * (ρ3 + 1) * W) := by
        have h1 := listBitEnc_length_le_uniform (listBitEnc fxComplexEnc) (3 * ((ρ3 + 1) * W)) sls (fun sl hsl => by
          have := listBitEnc_length_le_uniform fxComplexEnc W sl (hsls sl hsl).2
          rw [(hsls sl hsl).1] at this
          calc _ ≤ tags.length * (3 * W) := le_trans this (Nat.mul_le_mul_left _ (by omega))
            _ ≤ (ρ3 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
            _ = 3 * ((ρ3 + 1) * W) := by ring)
        rw [hslJ] at h1
        have h1_p : 1 ≤ (ρ3 + 1) * W := Nat.mul_pos (by omega) hW_pos
        calc _ ≤ J * (8 * ((ρ3 + 1) * W)) := le_trans h1 (Nat.mul_le_mul_left J (by omega))
          _ = 8 * (J * (ρ3 + 1) * W) := by ring
      dsimp only [stage1HalfOutEnc]; rw [pairBitEnc_length]; dsimp only
      have : 1 ≤ J * (ρ3 + 1) * W := Nat.mul_pos (Nat.mul_pos hJ1 (by omega)) hW_pos; omega
    have h1 := hhalf_l sp.1.1 sp.1.2 hru (fun tag ht => (hult tag ht).2) huJ husl
    have h2 := hhalf_l sp.2.1 sp.2.2 hrv (fun tag ht => (hvlt tag ht).2) hvJ (fun sl hsl =>
      ⟨(hvsl sl hsl).1, fun z hz => by
        have hA_le : A ≤ W1 * A := Nat.le_mul_of_pos_left A hW1
        exact le_trans (fxComplexEnc_length_of_natAbs_le (le_trans ((hvsl sl hsl).2 z hz).1 hA_le)
          (le_trans ((hvsl sl hsl).2 z hz).2 hA_le)) (by omega)⟩)
    have h1' : (stage1HalfOutEnc sp.1).length ≤ 16 * (J * (ρ3 + 1) * W) := h1
    have h2' : (stage1HalfOutEnc sp.2).length ≤ 16 * (J * (ρ3 + 1) * W) := h2
    dsimp only [stage1PairOutEnc]; rw [pairBitEnc_length]
    have : 1 ≤ J * (ρ3 + 1) * W := Nat.mul_pos (Nat.mul_pos hJ1 (by omega)) hW_pos; omega
  have hSPs_l : (listBitEnc stage1PairOutEnc stage1Pairs).length ≤ 102 * (J * (K + 1) * (ρ3 + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform stage1PairOutEnc (50 * (J * (ρ3 + 1) * W)) stage1Pairs hSP_l
    have hpos : 1 ≤ J * (ρ3 + 1) * W := Nat.mul_pos (Nat.mul_pos hJ1 (by omega)) hW_pos
    calc _ ≤ K * (102 * (J * (ρ3 + 1) * W)) := le_trans h1 (Nat.mul_le_mul_left K (by omega))
      _ ≤ (K + 1) * (102 * (J * (ρ3 + 1) * W)) := Nat.mul_le_mul_right _ (by omega)
      _ = 102 * (J * (K + 1) * (ρ3 + 1) * W) := by ring
  -- Outer fold invariant tracking `natAbs ≤ k * W1 * 2^(3 * B3 + 24)`!
  set st0 : Stage2AccumSt := ((cp, t), List.replicate J (List.replicate (2 * Q) (0, 0)))
  have hOuterInv : ∀ k ≤ K,
      let st := (stage1Pairs.take k).foldl (fun s sp => stage2AccumStep (s, sp)) st0
      st.1 = (cp, t) ∧ st.2.length = J ∧
      (∀ row ∈ st.2, row.length = 2 * Q ∧ ∀ z ∈ row,
        z.1.natAbs ≤ k * (W1 * 2 ^ (3 * B3 + 24)) ∧ z.2.natAbs ≤ k * (W1 * 2 ^ (3 * B3 + 24))) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨rfl, List.length_replicate .., fun row hr => ?_⟩
      rw [List.eq_of_mem_replicate hr]; refine ⟨List.length_replicate .., fun z hz => ?_⟩
      rw [List.eq_of_mem_replicate hz]; simp
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have htake : stage1Pairs.take (k + 1) = stage1Pairs.take k ++ [stage1Pairs[k]] := List.take_succ_eq_append_getElem hk
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (stage1Pairs.take k).foldl (fun s sp => stage2AccumStep (s, sp)) st0
      set sp := stage1Pairs[k]
      obtain ⟨hupw, hult, huJ, husl, hvpw, hvlt, hvJ, hvsl, hr1, hru, hrv⟩ := hSPs sp (List.getElem_mem hk)
      refine ⟨hih.1, ?_, fun row hrow => ?_⟩
      · dsimp only [stage2AccumStep]; simp [hih.2.1, huJ, hvJ]
      · dsimp only [stage2AccumStep] at hrow
        rcases List.mem_map.mp hrow with ⟨⟨curRow, uSl, vSl⟩, hmem, rfl⟩
        have hcur_mem : curRow ∈ st.2 := (List.of_mem_zip hmem).1
        have huv_mem := (List.of_mem_zip hmem).2
        have hu_mem : uSl ∈ sp.1.2 := (List.of_mem_zip huv_mem).1
        have hv_mem : vSl ∈ sp.2.2 := (List.of_mem_zip huv_mem).2
        rw [hih.1]
        have hnb := hCn cp t sp.1.1 uSl sp.2.1 vSl A W ρ1 ρ3 hW1 hQ hupw hult (husl uSl hu_mem).1
          hvpw hvlt (hvsl vSl hv_mem).1 hr1 hru hrv hW_cn hMA (husl uSl hu_mem).2 (hvsl vSl hv_mem).2
        refine ⟨by rw [fxAddLists_length, (hih.2.2 curRow hcur_mem).1, hnb.2.2.1]; omega, fun z hz => ?_⟩
        dsimp only [fxAddLists] at hz
        rcases List.mem_map.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
        have ha := (hih.2.2 curRow hcur_mem).2 a (List.of_mem_zip hab).1
        have hb := hnb.2.2.2 b (List.of_mem_zip hab).2
        rw [show cpW1 cp = W1 from rfl, show cpB3 cp = B3 from rfl] at hb
        have hmul : (k + 1) * (W1 * 2 ^ (3 * B3 + 24)) = k * (W1 * 2 ^ (3 * B3 + 24)) + W1 * 2 ^ (3 * B3 + 24) := by ring
        rw [hmul]
        exact ⟨le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ha.1 hb.1),
          le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ha.2 hb.2)⟩
  -- Bound each `tmStage2AccumStep M` call (`O(J * nodeBT)` time and `O(Sp + S2 + J * ((ρ1+1)*Q + ρ3 + 1) * W)` space)!
  have hStepB : ∀ (Z : List (List FxComplex)) (sp : Stage1PairOut),
      Z.length = J → (∀ row ∈ Z, row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W) →
      sp ∈ stage1Pairs →
      (tmStage2AccumStep M).timeOf (((cp, t), Z), sp) ≤ 5 * 10 ^ 9 * (Cbase * (J * nodeBT)) ∧
      (tmStage2AccumStep M).spaceOf (((cp, t), Z), sp) ≤ 5 * 10 ^ 5 * (Cbase * BS) := by
    intro Z sp hZl hZr hsp
    have hK_pos : 1 ≤ K := List.length_pos_of_mem hsp
    obtain ⟨hupw, hult, huJ, husl, hvpw, hvlt, hvJ, hvsl, hr1, hru, hrv⟩ := hSPs sp hsp
    -- Helper: bound `tmStage2NodeUpdateStep M` on each item `(curRow, (uSl, vSl))`!
    set nc : Stage2NodeCtx := (((cp, t), sp.1.1), sp.2.1)
    have hctx_l : (stage2CtxEnc (cp, t)).length ≤ 4 * W := by dsimp only [stage2CtxEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have huT_l : (listBitEnc natEnc sp.1.1).length ≤ 3 * ((ρ3 + 1) * W) := by
      have h1 := listBitEnc_length_le_uniform natEnc W sp.1.1 (fun tag ht => (hult tag ht).2)
      calc _ ≤ sp.1.1.length * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (ρ3 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have hvT_l : (listBitEnc natEnc sp.2.1).length ≤ 3 * ((ρ3 + 1) * W) := by
      have h1 := listBitEnc_length_le_uniform natEnc W sp.2.1 (fun tag ht => (hvlt tag ht).2)
      calc _ ≤ sp.2.1.length * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (ρ3 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have hnc_l : (stage2NodeCtxEnc nc).length ≤ 32 * ((ρ3 + 1) * W) := by
      dsimp only [stage2NodeCtxEnc, nc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
      have : W ≤ (ρ3 + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
    have hQW_nBT : Q * W ≤ nodeBT := by
      have : Q * W ≤ Q * W * L_r1 := Nat.le_mul_of_pos_right _ (by omega)
      have : 1 * (Q * W) ≤ (ρ1 + 1) * (Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hr3W_nBT : (ρ3 + 1) * W ≤ nodeBT := by
      have : (ρ3 + 1) * W ≤ (ρ3 + 1) * (W ^ 2 + ch) := Nat.mul_le_mul_left _ (by omega)
      have : 1 * ((ρ3 + 1) * W) ≤ (ρ1 + 1) * (Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hQW_BS : Q * W ≤ BS := by
      have : Q ≤ (ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1)) :=
        le_trans (Nat.le_mul_of_pos_left Q (by omega)) (Nat.le_add_right _ _)
      have := Nat.mul_le_mul_right W this; omega
    have hr3W_BS : (ρ3 + 1) * W ≤ BS := by
      have : ρ3 + 1 ≤ (ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1)) := by
        calc ρ3 + 1 ≤ (K + 1) * (ρ3 + 1) := Nat.le_mul_of_pos_left _ (by omega)
          _ ≤ Q + (K + 1) * (ρ3 + 1) := Nat.le_add_left _ _
          _ ≤ J * (Q + (K + 1) * (ρ3 + 1)) := Nat.le_mul_of_pos_left _ hJ1
          _ ≤ _ := Nat.le_add_left _ _
      have := Nat.mul_le_mul_right W this; omega
    have hSnode_BS : Sp + S2 + ((ρ1 + 1) * Q + ρ3 + 1) * W ≤ BS := by
      have : (ρ1 + 1) * Q + ρ3 + 1 ≤ (ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1)) := by
        have h1 : ρ3 + 1 ≤ J * (Q + (K + 1) * (ρ3 + 1)) := by
          calc ρ3 + 1 ≤ (K + 1) * (ρ3 + 1) := Nat.le_mul_of_pos_left _ (by omega)
            _ ≤ Q + (K + 1) * (ρ3 + 1) := Nat.le_add_left _ _
            _ ≤ J * (Q + (K + 1) * (ρ3 + 1)) := Nat.le_mul_of_pos_left _ hJ1
        omega
      have := Nat.mul_le_mul_right W this; omega
    have h1_nBT : nodeBT ≤ Cbase * nodeBT := Nat.le_mul_of_pos_left _ (by omega)
    have h1_BS : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left _ (by omega)
    set items := Z.zip (sp.1.2.zip sp.2.2)
    have hitems_len : items.length = J := by simp [items, hZl, huJ, hvJ]
    have hitem_step : ∀ it ∈ items,
        (tmStage2NodeUpdateStep M).timeOf (nc, it) ≤ 5 * 10 ^ 7 * (Cbase * nodeBT) ∧
        (tmStage2NodeUpdateStep M).spaceOf (nc, it) ≤ 40000 * (Cbase * BS) ∧
        (listBitEnc fxComplexEnc (fxAddLists (it.1, stage2NodePairFn (cp, t) ((sp.1.1, it.2.1), (sp.2.1, it.2.2))))).length ≤ 14 * (Q * W) := by
      intro it hit
      have hcur_mem : it.1 ∈ Z := (List.of_mem_zip hit).1
      have huv_mem := (List.of_mem_zip hit).2
      have hu_mem : it.2.1 ∈ sp.1.2 := (List.of_mem_zip huv_mem).1
      have hv_mem : it.2.2 ∈ sp.2.2 := (List.of_mem_zip huv_mem).2
      have hnb := hCn cp t sp.1.1 it.2.1 sp.2.1 it.2.2 A W ρ1 ρ3 hW1 hQ hupw hult (husl _ hu_mem).1
        hvpw hvlt (hvsl _ hv_mem).1 hr1 hru hrv hW_cn hMA (husl _ hu_mem).2 (hvsl _ hv_mem).2
      set nodeRes := stage2NodePairFn (cp, t) ((sp.1.1, it.2.1), (sp.2.1, it.2.2))
      have hnode_el : ∀ z ∈ nodeRes, (fxComplexEnc z).length ≤ W := fun z hz =>
        hZ_natAbs_enc 1 (by omega) z (by simpa using (hnb.2.2.2 z hz).1) (by simpa using (hnb.2.2.2 z hz).2)
      have hcur_l : (listBitEnc fxComplexEnc it.1).length ≤ 6 * (Q * W) := by
        have h1 := listBitEnc_length_le_uniform fxComplexEnc W it.1 (hZr _ hcur_mem).2
        rw [(hZr _ hcur_mem).1] at h1;
          calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
            _ = 6 * (Q * W) := by ring
      have huSl_l : (listBitEnc fxComplexEnc it.2.1).length ≤ 3 * ((ρ3 + 1) * W) := by
        have h1 := listBitEnc_length_le_uniform fxComplexEnc W it.2.1 (husl _ hu_mem).2
        rw [(husl _ hu_mem).1] at h1;
          calc _ ≤ sp.1.1.length * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
            _ ≤ (ρ3 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
            _ = _ := by ring
      have hvSl_l : (listBitEnc fxComplexEnc it.2.2).length ≤ 3 * ((ρ3 + 1) * W) := by
        have h1 := listBitEnc_length_le_uniform fxComplexEnc W it.2.2 (fun z hz => by
          have hA_le : A ≤ W1 * A := Nat.le_mul_of_pos_left A hW1
          exact le_trans (fxComplexEnc_length_of_natAbs_le (le_trans ((hvsl _ hv_mem).2 z hz).1 hA_le)
            (le_trans ((hvsl _ hv_mem).2 z hz).2 hA_le)) (by omega))
        rw [(hvsl _ hv_mem).1] at h1;
          calc _ ≤ sp.2.1.length * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
            _ ≤ (ρ3 + 1) * (3 * W) := Nat.mul_le_mul_right _ (by omega)
            _ = _ := by ring
      have hnode_l : (listBitEnc fxComplexEnc nodeRes).length ≤ 6 * (Q * W) := by
        have h1 := listBitEnc_length_le_uniform fxComplexEnc W nodeRes hnode_el
        rw [hnb.2.2.1] at h1;
          calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
            _ = 6 * (Q * W) := by ring
      have hout_l : (listBitEnc fxComplexEnc (fxAddLists (it.1, nodeRes))).length ≤ 14 * (Q * W) := by
        have h1 := listBitEnc_length_le_uniform fxComplexEnc (3 * W) (fxAddLists (it.1, nodeRes)) (fun z hz => by
          dsimp only [fxAddLists] at hz; rcases List.mem_map.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
          exact le_trans (fxAdd_enc_le ((hZr _ hcur_mem).2 a (List.of_mem_zip hab).1) (hnode_el b (List.of_mem_zip hab).2)) (by omega))
        rw [fxAddLists_length, (hZr _ hcur_mem).1, hnb.2.2.1, min_self] at h1
        calc _ ≤ (2 * Q) * (7 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
          _ = 14 * (Q * W) := by ring
      have hadd_b := hCadd (it.1, nodeRes) trivial; dsimp only at hadd_b
      have hadd_in : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (it.1, nodeRes)).length + 1 ≤ 22 * (Q * W) := by
        rw [pairBitEnc_length]; dsimp only; have : 1 ≤ Q * W := Nat.mul_pos hQ hW_pos; omega
      have hadd_t : tmFxAddLists.timeOf (it.1, nodeRes) ≤ 22 * (Cbase * nodeBT) :=
        le_trans hadd_b.1 (le_trans (Nat.mul_le_mul_left Cadd (le_trans hadd_in (Nat.mul_le_mul_left 22 hQW_nBT))) (by
          calc Cadd * (22 * nodeBT) = 22 * (Cadd * nodeBT) := by ring
            _ ≤ 22 * (Cbase * nodeBT) := Nat.mul_le_mul_left 22 (Nat.mul_le_mul_right _ (by omega))))
      have hadd_s : tmFxAddLists.spaceOf (it.1, nodeRes) ≤ 22 * (Cbase * BS) :=
        le_trans hadd_b.2.1 (le_trans (Nat.mul_le_mul_left Cadd (le_trans hadd_in (Nat.mul_le_mul_left 22 hQW_BS))) (by
          calc Cadd * (22 * BS) = 22 * (Cadd * BS) := by ring
            _ ≤ 22 * (Cbase * BS) := Nat.mul_le_mul_left 22 (Nat.mul_le_mul_right _ (by omega))))
      have hnb_t : (tmConvStage2NodePair M).timeOf ((cp, t), ((sp.1.1, it.2.1), (sp.2.1, it.2.2))) ≤ Cbase * nodeBT :=
        le_trans hnb.1 (Nat.mul_le_mul_right _ (by omega))
      have hnb_s : (tmConvStage2NodePair M).spaceOf ((cp, t), ((sp.1.1, it.2.1), (sp.2.1, it.2.2))) ≤ Cbase * BS :=
        le_trans hnb.2.1 (Nat.mul_le_mul (by omega) hSnode_BS)
      -- Chain `tmStage2NodeUpdateStep M`
      let mNC := TM2Spec.fst stage2NodeCtxEnc stage2NodeItemEnc
      let mIt := TM2Spec.snd stage2NodeCtxEnc stage2NodeItemEnc
      let mCtxUT := TM2Spec.comp mNC (TM2Spec.fst (pairBitEnc stage2CtxEnc (listBitEnc natEnc)) (listBitEnc natEnc))
      let mVTags := TM2Spec.comp mNC (TM2Spec.snd (pairBitEnc stage2CtxEnc (listBitEnc natEnc)) (listBitEnc natEnc))
      let mCtx := TM2Spec.comp mCtxUT (TM2Spec.fst stage2CtxEnc (listBitEnc natEnc))
      let mUTags := TM2Spec.comp mCtxUT (TM2Spec.snd stage2CtxEnc (listBitEnc natEnc))
      let mCur := TM2Spec.comp mIt (TM2Spec.fst (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
      let mUV := TM2Spec.comp mIt (TM2Spec.snd (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
      let mUSl := TM2Spec.comp mUV (TM2Spec.fst (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
      let mVSl := TM2Spec.comp mUV (TM2Spec.snd (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
      let mNode := TM2Spec.comp (TM2Spec.pair mCtx (TM2Spec.pair (TM2Spec.pair mUTags mUSl) (TM2Spec.pair mVTags mVSl)))
        (tmConvStage2NodePair M)
      have huv_l : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) it.2).length ≤ 12 * ((ρ3 + 1) * W) := by
        rw [pairBitEnc_length]; have : 1 ≤ (ρ3 + 1) * W := Nat.mul_pos (by omega) hW_pos; omega
      have hit_l : (stage2NodeItemEnc it).length ≤ 14 * (Q * W) + 14 * ((ρ3 + 1) * W) := by
        dsimp only [stage2NodeItemEnc]; rw [pairBitEnc_length]; have : 1 ≤ (ρ3 + 1) * W := Nat.mul_pos (by omega) hW_pos; omega
      have hpin_l : (pairBitEnc stage2NodeCtxEnc stage2NodeItemEnc (nc, it)).length ≤ 14 * (Q * W) + 84 * ((ρ3 + 1) * W) := by
        rw [pairBitEnc_length]; dsimp only; have : 1 ≤ (ρ3 + 1) * W := Nat.mul_pos (by omega) hW_pos; omega
      have hctxUT_l : (pairBitEnc stage2CtxEnc (listBitEnc natEnc) nc.1).length ≤ 12 * ((ρ3 + 1) * W) := by
        dsimp only [nc]; rw [pairBitEnc_length]; dsimp only; have : W ≤ (ρ3 + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
      have hW_nBT : W ≤ nodeBT := le_trans (Nat.le_mul_of_pos_left W hQ) hQW_nBT
      have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W hQ) hQW_BS
      have h1_nBT : nodeBT ≤ Cbase * nodeBT := Nat.le_mul_of_pos_left _ (by omega)
      have ⟨hNC_t, hNC_s⟩ := tm_fst_ts _ _ (nc, it) hnc_l hit_l
      have ⟨hIt_t, hIt_s⟩ := tm_snd_ts _ _ (nc, it) hnc_l hit_l
      have ⟨hCUTf_t, hCUTf_s⟩ := tm_fst_ts _ _ nc hctxUT_l hvT_l
      have ⟨hCUT_t0, hCUT_s0⟩ := tm_comp_ts mNC (TM2Spec.fst _ _) (nc, it) hNC_t hNC_s hCUTf_t hCUTf_s hpin_l hnc_l hctxUT_l
      have hCUT_t : mCtxUT.timeOf (nc, it) ≤ 5000 * nodeBT := le_trans hCUT_t0 (by omega)
      have hCUT_s : mCtxUT.spaceOf (nc, it) ≤ 2000 * BS := le_trans hCUT_s0 (by omega)
      have ⟨hVTf_t, hVTf_s⟩ := tm_snd_ts _ _ nc hctxUT_l hvT_l
      have ⟨hVT_t0, hVT_s0⟩ := tm_comp_ts mNC (TM2Spec.snd _ _) (nc, it) hNC_t hNC_s hVTf_t hVTf_s hpin_l hnc_l hvT_l
      have hVT_t : mVTags.timeOf (nc, it) ≤ 5000 * nodeBT := le_trans hVT_t0 (by omega)
      have hVT_s : mVTags.spaceOf (nc, it) ≤ 2000 * BS := le_trans hVT_s0 (by omega)
      have ⟨hCtxf_t, hCtxf_s⟩ := tm_fst_ts _ _ nc.1 hctx_l huT_l
      have ⟨hCtx_t0, hCtx_s0⟩ := tm_comp_ts mCtxUT (TM2Spec.fst _ _) (nc, it) hCUT_t hCUT_s hCtxf_t hCtxf_s hpin_l hctxUT_l hctx_l
      have hCtx_t : mCtx.timeOf (nc, it) ≤ 20000 * nodeBT := le_trans hCtx_t0 (by omega)
      have hCtx_s : mCtx.spaceOf (nc, it) ≤ 3000 * BS := le_trans hCtx_s0 (by omega)
      have ⟨hUTf_t, hUTf_s⟩ := tm_snd_ts _ _ nc.1 hctx_l huT_l
      have ⟨hUT_t0, hUT_s0⟩ := tm_comp_ts mCtxUT (TM2Spec.snd _ _) (nc, it) hCUT_t hCUT_s hUTf_t hUTf_s hpin_l hctxUT_l huT_l
      have hUT_t : mUTags.timeOf (nc, it) ≤ 20000 * nodeBT := le_trans hUT_t0 (by omega)
      have hUT_s : mUTags.spaceOf (nc, it) ≤ 3000 * BS := le_trans hUT_s0 (by omega)
      have ⟨hCurf_t, hCurf_s⟩ := tm_fst_ts _ _ it hcur_l huv_l
      have ⟨hCur_t0, hCur_s0⟩ := tm_comp_ts mIt (TM2Spec.fst _ _) (nc, it) hIt_t hIt_s hCurf_t hCurf_s hpin_l hit_l hcur_l
      have hCur_t : mCur.timeOf (nc, it) ≤ 5000 * nodeBT := le_trans hCur_t0 (by omega)
      have hCur_s : mCur.spaceOf (nc, it) ≤ 2000 * BS := le_trans hCur_s0 (by omega)
      have ⟨hUVf_t, hUVf_s⟩ := tm_snd_ts _ _ it hcur_l huv_l
      have ⟨hUV_t0, hUV_s0⟩ := tm_comp_ts mIt (TM2Spec.snd _ _) (nc, it) hIt_t hIt_s hUVf_t hUVf_s hpin_l hit_l huv_l
      have hUV_t : mUV.timeOf (nc, it) ≤ 5000 * nodeBT := le_trans hUV_t0 (by omega)
      have hUV_s : mUV.spaceOf (nc, it) ≤ 2000 * BS := le_trans hUV_s0 (by omega)
      have ⟨hUSf_t, hUSf_s⟩ := tm_fst_ts _ _ it.2 huSl_l hvSl_l
      have ⟨hUS_t0, hUS_s0⟩ := tm_comp_ts mUV (TM2Spec.fst _ _) (nc, it) hUV_t hUV_s hUSf_t hUSf_s hpin_l huv_l huSl_l
      have hUS_t : mUSl.timeOf (nc, it) ≤ 20000 * nodeBT := le_trans hUS_t0 (by omega)
      have hUS_s : mUSl.spaceOf (nc, it) ≤ 3000 * BS := le_trans hUS_s0 (by omega)
      have ⟨hVSf_t, hVSf_s⟩ := tm_snd_ts _ _ it.2 huSl_l hvSl_l
      have ⟨hVS_t0, hVS_s0⟩ := tm_comp_ts mUV (TM2Spec.snd _ _) (nc, it) hUV_t hUV_s hVSf_t hVSf_s hpin_l huv_l hvSl_l
      have hVS_t : mVSl.timeOf (nc, it) ≤ 20000 * nodeBT := le_trans hVS_t0 (by omega)
      have hVS_s : mVSl.spaceOf (nc, it) ≤ 3000 * BS := le_trans hVS_s0 (by omega)
      have ⟨hUD_t0, hUD_s0, hUD_o⟩ := tm_pair_ts mUTags mUSl (nc, it) hUT_t hUT_s hUS_t hUS_s hpin_l huT_l huSl_l
      have hUD_t : (TM2Spec.pair mUTags mUSl).timeOf (nc, it) ≤ 10 ^ 5 * nodeBT := le_trans hUD_t0 (by omega)
      have hUD_s : (TM2Spec.pair mUTags mUSl).spaceOf (nc, it) ≤ 7000 * BS := le_trans hUD_s0 (by omega)
      have ⟨hVD_t0, hVD_s0, hVD_o⟩ := tm_pair_ts mVTags mVSl (nc, it) hVT_t hVT_s hVS_t hVS_s hpin_l hvT_l hvSl_l
      have hVD_t : (TM2Spec.pair mVTags mVSl).timeOf (nc, it) ≤ 10 ^ 5 * nodeBT := le_trans hVD_t0 (by omega)
      have hVD_s : (TM2Spec.pair mVTags mVSl).spaceOf (nc, it) ≤ 7000 * BS := le_trans hVD_s0 (by omega)
      have ⟨hND_t0, hND_s0, hND_o⟩ := tm_pair_ts _ _ (nc, it) hUD_t hUD_s hVD_t hVD_s hpin_l hUD_o hVD_o
      have hND_t : (TM2Spec.pair (TM2Spec.pair mUTags mUSl) (TM2Spec.pair mVTags mVSl)).timeOf (nc, it) ≤ 5 * 10 ^ 5 * nodeBT := le_trans hND_t0 (by omega)
      have hND_s : (TM2Spec.pair (TM2Spec.pair mUTags mUSl) (TM2Spec.pair mVTags mVSl)).spaceOf (nc, it) ≤ 15000 * BS := le_trans hND_s0 (by omega)
      have ⟨hNI_t0, hNI_s0, hNI_o⟩ := tm_pair_ts mCtx _ (nc, it) hCtx_t hCtx_s hND_t hND_s hpin_l hctx_l hND_o
      have hNI_t : (TM2Spec.pair mCtx (TM2Spec.pair (TM2Spec.pair mUTags mUSl) (TM2Spec.pair mVTags mVSl))).timeOf (nc, it) ≤ 2 * 10 ^ 6 * nodeBT := le_trans hNI_t0 (by omega)
      have hNI_s : (TM2Spec.pair mCtx (TM2Spec.pair (TM2Spec.pair mUTags mUSl) (TM2Spec.pair mVTags mVSl))).spaceOf (nc, it) ≤ 20000 * BS := le_trans hNI_s0 (by omega)
      have ⟨hNd_t0, hNd_s0⟩ := tm_comp_ts _ (tmConvStage2NodePair M) (nc, it) hNI_t hNI_s hnb_t hnb_s hpin_l hNI_o hnode_l
      have hNd_t : mNode.timeOf (nc, it) ≤ 5 * 10 ^ 6 * (Cbase * nodeBT) := le_trans hNd_t0 (by omega)
      have hNd_s : mNode.spaceOf (nc, it) ≤ 25000 * (Cbase * BS) := le_trans hNd_s0 (by omega)
      have ⟨hCN_t, hCN_s, hCN_o⟩ := tm_pair_ts mCur mNode (nc, it) hCur_t hCur_s hNd_t hNd_s hpin_l hcur_l hnode_l
      have ⟨hAdd_t, hAdd_s⟩ := tm_comp_ts _ tmFxAddLists (nc, it) hCN_t hCN_s hadd_t hadd_s hpin_l hCN_o hout_l
      have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mNC _ (nc, it) hNC_t hNC_s hAdd_t hAdd_s hpin_l hnc_l hout_l
      refine ⟨?_, ?_, hout_l⟩
      · unfold tmStage2NodeUpdateStep
        change (TM2Spec.pair mNC (TM2Spec.comp (TM2Spec.pair mCur mNode) tmFxAddLists)).timeOf (nc, it) ≤ 5 * 10 ^ 7 * (Cbase * nodeBT)
        exact le_trans hAll_t (by omega)
      · unfold tmStage2NodeUpdateStep
        change (TM2Spec.pair mNC (TM2Spec.comp (TM2Spec.pair mCur mNode) tmFxAddLists)).spaceOf (nc, it) ≤ 40000 * (Cbase * BS)
        exact le_trans hAll_s (by omega)
    -- Apply `tmListScanMap_constState_bounds` over `items` (length `J`)!
    have hscan := tmListScanMap_constState_bounds stage2NodeCtxEnc stage2NodeItemEnc (listBitEnc fxComplexEnc)
      (fun (c : Stage2NodeCtx) (it : Stage2NodeItem) =>
        fxAddLists (it.1, stage2NodePairFn c.1.1 ((c.1.2, it.2.1), (c.2, it.2.2))))
      (tmStage2NodeUpdateStep M) nc items (fun _ => 5 * 10 ^ 7 * (Cbase * nodeBT)) (fun _ => 14 * (Q * W))
      (40000 * (Cbase * BS)) (fun it hit => (hitem_step it hit).1) (fun it hit => (hitem_step it hit).2.1)
      (fun it hit => (hitem_step it hit).2.2)
    have hsumT : (items.map fun _ => 5 * 10 ^ 7 * (Cbase * nodeBT)).sum = 5 * 10 ^ 7 * (Cbase * (J * nodeBT)) := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, hitems_len]; ring
    have hsumO : (items.map fun _ => 14 * (Q * W)).sum = 14 * (J * Q * W) := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, hitems_len]; ring
    have hZ_l := hZmat_l Z hZl hZr
    have hSP_l' := hSP_l sp hsp
    have hJ_JQW_loc : J ≤ J * Q * W := by
      calc J ≤ J * (Q * W) := Nat.le_mul_of_pos_right J (Nat.mul_pos hQ hW_pos)
        _ = J * Q * W := by ring
    have hitems_l : (listBitEnc stage2NodeItemEnc items).length ≤ 200 * (J * Q * W) + 200 * (J * (ρ3 + 1) * W) := by
      dsimp only [items, stage2NodeItemEnc]
      have h1 := listBitEnc_zip_length_le (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)) Z (sp.1.2.zip sp.2.2)
      have h2 := listBitEnc_zip_length_le (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) sp.1.2 sp.2.2
      have h3 : (listBitEnc (listBitEnc fxComplexEnc) sp.1.2).length ≤ 50 * (J * (ρ3 + 1) * W) := by
        dsimp only [stage1PairOutEnc, stage1HalfOutEnc] at hSP_l'; simp only [pairBitEnc_length] at hSP_l'; omega
      have h4 : (listBitEnc (listBitEnc fxComplexEnc) sp.2.2).length ≤ 50 * (J * (ρ3 + 1) * W) := by
        dsimp only [stage1PairOutEnc, stage1HalfOutEnc] at hSP_l'; simp only [pairBitEnc_length] at hSP_l'; omega
      omega
    have hJQW_JnBT : J * Q * W ≤ J * nodeBT := by
      calc J * Q * W = J * (Q * W) := by ring
        _ ≤ J * nodeBT := Nat.mul_le_mul_left J hQW_nBT
    have hJr3W_JnBT : J * (ρ3 + 1) * W ≤ J * nodeBT := by
      calc J * (ρ3 + 1) * W = J * ((ρ3 + 1) * W) := by ring
        _ ≤ J * nodeBT := Nat.mul_le_mul_left J hr3W_nBT
    have hJQW_BS : J * Q * W ≤ BS := by
      have : J * Q ≤ (ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1)) :=
        le_trans (Nat.mul_le_mul_left J (Nat.le_add_right Q _)) (Nat.le_add_left _ _)
      have := Nat.mul_le_mul_right W this; omega
    have hJr3W_BS : J * (ρ3 + 1) * W ≤ BS := by
      have : J * (ρ3 + 1) ≤ (ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1)) := by
        have h1 : ρ3 + 1 ≤ Q + (K + 1) * (ρ3 + 1) :=
          le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_left _ _)
        exact le_trans (Nat.mul_le_mul_left J h1) (Nat.le_add_left _ _)
      have := Nat.mul_le_mul_right W this; omega
    have hscan_t : (tmListScanMap stage2NodeCtxEnc stage2NodeItemEnc (listBitEnc fxComplexEnc) _
        (tmStage2NodeUpdateStep M)).timeOf (nc, items) ≤ 2 * 10 ^ 8 * (Cbase * (J * nodeBT)) := by
      have h0 := hscan.1; rw [hsumT, hsumO, hitems_len] at h0
      have h24 : 24 * (J + 1) * ((stage2NodeCtxEnc nc).length + 3) ≤ 1700 * (J * (ρ3 + 1) * W) := by
        have hpos : 1 ≤ (ρ3 + 1) * W := Nat.mul_pos (by omega) hW_pos
        calc _ ≤ 24 * (2 * J) * (35 * ((ρ3 + 1) * W)) := Nat.mul_le_mul (Nat.mul_le_mul_left 24 (by omega)) (by omega)
          _ = 1680 * (J * (ρ3 + 1) * W) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by clear * -; omega)
      have h1_JnBT : J * nodeBT ≤ Cbase * (J * nodeBT) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hscan_s : (tmListScanMap stage2NodeCtxEnc stage2NodeItemEnc (listBitEnc fxComplexEnc) _
        (tmStage2NodeUpdateStep M)).spaceOf (nc, items) ≤ 10 ^ 5 * (Cbase * BS) := by
      have h0 := hscan.2.1; rw [hsumO, hitems_len] at h0
      omega
    have hnewZ_l : (listBitEnc (listBitEnc fxComplexEnc) (items.map fun it =>
        fxAddLists (it.1, stage2NodePairFn (cp, t) ((sp.1.1, it.2.1), (sp.2.1, it.2.2))))).length ≤ 60 * (J * Q * W) := by
      have h0 := hscan.2.2; rw [hsumO, hitems_len] at h0
      change (listBitEnc (listBitEnc fxComplexEnc) (items.map fun it =>
        fxAddLists (it.1, stage2NodePairFn (cp, t) ((sp.1.1, it.2.1), (sp.2.1, it.2.2))))).length ≤ _ at h0
      omega
    -- Chain `tmStage2AccumStep M`!
    let mSt := TM2Spec.fst stage2AccumStEnc stage1PairOutEnc
    let mSP := TM2Spec.snd stage2AccumStEnc stage1PairOutEnc
    let mCtx := TM2Spec.comp mSt (TM2Spec.fst stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc)))
    let mZmat := TM2Spec.comp mSt (TM2Spec.snd stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc)))
    let mH1 := TM2Spec.comp mSP (TM2Spec.fst stage1HalfOutEnc stage1HalfOutEnc)
    let mH2 := TM2Spec.comp mSP (TM2Spec.snd stage1HalfOutEnc stage1HalfOutEnc)
    let mUTags := TM2Spec.comp mH1 (TM2Spec.fst (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc)))
    let mUSlices := TM2Spec.comp mH1 (TM2Spec.snd (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc)))
    let mVTags := TM2Spec.comp mH2 (TM2Spec.fst (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc)))
    let mVSlices := TM2Spec.comp mH2 (TM2Spec.snd (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc)))
    let mNC := TM2Spec.pair (TM2Spec.pair mCtx mUTags) mVTags
    let mUVSl := TM2Spec.comp (TM2Spec.pair mUSlices mVSlices)
      (tmZipList (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
    let mItems := TM2Spec.comp (TM2Spec.pair mZmat mUVSl)
      (tmZipList (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
    let mNewZ := TM2Spec.comp (TM2Spec.pair mNC mItems)
      (tmListScanMap stage2NodeCtxEnc stage2NodeItemEnc (listBitEnc fxComplexEnc) _ (tmStage2NodeUpdateStep M))
    have hst_l : (stage2AccumStEnc ((cp, t), Z)).length ≤ 24 * (J * Q * W) := by
      dsimp only [stage2AccumStEnc]; rw [pairBitEnc_length]; dsimp only
      have : W ≤ J * Q * W := Nat.le_mul_of_pos_left W (Nat.mul_pos hJ1 hQ); omega
    have hpin_l : (pairBitEnc stage2AccumStEnc stage1PairOutEnc (((cp, t), Z), sp)).length ≤
        50 * (J * Q * W) + 52 * (J * (ρ3 + 1) * W) := by
      rw [pairBitEnc_length]; dsimp only; have : 1 ≤ J * Q * W := Nat.mul_pos (Nat.mul_pos hJ1 hQ) hW_pos; omega
    have hH1_l : (stage1HalfOutEnc sp.1).length ≤ 50 * (J * (ρ3 + 1) * W) := by
      dsimp only [stage1PairOutEnc] at hSP_l'; rw [pairBitEnc_length] at hSP_l'; omega
    have hH2_l : (stage1HalfOutEnc sp.2).length ≤ 50 * (J * (ρ3 + 1) * W) := by
      dsimp only [stage1PairOutEnc] at hSP_l'; rw [pairBitEnc_length] at hSP_l'; omega
    have hUSl_l : (listBitEnc (listBitEnc fxComplexEnc) sp.1.2).length ≤ 50 * (J * (ρ3 + 1) * W) := by
      dsimp only [stage1HalfOutEnc] at hH1_l; rw [pairBitEnc_length] at hH1_l; omega
    have hVSl_l : (listBitEnc (listBitEnc fxComplexEnc) sp.2.2).length ≤ 50 * (J * (ρ3 + 1) * W) := by
      dsimp only [stage1HalfOutEnc] at hH2_l; rw [pairBitEnc_length] at hH2_l; omega
    have hUVSl_l : (listBitEnc (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)) (sp.1.2.zip sp.2.2)).length ≤ 200 * (J * (ρ3 + 1) * W) := by
      have := listBitEnc_zip_length_le (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) sp.1.2 sp.2.2; omega
    have ⟨hSt_t, hSt_s⟩ := tm_fst_ts _ _ (((cp, t), Z), sp) hst_l hSP_l'
    have ⟨hSP_t, hSP_s⟩ := tm_snd_ts _ _ (((cp, t), Z), sp) hst_l hSP_l'
    have ⟨hCtxf_t, hCtxf_s⟩ := tm_fst_ts _ _ ((cp, t), Z) hctx_l hZ_l
    have ⟨hCtx_t, hCtx_s⟩ := tm_comp_ts mSt (TM2Spec.fst _ _) (((cp, t), Z), sp) hSt_t hSt_s hCtxf_t hCtxf_s hpin_l hst_l hctx_l
    have ⟨hZf_t, hZf_s⟩ := tm_snd_ts _ _ ((cp, t), Z) hctx_l hZ_l
    have ⟨hZ_t, hZ_s⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) (((cp, t), Z), sp) hSt_t hSt_s hZf_t hZf_s hpin_l hst_l hZ_l
    have ⟨hH1f_t, hH1f_s⟩ := tm_fst_ts _ _ sp hH1_l hH2_l
    have ⟨hH1_t, hH1_s⟩ := tm_comp_ts mSP (TM2Spec.fst _ _) (((cp, t), Z), sp) hSP_t hSP_s hH1f_t hH1f_s hpin_l hSP_l' hH1_l
    have ⟨hH2f_t, hH2f_s⟩ := tm_snd_ts _ _ sp hH1_l hH2_l
    have ⟨hH2_t, hH2_s⟩ := tm_comp_ts mSP (TM2Spec.snd _ _) (((cp, t), Z), sp) hSP_t hSP_s hH2f_t hH2f_s hpin_l hSP_l' hH2_l
    have ⟨hUTf_t, hUTf_s⟩ := tm_fst_ts _ _ sp.1 huT_l hUSl_l
    have ⟨hUT_t, hUT_s⟩ := tm_comp_ts mH1 (TM2Spec.fst _ _) (((cp, t), Z), sp) hH1_t hH1_s hUTf_t hUTf_s hpin_l hH1_l huT_l
    have ⟨hUSf_t, hUSf_s⟩ := tm_snd_ts _ _ sp.1 huT_l hUSl_l
    have ⟨hUS_t, hUS_s⟩ := tm_comp_ts mH1 (TM2Spec.snd _ _) (((cp, t), Z), sp) hH1_t hH1_s hUSf_t hUSf_s hpin_l hH1_l hUSl_l
    have ⟨hVTf_t, hVTf_s⟩ := tm_fst_ts _ _ sp.2 hvT_l hVSl_l
    have ⟨hVT_t, hVT_s⟩ := tm_comp_ts mH2 (TM2Spec.fst _ _) (((cp, t), Z), sp) hH2_t hH2_s hVTf_t hVTf_s hpin_l hH2_l hvT_l
    have ⟨hVSf_t, hVSf_s⟩ := tm_snd_ts _ _ sp.2 hvT_l hVSl_l
    have ⟨hVS_t, hVS_s⟩ := tm_comp_ts mH2 (TM2Spec.snd _ _) (((cp, t), Z), sp) hH2_t hH2_s hVSf_t hVSf_s hpin_l hH2_l hVSl_l
    have ⟨hCUT_t, hCUT_s, hCUT_o⟩ := tm_pair_ts mCtx mUTags (((cp, t), Z), sp) hCtx_t hCtx_s hUT_t hUT_s hpin_l hctx_l huT_l
    have ⟨hNC_t, hNC_s, hNC_o⟩ := tm_pair_ts _ mVTags (((cp, t), Z), sp) hCUT_t hCUT_s hVT_t hVT_s hpin_l hCUT_o hvT_l
    have ⟨hUSV_t, hUSV_s, hUSV_o⟩ := tm_pair_ts mUSlices mVSlices (((cp, t), Z), sp) hUS_t hUS_s hVS_t hVS_s hpin_l hUSl_l hVSl_l
    have hz1_t : (tmZipList (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)).timeOf (sp.1.2, sp.2.2) ≤ 5000 * (J * (ρ3 + 1) * W) := by
      have h0 := tmZipList_timeOf_le (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (sp.1.2, sp.2.2)
      have hpos : 1 ≤ J * (ρ3 + 1) * W := Nat.mul_pos (Nat.mul_pos hJ1 (by omega)) hW_pos
      dsimp only at h0; omega
    have hz1_s : (tmZipList (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)).spaceOf (sp.1.2, sp.2.2) ≤ 5000 * (J * (ρ3 + 1) * W) := by
      have h0 := tmZipList_spaceOf_le (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (sp.1.2, sp.2.2)
      have hpos : 1 ≤ J * (ρ3 + 1) * W := Nat.mul_pos (Nat.mul_pos hJ1 (by omega)) hW_pos
      dsimp only at h0; omega
    have ⟨hUVS_t, hUVS_s⟩ := tm_comp_ts _ (tmZipList _ _) (((cp, t), Z), sp) hUSV_t hUSV_s hz1_t hz1_s hpin_l hUSV_o hUVSl_l
    have ⟨hZUV_t, hZUV_s, hZUV_o⟩ := tm_pair_ts mZmat mUVSl (((cp, t), Z), sp) hZ_t hZ_s hUVS_t hUVS_s hpin_l hZ_l hUVSl_l
    have hz2_t : (tmZipList (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))).timeOf (Z, sp.1.2.zip sp.2.2) ≤
        10000 * (J * Q * W) + 10000 * (J * (ρ3 + 1) * W) := by
      have h0 := tmZipList_timeOf_le (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)) (Z, sp.1.2.zip sp.2.2)
      have hpos : 1 ≤ J * Q * W := Nat.mul_pos (Nat.mul_pos hJ1 hQ) hW_pos
      dsimp only at h0; omega
    have hz2_s : (tmZipList (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))).spaceOf (Z, sp.1.2.zip sp.2.2) ≤
        10000 * (J * Q * W) + 10000 * (J * (ρ3 + 1) * W) := by
      have h0 := tmZipList_spaceOf_le (listBitEnc fxComplexEnc) (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)) (Z, sp.1.2.zip sp.2.2)
      have hpos : 1 ≤ J * Q * W := Nat.mul_pos (Nat.mul_pos hJ1 hQ) hW_pos
      dsimp only at h0; omega
    have ⟨hIts_t, hIts_s⟩ := tm_comp_ts _ (tmZipList _ _) (((cp, t), Z), sp) hZUV_t hZUV_s hz2_t hz2_s hpin_l hZUV_o hitems_l
    have ⟨hNI_t, hNI_s, hNI_o⟩ := tm_pair_ts mNC mItems (((cp, t), Z), sp) hNC_t hNC_s hIts_t hIts_s hpin_l hNC_o hitems_l
    have hnewZ_scan_l : (listBitEnc (listBitEnc fxComplexEnc)
        (listScanMap (fun q : Stage2NodeCtx × Stage2NodeItem =>
          (q.1, fxAddLists (q.2.1, stage2NodePairFn q.1.1.1 ((q.1.1.2, q.2.2.1), (q.1.2, q.2.2.2)))))
          nc items)).length ≤ 60 * (J * Q * W) := by
      rw [listScanMap_constState_eq (g := fun (c : Stage2NodeCtx) (it : Stage2NodeItem) =>
        fxAddLists (it.1, stage2NodePairFn c.1.1 ((c.1.2, it.2.1), (c.2, it.2.2))))]
      exact hnewZ_l
    have ⟨hNZ_t, hNZ_s⟩ := tm_comp_ts _ (tmListScanMap stage2NodeCtxEnc stage2NodeItemEnc (listBitEnc fxComplexEnc) _ (tmStage2NodeUpdateStep M))
      (((cp, t), Z), sp) hNI_t hNI_s hscan_t hscan_s hpin_l hNI_o hnewZ_scan_l
    have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mNewZ (((cp, t), Z), sp) hCtx_t hCtx_s hNZ_t hNZ_s hpin_l hctx_l hnewZ_scan_l
    have h1_JnBT : J * nodeBT ≤ Cbase * (J * nodeBT) := Nat.le_mul_of_pos_left _ (by omega)
    have hW_JQW : W ≤ J * Q * W := Nat.le_mul_of_pos_left W (Nat.mul_pos hJ1 hQ)
    have hr3W_JnBT : (ρ3 + 1) * W ≤ J * nodeBT := le_trans hr3W_nBT (Nat.le_mul_of_pos_left nodeBT hJ1)
    refine ⟨?_, ?_⟩
    · unfold tmStage2AccumStep
      change (TM2Spec.pair mCtx mNewZ).timeOf (((cp, t), Z), sp) ≤ 5 * 10 ^ 9 * (Cbase * (J * nodeBT))
      exact le_trans hAll_t (by omega)
    · unfold tmStage2AccumStep
      change (TM2Spec.pair mCtx mNewZ).spaceOf (((cp, t), Z), sp) ≤ 5 * 10 ^ 5 * (Cbase * BS)
      exact le_trans hAll_s (by omega)
  -- Apply `tmListFoldl_timeOf_le` & `tmListFoldl_spaceOf_le` over `stage1Pairs` (length `K`)!
  have hZ0_el : ∀ row ∈ List.replicate J (List.replicate (2 * Q) ((0, 0) : FxComplex)),
      row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W := fun row hr => by
    rw [List.eq_of_mem_replicate hr]; exact ⟨List.length_replicate .., fun z hz => by rw [List.eq_of_mem_replicate hz, hZ_l]; omega⟩
  have hst_len_any : ∀ Z : List (List FxComplex), Z.length = J →
      (∀ row ∈ Z, row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W) →
      (stage2AccumStEnc ((cp, t), Z)).length ≤ 24 * (J * Q * W) := fun Z hZl hZr => by
    have h1 := hZmat_l Z hZl hZr
    have hctx_l : (stage2CtxEnc (cp, t)).length ≤ 4 * W := by dsimp only [stage2CtxEnc]; rw [pairBitEnc_length]; dsimp only; omega
    dsimp only [stage2AccumStEnc]; rw [pairBitEnc_length]; dsimp only
    have : W ≤ J * Q * W := Nat.le_mul_of_pos_left W (Nat.mul_pos hJ1 hQ); omega
  have hfold_t_raw := tmListFoldl_timeOf_le stage2AccumStEnc stage1PairOutEnc stage2AccumStep (tmStage2AccumStep M)
    st0 stage1Pairs (5 * 10 ^ 9 * (Cbase * (J * nodeBT))) (24 * (J * Q * W))
    (hst_len_any _ (List.length_replicate ..) hZ0_el)
    (fun k s a hk hs ha => by
      subst hs; subst ha
      have hinv := hOuterInv k (by omega)
      have hinv1 := hOuterInv (k + 1) (by omega)
      have htake : stage1Pairs.take (k + 1) = stage1Pairs.take k ++ [stage1Pairs[k]] := List.take_succ_eq_append_getElem hk
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil] at hinv1
      set st := (stage1Pairs.take k).foldl (fun s sp => stage2AccumStep (s, sp)) st0
      have hst_eq : st = ((cp, t), st.2) := Prod.ext hinv.1 rfl
      have hst1_eq : stage2AccumStep (st, stage1Pairs[k]) = ((cp, t), (stage2AccumStep (st, stage1Pairs[k])).2) :=
        Prod.ext hinv1.1 rfl
      have hr0 : ∀ row ∈ st.2, row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W := fun row hr =>
        ⟨(hinv.2.2 row hr).1, fun z hz => hZ_natAbs_enc k (by omega) z ((hinv.2.2 row hr).2 z hz).1 ((hinv.2.2 row hr).2 z hz).2⟩
      have hr1 : ∀ row ∈ (stage2AccumStep (st, stage1Pairs[k])).2, row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W := fun row hr =>
        ⟨(hinv1.2.2 row hr).1, fun z hz => hZ_natAbs_enc (k + 1) (by omega) z ((hinv1.2.2 row hr).2 z hz).1 ((hinv1.2.2 row hr).2 z hz).2⟩
      rw [hst_eq]
      exact ⟨(hStepB st.2 stage1Pairs[k] hinv.2.1 hr0 (List.getElem_mem hk)).1,
             hst_len_any st.2 hinv.2.1 hr0, by rw [← hst_eq, hst1_eq]; exact hst_len_any _ hinv1.2.1 hr1⟩)
  have hfold_s_raw := tmListFoldl_spaceOf_le stage2AccumStEnc stage1PairOutEnc stage2AccumStep (tmStage2AccumStep M)
    st0 stage1Pairs (5 * 10 ^ 5 * (Cbase * BS)) (24 * (J * Q * W)) (50 * (J * (ρ3 + 1) * W))
    (hst_len_any _ (List.length_replicate ..) hZ0_el)
    (fun k s a hk hs ha => by
      subst hs; subst ha
      have hinv := hOuterInv k (by omega)
      have hinv1 := hOuterInv (k + 1) (by omega)
      have htake : stage1Pairs.take (k + 1) = stage1Pairs.take k ++ [stage1Pairs[k]] := List.take_succ_eq_append_getElem hk
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil] at hinv1
      set st := (stage1Pairs.take k).foldl (fun s sp => stage2AccumStep (s, sp)) st0
      have hst_eq : st = ((cp, t), st.2) := Prod.ext hinv.1 rfl
      have hst1_eq : stage2AccumStep (st, stage1Pairs[k]) = ((cp, t), (stage2AccumStep (st, stage1Pairs[k])).2) :=
        Prod.ext hinv1.1 rfl
      have hr0 : ∀ row ∈ st.2, row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W := fun row hr =>
        ⟨(hinv.2.2 row hr).1, fun z hz => hZ_natAbs_enc k (by omega) z ((hinv.2.2 row hr).2 z hz).1 ((hinv.2.2 row hr).2 z hz).2⟩
      have hr1 : ∀ row ∈ (stage2AccumStep (st, stage1Pairs[k])).2, row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W := fun row hr =>
        ⟨(hinv1.2.2 row hr).1, fun z hz => hZ_natAbs_enc (k + 1) (by omega) z ((hinv1.2.2 row hr).2 z hz).1 ((hinv1.2.2 row hr).2 z hz).2⟩
      rw [hst_eq]
      exact ⟨(hStepB st.2 stage1Pairs[k] hinv.2.1 hr0 (List.getElem_mem hk)).2,
             hst_len_any st.2 hinv.2.1 hr0, hSP_l _ (List.getElem_mem hk),
             by rw [← hst_eq, hst1_eq]; exact hst_len_any _ hinv1.2.1 hr1⟩)
  -- Final output property from `hOuterInv K le_rfl`:
  have hFinal := hOuterInv K le_rfl
  rw [List.take_length] at hFinal
  have hres_eq : stage2AccumFn (cp, t) stage1Pairs =
      (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp)) st0).2 := by
    have hgen : ∀ (sps : List Stage1PairOut) (ctx : Stage2Ctx) (Z0 : List (List FxComplex)),
        (sps.foldl (fun s sp => stage2AccumStep (s, sp)) (ctx, Z0)).2 =
          sps.foldl (fun Zmat sp =>
            (Zmat.zip (sp.1.2.zip sp.2.2)).map fun item =>
              fxAddLists (item.1, stage2NodePairFn ctx ((sp.1.1, item.2.1), (sp.2.1, item.2.2)))) Z0 := by
      intro sps; induction sps with
      | nil => intro _ _; rfl
      | cons sp rest ih => intro ctx Z0; simp only [List.foldl_cons, stage2AccumStep]; exact ih ctx _
    exact (hgen stage1Pairs (cp, t) (List.replicate J (List.replicate (2 * Q) (0, 0)))).symm
  have hres_sub : ∀ row ∈ (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp)) st0).2,
      row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W := fun row hr =>
    ⟨(hFinal.2.2 row hr).1, fun z hz => hZ_natAbs_enc K le_rfl z ((hFinal.2.2 row hr).2 z hz).1 ((hFinal.2.2 row hr).2 z hz).2⟩
  -- Chain the outer wrapper `tmConvStage2Accum M`!
  have hJQW_BT : J * Q * W ≤ BT := by
    have h1 : Q * W ≤ nodeBT := by
      have : Q * W ≤ Q * W * L_r1 := Nat.le_mul_of_pos_right _ (by omega)
      have : 1 * (Q * W) ≤ (ρ1 + 1) * (Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    calc J * Q * W = 1 * J * (Q * W) := by ring
      _ ≤ (K + 1) * J * nodeBT := Nat.mul_le_mul (Nat.mul_le_mul_right J (by omega)) h1
  have hJKr3W_BT : J * (K + 1) * (ρ3 + 1) * W ≤ BT := by
    have h1 : (ρ3 + 1) * W ≤ nodeBT := by
      have : (ρ3 + 1) * W ≤ (ρ3 + 1) * (W ^ 2 + ch) := Nat.mul_le_mul_left _ (by omega)
      have : 1 * ((ρ3 + 1) * W) ≤ (ρ1 + 1) * (Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    calc J * (K + 1) * (ρ3 + 1) * W = (K + 1) * J * ((ρ3 + 1) * W) := by ring
      _ ≤ (K + 1) * J * nodeBT := Nat.mul_le_mul_left _ h1
  have hJQW_BS : J * Q * W ≤ BS := by
    have : J * Q ≤ (ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1)) :=
      le_trans (Nat.mul_le_mul_left J (Nat.le_add_right Q _)) (Nat.le_add_left _ _)
    have := Nat.mul_le_mul_right W this; omega
  have hJKr3W_BS : J * (K + 1) * (ρ3 + 1) * W ≤ BS := by
    have : J * (K + 1) * (ρ3 + 1) ≤ (ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1)) := by
      have : J * (K + 1) * (ρ3 + 1) = J * ((K + 1) * (ρ3 + 1)) := by ring
      rw [this]; exact le_trans (Nat.mul_le_mul_left J (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
    have := Nat.mul_le_mul_right W this; omega
  have hfold_t : (tmListFoldl stage2AccumStEnc stage1PairOutEnc stage2AccumStep (tmStage2AccumStep M)).timeOf (st0, stage1Pairs) ≤
      10 ^ 11 * (Cbase * BT) := by
    have h1 : 8 * K * (5 * 10 ^ 9 * (Cbase * (J * nodeBT)) + 40 * (24 * (J * Q * W)) + 80) ≤ 5 * 10 ^ 10 * (Cbase * BT) := by
      have ha : K * (Cbase * (J * nodeBT)) ≤ Cbase * BT := by
        calc K * (Cbase * (J * nodeBT)) = Cbase * (K * J * nodeBT) := by ring
          _ ≤ Cbase * ((K + 1) * J * nodeBT) := Nat.mul_le_mul_left Cbase (Nat.mul_le_mul_right nodeBT (Nat.mul_le_mul_right J (by omega)))
      have hb : K * (J * Q * W) ≤ BT := by
        have hq : Q * W ≤ nodeBT := by
          have : Q * W ≤ Q * W * L_r1 := Nat.le_mul_of_pos_right _ (by omega)
          have : 1 * (Q * W) ≤ (ρ1 + 1) * (Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1) := Nat.mul_le_mul (by omega) (by omega)
          omega
        calc K * (J * Q * W) = K * J * (Q * W) := by ring
          _ ≤ (K + 1) * J * nodeBT := Nat.mul_le_mul (Nat.mul_le_mul_right J (by omega)) hq
      have hc : K ≤ K * (J * Q * W) := by
        have hpos : 1 ≤ J * Q * W := by
          calc 1 ≤ J * (Q * W) := Nat.mul_pos hJ1 (Nat.mul_pos hQ hW_pos)
            _ = J * Q * W := by ring
        exact Nat.le_mul_of_pos_right K hpos
      have hd : 8 * K * (5 * 10 ^ 9 * (Cbase * (J * nodeBT)) + 40 * (24 * (J * Q * W)) + 80) =
          4 * 10 ^ 10 * (K * (Cbase * (J * nodeBT))) + 7680 * (K * (J * Q * W)) + 640 * K := by ring
      have he : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT (by omega)
      omega
    have h2 : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT (by omega)
    have h3 : 1 ≤ BT := le_trans (Nat.mul_pos (Nat.mul_pos hJ1 hQ) hW_pos) (by calc J * Q * W ≤ BT := hJQW_BT)
    rw [show stage1Pairs.length = K from rfl] at hfold_t_raw
    omega
  have hfold_s : (tmListFoldl stage2AccumStEnc stage1PairOutEnc stage2AccumStep (tmStage2AccumStep M)).spaceOf (st0, stage1Pairs) ≤
      5 * 10 ^ 6 * (Cbase * BS) := by
    have h1 : J * (ρ3 + 1) * W ≤ J * (K + 1) * (ρ3 + 1) * W := by
      calc J * (ρ3 + 1) * W = (J * 1) * (ρ3 + 1) * W := by ring
        _ ≤ (J * (K + 1)) * (ρ3 + 1) * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right (ρ3 + 1) (Nat.mul_le_mul_left J (by omega)))
    have h2 : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS (by omega)
    have h3 : 1 ≤ BS := le_trans (Nat.mul_pos (Nat.mul_pos hJ1 hQ) hW_pos) (by calc J * Q * W ≤ BS := hJQW_BS)
    omega
  -- Chain `tmConvStage2Accum M` prefix!
  let mCtx := TM2Spec.fst stage2CtxEnc (listBitEnc stage1PairOutEnc)
  let mSPs := TM2Spec.snd stage2CtxEnc (listBitEnc stage1PairOutEnc)
  let mCp := TM2Spec.comp mCtx (TM2Spec.fst convParamsEnc natEnc)
  let mQ := TM2Spec.comp mCp tmCpQ
  let mJ := TM2Spec.comp mCp tmCpJ
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let mZ := TM2Spec.const (pairBitEnc stage2CtxEnc (listBitEnc stage1PairOutEnc)) fxComplexEnc (0, 0)
  let mRow0 := TM2Spec.comp (TM2Spec.pair m2Q mZ) (tmReplicate fxComplexEnc)
  let mZ0 := TM2Spec.comp (TM2Spec.pair mJ mRow0) (tmReplicate (listBitEnc fxComplexEnc))
  let mFold := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCtx mZ0) mSPs)
    (tmListFoldl stage2AccumStEnc stage1PairOutEnc stage2AccumStep (tmStage2AccumStep M))
  have hcp_l : (convParamsEnc cp).length ≤ W := by omega
  have ht_l : (natEnc t).length ≤ W := by omega
  have hctx_l : (stage2CtxEnc (cp, t)).length ≤ 4 * W := by dsimp only [stage2CtxEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have hQ_l10 : (natEnc Q).length + 10 ≤ W := by
    have : (natEnc Q).length ≤ (convParamsEnc cp).length := by
      dsimp only [convParamsEnc, nat4Enc, nat2Enc, Q, cpQ]; simp only [pairBitEnc_length]; omega
    omega
  have hQ_l : (natEnc Q).length ≤ W := by omega
  have hJ_l : (natEnc J).length ≤ W := by dsimp only [J, cpJ]; rw [natEnc_length, Nat.size_pow]; omega
  have h2Q_l : (natEnc (Q + Q)).length ≤ W + 1 := by have := natEnc_length_add_le Q Q; omega
  have hin_l : (pairBitEnc stage2CtxEnc (listBitEnc stage1PairOutEnc) q).length ≤ 10 * W + 102 * (J * (K + 1) * (ρ3 + 1) * W) := by
    dsimp only [q]; rw [pairBitEnc_length]; dsimp only; omega
  have hW_JQW : W ≤ J * Q * W := Nat.le_mul_of_pos_left W (Nat.mul_pos hJ1 hQ)
  have h2q_eq : Q + Q = 2 * Q := by omega
  have hrow0_l : (listBitEnc fxComplexEnc (List.replicate (2 * Q) (0, 0))).length ≤ 2 * (Q * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc 5 (List.replicate (2 * Q) (0, 0))
      (fun z hz => by rw [List.eq_of_mem_replicate hz, hZ_l])
    rw [List.length_replicate] at h1
    calc _ ≤ (2 * Q) * W := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ = 2 * (Q * W) := by ring
  have hZ0_l : (listBitEnc (listBitEnc fxComplexEnc) (List.replicate J (List.replicate (2 * Q) (0, 0)))).length ≤ 14 * (J * Q * W) :=
    hZmat_l _ (List.length_replicate ..) hZ0_el
  have hfin_Z_l : (listBitEnc (listBitEnc fxComplexEnc) (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp)) st0).2).length ≤ 14 * (J * Q * W) :=
    hZmat_l _ hFinal.2.1 hres_sub
  have hfin_st_l : (stage2AccumStEnc (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp)) st0)).length ≤ 24 * (J * Q * W) := by
    have hfeq : stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp)) st0 = ((cp, t), (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp)) st0).2) :=
      Prod.ext hFinal.1 rfl
    rw [hfeq]; exact hst_len_any _ hFinal.2.1 hres_sub
  have ⟨hCtx_t, hCtx_s⟩ := tm_fst_ts _ _ q hctx_l hSPs_l
  have ⟨hSPs_t, hSPs_s⟩ := tm_snd_ts _ _ q hctx_l hSPs_l
  have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc natEnc (cp, t) hcp_l ht_l
  have ⟨hCp_t, hCp_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCtx_t hCtx_s hCpf_t hCpf_s hin_l hctx_l hcp_l
  have hCq_cp := hCq cp trivial; dsimp only at hCq_cp
  have hQf_t : tmCpQ.timeOf cp ≤ 2 * (Cbase * BT) := by
    calc _ ≤ Cq * (2 * W) := le_trans hCq_cp.1 (Nat.mul_le_mul_left Cq (by omega))
      _ = 2 * (Cq * W) := by ring
      _ ≤ 2 * (Cbase * BT) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  have hQf_s : tmCpQ.spaceOf cp ≤ 2 * (Cbase * BS) := by
    calc _ ≤ Cq * (2 * W) := le_trans hCq_cp.2.1 (Nat.mul_le_mul_left Cq (by omega))
      _ = 2 * (Cq * W) := by ring
      _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  have ⟨hQ_t, hQ_s⟩ := tm_comp_ts mCp tmCpQ q hCp_t hCp_s hQf_t hQf_s hin_l hcp_l hQ_l
  have hCj_cp := hCj cp trivial; dsimp only at hCj_cp
  have hJf_t : tmCpJ.timeOf cp ≤ 2 * (Cbase * BT) := by
    calc _ ≤ Cj * (2 * W) := le_trans hCj_cp.1 (Nat.mul_le_mul_left Cj (by omega))
      _ = 2 * (Cj * W) := by ring
      _ ≤ 2 * (Cbase * BT) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  have hJf_s : tmCpJ.spaceOf cp ≤ 2 * (Cbase * BS) := by
    calc _ ≤ Cj * (2 * W) := le_trans hCj_cp.2.1 (Nat.mul_le_mul_left Cj (by omega))
      _ = 2 * (Cj * W) := by ring
      _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  have ⟨hJ_t, hJ_s⟩ := tm_comp_ts mCp tmCpJ q hCp_t hCp_s hJf_t hJf_s hin_l hcp_l hJ_l
  have ⟨hQQ_t, hQQ_s, hQQ_o⟩ := tm_pair_ts mQ mQ q hQ_t hQ_s hQ_t hQ_s hin_l hQ_l hQ_l
  have haddQ_t : tmNatAdd.timeOf (Q, Q) ≤ 60 * W := by
    have h0 := tmNatAdd_timeOf_le (Q, Q); dsimp only at h0; omega
  have haddQ_s : tmNatAdd.spaceOf (Q, Q) ≤ 60 * W := by
    have h0 := tmNatAdd_spaceOf_le (Q, Q); dsimp only at h0; omega
  have ⟨h2Q_t, h2Q_s⟩ := tm_comp_ts _ tmNatAdd q hQQ_t hQQ_s haddQ_t haddQ_s hin_l hQQ_o h2Q_l
  have ⟨hZ_t, hZ_s⟩ := tm_const_ts _ fxComplexEnc (0, 0) q hin_l (by omega : (fxComplexEnc (0, 0)).length ≤ 5)
  have ⟨h2QZ_t, h2QZ_s, h2QZ_o⟩ := tm_pair_ts m2Q mZ q h2Q_t h2Q_s hZ_t hZ_s hin_l h2Q_l (by omega : (fxComplexEnc (0, 0)).length ≤ 5)
  have hr1_b := hCrep1 (Q + Q, (0, 0)) trivial; dsimp only at hr1_b; rw [hZ_l] at hr1_b
  have hQW_JQW : Q * W ≤ J * Q * W := by
    calc Q * W = 1 * (Q * W) := (one_mul _).symm
      _ ≤ J * (Q * W) := Nat.mul_le_mul_right _ hJ1
      _ = J * Q * W := by ring
  have hr1_arg : (Q + Q + 1) * ((natEnc (Q + Q)).length + 5 + 1) ≤ 6 * (Q * W) := by
    calc _ ≤ (3 * Q) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (Q * W) := by ring
  have hr1_t : (tmReplicate fxComplexEnc).timeOf (Q + Q, (0, 0)) ≤ 6 * (Cbase * BT) :=
    le_trans hr1_b.1 (le_trans (Nat.mul_le_mul_left Crep1 (le_trans hr1_arg (by omega : 6 * (Q * W) ≤ 6 * BT))) (by
      calc Crep1 * (6 * BT) = 6 * (Crep1 * BT) := by ring
        _ ≤ 6 * (Cbase * BT) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right BT (by omega))))
  have hr1_s : (tmReplicate fxComplexEnc).spaceOf (Q + Q, (0, 0)) ≤ 6 * (Cbase * BS) :=
    le_trans hr1_b.2.1 (le_trans (Nat.mul_le_mul_left Crep1 (le_trans hr1_arg (by omega : 6 * (Q * W) ≤ 6 * BS))) (by
      calc Crep1 * (6 * BS) = 6 * (Crep1 * BS) := by ring
        _ ≤ 6 * (Cbase * BS) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right BS (by omega))))
  have hrow0_l' : (listBitEnc fxComplexEnc (List.replicate (Q + Q) (0, 0))).length ≤ 2 * (Q * W) := by
    rw [h2q_eq]; exact hrow0_l
  have ⟨hRow0_t, hRow0_s⟩ := tm_comp_ts _ (tmReplicate fxComplexEnc) q h2QZ_t h2QZ_s hr1_t hr1_s hin_l h2QZ_o hrow0_l'
  have ⟨hJR0_t, hJR0_s, hJR0_o⟩ := tm_pair_ts mJ mRow0 q hJ_t hJ_s hRow0_t hRow0_s hin_l hJ_l hrow0_l'
  have hr2_b := hCrep2 (J, List.replicate (Q + Q) (0, 0)) trivial; dsimp only at hr2_b
  have hr2_arg : (J + 1) * ((natEnc J).length + (listBitEnc fxComplexEnc (List.replicate (Q + Q) (0, 0))).length + 1) ≤ 8 * (J * Q * W) := by
    rw [h2q_eq]; have : W ≤ Q * W := Nat.le_mul_of_pos_left W hQ
    calc _ ≤ (2 * J) * (4 * (Q * W)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 8 * (J * Q * W) := by ring
  have hr2_t : (tmReplicate (listBitEnc fxComplexEnc)).timeOf (J, List.replicate (Q + Q) (0, 0)) ≤ 8 * (Cbase * BT) :=
    le_trans hr2_b.1 (le_trans (Nat.mul_le_mul_left Crep2 (le_trans hr2_arg (by omega : 8 * (J * Q * W) ≤ 8 * BT))) (by
      calc Crep2 * (8 * BT) = 8 * (Crep2 * BT) := by ring
        _ ≤ 8 * (Cbase * BT) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right BT (by omega))))
  have hr2_s : (tmReplicate (listBitEnc fxComplexEnc)).spaceOf (J, List.replicate (Q + Q) (0, 0)) ≤ 8 * (Cbase * BS) :=
    le_trans hr2_b.2.1 (le_trans (Nat.mul_le_mul_left Crep2 (le_trans hr2_arg (by omega : 8 * (J * Q * W) ≤ 8 * BS))) (by
      calc Crep2 * (8 * BS) = 8 * (Crep2 * BS) := by ring
        _ ≤ 8 * (Cbase * BS) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right BS (by omega))))
  have hZ0_l' : (listBitEnc (listBitEnc fxComplexEnc) (List.replicate J (List.replicate (Q + Q) (0, 0)))).length ≤ 14 * (J * Q * W) := by
    rw [h2q_eq]; exact hZ0_l
  have ⟨hZ0_t, hZ0_s⟩ := tm_comp_ts _ (tmReplicate (listBitEnc fxComplexEnc)) q hJR0_t hJR0_s hr2_t hr2_s hin_l hJR0_o hZ0_l'
  have ⟨hCZ0_t, hCZ0_s, hCZ0_o⟩ := tm_pair_ts mCtx mZ0 q hCtx_t hCtx_s hZ0_t hZ0_s hin_l hctx_l hZ0_l'
  have ⟨hFI_t, hFI_s, hFI_o⟩ := tm_pair_ts _ mSPs q hCZ0_t hCZ0_s hSPs_t hSPs_s hin_l hCZ0_o hSPs_l
  have hst0_eq : ((cp, t), List.replicate (cpJ cp) (List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex))) = st0 := by
    dsimp only [st0]; rw [show cpJ cp = J from rfl, show cpQ cp = Q from rfl, h2q_eq]
  let mFoldSpec := tmListFoldl stage2AccumStEnc stage1PairOutEnc stage2AccumStep (tmStage2AccumStep M)
  have hfold_t' : mFoldSpec.timeOf (((cp, t), List.replicate (cpJ cp) (List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex))), stage1Pairs) ≤
      10 ^ 11 * (Cbase * BT) := by
    rw [hst0_eq]; exact hfold_t
  have hfold_s' : mFoldSpec.spaceOf (((cp, t), List.replicate (cpJ cp) (List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex))), stage1Pairs) ≤
      5 * 10 ^ 6 * (Cbase * BS) := by
    rw [hst0_eq]; exact hfold_s
  have hfin_st_l' : (stage2AccumStEnc (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp))
      ((cp, t), List.replicate (cpJ cp) (List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex))))).length ≤ 24 * (J * Q * W) := by
    rw [hst0_eq]; exact hfin_st_l
  have hfin_Z_l' : (listBitEnc (listBitEnc fxComplexEnc) (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp))
      ((cp, t), List.replicate (cpJ cp) (List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex)))).2).length ≤ 14 * (J * Q * W) := by
    rw [hst0_eq]; exact hfin_Z_l
  have ⟨hFd_t0, hFd_s0⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mCtx mZ0) mSPs) mFoldSpec q
    hFI_t hFI_s hfold_t' hfold_s' hin_l hFI_o hfin_st_l'
  have h1_BT : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT (by omega)
  have h1_BS : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hW_BT : W ≤ BT := le_trans (le_trans (Nat.le_mul_of_pos_left W hQ) hQW_JQW) hJQW_BT
  have hW_BS : W ≤ BS := le_trans (le_trans (Nat.le_mul_of_pos_left W hQ) hQW_JQW) hJQW_BS
  have hFd_t : mFold.timeOf q ≤ 3 * 10 ^ 11 * (Cbase * BT) := by
    change (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCtx mZ0) mSPs) mFoldSpec).timeOf q ≤ _
    linarith only [hFd_t0, hW_pos, hW_BT, hQW_JQW, hJQW_BT, hJKr3W_BT, h1_BT]
  have hFd_s : mFold.spaceOf q ≤ 10 ^ 7 * (Cbase * BS) := by
    change (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCtx mZ0) mSPs) mFoldSpec).spaceOf q ≤ _
    linarith only [hFd_s0, hW_pos, hW_BS, hQW_JQW, hJQW_BS, hJKr3W_BS, h1_BS]
  have hfin_ctx_l : (stage2CtxEnc (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp)) st0).1).length ≤ 4 * W := by
    rw [hFinal.1]; exact hctx_l
  have ⟨hSndF_t, hSndF_s⟩ := tm_snd_ts stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc))
    (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp)) st0) hfin_ctx_l hfin_Z_l
  have hSndF_t' : (TM2Spec.snd stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc))).timeOf
      (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp))
        ((cp, t), List.replicate (cpJ cp) (List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex)))) ≤
      2 * (4 * W) + 4 * (14 * (J * Q * W)) + 10 := by
    rw [hst0_eq]; exact hSndF_t
  have hSndF_s' : (TM2Spec.snd stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc))).spaceOf
      (stage1Pairs.foldl (fun s sp => stage2AccumStep (s, sp))
        ((cp, t), List.replicate (cpJ cp) (List.replicate (cpQ cp + cpQ cp) ((0, 0) : FxComplex)))) ≤
      2 * (4 * W) + 3 * (14 * (J * Q * W)) + 3 := by
    rw [hst0_eq]; exact hSndF_s
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mFold (TM2Spec.snd stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc))) q
    hFd_t hFd_s hSndF_t' hSndF_s' hin_l hfin_st_l' hfin_Z_l'
  have hdistT : 10 ^ 12 * Cbase * BT = 10 ^ 12 * (Cbase * BT) := by ring
  have hdistS : 10 ^ 12 * Cbase * BS = 10 ^ 12 * (Cbase * BS) := by ring
  refine ⟨?_, ?_, by rw [hres_eq]; exact hFinal.2.1, by rw [hres_eq]; exact hres_sub⟩
  · have ht : (tmConvStage2Accum M).timeOf q =
        (TM2Spec.comp mFold (TM2Spec.snd stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc)))).timeOf q := rfl
    have hBT_eq : (K + 1) * J * (ρ1 + 1) * (Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1) = BT := by
      dsimp only [BT, nodeBT]; ring
    change (tmConvStage2Accum M).timeOf q ≤ 10 ^ 12 * Cbase * ((K + 1) * J * (ρ1 + 1) * (Tp + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + ch) + T2 * L_r1))
    rw [ht, hBT_eq]; linarith only [hAll_t, hdistT, hW_pos, hW_BT, hJQW_BT, hJKr3W_BT, h1_BT]
  · have hs : (tmConvStage2Accum M).spaceOf q =
        (TM2Spec.comp mFold (TM2Spec.snd stage2CtxEnc (listBitEnc (listBitEnc fxComplexEnc)))).spaceOf q := rfl
    change (tmConvStage2Accum M).spaceOf q ≤ 10 ^ 12 * Cbase * BS
    rw [hs]; linarith only [hAll_s, hdistS, hW_pos, hW_BS, hJQW_BS, hJKr3W_BS, h1_BS]

attribute [irreducible] tmStage2NodeUpdateStep tmStage2AccumStep tmConvStage2Accum

end PrimeFinTM2.TM2.CompressedConvolution
