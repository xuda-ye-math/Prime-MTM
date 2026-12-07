import PrimeFinTM2.CompressedConvolution.Stages.StageFourChannelFolding

/-!
# Single-Pair & Multi-Pair Compressed Shifted Convolution

Formalizes **Lemma 9 (Compressed Shifted Convolution)** and **Remark 4 (Multi-Pair Fourier-Space
Accumulation)** of Section 4.3 of `Paper/main.tex` on Mathlib's
`Turing.FinTM2`.

## Main Exports
- `dedupSortedNat`, `sortDedupNat`, `tmDedupSortedNat`, `tmSortDedupNat`: linear deduplication
  and `O(|xs| log(|xs|+1) W)` ascending deduplicated sort on `List ℕ`.
- `tmMultiPairConv M` (Remark 4): runs Stage 1 once per pair in `pairs`, accumulates all `K`
  pairs in Fourier space via `tmConvStage2Accum M` for each channel `t ∈ {0, ..., B1}` before a
  single Stage 3+4 per channel, and returns `(ΔT_I, F_I)` where `ΔT_I : SyndromeTape` has
  dimensions `(L / W1) × B1` and `F_I : List ℕ` is the strictly ascending deduplicated list of
  flagged `W2`-block indices.
- `tmMultiPairConvXor M`: XORs `ΔT_I` into an existing `SyndromeTape` via `tmXorSyndromeTape`.
- `tmSingleConv M` (Lemma 9): single-pair specialization `pairs = [(xs, ys)]`.
- `tmMultiPairConv_correct` & `tmSingleConv_correct`: zero false negatives — for every
  unflagged `W2`-block inside `[X, X + L)`, every `W1`-subblock and channel `t < B1` carries the
  exact `Φ`-syndrome bit of the shifted convolution mod 2.
- The overflow-witness bound, part of `tmMultiPairConv_correct`:
  `F_I.length ≤ 8 * B2 * #{d < 2 P B2 W3 : 2^R4 ≤ W1 * multiPairConv pairs d}`.
- `tmMultiPairConv_bounds`, `tmMultiPairConvXor_bounds`, `tmSingleConv_bounds`
  (`ChannelLoopAndTopLevelBounds.lean`): explicit
  time & working-space bounds matching Lemma 9 (Eq. (4.8)) and Remark 4 (Eq. (4.18)).
-/

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

namespace PrimeFinTM2.TM2.CompressedConvolution

/-! ## Section 1: Generalized Non-Vacuous Kronecker Exactness & Fixed-Point Magnitude Helpers -/

/-- Generalized exactness of `polyMulIntSignedFn` with arbitrary coefficient bound `M`
satisfying `M ≤ 2 ^ B3` and `a.length * M ^ 2 < 2 ^ B3`. -/
lemma polyMulIntSignedFn_exact_gen (B3 M : ℕ) (a b : List ℤ)
    (ha : ∀ c ∈ a, c.natAbs < M) (hb : ∀ c ∈ b, c.natAbs < M)
    (hM : M ≤ 2 ^ B3) (hB3 : a.length * M ^ 2 < 2 ^ B3) :
    polyMulIntSignedFn (B3, (a, b)) = polyMulInt a b := by
  have hap : ∀ c ∈ a.map posPart, c < M := by
    intro c hc; rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    exact lt_of_le_of_lt (posPart_le_natAbs z) (ha z hz)
  have han : ∀ c ∈ a.map negPart, c < M := by
    intro c hc; rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    exact lt_of_le_of_lt (negPart_le_natAbs z) (ha z hz)
  have hbp : ∀ c ∈ b.map posPart, c < M := by
    intro c hc; rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    exact lt_of_le_of_lt (posPart_le_natAbs z) (hb z hz)
  have hbn : ∀ c ∈ b.map negPart, c < M := by
    intro c hc; rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    exact lt_of_le_of_lt (negPart_le_natAbs z) (hb z hz)
  have hpp := kronPack_mul_exact hap hbp hM (by simpa using hB3)
  have hnn := kronPack_mul_exact han hbn hM (by simpa using hB3)
  have hpn := kronPack_mul_exact hap hbn hM (by simpa using hB3)
  have hnp := kronPack_mul_exact han hbp hM (by simpa using hB3)
  dsimp only [polyMulIntSignedFn]
  rw [hpp, hnn, hpn, hnp]
  have hlen : (polyMulNat (a.map posPart) (b.map posPart)).length = a.length + b.length := by
    simp [polyMulNat]
  have hlen_nn : (polyMulNat (a.map negPart) (b.map negPart)).length = a.length + b.length := by
    simp [polyMulNat]
  have hlen_pn : (polyMulNat (a.map posPart) (b.map negPart)).length = a.length + b.length := by
    simp [polyMulNat]
  have hlen_np : (polyMulNat (a.map negPart) (b.map posPart)).length = a.length + b.length := by
    simp [polyMulNat]
  refine List.ext_getElem (by simp [polyMulInt, hlen, hlen_nn, hlen_pn, hlen_np]) fun k hk1 hk2 => ?_
  have hk : k < a.length + b.length := by simpa [polyMulInt] using hk2
  simp only [List.getElem_map, List.getElem_zip, polyMulNat, polyMulInt, List.getElem_range]
  unfold polyMulNatCoeff polyMulIntCoeff
  simp only [List.length_map, Nat.cast_add, Nat.cast_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hcond : i + j = k
  · simp only [hcond, ↓reduceIte]
    have hi' : i < a.length := Finset.mem_range.mp hi
    have hj' : j < b.length := Finset.mem_range.mp hj
    have hmap_get : ∀ (f : ℤ → ℕ) (xs : List ℤ) (idx : ℕ), idx < xs.length →
        (xs.map f).getD idx 0 = f (xs.getD idx 0) := by
      intro f xs idx hidx; simp [List.getD_eq_getElem?_getD, hidx]
    rw [hmap_get posPart a i hi', hmap_get negPart a i hi',
        hmap_get posPart b j hj', hmap_get negPart b j hj']
    have hdec : ∀ z : ℤ, ((posPart z : ℕ) : ℤ) - ((negPart z : ℕ) : ℤ) = z := fun z => by
      cases z with
      | ofNat n => simp [posPart, negPart]
      | negSucc k => simp [posPart, negPart]; omega
    simp only [Nat.cast_mul]
    set xa := a.getD i 0
    set yb := b.getD j 0
    have hmul : xa * yb = (((posPart xa : ℕ) : ℤ) - ((negPart xa : ℕ) : ℤ)) *
        (((posPart yb : ℕ) : ℤ) - ((negPart yb : ℕ) : ℤ)) := by rw [hdec xa, hdec yb]
    rw [hmul]; ring
  · simp [hcond]

/-- Generalized exactness of `polyMulFxFn` with arbitrary coefficient bound `M`. -/
lemma polyMulFxFn_exact_gen (B3 M : ℕ) (u v : List FxComplex)
    (hu : ∀ z ∈ u, z.1.natAbs < M ∧ z.2.natAbs < M)
    (hv : ∀ w ∈ v, w.1.natAbs < M ∧ w.2.natAbs < M)
    (hM : M ≤ 2 ^ B3) (hB3 : u.length * M ^ 2 < 2 ^ B3) :
    polyMulFxFn (B3, (u, v)) = (List.range (u.length + v.length)).map (polyMulFxCoeff u v) := by
  dsimp only [polyMulFxFn]
  have hu1 : ∀ c ∈ u.map Prod.fst, c.natAbs < M := fun c hc => by
    rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩; exact (hu z hz).1
  have hu2 : ∀ c ∈ u.map Prod.snd, c.natAbs < M := fun c hc => by
    rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩; exact (hu z hz).2
  have hv1 : ∀ c ∈ v.map Prod.fst, c.natAbs < M := fun c hc => by
    rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩; exact (hv w hw).1
  have hv2 : ∀ c ∈ v.map Prod.snd, c.natAbs < M := fun c hc => by
    rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩; exact (hv w hw).2
  rw [polyMulIntSignedFn_exact_gen B3 M _ _ hu1 hv1 hM (by simpa using hB3),
      polyMulIntSignedFn_exact_gen B3 M _ _ hu2 hv2 hM (by simpa using hB3),
      polyMulIntSignedFn_exact_gen B3 M _ _ hu1 hv2 hM (by simpa using hB3),
      polyMulIntSignedFn_exact_gen B3 M _ _ hu2 hv1 hM (by simpa using hB3)]
  refine List.ext_getElem (by simp [polyMulInt]) fun k hk1 hk2 => ?_
  simp only [List.getElem_zip, List.getElem_map, polyMulInt, List.getElem_range]
  rfl

/-- Generalized exactness of `bluesteinDFTFn` with arbitrary Kronecker bound `M`. -/
lemma bluesteinDFTFn_exact_gen (B B3 M : ℕ) (ω : FxComplex) (a : List FxComplex)
    (hu : ∀ j < a.length,
      let z := fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω j))
      z.1.natAbs < M ∧ z.2.natAbs < M)
    (hv : ∀ r < 2 * a.length,
      (chirpFixed B ω r).1.natAbs < M ∧ (chirpFixed B ω r).2.natAbs < M)
    (hM : M ≤ 2 ^ B3) (hB3 : a.length * M ^ 2 < 2 ^ B3) :
    bluesteinDFTFn (B, (B3, (ω, a))) = bluesteinDFTFixed B ω a := by
  dsimp only [bluesteinDFTFn, bluesteinDFTFixed]
  have h2a : (a ++ a).length = 2 * a.length := by simp; omega
  rw [h2a]
  set u := (List.range a.length).map fun j => fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω j))
  set v := (List.range (2 * a.length)).map fun r => chirpFixed B ω r
  have hu_mem : ∀ z ∈ u.reverse, z.1.natAbs < M ∧ z.2.natAbs < M := by
    intro z hz; rw [List.mem_reverse] at hz
    rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    exact hu j (List.mem_range.mp hj)
  have hv_mem : ∀ w ∈ v, w.1.natAbs < M ∧ w.2.natAbs < M := by
    intro w hw; rcases List.mem_map.mp hw with ⟨r, hr, rfl⟩
    exact hv r (List.mem_range.mp hr)
  have hprod : polyMulFxFn (B3, (u.reverse, v)) =
      (List.range (u.length + v.length)).map (polyMulFxCoeff u.reverse v) := by
    have h := polyMulFxFn_exact_gen B3 M u.reverse v hu_mem hv_mem hM (by simp [u]; exact hB3)
    simpa [List.length_reverse] using h
  rw [hprod]
  have hconv_len : ((((List.range (u.length + v.length)).map (polyMulFxCoeff u.reverse v)).drop
      (a.length - 1)).take a.length).length = a.length := by
    simp only [List.length_take, List.length_drop, List.length_map, List.length_range, u, v]; omega
  simp only [List.length_map, hconv_len]
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < a.length := List.mem_range.mp hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hconv_len]; exact hk'), Option.map_some, Option.getD_some]

/-- Generalized exactness of `bluesteinIDFTFn` with arbitrary Kronecker bound `M`. -/
lemma bluesteinIDFTFn_exact_gen (B B3 s M : ℕ) (ω : FxComplex) (b : List FxComplex)
    (hu : ∀ j < b.length,
      let z := fxMul B (b.getD j (0, 0)) (fxConj (chirpFixed B (fxConj ω) j))
      z.1.natAbs < M ∧ z.2.natAbs < M)
    (hv : ∀ r < 2 * b.length,
      (chirpFixed B (fxConj ω) r).1.natAbs < M ∧ (chirpFixed B (fxConj ω) r).2.natAbs < M)
    (hM : M ≤ 2 ^ B3) (hB3 : b.length * M ^ 2 < 2 ^ B3) :
    bluesteinIDFTFn (B, (B3, (s, (ω, b)))) = bluesteinIDFTFixed B s ω b := by
  dsimp only [bluesteinIDFTFn, bluesteinIDFTFixed]
  rw [bluesteinDFTFn_exact_gen B B3 M (fxConj ω) b hu hv hM hB3]

/-- Generalized exactness of `polyMulFxScaledPairFn` with arbitrary Kronecker bound `M`. -/
lemma polyMulFxScaledPairFn_spec_gen {B B3 Q M : ℕ} (u v0 v1 : List FxComplex)
    (hu_len : u.length = Q) (hv0_len : v0.length = Q) (hv1_len : v1.length = Q)
    (hB3_u : ∀ z ∈ u, z.1.natAbs < M ∧ z.2.natAbs < M)
    (hB3_v0 : ∀ w ∈ v0, w.1.natAbs < M ∧ w.2.natAbs < M)
    (hB3_v1 : ∀ w ∈ v1, w.1.natAbs < M ∧ w.2.natAbs < M)
    (hM : M ≤ 2 ^ B3) (hB3_Q : Q * M ^ 2 < 2 ^ B3) :
    ∀ r < 2 * Q,
      (polyMulFxScaledPairFn ((B, B3), (u, (v0, v1)))).getD r (0, 0) =
        fxAdd ((polyMulFxScaledShift B Q 0 u v0).getD r (0, 0))
              ((polyMulFxScaledShift B Q 1 u v1).getD r (0, 0)) := by
  intro r hr
  have hQ2 : u.length + v0.length = 2 * Q := by omega
  have hQ2' : u.length + v1.length = 2 * Q := by omega
  have hp0 := polyMulFxFn_exact_gen B3 M u v0 hB3_u hB3_v0 hM (by rwa [hu_len])
  have hp1 := polyMulFxFn_exact_gen B3 M u v1 hB3_u hB3_v1 hM (by rwa [hu_len])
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

private lemma polyMulFxScaledShift_replicate_zero' (B Q η : ℕ) (v : List FxComplex) (r : ℕ) :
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

/-- **Generalized Master Exactness Theorem for Stage 2 (`stage2AccumFn_exact_gen`):**
Non-vacuous `M`-parameterized version of `stage2AccumFn_exact` (`1 ≤ M ≤ 2 ^ B3`, `Q * M ^ 2 < 2 ^ B3`). -/
theorem stage2AccumFn_exact_gen (cp : ConvParams) (t M : ℕ) (stage1Pairs : List Stage1PairOut)
    (hW1 : 1 ≤ cpW1 cp) (hQ : 1 ≤ cpQ cp) (hM1 : 1 ≤ M) (hM : M ≤ 2 ^ cpB3 cp)
    (hPairs : ∀ sp ∈ stage1Pairs,
      sp.1.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.1.1, tag < cpW3 cp) ∧
      sp.1.2.length = cpJ cp ∧ (∀ sl ∈ sp.1.2, sl.length = sp.1.1.length) ∧
      sp.2.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.2.1, tag < cpW3 cp) ∧
      sp.2.2.length = cpJ cp ∧ (∀ sl ∈ sp.2.2, sl.length = sp.2.1.length) ∧
      (∀ sl ∈ sp.1.2, ∀ z ∈ sl, z.1.natAbs < M ∧ z.2.natAbs < M) ∧
      (∀ sl ∈ sp.2.2, ∀ z ∈ sl, cpW1 cp * z.1.natAbs < M ∧ cpW1 cp * z.2.natAbs < M))
    (hB3_Q : cpQ cp * M ^ 2 < 2 ^ cpB3 cp) :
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
  have hNodeExact : ∀ (uTags : List ℕ) (uSl : List FxComplex) (vTags : List ℕ) (vSl : List FxComplex),
      uTags.Pairwise (· < ·) → (∀ tag ∈ uTags, tag < Q * W1) → uSl.length = uTags.length →
      vTags.Pairwise (· < ·) → (∀ tag ∈ vTags, tag < Q * W1) → vSl.length = vTags.length →
      (∀ z ∈ uSl, z.1.natAbs < M ∧ z.2.natAbs < M) →
      (∀ z ∈ vSl, W1 * z.1.natAbs < M ∧ W1 * z.2.natAbs < M) →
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
    have hU_bd : ∀ α, ∀ z ∈ stage2BuildU W1 Q F_k α, z.1.natAbs < M ∧ z.2.natAbs < M := by
      intro α z hz
      rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
      rcases hlookup_mem uTags uSl (((i * W1 + α) % W1) * Q + (i * W1 + α) / W1) with h0 | hm
      · have h0' : F_k (i * W1 + α) = (0, 0) := h0
        rw [h0']; exact ⟨by omega, by omega⟩
      · exact hu_bd _ hm
    have hV_bd : ∀ α η, ∀ w ∈ stage2BuildV W1 Q B1 R2 P_f2 t G_k α η, w.1.natAbs < M ∧ w.2.natAbs < M := by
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
      have hterm_bd : ∀ β ∈ Finset.range W1, W1 * (gv β).1.natAbs < M ∧ W1 * (gv β).2.natAbs < M := by
        intro β _; dsimp only [gv]
        split_ifs
        · rcases hlookup_mem vTags vSl (j * W1 + β) with h0 | hm
          · have h0' : G_k (j * W1 + β) = (0, 0) := h0
            rw [h0']; exact ⟨by simp; omega, by simp; omega⟩
          · exact hv_bd _ hm
        · exact ⟨by simp; omega, by simp; omega⟩
      have hW1_mul1 : W1 * ((Finset.range W1).fold fxAdd (0, 0) gv).1.natAbs < W1 * M := by
        calc W1 * ((Finset.range W1).fold fxAdd (0, 0) gv).1.natAbs
            ≤ W1 * ∑ β ∈ Finset.range W1, (gv β).1.natAbs := Nat.mul_le_mul_left W1 h1.1
          _ = ∑ β ∈ Finset.range W1, W1 * (gv β).1.natAbs := Finset.mul_sum ..
          _ < ∑ _β ∈ Finset.range W1, M :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun β hβ => (hterm_bd β hβ).1
          _ = W1 * M := by simp
      have hW1_mul2 : W1 * ((Finset.range W1).fold fxAdd (0, 0) gv).2.natAbs < W1 * M := by
        calc W1 * ((Finset.range W1).fold fxAdd (0, 0) gv).2.natAbs
            ≤ W1 * ∑ β ∈ Finset.range W1, (gv β).2.natAbs := Nat.mul_le_mul_left W1 h1.2
          _ = ∑ β ∈ Finset.range W1, W1 * (gv β).2.natAbs := Finset.mul_sum ..
          _ < ∑ _β ∈ Finset.range W1, M :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun β hβ => (hterm_bd β hβ).2
          _ = W1 * M := by simp
      exact ⟨Nat.lt_of_mul_lt_mul_left hW1_mul1, Nat.lt_of_mul_lt_mul_left hW1_mul2⟩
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
              polyMulFxScaledPairFn_spec_gen _ _ _ (by simp [stage2BuildU]) hV0_len hV1_len
                (hU_bd au.1) (hV_bd au.1 0) (hV_bd au.1 1) hM hB3_Q r hr]
        rw [hstep_get]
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
    have hfold_toFinset : ∀ (ls : List ℕ), ls.Nodup →
        ls.foldl (fun acc α => fxAdd acc (termOf α)) (0, 0) =
        ls.toFinset.fold fxAdd (0, 0) termOf := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        have hsh : ∀ (ys : List ℕ) (s : FxComplex),
            ys.foldl (fun acc α => fxAdd acc (termOf α)) s =
            fxAdd s (ys.foldl (fun acc α => fxAdd acc (termOf α)) (0, 0)) := by
          intro ys; induction ys with
          | nil => intro s; cases s; simp [fxAdd]
          | cons y ys' ihy =>
            intro s; simp only [List.foldl_cons]
            rw [ihy (fxAdd s (termOf y)), ihy (fxAdd (0, 0) (termOf y))]
            simp only [fxAdd]; ext <;> ring
        simp only [List.foldl_cons, List.toFinset_cons]
        rw [hsh, ih hnd.2, h0_l, Finset.fold_insert (by simp [hnd.1])]
    rw [hfold_toFinset alphas (hU.1.imp fun h => ne_of_lt h), hfold_toFinset (List.range W1) List.nodup_range]
    have hsub : alphas.toFinset ⊆ (List.range W1).toFinset := by
      intro α hα; simp only [List.mem_toFinset, List.mem_range] at hα ⊢; exact hU.2.1 α hα
    have hzero_out : ∀ α ∈ (List.range W1).toFinset, α ∉ alphas.toFinset → termOf α = (0, 0) := by
      intro α hα hnot
      simp only [List.mem_toFinset, List.mem_range] at hα hnot
      have hU0 := hU.2.2.2.2.2.2 α hα hnot
      dsimp only [termOf]
      rw [hU0, polyMulFxScaledShift_replicate_zero', polyMulFxScaledShift_replicate_zero']; rfl
    have hfold_sub : ∀ (s1 s2 : Finset ℕ), s1 ⊆ s2 → (∀ x ∈ s2, x ∉ s1 → termOf x = (0, 0)) →
        s1.fold fxAdd (0, 0) termOf = s2.fold fxAdd (0, 0) termOf := by
      intro s1 s2 hss hz; classical
      have hgen : ∀ (d : Finset ℕ), Disjoint s1 d → (∀ x ∈ d, termOf x = (0, 0)) →
          (s1 ∪ d).fold fxAdd (0, 0) termOf = s1.fold fxAdd (0, 0) termOf := by
        intro d; induction d using Finset.induction_on with
        | empty => intro _ _; simp
        | insert a d' ha ihd =>
          intro hdisj h0d
          have ha_not : a ∉ s1 ∪ d' := by
            rw [Finset.mem_union]; push Not
            exact ⟨Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a d'), ha⟩
          rw [Finset.union_insert, Finset.fold_insert ha_not, h0d a (Finset.mem_insert_self a d'),
              ihd (Finset.disjoint_of_subset_right (Finset.subset_insert a d') hdisj)
                (fun x hx => h0d x (Finset.mem_insert_of_mem hx))]
          cases s1.fold fxAdd (0, 0) termOf; simp [fxAdd]
      rw [← Finset.union_sdiff_of_subset hss, hgen (s2 \ s1) disjoint_sdiff_self_right
        (fun x hx => hz x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)]
    exact hfold_sub _ _ hsub hzero_out
  -- Outer induction over `stage1Pairs`:
  have hOuter : ∀ (sps : List Stage1PairOut) (Z0 : List (List FxComplex)),
      Z0.length = J → (∀ row ∈ Z0, row.length = 2 * Q) →
      (∀ sp ∈ sps,
        sp.1.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.1.1, tag < cpW3 cp) ∧
        sp.1.2.length = J ∧ (∀ sl ∈ sp.1.2, sl.length = sp.1.1.length) ∧
        sp.2.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.2.1, tag < cpW3 cp) ∧
        sp.2.2.length = J ∧ (∀ sl ∈ sp.2.2, sl.length = sp.2.1.length) ∧
        (∀ sl ∈ sp.1.2, ∀ z ∈ sl, z.1.natAbs < M ∧ z.2.natAbs < M) ∧
        (∀ sl ∈ sp.2.2, ∀ z ∈ sl, W1 * z.1.natAbs < M ∧ W1 * z.2.natAbs < M)) →
      let Zout := sps.foldl (fun Zmat sp =>
        (Zmat.zip (sp.1.2.zip sp.2.2)).map fun item =>
          fxAddLists (item.1, stage2NodePairFn (cp, t) ((sp.1.1, item.2.1), (sp.2.1, item.2.2)))) Z0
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
      intro Z0 hZ0 hZ0r _
      refine ⟨hZ0, hZ0r, fun k _ r _ => ?_⟩
      simp only [List.foldl_nil, List.map_nil, stage2AccumCoeff, fxSumList]
      cases (Z0.getD k []).getD r (0, 0); simp [fxAdd]
    | cons sp rest ih =>
      intro Z0 hZ0 hZ0r hsps
      have hsp := hsps sp (List.mem_cons_self ..)
      set Z1 := (Z0.zip (sp.1.2.zip sp.2.2)).map fun item =>
        fxAddLists (item.1, stage2NodePairFn (cp, t) ((sp.1.1, item.2.1), (sp.2.1, item.2.2)))
      have hZ1_len : Z1.length = J := by simp [Z1, hZ0, hsp.2.2.1, hsp.2.2.2.2.2.2.1]
      have hZ1_rows : ∀ row ∈ Z1, row.length = 2 * Q := by
        intro row hrow
        rcases List.mem_map.mp hrow with ⟨item, hitem, rfl⟩
        have hm1 : item.1 ∈ Z0 := (List.of_mem_zip hitem).1
        have hm2 := List.of_mem_zip (List.of_mem_zip hitem).2
        have hne := hNodeExact sp.1.1 item.2.1 sp.2.1 item.2.2 hsp.1 hsp.2.1 (hsp.2.2.2.1 _ hm2.1)
          hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 (hsp.2.2.2.2.2.2.2.1 _ hm2.2)
          (hsp.2.2.2.2.2.2.2.2.1 _ hm2.1) (hsp.2.2.2.2.2.2.2.2.2 _ hm2.2)
        rw [fxAddLists_length, hZ0r _ hm1, hne.1, min_self]
      have hih := ih Z1 hZ1_len hZ1_rows (fun x hx => hsps x (List.mem_cons_of_mem sp hx))
      refine ⟨hih.1, hih.2.1, fun k hk r hr => ?_⟩
      simp only [List.foldl_cons]
      rw [hih.2.2 k hk r hr]
      have hk_u : k < sp.1.2.length := by rw [hsp.2.2.1]; exact hk
      have hk_v' : k < sp.2.2.length := by rw [hsp.2.2.2.2.2.2.1]; exact hk
      have hmem_u : sp.1.2.getD k [] ∈ sp.1.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_u, Option.getD_some]
        exact List.getElem_mem hk_u
      have hmem_v : sp.2.2.getD k [] ∈ sp.2.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_v', Option.getD_some]
        exact List.getElem_mem hk_v'
      have hmem_z : Z0.getD k [] ∈ Z0 := by
        have hk0 : k < Z0.length := by rw [hZ0]; exact hk
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk0, Option.getD_some]
        exact List.getElem_mem hk0
      have hne := hNodeExact sp.1.1 (sp.1.2.getD k []) sp.2.1 (sp.2.2.getD k [])
        hsp.1 hsp.2.1 (hsp.2.2.2.1 _ hmem_u) hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 (hsp.2.2.2.2.2.2.2.1 _ hmem_v)
        (hsp.2.2.2.2.2.2.2.2.1 _ hmem_u) (hsp.2.2.2.2.2.2.2.2.2 _ hmem_v)
      have hZ1_k : (Z1.getD k []).getD r (0, 0) =
          fxAdd ((Z0.getD k []).getD r (0, 0))
            (fxSumList ((List.range W1).flatMap fun α => (List.range 2).map fun η =>
              (polyMulFxScaledShift B Q η
                (stage2BuildU W1 Q (fun u => stage1Lookup sp.1.1 (sp.1.2.getD k []) (stage1Tag true W1 Q u)) α)
                (stage2BuildV W1 Q B1 R2 P_f2 t (fun v => stage1Lookup sp.2.1 (sp.2.2.getD k []) v) α η)).getD r (0, 0))) := by
        have hkZ : k < (Z0.zip (sp.1.2.zip sp.2.2)).length := by simp [hZ0, hsp.2.2.1, hsp.2.2.2.2.2.2.1, hk]
        have hgetZ1 : Z1.getD k [] = fxAddLists (Z0.getD k [],
            stage2NodePairFn (cp, t) ((sp.1.1, sp.1.2.getD k []), (sp.2.1, sp.2.2.getD k []))) := by
          simp only [Z1, List.getD_eq_getElem?_getD, List.getElem?_map]
          have hz : (Z0.zip (sp.1.2.zip sp.2.2))[k]? = some (Z0.getD k [], (sp.1.2.getD k [], sp.2.2.getD k [])) := by
            rw [List.getElem?_zip_eq_some]
            refine ⟨by simp [List.getD_eq_getElem?_getD, hZ0, hk], ?_⟩
            rw [List.getElem?_zip_eq_some]
            exact ⟨by simp [List.getD_eq_getElem?_getD, hk_u], by simp [List.getD_eq_getElem?_getD, hk_v']⟩
          rw [hz]; rfl
        rw [hgetZ1, fxAddLists_getD _ _ (by rw [hZ0r _ hmem_z]; exact hr) (by rw [hne.1]; exact hr), hne.2 r hr]
      rw [hZ1_k]
      unfold stage2AccumCoeff
      simp only [List.map_cons, List.flatMap_cons]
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
      rw [hsum_app]; simp only [fxAdd]; ext <;> ring
  have hres := hOuter stage1Pairs (List.replicate J (List.replicate (2 * Q) (0, 0)))
    (List.length_replicate ..) (fun row hr => by rw [List.eq_of_mem_replicate hr, List.length_replicate]) hPairs
  refine ⟨hres.1, hres.2.1, fun k hk r hr => ?_⟩
  have h0 := hres.2.2 k hk r hr
  have hz0 : ((List.replicate J (List.replicate (2 * Q) ((0, 0) : FxComplex))).getD k []).getD r (0, 0) = (0, 0) := by
    simp [List.getD_eq_getElem?_getD, hk, hr]
  rw [hz0] at h0
  dsimp only [stage2AccumFn]
  rw [h0]
  cases (stage2AccumCoeff B W1 Q B1 R2 P_f2 t (stage1Pairs.map fun sp =>
    (fun u => stage1Lookup sp.1.1 (sp.1.2.getD k []) (stage1Tag true W1 Q u),
     fun v => stage1Lookup sp.2.1 (sp.2.2.getD k []) v)) r)
  simp [fxAdd]

/-! ### Fixed-Point Norm & Bit-Length Helpers for `halfAngleFixed`, `chirpState`, `fxMul` -/

/-- For any `z : FxComplex` and `B : ℕ`, if `‖toComplex B z‖ ≤ R`, then both integer coordinates
have `natAbs ≤ ⌊R * 2 ^ B⌋` (specifically `(z.1.natAbs : ℝ) ≤ R * 2 ^ B` and same for `z.2`). -/
lemma fxComplex_natAbs_le_of_norm_toComplex {B : ℕ} {z : FxComplex} {R : ℝ}
    (h : ‖toComplex B z‖ ≤ R) :
    (z.1.natAbs : ℝ) ≤ R * (2 : ℝ) ^ B ∧ (z.2.natAbs : ℝ) ≤ R * (2 : ℝ) ^ B := by
  have hS : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hre : |(toComplex B z).re| ≤ ‖toComplex B z‖ := Complex.abs_re_le_norm _
  have him : |(toComplex B z).im| ≤ ‖toComplex B z‖ := Complex.abs_im_le_norm _
  have hre_eq : |(toComplex B z).re| = (z.1.natAbs : ℝ) / (2 : ℝ) ^ B := by
    simp only [toComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, abs_div,
      abs_of_pos hS]
    congr 1; rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have him_eq : |(toComplex B z).im| = (z.2.natAbs : ℝ) / (2 : ℝ) ^ B := by
    simp only [toComplex, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add, abs_div,
      abs_of_pos hS]
    congr 1; rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hre_eq, div_le_iff₀ hS] at hre
  rw [him_eq, div_le_iff₀ hS] at him
  exact ⟨le_trans hre (mul_le_mul_of_nonneg_right h hS.le),
         le_trans him (mul_le_mul_of_nonneg_right h hS.le)⟩

/-- Exact bit-length bound for any `z : FxComplex` whose coordinates satisfy `z.1.natAbs, z.2.natAbs < 2 ^ k`. -/
lemma fxComplexEnc_length_le_of_natAbs_lt {z : FxComplex} {k : ℕ}
    (h1 : z.1.natAbs < 2 ^ k) (h2 : z.2.natAbs < 2 ^ k) :
    (fxComplexEnc z).length ≤ 3 * k + 5 := by
  have hs1 : (natEnc z.1.natAbs).length ≤ k := by rw [natEnc_length, Nat.size_le]; exact h1
  have hs2 : (natEnc z.2.natAbs).length ≤ k := by rw [natEnc_length, Nat.size_le]; exact h2
  dsimp only [fxComplexEnc]
  rw [pairBitEnc_length, intBitEnc_length, intBitEnc_length]
  omega

/-- Clean unconditional bound for `B ≥ 4`, `s ≥ 2`: `ω = halfAngleFixed (2^B) s` has coordinates `< 2 ^ (B + 3)`
and `(fxComplexEnc ω).length ≤ 3 * B + 14`. -/
lemma halfAngleFixed_natAbs_lt_pow3 {B s : ℕ} (hB : 4 ≤ B) (hs : 2 ≤ s) :
    let p := halfAngleFixed (2 ^ B) s
    let ω : FxComplex := ((p.1 : ℤ), (p.2 : ℤ))
    ω.1.natAbs < 2 ^ (B + 3) ∧ ω.2.natAbs < 2 ^ (B + 3) ∧ (fxComplexEnc ω).length ≤ 3 * B + 14 := by
  intro p ω
  have herr := norm_toComplex_halfAngleFixed_sub_omega hB hs
  have hS : (16 : ℝ) ≤ (2 : ℝ) ^ B := by
    have : (2 : ℕ) ^ 4 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
    exact_mod_cast this
  have hnorm : ‖toComplex B ω‖ ≤ 5 := by
    have h1 := norm_sub_norm_le (toComplex B ω) (omega (2 ^ s))
    rw [norm_omega] at h1
    have h49 : 49 / (2 : ℝ) ^ B ≤ 49 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hS
    have h4 : (49 : ℝ) / 16 ≤ 4 := by norm_num
    linarith only [h1, herr, h49, h4]
  obtain ⟨h1, h2⟩ := fxComplex_natAbs_le_of_norm_toComplex hnorm
  have hpow : (5 : ℝ) * (2 : ℝ) ^ B < (2 : ℝ) ^ (B + 3) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    have : (2 : ℝ) ^ (B + 3) = 8 * (2 : ℝ) ^ B := by rw [pow_add]; ring
    linarith only [hpos, this]
  have h1' : ω.1.natAbs < 2 ^ (B + 3) := by exact_mod_cast lt_of_le_of_lt h1 hpow
  have h2' : ω.2.natAbs < 2 ^ (B + 3) := by exact_mod_cast lt_of_le_of_lt h2 hpow
  exact ⟨h1', h2', le_trans (fxComplexEnc_length_le_of_natAbs_lt h1' h2') (by omega)⟩

/-- Clean bound on `chirpState` (for both `ω` and `fxConj ω`) when `1000 * (2 ^ s) ^ 2 ≤ 2 ^ B`:
every `j < 2 * 2 ^ s` has `‖toComplex B (chirpState B ω j).1‖ ≤ 2` and `.2 ≤ 2`, hence
coordinates `< 2 ^ (B + 2)` and `(fxComplexEnc ...).length ≤ 3 * B + 11`. -/
lemma chirpState_natAbs_and_enc {B s : ℕ} (hB : 4 ≤ B) (hs : 2 ≤ s)
    (hBJ : 1000 * (2 ^ s) ^ 2 ≤ 2 ^ B) (isConj : Bool) :
    let p := halfAngleFixed (2 ^ B) s
    let ω0 : FxComplex := ((p.1 : ℤ), (p.2 : ℤ))
    let ω : FxComplex := if isConj then fxConj ω0 else ω0
    ∀ j < 2 * 2 ^ s,
      (chirpState B ω j).1.1.natAbs < 2 ^ (B + 2) ∧ (chirpState B ω j).1.2.natAbs < 2 ^ (B + 2) ∧
      (chirpState B ω j).2.1.natAbs < 2 ^ (B + 2) ∧ (chirpState B ω j).2.2.natAbs < 2 ^ (B + 2) ∧
      (fxComplexEnc (chirpState B ω j).1).length ≤ 3 * B + 11 ∧
      (fxComplexEnc (chirpState B ω j).2).length ≤ 3 * B + 11 := by
  intro p ω0 ω j hj
  set J := 2 ^ s
  set S : ℝ := (2 : ℝ) ^ B
  have hS : 0 < S := by positivity
  set ω_ex : ℂ := if isConj then (omega J)⁻¹ else omega J
  have hω_norm : ‖ω_ex‖ = 1 := by
    dsimp only [ω_ex]; split_ifs
    · rw [norm_inv, norm_omega, inv_one]
    · exact norm_omega J
  have hω_err : ‖toComplex B ω - ω_ex‖ ≤ 49 / S := by
    have h0 := norm_toComplex_halfAngleFixed_sub_omega hB hs
    dsimp only [ω, ω_ex]; split_ifs
    · rw [toComplex_fxConj, omega_inv_eq_conj, ← map_sub, Complex.norm_conj]; exact h0
    · exact h0
  have hE : 10 * (J : ℝ) ^ 2 * (2 * (49 / S) + 2 / S) ≤ 1 := by
    have hrew : 10 * (J : ℝ) ^ 2 * (2 * (49 / S) + 2 / S) = 1000 * (J : ℝ) ^ 2 / S := by ring
    rw [hrew, div_le_one hS]
    have hnat : ((1000 * J ^ 2 : ℕ) : ℝ) ≤ ((2 ^ B : ℕ) : ℝ) := by exact_mod_cast hBJ
    push_cast at hnat; simpa [S] using hnat
  have hE1 : 2 * (J : ℝ) * (2 * (49 / S) + 2 / S) ≤ 1 := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ J)
    have hpos : 0 ≤ 2 * (49 / S) + 2 / S := by positivity
    have hle : 2 * (J : ℝ) ≤ 10 * (J : ℝ) ^ 2 := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right hle hpos) hE
  have hcs := chirpState_error_le (B := B) (J := J) hω_norm (by positivity) hω_err hE1 hE j (le_of_lt hj)
  have hj_le : (j : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast le_of_lt hj
  have hpos_d : 0 ≤ 2 * (49 / S) + 2 / S := by positivity
  have hnorm1 : ‖toComplex B (chirpState B ω j).1‖ ≤ 2 := by
    have h1 := norm_sub_norm_le (toComplex B (chirpState B ω j).1) (ω_ex ^ j)
    rw [norm_pow, hω_norm, one_pow] at h1
    have h2 : (j : ℝ) * (2 * (49 / S) + 2 / S) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hj_le hpos_d) hE1
    linarith only [h1, hcs.1, h2]
  have hnorm2 : ‖toComplex B (chirpState B ω j).2‖ ≤ 2 := by
    have h1 := norm_sub_norm_le (toComplex B (chirpState B ω j).2) (ω_ex ^ j.choose 2)
    rw [norm_pow, hω_norm, one_pow] at h1
    have hJnn : (0 : ℝ) ≤ (J : ℝ) := by positivity
    have h2 : 5 * (j : ℝ) * (J : ℝ) * (2 * (49 / S) + 2 / S) ≤ 1 := by
      have ha : 5 * (j : ℝ) * (J : ℝ) ≤ 10 * (J : ℝ) ^ 2 := by nlinarith only [hj_le, hJnn]
      exact le_trans (mul_le_mul_of_nonneg_right ha hpos_d) hE
    linarith only [h1, hcs.2, h2]
  obtain ⟨a1, a2⟩ := fxComplex_natAbs_le_of_norm_toComplex hnorm1
  obtain ⟨b1, b2⟩ := fxComplex_natAbs_le_of_norm_toComplex hnorm2
  have hpow : (2 : ℝ) * S < (2 : ℝ) ^ (B + 2) := by
    have : (2 : ℝ) ^ (B + 2) = 4 * S := by dsimp only [S]; rw [pow_add]; ring
    linarith only [hS, this]
  have ha1 : (chirpState B ω j).1.1.natAbs < 2 ^ (B + 2) := by exact_mod_cast lt_of_le_of_lt a1 hpow
  have ha2 : (chirpState B ω j).1.2.natAbs < 2 ^ (B + 2) := by exact_mod_cast lt_of_le_of_lt a2 hpow
  have hb1 : (chirpState B ω j).2.1.natAbs < 2 ^ (B + 2) := by exact_mod_cast lt_of_le_of_lt b1 hpow
  have hb2 : (chirpState B ω j).2.2.natAbs < 2 ^ (B + 2) := by exact_mod_cast lt_of_le_of_lt b2 hpow
  exact ⟨ha1, ha2, hb1, hb2,
    le_trans (fxComplexEnc_length_le_of_natAbs_lt ha1 ha2) (by omega),
    le_trans (fxComplexEnc_length_le_of_natAbs_lt hb1 hb2) (by omega)⟩

/-- Bound on `fxMul B z w` integer coordinates from bounds on `z` and `w`. -/
lemma fxMul_natAbs_le (B : ℕ) (z w : FxComplex) {Mz Mw : ℕ}
    (hz1 : z.1.natAbs ≤ Mz) (hz2 : z.2.natAbs ≤ Mz)
    (hw1 : w.1.natAbs ≤ Mw) (hw2 : w.2.natAbs ≤ Mw) :
    (fxMul B z w).1.natAbs ≤ 2 * Mz * Mw / 2 ^ B ∧
    (fxMul B z w).2.natAbs ≤ 2 * Mz * Mw / 2 ^ B := by
  have hintDiv_abs : ∀ (x : ℤ), (intDivPow2 B x).natAbs ≤ x.natAbs / 2 ^ B := by
    intro x; unfold intDivPow2
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast, le_rfl]
  have h1 : (z.1 * w.1 - z.2 * w.2).natAbs ≤ 2 * Mz * Mw := by
    calc (z.1 * w.1 - z.2 * w.2).natAbs
        ≤ (z.1 * w.1).natAbs + (z.2 * w.2).natAbs := Int.natAbs_sub_le _ _
      _ = z.1.natAbs * w.1.natAbs + z.2.natAbs * w.2.natAbs := by rw [Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ Mz * Mw + Mz * Mw := Nat.add_le_add (Nat.mul_le_mul hz1 hw1) (Nat.mul_le_mul hz2 hw2)
      _ = 2 * Mz * Mw := by ring
  have h2 : (z.1 * w.2 + z.2 * w.1).natAbs ≤ 2 * Mz * Mw := by
    calc (z.1 * w.2 + z.2 * w.1).natAbs
        ≤ (z.1 * w.2).natAbs + (z.2 * w.1).natAbs := Int.natAbs_add_le _ _
      _ = z.1.natAbs * w.2.natAbs + z.2.natAbs * w.1.natAbs := by rw [Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ Mz * Mw + Mz * Mw := Nat.add_le_add (Nat.mul_le_mul hz1 hw2) (Nat.mul_le_mul hz2 hw1)
      _ = 2 * Mz * Mw := by ring
  exact ⟨le_trans (hintDiv_abs _) (Nat.div_le_div_right h1),
         le_trans (hintDiv_abs _) (Nat.div_le_div_right h2)⟩

/-! ## Section 2: Sorted Deduplication (`dedupSortedNat`, `tmSortDedupNat`) -/

/-- State step for linear deduplication of a sorted `List ℕ`: state is `(hasPrev, prev)`. -/
def dedupStepFn (p : (Bool × ℕ) × ℕ) : (Bool × ℕ) × List ℕ :=
  let hasPrev := p.1.1; let prev := p.1.2; let x := p.2
  if hasPrev then
    if decide (prev = x) then ((true, x), []) else ((true, x), [x])
  else ((true, x), [x])

/-- Deduplicate a list by removing consecutive equal elements. -/
def dedupSortedNat (xs : List ℕ) : List ℕ :=
  (listScanMap dedupStepFn (false, 0) xs).flatten

/-- Sort and deduplicate a `List ℕ` into strictly ascending order. -/
def sortDedupNat (xs : List ℕ) : List ℕ :=
  dedupSortedNat (mergeSortNat xs)

private lemma dedupStep_scan_spec :
    ∀ (xs : List ℕ) (hasPrev : Bool) (prev : ℕ),
      ((listScanMap dedupStepFn (hasPrev, prev) xs).flatten).length ≤ xs.length ∧
      (xs.Pairwise (· ≤ ·) → (hasPrev = true → ∀ y ∈ xs, prev ≤ y) →
        (∀ x, x ∈ (listScanMap dedupStepFn (hasPrev, prev) xs).flatten ↔
          x ∈ xs ∧ (hasPrev = true → x ≠ prev)) ∧
        ((listScanMap dedupStepFn (hasPrev, prev) xs).flatten).Pairwise (· < ·)) := by
  intro xs; induction xs with
  | nil =>
    intro hasPrev prev; simp [listScanMap]
  | cons a rest ih =>
    intro hasPrev prev
    have hrec := ih true a
    cases hasPrev with
    | false =>
      simp only [listScanMap, dedupStepFn, Bool.false_eq_true, ↓reduceIte, List.flatten_cons,
        List.cons_append, List.nil_append, List.length_cons]
      refine ⟨by omega, fun hpw _ => ?_⟩
      rw [List.pairwise_cons] at hpw
      have hr := hrec.2 hpw.2 (fun _ y hy => hpw.1 y hy)
      refine ⟨fun x => ?_, ?_⟩
      · simp only [List.mem_cons, hr.1 x, forall_true_left]
        constructor
        · rintro (rfl | ⟨hmem, _⟩)
          · exact ⟨Or.inl rfl, fun h => by cases h⟩
          · exact ⟨Or.inr hmem, fun h => by cases h⟩
        · rintro ⟨rfl | hmem, _⟩
          · exact Or.inl rfl
          · by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ⟨hmem, hxa⟩
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, hr.2⟩
        obtain ⟨hym, hne⟩ := (hr.1 y).mp hy
        have hle := hpw.1 y hym
        have hnea := hne rfl
        omega
    | true =>
      by_cases hpa : prev = a
      · subst hpa
        simp only [listScanMap, dedupStepFn, ↓reduceIte, decide_true, List.flatten_cons,
          List.nil_append, List.length_cons]
        refine ⟨by omega, fun hpw _ => ?_⟩
        rw [List.pairwise_cons] at hpw
        have hr := hrec.2 hpw.2 (fun _ y hy => hpw.1 y hy)
        refine ⟨fun x => ?_, hr.2⟩
        rw [hr.1 x]; simp only [List.mem_cons, forall_true_left]
        constructor
        · rintro ⟨hmem, hne⟩; exact ⟨Or.inr hmem, hne⟩
        · rintro ⟨rfl | hmem, hne⟩
          · exact absurd rfl hne
          · exact ⟨hmem, hne⟩
      · simp only [listScanMap, dedupStepFn, ↓reduceIte, decide_eq_false hpa, Bool.false_eq_true,
          List.flatten_cons, List.cons_append, List.nil_append, List.length_cons]
        refine ⟨by omega, fun hpw hge => ?_⟩
        rw [List.pairwise_cons] at hpw
        have hpa_lt : prev < a := by
          have hle : prev ≤ a := by simp only [forall_true_left] at hge; exact hge a (by simp)
          omega
        have hr := hrec.2 hpw.2 (fun _ y hy => hpw.1 y hy)
        refine ⟨fun x => ?_, ?_⟩
        · simp only [List.mem_cons, hr.1 x, forall_true_left]
          constructor
          · rintro (rfl | ⟨hmem, _⟩)
            · exact ⟨Or.inl rfl, Ne.symm hpa⟩
            · have := hpw.1 x hmem
              exact ⟨Or.inr hmem, by omega⟩
          · rintro ⟨rfl | hmem, _⟩
            · exact Or.inl rfl
            · by_cases hxa : x = a
              · exact Or.inl hxa
              · exact Or.inr ⟨hmem, hxa⟩
        · rw [List.pairwise_cons]
          refine ⟨fun y hy => ?_, hr.2⟩
          obtain ⟨hym, hne⟩ := (hr.1 y).mp hy
          have hle := hpw.1 y hym
          have hnea := hne rfl
          omega

lemma dedupSortedNat_length_le (xs : List ℕ) : (dedupSortedNat xs).length ≤ xs.length :=
  (dedupStep_scan_spec xs false 0).1

lemma sortDedupNat_mem (xs : List ℕ) (x : ℕ) : x ∈ sortDedupNat xs ↔ x ∈ xs := by
  unfold sortDedupNat dedupSortedNat
  have hs := mergeSortNat_sorted xs
  have hp := mergeSortNat_perm xs
  have hspec := (dedupStep_scan_spec (mergeSortNat xs) false 0).2 hs (fun h => by cases h)
  rw [hspec.1 x]
  simp [hp.mem_iff]

lemma sortDedupNat_strict (xs : List ℕ) : (sortDedupNat xs).Pairwise (· < ·) :=
  ((dedupStep_scan_spec (mergeSortNat xs) false 0).2 (mergeSortNat_sorted xs) (fun h => by cases h)).2

lemma sortDedupNat_length_le (xs : List ℕ) : (sortDedupNat xs).length ≤ xs.length :=
  le_trans (dedupSortedNat_length_le _) (le_of_eq (mergeSortNat_perm xs).length_eq)

/-- `TM2Spec` for `dedupStepFn`. -/
private noncomputable def tmDedupStep :
    TM2Spec (pairBitEnc (pairBitEnc boolBitEnc natEnc) natEnc)
      (pairBitEnc (pairBitEnc boolBitEnc natEnc) (listBitEnc natEnc)) dedupStepFn :=
  let eIn := pairBitEnc (pairBitEnc boolBitEnc natEnc) natEnc
  let mSt := TM2Spec.fst (pairBitEnc boolBitEnc natEnc) natEnc
  let mX := TM2Spec.snd (pairBitEnc boolBitEnc natEnc) natEnc
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc natEnc)
  let mPrev := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc natEnc)
  let mTrue := TM2Spec.const eIn boolBitEnc true
  let mNewSt := TM2Spec.pair mTrue mX
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  let mSing := TM2Spec.comp (TM2Spec.pair mX mNil) (tmListCons natEnc)
  let mEq := TM2Spec.comp (TM2Spec.pair mPrev mX) tmNatEq
  let mEmitTrue := TM2Spec.cond mEq mNil mSing
  let mEmit := TM2Spec.cond mHas mEmitTrue mSing
  tmSpecCongr (TM2Spec.pair mNewSt mEmit) (fun p => by
    unfold dedupStepFn
    cases p.1.1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : p.1.2 = p.2 <;> simp [h])

private lemma isLinM_tmDedupStep : IsLinM tmDedupStep := by
  let eIn := pairBitEnc (pairBitEnc boolBitEnc natEnc) natEnc
  let L : (Bool × ℕ) × ℕ → ℕ := fun p => (eIn p).length + 1
  have hSt := hasTSO_fst (pairBitEnc boolBitEnc natEnc) natEnc
  have hX := hasTSO_snd (pairBitEnc boolBitEnc natEnc) natEnc
  have hHas := hasTSOOn_comp (fun _ _ => trivial) hSt (hasTSO_fst boolBitEnc natEnc)
  have hPrev := hasTSOOn_comp (fun _ _ => trivial) hSt (hasTSO_snd boolBitEnc natEnc)
  have hTrue := hasTSO_const eIn boolBitEnc true
  have hNewSt := hasTSOOn_pair hTrue hX
  have hNil0 := hasTSO_const eIn (listBitEnc natEnc) []
  have hNil : HasTSO L L L (TM2Spec.const eIn (listBitEnc natEnc) []) :=
    hasTSOOn_mono 10 (fun _ _ => trivial)
      (fun p _ => by simp only [L, listBitEnc, List.length_nil]; omega)
      (fun p _ => by simp only [L, listBitEnc, List.length_nil]; omega)
      (fun p _ => by simp only [L, listBitEnc, List.length_nil]; omega) hNil0
  have hSing0 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hX hNil0) (hasTSO_tmListCons natEnc)
  have hSing : HasTSO L L L (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd (pairBitEnc boolBitEnc natEnc) natEnc)
      (TM2Spec.const eIn (listBitEnc natEnc) [])) (tmListCons natEnc)) :=
    hasTSOOn_mono 20 (fun _ _ => trivial)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, listBitEnc, List.length_nil]; omega)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, listBitEnc, List.length_nil]; omega)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, listBitEnc, List.length_nil]; omega) hSing0
  have hEq := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hPrev hX) hasTSO_tmNatEq
  have hET0 := hasTSOOn_cond hEq
    (hasTSOOn_mono 1 (fun _ _ => trivial) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) hNil : HasTSOOn _ L L L _)
    (hasTSOOn_mono 1 (fun _ _ => trivial) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) hSing : HasTSOOn _ L L L _)
  have hET : HasTSO L L L _ :=
    hasTSOOn_mono 100 (fun _ _ => trivial)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, boolBitEnc, List.length_singleton, ite_self]; omega)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, boolBitEnc, List.length_singleton, ite_self]; omega)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, boolBitEnc, List.length_singleton, ite_self]; omega) hET0
  have hEm := hasTSOOn_cond hHas
    (hasTSOOn_mono 1 (fun _ _ => trivial) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) hET : HasTSOOn _ L L L _)
    (hasTSOOn_mono 1 (fun _ _ => trivial) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) hSing : HasTSOOn _ L L L _)
  have hAll := hasTSOOn_pair hNewSt hEm
  unfold tmDedupStep
  refine hasTSOOn_congr _ _ (hasTSOOn_mono 400 (fun _ _ => trivial) ?_ ?_ ?_ hAll) <;>
  · intro p _
    simp only [L, eIn, pairBitEnc_length, boolBitEnc, List.length_singleton, ite_self]; omega

attribute [irreducible] tmDedupStep

private lemma dedupSortedNat_eq_comp (xs : List ℕ) :
    (listScanMap dedupStepFn (false, 0) xs).flatten = dedupSortedNat xs := rfl

/-- `TM2Spec` for `dedupSortedNat`: linear-time, linear-space consecutive deduplication. -/
noncomputable def tmDedupSortedNat :
    TM2Spec (listBitEnc natEnc) (listBitEnc natEnc) dedupSortedNat :=
  let mInit := TM2Spec.const (listBitEnc natEnc) (pairBitEnc boolBitEnc natEnc) (false, 0)
  let mScan := TM2Spec.comp (TM2Spec.pair mInit (TM2Spec.id (listBitEnc natEnc)))
    (tmListScanMap (pairBitEnc boolBitEnc natEnc) natEnc (listBitEnc natEnc) dedupStepFn tmDedupStep)
  tmSpecCongr (TM2Spec.comp mScan (tmListFlatten natEnc)) dedupSortedNat_eq_comp

theorem isLinM_tmDedupSortedNat : IsLinM tmDedupSortedNat := by
  rcases isLinM_tmDedupStep with ⟨Cs, hCs⟩
  rcases hasTSO_tmListFlatten natEnc with ⟨Cfl, hCfl⟩
  set Cbase := Cs + Cfl + 1
  refine ⟨10 ^ 5 * Cbase, fun xs _ => ?_⟩
  dsimp only
  set S := (listBitEnc natEnc xs).length + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hC1 : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hS_C : S ≤ Cbase * S := Nat.le_mul_of_pos_left S hC1
  -- Scan trace bounds by induction on `xs`!
  have hScan : ∀ (ys : List ℕ) (st : Bool × ℕ),
      listScanTime dedupStepFn
        (fun p => 2 * tmDedupStep.timeOf p +
          6 * (pairBitEnc boolBitEnc natEnc p.1).length + 8 * (natEnc p.2).length +
          18 * (pairBitEnc boolBitEnc natEnc (dedupStepFn p).1).length +
          6 * (listBitEnc natEnc (dedupStepFn p).2).length + 52)
        st ys ≤
        (10 * Cs + 40) * ((pairBitEnc boolBitEnc natEnc st).length + 10 * (listBitEnc natEnc ys).length) ∧
      listScanSpace dedupStepFn
        (fun p => tmDedupStep.spaceOf p +
          4 * (pairBitEnc boolBitEnc natEnc p.1).length + 2 * (natEnc p.2).length +
          4 * (pairBitEnc boolBitEnc natEnc (dedupStepFn p).1).length +
          2 * (listBitEnc natEnc (dedupStepFn p).2).length + 12)
        st ys ≤
        (10 * Cs + 40) * ((pairBitEnc boolBitEnc natEnc st).length + 10 * (listBitEnc natEnc ys).length + 1) ∧
      (listBitEnc (listBitEnc natEnc) (listScanMap dedupStepFn st ys)).length ≤
        4 * (listBitEnc natEnc ys).length ∧
      (listBitEnc natEnc (listScanMap dedupStepFn st ys).flatten).length ≤
        (listBitEnc natEnc ys).length := by
    intro ys; induction ys with
    | nil => intro st; simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
    | cons x rest ih =>
      intro st
      have hst_x := hCs (st, x) trivial; dsimp only at hst_x
      have hrec := ih (dedupStepFn (st, x)).1
      have hnewStL : (pairBitEnc boolBitEnc natEnc (dedupStepFn (st, x)).1).length = (natEnc x).length + 4 := by
        unfold dedupStepFn
        cases st.1
        · simp only [Bool.false_eq_true, ↓reduceIte, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
        · by_cases h : st.2 = x <;>
            simp [h, pairBitEnc_length, boolBitEnc] <;> omega
      have hemitL : (listBitEnc natEnc (dedupStepFn (st, x)).2).length ≤ 2 * (natEnc x).length + 2 := by
        unfold dedupStepFn
        cases st.1
        · simp [listBitEnc, doubleBits_length]
        · by_cases h : st.2 = x <;> simp [h, listBitEnc, doubleBits_length]
      have hconsX : (listBitEnc natEnc (x :: rest)).length = 2 * (natEnc x).length + 2 + (listBitEnc natEnc rest).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons]
      have hpin : (pairBitEnc (pairBitEnc boolBitEnc natEnc) natEnc (st, x)).length =
          2 * (pairBitEnc boolBitEnc natEnc st).length + (natEnc x).length + 2 := by
        rw [pairBitEnc_length]; dsimp only; omega
      simp only [listScanTime, listScanSpace, listScanMap, List.flatten_cons, listBitEnc_append_len]
      have hconsOut : (listBitEnc (listBitEnc natEnc) ((dedupStepFn (st, x)).2 :: listScanMap dedupStepFn (dedupStepFn (st, x)).1 rest)).length =
          2 * (listBitEnc natEnc (dedupStepFn (st, x)).2).length + 2 +
            (listBitEnc (listBitEnc natEnc) (listScanMap dedupStepFn (dedupStepFn (st, x)).1 rest)).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : (10 * Cs + 40) * ((pairBitEnc boolBitEnc natEnc st).length + 10 * (listBitEnc natEnc (x :: rest)).length) =
            (10 * Cs + 40) * ((pairBitEnc boolBitEnc natEnc st).length + 20 * (natEnc x).length + 20) +
              (10 * Cs + 40) * (10 * (listBitEnc natEnc rest).length) := by rw [hconsX]; ring
        have h2 : (10 * Cs + 40) * ((pairBitEnc boolBitEnc natEnc (dedupStepFn (st, x)).1).length + 10 * (listBitEnc natEnc rest).length) =
            (10 * Cs + 40) * ((natEnc x).length + 4) +
              (10 * Cs + 40) * (10 * (listBitEnc natEnc rest).length) := by rw [hnewStL]; ring
        have h3 : 2 * (Cs * ((pairBitEnc (pairBitEnc boolBitEnc natEnc) natEnc (st, x)).length + 1)) =
            Cs * (4 * (pairBitEnc boolBitEnc natEnc st).length + 2 * (natEnc x).length + 6) := by rw [hpin]; ring
        have h4 : (10 * Cs + 40) * ((pairBitEnc boolBitEnc natEnc st).length + 20 * (natEnc x).length + 20) =
            Cs * (10 * (pairBitEnc boolBitEnc natEnc st).length + 200 * (natEnc x).length + 200) +
              40 * (pairBitEnc boolBitEnc natEnc st).length + 800 * (natEnc x).length + 800 := by ring
        have h5 : (10 * Cs + 40) * ((natEnc x).length + 4) =
            Cs * (10 * (natEnc x).length + 40) + 40 * (natEnc x).length + 160 := by ring
        have h6 : Cs * (4 * (pairBitEnc boolBitEnc natEnc st).length + 2 * (natEnc x).length + 6) +
            Cs * (10 * (natEnc x).length + 40) ≤
            Cs * (10 * (pairBitEnc boolBitEnc natEnc st).length + 200 * (natEnc x).length + 200) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left Cs (by omega)
        linarith only [hst_x.1, hrec.1, hnewStL, hemitL, h1, h2, h3, h4, h5, h6]
      · refine max_le ?_ ?_
        · have h1 : (10 * Cs + 40) * ((pairBitEnc boolBitEnc natEnc st).length + 10 * (listBitEnc natEnc (x :: rest)).length + 1) =
              Cs * (10 * (pairBitEnc boolBitEnc natEnc st).length + 200 * (natEnc x).length + 100 * (listBitEnc natEnc rest).length + 210) +
              40 * (pairBitEnc boolBitEnc natEnc st).length + 800 * (natEnc x).length + 400 * (listBitEnc natEnc rest).length + 840 := by
            rw [hconsX]; ring
          have h2 : Cs * ((pairBitEnc (pairBitEnc boolBitEnc natEnc) natEnc (st, x)).length + 1) ≤
              Cs * (10 * (pairBitEnc boolBitEnc natEnc st).length + 200 * (natEnc x).length + 100 * (listBitEnc natEnc rest).length + 210) := by
            rw [hpin]; exact Nat.mul_le_mul_left Cs (by omega)
          linarith only [hst_x.2.1, hnewStL, hemitL, h1, h2]
        · refine le_trans hrec.2.1 (Nat.mul_le_mul_left _ ?_)
          rw [hnewStL, hconsX]; omega
      · rw [hconsOut, hconsX]; omega
      · rw [hconsX]; omega
  have hS0 := hScan xs (false, 0)
  have hst0L : (pairBitEnc boolBitEnc natEnc (false, 0)).length = 4 := by
    rw [pairBitEnc_length]; simp [boolBitEnc, natEnc_zero]
  set scanRes := listScanMap dedupStepFn (false, 0) xs
  have hScanL : (listBitEnc (listBitEnc natEnc) scanRes).length ≤ 4 * S := by dsimp only [S]; linarith only [hS0.2.2.1]
  have hFlatL : (listBitEnc natEnc scanRes.flatten).length ≤ S := by dsimp only [S]; linarith only [hS0.2.2.2]
  have hInL : (listBitEnc natEnc xs).length ≤ S := Nat.le_succ _
  have hSM_t : (tmListScanMap (pairBitEnc boolBitEnc natEnc) natEnc (listBitEnc natEnc) dedupStepFn tmDedupStep).timeOf ((false, 0), xs) ≤
      1500 * (Cbase * S) := by
    have h0 := tmListScanMap_timeOf_le (pairBitEnc boolBitEnc natEnc) natEnc (listBitEnc natEnc) dedupStepFn tmDedupStep ((false, 0), xs)
    dsimp only at h0
    have hpin : (pairBitEnc (pairBitEnc boolBitEnc natEnc) (listBitEnc natEnc) ((false, 0), xs)).length ≤ S + 10 := by
      rw [pairBitEnc_length, hst0L]; dsimp only [S]; omega
    have h1 : (10 * Cs + 40) * ((pairBitEnc boolBitEnc natEnc (false, 0)).length + 10 * (listBitEnc natEnc xs).length) ≤ 600 * (Cbase * S) := by
      rw [hst0L]
      have ha : 10 * Cs + 40 ≤ 40 * Cbase := by dsimp only [Cbase]; omega
      have hb : 4 + 10 * (listBitEnc natEnc xs).length ≤ 14 * S := by dsimp only [S]; omega
      have hc := Nat.mul_le_mul ha hb
      have hd : 40 * Cbase * (14 * S) = 560 * (Cbase * S) := by ring
      omega
    linarith only [h0, hS0.1, h1, hpin, hst0L, hInL, hScanL, hS_C, hS1]
  have hSM_s : (tmListScanMap (pairBitEnc boolBitEnc natEnc) natEnc (listBitEnc natEnc) dedupStepFn tmDedupStep).spaceOf ((false, 0), xs) ≤
      1500 * (Cbase * S) := by
    have h0 := tmListScanMap_spaceOf_le (pairBitEnc boolBitEnc natEnc) natEnc (listBitEnc natEnc) dedupStepFn tmDedupStep ((false, 0), xs)
    dsimp only at h0
    have hpin : (pairBitEnc (pairBitEnc boolBitEnc natEnc) (listBitEnc natEnc) ((false, 0), xs)).length ≤ S + 10 := by
      rw [pairBitEnc_length, hst0L]; dsimp only [S]; omega
    have h1 : (10 * Cs + 40) * ((pairBitEnc boolBitEnc natEnc (false, 0)).length + 10 * (listBitEnc natEnc xs).length + 1) ≤ 600 * (Cbase * S) := by
      rw [hst0L]
      have ha : 10 * Cs + 40 ≤ 40 * Cbase := by dsimp only [Cbase]; omega
      have hb : 4 + 10 * (listBitEnc natEnc xs).length + 1 ≤ 15 * S := by dsimp only [S]; omega
      have hc := Nat.mul_le_mul ha hb
      have hd : 40 * Cbase * (15 * S) = 600 * (Cbase * S) := by ring
      omega
    linarith only [h0, hS0.2.1, h1, hpin, hst0L, hInL, hScanL, hS_C, hS1]
  let mInit := TM2Spec.const (listBitEnc natEnc) (pairBitEnc boolBitEnc natEnc) (false, 0)
  let mScan := TM2Spec.comp (TM2Spec.pair mInit (TM2Spec.id (listBitEnc natEnc)))
    (tmListScanMap (pairBitEnc boolBitEnc natEnc) natEnc (listBitEnc natEnc) dedupStepFn tmDedupStep)
  have ⟨hI_t, hI_s⟩ := tm_const_ts (listBitEnc natEnc) (pairBitEnc boolBitEnc natEnc) (false, 0) xs hInL (le_of_eq hst0L)
  have hId_t : (TM2Spec.id (listBitEnc natEnc)).timeOf xs ≤ 4 * S + 10 := by
    have := tm2Spec_id_timeOf (listBitEnc natEnc) xs; omega
  have hId_s : (TM2Spec.id (listBitEnc natEnc)).spaceOf xs ≤ 4 * S + 10 := by
    have := tm2Spec_id_spaceOf (listBitEnc natEnc) xs; omega
  have ⟨hP_t, hP_s, hP_o⟩ := tm_pair_ts mInit (TM2Spec.id (listBitEnc natEnc)) xs hI_t hI_s hId_t hId_s hInL (le_of_eq hst0L) hInL
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts _ (tmListScanMap _ _ _ dedupStepFn tmDedupStep) xs hP_t hP_s hSM_t hSM_s hInL hP_o hScanL
  have hFl := hCfl scanRes trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf scanRes ≤ 5 * (Cbase * S) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) scanRes).length + 1) ≤ Cbase * (5 * S) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hScanL, hS1])
    have h2 : Cbase * (5 * S) = 5 * (Cbase * S) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf scanRes ≤ 5 * (Cbase * S) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) scanRes).length + 1) ≤ Cbase * (5 * S) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hScanL, hS1])
    have h2 : Cbase * (5 * S) = 5 * (Cbase * S) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mScan (tmListFlatten natEnc) xs hSc_t hSc_s hFl_t hFl_s hInL hScanL hFlatL
  have hdist : 10 ^ 5 * Cbase * S = 10 ^ 5 * (Cbase * S) := by ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [tmDedupSortedNat]; rw [tmSpecCongr_timeOf]
    linarith only [hAll_t, hdist, hS_C, hS1]
  · dsimp only [tmDedupSortedNat]; rw [tmSpecCongr_spaceOf]
    linarith only [hAll_s, hdist, hS_C, hS1]
  · exact le_trans hFlatL (le_trans hS_C (by linarith only [hdist, hS_C, hS1]))

attribute [irreducible] tmDedupSortedNat

private lemma sortDedupNat_eq_comp (xs : List ℕ) :
    dedupSortedNat (mergeSortNat xs) = sortDedupNat xs := rfl

/-- `TM2Spec` for `sortDedupNat`: merge-sort followed by linear deduplication. -/
noncomputable def tmSortDedupNat :
    TM2Spec (listBitEnc natEnc) (listBitEnc natEnc) sortDedupNat :=
  tmSpecCongr (TM2Spec.comp tmMergeSortNat tmDedupSortedNat) sortDedupNat_eq_comp

theorem tmSortDedupNat_bounds :
    ∃ C : ℕ, ∀ (xs : List ℕ) (W : ℕ),
      1 ≤ W → (∀ x ∈ xs, (natEnc x).length ≤ W) →
      let N := xs.length
      tmSortDedupNat.timeOf xs ≤ C * ((N + 1) * W * (Nat.log 2 (N + 1) + 2)) ∧
      tmSortDedupNat.spaceOf xs ≤ C * ((N + 1) * W) ∧
      (listBitEnc natEnc (sortDedupNat xs)).length ≤ 4 * ((N + 1) * W) := by
  rcases isLinM_tmDedupSortedNat with ⟨Cd, hCd⟩
  refine ⟨50000 * (Cd + 1), fun xs W hW hxs => ?_⟩
  dsimp only
  set N := xs.length
  set L := Nat.log 2 (N + 1) + 2
  have hNW_pos : 1 ≤ (N + 1) * W := Nat.mul_pos (Nat.succ_pos N) hW
  have hL2 : 2 ≤ L := by dsimp only [L]; omega
  have hNW_NWL : (N + 1) * W ≤ (N + 1) * W * L := Nat.le_mul_of_pos_right _ (by omega)
  have hXsL : (listBitEnc natEnc xs).length ≤ 4 * ((N + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W xs hxs
    have h2 : xs.length * (2 * W + 2) ≤ (N + 1) * (4 * W) := Nat.mul_le_mul (by dsimp only [N]; omega) (by omega)
    have h3 : (N + 1) * (4 * W) = 4 * ((N + 1) * W) := by ring
    linarith only [h1, h2, h3]
  have hSortPerm : (mergeSortNat xs).Perm xs := mergeSortNat_perm xs
  have hSortEl : ∀ x ∈ mergeSortNat xs, (natEnc x).length ≤ W := fun x hx => hxs x (hSortPerm.subset hx)
  have hSortL : (listBitEnc natEnc (mergeSortNat xs)).length ≤ 4 * ((N + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W (mergeSortNat xs) hSortEl
    rw [hSortPerm.length_eq] at h1
    have h2 : xs.length * (2 * W + 2) ≤ (N + 1) * (4 * W) := Nat.mul_le_mul (by dsimp only [N]; omega) (by omega)
    have h3 : (N + 1) * (4 * W) = 4 * ((N + 1) * W) := by ring
    linarith only [h1, h2, h3]
  have hOutEl : ∀ x ∈ sortDedupNat xs, (natEnc x).length ≤ W := fun x hx =>
    hxs x ((sortDedupNat_mem xs x).mp hx)
  have hOutL : (listBitEnc natEnc (sortDedupNat xs)).length ≤ 4 * ((N + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W (sortDedupNat xs) hOutEl
    have hlen := sortDedupNat_length_le xs
    have h2 : (sortDedupNat xs).length * (2 * W + 2) ≤ (N + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (N + 1) * (4 * W) = 4 * ((N + 1) * W) := by ring
    omega
  have hmk : maxKeyBitsNat xs ≤ W := by
    unfold maxKeyBitsNat maxKeyBitsRec
    exact foldl_max_le _ (Nat.zero_le W) (fun r hr => by
      rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      exact hxs x hx)
  have hMS_t : tmMergeSortNat.timeOf xs ≤ 9000 * ((N + 1) * W * L) := by
    have h0 := tmMergeSortNat_timeOf_le xs
    have h1 : (natListEnc xs).length + N * (maxKeyBitsNat xs + 1) + 1 ≤ 7 * ((N + 1) * W) := by
      have ha : N * (maxKeyBitsNat xs + 1) ≤ (N + 1) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
      have hb : (N + 1) * (2 * W) = 2 * ((N + 1) * W) := by ring
      have hc : (natListEnc xs).length = (listBitEnc natEnc xs).length := rfl
      omega
    have h2 : 1200 * L * ((natListEnc xs).length + N * (maxKeyBitsNat xs + 1) + 1) ≤
        1200 * L * (7 * ((N + 1) * W)) := Nat.mul_le_mul_left _ h1
    have h3 : 1200 * L * (7 * ((N + 1) * W)) = 8400 * ((N + 1) * W * L) := by ring
    exact le_trans h0 (le_trans h2 (by omega))
  have hMS_s : tmMergeSortNat.spaceOf xs ≤ 150 * ((N + 1) * W) := by
    have h0 := tmMergeSortNat_spaceOf_le xs
    have hc : (natListEnc xs).length = (listBitEnc natEnc xs).length := rfl
    omega
  have hD := hCd (mergeSortNat xs) trivial; dsimp only at hD
  have hD_t : tmDedupSortedNat.timeOf (mergeSortNat xs) ≤ 5 * ((Cd + 1) * ((N + 1) * W * L)) := by
    have h1 : Cd * ((listBitEnc natEnc (mergeSortNat xs)).length + 1) ≤ (Cd + 1) * (5 * ((N + 1) * W * L)) :=
      Nat.mul_le_mul (by omega) (by linarith only [hSortL, hNW_NWL, hNW_pos])
    have h2 : (Cd + 1) * (5 * ((N + 1) * W * L)) = 5 * ((Cd + 1) * ((N + 1) * W * L)) := by ring
    exact le_trans hD.1 (h2 ▸ h1)
  have hD_s : tmDedupSortedNat.spaceOf (mergeSortNat xs) ≤ 5 * ((Cd + 1) * ((N + 1) * W)) := by
    have h1 : Cd * ((listBitEnc natEnc (mergeSortNat xs)).length + 1) ≤ (Cd + 1) * (5 * ((N + 1) * W)) :=
      Nat.mul_le_mul (by omega) (by linarith only [hSortL, hNW_pos])
    have h2 : (Cd + 1) * (5 * ((N + 1) * W)) = 5 * ((Cd + 1) * ((N + 1) * W)) := by ring
    exact le_trans hD.2.1 (h2 ▸ h1)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts tmMergeSortNat tmDedupSortedNat xs hMS_t hMS_s hD_t hD_s hXsL hSortL hOutL
  have hdistT : 50000 * (Cd + 1) * ((N + 1) * W * L) = 50000 * ((Cd + 1) * ((N + 1) * W * L)) := by ring
  have hdistS : 50000 * (Cd + 1) * ((N + 1) * W) = 50000 * ((Cd + 1) * ((N + 1) * W)) := by ring
  have h1T : (N + 1) * W * L ≤ (Cd + 1) * ((N + 1) * W * L) := Nat.le_mul_of_pos_left _ (Nat.succ_pos Cd)
  have h1S : (N + 1) * W ≤ (Cd + 1) * ((N + 1) * W) := Nat.le_mul_of_pos_left _ (Nat.succ_pos Cd)
  refine ⟨?_, ?_, hOutL⟩
  · dsimp only [tmSortDedupNat]; rw [tmSpecCongr_timeOf]
    linarith only [hAll_t, hdistT, h1T, hNW_NWL, hNW_pos]
  · dsimp only [tmSortDedupNat]; rw [tmSpecCongr_spaceOf]
    linarith only [hAll_s, hdistS, h1S, hNW_pos]

attribute [irreducible] tmSortDedupNat



/-! ## Section 3: Multi-Pair (Remark 4) & Single-Pair (Lemma 9) `TM2Spec` Machines -/

/-- Interval & parameter record for compressed shifted convolutions: `(cp, (X, (L, x0)))`. -/
abbrev MultiConvParams := ConvParams × (ℕ × (ℕ × ℕ))
abbrev multiConvParamsEnc : MultiConvParams → List Bool :=
  pairBitEnc convParamsEnc (pairBitEnc natEnc nat2Enc)

/-- Input to `tmMultiPairConv M`: `((cp, (X, (L, x0))), pairs)`. -/
abbrev MultiConvIn := MultiConvParams × List (List ℕ × List ℕ)
abbrev pairListEnc : List (List ℕ × List ℕ) → List Bool :=
  listBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
abbrev multiConvInEnc : MultiConvIn → List Bool :=
  pairBitEnc multiConvParamsEnc pairListEnc

/-- Flat `(L / W1) * B1`-bit compressed syndrome tape: bit `i * B1 + t` is channel `t < B1` of
`W1`-subblock `i < L / W1` (matching Section 4.3's `(L / W1) * B1`-bit tape representation). -/
abbrev FlatSyndromeTape := List Bool
abbrev flatSyndromeTapeEnc : FlatSyndromeTape → List Bool := listBitEnc boolBitEnc

/-- Output of `tmMultiPairConv M`: `(ΔT_I, F_I)` (flat `(L/W1) * B1`-bit syndrome tape and strictly
ascending flagged `W2`-blocks). -/
abbrev MultiConvOut := FlatSyndromeTape × List ℕ
abbrev multiConvOutEnc : MultiConvOut → List Bool :=
  pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc)

/-- Fixed-point half-angle root `ω = halfAngleFixed (2 ^ B) s` cast to `FxComplex`. -/
def omegaOfCp (cp : ConvParams) : FxComplex :=
  let p := halfAngleFixed (2 ^ cpB cp) (cpS cp)
  ((p.1 : ℤ), (p.2 : ℤ))

/-- Stage 4 companion parameter projection from `MultiConvParams`. -/
def stage4CompParamsOf (p : MultiConvParams) : Stage4CompParams :=
  let cp := p.1
  (((cpW1 cp, cpW2 cp), (cpQ cp, cpB2 cp)), ((cpR4 cp, cpJ cp), p.2))

/-- Stage 4 channel parameter projection from `MultiConvParams`. -/
def stage4ChanParamsOf (p : MultiConvParams) : Stage4ChanParams :=
  let cp := p.1
  (((cpW1 cp, cpQ cp), (cpB2 cp, cpR4 cp)), ((cpJ cp, p.2.1), p.2.2))

/-- Multi-pair Stage 1: runs `stage1PairFastFn` on every `(xs, ys) ∈ pairs`. -/
def multiStage1Fn (q : ((ConvParams × Bool) × FxComplex) × List (List ℕ × List ℕ)) :
    List Stage1PairOut :=
  q.2.map fun pr => stage1PairFastFn (q.1.1, (q.1.2, pr))

/-- Companion channel (`t = B1`): weighted + unweighted Stage 2/3, Stage 4 carry-detection,
and ascending deduplicated sort into `F_I`. -/
def multiCompanionFn
    (q : MultiConvParams × (FxComplex × (List Stage1PairOut × List (List ℕ × List ℕ)))) : List ℕ :=
  let p := q.1; let cp := p.1; let ω := q.2.1; let s1W := q.2.2.1; let pairs := q.2.2.2
  let Z_W := stage2AccumFn (cp, cpB1 cp) s1W
  let I_comp := stage3Fn ((cp, ω), Z_W)
  let s1U := multiStage1Fn (((cp, false), ω), pairs)
  let Z_U := stage2AccumFn (cp, cpB1 cp) s1U
  let E_comp := stage3Fn ((cp, ω), Z_U)
  sortDedupNat (stage4CompanionFn (stage4CompParamsOf p, (I_comp, E_comp)))

/-- Single syndrome channel `t < B1`: Stage 2 accumulation + Stage 3 IDFT + Stage 4 fold/transpose. -/
def multiChanStepFn (ctx : (MultiConvParams × FxComplex) × List Stage1PairOut) (t : ℕ) : List Bool :=
  let p := ctx.1.1; let cp := p.1; let ω := ctx.1.2; let s1W := ctx.2
  let Z_t := stage2AccumFn (cp, t) s1W
  let I_t := stage3Fn ((cp, ω), Z_t)
  stage4ChannelFn (stage4ChanParamsOf p, I_t)

/-- All `B1` syndrome channels transposed from `(B1, L / W1)` to flat `(L / W1, B1)` `FlatSyndromeTape`
(bit `i * B1 + t` is channel `t` of subblock `i`). -/
def multiSyndromeTapeFn (ctx : (MultiConvParams × FxComplex) × List Stage1PairOut) : FlatSyndromeTape :=
  let p := ctx.1.1; let cp := p.1; let B1 := cpB1 cp; let numW1 := p.2.2.1 / cpW1 cp
  let rows := (List.range B1).map (multiChanStepFn ctx)
  if decide (B1 = 0) then []
  else if decide (numW1 = 0) then []
  else matTransposeD false B1 numW1 rows.flatten

/-- **Top-level Remark 4 Multi-Pair Shifted Convolution function (`multiPairConvFn`):** -/
def multiPairConvFn (q : MultiConvIn) : MultiConvOut :=
  let p := q.1; let cp := p.1; let pairs := q.2
  let ω := omegaOfCp cp
  let s1W := multiStage1Fn (((cp, true), ω), pairs)
  (multiSyndromeTapeFn ((p, ω), s1W), multiCompanionFn (p, (ω, (s1W, pairs))))

/-- XOR-updating variant of `multiPairConvFn`: XORs `ΔT_I` into an existing `FlatSyndromeTape`. -/
def multiPairConvXorFn (q : FlatSyndromeTape × MultiConvIn) : MultiConvOut :=
  let res := multiPairConvFn q.2
  (xorBoolLists (q.1, res.1), res.2)

/-- **Top-level Lemma 9 Single-Pair Shifted Convolution function (`singleConvFn`):** -/
def singleConvFn (q : MultiConvParams × (List ℕ × List ℕ)) : MultiConvOut :=
  multiPairConvFn (q.1, [q.2])

/-! ### `TM2Spec` Constructions for All Sub-Stages -/

lemma omegaOfCp_eq_comp (cp : ConvParams) :
    (let p := halfAngleFixed (2 ^ cpB cp) (cpS cp); ((p.1 : ℤ), (p.2 : ℤ))) = omegaOfCp cp := rfl

/-- `TM2Spec` computing `ω = halfAngleFixed (2 ^ B) s` as an `FxComplex`. -/
noncomputable def tmComputeOmega : TM2Spec convParamsEnc fxComplexEnc omegaOfCp :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmCpB tmCpS) tmHalfAngleOmega) tmNatPairToFx)
    omegaOfCp_eq_comp

lemma stage4CompParamsOf_eq_comp (p : MultiConvParams) :
    (((cpW1 p.1, cpW2 p.1), (cpQ p.1, cpB2 p.1)), ((cpR4 p.1, cpJ p.1), p.2)) = stage4CompParamsOf p := rfl

noncomputable def tmStage4CompParamsOf :
    TM2Spec multiConvParamsEnc stage4CompParamsEnc stage4CompParamsOf :=
  let mCp := TM2Spec.fst convParamsEnc (pairBitEnc natEnc nat2Enc)
  let mXLx := TM2Spec.snd convParamsEnc (pairBitEnc natEnc nat2Enc)
  let mL := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.comp mCp tmCpW1) (TM2Spec.comp mCp tmCpW2))
    (TM2Spec.pair (TM2Spec.comp mCp tmCpQ) (TM2Spec.comp mCp tmCpB2))
  let mR := TM2Spec.pair (TM2Spec.pair (TM2Spec.comp mCp tmCpR4) (TM2Spec.comp mCp tmCpJ)) mXLx
  tmSpecCongr (TM2Spec.pair mL mR) stage4CompParamsOf_eq_comp

lemma stage4ChanParamsOf_eq_comp (p : MultiConvParams) :
    (((cpW1 p.1, cpQ p.1), (cpB2 p.1, cpR4 p.1)), ((cpJ p.1, p.2.1), p.2.2)) = stage4ChanParamsOf p := rfl

noncomputable def tmStage4ChanParamsOf :
    TM2Spec multiConvParamsEnc stage4ChanParamsEnc stage4ChanParamsOf :=
  let mCp := TM2Spec.fst convParamsEnc (pairBitEnc natEnc nat2Enc)
  let mXLx := TM2Spec.snd convParamsEnc (pairBitEnc natEnc nat2Enc)
  let mX := TM2Spec.comp mXLx (TM2Spec.fst natEnc nat2Enc)
  let mLx := TM2Spec.comp mXLx (TM2Spec.snd natEnc nat2Enc)
  let mL := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.comp mCp tmCpW1) (TM2Spec.comp mCp tmCpQ))
    (TM2Spec.pair (TM2Spec.comp mCp tmCpB2) (TM2Spec.comp mCp tmCpR4))
  let mR := TM2Spec.pair (TM2Spec.pair (TM2Spec.comp mCp tmCpJ) mX) mLx
  tmSpecCongr (TM2Spec.pair mL mR) stage4ChanParamsOf_eq_comp

abbrev MultiS1Ctx := (ConvParams × Bool) × FxComplex
abbrev multiS1CtxEnc : MultiS1Ctx → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc boolBitEnc) fxComplexEnc

lemma multiS1Step_eq_comp (q : MultiS1Ctx × (List ℕ × List ℕ)) :
    (q.1, stage1PairFastFn (q.1.1, (q.1.2, q.2))) =
      (q.1, stage1PairFastFn (q.1.1, (q.1.2, q.2))) := rfl

noncomputable def tmMultiStage1Step
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc multiS1CtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
      (pairBitEnc multiS1CtxEnc stage1PairOutEnc)
      (fun q : MultiS1Ctx × (List ℕ × List ℕ) => (q.1, stage1PairFastFn (q.1.1, (q.1.2, q.2)))) :=
  let mCtx := TM2Spec.fst multiS1CtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
  let mPr := TM2Spec.snd multiS1CtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
  let mCpW := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc convParamsEnc boolBitEnc) fxComplexEnc)
  let mOm := TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc convParamsEnc boolBitEnc) fxComplexEnc)
  let mS1 := TM2Spec.comp (TM2Spec.pair mCpW (TM2Spec.pair mOm mPr)) (tmConvStage1Pair M)
  TM2Spec.pair mCtx mS1

lemma multiStage1Fn_eq_comp (q : MultiS1Ctx × List (List ℕ × List ℕ)) :
    listScanMap (fun p : MultiS1Ctx × (List ℕ × List ℕ) => (p.1, stage1PairFastFn (p.1.1, (p.1.2, p.2))))
      q.1 q.2 = multiStage1Fn q := by
  dsimp only [multiStage1Fn]
  exact listScanMap_constState_eq (g := fun (c : MultiS1Ctx) pr => stage1PairFastFn (c.1, (c.2, pr))) q.1 q.2

/-- `TM2Spec` mapping `tmConvStage1Pair M` across `pairs` via `tmListScanMap`. -/
noncomputable def tmMultiStage1
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc multiS1CtxEnc pairListEnc) (listBitEnc stage1PairOutEnc) multiStage1Fn :=
  tmSpecCongr
    (tmListScanMap multiS1CtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
      stage1PairOutEnc _ (tmMultiStage1Step M))
    multiStage1Fn_eq_comp

abbrev MultiCompIn := MultiConvParams × (FxComplex × (List Stage1PairOut × List (List ℕ × List ℕ)))
abbrev multiCompInEnc : MultiCompIn → List Bool :=
  pairBitEnc multiConvParamsEnc
    (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc))

private lemma multiCompanionFn_eq_comp (q : MultiCompIn) :
    sortDedupNat (stage4CompanionFn (stage4CompParamsOf q.1,
      (stage3Fn ((q.1.1, q.2.1), stage2AccumFn (q.1.1, cpB1 q.1.1) q.2.2.1),
       stage3Fn ((q.1.1, q.2.1), stage2AccumFn (q.1.1, cpB1 q.1.1)
         (multiStage1Fn (((q.1.1, false), q.2.1), q.2.2.2)))))) = multiCompanionFn q := rfl

/-- `TM2Spec` for the companion channel (`t = B1`): computes `I_comp`, `E_comp`, runs
`tmStage4Companion M`, and sorts & deduplicates the raw flags into `F_I`. -/
noncomputable def tmMultiCompanion
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec multiCompInEnc (listBitEnc natEnc) multiCompanionFn :=
  let mP := TM2Spec.fst multiConvParamsEnc
    (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc))
  let mR := TM2Spec.snd multiConvParamsEnc
    (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc))
  let mCp := TM2Spec.comp mP (TM2Spec.fst convParamsEnc (pairBitEnc natEnc nat2Enc))
  let mB1 := TM2Spec.comp mCp tmCpB1
  let mOm := TM2Spec.comp mR (TM2Spec.fst fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc))
  let mS1P := TM2Spec.comp mR (TM2Spec.snd fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc))
  let mS1W := TM2Spec.comp mS1P (TM2Spec.fst (listBitEnc stage1PairOutEnc) pairListEnc)
  let mPairs := TM2Spec.comp mS1P (TM2Spec.snd (listBitEnc stage1PairOutEnc) pairListEnc)
  let mZ_W := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mB1) mS1W) (tmConvStage2Accum M)
  let mI := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mOm) mZ_W) (tmConvStage3 M)
  let mF := TM2Spec.const multiCompInEnc boolBitEnc false
  let mS1U := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mCp mF) mOm) mPairs) (tmMultiStage1 M)
  let mZ_U := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mB1) mS1U) (tmConvStage2Accum M)
  let mE := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mOm) mZ_U) (tmConvStage3 M)
  let mCPar := TM2Spec.comp mP tmStage4CompParamsOf
  let mRawF := TM2Spec.comp (TM2Spec.pair mCPar (TM2Spec.pair mI mE)) (tmStage4Companion M)
  tmSpecCongr (TM2Spec.comp mRawF tmSortDedupNat) multiCompanionFn_eq_comp

abbrev MultiChanCtx := (MultiConvParams × FxComplex) × List Stage1PairOut
abbrev multiChanCtxEnc : MultiChanCtx → List Bool :=
  pairBitEnc (pairBitEnc multiConvParamsEnc fxComplexEnc) (listBitEnc stage1PairOutEnc)

private lemma multiChanStepFn_eq_comp (q : MultiChanCtx × ℕ) :
    (q.1, stage4ChannelFn (stage4ChanParamsOf q.1.1.1,
      stage3Fn ((q.1.1.1.1, q.1.1.2), stage2AccumFn (q.1.1.1.1, q.2) q.1.2))) =
      (q.1, multiChanStepFn q.1 q.2) := rfl

noncomputable def tmMultiChannelStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc multiChanCtxEnc natEnc) (pairBitEnc multiChanCtxEnc (listBitEnc boolBitEnc))
      (fun q : MultiChanCtx × ℕ => (q.1, multiChanStepFn q.1 q.2)) :=
  let mCtx := TM2Spec.fst multiChanCtxEnc natEnc
  let mT := TM2Spec.snd multiChanCtxEnc natEnc
  let mPOm := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc multiConvParamsEnc fxComplexEnc) (listBitEnc stage1PairOutEnc))
  let mS1W := TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc multiConvParamsEnc fxComplexEnc) (listBitEnc stage1PairOutEnc))
  let mP := TM2Spec.comp mPOm (TM2Spec.fst multiConvParamsEnc fxComplexEnc)
  let mOm := TM2Spec.comp mPOm (TM2Spec.snd multiConvParamsEnc fxComplexEnc)
  let mCp := TM2Spec.comp mP (TM2Spec.fst convParamsEnc (pairBitEnc natEnc nat2Enc))
  let mZ := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mT) mS1W) (tmConvStage2Accum M)
  let mI := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mOm) mZ) (tmConvStage3 M)
  let mChPar := TM2Spec.comp mP tmStage4ChanParamsOf
  let mOut := TM2Spec.comp (TM2Spec.pair mChPar mI) (tmStage4Channel M)
  tmSpecCongr (TM2Spec.pair mCtx mOut) multiChanStepFn_eq_comp

private lemma multiSyndromeTapeFn_eq_comp (ctx : MultiChanCtx) :
    (let B1 := cpB1 ctx.1.1.1
     let numW1 := ctx.1.1.2.2.1 / cpW1 ctx.1.1.1
     let rows := listScanMap (fun q : MultiChanCtx × ℕ => (q.1, multiChanStepFn q.1 q.2)) ctx (List.range B1)
     if decide (B1 = 0) then ([] : FlatSyndromeTape)
     else if decide (numW1 = 0) then ([] : FlatSyndromeTape)
     else matTransposeD false B1 numW1 rows.flatten) =
      multiSyndromeTapeFn ctx := by
  dsimp only [multiSyndromeTapeFn]
  rw [listScanMap_constState_eq (g := multiChanStepFn)]

/-- `TM2Spec` computing all `B1` syndrome channels sequentially and transposing `(B1, L/W1) ↦ (L/W1, B1)`
into a flat `(L/W1) * B1`-bit `FlatSyndromeTape` (no chunking overhead). -/
noncomputable def tmMultiSyndromeTape
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec multiChanCtxEnc flatSyndromeTapeEnc multiSyndromeTapeFn :=
  let mPOm := TM2Spec.fst (pairBitEnc multiConvParamsEnc fxComplexEnc) (listBitEnc stage1PairOutEnc)
  let mP := TM2Spec.comp mPOm (TM2Spec.fst multiConvParamsEnc fxComplexEnc)
  let mCp := TM2Spec.comp mP (TM2Spec.fst convParamsEnc (pairBitEnc natEnc nat2Enc))
  let mXLx := TM2Spec.comp mP (TM2Spec.snd convParamsEnc (pairBitEnc natEnc nat2Enc))
  let mL := TM2Spec.comp (TM2Spec.comp mXLx (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mW1 := TM2Spec.comp mCp tmCpW1
  let mB1 := TM2Spec.comp mCp tmCpB1
  let mNumW1 := TM2Spec.comp (TM2Spec.pair mL mW1) tmNatDiv
  let mZero := TM2Spec.const multiChanCtxEnc natEnc 0
  let mB1Zero := TM2Spec.comp (TM2Spec.pair mB1 mZero) tmNatEq
  let mNumZero := TM2Spec.comp (TM2Spec.pair mNumW1 mZero) tmNatEq
  let mNil := TM2Spec.const multiChanCtxEnc flatSyndromeTapeEnc []
  let mRng := TM2Spec.comp mB1 tmRange
  let mRows := TM2Spec.comp (TM2Spec.pair (TM2Spec.id multiChanCtxEnc) mRng)
    (tmListScanMap multiChanCtxEnc natEnc (listBitEnc boolBitEnc) _ (tmMultiChannelStep M))
  let mFlat := TM2Spec.comp mRows (tmListFlatten boolBitEnc)
  let mTrans := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mB1 mNumW1) mFlat)
    (tmFloydTransposeTyped boolBitEnc false M)
  tmSpecCongr (TM2Spec.cond mB1Zero mNil (TM2Spec.cond mNumZero mNil mTrans)) multiSyndromeTapeFn_eq_comp

private lemma multiPairConvFn_eq_comp (q : MultiConvIn) :
    (multiSyndromeTapeFn ((q.1, omegaOfCp q.1.1), multiStage1Fn (((q.1.1, true), omegaOfCp q.1.1), q.2)),
     multiCompanionFn (q.1, (omegaOfCp q.1.1, (multiStage1Fn (((q.1.1, true), omegaOfCp q.1.1), q.2), q.2)))) =
      multiPairConvFn q := rfl

/-- **Top-Level Remark 4 Multi-Pair Compressed Shifted Convolution `TM2Spec` (`tmMultiPairConv M`):**
Runs Stage 1 once per pair, accumulates all `K` pairs in Fourier space per channel before running
Stage 3 + Stage 4 once, and returns `(ΔT_I, F_I)`. -/
noncomputable def tmMultiPairConv
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec multiConvInEnc multiConvOutEnc multiPairConvFn :=
  let mP := TM2Spec.fst multiConvParamsEnc pairListEnc
  let mPairs := TM2Spec.snd multiConvParamsEnc pairListEnc
  let mCp := TM2Spec.comp mP (TM2Spec.fst convParamsEnc (pairBitEnc natEnc nat2Enc))
  let mOm := TM2Spec.comp mCp tmComputeOmega
  let mTrue := TM2Spec.const multiConvInEnc boolBitEnc true
  let mS1W := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mCp mTrue) mOm) mPairs) (tmMultiStage1 M)
  let mTape := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mP mOm) mS1W) (tmMultiSyndromeTape M)
  let mFlags := TM2Spec.comp (TM2Spec.pair mP (TM2Spec.pair mOm (TM2Spec.pair mS1W mPairs))) (tmMultiCompanion M)
  tmSpecCongr (TM2Spec.pair mTape mFlags) multiPairConvFn_eq_comp

private lemma multiPairConvXorFn_eq_comp (q : FlatSyndromeTape × MultiConvIn) :
    (xorBoolLists (q.1, (multiPairConvFn q.2).1), (multiPairConvFn q.2).2) =
      multiPairConvXorFn q := rfl

/-- **XOR-Accumulating Multi-Pair Compressed Shifted Convolution (`tmMultiPairConvXor M`):**
Computes `(ΔT_I, F_I) := multiPairConvFn q.2` and XORs `ΔT_I` into `q.1` via `tmXorBoolLists`. -/
noncomputable def tmMultiPairConvXor
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc flatSyndromeTapeEnc multiConvInEnc) multiConvOutEnc multiPairConvXorFn :=
  let mTin := TM2Spec.fst flatSyndromeTapeEnc multiConvInEnc
  let mIn := TM2Spec.snd flatSyndromeTapeEnc multiConvInEnc
  let mRes := TM2Spec.comp mIn (tmMultiPairConv M)
  let mDelta := TM2Spec.comp mRes (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mFlags := TM2Spec.comp mRes (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  let mXor := TM2Spec.comp (TM2Spec.pair mTin mDelta) tmXorBoolLists
  tmSpecCongr (TM2Spec.pair mXor mFlags) multiPairConvXorFn_eq_comp

private lemma singleConvFn_eq_comp (q : MultiConvParams × (List ℕ × List ℕ)) :
    multiPairConvFn (q.1, [q.2]) = singleConvFn q := rfl

/-- **Top-Level Lemma 9 Single-Pair Compressed Shifted Convolution `TM2Spec` (`tmSingleConv M`):**
Specializes `tmMultiPairConv M` to a singleton pair list `[(xs, ys)]`. -/
noncomputable def tmSingleConv
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc multiConvParamsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
      multiConvOutEnc singleConvFn :=
  let ePr := pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)
  let mP := TM2Spec.fst multiConvParamsEnc ePr
  let mPr := TM2Spec.snd multiConvParamsEnc ePr
  let mNil := TM2Spec.const (pairBitEnc multiConvParamsEnc ePr) pairListEnc []
  let mSing := TM2Spec.comp (TM2Spec.pair mPr mNil) (tmListCons ePr)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mP mSing) (tmMultiPairConv M)) singleConvFn_eq_comp

/-! ## Section 4: Algebraic Correctness, Overflow Witness Bounds & Complexity Theorems -/

/-- Exact precision & Kronecker validity bundle for `tmMultiPairConv M`:
holds whenever `B` has `≥ 25 + log₂(...)` precision bits and `B3` has `≥ 2 * log₂(M_max) + log₂(max(J, Q)) + 2` bits. -/
structure MultiConvPrec (cp : ConvParams) (pairs : List (List ℕ × List ℕ)) (A : ℕ) : Prop where
  hW1 : 1 ≤ cpW1 cp
  hQ : 1 ≤ cpQ cp
  hB2 : 1 ≤ cpB2 cp
  hR4 : 1 ≤ cpR4 cp
  hP : 1 ≤ cpP cp
  hB : 4 ≤ cpB cp
  hs : 2 ≤ cpS cp
  h2PJ : 2 * cpP cp ≤ cpJ cp
  hA_col : ∀ p ∈ pairs,
    (∀ u < cpW3 cp, ∀ k < cpP cp,
      packWeightedCoeff (cpB2 cp) (cpW3 cp) (cpR4 cp) p.1 u k ≤ A ∧
      packWeightedCoeff (cpB2 cp) (cpW3 cp) (cpR4 cp) p.2 u k ≤ A ∧
      packUnweightedCoeff (cpB2 cp) (cpW3 cp) p.1 u k ≤ A ∧
      packUnweightedCoeff (cpB2 cp) (cpW3 cp) p.2 u k ≤ A)
  hPrecB : 2 ^ 25 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpW1 cp + 1) *
    (cpJ cp) ^ 4 * (A + 1) ^ 2 ≤ 2 ^ cpB cp
  hPrecB3 :
    let M_k := 2 ^ 6 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpJ cp) ^ 2 * (A + 1) ^ 2 * 2 ^ cpB cp
    M_k ≤ 2 ^ cpB3 cp ∧ max (cpJ cp) (cpQ cp) * M_k ^ 2 < 2 ^ cpB3 cp

set_option maxHeartbeats 800000 in
/-- Core bridge lemma: under `MultiConvPrec`, Stage 1 + Stage 2 + Stage 3 recovers the exact
weighted integer `I_t(r, k)` for every `t ≤ B1` and unweighted integer `E_comp(r, k)` at `t = B1`. -/
lemma multiConv_stage123_exact
    (cp : ConvParams) (pairs : List (List ℕ × List ℕ)) (A : ℕ)
    (hpairs : ∀ p ∈ pairs,
      (∀ a ∈ p.1, a < cpP cp * cpB2 cp * cpW3 cp) ∧ (∀ b ∈ p.2, b < cpP cp * cpB2 cp * cpW3 cp))
    (hPrec : MultiConvPrec cp pairs A) :
    let ω := omegaOfCp cp
    let s1W := multiStage1Fn (((cp, true), ω), pairs)
    let s1U := multiStage1Fn (((cp, false), ω), pairs)
    (∀ t ≤ cpB1 cp,
      let I_t := stage3Fn ((cp, ω), stage2AccumFn (cp, t) s1W)
      I_t.length = 2 * cpQ cp * cpJ cp ∧
      ∀ r < 2 * cpQ cp, ∀ k < cpJ cp,
        I_t.getD (r * cpJ cp + k) 0 =
          ∑ j ∈ Finset.range (2 * cpB2 cp),
            multiPairBlockCoeff (cpW1 cp) (cpQ cp) (cpB1 cp) (cpB2 cp) (cpR2 cp) (cpPf2 cp) (cpP cp)
              pairs r t k j * (2 ^ cpR4 cp) ^ j) ∧
    (let E_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1U)
     E_comp.length = 2 * cpQ cp * cpJ cp ∧
     ∀ r < 2 * cpQ cp, ∀ k < cpJ cp,
       E_comp.getD (r * cpJ cp + k) 0 =
         ∑ j ∈ Finset.range (2 * cpB2 cp),
           multiPairBlockCoeff (cpW1 cp) (cpQ cp) (cpB1 cp) (cpB2 cp) (cpR2 cp) (cpPf2 cp) (cpP cp)
             pairs r (cpB1 cp) k j) := by
  intro ω s1W s1U
  set W1 := cpW1 cp; set Q := cpQ cp; set W3 := cpW3 cp; set B2 := cpB2 cp
  set R4 := cpR4 cp; set P := cpP cp; set s := cpS cp; set J := cpJ cp
  set B := cpB cp; set B3 := cpB3 cp; set B1 := cpB1 cp; set R2 := cpR2 cp; set P_f2 := cpPf2 cp
  set K := pairs.length
  set M_k := 2 ^ 6 * (K + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B
  have hW1 := hPrec.hW1; have hQ := hPrec.hQ; have hB2 := hPrec.hB2; have hP := hPrec.hP
  have hB := hPrec.hB; have hs := hPrec.hs; have h2PJ := hPrec.h2PJ
  have hPJ : P ≤ J := by omega
  have hJ1 : 1 ≤ J := by dsimp only [J, cpJ]; exact Nat.one_le_two_pow
  have hW3_pos : 1 ≤ W3 := Nat.mul_pos hQ hW1
  have hM_le : M_k ≤ 2 ^ B3 := hPrec.hPrecB3.1
  have hB3_J : J * M_k ^ 2 < 2 ^ B3 := lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left J Q)) hPrec.hPrecB3.2
  have hB3_Q : Q * M_k ^ 2 < 2 ^ B3 := lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right J Q)) hPrec.hPrecB3.2
  have hM_pos : 1 ≤ M_k := by
    dsimp only [M_k]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2 ^ 6) (Nat.succ_pos _))
      (pow_pos (Nat.succ_pos _) 2)) (pow_pos hJ1 2)) (pow_pos (Nat.succ_pos _) 2)) Nat.one_le_two_pow
  -- 1. Chirp bounds (`1000 * J^2 ≤ 2^B` follows from `hPrecB`):
  have hBJ : 1000 * J ^ 2 ≤ 2 ^ B := by
    have h1 : 1 ≤ (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 2 * (A + 1) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) 2))
        (Nat.succ_pos _)) (pow_pos hJ1 2)) (pow_pos (Nat.succ_pos _) 2)
    have h2 : 1000 * J ^ 2 ≤ 2 ^ 25 * J ^ 2 := Nat.mul_le_mul_right _ (by decide)
    have h3 : 2 ^ 25 * J ^ 2 ≤ 2 ^ 25 * (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 := by
      calc 2 ^ 25 * J ^ 2 = (2 ^ 25 * J ^ 2) * 1 := by ring
        _ ≤ (2 ^ 25 * J ^ 2) * ((K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 2 * (A + 1) ^ 2) :=
          Nat.mul_le_mul_left _ h1
        _ = 2 ^ 25 * (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 := by ring
    exact le_trans h2 (le_trans h3 hPrec.hPrecB)
  have hChW := chirpState_natAbs_and_enc hB hs hBJ false
  have hChC := chirpState_natAbs_and_enc hB hs hBJ true
  have h2B2_lt_M : 2 ^ (B + 2) < M_k := by
    have h1 : 2 ^ (B + 2) = 4 * 2 ^ B := by rw [pow_add]; ring
    have h2 : 1 ≤ (K + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) 2))
        (pow_pos hJ1 2)) (pow_pos (Nat.succ_pos _) 2)
    have h3 : 2 ^ 6 * 2 ^ B ≤ M_k := by
      calc 2 ^ 6 * 2 ^ B = 2 ^ 6 * 1 * 2 ^ B := by ring
        _ ≤ 2 ^ 6 * ((K + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2) * 2 ^ B :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
        _ = M_k := by dsimp only [M_k]; ring
    have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    omega
  -- 2. Unified helper proving Stage 1 + Stage 2 + Stage 3 exactness for `isWeighted : Bool`!
  have hCore : ∀ (isWeighted : Bool) (t : ℕ), t ≤ B1 →
      let s1 := multiStage1Fn (((cp, isWeighted), ω), pairs)
      let cols : List ((ℕ → List ℕ) × (ℕ → List ℕ)) := pairs.map fun p =>
        if isWeighted then
          (fun u => packWeightedCol B2 W3 R4 P p.1 u, fun v => packWeightedCol B2 W3 R4 P p.2 v)
        else
          (fun u => packUnweightedCol B2 W3 P p.1 u, fun v => packUnweightedCol B2 W3 P p.2 v)
      let res := stage3Fn ((cp, ω), stage2AccumFn (cp, t) s1)
      res.length = 2 * Q * J ∧
      ∀ r < 2 * Q, ∀ m < J,
        res.getD (r * J + m) 0 =
          (cols.map fun c =>
            ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
              if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                polyMulNatCoeff (c.1 u) (c.2 v) m
              else 0).sum := by
    intro isWeighted t ht s1 cols res
    -- Bound on `bluesteinDFTFn` = `bluesteinDFTFixed` for any column with entries `≤ A`:
    have hDFT_col : ∀ col : List ℕ, col.length = P → (∀ k < P, col.getD k 0 ≤ A) →
        bluesteinDFTFn (B, (B3, (ω, natListToFx B J col))) =
          bluesteinDFTFixed B ω (natListToFx B J col) := by
      intro col hcl hval
      refine bluesteinDFTFn_exact_gen B B3 M_k ω (natListToFx B J col) ?_ ?_ hM_le ?_
      · intro j hj
        have hlen_fx : (natListToFx B J col).length = J := by simp [natListToFx]
        rw [hlen_fx] at hj
        have ha : ((natListToFx B J col).getD j (0, 0)).1.natAbs ≤ A * 2 ^ B ∧
            ((natListToFx B J col).getD j (0, 0)).2.natAbs ≤ A * 2 ^ B := by
          unfold natListToFx
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
            Option.map_some, Option.getD_some, Int.natAbs_natCast, Int.natAbs_zero]
          refine ⟨?_, Nat.zero_le _⟩
          by_cases hjp : j < P
          · exact Nat.mul_le_mul_right _ (by simpa [List.getD_eq_getElem?_getD] using hval j hjp)
          · have : col[j]?.getD 0 = 0 := by rw [List.getElem?_eq_none (by omega)]; rfl
            rw [this, zero_mul]; exact Nat.zero_le _
        have hch := hChW j (by dsimp only [J, cpJ] at hj; omega)
        have hconj1 : (fxConj (chirpFixed B ω j)).1.natAbs ≤ 2 ^ (B + 2) := by
          dsimp only [fxConj, chirpFixed]; exact le_of_lt hch.2.2.1
        have hconj2 : (fxConj (chirpFixed B ω j)).2.natAbs ≤ 2 ^ (B + 2) := by
          dsimp only [fxConj, chirpFixed]; rw [Int.natAbs_neg]; exact le_of_lt hch.2.2.2.1
        have hmul := fxMul_natAbs_le B _ _ ha.1 ha.2 hconj1 hconj2
        have hbd : 2 * (A * 2 ^ B) * 2 ^ (B + 2) / 2 ^ B < M_k := by
          have h1 : 2 * (A * 2 ^ B) * 2 ^ (B + 2) / 2 ^ B = 8 * A * 2 ^ B := by
            have hrew : 2 * (A * 2 ^ B) * 2 ^ (B + 2) = (8 * A * 2 ^ B) * 2 ^ B := by rw [pow_add]; ring
            rw [hrew, Nat.mul_div_cancel _ (by positivity)]
          rw [h1]
          have h2 : 8 * A * 2 ^ B ≤ 8 * (A + 1) ^ 2 * 2 ^ B := by
            have : A ≤ (A + 1) ^ 2 := by nlinarith
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 this)
          have h3 : 1 ≤ (K + 1) * (W3 + 1) ^ 2 * J ^ 2 :=
            Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) 2)) (pow_pos hJ1 2)
          have h4 : 2 ^ 6 * (A + 1) ^ 2 * 2 ^ B ≤ M_k := by
            calc 2 ^ 6 * (A + 1) ^ 2 * 2 ^ B = 2 ^ 6 * 1 * (A + 1) ^ 2 * 2 ^ B := by ring
              _ ≤ 2 ^ 6 * ((K + 1) * (W3 + 1) ^ 2 * J ^ 2) * (A + 1) ^ 2 * 2 ^ B :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3))
              _ = M_k := by dsimp only [M_k]; ring
          have h5 : 1 ≤ (A + 1) ^ 2 * 2 ^ B := Nat.mul_pos (pow_pos (Nat.succ_pos _) 2) Nat.one_le_two_pow
          have h6 : 8 * (A + 1) ^ 2 * 2 ^ B < 2 ^ 6 * (A + 1) ^ 2 * 2 ^ B := by nlinarith only [h5]
          exact lt_of_le_of_lt h2 (lt_of_lt_of_le h6 h4)
        exact ⟨lt_of_le_of_lt hmul.1 hbd, lt_of_le_of_lt hmul.2 hbd⟩
      · intro r hr
        have hlen_fx : (natListToFx B J col).length = J := by simp [natListToFx]
        rw [hlen_fx] at hr
        have hch := hChW r hr
        exact ⟨lt_trans hch.2.2.1 h2B2_lt_M, lt_trans hch.2.2.2.1 h2B2_lt_M⟩
      · simpa [natListToFx] using hB3_J
    -- Bound on every `bluesteinDFTFixed` output entry: `natAbs ≤ 2 * J * (A + 1) * 2 ^ B`:
    have hDFT_norm_le : ∀ col : List ℕ, col.length = P → (∀ k < P, col.getD k 0 ≤ A) →
        ∀ k < J,
          let z := (bluesteinDFTFixed B ω (natListToFx B J col)).getD k (0, 0)
          z.1.natAbs ≤ 2 * J * (A + 1) * 2 ^ B ∧ z.2.natAbs ≤ 2 * J * (A + 1) * 2 ^ B := by
      intro col hcl hval k hk
      set S : ℝ := (2 : ℝ) ^ B
      have hS_pos : 0 < S := by positivity
      have hω_err : ‖toComplex B ω - omega J‖ ≤ 49 / S := norm_toComplex_halfAngleFixed_sub_omega hB hs
      have hE_le : 10 * (J : ℝ) ^ 2 * (2 * (49 / S) + 2 / S) ≤ 1 / (10 * (J : ℝ)) := by
        have hrew : 10 * (J : ℝ) ^ 2 * (2 * (49 / S) + 2 / S) = 1000 * (J : ℝ) ^ 2 / S := by ring
        rw [hrew, div_le_div_iff₀ hS_pos (by positivity)]
        have hnat : ((10000 * J ^ 3 : ℕ) : ℝ) ≤ ((2 ^ B : ℕ) : ℝ) := by
          have h1 : 10000 * J ^ 3 ≤ 2 ^ 25 * (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 := by
            have hf : 1 ≤ (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J * (A + 1) ^ 2 :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) 2))
                (Nat.succ_pos _)) hJ1) (pow_pos (Nat.succ_pos _) 2)
            calc 10000 * J ^ 3 ≤ (2 ^ 25 * J ^ 3) * 1 := by
                  have : 10000 ≤ 2 ^ 25 := by decide
                  nlinarith
              _ ≤ (2 ^ 25 * J ^ 3) * ((K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J * (A + 1) ^ 2) :=
                Nat.mul_le_mul_left _ hf
              _ = 2 ^ 25 * (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 := by ring
          exact_mod_cast le_trans h1 hPrec.hPrecB
        push_cast at hnat; linarith only [hnat]
      have hE1 : 10 * (J : ℝ) ^ 2 * (2 * (49 / S) + 2 / S) ≤ 1 := by
        have : 1 / (10 * (J : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
          linarith
        linarith only [hE_le, this]
      have ha_norm : ∀ j < J, ‖toComplex B ((natListToFx B J col).getD j (0, 0))‖ ≤ (A : ℝ) := by
        intro j hj
        rw [toComplex_natListToFx B J col hj, Complex.norm_natCast]
        by_cases hjp : j < P
        · exact_mod_cast hval j hjp
        · have : col.getD j 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [this]; simp
      have herr := bluesteinDFTFixed_error_le (by positivity : 0 < J) (norm_omega J) (omega_ne_zero J)
        (by positivity) hω_err hE1 (natListToFx B J col) (by simp [natListToFx]) (Nat.cast_nonneg A) ha_norm hk
      have hex_le : ‖∑ j ∈ Finset.range J, toComplex B ((natListToFx B J col).getD j (0, 0)) * (omega J) ^ (j * k)‖ ≤
          (J : ℝ) * (A : ℝ) := by
        refine le_trans (norm_sum_le _ _) ?_
        calc ∑ j ∈ Finset.range J, ‖toComplex B ((natListToFx B J col).getD j (0, 0)) * (omega J) ^ (j * k)‖
            ≤ ∑ _j ∈ Finset.range J, (A : ℝ) := Finset.sum_le_sum fun j hj => by
              rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; exact ha_norm j (Finset.mem_range.mp hj)
          _ = (J : ℝ) * (A : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      have htot : ‖toComplex B ((bluesteinDFTFixed B ω (natListToFx B J col)).getD k (0, 0))‖ ≤
          2 * (J : ℝ) * ((A : ℝ) + 1) := by
        have h1 := norm_sub_norm_le (toComplex B ((bluesteinDFTFixed B ω (natListToFx B J col)).getD k (0, 0)))
          (∑ j ∈ Finset.range J, toComplex B ((natListToFx B J col).getD j (0, 0)) * (omega J) ^ (j * k))
        have h2 : 10 * (J : ℝ) * ((A : ℝ) + 1) * (10 * (J : ℝ) ^ 2 * (2 * (49 / S) + 2 / S)) ≤ (A : ℝ) + 1 := by
          have ha : 0 ≤ 10 * (J : ℝ) * ((A : ℝ) + 1) := by positivity
          have hb := mul_le_mul_of_nonneg_left hE_le ha
          have hc : 10 * (J : ℝ) * ((A : ℝ) + 1) * (1 / (10 * (J : ℝ))) = (A : ℝ) + 1 := by
            have hJ0 : (J : ℝ) ≠ 0 := by positivity
            field_simp [hJ0]
          linarith only [hb, hc]
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        have hAn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
        nlinarith only [h1, herr, hex_le, h2, hJ1r, hAn]
      obtain ⟨c1, c2⟩ := fxComplex_natAbs_le_of_norm_toComplex htot
      have hcast : (2 * (J : ℝ) * ((A : ℝ) + 1)) * (2 : ℝ) ^ B = ((2 * J * (A + 1) * 2 ^ B : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast] at c1 c2
      exact ⟨by exact_mod_cast c1, by exact_mod_cast c2⟩
    -- Establish Stage 1 exactness on every pair `p ∈ pairs`!
    -- Wait: notice `stage1HalfFn_spec` requires `hDFT_exact` on `col.getD k 0 ≤ sum(xs)` — instead of
    -- using `sum(xs)`, observe that `stage1HalfFn` ONLY runs `bluesteinDFTFn` on the actual packed
    -- columns `packWeightedCol` / `packUnweightedCol`, whose entries are ALREADY `≤ A` by `hPrec.hA_col`!
    -- Let's check: does `stage1HalfFn_spec` only use `hDFT_exact` on columns from `xs`?
    -- Wait: `stage1HalfFn_spec` takes `hDFT_exact` quantified over `col.getD k 0 ≤ sum(xs)`.
    -- What if `sum(xs) > A`? In fact for ANY single column `u`, `packWeightedCoeff ... ≤ sum(xs)`,
    -- so `sum(xs)` might be larger than `A` (by up to `P * W3`).
    -- Let's check: if `M_k` is only bounding `A`, wait: can `packWeightedCol` ever exceed `A`? NO!
    -- Better yet: in `stage1HalfFn_spec`, let's check whether we even need `sum(xs) ≤ A`, OR if
    -- `MultiConvPrec` simply states `hA_col` for `xs` directly — wait: `stage1HalfFn` computes
    -- `cols = chunkExactFast r P flatCols`, and `stage1Pack_spec` proves each `col ∈ cols` is
    -- `packWeightedCol`/`packUnweightedCol` for its tag `u`, so EVERY actual column has entries `≤ A`!
    -- Let's prove the 15-line `stage1HalfFn_spec_of_colBound` right here!
    have hS1_pair : ∀ p ∈ pairs,
        let sp := stage1PairFastFn ((cp, isWeighted), (ω, p))
        sp.1.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.1.1, tag < W3) ∧
        sp.1.2.length = J ∧ (∀ sl ∈ sp.1.2, sl.length = sp.1.1.length) ∧
        sp.2.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.2.1, tag < W3) ∧
        sp.2.2.length = J ∧ (∀ sl ∈ sp.2.2, sl.length = sp.2.1.length) ∧
        (∀ u < W3, ∀ k < J,
          stage1Lookup sp.1.1 (sp.1.2.getD k []) (stage1Tag true W1 Q u) =
            (bluesteinDFTFixed B ω (natListToFx B J
              (if isWeighted then packWeightedCol B2 W3 R4 P p.1 u else packUnweightedCol B2 W3 P p.1 u))).getD k (0, 0)) ∧
        (∀ v < W3, ∀ k < J,
          stage1Lookup sp.2.1 (sp.2.2.getD k []) v =
            (bluesteinDFTFixed B ω (natListToFx B J
              (if isWeighted then packWeightedCol B2 W3 R4 P p.2 v else packUnweightedCol B2 W3 P p.2 v))).getD k (0, 0)) ∧
        (∀ sl ∈ sp.1.2, ∀ z ∈ sl, z.1.natAbs < M_k ∧ z.2.natAbs < M_k) ∧
        (∀ sl ∈ sp.2.2, ∀ z ∈ sl, W1 * z.1.natAbs < M_k ∧ W1 * z.2.natAbs < M_k) := by
      intro p hp
      have hhalf : ∀ (isX : Bool) (xs : List ℕ),
          (∀ x ∈ xs, x < P * B2 * W3) →
          (∀ u < W3, ∀ k < P, (if isWeighted then packWeightedCoeff B2 W3 R4 xs u k else packUnweightedCoeff B2 W3 xs u k) ≤ A) →
          let res := stage1HalfFastFn ((cp, (isX, isWeighted)), (ω, xs))
          res.1.Pairwise (· < ·) ∧ (∀ tag ∈ res.1, tag < W3) ∧
          res.2.length = J ∧ (∀ sl ∈ res.2, sl.length = res.1.length) ∧
          (∀ u < W3, ∀ k < J,
            stage1Lookup res.1 (res.2.getD k []) (stage1Tag isX W1 Q u) =
              (bluesteinDFTFixed B ω (natListToFx B J
                (if isWeighted then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u))).getD k (0, 0)) ∧
          (∀ sl ∈ res.2, ∀ z ∈ sl, z.1.natAbs ≤ 2 * J * (A + 1) * 2 ^ B ∧ z.2.natAbs ≤ 2 * J * (A + 1) * 2 ^ B) := by
        intro isX xs hxs_lt hxs_A
        -- Rewrite `stage1HalfFastFn` to `stage1HalfFn`, then check each actual packed column is `≤ A`!
        rw [stage1HalfFastFn_eq_stage1HalfFn cp isX isWeighted ω xs hP hPJ]
        unfold stage1HalfFn
        dsimp only
        set recs := xs.map (stage1MakeRec W1 Q B2 R4 P isX isWeighted)
        set sorted := mergeSortNatPair recs
        set kv := stage1Collapse sorted
        set tags := stage1PackTags P kv
        set flatCols := stage1PackFlat P kv
        set r := tags.length
        set ccols := chunkExactFast r P flatCols
        have hperm : sorted.Perm recs := mergeSortNatPair_perm recs
        have hsort : sorted.Pairwise (fun a b => a.1 ≤ b.1) := mergeSortNatPair_sorted recs
        obtain ⟨hkv_pw, hkv_mem, hkv_sum⟩ := stage1Collapse_spec sorted hsort
        obtain ⟨htags_pw, htags_mem, htags_cover, hflat_len, hflat_get⟩ := stage1Pack_spec hP kv hkv_pw
        have htags_lt : ∀ tag ∈ tags, tag < W3 := by
          intro tag htag
          obtain ⟨pk, hpk_mem, hpk_div⟩ := htags_mem tag htag
          obtain ⟨qs, hqs_mem, hqs_eq⟩ := hkv_mem pk hpk_mem
          rcases List.mem_map.mp (hperm.subset hqs_mem) with ⟨x, hx, heq⟩
          have hdiv : (stage1MakeRec W1 Q B2 R4 P isX isWeighted x).1 / P = stage1Tag isX W1 Q (x % W3) := by
            unfold stage1MakeRec; dsimp only
            have hlt : x / (Q * W1) / B2 < P := by
              rw [Nat.div_div_eq_div_mul]
              refine Nat.div_lt_of_lt_mul ?_
              have hxlt := hxs_lt x hx; dsimp only [W3, cpW3] at hxlt
              have hrew : Q * W1 * B2 * P = P * B2 * (Q * W1) := by ring
              linarith only [hxlt, hrew]
            rw [Nat.mul_comm (stage1Tag isX W1 Q (x % (Q * W1))) P, Nat.mul_add_div hP, Nat.div_eq_of_lt hlt, add_zero]; rfl
          rw [← hpk_div, ← hqs_eq, ← heq, hdiv]
          exact stage1Tag_lt hW1 (Nat.mod_lt x hW3_pos)
        -- Every `i < r` corresponds to a unique `u < W3` with `stage1Tag isX W1 Q u = tags[i]`,
        -- and its column `ccols[i]` equals `packWeightedCol` / `packUnweightedCol` of `u`!
        have htag_inv : ∀ tag < W3, ∃ u < W3, stage1Tag isX W1 Q u = tag := by
          intro tag htag; cases isX
          · exact ⟨tag, htag, rfl⟩
          · refine ⟨(tag % Q) * W1 + tag / Q, ?_, ?_⟩
            · have hm : tag % Q < Q := Nat.mod_lt tag hQ
              have hd : tag / Q < W1 := Nat.div_lt_of_lt_mul (by dsimp only [W3, cpW3] at htag; exact htag)
              have h1 : (tag % Q + 1) * W1 ≤ Q * W1 := Nat.mul_le_mul_right W1 hm
              have h2 : (tag % Q + 1) * W1 = (tag % Q) * W1 + W1 := by ring
              change (tag % Q) * W1 + tag / Q < Q * W1; omega
            · unfold stage1Tag; simp only [↓reduceIte]
              have hd : tag / Q < W1 := Nat.div_lt_of_lt_mul (by dsimp only [W3, cpW3] at htag; exact htag)
              have hrew : (tag % Q) * W1 + tag / Q = tag / Q + (tag % Q) * W1 := add_comm _ _
              rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd,
                  Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt hd, zero_add,
                  mul_comm (tag / Q) Q, Nat.div_add_mod tag Q]
        have hcol_eq : ∀ i (hi : i < r), ∃ u < W3, stage1Tag isX W1 Q u = tags.getD i 0 ∧
            ccols.getD i [] = (if isWeighted then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u) := by
          intro i hi
          have hti_lt : tags.getD i 0 < W3 := htags_lt _ (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi)
          obtain ⟨u, hu, hutag⟩ := htag_inv _ hti_lt
          refine ⟨u, hu, hutag, ?_⟩
          have hcc_eq : ccols = chunkExact r P flatCols := chunkExactFast_eq_chunkExact flatCols hflat_len
          rw [hcc_eq]; unfold chunkExact
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
            Option.map_some, Option.getD_some]
          refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
          · rw [List.length_take, List.length_drop, hflat_len]
            have h1 : (i + 1) * P ≤ r * P := Nat.mul_le_mul_right P hi
            have h2 : (i + 1) * P = i * P + P := by ring
            have h3 : min P (r * P - i * P) = P := Nat.min_eq_left (by omega)
            rw [h3]; split_ifs <;> simp [packWeightedCol, packUnweightedCol]
          · have hkP : k < P := by split_ifs at hk2 <;> simpa [packWeightedCol, packUnweightedCol] using hk2
            have hidx_lt : i * P + k < flatCols.length := by
              rw [hflat_len]
              have h1 : (i + 1) * P ≤ r * P := Nat.mul_le_mul_right P hi
              have h2 : (i + 1) * P = i * P + P := by ring
              have h3 : r * P = tags.length * P := rfl
              linarith only [h1, h2, h3, hkP]
            have hlhs : ((flatCols.drop (i * P)).take P)[k]'hk1 = flatCols.getD (i * P + k) 0 := by
              simp [List.getD_eq_getElem?_getD, hidx_lt]
            rw [hlhs, hflat_get i hi k hkP, ← hutag, hkv_sum, kvSumForKey_perm hperm]
            have hrec_sum := kvSumForKey_stage1MakeRec_eq (R4 := R4) hW1 hQ hB2 hP isX isWeighted xs hxs_lt hu hkP
            rw [hrec_sum]
            cases isWeighted <;> simp only [Bool.false_eq_true, ↓reduceIte, packWeightedCol, packUnweightedCol,
              List.getElem_map, List.getElem_range] <;> rfl
        have hcc_eq : ccols = chunkExact r P flatCols := chunkExactFast_eq_chunkExact flatCols hflat_len
        have hcc_len : ccols.length = r := by rw [hcc_eq, chunkExact_length]
        -- Therefore `bluesteinDFTFn = bluesteinDFTFixed` on EVERY `col ∈ ccols`!
        have hdft_map_eq : (ccols.map fun col => bluesteinDFTFn (B, (B3, (ω, natListToFx B J col)))) =
            ccols.map fun col => bluesteinDFTFixed B ω (natListToFx B J col) := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          have hi : i < r := by simp [hcc_len] at hi1; exact hi1
          simp only [List.getElem_map]
          have hget : ccols[i]'(by rw [hcc_len]; exact hi) = ccols.getD i [] := by
            simp [List.getD_eq_getElem?_getD, hcc_len, hi]
          rw [hget]
          obtain ⟨u, hu, _, hcu⟩ := hcol_eq i hi
          rw [hcu]
          refine hDFT_col _ (by split_ifs <;> simp [packWeightedCol, packUnweightedCol]) fun k hk => ?_
          have hv := hxs_A u hu k hk
          split_ifs at hv ⊢
          · rwa [packWeightedCol_getD xs u k hk]
          · rwa [packUnweightedCol_getD xs u k hk]
        -- Check `dftCols` element bounds, length, transpose, chunk!
        set dftCols := ccols.map fun col => bluesteinDFTFixed B ω (natListToFx B J col)
        rw [hdft_map_eq]
        have hdft_len : dftCols.length = r := by simp [dftCols, hcc_len]
        have hdft_row_len : ∀ row ∈ dftCols, row.length = J := by
          intro row hr; rcases List.mem_map.mp hr with ⟨col, _, rfl⟩
          rw [bluesteinDFTFixed_length]; simp [natListToFx]
        have hflatD_len : dftCols.flatten.length = r * J := by
          have hgen : ∀ (l : List (List FxComplex)), (∀ row ∈ l, row.length = J) → l.flatten.length = l.length * J := by
            intro l; induction l with
            | nil => intro _; simp
            | cons hd tl ih => intro h; simp only [List.flatten_cons, List.length_append, List.length_cons,
                h hd List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; ring
          rw [hgen dftCols hdft_row_len, hdft_len]
        have htrans_len : (matTransposeD (0, 0) r J dftCols.flatten).length = J * r :=
          matTransposeD_length ..
        set slices := chunkExactFast J r (matTransposeD (0, 0) r J dftCols.flatten)
        have hslices_eq : slices = chunkExact J r (matTransposeD (0, 0) r J dftCols.flatten) :=
          chunkExactFast_eq_chunkExact _ htrans_len
        have hslices_len : slices.length = J := by rw [hslices_eq, chunkExact_length]
        have hslices_row_len : ∀ sl ∈ slices, sl.length = r := by
          intro sl hsl; rw [hslices_eq] at hsl
          rcases List.mem_map.mp hsl with ⟨k, hk, rfl⟩
          have hk' := List.mem_range.mp hk
          rw [List.length_take, List.length_drop, htrans_len]
          have h1 : (k + 1) * r ≤ J * r := Nat.mul_le_mul_right r hk'
          have h2 : (k + 1) * r = k * r + r := by ring
          omega
        have hflatD_get : ∀ i < r, ∀ k < J,
            dftCols.flatten.getD (i * J + k) (0, 0) = (dftCols.getD i []).getD k (0, 0) := by
          have hgen : ∀ (l : List (List FxComplex)), (∀ row ∈ l, row.length = J) →
              ∀ i < l.length, ∀ k < J, l.flatten.getD (i * J + k) (0, 0) = (l.getD i []).getD k (0, 0) := by
            intro l; induction l with
            | nil => intro _ i hi; simp at hi
            | cons hd tl ih =>
              intro h i hi k hk
              have hhd := h hd List.mem_cons_self
              cases i with
              | zero =>
                simp only [zero_mul, zero_add, List.flatten_cons, List.getD_cons_zero]
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
              | succ i' =>
                simp only [List.flatten_cons, List.getD_cons_succ]
                have hge : hd.length ≤ (i' + 1) * J + k := by rw [hhd]; nlinarith only [hJ1]
                have hsub : (i' + 1) * J + k - hd.length = i' * J + k := by
                  rw [hhd]; have : (i' + 1) * J = i' * J + J := by ring
                  omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub, ← List.getD_eq_getElem?_getD]
                exact ih (fun row hr => h row (List.mem_cons_of_mem _ hr)) i' (by simp at hi; omega) k hk
          intro i hi k hk; exact hgen dftCols hdft_row_len i (by rw [hdft_len]; exact hi) k hk
        have hslice_get : ∀ k < J, ∀ i < r,
            (slices.getD k []).getD i (0, 0) = (dftCols.getD i []).getD k (0, 0) := by
          intro k hk i hi
          rw [hslices_eq]; unfold chunkExact
          have hget : (((List.range J).map fun k' => ((matTransposeD (0, 0) r J dftCols.flatten).drop (k' * r)).take r).getD k []) =
              ((matTransposeD (0, 0) r J dftCols.flatten).drop (k * r)).take r := by
            simp [List.getD_eq_getElem?_getD, hk]
          rw [hget]
          have h1 : (((matTransposeD (0, 0) r J dftCols.flatten).drop (k * r)).take r).getD i (0, 0) =
              (matTransposeD (0, 0) r J dftCols.flatten).getD (k * r + i) (0, 0) := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]
          rw [h1, matTransposeD_getD (0, 0) r J dftCols.flatten hk hi, hflatD_get i hi k hk]
        refine ⟨htags_pw, htags_lt, hslices_len, hslices_row_len, ?_, ?_⟩
        · intro u hu k hk
          have htag_u_lt : stage1Tag isX W1 Q u < W3 := stage1Tag_lt hW1 hu
          by_cases hmem : stage1Tag isX W1 Q u ∈ tags
          · rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hti⟩
            have hti_get : tags.getD i 0 = stage1Tag isX W1 Q u := by
              simp [List.getD_eq_getElem?_getD, hi, hti]
            have hsl_mem : slices.getD k [] ∈ slices := by
              have hk' : k < slices.length := by rw [hslices_len]; exact hk
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
              exact List.getElem_mem hk'
            have hlk := stage1Lookup_of_getElem htags_pw (hslices_row_len _ hsl_mem).symm hi
            rw [← hti_get, hlk, hslice_get k hk i hi]
            obtain ⟨u', hu', hu'tag, hcu'⟩ := hcol_eq i hi
            have huu' : u' = u := stage1Tag_inj hW1 hQ hu' hu (hu'tag.trans hti_get)
            subst huu'
            have hdft_i : dftCols.getD i [] = bluesteinDFTFixed B ω (natListToFx B J (ccols.getD i [])) := by
              dsimp only [dftCols]
              rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem (by rw [hcc_len]; exact hi), Option.map_some, Option.getD_some,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hcc_len]; exact hi), Option.getD_some]
            rw [hdft_i, hcu']
          · have hlk0 := stage1Lookup_eq_zero_of_not_mem (vals := slices.getD k []) hmem
            rw [hlk0]
            -- Since `tag ∉ tags`, every `k' < P` has `packCoeff = 0`, so `col = replicate P 0`!
            have hcol_zero : (if isWeighted then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u) =
                List.replicate P 0 := by
              refine List.ext_getElem (by split_ifs <;> simp [packWeightedCol, packUnweightedCol]) fun k' hk1 hk2 => ?_
              have hkP : k' < P := by simpa using hk2
              have hzero_k : (if isWeighted then packWeightedCoeff B2 W3 R4 xs u k' else packUnweightedCoeff B2 W3 xs u k') = 0 := by
                have hkv_eq := kvSumForKey_stage1MakeRec_eq (R4 := R4) hW1 hQ hB2 hP isX isWeighted xs hxs_lt hu hkP
                dsimp only [W3, cpW3]
                rw [← hkv_eq, ← kvSumForKey_perm hperm, ← hkv_sum]
                refine kvSumForKey_eq_zero_of_not_mem fun pk hpk heq => hmem ?_
                have hdiv : pk.1 / P = stage1Tag isX W1 Q u := by
                  rw [heq, Nat.mul_comm (stage1Tag isX W1 Q u) P, Nat.mul_add_div hP, Nat.div_eq_of_lt hkP, add_zero]
                rw [← hdiv]; exact htags_cover pk hpk
              split_ifs at hzero_k ⊢ <;> simp [packWeightedCol, packUnweightedCol, hzero_k]
            rw [hcol_zero]
            have hfx_zero : natListToFx B J (List.replicate P 0) = List.replicate J (0, 0) := by
              refine List.ext_getElem (by simp [natListToFx]) fun j hj1 hj2 => ?_
              simp [natListToFx, List.getD_eq_getElem?_getD]
            rw [hfx_zero, bluesteinDFTFixed_replicate_zero B ω J]
            simp [List.getD_eq_getElem?_getD, hk]
        · intro sl hsl z hz
          rcases List.mem_iff_getElem.mp hsl with ⟨k, hk_sl, rfl⟩
          have hk : k < J := by rwa [hslices_len] at hk_sl
          rcases List.mem_iff_getElem.mp hz with ⟨i, hi_sl, rfl⟩
          have hi : i < r := by rwa [hslices_row_len _ (List.getElem_mem hk_sl)] at hi_sl
          have hget : slices[k][i] = (slices.getD k []).getD i (0, 0) := by
            simp [List.getD_eq_getElem?_getD, hk_sl, hi_sl]
          rw [hget, hslice_get k hk i hi]
          have hdft_i : dftCols.getD i [] = bluesteinDFTFixed B ω (natListToFx B J (ccols.getD i [])) := by
            simp [dftCols, List.getD_eq_getElem?_getD, hcc_len, hi]
          rw [hdft_i]
          obtain ⟨u, hu, _, hcu⟩ := hcol_eq i hi
          rw [hcu]
          refine hDFT_norm_le _ (by split_ifs <;> simp [packWeightedCol, packUnweightedCol]) (fun k' hk' => ?_) k hk
          have hv := hxs_A u hu k' hk'
          split_ifs at hv ⊢
          · rwa [packWeightedCol_getD xs u k' hk']
          · rwa [packUnweightedCol_getD xs u k' hk']
      have hX := hhalf true p.1 (hpairs p hp).1 fun u hu k hk => by
        have h := hPrec.hA_col p hp u hu k hk; split_ifs <;> [exact h.1; exact h.2.2.1]
      have hY := hhalf false p.2 (hpairs p hp).2 fun u hu k hk => by
        have h := hPrec.hA_col p hp u hu k hk; split_ifs <;> [exact h.2.1; exact h.2.2.2]
      have hposProd : 1 ≤ (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos _) 2) (pow_pos hJ1 2))
          (pow_pos (Nat.succ_pos _) 2)) Nat.one_le_two_pow
      have hbd1 : 2 * J * (A + 1) * 2 ^ B < M_k := by
        have h1 : 2 * J * (A + 1) ≤ (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 := by
          have ha : 2 ≤ (W3 + 1) ^ 2 := by
            have : 2 ≤ W3 + 1 := by omega
            nlinarith
          have hb : J ≤ J ^ 2 := by nlinarith only [hJ1]
          have hc : A + 1 ≤ (A + 1) ^ 2 := by nlinarith
          exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
        have h2 : 2 * J * (A + 1) * 2 ^ B ≤ (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B :=
          Nat.mul_le_mul_right _ h1
        have h3 : (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B <
            2 ^ 6 * (K + 1) * ((W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) := by
          have : 1 < 2 ^ 6 * (K + 1) := by omega
          exact lt_mul_of_one_lt_left hposProd this
        have h4 : 2 ^ 6 * (K + 1) * ((W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) = M_k := by
          dsimp only [M_k]; ring
        exact lt_of_le_of_lt h2 (h4 ▸ h3)
      have hbd2 : W1 * (2 * J * (A + 1) * 2 ^ B) < M_k := by
        have hW1_W3 : W1 ≤ W3 := Nat.le_mul_of_pos_left W1 hQ
        have h1 : W1 * (2 * J * (A + 1)) ≤ 2 * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 := by
          have ha : W1 ≤ (W3 + 1) ^ 2 := by nlinarith only [hW1_W3]
          have hb : J ≤ J ^ 2 := by nlinarith only [hJ1]
          have hc : A + 1 ≤ (A + 1) ^ 2 := by nlinarith
          calc W1 * (2 * J * (A + 1)) = 2 * (W1 * J * (A + 1)) := by ring
            _ ≤ 2 * ((W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)
            _ = 2 * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 := by ring
        have h2 : W1 * (2 * J * (A + 1) * 2 ^ B) ≤ 2 * ((W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) := by
          calc W1 * (2 * J * (A + 1) * 2 ^ B) = W1 * (2 * J * (A + 1)) * 2 ^ B := by ring
            _ ≤ (2 * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2) * 2 ^ B := Nat.mul_le_mul_right _ h1
            _ = 2 * ((W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) := by ring
        have h3 : 2 * ((W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) <
            2 ^ 6 * (K + 1) * ((W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hposProd
        have h4 : 2 ^ 6 * (K + 1) * ((W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) = M_k := by
          dsimp only [M_k]; ring
        exact lt_of_le_of_lt h2 (h4 ▸ h3)
      exact ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1,
             hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1,
             hX.2.2.2.2.1, hY.2.2.2.2.1,
             fun sl hsl z hz => ⟨lt_of_le_of_lt (hX.2.2.2.2.2 sl hsl z hz).1 hbd1,
                                 lt_of_le_of_lt (hX.2.2.2.2.2 sl hsl z hz).2 hbd1⟩,
             fun sl hsl z hz => ⟨lt_of_le_of_lt (Nat.mul_le_mul_left W1 (hY.2.2.2.2.2 sl hsl z hz).1) hbd2,
                                 lt_of_le_of_lt (Nat.mul_le_mul_left W1 (hY.2.2.2.2.2 sl hsl z hz).2) hbd2⟩⟩
    -- Apply `stage2AccumFn_exact_gen` to `s1`!
    have hs1_props : ∀ sp ∈ s1,
        sp.1.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.1.1, tag < W3) ∧
        sp.1.2.length = J ∧ (∀ sl ∈ sp.1.2, sl.length = sp.1.1.length) ∧
        sp.2.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.2.1, tag < W3) ∧
        sp.2.2.length = J ∧ (∀ sl ∈ sp.2.2, sl.length = sp.2.1.length) ∧
        (∀ sl ∈ sp.1.2, ∀ z ∈ sl, z.1.natAbs < M_k ∧ z.2.natAbs < M_k) ∧
        (∀ sl ∈ sp.2.2, ∀ z ∈ sl, W1 * z.1.natAbs < M_k ∧ W1 * z.2.natAbs < M_k) := by
      intro sp hsp
      rcases List.mem_map.mp hsp with ⟨p, hp, rfl⟩
      have hp' := hS1_pair p hp
      exact ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, hp'.2.2.2.2.1, hp'.2.2.2.2.2.1,
             hp'.2.2.2.2.2.2.1, hp'.2.2.2.2.2.2.2.1, hp'.2.2.2.2.2.2.2.2.2.2.1, hp'.2.2.2.2.2.2.2.2.2.2.2⟩
    have hS2 := stage2AccumFn_exact_gen cp t M_k s1 hW1 hQ hM_pos hM_le hs1_props hB3_Q
    set Zmat := stage2AccumFn (cp, t) s1
    -- Show `Zmat` entries equal `stage2AccumCoeff` of `pairDFTs` from `cols`!
    let pairDFTs : List ((ℕ → List FxComplex) × (ℕ → List FxComplex)) :=
      cols.map fun c =>
        (fun u => bluesteinDFTFixed B ω (natListToFx B J (c.1 u)),
         fun v => bluesteinDFTFixed B ω (natListToFx B J (c.2 v)))
    have hZ_eq : ∀ k < J, ∀ r < 2 * Q,
        (Zmat.getD k []).getD r (0, 0) =
          stage2AccumCoeff B W1 Q B1 R2 P_f2 t
            (pairDFTs.map fun pd => (fun u => (pd.1 u).getD k (0, 0), fun v => (pd.2 v).getD k (0, 0))) r := by
      intro k hk r hr
      rw [hS2.2.2 k hk r hr]
      -- Both `stage2AccumCoeff` arguments are length-`K` lists of `(F_k, G_k)` agreeing on `u, v < W3`!
      have hcongr_pair : ∀ (l1 l2 : List ((ℕ → FxComplex) × (ℕ → FxComplex))),
          l1.length = l2.length →
          (∀ i < l1.length, ∀ u < W3,
            (l1.getD i (fun _ => (0, 0), fun _ => (0, 0))).1 u = (l2.getD i (fun _ => (0, 0), fun _ => (0, 0))).1 u ∧
            (l1.getD i (fun _ => (0, 0), fun _ => (0, 0))).2 u = (l2.getD i (fun _ => (0, 0), fun _ => (0, 0))).2 u) →
          stage2AccumCoeff B W1 Q B1 R2 P_f2 t l1 r = stage2AccumCoeff B W1 Q B1 R2 P_f2 t l2 r := by
        intro l1 l2 hlen hfg
        unfold stage2AccumCoeff
        congr 1
        have hflat_eq : ∀ (a b : List ((ℕ → FxComplex) × (ℕ → FxComplex))),
            a.length = b.length →
            (∀ i < a.length, ∀ u < W3,
              (a.getD i (fun _ => (0, 0), fun _ => (0, 0))).1 u = (b.getD i (fun _ => (0, 0), fun _ => (0, 0))).1 u ∧
              (a.getD i (fun _ => (0, 0), fun _ => (0, 0))).2 u = (b.getD i (fun _ => (0, 0), fun _ => (0, 0))).2 u) →
            (a.flatMap fun fg => (List.range W1).flatMap fun α => (List.range 2).map fun η =>
              (polyMulFxScaledShift B Q η (stage2BuildU W1 Q fg.1 α) (stage2BuildV W1 Q B1 R2 P_f2 t fg.2 α η)).getD r (0, 0)) =
            (b.flatMap fun fg => (List.range W1).flatMap fun α => (List.range 2).map fun η =>
              (polyMulFxScaledShift B Q η (stage2BuildU W1 Q fg.1 α) (stage2BuildV W1 Q B1 R2 P_f2 t fg.2 α η)).getD r (0, 0)) := by
          intro a; induction a with
          | nil => intro b hb _; cases b <;> simp at hb ⊢
          | cons x xs ih =>
            intro b hb hfg'; cases b with
            | nil => simp at hb
            | cons y ys =>
              simp only [List.flatMap_cons]
              congr 1
              · refine List.flatMap_congr fun α hα => List.map_congr_left fun η _ => ?_
                have hα' : α < W1 := List.mem_range.mp hα
                have hU_eq : stage2BuildU W1 Q x.1 α = stage2BuildU W1 Q y.1 α := by
                  unfold stage2BuildU; refine List.map_congr_left fun i hi => ?_
                  have hi' : i < Q := List.mem_range.mp hi
                  have hlt : i * W1 + α < W3 := by
                    have h1 : (i + 1) * W1 ≤ Q * W1 := Nat.mul_le_mul_right W1 hi'
                    have h2 : (i + 1) * W1 = i * W1 + W1 := by ring
                    change i * W1 + α < Q * W1; omega
                  exact (hfg' 0 (by simp) _ hlt).1
                have hV_eq : stage2BuildV W1 Q B1 R2 P_f2 t x.2 α η = stage2BuildV W1 Q B1 R2 P_f2 t y.2 α η := by
                  unfold stage2BuildV; refine List.map_congr_left fun j hj => ?_
                  have hj' : j < Q := List.mem_range.mp hj
                  have hfc : ∀ (s : Finset ℕ) (f1 f2 : ℕ → FxComplex), (∀ z ∈ s, f1 z = f2 z) →
                      s.fold fxAdd (0, 0) f1 = s.fold fxAdd (0, 0) f2 := by
                    intro s f1 f2 h; classical
                    induction s using Finset.induction_on with
                    | empty => simp
                    | insert a s ha ihs =>
                      rw [Finset.fold_insert ha, Finset.fold_insert ha, h a (Finset.mem_insert_self ..),
                          ihs (fun z hz => h z (Finset.mem_insert_of_mem hz))]
                  refine hfc _ _ _ fun β hβ => ?_
                  have hβ' : β < W1 := Finset.mem_range.mp hβ
                  have hlt : j * W1 + β < W3 := by
                    have h1 : (j + 1) * W1 ≤ Q * W1 := Nat.mul_le_mul_right W1 hj'
                    have h2 : (j + 1) * W1 = j * W1 + W1 := by ring
                    change j * W1 + β < Q * W1; omega
                  have h2 := (hfg' 0 (by simp) _ hlt).2
                  simp only [List.getD_cons_zero] at h2
                  rw [h2]
                rw [hU_eq, hV_eq]
              · exact ih ys (by simpa using hb) (fun i hi u hu => hfg' (i + 1) (by simp; omega) u hu)
        exact hflat_eq l1 l2 hlen hfg
      refine hcongr_pair _ _ (by simp [s1, multiStage1Fn, pairDFTs, cols]) fun idx hidx u hu => ?_
      have hidx' : idx < pairs.length := by simpa [s1, multiStage1Fn] using hidx
      have hmem_p : pairs[idx] ∈ pairs := List.getElem_mem hidx'
      have hsp := hS1_pair pairs[idx] hmem_p
      simp only [s1, multiStage1Fn, pairDFTs, cols, List.map_map, Function.comp_def,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx',
        Option.map_some, Option.getD_some]
      constructor
      · have h1 := hsp.2.2.2.2.2.2.2.2.1 u hu k hk
        dsimp only [W1, Q, B, J, B2, W3, R4, P] at h1 ⊢
        rw [List.getD_eq_getElem?_getD] at h1
        rw [h1]; split_ifs <;> rfl
      · have h2 := hsp.2.2.2.2.2.2.2.2.2.1 u hu k hk
        dsimp only [W1, Q, B, J, B2, W3, R4, P] at h2 ⊢
        rw [List.getD_eq_getElem?_getD] at h2
        rw [h2]; split_ifs <;> rfl
    -- Bound `Zmat` entries to verify `bluesteinIDFTFn = bluesteinIDFTFixed` on every row `r < 2 * Q`!
    have hZ_natAbs : ∀ k < J, ∀ r < 2 * Q,
        ((Zmat.getD k []).getD r (0, 0)).1.natAbs ≤ 8 * (K + 1) * W3 ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B ∧
        ((Zmat.getD k []).getD r (0, 0)).2.natAbs ≤ 8 * (K + 1) * W3 ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B := by
      intro k hk r hr
      rw [hZ_eq k hk r hr]
      -- Direct integer bound on `stage2AccumCoeff` from `hDFT_norm_le`!
      set M_d := 2 * J * (A + 1) * 2 ^ B
      have hsum_abs : ∀ (xs : List FxComplex) (M0 : ℕ),
          (∀ z ∈ xs, z.1.natAbs ≤ M0 ∧ z.2.natAbs ≤ M0) →
          (fxSumList xs).1.natAbs ≤ xs.length * M0 ∧ (fxSumList xs).2.natAbs ≤ xs.length * M0 := by
        intro xs M0 hxs
        have hgen : ∀ (l : List FxComplex) (acc : FxComplex),
            (∀ z ∈ l, z.1.natAbs ≤ M0 ∧ z.2.natAbs ≤ M0) →
            (l.foldl fxAdd acc).1.natAbs ≤ acc.1.natAbs + l.length * M0 ∧
            (l.foldl fxAdd acc).2.natAbs ≤ acc.2.natAbs + l.length * M0 := by
          intro l; induction l with
          | nil => intro acc _; simp
          | cons x rest ih =>
            intro acc hl
            have hx := hl x (List.mem_cons_self ..)
            have hrec := ih (fxAdd acc x) (fun z hz => hl z (List.mem_cons_of_mem x hz))
            have ha1 : (fxAdd acc x).1.natAbs ≤ acc.1.natAbs + M0 :=
              le_trans (Int.natAbs_add_le acc.1 x.1) (Nat.add_le_add_left hx.1 _)
            have ha2 : (fxAdd acc x).2.natAbs ≤ acc.2.natAbs + M0 :=
              le_trans (Int.natAbs_add_le acc.2 x.2) (Nat.add_le_add_left hx.2 _)
            simp only [List.foldl_cons, List.length_cons]
            have hm : (rest.length + 1) * M0 = M0 + rest.length * M0 := by ring
            omega
        simpa [fxSumList] using hgen xs (0, 0) hxs
      -- Each term in `stage2AccumCoeff` is `polyMulFxScaledShift` of `U` (entries `≤ M_d`) and `V` (entries `≤ W1 * M_d`),
      -- so each coefficient has `natAbs ≤ Q * (2 * M_d * (W1 * M_d)) / 2^B`!
      -- Wait: `polyMulFxCoeff` sums `Q` terms of `2 * M_d * (W1 * M_d) = 2 * W1 * M_d^2`, divided by `2^B`:
      -- `Q * 2 * W1 * (2 * J * (A + 1))^2 * 2^B = 8 * W3 * J^2 * (A + 1)^2 * 2^B`!
      -- Summing over `2 * W1` terms in `(α, η)` and `K` pairs gives `K * 2 * W1 * 8 * W3 * ...` — wait!
      -- Better: use `stage2AccumCoeff_error_le` (ALREADY PROVEN in `ConvolutionMathematics.lean`) which bounds
      -- `‖toComplex B (Z r k)‖ ≤ K * W3^2 * (J * A)^2 + E_z ≤ 2 * (K + 1) * W3^2 * J^2 * (A + 1)^2`!!
      -- THAT SAVES AN EXTRA FACTOR OF `W1` AND IS 10 LINES!
      set S : ℝ := (2 : ℝ) ^ B
      have hS_pos : 0 < S := by positivity
      set ε : ℝ := 49 / S
      set E_ch : ℝ := 10 * (J : ℝ) ^ 2 * (2 * ε + 2 / S)
      have hE_eq : E_ch = 1000 * (J : ℝ) ^ 2 / S := by dsimp only [E_ch, ε]; ring
      have hPrec_r : (33554432 : ℝ) * ((K : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) *
          (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 ≤ S := by
        have hnat : ((2 ^ 25 * (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 : ℕ) : ℝ) ≤
            ((2 ^ B : ℕ) : ℝ) := by exact_mod_cast hPrec.hPrecB
        push_cast at hnat; simpa [K, W3, J, S] using hnat
      have hE_small : 10 * (J : ℝ) * E_ch ≤ 1 / (8 * ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1)) := by
        rw [hE_eq]
        have hrew : 10 * (J : ℝ) * (1000 * (J : ℝ) ^ 2 / S) = 10000 * (J : ℝ) ^ 3 / S := by ring
        rw [hrew, div_le_div_iff₀ hS_pos (by positivity)]
        have h1 : (1 : ℝ) ≤ ((K : ℝ) + 1) * ((W3 : ℝ) + 1) * (J : ℝ) * ((A : ℝ) + 1) ^ 2 := by
          have ha : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
          have hb : (1 : ℝ) ≤ (W3 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) W3]
          have hc : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
          have hd : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) A])
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc) hd
        have h2 : 80000 * ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1) * (J : ℝ) ^ 3 ≤ S := by
          have hpos : (0 : ℝ) ≤ ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1) * (J : ℝ) ^ 3 := by positivity
          have hmul := mul_le_mul_of_nonneg_left h1 hpos
          have hrew2 : ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1) * (J : ℝ) ^ 3 *
              (((K : ℝ) + 1) * ((W3 : ℝ) + 1) * (J : ℝ) * ((A : ℝ) + 1) ^ 2) =
              ((K : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by ring
          nlinarith only [hPrec_r, hmul, hrew2, hpos]
        linarith only [h2]
      have hE1 : E_ch ≤ 1 := by
        have h1 : 1 / (8 * ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        have hEnn : 0 ≤ E_ch := by rw [hE_eq]; positivity
        nlinarith only [hE_small, h1, hJ1r, hEnn]
      -- Exact complex DFT of `cols`
      let aC : ℕ → ℕ → ℕ → ℂ := fun q u j =>
        let xs := (cols.getD q (fun _ => [], fun _ => [])).1 u
        if j < xs.length then ((xs.getD j 0 : ℕ) : ℂ) else 0
      let bC : ℕ → ℕ → ℕ → ℂ := fun q v j =>
        let ys := (cols.getD q (fun _ => [], fun _ => [])).2 v
        if j < ys.length then ((ys.getD j 0 : ℕ) : ℂ) else 0
      let pExact := (List.range K).map fun q => (fun u => dft J (aC q u) k, fun v => dft J (bC q v) k)
      set M_d_r : ℝ := (J : ℝ) * (A : ℝ)
      set E_d_r : ℝ := 10 * (J : ℝ) * ((A : ℝ) + 1) * E_ch
      have hEd_le : E_d_r ≤ M_d_r + 1 := by
        have h1 : 10 * (J : ℝ) * E_ch ≤ 1 := le_trans hE_small (by rw [div_le_one (by positivity)]; nlinarith)
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        have hAnn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
        nlinarith only [h1, hJ1r, hAnn]
      have hstep := stage2AccumCoeff_error_le (B := B) (W1 := W1) (Q := Q) (B1 := B1) (R2 := R2)
        (P_f2 := P_f2) (t := t) hW1 hQ
        (pairDFTs.map fun pd => (fun u => (pd.1 u).getD k (0, 0), fun v => (pd.2 v).getD k (0, 0)))
        pExact (by simp [pairDFTs, cols, pExact, K]) (by positivity) (by dsimp only [E_d_r]; rw [hE_eq]; positivity) hEd_le
        (fun q hq u hu => by
          have hqK : q < pairs.length := by simpa [pairDFTs, cols] using hq
          have hp_mem : pairs[q] ∈ pairs := List.getElem_mem hqK
          have hω_err : ‖toComplex B ω - omega J‖ ≤ ε := norm_toComplex_halfAngleFixed_sub_omega hB hs
          have hcol_q : ∀ (isFst : Bool),
              let col := if isFst then (cols.getD q (fun _ => [], fun _ => [])).1 u
                         else (cols.getD q (fun _ => [], fun _ => [])).2 u
              col.length = P ∧ ∀ j < P, col.getD j 0 ≤ A := by
            intro isFst
            simp only [cols, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hqK,
              Option.map_some, Option.getD_some]
            have hA := hPrec.hA_col pairs[q] hp_mem u hu
            cases isFst <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
              refine ⟨by simp [packWeightedCol, packUnweightedCol], fun j hj => ?_⟩
            · dsimp only [B2, W3, R4] at hA ⊢; rw [← List.getD_eq_getElem?_getD, packWeightedCol_getD _ _ _ hj]; exact (hA j hj).2.1
            · dsimp only [B2, W3, R4] at hA ⊢; rw [← List.getD_eq_getElem?_getD, packUnweightedCol_getD _ _ _ hj]; exact (hA j hj).2.2.2
            · dsimp only [B2, W3, R4] at hA ⊢; rw [← List.getD_eq_getElem?_getD, packWeightedCol_getD _ _ _ hj]; exact (hA j hj).1
            · dsimp only [B2, W3, R4] at hA ⊢; rw [← List.getD_eq_getElem?_getD, packUnweightedCol_getD _ _ _ hj]; exact (hA j hj).2.2.1
          have hna : ∀ j < J, ‖toComplex B ((natListToFx B J ((cols.getD q (fun _ => [], fun _ => [])).1 u)).getD j (0, 0))‖ ≤ (A : ℝ) := by
            intro j hj; rw [toComplex_natListToFx B J _ hj, Complex.norm_natCast]
            have hc := hcol_q true; simp only [↓reduceIte] at hc
            by_cases hjp : j < P
            · exact_mod_cast hc.2 j hjp
            · have : ((cols.getD q (fun _ => [], fun _ => [])).1 u).getD j 0 = 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hc.1]; omega)]; rfl
              rw [this]; simp
          have hnb : ∀ j < J, ‖toComplex B ((natListToFx B J ((cols.getD q (fun _ => [], fun _ => [])).2 u)).getD j (0, 0))‖ ≤ (A : ℝ) := by
            intro j hj; rw [toComplex_natListToFx B J _ hj, Complex.norm_natCast]
            have hc := hcol_q false; simp only [Bool.false_eq_true, ↓reduceIte] at hc
            by_cases hjp : j < P
            · exact_mod_cast hc.2 j hjp
            · have : ((cols.getD q (fun _ => [], fun _ => [])).2 u).getD j 0 = 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hc.1]; omega)]; rfl
              rw [this]; simp
          have heq1 : (pairDFTs.map fun pd => (fun u => (pd.1 u).getD k (0, 0), fun v => (pd.2 v).getD k (0, 0))).getD q
              (fun _ => (0, 0), fun _ => (0, 0)) =
              (fun u => (bluesteinDFTFixed B ω (natListToFx B J ((cols.getD q (fun _ => [], fun _ => [])).1 u))).getD k (0, 0),
               fun v => (bluesteinDFTFixed B ω (natListToFx B J ((cols.getD q (fun _ => [], fun _ => [])).2 v))).getD k (0, 0)) := by
            simp [pairDFTs, List.getD_eq_getElem?_getD, cols, hqK]
          have heq2 : pExact.getD q (fun _ => 0, fun _ => 0) = (fun u => dft J (aC q u) k, fun v => dft J (bC q v) k) := by
            dsimp only [pExact, K]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hqK, Option.map_some, Option.getD_some]
          rw [heq1, heq2]; dsimp only
          refine ⟨?_, ?_, ?_, ?_⟩
          · have herr := bluesteinDFTFixed_error_le (by positivity : 0 < J) (norm_omega J) (omega_ne_zero J)
              (by positivity) hω_err hE1 (natListToFx B J ((cols.getD q (fun _ => [], fun _ => [])).1 u))
              (by simp [natListToFx]) (Nat.cast_nonneg A) hna hk
            have hs1 : (∑ j ∈ Finset.range J, toComplex B ((natListToFx B J ((cols.getD q (fun _ => [], fun _ => [])).1 u)).getD j (0, 0)) * (omega J) ^ (j * k)) =
                dft J (aC q u) k := by
              unfold dft; refine Finset.sum_congr rfl fun j hj => ?_
              have hj' := Finset.mem_range.mp hj
              rw [toComplex_natListToFx B J _ hj']; dsimp only [aC]
              by_cases hjl : j < ((cols.getD q (fun _ => [], fun _ => [])).1 u).length
              · simp only [hjl, ↓reduceIte]
              · have hz : ((cols.getD q (fun _ => [], fun _ => [])).1 u).getD j 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                simp only [hjl, ↓reduceIte, hz]; simp
            rwa [hs1] at herr
          · have herr := bluesteinDFTFixed_error_le (by positivity : 0 < J) (norm_omega J) (omega_ne_zero J)
              (by positivity) hω_err hE1 (natListToFx B J ((cols.getD q (fun _ => [], fun _ => [])).2 u))
              (by simp [natListToFx]) (Nat.cast_nonneg A) hnb hk
            have hs2 : (∑ j ∈ Finset.range J, toComplex B ((natListToFx B J ((cols.getD q (fun _ => [], fun _ => [])).2 u)).getD j (0, 0)) * (omega J) ^ (j * k)) =
                dft J (bC q u) k := by
              unfold dft; refine Finset.sum_congr rfl fun j hj => ?_
              have hj' := Finset.mem_range.mp hj
              rw [toComplex_natListToFx B J _ hj']; dsimp only [bC]
              by_cases hjl : j < ((cols.getD q (fun _ => [], fun _ => [])).2 u).length
              · simp only [hjl, ↓reduceIte]
              · have hz : ((cols.getD q (fun _ => [], fun _ => [])).2 u).getD j 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                simp only [hjl, ↓reduceIte, hz]; simp
            rwa [hs2] at herr
          · unfold dft; refine le_trans (norm_sum_le _ _) ?_
            calc ∑ j ∈ Finset.range J, _ ≤ ∑ _j ∈ Finset.range J, (A : ℝ) := Finset.sum_le_sum fun j _ => by
                  rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; dsimp only [aC]
                  split_ifs with hjl
                  · rw [Complex.norm_natCast]
                    have hc := hcol_q true; simp only [↓reduceIte] at hc
                    exact_mod_cast hc.2 j (by rw [← hc.1]; exact hjl)
                  · simp
              _ = M_d_r := by dsimp only [M_d_r]; simp [Finset.sum_const, nsmul_eq_mul]
          · unfold dft; refine le_trans (norm_sum_le _ _) ?_
            calc ∑ j ∈ Finset.range J, _ ≤ ∑ _j ∈ Finset.range J, (A : ℝ) := Finset.sum_le_sum fun j _ => by
                  rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]; dsimp only [bC]
                  split_ifs with hjl
                  · rw [Complex.norm_natCast]
                    have hc := hcol_q false; simp only [Bool.false_eq_true, ↓reduceIte] at hc
                    exact_mod_cast hc.2 j (by rw [← hc.1]; exact hjl)
                  · simp
              _ = M_d_r := by dsimp only [M_d_r]; simp [Finset.sum_const, nsmul_eq_mul]) hr
      have hExact_norm : ‖∑ q ∈ Finset.range K,
          ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
            if (u + v) / W1 = r then
              (pExact.getD q (fun _ => 0, fun _ => 0)).1 u * (pExact.getD q (fun _ => 0, fun _ => 0)).2 v *
                (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
            else 0‖ ≤ (K : ℝ) * (W3 : ℝ) ^ 2 * M_d_r ^ 2 := by
        have hbd_ex : ∀ q < K, ∀ u < W3,
            ‖(pExact.getD q (fun _ => 0, fun _ => 0)).1 u‖ ≤ M_d_r ∧
            ‖(pExact.getD q (fun _ => 0, fun _ => 0)).2 u‖ ≤ M_d_r := by
          intro q hq u hu
          have heq : pExact.getD q (fun _ => 0, fun _ => 0) = (fun u => dft J (aC q u) k, fun v => dft J (bC q v) k) := by
            simp [pExact, List.getD_eq_getElem?_getD, hq]
          rw [heq]; dsimp only
          have hA := hPrec.hA_col pairs[q] (List.getElem_mem hq) u hu
          constructor <;> (
            unfold dft
            refine le_trans (norm_sum_le _ _) ?_
            calc ∑ j ∈ Finset.range J, _
                ≤ ∑ _j ∈ Finset.range J, (A : ℝ) := Finset.sum_le_sum fun j hj => ?_
              _ = M_d_r := by dsimp only [M_d_r]; simp [Finset.sum_const, nsmul_eq_mul])
          · rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]
            dsimp only [aC]; split_ifs with hjl
            · rw [Complex.norm_natCast]
              simp only [cols, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq,
                Option.map_some, Option.getD_some] at hjl ⊢
              split_ifs at hjl ⊢
              · dsimp only [B2, W3, R4] at hA ⊢
                rw [← List.getD_eq_getElem?_getD, packWeightedCol_getD _ _ _ (by simpa [packWeightedCol] using hjl)]
                exact_mod_cast (hA j (by simpa [packWeightedCol] using hjl)).1
              · dsimp only [B2, W3, R4] at hA ⊢
                rw [← List.getD_eq_getElem?_getD, packUnweightedCol_getD _ _ _ (by simpa [packUnweightedCol] using hjl)]
                exact_mod_cast (hA j (by simpa [packUnweightedCol] using hjl)).2.2.1
            · simp
          · rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]
            dsimp only [bC]; split_ifs with hjl
            · rw [Complex.norm_natCast]
              simp only [cols, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq,
                Option.map_some, Option.getD_some] at hjl ⊢
              split_ifs at hjl ⊢
              · dsimp only [B2, W3, R4] at hA ⊢
                rw [← List.getD_eq_getElem?_getD, packWeightedCol_getD _ _ _ (by simpa [packWeightedCol] using hjl)]
                exact_mod_cast (hA j (by simpa [packWeightedCol] using hjl)).2.1
              · dsimp only [B2, W3, R4] at hA ⊢
                rw [← List.getD_eq_getElem?_getD, packUnweightedCol_getD _ _ _ (by simpa [packUnweightedCol] using hjl)]
                exact_mod_cast (hA j (by simpa [packUnweightedCol] using hjl)).2.2.2
            · simp
        have hsum_rng : ∀ (N : ℕ) (f : ℕ → ℂ) (M0 : ℝ),
            (∀ i < N, ‖f i‖ ≤ M0) → ‖∑ i ∈ Finset.range N, f i‖ ≤ (N : ℝ) * M0 := by
          intro N f M0 hf
          refine le_trans (norm_sum_le _ _) ?_
          calc ∑ i ∈ Finset.range N, ‖f i‖ ≤ ∑ _i ∈ Finset.range N, M0 :=
                Finset.sum_le_sum fun i hi => hf i (Finset.mem_range.mp hi)
            _ = (N : ℝ) * M0 := by simp [Finset.sum_const, nsmul_eq_mul]
        calc _ ≤ (K : ℝ) * ((W3 : ℝ) * ((W3 : ℝ) * M_d_r ^ 2)) := by
              refine hsum_rng K _ _ fun q hq => hsum_rng W3 _ _ fun u hu => hsum_rng W3 _ _ fun v hv => ?_
              by_cases h1 : (u + v) / W1 = r
              · simp only [h1, ↓reduceIte]
                by_cases h2 : channelPhi B1 R2 P_f2 t ((u + v) % W1) = true
                · simp only [h2, ↓reduceIte, mul_one, norm_mul]
                  calc _ ≤ M_d_r * M_d_r := mul_le_mul (hbd_ex q hq u hu).1 (hbd_ex q hq v hv).2 (norm_nonneg _) (by positivity)
                    _ = M_d_r ^ 2 := (sq M_d_r).symm
                · simp [h2]; exact sq_nonneg M_d_r
              · simp [h1]; exact sq_nonneg M_d_r
          _ = (K : ℝ) * (W3 : ℝ) ^ 2 * M_d_r ^ 2 := by ring
      have hEz_le : (K : ℝ) * (8 * (W3 : ℝ) * (W1 : ℝ) * (M_d_r + 1) * E_d_r + 4 * (W1 : ℝ) / S) ≤
          2 * ((K : ℝ) + 1) * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
        have h1 : 8 * (W3 : ℝ) * (W1 : ℝ) * E_d_r ≤ (A : ℝ) + 1 := by
          have ha : 0 ≤ 8 * ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1) * ((A : ℝ) + 1) := by positivity
          have hb := mul_le_mul_of_nonneg_left hE_small ha
          have hne : 8 * ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1) ≠ 0 := by positivity
          have hc : 8 * ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1) * ((A : ℝ) + 1) *
              (1 / (8 * ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1))) = (A : ℝ) + 1 := by field_simp [hne]
          have hd : 8 * (W3 : ℝ) * (W1 : ℝ) ≤ 8 * ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1) := by
            have hW3nn : (0 : ℝ) ≤ (W3 : ℝ) := Nat.cast_nonneg W3
            have hW1nn : (0 : ℝ) ≤ (W1 : ℝ) := Nat.cast_nonneg W1
            nlinarith only [hW3nn, hW1nn]
          have he : 8 * (W3 : ℝ) * (W1 : ℝ) * E_d_r ≤
              8 * ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1) * ((A : ℝ) + 1) * (10 * (J : ℝ) * E_ch) := by
            have hE_nn : 0 ≤ 10 * (J : ℝ) * E_ch := by rw [hE_eq]; positivity
            have hA_nn : 0 ≤ (A : ℝ) + 1 := by positivity
            calc 8 * (W3 : ℝ) * (W1 : ℝ) * E_d_r
                = (8 * (W3 : ℝ) * (W1 : ℝ)) * ((A : ℝ) + 1) * (10 * (J : ℝ) * E_ch) := by dsimp only [E_d_r]; ring
              _ ≤ (8 * ((W3 : ℝ) + 1) * ((W1 : ℝ) + 1)) * ((A : ℝ) + 1) * (10 * (J : ℝ) * E_ch) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hA_nn) hE_nn
          linarith only [hb, hc, he]
        have h2 : 4 * (W1 : ℝ) / S ≤ 1 := by
          rw [div_le_one hS_pos]
          have h1ge : (1 : ℝ) ≤ ((K : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
            have ha : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
            have hb : (1 : ℝ) ≤ ((W3 : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) W3])
            have hc : (1 : ℝ) ≤ (J : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hJ1)
            have hd : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) A])
            exact one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc) hd
          have hW1_le : 4 * (W1 : ℝ) ≤ 33554432 * ((W1 : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) W1]
          have hmul := mul_le_mul_of_nonneg_left h1ge (by positivity : (0 : ℝ) ≤ 33554432 * ((W1 : ℝ) + 1))
          have hrew : 33554432 * ((W1 : ℝ) + 1) * (((K : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) =
              33554432 * ((K : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by ring
          linarith only [hW1_le, hmul, hrew, hPrec_r]
        have hM1 : M_d_r + 1 ≤ (J : ℝ) * ((A : ℝ) + 1) := by
          have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
          dsimp only [M_d_r]; linarith only [hJ1r]
        have hprod : 8 * (W3 : ℝ) * (W1 : ℝ) * (M_d_r + 1) * E_d_r ≤ (J : ℝ) * ((A : ℝ) + 1) ^ 2 := by
          have h1' := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ M_d_r + 1)
          have h2' := mul_le_mul_of_nonneg_left hM1 (by positivity : 0 ≤ (A : ℝ) + 1)
          have hr1 : 8 * (W3 : ℝ) * (W1 : ℝ) * E_d_r * (M_d_r + 1) = 8 * (W3 : ℝ) * (W1 : ℝ) * (M_d_r + 1) * E_d_r := by ring
          have hr2 : ((A : ℝ) + 1) * ((J : ℝ) * ((A : ℝ) + 1)) = (J : ℝ) * ((A : ℝ) + 1) ^ 2 := by ring
          linarith only [h1', h2', hr1, hr2]
        have hW31 : (1 : ℝ) ≤ (W3 : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hW3_pos)
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        have hJ2 : (J : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith only [hJ1r]
        have hJ21 : (1 : ℝ) ≤ (J : ℝ) ^ 2 := le_trans hJ1r hJ2
        have hA2 : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) A])
        have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hbig : (J : ℝ) * ((A : ℝ) + 1) ^ 2 + 1 ≤ 2 * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
          have hWJ : (J : ℝ) ≤ (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 := by
            have := mul_le_mul hW31 hJ2 (by positivity) (by positivity)
            linarith only [this]
          have ha : (J : ℝ) * ((A : ℝ) + 1) ^ 2 ≤ (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right hWJ (by positivity)
          have hb : (1 : ℝ) ≤ (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hW31 hJ21) hA2
          linarith only [ha, hb]
        have hsum_bd : 8 * (W3 : ℝ) * (W1 : ℝ) * (M_d_r + 1) * E_d_r + 4 * (W1 : ℝ) / S ≤
            2 * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by linarith only [hprod, h2, hbig]
        have hmul := mul_le_mul_of_nonneg_left hsum_bd hKnn
        have hnn : 0 ≤ 2 * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by positivity
        have hrew : (K : ℝ) * (2 * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2) +
            2 * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 =
            2 * ((K : ℝ) + 1) * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by ring
        linarith only [hmul, hnn, hrew]
      have htot_Z : ‖toComplex B (stage2AccumCoeff B W1 Q B1 R2 P_f2 t
          (pairDFTs.map fun pd => (fun u => (pd.1 u).getD k (0, 0), fun v => (pd.2 v).getD k (0, 0))) r)‖ ≤
          8 * ((K : ℝ) + 1) * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
        have h1 := norm_sub_norm_le
          (toComplex B (stage2AccumCoeff B W1 Q B1 R2 P_f2 t
            (pairDFTs.map fun pd => (fun u => (pd.1 u).getD k (0, 0), fun v => (pd.2 v).getD k (0, 0))) r))
          (∑ q ∈ Finset.range K, ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
            if (u + v) / W1 = r then
              (pExact.getD q (fun _ => 0, fun _ => 0)).1 u * (pExact.getD q (fun _ => 0, fun _ => 0)).2 v *
                (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
            else 0)
        dsimp only at hstep
        have hlen_p : pExact.length = K := by simp [pExact]
        rw [hlen_p] at hstep
        have hstep' : ‖toComplex B (stage2AccumCoeff B W1 Q B1 R2 P_f2 t
              (pairDFTs.map fun pd => (fun u => (pd.1 u).getD k (0, 0), fun v => (pd.2 v).getD k (0, 0))) r) -
            ∑ q ∈ Finset.range K, ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
              if (u + v) / W1 = r then
                (pExact.getD q (fun _ => 0, fun _ => 0)).1 u * (pExact.getD q (fun _ => 0, fun _ => 0)).2 v *
                  (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
              else 0‖ ≤
            (K : ℝ) * (8 * (W3 : ℝ) * (W1 : ℝ) * (M_d_r + 1) * E_d_r + 4 * (W1 : ℝ) / S) := by
          have hW3eq : (Q * W1 : ℕ) = W3 := rfl
          have hW3r : ((Q : ℝ) * (W1 : ℝ)) = (W3 : ℝ) := by exact_mod_cast hW3eq
          have h1eq : (8 * ((Q : ℝ) * (W1 : ℝ)) * (W1 : ℝ) * (M_d_r + 1) * E_d_r + 4 * (W1 : ℝ) / (2 : ℝ) ^ B) =
              (8 * (W3 : ℝ) * (W1 : ℝ) * (M_d_r + 1) * E_d_r + 4 * (W1 : ℝ) / S) := by rw [hW3r]
          rw [h1eq] at hstep
          exact hstep
        have hM_le : (K : ℝ) * (W3 : ℝ) ^ 2 * M_d_r ^ 2 ≤
            ((K : ℝ) + 1) * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
          have hMsq : M_d_r ^ 2 ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
            have hAnn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
            have hJnn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
            dsimp only [M_d_r]; nlinarith only [hAnn, hJnn]
          have hKW : 0 ≤ (K : ℝ) * (W3 : ℝ) ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hMsq hKW
          have hnn : 0 ≤ (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by positivity
          have hrew : (K : ℝ) * (W3 : ℝ) ^ 2 * ((J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2) +
              (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 =
              ((K : ℝ) + 1) * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by ring
          linarith only [hmul, hnn, hrew]
        have hXnn : 0 ≤ ((K : ℝ) + 1) * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by positivity
        linarith only [h1, hstep', hExact_norm, hEz_le, hM_le, hXnn]
      obtain ⟨c1, c2⟩ := fxComplex_natAbs_le_of_norm_toComplex htot_Z
      have hcast : (8 * ((K : ℝ) + 1) * (W3 : ℝ) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2) * (2 : ℝ) ^ B =
          ((8 * (K + 1) * W3 ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at c1 c2
      exact ⟨by exact_mod_cast c1, by exact_mod_cast c2⟩
    -- Apply `stage3Fn_spec` using `bluesteinIDFTFn_exact_gen`!
    have hIDFT_ex : ∀ r < 2 * Q,
        let col := (List.range J).map fun k => (Zmat.getD k []).getD r (0, 0)
        bluesteinIDFTFn (B, (B3, (s, (ω, col)))) = bluesteinIDFTFixed B s ω col := by
      intro r hr col
      refine bluesteinIDFTFn_exact_gen B B3 s M_k ω col ?_ ?_ hM_le ?_
      · intro j hj
        have hlen_c : col.length = J := by simp [col]
        rw [hlen_c] at hj
        have hget : col.getD j (0, 0) = (Zmat.getD j []).getD r (0, 0) := by
          simp [col, List.getD_eq_getElem?_getD, hj]
        rw [hget]
        have hz := hZ_natAbs j hj r hr
        have hch := hChC j (by dsimp only [J, cpJ] at hj; omega)
        have hconj1 : (fxConj (chirpFixed B (fxConj ω) j)).1.natAbs ≤ 2 ^ (B + 2) := by
          dsimp only [fxConj, chirpFixed]; exact le_of_lt hch.2.2.1
        have hconj2 : (fxConj (chirpFixed B (fxConj ω) j)).2.natAbs ≤ 2 ^ (B + 2) := by
          dsimp only [fxConj, chirpFixed]; rw [Int.natAbs_neg]; exact le_of_lt hch.2.2.2.1
        have hmul := fxMul_natAbs_le B _ _ hz.1 hz.2 hconj1 hconj2
        have hbd : 2 * (8 * (K + 1) * W3 ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) * 2 ^ (B + 2) / 2 ^ B < M_k := by
          have h1 : 2 * (8 * (K + 1) * W3 ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) * 2 ^ (B + 2) / 2 ^ B =
              2 ^ 6 * (K + 1) * W3 ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B := by
            have hrew : 2 * (8 * (K + 1) * W3 ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) * 2 ^ (B + 2) =
                (2 ^ 6 * (K + 1) * W3 ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) * 2 ^ B := by rw [pow_add]; ring
            rw [hrew, Nat.mul_div_cancel _ (by positivity)]
          rw [h1]
          have hltW : W3 ^ 2 < (W3 + 1) ^ 2 := by nlinarith
          have hpos : 0 < 2 ^ 6 * (K + 1) * J ^ 2 * (A + 1) ^ 2 * 2 ^ B := by positivity
          calc 2 ^ 6 * (K + 1) * W3 ^ 2 * J ^ 2 * (A + 1) ^ 2 * 2 ^ B
              = W3 ^ 2 * (2 ^ 6 * (K + 1) * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) := by ring
            _ < (W3 + 1) ^ 2 * (2 ^ 6 * (K + 1) * J ^ 2 * (A + 1) ^ 2 * 2 ^ B) :=
              Nat.mul_lt_mul_of_pos_right hltW hpos
            _ = M_k := by dsimp only [M_k]; ring
        exact ⟨lt_of_le_of_lt hmul.1 hbd, lt_of_le_of_lt hmul.2 hbd⟩
      · intro j hj
        have hlen_c : col.length = J := by simp [col]
        rw [hlen_c] at hj
        have hch := hChC j hj
        exact ⟨lt_trans hch.2.2.1 h2B2_lt_M, lt_trans hch.2.2.2.1 h2B2_lt_M⟩
      · simpa [col] using hB3_J
    have hS3 := stage3Fn_spec cp ω Zmat hQ hS2.1 hS2.2.1 hIDFT_ex
    refine ⟨hS3.1, fun r hr m hm => ?_⟩
    rw [hS3.2 r hr m hm]
    have hmap_eq : ((List.range J).map fun k' => (Zmat.getD k' []).getD r (0, 0)) =
        (List.range J).map fun k' => stage2AccumCoeff B W1 Q B1 R2 P_f2 t
          (pairDFTs.map fun pd => (fun u => (pd.1 u).getD k' (0, 0), fun v => (pd.2 v).getD k' (0, 0))) r :=
      List.map_congr_left fun k' hk' => hZ_eq k' (List.mem_range.mp hk') r hr
    rw [hmap_eq]
    exact multiPair_bluestein_round_exact hB hs hW1 hQ h2PJ cols
      (by simpa [cols, cpW3, cpJ] using hPrec.hPrecB)
      (fun q hq u _ => by
        have hq' : q < pairs.length := by simpa [cols] using hq
        simp only [cols, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq',
          Option.map_some, Option.getD_some]
        cases isWeighted <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨le_of_eq (packUnweightedCol_length ..), le_of_eq (packUnweightedCol_length ..)⟩
        · exact ⟨le_of_eq (packWeightedCol_length ..), le_of_eq (packWeightedCol_length ..)⟩)
      (fun q hq u hu j hj => by
        have hq' : q < pairs.length := by simpa [cols] using hq
        have hA := hPrec.hA_col pairs[q] (List.getElem_mem hq') u hu j hj
        simp only [cols, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq',
          Option.map_some, Option.getD_some]
        cases isWeighted <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
              packUnweightedCol_getD _ _ _ hj, packUnweightedCol_getD _ _ _ hj]
          exact ⟨hA.2.2.1, hA.2.2.2⟩
        · rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
              packWeightedCol_getD _ _ _ hj, packWeightedCol_getD _ _ _ hj]
          exact ⟨hA.1, hA.2.1⟩)
      t r hr m hm
  -- Specialize `hCore` to `isWeighted = true` (all `t ≤ B1`) and `isWeighted = false` (`t = B1`)!
  refine ⟨fun t ht => ?_, ?_⟩
  · have hW := hCore true t ht
    refine ⟨hW.1, fun r hr k hk => ?_⟩
    rw [hW.2 r hr k hk, multiPairBlockCoeff_weighted_sum_eq, List.map_map]
    simp only [Function.comp_def, ↓reduceIte]
    rfl
  · have hU := hCore false B1 le_rfl
    refine ⟨hU.1, fun r hr k hk => ?_⟩
    rw [hU.2 r hr k hk, multiPairBlockCoeff_unweighted_sum_eq, List.map_map]
    congr 1; refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte, channelPhi, lt_irrefl, and_true]
    rfl

/-- **Master Correctness & Overflow-Witness Theorem for Remark 4 (`tmMultiPairConv_correct`):**
1. `F_I` is strictly ascending and deduplicated (`F_I.Pairwise (· < ·)`).
2. `F_I.length ≤ 8 * B2 * #{d < 2 P B2 W3 : 2^R4 ≤ W1 * multiPairConv pairs d}` (Lemma 9(b)).
3. `ΔT_I` has length `L / W1`, each row has length `B1`, and for EVERY unflagged `W2`-block
   `(X + i * W1) / W2 ∉ F_I` inside `[X, X + L)` and EVERY channel `t < B1`,
   `(ΔT_I.getD i []).getD t false` equals the EXACT `Φ`-syndrome bit of
   `u ↦ multiPairConv pairs (X + i * W1 + u - x0) % 2`! -/
theorem tmMultiPairConv_correct
    (cp : ConvParams) (X L x0 A : ℕ) (pairs : List (List ℕ × List ℕ))
    (hB1 : 1 ≤ cpB1 cp)
    (hW1W2 : cpW1 cp ∣ cpW2 cp) (hW2W3 : cpW2 cp ∣ cpW3 cp)
    (hW3X : cpW3 cp ∣ X) (hW3L : cpW3 cp ∣ L) (hW3x0 : cpW3 cp ∣ x0)
    (hx0X : x0 ≤ X)
    (hpairs : ∀ p ∈ pairs,
      (∀ a ∈ p.1, a < cpP cp * cpB2 cp * cpW3 cp) ∧ (∀ b ∈ p.2, b < cpP cp * cpB2 cp * cpW3 cp))
    (hPrec : MultiConvPrec cp pairs A) :
    let out := multiPairConvFn ((cp, (X, (L, x0))), pairs)
    let ΔT_I := out.1
    let F_I := out.2
    F_I.Pairwise (· < ·) ∧
    F_I.length ≤ 8 * cpB2 cp *
      ((Finset.range (2 * cpP cp * cpB2 cp * cpW3 cp)).filter
        fun d => 2 ^ cpR4 cp ≤ cpW1 cp * multiPairConv pairs d).card ∧
    ΔT_I.length = (L / cpW1 cp) * cpB1 cp ∧
    (∀ i < L / cpW1 cp, (X + i * cpW1 cp) / cpW2 cp ∉ F_I → ∀ t < cpB1 cp,
      ΔT_I.getD (i * cpB1 cp + t) false =
        syndromeBit (cpW1 cp) (cpR2 cp) (cpPf2 cp) t
          (fun u => decide (multiPairConv pairs (X + i * cpW1 cp + u - x0) % 2 = 1))) := by
  intro out ΔT_I F_I
  have h123 := multiConv_stage123_exact cp pairs A hpairs hPrec
  have hJ1 : 1 ≤ cpJ cp := by dsimp only [cpJ]; exact Nat.one_le_two_pow
  set ω := omegaOfCp cp
  set s1W := multiStage1Fn (((cp, true), ω), pairs)
  set s1U := multiStage1Fn (((cp, false), ω), pairs)
  set I_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1W)
  set E_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1U)
  have hIc := h123.1 (cpB1 cp) le_rfl
  have hEc := h123.2
  have hRawFlags : stage4CompanionFn (stage4CompParamsOf (cp, (X, (L, x0))), (I_comp, E_comp)) =
      stage4FlagsFromCompanion (cpW1 cp) (cpW2 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpJ cp) X L x0 I_comp E_comp :=
    stage4CompanionFn_eq hJ1 hIc.1 hEc.1
  have hF_eq : F_I = sortDedupNat (stage4FlagsFromCompanion (cpW1 cp) (cpW2 cp) (cpQ cp)
      (cpB2 cp) (cpR4 cp) (cpJ cp) X L x0 I_comp E_comp) := by
    dsimp only [F_I, out, multiPairConvFn, multiCompanionFn]; rw [hRawFlags]
  have hF_strict : F_I.Pairwise (· < ·) := by rw [hF_eq]; exact sortDedupNat_strict _
  have hF_len : F_I.length ≤ 8 * cpB2 cp *
      ((Finset.range (2 * cpP cp * cpB2 cp * cpW3 cp)).filter
        fun d => 2 ^ cpR4 cp ≤ cpW1 cp * multiPairConv pairs d).card := by
    rw [hF_eq]
    exact le_trans (sortDedupNat_length_le _)
      (stage4_overflow_witness_bound hPrec.hW1 hPrec.hQ hPrec.hB2 hPrec.hR4 pairs hpairs I_comp E_comp hIc.2 hEc.2)
  set numW1 := L / cpW1 cp
  set rows := (List.range (cpB1 cp)).map (multiChanStepFn (((cp, (X, (L, x0))), ω), s1W))
  have hrow_eq : ∀ t < cpB1 cp,
      multiChanStepFn (((cp, (X, (L, x0))), ω), s1W) t =
        stage4FoldChannel (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpJ cp) X L x0
          (stage3Fn ((cp, ω), stage2AccumFn (cp, t) s1W)) := by
    intro t ht
    exact stage4ChannelFn_eq hPrec.hW1 hPrec.hQ hPrec.hB2 hJ1 hW3X hW3L hW3x0 hx0X
      (h123.1 t (le_of_lt ht)).1
  have hrow_len : ∀ row ∈ rows, row.length = numW1 := by
    intro row hr; rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
    rw [hrow_eq t (List.mem_range.mp ht)]; unfold stage4FoldChannel; simp [numW1]
  have hB1_ne : cpB1 cp ≠ 0 := by omega
  by_cases hnum0 : numW1 = 0
  · have hT_nil : ΔT_I = [] := by
      dsimp only [ΔT_I, out, multiPairConvFn, multiSyndromeTapeFn]
      have hnum0' : L / cpW1 cp = 0 := hnum0
      simp [hB1_ne, hnum0']
    refine ⟨hF_strict, hF_len, by rw [hT_nil, List.length_nil, hnum0, zero_mul],
            fun i hi => by omega⟩
  · have hT_eq : ΔT_I = matTransposeD false (cpB1 cp) numW1 rows.flatten := by
      dsimp only [ΔT_I, out, multiPairConvFn, multiSyndromeTapeFn]
      have hnum0' : L / cpW1 cp ≠ 0 := hnum0
      simp [hB1_ne, hnum0', numW1, rows, ω, s1W]
    have hT_len : ΔT_I.length = numW1 * cpB1 cp := by rw [hT_eq, matTransposeD_length]
    have hflat_get : ∀ t < cpB1 cp, ∀ i < numW1,
        rows.flatten.getD (t * numW1 + i) false = (rows.getD t []).getD i false := by
      have hgen : ∀ (l : List (List Bool)), (∀ row ∈ l, row.length = numW1) →
          ∀ t < l.length, ∀ i < numW1, l.flatten.getD (t * numW1 + i) false = (l.getD t []).getD i false := by
        intro l; induction l with
        | nil => intro _ t ht; simp at ht
        | cons hd tl ih =>
          intro h t ht i hi
          have hhd := h hd List.mem_cons_self
          cases t with
          | zero =>
            simp only [zero_mul, zero_add, List.flatten_cons, List.getD_cons_zero]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
          | succ t' =>
            simp only [List.flatten_cons, List.getD_cons_succ]
            have hge : hd.length ≤ (t' + 1) * numW1 + i := by rw [hhd]; nlinarith
            have hsub : (t' + 1) * numW1 + i - hd.length = t' * numW1 + i := by
              rw [hhd]; have : (t' + 1) * numW1 = t' * numW1 + numW1 := by ring
              omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub, ← List.getD_eq_getElem?_getD]
            exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) t' (by simp at ht; omega) i hi
      intro t ht i hi; exact hgen rows hrow_len t (by simp [rows, ht]) i hi
    refine ⟨hF_strict, hF_len, hT_len, fun i hi hunf t ht => ?_⟩
    rw [hT_eq, matTransposeD_getD false (cpB1 cp) numW1 rows.flatten hi ht, hflat_get t ht i hi]
    have hrows_t : rows.getD t [] = multiChanStepFn (((cp, (X, (L, x0))), ω), s1W) t := by
      simp [rows, List.getD_eq_getElem?_getD, ht]
    rw [hrows_t, hrow_eq t ht]
    have hunf_raw : (X + i * cpW1 cp) / cpW2 cp ∉
        stage4FlagsFromCompanion (cpW1 cp) (cpW2 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpJ cp) X L x0 I_comp E_comp := by
      intro hm; apply hunf; rw [hF_eq, sortDedupNat_mem]; exact hm
    exact stage4_correct_on_unflagged hPrec.hW1 hPrec.hQ hPrec.hB2 hPrec.hR4 hW1W2 hW2W3
      hW3X hW3L hW3x0 hx0X hPrec.h2PJ pairs hpairs t ht _ I_comp E_comp
      (h123.1 t (le_of_lt ht)).2 hIc.2 hEc.2 i hi hunf_raw

/-- **Lemma 9 Single-Pair Correctness & Overflow-Witness Theorem (`tmSingleConv_correct`):** -/
theorem tmSingleConv_correct
    (cp : ConvParams) (X L x0 A : ℕ) (xs ys : List ℕ)
    (hB1 : 1 ≤ cpB1 cp)
    (hW1W2 : cpW1 cp ∣ cpW2 cp) (hW2W3 : cpW2 cp ∣ cpW3 cp)
    (hW3X : cpW3 cp ∣ X) (hW3L : cpW3 cp ∣ L) (hW3x0 : cpW3 cp ∣ x0)
    (hx0X : x0 ≤ X)
    (hxs : ∀ a ∈ xs, a < cpP cp * cpB2 cp * cpW3 cp)
    (hys : ∀ b ∈ ys, b < cpP cp * cpB2 cp * cpW3 cp)
    (hPrec : MultiConvPrec cp [(xs, ys)] A) :
    let out := singleConvFn ((cp, (X, (L, x0))), (xs, ys))
    out.2.Pairwise (· < ·) ∧
    out.2.length ≤ 8 * cpB2 cp *
      ((Finset.range (2 * cpP cp * cpB2 cp * cpW3 cp)).filter
        fun d => 2 ^ cpR4 cp ≤ cpW1 cp * listConv xs ys d).card ∧
    out.1.length = (L / cpW1 cp) * cpB1 cp ∧
    (∀ i < L / cpW1 cp, (X + i * cpW1 cp) / cpW2 cp ∉ out.2 → ∀ t < cpB1 cp,
      out.1.getD (i * cpB1 cp + t) false =
        syndromeBit (cpW1 cp) (cpR2 cp) (cpPf2 cp) t
          (fun u => decide (listConv xs ys (X + i * cpW1 cp + u - x0) % 2 = 1))) := by
  have h := tmMultiPairConv_correct cp X L x0 A [(xs, ys)] hB1 hW1W2 hW2W3 hW3X hW3L hW3x0 hx0X
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨hxs, hys⟩) hPrec
  simpa only [singleConvFn, multiPairConv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h

/-! ### Complexity Bounds for `tmMultiPairConv M`, `tmMultiPairConvXor M`, and `tmSingleConv M` -/

/-- Uniform bit-width & sparsity hypothesis bundle for `tmMultiPairConv_bounds`. -/
structure MultiConvSizeHyp (cp : ConvParams) (X L x0 : ℕ)
    (pairs : List (List ℕ × List ℕ)) (W ρ1 ρ3 : ℕ) : Prop where
  hW1 : 1 ≤ cpW1 cp
  hQ : 1 ≤ cpQ cp
  hB1 : 1 ≤ cpB1 cp
  hB2 : 1 ≤ cpB2 cp
  hP : 1 ≤ cpP cp
  hPJ : cpP cp ≤ cpJ cp
  hB : 4 ≤ cpB cp
  hs : 2 ≤ cpS cp
  hBJ : 1000 * (cpJ cp) ^ 2 ≤ 2 ^ cpB cp
  hW3L : cpW3 cp ∣ L
  hW_base :
    (convParamsEnc cp).length + 4 * cpB cp + 4 * cpB3 cp + cpS cp + cpB2 cp * cpR4 cp +
      6 * (natEnc ((pairs.length + 1) * cpW1 cp + 1)).length + 200 ≤ W
  hX_W : (natEnc X).length ≤ W
  hL_W : (natEnc L).length ≤ W
  hx0_W : (natEnc x0).length ≤ W
  hW3_W : (natEnc (cpW3 cp)).length ≤ W
  hB2W3_W : (natEnc (cpB2 cp * cpW3 cp)).length ≤ W
  hXhi_W : (natEnc (X + L)).length ≤ W
  hCap_W : (natEnc ((cpJ cp + 1) * cpB2 cp + 1)).length ≤ W
  hMaxPos_W : (natEnc (x0 + 2 * cpQ cp * cpW1 cp + cpJ cp * (cpB2 cp * cpW3 cp) +
      (cpB2 cp + cpB2 cp) * cpW3 cp)).length ≤ W
  hpairs_W : ∀ pr ∈ pairs,
    (∀ x ∈ pr.1, (natEnc x).length ≤ W ∧ x < cpP cp * cpB2 cp * cpW3 cp) ∧
    (∀ y ∈ pr.2, (natEnc y).length ≤ W ∧ y < cpP cp * cpB2 cp * cpW3 cp) ∧
    2 * (cpB cp + (natEnc ((pr.1.map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum)).length) + 10 ≤ W ∧
    2 * (cpB cp + (natEnc ((pr.2.map fun y => 2 ^ (cpR4 cp * ((y / cpW3 cp) % cpB2 cp))).sum)).length) + 10 ≤ W ∧
    2 * (cpB cp + (natEnc pr.1.length).length) + 10 ≤ W ∧
    2 * (cpB cp + (natEnc pr.2.length).length) + 10 ≤ W
  hρ : ∀ pr ∈ pairs, ∀ isW : Bool,
    let sp := stage1PairFastFn ((cp, isW), (omegaOfCp cp, pr))
    sp.1.1.length ≤ ρ3 ∧ sp.2.1.length ≤ ρ3 ∧ (stage2PackUTags (cpQ cp) sp.1.1).length ≤ ρ1


/-- **XOR-Accumulating Multi-Pair Correctness (`tmMultiPairConvXor_correct`):**
If `T_in` has length `(L / W1) * B1`, then `multiPairConvXorFn (T_in, ((cp, (X, (L, x0))), pairs))`
returns `(T_out, F_I)` where `T_out` has length `(L / W1) * B1`, `F_I` is strictly increasing with
`|F_I| ≤ 8 * B2 * #{overflow witnesses}`, and on every non-flagged `W2`-block, every
subblock `i` and channel `t < B1` has `T_out[i * B1 + t] = xor T_in[i * B1 + t] (syndrome bit)`. -/
theorem tmMultiPairConvXor_correct
    (cp : ConvParams) (X L x0 A : ℕ) (pairs : List (List ℕ × List ℕ))
    (T_in : FlatSyndromeTape) (hTin : T_in.length = (L / cpW1 cp) * cpB1 cp)
    (hB1 : 1 ≤ cpB1 cp)
    (hW1W2 : cpW1 cp ∣ cpW2 cp) (hW2W3 : cpW2 cp ∣ cpW3 cp)
    (hW3X : cpW3 cp ∣ X) (hW3L : cpW3 cp ∣ L) (hW3x0 : cpW3 cp ∣ x0)
    (hx0X : x0 ≤ X)
    (hpairs : ∀ p ∈ pairs,
      (∀ a ∈ p.1, a < cpP cp * cpB2 cp * cpW3 cp) ∧ (∀ b ∈ p.2, b < cpP cp * cpB2 cp * cpW3 cp))
    (hPrec : MultiConvPrec cp pairs A) :
    let out := multiPairConvXorFn (T_in, ((cp, (X, (L, x0))), pairs))
    out.2.Pairwise (· < ·) ∧
    out.2.length ≤ 8 * cpB2 cp *
      ((Finset.range (2 * cpP cp * cpB2 cp * cpW3 cp)).filter
        fun d => 2 ^ cpR4 cp ≤ cpW1 cp * multiPairConv pairs d).card ∧
    out.1.length = (L / cpW1 cp) * cpB1 cp ∧
    (∀ i < L / cpW1 cp, (X + i * cpW1 cp) / cpW2 cp ∉ out.2 → ∀ t < cpB1 cp,
      out.1.getD (i * cpB1 cp + t) false =
        xor (T_in.getD (i * cpB1 cp + t) false)
          (syndromeBit (cpW1 cp) (cpR2 cp) (cpPf2 cp) t
            (fun u => decide (multiPairConv pairs (X + i * cpW1 cp + u - x0) % 2 = 1)))) := by
  have hmc := tmMultiPairConv_correct cp X L x0 A pairs hB1 hW1W2 hW2W3 hW3X hW3L hW3x0 hx0X hpairs hPrec
  dsimp only [multiPairConvXorFn] at hmc ⊢
  refine ⟨hmc.1, hmc.2.1, ?_, ?_⟩
  · rw [xorBoolLists_length, hTin, hmc.2.2.1, min_self]
  · intro i hi hunf t ht
    have hidx : i * cpB1 cp + t < (L / cpW1 cp) * cpB1 cp := by
      have h1 : (i + 1) * cpB1 cp ≤ (L / cpW1 cp) * cpB1 cp := Nat.mul_le_mul_right (cpB1 cp) hi
      linarith
    rw [xorBoolLists_getD _ _ (i * cpB1 cp + t) (by rw [hTin]; exact hidx) (by rw [hmc.2.2.1]; exact hidx)]
    rw [hmc.2.2.2 i hi hunf t ht]


end PrimeFinTM2.TM2.CompressedConvolution
