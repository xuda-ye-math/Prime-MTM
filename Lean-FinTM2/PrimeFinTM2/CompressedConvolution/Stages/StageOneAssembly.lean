import PrimeFinTM2.CompressedConvolution.Stages.StageOneSpecificationAndPacking

/-!
# Stage 1 Top-Level Assembly (`tmConvStage1Half M`, `tmConvStage1Pair M`)

Completes Stage 1 of Lemma 9 (`Paper/main.tex` Section 4.3):
1. Flat concrete-bound combinators (`tm_comp_ts`, `tm_pair_ts`, `tm_cond_ts`, `tm_fst_ts`,
   `tm_snd_ts`, `tm_const_ts`, `tm_id_ts`) to keep all composite `TM2Spec` complexity proofs
   flat, fast, and immune to definitional-unfolding mismatches.
2. `tmCpJ`: computes `J = 2^s` from `cp : ConvParams`.
3. `tmStage1DFTColStep M`: converts one packed length-`P` column to a length-`J` `FxComplex`
   vector via `tmNatListToFx` and computes its Bluestein DFT via `tmBluesteinDFT M`.
4. `tmConvStage1Half M`: full Stage-1 pipeline on one sparse list `xs`, computing
   `stage1HalfFn cp isX isWeighted ω xs = (tags, slices)` with exact correctness via
   `stage1HalfFn_spec` and Lemma 9 Stage 1 time & working space bounds.
5. `tmConvStage1Pair M`: runs `tmConvStage1Half M` on `(xs, ys)` to produce the Stage-1 pair
   evaluation `((uTags, uSlices), (vTags, vSlices))` consumed by Stage 2 (`StageTwoFourierAccumulation.lean`).
-/

namespace PrimeFinTM2.TM2.CompressedConvolution

open Turing
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

/-! ## Section 1: Flat Concrete-Bound Combinators for `TM2Spec` Pipelines -/

lemma tm_comp_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (m1 : TM2Spec ea eb f) (m2 : TM2Spec eb ec g) (a : α)
    {t1 s1 t2 s2 la lb lc : ℕ}
    (ht1 : m1.timeOf a ≤ t1) (hs1 : m1.spaceOf a ≤ s1)
    (ht2 : m2.timeOf (f a) ≤ t2) (hs2 : m2.spaceOf (f a) ≤ s2)
    (hla : (ea a).length ≤ la) (hlb : (eb (f a)).length ≤ lb) (hlc : (ec (g (f a))).length ≤ lc) :
    (TM2Spec.comp m1 m2).timeOf a ≤ 2 * t1 + 2 * t2 + 4 * la + 4 * lb + 4 * lc + 18 ∧
    (TM2Spec.comp m1 m2).spaceOf a ≤ s1 + s2 + 2 * la + lb + 2 * lc + 1 := by
  have ht := tm2Spec_comp_timeOf m1 m2 a
  have hs := tm2Spec_comp_spaceOf_le m1 m2 a
  exact ⟨by omega, by omega⟩

lemma tm_pair_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (m1 : TM2Spec ea eb f) (m2 : TM2Spec ea ec g) (a : α)
    {t1 s1 t2 s2 la lb lc : ℕ}
    (ht1 : m1.timeOf a ≤ t1) (hs1 : m1.spaceOf a ≤ s1)
    (ht2 : m2.timeOf a ≤ t2) (hs2 : m2.spaceOf a ≤ s2)
    (hla : (ea a).length ≤ la) (hlb : (eb (f a)).length ≤ lb) (hlc : (ec (g a)).length ≤ lc) :
    (TM2Spec.pair m1 m2).timeOf a ≤ 2 * t1 + 2 * t2 + 6 * la + 4 * lb + 4 * lc + 22 ∧
    (TM2Spec.pair m1 m2).spaceOf a ≤ s1 + s2 + 3 * la + 3 * lb + 2 * lc + 3 ∧
    (pairBitEnc eb ec (f a, g a)).length ≤ 2 * lb + lc + 2 := by
  have ht := tm2Spec_pair_timeOf m1 m2 a
  have hs := tm2Spec_pair_spaceOf_le m1 m2 a
  have ho := pairBitEnc_length eb ec (f a, g a)
  dsimp only at ho
  exact ⟨by omega, by omega, by omega⟩

lemma tm_cond_ts {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (mp : TM2Spec ea boolBitEnc p) (mt : TM2Spec ea eb f) (mf : TM2Spec ea eb g) (a : α)
    {tp sp tb sb la lo : ℕ}
    (htp : mp.timeOf a ≤ tp) (hsp : mp.spaceOf a ≤ sp)
    (htb : (if p a then mt.timeOf a else mf.timeOf a) ≤ tb)
    (hsb : (if p a then mt.spaceOf a else mf.spaceOf a) ≤ sb)
    (hla : (ea a).length ≤ la) (hlo : (eb (if p a then f a else g a)).length ≤ lo) :
    (TM2Spec.cond mp mt mf).timeOf a ≤ 2 * tp + 2 * tb + 6 * la + 4 * lo + 20 ∧
    (TM2Spec.cond mp mt mf).spaceOf a ≤ sp + sb + 4 * la + 2 * lo + 1 := by
  have ht := tm2Spec_cond_timeOf mp mt mf a
  have hs := tm2Spec_cond_spaceOf mp mt mf a
  exact ⟨by omega, by omega⟩

lemma tm_fst_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β)
    {la lb : ℕ} (hla : (ea p.1).length ≤ la) (hlb : (eb p.2).length ≤ lb) :
    (TM2Spec.fst ea eb).timeOf p ≤ 4 * la + 2 * lb + 10 ∧
    (TM2Spec.fst ea eb).spaceOf p ≤ 4 * la + lb + 3 := by
  rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; exact ⟨by omega, by omega⟩

lemma tm_snd_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β)
    {la lb : ℕ} (hla : (ea p.1).length ≤ la) (hlb : (eb p.2).length ≤ lb) :
    (TM2Spec.snd ea eb).timeOf p ≤ 2 * la + 4 * lb + 10 ∧
    (TM2Spec.snd ea eb).spaceOf p ≤ 2 * la + 3 * lb + 3 := by
  rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; exact ⟨by omega, by omega⟩

lemma tm_const_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) (a : α)
    {la lc : ℕ} (hla : (ea a).length ≤ la) (hlc : (eb c).length ≤ lc) :
    (TM2Spec.const ea eb c).timeOf a ≤ 2 * la + 5 ∧
    (TM2Spec.const ea eb c).spaceOf a ≤ la + lc + 1 := by
  rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]; exact ⟨by omega, by omega⟩

lemma tm_id_ts {α : Type} (ea : α → List Bool) (a : α) {la : ℕ} (hla : (ea a).length ≤ la) :
    (TM2Spec.id ea).timeOf a ≤ 4 * la + 6 ∧
    (TM2Spec.id ea).spaceOf a ≤ 3 * la + 1 := by
  rw [tm2Spec_id_timeOf, tm2Spec_id_spaceOf]; exact ⟨by omega, by omega⟩

/-! ## Section 2: `tmCpJ` (`J = 2^s`) and `bluesteinDFTFn` Output Element Bit-Length -/

/-- Compute `cpJ cp = 2 ^ cpS cp` from `cp : ConvParams`. -/
noncomputable def tmCpJ : TM2Spec convParamsEnc natEnc cpJ :=
  tmSpecCongr
    (TM2Spec.comp (TM2Spec.pair tmCpS (TM2Spec.const convParamsEnc natEnc 1)) tmNatShiftL)
    (fun cp => by dsimp only [cpJ]; omega)

lemma hasTSO_tmCpJ :
    HasTSO (fun cp => (convParamsEnc cp).length + cpS cp + 1)
      (fun cp => (convParamsEnc cp).length + cpS cp + 1)
      (fun cp => cpS cp + 2) tmCpJ := by
  have hPair := hasTSOOn_pair (P := fun _ => True)
    (hasTSOOn_of_hasTSO isLinM_tmCpS) (hasTSOOn_of_hasTSO (hasTSO_const convParamsEnc natEnc 1))
  have hComp := hasTSOOn_comp (fun _ _ => trivial) hPair hasTSO_tmNatShiftL
  unfold tmCpJ
  refine hasTSOOn_congr _ (fun cp => by dsimp only [cpJ]; omega)
    (hasTSOOn_mono 80 (fun _ _ => trivial) ?_ ?_ ?_ hComp) <;>
  · intro cp _
    have h1 : (natEnc 1).length = 1 := by simp [natEnc_length]
    have hs_len : (natEnc (cpS cp)).length ≤ (convParamsEnc cp).length := by
      dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpS]; simp only [pairBitEnc_length]; omega
    have hpow : (natEnc (1 * 2 ^ cpS cp)).length = cpS cp + 1 := by
      rw [one_mul, natEnc_length, Nat.size_pow]
    have hpe := pairBitEnc_length natEnc natEnc (cpS cp, 1)
    dsimp only [nat2Enc] at hpe ⊢
    omega

/-- Length of `bluesteinDFTFn (B, (B3, (ω, a)))` equals `a.length`. -/
lemma bluesteinDFTFn_length (B B3 : ℕ) (ω : FxComplex) (a : List FxComplex) :
    (bluesteinDFTFn (B, (B3, (ω, a)))).length = a.length := by
  dsimp only [bluesteinDFTFn]
  rw [List.length_map, List.length_range, List.length_map, List.length_take, List.length_drop,
    polyMulFxFn_length, List.length_reverse, List.length_map, List.length_range,
    List.length_map, List.length_range, List.length_append]
  omega

/-- Every element of `bluesteinDFTFn (B, (B3, (ω, a)))` has bit-length `≤ 12 * W + 18`. -/
lemma bluesteinDFTFn_elem_bitLen_le (B B3 : ℕ) (ω : FxComplex) (a : List FxComplex) (W : ℕ)
    (hB3W : 3 * B3 + 14 ≤ W)
    (hch : ∀ j < 2 * a.length, (fxComplexEnc (chirpState B ω j).1).length ≤ W ∧
      (fxComplexEnc (chirpState B ω j).2).length ≤ W) :
    ∀ z ∈ bluesteinDFTFn (B, (B3, (ω, a))), (fxComplexEnc z).length ≤ 12 * W + 18 := by
  intro z hz
  dsimp only [bluesteinDFTFn] at hz
  rcases List.mem_map.mp hz with ⟨k, hk, rfl⟩
  set u := (List.range a.length).map fun j => fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω j))
  set v := (List.range (a ++ a).length).map fun r => chirpFixed B ω r
  set prod := polyMulFxFn (B3, (u.reverse, v))
  set conv := (prod.drop (a.length - 1)).take a.length
  set scaled := conv.map fun c => (intDivPow2 B c.1, intDivPow2 B c.2)
  have hprod_len : prod.length = 3 * a.length := by
    dsimp only [prod]; rw [polyMulFxFn_length, List.length_reverse]
    simp [u, v]; omega
  have hconv_len : conv.length = a.length := by
    dsimp only [conv]; rw [List.length_take, List.length_drop, hprod_len]; omega
  have hscaled_len : scaled.length = a.length := by simp [scaled, hconv_len]
  have hk_lt : k < scaled.length := List.mem_range.mp hk
  have hget : scaled.getD k (0, 0) = scaled[k] := by simp [List.getD_eq_getElem?_getD, hk_lt]
  rw [hget]
  have hmem_s : scaled[k] ∈ scaled := List.getElem_mem hk_lt
  rcases List.mem_map.mp hmem_s with ⟨c, hc, hceq⟩
  have hc_el : (fxComplexEnc c).length ≤ W :=
    le_trans (polyMulFxFn_elem_bitLen_le B3 u.reverse v c
      (List.mem_of_mem_drop (List.mem_of_mem_take hc))) hB3W
  have hs_el : (fxComplexEnc scaled[k]).length ≤ W := by
    rw [← hceq]; exact le_trans (fxComplexEnc_shiftR_length_le B c) hc_el
  have hck := (hch k (by omega)).2
  have hmul := fxComplexEnc_fxMul_length_le B scaled[k] (fxConj (chirpFixed B ω k))
  rw [fxComplexEnc_fxConj_length] at hmul
  dsimp only [chirpFixed] at hmul ⊢
  omega

/-! ## Section 3: `tmStage1DFTColStep M` -/

/-- Read-only context for Stage-1 column Bluestein DFT: `((B, J), (B3, ω))`. -/
abbrev Stage1DFTCtx := (ℕ × ℕ) × (ℕ × FxComplex)
abbrev stage1DFTCtxEnc : Stage1DFTCtx → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc natEnc fxComplexEnc)

/-- Step machine for `tmListScanMap`: converts one column `col : List ℕ` into a length-`J`
fixed-point vector via `tmNatListToFx` and runs `tmBluesteinDFT M`. -/
noncomputable def tmStage1DFTColStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc stage1DFTCtxEnc (listBitEnc natEnc))
      (pairBitEnc stage1DFTCtxEnc (listBitEnc fxComplexEnc))
      (fun q : Stage1DFTCtx × List ℕ =>
        (q.1, bluesteinDFTFn (q.1.1.1, (q.1.2.1, (q.1.2.2, natListToFxFast q.1.1.1 q.1.1.2 q.2))))) :=
  let mCtx := TM2Spec.fst stage1DFTCtxEnc (listBitEnc natEnc)
  let mCol := TM2Spec.snd stage1DFTCtxEnc (listBitEnc natEnc)
  let mBJ := TM2Spec.comp mCtx (TM2Spec.fst nat2Enc (pairBitEnc natEnc fxComplexEnc))
  let mB := TM2Spec.comp mBJ (TM2Spec.fst natEnc natEnc)
  let mB3W := TM2Spec.comp mCtx (TM2Spec.snd nat2Enc (pairBitEnc natEnc fxComplexEnc))
  let mB3 := TM2Spec.comp mB3W (TM2Spec.fst natEnc fxComplexEnc)
  let mW := TM2Spec.comp mB3W (TM2Spec.snd natEnc fxComplexEnc)
  let mFx := TM2Spec.comp (TM2Spec.pair mBJ mCol) tmNatListToFx
  let mDFT := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.pair mB3 (TM2Spec.pair mW mFx))) (tmBluesteinDFT M)
  tmSpecCongr (TM2Spec.pair mCtx mDFT) (fun _ => rfl)

attribute [local irreducible] tmBluesteinDFT

lemma tmStage1DFTColStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B J B3 : ℕ) (ω : FxComplex) (col : List ℕ) (W : ℕ),
      col.length ≤ J →
      1 ≤ J →
      B + (natEnc B).length + (natEnc J).length + 1 ≤ W →
      B3 + (natEnc B3).length + 1 ≤ W →
      3 * B3 + 14 ≤ W →
      (fxComplexEnc ω).length ≤ W →
      (∀ a ∈ col, 2 * (B + (natEnc a).length) + 10 ≤ W) →
      (∀ j < 2 * J, (fxComplexEnc (chirpState B ω j).1).length ≤ W ∧
        (fxComplexEnc (chirpState B ω j).2).length ≤ W) →
      let ctx : Stage1DFTCtx := ((B, J), (B3, ω))
      let res := bluesteinDFTFn (B, (B3, (ω, natListToFxFast B J col)))
      (tmStage1DFTColStep M).timeOf (ctx, col) ≤
        C * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (2 * W) + W) + (listBitEnc natEnc col).length) ∧
      (tmStage1DFTColStep M).spaceOf (ctx, col) ≤
        C * (mulTimeBound M (3 * J * B3) * maxPushCount M.tm +
          mulTimeBound M (2 * W) * maxPushCount M.tm + J * W + (listBitEnc natEnc col).length) ∧
      res.length = J ∧
      (∀ z ∈ res, (fxComplexEnc z).length ≤ 12 * W + 18) ∧
      (listBitEnc fxComplexEnc res).length ≤ 30 * (J * W) := by
  obtain ⟨Cfx, hCfx⟩ := hasTSOOn_tmNatListToFx
  refine ⟨2 ^ 35 + 1000 * Cfx + 10 ^ 18, fun B J B3 ω col W hlen hJ hB hB3 hB3W hω hcol hch => ?_⟩
  set ctx : Stage1DFTCtx := ((B, J), (B3, ω))
  set Lc := (listBitEnc natEnc col).length
  set fx := natListToFxFast B J col
  set res := bluesteinDFTFn (B, (B3, (ω, fx)))
  set Tp := mulTimeBound M (3 * J * B3)
  set T2 := mulTimeBound M (2 * W)
  set Sp := Tp * maxPushCount M.tm
  set S2 := T2 * maxPushCount M.tm
  have hW14 : 14 ≤ W := by omega
  have hJW_W : W ≤ J * W := Nat.le_mul_of_pos_left W hJ
  have hJW_J : J ≤ J * W := Nat.le_mul_of_pos_right J (by omega)
  have hJW_1 : 1 ≤ J * W := Nat.mul_pos hJ (by omega)
  have hfx_len : fx.length = J := by
    dsimp only [fx, natListToFxFast]; rw [List.length_append, List.length_map, List.length_replicate]; omega
  have hfx_el : ∀ z ∈ fx, (fxComplexEnc z).length ≤ W := by
    intro z hz; dsimp only [fx, natListToFxFast] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨a, ha, rfl⟩
      have haW := hcol a ha
      have hsh : (natEnc (a * 2 ^ B)).length ≤ B + (natEnc a).length + 1 := by
        by_cases ha0 : a = 0
        · subst ha0; simp [natEnc_length]
        · rw [natEnc_length, natEnc_length]
          have hlt : a * 2 ^ B < 2 ^ (B + a.size) := by
            rw [pow_add, Nat.mul_comm (2 ^ B)]
            exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)
          have := Nat.size_le.mpr hlt; omega
      have h0 : (intBitEnc (0 : ℤ)).length = 1 := rfl
      have h1' : (intBitEnc ((a * 2 ^ B : ℕ) : ℤ)).length = (natEnc (a * 2 ^ B)).length + 1 := by
        rw [intBitEnc_length, Int.natAbs_natCast]
      dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; dsimp only; omega
    · rw [List.eq_of_mem_replicate h2]
      have : (fxComplexEnc (0, 0)).length = 5 := by
        dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl
      omega
  have hfx_l : (listBitEnc fxComplexEnc fx).length ≤ 3 * (J * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W fx hfx_el
    rw [hfx_len] at h1
    calc (listBitEnc fxComplexEnc fx).length ≤ J * (2 * W + 2) := h1
      _ ≤ J * (3 * W) := Nat.mul_le_mul_left J (by omega)
      _ = 3 * (J * W) := by ring
  have hres_len : res.length = J := by rw [bluesteinDFTFn_length, hfx_len]
  have hres_el : ∀ z ∈ res, (fxComplexEnc z).length ≤ 12 * W + 18 :=
    bluesteinDFTFn_elem_bitLen_le B B3 ω fx W hB3W (by rw [hfx_len]; exact hch)
  have hres_l : (listBitEnc fxComplexEnc res).length ≤ 30 * (J * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc (12 * W + 18) res hres_el
    rw [hres_len] at h1
    calc (listBitEnc fxComplexEnc res).length ≤ J * (2 * (12 * W + 18) + 2) := h1
      _ ≤ J * (30 * W) := Nat.mul_le_mul_left J (by omega)
      _ = 30 * (J * W) := by ring
  have hBJ_l : (nat2Enc (B, J)).length ≤ 4 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; omega
  have hB3W_l : (pairBitEnc natEnc fxComplexEnc (B3, ω)).length ≤ 4 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hctx_l : (stage1DFTCtxEnc ctx).length ≤ 14 * W := by
    dsimp only [stage1DFTCtxEnc, ctx]; rw [pairBitEnc_length]; dsimp only; omega
  have hin_l : (pairBitEnc stage1DFTCtxEnc (listBitEnc natEnc) (ctx, col)).length ≤ 30 * W + Lc := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hfx_b := hCfx ((B, J), col) hlen
  dsimp only at hfx_b
  have hfx_arg : Lc + (J + 1) * (B + (natEnc B).length + (natEnc J).length + 1) ≤ Lc + 2 * (J * W) := by
    have : (J + 1) * (B + (natEnc B).length + (natEnc J).length + 1) ≤ (2 * J) * W :=
      Nat.mul_le_mul (by omega) hB
    have : (2 * J) * W = 2 * (J * W) := by ring
    omega
  have hfx_t : tmNatListToFx.timeOf ((B, J), col) ≤ Cfx * Lc + 2 * (Cfx * (J * W)) := by
    have h1 : Cfx * (Lc + 2 * (J * W)) = Cfx * Lc + 2 * (Cfx * (J * W)) := by ring
    rw [← h1]; exact le_trans hfx_b.1 (Nat.mul_le_mul_left Cfx hfx_arg)
  have hfx_s : tmNatListToFx.spaceOf ((B, J), col) ≤ Cfx * Lc + 2 * (Cfx * (J * W)) := by
    have h1 : Cfx * (Lc + 2 * (J * W)) = Cfx * Lc + 2 * (Cfx * (J * W)) := by ring
    rw [← h1]; exact le_trans hfx_b.2.1 (Nat.mul_le_mul_left Cfx hfx_arg)
  have hdft_t := tmBluesteinDFT_timeOf_le M B B3 ω fx W (by omega) hB3 hB3W hω hfx_el (by rw [hfx_len]; exact hch)
  have hdft_s := tmBluesteinDFT_spaceOf_le M B B3 ω fx W (by omega) hB3 hB3W hω hfx_el (by rw [hfx_len]; exact hch)
  rw [hfx_len] at hdft_t hdft_s
  have hdft_t' : (tmBluesteinDFT M).timeOf (B, (B3, (ω, fx))) ≤
      2 ^ 31 * Tp + 10 ^ 11 * (J * T2) + 5 * 10 ^ 16 * (J * W) := by
    have h1 : J * (10 ^ 11 * T2 + 2 * 10 ^ 16 * W + 2 * 10 ^ 16) =
        10 ^ 11 * (J * T2) + 2 * 10 ^ 16 * (J * W) + 2 * 10 ^ 16 * J := by ring
    rw [h1] at hdft_t; omega
  have hdft_s' : (tmBluesteinDFT M).spaceOf (B, (B3, (ω, fx))) ≤
      160 * Sp + 72 * S2 + 3 * 10 ^ 9 * (J * W) := by
    have h1 : J * (10 ^ 9 * W + 10 ^ 9) = 10 ^ 9 * (J * W) + 10 ^ 9 * J := by ring
    have h160 : 160 * Tp * maxPushCount M.tm = 160 * Sp := Nat.mul_assoc _ _ _
    have h72 : 72 * T2 * maxPushCount M.tm = 72 * S2 := Nat.mul_assoc _ _ _
    rw [h1, h160, h72] at hdft_s; omega
  -- Chain the pipeline with flat combinators!
  let mCtx := TM2Spec.fst stage1DFTCtxEnc (listBitEnc natEnc)
  let mCol := TM2Spec.snd stage1DFTCtxEnc (listBitEnc natEnc)
  let mBJ := TM2Spec.comp mCtx (TM2Spec.fst nat2Enc (pairBitEnc natEnc fxComplexEnc))
  let mB := TM2Spec.comp mBJ (TM2Spec.fst natEnc natEnc)
  let mB3W := TM2Spec.comp mCtx (TM2Spec.snd nat2Enc (pairBitEnc natEnc fxComplexEnc))
  let mB3 := TM2Spec.comp mB3W (TM2Spec.fst natEnc fxComplexEnc)
  let mW := TM2Spec.comp mB3W (TM2Spec.snd natEnc fxComplexEnc)
  let mFx := TM2Spec.comp (TM2Spec.pair mBJ mCol) tmNatListToFx
  let mP1 := TM2Spec.pair mW mFx
  let mP2 := TM2Spec.pair mB3 mP1
  let mP3 := TM2Spec.pair mB mP2
  let mDFT := TM2Spec.comp mP3 (tmBluesteinDFT M)
  have hcol_l : (listBitEnc natEnc col).length ≤ Lc := le_rfl
  have ⟨hCtx_t, hCtx_s⟩ := tm_fst_ts stage1DFTCtxEnc (listBitEnc natEnc) (ctx, col) hctx_l hcol_l
  have ⟨hCol_t, hCol_s⟩ := tm_snd_ts stage1DFTCtxEnc (listBitEnc natEnc) (ctx, col) hctx_l hcol_l
  have ⟨hBJ_f_t, hBJ_f_s⟩ := tm_fst_ts nat2Enc (pairBitEnc natEnc fxComplexEnc) ctx hBJ_l hB3W_l
  have ⟨hBJ_t, hBJ_s⟩ := tm_comp_ts mCtx (TM2Spec.fst nat2Enc (pairBitEnc natEnc fxComplexEnc)) (ctx, col)
    hCtx_t hCtx_s hBJ_f_t hBJ_f_s hin_l hctx_l hBJ_l
  have ⟨hB_f_t, hB_f_s⟩ := tm_fst_ts natEnc natEnc (B, J) (show (natEnc B).length ≤ W by omega) (show (natEnc J).length ≤ W by omega)
  have ⟨hB_t, hB_s⟩ := tm_comp_ts mBJ (TM2Spec.fst natEnc natEnc) (ctx, col)
    hBJ_t hBJ_s hB_f_t hB_f_s hin_l hBJ_l (show (natEnc B).length ≤ W by omega)
  have ⟨hB3W_f_t, hB3W_f_s⟩ := tm_snd_ts nat2Enc (pairBitEnc natEnc fxComplexEnc) ctx hBJ_l hB3W_l
  have ⟨hB3W_t, hB3W_s⟩ := tm_comp_ts mCtx (TM2Spec.snd nat2Enc (pairBitEnc natEnc fxComplexEnc)) (ctx, col)
    hCtx_t hCtx_s hB3W_f_t hB3W_f_s hin_l hctx_l hB3W_l
  have ⟨hB3_f_t, hB3_f_s⟩ := tm_fst_ts natEnc fxComplexEnc (B3, ω) (show (natEnc B3).length ≤ W by omega) hω
  have ⟨hB3_t, hB3_s⟩ := tm_comp_ts mB3W (TM2Spec.fst natEnc fxComplexEnc) (ctx, col)
    hB3W_t hB3W_s hB3_f_t hB3_f_s hin_l hB3W_l (show (natEnc B3).length ≤ W by omega)
  have ⟨hW_f_t, hW_f_s⟩ := tm_snd_ts natEnc fxComplexEnc (B3, ω) (show (natEnc B3).length ≤ W by omega) hω
  have ⟨hW_t, hW_s⟩ := tm_comp_ts mB3W (TM2Spec.snd natEnc fxComplexEnc) (ctx, col)
    hB3W_t hB3W_s hW_f_t hW_f_s hin_l hB3W_l hω
  have ⟨hBJC_t, hBJC_s, hBJC_o⟩ := tm_pair_ts mBJ mCol (ctx, col) hBJ_t hBJ_s hCol_t hCol_s hin_l hBJ_l hcol_l
  have ⟨hFx_t, hFx_s⟩ := tm_comp_ts (TM2Spec.pair mBJ mCol) tmNatListToFx (ctx, col)
    hBJC_t hBJC_s hfx_t hfx_s hin_l hBJC_o hfx_l
  have ⟨hP1_t, hP1_s, hP1_o⟩ := tm_pair_ts mW mFx (ctx, col) hW_t hW_s hFx_t hFx_s hin_l hω hfx_l
  have ⟨hP2_t, hP2_s, hP2_o⟩ := tm_pair_ts mB3 mP1 (ctx, col) hB3_t hB3_s hP1_t hP1_s hin_l
    (show (natEnc B3).length ≤ W by omega) hP1_o
  have ⟨hP3_t, hP3_s, hP3_o⟩ := tm_pair_ts mB mP2 (ctx, col) hB_t hB_s hP2_t hP2_s hin_l
    (show (natEnc B).length ≤ W by omega) hP2_o
  have ⟨hDFT_t, hDFT_s⟩ := tm_comp_ts mP3 (tmBluesteinDFT M) (ctx, col)
    hP3_t hP3_s hdft_t' hdft_s' hin_l hP3_o hres_l
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mDFT (ctx, col) hCtx_t hCtx_s hDFT_t hDFT_s hin_l hctx_l hres_l
  have hTime_rhs : (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (Tp + J * (T2 + W) + Lc) =
      (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * Tp +
      (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (J * T2) +
      (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (J * W) +
      (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * Lc := by ring
  have hSpace_rhs : (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (Sp + S2 + J * W + Lc) =
      (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * Sp +
      (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * S2 +
      (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (J * W) +
      (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * Lc := by ring
  have hmul_T : 2 ^ 35 * Tp + 10 ^ 12 * (J * T2) + (500 * Cfx + 10 ^ 18) * (J * W) + (500 * Cfx + 10 ^ 6) * Lc ≤
      (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (Tp + J * (T2 + W) + Lc) := by
    rw [hTime_rhs]
    have h1 : 2 ^ 35 * Tp ≤ (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * Tp := Nat.mul_le_mul_right _ (by clear * -; omega)
    have h2 : 10 ^ 12 * (J * T2) ≤ (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (J * T2) := Nat.mul_le_mul_right _ (by clear * -; omega)
    have h3 : (500 * Cfx + 10 ^ 18) * (J * W) ≤ (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (J * W) := Nat.mul_le_mul_right _ (by clear * -; omega)
    have h4 : (500 * Cfx + 10 ^ 6) * Lc ≤ (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * Lc := Nat.mul_le_mul_right _ (by clear * -; omega)
    omega
  have hmul_S : 200 * Sp + 200 * S2 + (500 * Cfx + 10 ^ 11) * (J * W) + (500 * Cfx + 10 ^ 6) * Lc ≤
      (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (Sp + S2 + J * W + Lc) := by
    rw [hSpace_rhs]
    have h1 : 200 * Sp ≤ (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * Sp := Nat.mul_le_mul_right _ (by clear * -; omega)
    have h2 : 200 * S2 ≤ (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * S2 := Nat.mul_le_mul_right _ (by clear * -; omega)
    have h3 : (500 * Cfx + 10 ^ 11) * (J * W) ≤ (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (J * W) := Nat.mul_le_mul_right _ (by clear * -; omega)
    have h4 : (500 * Cfx + 10 ^ 6) * Lc ≤ (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * Lc := Nat.mul_le_mul_right _ (by clear * -; omega)
    omega
  have hW_JW : W ≤ J * W := Nat.le_mul_of_pos_left W hJ
  have hT_exp : (500 * Cfx + 10 ^ 18) * (J * W) = 500 * (Cfx * (J * W)) + 10 ^ 18 * (J * W) := by ring
  have hL_exp : (500 * Cfx + 10 ^ 6) * Lc = 500 * (Cfx * Lc) + 10 ^ 6 * Lc := by ring
  have hS_exp : (500 * Cfx + 10 ^ 11) * (J * W) = 500 * (Cfx * (J * W)) + 10 ^ 11 * (J * W) := by ring
  rw [hT_exp, hL_exp] at hmul_T
  rw [hS_exp, hL_exp] at hmul_S
  refine ⟨?_, ?_, hres_len, hres_el, hres_l⟩
  · unfold tmStage1DFTColStep
    change (TM2Spec.pair mCtx mDFT).timeOf (ctx, col) ≤ (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (Tp + J * (T2 + W) + Lc)
    exact le_trans hAll_t (le_trans (by omega) hmul_T)
  · unfold tmStage1DFTColStep
    change (TM2Spec.pair mCtx mDFT).spaceOf (ctx, col) ≤ (2 ^ 35 + 1000 * Cfx + 10 ^ 18) * (Sp + S2 + J * W + Lc)
    exact le_trans hAll_s (le_trans (by omega) hmul_S)

attribute [irreducible] tmStage1DFTColStep

/-! ## Section 4: `tmConvStage1Half M` and `tmConvStage1Pair M` -/

/-- Input encoding for `tmConvStage1Half M`: `((cp, (isX, isWeighted)), (ω, xs))`. -/
abbrev Stage1HalfIn := (ConvParams × (Bool × Bool)) × (FxComplex × List ℕ)
abbrev stage1HalfInEnc : Stage1HalfIn → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
    (pairBitEnc fxComplexEnc (listBitEnc natEnc))

/-- Output encoding for `tmConvStage1Half M`: `(tags, slices)` where `tags : List ℕ`
and `slices : List (List FxComplex)`. -/
abbrev Stage1HalfOut := List ℕ × List (List FxComplex)
abbrev stage1HalfOutEnc : Stage1HalfOut → List Bool :=
  pairBitEnc (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc))

/-- Fast version of `stage1HalfFn` using `natListToFxFast` and avoiding `tmFloydTransposeTyped`
when `tags = []` (`r = 0`). Agrees identically with `stage1HalfFn` whenever `P ≤ J`! -/
def stage1HalfFastFn (q : Stage1HalfIn) : Stage1HalfOut :=
  let cp := q.1.1; let isX := q.1.2.1; let isWeighted := q.1.2.2
  let ω := q.2.1; let xs := q.2.2
  let W1 := cpW1 cp; let Q := cpQ cp; let B2 := cpB2 cp; let R4 := cpR4 cp
  let P := cpP cp; let J := cpJ cp; let B := cpB cp; let B3 := cpB3 cp
  let recs := xs.map (stage1MakeRec W1 Q B2 R4 P isX isWeighted)
  let sorted := mergeSortNatPair recs
  let kv := stage1Collapse sorted
  let tags := stage1PackTags P kv
  let flatCols := stage1PackFlat P kv
  let r := tags.length
  if r = 0 then ([], List.replicate J [])
  else
    let cols := chunkExactFast r P flatCols
    let dftCols := cols.map fun col => bluesteinDFTFn (B, (B3, (ω, natListToFxFast B J col)))
    let flatDFT := dftCols.flatten
    let transDFT := matTransposeD (0, 0) r J flatDFT
    let slices := chunkExactFast J r transDFT
    (tags, slices)

lemma stage1HalfFastFn_eq_stage1HalfFn (cp : ConvParams) (isX isWeighted : Bool) (ω : FxComplex)
    (xs : List ℕ) (hP : 1 ≤ cpP cp) (hPJ : cpP cp ≤ cpJ cp) :
    stage1HalfFastFn ((cp, (isX, isWeighted)), (ω, xs)) = stage1HalfFn cp isX isWeighted ω xs := by
  dsimp only [stage1HalfFastFn, stage1HalfFn]
  set P := cpP cp; set J := cpJ cp
  set recs := xs.map (stage1MakeRec (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) P isX isWeighted)
  set sorted := mergeSortNatPair recs
  set kv := stage1Collapse sorted
  set tags := stage1PackTags P kv
  set flatCols := stage1PackFlat P kv
  set r := tags.length
  have hsort : sorted.Pairwise (fun a b => a.1 ≤ b.1) := mergeSortNatPair_sorted recs
  obtain ⟨hkv_pw, _, _⟩ := stage1Collapse_spec sorted hsort
  obtain ⟨_, _, _, hflat_len, _⟩ := stage1Pack_spec hP kv hkv_pw
  have hr_def : tags.length = r := rfl
  rw [hr_def] at hflat_len
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    have htags0 : tags = [] := List.eq_nil_of_length_eq_zero hr0
    have htrans0 : matTransposeD ((0, 0) : FxComplex) 0 J
        (((chunkExactFast 0 P flatCols).map fun col => bluesteinDFTFn (cpB cp, (cpB3 cp, (ω, natListToFx (cpB cp) J col)))).flatten) = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [matTransposeD_length]; simp
    have hchk : chunkExactFast J 0 ([] : List FxComplex) = List.replicate J [] := by
      rw [chunkExactFast_eq_chunkExact [] (by simp)]
      unfold chunkExact
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp
    rw [htags0, htrans0, hchk]
  · simp only [hr0, ↓reduceIte]
    have hmap :
        ((chunkExactFast r P flatCols).map fun col => bluesteinDFTFn (cpB cp, (cpB3 cp, (ω, natListToFxFast (cpB cp) J col)))) =
        ((chunkExactFast r P flatCols).map fun col => bluesteinDFTFn (cpB cp, (cpB3 cp, (ω, natListToFx (cpB cp) J col)))) := by
      apply List.map_congr_left
      intro col hcol
      have hcols_eq : chunkExactFast r P flatCols = chunkExact r P flatCols :=
        chunkExactFast_eq_chunkExact flatCols hflat_len
      rw [hcols_eq] at hcol
      rcases List.mem_map.mp hcol with ⟨idx, hidx, rfl⟩
      have hi := List.mem_range.mp hidx
      have hcol_len : ((flatCols.drop (idx * P)).take P).length = P := by
        rw [List.length_take, List.length_drop, hflat_len]
        have h1 : (idx + 1) * P ≤ r * P := Nat.mul_le_mul_right P (by omega)
        have h2 : (idx + 1) * P = idx * P + P := by ring
        omega
      rw [natListToFxFast_eq_natListToFx (by omega)]
    rw [hmap]

/-- Full Stage-1 half machine (`tmConvStage1Half M`): builds sparse records, merge-sorts,
collapses equal keys, packs occupied tags & columns, runs `tmBluesteinDFT M` per occupied
column, transposes via `tmFloydTransposeTyped`, and re-chunks into `J` node slices. -/
noncomputable def tmConvStage1Half
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec stage1HalfInEnc stage1HalfOutEnc stage1HalfFastFn :=
  let mLeft := TM2Spec.fst (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
    (pairBitEnc fxComplexEnc (listBitEnc natEnc))
  let mRight := TM2Spec.snd (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
    (pairBitEnc fxComplexEnc (listBitEnc natEnc))
  let mCp := TM2Spec.comp mLeft (TM2Spec.fst convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
  let mFlags := TM2Spec.comp mLeft (TM2Spec.snd convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
  let mOmega := TM2Spec.comp mRight (TM2Spec.fst fxComplexEnc (listBitEnc natEnc))
  let mXs := TM2Spec.comp mRight (TM2Spec.snd fxComplexEnc (listBitEnc natEnc))
  let mW1 := TM2Spec.comp mCp tmCpW1
  let mQ := TM2Spec.comp mCp tmCpQ
  let mB2 := TM2Spec.comp mCp tmCpB2
  let mR4 := TM2Spec.comp mCp tmCpR4
  let mP := TM2Spec.comp mCp tmCpP
  let mJ := TM2Spec.comp mCp tmCpJ
  let mB := TM2Spec.comp mCp tmCpB
  let mB3 := TM2Spec.comp mCp tmCpB3
  -- Build `Stage1RecCtx = (((W1, Q), (B2, R4)), (P, (isX, isW)))` and run `tmStage1MakeRecs M`.
  let mRecCtx := TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mW1 mQ) (TM2Spec.pair mB2 mR4))
    (TM2Spec.pair mP mFlags)
  let mRecs := TM2Spec.comp (TM2Spec.pair mRecCtx mXs) (tmStage1MakeRecs M)
  let mSorted := TM2Spec.comp mRecs tmMergeSortNatPair
  let mKv := TM2Spec.comp mSorted tmStage1Collapse
  let mTags := TM2Spec.comp (TM2Spec.pair mP mKv) tmStage1PackTags
  let mFlatCols := TM2Spec.comp (TM2Spec.pair mP mKv) tmStage1PackFlat
  let mR := TM2Spec.comp mTags (tmListLen natEnc)
  let mIsZero := TM2Spec.comp (TM2Spec.pair mR (TM2Spec.const stage1HalfInEnc natEnc 0)) tmNatEq
  -- Branch `r = 0`: `([], List.replicate J [])`
  let mEmptyOut := TM2Spec.pair
    (TM2Spec.const stage1HalfInEnc (listBitEnc natEnc) [])
    (TM2Spec.comp (TM2Spec.pair mJ (TM2Spec.const stage1HalfInEnc (listBitEnc fxComplexEnc) []))
      (tmReplicate (listBitEnc fxComplexEnc)))
  -- Branch `r ≥ 1`: chunk → DFT cols → flatten → Floyd transpose → re-chunk
  let mCols := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR mP) mFlatCols) (tmListChunkFast natEnc M)
  let mDFTCtx := TM2Spec.pair (TM2Spec.pair mB mJ) (TM2Spec.pair mB3 mOmega)
  let mDFTCols := TM2Spec.comp (TM2Spec.pair mDFTCtx mCols)
    (tmListScanMap stage1DFTCtxEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc) _ (tmStage1DFTColStep M))
  let mFlatDFT := TM2Spec.comp mDFTCols (tmListFlatten fxComplexEnc)
  let mTrans := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR mJ) mFlatDFT)
    (tmFloydTransposeTyped fxComplexEnc (0, 0) M)
  let mSlices := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mJ mR) mTrans) (tmListChunkFast fxComplexEnc M)
  let mNonEmptyOut := TM2Spec.pair mTags mSlices
  tmSpecCongr (TM2Spec.cond mIsZero mEmptyOut mNonEmptyOut) (fun q => by
    dsimp only [stage1HalfFastFn]
    have hscan := listScanMap_constState_eq
      (fun (ctx : Stage1DFTCtx) (col : List ℕ) =>
        bluesteinDFTFn (ctx.1.1, (ctx.2.1, (ctx.2.2, natListToFxFast ctx.1.1 ctx.1.2 col))))
      ((cpB q.1.1, cpJ q.1.1), (cpB3 q.1.1, q.2.1))
    by_cases hr0 : (stage1PackTags (cpP q.1.1) (stage1Collapse (mergeSortNatPair
        (q.2.2.map (stage1MakeRec (cpW1 q.1.1) (cpQ q.1.1) (cpB2 q.1.1) (cpR4 q.1.1) (cpP q.1.1)
          q.1.2.1 q.1.2.2))))).length = 0
    · simp only [hr0, decide_true, ↓reduceIte]
    · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hscan])

private lemma stage1PackFlat_mem_le_sum {P : ℕ} (hP : 1 ≤ P)
    (sorted : List (ℕ × ℕ)) (hsort : sorted.Pairwise (fun a b => a.1 ≤ b.1))
    {a : ℕ} (ha : a ∈ stage1PackFlat P (stage1Collapse sorted)) :
    a ≤ (sorted.map Prod.snd).sum := by
  set kv := stage1Collapse sorted
  set tags := stage1PackTags P kv
  set flatCols := stage1PackFlat P kv
  have hkv_pw : kv.Pairwise (fun x y => x.1 < y.1) := (stage1Collapse_spec sorted hsort).1
  have hpack := stage1Pack_spec hP kv hkv_pw
  have hflat_len : flatCols.length = tags.length * P := hpack.2.2.2.1
  rcases List.mem_iff_getElem.mp ha with ⟨idx, hidx, rfl⟩
  have hget : flatCols[idx] = flatCols.getD idx 0 := by simp [List.getD_eq_getElem?_getD, hidx]
  rw [hget]
  have hi_lt : idx / P < tags.length := by
    rw [hflat_len] at hidx; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj_lt : idx % P < P := Nat.mod_lt _ hP
  have hdivmod : idx / P * P + idx % P = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx P
  rw [← hdivmod, hpack.2.2.2.2 (idx / P) hi_lt (idx % P) hj_lt]
  rw [(stage1Collapse_spec sorted hsort).2.2 (tags.getD (idx / P) 0 * P + idx % P)]
  unfold kvSumForKey
  have hle_sum : ∀ l : List (ℕ × ℕ),
      (l.map fun p => if p.1 = tags.getD (idx / P) 0 * P + idx % P then p.2 else 0).sum ≤
      (l.map Prod.snd).sum := fun l => by
    induction l with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega
  exact hle_sum sorted

attribute [local irreducible] tmFloydTransposeTyped tmReplicate tmListFlatten
  tmMergeSortNatPair tmListScanMap tmListLen tmNatEq
  TM2Spec.cond TM2Spec.comp TM2Spec.pair TM2Spec.fst TM2Spec.snd TM2Spec.const TM2Spec.id

set_option maxHeartbeats 2000000 in
/-- **Complexity & Output Bounds for `tmConvStage1Half M` (Lemma 9 Stage 1):**
Given parameter width `W` covering `cp`, `B`, `B3`, `ω`, `B2 * R4`, `|xs|` elements, and chirp values,
let `r = (stage1HalfFn ...).1.length` (`≤ ρ(W3)`), `N = xs.length`,
`L_N = Nat.log 2 (N + 1) + 2`, `L_rJ = Nat.log 2 (J + 1) + Nat.log 2 (r + 1) + 2`:
- Time: `O((r + 1) * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (2 * W) + W) * L_rJ) +
    (N + 1) * (L_N * W^2 + mulTimeBound M (24 * W)))`
- Space: `O((r + 1) * J * W + mulTimeBound M (3 * J * B3) * maxPushCount M.tm +
    mulTimeBound M (24 * W) * maxPushCount M.tm + (N + 1) * W)` -/
theorem tmConvStage1Half_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (isX isWeighted : Bool) (ω : FxComplex) (xs : List ℕ) (W : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ cpB2 cp → 1 ≤ cpP cp → cpP cp ≤ cpJ cp →
      (convParamsEnc cp).length + cpB cp + cpB3 cp + cpS cp + cpB2 cp * cpR4 cp + 100 ≤ W →
      3 * cpB3 cp + 14 ≤ W →
      (fxComplexEnc ω).length ≤ W →
      (∀ x ∈ xs, (natEnc x).length ≤ W) →
      (∀ x ∈ xs, x < cpP cp * cpB2 cp * cpW3 cp) →
      2 * (cpB cp + (natEnc (if isWeighted then (xs.map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum else xs.length)).length) + 10 ≤ W →
      (∀ j < 2 * cpJ cp, (fxComplexEnc (chirpState (cpB cp) ω j).1).length ≤ W ∧
        (fxComplexEnc (chirpState (cpB cp) ω j).2).length ≤ W) →
      let q : Stage1HalfIn := ((cp, (isX, isWeighted)), (ω, xs))
      let res := stage1HalfFastFn q
      let r := res.1.length
      let J := cpJ cp
      let B3 := cpB3 cp
      let N := xs.length
      let L_N := Nat.log 2 (N + 1) + 2
      let L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (r + 1) + 2
      (tmConvStage1Half M).timeOf q ≤
        C * ((r + 1) * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (2 * W) + W) * L_rJ) +
          (N + 1) * (L_N * W ^ 2 + mulTimeBound M (48 * W))) ∧
      (tmConvStage1Half M).spaceOf q ≤
        C * ((r + 1) * J * W + mulTimeBound M (3 * J * B3) * maxPushCount M.tm +
          mulTimeBound M (48 * W) * maxPushCount M.tm + (N + 1) * W) ∧
      res = stage1HalfFn cp isX isWeighted ω xs ∧
      res.2.length = J ∧
      (∀ sl ∈ res.2, sl.length = r ∧ ∀ z ∈ sl, (fxComplexEnc z).length ≤ 12 * W + 18) ∧
      (∀ t ∈ res.1, (natEnc t).length ≤ 24 * W) ∧
      (stage1HalfOutEnc res).length ≤ C * ((r + 1) * J * W) := by
  obtain ⟨Cmr, hCmr⟩ := tmStage1MakeRecs_bounds M
  obtain ⟨Ccol, hCcol⟩ := tmStage1Collapse_bounds
  obtain ⟨Cpt, hCpt⟩ := tmStage1PackTags_bounds
  obtain ⟨Cpf, hCpf⟩ := tmStage1PackFlat_bounds
  obtain ⟨CchkN, hCchkN⟩ := hasTSOOn_tmListChunkFast natEnc M
  obtain ⟨CchkF, hCchkF⟩ := hasTSOOn_tmListChunkFast fxComplexEnc M
  obtain ⟨Cdft, hCdft⟩ := tmStage1DFTColStep_bounds M
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten fxComplexEnc
  obtain ⟨Ctr, hCtr⟩ := hasTSOOn_tmFloydTransposeTyped fxComplexEnc ((0, 0) : FxComplex) M
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate (listBitEnc fxComplexEnc)
  obtain ⟨Cj, hCj⟩ := hasTSO_tmCpJ
  obtain ⟨Cw1, hCw1⟩ := isLinM_tmCpW1; obtain ⟨Cq, hCq⟩ := isLinM_tmCpQ
  obtain ⟨Cb2, hCb2⟩ := isLinM_tmCpB2; obtain ⟨Cr4, hCr4⟩ := isLinM_tmCpR4
  obtain ⟨Cp, hCp⟩ := isLinM_tmCpP; obtain ⟨Cb, hCb⟩ := isLinM_tmCpB
  obtain ⟨Cb3, hCb3⟩ := isLinM_tmCpB3
  let Cbase := Cmr + Ccol + Cpt + Cpf + CchkN + CchkF + Cdft + Cfl + Ctr + Crep +
    Cj + Cw1 + Cq + Cb2 + Cr4 + Cp + Cb + Cb3 + 1
  refine ⟨10 ^ 12 * Cbase, fun cp isX isW ω xs W hW1 hQ hB2 hP hPJ hW hB3W hω hxs hxs_lt hSumW hch => ?_⟩
  set q : Stage1HalfIn := ((cp, (isX, isW)), (ω, xs))
  set W1 := cpW1 cp; set Q := cpQ cp; set B2 := cpB2 cp; set R4 := cpR4 cp
  set P := cpP cp; set J := cpJ cp; set B := cpB cp; set B3 := cpB3 cp
  set N := xs.length
  have hJ1 : 1 ≤ J := by dsimp only [J, cpJ]; exact Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * W := Nat.mul_le_mul_left W (by omega)
      _ = W ^ 2 := (sq W).symm
  -- Bit-length bounds on all parameters in `cp`.
  have hcp_l : (convParamsEnc cp).length ≤ W := by omega
  have hcp_parts_raw : (natEnc W1).length + (natEnc Q).length + (natEnc B2).length + (natEnc R4).length +
      (natEnc P).length + (natEnc (cpS cp)).length + (natEnc B).length + (natEnc B3).length ≤
      (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, W1, Q, B2, R4, P, B, B3,
      cpW1, cpQ, cpB2, cpR4, cpP, cpS, cpB, cpB3]
    simp only [pairBitEnc_length]; omega
  have hcp_parts : (natEnc W1).length + (natEnc Q).length + (natEnc B2).length + (natEnc R4).length +
      (natEnc P).length + (natEnc (cpS cp)).length + (natEnc B).length + (natEnc B3).length ≤ W := by omega
  have hJ_l_raw : (natEnc J).length ≤ cpS cp + 1 := by
    dsimp only [J, cpJ]; rw [natEnc_length, Nat.size_pow]
  have hJ_l : (natEnc J).length ≤ W := by omega
  -- Intermediate pure values along the pipeline.
  set recCtx : Stage1RecCtx := (((W1, Q), (B2, R4)), (P, (isX, isW)))
  set recs := xs.map (stage1MakeRec W1 Q B2 R4 P isX isW)
  set sorted := mergeSortNatPair recs
  set kv := stage1Collapse sorted
  set tags := stage1PackTags P kv
  set flatCols := stage1PackFlat P kv
  set r := tags.length
  have heq_fn : stage1HalfFastFn q = stage1HalfFn cp isX isW ω xs :=
    stage1HalfFastFn_eq_stage1HalfFn cp isX isW ω xs hP hPJ
  have hr_eq : (stage1HalfFastFn q).1.length = r := by
    change (if r = 0 then ([], List.replicate J []) else (tags, _)).1.length = r
    split_ifs with h
    · simp [h]
    · rfl
  set L_N := Nat.log 2 (N + 1) + 2
  set L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (r + 1) + 2
  have hLN2 : 2 ≤ L_N := by omega
  have hLrJ2 : 2 ≤ L_rJ := by omega
  -- Master time/space budgets `BT`, `BS` so every intermediate step collapses linearly.
  set Tp := mulTimeBound M (3 * J * B3)
  set T2 := mulTimeBound M (2 * W)
  set T24 := mulTimeBound M (48 * W)
  set Sp := Tp * maxPushCount M.tm
  set S24 := T24 * maxPushCount M.tm
  have hT2_24 : T2 ≤ T24 := mulTimeBound_mono M (by omega)
  have hS2_24 : T2 * maxPushCount M.tm ≤ S24 := Nat.mul_le_mul_right _ hT2_24
  set BT := (r + 1) * (Tp + J * (T2 + W) * L_rJ) + (N + 1) * (L_N * W ^ 2 + T24)
  set BS := (r + 1) * J * W + Sp + S24 + (N + 1) * W
  have hNW_BS : (N + 1) * W ≤ BS := by omega
  have hrJW_BS : (r + 1) * J * W ≤ BS := by omega
  have hW_BS : W ≤ BS := by
    have : W ≤ (N + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
  have h1_BS : 1 ≤ BS := by omega
  have hJW_BS : J * W ≤ BS := by
    have : J * W ≤ (r + 1) * (J * W) := Nat.le_mul_of_pos_left _ (by omega)
    have : (r + 1) * (J * W) = (r + 1) * J * W := by ring
    omega
  have hNW_BT : (N + 1) * W ≤ BT := by
    have ha : W ≤ L_N * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (by omega))
    have hb : (N + 1) * W ≤ (N + 1) * (L_N * W ^ 2 + T24) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hrJWL_BT : (r + 1) * J * W * L_rJ ≤ BT := by
    have ha : J * W * L_rJ ≤ J * (T2 + W) * L_rJ :=
      Nat.mul_le_mul_right L_rJ (Nat.mul_le_mul_left J (Nat.le_add_left W T2))
    have hb : (r + 1) * (J * W * L_rJ) ≤ (r + 1) * (Tp + J * (T2 + W) * L_rJ) :=
      Nat.mul_le_mul_left _ (le_trans ha (Nat.le_add_left _ _))
    have hc : (r + 1) * J * W * L_rJ = (r + 1) * (J * W * L_rJ) := by ring
    omega
  have hrJT2L_BT : (r + 1) * J * T2 * L_rJ ≤ BT := by
    have ha : J * T2 * L_rJ ≤ J * (T2 + W) * L_rJ :=
      Nat.mul_le_mul_right L_rJ (Nat.mul_le_mul_left J (Nat.le_add_right T2 W))
    have hb : (r + 1) * (J * T2 * L_rJ) ≤ (r + 1) * (Tp + J * (T2 + W) * L_rJ) :=
      Nat.mul_le_mul_left _ (le_trans ha (Nat.le_add_left _ _))
    have hc : (r + 1) * J * T2 * L_rJ = (r + 1) * (J * T2 * L_rJ) := by ring
    omega
  have hrJW_BT : (r + 1) * J * W ≤ BT :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) hrJWL_BT
  have hW_BT : W ≤ BT := by
    have : W ≤ (N + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
  have h1_BT : 1 ≤ BT := by omega
  have hJW_BT : J * W ≤ BT := by
    have : J * W ≤ (r + 1) * J * W := by
      calc J * W = 1 * (J * W) := (one_mul _).symm
        _ ≤ (r + 1) * (J * W) := Nat.mul_le_mul_right _ (by omega)
        _ = (r + 1) * J * W := by ring
    omega
  -- Input bit-lengths
  have hxs_l : (listBitEnc natEnc xs).length ≤ 3 * ((N + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W xs hxs
    calc (listBitEnc natEnc xs).length ≤ N * (2 * W + 2) := h1
      _ ≤ (N + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((N + 1) * W) := by ring
  have hflags_l : (pairBitEnc boolBitEnc boolBitEnc (isX, isW)).length = 5 := by
    rw [pairBitEnc_length]; rfl
  have hLeft_l : (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc) (cp, (isX, isW))).length ≤ 3 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hRight_l : (pairBitEnc fxComplexEnc (listBitEnc natEnc) (ω, xs)).length ≤ 6 * ((N + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only
    have : W ≤ (N + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
  have hIn_l : (stage1HalfInEnc q).length ≤ 14 * ((N + 1) * W) := by
    dsimp only [stage1HalfInEnc, q]; rw [pairBitEnc_length]; dsimp only
    have : W ≤ (N + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
  -- 1. MakeRecs bounds
  have hrecCtx_l : (stage1RecCtxEnc recCtx).length ≤ 10 * W := by
    dsimp only [stage1RecCtxEnc, recCtx, nat4Enc, nat2Enc]; simp only [pairBitEnc_length]
    have hb1 : (boolBitEnc isX).length = 1 := rfl
    have hb2 : (boolBitEnc isW).length = 1 := rfl
    omega
  have hmr_b := hCmr recCtx xs W hB2 hxs
  dsimp only at hmr_b
  set S_mr := (stage1RecCtxEnc recCtx).length + W + 1
  have hS_mr_le : S_mr ≤ 12 * W := by omega
  have h4Smr : 4 * S_mr ≤ 48 * W := by omega
  have hWv_le : B2 * R4 + 1 ≤ W := by omega
  have hrecs_len : recs.length = N := List.length_map ..
  have hrecs_l : (listBitEnc nat2Enc recs).length ≤ 14 * Cmr * ((N + 1) * W) := by
    have h1 : N * (S_mr + (B2 * R4 + 1)) ≤ 14 * ((N + 1) * W) := by
      calc N * (S_mr + (B2 * R4 + 1)) ≤ (N + 1) * (14 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 14 * ((N + 1) * W) := by ring
    calc (listBitEnc nat2Enc recs).length ≤ Cmr * (N * (S_mr + (B2 * R4 + 1))) := hmr_b.2.2.1
      _ ≤ Cmr * (14 * ((N + 1) * W)) := Nat.mul_le_mul_left Cmr h1
      _ = 14 * Cmr * ((N + 1) * W) := by ring
  have hrecs_el : ∀ p ∈ recs, (natEnc p.1).length ≤ 48 * W + 2 ∧ (natEnc p.2).length ≤ W + 1 := fun p hp => by
    have h1 := hmr_b.2.2.2 p hp; dsimp only [recCtx] at h1; omega
  have hrecs_l_tight : (listBitEnc nat2Enc recs).length ≤ 200 * ((N + 1) * W) := by
    have h1' := listBitEnc_length_le_uniform nat2Enc (97 * W + 7) recs (fun p hp => by
      have := hrecs_el p hp; dsimp only [nat2Enc]; rw [pairBitEnc_length]; omega)
    rw [hrecs_len] at h1'
    calc (listBitEnc nat2Enc recs).length ≤ N * (2 * (97 * W + 7) + 2) := h1'
      _ ≤ (N + 1) * (200 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 200 * ((N + 1) * W) := by ring
  have hmr_t : (tmStage1MakeRecs M).timeOf (recCtx, xs) ≤ 150 * Cmr * BT := by
    have hsq : S_mr ^ 2 ≤ 144 * W ^ 2 := by
      calc S_mr ^ 2 ≤ (12 * W) ^ 2 := Nat.pow_le_pow_left hS_mr_le 2
        _ = 144 * W ^ 2 := by ring
    have htm : mulTimeBound M (4 * S_mr) ≤ T24 := mulTimeBound_mono M h4Smr
    have hsum : S_mr ^ 2 + mulTimeBound M (4 * S_mr) + (B2 * R4 + 1) ≤ 150 * (L_N * W ^ 2 + T24) := by
      have : W ^ 2 ≤ L_N * W ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc (tmStage1MakeRecs M).timeOf (recCtx, xs)
        ≤ Cmr * ((N + 1) * (S_mr ^ 2 + mulTimeBound M (4 * S_mr) + (B2 * R4 + 1))) := hmr_b.1
      _ ≤ Cmr * ((N + 1) * (150 * (L_N * W ^ 2 + T24))) := Nat.mul_le_mul_left Cmr (Nat.mul_le_mul_left _ hsum)
      _ = 150 * Cmr * ((N + 1) * (L_N * W ^ 2 + T24)) := by ring
      _ ≤ 150 * Cmr * BT := Nat.mul_le_mul_left _ (by omega)
  have hmr_s : (tmStage1MakeRecs M).spaceOf (recCtx, xs) ≤ 16 * Cmr * BS := by
    have hsm : mulTimeBound M (4 * S_mr) * maxPushCount M.tm ≤ S24 :=
      Nat.mul_le_mul_right _ (mulTimeBound_mono M h4Smr)
    have h1 : (N + 1) * (S_mr + (B2 * R4 + 1)) + mulTimeBound M (4 * S_mr) * maxPushCount M.tm ≤ 16 * BS := by
      have ha : (N + 1) * (S_mr + (B2 * R4 + 1)) ≤ 14 * ((N + 1) * W) := by
        calc (N + 1) * (S_mr + (B2 * R4 + 1)) ≤ (N + 1) * (14 * W) := Nat.mul_le_mul_left _ (by omega)
          _ = 14 * ((N + 1) * W) := by ring
      omega
    calc (tmStage1MakeRecs M).spaceOf (recCtx, xs)
        ≤ Cmr * ((N + 1) * (S_mr + (B2 * R4 + 1)) + mulTimeBound M (4 * S_mr) * maxPushCount M.tm) := hmr_b.2.1
      _ ≤ Cmr * (16 * BS) := Nat.mul_le_mul_left Cmr h1
      _ = 16 * Cmr * BS := by ring
  -- 2. MergeSort bounds
  have hperm : sorted.Perm recs := mergeSortNatPair_perm recs
  have hsort : sorted.Pairwise (fun a b => a.1 ≤ b.1) := mergeSortNatPair_sorted recs
  have hsorted_len : sorted.length = N := by rw [hperm.length_eq, hrecs_len]
  have hsorted_el : ∀ p ∈ sorted, (natEnc p.1).length ≤ 48 * W + 2 ∧ (natEnc p.2).length ≤ W + 1 :=
    fun p hp => hrecs_el p (hperm.subset hp)
  have hsorted_l : (listBitEnc nat2Enc sorted).length ≤ 200 * ((N + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform nat2Enc (97 * W + 7) sorted (fun p hp => by
      have := hsorted_el p hp; dsimp only [nat2Enc]; rw [pairBitEnc_length]; omega)
    rw [hsorted_len] at h1
    calc (listBitEnc nat2Enc sorted).length ≤ N * (2 * (97 * W + 7) + 2) := h1
      _ ≤ (N + 1) * (200 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 200 * ((N + 1) * W) := by ring
  have hms_t : tmMergeSortNatPair.timeOf recs ≤ 120000 * BT := by
    have h0 := tmMergeSortNatPair_timeOf_le recs
    have hmk : maxKeyBitsRec (recs.map fun p => (p.1, natEnc p.2)) ≤ 48 * W + 2 := by
      have hfold : ∀ (l : List (ℕ × List Bool)) (acc : ℕ), (∀ x ∈ l, (natEnc x.1).length ≤ 48 * W + 2) →
          l.foldl (fun a x => max a (natEnc x.1).length) acc ≤ max acc (48 * W + 2) := by
        intro l; induction l with
        | nil => intro acc _; simp
        | cons x rest ih =>
          intro acc hx
          simp only [List.foldl_cons]
          have h1 := ih (max acc (natEnc x.1).length) (fun y hy => hx y (List.mem_cons_of_mem x hy))
          have h2 := hx x (List.mem_cons_self ..)
          omega
      have h1 := hfold (recs.map fun p => (p.1, natEnc p.2)) 0 (fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact (hrecs_el p hp).1)
      simpa [maxKeyBitsRec] using h1
    have h1 : (listBitEnc nat2Enc recs).length + recs.length * (maxKeyBitsRec (recs.map fun p => (p.1, natEnc p.2)) + 1) + 1 ≤
        260 * ((N + 1) * W) := by
      rw [hrecs_len]
      have ha : N * (maxKeyBitsRec (recs.map fun p => (p.1, natEnc p.2)) + 1) ≤ (N + 1) * (50 * W) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hb : (N + 1) * (50 * W) = 50 * ((N + 1) * W) := by ring
      have hc : 1 ≤ (N + 1) * W := Nat.mul_pos (by omega) (by omega)
      omega
    have h2 : Nat.log 2 (recs.length + 1) + 2 ≤ L_N := by rw [hrecs_len]
    calc tmMergeSortNatPair.timeOf recs
        ≤ 400 * L_N * (260 * ((N + 1) * W)) :=
          le_trans h0 (Nat.mul_le_mul (Nat.mul_le_mul_left 400 h2) h1)
      _ = 104000 * ((N + 1) * (L_N * W)) := by ring
      _ ≤ 104000 * ((N + 1) * (L_N * W ^ 2 + T24)) :=
          Nat.mul_le_mul_left 104000 (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left L_N hW_sq) (Nat.le_add_right _ _)))
      _ ≤ 120000 * BT := le_trans (Nat.mul_le_mul_left 104000 (by omega)) (Nat.mul_le_mul_right BT (by clear * -; omega))
  have hms_s : tmMergeSortNatPair.spaceOf recs ≤ 2600 * BS := by
    have h0 := tmMergeSortNatPair_spaceOf_le recs
    omega
  -- 3. Collapse bounds
  have hsum_sorted : (sorted.map Prod.snd).sum =
      if isW then (xs.map fun x => 2 ^ (R4 * ((x / (Q * W1)) % B2))).sum else xs.length := by
    rw [(hperm.map Prod.snd).sum_eq]
    dsimp only [recs]; rw [List.map_map]
    cases isW
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : (List.map (Prod.snd ∘ stage1MakeRec W1 Q B2 R4 P isX false) xs) = List.replicate xs.length 1 := by
        apply List.ext_getElem (by simp) fun i hi1 hi2 => by simp [stage1MakeRec]
      rw [this, List.sum_replicate, smul_eq_mul, mul_one]
    · simp only [↓reduceIte]; congr 1
  have hBv_le : (natEnc (sorted.map Prod.snd).sum).length ≤ W := by
    rw [hsum_sorted]
    have hS' : 2 * (B + (natEnc (if isW then (xs.map fun x => 2 ^ (R4 * ((x / (Q * W1)) % B2))).sum else xs.length)).length) + 10 ≤ W := hSumW
    omega
  have hcol_b := hCcol sorted (48 * W + 2) W (fun p hp => (hsorted_el p hp).1) hBv_le
  dsimp only at hcol_b
  rw [hsorted_len] at hcol_b
  have hcol_t : tmStage1Collapse.timeOf sorted ≤ 50 * Ccol * BT := by
    have h1 : (N + 1) * (48 * W + 2 + W + 1) ≤ 50 * ((N + 1) * W) := by
      calc (N + 1) * (48 * W + 2 + W + 1) ≤ (N + 1) * (50 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 50 * ((N + 1) * W) := by ring
    calc tmStage1Collapse.timeOf sorted ≤ Ccol * ((N + 1) * (48 * W + 2 + W + 1)) := hcol_b.1
      _ ≤ Ccol * (50 * ((N + 1) * W)) := Nat.mul_le_mul_left Ccol h1
      _ = 50 * Ccol * ((N + 1) * W) := by ring
      _ ≤ 50 * Ccol * BT := Nat.mul_le_mul_left _ hNW_BT
  have hcol_s : tmStage1Collapse.spaceOf sorted ≤ 50 * Ccol * BS := by
    have h1 : (N + 1) * (48 * W + 2 + W + 1) ≤ 50 * ((N + 1) * W) := by
      calc (N + 1) * (48 * W + 2 + W + 1) ≤ (N + 1) * (50 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 50 * ((N + 1) * W) := by ring
    calc tmStage1Collapse.spaceOf sorted ≤ Ccol * ((N + 1) * (48 * W + 2 + W + 1)) := hcol_b.2.1
      _ ≤ Ccol * (50 * ((N + 1) * W)) := Nat.mul_le_mul_left Ccol h1
      _ = 50 * Ccol * ((N + 1) * W) := by ring
      _ ≤ 50 * Ccol * BS := Nat.mul_le_mul_left _ hNW_BS
  have hkv_len : kv.length ≤ N := hcol_b.2.2.1
  have hkv_el : ∀ p ∈ kv, (natEnc p.1).length ≤ 48 * W + 2 ∧ (natEnc p.2).length ≤ W := hcol_b.2.2.2.1
  have hkv_l : (listBitEnc nat2Enc kv).length ≤ 310 * ((N + 1) * W) := by
    calc (listBitEnc nat2Enc kv).length ≤ N * (6 * (48 * W + 2 + W + 1)) := hcol_b.2.2.2.2
      _ ≤ (N + 1) * (310 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 310 * ((N + 1) * W) := by ring
  -- 4. PackTags & PackFlat bounds
  have hpt_b := hCpt P kv (48 * W + 2) W hkv_el
  have hpf_b := hCpf P kv (48 * W + 2) W hkv_el
  dsimp only at hpt_b hpf_b
  obtain ⟨hkv_pw, hkv_m', _⟩ := stage1Collapse_spec sorted hsort
  obtain ⟨_, htags_mem, _, hflat_len, _⟩ := stage1Pack_spec hP kv hkv_pw
  have hr_def : tags.length = r := rfl
  rw [hr_def] at hflat_len
  have hW_pk : (natEnc P).length + (48 * W + 2) + W + 1 ≤ 51 * W := by omega
  have hpt_t : tmStage1PackTags.timeOf (P, kv) ≤ 2601 * Cpt * BT := by
    have h1 : (kv.length + 1) * ((natEnc P).length + (48 * W + 2) + W + 1) ^ 2 ≤ 2601 * ((N + 1) * W ^ 2) := by
      calc (kv.length + 1) * _ ≤ (N + 1) * (51 * W) ^ 2 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hW_pk 2)
        _ = 2601 * ((N + 1) * W ^ 2) := by ring
    have h2 : (N + 1) * W ^ 2 ≤ BT := by
      have ha : W ^ 2 ≤ L_N * W ^ 2 + T24 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _)
      have hb : (N + 1) * W ^ 2 ≤ (N + 1) * (L_N * W ^ 2 + T24) := Nat.mul_le_mul_left _ ha
      omega
    calc tmStage1PackTags.timeOf (P, kv) ≤ Cpt * (2601 * ((N + 1) * W ^ 2)) :=
          le_trans hpt_b.1 (Nat.mul_le_mul_left Cpt h1)
      _ = 2601 * Cpt * ((N + 1) * W ^ 2) := by ring
      _ ≤ 2601 * Cpt * BT := Nat.mul_le_mul_left _ h2
  have hpt_s : tmStage1PackTags.spaceOf (P, kv) ≤ 51 * Cpt * BS := by
    have h1 : (kv.length + 1) * ((natEnc P).length + (48 * W + 2) + W + 1) ≤ 51 * ((N + 1) * W) := by
      calc (kv.length + 1) * _ ≤ (N + 1) * (51 * W) := Nat.mul_le_mul (by omega) hW_pk
        _ = 51 * ((N + 1) * W) := by ring
    calc tmStage1PackTags.spaceOf (P, kv) ≤ Cpt * (51 * ((N + 1) * W)) :=
          le_trans hpt_b.2.1 (Nat.mul_le_mul_left Cpt h1)
      _ = 51 * Cpt * ((N + 1) * W) := by ring
      _ ≤ 51 * Cpt * BS := Nat.mul_le_mul_left _ hNW_BS
  have htags_lt : ∀ t ∈ tags, t < Q * W1 := by
    intro t ht
    obtain ⟨⟨k, v⟩, hkv_m, hkt⟩ := htags_mem t ht
    obtain ⟨⟨k', v'⟩, hv', hk'eq⟩ := hkv_m' (k, v) hkv_m
    dsimp only at hkt hk'eq; subst hk'eq
    have hmem_r : (k', v') ∈ recs := hperm.mem_iff.mp hv'
    rcases List.mem_map.mp hmem_r with ⟨x, hx, hxeq⟩
    have hkeq : k' = (stage1MakeRec W1 Q B2 R4 P isX isW x).1 := (Prod.mk.inj hxeq).1.symm
    have hlt_x := hxs_lt x hx
    rw [← hkt, hkeq]; dsimp only [stage1MakeRec]
    have hdiv_lt : x / (Q * W1) / B2 < P := by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos hQ hW1) hB2)]
      have hlt_x' : x < P * B2 * (Q * W1) := hlt_x
      have : P * (Q * W1 * B2) = P * B2 * (Q * W1) := by ring
      omega
    rw [Nat.mul_comm _ P, Nat.mul_add_div hP, Nat.div_eq_of_lt hdiv_lt, add_zero]
    exact stage1Tag_lt hW1 (Nat.mod_lt x (Nat.mul_pos hQ hW1))
  have htags_el : ∀ t ∈ tags, (natEnc t).length ≤ 24 * W := fun t ht => by
    have h1 := natEnc_length_mono (le_of_lt (htags_lt t ht))
    have h2 := natEnc_length_mul_le Q W1
    omega
  have htags_l : (listBitEnc natEnc tags).length ≤ 50 * ((r + 1) * J * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc (24 * W) tags htags_el
    have h2 : r * (2 * (24 * W) + 2) ≤ 50 * ((r + 1) * J * W) := by
      calc r * (2 * (24 * W) + 2) ≤ (r + 1) * (50 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 50 * ((r + 1) * W) := by ring
        _ ≤ 50 * ((r + 1) * J * W) := Nat.mul_le_mul_left 50 (by
            calc (r + 1) * W = (r + 1) * 1 * W := by ring
              _ ≤ (r + 1) * J * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hJ1))
    rw [hr_def] at h1; omega
  have hr_len : (natEnc r).length ≤ W := by
    have hr_le : r ≤ Q * W1 := by
      have hpw := (stage1Pack_spec hP kv hkv_pw).1
      have hsub : ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ a ∈ l, a < Q * W1) → l.length ≤ Q * W1 := by
        intro l hpwl hlt
        have hnd : l.Nodup := hpwl.imp (fun h => Nat.ne_of_lt h)
        have h1 : l.toFinset.card ≤ (Finset.range (Q * W1)).card :=
          Finset.card_le_card (fun a ha => Finset.mem_range.mpr (hlt a (List.mem_toFinset.mp ha)))
        rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at h1; exact h1
      exact hsub tags hpw htags_lt
    have h1 := natEnc_length_mono hr_le
    have h2 := natEnc_length_mul_le Q W1
    omega
  have hflat_len_le : flatCols.length ≤ r * J := by rw [hflat_len]; exact Nat.mul_le_mul_left r hPJ
  have hflat_el : ∀ x ∈ flatCols, (natEnc x).length ≤ W := hpf_b.2.2.1
  have hflat_l : (listBitEnc natEnc flatCols).length ≤ 3 * ((r + 1) * J * W) := by
    calc (listBitEnc natEnc flatCols).length ≤ flatCols.length * (2 * W + 2) := hpf_b.2.2.2
      _ ≤ (r * J) * (3 * W) := Nat.mul_le_mul hflat_len_le (by omega)
      _ ≤ ((r + 1) * J) * (3 * W) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right J (by omega))
      _ = 3 * ((r + 1) * J * W) := by ring
  have hpf_t : tmStage1PackFlat.timeOf (P, kv) ≤ 2700 * Cpf * BT := by
    have h1 : (kv.length + 1) * ((natEnc P).length + (48 * W + 2) + W + 1) ^ 2 ≤ 2601 * ((N + 1) * W ^ 2) := by
      calc (kv.length + 1) * _ ≤ (N + 1) * (51 * W) ^ 2 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hW_pk 2)
        _ = 2601 * ((N + 1) * W ^ 2) := by ring
    have h2 : (flatCols.length + 1) * ((natEnc P).length + (48 * W + 2) + W + 1) ≤ 51 * ((r + 1) * J * W) := by
      have ha : flatCols.length + 1 ≤ (r + 1) * J := by
        have : (r + 1) * J = r * J + J := by ring
        omega
      calc (flatCols.length + 1) * _ ≤ ((r + 1) * J) * (51 * W) := Nat.mul_le_mul ha hW_pk
        _ = 51 * ((r + 1) * J * W) := by ring
    have h3 : (N + 1) * W ^ 2 ≤ BT := by
      have ha : W ^ 2 ≤ L_N * W ^ 2 + T24 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _)
      have hb : (N + 1) * W ^ 2 ≤ (N + 1) * (L_N * W ^ 2 + T24) := Nat.mul_le_mul_left _ ha
      omega
    calc tmStage1PackFlat.timeOf (P, kv) ≤ Cpf * (2601 * ((N + 1) * W ^ 2) + 51 * ((r + 1) * J * W)) :=
          le_trans hpf_b.1 (Nat.mul_le_mul_left Cpf (Nat.add_le_add h1 h2))
      _ ≤ Cpf * (2700 * BT) := Nat.mul_le_mul_left Cpf (by omega)
      _ = 2700 * Cpf * BT := by ring
  have hpf_s : tmStage1PackFlat.spaceOf (P, kv) ≤ 110 * Cpf * BS := by
    have ha : flatCols.length + kv.length + 1 ≤ (r + 1) * J + (N + 1) := by
      have : (r + 1) * J = r * J + J := by ring
      omega
    have h1 : (flatCols.length + kv.length + 1) * ((natEnc P).length + (48 * W + 2) + W + 1) ≤
        51 * ((r + 1) * J * W) + 51 * ((N + 1) * W) := by
      calc (flatCols.length + kv.length + 1) * _ ≤ ((r + 1) * J + (N + 1)) * (51 * W) := Nat.mul_le_mul ha hW_pk
        _ = 51 * ((r + 1) * J * W) + 51 * ((N + 1) * W) := by ring
    have h2 : (flatCols.length + kv.length + 1) * ((natEnc P).length + (48 * W + 2) + W + 1) ≤ 110 * BS := by omega
    calc tmStage1PackFlat.spaceOf (P, kv) ≤ Cpf * (110 * BS) :=
          le_trans hpf_b.2.1 (Nat.mul_le_mul_left Cpf h2)
      _ = 110 * Cpf * BS := by ring
  -- Now chain the prefix machines (`mLeft`, ..., `mR`, `mIsZero`) with flat combinators!
  let mLeft := TM2Spec.fst (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
    (pairBitEnc fxComplexEnc (listBitEnc natEnc))
  let mRight := TM2Spec.snd (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
    (pairBitEnc fxComplexEnc (listBitEnc natEnc))
  let mCp := TM2Spec.comp mLeft (TM2Spec.fst convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
  let mFlags := TM2Spec.comp mLeft (TM2Spec.snd convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
  let mOmega := TM2Spec.comp mRight (TM2Spec.fst fxComplexEnc (listBitEnc natEnc))
  let mXs := TM2Spec.comp mRight (TM2Spec.snd fxComplexEnc (listBitEnc natEnc))
  let mW1 := TM2Spec.comp mCp tmCpW1; let mQ := TM2Spec.comp mCp tmCpQ
  let mB2 := TM2Spec.comp mCp tmCpB2; let mR4 := TM2Spec.comp mCp tmCpR4
  let mP := TM2Spec.comp mCp tmCpP; let mJ := TM2Spec.comp mCp tmCpJ
  let mB := TM2Spec.comp mCp tmCpB; let mB3 := TM2Spec.comp mCp tmCpB3
  let mRecCtx := TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mW1 mQ) (TM2Spec.pair mB2 mR4))
    (TM2Spec.pair mP mFlags)
  let mRecs := TM2Spec.comp (TM2Spec.pair mRecCtx mXs) (tmStage1MakeRecs M)
  let mSorted := TM2Spec.comp mRecs tmMergeSortNatPair
  let mKv := TM2Spec.comp mSorted tmStage1Collapse
  let mTags := TM2Spec.comp (TM2Spec.pair mP mKv) tmStage1PackTags
  let mFlatCols := TM2Spec.comp (TM2Spec.pair mP mKv) tmStage1PackFlat
  let mR := TM2Spec.comp mTags (tmListLen natEnc)
  let mIsZero := TM2Spec.comp (TM2Spec.pair mR (TM2Spec.const stage1HalfInEnc natEnc 0)) tmNatEq
  -- Quick helper for `mCp` field extractors
  have ⟨hLeft_t, hLeft_s⟩ := tm_fst_ts _ _ q hLeft_l hRight_l
  have ⟨hRight_t, hRight_s⟩ := tm_snd_ts _ _ q hLeft_l hRight_l
  have hFl_l : (pairBitEnc boolBitEnc boolBitEnc (isX, isW)).length ≤ 5 := by
    simp [pairBitEnc_length, boolBitEnc]
  have ⟨hCp_f_t, hCp_f_s⟩ := tm_fst_ts convParamsEnc (pairBitEnc boolBitEnc boolBitEnc) (cp, (isX, isW)) hcp_l hFl_l
  have ⟨hCp_t, hCp_s⟩ := tm_comp_ts mLeft (TM2Spec.fst _ _) q hLeft_t hLeft_s hCp_f_t hCp_f_s hIn_l hLeft_l hcp_l
  have ⟨hFl_f_t, hFl_f_s⟩ := tm_snd_ts convParamsEnc (pairBitEnc boolBitEnc boolBitEnc) (cp, (isX, isW)) hcp_l hFl_l
  have ⟨hFl_t, hFl_s⟩ := tm_comp_ts mLeft (TM2Spec.snd _ _) q hLeft_t hLeft_s hFl_f_t hFl_f_s hIn_l hLeft_l hFl_l
  have ⟨hOm_f_t, hOm_f_s⟩ := tm_fst_ts fxComplexEnc (listBitEnc natEnc) (ω, xs) hω hxs_l
  have ⟨hOm_t, hOm_s⟩ := tm_comp_ts mRight (TM2Spec.fst _ _) q hRight_t hRight_s hOm_f_t hOm_f_s hIn_l hRight_l hω
  have ⟨hXs_f_t, hXs_f_s⟩ := tm_snd_ts fxComplexEnc (listBitEnc natEnc) (ω, xs) hω hxs_l
  have ⟨hXs_t, hXs_s⟩ := tm_comp_ts mRight (TM2Spec.snd _ _) q hRight_t hRight_s hXs_f_t hXs_f_s hIn_l hRight_l hxs_l
  -- Bound each `cp` field extractor by `1000 * Cbase * BS` (and `1000 * Cbase * BT`)!
  have hCp_el : ∀ (f : ConvParams → ℕ) (mf : TM2Spec convParamsEnc natEnc f) (Cf : ℕ),
      Cf ≤ Cbase →
      mf.timeOf cp ≤ Cf * (2 * W) → mf.spaceOf cp ≤ Cf * (2 * W) → (natEnc (f cp)).length ≤ W →
      (TM2Spec.comp mCp mf).timeOf q ≤ 4 * (Cbase * BT) + 500 * BT ∧
      (TM2Spec.comp mCp mf).spaceOf q ≤ 2 * (Cbase * BS) + 200 * BS := fun f mf Cf hCf hmt hms hmo => by
    have ⟨ht, hs⟩ := tm_comp_ts mCp mf q hCp_t hCp_s hmt hms hIn_l hcp_l hmo
    have h2 : 2 * (Cf * (2 * W)) ≤ 4 * (Cbase * BT) := by
      calc 2 * (Cf * (2 * W)) = 4 * (Cf * W) := by ring
        _ ≤ 4 * (Cbase * BT) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hCf hW_BT)
    have h3 : Cf * (2 * W) ≤ 2 * (Cbase * BS) := by
      calc Cf * (2 * W) = 2 * (Cf * W) := by ring
        _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hCf hW_BS)
    exact ⟨by omega, by omega⟩
  have hCp_lin : ∀ (f : ConvParams → ℕ) (mf : TM2Spec convParamsEnc natEnc f) (Cf : ℕ),
      Cf ≤ Cbase →
      (mf.timeOf cp ≤ Cf * ((convParamsEnc cp).length + 1) ∧ mf.spaceOf cp ≤ Cf * ((convParamsEnc cp).length + 1)) →
      (natEnc (f cp)).length ≤ W →
      (TM2Spec.comp mCp mf).timeOf q ≤ 4 * (Cbase * BT) + 500 * BT ∧
      (TM2Spec.comp mCp mf).spaceOf q ≤ 2 * (Cbase * BS) + 200 * BS := fun f mf Cf hCf hm hmo =>
    hCp_el f mf Cf hCf
      (le_trans hm.1 (Nat.mul_le_mul_left Cf (by omega)))
      (le_trans hm.2 (Nat.mul_le_mul_left Cf (by omega))) hmo
  have ⟨hW1_t, hW1_s⟩ := hCp_lin cpW1 tmCpW1 Cw1 (by omega) ⟨(hCw1 cp trivial).1, (hCw1 cp trivial).2.1⟩ (show (natEnc W1).length ≤ W by omega)
  have ⟨hQ_t, hQ_s⟩ := hCp_lin cpQ tmCpQ Cq (by omega) ⟨(hCq cp trivial).1, (hCq cp trivial).2.1⟩ (show (natEnc Q).length ≤ W by omega)
  have ⟨hB2_t, hB2_s⟩ := hCp_lin cpB2 tmCpB2 Cb2 (by omega) ⟨(hCb2 cp trivial).1, (hCb2 cp trivial).2.1⟩ (show (natEnc B2).length ≤ W by omega)
  have ⟨hR4_t, hR4_s⟩ := hCp_lin cpR4 tmCpR4 Cr4 (by omega) ⟨(hCr4 cp trivial).1, (hCr4 cp trivial).2.1⟩ (show (natEnc R4).length ≤ W by omega)
  have ⟨hP_t, hP_s⟩ := hCp_lin cpP tmCpP Cp (by omega) ⟨(hCp cp trivial).1, (hCp cp trivial).2.1⟩ (show (natEnc P).length ≤ W by omega)
  have ⟨hB_t, hB_s⟩ := hCp_lin cpB tmCpB Cb (by omega) ⟨(hCb cp trivial).1, (hCb cp trivial).2.1⟩ (show (natEnc B).length ≤ W by omega)
  have ⟨hB3_t, hB3_s⟩ := hCp_lin cpB3 tmCpB3 Cb3 (by omega) ⟨(hCb3 cp trivial).1, (hCb3 cp trivial).2.1⟩ (show (natEnc B3).length ≤ W by omega)
  have hCj_cp := hCj cp trivial
  dsimp only at hCj_cp
  have ⟨hJ_t, hJ_s⟩ := hCp_el cpJ tmCpJ Cj (by omega)
    (le_trans hCj_cp.1 (Nat.mul_le_mul_left Cj (by omega)))
    (le_trans hCj_cp.2.1 (Nat.mul_le_mul_left Cj (by omega))) hJ_l
  -- Chain `mRecCtx`, `mRecs`, `mSorted`, `mKv`, `mTags`, `mFlatCols`, `mR`, `mIsZero`!
  have hW1_l : (natEnc W1).length ≤ W := by omega
  have hQ_l : (natEnc Q).length ≤ W := by omega
  have hB2_l : (natEnc B2).length ≤ W := by omega
  have hR4_l : (natEnc R4).length ≤ W := by omega
  have hP_l : (natEnc P).length ≤ W := by omega
  have ⟨hP_W1Q_t, hP_W1Q_s, hP_W1Q_o⟩ := tm_pair_ts mW1 mQ q hW1_t hW1_s hQ_t hQ_s hIn_l hW1_l hQ_l
  have ⟨hP_B2R4_t, hP_B2R4_s, hP_B2R4_o⟩ := tm_pair_ts mB2 mR4 q hB2_t hB2_s hR4_t hR4_s hIn_l hB2_l hR4_l
  have ⟨hP_L_t, hP_L_s, hP_L_o⟩ := tm_pair_ts _ _ q hP_W1Q_t hP_W1Q_s hP_B2R4_t hP_B2R4_s hIn_l hP_W1Q_o hP_B2R4_o
  have ⟨hP_PF_t, hP_PF_s, hP_PF_o⟩ := tm_pair_ts mP mFlags q hP_t hP_s hFl_t hFl_s hIn_l hP_l hFl_l
  have ⟨hRC_t, hRC_s, _⟩ := tm_pair_ts _ _ q hP_L_t hP_L_s hP_PF_t hP_PF_s hIn_l hP_L_o hP_PF_o
  have ⟨hRCX_t, hRCX_s, hRCX_o⟩ := tm_pair_ts mRecCtx mXs q hRC_t hRC_s hXs_t hXs_s hIn_l hrecCtx_l hxs_l
  have hCmr_B : Cmr * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
  have hCmr_S : Cmr * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
  have hCcol_B : Ccol * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
  have hCcol_S : Ccol * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
  have hCpt_B : Cpt * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
  have hCpt_S : Cpt * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
  have hCpf_B : Cpf * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
  have hCpf_S : Cpf * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
  have h1_CB : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT (by omega)
  have h1_CS : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hmr_t' : (tmStage1MakeRecs M).timeOf (recCtx, xs) ≤ 150 * (Cbase * BT) := by
    have : 150 * Cmr * BT = 150 * (Cmr * BT) := by ring
    omega
  have hmr_s' : (tmStage1MakeRecs M).spaceOf (recCtx, xs) ≤ 16 * (Cbase * BS) := by
    have : 16 * Cmr * BS = 16 * (Cmr * BS) := by ring
    omega
  have hcol_t' : tmStage1Collapse.timeOf sorted ≤ 50 * (Cbase * BT) := by
    have : 50 * Ccol * BT = 50 * (Ccol * BT) := by ring
    omega
  have hcol_s' : tmStage1Collapse.spaceOf sorted ≤ 50 * (Cbase * BS) := by
    have : 50 * Ccol * BS = 50 * (Ccol * BS) := by ring
    omega
  have hpt_t' : tmStage1PackTags.timeOf (P, kv) ≤ 2601 * (Cbase * BT) := by
    have : 2601 * Cpt * BT = 2601 * (Cpt * BT) := by ring
    omega
  have hpt_s' : tmStage1PackTags.spaceOf (P, kv) ≤ 51 * (Cbase * BS) := by
    have : 51 * Cpt * BS = 51 * (Cpt * BS) := by ring
    omega
  have hpf_t' : tmStage1PackFlat.timeOf (P, kv) ≤ 2700 * (Cbase * BT) := by
    have : 2700 * Cpf * BT = 2700 * (Cpf * BT) := by ring
    omega
  have hpf_s' : tmStage1PackFlat.spaceOf (P, kv) ≤ 110 * (Cbase * BS) := by
    have : 110 * Cpf * BS = 110 * (Cpf * BS) := by ring
    omega
  have ⟨hRecs_t, hRecs_s⟩ := tm_comp_ts (TM2Spec.pair mRecCtx mXs) (tmStage1MakeRecs M) q
    hRCX_t hRCX_s hmr_t' hmr_s' hIn_l hRCX_o hrecs_l_tight
  have ⟨hSort_t, hSort_s⟩ := tm_comp_ts mRecs tmMergeSortNatPair q
    hRecs_t hRecs_s hms_t hms_s hIn_l hrecs_l_tight hsorted_l
  have ⟨hKv_t, hKv_s⟩ := tm_comp_ts mSorted tmStage1Collapse q
    hSort_t hSort_s hcol_t' hcol_s' hIn_l hsorted_l hkv_l
  have ⟨hPKv_t, hPKv_s, hPKv_o⟩ := tm_pair_ts mP mKv q hP_t hP_s hKv_t hKv_s hIn_l hP_l hkv_l
  have ⟨hTags_t, hTags_s⟩ := tm_comp_ts (TM2Spec.pair mP mKv) tmStage1PackTags q
    hPKv_t hPKv_s hpt_t' hpt_s' hIn_l hPKv_o htags_l
  have ⟨hFlat_t, hFlat_s⟩ := tm_comp_ts (TM2Spec.pair mP mKv) tmStage1PackFlat q
    hPKv_t hPKv_s hpf_t' hpf_s' hIn_l hPKv_o hflat_l
  have hlen_t := tmListLen_timeOf_le natEnc tags
  have hlen_s := tmListLen_spaceOf_le natEnc tags
  have ⟨hR_t, hR_s⟩ := tm_comp_ts mTags (tmListLen natEnc) q hTags_t hTags_s hlen_t hlen_s hIn_l htags_l hr_len
  have h0_l : (natEnc 0).length ≤ 0 := by simp [natEnc_length]
  have ⟨hC0_t, hC0_s⟩ := tm_const_ts stage1HalfInEnc natEnc 0 q hIn_l h0_l
  have ⟨hR0_t, hR0_s, hR0_o⟩ := tm_pair_ts mR (TM2Spec.const stage1HalfInEnc natEnc 0) q hR_t hR_s hC0_t hC0_s hIn_l hr_len h0_l
  have heq0_t : tmNatEq.timeOf (r, 0) ≤ 40 * W + 40 := by
    have h0 := tmNatEq_timeOf_le (r, 0); dsimp only at h0; omega
  have heq0_s : tmNatEq.spaceOf (r, 0) ≤ 40 * W + 40 := by
    have h0 := tmNatEq_spaceOf_le (r, 0); dsimp only at h0; omega
  have ⟨hIs0_t, hIs0_s⟩ := tm_comp_ts _ tmNatEq q hR0_t hR0_s heq0_t heq0_s hIn_l hR0_o (show (boolBitEnc (decide (r = 0))).length ≤ 1 from by rfl)
  -- Collapse prefix bounds to clean multiples of `Cbase * BT` / `Cbase * BS`.
  have hIs0_T : mIsZero.timeOf q ≤ 10 ^ 8 * (Cbase * BT) := le_trans hIs0_t (by omega)
  have hIs0_S : mIsZero.spaceOf q ≤ 10 ^ 5 * (Cbase * BS) := le_trans hIs0_s (by omega)
  have hTags_T : mTags.timeOf q ≤ 10 ^ 7 * (Cbase * BT) := le_trans hTags_t (by omega)
  have hTags_S : mTags.spaceOf q ≤ 10 ^ 4 * (Cbase * BS) := le_trans hTags_s (by omega)
  have hFlat_T : mFlatCols.timeOf q ≤ 10 ^ 7 * (Cbase * BT) := le_trans hFlat_t (by omega)
  have hFlat_S : mFlatCols.spaceOf q ≤ 10 ^ 4 * (Cbase * BS) := le_trans hFlat_s (by omega)
  have hR_T : mR.timeOf q ≤ 10 ^ 7 * (Cbase * BT) := le_trans hR_t (by omega)
  have hR_S : mR.spaceOf q ≤ 10 ^ 4 * (Cbase * BS) := le_trans hR_s (by omega)
  clear hLeft_t hLeft_s hRight_t hRight_s hCp_f_t hCp_f_s hCp_t hCp_s hFl_f_t hFl_f_s hFl_t hFl_s
    hOm_f_t hOm_f_s hXs_f_t hXs_f_s hXs_t hXs_s hW1_t hW1_s hQ_t hQ_s hB2_t hB2_s hR4_t hR4_s
    hP_W1Q_t hP_W1Q_s hP_W1Q_o hP_B2R4_t hP_B2R4_s hP_B2R4_o hP_L_t hP_L_s hP_L_o
    hP_PF_t hP_PF_s hP_PF_o hRC_t hRC_s hRCX_t hRCX_s hRCX_o hRecs_t hRecs_s hSort_t hSort_s
    hKv_t hKv_s hPKv_t hPKv_s hPKv_o hTags_t hTags_s hFlat_t hFlat_s hlen_t hlen_s
    hR_t hR_s hC0_t hC0_s hR0_t hR0_s hR0_o heq0_t heq0_s hIs0_t hIs0_s
    hmr_t hmr_s hms_t hms_s hcol_t hcol_s hpt_t hpt_s hpf_t hpf_s
    hCmr_B hCmr_S hCcol_B hCcol_S hCpt_B hCpt_S hCpf_B hCpf_S
  -- Case split on `r = 0` vs `1 ≤ r`!
  by_cases hr0 : r = 0
  · -- Empty branch (`r = 0`): output is `([], List.replicate J [])`!
    let mEmptyOut := TM2Spec.pair
      (TM2Spec.const stage1HalfInEnc (listBitEnc natEnc) [])
      (TM2Spec.comp (TM2Spec.pair mJ (TM2Spec.const stage1HalfInEnc (listBitEnc fxComplexEnc) []))
        (tmReplicate (listBitEnc fxComplexEnc)))
    let mCols := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR mP) mFlatCols) (tmListChunkFast natEnc M)
    let mDFTCtx := TM2Spec.pair (TM2Spec.pair mB mJ) (TM2Spec.pair mB3 mOmega)
    let mDFTCols := TM2Spec.comp (TM2Spec.pair mDFTCtx mCols)
      (tmListScanMap stage1DFTCtxEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc) _ (tmStage1DFTColStep M))
    let mFlatDFT := TM2Spec.comp mDFTCols (tmListFlatten fxComplexEnc)
    let mTrans := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR mJ) mFlatDFT)
      (tmFloydTransposeTyped fxComplexEnc (0, 0) M)
    let mSlices := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mJ mR) mTrans) (tmListChunkFast fxComplexEnc M)
    let mNonEmptyOut := TM2Spec.pair mTags mSlices
    have hres_eq : stage1HalfFastFn q = ([], List.replicate J []) := by
      unfold stage1HalfFastFn; dsimp only [q]
      change (if r = 0 then ([], List.replicate J []) else _) = _
      simp only [hr0, ↓reduceIte]
    have hrep_o : (listBitEnc (listBitEnc fxComplexEnc) (List.replicate J [])).length ≤ 2 * J := by
      have h1 := listBitEnc_length_le_uniform (listBitEnc fxComplexEnc) 0 (List.replicate J [])
        (fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl)
      rw [List.length_replicate] at h1; omega
    have hout_l : (stage1HalfOutEnc ([], List.replicate J [])).length ≤ 2 * J + 2 := by
      dsimp only [stage1HalfOutEnc]; rw [pairBitEnc_length]; dsimp only
      have : (listBitEnc natEnc []).length = 0 := rfl; omega
    have hrep_b := hCrep (J, []) trivial
    dsimp only at hrep_b
    have hrep_arg : (J + 1) * ((natEnc J).length + (listBitEnc fxComplexEnc []).length + 1) ≤ 4 * (J * W) := by
      have : (listBitEnc fxComplexEnc []).length = 0 := rfl
      calc (J + 1) * ((natEnc J).length + 0 + 1) ≤ (2 * J) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (J * W) := by ring
    have hCrep_B : Crep * (J * W) ≤ Cbase * BT :=
      Nat.mul_le_mul (by omega) hJW_BT
    have hCrep_S : Crep * (J * W) ≤ Cbase * BS :=
      Nat.mul_le_mul (by omega) hJW_BS
    have hrep_t : (tmReplicate (listBitEnc fxComplexEnc)).timeOf (J, []) ≤ 4 * (Cbase * BT) :=
      le_trans hrep_b.1 (le_trans (Nat.mul_le_mul_left Crep hrep_arg) (by
        have : Crep * (4 * (J * W)) = 4 * (Crep * (J * W)) := by ring
        omega))
    have hrep_s : (tmReplicate (listBitEnc fxComplexEnc)).spaceOf (J, []) ≤ 4 * (Cbase * BS) :=
      le_trans hrep_b.2.1 (le_trans (Nat.mul_le_mul_left Crep hrep_arg) (by
        have : Crep * (4 * (J * W)) = 4 * (Crep * (J * W)) := by ring
        omega))
    have hnilFx_l : (listBitEnc fxComplexEnc []).length ≤ 0 := le_rfl
    have hnilNat_l : (listBitEnc natEnc []).length ≤ 0 := le_rfl
    have ⟨hCNil_t, hCNil_s⟩ := tm_const_ts stage1HalfInEnc (listBitEnc fxComplexEnc) [] q hIn_l hnilFx_l
    have ⟨hJN_t, hJN_s, hJN_o⟩ := tm_pair_ts mJ (TM2Spec.const stage1HalfInEnc (listBitEnc fxComplexEnc) []) q
      hJ_t hJ_s hCNil_t hCNil_s hIn_l hJ_l hnilFx_l
    have ⟨hRepC_t, hRepC_s⟩ := tm_comp_ts _ (tmReplicate (listBitEnc fxComplexEnc)) q
      hJN_t hJN_s hrep_t hrep_s hIn_l hJN_o hrep_o
    have ⟨hCNat_t, hCNat_s⟩ := tm_const_ts stage1HalfInEnc (listBitEnc natEnc) [] q hIn_l hnilNat_l
    have ⟨hEmp_t, hEmp_s, _⟩ := tm_pair_ts _ _ q hCNat_t hCNat_s hRepC_t hRepC_s hIn_l hnilNat_l hrep_o
    have hJ_JW : J ≤ J * W := Nat.le_mul_of_pos_right J (by omega)
    have hEmp_T : mEmptyOut.timeOf q ≤ 10 ^ 6 * (Cbase * BT) := le_trans hEmp_t (by omega)
    have hEmp_S : mEmptyOut.spaceOf q ≤ 10 ^ 5 * (Cbase * BS) := le_trans hEmp_s (by omega)
    have hcond_t_br : (if decide (r = 0) then mEmptyOut.timeOf q else mNonEmptyOut.timeOf q) ≤ 10 ^ 6 * (Cbase * BT) := by
      simp only [hr0, decide_true, ↓reduceIte]; exact hEmp_T
    have hcond_s_br : (if decide (r = 0) then mEmptyOut.spaceOf q else mNonEmptyOut.spaceOf q) ≤ 10 ^ 5 * (Cbase * BS) := by
      simp only [hr0, decide_true, ↓reduceIte]; exact hEmp_S
    have hcond_o_br : (stage1HalfOutEnc (if decide (r = 0) then ([], List.replicate J []) else (tags, chunkExactFast J r (matTransposeD (0, 0) r J (listScanMap (fun p => (p.1, bluesteinDFTFn (p.1.1.1, (p.1.2.1, (p.1.2.2, natListToFxFast p.1.1.1 p.1.1.2 p.2))))) ((B, J), (B3, ω)) (chunkExactFast r P flatCols)).flatten)))).length ≤ 2 * J + 2 := by
      simp only [hr0, decide_true, ↓reduceIte]; exact hout_l
    have ⟨hCond_t, hCond_s⟩ := tm_cond_ts mIsZero mEmptyOut mNonEmptyOut q hIs0_T hIs0_S hcond_t_br hcond_s_br hIn_l hcond_o_br
    have hmul_BT : (10 ^ 12 * Cbase) * BT = 10 ^ 12 * (Cbase * BT) := by ring
    have hmul_BS : (10 ^ 12 * Cbase) * BS = 10 ^ 12 * (Cbase * BS) := by ring
    have hmul_O : (10 ^ 12 * Cbase) * ((r + 1) * J * W) = 10 ^ 12 * (Cbase * ((r + 1) * J * W)) := by ring
    have hJW_O : J ≤ Cbase * ((r + 1) * J * W) := by
      have : J ≤ (r + 1) * J * W := by
        calc J = 1 * J * 1 := by ring
          _ ≤ (r + 1) * J * W := Nat.mul_le_mul (Nat.mul_le_mul_right J (by omega)) (by omega)
      exact le_trans this (Nat.le_mul_of_pos_left _ (by omega))
    refine ⟨?_, ?_, heq_fn, ?_, ?_, ?_, ?_⟩
    · unfold tmConvStage1Half; rw [tmSpecCongr_timeOf]
      change (TM2Spec.cond mIsZero mEmptyOut mNonEmptyOut).timeOf q ≤ _
      rw [hr_eq]; change (TM2Spec.cond mIsZero mEmptyOut mNonEmptyOut).timeOf q ≤ (10 ^ 12 * Cbase) * BT
      exact le_trans hCond_t (by omega)
    · unfold tmConvStage1Half; rw [tmSpecCongr_spaceOf]
      change (TM2Spec.cond mIsZero mEmptyOut mNonEmptyOut).spaceOf q ≤ _
      rw [hr_eq]; change (TM2Spec.cond mIsZero mEmptyOut mNonEmptyOut).spaceOf q ≤ (10 ^ 12 * Cbase) * BS
      exact le_trans hCond_s (by omega)
    · rw [hres_eq, List.length_replicate]
    · rw [hres_eq]; intro sl hsl; rw [List.eq_of_mem_replicate hsl]; simp
    · rw [hres_eq]; intro t ht; simp at ht
    · rw [hr_eq, hres_eq]; omega
  · -- Non-empty branch (`1 ≤ r`)!
    have hr1 : 1 ≤ r := by omega
    have hres_eq : stage1HalfFastFn q =
        (tags, chunkExactFast J r (matTransposeD (0, 0) r J
          (((chunkExactFast r P flatCols).map fun col => bluesteinDFTFn (B, (B3, (ω, natListToFxFast B J col)))).flatten))) := by
      unfold stage1HalfFastFn; dsimp only [q]
      change (if r = 0 then ([], List.replicate J []) else
        (tags, chunkExactFast J r (matTransposeD (0, 0) r J
          (((chunkExactFast r P flatCols).map fun col => bluesteinDFTFn (B, (B3, (ω, natListToFxFast B J col)))).flatten)))) = _
      simp only [hr0, ↓reduceIte]
    set cols := chunkExactFast r P flatCols
    set dftCtx : Stage1DFTCtx := ((B, J), (B3, ω))
    set dftCols := cols.map fun col => bluesteinDFTFn (B, (B3, (ω, natListToFxFast B J col)))
    set flatDFT := dftCols.flatten
    set transDFT := matTransposeD ((0, 0) : FxComplex) r J flatDFT
    set slices := chunkExactFast J r transDFT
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
    have hcols_el : ∀ col ∈ cols, ∀ a ∈ col, 2 * (B + (natEnc a).length) + 10 ≤ W := by
      intro col hcol a ha
      have ha_flat : a ∈ flatCols := by
        rw [hcols_eq] at hcol; rcases List.mem_map.mp hcol with ⟨idx, _, rfl⟩
        exact List.mem_of_mem_drop (List.mem_of_mem_take ha)
      have ha_le : a ≤ (sorted.map Prod.snd).sum := stage1PackFlat_mem_le_sum hP sorted hsort ha_flat
      have hlen_a : (natEnc a).length ≤ (natEnc (if isW then (xs.map fun x => 2 ^ (R4 * ((x / (Q * W1)) % B2))).sum else xs.length)).length := by
        rw [← hsum_sorted]; exact natEnc_length_mono ha_le
      have hSumW' : 2 * (B + (natEnc (if isW then (xs.map fun x => 2 ^ (R4 * ((x / (Q * W1)) % B2))).sum else xs.length)).length) + 10 ≤ W := hSumW
      omega
    -- Bound Step A: `mCols = tmListChunkFast natEnc M ((r, P), flatCols)`
    have hcols_l : (listBitEnc (listBitEnc natEnc) cols).length ≤ 8 * ((r + 1) * J * W) := by
      rw [hcols_eq]
      have h1 := listBitEnc_chunkExact_le natEnc r P flatCols hflat_len
      have hr_le : r ≤ (r + 1) * J * W := by
        calc r ≤ r + 1 := Nat.le_succ r
          _ = (r + 1) * 1 * 1 := by ring
          _ ≤ (r + 1) * J * W := Nat.mul_le_mul (Nat.mul_le_mul_left _ hJ1) (by omega)
      omega
    have hchkN_b := hCchkN ((r, P), flatCols) hflat_len
    dsimp only at hchkN_b
    have hnr_log : (natEnc r).length + 1 ≤ L_rJ := by
      have h1 : (natEnc r).length = r.size := natEnc_length r
      have h2 : r.size ≤ Nat.log 2 (r + 1) + 1 := by
        rw [Nat.size_le]; exact lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) (r + 1)))
      omega
    have hnJ_log : (natEnc J).length + 1 ≤ L_rJ := by
      have h1 : (natEnc J).length = J.size := natEnc_length J
      have h2 : J.size ≤ Nat.log 2 (J + 1) + 1 := by
        rw [Nat.size_le]; exact lt_of_lt_of_le (Nat.lt_succ_self J) (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) (J + 1)))
      omega
    have htm_rP : mulTimeBound M ((natEnc r).length + (natEnc P).length) ≤ T2 :=
      mulTimeBound_mono M (by omega)
    have htm_rJ : mulTimeBound M ((natEnc r).length + (natEnc J).length) ≤ T2 :=
      mulTimeBound_mono M (by omega)
    have htm_Jr : mulTimeBound M ((natEnc J).length + (natEnc r).length) ≤ T2 :=
      mulTimeBound_mono M (by omega)
    have hCchkN_B : CchkN * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
    have hCchkN_S : CchkN * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
    have hCchkF_B : CchkF * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
    have hCchkF_S : CchkF * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
    have hCdft_B : Cdft * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
    have hCdft_S : Cdft * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
    have hCfl_B : Cfl * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
    have hCfl_S : Cfl * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
    have hCtr_B : Ctr * BT ≤ Cbase * BT := Nat.mul_le_mul_right BT (by omega)
    have hCtr_S : Ctr * BS ≤ Cbase * BS := Nat.mul_le_mul_right BS (by omega)
    have hchkN_t : (tmListChunkFast natEnc M).timeOf ((r, P), flatCols) ≤ 8 * (Cbase * BT) := by
      have harg : (listBitEnc natEnc flatCols).length + (r + 1) * ((natEnc r).length + (natEnc P).length + 1 +
          mulTimeBound M ((natEnc r).length + (natEnc P).length)) ≤
          6 * ((r + 1) * J * W) + (r + 1) * J * T2 := by
        have h1 : (r + 1) * ((natEnc r).length + (natEnc P).length + 1) ≤ 3 * ((r + 1) * J * W) := by
          calc (r + 1) * ((natEnc r).length + (natEnc P).length + 1) ≤ (r + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
            _ = 3 * ((r + 1) * 1 * W) := by ring
            _ ≤ 3 * ((r + 1) * J * W) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hJ1))
        have h2 : (r + 1) * mulTimeBound M ((natEnc r).length + (natEnc P).length) ≤ (r + 1) * J * T2 := by
          calc (r + 1) * mulTimeBound M _ ≤ (r + 1) * T2 := Nat.mul_le_mul_left _ htm_rP
            _ = (r + 1) * 1 * T2 := by ring
            _ ≤ (r + 1) * J * T2 := Nat.mul_le_mul_right T2 (Nat.mul_le_mul_left _ hJ1)
        have h3 : (r + 1) * ((natEnc r).length + (natEnc P).length + 1 + mulTimeBound M ((natEnc r).length + (natEnc P).length)) =
            (r + 1) * ((natEnc r).length + (natEnc P).length + 1) + (r + 1) * mulTimeBound M ((natEnc r).length + (natEnc P).length) := by ring
        omega
      have harg2 : ((natEnc r).length + 1) * (6 * ((r + 1) * J * W) + (r + 1) * J * T2) ≤ 7 * BT := by
        have h1 : L_rJ * (6 * ((r + 1) * J * W) + (r + 1) * J * T2) =
            6 * ((r + 1) * J * W * L_rJ) + (r + 1) * J * T2 * L_rJ := by ring
        exact le_trans (Nat.mul_le_mul_right _ hnr_log) (by rw [h1]; omega)
      calc (tmListChunkFast natEnc M).timeOf ((r, P), flatCols)
          ≤ CchkN * (7 * BT) := le_trans hchkN_b.1 (Nat.mul_le_mul_left CchkN (le_trans (Nat.mul_le_mul_left _ harg) harg2))
        _ = 7 * (CchkN * BT) := by ring
        _ ≤ 8 * (Cbase * BT) := by omega
    have hchkN_s : (tmListChunkFast natEnc M).spaceOf ((r, P), flatCols) ≤ 8 * (Cbase * BS) := by
      have h1 : (r + 1) * ((natEnc r).length + (natEnc P).length + 1) ≤ 3 * ((r + 1) * J * W) := by
        calc (r + 1) * ((natEnc r).length + (natEnc P).length + 1) ≤ (r + 1) * (3 * W) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * ((r + 1) * 1 * W) := by ring
          _ ≤ 3 * ((r + 1) * J * W) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hJ1))
      have h2 : mulTimeBound M ((natEnc r).length + (natEnc P).length) * maxPushCount M.tm ≤ S24 :=
        le_trans (Nat.mul_le_mul_right _ htm_rP) hS2_24
      calc (tmListChunkFast natEnc M).spaceOf ((r, P), flatCols)
          ≤ CchkN * (7 * BS) := le_trans hchkN_b.2.1 (Nat.mul_le_mul_left CchkN (by omega))
        _ = 7 * (CchkN * BS) := by ring
        _ ≤ 8 * (Cbase * BS) := by omega
    -- Bound Step B: `mDFTCols` (`tmListScanMap (tmStage1DFTColStep M)`)
    have hdftCtx_l : (stage1DFTCtxEnc dftCtx).length ≤ 14 * W := by
      dsimp only [stage1DFTCtxEnc, dftCtx, nat2Enc]
      rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
      dsimp only; omega
    have hB_dft : B + (natEnc B).length + (natEnc J).length + 1 ≤ W := by omega
    have hB3_dft : B3 + (natEnc B3).length + 1 ≤ W := by omega
    have hdft_step_each : ∀ col ∈ cols,
        (tmStage1DFTColStep M).timeOf (dftCtx, col) ≤ Cdft * (Tp + J * (T2 + W) + (listBitEnc natEnc col).length) ∧
        (tmStage1DFTColStep M).spaceOf (dftCtx, col) ≤ Cdft * (Sp + S24 + J * W + (listBitEnc natEnc col).length) ∧
        (bluesteinDFTFn (B, (B3, (ω, natListToFxFast B J col)))).length = J ∧
        (∀ z ∈ bluesteinDFTFn (B, (B3, (ω, natListToFxFast B J col))), (fxComplexEnc z).length ≤ 12 * W + 18) ∧
        (listBitEnc fxComplexEnc (bluesteinDFTFn (B, (B3, (ω, natListToFxFast B J col))))).length ≤ 30 * (J * W) := by
      intro col hcol
      have hcl := hcols_sub col hcol
      have hb := hCdft B J B3 ω col W (by omega) hJ1 hB_dft hB3_dft hB3W hω (hcols_el col hcol) hch
      dsimp only at hb
      have hS2_le : mulTimeBound M (2 * W) * maxPushCount M.tm ≤ S24 := hS2_24
      have hsp_le : Sp + mulTimeBound M (2 * W) * maxPushCount M.tm + J * W + (listBitEnc natEnc col).length ≤
          Sp + S24 + J * W + (listBitEnc natEnc col).length := by omega
      exact ⟨hb.1, le_trans hb.2.1 (Nat.mul_le_mul_left Cdft hsp_le), hb.2.2⟩
    have hsum_col_len : (cols.map fun col => (listBitEnc natEnc col).length).sum ≤ (listBitEnc (listBitEnc natEnc) cols).length := by
      have hgen : ∀ cs : List (List ℕ), (cs.map fun c => (listBitEnc natEnc c).length).sum ≤ (listBitEnc (listBitEnc natEnc) cs).length := by
        intro cs; induction cs with
        | nil => simp [listBitEnc]
        | cons c rest ih =>
          have hc : (listBitEnc (listBitEnc natEnc) (c :: rest)).length =
              2 * (listBitEnc natEnc c).length + 2 + (listBitEnc (listBitEnc natEnc) rest).length := by
            simp only [listBitEnc_length, List.map_cons, List.sum_cons]
          simp only [List.map_cons, List.sum_cons]; omega
      exact hgen cols
    have hscanDFT := tmListScanMap_constState_bounds stage1DFTCtxEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc)
      (fun (c : Stage1DFTCtx) (col : List ℕ) => bluesteinDFTFn (c.1.1, (c.2.1, (c.2.2, natListToFxFast c.1.1 c.1.2 col))))
      (tmStage1DFTColStep M) dftCtx cols
      (fun col => Cdft * (Tp + J * (T2 + W) + (listBitEnc natEnc col).length))
      (fun _ => 30 * (J * W))
      (Cdft * (Sp + S24 + J * W + (listBitEnc (listBitEnc natEnc) cols).length))
      (fun col hcol => (hdft_step_each col hcol).1)
      (fun col hcol => le_trans (hdft_step_each col hcol).2.1 (Nat.mul_le_mul_left Cdft (by
        have := elem_length_le_listBitEnc_of_mem (listBitEnc natEnc) hcol; omega)))
      (fun col hcol => (hdft_step_each col hcol).2.2.2.2)
    have hsum_T_dft : (cols.map fun col => Cdft * (Tp + J * (T2 + W) + (listBitEnc natEnc col).length)).sum ≤
        9 * (Cbase * BT) := by
      have hsum_eq : ∀ cs : List (List ℕ),
          (cs.map fun col => Cdft * (Tp + J * (T2 + W) + (listBitEnc natEnc col).length)).sum =
          Cdft * (cs.length * (Tp + J * (T2 + W)) + (cs.map fun col => (listBitEnc natEnc col).length).sum) := by
        intro cs; induction cs with
        | nil => simp
        | cons c rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
      rw [hsum_eq, hcols_len]
      have h1 : r * (Tp + J * (T2 + W)) ≤ BT := by
        have ha : J * (T2 + W) ≤ J * (T2 + W) * L_rJ := Nat.le_mul_of_pos_right _ (by clear * -; omega)
        have hb : r * (Tp + J * (T2 + W)) ≤ (r + 1) * (Tp + J * (T2 + W) * L_rJ) :=
          Nat.mul_le_mul (Nat.le_succ r) (Nat.add_le_add_left ha Tp)
        exact le_trans hb (Nat.le_add_right _ _)
      have h2 : (cols.map fun col => (listBitEnc natEnc col).length).sum ≤ 8 * BT :=
        le_trans hsum_col_len (le_trans hcols_l (Nat.mul_le_mul_left 8 hrJW_BT))
      have h12 : r * (Tp + J * (T2 + W)) + (cols.map fun col => (listBitEnc natEnc col).length).sum ≤ 9 * BT := by
        have := Nat.add_le_add h1 h2; linarith
      calc Cdft * (r * (Tp + J * (T2 + W)) + (cols.map fun col => (listBitEnc natEnc col).length).sum)
          ≤ Cdft * (9 * BT) := Nat.mul_le_mul_left Cdft h12
        _ = 9 * (Cdft * BT) := by ring
        _ ≤ 9 * (Cbase * BT) := Nat.mul_le_mul_left 9 hCdft_B
    have hsum_O_dft : (cols.map fun _ => 30 * (J * W)).sum ≤ 30 * ((r + 1) * J * W) := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, hcols_len]
      calc r * (30 * (J * W)) ≤ (r + 1) * (30 * (J * W)) := Nat.mul_le_mul_right _ (by omega)
        _ = 30 * ((r + 1) * J * W) := by ring
    have hdftCols_l : (listBitEnc (listBitEnc fxComplexEnc) dftCols).length ≤ 64 * ((r + 1) * J * W) := by
      have h1 : (listBitEnc (listBitEnc fxComplexEnc) dftCols).length ≤
          2 * (cols.map fun _ => 30 * (J * W)).sum + 2 * cols.length := hscanDFT.2.2
      rw [hcols_len] at h1
      have hr_le : r ≤ (r + 1) * J * W := by
        calc r ≤ r + 1 := Nat.le_succ r
          _ = (r + 1) * 1 * 1 := by ring
          _ ≤ (r + 1) * J * W := Nat.mul_le_mul (Nat.mul_le_mul_left _ hJ1) (by omega)
      omega
    have hdftCols_t : (tmListScanMap stage1DFTCtxEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc) _
        (tmStage1DFTColStep M)).timeOf (dftCtx, cols) ≤ 1000 * (Cbase * BT) := by
      have h1 := hscanDFT.1; rw [hcols_len] at h1
      have h24 : 24 * (r + 1) * ((stage1DFTCtxEnc dftCtx).length + 3) ≤ 360 * ((r + 1) * J * W) := by
        calc 24 * (r + 1) * ((stage1DFTCtxEnc dftCtx).length + 3) ≤ 24 * (r + 1) * (15 * W) := Nat.mul_le_mul_left _ (by omega)
          _ = 360 * ((r + 1) * 1 * W) := by ring
          _ ≤ 360 * ((r + 1) * J * W) := Nat.mul_le_mul_left 360 (Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hJ1))
      have hr_le : r ≤ (r + 1) * J * W := by
        calc r ≤ r + 1 := Nat.le_succ r
          _ = (r + 1) * 1 * 1 := by ring
          _ ≤ (r + 1) * J * W := Nat.mul_le_mul (Nat.mul_le_mul_left _ hJ1) (by omega)
      omega
    have hdftCols_s : (tmListScanMap stage1DFTCtxEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc) _
        (tmStage1DFTColStep M)).spaceOf (dftCtx, cols) ≤ 500 * (Cbase * BS) := by
      have h1 := hscanDFT.2.1; rw [hcols_len] at h1
      have hSmax : Cdft * (Sp + S24 + J * W + (listBitEnc (listBitEnc natEnc) cols).length) ≤ 12 * (Cbase * BS) := by
        calc Cdft * (Sp + S24 + J * W + (listBitEnc (listBitEnc natEnc) cols).length)
            ≤ Cdft * (12 * BS) := Nat.mul_le_mul_left Cdft (by omega)
          _ = 12 * (Cdft * BS) := by ring
          _ ≤ 12 * (Cbase * BS) := by omega
      have hr_le : r ≤ (r + 1) * J * W := by
        calc r ≤ r + 1 := Nat.le_succ r
          _ = (r + 1) * 1 * 1 := by ring
          _ ≤ (r + 1) * J * W := Nat.mul_le_mul (Nat.mul_le_mul_left _ hJ1) (by omega)
      omega
    -- Bound Step C: `mFlatDFT` (`tmListFlatten fxComplexEnc`)
    have hflatDFT_len : flatDFT.length = r * J := by
      have hgen : ∀ (cs : List (List ℕ)) (f : List ℕ → List FxComplex),
          (∀ c ∈ cs, (f c).length = J) → (cs.map f).flatten.length = cs.length * J := by
        intro cs f; induction cs with
        | nil => intro _; simp
        | cons c rest ih =>
          intro h; simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
          rw [h c (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem c hx))]; ring
      rw [← hcols_len]
      exact hgen cols _ (fun col hcol => (hdft_step_each col hcol).2.2.1)
    have hflatDFT_el : ∀ z ∈ flatDFT, (fxComplexEnc z).length ≤ 12 * W + 18 := by
      intro z hz; rcases List.mem_flatten.mp hz with ⟨l, hl, hzl⟩
      rcases List.mem_map.mp hl with ⟨col, hcol, rfl⟩
      exact (hdft_step_each col hcol).2.2.2.1 z hzl
    have hflatDFT_l : (listBitEnc fxComplexEnc flatDFT).length ≤ 30 * ((r + 1) * J * W) := by
      have h1 := listBitEnc_length_le_uniform fxComplexEnc (12 * W + 18) flatDFT hflatDFT_el
      rw [hflatDFT_len] at h1
      calc (listBitEnc fxComplexEnc flatDFT).length ≤ (r * J) * (2 * (12 * W + 18) + 2) := h1
        _ ≤ ((r + 1) * J) * (30 * W) := Nat.mul_le_mul (Nat.mul_le_mul_right J (by omega)) (by omega)
        _ = 30 * ((r + 1) * J * W) := by ring
    have hfl_b := hCfl dftCols trivial
    dsimp only at hfl_b
    have hfl_t : (tmListFlatten fxComplexEnc).timeOf dftCols ≤ 65 * (Cbase * BT) := by
      calc (tmListFlatten fxComplexEnc).timeOf dftCols ≤ Cfl * (65 * BT) :=
            le_trans hfl_b.1 (Nat.mul_le_mul_left Cfl (by omega))
        _ = 65 * (Cfl * BT) := by ring
        _ ≤ 65 * (Cbase * BT) := by omega
    have hfl_s : (tmListFlatten fxComplexEnc).spaceOf dftCols ≤ 65 * (Cbase * BS) := by
      calc (tmListFlatten fxComplexEnc).spaceOf dftCols ≤ Cfl * (65 * BS) :=
            le_trans hfl_b.2.1 (Nat.mul_le_mul_left Cfl (by omega))
        _ = 65 * (Cfl * BS) := by ring
        _ ≤ 65 * (Cbase * BS) := by omega
    -- Bound Step D: `mTrans` (`tmFloydTransposeTyped fxComplexEnc (0, 0) M`)
    have htrans_len : transDFT.length = J * r := matTransposeD_length (0, 0) r J flatDFT
    have htrans_el : ∀ z ∈ transDFT, (fxComplexEnc z).length ≤ 12 * W + 18 := by
      intro z hz; dsimp only [transDFT, matTransposeD] at hz
      rcases List.mem_flatMap.mp hz with ⟨j, hj, hzj⟩
      rcases List.mem_map.mp hzj with ⟨i, hi, rfl⟩
      have hjJ := List.mem_range.mp hj; have hiR := List.mem_range.mp hi
      have hidx : i * J + j < flatDFT.length := by
        rw [hflatDFT_len]
        have : (i + 1) * J ≤ r * J := Nat.mul_le_mul_right J hiR
        have : (i + 1) * J = i * J + J := by ring
        omega
      have hgetD_mem : ∀ (l : List FxComplex) (idx : ℕ), idx < l.length → l.getD idx (0, 0) ∈ l := by
        intro l idx h; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
        exact List.getElem_mem h
      exact hflatDFT_el _ (hgetD_mem flatDFT (i * J + j) hidx)
    have htrans_l : (listBitEnc fxComplexEnc transDFT).length ≤ 30 * ((r + 1) * J * W) := by
      have h1 := listBitEnc_length_le_uniform fxComplexEnc (12 * W + 18) transDFT htrans_el
      rw [htrans_len] at h1
      calc (listBitEnc fxComplexEnc transDFT).length ≤ (J * r) * (2 * (12 * W + 18) + 2) := h1
        _ ≤ ((r + 1) * J) * (30 * W) := Nat.mul_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right J (by omega)) (by omega)
        _ = 30 * ((r + 1) * J * W) := by ring
    have htr_b := hCtr ((r, J), flatDFT) ⟨hr1, hJ1, hflatDFT_len⟩
    dsimp only at htr_b
    have htr_t : (tmFloydTransposeTyped fxComplexEnc (0, 0) M).timeOf ((r, J), flatDFT) ≤ 40 * (Cbase * BT) := by
      have hmin : min (Nat.log 2 r) (Nat.log 2 J) + 2 ≤ L_rJ := by
        have : Nat.log 2 r ≤ Nat.log 2 (r + 1) := Nat.log_mono_right (Nat.le_succ r)
        omega
      have hrJ_le : r * J ≤ (r + 1) * J * W := by
        calc r * J = r * J * 1 := by ring
          _ ≤ (r + 1) * J * W := Nat.mul_le_mul (Nat.mul_le_mul_right J (by omega)) (by omega)
      have hW_rJW : W ≤ (r + 1) * J * W := Nat.le_mul_of_pos_left W (Nat.mul_pos (by omega) hJ1)
      have harg1 : ((listBitEnc fxComplexEnc flatDFT).length + r * J + (natEnc r).length + (natEnc J).length + 1) *
          (min (Nat.log 2 r) (Nat.log 2 J) + 2) ≤ 34 * ((r + 1) * J * W * L_rJ) := by
        calc _ ≤ (34 * ((r + 1) * J * W)) * L_rJ := Nat.mul_le_mul (by omega) hmin
          _ = 34 * ((r + 1) * J * W * L_rJ) := by ring
      have hT2_BT : T2 ≤ BT := by
        have : T2 ≤ (r + 1) * J * T2 * L_rJ := by
          calc T2 = 1 * 1 * T2 * 1 := by ring
            _ ≤ (r + 1) * J * T2 * L_rJ :=
              Nat.mul_le_mul (Nat.mul_le_mul_right T2 (Nat.mul_le_mul (by omega) hJ1)) (by omega)
        omega
      calc (tmFloydTransposeTyped fxComplexEnc (0, 0) M).timeOf ((r, J), flatDFT)
          ≤ Ctr * (35 * BT) := le_trans htr_b.1 (Nat.mul_le_mul_left Ctr (by omega))
        _ = 35 * (Ctr * BT) := by ring
        _ ≤ 40 * (Cbase * BT) := by omega
    have htr_s : (tmFloydTransposeTyped fxComplexEnc (0, 0) M).spaceOf ((r, J), flatDFT) ≤ 40 * (Cbase * BS) := by
      have hrJ_le : r * J ≤ (r + 1) * J * W := by
        calc r * J = r * J * 1 := by ring
          _ ≤ (r + 1) * J * W := Nat.mul_le_mul (Nat.mul_le_mul_right J (by omega)) (by omega)
      have hsm : mulTimeBound M ((natEnc r).length + (natEnc J).length) * maxPushCount M.tm ≤ S24 :=
        le_trans (Nat.mul_le_mul_right _ htm_rJ) hS2_24
      calc (tmFloydTransposeTyped fxComplexEnc (0, 0) M).spaceOf ((r, J), flatDFT)
          ≤ Ctr * (36 * BS) := le_trans htr_b.2.1 (Nat.mul_le_mul_left Ctr (by omega))
        _ = 36 * (Ctr * BS) := by ring
        _ ≤ 40 * (Cbase * BS) := by omega
    -- Bound Step E: `mSlices` (`tmListChunkFast fxComplexEnc M ((J, r), transDFT)`)
    have hslices_eq : slices = chunkExact J r transDFT := chunkExactFast_eq_chunkExact transDFT htrans_len
    have hslices_len : slices.length = J := by rw [hslices_eq]; exact chunkExact_length J r transDFT
    have hslices_sub : ∀ sl ∈ slices, sl.length = r ∧ ∀ z ∈ sl, (fxComplexEnc z).length ≤ 12 * W + 18 := by
      intro sl hsl; rw [hslices_eq] at hsl
      rcases List.mem_map.mp hsl with ⟨k, hk, rfl⟩
      have hkJ := List.mem_range.mp hk
      constructor
      · rw [List.length_take, List.length_drop, htrans_len]
        have h1 : (k + 1) * r ≤ J * r := Nat.mul_le_mul_right r (by omega)
        have h2 : (k + 1) * r = k * r + r := by ring
        omega
      · intro z hz; exact htrans_el z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
    have hslices_l : (listBitEnc (listBitEnc fxComplexEnc) slices).length ≤ 62 * ((r + 1) * J * W) := by
      rw [hslices_eq]
      have h1 := listBitEnc_chunkExact_le fxComplexEnc J r transDFT htrans_len
      have hJ_le : J ≤ (r + 1) * J * W := by
        calc J = 1 * J * 1 := by ring
          _ ≤ (r + 1) * J * W := Nat.mul_le_mul (Nat.mul_le_mul_right J (by omega)) (by omega)
      omega
    have hchkF_b := hCchkF ((J, r), transDFT) htrans_len
    dsimp only at hchkF_b
    have hchkF_t : (tmListChunkFast fxComplexEnc M).timeOf ((J, r), transDFT) ≤ 50 * (Cbase * BT) := by
      have h1 : (J + 1) * ((natEnc J).length + (natEnc r).length + 1) ≤ 6 * ((r + 1) * J * W) := by
        calc (J + 1) * ((natEnc J).length + (natEnc r).length + 1)
            ≤ (2 * J) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ = 6 * (1 * J * W) := by ring
          _ ≤ 6 * ((r + 1) * J * W) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right W (Nat.mul_le_mul_right J (by omega)))
      have h2 : (J + 1) * mulTimeBound M ((natEnc J).length + (natEnc r).length) ≤ 2 * ((r + 1) * J * T2) := by
        calc (J + 1) * mulTimeBound M _ ≤ (2 * J) * T2 := Nat.mul_le_mul (by omega) htm_Jr
          _ = 2 * (1 * J * T2) := by ring
          _ ≤ 2 * ((r + 1) * J * T2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right T2 (Nat.mul_le_mul_right J (by omega)))
      have h3 : (J + 1) * ((natEnc J).length + (natEnc r).length + 1 + mulTimeBound M ((natEnc J).length + (natEnc r).length)) =
          (J + 1) * ((natEnc J).length + (natEnc r).length + 1) + (J + 1) * mulTimeBound M ((natEnc J).length + (natEnc r).length) := by ring
      have harg2 : ((natEnc J).length + 1) * (36 * ((r + 1) * J * W) + 2 * ((r + 1) * J * T2)) ≤ 38 * BT := by
        have ha : L_rJ * (36 * ((r + 1) * J * W) + 2 * ((r + 1) * J * T2)) =
            36 * ((r + 1) * J * W * L_rJ) + 2 * ((r + 1) * J * T2 * L_rJ) := by ring
        exact le_trans (Nat.mul_le_mul_right _ hnJ_log) (by rw [ha]; omega)
      calc (tmListChunkFast fxComplexEnc M).timeOf ((J, r), transDFT)
          ≤ CchkF * (38 * BT) := le_trans hchkF_b.1 (Nat.mul_le_mul_left CchkF (le_trans (Nat.mul_le_mul_left _ (by omega)) harg2))
        _ = 38 * (CchkF * BT) := by ring
        _ ≤ 50 * (Cbase * BT) := by omega
    have hchkF_s : (tmListChunkFast fxComplexEnc M).spaceOf ((J, r), transDFT) ≤ 50 * (Cbase * BS) := by
      have h1 : (J + 1) * ((natEnc J).length + (natEnc r).length + 1) ≤ 6 * ((r + 1) * J * W) := by
        calc (J + 1) * ((natEnc J).length + (natEnc r).length + 1)
            ≤ (2 * J) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ = 6 * (1 * J * W) := by ring
          _ ≤ 6 * ((r + 1) * J * W) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right W (Nat.mul_le_mul_right J (by omega)))
      have h2 : mulTimeBound M ((natEnc J).length + (natEnc r).length) * maxPushCount M.tm ≤ S24 :=
        le_trans (Nat.mul_le_mul_right _ htm_Jr) hS2_24
      calc (tmListChunkFast fxComplexEnc M).spaceOf ((J, r), transDFT)
          ≤ CchkF * (40 * BS) := le_trans hchkF_b.2.1 (Nat.mul_le_mul_left CchkF (by omega))
        _ = 40 * (CchkF * BS) := by ring
        _ ≤ 50 * (Cbase * BS) := by omega
    -- Chain `mCols → mDFTCols → mFlatDFT → mTrans → mSlices → mNonEmptyOut → cond`!
    let mEmptyOut := TM2Spec.pair
      (TM2Spec.const stage1HalfInEnc (listBitEnc natEnc) [])
      (TM2Spec.comp (TM2Spec.pair mJ (TM2Spec.const stage1HalfInEnc (listBitEnc fxComplexEnc) []))
        (tmReplicate (listBitEnc fxComplexEnc)))
    let mCols := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR mP) mFlatCols) (tmListChunkFast natEnc M)
    let mDFTCtx := TM2Spec.pair (TM2Spec.pair mB mJ) (TM2Spec.pair mB3 mOmega)
    let mDFTCols := TM2Spec.comp (TM2Spec.pair mDFTCtx mCols)
      (tmListScanMap stage1DFTCtxEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc) _ (tmStage1DFTColStep M))
    let mFlatDFT := TM2Spec.comp mDFTCols (tmListFlatten fxComplexEnc)
    let mTrans := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR mJ) mFlatDFT)
      (tmFloydTransposeTyped fxComplexEnc (0, 0) M)
    let mSlices := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mJ mR) mTrans) (tmListChunkFast fxComplexEnc M)
    let mNonEmptyOut := TM2Spec.pair mTags mSlices
    have hB_l : (natEnc B).length ≤ W := by omega
    have hB3_l : (natEnc B3).length ≤ W := by omega
    have ⟨hRP_t, hRP_s, hRP_o⟩ := tm_pair_ts mR mP q hR_T hR_S hP_t hP_s hIn_l hr_len hP_l
    have ⟨hRPF_t, hRPF_s, hRPF_o⟩ := tm_pair_ts (TM2Spec.pair mR mP) mFlatCols q hRP_t hRP_s hFlat_T hFlat_S hIn_l hRP_o hflat_l
    have ⟨hCols_t, hCols_s⟩ := tm_comp_ts _ (tmListChunkFast natEnc M) q hRPF_t hRPF_s hchkN_t hchkN_s hIn_l hRPF_o hcols_l
    have ⟨hBJ_t, hBJ_s, hBJ_o⟩ := tm_pair_ts mB mJ q hB_t hB_s hJ_t hJ_s hIn_l hB_l hJ_l
    have ⟨hB3O_t, hB3O_s, hB3O_o⟩ := tm_pair_ts mB3 mOmega q hB3_t hB3_s hOm_t hOm_s hIn_l hB3_l hω
    have ⟨hDCtx_t, hDCtx_s, _⟩ := tm_pair_ts _ _ q hBJ_t hBJ_s hB3O_t hB3O_s hIn_l hBJ_o hB3O_o
    have ⟨hDC_t, hDC_s, hDC_o⟩ := tm_pair_ts mDFTCtx mCols q hDCtx_t hDCtx_s hCols_t hCols_s hIn_l hdftCtx_l hcols_l
    let scanStep : Stage1DFTCtx × List ℕ → Stage1DFTCtx × List FxComplex :=
      fun p => (p.1, bluesteinDFTFn (p.1.1.1, (p.1.2.1, (p.1.2.2, natListToFxFast p.1.1.1 p.1.1.2 p.2))))
    have hscan_eq : listScanMap scanStep dftCtx cols = dftCols :=
      listScanMap_constState_eq
        (fun (ctx : Stage1DFTCtx) (col : List ℕ) =>
          bluesteinDFTFn (ctx.1.1, (ctx.2.1, (ctx.2.2, natListToFxFast ctx.1.1 ctx.1.2 col))))
        dftCtx cols
    have hdftCols_l' : (listBitEnc (listBitEnc fxComplexEnc) (listScanMap scanStep dftCtx cols)).length ≤ 64 * ((r + 1) * J * W) := by
      rw [hscan_eq]; exact hdftCols_l
    have hCols_T : mCols.timeOf q ≤ 2 * 10 ^ 8 * (Cbase * BT) := le_trans hCols_t (by omega)
    have hCols_S : mCols.spaceOf q ≤ 2 * 10 ^ 5 * (Cbase * BS) := le_trans hCols_s (by omega)
    have hDCtx_T : mDFTCtx.timeOf q ≤ 10 ^ 6 * (Cbase * BT) := le_trans hDCtx_t (by omega)
    have hDCtx_S : mDFTCtx.spaceOf q ≤ 10 ^ 5 * (Cbase * BS) := le_trans hDCtx_s (by omega)
    have ⟨hDC_t2, hDC_s2, hDC_o2⟩ := tm_pair_ts mDFTCtx mCols q hDCtx_T hDCtx_S hCols_T hCols_S hIn_l hdftCtx_l hcols_l
    have ⟨hDFTCols_t, hDFTCols_s⟩ := tm_comp_ts (TM2Spec.pair mDFTCtx mCols)
      (tmListScanMap stage1DFTCtxEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc) scanStep (tmStage1DFTColStep M)) q
      hDC_t2 hDC_s2 hdftCols_t hdftCols_s hIn_l hDC_o2 hdftCols_l'
    have hDFTCols_T : mDFTCols.timeOf q ≤ 10 ^ 9 * (Cbase * BT) := le_trans hDFTCols_t (by omega)
    have hDFTCols_S : mDFTCols.spaceOf q ≤ 10 ^ 6 * (Cbase * BS) := le_trans hDFTCols_s (by omega)
    have hfl_t' : (tmListFlatten fxComplexEnc).timeOf (listScanMap scanStep dftCtx cols) ≤ 65 * (Cbase * BT) := by
      rw [hscan_eq]; exact hfl_t
    have hfl_s' : (tmListFlatten fxComplexEnc).spaceOf (listScanMap scanStep dftCtx cols) ≤ 65 * (Cbase * BS) := by
      rw [hscan_eq]; exact hfl_s
    have hflatDFT_l' : (listBitEnc fxComplexEnc (listScanMap scanStep dftCtx cols).flatten).length ≤ 30 * ((r + 1) * J * W) := by
      rw [hscan_eq]; exact hflatDFT_l
    have ⟨hFDFT_t, hFDFT_s⟩ := tm_comp_ts mDFTCols (tmListFlatten fxComplexEnc) q
      hDFTCols_T hDFTCols_S hfl_t' hfl_s' hIn_l hdftCols_l' hflatDFT_l'
    have hFDFT_T : mFlatDFT.timeOf q ≤ 3 * 10 ^ 9 * (Cbase * BT) := le_trans hFDFT_t (by omega)
    have hFDFT_S : mFlatDFT.spaceOf q ≤ 3 * 10 ^ 6 * (Cbase * BS) := le_trans hFDFT_s (by omega)
    have ⟨hRJ_t, hRJ_s, hRJ_o⟩ := tm_pair_ts mR mJ q hR_T hR_S hJ_t hJ_s hIn_l hr_len hJ_l
    have ⟨hRJF_t, hRJF_s, hRJF_o⟩ := tm_pair_ts (TM2Spec.pair mR mJ) mFlatDFT q
      hRJ_t hRJ_s hFDFT_T hFDFT_S hIn_l hRJ_o hflatDFT_l'
    have htr_t' : (tmFloydTransposeTyped fxComplexEnc (0, 0) M).timeOf ((r, J), (listScanMap scanStep dftCtx cols).flatten) ≤ 40 * (Cbase * BT) := by
      rw [hscan_eq]; exact htr_t
    have htr_s' : (tmFloydTransposeTyped fxComplexEnc (0, 0) M).spaceOf ((r, J), (listScanMap scanStep dftCtx cols).flatten) ≤ 40 * (Cbase * BS) := by
      rw [hscan_eq]; exact htr_s
    have htrans_l' : (listBitEnc fxComplexEnc (matTransposeD (0, 0) r J (listScanMap scanStep dftCtx cols).flatten)).length ≤ 30 * ((r + 1) * J * W) := by
      rw [hscan_eq]; exact htrans_l
    have ⟨hTrans_t, hTrans_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mR mJ) mFlatDFT)
      (tmFloydTransposeTyped fxComplexEnc (0, 0) M) q
      hRJF_t hRJF_s htr_t' htr_s' hIn_l hRJF_o htrans_l'
    have hTrans_T : mTrans.timeOf q ≤ 2 * 10 ^ 10 * (Cbase * BT) := le_trans hTrans_t (by omega)
    have hTrans_S : mTrans.spaceOf q ≤ 10 ^ 7 * (Cbase * BS) := le_trans hTrans_s (by omega)
    have ⟨hJR_t, hJR_s, hJR_o⟩ := tm_pair_ts mJ mR q hJ_t hJ_s hR_T hR_S hIn_l hJ_l hr_len
    have ⟨hJRT_t, hJRT_s, hJRT_o⟩ := tm_pair_ts (TM2Spec.pair mJ mR) mTrans q
      hJR_t hJR_s hTrans_T hTrans_S hIn_l hJR_o htrans_l'
    have hchkF_t' : (tmListChunkFast fxComplexEnc M).timeOf ((J, r), matTransposeD (0, 0) r J (listScanMap scanStep dftCtx cols).flatten) ≤ 50 * (Cbase * BT) := by
      rw [hscan_eq]; exact hchkF_t
    have hchkF_s' : (tmListChunkFast fxComplexEnc M).spaceOf ((J, r), matTransposeD (0, 0) r J (listScanMap scanStep dftCtx cols).flatten) ≤ 50 * (Cbase * BS) := by
      rw [hscan_eq]; exact hchkF_s
    have hslices_l' : (listBitEnc (listBitEnc fxComplexEnc) (chunkExactFast J r (matTransposeD (0, 0) r J (listScanMap scanStep dftCtx cols).flatten))).length ≤ 62 * ((r + 1) * J * W) := by
      rw [hscan_eq]; exact hslices_l
    have ⟨hSl_t, hSl_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mJ mR) mTrans) (tmListChunkFast fxComplexEnc M) q
      hJRT_t hJRT_s hchkF_t' hchkF_s' hIn_l hJRT_o hslices_l'
    have ⟨hNE_t, hNE_s, hNE_o⟩ := tm_pair_ts mTags mSlices q
      hTags_T hTags_S hSl_t hSl_s hIn_l htags_l hslices_l'
    have hout_l : (stage1HalfOutEnc (tags, slices)).length ≤ 200 * ((r + 1) * J * W) := by
      dsimp only [stage1HalfOutEnc]; rw [pairBitEnc_length]; dsimp only
      have : 1 ≤ (r + 1) * J * W := Nat.mul_pos (Nat.mul_pos (by omega) hJ1) (by omega)
      omega
    have hNE_T : mNonEmptyOut.timeOf q ≤ 2 * 10 ^ 11 * (Cbase * BT) := le_trans hNE_t (by omega)
    have hNE_S : mNonEmptyOut.spaceOf q ≤ 10 ^ 8 * (Cbase * BS) := le_trans hNE_s (by omega)
    have hcond_t_br : (if decide (r = 0) then mEmptyOut.timeOf q else mNonEmptyOut.timeOf q) ≤ 2 * 10 ^ 11 * (Cbase * BT) := by
      simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hNE_T
    have hcond_s_br : (if decide (r = 0) then mEmptyOut.spaceOf q else mNonEmptyOut.spaceOf q) ≤ 10 ^ 8 * (Cbase * BS) := by
      simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hNE_S
    have hcond_o_br : (stage1HalfOutEnc (if decide (r = 0) then ([], List.replicate J []) else (tags, chunkExactFast J r (matTransposeD (0, 0) r J (listScanMap scanStep dftCtx cols).flatten)))).length ≤ 200 * ((r + 1) * J * W) := by
      simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [hscan_eq]; exact hout_l
    have ⟨hCond_t, hCond_s⟩ := tm_cond_ts mIsZero mEmptyOut mNonEmptyOut q hIs0_T hIs0_S hcond_t_br hcond_s_br hIn_l hcond_o_br
    have hmul_BT : (10 ^ 12 * Cbase) * BT = 10 ^ 12 * (Cbase * BT) := by ring
    have hmul_BS : (10 ^ 12 * Cbase) * BS = 10 ^ 12 * (Cbase * BS) := by ring
    have hmul_O : (10 ^ 12 * Cbase) * ((r + 1) * J * W) = 10 ^ 12 * (Cbase * ((r + 1) * J * W)) := by ring
    have h1_O : (r + 1) * J * W ≤ Cbase * ((r + 1) * J * W) := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨?_, ?_, heq_fn, ?_, ?_, ?_, ?_⟩
    · unfold tmConvStage1Half; rw [tmSpecCongr_timeOf]
      change (TM2Spec.cond mIsZero mEmptyOut mNonEmptyOut).timeOf q ≤ _
      rw [hr_eq]
      change (TM2Spec.cond mIsZero mEmptyOut mNonEmptyOut).timeOf q ≤ (10 ^ 12 * Cbase) * BT
      exact le_trans hCond_t (by omega)
    · unfold tmConvStage1Half; rw [tmSpecCongr_spaceOf]
      change (TM2Spec.cond mIsZero mEmptyOut mNonEmptyOut).spaceOf q ≤ _
      rw [hr_eq]
      change (TM2Spec.cond mIsZero mEmptyOut mNonEmptyOut).spaceOf q ≤ (10 ^ 12 * Cbase) * BS
      exact le_trans hCond_s (by omega)
    · rw [hres_eq]; exact hslices_len
    · rw [hr_eq, hres_eq]; exact hslices_sub
    · rw [hres_eq]; exact htags_el
    · rw [hr_eq, hres_eq]; omega

attribute [irreducible] tmConvStage1Half

/-! ### Stage-1 Pair Machine (`tmConvStage1Pair M`) -/

/-- Input for `tmConvStage1Pair M`: `((cp, isWeighted), (ω, (xs, ys)))`. -/
abbrev Stage1PairIn := (ConvParams × Bool) × (FxComplex × (List ℕ × List ℕ))
abbrev stage1PairInEnc : Stage1PairIn → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc boolBitEnc)
    (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))

/-- Output for `tmConvStage1Pair M`: `((uTags, uSlices), (vTags, vSlices))`. -/
abbrev Stage1PairOut := Stage1HalfOut × Stage1HalfOut
abbrev stage1PairOutEnc : Stage1PairOut → List Bool :=
  pairBitEnc stage1HalfOutEnc stage1HalfOutEnc

/-- Pure function computed by `tmConvStage1Pair M`. -/
def stage1PairFastFn (q : Stage1PairIn) : Stage1PairOut :=
  (stage1HalfFastFn ((q.1.1, (true, q.1.2)), (q.2.1, q.2.2.1)),
   stage1HalfFastFn ((q.1.1, (false, q.1.2)), (q.2.1, q.2.2.2)))

/-- Full Stage-1 pair machine (`tmConvStage1Pair M`): runs `tmConvStage1Half M` on `(isX := true, xs)`
and `(isX := false, ys)` with the same `isWeighted` flag and `ω`. -/
noncomputable def tmConvStage1Pair
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec stage1PairInEnc stage1PairOutEnc stage1PairFastFn :=
  let mL := TM2Spec.fst (pairBitEnc convParamsEnc boolBitEnc)
    (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
  let mR := TM2Spec.snd (pairBitEnc convParamsEnc boolBitEnc)
    (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
  let mCp := TM2Spec.comp mL (TM2Spec.fst convParamsEnc boolBitEnc)
  let mW := TM2Spec.comp mL (TM2Spec.snd convParamsEnc boolBitEnc)
  let mOm := TM2Spec.comp mR (TM2Spec.fst fxComplexEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
  let mXY := TM2Spec.comp mR (TM2Spec.snd fxComplexEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
  let mXs := TM2Spec.comp mXY (TM2Spec.fst (listBitEnc natEnc) (listBitEnc natEnc))
  let mYs := TM2Spec.comp mXY (TM2Spec.snd (listBitEnc natEnc) (listBitEnc natEnc))
  let mT := TM2Spec.const stage1PairInEnc boolBitEnc true
  let mF := TM2Spec.const stage1PairInEnc boolBitEnc false
  let mHalfX := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp (TM2Spec.pair mT mW)) (TM2Spec.pair mOm mXs))
    (tmConvStage1Half M)
  let mHalfY := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp (TM2Spec.pair mF mW)) (TM2Spec.pair mOm mYs))
    (tmConvStage1Half M)
  tmSpecCongr (TM2Spec.pair mHalfX mHalfY) (fun _ => rfl)

/-- **Complexity & Output Bounds for `tmConvStage1Pair M` (Lemma 9 Stage 1 Pair):** -/
theorem tmConvStage1Pair_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (isWeighted : Bool) (ω : FxComplex) (xs ys : List ℕ) (W ρ3 : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ cpB2 cp → 1 ≤ cpP cp → cpP cp ≤ cpJ cp →
      (convParamsEnc cp).length + cpB cp + cpB3 cp + cpS cp + cpB2 cp * cpR4 cp + 100 ≤ W →
      3 * cpB3 cp + 14 ≤ W →
      (fxComplexEnc ω).length ≤ W →
      (∀ x ∈ xs, (natEnc x).length ≤ W ∧ x < cpP cp * cpB2 cp * cpW3 cp) →
      (∀ y ∈ ys, (natEnc y).length ≤ W ∧ y < cpP cp * cpB2 cp * cpW3 cp) →
      2 * (cpB cp + (natEnc (if isWeighted then (xs.map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum else xs.length)).length) + 10 ≤ W →
      2 * (cpB cp + (natEnc (if isWeighted then (ys.map fun y => 2 ^ (cpR4 cp * ((y / cpW3 cp) % cpB2 cp))).sum else ys.length)).length) + 10 ≤ W →
      (∀ j < 2 * cpJ cp, (fxComplexEnc (chirpState (cpB cp) ω j).1).length ≤ W ∧
        (fxComplexEnc (chirpState (cpB cp) ω j).2).length ≤ W) →
      let q : Stage1PairIn := ((cp, isWeighted), (ω, (xs, ys)))
      let res := stage1PairFastFn q
      res.1.1.length ≤ ρ3 → res.2.1.length ≤ ρ3 →
      let J := cpJ cp
      let B3 := cpB3 cp
      let N := xs.length + ys.length
      let L_N := Nat.log 2 (N + 1) + 2
      let L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2
      (tmConvStage1Pair M).timeOf q ≤
        C * ((ρ3 + 1) * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (2 * W) + W) * L_rJ) +
          (N + 1) * (L_N * W ^ 2 + mulTimeBound M (48 * W))) ∧
      (tmConvStage1Pair M).spaceOf q ≤
        C * ((ρ3 + 1) * J * W + mulTimeBound M (3 * J * B3) * maxPushCount M.tm +
          mulTimeBound M (48 * W) * maxPushCount M.tm + (N + 1) * W) ∧
      res.1 = stage1HalfFn cp true isWeighted ω xs ∧
      res.2 = stage1HalfFn cp false isWeighted ω ys ∧
      (stage1PairOutEnc res).length ≤ C * ((ρ3 + 1) * J * W) := by
  obtain ⟨Ch, hCh⟩ := tmConvStage1Half_bounds M
  refine ⟨1000 * Ch + 1000000, fun cp isW ω xs ys W ρ3 hW1 hQ hB2 hP hPJ hW hB3W hω hxs hys hSx hSy hch hr1 hr2 => ?_⟩
  set q : Stage1PairIn := ((cp, isW), (ω, (xs, ys)))
  dsimp only [stage1PairFastFn, q] at hr1 hr2
  set J := cpJ cp; set B3 := cpB3 cp; set N := xs.length + ys.length
  set L_N := Nat.log 2 (N + 1) + 2
  set L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2
  set BT := (ρ3 + 1) * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (2 * W) + W) * L_rJ) +
    (N + 1) * (L_N * W ^ 2 + mulTimeBound M (48 * W))
  set BS := (ρ3 + 1) * J * W + mulTimeBound M (3 * J * B3) * maxPushCount M.tm +
    mulTimeBound M (48 * W) * maxPushCount M.tm + (N + 1) * W
  have hJ1 : 1 ≤ J := by dsimp only [J, cpJ]; exact Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * W := Nat.mul_le_mul_left W (by omega)
      _ = W ^ 2 := (sq W).symm
  have hNW_BT : (N + 1) * W ≤ BT := by
    have ha : W ≤ L_N * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (by omega))
    have hb : (N + 1) * W ≤ (N + 1) * (L_N * W ^ 2 + mulTimeBound M (48 * W)) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hrJW_BT : (ρ3 + 1) * J * W ≤ BT := by
    have ha : J * W ≤ J * (mulTimeBound M (2 * W) + W) * L_rJ := by
      calc J * W ≤ J * (mulTimeBound M (2 * W) + W) := Nat.mul_le_mul_left J (Nat.le_add_left _ _)
        _ ≤ J * (mulTimeBound M (2 * W) + W) * L_rJ := Nat.le_mul_of_pos_right _ (by omega)
    have hb : (ρ3 + 1) * J * W ≤ (ρ3 + 1) * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (2 * W) + W) * L_rJ) := by
      calc (ρ3 + 1) * J * W = (ρ3 + 1) * (J * W) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (le_trans ha (Nat.le_add_left _ _))
    omega
  have hW_BT : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W (by omega)) hNW_BT
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (by omega)) (by omega : (N + 1) * W ≤ BS)
  have hbx := hCh cp true isW ω xs W hW1 hQ hB2 hP hPJ hW hB3W hω (fun x hx => (hxs x hx).1) (fun x hx => (hxs x hx).2) hSx hch
  have hby := hCh cp false isW ω ys W hW1 hQ hB2 hP hPJ hW hB3W hω (fun y hy => (hys y hy).1) (fun y hy => (hys y hy).2) hSy hch
  dsimp only at hbx hby
  have hbx_t : (tmConvStage1Half M).timeOf ((cp, (true, isW)), (ω, xs)) ≤ Ch * BT := by
    refine le_trans hbx.1 (Nat.mul_le_mul_left Ch ?_)
    have h1 : Nat.log 2 (xs.length + 1) + 2 ≤ L_N := by
      have := Nat.log_mono_right (b := 2) (show xs.length + 1 ≤ N + 1 by omega); omega
    have h2 : Nat.log 2 (J + 1) + Nat.log 2 ((stage1HalfFastFn ((cp, (true, isW)), (ω, xs))).1.length + 1) + 2 ≤ L_rJ := by
      have := Nat.log_mono_right (b := 2) (show (stage1HalfFastFn ((cp, (true, isW)), (ω, xs))).1.length + 1 ≤ ρ3 + 1 by omega); omega
    exact Nat.add_le_add
      (Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _))
      (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _))
  have hbx_s : (tmConvStage1Half M).spaceOf ((cp, (true, isW)), (ω, xs)) ≤ Ch * BS :=
    le_trans hbx.2.1 (Nat.mul_le_mul_left Ch (by
      have h1 : ((stage1HalfFastFn ((cp, (true, isW)), (ω, xs))).1.length + 1) * J * W ≤ (ρ3 + 1) * J * W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul_right J (by omega))
      have h2 : (xs.length + 1) * W ≤ (N + 1) * W := Nat.mul_le_mul_right W (by omega)
      dsimp only [BS, J, B3] at h1 ⊢; omega))
  have hbx_o : (stage1HalfOutEnc (stage1HalfFastFn ((cp, (true, isW)), (ω, xs)))).length ≤ Ch * ((ρ3 + 1) * J * W) :=
    le_trans hbx.2.2.2.2.2.2 (Nat.mul_le_mul_left Ch (Nat.mul_le_mul_right W (Nat.mul_le_mul_right J (by omega))))
  have hby_t : (tmConvStage1Half M).timeOf ((cp, (false, isW)), (ω, ys)) ≤ Ch * BT := by
    refine le_trans hby.1 (Nat.mul_le_mul_left Ch ?_)
    have h1 : Nat.log 2 (ys.length + 1) + 2 ≤ L_N := by
      have := Nat.log_mono_right (b := 2) (show ys.length + 1 ≤ N + 1 by omega); omega
    have h2 : Nat.log 2 (J + 1) + Nat.log 2 ((stage1HalfFastFn ((cp, (false, isW)), (ω, ys))).1.length + 1) + 2 ≤ L_rJ := by
      have := Nat.log_mono_right (b := 2) (show (stage1HalfFastFn ((cp, (false, isW)), (ω, ys))).1.length + 1 ≤ ρ3 + 1 by omega); omega
    exact Nat.add_le_add
      (Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _))
      (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _))
  have hby_s : (tmConvStage1Half M).spaceOf ((cp, (false, isW)), (ω, ys)) ≤ Ch * BS :=
    le_trans hby.2.1 (Nat.mul_le_mul_left Ch (by
      have h1 : ((stage1HalfFastFn ((cp, (false, isW)), (ω, ys))).1.length + 1) * J * W ≤ (ρ3 + 1) * J * W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul_right J (by omega))
      have h2 : (ys.length + 1) * W ≤ (N + 1) * W := Nat.mul_le_mul_right W (by omega)
      dsimp only [BS, J, B3] at h1 ⊢; omega))
  have hby_o : (stage1HalfOutEnc (stage1HalfFastFn ((cp, (false, isW)), (ω, ys)))).length ≤ Ch * ((ρ3 + 1) * J * W) :=
    le_trans hby.2.2.2.2.2.2 (Nat.mul_le_mul_left Ch (Nat.mul_le_mul_right W (Nat.mul_le_mul_right J (by omega))))
  -- Input bit-lengths
  have hcp_l : (convParamsEnc cp).length ≤ W := by omega
  have hxs_l : (listBitEnc natEnc xs).length ≤ 3 * ((N + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W xs (fun x hx => (hxs x hx).1)
    calc _ ≤ xs.length * (2 * W + 2) := h1
      _ ≤ (N + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((N + 1) * W) := by ring
  have hys_l : (listBitEnc natEnc ys).length ≤ 3 * ((N + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W ys (fun y hy => (hys y hy).1)
    calc _ ≤ ys.length * (2 * W + 2) := h1
      _ ≤ (N + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((N + 1) * W) := by ring
  have hXY_l : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) (xs, ys)).length ≤ 10 * ((N + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only
    have : W ≤ (N + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
  have hL_l : (pairBitEnc convParamsEnc boolBitEnc (cp, isW)).length ≤ 3 * W := by
    rw [pairBitEnc_length]; dsimp only; have : (boolBitEnc isW).length = 1 := rfl; omega
  have hR_l : (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (ω, (xs, ys))).length ≤ 13 * ((N + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only
    have : W ≤ (N + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
  have hIn_l : (stage1PairInEnc q).length ≤ 20 * ((N + 1) * W) := by
    dsimp only [stage1PairInEnc, q]; rw [pairBitEnc_length]; dsimp only
    have : W ≤ (N + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
  -- Chain `tmConvStage1Pair` with flat combinators!
  let mL := TM2Spec.fst (pairBitEnc convParamsEnc boolBitEnc)
    (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
  let mR := TM2Spec.snd (pairBitEnc convParamsEnc boolBitEnc)
    (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
  let mCp := TM2Spec.comp mL (TM2Spec.fst convParamsEnc boolBitEnc)
  let mW := TM2Spec.comp mL (TM2Spec.snd convParamsEnc boolBitEnc)
  let mOm := TM2Spec.comp mR (TM2Spec.fst fxComplexEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
  let mXY := TM2Spec.comp mR (TM2Spec.snd fxComplexEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
  let mXs := TM2Spec.comp mXY (TM2Spec.fst (listBitEnc natEnc) (listBitEnc natEnc))
  let mYs := TM2Spec.comp mXY (TM2Spec.snd (listBitEnc natEnc) (listBitEnc natEnc))
  let mT := TM2Spec.const stage1PairInEnc boolBitEnc true
  let mF := TM2Spec.const stage1PairInEnc boolBitEnc false
  let mHalfX := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp (TM2Spec.pair mT mW)) (TM2Spec.pair mOm mXs))
    (tmConvStage1Half M)
  let mHalfY := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp (TM2Spec.pair mF mW)) (TM2Spec.pair mOm mYs))
    (tmConvStage1Half M)
  have h1_b : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have ⟨hL_t, hL_s⟩ := tm_fst_ts _ _ q hL_l hR_l
  have ⟨hR_t, hR_s⟩ := tm_snd_ts _ _ q hL_l hR_l
  have ⟨hCp_f_t, hCp_f_s⟩ := tm_fst_ts convParamsEnc boolBitEnc (cp, isW) hcp_l (h1_b isW)
  have ⟨hCp_t, hCp_s⟩ := tm_comp_ts mL (TM2Spec.fst _ _) q hL_t hL_s hCp_f_t hCp_f_s hIn_l hL_l hcp_l
  have ⟨hW_f_t, hW_f_s⟩ := tm_snd_ts convParamsEnc boolBitEnc (cp, isW) hcp_l (h1_b isW)
  have ⟨hW_t, hW_s⟩ := tm_comp_ts mL (TM2Spec.snd _ _) q hL_t hL_s hW_f_t hW_f_s hIn_l hL_l (h1_b isW)
  have ⟨hOm_f_t, hOm_f_s⟩ := tm_fst_ts fxComplexEnc _ (ω, (xs, ys)) hω hXY_l
  have ⟨hOm_t, hOm_s⟩ := tm_comp_ts mR (TM2Spec.fst _ _) q hR_t hR_s hOm_f_t hOm_f_s hIn_l hR_l hω
  have ⟨hXY_f_t, hXY_f_s⟩ := tm_snd_ts fxComplexEnc _ (ω, (xs, ys)) hω hXY_l
  have ⟨hXY_t, hXY_s⟩ := tm_comp_ts mR (TM2Spec.snd _ _) q hR_t hR_s hXY_f_t hXY_f_s hIn_l hR_l hXY_l
  have ⟨hXs_f_t, hXs_f_s⟩ := tm_fst_ts (listBitEnc natEnc) (listBitEnc natEnc) (xs, ys) hxs_l hys_l
  have ⟨hXs_t, hXs_s⟩ := tm_comp_ts mXY (TM2Spec.fst _ _) q hXY_t hXY_s hXs_f_t hXs_f_s hIn_l hXY_l hxs_l
  have ⟨hYs_f_t, hYs_f_s⟩ := tm_snd_ts (listBitEnc natEnc) (listBitEnc natEnc) (xs, ys) hxs_l hys_l
  have ⟨hYs_t, hYs_s⟩ := tm_comp_ts mXY (TM2Spec.snd _ _) q hXY_t hXY_s hYs_f_t hYs_f_s hIn_l hXY_l hys_l
  have ⟨hT_t, hT_s⟩ := tm_const_ts stage1PairInEnc boolBitEnc true q hIn_l (h1_b true)
  have ⟨hF_t, hF_s⟩ := tm_const_ts stage1PairInEnc boolBitEnc false q hIn_l (h1_b false)
  have ⟨hTW_t, hTW_s, hTW_o⟩ := tm_pair_ts mT mW q hT_t hT_s hW_t hW_s hIn_l (h1_b true) (h1_b isW)
  have ⟨hFW_t, hFW_s, hFW_o⟩ := tm_pair_ts mF mW q hF_t hF_s hW_t hW_s hIn_l (h1_b false) (h1_b isW)
  have ⟨hCTW_t, hCTW_s, hCTW_o⟩ := tm_pair_ts mCp (TM2Spec.pair mT mW) q hCp_t hCp_s hTW_t hTW_s hIn_l hcp_l hTW_o
  have ⟨hCFW_t, hCFW_s, hCFW_o⟩ := tm_pair_ts mCp (TM2Spec.pair mF mW) q hCp_t hCp_s hFW_t hFW_s hIn_l hcp_l hFW_o
  have ⟨hOX_t, hOX_s, hOX_o⟩ := tm_pair_ts mOm mXs q hOm_t hOm_s hXs_t hXs_s hIn_l hω hxs_l
  have ⟨hOY_t, hOY_s, hOY_o⟩ := tm_pair_ts mOm mYs q hOm_t hOm_s hYs_t hYs_s hIn_l hω hys_l
  have ⟨hIX_t, hIX_s, hIX_o⟩ := tm_pair_ts _ _ q hCTW_t hCTW_s hOX_t hOX_s hIn_l hCTW_o hOX_o
  have ⟨hIY_t, hIY_s, hIY_o⟩ := tm_pair_ts _ _ q hCFW_t hCFW_s hOY_t hOY_s hIn_l hCFW_o hOY_o
  have ⟨hHX_t, hHX_s⟩ := tm_comp_ts _ (tmConvStage1Half M) q hIX_t hIX_s hbx_t hbx_s hIn_l hIX_o hbx_o
  have ⟨hHY_t, hHY_s⟩ := tm_comp_ts _ (tmConvStage1Half M) q hIY_t hIY_s hby_t hby_s hIn_l hIY_o hby_o
  have ⟨hAll_t, hAll_s, hAll_o⟩ := tm_pair_ts mHalfX mHalfY q hHX_t hHX_s hHY_t hHY_s hIn_l hbx_o hby_o
  have hCh_O_BT : Ch * ((ρ3 + 1) * J * W) ≤ Ch * BT := Nat.mul_le_mul_left Ch hrJW_BT
  have hCh_O_BS : Ch * ((ρ3 + 1) * J * W) ≤ Ch * BS := Nat.mul_le_mul_left Ch (by omega)
  have hdistT : (1000 * Ch + 1000000) * BT = 1000 * (Ch * BT) + 1000000 * BT := by ring
  have hdistS : (1000 * Ch + 1000000) * BS = 1000 * (Ch * BS) + 1000000 * BS := by ring
  have hdistO : (1000 * Ch + 1000000) * ((ρ3 + 1) * J * W) =
      1000 * (Ch * ((ρ3 + 1) * J * W)) + 1000000 * ((ρ3 + 1) * J * W) := by ring
  have h1_O : 1 ≤ (ρ3 + 1) * J * W := Nat.mul_pos (Nat.mul_pos (by omega) hJ1) (by omega)
  refine ⟨?_, ?_, hbx.2.2.1, hby.2.2.1, ?_⟩
  · unfold tmConvStage1Pair
    change (TM2Spec.pair mHalfX mHalfY).timeOf q ≤ (1000 * Ch + 1000000) * BT
    omega
  · unfold tmConvStage1Pair
    change (TM2Spec.pair mHalfX mHalfY).spaceOf q ≤ (1000 * Ch + 1000000) * BS
    omega
  · dsimp only [q] at hAll_o
    change (pairBitEnc stage1HalfOutEnc stage1HalfOutEnc
      (stage1HalfFastFn ((cp, (true, isW)), (ω, xs)), stage1HalfFastFn ((cp, (false, isW)), (ω, ys)))).length ≤
      (1000 * Ch + 1000000) * ((ρ3 + 1) * J * W)
    omega

attribute [irreducible] tmConvStage1Pair

end PrimeFinTM2.TM2.CompressedConvolution
