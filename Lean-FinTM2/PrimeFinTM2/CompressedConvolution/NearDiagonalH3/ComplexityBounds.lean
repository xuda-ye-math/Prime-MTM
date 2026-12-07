import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.OffDiagonalEvaluation

/-!
# Complexity Bounds for `H₃` Near-Diagonal Off-Diagonal Evaluation

Proves flat time and working-space bounds for `tmH3NearOffDiag M` (`OffDiagonalEvaluation.lean`)
under `H3DyadicSizeHyp`:
- `h3NearBT` & `h3NearBS`: flat time/space budgets matching the near-diagonal analysis of Section 4.3 of `Paper/main.tex`
  with **zero extra `h` factor** on Stage 2 polynomial multiplication.
- `tmH3NearOffDiag_bounds`:
  `(tmH3NearOffDiag M).timeOf inp ≤ C * h3NearBT ...`,
  `(tmH3NearOffDiag M).spaceOf inp ≤ C * h3NearBS ...`,
  plus output encoding size bounds.
-/

namespace PrimeFinTM2.TM2.CompressedConvolution

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields
open Computability

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatBitLen tmNatISqrt tmNatDiv tmNatMod
  tmNatDivMod tmNatAdd tmNatSub tmNatEq tmNatLe tmNatLt tmNatMod2 tmNatShiftL tmRange
  tmListScanMap tmListFlatten tmReplicate tmListSlice tmListRev tmZipList
  tmFloydTransposeTyped tmListFoldl tmListMap
  tmComputeOmega tmStage4CompParamsOf tmStage4ChanParamsOf

/-! ## Section 1: Pure Structural & Encoding Helpers -/

private lemma stage1HalfFastFn_tags_strict (cp : ConvParams) (isX isW : Bool) (ω : FxComplex) (xs : List ℕ)
    (hP : 1 ≤ cpP cp) (hPJ : cpP cp ≤ cpJ cp) :
    (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1.Pairwise (· < ·) := by
  rw [stage1HalfFastFn_eq_stage1HalfFn cp isX isW ω xs hP hPJ]
  dsimp only [stage1HalfFn]
  set recs := xs.map (stage1MakeRec (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpP cp) isX isW)
  set sorted := mergeSortNatPair recs
  set kv := stage1Collapse sorted
  have hsort : sorted.Pairwise (fun a b => a.1 ≤ b.1) := mergeSortNatPair_sorted recs
  obtain ⟨hkv_pw, _, _⟩ := stage1Collapse_spec sorted hsort
  obtain ⟨htags_pw, _, _, _, _⟩ := stage1Pack_spec hP kv hkv_pw
  exact htags_pw

private lemma zip_map_fst_prefix {α β : Type} (xs : List α) (ys : List β) :
    (xs.zip ys).map Prod.fst = xs.take (min xs.length ys.length) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys => simp [ih]

private lemma pairwise_take {α : Type} {R : α → α → Prop} {xs : List α} (h : xs.Pairwise R) (n : ℕ) :
    (xs.take n).Pairwise R := h.sublist (List.take_sublist n xs)

private lemma h3DyadicStage1Fn_node_tags_ok
    (cp : ConvParams) (X L yI e L2 : ℕ) (ω : FxComplex)
    (hW1 : 1 ≤ cpW1 cp) (hQ : 1 ≤ cpQ cp) (hB2 : 1 ≤ cpB2 cp)
    (hP : 1 ≤ cpP cp) (hPJ : cpP cp ≤ cpJ cp)
    (hyI_ev : 2 ∣ yI) (hL2_ev : 2 ∣ L2) (hL2_eq : L2 = cpP cp * cpB2 cp * cpW3 cp) :
    let s1Out := h3DyadicStage1Fn ((cp, (X, (L, yI))), (e, (L2, ω)))
    ∀ nd ∈ s1Out.1.2.1 ++ s1Out.1.2.2 ++ s1Out.2.1 ++ s1Out.2.2,
      ∀ u ∈ nd, (u.map Prod.fst).Pairwise (· < ·) ∧ ∀ p ∈ u, p.1 < cpQ cp * cpW1 cp := by
  intro s1Out
  set h := 2 ^ e; set J := cpJ cp
  set us := h3NearUsFn (((yI, L2), (X, L)), h)
  set vs := h3NearVsFn ((yI, L2), h)
  have hhalf : ∀ (isX isW : Bool) (ls : List (List ℕ)),
      (∀ xs ∈ ls, ∀ x ∈ xs, x < cpP cp * cpB2 cp * cpW3 cp) →
      ∀ nd ∈ (dyadicS1HalfBuildFn (((cp, (isX, isW)), (ω, h)), ls)).2,
        ∀ u ∈ nd, (u.map Prod.fst).Pairwise (· < ·) ∧ ∀ p ∈ u, p.1 < cpQ cp * cpW1 cp := by
    intro isX isW ls hls nd hnd u hu
    dsimp only [dyadicS1HalfBuildFn] at hnd
    set flat := (List.map dyadicS1ZipOneFn (List.map (fun xs => stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))) ls)).flatten
    set trans := matTransposeD ([] : NodePairs) h J flat
    have htr_len : trans.length = J * h := matTransposeD_length ..
    dsimp only [J] at htr_len ⊢
    rw [chunkExactFast_eq_chunkExact _ htr_len] at hnd
    unfold chunkExact at hnd
    rcases List.mem_map.mp hnd with ⟨k, _, rfl⟩
    have hu_tr : u ∈ trans := List.mem_of_mem_drop (List.mem_of_mem_take hu)
    dsimp only [trans] at hu_tr
    unfold matTransposeD at hu_tr
    rcases List.mem_flatMap.mp hu_tr with ⟨j, _, hu_j⟩
    rcases List.mem_map.mp hu_j with ⟨i, _, rfl⟩
    set pos := i * J + j
    by_cases hpos : pos < flat.length
    · have hget : flat.getD pos [] = flat[pos]'hpos := by simp [List.getD_eq_getElem?_getD, hpos]
      rw [hget]
      have hmem_fl : flat[pos]'hpos ∈ flat := List.getElem_mem hpos
      rcases List.mem_flatten.mp hmem_fl with ⟨grp, hgrp, hu_grp⟩
      rcases List.mem_map.mp hgrp with ⟨s, hs, rfl⟩
      rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
      dsimp only [dyadicS1ZipOneFn] at hu_grp
      rcases List.mem_map.mp hu_grp with ⟨row, _, hzip⟩
      rw [← hzip]
      have hpw := stage1HalfFastFn_tags_strict cp isX isW ω xs hP hPJ
      have hlt := stage1HalfFastFn_tags_lt cp isX isW ω xs hW1 hQ hB2 hP hPJ (hls xs hxs)
      refine ⟨by rw [zip_map_fst_prefix]; exact pairwise_take hpw _, fun p hp => ?_⟩
      exact hlt p.1 (List.of_mem_zip hp).1
    · have hget : flat.getD pos [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hget]; exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  have hus_ok : ∀ xs ∈ us, ∀ x ∈ xs, x < cpP cp * cpB2 cp * cpW3 cp := fun xs hxs x hx => by
    rcases List.mem_iff_getElem.mp hxs with ⟨σ, hσ, rfl⟩
    have hσ' : σ < h := by rw [← h3NearUsFn_length ((yI, L2), (X, L)) h]; exact hσ
    have hget : us.getD σ [] = us[σ]'hσ := by simp [List.getD_eq_getElem?_getD, hσ]
    exact hL2_eq ▸ h3NearUs_mem_lt X L yI h L2 σ hσ' x (hget ▸ hx)
  have hvs_ok : ∀ ys ∈ vs, ∀ y ∈ ys, y < cpP cp * cpB2 cp * cpW3 cp := fun ys hys y hy => by
    rcases List.mem_iff_getElem.mp hys with ⟨σ', hσ', rfl⟩
    have hσ'' : σ' < h := by rw [← h3NearVsFn_length (yI, L2) h]; exact hσ'
    have hget : vs.getD σ' [] = vs[σ']'hσ' := by simp [List.getD_eq_getElem?_getD, hσ']
    exact hL2_eq ▸ h3NearVs_mem_lt yI h L2 σ' hσ'' hyI_ev hL2_ev y (hget ▸ hy)
  intro nd hnd u hu
  rcases List.mem_append.mp hnd with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hhalf true true us hus_ok nd h1 u hu
      · exact hhalf false true vs hvs_ok nd h2 u hu
    · exact hhalf true false us hus_ok nd h3 u hu
  · exact hhalf false false vs hvs_ok nd h4 u hu

private lemma fxComplex_natAbs_le_pow13_h3 {z : FxComplex} {W : ℕ}
    (hW : 100 ≤ W) (hz : (fxComplexEnc z).length ≤ 12 * W + 18) :
    z.1.natAbs ≤ 2 ^ (13 * W) ∧ z.2.natAbs ≤ 2 ^ (13 * W) := by
  dsimp only [fxComplexEnc] at hz
  rw [pairBitEnc_length, intBitEnc_length, intBitEnc_length] at hz
  have h1 : z.1.natAbs < 2 ^ (13 * W) := by rw [← Nat.size_le, ← natEnc_length]; omega
  have h2 : z.2.natAbs < 2 ^ (13 * W) := by rw [← Nat.size_le, ← natEnc_length]; omega
  exact ⟨le_of_lt h1, le_of_lt h2⟩

private lemma stage4ChannelFn_length_eq (q : Stage4ChanIn) :
    (stage4ChannelFn q).length = (q.1.2.2.1 / (q.1.1.1.2 * q.1.1.1.1)) * q.1.1.1.2 := by
  unfold stage4ChannelFn stage4ChanBuildCtxFn
  dsimp only
  by_cases h0 : q.1.2.2.1 / (q.1.1.1.2 * q.1.1.1.1) = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact matTransposeD_length ..

private lemma cp_fields_enc_le (cp : ConvParams) (W : ℕ)
    (hW : (convParamsEnc cp).length + 4 * cpB cp + 4 * cpB3 cp + cpS cp + cpB2 cp * cpR4 cp + 100 ≤ W) :
    (natEnc (cpW1 cp)).length ≤ W ∧ (natEnc (cpW2 cp)).length ≤ W ∧
    (natEnc (cpQ cp)).length ≤ W ∧ (natEnc (cpB1 cp)).length ≤ W ∧
    (natEnc (cpB2 cp)).length ≤ W ∧ (natEnc (cpR2 cp)).length ≤ W ∧
    (natEnc (cpPf2 cp)).length ≤ W ∧ (natEnc (cpR4 cp)).length ≤ W ∧
    (natEnc (cpP cp)).length ≤ W ∧ (natEnc (cpS cp)).length ≤ W ∧
    (natEnc (cpB cp)).length ≤ W ∧ (natEnc (cpB3 cp)).length ≤ W ∧
    (natEnc (cpJ cp)).length ≤ W := by
  have hJ : (natEnc (cpJ cp)).length ≤ W := by
    dsimp only [cpJ]; rw [natEnc_length, Nat.size_pow]; omega
  have h1 : (natEnc (cpW1 cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpW1]; simp only [pairBitEnc_length]; omega
  have h2 : (natEnc (cpW2 cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpW2]; simp only [pairBitEnc_length]; omega
  have h3 : (natEnc (cpQ cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpQ]; simp only [pairBitEnc_length]; omega
  have h4 : (natEnc (cpB1 cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpB1]; simp only [pairBitEnc_length]; omega
  have h5 : (natEnc (cpB2 cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpB2]; simp only [pairBitEnc_length]; omega
  have h6 : (natEnc (cpR2 cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpR2]; simp only [pairBitEnc_length]; omega
  have h7 : (natEnc (cpPf2 cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpPf2]; simp only [pairBitEnc_length]; omega
  have h8 : (natEnc (cpR4 cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpR4]; simp only [pairBitEnc_length]; omega
  have h9 : (natEnc (cpP cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpP]; simp only [pairBitEnc_length]; omega
  have h10 : (natEnc (cpS cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpS]; simp only [pairBitEnc_length]; omega
  have h11 : (natEnc (cpB cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpB]; simp only [pairBitEnc_length]; omega
  have h12 : (natEnc (cpB3 cp)).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpB3]; simp only [pairBitEnc_length]; omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, hJ⟩

private lemma fxListListEnc_le18 {Z : List (List FxComplex)} {J Q W : ℕ}
    (hQ : 1 ≤ Q) (_hJ1 : 1 ≤ J) (hW : 1 ≤ W) (hJ : Z.length = J)
    (hrows : ∀ r ∈ Z, r.length = 2 * Q ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ W) :
    (fxListListEnc Z).length ≤ 18 * (Q * J * W) := by
  have hrow_enc : ∀ r ∈ Z, (listBitEnc fxComplexEnc r).length ≤ 2 * Q * (2 * W + 2) := fun r hr => by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W r (hrows r hr).2
    rw [(hrows r hr).1] at h1; exact h1
  have hZ := listBitEnc_length_le_uniform (listBitEnc fxComplexEnc) (2 * Q * (2 * W + 2)) Z hrow_enc
  rw [hJ] at hZ
  have h1 : 2 * (2 * Q * (2 * W + 2)) + 2 = 8 * Q * W + 8 * Q + 2 := by ring
  have h2 : J * (8 * Q * W + 8 * Q + 2) = 8 * (Q * J * W) + 8 * (Q * J) + 2 * J := by ring
  have h3 : Q * J ≤ Q * J * W := Nat.le_mul_of_pos_right _ hW
  have h4 : J ≤ Q * J * W := le_trans (Nat.le_mul_of_pos_left J hQ) h3
  dsimp only [fxListListEnc]; rw [h1, h2] at hZ; omega

private lemma dyadicStage2Out_enc_le {out : List (List (List FxComplex))} {h J Q W : ℕ}
    (hQ : 1 ≤ Q) (hJ1 : 1 ≤ J) (hW : 1 ≤ W) (hLen : out.length = 2 * h)
    (hZ : ∀ Z ∈ out, Z.length = J ∧ ∀ r ∈ Z, r.length = 2 * Q ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ W) :
    (listBitEnc fxListListEnc out).length ≤ 80 * (h * Q * J * W) := by
  have h1 := listBitEnc_length_le_uniform fxListListEnc (18 * (Q * J * W)) out
    (fun Z hZm => fxListListEnc_le18 hQ hJ1 hW (hZ Z hZm).1 (hZ Z hZm).2)
  rw [hLen] at h1
  have hpos : 1 ≤ Q * J * W := Nat.mul_pos (Nat.mul_pos hQ hJ1) hW
  have h2 : 2 * h * (2 * (18 * (Q * J * W)) + 2) ≤ 2 * h * (40 * (Q * J * W)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : 2 * h * (40 * (Q * J * W)) = 80 * (h * Q * J * W) := by ring
  exact le_trans h1 (h3 ▸ h2)

/-- Non-uniform sum-of-step-times bound for `tmListScanMap` with constant state `ctx`. -/
private lemma tmListScanMap_sum_bounds {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool)
    (g : α → β → γ)
    (Mstep : TM2Spec (pairBitEnc ea eb) (pairBitEnc ea ec) (fun p => (p.1, g p.1 p.2)))
    (ctx : α) (xs : List β) (Sctx Sxs Sout Sstep : ℕ)
    (hCtx : (ea ctx).length ≤ Sctx)
    (hXs : (listBitEnc eb xs).length ≤ Sxs)
    (hOut : (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx xs)).length ≤ Sout)
    (hSp : ∀ x ∈ xs, Mstep.spaceOf (ctx, x) ≤ Sstep) :
    (tmListScanMap ea eb ec (fun p => (p.1, g p.1 p.2)) Mstep).timeOf (ctx, xs) ≤
      2 * (xs.map fun x => Mstep.timeOf (ctx, x)).sum + 40 * (xs.length * Sctx) +
        40 * Sctx + 40 * Sxs + 40 * Sout + 100 * xs.length + 100 ∧
    (tmListScanMap ea eb ec (fun p => (p.1, g p.1 p.2)) Mstep).spaceOf (ctx, xs) ≤
      Sstep + 20 * Sctx + 20 * Sxs + 20 * Sout + 100 := by
  have haux : ∀ (ls : List β), (∀ x ∈ ls, Mstep.spaceOf (ctx, x) ≤ Sstep) →
      listScanTime (fun p => (p.1, g p.1 p.2))
        (fun p => 2 * Mstep.timeOf p + 6 * (ea p.1).length + 8 * (eb p.2).length +
          18 * (ea p.1).length + 6 * (ec (g p.1 p.2)).length + 52) ctx ls ≤
        2 * (ls.map fun x => Mstep.timeOf (ctx, x)).sum + 24 * (ls.length * Sctx) +
          4 * (listBitEnc eb ls).length + 3 * (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx ls)).length +
          52 * ls.length ∧
      listScanSpace (fun p => (p.1, g p.1 p.2))
        (fun p => Mstep.spaceOf p + 4 * (ea p.1).length + 2 * (eb p.2).length +
          4 * (ea p.1).length + 2 * (ec (g p.1 p.2)).length + 12) ctx ls ≤
        Sstep + 8 * Sctx + (listBitEnc eb ls).length +
          (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx ls)).length + 12 := by
    intro ls; induction ls with
    | nil => intro _; simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
    | cons x rest ih =>
      intro hls
      have hx := hls x List.mem_cons_self
      have hrec := ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
      have hlen_x : (listBitEnc eb (x :: rest)).length = 2 * (eb x).length + 2 + (listBitEnc eb rest).length := by
        simp [listBitEnc_length]
      have hlen_o : (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx (x :: rest))).length =
          2 * (ec (g ctx x)).length + 2 + (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx rest)).length := by
        simp [listScanMap, listBitEnc_length]
      simp only [listScanTime, listScanSpace, List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨?_, ?_⟩
      · have hdist : (rest.length + 1) * Sctx = rest.length * Sctx + Sctx := by ring
        omega
      · exact max_le (by omega) (by omega)
  have h1 := haux xs hSp
  have ht := tmListScanMap_timeOf_le ea eb ec (fun p => (p.1, g p.1 p.2)) Mstep (ctx, xs)
  have hs := tmListScanMap_spaceOf_le ea eb ec (fun p => (p.1, g p.1 p.2)) Mstep (ctx, xs)
  have hp := pairBitEnc_length ea (listBitEnc eb) (ctx, xs)
  dsimp only at ht hs hp
  exact ⟨by omega, by omega⟩

private lemma list_sum_map_le {α : Type} (ls : List α) {f g : α → ℕ}
    (h : ∀ x ∈ ls, f x ≤ g x) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem a hy))

/-! ## Section 2: Flat Time & Working Space Budgets (`h3NearBT`, `h3NearBS`) -/

/-- Total count of flagged `(r, k)` base pairs across all `2 * h` dyadic output blocks `w < 2 * h`. -/
def h3NearNumBad (cp : ConvParams) (X L yI e L2 : ℕ) : ℕ :=
  let ω := omegaOfCp cp
  let s1Out := h3DyadicStage1Fn ((cp, (X, (L, yI))), (e, (L2, ω)))
  let ZW := dyadicStage2FastFn cp e (cpB1 cp) s1Out.1.1 s1Out.1.2.1 s1Out.1.2.2
  let ZU := dyadicStage2FastFn cp e (cpB1 cp) s1Out.1.1 s1Out.2.1 s1Out.2.2
  ((List.range (2 * 2 ^ e)).map fun w =>
    (stage4BadBases (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpJ cp) (x0OfW yI L2 w)
      (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))).length).sum

/-- Flat time budget for `tmH3NearOffDiag M`, matching the near-diagonal analysis of Section 4.3 of `Paper/main.tex`
with **zero extra `h` factor** on Stage 2 polynomial multiplication. -/
def h3NearBT
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp : ConvParams) (X L yI e L2 W ρ1 ρ3 : ℕ) : ℕ :=
  let h := 2 ^ e
  let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp; let B2 := cpB2 cp
  let R4 := cpR4 cp; let J := cpJ cp; let B3 := cpB3 cp
  let numW1 := L / W1
  let c := L2 / (W1 + W1)
  let numW3_2L2 := (L2 + L2) / cpW3 cp
  let Nblk := Nat.sqrt L2 + 3
  let chMax := stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)
  let L_N := Nat.log 2 (Nblk + 1) + 2
  let L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2
  let L_hJ := Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3
  let L_hr := Nat.log 2 (2 * h * (ρ3 + 1) + 1) + 2
  let L_QJ := Nat.log 2 (Q + 1) + 4
  let L_out := (natEnc B1).length + (natEnc Q).length + 4
  let TmS1 := mulTimeBound M (3 * J * B3)
  let TmW := mulTimeBound M (6000 * W)
  let numBadTot := h3NearNumBad cp X L yI e L2
  let L_fl := Nat.log 2 (2 * B2 * numBadTot + 1) + 2
  (cpS cp + 1) * W ^ 2 +
  h * ((ρ3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ) + W ^ 2 + W * L_hr) +
    (Nblk + 1) * (L_N * W ^ 2 + TmW)) + (J + 1) * L_hJ * TmW +
  (B1 + 1) * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
      e * dyadicMaxLevelMulTime M Q e B3 +
      e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) +
    (e + 2) * J * h * Q * W) +
  (B1 + 1) * h * Q * (TmS1 + J * (TmW + W) * L_QJ) +
  h * (Q * J * (B2 * (R4 + 1) + R4 + W) + TmW) +
  (numBadTot + h + 1) * (B2 + 1) * W * (W + L_fl) +
  (B1 + 1) * (h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) +
      (numW3_2L2 + 1) * L_out) +
      (Q * J * W + Q * numW3_2L2 + Q * TmW) * L_out + W ^ 2 + c) +
    (h * c + numW1 + W)) +
  (B1 * numW1 + TmW) * L_out

/-- Flat working-space budget for `tmH3NearOffDiag M`, matching the near-diagonal analysis of Section 4.3 of `Paper/main.tex`. -/
def h3NearBS
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp : ConvParams) (X L yI e L2 W ρ1 ρ3 : ℕ) : ℕ :=
  let h := 2 ^ e
  let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp; let B2 := cpB2 cp
  let R4 := cpR4 cp; let J := cpJ cp; let B3 := cpB3 cp
  let numW1 := L / W1
  let c := L2 / (W1 + W1)
  let numW3_2L2 := (L2 + L2) / cpW3 cp
  let Nblk := Nat.sqrt L2 + 3
  let TmS1 := mulTimeBound M (3 * J * B3)
  let TmW := mulTimeBound M (6000 * W)
  let numBadTot := h3NearNumBad cp X L yI e L2
  h * ((ρ3 + 1) * J + Q * J + Nblk + 1) * W + h * c +
  (ρ1 + 1) * W +
  dyadicMaxLevelMulSpace M Q e B3 +
  J * B2 + Q * numW3_2L2 + B1 * numW1 + B1 * ((natEnc B1).length + 1) + R4 +
  (numBadTot + h + 1) * (B2 + 1) * W +
  (TmS1 + TmW) * maxPushCount M.tm

/-! ## Section 3: Sub-Machine Complexity Bounds -/

private lemma tmX0OfW_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (yI L2 w W : ℕ), 1 ≤ W →
      (natEnc yI).length ≤ W → (natEnc L2).length ≤ W → (natEnc w).length ≤ W →
      (natEnc (yI + w * L2)).length ≤ W →
      (tmX0OfW M).timeOf ((yI, L2), w) ≤ C * (mulTimeBound M (2 * W) + W) ∧
      (tmX0OfW M).spaceOf ((yI, L2), w) ≤ C * (mulTimeBound M (2 * W) * maxPushCount M.tm + W) ∧
      (natEnc (x0OfW yI L2 w)).length ≤ W := by
  refine ⟨10 ^ 6, fun yI L2 w W hW hyL hL2L hwL hsumL => ?_⟩
  set q : (ℕ × ℕ) × ℕ := ((yI, L2), w)
  set Tm := mulTimeBound M (2 * W)
  set Sm := Tm * maxPushCount M.tm
  have hProdL : (natEnc (w * L2)).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left _ _)) hsumL
  have hX0L : (natEnc (x0OfW yI L2 w)).length ≤ W :=
    le_trans (natEnc_length_div_le (yI + w * L2) 2) hsumL
  have hYLL : (nat2Enc (yI, L2)).length ≤ 5 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat2Enc natEnc q).length ≤ 13 * W := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  let mYL := TM2Spec.fst nat2Enc natEnc
  let mW := TM2Spec.snd nat2Enc natEnc
  let mYI := TM2Spec.comp mYL (TM2Spec.fst natEnc natEnc)
  let mL2 := TM2Spec.comp mYL (TM2Spec.snd natEnc natEnc)
  let mProd := TM2Spec.comp (TM2Spec.pair mW mL2) (tmNatMul M)
  let mSum := TM2Spec.comp (TM2Spec.pair mYI mProd) tmNatAdd
  have hYL_ts := tm_fst_ts nat2Enc natEnc q hYLL hwL
  have hW_ts := tm_snd_ts nat2Enc natEnc q hYLL hwL
  have hYI_ts := tm_comp_ts mYL (TM2Spec.fst natEnc natEnc) q hYL_ts.1 hYL_ts.2
    (tm_fst_ts natEnc natEnc (yI, L2) hyL hL2L).1 (tm_fst_ts natEnc natEnc (yI, L2) hyL hL2L).2 hInL hYLL hyL
  have hL2_ts := tm_comp_ts mYL (TM2Spec.snd natEnc natEnc) q hYL_ts.1 hYL_ts.2
    (tm_snd_ts natEnc natEnc (yI, L2) hyL hL2L).1 (tm_snd_ts natEnc natEnc (yI, L2) hyL hL2L).2 hInL hYLL hL2L
  have hWL2_ts := tm_pair_ts mW mL2 q hW_ts.1 hW_ts.2 hL2_ts.1 hL2_ts.2 hInL hwL hL2L
  have hMul_t : (tmNatMul M).timeOf (w, L2) ≤ 200 * Tm + 200 * W := by
    have h0 := tmNatMul_timeOf_le M (w, L2); dsimp only at h0
    have hm : M.time ((natEnc w).length + (natEnc L2).length) ≤ Tm := le_mulTimeBound M (by omega)
    omega
  have hMul_s : (tmNatMul M).spaceOf (w, L2) ≤ 200 * Sm + 200 * W := by
    have h0 := tmNatMul_spaceOf_le M (w, L2); dsimp only at h0
    have hm : M.time ((natEnc w).length + (natEnc L2).length) ≤ Tm := le_mulTimeBound M (by omega)
    have hms := Nat.mul_le_mul_right (maxPushCount M.tm) hm
    omega
  have hProd_ts := tm_comp_ts (TM2Spec.pair mW mL2) (tmNatMul M) q hWL2_ts.1 hWL2_ts.2.1 hMul_t hMul_s hInL hWL2_ts.2.2 hProdL
  have hSumIn_ts := tm_pair_ts mYI mProd q hYI_ts.1 hYI_ts.2 hProd_ts.1 hProd_ts.2 hInL hyL hProdL
  have hAdd_t : tmNatAdd.timeOf (yI, w * L2) ≤ 200 * W := by
    have h0 := tmNatAdd_timeOf_le (yI, w * L2); dsimp only at h0; omega
  have hAdd_s : tmNatAdd.spaceOf (yI, w * L2) ≤ 50 * W := by
    have h0 := tmNatAdd_spaceOf_le (yI, w * L2); dsimp only at h0; omega
  have hSum_ts := tm_comp_ts (TM2Spec.pair mYI mProd) tmNatAdd q hSumIn_ts.1 hSumIn_ts.2.1 hAdd_t hAdd_s hInL hSumIn_ts.2.2 hsumL
  have hSh_t : tmNatShiftR1.timeOf (yI + w * L2) ≤ 50 * W := by
    have h0 := tmNatShiftR1_timeOf_le (yI + w * L2); omega
  have hSh_s : tmNatShiftR1.spaceOf (yI + w * L2) ≤ 50 * W := by
    have h0 := tmNatShiftR1_spaceOf_le (yI + w * L2); omega
  have hAll := tm_comp_ts mSum tmNatShiftR1 q hSum_ts.1 hSum_ts.2 hSh_t hSh_s hInL hsumL hX0L
  have hEqT : (tmX0OfW M).timeOf q = (TM2Spec.comp mSum tmNatShiftR1).timeOf q := by
    unfold tmX0OfW; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmX0OfW M).spaceOf q = (TM2Spec.comp mSum tmNatShiftR1).spaceOf q := by
    unfold tmX0OfW; exact tmSpecCongr_spaceOf _ _ q
  refine ⟨?_, ?_, hX0L⟩
  · rw [hEqT]; linarith only [hAll.1, hW]
  · rw [hEqS]; linarith only [hAll.2, hW]

set_option maxHeartbeats 1200000 in
private lemma tmH3NearCompWStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L yI L2 : ℕ) (ω : FxComplex)
      (w W : ℕ) (ZWw ZUw : List (List FxComplex)),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ cpB2 cp → 1 ≤ cpB3 cp →
      (convParamsEnc cp).length + 4 * cpB cp + 4 * cpB3 cp + cpS cp + cpB2 cp * cpR4 cp + 200 ≤ W →
      (fxComplexEnc ω).length ≤ W →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc yI).length ≤ W →
      (natEnc L2).length ≤ W → (natEnc w).length ≤ W →
      (natEnc (yI + w * L2)).length ≤ 2 * W →
      (natEnc (cpW3 cp)).length ≤ W → (natEnc (cpB2 cp * cpW3 cp)).length ≤ W →
      (natEnc (X + L)).length ≤ W →
      (natEnc (x0OfW yI L2 w + 2 * cpQ cp * cpW1 cp + cpJ cp * (cpB2 cp * cpW3 cp) +
        (cpB2 cp + cpB2 cp) * cpW3 cp)).length ≤ W →
      (∀ j < 2 * cpJ cp, (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).1).length ≤ 100 * W ∧
        (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).2).length ≤ 100 * W) →
      ZWw.length = cpJ cp → (∀ r ∈ ZWw, r.length = 2 * cpQ cp ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ 100 * W) →
      ZUw.length = cpJ cp → (∀ r ∈ ZUw, r.length = 2 * cpQ cp ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ 100 * W) →
      let ctx : H3CompWCtx := ((cp, (X, (L, yI))), (L2, ω))
      let item : H3CompWItem := (w, (ZWw, ZUw))
      let Q := cpQ cp; let B2 := cpB2 cp; let R4 := cpR4 cp; let J := cpJ cp; let B3 := cpB3 cp
      let L_QJ := Nat.log 2 (Q + 1) + 4
      let TmS1 := mulTimeBound M (3 * J * B3)
      let TmW := mulTimeBound M (6000 * W)
      let I_w := stage3Fn ((cp, ω), ZWw)
      let E_w := stage3Fn ((cp, ω), ZUw)
      let numBad := (stage4BadBases (cpW1 cp) Q B2 R4 J (x0OfW yI L2 w) I_w E_w).length
      (tmH3NearCompWStep M).timeOf (ctx, item) ≤
        C * (Q * (TmS1 + J * (TmW + W) * L_QJ) + Q * J * (B2 * (R4 + 1) + R4 + W) +
          (numBad + 1) * (B2 + 1) * W ^ 2 + TmW) ∧
      (tmH3NearCompWStep M).spaceOf (ctx, item) ≤
        C * (Q * J * W + (numBad + 1) * (B2 + 1) * W + R4 + B2 + (TmS1 + TmW) * maxPushCount M.tm) ∧
      (h3NearCompWStepFn ctx item).length ≤ 2 * B2 * numBad ∧
      (∀ f ∈ h3NearCompWStepFn ctx item, (natEnc f).length ≤ W) ∧
      (listBitEnc natEnc (h3NearCompWStepFn ctx item)).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) := by
  obtain ⟨Cx0, hCx0⟩ := tmX0OfW_bounds M
  obtain ⟨Cs3, hCs3⟩ := tmConvStage3_bounds M
  obtain ⟨Cp4, hCp4⟩ := tmStage4ParamsOf_bounds
  obtain ⟨Cs4, hCs4⟩ := tmStage4Companion_bounds M
  set C0 := Cx0 + Cs3 + Cp4 + Cs4 + 100
  have hCx0_le : Cx0 ≤ C0 := by dsimp only [C0]; omega
  have hCs3_le : Cs3 ≤ C0 := by dsimp only [C0]; omega
  have hCp4_le : Cp4 ≤ C0 := by dsimp only [C0]; omega
  have hCs4_le : Cs4 ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 13 * C0, fun cp X L yI L2 ω w W ZWw ZUw _ hQ hB2 _ hW hωL hXL hLL hyIL hL2L hwL hsumL
      hW3L hB2W3L hXhiL hMaxL hChC hZW_len hZW_rows hZU_len hZU_rows => ?_⟩
  set ctx : H3CompWCtx := ((cp, (X, (L, yI))), (L2, ω))
  set item : H3CompWItem := (w, (ZWw, ZUw))
  set q : H3CompWCtx × H3CompWItem := (ctx, item)
  set Q := cpQ cp; set B2 := cpB2 cp; set R4 := cpR4 cp; set J := cpJ cp; set B3 := cpB3 cp
  set L_QJ := Nat.log 2 (Q + 1) + 4
  set TmS1 := mulTimeBound M (3 * J * B3)
  set TmW := mulTimeBound M (6000 * W)
  set SmAll := (TmS1 + TmW) * maxPushCount M.tm
  set I_w := stage3Fn ((cp, ω), ZWw)
  set E_w := stage3Fn ((cp, ω), ZUw)
  set numBad := (stage4BadBases (cpW1 cp) Q B2 R4 J (x0OfW yI L2 w) I_w E_w).length
  set Ttot := Q * (TmS1 + J * (TmW + W) * L_QJ) + Q * J * (B2 * (R4 + 1) + R4 + W) +
    (numBad + 1) * (B2 + 1) * W ^ 2 + TmW
  set Stot := Q * J * W + (numBad + 1) * (B2 + 1) * W + R4 + B2 + SmAll
  have hJ1 : 1 ≤ J := Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by omega
  have hW1_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW100]
  have hQJW_pos : 1 ≤ Q * J * W := Nat.mul_pos (Nat.mul_pos hQ hJ1) hW1_pos
  have hQJW_S : Q * J * W ≤ Stot := by dsimp only [Stot]; omega
  have hW_QJW : W ≤ Q * J * W := Nat.le_mul_of_pos_left W (Nat.mul_pos hQ hJ1)
  have hW_S : W ≤ Stot := le_trans hW_QJW hQJW_S
  have hQJW_T : Q * J * W ≤ Ttot := by
    have h1 : Q * J * W ≤ Q * J * (B2 * (R4 + 1) + R4 + W) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [Ttot]; omega
  have hW_T : W ≤ Ttot := le_trans hW_QJW hQJW_T
  have hNBW_S : (numBad + 1) * (B2 + 1) * W ≤ Stot := by dsimp only [Stot]; omega
  have hNBW_T : (numBad + 1) * (B2 + 1) * W ≤ Ttot := by
    have h1 : (numBad + 1) * (B2 + 1) * W ≤ (numBad + 1) * (B2 + 1) * W ^ 2 :=
      Nat.mul_le_mul_left _ hW_sq
    dsimp only [Ttot]; omega
  rcases cp_fields_enc_le cp W (by dsimp only [B2, R4, B3] at hW; omega) with ⟨hW1L, hW2L, hQL, hB1L, hB2L, hR2L, hPf2L, hR4L, hPL, hSL, hBL, hB3L, hJL⟩
  have hCpL : (convParamsEnc cp).length ≤ W := by omega
  have hLYL : (nat2Enc (L, yI)).length ≤ 4 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; omega
  have hXLYL : (nat3Enc (X, (L, yI))).length ≤ 10 * W := by
    dsimp only [nat3Enc]; rw [pairBitEnc_length]; dsimp only; omega
  have hCpXLYL : (pairBitEnc convParamsEnc nat3Enc (cp, (X, (L, yI)))).length ≤ 15 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hL2OmL : (pairBitEnc natEnc fxComplexEnc (L2, ω)).length ≤ 4 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hCtxL : (h3CompWCtxEnc ctx).length ≤ 40 * W := by
    dsimp only [h3CompWCtxEnc, ctx]; rw [pairBitEnc_length]; dsimp only; omega
  have hZWL : (fxListListEnc ZWw).length ≤ 1800 * (Q * J * W) := by
    have h := fxListListEnc_le18 hQ hJ1 (by omega : 1 ≤ 100 * W) hZW_len hZW_rows
    have h1 : 18 * (Q * J * (100 * W)) = 1800 * (Q * J * W) := by ring
    exact h1 ▸ h
  have hZUL : (fxListListEnc ZUw).length ≤ 1800 * (Q * J * W) := by
    have h := fxListListEnc_le18 hQ hJ1 (by omega : 1 ≤ 100 * W) hZU_len hZU_rows
    have h1 : 18 * (Q * J * (100 * W)) = 1800 * (Q * J * W) := by ring
    exact h1 ▸ h
  have hZZL : (pairBitEnc fxListListEnc fxListListEnc (ZWw, ZUw)).length ≤ 6000 * (Q * J * W) := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hItemL : (h3CompWItemEnc item).length ≤ 7000 * (Q * J * W) := by
    dsimp only [h3CompWItemEnc, item]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc h3CompWCtxEnc h3CompWItemEnc q).length ≤ 8000 * (Q * J * W) := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  have hx0B := hCx0 yI L2 w (2 * W) (by omega) (by omega) (by omega) (by omega) hsumL
  have hx0L : (natEnc (x0OfW yI L2 w)).length ≤ W :=
    le_trans (natEnc_length_mono (Nat.le_add_right _ _)) (le_trans (natEnc_length_mono (Nat.le_add_right _ _)) (le_trans (natEnc_length_mono (Nat.le_add_right _ _)) hMaxL))
  have hT2_W : mulTimeBound M (2 * (2 * W)) ≤ TmW := mulTimeBound_mono M (by omega)
  have hT200_W : mulTimeBound M (2 * (100 * W)) ≤ TmW := mulTimeBound_mono M (by omega)
  have hT5600_W : mulTimeBound M (4 * (1400 * W)) ≤ TmW := mulTimeBound_mono M (by omega)
  have hx0_t : (tmX0OfW M).timeOf ((yI, L2), w) ≤ 4 * (C0 * Ttot) := by
    have h1 : mulTimeBound M (2 * (2 * W)) + 2 * W ≤ 4 * Ttot := by dsimp only [Ttot]; omega
    have h2 : Cx0 * (mulTimeBound M (2 * (2 * W)) + 2 * W) ≤ C0 * (4 * Ttot) := Nat.mul_le_mul hCx0_le h1
    have h3 : C0 * (4 * Ttot) = 4 * (C0 * Ttot) := by ring
    exact le_trans hx0B.1 (h3 ▸ h2)
  have hx0_s : (tmX0OfW M).spaceOf ((yI, L2), w) ≤ 4 * (C0 * Stot) := by
    have hms := Nat.mul_le_mul_right (maxPushCount M.tm) hT2_W
    have hsm : TmW * maxPushCount M.tm ≤ SmAll := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have h1 : mulTimeBound M (2 * (2 * W)) * maxPushCount M.tm + 2 * W ≤ 4 * Stot := by omega
    have h2 : Cx0 * (mulTimeBound M (2 * (2 * W)) * maxPushCount M.tm + 2 * W) ≤ C0 * (4 * Stot) := Nat.mul_le_mul hCx0_le h1
    have h3 : C0 * (4 * Stot) = 4 * (C0 * Stot) := by ring
    exact le_trans hx0B.2.1 (h3 ▸ h2)
  have hs3_any : ∀ Z : List (List FxComplex), Z.length = J →
      (∀ r ∈ Z, r.length = 2 * Q ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ 100 * W) →
      (tmConvStage3 M).timeOf ((cp, ω), Z) ≤ 100 * (C0 * Ttot) ∧
      (tmConvStage3 M).spaceOf ((cp, ω), Z) ≤ 100 * (C0 * Stot) ∧
      (stage3Fn ((cp, ω), Z)).length = 2 * Q * J ∧
      (∀ x ∈ stage3Fn ((cp, ω), Z), (natEnc x).length ≤ 1400 * W) ∧
      (listBitEnc natEnc (stage3Fn ((cp, ω), Z))).length ≤ 6000 * (Q * J * W) := by
    intro Z hZl hZr
    have h3 := hCs3 cp ω Z (100 * W) hQ (by omega) (by omega) (by omega) hZl hZr hChC
    dsimp only at h3
    have hmul_t : Q * (TmS1 + J * (mulTimeBound M (2 * (100 * W)) + 100 * W) * L_QJ) ≤ 100 * Ttot := by
      have ha : mulTimeBound M (2 * (100 * W)) + 100 * W ≤ 100 * (TmW + W) := by omega
      have hb : J * (mulTimeBound M (2 * (100 * W)) + 100 * W) * L_QJ ≤ 100 * (J * (TmW + W) * L_QJ) := by
        have := Nat.mul_le_mul_right L_QJ (Nat.mul_le_mul_left J ha); linarith only [this]
      have hc : Q * (TmS1 + J * (mulTimeBound M (2 * (100 * W)) + 100 * W) * L_QJ) ≤
          100 * (Q * (TmS1 + J * (TmW + W) * L_QJ)) := by
        have := Nat.mul_le_mul_left Q (show TmS1 + J * (mulTimeBound M (2 * (100 * W)) + 100 * W) * L_QJ ≤
          100 * (TmS1 + J * (TmW + W) * L_QJ) by omega); linarith only [this]
      dsimp only [Ttot]; omega
    have hmul_s : TmS1 * maxPushCount M.tm + mulTimeBound M (2 * (100 * W)) * maxPushCount M.tm + Q * J * (100 * W) ≤ 100 * Stot := by
      have hms := Nat.mul_le_mul_right (maxPushCount M.tm) hT200_W
      have hsm : SmAll = TmS1 * maxPushCount M.tm + TmW * maxPushCount M.tm := Nat.add_mul _ _ _
      have hqjw : Q * J * (100 * W) = 100 * (Q * J * W) := by ring
      dsimp only [Stot]; omega
    have hEnc : (listBitEnc natEnc (stage3Fn ((cp, ω), Z))).length ≤ 6000 * (Q * J * W) := by
      have h1 := listBitEnc_length_le_uniform natEnc (1400 * W) (stage3Fn ((cp, ω), Z))
        (fun x hx => by have := h3.2.2.2 x hx; omega)
      rw [h3.2.2.1] at h1
      have h2 : 2 * Q * J * (2 * (1400 * W) + 2) ≤ 2 * Q * J * (3000 * W) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3e : 2 * Q * J * (3000 * W) = 6000 * (Q * J * W) := by ring
      exact le_trans h1 (h3e ▸ h2)
    refine ⟨?_, ?_, h3.2.2.1, fun x hx => by have := h3.2.2.2 x hx; omega, hEnc⟩
    · have := Nat.mul_le_mul hCs3_le hmul_t
      have h2 : C0 * (100 * Ttot) = 100 * (C0 * Ttot) := by ring
      exact le_trans h3.1 (h2 ▸ this)
    · have := Nat.mul_le_mul hCs3_le hmul_s
      have h2 : C0 * (100 * Stot) = 100 * (C0 * Stot) := by ring
      exact le_trans h3.2.1 (h2 ▸ this)
  have hI3 := hs3_any ZWw hZW_len hZW_rows
  have hE3 := hs3_any ZUw hZU_len hZU_rows
  have hParB := hCp4 (cp, (X, (L, x0OfW yI L2 w))) W (by dsimp only; omega) hXL hLL hx0L
  have hPar_t : tmStage4CompParamsOf.timeOf (cp, (X, (L, x0OfW yI L2 w))) ≤ C0 * Ttot :=
    le_trans hParB.1 (Nat.mul_le_mul hCp4_le hW_T)
  have hPar_s : tmStage4CompParamsOf.spaceOf (cp, (X, (L, x0OfW yI L2 w))) ≤ C0 * Stot :=
    le_trans hParB.2.1 (Nat.mul_le_mul hCp4_le hW_S)
  have hParL : (stage4CompParamsEnc (stage4CompParamsOf (cp, (X, (L, x0OfW yI L2 w))))).length ≤ 60 * W := by
    dsimp only [stage4CompParamsEnc, stage4CompParamsOf, nat2Enc, nat3Enc]
    simp only [pairBitEnc_length]; omega
  have hS4 := hCs4 (cpW1 cp) (cpW2 cp) Q B2 R4 J X L (x0OfW yI L2 w) (1400 * W) I_w E_w
    hQ hJ1 (by omega) hI3.2.2.1 hE3.2.2.1
    (by omega) (by omega) (by dsimp only [Q]; omega) (by dsimp only [B2]; omega) (by dsimp only [R4]; omega) (by dsimp only [J]; omega)
    (by omega) (by omega) (by omega)
    (by exact le_trans hW3L (by omega)) (by dsimp only [B2]; exact le_trans hB2W3L (by omega))
    (by omega) (by dsimp only [Q, B2, J]; exact le_trans hMaxL (by omega)) hI3.2.2.2.1 hE3.2.2.2.1
  dsimp only at hS4
  have hS4_t : (tmStage4Companion M).timeOf (stage4CompParamsOf (cp, (X, (L, x0OfW yI L2 w))), (I_w, E_w)) ≤
      2 * 10 ^ 6 * (C0 * Ttot) := by
    have h1 : Q * J * (B2 * (R4 + 1) + R4 + 1400 * W) ≤ 1400 * (Q * J * (B2 * (R4 + 1) + R4 + W)) := by
      have := Nat.mul_le_mul_left (Q * J) (show B2 * (R4 + 1) + R4 + 1400 * W ≤ 1400 * (B2 * (R4 + 1) + R4 + W) by omega)
      linarith only [this]
    have h2 : (numBad + 1) * (B2 + 1) * (1400 * W) ^ 2 = 1960000 * ((numBad + 1) * (B2 + 1) * W ^ 2) := by ring
    have h3 : Q * J * (B2 * (R4 + 1) + R4 + 1400 * W) + (numBad + 1) * (B2 + 1) * (1400 * W) ^ 2 +
        mulTimeBound M (4 * (1400 * W)) ≤ 2 * 10 ^ 6 * Ttot := by
      dsimp only [Ttot]; omega
    have h4 := Nat.mul_le_mul hCs4_le h3
    have h5 : C0 * (2 * 10 ^ 6 * Ttot) = 2 * 10 ^ 6 * (C0 * Ttot) := by ring
    exact le_trans hS4.1 (h5 ▸ h4)
  have hS4_s : (tmStage4Companion M).spaceOf (stage4CompParamsOf (cp, (X, (L, x0OfW yI L2 w))), (I_w, E_w)) ≤
      1400 * (C0 * Stot) := by
    have hms := Nat.mul_le_mul_right (maxPushCount M.tm) hT5600_W
    have hsm : TmW * maxPushCount M.tm ≤ SmAll := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have h1 : Q * J * (1400 * W) = 1400 * (Q * J * W) := by ring
    have h2 : (numBad + 1) * (B2 + 1) * (1400 * W) = 1400 * ((numBad + 1) * (B2 + 1) * W) := by ring
    have h3 : Q * J * (1400 * W) + (numBad + 1) * (B2 + 1) * (1400 * W) + R4 + B2 +
        mulTimeBound M (4 * (1400 * W)) * maxPushCount M.tm ≤ 1400 * Stot := by
      dsimp only [Stot]; omega
    have h4 := Nat.mul_le_mul hCs4_le h3
    have h5 : C0 * (1400 * Stot) = 1400 * (C0 * Stot) := by ring
    exact le_trans hS4.2 (h5 ▸ h4)
  have hRaw := stage4Flags_raw_bounds cp X L (x0OfW yI L2 w) W I_w E_w hW1_pos hXhiL hI3.2.2.1 hE3.2.2.1
  dsimp only at hRaw
  have hOutL : (listBitEnc natEnc (h3NearCompWStepFn ctx item)).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) := hRaw.2.2.1
  set D_T := C0 * Ttot; set D_S := C0 * Stot
  have hQJW_DT : Q * J * W ≤ D_T := le_trans hQJW_T (Nat.le_mul_of_pos_left Ttot h1_C0)
  have hQJW_DS : Q * J * W ≤ D_S := le_trans hQJW_S (Nat.le_mul_of_pos_left Stot h1_C0)
  have hNBW_DT : (numBad + 1) * (B2 + 1) * W ≤ D_T := le_trans hNBW_T (Nat.le_mul_of_pos_left Ttot h1_C0)
  have hNBW_DS : (numBad + 1) * (B2 + 1) * W ≤ D_S := le_trans hNBW_S (Nat.le_mul_of_pos_left Stot h1_C0)
  have hW_DT : W ≤ D_T := le_trans hW_QJW hQJW_DT
  have hW_DS : W ≤ D_S := le_trans hW_QJW hQJW_DS
  let mCtx := h3CmpW_mCtx
  let mItem := h3CmpW_mItem
  let mCpXLY := h3CmpW_mCpXLY
  let mL2Om := h3CmpW_mL2Om
  let mCp := h3CmpW_mCp
  let mXLY := h3CmpW_mXLY
  let mX := h3CmpW_mX
  let mLY := h3CmpW_mLY
  let mL := h3CmpW_mL
  let mYI := h3CmpW_mYI
  let mL2 := h3CmpW_mL2
  let mOm := h3CmpW_mOm
  let mW := h3CmpW_mW
  let mZZ := h3CmpW_mZZ
  let mZW := h3CmpW_mZW
  let mZU := h3CmpW_mZU
  let mX0 := h3CmpW_mX0 M
  let mCpOm := h3CmpW_mCpOm
  let mI := h3CmpW_mI M
  let mE := h3CmpW_mE M
  let mPar := h3CmpW_mPar M
  let mOut := h3CmpW_mOut M
  have hmCtx := tm_fst_ts h3CompWCtxEnc h3CompWItemEnc q hCtxL hItemL
  have hmCtx_t : mCtx.timeOf q ≤ 4 * 10 ^ 4 * D_T := by dsimp only [mCtx, h3CmpW_mCtx]; linarith only [hmCtx.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmCtx_s : mCtx.spaceOf q ≤ 4 * 10 ^ 4 * D_S := by dsimp only [mCtx, h3CmpW_mCtx]; linarith only [hmCtx.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmItem := tm_snd_ts h3CompWCtxEnc h3CompWItemEnc q hCtxL hItemL
  have hmItem_t : mItem.timeOf q ≤ 4 * 10 ^ 4 * D_T := by dsimp only [mItem, h3CmpW_mItem]; linarith only [hmItem.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmItem_s : mItem.spaceOf q ≤ 4 * 10 ^ 4 * D_S := by dsimp only [mItem, h3CmpW_mItem]; linarith only [hmItem.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmCpXLY := tm_comp_ts mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc fxComplexEnc)) q
    hmCtx_t hmCtx_s (tm_fst_ts _ _ ctx hCpXLYL hL2OmL).1 (tm_fst_ts _ _ ctx hCpXLYL hL2OmL).2 hInL hCtxL hCpXLYL
  have hmCpXLY_t : mCpXLY.timeOf q ≤ 2 * 10 ^ 5 * D_T := by dsimp only [mCpXLY, h3CmpW_mCpXLY]; linarith only [hmCpXLY.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmCpXLY_s : mCpXLY.spaceOf q ≤ 2 * 10 ^ 5 * D_S := by dsimp only [mCpXLY, h3CmpW_mCpXLY]; linarith only [hmCpXLY.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmL2Om := tm_comp_ts mCtx (TM2Spec.snd (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc fxComplexEnc)) q
    hmCtx_t hmCtx_s (tm_snd_ts _ _ ctx hCpXLYL hL2OmL).1 (tm_snd_ts _ _ ctx hCpXLYL hL2OmL).2 hInL hCtxL hL2OmL
  have hmL2Om_t : mL2Om.timeOf q ≤ 2 * 10 ^ 5 * D_T := by dsimp only [mL2Om, h3CmpW_mL2Om]; linarith only [hmL2Om.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmL2Om_s : mL2Om.spaceOf q ≤ 2 * 10 ^ 5 * D_S := by dsimp only [mL2Om, h3CmpW_mL2Om]; linarith only [hmL2Om.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmCp := tm_comp_ts mCpXLY (TM2Spec.fst convParamsEnc nat3Enc) q
    hmCpXLY_t hmCpXLY_s (tm_fst_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).1 (tm_fst_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).2 hInL hCpXLYL hCpL
  have hmCp_t : mCp.timeOf q ≤ 6 * 10 ^ 5 * D_T := by dsimp only [mCp, h3CmpW_mCp]; linarith only [hmCp.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmCp_s : mCp.spaceOf q ≤ 6 * 10 ^ 5 * D_S := by dsimp only [mCp, h3CmpW_mCp]; linarith only [hmCp.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmXLY := tm_comp_ts mCpXLY (TM2Spec.snd convParamsEnc nat3Enc) q
    hmCpXLY_t hmCpXLY_s (tm_snd_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).1 (tm_snd_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).2 hInL hCpXLYL hXLYL
  have hmXLY_t : mXLY.timeOf q ≤ 6 * 10 ^ 5 * D_T := by dsimp only [mXLY, h3CmpW_mXLY]; linarith only [hmXLY.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmXLY_s : mXLY.spaceOf q ≤ 6 * 10 ^ 5 * D_S := by dsimp only [mXLY, h3CmpW_mXLY]; linarith only [hmXLY.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmX := tm_comp_ts mXLY (TM2Spec.fst natEnc nat2Enc) q
    hmXLY_t hmXLY_s (tm_fst_ts _ _ (X, (L, yI)) hXL hLYL).1 (tm_fst_ts _ _ (X, (L, yI)) hXL hLYL).2 hInL hXLYL hXL
  have hmX_t : mX.timeOf q ≤ 2 * 10 ^ 6 * D_T := by dsimp only [mX, h3CmpW_mX]; linarith only [hmX.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmX_s : mX.spaceOf q ≤ 2 * 10 ^ 6 * D_S := by dsimp only [mX, h3CmpW_mX]; linarith only [hmX.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmLY := tm_comp_ts mXLY (TM2Spec.snd natEnc nat2Enc) q
    hmXLY_t hmXLY_s (tm_snd_ts _ _ (X, (L, yI)) hXL hLYL).1 (tm_snd_ts _ _ (X, (L, yI)) hXL hLYL).2 hInL hXLYL hLYL
  have hmLY_t : mLY.timeOf q ≤ 2 * 10 ^ 6 * D_T := by dsimp only [mLY, h3CmpW_mLY]; linarith only [hmLY.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmLY_s : mLY.spaceOf q ≤ 2 * 10 ^ 6 * D_S := by dsimp only [mLY, h3CmpW_mLY]; linarith only [hmLY.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmL := tm_comp_ts mLY (TM2Spec.fst natEnc natEnc) q
    hmLY_t hmLY_s (tm_fst_ts _ _ (L, yI) hLL hyIL).1 (tm_fst_ts _ _ (L, yI) hLL hyIL).2 hInL hLYL hLL
  have hmL_t : mL.timeOf q ≤ 6 * 10 ^ 6 * D_T := by dsimp only [mL, h3CmpW_mL]; linarith only [hmL.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmL_s : mL.spaceOf q ≤ 6 * 10 ^ 6 * D_S := by dsimp only [mL, h3CmpW_mL]; linarith only [hmL.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmYI := tm_comp_ts mLY (TM2Spec.snd natEnc natEnc) q
    hmLY_t hmLY_s (tm_snd_ts _ _ (L, yI) hLL hyIL).1 (tm_snd_ts _ _ (L, yI) hLL hyIL).2 hInL hLYL hyIL
  have hmYI_t : mYI.timeOf q ≤ 6 * 10 ^ 6 * D_T := by dsimp only [mYI, h3CmpW_mYI]; linarith only [hmYI.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmYI_s : mYI.spaceOf q ≤ 6 * 10 ^ 6 * D_S := by dsimp only [mYI, h3CmpW_mYI]; linarith only [hmYI.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmL2 := tm_comp_ts mL2Om (TM2Spec.fst natEnc fxComplexEnc) q
    hmL2Om_t hmL2Om_s (tm_fst_ts _ _ (L2, ω) hL2L hωL).1 (tm_fst_ts _ _ (L2, ω) hL2L hωL).2 hInL hL2OmL hL2L
  have hmL2_t : mL2.timeOf q ≤ 6 * 10 ^ 5 * D_T := by dsimp only [mL2, h3CmpW_mL2]; linarith only [hmL2.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmL2_s : mL2.spaceOf q ≤ 6 * 10 ^ 5 * D_S := by dsimp only [mL2, h3CmpW_mL2]; linarith only [hmL2.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmOm := tm_comp_ts mL2Om (TM2Spec.snd natEnc fxComplexEnc) q
    hmL2Om_t hmL2Om_s (tm_snd_ts _ _ (L2, ω) hL2L hωL).1 (tm_snd_ts _ _ (L2, ω) hL2L hωL).2 hInL hL2OmL hωL
  have hmOm_t : mOm.timeOf q ≤ 6 * 10 ^ 5 * D_T := by dsimp only [mOm, h3CmpW_mOm]; linarith only [hmOm.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmOm_s : mOm.spaceOf q ≤ 6 * 10 ^ 5 * D_S := by dsimp only [mOm, h3CmpW_mOm]; linarith only [hmOm.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmW := tm_comp_ts mItem (TM2Spec.fst natEnc (pairBitEnc fxListListEnc fxListListEnc)) q
    hmItem_t hmItem_s (tm_fst_ts _ _ item hwL hZZL).1 (tm_fst_ts _ _ item hwL hZZL).2 hInL hItemL hwL
  have hmW_t : mW.timeOf q ≤ 2 * 10 ^ 5 * D_T := by dsimp only [mW, h3CmpW_mW]; linarith only [hmW.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmW_s : mW.spaceOf q ≤ 2 * 10 ^ 5 * D_S := by dsimp only [mW, h3CmpW_mW]; linarith only [hmW.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmZZ := tm_comp_ts mItem (TM2Spec.snd natEnc (pairBitEnc fxListListEnc fxListListEnc)) q
    hmItem_t hmItem_s (tm_snd_ts _ _ item hwL hZZL).1 (tm_snd_ts _ _ item hwL hZZL).2 hInL hItemL hZZL
  have hmZZ_t : mZZ.timeOf q ≤ 3 * 10 ^ 5 * D_T := by dsimp only [mZZ, h3CmpW_mZZ]; linarith only [hmZZ.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmZZ_s : mZZ.spaceOf q ≤ 3 * 10 ^ 5 * D_S := by dsimp only [mZZ, h3CmpW_mZZ]; linarith only [hmZZ.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmZW := tm_comp_ts mZZ (TM2Spec.fst fxListListEnc fxListListEnc) q
    hmZZ_t hmZZ_s (tm_fst_ts _ _ (ZWw, ZUw) hZWL hZUL).1 (tm_fst_ts _ _ (ZWw, ZUw) hZWL hZUL).2 hInL hZZL hZWL
  have hmZW_t : mZW.timeOf q ≤ 10 ^ 6 * D_T := by dsimp only [mZW, h3CmpW_mZW]; linarith only [hmZW.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmZW_s : mZW.spaceOf q ≤ 10 ^ 6 * D_S := by dsimp only [mZW, h3CmpW_mZW]; linarith only [hmZW.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmZU := tm_comp_ts mZZ (TM2Spec.snd fxListListEnc fxListListEnc) q
    hmZZ_t hmZZ_s (tm_snd_ts _ _ (ZWw, ZUw) hZWL hZUL).1 (tm_snd_ts _ _ (ZWw, ZUw) hZWL hZUL).2 hInL hZZL hZUL
  have hmZU_t : mZU.timeOf q ≤ 10 ^ 6 * D_T := by dsimp only [mZU, h3CmpW_mZU]; linarith only [hmZU.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmZU_s : mZU.spaceOf q ≤ 10 ^ 6 * D_S := by dsimp only [mZU, h3CmpW_mZU]; linarith only [hmZU.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmYIL2 := tm_pair_ts mYI mL2 q hmYI_t hmYI_s hmL2_t hmL2_s hInL hyIL hL2L
  have hmYIL2_t : (TM2Spec.pair mYI mL2).timeOf q ≤ 2 * 10 ^ 7 * D_T := by linarith only [hmYIL2.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmYIL2_s : (TM2Spec.pair mYI mL2).spaceOf q ≤ 2 * 10 ^ 7 * D_S := by linarith only [hmYIL2.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmX0In := tm_pair_ts (TM2Spec.pair mYI mL2) mW q hmYIL2_t hmYIL2_s hmW_t hmW_s hInL hmYIL2.2.2 hwL
  have hmX0In_t : (TM2Spec.pair (TM2Spec.pair mYI mL2) mW).timeOf q ≤ 5 * 10 ^ 7 * D_T := by linarith only [hmX0In.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmX0In_s : (TM2Spec.pair (TM2Spec.pair mYI mL2) mW).spaceOf q ≤ 5 * 10 ^ 7 * D_S := by linarith only [hmX0In.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmX0 := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mYI mL2) mW) (tmX0OfW M) q hmX0In_t hmX0In_s hx0_t hx0_s hInL hmX0In.2.2 hx0L
  have hmX0_t : mX0.timeOf q ≤ 2 * 10 ^ 8 * D_T := by dsimp only [mX0, h3CmpW_mX0]; linarith only [hmX0.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmX0_s : mX0.spaceOf q ≤ 2 * 10 ^ 8 * D_S := by dsimp only [mX0, h3CmpW_mX0]; linarith only [hmX0.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmCpOm := tm_pair_ts mCp mOm q hmCp_t hmCp_s hmOm_t hmOm_s hInL hCpL hωL
  have hmCpOm_t : mCpOm.timeOf q ≤ 4 * 10 ^ 6 * D_T := by dsimp only [mCpOm, h3CmpW_mCpOm]; linarith only [hmCpOm.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmCpOm_s : mCpOm.spaceOf q ≤ 4 * 10 ^ 6 * D_S := by dsimp only [mCpOm, h3CmpW_mCpOm]; linarith only [hmCpOm.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmIIn := tm_pair_ts mCpOm mZW q hmCpOm_t hmCpOm_s hmZW_t hmZW_s hInL hmCpOm.2.2 hZWL
  have hmIIn_t : (TM2Spec.pair mCpOm mZW).timeOf q ≤ 2 * 10 ^ 7 * D_T := by linarith only [hmIIn.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmIIn_s : (TM2Spec.pair mCpOm mZW).spaceOf q ≤ 2 * 10 ^ 7 * D_S := by linarith only [hmIIn.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmI := tm_comp_ts (TM2Spec.pair mCpOm mZW) (tmConvStage3 M) q hmIIn_t hmIIn_s hI3.1 hI3.2.1 hInL hmIIn.2.2 hI3.2.2.2.2
  have hmI_t : mI.timeOf q ≤ 6 * 10 ^ 7 * D_T := by dsimp only [mI, h3CmpW_mI]; linarith only [hmI.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmI_s : mI.spaceOf q ≤ 6 * 10 ^ 7 * D_S := by dsimp only [mI, h3CmpW_mI]; linarith only [hmI.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmEIn := tm_pair_ts mCpOm mZU q hmCpOm_t hmCpOm_s hmZU_t hmZU_s hInL hmCpOm.2.2 hZUL
  have hmEIn_t : (TM2Spec.pair mCpOm mZU).timeOf q ≤ 2 * 10 ^ 7 * D_T := by linarith only [hmEIn.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmEIn_s : (TM2Spec.pair mCpOm mZU).spaceOf q ≤ 2 * 10 ^ 7 * D_S := by linarith only [hmEIn.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmE := tm_comp_ts (TM2Spec.pair mCpOm mZU) (tmConvStage3 M) q hmEIn_t hmEIn_s hE3.1 hE3.2.1 hInL hmEIn.2.2 hE3.2.2.2.2
  have hmE_t : mE.timeOf q ≤ 6 * 10 ^ 7 * D_T := by dsimp only [mE, h3CmpW_mE]; linarith only [hmE.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmE_s : mE.spaceOf q ≤ 6 * 10 ^ 7 * D_S := by dsimp only [mE, h3CmpW_mE]; linarith only [hmE.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmLX0 := tm_pair_ts mL mX0 q hmL_t hmL_s hmX0_t hmX0_s hInL hLL hx0L
  have hmLX0_t : (TM2Spec.pair mL mX0).timeOf q ≤ 5 * 10 ^ 8 * D_T := by linarith only [hmLX0.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmLX0_s : (TM2Spec.pair mL mX0).spaceOf q ≤ 5 * 10 ^ 8 * D_S := by linarith only [hmLX0.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmXLX0 := tm_pair_ts mX (TM2Spec.pair mL mX0) q hmX_t hmX_s hmLX0_t hmLX0_s hInL hXL hmLX0.2.2
  have hmXLX0_t : (TM2Spec.pair mX (TM2Spec.pair mL mX0)).timeOf q ≤ 2 * 10 ^ 9 * D_T := by linarith only [hmXLX0.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmXLX0_s : (TM2Spec.pair mX (TM2Spec.pair mL mX0)).spaceOf q ≤ 2 * 10 ^ 9 * D_S := by linarith only [hmXLX0.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmParIn := tm_pair_ts mCp (TM2Spec.pair mX (TM2Spec.pair mL mX0)) q hmCp_t hmCp_s hmXLX0_t hmXLX0_s hInL hCpL hmXLX0.2.2
  have hmParIn_t : (TM2Spec.pair mCp (TM2Spec.pair mX (TM2Spec.pair mL mX0))).timeOf q ≤ 5 * 10 ^ 9 * D_T := by linarith only [hmParIn.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmParIn_s : (TM2Spec.pair mCp (TM2Spec.pair mX (TM2Spec.pair mL mX0))).spaceOf q ≤ 5 * 10 ^ 9 * D_S := by linarith only [hmParIn.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmPar := tm_comp_ts (TM2Spec.pair mCp (TM2Spec.pair mX (TM2Spec.pair mL mX0))) tmStage4CompParamsOf q hmParIn_t hmParIn_s hPar_t hPar_s hInL hmParIn.2.2 hParL
  have hmPar_t : mPar.timeOf q ≤ 2 * 10 ^ 10 * D_T := by dsimp only [mPar, h3CmpW_mPar]; linarith only [hmPar.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmPar_s : mPar.spaceOf q ≤ 2 * 10 ^ 10 * D_S := by dsimp only [mPar, h3CmpW_mPar]; linarith only [hmPar.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmIE := tm_pair_ts mI mE q hmI_t hmI_s hmE_t hmE_s hInL hI3.2.2.2.2 hE3.2.2.2.2
  have hmIE_t : (TM2Spec.pair mI mE).timeOf q ≤ 4 * 10 ^ 8 * D_T := by linarith only [hmIE.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmIE_s : (TM2Spec.pair mI mE).spaceOf q ≤ 4 * 10 ^ 8 * D_S := by linarith only [hmIE.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmOutIn := tm_pair_ts mPar (TM2Spec.pair mI mE) q hmPar_t hmPar_s hmIE_t hmIE_s hInL hParL hmIE.2.2
  have hmOutIn_t : (TM2Spec.pair mPar (TM2Spec.pair mI mE)).timeOf q ≤ 5 * 10 ^ 10 * D_T := by linarith only [hmOutIn.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmOutIn_s : (TM2Spec.pair mPar (TM2Spec.pair mI mE)).spaceOf q ≤ 5 * 10 ^ 10 * D_S := by linarith only [hmOutIn.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmOut := tm_comp_ts (TM2Spec.pair mPar (TM2Spec.pair mI mE)) (tmStage4Companion M) q hmOutIn_t hmOutIn_s hS4_t hS4_s hInL hmOutIn.2.2 hOutL
  have hmOut_t : mOut.timeOf q ≤ 2 * 10 ^ 11 * D_T := by dsimp only [mOut, h3CmpW_mOut]; linarith only [hmOut.1, hQJW_DT, hNBW_DT, hW_DT, hQJW_pos]
  have hmOut_s : mOut.spaceOf q ≤ 2 * 10 ^ 11 * D_S := by dsimp only [mOut, h3CmpW_mOut]; linarith only [hmOut.2, hQJW_DS, hNBW_DS, hW_DS, hQJW_pos]
  have hmFinal := tm_pair_ts mCtx mOut q hmCtx_t hmCtx_s hmOut_t hmOut_s hInL hCtxL hOutL
  have hdistT : 10 ^ 13 * C0 * Ttot = 10 ^ 13 * D_T := by dsimp only [D_T]; ring
  have hdistS : 10 ^ 13 * C0 * Stot = 10 ^ 13 * D_S := by dsimp only [D_S]; ring
  have hEqT : (tmH3NearCompWStep M).timeOf q = (TM2Spec.pair mCtx mOut).timeOf q := by
    unfold tmH3NearCompWStep; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmH3NearCompWStep M).spaceOf q = (TM2Spec.pair mCtx mOut).spaceOf q := by
    unfold tmH3NearCompWStep; exact tmSpecCongr_spaceOf _ _ q
  refine ⟨?_, ?_, hRaw.1, hRaw.2.1, hOutL⟩
  · change (tmH3NearCompWStep M).timeOf q ≤ 10 ^ 13 * C0 * Ttot
    rw [hEqT]; linarith only [hmFinal.1, hdistT, hQJW_DT, hNBW_DT, hW_DT, hQJW_pos]
  · change (tmH3NearCompWStep M).spaceOf q ≤ 10 ^ 13 * C0 * Stot
    rw [hEqS]; linarith only [hmFinal.2.1, hdistS, hQJW_DS, hNBW_DS, hW_DS, hQJW_pos]

set_option maxHeartbeats 1200000 in
private lemma tmH3NearChanWStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (yI L2 : ℕ) (ω : FxComplex)
      (w W : ℕ) (Ztw : List (List FxComplex)),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ cpB2 cp → 1 ≤ cpB3 cp →
      (convParamsEnc cp).length + 4 * cpB cp + 4 * cpB3 cp + cpS cp + cpB2 cp * cpR4 cp + 200 ≤ W →
      (fxComplexEnc ω).length ≤ W →
      (natEnc yI).length ≤ W → (natEnc L2).length ≤ W → (natEnc (2 * L2)).length ≤ W →
      (natEnc w).length ≤ W → (natEnc (yI + w * L2)).length ≤ 2 * W →
      (natEnc (x0OfW yI L2 w)).length ≤ W →
      (natEnc (cpW3 cp)).length ≤ W → (natEnc ((cpJ cp + 1) * cpB2 cp + 1)).length ≤ W →
      (∀ j < 2 * cpJ cp, (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).1).length ≤ 100 * W ∧
        (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).2).length ≤ 100 * W) →
      Ztw.length = cpJ cp → (∀ r ∈ Ztw, r.length = 2 * cpQ cp ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ 100 * W) →
      let ctx : H3ChanWCtx := ((cp, yI), (L2, ω))
      let item : H3ChanWItem := (w, Ztw)
      let Q := cpQ cp; let B2 := cpB2 cp; let R4 := cpR4 cp; let J := cpJ cp; let B3 := cpB3 cp
      let numW3 := (L2 + L2) / cpW3 cp
      let L_QJ := Nat.log 2 (Q + 1) + 4
      let L_out := (natEnc (cpB1 cp)).length + (natEnc Q).length + 4
      let TmS1 := mulTimeBound M (3 * J * B3)
      let TmW := mulTimeBound M (6000 * W)
      (tmH3NearChanWStep M).timeOf (ctx, item) ≤
        C * (Q * (TmS1 + J * (TmW + W) * L_QJ) +
          Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
          (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) ∧
      (tmH3NearChanWStep M).spaceOf (ctx, item) ≤
        C * (Q * J * W + J * B2 + Q * numW3 + R4 + (TmS1 + TmW) * maxPushCount M.tm) ∧
      (h3NearChanWStepFn ctx item).length = numW3 * Q ∧
      (listBitEnc boolBitEnc (h3NearChanWStepFn ctx item)).length ≤ 4 * (Q * numW3) + 2 := by
  obtain ⟨Cx0, hCx0⟩ := tmX0OfW_bounds M
  obtain ⟨Cs3, hCs3⟩ := tmConvStage3_bounds M
  obtain ⟨Cp4, hCp4⟩ := tmStage4ParamsOf_bounds
  obtain ⟨Cs4, hCs4⟩ := tmStage4Channel_bounds M
  set C0 := Cx0 + Cs3 + Cp4 + Cs4 + 100
  have hCx0_le : Cx0 ≤ C0 := by dsimp only [C0]; omega
  have hCs3_le : Cs3 ≤ C0 := by dsimp only [C0]; omega
  have hCp4_le : Cp4 ≤ C0 := by dsimp only [C0]; omega
  have hCs4_le : Cs4 ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 13 * C0, fun cp yI L2 ω w W Ztw hW1 hQ hB2 _ hW hωL hyIL hL2L h2L2L hwL hsumL hx0L
      hW3L hCapL hChC hZ_len hZ_rows => ?_⟩
  set ctx : H3ChanWCtx := ((cp, yI), (L2, ω))
  set item : H3ChanWItem := (w, Ztw)
  set q : H3ChanWCtx × H3ChanWItem := (ctx, item)
  set W1 := cpW1 cp; set Q := cpQ cp; set B2 := cpB2 cp; set R4 := cpR4 cp; set J := cpJ cp; set B3 := cpB3 cp
  set numW3 := (L2 + L2) / cpW3 cp
  set L_QJ := Nat.log 2 (Q + 1) + 4
  set L_out := (natEnc (cpB1 cp)).length + (natEnc Q).length + 4
  set TmS1 := mulTimeBound M (3 * J * B3)
  set TmW := mulTimeBound M (6000 * W)
  set SmAll := (TmS1 + TmW) * maxPushCount M.tm
  set I_w := stage3Fn ((cp, ω), Ztw)
  set Ttot := Q * (TmS1 + J * (TmW + W) * L_QJ) +
    Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
    (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2
  set Stot := Q * J * W + J * B2 + Q * numW3 + R4 + SmAll
  have hJ1 : 1 ≤ J := Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by omega
  have hW1_pos : 1 ≤ W := by omega
  have hQJW_pos : 1 ≤ Q * J * W := Nat.mul_pos (Nat.mul_pos hQ hJ1) hW1_pos
  have hW_QJW : W ≤ Q * J * W := Nat.le_mul_of_pos_left W (Nat.mul_pos hQ hJ1)
  have hQJW_S : Q * J * W ≤ Stot := by dsimp only [Stot]; omega
  have hW_S : W ≤ Stot := le_trans hW_QJW hQJW_S
  have hQJW_T : Q * J * W ≤ Ttot := by
    have h1 : Q * J * W ≤ Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) := by
      have : Q * J * W = Q * (J * W) := by ring
      rw [this]
      have hJW : J * W ≤ J * (B2 * (R4 + 1) + R4 + W) := Nat.mul_le_mul_left J (by omega)
      exact Nat.mul_le_mul_left Q (by omega)
    dsimp only [Ttot]; omega
  have hW_T : W ≤ Ttot := le_trans hW_QJW hQJW_T
  have hQnum_S : Q * numW3 ≤ Stot := by dsimp only [Stot]; omega
  have hQnum_T : Q * numW3 ≤ Ttot := by
    have h1 : Q * numW3 ≤ (Q * J * W + Q * numW3 + Q * TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    dsimp only [Ttot]; omega
  have hTmW_T : TmW ≤ Ttot := by
    have h1 : TmW ≤ Q * TmW := Nat.le_mul_of_pos_left TmW hQ
    have h2 : Q * TmW ≤ (Q * J * W + Q * numW3 + Q * TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    dsimp only [Ttot]; omega
  rcases cp_fields_enc_le cp W (by dsimp only [B2, R4, B3] at hW; omega) with ⟨hW1L, hW2L, hQL, hB1L, hB2L, hR2L, hPf2L, hR4L, hPL, hSL, hBL, hB3L, hJL⟩
  have hCpL : (convParamsEnc cp).length ≤ W := by omega
  have h2L2_eq : L2 + L2 = 2 * L2 := by ring
  have h2L2L' : (natEnc (L2 + L2)).length ≤ W := h2L2_eq ▸ h2L2L
  have hCpYL : (pairBitEnc convParamsEnc natEnc (cp, yI)).length ≤ 4 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hL2OmL : (pairBitEnc natEnc fxComplexEnc (L2, ω)).length ≤ 4 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hCtxL : (h3ChanWCtxEnc ctx).length ≤ 14 * W := by
    dsimp only [h3ChanWCtxEnc, ctx]; rw [pairBitEnc_length]; dsimp only; omega
  have hZL : (fxListListEnc Ztw).length ≤ 1800 * (Q * J * W) := by
    have h := fxListListEnc_le18 hQ hJ1 (by omega : 1 ≤ 100 * W) hZ_len hZ_rows
    have h1 : 18 * (Q * J * (100 * W)) = 1800 * (Q * J * W) := by ring
    exact h1 ▸ h
  have hItemL : (h3ChanWItemEnc item).length ≤ 2000 * (Q * J * W) := by
    dsimp only [h3ChanWItemEnc, item]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc h3ChanWCtxEnc h3ChanWItemEnc q).length ≤ 3000 * (Q * J * W) := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  -- Output length & encoding size
  have hOut_len : (h3NearChanWStepFn ctx item).length = numW3 * Q := stage4ChannelFn_length_eq _
  have hOutL : (listBitEnc boolBitEnc (h3NearChanWStepFn ctx item)).length ≤ 4 * (Q * numW3) + 2 := by
    rw [listBitEnc_boolBitEnc_length, hOut_len, mul_comm numW3 Q]; omega
  -- Sub-machine bounds
  have hx0B := hCx0 yI L2 w (2 * W) (by omega) (by omega) (by omega) (by omega) hsumL
  have hT2_W : mulTimeBound M (2 * (2 * W)) ≤ TmW := mulTimeBound_mono M (by omega)
  have hT200_W : mulTimeBound M (2 * (100 * W)) ≤ TmW := mulTimeBound_mono M (by omega)
  have hT5600_W : mulTimeBound M (4 * (1400 * W)) ≤ TmW := mulTimeBound_mono M (by omega)
  have hx0_t : (tmX0OfW M).timeOf ((yI, L2), w) ≤ 4 * (C0 * Ttot) := by
    have h1 : mulTimeBound M (2 * (2 * W)) + 2 * W ≤ 4 * Ttot := by omega
    have h2 := Nat.mul_le_mul hCx0_le h1
    have h3 : C0 * (4 * Ttot) = 4 * (C0 * Ttot) := by ring
    exact le_trans hx0B.1 (h3 ▸ h2)
  have hx0_s : (tmX0OfW M).spaceOf ((yI, L2), w) ≤ 4 * (C0 * Stot) := by
    have hms := Nat.mul_le_mul_right (maxPushCount M.tm) hT2_W
    have hsm : TmW * maxPushCount M.tm ≤ SmAll := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have h1 : mulTimeBound M (2 * (2 * W)) * maxPushCount M.tm + 2 * W ≤ 4 * Stot := by omega
    have h2 := Nat.mul_le_mul hCx0_le h1
    have h3 : C0 * (4 * Stot) = 4 * (C0 * Stot) := by ring
    exact le_trans hx0B.2.1 (h3 ▸ h2)
  have h3 := hCs3 cp ω Ztw (100 * W) hQ (by omega) (by omega) (by omega) hZ_len hZ_rows hChC
  dsimp only at h3
  have hI3_t : (tmConvStage3 M).timeOf ((cp, ω), Ztw) ≤ 100 * (C0 * Ttot) := by
    have ha : mulTimeBound M (2 * (100 * W)) + 100 * W ≤ 100 * (TmW + W) := by omega
    have hb : J * (mulTimeBound M (2 * (100 * W)) + 100 * W) * L_QJ ≤ 100 * (J * (TmW + W) * L_QJ) := by
      have := Nat.mul_le_mul_right L_QJ (Nat.mul_le_mul_left J ha); linarith only [this]
    have hc : Q * (TmS1 + J * (mulTimeBound M (2 * (100 * W)) + 100 * W) * L_QJ) ≤
        100 * (Q * (TmS1 + J * (TmW + W) * L_QJ)) := by
      have := Nat.mul_le_mul_left Q (show TmS1 + J * (mulTimeBound M (2 * (100 * W)) + 100 * W) * L_QJ ≤
        100 * (TmS1 + J * (TmW + W) * L_QJ) by omega); linarith only [this]
    have hd : Q * (TmS1 + J * (mulTimeBound M (2 * (100 * W)) + 100 * W) * L_QJ) ≤ 100 * Ttot := by
      dsimp only [Ttot]; omega
    have h2 := Nat.mul_le_mul hCs3_le hd
    have h2e : C0 * (100 * Ttot) = 100 * (C0 * Ttot) := by ring
    exact le_trans h3.1 (h2e ▸ h2)
  have hI3_s : (tmConvStage3 M).spaceOf ((cp, ω), Ztw) ≤ 100 * (C0 * Stot) := by
    have hms := Nat.mul_le_mul_right (maxPushCount M.tm) hT200_W
    have hsm : SmAll = TmS1 * maxPushCount M.tm + TmW * maxPushCount M.tm := Nat.add_mul _ _ _
    have hqjw : Q * J * (100 * W) = 100 * (Q * J * W) := by ring
    have hd : TmS1 * maxPushCount M.tm + mulTimeBound M (2 * (100 * W)) * maxPushCount M.tm + Q * J * (100 * W) ≤ 100 * Stot := by
      dsimp only [Stot]; omega
    have h2 := Nat.mul_le_mul hCs3_le hd
    have h2e : C0 * (100 * Stot) = 100 * (C0 * Stot) := by ring
    exact le_trans h3.2.1 (h2e ▸ h2)
  have hI3_enc : (listBitEnc natEnc I_w).length ≤ 6000 * (Q * J * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc (1400 * W) I_w (fun x hx => by have := h3.2.2.2 x hx; omega)
    rw [h3.2.2.1] at h1
    have h2 : 2 * Q * J * (2 * (1400 * W) + 2) ≤ 2 * Q * J * (3000 * W) := Nat.mul_le_mul_left _ (by omega)
    have h3e : 2 * Q * J * (3000 * W) = 6000 * (Q * J * W) := by ring
    exact le_trans h1 (h3e ▸ h2)
  have hParB := hCp4 (cp, (x0OfW yI L2 w, (L2 + L2, x0OfW yI L2 w))) W (by dsimp only; omega) hx0L h2L2L' hx0L
  have hPar_t : tmStage4ChanParamsOf.timeOf (cp, (x0OfW yI L2 w, (L2 + L2, x0OfW yI L2 w))) ≤ C0 * Ttot :=
    le_trans hParB.2.2.1 (Nat.mul_le_mul hCp4_le hW_T)
  have hPar_s : tmStage4ChanParamsOf.spaceOf (cp, (x0OfW yI L2 w, (L2 + L2, x0OfW yI L2 w))) ≤ C0 * Stot :=
    le_trans hParB.2.2.2 (Nat.mul_le_mul hCp4_le hW_S)
  have hParL : (stage4ChanParamsEnc (stage4ChanParamsOf (cp, (x0OfW yI L2 w, (L2 + L2, x0OfW yI L2 w))))).length ≤ 60 * W := by
    dsimp only [stage4ChanParamsEnc, stage4ChanParamsOf, nat2Enc]
    simp only [pairBitEnc_length]; omega
  have hS4 := hCs4 W1 Q B2 R4 J (x0OfW yI L2 w) (L2 + L2) (x0OfW yI L2 w) (1400 * W) I_w
    hQ hB2 hJ1 (by omega) h3.2.2.1
    (by dsimp only [W1]; omega) (by dsimp only [Q]; omega) (by dsimp only [B2]; omega) (by dsimp only [R4]; omega) (by dsimp only [J]; omega) (by omega) (by omega) (by omega)
    (by dsimp only [W1, Q]; exact le_trans hW3L (by omega)) (by dsimp only [J, B2]; exact le_trans hCapL (by omega)) (fun x hx => by have := h3.2.2.2 x hx; omega)
  dsimp only at hS4
  have hS4_t : (tmStage4Channel M).timeOf (stage4ChanParamsOf (cp, (x0OfW yI L2 w, (L2 + L2, x0OfW yI L2 w))), I_w) ≤
      2 * 10 ^ 6 * (C0 * Ttot) := by
    have hlogQ : (natEnc Q).length + 2 ≤ L_out := by dsimp only [L_out]; omega
    have ha : J * (B2 * (R4 + 1) + R4 + 1400 * W) ≤ 1400 * (J * (B2 * (R4 + 1) + R4 + W)) := by
      have := Nat.mul_le_mul_left J (show B2 * (R4 + 1) + R4 + 1400 * W ≤ 1400 * (B2 * (R4 + 1) + R4 + W) by omega)
      linarith only [this]
    have hb : numW3 + 1 ≤ (numW3 + 1) * L_out := Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega)
    have hc : Q * (J * (B2 * (R4 + 1) + R4 + 1400 * W) + B2 * ((natEnc B2).length + 1) +
        numW3 + 1) ≤
        1400 * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out)) := by
      have := Nat.mul_le_mul_left Q (show J * (B2 * (R4 + 1) + R4 + 1400 * W) + B2 * ((natEnc B2).length + 1) +
        numW3 + 1 ≤
        1400 * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) by omega)
      linarith only [this]
    have hd : (Q * J * (1400 * W) + Q * numW3 + Q * mulTimeBound M (4 * (1400 * W))) *
        ((natEnc Q).length + 2) ≤
        1400 * ((Q * J * W + Q * numW3 + Q * TmW) * L_out) := by
      have h1 : Q * J * (1400 * W) = 1400 * (Q * J * W) := by ring
      have h2 : Q * mulTimeBound M (4 * (1400 * W)) ≤ Q * TmW := Nat.mul_le_mul_left Q hT5600_W
      have h3m := Nat.mul_le_mul
        (show Q * J * (1400 * W) + Q * numW3 + Q * mulTimeBound M (4 * (1400 * W)) ≤
          1400 * (Q * J * W + Q * numW3 + Q * TmW) by omega) hlogQ
      linarith only [h3m]
    have he : (1400 * W) ^ 2 = 1960000 * W ^ 2 := by ring
    have hall : Q * (J * (B2 * (R4 + 1) + R4 + 1400 * W) + B2 * ((natEnc B2).length + 1) +
        numW3 + 1) +
        (Q * J * (1400 * W) + Q * numW3 + Q * mulTimeBound M (4 * (1400 * W))) *
        ((natEnc Q).length + 2) + (1400 * W) ^ 2 ≤ 2 * 10 ^ 6 * Ttot := by
      dsimp only [Ttot]; omega
    have hmul := Nat.mul_le_mul hCs4_le hall
    have hdist : C0 * (2 * 10 ^ 6 * Ttot) = 2 * 10 ^ 6 * (C0 * Ttot) := by ring
    exact le_trans hS4.1 (hdist ▸ hmul)
  have hS4_s : (tmStage4Channel M).spaceOf (stage4ChanParamsOf (cp, (x0OfW yI L2 w, (L2 + L2, x0OfW yI L2 w))), I_w) ≤
      1400 * (C0 * Stot) := by
    have hms := Nat.mul_le_mul_right (maxPushCount M.tm) hT5600_W
    have hsm : TmW * maxPushCount M.tm ≤ SmAll := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have h1 : Q * J * (1400 * W) = 1400 * (Q * J * W) := by ring
    have hall : Q * J * (1400 * W) + J * B2 + Q * numW3 + R4 +
        mulTimeBound M (4 * (1400 * W)) * maxPushCount M.tm ≤ 1400 * Stot := by
      dsimp only [Stot]; omega
    have hmul := Nat.mul_le_mul hCs4_le hall
    have hdist : C0 * (1400 * Stot) = 1400 * (C0 * Stot) := by ring
    exact le_trans hS4.2 (hdist ▸ hmul)
  -- Compose `tmH3NearChanWStep` with explicit `let` sharing!
  set D_T := C0 * Ttot; set D_S := C0 * Stot
  have hQJW_DT : Q * J * W ≤ D_T := le_trans hQJW_T (Nat.le_mul_of_pos_left Ttot h1_C0)
  have hQJW_DS : Q * J * W ≤ D_S := le_trans hQJW_S (Nat.le_mul_of_pos_left Stot h1_C0)
  have hQnum_DT : Q * numW3 ≤ D_T := le_trans hQnum_T (Nat.le_mul_of_pos_left Ttot h1_C0)
  have hQnum_DS : Q * numW3 ≤ D_S := le_trans hQnum_S (Nat.le_mul_of_pos_left Stot h1_C0)
  have hW_DT : W ≤ D_T := le_trans hW_QJW hQJW_DT
  have hW_DS : W ≤ D_S := le_trans hW_QJW hQJW_DS
  let mCtx := h3ChW_mCtx
  let mItem := h3ChW_mItem
  let mCpY := h3ChW_mCpY
  let mL2Om := h3ChW_mL2Om
  let mCp := h3ChW_mCp
  let mYI := h3ChW_mYI
  let mL2 := h3ChW_mL2
  let mOm := h3ChW_mOm
  let mW := h3ChW_mW
  let mZ := h3ChW_mZ
  let mX0 := h3ChW_mX0 M
  let m2L2 := h3ChW_m2L2
  let mI := h3ChW_mI M
  let mPar := h3ChW_mPar M
  let mOut := h3ChW_mOut M
  have hmCtx := tm_fst_ts h3ChanWCtxEnc h3ChanWItemEnc q hCtxL hItemL
  have hmCtx_t : mCtx.timeOf q ≤ 2 * 10 ^ 4 * D_T := by dsimp only [mCtx, h3ChW_mCtx]; linarith only [hmCtx.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmCtx_s : mCtx.spaceOf q ≤ 2 * 10 ^ 4 * D_S := by dsimp only [mCtx, h3ChW_mCtx]; linarith only [hmCtx.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmItem := tm_snd_ts h3ChanWCtxEnc h3ChanWItemEnc q hCtxL hItemL
  have hmItem_t : mItem.timeOf q ≤ 2 * 10 ^ 4 * D_T := by dsimp only [mItem, h3ChW_mItem]; linarith only [hmItem.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmItem_s : mItem.spaceOf q ≤ 2 * 10 ^ 4 * D_S := by dsimp only [mItem, h3ChW_mItem]; linarith only [hmItem.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmCpY := tm_comp_ts mCtx (TM2Spec.fst (pairBitEnc convParamsEnc natEnc) (pairBitEnc natEnc fxComplexEnc)) q
    hmCtx_t hmCtx_s (tm_fst_ts _ _ ctx hCpYL hL2OmL).1 (tm_fst_ts _ _ ctx hCpYL hL2OmL).2 hInL hCtxL hCpYL
  have hmCpY_t : mCpY.timeOf q ≤ 10 ^ 5 * D_T := by dsimp only [mCpY, h3ChW_mCpY]; linarith only [hmCpY.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmCpY_s : mCpY.spaceOf q ≤ 10 ^ 5 * D_S := by dsimp only [mCpY, h3ChW_mCpY]; linarith only [hmCpY.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmL2Om := tm_comp_ts mCtx (TM2Spec.snd (pairBitEnc convParamsEnc natEnc) (pairBitEnc natEnc fxComplexEnc)) q
    hmCtx_t hmCtx_s (tm_snd_ts _ _ ctx hCpYL hL2OmL).1 (tm_snd_ts _ _ ctx hCpYL hL2OmL).2 hInL hCtxL hL2OmL
  have hmL2Om_t : mL2Om.timeOf q ≤ 10 ^ 5 * D_T := by dsimp only [mL2Om, h3ChW_mL2Om]; linarith only [hmL2Om.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmL2Om_s : mL2Om.spaceOf q ≤ 10 ^ 5 * D_S := by dsimp only [mL2Om, h3ChW_mL2Om]; linarith only [hmL2Om.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmCp := tm_comp_ts mCpY (TM2Spec.fst convParamsEnc natEnc) q
    hmCpY_t hmCpY_s (tm_fst_ts _ _ (cp, yI) hCpL hyIL).1 (tm_fst_ts _ _ (cp, yI) hCpL hyIL).2 hInL hCpYL hCpL
  have hmCp_t : mCp.timeOf q ≤ 4 * 10 ^ 5 * D_T := by dsimp only [mCp, h3ChW_mCp]; linarith only [hmCp.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmCp_s : mCp.spaceOf q ≤ 4 * 10 ^ 5 * D_S := by dsimp only [mCp, h3ChW_mCp]; linarith only [hmCp.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmYI := tm_comp_ts mCpY (TM2Spec.snd convParamsEnc natEnc) q
    hmCpY_t hmCpY_s (tm_snd_ts _ _ (cp, yI) hCpL hyIL).1 (tm_snd_ts _ _ (cp, yI) hCpL hyIL).2 hInL hCpYL hyIL
  have hmYI_t : mYI.timeOf q ≤ 4 * 10 ^ 5 * D_T := by dsimp only [mYI, h3ChW_mYI]; linarith only [hmYI.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmYI_s : mYI.spaceOf q ≤ 4 * 10 ^ 5 * D_S := by dsimp only [mYI, h3ChW_mYI]; linarith only [hmYI.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmL2 := tm_comp_ts mL2Om (TM2Spec.fst natEnc fxComplexEnc) q
    hmL2Om_t hmL2Om_s (tm_fst_ts _ _ (L2, ω) hL2L hωL).1 (tm_fst_ts _ _ (L2, ω) hL2L hωL).2 hInL hL2OmL hL2L
  have hmL2_t : mL2.timeOf q ≤ 4 * 10 ^ 5 * D_T := by dsimp only [mL2, h3ChW_mL2]; linarith only [hmL2.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmL2_s : mL2.spaceOf q ≤ 4 * 10 ^ 5 * D_S := by dsimp only [mL2, h3ChW_mL2]; linarith only [hmL2.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmOm := tm_comp_ts mL2Om (TM2Spec.snd natEnc fxComplexEnc) q
    hmL2Om_t hmL2Om_s (tm_snd_ts _ _ (L2, ω) hL2L hωL).1 (tm_snd_ts _ _ (L2, ω) hL2L hωL).2 hInL hL2OmL hωL
  have hmOm_t : mOm.timeOf q ≤ 4 * 10 ^ 5 * D_T := by dsimp only [mOm, h3ChW_mOm]; linarith only [hmOm.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmOm_s : mOm.spaceOf q ≤ 4 * 10 ^ 5 * D_S := by dsimp only [mOm, h3ChW_mOm]; linarith only [hmOm.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmW := tm_comp_ts mItem (TM2Spec.fst natEnc fxListListEnc) q
    hmItem_t hmItem_s (tm_fst_ts _ _ item hwL hZL).1 (tm_fst_ts _ _ item hwL hZL).2 hInL hItemL hwL
  have hmW_t : mW.timeOf q ≤ 10 ^ 5 * D_T := by dsimp only [mW, h3ChW_mW]; linarith only [hmW.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmW_s : mW.spaceOf q ≤ 10 ^ 5 * D_S := by dsimp only [mW, h3ChW_mW]; linarith only [hmW.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmZ := tm_comp_ts mItem (TM2Spec.snd natEnc fxListListEnc) q
    hmItem_t hmItem_s (tm_snd_ts _ _ item hwL hZL).1 (tm_snd_ts _ _ item hwL hZL).2 hInL hItemL hZL
  have hmZ_t : mZ.timeOf q ≤ 10 ^ 5 * D_T := by dsimp only [mZ, h3ChW_mZ]; linarith only [hmZ.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmZ_s : mZ.spaceOf q ≤ 10 ^ 5 * D_S := by dsimp only [mZ, h3ChW_mZ]; linarith only [hmZ.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmYIL2 := tm_pair_ts mYI mL2 q hmYI_t hmYI_s hmL2_t hmL2_s hInL hyIL hL2L
  have hmYIL2_t : (TM2Spec.pair mYI mL2).timeOf q ≤ 2 * 10 ^ 6 * D_T := by linarith only [hmYIL2.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmYIL2_s : (TM2Spec.pair mYI mL2).spaceOf q ≤ 2 * 10 ^ 6 * D_S := by linarith only [hmYIL2.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmX0In := tm_pair_ts (TM2Spec.pair mYI mL2) mW q hmYIL2_t hmYIL2_s hmW_t hmW_s hInL hmYIL2.2.2 hwL
  have hmX0In_t : (TM2Spec.pair (TM2Spec.pair mYI mL2) mW).timeOf q ≤ 6 * 10 ^ 6 * D_T := by linarith only [hmX0In.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmX0In_s : (TM2Spec.pair (TM2Spec.pair mYI mL2) mW).spaceOf q ≤ 6 * 10 ^ 6 * D_S := by linarith only [hmX0In.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmX0 := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mYI mL2) mW) (tmX0OfW M) q hmX0In_t hmX0In_s hx0_t hx0_s hInL hmX0In.2.2 hx0L
  have hmX0_t : mX0.timeOf q ≤ 2 * 10 ^ 7 * D_T := by dsimp only [mX0, h3ChW_mX0]; linarith only [hmX0.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmX0_s : mX0.spaceOf q ≤ 2 * 10 ^ 7 * D_S := by dsimp only [mX0, h3ChW_mX0]; linarith only [hmX0.2, hQJW_DS, hW_DS, hQJW_pos]
  have hm2L2In := tm_pair_ts mL2 mL2 q hmL2_t hmL2_s hmL2_t hmL2_s hInL hL2L hL2L
  have hm2L2In_t : (TM2Spec.pair mL2 mL2).timeOf q ≤ 2 * 10 ^ 6 * D_T := by linarith only [hm2L2In.1, hQJW_DT, hW_DT, hQJW_pos]
  have hm2L2In_s : (TM2Spec.pair mL2 mL2).spaceOf q ≤ 2 * 10 ^ 6 * D_S := by linarith only [hm2L2In.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hAdd2_t : tmNatAdd.timeOf (L2, L2) ≤ 200 * W := by have h0 := tmNatAdd_timeOf_le (L2, L2); dsimp only at h0; omega
  have hAdd2_s : tmNatAdd.spaceOf (L2, L2) ≤ 50 * W := by have h0 := tmNatAdd_spaceOf_le (L2, L2); dsimp only at h0; omega
  have hm2L2 := tm_comp_ts (TM2Spec.pair mL2 mL2) tmNatAdd q hm2L2In_t hm2L2In_s hAdd2_t hAdd2_s hInL hm2L2In.2.2 h2L2L'
  have hm2L2_t : m2L2.timeOf q ≤ 6 * 10 ^ 6 * D_T := by dsimp only [m2L2, h3ChW_m2L2]; linarith only [hm2L2.1, hQJW_DT, hW_DT, hQJW_pos]
  have hm2L2_s : m2L2.spaceOf q ≤ 6 * 10 ^ 6 * D_S := by dsimp only [m2L2, h3ChW_m2L2]; linarith only [hm2L2.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmCpOm := tm_pair_ts mCp mOm q hmCp_t hmCp_s hmOm_t hmOm_s hInL hCpL hωL
  have hmCpOm_t : (TM2Spec.pair mCp mOm).timeOf q ≤ 2 * 10 ^ 6 * D_T := by linarith only [hmCpOm.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmCpOm_s : (TM2Spec.pair mCp mOm).spaceOf q ≤ 2 * 10 ^ 6 * D_S := by linarith only [hmCpOm.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmIIn := tm_pair_ts (TM2Spec.pair mCp mOm) mZ q hmCpOm_t hmCpOm_s hmZ_t hmZ_s hInL hmCpOm.2.2 hZL
  have hmIIn_t : (TM2Spec.pair (TM2Spec.pair mCp mOm) mZ).timeOf q ≤ 6 * 10 ^ 6 * D_T := by linarith only [hmIIn.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmIIn_s : (TM2Spec.pair (TM2Spec.pair mCp mOm) mZ).spaceOf q ≤ 6 * 10 ^ 6 * D_S := by linarith only [hmIIn.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmI := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mCp mOm) mZ) (tmConvStage3 M) q hmIIn_t hmIIn_s hI3_t hI3_s hInL hmIIn.2.2 hI3_enc
  have hmI_t : mI.timeOf q ≤ 2 * 10 ^ 7 * D_T := by dsimp only [mI, h3ChW_mI]; linarith only [hmI.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmI_s : mI.spaceOf q ≤ 2 * 10 ^ 7 * D_S := by dsimp only [mI, h3ChW_mI]; linarith only [hmI.2, hQJW_DS, hW_DS, hQJW_pos]
  have hm2L2X0 := tm_pair_ts m2L2 mX0 q hm2L2_t hm2L2_s hmX0_t hmX0_s hInL h2L2L' hx0L
  have hm2L2X0_t : (TM2Spec.pair m2L2 mX0).timeOf q ≤ 6 * 10 ^ 7 * D_T := by linarith only [hm2L2X0.1, hQJW_DT, hW_DT, hQJW_pos]
  have hm2L2X0_s : (TM2Spec.pair m2L2 mX0).spaceOf q ≤ 6 * 10 ^ 7 * D_S := by linarith only [hm2L2X0.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmX0Pair := tm_pair_ts mX0 (TM2Spec.pair m2L2 mX0) q hmX0_t hmX0_s hm2L2X0_t hm2L2X0_s hInL hx0L hm2L2X0.2.2
  have hmX0Pair_t : (TM2Spec.pair mX0 (TM2Spec.pair m2L2 mX0)).timeOf q ≤ 2 * 10 ^ 8 * D_T := by linarith only [hmX0Pair.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmX0Pair_s : (TM2Spec.pair mX0 (TM2Spec.pair m2L2 mX0)).spaceOf q ≤ 2 * 10 ^ 8 * D_S := by linarith only [hmX0Pair.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmParIn := tm_pair_ts mCp (TM2Spec.pair mX0 (TM2Spec.pair m2L2 mX0)) q hmCp_t hmCp_s hmX0Pair_t hmX0Pair_s hInL hCpL hmX0Pair.2.2
  have hmParIn_t : (TM2Spec.pair mCp (TM2Spec.pair mX0 (TM2Spec.pair m2L2 mX0))).timeOf q ≤ 5 * 10 ^ 8 * D_T := by linarith only [hmParIn.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmParIn_s : (TM2Spec.pair mCp (TM2Spec.pair mX0 (TM2Spec.pair m2L2 mX0))).spaceOf q ≤ 5 * 10 ^ 8 * D_S := by linarith only [hmParIn.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmPar := tm_comp_ts (TM2Spec.pair mCp (TM2Spec.pair mX0 (TM2Spec.pair m2L2 mX0))) tmStage4ChanParamsOf q hmParIn_t hmParIn_s hPar_t hPar_s hInL hmParIn.2.2 hParL
  have hmPar_t : mPar.timeOf q ≤ 2 * 10 ^ 9 * D_T := by dsimp only [mPar, h3ChW_mPar]; linarith only [hmPar.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmPar_s : mPar.spaceOf q ≤ 2 * 10 ^ 9 * D_S := by dsimp only [mPar, h3ChW_mPar]; linarith only [hmPar.2, hQJW_DS, hW_DS, hQJW_pos]
  have hmOutIn := tm_pair_ts mPar mI q hmPar_t hmPar_s hmI_t hmI_s hInL hParL hI3_enc
  have hmOutIn_t : (TM2Spec.pair mPar mI).timeOf q ≤ 5 * 10 ^ 9 * D_T := by linarith only [hmOutIn.1, hQJW_DT, hW_DT, hQJW_pos]
  have hmOutIn_s : (TM2Spec.pair mPar mI).spaceOf q ≤ 5 * 10 ^ 9 * D_S := by linarith only [hmOutIn.2.1, hQJW_DS, hW_DS, hQJW_pos]
  have hmOut := tm_comp_ts (TM2Spec.pair mPar mI) (tmStage4Channel M) q hmOutIn_t hmOutIn_s hS4_t hS4_s hInL hmOutIn.2.2 hOutL
  have hmOut_t : mOut.timeOf q ≤ 2 * 10 ^ 10 * D_T := by dsimp only [mOut, h3ChW_mOut]; linarith only [hmOut.1, hQJW_DT, hQnum_DT, hW_DT, hQJW_pos]
  have hmOut_s : mOut.spaceOf q ≤ 2 * 10 ^ 10 * D_S := by dsimp only [mOut, h3ChW_mOut]; linarith only [hmOut.2, hQJW_DS, hQnum_DS, hW_DS, hQJW_pos]
  have hmFinal := tm_pair_ts mCtx mOut q hmCtx_t hmCtx_s hmOut_t hmOut_s hInL hCtxL hOutL
  have hdistT : 10 ^ 13 * C0 * Ttot = 10 ^ 13 * D_T := by dsimp only [D_T]; ring
  have hdistS : 10 ^ 13 * C0 * Stot = 10 ^ 13 * D_S := by dsimp only [D_S]; ring
  have hEqT : (tmH3NearChanWStep M).timeOf q = (TM2Spec.pair mCtx mOut).timeOf q := by
    unfold tmH3NearChanWStep; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmH3NearChanWStep M).spaceOf q = (TM2Spec.pair mCtx mOut).spaceOf q := by
    unfold tmH3NearChanWStep; exact tmSpecCongr_spaceOf _ _ q
  refine ⟨?_, ?_, hOut_len, hOutL⟩
  · change (tmH3NearChanWStep M).timeOf q ≤ 10 ^ 13 * C0 * Ttot
    rw [hEqT]; linarith only [hmFinal.1, hdistT, hQJW_DT, hQnum_DT, hW_DT, hQJW_pos]
  · change (tmH3NearChanWStep M).spaceOf q ≤ 10 ^ 13 * C0 * Stot
    rw [hEqS]; linarith only [hmFinal.2.1, hdistS, hQJW_DS, hQnum_DS, hW_DS, hQJW_pos]

/-! ### Shared Stage 1 + Stage 2 Bundle under `H3DyadicSizeHyp` -/

set_option maxHeartbeats 1200000 in
private lemma h3Dyadic_s12_bundle
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (cp : ConvParams) (X L yI e L2 W ρ1 ρ3 : ℕ),
      H3DyadicSizeHyp cp X L yI e L2 W ρ1 ρ3 →
      let ω := omegaOfCp cp
      let s1In : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
      let s1Out := h3DyadicStage1Fn s1In
      let h := 2 ^ e; let Q := cpQ cp; let J := cpJ cp; let B3 := cpB3 cp
      let chMax := stage2ChCostMax (cpW1 cp) (cpB1 cp) (cpR2 cp) (cpPf2 cp)
      let TmW := mulTimeBound M (6000 * W)
      let BT := h3NearBT M cp X L yI e L2 W ρ1 ρ3
      let BS := h3NearBS M cp X L yI e L2 W ρ1 ρ3
      tmComputeOmega.timeOf cp ≤ C * BT ∧
      tmComputeOmega.spaceOf cp ≤ C * BS ∧
      (fxComplexEnc ω).length ≤ W ∧
      (∀ j < 2 * J, (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).1).length ≤ 100 * W ∧
        (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).2).length ≤ 100 * W) ∧
      (tmH3DyadicStage1 M).timeOf s1In ≤ C * BT ∧
      (tmH3DyadicStage1 M).spaceOf s1In ≤ C * BS ∧
      (dyadicS1OutEnc s1Out).length ≤ 10 ^ 4 * (h * (ρ3 + 1) * J * W) ∧
      (∀ (isW : Bool) (t : ℕ), t ≤ cpB1 cp →
        let uBy := if isW then s1Out.1.2.1 else s1Out.2.1
        let vBy := if isW then s1Out.1.2.2 else s1Out.2.2
        let Z := dyadicStage2FastFn cp e t s1Out.1.1 uBy vBy
        (tmDyadicStage2 M).timeOf (((cp, (e, t)), s1Out.1.1), (uBy, vBy)) ≤
          10 ^ 5 * C * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
            e * dyadicMaxLevelMulTime M Q e B3 +
            e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) +
            (e + 2) * J * h * Q * W) ∧
        (tmDyadicStage2 M).spaceOf (((cp, (e, t)), s1Out.1.1), (uBy, vBy)) ≤ 100 * C * BS ∧
        Z.length = 2 * h ∧
        (∀ Zw ∈ Z, Zw.length = J ∧ ∀ r ∈ Zw, r.length = 2 * Q ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ 100 * W)) := by
  obtain ⟨Com, hCom⟩ := tmComputeOmega_bounds
  obtain ⟨Cs1, hCs1⟩ := tmH3DyadicStage1_bounds M
  obtain ⟨Cs2, hCs2⟩ := tmDyadicStage2_bounds M
  set C0 := Com + Cs1 + Cs2 + 10
  refine ⟨C0, by dsimp only [C0]; omega, fun cp X L yI e L2 W ρ1 ρ3 hH => ?_⟩
  dsimp only
  set ω := omegaOfCp cp
  set s1In : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
  set s1Out := h3DyadicStage1Fn s1In
  set h := 2 ^ e; set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set R4 := cpR4 cp; set J := cpJ cp; set B3 := cpB3 cp
  set chMax := stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)
  set TmS1 := mulTimeBound M (3 * J * B3)
  set TmW := mulTimeBound M (6000 * W)
  set BT := h3NearBT M cp X L yI e L2 W ρ1 ρ3
  set BS := h3NearBS M cp X L yI e L2 W ρ1 ρ3
  have hh : 1 ≤ h := Nat.one_le_two_pow
  have hJ1 : 1 ≤ J := Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by have := hH.hW_base; omega
  have hW1_pos : 1 ≤ W := by omega
  rcases cp_fields_enc_le cp W (by have := hH.hW_base; omega) with
    ⟨hW1L, hW2L, hQL, hB1L, hB2L, hR2L, hPf2L, hR4L, hPL, hSL, hBL, hB3L, hJL⟩
  have h2eL : (natEnc (2 ^ e)).length ≤ W := by have := hH.hW_base; omega
  have he_le_W : e ≤ W := by rw [natEnc_length, Nat.size_pow] at h2eL; omega
  -- 1. `tmComputeOmega` + chirps
  have hOm := hCom cp W hH.hB hH.hs (by have := hH.hW_base; omega)
  have hOmL : (fxComplexEnc ω).length ≤ W := hOm.2.2
  have hChW : ∀ j < 2 * J, (fxComplexEnc (chirpState (cpB cp) ω j).1).length ≤ W ∧
      (fxComplexEnc (chirpState (cpB cp) ω j).2).length ≤ W := fun j hj => by
    have h := chirpState_natAbs_and_enc hH.hB hH.hs hH.hBJ false j hj
    have := hH.hW_base; exact ⟨le_trans h.2.2.2.2.1 (by omega), le_trans h.2.2.2.2.2 (by omega)⟩
  have hChC : ∀ j < 2 * J, (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).1).length ≤ 100 * W ∧
      (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).2).length ≤ 100 * W := fun j hj => by
    have h := chirpState_natAbs_and_enc hH.hB hH.hs hH.hBJ true j hj
    have := hH.hW_base; exact ⟨le_trans h.2.2.2.2.1 (by omega), le_trans h.2.2.2.2.2 (by omega)⟩
  have hOm_t : tmComputeOmega.timeOf cp ≤ C0 * BT := by
    refine le_trans hOm.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) ?_)
    dsimp only [BT, h3NearBT]; omega
  have hOm_s : tmComputeOmega.spaceOf cp ≤ C0 * BS := by
    refine le_trans hOm.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) ?_)
    have h1 : W ≤ h * ((ρ3 + 1) * J + Q * J + (Nat.sqrt L2 + 3) + 1) * W :=
      Nat.le_mul_of_pos_left W (Nat.mul_pos hh (Nat.succ_pos _))
    dsimp only [BS, h3NearBS, h, J, Q] at h1 ⊢; omega
  -- 2. Stage 1 (`tmH3DyadicStage1 M`)
  have hS1 := hCs1 cp X L yI e L2 ω ρ3 W hH.hW1 hH.hQ hH.hB2 hH.hP hH.hPJ hH.he
    hH.hyI_ev hH.hL2_ev hH.hL2_eq (by have := hH.hW_base; omega) (by have := hH.hW_base; omega)
    hOmL hH.hX_W hH.hL_W hH.hyI_W hH.he_W h2eL hH.hL2_W hH.hyhL_W hH.h2XLL_W hH.hblk hChW
  dsimp only at hS1
  rcases hS1 with ⟨hS1_t0, hS1_s0, hS1_pw, hS1_lt, _, hS1_l1, hS1_l2, hS1_l3, hS1_l4, hS1_nd, hS1_enc⟩
  have hT48_W : mulTimeBound M (48 * W) ≤ TmW := mulTimeBound_mono M (by omega)
  have hS1_t : (tmH3DyadicStage1 M).timeOf s1In ≤ C0 * BT := by
    refine le_trans hS1_t0 (Nat.mul_le_mul (by dsimp only [C0]; omega) ?_)
    have h1 : J * (mulTimeBound M (48 * W) + W) * (Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2 + (Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3)) ≤
        J * (TmW + W) * (Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2 + (Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J (by omega))
    have h2 : (ρ3 + 1) * (TmS1 + J * (mulTimeBound M (48 * W) + W) * (Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2 + (Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3)) + W ^ 2 + W * (Nat.log 2 (2 * h * (ρ3 + 1) + 1) + 2)) ≤
        (ρ3 + 1) * (TmS1 + J * (TmW + W) * (Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2 + (Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3)) + W ^ 2 + W * (Nat.log 2 (2 * h * (ρ3 + 1) + 1) + 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (Nat.sqrt L2 + 3 + 1) * ((Nat.log 2 (Nat.sqrt L2 + 3 + 1) + 2) * W ^ 2 + mulTimeBound M (48 * W)) ≤
        (Nat.sqrt L2 + 3 + 1) * ((Nat.log 2 (Nat.sqrt L2 + 3 + 1) + 2) * W ^ 2 + TmW) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : h * ((ρ3 + 1) * (TmS1 + J * (mulTimeBound M (48 * W) + W) * (Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2 + (Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3)) + W ^ 2 + W * (Nat.log 2 (2 * h * (ρ3 + 1) + 1) + 2)) +
        (Nat.sqrt L2 + 3 + 1) * ((Nat.log 2 (Nat.sqrt L2 + 3 + 1) + 2) * W ^ 2 + mulTimeBound M (48 * W))) ≤
        h * ((ρ3 + 1) * (TmS1 + J * (TmW + W) * (Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2 + (Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3)) + W ^ 2 + W * (Nat.log 2 (2 * h * (ρ3 + 1) + 1) + 2)) +
        (Nat.sqrt L2 + 3 + 1) * ((Nat.log 2 (Nat.sqrt L2 + 3 + 1) + 2) * W ^ 2 + TmW)) :=
      Nat.mul_le_mul_left h (by omega)
    have h5 : (J + 1) * (Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3) * mulTimeBound M (48 * W) ≤
        (J + 1) * (Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3) * TmW :=
      Nat.mul_le_mul_left _ hT48_W
    dsimp only [BT, h3NearBT, h, J, B3, TmS1, TmW] at h4 h5 ⊢; omega
  have hS1_s : (tmH3DyadicStage1 M).spaceOf s1In ≤ C0 * BS := by
    refine le_trans hS1_s0 (Nat.mul_le_mul (by dsimp only [C0]; omega) ?_)
    have hsub : (ρ3 + 1) * J + (Nat.sqrt L2 + 3) + 1 ≤
        (ρ3 + 1) * J + Q * J + (Nat.sqrt L2 + 3) + 1 := by
      generalize Q * J = x; omega
    have h1 : h * ((ρ3 + 1) * J + (Nat.sqrt L2 + 3) + 1) * W ≤
        h * ((ρ3 + 1) * J + Q * J + (Nat.sqrt L2 + 3) + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left h hsub)
    have h2 : (TmS1 + mulTimeBound M (48 * W)) * maxPushCount M.tm ≤ (TmS1 + TmW) * maxPushCount M.tm :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [BS, h3NearBS, h, J, Q, B3, TmS1, TmW] at h1 h2 ⊢; omega
  -- 3. Stage 2 (`tmDyadicStage2 M`) at width `W2 = 100 * W`, `A = 2 ^ (13 * W)`:
  have hNodeTags := h3DyadicStage1Fn_node_tags_ok cp X L yI e L2 ω
    hH.hW1 hH.hQ hH.hB2 hH.hP hH.hPJ hH.hyI_ev hH.hL2_ev hH.hL2_eq
  dsimp only at hNodeTags
  have hAl_len_W1 : s1Out.1.1.length ≤ W1 := by
    have hnodup : s1Out.1.1.Nodup := List.Pairwise.imp (fun {a b} h => ne_of_lt h) hS1_pw
    have hsub : s1Out.1.1.toFinset ⊆ Finset.range W1 := fun α hα =>
      Finset.mem_range.mpr (hS1_lt α (List.mem_toFinset.mp hα))
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_range] at hc
    exact hc
  refine ⟨hOm_t, hOm_s, hOmL, hChC, hS1_t, hS1_s, hS1_enc, ?_⟩
  intro isW t ht
  set uBy := if isW then s1Out.1.2.1 else s1Out.2.1
  set vBy := if isW then s1Out.1.2.2 else s1Out.2.2
  have huLen : uBy.length = J := by cases isW <;> [exact hS1_l3; exact hS1_l1]
  have hvLen : vBy.length = J := by cases isW <;> [exact hS1_l4; exact hS1_l2]
  have hmem_all : ∀ nd, (nd ∈ uBy ∨ nd ∈ vBy) →
      nd ∈ s1Out.1.2.1 ++ s1Out.1.2.2 ++ s1Out.2.1 ++ s1Out.2.2 := fun nd hnd => by
    cases isW
    · simp only [uBy, vBy, Bool.false_eq_true, ↓reduceIte] at hnd
      rcases hnd with h1 | h2
      · simp [h1]
      · simp [h2]
    · simp only [uBy, vBy, ↓reduceIte] at hnd
      rcases hnd with h1 | h2
      · simp [h1]
      · simp [h2]
  have htL : (natEnc t).length ≤ W := le_trans (natEnc_length_mono ht) hB1L
  have hQp1L : (natEnc (Q + 1)).length ≤ W + 1 := by
    have hadd := natEnc_length_add_le Q 1
    have h1 : (natEnc 1).length = 1 := by rw [natEnc_length]; rfl
    dsimp only [Q] at hadd ⊢; omega
  have hW2_1 : (convParamsEnc cp).length + (natEnc (Q + 1)).length + (natEnc e).length + (natEnc t).length +
      cpS cp + (natEnc J).length + 60 ≤ 100 * W := by have := hH.hW_base; have := hH.he_W; dsimp only [J]; omega
  have hW2_vctx : ∀ α < W1, (stage2VCtxEnc (((W1, Q), (B1, cpR2 cp)), ((cpPf2 cp, t), α))).length + 20 ≤ 100 * W := by
    intro α hα
    have hαL : (natEnc α).length ≤ W := le_trans (natEnc_length_mono (le_of_lt hα)) hW1L
    dsimp only [stage2VCtxEnc, nat2Enc]
    simp only [pairBitEnc_length]; dsimp only [W1, Q, B1]; omega
  have hW2_A : 3 * (natEnc (W1 * 2 ^ (13 * W))).length + 20 ≤ 100 * W := by
    have h1 := natEnc_length_mul_le W1 (2 ^ (13 * W))
    have h2 : (natEnc (2 ^ (13 * W))).length = 13 * W + 1 := by rw [natEnc_length, Nat.size_pow]
    dsimp only [W1] at h1 ⊢; linarith only [h1, h2, hW1L, hW100]
  have hW2_dal : cpB cp + (natEnc (cpB cp)).length + B3 + (natEnc B3).length + 10 * B3 +
      3 * (natEnc (W1 * e)).length + (natEnc (8 * Q * 2 ^ e)).length + 120 ≤ 100 * W := by
    have h1 := natEnc_length_mul_le W1 e
    have h2 := natEnc_length_mul_le (8 * Q) (2 ^ e)
    have h3 := natEnc_length_mul_le 8 Q
    have h8 : (natEnc 8).length = 4 := by rw [natEnc_length]; rfl
    have := hH.hW_base; have := hH.he_W; dsimp only [W1, Q, B3] at h1 h2 h3 ⊢; omega
  have huB_ok : ∀ uNode ∈ uBy, uNode.length = h ∧
      ∀ u ∈ uNode, u.length ≤ ρ3 ∧ (u.map Prod.fst).Pairwise (· < ·) ∧
        ∀ p ∈ u, p.1 < Q * W1 ∧ (natEnc p.1).length ≤ 100 * W ∧ (fxComplexEnc p.2).length ≤ 100 * W := by
    intro nd hnd
    have hndA := hmem_all nd (Or.inl hnd)
    have h1 := hS1_nd nd hndA
    refine ⟨h1.1, fun u hu => ?_⟩
    have h2 := h1.2 u hu
    have h3 := hNodeTags nd hndA u hu
    exact ⟨h2.1, h3.1, fun p hp => ⟨h3.2 p hp, by have := (h2.2 p hp).1; omega, by have := (h2.2 p hp).2; omega⟩⟩
  have hvB_ok : ∀ vNode ∈ vBy, vNode.length = h ∧
      ∀ v ∈ vNode, v.length ≤ ρ3 ∧ (v.map Prod.fst).Pairwise (· < ·) ∧
        ∀ p ∈ v, p.1 < Q * W1 ∧ (natEnc p.1).length ≤ 100 * W ∧ (fxComplexEnc p.2).length ≤ 100 * W ∧
          p.2.1.natAbs ≤ 2 ^ (13 * W) ∧ p.2.2.natAbs ≤ 2 ^ (13 * W) := by
    intro nd hnd
    have hndA := hmem_all nd (Or.inr hnd)
    have h1 := hS1_nd nd hndA
    refine ⟨h1.1, fun v hv => ?_⟩
    have h2 := h1.2 v hv
    have h3 := hNodeTags nd hndA v hv
    refine ⟨h2.1, h3.1, fun p hp => ?_⟩
    have hpB := h2.2 p hp
    have hna := fxComplex_natAbs_le_pow13_h3 hW100 hpB.2
    exact ⟨h3.2 p hp, by omega, by omega, hna.1, hna.2⟩
  have hS2 := hCs2 cp e t s1Out.1.1 uBy vBy ρ3 (2 ^ (13 * W)) (100 * W)
    hH.hW1 hH.hQ hH.hB3 hH.he hAl_len_W1 hS1_lt hW2_1 hW2_vctx hW2_A hW2_dal huLen hvLen huB_ok hvB_ok
  dsimp only at hS2
  have hCh_le : stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t ≤ chMax := stage2ChCost_le_max ht
  have hT2e_W : mulTimeBound M (2 * e + 2) ≤ TmW := mulTimeBound_mono M (by omega)
  have hT200_W : mulTimeBound M (2 * (100 * W)) ≤ TmW := mulTimeBound_mono M (by omega)
  have hAl_le : s1Out.1.1.length ≤ ρ1 := hH.hAlLen
  have hS2_t : (tmDyadicStage2 M).timeOf (((cp, (e, t)), s1Out.1.1), (uBy, vBy)) ≤
      10 ^ 5 * C0 * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) +
        (e + 2) * h * TmW) + (e + 2) * J * h * Q * W) := by
    have ha : (100 * W) ^ 2 + stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t ≤ 10 ^ 4 * (W ^ 2 + chMax) := by
      have : (100 * W) ^ 2 = 10 ^ 4 * W ^ 2 := by ring
      omega
    have hb : h * (ρ3 + 1) * ((100 * W) ^ 2 + stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t) ≤
        10 ^ 4 * (h * (ρ3 + 1) * (W ^ 2 + chMax)) := by
      have := Nat.mul_le_mul_left (h * (ρ3 + 1)) ha; linarith only [this]
    have hc : h * Q * (100 * W) + h * mulTimeBound M (2 * e + 2) ≤ 100 * (h * Q * W + h * TmW) := by
      have h1 : h * Q * (100 * W) = 100 * (h * Q * W) := by ring
      have h2 : h * mulTimeBound M (2 * e + 2) ≤ h * TmW := Nat.mul_le_mul_left h hT2e_W
      omega
    have hd : e * (e + 1) * (h * Q * (100 * W) + h * mulTimeBound M (2 * e + 2)) ≤
        10 ^ 4 * (e * (e + 1) * (h * Q * W + h * TmW)) := by
      have := Nat.mul_le_mul_left (e * (e + 1)) (le_trans hc (by omega : 100 * (h * Q * W + h * TmW) ≤ 10 ^ 4 * (h * Q * W + h * TmW)))
      linarith only [this]
    have he1 : (s1Out.1.1.length + 1) *
        (h * (ρ3 + 1) * ((100 * W) ^ 2 + stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t) +
          e * dyadicMaxLevelMulTime M Q e B3 +
          e * (e + 1) * (h * Q * (100 * W) + h * mulTimeBound M (2 * e + 2))) ≤
        10 ^ 4 * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
          e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW))) := by
      have hsum : h * (ρ3 + 1) * ((100 * W) ^ 2 + stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t) +
          e * dyadicMaxLevelMulTime M Q e B3 +
          e * (e + 1) * (h * Q * (100 * W) + h * mulTimeBound M (2 * e + 2)) ≤
          10 ^ 4 * (h * (ρ3 + 1) * (W ^ 2 + chMax) + e * dyadicMaxLevelMulTime M Q e B3 +
            e * (e + 1) * (h * Q * W + h * TmW)) := by omega
      have hm := Nat.mul_le_mul (by omega : s1Out.1.1.length + 1 ≤ ρ1 + 1) hsum
      linarith only [hm]
    have hf : (e + 2) * h * mulTimeBound M (2 * (100 * W)) ≤ (e + 2) * h * TmW :=
      Nat.mul_le_mul_left _ hT200_W
    have hg : (e + 2) * J * h * Q * (100 * W) = 100 * ((e + 2) * J * h * Q * W) := by ring
    have hall : J * ((s1Out.1.1.length + 1) *
          (h * (ρ3 + 1) * ((100 * W) ^ 2 + stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t) +
            e * dyadicMaxLevelMulTime M Q e B3 +
            e * (e + 1) * (h * Q * (100 * W) + h * mulTimeBound M (2 * e + 2))) +
          (e + 2) * h * mulTimeBound M (2 * (100 * W))) +
        (e + 2) * J * h * Q * (100 * W) ≤
        10 ^ 5 * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
          e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) +
          (e + 2) * h * TmW) + (e + 2) * J * h * Q * W) := by
      have hJmul := Nat.mul_le_mul_left J (show (s1Out.1.1.length + 1) *
          (h * (ρ3 + 1) * ((100 * W) ^ 2 + stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t) +
            e * dyadicMaxLevelMulTime M Q e B3 +
            e * (e + 1) * (h * Q * (100 * W) + h * mulTimeBound M (2 * e + 2))) +
          (e + 2) * h * mulTimeBound M (2 * (100 * W)) ≤
          10 ^ 5 * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
            e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) +
            (e + 2) * h * TmW) by omega)
      have hJdist : J * (10 ^ 5 * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
            e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) +
            (e + 2) * h * TmW)) =
          10 ^ 5 * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
            e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) +
            (e + 2) * h * TmW)) := by ring
      have hB100 : 100 * ((e + 2) * J * h * Q * W) ≤ 10 ^ 5 * ((e + 2) * J * h * Q * W) :=
        Nat.mul_le_mul_right _ (by decide)
      linarith only [hJmul, hJdist, hg, hB100]
    have hC := Nat.mul_le_mul (show Cs2 ≤ C0 by dsimp only [C0]; omega) hall
    have hdist : C0 * (10 ^ 5 * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) +
        (e + 2) * h * TmW) + (e + 2) * J * h * Q * W)) =
        10 ^ 5 * C0 * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) +
        (e + 2) * h * TmW) + (e + 2) * J * h * Q * W) := by ring
    exact le_trans hS2.2.1 (hdist ▸ hC)
  have hS2_s : (tmDyadicStage2 M).spaceOf (((cp, (e, t)), s1Out.1.1), (uBy, vBy)) ≤ 100 * C0 * BS := by
    have h1 : J * h * (ρ3 + Q + 1) * (100 * W) ≤ 100 * (h * ((ρ3 + 1) * J + Q * J + (Nat.sqrt L2 + 3) + 1) * W) := by
      have ha : J * h * (ρ3 + Q + 1) * (100 * W) = 100 * (h * ((ρ3 + 1) * J + Q * J) * W) := by ring
      have hsub : (ρ3 + 1) * J + Q * J ≤ (ρ3 + 1) * J + Q * J + (Nat.sqrt L2 + 3) + 1 := by
        generalize Nat.sqrt L2 + 3 = x; omega
      rw [ha]
      exact Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right W (Nat.mul_le_mul_left h hsub))
    have h2 : (s1Out.1.1.length + 1) * (100 * W) ≤ 100 * ((ρ1 + 1) * W) := by
      have := Nat.mul_le_mul_right (100 * W) (by omega : s1Out.1.1.length + 1 ≤ ρ1 + 1)
      linarith only [this]
    have h3 : (mulTimeBound M (2 * e + 2) + mulTimeBound M (2 * (100 * W))) * maxPushCount M.tm ≤
        2 * ((TmS1 + TmW) * maxPushCount M.tm) := by
      have := Nat.mul_le_mul_right (maxPushCount M.tm) (show mulTimeBound M (2 * e + 2) + mulTimeBound M (2 * (100 * W)) ≤ 2 * (TmS1 + TmW) by omega)
      linarith only [this]
    have hall : dyadicMaxLevelMulSpace M Q e B3 + J * h * (ρ3 + Q + 1) * (100 * W) +
        (s1Out.1.1.length + 1) * (100 * W) +
        (mulTimeBound M (2 * e + 2) + mulTimeBound M (2 * (100 * W))) * maxPushCount M.tm ≤ 100 * BS := by
      dsimp only [BS, h3NearBS, h, J, Q, B3, TmS1, TmW] at h1 h2 h3 ⊢; omega
    have hC := Nat.mul_le_mul (show Cs2 ≤ C0 by dsimp only [C0]; omega) hall
    have hdist : C0 * (100 * BS) = 100 * C0 * BS := by ring
    exact le_trans hS2.2.2.1 (hdist ▸ hC)
  exact ⟨hS2_t, hS2_s, hS2.2.2.2.1, hS2.2.2.2.2⟩

/-! ### Full Companion (`tmH3NearCompanion M`) & Single-Channel (`tmH3NearChannel M`) Bounds -/

set_option maxHeartbeats 1200000 in
private lemma tmH3NearCompanion_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L yI e L2 W ρ1 ρ3 : ℕ),
      H3DyadicSizeHyp cp X L yI e L2 W ρ1 ρ3 →
      let ω := omegaOfCp cp
      let s1In : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
      let s1Out := h3DyadicStage1Fn s1In
      let numBadTot := h3NearNumBad cp X L yI e L2
      (tmH3NearCompanion M).timeOf (s1In, s1Out) ≤ C * h3NearBT M cp X L yI e L2 W ρ1 ρ3 ∧
      (tmH3NearCompanion M).spaceOf (s1In, s1Out) ≤ C * h3NearBS M cp X L yI e L2 W ρ1 ρ3 ∧
      (listBitEnc natEnc (h3NearCompanionFn (s1In, s1Out))).length ≤
        16 * ((numBadTot + 2 * 2 ^ e + 1) * (cpB2 cp + 1) * W) := by
  obtain ⟨Cs12, hCs12_pos, hCs12⟩ := h3Dyadic_s12_bundle M
  obtain ⟨Cws, hCws⟩ := tmH3NearCompWStep_bounds M
  obtain ⟨Cb1, hCb1⟩ := isLinM_tmCpB1
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  obtain ⟨Csd, hCsd⟩ := tmSortDedupNat_bounds
  set C0 := Cs12 + Cws + Cb1 + Crng + Cfl + Csd + 100
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 14 * C0, fun cp X L yI e L2 W ρ1 ρ3 hH => ?_⟩
  dsimp only
  set ω := omegaOfCp cp
  set s1In : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
  set s1Out := h3DyadicStage1Fn s1In
  set q : H3NearCompIn := (s1In, s1Out)
  set h := 2 ^ e; set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set R4 := cpR4 cp; set J := cpJ cp; set B3 := cpB3 cp
  set numBadTot := h3NearNumBad cp X L yI e L2
  set BT := h3NearBT M cp X L yI e L2 W ρ1 ρ3
  set BS := h3NearBS M cp X L yI e L2 W ρ1 ρ3
  set D_T := C0 * BT; set D_S := C0 * BS
  have hh : 1 ≤ h := Nat.one_le_two_pow
  have hJ1 : 1 ≤ J := Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by have := hH.hW_base; omega
  have hW1_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW100]
  rcases cp_fields_enc_le cp W (by have := hH.hW_base; omega) with
    ⟨hW1L, hW2L, hQL, hB1L, hB2L, hR2L, hPf2L, hR4L, hPL, hSL, hBL, hB3L, hJL⟩
  have hB12 := hCs12 cp X L yI e L2 W ρ1 ρ3 hH
  dsimp only at hB12
  have hOmL : (fxComplexEnc ω).length ≤ W := hB12.2.2.1
  have hChC := hB12.2.2.2.1
  have hS1OutL : (dyadicS1OutEnc s1Out).length ≤ 10 ^ 4 * (h * (ρ3 + 1) * J * W) := hB12.2.2.2.2.2.2.1
  have hZW_b := hB12.2.2.2.2.2.2.2 true B1 le_rfl
  have hZU_b := hB12.2.2.2.2.2.2.2 false B1 le_rfl
  simp only [↓reduceIte, Bool.false_eq_true] at hZW_b hZU_b
  set ZW := dyadicStage2FastFn cp e B1 s1Out.1.1 s1Out.1.2.1 s1Out.1.2.2
  set ZU := dyadicStage2FastFn cp e B1 s1Out.1.1 s1Out.2.1 s1Out.2.2
  -- Key budget dominators
  have hS1_dom : h * (ρ3 + 1) * J * W ≤ BS := by
    have h0 : h * (ρ3 + 1) * J * W = h * ((ρ3 + 1) * J) * W := by ring
    rw [h0]; dsimp only [BS, h3NearBS, h, J]
    have h1 : 2 ^ e * ((ρ3 + 1) * cpJ cp) * W ≤
        2 ^ e * ((ρ3 + 1) * cpJ cp + cpQ cp * cpJ cp + (L2.sqrt + 3) + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left (2 ^ e) (by simp only [Nat.add_assoc]; exact Nat.le_add_right _ _))
    omega
  have hS1_domT : h * (ρ3 + 1) * J * W ≤ BT := by
    have h1 : h * (ρ3 + 1) * J * W ≤ J * (1 * (h * (ρ3 + 1) * W)) := by
      have : h * (ρ3 + 1) * J * W = J * (1 * (h * (ρ3 + 1) * W)) := by ring
      omega
    have h2 : J * (1 * (h * (ρ3 + 1) * W)) ≤ (B1 + 1) * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * mulTimeBound M (6000 * W))) +
        (e + 2) * h * mulTimeBound M (6000 * W)) + (e + 2) * J * h * Q * W) := by
      have ha : h * (ρ3 + 1) * W ≤ h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hb : 1 * (h * (ρ3 + 1) * W) ≤ (ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
          e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * mulTimeBound M (6000 * W))) :=
        Nat.mul_le_mul (Nat.succ_pos _) (by omega)
      have hc : J * (1 * (h * (ρ3 + 1) * W)) ≤
          J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
            e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * mulTimeBound M (6000 * W))) +
            (e + 2) * h * mulTimeBound M (6000 * W)) :=
        Nat.mul_le_mul_left J (le_trans hb (Nat.le_add_right _ _))
      exact le_trans (le_trans hc (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [BT, h3NearBT, h, W1, Q, B1, J, B3] at h1 h2 ⊢; omega
  have hHQJW_S : h * Q * J * W ≤ BS := by
    have h0 : h * Q * J * W = h * (Q * J) * W := by ring
    rw [h0]; dsimp only [BS, h3NearBS, h, Q, J]
    have hsub : cpQ cp * cpJ cp ≤ (ρ3 + 1) * cpJ cp + cpQ cp * cpJ cp + (L2.sqrt + 3) + 1 := by
      generalize (ρ3 + 1) * cpJ cp = x; generalize L2.sqrt + 3 = y; omega
    have h1 : 2 ^ e * (cpQ cp * cpJ cp) * W ≤
        2 ^ e * ((ρ3 + 1) * cpJ cp + cpQ cp * cpJ cp + (L2.sqrt + 3) + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left (2 ^ e) hsub)
    omega
  have hHQJW_T : h * Q * J * W ≤ BT := by
    have h1 : h * Q * J * W ≤ (B1 + 1) * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * mulTimeBound M (6000 * W))) +
        (e + 2) * h * mulTimeBound M (6000 * W)) + (e + 2) * J * h * Q * W) := by
      have ha : h * Q * J * W = 1 * (J * h * Q * W) := by ring
      have hb : (e + 2) * (J * h * Q * W) = (e + 2) * J * h * Q * W := by ring
      have hc : h * Q * J * W ≤ (e + 2) * J * h * Q * W := by
        rw [ha, ← hb]; exact Nat.mul_le_mul_right _ (by omega : 1 ≤ e + 2)
      exact le_trans (le_trans hc (Nat.le_add_left _ _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos B1))
    dsimp only [BT, h3NearBT, h, W1, Q, B1, J, B3] at h1 ⊢; omega
  have hNB_S : (numBadTot + h + 1) * (B2 + 1) * W ≤ BS := by dsimp only [BS, h3NearBS, numBadTot, h, B2]; omega
  have hNB_T : (numBadTot + h + 1) * (B2 + 1) * W ≤ BT := by
    have h1 : (numBadTot + h + 1) * (B2 + 1) * W ≤ (numBadTot + h + 1) * (B2 + 1) * W * (W + (Nat.log 2 (2 * B2 * numBadTot + 1) + 2)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [BT, h3NearBT, numBadTot, h, B2] at h1 ⊢; omega
  have hW_S : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh hH.hQ) hJ1)) hHQJW_S
  have hW_T : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh hH.hQ) hJ1)) hHQJW_T
  have hBS_pos : 1 ≤ BS := le_trans hW1_pos hW_S
  have hBT_pos : 1 ≤ BT := le_trans hW1_pos hW_T
  -- Encoding sizes of inputs & intermediates
  have hCpL : (convParamsEnc cp).length ≤ W := by have := hH.hW_base; omega
  have hLYL : (nat2Enc (L, yI)).length ≤ 4 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; have := hH.hL_W; have := hH.hyI_W; omega
  have hXLYL : (nat3Enc (X, (L, yI))).length ≤ 10 * W := by
    dsimp only [nat3Enc]; rw [pairBitEnc_length]; dsimp only; have := hH.hX_W; omega
  have hCpXLYL : (pairBitEnc convParamsEnc nat3Enc (cp, (X, (L, yI)))).length ≤ 15 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hL2OmL : (pairBitEnc natEnc fxComplexEnc (L2, ω)).length ≤ 4 * W := by
    rw [pairBitEnc_length]; dsimp only; have := hH.hL2_W; omega
  have hEL2OmL : (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc) (e, (L2, ω))).length ≤ 10 * W := by
    rw [pairBitEnc_length]; dsimp only; have := hH.he_W; omega
  have hS1InL : (dyadicS1InEnc s1In).length ≤ 45 * W := by
    dsimp only [dyadicS1InEnc, s1In]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (h3NearCompInEnc q).length ≤ 10 ^ 5 * (h * (ρ3 + 1) * J * W) := by
    dsimp only [h3NearCompInEnc, q]; rw [pairBitEnc_length]; dsimp only
    have h1 : W ≤ h * (ρ3 + 1) * J * W := Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1)
    omega
  have hOutLL : (pairBitEnc (listBitEnc natEnc) (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc))) s1Out.1).length ≤
      10 ^ 4 * (h * (ρ3 + 1) * J * W) := by
    have h0 := hS1OutL; dsimp only [dyadicS1OutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hUVUL : (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)) s1Out.2).length ≤
      10 ^ 4 * (h * (ρ3 + 1) * J * W) := by
    have h0 := hS1OutL; dsimp only [dyadicS1OutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hAlL : (listBitEnc natEnc s1Out.1.1).length ≤ 10 ^ 4 * (h * (ρ3 + 1) * J * W) := by
    have h0 := hOutLL; rw [pairBitEnc_length] at h0; omega
  have hUVWL : (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)) s1Out.1.2).length ≤
      10 ^ 4 * (h * (ρ3 + 1) * J * W) := by
    have h0 := hOutLL; rw [pairBitEnc_length] at h0; omega
  have hZWL : (listBitEnc fxListListEnc ZW).length ≤ 8000 * (h * Q * J * W) := by
    have h1 := dyadicStage2Out_enc_le hH.hQ hJ1 (by omega : 1 ≤ 100 * W) hZW_b.2.2.1 hZW_b.2.2.2
    have h2 : 80 * (h * Q * J * (100 * W)) = 8000 * (h * Q * J * W) := by ring
    exact h2 ▸ h1
  have hZUL : (listBitEnc fxListListEnc ZU).length ≤ 8000 * (h * Q * J * W) := by
    have h1 := dyadicStage2Out_enc_le hH.hQ hJ1 (by omega : 1 ≤ 100 * W) hZU_b.2.2.1 hZU_b.2.2.2
    have h2 : 80 * (h * Q * J * (100 * W)) = 8000 * (h * Q * J * W) := by ring
    exact h2 ▸ h1
  -- `2 * h` encoding & range
  have h2eL : (natEnc (2 ^ e)).length ≤ W := by have := hH.hW_base; omega
  have h2hL : (natEnc (2 * h)).length ≤ 2 * W := by
    have h1 : (natEnc (2 * h)).length = (natEnc (2 ^ (e + 1))).length := by rw [pow_succ, mul_comm]
    rw [h1, natEnc_length, Nat.size_pow]; rw [natEnc_length, Nat.size_pow] at h2eL; omega
  have hRngL : (listBitEnc natEnc (List.range (2 * h))).length ≤ 16 * (h * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc (2 * W) (List.range (2 * h))
      (fun w hw => le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp hw))) h2hL)
    rw [List.length_range] at h1
    have h2 : 2 * h * (2 * (2 * W) + 2) ≤ 2 * h * (8 * W) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * h * (8 * W) = 16 * (h * W) := by ring
    exact le_trans h1 (h3 ▸ h2)
  -- Per-`w` items & scanMap bounds (`tmListScanMap_const_bounds`)
  set wctx : H3CompWCtx := ((cp, (X, (L, yI))), (L2, ω))
  set items := (List.range (2 * h)).zip (ZW.zip ZU)
  have hItems_len : items.length = 2 * h := by
    dsimp only [items]; rw [List.length_zip, List.length_range, List.length_zip, hZW_b.2.2.1, hZU_b.2.2.1, min_self, min_self]
  have hWCtxL : (h3CompWCtxEnc wctx).length ≤ 40 * W := by
    dsimp only [h3CompWCtxEnc, wctx]; rw [pairBitEnc_length]; dsimp only; omega
  have hZZL : (listBitEnc (pairBitEnc fxListListEnc fxListListEnc) (ZW.zip ZU)).length ≤ 10 ^ 5 * (h * Q * J * W) := by
    have h1 := listBitEnc_zip_length_le fxListListEnc fxListListEnc ZW ZU; omega
  have hItemsL : (listBitEnc h3CompWItemEnc items).length ≤ 10 ^ 6 * (h * Q * J * W) := by
    have h1 := listBitEnc_zip_length_le natEnc (pairBitEnc fxListListEnc fxListListEnc) (List.range (2 * h)) (ZW.zip ZU)
    have hhw : h * W ≤ h * Q * J * W := by
      have : h * W = h * 1 * 1 * W := by ring
      rw [this]; exact Nat.mul_le_mul_right W (Nat.mul_le_mul (Nat.mul_le_mul_left h hH.hQ) hJ1)
    dsimp only [h3CompWItemEnc, items]; omega
  -- Apply `tmH3NearCompWStep_bounds` uniformly to every `item ∈ items`!
  have hItem_getD : ∀ w < 2 * h, items.getD w (0, ([], [])) = (w, (ZW.getD w [], ZU.getD w [])) := by
    intro w hw
    have hw_a : w < items.length := by rw [hItems_len]; exact hw
    have hw_zw : w < ZW.length := by rw [hZW_b.2.2.1]; exact hw
    have hw_zu : w < ZU.length := by rw [hZU_b.2.2.1]; exact hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_a, Option.getD_some]
    dsimp only [items]; rw [List.getElem_zip, List.getElem_range, List.getElem_zip]
    simp [List.getD_eq_getElem?_getD, hw_zw, hw_zu]
  have hStep_all : ∀ w < 2 * h,
      let item := (w, (ZW.getD w [], ZU.getD w []))
      let I_w := stage3Fn ((cp, ω), ZW.getD w [])
      let E_w := stage3Fn ((cp, ω), ZU.getD w [])
      let nb := (stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 w) I_w E_w).length
      (tmH3NearCompWStep M).timeOf (wctx, item) ≤
        C0 * (Q * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (6000 * W) + W) * (Nat.log 2 (Q + 1) + 4)) +
          Q * J * (B2 * (R4 + 1) + R4 + W) + (nb + 1) * (B2 + 1) * W ^ 2 + mulTimeBound M (6000 * W)) ∧
      (tmH3NearCompWStep M).spaceOf (wctx, item) ≤ C0 * BS ∧
      (h3NearCompWStepFn wctx item).length ≤ 2 * B2 * nb ∧
      (∀ f ∈ h3NearCompWStepFn wctx item, (natEnc f).length ≤ W) ∧
      (listBitEnc natEnc (h3NearCompWStepFn wctx item)).length ≤ 16 * ((nb + 1) * (B2 + 1) * W) := by
    intro w hw
    have hw_zw : w < ZW.length := by rw [hZW_b.2.2.1]; exact hw
    have hw_zu : w < ZU.length := by rw [hZU_b.2.2.1]; exact hw
    have hzw_mem : ZW.getD w [] ∈ ZW := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_zw, Option.getD_some]; exact List.getElem_mem hw_zw
    have hzu_mem : ZU.getD w [] ∈ ZU := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_zu, Option.getD_some]; exact List.getElem_mem hw_zu
    have hw_W : (natEnc w).length ≤ W := by
      have hlt : w < 2 ^ (e + 1) := by rw [pow_succ, mul_comm]; exact hw
      rw [natEnc_length]; have hsz : w.size ≤ e + 1 := Nat.size_le.mpr hlt
      rw [natEnc_length, Nat.size_pow] at h2eL; omega
    have hsum_2W : (natEnc (yI + w * L2)).length ≤ 2 * W := by
      have h1 : yI + w * L2 ≤ 2 * (yI + h * L2) := by
        have : w * L2 ≤ (2 * h) * L2 := Nat.mul_le_mul_right L2 (le_of_lt hw)
        linarith only [this]
      have h2 := natEnc_length_mono h1
      have h3 := natEnc_length_mul_le 2 (yI + h * L2)
      have h2l : (natEnc 2).length = 2 := by rw [natEnc_length]; rfl
      have hyh := hH.hyhL_W; dsimp only [h] at h2 h3 ⊢; omega
    have hMax_w : (natEnc (x0OfW yI L2 w + 2 * Q * W1 + J * (B2 * cpW3 cp) + (B2 + B2) * cpW3 cp)).length ≤ W := by
      have hx0_le : x0OfW yI L2 w ≤ (yI + 2 * h * L2) / 2 :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right L2 (le_of_lt hw)) yI)
      have hmono := natEnc_length_mono (show x0OfW yI L2 w + 2 * Q * W1 + J * (B2 * cpW3 cp) + (B2 + B2) * cpW3 cp ≤
        (yI + 2 * h * L2) / 2 + 2 * Q * W1 + J * (B2 * cpW3 cp) + (B2 + B2) * cpW3 cp by omega)
      exact le_trans hmono hH.hMaxPos_W
    have hstep := hCws cp X L yI L2 ω w W (ZW.getD w []) (ZU.getD w [])
      hH.hW1 hH.hQ hH.hB2 hH.hB3 (by have := hH.hW_base; omega) hOmL hH.hX_W hH.hL_W hH.hyI_W hH.hL2_W
      hw_W hsum_2W hH.hW3_W hH.hB2W3_W hH.hXhi_W hMax_w hChC
      (hZW_b.2.2.2 _ hzw_mem).1 (hZW_b.2.2.2 _ hzw_mem).2
      (hZU_b.2.2.2 _ hzu_mem).1 (hZU_b.2.2.2 _ hzu_mem).2
    dsimp only at hstep
    have hnb_le : (stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 w) (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))).length ≤ numBadTot := by
      have hmem : (stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 w) (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))).length ∈
          (List.range (2 * h)).map (fun w => (stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 w) (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))).length) :=
        List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩
      exact List.le_sum_of_mem hmem
    refine ⟨le_trans hstep.1 (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)), ?_, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2⟩
    refine le_trans hstep.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) ?_)
    have h1 : Q * J * W ≤ h * ((ρ3 + 1) * J + Q * J + (L2.sqrt + 3) + 1) * W := by
      have ha : 1 * (Q * J) ≤ h * (Q * J) := Nat.mul_le_mul_right (Q * J) hh
      have hsub : Q * J ≤ (ρ3 + 1) * J + Q * J + (L2.sqrt + 3) + 1 := by
        generalize (ρ3 + 1) * J = x; generalize L2.sqrt + 3 = y; omega
      have hb : h * (Q * J) ≤ h * ((ρ3 + 1) * J + Q * J + (L2.sqrt + 3) + 1) :=
        Nat.mul_le_mul_left h hsub
      exact Nat.mul_le_mul_right W (le_trans (by simpa using ha) hb)
    have h2 : ((stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 w) (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))).length + 1) * (B2 + 1) * W ≤
        (numBadTot + h + 1) * (B2 + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_right (B2 + 1) (by omega))
    have h3 : B2 ≤ J * B2 := Nat.le_mul_of_pos_left B2 hJ1
    dsimp only [BS, h3NearBS, h, W1, Q, J, B2, B3, R4, numBadTot] at h1 h2 h3 ⊢
    omega
  -- Aggregate over `items` (`2 * h` steps) via `tmListScanMap_sum_bounds`!
  set flagsList := items.map (h3NearCompWStepFn wctx)
  set raw := flagsList.flatten
  have hSum_nb_eq : (items.map fun it =>
      (stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 it.1)
        (stage3Fn ((cp, ω), it.2.1)) (stage3Fn ((cp, ω), it.2.2))).length).sum = numBadTot := by
    have hgen : ∀ (k : ℕ), k ≤ 2 * h →
        ((items.take k).map fun it =>
          (stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 it.1)
            (stage3Fn ((cp, ω), it.2.1)) (stage3Fn ((cp, ω), it.2.2))).length).sum =
        ((List.range k).map fun w =>
          (stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 w)
            (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))).length).sum := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < items.length := by rw [hItems_len]; omega
        rw [List.take_succ_eq_append_getElem hk', List.map_append, List.sum_append, ih (by omega),
          List.range_succ, List.map_append, List.sum_append]
        congr 1
        have hget : items[k]'hk' = items.getD k (0, ([], [])) := by simp [List.getD_eq_getElem?_getD, hk']
        rw [List.map_singleton, List.map_singleton, hget, hItem_getD k (by omega)]
    have hgen_all := hgen (2 * h) le_rfl
    have htake : items.take (2 * h) = items := List.take_of_length_le (by rw [hItems_len])
    rw [htake] at hgen_all
    exact hgen_all
  have hScan_raw_len : raw.length ≤ 2 * B2 * numBadTot := by
    dsimp only [raw, flagsList]
    rw [List.length_flatten, List.map_map]
    have hle : ∀ it ∈ items, (h3NearCompWStepFn wctx it).length ≤
        2 * B2 * (stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 it.1)
          (stage3Fn ((cp, ω), it.2.1)) (stage3Fn ((cp, ω), it.2.2))).length := by
      intro it hit; rcases List.mem_iff_getElem.mp hit with ⟨w, hw, rfl⟩
      have hw' : w < 2 * h := by rw [← hItems_len]; exact hw
      have hget : items[w]'hw = (w, (ZW.getD w [], ZU.getD w [])) := by
        rw [← hItem_getD w hw']; simp [List.getD_eq_getElem?_getD, hw]
      rw [hget]; exact (hStep_all w hw').2.2.1
    have hsum := list_sum_map_le items hle
    have hmul : (items.map fun it => 2 * B2 * (stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 it.1)
        (stage3Fn ((cp, ω), it.2.1)) (stage3Fn ((cp, ω), it.2.2))).length).sum =
        2 * B2 * numBadTot := by
      rw [← hSum_nb_eq]
      clear hsum hle; induction items with
      | nil => simp
      | cons a tl ih => simp [ih, Nat.mul_add]
    exact le_trans hsum (le_of_eq hmul)
  have hScan_raw_el : ∀ f ∈ raw, (natEnc f).length ≤ W := by
    intro f hf; rcases List.mem_flatten.mp hf with ⟨fl, hfl, hfm⟩
    rcases List.mem_map.mp hfl with ⟨it, hit, rfl⟩
    rcases List.mem_iff_getElem.mp hit with ⟨w, hw, rfl⟩
    have hw' : w < 2 * h := by rw [← hItems_len]; exact hw
    have hget : items[w]'hw = (w, (ZW.getD w [], ZU.getD w [])) := by
      rw [← hItem_getD w hw']; simp [List.getD_eq_getElem?_getD, hw]
    rw [hget] at hfm; exact (hStep_all w hw').2.2.2.1 f hfm
  have hFlagsListL : (listBitEnc (listBitEnc natEnc) flagsList).length ≤ 100 * ((numBadTot + h + 1) * (B2 + 1) * W) := by
    rw [listBitEnc_length]
    dsimp only [flagsList]; rw [List.map_map]
    have hle : ∀ it ∈ items, 2 * (listBitEnc natEnc (h3NearCompWStepFn wctx it)).length + 2 ≤
        34 * (((stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 it.1)
          (stage3Fn ((cp, ω), it.2.1)) (stage3Fn ((cp, ω), it.2.2))).length + 1) * (B2 + 1) * W) := by
      intro it hit; rcases List.mem_iff_getElem.mp hit with ⟨w, hw, rfl⟩
      have hw' : w < 2 * h := by rw [← hItems_len]; exact hw
      have hget : items[w]'hw = (w, (ZW.getD w [], ZU.getD w [])) := by
        rw [← hItem_getD w hw']; simp [List.getD_eq_getElem?_getD, hw]
      rw [hget]
      have h1 := (hStep_all w hw').2.2.2.2
      have hpos : 1 ≤ ((stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 w)
          (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))).length + 1) * (B2 + 1) * W :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hW1_pos
      linarith only [h1, hpos]
    have hsum := list_sum_map_le items hle
    have hmul : (items.map fun it => 34 * (((stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 it.1)
        (stage3Fn ((cp, ω), it.2.1)) (stage3Fn ((cp, ω), it.2.2))).length + 1) * (B2 + 1) * W)).sum =
        34 * ((numBadTot + 2 * h) * (B2 + 1) * W) := by
      rw [← hSum_nb_eq, ← hItems_len]
      clear hsum hle; induction items with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [ih]; ring
    have h2 : 34 * ((numBadTot + 2 * h) * (B2 + 1) * W) ≤ 100 * ((numBadTot + h + 1) * (B2 + 1) * W) := by
      have ha : numBadTot + 2 * h ≤ 2 * (numBadTot + h + 1) := by omega
      have hb := Nat.mul_le_mul_right W (Nat.mul_le_mul_right (B2 + 1) ha)
      have hc : 2 * (numBadTot + h + 1) * (B2 + 1) * W = 2 * ((numBadTot + h + 1) * (B2 + 1) * W) := by ring
      omega
    exact le_trans hsum (hmul ▸ h2)
  have hRawL : (listBitEnc natEnc raw).length ≤ 16 * ((numBadTot + 2 * h + 1) * (B2 + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W raw hScan_raw_el
    have h2 : raw.length * (2 * W + 2) ≤ (2 * B2 * numBadTot) * (4 * W) :=
      Nat.mul_le_mul hScan_raw_len (by omega)
    have h3 : (2 * B2 * numBadTot) * (4 * W) ≤ 16 * ((numBadTot + 2 * h + 1) * (B2 + 1) * W) := by
      have ha : B2 * numBadTot ≤ (numBadTot + 2 * h + 1) * (B2 + 1) := by
        have := Nat.mul_le_mul (by omega : numBadTot ≤ numBadTot + 2 * h + 1) (by omega : B2 ≤ B2 + 1)
        linarith only [this]
      have hb := Nat.mul_le_mul_right W ha
      have hc : (2 * B2 * numBadTot) * (4 * W) = 8 * (B2 * numBadTot * W) := by ring
      omega
    exact le_trans h1 (le_trans h2 h3)
  have hOutL : (listBitEnc natEnc (sortDedupNat raw)).length ≤ 16 * ((numBadTot + 2 * h + 1) * (B2 + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W (sortDedupNat raw)
      (fun f hf => hScan_raw_el f ((sortDedupNat_mem raw f).mp hf))
    have h2 := sortDedupNat_length_le raw
    have h3 : (sortDedupNat raw).length * (2 * W + 2) ≤ (2 * B2 * numBadTot) * (4 * W) :=
      Nat.mul_le_mul (le_trans h2 hScan_raw_len) (by omega)
    have h4 : (2 * B2 * numBadTot) * (4 * W) ≤ 16 * ((numBadTot + 2 * h + 1) * (B2 + 1) * W) := by
      have ha : B2 * numBadTot ≤ (numBadTot + 2 * h + 1) * (B2 + 1) := by
        have := Nat.mul_le_mul (by omega : numBadTot ≤ numBadTot + 2 * h + 1) (by omega : B2 ≤ B2 + 1)
        linarith only [this]
      have hb := Nat.mul_le_mul_right W ha
      have hc : (2 * B2 * numBadTot) * (4 * W) = 8 * (B2 * numBadTot * W) := by ring
      omega
    exact le_trans h1 (le_trans h3 h4)
  -- ScanMap time & space
  have hScan := tmListScanMap_sum_bounds h3CompWCtxEnc h3CompWItemEnc (listBitEnc natEnc)
    h3NearCompWStepFn (tmH3NearCompWStep M) wctx items
    (40 * W) (10 ^ 6 * (h * Q * J * W)) (100 * ((numBadTot + h + 1) * (B2 + 1) * W)) (C0 * BS)
    hWCtxL hItemsL (by rw [listScanMap_constState_eq (g := h3NearCompWStepFn)]; exact hFlagsListL)
    (fun it hit => by
      rcases List.mem_iff_getElem.mp hit with ⟨w, hw, rfl⟩
      have hw' : w < 2 * h := by rw [← hItems_len]; exact hw
      have hget : items[w]'hw = (w, (ZW.getD w [], ZU.getD w [])) := by
        rw [← hItem_getD w hw']; simp [List.getD_eq_getElem?_getD, hw]
      rw [hget]; exact (hStep_all w hw').2.1)
  have hScan_stepSum : (items.map fun it => (tmH3NearCompWStep M).timeOf (wctx, it)).sum ≤ 4 * (C0 * BT) := by
    have hle : ∀ it ∈ items, (tmH3NearCompWStep M).timeOf (wctx, it) ≤
        C0 * (Q * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (6000 * W) + W) * (Nat.log 2 (Q + 1) + 4)) +
          Q * J * (B2 * (R4 + 1) + R4 + W) +
          ((stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 it.1)
            (stage3Fn ((cp, ω), it.2.1)) (stage3Fn ((cp, ω), it.2.2))).length + 1) * (B2 + 1) * W ^ 2 +
          mulTimeBound M (6000 * W)) := by
      intro it hit; rcases List.mem_iff_getElem.mp hit with ⟨w, hw, rfl⟩
      have hw' : w < 2 * h := by rw [← hItems_len]; exact hw
      have hget : items[w]'hw = (w, (ZW.getD w [], ZU.getD w [])) := by
        rw [← hItem_getD w hw']; simp [List.getD_eq_getElem?_getD, hw]
      rw [hget]; exact (hStep_all w hw').1
    have hsum := list_sum_map_le items hle
    set A0 := Q * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (6000 * W) + W) * (Nat.log 2 (Q + 1) + 4)) +
      Q * J * (B2 * (R4 + 1) + R4 + W) + mulTimeBound M (6000 * W)
    have hmul : (items.map fun it => C0 * (Q * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (6000 * W) + W) * (Nat.log 2 (Q + 1) + 4)) +
        Q * J * (B2 * (R4 + 1) + R4 + W) +
        ((stage4BadBases W1 Q B2 R4 J (x0OfW yI L2 it.1)
          (stage3Fn ((cp, ω), it.2.1)) (stage3Fn ((cp, ω), it.2.2))).length + 1) * (B2 + 1) * W ^ 2 +
        mulTimeBound M (6000 * W))).sum =
        C0 * ((2 * h) * A0 + (numBadTot + 2 * h) * (B2 + 1) * W ^ 2) := by
      rw [← hSum_nb_eq, ← hItems_len]
      clear hsum hle; induction items with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [ih]; dsimp only [A0]; ring
    have hA_le : (2 * h) * A0 + (numBadTot + 2 * h) * (B2 + 1) * W ^ 2 ≤ 4 * BT := by
      have h1 : h * (Q * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (6000 * W) + W) * (Nat.log 2 (Q + 1) + 4))) ≤
          (B1 + 1) * h * Q * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (6000 * W) + W) * (Nat.log 2 (Q + 1) + 4)) := by
        have : h * (Q * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (6000 * W) + W) * (Nat.log 2 (Q + 1) + 4))) =
            1 * h * Q * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (6000 * W) + W) * (Nat.log 2 (Q + 1) + 4)) := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
      have h2 : (numBadTot + 2 * h) * (B2 + 1) * W ^ 2 ≤
          2 * ((numBadTot + h + 1) * (B2 + 1) * W * (W + (Nat.log 2 (2 * B2 * numBadTot + 1) + 2))) := by
        have ha : numBadTot + 2 * h ≤ 2 * (numBadTot + h + 1) := by omega
        have hb : (numBadTot + 2 * h) * (B2 + 1) * W ^ 2 ≤ 2 * ((numBadTot + h + 1) * (B2 + 1) * W * W) := by
          have := Nat.mul_le_mul_right (W ^ 2) (Nat.mul_le_mul_right (B2 + 1) ha); linarith only [this]
        have hc : (numBadTot + h + 1) * (B2 + 1) * W * W ≤
            (numBadTot + h + 1) * (B2 + 1) * W * (W + (Nat.log 2 (2 * B2 * numBadTot + 1) + 2)) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        linarith only [hb, hc]
      have hdist : (2 * h) * A0 = 2 * (h * (Q * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (6000 * W) + W) * (Nat.log 2 (Q + 1) + 4)))) +
          2 * (h * (Q * J * (B2 * (R4 + 1) + R4 + W) + mulTimeBound M (6000 * W))) := by
        dsimp only [A0]; ring
      dsimp only [BT, h3NearBT, h, Q, J, B1, B2, B3, R4, numBadTot] at hdist h1 h2 ⊢; omega
    have h4 := Nat.mul_le_mul_left C0 hA_le
    have h5 : C0 * (4 * BT) = 4 * (C0 * BT) := by ring
    exact le_trans hsum (hmul ▸ h5 ▸ h4)
  -- `tmSortDedupNat_bounds` on `raw`:
  have hSd := hCsd raw W hW1_pos hScan_raw_el
  have hSd_t : tmSortDedupNat.timeOf raw ≤ 4 * (C0 * BT) := by
    have hlog : Nat.log 2 (raw.length + 1) + 2 ≤ Nat.log 2 (2 * B2 * numBadTot + 1) + 2 := by
      have := Nat.log_mono_right (b := 2) (by omega : raw.length + 1 ≤ 2 * B2 * numBadTot + 1); omega
    have hlen : raw.length + 1 ≤ 2 * ((numBadTot + h + 1) * (B2 + 1)) := by
      have ha : B2 * numBadTot + 1 ≤ (numBadTot + h + 1) * (B2 + 1) := by
        have hmul := Nat.mul_le_mul (by omega : numBadTot ≤ numBadTot + h) (by omega : B2 ≤ B2 + 1)
        have hdist : (numBadTot + h + 1) * (B2 + 1) = (numBadTot + h) * (B2 + 1) + (B2 + 1) := by ring
        rw [mul_comm B2 numBadTot]; omega
      linarith only [hScan_raw_len, ha]
    have h1 : (raw.length + 1) * W * (Nat.log 2 (raw.length + 1) + 2) ≤
        2 * ((numBadTot + h + 1) * (B2 + 1) * W * (W + (Nat.log 2 (2 * B2 * numBadTot + 1) + 2))) := by
      have ha : W * (Nat.log 2 (raw.length + 1) + 2) ≤ W * (W + (Nat.log 2 (2 * B2 * numBadTot + 1) + 2)) :=
        Nat.mul_le_mul_left W (by omega)
      have hb := Nat.mul_le_mul hlen ha
      have hrew : (raw.length + 1) * (W * (Nat.log 2 (raw.length + 1) + 2)) = (raw.length + 1) * W * (Nat.log 2 (raw.length + 1) + 2) := by ring
      have hrew2 : 2 * ((numBadTot + h + 1) * (B2 + 1)) * (W * (W + (Nat.log 2 (2 * B2 * numBadTot + 1) + 2))) =
          2 * ((numBadTot + h + 1) * (B2 + 1) * W * (W + (Nat.log 2 (2 * B2 * numBadTot + 1) + 2))) := by ring
      omega
    have h2 : (raw.length + 1) * W * (Nat.log 2 (raw.length + 1) + 2) ≤ 4 * BT := by
      dsimp only [BT, h3NearBT, numBadTot, h, B2] at h1 ⊢; omega
    have h3 := Nat.mul_le_mul (show Csd ≤ C0 by dsimp only [C0]; omega) h2
    have h4 : C0 * (4 * BT) = 4 * (C0 * BT) := by ring
    exact le_trans hSd.1 (h4 ▸ h3)
  have hSd_s : tmSortDedupNat.spaceOf raw ≤ 4 * (C0 * BS) := by
    have hlen : raw.length + 1 ≤ 2 * ((numBadTot + h + 1) * (B2 + 1)) := by
      have ha : B2 * numBadTot + 1 ≤ (numBadTot + h + 1) * (B2 + 1) := by
        have hmul := Nat.mul_le_mul (by omega : numBadTot ≤ numBadTot + h) (by omega : B2 ≤ B2 + 1)
        have hdist : (numBadTot + h + 1) * (B2 + 1) = (numBadTot + h) * (B2 + 1) + (B2 + 1) := by ring
        rw [mul_comm B2 numBadTot]; omega
      linarith only [hScan_raw_len, ha]
    have h1 : (raw.length + 1) * W ≤ 2 * BS := by
      have hm := Nat.mul_le_mul_right W hlen
      have hrew : 2 * ((numBadTot + h + 1) * (B2 + 1)) * W = 2 * ((numBadTot + h + 1) * (B2 + 1) * W) := by ring
      dsimp only [BS, h3NearBS, numBadTot, h, B2] at hm hrew ⊢; omega
    have h2 := Nat.mul_le_mul (show Csd ≤ C0 by dsimp only [C0]; omega) h1
    have h3 : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
    exact le_trans hSd.2.1 (by omega)
  -- Compose `tmH3NearCompanion` cleanly!
  have hS1_DT : h * (ρ3 + 1) * J * W ≤ D_T := le_trans hS1_domT (Nat.le_mul_of_pos_left BT h1_C0)
  have hS1_DS : h * (ρ3 + 1) * J * W ≤ D_S := le_trans hS1_dom (Nat.le_mul_of_pos_left BS h1_C0)
  have hHQJW_DT : h * Q * J * W ≤ D_T := le_trans hHQJW_T (Nat.le_mul_of_pos_left BT h1_C0)
  have hHQJW_DS : h * Q * J * W ≤ D_S := le_trans hHQJW_S (Nat.le_mul_of_pos_left BS h1_C0)
  have hNB_DT : (numBadTot + h + 1) * (B2 + 1) * W ≤ D_T := le_trans hNB_T (Nat.le_mul_of_pos_left BT h1_C0)
  have hNB_DS : (numBadTot + h + 1) * (B2 + 1) * W ≤ D_S := le_trans hNB_S (Nat.le_mul_of_pos_left BS h1_C0)
  have hW_DT : W ≤ D_T := le_trans hW_T (Nat.le_mul_of_pos_left BT h1_C0)
  have hW_DS : W ≤ D_S := le_trans hW_S (Nat.le_mul_of_pos_left BS h1_C0)
  have hHW_HQJW : h * W ≤ h * Q * J * W := by
    have : h * W = h * 1 * 1 * W := by ring
    rw [this]; exact Nat.mul_le_mul_right W (Nat.mul_le_mul (Nat.mul_le_mul_left h hH.hQ) hJ1)
  have hNB2_le : (numBadTot + 2 * h + 1) * (B2 + 1) * W ≤ 2 * ((numBadTot + h + 1) * (B2 + 1) * W) := by
    have := Nat.mul_le_mul_right W (Nat.mul_le_mul_right (B2 + 1) (by omega : numBadTot + 2 * h + 1 ≤ 2 * (numBadTot + h + 1)))
    linarith only [this]
  -- Stage 2 time/space in `D_T`/`D_S`:
  have hZW_t : (tmDyadicStage2 M).timeOf (((cp, (e, B1)), s1Out.1.1), s1Out.1.2) ≤ 10 ^ 5 * D_T := by
    have h1 : J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * mulTimeBound M (6000 * W))) +
        (e + 2) * h * mulTimeBound M (6000 * W)) + (e + 2) * J * h * Q * W ≤ BT := by
      have ha := Nat.le_mul_of_pos_left (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * mulTimeBound M (6000 * W))) +
        (e + 2) * h * mulTimeBound M (6000 * W)) + (e + 2) * J * h * Q * W) (by omega : 0 < B1 + 1)
      dsimp only [BT, h3NearBT, h, W1, Q, B1, J, B3] at ha ⊢; omega
    have h2 : 10 ^ 5 * Cs12 * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * mulTimeBound M (6000 * W))) +
        (e + 2) * h * mulTimeBound M (6000 * W)) + (e + 2) * J * h * Q * W) ≤ 10 ^ 5 * D_T := by
      have hm := Nat.mul_le_mul (show Cs12 ≤ C0 by dsimp only [C0]; omega) h1
      dsimp only [D_T]; linarith only [Nat.mul_le_mul_left (10 ^ 5) hm]
    exact le_trans hZW_b.1 h2
  have hZU_t : (tmDyadicStage2 M).timeOf (((cp, (e, B1)), s1Out.1.1), s1Out.2) ≤ 10 ^ 5 * D_T := by
    have h1 : J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * mulTimeBound M (6000 * W))) +
        (e + 2) * h * mulTimeBound M (6000 * W)) + (e + 2) * J * h * Q * W ≤ BT := by
      have ha := Nat.le_mul_of_pos_left (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * mulTimeBound M (6000 * W))) +
        (e + 2) * h * mulTimeBound M (6000 * W)) + (e + 2) * J * h * Q * W) (by omega : 0 < B1 + 1)
      dsimp only [BT, h3NearBT, h, W1, Q, B1, J, B3] at ha ⊢; omega
    have h2 : 10 ^ 5 * Cs12 * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * mulTimeBound M (6000 * W))) +
        (e + 2) * h * mulTimeBound M (6000 * W)) + (e + 2) * J * h * Q * W) ≤ 10 ^ 5 * D_T := by
      have hm := Nat.mul_le_mul (show Cs12 ≤ C0 by dsimp only [C0]; omega) h1
      dsimp only [D_T]; linarith only [Nat.mul_le_mul_left (10 ^ 5) hm]
    exact le_trans hZU_b.1 h2
  have hZW_s : (tmDyadicStage2 M).spaceOf (((cp, (e, B1)), s1Out.1.1), s1Out.1.2) ≤ 100 * D_S := by
    have hm := Nat.mul_le_mul_right BS (show 100 * Cs12 ≤ 100 * C0 by dsimp only [C0]; omega)
    dsimp only [D_S]; linarith only [hZW_b.2.1, hm]
  have hZU_s : (tmDyadicStage2 M).spaceOf (((cp, (e, B1)), s1Out.1.1), s1Out.2) ≤ 100 * D_S := by
    have hm := Nat.mul_le_mul_right BS (show 100 * Cs12 ≤ 100 * C0 by dsimp only [C0]; omega)
    dsimp only [D_S]; linarith only [hZU_b.2.1, hm]
  -- Wire every `let` of `tmH3NearCompanion` with explicit sharing!
  let mIn := h3Cmp_mIn
  let mOut := h3Cmp_mOut
  let mCpXLY := h3Cmp_mCpXLY
  let mEL2Om := h3Cmp_mEL2Om
  let mCp := h3Cmp_mCp
  let mE := h3Cmp_mE
  let mL2Om := h3Cmp_mL2Om
  let mB1 := h3Cmp_mB1
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  let mOutL := h3Cmp_mOutL
  let mAl := h3Cmp_mAl
  let mUVW := h3Cmp_mUVW
  let mUVU := h3Cmp_mUVU
  let mHdr := h3Cmp_mHdr
  let mZW := h3Cmp_mZW M
  let mZU := h3Cmp_mZU M
  let mOne := h3Cmp_mOne
  let mEp1 := h3Cmp_mEp1
  let m2H := h3Cmp_m2H
  let mRng := h3Cmp_mRng
  let mZZ := h3Cmp_mZZ M
  let mItems := h3Cmp_mItems M
  let mWCtx := h3Cmp_mWCtx
  let mFlags := h3Cmp_mFlags M
  let mFlat := h3Cmp_mFlat M
  have hmIn := tm_fst_ts dyadicS1InEnc dyadicS1OutEnc q hS1InL hS1OutL
  have hmIn_t : mIn.timeOf q ≤ 10 ^ 5 * D_T := by dsimp only [mIn, h3Cmp_mIn]; linarith only [hmIn.1, hS1_DT, hW_DT, hW1_pos]
  have hmIn_s : mIn.spaceOf q ≤ 10 ^ 5 * D_S := by dsimp only [mIn, h3Cmp_mIn]; linarith only [hmIn.2, hS1_DS, hW_DS, hW1_pos]
  have hmOut := tm_snd_ts dyadicS1InEnc dyadicS1OutEnc q hS1InL hS1OutL
  have hmOut_t : mOut.timeOf q ≤ 10 ^ 5 * D_T := by dsimp only [mOut, h3Cmp_mOut]; linarith only [hmOut.1, hS1_DT, hW_DT, hW1_pos]
  have hmOut_s : mOut.spaceOf q ≤ 10 ^ 5 * D_S := by dsimp only [mOut, h3Cmp_mOut]; linarith only [hmOut.2, hS1_DS, hW_DS, hW1_pos]
  have hmCpXLY := tm_comp_ts mIn (TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc))) q
    hmIn_t hmIn_s (tm_fst_ts _ _ s1In hCpXLYL hEL2OmL).1 (tm_fst_ts _ _ s1In hCpXLYL hEL2OmL).2 hInL hS1InL hCpXLYL
  have hmCpXLY_t : mCpXLY.timeOf q ≤ 10 ^ 6 * D_T := by dsimp only [mCpXLY, h3Cmp_mCpXLY]; linarith only [hmCpXLY.1, hS1_DT, hW_DT, hW1_pos]
  have hmCpXLY_s : mCpXLY.spaceOf q ≤ 10 ^ 6 * D_S := by dsimp only [mCpXLY, h3Cmp_mCpXLY]; linarith only [hmCpXLY.2, hS1_DS, hW_DS, hW1_pos]
  have hmEL2Om := tm_comp_ts mIn (TM2Spec.snd (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc))) q
    hmIn_t hmIn_s (tm_snd_ts _ _ s1In hCpXLYL hEL2OmL).1 (tm_snd_ts _ _ s1In hCpXLYL hEL2OmL).2 hInL hS1InL hEL2OmL
  have hmEL2Om_t : mEL2Om.timeOf q ≤ 10 ^ 6 * D_T := by dsimp only [mEL2Om, h3Cmp_mEL2Om]; linarith only [hmEL2Om.1, hS1_DT, hW_DT, hW1_pos]
  have hmEL2Om_s : mEL2Om.spaceOf q ≤ 10 ^ 6 * D_S := by dsimp only [mEL2Om, h3Cmp_mEL2Om]; linarith only [hmEL2Om.2, hS1_DS, hW_DS, hW1_pos]
  have hmCp := tm_comp_ts mCpXLY (TM2Spec.fst convParamsEnc nat3Enc) q
    hmCpXLY_t hmCpXLY_s (tm_fst_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).1 (tm_fst_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).2 hInL hCpXLYL hCpL
  have hmCp_t : mCp.timeOf q ≤ 3 * 10 ^ 6 * D_T := by dsimp only [mCp, h3Cmp_mCp]; linarith only [hmCp.1, hS1_DT, hW_DT, hW1_pos]
  have hmCp_s : mCp.spaceOf q ≤ 3 * 10 ^ 6 * D_S := by dsimp only [mCp, h3Cmp_mCp]; linarith only [hmCp.2, hS1_DS, hW_DS, hW1_pos]
  have hmE := tm_comp_ts mEL2Om (TM2Spec.fst natEnc (pairBitEnc natEnc fxComplexEnc)) q
    hmEL2Om_t hmEL2Om_s (tm_fst_ts _ _ (e, (L2, ω)) hH.he_W hL2OmL).1 (tm_fst_ts _ _ (e, (L2, ω)) hH.he_W hL2OmL).2 hInL hEL2OmL hH.he_W
  have hmE_t : mE.timeOf q ≤ 3 * 10 ^ 6 * D_T := by dsimp only [mE, h3Cmp_mE]; linarith only [hmE.1, hS1_DT, hW_DT, hW1_pos]
  have hmE_s : mE.spaceOf q ≤ 3 * 10 ^ 6 * D_S := by dsimp only [mE, h3Cmp_mE]; linarith only [hmE.2, hS1_DS, hW_DS, hW1_pos]
  have hmL2Om := tm_comp_ts mEL2Om (TM2Spec.snd natEnc (pairBitEnc natEnc fxComplexEnc)) q
    hmEL2Om_t hmEL2Om_s (tm_snd_ts _ _ (e, (L2, ω)) hH.he_W hL2OmL).1 (tm_snd_ts _ _ (e, (L2, ω)) hH.he_W hL2OmL).2 hInL hEL2OmL hL2OmL
  have hmL2Om_t : mL2Om.timeOf q ≤ 3 * 10 ^ 6 * D_T := by dsimp only [mL2Om, h3Cmp_mL2Om]; linarith only [hmL2Om.1, hS1_DT, hW_DT, hW1_pos]
  have hmL2Om_s : mL2Om.spaceOf q ≤ 3 * 10 ^ 6 * D_S := by dsimp only [mL2Om, h3Cmp_mL2Om]; linarith only [hmL2Om.2, hS1_DS, hW_DS, hW1_pos]
  have hb1_b := hCb1 cp trivial; dsimp only at hb1_b
  have hb1_t : tmCpB1.timeOf cp ≤ 2 * D_T := by
    have := Nat.mul_le_mul (show Cb1 ≤ C0 by dsimp only [C0]; omega) (show (convParamsEnc cp).length + 1 ≤ 2 * BT by omega)
    dsimp only [D_T]; linarith only [hb1_b.1, this]
  have hb1_s : tmCpB1.spaceOf cp ≤ 2 * D_S := by
    have := Nat.mul_le_mul (show Cb1 ≤ C0 by dsimp only [C0]; omega) (show (convParamsEnc cp).length + 1 ≤ 2 * BS by omega)
    dsimp only [D_S]; linarith only [hb1_b.2.1, this]
  have hmB1 := tm_comp_ts mCp tmCpB1 q hmCp_t hmCp_s hb1_t hb1_s hInL hCpL hB1L
  have hmB1_t : mB1.timeOf q ≤ 10 ^ 7 * D_T := by dsimp only [mB1, h3Cmp_mB1]; linarith only [hmB1.1, hS1_DT, hW_DT, hW1_pos]
  have hmB1_s : mB1.spaceOf q ≤ 10 ^ 7 * D_S := by dsimp only [mB1, h3Cmp_mB1]; linarith only [hmB1.2, hS1_DS, hW_DS, hW1_pos]
  have hmOutL := tm_comp_ts mOut (TM2Spec.fst (pairBitEnc (listBitEnc natEnc) (pairBitEnc eBN eBN)) (pairBitEnc eBN eBN)) q
    hmOut_t hmOut_s (tm_fst_ts _ _ s1Out hOutLL hUVUL).1 (tm_fst_ts _ _ s1Out hOutLL hUVUL).2 hInL hS1OutL hOutLL
  have hmOutL_t : mOutL.timeOf q ≤ 10 ^ 6 * D_T := by dsimp only [mOutL, h3Cmp_mOutL]; linarith only [hmOutL.1, hS1_DT, hW_DT, hW1_pos]
  have hmOutL_s : mOutL.spaceOf q ≤ 10 ^ 6 * D_S := by dsimp only [mOutL, h3Cmp_mOutL]; linarith only [hmOutL.2, hS1_DS, hW_DS, hW1_pos]
  have hmAl := tm_comp_ts mOutL (TM2Spec.fst (listBitEnc natEnc) (pairBitEnc eBN eBN)) q
    hmOutL_t hmOutL_s (tm_fst_ts _ _ s1Out.1 hAlL hUVWL).1 (tm_fst_ts _ _ s1Out.1 hAlL hUVWL).2 hInL hOutLL hAlL
  have hmAl_t : mAl.timeOf q ≤ 4 * 10 ^ 6 * D_T := by dsimp only [mAl, h3Cmp_mAl]; linarith only [hmAl.1, hS1_DT, hW_DT, hW1_pos]
  have hmAl_s : mAl.spaceOf q ≤ 4 * 10 ^ 6 * D_S := by dsimp only [mAl, h3Cmp_mAl]; linarith only [hmAl.2, hS1_DS, hW_DS, hW1_pos]
  have hmUVW := tm_comp_ts mOutL (TM2Spec.snd (listBitEnc natEnc) (pairBitEnc eBN eBN)) q
    hmOutL_t hmOutL_s (tm_snd_ts _ _ s1Out.1 hAlL hUVWL).1 (tm_snd_ts _ _ s1Out.1 hAlL hUVWL).2 hInL hOutLL hUVWL
  have hmUVW_t : mUVW.timeOf q ≤ 4 * 10 ^ 6 * D_T := by dsimp only [mUVW, h3Cmp_mUVW]; linarith only [hmUVW.1, hS1_DT, hW_DT, hW1_pos]
  have hmUVW_s : mUVW.spaceOf q ≤ 4 * 10 ^ 6 * D_S := by dsimp only [mUVW, h3Cmp_mUVW]; linarith only [hmUVW.2, hS1_DS, hW_DS, hW1_pos]
  have hmUVU := tm_comp_ts mOut (TM2Spec.snd (pairBitEnc (listBitEnc natEnc) (pairBitEnc eBN eBN)) (pairBitEnc eBN eBN)) q
    hmOut_t hmOut_s (tm_snd_ts _ _ s1Out hOutLL hUVUL).1 (tm_snd_ts _ _ s1Out hOutLL hUVUL).2 hInL hS1OutL hUVUL
  have hmUVU_t : mUVU.timeOf q ≤ 10 ^ 6 * D_T := by dsimp only [mUVU, h3Cmp_mUVU]; linarith only [hmUVU.1, hS1_DT, hW_DT, hW1_pos]
  have hmUVU_s : mUVU.spaceOf q ≤ 10 ^ 6 * D_S := by dsimp only [mUVU, h3Cmp_mUVU]; linarith only [hmUVU.2, hS1_DS, hW_DS, hW1_pos]
  have hmEB1 := tm_pair_ts mE mB1 q hmE_t hmE_s hmB1_t hmB1_s hInL hH.he_W hB1L
  have hmEB1_t : (TM2Spec.pair mE mB1).timeOf q ≤ 4 * 10 ^ 7 * D_T := by linarith only [hmEB1.1, hS1_DT, hW_DT, hW1_pos]
  have hmEB1_s : (TM2Spec.pair mE mB1).spaceOf q ≤ 4 * 10 ^ 7 * D_S := by linarith only [hmEB1.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmCpEB1 := tm_pair_ts mCp (TM2Spec.pair mE mB1) q hmCp_t hmCp_s hmEB1_t hmEB1_s hInL hCpL hmEB1.2.2
  have hmCpEB1_t : (TM2Spec.pair mCp (TM2Spec.pair mE mB1)).timeOf q ≤ 10 ^ 8 * D_T := by linarith only [hmCpEB1.1, hS1_DT, hW_DT, hW1_pos]
  have hmCpEB1_s : (TM2Spec.pair mCp (TM2Spec.pair mE mB1)).spaceOf q ≤ 10 ^ 8 * D_S := by linarith only [hmCpEB1.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmHdr := tm_pair_ts (TM2Spec.pair mCp (TM2Spec.pair mE mB1)) mAl q hmCpEB1_t hmCpEB1_s hmAl_t hmAl_s hInL hmCpEB1.2.2 hAlL
  have hmHdr_t : mHdr.timeOf q ≤ 3 * 10 ^ 8 * D_T := by dsimp only [mHdr, h3Cmp_mHdr]; linarith only [hmHdr.1, hS1_DT, hW_DT, hW1_pos]
  have hmHdr_s : mHdr.spaceOf q ≤ 3 * 10 ^ 8 * D_S := by dsimp only [mHdr, h3Cmp_mHdr]; linarith only [hmHdr.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmZWIn := tm_pair_ts mHdr mUVW q hmHdr_t hmHdr_s hmUVW_t hmUVW_s hInL hmHdr.2.2 hUVWL
  have hmZWIn_t : (TM2Spec.pair mHdr mUVW).timeOf q ≤ 8 * 10 ^ 8 * D_T := by linarith only [hmZWIn.1, hS1_DT, hW_DT, hW1_pos]
  have hmZWIn_s : (TM2Spec.pair mHdr mUVW).spaceOf q ≤ 8 * 10 ^ 8 * D_S := by linarith only [hmZWIn.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmZW := tm_comp_ts (TM2Spec.pair mHdr mUVW) (tmDyadicStage2 M) q hmZWIn_t hmZWIn_s hZW_t hZW_s hInL hmZWIn.2.2 hZWL
  have hmZW_t : mZW.timeOf q ≤ 2 * 10 ^ 9 * D_T := by dsimp only [mZW, h3Cmp_mZW]; linarith only [hmZW.1, hS1_DT, hHQJW_DT, hW_DT, hW1_pos]
  have hmZW_s : mZW.spaceOf q ≤ 2 * 10 ^ 9 * D_S := by dsimp only [mZW, h3Cmp_mZW]; linarith only [hmZW.2, hS1_DS, hHQJW_DS, hW_DS, hW1_pos]
  have hmZUIn := tm_pair_ts mHdr mUVU q hmHdr_t hmHdr_s hmUVU_t hmUVU_s hInL hmHdr.2.2 hUVUL
  have hmZUIn_t : (TM2Spec.pair mHdr mUVU).timeOf q ≤ 8 * 10 ^ 8 * D_T := by linarith only [hmZUIn.1, hS1_DT, hW_DT, hW1_pos]
  have hmZUIn_s : (TM2Spec.pair mHdr mUVU).spaceOf q ≤ 8 * 10 ^ 8 * D_S := by linarith only [hmZUIn.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmZU := tm_comp_ts (TM2Spec.pair mHdr mUVU) (tmDyadicStage2 M) q hmZUIn_t hmZUIn_s hZU_t hZU_s hInL hmZUIn.2.2 hZUL
  have hmZU_t : mZU.timeOf q ≤ 2 * 10 ^ 9 * D_T := by dsimp only [mZU, h3Cmp_mZU]; linarith only [hmZU.1, hS1_DT, hHQJW_DT, hW_DT, hW1_pos]
  have hmZU_s : mZU.spaceOf q ≤ 2 * 10 ^ 9 * D_S := by dsimp only [mZU, h3Cmp_mZU]; linarith only [hmZU.2, hS1_DS, hHQJW_DS, hW_DS, hW1_pos]
  have h1L : (natEnc 1).length ≤ W := by rw [natEnc_length]; have : (1 : ℕ).size = 1 := rfl; rw [this]; omega
  have hmOne := tm_const_ts h3NearCompInEnc natEnc 1 q hInL h1L
  have hmOne_t : mOne.timeOf q ≤ 10 ^ 6 * D_T := by dsimp only [mOne, h3Cmp_mOne]; linarith only [hmOne.1, hS1_DT, hW_DT, hW1_pos]
  have hmOne_s : mOne.spaceOf q ≤ 10 ^ 6 * D_S := by dsimp only [mOne, h3Cmp_mOne]; linarith only [hmOne.2, hS1_DS, hW_DS, hW1_pos]
  have hmEp1In := tm_pair_ts mE mOne q hmE_t hmE_s hmOne_t hmOne_s hInL hH.he_W h1L
  have hmEp1In_t : (TM2Spec.pair mE mOne).timeOf q ≤ 2 * 10 ^ 7 * D_T := by linarith only [hmEp1In.1, hS1_DT, hW_DT, hW1_pos]
  have hmEp1In_s : (TM2Spec.pair mE mOne).spaceOf q ≤ 2 * 10 ^ 7 * D_S := by linarith only [hmEp1In.2.1, hS1_DS, hW_DS, hW1_pos]
  have hEp1L : (natEnc (e + 1)).length ≤ 2 * W := by have := natEnc_length_add_le e 1; have := hH.he_W; omega
  have hAdd1_t : tmNatAdd.timeOf (e, 1) ≤ 200 * W := by have h0 := tmNatAdd_timeOf_le (e, 1); dsimp only at h0; have := hH.he_W; omega
  have hAdd1_s : tmNatAdd.spaceOf (e, 1) ≤ 50 * W := by have h0 := tmNatAdd_spaceOf_le (e, 1); dsimp only at h0; have := hH.he_W; omega
  have hmEp1 := tm_comp_ts (TM2Spec.pair mE mOne) tmNatAdd q hmEp1In_t hmEp1In_s hAdd1_t hAdd1_s hInL hmEp1In.2.2 hEp1L
  have hmEp1_t : mEp1.timeOf q ≤ 5 * 10 ^ 7 * D_T := by dsimp only [mEp1, h3Cmp_mEp1]; linarith only [hmEp1.1, hS1_DT, hW_DT, hW1_pos]
  have hmEp1_s : mEp1.spaceOf q ≤ 5 * 10 ^ 7 * D_S := by dsimp only [mEp1, h3Cmp_mEp1]; linarith only [hmEp1.2, hS1_DS, hW_DS, hW1_pos]
  have hm2HIn := tm_pair_ts mEp1 mOne q hmEp1_t hmEp1_s hmOne_t hmOne_s hInL hEp1L h1L
  have hm2HIn_t : (TM2Spec.pair mEp1 mOne).timeOf q ≤ 2 * 10 ^ 8 * D_T := by linarith only [hm2HIn.1, hS1_DT, hW_DT, hW1_pos]
  have hm2HIn_s : (TM2Spec.pair mEp1 mOne).spaceOf q ≤ 2 * 10 ^ 8 * D_S := by linarith only [hm2HIn.2.1, hS1_DS, hW_DS, hW1_pos]
  have hW2_DT : W ^ 2 ≤ D_T := by
    have h1 : W ^ 2 ≤ (cpS cp + 1) * W ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : W ^ 2 ≤ BT := by dsimp only [BT, h3NearBT]; omega
    exact le_trans h2 (Nat.le_mul_of_pos_left BT h1_C0)
  have hShL_t' : tmNatShiftL.timeOf (e + 1, 1) ≤ 10 ^ 6 * D_T := by
    have h0 := tmNatShiftL_timeOf_le (e + 1, 1); dsimp only at h0
    have heW : e ≤ W := by rw [natEnc_length, Nat.size_pow] at h2eL; omega
    linarith only [h0, heW, hEp1L, h1L, hW_DT, hW1_pos]
  have hShL_s' : tmNatShiftL.spaceOf (e + 1, 1) ≤ 10 ^ 5 * D_S := by
    have h0 := tmNatShiftL_spaceOf_le (e + 1, 1); dsimp only at h0
    have heW : e ≤ W := by rw [natEnc_length, Nat.size_pow] at h2eL; omega
    linarith only [h0, heW, hEp1L, h1L, hW_DS, hW1_pos]
  have h2hL' : (natEnc (1 * 2 ^ (e + 1))).length ≤ 2 * W := by
    have : 1 * 2 ^ (e + 1) = 2 * h := by rw [pow_succ]; ring
    rw [this]; exact h2hL
  have hm2H_raw := tm_comp_ts (TM2Spec.pair mEp1 mOne) tmNatShiftL q hm2HIn_t hm2HIn_s hShL_t' hShL_s' hInL hm2HIn.2.2 h2hL'
  have hm2H_t : m2H.timeOf q ≤ 5 * 10 ^ 8 * D_T := by
    dsimp only [m2H, h3Cmp_m2H]; rw [tmSpecCongr_timeOf]; linarith only [hm2H_raw.1, hS1_DT, hW_DT, hW1_pos]
  have hm2H_s : m2H.spaceOf q ≤ 5 * 10 ^ 8 * D_S := by
    dsimp only [m2H, h3Cmp_m2H]; rw [tmSpecCongr_spaceOf]; linarith only [hm2H_raw.2, hS1_DS, hW_DS, hW1_pos]
  -- `tmRange` on `2 * h`:
  have hrng_b := hCrng (2 * h) trivial; dsimp only at hrng_b
  have hrng_t : tmRange.timeOf (2 * h) ≤ 10 * D_T := by
    have h1 : (2 * h + 1) * ((natEnc (2 * h)).length + 1) ≤ 10 * (h * W) := by
      have ha := Nat.mul_le_mul (by omega : 2 * h + 1 ≤ 3 * h) (by omega : (natEnc (2 * h)).length + 1 ≤ 3 * W)
      have h9 : 3 * h * (3 * W) = 9 * (h * W) := by ring
      omega
    have h1' : (2 * h + 1) * ((natEnc (2 * h)).length + 1) ≤ 10 * BT := by linarith only [h1, hHW_HQJW, hHQJW_T]
    have h2 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) h1'
    have h3 : C0 * (10 * BT) = 10 * D_T := by dsimp only [D_T]; ring
    linarith only [hrng_b.1, h2, h3]
  have hrng_s : tmRange.spaceOf (2 * h) ≤ 10 * D_S := by
    have h1 : (2 * h + 1) * ((natEnc (2 * h)).length + 1) ≤ 10 * (h * W) := by
      have ha := Nat.mul_le_mul (by omega : 2 * h + 1 ≤ 3 * h) (by omega : (natEnc (2 * h)).length + 1 ≤ 3 * W)
      have h9 : 3 * h * (3 * W) = 9 * (h * W) := by ring
      omega
    have h1' : (2 * h + 1) * ((natEnc (2 * h)).length + 1) ≤ 10 * BS := by linarith only [h1, hHW_HQJW, hHQJW_S]
    have h2 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) h1'
    have h3 : C0 * (10 * BS) = 10 * D_S := by dsimp only [D_S]; ring
    linarith only [hrng_b.2.1, h2, h3]
  have hmRng := tm_comp_ts m2H tmRange q hm2H_t hm2H_s hrng_t hrng_s hInL h2hL hRngL
  have hmRng_t : mRng.timeOf q ≤ 2 * 10 ^ 9 * D_T := by dsimp only [mRng, h3Cmp_mRng]; linarith only [hmRng.1, hS1_DT, hHQJW_DT, hHW_HQJW, hW_DT, hW1_pos]
  have hmRng_s : mRng.spaceOf q ≤ 2 * 10 ^ 9 * D_S := by dsimp only [mRng, h3Cmp_mRng]; linarith only [hmRng.2, hS1_DS, hHQJW_DS, hHW_HQJW, hW_DS, hW1_pos]
  -- `tmZipList` x2:
  have hmZZIn := tm_pair_ts mZW mZU q hmZW_t hmZW_s hmZU_t hmZU_s hInL hZWL hZUL
  have hmZZIn_t : (TM2Spec.pair mZW mZU).timeOf q ≤ 10 ^ 10 * D_T := by linarith only [hmZZIn.1, hS1_DT, hHQJW_DT, hW_DT, hW1_pos]
  have hmZZIn_s : (TM2Spec.pair mZW mZU).spaceOf q ≤ 10 ^ 10 * D_S := by linarith only [hmZZIn.2.1, hS1_DS, hHQJW_DS, hW_DS, hW1_pos]
  have hZip1_t : (tmZipList fxListListEnc fxListListEnc).timeOf (ZW, ZU) ≤ 200 * (16000 * (h * Q * J * W) + 2) := by
    have h0 := tmZipList_timeOf_le fxListListEnc fxListListEnc (ZW, ZU); dsimp only at h0
    have hp := pairBitEnc_length (listBitEnc fxListListEnc) (listBitEnc fxListListEnc) (ZW, ZU); omega
  have hZip1_s : (tmZipList fxListListEnc fxListListEnc).spaceOf (ZW, ZU) ≤ 40 * (16000 * (h * Q * J * W) + 2) := by
    have h0 := tmZipList_spaceOf_le fxListListEnc fxListListEnc (ZW, ZU); dsimp only at h0
    have hp := pairBitEnc_length (listBitEnc fxListListEnc) (listBitEnc fxListListEnc) (ZW, ZU); omega
  have hmZZ := tm_comp_ts (TM2Spec.pair mZW mZU) (tmZipList fxListListEnc fxListListEnc) q hmZZIn_t hmZZIn_s hZip1_t hZip1_s hInL hmZZIn.2.2 hZZL
  have hmZZ_t : mZZ.timeOf q ≤ 3 * 10 ^ 10 * D_T := by dsimp only [mZZ, h3Cmp_mZZ]; linarith only [hmZZ.1, hS1_DT, hHQJW_DT, hW_DT, hW1_pos]
  have hmZZ_s : mZZ.spaceOf q ≤ 3 * 10 ^ 10 * D_S := by dsimp only [mZZ, h3Cmp_mZZ]; linarith only [hmZZ.2, hS1_DS, hHQJW_DS, hW_DS, hW1_pos]
  have hmItemsIn := tm_pair_ts mRng mZZ q hmRng_t hmRng_s hmZZ_t hmZZ_s hInL hRngL hZZL
  have hmItemsIn_t : (TM2Spec.pair mRng mZZ).timeOf q ≤ 8 * 10 ^ 10 * D_T := by linarith only [hmItemsIn.1, hS1_DT, hHQJW_DT, hHW_HQJW, hW_DT, hW1_pos]
  have hmItemsIn_s : (TM2Spec.pair mRng mZZ).spaceOf q ≤ 8 * 10 ^ 10 * D_S := by linarith only [hmItemsIn.2.1, hS1_DS, hHQJW_DS, hHW_HQJW, hW_DS, hW1_pos]
  have hZip2_t : (tmZipList natEnc (pairBitEnc fxListListEnc fxListListEnc)).timeOf (List.range (2 * h), ZW.zip ZU) ≤
      200 * (2 * 10 ^ 5 * (h * Q * J * W) + 2) := by
    have h0 := tmZipList_timeOf_le natEnc (pairBitEnc fxListListEnc fxListListEnc) (List.range (2 * h), ZW.zip ZU); dsimp only at h0
    have hp := pairBitEnc_length (listBitEnc natEnc) (listBitEnc (pairBitEnc fxListListEnc fxListListEnc)) (List.range (2 * h), ZW.zip ZU)
    omega
  have hZip2_s : (tmZipList natEnc (pairBitEnc fxListListEnc fxListListEnc)).spaceOf (List.range (2 * h), ZW.zip ZU) ≤
      40 * (2 * 10 ^ 5 * (h * Q * J * W) + 2) := by
    have h0 := tmZipList_spaceOf_le natEnc (pairBitEnc fxListListEnc fxListListEnc) (List.range (2 * h), ZW.zip ZU); dsimp only at h0
    have hp := pairBitEnc_length (listBitEnc natEnc) (listBitEnc (pairBitEnc fxListListEnc fxListListEnc)) (List.range (2 * h), ZW.zip ZU)
    omega
  have hmItems := tm_comp_ts (TM2Spec.pair mRng mZZ) (tmZipList natEnc (pairBitEnc fxListListEnc fxListListEnc)) q hmItemsIn_t hmItemsIn_s hZip2_t hZip2_s hInL hmItemsIn.2.2 hItemsL
  have hmItems_t : mItems.timeOf q ≤ 2 * 10 ^ 11 * D_T := by dsimp only [mItems, h3Cmp_mItems]; linarith only [hmItems.1, hS1_DT, hHQJW_DT, hHW_HQJW, hW_DT, hW1_pos]
  have hmItems_s : mItems.spaceOf q ≤ 2 * 10 ^ 11 * D_S := by dsimp only [mItems, h3Cmp_mItems]; linarith only [hmItems.2, hS1_DS, hHQJW_DS, hHW_HQJW, hW_DS, hW1_pos]
  -- `tmListScanMap` + `tmListFlatten` + `tmSortDedupNat`:
  have hmWCtx := tm_pair_ts mCpXLY mL2Om q hmCpXLY_t hmCpXLY_s hmL2Om_t hmL2Om_s hInL hCpXLYL hL2OmL
  have hmWCtx_t : mWCtx.timeOf q ≤ 2 * 10 ^ 7 * D_T := by dsimp only [mWCtx, h3Cmp_mWCtx]; linarith only [hmWCtx.1, hS1_DT, hW_DT, hW1_pos]
  have hmWCtx_s : mWCtx.spaceOf q ≤ 2 * 10 ^ 7 * D_S := by dsimp only [mWCtx, h3Cmp_mWCtx]; linarith only [hmWCtx.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmFlagsIn := tm_pair_ts mWCtx mItems q hmWCtx_t hmWCtx_s hmItems_t hmItems_s hInL hWCtxL hItemsL
  have hmFlagsIn_t : (TM2Spec.pair mWCtx mItems).timeOf q ≤ 5 * 10 ^ 11 * D_T := by linarith only [hmFlagsIn.1, hS1_DT, hHQJW_DT, hW_DT, hW1_pos]
  have hmFlagsIn_s : (TM2Spec.pair mWCtx mItems).spaceOf q ≤ 5 * 10 ^ 11 * D_S := by linarith only [hmFlagsIn.2.1, hS1_DS, hHQJW_DS, hW_DS, hW1_pos]
  have hFlags_t : (tmListScanMap h3CompWCtxEnc h3CompWItemEnc (listBitEnc natEnc)
      (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) (tmH3NearCompWStep M)).timeOf (wctx, items) ≤ 10 ^ 10 * D_T := by
    have h1 := hScan.1
    rw [hItems_len] at h1
    have h2 : 2 * h * (40 * W) = 80 * (h * W) := by ring
    have hh_le : h ≤ h * W := Nat.le_mul_of_pos_right h hW1_pos
    dsimp only [D_T] at hHQJW_DT hNB_DT hW_DT ⊢
    linarith only [h1, h2, hh_le, hScan_stepSum, hHW_HQJW, hHQJW_DT, hNB_DT, hW_DT, hW1_pos]
  have hFlags_s : (tmListScanMap h3CompWCtxEnc h3CompWItemEnc (listBitEnc natEnc)
      (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) (tmH3NearCompWStep M)).spaceOf (wctx, items) ≤ 10 ^ 9 * D_S := by
    have h1 := hScan.2
    dsimp only [D_S] at hHQJW_DS hNB_DS hW_DS ⊢
    linarith only [h1, hHQJW_DS, hNB_DS, hW_DS, hW1_pos]
  have hFlagsOutL : (listBitEnc (listBitEnc natEnc) (listScanMap (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) wctx items)).length ≤
      100 * ((numBadTot + h + 1) * (B2 + 1) * W) := by
    rw [listScanMap_constState_eq (g := h3NearCompWStepFn)]; exact hFlagsListL
  have hmFlags := tm_comp_ts (TM2Spec.pair mWCtx mItems) (tmListScanMap h3CompWCtxEnc h3CompWItemEnc (listBitEnc natEnc)
      (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) (tmH3NearCompWStep M)) q
    hmFlagsIn_t hmFlagsIn_s hFlags_t hFlags_s hInL hmFlagsIn.2.2 hFlagsOutL
  have hmFlags_t : mFlags.timeOf q ≤ 2 * 10 ^ 12 * D_T := by dsimp only [mFlags, h3Cmp_mFlags]; linarith only [hmFlags.1, hS1_DT, hHQJW_DT, hNB_DT, hW_DT, hW1_pos]
  have hmFlags_s : mFlags.spaceOf q ≤ 2 * 10 ^ 12 * D_S := by dsimp only [mFlags, h3Cmp_mFlags]; linarith only [hmFlags.2, hS1_DS, hHQJW_DS, hNB_DS, hW_DS, hW1_pos]
  have hFl_b := hCfl flagsList trivial; dsimp only at hFl_b
  have hFl_t : (tmListFlatten natEnc).timeOf (listScanMap (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) wctx items) ≤ 200 * D_T := by
    rw [listScanMap_constState_eq (g := h3NearCompWStepFn)]
    have h1 := Nat.mul_le_mul (show Cfl ≤ C0 by dsimp only [C0]; omega) (show (listBitEnc (listBitEnc natEnc) flagsList).length + 1 ≤ 200 * BT by linarith only [hFlagsListL, hNB_T, hBT_pos])
    dsimp only [D_T]; linarith only [hFl_b.1, h1]
  have hFl_s : (tmListFlatten natEnc).spaceOf (listScanMap (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) wctx items) ≤ 200 * D_S := by
    rw [listScanMap_constState_eq (g := h3NearCompWStepFn)]
    have h1 := Nat.mul_le_mul (show Cfl ≤ C0 by dsimp only [C0]; omega) (show (listBitEnc (listBitEnc natEnc) flagsList).length + 1 ≤ 200 * BS by linarith only [hFlagsListL, hNB_S, hBS_pos])
    dsimp only [D_S]; linarith only [hFl_b.2.1, h1]
  have hFlatOutL : (listBitEnc natEnc (listScanMap (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) wctx items).flatten).length ≤
      16 * ((numBadTot + 2 * h + 1) * (B2 + 1) * W) := by
    rw [listScanMap_constState_eq (g := h3NearCompWStepFn)]; exact hRawL
  have hmFlat := tm_comp_ts mFlags (tmListFlatten natEnc) q hmFlags_t hmFlags_s hFl_t hFl_s hInL hFlagsOutL hFlatOutL
  have hmFlat_t : mFlat.timeOf q ≤ 5 * 10 ^ 12 * D_T := by dsimp only [mFlat, h3Cmp_mFlat]; linarith only [hmFlat.1, hS1_DT, hNB_DT, hNB2_le, hW_DT, hW1_pos]
  have hmFlat_s : mFlat.spaceOf q ≤ 5 * 10 ^ 12 * D_S := by dsimp only [mFlat, h3Cmp_mFlat]; linarith only [hmFlat.2, hS1_DS, hNB_DS, hNB2_le, hW_DS, hW1_pos]
  have hSd_t' : tmSortDedupNat.timeOf (listScanMap (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) wctx items).flatten ≤ 4 * D_T := by
    rw [listScanMap_constState_eq (g := h3NearCompWStepFn)]; exact hSd_t
  have hSd_s' : tmSortDedupNat.spaceOf (listScanMap (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) wctx items).flatten ≤ 4 * D_S := by
    rw [listScanMap_constState_eq (g := h3NearCompWStepFn)]; exact hSd_s
  have hOutL' : (listBitEnc natEnc (sortDedupNat (listScanMap (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) wctx items).flatten)).length ≤
      16 * ((numBadTot + 2 * h + 1) * (B2 + 1) * W) := by
    rw [listScanMap_constState_eq (g := h3NearCompWStepFn)]; exact hOutL
  have hmAll := tm_comp_ts mFlat tmSortDedupNat q hmFlat_t hmFlat_s hSd_t' hSd_s' hInL hFlatOutL hOutL'
  have hdistT : 10 ^ 14 * C0 * BT = 10 ^ 14 * D_T := by dsimp only [D_T]; ring
  have hdistS : 10 ^ 14 * C0 * BS = 10 ^ 14 * D_S := by dsimp only [D_S]; ring
  have hEqT : (tmH3NearCompanion M).timeOf q = (TM2Spec.comp mFlat tmSortDedupNat).timeOf q := by
    unfold tmH3NearCompanion; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmH3NearCompanion M).spaceOf q = (TM2Spec.comp mFlat tmSortDedupNat).spaceOf q := by
    unfold tmH3NearCompanion; exact tmSpecCongr_spaceOf _ _ q
  refine ⟨?_, ?_, hOutL⟩
  · rw [hEqT]; linarith only [hmAll.1, hdistT, hS1_DT, hHQJW_DT, hNB_DT, hNB2_le, hW_DT, hHW_HQJW, hW1_pos]
  · rw [hEqS]; linarith only [hmAll.2, hdistS, hS1_DS, hHQJW_DS, hNB_DS, hNB2_le, hW_DS, hHW_HQJW, hW1_pos]

set_option maxHeartbeats 2000000 in
private lemma tmH3NearChannel_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L yI e L2 W ρ1 ρ3 t : ℕ),
      H3DyadicSizeHyp cp X L yI e L2 W ρ1 ρ3 → t < cpB1 cp →
      let ω := omegaOfCp cp
      let s1In : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
      let s1Out := h3DyadicStage1Fn s1In
      let cctx : H3NearChanCtx := (s1In, s1Out.1)
      let h := 2 ^ e; let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp; let B2 := cpB2 cp
      let R4 := cpR4 cp; let J := cpJ cp; let B3 := cpB3 cp
      let numW1 := L / W1; let c := L2 / (W1 + W1); let numW3_2L2 := (L2 + L2) / cpW3 cp
      let chMax := stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)
      let L_QJ := Nat.log 2 (Q + 1) + 4
      let L_out := (natEnc B1).length + (natEnc Q).length + 4
      let TmS1 := mulTimeBound M (3 * J * B3); let TmW := mulTimeBound M (6000 * W)
      (tmH3NearChannel M).timeOf (cctx, t) ≤
        C * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) + e * dyadicMaxLevelMulTime M Q e B3 +
            e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) + (e + 2) * J * h * Q * W +
          h * Q * (TmS1 + J * (TmW + W) * L_QJ) +
          h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3_2L2 + 1) * L_out) +
            (Q * J * W + Q * numW3_2L2 + Q * TmW) * L_out + W ^ 2 + c) +
          (h * c + numW1 + W)) ∧
      (tmH3NearChannel M).spaceOf (cctx, t) ≤ C * h3NearBS M cp X L yI e L2 W ρ1 ρ3 ∧
      (h3NearChannelFn cctx t).length = numW1 ∧
      (listBitEnc boolBitEnc (h3NearChannelFn cctx t)).length ≤ 4 * numW1 + 2 := by
  obtain ⟨Cs12, _, hCs12⟩ := h3Dyadic_s12_bundle M
  obtain ⟨Cws, hCws⟩ := tmH3NearChanWStep_bounds M
  obtain ⟨Cw1, hCw1⟩ := isLinM_tmCpW1
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Cr4, hCr4⟩ := tmRollingFold4Chunks_bounds
  obtain ⟨Ccp, hCcp⟩ := tmBoolClipPad_bounds
  set C0 := Cs12 + Cws + Cw1 + Crng + Cdiv + Cr4 + Ccp + 100
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 15 * C0, fun cp X L yI e L2 W ρ1 ρ3 t hH ht => ?_⟩
  dsimp only
  set ω := omegaOfCp cp
  set s1In : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
  set s1Out := h3DyadicStage1Fn s1In
  set cctx : H3NearChanCtx := (s1In, s1Out.1)
  set q : H3NearChanCtx × ℕ := (cctx, t)
  set h := 2 ^ e; set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set R4 := cpR4 cp; set J := cpJ cp; set B3 := cpB3 cp
  set numW1 := L / W1; set c := L2 / (W1 + W1); set numW3 := (L2 + L2) / cpW3 cp
  set chMax := stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)
  set L_QJ := Nat.log 2 (Q + 1) + 4
  set L_out := (natEnc B1).length + (natEnc Q).length + 4
  set TmS1 := mulTimeBound M (3 * J * B3); set TmW := mulTimeBound M (6000 * W)
  set Ttot := J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) + e * dyadicMaxLevelMulTime M Q e B3 +
      e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) + (e + 2) * J * h * Q * W +
    h * Q * (TmS1 + J * (TmW + W) * L_QJ) +
    h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
      (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 + c) +
    (h * c + numW1 + W)
  set BS := h3NearBS M cp X L yI e L2 W ρ1 ρ3
  set D_T := C0 * Ttot; set D_S := C0 * BS
  have hh : 1 ≤ h := Nat.one_le_two_pow
  have hJ1 : 1 ≤ J := Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by have := hH.hW_base; omega
  have hW1_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW100]
  rcases cp_fields_enc_le cp W (by have := hH.hW_base; omega) with
    ⟨hW1L, hW2L, hQL, hB1L, hB2L, hR2L, hPf2L, hR4L, hPL, hSL, hBL, hB3L, hJL⟩
  have hB12 := hCs12 cp X L yI e L2 W ρ1 ρ3 hH
  dsimp only at hB12
  have hOmL : (fxComplexEnc ω).length ≤ W := hB12.2.2.1
  have hChC := hB12.2.2.2.1
  have hS1OutL : (dyadicS1OutEnc s1Out).length ≤ 10 ^ 4 * (h * (ρ3 + 1) * J * W) := hB12.2.2.2.2.2.2.1
  have hZt_b := hB12.2.2.2.2.2.2.2 true t (le_of_lt ht)
  simp only [↓reduceIte] at hZt_b
  set Zt := dyadicStage2FastFn cp e t s1Out.1.1 s1Out.1.2.1 s1Out.1.2.2
  -- Key relation: `numW3 * Q = 4 * c` (using `hH.hW3_L2` and `hH.hL2_ev`)!
  have h4c_eq : numW3 * Q = 4 * c := by
    have hW3_pos : 1 ≤ cpW3 cp := Nat.mul_pos hH.hQ hH.hW1
    rcases hH.hW3_L2 with ⟨k, hk⟩
    have h2L2 : L2 + L2 = (2 * k) * cpW3 cp := by rw [hk]; ring
    have hnum : numW3 = 2 * k := by dsimp only [numW3]; rw [h2L2, Nat.mul_div_left _ hW3_pos]
    have hW12 : W1 + W1 = 2 * W1 := by ring
    have hdiv : L2 = (k * Q) * W1 := by rw [hk]; dsimp only [cpW3, Q, W1]; ring
    have h2c : 2 * c * W1 = L2 := by
      rcases hH.hW1_L2 with ⟨m, hm⟩
      have hc : c = m := by dsimp only [c]; rw [hW12, hm, Nat.mul_div_cancel_left m (Nat.mul_pos (by decide) hH.hW1)]
      rw [hc, hm]; ring
    have h2kQ : 2 * c = k * Q := by
      have : (2 * c) * W1 = (k * Q) * W1 := by rw [h2c, hdiv]
      exact Nat.eq_of_mul_eq_mul_right hH.hW1 this
    rw [hnum]; linarith only [h2kQ]
  -- Budget dominators
  have hS1_dom : h * (ρ3 + 1) * J * W ≤ BS := by
    have h0 : h * (ρ3 + 1) * J * W = h * ((ρ3 + 1) * J) * W := by ring
    rw [h0]; dsimp only [BS, h3NearBS, h, J]
    have h1 : 2 ^ e * ((ρ3 + 1) * cpJ cp) * W ≤
        2 ^ e * ((ρ3 + 1) * cpJ cp + cpQ cp * cpJ cp + (L2.sqrt + 3) + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left (2 ^ e) (by simp only [Nat.add_assoc]; exact Nat.le_add_right _ _))
    omega
  have hS1_domT : h * (ρ3 + 1) * J * W ≤ Ttot := by
    have ha : h * (ρ3 + 1) * W ≤ h * (ρ3 + 1) * (W ^ 2 + chMax) := Nat.mul_le_mul_left _ (by omega)
    have hb : 1 * (h * (ρ3 + 1) * W) ≤ (ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) :=
      Nat.mul_le_mul (Nat.succ_pos _) (by omega)
    have hb' : 1 * (h * (ρ3 + 1) * W) ≤ (ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW :=
      le_trans hb (Nat.le_add_right _ _)
    have hc : h * (ρ3 + 1) * J * W = J * (1 * (h * (ρ3 + 1) * W)) := by ring
    have hd := Nat.mul_le_mul_left J hb'
    rw [hc]
    exact le_trans hd (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hHQJW_S : h * Q * J * W ≤ BS := by
    have h0 : h * Q * J * W = h * (Q * J) * W := by ring
    rw [h0]; dsimp only [BS, h3NearBS, h, Q, J]
    have hsub : cpQ cp * cpJ cp ≤ (ρ3 + 1) * cpJ cp + cpQ cp * cpJ cp + (L2.sqrt + 3) + 1 := by
      generalize (ρ3 + 1) * cpJ cp = x; generalize L2.sqrt + 3 = y; omega
    have h1 : 2 ^ e * (cpQ cp * cpJ cp) * W ≤
        2 ^ e * ((ρ3 + 1) * cpJ cp + cpQ cp * cpJ cp + (L2.sqrt + 3) + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left (2 ^ e) hsub)
    omega
  have hHQJW_T : h * Q * J * W ≤ Ttot := by
    have ha : h * Q * J * W = 1 * (J * h * Q * W) := by ring
    have hb : (e + 2) * (J * h * Q * W) = (e + 2) * J * h * Q * W := by ring
    have h1 : h * Q * J * W ≤ (e + 2) * J * h * Q * W := by
      rw [ha, ← hb]; exact Nat.mul_le_mul_right _ (by omega : 1 ≤ e + 2)
    exact le_trans h1 (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hHCW_S : h * c ≤ BS := by
    dsimp only [BS, h3NearBS, h, c, W1]; omega
  have hHCW_T : h * c + numW1 + W ≤ Ttot := by dsimp only [Ttot]; omega
  have hW_S : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh hH.hQ) hJ1)) hHQJW_S
  have hW_T : W ≤ Ttot := le_trans (Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh hH.hQ) hJ1)) hHQJW_T
  have hW2_T : W ^ 2 ≤ Ttot := by
    have h1 : W ^ 2 ≤ h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
        (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 + c) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ hh)
    exact le_trans h1 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hNumW1_S : numW1 ≤ BS := by
    have h1 : numW1 ≤ B1 * numW1 := Nat.le_mul_of_pos_left numW1 hH.hB1
    dsimp only [BS, h3NearBS, B1, numW1, W1] at h1 ⊢; omega
  have hHW_HQJW : h * W ≤ h * Q * J * W := by
    have : h * W = h * 1 * 1 * W := by ring
    rw [this]; exact Nat.mul_le_mul_right W (Nat.mul_le_mul (Nat.mul_le_mul_left h hH.hQ) hJ1)
  have hS1_DT : h * (ρ3 + 1) * J * W ≤ D_T := le_trans hS1_domT (Nat.le_mul_of_pos_left Ttot h1_C0)
  have hS1_DS : h * (ρ3 + 1) * J * W ≤ D_S := le_trans hS1_dom (Nat.le_mul_of_pos_left BS h1_C0)
  have hHQJW_DT : h * Q * J * W ≤ D_T := le_trans hHQJW_T (Nat.le_mul_of_pos_left Ttot h1_C0)
  have hHQJW_DS : h * Q * J * W ≤ D_S := le_trans hHQJW_S (Nat.le_mul_of_pos_left BS h1_C0)
  have hHCW_DT : h * c + numW1 + W ≤ D_T := le_trans hHCW_T (Nat.le_mul_of_pos_left Ttot h1_C0)
  have hHCW_DS : h * c ≤ D_S := le_trans hHCW_S (Nat.le_mul_of_pos_left BS h1_C0)
  have hNumW1_DS : numW1 ≤ D_S := le_trans hNumW1_S (Nat.le_mul_of_pos_left BS h1_C0)
  have hW_DT : W ≤ D_T := le_trans hW_T (Nat.le_mul_of_pos_left Ttot h1_C0)
  have hW_DS : W ≤ D_S := le_trans hW_S (Nat.le_mul_of_pos_left BS h1_C0)
  have hW2_DT : W ^ 2 ≤ D_T := le_trans hW2_T (Nat.le_mul_of_pos_left Ttot h1_C0)
  -- Encoding sizes
  have hCpL : (convParamsEnc cp).length ≤ W := by have := hH.hW_base; omega
  have htL : (natEnc t).length ≤ W := le_trans (natEnc_length_mono (le_of_lt ht)) hB1L
  have hLYL : (nat2Enc (L, yI)).length ≤ 4 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; have := hH.hL_W; have := hH.hyI_W; omega
  have hXLYL : (nat3Enc (X, (L, yI))).length ≤ 10 * W := by
    dsimp only [nat3Enc]; rw [pairBitEnc_length]; dsimp only; have := hH.hX_W; omega
  have hCpXLYL : (pairBitEnc convParamsEnc nat3Enc (cp, (X, (L, yI)))).length ≤ 15 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hL2OmL : (pairBitEnc natEnc fxComplexEnc (L2, ω)).length ≤ 4 * W := by
    rw [pairBitEnc_length]; dsimp only; have := hH.hL2_W; omega
  have hEL2OmL : (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc) (e, (L2, ω))).length ≤ 10 * W := by
    rw [pairBitEnc_length]; dsimp only; have := hH.he_W; omega
  have hS1InL : (dyadicS1InEnc s1In).length ≤ 45 * W := by
    dsimp only [dyadicS1InEnc, s1In]; rw [pairBitEnc_length]; dsimp only; omega
  have hOutLL : (pairBitEnc (listBitEnc natEnc) (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc))) s1Out.1).length ≤
      10 ^ 4 * (h * (ρ3 + 1) * J * W) := by
    have h0 := hS1OutL; dsimp only [dyadicS1OutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hAlL : (listBitEnc natEnc s1Out.1.1).length ≤ 10 ^ 4 * (h * (ρ3 + 1) * J * W) := by
    have h0 := hOutLL; rw [pairBitEnc_length] at h0; omega
  have hUVWL : (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)) s1Out.1.2).length ≤
      10 ^ 4 * (h * (ρ3 + 1) * J * W) := by
    have h0 := hOutLL; rw [pairBitEnc_length] at h0; omega
  have hCCtxL : (h3NearChanCtxEnc cctx).length ≤ 10 ^ 5 * (h * (ρ3 + 1) * J * W) := by
    dsimp only [h3NearChanCtxEnc, cctx]; rw [pairBitEnc_length]; dsimp only
    have h1 : W ≤ h * (ρ3 + 1) * J * W := Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1)
    omega
  have hInL : (pairBitEnc h3NearChanCtxEnc natEnc q).length ≤ 3 * 10 ^ 5 * (h * (ρ3 + 1) * J * W) := by
    rw [pairBitEnc_length]; dsimp only [q]
    have h1 : W ≤ h * (ρ3 + 1) * J * W := Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1)
    omega
  have hZtL : (listBitEnc fxListListEnc Zt).length ≤ 8000 * (h * Q * J * W) := by
    have h1 := dyadicStage2Out_enc_le hH.hQ hJ1 (by omega : 1 ≤ 100 * W) hZt_b.2.2.1 hZt_b.2.2.2
    have h2 : 80 * (h * Q * J * (100 * W)) = 8000 * (h * Q * J * W) := by ring
    exact h2 ▸ h1
  have h2eL : (natEnc (2 ^ e)).length ≤ W := by have := hH.hW_base; omega
  have h2hL : (natEnc (2 * h)).length ≤ 2 * W := by
    have h1 : (natEnc (2 * h)).length = (natEnc (2 ^ (e + 1))).length := by rw [pow_succ, mul_comm]
    rw [h1, natEnc_length, Nat.size_pow]; rw [natEnc_length, Nat.size_pow] at h2eL; omega
  have hRngL : (listBitEnc natEnc (List.range (2 * h))).length ≤ 16 * (h * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc (2 * W) (List.range (2 * h))
      (fun w hw => le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp hw))) h2hL)
    rw [List.length_range] at h1
    have h2 : 2 * h * (2 * (2 * W) + 2) ≤ 2 * h * (8 * W) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * h * (8 * W) = 16 * (h * W) := by ring
    exact le_trans h1 (h3 ▸ h2)
  -- Per-`w` items & scanMap bounds (`tmH3NearChanWStep_bounds`)
  set wctx : H3ChanWCtx := ((cp, yI), (L2, ω))
  set items := (List.range (2 * h)).zip Zt
  set vecs := items.map (h3NearChanWStepFn wctx)
  have hItems_len : items.length = 2 * h := by
    dsimp only [items]; rw [List.length_zip, List.length_range, hZt_b.2.2.1, min_self]
  have hWCtxL : (h3ChanWCtxEnc wctx).length ≤ 14 * W := by
    dsimp only [h3ChanWCtxEnc, wctx]; rw [pairBitEnc_length]; dsimp only
    rw [pairBitEnc_length]; dsimp only; have := hH.hyI_W; omega
  have hItemsL : (listBitEnc h3ChanWItemEnc items).length ≤ 10 ^ 5 * (h * Q * J * W) := by
    have h1 := listBitEnc_zip_length_le natEnc fxListListEnc (List.range (2 * h)) Zt
    dsimp only [h3ChanWItemEnc, items]; omega
  have hItem_getD : ∀ w < 2 * h, items.getD w (0, []) = (w, Zt.getD w []) := by
    intro w hw
    have hw_a : w < items.length := by rw [hItems_len]; exact hw
    have hw_z : w < Zt.length := by rw [hZt_b.2.2.1]; exact hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_a, Option.getD_some]
    dsimp only [items]; rw [List.getElem_zip, List.getElem_range]
    simp [List.getD_eq_getElem?_getD, hw_z]
  have hStep_all : ∀ it ∈ items,
      (tmH3NearChanWStep M).timeOf (wctx, it) ≤
        C0 * (Q * (TmS1 + J * (TmW + W) * L_QJ) +
          Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
          (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) ∧
      (tmH3NearChanWStep M).spaceOf (wctx, it) ≤ C0 * BS ∧
      (h3NearChanWStepFn wctx it).length = 4 * c ∧
      (listBitEnc boolBitEnc (h3NearChanWStepFn wctx it)).length ≤ 16 * c + 2 := by
    intro it hit; rcases List.mem_iff_getElem.mp hit with ⟨w, hw, rfl⟩
    have hw' : w < 2 * h := by rw [← hItems_len]; exact hw
    have hget : items[w]'hw = (w, Zt.getD w []) := by
      rw [← hItem_getD w hw']; simp [List.getD_eq_getElem?_getD, hw]
    rw [hget]
    have hw_z : w < Zt.length := by rw [hZt_b.2.2.1]; exact hw'
    have hz_mem : Zt.getD w [] ∈ Zt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_z, Option.getD_some]; exact List.getElem_mem hw_z
    have hw_W : (natEnc w).length ≤ W := by
      have hlt : w < 2 ^ (e + 1) := by rw [pow_succ, mul_comm]; exact hw'
      rw [natEnc_length]; have hsz : w.size ≤ e + 1 := Nat.size_le.mpr hlt
      rw [natEnc_length, Nat.size_pow] at h2eL; omega
    have hsum_2W : (natEnc (yI + w * L2)).length ≤ 2 * W := by
      have h1 : yI + w * L2 ≤ 2 * (yI + h * L2) := by
        have : w * L2 ≤ (2 * h) * L2 := Nat.mul_le_mul_right L2 (le_of_lt hw')
        linarith only [this]
      have h2 := natEnc_length_mono h1
      have h3 := natEnc_length_mul_le 2 (yI + h * L2)
      have h2l : (natEnc 2).length = 2 := by rw [natEnc_length]; rfl
      have hyh := hH.hyhL_W; dsimp only [h] at h2 h3 ⊢; omega
    have hx0L : (natEnc (x0OfW yI L2 w)).length ≤ W := by
      have h1 : x0OfW yI L2 w ≤ (yI + 2 * h * L2) / 2 :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right L2 (le_of_lt hw')) yI)
      have h2 : (yI + 2 * h * L2) / 2 ≤ (yI + 2 * h * L2) / 2 + 2 * Q * W1 + J * (B2 * cpW3 cp) + (B2 + B2) * cpW3 cp := by omega
      exact le_trans (natEnc_length_mono (le_trans h1 h2)) hH.hMaxPos_W
    have hstep := hCws cp yI L2 ω w W (Zt.getD w []) hH.hW1 hH.hQ hH.hB2 hH.hB3
      (by have := hH.hW_base; omega) hOmL hH.hyI_W hH.hL2_W hH.h2L2_W hw_W hsum_2W hx0L
      hH.hW3_W hH.hCap_W hChC (hZt_b.2.2.2 _ hz_mem).1 (hZt_b.2.2.2 _ hz_mem).2
    dsimp only at hstep
    have hLout_le : (natEnc B1).length + (natEnc Q).length + 4 ≤ L_out := by
      dsimp only [L_out]; omega
    have ht_le : Q * (TmS1 + J * (TmW + W) * L_QJ) +
        Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) +
          (numW3 + 1) * ((natEnc B1).length + (natEnc Q).length + 4)) +
        (Q * J * W + Q * numW3 + Q * TmW) * ((natEnc B1).length + (natEnc Q).length + 4) + W ^ 2 ≤
        Q * (TmS1 + J * (TmW + W) * L_QJ) +
        Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
        (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 := by
      have ha := Nat.mul_le_mul_left Q (Nat.add_le_add_left (Nat.mul_le_mul_left (numW3 + 1) hLout_le) (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1)))
      have hb := Nat.mul_le_mul_left (Q * J * W + Q * numW3 + Q * TmW) hLout_le
      omega
    have hs_le : Q * J * W + J * B2 + Q * numW3 + R4 + (TmS1 + TmW) * maxPushCount M.tm ≤ BS := by
      have h1 : Q * J * W ≤ h * ((ρ3 + 1) * J + Q * J + (L2.sqrt + 3) + 1) * W := by
        have ha : 1 * (Q * J) ≤ h * (Q * J) := Nat.mul_le_mul_right (Q * J) hh
        have hsub : Q * J ≤ (ρ3 + 1) * J + Q * J + (L2.sqrt + 3) + 1 := by
          generalize (ρ3 + 1) * J = x; generalize L2.sqrt + 3 = y; omega
        have hb : h * (Q * J) ≤ h * ((ρ3 + 1) * J + Q * J + (L2.sqrt + 3) + 1) :=
          Nat.mul_le_mul_left h hsub
        exact Nat.mul_le_mul_right W (le_trans (by simpa using ha) hb)
      dsimp only [BS, h3NearBS, h, W1, Q, J, B2, B3, numW3, R4, TmS1, TmW] at h1 ⊢; omega
    have hlen4c : (h3NearChanWStepFn wctx (w, Zt.getD w [])).length = 4 * c := by
      rw [hstep.2.2.1, h4c_eq]
    have henc4c : (listBitEnc boolBitEnc (h3NearChanWStepFn wctx (w, Zt.getD w []))).length ≤ 16 * c + 2 := by
      rw [listBitEnc_boolBitEnc_length, hlen4c]; omega
    exact ⟨le_trans hstep.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) ht_le),
      le_trans hstep.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) hs_le), hlen4c, henc4c⟩
  have hVecs_sub : ∀ v ∈ vecs, v.length = 4 * c := fun v hv => by
    rcases List.mem_map.mp hv with ⟨it, hit, rfl⟩; exact (hStep_all it hit).2.2.1
  have hVecsL : (listBitEnc (listBitEnc boolBitEnc) vecs).length ≤ 100 * (h * c + h) := by
    have h1 := listBitEnc_length_le_uniform (listBitEnc boolBitEnc) (16 * c + 2) vecs
      (fun v hv => by rcases List.mem_map.mp hv with ⟨it, hit, rfl⟩; exact (hStep_all it hit).2.2.2)
    have hlen : vecs.length = 2 * h := by simp [vecs, hItems_len]
    rw [hlen] at h1
    have h2 : 2 * h * (2 * (16 * c + 2) + 2) = 64 * (h * c) + 12 * h := by ring
    omega
  have hScan := tmListScanMap_sum_bounds h3ChanWCtxEnc h3ChanWItemEnc (listBitEnc boolBitEnc)
    h3NearChanWStepFn (tmH3NearChanWStep M) wctx items
    (14 * W) (10 ^ 5 * (h * Q * J * W)) (100 * (h * c + h)) (C0 * BS)
    hWCtxL hItemsL (by rw [listScanMap_constState_eq (g := h3NearChanWStepFn)]; exact hVecsL)
    (fun it hit => (hStep_all it hit).2.1)
  have hScan_sum : (items.map fun it => (tmH3NearChanWStep M).timeOf (wctx, it)).sum ≤ 4 * D_T := by
    set A1 := Q * (TmS1 + J * (TmW + W) * L_QJ) +
      Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
      (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2
    have hsum := list_sum_map_le items (fun it hit => (hStep_all it hit).1)
    have hconst : (items.map fun _ => C0 * A1).sum = items.length * (C0 * A1) := by
      clear hsum; generalize items = ls
      induction ls with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    rw [hconst, hItems_len] at hsum
    have h2hA : (2 * h) * A1 ≤ 2 * Ttot := by
      have hdist : (2 * h) * A1 = 2 * (h * Q * (TmS1 + J * (TmW + W) * L_QJ)) +
          2 * (h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2)) := by dsimp only [A1]; ring
      have hc0 : h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) ≤
          h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 + c) := Nat.mul_le_mul_left h (by omega)
      have h21 : h * Q * (TmS1 + J * (TmW + W) * L_QJ) +
          h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 + c) ≤ Ttot := by
        dsimp only [Ttot]
        exact le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) _) (Nat.le_add_right _ _)
      linarith only [hdist, hc0, h21]
    have h3 : 2 * h * (C0 * A1) = C0 * ((2 * h) * A1) := by ring
    have h4 := Nat.mul_le_mul_left C0 h2hA
    have h5 : C0 * (2 * Ttot) = 2 * D_T := by dsimp only [D_T]; ring
    linarith only [hsum, h3, h4, h5]
  -- `tmRollingFold4Chunks_bounds` & `tmBoolClipPad_bounds`:
  have hcL : (natEnc c).length ≤ W := le_trans (natEnc_length_div_le L2 (W1 + W1)) hH.hL2_W
  have hFoldB := hCr4 c W vecs hW1_pos hcL hVecs_sub
  have hVecs_len : vecs.length = 2 * h := by simp [vecs, hItems_len]
  have hFold_len : (rollingFold4ChunksFn (c, vecs)).length = (2 * h + 3) * c := by
    rw [rollingFold4Chunks_length c vecs hVecs_sub, hVecs_len]
  have hFoldL : (listBitEnc boolBitEnc (rollingFold4ChunksFn (c, vecs))).length ≤ 20 * (h * c + 1) := by
    rw [listBitEnc_boolBitEnc_length, hFold_len]
    have : 4 * ((2 * h + 3) * c) ≤ 4 * ((5 * h) * c) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right c (by omega))
    have h2 : 4 * ((5 * h) * c) = 20 * (h * c) := by ring
    omega
  set shift := (X - yI / 2) / W1
  have hShift_le : shift ≤ numW1 := Nat.div_le_div_right (by have := hH.hShift_le; omega)
  have hShiftL : (natEnc shift).length ≤ W :=
    le_trans (natEnc_length_div_le (X - yI / 2) W1) (le_trans (natEnc_length_mono (Nat.sub_le X _)) hH.hX_W)
  have hNumW1L : (natEnc numW1).length ≤ W := le_trans (natEnc_length_div_le L W1) hH.hL_W
  set Btot := (2 * h + 3) * c + numW1 + 1
  have h1_Btot : 1 ≤ Btot := Nat.succ_pos _
  have hSh_Btot : shift ≤ Btot := le_trans hShift_le (le_trans (Nat.le_add_left numW1 _) (Nat.le_succ _))
  have hFl_Btot : (rollingFold4ChunksFn (c, vecs)).length ≤ Btot := by
    rw [hFold_len]; exact le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  have hClipB := hCcp shift numW1 Btot W (rollingFold4ChunksFn (c, vecs)) h1_Btot hW1_pos
    hSh_Btot hFl_Btot hShiftL hNumW1L
  have hOut_len : (h3NearChannelFn cctx t).length = numW1 := stage4ClipPad_length_pub _ _ _
  have hOutL : (listBitEnc boolBitEnc (h3NearChannelFn cctx t)).length ≤ 4 * numW1 + 2 := by
    rw [listBitEnc_boolBitEnc_length, hOut_len]; omega
  have hFold_t : tmRollingFold4Chunks.timeOf (c, vecs) ≤ 20 * D_T := by
    have h1 : (vecs.length + 1) * (c + W) + W ≤ 20 * Ttot := by
      rw [hVecs_len]
      have ha : (2 * h + 1) * (c + W) ≤ 3 * (h * c) + 3 * (h * W) := by
        have := Nat.mul_le_mul_right (c + W) (by omega : 2 * h + 1 ≤ 3 * h); linarith only [this]
      linarith only [ha, hHCW_T, hHW_HQJW, hHQJW_T, hW_T]
    have h3 := Nat.mul_le_mul (show Cr4 ≤ C0 by dsimp only [C0]; omega) h1
    dsimp only [D_T]; linarith only [hFoldB.1, h3]
  have hFold_s : tmRollingFold4Chunks.spaceOf (c, vecs) ≤ 10 * D_S := by
    have h1 : (vecs.length + 1) * (c + 1) + W ≤ 10 * BS := by
      rw [hVecs_len]
      have ha : (2 * h + 1) * (c + 1) ≤ 3 * (h * c) + 3 * h := by
        have := Nat.mul_le_mul_right (c + 1) (by omega : 2 * h + 1 ≤ 3 * h); linarith only [this]
      have hc : h ≤ h * W := Nat.le_mul_of_pos_right h hW1_pos
      linarith only [ha, hc, hHCW_S, hHW_HQJW, hHQJW_S, hW_S]
    have h2 := Nat.mul_le_mul (show Cr4 ≤ C0 by dsimp only [C0]; omega) h1
    dsimp only [D_S]; linarith only [hFoldB.2, h2]
  have hClip_t : tmBoolClipPad.timeOf ((shift, numW1), rollingFold4ChunksFn (c, vecs)) ≤ 20 * D_T := by
    have h1 : Btot + numW1 + W ≤ 20 * Ttot := by
      have ha : (2 * h + 3) * c ≤ 5 * (h * c) := by
        have := Nat.mul_le_mul_right c (by omega : 2 * h + 3 ≤ 5 * h); linarith only [this]
      dsimp only [Btot]; linarith only [ha, hHCW_T, hW_T, hW1_pos]
    have h2 := Nat.mul_le_mul (show Ccp ≤ C0 by dsimp only [C0]; omega) h1
    dsimp only [D_T]; linarith only [hClipB.1, h2]
  have hClip_s : tmBoolClipPad.spaceOf ((shift, numW1), rollingFold4ChunksFn (c, vecs)) ≤ 20 * D_S := by
    have h1 : Btot + numW1 + W ≤ 20 * BS := by
      have ha : (2 * h + 3) * c ≤ 5 * (h * c) := by
        have := Nat.mul_le_mul_right c (by omega : 2 * h + 3 ≤ 5 * h); linarith only [this]
      dsimp only [Btot]; linarith only [ha, hHCW_S, hNumW1_S, hW_S, hW1_pos]
    have h2 := Nat.mul_le_mul (show Ccp ≤ C0 by dsimp only [C0]; omega) h1
    dsimp only [D_S]; linarith only [hClipB.2, h2]
  -- Wire every `let` of `tmH3NearChannel` with explicit sharing!
  let mCtx := h3Ch_mCtx
  let mT := h3Ch_mT
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  let mIn := h3Ch_mIn
  let mS1 := h3Ch_mS1
  let mAl := h3Ch_mAl
  let mUVW := h3Ch_mUVW
  let mCpXLY := h3Ch_mCpXLY
  let mEL2Om := h3Ch_mEL2Om
  let mCp := h3Ch_mCp
  let mXLY := h3Ch_mXLY
  let mX := h3Ch_mX
  let mLY := h3Ch_mLY
  let mL := h3Ch_mL
  let mYI := h3Ch_mYI
  let mE := h3Ch_mE
  let mL2Om := h3Ch_mL2Om
  let mL2 := h3Ch_mL2
  let mHdr := h3Ch_mHdr
  let mZt := h3Ch_mZt M
  let mOne := h3Ch_mOne
  let mEp1 := h3Ch_mEp1
  let m2H := h3Ch_m2H
  let mRng := h3Ch_mRng
  let mItems := h3Ch_mItems M
  let mWCtx := h3Ch_mWCtx
  let mVecs := h3Ch_mVecs M
  let mW1 := h3Ch_mW1
  let m2W1 := h3Ch_m2W1
  let mC := h3Ch_mC
  let mFold := h3Ch_mFold M
  let mYI2 := h3Ch_mYI2
  let mDiff := h3Ch_mDiff
  let mShift := h3Ch_mShift
  let mNumW1 := h3Ch_mNumW1
  have hhc_DT : h * c ≤ D_T := le_trans (by omega) hHCW_DT
  have hhc_DS : h * c ≤ D_S := hHCW_DS
  have hnum_DT : numW1 ≤ D_T := le_trans (by omega) hHCW_DT
  have hh_DT : h ≤ D_T := le_trans (Nat.le_mul_of_pos_right h hW1_pos) (le_trans hHW_HQJW hHQJW_DT)
  have hh_DS : h ≤ D_S := le_trans (Nat.le_mul_of_pos_right h hW1_pos) (le_trans hHW_HQJW hHQJW_DS)
  have hmCtx := tm_fst_ts h3NearChanCtxEnc natEnc q hCCtxL htL
  have hmCtx_t : mCtx.timeOf q ≤ 10 ^ 6 * D_T := by dsimp only [mCtx, h3Ch_mCtx]; linarith only [hmCtx.1, hS1_DT, hW_DT, hW1_pos]
  have hmCtx_s : mCtx.spaceOf q ≤ 10 ^ 6 * D_S := by dsimp only [mCtx, h3Ch_mCtx]; linarith only [hmCtx.2, hS1_DS, hW_DS, hW1_pos]
  have hmT := tm_snd_ts h3NearChanCtxEnc natEnc q hCCtxL htL
  have hmT_t : mT.timeOf q ≤ 10 ^ 6 * D_T := by dsimp only [mT, h3Ch_mT]; linarith only [hmT.1, hS1_DT, hW_DT, hW1_pos]
  have hmT_s : mT.spaceOf q ≤ 10 ^ 6 * D_S := by dsimp only [mT, h3Ch_mT]; linarith only [hmT.2, hS1_DS, hW_DS, hW1_pos]
  have hmIn := tm_comp_ts mCtx (TM2Spec.fst dyadicS1InEnc (pairBitEnc (listBitEnc natEnc) (pairBitEnc eBN eBN))) q
    hmCtx_t hmCtx_s (tm_fst_ts _ _ cctx hS1InL hOutLL).1 (tm_fst_ts _ _ cctx hS1InL hOutLL).2 hInL hCCtxL hS1InL
  have hmIn_t : mIn.timeOf q ≤ 4 * 10 ^ 6 * D_T := by dsimp only [mIn, h3Ch_mIn]; linarith only [hmIn.1, hS1_DT, hW_DT, hW1_pos]
  have hmIn_s : mIn.spaceOf q ≤ 4 * 10 ^ 6 * D_S := by dsimp only [mIn, h3Ch_mIn]; linarith only [hmIn.2, hS1_DS, hW_DS, hW1_pos]
  have hmS1 := tm_comp_ts mCtx (TM2Spec.snd dyadicS1InEnc (pairBitEnc (listBitEnc natEnc) (pairBitEnc eBN eBN))) q
    hmCtx_t hmCtx_s (tm_snd_ts _ _ cctx hS1InL hOutLL).1 (tm_snd_ts _ _ cctx hS1InL hOutLL).2 hInL hCCtxL hOutLL
  have hmS1_t : mS1.timeOf q ≤ 4 * 10 ^ 6 * D_T := by dsimp only [mS1, h3Ch_mS1]; linarith only [hmS1.1, hS1_DT, hW_DT, hW1_pos]
  have hmS1_s : mS1.spaceOf q ≤ 4 * 10 ^ 6 * D_S := by dsimp only [mS1, h3Ch_mS1]; linarith only [hmS1.2, hS1_DS, hW_DS, hW1_pos]
  have hmAl := tm_comp_ts mS1 (TM2Spec.fst (listBitEnc natEnc) (pairBitEnc eBN eBN)) q
    hmS1_t hmS1_s (tm_fst_ts _ _ s1Out.1 hAlL hUVWL).1 (tm_fst_ts _ _ s1Out.1 hAlL hUVWL).2 hInL hOutLL hAlL
  have hmAl_t : mAl.timeOf q ≤ 10 ^ 7 * D_T := by dsimp only [mAl, h3Ch_mAl]; linarith only [hmAl.1, hS1_DT, hW_DT, hW1_pos]
  have hmAl_s : mAl.spaceOf q ≤ 10 ^ 7 * D_S := by dsimp only [mAl, h3Ch_mAl]; linarith only [hmAl.2, hS1_DS, hW_DS, hW1_pos]
  have hmUVW := tm_comp_ts mS1 (TM2Spec.snd (listBitEnc natEnc) (pairBitEnc eBN eBN)) q
    hmS1_t hmS1_s (tm_snd_ts _ _ s1Out.1 hAlL hUVWL).1 (tm_snd_ts _ _ s1Out.1 hAlL hUVWL).2 hInL hOutLL hUVWL
  have hmUVW_t : mUVW.timeOf q ≤ 10 ^ 7 * D_T := by dsimp only [mUVW, h3Ch_mUVW]; linarith only [hmUVW.1, hS1_DT, hW_DT, hW1_pos]
  have hmUVW_s : mUVW.spaceOf q ≤ 10 ^ 7 * D_S := by dsimp only [mUVW, h3Ch_mUVW]; linarith only [hmUVW.2, hS1_DS, hW_DS, hW1_pos]
  have hmCpXLY := tm_comp_ts mIn (TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc))) q
    hmIn_t hmIn_s (tm_fst_ts _ _ s1In hCpXLYL hEL2OmL).1 (tm_fst_ts _ _ s1In hCpXLYL hEL2OmL).2 hInL hS1InL hCpXLYL
  have hmCpXLY_t : mCpXLY.timeOf q ≤ 10 ^ 7 * D_T := by dsimp only [mCpXLY, h3Ch_mCpXLY]; linarith only [hmCpXLY.1, hS1_DT, hW_DT, hW1_pos]
  have hmCpXLY_s : mCpXLY.spaceOf q ≤ 10 ^ 7 * D_S := by dsimp only [mCpXLY, h3Ch_mCpXLY]; linarith only [hmCpXLY.2, hS1_DS, hW_DS, hW1_pos]
  have hmEL2Om := tm_comp_ts mIn (TM2Spec.snd (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc))) q
    hmIn_t hmIn_s (tm_snd_ts _ _ s1In hCpXLYL hEL2OmL).1 (tm_snd_ts _ _ s1In hCpXLYL hEL2OmL).2 hInL hS1InL hEL2OmL
  have hmEL2Om_t : mEL2Om.timeOf q ≤ 10 ^ 7 * D_T := by dsimp only [mEL2Om, h3Ch_mEL2Om]; linarith only [hmEL2Om.1, hS1_DT, hW_DT, hW1_pos]
  have hmEL2Om_s : mEL2Om.spaceOf q ≤ 10 ^ 7 * D_S := by dsimp only [mEL2Om, h3Ch_mEL2Om]; linarith only [hmEL2Om.2, hS1_DS, hW_DS, hW1_pos]
  have hmCp := tm_comp_ts mCpXLY (TM2Spec.fst convParamsEnc nat3Enc) q
    hmCpXLY_t hmCpXLY_s (tm_fst_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).1 (tm_fst_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).2 hInL hCpXLYL hCpL
  have hmCp_t : mCp.timeOf q ≤ 3 * 10 ^ 7 * D_T := by dsimp only [mCp, h3Ch_mCp]; linarith only [hmCp.1, hS1_DT, hW_DT, hW1_pos]
  have hmCp_s : mCp.spaceOf q ≤ 3 * 10 ^ 7 * D_S := by dsimp only [mCp, h3Ch_mCp]; linarith only [hmCp.2, hS1_DS, hW_DS, hW1_pos]
  have hmXLY := tm_comp_ts mCpXLY (TM2Spec.snd convParamsEnc nat3Enc) q
    hmCpXLY_t hmCpXLY_s (tm_snd_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).1 (tm_snd_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).2 hInL hCpXLYL hXLYL
  have hmXLY_t : mXLY.timeOf q ≤ 3 * 10 ^ 7 * D_T := by dsimp only [mXLY, h3Ch_mXLY]; linarith only [hmXLY.1, hS1_DT, hW_DT, hW1_pos]
  have hmXLY_s : mXLY.spaceOf q ≤ 3 * 10 ^ 7 * D_S := by dsimp only [mXLY, h3Ch_mXLY]; linarith only [hmXLY.2, hS1_DS, hW_DS, hW1_pos]
  have hmX := tm_comp_ts mXLY (TM2Spec.fst natEnc nat2Enc) q
    hmXLY_t hmXLY_s (tm_fst_ts _ _ (X, (L, yI)) hH.hX_W hLYL).1 (tm_fst_ts _ _ (X, (L, yI)) hH.hX_W hLYL).2 hInL hXLYL hH.hX_W
  have hmX_t : mX.timeOf q ≤ 10 ^ 8 * D_T := by dsimp only [mX, h3Ch_mX]; linarith only [hmX.1, hS1_DT, hW_DT, hW1_pos]
  have hmX_s : mX.spaceOf q ≤ 10 ^ 8 * D_S := by dsimp only [mX, h3Ch_mX]; linarith only [hmX.2, hS1_DS, hW_DS, hW1_pos]
  have hmLY := tm_comp_ts mXLY (TM2Spec.snd natEnc nat2Enc) q
    hmXLY_t hmXLY_s (tm_snd_ts _ _ (X, (L, yI)) hH.hX_W hLYL).1 (tm_snd_ts _ _ (X, (L, yI)) hH.hX_W hLYL).2 hInL hXLYL hLYL
  have hmLY_t : mLY.timeOf q ≤ 10 ^ 8 * D_T := by dsimp only [mLY, h3Ch_mLY]; linarith only [hmLY.1, hS1_DT, hW_DT, hW1_pos]
  have hmLY_s : mLY.spaceOf q ≤ 10 ^ 8 * D_S := by dsimp only [mLY, h3Ch_mLY]; linarith only [hmLY.2, hS1_DS, hW_DS, hW1_pos]
  have hmL := tm_comp_ts mLY (TM2Spec.fst natEnc natEnc) q
    hmLY_t hmLY_s (tm_fst_ts _ _ (L, yI) hH.hL_W hH.hyI_W).1 (tm_fst_ts _ _ (L, yI) hH.hL_W hH.hyI_W).2 hInL hLYL hH.hL_W
  have hmL_t : mL.timeOf q ≤ 3 * 10 ^ 8 * D_T := by dsimp only [mL, h3Ch_mL]; linarith only [hmL.1, hS1_DT, hW_DT, hW1_pos]
  have hmL_s : mL.spaceOf q ≤ 3 * 10 ^ 8 * D_S := by dsimp only [mL, h3Ch_mL]; linarith only [hmL.2, hS1_DS, hW_DS, hW1_pos]
  have hmYI := tm_comp_ts mLY (TM2Spec.snd natEnc natEnc) q
    hmLY_t hmLY_s (tm_snd_ts _ _ (L, yI) hH.hL_W hH.hyI_W).1 (tm_snd_ts _ _ (L, yI) hH.hL_W hH.hyI_W).2 hInL hLYL hH.hyI_W
  have hmYI_t : mYI.timeOf q ≤ 3 * 10 ^ 8 * D_T := by dsimp only [mYI, h3Ch_mYI]; linarith only [hmYI.1, hS1_DT, hW_DT, hW1_pos]
  have hmYI_s : mYI.spaceOf q ≤ 3 * 10 ^ 8 * D_S := by dsimp only [mYI, h3Ch_mYI]; linarith only [hmYI.2, hS1_DS, hW_DS, hW1_pos]
  have hmE := tm_comp_ts mEL2Om (TM2Spec.fst natEnc (pairBitEnc natEnc fxComplexEnc)) q
    hmEL2Om_t hmEL2Om_s (tm_fst_ts _ _ (e, (L2, ω)) hH.he_W hL2OmL).1 (tm_fst_ts _ _ (e, (L2, ω)) hH.he_W hL2OmL).2 hInL hEL2OmL hH.he_W
  have hmE_t : mE.timeOf q ≤ 3 * 10 ^ 7 * D_T := by dsimp only [mE, h3Ch_mE]; linarith only [hmE.1, hS1_DT, hW_DT, hW1_pos]
  have hmE_s : mE.spaceOf q ≤ 3 * 10 ^ 7 * D_S := by dsimp only [mE, h3Ch_mE]; linarith only [hmE.2, hS1_DS, hW_DS, hW1_pos]
  have hmL2Om := tm_comp_ts mEL2Om (TM2Spec.snd natEnc (pairBitEnc natEnc fxComplexEnc)) q
    hmEL2Om_t hmEL2Om_s (tm_snd_ts _ _ (e, (L2, ω)) hH.he_W hL2OmL).1 (tm_snd_ts _ _ (e, (L2, ω)) hH.he_W hL2OmL).2 hInL hEL2OmL hL2OmL
  have hmL2Om_t : mL2Om.timeOf q ≤ 3 * 10 ^ 7 * D_T := by dsimp only [mL2Om, h3Ch_mL2Om]; linarith only [hmL2Om.1, hS1_DT, hW_DT, hW1_pos]
  have hmL2Om_s : mL2Om.spaceOf q ≤ 3 * 10 ^ 7 * D_S := by dsimp only [mL2Om, h3Ch_mL2Om]; linarith only [hmL2Om.2, hS1_DS, hW_DS, hW1_pos]
  have hmL2 := tm_comp_ts mL2Om (TM2Spec.fst natEnc fxComplexEnc) q
    hmL2Om_t hmL2Om_s (tm_fst_ts _ _ (L2, ω) hH.hL2_W hOmL).1 (tm_fst_ts _ _ (L2, ω) hH.hL2_W hOmL).2 hInL hL2OmL hH.hL2_W
  have hmL2_t : mL2.timeOf q ≤ 10 ^ 8 * D_T := by dsimp only [mL2, h3Ch_mL2]; linarith only [hmL2.1, hS1_DT, hW_DT, hW1_pos]
  have hmL2_s : mL2.spaceOf q ≤ 10 ^ 8 * D_S := by dsimp only [mL2, h3Ch_mL2]; linarith only [hmL2.2, hS1_DS, hW_DS, hW1_pos]
  -- Stage 2:
  have hmET := tm_pair_ts mE mT q hmE_t hmE_s hmT_t hmT_s hInL hH.he_W htL
  have hmET_t : (TM2Spec.pair mE mT).timeOf q ≤ 10 ^ 8 * D_T := by linarith only [hmET.1, hS1_DT, hW_DT, hW1_pos]
  have hmET_s : (TM2Spec.pair mE mT).spaceOf q ≤ 10 ^ 8 * D_S := by linarith only [hmET.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmCpET := tm_pair_ts mCp (TM2Spec.pair mE mT) q hmCp_t hmCp_s hmET_t hmET_s hInL hCpL hmET.2.2
  have hmCpET_t : (TM2Spec.pair mCp (TM2Spec.pair mE mT)).timeOf q ≤ 4 * 10 ^ 8 * D_T := by linarith only [hmCpET.1, hS1_DT, hW_DT, hW1_pos]
  have hmCpET_s : (TM2Spec.pair mCp (TM2Spec.pair mE mT)).spaceOf q ≤ 4 * 10 ^ 8 * D_S := by linarith only [hmCpET.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmHdr := tm_pair_ts (TM2Spec.pair mCp (TM2Spec.pair mE mT)) mAl q hmCpET_t hmCpET_s hmAl_t hmAl_s hInL hmCpET.2.2 hAlL
  have hmHdr_t : mHdr.timeOf q ≤ 10 ^ 9 * D_T := by dsimp only [mHdr, h3Ch_mHdr]; linarith only [hmHdr.1, hS1_DT, hW_DT, hW1_pos]
  have hmHdr_s : mHdr.spaceOf q ≤ 10 ^ 9 * D_S := by dsimp only [mHdr, h3Ch_mHdr]; linarith only [hmHdr.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmZtIn := tm_pair_ts mHdr mUVW q hmHdr_t hmHdr_s hmUVW_t hmUVW_s hInL hmHdr.2.2 hUVWL
  have hmZtIn_t : (TM2Spec.pair mHdr mUVW).timeOf q ≤ 3 * 10 ^ 9 * D_T := by linarith only [hmZtIn.1, hS1_DT, hW_DT, hW1_pos]
  have hmZtIn_s : (TM2Spec.pair mHdr mUVW).spaceOf q ≤ 3 * 10 ^ 9 * D_S := by linarith only [hmZtIn.2.1, hS1_DS, hW_DS, hW1_pos]
  have hZt_t : (tmDyadicStage2 M).timeOf (((cp, (e, t)), s1Out.1.1), s1Out.1.2) ≤ 10 ^ 5 * D_T := by
    have h1 : J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + chMax) + e * dyadicMaxLevelMulTime M Q e B3 +
        e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) + (e + 2) * J * h * Q * W ≤ Ttot := by
      dsimp only [Ttot]; omega
    have h2 := Nat.mul_le_mul (show 10 ^ 5 * Cs12 ≤ 10 ^ 5 * C0 by dsimp only [C0]; omega) h1
    have hdist : 10 ^ 5 * C0 * Ttot = 10 ^ 5 * D_T := by dsimp only [D_T]; ring
    exact le_trans hZt_b.1 (hdist ▸ h2)
  have hZt_s : (tmDyadicStage2 M).spaceOf (((cp, (e, t)), s1Out.1.1), s1Out.1.2) ≤ 100 * D_S := by
    have hm := Nat.mul_le_mul_right BS (show 100 * Cs12 ≤ 100 * C0 by dsimp only [C0]; omega)
    dsimp only [D_S]; linarith only [hZt_b.2.1, hm]
  have hmZt := tm_comp_ts (TM2Spec.pair mHdr mUVW) (tmDyadicStage2 M) q hmZtIn_t hmZtIn_s hZt_t hZt_s hInL hmZtIn.2.2 hZtL
  have hmZt_t : mZt.timeOf q ≤ 10 ^ 10 * D_T := by dsimp only [mZt, h3Ch_mZt]; linarith only [hmZt.1, hS1_DT, hHQJW_DT, hW_DT, hW1_pos]
  have hmZt_s : mZt.spaceOf q ≤ 10 ^ 10 * D_S := by dsimp only [mZt, h3Ch_mZt]; linarith only [hmZt.2, hS1_DS, hHQJW_DS, hW_DS, hW1_pos]
  -- `2 * h`, `range`, `zip`, `scanMap`:
  have h1L : (natEnc 1).length ≤ W := by rw [natEnc_length]; have : (1 : ℕ).size = 1 := rfl; rw [this]; omega
  have hmOne := tm_const_ts (pairBitEnc h3NearChanCtxEnc natEnc) natEnc 1 q hInL h1L
  have hmOne_t : mOne.timeOf q ≤ 10 ^ 6 * D_T := by dsimp only [mOne, h3Ch_mOne]; linarith only [hmOne.1, hS1_DT, hW_DT, hW1_pos]
  have hmOne_s : mOne.spaceOf q ≤ 10 ^ 6 * D_S := by dsimp only [mOne, h3Ch_mOne]; linarith only [hmOne.2, hS1_DS, hW_DS, hW1_pos]
  have hmEp1In := tm_pair_ts mE mOne q hmE_t hmE_s hmOne_t hmOne_s hInL hH.he_W h1L
  have hmEp1In_t : (TM2Spec.pair mE mOne).timeOf q ≤ 10 ^ 8 * D_T := by linarith only [hmEp1In.1, hS1_DT, hW_DT, hW1_pos]
  have hmEp1In_s : (TM2Spec.pair mE mOne).spaceOf q ≤ 10 ^ 8 * D_S := by linarith only [hmEp1In.2.1, hS1_DS, hW_DS, hW1_pos]
  have hEp1L : (natEnc (e + 1)).length ≤ 2 * W := by have := natEnc_length_add_le e 1; have := hH.he_W; omega
  have hAdd1_t : tmNatAdd.timeOf (e, 1) ≤ 200 * W := by have h0 := tmNatAdd_timeOf_le (e, 1); dsimp only at h0; have := hH.he_W; omega
  have hAdd1_s : tmNatAdd.spaceOf (e, 1) ≤ 50 * W := by have h0 := tmNatAdd_spaceOf_le (e, 1); dsimp only at h0; have := hH.he_W; omega
  have hmEp1 := tm_comp_ts (TM2Spec.pair mE mOne) tmNatAdd q hmEp1In_t hmEp1In_s hAdd1_t hAdd1_s hInL hmEp1In.2.2 hEp1L
  have hmEp1_t : mEp1.timeOf q ≤ 3 * 10 ^ 8 * D_T := by dsimp only [mEp1, h3Ch_mEp1]; linarith only [hmEp1.1, hS1_DT, hW_DT, hW1_pos]
  have hmEp1_s : mEp1.spaceOf q ≤ 3 * 10 ^ 8 * D_S := by dsimp only [mEp1, h3Ch_mEp1]; linarith only [hmEp1.2, hS1_DS, hW_DS, hW1_pos]
  have hm2HIn := tm_pair_ts mEp1 mOne q hmEp1_t hmEp1_s hmOne_t hmOne_s hInL hEp1L h1L
  have hm2HIn_t : (TM2Spec.pair mEp1 mOne).timeOf q ≤ 10 ^ 9 * D_T := by linarith only [hm2HIn.1, hS1_DT, hW_DT, hW1_pos]
  have hm2HIn_s : (TM2Spec.pair mEp1 mOne).spaceOf q ≤ 10 ^ 9 * D_S := by linarith only [hm2HIn.2.1, hS1_DS, hW_DS, hW1_pos]
  have hShL_t : tmNatShiftL.timeOf (e + 1, 1) ≤ 10 ^ 6 * D_T := by
    have h0 := tmNatShiftL_timeOf_le (e + 1, 1); dsimp only at h0
    have heW : e ≤ W := by rw [natEnc_length, Nat.size_pow] at h2eL; omega
    linarith only [h0, heW, hEp1L, h1L, hW_DT, hW1_pos]
  have hShL_s : tmNatShiftL.spaceOf (e + 1, 1) ≤ 10 ^ 5 * D_S := by
    have h0 := tmNatShiftL_spaceOf_le (e + 1, 1); dsimp only at h0
    have heW : e ≤ W := by rw [natEnc_length, Nat.size_pow] at h2eL; omega
    linarith only [h0, heW, hEp1L, h1L, hW_DS, hW1_pos]
  have h2hL' : (natEnc (1 * 2 ^ (e + 1))).length ≤ 2 * W := by
    have : 1 * 2 ^ (e + 1) = 2 * h := by rw [pow_succ]; ring
    rw [this]; exact h2hL
  have hm2H_raw := tm_comp_ts (TM2Spec.pair mEp1 mOne) tmNatShiftL q hm2HIn_t hm2HIn_s hShL_t hShL_s hInL hm2HIn.2.2 h2hL'
  have hm2H_t : m2H.timeOf q ≤ 3 * 10 ^ 9 * D_T := by
    dsimp only [m2H, h3Ch_m2H]; rw [tmSpecCongr_timeOf]; linarith only [hm2H_raw.1, hS1_DT, hW_DT, hW1_pos]
  have hm2H_s : m2H.spaceOf q ≤ 3 * 10 ^ 9 * D_S := by
    dsimp only [m2H, h3Ch_m2H]; rw [tmSpecCongr_spaceOf]; linarith only [hm2H_raw.2, hS1_DS, hW_DS, hW1_pos]
  have hrng_b := hCrng (2 * h) trivial; dsimp only at hrng_b
  have hrng_t : tmRange.timeOf (2 * h) ≤ 10 * D_T := by
    have h1 : (2 * h + 1) * ((natEnc (2 * h)).length + 1) ≤ 10 * (h * W) := by
      have ha := Nat.mul_le_mul (by omega : 2 * h + 1 ≤ 3 * h) (by omega : (natEnc (2 * h)).length + 1 ≤ 3 * W)
      have h9 : 3 * h * (3 * W) = 9 * (h * W) := by ring
      omega
    have h1' : (2 * h + 1) * ((natEnc (2 * h)).length + 1) ≤ 10 * Ttot := by linarith only [h1, hHW_HQJW, hHQJW_T]
    have h2 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) h1'
    have h3 : C0 * (10 * Ttot) = 10 * D_T := by dsimp only [D_T]; ring
    linarith only [hrng_b.1, h2, h3]
  have hrng_s : tmRange.spaceOf (2 * h) ≤ 10 * D_S := by
    have h1 : (2 * h + 1) * ((natEnc (2 * h)).length + 1) ≤ 10 * (h * W) := by
      have ha := Nat.mul_le_mul (by omega : 2 * h + 1 ≤ 3 * h) (by omega : (natEnc (2 * h)).length + 1 ≤ 3 * W)
      have h9 : 3 * h * (3 * W) = 9 * (h * W) := by ring
      omega
    have h1' : (2 * h + 1) * ((natEnc (2 * h)).length + 1) ≤ 10 * BS := by linarith only [h1, hHW_HQJW, hHQJW_S]
    have h2 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) h1'
    have h3 : C0 * (10 * BS) = 10 * D_S := by dsimp only [D_S]; ring
    linarith only [hrng_b.2.1, h2, h3]
  have hmRng := tm_comp_ts m2H tmRange q hm2H_t hm2H_s hrng_t hrng_s hInL h2hL hRngL
  have hmRng_t : mRng.timeOf q ≤ 10 ^ 10 * D_T := by dsimp only [mRng, h3Ch_mRng]; linarith only [hmRng.1, hS1_DT, hHQJW_DT, hHW_HQJW, hW_DT, hW1_pos]
  have hmRng_s : mRng.spaceOf q ≤ 10 ^ 10 * D_S := by dsimp only [mRng, h3Ch_mRng]; linarith only [hmRng.2, hS1_DS, hHQJW_DS, hHW_HQJW, hW_DS, hW1_pos]
  have hmItemsIn := tm_pair_ts mRng mZt q hmRng_t hmRng_s hmZt_t hmZt_s hInL hRngL hZtL
  have hmItemsIn_t : (TM2Spec.pair mRng mZt).timeOf q ≤ 5 * 10 ^ 10 * D_T := by linarith only [hmItemsIn.1, hS1_DT, hHQJW_DT, hHW_HQJW, hW_DT, hW1_pos]
  have hmItemsIn_s : (TM2Spec.pair mRng mZt).spaceOf q ≤ 5 * 10 ^ 10 * D_S := by linarith only [hmItemsIn.2.1, hS1_DS, hHQJW_DS, hHW_HQJW, hW_DS, hW1_pos]
  have hZip_t : (tmZipList natEnc fxListListEnc).timeOf (List.range (2 * h), Zt) ≤ 200 * (2 * 10 ^ 4 * (h * Q * J * W) + 2) := by
    have h0 := tmZipList_timeOf_le natEnc fxListListEnc (List.range (2 * h), Zt); dsimp only at h0
    have hp := pairBitEnc_length (listBitEnc natEnc) (listBitEnc fxListListEnc) (List.range (2 * h), Zt); omega
  have hZip_s : (tmZipList natEnc fxListListEnc).spaceOf (List.range (2 * h), Zt) ≤ 40 * (2 * 10 ^ 4 * (h * Q * J * W) + 2) := by
    have h0 := tmZipList_spaceOf_le natEnc fxListListEnc (List.range (2 * h), Zt); dsimp only at h0
    have hp := pairBitEnc_length (listBitEnc natEnc) (listBitEnc fxListListEnc) (List.range (2 * h), Zt); omega
  have hmItems := tm_comp_ts (TM2Spec.pair mRng mZt) (tmZipList natEnc fxListListEnc) q hmItemsIn_t hmItemsIn_s hZip_t hZip_s hInL hmItemsIn.2.2 hItemsL
  have hmItems_t : mItems.timeOf q ≤ 2 * 10 ^ 11 * D_T := by dsimp only [mItems, h3Ch_mItems]; linarith only [hmItems.1, hS1_DT, hHQJW_DT, hHW_HQJW, hW_DT, hW1_pos]
  have hmItems_s : mItems.spaceOf q ≤ 2 * 10 ^ 11 * D_S := by dsimp only [mItems, h3Ch_mItems]; linarith only [hmItems.2, hS1_DS, hHQJW_DS, hHW_HQJW, hW_DS, hW1_pos]
  have hmCpYI := tm_pair_ts mCp mYI q hmCp_t hmCp_s hmYI_t hmYI_s hInL hCpL hH.hyI_W
  have hmCpYI_t : (TM2Spec.pair mCp mYI).timeOf q ≤ 10 ^ 9 * D_T := by linarith only [hmCpYI.1, hS1_DT, hW_DT, hW1_pos]
  have hmCpYI_s : (TM2Spec.pair mCp mYI).spaceOf q ≤ 10 ^ 9 * D_S := by linarith only [hmCpYI.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmWCtx := tm_pair_ts (TM2Spec.pair mCp mYI) mL2Om q hmCpYI_t hmCpYI_s hmL2Om_t hmL2Om_s hInL hmCpYI.2.2 hL2OmL
  have hmWCtx_t : mWCtx.timeOf q ≤ 3 * 10 ^ 9 * D_T := by dsimp only [mWCtx, h3Ch_mWCtx]; linarith only [hmWCtx.1, hS1_DT, hW_DT, hW1_pos]
  have hmWCtx_s : mWCtx.spaceOf q ≤ 3 * 10 ^ 9 * D_S := by dsimp only [mWCtx, h3Ch_mWCtx]; linarith only [hmWCtx.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmVecsIn := tm_pair_ts mWCtx mItems q hmWCtx_t hmWCtx_s hmItems_t hmItems_s hInL hWCtxL hItemsL
  have hmVecsIn_t : (TM2Spec.pair mWCtx mItems).timeOf q ≤ 6 * 10 ^ 11 * D_T := by linarith only [hmVecsIn.1, hS1_DT, hHQJW_DT, hW_DT, hW1_pos]
  have hmVecsIn_s : (TM2Spec.pair mWCtx mItems).spaceOf q ≤ 6 * 10 ^ 11 * D_S := by linarith only [hmVecsIn.2.1, hS1_DS, hHQJW_DS, hW_DS, hW1_pos]
  have hVecs_t : (tmListScanMap h3ChanWCtxEnc h3ChanWItemEnc (listBitEnc boolBitEnc)
      (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) (tmH3NearChanWStep M)).timeOf (wctx, items) ≤ 10 ^ 9 * D_T := by
    have h1 := hScan.1; rw [hItems_len] at h1
    have h2 : 2 * h * (14 * W) = 28 * (h * W) := by ring
    have h3 : h * c + h ≤ (h * c + numW1 + W) + h * W := by
      have hb : h ≤ h * W := Nat.le_mul_of_pos_right h hW1_pos
      omega
    have hh_le : h ≤ h * W := Nat.le_mul_of_pos_right h hW1_pos
    linarith only [h1, h2, h3, hh_le, hScan_sum, hHW_HQJW, hHQJW_DT, hHCW_DT, hW_DT, hW1_pos]
  have hVecs_s : (tmListScanMap h3ChanWCtxEnc h3ChanWItemEnc (listBitEnc boolBitEnc)
      (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) (tmH3NearChanWStep M)).spaceOf (wctx, items) ≤ 10 ^ 9 * D_S := by
    have h1 := hScan.2
    have h2 : h * c + h ≤ h * c + h * W := by
      have hb : h ≤ h * W := Nat.le_mul_of_pos_right h hW1_pos
      omega
    dsimp only [D_S] at hHQJW_DS hHCW_DS hW_DS ⊢
    linarith only [h1, h2, hHW_HQJW, hHQJW_DS, hHCW_DS, hW_DS, hW1_pos]
  have hVecsOutL : (listBitEnc (listBitEnc boolBitEnc) (listScanMap (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) wctx items)).length ≤
      100 * (h * c + h) := by rw [listScanMap_constState_eq (g := h3NearChanWStepFn)]; exact hVecsL
  have hmVecs := tm_comp_ts (TM2Spec.pair mWCtx mItems) (tmListScanMap h3ChanWCtxEnc h3ChanWItemEnc (listBitEnc boolBitEnc)
      (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) (tmH3NearChanWStep M)) q
    hmVecsIn_t hmVecsIn_s hVecs_t hVecs_s hInL hmVecsIn.2.2 hVecsOutL
  have hmVecs_t : mVecs.timeOf q ≤ 2 * 10 ^ 12 * D_T := by dsimp only [mVecs, h3Ch_mVecs]; linarith only [hmVecs.1, hS1_DT, hHQJW_DT, hhc_DT, hh_DT, hW_DT, hW1_pos]
  have hmVecs_s : mVecs.spaceOf q ≤ 2 * 10 ^ 12 * D_S := by dsimp only [mVecs, h3Ch_mVecs]; linarith only [hmVecs.2, hS1_DS, hHQJW_DS, hhc_DS, hh_DS, hW_DS, hW1_pos]
  -- `mW1`, `m2W1`, `mC`, `mFold`, `mYI2`, `mDiff`, `mShift`, `mNumW1`, `tmBoolClipPad`:
  have hw1_b := hCw1 cp trivial; dsimp only at hw1_b
  have hw1_t : tmCpW1.timeOf cp ≤ 2 * D_T := by
    have := Nat.mul_le_mul (show Cw1 ≤ C0 by dsimp only [C0]; omega) (show (convParamsEnc cp).length + 1 ≤ 2 * Ttot by linarith only [hCpL, hW_T, hW1_pos])
    dsimp only [D_T]; linarith only [hw1_b.1, this]
  have hw1_s : tmCpW1.spaceOf cp ≤ 2 * D_S := by
    have := Nat.mul_le_mul (show Cw1 ≤ C0 by dsimp only [C0]; omega) (show (convParamsEnc cp).length + 1 ≤ 2 * BS by linarith only [hCpL, hW_S, hW1_pos])
    dsimp only [D_S]; linarith only [hw1_b.2.1, this]
  have hmW1 := tm_comp_ts mCp tmCpW1 q hmCp_t hmCp_s hw1_t hw1_s hInL hCpL hW1L
  have hmW1_t : mW1.timeOf q ≤ 10 ^ 8 * D_T := by dsimp only [mW1, h3Ch_mW1]; linarith only [hmW1.1, hS1_DT, hW_DT, hW1_pos]
  have hmW1_s : mW1.spaceOf q ≤ 10 ^ 8 * D_S := by dsimp only [mW1, h3Ch_mW1]; linarith only [hmW1.2, hS1_DS, hW_DS, hW1_pos]
  have hm2W1In := tm_pair_ts mW1 mW1 q hmW1_t hmW1_s hmW1_t hmW1_s hInL hW1L hW1L
  have hm2W1In_t : (TM2Spec.pair mW1 mW1).timeOf q ≤ 5 * 10 ^ 8 * D_T := by linarith only [hm2W1In.1, hS1_DT, hW_DT, hW1_pos]
  have hm2W1In_s : (TM2Spec.pair mW1 mW1).spaceOf q ≤ 5 * 10 ^ 8 * D_S := by linarith only [hm2W1In.2.1, hS1_DS, hW_DS, hW1_pos]
  have h2W1L : (natEnc (W1 + W1)).length ≤ 2 * W := by have := natEnc_length_add_le W1 W1; dsimp only [W1] at this ⊢; omega
  have hAddW_t : tmNatAdd.timeOf (W1, W1) ≤ 200 * W := by have h0 := tmNatAdd_timeOf_le (W1, W1); dsimp only [W1] at h0 ⊢; omega
  have hAddW_s : tmNatAdd.spaceOf (W1, W1) ≤ 50 * W := by have h0 := tmNatAdd_spaceOf_le (W1, W1); dsimp only [W1] at h0 ⊢; omega
  have hm2W1 := tm_comp_ts (TM2Spec.pair mW1 mW1) tmNatAdd q hm2W1In_t hm2W1In_s hAddW_t hAddW_s hInL hm2W1In.2.2 h2W1L
  have hm2W1_t : m2W1.timeOf q ≤ 2 * 10 ^ 9 * D_T := by dsimp only [m2W1, h3Ch_m2W1]; linarith only [hm2W1.1, hS1_DT, hW_DT, hW1_pos]
  have hm2W1_s : m2W1.spaceOf q ≤ 2 * 10 ^ 9 * D_S := by dsimp only [m2W1, h3Ch_m2W1]; linarith only [hm2W1.2, hS1_DS, hW_DS, hW1_pos]
  have hmCIn := tm_pair_ts mL2 m2W1 q hmL2_t hmL2_s hm2W1_t hm2W1_s hInL hH.hL2_W h2W1L
  have hmCIn_t : (TM2Spec.pair mL2 m2W1).timeOf q ≤ 5 * 10 ^ 9 * D_T := by linarith only [hmCIn.1, hS1_DT, hW_DT, hW1_pos]
  have hmCIn_s : (TM2Spec.pair mL2 m2W1).spaceOf q ≤ 5 * 10 ^ 9 * D_S := by linarith only [hmCIn.2.1, hS1_DS, hW_DS, hW1_pos]
  have hDivC := hCdiv (L2, W1 + W1) trivial; dsimp only at hDivC
  have hDivC_t : tmNatDiv.timeOf (L2, W1 + W1) ≤ 20 * D_T := by
    have h1 : ((natEnc L2).length + (natEnc (W1 + W1)).length + 1) ^ 2 ≤ (4 * W) ^ 2 :=
      Nat.pow_le_pow_left (by have := hH.hL2_W; omega) 2
    have h2 : (4 * W) ^ 2 = 16 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (show ((natEnc L2).length + (natEnc (W1 + W1)).length + 1) ^ 2 ≤ 16 * Ttot by linarith only [h1, h2, hW2_T])
    dsimp only [D_T]; linarith only [hDivC.1, h3]
  have hDivC_s : tmNatDiv.spaceOf (L2, W1 + W1) ≤ 10 * D_S := by
    have hle : (natEnc L2).length + (natEnc (W1 + W1)).length + 1 ≤ 4 * BS := by
      linarith only [hH.hL2_W, h2W1L, hW_S, hW1_pos]
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) hle
    dsimp only [D_S]; linarith only [hDivC.2.1, h1]
  have hmC := tm_comp_ts (TM2Spec.pair mL2 m2W1) tmNatDiv q hmCIn_t hmCIn_s hDivC_t hDivC_s hInL hmCIn.2.2 hcL
  have hmC_t : mC.timeOf q ≤ 2 * 10 ^ 10 * D_T := by dsimp only [mC, h3Ch_mC]; linarith only [hmC.1, hS1_DT, hW_DT, hW1_pos]
  have hmC_s : mC.spaceOf q ≤ 2 * 10 ^ 10 * D_S := by dsimp only [mC, h3Ch_mC]; linarith only [hmC.2, hS1_DS, hW_DS, hW1_pos]
  have hmFoldIn := tm_pair_ts mC mVecs q hmC_t hmC_s hmVecs_t hmVecs_s hInL hcL hVecsOutL
  have hmFoldIn_t : (TM2Spec.pair mC mVecs).timeOf q ≤ 6 * 10 ^ 12 * D_T := by linarith only [hmFoldIn.1, hS1_DT, hhc_DT, hh_DT, hW_DT, hW1_pos]
  have hmFoldIn_s : (TM2Spec.pair mC mVecs).spaceOf q ≤ 6 * 10 ^ 12 * D_S := by linarith only [hmFoldIn.2.1, hS1_DS, hhc_DS, hh_DS, hW_DS, hW1_pos]
  have hFold_t' : tmRollingFold4Chunks.timeOf (c, listScanMap (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) wctx items) ≤ 20 * D_T := by
    rw [listScanMap_constState_eq (g := h3NearChanWStepFn)]; exact hFold_t
  have hFold_s' : tmRollingFold4Chunks.spaceOf (c, listScanMap (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) wctx items) ≤ 10 * D_S := by
    rw [listScanMap_constState_eq (g := h3NearChanWStepFn)]; exact hFold_s
  have hFoldOutL' : (listBitEnc boolBitEnc (rollingFold4ChunksFn (c, listScanMap (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) wctx items))).length ≤
      20 * (h * c + 1) := by rw [listScanMap_constState_eq (g := h3NearChanWStepFn)]; exact hFoldL
  have hmFold := tm_comp_ts (TM2Spec.pair mC mVecs) tmRollingFold4Chunks q hmFoldIn_t hmFoldIn_s hFold_t' hFold_s' hInL hmFoldIn.2.2 hFoldOutL'
  have hmFold_t : mFold.timeOf q ≤ 2 * 10 ^ 13 * D_T := by dsimp only [mFold, h3Ch_mFold]; linarith only [hmFold.1, hS1_DT, hhc_DT, hh_DT, hW_DT, hW1_pos]
  have hmFold_s : mFold.spaceOf q ≤ 2 * 10 ^ 13 * D_S := by dsimp only [mFold, h3Ch_mFold]; linarith only [hmFold.2, hS1_DS, hhc_DS, hh_DS, hW_DS, hW1_pos]
  have hYI2L : (natEnc (yI / 2)).length ≤ W := le_trans (natEnc_length_div_le yI 2) hH.hyI_W
  have hShR_t : tmNatShiftR1.timeOf yI ≤ 50 * W := by have h0 := tmNatShiftR1_timeOf_le yI; have := hH.hyI_W; omega
  have hShR_s : tmNatShiftR1.spaceOf yI ≤ 50 * W := by have h0 := tmNatShiftR1_spaceOf_le yI; have := hH.hyI_W; omega
  have hmYI2 := tm_comp_ts mYI tmNatShiftR1 q hmYI_t hmYI_s hShR_t hShR_s hInL hH.hyI_W hYI2L
  have hmYI2_t : mYI2.timeOf q ≤ 10 ^ 9 * D_T := by dsimp only [mYI2, h3Ch_mYI2]; linarith only [hmYI2.1, hS1_DT, hW_DT, hW1_pos]
  have hmYI2_s : mYI2.spaceOf q ≤ 10 ^ 9 * D_S := by dsimp only [mYI2, h3Ch_mYI2]; linarith only [hmYI2.2, hS1_DS, hW_DS, hW1_pos]
  have hmDiffIn := tm_pair_ts mX mYI2 q hmX_t hmX_s hmYI2_t hmYI2_s hInL hH.hX_W hYI2L
  have hmDiffIn_t : (TM2Spec.pair mX mYI2).timeOf q ≤ 3 * 10 ^ 9 * D_T := by linarith only [hmDiffIn.1, hS1_DT, hW_DT, hW1_pos]
  have hmDiffIn_s : (TM2Spec.pair mX mYI2).spaceOf q ≤ 3 * 10 ^ 9 * D_S := by linarith only [hmDiffIn.2.1, hS1_DS, hW_DS, hW1_pos]
  have hDiffL : (natEnc (X - yI / 2)).length ≤ W := le_trans (natEnc_length_mono (Nat.sub_le X _)) hH.hX_W
  have hSub_t : tmNatSub.timeOf (X, yI / 2) ≤ 200 * W := by have h0 := tmNatSub_timeOf_le (X, yI / 2); dsimp only at h0; have := hH.hX_W; omega
  have hSub_s : tmNatSub.spaceOf (X, yI / 2) ≤ 50 * W := by have h0 := tmNatSub_spaceOf_le (X, yI / 2); dsimp only at h0; have := hH.hX_W; omega
  have hmDiff := tm_comp_ts (TM2Spec.pair mX mYI2) tmNatSub q hmDiffIn_t hmDiffIn_s hSub_t hSub_s hInL hmDiffIn.2.2 hDiffL
  have hmDiff_t : mDiff.timeOf q ≤ 10 ^ 10 * D_T := by dsimp only [mDiff, h3Ch_mDiff]; linarith only [hmDiff.1, hS1_DT, hW_DT, hW1_pos]
  have hmDiff_s : mDiff.spaceOf q ≤ 10 ^ 10 * D_S := by dsimp only [mDiff, h3Ch_mDiff]; linarith only [hmDiff.2, hS1_DS, hW_DS, hW1_pos]
  have hmShiftIn := tm_pair_ts mDiff mW1 q hmDiff_t hmDiff_s hmW1_t hmW1_s hInL hDiffL hW1L
  have hmShiftIn_t : (TM2Spec.pair mDiff mW1).timeOf q ≤ 3 * 10 ^ 10 * D_T := by linarith only [hmShiftIn.1, hS1_DT, hW_DT, hW1_pos]
  have hmShiftIn_s : (TM2Spec.pair mDiff mW1).spaceOf q ≤ 3 * 10 ^ 10 * D_S := by linarith only [hmShiftIn.2.1, hS1_DS, hW_DS, hW1_pos]
  have hDivSh := hCdiv (X - yI / 2, W1) trivial; dsimp only at hDivSh
  have hDivSh_t : tmNatDiv.timeOf (X - yI / 2, W1) ≤ 20 * D_T := by
    have h1 : ((natEnc (X - yI / 2)).length + (natEnc W1).length + 1) ^ 2 ≤ (3 * W) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [W1]; omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (show ((natEnc (X - yI / 2)).length + (natEnc W1).length + 1) ^ 2 ≤ 9 * Ttot by linarith only [h1, h2, hW2_T])
    dsimp only [D_T]; linarith only [hDivSh.1, h3]
  have hDivSh_s : tmNatDiv.spaceOf (X - yI / 2, W1) ≤ 10 * D_S := by
    have hle : (natEnc (X - yI / 2)).length + (natEnc W1).length + 1 ≤ 3 * BS := by
      dsimp only [W1]; linarith only [hDiffL, hW1L, hW_S, hW1_pos]
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) hle
    dsimp only [D_S]; linarith only [hDivSh.2.1, h1]
  have hmShift := tm_comp_ts (TM2Spec.pair mDiff mW1) tmNatDiv q hmShiftIn_t hmShiftIn_s hDivSh_t hDivSh_s hInL hmShiftIn.2.2 hShiftL
  have hmShift_t : mShift.timeOf q ≤ 10 ^ 11 * D_T := by dsimp only [mShift, h3Ch_mShift]; linarith only [hmShift.1, hS1_DT, hW_DT, hW1_pos]
  have hmShift_s : mShift.spaceOf q ≤ 10 ^ 11 * D_S := by dsimp only [mShift, h3Ch_mShift]; linarith only [hmShift.2, hS1_DS, hW_DS, hW1_pos]
  have hmNumIn := tm_pair_ts mL mW1 q hmL_t hmL_s hmW1_t hmW1_s hInL hH.hL_W hW1L
  have hmNumIn_t : (TM2Spec.pair mL mW1).timeOf q ≤ 10 ^ 9 * D_T := by linarith only [hmNumIn.1, hS1_DT, hW_DT, hW1_pos]
  have hmNumIn_s : (TM2Spec.pair mL mW1).spaceOf q ≤ 10 ^ 9 * D_S := by linarith only [hmNumIn.2.1, hS1_DS, hW_DS, hW1_pos]
  have hDivN := hCdiv (L, W1) trivial; dsimp only at hDivN
  have hDivN_t : tmNatDiv.timeOf (L, W1) ≤ 20 * D_T := by
    have h1 : ((natEnc L).length + (natEnc W1).length + 1) ^ 2 ≤ (3 * W) ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [W1]; linarith only [hH.hL_W, hW1L, hW1_pos]) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (show ((natEnc L).length + (natEnc W1).length + 1) ^ 2 ≤ 9 * Ttot by linarith only [h1, h2, hW2_T])
    dsimp only [D_T]; linarith only [hDivN.1, h3]
  have hDivN_s : tmNatDiv.spaceOf (L, W1) ≤ 10 * D_S := by
    have hle : (natEnc L).length + (natEnc W1).length + 1 ≤ 3 * BS := by
      dsimp only [W1]; linarith only [hH.hL_W, hW1L, hW_S, hW1_pos]
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) hle
    dsimp only [D_S]; linarith only [hDivN.2.1, h1]
  have hmNum := tm_comp_ts (TM2Spec.pair mL mW1) tmNatDiv q hmNumIn_t hmNumIn_s hDivN_t hDivN_s hInL hmNumIn.2.2 hNumW1L
  have hmNum_t : mNumW1.timeOf q ≤ 3 * 10 ^ 9 * D_T := by dsimp only [mNumW1, h3Ch_mNumW1]; linarith only [hmNum.1, hS1_DT, hW_DT, hW1_pos]
  have hmNum_s : mNumW1.spaceOf q ≤ 3 * 10 ^ 9 * D_S := by dsimp only [mNumW1, h3Ch_mNumW1]; linarith only [hmNum.2, hS1_DS, hW_DS, hW1_pos]
  have hmShN := tm_pair_ts mShift mNumW1 q hmShift_t hmShift_s hmNum_t hmNum_s hInL hShiftL hNumW1L
  have hmShN_t : (TM2Spec.pair mShift mNumW1).timeOf q ≤ 3 * 10 ^ 11 * D_T := by linarith only [hmShN.1, hS1_DT, hW_DT, hW1_pos]
  have hmShN_s : (TM2Spec.pair mShift mNumW1).spaceOf q ≤ 3 * 10 ^ 11 * D_S := by linarith only [hmShN.2.1, hS1_DS, hW_DS, hW1_pos]
  have hmClipIn := tm_pair_ts (TM2Spec.pair mShift mNumW1) mFold q hmShN_t hmShN_s hmFold_t hmFold_s hInL hmShN.2.2 hFoldOutL'
  have hmClipIn_t : (TM2Spec.pair (TM2Spec.pair mShift mNumW1) mFold).timeOf q ≤ 5 * 10 ^ 13 * D_T := by linarith only [hmClipIn.1, hS1_DT, hhc_DT, hW_DT, hW1_pos]
  have hmClipIn_s : (TM2Spec.pair (TM2Spec.pair mShift mNumW1) mFold).spaceOf q ≤ 5 * 10 ^ 13 * D_S := by linarith only [hmClipIn.2.1, hS1_DS, hhc_DS, hW_DS, hW1_pos]
  have hClip_t' : tmBoolClipPad.timeOf ((shift, numW1), rollingFold4ChunksFn (c, listScanMap (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) wctx items)) ≤ 20 * D_T := by
    rw [listScanMap_constState_eq (g := h3NearChanWStepFn)]; exact hClip_t
  have hClip_s' : tmBoolClipPad.spaceOf ((shift, numW1), rollingFold4ChunksFn (c, listScanMap (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) wctx items)) ≤ 20 * D_S := by
    rw [listScanMap_constState_eq (g := h3NearChanWStepFn)]; exact hClip_s
  have hOutL' : (listBitEnc boolBitEnc (stage4ClipPadFn ((shift, numW1), rollingFold4ChunksFn (c, listScanMap (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) wctx items)))).length ≤
      4 * numW1 + 2 := by rw [listScanMap_constState_eq (g := h3NearChanWStepFn)]; exact hOutL
  have hmAll := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mShift mNumW1) mFold) tmBoolClipPad q hmClipIn_t hmClipIn_s hClip_t' hClip_s' hInL hmClipIn.2.2 hOutL'
  have hdistT : 10 ^ 15 * C0 * Ttot = 10 ^ 15 * D_T := by dsimp only [D_T]; ring
  have hdistS : 10 ^ 15 * C0 * BS = 10 ^ 15 * D_S := by dsimp only [D_S]; ring
  have hEqT : (tmH3NearChannel M).timeOf q = (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mShift mNumW1) mFold) tmBoolClipPad).timeOf q := by
    unfold tmH3NearChannel; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmH3NearChannel M).spaceOf q = (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mShift mNumW1) mFold) tmBoolClipPad).spaceOf q := by
    unfold tmH3NearChannel; exact tmSpecCongr_spaceOf _ _ q
  refine ⟨?_, ?_, hOut_len, hOutL⟩
  · rw [hEqT]; linarith only [hmAll.1, hdistT, hS1_DT, hHQJW_DT, hHCW_DT, hW_DT, hhc_DT, hnum_DT, hh_DT, hHW_HQJW, hW1_pos]
  · rw [hEqS]; linarith only [hmAll.2, hdistS, hS1_DS, hHQJW_DS, hHCW_DS, hNumW1_DS, hW_DS, hhc_DS, hh_DS, hHW_HQJW, hW1_pos]

/-! ## Section 4: Top-Level `tmH3NearOffDiag_bounds` -/

attribute [local irreducible] omegaOfCp h3DyadicStage1Fn h3NearCompanionFn h3NearChannelFn
  dyadicStage2FastFn stage3Fn stage4CompanionFn stage4ChannelFn

set_option maxHeartbeats 1200000 in
/-- **Master Time & Working Space Bounds for `tmH3NearOffDiag M`:**
Under `H3DyadicSizeHyp cp X L yI e L2 W ρ1 ρ3` and `T_in.length = (L / cpW1 cp) * cpB1 cp`,
`tmH3NearOffDiag M` runs in `O(h3NearBT ...)` time and `O(h3NearBS ...)` working space,
matching the near-diagonal analysis of Section 4.3 of `Paper/main.tex` with zero extra `h` factor on Stage 2 polynomial multiplication. -/
theorem tmH3NearOffDiag_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L yI e L2 W ρ1 ρ3 : ℕ) (T_in : FlatSyndromeTape),
      H3DyadicSizeHyp cp X L yI e L2 W ρ1 ρ3 →
      T_in.length = (L / cpW1 cp) * cpB1 cp →
      let inp : H3NearIn := (T_in, ((cp, (X, (L, yI))), (e, L2)))
      let out := h3NearOffDiagFn inp
      (tmH3NearOffDiag M).timeOf inp ≤ C * h3NearBT M cp X L yI e L2 W ρ1 ρ3 ∧
      (tmH3NearOffDiag M).spaceOf inp ≤ C * h3NearBS M cp X L yI e L2 W ρ1 ρ3 ∧
      (listBitEnc boolBitEnc out.1).length ≤ 4 * (cpB1 cp * (L / cpW1 cp)) + 2 ∧
      (listBitEnc natEnc out.2).length ≤ 16 * ((h3NearNumBad cp X L yI e L2 + 2 * 2 ^ e + 1) * (cpB2 cp + 1) * W) := by
  obtain ⟨Cs12, _, hCs12⟩ := h3Dyadic_s12_bundle M
  obtain ⟨Ccmp, hCcmp⟩ := tmH3NearCompanion_bounds M
  obtain ⟨Cch, hCch⟩ := tmH3NearChannel_bounds M
  obtain ⟨Cw1, hCw1⟩ := isLinM_tmCpW1
  obtain ⟨Cb1, hCb1⟩ := isLinM_tmCpB1
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten boolBitEnc
  obtain ⟨Ctr, hCtr⟩ := hasTSOOn_tmFloydTransposeTyped boolBitEnc false M
  obtain ⟨Cxor, hCxor⟩ := isLinM_tmXorBoolLists
  set C0 := Cs12 + Ccmp + Cch + Cw1 + Cb1 + Crng + Cdiv + Cfl + Ctr + Cxor + 100
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 14 * C0, fun cp X L yI e L2 W ρ1 ρ3 T_in hH hTin => ?_⟩
  dsimp only
  set inp : H3NearIn := (T_in, ((cp, (X, (L, yI))), (e, L2)))
  set ω := omegaOfCp cp
  set s1In : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
  set s1Out := h3DyadicStage1Fn s1In
  set cctx : H3NearChanCtx := (s1In, s1Out.1)
  set h := 2 ^ e; set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set R4 := cpR4 cp; set J := cpJ cp; set B3 := cpB3 cp
  set numW1 := L / W1; set c := L2 / (W1 + W1); set numW3 := (L2 + L2) / cpW3 cp
  set numBadTot := h3NearNumBad cp X L yI e L2
  set L_out := (natEnc B1).length + (natEnc Q).length + 4
  set TmS1 := mulTimeBound M (3 * J * B3); set TmW := mulTimeBound M (6000 * W)
  set BT := h3NearBT M cp X L yI e L2 W ρ1 ρ3
  set BS := h3NearBS M cp X L yI e L2 W ρ1 ρ3
  set D_T := C0 * BT; set D_S := C0 * BS
  have hh : 1 ≤ h := Nat.one_le_two_pow
  have hJ1 : 1 ≤ J := Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by have := hH.hW_base; omega
  have hW1_pos : 1 ≤ W := by omega
  rcases cp_fields_enc_le cp W (by have := hH.hW_base; omega) with
    ⟨hW1L, hW2L, hQL, hB1L, hB2L, hR2L, hPf2L, hR4L, hPL, hSL, hBL, hB3L, hJL⟩
  have hB12 := hCs12 cp X L yI e L2 W ρ1 ρ3 hH
  dsimp only at hB12
  have hCmp := hCcmp cp X L yI e L2 W ρ1 ρ3 hH
  dsimp only at hCmp
  have hOmL : (fxComplexEnc ω).length ≤ W := hB12.2.2.1
  have hS1OutL : (dyadicS1OutEnc s1Out).length ≤ 10 ^ 4 * (h * (ρ3 + 1) * J * W) := hB12.2.2.2.2.2.2.1
  -- Key budget dominators
  have hS1_dom : h * (ρ3 + 1) * J * W ≤ BS := by
    have h0 : h * (ρ3 + 1) * J * W = h * ((ρ3 + 1) * J) * W := by ring
    rw [h0]; dsimp only [BS, h3NearBS, h, J]
    have h1 : 2 ^ e * ((ρ3 + 1) * cpJ cp) * W ≤
        2 ^ e * ((ρ3 + 1) * cpJ cp + cpQ cp * cpJ cp + (L2.sqrt + 3) + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left (2 ^ e) (by simp only [Nat.add_assoc]; exact Nat.le_add_right _ _))
    omega
  have hS1_B1_domT : (B1 + 1) * (h * (ρ3 + 1) * J * W) ≤ BT := by
    have ha : h * (ρ3 + 1) * W ≤ h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) :=
      Nat.mul_le_mul_left _ (by nlinarith only [hW100])
    have hb : 1 * (h * (ρ3 + 1) * W) ≤ (ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) :=
      Nat.mul_le_mul (Nat.succ_pos _) (by omega)
    have hb' : 1 * (h * (ρ3 + 1) * W) ≤ (ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
        e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW :=
      le_trans hb (Nat.le_add_right _ _)
    have hc : h * (ρ3 + 1) * J * W = J * (1 * (h * (ρ3 + 1) * W)) := by ring
    have hd : (B1 + 1) * (h * (ρ3 + 1) * J * W) ≤
        (B1 + 1) * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
          e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) +
          (e + 2) * J * h * Q * W) := by
      rw [hc]; exact Nat.mul_le_mul_left (B1 + 1) (le_trans (Nat.mul_le_mul_left J hb') (Nat.le_add_right _ _))
    dsimp only [BT, h3NearBT, h, W1, Q, B1, J, B3, TmW] at hd ⊢; omega
  have hS1_domT : h * (ρ3 + 1) * J * W ≤ BT :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos B1)) hS1_B1_domT
  have hB1N_S : B1 * numW1 ≤ BS := by dsimp only [BS, h3NearBS, B1, numW1, W1]; omega
  have hB1N_T : B1 * numW1 ≤ BT := by
    have h1 : B1 * numW1 ≤ (B1 * numW1 + TmW) * L_out :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    dsimp only [BT, h3NearBT, B1, numW1, W1, TmW, L_out, Q, numW3] at h1 ⊢; omega
  have hB1L_S : B1 * ((natEnc B1).length + 1) ≤ BS := by dsimp only [BS, h3NearBS, B1]; omega
  have hB1L_T : B1 * ((natEnc B1).length + 1) ≤ 2 * BT := by
    have h1 : (natEnc B1).length + 1 ≤ 2 * W := by dsimp only [B1]; omega
    have h2 : B1 * ((natEnc B1).length + 1) ≤ 2 * ((B1 + 1) * W) := by
      have := Nat.mul_le_mul (by omega : B1 ≤ B1 + 1) h1; linarith only [this]
    have h3 : (B1 + 1) * W ≤ (B1 + 1) * (h * (ρ3 + 1) * J * W) :=
      Nat.mul_le_mul_left (B1 + 1) (Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1))
    have h4 : (B1 + 1) * W ≤ BT := le_trans h3 hS1_B1_domT
    linarith only [h2, h4]
  have hNB_S : (numBadTot + h + 1) * (B2 + 1) * W ≤ BS := by dsimp only [BS, h3NearBS, numBadTot, h, B2]; omega
  have hNB_T : (numBadTot + h + 1) * (B2 + 1) * W ≤ BT := by
    have h1 : (numBadTot + h + 1) * (B2 + 1) * W ≤ (numBadTot + h + 1) * (B2 + 1) * W * (W + (Nat.log 2 (2 * B2 * numBadTot + 1) + 2)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [BT, h3NearBT, numBadTot, h, B2] at h1 ⊢; omega
  have hNB2_le : (numBadTot + 2 * h + 1) * (B2 + 1) * W ≤ 2 * ((numBadTot + h + 1) * (B2 + 1) * W) := by
    have := Nat.mul_le_mul_right W (Nat.mul_le_mul_right (B2 + 1) (by omega : numBadTot + 2 * h + 1 ≤ 2 * (numBadTot + h + 1)))
    linarith only [this]
  have hW_S : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1)) hS1_dom
  have hW_T : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1)) hS1_domT
  have hW2_T : W ^ 2 ≤ BT := by
    have : W ^ 2 ≤ (cpS cp + 1) * W ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [BT, h3NearBT]; omega
  have hS1_DT : h * (ρ3 + 1) * J * W ≤ D_T := le_trans hS1_domT (Nat.le_mul_of_pos_left BT h1_C0)
  have hS1_DS : h * (ρ3 + 1) * J * W ≤ D_S := le_trans hS1_dom (Nat.le_mul_of_pos_left BS h1_C0)
  have hB1N_DT : B1 * numW1 ≤ D_T := le_trans hB1N_T (Nat.le_mul_of_pos_left BT h1_C0)
  have hB1N_DS : B1 * numW1 ≤ D_S := le_trans hB1N_S (Nat.le_mul_of_pos_left BS h1_C0)
  have hNB_DT : (numBadTot + h + 1) * (B2 + 1) * W ≤ D_T := le_trans hNB_T (Nat.le_mul_of_pos_left BT h1_C0)
  have hNB_DS : (numBadTot + h + 1) * (B2 + 1) * W ≤ D_S := le_trans hNB_S (Nat.le_mul_of_pos_left BS h1_C0)
  have hW_DT : W ≤ D_T := le_trans hW_T (Nat.le_mul_of_pos_left BT h1_C0)
  have hW_DS : W ≤ D_S := le_trans hW_S (Nat.le_mul_of_pos_left BS h1_C0)
  -- Encoding sizes
  have hTinL : (listBitEnc boolBitEnc T_in).length ≤ 4 * (B1 * numW1) + 2 := by
    rw [listBitEnc_boolBitEnc_length, hTin, mul_comm numW1 B1]; omega
  have hCpL : (convParamsEnc cp).length ≤ W := by have := hH.hW_base; omega
  have hLYL : (nat2Enc (L, yI)).length ≤ 4 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; have := hH.hL_W; have := hH.hyI_W; omega
  have hXLYL : (nat3Enc (X, (L, yI))).length ≤ 10 * W := by
    dsimp only [nat3Enc]; rw [pairBitEnc_length]; dsimp only; have := hH.hX_W; omega
  have hCpXLYL : (pairBitEnc convParamsEnc nat3Enc (cp, (X, (L, yI)))).length ≤ 15 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hEL2L : (nat2Enc (e, L2)).length ≤ 4 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; have := hH.he_W; have := hH.hL2_W; omega
  have hArgL : (pairBitEnc (pairBitEnc convParamsEnc nat3Enc) nat2Enc inp.2).length ≤ 40 * W := by
    dsimp only [inp]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (h3NearInEnc inp).length ≤ 8 * (B1 * numW1) + 50 * W := by
    have h1 : inp.1 = T_in := rfl
    dsimp only [h3NearInEnc]; rw [pairBitEnc_length, h1]; omega
  have hS1InL : (dyadicS1InEnc s1In).length ≤ 40 * W := by
    have hEL2OmL : (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc) (e, (L2, ω))).length ≤ 8 * W := by
      rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
      have := hH.he_W; have := hH.hL2_W; omega
    dsimp only [dyadicS1InEnc, s1In]; rw [pairBitEnc_length]; dsimp only; omega
  have hOutLL : (pairBitEnc (listBitEnc natEnc) (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc))) s1Out.1).length ≤
      10 ^ 4 * (h * (ρ3 + 1) * J * W) := by
    have h0 := hS1OutL; dsimp only [dyadicS1OutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hCCtxL : (h3NearChanCtxEnc cctx).length ≤ 10 ^ 5 * (h * (ρ3 + 1) * J * W) := by
    dsimp only [h3NearChanCtxEnc, cctx]; rw [pairBitEnc_length]; dsimp only
    have h1 : W ≤ h * (ρ3 + 1) * J * W := Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1)
    omega
  have hNumW1L : (natEnc numW1).length ≤ W := le_trans (natEnc_length_div_le L W1) hH.hL_W
  have hRngB1L : (listBitEnc natEnc (List.range B1)).length ≤ 4 * (B1 * ((natEnc B1).length + 1)) := by
    have h1 := listBitEnc_length_le_uniform natEnc (natEnc B1).length (List.range B1)
      (fun t ht => natEnc_length_mono (le_of_lt (List.mem_range.mp ht)))
    rw [List.length_range] at h1
    have h2 : B1 * (2 * (natEnc B1).length + 2) ≤ B1 * (4 * ((natEnc B1).length + 1)) :=
      Nat.mul_le_mul_left B1 (by omega)
    have h3 : B1 * (4 * ((natEnc B1).length + 1)) = 4 * (B1 * ((natEnc B1).length + 1)) := by ring
    exact le_trans h1 (h3 ▸ h2)
  -- Channel scanMap bounds (`List.range B1`):
  set rows := (List.range B1).map (h3NearChannelFn cctx)
  have hRows_len : rows.length = B1 := by simp [rows]
  have hRows_sub : ∀ r ∈ rows, r.length = numW1 ∧ (listBitEnc boolBitEnc r).length ≤ 4 * numW1 + 2 := fun r hr => by
    rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
    have hc := hCch cp X L yI e L2 W ρ1 ρ3 t hH (List.mem_range.mp ht)
    exact ⟨hc.2.2.1, hc.2.2.2⟩
  have hRowsL : (listBitEnc (listBitEnc boolBitEnc) rows).length ≤ 16 * (B1 * numW1 + B1) := by
    have h1 := listBitEnc_length_le_uniform (listBitEnc boolBitEnc) (4 * numW1 + 2) rows (fun r hr => (hRows_sub r hr).2)
    rw [hRows_len] at h1
    have h2 : B1 * (2 * (4 * numW1 + 2) + 2) = 8 * (B1 * numW1) + 6 * B1 := by ring
    omega
  have hFlat_len : rows.flatten.length = B1 * numW1 := by
    rw [List.length_flatten]
    have h1 : rows.map List.length = List.replicate B1 numW1 := by
      apply List.ext_getElem
      · simp [hRows_len]
      · intro i hi _; simp only [List.getElem_map, List.getElem_replicate]
        have hi' : i < rows.length := by simpa using hi
        exact (hRows_sub _ (List.getElem_mem hi')).1
    rw [h1, List.sum_replicate, smul_eq_mul]
  have hFlatL_eq : (listBitEnc boolBitEnc rows.flatten).length = 4 * (B1 * numW1) := by
    rw [listBitEnc_boolBitEnc_length, hFlat_len]
  have hFlatL : (listBitEnc boolBitEnc rows.flatten).length ≤ 4 * (B1 * numW1) + 2 := by omega
  have hDelta_len : (if decide (numW1 = 0) then ([] : FlatSyndromeTape) else matTransposeD false B1 numW1 rows.flatten).length =
      B1 * numW1 := by
    by_cases h0 : numW1 = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [matTransposeD_length, mul_comm]
  have hDeltaL : (listBitEnc boolBitEnc (if decide (numW1 = 0) then ([] : FlatSyndromeTape) else matTransposeD false B1 numW1 rows.flatten)).length ≤
      4 * (B1 * numW1) + 2 := by rw [listBitEnc_boolBitEnc_length, hDelta_len]; omega
  have hToutL : (listBitEnc boolBitEnc (h3NearOffDiagFn inp).1).length ≤ 4 * (B1 * numW1) + 2 := by
    dsimp only [h3NearOffDiagFn, inp]
    rw [listBitEnc_boolBitEnc_length, xorBoolLists_length, hTin, hDelta_len, mul_comm numW1 B1, min_self]; omega
  -- Wire every `h3Off_*` module-level sub-machine of `tmH3NearOffDiag` for O(1) kernel checking!
  let mTin := h3Off_mTin
  let mArg := h3Off_mArg
  let mCpXLY := h3Off_mCpXLY
  let mEL2 := h3Off_mEL2
  let mCp := h3Off_mCp
  let mXLY := h3Off_mXLY
  let mLY := h3Off_mLY
  let mL := h3Off_mL
  let mE := h3Off_mE
  let mL2 := h3Off_mL2
  let mOm := h3Off_mOm
  let mS1In := h3Off_mS1In
  let mS1Out := h3Off_mS1Out M
  let mFlags := h3Off_mFlags M
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  let mS1L := h3Off_mS1L M
  let mChanCtx := h3Off_mChanCtx M
  let mB1 := h3Off_mB1
  let mW1 := h3Off_mW1
  let mNumW1 := h3Off_mNumW1
  let mZero := h3Off_mZero
  let mIsZero := h3Off_mIsZero
  let mNil := h3Off_mNil
  let mRngB1 := h3Off_mRngB1
  let mChanStep := h3Off_mChanStep M
  let mRows := h3Off_mRows M
  let mFlat := h3Off_mFlat M
  let mTrans := h3Off_mTrans M
  let mDelta := h3Off_mDelta M
  let mTout := h3Off_mTout M
  have hmTin := tm_fst_ts (listBitEnc boolBitEnc) (pairBitEnc (pairBitEnc convParamsEnc nat3Enc) nat2Enc) inp hTinL hArgL
  have hmTin_t : mTin.timeOf inp ≤ 300 * D_T := by dsimp only [mTin, h3Off_mTin]; linarith only [hmTin.1, hB1N_DT, hW_DT, hW1_pos]
  have hmTin_s : mTin.spaceOf inp ≤ 300 * D_S := by dsimp only [mTin, h3Off_mTin]; linarith only [hmTin.2, hB1N_DS, hW_DS, hW1_pos]
  have hmArg := tm_snd_ts (listBitEnc boolBitEnc) (pairBitEnc (pairBitEnc convParamsEnc nat3Enc) nat2Enc) inp hTinL hArgL
  have hmArg_t : mArg.timeOf inp ≤ 300 * D_T := by dsimp only [mArg, h3Off_mArg]; linarith only [hmArg.1, hB1N_DT, hW_DT, hW1_pos]
  have hmArg_s : mArg.spaceOf inp ≤ 300 * D_S := by dsimp only [mArg, h3Off_mArg]; linarith only [hmArg.2, hB1N_DS, hW_DS, hW1_pos]
  have hmCpXLY := tm_comp_ts mArg (TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) nat2Enc) inp
    hmArg_t hmArg_s (tm_fst_ts _ _ inp.2 hCpXLYL hEL2L).1 (tm_fst_ts _ _ inp.2 hCpXLYL hEL2L).2 hInL hArgL hCpXLYL
  have hmCpXLY_t : mCpXLY.timeOf inp ≤ 5000 * D_T := by dsimp only [mCpXLY, h3Off_mCpXLY]; linarith only [hmCpXLY.1, hB1N_DT, hW_DT, hW1_pos]
  have hmCpXLY_s : mCpXLY.spaceOf inp ≤ 5000 * D_S := by dsimp only [mCpXLY, h3Off_mCpXLY]; linarith only [hmCpXLY.2, hB1N_DS, hW_DS, hW1_pos]
  have hmEL2 := tm_comp_ts mArg (TM2Spec.snd (pairBitEnc convParamsEnc nat3Enc) nat2Enc) inp
    hmArg_t hmArg_s (tm_snd_ts _ _ inp.2 hCpXLYL hEL2L).1 (tm_snd_ts _ _ inp.2 hCpXLYL hEL2L).2 hInL hArgL hEL2L
  have hmEL2_t : mEL2.timeOf inp ≤ 5000 * D_T := by dsimp only [mEL2, h3Off_mEL2]; linarith only [hmEL2.1, hB1N_DT, hW_DT, hW1_pos]
  have hmEL2_s : mEL2.spaceOf inp ≤ 5000 * D_S := by dsimp only [mEL2, h3Off_mEL2]; linarith only [hmEL2.2, hB1N_DS, hW_DS, hW1_pos]
  have hmCp := tm_comp_ts mCpXLY (TM2Spec.fst convParamsEnc nat3Enc) inp
    hmCpXLY_t hmCpXLY_s (tm_fst_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).1 (tm_fst_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).2 hInL hCpXLYL hCpL
  have hmCp_t : mCp.timeOf inp ≤ 20000 * D_T := by dsimp only [mCp, h3Off_mCp]; linarith only [hmCp.1, hB1N_DT, hW_DT, hW1_pos]
  have hmCp_s : mCp.spaceOf inp ≤ 20000 * D_S := by dsimp only [mCp, h3Off_mCp]; linarith only [hmCp.2, hB1N_DS, hW_DS, hW1_pos]
  have hmXLY := tm_comp_ts mCpXLY (TM2Spec.snd convParamsEnc nat3Enc) inp
    hmCpXLY_t hmCpXLY_s (tm_snd_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).1 (tm_snd_ts _ _ (cp, (X, (L, yI))) hCpL hXLYL).2 hInL hCpXLYL hXLYL
  have hmXLY_t : mXLY.timeOf inp ≤ 20000 * D_T := by dsimp only [mXLY, h3Off_mXLY]; linarith only [hmXLY.1, hB1N_DT, hW_DT, hW1_pos]
  have hmXLY_s : mXLY.spaceOf inp ≤ 20000 * D_S := by dsimp only [mXLY, h3Off_mXLY]; linarith only [hmXLY.2, hB1N_DS, hW_DS, hW1_pos]
  have hmLY := tm_comp_ts mXLY (TM2Spec.snd natEnc nat2Enc) inp
    hmXLY_t hmXLY_s (tm_snd_ts _ _ (X, (L, yI)) hH.hX_W hLYL).1 (tm_snd_ts _ _ (X, (L, yI)) hH.hX_W hLYL).2 hInL hXLYL hLYL
  have hmLY_t : mLY.timeOf inp ≤ 60000 * D_T := by dsimp only [mLY, h3Off_mLY]; linarith only [hmLY.1, hB1N_DT, hW_DT, hW1_pos]
  have hmLY_s : mLY.spaceOf inp ≤ 60000 * D_S := by dsimp only [mLY, h3Off_mLY]; linarith only [hmLY.2, hB1N_DS, hW_DS, hW1_pos]
  have hmL := tm_comp_ts mLY (TM2Spec.fst natEnc natEnc) inp
    hmLY_t hmLY_s (tm_fst_ts _ _ (L, yI) hH.hL_W hH.hyI_W).1 (tm_fst_ts _ _ (L, yI) hH.hL_W hH.hyI_W).2 hInL hLYL hH.hL_W
  have hmL_t : mL.timeOf inp ≤ 2 * 10 ^ 5 * D_T := by dsimp only [mL, h3Off_mL]; linarith only [hmL.1, hB1N_DT, hW_DT, hW1_pos]
  have hmL_s : mL.spaceOf inp ≤ 2 * 10 ^ 5 * D_S := by dsimp only [mL, h3Off_mL]; linarith only [hmL.2, hB1N_DS, hW_DS, hW1_pos]
  have hmE := tm_comp_ts mEL2 (TM2Spec.fst natEnc natEnc) inp
    hmEL2_t hmEL2_s (tm_fst_ts _ _ (e, L2) hH.he_W hH.hL2_W).1 (tm_fst_ts _ _ (e, L2) hH.he_W hH.hL2_W).2 hInL hEL2L hH.he_W
  have hmE_t : mE.timeOf inp ≤ 20000 * D_T := by dsimp only [mE, h3Off_mE]; linarith only [hmE.1, hB1N_DT, hW_DT, hW1_pos]
  have hmE_s : mE.spaceOf inp ≤ 20000 * D_S := by dsimp only [mE, h3Off_mE]; linarith only [hmE.2, hB1N_DS, hW_DS, hW1_pos]
  have hmL2 := tm_comp_ts mEL2 (TM2Spec.snd natEnc natEnc) inp
    hmEL2_t hmEL2_s (tm_snd_ts _ _ (e, L2) hH.he_W hH.hL2_W).1 (tm_snd_ts _ _ (e, L2) hH.he_W hH.hL2_W).2 hInL hEL2L hH.hL2_W
  have hmL2_t : mL2.timeOf inp ≤ 20000 * D_T := by dsimp only [mL2, h3Off_mL2]; linarith only [hmL2.1, hB1N_DT, hW_DT, hW1_pos]
  have hmL2_s : mL2.spaceOf inp ≤ 20000 * D_S := by dsimp only [mL2, h3Off_mL2]; linarith only [hmL2.2, hB1N_DS, hW_DS, hW1_pos]
  have hOm_t : tmComputeOmega.timeOf cp ≤ D_T := le_trans hB12.1 (Nat.mul_le_mul_right BT (by dsimp only [C0]; omega))
  have hOm_s : tmComputeOmega.spaceOf cp ≤ D_S := le_trans hB12.2.1 (Nat.mul_le_mul_right BS (by dsimp only [C0]; omega))
  have hmOm := tm_comp_ts mCp tmComputeOmega inp hmCp_t hmCp_s hOm_t hOm_s hInL hCpL hOmL
  have hmOm_t : mOm.timeOf inp ≤ 60000 * D_T := by dsimp only [mOm, h3Off_mOm]; linarith only [hmOm.1, hB1N_DT, hW_DT, hW1_pos]
  have hmOm_s : mOm.spaceOf inp ≤ 60000 * D_S := by dsimp only [mOm, h3Off_mOm]; linarith only [hmOm.2, hB1N_DS, hW_DS, hW1_pos]
  have hmL2Om := tm_pair_ts mL2 mOm inp hmL2_t hmL2_s hmOm_t hmOm_s hInL hH.hL2_W hOmL
  have hmL2Om_t : (TM2Spec.pair mL2 mOm).timeOf inp ≤ 3 * 10 ^ 5 * D_T := by linarith only [hmL2Om.1, hB1N_DT, hW_DT, hW1_pos]
  have hmL2Om_s : (TM2Spec.pair mL2 mOm).spaceOf inp ≤ 3 * 10 ^ 5 * D_S := by linarith only [hmL2Om.2.1, hB1N_DS, hW_DS, hW1_pos]
  have hmEL2Om := tm_pair_ts mE (TM2Spec.pair mL2 mOm) inp hmE_t hmE_s hmL2Om_t hmL2Om_s hInL hH.he_W hmL2Om.2.2
  have hmEL2Om_t : (TM2Spec.pair mE (TM2Spec.pair mL2 mOm)).timeOf inp ≤ 10 ^ 6 * D_T := by linarith only [hmEL2Om.1, hB1N_DT, hW_DT, hW1_pos]
  have hmEL2Om_s : (TM2Spec.pair mE (TM2Spec.pair mL2 mOm)).spaceOf inp ≤ 10 ^ 6 * D_S := by linarith only [hmEL2Om.2.1, hB1N_DS, hW_DS, hW1_pos]
  have hmS1In := tm_pair_ts mCpXLY (TM2Spec.pair mE (TM2Spec.pair mL2 mOm)) inp hmCpXLY_t hmCpXLY_s hmEL2Om_t hmEL2Om_s hInL hCpXLYL hmEL2Om.2.2
  have hmS1In_t : mS1In.timeOf inp ≤ 4 * 10 ^ 6 * D_T := by dsimp only [mS1In, h3Off_mS1In]; linarith only [hmS1In.1, hB1N_DT, hW_DT, hW1_pos]
  have hmS1In_s : mS1In.spaceOf inp ≤ 4 * 10 ^ 6 * D_S := by dsimp only [mS1In, h3Off_mS1In]; linarith only [hmS1In.2.1, hB1N_DS, hW_DS, hW1_pos]
  have hS1_t : (tmH3DyadicStage1 M).timeOf s1In ≤ D_T := le_trans hB12.2.2.2.2.1 (Nat.mul_le_mul_right BT (by dsimp only [C0]; omega))
  have hS1_s : (tmH3DyadicStage1 M).spaceOf s1In ≤ D_S := le_trans hB12.2.2.2.2.2.1 (Nat.mul_le_mul_right BS (by dsimp only [C0]; omega))
  have hmS1Out := tm_comp_ts mS1In (tmH3DyadicStage1 M) inp hmS1In_t hmS1In_s hS1_t hS1_s hInL hS1InL hS1OutL
  have hmS1Out_t : mS1Out.timeOf inp ≤ 10 ^ 7 * D_T := by dsimp only [mS1Out, h3Off_mS1Out]; linarith only [hmS1Out.1, hS1_DT, hB1N_DT, hW_DT, hW1_pos]
  have hmS1Out_s : mS1Out.spaceOf inp ≤ 10 ^ 7 * D_S := by dsimp only [mS1Out, h3Off_mS1Out]; linarith only [hmS1Out.2, hS1_DS, hB1N_DS, hW_DS, hW1_pos]
  have hmFlagsIn := tm_pair_ts mS1In mS1Out inp hmS1In_t hmS1In_s hmS1Out_t hmS1Out_s hInL hS1InL hS1OutL
  have hmFlagsIn_t : (TM2Spec.pair mS1In mS1Out).timeOf inp ≤ 4 * 10 ^ 7 * D_T := by linarith only [hmFlagsIn.1, hS1_DT, hB1N_DT, hW_DT, hW1_pos]
  have hmFlagsIn_s : (TM2Spec.pair mS1In mS1Out).spaceOf inp ≤ 4 * 10 ^ 7 * D_S := by linarith only [hmFlagsIn.2.1, hS1_DS, hB1N_DS, hW_DS, hW1_pos]
  have hCmp_t : (tmH3NearCompanion M).timeOf (s1In, s1Out) ≤ D_T := le_trans hCmp.1 (Nat.mul_le_mul_right BT (by dsimp only [C0]; omega))
  have hCmp_s : (tmH3NearCompanion M).spaceOf (s1In, s1Out) ≤ D_S := le_trans hCmp.2.1 (Nat.mul_le_mul_right BS (by dsimp only [C0]; omega))
  have hFlL : (listBitEnc natEnc (h3NearCompanionFn (s1In, s1Out))).length ≤ 16 * ((numBadTot + 2 * h + 1) * (B2 + 1) * W) := hCmp.2.2
  have hmFlags := tm_comp_ts (TM2Spec.pair mS1In mS1Out) (tmH3NearCompanion M) inp hmFlagsIn_t hmFlagsIn_s hCmp_t hCmp_s hInL hmFlagsIn.2.2 hFlL
  have hmFlags_t : mFlags.timeOf inp ≤ 5 * 10 ^ 8 * D_T := by
    dsimp only [mFlags, h3Off_mFlags]; dsimp only [mS1In, mS1Out] at hmFlags
    linarith only [hmFlags.1, hS1_DT, hB1N_DT, hNB_DT, hNB2_le, hW_DT, hW1_pos]
  have hmFlags_s : mFlags.spaceOf inp ≤ 5 * 10 ^ 8 * D_S := by
    dsimp only [mFlags, h3Off_mFlags]; dsimp only [mS1In, mS1Out] at hmFlags
    linarith only [hmFlags.2, hS1_DS, hB1N_DS, hNB_DS, hNB2_le, hW_DS, hW1_pos]
  have hUVUL : (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)) s1Out.2).length ≤
      10 ^ 4 * (h * (ρ3 + 1) * J * W) := by
    have h0 := hS1OutL; dsimp only [dyadicS1OutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hmS1L := tm_comp_ts mS1Out (TM2Spec.fst (pairBitEnc (listBitEnc natEnc) (pairBitEnc eBN eBN)) (pairBitEnc eBN eBN)) inp
    hmS1Out_t hmS1Out_s (tm_fst_ts _ _ s1Out hOutLL hUVUL).1 (tm_fst_ts _ _ s1Out hOutLL hUVUL).2 hInL hS1OutL hOutLL
  have hmS1L_t : mS1L.timeOf inp ≤ 4 * 10 ^ 7 * D_T := by dsimp only [mS1L, h3Off_mS1L]; linarith only [hmS1L.1, hS1_DT, hB1N_DT, hW_DT, hW1_pos]
  have hmS1L_s : mS1L.spaceOf inp ≤ 4 * 10 ^ 7 * D_S := by dsimp only [mS1L, h3Off_mS1L]; linarith only [hmS1L.2, hS1_DS, hB1N_DS, hW_DS, hW1_pos]
  have hmChanCtx := tm_pair_ts mS1In mS1L inp hmS1In_t hmS1In_s hmS1L_t hmS1L_s hInL hS1InL hOutLL
  have hmChanCtx_t : mChanCtx.timeOf inp ≤ 10 ^ 8 * D_T := by dsimp only [mChanCtx, h3Off_mChanCtx]; linarith only [hmChanCtx.1, hS1_DT, hB1N_DT, hW_DT, hW1_pos]
  have hmChanCtx_s : mChanCtx.spaceOf inp ≤ 10 ^ 8 * D_S := by dsimp only [mChanCtx, h3Off_mChanCtx]; linarith only [hmChanCtx.2.1, hS1_DS, hB1N_DS, hW_DS, hW1_pos]
  have hb1_b := hCb1 cp trivial; dsimp only at hb1_b
  have hb1_t : tmCpB1.timeOf cp ≤ 2 * D_T := by
    have := Nat.mul_le_mul (show Cb1 ≤ C0 by dsimp only [C0]; omega) (show (convParamsEnc cp).length + 1 ≤ 2 * BT by omega)
    dsimp only [D_T]; linarith only [hb1_b.1, this]
  have hb1_s : tmCpB1.spaceOf cp ≤ 2 * D_S := by
    have := Nat.mul_le_mul (show Cb1 ≤ C0 by dsimp only [C0]; omega) (show (convParamsEnc cp).length + 1 ≤ 2 * BS by omega)
    dsimp only [D_S]; linarith only [hb1_b.2.1, this]
  have hmB1 := tm_comp_ts mCp tmCpB1 inp hmCp_t hmCp_s hb1_t hb1_s hInL hCpL hB1L
  have hmB1_t : mB1.timeOf inp ≤ 60000 * D_T := by dsimp only [mB1, h3Off_mB1]; linarith only [hmB1.1, hB1N_DT, hW_DT, hW1_pos]
  have hmB1_s : mB1.spaceOf inp ≤ 60000 * D_S := by dsimp only [mB1, h3Off_mB1]; linarith only [hmB1.2, hB1N_DS, hW_DS, hW1_pos]
  have hw1_b := hCw1 cp trivial; dsimp only at hw1_b
  have hw1_t : tmCpW1.timeOf cp ≤ 2 * D_T := by
    have := Nat.mul_le_mul (show Cw1 ≤ C0 by dsimp only [C0]; omega) (show (convParamsEnc cp).length + 1 ≤ 2 * BT by omega)
    dsimp only [D_T]; linarith only [hw1_b.1, this]
  have hw1_s : tmCpW1.spaceOf cp ≤ 2 * D_S := by
    have := Nat.mul_le_mul (show Cw1 ≤ C0 by dsimp only [C0]; omega) (show (convParamsEnc cp).length + 1 ≤ 2 * BS by omega)
    dsimp only [D_S]; linarith only [hw1_b.2.1, this]
  have hmW1 := tm_comp_ts mCp tmCpW1 inp hmCp_t hmCp_s hw1_t hw1_s hInL hCpL hW1L
  have hmW1_t : mW1.timeOf inp ≤ 60000 * D_T := by dsimp only [mW1, h3Off_mW1]; linarith only [hmW1.1, hB1N_DT, hW_DT, hW1_pos]
  have hmW1_s : mW1.spaceOf inp ≤ 60000 * D_S := by dsimp only [mW1, h3Off_mW1]; linarith only [hmW1.2, hB1N_DS, hW_DS, hW1_pos]
  have hmNumIn := tm_pair_ts mL mW1 inp hmL_t hmL_s hmW1_t hmW1_s hInL hH.hL_W hW1L
  have hmNumIn_t : (TM2Spec.pair mL mW1).timeOf inp ≤ 10 ^ 6 * D_T := by linarith only [hmNumIn.1, hB1N_DT, hW_DT, hW1_pos]
  have hmNumIn_s : (TM2Spec.pair mL mW1).spaceOf inp ≤ 10 ^ 6 * D_S := by linarith only [hmNumIn.2.1, hB1N_DS, hW_DS, hW1_pos]
  have hDivN := hCdiv (L, W1) trivial; dsimp only at hDivN
  have hDivN_t : tmNatDiv.timeOf (L, W1) ≤ 20 * D_T := by
    have h1 : ((natEnc L).length + (natEnc W1).length + 1) ^ 2 ≤ (3 * W) ^ 2 :=
      Nat.pow_le_pow_left (by have := hH.hL_W; dsimp only [W1]; omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (show ((natEnc L).length + (natEnc W1).length + 1) ^ 2 ≤ 9 * BT by linarith only [h1, h2, hW2_T])
    dsimp only [D_T]; linarith only [hDivN.1, h3]
  have hDivN_s : tmNatDiv.spaceOf (L, W1) ≤ 10 * D_S := by
    have hle : (natEnc L).length + (natEnc W1).length + 1 ≤ 3 * BS := by
      dsimp only [W1]; linarith only [hH.hL_W, hW1L, hW_S, hW1_pos]
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) hle
    dsimp only [D_S]; linarith only [hDivN.2.1, h1]
  have hmNum := tm_comp_ts (TM2Spec.pair mL mW1) tmNatDiv inp hmNumIn_t hmNumIn_s hDivN_t hDivN_s hInL hmNumIn.2.2 hNumW1L
  have hmNum_t : mNumW1.timeOf inp ≤ 3 * 10 ^ 6 * D_T := by dsimp only [mNumW1, h3Off_mNumW1]; linarith only [hmNum.1, hB1N_DT, hW_DT, hW1_pos]
  have hmNum_s : mNumW1.spaceOf inp ≤ 3 * 10 ^ 6 * D_S := by dsimp only [mNumW1, h3Off_mNumW1]; linarith only [hmNum.2, hB1N_DS, hW_DS, hW1_pos]
  have h0L : (natEnc 0).length ≤ W := by rw [natEnc_length]; have : (0 : ℕ).size = 0 := rfl; rw [this]; omega
  have hmZero := tm_const_ts h3NearInEnc natEnc 0 inp hInL h0L
  have hmZero_t : mZero.timeOf inp ≤ 300 * D_T := by dsimp only [mZero, h3Off_mZero]; linarith only [hmZero.1, hB1N_DT, hW_DT, hW1_pos]
  have hmZero_s : mZero.spaceOf inp ≤ 300 * D_S := by dsimp only [mZero, h3Off_mZero]; linarith only [hmZero.2, hB1N_DS, hW_DS, hW1_pos]
  have hmIsZeroIn := tm_pair_ts mNumW1 mZero inp hmNum_t hmNum_s hmZero_t hmZero_s hInL hNumW1L h0L
  have hmIsZeroIn_t : (TM2Spec.pair mNumW1 mZero).timeOf inp ≤ 10 ^ 7 * D_T := by linarith only [hmIsZeroIn.1, hB1N_DT, hW_DT, hW1_pos]
  have hmIsZeroIn_s : (TM2Spec.pair mNumW1 mZero).spaceOf inp ≤ 10 ^ 7 * D_S := by linarith only [hmIsZeroIn.2.1, hB1N_DS, hW_DS, hW1_pos]
  have hEq_t : tmNatEq.timeOf (numW1, 0) ≤ 200 * W := by have h0 := tmNatEq_timeOf_le (numW1, 0); dsimp only at h0; omega
  have hEq_s : tmNatEq.spaceOf (numW1, 0) ≤ 50 * W := by have h0 := tmNatEq_spaceOf_le (numW1, 0); dsimp only at h0; omega
  have hmIsZero := tm_comp_ts (TM2Spec.pair mNumW1 mZero) tmNatEq inp hmIsZeroIn_t hmIsZeroIn_s hEq_t hEq_s hInL hmIsZeroIn.2.2 (show (boolBitEnc (decide (numW1 = 0))).length ≤ 1 by simp [boolBitEnc])
  have hmIsZero_t : mIsZero.timeOf inp ≤ 3 * 10 ^ 7 * D_T := by dsimp only [mIsZero, h3Off_mIsZero]; linarith only [hmIsZero.1, hB1N_DT, hW_DT, hW1_pos]
  have hmIsZero_s : mIsZero.spaceOf inp ≤ 3 * 10 ^ 7 * D_S := by dsimp only [mIsZero, h3Off_mIsZero]; linarith only [hmIsZero.2, hB1N_DS, hW_DS, hW1_pos]
  have hmNil := tm_const_ts h3NearInEnc (listBitEnc boolBitEnc) [] inp hInL (show (listBitEnc boolBitEnc []).length ≤ 1 by simp [listBitEnc])
  have hmNil_t : mNil.timeOf inp ≤ 300 * D_T := by dsimp only [mNil, h3Off_mNil]; linarith only [hmNil.1, hB1N_DT, hW_DT, hW1_pos]
  have hmNil_s : mNil.spaceOf inp ≤ 300 * D_S := by dsimp only [mNil, h3Off_mNil]; linarith only [hmNil.2, hB1N_DS, hW_DS, hW1_pos]
  -- `mRngB1`:
  have hrng_b := hCrng B1 trivial; dsimp only at hrng_b
  have hrng_t : tmRange.timeOf B1 ≤ 4 * D_T := by
    have h1 : (B1 + 1) * ((natEnc B1).length + 1) ≤ 2 * (B1 * ((natEnc B1).length + 1)) := by
      have := Nat.mul_le_mul_right ((natEnc B1).length + 1) (by have := hH.hB1; omega : B1 + 1 ≤ 2 * B1)
      linarith only [this]
    have h2 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) (show (B1 + 1) * ((natEnc B1).length + 1) ≤ 4 * BT by linarith only [h1, hB1L_T])
    dsimp only [D_T]; linarith only [hrng_b.1, h2]
  have hrng_s : tmRange.spaceOf B1 ≤ 2 * D_S := by
    have h1 : (B1 + 1) * ((natEnc B1).length + 1) ≤ 2 * BS := by
      have := Nat.mul_le_mul_right ((natEnc B1).length + 1) (by have := hH.hB1; omega : B1 + 1 ≤ 2 * B1)
      linarith only [this, hB1L_S]
    have h2 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) h1
    dsimp only [D_S]; linarith only [hrng_b.2.1, h2]
  have hmRngB1 := tm_comp_ts mB1 tmRange inp hmB1_t hmB1_s hrng_t hrng_s hInL hB1L hRngB1L
  have hB1L_DT : B1 * ((natEnc B1).length + 1) ≤ 2 * D_T :=
    le_trans hB1L_T (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left BT h1_C0))
  have hB1L_DS : B1 * ((natEnc B1).length + 1) ≤ D_S :=
    le_trans hB1L_S (Nat.le_mul_of_pos_left BS h1_C0)
  have hmRngB1_t : mRngB1.timeOf inp ≤ 3 * 10 ^ 5 * D_T := by dsimp only [mRngB1, h3Off_mRngB1]; linarith only [hmRngB1.1, hB1N_DT, hB1L_DT, hW_DT, hW1_pos]
  have hmRngB1_s : mRngB1.spaceOf inp ≤ 3 * 10 ^ 5 * D_S := by dsimp only [mRngB1, h3Off_mRngB1]; linarith only [hmRngB1.2, hB1N_DS, hB1L_DS, hW_DS, hW1_pos]
  -- Channel `tmListScanMap` over `List.range B1`:
  have hStep_ch : ∀ t ∈ List.range B1,
      mChanStep.timeOf (cctx, t) ≤
        20 * C0 * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
          e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) +
          (e + 2) * J * h * Q * W + h * Q * (TmS1 + J * (TmW + W) * (Nat.log 2 (Q + 1) + 4)) +
          h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 + c) +
          (h * c + numW1 + W)) + 10 ^ 7 * (h * (ρ3 + 1) * J * W + numW1 + 1) ∧
      mChanStep.spaceOf (cctx, t) ≤ 10 ^ 7 * D_S := by
    intro t ht
    have ht' := List.mem_range.mp ht
    have htL : (natEnc t).length ≤ W := le_trans (natEnc_length_mono (le_of_lt ht')) hB1L
    have hch := hCch cp X L yI e L2 W ρ1 ρ3 t hH ht'
    dsimp only at hch
    have hqL : (pairBitEnc h3NearChanCtxEnc natEnc (cctx, t)).length ≤ 3 * 10 ^ 5 * (h * (ρ3 + 1) * J * W) := by
      rw [pairBitEnc_length]; dsimp only
      have h1 : W ≤ h * (ρ3 + 1) * J * W := Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1)
      omega
    have hfst := tm_fst_ts h3NearChanCtxEnc natEnc (cctx, t) hCCtxL htL
    set Tstep := J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
          e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) +
          (e + 2) * J * h * Q * W + h * Q * (TmS1 + J * (TmW + W) * (Nat.log 2 (Q + 1) + 4)) +
          h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 + c) +
          (h * c + numW1 + W)
    have hch1 : (tmH3NearChannel M).timeOf (cctx, t) ≤ C0 * Tstep :=
      le_trans hch.1 (Nat.mul_le_mul_right Tstep (by dsimp only [C0]; omega))
    have hch2 : (tmH3NearChannel M).spaceOf (cctx, t) ≤ D_S := by
      have h1 : Cch * BS ≤ D_S := by dsimp only [D_S]; exact Nat.mul_le_mul_right BS (by dsimp only [C0]; omega)
      exact le_trans hch.2.1 h1
    have hchOutL : (listBitEnc boolBitEnc (h3NearChannelFn cctx t)).length ≤ 4 * numW1 + 2 := hch.2.2.2
    have hp := tm_pair_ts (TM2Spec.fst h3NearChanCtxEnc natEnc) (tmH3NearChannel M) (cctx, t)
      hfst.1 hfst.2 hch1 hch2 hqL hCCtxL hchOutL
    refine ⟨?_, ?_⟩
    · dsimp only [mChanStep, h3Off_mChanStep]
      set S1 := h * (ρ3 + 1) * J * W
      have h1 : W ≤ S1 := Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1)
      have hp1 : ((TM2Spec.fst h3NearChanCtxEnc natEnc).pair (tmH3NearChannel M)).timeOf (cctx, t) ≤
          2 * (4 * (10 ^ 5 * S1) + 2 * W + 10) + 2 * (C0 * Tstep) +
          6 * (3 * 10 ^ 5 * S1) + 4 * (10 ^ 5 * S1) + 4 * (4 * numW1 + 2) + 22 := hp.1
      have hstep : 2 * (4 * (10 ^ 5 * S1) + 2 * W + 10) + 2 * (C0 * Tstep) +
          6 * (3 * 10 ^ 5 * S1) + 4 * (10 ^ 5 * S1) + 4 * (4 * numW1 + 2) + 22 ≤
          20 * C0 * Tstep + 10 ^ 7 * (S1 + numW1 + 1) := by
        have h20 : 20 * C0 * Tstep = 20 * (C0 * Tstep) := by ring
        rw [h20]; generalize C0 * Tstep = CT; omega
      exact le_trans hp1 hstep
    · have hnum_DS : numW1 ≤ D_S := le_trans (Nat.le_mul_of_pos_left numW1 hH.hB1) hB1N_DS
      dsimp only [mChanStep, h3Off_mChanStep]; linarith only [hp.2.1, hS1_DS, hnum_DS, hW_DS, hW1_pos]
  have hScanCh := tmListScanMap_sum_bounds h3NearChanCtxEnc natEnc (listBitEnc boolBitEnc)
    h3NearChannelFn mChanStep cctx (List.range B1)
    (10 ^ 5 * (h * (ρ3 + 1) * J * W)) (4 * (B1 * ((natEnc B1).length + 1))) (16 * (B1 * numW1 + B1)) (10 ^ 7 * D_S)
    hCCtxL hRngB1L (by rw [listScanMap_constState_eq (g := h3NearChannelFn)]; exact hRowsL)
    (fun t ht => (hStep_ch t ht).2)
  have hScanCh_sum : ((List.range B1).map fun t => mChanStep.timeOf (cctx, t)).sum ≤ 10 ^ 8 * D_T := by
    set A2 := J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
          e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) +
          (e + 2) * J * h * Q * W + h * Q * (TmS1 + J * (TmW + W) * (Nat.log 2 (Q + 1) + 4)) +
          h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 + c) +
          (h * c + numW1 + W)
    have hsum := list_sum_map_le (List.range B1) (fun t ht => (hStep_ch t ht).1)
    have hconst : ((List.range B1).map fun _ => 20 * C0 * A2 + 10 ^ 7 * (h * (ρ3 + 1) * J * W + numW1 + 1)).sum =
        (List.range B1).length * (20 * C0 * A2 + 10 ^ 7 * (h * (ρ3 + 1) * J * W + numW1 + 1)) := by
      clear hsum; generalize List.range B1 = ls
      induction ls with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    rw [hconst, List.length_range] at hsum
    have hB1A2 : B1 * A2 ≤ 2 * BT := by
      have ha : B1 * (h * Q * (TmS1 + J * (TmW + W) * (Nat.log 2 (Q + 1) + 4))) ≤
          (B1 + 1) * h * Q * (TmS1 + J * (TmW + W) * (Nat.log 2 (Q + 1) + 4)) := by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      have hb : B1 * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
            e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) +
            (e + 2) * J * h * Q * W) ≤
          (B1 + 1) * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
            e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) +
            (e + 2) * J * h * Q * W) := Nat.mul_le_mul_right _ (by omega)
      have hc : B1 * (h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 + c) + (h * c + numW1 + W)) ≤
          (B1 + 1) * (h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 + c) + (h * c + numW1 + W)) :=
        Nat.mul_le_mul_right _ (by omega)
      have hdist : B1 * A2 = B1 * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W ^ 2 + stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)) +
            e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) +
            (e + 2) * J * h * Q * W) +
          B1 * (h * Q * (TmS1 + J * (TmW + W) * (Nat.log 2 (Q + 1) + 4))) +
          B1 * (h * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 + c) + (h * c + numW1 + W)) := by
        dsimp only [A2]; ring
      dsimp only [BT, h3NearBT, h, W1, Q, B1, B2, B3, R4, J, numW1, numW3, c, L_out, TmS1, TmW] at ha hb hc hdist ⊢; omega
    have hB1_S1 : B1 * (h * (ρ3 + 1) * J * W) ≤ BT :=
      le_trans (Nat.mul_le_mul_right _ (by omega : B1 ≤ B1 + 1)) hS1_B1_domT
    have hB1_1 : B1 ≤ BT := le_trans (Nat.le_mul_of_pos_right B1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1) hW1_pos)) hB1_S1
    have hdist2 : B1 * (20 * C0 * A2 + 10 ^ 7 * (h * (ρ3 + 1) * J * W + numW1 + 1)) =
        20 * (C0 * (B1 * A2)) + 10 ^ 7 * (B1 * (h * (ρ3 + 1) * J * W) + B1 * numW1 + B1) := by ring
    have h1 := Nat.mul_le_mul_left C0 hB1A2
    have h1' : C0 * (B1 * A2) ≤ 2 * D_T := by
      have : C0 * (2 * BT) = 2 * D_T := by dsimp only [D_T]; ring
      omega
    have h2 : B1 * (h * (ρ3 + 1) * J * W) + B1 * numW1 + B1 ≤ 3 * D_T := by
      have := Nat.le_mul_of_pos_left BT h1_C0
      dsimp only [D_T]; linarith only [hB1_S1, hB1N_T, hB1_1, this]
    linarith only [hsum, hdist2, h1', h2]
  have hmRowsIn := tm_pair_ts mChanCtx mRngB1 inp hmChanCtx_t hmChanCtx_s hmRngB1_t hmRngB1_s hInL hCCtxL hRngB1L
  have hmRowsIn_t : (TM2Spec.pair mChanCtx mRngB1).timeOf inp ≤ 4 * 10 ^ 8 * D_T := by linarith only [hmRowsIn.1, hS1_DT, hB1N_DT, hB1L_DT, hW_DT, hW1_pos]
  have hmRowsIn_s : (TM2Spec.pair mChanCtx mRngB1).spaceOf inp ≤ 4 * 10 ^ 8 * D_S := by linarith only [hmRowsIn.2.1, hS1_DS, hB1N_DS, hB1L_DS, hW_DS, hW1_pos]
  have hRows_t : (tmListScanMap h3NearChanCtxEnc natEnc (listBitEnc boolBitEnc)
      (fun q => (q.1, h3NearChannelFn q.1 q.2)) mChanStep).timeOf (cctx, List.range B1) ≤ 10 ^ 10 * D_T := by
    have h1 := hScanCh.1; rw [List.length_range] at h1
    have h2 : B1 * (10 ^ 5 * (h * (ρ3 + 1) * J * W)) = 10 ^ 5 * (B1 * (h * (ρ3 + 1) * J * W)) := by ring
    have h3 : B1 * (h * (ρ3 + 1) * J * W) ≤ D_T :=
      le_trans (le_trans (Nat.mul_le_mul_right _ (by omega : B1 ≤ B1 + 1)) hS1_B1_domT) (Nat.le_mul_of_pos_left BT h1_C0)
    have h4 : B1 * ((natEnc B1).length + 1) ≤ 2 * D_T := by
      have := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left BT h1_C0); dsimp only [D_T]; linarith only [hB1L_T, this]
    have h5 : B1 ≤ 2 * D_T := le_trans (Nat.le_mul_of_pos_right B1 (Nat.succ_pos _)) h4
    linarith only [h1, h2, h3, h4, h5, hScanCh_sum, hS1_DT, hB1N_DT, hW_DT, hW1_pos]
  have hRows_s : (tmListScanMap h3NearChanCtxEnc natEnc (listBitEnc boolBitEnc)
      (fun q => (q.1, h3NearChannelFn q.1 q.2)) mChanStep).spaceOf (cctx, List.range B1) ≤ 10 ^ 10 * D_S := by
    have h1 := hScanCh.2
    have h2 : B1 * ((natEnc B1).length + 1) ≤ D_S := le_trans hB1L_S (Nat.le_mul_of_pos_left BS h1_C0)
    have h3 : B1 ≤ D_S := le_trans (Nat.le_mul_of_pos_right B1 (Nat.succ_pos _)) h2
    linarith only [h1, h2, h3, hS1_DS, hB1N_DS, hW_DS, hW1_pos]
  have hRowsOutL : (listBitEnc (listBitEnc boolBitEnc) (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1))).length ≤
      16 * (B1 * numW1 + B1) := by rw [listScanMap_constState_eq (g := h3NearChannelFn)]; exact hRowsL
  have hmRows := tm_comp_ts (TM2Spec.pair mChanCtx mRngB1) (tmListScanMap h3NearChanCtxEnc natEnc (listBitEnc boolBitEnc)
      (fun q => (q.1, h3NearChannelFn q.1 q.2)) mChanStep) inp hmRowsIn_t hmRowsIn_s hRows_t hRows_s hInL hmRowsIn.2.2 hRowsOutL
  -- `mFlat`, `mTrans` (`tmFloydTransposeTyped`), `mDelta`, `mTout`:
  have hFl_b := hCfl rows trivial; dsimp only at hFl_b
  have hB1_DT : B1 ≤ 2 * D_T := le_trans (Nat.le_mul_of_pos_right B1 (Nat.succ_pos _)) (le_trans hB1L_T (by have := Nat.le_mul_of_pos_left BT h1_C0; dsimp only [D_T]; omega))
  have hB1_DS : B1 ≤ D_S := le_trans (Nat.le_mul_of_pos_right B1 (Nat.succ_pos _)) (le_trans hB1L_S (Nat.le_mul_of_pos_left BS h1_C0))
  have hmRows_t : mRows.timeOf inp ≤ 3 * 10 ^ 10 * D_T := by dsimp only [mRows, h3Off_mRows]; linarith only [hmRows.1, hS1_DT, hB1N_DT, hB1L_DT, hB1_DT, hW_DT, hW1_pos]
  have hmRows_s : mRows.spaceOf inp ≤ 3 * 10 ^ 10 * D_S := by dsimp only [mRows, h3Off_mRows]; linarith only [hmRows.2, hS1_DS, hB1N_DS, hB1L_DS, hB1_DS, hW_DS, hW1_pos]
  have hFl_t : (tmListFlatten boolBitEnc).timeOf (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)) ≤ 60 * D_T := by
    rw [listScanMap_constState_eq (g := h3NearChannelFn)]
    have h1 := Nat.mul_le_mul (show Cfl ≤ C0 by dsimp only [C0]; omega)
      (show (listBitEnc (listBitEnc boolBitEnc) rows).length + 1 ≤ 60 * BT by
        have hB1_T : B1 ≤ 2 * BT := le_trans (Nat.le_mul_of_pos_right B1 (Nat.succ_pos _)) hB1L_T
        linarith only [hRowsL, hB1N_T, hB1_T, hW_T, hW1_pos])
    dsimp only [D_T]; linarith only [hFl_b.1, h1]
  have hFl_s : (tmListFlatten boolBitEnc).spaceOf (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)) ≤ 40 * D_S := by
    rw [listScanMap_constState_eq (g := h3NearChannelFn)]
    have h1 := Nat.mul_le_mul (show Cfl ≤ C0 by dsimp only [C0]; omega)
      (show (listBitEnc (listBitEnc boolBitEnc) rows).length + 1 ≤ 40 * BS by
        have hB1_S : B1 ≤ BS := le_trans (Nat.le_mul_of_pos_right B1 (Nat.succ_pos _)) hB1L_S
        linarith only [hRowsL, hB1N_S, hB1_S, hW_S, hW1_pos])
    dsimp only [D_S]; linarith only [hFl_b.2.1, h1]
  have hFlatOutL : (listBitEnc boolBitEnc (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)).flatten).length ≤
      4 * (B1 * numW1) + 2 := by rw [listScanMap_constState_eq (g := h3NearChannelFn)]; exact hFlatL
  have hmFlat := tm_comp_ts mRows (tmListFlatten boolBitEnc) inp hmRows_t hmRows_s hFl_t hFl_s hInL hRowsOutL hFlatOutL
  have hmFlat_t : mFlat.timeOf inp ≤ 10 ^ 11 * D_T := by dsimp only [mFlat, h3Off_mFlat]; linarith only [hmFlat.1, hB1N_DT, hB1_DT, hW_DT, hW1_pos]
  have hmFlat_s : mFlat.spaceOf inp ≤ 10 ^ 11 * D_S := by dsimp only [mFlat, h3Off_mFlat]; linarith only [hmFlat.2, hB1N_DS, hB1_DS, hW_DS, hW1_pos]
  have hmB1N := tm_pair_ts mB1 mNumW1 inp hmB1_t hmB1_s hmNum_t hmNum_s hInL hB1L hNumW1L
  have hmB1N_t : (TM2Spec.pair mB1 mNumW1).timeOf inp ≤ 10 ^ 7 * D_T := by linarith only [hmB1N.1, hB1N_DT, hW_DT, hW1_pos]
  have hmB1N_s : (TM2Spec.pair mB1 mNumW1).spaceOf inp ≤ 10 ^ 7 * D_S := by linarith only [hmB1N.2.1, hB1N_DS, hW_DS, hW1_pos]
  have hmTransIn := tm_pair_ts (TM2Spec.pair mB1 mNumW1) mFlat inp hmB1N_t hmB1N_s hmFlat_t hmFlat_s hInL hmB1N.2.2 hFlatOutL
  have hmTransIn_t : (TM2Spec.pair (TM2Spec.pair mB1 mNumW1) mFlat).timeOf inp ≤ 3 * 10 ^ 11 * D_T := by linarith only [hmTransIn.1, hB1N_DT, hW_DT, hW1_pos]
  have hmTransIn_s : (TM2Spec.pair (TM2Spec.pair mB1 mNumW1) mFlat).spaceOf inp ≤ 3 * 10 ^ 11 * D_S := by linarith only [hmTransIn.2.1, hB1N_DS, hW_DS, hW1_pos]
  -- `tmFloydTransposeTyped` (only executed when `numW1 ≠ 0`!):
  have hSm_S : (TmS1 + TmW) * maxPushCount M.tm ≤ BS := by
    dsimp only [BS, h3NearBS, TmS1, TmW, J, B3]; omega
  have hB1L' : (natEnc B1).length ≤ W := hB1L
  have hQL' : (natEnc Q).length ≤ W := hQL
  have hNumW3L : (natEnc numW3).length ≤ W + 1 := le_trans (natEnc_length_div_le (L2 + L2) (cpW3 cp)) (by
    have hL22 := natEnc_length_add_le L2 L2
    rw [max_self] at hL22; have := hH.hL2_W; omega)
  have hLout_W : L_out ≤ 5 * W := by
    dsimp only [L_out]
    linarith only [hB1L', hQL', hW100]
  have hBNL_BT : (B1 * numW1 + TmW) * L_out ≤ BT := by
    dsimp only [BT, h3NearBT, B1, numW1, W1, TmW, L_out, Q, numW3]; omega
  have hmDelta_ts : mDelta.timeOf inp ≤ 3 * 10 ^ 12 * D_T ∧ mDelta.spaceOf inp ≤ 3 * 10 ^ 12 * D_S := by
    dsimp only [mDelta, h3Off_mDelta]
    have hbr_ts : (if decide (numW1 = 0) = true then mNil.timeOf inp else mTrans.timeOf inp) ≤ 10 ^ 12 * D_T ∧
        (if decide (numW1 = 0) = true then mNil.spaceOf inp else mTrans.spaceOf inp) ≤ 10 ^ 12 * D_S := by
      by_cases hnum0 : numW1 = 0
      · have hcond : decide (numW1 = 0) = true := decide_eq_true hnum0
        rw [hcond]; simp only [↓reduceIte]
        exact ⟨by linarith only [hmNil_t, hB1N_DT, hW_DT, hW1_pos], by linarith only [hmNil_s, hB1N_DS, hW_DS, hW1_pos]⟩
      · have hcond : decide (numW1 = 0) = false := decide_eq_false hnum0
        rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hnum1 : 1 ≤ numW1 := Nat.pos_of_ne_zero hnum0
        have htr := hCtr ((B1, numW1), rows.flatten) ⟨hH.hB1, hnum1, hFlat_len⟩
        dsimp only at htr
        have hTm2 : mulTimeBound M ((natEnc B1).length + (natEnc numW1).length) ≤ TmW := mulTimeBound_mono M (by linarith only [hB1L', hNumW1L, hW1_pos])
        have hlog : min (Nat.log 2 B1) (Nat.log 2 numW1) + 2 ≤ L_out := by
          have h1 : min (Nat.log 2 B1) (Nat.log 2 numW1) ≤ Nat.log 2 B1 := Nat.min_le_left _ _
          have h2 : Nat.log 2 B1 ≤ (natEnc B1).length := by
            rw [natEnc_length]
            have hpow : 2 ^ Nat.log 2 B1 < 2 ^ B1.size := lt_of_le_of_lt (Nat.pow_log_le_self 2 (by have := hH.hB1; dsimp only [B1]; omega)) (Nat.lt_size_self B1)
            have hlt : Nat.log 2 B1 < B1.size := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
            omega
          dsimp only [L_out]; omega
        have hTr_t : (tmFloydTransposeTyped boolBitEnc false M).timeOf ((B1, numW1), (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)).flatten) ≤ 40 * D_T := by
          rw [listScanMap_constState_eq (g := h3NearChannelFn)]
          have h1 : (listBitEnc boolBitEnc rows.flatten).length + B1 * numW1 + (natEnc B1).length + (natEnc numW1).length + 1 ≤
              5 * (B1 * numW1) + 3 * W := by linarith only [hFlatL, hB1L', hNumW1L, hW100]
          have h2 := Nat.mul_le_mul h1 hlog
          have h2' : (5 * (B1 * numW1) + 3 * W) * L_out = 5 * (B1 * numW1 * L_out) + 3 * (W * L_out) := by ring
          have hWL_T : W * L_out ≤ 5 * BT := by
            have ha := Nat.mul_le_mul_left W hLout_W
            have hb : W * (5 * W) = 5 * W ^ 2 := by ring
            linarith only [ha, hb, hW2_T]
          have hBNL' : B1 * numW1 * L_out ≤ BT := by
            have := Nat.mul_le_mul_right L_out (Nat.le_add_right (B1 * numW1) TmW)
            linarith only [this, hBNL_BT]
          have hTmW_BT : TmW ≤ BT := le_trans (Nat.le_add_left TmW (B1 * numW1))
            (le_trans (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega)) hBNL_BT)
          have h3 : ((listBitEnc boolBitEnc rows.flatten).length + B1 * numW1 + (natEnc B1).length + (natEnc numW1).length + 1) *
              (min (Nat.log 2 B1) (Nat.log 2 numW1) + 2) + mulTimeBound M ((natEnc B1).length + (natEnc numW1).length) ≤ 25 * BT := by
            linarith only [h2, h2', hWL_T, hBNL', hTm2, hTmW_BT]
          have h4 := Nat.mul_le_mul (show Ctr ≤ C0 by dsimp only [C0]; omega) h3
          have h5 : C0 * (25 * BT) = 25 * D_T := by dsimp only [D_T]; ring
          linarith only [htr.1, h4, h5]
        have hTr_s : (tmFloydTransposeTyped boolBitEnc false M).spaceOf ((B1, numW1), (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)).flatten) ≤ 20 * D_S := by
          rw [listScanMap_constState_eq (g := h3NearChannelFn)]
          have hms := Nat.mul_le_mul_right (maxPushCount M.tm) hTm2
          have hsm : TmW * maxPushCount M.tm ≤ (TmS1 + TmW) * maxPushCount M.tm := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
          have h1 : (listBitEnc boolBitEnc rows.flatten).length + B1 * numW1 + (natEnc B1).length + (natEnc numW1).length + 1 +
              mulTimeBound M ((natEnc B1).length + (natEnc numW1).length) * maxPushCount M.tm ≤ 10 * BS := by
            linarith only [hFlatL, hB1N_S, hB1L', hNumW1L, hW_S, hms, hsm, hSm_S, hW100]
          have h2 := Nat.mul_le_mul (show Ctr ≤ C0 by dsimp only [C0]; omega) h1
          have h3 : C0 * (10 * BS) = 10 * D_S := by dsimp only [D_S]; ring
          linarith only [htr.2.1, h2, h3]
        have hTrOutL : (listBitEnc boolBitEnc (matTransposeD false B1 numW1 (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)).flatten)).length ≤
            4 * (B1 * numW1) + 2 := by rw [listBitEnc_boolBitEnc_length, matTransposeD_length]; rw [mul_comm numW1 B1]; omega
        have hmTr := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mB1 mNumW1) mFlat) (tmFloydTransposeTyped boolBitEnc false M) inp hmTransIn_t hmTransIn_s hTr_t hTr_s hInL hmTransIn.2.2 hTrOutL
        have hmTr_t : mTrans.timeOf inp ≤ 10 ^ 12 * D_T := by
          dsimp only [mTrans, h3Off_mTrans]; dsimp only [mB1, mNumW1, mFlat] at hmTr
          linarith only [hmTr.1, hB1N_DT, hW_DT, hW1_pos]
        have hmTr_s : mTrans.spaceOf inp ≤ 10 ^ 12 * D_S := by
          dsimp only [mTrans, h3Off_mTrans]; dsimp only [mB1, mNumW1, mFlat] at hmTr
          linarith only [hmTr.2, hB1N_DS, hW_DS, hW1_pos]
        exact ⟨hmTr_t, hmTr_s⟩
    have hDeltaOutL0 : (listBitEnc boolBitEnc (if decide (numW1 = 0) = true then [] else matTransposeD false B1 numW1 (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)).flatten)).length ≤
        4 * (B1 * numW1) + 2 := by rw [listScanMap_constState_eq (g := h3NearChannelFn)]; exact hDeltaL
    have hct := tm2Spec_cond_timeOf mIsZero mNil mTrans inp
    change (TM2Spec.cond mIsZero mNil mTrans).timeOf inp =
      2 * mIsZero.timeOf inp + 2 * (if decide (numW1 = 0) = true then mNil.timeOf inp else mTrans.timeOf inp) +
      6 * (h3NearInEnc inp).length +
      4 * (listBitEnc boolBitEnc (if decide (numW1 = 0) = true then [] else matTransposeD false B1 numW1 (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)).flatten)).length + 20 at hct
    have hcs := tm2Spec_cond_spaceOf_le mIsZero mNil mTrans inp
    change (TM2Spec.cond mIsZero mNil mTrans).spaceOf inp ≤
      mIsZero.spaceOf inp + (if decide (numW1 = 0) = true then mNil.spaceOf inp else mTrans.spaceOf inp) +
      3 * (h3NearInEnc inp).length +
      2 * (listBitEnc boolBitEnc (if decide (numW1 = 0) = true then [] else matTransposeD false B1 numW1 (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)).flatten)).length + 1 at hcs
    exact ⟨by linarith only [hct, hmIsZero_t, hbr_ts.1, hInL, hDeltaOutL0, hB1N_DT, hW_DT, hW1_pos],
      by linarith only [hcs, hmIsZero_s, hbr_ts.2, hInL, hDeltaOutL0, hB1N_DS, hW_DS, hW1_pos]⟩
  -- `mTout` (`tmXorBoolLists`) & final pair:
  have hDeltaOutL' : (listBitEnc boolBitEnc (if decide (numW1 = 0) = true then [] else matTransposeD false B1 numW1 (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)).flatten)).length ≤
      4 * (B1 * numW1) + 2 := by rw [listScanMap_constState_eq (g := h3NearChannelFn)]; exact hDeltaL
  have hmToutIn := tm_pair_ts mTin mDelta inp hmTin_t hmTin_s hmDelta_ts.1 hmDelta_ts.2 hInL hTinL hDeltaOutL'
  have hmToutIn_t : (TM2Spec.pair mTin mDelta).timeOf inp ≤ 7 * 10 ^ 12 * D_T := by linarith only [hmToutIn.1, hB1N_DT, hW_DT, hW1_pos]
  have hmToutIn_s : (TM2Spec.pair mTin mDelta).spaceOf inp ≤ 7 * 10 ^ 12 * D_S := by linarith only [hmToutIn.2.1, hB1N_DS, hW_DS, hW1_pos]
  set deltaRaw := if decide (numW1 = 0) = true then [] else matTransposeD false B1 numW1 (listScanMap (fun q => (q.1, h3NearChannelFn q.1 q.2)) cctx (List.range B1)).flatten
  have hXor := hCxor (T_in, deltaRaw) trivial; dsimp only at hXor
  have hXorInL : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (T_in, deltaRaw)).length ≤ 16 * (B1 * numW1) + 10 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hXor_t : tmXorBoolLists.timeOf (T_in, deltaRaw) ≤ 30 * D_T := by
    have h1 := Nat.mul_le_mul (show Cxor ≤ C0 by dsimp only [C0]; omega) (show (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (T_in, deltaRaw)).length + 1 ≤ 30 * BT by linarith only [hXorInL, hB1N_T, hW_T, hW1_pos])
    dsimp only [D_T]; linarith only [hXor.1, h1]
  have hXor_s : tmXorBoolLists.spaceOf (T_in, deltaRaw) ≤ 30 * D_S := by
    have h1 := Nat.mul_le_mul (show Cxor ≤ C0 by dsimp only [C0]; omega) (show (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (T_in, deltaRaw)).length + 1 ≤ 30 * BS by linarith only [hXorInL, hB1N_S, hW_S, hW1_pos])
    dsimp only [D_S]; linarith only [hXor.2.1, h1]
  have hToutOutL' : (listBitEnc boolBitEnc (xorBoolLists (T_in, deltaRaw))).length ≤ 4 * (B1 * numW1) + 2 := by
    rw [listBitEnc_boolBitEnc_length, xorBoolLists_length, hTin]
    have hmin : min ((L / cpW1 cp) * cpB1 cp) deltaRaw.length ≤ B1 * numW1 :=
      le_trans (Nat.min_le_left _ _) (le_of_eq (mul_comm _ _))
    exact le_trans (Nat.mul_le_mul_left 4 hmin) (Nat.le_add_right _ 2)
  have hmTout := tm_comp_ts (TM2Spec.pair mTin mDelta) tmXorBoolLists inp hmToutIn_t hmToutIn_s hXor_t hXor_s hInL hmToutIn.2.2 hToutOutL'
  have hmTout_t : mTout.timeOf inp ≤ 3 * 10 ^ 13 * D_T := by
    dsimp only [mTout, h3Off_mTout]; dsimp only [mTin, mDelta] at hmTout
    linarith only [hmTout.1, hB1N_DT, hW_DT, hW1_pos]
  have hmTout_s : mTout.spaceOf inp ≤ 3 * 10 ^ 13 * D_S := by
    dsimp only [mTout, h3Off_mTout]; dsimp only [mTin, mDelta] at hmTout
    linarith only [hmTout.2, hB1N_DS, hW_DS, hW1_pos]
  have hmFinal := tm_pair_ts mTout mFlags inp hmTout_t hmTout_s hmFlags_t hmFlags_s hInL hToutOutL' hFlL
  have hdistT : 10 ^ 14 * C0 * BT = 10 ^ 14 * D_T := by dsimp only [D_T]; ring
  have hdistS : 10 ^ 14 * C0 * BS = 10 ^ 14 * D_S := by dsimp only [D_S]; ring
  have hEqT : (tmH3NearOffDiag M).timeOf inp = (TM2Spec.pair mTout mFlags).timeOf inp := by
    unfold tmH3NearOffDiag; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : (tmH3NearOffDiag M).spaceOf inp = (TM2Spec.pair mTout mFlags).spaceOf inp := by
    unfold tmH3NearOffDiag; exact tmSpecCongr_spaceOf _ _ inp
  refine ⟨?_, ?_, hToutL, hCmp.2.2⟩
  · rw [hEqT]; linarith only [hmFinal.1, hdistT, hS1_DT, hB1N_DT, hNB_DT, hNB2_le, hW_DT, hW1_pos]
  · rw [hEqS]; linarith only [hmFinal.2.1, hdistS, hS1_DS, hB1N_DS, hNB_DS, hNB2_le, hW_DS, hW1_pos]

end PrimeFinTM2.TM2.CompressedConvolution

