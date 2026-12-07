import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.DyadicStageOne
import PrimeFinTM2.CompressedConvolution.SingleConvolution.SubMachineBounds

/-!
# `H₃` Near-Diagonal Off-Diagonal Evaluation

Assembles the full **Proposition 1 / Remark 4** `H₃` near-diagonal off-diagonal machine
`tmH3NearOffDiag M` on Mathlib's `Turing.FinTM2` by combining:
- `tmComputeOmega` (`SingleConvolution/Machine.lean`)
- `tmH3DyadicStage1 M` (`DyadicStageOne.lean`)
- `tmDyadicStage2 M` (`DyadicStageTwoAssembly.lean`)
- `tmConvStage3 M`, `tmStage4Companion M` (`Stages/StageThreeAndStageFourCompanion.lean`)
- `tmStage4Channel M` (`Stages/StageFourChannelFolding.lean`)
- `tmRollingFold4Chunks`, `tmBoolClipPad` (`RollingOverlapBuffer.lean`)
- `tmFloydTransposeTyped`, `tmXorBoolLists`, `tmSortDedupNat`

Proves:
1. `h3NearOffDiagFn_correct`: exact `Φ`-syndrome XOR of `nearOffDiagCount` (matching
   `h3_interval_partition` verbatim!) on every unflagged `W₂`-block, plus the
   **zero-`h`-loss** overflow bound
   `|F_near| ≤ 32 * B₂ * #{m₀ < 2 X + 2 L : 2^R4 ≤ W₁ * rH3 m₀}`.

The time and working-space bounds `tmH3NearOffDiag_bounds` are proved in `ComplexityBounds.lean`.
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

/-! ## Section 1: Pure Specifications & `H3DyadicSizeHyp` -/

/-- Input type for `tmH3NearOffDiag M`: `(T_in, ((cp, (X, (L, yI))), (e, L2)))`. -/
abbrev H3NearIn := FlatSyndromeTape × ((ConvParams × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ))
abbrev h3NearInEnc : H3NearIn → List Bool :=
  pairBitEnc (listBitEnc boolBitEnc) (pairBitEnc (pairBitEnc convParamsEnc nat3Enc) nat2Enc)

/-- Output type for `tmH3NearOffDiag M`: `(T_out, F_near)`. -/
abbrev H3NearOut := FlatSyndromeTape × List ℕ
abbrev h3NearOutEnc : H3NearOut → List Bool :=
  pairBitEnc (listBitEnc boolBitEnc) (listBitEnc natEnc)

/-- Block shift `x0_w = (yI + w * L2) / 2` for output block `w < 2 * h`. -/
def x0OfW (yI L2 w : ℕ) : ℕ := (yI + w * L2) / 2

/-- Context for per-`w` companion Stage 3+4 step: `((cp, (X, (L, yI))), (L2, ω))`. -/
abbrev H3CompWCtx := (ConvParams × (ℕ × (ℕ × ℕ))) × (ℕ × FxComplex)
abbrev h3CompWCtxEnc : H3CompWCtx → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc fxComplexEnc)

abbrev H3CompWItem := ℕ × (List (List FxComplex) × List (List FxComplex))
abbrev h3CompWItemEnc : H3CompWItem → List Bool :=
  pairBitEnc natEnc (pairBitEnc fxListListEnc fxListListEnc)

/-- Per-`w` companion Stage 3 + Stage 4 flag emission. -/
def h3NearCompWStepFn (ctx : H3CompWCtx) (item : H3CompWItem) : List ℕ :=
  let cp := ctx.1.1; let X := ctx.1.2.1; let L := ctx.1.2.2.1; let yI := ctx.1.2.2.2
  let L2 := ctx.2.1; let ω := ctx.2.2
  let x0 := x0OfW yI L2 item.1
  let I_w := stage3Fn ((cp, ω), item.2.1)
  let E_w := stage3Fn ((cp, ω), item.2.2)
  stage4CompanionFn (stage4CompParamsOf (cp, (X, (L, x0))), (I_w, E_w))

/-- Input for `tmH3NearCompanion M`: `(s1In, s1Out)`. -/
abbrev H3NearCompIn := DyadicS1In × DyadicS1Out
abbrev h3NearCompInEnc : H3NearCompIn → List Bool := pairBitEnc dyadicS1InEnc dyadicS1OutEnc

/-- Full companion pipeline (`t = B1`): dyadic Stage 2 (weighted & unweighted) →
per-`w` Stage 3 + Stage 4 companion → flatten → `sortDedupNat`. -/
def h3NearCompanionFn (q : H3NearCompIn) : List ℕ :=
  let cp := q.1.1.1; let X := q.1.1.2.1; let L := q.1.1.2.2.1; let yI := q.1.1.2.2.2
  let e := q.1.2.1; let L2 := q.1.2.2.1; let ω := q.1.2.2.2
  let alphas := q.2.1.1
  let uW := q.2.1.2.1; let vW := q.2.1.2.2
  let uU := q.2.2.1; let vU := q.2.2.2
  let twoH := 2 * 2 ^ e
  let ZW := dyadicStage2FastFn cp e (cpB1 cp) alphas uW vW
  let ZU := dyadicStage2FastFn cp e (cpB1 cp) alphas uU vU
  let items := (List.range twoH).zip (ZW.zip ZU)
  let ctx : H3CompWCtx := ((cp, (X, (L, yI))), (L2, ω))
  let raw := (items.map (h3NearCompWStepFn ctx)).flatten
  sortDedupNat raw

/-- Context for per-`w` syndrome channel Stage 3+4 step: `((cp, yI), (L2, ω))`. -/
abbrev H3ChanWCtx := (ConvParams × ℕ) × (ℕ × FxComplex)
abbrev h3ChanWCtxEnc : H3ChanWCtx → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc natEnc) (pairBitEnc natEnc fxComplexEnc)

abbrev H3ChanWItem := ℕ × List (List FxComplex)
abbrev h3ChanWItemEnc : H3ChanWItem → List Bool :=
  pairBitEnc natEnc fxListListEnc

/-- Per-`w` channel Stage 3 + local Stage 4 on `[x0_w, x0_w + 2 * L2)` (length `4 * c`). -/
def h3NearChanWStepFn (ctx : H3ChanWCtx) (item : H3ChanWItem) : List Bool :=
  let cp := ctx.1.1; let yI := ctx.1.2; let L2 := ctx.2.1; let ω := ctx.2.2
  let x0 := x0OfW yI L2 item.1
  let I_w := stage3Fn ((cp, ω), item.2)
  stage4ChannelFn (stage4ChanParamsOf (cp, (x0, (L2 + L2, x0))), I_w)

/-- Context for one syndrome channel `t < B1`: `(s1In, (alphas, (uW, vW)))`. -/
abbrev H3NearChanCtx := DyadicS1In × (List ℕ × (List (List NodePairs) × List (List NodePairs)))
abbrev h3NearChanCtxEnc : H3NearChanCtx → List Bool :=
  pairBitEnc dyadicS1InEnc
    (pairBitEnc (listBitEnc natEnc)
      (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc))))

/-- Full single-channel pipeline (`t < B1`): dyadic Stage 2 → per-`w` Stage 3 + local Stage 4 →
rolling 4-chunk fold → clip/pad to `[X, X + L)` (`numW1 = L / W1` bits). -/
def h3NearChannelFn (ctx : H3NearChanCtx) (t : ℕ) : List Bool :=
  let cp := ctx.1.1.1; let X := ctx.1.1.2.1; let L := ctx.1.1.2.2.1; let yI := ctx.1.1.2.2.2
  let e := ctx.1.2.1; let L2 := ctx.1.2.2.1; let ω := ctx.1.2.2.2
  let alphas := ctx.2.1; let uW := ctx.2.2.1; let vW := ctx.2.2.2
  let twoH := 2 * 2 ^ e
  let Zt := dyadicStage2FastFn cp e t alphas uW vW
  let items := (List.range twoH).zip Zt
  let wctx : H3ChanWCtx := ((cp, yI), (L2, ω))
  let vecs := items.map (h3NearChanWStepFn wctx)
  let c := L2 / (cpW1 cp + cpW1 cp)
  let shift := (X - yI / 2) / cpW1 cp
  let numW1 := L / cpW1 cp
  let folded := rollingFold4ChunksFn (c, vecs)
  stage4ClipPadFn ((shift, numW1), folded)

/-- Full `H₃` near-diagonal off-diagonal pure specification:
computes `ω`, runs Stage 1 (`h3DyadicStage1Fn`), runs companion (`h3NearCompanionFn`) to emit
`F_near`, evaluates all `B1` channels (`h3NearChannelFn`), transposes `(B1, numW1) ↦ (numW1, B1)`,
and XORs into `T_in`. -/
def h3NearOffDiagFn (inp : H3NearIn) : H3NearOut :=
  let T_in := inp.1
  let cp := inp.2.1.1; let X := inp.2.1.2.1; let L := inp.2.1.2.2.1; let yI := inp.2.1.2.2.2
  let e := inp.2.2.1; let L2 := inp.2.2.2
  let ω := omegaOfCp cp
  let s1In : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
  let s1Out := h3DyadicStage1Fn s1In
  let F_near := h3NearCompanionFn (s1In, s1Out)
  let cctx : H3NearChanCtx := (s1In, s1Out.1)
  let B1 := cpB1 cp
  let numW1 := L / cpW1 cp
  let delta : FlatSyndromeTape :=
    if decide (numW1 = 0) then []
    else
      let rows := (List.range B1).map (h3NearChannelFn cctx)
      matTransposeD false B1 numW1 rows.flatten
  (xorBoolLists (T_in, delta), F_near)

/-- Uniform bit-width & sparsity hypothesis bundle for `tmH3NearOffDiag_bounds`. -/
structure H3DyadicSizeHyp (cp : ConvParams) (X L yI e L2 W ρ1 ρ3 : ℕ) : Prop where
  hW1 : 1 ≤ cpW1 cp
  hQ : 1 ≤ cpQ cp
  hB1 : 1 ≤ cpB1 cp
  hB2 : 1 ≤ cpB2 cp
  hB3 : 1 ≤ cpB3 cp
  hP : 1 ≤ cpP cp
  hPJ : cpP cp ≤ cpJ cp
  hB : 4 ≤ cpB cp
  hs : 2 ≤ cpS cp
  hBJ : 1000 * (cpJ cp) ^ 2 ≤ 2 ^ cpB cp
  he : 1 ≤ e
  hyI_ev : 2 ∣ yI
  hL2_ev : 2 ∣ L2
  hW1_L2 : 2 * cpW1 cp ∣ L2
  hW3_L2 : cpW3 cp ∣ L2
  hW3_L : cpW3 cp ∣ L
  hL2_eq : L2 = cpP cp * cpB2 cp * cpW3 cp
  hShift_le : X ≤ yI / 2 + L
  hW_base :
    (convParamsEnc cp).length + 4 * cpB cp + 4 * cpB3 cp + cpS cp + cpB2 cp * cpR4 cp +
      (natEnc (2 ^ e)).length + 200 ≤ W
  hX_W : (natEnc X).length ≤ W
  hL_W : (natEnc L).length ≤ W
  hyI_W : (natEnc yI).length ≤ W
  he_W : (natEnc e).length ≤ W
  hL2_W : (natEnc L2).length ≤ W
  h2L2_W : (natEnc (2 * L2)).length ≤ W
  hyhL_W : (natEnc (yI + 2 ^ e * L2)).length ≤ W
  h2XLL_W : (natEnc (2 * X + 2 * L)).length ≤ W
  hW3_W : (natEnc (cpW3 cp)).length ≤ W
  hB2W3_W : (natEnc (cpB2 cp * cpW3 cp)).length ≤ W
  hXhi_W : (natEnc (X + L)).length ≤ W
  hCap_W : (natEnc ((cpJ cp + 1) * cpB2 cp + 1)).length ≤ W
  hMaxPos_W : (natEnc ((yI + 2 * 2 ^ e * L2) / 2 + 2 * cpQ cp * cpW1 cp +
      cpJ cp * (cpB2 cp * cpW3 cp) + (cpB2 cp + cpB2 cp) * cpW3 cp)).length ≤ W
  hblk : ∀ (isX isW : Bool) (σ : ℕ), σ < 2 ^ e →
    let xs := if isX then oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L))
      else h3ReversedSquares (yI + σ * L2) (yI + (σ + 1) * L2)
    2 * (cpB cp + (natEnc (if isW then (xs.map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum else xs.length)).length) + 10 ≤ W ∧
    (stage1HalfFastFn ((cp, (isX, isW)), (omegaOfCp cp, xs))).1.length ≤ ρ3
  hAlLen : (h3DyadicStage1Fn ((cp, (X, (L, yI))), (e, (L2, omegaOfCp cp)))).1.1.length ≤ ρ1

/-! ## Section 2: Pure Exactness & Zero-`h`-Loss Overflow Bound (`h3NearOffDiagFn_correct`) -/

/-- If `W2 ∣ X` and `W2 ∣ L`, and `pos0 ∈ [X, X + L)`, then any `pos` in the same `W2`-block
also lies in `[X, X + L)`. Hence being unflagged on `[X, X + L)` implies being unflagged on ANY
other interval `[X', X' + L')` (in particular `[x0_w, x0_w + 2 * L2)`)! -/
private lemma stage4Flags_unflagged_transfer {W1 W2 Q B2 R4 J X L X' L' x0 : ℕ}
    {I_vals E_vals : List ℕ}
    (hW2 : 1 ≤ W2) (hW2X : W2 ∣ X) (hW2L : W2 ∣ L)
    {pos0 : ℕ} (hlo : X ≤ pos0) (hhi : pos0 < X + L)
    (hunf : pos0 / W2 ∉ stage4FlagsFromCompanion W1 W2 Q B2 R4 J X L x0 I_vals E_vals) :
    pos0 / W2 ∉ stage4FlagsFromCompanion W1 W2 Q B2 R4 J X' L' x0 I_vals E_vals := by
  intro hmem
  apply hunf
  unfold stage4FlagsFromCompanion at hmem ⊢
  rcases List.mem_flatMap.mp hmem with ⟨r, hr, hmem1⟩
  rcases List.mem_flatMap.mp hmem1 with ⟨k, hk, hmem2⟩
  dsimp only at hmem2
  split_ifs at hmem2 with hflag
  swap; · simp at hmem2
  rcases List.mem_filterMap.mp hmem2 with ⟨j, hj, hopt⟩
  split_ifs at hopt with hpos'
  have hdiv : (x0 + (k * B2 + j + r / Q) * (Q * W1) + r % Q * W1) / W2 = pos0 / W2 :=
    Option.some.inj hopt
  rcases hW2X with ⟨a, rfl⟩
  rcases hW2L with ⟨b, rfl⟩
  set pos := x0 + (k * B2 + j + r / Q) * (Q * W1) + r % Q * W1
  have ha_le : a ≤ pos0 / W2 := by
    have := Nat.div_le_div_right (c := W2) hlo
    rwa [Nat.mul_div_right a (by omega)] at this
  have hlt_ab : pos0 / W2 < a + b := by
    have hsum : W2 * a + W2 * b = W2 * (a + b) := by ring
    exact Nat.div_lt_of_lt_mul (by omega)
  have hpos_lo : W2 * a ≤ pos := by
    have := Nat.mul_le_mul_left W2 (hdiv ▸ ha_le : a ≤ pos / W2)
    have hdm := Nat.div_add_mod pos W2
    omega
  have hpos_hi : pos < W2 * a + W2 * b := by
    have h1 : pos / W2 + 1 ≤ a + b := by omega
    have h2 : W2 * (pos / W2 + 1) ≤ W2 * (a + b) := Nat.mul_le_mul_left W2 h1
    have h3 : W2 * (pos / W2 + 1) = W2 * (pos / W2) + W2 := by ring
    have h4 : W2 * (a + b) = W2 * a + W2 * b := by ring
    have hdm := Nat.div_add_mod pos W2
    have hml := Nat.mod_lt pos hW2
    omega
  refine List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨k, hk, ?_⟩⟩
  simp only [hflag, ↓reduceIte]
  exact List.mem_filterMap.mpr ⟨j, hj, by simp [pos, hpos_lo, hpos_hi, hdiv]⟩

/-- For every `w < 2 * h` and `d`, every `(a, b)` pair counted by `dyadicPairsForW h w us vs` at `d`
corresponds injectively to a valid `H₃` representation `(a0, b0)` of `m0 = x0_w + d < 2 * X + 2 * L`!
Hence:
1. `multiPairConv (dyadicPairsForW h w us vs) d ≤ PrimeMTM.rH3 (x0OfW yI L2 w + d)`;
2. If `multiPairConv (dyadicPairsForW h w us vs) d ≥ 1`, then `x0OfW yI L2 w + d < 2 * X + 2 * L`. -/
lemma dyadicPairsForW_le_rH3 {X L yI h L2 w d : ℕ}
    (hyI_ev : 2 ∣ yI) (hL2_ev : 2 ∣ L2) :
    let us := h3NearUsFn (((yI, L2), (X, L)), h)
    let vs := h3NearVsFn ((yI, L2), h)
    let m0 := x0OfW yI L2 w + d
    multiPairConv (dyadicPairsForW h w us vs) d ≤ PrimeMTM.rH3 m0 ∧
    (1 ≤ multiPairConv (dyadicPairsForW h w us vs) d → m0 < 2 * X + 2 * L) := by
  intro us vs m0
  rw [multiPairConv_dyadicPairsForW]
  set S_all := (Finset.Icc 1 (2 * m0) ×ˢ Finset.Icc 1 m0).filter
    (fun p => Odd p.1 ∧ 2 * p.2 ≤ p.1 ∧ p.1 ^ 2 - 2 * p.2 ^ 2 = m0)
  have hpair_eq : ∀ σ < h, ∀ σ' < h, σ' < σ → 2 * σ - σ' - 1 = w →
      listConv (us.getD σ []) (vs.getD σ' []) d =
        (S_all.filter (fun p => yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
          yI + σ' * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ' + 1) * L2)).card := by
    intro σ hσ σ' hσ' hlt hw
    rw [h3NearUsFn_getD X L yI h L2 σ hσ, h3NearVsFn_getD yI h L2 σ' hσ']
    set loA := yI + σ * L2
    set hiA := min (yI + (σ + 1) * L2) (2 * X + 2 * L)
    set loB := yI + σ' * L2
    set hiB := yI + (σ' + 1) * L2
    have hhiB_ev : 2 ∣ hiB := dvd_add hyI_ev (dvd_mul_of_dvd_right hL2_ev _)
    have hsep : hiB ≤ loA := by
      dsimp only [hiB, loA]; exact Nat.add_le_add_left (Nat.mul_le_mul_right L2 hlt) yI
    have hsh : x0OfW yI L2 w + hiB / 2 = loA := by
      rcases hyI_ev with ⟨y0, hy0⟩; rcases hL2_ev with ⟨l0, hl0⟩
      have h1 : yI + w * L2 = 2 * (y0 + w * l0) := by rw [hy0, hl0]; ring
      have h2 : hiB = 2 * (y0 + (σ' + 1) * l0) := by dsimp only [hiB]; rw [hy0, hl0]; ring
      dsimp only [x0OfW, loA]; rw [h1, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide), hy0, hl0]
      have h2s : w + (σ' + 1) = 2 * σ := by omega
      calc y0 + w * l0 + (y0 + (σ' + 1) * l0) = 2 * y0 + (w + (σ' + 1)) * l0 := by ring
        _ = 2 * y0 + (2 * σ) * l0 := by rw [h2s]
        _ = 2 * y0 + σ * (2 * l0) := by ring
    set M := hiA + hiB + 1
    have hxsM : ∀ x ∈ oddSquaresShifted loA hiA, x < M := fun x hx => by
      rcases (oddSquaresShifted_mem_iff loA hiA x).mp hx with ⟨a, _, _, hhi, rfl⟩; omega
    have hysM : ∀ y ∈ h3ReversedSquares loB hiB, y < M := fun y hy => by
      rcases (h3ReversedSquares_mem_iff hhiB_ev y).mp hy with ⟨b, _, _, hhi, rfl⟩; omega
    rw [listConv_eq_sum_filter hxsM hysM]
    set T := (Finset.range M ×ˢ Finset.range M).filter fun xy =>
      xy.1 + xy.2 = d ∧ xy.1 ∈ oddSquaresShifted loA hiA ∧ xy.2 ∈ h3ReversedSquares loB hiB
    have hsum_eq_T : (∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M,
        if x + y = d then (oddSquaresShifted loA hiA).count x * (h3ReversedSquares loB hiB).count y else 0) = T.card := by
      rw [← Finset.sum_product', Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [nodup_count_eq_ite (oddSquaresShifted_nodup loA hiA) xy.1,
          nodup_count_eq_ite (h3ReversedSquares_nodup hhiB_ev) xy.2]
      by_cases h1 : xy.1 + xy.2 = d <;> by_cases h2 : xy.1 ∈ oddSquaresShifted loA hiA <;>
        by_cases h3 : xy.2 ∈ h3ReversedSquares loB hiB <;> simp [h1, h2, h3]
    rw [hsum_eq_T]; symm
    refine Finset.card_bij (fun p _ => (p.1 ^ 2 - loA, hiB / 2 - 2 * p.2 ^ 2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp; rcases hp with ⟨hpS, hloA, hhiA, hloB, hhiB⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpS
      rcases hpS with ⟨⟨⟨_, _⟩, ⟨hb1, _⟩⟩, ha_odd, h2ba, hsub⟩
      have h4b : 4 * p.2 ^ 2 ≤ p.1 ^ 2 := by nlinarith only [h2ba]
      have hsum : p.1 ^ 2 = m0 + 2 * p.2 ^ 2 := by omega
      have h2b_le : 2 * p.2 ^ 2 ≤ hiB / 2 := by omega
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by dsimp only [m0] at hsum; omega,
        (oddSquaresShifted_mem_iff loA hiA _).mpr ⟨p.1, ha_odd, hloA, hhiA, rfl⟩,
        (h3ReversedSquares_mem_iff hhiB_ev _).mpr ⟨p.2, hb1, hloB, hhiB, rfl⟩⟩
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_filter] at hp1 hp2
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      have hsq1 : p1.1 ^ 2 = p2.1 ^ 2 := by omega
      have ha : p1.1 = p2.1 := by nlinarith only [hsq1]
      have h2b1 : 2 * p1.2 ^ 2 ≤ hiB / 2 := by omega
      have h2b2 : 2 * p2.2 ^ 2 ≤ hiB / 2 := by omega
      have hsq2 : p1.2 ^ 2 = p2.2 ^ 2 := by omega
      have hb : p1.2 = p2.2 := by nlinarith only [hsq2]
      exact Prod.ext ha hb
    · intro xy hxy
      rw [Finset.mem_filter] at hxy; rcases hxy with ⟨_, hsum_xy, hmem1, hmem2⟩
      rcases (oddSquaresShifted_mem_iff loA hiA xy.1).mp hmem1 with ⟨a, ha_odd, hloA, hhiA, hax⟩
      rcases (h3ReversedSquares_mem_iff hhiB_ev xy.2).mp hmem2 with ⟨b, hb1, hloB, hhiB, hby⟩
      have h2b_le : 2 * b ^ 2 ≤ hiB / 2 := by omega
      have hsub : a ^ 2 - 2 * b ^ 2 = m0 := by dsimp only [m0]; omega
      have h4b_lt : 4 * b ^ 2 < a ^ 2 := by omega
      have h2ba : 2 * b ≤ a := by nlinarith only [h4b_lt]
      have ha1 : 1 ≤ a := by rcases ha_odd with ⟨k, rfl⟩; omega
      have hm1 : 1 ≤ m0 := by omega
      have ha_sq_le : a ^ 2 ≤ 2 * m0 := by omega
      have ha_le : a ≤ 2 * m0 := by nlinarith only [ha1, ha_sq_le]
      have hb_sq_le : b ^ 2 ≤ m0 := by omega
      have hb_le : b ≤ m0 := by nlinarith only [hb1, hb_sq_le]
      refine ⟨(a, b), ?_, Prod.ext hax hby⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_le⟩,
        Finset.mem_Icc.mpr ⟨hb1, hb_le⟩⟩, ha_odd, h2ba, hsub⟩, hloA, hhiA, hloB, hhiB⟩
  -- Rewrite double sum as disjoint `biUnion` inside `S_all`!
  let cell : ℕ × ℕ → Finset (ℕ × ℕ) := fun s =>
    if s.2 < s.1 ∧ 2 * s.1 - s.2 - 1 = w then
      S_all.filter (fun p => yI + s.1 * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (s.1 + 1) * L2) (2 * X + 2 * L) ∧
        yI + s.2 * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (s.2 + 1) * L2)
    else ∅
  have hsum_eq : (∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
      if σ' < σ ∧ 2 * σ - σ' - 1 = w then listConv (us.getD σ []) (vs.getD σ' []) d else 0) =
      ((Finset.range h ×ˢ Finset.range h).biUnion cell).card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun σ' hσ' => ?_
      dsimp only [cell]
      by_cases hc : σ' < σ ∧ 2 * σ - σ' - 1 = w
      · simp only [hc, and_self, ↓reduceIte]
        exact hpair_eq σ (Finset.mem_range.mp hσ) σ' (Finset.mem_range.mp hσ') hc.1 hc.2
      · simp only [hc, ↓reduceIte, Finset.card_empty]
    · intro s1 _ s2 _ hne
      change Disjoint (cell s1) (cell s2)
      rw [Finset.disjoint_left]; intro p hp1 hp2
      dsimp only [cell] at hp1 hp2
      by_cases hc1 : s1.2 < s1.1 ∧ 2 * s1.1 - s1.2 - 1 = w
      · simp only [hc1, and_self, ↓reduceIte] at hp1
        by_cases hc2 : s2.2 < s2.1 ∧ 2 * s2.1 - s2.2 - 1 = w
        · simp only [hc2, and_self, ↓reduceIte] at hp2
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          have hs1_eq : s1.1 = s2.1 := by
            by_contra hne1
            rcases lt_or_gt_of_ne hne1 with hlt | hgt
            · have : (s1.1 + 1) * L2 ≤ s2.1 * L2 := Nat.mul_le_mul_right L2 hlt; omega
            · have : (s2.1 + 1) * L2 ≤ s1.1 * L2 := Nat.mul_le_mul_right L2 hgt; omega
          have hs2_eq : s1.2 = s2.2 := by
            by_contra hne2
            rcases lt_or_gt_of_ne hne2 with hlt | hgt
            · have : (s1.2 + 1) * L2 ≤ s2.2 * L2 := Nat.mul_le_mul_right L2 hlt; omega
            · have : (s2.2 + 1) * L2 ≤ s1.2 * L2 := Nat.mul_le_mul_right L2 hgt; omega
          exact hne (Prod.ext hs1_eq hs2_eq)
        · simp only [hc2, ↓reduceIte] at hp2; simp at hp2
      · simp only [hc1, ↓reduceIte] at hp1; simp at hp1
  rw [hsum_eq]
  have hsub : (Finset.range h ×ˢ Finset.range h).biUnion cell ⊆ S_all := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨s, _, hps⟩
    dsimp only [cell] at hps
    by_cases hc : s.2 < s.1 ∧ 2 * s.1 - s.2 - 1 = w
    · simp only [hc, and_self, ↓reduceIte] at hps
      exact (Finset.mem_filter.mp hps).1
    · simp only [hc, ↓reduceIte] at hps; simp at hps
  refine ⟨Finset.card_le_card hsub, fun hpos => ?_⟩
  have hne : ((Finset.range h ×ˢ Finset.range h).biUnion cell).Nonempty := Finset.card_pos.mp hpos
  rcases hne with ⟨p, hp⟩
  rcases Finset.mem_biUnion.mp hp with ⟨s, _, hps⟩
  dsimp only [cell] at hps
  by_cases hc : s.2 < s.1 ∧ 2 * s.1 - s.2 - 1 = w
  · simp only [hc, and_self, ↓reduceIte] at hps
    have hpS := (Finset.mem_filter.mp hps).1
    have hpF := (Finset.mem_filter.mp hps).2
    have hsub_eq := (Finset.mem_filter.mp hpS).2.2.2
    have ha_lt : p.1 ^ 2 < 2 * X + 2 * L := lt_of_lt_of_le hpF.2.1 (Nat.min_le_right _ _)
    omega
  · simp only [hc, ↓reduceIte] at hps; simp at hps

set_option maxHeartbeats 1200000 in
/-- **Master Correctness & Zero-`h`-Loss Overflow Theorem for `h3NearOffDiagFn`:**
Under `DyadicConvPrec cp e A A_sum` and standard divisibility hypotheses:
1. `F_near` is strictly ascending;
2. `F_near.length ≤ 32 * cpB2 cp * #{m0 < 2 * X + 2 * L : 2^R4 ≤ W1 * rH3 m0}` (ZERO `h` loss!);
3. `T_out.length = (L / cpW1 cp) * cpB1 cp`;
4. On every unflagged `W2`-block `(X + i * W1) / W2 ∉ F_near` and every channel `t < B1`,
   `T_out` XORs the exact channel-`t` syndrome of `nearOffDiagCount` (matching
   `h3_interval_partition` verbatim!) into `T_in`! -/
theorem h3NearOffDiagFn_correct
    (cp : ConvParams) (X L yI e L2 A A_sum : ℕ) (T_in : FlatSyndromeTape)
    (hTin : T_in.length = (L / cpW1 cp) * cpB1 cp)
    (hW1 : 1 ≤ cpW1 cp) (hQ : 1 ≤ cpQ cp) (hB2 : 1 ≤ cpB2 cp)
    (hP : 1 ≤ cpP cp) (hPJ : cpP cp ≤ cpJ cp) (he : 1 ≤ e)
    (hW1W2 : cpW1 cp ∣ cpW2 cp) (hW2W3 : cpW2 cp ∣ cpW3 cp)
    (hW3X : cpW3 cp ∣ X) (hW3L : cpW3 cp ∣ L)
    (h2W3yI : 2 * cpW3 cp ∣ yI) (h2W3L2 : 2 * cpW3 cp ∣ L2)
    (hyI_le : yI ≤ 2 * X) (hL2_eq : L2 = cpP cp * cpB2 cp * cpW3 cp)
    (hus_A : ∀ σ < 2 ^ e, ∀ u < cpW3 cp, ∀ k < cpP cp,
      packWeightedCoeff (cpB2 cp) (cpW3 cp) (cpR4 cp) ((h3NearUsFn (((yI, L2), (X, L)), 2 ^ e)).getD σ []) u k ≤ A ∧
      packUnweightedCoeff (cpB2 cp) (cpW3 cp) ((h3NearUsFn (((yI, L2), (X, L)), 2 ^ e)).getD σ []) u k ≤ A)
    (hvs_A : ∀ σ' < 2 ^ e, ∀ v < cpW3 cp, ∀ k < cpP cp,
      packWeightedCoeff (cpB2 cp) (cpW3 cp) (cpR4 cp) ((h3NearVsFn ((yI, L2), 2 ^ e)).getD σ' []) v k ≤ A ∧
      packUnweightedCoeff (cpB2 cp) (cpW3 cp) ((h3NearVsFn ((yI, L2), 2 ^ e)).getD σ' []) v k ≤ A)
    (hus_sum : ∀ σ < 2 ^ e,
      (((h3NearUsFn (((yI, L2), (X, L)), 2 ^ e)).getD σ []).map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum ≤ A_sum ∧
      ((h3NearUsFn (((yI, L2), (X, L)), 2 ^ e)).getD σ []).length ≤ A_sum)
    (hvs_sum : ∀ σ' < 2 ^ e,
      (((h3NearVsFn ((yI, L2), 2 ^ e)).getD σ' []).map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum ≤ A_sum ∧
      ((h3NearVsFn ((yI, L2), 2 ^ e)).getD σ' []).length ≤ A_sum)
    (hPrec : DyadicConvPrec cp e A A_sum) :
    let h := 2 ^ e
    let out := h3NearOffDiagFn (T_in, ((cp, (X, (L, yI))), (e, L2)))
    let nearOffDiagCount : ℕ → ℕ := fun m =>
      ∑ w ∈ Finset.range (2 * h),
        ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
          if σ' < σ ∧ 2 * σ - σ' - 1 = w ∧ (yI + w * L2) / 2 ≤ m then
            listConv
              (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L)))
              (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2))
              (m - (yI + w * L2) / 2)
          else 0
    out.2.Pairwise (· < ·) ∧
    out.2.length ≤ 32 * cpB2 cp *
      ((Finset.range (2 * X + 2 * L)).filter (fun m0 => 2 ^ cpR4 cp ≤ cpW1 cp * PrimeMTM.rH3 m0)).card ∧
    out.1.length = (L / cpW1 cp) * cpB1 cp ∧
    (∀ i < L / cpW1 cp, (X + i * cpW1 cp) / cpW2 cp ∉ out.2 → ∀ t < cpB1 cp,
      out.1.getD (i * cpB1 cp + t) false =
        xor (T_in.getD (i * cpB1 cp + t) false)
          (syndromeBit (cpW1 cp) (cpR2 cp) (cpPf2 cp) t
            (fun u => decide (nearOffDiagCount (X + i * cpW1 cp + u) % 2 = 1)))) := by
  intro h out nearOffDiagCount
  set W1 := cpW1 cp; set W2 := cpW2 cp; set Q := cpQ cp; set W3 := cpW3 cp
  set B1 := cpB1 cp; set B2 := cpB2 cp; set R2 := cpR2 cp; set P_f2 := cpPf2 cp
  set R4 := cpR4 cp; set P := cpP cp; set J := cpJ cp; set ω := omegaOfCp cp
  set numW1 := L / W1
  have hJ_pos : 1 ≤ J := le_trans hP hPJ
  have hW3_pos : 1 ≤ W3 := Nat.mul_pos hQ hW1
  have hW2_pos : 1 ≤ W2 := by
    rcases hW2W3 with ⟨m, hm⟩
    by_contra h0
    have hW20 : W2 = 0 := by omega
    rw [hW20, zero_mul] at hm
    omega
  have hL2_pos : 1 ≤ L2 := by rw [hL2_eq]; exact Nat.mul_pos (Nat.mul_pos hP hB2) hW3_pos
  have hyI_ev : 2 ∣ yI := dvd_trans (dvd_mul_right 2 W3) h2W3yI
  have hL2_ev : 2 ∣ L2 := dvd_trans (dvd_mul_right 2 W3) h2W3L2
  have hW3_yI2 : W3 ∣ yI / 2 := by rcases h2W3yI with ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hk, mul_assoc, Nat.mul_div_right _ (by decide)]
  have hW3_L22 : W3 ∣ L2 / 2 := by rcases h2W3L2 with ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hk, mul_assoc, Nat.mul_div_right _ (by decide)]
  have hW3_x0 : ∀ w, W3 ∣ x0OfW yI L2 w := fun w => by
    rcases h2W3yI with ⟨a, ha⟩; rcases h2W3L2 with ⟨b, hb⟩
    refine ⟨a + w * b, ?_⟩
    dsimp only [x0OfW]
    have h1 : yI + w * L2 = 2 * (W3 * (a + w * b)) := by rw [ha, hb]; ring
    rw [h1, Nat.mul_div_right _ (by decide)]
  have hW3_2L2 : W3 ∣ (L2 + L2) := by
    have : L2 + L2 = 2 * L2 := by ring
    rw [this]; exact dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left W3 2) h2W3L2) 2
  have hW1_W3 : W1 ∣ W3 := dvd_mul_left W1 Q
  have hW1_X : W1 ∣ X := dvd_trans hW1_W3 hW3X
  have hW1_L : W1 ∣ L := dvd_trans hW1_W3 hW3L
  have hW1_yI2 : W1 ∣ yI / 2 := dvd_trans hW1_W3 hW3_yI2
  have hW1_L22 : W1 ∣ L2 / 2 := dvd_trans hW1_W3 hW3_L22
  have hW2_X : W2 ∣ X := dvd_trans hW2W3 hW3X
  have hW2_L : W2 ∣ L := dvd_trans hW2W3 hW3L
  have hL2_c : L2 / (W1 + W1) = (L2 / 2) / W1 := by
    rw [show W1 + W1 = 2 * W1 by ring, Nat.div_div_eq_div_mul]
  set c := L2 / (W1 + W1)
  have hc_mul : c * W1 = L2 / 2 := by
    rw [hL2_c]; exact Nat.div_mul_cancel hW1_L22
  have hc_pos : 1 ≤ c := by
    have h1 : 2 * W1 ≤ L2 := by
      rcases h2W3L2 with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have h2W1_le : 2 * W1 ≤ 2 * W3 := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left W1 hQ)
      calc 2 * W1 ≤ 2 * W3 := h2W1_le
        _ = 2 * W3 * 1 := (mul_one _).symm
        _ ≤ 2 * W3 * k := Nat.mul_le_mul_left _ hk1
        _ = L2 := hk.symm
    have h2 : L2 / 2 ≥ W1 := by omega
    by_contra h0
    have hc0 : c = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hc0, zero_mul] at hc_mul
    omega
  have h4c_eq : (L2 + L2) / W1 = 4 * c := by
    have h1 : L2 + L2 = 4 * (L2 / 2) := by rcases hL2_ev with ⟨k, hk⟩; rw [hk, Nat.mul_div_right _ (by decide)]; ring
    rw [h1, ← hc_mul, show 4 * (c * W1) = (4 * c) * W1 by ring, Nat.mul_div_left _ hW1]
  -- Connect `s1Out` to `dyadic_stage123_exact`!
  set us := h3NearUsFn (((yI, L2), (X, L)), h)
  set vs := h3NearVsFn ((yI, L2), h)
  set s1In : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
  set s1Out := h3DyadicStage1Fn s1In
  set alphas := s1Out.1.1
  set uW := s1Out.1.2.1; set vW := s1Out.1.2.2
  set uU := s1Out.2.1; set vU := s1Out.2.2
  have hus_lt : ∀ σ < h, ∀ a ∈ us.getD σ [], a < P * B2 * W3 := fun σ hσ a ha =>
    hL2_eq ▸ h3NearUs_mem_lt X L yI h L2 σ hσ a ha
  have hvs_lt : ∀ σ' < h, ∀ b ∈ vs.getD σ' [], b < P * B2 * W3 := fun σ' hσ' b hb =>
    hL2_eq ▸ h3NearVs_mem_lt yI h L2 σ' hσ' hyI_ev hL2_ev b hb
  have hallTags_lt : ∀ tl ∈ (dyadicS1HalfBuildFn (((cp, (true, true)), (ω, h)), us)).1 ++
      (dyadicS1HalfBuildFn (((cp, (true, false)), (ω, h)), us)).1, ∀ tag ∈ tl, tag < Q * W1 := by
    intro tl htl tag htag
    rcases List.mem_append.mp htl with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨s, hs, rfl⟩
      rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
      rcases List.mem_iff_getElem.mp hxs with ⟨σ, hσ, rfl⟩
      have hσ' : σ < h := by rw [← h3NearUsFn_length ((yI, L2), (X, L)) h]; exact hσ
      have hget : us.getD σ [] = us[σ]'hσ := by simp [List.getD_eq_getElem?_getD, hσ]
      exact stage1HalfFastFn_tags_lt cp true true ω _ hW1 hQ hB2 hP hPJ (fun x hx => hus_lt σ hσ' x (hget ▸ hx)) tag htag
    · rcases List.mem_map.mp h2 with ⟨s, hs, rfl⟩
      rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
      rcases List.mem_iff_getElem.mp hxs with ⟨σ, hσ, rfl⟩
      have hσ' : σ < h := by rw [← h3NearUsFn_length ((yI, L2), (X, L)) h]; exact hσ
      have hget : us.getD σ [] = us[σ]'hσ := by simp [List.getD_eq_getElem?_getD, hσ]
      exact stage1HalfFastFn_tags_lt cp true false ω _ hW1 hQ hB2 hP hPJ (fun x hx => hus_lt σ hσ' x (hget ▸ hx)) tag htag
  obtain ⟨hal_pw, hal_lt, hal_all⟩ := dyadicCollectAlphas_spec Q W1 hQ _ hallTags_lt
  have hal_cov : ∀ (isW : Bool) (σ : ℕ), σ < h →
      ∀ tag ∈ (stage1HalfFastFn ((cp, (true, isW)), (ω, us.getD σ []))).1, tag / Q ∈ alphas := by
    intro isW σ hσ tag htag
    have hlt : σ < us.length := by rw [h3NearUsFn_length]; exact hσ
    have hmem : us.getD σ [] ∈ us := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
    refine hal_all _ ?_ tag htag
    cases isW
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, rfl⟩)
  have h123 := dyadic_stage123_exact cp e A A_sum us vs
    (h3NearUsFn_length _ h) (h3NearVsFn_length _ h)
    hus_lt hvs_lt hus_A hvs_A hus_sum hvs_sum hPrec alphas hal_pw hal_lt hal_cov
  dsimp only at h123
  -- Notice `uW, vW, uU, vU` are DEFINITIONALLY identical to `buildNode true / false` in `h123`!
  have hchunk_mem_len : ∀ (xs : List NodePairs), xs.length = J * h →
      ∀ row ∈ chunkExactFast J h xs, row.length = h := by
    intro xs hxs row hrow
    rw [chunkExactFast_eq_chunkExact xs hxs] at hrow
    unfold chunkExact at hrow
    rcases List.mem_map.mp hrow with ⟨k, hk, rfl⟩
    have hk' := List.mem_range.mp hk
    rw [List.length_take, List.length_drop, hxs]
    have : (k + 1) * h ≤ J * h := Nat.mul_le_mul_right h hk'
    have : k * h + h ≤ J * h := by linarith
    omega
  have huW_sub : ∀ u ∈ uW, u.length = h := hchunk_mem_len _ (matTransposeD_length _ _ _ _)
  have hvW_sub : ∀ v ∈ vW, v.length = h := hchunk_mem_len _ (matTransposeD_length _ _ _ _)
  have huU_sub : ∀ u ∈ uU, u.length = h := hchunk_mem_len _ (matTransposeD_length _ _ _ _)
  have hvU_sub : ∀ v ∈ vU, v.length = h := hchunk_mem_len _ (matTransposeD_length _ _ _ _)
  have hZW_eq : dyadicStage2FastFn cp e B1 alphas uW vW = dyadicStage2Fn cp e B1 alphas uW vW :=
    dyadicStage2FastFn_eq cp e B1 alphas uW vW he huW_sub hvW_sub
  have hZU_eq : dyadicStage2FastFn cp e B1 alphas uU vU = dyadicStage2Fn cp e B1 alphas uU vU :=
    dyadicStage2FastFn_eq cp e B1 alphas uU vU he huU_sub hvU_sub
  have hZt_eq : ∀ t, dyadicStage2FastFn cp e t alphas uW vW = dyadicStage2Fn cp e t alphas uW vW :=
    fun t => dyadicStage2FastFn_eq cp e t alphas uW vW he huW_sub hvW_sub
  have hZW_len : (dyadicStage2FastFn cp e B1 alphas uW vW).length = 2 * h := by
    rw [hZW_eq]; exact (h123.1 B1 le_rfl).1
  have hZU_len : (dyadicStage2FastFn cp e B1 alphas uU vU).length = 2 * h := by
    rw [hZU_eq]; exact h123.2.1
  -- Companion flags characterization:
  set ZW := dyadicStage2FastFn cp e B1 alphas uW vW
  set ZU := dyadicStage2FastFn cp e B1 alphas uU vU
  set compItems := (List.range (2 * h)).zip (ZW.zip ZU)
  set compCtx : H3CompWCtx := ((cp, (X, (L, yI))), (L2, ω))
  set compRaw := (compItems.map (h3NearCompWStepFn compCtx)).flatten
  have hF_eq : out.2 = sortDedupNat compRaw := rfl
  have hCompItems_len : compItems.length = 2 * h := by
    simp [compItems, hZW_len, hZU_len]
  have hCompItems_getD : ∀ w < 2 * h, compItems.getD w (0, ([], [])) = (w, (ZW.getD w [], ZU.getD w [])) := by
    intro w hw
    have hw1 : w < (List.range (2 * h)).length := by simp [hw]
    have hw2 : w < ZW.length := by rw [hZW_len]; exact hw
    have hw3 : w < ZU.length := by rw [hZU_len]; exact hw
    have hw23 : w < (ZW.zip ZU).length := by simp [hw2, hw3]
    have hw_all : w < compItems.length := by rw [hCompItems_len]; exact hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_all, Option.getD_some]
    dsimp only [compItems]
    rw [List.getElem_zip, List.getElem_range, List.getElem_zip]
    simp [List.getD_eq_getElem?_getD, hw2, hw3]
  have hCompStep_eq : ∀ w < 2 * h,
      h3NearCompWStepFn compCtx (w, (ZW.getD w [], ZU.getD w [])) =
        stage4FlagsFromCompanion W1 W2 Q B2 R4 J X L (x0OfW yI L2 w)
          (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w [])) := by
    intro w hw
    dsimp only [h3NearCompWStepFn, compCtx, stage4CompParamsOf]
    have hIlen : (stage3Fn ((cp, ω), ZW.getD w [])).length = 2 * Q * J := by
      rw [hZW_eq]; exact ((h123.1 B1 le_rfl).2 w hw).1
    have hElen : (stage3Fn ((cp, ω), ZU.getD w [])).length = 2 * Q * J := by
      rw [hZU_eq]; exact (h123.2.2 w hw).1
    exact stage4CompanionFn_eq hJ_pos hIlen hElen
  -- 1. Strict ascending `F_near`:
  have hF_pw : out.2.Pairwise (· < ·) := by rw [hF_eq]; exact sortDedupNat_strict _
  -- 2. Zero-`h`-loss overflow bound:
  have hF_ov : out.2.length ≤ 32 * B2 *
      ((Finset.range (2 * X + 2 * L)).filter (fun m0 => 2 ^ R4 ≤ W1 * PrimeMTM.rH3 m0)).card := by
    rw [hF_eq]
    have h1 : (sortDedupNat compRaw).length ≤ compRaw.length := sortDedupNat_length_le _
    have h2 : compRaw.length = ∑ w ∈ Finset.range (2 * h),
        (stage4FlagsFromCompanion W1 W2 Q B2 R4 J X L (x0OfW yI L2 w)
          (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))).length := by
      dsimp only [compRaw]
      rw [List.length_flatten, List.map_map]
      have hsum_list : ∀ (ls : List H3CompWItem) (f : H3CompWItem → ℕ),
          (ls.map f).sum = ∑ w ∈ Finset.range ls.length, f (ls.getD w (0, ([], []))) := by
        intro ls f; induction ls with
        | nil => simp
        | cons a tl ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
          simp [add_comm]
      rw [hsum_list, hCompItems_len]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw' := Finset.mem_range.mp hw
      simp only [Function.comp_apply, hCompItems_getD w hw', hCompStep_eq w hw']
    set Sov := (Finset.range (2 * X + 2 * L)).filter (fun m0 => 2 ^ R4 ≤ W1 * PrimeMTM.rH3 m0)
    let Wset : ℕ → Finset ℕ := fun w =>
      (Finset.range (2 * P * B2 * W3)).filter fun d =>
        2 ^ R4 ≤ W1 * multiPairConv (dyadicPairsForW h w us vs) d
    have h3 : ∑ w ∈ Finset.range (2 * h),
        (stage4FlagsFromCompanion W1 W2 Q B2 R4 J X L (x0OfW yI L2 w)
          (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))).length ≤
        ∑ w ∈ Finset.range (2 * h), (8 * B2 * (Wset w).card) := by
      refine Finset.sum_le_sum fun w hw => ?_
      have hw' := Finset.mem_range.mp hw
      have hpair_lt : ∀ p ∈ dyadicPairsForW h w us vs,
          (∀ a ∈ p.1, a < P * B2 * W3) ∧ (∀ b ∈ p.2, b < P * B2 * W3) := fun p hp => by
        unfold dyadicPairsForW at hp
        rcases List.mem_flatMap.mp hp with ⟨σ, hσ, hp1⟩
        rcases List.mem_filterMap.mp hp1 with ⟨σ', hσ', hp2⟩
        split_ifs at hp2 with hw_eq
        have hp_eq : (us.getD σ [], vs.getD σ' []) = p := Option.some.inj hp2
        rw [← hp_eq]
        have hσ_lt := List.mem_range.mp hσ
        have hσ'_lt := List.mem_range.mp hσ'
        exact ⟨hus_lt σ hσ_lt, hvs_lt σ' (lt_trans hσ'_lt hσ_lt)⟩
      exact stage4_overflow_witness_bound hW1 hQ hB2 hPrec.hR4
        (dyadicPairsForW h w us vs) hpair_lt
        (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))
        (by rw [hZW_eq]; exact ((h123.1 B1 le_rfl).2 w hw').2)
        (by rw [hZU_eq]; exact (h123.2.2 w hw').2)
    rw [← Finset.mul_sum] at h3
    -- Show `∑_{w < 2h} (Wset w).card ≤ 4 * Sov.card` via explicit injection into `Sov ×ˢ Finset.range 4`!
    have h4 : ∑ w ∈ Finset.range (2 * h), (Wset w).card ≤ 4 * Sov.card := by
      have hsigma : ∑ w ∈ Finset.range (2 * h), (Wset w).card = ((Finset.range (2 * h)).sigma Wset).card :=
        (Finset.card_sigma (Finset.range (2 * h)) Wset).symm
      rw [hsigma, show 4 * Sov.card = (Sov ×ˢ Finset.range 4).card by rw [Finset.card_product, Finset.card_range, mul_comm]]
      have hL2_half_pos : 1 ≤ L2 / 2 := by rcases hL2_ev with ⟨k, hk⟩; omega
      refine Finset.card_le_card_of_injOn
        (fun wd => (x0OfW yI L2 wd.1 + wd.2, (x0OfW yI L2 wd.1 + wd.2 - yI / 2) / (L2 / 2) - wd.1)) ?_ ?_
      · intro wd hwd
        rcases Finset.mem_sigma.mp hwd with ⟨hw, hd⟩
        rcases Finset.mem_filter.mp hd with ⟨hd_rng, hd_ov⟩
        have hd_lt : wd.2 < 2 * L2 := by
          have := Finset.mem_range.mp hd_rng
          rw [hL2_eq]; linarith
        have hpos_conv : 1 ≤ multiPairConv (dyadicPairsForW h wd.1 us vs) wd.2 := by
          have h2r : 1 ≤ 2 ^ R4 := Nat.one_le_two_pow
          by_contra h0; push Not at h0
          have : multiPairConv (dyadicPairsForW h wd.1 us vs) wd.2 = 0 := by omega
          rw [this, mul_zero] at hd_ov; omega
        have hle := dyadicPairsForW_le_rH3 (X := X) (L := L) (yI := yI) (h := h) (L2 := L2)
          (w := wd.1) (d := wd.2) hyI_ev hL2_ev
        have hm0_lt : x0OfW yI L2 wd.1 + wd.2 < 2 * X + 2 * L := hle.2 hpos_conv
        have hm0_ov : 2 ^ R4 ≤ W1 * PrimeMTM.rH3 (x0OfW yI L2 wd.1 + wd.2) :=
          le_trans hd_ov (Nat.mul_le_mul_left W1 hle.1)
        have hx0_eq : x0OfW yI L2 wd.1 = yI / 2 + wd.1 * (L2 / 2) := by
          rcases hyI_ev with ⟨y0, hy0⟩; rcases hL2_ev with ⟨l0, hl0⟩
          dsimp only [x0OfW]
          have : yI + wd.1 * L2 = 2 * (y0 + wd.1 * l0) := by rw [hy0, hl0]; ring
          rw [this, hy0, hl0, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
        have hq_eq : (x0OfW yI L2 wd.1 + wd.2 - yI / 2) / (L2 / 2) = wd.1 + wd.2 / (L2 / 2) := by
          rw [hx0_eq, add_assoc, Nat.add_sub_cancel_left, mul_comm wd.1 (L2 / 2), Nat.mul_add_div hL2_half_pos]
        have hq_hi : wd.2 / (L2 / 2) < 4 := by
          have : wd.2 < 4 * (L2 / 2) := by rcases hL2_ev with ⟨k, hk⟩; omega
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm0_lt, hm0_ov⟩,
          Finset.mem_range.mpr (by dsimp only; rw [hq_eq, Nat.add_sub_cancel_left]; exact hq_hi)⟩
      · intro a ha b hb heq
        have heq1 := congrArg Prod.fst heq
        have heq2 := congrArg Prod.snd heq
        dsimp only at heq1 heq2
        have hx0 : ∀ w, x0OfW yI L2 w = yI / 2 + w * (L2 / 2) := fun w => by
          rcases hyI_ev with ⟨y0, hy0⟩; rcases hL2_ev with ⟨l0, hl0⟩
          dsimp only [x0OfW]
          have : yI + w * L2 = 2 * (y0 + w * l0) := by rw [hy0, hl0]; ring
          rw [this, hy0, hl0, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
        have ha_le : a.1 ≤ (x0OfW yI L2 a.1 + a.2 - yI / 2) / (L2 / 2) := by
          rw [hx0, add_assoc, Nat.add_sub_cancel_left, mul_comm a.1 (L2 / 2), Nat.mul_add_div hL2_half_pos]
          exact Nat.le_add_right _ _
        have hb_le : b.1 ≤ (x0OfW yI L2 b.1 + b.2 - yI / 2) / (L2 / 2) := by
          rw [hx0, add_assoc, Nat.add_sub_cancel_left, mul_comm b.1 (L2 / 2), Nat.mul_add_div hL2_half_pos]
          exact Nat.le_add_right _ _
        rw [heq1] at ha_le heq2
        have hw_eq : a.1 = b.1 := by omega
        have hd_eq : a.2 = b.2 := by rw [hw_eq] at heq1; omega
        exact Sigma.ext hw_eq (heq_of_eq hd_eq)
    calc (sortDedupNat compRaw).length ≤ compRaw.length := h1
      _ ≤ 8 * B2 * ∑ w ∈ Finset.range (2 * h), (Wset w).card := by rw [h2]; exact h3
      _ ≤ 8 * B2 * (4 * Sov.card) := Nat.mul_le_mul_left (8 * B2) h4
      _ = 32 * B2 * Sov.card := by ring
  -- 3. Output tape length & 4. Exact syndrome XOR on unflagged `W2`-blocks:
  set cctx : H3NearChanCtx := (s1In, s1Out.1)
  have hRow_len : ∀ t, (h3NearChannelFn cctx t).length = numW1 := fun t => by
    dsimp only [h3NearChannelFn]; exact stage4ClipPad_length_pub _ _ _
  have hDelta_len : (if decide (numW1 = 0) then [] else
      matTransposeD false B1 numW1 (((List.range B1).map (h3NearChannelFn cctx)).flatten)).length = numW1 * B1 := by
    by_cases h0 : numW1 = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact matTransposeD_length false B1 numW1 _
  have hOut1_len : out.1.length = numW1 * B1 := by
    dsimp only [out, h3NearOffDiagFn]
    rw [xorBoolLists_length, hTin, hDelta_len, min_self]
  refine ⟨hF_pw, hF_ov, hOut1_len, ?_⟩
  intro i hi hunf t ht
  have hnum_ne : numW1 ≠ 0 := by omega
  have hidx_lt : i * B1 + t < numW1 * B1 := by
    have : (i + 1) * B1 ≤ numW1 * B1 := Nat.mul_le_mul_right B1 hi
    linarith
  dsimp only [out, h3NearOffDiagFn]
  rw [xorBoolLists_getD _ _ (i * B1 + t) (by rw [hTin]; exact hidx_lt) (by rw [hDelta_len]; exact hidx_lt)]
  simp only [show ¬(L / cpW1 cp = 0) from hnum_ne, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [matTransposeD_getD false B1 numW1 _ hi ht]
  -- Extract `(rows.getD t []).getD i false = (h3NearChannelFn cctx t).getD i false`:
  set rows := (List.range B1).map (h3NearChannelFn cctx)
  have hflat_getD : ∀ (ls : List (List Bool)) (k0 r0 : ℕ),
      (∀ row ∈ ls, row.length = numW1) → k0 < ls.length → r0 < numW1 →
      ls.flatten.getD (k0 * numW1 + r0) false = (ls.getD k0 []).getD r0 false := by
    intro ls k0 r0 hlen hk0 hr0
    induction ls generalizing k0 with
    | nil => simp at hk0
    | cons hd tl ih =>
      have hhd : hd.length = numW1 := hlen hd List.mem_cons_self
      cases k0 with
      | zero =>
        simp only [Nat.zero_mul, zero_add, List.flatten_cons, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : r0 < hd.length), List.getElem?_cons_zero, Option.getD_some]
      | succ k' =>
        have hk' : k' < tl.length := by simp at hk0; omega
        have hge : hd.length ≤ (k' + 1) * numW1 + r0 := by
          have : (k' + 1) * numW1 = k' * numW1 + numW1 := by ring
          omega
        have hsub : (k' + 1) * numW1 + r0 - hd.length = k' * numW1 + r0 := by
          have : (k' + 1) * numW1 = k' * numW1 + numW1 := by ring
          omega
        rw [List.flatten_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub]
        have h1 := ih k' (fun x hx => hlen x (List.mem_cons_of_mem hd hx)) hk'
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] using h1
  have hrows_len : rows.length = B1 := by simp [rows]
  have hrows_sub : ∀ row ∈ rows, row.length = numW1 := fun row hr => by
    rcases List.mem_map.mp hr with ⟨t', _, rfl⟩; exact hRow_len t'
  rw [hflat_getD rows t i hrows_sub (by rw [hrows_len]; exact ht) hi]
  have hrow_t : rows.getD t [] = h3NearChannelFn cctx t := by
    dsimp only [rows]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]; rfl
  rw [hrow_t]
  -- Now evaluate `(h3NearChannelFn cctx t).getD i false`!
  congr 1
  dsimp only [h3NearChannelFn]
  set shift := (X - yI / 2) / W1
  set Zt := dyadicStage2FastFn cp e t alphas uW vW
  have hZt_eq_t : Zt = dyadicStage2Fn cp e t alphas uW vW := hZt_eq t
  set wctx : H3ChanWCtx := ((cp, yI), (L2, ω))
  set chanItems := (List.range (2 * h)).zip Zt
  set vecs := chanItems.map (h3NearChanWStepFn wctx)
  have hZt_len : Zt.length = 2 * h := by rw [hZt_eq_t]; exact (h123.1 t (le_of_lt ht)).1
  have hChanItems_len : chanItems.length = 2 * h := by simp [chanItems, hZt_len]
  have hvecs_len : vecs.length = 2 * h := by simp [vecs, hChanItems_len]
  have hChanItems_getD : ∀ w < 2 * h, chanItems.getD w (0, []) = (w, Zt.getD w []) := by
    intro w hw
    have hw1 : w < (List.range (2 * h)).length := by simp [hw]
    have hw2 : w < Zt.length := by rw [hZt_len]; exact hw
    have hw_all : w < chanItems.length := by rw [hChanItems_len]; exact hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_all, Option.getD_some]
    dsimp only [chanItems]; rw [List.getElem_zip, List.getElem_range]
    simp [List.getD_eq_getElem?_getD, hw2]
  have hVecW_eq : ∀ w < 2 * h,
      vecs.getD w [] = stage4FoldChannel W1 Q B2 R4 J (x0OfW yI L2 w) (L2 + L2) (x0OfW yI L2 w)
        (stage3Fn ((cp, ω), Zt.getD w [])) := by
    intro w hw
    have hw_v : w < vecs.length := by rw [hvecs_len]; exact hw
    have hw_c : w < chanItems.length := by rw [hChanItems_len]; exact hw
    have hget_v : vecs.getD w [] = h3NearChanWStepFn wctx (chanItems.getD w (0, [])) := by
      dsimp only [vecs]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hw_c]
      simp [List.getD_eq_getElem?_getD, hw_c]
    rw [hget_v, hChanItems_getD w hw]
    dsimp only [h3NearChanWStepFn, wctx, stage4ChanParamsOf]
    have hIlen : (stage3Fn ((cp, ω), Zt.getD w [])).length = 2 * Q * J := by
      rw [hZt_eq_t]; exact ((h123.1 t (le_of_lt ht)).2 w hw).1
    exact stage4ChannelFn_eq hW1 hQ hB2 hJ_pos (hW3_x0 w) hW3_2L2 (hW3_x0 w) le_rfl hIlen
  have hvecs_sub : ∀ v ∈ vecs, v.length = 4 * c := by
    intro v hv; rcases List.mem_iff_getElem.mp hv with ⟨w, hw, rfl⟩
    have hw' : w < 2 * h := by rw [← hvecs_len]; exact hw
    have hget : vecs.getD w [] = vecs[w]'hw := by simp [List.getD_eq_getElem?_getD, hw]
    rw [← hget, hVecW_eq w hw']
    dsimp only [stage4FoldChannel]; rw [List.length_map, List.length_range, h4c_eq]
  rw [stage4ClipPad_getD_pub shift numW1 _ i hi]
  -- Case split on whether `shift + i < (2 * h + 3) * c` (for `rollingFold4Chunks_getD`):
  set p := shift + i
  have hp_pos : yI / 2 + p * W1 = X + i * W1 := by
    have hsh_mul : shift * W1 = X - yI / 2 := Nat.div_mul_cancel (Nat.dvd_sub hW1_X hW1_yI2)
    have hyI2_X : yI / 2 ≤ X := by omega
    calc yI / 2 + p * W1 = yI / 2 + (shift * W1 + i * W1) := by dsimp only [p]; ring
      _ = yI / 2 + (X - yI / 2) + i * W1 := by rw [hsh_mul]; omega
      _ = X + i * W1 := by omega
  -- Helper: for EVERY `w < 2 * h`, relate `if w * c ≤ p ∧ p < (w + 4) * c then (vecs.getD w []).getD (p - w * c) false else false`
  -- to `syndromeBit W1 R2 P_f2 t (fun u => decide (term_w (X + i * W1 + u) % 2 = 1))`!
  let termW : ℕ → ℕ → ℕ := fun w m =>
    ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
      if σ' < σ ∧ 2 * σ - σ' - 1 = w ∧ (yI + w * L2) / 2 ≤ m then
        listConv (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L)))
          (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2)) (m - (yI + w * L2) / 2)
      else 0
  have hx0_mul : ∀ w, x0OfW yI L2 w = yI / 2 + w * (L2 / 2) := fun w => by
    rcases hyI_ev with ⟨y0, hy0⟩; rcases hL2_ev with ⟨l0, hl0⟩
    dsimp only [x0OfW]
    have : yI + w * L2 = 2 * (y0 + w * l0) := by rw [hy0, hl0]; ring
    rw [this, hy0, hl0, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
  have hTermW_zero_of_lt : ∀ w < 2 * h, p < w * c → ∀ u < W1, termW w (X + i * W1 + u) = 0 := by
    intro w _ hp_lt u hu
    dsimp only [termW]
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun σ' _ => ?_
    have hnot : ¬ ((yI + w * L2) / 2 ≤ X + i * W1 + u) := by
      have h1 : p + 1 ≤ w * c := hp_lt
      have h2 : (p + 1) * W1 ≤ (w * c) * W1 := Nat.mul_le_mul_right W1 h1
      have h3 : (w * c) * W1 = w * (L2 / 2) := by rw [mul_assoc, hc_mul]
      have h4 : (p + 1) * W1 = p * W1 + W1 := by ring
      have h5 : (yI + w * L2) / 2 = yI / 2 + w * (L2 / 2) := hx0_mul w
      omega
    simp [hnot]
  have hTermW_zero_of_ge : ∀ w < 2 * h, (w + 4) * c ≤ p → ∀ u < W1, termW w (X + i * W1 + u) = 0 := by
    intro w _ hp_ge u _
    dsimp only [termW]
    refine Finset.sum_eq_zero fun σ hσ => Finset.sum_eq_zero fun σ' hσ' => ?_
    split_ifs with hc
    · have hσ_lt := Finset.mem_range.mp hσ; have hσ'_lt := Finset.mem_range.mp hσ'
      have h2L2_le : 2 * L2 ≤ X + i * W1 + u - (yI + w * L2) / 2 := by
        have h1 : (w + 4) * c * W1 ≤ p * W1 := Nat.mul_le_mul_right W1 hp_ge
        have h2 : (w + 4) * c * W1 = w * (L2 / 2) + 4 * (L2 / 2) := by rw [Nat.add_mul, Nat.add_mul, mul_assoc, mul_assoc, hc_mul]
        have h3 : 4 * (L2 / 2) = 2 * L2 := by rcases hL2_ev with ⟨k, hk⟩; rw [hk, Nat.mul_div_right _ (by decide)]; ring
        have h4 : (yI + w * L2) / 2 = yI / 2 + w * (L2 / 2) := hx0_mul w
        omega
      -- Every element of `oddSquaresShifted` and `h3ReversedSquares` is `< L2`, so `listConv = 0`!
      rw [← h3NearUsFn_getD X L yI h L2 σ hσ_lt, ← h3NearVsFn_getD yI h L2 σ' hσ'_lt]
      rw [listConv_eq_sum_filter (M := L2) (h3NearUs_mem_lt X L yI h L2 σ hσ_lt) (h3NearVs_mem_lt yI h L2 σ' hσ'_lt hyI_ev hL2_ev)]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      simp [show a + b ≠ X + i * W1 + u - (yI + w * L2) / 2 by omega]
    · rfl
  have hTermW_match : ∀ w < 2 * h,
      (if w * c ≤ p ∧ p < (w + 4) * c then (vecs.getD w []).getD (p - w * c) false else false) =
        syndromeBit W1 R2 P_f2 t (fun u => decide (termW w (X + i * W1 + u) % 2 = 1)) := by
    intro w hw
    by_cases hwin : w * c ≤ p ∧ p < (w + 4) * c
    · simp only [hwin, and_self, ↓reduceIte]
      rw [hVecW_eq w hw]
      set iLoc := p - w * c
      have hiLoc : iLoc < (L2 + L2) / W1 := by
        rw [h4c_eq]
        have : (w + 4) * c = w * c + 4 * c := by ring
        omega
      have hpos_eq : x0OfW yI L2 w + iLoc * W1 = X + i * W1 := by
        rw [hx0_mul w, show iLoc * W1 = p * W1 - w * (L2 / 2) by
          dsimp only [iLoc]; rw [Nat.sub_mul, mul_assoc, hc_mul]]
        have : w * (L2 / 2) ≤ p * W1 := by
          have := Nat.mul_le_mul_right W1 hwin.1; rwa [mul_assoc, hc_mul] at this
        omega
      have hunf_w : (x0OfW yI L2 w + iLoc * W1) / W2 ∉
          stage4FlagsFromCompanion W1 W2 Q B2 R4 J (x0OfW yI L2 w) (L2 + L2) (x0OfW yI L2 w)
            (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w [])) := by
        rw [hpos_eq]
        have hlo_X : X ≤ X + i * W1 := Nat.le_add_right _ _
        have hhi_X : X + i * W1 < X + L := by
          have h1 : (i + 1) * W1 ≤ numW1 * W1 := Nat.mul_le_mul_right W1 hi
          have h2 : numW1 * W1 = L := Nat.div_mul_cancel hW1_L
          have h3 : (i + 1) * W1 = i * W1 + W1 := by ring
          omega
        refine stage4Flags_unflagged_transfer hW2_pos hW2_X hW2_L hlo_X hhi_X ?_
        intro hmem_w; apply hunf
        rw [hF_eq, sortDedupNat_mem]
        dsimp only [compRaw]
        refine List.mem_flatten.mpr ⟨h3NearCompWStepFn compCtx (w, (ZW.getD w [], ZU.getD w [])), ?_, ?_⟩
        · have hw_c : w < compItems.length := by rw [hCompItems_len]; exact hw
          have hmem_ci : (w, (ZW.getD w [], ZU.getD w [])) ∈ compItems := by
            rw [← hCompItems_getD w hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_c, Option.getD_some]
            exact List.getElem_mem hw_c
          exact List.mem_map.mpr ⟨_, hmem_ci, rfl⟩
        · rw [hCompStep_eq w hw]; exact hmem_w
      have hpair_lt : ∀ pr ∈ dyadicPairsForW h w us vs,
          (∀ a ∈ pr.1, a < P * B2 * W3) ∧ (∀ b ∈ pr.2, b < P * B2 * W3) := fun pr hpr => by
        unfold dyadicPairsForW at hpr
        rcases List.mem_flatMap.mp hpr with ⟨σ, hσ, hp1⟩
        rcases List.mem_filterMap.mp hp1 with ⟨σ', hσ', hp2⟩
        split_ifs at hp2 with hw_eq
        have hp_eq : (us.getD σ [], vs.getD σ' []) = pr := Option.some.inj hp2
        rw [← hp_eq]
        exact ⟨hus_lt σ (List.mem_range.mp hσ), hvs_lt σ' (lt_trans (List.mem_range.mp hσ') (List.mem_range.mp hσ))⟩
      rw [stage4_correct_on_unflagged (R2 := R2) (P_f2 := P_f2) hW1 hQ hB2 hPrec.hR4 hW1W2 hW2W3 (hW3_x0 w) hW3_2L2 (hW3_x0 w)
          le_rfl hPrec.h2PJ (dyadicPairsForW h w us vs) hpair_lt t ht
          (stage3Fn ((cp, ω), Zt.getD w [])) (stage3Fn ((cp, ω), ZW.getD w [])) (stage3Fn ((cp, ω), ZU.getD w []))
          (by rw [hZt_eq_t]; exact ((h123.1 t (le_of_lt ht)).2 w hw).2)
          (by rw [hZW_eq]; exact ((h123.1 B1 le_rfl).2 w hw).2)
          (by rw [hZU_eq]; exact (h123.2.2 w hw).2)
          iLoc hiLoc hunf_w]
      -- Show the two `fun u => ...` functions agree for all `u < W1`:
      rw [syndromeBit_sum_mod2, syndromeBit_sum_mod2]
      have harg_eq : ∀ u ∈ Finset.range W1,
          multiPairConv (dyadicPairsForW h w us vs) (x0OfW yI L2 w + iLoc * W1 + u - x0OfW yI L2 w) =
            termW w (X + i * W1 + u) := fun u _ => by
        rw [hpos_eq, multiPairConv_dyadicPairsForW]
        have hx0_le : (yI + w * L2) / 2 ≤ X + i * W1 + u := by
          have := hpos_eq; dsimp only [x0OfW] at this; omega
        dsimp only [termW]
        refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun σ' hσ' => ?_
        rw [h3NearUsFn_getD X L yI h L2 σ (Finset.mem_range.mp hσ),
            h3NearVsFn_getD yI h L2 σ' (Finset.mem_range.mp hσ')]
        simp only [hx0_le, and_true]; rfl
      have hsum_congr : (∑ u ∈ Finset.range W1,
          if evalChannelPhi ((u, t), (R2, P_f2)) = true then
            multiPairConv (dyadicPairsForW h w us vs) (x0OfW yI L2 w + iLoc * W1 + u - x0OfW yI L2 w)
          else 0) =
          (∑ u ∈ Finset.range W1,
            if evalChannelPhi ((u, t), (R2, P_f2)) = true then termW w (X + i * W1 + u) else 0) :=
        Finset.sum_congr rfl fun u hu => by rw [harg_eq u hu]
      dsimp only [R2, P_f2] at hsum_congr ⊢
      rw [hsum_congr]
    · simp only [hwin, ↓reduceIte]
      have h0 : ∀ u < W1, termW w (X + i * W1 + u) = 0 := by
        by_cases hlt : p < w * c
        · exact hTermW_zero_of_lt w hw hlt
        · exact hTermW_zero_of_ge w hw (by omega)
      symm; rw [syndromeBit_sum_mod2]
      have hsum0 : (∑ u ∈ Finset.range W1,
          if evalChannelPhi ((u, t), (R2, P_f2)) = true then termW w (X + i * W1 + u) else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => by rw [h0 u (Finset.mem_range.mp hu)]; simp
      rw [hsum0]; rfl
  -- Combine over `w ∈ Finset.range (2 * h)` using `rollingFold4Chunks_getD` + `syndromeBit_sum_mod2`!
  have hfold_syndrome : ∀ (n : ℕ) (g : ℕ → ℕ → ℕ),
      (Finset.range n).fold xor false (fun w => syndromeBit W1 R2 P_f2 t (fun u => decide (g w u % 2 = 1))) =
        syndromeBit W1 R2 P_f2 t (fun u => decide ((∑ w ∈ Finset.range n, g w u) % 2 = 1)) := by
    intro n g; induction n with
    | zero =>
      rw [syndromeBit_sum_mod2]; simp
    | succ n ih =>
      have hcomm : Std.Commutative xor := ⟨fun x y => by cases x <;> cases y <;> rfl⟩
      have hassoc : Std.Associative xor := ⟨fun x y z => by cases x <;> cases y <;> cases z <;> rfl⟩
      rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self, ih]
      rw [syndromeBit_sum_mod2, syndromeBit_sum_mod2, syndromeBit_sum_mod2, xor_decide_mod2]
      congr 1; congr 1; congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_insert Finset.notMem_range_self]
      cases evalChannelPhi ((u, t), (R2, P_f2)) <;> simp
  by_cases hp_in : p < (vecs.length + 3) * c
  · rw [rollingFold4Chunks_getD hc_pos vecs hvecs_sub p hp_in, hvecs_len]
    rw [Finset.fold_congr (fun w hw => hTermW_match w (Finset.mem_range.mp hw))]
    exact hfold_syndrome (2 * h) (fun w u => termW w (X + i * W1 + u))
  · -- Outside `(2 * h + 3) * c`: `rollingFold4ChunksFn` returns `false`, and EVERY `w < 2 * h` has `(w + 4) * c ≤ p`!
    have hlen_fold : (rollingFold4ChunksFn (c, vecs)).length = (vecs.length + 3) * c :=
      rollingFold4Chunks_length c vecs hvecs_sub
    have hget_out : (rollingFold4ChunksFn (c, vecs)).getD p false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen_fold]; omega)]; rfl
    rw [hget_out]
    have hzero_all : ∀ u < W1, nearOffDiagCount (X + i * W1 + u) = 0 := fun u hu => by
      dsimp only [nearOffDiagCount]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw' : w < 2 * h := Finset.mem_range.mp hw
      have hge : (w + 4) * c ≤ p := by
        rw [hvecs_len] at hp_in
        have : w + 4 ≤ 2 * h + 3 := by omega
        exact le_trans (Nat.mul_le_mul_right c this) (by omega)
      exact hTermW_zero_of_ge w hw' hge u hu
    symm; rw [syndromeBit_sum_mod2]
    have hsum0 : (∑ u ∈ Finset.range W1,
        if evalChannelPhi ((u, t), (R2, P_f2)) = true then nearOffDiagCount (X + i * W1 + u) else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [hzero_all u (Finset.mem_range.mp hu)]; simp
    rw [hsum0]; rfl

/-! ## Section 3: Irreducible `TM2Spec` Machines (`tmH3NearOffDiag M`) -/

/-- Compute `x0OfW yI L2 w = (yI + w * L2) / 2` via `tmNatMul`, `tmNatAdd`, `tmNatShiftR1`. -/
noncomputable def tmX0OfW
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat2Enc natEnc) natEnc (fun q => x0OfW q.1.1 q.1.2 q.2) :=
  let mYL := TM2Spec.fst nat2Enc natEnc
  let mW := TM2Spec.snd nat2Enc natEnc
  let mYI := TM2Spec.comp mYL (TM2Spec.fst natEnc natEnc)
  let mL2 := TM2Spec.comp mYL (TM2Spec.snd natEnc natEnc)
  let mProd := TM2Spec.comp (TM2Spec.pair mW mL2) (tmNatMul M)
  let mSum := TM2Spec.comp (TM2Spec.pair mYI mProd) tmNatAdd
  tmSpecCongr (TM2Spec.comp mSum tmNatShiftR1) (fun _ => rfl)

attribute [irreducible] tmX0OfW

/-- Module-level sub-machines of `tmH3NearCompWStep` for O(1) kernel sharing. -/
noncomputable def h3CmpW_mCtx := TM2Spec.fst h3CompWCtxEnc h3CompWItemEnc
noncomputable def h3CmpW_mItem := TM2Spec.snd h3CompWCtxEnc h3CompWItemEnc
noncomputable def h3CmpW_mCpXLY := TM2Spec.comp h3CmpW_mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc fxComplexEnc))
noncomputable def h3CmpW_mL2Om := TM2Spec.comp h3CmpW_mCtx (TM2Spec.snd (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc fxComplexEnc))
noncomputable def h3CmpW_mCp := TM2Spec.comp h3CmpW_mCpXLY (TM2Spec.fst convParamsEnc nat3Enc)
noncomputable def h3CmpW_mXLY := TM2Spec.comp h3CmpW_mCpXLY (TM2Spec.snd convParamsEnc nat3Enc)
noncomputable def h3CmpW_mX := TM2Spec.comp h3CmpW_mXLY (TM2Spec.fst natEnc nat2Enc)
noncomputable def h3CmpW_mLY := TM2Spec.comp h3CmpW_mXLY (TM2Spec.snd natEnc nat2Enc)
noncomputable def h3CmpW_mL := TM2Spec.comp h3CmpW_mLY (TM2Spec.fst natEnc natEnc)
noncomputable def h3CmpW_mYI := TM2Spec.comp h3CmpW_mLY (TM2Spec.snd natEnc natEnc)
noncomputable def h3CmpW_mL2 := TM2Spec.comp h3CmpW_mL2Om (TM2Spec.fst natEnc fxComplexEnc)
noncomputable def h3CmpW_mOm := TM2Spec.comp h3CmpW_mL2Om (TM2Spec.snd natEnc fxComplexEnc)
noncomputable def h3CmpW_mW := TM2Spec.comp h3CmpW_mItem (TM2Spec.fst natEnc (pairBitEnc fxListListEnc fxListListEnc))
noncomputable def h3CmpW_mZZ := TM2Spec.comp h3CmpW_mItem (TM2Spec.snd natEnc (pairBitEnc fxListListEnc fxListListEnc))
noncomputable def h3CmpW_mZW := TM2Spec.comp h3CmpW_mZZ (TM2Spec.fst fxListListEnc fxListListEnc)
noncomputable def h3CmpW_mZU := TM2Spec.comp h3CmpW_mZZ (TM2Spec.snd fxListListEnc fxListListEnc)
noncomputable def h3CmpW_mX0 (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair h3CmpW_mYI h3CmpW_mL2) h3CmpW_mW) (tmX0OfW M)
noncomputable def h3CmpW_mCpOm := TM2Spec.pair h3CmpW_mCp h3CmpW_mOm
noncomputable def h3CmpW_mI (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3CmpW_mCpOm h3CmpW_mZW) (tmConvStage3 M)
noncomputable def h3CmpW_mE (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3CmpW_mCpOm h3CmpW_mZU) (tmConvStage3 M)
noncomputable def h3CmpW_mPar (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3CmpW_mCp (TM2Spec.pair h3CmpW_mX (TM2Spec.pair h3CmpW_mL (h3CmpW_mX0 M)))) tmStage4CompParamsOf
noncomputable def h3CmpW_mOut (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (h3CmpW_mPar M) (TM2Spec.pair (h3CmpW_mI M) (h3CmpW_mE M))) (tmStage4Companion M)

/-- Per-`w` companion Stage 3+4 step machine. -/
noncomputable def tmH3NearCompWStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc h3CompWCtxEnc h3CompWItemEnc)
      (pairBitEnc h3CompWCtxEnc (listBitEnc natEnc))
      (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) :=
  tmSpecCongr (TM2Spec.pair h3CmpW_mCtx (h3CmpW_mOut M)) (fun _ => rfl)

attribute [irreducible] tmH3NearCompWStep

/-- Module-level sub-machines of `tmH3NearCompanion` for O(1) kernel sharing. -/
noncomputable def h3Cmp_mIn := TM2Spec.fst dyadicS1InEnc dyadicS1OutEnc
noncomputable def h3Cmp_mOut := TM2Spec.snd dyadicS1InEnc dyadicS1OutEnc
noncomputable def h3Cmp_mCpXLY := TM2Spec.comp h3Cmp_mIn (TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc)))
noncomputable def h3Cmp_mEL2Om := TM2Spec.comp h3Cmp_mIn (TM2Spec.snd (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc)))
noncomputable def h3Cmp_mCp := TM2Spec.comp h3Cmp_mCpXLY (TM2Spec.fst convParamsEnc nat3Enc)
noncomputable def h3Cmp_mE := TM2Spec.comp h3Cmp_mEL2Om (TM2Spec.fst natEnc (pairBitEnc natEnc fxComplexEnc))
noncomputable def h3Cmp_mL2Om := TM2Spec.comp h3Cmp_mEL2Om (TM2Spec.snd natEnc (pairBitEnc natEnc fxComplexEnc))
noncomputable def h3Cmp_mB1 := TM2Spec.comp h3Cmp_mCp tmCpB1
noncomputable def h3Cmp_mOutL :=
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  TM2Spec.comp h3Cmp_mOut (TM2Spec.fst (pairBitEnc (listBitEnc natEnc) (pairBitEnc eBN eBN)) (pairBitEnc eBN eBN))
noncomputable def h3Cmp_mAl :=
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  TM2Spec.comp h3Cmp_mOutL (TM2Spec.fst (listBitEnc natEnc) (pairBitEnc eBN eBN))
noncomputable def h3Cmp_mUVW :=
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  TM2Spec.comp h3Cmp_mOutL (TM2Spec.snd (listBitEnc natEnc) (pairBitEnc eBN eBN))
noncomputable def h3Cmp_mUVU :=
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  TM2Spec.comp h3Cmp_mOut (TM2Spec.snd (pairBitEnc (listBitEnc natEnc) (pairBitEnc eBN eBN)) (pairBitEnc eBN eBN))
noncomputable def h3Cmp_mHdr := TM2Spec.pair (TM2Spec.pair h3Cmp_mCp (TM2Spec.pair h3Cmp_mE h3Cmp_mB1)) h3Cmp_mAl
noncomputable def h3Cmp_mZW (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3Cmp_mHdr h3Cmp_mUVW) (tmDyadicStage2 M)
noncomputable def h3Cmp_mZU (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3Cmp_mHdr h3Cmp_mUVU) (tmDyadicStage2 M)
noncomputable def h3Cmp_mOne := TM2Spec.const h3NearCompInEnc natEnc 1
noncomputable def h3Cmp_mEp1 := TM2Spec.comp (TM2Spec.pair h3Cmp_mE h3Cmp_mOne) tmNatAdd
noncomputable def h3Cmp_m2H : TM2Spec h3NearCompInEnc natEnc (fun q => 2 * 2 ^ q.1.2.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair h3Cmp_mEp1 h3Cmp_mOne) tmNatShiftL) (fun q => by dsimp only; rw [pow_succ]; ring)
noncomputable def h3Cmp_mRng := TM2Spec.comp h3Cmp_m2H tmRange
noncomputable def h3Cmp_mZZ (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (h3Cmp_mZW M) (h3Cmp_mZU M)) (tmZipList fxListListEnc fxListListEnc)
noncomputable def h3Cmp_mItems (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3Cmp_mRng (h3Cmp_mZZ M)) (tmZipList natEnc (pairBitEnc fxListListEnc fxListListEnc))
noncomputable def h3Cmp_mWCtx := TM2Spec.pair h3Cmp_mCpXLY h3Cmp_mL2Om
noncomputable def h3Cmp_mFlags (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3Cmp_mWCtx (h3Cmp_mItems M))
    (tmListScanMap h3CompWCtxEnc h3CompWItemEnc (listBitEnc natEnc)
      (fun q => (q.1, h3NearCompWStepFn q.1 q.2)) (tmH3NearCompWStep M))
noncomputable def h3Cmp_mFlat (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (h3Cmp_mFlags M) (tmListFlatten natEnc)

/-- Full companion machine (`tmH3NearCompanion M`). -/
noncomputable def tmH3NearCompanion
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec h3NearCompInEnc (listBitEnc natEnc) h3NearCompanionFn :=
  tmSpecCongr (TM2Spec.comp (h3Cmp_mFlat M) tmSortDedupNat) (fun q => by
    dsimp only [h3NearCompanionFn, h3Cmp_mFlat, h3Cmp_mFlags, h3Cmp_mWCtx, h3Cmp_mItems,
      h3Cmp_mZZ, h3Cmp_mRng, h3Cmp_m2H, h3Cmp_mEp1, h3Cmp_mOne, h3Cmp_mZU, h3Cmp_mZW,
      h3Cmp_mHdr, h3Cmp_mUVU, h3Cmp_mUVW, h3Cmp_mAl, h3Cmp_mOutL, h3Cmp_mB1, h3Cmp_mL2Om,
      h3Cmp_mE, h3Cmp_mCp, h3Cmp_mEL2Om, h3Cmp_mCpXLY, h3Cmp_mOut, h3Cmp_mIn]
    rw [listScanMap_constState_eq (g := h3NearCompWStepFn)])

attribute [irreducible] tmH3NearCompanion

/-- Module-level sub-machines of `tmH3NearChanWStep` for O(1) kernel sharing. -/
noncomputable def h3ChW_mCtx := TM2Spec.fst h3ChanWCtxEnc h3ChanWItemEnc
noncomputable def h3ChW_mItem := TM2Spec.snd h3ChanWCtxEnc h3ChanWItemEnc
noncomputable def h3ChW_mCpY := TM2Spec.comp h3ChW_mCtx (TM2Spec.fst (pairBitEnc convParamsEnc natEnc) (pairBitEnc natEnc fxComplexEnc))
noncomputable def h3ChW_mL2Om := TM2Spec.comp h3ChW_mCtx (TM2Spec.snd (pairBitEnc convParamsEnc natEnc) (pairBitEnc natEnc fxComplexEnc))
noncomputable def h3ChW_mCp := TM2Spec.comp h3ChW_mCpY (TM2Spec.fst convParamsEnc natEnc)
noncomputable def h3ChW_mYI := TM2Spec.comp h3ChW_mCpY (TM2Spec.snd convParamsEnc natEnc)
noncomputable def h3ChW_mL2 := TM2Spec.comp h3ChW_mL2Om (TM2Spec.fst natEnc fxComplexEnc)
noncomputable def h3ChW_mOm := TM2Spec.comp h3ChW_mL2Om (TM2Spec.snd natEnc fxComplexEnc)
noncomputable def h3ChW_mW := TM2Spec.comp h3ChW_mItem (TM2Spec.fst natEnc fxListListEnc)
noncomputable def h3ChW_mZ := TM2Spec.comp h3ChW_mItem (TM2Spec.snd natEnc fxListListEnc)
noncomputable def h3ChW_mX0 (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair h3ChW_mYI h3ChW_mL2) h3ChW_mW) (tmX0OfW M)
noncomputable def h3ChW_m2L2 := TM2Spec.comp (TM2Spec.pair h3ChW_mL2 h3ChW_mL2) tmNatAdd
noncomputable def h3ChW_mI (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair h3ChW_mCp h3ChW_mOm) h3ChW_mZ) (tmConvStage3 M)
noncomputable def h3ChW_mPar (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3ChW_mCp (TM2Spec.pair (h3ChW_mX0 M) (TM2Spec.pair h3ChW_m2L2 (h3ChW_mX0 M)))) tmStage4ChanParamsOf
noncomputable def h3ChW_mOut (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (h3ChW_mPar M) (h3ChW_mI M)) (tmStage4Channel M)

/-- Per-`w` channel Stage 3+4 step machine. -/
noncomputable def tmH3NearChanWStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc h3ChanWCtxEnc h3ChanWItemEnc)
      (pairBitEnc h3ChanWCtxEnc (listBitEnc boolBitEnc))
      (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) :=
  tmSpecCongr (TM2Spec.pair h3ChW_mCtx (h3ChW_mOut M)) (fun _ => rfl)

attribute [irreducible] tmH3NearChanWStep

/-- Module-level sub-machines of `tmH3NearChannel` for O(1) kernel sharing. -/
noncomputable def h3Ch_mCtx := TM2Spec.fst h3NearChanCtxEnc natEnc
noncomputable def h3Ch_mT := TM2Spec.snd h3NearChanCtxEnc natEnc
noncomputable def h3Ch_mIn :=
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  TM2Spec.comp h3Ch_mCtx (TM2Spec.fst dyadicS1InEnc (pairBitEnc (listBitEnc natEnc) (pairBitEnc eBN eBN)))
noncomputable def h3Ch_mS1 :=
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  TM2Spec.comp h3Ch_mCtx (TM2Spec.snd dyadicS1InEnc (pairBitEnc (listBitEnc natEnc) (pairBitEnc eBN eBN)))
noncomputable def h3Ch_mAl :=
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  TM2Spec.comp h3Ch_mS1 (TM2Spec.fst (listBitEnc natEnc) (pairBitEnc eBN eBN))
noncomputable def h3Ch_mUVW :=
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  TM2Spec.comp h3Ch_mS1 (TM2Spec.snd (listBitEnc natEnc) (pairBitEnc eBN eBN))
noncomputable def h3Ch_mCpXLY := TM2Spec.comp h3Ch_mIn (TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc)))
noncomputable def h3Ch_mEL2Om := TM2Spec.comp h3Ch_mIn (TM2Spec.snd (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc)))
noncomputable def h3Ch_mCp := TM2Spec.comp h3Ch_mCpXLY (TM2Spec.fst convParamsEnc nat3Enc)
noncomputable def h3Ch_mXLY := TM2Spec.comp h3Ch_mCpXLY (TM2Spec.snd convParamsEnc nat3Enc)
noncomputable def h3Ch_mX := TM2Spec.comp h3Ch_mXLY (TM2Spec.fst natEnc nat2Enc)
noncomputable def h3Ch_mLY := TM2Spec.comp h3Ch_mXLY (TM2Spec.snd natEnc nat2Enc)
noncomputable def h3Ch_mL := TM2Spec.comp h3Ch_mLY (TM2Spec.fst natEnc natEnc)
noncomputable def h3Ch_mYI := TM2Spec.comp h3Ch_mLY (TM2Spec.snd natEnc natEnc)
noncomputable def h3Ch_mE := TM2Spec.comp h3Ch_mEL2Om (TM2Spec.fst natEnc (pairBitEnc natEnc fxComplexEnc))
noncomputable def h3Ch_mL2Om := TM2Spec.comp h3Ch_mEL2Om (TM2Spec.snd natEnc (pairBitEnc natEnc fxComplexEnc))
noncomputable def h3Ch_mL2 := TM2Spec.comp h3Ch_mL2Om (TM2Spec.fst natEnc fxComplexEnc)
noncomputable def h3Ch_mHdr := TM2Spec.pair (TM2Spec.pair h3Ch_mCp (TM2Spec.pair h3Ch_mE h3Ch_mT)) h3Ch_mAl
noncomputable def h3Ch_mZt (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3Ch_mHdr h3Ch_mUVW) (tmDyadicStage2 M)
noncomputable def h3Ch_mOne := TM2Spec.const (pairBitEnc h3NearChanCtxEnc natEnc) natEnc 1
noncomputable def h3Ch_mEp1 := TM2Spec.comp (TM2Spec.pair h3Ch_mE h3Ch_mOne) tmNatAdd
noncomputable def h3Ch_m2H : TM2Spec (pairBitEnc h3NearChanCtxEnc natEnc) natEnc (fun q => 2 * 2 ^ q.1.1.2.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair h3Ch_mEp1 h3Ch_mOne) tmNatShiftL) (fun q => by dsimp only; rw [pow_succ]; ring)
noncomputable def h3Ch_mRng := TM2Spec.comp h3Ch_m2H tmRange
noncomputable def h3Ch_mItems (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3Ch_mRng (h3Ch_mZt M)) (tmZipList natEnc fxListListEnc)
noncomputable def h3Ch_mWCtx := TM2Spec.pair (TM2Spec.pair h3Ch_mCp h3Ch_mYI) h3Ch_mL2Om
noncomputable def h3Ch_mVecs (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3Ch_mWCtx (h3Ch_mItems M))
    (tmListScanMap h3ChanWCtxEnc h3ChanWItemEnc (listBitEnc boolBitEnc)
      (fun q => (q.1, h3NearChanWStepFn q.1 q.2)) (tmH3NearChanWStep M))
noncomputable def h3Ch_mW1 := TM2Spec.comp h3Ch_mCp tmCpW1
noncomputable def h3Ch_m2W1 := TM2Spec.comp (TM2Spec.pair h3Ch_mW1 h3Ch_mW1) tmNatAdd
noncomputable def h3Ch_mC := TM2Spec.comp (TM2Spec.pair h3Ch_mL2 h3Ch_m2W1) tmNatDiv
noncomputable def h3Ch_mFold (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3Ch_mC (h3Ch_mVecs M)) tmRollingFold4Chunks
noncomputable def h3Ch_mYI2 := TM2Spec.comp h3Ch_mYI tmNatShiftR1
noncomputable def h3Ch_mDiff := TM2Spec.comp (TM2Spec.pair h3Ch_mX h3Ch_mYI2) tmNatSub
noncomputable def h3Ch_mShift := TM2Spec.comp (TM2Spec.pair h3Ch_mDiff h3Ch_mW1) tmNatDiv
noncomputable def h3Ch_mNumW1 := TM2Spec.comp (TM2Spec.pair h3Ch_mL h3Ch_mW1) tmNatDiv

/-- Full single-channel machine (`tmH3NearChannel M`). -/
noncomputable def tmH3NearChannel
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc h3NearChanCtxEnc natEnc) (listBitEnc boolBitEnc)
      (fun q => h3NearChannelFn q.1 q.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair h3Ch_mShift h3Ch_mNumW1) (h3Ch_mFold M)) tmBoolClipPad) (fun q => by
    dsimp only [h3NearChannelFn, h3Ch_mNumW1, h3Ch_mShift, h3Ch_mDiff, h3Ch_mYI2, h3Ch_mFold,
      h3Ch_mC, h3Ch_m2W1, h3Ch_mW1, h3Ch_mVecs, h3Ch_mWCtx, h3Ch_mItems, h3Ch_mRng, h3Ch_m2H,
      h3Ch_mEp1, h3Ch_mOne, h3Ch_mZt, h3Ch_mHdr, h3Ch_mL2, h3Ch_mL2Om, h3Ch_mE, h3Ch_mYI,
      h3Ch_mL, h3Ch_mLY, h3Ch_mX, h3Ch_mXLY, h3Ch_mCp, h3Ch_mEL2Om, h3Ch_mCpXLY, h3Ch_mUVW,
      h3Ch_mAl, h3Ch_mS1, h3Ch_mIn, h3Ch_mT, h3Ch_mCtx]
    rw [listScanMap_constState_eq (g := h3NearChanWStepFn)])

attribute [irreducible] tmH3NearChannel

/-- Module-level sub-machines of `tmH3NearOffDiag` for O(1) definitional sharing in bounds proofs. -/
noncomputable def h3Off_mTin := TM2Spec.fst (listBitEnc boolBitEnc) (pairBitEnc (pairBitEnc convParamsEnc nat3Enc) nat2Enc)
noncomputable def h3Off_mArg := TM2Spec.snd (listBitEnc boolBitEnc) (pairBitEnc (pairBitEnc convParamsEnc nat3Enc) nat2Enc)
noncomputable def h3Off_mCpXLY := TM2Spec.comp h3Off_mArg (TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) nat2Enc)
noncomputable def h3Off_mEL2 := TM2Spec.comp h3Off_mArg (TM2Spec.snd (pairBitEnc convParamsEnc nat3Enc) nat2Enc)
noncomputable def h3Off_mCp := TM2Spec.comp h3Off_mCpXLY (TM2Spec.fst convParamsEnc nat3Enc)
noncomputable def h3Off_mXLY := TM2Spec.comp h3Off_mCpXLY (TM2Spec.snd convParamsEnc nat3Enc)
noncomputable def h3Off_mLY := TM2Spec.comp h3Off_mXLY (TM2Spec.snd natEnc nat2Enc)
noncomputable def h3Off_mL := TM2Spec.comp h3Off_mLY (TM2Spec.fst natEnc natEnc)
noncomputable def h3Off_mE := TM2Spec.comp h3Off_mEL2 (TM2Spec.fst natEnc natEnc)
noncomputable def h3Off_mL2 := TM2Spec.comp h3Off_mEL2 (TM2Spec.snd natEnc natEnc)
noncomputable def h3Off_mOm := TM2Spec.comp h3Off_mCp tmComputeOmega
noncomputable def h3Off_mS1In := TM2Spec.pair h3Off_mCpXLY (TM2Spec.pair h3Off_mE (TM2Spec.pair h3Off_mL2 h3Off_mOm))
noncomputable def h3Off_mS1Out (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp h3Off_mS1In (tmH3DyadicStage1 M)
noncomputable def h3Off_mFlags (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3Off_mS1In (h3Off_mS1Out M)) (tmH3NearCompanion M)
noncomputable def h3Off_mS1L (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  TM2Spec.comp (h3Off_mS1Out M) (TM2Spec.fst (pairBitEnc (listBitEnc natEnc) (pairBitEnc eBN eBN)) (pairBitEnc eBN eBN))
noncomputable def h3Off_mChanCtx (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.pair h3Off_mS1In (h3Off_mS1L M)
noncomputable def h3Off_mB1 := TM2Spec.comp h3Off_mCp tmCpB1
noncomputable def h3Off_mW1 := TM2Spec.comp h3Off_mCp tmCpW1
noncomputable def h3Off_mNumW1 := TM2Spec.comp (TM2Spec.pair h3Off_mL h3Off_mW1) tmNatDiv
noncomputable def h3Off_mZero := TM2Spec.const h3NearInEnc natEnc 0
noncomputable def h3Off_mIsZero := TM2Spec.comp (TM2Spec.pair h3Off_mNumW1 h3Off_mZero) tmNatEq
noncomputable def h3Off_mNil := TM2Spec.const h3NearInEnc (listBitEnc boolBitEnc) []
noncomputable def h3Off_mRngB1 := TM2Spec.comp h3Off_mB1 tmRange
noncomputable def h3Off_mChanStep (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc h3NearChanCtxEnc natEnc)
      (pairBitEnc h3NearChanCtxEnc (listBitEnc boolBitEnc))
      (fun q => (q.1, h3NearChannelFn q.1 q.2)) :=
  TM2Spec.pair (TM2Spec.fst h3NearChanCtxEnc natEnc) (tmH3NearChannel M)
noncomputable def h3Off_mRows (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (h3Off_mChanCtx M) h3Off_mRngB1)
    (tmListScanMap h3NearChanCtxEnc natEnc (listBitEnc boolBitEnc)
      (fun q => (q.1, h3NearChannelFn q.1 q.2)) (h3Off_mChanStep M))
noncomputable def h3Off_mFlat (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (h3Off_mRows M) (tmListFlatten boolBitEnc)
noncomputable def h3Off_mTrans (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair h3Off_mB1 h3Off_mNumW1) (h3Off_mFlat M))
    (tmFloydTransposeTyped boolBitEnc false M)
noncomputable def h3Off_mDelta (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.cond h3Off_mIsZero h3Off_mNil (h3Off_mTrans M)
noncomputable def h3Off_mTout (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3Off_mTin (h3Off_mDelta M)) tmXorBoolLists

/-- Top-level `H₃` near-diagonal off-diagonal machine (`tmH3NearOffDiag M`). -/
noncomputable def tmH3NearOffDiag
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec h3NearInEnc h3NearOutEnc h3NearOffDiagFn :=
  tmSpecCongr (TM2Spec.pair (h3Off_mTout M) (h3Off_mFlags M)) (fun q => by
    dsimp only [h3NearOffDiagFn, h3Off_mTout, h3Off_mFlags, h3Off_mDelta, h3Off_mTrans, h3Off_mFlat,
      h3Off_mRows, h3Off_mChanStep, h3Off_mRngB1, h3Off_mNil, h3Off_mIsZero, h3Off_mZero,
      h3Off_mNumW1, h3Off_mW1, h3Off_mB1, h3Off_mChanCtx, h3Off_mS1L, h3Off_mS1Out, h3Off_mS1In,
      h3Off_mOm, h3Off_mL2, h3Off_mE, h3Off_mL, h3Off_mLY, h3Off_mXLY, h3Off_mCp, h3Off_mEL2,
      h3Off_mCpXLY, h3Off_mArg, h3Off_mTin]
    split_ifs with h0
    · rfl
    · rw [listScanMap_constState_eq (g := h3NearChannelFn)])

attribute [irreducible] tmH3NearOffDiag

end PrimeFinTM2.TM2.CompressedConvolution
