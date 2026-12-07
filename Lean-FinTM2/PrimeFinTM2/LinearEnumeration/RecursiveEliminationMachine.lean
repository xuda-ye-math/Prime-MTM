import PrimeFinTM2.LinearEnumeration.RecursionParameterMachinesAndXorPartition

/-!
# Explicit Bounded-Stack Machine for Recursive Odd-Square Elimination

Constructs the deterministic `Turing.FinTM2` explicit-stack machine `tmRecElim M` implementing
`Rec(X, L, M)` (`Paper/main.tex`, Section 6.3) via a single `TM2Spec.loop` over a 3-mode state
machine (`CALL`, `STEP`, `RET`) with three parallel frame stacks `(metaStk, (tapeStk, flagStk))`
(so every stack element type has `ea d = []` and uses pre-built `tmListHeadD`/`tmListTail`!):

1. **`tmRecEvalLarge M`** (Mode 0 `CALL`): evaluates `tmEvalCompressedInterval M` for `(X, L)`,
   computes `A = thm1AM p.K M`, runs `tmEliminateOddSquaresFrom M` on `(A, X, X + L, P_base)`,
   and XORs `E_large` directly into `T0` via `tmXorGapStreamIntoTape`.
2. **`tmRecExtractXor M`** (Mode 1 base-tape & Mode 2 `RET`): extracts `a² * p ∈ [X, X + L)` via
   `tmExtractRunGaps M` and XORs directly into the current frame's syndrome tape `T`.
3. **`tmRecDecodeFrame M`** (Mode 1 exit `curA ≥ A`): runs `tmDecodeCertifyInterval M` (`prev = 0`,
   `clipN = X + L`) to emit the exact certified gap-encoded prime stream for `[X, X + L)`.
4. **`tmRecStep M` & `tmRecElim M`**: fuel-bounded `TM2Spec.loop` over `(fuel, ctx), (mode, stk)`
   with transparent per-mode time & working-space bounds.
-/

open Turing Computability StateTransition Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: State Types, Encodings, and Shared Linear Helpers -/

/-- Shared immutable context for all recursive calls inside one Theorem 1 run:
`((p, hpTriples), (piBnd, P_base))`. -/
abbrev RecCtx := (SieveParams × List ℕ) × (List ℕ × List ℕ)
abbrev recCtxEnc : RecCtx → List Bool :=
  pairBitEnc (pairBitEnc paramsEnc (listBitEnc natEnc))
    (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))

/-- Three parallel frame stacks `(metaStk, (tapeStk, flagStk))` where each entry of `metaStk` is
`[X, L, M, A, curA] : List ℕ`, each entry of `tapeStk` is `T : FlatSyndromeTape`, and each entry
of `flagStk` is `F : List ℕ`. Every element encoding maps `[] ↦ []` definitionally! -/
abbrev RecStk := List (List ℕ) × (List FlatSyndromeTape × List (List ℕ))
abbrev recStkEnc : RecStk → List Bool :=
  pairBitEnc (listBitEnc (listBitEnc natEnc))
    (pairBitEnc (listBitEnc flatSyndromeTapeEnc) (listBitEnc (listBitEnc natEnc)))

/-- Three-mode control register `((tag, ((X, L), M)), childGaps)`:
- `tag = 0`: `CALL (X, L, M)` (enter child frame)
- `tag = 1`: `STEP` (process `curA` on top frame or decode & return if `A ≤ curA`)
- `tag = 2`: `RET childGaps` (XOR returned child prime gaps for `curA` into top frame). -/
abbrev RecMode := (ℕ × ((ℕ × ℕ) × ℕ)) × List ℕ
abbrev recModeEnc : RecMode → List Bool :=
  pairBitEnc (pairBitEnc natEnc (pairBitEnc nat2Enc natEnc)) (listBitEnc natEnc)

/-- Full loop state `((fuel, ctx), (mode, stk))` of `tmRecLoop M`. -/
abbrev RecLoopSt := (ℕ × RecCtx) × (RecMode × RecStk)
abbrev recLoopStEnc : RecLoopSt → List Bool :=
  pairBitEnc (pairBitEnc natEnc recCtxEnc) (pairBitEnc recModeEnc recStkEnc)

/-- Root input `(ctx, s)` for computing certified prime gaps in `[s * p.L0, (s + 1) * p.L0)`. -/
abbrev RecRootIn := RecCtx × ℕ
abbrev recRootInEnc : RecRootIn → List Bool := pairBitEnc recCtxEnc natEnc

/-- Canonical `RecMode` constructors. -/
def recModeCall (X L M : ℕ) : RecMode := ((0, ((X, L), M)), [])
def recModeStep : RecMode := ((1, ((0, 0), 0)), [])
def recModeRet (gs : List ℕ) : RecMode := ((2, ((0, 0), 0)), gs)

/-- Canonical `RecStk` push / top / tail helpers. -/
def recStkPush (X L M A curA : ℕ) (T : FlatSyndromeTape) (F : List ℕ) (stk : RecStk) : RecStk :=
  ([X, L, M, A, curA] :: stk.1, (T :: stk.2.1, F :: stk.2.2))

def recStkEmpty : RecStk := ([], ([], []))

/-- Pure 5-element unpacking of a metadata list `[X, L, M, A, curA]`. -/
def metaX (m : List ℕ) : ℕ := m.headD 0
def metaL (m : List ℕ) : ℕ := m.tail.headD 0
def metaM (m : List ℕ) : ℕ := m.tail.tail.headD 0
def metaA (m : List ℕ) : ℕ := m.tail.tail.tail.headD 0
def metaCurA (m : List ℕ) : ℕ := m.tail.tail.tail.tail.headD 0

@[simp] lemma meta_pack_eq (X L M A curA : ℕ) :
    metaX [X, L, M, A, curA] = X ∧
    metaL [X, L, M, A, curA] = L ∧
    metaM [X, L, M, A, curA] = M ∧
    metaA [X, L, M, A, curA] = A ∧
    metaCurA [X, L, M, A, curA] = curA := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Wrapper turning `IsLin m` (`PolynomialArithmeticOverBinaryField.lean`) into uniform `timeOf, spaceOf, outLen ≤ C * (|in| + 1)`. -/
private lemma re_isLin_ts {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (m : TM2Spec ea eb f) (hm : Repair.IsLin m) :
    ∃ C : ℕ, ∀ x, m.timeOf x ≤ C * ((ea x).length + 1) ∧
      m.spaceOf x ≤ C * ((ea x).length + 1) ∧ (eb (f x)).length ≤ C * ((ea x).length + 1) := by
  rcases hm with ⟨C, hC⟩; exact ⟨C, hC⟩

private lemma re_isLinM_ts {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (m : TM2Spec ea eb f) (hm : IsLinM m) :
    ∃ C : ℕ, ∀ x, m.timeOf x ≤ C * ((ea x).length + 1) ∧
      m.spaceOf x ≤ C * ((ea x).length + 1) ∧ (eb (f x)).length ≤ C * ((ea x).length + 1) := by
  rcases hm with ⟨C, hC⟩; exact ⟨C, fun x => hC x trivial⟩

private lemma re_cond_ts {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {c : α → Bool} {t e : α → β}
    (mc : TM2Spec ea boolBitEnc c) (mt : TM2Spec ea eb t) (me : TM2Spec ea eb e) (x : α)
    {tc sc tb sb la lb : ℕ}
    (htc : mc.timeOf x ≤ tc) (hsc : mc.spaceOf x ≤ sc)
    (htb : (if c x then mt.timeOf x else me.timeOf x) ≤ tb)
    (hsb : (if c x then mt.spaceOf x else me.spaceOf x) ≤ sb)
    (hla : (ea x).length ≤ la) (hlb : (eb (if c x then t x else e x)).length ≤ lb) :
    (TM2Spec.cond mc mt me).timeOf x ≤ 2 * tc + 2 * tb + 8 * la + 6 * lb + 30 ∧
    (TM2Spec.cond mc mt me).spaceOf x ≤ sc + sb + 4 * la + 3 * lb + 14 := by
  refine ⟨?_, ?_⟩
  · rw [tm2Spec_cond_timeOf]; clear * - htc htb hla hlb; omega
  · have h := tm2Spec_cond_spaceOf_le mc mt me x; clear * - h hsc hsb hla hlb; omega

private lemma re_cond_le {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {c : α → Bool} {t e : α → β}
    {mc : TM2Spec ea boolBitEnc c} {mt : TM2Spec ea eb t} {me : TM2Spec ea eb e} {x : α}
    {tc sc tb sb la lb T S : ℕ}
    (htc : mc.timeOf x ≤ tc) (hsc : mc.spaceOf x ≤ sc)
    (htb : (if c x then mt.timeOf x else me.timeOf x) ≤ tb)
    (hsb : (if c x then mt.spaceOf x else me.spaceOf x) ≤ sb)
    (hla : (ea x).length ≤ la) (hlb : (eb (if c x then t x else e x)).length ≤ lb)
    (hT : 2 * tc + 2 * tb + 8 * la + 6 * lb + 30 ≤ T)
    (hS : sc + sb + 4 * la + 3 * lb + 14 ≤ S) :
    (TM2Spec.cond mc mt me).timeOf x ≤ T ∧ (TM2Spec.cond mc mt me).spaceOf x ≤ S := by
  have h := re_cond_ts mc mt me x htc hsc htb hsb hla hlb
  exact ⟨le_trans h.1 hT, le_trans h.2 hS⟩

private lemma re_id_ts {α : Type} (ea : α → List Bool) (x : α) {la : ℕ} (ha : (ea x).length ≤ la) :
    (TM2Spec.id ea).timeOf x ≤ 4 * la + 8 ∧ (TM2Spec.id ea).spaceOf x ≤ 3 * la + 4 := by
  rw [tm2Spec_id_timeOf, tm2Spec_id_spaceOf]; omega

/-! ## Section 2: Modular Frame-Action Submachines (`EvalLarge`, `ExtractXor`, `DecodeFrame`) -/

/-! ### 2.1 `tmRecEvalLarge M` (Mode 0 `CALL`) -/

abbrev RecEvalIn := RecCtx × ((ℕ × ℕ) × ℕ)
abbrev recEvalInEnc : RecEvalIn → List Bool := pairBitEnc recCtxEnc (pairBitEnc nat2Enc natEnc)

abbrev RecFrameOut := List ℕ × (FlatSyndromeTape × List ℕ)
abbrev recFrameOutEnc : RecFrameOut → List Bool :=
  pairBitEnc (listBitEnc natEnc) (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc))

/-- Pure Mode-0 (`CALL`) frame builder: evaluates compressed interval `(T0, F)`, computes
`A = thm1AM p.K M`, runs `elimOddSquaresFrom A X (X + L) P_base`, XORs `E_large` into `T0`,
and returns `([X, L, M, A, 3], (T1, F))`. -/
def recEvalLargeFn (q : RecEvalIn) : RecFrameOut :=
  let ctx := q.1; let p := ctx.1.1; let hp := ctx.1.2; let P_base := ctx.2.2
  let X := q.2.1.1; let L := q.2.1.2; let M_val := q.2.2
  let ivp := thm1IntervalParamsFn (p, L)
  let seg := evalCompressedIntervalFn ((ivp.1, ((X, L), ivp.2)), hp)
  let A := thm1AM p.K M_val
  let E := elimOddSquaresFrom A X (X + L) P_base
  let T1 := xorGapStreamIntoTapeFn (seg.1, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))
  ([X, L, M_val, A, 3], (T1, seg.2))

private noncomputable def evCtx : TM2Spec recEvalInEnc recCtxEnc (fun q => q.1) := TM2Spec.fst _ _
private noncomputable def evArg : TM2Spec recEvalInEnc (pairBitEnc nat2Enc natEnc) (fun q => q.2) := TM2Spec.snd _ _
private noncomputable def evP : TM2Spec recEvalInEnc paramsEnc (fun q => q.1.1.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp evCtx (TM2Spec.fst _ _)) (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def evHp : TM2Spec recEvalInEnc (listBitEnc natEnc) (fun q => q.1.1.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp evCtx (TM2Spec.fst _ _)) (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def evPbase : TM2Spec recEvalInEnc (listBitEnc natEnc) (fun q => q.1.2.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp evCtx (TM2Spec.snd _ _)) (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def evXL : TM2Spec recEvalInEnc nat2Enc (fun q => q.2.1) :=
  tmSpecCongr (TM2Spec.comp evArg (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def evX : TM2Spec recEvalInEnc natEnc (fun q => q.2.1.1) :=
  tmSpecCongr (TM2Spec.comp evXL (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def evL : TM2Spec recEvalInEnc natEnc (fun q => q.2.1.2) :=
  tmSpecCongr (TM2Spec.comp evXL (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def evM : TM2Spec recEvalInEnc natEnc (fun q => q.2.2) :=
  tmSpecCongr (TM2Spec.comp evArg (TM2Spec.snd _ _)) (fun _ => rfl)

private noncomputable def evIvp (M : MulSpec) :
    TM2Spec recEvalInEnc thm1IvParamsEnc (fun q => thm1IntervalParamsFn (q.1.1.1, q.2.1.2)) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair evP evL) (tmThm1IntervalParams M)) (fun _ => rfl)

private noncomputable def evSeg (M : MulSpec) :
    TM2Spec recEvalInEnc evalIntervalOutEnc
      (fun q =>
        let ivp := thm1IntervalParamsFn (q.1.1.1, q.2.1.2)
        evalCompressedIntervalFn ((ivp.1, ((q.2.1.1, q.2.1.2), ivp.2)), q.1.1.2)) :=
  let mCp := TM2Spec.comp (evIvp M) (TM2Spec.fst _ _)
  let mEL2 := TM2Spec.comp (evIvp M) (TM2Spec.snd _ _)
  let mIn := TM2Spec.pair (TM2Spec.pair mCp (TM2Spec.pair evXL mEL2)) evHp
  tmSpecCongr (TM2Spec.comp mIn (tmEvalCompressedInterval M)) (fun _ => rfl)

private noncomputable def evA (M : MulSpec) :
    TM2Spec recEvalInEnc natEnc (fun q => thm1AM q.1.1.1.K q.2.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp evP tmSpK) evM) (tmThm1AM M)) (fun _ => rfl)

private noncomputable def evElim (M : MulSpec) :
    TM2Spec recEvalInEnc (listBitEnc natEnc)
      (fun q => elimOddSquaresFrom (thm1AM q.1.1.1.K q.2.2) q.2.1.1 (q.2.1.1 + q.2.1.2) q.1.2.2) :=
  let mXLsum := TM2Spec.comp evXL tmNatAdd
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (evA M) (TM2Spec.pair evX (TM2Spec.pair mXLsum evPbase)))
    (tmEliminateOddSquaresFrom M)) (fun _ => rfl)

private noncomputable def evT1 (M : MulSpec) :
    TM2Spec recEvalInEnc flatSyndromeTapeEnc
      (fun q =>
        let p := q.1.1.1; let X := q.2.1.1; let L := q.2.1.2
        let ivp := thm1IntervalParamsFn (p, L)
        let seg := evalCompressedIntervalFn ((ivp.1, ((X, L), ivp.2)), q.1.1.2)
        let E := elimOddSquaresFrom (thm1AM p.K q.2.2) X (X + L) q.1.2.2
        xorGapStreamIntoTapeFn (seg.1, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))) :=
  let mT0 := TM2Spec.comp (evSeg M) (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mW1 := TM2Spec.comp evP tmSpW1
  let mB1 := TM2Spec.comp evP tmSpB1
  let mR2 := TM2Spec.comp evP tmSpR2
  let mIr := TM2Spec.comp evP tmSpIrred
  let mPar := TM2Spec.pair (TM2Spec.pair evX (TM2Spec.pair evL mW1))
    (TM2Spec.pair mB1 (TM2Spec.pair mR2 mIr))
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mT0 (TM2Spec.pair mPar (evElim M))) tmXorGapStreamIntoTape) (fun _ => rfl)

/-- Deterministic `FinTM2` Mode-0 (`CALL`) frame builder machine. -/
noncomputable def tmRecEvalLarge (M : MulSpec) :
    TM2Spec recEvalInEnc recFrameOutEnc recEvalLargeFn :=
  let mC3 := TM2Spec.const recEvalInEnc (listBitEnc natEnc) [3]
  let mL4 := TM2Spec.comp (TM2Spec.pair (evA M) mC3) (tmListCons natEnc)
  let mL3 := TM2Spec.comp (TM2Spec.pair evM mL4) (tmListCons natEnc)
  let mL2 := TM2Spec.comp (TM2Spec.pair evL mL3) (tmListCons natEnc)
  let mMeta := TM2Spec.comp (TM2Spec.pair evX mL2) (tmListCons natEnc)
  let mF := TM2Spec.comp (evSeg M) (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  tmSpecCongr (TM2Spec.pair mMeta (TM2Spec.pair (evT1 M) mF)) (fun _ => rfl)

theorem tmRecEvalLarge_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ q : RecEvalIn,
      let p := q.1.1.1; let hp := q.1.1.2; let P_base := q.1.2.2
      let X := q.2.1.1; let L := q.2.1.2; let M_val := q.2.2
      let ivp := thm1IntervalParamsFn (p, L)
      let segIn : EvalIntervalIn := ((ivp.1, ((X, L), ivp.2)), hp)
      let seg := evalCompressedIntervalFn segIn
      let A := thm1AM p.K M_val
      let E := elimOddSquaresFrom A X (X + L) P_base
      let xIn : PointXorIn := (seg.1, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))
      let T1 := xorGapStreamIntoTapeFn xIn
      let Len := (recEvalInEnc q).length + (thm1IvParamsEnc ivp).length + (evalIntervalOutEnc seg).length +
        (natEnc A).length + (listBitEnc natEnc E).length + (flatSyndromeTapeEnc T1).length + 1
      (tmRecEvalLarge M).timeOf q ≤
        C * ((tmThm1IntervalParams M).timeOf (p, L) +
             (tmEvalCompressedInterval M).timeOf segIn +
             (tmThm1AM M).timeOf (p.K, M_val) +
             (tmEliminateOddSquaresFrom M).timeOf (A, (X, (X + L, P_base))) +
             tmXorGapStreamIntoTape.timeOf xIn + Len) ∧
      (tmRecEvalLarge M).spaceOf q ≤
        C * ((tmThm1IntervalParams M).spaceOf (p, L) +
             (tmEvalCompressedInterval M).spaceOf segIn +
             (tmThm1AM M).spaceOf (p.K, M_val) +
             (tmEliminateOddSquaresFrom M).spaceOf (A, (X, (X + L, P_base))) +
             tmXorGapStreamIntoTape.spaceOf xIn + Len) := by
  obtain ⟨Ck, hCk⟩ := re_isLinM_ts tmSpK isLinM_tmSpK
  obtain ⟨Cw1, hCw1⟩ := re_isLinM_ts tmSpW1 isLinM_tmSpW1
  obtain ⟨Cb1, hCb1⟩ := re_isLinM_ts tmSpB1 isLinM_tmSpB1
  obtain ⟨Cr2, hCr2⟩ := re_isLinM_ts tmSpR2 isLinM_tmSpR2
  obtain ⟨Cir, hCir⟩ := re_isLinM_ts tmSpIrred isLinM_tmSpIrred
  set C0 := Ck + Cw1 + Cb1 + Cr2 + Cir + 10
  refine ⟨10 ^ 16 * C0, fun q => ?_⟩
  intro p hp P_base X L M_val ivp segIn seg A E xIn T1 Len
  have hIn : (recEvalInEnc q).length ≤ Len := by dsimp only [Len]; omega
  have h1L : 1 ≤ Len := by dsimp only [Len]; omega
  have hCtxL : (recCtxEnc q.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q) hIn
  have hArgL : (pairBitEnc nat2Enc natEnc q.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q) hIn
  have hPHpL : (pairBitEnc paramsEnc (listBitEnc natEnc) q.1.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.1) hCtxL
  have hPiPbL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) q.1.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.1) hCtxL
  have hPL : (paramsEnc p).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.1.1) hPHpL
  have hHpL : (listBitEnc natEnc hp).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.1.1) hPHpL
  have hPbL : (listBitEnc natEnc P_base).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.1.2) hPiPbL
  have hXLL : (nat2Enc (X, L)).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.2) hArgL
  have hXL : (natEnc X).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.2.1) hXLL
  have hLL : (natEnc L).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.2.1) hXLL
  have hML : (natEnc M_val).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.2) hArgL
  have hIvpL : (thm1IvParamsEnc ivp).length ≤ Len := by dsimp only [Len]; omega
  have hCpL : (pairBitEnc convParamsEnc convParamsEnc ivp.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ ivp) hIvpL
  have hEL2L : (nat2Enc ivp.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ ivp) hIvpL
  have hSegL : (evalIntervalOutEnc seg).length ≤ Len := by dsimp only [Len]; omega
  have hT0L : (flatSyndromeTapeEnc seg.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ seg) hSegL
  have hFL : (listBitEnc natEnc seg.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ seg) hSegL
  have hAL : (natEnc A).length ≤ Len := by dsimp only [Len]; omega
  have hEL : (listBitEnc natEnc E).length ≤ Len := by dsimp only [Len]; omega
  have hT1L : (flatSyndromeTapeEnc T1).length ≤ Len := by dsimp only [Len]; omega
  have hXLsumL : (natEnc (X + L)).length ≤ 2 * Len := by have := natEnc_length_add_le X L; omega
  -- Projections
  have hCtx := th2_fst_ts _ _ q hIn
  have hArg := th2_snd_ts _ _ q hIn
  have hPHp := th2_comp_ts evCtx (TM2Spec.fst _ _) q hCtx.1 hCtx.2 (th2_fst_ts _ _ q.1 hCtxL).1 (th2_fst_ts _ _ q.1 hCtxL).2 hIn hCtxL hPHpL
  have hPiPb := th2_comp_ts evCtx (TM2Spec.snd _ _) q hCtx.1 hCtx.2 (th2_snd_ts _ _ q.1 hCtxL).1 (th2_snd_ts _ _ q.1 hCtxL).2 hIn hCtxL hPiPbL
  have hP : evP.timeOf q ≤ 1000 * Len ∧ evP.spaceOf q ≤ 1000 * Len := by
    have h := th2_comp_ts _ (TM2Spec.fst _ _) q hPHp.1 hPHp.2 (th2_fst_ts _ _ q.1.1 hPHpL).1 (th2_fst_ts _ _ q.1.1 hPHpL).2 hIn hPHpL hPL
    dsimp only [evP, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hHp : evHp.timeOf q ≤ 1000 * Len ∧ evHp.spaceOf q ≤ 1000 * Len := by
    have h := th2_comp_ts _ (TM2Spec.snd _ _) q hPHp.1 hPHp.2 (th2_snd_ts _ _ q.1.1 hPHpL).1 (th2_snd_ts _ _ q.1.1 hPHpL).2 hIn hPHpL hHpL
    dsimp only [evHp, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hPb : evPbase.timeOf q ≤ 1000 * Len ∧ evPbase.spaceOf q ≤ 1000 * Len := by
    have h := th2_comp_ts _ (TM2Spec.snd _ _) q hPiPb.1 hPiPb.2 (th2_snd_ts _ _ q.1.2 hPiPbL).1 (th2_snd_ts _ _ q.1.2 hPiPbL).2 hIn hPiPbL hPbL
    dsimp only [evPbase, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hXL_ts : evXL.timeOf q ≤ 200 * Len ∧ evXL.spaceOf q ≤ 200 * Len := by
    have h := th2_comp_ts evArg (TM2Spec.fst _ _) q hArg.1 hArg.2 (th2_fst_ts _ _ q.2 hArgL).1 (th2_fst_ts _ _ q.2 hArgL).2 hIn hArgL hXLL
    dsimp only [evXL, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hX_ts : evX.timeOf q ≤ 1000 * Len ∧ evX.spaceOf q ≤ 1000 * Len := by
    have h := th2_comp_ts evXL (TM2Spec.fst _ _) q hXL_ts.1 hXL_ts.2 (th2_fst_ts _ _ q.2.1 hXLL).1 (th2_fst_ts _ _ q.2.1 hXLL).2 hIn hXLL hXL
    dsimp only [evX, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hL_ts : evL.timeOf q ≤ 1000 * Len ∧ evL.spaceOf q ≤ 1000 * Len := by
    have h := th2_comp_ts evXL (TM2Spec.snd _ _) q hXL_ts.1 hXL_ts.2 (th2_snd_ts _ _ q.2.1 hXLL).1 (th2_snd_ts _ _ q.2.1 hXLL).2 hIn hXLL hLL
    dsimp only [evL, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hM_ts : evM.timeOf q ≤ 200 * Len ∧ evM.spaceOf q ≤ 200 * Len := by
    have h := th2_comp_ts evArg (TM2Spec.snd _ _) q hArg.1 hArg.2 (th2_snd_ts _ _ q.2 hArgL).1 (th2_snd_ts _ _ q.2 hArgL).2 hIn hArgL hML
    dsimp only [evM, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hC0_10 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hLen_C0 : Len ≤ C0 * Len := Nat.le_mul_of_pos_left Len (by omega)
  have hSp : ∀ (f : SieveParams → ℕ) (Msp : TM2Spec paramsEnc natEnc f) (Cf : ℕ), Cf ≤ C0 →
      (Msp.timeOf p ≤ Cf * ((paramsEnc p).length + 1) ∧ Msp.spaceOf p ≤ Cf * ((paramsEnc p).length + 1) ∧
       (natEnc (f p)).length ≤ Cf * ((paramsEnc p).length + 1)) →
      (TM2Spec.comp evP Msp).timeOf q ≤ 10 ^ 4 * (C0 * Len) ∧
      (TM2Spec.comp evP Msp).spaceOf q ≤ 10 ^ 4 * (C0 * Len) ∧
      (natEnc (f p)).length ≤ 2 * (C0 * Len) := by
    intro f Msp Cf hCf hM
    have h1 : Cf * ((paramsEnc p).length + 1) ≤ 2 * (C0 * Len) := by
      have hm := Nat.mul_le_mul hCf (show (paramsEnc p).length + 1 ≤ 2 * Len by omega)
      have hr : C0 * (2 * Len) = 2 * (C0 * Len) := by ring
      exact le_trans hm (le_of_eq hr)
    have hc := th2_comp_ts evP Msp q hP.1 hP.2 (le_trans hM.1 h1) (le_trans hM.2.1 h1) hIn hPL (le_trans hM.2.2 h1)
    exact ⟨le_trans hc.1 (by linarith only [hLen_C0, h1L]),
           le_trans hc.2 (by linarith only [hLen_C0, h1L]), le_trans hM.2.2 h1⟩
  have hK := hSp _ tmSpK Ck (by dsimp only [C0]; omega) (hCk p)
  have hW1 := hSp _ tmSpW1 Cw1 (by dsimp only [C0]; omega) (hCw1 p)
  have hB1 := hSp _ tmSpB1 Cb1 (by dsimp only [C0]; omega) (hCb1 p)
  have hR2 := hSp _ tmSpR2 Cr2 (by dsimp only [C0]; omega) (hCr2 p)
  have hIr := hSp _ tmSpIrred Cir (by dsimp only [C0]; omega) (hCir p)
  -- Budgets
  set BT := (tmThm1IntervalParams M).timeOf (p, L) + (tmEvalCompressedInterval M).timeOf segIn +
    (tmThm1AM M).timeOf (p.K, M_val) + (tmEliminateOddSquaresFrom M).timeOf (A, (X, (X + L, P_base))) +
    tmXorGapStreamIntoTape.timeOf xIn + Len
  set BS := (tmThm1IntervalParams M).spaceOf (p, L) + (tmEvalCompressedInterval M).spaceOf segIn +
    (tmThm1AM M).spaceOf (p.K, M_val) + (tmEliminateOddSquaresFrom M).spaceOf (A, (X, (X + L, P_base))) +
    tmXorGapStreamIntoTape.spaceOf xIn + Len
  have hLen_BT : Len ≤ BT := by dsimp only [BT]; omega
  have hLen_BS : Len ≤ BS := by dsimp only [BS]; omega
  have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hC0L_BT : C0 * Len ≤ C0 * BT := Nat.mul_le_mul_left C0 hLen_BT
  have hC0L_BS : C0 * Len ≤ C0 * BS := Nat.mul_le_mul_left C0 hLen_BS
  have hIvpT : (tmThm1IntervalParams M).timeOf (p, L) ≤ BT := by dsimp only [BT]; omega
  have hIvpS : (tmThm1IntervalParams M).spaceOf (p, L) ≤ BS := by dsimp only [BS]; omega
  have hSegT : (tmEvalCompressedInterval M).timeOf segIn ≤ BT := by dsimp only [BT]; omega
  have hSegS : (tmEvalCompressedInterval M).spaceOf segIn ≤ BS := by dsimp only [BS]; omega
  have hAMT : (tmThm1AM M).timeOf (p.K, M_val) ≤ BT := by dsimp only [BT]; omega
  have hAMS : (tmThm1AM M).spaceOf (p.K, M_val) ≤ BS := by dsimp only [BS]; omega
  have hElimT : (tmEliminateOddSquaresFrom M).timeOf (A, (X, (X + L, P_base))) ≤ BT := by dsimp only [BT]; omega
  have hElimS : (tmEliminateOddSquaresFrom M).spaceOf (A, (X, (X + L, P_base))) ≤ BS := by dsimp only [BS]; omega
  have hXorT : tmXorGapStreamIntoTape.timeOf xIn ≤ BT := by dsimp only [BT]; omega
  have hXorS : tmXorGapStreamIntoTape.spaceOf xIn ≤ BS := by dsimp only [BS]; omega
  -- 1. `evIvp`
  have hIvp : (evIvp M).timeOf q ≤ 10 ^ 5 * BT ∧ (evIvp M).spaceOf q ≤ 10 ^ 5 * BS := by
    have hp1 := th2_pair_ts evP evL q hP.1 hP.2 hL_ts.1 hL_ts.2 hIn hPL hLL
    have hc := th2_comp_ts _ (tmThm1IntervalParams M) q hp1.1 hp1.2.1 hIvpT hIvpS hIn hp1.2.2 hIvpL
    dsimp only [evIvp, tmSpecCongr]; exact ⟨by linarith only [hc.1, hLen_BT, h1L], by linarith only [hc.2, hLen_BS, h1L]⟩
  -- 2. `evSeg`
  have hSeg : (evSeg M).timeOf q ≤ 10 ^ 8 * BT ∧ (evSeg M).spaceOf q ≤ 10 ^ 8 * BS := by
    have hCp := th2_comp_ts (evIvp M) (TM2Spec.fst _ _) q hIvp.1 hIvp.2 (th2_fst_ts _ _ ivp hIvpL).1 (th2_fst_ts _ _ ivp hIvpL).2 hIn hIvpL hCpL
    have hEL2 := th2_comp_ts (evIvp M) (TM2Spec.snd _ _) q hIvp.1 hIvp.2 (th2_snd_ts _ _ ivp hIvpL).1 (th2_snd_ts _ _ ivp hIvpL).2 hIn hIvpL hEL2L
    have hP1 := th2_pair_ts evXL _ q hXL_ts.1 hXL_ts.2 hEL2.1 hEL2.2 hIn hXLL hEL2L
    have hP2 := th2_pair_ts _ _ q hCp.1 hCp.2 hP1.1 hP1.2.1 hIn hCpL hP1.2.2
    have hP3 := th2_pair_ts _ evHp q hP2.1 hP2.2.1 hHp.1 hHp.2 hIn hP2.2.2 hHpL
    have hc := th2_comp_ts _ (tmEvalCompressedInterval M) q hP3.1 hP3.2.1 hSegT hSegS hIn hP3.2.2 hSegL
    dsimp only [evSeg, tmSpecCongr]; exact ⟨by linarith only [hc.1, hLen_BT, h1L], by linarith only [hc.2, hLen_BS, h1L]⟩
  -- 3. `evA`
  have hA_ts : (evA M).timeOf q ≤ 10 ^ 6 * (C0 * BT) ∧ (evA M).spaceOf q ≤ 10 ^ 6 * (C0 * BS) := by
    have hp1 := th2_pair_ts _ evM q hK.1 hK.2.1 hM_ts.1 hM_ts.2 hIn hK.2.2 hML
    have hc := th2_comp_ts _ (tmThm1AM M) q hp1.1 hp1.2.1 hAMT hAMS hIn hp1.2.2 hAL
    dsimp only [evA, tmSpecCongr]
    exact ⟨by linarith only [hc.1, hLen_BT, h1L, hBT_C0, hC0L_BT], by linarith only [hc.2, hLen_BS, h1L, hBS_C0, hC0L_BS]⟩
  -- 4. `evElim`
  have hElim_ts : (evElim M).timeOf q ≤ 10 ^ 9 * (C0 * BT) ∧ (evElim M).spaceOf q ≤ 10 ^ 9 * (C0 * BS) := by
    have hAddT : tmNatAdd.timeOf (X, L) ≤ 10 ^ 4 * Len := by have := tmNatAdd_timeOf_le (X, L); dsimp only at this; omega
    have hAddS : tmNatAdd.spaceOf (X, L) ≤ 10 ^ 3 * Len := by have := tmNatAdd_spaceOf_le (X, L); dsimp only at this; omega
    have hSum := th2_comp_ts evXL tmNatAdd q hXL_ts.1 hXL_ts.2 hAddT hAddS hIn hXLL hXLsumL
    have hP1 := th2_pair_ts _ evPbase q hSum.1 hSum.2 hPb.1 hPb.2 hIn hXLsumL hPbL
    have hP2 := th2_pair_ts evX _ q hX_ts.1 hX_ts.2 hP1.1 hP1.2.1 hIn hXL hP1.2.2
    have hP3 := th2_pair_ts (evA M) _ q hA_ts.1 hA_ts.2 hP2.1 hP2.2.1 hIn hAL hP2.2.2
    have hc := th2_comp_ts _ (tmEliminateOddSquaresFrom M) q hP3.1 hP3.2.1 hElimT hElimS hIn hP3.2.2 hEL
    dsimp only [evElim, tmSpecCongr]
    exact ⟨le_trans hc.1 (by linarith only [hLen_BT, h1L, hBT_C0, hC0L_BT]),
           le_trans hc.2 (by linarith only [hLen_BS, h1L, hBS_C0, hC0L_BS])⟩
  -- 5. `evT1`
  have hT1_ts : (evT1 M).timeOf q ≤ 10 ^ 12 * (C0 * BT) ∧ (evT1 M).spaceOf q ≤ 10 ^ 12 * (C0 * BS) := by
    have hT0 := th2_comp_ts (evSeg M) (TM2Spec.fst _ _) q hSeg.1 hSeg.2 (th2_fst_ts _ _ seg hSegL).1 (th2_fst_ts _ _ seg hSegL).2 hIn hSegL hT0L
    have hLW1 := th2_pair_ts evL _ q hL_ts.1 hL_ts.2 hW1.1 hW1.2.1 hIn hLL hW1.2.2
    have hXLW1 := th2_pair_ts evX _ q hX_ts.1 hX_ts.2 hLW1.1 hLW1.2.1 hIn hXL hLW1.2.2
    have hR2Ir := th2_pair_ts _ _ q hR2.1 hR2.2.1 hIr.1 hIr.2.1 hIn hR2.2.2 hIr.2.2
    have hBR2Ir := th2_pair_ts _ _ q hB1.1 hB1.2.1 hR2Ir.1 hR2Ir.2.1 hIn hB1.2.2 hR2Ir.2.2
    have hPar := th2_pair_ts _ _ q hXLW1.1 hXLW1.2.1 hBR2Ir.1 hBR2Ir.2.1 hIn hXLW1.2.2 hBR2Ir.2.2
    have hPE := th2_pair_ts _ (evElim M) q hPar.1 hPar.2.1 hElim_ts.1 hElim_ts.2 hIn hPar.2.2 hEL
    have hTPE := th2_pair_ts _ _ q hT0.1 hT0.2 hPE.1 hPE.2.1 hIn hT0L hPE.2.2
    have hc := th2_comp_ts _ tmXorGapStreamIntoTape q hTPE.1 hTPE.2.1 hXorT hXorS hIn hTPE.2.2 hT1L
    dsimp only [evT1, tmSpecCongr]
    exact ⟨le_trans hc.1 (by linarith only [hLen_BT, h1L, hBT_C0, hC0L_BT]),
           le_trans hc.2 (by linarith only [hLen_BS, h1L, hBS_C0, hC0L_BS])⟩
  -- 6. Assemble `([X, L, M, A, 3], (T1, F))`
  have hC3L : (listBitEnc natEnc [3]).length ≤ 10 := by decide
  have hL4L : (listBitEnc natEnc [A, 3]).length ≤ 4 * Len + 12 := by
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil] at hC3L ⊢; omega
  have hL3L : (listBitEnc natEnc [M_val, A, 3]).length ≤ 8 * Len + 16 := by
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil] at hL4L ⊢; omega
  have hL2L : (listBitEnc natEnc [L, M_val, A, 3]).length ≤ 12 * Len + 20 := by
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil] at hL3L ⊢; omega
  have hMetaL : (listBitEnc natEnc [X, L, M_val, A, 3]).length ≤ 16 * Len + 24 := by
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil] at hL2L ⊢; omega
  have hC3_ts := th2_const_ts recEvalInEnc (listBitEnc natEnc) [3] q hIn hC3L
  have hP4 := th2_pair_ts (evA M) _ q hA_ts.1 hA_ts.2 hC3_ts.1 hC3_ts.2 hIn hAL hC3L
  have hL4_ts := th2_comp_ts _ (tmListCons natEnc) q hP4.1 hP4.2.1
    (show (tmListCons natEnc).timeOf (A, [3]) ≤ 100 * Len by have := tmListCons_timeOf_le natEnc (A, [3]); dsimp only at this; omega)
    (show (tmListCons natEnc).spaceOf (A, [3]) ≤ 100 * Len by have := tmListCons_spaceOf_le natEnc (A, [3]); dsimp only at this; omega)
    hIn hP4.2.2 hL4L
  have hP3 := th2_pair_ts evM _ q hM_ts.1 hM_ts.2 hL4_ts.1 hL4_ts.2 hIn hML hL4L
  have hL3_ts := th2_comp_ts _ (tmListCons natEnc) q hP3.1 hP3.2.1
    (show (tmListCons natEnc).timeOf (M_val, [A, 3]) ≤ 200 * Len by have := tmListCons_timeOf_le natEnc (M_val, [A, 3]); dsimp only at this; omega)
    (show (tmListCons natEnc).spaceOf (M_val, [A, 3]) ≤ 200 * Len by have := tmListCons_spaceOf_le natEnc (M_val, [A, 3]); dsimp only at this; omega)
    hIn hP3.2.2 hL3L
  have hP2 := th2_pair_ts evL _ q hL_ts.1 hL_ts.2 hL3_ts.1 hL3_ts.2 hIn hLL hL3L
  have hL2_ts := th2_comp_ts _ (tmListCons natEnc) q hP2.1 hP2.2.1
    (show (tmListCons natEnc).timeOf (L, [M_val, A, 3]) ≤ 200 * Len by have := tmListCons_timeOf_le natEnc (L, [M_val, A, 3]); dsimp only at this; omega)
    (show (tmListCons natEnc).spaceOf (L, [M_val, A, 3]) ≤ 200 * Len by have := tmListCons_spaceOf_le natEnc (L, [M_val, A, 3]); dsimp only at this; omega)
    hIn hP2.2.2 hL2L
  have hP1 := th2_pair_ts evX _ q hX_ts.1 hX_ts.2 hL2_ts.1 hL2_ts.2 hIn hXL hL2L
  have hMeta_ts := th2_comp_ts _ (tmListCons natEnc) q hP1.1 hP1.2.1
    (show (tmListCons natEnc).timeOf (X, [L, M_val, A, 3]) ≤ 200 * Len by have := tmListCons_timeOf_le natEnc (X, [L, M_val, A, 3]); dsimp only at this; omega)
    (show (tmListCons natEnc).spaceOf (X, [L, M_val, A, 3]) ≤ 200 * Len by have := tmListCons_spaceOf_le natEnc (X, [L, M_val, A, 3]); dsimp only at this; omega)
    hIn hP1.2.2 hMetaL
  have hF_ts := th2_comp_ts (evSeg M) (TM2Spec.snd _ _) q hSeg.1 hSeg.2 (th2_snd_ts _ _ seg hSegL).1 (th2_snd_ts _ _ seg hSegL).2 hIn hSegL hFL
  have hTF := th2_pair_ts (evT1 M) _ q hT1_ts.1 hT1_ts.2 hF_ts.1 hF_ts.2 hIn hT1L hFL
  have hAll := th2_pair_ts _ _ q hMeta_ts.1 hMeta_ts.2 hTF.1 hTF.2.1 hIn hMetaL hTF.2.2
  have hmT : 10 ^ 16 * C0 * BT = 10 ^ 16 * (C0 * BT) := by ring
  have hmS : 10 ^ 16 * C0 * BS = 10 ^ 16 * (C0 * BS) := by ring
  dsimp only [tmRecEvalLarge, tmSpecCongr]
  exact ⟨le_trans hAll.1 (by linarith only [hLen_BT, h1L, hBT_C0, hC0L_BT, hmT]),
         le_trans hAll.2.1 (by linarith only [hLen_BS, h1L, hBS_C0, hC0L_BS, hmS])⟩

attribute [irreducible] tmRecEvalLarge

/-! ### 2.2 `tmRecExtractXor M` (Mode 1 base-tape & Mode 2 `RET`) -/

abbrev RecExXorIn := (SieveParams × ((ℕ × ℕ) × ℕ)) × (FlatSyndromeTape × List ℕ)
abbrev recExXorInEnc : RecExXorIn → List Bool :=
  pairBitEnc (pairBitEnc paramsEnc (pairBitEnc nat2Enc natEnc))
    (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc))

/-- Pure single-`a` extract-and-XOR function: extracts `a² * p ∈ [X, X + L)` from `gs` and XORs
directly into `T`. -/
def recExtractXorFn (q : RecExXorIn) : FlatSyndromeTape :=
  let p := q.1.1; let X := q.1.2.1.1; let L := q.1.2.1.2; let a := q.1.2.2
  let T := q.2.1; let gs := q.2.2
  let E := extractRunGaps a X (X + L) gs
  xorGapStreamIntoTapeFn (T, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))

/-- Deterministic `FinTM2` single-`a` extract-and-XOR machine. -/
noncomputable def tmRecExtractXor (M : MulSpec) :
    TM2Spec recExXorInEnc flatSyndromeTapeEnc recExtractXorFn :=
  let m1 := TM2Spec.fst (pairBitEnc paramsEnc (pairBitEnc nat2Enc natEnc)) (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc))
  let m2 := TM2Spec.snd (pairBitEnc paramsEnc (pairBitEnc nat2Enc natEnc)) (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc))
  let mP := TM2Spec.comp m1 (TM2Spec.fst paramsEnc (pairBitEnc nat2Enc natEnc))
  let mXLa := TM2Spec.comp m1 (TM2Spec.snd paramsEnc (pairBitEnc nat2Enc natEnc))
  let mXL := TM2Spec.comp mXLa (TM2Spec.fst nat2Enc natEnc)
  let mX := TM2Spec.comp mXL (TM2Spec.fst natEnc natEnc)
  let mL := TM2Spec.comp mXL (TM2Spec.snd natEnc natEnc)
  let mA := TM2Spec.comp mXLa (TM2Spec.snd nat2Enc natEnc)
  let mT := TM2Spec.comp m2 (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mGs := TM2Spec.comp m2 (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  let mXLsum := TM2Spec.comp mXL tmNatAdd
  let mE := TM2Spec.comp (TM2Spec.pair mA (TM2Spec.pair mX (TM2Spec.pair mXLsum mGs))) (tmExtractRunGaps M)
  let mPar := TM2Spec.pair (TM2Spec.pair mX (TM2Spec.pair mL (TM2Spec.comp mP tmSpW1)))
    (TM2Spec.pair (TM2Spec.comp mP tmSpB1) (TM2Spec.pair (TM2Spec.comp mP tmSpR2) (TM2Spec.comp mP tmSpIrred)))
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mT (TM2Spec.pair mPar mE)) tmXorGapStreamIntoTape) (fun _ => rfl)

theorem tmRecExtractXor_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ q : RecExXorIn,
      let p := q.1.1; let X := q.1.2.1.1; let L := q.1.2.1.2; let a := q.1.2.2
      let T := q.2.1; let gs := q.2.2
      let E := extractRunGaps a X (X + L) gs
      let xIn : PointXorIn := (T, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))
      let T' := xorGapStreamIntoTapeFn xIn
      let Len := (recExXorInEnc q).length + (listBitEnc natEnc E).length + (flatSyndromeTapeEnc T').length + 1
      (tmRecExtractXor M).timeOf q ≤
        C * ((tmExtractRunGaps M).timeOf (a, (X, (X + L, gs))) + tmXorGapStreamIntoTape.timeOf xIn + Len) ∧
      (tmRecExtractXor M).spaceOf q ≤
        C * ((tmExtractRunGaps M).spaceOf (a, (X, (X + L, gs))) + tmXorGapStreamIntoTape.spaceOf xIn + Len) := by
  obtain ⟨Cw1, hCw1⟩ := re_isLinM_ts tmSpW1 isLinM_tmSpW1
  obtain ⟨Cb1, hCb1⟩ := re_isLinM_ts tmSpB1 isLinM_tmSpB1
  obtain ⟨Cr2, hCr2⟩ := re_isLinM_ts tmSpR2 isLinM_tmSpR2
  obtain ⟨Cir, hCir⟩ := re_isLinM_ts tmSpIrred isLinM_tmSpIrred
  set C0 := Cw1 + Cb1 + Cr2 + Cir + 10
  refine ⟨10 ^ 13 * C0, fun q => ?_⟩
  intro p X L a T gs E xIn T' Len
  have hIn : (recExXorInEnc q).length ≤ Len := by dsimp only [Len]; omega
  have h1L : 1 ≤ Len := by dsimp only [Len]; omega
  have h1_l : (pairBitEnc paramsEnc (pairBitEnc nat2Enc natEnc) q.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q) hIn
  have h2_l : (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc) q.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q) hIn
  have hPL : (paramsEnc p).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.1) h1_l
  have hXLaL : (pairBitEnc nat2Enc natEnc q.1.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.1) h1_l
  have hXLL : (nat2Enc (X, L)).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.1.2) hXLaL
  have hXL : (natEnc X).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.1.2.1) hXLL
  have hLL : (natEnc L).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.1.2.1) hXLL
  have hAL : (natEnc a).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.1.2) hXLaL
  have hTL : (flatSyndromeTapeEnc T).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.2) h2_l
  have hGsL : (listBitEnc natEnc gs).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.2) h2_l
  have hEL : (listBitEnc natEnc E).length ≤ Len := by dsimp only [Len]; omega
  have hT'L : (flatSyndromeTapeEnc T').length ≤ Len := by dsimp only [Len]; omega
  have hXLsumL : (natEnc (X + L)).length ≤ 2 * Len := by have := natEnc_length_add_le X L; omega
  have hm1 := th2_fst_ts _ _ q hIn
  have hm2 := th2_snd_ts _ _ q hIn
  have hmP := th2_comp_ts _ (TM2Spec.fst _ _) q hm1.1 hm1.2 (th2_fst_ts _ _ q.1 h1_l).1 (th2_fst_ts _ _ q.1 h1_l).2 hIn h1_l hPL
  have hmXLa := th2_comp_ts _ (TM2Spec.snd _ _) q hm1.1 hm1.2 (th2_snd_ts _ _ q.1 h1_l).1 (th2_snd_ts _ _ q.1 h1_l).2 hIn h1_l hXLaL
  have hmXL := th2_comp_ts _ (TM2Spec.fst _ _) q hmXLa.1 hmXLa.2 (th2_fst_ts _ _ q.1.2 hXLaL).1 (th2_fst_ts _ _ q.1.2 hXLaL).2 hIn hXLaL hXLL
  have hmX := th2_comp_ts _ (TM2Spec.fst _ _) q hmXL.1 hmXL.2 (th2_fst_ts _ _ q.1.2.1 hXLL).1 (th2_fst_ts _ _ q.1.2.1 hXLL).2 hIn hXLL hXL
  have hmL := th2_comp_ts _ (TM2Spec.snd _ _) q hmXL.1 hmXL.2 (th2_snd_ts _ _ q.1.2.1 hXLL).1 (th2_snd_ts _ _ q.1.2.1 hXLL).2 hIn hXLL hLL
  have hmA := th2_comp_ts _ (TM2Spec.snd _ _) q hmXLa.1 hmXLa.2 (th2_snd_ts _ _ q.1.2 hXLaL).1 (th2_snd_ts _ _ q.1.2 hXLaL).2 hIn hXLaL hAL
  have hmT := th2_comp_ts _ (TM2Spec.fst _ _) q hm2.1 hm2.2 (th2_fst_ts _ _ q.2 h2_l).1 (th2_fst_ts _ _ q.2 h2_l).2 hIn h2_l hTL
  have hmGs := th2_comp_ts _ (TM2Spec.snd _ _) q hm2.1 hm2.2 (th2_snd_ts _ _ q.2 h2_l).1 (th2_snd_ts _ _ q.2 h2_l).2 hIn h2_l hGsL
  have hC0_10 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hLen_C0 : Len ≤ C0 * Len := Nat.le_mul_of_pos_left Len (by omega)
  have hSp : ∀ (f : SieveParams → ℕ) (Msp : TM2Spec paramsEnc natEnc f) (Cf : ℕ), Cf ≤ C0 →
      (Msp.timeOf p ≤ Cf * ((paramsEnc p).length + 1) ∧ Msp.spaceOf p ≤ Cf * ((paramsEnc p).length + 1) ∧
       (natEnc (f p)).length ≤ Cf * ((paramsEnc p).length + 1)) →
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc paramsEnc (pairBitEnc nat2Enc natEnc)) (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc)))
        (TM2Spec.fst paramsEnc (pairBitEnc nat2Enc natEnc))) Msp).timeOf q ≤ 10 ^ 4 * (C0 * Len) ∧
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc paramsEnc (pairBitEnc nat2Enc natEnc)) (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc)))
        (TM2Spec.fst paramsEnc (pairBitEnc nat2Enc natEnc))) Msp).spaceOf q ≤ 10 ^ 4 * (C0 * Len) ∧
      (natEnc (f p)).length ≤ 2 * (C0 * Len) := by
    intro f Msp Cf hCf hM
    have h1 : Cf * ((paramsEnc p).length + 1) ≤ 2 * (C0 * Len) := by
      have hm := Nat.mul_le_mul hCf (show (paramsEnc p).length + 1 ≤ 2 * Len by omega)
      have hr : C0 * (2 * Len) = 2 * (C0 * Len) := by ring
      exact le_trans hm (le_of_eq hr)
    have hc := th2_comp_ts _ Msp q hmP.1 hmP.2 (le_trans hM.1 h1) (le_trans hM.2.1 h1) hIn hPL (le_trans hM.2.2 h1)
    exact ⟨le_trans hc.1 (by linarith only [hLen_C0, h1L]),
           le_trans hc.2 (by linarith only [hLen_C0, h1L]), le_trans hM.2.2 h1⟩
  have hW1 := hSp _ tmSpW1 Cw1 (by dsimp only [C0]; omega) (hCw1 p)
  have hB1 := hSp _ tmSpB1 Cb1 (by dsimp only [C0]; omega) (hCb1 p)
  have hR2 := hSp _ tmSpR2 Cr2 (by dsimp only [C0]; omega) (hCr2 p)
  have hIr := hSp _ tmSpIrred Cir (by dsimp only [C0]; omega) (hCir p)
  set BT := (tmExtractRunGaps M).timeOf (a, (X, (X + L, gs))) + tmXorGapStreamIntoTape.timeOf xIn + Len
  set BS := (tmExtractRunGaps M).spaceOf (a, (X, (X + L, gs))) + tmXorGapStreamIntoTape.spaceOf xIn + Len
  have hExtT : (tmExtractRunGaps M).timeOf (a, (X, (X + L, gs))) ≤ BT := by dsimp only [BT]; omega
  have hExtS : (tmExtractRunGaps M).spaceOf (a, (X, (X + L, gs))) ≤ BS := by dsimp only [BS]; omega
  have hXorT : tmXorGapStreamIntoTape.timeOf xIn ≤ BT := by dsimp only [BT]; omega
  have hXorS : tmXorGapStreamIntoTape.spaceOf xIn ≤ BS := by dsimp only [BS]; omega
  have hLen_BT : Len ≤ BT := by dsimp only [BT]; omega
  have hLen_BS : Len ≤ BS := by dsimp only [BS]; omega
  have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hC0L_BT : C0 * Len ≤ C0 * BT := Nat.mul_le_mul_left C0 hLen_BT
  have hC0L_BS : C0 * Len ≤ C0 * BS := Nat.mul_le_mul_left C0 hLen_BS
  have hAddT : tmNatAdd.timeOf (X, L) ≤ 10 ^ 4 * Len := by have := tmNatAdd_timeOf_le (X, L); dsimp only at this; omega
  have hAddS : tmNatAdd.spaceOf (X, L) ≤ 10 ^ 3 * Len := by have := tmNatAdd_spaceOf_le (X, L); dsimp only at this; omega
  have hSum := th2_comp_ts _ tmNatAdd q hmXL.1 hmXL.2 hAddT hAddS hIn hXLL hXLsumL
  have hE1 := th2_pair_ts _ _ q hSum.1 hSum.2 hmGs.1 hmGs.2 hIn hXLsumL hGsL
  have hE2 := th2_pair_ts _ _ q hmX.1 hmX.2 hE1.1 hE1.2.1 hIn hXL hE1.2.2
  have hE3 := th2_pair_ts _ _ q hmA.1 hmA.2 hE2.1 hE2.2.1 hIn hAL hE2.2.2
  have hE_ts := th2_comp_ts _ (tmExtractRunGaps M) q hE3.1 hE3.2.1 hExtT hExtS hIn hE3.2.2 hEL
  have hLW1 := th2_pair_ts _ _ q hmL.1 hmL.2 hW1.1 hW1.2.1 hIn hLL hW1.2.2
  have hXLW1 := th2_pair_ts _ _ q hmX.1 hmX.2 hLW1.1 hLW1.2.1 hIn hXL hLW1.2.2
  have hR2Ir := th2_pair_ts _ _ q hR2.1 hR2.2.1 hIr.1 hIr.2.1 hIn hR2.2.2 hIr.2.2
  have hBR2Ir := th2_pair_ts _ _ q hB1.1 hB1.2.1 hR2Ir.1 hR2Ir.2.1 hIn hB1.2.2 hR2Ir.2.2
  have hPar := th2_pair_ts _ _ q hXLW1.1 hXLW1.2.1 hBR2Ir.1 hBR2Ir.2.1 hIn hXLW1.2.2 hBR2Ir.2.2
  have hPE := th2_pair_ts _ _ q hPar.1 hPar.2.1 hE_ts.1 hE_ts.2 hIn hPar.2.2 hEL
  have hTPE := th2_pair_ts _ _ q hmT.1 hmT.2 hPE.1 hPE.2.1 hIn hTL hPE.2.2
  have hAll := th2_comp_ts _ tmXorGapStreamIntoTape q hTPE.1 hTPE.2.1 hXorT hXorS hIn hTPE.2.2 hT'L
  have hmT' : 10 ^ 13 * C0 * BT = 10 ^ 13 * (C0 * BT) := by ring
  have hmS' : 10 ^ 13 * C0 * BS = 10 ^ 13 * (C0 * BS) := by ring
  dsimp only [tmRecExtractXor, tmSpecCongr]
  exact ⟨le_trans hAll.1 (by linarith only [hLen_BT, h1L, hBT_C0, hC0L_BT, hmT']),
         le_trans hAll.2 (by linarith only [hLen_BS, h1L, hBS_C0, hC0L_BS, hmS'])⟩

attribute [irreducible] tmRecExtractXor

/-! ### 2.3 `tmRecDecodeFrame M` (Mode 1 Exit `curA ≥ A`) -/

abbrev RecDecIn := RecCtx × ((ℕ × ℕ) × (FlatSyndromeTape × List ℕ))
abbrev recDecInEnc : RecDecIn → List Bool :=
  pairBitEnc recCtxEnc (pairBitEnc nat2Enc (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc)))

/-- Pure frame decode-certify function: calls `decodeCertifyInterval` with `clipN = X + L, prev = 0`
and returns the certified gap-encoded prime stream `.2`. -/
def recDecodeFrameFn (q : RecDecIn) : List ℕ :=
  let p := q.1.1.1; let piBnd := q.1.2.1
  let X := q.2.1.1; let L := q.2.1.2; let T := q.2.2.1; let F := q.2.2.2
  (decodeCertifyInterval ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (piBnd, 0)))).2

/-- Deterministic `FinTM2` frame decode-certify machine. -/
noncomputable def tmRecDecodeFrame (M : MulSpec) :
    TM2Spec recDecInEnc natListEnc recDecodeFrameFn :=
  let mCtx := TM2Spec.fst recCtxEnc (pairBitEnc nat2Enc (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc)))
  let mArg := TM2Spec.snd recCtxEnc (pairBitEnc nat2Enc (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc)))
  let mP := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.fst _ _)) (TM2Spec.fst _ _)
  let mPi := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.snd _ _)) (TM2Spec.fst _ _)
  let mXL := TM2Spec.comp mArg (TM2Spec.fst _ _)
  let mTF := TM2Spec.comp mArg (TM2Spec.snd _ _)
  let mW12 := TM2Spec.pair (TM2Spec.comp mP tmSpW1) (TM2Spec.comp mP tmSpW2)
  let mR23 := TM2Spec.pair (TM2Spec.comp mP tmSpR2) (TM2Spec.comp mP tmSpR3)
  let mIrXL := TM2Spec.pair (TM2Spec.comp mP tmSpIrred) (TM2Spec.comp mXL tmNatAdd)
  let mCfg := TM2Spec.pair (TM2Spec.pair mXL mW12) (TM2Spec.pair mR23 mIrXL)
  let mDat := TM2Spec.pair mTF (TM2Spec.pair mPi (TM2Spec.const recDecInEnc natEnc 0))
  let mDec := TM2Spec.comp (TM2Spec.pair mCfg mDat) (tmDecodeCertifyInterval M)
  tmSpecCongr (TM2Spec.comp mDec (TM2Spec.snd natEnc (listBitEnc natEnc))) (fun _ => rfl)

theorem tmRecDecodeFrame_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ q : RecDecIn,
      let p := q.1.1.1; let piBnd := q.1.2.1
      let X := q.2.1.1; let L := q.2.1.2; let T := q.2.2.1; let F := q.2.2.2
      let dIn : DecodeIntervalInput :=
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (piBnd, 0)))
      let dec := decodeCertifyInterval dIn
      let Len := (recDecInEnc q).length + (pairBitEnc natEnc (listBitEnc natEnc) dec).length + 1
      (tmRecDecodeFrame M).timeOf q ≤ C * ((tmDecodeCertifyInterval M).timeOf dIn + Len) ∧
      (tmRecDecodeFrame M).spaceOf q ≤ C * ((tmDecodeCertifyInterval M).spaceOf dIn + Len) := by
  obtain ⟨Cw1, hCw1⟩ := re_isLinM_ts tmSpW1 isLinM_tmSpW1
  obtain ⟨Cw2, hCw2⟩ := re_isLinM_ts tmSpW2 isLinM_tmSpW2
  obtain ⟨Cr2, hCr2⟩ := re_isLinM_ts tmSpR2 isLinM_tmSpR2
  obtain ⟨Cr3, hCr3⟩ := re_isLinM_ts tmSpR3 isLinM_tmSpR3
  obtain ⟨Cir, hCir⟩ := re_isLinM_ts tmSpIrred isLinM_tmSpIrred
  set C0 := Cw1 + Cw2 + Cr2 + Cr3 + Cir + 10
  refine ⟨10 ^ 13 * C0, fun q => ?_⟩
  intro p piBnd X L T F dIn dec Len
  have hIn : (recDecInEnc q).length ≤ Len := by dsimp only [Len]; omega
  have h1L : 1 ≤ Len := by dsimp only [Len]; omega
  have hCtxL : (recCtxEnc q.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q) hIn
  have hArgL : (pairBitEnc nat2Enc (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc)) q.2).length ≤ Len :=
    le_trans (pairBitEnc_snd_le _ _ q) hIn
  have hPHpL : (pairBitEnc paramsEnc (listBitEnc natEnc) q.1.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.1) hCtxL
  have hPiPbL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) q.1.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.1) hCtxL
  have hPL : (paramsEnc p).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.1.1) hPHpL
  have hPiL : (listBitEnc natEnc piBnd).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.1.2) hPiPbL
  have hXLL : (nat2Enc (X, L)).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.2) hArgL
  have hTFL : (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc) (T, F)).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.2) hArgL
  have hXL : (natEnc X).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q.2.1) hXLL
  have hLL : (natEnc L).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q.2.1) hXLL
  have hXLsumL : (natEnc (X + L)).length ≤ 2 * Len := by have := natEnc_length_add_le X L; omega
  have hDecL : (pairBitEnc natEnc (listBitEnc natEnc) dec).length ≤ Len := by dsimp only [Len]; omega
  have hOutL : (listBitEnc natEnc dec.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ dec) hDecL
  have hmCtx := th2_fst_ts _ _ q hIn
  have hmArg := th2_snd_ts _ _ q hIn
  have hmPHp := th2_comp_ts _ (TM2Spec.fst _ _) q hmCtx.1 hmCtx.2 (th2_fst_ts _ _ q.1 hCtxL).1 (th2_fst_ts _ _ q.1 hCtxL).2 hIn hCtxL hPHpL
  have hmPiPb := th2_comp_ts _ (TM2Spec.snd _ _) q hmCtx.1 hmCtx.2 (th2_snd_ts _ _ q.1 hCtxL).1 (th2_snd_ts _ _ q.1 hCtxL).2 hIn hCtxL hPiPbL
  have hmP := th2_comp_ts _ (TM2Spec.fst _ _) q hmPHp.1 hmPHp.2 (th2_fst_ts _ _ q.1.1 hPHpL).1 (th2_fst_ts _ _ q.1.1 hPHpL).2 hIn hPHpL hPL
  have hmPi := th2_comp_ts _ (TM2Spec.fst _ _) q hmPiPb.1 hmPiPb.2 (th2_fst_ts _ _ q.1.2 hPiPbL).1 (th2_fst_ts _ _ q.1.2 hPiPbL).2 hIn hPiPbL hPiL
  have hmXL := th2_comp_ts _ (TM2Spec.fst _ _) q hmArg.1 hmArg.2 (th2_fst_ts _ _ q.2 hArgL).1 (th2_fst_ts _ _ q.2 hArgL).2 hIn hArgL hXLL
  have hmTF := th2_comp_ts _ (TM2Spec.snd _ _) q hmArg.1 hmArg.2 (th2_snd_ts _ _ q.2 hArgL).1 (th2_snd_ts _ _ q.2 hArgL).2 hIn hArgL hTFL
  have hC0_10 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hLen_C0 : Len ≤ C0 * Len := Nat.le_mul_of_pos_left Len (by omega)
  have hSp : ∀ (f : SieveParams → ℕ) (Msp : TM2Spec paramsEnc natEnc f) (Cf : ℕ), Cf ≤ C0 →
      (Msp.timeOf p ≤ Cf * ((paramsEnc p).length + 1) ∧ Msp.spaceOf p ≤ Cf * ((paramsEnc p).length + 1) ∧
       (natEnc (f p)).length ≤ Cf * ((paramsEnc p).length + 1)) →
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst recCtxEnc (pairBitEnc nat2Enc (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc))))
        (TM2Spec.fst (pairBitEnc paramsEnc (listBitEnc natEnc)) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))))
        (TM2Spec.fst paramsEnc (listBitEnc natEnc))) Msp).timeOf q ≤ 10 ^ 4 * (C0 * Len) ∧
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst recCtxEnc (pairBitEnc nat2Enc (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc))))
        (TM2Spec.fst (pairBitEnc paramsEnc (listBitEnc natEnc)) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))))
        (TM2Spec.fst paramsEnc (listBitEnc natEnc))) Msp).spaceOf q ≤ 10 ^ 4 * (C0 * Len) ∧
      (natEnc (f p)).length ≤ 2 * (C0 * Len) := by
    intro f Msp Cf hCf hM
    have h1 : Cf * ((paramsEnc p).length + 1) ≤ 2 * (C0 * Len) := by
      have hm := Nat.mul_le_mul hCf (show (paramsEnc p).length + 1 ≤ 2 * Len by omega)
      have hr : C0 * (2 * Len) = 2 * (C0 * Len) := by ring
      exact le_trans hm (le_of_eq hr)
    have hc := th2_comp_ts _ Msp q hmP.1 hmP.2 (le_trans hM.1 h1) (le_trans hM.2.1 h1) hIn hPL (le_trans hM.2.2 h1)
    exact ⟨le_trans hc.1 (by linarith only [hLen_C0, h1L]),
           le_trans hc.2 (by linarith only [hLen_C0, h1L]), le_trans hM.2.2 h1⟩
  have hW1 := hSp _ tmSpW1 Cw1 (by dsimp only [C0]; omega) (hCw1 p)
  have hW2 := hSp _ tmSpW2 Cw2 (by dsimp only [C0]; omega) (hCw2 p)
  have hR2 := hSp _ tmSpR2 Cr2 (by dsimp only [C0]; omega) (hCr2 p)
  have hR3 := hSp _ tmSpR3 Cr3 (by dsimp only [C0]; omega) (hCr3 p)
  have hIr := hSp _ tmSpIrred Cir (by dsimp only [C0]; omega) (hCir p)
  set BT := (tmDecodeCertifyInterval M).timeOf dIn + Len
  set BS := (tmDecodeCertifyInterval M).spaceOf dIn + Len
  have hDecT : (tmDecodeCertifyInterval M).timeOf dIn ≤ BT := by dsimp only [BT]; omega
  have hDecS : (tmDecodeCertifyInterval M).spaceOf dIn ≤ BS := by dsimp only [BS]; omega
  have hLen_BT : Len ≤ BT := by dsimp only [BT]; omega
  have hLen_BS : Len ≤ BS := by dsimp only [BS]; omega
  have hBT_C0 : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hBS_C0 : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hC0L_BT : C0 * Len ≤ C0 * BT := Nat.mul_le_mul_left C0 hLen_BT
  have hC0L_BS : C0 * Len ≤ C0 * BS := Nat.mul_le_mul_left C0 hLen_BS
  have hAddT : tmNatAdd.timeOf (X, L) ≤ 10 ^ 4 * Len := by have := tmNatAdd_timeOf_le (X, L); dsimp only at this; omega
  have hAddS : tmNatAdd.spaceOf (X, L) ≤ 10 ^ 3 * Len := by have := tmNatAdd_spaceOf_le (X, L); dsimp only at this; omega
  have hSum := th2_comp_ts _ tmNatAdd q hmXL.1 hmXL.2 hAddT hAddS hIn hXLL hXLsumL
  have hW12 := th2_pair_ts _ _ q hW1.1 hW1.2.1 hW2.1 hW2.2.1 hIn hW1.2.2 hW2.2.2
  have hR23 := th2_pair_ts _ _ q hR2.1 hR2.2.1 hR3.1 hR3.2.1 hIn hR2.2.2 hR3.2.2
  have hIrXL := th2_pair_ts _ _ q hIr.1 hIr.2.1 hSum.1 hSum.2 hIn hIr.2.2 hXLsumL
  have hC1 := th2_pair_ts _ _ q hmXL.1 hmXL.2 hW12.1 hW12.2.1 hIn hXLL hW12.2.2
  have hC2 := th2_pair_ts _ _ q hR23.1 hR23.2.1 hIrXL.1 hIrXL.2.1 hIn hR23.2.2 hIrXL.2.2
  have hCfg := th2_pair_ts _ _ q hC1.1 hC1.2.1 hC2.1 hC2.2.1 hIn hC1.2.2 hC2.2.2
  have h0_ts := th2_const_ts recDecInEnc natEnc 0 q hIn (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero])
  have hPi0 := th2_pair_ts _ _ q hmPi.1 hmPi.2 h0_ts.1 h0_ts.2 hIn hPiL (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero])
  have hDat := th2_pair_ts _ _ q hmTF.1 hmTF.2 hPi0.1 hPi0.2.1 hIn hTFL hPi0.2.2
  have hInD := th2_pair_ts _ _ q hCfg.1 hCfg.2.1 hDat.1 hDat.2.1 hIn hCfg.2.2 hDat.2.2
  have hDec := th2_comp_ts _ (tmDecodeCertifyInterval M) q hInD.1 hInD.2.1 hDecT hDecS hIn hInD.2.2 hDecL
  have hAll := th2_comp_ts _ (TM2Spec.snd natEnc (listBitEnc natEnc)) q hDec.1 hDec.2
    (th2_snd_ts _ _ dec hDecL).1 (th2_snd_ts _ _ dec hDecL).2 hIn hDecL hOutL
  have hmT' : 10 ^ 13 * C0 * BT = 10 ^ 13 * (C0 * BT) := by ring
  have hmS' : 10 ^ 13 * C0 * BS = 10 ^ 13 * (C0 * BS) := by ring
  dsimp only [tmRecDecodeFrame, tmSpecCongr]
  exact ⟨le_trans hAll.1 (by linarith only [hLen_BT, h1L, hBT_C0, hC0L_BT, hmT']),
         le_trans hAll.2 (by linarith only [hLen_BS, h1L, hBS_C0, hC0L_BS, hmS'])⟩

attribute [irreducible] tmRecDecodeFrame

/-! ## Section 3: 3-Mode Loop Step Machine `tmRecStep M` & Fuel-Bounded `tmRecElim M` -/

/-- Pure 3-mode step function `recStepFn : RecLoopSt → RecLoopSt ⊕ List ℕ`. -/
def recStepFn (st : RecLoopSt) : RecLoopSt ⊕ List ℕ :=
  let fuel := st.1.1; let ctx := st.1.2; let mode := st.2.1; let stk := st.2.2
  if decide (fuel = 0) then .inr []
  else
    let fuel' := fuel - 1
    if decide (mode.1.1 = 0) then
      -- Mode 0 (`CALL`): evaluate compressed interval + large-multiplier elim, push new frame
      let fr := recEvalLargeFn (ctx, mode.1.2)
      .inl ((fuel', ctx), (recModeStep, (fr.1 :: stk.1, (fr.2.1 :: stk.2.1, fr.2.2 :: stk.2.2))))
    else if decide (mode.1.1 = 1) then
      -- Mode 1 (`STEP`): inspect top frame
      if stk.1.isEmpty then .inr []
      else
        let m := stk.1.headD []
        let X := metaX m; let L := metaL m; let M_val := metaM m
        let A := metaA m; let curA := metaCurA m
        let T := stk.2.1.headD []; let F := stk.2.2.headD []
        let restM := stk.1.tail; let restT := stk.2.1.tail; let restF := stk.2.2.tail
        if decide (A ≤ curA) then
          let gs := recDecodeFrameFn (ctx, ((X, L), (T, F)))
          if restM.isEmpty then .inr gs
          else .inl ((fuel', ctx), (recModeRet gs, (restM, (restT, restF))))
        else
          let p := ctx.1.1
          let U := 2 * (p.B2 * p.W3)
          let ch := thm1ChildInterval U X L curA
          if decide (ch.1 + ch.2 ≤ 2 * p.L0) then
            let T' := recExtractXorFn ((p, ((X, L), curA)), (T, ctx.2.2))
            let m' := [X, L, M_val, A, curA + 2]
            .inl ((fuel', ctx), (recModeStep, (m' :: restM, (T' :: restT, F :: restF))))
          else
            .inl ((fuel', ctx), (recModeCall ch.1 ch.2 (M_val * curA), stk))
    else
      -- Mode 2 (`RET childGaps`): XOR returned child primes into top frame
      if stk.1.isEmpty then .inr []
      else
        let m := stk.1.headD []
        let X := metaX m; let L := metaL m; let M_val := metaM m
        let A := metaA m; let curA := metaCurA m
        let T := stk.2.1.headD []; let F := stk.2.2.headD []
        let restM := stk.1.tail; let restT := stk.2.1.tail; let restF := stk.2.2.tail
        let T' := recExtractXorFn ((ctx.1.1, ((X, L), curA)), (T, mode.2))
        let m' := [X, L, M_val, A, curA + 2]
        .inl ((fuel', ctx), (recModeStep, (m' :: restM, (T' :: restT, F :: restF))))

lemma recStepFn_fuel_decr {st st' : RecLoopSt} (h : recStepFn st = .inl st') :
    st'.1.1 < st.1.1 := by
  unfold recStepFn at h
  dsimp only at h
  by_cases hf0 : st.1.1 = 0
  · simp [hf0] at h
  · simp only [hf0, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h <;> (try cases h) <;> (dsimp only; omega)

-- Flat projections on `RecLoopSt` (kept concise and private)
private noncomputable def rsFC : TM2Spec recLoopStEnc (pairBitEnc natEnc recCtxEnc) (fun st => st.1) := TM2Spec.fst _ _
private noncomputable def rsMS : TM2Spec recLoopStEnc (pairBitEnc recModeEnc recStkEnc) (fun st => st.2) := TM2Spec.snd _ _
private noncomputable def rsFuel : TM2Spec recLoopStEnc natEnc (fun st => st.1.1) :=
  tmSpecCongr (TM2Spec.comp rsFC (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def rsFuel' : TM2Spec recLoopStEnc natEnc (fun st => st.1.1 - 1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair rsFuel (TM2Spec.const recLoopStEnc natEnc 1)) tmNatSub) (fun _ => rfl)
private noncomputable def rsCtx : TM2Spec recLoopStEnc recCtxEnc (fun st => st.1.2) :=
  tmSpecCongr (TM2Spec.comp rsFC (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def rsP : TM2Spec recLoopStEnc paramsEnc (fun st => st.1.2.1.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp rsCtx (TM2Spec.fst _ _)) (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def rsPbase : TM2Spec recLoopStEnc (listBitEnc natEnc) (fun st => st.1.2.2.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp rsCtx (TM2Spec.snd _ _)) (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def rsMode : TM2Spec recLoopStEnc recModeEnc (fun st => st.2.1) :=
  tmSpecCongr (TM2Spec.comp rsMS (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def rsTag : TM2Spec recLoopStEnc natEnc (fun st => st.2.1.1.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp rsMode (TM2Spec.fst _ _)) (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def rsCallArg : TM2Spec recLoopStEnc (pairBitEnc nat2Enc natEnc) (fun st => st.2.1.1.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp rsMode (TM2Spec.fst _ _)) (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def rsRetGs : TM2Spec recLoopStEnc (listBitEnc natEnc) (fun st => st.2.1.2) :=
  tmSpecCongr (TM2Spec.comp rsMode (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def rsStk : TM2Spec recLoopStEnc recStkEnc (fun st => st.2.2) :=
  tmSpecCongr (TM2Spec.comp rsMS (TM2Spec.snd _ _)) (fun _ => rfl)
private noncomputable def rsMStk : TM2Spec recLoopStEnc (listBitEnc (listBitEnc natEnc)) (fun st => st.2.2.1) :=
  tmSpecCongr (TM2Spec.comp rsStk (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def rsTStk : TM2Spec recLoopStEnc (listBitEnc flatSyndromeTapeEnc) (fun st => st.2.2.2.1) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp rsStk (TM2Spec.snd _ _)) (TM2Spec.fst _ _)) (fun _ => rfl)
private noncomputable def rsFStk : TM2Spec recLoopStEnc (listBitEnc (listBitEnc natEnc)) (fun st => st.2.2.2.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp rsStk (TM2Spec.snd _ _)) (TM2Spec.snd _ _)) (fun _ => rfl)

-- Top-of-stack extractors (using `tmListHeadD`/`tmListTail` with `ea [] = []`!)
private noncomputable def rsTopMeta : TM2Spec recLoopStEnc (listBitEnc natEnc) (fun st => st.2.2.1.headD []) :=
  tmSpecCongr (TM2Spec.comp rsMStk (tmListHeadD (listBitEnc natEnc) [] rfl)) (fun _ => rfl)
private noncomputable def rsRestM : TM2Spec recLoopStEnc (listBitEnc (listBitEnc natEnc)) (fun st => st.2.2.1.tail) :=
  tmSpecCongr (TM2Spec.comp rsMStk (tmListTail (listBitEnc natEnc) [] rfl)) (fun _ => rfl)
private noncomputable def rsTopT : TM2Spec recLoopStEnc flatSyndromeTapeEnc (fun st => st.2.2.2.1.headD []) :=
  tmSpecCongr (TM2Spec.comp rsTStk (tmListHeadD flatSyndromeTapeEnc [] rfl)) (fun _ => rfl)
private noncomputable def rsRestT : TM2Spec recLoopStEnc (listBitEnc flatSyndromeTapeEnc) (fun st => st.2.2.2.1.tail) :=
  tmSpecCongr (TM2Spec.comp rsTStk (tmListTail flatSyndromeTapeEnc [] rfl)) (fun _ => rfl)
private noncomputable def rsTopF : TM2Spec recLoopStEnc (listBitEnc natEnc) (fun st => st.2.2.2.2.headD []) :=
  tmSpecCongr (TM2Spec.comp rsFStk (tmListHeadD (listBitEnc natEnc) [] rfl)) (fun _ => rfl)
private noncomputable def rsRestF : TM2Spec recLoopStEnc (listBitEnc (listBitEnc natEnc)) (fun st => st.2.2.2.2.tail) :=
  tmSpecCongr (TM2Spec.comp rsFStk (tmListTail (listBitEnc natEnc) [] rfl)) (fun _ => rfl)

private noncomputable def rsMt1 := TM2Spec.comp rsTopMeta (tmListTail natEnc 0 rfl)
private noncomputable def rsMt2 := TM2Spec.comp rsMt1 (tmListTail natEnc 0 rfl)
private noncomputable def rsMt3 := TM2Spec.comp rsMt2 (tmListTail natEnc 0 rfl)
private noncomputable def rsMt4 := TM2Spec.comp rsMt3 (tmListTail natEnc 0 rfl)
private noncomputable def rsX : TM2Spec recLoopStEnc natEnc (fun st => metaX (st.2.2.1.headD [])) :=
  tmSpecCongr (TM2Spec.comp rsTopMeta (tmListHeadD natEnc 0 rfl)) (fun _ => rfl)
private noncomputable def rsL : TM2Spec recLoopStEnc natEnc (fun st => metaL (st.2.2.1.headD [])) :=
  tmSpecCongr (TM2Spec.comp rsMt1 (tmListHeadD natEnc 0 rfl)) (fun _ => rfl)
private noncomputable def rsM : TM2Spec recLoopStEnc natEnc (fun st => metaM (st.2.2.1.headD [])) :=
  tmSpecCongr (TM2Spec.comp rsMt2 (tmListHeadD natEnc 0 rfl)) (fun _ => rfl)
private noncomputable def rsA : TM2Spec recLoopStEnc natEnc (fun st => metaA (st.2.2.1.headD [])) :=
  tmSpecCongr (TM2Spec.comp rsMt3 (tmListHeadD natEnc 0 rfl)) (fun _ => rfl)
private noncomputable def rsCurA : TM2Spec recLoopStEnc natEnc (fun st => metaCurA (st.2.2.1.headD [])) :=
  tmSpecCongr (TM2Spec.comp rsMt4 (tmListHeadD natEnc 0 rfl)) (fun _ => rfl)

-- Helper: updated metadata `[X, L, M, A, curA + 2]`
private noncomputable def rsNextMeta :
    TM2Spec recLoopStEnc (listBitEnc natEnc)
      (fun st =>
        let m := st.2.2.1.headD []
        [metaX m, metaL m, metaM m, metaA m, metaCurA m + 2]) :=
  let mCur2 := TM2Spec.comp (TM2Spec.pair rsCurA (TM2Spec.const recLoopStEnc natEnc 2)) tmNatAdd
  let m5 := TM2Spec.comp (TM2Spec.pair mCur2 (tmListNil recLoopStEnc natEnc)) (tmListCons natEnc)
  let m4 := TM2Spec.comp (TM2Spec.pair rsA m5) (tmListCons natEnc)
  let m3 := TM2Spec.comp (TM2Spec.pair rsM m4) (tmListCons natEnc)
  let m2 := TM2Spec.comp (TM2Spec.pair rsL m3) (tmListCons natEnc)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair rsX m2) (tmListCons natEnc)) (fun _ => rfl)

private noncomputable def tmRecBranchCallFr (M : MulSpec) :
    TM2Spec recLoopStEnc recFrameOutEnc (fun st => recEvalLargeFn (st.1.2, st.2.1.1.2)) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair rsCtx rsCallArg) (tmRecEvalLarge M)) (fun _ => rfl)

private noncomputable def tmRecBranchCallStk (M : MulSpec) :
    TM2Spec recLoopStEnc recStkEnc
      (fun st =>
        let fr := recEvalLargeFn (st.1.2, st.2.1.1.2)
        (fr.1 :: st.2.2.1, (fr.2.1 :: st.2.2.2.1, fr.2.2 :: st.2.2.2.2))) :=
  let mFrM := TM2Spec.comp (tmRecBranchCallFr M) (TM2Spec.fst _ _)
  let mFrTF := TM2Spec.comp (tmRecBranchCallFr M) (TM2Spec.snd _ _)
  let mFrT := TM2Spec.comp mFrTF (TM2Spec.fst _ _)
  let mFrF := TM2Spec.comp mFrTF (TM2Spec.snd _ _)
  let mM' := TM2Spec.comp (TM2Spec.pair mFrM rsMStk) (tmListCons (listBitEnc natEnc))
  let mT' := TM2Spec.comp (TM2Spec.pair mFrT rsTStk) (tmListCons flatSyndromeTapeEnc)
  let mF' := TM2Spec.comp (TM2Spec.pair mFrF rsFStk) (tmListCons (listBitEnc natEnc))
  tmSpecCongr (TM2Spec.pair mM' (TM2Spec.pair mT' mF')) (fun _ => rfl)

-- Mode 0 branch machine (`CALL`)
private noncomputable def tmRecBranchCall (M : MulSpec) :
    TM2Spec recLoopStEnc (sumBitEnc recLoopStEnc natListEnc)
      (fun st =>
        let fr := recEvalLargeFn (st.1.2, st.2.1.1.2)
        .inl ((st.1.1 - 1, st.1.2), (recModeStep, (fr.1 :: st.2.2.1, (fr.2.1 :: st.2.2.2.1, fr.2.2 :: st.2.2.2.2))))) :=
  let mNext := TM2Spec.pair (TM2Spec.pair rsFuel' rsCtx)
    (TM2Spec.pair (TM2Spec.const recLoopStEnc recModeEnc recModeStep) (tmRecBranchCallStk M))
  tmSpecCongr (TM2Spec.comp mNext (tmInl recLoopStEnc natListEnc)) (fun _ => rfl)

-- Mode 1a (`A ≤ curA`: decode & pop/halt)
private noncomputable def tmRecBranchDecode (M : MulSpec) :
    TM2Spec recLoopStEnc (sumBitEnc recLoopStEnc natListEnc)
      (fun st =>
        let m := st.2.2.1.headD []
        let gs := recDecodeFrameFn (st.1.2, ((metaX m, metaL m), (st.2.2.2.1.headD [], st.2.2.2.2.headD [])))
        if st.2.2.1.tail.isEmpty then .inr gs
        else .inl ((st.1.1 - 1, st.1.2), (recModeRet gs, (st.2.2.1.tail, (st.2.2.2.1.tail, st.2.2.2.2.tail))))) :=
  let mGs := TM2Spec.comp (TM2Spec.pair rsCtx (TM2Spec.pair (TM2Spec.pair rsX rsL) (TM2Spec.pair rsTopT rsTopF)))
    (tmRecDecodeFrame M)
  let mIsEmpty := TM2Spec.comp rsRestM (tmListIsNil (listBitEnc natEnc))
  let mHalt := TM2Spec.comp mGs (tmInr recLoopStEnc natListEnc)
  let mRetMode := TM2Spec.pair (TM2Spec.const recLoopStEnc (pairBitEnc natEnc (pairBitEnc nat2Enc natEnc)) (2, ((0, 0), 0))) mGs
  let mRestStk := TM2Spec.pair rsRestM (TM2Spec.pair rsRestT rsRestF)
  let mCont := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair rsFuel' rsCtx) (TM2Spec.pair mRetMode mRestStk))
    (tmInl recLoopStEnc natListEnc)
  tmSpecCongr (TM2Spec.cond mIsEmpty mHalt mCont) (fun _ => rfl)

-- Mode 1b (`curA < A`: child interval check -> base-tape XOR or recursive CALL)
private noncomputable def tmRecBranchChild (M : MulSpec) :
    TM2Spec recLoopStEnc (sumBitEnc recLoopStEnc natListEnc)
      (fun st =>
        let p := st.1.2.1.1; let m := st.2.2.1.headD []
        let X := metaX m; let L := metaL m; let M_val := metaM m; let A := metaA m; let curA := metaCurA m
        let U := 2 * (p.B2 * p.W3)
        let ch := thm1ChildInterval U X L curA
        if decide (ch.1 + ch.2 ≤ 2 * p.L0) then
          let T' := recExtractXorFn ((p, ((X, L), curA)), (st.2.2.2.1.headD [], st.1.2.2.2))
          .inl ((st.1.1 - 1, st.1.2), (recModeStep, ([X, L, M_val, A, curA + 2] :: st.2.2.1.tail,
            (T' :: st.2.2.2.1.tail, st.2.2.2.2.headD [] :: st.2.2.2.2.tail))))
        else
          .inl ((st.1.1 - 1, st.1.2), (recModeCall ch.1 ch.2 (M_val * curA), st.2.2))) :=
  let mBW := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp rsP tmSpB2) (TM2Spec.comp rsP tmSpW3)) (tmNatMul M)
  let mU := TM2Spec.comp (TM2Spec.pair mBW mBW) tmNatAdd
  let mCh := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mU rsCurA) (TM2Spec.pair rsX rsL)) (tmThm1ChildInterval M)
  let mChSum := TM2Spec.comp mCh tmNatAdd
  let mL0 := TM2Spec.comp rsP tmSpL0
  let m2L0 := TM2Spec.comp (TM2Spec.pair mL0 mL0) tmNatAdd
  let mUseBase := TM2Spec.comp (TM2Spec.pair mChSum m2L0) tmNatLe
  -- Base-tape branch
  let mT' := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair rsP (TM2Spec.pair (TM2Spec.pair rsX rsL) rsCurA))
    (TM2Spec.pair rsTopT rsPbase)) (tmRecExtractXor M)
  let mStkB := TM2Spec.pair (TM2Spec.comp (TM2Spec.pair rsNextMeta rsRestM) (tmListCons (listBitEnc natEnc)))
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mT' rsRestT) (tmListCons flatSyndromeTapeEnc))
      (TM2Spec.comp (TM2Spec.pair rsTopF rsRestF) (tmListCons (listBitEnc natEnc))))
  let mBase := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair rsFuel' rsCtx)
    (TM2Spec.pair (TM2Spec.const recLoopStEnc recModeEnc recModeStep) mStkB)) (tmInl recLoopStEnc natListEnc)
  -- Recursive-push branch
  let mMCur := TM2Spec.comp (TM2Spec.pair rsM rsCurA) (tmNatMul M)
  let mCallMode := TM2Spec.pair (TM2Spec.pair (TM2Spec.const recLoopStEnc natEnc 0) (TM2Spec.pair mCh mMCur))
    (tmListNil recLoopStEnc natEnc)
  let mPush := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair rsFuel' rsCtx) (TM2Spec.pair mCallMode rsStk))
    (tmInl recLoopStEnc natListEnc)
  tmSpecCongr (TM2Spec.cond mUseBase mBase mPush) (fun st => by
    dsimp only
    have hU : st.1.2.1.1.B2 * st.1.2.1.1.W3 + st.1.2.1.1.B2 * st.1.2.1.1.W3 = 2 * (st.1.2.1.1.B2 * st.1.2.1.1.W3) := by ring
    have h2 : st.1.2.1.1.L0 + st.1.2.1.1.L0 = 2 * st.1.2.1.1.L0 := by ring
    rw [hU, h2]; rfl)

-- Mode 2 branch machine (`RET childGaps`)
private noncomputable def tmRecBranchRet (M : MulSpec) :
    TM2Spec recLoopStEnc (sumBitEnc recLoopStEnc natListEnc)
      (fun st =>
        if st.2.2.1.isEmpty then .inr []
        else
          let m := st.2.2.1.headD []
          let X := metaX m; let L := metaL m; let M_val := metaM m; let A := metaA m; let curA := metaCurA m
          let T' := recExtractXorFn ((st.1.2.1.1, ((X, L), curA)), (st.2.2.2.1.headD [], st.2.1.2))
          .inl ((st.1.1 - 1, st.1.2), (recModeStep, ([X, L, M_val, A, curA + 2] :: st.2.2.1.tail,
            (T' :: st.2.2.2.1.tail, st.2.2.2.2.headD [] :: st.2.2.2.2.tail))))) :=
  let mEmpty := TM2Spec.comp rsMStk (tmListIsNil (listBitEnc natEnc))
  let mNilOut := TM2Spec.comp (tmListNil recLoopStEnc natEnc) (tmInr recLoopStEnc natListEnc)
  let mT' := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair rsP (TM2Spec.pair (TM2Spec.pair rsX rsL) rsCurA))
    (TM2Spec.pair rsTopT rsRetGs)) (tmRecExtractXor M)
  let mStkR := TM2Spec.pair (TM2Spec.comp (TM2Spec.pair rsNextMeta rsRestM) (tmListCons (listBitEnc natEnc)))
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mT' rsRestT) (tmListCons flatSyndromeTapeEnc))
      (TM2Spec.comp (TM2Spec.pair rsTopF rsRestF) (tmListCons (listBitEnc natEnc))))
  let mDo := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair rsFuel' rsCtx)
    (TM2Spec.pair (TM2Spec.const recLoopStEnc recModeEnc recModeStep) mStkR)) (tmInl recLoopStEnc natListEnc)
  tmSpecCongr (TM2Spec.cond mEmpty mNilOut mDo) (fun _ => rfl)

/-- Deterministic `FinTM2` single-step transition machine for the 3-mode explicit stack loop. -/
noncomputable def tmRecStep (M : MulSpec) :
    TM2Spec recLoopStEnc (sumBitEnc recLoopStEnc natListEnc) recStepFn :=
  let mFuel0 := TM2Spec.comp (TM2Spec.pair rsFuel (TM2Spec.const recLoopStEnc natEnc 0)) tmNatEq
  let mNilOut := TM2Spec.comp (tmListNil recLoopStEnc natEnc) (tmInr recLoopStEnc natListEnc)
  let mTag0 := TM2Spec.comp (TM2Spec.pair rsTag (TM2Spec.const recLoopStEnc natEnc 0)) tmNatEq
  let mTag1 := TM2Spec.comp (TM2Spec.pair rsTag (TM2Spec.const recLoopStEnc natEnc 1)) tmNatEq
  let mStkEmpty := TM2Spec.comp rsMStk (tmListIsNil (listBitEnc natEnc))
  let mALeCur := TM2Spec.comp (TM2Spec.pair rsA rsCurA) tmNatLe
  let mStep1 := TM2Spec.cond mStkEmpty mNilOut (TM2Spec.cond mALeCur (tmRecBranchDecode M) (tmRecBranchChild M))
  tmSpecCongr (TM2Spec.cond mFuel0 mNilOut (TM2Spec.cond mTag0 (tmRecBranchCall M) (TM2Spec.cond mTag1 mStep1 (tmRecBranchRet M))))
    (fun _ => rfl)


private structure RsProjBounds (st : RecLoopSt) (K0 Len : ℕ) : Prop where
  hIn : (recLoopStEnc st).length ≤ Len
  h1L : 1 ≤ Len
  hK0_ge : 10 ≤ K0
  hL_K0 : Len ≤ K0 * Len
  hFuelL : (natEnc st.1.1).length ≤ Len
  hFuel'L : (natEnc (st.1.1 - 1)).length ≤ Len
  hCtxL : (recCtxEnc st.1.2).length ≤ Len
  hPL : (paramsEnc st.1.2.1.1).length ≤ Len
  hPbL : (listBitEnc natEnc st.1.2.2.2).length ≤ Len
  hTagL : (natEnc st.2.1.1.1).length ≤ Len
  hCallL : (pairBitEnc nat2Enc natEnc st.2.1.1.2).length ≤ Len
  hRetL : (listBitEnc natEnc st.2.1.2).length ≤ Len
  hStkL : (recStkEnc st.2.2).length ≤ Len
  hMStkL : (listBitEnc (listBitEnc natEnc) st.2.2.1).length ≤ Len
  hTStkL : (listBitEnc flatSyndromeTapeEnc st.2.2.2.1).length ≤ Len
  hFStkL : (listBitEnc (listBitEnc natEnc) st.2.2.2.2).length ≤ Len
  hTopML : (listBitEnc natEnc (st.2.2.1.headD [])).length ≤ Len
  hRestML : (listBitEnc (listBitEnc natEnc) st.2.2.1.tail).length ≤ Len
  hTopTL : (flatSyndromeTapeEnc (st.2.2.2.1.headD [])).length ≤ Len
  hRestTL : (listBitEnc flatSyndromeTapeEnc st.2.2.2.1.tail).length ≤ Len
  hTopFL : (listBitEnc natEnc (st.2.2.2.2.headD [])).length ≤ Len
  hRestFL : (listBitEnc (listBitEnc natEnc) st.2.2.2.2.tail).length ≤ Len
  hXL : (natEnc (metaX (st.2.2.1.headD []))).length ≤ Len
  hLL : (natEnc (metaL (st.2.2.1.headD []))).length ≤ Len
  hML : (natEnc (metaM (st.2.2.1.headD []))).length ≤ Len
  hAL : (natEnc (metaA (st.2.2.1.headD []))).length ≤ Len
  hCurAL : (natEnc (metaCurA (st.2.2.1.headD []))).length ≤ Len
  hNextMetaL : (listBitEnc natEnc [metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD []),
    metaM (st.2.2.1.headD []), metaA (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []) + 2]).length ≤ 16 * Len + 30
  hFuel : rsFuel.timeOf st ≤ 200 * Len ∧ rsFuel.spaceOf st ≤ 200 * Len
  hFuel' : rsFuel'.timeOf st ≤ 5000 * Len ∧ rsFuel'.spaceOf st ≤ 5000 * Len
  hCtx : rsCtx.timeOf st ≤ 200 * Len ∧ rsCtx.spaceOf st ≤ 200 * Len
  hP : rsP.timeOf st ≤ 2000 * Len ∧ rsP.spaceOf st ≤ 2000 * Len
  hPb : rsPbase.timeOf st ≤ 2000 * Len ∧ rsPbase.spaceOf st ≤ 2000 * Len
  hTag : rsTag.timeOf st ≤ 2000 * Len ∧ rsTag.spaceOf st ≤ 2000 * Len
  hCall : rsCallArg.timeOf st ≤ 2000 * Len ∧ rsCallArg.spaceOf st ≤ 2000 * Len
  hRet : rsRetGs.timeOf st ≤ 1000 * Len ∧ rsRetGs.spaceOf st ≤ 1000 * Len
  hStk : rsStk.timeOf st ≤ 200 * Len ∧ rsStk.spaceOf st ≤ 200 * Len
  hMStk : rsMStk.timeOf st ≤ 1000 * Len ∧ rsMStk.spaceOf st ≤ 1000 * Len
  hTStk : rsTStk.timeOf st ≤ 2000 * Len ∧ rsTStk.spaceOf st ≤ 2000 * Len
  hFStk : rsFStk.timeOf st ≤ 2000 * Len ∧ rsFStk.spaceOf st ≤ 2000 * Len
  hTopM : rsTopMeta.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsTopMeta.spaceOf st ≤ 10 ^ 4 * (K0 * Len)
  hRestM : rsRestM.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsRestM.spaceOf st ≤ 10 ^ 4 * (K0 * Len)
  hTopT : rsTopT.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsTopT.spaceOf st ≤ 10 ^ 4 * (K0 * Len)
  hRestT : rsRestT.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsRestT.spaceOf st ≤ 10 ^ 4 * (K0 * Len)
  hTopF : rsTopF.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsTopF.spaceOf st ≤ 10 ^ 4 * (K0 * Len)
  hRestF : rsRestF.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsRestF.spaceOf st ≤ 10 ^ 4 * (K0 * Len)
  hX : rsX.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsX.spaceOf st ≤ 10 ^ 6 * (K0 * Len)
  hL : rsL.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsL.spaceOf st ≤ 10 ^ 6 * (K0 * Len)
  hM : rsM.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsM.spaceOf st ≤ 10 ^ 6 * (K0 * Len)
  hA : rsA.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsA.spaceOf st ≤ 10 ^ 6 * (K0 * Len)
  hCurA : rsCurA.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsCurA.spaceOf st ≤ 10 ^ 6 * (K0 * Len)
  hNextMeta : rsNextMeta.timeOf st ≤ 10 ^ 12 * (K0 * Len) ∧ rsNextMeta.spaceOf st ≤ 10 ^ 12 * (K0 * Len)
  hB2 : (TM2Spec.comp rsP tmSpB2).timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧
        (TM2Spec.comp rsP tmSpB2).spaceOf st ≤ 10 ^ 4 * (K0 * Len) ∧
        (natEnc st.1.2.1.1.B2).length ≤ 2 * (K0 * Len)
  hW3 : (TM2Spec.comp rsP tmSpW3).timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧
        (TM2Spec.comp rsP tmSpW3).spaceOf st ≤ 10 ^ 4 * (K0 * Len) ∧
        (natEnc st.1.2.1.1.W3).length ≤ 2 * (K0 * Len)
  hL0 : (TM2Spec.comp rsP tmSpL0).timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧
        (TM2Spec.comp rsP tmSpL0).spaceOf st ≤ 10 ^ 4 * (K0 * Len) ∧
        (natEnc st.1.2.1.1.L0).length ≤ 2 * (K0 * Len)

private lemma listBitEnc_headD_tail_le {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) (xs : List α) :
    (ea (xs.headD d)).length ≤ (listBitEnc ea xs).length ∧
    (listBitEnc ea xs.tail).length ≤ (listBitEnc ea xs).length := by
  cases xs with
  | nil => simp [listBitEnc, hd]
  | cons x rest =>
    simp only [List.headD_cons, List.tail_cons, listBitEnc, List.length_append, doubleBits_length,
      List.length_cons, List.length_nil]
    omega

private lemma rsNextMeta_bounds {st : RecLoopSt} {K0 Len : ℕ}
    (hIn : (recLoopStEnc st).length ≤ Len) (h1L : 1 ≤ Len) (hL_K0 : Len ≤ K0 * Len)
    (hXL : (natEnc (metaX (st.2.2.1.headD []))).length ≤ Len)
    (hLL : (natEnc (metaL (st.2.2.1.headD []))).length ≤ Len)
    (hML : (natEnc (metaM (st.2.2.1.headD []))).length ≤ Len)
    (hAL : (natEnc (metaA (st.2.2.1.headD []))).length ≤ Len)
    (hCurAL : (natEnc (metaCurA (st.2.2.1.headD []))).length ≤ Len)
    (hX_ts : rsX.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsX.spaceOf st ≤ 10 ^ 6 * (K0 * Len))
    (hL_ts : rsL.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsL.spaceOf st ≤ 10 ^ 6 * (K0 * Len))
    (hM_ts : rsM.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsM.spaceOf st ≤ 10 ^ 6 * (K0 * Len))
    (hA_ts : rsA.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsA.spaceOf st ≤ 10 ^ 6 * (K0 * Len))
    (hCurA_ts : rsCurA.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsCurA.spaceOf st ≤ 10 ^ 6 * (K0 * Len)) :
    rsNextMeta.timeOf st ≤ 10 ^ 12 * (K0 * Len) ∧ rsNextMeta.spaceOf st ≤ 10 ^ 12 * (K0 * Len) := by
  have hCur2L : (natEnc (metaCurA (st.2.2.1.headD []) + 2)).length ≤ Len + 4 := by
    have h1 := natEnc_length_add_le (metaCurA (st.2.2.1.headD [])) 2; have h2 : (natEnc 2).length = 2 := rfl; omega
  have hNextMetaL : (listBitEnc natEnc [metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD []),
      metaM (st.2.2.1.headD []), metaA (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []) + 2]).length ≤ 16 * Len + 30 := by
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]; omega
  have hc2 := th2_const_ts recLoopStEnc natEnc 2 st hIn (show (natEnc 2).length ≤ 2 by decide)
  have hp0 := th2_pair_ts rsCurA _ st hCurA_ts.1 hCurA_ts.2 hc2.1 hc2.2 hIn hCurAL (show (natEnc 2).length ≤ 2 by decide)
  have hAdd := th2_comp_ts _ tmNatAdd st hp0.1 hp0.2.1
    (show tmNatAdd.timeOf _ ≤ 100 * Len by exact le_trans (tmNatAdd_timeOf_le _) (by dsimp only; have : (natEnc 2).length = 2 := rfl; omega))
    (show tmNatAdd.spaceOf _ ≤ 100 * Len by exact le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; have : (natEnc 2).length = 2 := rfl; omega))
    hIn hp0.2.2 hCur2L
  have hAddT : _ ≤ 10 ^ 7 * (K0 * Len) := le_trans hAdd.1 (by linarith only [hL_K0, h1L])
  have hAddS : _ ≤ 10 ^ 7 * (K0 * Len) := le_trans hAdd.2 (by linarith only [hL_K0, h1L])
  have hnil_ts : (tmListNil recLoopStEnc natEnc).timeOf st ≤ 2 * Len + 5 ∧ (tmListNil recLoopStEnc natEnc).spaceOf st ≤ Len + 1 :=
    ⟨le_trans (tmListNil_timeOf_le _ _ st) (by omega), le_trans (tmListNil_spaceOf_le _ _ st) (by omega)⟩
  have hL5L : (listBitEnc natEnc [metaCurA (st.2.2.1.headD []) + 2]).length ≤ 4 * Len + 12 := by
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]; omega
  have hL4L : (listBitEnc natEnc [metaA (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []) + 2]).length ≤ 8 * Len + 16 := by
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil] at hL5L ⊢; omega
  have hL3L : (listBitEnc natEnc [metaM (st.2.2.1.headD []), metaA (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []) + 2]).length ≤ 10 * Len + 20 := by
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil] at hL4L ⊢; omega
  have hL2L : (listBitEnc natEnc [metaL (st.2.2.1.headD []), metaM (st.2.2.1.headD []), metaA (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []) + 2]).length ≤ 12 * Len + 24 := by
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil] at hL3L ⊢; omega
  have hp5 := th2_pair_ts _ _ st hAddT hAddS hnil_ts.1 hnil_ts.2 hIn hCur2L (show (listBitEnc natEnc []).length ≤ 0 by simp [listBitEnc])
  have hc5_0 := th2_comp_ts _ (tmListCons natEnc) st hp5.1 hp5.2.1
    (show (tmListCons natEnc).timeOf (_, []) ≤ 100 * Len by exact le_trans (tmListCons_timeOf_le natEnc _) (by dsimp only; simp only [listBitEnc, List.length_nil]; omega))
    (show (tmListCons natEnc).spaceOf (_, []) ≤ 100 * Len by exact le_trans (tmListCons_spaceOf_le natEnc _) (by dsimp only; simp only [listBitEnc, List.length_nil]; omega))
    hIn hp5.2.2 hL5L
  have hc5T : _ ≤ 10 ^ 8 * (K0 * Len) := le_trans hc5_0.1 (by linarith only [hL_K0, h1L])
  have hc5S : _ ≤ 10 ^ 8 * (K0 * Len) := le_trans hc5_0.2 (by linarith only [hL_K0, h1L])
  have hp4 := th2_pair_ts rsA _ st hA_ts.1 hA_ts.2 hc5T hc5S hIn hAL hL5L
  have hc4_0 := th2_comp_ts _ (tmListCons natEnc) st hp4.1 hp4.2.1
    (show (tmListCons natEnc).timeOf _ ≤ 200 * Len by exact le_trans (tmListCons_timeOf_le natEnc _) (by dsimp only; omega))
    (show (tmListCons natEnc).spaceOf _ ≤ 200 * Len by exact le_trans (tmListCons_spaceOf_le natEnc _) (by dsimp only; omega))
    hIn hp4.2.2 hL4L
  have hc4T : _ ≤ 10 ^ 9 * (K0 * Len) := le_trans hc4_0.1 (by linarith only [hL_K0, h1L])
  have hc4S : _ ≤ 10 ^ 9 * (K0 * Len) := le_trans hc4_0.2 (by linarith only [hL_K0, h1L])
  have hp3 := th2_pair_ts rsM _ st hM_ts.1 hM_ts.2 hc4T hc4S hIn hML hL4L
  have hc3_0 := th2_comp_ts _ (tmListCons natEnc) st hp3.1 hp3.2.1
    (show (tmListCons natEnc).timeOf _ ≤ 200 * Len by exact le_trans (tmListCons_timeOf_le natEnc _) (by dsimp only; omega))
    (show (tmListCons natEnc).spaceOf _ ≤ 200 * Len by exact le_trans (tmListCons_spaceOf_le natEnc _) (by dsimp only; omega))
    hIn hp3.2.2 hL3L
  have hc3T : _ ≤ 10 ^ 10 * (K0 * Len) := le_trans hc3_0.1 (by linarith only [hL_K0, h1L])
  have hc3S : _ ≤ 10 ^ 10 * (K0 * Len) := le_trans hc3_0.2 (by linarith only [hL_K0, h1L])
  have hp2 := th2_pair_ts rsL _ st hL_ts.1 hL_ts.2 hc3T hc3S hIn hLL hL3L
  have hc2_0 := th2_comp_ts _ (tmListCons natEnc) st hp2.1 hp2.2.1
    (show (tmListCons natEnc).timeOf _ ≤ 200 * Len by exact le_trans (tmListCons_timeOf_le natEnc _) (by dsimp only; omega))
    (show (tmListCons natEnc).spaceOf _ ≤ 200 * Len by exact le_trans (tmListCons_spaceOf_le natEnc _) (by dsimp only; omega))
    hIn hp2.2.2 hL2L
  have hc2T : _ ≤ 10 ^ 11 * (K0 * Len) := le_trans hc2_0.1 (by linarith only [hL_K0, h1L])
  have hc2S : _ ≤ 10 ^ 11 * (K0 * Len) := le_trans hc2_0.2 (by linarith only [hL_K0, h1L])
  have hp1 := th2_pair_ts rsX _ st hX_ts.1 hX_ts.2 hc2T hc2S hIn hXL hL2L
  have hc1 := th2_comp_ts _ (tmListCons natEnc) st hp1.1 hp1.2.1
    (show (tmListCons natEnc).timeOf _ ≤ 200 * Len by exact le_trans (tmListCons_timeOf_le natEnc _) (by dsimp only; omega))
    (show (tmListCons natEnc).spaceOf _ ≤ 200 * Len by exact le_trans (tmListCons_spaceOf_le natEnc _) (by dsimp only; omega))
    hIn hp1.2.2 hNextMetaL
  dsimp only [rsNextMeta, tmSpecCongr]
  exact ⟨le_trans hc1.1 (by linarith only [hL_K0, h1L]), le_trans hc1.2 (by linarith only [hL_K0, h1L])⟩

private lemma rsProj_bounds_exists :
    ∃ K0 : ℕ, ∀ (st : RecLoopSt) (Len : ℕ),
      (recLoopStEnc st).length ≤ Len → 1 ≤ Len → RsProjBounds st K0 Len := by
  obtain ⟨Cb2, hCb2⟩ := re_isLinM_ts tmSpB2 isLinM_tmSpB2
  obtain ⟨Cw3, hCw3⟩ := re_isLinM_ts tmSpW3 isLinM_tmSpW3
  obtain ⟨Cl0, hCl0⟩ := re_isLinM_ts tmSpL0 isLinM_tmSpL0
  obtain ⟨Chm, hChm⟩ := re_isLin_ts _ (isLin_tmListHeadD (listBitEnc natEnc) [] rfl)
  obtain ⟨Ctm, hCtm⟩ := re_isLin_ts _ (isLin_tmListTail (listBitEnc natEnc) [] rfl)
  obtain ⟨Cht, hCht⟩ := re_isLin_ts _ (isLin_tmListHeadD flatSyndromeTapeEnc [] rfl)
  obtain ⟨Ctt, hCtt⟩ := re_isLin_ts _ (isLin_tmListTail flatSyndromeTapeEnc [] rfl)
  obtain ⟨Chn, hChn⟩ := re_isLin_ts _ (isLin_tmListHeadD natEnc 0 rfl)
  obtain ⟨Ctn, hCtn⟩ := re_isLin_ts _ (isLin_tmListTail natEnc 0 rfl)
  set K0 := Cb2 + Cw3 + Cl0 + Chm + Ctm + Cht + Ctt + Chn + Ctn + 10
  refine ⟨K0, fun st Len hIn h1L => ?_⟩
  set fuel := st.1.1; set ctx := st.1.2; set mode := st.2.1; set stk := st.2.2
  have hK0_ge : 10 ≤ K0 := by dsimp only [K0]; omega
  have hL_K0 : Len ≤ K0 * Len := Nat.le_mul_of_pos_left _ (by omega)
  have hFCL : (pairBitEnc natEnc recCtxEnc st.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ st) hIn
  have hMSL : (pairBitEnc recModeEnc recStkEnc st.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ st) hIn
  have hFuelL : (natEnc fuel).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ st.1) hFCL
  have hFuel'L : (natEnc (fuel - 1)).length ≤ Len := le_trans (natEnc_length_sub_le fuel 1) hFuelL
  have hCtxL : (recCtxEnc ctx).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ st.1) hFCL
  have hPHpL : (pairBitEnc paramsEnc (listBitEnc natEnc) ctx.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ ctx) hCtxL
  have hPiPbL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) ctx.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ ctx) hCtxL
  have hPL : (paramsEnc ctx.1.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ ctx.1) hPHpL
  have hPbL : (listBitEnc natEnc ctx.2.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ ctx.2) hPiPbL
  have hModeL : (recModeEnc mode).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ st.2) hMSL
  have hMode1L : (pairBitEnc natEnc (pairBitEnc nat2Enc natEnc) mode.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ mode) hModeL
  have hTagL : (natEnc mode.1.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ mode.1) hMode1L
  have hCallL : (pairBitEnc nat2Enc natEnc mode.1.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ mode.1) hMode1L
  have hRetL : (listBitEnc natEnc mode.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ mode) hModeL
  have hStkL : (recStkEnc stk).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ st.2) hMSL
  have hMStkL : (listBitEnc (listBitEnc natEnc) stk.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ stk) hStkL
  have hTFStkL : (pairBitEnc (listBitEnc flatSyndromeTapeEnc) (listBitEnc (listBitEnc natEnc)) stk.2).length ≤ Len :=
    le_trans (pairBitEnc_snd_le _ _ stk) hStkL
  have hTStkL : (listBitEnc flatSyndromeTapeEnc stk.2.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ stk.2) hTFStkL
  have hFStkL : (listBitEnc (listBitEnc natEnc) stk.2.2).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ stk.2) hTFStkL
  have hFC_ts := th2_fst_ts _ _ st hIn
  have hMS_ts := th2_snd_ts _ _ st hIn
  have hFuel_ts : rsFuel.timeOf st ≤ 200 * Len ∧ rsFuel.spaceOf st ≤ 200 * Len := by
    have h := th2_comp_ts rsFC (TM2Spec.fst _ _) st hFC_ts.1 hFC_ts.2 (th2_fst_ts _ _ st.1 hFCL).1 (th2_fst_ts _ _ st.1 hFCL).2 hIn hFCL hFuelL
    dsimp only [rsFuel, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hFuel'_ts : rsFuel'.timeOf st ≤ 5000 * Len ∧ rsFuel'.spaceOf st ≤ 5000 * Len := by
    have hc1 := th2_const_ts recLoopStEnc natEnc 1 st hIn (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
    have hp := th2_pair_ts rsFuel _ st hFuel_ts.1 hFuel_ts.2 hc1.1 hc1.2 hIn hFuelL (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
    have hSubT : tmNatSub.timeOf (fuel, 1) ≤ 100 * Len := by have := tmNatSub_timeOf_le (fuel, 1); dsimp only at this; rw [natEnc_length_one] at this; omega
    have hSubS : tmNatSub.spaceOf (fuel, 1) ≤ 100 * Len := by have := tmNatSub_spaceOf_le (fuel, 1); dsimp only at this; rw [natEnc_length_one] at this; omega
    have hs := th2_comp_ts _ tmNatSub st hp.1 hp.2.1 hSubT hSubS hIn hp.2.2 hFuel'L
    dsimp only [rsFuel', tmSpecCongr]; exact ⟨le_trans hs.1 (by omega), le_trans hs.2 (by omega)⟩
  have hCtx_ts : rsCtx.timeOf st ≤ 200 * Len ∧ rsCtx.spaceOf st ≤ 200 * Len := by
    have h := th2_comp_ts rsFC (TM2Spec.snd _ _) st hFC_ts.1 hFC_ts.2 (th2_snd_ts _ _ st.1 hFCL).1 (th2_snd_ts _ _ st.1 hFCL).2 hIn hFCL hCtxL
    dsimp only [rsCtx, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hP_ts : rsP.timeOf st ≤ 2000 * Len ∧ rsP.spaceOf st ≤ 2000 * Len := by
    have h1 := th2_comp_ts rsCtx (TM2Spec.fst _ _) st hCtx_ts.1 hCtx_ts.2 (th2_fst_ts _ _ ctx hCtxL).1 (th2_fst_ts _ _ ctx hCtxL).2 hIn hCtxL hPHpL
    have h2 := th2_comp_ts _ (TM2Spec.fst _ _) st h1.1 h1.2 (th2_fst_ts _ _ ctx.1 hPHpL).1 (th2_fst_ts _ _ ctx.1 hPHpL).2 hIn hPHpL hPL
    dsimp only [rsP, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hPb_ts : rsPbase.timeOf st ≤ 2000 * Len ∧ rsPbase.spaceOf st ≤ 2000 * Len := by
    have h1 := th2_comp_ts rsCtx (TM2Spec.snd _ _) st hCtx_ts.1 hCtx_ts.2 (th2_snd_ts _ _ ctx hCtxL).1 (th2_snd_ts _ _ ctx hCtxL).2 hIn hCtxL hPiPbL
    have h2 := th2_comp_ts _ (TM2Spec.snd _ _) st h1.1 h1.2 (th2_snd_ts _ _ ctx.2 hPiPbL).1 (th2_snd_ts _ _ ctx.2 hPiPbL).2 hIn hPiPbL hPbL
    dsimp only [rsPbase, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hMode_ts : rsMode.timeOf st ≤ 200 * Len ∧ rsMode.spaceOf st ≤ 200 * Len := by
    have h := th2_comp_ts rsMS (TM2Spec.fst _ _) st hMS_ts.1 hMS_ts.2 (th2_fst_ts _ _ st.2 hMSL).1 (th2_fst_ts _ _ st.2 hMSL).2 hIn hMSL hModeL
    dsimp only [rsMode, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hTag_ts : rsTag.timeOf st ≤ 2000 * Len ∧ rsTag.spaceOf st ≤ 2000 * Len := by
    have h1 := th2_comp_ts rsMode (TM2Spec.fst _ _) st hMode_ts.1 hMode_ts.2 (th2_fst_ts _ _ mode hModeL).1 (th2_fst_ts _ _ mode hModeL).2 hIn hModeL hMode1L
    have h2 := th2_comp_ts _ (TM2Spec.fst _ _) st h1.1 h1.2 (th2_fst_ts _ _ mode.1 hMode1L).1 (th2_fst_ts _ _ mode.1 hMode1L).2 hIn hMode1L hTagL
    dsimp only [rsTag, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hCall_ts : rsCallArg.timeOf st ≤ 2000 * Len ∧ rsCallArg.spaceOf st ≤ 2000 * Len := by
    have h1 := th2_comp_ts rsMode (TM2Spec.fst _ _) st hMode_ts.1 hMode_ts.2 (th2_fst_ts _ _ mode hModeL).1 (th2_fst_ts _ _ mode hModeL).2 hIn hModeL hMode1L
    have h2 := th2_comp_ts _ (TM2Spec.snd _ _) st h1.1 h1.2 (th2_snd_ts _ _ mode.1 hMode1L).1 (th2_snd_ts _ _ mode.1 hMode1L).2 hIn hMode1L hCallL
    dsimp only [rsCallArg, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hRet_ts : rsRetGs.timeOf st ≤ 1000 * Len ∧ rsRetGs.spaceOf st ≤ 1000 * Len := by
    have h := th2_comp_ts rsMode (TM2Spec.snd _ _) st hMode_ts.1 hMode_ts.2 (th2_snd_ts _ _ mode hModeL).1 (th2_snd_ts _ _ mode hModeL).2 hIn hModeL hRetL
    dsimp only [rsRetGs, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hStk_ts : rsStk.timeOf st ≤ 200 * Len ∧ rsStk.spaceOf st ≤ 200 * Len := by
    have h := th2_comp_ts rsMS (TM2Spec.snd _ _) st hMS_ts.1 hMS_ts.2 (th2_snd_ts _ _ st.2 hMSL).1 (th2_snd_ts _ _ st.2 hMSL).2 hIn hMSL hStkL
    dsimp only [rsStk, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hMStk_ts : rsMStk.timeOf st ≤ 1000 * Len ∧ rsMStk.spaceOf st ≤ 1000 * Len := by
    have h := th2_comp_ts rsStk (TM2Spec.fst _ _) st hStk_ts.1 hStk_ts.2 (th2_fst_ts _ _ stk hStkL).1 (th2_fst_ts _ _ stk hStkL).2 hIn hStkL hMStkL
    dsimp only [rsMStk, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hTStk_ts : rsTStk.timeOf st ≤ 2000 * Len ∧ rsTStk.spaceOf st ≤ 2000 * Len := by
    have h1 := th2_comp_ts rsStk (TM2Spec.snd _ _) st hStk_ts.1 hStk_ts.2 (th2_snd_ts _ _ stk hStkL).1 (th2_snd_ts _ _ stk hStkL).2 hIn hStkL hTFStkL
    have h2 := th2_comp_ts _ (TM2Spec.fst _ _) st h1.1 h1.2 (th2_fst_ts _ _ stk.2 hTFStkL).1 (th2_fst_ts _ _ stk.2 hTFStkL).2 hIn hTFStkL hTStkL
    dsimp only [rsTStk, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hFStk_ts : rsFStk.timeOf st ≤ 2000 * Len ∧ rsFStk.spaceOf st ≤ 2000 * Len := by
    have h1 := th2_comp_ts rsStk (TM2Spec.snd _ _) st hStk_ts.1 hStk_ts.2 (th2_snd_ts _ _ stk hStkL).1 (th2_snd_ts _ _ stk hStkL).2 hIn hStkL hTFStkL
    have h2 := th2_comp_ts _ (TM2Spec.snd _ _) st h1.1 h1.2 (th2_snd_ts _ _ stk.2 hTFStkL).1 (th2_snd_ts _ _ stk.2 hTFStkL).2 hIn hTFStkL hFStkL
    dsimp only [rsFStk, tmSpecCongr]; exact ⟨by omega, by omega⟩
  have hTopML : (listBitEnc natEnc (stk.1.headD [])).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ [] rfl stk.1).1 hMStkL
  have hRestML : (listBitEnc (listBitEnc natEnc) stk.1.tail).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ [] rfl stk.1).2 hMStkL
  have hTopTL : (flatSyndromeTapeEnc (stk.2.1.headD [])).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ [] rfl stk.2.1).1 hTStkL
  have hRestTL : (listBitEnc flatSyndromeTapeEnc stk.2.1.tail).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ [] rfl stk.2.1).2 hTStkL
  have hTopFL : (listBitEnc natEnc (stk.2.2.headD [])).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ [] rfl stk.2.2).1 hFStkL
  have hRestFL : (listBitEnc (listBitEnc natEnc) stk.2.2.tail).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ [] rfl stk.2.2).2 hFStkL
  set topM := stk.1.headD []
  have hMt1L : (listBitEnc natEnc topM.tail).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ 0 rfl topM).2 hTopML
  have hMt2L : (listBitEnc natEnc topM.tail.tail).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ 0 rfl topM.tail).2 hMt1L
  have hMt3L : (listBitEnc natEnc topM.tail.tail.tail).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ 0 rfl topM.tail.tail).2 hMt2L
  have hMt4L : (listBitEnc natEnc topM.tail.tail.tail.tail).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ 0 rfl topM.tail.tail.tail).2 hMt3L
  have hXL : (natEnc (metaX topM)).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ 0 rfl topM).1 hTopML
  have hLL : (natEnc (metaL topM)).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ 0 rfl topM.tail).1 hMt1L
  have hML : (natEnc (metaM topM)).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ 0 rfl topM.tail.tail).1 hMt2L
  have hAL : (natEnc (metaA topM)).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ 0 rfl topM.tail.tail.tail).1 hMt3L
  have hCurAL : (natEnc (metaCurA topM)).length ≤ Len := le_trans (listBitEnc_headD_tail_le _ 0 rfl topM.tail.tail.tail.tail).1 hMt4L
  have hLinComp : ∀ {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : RecLoopSt → α} {g : α → β}
      (m1 : TM2Spec recLoopStEnc ea f) (m2 : TM2Spec ea eb g) (Cf : ℕ),
      Cf ≤ K0 → m1.timeOf st ≤ 2000 * Len → m1.spaceOf st ≤ 2000 * Len → (ea (f st)).length ≤ Len →
      (m2.timeOf (f st) ≤ Cf * ((ea (f st)).length + 1) ∧ m2.spaceOf (f st) ≤ Cf * ((ea (f st)).length + 1) ∧
       (eb (g (f st))).length ≤ Cf * ((ea (f st)).length + 1)) →
      (TM2Spec.comp m1 m2).timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧
      (TM2Spec.comp m1 m2).spaceOf st ≤ 10 ^ 4 * (K0 * Len) ∧
      (eb (g (f st))).length ≤ 2 * (K0 * Len) := by
    intro α β ea eb f g m1 m2 Cf hCf ht1 hs1 hfa hm
    have h1 : Cf * ((ea (f st)).length + 1) ≤ 2 * (K0 * Len) := by
      have := Nat.mul_le_mul hCf (show (ea (f st)).length + 1 ≤ 2 * Len by omega)
      linarith only [this, show K0 * (2 * Len) = 2 * (K0 * Len) by ring]
    have hc := th2_comp_ts m1 m2 st ht1 hs1 (le_trans hm.1 h1) (le_trans hm.2.1 h1) hIn hfa (le_trans hm.2.2 h1)
    exact ⟨by linarith only [hc.1, hL_K0, h1L], by linarith only [hc.2, hL_K0, h1L], le_trans hm.2.2 h1⟩
  have hTopM_ts : rsTopMeta.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsTopMeta.spaceOf st ≤ 10 ^ 4 * (K0 * Len) := by
    have h := hLinComp rsMStk (tmListHeadD (listBitEnc natEnc) [] rfl) Chm (by dsimp only [K0]; omega)
      (by omega) (by omega) hMStkL (hChm stk.1)
    dsimp only [rsTopMeta, tmSpecCongr]; exact ⟨h.1, h.2.1⟩
  have hRestM_ts : rsRestM.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsRestM.spaceOf st ≤ 10 ^ 4 * (K0 * Len) := by
    have h := hLinComp rsMStk (tmListTail (listBitEnc natEnc) [] rfl) Ctm (by dsimp only [K0]; omega)
      (by omega) (by omega) hMStkL (hCtm stk.1)
    dsimp only [rsRestM, tmSpecCongr]; exact ⟨h.1, h.2.1⟩
  have hTopT_ts : rsTopT.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsTopT.spaceOf st ≤ 10 ^ 4 * (K0 * Len) := by
    have h := hLinComp rsTStk (tmListHeadD flatSyndromeTapeEnc [] rfl) Cht (by dsimp only [K0]; omega)
      hTStk_ts.1 hTStk_ts.2 hTStkL (hCht stk.2.1)
    dsimp only [rsTopT, tmSpecCongr]; exact ⟨h.1, h.2.1⟩
  have hRestT_ts : rsRestT.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsRestT.spaceOf st ≤ 10 ^ 4 * (K0 * Len) := by
    have h := hLinComp rsTStk (tmListTail flatSyndromeTapeEnc [] rfl) Ctt (by dsimp only [K0]; omega)
      hTStk_ts.1 hTStk_ts.2 hTStkL (hCtt stk.2.1)
    dsimp only [rsRestT, tmSpecCongr]; exact ⟨h.1, h.2.1⟩
  have hTopF_ts : rsTopF.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsTopF.spaceOf st ≤ 10 ^ 4 * (K0 * Len) := by
    have h := hLinComp rsFStk (tmListHeadD (listBitEnc natEnc) [] rfl) Chm (by dsimp only [K0]; omega)
      hFStk_ts.1 hFStk_ts.2 hFStkL (hChm stk.2.2)
    dsimp only [rsTopF, tmSpecCongr]; exact ⟨h.1, h.2.1⟩
  have hRestF_ts : rsRestF.timeOf st ≤ 10 ^ 4 * (K0 * Len) ∧ rsRestF.spaceOf st ≤ 10 ^ 4 * (K0 * Len) := by
    have h := hLinComp rsFStk (tmListTail (listBitEnc natEnc) [] rfl) Ctm (by dsimp only [K0]; omega)
      hFStk_ts.1 hFStk_ts.2 hFStkL (hCtm stk.2.2)
    dsimp only [rsRestF, tmSpecCongr]; exact ⟨h.1, h.2.1⟩
  have hApplyTail : ∀ {f : RecLoopSt → List ℕ} (m : TM2Spec recLoopStEnc (listBitEnc natEnc) f) (B : ℕ),
      (listBitEnc natEnc (f st)).length ≤ Len → m.timeOf st ≤ B * (K0 * Len) → m.spaceOf st ≤ B * (K0 * Len) →
      (TM2Spec.comp m (tmListTail natEnc 0 rfl)).timeOf st ≤ (2 * B + 40) * (K0 * Len) ∧
      (TM2Spec.comp m (tmListTail natEnc 0 rfl)).spaceOf st ≤ (B + 40) * (K0 * Len) := by
    intro f m B hfL hmt hms
    have hm := hCtn (f st)
    have h1 : Ctn * ((listBitEnc natEnc (f st)).length + 1) ≤ 2 * (K0 * Len) := by
      have := Nat.mul_le_mul (show Ctn ≤ K0 by dsimp only [K0]; omega) (show (listBitEnc natEnc (f st)).length + 1 ≤ 2 * Len by omega)
      linarith only [this, show K0 * (2 * Len) = 2 * (K0 * Len) by ring]
    have hc := th2_comp_ts m (tmListTail natEnc 0 rfl) st hmt hms (le_trans hm.1 h1) (le_trans hm.2.1 h1)
      hIn hfL (le_trans (listBitEnc_headD_tail_le _ 0 rfl (f st)).2 hfL)
    have hr1 : (2 * B + 40) * (K0 * Len) = 2 * (B * (K0 * Len)) + 40 * (K0 * Len) := by ring
    have hr2 : (B + 40) * (K0 * Len) = B * (K0 * Len) + 40 * (K0 * Len) := by ring
    exact ⟨le_trans hc.1 (by linarith only [hL_K0, h1L, hr1]), le_trans hc.2 (by linarith only [hL_K0, h1L, hr2])⟩
  have hApplyHead : ∀ {f : RecLoopSt → List ℕ} (m : TM2Spec recLoopStEnc (listBitEnc natEnc) f) (B : ℕ),
      (listBitEnc natEnc (f st)).length ≤ Len → m.timeOf st ≤ B * (K0 * Len) → m.spaceOf st ≤ B * (K0 * Len) →
      (TM2Spec.comp m (tmListHeadD natEnc 0 rfl)).timeOf st ≤ (2 * B + 40) * (K0 * Len) ∧
      (TM2Spec.comp m (tmListHeadD natEnc 0 rfl)).spaceOf st ≤ (B + 40) * (K0 * Len) := by
    intro f m B hfL hmt hms
    have hm := hChn (f st)
    have h1 : Chn * ((listBitEnc natEnc (f st)).length + 1) ≤ 2 * (K0 * Len) := by
      have := Nat.mul_le_mul (show Chn ≤ K0 by dsimp only [K0]; omega) (show (listBitEnc natEnc (f st)).length + 1 ≤ 2 * Len by omega)
      linarith only [this, show K0 * (2 * Len) = 2 * (K0 * Len) by ring]
    have hc := th2_comp_ts m (tmListHeadD natEnc 0 rfl) st hmt hms (le_trans hm.1 h1) (le_trans hm.2.1 h1)
      hIn hfL (le_trans (listBitEnc_headD_tail_le _ 0 rfl (f st)).1 hfL)
    have hr1 : (2 * B + 40) * (K0 * Len) = 2 * (B * (K0 * Len)) + 40 * (K0 * Len) := by ring
    have hr2 : (B + 40) * (K0 * Len) = B * (K0 * Len) + 40 * (K0 * Len) := by ring
    exact ⟨le_trans hc.1 (by linarith only [hL_K0, h1L, hr1]), le_trans hc.2 (by linarith only [hL_K0, h1L, hr2])⟩
  have hMt1_ts := hApplyTail rsTopMeta (10 ^ 4) hTopML hTopM_ts.1 hTopM_ts.2
  have hMt2_ts := hApplyTail rsMt1 (2 * 10 ^ 4 + 40) hMt1L hMt1_ts.1 (le_trans hMt1_ts.2 (by nlinarith only [hL_K0]))
  have hMt3_ts := hApplyTail rsMt2 (2 * (2 * 10 ^ 4 + 40) + 40) hMt2L hMt2_ts.1 (le_trans hMt2_ts.2 (by nlinarith only [hL_K0]))
  have hMt4_ts := hApplyTail rsMt3 (2 * (2 * (2 * 10 ^ 4 + 40) + 40) + 40) hMt3L hMt3_ts.1 (le_trans hMt3_ts.2 (by nlinarith only [hL_K0]))
  have hX_ts : rsX.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsX.spaceOf st ≤ 10 ^ 6 * (K0 * Len) := by
    have h := hApplyHead rsTopMeta (10 ^ 4) hTopML hTopM_ts.1 hTopM_ts.2
    dsimp only [rsX, tmSpecCongr]; exact ⟨by nlinarith only [h.1, hL_K0], by nlinarith only [h.2, hL_K0]⟩
  have hL_ts : rsL.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsL.spaceOf st ≤ 10 ^ 6 * (K0 * Len) := by
    have h := hApplyHead rsMt1 (2 * 10 ^ 4 + 40) hMt1L hMt1_ts.1 (le_trans hMt1_ts.2 (by nlinarith only [hL_K0]))
    dsimp only [rsL, tmSpecCongr]; exact ⟨by nlinarith only [h.1, hL_K0], by nlinarith only [h.2, hL_K0]⟩
  have hM_ts : rsM.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsM.spaceOf st ≤ 10 ^ 6 * (K0 * Len) := by
    have h := hApplyHead rsMt2 (2 * (2 * 10 ^ 4 + 40) + 40) hMt2L hMt2_ts.1 (le_trans hMt2_ts.2 (by nlinarith only [hL_K0]))
    dsimp only [rsM, tmSpecCongr]; exact ⟨by nlinarith only [h.1, hL_K0], by nlinarith only [h.2, hL_K0]⟩
  have hA_ts : rsA.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsA.spaceOf st ≤ 10 ^ 6 * (K0 * Len) := by
    have h := hApplyHead rsMt3 (2 * (2 * (2 * 10 ^ 4 + 40) + 40) + 40) hMt3L hMt3_ts.1 (le_trans hMt3_ts.2 (by nlinarith only [hL_K0]))
    dsimp only [rsA, tmSpecCongr]; exact ⟨by nlinarith only [h.1, hL_K0], by nlinarith only [h.2, hL_K0]⟩
  have hCurA_ts : rsCurA.timeOf st ≤ 10 ^ 6 * (K0 * Len) ∧ rsCurA.spaceOf st ≤ 10 ^ 6 * (K0 * Len) := by
    have h := hApplyHead rsMt4 (2 * (2 * (2 * (2 * 10 ^ 4 + 40) + 40) + 40) + 40) hMt4L hMt4_ts.1 (le_trans hMt4_ts.2 (by nlinarith only [hL_K0]))
    dsimp only [rsCurA, tmSpecCongr]; exact ⟨by nlinarith only [h.1, hL_K0], by nlinarith only [h.2, hL_K0]⟩
  have hCur2L : (natEnc (metaCurA topM + 2)).length ≤ Len + 4 := by
    have h1 := natEnc_length_add_le (metaCurA topM) 2; have h2 : (natEnc 2).length = 2 := rfl; omega
  have hNextMetaL : (listBitEnc natEnc [metaX topM, metaL topM, metaM topM, metaA topM, metaCurA topM + 2]).length ≤ 16 * Len + 30 := by
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]; omega
  have hNextMeta_ts := rsNextMeta_bounds hIn h1L hL_K0 hXL hLL hML hAL hCurAL hX_ts hL_ts hM_ts hA_ts hCurA_ts
  have hB2 := hLinComp rsP tmSpB2 Cb2 (by dsimp only [K0]; omega) hP_ts.1 hP_ts.2 hPL (hCb2 ctx.1.1)
  have hW3 := hLinComp rsP tmSpW3 Cw3 (by dsimp only [K0]; omega) hP_ts.1 hP_ts.2 hPL (hCw3 ctx.1.1)
  have hL0 := hLinComp rsP tmSpL0 Cl0 (by dsimp only [K0]; omega) hP_ts.1 hP_ts.2 hPL (hCl0 ctx.1.1)
  exact ⟨hIn, h1L, hK0_ge, hL_K0, hFuelL, hFuel'L, hCtxL, hPL, hPbL, hTagL, hCallL, hRetL,
    hStkL, hMStkL, hTStkL, hFStkL, hTopML, hRestML, hTopTL, hRestTL, hTopFL, hRestFL,
    hXL, hLL, hML, hAL, hCurAL, hNextMetaL, hFuel_ts, hFuel'_ts, hCtx_ts, hP_ts, hPb_ts,
    hTag_ts, hCall_ts, hRet_ts, hStk_ts, hMStk_ts, hTStk_ts, hFStk_ts,
    hTopM_ts, hRestM_ts, hTopT_ts, hRestT_ts, hTopF_ts, hRestF_ts,
    hX_ts, hL_ts, hM_ts, hA_ts, hCurA_ts, hNextMeta_ts, hB2, hW3, hL0⟩

attribute [irreducible] rsFC rsMS rsFuel rsFuel' rsCtx rsP rsPbase rsMode rsTag rsCallArg rsRetGs
  rsStk rsMStk rsTStk rsFStk rsTopMeta rsRestM rsTopT rsRestT rsTopF rsRestF rsX rsL rsM rsA rsCurA rsNextMeta

private lemma tmRecBranchCallFr_ts (M : MulSpec) {st : RecLoopSt} {K0 Len BT BS : ℕ}
    (P : RsProjBounds st K0 Len)
    (hLenT : Len ≤ BT) (hLenS : Len ≤ BS)
    (hFrL : (recFrameOutEnc (recEvalLargeFn (st.1.2, st.2.1.1.2))).length ≤ 6 * Len + 10)
    (hActT : (tmRecEvalLarge M).timeOf (st.1.2, st.2.1.1.2) ≤ BT)
    (hActS : (tmRecEvalLarge M).spaceOf (st.1.2, st.2.1.1.2) ≤ BS) :
    (tmRecBranchCallFr M).timeOf st ≤ 10 ^ 5 * BT ∧
    (tmRecBranchCallFr M).spaceOf st ≤ 10 ^ 5 * BS := by
  have hInFr := th2_pair_ts rsCtx rsCallArg st P.hCtx.1 P.hCtx.2 P.hCall.1 P.hCall.2 P.hIn P.hCtxL P.hCallL
  have hFr0 := th2_comp_ts (TM2Spec.pair rsCtx rsCallArg) (tmRecEvalLarge M) st hInFr.1 hInFr.2.1 hActT hActS P.hIn hInFr.2.2 hFrL
  dsimp only [tmRecBranchCallFr, tmSpecCongr]
  exact ⟨le_trans hFr0.1 (by linarith only [hLenT, P.h1L]), le_trans hFr0.2 (by linarith only [hLenS, P.h1L])⟩

attribute [irreducible] tmRecBranchCallFr

private lemma pairBitEnc_fst_mk_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (a : α) (b : β) :
    (ea a).length ≤ (pairBitEnc ea eb (a, b)).length := pairBitEnc_fst_le ea eb (a, b)

private lemma pairBitEnc_snd_mk_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (a : α) (b : β) :
    (eb b).length ≤ (pairBitEnc ea eb (a, b)).length := pairBitEnc_snd_le ea eb (a, b)

private lemma listBitEnc_cons_head_le {α : Type} (ea : α → List Bool) (x : α) (rest : List α) :
    (ea x).length ≤ (listBitEnc ea (x :: rest)).length := by
  rw [listBitEnc]; simp only [List.length_append, doubleBits_length, List.length_cons, List.length_nil]; omega

private lemma tmRecBranchCallStk_ts (M : MulSpec) {st : RecLoopSt} {K0 Len BT BS : ℕ}
    (P : RsProjBounds st K0 Len)
    (hLenT : Len ≤ BT) (hLenS : Len ≤ BS)
    (hStk'L : (recStkEnc ((recEvalLargeFn (st.1.2, st.2.1.1.2)).1 :: st.2.2.1,
      ((recEvalLargeFn (st.1.2, st.2.1.1.2)).2.1 :: st.2.2.2.1,
       (recEvalLargeFn (st.1.2, st.2.1.1.2)).2.2 :: st.2.2.2.2))).length ≤ Len)
    (hActT : (tmRecEvalLarge M).timeOf (st.1.2, st.2.1.1.2) ≤ BT)
    (hActS : (tmRecEvalLarge M).spaceOf (st.1.2, st.2.1.1.2) ≤ BS) :
    (tmRecBranchCallStk M).timeOf st ≤ 10 ^ 10 * BT ∧
    (tmRecBranchCallStk M).spaceOf st ≤ 10 ^ 10 * BS := by
  set fr := recEvalLargeFn (st.1.2, st.2.1.1.2)
  have hM'L : (listBitEnc (listBitEnc natEnc) (fr.1 :: st.2.2.1)).length ≤ Len := le_trans (pairBitEnc_fst_mk_le _ _ _ _) hStk'L
  have hTF'L : (pairBitEnc (listBitEnc flatSyndromeTapeEnc) (listBitEnc (listBitEnc natEnc))
      (fr.2.1 :: st.2.2.2.1, fr.2.2 :: st.2.2.2.2)).length ≤ Len := le_trans (pairBitEnc_snd_mk_le _ _ _ _) hStk'L
  have hT'L : (listBitEnc flatSyndromeTapeEnc (fr.2.1 :: st.2.2.2.1)).length ≤ Len := le_trans (pairBitEnc_fst_mk_le _ _ _ _) hTF'L
  have hF'L : (listBitEnc (listBitEnc natEnc) (fr.2.2 :: st.2.2.2.2)).length ≤ Len := le_trans (pairBitEnc_snd_mk_le _ _ _ _) hTF'L
  have hFrML : (listBitEnc natEnc fr.1).length ≤ Len := le_trans (listBitEnc_cons_head_le _ _ _) hM'L
  have hFrTL : (flatSyndromeTapeEnc fr.2.1).length ≤ Len := le_trans (listBitEnc_cons_head_le _ _ _) hT'L
  have hFrFL : (listBitEnc natEnc fr.2.2).length ≤ Len := le_trans (listBitEnc_cons_head_le _ _ _) hF'L
  have hFrTFL : (pairBitEnc flatSyndromeTapeEnc (listBitEnc natEnc) fr.2).length ≤ 3 * Len + 4 := by
    rw [pairBitEnc_length]; linarith only [hFrTL, hFrFL, P.h1L]
  have hFrL : (recFrameOutEnc fr).length ≤ 6 * Len + 10 := by
    rw [recFrameOutEnc, pairBitEnc_length]; linarith only [hFrML, hFrTFL, P.h1L]
  have hFr := tmRecBranchCallFr_ts M P hLenT hLenS hFrL hActT hActS
  let mFrM := TM2Spec.comp (tmRecBranchCallFr M) (TM2Spec.fst _ _)
  let mFrTF := TM2Spec.comp (tmRecBranchCallFr M) (TM2Spec.snd _ _)
  let mFrT := TM2Spec.comp mFrTF (TM2Spec.fst _ _)
  let mFrF := TM2Spec.comp mFrTF (TM2Spec.snd _ _)
  let mM' := TM2Spec.comp (TM2Spec.pair mFrM rsMStk) (tmListCons (listBitEnc natEnc))
  let mT' := TM2Spec.comp (TM2Spec.pair mFrT rsTStk) (tmListCons flatSyndromeTapeEnc)
  let mF' := TM2Spec.comp (TM2Spec.pair mFrF rsFStk) (tmListCons (listBitEnc natEnc))
  have hFrM0 := th2_comp_ts (tmRecBranchCallFr M) (TM2Spec.fst _ _) st hFr.1 hFr.2 (th2_fst_ts _ _ fr hFrL).1 (th2_fst_ts _ _ fr hFrL).2 P.hIn hFrL hFrML
  have hFrMT : mFrM.timeOf st ≤ 10 ^ 6 * BT := le_trans hFrM0.1 (by linarith only [hLenT, P.h1L])
  have hFrMS : mFrM.spaceOf st ≤ 10 ^ 6 * BS := le_trans hFrM0.2 (by linarith only [hLenS, P.h1L])
  have hFrTF0 := th2_comp_ts (tmRecBranchCallFr M) (TM2Spec.snd _ _) st hFr.1 hFr.2 (th2_snd_ts _ _ fr hFrL).1 (th2_snd_ts _ _ fr hFrL).2 P.hIn hFrL hFrTFL
  have hFrTFT : mFrTF.timeOf st ≤ 10 ^ 6 * BT := le_trans hFrTF0.1 (by linarith only [hLenT, P.h1L])
  have hFrTFS : mFrTF.spaceOf st ≤ 10 ^ 6 * BS := le_trans hFrTF0.2 (by linarith only [hLenS, P.h1L])
  have hFrT0 := th2_comp_ts mFrTF (TM2Spec.fst _ _) st hFrTFT hFrTFS (th2_fst_ts _ _ fr.2 hFrTFL).1 (th2_fst_ts _ _ fr.2 hFrTFL).2 P.hIn hFrTFL hFrTL
  have hFrTT : mFrT.timeOf st ≤ 10 ^ 7 * BT := le_trans hFrT0.1 (by linarith only [hLenT, P.h1L])
  have hFrTS : mFrT.spaceOf st ≤ 10 ^ 7 * BS := le_trans hFrT0.2 (by linarith only [hLenS, P.h1L])
  have hFrF0 := th2_comp_ts mFrTF (TM2Spec.snd _ _) st hFrTFT hFrTFS (th2_snd_ts _ _ fr.2 hFrTFL).1 (th2_snd_ts _ _ fr.2 hFrTFL).2 P.hIn hFrTFL hFrFL
  have hFrFT : mFrF.timeOf st ≤ 10 ^ 7 * BT := le_trans hFrF0.1 (by linarith only [hLenT, P.h1L])
  have hFrFS : mFrF.spaceOf st ≤ 10 ^ 7 * BS := le_trans hFrF0.2 (by linarith only [hLenS, P.h1L])
  have hpM := th2_pair_ts mFrM rsMStk st hFrMT hFrMS P.hMStk.1 P.hMStk.2 P.hIn hFrML P.hMStkL
  have hcM0 := th2_comp_ts (TM2Spec.pair mFrM rsMStk) (tmListCons (listBitEnc natEnc)) st hpM.1 hpM.2.1
    (show (tmListCons (listBitEnc natEnc)).timeOf (fr.1, st.2.2.1) ≤ 100 * Len by exact le_trans (tmListCons_timeOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [hFrML, P.hMStkL, P.h1L]))
    (show (tmListCons (listBitEnc natEnc)).spaceOf (fr.1, st.2.2.1) ≤ 100 * Len by exact le_trans (tmListCons_spaceOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [hFrML, P.hMStkL, P.h1L]))
    P.hIn hpM.2.2 hM'L
  have hcMT : mM'.timeOf st ≤ 10 ^ 8 * BT := le_trans hcM0.1 (by linarith only [hLenT, P.h1L])
  have hcMS : mM'.spaceOf st ≤ 10 ^ 8 * BS := le_trans hcM0.2 (by linarith only [hLenS, P.h1L])
  have hpT := th2_pair_ts mFrT rsTStk st hFrTT hFrTS P.hTStk.1 P.hTStk.2 P.hIn hFrTL P.hTStkL
  have hcT0 := th2_comp_ts (TM2Spec.pair mFrT rsTStk) (tmListCons flatSyndromeTapeEnc) st hpT.1 hpT.2.1
    (show (tmListCons flatSyndromeTapeEnc).timeOf (fr.2.1, st.2.2.2.1) ≤ 100 * Len by exact le_trans (tmListCons_timeOf_le flatSyndromeTapeEnc _) (by dsimp only; linarith only [hFrTL, P.hTStkL, P.h1L]))
    (show (tmListCons flatSyndromeTapeEnc).spaceOf (fr.2.1, st.2.2.2.1) ≤ 100 * Len by exact le_trans (tmListCons_spaceOf_le flatSyndromeTapeEnc _) (by dsimp only; linarith only [hFrTL, P.hTStkL, P.h1L]))
    P.hIn hpT.2.2 hT'L
  have hcTT : mT'.timeOf st ≤ 10 ^ 8 * BT := le_trans hcT0.1 (by linarith only [hLenT, P.h1L])
  have hcTS : mT'.spaceOf st ≤ 10 ^ 8 * BS := le_trans hcT0.2 (by linarith only [hLenS, P.h1L])
  have hpF := th2_pair_ts mFrF rsFStk st hFrFT hFrFS P.hFStk.1 P.hFStk.2 P.hIn hFrFL P.hFStkL
  have hcF0 := th2_comp_ts (TM2Spec.pair mFrF rsFStk) (tmListCons (listBitEnc natEnc)) st hpF.1 hpF.2.1
    (show (tmListCons (listBitEnc natEnc)).timeOf (fr.2.2, st.2.2.2.2) ≤ 100 * Len by exact le_trans (tmListCons_timeOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [hFrFL, P.hFStkL, P.h1L]))
    (show (tmListCons (listBitEnc natEnc)).spaceOf (fr.2.2, st.2.2.2.2) ≤ 100 * Len by exact le_trans (tmListCons_spaceOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [hFrFL, P.hFStkL, P.h1L]))
    P.hIn hpF.2.2 hF'L
  have hcFT : mF'.timeOf st ≤ 10 ^ 8 * BT := le_trans hcF0.1 (by linarith only [hLenT, P.h1L])
  have hcFS : mF'.spaceOf st ≤ 10 ^ 8 * BS := le_trans hcF0.2 (by linarith only [hLenS, P.h1L])
  have hpTF := th2_pair_ts mT' mF' st hcTT hcTS hcFT hcFS P.hIn hT'L hF'L
  have hpStk0 := th2_pair_ts mM' (TM2Spec.pair mT' mF') st hcMT hcMS hpTF.1 hpTF.2.1 P.hIn hM'L hpTF.2.2
  dsimp only [tmRecBranchCallStk, tmSpecCongr]
  exact ⟨le_trans hpStk0.1 (by linarith only [hLenT, P.h1L]),
         le_trans hpStk0.2.1 (by linarith only [hLenS, P.h1L])⟩

attribute [irreducible] tmRecBranchCallStk

private lemma tmRecBranchCall_ts (M : MulSpec) {st : RecLoopSt} {K0 Len BT BS : ℕ}
    (P : RsProjBounds st K0 Len)
    (hLenT : Len ≤ BT) (hLenS : Len ≤ BS)
    (hOut : (recLoopStEnc ((st.1.1 - 1, st.1.2), (recModeStep,
      let fr := recEvalLargeFn (st.1.2, st.2.1.1.2)
      (fr.1 :: st.2.2.1, (fr.2.1 :: st.2.2.2.1, fr.2.2 :: st.2.2.2.2))))).length ≤ Len)
    (hActT : (tmRecEvalLarge M).timeOf (st.1.2, st.2.1.1.2) ≤ BT)
    (hActS : (tmRecEvalLarge M).spaceOf (st.1.2, st.2.1.1.2) ≤ BS) :
    (tmRecBranchCall M).timeOf st ≤ 10 ^ 13 * (K0 * BT) ∧
    (tmRecBranchCall M).spaceOf st ≤ 10 ^ 13 * (K0 * BS) := by
  have hStk'L : (recStkEnc ((recEvalLargeFn (st.1.2, st.2.1.1.2)).1 :: st.2.2.1,
      ((recEvalLargeFn (st.1.2, st.2.1.1.2)).2.1 :: st.2.2.2.1,
       (recEvalLargeFn (st.1.2, st.2.1.1.2)).2.2 :: st.2.2.2.2))).length ≤ Len :=
    le_trans (pairBitEnc_snd_mk_le _ _ _ _) (le_trans (pairBitEnc_snd_mk_le _ _ _ _) hOut)
  have hK0BT : BT ≤ K0 * BT := Nat.le_mul_of_pos_left _ (by linarith only [P.hK0_ge])
  have hK0BS : BS ≤ K0 * BS := Nat.le_mul_of_pos_left _ (by linarith only [P.hK0_ge])
  have hStk := tmRecBranchCallStk_ts M P hLenT hLenS hStk'L hActT hActS
  have hpFC := th2_pair_ts rsFuel' rsCtx st P.hFuel'.1 P.hFuel'.2 P.hCtx.1 P.hCtx.2 P.hIn P.hFuel'L P.hCtxL
  have hModeSL : (recModeEnc recModeStep).length ≤ 30 := by decide
  have hcMode := th2_const_ts recLoopStEnc recModeEnc recModeStep st P.hIn hModeSL
  have hpMS0 := th2_pair_ts (TM2Spec.const recLoopStEnc recModeEnc recModeStep) (tmRecBranchCallStk M) st hcMode.1 hcMode.2 hStk.1 hStk.2 P.hIn hModeSL hStk'L
  have hpMST : _ ≤ 10 ^ 11 * BT := le_trans hpMS0.1 (by linarith only [hLenT, P.h1L])
  have hpMSS : _ ≤ 10 ^ 11 * BS := le_trans hpMS0.2.1 (by linarith only [hLenS, P.h1L])
  have hpNext := th2_pair_ts (TM2Spec.pair rsFuel' rsCtx) (TM2Spec.pair (TM2Spec.const recLoopStEnc recModeEnc recModeStep) (tmRecBranchCallStk M)) st hpFC.1 hpFC.2.1 hpMST hpMSS P.hIn hpFC.2.2 hpMS0.2.2
  have hAll := th2_comp_ts _ (tmInl recLoopStEnc natListEnc) st hpNext.1 hpNext.2.1
    (show (tmInl recLoopStEnc natListEnc).timeOf _ ≤ 10 * Len + 20 by exact le_trans (tmInl_timeOf_le recLoopStEnc natListEnc _) (by linarith only [hOut, P.h1L]))
    (show (tmInl recLoopStEnc natListEnc).spaceOf _ ≤ 10 * Len + 20 by exact le_trans (tmInl_spaceOf_le recLoopStEnc natListEnc _) (by linarith only [hOut, P.h1L]))
    P.hIn hOut (show (sumBitEnc recLoopStEnc natListEnc _).length ≤ Len + 1 by rw [sumBitEnc]; simp only [List.length_cons]; linarith only [hOut])
  dsimp only [tmRecBranchCall, tmSpecCongr]
  exact ⟨le_trans hAll.1 (by linarith only [hLenT, P.h1L, hK0BT]),
         le_trans hAll.2 (by linarith only [hLenS, P.h1L, hK0BS])⟩

private lemma tmRecBranchDecode_ts (M : MulSpec) {st : RecLoopSt} {K0 Len BT BS : ℕ}
    (P : RsProjBounds st K0 Len)
    (hLenT : Len ≤ BT) (hLenS : Len ≤ BS)
    (hGsL : (listBitEnc natEnc (recDecodeFrameFn (st.1.2, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])),
      (st.2.2.2.1.headD [], st.2.2.2.2.headD []))))).length ≤ Len)
    (hActT : (tmRecDecodeFrame M).timeOf (st.1.2, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])),
      (st.2.2.2.1.headD [], st.2.2.2.2.headD []))) ≤ BT)
    (hActS : (tmRecDecodeFrame M).spaceOf (st.1.2, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])),
      (st.2.2.2.1.headD [], st.2.2.2.2.headD []))) ≤ BS) :
    (tmRecBranchDecode M).timeOf st ≤ 10 ^ 13 * (K0 * BT) ∧
    (tmRecBranchDecode M).spaceOf st ≤ 10 ^ 13 * (K0 * BS) := by
  set gs := recDecodeFrameFn (st.1.2, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])),
    (st.2.2.2.1.headD [], st.2.2.2.2.headD [])))
  have hGsL' : (natListEnc gs).length ≤ Len := hGsL
  have hK0BT : BT ≤ K0 * BT := Nat.le_mul_of_pos_left _ (by have := P.hK0_ge; omega)
  have hK0BS : BS ≤ K0 * BS := Nat.le_mul_of_pos_left _ (by have := P.hK0_ge; omega)
  have hK0LT : K0 * Len ≤ K0 * BT := Nat.mul_le_mul_left K0 hLenT
  have hK0LS : K0 * Len ≤ K0 * BS := Nat.mul_le_mul_left K0 hLenS
  have hpXL := th2_pair_ts rsX rsL st P.hX.1 P.hX.2 P.hL.1 P.hL.2 P.hIn P.hXL P.hLL
  have hpTF := th2_pair_ts rsTopT rsTopF st P.hTopT.1 P.hTopT.2 P.hTopF.1 P.hTopF.2 P.hIn P.hTopTL P.hTopFL
  have hpArg := th2_pair_ts _ _ st hpXL.1 hpXL.2.1 hpTF.1 hpTF.2.1 P.hIn hpXL.2.2 hpTF.2.2
  have hpIn := th2_pair_ts rsCtx _ st P.hCtx.1 P.hCtx.2 hpArg.1 hpArg.2.1 P.hIn P.hCtxL hpArg.2.2
  have hGs0 := th2_comp_ts _ (tmRecDecodeFrame M) st hpIn.1 hpIn.2.1 hActT hActS P.hIn hpIn.2.2 hGsL'
  have hGsT : _ ≤ 10 ^ 9 * (K0 * BT) := le_trans hGs0.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
  have hGsS : _ ≤ 10 ^ 9 * (K0 * BS) := le_trans hGs0.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
  have hIsE := th2_comp_ts rsRestM (tmListIsNil _) st P.hRestM.1 P.hRestM.2
    (show (tmListIsNil _).timeOf _ ≤ 10 * Len by exact le_trans (tmListIsNil_timeOf_le (listBitEnc natEnc) st.2.2.1.tail) (by have := P.hRestML; have := P.h1L; omega))
    (show (tmListIsNil _).spaceOf _ ≤ 10 * Len by exact le_trans (tmListIsNil_spaceOf_le (listBitEnc natEnc) st.2.2.1.tail) (by have := P.hRestML; have := P.h1L; omega))
    P.hIn P.hRestML (show (boolBitEnc _).length ≤ 1 by simp [boolBitEnc])
  have hHalt := th2_comp_ts _ (tmInr recLoopStEnc natListEnc) st hGsT hGsS
    (show (tmInr recLoopStEnc natListEnc).timeOf gs ≤ 10 * Len + 20 by exact le_trans (tmInr_timeOf_le recLoopStEnc natListEnc gs) (by omega))
    (show (tmInr recLoopStEnc natListEnc).spaceOf gs ≤ 10 * Len + 20 by exact le_trans (tmInr_spaceOf_le recLoopStEnc natListEnc gs) (by omega))
    P.hIn hGsL' (show (sumBitEnc recLoopStEnc natListEnc (.inr gs)).length ≤ Len + 1 by simp only [sumBitEnc, List.length_cons]; omega)
  have hRetTagL : (pairBitEnc natEnc (pairBitEnc nat2Enc natEnc) (2, ((0, 0), 0))).length ≤ 30 := by decide
  have hcRet := th2_const_ts recLoopStEnc _ (2, ((0, 0), 0)) st P.hIn hRetTagL
  have hpRetM := th2_pair_ts _ _ st hcRet.1 hcRet.2 hGsT hGsS P.hIn hRetTagL hGsL'
  have hpRestTF := th2_pair_ts rsRestT rsRestF st P.hRestT.1 P.hRestT.2 P.hRestF.1 P.hRestF.2 P.hIn P.hRestTL P.hRestFL
  have hpRestS := th2_pair_ts rsRestM _ st P.hRestM.1 P.hRestM.2 hpRestTF.1 hpRestTF.2.1 P.hIn P.hRestML hpRestTF.2.2
  have hpFC := th2_pair_ts rsFuel' rsCtx st P.hFuel'.1 P.hFuel'.2 P.hCtx.1 P.hCtx.2 P.hIn P.hFuel'L P.hCtxL
  have hpMS := th2_pair_ts _ _ st hpRetM.1 hpRetM.2.1 hpRestS.1 hpRestS.2.1 P.hIn hpRetM.2.2 hpRestS.2.2
  have hpCont := th2_pair_ts _ _ st hpFC.1 hpFC.2.1 hpMS.1 hpMS.2.1 P.hIn hpFC.2.2 hpMS.2.2
  have hContL : (recLoopStEnc ((st.1.1 - 1, st.1.2), (((2, ((0, 0), 0)),
      recDecodeFrameFn (st.1.2, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])),
        (st.2.2.2.1.headD [], st.2.2.2.2.headD [])))),
      (st.2.2.1.tail, (st.2.2.2.1.tail, st.2.2.2.2.tail))))).length ≤ 300 * Len :=
    le_trans hpCont.2.2 (by have := P.h1L; omega)
  have hCont := th2_comp_ts _ (tmInl recLoopStEnc natListEnc) st hpCont.1 hpCont.2.1
    (show (tmInl recLoopStEnc natListEnc).timeOf _ ≤ 2000 * Len by exact le_trans (tmInl_timeOf_le recLoopStEnc natListEnc _) (by change 4 * (recLoopStEnc _).length + 7 ≤ _; have := P.h1L; omega))
    (show (tmInl recLoopStEnc natListEnc).spaceOf _ ≤ 2000 * Len by exact le_trans (tmInl_spaceOf_le recLoopStEnc natListEnc _) (by change 3 * (recLoopStEnc _).length + 2 ≤ _; have := P.h1L; omega))
    P.hIn hContL (show (sumBitEnc recLoopStEnc natListEnc _).length ≤ 301 * Len by rw [sumBitEnc]; simp only [List.length_cons]; linarith only [hContL, P.h1L])
  have hOutD : (sumBitEnc recLoopStEnc natListEnc (if st.2.2.1.tail.isEmpty then .inr gs
      else .inl ((st.1.1 - 1, st.1.2), (recModeRet gs, (st.2.2.1.tail, (st.2.2.2.1.tail, st.2.2.2.2.tail)))))).length ≤ 301 * Len := by
    split_ifs <;> simp only [sumBitEnc, List.length_cons]
    · linarith only [hGsL', P.h1L]
    · exact le_trans (Nat.add_le_add_right hContL 1) (by linarith only [P.h1L])
  dsimp only [tmRecBranchDecode, tmSpecCongr]
  refine re_cond_le hIsE.1 hIsE.2
    (tb := 10 ^ 12 * (K0 * BT)) (sb := 10 ^ 12 * (K0 * BS))
    (by split_ifs; exact le_trans hHalt.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT]); exact le_trans hCont.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT]))
    (by split_ifs; exact le_trans hHalt.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS]); exact le_trans hCont.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS]))
    P.hIn hOutD
    (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
    (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])

private lemma tmRecBranchChild_ts (M : MulSpec) {st : RecLoopSt} {K0 Len BT BS : ℕ}
    (P : RsProjBounds st K0 Len)
    (hLenT : Len ≤ BT) (hLenS : Len ≤ BS)
    (hMulBWT : (tmNatMul M).timeOf (st.1.2.1.1.B2, st.1.2.1.1.W3) ≤ BT)
    (hMulBWS : (tmNatMul M).spaceOf (st.1.2.1.1.B2, st.1.2.1.1.W3) ≤ BS)
    (hChIvT : (tmThm1ChildInterval M).timeOf
      ((2 * (st.1.2.1.1.B2 * st.1.2.1.1.W3), metaCurA (st.2.2.1.headD [])),
       (metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD []))) ≤ BT)
    (hChIvS : (tmThm1ChildInterval M).spaceOf
      ((2 * (st.1.2.1.1.B2 * st.1.2.1.1.W3), metaCurA (st.2.2.1.headD [])),
       (metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD []))) ≤ BS)
    (hSub : let p := st.1.2.1.1; let m := st.2.2.1.headD []
      let ch := thm1ChildInterval (2 * (p.B2 * p.W3)) (metaX m) (metaL m) (metaCurA m)
      if ch.1 + ch.2 ≤ 2 * p.L0 then
        let T' := recExtractXorFn ((p, ((metaX m, metaL m), metaCurA m)), (st.2.2.2.1.headD [], st.1.2.2.2))
        (flatSyndromeTapeEnc T').length ≤ Len ∧
        (tmRecExtractXor M).timeOf ((p, ((metaX m, metaL m), metaCurA m)), (st.2.2.2.1.headD [], st.1.2.2.2)) ≤ BT ∧
        (tmRecExtractXor M).spaceOf ((p, ((metaX m, metaL m), metaCurA m)), (st.2.2.2.1.headD [], st.1.2.2.2)) ≤ BS
      else
        (tmNatMul M).timeOf (metaM m, metaCurA m) ≤ BT ∧
        (tmNatMul M).spaceOf (metaM m, metaCurA m) ≤ BS) :
    (tmRecBranchChild M).timeOf st ≤ 10 ^ 16 * (K0 * BT) ∧
    (tmRecBranchChild M).spaceOf st ≤ 10 ^ 16 * (K0 * BS) := by
  set p := st.1.2.1.1; set topM := st.2.2.1.headD []
  set U := 2 * (p.B2 * p.W3)
  set ch := thm1ChildInterval U (metaX topM) (metaL topM) (metaCurA topM)
  have hK0BT : BT ≤ K0 * BT := Nat.le_mul_of_pos_left _ (by linarith only [P.hK0_ge])
  have hK0BS : BS ≤ K0 * BS := Nat.le_mul_of_pos_left _ (by linarith only [P.hK0_ge])
  have hK0LT : K0 * Len ≤ K0 * BT := Nat.mul_le_mul_left K0 hLenT
  have hK0LS : K0 * Len ≤ K0 * BS := Nat.mul_le_mul_left K0 hLenS
  have hUeq : p.B2 * p.W3 + p.B2 * p.W3 = U := by dsimp only [U]; ring
  have h2L0eq : p.L0 + p.L0 = 2 * p.L0 := by ring
  have hB2L : (natEnc p.B2).length ≤ 2 * (K0 * Len) := P.hB2.2.2
  have hW3L : (natEnc p.W3).length ≤ 2 * (K0 * Len) := P.hW3.2.2
  have hL0L : (natEnc p.L0).length ≤ 2 * (K0 * Len) := P.hL0.2.2
  have hXL : (natEnc (metaX topM)).length ≤ Len := P.hXL
  have hLL : (natEnc (metaL topM)).length ≤ Len := P.hLL
  have hML : (natEnc (metaM topM)).length ≤ Len := P.hML
  have hCurAL : (natEnc (metaCurA topM)).length ≤ Len := P.hCurAL
  have hBWL : (natEnc (p.B2 * p.W3)).length ≤ 5 * (K0 * Len) := by
    have := natEnc_length_mul_le p.B2 p.W3; linarith only [this, hB2L, hW3L, P.hL_K0, P.h1L]
  have hUL : (natEnc (p.B2 * p.W3 + p.B2 * p.W3)).length ≤ 11 * (K0 * Len) :=
    le_trans (natEnc_length_add_le _ _) (by rw [max_self]; linarith only [hBWL, P.hL_K0, P.h1L])
  have hChL : (nat2Enc ch).length ≤ 100 * (K0 * Len) := by
    have hL_K0 := P.hL_K0; have h1L := P.h1L
    dsimp only [ch, thm1ChildInterval]; split_ifs
    · simp [nat2Enc, pairBitEnc_length, natEnc_length_zero]; linarith only [hL_K0, h1L]
    · have hUL' : (natEnc U).length ≤ 11 * (K0 * Len) := hUeq ▸ hUL
      have h1 : (natEnc (metaX topM / (metaCurA topM * metaCurA topM) / U)).length ≤ Len :=
        le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_div_le _ _) hXL)
      have h2 : (natEnc ((metaX topM / (metaCurA topM * metaCurA topM) / U) * U)).length ≤ 13 * (K0 * Len) := by
        have := natEnc_length_mul_le (metaX topM / (metaCurA topM * metaCurA topM) / U) U
        linarith only [this, h1, hUL', hL_K0, h1L]
      have ha2 : (natEnc (metaCurA topM * metaCurA topM)).length ≤ 3 * Len := by
        have := natEnc_length_mul_le (metaCurA topM) (metaCurA topM); linarith only [this, hCurAL, h1L]
      have h4 : (natEnc (metaX topM + metaL topM)).length ≤ Len + 1 :=
        le_trans (natEnc_length_add_le _ _) (by have := max_le hXL hLL; linarith only [this])
      have h5 : (natEnc (metaX topM + metaL topM + metaCurA topM * metaCurA topM)).length ≤ 3 * Len + 2 :=
        le_trans (natEnc_length_add_le _ _) (Nat.add_le_add_right
          (max_le (le_trans h4 (by linarith only [])) (le_trans ha2 (by linarith only []))) 1)
      have h7 : (natEnc ((metaX topM + metaL topM + metaCurA topM * metaCurA topM - 1) / (metaCurA topM * metaCurA topM))).length ≤ 3 * Len + 2 :=
        le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_sub_le _ _) h5)
      have h10 : (natEnc (((metaX topM + metaL topM + metaCurA topM * metaCurA topM - 1) / (metaCurA topM * metaCurA topM) + U - 1) / U)).length ≤ 15 * (K0 * Len) :=
        le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_sub_le _ _)
          (le_trans (natEnc_length_add_le _ _) (by
            have hmax : max (natEnc ((metaX topM + metaL topM + metaCurA topM * metaCurA topM - 1) / (metaCurA topM * metaCurA topM))).length (natEnc U).length ≤ 14 * (K0 * Len) :=
              max_le (le_trans h7 (by linarith only [hL_K0, h1L])) (le_trans hUL' (by linarith only [hL_K0, h1L]))
            linarith only [hmax, hL_K0, h1L])))
      have h12 : (natEnc ((((metaX topM + metaL topM + metaCurA topM * metaCurA topM - 1) / (metaCurA topM * metaCurA topM) + U - 1) / U) * U -
          (metaX topM / (metaCurA topM * metaCurA topM) / U) * U)).length ≤ 27 * (K0 * Len) :=
        le_trans (natEnc_length_sub_le _ _) (by
          have := natEnc_length_mul_le (((metaX topM + metaL topM + metaCurA topM * metaCurA topM - 1) / (metaCurA topM * metaCurA topM) + U - 1) / U) U
          linarith only [this, h10, hUL', hL_K0, h1L])
      dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; linarith only [h2, h12, hL_K0, h1L]
  have hChSumL : (natEnc (ch.1 + ch.2)).length ≤ 102 * (K0 * Len) := by
    have h1 := natEnc_length_add_le ch.1 ch.2
    have h2 := hChL; dsimp only [nat2Enc] at h2; rw [pairBitEnc_length] at h2
    have hm := max_le (show (natEnc ch.1).length ≤ 100 * (K0 * Len) by linarith only [h2])
      (show (natEnc ch.2).length ≤ 100 * (K0 * Len) by linarith only [h2])
    linarith only [h1, hm, P.hL_K0, P.h1L]
  have h2L0L : (natEnc (p.L0 + p.L0)).length ≤ 5 * (K0 * Len) :=
    le_trans (natEnc_length_add_le _ _) (by rw [max_self]; linarith only [hL0L, P.hL_K0, P.h1L])
  let mBW := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp rsP tmSpB2) (TM2Spec.comp rsP tmSpW3)) (tmNatMul M)
  let mU := TM2Spec.comp (TM2Spec.pair mBW mBW) tmNatAdd
  let mCh := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mU rsCurA) (TM2Spec.pair rsX rsL)) (tmThm1ChildInterval M)
  let mChSum := TM2Spec.comp mCh tmNatAdd
  let mL0 := TM2Spec.comp rsP tmSpL0
  let m2L0 := TM2Spec.comp (TM2Spec.pair mL0 mL0) tmNatAdd
  let mUseBase := TM2Spec.comp (TM2Spec.pair mChSum m2L0) tmNatLe
  have hpBW := th2_pair_ts (TM2Spec.comp rsP tmSpB2) (TM2Spec.comp rsP tmSpW3) st P.hB2.1 P.hB2.2.1 P.hW3.1 P.hW3.2.1 P.hIn hB2L hW3L
  have hBW0 := th2_comp_ts (TM2Spec.pair (TM2Spec.comp rsP tmSpB2) (TM2Spec.comp rsP tmSpW3)) (tmNatMul M) st hpBW.1 hpBW.2.1 hMulBWT hMulBWS P.hIn hpBW.2.2 hBWL
  have hBWT : mBW.timeOf st ≤ 10 ^ 6 * (K0 * BT) := le_trans hBW0.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
  have hBWS : mBW.spaceOf st ≤ 10 ^ 6 * (K0 * BS) := le_trans hBW0.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
  have hpUU := th2_pair_ts mBW mBW st hBWT hBWS hBWT hBWS P.hIn hBWL hBWL
  have hU0 := th2_comp_ts (TM2Spec.pair mBW mBW) tmNatAdd st hpUU.1 hpUU.2.1
    (show tmNatAdd.timeOf _ ≤ 200 * (K0 * Len) by exact le_trans (tmNatAdd_timeOf_le _) (by dsimp only; linarith only [hBWL, P.hL_K0, P.h1L]))
    (show tmNatAdd.spaceOf _ ≤ 200 * (K0 * Len) by exact le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; linarith only [hBWL, P.hL_K0, P.h1L]))
    P.hIn hpUU.2.2 hUL
  have hUT : mU.timeOf st ≤ 2 * 10 ^ 7 * (K0 * BT) := le_trans hU0.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
  have hUS : mU.spaceOf st ≤ 2 * 10 ^ 7 * (K0 * BS) := le_trans hU0.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
  have hpUa := th2_pair_ts mU rsCurA st hUT hUS P.hCurA.1 P.hCurA.2 P.hIn hUL hCurAL
  have hpXL := th2_pair_ts rsX rsL st P.hX.1 P.hX.2 P.hL.1 P.hL.2 P.hIn hXL hLL
  have hpChIn := th2_pair_ts (TM2Spec.pair mU rsCurA) (TM2Spec.pair rsX rsL) st hpUa.1 hpUa.2.1 hpXL.1 hpXL.2.1 P.hIn hpUa.2.2 hpXL.2.2
  have hChIvT' : (tmThm1ChildInterval M).timeOf ((p.B2 * p.W3 + p.B2 * p.W3, metaCurA topM), (metaX topM, metaL topM)) ≤ BT := by
    rw [hUeq]; exact hChIvT
  have hChIvS' : (tmThm1ChildInterval M).spaceOf ((p.B2 * p.W3 + p.B2 * p.W3, metaCurA topM), (metaX topM, metaL topM)) ≤ BS := by
    rw [hUeq]; exact hChIvS
  have hChL' : (nat2Enc (thm1ChildInterval (p.B2 * p.W3 + p.B2 * p.W3) (metaX topM) (metaL topM) (metaCurA topM))).length ≤ 100 * (K0 * Len) := by
    rw [hUeq]; exact hChL
  have hChSumL' : (natEnc ((thm1ChildInterval (p.B2 * p.W3 + p.B2 * p.W3) (metaX topM) (metaL topM) (metaCurA topM)).1 +
      (thm1ChildInterval (p.B2 * p.W3 + p.B2 * p.W3) (metaX topM) (metaL topM) (metaCurA topM)).2)).length ≤ 102 * (K0 * Len) := by
    rw [hUeq]; exact hChSumL
  have hCh0 := th2_comp_ts (TM2Spec.pair (TM2Spec.pair mU rsCurA) (TM2Spec.pair rsX rsL)) (tmThm1ChildInterval M) st hpChIn.1 hpChIn.2.1 hChIvT' hChIvS' P.hIn hpChIn.2.2 hChL'
  have hChT : mCh.timeOf st ≤ 10 ^ 9 * (K0 * BT) := le_trans hCh0.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
  have hChS : mCh.spaceOf st ≤ 10 ^ 9 * (K0 * BS) := le_trans hCh0.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
  have hChSum0 := th2_comp_ts mCh tmNatAdd st hChT hChS
    (show tmNatAdd.timeOf _ ≤ 2000 * (K0 * Len) by
      refine le_trans (tmNatAdd_timeOf_le _) ?_
      have h2 := hChL'; dsimp only [nat2Enc, p, topM] at h2; rw [pairBitEnc_length] at h2
      dsimp only; linarith only [h2, P.hL_K0, P.h1L])
    (show tmNatAdd.spaceOf _ ≤ 2000 * (K0 * Len) by
      refine le_trans (tmNatAdd_spaceOf_le _) ?_
      have h2 := hChL'; dsimp only [nat2Enc, p, topM] at h2; rw [pairBitEnc_length] at h2
      dsimp only; linarith only [h2, P.hL_K0, P.h1L])
    P.hIn hChL' hChSumL'
  have hChSumT : mChSum.timeOf st ≤ 3 * 10 ^ 9 * (K0 * BT) := le_trans hChSum0.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
  have hChSumS : mChSum.spaceOf st ≤ 3 * 10 ^ 9 * (K0 * BS) := le_trans hChSum0.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
  have hp2L0 := th2_pair_ts mL0 mL0 st P.hL0.1 P.hL0.2.1 P.hL0.1 P.hL0.2.1 P.hIn hL0L hL0L
  have h2L00 := th2_comp_ts (TM2Spec.pair mL0 mL0) tmNatAdd st hp2L0.1 hp2L0.2.1
    (show tmNatAdd.timeOf _ ≤ 200 * (K0 * Len) by exact le_trans (tmNatAdd_timeOf_le _) (by dsimp only; linarith only [hL0L, P.hL_K0, P.h1L]))
    (show tmNatAdd.spaceOf _ ≤ 200 * (K0 * Len) by exact le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; linarith only [hL0L, P.hL_K0, P.h1L]))
    P.hIn hp2L0.2.2 h2L0L
  have h2L0T : m2L0.timeOf st ≤ 10 ^ 6 * (K0 * BT) := le_trans h2L00.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
  have h2L0S : m2L0.spaceOf st ≤ 10 ^ 6 * (K0 * BS) := le_trans h2L00.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
  have hpLe := th2_pair_ts mChSum m2L0 st hChSumT hChSumS h2L0T h2L0S P.hIn hChSumL' h2L0L
  have hUseBase0 := th2_comp_ts (TM2Spec.pair mChSum m2L0) tmNatLe st hpLe.1 hpLe.2.1
    (show tmNatLe.timeOf _ ≤ 2000 * (K0 * Len) by
      refine le_trans (tmNatLe_timeOf_le _) ?_
      dsimp only; linarith only [hChSumL', h2L0L, P.hL_K0, P.h1L])
    (show tmNatLe.spaceOf _ ≤ 2000 * (K0 * Len) by
      refine le_trans (tmNatLe_spaceOf_le _) ?_
      dsimp only; linarith only [hChSumL', h2L0L, P.hL_K0, P.h1L])
    P.hIn hpLe.2.2 (show (boolBitEnc _).length ≤ 1 by simp [boolBitEnc])
  have hUseBaseT : mUseBase.timeOf st ≤ 3 * 10 ^ 10 * (K0 * BT) := le_trans hUseBase0.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
  have hUseBaseS : mUseBase.spaceOf st ≤ 3 * 10 ^ 10 * (K0 * BS) := le_trans hUseBase0.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
  let mT' := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair rsP (TM2Spec.pair (TM2Spec.pair rsX rsL) rsCurA))
    (TM2Spec.pair rsTopT rsPbase)) (tmRecExtractXor M)
  let mStkB := TM2Spec.pair (TM2Spec.comp (TM2Spec.pair rsNextMeta rsRestM) (tmListCons (listBitEnc natEnc)))
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mT' rsRestT) (tmListCons flatSyndromeTapeEnc))
      (TM2Spec.comp (TM2Spec.pair rsTopF rsRestF) (tmListCons (listBitEnc natEnc))))
  let mBase := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair rsFuel' rsCtx)
    (TM2Spec.pair (TM2Spec.const recLoopStEnc recModeEnc recModeStep) mStkB)) (tmInl recLoopStEnc natListEnc)
  let mMCur := TM2Spec.comp (TM2Spec.pair rsM rsCurA) (tmNatMul M)
  let mCallMode := TM2Spec.pair (TM2Spec.pair (TM2Spec.const recLoopStEnc natEnc 0) (TM2Spec.pair mCh mMCur))
    (tmListNil recLoopStEnc natEnc)
  let mPush := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair rsFuel' rsCtx) (TM2Spec.pair mCallMode rsStk))
    (tmInl recLoopStEnc natListEnc)
  change (TM2Spec.cond mUseBase mBase mPush).timeOf st ≤ _ ∧
         (TM2Spec.cond mUseBase mBase mPush).spaceOf st ≤ _
  by_cases hbase : ch.1 + ch.2 ≤ 2 * p.L0
  · rw [ite_eq_left_iff.mpr (fun h => absurd hbase h)] at hSub
    obtain ⟨hT'L, hExT, hExS⟩ := hSub
    have hcond : decide ((thm1ChildInterval (st.1.2.1.1.B2 * st.1.2.1.1.W3 + st.1.2.1.1.B2 * st.1.2.1.1.W3)
        (metaX (st.2.2.1.headD [])) (metaL (st.2.2.1.headD [])) (metaCurA (st.2.2.1.headD []))).1 +
        (thm1ChildInterval (st.1.2.1.1.B2 * st.1.2.1.1.W3 + st.1.2.1.1.B2 * st.1.2.1.1.W3)
        (metaX (st.2.2.1.headD [])) (metaL (st.2.2.1.headD [])) (metaCurA (st.2.2.1.headD []))).2 ≤
        st.1.2.1.1.L0 + st.1.2.1.1.L0) = true := by
      change decide ((thm1ChildInterval (p.B2 * p.W3 + p.B2 * p.W3) (metaX topM) (metaL topM) (metaCurA topM)).1 +
        (thm1ChildInterval (p.B2 * p.W3 + p.B2 * p.W3) (metaX topM) (metaL topM) (metaCurA topM)).2 ≤ p.L0 + p.L0) = true
      rw [hUeq, h2L0eq]; exact decide_eq_true hbase
    have hpXLa := th2_pair_ts (TM2Spec.pair rsX rsL) rsCurA st hpXL.1 hpXL.2.1 P.hCurA.1 P.hCurA.2 P.hIn hpXL.2.2 hCurAL
    have hpP1 := th2_pair_ts rsP (TM2Spec.pair (TM2Spec.pair rsX rsL) rsCurA) st P.hP.1 P.hP.2 hpXLa.1 hpXLa.2.1 P.hIn P.hPL hpXLa.2.2
    have hpTPb := th2_pair_ts rsTopT rsPbase st P.hTopT.1 P.hTopT.2 P.hPb.1 P.hPb.2 P.hIn P.hTopTL P.hPbL
    have hpExIn := th2_pair_ts (TM2Spec.pair rsP (TM2Spec.pair (TM2Spec.pair rsX rsL) rsCurA)) (TM2Spec.pair rsTopT rsPbase) st hpP1.1 hpP1.2.1 hpTPb.1 hpTPb.2.1 P.hIn hpP1.2.2 hpTPb.2.2
    have hT'0 := th2_comp_ts (TM2Spec.pair (TM2Spec.pair rsP (TM2Spec.pair (TM2Spec.pair rsX rsL) rsCurA)) (TM2Spec.pair rsTopT rsPbase)) (tmRecExtractXor M) st hpExIn.1 hpExIn.2.1 hExT hExS P.hIn hpExIn.2.2 hT'L
    have hT'T : mT'.timeOf st ≤ 10 ^ 11 * (K0 * BT) := le_trans hT'0.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
    have hT'S : mT'.spaceOf st ≤ 10 ^ 11 * (K0 * BS) := le_trans hT'0.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
    have hpM' := th2_pair_ts rsNextMeta rsRestM st P.hNextMeta.1 P.hNextMeta.2 P.hRestM.1 P.hRestM.2 P.hIn P.hNextMetaL P.hRestML
    have hM'L : (listBitEnc (listBitEnc natEnc) ([metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD []),
        metaM (st.2.2.1.headD []), metaA (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []) + 2] :: st.2.2.1.tail)).length ≤ 100 * Len := by
      rw [listBitEnc]; simp only [List.length_append, doubleBits_length, List.length_cons, List.length_nil]
      linarith only [P.hNextMetaL, P.hRestML, P.h1L]
    have hcM'0 := th2_comp_ts (TM2Spec.pair rsNextMeta rsRestM) (tmListCons (listBitEnc natEnc)) st hpM'.1 hpM'.2.1
      (show (tmListCons _).timeOf _ ≤ 500 * Len by exact le_trans (tmListCons_timeOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [P.hNextMetaL, P.hRestML, P.h1L]))
      (show (tmListCons _).spaceOf _ ≤ 500 * Len by exact le_trans (tmListCons_spaceOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [P.hNextMetaL, P.hRestML, P.h1L]))
      P.hIn hpM'.2.2 hM'L
    have hT'L' : (flatSyndromeTapeEnc (recExtractXorFn ((st.1.2.1.1, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])), metaCurA (st.2.2.1.headD []))), (st.2.2.2.1.headD [], st.1.2.2.2)))).length ≤ Len := hT'L
    have hT'ListL : (listBitEnc flatSyndromeTapeEnc (recExtractXorFn ((st.1.2.1.1, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])), metaCurA (st.2.2.1.headD []))), (st.2.2.2.1.headD [], st.1.2.2.2)) :: st.2.2.2.1.tail)).length ≤ 10 * Len := by
      rw [listBitEnc]; simp only [List.length_append, doubleBits_length, List.length_cons, List.length_nil]
      linarith only [hT'L', P.hRestTL, P.h1L]
    have hpT' := th2_pair_ts mT' rsRestT st hT'T hT'S P.hRestT.1 P.hRestT.2 P.hIn hT'L' P.hRestTL
    have hcT'0 := th2_comp_ts (TM2Spec.pair mT' rsRestT) (tmListCons flatSyndromeTapeEnc) st hpT'.1 hpT'.2.1
      (show (tmListCons _).timeOf _ ≤ 100 * Len by exact le_trans (tmListCons_timeOf_le flatSyndromeTapeEnc _) (by dsimp only; linarith only [hT'L', P.hRestTL, P.h1L]))
      (show (tmListCons _).spaceOf _ ≤ 100 * Len by exact le_trans (tmListCons_spaceOf_le flatSyndromeTapeEnc _) (by dsimp only; linarith only [hT'L', P.hRestTL, P.h1L]))
      P.hIn hpT'.2.2 hT'ListL
    have hF'ListL : (listBitEnc (listBitEnc natEnc) (st.2.2.2.2.headD [] :: st.2.2.2.2.tail)).length ≤ 10 * Len := by
      rw [listBitEnc]; simp only [List.length_append, doubleBits_length, List.length_cons, List.length_nil]
      linarith only [P.hTopFL, P.hRestFL, P.h1L]
    have hpF' := th2_pair_ts rsTopF rsRestF st P.hTopF.1 P.hTopF.2 P.hRestF.1 P.hRestF.2 P.hIn P.hTopFL P.hRestFL
    have hcF'0 := th2_comp_ts (TM2Spec.pair rsTopF rsRestF) (tmListCons (listBitEnc natEnc)) st hpF'.1 hpF'.2.1
      (show (tmListCons _).timeOf _ ≤ 100 * Len by exact le_trans (tmListCons_timeOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [P.hTopFL, P.hRestFL, P.h1L]))
      (show (tmListCons _).spaceOf _ ≤ 100 * Len by exact le_trans (tmListCons_spaceOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [P.hTopFL, P.hRestFL, P.h1L]))
      P.hIn hpF'.2.2 hF'ListL
    have hpTF' := th2_pair_ts (TM2Spec.comp (TM2Spec.pair mT' rsRestT) (tmListCons flatSyndromeTapeEnc)) (TM2Spec.comp (TM2Spec.pair rsTopF rsRestF) (tmListCons (listBitEnc natEnc))) st hcT'0.1 hcT'0.2 hcF'0.1 hcF'0.2 P.hIn hT'ListL hF'ListL
    have hpStk' := th2_pair_ts (TM2Spec.comp (TM2Spec.pair rsNextMeta rsRestM) (tmListCons (listBitEnc natEnc))) _ st hcM'0.1 hcM'0.2 hpTF'.1 hpTF'.2.1 P.hIn hM'L hpTF'.2.2
    have hpStk'T : mStkB.timeOf st ≤ 5 * 10 ^ 13 * (K0 * BT) := le_trans hpStk'.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
    have hpStk'S : mStkB.spaceOf st ≤ 5 * 10 ^ 13 * (K0 * BS) := le_trans hpStk'.2.1 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
    have hpFC := th2_pair_ts rsFuel' rsCtx st P.hFuel'.1 P.hFuel'.2 P.hCtx.1 P.hCtx.2 P.hIn P.hFuel'L P.hCtxL
    have hModeSL : (recModeEnc recModeStep).length ≤ 30 := by decide
    have hcMode := th2_const_ts recLoopStEnc recModeEnc recModeStep st P.hIn hModeSL
    have hpMS' := th2_pair_ts (TM2Spec.const recLoopStEnc recModeEnc recModeStep) mStkB st hcMode.1 hcMode.2 hpStk'T hpStk'S P.hIn hModeSL hpStk'.2.2
    have hpNext := th2_pair_ts (TM2Spec.pair rsFuel' rsCtx) (TM2Spec.pair (TM2Spec.const recLoopStEnc recModeEnc recModeStep) mStkB) st hpFC.1 hpFC.2.1 hpMS'.1 hpMS'.2.1 P.hIn hpFC.2.2 hpMS'.2.2
    have hNextL : (recLoopStEnc _).length ≤ 1000 * Len := le_trans hpNext.2.2 (by linarith only [P.h1L])
    have hBase := th2_comp_ts (TM2Spec.pair (TM2Spec.pair rsFuel' rsCtx) (TM2Spec.pair (TM2Spec.const recLoopStEnc recModeEnc recModeStep) mStkB)) (tmInl recLoopStEnc natListEnc) st hpNext.1 hpNext.2.1
      (show (tmInl recLoopStEnc natListEnc).timeOf _ ≤ 5000 * Len by exact le_trans (tmInl_timeOf_le recLoopStEnc natListEnc _) (by linarith only [hNextL, P.h1L]))
      (show (tmInl recLoopStEnc natListEnc).spaceOf _ ≤ 5000 * Len by exact le_trans (tmInl_spaceOf_le recLoopStEnc natListEnc _) (by linarith only [hNextL, P.h1L]))
      P.hIn hNextL (show (sumBitEnc recLoopStEnc natListEnc _).length ≤ 1001 * Len by rw [sumBitEnc]; simp only [List.length_cons]; linarith only [hNextL, P.h1L])
    refine re_cond_le hUseBaseT hUseBaseS
      (tb := 3 * 10 ^ 15 * (K0 * BT)) (sb := 3 * 10 ^ 15 * (K0 * BS))
      (by rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]; exact le_trans hBase.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT]))
      (by rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]; exact le_trans hBase.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS]))
      P.hIn (show (sumBitEnc recLoopStEnc natListEnc _).length ≤ 1001 * Len by rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]; rw [sumBitEnc]; simp only [List.length_cons]; linarith only [hNextL, P.h1L])
      (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
      (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hbase)] at hSub
    obtain ⟨hMulMT, hMulMS⟩ := hSub
    have hcond : decide ((thm1ChildInterval (st.1.2.1.1.B2 * st.1.2.1.1.W3 + st.1.2.1.1.B2 * st.1.2.1.1.W3)
        (metaX (st.2.2.1.headD [])) (metaL (st.2.2.1.headD [])) (metaCurA (st.2.2.1.headD []))).1 +
        (thm1ChildInterval (st.1.2.1.1.B2 * st.1.2.1.1.W3 + st.1.2.1.1.B2 * st.1.2.1.1.W3)
        (metaX (st.2.2.1.headD [])) (metaL (st.2.2.1.headD [])) (metaCurA (st.2.2.1.headD []))).2 ≤
        st.1.2.1.1.L0 + st.1.2.1.1.L0) = false := by
      change decide ((thm1ChildInterval (p.B2 * p.W3 + p.B2 * p.W3) (metaX topM) (metaL topM) (metaCurA topM)).1 +
        (thm1ChildInterval (p.B2 * p.W3 + p.B2 * p.W3) (metaX topM) (metaL topM) (metaCurA topM)).2 ≤ p.L0 + p.L0) = false
      rw [hUeq, h2L0eq]; exact decide_eq_false hbase
    have hMCurL : (natEnc (metaM topM * metaCurA topM)).length ≤ 3 * Len := by
      have := natEnc_length_mul_le (metaM topM) (metaCurA topM); linarith only [this, hML, hCurAL, P.h1L]
    have hpMC := th2_pair_ts rsM rsCurA st P.hM.1 P.hM.2 P.hCurA.1 P.hCurA.2 P.hIn hML hCurAL
    have hMC0 := th2_comp_ts (TM2Spec.pair rsM rsCurA) (tmNatMul M) st hpMC.1 hpMC.2.1 hMulMT hMulMS P.hIn hpMC.2.2 hMCurL
    have hMCT : mMCur.timeOf st ≤ 10 ^ 8 * (K0 * BT) := le_trans hMC0.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
    have hMCS : mMCur.spaceOf st ≤ 10 ^ 8 * (K0 * BS) := le_trans hMC0.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
    have hpChM := th2_pair_ts mCh mMCur st hChT hChS hMCT hMCS P.hIn hChL' hMCurL
    have hc0 := th2_const_ts recLoopStEnc natEnc 0 st P.hIn (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero])
    have hpM1 := th2_pair_ts (TM2Spec.const recLoopStEnc natEnc 0) (TM2Spec.pair mCh mMCur) st hc0.1 hc0.2 hpChM.1 hpChM.2.1 P.hIn (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero]) hpChM.2.2
    have hnil : (tmListNil recLoopStEnc natEnc).timeOf st ≤ 2 * Len + 5 ∧ (tmListNil recLoopStEnc natEnc).spaceOf st ≤ Len + 1 :=
      ⟨le_trans (tmListNil_timeOf_le _ _ st) (by linarith only [P.hIn]),
       le_trans (tmListNil_spaceOf_le _ _ st) (by linarith only [P.hIn])⟩
    have hpCM := th2_pair_ts (TM2Spec.pair (TM2Spec.const recLoopStEnc natEnc 0) (TM2Spec.pair mCh mMCur)) (tmListNil recLoopStEnc natEnc) st hpM1.1 hpM1.2.1 hnil.1 hnil.2 P.hIn hpM1.2.2 (show (listBitEnc natEnc []).length ≤ 0 by simp [listBitEnc])
    have hpCMT : mCallMode.timeOf st ≤ 10 ^ 12 * (K0 * BT) := le_trans hpCM.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
    have hpCMS : mCallMode.spaceOf st ≤ 10 ^ 12 * (K0 * BS) := le_trans hpCM.2.1 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
    have hpMS' := th2_pair_ts mCallMode rsStk st hpCMT hpCMS P.hStk.1 P.hStk.2 P.hIn hpCM.2.2 P.hStkL
    have hpFC := th2_pair_ts rsFuel' rsCtx st P.hFuel'.1 P.hFuel'.2 P.hCtx.1 P.hCtx.2 P.hIn P.hFuel'L P.hCtxL
    have hpNext := th2_pair_ts (TM2Spec.pair rsFuel' rsCtx) (TM2Spec.pair mCallMode rsStk) st hpFC.1 hpFC.2.1 hpMS'.1 hpMS'.2.1 P.hIn hpFC.2.2 hpMS'.2.2
    have hNextL : (recLoopStEnc _).length ≤ 1000 * (K0 * Len) := le_trans hpNext.2.2 (by linarith only [P.hL_K0, P.h1L])
    have hPush := th2_comp_ts (TM2Spec.pair (TM2Spec.pair rsFuel' rsCtx) (TM2Spec.pair mCallMode rsStk)) (tmInl recLoopStEnc natListEnc) st hpNext.1 hpNext.2.1
      (show (tmInl recLoopStEnc natListEnc).timeOf _ ≤ 5000 * (K0 * Len) by exact le_trans (tmInl_timeOf_le recLoopStEnc natListEnc _) (by linarith only [hNextL, P.hL_K0, P.h1L]))
      (show (tmInl recLoopStEnc natListEnc).spaceOf _ ≤ 5000 * (K0 * Len) by exact le_trans (tmInl_spaceOf_le recLoopStEnc natListEnc _) (by linarith only [hNextL, P.hL_K0, P.h1L]))
      P.hIn hNextL (show (sumBitEnc recLoopStEnc natListEnc _).length ≤ 1001 * (K0 * Len) by rw [sumBitEnc]; simp only [List.length_cons]; linarith only [hNextL, P.hL_K0, P.h1L])
    refine re_cond_le hUseBaseT hUseBaseS
      (tb := 3 * 10 ^ 15 * (K0 * BT)) (sb := 3 * 10 ^ 15 * (K0 * BS))
      (by rw [ite_eq_right_iff.mpr (fun h => by rw [hcond] at h; cases h)]; exact le_trans hPush.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT]))
      (by rw [ite_eq_right_iff.mpr (fun h => by rw [hcond] at h; cases h)]; exact le_trans hPush.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS]))
      P.hIn (show (sumBitEnc recLoopStEnc natListEnc _).length ≤ 1001 * (K0 * Len) by rw [ite_eq_right_iff.mpr (fun h => by rw [hcond] at h; cases h)]; rw [sumBitEnc]; simp only [List.length_cons]; linarith only [hNextL, P.hL_K0, P.h1L])
      (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
      (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])

private lemma tmRecBranchRet_ts (M : MulSpec) {st : RecLoopSt} {K0 Len BT BS : ℕ}
    (P : RsProjBounds st K0 Len)
    (hLenT : Len ≤ BT) (hLenS : Len ≤ BS)
    (hSub : if st.2.2.1.isEmpty then True
      else
        let m := st.2.2.1.headD []
        let T' := recExtractXorFn ((st.1.2.1.1, ((metaX m, metaL m), metaCurA m)), (st.2.2.2.1.headD [], st.2.1.2))
        (flatSyndromeTapeEnc T').length ≤ Len ∧
        (tmRecExtractXor M).timeOf ((st.1.2.1.1, ((metaX m, metaL m), metaCurA m)), (st.2.2.2.1.headD [], st.2.1.2)) ≤ BT ∧
        (tmRecExtractXor M).spaceOf ((st.1.2.1.1, ((metaX m, metaL m), metaCurA m)), (st.2.2.2.1.headD [], st.2.1.2)) ≤ BS) :
    (tmRecBranchRet M).timeOf st ≤ 10 ^ 16 * (K0 * BT) ∧
    (tmRecBranchRet M).spaceOf st ≤ 10 ^ 16 * (K0 * BS) := by
  have hK0BT : BT ≤ K0 * BT := Nat.le_mul_of_pos_left _ (by have := P.hK0_ge; omega)
  have hK0BS : BS ≤ K0 * BS := Nat.le_mul_of_pos_left _ (by have := P.hK0_ge; omega)
  have hK0LT : K0 * Len ≤ K0 * BT := Nat.mul_le_mul_left K0 hLenT
  have hK0LS : K0 * Len ≤ K0 * BS := Nat.mul_le_mul_left K0 hLenS
  have hEmpty := th2_comp_ts rsMStk (tmListIsNil _) st P.hMStk.1 P.hMStk.2
    (show (tmListIsNil _).timeOf _ ≤ 10 * Len by exact le_trans (tmListIsNil_timeOf_le (listBitEnc natEnc) _) (by have := P.hMStkL; have := P.h1L; omega))
    (show (tmListIsNil _).spaceOf _ ≤ 10 * Len by exact le_trans (tmListIsNil_spaceOf_le (listBitEnc natEnc) _) (by have := P.hMStkL; have := P.h1L; omega))
    P.hIn P.hMStkL (show (boolBitEnc _).length ≤ 1 by simp [boolBitEnc])
  dsimp only [tmRecBranchRet, tmSpecCongr]
  by_cases he : st.2.2.1.isEmpty = true
  · have hnil : (tmListNil recLoopStEnc natEnc).timeOf st ≤ 2 * Len + 5 ∧ (tmListNil recLoopStEnc natEnc).spaceOf st ≤ Len + 1 :=
      ⟨le_trans (tmListNil_timeOf_le _ _ st) (by have := P.hIn; omega),
       le_trans (tmListNil_spaceOf_le _ _ st) (by have := P.hIn; omega)⟩
    have hNilOut := th2_comp_ts _ (tmInr recLoopStEnc natListEnc) st hnil.1 hnil.2
      (show (tmInr recLoopStEnc natListEnc).timeOf [] ≤ 10 by exact le_trans (tmInr_timeOf_le recLoopStEnc natListEnc []) (by simp [natListEnc, listBitEnc]))
      (show (tmInr recLoopStEnc natListEnc).spaceOf [] ≤ 10 by exact le_trans (tmInr_spaceOf_le recLoopStEnc natListEnc []) (by simp [natListEnc, listBitEnc]))
      P.hIn (show (listBitEnc natEnc []).length ≤ 0 by simp [listBitEnc])
      (show (sumBitEnc recLoopStEnc natListEnc (.inr [])).length ≤ 1 by simp [sumBitEnc, natListEnc, listBitEnc])
    refine re_cond_le hEmpty.1 hEmpty.2
      (tb := 10 ^ 15 * (K0 * BT)) (sb := 10 ^ 15 * (K0 * BS))
      (by simp only [he, ↓reduceIte]; exact le_trans hNilOut.1 (by linarith only [hLenT, P.h1L, hK0BT]))
      (by simp only [he, ↓reduceIte]; exact le_trans hNilOut.2 (by linarith only [hLenS, P.h1L, hK0BS]))
      P.hIn (show (sumBitEnc recLoopStEnc natListEnc _).length ≤ 1 by simp only [he, ↓reduceIte, sumBitEnc, natListEnc, listBitEnc, List.length_cons, List.length_nil]; omega)
      (by linarith only [hLenT, P.h1L, hK0BT])
      (by linarith only [hLenS, P.h1L, hK0BS])
  · rw [ite_eq_right_iff.mpr (fun h => absurd h he)] at hSub
    obtain ⟨hT'L, hExT, hExS⟩ := hSub
    have hNextMetaL' : (listBitEnc natEnc [metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD []),
        metaM (st.2.2.1.headD []), metaA (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []) + 2]).length ≤ 16 * Len + 30 := P.hNextMetaL
    have hpXL := th2_pair_ts rsX rsL st P.hX.1 P.hX.2 P.hL.1 P.hL.2 P.hIn P.hXL P.hLL
    have hpXLa := th2_pair_ts _ rsCurA st hpXL.1 hpXL.2.1 P.hCurA.1 P.hCurA.2 P.hIn hpXL.2.2 P.hCurAL
    have hpP1 := th2_pair_ts rsP _ st P.hP.1 P.hP.2 hpXLa.1 hpXLa.2.1 P.hIn P.hPL hpXLa.2.2
    have hpTRet := th2_pair_ts rsTopT rsRetGs st P.hTopT.1 P.hTopT.2 P.hRet.1 P.hRet.2 P.hIn P.hTopTL P.hRetL
    have hpExIn := th2_pair_ts _ _ st hpP1.1 hpP1.2.1 hpTRet.1 hpTRet.2.1 P.hIn hpP1.2.2 hpTRet.2.2
    have hT'0 := th2_comp_ts _ (tmRecExtractXor M) st hpExIn.1 hpExIn.2.1 hExT hExS P.hIn hpExIn.2.2 hT'L
    have hT'T : _ ≤ 10 ^ 11 * (K0 * BT) := le_trans hT'0.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
    have hT'S : _ ≤ 10 ^ 11 * (K0 * BS) := le_trans hT'0.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])
    have hpM' := th2_pair_ts rsNextMeta rsRestM st P.hNextMeta.1 P.hNextMeta.2 P.hRestM.1 P.hRestM.2 P.hIn hNextMetaL' P.hRestML
    have hM'L : (listBitEnc (listBitEnc natEnc) ([metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD []),
        metaM (st.2.2.1.headD []), metaA (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []) + 2] :: st.2.2.1.tail)).length ≤ 100 * Len := by
      rw [listBitEnc]; simp only [List.length_append, doubleBits_length, List.length_cons, List.length_nil]
      linarith only [hNextMetaL', P.hRestML, P.h1L]
    have hcM'0 := th2_comp_ts _ (tmListCons _) st hpM'.1 hpM'.2.1
      (show (tmListCons _).timeOf _ ≤ 500 * Len by exact le_trans (tmListCons_timeOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [hNextMetaL', P.hRestML, P.h1L]))
      (show (tmListCons _).spaceOf _ ≤ 500 * Len by exact le_trans (tmListCons_spaceOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [hNextMetaL', P.hRestML, P.h1L]))
      P.hIn hpM'.2.2 hM'L
    have hT'L' : (flatSyndromeTapeEnc (recExtractXorFn ((st.1.2.1.1, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])), metaCurA (st.2.2.1.headD []))), (st.2.2.2.1.headD [], st.2.1.2)))).length ≤ Len := hT'L
    have hT'ListL : (listBitEnc flatSyndromeTapeEnc (recExtractXorFn ((st.1.2.1.1, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])), metaCurA (st.2.2.1.headD []))), (st.2.2.2.1.headD [], st.2.1.2)) :: st.2.2.2.1.tail)).length ≤ 10 * Len := by
      rw [listBitEnc]; simp only [List.length_append, doubleBits_length, List.length_cons, List.length_nil]
      linarith only [hT'L', P.hRestTL, P.h1L]
    have hpT' := th2_pair_ts _ rsRestT st hT'T hT'S P.hRestT.1 P.hRestT.2 P.hIn hT'L' P.hRestTL
    have hcT'0 := th2_comp_ts _ (tmListCons _) st hpT'.1 hpT'.2.1
      (show (tmListCons _).timeOf _ ≤ 100 * Len by exact le_trans (tmListCons_timeOf_le flatSyndromeTapeEnc _) (by dsimp only; linarith only [hT'L', P.hRestTL, P.h1L]))
      (show (tmListCons _).spaceOf _ ≤ 100 * Len by exact le_trans (tmListCons_spaceOf_le flatSyndromeTapeEnc _) (by dsimp only; linarith only [hT'L', P.hRestTL, P.h1L]))
      P.hIn hpT'.2.2 hT'ListL
    have hF'ListL : (listBitEnc (listBitEnc natEnc) (st.2.2.2.2.headD [] :: st.2.2.2.2.tail)).length ≤ 10 * Len := by
      rw [listBitEnc]; simp only [List.length_append, doubleBits_length, List.length_cons, List.length_nil]
      linarith only [P.hTopFL, P.hRestFL, P.h1L]
    have hpF' := th2_pair_ts rsTopF rsRestF st P.hTopF.1 P.hTopF.2 P.hRestF.1 P.hRestF.2 P.hIn P.hTopFL P.hRestFL
    have hcF'0 := th2_comp_ts _ (tmListCons _) st hpF'.1 hpF'.2.1
      (show (tmListCons _).timeOf _ ≤ 100 * Len by exact le_trans (tmListCons_timeOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [P.hTopFL, P.hRestFL, P.h1L]))
      (show (tmListCons _).spaceOf _ ≤ 100 * Len by exact le_trans (tmListCons_spaceOf_le (listBitEnc natEnc) _) (by dsimp only; linarith only [P.hTopFL, P.hRestFL, P.h1L]))
      P.hIn hpF'.2.2 hF'ListL
    have hpTF' := th2_pair_ts _ _ st hcT'0.1 hcT'0.2 hcF'0.1 hcF'0.2 P.hIn hT'ListL hF'ListL
    have hpStk' := th2_pair_ts _ _ st hcM'0.1 hcM'0.2 hpTF'.1 hpTF'.2.1 P.hIn hM'L hpTF'.2.2
    have hpFC := th2_pair_ts rsFuel' rsCtx st P.hFuel'.1 P.hFuel'.2 P.hCtx.1 P.hCtx.2 P.hIn P.hFuel'L P.hCtxL
    have hModeSL : (recModeEnc recModeStep).length ≤ 30 := by decide
    have hcMode := th2_const_ts recLoopStEnc recModeEnc recModeStep st P.hIn hModeSL
    have hpMS' := th2_pair_ts _ _ st hcMode.1 hcMode.2 hpStk'.1 hpStk'.2.1 P.hIn hModeSL hpStk'.2.2
    have hpNext := th2_pair_ts _ _ st hpFC.1 hpFC.2.1 hpMS'.1 hpMS'.2.1 P.hIn hpFC.2.2 hpMS'.2.2
    have hNextL : (recLoopStEnc _).length ≤ 1000 * Len := le_trans hpNext.2.2 (by linarith only [P.h1L])
    have hDo := th2_comp_ts _ (tmInl recLoopStEnc natListEnc) st hpNext.1 hpNext.2.1
      (show (tmInl recLoopStEnc natListEnc).timeOf _ ≤ 5000 * Len by exact le_trans (tmInl_timeOf_le recLoopStEnc natListEnc _) (by linarith only [hNextL, P.h1L]))
      (show (tmInl recLoopStEnc natListEnc).spaceOf _ ≤ 5000 * Len by exact le_trans (tmInl_spaceOf_le recLoopStEnc natListEnc _) (by linarith only [hNextL, P.h1L]))
      P.hIn hNextL (show (sumBitEnc recLoopStEnc natListEnc _).length ≤ 1001 * Len by rw [sumBitEnc]; simp only [List.length_cons]; linarith only [hNextL, P.h1L])
    refine re_cond_le hEmpty.1 hEmpty.2
      (tb := 3 * 10 ^ 15 * (K0 * BT)) (sb := 3 * 10 ^ 15 * (K0 * BS))
      (by simp only [he, Bool.false_eq_true, ↓reduceIte]; exact le_trans hDo.1 (by linarith only [hK0LT, hLenT, P.h1L, hK0BT]))
      (by simp only [he, Bool.false_eq_true, ↓reduceIte]; exact le_trans hDo.2 (by linarith only [hK0LS, hLenS, P.h1L, hK0BS]))
      P.hIn (show (sumBitEnc recLoopStEnc natListEnc _).length ≤ 1001 * Len by simp only [he, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons]; linarith only [hNextL, P.h1L])
      (by linarith only [hK0LT, hLenT, P.h1L, hK0BT])
      (by linarith only [hK0LS, hLenS, P.h1L, hK0BS])

attribute [irreducible] tmRecBranchCall tmRecBranchDecode tmRecBranchChild tmRecBranchRet

/-- Clean flat per-mode time & space bounds for `tmRecStep M`!
Only the ACTIVE mode's oracle cost is charged at each step! -/
theorem tmRecStep_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ st : RecLoopSt,
      let fuel := st.1.1; let ctx := st.1.2; let mode := st.2.1; let stk := st.2.2
      let outLen := match recStepFn st with | .inl st' => (recLoopStEnc st').length | .inr gs => (natListEnc gs).length
      let Len := (recLoopStEnc st).length + outLen + 1
      let activeT : ℕ :=
        if fuel = 0 then 0
        else if mode.1.1 = 0 then (tmRecEvalLarge M).timeOf (ctx, mode.1.2)
        else if mode.1.1 = 1 then
          if stk.1.isEmpty then 0
          else
            let m := stk.1.headD []
            let X := metaX m; let L := metaL m; let M_val := metaM m; let A := metaA m; let curA := metaCurA m
            let T := stk.2.1.headD []; let F := stk.2.2.headD []
            if A ≤ curA then (tmRecDecodeFrame M).timeOf (ctx, ((X, L), (T, F)))
            else
              let p := ctx.1.1; let U := 2 * (p.B2 * p.W3)
              let ch := thm1ChildInterval U X L curA
              let baseT := (tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((U, curA), (X, L))
              if ch.1 + ch.2 ≤ 2 * p.L0 then
                baseT + (tmRecExtractXor M).timeOf ((p, ((X, L), curA)), (T, ctx.2.2))
              else
                baseT + (tmNatMul M).timeOf (M_val, curA)
        else
          if stk.1.isEmpty then 0
          else
            let m := stk.1.headD []
            (tmRecExtractXor M).timeOf ((ctx.1.1, ((metaX m, metaL m), metaCurA m)), (stk.2.1.headD [], mode.2))
      let activeS : ℕ :=
        if fuel = 0 then 0
        else if mode.1.1 = 0 then (tmRecEvalLarge M).spaceOf (ctx, mode.1.2)
        else if mode.1.1 = 1 then
          if stk.1.isEmpty then 0
          else
            let m := stk.1.headD []
            let X := metaX m; let L := metaL m; let M_val := metaM m; let A := metaA m; let curA := metaCurA m
            let T := stk.2.1.headD []; let F := stk.2.2.headD []
            if A ≤ curA then (tmRecDecodeFrame M).spaceOf (ctx, ((X, L), (T, F)))
            else
              let p := ctx.1.1; let U := 2 * (p.B2 * p.W3)
              let ch := thm1ChildInterval U X L curA
              let baseS := (tmNatMul M).spaceOf (p.B2, p.W3) + (tmThm1ChildInterval M).spaceOf ((U, curA), (X, L))
              if ch.1 + ch.2 ≤ 2 * p.L0 then
                baseS + (tmRecExtractXor M).spaceOf ((p, ((X, L), curA)), (T, ctx.2.2))
              else
                baseS + (tmNatMul M).spaceOf (M_val, curA)
        else
          if stk.1.isEmpty then 0
          else
            let m := stk.1.headD []
            (tmRecExtractXor M).spaceOf ((ctx.1.1, ((metaX m, metaL m), metaCurA m)), (stk.2.1.headD [], mode.2))
      (tmRecStep M).timeOf st ≤ C * (activeT + Len) ∧
      (tmRecStep M).spaceOf st ≤ C * (activeS + Len) := by
  obtain ⟨K0, hK0⟩ := rsProj_bounds_exists
  refine ⟨10 ^ 20 * K0, fun st => ?_⟩
  intro fuel ctx mode stk outLen Len activeT activeS
  have hIn : (recLoopStEnc st).length ≤ Len := by dsimp only [Len]; omega
  have hOut : outLen ≤ Len := by dsimp only [Len]; omega
  have h1L : 1 ≤ Len := by dsimp only [Len]; omega
  have hOutSum : (sumBitEnc recLoopStEnc natListEnc (recStepFn st)).length ≤ Len + 1 := by
    dsimp only [outLen] at hOut; cases h : recStepFn st <;> simp only [h, sumBitEnc, List.length_cons] at hOut ⊢ <;> omega
  have P := hK0 st Len hIn h1L
  set BT := activeT + Len; set BS := activeS + Len
  have hLenT : Len ≤ BT := by dsimp only [BT]; omega
  have hLenS : Len ≤ BS := by dsimp only [BS]; omega
  have hK0BT : BT ≤ K0 * BT := Nat.le_mul_of_pos_left _ (by have := P.hK0_ge; omega)
  have hK0BS : BS ≤ K0 * BS := Nat.le_mul_of_pos_left _ (by have := P.hK0_ge; omega)
  have hK0LT : K0 * Len ≤ K0 * BT := Nat.mul_le_mul_left K0 hLenT
  have hK0LS : K0 * Len ≤ K0 * BS := Nat.mul_le_mul_left K0 hLenS
  -- Guard test bounds
  have hFuel0 : (TM2Spec.comp (TM2Spec.pair rsFuel (TM2Spec.const recLoopStEnc natEnc 0)) tmNatEq).timeOf st ≤ 10 ^ 5 * Len ∧
      (TM2Spec.comp (TM2Spec.pair rsFuel (TM2Spec.const recLoopStEnc natEnc 0)) tmNatEq).spaceOf st ≤ 10 ^ 5 * Len := by
    have hc0 := th2_const_ts recLoopStEnc natEnc 0 st hIn (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero])
    have hp := th2_pair_ts rsFuel _ st P.hFuel.1 P.hFuel.2 hc0.1 hc0.2 hIn P.hFuelL (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero])
    have he := th2_comp_ts _ tmNatEq st hp.1 hp.2.1
      (show tmNatEq.timeOf _ ≤ 100 * Len by exact le_trans (tmNatEq_timeOf_le _) (by dsimp only; simp only [natEnc_length_zero]; have := P.hFuelL; omega))
      (show tmNatEq.spaceOf _ ≤ 100 * Len by exact le_trans (tmNatEq_spaceOf_le _) (by dsimp only; simp only [natEnc_length_zero]; have := P.hFuelL; omega))
      hIn hp.2.2 (show (boolBitEnc _).length ≤ 1 by simp [boolBitEnc])
    exact ⟨le_trans he.1 (by omega), le_trans he.2 (by omega)⟩
  have hTag0 : (TM2Spec.comp (TM2Spec.pair rsTag (TM2Spec.const recLoopStEnc natEnc 0)) tmNatEq).timeOf st ≤ 10 ^ 5 * Len ∧
      (TM2Spec.comp (TM2Spec.pair rsTag (TM2Spec.const recLoopStEnc natEnc 0)) tmNatEq).spaceOf st ≤ 10 ^ 5 * Len := by
    have hc0 := th2_const_ts recLoopStEnc natEnc 0 st hIn (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero])
    have hp := th2_pair_ts rsTag _ st P.hTag.1 P.hTag.2 hc0.1 hc0.2 hIn P.hTagL (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero])
    have he := th2_comp_ts _ tmNatEq st hp.1 hp.2.1
      (show tmNatEq.timeOf _ ≤ 100 * Len by exact le_trans (tmNatEq_timeOf_le _) (by dsimp only; simp only [natEnc_length_zero]; have := P.hTagL; omega))
      (show tmNatEq.spaceOf _ ≤ 100 * Len by exact le_trans (tmNatEq_spaceOf_le _) (by dsimp only; simp only [natEnc_length_zero]; have := P.hTagL; omega))
      hIn hp.2.2 (show (boolBitEnc _).length ≤ 1 by simp [boolBitEnc])
    exact ⟨le_trans he.1 (by omega), le_trans he.2 (by omega)⟩
  have hTag1 : (TM2Spec.comp (TM2Spec.pair rsTag (TM2Spec.const recLoopStEnc natEnc 1)) tmNatEq).timeOf st ≤ 10 ^ 5 * Len ∧
      (TM2Spec.comp (TM2Spec.pair rsTag (TM2Spec.const recLoopStEnc natEnc 1)) tmNatEq).spaceOf st ≤ 10 ^ 5 * Len := by
    have hc1 := th2_const_ts recLoopStEnc natEnc 1 st hIn (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
    have hp := th2_pair_ts rsTag _ st P.hTag.1 P.hTag.2 hc1.1 hc1.2 hIn P.hTagL (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
    have he := th2_comp_ts _ tmNatEq st hp.1 hp.2.1
      (show tmNatEq.timeOf _ ≤ 100 * Len by exact le_trans (tmNatEq_timeOf_le _) (by dsimp only; rw [natEnc_length_one]; have := P.hTagL; omega))
      (show tmNatEq.spaceOf _ ≤ 100 * Len by exact le_trans (tmNatEq_spaceOf_le _) (by dsimp only; rw [natEnc_length_one]; have := P.hTagL; omega))
      hIn hp.2.2 (show (boolBitEnc _).length ≤ 1 by simp [boolBitEnc])
    exact ⟨le_trans he.1 (by omega), le_trans he.2 (by omega)⟩
  have hStkE : (TM2Spec.comp rsMStk (tmListIsNil (listBitEnc natEnc))).timeOf st ≤ 10 ^ 5 * Len ∧
      (TM2Spec.comp rsMStk (tmListIsNil (listBitEnc natEnc))).spaceOf st ≤ 10 ^ 5 * Len := by
    have hc := th2_comp_ts rsMStk _ st P.hMStk.1 P.hMStk.2
      (show (tmListIsNil _).timeOf _ ≤ 10 * Len by exact le_trans (tmListIsNil_timeOf_le (listBitEnc natEnc) _) (by have := P.hMStkL; omega))
      (show (tmListIsNil _).spaceOf _ ≤ 10 * Len by exact le_trans (tmListIsNil_spaceOf_le (listBitEnc natEnc) _) (by have := P.hMStkL; omega))
      hIn P.hMStkL (show (boolBitEnc _).length ≤ 1 by simp [boolBitEnc])
    exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
  have hALe : (TM2Spec.comp (TM2Spec.pair rsA rsCurA) tmNatLe).timeOf st ≤ 10 ^ 8 * (K0 * Len) ∧
      (TM2Spec.comp (TM2Spec.pair rsA rsCurA) tmNatLe).spaceOf st ≤ 10 ^ 8 * (K0 * Len) := by
    have hp := th2_pair_ts rsA rsCurA st P.hA.1 P.hA.2 P.hCurA.1 P.hCurA.2 hIn P.hAL P.hCurAL
    have hc := th2_comp_ts _ tmNatLe st hp.1 hp.2.1
      (show tmNatLe.timeOf _ ≤ 100 * Len by exact le_trans (tmNatLe_timeOf_le _) (by dsimp only; have := P.hAL; have := P.hCurAL; omega))
      (show tmNatLe.spaceOf _ ≤ 100 * Len by exact le_trans (tmNatLe_spaceOf_le _) (by dsimp only; have := P.hAL; have := P.hCurAL; omega))
      hIn hp.2.2 (show (boolBitEnc _).length ≤ 1 by simp [boolBitEnc])
    exact ⟨le_trans hc.1 (by linarith only [P.hL_K0, h1L]), le_trans hc.2 (by linarith only [P.hL_K0, h1L])⟩
  have hNilOut : (TM2Spec.comp (tmListNil recLoopStEnc natEnc) (tmInr recLoopStEnc natListEnc)).timeOf st ≤ 100 * Len ∧
      (TM2Spec.comp (tmListNil recLoopStEnc natEnc) (tmInr recLoopStEnc natListEnc)).spaceOf st ≤ 100 * Len := by
    have hnil : (tmListNil recLoopStEnc natEnc).timeOf st ≤ 2 * Len + 5 ∧ (tmListNil recLoopStEnc natEnc).spaceOf st ≤ Len + 1 :=
      ⟨le_trans (tmListNil_timeOf_le _ _ st) (by omega), le_trans (tmListNil_spaceOf_le _ _ st) (by omega)⟩
    have hc := th2_comp_ts _ (tmInr recLoopStEnc natListEnc) st hnil.1 hnil.2
      (show (tmInr recLoopStEnc natListEnc).timeOf [] ≤ 10 by exact le_trans (tmInr_timeOf_le recLoopStEnc natListEnc []) (by simp [natListEnc, listBitEnc]))
      (show (tmInr recLoopStEnc natListEnc).spaceOf [] ≤ 10 by exact le_trans (tmInr_spaceOf_le recLoopStEnc natListEnc []) (by simp [natListEnc, listBitEnc]))
      hIn (show (listBitEnc natEnc []).length ≤ 0 by simp [listBitEnc])
      (show (sumBitEnc recLoopStEnc natListEnc (.inr [])).length ≤ 1 by simp [sumBitEnc, natListEnc, listBitEnc])
    exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
  -- Helper: split outer `cond` chain bottom-up cleanly using shared `let`s matching `tmRecStep`!
  let mFuel0 := TM2Spec.comp (TM2Spec.pair rsFuel (TM2Spec.const recLoopStEnc natEnc 0)) tmNatEq
  let mNilOut := TM2Spec.comp (tmListNil recLoopStEnc natEnc) (tmInr recLoopStEnc natListEnc)
  let mTag0 := TM2Spec.comp (TM2Spec.pair rsTag (TM2Spec.const recLoopStEnc natEnc 0)) tmNatEq
  let mTag1 := TM2Spec.comp (TM2Spec.pair rsTag (TM2Spec.const recLoopStEnc natEnc 1)) tmNatEq
  let mStkEmpty := TM2Spec.comp rsMStk (tmListIsNil (listBitEnc natEnc))
  let mALeCur := TM2Spec.comp (TM2Spec.pair rsA rsCurA) tmNatLe
  let mStep1 := TM2Spec.cond mStkEmpty mNilOut (TM2Spec.cond mALeCur (tmRecBranchDecode M) (tmRecBranchChild M))
  change (TM2Spec.cond mFuel0 mNilOut (TM2Spec.cond mTag0 (tmRecBranchCall M) (TM2Spec.cond mTag1 mStep1 (tmRecBranchRet M)))).timeOf st ≤ _ ∧
         (TM2Spec.cond mFuel0 mNilOut (TM2Spec.cond mTag0 (tmRecBranchCall M) (TM2Spec.cond mTag1 mStep1 (tmRecBranchRet M)))).spaceOf st ≤ _
  have hmT : 10 ^ 20 * K0 * BT = 10 ^ 20 * (K0 * BT) := by ring
  have hmS : 10 ^ 20 * K0 * BS = 10 ^ 20 * (K0 * BS) := by ring
  by_cases hf0 : st.1.1 = 0
  · refine re_cond_le hFuel0.1 hFuel0.2
      (tb := 100 * Len) (sb := 100 * Len)
      (by rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true hf0) h)]; exact hNilOut.1)
      (by rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true hf0) h)]; exact hNilOut.2)
      hIn hOutSum
      (by linarith only [hLenT, h1L, hK0BT, hmT])
      (by linarith only [hLenS, h1L, hK0BS, hmS])
  · have hOut1 := hOutSum
    unfold recStepFn at hOut1; dsimp only at hOut1
    rw [ite_eq_right_iff.mpr (fun h => absurd (of_decide_eq_true h) hf0)] at hOut1
    have hTag0Branch :
        (TM2Spec.cond mTag0 (tmRecBranchCall M) (TM2Spec.cond mTag1 mStep1 (tmRecBranchRet M))).timeOf st ≤ 10 ^ 19 * (K0 * BT) ∧
        (TM2Spec.cond mTag0 (tmRecBranchCall M) (TM2Spec.cond mTag1 mStep1 (tmRecBranchRet M))).spaceOf st ≤ 10 ^ 19 * (K0 * BS) := by
      by_cases ht0 : st.2.1.1.1 = 0
      · have hs : recStepFn st = .inl ((st.1.1 - 1, st.1.2), (recModeStep,
            let fr := recEvalLargeFn (st.1.2, st.2.1.1.2)
            (fr.1 :: st.2.2.1, (fr.2.1 :: st.2.2.2.1, fr.2.2 :: st.2.2.2.2)))) := by
          unfold recStepFn; dsimp only; simp only [hf0, ht0, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
        have hCall := tmRecBranchCall_ts M P hLenT hLenS
          (by dsimp only [outLen] at hOut; rw [hs] at hOut; exact hOut)
          (by dsimp only [BT, activeT, fuel, ctx, mode, stk]; simp only [hf0, ht0, ↓reduceIte]; exact Nat.le_add_right _ _)
          (by dsimp only [BS, activeS, fuel, ctx, mode, stk]; simp only [hf0, ht0, ↓reduceIte]; exact Nat.le_add_right _ _)
        refine re_cond_le hTag0.1 hTag0.2
          (tb := 10 ^ 16 * (K0 * BT)) (sb := 10 ^ 16 * (K0 * BS))
          (by rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true ht0) h)]; exact le_trans hCall.1 (by linarith only [hK0BT]))
          (by rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true ht0) h)]; exact le_trans hCall.2 (by linarith only [hK0BS]))
          hIn hOut1
          (by linarith only [hLenT, h1L, hK0BT])
          (by linarith only [hLenS, h1L, hK0BS])
      · have hOut2 := hOut1
        rw [ite_eq_right_iff.mpr (fun h => absurd (of_decide_eq_true h) ht0)] at hOut2
        have hTag1Branch :
            (TM2Spec.cond mTag1 mStep1 (tmRecBranchRet M)).timeOf st ≤ 4 * 10 ^ 18 * (K0 * BT) ∧
            (TM2Spec.cond mTag1 mStep1 (tmRecBranchRet M)).spaceOf st ≤ 4 * 10 ^ 18 * (K0 * BS) := by
          by_cases ht1 : st.2.1.1.1 = 1
          · have hOut3 := hOut2
            rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true ht1) h)] at hOut3
            have hM1Branch :
                mStep1.timeOf st ≤ 10 ^ 18 * (K0 * BT) ∧ mStep1.spaceOf st ≤ 10 ^ 18 * (K0 * BS) := by
              by_cases he : st.2.2.1.isEmpty = true
              · refine re_cond_le hStkE.1 hStkE.2
                  (tb := 100 * Len) (sb := 100 * Len)
                  (by rw [ite_eq_left_iff.mpr (fun h => absurd he h)]; exact hNilOut.1)
                  (by rw [ite_eq_left_iff.mpr (fun h => absurd he h)]; exact hNilOut.2)
                  hIn hOut3
                  (by linarith only [hLenT, h1L, hK0BT])
                  (by linarith only [hLenS, h1L, hK0BS])
              · have hOut4 := hOut3
                rw [ite_eq_right_iff.mpr (fun h => absurd h he)] at hOut4
                have he' : st.2.2.1.isEmpty = false := Bool.eq_false_iff.mpr he
                have h1b :
                    (TM2Spec.cond mALeCur (tmRecBranchDecode M) (tmRecBranchChild M)).timeOf st ≤ 3 * 10 ^ 17 * (K0 * BT) ∧
                    (TM2Spec.cond mALeCur (tmRecBranchDecode M) (tmRecBranchChild M)).spaceOf st ≤ 3 * 10 ^ 17 * (K0 * BS) := by
                  by_cases hle : metaA (st.2.2.1.headD []) ≤ metaCurA (st.2.2.1.headD [])
                  · have hs : recStepFn st = (if st.2.2.1.tail.isEmpty then
                        .inr (recDecodeFrameFn (st.1.2, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])), (st.2.2.2.1.headD [], st.2.2.2.2.headD []))))
                        else .inl ((st.1.1 - 1, st.1.2), (recModeRet (recDecodeFrameFn (st.1.2, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])), (st.2.2.2.1.headD [], st.2.2.2.2.headD [])))),
                          (st.2.2.1.tail, (st.2.2.2.1.tail, st.2.2.2.2.tail))))) := by
                      unfold recStepFn; dsimp only; simp only [hf0, ht1, Nat.one_ne_zero, he', hle, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
                    have hDec := tmRecBranchDecode_ts M P hLenT hLenS
                      (by dsimp only [outLen] at hOut; rw [hs] at hOut; split_ifs at hOut
                          · exact hOut
                          · exact le_trans (pairBitEnc_snd_mk_le _ _ _ _) (le_trans (pairBitEnc_fst_mk_le _ _ _ _) (le_trans (pairBitEnc_snd_mk_le _ _ _ _) hOut)))
                      (by dsimp only [BT, activeT, fuel, ctx, mode, stk]; simp only [hf0, ht1, Nat.one_ne_zero, he', hle, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_add_right _ _)
                      (by dsimp only [BS, activeS, fuel, ctx, mode, stk]; simp only [hf0, ht1, Nat.one_ne_zero, he', hle, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_add_right _ _)
                    refine re_cond_le hALe.1 hALe.2
                      (tb := 10 ^ 16 * (K0 * BT)) (sb := 10 ^ 16 * (K0 * BS))
                      (by rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true hle) h)]; exact le_trans hDec.1 (by linarith only [hK0BT]))
                      (by rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true hle) h)]; exact le_trans hDec.2 (by linarith only [hK0BS]))
                      hIn hOut4
                      (by linarith only [hK0LT, hLenT, h1L, hK0BT])
                      (by linarith only [hK0LS, hLenS, h1L, hK0BS])
                  · have hActChildT : activeT =
                        (let ch := thm1ChildInterval (2 * (st.1.2.1.1.B2 * st.1.2.1.1.W3)) (metaX (st.2.2.1.headD [])) (metaL (st.2.2.1.headD [])) (metaCurA (st.2.2.1.headD []))
                         let baseT := (tmNatMul M).timeOf (st.1.2.1.1.B2, st.1.2.1.1.W3) +
                           (tmThm1ChildInterval M).timeOf ((2 * (st.1.2.1.1.B2 * st.1.2.1.1.W3), metaCurA (st.2.2.1.headD [])),
                             (metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])))
                         if ch.1 + ch.2 ≤ 2 * st.1.2.1.1.L0 then
                           baseT + (tmRecExtractXor M).timeOf ((st.1.2.1.1, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])), metaCurA (st.2.2.1.headD []))), (st.2.2.2.1.headD [], st.1.2.2.2))
                         else baseT + (tmNatMul M).timeOf (metaM (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []))) := by
                      dsimp only [activeT, fuel, ctx, mode, stk]; simp only [hf0, ht1, Nat.one_ne_zero, he', hle, Bool.false_eq_true, ↓reduceIte]
                    have hActChildS : activeS =
                        (let ch := thm1ChildInterval (2 * (st.1.2.1.1.B2 * st.1.2.1.1.W3)) (metaX (st.2.2.1.headD [])) (metaL (st.2.2.1.headD [])) (metaCurA (st.2.2.1.headD []))
                         let baseS := (tmNatMul M).spaceOf (st.1.2.1.1.B2, st.1.2.1.1.W3) +
                           (tmThm1ChildInterval M).spaceOf ((2 * (st.1.2.1.1.B2 * st.1.2.1.1.W3), metaCurA (st.2.2.1.headD [])),
                             (metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])))
                         if ch.1 + ch.2 ≤ 2 * st.1.2.1.1.L0 then
                           baseS + (tmRecExtractXor M).spaceOf ((st.1.2.1.1, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])), metaCurA (st.2.2.1.headD []))), (st.2.2.2.1.headD [], st.1.2.2.2))
                         else baseS + (tmNatMul M).spaceOf (metaM (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []))) := by
                      dsimp only [activeS, fuel, ctx, mode, stk]; simp only [hf0, ht1, Nat.one_ne_zero, he', hle, Bool.false_eq_true, ↓reduceIte]
                    have hBT_eq : BT = activeT + Len := rfl
                    have hBS_eq : BS = activeS + Len := rfl
                    have hCh := tmRecBranchChild_ts M P hLenT hLenS
                      (by rw [hBT_eq, hActChildT]; dsimp only; split_ifs <;> linarith only [])
                      (by rw [hBS_eq, hActChildS]; dsimp only; split_ifs <;> linarith only [])
                      (by rw [hBT_eq, hActChildT]; dsimp only; split_ifs <;> linarith only [])
                      (by rw [hBS_eq, hActChildS]; dsimp only; split_ifs <;> linarith only [])
                      (by dsimp only; split_ifs with hbase
                          · refine ⟨?_, ?_, ?_⟩
                            · dsimp only [outLen] at hOut
                              have hs : recStepFn st = .inl ((st.1.1 - 1, st.1.2), (recModeStep,
                                  ([metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD []), metaM (st.2.2.1.headD []),
                                    metaA (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []) + 2] :: st.2.2.1.tail,
                                   (recExtractXorFn ((st.1.2.1.1, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])),
                                     metaCurA (st.2.2.1.headD []))), (st.2.2.2.1.headD [], st.1.2.2.2)) :: st.2.2.2.1.tail,
                                    st.2.2.2.2.headD [] :: st.2.2.2.2.tail)))) := by
                                unfold recStepFn; dsimp only; simp only [hf0, ht1, Nat.one_ne_zero, he', hle, hbase, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
                              rw [hs] at hOut
                              have h1 : (listBitEnc flatSyndromeTapeEnc (recExtractXorFn ((st.1.2.1.1, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])),
                                  metaCurA (st.2.2.1.headD []))), (st.2.2.2.1.headD [], st.1.2.2.2)) :: st.2.2.2.1.tail)).length ≤ Len :=
                                le_trans (pairBitEnc_fst_mk_le _ _ _ _) (le_trans (pairBitEnc_snd_mk_le _ _ _ _) (le_trans (pairBitEnc_snd_mk_le _ _ _ _) (le_trans (pairBitEnc_snd_mk_le _ _ _ _) hOut)))
                              exact le_trans (listBitEnc_cons_head_le _ _ _) h1
                            · rw [hBT_eq, hActChildT]; dsimp only; simp only [hbase, ↓reduceIte]; linarith only []
                            · rw [hBS_eq, hActChildS]; dsimp only; simp only [hbase, ↓reduceIte]; linarith only []
                          · exact ⟨by rw [hBT_eq, hActChildT]; dsimp only; simp only [hbase, ↓reduceIte]; linarith only [],
                                   by rw [hBS_eq, hActChildS]; dsimp only; simp only [hbase, ↓reduceIte]; linarith only []⟩)
                    refine re_cond_le hALe.1 hALe.2
                      (tb := 10 ^ 16 * (K0 * BT)) (sb := 10 ^ 16 * (K0 * BS))
                      (by rw [ite_eq_right_iff.mpr (fun h => absurd (of_decide_eq_true h) hle)]; exact hCh.1)
                      (by rw [ite_eq_right_iff.mpr (fun h => absurd (of_decide_eq_true h) hle)]; exact hCh.2)
                      hIn hOut4
                      (by linarith only [hK0LT, hLenT, h1L, hK0BT])
                      (by linarith only [hK0LS, hLenS, h1L, hK0BS])
                refine re_cond_le hStkE.1 hStkE.2
                  (tb := 3 * 10 ^ 17 * (K0 * BT)) (sb := 3 * 10 ^ 17 * (K0 * BS))
                  (by rw [ite_eq_right_iff.mpr (fun h => absurd h he)]; exact h1b.1)
                  (by rw [ite_eq_right_iff.mpr (fun h => absurd h he)]; exact h1b.2)
                  hIn hOut3
                  (by linarith only [hLenT, h1L, hK0BT])
                  (by linarith only [hLenS, h1L, hK0BS])
            refine re_cond_le hTag1.1 hTag1.2
              (tb := 10 ^ 18 * (K0 * BT)) (sb := 10 ^ 18 * (K0 * BS))
              (by rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true ht1) h)]; exact hM1Branch.1)
              (by rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true ht1) h)]; exact hM1Branch.2)
              hIn hOut2
              (by linarith only [hLenT, h1L, hK0BT])
              (by linarith only [hLenS, h1L, hK0BS])
          · have hRet := tmRecBranchRet_ts M P hLenT hLenS
              (by by_cases he : st.2.2.1.isEmpty = true
                  · simp only [he, ↓reduceIte]
                  · have he' : st.2.2.1.isEmpty = false := Bool.eq_false_iff.mpr he
                    simp only [he', Bool.false_eq_true, ↓reduceIte]
                    refine ⟨?_, ?_, ?_⟩
                    · dsimp only [outLen] at hOut
                      have hs : recStepFn st = .inl ((st.1.1 - 1, st.1.2), (recModeStep,
                          ([metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD []), metaM (st.2.2.1.headD []),
                            metaA (st.2.2.1.headD []), metaCurA (st.2.2.1.headD []) + 2] :: st.2.2.1.tail,
                           (recExtractXorFn ((st.1.2.1.1, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])),
                             metaCurA (st.2.2.1.headD []))), (st.2.2.2.1.headD [], st.2.1.2)) :: st.2.2.2.1.tail,
                            st.2.2.2.2.headD [] :: st.2.2.2.2.tail)))) := by
                        unfold recStepFn; dsimp only; simp only [hf0, ht0, ht1, he', decide_false, Bool.false_eq_true, ↓reduceIte]
                      rw [hs] at hOut
                      have h1 : (listBitEnc flatSyndromeTapeEnc (recExtractXorFn ((st.1.2.1.1, ((metaX (st.2.2.1.headD []), metaL (st.2.2.1.headD [])),
                          metaCurA (st.2.2.1.headD []))), (st.2.2.2.1.headD [], st.2.1.2)) :: st.2.2.2.1.tail)).length ≤ Len :=
                        le_trans (pairBitEnc_fst_mk_le _ _ _ _) (le_trans (pairBitEnc_snd_mk_le _ _ _ _) (le_trans (pairBitEnc_snd_mk_le _ _ _ _) (le_trans (pairBitEnc_snd_mk_le _ _ _ _) hOut)))
                      exact le_trans (listBitEnc_cons_head_le _ _ _) h1
                    · dsimp only [BT, activeT, fuel, ctx, mode, stk]; simp only [hf0, ht0, ht1, he', Bool.false_eq_true, ↓reduceIte]; exact Nat.le_add_right _ _
                    · dsimp only [BS, activeS, fuel, ctx, mode, stk]; simp only [hf0, ht0, ht1, he', Bool.false_eq_true, ↓reduceIte]; exact Nat.le_add_right _ _)
            refine re_cond_le hTag1.1 hTag1.2
              (tb := 10 ^ 16 * (K0 * BT)) (sb := 10 ^ 16 * (K0 * BS))
              (by rw [ite_eq_right_iff.mpr (fun h => absurd (of_decide_eq_true h) ht1)]; exact hRet.1)
              (by rw [ite_eq_right_iff.mpr (fun h => absurd (of_decide_eq_true h) ht1)]; exact hRet.2)
              hIn hOut2
              (by linarith only [hLenT, h1L, hK0BT])
              (by linarith only [hLenS, h1L, hK0BS])
        refine re_cond_le hTag0.1 hTag0.2
          (tb := 4 * 10 ^ 18 * (K0 * BT)) (sb := 4 * 10 ^ 18 * (K0 * BS))
          (by rw [ite_eq_right_iff.mpr (fun h => absurd (of_decide_eq_true h) ht0)]; exact hTag1Branch.1)
          (by rw [ite_eq_right_iff.mpr (fun h => absurd (of_decide_eq_true h) ht0)]; exact hTag1Branch.2)
          hIn hOut1
          (by linarith only [hLenT, h1L, hK0BT])
          (by linarith only [hLenS, h1L, hK0BS])
    refine re_cond_le hFuel0.1 hFuel0.2
      (tb := 10 ^ 19 * (K0 * BT)) (sb := 10 ^ 19 * (K0 * BS))
      (by rw [ite_eq_right_iff.mpr (fun h => absurd (of_decide_eq_true h) hf0)]; exact hTag0Branch.1)
      (by rw [ite_eq_right_iff.mpr (fun h => absurd (of_decide_eq_true h) hf0)]; exact hTag0Branch.2)
      hIn hOutSum
      (by linarith only [hLenT, h1L, hK0BT, hmT])
      (by linarith only [hLenS, h1L, hK0BS, hmS])

attribute [irreducible] tmRecStep

/-! ## Section 4: Fuel-Bounded `TM2Spec.loop` & Root Machine `tmRecElim M` -/

/-- Single-step `TM2Spec.loop` time charge for `tmRecStep M`. -/
noncomputable abbrev recStepCostT (M : MulSpec) (st : RecLoopSt) : ℕ :=
  2 * (tmRecStep M).timeOf st + 4 * (recLoopStEnc st).length +
  4 * (match recStepFn st with | .inl st' => (recLoopStEnc st').length | .inr gs => (natListEnc gs).length) + 12

/-- Single-step `TM2Spec.loop` space charge for `tmRecStep M`. -/
noncomputable abbrev recStepCostS (M : MulSpec) (st : RecLoopSt) : ℕ :=
  max ((tmRecStep M).spaceOf st) (max (recLoopStEnc st).length
    (match recStepFn st with | .inl st' => (recLoopStEnc st').length | .inr gs => (natListEnc gs).length))

/-- Fuel-indexed pure execution of `recStepFn`. -/
def recLoopRunAux : ℕ → RecLoopSt → List ℕ
  | 0, st => match recStepFn st with | .inr gs => gs | .inl _ => []
  | n + 1, st => match recStepFn st with | .inr gs => gs | .inl st' => recLoopRunAux n st'

/-- Fuel-indexed total `TM2Spec.loop` time of `tmRecStep M`. -/
noncomputable def recLoopTimeAux (M : MulSpec) : ℕ → RecLoopSt → ℕ
  | 0, st => recStepCostT M st
  | n + 1, st => match recStepFn st with
    | .inr _ => recStepCostT M st
    | .inl st' => recStepCostT M st + recLoopTimeAux M n st'

/-- Fuel-indexed peak `TM2Spec.loop` space of `tmRecStep M`. -/
noncomputable def recLoopSpaceAux (M : MulSpec) : ℕ → RecLoopSt → ℕ
  | 0, st => recStepCostS M st
  | n + 1, st => match recStepFn st with
    | .inr _ => recStepCostS M st
    | .inl st' => max (recStepCostS M st) (recLoopSpaceAux M n st')

lemma recLoopAux_irrel (M : MulSpec) :
    ∀ n m (st : RecLoopSt), st.1.1 ≤ n → st.1.1 ≤ m →
      recLoopRunAux n st = recLoopRunAux m st ∧
      recLoopTimeAux M n st = recLoopTimeAux M m st ∧
      recLoopSpaceAux M n st = recLoopSpaceAux M m st := by
  intro n
  induction n with
  | zero =>
    intro m st hn hm
    have hf0 : st.1.1 = 0 := by omega
    have hstep : recStepFn st = .inr [] := by unfold recStepFn; dsimp only; simp [hf0]
    cases m <;> simp [recLoopRunAux, recLoopTimeAux, recLoopSpaceAux, hstep]
  | succ n ih =>
    intro m st hn hm
    cases hst : recStepFn st with
    | inr gs => cases m <;> simp [recLoopRunAux, recLoopTimeAux, recLoopSpaceAux, hst]
    | inl st' =>
      have hlt : st'.1.1 < st.1.1 := recStepFn_fuel_decr hst
      cases m with
      | zero => omega
      | succ m =>
        have hrec := ih m st' (by omega) (by omega)
        simp [recLoopRunAux, recLoopTimeAux, recLoopSpaceAux, hst, hrec.1, hrec.2.1, hrec.2.2]

/-- Canonical pure result of running `recStepFn` until halting. -/
def recLoopRun (st : RecLoopSt) : List ℕ := recLoopRunAux st.1.1 st

/-- Canonical exact `TM2Spec.loop` time of `tmRecStep M` starting from `st`. -/
noncomputable def recLoopTime (M : MulSpec) (st : RecLoopSt) : ℕ := recLoopTimeAux M st.1.1 st

/-- Canonical exact `TM2Spec.loop` peak space of `tmRecStep M` starting from `st`. -/
noncomputable def recLoopSpace (M : MulSpec) (st : RecLoopSt) : ℕ := recLoopSpaceAux M st.1.1 st

lemma recLoop_eq_inr (M : MulSpec) {st : RecLoopSt} {gs : List ℕ} (h : recStepFn st = .inr gs) :
    recLoopRun st = gs ∧ recLoopTime M st = recStepCostT M st ∧ recLoopSpace M st = recStepCostS M st := by
  unfold recLoopRun recLoopTime recLoopSpace
  cases st.1.1 <;> simp [recLoopRunAux, recLoopTimeAux, recLoopSpaceAux, h]

lemma recLoop_eq_inl (M : MulSpec) {st st' : RecLoopSt} (h : recStepFn st = .inl st') :
    recLoopRun st = recLoopRun st' ∧
    recLoopTime M st = recStepCostT M st + recLoopTime M st' ∧
    recLoopSpace M st = max (recStepCostS M st) (recLoopSpace M st') := by
  have hlt : st'.1.1 < st.1.1 := recStepFn_fuel_decr h
  unfold recLoopRun recLoopTime recLoopSpace
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show st.1.1 ≠ 0 by omega)
  rw [hk]
  simp only [recLoopRunAux, recLoopTimeAux, recLoopSpaceAux, h]
  have hir := recLoopAux_irrel M k st'.1.1 st' (by omega) le_rfl
  exact ⟨hir.1, congrArg _ hir.2.1, congrArg _ hir.2.2⟩

lemma recLoopTrace (M : MulSpec) (st : RecLoopSt) :
    LoopTrace recStepFn (fun x => recStepCostT M x) (fun x => recStepCostS M x)
      st (recLoopRun st) (recLoopTime M st) (recLoopSpace M st) := by
  have haux : ∀ n (x : RecLoopSt), x.1.1 ≤ n →
      LoopTrace recStepFn (fun z => recStepCostT M z) (fun z => recStepCostS M z)
        x (recLoopRun x) (recLoopTime M x) (recLoopSpace M x) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hstep : recStepFn x = .inr [] := by unfold recStepFn; dsimp only; simp [show x.1.1 = 0 by omega]
      obtain ⟨hr, ht, hs⟩ := recLoop_eq_inr M hstep
      rw [hr, ht, hs]; exact LoopTrace.done hstep
    | succ n ih =>
      intro x hx
      cases hstep : recStepFn x with
      | inr gs =>
        obtain ⟨hr, ht, hs⟩ := recLoop_eq_inr M hstep
        rw [hr, ht, hs]; exact LoopTrace.done hstep
      | inl x' =>
        have hlt : x'.1.1 < x.1.1 := recStepFn_fuel_decr hstep
        obtain ⟨hr, ht, hs⟩ := recLoop_eq_inl M hstep
        rw [hr, ht, hs]; exact LoopTrace.more hstep (ih x' (by omega))
  exact haux st.1.1 st le_rfl

/-- Deterministic `FinTM2` explicit-stack recursive elimination loop machine. -/
noncomputable def tmRecLoop (M : MulSpec) : TM2Spec recLoopStEnc natListEnc recLoopRun :=
  tmLoopBounded recLoopRun (tmRecStep M) (recLoopTime M) (recLoopSpace M) (fun st =>
    ⟨recLoopTime M st, recLoopSpace M st, le_rfl, le_rfl, by
      convert recLoopTrace M st using 1
      · funext x; dsimp only [recStepCostT]; cases recStepFn x <;> rfl
      · funext x; dsimp only [recStepCostS]; cases recStepFn x <;> rfl⟩)

/-- Root initial state for segment `s`: `fuel = 16 * p.K + 16`, `CALL (s * p.L0, p.L0, 1)`. -/
def recRootInit (q : RecRootIn) : RecLoopSt :=
  let ctx := q.1; let s := q.2; let p := ctx.1.1
  ((16 * p.K + 16, ctx), (recModeCall (s * p.L0) p.L0 1, recStkEmpty))

/-- Pure root recursive elimination function for segment `s`. -/
def recRootFn (q : RecRootIn) : List ℕ := recLoopRun (recRootInit q)

private noncomputable def riFuel : TM2Spec recRootInEnc natEnc (fun q => 16 * q.1.1.1.K + 16) :=
  let mCtx := TM2Spec.fst recCtxEnc natEnc
  let mP := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.fst _ _)) (TM2Spec.fst _ _)
  let mK := TM2Spec.comp mP tmSpK
  let mK2 := TM2Spec.comp (TM2Spec.pair mK mK) tmNatAdd
  let mK4 := TM2Spec.comp (TM2Spec.pair mK2 mK2) tmNatAdd
  let mK8 := TM2Spec.comp (TM2Spec.pair mK4 mK4) tmNatAdd
  let mK16 := TM2Spec.comp (TM2Spec.pair mK8 mK8) tmNatAdd
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mK16 (TM2Spec.const recRootInEnc natEnc 16)) tmNatAdd) (fun q => by
    dsimp only; ring)

private lemma riFuel_bounds :
    ∃ C : ℕ, ∀ q : RecRootIn,
      let Len := (recRootInEnc q).length + 1
      riFuel.timeOf q ≤ C * Len ∧ riFuel.spaceOf q ≤ C * Len ∧
      (natEnc (16 * q.1.1.1.K + 16)).length ≤ C * Len := by
  obtain ⟨Ck, hCk⟩ := re_isLinM_ts tmSpK isLinM_tmSpK
  set C0 := Ck + 10
  refine ⟨10 ^ 10 * C0, fun q => ?_⟩
  intro Len
  set ctx := q.1; set p := ctx.1.1
  have hIn : (recRootInEnc q).length ≤ Len := by dsimp only [Len]; omega
  have h1L : 1 ≤ Len := by dsimp only [Len]; omega
  have hLC0 : Len ≤ C0 * Len := Nat.le_mul_of_pos_left _ (by dsimp only [C0]; omega)
  have hCtxL : (recCtxEnc ctx).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q) hIn
  have hPHpL : (pairBitEnc paramsEnc (listBitEnc natEnc) ctx.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ ctx) hCtxL
  have hPL : (paramsEnc p).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ ctx.1) hPHpL
  let mCtx := TM2Spec.fst recCtxEnc natEnc
  let mP := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.fst _ _)) (TM2Spec.fst _ _)
  let mK := TM2Spec.comp mP tmSpK
  let mK2 := TM2Spec.comp (TM2Spec.pair mK mK) tmNatAdd
  let mK4 := TM2Spec.comp (TM2Spec.pair mK2 mK2) tmNatAdd
  let mK8 := TM2Spec.comp (TM2Spec.pair mK4 mK4) tmNatAdd
  let mK16 := TM2Spec.comp (TM2Spec.pair mK8 mK8) tmNatAdd
  have hmCtx := th2_fst_ts recCtxEnc natEnc q hIn
  have hmPHp := th2_comp_ts mCtx (TM2Spec.fst _ _) q hmCtx.1 hmCtx.2 (th2_fst_ts _ _ ctx hCtxL).1 (th2_fst_ts _ _ ctx hCtxL).2 hIn hCtxL hPHpL
  have hmP := th2_comp_ts (TM2Spec.comp mCtx (TM2Spec.fst _ _)) (TM2Spec.fst _ _) q hmPHp.1 hmPHp.2 (th2_fst_ts _ _ ctx.1 hPHpL).1 (th2_fst_ts _ _ ctx.1 hPHpL).2 hIn hPHpL hPL
  have hK_lin := hCk p
  have hKL : (natEnc p.K).length ≤ 2 * (C0 * Len) := by
    have := Nat.mul_le_mul (show Ck ≤ C0 by dsimp only [C0]; omega) (show (paramsEnc p).length + 1 ≤ 2 * Len by linarith only [hPL, h1L])
    exact le_trans hK_lin.2.2 (le_trans this (le_of_eq (by ring)))
  have hmK := th2_comp_ts mP tmSpK q hmP.1 hmP.2
    (show tmSpK.timeOf p ≤ 2 * (C0 * Len) by have := Nat.mul_le_mul (show Ck ≤ C0 by dsimp only [C0]; omega) (show (paramsEnc p).length + 1 ≤ 2 * Len by linarith only [hPL, h1L]); exact le_trans hK_lin.1 (by linarith only [this, show C0 * (2 * Len) = 2 * (C0 * Len) by ring]))
    (show tmSpK.spaceOf p ≤ 2 * (C0 * Len) by have := Nat.mul_le_mul (show Ck ≤ C0 by dsimp only [C0]; omega) (show (paramsEnc p).length + 1 ≤ 2 * Len by linarith only [hPL, h1L]); exact le_trans hK_lin.2.1 (by linarith only [this, show C0 * (2 * Len) = 2 * (C0 * Len) by ring]))
    hIn hPL hKL
  have hK2L : (natEnc (p.K + p.K)).length ≤ 5 * (C0 * Len) :=
    le_trans (natEnc_length_add_le _ _) (by rw [max_self]; linarith only [hKL, hLC0, h1L])
  have hK4L : (natEnc ((p.K + p.K) + (p.K + p.K))).length ≤ 11 * (C0 * Len) :=
    le_trans (natEnc_length_add_le _ _) (by rw [max_self]; linarith only [hK2L, hLC0, h1L])
  have hK8L : (natEnc (((p.K + p.K) + (p.K + p.K)) + ((p.K + p.K) + (p.K + p.K)))).length ≤ 23 * (C0 * Len) :=
    le_trans (natEnc_length_add_le _ _) (by rw [max_self]; linarith only [hK4L, hLC0, h1L])
  have hK16L : (natEnc ((((p.K + p.K) + (p.K + p.K)) + ((p.K + p.K) + (p.K + p.K))) +
      (((p.K + p.K) + (p.K + p.K)) + ((p.K + p.K) + (p.K + p.K))))).length ≤ 47 * (C0 * Len) :=
    le_trans (natEnc_length_add_le _ _) (by rw [max_self]; linarith only [hK8L, hLC0, h1L])
  have h16L : (natEnc 16).length ≤ 6 := by decide
  have hFuelL : (natEnc ((((p.K + p.K) + (p.K + p.K)) + ((p.K + p.K) + (p.K + p.K))) +
      (((p.K + p.K) + (p.K + p.K)) + ((p.K + p.K) + (p.K + p.K))) + 16)).length ≤ 50 * (C0 * Len) :=
    le_trans (natEnc_length_add_le _ _) (by
      have := max_le hK16L (show (natEnc 16).length ≤ 47 * (C0 * Len) by linarith only [h16L, hLC0, h1L])
      linarith only [this, hLC0, h1L])
  have hpK2 := th2_pair_ts mK mK q hmK.1 hmK.2 hmK.1 hmK.2 hIn hKL hKL
  have hmK2_0 := th2_comp_ts (TM2Spec.pair mK mK) tmNatAdd q hpK2.1 hpK2.2.1
    (show tmNatAdd.timeOf _ ≤ 100 * (C0 * Len) by exact le_trans (tmNatAdd_timeOf_le _) (by dsimp only; linarith only [hKL, hLC0, h1L]))
    (show tmNatAdd.spaceOf _ ≤ 100 * (C0 * Len) by exact le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; linarith only [hKL, hLC0, h1L])) hIn hpK2.2.2 hK2L
  have hmK2T : mK2.timeOf q ≤ 10 ^ 5 * (C0 * Len) := le_trans hmK2_0.1 (by linarith only [hLC0, h1L])
  have hmK2S : mK2.spaceOf q ≤ 10 ^ 5 * (C0 * Len) := le_trans hmK2_0.2 (by linarith only [hLC0, h1L])
  have hpK4 := th2_pair_ts mK2 mK2 q hmK2T hmK2S hmK2T hmK2S hIn hK2L hK2L
  have hmK4_0 := th2_comp_ts (TM2Spec.pair mK2 mK2) tmNatAdd q hpK4.1 hpK4.2.1
    (show tmNatAdd.timeOf _ ≤ 200 * (C0 * Len) by exact le_trans (tmNatAdd_timeOf_le _) (by dsimp only; linarith only [hK2L, hLC0, h1L]))
    (show tmNatAdd.spaceOf _ ≤ 200 * (C0 * Len) by exact le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; linarith only [hK2L, hLC0, h1L])) hIn hpK4.2.2 hK4L
  have hmK4T : mK4.timeOf q ≤ 2 * 10 ^ 6 * (C0 * Len) := le_trans hmK4_0.1 (by linarith only [hLC0, h1L])
  have hmK4S : mK4.spaceOf q ≤ 2 * 10 ^ 6 * (C0 * Len) := le_trans hmK4_0.2 (by linarith only [hLC0, h1L])
  have hpK8 := th2_pair_ts mK4 mK4 q hmK4T hmK4S hmK4T hmK4S hIn hK4L hK4L
  have hmK8_0 := th2_comp_ts (TM2Spec.pair mK4 mK4) tmNatAdd q hpK8.1 hpK8.2.1
    (show tmNatAdd.timeOf _ ≤ 400 * (C0 * Len) by exact le_trans (tmNatAdd_timeOf_le _) (by dsimp only; linarith only [hK4L, hLC0, h1L]))
    (show tmNatAdd.spaceOf _ ≤ 400 * (C0 * Len) by exact le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; linarith only [hK4L, hLC0, h1L])) hIn hpK8.2.2 hK8L
  have hmK8T : mK8.timeOf q ≤ 4 * 10 ^ 7 * (C0 * Len) := le_trans hmK8_0.1 (by linarith only [hLC0, h1L])
  have hmK8S : mK8.spaceOf q ≤ 4 * 10 ^ 7 * (C0 * Len) := le_trans hmK8_0.2 (by linarith only [hLC0, h1L])
  have hpK16 := th2_pair_ts mK8 mK8 q hmK8T hmK8S hmK8T hmK8S hIn hK8L hK8L
  have hmK16_0 := th2_comp_ts (TM2Spec.pair mK8 mK8) tmNatAdd q hpK16.1 hpK16.2.1
    (show tmNatAdd.timeOf _ ≤ 1000 * (C0 * Len) by exact le_trans (tmNatAdd_timeOf_le _) (by dsimp only; linarith only [hK8L, hLC0, h1L]))
    (show tmNatAdd.spaceOf _ ≤ 1000 * (C0 * Len) by exact le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; linarith only [hK8L, hLC0, h1L])) hIn hpK16.2.2 hK16L
  have hmK16T : mK16.timeOf q ≤ 8 * 10 ^ 8 * (C0 * Len) := le_trans hmK16_0.1 (by linarith only [hLC0, h1L])
  have hmK16S : mK16.spaceOf q ≤ 8 * 10 ^ 8 * (C0 * Len) := le_trans hmK16_0.2 (by linarith only [hLC0, h1L])
  have hc16 := th2_const_ts recRootInEnc natEnc 16 q hIn h16L
  have hpF := th2_pair_ts mK16 (TM2Spec.const recRootInEnc natEnc 16) q hmK16T hmK16S hc16.1 hc16.2 hIn hK16L h16L
  have hmFuel_0 := th2_comp_ts (TM2Spec.pair mK16 (TM2Spec.const recRootInEnc natEnc 16)) tmNatAdd q hpF.1 hpF.2.1
    (show tmNatAdd.timeOf _ ≤ 1000 * (C0 * Len) by exact le_trans (tmNatAdd_timeOf_le _) (by dsimp only; linarith only [hK16L, h16L, hLC0, h1L]))
    (show tmNatAdd.spaceOf _ ≤ 1000 * (C0 * Len) by exact le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; linarith only [hK16L, h16L, hLC0, h1L]))
    hIn hpF.2.2 hFuelL
  have h16eq : ((((p.K + p.K) + (p.K + p.K)) + ((p.K + p.K) + (p.K + p.K))) +
      (((p.K + p.K) + (p.K + p.K)) + ((p.K + p.K) + (p.K + p.K)))) + 16 = 16 * p.K + 16 := by ring
  have hmR : 10 ^ 10 * C0 * Len = 10 ^ 10 * (C0 * Len) := by ring
  change (TM2Spec.comp (TM2Spec.pair mK16 (TM2Spec.const recRootInEnc natEnc 16)) tmNatAdd).timeOf q ≤ _ ∧
         (TM2Spec.comp (TM2Spec.pair mK16 (TM2Spec.const recRootInEnc natEnc 16)) tmNatAdd).spaceOf q ≤ _ ∧ _
  refine ⟨le_trans hmFuel_0.1 (by linarith only [hLC0, h1L, hmR]),
          le_trans hmFuel_0.2 (by linarith only [hLC0, h1L, hmR]),
          ?_⟩
  rw [← h16eq]; exact le_trans hFuelL (by linarith only [hLC0, h1L, hmR])

attribute [irreducible] riFuel

private noncomputable def tmRecRootInit (M : MulSpec) :
    TM2Spec recRootInEnc recLoopStEnc recRootInit :=
  let mCtx := TM2Spec.fst recCtxEnc natEnc
  let mS := TM2Spec.snd recCtxEnc natEnc
  let mP := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.fst _ _)) (TM2Spec.fst _ _)
  let mL0 := TM2Spec.comp mP tmSpL0
  let mX0 := TM2Spec.comp (TM2Spec.pair mS mL0) (tmNatMul M)
  let mCallArg := TM2Spec.pair (TM2Spec.pair mX0 mL0) (TM2Spec.const recRootInEnc natEnc 1)
  let mMode := TM2Spec.pair (TM2Spec.pair (TM2Spec.const recRootInEnc natEnc 0) mCallArg) (tmListNil recRootInEnc natEnc)
  let mStk := TM2Spec.const recRootInEnc recStkEnc recStkEmpty
  tmSpecCongr (TM2Spec.pair (TM2Spec.pair riFuel mCtx) (TM2Spec.pair mMode mStk)) (fun _ => rfl)

/-- **Top-level deterministic `FinTM2` recursive elimination machine `tmRecElim M`**:
given `(ctx, s)`, executes `Rec(s * p.L0, p.L0, 1)` on an explicit bounded-depth stack and returns
the certified gap-encoded prime stream for `[s * p.L0, (s + 1) * p.L0)`. -/
noncomputable def tmRecElim (M : MulSpec) : TM2Spec recRootInEnc natListEnc recRootFn :=
  tmSpecCongr (TM2Spec.comp (tmRecRootInit M) (tmRecLoop M)) (fun _ => rfl)

theorem tmRecElim_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ q : RecRootIn,
      let st0 := recRootInit q
      let Len := (recRootInEnc q).length + (natListEnc (recRootFn q)).length + 1
      (tmRecElim M).timeOf q ≤
        C * ((tmNatMul M).timeOf (q.2, q.1.1.1.L0) + recLoopTime M st0 + Len) ∧
      (tmRecElim M).spaceOf q ≤
        C * ((tmNatMul M).spaceOf (q.2, q.1.1.1.L0) + recLoopSpace M st0 + Len) := by
  obtain ⟨Cf, hCf⟩ := riFuel_bounds
  obtain ⟨Cl0, hCl0⟩ := re_isLinM_ts tmSpL0 isLinM_tmSpL0
  set C0 := Cf + Cl0 + 10
  refine ⟨10 ^ 13 * C0, fun q => ?_⟩
  intro st0 Len
  set ctx := q.1; set s := q.2; set p := ctx.1.1
  have hIn : (recRootInEnc q).length ≤ Len := by dsimp only [Len]; omega
  have hOut : (natListEnc (recRootFn q)).length ≤ Len := by dsimp only [Len]; omega
  have h1L : 1 ≤ Len := by dsimp only [Len]; omega
  have hC0 : 10 ≤ C0 := by dsimp only [C0]; omega
  have hLC0 : Len ≤ C0 * Len := Nat.le_mul_of_pos_left _ (by omega)
  have hCtxL : (recCtxEnc ctx).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ q) hIn
  have hSL : (natEnc s).length ≤ Len := le_trans (pairBitEnc_snd_le _ _ q) hIn
  have hPHpL : (pairBitEnc paramsEnc (listBitEnc natEnc) ctx.1).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ ctx) hCtxL
  have hPL : (paramsEnc p).length ≤ Len := le_trans (pairBitEnc_fst_le _ _ ctx.1) hPHpL
  have hmCtx := th2_fst_ts _ _ q hIn
  have hmS := th2_snd_ts _ _ q hIn
  have hmPHp := th2_comp_ts _ (TM2Spec.fst _ _) q hmCtx.1 hmCtx.2 (th2_fst_ts _ _ ctx hCtxL).1 (th2_fst_ts _ _ ctx hCtxL).2 hIn hCtxL hPHpL
  have hmP := th2_comp_ts _ (TM2Spec.fst _ _) q hmPHp.1 hmPHp.2 (th2_fst_ts _ _ ctx.1 hPHpL).1 (th2_fst_ts _ _ ctx.1 hPHpL).2 hIn hPHpL hPL
  have hFuel_b := hCf q
  have hFuel_ts : riFuel.timeOf q ≤ 2 * (C0 * Len) ∧ riFuel.spaceOf q ≤ 2 * (C0 * Len) ∧
      (natEnc (16 * p.K + 16)).length ≤ 2 * (C0 * Len) := by
    have hmul : Cf * ((recRootInEnc q).length + 1) ≤ 2 * (C0 * Len) := by
      have := Nat.mul_le_mul (show Cf ≤ C0 by dsimp only [C0]; omega) (show (recRootInEnc q).length + 1 ≤ 2 * Len by omega)
      linarith only [this, show C0 * (2 * Len) = 2 * (C0 * Len) by ring]
    exact ⟨le_trans hFuel_b.1 hmul, le_trans hFuel_b.2.1 hmul, le_trans hFuel_b.2.2 hmul⟩
  have hL0_lin := hCl0 p
  have hL0L : (natEnc p.L0).length ≤ 2 * (C0 * Len) := by
    have := Nat.mul_le_mul (show Cl0 ≤ C0 by dsimp only [C0]; omega) (show (paramsEnc p).length + 1 ≤ 2 * Len by omega)
    exact le_trans hL0_lin.2.2 (le_trans this (le_of_eq (by ring)))
  have hmL0 := th2_comp_ts _ tmSpL0 q hmP.1 hmP.2
    (show tmSpL0.timeOf p ≤ 2 * (C0 * Len) by have := Nat.mul_le_mul (show Cl0 ≤ C0 by dsimp only [C0]; omega) (show (paramsEnc p).length + 1 ≤ 2 * Len by omega); exact le_trans hL0_lin.1 (by linarith only [this, show C0 * (2 * Len) = 2 * (C0 * Len) by ring]))
    (show tmSpL0.spaceOf p ≤ 2 * (C0 * Len) by have := Nat.mul_le_mul (show Cl0 ≤ C0 by dsimp only [C0]; omega) (show (paramsEnc p).length + 1 ≤ 2 * Len by omega); exact le_trans hL0_lin.2.1 (by linarith only [this, show C0 * (2 * Len) = 2 * (C0 * Len) by ring]))
    hIn hPL hL0L
  set BT := (tmNatMul M).timeOf (s, p.L0) + recLoopTime M st0 + Len
  set BS := (tmNatMul M).spaceOf (s, p.L0) + recLoopSpace M st0 + Len
  have hLenT : Len ≤ BT := by dsimp only [BT]; omega
  have hLenS : Len ≤ BS := by dsimp only [BS]; omega
  have hC0BT : BT ≤ C0 * BT := Nat.le_mul_of_pos_left _ (by omega)
  have hC0BS : BS ≤ C0 * BS := Nat.le_mul_of_pos_left _ (by omega)
  have hC0LT : C0 * Len ≤ C0 * BT := Nat.mul_le_mul_left C0 hLenT
  have hC0LS : C0 * Len ≤ C0 * BS := Nat.mul_le_mul_left C0 hLenS
  have hMulT : (tmNatMul M).timeOf (s, p.L0) ≤ BT := by dsimp only [BT]; omega
  have hMulS : (tmNatMul M).spaceOf (s, p.L0) ≤ BS := by dsimp only [BS]; omega
  have hX0L : (natEnc (s * p.L0)).length ≤ 4 * (C0 * Len) := by have := natEnc_length_mul_le s p.L0; linarith only [this, hSL, hL0L, hLC0, h1L]
  have hpSL0 := th2_pair_ts _ _ q hmS.1 hmS.2 hmL0.1 hmL0.2 hIn hSL hL0L
  have hmX0 := th2_comp_ts _ (tmNatMul M) q hpSL0.1 hpSL0.2.1 hMulT hMulS hIn hpSL0.2.2 hX0L
  have hpX0L0 := th2_pair_ts _ _ q hmX0.1 hmX0.2 hmL0.1 hmL0.2 hIn hX0L hL0L
  have hc1 := th2_const_ts recRootInEnc natEnc 1 q hIn (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
  have hpArg := th2_pair_ts _ _ q hpX0L0.1 hpX0L0.2.1 hc1.1 hc1.2 hIn hpX0L0.2.2 (show (natEnc 1).length ≤ 1 by rw [natEnc_length_one])
  have hc0 := th2_const_ts recRootInEnc natEnc 0 q hIn (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero])
  have hpM1 := th2_pair_ts _ _ q hc0.1 hc0.2 hpArg.1 hpArg.2.1 hIn (show (natEnc 0).length ≤ 0 by simp [natEnc_length_zero]) hpArg.2.2
  have hnil : (tmListNil recRootInEnc natEnc).timeOf q ≤ 2 * Len + 5 ∧ (tmListNil recRootInEnc natEnc).spaceOf q ≤ Len + 1 :=
    ⟨le_trans (tmListNil_timeOf_le _ _ q) (by linarith only [hIn]), le_trans (tmListNil_spaceOf_le _ _ q) (by linarith only [hIn])⟩
  have hpMode := th2_pair_ts _ _ q hpM1.1 hpM1.2.1 hnil.1 hnil.2 hIn hpM1.2.2 (show (listBitEnc natEnc []).length ≤ 0 by simp [listBitEnc])
  have hStk0L : (recStkEnc recStkEmpty).length ≤ 10 := by decide
  have hcStk := th2_const_ts recRootInEnc recStkEnc recStkEmpty q hIn hStk0L
  have hpMS := th2_pair_ts _ _ q hpMode.1 hpMode.2.1 hcStk.1 hcStk.2 hIn hpMode.2.2 hStk0L
  have hpFC := th2_pair_ts _ _ q hFuel_ts.1 hFuel_ts.2.1 hmCtx.1 hmCtx.2 hIn hFuel_ts.2.2 hCtxL
  have hpInit := th2_pair_ts _ _ q hpFC.1 hpFC.2.1 hpMS.1 hpMS.2.1 hIn hpFC.2.2 hpMS.2.2
  have hSt0L : (recLoopStEnc st0).length ≤ 500 * (C0 * Len) :=
    le_trans hpInit.2.2 (by linarith only [hLC0, h1L])
  have hLoopT : (tmRecLoop M).timeOf st0 = 4 * (recLoopStEnc st0).length + recLoopTime M st0 + 4 * (natListEnc (recRootFn q)).length + 14 :=
    tmLoopBounded_timeOf _ _ _ _ _ st0
  have hLoopS : (tmRecLoop M).spaceOf st0 =
      max (recLoopSpace M st0) (max (recLoopStEnc st0).length (natListEnc (recRootFn q)).length) + 1 +
      (recLoopStEnc st0).length + (natListEnc (recRootFn q)).length :=
    tmLoopBounded_spaceOf _ _ _ _ _ st0
  have hLoopT' : (tmRecLoop M).timeOf st0 ≤ 10 ^ 4 * (C0 * BT) := by
    have : recLoopTime M st0 ≤ BT := by dsimp only [BT]; omega
    linarith only [hLoopT, hSt0L, hOut, this, hC0LT, hLenT, h1L, hC0BT]
  have hLoopS' : (tmRecLoop M).spaceOf st0 ≤ 10 ^ 4 * (C0 * BS) := by
    have h1 : recLoopSpace M st0 ≤ BS := by dsimp only [BS]; omega
    have h2 : max (recLoopSpace M st0) (max (recLoopStEnc st0).length (natListEnc (recRootFn q)).length) ≤ 500 * (C0 * BS) :=
      max_le (by linarith only [h1, hC0BS]) (max_le (by linarith only [hSt0L, hC0LS]) (by linarith only [hOut, hLenS, hC0BS]))
    linarith only [hLoopS, h2, hSt0L, hOut, hC0LS, hLenS, h1L, hC0BS]
  have hInit_ts : (tmRecRootInit M).timeOf q ≤ 10 ^ 11 * (C0 * BT) ∧ (tmRecRootInit M).spaceOf q ≤ 10 ^ 11 * (C0 * BS) := by
    dsimp only [tmRecRootInit, tmSpecCongr]
    exact ⟨le_trans hpInit.1 (by linarith only [hC0LT, hLenT, h1L, hC0BT]),
           le_trans hpInit.2.1 (by linarith only [hC0LS, hLenS, h1L, hC0BS])⟩
  have hAll := th2_comp_ts (tmRecRootInit M) (tmRecLoop M) q hInit_ts.1 hInit_ts.2 hLoopT' hLoopS' hIn hSt0L hOut
  have hmT : 10 ^ 13 * C0 * BT = 10 ^ 13 * (C0 * BT) := by ring
  have hmS : 10 ^ 13 * C0 * BS = 10 ^ 13 * (C0 * BS) := by ring
  dsimp only [tmRecElim, tmSpecCongr]
  exact ⟨le_trans hAll.1 (by linarith only [hC0LT, hLenT, h1L, hC0BT, hmT]),
         le_trans hAll.2 (by linarith only [hC0LS, hLenS, h1L, hC0BS, hmS])⟩

attribute [irreducible] tmRecElim

end PrimeFinTM2.TM2.Main
