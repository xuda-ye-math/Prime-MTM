import PrimeFinTM2.GapEnumeration.BlockRepairBuildingBlocks
import PrimeFinTM2.GapEnumeration.GapStreamSyndromeXor
import PrimeFinTM2.SyndromeDecoding.TableFreeSyndromeDecoder
import PrimeFinTM2.NumberTheory.SelbergSievePrimeCrowding

/-!
# Verification-Block Decode, Count Certification & AKS Repair

Implements the complete deterministic `Turing.FinTM2` verification-block decoder,
prime-count certifier, and AKS fallback repair pipeline of Section 6.3 of `Paper/main.tex`
(Lemma 10 and Eq. (6.6)), used by the machines of Theorem 2 and of Theorem 1.

## Pipeline Overview (`tmDecodeCertifyInterval M`)
Given configuration `cfg = (((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN)))` and data
`((T, F), (piBnd, prev))`:
1. **`tmDecodeAllSubblocks M`**: splits the flat syndrome tape `T` into `L / W₁` subblocks of
   `B₁ = 2 R₂ R₃` bits (`tmChunkLinear`), packs each subblock into `2 R₃` words of `R₂` bits
   (`tmBitsToSyndromeWords`), and decodes each subblock via `tmSyndromeDecode`.
2. **`tmPrepBlockRecords M`**: groups decoded subblocks into `L / W₂` verification blocks of
   `q = W₂ / W₁` subblocks (`tmChunkLinear`), slices per-`W₂`-block true prime counts from
   `piBnd` (`tmSliceBlockCounts`), expands the sorted overflow list `F` into a `Bool` indicator
   list (`tmFlagRangeFromSorted`), and zips `(decodedBlocks, (trueCounts, flags))`.
3. **`tmRunBlockScan M`**: scans the `L / W₂` verification blocks via `tmListScanStream (tmW2Step M)`:
   - If `isFlagged`: computes exact local prime offsets via `tmAksOffsetsInBlock M (base, W₂)`.
   - Otherwise: flattens the `q` decoded subblocks (`tmFlattenSubblockOffsets`) into `cand`;
     compares `cand.length == trueCnt`; if equal, certifies `cand` directly by one-sided weight
     certification (`syndromeDecode_one_sided_weight_certification`); if strictly smaller, rebuilds
     the block via `tmAksOffsetsInBlock M (base, W₂)`.
   - Clips local offsets to `base + r ≤ clipN` (`tmClipLocalOffsets`, `O(W + (|offs| + 1) * Wloc)`),
     gap-encodes via local `Wloc`-bit arithmetic (`tmEncodeLocalOffsets`), emits `gaps.reverse`,
     and advances `(base + W₂, prev')`.
   - Reverses the accumulated gap stream to return `(prevFinal, gaps)`.

## Exports
- `DecodeCfg`, `decodeCfgEnc`, `decodeIntervalInputEnc`
- `decodeCertifyInterval`, `tmDecodeCertifyInterval`
- `crowdedW2Blocks`, `flaggedW2Blocks`, `w2BlockNeedsAks`
- `tmDecodeCertifyInterval_correct` (exact prime gap recovery + repair-count upper bound)
- `tmDecodeCertifyInterval_bounds` (explicit decode + linear + AKS repair time/space bounds)
- `crowdedW2Blocks_card_le` (prime-crowding bound via `selberg_prime_crowding`)
-/

open Turing Computability
open PrimeFinTM2.Model PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.PrimeCounting PrimeFinTM2.TM2.PrimalityTesting
open PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatBitLen tmNatISqrt tmNatDiv tmNatMod
  tmNatDivMod tmNatAdd tmNatSub tmNatEq tmNatLe tmNatLt tmNatMod2 tmRange tmListScanMap
  tmListFlatten tmReplicate tmMergeSortNat tmEvalChannelPhi tmListCons
  tmSyndromeDecode tmAksIsPrime

/-! ## Local Combinator Wrappers -/

private lemma br2_listBitEnc_cons_len {α : Type} (ea : α → List Bool) (x : α) (xs : List α) :
    (listBitEnc ea (x :: xs)).length = 2 * (ea x).length + 2 + (listBitEnc ea xs).length := by
  simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]

private lemma br2_listBitEnc_bool_len (bs : List Bool) :
    (listBitEnc boolBitEnc bs).length = 4 * bs.length := by
  induction bs with
  | nil => simp [listBitEnc]
  | cons b rest ih => rw [br2_listBitEnc_cons_len, List.length_cons]; simp only [boolBitEnc, List.length_singleton]; omega

private lemma br2_listBitEnc_nat_le (xs : List ℕ) (W : ℕ) (hW : ∀ x ∈ xs, (natEnc x).length ≤ W) :
    (listBitEnc natEnc xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    rw [br2_listBitEnc_cons_len, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hW x (List.mem_cons_self ..)
    have hrest := ih (fun y hy => hW y (List.mem_cons_of_mem x hy))
    omega

private lemma br2_fst_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β)
    {la lb : ℕ} (ha : (ea p.1).length ≤ la) (hb : (eb p.2).length ≤ lb) :
    (TM2Spec.fst ea eb).timeOf p ≤ 10 * la + 8 * lb + 24 ∧
    (TM2Spec.fst ea eb).spaceOf p ≤ 6 * la + 4 * lb + 10 := by
  rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; omega

private lemma br2_snd_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β)
    {la lb : ℕ} (ha : (ea p.1).length ≤ la) (hb : (eb p.2).length ≤ lb) :
    (TM2Spec.snd ea eb).timeOf p ≤ 10 * la + 8 * lb + 24 ∧
    (TM2Spec.snd ea eb).spaceOf p ≤ 6 * la + 4 * lb + 10 := by
  rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; omega

private lemma br2_const_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) (x : α)
    {la lb : ℕ} (ha : (ea x).length ≤ la) (hb : (eb c).length ≤ lb) :
    (TM2Spec.const ea eb c).timeOf x ≤ 4 * la + 4 * lb + 12 ∧
    (TM2Spec.const ea eb c).spaceOf x ≤ 2 * la + 2 * lb + 4 := by
  rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]; omega

private lemma br2_id_ts {α : Type} (ea : α → List Bool) (x : α) {la : ℕ} (ha : (ea x).length ≤ la) :
    (TM2Spec.id ea).timeOf x ≤ 4 * la + 8 ∧ (TM2Spec.id ea).spaceOf x ≤ 3 * la + 4 := by
  rw [tm2Spec_id_timeOf, tm2Spec_id_spaceOf]; omega

private lemma br2_pair_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (m1 : TM2Spec ea eb f) (m2 : TM2Spec ea ec g) (x : α)
    {t1 s1 t2 s2 la lb lc : ℕ}
    (ht1 : m1.timeOf x ≤ t1) (hs1 : m1.spaceOf x ≤ s1)
    (ht2 : m2.timeOf x ≤ t2) (hs2 : m2.spaceOf x ≤ s2)
    (ha : (ea x).length ≤ la) (hb : (eb (f x)).length ≤ lb) (hc : (ec (g x)).length ≤ lc) :
    (TM2Spec.pair m1 m2).timeOf x ≤ 2 * t1 + 2 * t2 + 6 * la + 4 * lb + 4 * lc + 22 ∧
    (TM2Spec.pair m1 m2).spaceOf x ≤ s1 + s2 + 3 * la + 3 * lb + 2 * lc + 8 ∧
    (pairBitEnc eb ec (f x, g x)).length ≤ 2 * lb + lc + 2 := by
  have hp : (pairBitEnc eb ec (f x, g x)).length ≤ 2 * lb + lc + 2 := by
    rw [pairBitEnc_length]; dsimp only; clear * - hb hc; omega
  refine ⟨?_, ?_, hp⟩
  · rw [tm2Spec_pair_timeOf]; clear * - ht1 ht2 ha hb hc; omega
  · have hsp := tm2Spec_pair_spaceOf_le m1 m2 x
    clear * - hsp hs1 hs2 ha hb hc; omega

private lemma br2_comp_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (m1 : TM2Spec ea eb f) (m2 : TM2Spec eb ec g) (x : α)
    {t1 s1 t2 s2 la lb lc : ℕ}
    (ht1 : m1.timeOf x ≤ t1) (hs1 : m1.spaceOf x ≤ s1)
    (ht2 : m2.timeOf (f x) ≤ t2) (hs2 : m2.spaceOf (f x) ≤ s2)
    (ha : (ea x).length ≤ la) (hb : (eb (f x)).length ≤ lb) (hc : (ec (g (f x))).length ≤ lc) :
    (TM2Spec.comp m1 m2).timeOf x ≤ 2 * t1 + 2 * t2 + 4 * la + 4 * lb + 4 * lc + 18 ∧
    (TM2Spec.comp m1 m2).spaceOf x ≤ s1 + s2 + 2 * la + 2 * lb + 2 * lc + 6 := by
  refine ⟨?_, ?_⟩
  · rw [tm2Spec_comp_timeOf]; clear * - ht1 ht2 ha hb hc; omega
  · have hsp := tm2Spec_comp_spaceOf_le m1 m2 x
    clear * - hsp hs1 hs2 ha hb hc; omega

private lemma br2_cond_ts {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {c : α → Bool} {t e : α → β} (mc : TM2Spec ea boolBitEnc c) (mt : TM2Spec ea eb t) (me : TM2Spec ea eb e)
    (x : α) {tc sc tb sb la lb : ℕ}
    (htc : mc.timeOf x ≤ tc) (hsc : mc.spaceOf x ≤ sc)
    (htb : (if c x then mt.timeOf x else me.timeOf x) ≤ tb)
    (hsb : (if c x then mt.spaceOf x else me.spaceOf x) ≤ sb)
    (ha : (ea x).length ≤ la) (hb : (eb (if c x then t x else e x)).length ≤ lb) :
    (TM2Spec.cond mc mt me).timeOf x ≤ 2 * tc + 2 * tb + 8 * la + 6 * lb + 30 ∧
    (TM2Spec.cond mc mt me).spaceOf x ≤ sc + sb + 4 * la + 3 * lb + 14 := by
  refine ⟨?_, ?_⟩
  · rw [tm2Spec_cond_timeOf]; clear * - htc htb ha hb; omega
  · have hcs := tm2Spec_cond_spaceOf_le mc mt me x
    clear * - hcs hsc hsb ha hb; omega

attribute [local irreducible] TM2Spec.fst TM2Spec.snd TM2Spec.id TM2Spec.const
  TM2Spec.pair TM2Spec.comp TM2Spec.cond pairBitEnc listBitEnc

private lemma br2_tmSpecCongr_timeOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f g : α → β} (M : TM2Spec ea eb f) (h : ∀ x, f x = g x) (x : α) :
    (tmSpecCongr M h).timeOf x = M.timeOf x := rfl

private lemma br2_tmSpecCongr_spaceOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f g : α → β} (M : TM2Spec ea eb f) (h : ∀ x, f x = g x) (x : α) :
    (tmSpecCongr M h).spaceOf x = M.spaceOf x := rfl

private lemma br2_encodeLocalOffsets_out_bounds
    {base prev W Wloc : ℕ} {rs : List ℕ}
    (hWloc : 1 ≤ Wloc) (hWW : Wloc ≤ W) (hPrevW : (natEnc prev).length ≤ W)
    (hRsW : ∀ x ∈ rs, (natEnc x).length ≤ Wloc ∧ (natEnc (base + x)).length ≤ W) :
    (natEnc (encodeLocalOffsets ((base, prev), rs)).1).length ≤ W ∧
    (listBitEnc natEnc (encodeLocalOffsets ((base, prev), rs)).2).length ≤
      8 * (W + (rs.length + 1) * Wloc) := by
  rw [encodeLocalOffsets_eq]
  cases rs with
  | nil =>
    simp only [List.map_nil, gapEncodeFromPrev, listBitEnc, List.length_nil]
    exact ⟨hPrevW, Nat.zero_le _⟩
  | cons r0 rest =>
    simp only [List.map_cons, gapEncodeFromPrev]
    have hmem_map : (rest.map (base + ·)).getLastD (base + r0) ∈ (r0 :: rest).map (base + ·) := by
      clear * -
      induction rest generalizing r0 with
      | nil => simp
      | cons y rt ih =>
        simp only [List.map_cons, List.getLastD_cons]
        exact List.mem_cons_of_mem (base + r0) (ih y)
    rcases List.mem_map.mp hmem_map with ⟨xLast, hxLast, hxLastEq⟩
    refine ⟨hxLastEq ▸ (hRsW xLast hxLast).2, ?_⟩
    have hr0 := hRsW r0 (List.mem_cons_self ..)
    have hG0W : (natEnc (base + r0 - prev)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hr0.2
    have hGapMap : ∀ (p0 : ℕ) (ys : List ℕ), gapEncodeAux (base + p0) (ys.map (base + ·)) = gapEncodeAux p0 ys := by
      intro p0 ys; induction ys generalizing p0 with
      | nil => rfl
      | cons y rt ih => simp only [List.map_cons, gapEncodeAux, ih y]; congr 1; omega
    rw [hGapMap r0 rest]
    have hTailW : ∀ g ∈ gapEncodeAux r0 rest, (natEnc g).length ≤ Wloc := by
      have hgen : ∀ (p0 : ℕ) (ys : List ℕ), (∀ y ∈ ys, (natEnc y).length ≤ Wloc) →
          ∀ g ∈ gapEncodeAux p0 ys, (natEnc g).length ≤ Wloc := by
        intro p0 ys; induction ys generalizing p0 with
        | nil => intro _ _ h; cases h
        | cons y rt ih =>
          intro hall g hg; simp only [gapEncodeAux, List.mem_cons] at hg
          rcases hg with rfl | hrt
          · exact le_trans (natEnc_length_sub_le y p0) (hall y (List.mem_cons_self ..))
          · exact ih y (fun z hz => hall z (List.mem_cons_of_mem y hz)) g hrt
      exact hgen r0 rest (fun y hy => (hRsW y (List.mem_cons_of_mem r0 hy)).1)
    have hTailLen : (gapEncodeAux r0 rest).length = rest.length := by
      have hgen : ∀ (p0 : ℕ) (ys : List ℕ), (gapEncodeAux p0 ys).length = ys.length := by
        intro p0 ys; induction ys generalizing p0 with
        | nil => rfl | cons y rt ih => simp [gapEncodeAux, ih]
      exact hgen r0 rest
    have hTailL : (listBitEnc natEnc (gapEncodeAux r0 rest)).length ≤ 4 * (((r0 :: rest).length + 1) * Wloc) := by
      have h1 := br2_listBitEnc_nat_le (gapEncodeAux r0 rest) Wloc hTailW
      rw [hTailLen] at h1
      have h2 : rest.length * (2 * Wloc + 2) ≤ 4 * (((r0 :: rest).length + 1) * Wloc) := by
        simp only [List.length_cons]
        calc _ ≤ (rest.length + 1 + 1) * (4 * Wloc) := Nat.mul_le_mul (by omega) (by omega)
          _ = 4 * ((rest.length + 1 + 1) * Wloc) := by ring
      exact le_trans h1 h2
    rw [br2_listBitEnc_cons_len]
    have hW : 1 ≤ W := le_trans hWloc hWW
    clear * - hG0W hTailL hW; omega

/-! ## Section 1: Subblock Syndrome Decoding (`tmDecodeOneSubblock`, `tmDecodeAllSubblocks`) -/

/-- Pure subblock decode step: packs `subBits` into `2 * R₃` words of `R₂` bits and runs `syndromeDecode`. -/
def decodeOneSubblockFn (q : ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) :
    ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ :=
  (q.1, syndromeDecode (q.1, bitsToSyndromeWords q.1.1.1 q.2))

/-- `TM2Spec` for decoding one `W₁`-subblock bit-vector. -/
noncomputable def tmDecodeOneSubblock :
    TM2Spec (pairBitEnc TapeSubroutines.nat4Enc (listBitEnc boolBitEnc))
      (pairBitEnc TapeSubroutines.nat4Enc (listBitEnc natEnc)) decodeOneSubblockFn :=
  let mP := TM2Spec.fst TapeSubroutines.nat4Enc (listBitEnc boolBitEnc)
  let mR2 := TM2Spec.comp (TM2Spec.comp mP (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mBits := TM2Spec.snd TapeSubroutines.nat4Enc (listBitEnc boolBitEnc)
  let mWords := TM2Spec.comp (TM2Spec.pair mR2 mBits) tmBitsToSyndromeWords
  let mDec := TM2Spec.comp (TM2Spec.pair mP mWords) tmSyndromeDecode
  tmSpecCongr (TM2Spec.pair mP mDec) (fun _ => rfl)

lemma tmDecodeOneSubblock_bounds :
    ∃ C : ℕ, ∀ (R₂ R₃ W₁ P : ℕ) (bits : List Bool),
      1 ≤ R₂ → 1 ≤ R₃ →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ R₂ + 1 →
      bits.length = 2 * R₂ * R₃ →
      tmDecodeOneSubblock.timeOf (((R₂, R₃), (W₁, P)), bits) ≤ C * (R₂ + R₃ + 1) ^ 7 ∧
      tmDecodeOneSubblock.spaceOf (((R₂, R₃), (W₁, P)), bits) ≤ C * ((R₂ + 1) * (R₃ + 1)) := by
  obtain ⟨CdT, hCdT⟩ := tmSyndromeDecode_timeOf_le
  obtain ⟨CdS, hCdS⟩ := tmSyndromeDecode_spaceOf_le
  let C0 := CdT + CdS + 10 ^ 12
  refine ⟨10 ^ 4 * C0, fun R₂ R₃ W₁ P bits hR₂ hR₃ hPl hWl hlen => ?_⟩
  let params : (ℕ × ℕ) × (ℕ × ℕ) := ((R₂, R₃), (W₁, P))
  let q := (params, bits)
  let N := R₂ + R₃ + 1
  let S := (R₂ + 1) * (R₃ + 1)
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hS1 : 1 ≤ S := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hS_le_N2 : S ≤ N ^ 2 := by
    have h1 : R₂ + 1 ≤ N := by dsimp only [N]; omega
    have h2 : R₃ + 1 ≤ N := by dsimp only [N]; omega
    calc S = (R₂ + 1) * (R₃ + 1) := rfl
      _ ≤ N * N := Nat.mul_le_mul h1 h2
      _ = N ^ 2 := by ring
  have hN_le_S : N ≤ 2 * S := by
    have hr : 2 * S = 2 * R₂ * R₃ + 2 * R₂ + 2 * R₃ + 2 := by dsimp only [S]; ring
    dsimp only [N]; omega
  have hS_le_N7 : S ≤ N ^ 7 := le_trans hS_le_N2 (Nat.pow_le_pow_right hN1 (by decide))
  have hN_le_N7 : N ≤ N ^ 7 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hN1 (by decide))
  have h1_N7 : 1 ≤ N ^ 7 := le_trans hN1 hN_le_N7
  have hR2L : (natEnc R₂).length ≤ R₂ + 1 := le_trans (natEnc_length_le_self R₂) (Nat.le_succ _)
  have hR3L : (natEnc R₃).length ≤ R₃ + 1 := le_trans (natEnc_length_le_self R₃) (Nat.le_succ _)
  have hR23L : (nat2Enc (R₂, R₃)).length ≤ 4 * N := by
    rw [pairBitEnc_length]; dsimp only [N]; omega
  have hWPL : (nat2Enc (W₁, P)).length ≤ 5 * (R₂ + 1) := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPL : (TapeSubroutines.nat4Enc params).length ≤ 16 * N := by
    rw [pairBitEnc_length]; dsimp only [params, N] at hR23L hWPL ⊢; omega
  have hPL_S : (TapeSubroutines.nat4Enc params).length ≤ 32 * S := by clear * - hPL hN_le_S; omega
  have hBitsL : (listBitEnc boolBitEnc bits).length ≤ 8 * S := by
    rw [br2_listBitEnc_bool_len, hlen]
    have hr : 8 * S = 8 * (R₂ * R₃) + 8 * R₂ + 8 * R₃ + 8 := by dsimp only [S]; ring
    have hr2 : 4 * (2 * R₂ * R₃) = 8 * (R₂ * R₃) := by ring
    rw [hr, hr2]; omega
  have hInL : (pairBitEnc TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) q).length ≤ 74 * S := by
    rw [pairBitEnc_length]; dsimp only [q]; clear * - hPL_S hBitsL hS1; omega
  let zWords := bitsToSyndromeWords R₂ bits
  have hlen_mul : bits.length = (2 * R₃) * R₂ := by rw [hlen]; ring
  have hcm := chunkLinear_length_of_mul (c := R₂) (r := 2 * R₃) (by omega) bits hlen_mul
  have hz_len : zWords.length = 2 * R₃ := by unfold zWords bitsToSyndromeWords; rw [List.length_map, hcm.1]
  have hz_max : maxBits zWords ≤ R₂ + 1 := by
    have hall : ∀ w ∈ zWords, (natEnc w).length ≤ R₂ + 1 := by
      intro w hw
      unfold zWords bitsToSyndromeWords at hw
      rcases List.mem_map.mp hw with ⟨ch, hch, rfl⟩
      have hlt : bitsToNat ch < 2 ^ R₂ := (hcm.2.1 ch hch) ▸ bitsToNat_lt_two_pow ch
      have hle : (natEnc (bitsToNat ch)).length ≤ R₂ := natEnc_len_le_of_lt_pow hlt
      omega
    have hmb : ∀ ls : List ℕ, (∀ w ∈ ls, (natEnc w).length ≤ R₂ + 1) → maxBits ls ≤ R₂ + 1 := by
      intro ls; induction ls with
      | nil => intro _; simp [maxBits]
      | cons a as ih => intro ha; simp only [maxBits]; exact max_le (ha a (List.mem_cons_self ..)) (ih fun y hy => ha y (List.mem_cons_of_mem a hy))
    exact hmb zWords hall
  have hzL : (listBitEnc natEnc zWords).length ≤ 10 * S := by
    have h1 := br2_listBitEnc_nat_le zWords (R₂ + 1) (fun w hw => by
      have hgen : ∀ ls : List ℕ, ∀ w ∈ ls, (natEnc w).length ≤ maxBits ls := by
        intro ls; induction ls with
        | nil => intro _ h; cases h
        | cons a as ih =>
          intro w hw; simp only [List.mem_cons] at hw; simp only [maxBits]
          rcases hw with rfl | hrest
          · exact le_max_left _ _
          · exact le_trans (ih w hrest) (le_max_right _ _)
      exact le_trans (hgen zWords w hw) hz_max)
    rw [hz_len] at h1
    have h2 : (2 * R₃) * (2 * (R₂ + 1) + 2) ≤ 10 * S := by
      have ha : (2 * R₃) * (2 * (R₂ + 1) + 2) = 4 * (R₂ * R₃) + 8 * R₃ := by ring
      have hb : 10 * S = 10 * (R₂ * R₃) + 10 * R₂ + 10 * R₃ + 10 := by dsimp only [S]; ring
      rw [ha, hb]; omega
    exact le_trans h1 h2
  have hDecL : (listBitEnc natEnc (syndromeDecode (params, zWords))).length ≤ 6 * S := by
    have hlen_d : (syndromeDecode (params, zWords)).length ≤ R₃ := syndromeDecode_length_le _
    have hall : ∀ u ∈ syndromeDecode (params, zWords), (natEnc u).length ≤ R₂ + 1 := fun u hu =>
      le_trans (natEnc_length_mono (le_of_lt (syndromeDecode_lt_W1 _ u hu))) hWl
    have h1 := br2_listBitEnc_nat_le _ (R₂ + 1) hall
    have h2 : R₃ * (2 * (R₂ + 1) + 2) ≤ 6 * S := by
      have ha : R₃ * (2 * (R₂ + 1) + 2) = 2 * (R₂ * R₃) + 4 * R₃ := by ring
      have hb : 6 * S = 6 * (R₂ * R₃) + 6 * R₂ + 6 * R₃ + 6 := by dsimp only [S]; ring
      rw [ha, hb]; omega
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen_d) h2)
  have ⟨hP_t, hP_s⟩ := br2_fst_ts TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) q hPL_S hBitsL
  have ⟨hB_t, hB_s⟩ := br2_snd_ts TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) q hPL_S hBitsL
  have ⟨hR23_t, hR23_s⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc nat2Enc) q hP_t hP_s
    (br2_fst_ts nat2Enc nat2Enc params hR23L hWPL).1 (br2_fst_ts nat2Enc nat2Enc params hR23L hWPL).2 hInL hPL_S hR23L
  have ⟨hR2_t0, hR2_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) q hR23_t hR23_s
    (br2_fst_ts natEnc natEnc (R₂, R₃) hR2L hR3L).1 (br2_fst_ts natEnc natEnc (R₂, R₃) hR2L hR3L).2 hInL hR23L hR2L
  have hR2L_S : (natEnc R₂).length ≤ S := le_trans hR2L (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hR2_t := le_trans hR2_t0 (by clear * - hN_le_S hS1; omega : _ ≤ 4000 * S)
  have hR2_s := le_trans hR2_s0 (by clear * - hN_le_S hS1; omega : _ ≤ 1000 * S)
  have ⟨hWp_t, hWp_s, hWp_o⟩ := br2_pair_ts _ _ q hR2_t hR2_s hB_t hB_s hInL hR2L_S hBitsL
  have hbw := tmBitsToSyndromeWords_bounds R₂ R₃ bits hR₂ hlen
  have hbw_t : tmBitsToSyndromeWords.timeOf (R₂, bits) ≤ 2 * 10 ^ 11 * N ^ 7 := by
    have h1 : (2 * R₃ + 1) * (R₂ + 1) ^ 2 ≤ 2 * N ^ 3 := by
      have ha : 2 * R₃ + 1 ≤ 2 * N := by dsimp only [N]; omega
      have hb : (R₂ + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by dsimp only [N]; omega) 2
      calc _ ≤ (2 * N) * N ^ 2 := Nat.mul_le_mul ha hb
        _ = 2 * N ^ 3 := by ring
    have h2 : N ^ 3 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by decide)
    have h3 : 10 ^ 11 * ((2 * R₃ + 1) * (R₂ + 1) ^ 2) ≤ 2 * 10 ^ 11 * N ^ 7 := by
      calc _ ≤ 10 ^ 11 * (2 * N ^ 3) := Nat.mul_le_mul_left _ h1
        _ = 2 * 10 ^ 11 * N ^ 3 := by ring
        _ ≤ 2 * 10 ^ 11 * N ^ 7 := Nat.mul_le_mul_left _ h2
    exact le_trans hbw.1 h3
  have hbw_s : tmBitsToSyndromeWords.spaceOf (R₂, bits) ≤ 2 * 10 ^ 8 * S := by
    have h1 : (2 * R₃ + 1) * (R₂ + 1) ≤ 2 * S := by
      have ha : 2 * R₃ + 1 ≤ 2 * (R₃ + 1) := by omega
      calc _ ≤ (2 * (R₃ + 1)) * (R₂ + 1) := Nat.mul_le_mul_right _ ha
        _ = 2 * S := by dsimp only [S]; ring
    exact le_trans hbw.2 (by calc _ ≤ 10 ^ 8 * (2 * S) := Nat.mul_le_mul_left _ h1
      _ = 2 * 10 ^ 8 * S := by ring)
  have ⟨hW_t0, hW_s0⟩ := br2_comp_ts _ tmBitsToSyndromeWords q hWp_t hWp_s hbw_t hbw_s hInL hWp_o hzL
  have hW_t := le_trans hW_t0 (by clear * - hS_le_N7 h1_N7; omega : _ ≤ 5 * 10 ^ 11 * N ^ 7)
  have hW_s := le_trans hW_s0 (by clear * - hS1; omega : _ ≤ 3 * 10 ^ 8 * S)
  have ⟨hDp_t, hDp_s, hDp_o⟩ := br2_pair_ts _ _ q hP_t hP_s hW_t hW_s hInL hPL_S hzL
  have hsd_t := hCdT R₂ R₃ W₁ P zWords (le_of_eq hz_len) hz_max hPl hWl
  have hsd_s := hCdS R₂ R₃ W₁ P zWords (le_of_eq hz_len) hz_max hPl hWl
  have hCdT_le : CdT ≤ C0 := by dsimp only [C0]; omega
  have hCdS_le : CdS ≤ C0 := by dsimp only [C0]; omega
  have hsd_t' : tmSyndromeDecode.timeOf (params, zWords) ≤ C0 * N ^ 7 :=
    le_trans hsd_t (Nat.mul_le_mul_right _ hCdT_le)
  have hsd_s' : tmSyndromeDecode.spaceOf (params, zWords) ≤ C0 * S :=
    le_trans hsd_s (Nat.mul_le_mul_right _ hCdS_le)
  have ⟨hDec_t, hDec_s⟩ := br2_comp_ts _ tmSyndromeDecode q hDp_t hDp_s hsd_t' hsd_s' hInL hDp_o hDecL
  have ⟨hAll_t, hAll_s, _⟩ := br2_pair_ts _ _ q hP_t hP_s hDec_t hDec_s hInL hPL_S hDecL
  have hN7_C : 10 ^ 12 * N ^ 7 ≤ C0 * N ^ 7 := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hS_C : 10 ^ 12 * S ≤ C0 * S := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hmT : 10 ^ 4 * C0 * N ^ 7 = 10 ^ 4 * (C0 * N ^ 7) := by ring
  have hmS : 10 ^ 4 * C0 * S = 10 ^ 4 * (C0 * S) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmDecodeOneSubblock; dsimp only [tmSpecCongr]; rw [hmT]
    exact le_trans hAll_t (by clear * - hS_le_N7 h1_N7 hN7_C; omega)
  · unfold tmDecodeOneSubblock; dsimp only [tmSpecCongr]; rw [hmS]
    exact le_trans hAll_s (by clear * - hS1 hS_C; omega)

attribute [irreducible] tmDecodeOneSubblock

/-- Pure specification of Stage 1: chunks `T` by `B₁ = 2 * R₂ * R₃` and decodes every `W₁`-subblock. -/
def decodeAllSubblocks (inp : ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) : List (List ℕ) :=
  let B₁ := 2 * inp.1.1.1 * inp.1.1.2
  (chunkLinear B₁ inp.2).map (fun sub => syndromeDecode (inp.1, bitsToSyndromeWords inp.1.1.1 sub))

/-- Stage 1 `TM2Spec`: splits `T` into `W₁`-subblocks and decodes every subblock. -/
noncomputable def tmDecodeAllSubblocks (M : MulSpec) :
    TM2Spec (pairBitEnc TapeSubroutines.nat4Enc (listBitEnc boolBitEnc)) (listBitEnc (listBitEnc natEnc))
      decodeAllSubblocks :=
  let mP := TM2Spec.fst TapeSubroutines.nat4Enc (listBitEnc boolBitEnc)
  let mR23 := TM2Spec.comp mP (TM2Spec.fst nat2Enc nat2Enc)
  let mProd := TM2Spec.comp mR23 (tmNatMul M)
  let mB1 := TM2Spec.comp (TM2Spec.pair mProd mProd) tmNatAdd
  let mT := TM2Spec.snd TapeSubroutines.nat4Enc (listBitEnc boolBitEnc)
  let mChunks := TM2Spec.comp (TM2Spec.pair mB1 mT) (tmChunkLinear boolBitEnc)
  let mScan := TM2Spec.comp (TM2Spec.pair mP mChunks)
    (CompressedConvolution.tmListScanMap TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) (listBitEnc natEnc)
      decodeOneSubblockFn tmDecodeOneSubblock)
  tmSpecCongr mScan (fun inp => by
    dsimp only [decodeAllSubblocks]
    have h2 : inp.1.1.1 * inp.1.1.2 + inp.1.1.1 * inp.1.1.2 = 2 * inp.1.1.1 * inp.1.1.2 := by ring
    rw [h2]
    exact listScanMap_const (fun p sub => syndromeDecode (p, bitsToSyndromeWords p.1.1 sub)) inp.1 _)

lemma tmDecodeAllSubblocks_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (R₂ R₃ W₁ P numW1 : ℕ) (T : List Bool),
      1 ≤ R₂ → 1 ≤ R₃ →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ R₂ + 1 →
      T.length = numW1 * (2 * R₂ * R₃) →
      (tmDecodeAllSubblocks M).timeOf (((R₂, R₃), (W₁, P)), T) ≤
        C * ((numW1 + 1) * (R₂ + R₃ + 1) ^ 7 + mulTimeBound M (2 * (R₂ + R₃ + 1))) ∧
      (tmDecodeAllSubblocks M).spaceOf (((R₂, R₃), (W₁, P)), T) ≤
        C * ((numW1 + 1) * ((R₂ + 1) * (R₃ + 1)) + mulSpace M (2 * (R₂ + R₃ + 1))) := by
  obtain ⟨Cone, hCone⟩ := tmDecodeOneSubblock_bounds
  let C0 := Cone + 10 ^ 4
  refine ⟨10 ^ 5 * C0, fun R₂ R₃ W₁ P numW1 T hR₂ hR₃ hPl hWl hTlen => ?_⟩
  let params : (ℕ × ℕ) × (ℕ × ℕ) := ((R₂, R₃), (W₁, P))
  let inp := (params, T)
  let B₁ := 2 * R₂ * R₃
  let N := R₂ + R₃ + 1
  let S := (R₂ + 1) * (R₃ + 1)
  let KT := (numW1 + 1) * N ^ 7 + mulTimeBound M (2 * N)
  let KS := (numW1 + 1) * S + mulSpace M (2 * N)
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hS1 : 1 ≤ S := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hB1_pos : 0 < B₁ := by dsimp only [B₁]; positivity
  have hB1_le_2S : B₁ ≤ 2 * S := by
    have hr : 2 * S = 2 * R₂ * R₃ + 2 * R₂ + 2 * R₃ + 2 := by dsimp only [S]; ring
    dsimp only [B₁]; omega
  have hS_le_N2 : S ≤ N ^ 2 := by
    calc S = (R₂ + 1) * (R₃ + 1) := rfl
      _ ≤ N * N := Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
      _ = N ^ 2 := by ring
  have hN_le_2S : N ≤ 2 * S := by
    have hr : 2 * S = 2 * R₂ * R₃ + 2 * R₂ + 2 * R₃ + 2 := by dsimp only [S]; ring
    dsimp only [N]; omega
  have hS_le_N7 : S ≤ N ^ 7 := le_trans hS_le_N2 (Nat.pow_le_pow_right hN1 (by decide))
  have hN_le_N7 : N ≤ N ^ 7 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hN1 (by decide))
  have hKS_base : (numW1 + 1) * S ≤ KS := Nat.le_add_right _ _
  have hKT_base : (numW1 + 1) * N ^ 7 ≤ KT := Nat.le_add_right _ _
  have hS_KT : (numW1 + 1) * S ≤ KT := le_trans (Nat.mul_le_mul_left _ hS_le_N7) hKT_base
  have h1_KS : 1 ≤ KS := le_trans (Nat.mul_pos (Nat.succ_pos _) hS1) hKS_base
  have h1_KT : 1 ≤ KT := le_trans (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hN1)) hKT_base
  have hS_KS : S ≤ KS := le_trans (Nat.le_mul_of_pos_left S (Nat.succ_pos _)) hKS_base
  have hN_KS : N ≤ 2 * KS := by clear * - hN_le_2S hS_KS; omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hKT_C : KT ≤ C0 * KT := Nat.le_mul_of_pos_left KT hC1
  have hKS_C : KS ≤ C0 * KS := Nat.le_mul_of_pos_left KS hC1
  have hR2L : (natEnc R₂).length ≤ R₂ + 1 := le_trans (natEnc_length_le_self R₂) (Nat.le_succ _)
  have hR3L : (natEnc R₃).length ≤ R₃ + 1 := le_trans (natEnc_length_le_self R₃) (Nat.le_succ _)
  have hR23L : (nat2Enc (R₂, R₃)).length ≤ 4 * N := by rw [pairBitEnc_length]; dsimp only [N]; omega
  have hWPL : (nat2Enc (W₁, P)).length ≤ 5 * (R₂ + 1) := by rw [pairBitEnc_length]; dsimp only; omega
  have hPL : (TapeSubroutines.nat4Enc params).length ≤ 32 * S := by
    rw [pairBitEnc_length]; dsimp only [params] at *
    have h1 : (nat2Enc (W₁, P)).length ≤ 5 * N := by clear * - hWPL; dsimp only [N]; omega
    clear * - hR23L h1 hN_le_2S; omega
  have hProdL : (natEnc (R₂ * R₃)).length ≤ 2 * N :=
    le_trans (natEnc_length_mul_le R₂ R₃) (by clear * - hR2L hR3L; dsimp only [N]; omega)
  have hB1L : (natEnc B₁).length ≤ 3 * N := by
    have h1 : B₁ = R₂ * R₃ + R₂ * R₃ := by dsimp only [B₁]; ring
    rw [h1]; exact le_trans (natEnc_length_add_le _ _) (by clear * - hProdL hN1; omega)
  have hTL : (listBitEnc boolBitEnc T).length ≤ 8 * ((numW1 + 1) * S) := by
    rw [br2_listBitEnc_bool_len, hTlen]
    calc 4 * (numW1 * B₁) ≤ 4 * ((numW1 + 1) * (2 * S)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.le_succ _) hB1_le_2S)
      _ = 8 * ((numW1 + 1) * S) := by ring
  have hInL : (pairBitEnc TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) inp).length ≤ 76 * ((numW1 + 1) * S) := by
    rw [pairBitEnc_length]; dsimp only [inp]
    have hS_pos_mul : S ≤ (numW1 + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos _)
    have h1_mul : 1 ≤ (numW1 + 1) * S := le_trans hS1 hS_pos_mul
    clear * - hPL hTL hS_pos_mul h1_mul; omega
  have hcm := chunkLinear_length_of_mul (c := B₁) (r := numW1) hB1_pos T hTlen
  let chunks := chunkLinear B₁ T
  have hChL : (listBitEnc (listBitEnc boolBitEnc) chunks).length ≤ 25 * ((numW1 + 1) * S) := by
    have h1 := listBitEnc_chunkLinear_length_le boolBitEnc B₁ T
    rw [br2_listBitEnc_bool_len, hTlen] at h1
    have h2 : numW1 * B₁ ≤ 2 * ((numW1 + 1) * S) := by
      calc numW1 * B₁ ≤ (numW1 + 1) * (2 * S) := Nat.mul_le_mul (Nat.le_succ _) hB1_le_2S
        _ = 2 * ((numW1 + 1) * S) := by ring
    have h3 : 1 ≤ (numW1 + 1) * S := Nat.mul_pos (Nat.succ_pos _) hS1
    dsimp only [chunks, B₁] at h1 h2 ⊢; clear * - h1 h2 h3; omega
  have hOutL : (listBitEnc (listBitEnc natEnc) (decodeAllSubblocks inp)).length ≤ 14 * ((numW1 + 1) * S) := by
    have hgen : ∀ cs : List (List Bool),
        (listBitEnc (listBitEnc natEnc) (cs.map (fun sub => syndromeDecode (params, bitsToSyndromeWords R₂ sub)))).length ≤
          cs.length * (14 * S) := by
      intro cs; induction cs with
      | nil => simp [listBitEnc]
      | cons sub rest ih =>
        rw [List.map_cons, br2_listBitEnc_cons_len, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hsubL : (listBitEnc natEnc (syndromeDecode (params, bitsToSyndromeWords R₂ sub))).length ≤ 6 * S := by
          have hlen_d : (syndromeDecode (params, bitsToSyndromeWords R₂ sub)).length ≤ R₃ := syndromeDecode_length_le _
          have hall : ∀ u ∈ syndromeDecode (params, bitsToSyndromeWords R₂ sub), (natEnc u).length ≤ R₂ + 1 := fun u hu =>
            le_trans (natEnc_length_mono (le_of_lt (syndromeDecode_lt_W1 _ u hu))) hWl
          have h1 := br2_listBitEnc_nat_le _ (R₂ + 1) hall
          have h2 : R₃ * (2 * (R₂ + 1) + 2) ≤ 6 * S := by
            have ha : R₃ * (2 * (R₂ + 1) + 2) = 2 * (R₂ * R₃) + 4 * R₃ := by ring
            have hb : 6 * S = 6 * (R₂ * R₃) + 6 * R₂ + 6 * R₃ + 6 := by dsimp only [S]; ring
            rw [ha, hb]; omega
          exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen_d) h2)
        clear * - hsubL ih hS1; omega
    have h1 := hgen chunks
    rw [hcm.1] at h1
    have h2 : numW1 * (14 * S) ≤ 14 * ((numW1 + 1) * S) := by
      have : numW1 * (14 * S) = 14 * (numW1 * S) := by ring
      rw [this]; exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul_right S (Nat.le_succ _))
    exact le_trans h1 h2
  -- Combinator bounds
  have ⟨hP_t, hP_s⟩ := br2_fst_ts TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) inp hPL hTL
  have ⟨hT_t, hT_s⟩ := br2_snd_ts TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) inp hPL hTL
  have ⟨hR23_t, hR23_s⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc nat2Enc) inp hP_t hP_s
    (br2_fst_ts nat2Enc nat2Enc params hR23L hWPL).1 (br2_fst_ts nat2Enc nat2Enc params hR23L hWPL).2 hInL hPL hR23L
  have hmul_t : (tmNatMul M).timeOf (R₂, R₃) ≤ 2 * mulTimeBound M (2 * N) + 100 * N + 100 := by
    have h0 := tmNatMul_timeOf_le M (R₂, R₃); dsimp only at h0
    have hlen_le : (natEnc R₂).length + (natEnc R₃).length ≤ 2 * N := by clear * - hR2L hR3L; dsimp only [N]; omega
    have hm : M.time ((natEnc R₂).length + (natEnc R₃).length) ≤ mulTimeBound M (2 * N) :=
      le_mulTimeBound M hlen_le
    clear * - h0 hm hR2L hR3L hN1; dsimp only [N] at *; omega
  have hmul_s : (tmNatMul M).spaceOf (R₂, R₃) ≤ mulSpace M (2 * N) + 50 * N + 50 := by
    have h0 := tmNatMul_spaceOf_le M (R₂, R₃); dsimp only at h0
    have hlen_le : (natEnc R₂).length + (natEnc R₃).length ≤ 2 * N := by clear * - hR2L hR3L; dsimp only [N]; omega
    have hm : M.time ((natEnc R₂).length + (natEnc R₃).length) * maxPushCount M.tm ≤ mulSpace M (2 * N) :=
      Nat.mul_le_mul_right _ (le_mulTimeBound M hlen_le)
    clear * - h0 hm hR2L hR3L hN1; dsimp only [N] at *; omega
  have ⟨hPr_t0, hPr_s0⟩ := br2_comp_ts _ (tmNatMul M) inp hR23_t hR23_s hmul_t hmul_s hInL hR23L hProdL
  have hMT_KT : mulTimeBound M (2 * N) ≤ KT := Nat.le_add_left _ _
  have hMS_KS : mulSpace M (2 * N) ≤ KS := Nat.le_add_left _ _
  have hN_KT : N ≤ KT := le_trans hN_le_N7 (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hKT_base)
  have hS_le_mul : S ≤ (numW1 + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos _)
  have hPr_t := le_trans hPr_t0 (by clear * - hMT_KT hN_KT hS_KT hS_le_mul h1_KT hN_le_2S; omega : _ ≤ 4000 * KT)
  have hPr_s := le_trans hPr_s0 (by clear * - hMS_KS hN_KS hS_KS hKS_base h1_KS hN_le_2S; omega : _ ≤ 2000 * KS)
  have ⟨hB1p_t, hB1p_s, hB1p_o⟩ := br2_pair_ts _ _ inp hPr_t hPr_s hPr_t hPr_s hInL hProdL hProdL
  have hadd_t : tmNatAdd.timeOf (R₂ * R₃, R₂ * R₃) ≤ 150 * N := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; clear * - hProdL hN1; omega)
  have hadd_s : tmNatAdd.spaceOf (R₂ * R₃, R₂ * R₃) ≤ 80 * N := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; clear * - hProdL hN1; omega)
  have ⟨hB1_t0, hB1_s0⟩ := br2_comp_ts _ tmNatAdd inp hB1p_t hB1p_s hadd_t hadd_s hInL hB1p_o
    (show (natEnc (R₂ * R₃ + R₂ * R₃)).length ≤ 3 * N by
      have h1 : R₂ * R₃ + R₂ * R₃ = B₁ := by dsimp only [B₁]; ring
      rw [h1]; exact hB1L)
  have hB1_t := le_trans hB1_t0 (by clear * - hN_KT hS_KT h1_KT hN_le_2S; omega : _ ≤ 4 * 10 ^ 4 * KT)
  have hB1_s := le_trans hB1_s0 (by clear * - hN_KS hS_KS hKS_base h1_KS hN_le_2S; omega : _ ≤ 10 ^ 4 * KS)
  have hB1_eq : R₂ * R₃ + R₂ * R₃ = B₁ := by dsimp only [B₁]; ring
  have ⟨hCkp_t, hCkp_s, hCkp_o⟩ := br2_pair_ts _ _ inp hB1_t hB1_s hT_t hT_s hInL (hB1_eq ▸ hB1L) hTL
  have hck_t : (tmChunkLinear boolBitEnc).timeOf (R₂ * R₃ + R₂ * R₃, T) ≤ 500 * ((numW1 + 1) * N ^ 7) := by
    rw [hB1_eq]
    have ht := tmChunkLinear_timeOf_le boolBitEnc B₁ T
    rw [br2_listBitEnc_bool_len, hTlen] at ht
    have hmul1 : (numW1 * B₁) * (10 * (natEnc B₁).length + 38) ≤ 200 * ((numW1 + 1) * N ^ 7) := by
      have ha : numW1 * B₁ ≤ 2 * ((numW1 + 1) * S) := by
        calc numW1 * B₁ ≤ (numW1 + 1) * (2 * S) := Nat.mul_le_mul (Nat.le_succ _) hB1_le_2S
          _ = 2 * ((numW1 + 1) * S) := by ring
      have hb : 10 * (natEnc B₁).length + 38 ≤ 68 * N := by clear * - hB1L hN1; omega
      have hc : S * N ≤ N ^ 7 := by
        calc S * N ≤ N ^ 2 * N := Nat.mul_le_mul_right N hS_le_N2
          _ = N ^ 3 := by ring
          _ ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by decide)
      calc _ ≤ (2 * ((numW1 + 1) * S)) * (68 * N) := Nat.mul_le_mul ha hb
        _ = 136 * ((numW1 + 1) * (S * N)) := by ring
        _ ≤ 136 * ((numW1 + 1) * N ^ 7) := Nat.mul_le_mul_left 136 (Nat.mul_le_mul_left _ hc)
        _ ≤ 200 * ((numW1 + 1) * N ^ 7) := Nat.mul_le_mul_right _ (by decide)
    have h2 : numW1 * B₁ ≤ 2 * ((numW1 + 1) * N ^ 7) := by
      calc numW1 * B₁ ≤ (numW1 + 1) * (2 * S) := Nat.mul_le_mul (Nat.le_succ _) hB1_le_2S
        _ = 2 * ((numW1 + 1) * S) := by ring
        _ ≤ 2 * ((numW1 + 1) * N ^ 7) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hS_le_N7)
    have h3 : N ≤ (numW1 + 1) * N ^ 7 := le_trans hN_le_N7 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h4 : 1 ≤ (numW1 + 1) * N ^ 7 := le_trans hN1 h3
    clear * - ht hmul1 h2 h3 h4 hB1L; dsimp only [B₁] at *; omega
  have hck_s : (tmChunkLinear boolBitEnc).spaceOf (R₂ * R₃ + R₂ * R₃, T) ≤ 200 * ((numW1 + 1) * S) := by
    rw [hB1_eq]
    have hs := tmChunkLinear_spaceOf_le boolBitEnc B₁ T
    rw [br2_listBitEnc_bool_len, hTlen] at hs
    have h2 : numW1 * B₁ ≤ 2 * ((numW1 + 1) * S) := by
      calc numW1 * B₁ ≤ (numW1 + 1) * (2 * S) := Nat.mul_le_mul (Nat.le_succ _) hB1_le_2S
        _ = 2 * ((numW1 + 1) * S) := by ring
    have h3 : N ≤ 2 * ((numW1 + 1) * S) := le_trans hN_le_2S (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left S (Nat.succ_pos _)))
    have h4 : 1 ≤ (numW1 + 1) * S := Nat.mul_pos (Nat.succ_pos _) hS1
    clear * - hs h2 h3 h4 hB1L; dsimp only [B₁] at *; omega
  have hChL' : (listBitEnc (listBitEnc boolBitEnc) (chunkLinear (R₂ * R₃ + R₂ * R₃) T)).length ≤ 25 * ((numW1 + 1) * S) := by
    rw [hB1_eq]; exact hChL
  have ⟨hCk_t0, hCk_s0⟩ := br2_comp_ts _ (tmChunkLinear boolBitEnc) inp hCkp_t hCkp_s hck_t hck_s hInL hCkp_o hChL'
  have hCk_t := le_trans hCk_t0 (by clear * - hKT_base hS_KT hS_le_mul hKS_base h1_KT h1_KS hN_KT; omega : _ ≤ 2 * 10 ^ 5 * KT)
  have hCk_s := le_trans hCk_s0 (by clear * - hKS_base hS_KS hS_le_mul h1_KS hN_KS; omega : _ ≤ 2 * 10 ^ 4 * KS)
  have ⟨hScIn_t, hScIn_s, hScIn_o⟩ := br2_pair_ts _ _ inp hP_t hP_s hCk_t hCk_s hInL hPL hChL'
  -- ScanMap over chunks
  have hScT := CompressedConvolution.tmListScanMap_timeOf_le TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) (listBitEnc natEnc)
    decodeOneSubblockFn tmDecodeOneSubblock (params, chunks)
  have hScS := CompressedConvolution.tmListScanMap_spaceOf_le TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) (listBitEnc natEnc)
    decodeOneSubblockFn tmDecodeOneSubblock (params, chunks)
  dsimp only at hScT hScS
  have hTimeSum := listScanTime_le_of_uniform decodeOneSubblockFn
    (fun q => 2 * tmDecodeOneSubblock.timeOf q + 6 * (TapeSubroutines.nat4Enc q.1).length +
      8 * (listBitEnc boolBitEnc q.2).length + 18 * (TapeSubroutines.nat4Enc (decodeOneSubblockFn q).1).length +
      6 * (listBitEnc natEnc (decodeOneSubblockFn q).2).length + 52)
    (fun s => s = params) (3 * C0 * N ^ 7) params chunks rfl (fun s sub hs hsub => by
      subst hs
      have hlen_sub : sub.length = B₁ := hcm.2.1 sub hsub
      have hst := hCone R₂ R₃ W₁ P sub hR₂ hR₃ hPl hWl hlen_sub
      have hCone_le : Cone ≤ C0 := by dsimp only [C0]; omega
      have hst_t : tmDecodeOneSubblock.timeOf (params, sub) ≤ C0 * N ^ 7 :=
        le_trans hst.1 (Nat.mul_le_mul_right _ hCone_le)
      have hsubL : (listBitEnc boolBitEnc sub).length ≤ 8 * S := by
        rw [br2_listBitEnc_bool_len, hlen_sub]
        have hr : 8 * S = 8 * (R₂ * R₃) + 8 * R₂ + 8 * R₃ + 8 := by dsimp only [S]; ring
        have hr2 : 4 * B₁ = 8 * (R₂ * R₃) := by dsimp only [B₁]; ring
        rw [hr, hr2]; omega
      have hdecL : (listBitEnc natEnc (syndromeDecode (params, bitsToSyndromeWords R₂ sub))).length ≤ 6 * S := by
        have hlen_d := syndromeDecode_length_le (params, bitsToSyndromeWords R₂ sub)
        have hall : ∀ u ∈ syndromeDecode (params, bitsToSyndromeWords R₂ sub), (natEnc u).length ≤ R₂ + 1 := fun u hu =>
          le_trans (natEnc_length_mono (le_of_lt (syndromeDecode_lt_W1 _ u hu))) hWl
        have h1 := br2_listBitEnc_nat_le _ (R₂ + 1) hall
        have h2 : R₃ * (2 * (R₂ + 1) + 2) ≤ 6 * S := by
          have ha : R₃ * (2 * (R₂ + 1) + 2) = 2 * (R₂ * R₃) + 4 * R₃ := by ring
          have hb : 6 * S = 6 * (R₂ * R₃) + 6 * R₂ + 6 * R₃ + 6 := by dsimp only [S]; ring
          rw [ha, hb]; omega
        exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen_d) h2)
      have hN7_C4 : 10 ^ 4 * N ^ 7 ≤ C0 * N ^ 7 := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
      have hr3 : 3 * C0 * N ^ 7 = 3 * (C0 * N ^ 7) := by ring
      refine ⟨?_, rfl⟩
      dsimp only [decodeOneSubblockFn, params]; rw [hr3]
      dsimp only [params] at hst_t hPL hdecL
      clear * - hst_t hPL hsubL hdecL hS_le_N7 hS1 hN7_C4; omega)
  have hSpaceMax := listScanSpace_le_of_uniform decodeOneSubblockFn
    (fun q => tmDecodeOneSubblock.spaceOf q + 4 * (TapeSubroutines.nat4Enc q.1).length +
      2 * (listBitEnc boolBitEnc q.2).length + 4 * (TapeSubroutines.nat4Enc (decodeOneSubblockFn q).1).length +
      2 * (listBitEnc natEnc (decodeOneSubblockFn q).2).length + 12)
    (fun s => s = params) (2 * C0 * S) params chunks rfl (fun s sub hs hsub => by
      subst hs
      have hlen_sub : sub.length = B₁ := hcm.2.1 sub hsub
      have hst := hCone R₂ R₃ W₁ P sub hR₂ hR₃ hPl hWl hlen_sub
      have hCone_le : Cone ≤ C0 := by dsimp only [C0]; omega
      have hst_s : tmDecodeOneSubblock.spaceOf (params, sub) ≤ C0 * S :=
        le_trans hst.2 (Nat.mul_le_mul_right _ hCone_le)
      have hsubL : (listBitEnc boolBitEnc sub).length ≤ 8 * S := by
        rw [br2_listBitEnc_bool_len, hlen_sub]
        have hr : 8 * S = 8 * (R₂ * R₃) + 8 * R₂ + 8 * R₃ + 8 := by dsimp only [S]; ring
        have hr2 : 4 * B₁ = 8 * (R₂ * R₃) := by dsimp only [B₁]; ring
        rw [hr, hr2]; omega
      have hdecL : (listBitEnc natEnc (syndromeDecode (params, bitsToSyndromeWords R₂ sub))).length ≤ 6 * S := by
        have hlen_d := syndromeDecode_length_le (params, bitsToSyndromeWords R₂ sub)
        have hall : ∀ u ∈ syndromeDecode (params, bitsToSyndromeWords R₂ sub), (natEnc u).length ≤ R₂ + 1 := fun u hu =>
          le_trans (natEnc_length_mono (le_of_lt (syndromeDecode_lt_W1 _ u hu))) hWl
        have h1 := br2_listBitEnc_nat_le _ (R₂ + 1) hall
        have h2 : R₃ * (2 * (R₂ + 1) + 2) ≤ 6 * S := by
          have ha : R₃ * (2 * (R₂ + 1) + 2) = 2 * (R₂ * R₃) + 4 * R₃ := by ring
          have hb : 6 * S = 6 * (R₂ * R₃) + 6 * R₂ + 6 * R₃ + 6 := by dsimp only [S]; ring
          rw [ha, hb]; omega
        exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen_d) h2)
      have hS_C4 : 10 ^ 4 * S ≤ C0 * S := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
      have hr2 : 2 * C0 * S = 2 * (C0 * S) := by ring
      refine ⟨?_, rfl⟩
      dsimp only [decodeOneSubblockFn, params]; rw [hr2]
      dsimp only [params] at hst_s hPL hdecL
      clear * - hst_s hPL hsubL hdecL hS1 hS_C4; omega)
  have hMapEq : listScanMap decodeOneSubblockFn params chunks = decodeAllSubblocks inp :=
    listScanMap_const (fun p sub => syndromeDecode (p, bitsToSyndromeWords p.1.1 sub)) params chunks
  rw [hMapEq] at hScT hScS
  have hKT_C4 : 10 ^ 4 * KT ≤ C0 * KT := Nat.mul_le_mul_right KT (by dsimp only [C0]; omega)
  have hKS_C4 : 10 ^ 4 * KS ≤ C0 * KS := Nat.mul_le_mul_right KS (by dsimp only [C0]; omega)
  have hSc_t : (CompressedConvolution.tmListScanMap TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) (listBitEnc natEnc)
      decodeOneSubblockFn tmDecodeOneSubblock).timeOf (params, chunkLinear (R₂ * R₃ + R₂ * R₃) T) ≤ 5 * (C0 * KT) := by
    rw [hB1_eq]
    have hmul : chunks.length * (3 * C0 * N ^ 7) ≤ 3 * (C0 * KT) := by
      rw [hcm.1]
      calc numW1 * (3 * C0 * N ^ 7) = 3 * (C0 * (numW1 * N ^ 7)) := by ring
        _ ≤ 3 * (C0 * ((numW1 + 1) * N ^ 7)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left C0 (Nat.mul_le_mul_right _ (Nat.le_succ _)))
        _ ≤ 3 * (C0 * KT) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left C0 hKT_base)
    have hP_KT : (TapeSubroutines.nat4Enc params).length ≤ 32 * KT := le_trans hPL (Nat.mul_le_mul_left 32 (le_trans (Nat.le_mul_of_pos_left S (Nat.succ_pos _)) hS_KT))
    have hOut_KT : (listBitEnc (listBitEnc natEnc) (decodeAllSubblocks inp)).length ≤ 14 * KT :=
      le_trans hOutL (Nat.mul_le_mul_left 14 hS_KT)
    dsimp only [chunks] at hScT hTimeSum hmul
    clear * - hScT hTimeSum hmul hP_KT hOut_KT h1_KT hKT_C hKT_C4; omega
  have hSc_s : (CompressedConvolution.tmListScanMap TapeSubroutines.nat4Enc (listBitEnc boolBitEnc) (listBitEnc natEnc)
      decodeOneSubblockFn tmDecodeOneSubblock).spaceOf (params, chunkLinear (R₂ * R₃ + R₂ * R₃) T) ≤ 100 * (C0 * KS) := by
    rw [hB1_eq]
    have hInP : (pairBitEnc TapeSubroutines.nat4Enc (listBitEnc (listBitEnc boolBitEnc)) (params, chunks)).length ≤ 100 * KS := by
      rw [pairBitEnc_length]; dsimp only; clear * - hPL hChL hS_KS hKS_base h1_KS; omega
    have h2S : 2 * C0 * S ≤ 2 * (C0 * KS) := by
      have hr : 2 * C0 * S = 2 * (C0 * S) := by ring
      rw [hr]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C0 hS_KS)
    dsimp only [chunks] at hScS hSpaceMax hInP
    clear * - hScS hSpaceMax h2S hPL hOutL hInP hS_KS hKS_base h1_KS hKS_C hKS_C4; omega
  have hOutL_KT : (listBitEnc (listBitEnc natEnc)
      (listScanMap decodeOneSubblockFn params (chunkLinear (R₂ * R₃ + R₂ * R₃) T))).length ≤ 14 * KT := by
    rw [hB1_eq, hMapEq]; exact le_trans hOutL (Nat.mul_le_mul_left 14 hS_KT)
  have hOutL_KS : (listBitEnc (listBitEnc natEnc)
      (listScanMap decodeOneSubblockFn params (chunkLinear (R₂ * R₃ + R₂ * R₃) T))).length ≤ 14 * KS := by
    rw [hB1_eq, hMapEq]; exact le_trans hOutL (Nat.mul_le_mul_left 14 hKS_base)
  have hAll_t := (br2_comp_ts _ _ inp hScIn_t hScIn_s hSc_t hSc_s hInL hScIn_o hOutL_KT).1
  have hAll_s := (br2_comp_ts _ _ inp hScIn_t hScIn_s hSc_t hSc_s hInL hScIn_o hOutL_KS).2
  have hmT : 10 ^ 5 * C0 * KT = 10 ^ 5 * (C0 * KT) := by ring
  have hmS : 10 ^ 5 * C0 * KS = 10 ^ 5 * (C0 * KS) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmDecodeAllSubblocks; rw [br2_tmSpecCongr_timeOf, hmT]
    exact le_trans hAll_t (by clear * - hS_KT hS_le_mul h1_KT hKT_C hKT_C4; omega)
  · unfold tmDecodeAllSubblocks; rw [br2_tmSpecCongr_spaceOf, hmS]
    exact le_trans hAll_s (by clear * - hS_KS hKS_base hS_le_mul h1_KS hKS_C hKS_C4; omega)

attribute [irreducible] tmDecodeAllSubblocks

/-! ## Section 2: Local Offset Clipping (`clipLocalOffsets`, `tmClipLocalOffsets`) -/

private def filterLeStepFn (q : ℕ × ℕ) : List ℕ × ℕ :=
  (if decide (q.2 ≤ q.1) then [q.2] else [], q.1)

private lemma listScanRev_filterLeStepFn (lim : ℕ) (xs : List ℕ) :
    (listScanRev filterLeStepFn lim xs).1 = lim ∧
    (listScanRev filterLeStepFn lim xs).2.reverse = xs.filter (fun r => decide (r ≤ lim)) := by
  induction xs with
  | nil => simp [listScanRev]
  | cons x rest ih =>
    simp only [listScanRev, filterLeStepFn, List.filter_cons]
    refine ⟨ih.1, ?_⟩
    cases h : decide (x ≤ lim) with
    | true => simp [ih.2]
    | false => simp [ih.2]

private noncomputable def tmFilterLeStep :
    TM2Spec nat2Enc (pairBitEnc (listBitEnc natEnc) natEnc) filterLeStepFn :=
  let mLim := TM2Spec.fst natEnc natEnc
  let mR := TM2Spec.snd natEnc natEnc
  let mLe := TM2Spec.comp (TM2Spec.pair mR mLim) tmNatLe
  let mCNil := TM2Spec.const nat2Enc (listBitEnc natEnc) []
  let mSing := TM2Spec.comp (TM2Spec.pair mR mCNil) (tmListCons natEnc)
  let mEmit := TM2Spec.cond mLe mSing mCNil
  tmSpecCongr (TM2Spec.pair mEmit mLim) (fun _ => rfl)

private lemma tmFilterLeStep_bounds (lim r Wloc : ℕ)
    (hW : 1 ≤ Wloc) (hlim : (natEnc lim).length ≤ Wloc) (hr : (natEnc r).length ≤ Wloc) :
    tmFilterLeStep.timeOf (lim, r) ≤ 10 ^ 4 * Wloc ∧
    tmFilterLeStep.spaceOf (lim, r) ≤ 3000 * Wloc := by
  have hInL : (nat2Enc (lim, r)).length ≤ 5 * Wloc := by rw [pairBitEnc_length]; dsimp only; omega
  have hNil0 : (listBitEnc natEnc ([] : List ℕ)).length ≤ 0 := by simp [listBitEnc]
  have hB1 : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have hSingL : (listBitEnc natEnc [r]).length ≤ 4 * Wloc := by
    rw [br2_listBitEnc_cons_len]; simp only [listBitEnc, List.length_nil]; clear * - hr hW; omega
  have hEmitL : (listBitEnc natEnc (if decide (r ≤ lim) then [r] else [])).length ≤ 4 * Wloc := by
    split_ifs <;> first | exact hSingL | simp [listBitEnc]
  have ⟨hLim_t, hLim_s⟩ := br2_fst_ts natEnc natEnc (lim, r) hlim hr
  have ⟨hR_t, hR_s⟩ := br2_snd_ts natEnc natEnc (lim, r) hlim hr
  have ⟨hLep_t, hLep_s, hLep_o⟩ := br2_pair_ts _ _ (lim, r) hR_t hR_s hLim_t hLim_s hInL hr hlim
  have hle_t : tmNatLe.timeOf (r, lim) ≤ 60 * Wloc := le_trans (tmNatLe_timeOf_le _) (by dsimp only; clear * - hr hlim hW; omega)
  have hle_s : tmNatLe.spaceOf (r, lim) ≤ 30 * Wloc := le_trans (tmNatLe_spaceOf_le _) (by dsimp only; clear * - hr hlim hW; omega)
  have ⟨hLe_t, hLe_s⟩ := br2_comp_ts _ tmNatLe (lim, r) hLep_t hLep_s hle_t hle_s hInL hLep_o (hB1 _)
  have ⟨hCN_t, hCN_s⟩ := br2_const_ts nat2Enc (listBitEnc natEnc) [] (lim, r) hInL hNil0
  have ⟨hSp_t, hSp_s, hSp_o⟩ := br2_pair_ts _ _ (lim, r) hR_t hR_s hCN_t hCN_s hInL hr hNil0
  have hcons_t : (tmListCons natEnc).timeOf (r, []) ≤ 40 * Wloc := by
    have h := tmListCons_timeOf_le natEnc (r, []); simp only [listBitEnc, List.length_nil] at h; clear * - h hr hW; omega
  have hcons_s : (tmListCons natEnc).spaceOf (r, []) ≤ 20 * Wloc := by
    have h := tmListCons_spaceOf_le natEnc (r, []); simp only [listBitEnc, List.length_nil] at h; clear * - h hr hW; omega
  have ⟨hSing_t, hSing_s⟩ := br2_comp_ts _ (tmListCons natEnc) (lim, r) hSp_t hSp_s hcons_t hcons_s hInL hSp_o hSingL
  let mCNil := TM2Spec.const nat2Enc (listBitEnc natEnc) []
  let mSing := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) mCNil) (tmListCons natEnc)
  have hbr_t : (if decide (r ≤ lim) then mSing.timeOf (lim, r) else mCNil.timeOf (lim, r)) ≤ 1000 * Wloc := by
    split_ifs <;> dsimp only [mSing, mCNil] <;> clear * - hSing_t hCN_t hW <;> omega
  have hbr_s : (if decide (r ≤ lim) then mSing.spaceOf (lim, r) else mCNil.spaceOf (lim, r)) ≤ 400 * Wloc := by
    split_ifs <;> dsimp only [mSing, mCNil] <;> clear * - hSing_s hCN_s hW <;> omega
  have ⟨hEm_t, hEm_s⟩ := br2_cond_ts _ mSing mCNil (lim, r) hLe_t hLe_s hbr_t hbr_s hInL hEmitL
  have ⟨hAll_t, hAll_s, _⟩ := br2_pair_ts _ _ (lim, r) hEm_t hEm_s hLim_t hLim_s hInL hEmitL hlim
  dsimp only [mSing, mCNil] at hAll_t hAll_s
  refine ⟨?_, ?_⟩
  · unfold tmFilterLeStep; dsimp only [tmSpecCongr]; clear * - hAll_t hW; omega
  · unfold tmFilterLeStep; dsimp only [tmSpecCongr]; clear * - hAll_s hW; omega

attribute [irreducible] tmFilterLeStep

private noncomputable def tmFilterLeList :
    TM2Spec (pairBitEnc natEnc (listBitEnc natEnc)) (listBitEnc natEnc)
      (fun q => q.2.filter (fun r => decide (r ≤ q.1))) :=
  let mScan := tmListScanStream tmFilterLeStep
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd natEnc (listBitEnc natEnc))) (tmListReverse natEnc)
  tmSpecCongr mRaw (fun q => (listScanRev_filterLeStepFn q.1 q.2).2)

private lemma tmFilterLeList_bounds :
    ∃ C : ℕ, ∀ (lim Wloc : ℕ) (xs : List ℕ),
      1 ≤ Wloc → (natEnc lim).length ≤ Wloc → (∀ r ∈ xs, (natEnc r).length ≤ Wloc) →
      tmFilterLeList.timeOf (lim, xs) ≤ C * ((xs.length + 1) * Wloc) ∧
      tmFilterLeList.spaceOf (lim, xs) ≤ C * ((xs.length + 1) * Wloc) := by
  obtain ⟨Crev, hCrev⟩ := hasTSO_tmListReverse natEnc
  let C0 := Crev + 1
  refine ⟨10 ^ 6 * C0, fun lim Wloc xs hW hlim hxs => ?_⟩
  let K := (xs.length + 1) * Wloc
  have hW_K : Wloc ≤ K := Nat.le_mul_of_pos_left Wloc (Nat.succ_pos _)
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hXsL : (listBitEnc natEnc xs).length ≤ 4 * K := by
    have h1 := br2_listBitEnc_nat_le xs Wloc hxs
    calc (listBitEnc natEnc xs).length ≤ xs.length * (2 * Wloc + 2) := h1
      _ ≤ (xs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
      _ = 4 * K := by dsimp only [K]; ring
  have hInL : (pairBitEnc natEnc (listBitEnc natEnc) (lim, xs)).length ≤ 10 * K := by
    rw [pairBitEnc_length]; dsimp only; clear * - hlim hXsL hW_K h1_K; omega
  have hMeta : ∀ ys : List ℕ, (∀ r ∈ ys, (natEnc r).length ≤ Wloc) →
      (listScanRev filterLeStepFn lim ys).1 = lim ∧
      (listBitEnc natEnc (listScanRev filterLeStepFn lim ys).2).length ≤ 4 * ((ys.length + 1) * Wloc) ∧
      PrimeCounting.listScanTime natEnc natEnc natEnc filterLeStepFn tmFilterLeStep.timeOf lim ys ≤
        ys.length * (3 * 10 ^ 4 * Wloc) ∧
      PrimeCounting.listScanSpace natEnc natEnc natEnc filterLeStepFn tmFilterLeStep.spaceOf lim ys ≤
        5000 * Wloc := by
    intro ys; induction ys with
    | nil =>
      intro _
      simp only [listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, listBitEnc, List.length_nil]
      exact ⟨trivial, Nat.zero_le _, Nat.zero_le _, by clear * - hlim hW; omega⟩
    | cons y rest ih =>
      intro hyall
      have hy := hyall y (List.mem_cons_self ..)
      have hrec := ih (fun z hz => hyall z (List.mem_cons_of_mem y hz))
      have hst := tmFilterLeStep_bounds lim y Wloc hW hlim hy
      simp only [listScanRev, filterLeStepFn, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_cons]
      have hEL : (listBitEnc natEnc (if decide (y ≤ lim) then [y] else [])).length ≤ 4 * Wloc := by
        split_ifs
        · rw [br2_listBitEnc_cons_len]; simp only [listBitEnc, List.length_nil]; clear * - hy hW; omega
        · simp [listBitEnc]
      refine ⟨hrec.1, ?_, ?_, ?_⟩
      · rw [listBitEnc_append, List.length_append]
        have hr : 4 * ((rest.length + 1 + 1) * Wloc) = 4 * ((rest.length + 1) * Wloc) + 4 * Wloc := by ring
        rw [hr]; exact Nat.add_le_add hrec.2.1 hEL
      · have hr : (rest.length + 1) * (3 * 10 ^ 4 * Wloc) = 3 * 10 ^ 4 * Wloc + rest.length * (3 * 10 ^ 4 * Wloc) := by ring
        rw [hr]; clear * - hst hrec hlim hy hEL hW; omega
      · exact max_le (max_le (by clear * - hst hW; omega) (by clear * - hlim hy hEL hW; omega)) hrec.2.2.2
  have hM := hMeta xs hxs
  have hEmRevL : (listBitEnc natEnc (listScanRev filterLeStepFn lim xs).2).length ≤ 4 * K := hM.2.1
  have hOutL : (listBitEnc natEnc (listScanRev filterLeStepFn lim xs).2.reverse).length ≤ 4 * K := by
    rw [PrimeCounting.listBitEnc_reverse_length]; exact hEmRevL
  have hScOutL : (pairBitEnc natEnc (listBitEnc natEnc) (listScanRev filterLeStepFn lim xs)).length ≤ 10 * K := by
    rw [pairBitEnc_length, hM.1]; clear * - hlim hEmRevL hW_K h1_K; omega
  have hSc_t : (tmListScanStream tmFilterLeStep).timeOf (lim, xs) ≤ 10 ^ 5 * K := by
    have ht := tmListScanStream_timeOf_le tmFilterLeStep (lim, xs)
    dsimp only at ht; rw [hM.1] at ht
    have hmul : xs.length * (3 * 10 ^ 4 * Wloc) ≤ 3 * 10 ^ 4 * K := by
      have : xs.length * (3 * 10 ^ 4 * Wloc) = 3 * 10 ^ 4 * (xs.length * Wloc) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right Wloc (Nat.le_succ _))
    clear * - ht hM hmul hlim hXsL hW_K h1_K; omega
  have hSc_s : (tmListScanStream tmFilterLeStep).spaceOf (lim, xs) ≤ 10 ^ 5 * K := by
    have hs := tmListScanStream_spaceOf_le tmFilterLeStep (lim, xs)
    dsimp only at hs; rw [hM.1] at hs
    clear * - hs hM hlim hXsL hEmRevL hW_K h1_K; omega
  have hM1L : (natEnc (listScanRev filterLeStepFn lim xs).1).length ≤ Wloc := by rw [hM.1]; exact hlim
  have ⟨hSnd_t, hSnd_s⟩ := br2_snd_ts natEnc (listBitEnc natEnc) _ hM1L hEmRevL
  have ⟨hMid_t, hMid_s⟩ := br2_comp_ts _ _ (lim, xs) hSc_t hSc_s hSnd_t hSnd_s hInL hScOutL hEmRevL
  have hrev := hCrev (listScanRev filterLeStepFn lim xs).2 trivial; dsimp only at hrev
  have hCrev_le : Crev ≤ C0 := by dsimp only [C0]; omega
  have hrev_t : (tmListReverse natEnc).timeOf (listScanRev filterLeStepFn lim xs).2 ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hrev.1 (hr ▸ Nat.mul_le_mul hCrev_le (by clear * - hEmRevL h1_K; omega))
  have hrev_s : (tmListReverse natEnc).spaceOf (listScanRev filterLeStepFn lim xs).2 ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hrev.2.1 (hr ▸ Nat.mul_le_mul hCrev_le (by clear * - hEmRevL h1_K; omega))
  have ⟨hAll_t, hAll_s⟩ := br2_comp_ts _ (tmListReverse natEnc) (lim, xs) hMid_t hMid_s hrev_t hrev_s hInL hEmRevL hOutL
  have hm : 10 ^ 6 * C0 * K = 10 ^ 6 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmFilterLeList; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - hW_K h1_K hK_C; omega)
  · unfold tmFilterLeList; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - hW_K h1_K hK_C; omega)

attribute [irreducible] tmFilterLeList

/-- Clips local offsets `offs ⊂ [0, W₂)` to those satisfying `base + r ≤ clipN`, using only `Wloc`-bit
per-element arithmetic. -/
def clipLocalOffsets (q : ((ℕ × ℕ) × ℕ) × List ℕ) : List ℕ :=
  let base := q.1.1.1; let W₂ := q.1.1.2; let clipN := q.1.2; let offs := q.2
  if decide (base + W₂ ≤ clipN) then offs
  else if decide (base ≤ clipN) then offs.filter (fun r => decide (r ≤ clipN - base))
  else []

lemma clipLocalOffsets_spec (base W₂ clipN : ℕ) (offs : List ℕ) (hOffs : ∀ r ∈ offs, r < W₂) :
    (clipLocalOffsets (((base, W₂), clipN), offs)).map (base + ·) =
      (offs.map (base + ·)).filter (fun p => decide (p ≤ clipN)) := by
  unfold clipLocalOffsets; dsimp only
  by_cases h1 : base + W₂ ≤ clipN
  · simp only [h1, decide_true, ↓reduceIte]
    symm; apply List.filter_eq_self.mpr
    intro p hp
    rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
    have := hOffs r hr; simp only [decide_eq_true_eq]; omega
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : base ≤ clipN
    · simp only [h2, decide_true, ↓reduceIte, List.filter_map]
      congr 1; apply List.filter_congr; intro r _
      simp only [Function.comp_apply, decide_eq_decide]; omega
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil]
      symm; apply List.filter_eq_nil_iff.mpr
      intro p hp
      rcases List.mem_map.mp hp with ⟨r, _, rfl⟩
      simp only [decide_eq_true_eq]; omega

lemma clipLocalOffsets_mem {base W₂ clipN r : ℕ} {offs : List ℕ}
    (hr : r ∈ clipLocalOffsets (((base, W₂), clipN), offs)) : r ∈ offs := by
  unfold clipLocalOffsets at hr; dsimp only at hr
  split_ifs at hr
  · exact hr
  · exact (List.mem_filter.mp hr).1
  · cases hr

lemma clipLocalOffsets_length_le (q : ((ℕ × ℕ) × ℕ) × List ℕ) :
    (clipLocalOffsets q).length ≤ q.2.length := by
  unfold clipLocalOffsets; dsimp only
  split_ifs
  · exact le_rfl
  · exact List.length_filter_le _ _
  · simp

private abbrev clipCfgEnc := pairBitEnc nat2Enc natEnc
private abbrev clipInEnc := pairBitEnc clipCfgEnc (listBitEnc natEnc)

private noncomputable def tmClipMidBr :
    TM2Spec clipInEnc (listBitEnc natEnc)
      (fun q => q.2.filter (fun r => decide (r ≤ q.1.2 - q.1.1.1))) :=
  let mCfg := TM2Spec.fst clipCfgEnc (listBitEnc natEnc)
  let mBase := TM2Spec.comp (TM2Spec.comp mCfg (TM2Spec.fst nat2Enc natEnc)) (TM2Spec.fst natEnc natEnc)
  let mClip := TM2Spec.comp mCfg (TM2Spec.snd nat2Enc natEnc)
  let mLim := TM2Spec.comp (TM2Spec.pair mClip mBase) tmNatSub
  let mOffs := TM2Spec.snd clipCfgEnc (listBitEnc natEnc)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mLim mOffs) tmFilterLeList) (fun _ => rfl)

private lemma tmClipMidBr_bounds :
    ∃ C : ℕ, ∀ (base W₂ clipN W Wloc : ℕ) (offs : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc base).length ≤ W → (natEnc W₂).length ≤ Wloc → (natEnc clipN).length ≤ W →
      base ≤ clipN → ¬ (base + W₂ ≤ clipN) →
      (∀ r ∈ offs, (natEnc r).length ≤ Wloc) →
      tmClipMidBr.timeOf (((base, W₂), clipN), offs) ≤ C * (W + (offs.length + 1) * Wloc) ∧
      tmClipMidBr.spaceOf (((base, W₂), clipN), offs) ≤ C * (W + (offs.length + 1) * Wloc) := by
  obtain ⟨Cf, hCf⟩ := tmFilterLeList_bounds
  let C0 := Cf + 1
  refine ⟨3 * 10 ^ 5 * C0, fun base W₂ clipN W Wloc offs hWloc hWW hBaseW hW2W hClipW hBLe hNotLe hOffs => ?_⟩
  let q : ((ℕ × ℕ) × ℕ) × List ℕ := (((base, W₂), clipN), offs)
  let K := W + (offs.length + 1) * Wloc
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have hWloc_K : Wloc ≤ K := le_trans hWW hW_K
  have h1_K : 1 ≤ K := le_trans hWloc hWloc_K
  have hOW_K : (offs.length + 1) * Wloc ≤ K := by dsimp only [K]; omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hLimLt : clipN - base < W₂ := by omega
  have hLimW : (natEnc (clipN - base)).length ≤ Wloc := le_trans (natEnc_length_mono (le_of_lt hLimLt)) hW2W
  have hW2W' : (natEnc W₂).length ≤ W := le_trans hW2W hWW
  have hBW2L : (nat2Enc (base, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hCfgL : (clipCfgEnc ((base, W₂), clipN)).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only; clear * - hBW2L hClipW hWloc hWW; omega
  have hOffsL : (listBitEnc natEnc offs).length ≤ 4 * K := by
    have h1 := br2_listBitEnc_nat_le offs Wloc hOffs
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * ((offs.length + 1) * Wloc) := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
    omega
  have hInL : (clipInEnc q).length ≤ 32 * K := by
    rw [pairBitEnc_length]; dsimp only [q]; clear * - hCfgL hOffsL hW_K h1_K; omega
  have ⟨hCfg_t, hCfg_s⟩ := br2_fst_ts clipCfgEnc (listBitEnc natEnc) q hCfgL hOffsL
  have ⟨hOf_t, hOf_s⟩ := br2_snd_ts clipCfgEnc (listBitEnc natEnc) q hCfgL hOffsL
  have ⟨hBW_t, hBW_s⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc natEnc) q hCfg_t hCfg_s
    (br2_fst_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).1
    (br2_fst_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).2 hInL hCfgL hBW2L
  have ⟨hBa_t0, hBa_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) q hBW_t hBW_s
    (br2_fst_ts natEnc natEnc (base, W₂) hBaseW hW2W').1
    (br2_fst_ts natEnc natEnc (base, W₂) hBaseW hW2W').2 hInL hBW2L hBaseW
  have ⟨hCl_t0, hCl_s0⟩ := br2_comp_ts _ (TM2Spec.snd nat2Enc natEnc) q hCfg_t hCfg_s
    (br2_snd_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).1
    (br2_snd_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).2 hInL hCfgL hClipW
  have hBa_t := le_trans hBa_t0 (by clear * - hW_K h1_K; omega : _ ≤ 4000 * K)
  have hBa_s := le_trans hBa_s0 (by clear * - hW_K h1_K; omega : _ ≤ 1000 * K)
  have hCl_t := le_trans hCl_t0 (by clear * - hW_K h1_K; omega : _ ≤ 1000 * K)
  have hCl_s := le_trans hCl_s0 (by clear * - hW_K h1_K; omega : _ ≤ 500 * K)
  have ⟨hLp_t, hLp_s, hLp_o⟩ := br2_pair_ts _ _ q hCl_t hCl_s hBa_t hBa_s hInL hClipW hBaseW
  have hsub_t : tmNatSub.timeOf (clipN, base) ≤ 60 * W := le_trans (tmNatSub_timeOf_le _) (by dsimp only; clear * - hClipW hBaseW hWW hWloc; omega)
  have hsub_s : tmNatSub.spaceOf (clipN, base) ≤ 30 * W := le_trans (tmNatSub_spaceOf_le _) (by dsimp only; clear * - hClipW hBaseW hWW hWloc; omega)
  have ⟨hLim_t0, hLim_s0⟩ := br2_comp_ts _ tmNatSub q hLp_t hLp_s hsub_t hsub_s hInL hLp_o hLimW
  have hLim_t := le_trans hLim_t0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 5 * 10 ^ 4 * K)
  have hLim_s := le_trans hLim_s0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 10 ^ 4 * K)
  have ⟨hFp_t, hFp_s, hFp_o⟩ := br2_pair_ts _ _ q hLim_t hLim_s hOf_t hOf_s hInL hLimW hOffsL
  have hfl := hCf (clipN - base) Wloc offs hWloc hLimW hOffs
  have hCf_le : Cf ≤ C0 := by dsimp only [C0]; omega
  have hfl_t : tmFilterLeList.timeOf (clipN - base, offs) ≤ C0 * K := le_trans hfl.1 (Nat.mul_le_mul hCf_le hOW_K)
  have hfl_s : tmFilterLeList.spaceOf (clipN - base, offs) ≤ C0 * K := le_trans hfl.2 (Nat.mul_le_mul hCf_le hOW_K)
  have hOutL : (listBitEnc natEnc (offs.filter (fun r => decide (r ≤ clipN - base)))).length ≤ 4 * K := by
    have h1 := br2_listBitEnc_nat_le (offs.filter (fun r => decide (r ≤ clipN - base))) Wloc
      (fun r hr => hOffs r (List.mem_filter.mp hr).1)
    have hlen_le : (offs.filter (fun r => decide (r ≤ clipN - base))).length ≤ offs.length := List.length_filter_le _ _
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * K := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
        _ ≤ 4 * K := Nat.mul_le_mul_left 4 hOW_K
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen_le) h2)
  have ⟨hAll_t, hAll_s⟩ := br2_comp_ts _ tmFilterLeList q hFp_t hFp_s hfl_t hfl_s hInL hFp_o hOutL
  have hm : 3 * 10 ^ 5 * C0 * K = 3 * 10 ^ 5 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmClipMidBr; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - hW_K hWloc_K h1_K hK_C; omega)
  · unfold tmClipMidBr; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - hW_K hWloc_K h1_K hK_C; omega)

attribute [irreducible] tmClipMidBr

private noncomputable def tmClipElseBr :
    TM2Spec clipInEnc (listBitEnc natEnc)
      (fun q => if decide (q.1.1.1 ≤ q.1.2) then q.2.filter (fun r => decide (r ≤ q.1.2 - q.1.1.1)) else []) :=
  let mCfg := TM2Spec.fst clipCfgEnc (listBitEnc natEnc)
  let mBase := TM2Spec.comp (TM2Spec.comp mCfg (TM2Spec.fst nat2Enc natEnc)) (TM2Spec.fst natEnc natEnc)
  let mClip := TM2Spec.comp mCfg (TM2Spec.snd nat2Enc natEnc)
  let mCond := TM2Spec.comp (TM2Spec.pair mBase mClip) tmNatLe
  let mNil := TM2Spec.const clipInEnc (listBitEnc natEnc) []
  tmSpecCongr (TM2Spec.cond mCond tmClipMidBr mNil) (fun _ => rfl)

private lemma tmClipElseBr_bounds :
    ∃ C : ℕ, ∀ (base W₂ clipN W Wloc : ℕ) (offs : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc base).length ≤ W → (natEnc W₂).length ≤ Wloc → (natEnc clipN).length ≤ W →
      ¬ (base + W₂ ≤ clipN) →
      (∀ r ∈ offs, (natEnc r).length ≤ Wloc) →
      tmClipElseBr.timeOf (((base, W₂), clipN), offs) ≤ C * (W + (offs.length + 1) * Wloc) ∧
      tmClipElseBr.spaceOf (((base, W₂), clipN), offs) ≤ C * (W + (offs.length + 1) * Wloc) := by
  obtain ⟨Cmid, hCmid⟩ := tmClipMidBr_bounds
  let C0 := Cmid + 10 ^ 4
  refine ⟨10 * C0, fun base W₂ clipN W Wloc offs hWloc hWW hBaseW hW2W hClipW hNotLe hOffs => ?_⟩
  let q : ((ℕ × ℕ) × ℕ) × List ℕ := (((base, W₂), clipN), offs)
  let K := W + (offs.length + 1) * Wloc
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have h1_K : 1 ≤ K := le_trans (le_trans hWloc hWW) hW_K
  have hOW_K : (offs.length + 1) * Wloc ≤ K := by dsimp only [K]; omega
  have hW2W' : (natEnc W₂).length ≤ W := le_trans hW2W hWW
  have hBW2L : (nat2Enc (base, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hCfgL : (clipCfgEnc ((base, W₂), clipN)).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only; clear * - hBW2L hClipW hWloc hWW; omega
  have hOffsL : (listBitEnc natEnc offs).length ≤ 4 * K := by
    have h1 := br2_listBitEnc_nat_le offs Wloc hOffs
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * ((offs.length + 1) * Wloc) := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
    omega
  have hInL : (clipInEnc q).length ≤ 32 * K := by rw [pairBitEnc_length]; dsimp only [q]; clear * - hCfgL hOffsL hW_K h1_K; omega
  have ⟨hCfg_t, hCfg_s⟩ := br2_fst_ts clipCfgEnc (listBitEnc natEnc) q hCfgL hOffsL
  have ⟨hBW_t, hBW_s⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc natEnc) q hCfg_t hCfg_s
    (br2_fst_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).1
    (br2_fst_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).2 hInL hCfgL hBW2L
  have ⟨hBa_t0, hBa_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) q hBW_t hBW_s
    (br2_fst_ts natEnc natEnc (base, W₂) hBaseW hW2W').1
    (br2_fst_ts natEnc natEnc (base, W₂) hBaseW hW2W').2 hInL hBW2L hBaseW
  have ⟨hCl_t0, hCl_s0⟩ := br2_comp_ts _ (TM2Spec.snd nat2Enc natEnc) q hCfg_t hCfg_s
    (br2_snd_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).1
    (br2_snd_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).2 hInL hCfgL hClipW
  have hBa_t := le_trans hBa_t0 (by clear * - hW_K h1_K; omega : _ ≤ 4000 * K)
  have hBa_s := le_trans hBa_s0 (by clear * - hW_K h1_K; omega : _ ≤ 1000 * K)
  have hCl_t := le_trans hCl_t0 (by clear * - hW_K h1_K; omega : _ ≤ 1000 * K)
  have hCl_s := le_trans hCl_s0 (by clear * - hW_K h1_K; omega : _ ≤ 500 * K)
  have ⟨hCp_t, hCp_s, hCp_o⟩ := br2_pair_ts _ _ q hBa_t hBa_s hCl_t hCl_s hInL hBaseW hClipW
  have hle_t : tmNatLe.timeOf (base, clipN) ≤ 60 * W := le_trans (tmNatLe_timeOf_le _) (by dsimp only; clear * - hBaseW hClipW hWW hWloc; omega)
  have hle_s : tmNatLe.spaceOf (base, clipN) ≤ 30 * W := le_trans (tmNatLe_spaceOf_le _) (by dsimp only; clear * - hBaseW hClipW hWW hWloc; omega)
  have hB1 : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have ⟨hCnd_t0, hCnd_s0⟩ := br2_comp_ts _ tmNatLe q hCp_t hCp_s hle_t hle_s hInL hCp_o (hB1 _)
  have hCnd_t := le_trans hCnd_t0 (by clear * - hW_K h1_K; omega : _ ≤ 3 * 10 ^ 4 * K)
  have hCnd_s := le_trans hCnd_s0 (by clear * - hW_K h1_K; omega : _ ≤ 5000 * K)
  have hNil0 : (listBitEnc natEnc ([] : List ℕ)).length ≤ 0 := by simp [listBitEnc]
  have ⟨hNil_t, hNil_s⟩ := br2_const_ts clipInEnc (listBitEnc natEnc) [] q hInL hNil0
  have hbr : (if decide (base ≤ clipN) then tmClipMidBr.timeOf q else (TM2Spec.const clipInEnc (listBitEnc natEnc) []).timeOf q) ≤ C0 * K ∧
      (if decide (base ≤ clipN) then tmClipMidBr.spaceOf q else (TM2Spec.const clipInEnc (listBitEnc natEnc) []).spaceOf q) ≤ C0 * K := by
    by_cases hle : base ≤ clipN
    · simp only [hle, decide_true, ↓reduceIte]
      have hm := hCmid base W₂ clipN W Wloc offs hWloc hWW hBaseW hW2W hClipW hle hNotLe hOffs
      have hC_ge : Cmid ≤ C0 := by dsimp only [C0]; omega
      exact ⟨le_trans hm.1 (Nat.mul_le_mul_right K hC_ge), le_trans hm.2 (Nat.mul_le_mul_right K hC_ge)⟩
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hK_C4 : 10 ^ 4 * K ≤ C0 * K := Nat.mul_le_mul_right K (by dsimp only [C0]; omega)
      exact ⟨by clear * - hNil_t h1_K hK_C4; omega, by clear * - hNil_s h1_K hK_C4; omega⟩
  have hOutL : (listBitEnc natEnc (if decide (base ≤ clipN) then offs.filter (fun r => decide (r ≤ clipN - base)) else [])).length ≤ 4 * K := by
    split_ifs
    · have h1 := br2_listBitEnc_nat_le (offs.filter (fun r => decide (r ≤ clipN - base))) Wloc
        (fun r hr => hOffs r (List.mem_filter.mp hr).1)
      have hlen_le := List.length_filter_le (fun r => decide (r ≤ clipN - base)) offs
      have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * K := by
        calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
          _ = 4 * ((offs.length + 1) * Wloc) := by ring
          _ ≤ 4 * K := Nat.mul_le_mul_left 4 hOW_K
      exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen_le) h2)
    · simp [listBitEnc]
  have ⟨hAll_t, hAll_s⟩ := br2_cond_ts _ tmClipMidBr (TM2Spec.const clipInEnc (listBitEnc natEnc) []) q hCnd_t hCnd_s hbr.1 hbr.2 hInL hOutL
  have hK_C4 : 10 ^ 4 * K ≤ C0 * K := Nat.mul_le_mul_right K (by dsimp only [C0]; omega)
  have hm : 10 * C0 * K = 10 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmClipElseBr; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - h1_K hK_C4; omega)
  · unfold tmClipElseBr; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - h1_K hK_C4; omega)

attribute [irreducible] tmClipElseBr

/-- `TM2Spec` clipping local offsets `offs ⊂ [0, W₂)` to `base + r ≤ clipN` in `O(W + (|offs| + 1) * Wloc)` time and space. -/
noncomputable def tmClipLocalOffsets :
    TM2Spec clipInEnc (listBitEnc natEnc) clipLocalOffsets :=
  let mCfg := TM2Spec.fst clipCfgEnc (listBitEnc natEnc)
  let mBW := TM2Spec.comp mCfg (TM2Spec.fst nat2Enc natEnc)
  let mEnd := TM2Spec.comp mBW tmNatAdd
  let mClip := TM2Spec.comp mCfg (TM2Spec.snd nat2Enc natEnc)
  let mCond := TM2Spec.comp (TM2Spec.pair mEnd mClip) tmNatLe
  let mOffs := TM2Spec.snd clipCfgEnc (listBitEnc natEnc)
  tmSpecCongr (TM2Spec.cond mCond mOffs tmClipElseBr) (fun _ => rfl)

lemma tmClipLocalOffsets_bounds :
    ∃ C : ℕ, ∀ (base W₂ clipN W Wloc : ℕ) (offs : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc (base + W₂)).length ≤ W → (natEnc W₂).length ≤ Wloc → (natEnc clipN).length ≤ W →
      (∀ r ∈ offs, (natEnc r).length ≤ Wloc) →
      tmClipLocalOffsets.timeOf (((base, W₂), clipN), offs) ≤ C * (W + (offs.length + 1) * Wloc) ∧
      tmClipLocalOffsets.spaceOf (((base, W₂), clipN), offs) ≤ C * (W + (offs.length + 1) * Wloc) := by
  obtain ⟨Ce, hCe⟩ := tmClipElseBr_bounds
  let C0 := Ce + 10 ^ 4
  refine ⟨10 * C0, fun base W₂ clipN W Wloc offs hWloc hWW hEndW hW2W hClipW hOffs => ?_⟩
  let q : ((ℕ × ℕ) × ℕ) × List ℕ := (((base, W₂), clipN), offs)
  let K := W + (offs.length + 1) * Wloc
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have h1_K : 1 ≤ K := le_trans (le_trans hWloc hWW) hW_K
  have hOW_K : (offs.length + 1) * Wloc ≤ K := by dsimp only [K]; omega
  have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right base W₂)) hEndW
  have hW2W' : (natEnc W₂).length ≤ W := le_trans hW2W hWW
  have hBW2L : (nat2Enc (base, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hCfgL : (clipCfgEnc ((base, W₂), clipN)).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only; clear * - hBW2L hClipW hWloc hWW; omega
  have hOffsL : (listBitEnc natEnc offs).length ≤ 4 * K := by
    have h1 := br2_listBitEnc_nat_le offs Wloc hOffs
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * ((offs.length + 1) * Wloc) := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
    omega
  have hInL : (clipInEnc q).length ≤ 32 * K := by rw [pairBitEnc_length]; dsimp only [q]; clear * - hCfgL hOffsL hW_K h1_K; omega
  have ⟨hCfg_t, hCfg_s⟩ := br2_fst_ts clipCfgEnc (listBitEnc natEnc) q hCfgL hOffsL
  have ⟨hOf_t, hOf_s⟩ := br2_snd_ts clipCfgEnc (listBitEnc natEnc) q hCfgL hOffsL
  have ⟨hBW_t, hBW_s⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc natEnc) q hCfg_t hCfg_s
    (br2_fst_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).1
    (br2_fst_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).2 hInL hCfgL hBW2L
  have hadd_t : tmNatAdd.timeOf (base, W₂) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; clear * - hBaseW hW2W' hWW hWloc; omega)
  have hadd_s : tmNatAdd.spaceOf (base, W₂) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; clear * - hBaseW hW2W' hWW hWloc; omega)
  have ⟨hEnd_t0, hEnd_s0⟩ := br2_comp_ts _ tmNatAdd q hBW_t hBW_s hadd_t hadd_s hInL hBW2L hEndW
  have ⟨hCl_t0, hCl_s0⟩ := br2_comp_ts _ (TM2Spec.snd nat2Enc natEnc) q hCfg_t hCfg_s
    (br2_snd_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).1
    (br2_snd_ts nat2Enc natEnc ((base, W₂), clipN) hBW2L hClipW).2 hInL hCfgL hClipW
  have hEnd_t := le_trans hEnd_t0 (by clear * - hW_K h1_K; omega : _ ≤ 4000 * K)
  have hEnd_s := le_trans hEnd_s0 (by clear * - hW_K h1_K; omega : _ ≤ 1000 * K)
  have hCl_t := le_trans hCl_t0 (by clear * - hW_K h1_K; omega : _ ≤ 1000 * K)
  have hCl_s := le_trans hCl_s0 (by clear * - hW_K h1_K; omega : _ ≤ 500 * K)
  have ⟨hCp_t, hCp_s, hCp_o⟩ := br2_pair_ts _ _ q hEnd_t hEnd_s hCl_t hCl_s hInL hEndW hClipW
  have hle_t : tmNatLe.timeOf (base + W₂, clipN) ≤ 60 * W := le_trans (tmNatLe_timeOf_le _) (by dsimp only; clear * - hEndW hClipW hWW hWloc; omega)
  have hle_s : tmNatLe.spaceOf (base + W₂, clipN) ≤ 30 * W := le_trans (tmNatLe_spaceOf_le _) (by dsimp only; clear * - hEndW hClipW hWW hWloc; omega)
  have hB1 : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have ⟨hCnd_t0, hCnd_s0⟩ := br2_comp_ts _ tmNatLe q hCp_t hCp_s hle_t hle_s hInL hCp_o (hB1 _)
  have hCnd_t := le_trans hCnd_t0 (by clear * - hW_K h1_K; omega : _ ≤ 3 * 10 ^ 4 * K)
  have hCnd_s := le_trans hCnd_s0 (by clear * - hW_K h1_K; omega : _ ≤ 5000 * K)
  have hbr : (if decide (base + W₂ ≤ clipN) then (TM2Spec.snd clipCfgEnc (listBitEnc natEnc)).timeOf q else tmClipElseBr.timeOf q) ≤ C0 * K ∧
      (if decide (base + W₂ ≤ clipN) then (TM2Spec.snd clipCfgEnc (listBitEnc natEnc)).spaceOf q else tmClipElseBr.spaceOf q) ≤ C0 * K := by
    by_cases hle : base + W₂ ≤ clipN
    · simp only [hle, decide_true, ↓reduceIte]
      have hK_C4 : 10 ^ 4 * K ≤ C0 * K := Nat.mul_le_mul_right K (by dsimp only [C0]; omega)
      exact ⟨by clear * - hOf_t hW_K h1_K hK_C4; omega, by clear * - hOf_s hW_K h1_K hK_C4; omega⟩
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      have he := hCe base W₂ clipN W Wloc offs hWloc hWW hBaseW hW2W hClipW hle hOffs
      have hC_ge : Ce ≤ C0 := by dsimp only [C0]; omega
      exact ⟨le_trans he.1 (Nat.mul_le_mul_right K hC_ge), le_trans he.2 (Nat.mul_le_mul_right K hC_ge)⟩
  have hOutL : (listBitEnc natEnc (clipLocalOffsets q)).length ≤ 4 * K := by
    have h1 := br2_listBitEnc_nat_le (clipLocalOffsets q) Wloc (fun r hr => hOffs r (clipLocalOffsets_mem hr))
    have hlen_le := clipLocalOffsets_length_le q
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * K := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
        _ ≤ 4 * K := Nat.mul_le_mul_left 4 hOW_K
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen_le) h2)
  have ⟨hAll_t, hAll_s⟩ := br2_cond_ts _ (TM2Spec.snd clipCfgEnc (listBitEnc natEnc)) tmClipElseBr q hCnd_t hCnd_s hbr.1 hbr.2 hInL hOutL
  have hK_C4 : 10 ^ 4 * K ≤ C0 * K := Nat.mul_le_mul_right K (by dsimp only [C0]; omega)
  have hm : 10 * C0 * K = 10 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmClipLocalOffsets; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - h1_K hK_C4; omega)
  · unfold tmClipLocalOffsets; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - h1_K hK_C4; omega)

attribute [irreducible] tmClipLocalOffsets

/-! ## Section 3: Single `W₂`-Block Verification & Repair (`tmW2Step`) -/

/-- Boolean trigger indicating whether a `W₂`-block triggers the AKS fallback repair path. -/
def w2BlockNeedsAks (W₁ : ℕ) (subLists : List (List ℕ)) (trueCnt : ℕ) (isFlagged : Bool) : Bool :=
  isFlagged || decide ((flattenSubblockOffsets (W₁, subLists)).length ≠ trueCnt)

/-- Pure local-offset selector for a single `W₂`-block: uses decoded flattened offsets when unflagged
and count-certified, otherwise repairs the block via `aksOffsetsInBlock`. -/
def certifyW2GetOffs (q : (ℕ × ℕ) × (ℕ × (List (List ℕ) × (ℕ × Bool)))) : List ℕ :=
  let W₁ := q.1.1; let W₂ := q.1.2; let base := q.2.1
  let subLists := q.2.2.1; let trueCnt := q.2.2.2.1; let isFlagged := q.2.2.2.2
  if isFlagged then aksOffsetsInBlock (base, W₂)
  else
    let cand := flattenSubblockOffsets (W₁, subLists)
    if decide (cand.length = trueCnt) then cand else aksOffsetsInBlock (base, W₂)

private abbrev blkItemEnc := pairBitEnc (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc)
private abbrev w2GetInEnc := pairBitEnc nat2Enc (pairBitEnc natEnc blkItemEnc)
private abbrev w2UnflInEnc := pairBitEnc (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc)

private noncomputable def tmW2CheckCount (M : MulSpec) :
    TM2Spec w2UnflInEnc (listBitEnc natEnc)
      (fun q => if decide (q.1.length = q.2.1) then q.1 else aksOffsetsInBlock q.2.2) :=
  let mCand := TM2Spec.fst (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc)
  let mRest := TM2Spec.snd (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc)
  let mCnt := TM2Spec.comp mRest (TM2Spec.fst natEnc nat2Enc)
  let mBW := TM2Spec.comp mRest (TM2Spec.snd natEnc nat2Enc)
  let mLen := TM2Spec.comp mCand (CompressedConvolution.tmListLen natEnc)
  let mEq := TM2Spec.comp (TM2Spec.pair mLen mCnt) tmNatEq
  let mAks := TM2Spec.comp mBW (tmAksOffsetsInBlock M)
  tmSpecCongr (TM2Spec.cond mEq mCand mAks) (fun _ => rfl)

private lemma tmW2CheckCount_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (cand : List ℕ) (trueCnt base W₂ W Wloc : ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc (base + W₂)).length + 1 ≤ W → (natEnc trueCnt).length ≤ W →
      cand.length ≤ W₂ → (∀ r ∈ cand, (natEnc r).length ≤ Wloc) →
      let Klin := W + (cand.length + 1) * Wloc
      let Taks := if decide (cand.length = trueCnt) then 0
        else (W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1)
      let Saks := if decide (cand.length = trueCnt) then 0
        else (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W)
      (tmW2CheckCount M).timeOf (cand, (trueCnt, (base, W₂))) ≤ C * (Klin + Taks) ∧
      (tmW2CheckCount M).spaceOf (cand, (trueCnt, (base, W₂))) ≤ C * (Klin + Saks) := by
  obtain ⟨Caks, hCaks⟩ := tmAksOffsetsInBlock_bounds M
  let C0 := Caks + 10 ^ 5
  refine ⟨100 * C0, fun cand trueCnt base W₂ W Wloc hWloc hWW hBW hCntW hCandLen hCandW => ?_⟩
  intro Klin Taks Saks
  let q := (cand, (trueCnt, (base, W₂)))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  have hCW_K : (cand.length + 1) * Wloc ≤ Klin := by dsimp only [Klin]; omega
  have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right base W₂)) (by omega)
  have hW2W : (natEnc W₂).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left W₂ base)) (by omega)
  have hLenW : (natEnc cand.length).length ≤ W := le_trans (natEnc_length_mono hCandLen) hW2W
  have hCandL : (listBitEnc natEnc cand).length ≤ 4 * Klin := by
    have h1 := br2_listBitEnc_nat_le cand Wloc hCandW
    have h2 : cand.length * (2 * Wloc + 2) ≤ 4 * ((cand.length + 1) * Wloc) := by
      calc _ ≤ (cand.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((cand.length + 1) * Wloc) := by ring
    omega
  have hBWL : (nat2Enc (base, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hRestL : (pairBitEnc natEnc nat2Enc (trueCnt, (base, W₂))).length ≤ 10 * W := by
    rw [pairBitEnc_length]; dsimp only; clear * - hCntW hBWL hW; omega
  have hInL : (w2UnflInEnc q).length ≤ 20 * Klin := by
    rw [pairBitEnc_length]; dsimp only [q]; clear * - hCandL hRestL hW_K h1_K; omega
  have ⟨hCa_t, hCa_s⟩ := br2_fst_ts (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc) q hCandL hRestL
  have ⟨hRe_t, hRe_s⟩ := br2_snd_ts (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc) q hCandL hRestL
  have ⟨hCn_t0, hCn_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc nat2Enc) q hRe_t hRe_s
    (br2_fst_ts natEnc nat2Enc (trueCnt, (base, W₂)) hCntW hBWL).1
    (br2_fst_ts natEnc nat2Enc (trueCnt, (base, W₂)) hCntW hBWL).2 hInL hRestL hCntW
  have ⟨hBW_t0, hBW_s0⟩ := br2_comp_ts _ (TM2Spec.snd natEnc nat2Enc) q hRe_t hRe_s
    (br2_snd_ts natEnc nat2Enc (trueCnt, (base, W₂)) hCntW hBWL).1
    (br2_snd_ts natEnc nat2Enc (trueCnt, (base, W₂)) hCntW hBWL).2 hInL hRestL hBWL
  have hCn_t := le_trans hCn_t0 (by clear * - hW_K h1_K; omega : _ ≤ 1000 * Klin)
  have hCn_s := le_trans hCn_s0 (by clear * - hW_K h1_K; omega : _ ≤ 400 * Klin)
  have hBW_t := le_trans hBW_t0 (by clear * - hW_K h1_K; omega : _ ≤ 1000 * Klin)
  have hBW_s := le_trans hBW_s0 (by clear * - hW_K h1_K; omega : _ ≤ 400 * Klin)
  have hll_t : (CompressedConvolution.tmListLen natEnc).timeOf cand ≤ 300 * Klin := by
    have h := CompressedConvolution.tmListLen_timeOf_le natEnc cand; clear * - h hCandL h1_K; omega
  have hll_s : (CompressedConvolution.tmListLen natEnc).spaceOf cand ≤ 150 * Klin := by
    have h := CompressedConvolution.tmListLen_spaceOf_le natEnc cand; clear * - h hCandL h1_K; omega
  have ⟨hLn_t0, hLn_s0⟩ := br2_comp_ts _ (CompressedConvolution.tmListLen natEnc) q hCa_t hCa_s hll_t hll_s hInL hCandL hLenW
  have hLn_t := le_trans hLn_t0 (by clear * - hW_K h1_K; omega : _ ≤ 2000 * Klin)
  have hLn_s := le_trans hLn_s0 (by clear * - hW_K h1_K; omega : _ ≤ 800 * Klin)
  have ⟨hEqp_t, hEqp_s, hEqp_o⟩ := br2_pair_ts _ _ q hLn_t hLn_s hCn_t hCn_s hInL hLenW hCntW
  have heq_t : tmNatEq.timeOf (cand.length, trueCnt) ≤ 40 * W := le_trans (tmNatEq_timeOf_le _) (by dsimp only; clear * - hLenW hCntW hW; omega)
  have heq_s : tmNatEq.spaceOf (cand.length, trueCnt) ≤ 20 * W := le_trans (tmNatEq_spaceOf_le _) (by dsimp only; clear * - hLenW hCntW hW; omega)
  have hB1 : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have ⟨hEq_t0, hEq_s0⟩ := br2_comp_ts _ tmNatEq q hEqp_t hEqp_s heq_t heq_s hInL hEqp_o (hB1 _)
  have hEq_t := le_trans hEq_t0 (by clear * - hW_K h1_K; omega : _ ≤ 4 * 10 ^ 4 * Klin)
  have hEq_s := le_trans hEq_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Klin)
  have hAksL : (listBitEnc natEnc (aksOffsetsInBlock (base, W₂))).length ≤ 4 * ((W₂ + 1) * W) := by
    have hbd := br2_listBitEnc_nat_le (aksOffsetsInBlock (base, W₂)) W (fun r hr =>
      le_trans (natEnc_length_mono (le_of_lt (mem_aksOffsetsInBlock.mp hr).1)) hW2W)
    have hcnt : (aksOffsetsInBlock (base, W₂)).length ≤ W₂ := by
      unfold aksOffsetsInBlock; exact le_trans (List.length_filter_le _ _) (by simp)
    have h1 : W₂ * (2 * W + 2) ≤ 4 * ((W₂ + 1) * W) := by
      calc _ ≤ (W₂ + 1) * (4 * W) := Nat.mul_le_mul (Nat.le_succ W₂) (by omega)
        _ = 4 * ((W₂ + 1) * W) := by ring
    exact le_trans hbd (le_trans (Nat.mul_le_mul_right _ hcnt) h1)
  have hOutL_T : (listBitEnc natEnc (if decide (cand.length = trueCnt) then cand else aksOffsetsInBlock (base, W₂))).length ≤ 4 * (Klin + Taks) := by
    by_cases he : cand.length = trueCnt
    · simp only [he, decide_true, ↓reduceIte]; exact le_trans hCandL (by dsimp only [Taks]; omega)
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
      have h1 : (W₂ + 1) * W ≤ Taks := by
        dsimp only [Taks]; simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact le_trans (Nat.mul_le_mul_left _ hW27) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      clear * - hAksL h1; omega
  have hOutL_S : (listBitEnc natEnc (if decide (cand.length = trueCnt) then cand else aksOffsetsInBlock (base, W₂))).length ≤ 4 * (Klin + Saks) := by
    by_cases he : cand.length = trueCnt
    · simp only [he, decide_true, ↓reduceIte]; exact le_trans hCandL (by dsimp only [Saks]; omega)
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : (W₂ + 1) * W ≤ Saks := by
        dsimp only [Saks]; simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      clear * - hAksL h1; omega
  have hbr_t : (if decide (cand.length = trueCnt) then (TM2Spec.fst (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc)).timeOf q
      else (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc)) (TM2Spec.snd natEnc nat2Enc)) (tmAksOffsetsInBlock M)).timeOf q) ≤
      3 * (C0 * (Klin + Taks)) := by
    by_cases he : cand.length = trueCnt
    · simp only [he, decide_true, ↓reduceIte]
      have hK_C : 10 ^ 5 * Klin ≤ C0 * Klin := Nat.mul_le_mul_right Klin (by dsimp only [C0]; omega)
      have h1 : C0 * Klin ≤ C0 * (Klin + Taks) := Nat.mul_le_mul_left C0 (Nat.le_add_right _ _)
      clear * - hCa_t hW_K h1_K hK_C h1; omega
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      have haks := hCaks base W₂ W hW hBW
      have hCaks_le : Caks ≤ C0 := by dsimp only [C0]; omega
      have haks_t : (tmAksOffsetsInBlock M).timeOf (base, W₂) ≤ C0 * Taks := by
        dsimp only [Taks]; simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact le_trans haks.1 (Nat.mul_le_mul_right _ hCaks_le)
      have haks_s : (tmAksOffsetsInBlock M).spaceOf (base, W₂) ≤ C0 * Saks := by
        dsimp only [Saks]; simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact le_trans haks.2 (Nat.mul_le_mul_right _ hCaks_le)
      have ⟨hMA_t, _⟩ := br2_comp_ts _ (tmAksOffsetsInBlock M) q hBW_t hBW_s haks_t haks_s hInL hBWL hAksL
      have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
      have hW2_T : (W₂ + 1) * W ≤ Taks := by
        dsimp only [Taks]; simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact le_trans (Nat.mul_le_mul_left _ hW27) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have hKC : 10 ^ 5 * (Klin + Taks) ≤ C0 * (Klin + Taks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
      have hTC : C0 * Taks ≤ C0 * (Klin + Taks) := Nat.mul_le_mul_left C0 (Nat.le_add_left _ _)
      clear * - hMA_t hW_K h1_K hW2_T hKC hTC; omega
  have hbr_s : (if decide (cand.length = trueCnt) then (TM2Spec.fst (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc)).spaceOf q
      else (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc)) (TM2Spec.snd natEnc nat2Enc)) (tmAksOffsetsInBlock M)).spaceOf q) ≤
      3 * (C0 * (Klin + Saks)) := by
    by_cases he : cand.length = trueCnt
    · simp only [he, decide_true, ↓reduceIte]
      have hK_C : 10 ^ 5 * Klin ≤ C0 * Klin := Nat.mul_le_mul_right Klin (by dsimp only [C0]; omega)
      have h1 : C0 * Klin ≤ C0 * (Klin + Saks) := Nat.mul_le_mul_left C0 (Nat.le_add_right _ _)
      clear * - hCa_s hW_K h1_K hK_C h1; omega
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      have haks := hCaks base W₂ W hW hBW
      have hCaks_le : Caks ≤ C0 := by dsimp only [C0]; omega
      have haks_t : (tmAksOffsetsInBlock M).timeOf (base, W₂) ≤ C0 * Taks := by
        dsimp only [Taks]; simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact le_trans haks.1 (Nat.mul_le_mul_right _ hCaks_le)
      have haks_s : (tmAksOffsetsInBlock M).spaceOf (base, W₂) ≤ C0 * Saks := by
        dsimp only [Saks]; simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact le_trans haks.2 (Nat.mul_le_mul_right _ hCaks_le)
      have ⟨_, hMA_s⟩ := br2_comp_ts _ (tmAksOffsetsInBlock M) q hBW_t hBW_s haks_t haks_s hInL hBWL hAksL
      have hW2_S : (W₂ + 1) * W ≤ Saks := by
        dsimp only [Saks]; simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      have hKC : 10 ^ 5 * (Klin + Saks) ≤ C0 * (Klin + Saks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
      have hSC : C0 * Saks ≤ C0 * (Klin + Saks) := Nat.mul_le_mul_left C0 (Nat.le_add_left _ _)
      clear * - hMA_s hW_K h1_K hW2_S hKC hSC; omega
  have hAll_t := (br2_cond_ts _ (TM2Spec.fst (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc)) _ q hEq_t hEq_s hbr_t hbr_s hInL hOutL_T).1
  have hAll_s := (br2_cond_ts _ (TM2Spec.fst (listBitEnc natEnc) (pairBitEnc natEnc nat2Enc)) _ q hEq_t hEq_s hbr_t hbr_s hInL hOutL_S).2
  have hKTC : 10 ^ 5 * (Klin + Taks) ≤ C0 * (Klin + Taks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hKSC : 10 ^ 5 * (Klin + Saks) ≤ C0 * (Klin + Saks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hmT : 100 * C0 * (Klin + Taks) = 100 * (C0 * (Klin + Taks)) := by ring
  have hmS : 100 * C0 * (Klin + Saks) = 100 * (C0 * (Klin + Saks)) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmW2CheckCount; dsimp only [tmSpecCongr]; rw [hmT]
    exact le_trans hAll_t (by clear * - h1_K hKTC; omega)
  · unfold tmW2CheckCount; dsimp only [tmSpecCongr]; rw [hmS]
    exact le_trans hAll_s (by clear * - h1_K hKSC; omega)

attribute [irreducible] tmW2CheckCount

private lemma br2_w2GetIn_lens
    {W₁ W₂ base trueCnt W Wloc : ℕ} {isFlagged : Bool} {subLists : List (List ℕ)}
    (hWloc : 1 ≤ Wloc) (hWW : Wloc ≤ W)
    (hW1W : (natEnc W₁).length ≤ Wloc) (hW2W : (natEnc W₂).length ≤ Wloc)
    (hBW : (natEnc (base + W₂)).length + 1 ≤ W) (hCntW : (natEnc trueCnt).length ≤ W)
    (hSubLt : ∀ us ∈ subLists, ∀ u ∈ us, u < W₁) :
    let q := ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged))))
    let Klin := W + (subLists.length + subLists.flatten.length + 1) * Wloc
    (natEnc base).length ≤ W ∧
    (nat2Enc (W₁, W₂)).length ≤ 5 * Wloc ∧
    (listBitEnc (listBitEnc natEnc) subLists).length ≤ 10 * Klin ∧
    (pairBitEnc natEnc boolBitEnc (trueCnt, isFlagged)).length ≤ 5 * W ∧
    (blkItemEnc (subLists, (trueCnt, isFlagged))).length ≤ 30 * Klin ∧
    (pairBitEnc natEnc blkItemEnc (base, (subLists, (trueCnt, isFlagged)))).length ≤ 36 * Klin ∧
    (w2GetInEnc q).length ≤ 50 * Klin := by
  intro q Klin
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have hWloc_K : Wloc ≤ Klin := le_trans hWW hW_K
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  have hTot_K : (subLists.length + subLists.flatten.length + 1) * Wloc ≤ Klin := by dsimp only [Klin]; omega
  have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right base W₂)) (by omega)
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * Wloc := by rw [pairBitEnc_length]; dsimp only; omega
  have hSubsL : (listBitEnc (listBitEnc natEnc) subLists).length ≤ 10 * Klin := by
    have hgen : ∀ ss : List (List ℕ), (∀ us ∈ ss, ∀ u ∈ us, u < W₁) →
        (listBitEnc (listBitEnc natEnc) ss).length ≤ (ss.length + ss.flatten.length) * (4 * Wloc + 4) := by
      intro ss; induction ss with
      | nil => intro _; simp [listBitEnc]
      | cons us rest ih =>
        intro hlt
        have husL := br2_listBitEnc_nat_le us Wloc (fun u hu => le_trans (natEnc_length_mono (le_of_lt (hlt us (List.mem_cons_self ..) u hu))) hW1W)
        have hrec := ih (fun v hv => hlt v (List.mem_cons_of_mem us hv))
        rw [br2_listBitEnc_cons_len, List.length_cons, List.flatten_cons, List.length_append]
        have hr : (rest.length + 1 + (us.length + rest.flatten.length)) * (4 * Wloc + 4) =
            (1 + us.length) * (4 * Wloc + 4) + (rest.length + rest.flatten.length) * (4 * Wloc + 4) := by ring
        have h1 : 2 * (us.length * (2 * Wloc + 2)) + 2 ≤ (1 + us.length) * (4 * Wloc + 4) := by
          have : 2 * (us.length * (2 * Wloc + 2)) = us.length * (4 * Wloc + 4) := by ring
          have : (1 + us.length) * (4 * Wloc + 4) = (4 * Wloc + 4) + us.length * (4 * Wloc + 4) := by ring
          omega
        clear * - husL hrec hr h1; omega
    have h1 := hgen subLists hSubLt
    calc _ ≤ (subLists.length + subLists.flatten.length + 1) * (10 * Wloc) :=
          le_trans h1 (Nat.mul_le_mul (Nat.le_succ _) (by omega))
      _ = 10 * ((subLists.length + subLists.flatten.length + 1) * Wloc) := by ring
      _ ≤ 10 * Klin := Nat.mul_le_mul_left 10 hTot_K
  have hCFL : (pairBitEnc natEnc boolBitEnc (trueCnt, isFlagged)).length ≤ 5 * W := by
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; clear * - hCntW hW; omega
  have hBlkL : (blkItemEnc (subLists, (trueCnt, isFlagged))).length ≤ 30 * Klin := by
    rw [pairBitEnc_length]; dsimp only; clear * - hSubsL hCFL hW_K h1_K; omega
  have hBRL : (pairBitEnc natEnc blkItemEnc (base, (subLists, (trueCnt, isFlagged)))).length ≤ 36 * Klin := by
    rw [pairBitEnc_length]; dsimp only; clear * - hBaseW hBlkL hW_K h1_K; omega
  have hInL : (w2GetInEnc q).length ≤ 50 * Klin := by
    rw [pairBitEnc_length]; dsimp only [q]; clear * - hW12L hBRL hWloc_K h1_K; omega
  exact ⟨hBaseW, hW12L, hSubsL, hCFL, hBlkL, hBRL, hInL⟩

private noncomputable def tmW2Blk : TM2Spec w2GetInEnc blkItemEnc (fun q => q.2.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc natEnc blkItemEnc)) (TM2Spec.snd natEnc blkItemEnc)) (fun _ => rfl)

private lemma tmW2Blk_bounds :
    ∀ (W₁ W₂ base trueCnt W Wloc : ℕ) (isFlagged : Bool) (subLists : List (List ℕ)),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc (base + W₂)).length + 1 ≤ W → (natEnc trueCnt).length ≤ W →
      (∀ us ∈ subLists, ∀ u ∈ us, u < W₁) →
      let Klin := W + (subLists.length + subLists.flatten.length + 1) * Wloc
      tmW2Blk.timeOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ 4000 * Klin ∧
      tmW2Blk.spaceOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ 1500 * Klin := by
  intro W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt Klin
  let q := ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged))))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have hWloc_K : Wloc ≤ Klin := le_trans hWW hW_K
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  rcases br2_w2GetIn_lens hWloc hWW hW1W hW2W hBW hCntW hSubLt with ⟨hBaseW, hW12L, _, _, hBlkL, hBRL, hInL⟩
  have ⟨hBR_t, hBR_s⟩ := br2_snd_ts nat2Enc (pairBitEnc natEnc blkItemEnc) q hW12L hBRL
  have ⟨hBl_t0, hBl_s0⟩ := br2_comp_ts _ (TM2Spec.snd natEnc blkItemEnc) q hBR_t hBR_s
    (br2_snd_ts natEnc blkItemEnc _ hBaseW hBlkL).1 (br2_snd_ts natEnc blkItemEnc _ hBaseW hBlkL).2 hInL hBRL hBlkL
  refine ⟨?_, ?_⟩
  · unfold tmW2Blk; dsimp only [tmSpecCongr]; exact le_trans hBl_t0 (by clear * - hW_K hWloc_K h1_K; omega)
  · unfold tmW2Blk; dsimp only [tmSpecCongr]; exact le_trans hBl_s0 (by clear * - hW_K hWloc_K h1_K; omega)

attribute [irreducible] tmW2Blk

private noncomputable def tmW2CF : TM2Spec w2GetInEnc (pairBitEnc natEnc boolBitEnc) (fun q => q.2.2.2) :=
  tmSpecCongr (TM2Spec.comp tmW2Blk (TM2Spec.snd (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc))) (fun _ => rfl)

private lemma tmW2CF_bounds :
    ∀ (W₁ W₂ base trueCnt W Wloc : ℕ) (isFlagged : Bool) (subLists : List (List ℕ)),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc (base + W₂)).length + 1 ≤ W → (natEnc trueCnt).length ≤ W →
      (∀ us ∈ subLists, ∀ u ∈ us, u < W₁) →
      let Klin := W + (subLists.length + subLists.flatten.length + 1) * Wloc
      tmW2CF.timeOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ 10000 * Klin ∧
      tmW2CF.spaceOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ 3000 * Klin := by
  intro W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt Klin
  let q := ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged))))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  rcases br2_w2GetIn_lens hWloc hWW hW1W hW2W hBW hCntW hSubLt with ⟨_, _, hSubsL, hCFL, hBlkL, _, hInL⟩
  have ⟨hBl_t, hBl_s⟩ := tmW2Blk_bounds W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt
  have ⟨hCF_t0, hCF_s0⟩ := br2_comp_ts tmW2Blk (TM2Spec.snd (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc)) q hBl_t hBl_s
    (br2_snd_ts (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc) _ hSubsL hCFL).1
    (br2_snd_ts (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc) _ hSubsL hCFL).2 hInL hBlkL hCFL
  refine ⟨?_, ?_⟩
  · change tmW2CF.timeOf q ≤ _
    unfold tmW2CF; rw [br2_tmSpecCongr_timeOf]; exact le_trans hCF_t0 (by clear * - hW_K h1_K; omega)
  · change tmW2CF.spaceOf q ≤ _
    unfold tmW2CF; rw [br2_tmSpecCongr_spaceOf]; exact le_trans hCF_s0 (by clear * - hW_K h1_K; omega)

attribute [irreducible] tmW2CF

private noncomputable def tmW2UnflCand :
    TM2Spec w2GetInEnc (listBitEnc natEnc) (fun q => flattenSubblockOffsets (q.1.1, q.2.2.1)) :=
  let mW1 := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc natEnc blkItemEnc)) (TM2Spec.fst natEnc natEnc)
  let mSubs := TM2Spec.comp tmW2Blk (TM2Spec.fst (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc))
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mW1 mSubs) tmFlattenSubblockOffsets) (fun _ => rfl)

private noncomputable def tmW2UnflRest :
    TM2Spec w2GetInEnc (pairBitEnc natEnc nat2Enc) (fun q => (q.2.2.2.1, (q.2.1, q.1.2))) :=
  let mW2 := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc natEnc blkItemEnc)) (TM2Spec.snd natEnc natEnc)
  let mBase := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc natEnc blkItemEnc)) (TM2Spec.fst natEnc blkItemEnc)
  let mCnt := TM2Spec.comp tmW2CF (TM2Spec.fst natEnc boolBitEnc)
  tmSpecCongr (TM2Spec.pair mCnt (TM2Spec.pair mBase mW2)) (fun _ => rfl)

private lemma tmW2UnflCand_bounds :
    ∃ C : ℕ, ∀ (W₁ W₂ base trueCnt W Wloc : ℕ) (isFlagged : Bool) (subLists : List (List ℕ)),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc (base + W₂)).length + 1 ≤ W → (natEnc trueCnt).length ≤ W →
      subLists.length * W₁ = W₂ →
      (∀ us ∈ subLists, ∀ u ∈ us, u < W₁) →
      let Klin := W + (subLists.length + subLists.flatten.length + 1) * Wloc
      tmW2UnflCand.timeOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ C * Klin ∧
      tmW2UnflCand.spaceOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ C * Klin := by
  obtain ⟨Cfl, hCfl⟩ := tmFlattenSubblockOffsets_bounds
  let C0 := Cfl + 10 ^ 5
  refine ⟨10 * C0, fun W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hqW1 hSubLt => ?_⟩
  intro Klin
  let q := ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged))))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have hWloc_K : Wloc ≤ Klin := le_trans hWW hW_K
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  have hTot_K : (subLists.length + subLists.flatten.length + 1) * Wloc ≤ Klin := by dsimp only [Klin]; omega
  rcases br2_w2GetIn_lens hWloc hWW hW1W hW2W hBW hCntW hSubLt with ⟨_, hW12L, hSubsL_K, hCFL, hBlkL, hBRL, hInL⟩
  have hCandL : (listBitEnc natEnc (flattenSubblockOffsets (W₁, subLists))).length ≤ 4 * Klin := by
    have h1 := br2_listBitEnc_nat_le (flattenSubblockOffsets (W₁, subLists)) Wloc (fun r hr =>
      le_trans (natEnc_length_mono (le_of_lt (by have := flattenSubblockOffsets_lt W₁ subLists hSubLt r hr; rwa [hqW1] at this))) hW2W)
    rw [flattenSubblockOffsets_length_eq] at h1
    have h2 : subLists.flatten.length * (2 * Wloc + 2) ≤ 4 * Klin := by
      calc _ ≤ (subLists.length + subLists.flatten.length + 1) * (4 * Wloc) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * ((subLists.length + subLists.flatten.length + 1) * Wloc) := by ring
        _ ≤ 4 * Klin := Nat.mul_le_mul_left 4 hTot_K
    exact le_trans h1 h2
  have ⟨hW12_t, hW12_s⟩ := br2_fst_ts nat2Enc (pairBitEnc natEnc blkItemEnc) q hW12L hBRL
  have ⟨hW1_t0, hW1_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) q hW12_t hW12_s
    (br2_fst_ts natEnc natEnc (W₁, W₂) hW1W hW2W).1 (br2_fst_ts natEnc natEnc (W₁, W₂) hW1W hW2W).2 hInL hW12L hW1W
  have hW1_t := le_trans hW1_t0 (by clear * - hWloc_K h1_K; omega : _ ≤ 2500 * Klin)
  have hW1_s := le_trans hW1_s0 (by clear * - hWloc_K h1_K; omega : _ ≤ 1000 * Klin)
  have ⟨hBl_t, hBl_s⟩ := tmW2Blk_bounds W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt
  have ⟨hSu_t0, hSu_s0⟩ := br2_comp_ts tmW2Blk (TM2Spec.fst (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc)) q hBl_t hBl_s
    (br2_fst_ts (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc) _ hSubsL_K hCFL).1
    (br2_fst_ts (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc) _ hSubsL_K hCFL).2 hInL hBlkL hSubsL_K
  have hSu_t := le_trans hSu_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10000 * Klin)
  have hSu_s := le_trans hSu_s0 (by clear * - hW_K h1_K; omega : _ ≤ 3000 * Klin)
  have ⟨hFp_t, hFp_s, hFp_o⟩ := br2_pair_ts _ _ q hW1_t hW1_s hSu_t hSu_s hInL hW1W hSubsL_K
  have hfl := hCfl W₁ Wloc subLists hWloc hW1W (hqW1 ▸ hW2W) hSubLt; dsimp only at hfl
  have hCfl_le : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hfl_t : tmFlattenSubblockOffsets.timeOf (W₁, subLists) ≤ C0 * Klin := le_trans hfl.1 (Nat.mul_le_mul hCfl_le hTot_K)
  have hfl_s : tmFlattenSubblockOffsets.spaceOf (W₁, subLists) ≤ C0 * Klin := le_trans hfl.2 (Nat.mul_le_mul hCfl_le hTot_K)
  have ⟨hAll_t, hAll_s⟩ := br2_comp_ts _ tmFlattenSubblockOffsets q hFp_t hFp_s hfl_t hfl_s hInL hFp_o hCandL
  have hK_C5 : 10 ^ 5 * Klin ≤ C0 * Klin := Nat.mul_le_mul_right Klin (by dsimp only [C0]; omega)
  have hm : 10 * C0 * Klin = 10 * (C0 * Klin) := by ring
  refine ⟨?_, ?_⟩
  · change tmW2UnflCand.timeOf q ≤ _
    unfold tmW2UnflCand; rw [br2_tmSpecCongr_timeOf, hm]; exact le_trans hAll_t (by clear * - hWloc_K h1_K hK_C5; omega)
  · change tmW2UnflCand.spaceOf q ≤ _
    unfold tmW2UnflCand; rw [br2_tmSpecCongr_spaceOf, hm]; exact le_trans hAll_s (by clear * - hWloc_K h1_K hK_C5; omega)

private lemma tmW2UnflRest_bounds :
    ∀ (W₁ W₂ base trueCnt W Wloc : ℕ) (isFlagged : Bool) (subLists : List (List ℕ)),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc (base + W₂)).length + 1 ≤ W → (natEnc trueCnt).length ≤ W →
      (∀ us ∈ subLists, ∀ u ∈ us, u < W₁) →
      let Klin := W + (subLists.length + subLists.flatten.length + 1) * Wloc
      tmW2UnflRest.timeOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ 10 ^ 5 * Klin ∧
      tmW2UnflRest.spaceOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ 2 * 10 ^ 4 * Klin := by
  intro W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt Klin
  let q := ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged))))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have hWloc_K : Wloc ≤ Klin := le_trans hWW hW_K
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  have hW2W' : (natEnc W₂).length ≤ W := le_trans hW2W hWW
  rcases br2_w2GetIn_lens hWloc hWW hW1W hW2W hBW hCntW hSubLt with ⟨hBaseW, hW12L, _, hCFL, hBlkL, hBRL, hInL⟩
  have ⟨hW12_t, hW12_s⟩ := br2_fst_ts nat2Enc (pairBitEnc natEnc blkItemEnc) q hW12L hBRL
  have ⟨hBR_t, hBR_s⟩ := br2_snd_ts nat2Enc (pairBitEnc natEnc blkItemEnc) q hW12L hBRL
  have ⟨hW2_t0, hW2_s0⟩ := br2_comp_ts _ (TM2Spec.snd natEnc natEnc) q hW12_t hW12_s
    (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).1 (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).2 hInL hW12L hW2W
  have ⟨hBa_t0, hBa_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc blkItemEnc) q hBR_t hBR_s
    (br2_fst_ts natEnc blkItemEnc _ hBaseW hBlkL).1 (br2_fst_ts natEnc blkItemEnc _ hBaseW hBlkL).2 hInL hBRL hBaseW
  have hW2_t := le_trans hW2_t0 (by clear * - hWloc_K h1_K; omega : _ ≤ 2500 * Klin)
  have hW2_s := le_trans hW2_s0 (by clear * - hWloc_K h1_K; omega : _ ≤ 1000 * Klin)
  have hBa_t := le_trans hBa_t0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 4000 * Klin)
  have hBa_s := le_trans hBa_s0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 1500 * Klin)
  have ⟨hCF_t, hCF_s⟩ := tmW2CF_bounds W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt
  have hB1 : (boolBitEnc isFlagged).length ≤ 1 := by simp [boolBitEnc]
  have ⟨hCn_t0, hCn_s0⟩ := br2_comp_ts tmW2CF (TM2Spec.fst natEnc boolBitEnc) q hCF_t hCF_s
    (br2_fst_ts natEnc boolBitEnc (trueCnt, isFlagged) hCntW hB1).1
    (br2_fst_ts natEnc boolBitEnc (trueCnt, isFlagged) hCntW hB1).2 hInL hCFL hCntW
  have hCn_t := le_trans hCn_t0 (by clear * - hW_K h1_K; omega : _ ≤ 25000 * Klin)
  have hCn_s := le_trans hCn_s0 (by clear * - hW_K h1_K; omega : _ ≤ 6000 * Klin)
  have ⟨hBWp_t, hBWp_s, hBWp_o⟩ := br2_pair_ts _ _ q hBa_t hBa_s hW2_t hW2_s hInL hBaseW hW2W'
  have ⟨hAll_t, hAll_s, _⟩ := br2_pair_ts _ _ q hCn_t hCn_s hBWp_t hBWp_s hInL hCntW hBWp_o
  refine ⟨?_, ?_⟩
  · unfold tmW2UnflRest; dsimp only [tmSpecCongr]; exact le_trans hAll_t (by clear * - hW_K h1_K; omega)
  · unfold tmW2UnflRest; dsimp only [tmSpecCongr]; exact le_trans hAll_s (by clear * - hW_K h1_K; omega)

attribute [irreducible] tmW2UnflCand tmW2UnflRest

private noncomputable def tmW2UnflaggedBr (M : MulSpec) :
    TM2Spec w2GetInEnc (listBitEnc natEnc)
      (fun q =>
        let cand := flattenSubblockOffsets (q.1.1, q.2.2.1)
        if decide (cand.length = q.2.2.2.1) then cand else aksOffsetsInBlock (q.2.1, q.1.2)) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair tmW2UnflCand tmW2UnflRest) (tmW2CheckCount M)) (fun _ => rfl)

private lemma tmW2UnflaggedBr_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (W₁ W₂ base trueCnt W Wloc : ℕ) (isFlagged : Bool) (subLists : List (List ℕ)),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc (base + W₂)).length + 1 ≤ W → (natEnc trueCnt).length ≤ W →
      subLists.length * W₁ = W₂ →
      (∀ us ∈ subLists, ∀ u ∈ us, u < W₁) →
      subLists.flatten.length ≤ W₂ →
      let cand := flattenSubblockOffsets (W₁, subLists)
      let Klin := W + (subLists.length + subLists.flatten.length + 1) * Wloc
      let Taks := if decide (cand.length = trueCnt) then 0
        else (W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1)
      let Saks := if decide (cand.length = trueCnt) then 0
        else (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W)
      (tmW2UnflaggedBr M).timeOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ C * (Klin + Taks) ∧
      (tmW2UnflaggedBr M).spaceOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ C * (Klin + Saks) := by
  obtain ⟨Cca, hCca⟩ := tmW2UnflCand_bounds
  obtain ⟨Cck, hCck⟩ := tmW2CheckCount_bounds M
  let C0 := Cca + Cck + 10 ^ 5
  refine ⟨100 * C0, fun W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hqW1 hSubLt hFlatLe => ?_⟩
  intro cand Klin Taks Saks
  let q := ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged))))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have hWloc_K : Wloc ≤ Klin := le_trans hWW hW_K
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  have hTot_K : (subLists.length + subLists.flatten.length + 1) * Wloc ≤ Klin := by dsimp only [Klin]; omega
  have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right base W₂)) (by omega)
  have hW2W' : (natEnc W₂).length ≤ W := le_trans hW2W hWW
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * Wloc := by rw [pairBitEnc_length]; dsimp only; omega
  have hSubsL_K : (listBitEnc (listBitEnc natEnc) subLists).length ≤ 10 * Klin := by
    have hgen : ∀ ss : List (List ℕ), (∀ us ∈ ss, ∀ u ∈ us, u < W₁) →
        (listBitEnc (listBitEnc natEnc) ss).length ≤ (ss.length + ss.flatten.length) * (4 * Wloc + 4) := by
      intro ss; induction ss with
      | nil => intro _; simp [listBitEnc]
      | cons us rest ih =>
        intro hlt
        have husL := br2_listBitEnc_nat_le us Wloc (fun u hu => le_trans (natEnc_length_mono (le_of_lt (hlt us (List.mem_cons_self ..) u hu))) hW1W)
        have hrec := ih (fun v hv => hlt v (List.mem_cons_of_mem us hv))
        rw [br2_listBitEnc_cons_len, List.length_cons, List.flatten_cons, List.length_append]
        have hr : (rest.length + 1 + (us.length + rest.flatten.length)) * (4 * Wloc + 4) =
            (1 + us.length) * (4 * Wloc + 4) + (rest.length + rest.flatten.length) * (4 * Wloc + 4) := by ring
        have h1 : 2 * (us.length * (2 * Wloc + 2)) + 2 ≤ (1 + us.length) * (4 * Wloc + 4) := by
          have : 2 * (us.length * (2 * Wloc + 2)) = us.length * (4 * Wloc + 4) := by ring
          have : (1 + us.length) * (4 * Wloc + 4) = (4 * Wloc + 4) + us.length * (4 * Wloc + 4) := by ring
          omega
        clear * - husL hrec hr h1; omega
    have h1 := hgen subLists hSubLt
    calc _ ≤ (subLists.length + subLists.flatten.length + 1) * (10 * Wloc) :=
          le_trans h1 (Nat.mul_le_mul (Nat.le_succ _) (by omega))
      _ = 10 * ((subLists.length + subLists.flatten.length + 1) * Wloc) := by ring
      _ ≤ 10 * Klin := Nat.mul_le_mul_left 10 hTot_K
  have hCFL : (pairBitEnc natEnc boolBitEnc (trueCnt, isFlagged)).length ≤ 5 * W := by
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; clear * - hCntW hW; omega
  have hBlkL : (blkItemEnc (subLists, (trueCnt, isFlagged))).length ≤ 30 * Klin := by
    rw [pairBitEnc_length]; dsimp only; clear * - hSubsL_K hCFL hW_K h1_K; omega
  have hBRL : (pairBitEnc natEnc blkItemEnc (base, (subLists, (trueCnt, isFlagged)))).length ≤ 36 * Klin := by
    rw [pairBitEnc_length]; dsimp only; clear * - hBaseW hBlkL hW_K h1_K; omega
  have hInL : (w2GetInEnc q).length ≤ 50 * Klin := by
    rw [pairBitEnc_length]; dsimp only [q]; clear * - hW12L hBRL hWloc_K h1_K; omega
  have hCand_len : cand.length = subLists.flatten.length := flattenSubblockOffsets_length_eq W₁ subLists
  have hCand_lt : ∀ r ∈ cand, r < W₂ := fun r hr => by
    have := flattenSubblockOffsets_lt W₁ subLists hSubLt r hr; rwa [hqW1] at this
  have hCandW : ∀ r ∈ cand, (natEnc r).length ≤ Wloc := fun r hr =>
    le_trans (natEnc_length_mono (le_of_lt (hCand_lt r hr))) hW2W
  have hCandL : (listBitEnc natEnc cand).length ≤ 4 * Klin := by
    have h1 := br2_listBitEnc_nat_le cand Wloc hCandW
    rw [hCand_len] at h1
    have h2 : subLists.flatten.length * (2 * Wloc + 2) ≤ 4 * Klin := by
      calc _ ≤ (subLists.length + subLists.flatten.length + 1) * (4 * Wloc) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * ((subLists.length + subLists.flatten.length + 1) * Wloc) := by ring
        _ ≤ 4 * Klin := Nat.mul_le_mul_left 4 hTot_K
    exact le_trans h1 h2
  have hRestL : (pairBitEnc natEnc nat2Enc (trueCnt, (base, W₂))).length ≤ 10 * W := by
    have hBWL : (nat2Enc (base, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    rw [pairBitEnc_length]; dsimp only; clear * - hCntW hBWL hW; omega
  have hca := hCca W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hqW1 hSubLt
  dsimp only at hca
  have hre := tmW2UnflRest_bounds W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt
  dsimp only at hre
  have hCca_le : Cca ≤ C0 := by dsimp only [C0]; omega
  have hca_t : tmW2UnflCand.timeOf q ≤ C0 * Klin := le_trans hca.1 (Nat.mul_le_mul_right Klin hCca_le)
  have hca_s : tmW2UnflCand.spaceOf q ≤ C0 * Klin := le_trans hca.2 (Nat.mul_le_mul_right Klin hCca_le)
  have ⟨hInC_t, hInC_s, hInC_o⟩ := br2_pair_ts tmW2UnflCand tmW2UnflRest q hca_t hca_s hre.1 hre.2 hInL hCandL hRestL
  have hck := hCck cand trueCnt base W₂ W Wloc hWloc hWW hBW hCntW (hCand_len ▸ hFlatLe) hCandW
  dsimp only at hck
  have hCck_le : Cck ≤ C0 := by dsimp only [C0]; omega
  have hKcand_le : W + (cand.length + 1) * Wloc ≤ Klin := by
    rw [hCand_len]; exact Nat.add_le_add_left (Nat.mul_le_mul_right Wloc (by omega)) W
  have hck_t : (tmW2CheckCount M).timeOf (cand, (trueCnt, (base, W₂))) ≤ C0 * (Klin + Taks) :=
    le_trans hck.1 (Nat.mul_le_mul hCck_le (Nat.add_le_add_right hKcand_le Taks))
  have hck_s : (tmW2CheckCount M).spaceOf (cand, (trueCnt, (base, W₂))) ≤ C0 * (Klin + Saks) :=
    le_trans hck.2 (Nat.mul_le_mul hCck_le (Nat.add_le_add_right hKcand_le Saks))
  have hAksL : (listBitEnc natEnc (aksOffsetsInBlock (base, W₂))).length ≤ 4 * ((W₂ + 1) * W) := by
    have hbd := br2_listBitEnc_nat_le (aksOffsetsInBlock (base, W₂)) W (fun r hr =>
      le_trans (natEnc_length_mono (le_of_lt (mem_aksOffsetsInBlock.mp hr).1)) hW2W')
    have hcnt : (aksOffsetsInBlock (base, W₂)).length ≤ W₂ := by
      unfold aksOffsetsInBlock; exact le_trans (List.length_filter_le _ _) (by simp)
    have h1 : W₂ * (2 * W + 2) ≤ 4 * ((W₂ + 1) * W) := by
      calc _ ≤ (W₂ + 1) * (4 * W) := Nat.mul_le_mul (Nat.le_succ W₂) (by omega)
        _ = 4 * ((W₂ + 1) * W) := by ring
    exact le_trans hbd (le_trans (Nat.mul_le_mul_right _ hcnt) h1)
  have hOutL_T : (listBitEnc natEnc (if decide (cand.length = trueCnt) then cand else aksOffsetsInBlock (base, W₂))).length ≤ 4 * (Klin + Taks) := by
    by_cases he : cand.length = trueCnt
    · simp only [he, decide_true, ↓reduceIte]; exact le_trans hCandL (by dsimp only [Taks]; omega)
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
      have h1 : (W₂ + 1) * W ≤ Taks := by
        dsimp only [Taks]; simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact le_trans (Nat.mul_le_mul_left _ hW27) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      clear * - hAksL h1; omega
  have hOutL_S : (listBitEnc natEnc (if decide (cand.length = trueCnt) then cand else aksOffsetsInBlock (base, W₂))).length ≤ 4 * (Klin + Saks) := by
    by_cases he : cand.length = trueCnt
    · simp only [he, decide_true, ↓reduceIte]; exact le_trans hCandL (by dsimp only [Saks]; omega)
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : (W₂ + 1) * W ≤ Saks := by
        dsimp only [Saks]; simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      clear * - hAksL h1; omega
  have hAll_t := (br2_comp_ts (TM2Spec.pair tmW2UnflCand tmW2UnflRest) (tmW2CheckCount M) q hInC_t hInC_s hck_t hck_s hInL hInC_o hOutL_T).1
  have hAll_s := (br2_comp_ts (TM2Spec.pair tmW2UnflCand tmW2UnflRest) (tmW2CheckCount M) q hInC_t hInC_s hck_t hck_s hInL hInC_o hOutL_S).2
  have hKTC : 10 ^ 5 * (Klin + Taks) ≤ C0 * (Klin + Taks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hKSC : 10 ^ 5 * (Klin + Saks) ≤ C0 * (Klin + Saks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hC_KT : C0 * Klin ≤ C0 * (Klin + Taks) := Nat.mul_le_mul_left C0 (Nat.le_add_right _ _)
  have hC_KS : C0 * Klin ≤ C0 * (Klin + Saks) := Nat.mul_le_mul_left C0 (Nat.le_add_right _ _)
  have hmT : 100 * C0 * (Klin + Taks) = 100 * (C0 * (Klin + Taks)) := by ring
  have hmS : 100 * C0 * (Klin + Saks) = 100 * (C0 * (Klin + Saks)) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmW2UnflaggedBr; dsimp only [tmSpecCongr]; rw [hmT]
    exact le_trans hAll_t (by clear * - hW_K h1_K hKTC hC_KT; omega)
  · unfold tmW2UnflaggedBr; dsimp only [tmSpecCongr]; rw [hmS]
    exact le_trans hAll_s (by clear * - hW_K h1_K hKSC hC_KS; omega)

attribute [irreducible] tmW2UnflaggedBr

private noncomputable def tmW2FlagPred : TM2Spec w2GetInEnc boolBitEnc (fun q => q.2.2.2.2) :=
  tmSpecCongr (TM2Spec.comp tmW2CF (TM2Spec.snd natEnc boolBitEnc)) (fun _ => rfl)

private noncomputable def tmW2AksBr (M : MulSpec) :
    TM2Spec w2GetInEnc (listBitEnc natEnc) (fun q => aksOffsetsInBlock (q.2.1, q.1.2)) :=
  let mW2 := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc natEnc blkItemEnc)) (TM2Spec.snd natEnc natEnc)
  let mBase := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc natEnc blkItemEnc)) (TM2Spec.fst natEnc blkItemEnc)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mBase mW2) (tmAksOffsetsInBlock M)) (fun _ => rfl)

private lemma tmW2FlagPred_bounds :
    ∀ (W₁ W₂ base trueCnt W Wloc : ℕ) (isFlagged : Bool) (subLists : List (List ℕ)),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc (base + W₂)).length + 1 ≤ W → (natEnc trueCnt).length ≤ W →
      (∀ us ∈ subLists, ∀ u ∈ us, u < W₁) →
      let Klin := W + (subLists.length + subLists.flatten.length + 1) * Wloc
      tmW2FlagPred.timeOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ 25000 * Klin ∧
      tmW2FlagPred.spaceOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ 6000 * Klin := by
  intro W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt Klin
  let q := ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged))))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  rcases br2_w2GetIn_lens hWloc hWW hW1W hW2W hBW hCntW hSubLt with ⟨_, _, _, hCFL, _, _, hInL⟩
  have ⟨hCF_t, hCF_s⟩ := tmW2CF_bounds W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt
  have hB1 : (boolBitEnc isFlagged).length ≤ 1 := by simp [boolBitEnc]
  have ⟨hFl_t0, hFl_s0⟩ := br2_comp_ts tmW2CF (TM2Spec.snd natEnc boolBitEnc) q hCF_t hCF_s
    (br2_snd_ts natEnc boolBitEnc (trueCnt, isFlagged) hCntW hB1).1
    (br2_snd_ts natEnc boolBitEnc (trueCnt, isFlagged) hCntW hB1).2 hInL hCFL hB1
  refine ⟨?_, ?_⟩
  · unfold tmW2FlagPred; dsimp only [tmSpecCongr]; exact le_trans hFl_t0 (by clear * - hW_K h1_K; omega)
  · unfold tmW2FlagPred; dsimp only [tmSpecCongr]; exact le_trans hFl_s0 (by clear * - hW_K h1_K; omega)

private lemma tmW2AksBr_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (W₁ W₂ base trueCnt W Wloc : ℕ) (isFlagged : Bool) (subLists : List (List ℕ)),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc (base + W₂)).length + 1 ≤ W → (natEnc trueCnt).length ≤ W →
      (∀ us ∈ subLists, ∀ u ∈ us, u < W₁) →
      let Klin := W + (subLists.length + subLists.flatten.length + 1) * Wloc
      let Taks := (W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1)
      let Saks := (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W)
      (tmW2AksBr M).timeOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ C * (Klin + Taks) ∧
      (tmW2AksBr M).spaceOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ C * (Klin + Saks) := by
  obtain ⟨Caks, hCaks⟩ := tmAksOffsetsInBlock_bounds M
  let C0 := Caks + 10 ^ 5
  refine ⟨10 * C0, fun W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt => ?_⟩
  intro Klin Taks Saks
  let q := ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged))))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have hWloc_K : Wloc ≤ Klin := le_trans hWW hW_K
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  have hTot_K : (subLists.length + subLists.flatten.length + 1) * Wloc ≤ Klin := by dsimp only [Klin]; omega
  have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right base W₂)) (by omega)
  have hW2W' : (natEnc W₂).length ≤ W := le_trans hW2W hWW
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * Wloc := by rw [pairBitEnc_length]; dsimp only; omega
  have hSubsL : (listBitEnc (listBitEnc natEnc) subLists).length ≤ 10 * Klin := by
    have hgen : ∀ ss : List (List ℕ), (∀ us ∈ ss, ∀ u ∈ us, u < W₁) →
        (listBitEnc (listBitEnc natEnc) ss).length ≤ (ss.length + ss.flatten.length) * (4 * Wloc + 4) := by
      intro ss; induction ss with
      | nil => intro _; simp [listBitEnc]
      | cons us rest ih =>
        intro hlt
        have husL := br2_listBitEnc_nat_le us Wloc (fun u hu => le_trans (natEnc_length_mono (le_of_lt (hlt us (List.mem_cons_self ..) u hu))) hW1W)
        have hrec := ih (fun v hv => hlt v (List.mem_cons_of_mem us hv))
        rw [br2_listBitEnc_cons_len, List.length_cons, List.flatten_cons, List.length_append]
        have hr : (rest.length + 1 + (us.length + rest.flatten.length)) * (4 * Wloc + 4) =
            (1 + us.length) * (4 * Wloc + 4) + (rest.length + rest.flatten.length) * (4 * Wloc + 4) := by ring
        have h1 : 2 * (us.length * (2 * Wloc + 2)) + 2 ≤ (1 + us.length) * (4 * Wloc + 4) := by
          have : 2 * (us.length * (2 * Wloc + 2)) = us.length * (4 * Wloc + 4) := by ring
          have : (1 + us.length) * (4 * Wloc + 4) = (4 * Wloc + 4) + us.length * (4 * Wloc + 4) := by ring
          omega
        clear * - husL hrec hr h1; omega
    have h1 := hgen subLists hSubLt
    calc _ ≤ (subLists.length + subLists.flatten.length + 1) * (10 * Wloc) :=
          le_trans h1 (Nat.mul_le_mul (Nat.le_succ _) (by omega))
      _ = 10 * ((subLists.length + subLists.flatten.length + 1) * Wloc) := by ring
      _ ≤ 10 * Klin := Nat.mul_le_mul_left 10 hTot_K
  have hCFL : (pairBitEnc natEnc boolBitEnc (trueCnt, isFlagged)).length ≤ 5 * W := by
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; clear * - hCntW hW; omega
  have hBlkL : (blkItemEnc (subLists, (trueCnt, isFlagged))).length ≤ 30 * Klin := by
    rw [pairBitEnc_length]; dsimp only; clear * - hSubsL hCFL hW_K h1_K; omega
  have hBRL : (pairBitEnc natEnc blkItemEnc (base, (subLists, (trueCnt, isFlagged)))).length ≤ 36 * Klin := by
    rw [pairBitEnc_length]; dsimp only; clear * - hBaseW hBlkL hW_K h1_K; omega
  have hInL : (w2GetInEnc q).length ≤ 50 * Klin := by
    rw [pairBitEnc_length]; dsimp only [q]; clear * - hW12L hBRL hWloc_K h1_K; omega
  have ⟨hW12_t, hW12_s⟩ := br2_fst_ts nat2Enc (pairBitEnc natEnc blkItemEnc) q hW12L hBRL
  have ⟨hBR_t, hBR_s⟩ := br2_snd_ts nat2Enc (pairBitEnc natEnc blkItemEnc) q hW12L hBRL
  have ⟨hW2_t0, hW2_s0⟩ := br2_comp_ts _ (TM2Spec.snd natEnc natEnc) q hW12_t hW12_s
    (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).1 (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).2 hInL hW12L hW2W
  have ⟨hBa_t0, hBa_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc blkItemEnc) q hBR_t hBR_s
    (br2_fst_ts natEnc blkItemEnc _ hBaseW hBlkL).1 (br2_fst_ts natEnc blkItemEnc _ hBaseW hBlkL).2 hInL hBRL hBaseW
  have hW2_t := le_trans hW2_t0 (by clear * - hWloc_K h1_K; omega : _ ≤ 2500 * Klin)
  have hW2_s := le_trans hW2_s0 (by clear * - hWloc_K h1_K; omega : _ ≤ 1000 * Klin)
  have hBa_t := le_trans hBa_t0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 4000 * Klin)
  have hBa_s := le_trans hBa_s0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 1500 * Klin)
  have ⟨hBWp_t, hBWp_s, hBWp_o⟩ := br2_pair_ts _ _ q hBa_t hBa_s hW2_t hW2_s hInL hBaseW hW2W'
  have hAksL : (listBitEnc natEnc (aksOffsetsInBlock (base, W₂))).length ≤ 4 * ((W₂ + 1) * W) := by
    have hbd := br2_listBitEnc_nat_le (aksOffsetsInBlock (base, W₂)) W (fun r hr =>
      le_trans (natEnc_length_mono (le_of_lt (mem_aksOffsetsInBlock.mp hr).1)) hW2W')
    have hcnt : (aksOffsetsInBlock (base, W₂)).length ≤ W₂ := by
      unfold aksOffsetsInBlock; exact le_trans (List.length_filter_le _ _) (by simp)
    have h1 : W₂ * (2 * W + 2) ≤ 4 * ((W₂ + 1) * W) := by
      calc _ ≤ (W₂ + 1) * (4 * W) := Nat.mul_le_mul (Nat.le_succ W₂) (by omega)
        _ = 4 * ((W₂ + 1) * W) := by ring
    exact le_trans hbd (le_trans (Nat.mul_le_mul_right _ hcnt) h1)
  have haks := hCaks base W₂ W hW hBW
  have hCaks_le : Caks ≤ C0 := by dsimp only [C0]; omega
  have haks_t : (tmAksOffsetsInBlock M).timeOf (base, W₂) ≤ C0 * Taks := le_trans haks.1 (Nat.mul_le_mul_right _ hCaks_le)
  have haks_s : (tmAksOffsetsInBlock M).spaceOf (base, W₂) ≤ C0 * Saks := le_trans haks.2 (Nat.mul_le_mul_right _ hCaks_le)
  have ⟨hAll_t, hAll_s⟩ := br2_comp_ts _ (tmAksOffsetsInBlock M) q hBWp_t hBWp_s haks_t haks_s hInL hBWp_o hAksL
  have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
  have hW2_T : (W₂ + 1) * W ≤ Taks := le_trans (Nat.mul_le_mul_left _ hW27) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hW2_S : (W₂ + 1) * W ≤ Saks := by dsimp only [Saks]; omega
  have hKTC : 10 ^ 5 * (Klin + Taks) ≤ C0 * (Klin + Taks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hKSC : 10 ^ 5 * (Klin + Saks) ≤ C0 * (Klin + Saks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hTC : C0 * Taks ≤ C0 * (Klin + Taks) := Nat.mul_le_mul_left C0 (Nat.le_add_left _ _)
  have hSC : C0 * Saks ≤ C0 * (Klin + Saks) := Nat.mul_le_mul_left C0 (Nat.le_add_left _ _)
  have hmT : 10 * C0 * (Klin + Taks) = 10 * (C0 * (Klin + Taks)) := by ring
  have hmS : 10 * C0 * (Klin + Saks) = 10 * (C0 * (Klin + Saks)) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmW2AksBr; dsimp only [tmSpecCongr]; rw [hmT]
    exact le_trans hAll_t (by clear * - hW_K h1_K hW2_T hKTC hTC; omega)
  · unfold tmW2AksBr; dsimp only [tmSpecCongr]; rw [hmS]
    exact le_trans hAll_s (by clear * - hW_K h1_K hW2_S hKSC hSC; omega)

attribute [irreducible] tmW2FlagPred tmW2AksBr

/-- `TM2Spec` selecting certified local prime offsets for one `W₂`-block. -/
noncomputable def tmCertifyW2GetOffs (M : MulSpec) :
    TM2Spec w2GetInEnc (listBitEnc natEnc) certifyW2GetOffs :=
  tmSpecCongr (TM2Spec.cond tmW2FlagPred (tmW2AksBr M) (tmW2UnflaggedBr M)) (fun _ => rfl)

lemma tmCertifyW2GetOffs_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (W₁ W₂ base trueCnt W Wloc : ℕ) (isFlagged : Bool) (subLists : List (List ℕ)),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc (base + W₂)).length + 1 ≤ W → (natEnc trueCnt).length ≤ W →
      subLists.length * W₁ = W₂ →
      (∀ us ∈ subLists, ∀ u ∈ us, u < W₁) →
      subLists.flatten.length ≤ W₂ →
      let needs := w2BlockNeedsAks W₁ subLists trueCnt isFlagged
      let Klin := W + (subLists.length + subLists.flatten.length + 1) * Wloc
      let Taks := if needs then (W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1) else 0
      let Saks := if needs then (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W) else 0
      (tmCertifyW2GetOffs M).timeOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ C * (Klin + Taks) ∧
      (tmCertifyW2GetOffs M).spaceOf ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged)))) ≤ C * (Klin + Saks) := by
  obtain ⟨Caks, hCaks⟩ := tmW2AksBr_bounds M
  obtain ⟨Cunf, hCunf⟩ := tmW2UnflaggedBr_bounds M
  let C0 := Caks + Cunf + 10 ^ 5
  refine ⟨100 * C0, fun W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hqW1 hSubLt hFlatLe => ?_⟩
  intro needs Klin Taks Saks
  let q := ((W₁, W₂), (base, (subLists, (trueCnt, isFlagged))))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have hWloc_K : Wloc ≤ Klin := le_trans hWW hW_K
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  have hTot_K : (subLists.length + subLists.flatten.length + 1) * Wloc ≤ Klin := by dsimp only [Klin]; omega
  have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right base W₂)) (by omega)
  have hW2W' : (natEnc W₂).length ≤ W := le_trans hW2W hWW
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * Wloc := by rw [pairBitEnc_length]; dsimp only; omega
  have hSubsL : (listBitEnc (listBitEnc natEnc) subLists).length ≤ 10 * Klin := by
    have hgen : ∀ ss : List (List ℕ), (∀ us ∈ ss, ∀ u ∈ us, u < W₁) →
        (listBitEnc (listBitEnc natEnc) ss).length ≤ (ss.length + ss.flatten.length) * (4 * Wloc + 4) := by
      intro ss; induction ss with
      | nil => intro _; simp [listBitEnc]
      | cons us rest ih =>
        intro hlt
        have husL := br2_listBitEnc_nat_le us Wloc (fun u hu => le_trans (natEnc_length_mono (le_of_lt (hlt us (List.mem_cons_self ..) u hu))) hW1W)
        have hrec := ih (fun v hv => hlt v (List.mem_cons_of_mem us hv))
        rw [br2_listBitEnc_cons_len, List.length_cons, List.flatten_cons, List.length_append]
        have hr : (rest.length + 1 + (us.length + rest.flatten.length)) * (4 * Wloc + 4) =
            (1 + us.length) * (4 * Wloc + 4) + (rest.length + rest.flatten.length) * (4 * Wloc + 4) := by ring
        have h1 : 2 * (us.length * (2 * Wloc + 2)) + 2 ≤ (1 + us.length) * (4 * Wloc + 4) := by
          have : 2 * (us.length * (2 * Wloc + 2)) = us.length * (4 * Wloc + 4) := by ring
          have : (1 + us.length) * (4 * Wloc + 4) = (4 * Wloc + 4) + us.length * (4 * Wloc + 4) := by ring
          omega
        clear * - husL hrec hr h1; omega
    have h1 := hgen subLists hSubLt
    calc _ ≤ (subLists.length + subLists.flatten.length + 1) * (10 * Wloc) :=
          le_trans h1 (Nat.mul_le_mul (Nat.le_succ _) (by omega))
      _ = 10 * ((subLists.length + subLists.flatten.length + 1) * Wloc) := by ring
      _ ≤ 10 * Klin := Nat.mul_le_mul_left 10 hTot_K
  have hCFL : (pairBitEnc natEnc boolBitEnc (trueCnt, isFlagged)).length ≤ 5 * W := by
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; clear * - hCntW hW; omega
  have hBlkL : (blkItemEnc (subLists, (trueCnt, isFlagged))).length ≤ 30 * Klin := by
    rw [pairBitEnc_length]; dsimp only; clear * - hSubsL hCFL hW_K h1_K; omega
  have hBRL : (pairBitEnc natEnc blkItemEnc (base, (subLists, (trueCnt, isFlagged)))).length ≤ 36 * Klin := by
    rw [pairBitEnc_length]; dsimp only; clear * - hBaseW hBlkL hW_K h1_K; omega
  have hInL : (w2GetInEnc q).length ≤ 50 * Klin := by
    rw [pairBitEnc_length]; dsimp only [q]; clear * - hW12L hBRL hWloc_K h1_K; omega
  have hfl := tmW2FlagPred_bounds W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt
  dsimp only at hfl
  have hAksL : (listBitEnc natEnc (aksOffsetsInBlock (base, W₂))).length ≤ 4 * ((W₂ + 1) * W) := by
    have hbd := br2_listBitEnc_nat_le (aksOffsetsInBlock (base, W₂)) W (fun r hr =>
      le_trans (natEnc_length_mono (le_of_lt (mem_aksOffsetsInBlock.mp hr).1)) hW2W')
    have hcnt : (aksOffsetsInBlock (base, W₂)).length ≤ W₂ := by
      unfold aksOffsetsInBlock; exact le_trans (List.length_filter_le _ _) (by simp)
    have h1 : W₂ * (2 * W + 2) ≤ 4 * ((W₂ + 1) * W) := by
      calc _ ≤ (W₂ + 1) * (4 * W) := Nat.mul_le_mul (Nat.le_succ W₂) (by omega)
        _ = 4 * ((W₂ + 1) * W) := by ring
    exact le_trans hbd (le_trans (Nat.mul_le_mul_right _ hcnt) h1)
  have hCandL : (listBitEnc natEnc (flattenSubblockOffsets (W₁, subLists))).length ≤ 4 * Klin := by
    have h1 := br2_listBitEnc_nat_le (flattenSubblockOffsets (W₁, subLists)) Wloc (fun r hr =>
      le_trans (natEnc_length_mono (le_of_lt (by have := flattenSubblockOffsets_lt W₁ subLists hSubLt r hr; rwa [hqW1] at this))) hW2W)
    rw [flattenSubblockOffsets_length_eq] at h1
    have h2 : subLists.flatten.length * (2 * Wloc + 2) ≤ 4 * Klin := by
      calc _ ≤ (subLists.length + subLists.flatten.length + 1) * (4 * Wloc) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * ((subLists.length + subLists.flatten.length + 1) * Wloc) := by ring
        _ ≤ 4 * Klin := Nat.mul_le_mul_left 4 hTot_K
    exact le_trans h1 h2
  have hOutL_T : (listBitEnc natEnc (certifyW2GetOffs q)).length ≤ 4 * (Klin + Taks) := by
    unfold certifyW2GetOffs; dsimp only [q]
    have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
    cases isFlagged with
    | true =>
      simp only [↓reduceIte]
      have h1 : (W₂ + 1) * W ≤ Taks := by
        dsimp only [Taks, needs, w2BlockNeedsAks]; simp only [Bool.true_or, ↓reduceIte]
        exact le_trans (Nat.mul_le_mul_left _ hW27) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      clear * - hAksL h1; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases he : (flattenSubblockOffsets (W₁, subLists)).length = trueCnt
      · simp only [he, decide_true, ↓reduceIte]; exact le_trans hCandL (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _))
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : (W₂ + 1) * W ≤ Taks := by
          dsimp only [Taks, needs, w2BlockNeedsAks]; simp only [Bool.false_or, ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte]
          exact le_trans (Nat.mul_le_mul_left _ hW27) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        clear * - hAksL h1; omega
  have hOutL_S : (listBitEnc natEnc (certifyW2GetOffs q)).length ≤ 4 * (Klin + Saks) := by
    unfold certifyW2GetOffs; dsimp only [q]
    cases isFlagged with
    | true =>
      simp only [↓reduceIte]
      have h1 : (W₂ + 1) * W ≤ Saks := by
        dsimp only [Saks, needs, w2BlockNeedsAks]; simp only [Bool.true_or, ↓reduceIte]; omega
      clear * - hAksL h1; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases he : (flattenSubblockOffsets (W₁, subLists)).length = trueCnt
      · simp only [he, decide_true, ↓reduceIte]; exact le_trans hCandL (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _))
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : (W₂ + 1) * W ≤ Saks := by
          dsimp only [Saks, needs, w2BlockNeedsAks]; simp only [Bool.false_or, ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte]; omega
        clear * - hAksL h1; omega
  have hbr_t : (if isFlagged then (tmW2AksBr M).timeOf q else (tmW2UnflaggedBr M).timeOf q) ≤ C0 * (Klin + Taks) := by
    cases isFlagged with
    | true =>
      simp only [↓reduceIte]
      have haks := hCaks W₁ W₂ base trueCnt W Wloc true subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt
      dsimp only at haks
      have hCaks_le : Caks ≤ C0 := by dsimp only [C0]; omega
      have hTeq : (W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1) = Taks := by
        dsimp only [Taks, needs, w2BlockNeedsAks]; simp
      rw [hTeq] at haks
      exact le_trans haks.1 (Nat.mul_le_mul_right _ hCaks_le)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hunf := hCunf W₁ W₂ base trueCnt W Wloc false subLists hWloc hWW hW1W hW2W hBW hCntW hqW1 hSubLt hFlatLe
      dsimp only at hunf
      have hCunf_le : Cunf ≤ C0 := by dsimp only [C0]; omega
      have hTeq : (if decide ((flattenSubblockOffsets (W₁, subLists)).length = trueCnt) then 0
          else (W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1)) = Taks := by
        dsimp only [Taks, needs, w2BlockNeedsAks]; by_cases h : (flattenSubblockOffsets (W₁, subLists)).length = trueCnt <;> simp [h]
      rw [hTeq] at hunf
      exact le_trans hunf.1 (Nat.mul_le_mul_right _ hCunf_le)
  have hbr_s : (if isFlagged then (tmW2AksBr M).spaceOf q else (tmW2UnflaggedBr M).spaceOf q) ≤ C0 * (Klin + Saks) := by
    cases isFlagged with
    | true =>
      simp only [↓reduceIte]
      have haks := hCaks W₁ W₂ base trueCnt W Wloc true subLists hWloc hWW hW1W hW2W hBW hCntW hSubLt
      dsimp only at haks
      have hCaks_le : Caks ≤ C0 := by dsimp only [C0]; omega
      have hSeq : (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W) = Saks := by
        dsimp only [Saks, needs, w2BlockNeedsAks]; simp
      rw [hSeq] at haks
      exact le_trans haks.2 (Nat.mul_le_mul_right _ hCaks_le)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hunf := hCunf W₁ W₂ base trueCnt W Wloc false subLists hWloc hWW hW1W hW2W hBW hCntW hqW1 hSubLt hFlatLe
      dsimp only at hunf
      have hCunf_le : Cunf ≤ C0 := by dsimp only [C0]; omega
      have hSeq : (if decide ((flattenSubblockOffsets (W₁, subLists)).length = trueCnt) then 0
          else (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W)) = Saks := by
        dsimp only [Saks, needs, w2BlockNeedsAks]; by_cases h : (flattenSubblockOffsets (W₁, subLists)).length = trueCnt <;> simp [h]
      rw [hSeq] at hunf
      exact le_trans hunf.2 (Nat.mul_le_mul_right _ hCunf_le)
  have hAll_t := (br2_cond_ts tmW2FlagPred (tmW2AksBr M) (tmW2UnflaggedBr M) q hfl.1 hfl.2 hbr_t hbr_s hInL hOutL_T).1
  have hAll_s := (br2_cond_ts tmW2FlagPred (tmW2AksBr M) (tmW2UnflaggedBr M) q hfl.1 hfl.2 hbr_t hbr_s hInL hOutL_S).2
  have hKTC : 10 ^ 5 * (Klin + Taks) ≤ C0 * (Klin + Taks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hKSC : 10 ^ 5 * (Klin + Saks) ≤ C0 * (Klin + Saks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hmT : 100 * C0 * (Klin + Taks) = 100 * (C0 * (Klin + Taks)) := by ring
  have hmS : 100 * C0 * (Klin + Saks) = 100 * (C0 * (Klin + Saks)) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmCertifyW2GetOffs; dsimp only [tmSpecCongr]; rw [hmT]
    exact le_trans hAll_t (by clear * - h1_K hKTC; omega)
  · unfold tmCertifyW2GetOffs; dsimp only [tmSpecCongr]; rw [hmS]
    exact le_trans hAll_s (by clear * - h1_K hKSC; omega)

attribute [irreducible] tmCertifyW2GetOffs

/-- State of the verification-block scan: `(((W₁, W₂), clipN), (base, prev))`. -/
abbrev W2ScanState := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)
abbrev w2ScanStateEnc := pairBitEnc (pairBitEnc nat2Enc natEnc) nat2Enc

/-- Pure step function for scanning one `W₂`-block: certifies offsets, clips to `≤ clipN`,
gap-encodes via local `Wloc`-bit arithmetic, emits `gaps.reverse`, and advances `(base + W₂, prev')`. -/
def w2StepFn (q : W2ScanState × (List (List ℕ) × (ℕ × Bool))) : List ℕ × W2ScanState :=
  let W₁ := q.1.1.1.1; let W₂ := q.1.1.1.2; let clipN := q.1.1.2
  let base := q.1.2.1; let prev := q.1.2.2
  let offs := certifyW2GetOffs ((W₁, W₂), (base, q.2))
  let clipped := clipLocalOffsets (((base, W₂), clipN), offs)
  let enc := encodeLocalOffsets ((base, prev), clipped)
  (enc.2.reverse, (((W₁, W₂), clipN), (base + W₂, enc.1)))

private noncomputable def tmW2ClipEnc :
    TM2Spec (pairBitEnc w2ScanStateEnc (listBitEnc natEnc)) (pairBitEnc natEnc (listBitEnc natEnc))
      (fun r =>
        let W₂ := r.1.1.1.2; let clipN := r.1.1.2
        let base := r.1.2.1; let prev := r.1.2.2
        encodeLocalOffsets ((base, prev), clipLocalOffsets (((base, W₂), clipN), r.2))) :=
  let mSt := TM2Spec.fst w2ScanStateEnc (listBitEnc natEnc)
  let mCfg := TM2Spec.comp mSt (TM2Spec.fst (pairBitEnc nat2Enc natEnc) nat2Enc)
  let mW2 := TM2Spec.comp (TM2Spec.comp mCfg (TM2Spec.fst nat2Enc natEnc)) (TM2Spec.snd natEnc natEnc)
  let mClip := TM2Spec.comp mCfg (TM2Spec.snd nat2Enc natEnc)
  let mBP := TM2Spec.comp mSt (TM2Spec.snd (pairBitEnc nat2Enc natEnc) nat2Enc)
  let mBase := TM2Spec.comp mBP (TM2Spec.fst natEnc natEnc)
  let mOffs := TM2Spec.snd w2ScanStateEnc (listBitEnc natEnc)
  let mClipped := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mBase mW2) mClip) mOffs) tmClipLocalOffsets
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mBP mClipped) tmEncodeLocalOffsets) (fun _ => rfl)

private lemma tmW2ClipEnc_bounds :
    ∃ C : ℕ, ∀ (W₁ W₂ clipN base prev W Wloc : ℕ) (offs : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc clipN).length ≤ W → (natEnc (base + W₂)).length ≤ W → (natEnc prev).length ≤ W →
      (∀ r ∈ offs, r < W₂) →
      tmW2ClipEnc.timeOf ((((W₁, W₂), clipN), (base, prev)), offs) ≤ C * (W + (offs.length + 1) * Wloc) ∧
      tmW2ClipEnc.spaceOf ((((W₁, W₂), clipN), (base, prev)), offs) ≤ C * (W + (offs.length + 1) * Wloc) := by
  obtain ⟨Ccl, hCcl⟩ := tmClipLocalOffsets_bounds
  obtain ⟨Cen, hCen⟩ := tmEncodeLocalOffsets_bounds
  let C0 := Ccl + Cen + 10 ^ 5
  refine ⟨100 * C0, fun W₁ W₂ clipN base prev W Wloc offs hWloc hWW hW1W hW2W hClipW hEndW hPrevW hOffsLt => ?_⟩
  let st : W2ScanState := (((W₁, W₂), clipN), (base, prev))
  let r := (st, offs)
  let K := W + (offs.length + 1) * Wloc
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have hWloc_K : Wloc ≤ K := le_trans hWW hW_K
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hOW_K : (offs.length + 1) * Wloc ≤ K := by dsimp only [K]; omega
  have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right base W₂)) hEndW
  have hW2W' : (natEnc W₂).length ≤ W := le_trans hW2W hWW
  have hOffsW : ∀ x ∈ offs, (natEnc x).length ≤ Wloc := fun x hx =>
    le_trans (natEnc_length_mono (le_of_lt (hOffsLt x hx))) hW2W
  have hOffsAddW : ∀ x ∈ offs, (natEnc (base + x)).length ≤ W := fun x hx =>
    le_trans (natEnc_length_mono (by have := hOffsLt x hx; omega : base + x ≤ base + W₂)) hEndW
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * Wloc := by rw [pairBitEnc_length]; dsimp only; omega
  have hCfgL : (pairBitEnc nat2Enc natEnc ((W₁, W₂), clipN)).length ≤ 13 * W := by
    rw [pairBitEnc_length]; dsimp only; clear * - hW12L hClipW hWloc hWW; omega
  have hBPL : (nat2Enc (base, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hStL : (w2ScanStateEnc st).length ≤ 33 * W := by
    rw [pairBitEnc_length]; dsimp only [st]; clear * - hCfgL hBPL hW; omega
  have hOffsL : (listBitEnc natEnc offs).length ≤ 4 * K := by
    have h1 := br2_listBitEnc_nat_le offs Wloc hOffsW
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * K := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
        _ ≤ 4 * K := Nat.mul_le_mul_left 4 hOW_K
    exact le_trans h1 h2
  have hInL : (pairBitEnc w2ScanStateEnc (listBitEnc natEnc) r).length ≤ 72 * K := by
    rw [pairBitEnc_length]; dsimp only [r]; clear * - hStL hOffsL hW_K h1_K; omega
  let clipped := clipLocalOffsets (((base, W₂), clipN), offs)
  have hClipLen : clipped.length ≤ offs.length := clipLocalOffsets_length_le _
  have hClipW' : ∀ x ∈ clipped, (natEnc x).length ≤ Wloc ∧ (natEnc (base + x)).length ≤ W := fun x hx =>
    have hx' := clipLocalOffsets_mem hx; ⟨hOffsW x hx', hOffsAddW x hx'⟩
  have hClippedL : (listBitEnc natEnc clipped).length ≤ 4 * K := by
    have h1 := br2_listBitEnc_nat_le clipped Wloc (fun x hx => (hClipW' x hx).1)
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * K := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
        _ ≤ 4 * K := Nat.mul_le_mul_left 4 hOW_K
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hClipLen) h2)
  let enc := encodeLocalOffsets ((base, prev), clipped)
  have hEncOut := br2_encodeLocalOffsets_out_bounds hWloc hWW hPrevW hClipW'
  have hEnc1W : (natEnc enc.1).length ≤ W := hEncOut.1
  have hEnc2L : (listBitEnc natEnc enc.2).length ≤ 8 * K :=
    le_trans hEncOut.2 (Nat.mul_le_mul_left 8 (by
      have := Nat.mul_le_mul_right Wloc (Nat.add_le_add_right hClipLen 1)
      dsimp only [K]; omega))
  have hEncL : (pairBitEnc natEnc (listBitEnc natEnc) enc).length ≤ 12 * K := by
    rw [pairBitEnc_length]; clear * - hEnc1W hEnc2L hW_K h1_K; omega
  have ⟨hSt_t, hSt_s⟩ := br2_fst_ts w2ScanStateEnc (listBitEnc natEnc) r hStL hOffsL
  have ⟨hOf_t, hOf_s⟩ := br2_snd_ts w2ScanStateEnc (listBitEnc natEnc) r hStL hOffsL
  have ⟨hCfg_t0, hCfg_s0⟩ := br2_comp_ts _ (TM2Spec.fst (pairBitEnc nat2Enc natEnc) nat2Enc) r hSt_t hSt_s
    (br2_fst_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).1
    (br2_fst_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).2 hInL hStL hCfgL
  have ⟨hBP_t0, hBP_s0⟩ := br2_comp_ts _ (TM2Spec.snd (pairBitEnc nat2Enc natEnc) nat2Enc) r hSt_t hSt_s
    (br2_snd_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).1
    (br2_snd_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).2 hInL hStL hBPL
  have hCfg_t := le_trans hCfg_t0 (by clear * - hW_K h1_K; omega : _ ≤ 4000 * K)
  have hCfg_s := le_trans hCfg_s0 (by clear * - hW_K h1_K; omega : _ ≤ 1200 * K)
  have hBP_t := le_trans hBP_t0 (by clear * - hW_K h1_K; omega : _ ≤ 4000 * K)
  have hBP_s := le_trans hBP_s0 (by clear * - hW_K h1_K; omega : _ ≤ 1200 * K)
  have ⟨hW12_t, hW12_s⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc natEnc) r hCfg_t hCfg_s
    (br2_fst_ts nat2Enc natEnc ((W₁, W₂), clipN) hW12L hClipW).1
    (br2_fst_ts nat2Enc natEnc ((W₁, W₂), clipN) hW12L hClipW).2 hInL hCfgL hW12L
  have ⟨hW2_t0, hW2_s0⟩ := br2_comp_ts _ (TM2Spec.snd natEnc natEnc) r hW12_t hW12_s
    (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).1
    (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).2 hInL hW12L hW2W
  have ⟨hCl_t0, hCl_s0⟩ := br2_comp_ts _ (TM2Spec.snd nat2Enc natEnc) r hCfg_t hCfg_s
    (br2_snd_ts nat2Enc natEnc ((W₁, W₂), clipN) hW12L hClipW).1
    (br2_snd_ts nat2Enc natEnc ((W₁, W₂), clipN) hW12L hClipW).2 hInL hCfgL hClipW
  have ⟨hBa_t0, hBa_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) r hBP_t hBP_s
    (br2_fst_ts natEnc natEnc (base, prev) hBaseW hPrevW).1
    (br2_fst_ts natEnc natEnc (base, prev) hBaseW hPrevW).2 hInL hBPL hBaseW
  have hW2_t := le_trans hW2_t0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 30000 * K)
  have hW2_s := le_trans hW2_s0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 6000 * K)
  have hCl_t := le_trans hCl_t0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 12000 * K)
  have hCl_s := le_trans hCl_s0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 3000 * K)
  have hBa_t := le_trans hBa_t0 (by clear * - hW_K h1_K; omega : _ ≤ 12000 * K)
  have hBa_s := le_trans hBa_s0 (by clear * - hW_K h1_K; omega : _ ≤ 3000 * K)
  have ⟨hBWp_t, hBWp_s, hBWp_o⟩ := br2_pair_ts _ _ r hBa_t hBa_s hW2_t hW2_s hInL hBaseW hW2W'
  have ⟨hCC_t, hCC_s, hCC_o⟩ := br2_pair_ts _ _ r hBWp_t hBWp_s hCl_t hCl_s hInL hBWp_o hClipW
  have ⟨hCIn_t, hCIn_s, hCIn_o⟩ := br2_pair_ts _ _ r hCC_t hCC_s hOf_t hOf_s hInL hCC_o hOffsL
  have hcl := hCcl base W₂ clipN W Wloc offs hWloc hWW hEndW hW2W hClipW hOffsW
  have hCcl_le : Ccl ≤ C0 := by dsimp only [C0]; omega
  have hCen_le : Cen ≤ C0 := by dsimp only [C0]; omega
  have hcl_t : tmClipLocalOffsets.timeOf (((base, W₂), clipN), offs) ≤ C0 * K := le_trans hcl.1 (Nat.mul_le_mul_right K hCcl_le)
  have hcl_s : tmClipLocalOffsets.spaceOf (((base, W₂), clipN), offs) ≤ C0 * K := le_trans hcl.2 (Nat.mul_le_mul_right K hCcl_le)
  have ⟨hClip_t0, hClip_s0⟩ := br2_comp_ts _ tmClipLocalOffsets r hCIn_t hCIn_s hcl_t hcl_s hInL hCIn_o hClippedL
  have hK_C5 : 10 ^ 5 * K ≤ C0 * K := Nat.mul_le_mul_right K (by dsimp only [C0]; omega)
  have hClip_t := le_trans hClip_t0 (by clear * - hW_K h1_K hK_C5; omega : _ ≤ 10 * (C0 * K))
  have hClip_s := le_trans hClip_s0 (by clear * - hW_K h1_K hK_C5; omega : _ ≤ 5 * (C0 * K))
  have ⟨hEIn_t, hEIn_s, hEIn_o⟩ := br2_pair_ts _ _ r hBP_t hBP_s hClip_t hClip_s hInL hBPL hClippedL
  have hen := hCen base prev W Wloc clipped hWloc hWW hBaseW hPrevW hClipW'
  have hKcl_le : W + (clipped.length + 1) * Wloc ≤ K := by
    have := Nat.mul_le_mul_right Wloc (Nat.add_le_add_right hClipLen 1); dsimp only [K]; omega
  have hen_t : tmEncodeLocalOffsets.timeOf ((base, prev), clipped) ≤ C0 * K := le_trans hen.1 (Nat.mul_le_mul hCen_le hKcl_le)
  have hen_s : tmEncodeLocalOffsets.spaceOf ((base, prev), clipped) ≤ C0 * K := le_trans hen.2 (Nat.mul_le_mul hCen_le hKcl_le)
  have ⟨hAll_t, hAll_s⟩ := br2_comp_ts _ tmEncodeLocalOffsets r hEIn_t hEIn_s hen_t hen_s hInL hEIn_o hEncL
  have hm : 100 * C0 * K = 100 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmW2ClipEnc; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - hW_K h1_K hK_C5; omega)
  · unfold tmW2ClipEnc; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - hW_K h1_K hK_C5; omega)

attribute [irreducible] tmW2ClipEnc

private noncomputable def tmW2StepPost :
    TM2Spec (pairBitEnc w2ScanStateEnc (listBitEnc natEnc)) (pairBitEnc (listBitEnc natEnc) w2ScanStateEnc)
      (fun r =>
        let W₁ := r.1.1.1.1; let W₂ := r.1.1.1.2; let clipN := r.1.1.2
        let base := r.1.2.1; let prev := r.1.2.2
        let clipped := clipLocalOffsets (((base, W₂), clipN), r.2)
        let enc := encodeLocalOffsets ((base, prev), clipped)
        (enc.2.reverse, (((W₁, W₂), clipN), (base + W₂, enc.1)))) :=
  let mSt := TM2Spec.fst w2ScanStateEnc (listBitEnc natEnc)
  let mCfg := TM2Spec.comp mSt (TM2Spec.fst (pairBitEnc nat2Enc natEnc) nat2Enc)
  let mW2 := TM2Spec.comp (TM2Spec.comp mCfg (TM2Spec.fst nat2Enc natEnc)) (TM2Spec.snd natEnc natEnc)
  let mBase := TM2Spec.comp (TM2Spec.comp mSt (TM2Spec.snd (pairBitEnc nat2Enc natEnc) nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mPrev' := TM2Spec.comp tmW2ClipEnc (TM2Spec.fst natEnc (listBitEnc natEnc))
  let mGaps := TM2Spec.comp (TM2Spec.comp tmW2ClipEnc (TM2Spec.snd natEnc (listBitEnc natEnc))) (tmListReverse natEnc)
  let mBase' := TM2Spec.comp (TM2Spec.pair mBase mW2) tmNatAdd
  tmSpecCongr (TM2Spec.pair mGaps (TM2Spec.pair mCfg (TM2Spec.pair mBase' mPrev'))) (fun _ => rfl)

private lemma tmW2StepPost_bounds :
    ∃ C : ℕ, ∀ (W₁ W₂ clipN base prev W Wloc : ℕ) (offs : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc clipN).length ≤ W → (natEnc (base + W₂)).length ≤ W → (natEnc prev).length ≤ W →
      (∀ r ∈ offs, r < W₂) →
      tmW2StepPost.timeOf ((((W₁, W₂), clipN), (base, prev)), offs) ≤ C * (W + (offs.length + 1) * Wloc) ∧
      tmW2StepPost.spaceOf ((((W₁, W₂), clipN), (base, prev)), offs) ≤ C * (W + (offs.length + 1) * Wloc) := by
  obtain ⟨Cce, hCce⟩ := tmW2ClipEnc_bounds
  obtain ⟨Crev, hCrev⟩ := hasTSO_tmListReverse natEnc
  let C0 := Cce + Crev + 10 ^ 5
  refine ⟨10 ^ 4 * C0, fun W₁ W₂ clipN base prev W Wloc offs hWloc hWW hW1W hW2W hClipW hEndW hPrevW hOffsLt => ?_⟩
  let st : W2ScanState := (((W₁, W₂), clipN), (base, prev))
  let r := (st, offs)
  let K := W + (offs.length + 1) * Wloc
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have hWloc_K : Wloc ≤ K := le_trans hWW hW_K
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hOW_K : (offs.length + 1) * Wloc ≤ K := by dsimp only [K]; omega
  have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right base W₂)) hEndW
  have hW2W' : (natEnc W₂).length ≤ W := le_trans hW2W hWW
  have hOffsW : ∀ x ∈ offs, (natEnc x).length ≤ Wloc := fun x hx =>
    le_trans (natEnc_length_mono (le_of_lt (hOffsLt x hx))) hW2W
  have hOffsAddW : ∀ x ∈ offs, (natEnc (base + x)).length ≤ W := fun x hx =>
    le_trans (natEnc_length_mono (by have := hOffsLt x hx; omega : base + x ≤ base + W₂)) hEndW
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * Wloc := by rw [pairBitEnc_length]; dsimp only; omega
  have hCfgL : (pairBitEnc nat2Enc natEnc ((W₁, W₂), clipN)).length ≤ 13 * W := by
    rw [pairBitEnc_length]; dsimp only; clear * - hW12L hClipW hWloc hWW; omega
  have hBPL : (nat2Enc (base, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hStL : (w2ScanStateEnc st).length ≤ 33 * W := by
    rw [pairBitEnc_length]; dsimp only [st]; clear * - hCfgL hBPL hW; omega
  have hOffsL : (listBitEnc natEnc offs).length ≤ 4 * K := by
    have h1 := br2_listBitEnc_nat_le offs Wloc hOffsW
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * K := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
        _ ≤ 4 * K := Nat.mul_le_mul_left 4 hOW_K
    exact le_trans h1 h2
  have hInL : (pairBitEnc w2ScanStateEnc (listBitEnc natEnc) r).length ≤ 72 * K := by
    rw [pairBitEnc_length]; dsimp only [r]; clear * - hStL hOffsL hW_K h1_K; omega
  let clipped := clipLocalOffsets (((base, W₂), clipN), offs)
  have hClipLen : clipped.length ≤ offs.length := clipLocalOffsets_length_le _
  have hClipW' : ∀ x ∈ clipped, (natEnc x).length ≤ Wloc ∧ (natEnc (base + x)).length ≤ W := fun x hx =>
    have hx' := clipLocalOffsets_mem hx; ⟨hOffsW x hx', hOffsAddW x hx'⟩
  let enc := encodeLocalOffsets ((base, prev), clipped)
  have hEncOut := br2_encodeLocalOffsets_out_bounds hWloc hWW hPrevW hClipW'
  have hEnc1W : (natEnc enc.1).length ≤ W := hEncOut.1
  have hEnc2L : (listBitEnc natEnc enc.2).length ≤ 8 * K :=
    le_trans hEncOut.2 (Nat.mul_le_mul_left 8 (by
      have := Nat.mul_le_mul_right Wloc (Nat.add_le_add_right hClipLen 1)
      dsimp only [K]; omega))
  have hEnc2RevL : (listBitEnc natEnc enc.2.reverse).length ≤ 8 * K := by
    rw [PrimeCounting.listBitEnc_reverse_length]; exact hEnc2L
  have hEncL : (pairBitEnc natEnc (listBitEnc natEnc) enc).length ≤ 12 * K := by
    rw [pairBitEnc_length]; clear * - hEnc1W hEnc2L hW_K h1_K; omega
  have ⟨hSt_t, hSt_s⟩ := br2_fst_ts w2ScanStateEnc (listBitEnc natEnc) r hStL hOffsL
  have ⟨hCfg_t0, hCfg_s0⟩ := br2_comp_ts _ (TM2Spec.fst (pairBitEnc nat2Enc natEnc) nat2Enc) r hSt_t hSt_s
    (br2_fst_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).1
    (br2_fst_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).2 hInL hStL hCfgL
  have ⟨hBP_t0, hBP_s0⟩ := br2_comp_ts _ (TM2Spec.snd (pairBitEnc nat2Enc natEnc) nat2Enc) r hSt_t hSt_s
    (br2_snd_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).1
    (br2_snd_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).2 hInL hStL hBPL
  have hCfg_t := le_trans hCfg_t0 (by clear * - hW_K h1_K; omega : _ ≤ 4000 * K)
  have hCfg_s := le_trans hCfg_s0 (by clear * - hW_K h1_K; omega : _ ≤ 1200 * K)
  have hBP_t := le_trans hBP_t0 (by clear * - hW_K h1_K; omega : _ ≤ 4000 * K)
  have hBP_s := le_trans hBP_s0 (by clear * - hW_K h1_K; omega : _ ≤ 1200 * K)
  have ⟨hW12_t, hW12_s⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc natEnc) r hCfg_t hCfg_s
    (br2_fst_ts nat2Enc natEnc ((W₁, W₂), clipN) hW12L hClipW).1
    (br2_fst_ts nat2Enc natEnc ((W₁, W₂), clipN) hW12L hClipW).2 hInL hCfgL hW12L
  have ⟨hW2_t0, hW2_s0⟩ := br2_comp_ts _ (TM2Spec.snd natEnc natEnc) r hW12_t hW12_s
    (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).1
    (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).2 hInL hW12L hW2W
  have ⟨hBa_t0, hBa_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) r hBP_t hBP_s
    (br2_fst_ts natEnc natEnc (base, prev) hBaseW hPrevW).1
    (br2_fst_ts natEnc natEnc (base, prev) hBaseW hPrevW).2 hInL hBPL hBaseW
  have hW2_t := le_trans hW2_t0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 30000 * K)
  have hW2_s := le_trans hW2_s0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 6000 * K)
  have hBa_t := le_trans hBa_t0 (by clear * - hW_K h1_K; omega : _ ≤ 12000 * K)
  have hBa_s := le_trans hBa_s0 (by clear * - hW_K h1_K; omega : _ ≤ 3000 * K)
  have ⟨hBWp_t, hBWp_s, hBWp_o⟩ := br2_pair_ts _ _ r hBa_t hBa_s hW2_t hW2_s hInL hBaseW hW2W'
  have hce := hCce W₁ W₂ clipN base prev W Wloc offs hWloc hWW hW1W hW2W hClipW hEndW hPrevW hOffsLt
  have hCce_le : Cce ≤ C0 := by dsimp only [C0]; omega
  have hCrev_le : Crev ≤ C0 := by dsimp only [C0]; omega
  have hEnc_t : tmW2ClipEnc.timeOf r ≤ C0 * K := le_trans hce.1 (Nat.mul_le_mul_right K hCce_le)
  have hEnc_s : tmW2ClipEnc.spaceOf r ≤ C0 * K := le_trans hce.2 (Nat.mul_le_mul_right K hCce_le)
  have ⟨hPr'_t0, hPr'_s0⟩ := br2_comp_ts tmW2ClipEnc (TM2Spec.fst natEnc (listBitEnc natEnc)) r hEnc_t hEnc_s
    (br2_fst_ts natEnc (listBitEnc natEnc) enc hEnc1W hEnc2L).1
    (br2_fst_ts natEnc (listBitEnc natEnc) enc hEnc1W hEnc2L).2 hInL hEncL hEnc1W
  have ⟨hGa0_t, hGa0_s⟩ := br2_comp_ts tmW2ClipEnc (TM2Spec.snd natEnc (listBitEnc natEnc)) r hEnc_t hEnc_s
    (br2_snd_ts natEnc (listBitEnc natEnc) enc hEnc1W hEnc2L).1
    (br2_snd_ts natEnc (listBitEnc natEnc) enc hEnc1W hEnc2L).2 hInL hEncL hEnc2L
  have hrev := hCrev enc.2 trivial; dsimp only at hrev
  have hrev_t : (tmListReverse natEnc).timeOf enc.2 ≤ 9 * (C0 * K) := by
    have hr : C0 * (9 * K) = 9 * (C0 * K) := by ring
    exact le_trans hrev.1 (hr ▸ Nat.mul_le_mul hCrev_le (by clear * - hEnc2L h1_K; omega))
  have hrev_s : (tmListReverse natEnc).spaceOf enc.2 ≤ 9 * (C0 * K) := by
    have hr : C0 * (9 * K) = 9 * (C0 * K) := by ring
    exact le_trans hrev.2.1 (hr ▸ Nat.mul_le_mul hCrev_le (by clear * - hEnc2L h1_K; omega))
  have ⟨hGa_t0, hGa_s0⟩ := br2_comp_ts _ (tmListReverse natEnc) r hGa0_t hGa0_s hrev_t hrev_s hInL hEnc2L hEnc2RevL
  have hK_C5 : 10 ^ 5 * K ≤ C0 * K := Nat.mul_le_mul_right K (by dsimp only [C0]; omega)
  have hPr'_t := le_trans hPr'_t0 (by clear * - hW_K h1_K hK_C5; omega : _ ≤ 200 * (C0 * K))
  have hPr'_s := le_trans hPr'_s0 (by clear * - hW_K h1_K hK_C5; omega : _ ≤ 30 * (C0 * K))
  have hGa_t := le_trans hGa_t0 (by clear * - hW_K h1_K hK_C5; omega : _ ≤ 500 * (C0 * K))
  have hGa_s := le_trans hGa_s0 (by clear * - hW_K h1_K hK_C5; omega : _ ≤ 50 * (C0 * K))
  have hadd_t : tmNatAdd.timeOf (base, W₂) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; clear * - hBaseW hW2W' hW; omega)
  have hadd_s : tmNatAdd.spaceOf (base, W₂) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; clear * - hBaseW hW2W' hW; omega)
  have ⟨hBa'_t, hBa'_s⟩ := br2_comp_ts _ tmNatAdd r hBWp_t hBWp_s hadd_t hadd_s hInL hBWp_o hEndW
  have ⟨hN2_t, hN2_s, hN2_o⟩ := br2_pair_ts _ _ r hBa'_t hBa'_s hPr'_t hPr'_s hInL hEndW hEnc1W
  have ⟨hNSt_t, hNSt_s, hNSt_o⟩ := br2_pair_ts _ _ r hCfg_t hCfg_s hN2_t hN2_s hInL hCfgL hN2_o
  have ⟨hAll_t, hAll_s, _⟩ := br2_pair_ts _ _ r hGa_t hGa_s hNSt_t hNSt_s hInL hEnc2RevL hNSt_o
  have hm : 10 ^ 4 * C0 * K = 10 ^ 4 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmW2StepPost; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - hW_K h1_K hK_C5; omega)
  · unfold tmW2StepPost; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - hW_K h1_K hK_C5; omega)

attribute [irreducible] tmW2StepPost

/-- Full `TM2Spec` step for one `W₂`-block in `tmListScanStream`. -/
noncomputable def tmW2Step (M : MulSpec) :
    TM2Spec (pairBitEnc w2ScanStateEnc blkItemEnc) (pairBitEnc (listBitEnc natEnc) w2ScanStateEnc) w2StepFn :=
  let mSt := TM2Spec.fst w2ScanStateEnc blkItemEnc
  let mW12 := TM2Spec.comp (TM2Spec.comp mSt (TM2Spec.fst (pairBitEnc nat2Enc natEnc) nat2Enc)) (TM2Spec.fst nat2Enc natEnc)
  let mBase := TM2Spec.comp (TM2Spec.comp mSt (TM2Spec.snd (pairBitEnc nat2Enc natEnc) nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mBlk := TM2Spec.snd w2ScanStateEnc blkItemEnc
  let mOffs := TM2Spec.comp (TM2Spec.pair mW12 (TM2Spec.pair mBase mBlk)) (tmCertifyW2GetOffs M)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mSt mOffs) tmW2StepPost) (fun _ => rfl)

lemma tmW2Step_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (W₁ W₂ clipN base prev trueCnt W Wloc : ℕ) (isFlagged : Bool) (subLists : List (List ℕ)),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc clipN).length ≤ W → (natEnc (base + W₂)).length + 1 ≤ W → (natEnc prev).length ≤ W →
      (natEnc trueCnt).length ≤ W →
      subLists.length * W₁ = W₂ →
      (∀ us ∈ subLists, ∀ u ∈ us, u < W₁) →
      subLists.flatten.length ≤ W₂ →
      let needs := w2BlockNeedsAks W₁ subLists trueCnt isFlagged
      let Klin := W + (subLists.length + subLists.flatten.length + 1) * Wloc
      let Taks := if needs then (W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1) else 0
      let Saks := if needs then (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W) else 0
      (tmW2Step M).timeOf ((((W₁, W₂), clipN), (base, prev)), (subLists, (trueCnt, isFlagged))) ≤ C * (Klin + Taks) ∧
      (tmW2Step M).spaceOf ((((W₁, W₂), clipN), (base, prev)), (subLists, (trueCnt, isFlagged))) ≤ C * (Klin + Saks) := by
  obtain ⟨Cget, hCget⟩ := tmCertifyW2GetOffs_bounds M
  obtain ⟨Cpost, hCpost⟩ := tmW2StepPost_bounds
  let C0 := Cget + Cpost + 10 ^ 5
  refine ⟨100 * C0, fun W₁ W₂ clipN base prev trueCnt W Wloc isFlagged subLists
      hWloc hWW hW1W hW2W hClipW hBW hPrevW hCntW hqW1 hSubLt hFlatLe => ?_⟩
  intro needs Klin Taks Saks
  let st : W2ScanState := (((W₁, W₂), clipN), (base, prev))
  let blk := (subLists, (trueCnt, isFlagged))
  let q := (st, blk)
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Klin := by dsimp only [Klin]; omega
  have hWloc_K : Wloc ≤ Klin := le_trans hWW hW_K
  have h1_K : 1 ≤ Klin := le_trans hW hW_K
  have hTot_K : (subLists.length + subLists.flatten.length + 1) * Wloc ≤ Klin := by dsimp only [Klin]; omega
  have hEndW : (natEnc (base + W₂)).length ≤ W := by omega
  have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right base W₂)) hEndW
  have hW2W' : (natEnc W₂).length ≤ W := le_trans hW2W hWW
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * Wloc := by rw [pairBitEnc_length]; dsimp only; omega
  have hCfgL : (pairBitEnc nat2Enc natEnc ((W₁, W₂), clipN)).length ≤ 13 * W := by
    rw [pairBitEnc_length]; dsimp only; clear * - hW12L hClipW hWloc hWW; omega
  have hBPL : (nat2Enc (base, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hStL : (w2ScanStateEnc st).length ≤ 33 * W := by
    rw [pairBitEnc_length]; dsimp only [st]; clear * - hCfgL hBPL hW; omega
  have hSubsL : (listBitEnc (listBitEnc natEnc) subLists).length ≤ 10 * Klin := by
    have hgen : ∀ ss : List (List ℕ), (∀ us ∈ ss, ∀ u ∈ us, u < W₁) →
        (listBitEnc (listBitEnc natEnc) ss).length ≤ (ss.length + ss.flatten.length) * (4 * Wloc + 4) := by
      intro ss; induction ss with
      | nil => intro _; simp [listBitEnc]
      | cons us rest ih =>
        intro hlt
        have husL := br2_listBitEnc_nat_le us Wloc (fun u hu => le_trans (natEnc_length_mono (le_of_lt (hlt us (List.mem_cons_self ..) u hu))) hW1W)
        have hrec := ih (fun v hv => hlt v (List.mem_cons_of_mem us hv))
        rw [br2_listBitEnc_cons_len, List.length_cons, List.flatten_cons, List.length_append]
        have hr : (rest.length + 1 + (us.length + rest.flatten.length)) * (4 * Wloc + 4) =
            (1 + us.length) * (4 * Wloc + 4) + (rest.length + rest.flatten.length) * (4 * Wloc + 4) := by ring
        have h1 : 2 * (us.length * (2 * Wloc + 2)) + 2 ≤ (1 + us.length) * (4 * Wloc + 4) := by
          have : 2 * (us.length * (2 * Wloc + 2)) = us.length * (4 * Wloc + 4) := by ring
          have : (1 + us.length) * (4 * Wloc + 4) = (4 * Wloc + 4) + us.length * (4 * Wloc + 4) := by ring
          omega
        clear * - husL hrec hr h1; omega
    have h1 := hgen subLists hSubLt
    calc _ ≤ (subLists.length + subLists.flatten.length + 1) * (10 * Wloc) :=
          le_trans h1 (Nat.mul_le_mul (Nat.le_succ _) (by omega))
      _ = 10 * ((subLists.length + subLists.flatten.length + 1) * Wloc) := by ring
      _ ≤ 10 * Klin := Nat.mul_le_mul_left 10 hTot_K
  have hCFL : (pairBitEnc natEnc boolBitEnc (trueCnt, isFlagged)).length ≤ 5 * W := by
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; clear * - hCntW hW; omega
  have hBlkL : (blkItemEnc blk).length ≤ 30 * Klin := by
    rw [pairBitEnc_length]; dsimp only [blk]; clear * - hSubsL hCFL hW_K h1_K; omega
  have hInL : (pairBitEnc w2ScanStateEnc blkItemEnc q).length ≤ 110 * Klin := by
    rw [pairBitEnc_length]; dsimp only [q]; clear * - hStL hBlkL hW_K h1_K; omega
  let offs := certifyW2GetOffs ((W₁, W₂), (base, blk))
  have hOffsLt : ∀ r ∈ offs, r < W₂ := by
    intro r hr; unfold offs certifyW2GetOffs at hr; dsimp only [blk] at hr
    split_ifs at hr
    · exact (mem_aksOffsetsInBlock.mp hr).1
    · have := flattenSubblockOffsets_lt W₁ subLists hSubLt r hr; rwa [hqW1] at this
    · exact (mem_aksOffsetsInBlock.mp hr).1
  have hOffsLen_T : W + (offs.length + 1) * Wloc ≤ Klin + Taks := by
    have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
    have hflatLen : (flattenSubblockOffsets (W₁, subLists)).length = subLists.flatten.length :=
      flattenSubblockOffsets_length_eq W₁ subLists
    have haksLen : (aksOffsetsInBlock (base, W₂)).length ≤ W₂ := by
      unfold aksOffsetsInBlock; exact le_trans (List.length_filter_le _ _) (by simp)
    unfold offs certifyW2GetOffs; dsimp only [blk]
    cases isFlagged with
    | true =>
      simp only [↓reduceIte]
      have h1 : (W₂ + 1) * Wloc ≤ Taks := by
        dsimp only [Taks, needs, w2BlockNeedsAks]; simp only [Bool.true_or, ↓reduceIte]
        exact le_trans (Nat.mul_le_mul_left _ (le_trans hWW hW27)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have h2 : ((aksOffsetsInBlock (base, W₂)).length + 1) * Wloc ≤ (W₂ + 1) * Wloc :=
        Nat.mul_le_mul_right Wloc (Nat.add_le_add_right haksLen 1)
      clear * - hW_K h1 h2; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases he : (flattenSubblockOffsets (W₁, subLists)).length = trueCnt
      · simp only [he, decide_true, ↓reduceIte]
        rw [← he, hflatLen]
        have : (subLists.flatten.length + 1) * Wloc ≤ (subLists.length + subLists.flatten.length + 1) * Wloc :=
          Nat.mul_le_mul_right Wloc (by omega)
        clear * - hW_K hTot_K this; dsimp only [Klin]; omega
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : (W₂ + 1) * Wloc ≤ Taks := by
          dsimp only [Taks, needs, w2BlockNeedsAks]; simp only [Bool.false_or, ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte]
          exact le_trans (Nat.mul_le_mul_left _ (le_trans hWW hW27)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have h2 : ((aksOffsetsInBlock (base, W₂)).length + 1) * Wloc ≤ (W₂ + 1) * Wloc :=
          Nat.mul_le_mul_right Wloc (Nat.add_le_add_right haksLen 1)
        clear * - hW_K h1 h2; omega
  have hOffsLen_S : W + (offs.length + 1) * Wloc ≤ Klin + Saks := by
    have hflatLen : (flattenSubblockOffsets (W₁, subLists)).length = subLists.flatten.length :=
      flattenSubblockOffsets_length_eq W₁ subLists
    have haksLen : (aksOffsetsInBlock (base, W₂)).length ≤ W₂ := by
      unfold aksOffsetsInBlock; exact le_trans (List.length_filter_le _ _) (by simp)
    unfold offs certifyW2GetOffs; dsimp only [blk]
    cases isFlagged with
    | true =>
      simp only [↓reduceIte]
      have h1 : (W₂ + 1) * Wloc ≤ Saks := by
        dsimp only [Saks, needs, w2BlockNeedsAks]; simp only [Bool.true_or, ↓reduceIte]
        have : (W₂ + 1) * Wloc ≤ (W₂ + 1) * W := Nat.mul_le_mul_left _ hWW; omega
      have h2 : ((aksOffsetsInBlock (base, W₂)).length + 1) * Wloc ≤ (W₂ + 1) * Wloc :=
        Nat.mul_le_mul_right Wloc (Nat.add_le_add_right haksLen 1)
      clear * - hW_K h1 h2; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases he : (flattenSubblockOffsets (W₁, subLists)).length = trueCnt
      · simp only [he, decide_true, ↓reduceIte]
        rw [← he, hflatLen]
        have : (subLists.flatten.length + 1) * Wloc ≤ (subLists.length + subLists.flatten.length + 1) * Wloc :=
          Nat.mul_le_mul_right Wloc (by omega)
        clear * - hW_K hTot_K this; dsimp only [Klin]; omega
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : (W₂ + 1) * Wloc ≤ Saks := by
          dsimp only [Saks, needs, w2BlockNeedsAks]; simp only [Bool.false_or, ne_eq, he, not_false_eq_true, decide_true, ↓reduceIte]
          have : (W₂ + 1) * Wloc ≤ (W₂ + 1) * W := Nat.mul_le_mul_left _ hWW; omega
        have h2 : ((aksOffsetsInBlock (base, W₂)).length + 1) * Wloc ≤ (W₂ + 1) * Wloc :=
          Nat.mul_le_mul_right Wloc (Nat.add_le_add_right haksLen 1)
        clear * - hW_K h1 h2; omega
  have hOffsL : (listBitEnc natEnc offs).length ≤ 4 * (W + (offs.length + 1) * Wloc) := by
    have h1 := br2_listBitEnc_nat_le offs Wloc (fun r hr => le_trans (natEnc_length_mono (le_of_lt (hOffsLt r hr))) hW2W)
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * ((offs.length + 1) * Wloc) := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
    omega
  -- Combinator bounds
  have ⟨hSt_t, hSt_s⟩ := br2_fst_ts w2ScanStateEnc blkItemEnc q hStL hBlkL
  have ⟨hBl_t, hBl_s⟩ := br2_snd_ts w2ScanStateEnc blkItemEnc q hStL hBlkL
  have ⟨hCfg_t, hCfg_s⟩ := br2_comp_ts _ (TM2Spec.fst (pairBitEnc nat2Enc natEnc) nat2Enc) q hSt_t hSt_s
    (br2_fst_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).1
    (br2_fst_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).2 hInL hStL hCfgL
  have ⟨hBP_t, hBP_s⟩ := br2_comp_ts _ (TM2Spec.snd (pairBitEnc nat2Enc natEnc) nat2Enc) q hSt_t hSt_s
    (br2_snd_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).1
    (br2_snd_ts (pairBitEnc nat2Enc natEnc) nat2Enc st hCfgL hBPL).2 hInL hStL hBPL
  have ⟨hW12_t0, hW12_s0⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc natEnc) q hCfg_t hCfg_s
    (br2_fst_ts nat2Enc natEnc ((W₁, W₂), clipN) hW12L hClipW).1
    (br2_fst_ts nat2Enc natEnc ((W₁, W₂), clipN) hW12L hClipW).2 hInL hCfgL hW12L
  have ⟨hBa_t0, hBa_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) q hBP_t hBP_s
    (br2_fst_ts natEnc natEnc (base, prev) hBaseW hPrevW).1
    (br2_fst_ts natEnc natEnc (base, prev) hBaseW hPrevW).2 hInL hBPL hBaseW
  have hW12_t := le_trans hW12_t0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 15000 * Klin)
  have hW12_s := le_trans hW12_s0 (by clear * - hW_K hWloc_K h1_K; omega : _ ≤ 3000 * Klin)
  have hBa_t := le_trans hBa_t0 (by clear * - hW_K h1_K; omega : _ ≤ 15000 * Klin)
  have hBa_s := le_trans hBa_s0 (by clear * - hW_K h1_K; omega : _ ≤ 3000 * Klin)
  have ⟨hBB_t, hBB_s, hBB_o⟩ := br2_pair_ts _ _ q hBa_t hBa_s hBl_t hBl_s hInL hBaseW hBlkL
  have ⟨hGIn_t, hGIn_s, hGIn_o⟩ := br2_pair_ts _ _ q hW12_t hW12_s hBB_t hBB_s hInL hW12L hBB_o
  have hget := hCget W₁ W₂ base trueCnt W Wloc isFlagged subLists hWloc hWW hW1W hW2W hBW hCntW hqW1 hSubLt hFlatLe
  dsimp only at hget
  have hCget_le : Cget ≤ C0 := by dsimp only [C0]; omega
  have hCpost_le : Cpost ≤ C0 := by dsimp only [C0]; omega
  have hget_t : (tmCertifyW2GetOffs M).timeOf ((W₁, W₂), (base, blk)) ≤ C0 * (Klin + Taks) :=
    le_trans hget.1 (Nat.mul_le_mul_right _ hCget_le)
  have hget_s : (tmCertifyW2GetOffs M).spaceOf ((W₁, W₂), (base, blk)) ≤ C0 * (Klin + Saks) :=
    le_trans hget.2 (Nat.mul_le_mul_right _ hCget_le)
  have hOffsL_T : (listBitEnc natEnc offs).length ≤ 4 * (Klin + Taks) := le_trans hOffsL (Nat.mul_le_mul_left 4 hOffsLen_T)
  have hOffsL_S : (listBitEnc natEnc offs).length ≤ 4 * (Klin + Saks) := le_trans hOffsL (Nat.mul_le_mul_left 4 hOffsLen_S)
  have hOf_t0 := (br2_comp_ts _ (tmCertifyW2GetOffs M) q hGIn_t hGIn_s hget_t hget_s hInL hGIn_o hOffsL_T).1
  have hOf_s0 := (br2_comp_ts _ (tmCertifyW2GetOffs M) q hGIn_t hGIn_s hget_t hget_s hInL hGIn_o hOffsL_S).2
  have hKTC : 10 ^ 5 * (Klin + Taks) ≤ C0 * (Klin + Taks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hKSC : 10 ^ 5 * (Klin + Saks) ≤ C0 * (Klin + Saks) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hOf_t := le_trans hOf_t0 (by clear * - hW_K hWloc_K h1_K hKTC; omega : _ ≤ 10 * (C0 * (Klin + Taks)))
  have hOf_s := le_trans hOf_s0 (by clear * - hW_K hWloc_K h1_K hKSC; omega : _ ≤ 5 * (C0 * (Klin + Saks)))
  have hPIn_t := (br2_pair_ts _ _ q hSt_t hSt_s hOf_t hOf_s hInL hStL hOffsL_T).1
  have hPIn_s := (br2_pair_ts _ _ q hSt_t hSt_s hOf_t hOf_s hInL hStL hOffsL_S).2
  have hPIn_oT : (pairBitEnc w2ScanStateEnc (listBitEnc natEnc) (st, offs)).length ≤ 72 * (Klin + Taks) := by
    rw [pairBitEnc_length]; dsimp only; clear * - hStL hOffsL_T hW_K h1_K; omega
  have hPIn_oS : (pairBitEnc w2ScanStateEnc (listBitEnc natEnc) (st, offs)).length ≤ 72 * (Klin + Saks) := by
    rw [pairBitEnc_length]; dsimp only; clear * - hStL hOffsL_S hW_K h1_K; omega
  have hpost := hCpost W₁ W₂ clipN base prev W Wloc offs hWloc hWW hW1W hW2W hClipW hEndW hPrevW hOffsLt
  have hpost_t : tmW2StepPost.timeOf (st, offs) ≤ C0 * (Klin + Taks) := le_trans hpost.1 (Nat.mul_le_mul hCpost_le hOffsLen_T)
  have hpost_s : tmW2StepPost.spaceOf (st, offs) ≤ C0 * (Klin + Saks) := le_trans hpost.2 (Nat.mul_le_mul hCpost_le hOffsLen_S)
  have hOutL_base : (pairBitEnc (listBitEnc natEnc) w2ScanStateEnc (w2StepFn q)).length ≤ 60 * (W + (offs.length + 1) * Wloc) := by
    unfold w2StepFn; dsimp only [q, st, blk]
    let clipped := clipLocalOffsets (((base, W₂), clipN), offs)
    let enc := encodeLocalOffsets ((base, prev), clipped)
    have hClipLen : clipped.length ≤ offs.length := clipLocalOffsets_length_le _
    have hClipW' : ∀ x ∈ clipped, (natEnc x).length ≤ Wloc ∧ (natEnc (base + x)).length ≤ W := fun x hx =>
      have hx' := clipLocalOffsets_mem hx
      ⟨le_trans (natEnc_length_mono (le_of_lt (hOffsLt x hx'))) hW2W,
       le_trans (natEnc_length_mono (by have := hOffsLt x hx'; omega : base + x ≤ base + W₂)) hEndW⟩
    have hEncOut := br2_encodeLocalOffsets_out_bounds hWloc hWW hPrevW hClipW'
    have hEnc1W : (natEnc enc.1).length ≤ W := hEncOut.1
    have hEnc2L : (listBitEnc natEnc enc.2).length ≤ 8 * (W + (offs.length + 1) * Wloc) :=
      le_trans hEncOut.2 (Nat.mul_le_mul_left 8 (by
        have := Nat.mul_le_mul_right Wloc (Nat.add_le_add_right hClipLen 1); omega))
    have hNStL : (w2ScanStateEnc (((W₁, W₂), clipN), (base + W₂, enc.1))).length ≤ 40 * W := by
      have hBP'L : (nat2Enc (base + W₂, enc.1)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
      rw [pairBitEnc_length]; dsimp only; clear * - hCfgL hBP'L hW; omega
    rw [pairBitEnc_length]; dsimp only; rw [PrimeCounting.listBitEnc_reverse_length]
    change 2 * (listBitEnc natEnc enc.2).length + 2 + (w2ScanStateEnc (((W₁, W₂), clipN), (base + W₂, enc.1))).length ≤ _
    clear * - hEnc2L hNStL hW; omega
  have hOutL_T : (pairBitEnc (listBitEnc natEnc) w2ScanStateEnc (w2StepFn q)).length ≤ 60 * (Klin + Taks) :=
    le_trans hOutL_base (Nat.mul_le_mul_left 60 hOffsLen_T)
  have hOutL_S : (pairBitEnc (listBitEnc natEnc) w2ScanStateEnc (w2StepFn q)).length ≤ 60 * (Klin + Saks) :=
    le_trans hOutL_base (Nat.mul_le_mul_left 60 hOffsLen_S)
  have hAll_t := (br2_comp_ts _ tmW2StepPost q hPIn_t hPIn_s.1 hpost_t hpost_s hInL hPIn_oT hOutL_T).1
  have hAll_s := (br2_comp_ts _ tmW2StepPost q hPIn_t hPIn_s.1 hpost_t hpost_s hInL hPIn_oS hOutL_S).2
  have hmT : 100 * C0 * (Klin + Taks) = 100 * (C0 * (Klin + Taks)) := by ring
  have hmS : 100 * C0 * (Klin + Saks) = 100 * (C0 * (Klin + Saks)) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmW2Step; dsimp only [tmSpecCongr]; rw [hmT]
    exact le_trans hAll_t (by clear * - hW_K h1_K hKTC; omega)
  · unfold tmW2Step; dsimp only [tmSpecCongr]; rw [hmS]
    exact le_trans hAll_s (by clear * - hW_K h1_K hKSC; omega)

attribute [irreducible] tmW2Step

/-! ## Section 4: Full Verification-Block Interval Machine (`tmDecodeCertifyInterval`) -/

/-- Configuration tuple `(((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN)))` for `tmDecodeCertifyInterval`. -/
abbrev DecodeCfg := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev decodeCfgEnc := pairBitEnc TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc

/-- Full input type & encoding for `tmDecodeCertifyInterval`:
`(cfg, ((T, F), (piBnd, prev)))`. -/
abbrev DecodeIntervalInput := DecodeCfg × ((List Bool × List ℕ) × (List ℕ × ℕ))
abbrev decodeIntervalInputEnc :=
  pairBitEnc decodeCfgEnc
    (pairBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc natEnc))
      (pairBitEnc (listBitEnc natEnc) natEnc))

/-- Pure preparation function producing `(st0, blockRecords)` for the `W₂`-block scan. -/
def prepBlockRecords (inp : DecodeIntervalInput) :
    W2ScanState × List (List (List ℕ) × (ℕ × Bool)) :=
  let X := inp.1.1.1.1; let L := inp.1.1.1.2; let W₁ := inp.1.1.2.1; let W₂ := inp.1.1.2.2
  let R₂ := inp.1.2.1.1; let R₃ := inp.1.2.1.2; let P := inp.1.2.2.1; let clipN := inp.1.2.2.2
  let T := inp.2.1.1; let F := inp.2.1.2; let piBnd := inp.2.2.1; let prev := inp.2.2.2
  let decodedSubs := decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)
  let decodedBlocks := chunkLinear (W₂ / W₁) decodedSubs
  let j0 := X / W₂
  let numW2 := L / W₂
  let trueCounts := sliceBlockCounts ((j0, numW2), piBnd)
  let flags := flagRangeFromSorted ((j0, numW2), F)
  ((((W₁, W₂), clipN), (X, prev)), decodedBlocks.zip (trueCounts.zip flags))

/-- Pure specification of the full verification-block decode, count-certification, and AKS repair machine. -/
def decodeCertifyInterval (inp : DecodeIntervalInput) : ℕ × List ℕ :=
  let prep := prepBlockRecords inp
  let scan := listScanRev w2StepFn prep.1 prep.2
  (scan.1.2.2, scan.2.reverse)

/-- Submachine A1a: decodes all `W₁`-subblocks of `T`. -/
private noncomputable def tmPrepSubs (M : MulSpec) :
    TM2Spec decodeIntervalInputEnc (listBitEnc (listBitEnc natEnc))
      (fun inp =>
        let W₁ := inp.1.1.2.1; let R₂ := inp.1.2.1.1; let R₃ := inp.1.2.1.2; let P := inp.1.2.2.1
        decodeAllSubblocks (((R₂, R₃), (W₁, P)), inp.2.1.1)) :=
  let mCfg := TM2Spec.fst decodeCfgEnc _
  let mDat := TM2Spec.snd decodeCfgEnc _
  let mC1 := TM2Spec.comp mCfg (TM2Spec.fst TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc)
  let mC2 := TM2Spec.comp mCfg (TM2Spec.snd TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc)
  let mW1 := TM2Spec.comp (TM2Spec.comp mC1 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mR23 := TM2Spec.comp mC2 (TM2Spec.fst nat2Enc nat2Enc)
  let mP := TM2Spec.comp (TM2Spec.comp mC2 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mT := TM2Spec.comp (TM2Spec.comp mDat (TM2Spec.fst _ _)) (TM2Spec.fst (listBitEnc boolBitEnc) (listBitEnc natEnc))
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR23 (TM2Spec.pair mW1 mP)) mT) (tmDecodeAllSubblocks M)) (fun _ => rfl)

/-- Submachine A1b: chunks decoded subblocks into `W₂`-blocks of `W₂ / W₁` subblocks. -/
private noncomputable def tmPrepBlks (M : MulSpec) :
    TM2Spec decodeIntervalInputEnc (listBitEnc (listBitEnc (listBitEnc natEnc)))
      (fun inp =>
        let W₁ := inp.1.1.2.1; let W₂ := inp.1.1.2.2
        let R₂ := inp.1.2.1.1; let R₃ := inp.1.2.1.2; let P := inp.1.2.2.1
        chunkLinear (W₂ / W₁) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), inp.2.1.1))) :=
  let mW12 := TM2Spec.comp (TM2Spec.comp (TM2Spec.fst decodeCfgEnc _) (TM2Spec.fst TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc))
    (TM2Spec.snd nat2Enc nat2Enc)
  let mW1 := TM2Spec.comp mW12 (TM2Spec.fst natEnc natEnc)
  let mW2 := TM2Spec.comp mW12 (TM2Spec.snd natEnc natEnc)
  let mQ := TM2Spec.comp (TM2Spec.pair mW2 mW1) tmNatDiv
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mQ (tmPrepSubs M)) (tmChunkLinear (listBitEnc natEnc))) (fun _ => rfl)

/-- Submachine A1c: computes `(X / W₂, L / W₂)`. -/
private noncomputable def tmPrepJN :
    TM2Spec decodeIntervalInputEnc nat2Enc (fun inp => (inp.1.1.1.1 / inp.1.1.2.2, inp.1.1.1.2 / inp.1.1.2.2)) :=
  let mC1 := TM2Spec.comp (TM2Spec.fst decodeCfgEnc _) (TM2Spec.fst TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc)
  let mXL := TM2Spec.comp mC1 (TM2Spec.fst nat2Enc nat2Enc)
  let mX := TM2Spec.comp mXL (TM2Spec.fst natEnc natEnc)
  let mL := TM2Spec.comp mXL (TM2Spec.snd natEnc natEnc)
  let mW2 := TM2Spec.comp (TM2Spec.comp mC1 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mJ0 := TM2Spec.comp (TM2Spec.pair mX mW2) tmNatDiv
  let mNumW2 := TM2Spec.comp (TM2Spec.pair mL mW2) tmNatDiv
  tmSpecCongr (TM2Spec.pair mJ0 mNumW2) (fun _ => rfl)

/-- Submachine A1: builds `(decodedBlocks, (j0, numW2))` from `DecodeIntervalInput`. -/
private noncomputable def tmPrepDecoded (M : MulSpec) :
    TM2Spec decodeIntervalInputEnc
      (pairBitEnc (listBitEnc (listBitEnc (listBitEnc natEnc))) nat2Enc)
      (fun inp =>
        let X := inp.1.1.1.1; let L := inp.1.1.1.2; let W₁ := inp.1.1.2.1; let W₂ := inp.1.1.2.2
        let R₂ := inp.1.2.1.1; let R₃ := inp.1.2.1.2; let P := inp.1.2.2.1
        let T := inp.2.1.1
        (chunkLinear (W₂ / W₁) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)), (X / W₂, L / W₂))) :=
  tmSpecCongr (TM2Spec.pair (tmPrepBlks M) tmPrepJN) (fun _ => rfl)

/-- Submachine A2a: builds `st0 = (((W₁, W₂), clipN), (X, prev))` from `DecodeIntervalInput`. -/
private noncomputable def tmPrepSt0 :
    TM2Spec decodeIntervalInputEnc w2ScanStateEnc
      (fun inp => (((inp.1.1.2.1, inp.1.1.2.2), inp.1.2.2.2), (inp.1.1.1.1, inp.2.2.2))) :=
  let mCfg := TM2Spec.fst decodeCfgEnc _
  let mDat := TM2Spec.snd decodeCfgEnc _
  let mC1 := TM2Spec.comp mCfg (TM2Spec.fst TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc)
  let mC2 := TM2Spec.comp mCfg (TM2Spec.snd TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc)
  let mX := TM2Spec.comp (TM2Spec.comp mC1 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mW12 := TM2Spec.comp mC1 (TM2Spec.snd nat2Enc nat2Enc)
  let mClip := TM2Spec.comp (TM2Spec.comp mC2 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mPrev := TM2Spec.comp (TM2Spec.comp mDat (TM2Spec.snd _ _)) (TM2Spec.snd (listBitEnc natEnc) natEnc)
  tmSpecCongr (TM2Spec.pair (TM2Spec.pair mW12 mClip) (TM2Spec.pair mX mPrev)) (fun _ => rfl)

/-- Submachine A2b: builds `(trueCounts, flags)` from `(DecodeIntervalInput, (j0, numW2))`. -/
private noncomputable def tmPrepCF :
    TM2Spec (pairBitEnc decodeIntervalInputEnc nat2Enc)
      (pairBitEnc (listBitEnc natEnc) (listBitEnc boolBitEnc))
      (fun r => (sliceBlockCounts (r.2, r.1.2.2.1), flagRangeFromSorted (r.2, r.1.2.1.2))) :=
  let mIn := TM2Spec.fst decodeIntervalInputEnc nat2Enc
  let mJN := TM2Spec.snd decodeIntervalInputEnc nat2Enc
  let mDat := TM2Spec.comp mIn (TM2Spec.snd decodeCfgEnc _)
  let mF := TM2Spec.comp (TM2Spec.comp mDat (TM2Spec.fst _ _)) (TM2Spec.snd (listBitEnc boolBitEnc) (listBitEnc natEnc))
  let mPi := TM2Spec.comp (TM2Spec.comp mDat (TM2Spec.snd _ _)) (TM2Spec.fst (listBitEnc natEnc) natEnc)
  let mCnts := TM2Spec.comp (TM2Spec.pair mJN mPi) tmSliceBlockCounts
  let mFlags := TM2Spec.comp (TM2Spec.pair mJN mF) tmFlagRangeFromSorted
  tmSpecCongr (TM2Spec.pair mCnts mFlags) (fun _ => rfl)

/-- Submachine A2: builds `(st0, (trueCounts, flags))` from `(DecodeIntervalInput, (j0, numW2))`. -/
private noncomputable def tmPrepCountsFlags :
    TM2Spec (pairBitEnc decodeIntervalInputEnc nat2Enc)
      (pairBitEnc w2ScanStateEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc boolBitEnc)))
      (fun r =>
        let inp := r.1; let jn := r.2
        let X := inp.1.1.1.1; let W₁ := inp.1.1.2.1; let W₂ := inp.1.1.2.2
        let clipN := inp.1.2.2.2
        let F := inp.2.1.2; let piBnd := inp.2.2.1; let prev := inp.2.2.2
        ((((W₁, W₂), clipN), (X, prev)),
          (sliceBlockCounts (jn, piBnd), flagRangeFromSorted (jn, F)))) :=
  let mSt0 := TM2Spec.comp (TM2Spec.fst decodeIntervalInputEnc nat2Enc) tmPrepSt0
  tmSpecCongr (TM2Spec.pair mSt0 tmPrepCF) (fun _ => rfl)

/-- Submachine A3: zips `(decodedBlocks, (st0, (trueCounts, flags)))` into `(st0, blockRecords)`. -/
private noncomputable def tmPrepZip :
    TM2Spec
      (pairBitEnc (listBitEnc (listBitEnc (listBitEnc natEnc)))
        (pairBitEnc w2ScanStateEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc boolBitEnc))))
      (pairBitEnc w2ScanStateEnc (listBitEnc blkItemEnc))
      (fun r => (r.2.1, r.1.zip (r.2.2.1.zip r.2.2.2))) :=
  let mBlks := TM2Spec.fst (listBitEnc (listBitEnc (listBitEnc natEnc))) _
  let mR := TM2Spec.snd (listBitEnc (listBitEnc (listBitEnc natEnc))) _
  let mSt0 := TM2Spec.comp mR (TM2Spec.fst w2ScanStateEnc _)
  let mCF := TM2Spec.comp mR (TM2Spec.snd w2ScanStateEnc _)
  let mZipCF := TM2Spec.comp mCF (CompressedConvolution.tmZipList natEnc boolBitEnc)
  let mZipAll := TM2Spec.comp (TM2Spec.pair mBlks mZipCF)
    (CompressedConvolution.tmZipList (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc))
  tmSpecCongr (TM2Spec.pair mSt0 mZipAll) (fun _ => rfl)

/-- Stage A: full preparation machine `(cfg, ((T, F), (piBnd, prev))) ↦ (st0, blockRecords)`. -/
noncomputable def tmPrepBlockRecords (M : MulSpec) :
    TM2Spec decodeIntervalInputEnc (pairBitEnc w2ScanStateEnc (listBitEnc blkItemEnc))
      prepBlockRecords :=
  let mDec := tmPrepDecoded M
  let mBlks := TM2Spec.comp mDec (TM2Spec.fst _ nat2Enc)
  let mJN := TM2Spec.comp mDec (TM2Spec.snd _ nat2Enc)
  let mCF := TM2Spec.comp (TM2Spec.pair (TM2Spec.id decodeIntervalInputEnc) mJN) tmPrepCountsFlags
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mBlks mCF) tmPrepZip) (fun _ => rfl)

/-- Stage B: runs `tmListScanStream (tmW2Step M)` and reverses the accumulated gap stream. -/
noncomputable def tmRunBlockScan (M : MulSpec) :
    TM2Spec (pairBitEnc w2ScanStateEnc (listBitEnc blkItemEnc)) (pairBitEnc natEnc (listBitEnc natEnc))
      (fun q =>
        let scan := listScanRev w2StepFn q.1 q.2
        (scan.1.2.2, scan.2.reverse)) :=
  let mScan := tmListScanStream (tmW2Step M)
  let mStFin := TM2Spec.comp mScan (TM2Spec.fst w2ScanStateEnc (listBitEnc natEnc))
  let mPrevFin := TM2Spec.comp (TM2Spec.comp mStFin (TM2Spec.snd (pairBitEnc nat2Enc natEnc) nat2Enc))
    (TM2Spec.snd natEnc natEnc)
  let mGaps := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd w2ScanStateEnc (listBitEnc natEnc)))
    (tmListReverse natEnc)
  tmSpecCongr (TM2Spec.pair mPrevFin mGaps) (fun _ => rfl)

/-- Top-level verification-block decode, count-certification, and AKS repair `FinTM2` machine. -/
noncomputable def tmDecodeCertifyInterval (M : MulSpec) :
    TM2Spec decodeIntervalInputEnc (pairBitEnc natEnc (listBitEnc natEnc))
      decodeCertifyInterval :=
  tmSpecCongr (TM2Spec.comp (tmPrepBlockRecords M) (tmRunBlockScan M)) (fun _ => rfl)

/-! ## Section 5: Exact Functional Correctness & Repair-Count Bound -/

/-- Set of `W₂`-block offsets `k < L / W₂` in `[X, X + L)` whose `W₂`-block index `X / W₂ + k`
is flagged in `F`. -/
def flaggedW2Blocks (X L W₂ : ℕ) (F : List ℕ) : Finset ℕ :=
  (Finset.range (L / W₂)).filter (fun k => X / W₂ + k ∈ F)

/-- Set of `W₂`-block offsets `k < L / W₂` in `[X, X + L)` containing at least one `W₁`-subblock
with strictly more than `R₃` primes. -/
def crowdedW2Blocks (X L W₁ W₂ R₃ : ℕ) : Finset ℕ :=
  (Finset.range (L / W₂)).filter (fun k =>
    ∃ i < W₂ / W₁,
      R₃ < ((Finset.Ico (X + (k * (W₂ / W₁) + i) * W₁)
                        (X + (k * (W₂ / W₁) + i + 1) * W₁)).filter Nat.Prime).card)

/-- Exact count of `W₂`-blocks in `prepBlockRecords inp` that trigger the AKS fallback path. -/
def aksRepairCount (inp : DecodeIntervalInput) : ℕ :=
  let W₁ := inp.1.1.2.1
  ((prepBlockRecords inp).2.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length

/-- Key per-`W₂`-block algebraic certification lemma: on any unflagged `W₂`-block whose flat
syndrome bits match the prime indicator on `[base, base + W₂)`,
1. `certifyW2GetOffs` ALWAYS returns the exact ascending local prime offsets `aksOffsetsInBlock (base, W₂)`,
2. If every `W₁`-subblock in `[base, base + W₂)` has `≤ R₃` primes, then `w2BlockNeedsAks = false`
   (AKS is NOT invoked!). -/
lemma certifyW2GetOffs_exact_and_trigger
    {W₁ W₂ R₂ R₃ P base : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂)
    (hR₂ : 1 ≤ R₂) (hR₃ : 1 ≤ R₃) (hW₁_pos : 1 ≤ W₁) (hW₁_le : W₁ ≤ 2 ^ R₂ - 1)
    (hW₁_dvd_W₂ : W₁ ∣ W₂)
    (subBits : List (List Bool))
    (hsub_len : subBits.length = W₂ / W₁)
    (hsub_each : ∀ b ∈ subBits, b.length = 2 * R₂ * R₃)
    (hsub_sound : ∀ i (hi : i < W₂ / W₁) t (_ : t < 2 * R₂ * R₃),
      (subBits[i]'(by rw [hsub_len]; exact hi)).getD t false =
        syndromeBit W₁ R₂ P t (fun u => decide (base + i * W₁ + u).Prime)) :
    let q := W₂ / W₁
    let subLists := subBits.map (fun b => syndromeDecode (((R₂, R₃), (W₁, P)), bitsToSyndromeWords R₂ b))
    let trueCnt := ((Finset.Ico base (base + W₂)).filter Nat.Prime).card
    certifyW2GetOffs ((W₁, W₂), (base, (subLists, (trueCnt, false)))) = aksOffsetsInBlock (base, W₂) ∧
    ((∀ i < q, ((Finset.Ico (base + i * W₁) (base + (i + 1) * W₁)).filter Nat.Prime).card ≤ R₃) →
      w2BlockNeedsAks W₁ subLists trueCnt false = false) := by
  intro q subLists trueCnt
  have hqW1 : q * W₁ = W₂ := Nat.div_mul_cancel hW₁_dvd_W₂
  let v : Fin q → Fin W₁ → ZMod 2 := fun i u => if (base + i.val * W₁ + u.val).Prime then 1 else 0
  let zWords : Fin q → List ℕ := fun i => bitsToSyndromeWords R₂ (subBits[i.val]'(by rw [hsub_len]; exact i.isLt))
  have hz_spec : ∀ i : Fin q,
      (zWords i).length = 2 * R₃ ∧
      (let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
       ∀ j (hj : j < 2 * R₃), mkF P ((zWords i)[j]'(by
         have hlen : (zWords i).length = 2 * R₃ :=
           (bitsToSyndromeWords_spec hIrr hdeg hR₂
             (subBits[i.val]'(by rw [hsub_len]; exact i.isLt))
             (fun u => decide (base + i.val * W₁ + u).Prime)
             (hsub_each _ (List.getElem_mem _)) (hsub_sound i.val i.isLt)).1
         omega)) =
         PrimeMTM.syndrome (fun u : Fin W₁ => mkF P (u.val + 1)) (v i) j) := by
    intro i
    have hb_len := hsub_each (subBits[i.val]'(by rw [hsub_len]; exact i.isLt)) (List.getElem_mem _)
    have hsp := bitsToSyndromeWords_spec hIrr hdeg hR₂
      (subBits[i.val]'(by rw [hsub_len]; exact i.isLt))
      (fun u => decide (base + i.val * W₁ + u).Prime) hb_len (hsub_sound i.val i.isLt)
    refine ⟨hsp.1, ?_⟩
    intro _ j hj
    have h1 := hsp.2.2 j hj
    convert h1 using 2
    ext u; dsimp only [v]; by_cases hp : (base + i.val * W₁ + u.val).Prime <;> simp [hp]
  have hcert := syndromeDecode_one_sided_weight_certification hIrr hdeg hR₂ hR₃ hW₁_le v zWords
    (fun i => (hz_spec i).1) (fun i => (hz_spec i).2)
  dsimp only at hcert
  let T : Fin q → Finset ℕ := fun i => (PrimeMTM.binSupp (v i)).image Fin.val
  let U : Fin q → Finset ℕ := fun i => (syndromeDecode (((R₂, R₃), (W₁, P)), zWords i)).toFinset
  -- Connect `T i` to primes in `[base + i * W₁, base + (i + 1) * W₁)`
  have hT_mem : ∀ (i : Fin q) (u : ℕ), u ∈ T i ↔ u < W₁ ∧ (base + i.val * W₁ + u).Prime := by
    intro i u; simp only [T, PrimeMTM.binSupp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, v]
    constructor
    · rintro ⟨⟨u', hu'⟩, hv, rfl⟩
      by_cases hp : (base + i.val * W₁ + u').Prime
      · exact ⟨hu', hp⟩
      · simp only [hp, ↓reduceIte] at hv; exact absurd hv (by decide)
    · rintro ⟨hu, hp⟩; refine ⟨⟨u, hu⟩, ?_, rfl⟩; simp only [hp, ↓reduceIte]
  have hT_card_eq : ∀ i : Fin q,
      (T i).card = ((Finset.Ico (base + i.val * W₁) (base + (i.val + 1) * W₁)).filter Nat.Prime).card := by
    intro i
    refine Finset.card_bij (fun u _ => base + i.val * W₁ + u) ?_ ?_ ?_
    · intro u hu; rw [hT_mem] at hu; simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, ?_⟩, hu.2⟩
      have : (i.val + 1) * W₁ = i.val * W₁ + W₁ := by ring
      omega
    · intro a _ b _ hab; omega
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_Ico] at hp
      have : (i.val + 1) * W₁ = i.val * W₁ + W₁ := by ring
      refine ⟨p - (base + i.val * W₁), ?_, by omega⟩
      rw [hT_mem]; exact ⟨by omega, by convert hp.2 using 1; omega⟩
  have hsumT : ∑ i : Fin q, (T i).card = trueCnt := by
    have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin q)),
        (T i).card = ((Finset.Ico (base + i.val * W₁) (base + (i.val + 1) * W₁)).filter Nat.Prime).card :=
      fun i _ => hT_card_eq i
    rw [Finset.sum_congr rfl hdisj, ← Finset.card_biUnion]
    · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩, hp⟩
        have hi : (i.val + 1) * W₁ ≤ q * W₁ := Nat.mul_le_mul_right W₁ i.isLt
        exact ⟨⟨by omega, by omega⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        let idx := (p - base) / W₁
        have hidx_lt : idx < q := by
          have : p - base < q * W₁ := by omega
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        refine ⟨⟨idx, hidx_lt⟩, ⟨?_, ?_⟩, hp⟩
        · dsimp only [idx]; have := Nat.div_mul_le_self (p - base) W₁; omega
        · dsimp only [idx]; have := Nat.lt_mul_div_succ (p - base) (by omega : 0 < W₁)
          have hmul : ((p - base) / W₁ + 1) * W₁ = W₁ * ((p - base) / W₁ + 1) := mul_comm _ _
          omega
    · intro i _ j _ hij
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hpi hpj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hpi hpj
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (i.val + 1) * W₁ ≤ j.val * W₁ := Nat.mul_le_mul_right W₁ hlt; omega
      · have : (j.val + 1) * W₁ ≤ i.val * W₁ := Nat.mul_le_mul_right W₁ hgt; omega
  -- Connect `cand := flattenSubblockOffsets (W₁, subLists)` to `U`
  let cand := flattenSubblockOffsets (W₁, subLists)
  have hsubLists_len : subLists.length = q := by dsimp only [subLists]; rw [List.length_map, hsub_len]
  have hsubLists_lt : ∀ us ∈ subLists, ∀ u ∈ us, u < W₁ := by
    intro us hus u hu; dsimp only [subLists] at hus
    rcases List.mem_map.mp hus with ⟨b, _, rfl⟩
    exact syndromeDecode_lt_W1 _ u hu
  have hsubLists_pw : ∀ us ∈ subLists, us.Pairwise (· < ·) := by
    intro us hus; dsimp only [subLists] at hus
    rcases List.mem_map.mp hus with ⟨b, _, rfl⟩
    exact syndromeDecode_pairwise_lt _
  have hflat := flattenSubblockOffsets_pairwise_mem W₁ subLists hsubLists_lt hsubLists_pw
  have hcand_len : cand.length = ∑ i : Fin q, (U i).card := by
    have h1 : cand.length = subLists.flatten.length := flattenSubblockOffsets_length_eq W₁ subLists
    rw [h1, List.length_flatten]
    have hmap : (subLists.map List.length).sum = ∑ i : Fin q, (subLists[i.val]'(by rw [hsubLists_len]; exact i.isLt)).length := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem
      · simp [hsubLists_len]
      · intro k hk1 hk2; simp
    rw [hmap]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : subLists[i.val]'(by rw [hsubLists_len]; exact i.isLt) = syndromeDecode (((R₂, R₃), (W₁, P)), zWords i) := by
      dsimp only [subLists, zWords]; exact List.getElem_map _
    rw [heq, List.toFinset_card_of_nodup ((syndromeDecode_pairwise_lt _).imp ne_of_lt)]
  constructor
  · dsimp only [certifyW2GetOffs]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (if decide (cand.length = trueCnt) then cand else aksOffsetsInBlock (base, W₂)) = aksOffsetsInBlock (base, W₂)
    by_cases he : cand.length = trueCnt
    · simp only [he, decide_true, ↓reduceIte]
      have hsumEq : ∑ i : Fin q, (U i).card = ∑ i : Fin q, (T i).card := by rw [← hcand_len, hsumT, he]
      have hall := hcert.2.mp hsumEq
      -- Both `cand` and `aksOffsetsInBlock (base, W₂)` are strictly sorted with identical elements!
      have hpw1 : cand.Pairwise (· < ·) := hflat.1
      have hpw2 : (aksOffsetsInBlock (base, W₂)).Pairwise (· < ·) := by
        unfold aksOffsetsInBlock; exact List.pairwise_lt_range.filter _
      have hperm : cand.Perm (aksOffsetsInBlock (base, W₂)) := by
        rw [List.perm_ext_iff_of_nodup (hpw1.imp ne_of_lt) (hpw2.imp ne_of_lt)]
        intro r
        rw [hflat.2 r, mem_aksOffsetsInBlock]
        constructor
        · rintro ⟨i, hi, u, hu, rfl⟩
          have hi_q : i < q := by rwa [← hsubLists_len]
          let fi : Fin q := ⟨i, hi_q⟩
          have hu_U : u ∈ U fi := by
            have hget : subLists.getD i [] = syndromeDecode (((R₂, R₃), (W₁, P)), zWords fi) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
              dsimp only [subLists, zWords, fi]; exact List.getElem_map _
            rw [hget] at hu; exact List.mem_toFinset.mpr hu
          have hu_T : u ∈ T fi := by dsimp only [U, T] at hu_U ⊢; rwa [← (hall fi).2]
          rw [hT_mem] at hu_T
          refine ⟨?_, ?_⟩
          · have : (i + 1) * W₁ ≤ q * W₁ := Nat.mul_le_mul_right W₁ hi_q
            have : (i + 1) * W₁ = i * W₁ + W₁ := by ring
            omega
          · have : base + (i * W₁ + u) = base + (fi : ℕ) * W₁ + u := by dsimp only [fi]; omega
            rw [this]; exact hu_T.2
        · rintro ⟨hr_lt, hpr⟩
          let i := r / W₁
          let u := r % W₁
          have hi_q : i < q := Nat.div_lt_of_lt_mul (by rw [mul_comm, hqW1]; exact hr_lt)
          have hu_lt : u < W₁ := Nat.mod_lt r (by omega)
          let fi : Fin q := ⟨i, hi_q⟩
          have hu_T : u ∈ T fi := by
            rw [hT_mem]
            have hru : i * W₁ + u = r := by rw [mul_comm]; exact Nat.div_add_mod r W₁
            have hsum : base + (fi : ℕ) * W₁ + u = base + r := by dsimp only [fi]; omega
            exact ⟨hu_lt, hsum.symm ▸ hpr⟩
          have hu_U : u ∈ U fi := by dsimp only [U, T] at hu_T ⊢; rwa [(hall fi).2]
          have hu_dec := List.mem_toFinset.mp hu_U
          refine ⟨i, by rwa [hsubLists_len], u, ?_, (by rw [mul_comm]; exact (Nat.div_add_mod r W₁).symm)⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rwa [hsubLists_len])]
          dsimp only [subLists, zWords, fi]; rw [List.getElem_map]; exact hu_dec
      exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) (hpw1.imp le_of_lt) (hpw2.imp le_of_lt)
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
  · intro hlow
    dsimp only [w2BlockNeedsAks]; simp only [Bool.false_or, decide_eq_false_iff_not, not_not]
    have hsumEq : ∑ i : Fin q, (U i).card = ∑ i : Fin q, (T i).card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hTi : (T i).card ≤ R₃ := by rw [hT_card_eq i]; exact hlow i.val i.isLt
      have hwt : PrimeMTM.binWt (v i) ≤ R₃ := by
        have : (T i).card = PrimeMTM.binWt (v i) := Finset.card_image_of_injective _ Fin.val_injective
        omega
      have hex := syndromeDecode_exact_of_low_weight hIrr hdeg hR₂ hR₃ hW₁_le (v i) hwt (zWords i) (hz_spec i).1 (hz_spec i).2
      dsimp only [U, T]; rw [hex.1]
    rw [hcand_len, hsumEq, hsumT]

/-- **Main Correctness & Repair-Count Theorem for `tmDecodeCertifyInterval`**:
When `T` holds the exact `Φ`-syndrome of `Nat.Prime` on every unflagged `W₂`-block of `[X, X + L)`,
`F` is strictly increasing, and `piBnd` holds exact boundary prime counts `π((j + 1) W₂ - 1)`:
1. `decodeCertifyInterval` outputs `(primes.getLastD prev, gapEncodeFromPrev prev primes)` for
   `primes = (List.Ico X (min (X + L) (clipN + 1))).filter Nat.Prime`,
2. The number of `W₂`-blocks triggering AKS repair is at most
   `(flaggedW2Blocks X L W₂ F).card + (crowdedW2Blocks X L W₁ W₂ R₃).card`. -/
theorem tmDecodeCertifyInterval_correct
    {X L W₁ W₂ R₂ R₃ P clipN prev : ℕ} {T : List Bool} {F piBnd : List ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂)
    (hR₂ : 1 ≤ R₂) (hR₃ : 1 ≤ R₃) (hW₁_pos : 1 ≤ W₁) (hW₁_le : W₁ ≤ 2 ^ R₂ - 1)
    (hW₁_dvd_W₂ : W₁ ∣ W₂) (hW₂_pos : 1 ≤ W₂) (hW₂_dvd_X : W₂ ∣ X) (hW₂_dvd_L : W₂ ∣ L)
    (hT_len : T.length = (L / W₁) * (2 * R₂ * R₃))
    (hT_sound : ∀ k < L / W₂, X / W₂ + k ∉ F →
      ∀ i < W₂ / W₁, ∀ t < 2 * R₂ * R₃,
        T.getD ((k * (W₂ / W₁) + i) * (2 * R₂ * R₃) + t) false =
          syndromeBit W₁ R₂ P t (fun u => decide (X + (k * (W₂ / W₁) + i) * W₁ + u).Prime))
    (hF_pw : F.Pairwise (· < ·))
    (hPi_len : X / W₂ + L / W₂ ≤ piBnd.length)
    (hPi_exact : ∀ j < piBnd.length, piBnd.getD j 0 = PrimeMTM.primePi ((j + 1) * W₂ - 1)) :
    let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
    let primes := (List.range' X (min (X + L) (clipN + 1) - X)).filter Nat.Prime
    decodeCertifyInterval inp = gapEncodeFromPrev prev primes ∧
    aksRepairCount inp ≤ (flaggedW2Blocks X L W₂ F).card + (crowdedW2Blocks X L W₁ W₂ R₃).card := by
  intro inp primes
  let q := W₂ / W₁
  let j0 := X / W₂
  let numW2 := L / W₂
  let B₁ := 2 * R₂ * R₃
  have hqW1 : q * W₁ = W₂ := Nat.div_mul_cancel hW₁_dvd_W₂
  have hj0W2 : j0 * W₂ = X := Nat.div_mul_cancel hW₂_dvd_X
  have hnumW2 : numW2 * W₂ = L := Nat.div_mul_cancel hW₂_dvd_L
  have hq_pos : 0 < q := by
    have : 0 < q * W₁ := by rw [hqW1]; omega
    exact Nat.pos_of_mul_pos_right this
  have hB1_pos : 0 < B₁ := by dsimp only [B₁]; positivity
  have hLdiv : L / W₁ = numW2 * q := by
    have h1 : numW2 * q * W₁ = L := by rw [mul_assoc, hqW1, hnumW2]
    rw [← h1, Nat.mul_div_cancel _ (by omega)]
  have hT_cm := chunkLinear_length_of_mul (c := B₁) (r := L / W₁) hB1_pos T hT_len
  let subChunks := chunkLinear B₁ T
  let decodedSubs := decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)
  have hdec_len : decodedSubs.length = numW2 * q := by
    dsimp only [decodedSubs, decodeAllSubblocks]; rw [List.length_map, hT_cm.1, hLdiv]
  have hblk_cm := chunkLinear_length_of_mul (c := q) (r := numW2) hq_pos decodedSubs hdec_len
  let decodedBlocks := chunkLinear q decodedSubs
  let trueCounts := sliceBlockCounts ((j0, numW2), piBnd)
  let flags := flagRangeFromSorted ((j0, numW2), F)
  have hcnt_eq := sliceBlockCounts_spec hW₂_pos piBnd hPi_len hPi_exact
  have hflg_eq := flagRangeFromSorted_spec hF_pw (j0 := j0) (numW2 := numW2)
  have hcnt_len : trueCounts.length = numW2 := by dsimp only [trueCounts]; rw [hcnt_eq, List.length_map, List.length_range]
  have hflg_len : flags.length = numW2 := by dsimp only [flags]; rw [hflg_eq, List.length_map, List.length_range]
  let blks := decodedBlocks.zip (trueCounts.zip flags)
  have hblks_len : blks.length = numW2 := by
    dsimp only [blks]; rw [List.length_zip, List.length_zip, hblk_cm.1, hcnt_len, hflg_len]; simp
  -- Per-block properties for every `k < numW2`
  have hblk_prop : ∀ (k : ℕ) (hk : k < numW2),
      let blk := blks[k]'(by rw [hblks_len]; exact hk)
      let base := X + k * W₂
      certifyW2GetOffs ((W₁, W₂), (base, blk)) = aksOffsetsInBlock (base, W₂) ∧
      (w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2 = true →
        k ∈ flaggedW2Blocks X L W₂ F ∨ k ∈ crowdedW2Blocks X L W₁ W₂ R₃) := by
    intro k hk blk base
    have hblk_get : blk = (decodedBlocks[k]'(by rw [hblk_cm.1]; exact hk),
        (trueCounts[k]'(by rw [hcnt_len]; exact hk), flags[k]'(by rw [hflg_len]; exact hk))) := by
      dsimp only [blk, blks]
      rw [List.getElem_zip, List.getElem_zip]
    have hflg_k : flags[k]'(by rw [hflg_len]; exact hk) = decide (j0 + k ∈ F) := by
      dsimp only [flags]
      have h1 : (flagRangeFromSorted ((j0, numW2), F))[k]'(by rw [hflg_eq, List.length_map, List.length_range]; exact hk) =
          decide (j0 + k ∈ F) := by
        simp only [hflg_eq, List.getElem_map, List.getElem_range]
      exact h1
    have hcnt_k : trueCounts[k]'(by rw [hcnt_len]; exact hk) =
        ((Finset.Ico base (base + W₂)).filter Nat.Prime).card := by
      dsimp only [trueCounts]
      have h1 : (sliceBlockCounts ((j0, numW2), piBnd))[k]'(by rw [hcnt_eq, List.length_map, List.length_range]; exact hk) =
          ((Finset.Ico ((j0 + k) * W₂) ((j0 + k + 1) * W₂)).filter Nat.Prime).card := by
        dsimp only [j0, numW2]; simp only [hcnt_eq, List.getElem_map, List.getElem_range]
      rw [h1]
      have hb1 : (j0 + k) * W₂ = base := by dsimp only [base]; rw [Nat.add_mul, hj0W2]
      have hb2 : (j0 + k + 1) * W₂ = base + W₂ := by dsimp only [base]; rw [Nat.add_mul, Nat.add_mul, one_mul, hj0W2]
      rw [hb1, hb2]
    rw [hblk_get, hflg_k, hcnt_k]
    by_cases hfl : j0 + k ∈ F
    · simp only [hfl, decide_true]
      refine ⟨by unfold certifyW2GetOffs; simp, fun _ => Or.inl ?_⟩
      unfold flaggedW2Blocks; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hk, hfl⟩
    · simp only [hfl, decide_false]
      -- Construct `subBits` for block `k`
      let subBits : List (List Bool) := (subChunks.drop (k * q)).take q
      have hsb_len : subBits.length = q := by
        dsimp only [subBits]; rw [List.length_take, List.length_drop, hT_cm.1, hLdiv]
        have h1 : (k + 1) * q ≤ numW2 * q := Nat.mul_le_mul_right q hk
        have h2 : (k + 1) * q = k * q + q := by ring
        omega
      have hsb_each : ∀ b ∈ subBits, b.length = B₁ := fun b hb =>
        hT_cm.2.1 b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
      have hsb_map : decodedBlocks[k]'(by rw [hblk_cm.1]; exact hk) =
          subBits.map (fun b => syndromeDecode (((R₂, R₃), (W₁, P)), bitsToSyndromeWords R₂ b)) := by
        have hgd : decodedBlocks[k]'(by rw [hblk_cm.1]; exact hk) = decodedBlocks.getD k [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
        rw [hgd, hblk_cm.2.2 k hk]
        dsimp only [decodedSubs, decodeAllSubblocks, subBits, subChunks]
        rw [← List.map_drop, ← List.map_take]
      have hsb_sound : ∀ i (hi : i < q) t (ht : t < B₁),
          (subBits[i]'(by rw [hsb_len]; exact hi)).getD t false =
            syndromeBit W₁ R₂ P t (fun u => decide (base + i * W₁ + u).Prime) := by
        intro i hi t ht
        have hidx_lt : k * q + i < L / W₁ := by
          rw [hLdiv]
          have : (k + 1) * q ≤ numW2 * q := Nat.mul_le_mul_right q hk
          have : (k + 1) * q = k * q + q := by ring
          omega
        have hget1 : subBits[i]'(by rw [hsb_len]; exact hi) = subChunks.getD (k * q + i) [] := by
          dsimp only [subBits]
          rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hT_cm.1]; exact hidx_lt)]; rfl
        rw [hget1, hT_cm.2.2 (k * q + i) hidx_lt]
        have htake_t : ((T.drop ((k * q + i) * B₁)).take B₁).getD t false = T.getD ((k * q + i) * B₁ + t) false := by
          have hpos : (k * q + i) * B₁ + t < T.length := by
            rw [hT_len]
            have : (k * q + i + 1) * B₁ ≤ (L / W₁) * B₁ := Nat.mul_le_mul_right B₁ hidx_lt
            have : (k * q + i + 1) * B₁ = (k * q + i) * B₁ + B₁ := by ring
            dsimp only [B₁] at *; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ht,
              List.getElem?_drop]
        rw [htake_t, hT_sound k hk hfl i hi t ht]
        congr 1; ext u; dsimp only [base]
        have : X + (k * q + i) * W₁ + u = X + k * W₂ + i * W₁ + u := by
          rw [Nat.add_mul, mul_assoc k q W₁, hqW1]; omega
        rw [this]
      have hcert := certifyW2GetOffs_exact_and_trigger hIrr hdeg hR₂ hR₃ hW₁_pos hW₁_le hW₁_dvd_W₂
        subBits hsb_len hsb_each hsb_sound
      rw [← hsb_map] at hcert
      refine ⟨hcert.1, fun htrig => Or.inr ?_⟩
      unfold crowdedW2Blocks; simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hk, ?_⟩
      by_contra hnot
      push Not at hnot
      have hlow : ∀ i < q, ((Finset.Ico (base + i * W₁) (base + (i + 1) * W₁)).filter Nat.Prime).card ≤ R₃ := by
        intro i hi
        have h1 := hnot i hi
        have heq1 : X + (k * q + i) * W₁ = base + i * W₁ := by
          dsimp only [base]; rw [Nat.add_mul, mul_assoc, hqW1]; omega
        have heq2 : X + (k * q + i + 1) * W₁ = base + (i + 1) * W₁ := by
          dsimp only [base]; rw [Nat.add_mul, Nat.add_mul, one_mul, mul_assoc, hqW1]; ring
        rwa [heq1, heq2] at h1
      have hfalse := hcert.2 hlow
      rw [hfalse] at htrig; cases htrig
  -- Part 1: Induction over prefixes of `blks` to prove exact output of `listScanRev w2StepFn`
  have hScanEq : ∀ (m : ℕ) (hm : m ≤ numW2) (pr : ℕ),
      let rest := blks.drop m
      let res := listScanRev w2StepFn (((W₁, W₂), clipN), (X + m * W₂, pr)) rest
      let remPrimes := (List.range' (X + m * W₂) (min (X + L) (clipN + 1) - (X + m * W₂))).filter Nat.Prime
      (res.1.2.2, res.2.reverse) = gapEncodeFromPrev pr remPrimes := by
    intro m hm
    -- Downward induction on `numW2 - m`
    have hdown : ∀ (d m : ℕ), m + d = numW2 → ∀ pr : ℕ,
        let rest := blks.drop m
        let res := listScanRev w2StepFn (((W₁, W₂), clipN), (X + m * W₂, pr)) rest
        let remPrimes := (List.range' (X + m * W₂) (min (X + L) (clipN + 1) - (X + m * W₂))).filter Nat.Prime
        (res.1.2.2, res.2.reverse) = gapEncodeFromPrev pr remPrimes := by
      intro d; induction d with
      | zero =>
        intro m hm' pr
        have hm_eq : m = numW2 := by omega
        subst hm_eq
        have hdrop : blks.drop numW2 = [] := List.drop_eq_nil_iff.mpr (by rw [hblks_len])
        have hzero : min (X + L) (clipN + 1) - (X + numW2 * W₂) = 0 := by rw [hnumW2]; omega
        simp [hdrop, hzero, listScanRev, gapEncodeFromPrev]
      | succ d ih =>
        intro m hm' pr
        have hm_lt : m < numW2 := by omega
        have hdrop : blks.drop m = (blks[m]'(by rw [hblks_len]; exact hm_lt)) :: blks.drop (m + 1) :=
          List.drop_eq_getElem_cons (by rw [hblks_len]; exact hm_lt)
        have hbp := (hblk_prop m hm_lt).1
        have hbase_next : X + m * W₂ + W₂ = X + (m + 1) * W₂ := by
          rw [Nat.add_mul, one_mul]; omega
        -- Local prime list for block `m`
        let base := X + m * W₂
        let blkPrimes := (List.range' base (min (base + W₂) (clipN + 1) - base)).filter Nat.Prime
        let tailPrimes := (List.range' (base + W₂) (min (X + L) (clipN + 1) - (base + W₂))).filter Nat.Prime
        have hIco_split : (List.range' base (min (X + L) (clipN + 1) - base)).filter Nat.Prime = blkPrimes ++ tailPrimes := by
          rw [← List.filter_append]
          congr 1
          by_cases h1 : base + W₂ ≤ min (X + L) (clipN + 1)
          · have hm1 : min (base + W₂) (clipN + 1) - base = W₂ := by omega
            have hadd : min (X + L) (clipN + 1) - base = W₂ + (min (X + L) (clipN + 1) - (base + W₂)) := by omega
            rw [hm1, hadd, ← List.range'_append, one_mul]
          · have h3 : base + W₂ ≤ X + L := by
              have : (m + 1) * W₂ ≤ numW2 * W₂ := Nat.mul_le_mul_right W₂ hm_lt
              have : (m + 1) * W₂ = m * W₂ + W₂ := by ring
              dsimp only [base]; omega
            have hm1 : min (base + W₂) (clipN + 1) - base = min (X + L) (clipN + 1) - base := by omega
            have hzero : min (X + L) (clipN + 1) - (base + W₂) = 0 := by omega
            rw [hm1, hzero, List.range'_zero, List.append_nil]
        -- Connect `clipLocalOffsets` + `encodeLocalOffsets` to `blkPrimes`
        have hclipped_map : (clipLocalOffsets (((base, W₂), clipN), aksOffsetsInBlock (base, W₂))).map (base + ·) =
            blkPrimes := by
          rw [clipLocalOffsets_spec base W₂ clipN (aksOffsetsInBlock (base, W₂))
                (fun r hr => (mem_aksOffsetsInBlock.mp hr).1)]
          -- Show `((aksOffsetsInBlock (base, W₂)).map (base + ·)).filter (· ≤ clipN) = blkPrimes`
          have hpw1 : (((aksOffsetsInBlock (base, W₂)).map (base + ·)).filter (fun p => decide (p ≤ clipN))).Pairwise (· < ·) := by
            apply List.Pairwise.filter
            rw [List.pairwise_map]
            exact (List.pairwise_lt_range.filter _).imp (fun {a b} hab => by omega)
          have hpw2 : blkPrimes.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range'
          have hperm : (((aksOffsetsInBlock (base, W₂)).map (base + ·)).filter (fun p => decide (p ≤ clipN))).Perm blkPrimes := by
            rw [List.perm_ext_iff_of_nodup (hpw1.imp ne_of_lt) (hpw2.imp ne_of_lt)]
            intro p
            simp only [blkPrimes, List.mem_filter, List.mem_map, mem_aksOffsetsInBlock, decide_eq_true_eq, List.mem_range']
            constructor
            · rintro ⟨⟨r, ⟨hr, hp⟩, rfl⟩, hle⟩
              refine ⟨⟨r, by omega, by omega⟩, hp⟩
            · rintro ⟨⟨r, hr, rfl⟩, hp⟩
              rw [one_mul] at hp
              refine ⟨⟨r, ⟨by omega, hp⟩, by omega⟩, by omega⟩
          exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) (hpw1.imp le_of_lt) (hpw2.imp le_of_lt)
        have henc := encodeLocalOffsets_eq base pr (clipLocalOffsets (((base, W₂), clipN), aksOffsetsInBlock (base, W₂)))
        rw [hclipped_map] at henc
        have hrec := ih (m + 1) (by omega) (gapEncodeFromPrev pr blkPrimes).1
        dsimp only at hrec ⊢
        rw [hdrop]
        simp only [listScanRev, w2StepFn, hbp]
        change ((listScanRev w2StepFn (((W₁, W₂), clipN), (base + W₂, (encodeLocalOffsets ((base, pr),
            clipLocalOffsets (((base, W₂), clipN), aksOffsetsInBlock (base, W₂)))).1)) (blks.drop (m + 1))).1.2.2,
          ((listScanRev w2StepFn (((W₁, W₂), clipN), (base + W₂, (encodeLocalOffsets ((base, pr),
            clipLocalOffsets (((base, W₂), clipN), aksOffsetsInBlock (base, W₂)))).1)) (blks.drop (m + 1))).2 ++
            (encodeLocalOffsets ((base, pr),
              clipLocalOffsets (((base, W₂), clipN), aksOffsetsInBlock (base, W₂)))).2.reverse).reverse) = _
        rw [henc, hbase_next, List.reverse_append, List.reverse_reverse, hIco_split, gapEncodeFromPrev_append]
        dsimp only [tailPrimes, base]
        rw [hbase_next]
        have hrec1 := congrArg Prod.fst hrec
        have hrec2 := congrArg Prod.snd hrec
        dsimp only at hrec1 hrec2
        rw [hrec1, hrec2]
    exact hdown (numW2 - m) m (by omega)
  have hpart1 := hScanEq 0 (Nat.zero_le _) prev
  dsimp only at hpart1
  simp only [zero_mul, add_zero, List.drop_zero] at hpart1
  refine ⟨?_, ?_⟩
  · unfold decodeCertifyInterval prepBlockRecords; dsimp only; exact hpart1
  · -- Part 2: Repair count bound
    unfold aksRepairCount prepBlockRecords; dsimp only
    change (blks.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length ≤ _
    have hfilt_eq : (blks.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length =
        ((Finset.range numW2).filter (fun k =>
          if hk : k < numW2 then w2BlockNeedsAks W₁ (blks[k]'(by rw [hblks_len]; exact hk)).1
            (blks[k]'(by rw [hblks_len]; exact hk)).2.1 (blks[k]'(by rw [hblks_len]; exact hk)).2.2 = true
          else False)).card := by
      have hgen : ∀ (xs : List (List (List ℕ) × (ℕ × Bool))) (p : List (List ℕ) × (ℕ × Bool) → Bool),
          (xs.filter p).length = ((Finset.range xs.length).filter (fun k =>
            if hk : k < xs.length then p (xs[k]'hk) = true else False)).card := by
        intro xs p; induction xs with
        | nil => simp
        | cons x rest ih =>
          simp only [List.filter_cons, List.length_cons]
          have hrange : Finset.range (rest.length + 1) = insert 0 ((Finset.range rest.length).image Nat.succ) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
            cases k with
            | zero => simp
            | succ k => simp
          rw [hrange, Finset.filter_insert]
          have h0_notin : (0 : ℕ) ∉ (Finset.range rest.length).image Nat.succ := by simp
          have himg : (((Finset.range rest.length).image Nat.succ).filter (fun k =>
              if hk : k < rest.length + 1 then p ((x :: rest)[k]'hk) = true else False)).card =
              ((Finset.range rest.length).filter (fun k =>
              if hk : k < rest.length then p (rest[k]'hk) = true else False)).card := by
            rw [Finset.filter_image]
            rw [Finset.card_image_of_injective _ Nat.succ_injective]
            congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨hk, hp⟩; refine ⟨hk, ?_⟩; simp only [Nat.succ_lt_succ_iff, hk, ↓reduceDIte] at hp ⊢; exact hp
            · rintro ⟨hk, hp⟩; refine ⟨hk, ?_⟩; simp only [Nat.succ_lt_succ_iff, hk, ↓reduceDIte] at hp ⊢; exact hp
          cases hx : p x with
          | true =>
            simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, hx, ↓reduceIte, List.length_cons]
            rw [Finset.card_insert_of_notMem (fun h => h0_notin (Finset.mem_filter.mp h).1), himg, ih]
          | false =>
            simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, hx, Bool.false_eq_true, ↓reduceIte, himg, ih]
      have h1 := hgen blks (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)
      rw [h1]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, hblks_len]
    rw [hfilt_eq]
    have hsub : ((Finset.range numW2).filter (fun k =>
        if hk : k < numW2 then w2BlockNeedsAks W₁ (blks[k]'(by rw [hblks_len]; exact hk)).1
          (blks[k]'(by rw [hblks_len]; exact hk)).2.1 (blks[k]'(by rw [hblks_len]; exact hk)).2.2 = true
        else False)) ⊆ flaggedW2Blocks X L W₂ F ∪ crowdedW2Blocks X L W₁ W₂ R₃ := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hk ⊢
      rcases hk with ⟨hk_lt, htrig⟩
      simp only [hk_lt, ↓reduceDIte] at htrig
      exact (hblk_prop k hk_lt).2 htrig
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-! ## Section 6: Flat Time & Space Bounds for `tmDecodeCertifyInterval` -/

private lemma br2_decodeInp_lens
    {X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ} {T : List Bool} {F piBnd : List ℕ}
    (hWloc : 1 ≤ Wloc) (hWW : Wloc ≤ W)
    (hPl : (natEnc P).length ≤ R₂ + 1) (hW1Wloc : (natEnc W₁).length ≤ Wloc)
    (hW2Wloc : (natEnc W₂).length ≤ Wloc) (hR23W : R₂ + R₃ + 1 ≤ W)
    (hXLW : (natEnc (X + L)).length + 1 ≤ W) (hClipW : (natEnc clipN).length ≤ W)
    (hPrevW : (natEnc prev).length ≤ W)
    (hPiElemW : ∀ x ∈ piBnd, (natEnc x).length ≤ W)
    (hFElemW : ∀ x ∈ F, (natEnc x).length ≤ W)
    (hTlen : T.length = (L / W₁) * (2 * R₂ * R₃)) :
    let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
    let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
      (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
    (TapeSubroutines.nat4Enc inp.1.1).length ≤ 25 * W ∧
    (TapeSubroutines.nat4Enc inp.1.2).length ≤ 25 * W ∧
    (decodeCfgEnc inp.1).length ≤ 80 * W ∧
    (listBitEnc boolBitEnc T).length ≤ 8 * Kbase ∧
    (listBitEnc natEnc F).length ≤ 4 * Kbase ∧
    (listBitEnc natEnc piBnd).length ≤ 4 * Kbase ∧
    (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc natEnc) (T, F)).length ≤ 22 * Kbase ∧
    (pairBitEnc (listBitEnc natEnc) natEnc (piBnd, prev)).length ≤ 12 * Kbase ∧
    (pairBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc natEnc)) (pairBitEnc (listBitEnc natEnc) natEnc) inp.2).length ≤ 64 * Kbase ∧
    (decodeIntervalInputEnc inp).length ≤ 240 * Kbase := by
  intro inp Kbase
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hLW : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) (by omega)
  have hW1W : (natEnc W₁).length ≤ W := le_trans hW1Wloc hWW
  have hW2W : (natEnc W₂).length ≤ W := le_trans hW2Wloc hWW
  have hR2W : (natEnc R₂).length ≤ W := le_trans (natEnc_length_le_self R₂) (by omega)
  have hR3W : (natEnc R₃).length ≤ W := le_trans (natEnc_length_le_self R₃) (by omega)
  have hPW : (natEnc P).length ≤ W := le_trans hPl (by omega)
  have hXLL : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hR23L : (nat2Enc (R₂, R₃)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hPCL : (nat2Enc (P, clipN)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hC1L : (TapeSubroutines.nat4Enc inp.1.1).length ≤ 25 * W := by
    rw [pairBitEnc_length]; dsimp only [inp]; clear * - hXLL hW12L hW; omega
  have hC2L : (TapeSubroutines.nat4Enc inp.1.2).length ≤ 25 * W := by
    rw [pairBitEnc_length]; dsimp only [inp]; clear * - hR23L hPCL hW; omega
  have hCfgL : (decodeCfgEnc inp.1).length ≤ 80 * W := by
    rw [pairBitEnc_length]; clear * - hC1L hC2L hW; omega
  have hS_K : (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1)) ≤ Kbase := by
    have h1 := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_right ((R₂ + 1) * (R₃ + 1)) ((R₃ + 1) * Wloc))
    dsimp only [Kbase]; omega
  have hPiF_K : (piBnd.length + F.length + 1) * W ≤ Kbase := by dsimp only [Kbase]; omega
  have hB1_le : 2 * R₂ * R₃ ≤ 2 * ((R₂ + 1) * (R₃ + 1)) := by
    have : 2 * ((R₂ + 1) * (R₃ + 1)) = 2 * R₂ * R₃ + 2 * R₂ + 2 * R₃ + 2 := by ring
    omega
  have hTL : (listBitEnc boolBitEnc T).length ≤ 8 * Kbase := by
    rw [br2_listBitEnc_bool_len, hTlen]
    have h1 : 4 * ((L / W₁) * (2 * R₂ * R₃)) ≤ 8 * ((L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1))) := by
      calc _ ≤ 4 * ((L / W₁ + 1) * (2 * ((R₂ + 1) * (R₃ + 1)))) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.le_succ _) hB1_le)
        _ = 8 * ((L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1))) := by ring
    exact le_trans h1 (Nat.mul_le_mul_left 8 hS_K)
  have hFL : (listBitEnc natEnc F).length ≤ 4 * Kbase := by
    have h1 := br2_listBitEnc_nat_le F W hFElemW
    have h2 : F.length * (2 * W + 2) ≤ 4 * ((piBnd.length + F.length + 1) * W) := by
      calc _ ≤ (piBnd.length + F.length + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * ((piBnd.length + F.length + 1) * W) := by ring
    exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left 4 hPiF_K))
  have hPiL : (listBitEnc natEnc piBnd).length ≤ 4 * Kbase := by
    have h1 := br2_listBitEnc_nat_le piBnd W hPiElemW
    have h2 : piBnd.length * (2 * W + 2) ≤ 4 * ((piBnd.length + F.length + 1) * W) := by
      calc _ ≤ (piBnd.length + F.length + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * ((piBnd.length + F.length + 1) * W) := by ring
    exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left 4 hPiF_K))
  have hTFL : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc natEnc) (T, F)).length ≤ 22 * Kbase := by
    rw [pairBitEnc_length]; dsimp only; clear * - hTL hFL h1_K; omega
  have hPPL : (pairBitEnc (listBitEnc natEnc) natEnc (piBnd, prev)).length ≤ 12 * Kbase := by
    rw [pairBitEnc_length]; dsimp only; clear * - hPiL hPrevW hW_K h1_K; omega
  have hDatL : (pairBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc natEnc)) (pairBitEnc (listBitEnc natEnc) natEnc) inp.2).length ≤ 64 * Kbase := by
    rw [pairBitEnc_length]; dsimp only [inp]; clear * - hTFL hPPL h1_K; omega
  have hInL : (decodeIntervalInputEnc inp).length ≤ 240 * Kbase := by
    rw [pairBitEnc_length]; clear * - hCfgL hDatL hW_K h1_K; omega
  exact ⟨hC1L, hC2L, hCfgL, hTL, hFL, hPiL, hTFL, hPPL, hDatL, hInL⟩

private lemma br2_decodedSubs_len_le
    {L W₁ R₂ R₃ P Wloc : ℕ} {T : List Bool}
    (hR₂ : 1 ≤ R₂) (hR₃ : 1 ≤ R₃) (hWloc : 1 ≤ Wloc)
    (hW1Wloc : (natEnc W₁).length ≤ Wloc)
    (hTlen : T.length = (L / W₁) * (2 * R₂ * R₃)) :
    (listBitEnc (listBitEnc natEnc) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T))).length ≤
      10 * ((L / W₁ + 1) * ((R₃ + 1) * Wloc)) := by
  have hB1_pos : 0 < 2 * R₂ * R₃ := by positivity
  have hT_cm := chunkLinear_length_of_mul (c := 2 * R₂ * R₃) (r := L / W₁) hB1_pos T hTlen
  have hdec_len : (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)).length = L / W₁ := by
    dsimp only [decodeAllSubblocks]; rw [List.length_map, hT_cm.1]
  have hgen : ∀ ss : List (List ℕ), (∀ us ∈ ss, us.length ≤ R₃ ∧ ∀ u ∈ us, u < W₁) →
      (listBitEnc (listBitEnc natEnc) ss).length ≤ ss.length * (10 * ((R₃ + 1) * Wloc)) := by
    intro ss; induction ss with
    | nil => intro _; simp [listBitEnc]
    | cons us rest ih =>
      intro hall
      have hus := hall us (List.mem_cons_self ..)
      have hrec := ih (fun v hv => hall v (List.mem_cons_of_mem us hv))
      have husL : (listBitEnc natEnc us).length ≤ 4 * ((R₃ + 1) * Wloc) := by
        have h1 := br2_listBitEnc_nat_le us Wloc (fun u hu => le_trans (natEnc_length_mono (le_of_lt (hus.2 u hu))) hW1Wloc)
        calc _ ≤ R₃ * (2 * Wloc + 2) := le_trans h1 (Nat.mul_le_mul_right _ hus.1)
          _ ≤ (R₃ + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
          _ = 4 * ((R₃ + 1) * Wloc) := by ring
      rw [br2_listBitEnc_cons_len, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 : 1 ≤ (R₃ + 1) * Wloc := Nat.mul_pos (Nat.succ_pos _) hWloc
      clear * - husL hrec h1; omega
  have h1 := hgen (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)) (fun us hus => by
    dsimp only [decodeAllSubblocks] at hus; rcases List.mem_map.mp hus with ⟨_, _, rfl⟩
    exact ⟨syndromeDecode_length_le _, syndromeDecode_lt_W1 _⟩)
  rw [hdec_len] at h1
  have h2 : (L / W₁) * (10 * ((R₃ + 1) * Wloc)) ≤ 10 * ((L / W₁ + 1) * ((R₃ + 1) * Wloc)) := by
    have : (L / W₁) * (10 * ((R₃ + 1) * Wloc)) = 10 * ((L / W₁) * ((R₃ + 1) * Wloc)) := by ring
    rw [this]; exact Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ (Nat.le_succ _))
  exact le_trans h1 h2

private lemma tmPrepSubs_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ) (T : List Bool) (F piBnd : List ℕ),
      1 ≤ R₂ → 1 ≤ R₃ → 1 ≤ Wloc → Wloc ≤ W →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ R₂ + 1 →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      R₂ + R₃ + 1 ≤ W → (natEnc (X + L)).length + 1 ≤ W →
      (natEnc clipN).length ≤ W → (natEnc prev).length ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) → (∀ x ∈ F, (natEnc x).length ≤ W) →
      T.length = (L / W₁) * (2 * R₂ * R₃) →
      let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
      let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
        (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
      (tmPrepSubs M).timeOf inp ≤ C * ((L / W₁ + 1) * (R₂ + R₃ + 1) ^ 7 + Kbase + mulTimeBound M (2 * W)) ∧
      (tmPrepSubs M).spaceOf inp ≤ C * (Kbase + mulSpace M (2 * W)) := by
  obtain ⟨Cdec, hCdec⟩ := tmDecodeAllSubblocks_bounds M
  let C0 := Cdec + 10 ^ 6
  refine ⟨100 * C0, fun X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
      hR₂ hR₃ hWloc hWW hPl hW1R2 hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen => ?_⟩
  intro inp Kbase
  let KT := (L / W₁ + 1) * (R₂ + R₃ + 1) ^ 7 + Kbase + mulTimeBound M (2 * W)
  let KS := Kbase + mulSpace M (2 * W)
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hK_KT : Kbase ≤ KT := by dsimp only [KT]; omega
  have hK_KS : Kbase ≤ KS := by dsimp only [KS]; omega
  have hS_K : (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1)) ≤ Kbase := by
    have := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_right ((R₂ + 1) * (R₃ + 1)) ((R₃ + 1) * Wloc))
    dsimp only [Kbase]; omega
  have hR3Wloc_K : (L / W₁ + 1) * ((R₃ + 1) * Wloc) ≤ Kbase := by
    have := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_left ((R₃ + 1) * Wloc) ((R₂ + 1) * (R₃ + 1)))
    dsimp only [Kbase]; omega
  have hLens := br2_decodeInp_lens hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen
  dsimp only at hLens
  rcases hLens with ⟨hC1L, hC2L, hCfgL, hTL, hFL, _, hTFL, hPPL, hDatL, hInL⟩
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hLW : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) (by omega)
  have hW1W : (natEnc W₁).length ≤ W := le_trans hW1Wloc hWW
  have hW2W : (natEnc W₂).length ≤ W := le_trans hW2Wloc hWW
  have hR2W : (natEnc R₂).length ≤ W := le_trans (natEnc_length_le_self R₂) (by omega)
  have hR3W : (natEnc R₃).length ≤ W := le_trans (natEnc_length_le_self R₃) (by omega)
  have hPW : (natEnc P).length ≤ W := le_trans hPl (by omega)
  have hXLL : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hR23L : (nat2Enc (R₂, R₃)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hPCL : (nat2Enc (P, clipN)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hDecSubsL : (listBitEnc (listBitEnc natEnc) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T))).length ≤ 10 * Kbase :=
    le_trans (br2_decodedSubs_len_le hR₂ hR₃ hWloc hW1Wloc hTlen) (Nat.mul_le_mul_left 10 hR3Wloc_K)
  have ⟨hCfg_t, hCfg_s⟩ := br2_fst_ts decodeCfgEnc _ inp hCfgL hDatL
  have ⟨hDat_t, hDat_s⟩ := br2_snd_ts decodeCfgEnc _ inp hCfgL hDatL
  have ⟨hC1_t, hC1_s⟩ := br2_comp_ts _ (TM2Spec.fst TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc) inp hCfg_t hCfg_s
    (br2_fst_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).1
    (br2_fst_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).2 hInL hCfgL hC1L
  have ⟨hC2_t, hC2_s⟩ := br2_comp_ts _ (TM2Spec.snd TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc) inp hCfg_t hCfg_s
    (br2_snd_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).1
    (br2_snd_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).2 hInL hCfgL hC2L
  have ⟨hW12_t, hW12_s⟩ := br2_comp_ts _ (TM2Spec.snd nat2Enc nat2Enc) inp hC1_t hC1_s
    (br2_snd_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).1 (br2_snd_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).2 hInL hC1L hW12L
  have ⟨hW1_t0, hW1_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) inp hW12_t hW12_s
    (br2_fst_ts natEnc natEnc (W₁, W₂) hW1W hW2W).1 (br2_fst_ts natEnc natEnc (W₁, W₂) hW1W hW2W).2 hInL hW12L hW1W
  have ⟨hR23_t0, hR23_s0⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc nat2Enc) inp hC2_t hC2_s
    (br2_fst_ts nat2Enc nat2Enc inp.1.2 hR23L hPCL).1 (br2_fst_ts nat2Enc nat2Enc inp.1.2 hR23L hPCL).2 hInL hC2L hR23L
  have ⟨hPC_t, hPC_s⟩ := br2_comp_ts _ (TM2Spec.snd nat2Enc nat2Enc) inp hC2_t hC2_s
    (br2_snd_ts nat2Enc nat2Enc inp.1.2 hR23L hPCL).1 (br2_snd_ts nat2Enc nat2Enc inp.1.2 hR23L hPCL).2 hInL hC2L hPCL
  have ⟨hP_t0, hP_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) inp hPC_t hPC_s
    (br2_fst_ts natEnc natEnc (P, clipN) hPW hClipW).1 (br2_fst_ts natEnc natEnc (P, clipN) hPW hClipW).2 hInL hPCL hPW
  have ⟨hTF_t, hTF_s⟩ := br2_comp_ts _ (TM2Spec.fst _ _) inp hDat_t hDat_s
    (br2_fst_ts _ _ inp.2 hTFL hPPL).1 (br2_fst_ts _ _ inp.2 hTFL hPPL).2 hInL hDatL hTFL
  have ⟨hT_t0, hT_s0⟩ := br2_comp_ts _ (TM2Spec.fst (listBitEnc boolBitEnc) (listBitEnc natEnc)) inp hTF_t hTF_s
    (br2_fst_ts (listBitEnc boolBitEnc) (listBitEnc natEnc) (T, F) hTL hFL).1
    (br2_fst_ts (listBitEnc boolBitEnc) (listBitEnc natEnc) (T, F) hTL hFL).2 hInL hTFL hTL
  have hW1_t := le_trans hW1_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hW1_s := le_trans hW1_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have hR23_t := le_trans hR23_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hR23_s := le_trans hR23_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have hP_t := le_trans hP_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hP_s := le_trans hP_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have hT_t := le_trans hT_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hT_s := le_trans hT_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have ⟨hW1P_t, hW1P_s, hW1P_o⟩ := br2_pair_ts _ _ inp hW1_t hW1_s hP_t hP_s hInL hW1W hPW
  have ⟨hPar_t, hPar_s, hPar_o⟩ := br2_pair_ts _ _ inp hR23_t hR23_s hW1P_t hW1P_s hInL hR23L hW1P_o
  have ⟨hDIn_t, hDIn_s, hDIn_o⟩ := br2_pair_ts _ _ inp hPar_t hPar_s hT_t hT_s hInL hPar_o hTL
  have hdec := hCdec R₂ R₃ W₁ P (L / W₁) T hR₂ hR₃ hPl hW1R2 hTlen
  have hCdec_le : Cdec ≤ C0 := by dsimp only [C0]; omega
  have hMT_mono : mulTimeBound M (2 * (R₂ + R₃ + 1)) ≤ mulTimeBound M (2 * W) := mulTimeBound_mono M (by omega)
  have hMS_mono : mulSpace M (2 * (R₂ + R₃ + 1)) ≤ mulSpace M (2 * W) := Nat.mul_le_mul_right _ hMT_mono
  have hdec_t : (tmDecodeAllSubblocks M).timeOf (((R₂, R₃), (W₁, P)), T) ≤ C0 * KT :=
    le_trans hdec.1 (Nat.mul_le_mul hCdec_le (by dsimp only [KT]; clear * - hMT_mono; omega))
  have hdec_s : (tmDecodeAllSubblocks M).spaceOf (((R₂, R₃), (W₁, P)), T) ≤ C0 * KS :=
    le_trans hdec.2 (Nat.mul_le_mul hCdec_le (by dsimp only [KS]; clear * - hS_K hMS_mono; omega))
  have ⟨hAll_t, hAll_s⟩ := br2_comp_ts _ (tmDecodeAllSubblocks M) inp hDIn_t hDIn_s hdec_t hdec_s hInL hDIn_o hDecSubsL
  have hKT_C6 : 10 ^ 6 * KT ≤ C0 * KT := Nat.mul_le_mul_right KT (by dsimp only [C0]; omega)
  have hKS_C6 : 10 ^ 6 * KS ≤ C0 * KS := Nat.mul_le_mul_right KS (by dsimp only [C0]; omega)
  have hmT : 100 * C0 * KT = 100 * (C0 * KT) := by ring
  have hmS : 100 * C0 * KS = 100 * (C0 * KS) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmPrepSubs; dsimp only [tmSpecCongr]; rw [hmT]; exact le_trans hAll_t (by clear * - hW_K h1_K hK_KT hKT_C6; omega)
  · unfold tmPrepSubs; dsimp only [tmSpecCongr]; rw [hmS]; exact le_trans hAll_s (by clear * - hW_K h1_K hK_KS hKS_C6; omega)

attribute [irreducible] tmPrepSubs

private lemma tmPrepBlks_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ) (T : List Bool) (F piBnd : List ℕ),
      1 ≤ R₂ → 1 ≤ R₃ → 1 ≤ Wloc → Wloc ≤ W →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ R₂ + 1 →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      R₂ + R₃ + 1 ≤ W → (natEnc (X + L)).length + 1 ≤ W →
      (natEnc clipN).length ≤ W → (natEnc prev).length ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) → (∀ x ∈ F, (natEnc x).length ≤ W) →
      T.length = (L / W₁) * (2 * R₂ * R₃) →
      let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
      let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
        (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
      (tmPrepBlks M).timeOf inp ≤ C * ((L / W₁ + 1) * (R₂ + R₃ + 1) ^ 7 + Kbase + mulTimeBound M (2 * W)) ∧
      (tmPrepBlks M).spaceOf inp ≤ C * (Kbase + mulSpace M (2 * W)) := by
  obtain ⟨Csub, hCsub⟩ := tmPrepSubs_bounds M
  let C0 := Csub + 10 ^ 10
  refine ⟨100 * C0, fun X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
      hR₂ hR₃ hWloc hWW hPl hW1R2 hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen => ?_⟩
  intro inp Kbase
  let KT := (L / W₁ + 1) * (R₂ + R₃ + 1) ^ 7 + Kbase + mulTimeBound M (2 * W)
  let KS := Kbase + mulSpace M (2 * W)
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hW2_K : W ^ 2 ≤ Kbase := by dsimp only [Kbase]; omega
  have hK_KT : Kbase ≤ KT := by dsimp only [KT]; omega
  have hK_KS : Kbase ≤ KS := by dsimp only [KS]; omega
  have hS1 : 1 ≤ (R₂ + 1) * (R₃ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hS_K : (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1)) ≤ Kbase := by
    have := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_right ((R₂ + 1) * (R₃ + 1)) ((R₃ + 1) * Wloc))
    dsimp only [Kbase]; omega
  have hR3Wloc_K : (L / W₁ + 1) * ((R₃ + 1) * Wloc) ≤ Kbase := by
    have := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_left ((R₃ + 1) * Wloc) ((R₂ + 1) * (R₃ + 1)))
    dsimp only [Kbase]; omega
  have hLens := br2_decodeInp_lens hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen
  dsimp only at hLens
  rcases hLens with ⟨hC1L, hC2L, hCfgL, _, _, _, _, _, hDatL, hInL⟩
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hLW : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) (by omega)
  have hW1W : (natEnc W₁).length ≤ W := le_trans hW1Wloc hWW
  have hW2W : (natEnc W₂).length ≤ W := le_trans hW2Wloc hWW
  have hXLL : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hqW : (natEnc (W₂ / W₁)).length ≤ W := le_trans (natEnc_length_div_le W₂ W₁) hW2W
  let decodedSubs := decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)
  have hB1_pos : 0 < 2 * R₂ * R₃ := by positivity
  have hdec_len : decodedSubs.length = L / W₁ := by
    dsimp only [decodedSubs, decodeAllSubblocks]
    rw [List.length_map, (chunkLinear_length_of_mul (c := 2 * R₂ * R₃) (r := L / W₁) hB1_pos T hTlen).1]
  have hDecSubsL : (listBitEnc (listBitEnc natEnc) decodedSubs).length ≤ 10 * Kbase :=
    le_trans (br2_decodedSubs_len_le hR₂ hR₃ hWloc hW1Wloc hTlen) (Nat.mul_le_mul_left 10 hR3Wloc_K)
  have hlen_K : decodedSubs.length ≤ Kbase := by
    rw [hdec_len]; have : L / W₁ ≤ (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1)) := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hS1); omega
  have hBlksL : (listBitEnc (listBitEnc (listBitEnc natEnc)) (chunkLinear (W₂ / W₁) decodedSubs)).length ≤ 40 * Kbase := by
    have h1 := listBitEnc_chunkLinear_length_le (listBitEnc natEnc) (W₂ / W₁) decodedSubs
    clear * - h1 hDecSubsL hlen_K; omega
  have ⟨hCfg_t, hCfg_s⟩ := br2_fst_ts decodeCfgEnc _ inp hCfgL hDatL
  have ⟨hC1_t, hC1_s⟩ := br2_comp_ts _ (TM2Spec.fst TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc) inp hCfg_t hCfg_s
    (br2_fst_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).1
    (br2_fst_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).2 hInL hCfgL hC1L
  have ⟨hW12_t, hW12_s⟩ := br2_comp_ts _ (TM2Spec.snd nat2Enc nat2Enc) inp hC1_t hC1_s
    (br2_snd_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).1 (br2_snd_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).2 hInL hC1L hW12L
  have ⟨hW1_t0, hW1_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) inp hW12_t hW12_s
    (br2_fst_ts natEnc natEnc (W₁, W₂) hW1W hW2W).1 (br2_fst_ts natEnc natEnc (W₁, W₂) hW1W hW2W).2 hInL hW12L hW1W
  have ⟨hW2_t0, hW2_s0⟩ := br2_comp_ts _ (TM2Spec.snd natEnc natEnc) inp hW12_t hW12_s
    (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).1 (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).2 hInL hW12L hW2W
  have hW1_t := le_trans hW1_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hW1_s := le_trans hW1_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have hW2_t := le_trans hW2_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hW2_s := le_trans hW2_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have ⟨hQp_t, hQp_s, hQp_o⟩ := br2_pair_ts _ _ inp hW2_t hW2_s hW1_t hW1_s hInL hW2W hW1W
  have hdiv_t : tmNatDiv.timeOf (W₂, W₁) ≤ 3 * 10 ^ 9 * W ^ 2 := by
    have h0 := tmNatDiv_timeOf_le (W₂, W₁); dsimp only at h0
    have h1 : ((natEnc W₂).length + (natEnc W₁).length + 1) ^ 2 ≤ 9 * W ^ 2 := by
      have : (natEnc W₂).length + (natEnc W₁).length + 1 ≤ 3 * W := by omega
      calc _ ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 9 * W ^ 2 := by ring
    have hW2_pos : 1 ≤ W ^ 2 := Nat.pow_pos hW
    clear * - h0 h1 hW2_pos; omega
  have hdiv_s : tmNatDiv.spaceOf (W₂, W₁) ≤ 10 ^ 5 * W := by
    have h0 := tmNatDiv_spaceOf_le (W₂, W₁); dsimp only at h0; clear * - h0 hW2W hW1W hW; omega
  have ⟨hQ_t, hQ_s⟩ := br2_comp_ts _ tmNatDiv inp hQp_t hQp_s hdiv_t hdiv_s hInL hQp_o hqW
  have hsub := hCsub X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hR₂ hR₃ hWloc hWW hPl hW1R2 hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen
  dsimp only at hsub
  have hCsub_le : Csub ≤ C0 := by dsimp only [C0]; omega
  have hsub_t : (tmPrepSubs M).timeOf inp ≤ C0 * KT := le_trans hsub.1 (Nat.mul_le_mul_right KT hCsub_le)
  have hsub_s : (tmPrepSubs M).spaceOf inp ≤ C0 * KS := le_trans hsub.2 (Nat.mul_le_mul_right KS hCsub_le)
  have ⟨hBp_t, hBp_s, hBp_o⟩ := br2_pair_ts _ (tmPrepSubs M) inp hQ_t hQ_s hsub_t hsub_s hInL hqW hDecSubsL
  have hck_t : (tmChunkLinear (listBitEnc natEnc)).timeOf (W₂ / W₁, decodedSubs) ≤ 10 ^ 3 * Kbase := by
    have ht := tmChunkLinear_timeOf_le (listBitEnc natEnc) (W₂ / W₁) decodedSubs
    have hmul : decodedSubs.length * (10 * (natEnc (W₂ / W₁)).length + 38) ≤ 48 * Kbase := by
      rw [hdec_len]
      have h1 : (natEnc (W₂ / W₁)).length ≤ Wloc := le_trans (natEnc_length_div_le W₂ W₁) hW2Wloc
      have h2 : 10 * (natEnc (W₂ / W₁)).length + 38 ≤ 48 * Wloc := by omega
      have h3 : (L / W₁) * (48 * Wloc) ≤ 48 * ((L / W₁ + 1) * ((R₃ + 1) * Wloc)) := by
        have ha : L / W₁ ≤ L / W₁ + 1 := Nat.le_succ _
        have hb : 48 * Wloc ≤ 48 * ((R₃ + 1) * Wloc) := Nat.mul_le_mul_left 48 (Nat.le_mul_of_pos_left Wloc (Nat.succ_pos _))
        calc _ ≤ (L / W₁ + 1) * (48 * ((R₃ + 1) * Wloc)) := Nat.mul_le_mul ha hb
          _ = 48 * ((L / W₁ + 1) * ((R₃ + 1) * Wloc)) := by ring
      exact le_trans (Nat.mul_le_mul_left _ h2) (le_trans h3 (Nat.mul_le_mul_left 48 hR3Wloc_K))
    clear * - ht hmul hDecSubsL hlen_K hqW hW_K h1_K; omega
  have hck_s : (tmChunkLinear (listBitEnc natEnc)).spaceOf (W₂ / W₁, decodedSubs) ≤ 200 * Kbase := by
    have hs := tmChunkLinear_spaceOf_le (listBitEnc natEnc) (W₂ / W₁) decodedSubs
    clear * - hs hDecSubsL hlen_K hqW hW_K h1_K; omega
  have ⟨hAll_t, hAll_s⟩ := br2_comp_ts _ (tmChunkLinear (listBitEnc natEnc)) inp hBp_t hBp_s hck_t hck_s hInL hBp_o hBlksL
  have hKT_C10 : 10 ^ 10 * KT ≤ C0 * KT := Nat.mul_le_mul_right KT (by dsimp only [C0]; omega)
  have hKS_C10 : 10 ^ 10 * KS ≤ C0 * KS := Nat.mul_le_mul_right KS (by dsimp only [C0]; omega)
  have hmT : 100 * C0 * KT = 100 * (C0 * KT) := by ring
  have hmS : 100 * C0 * KS = 100 * (C0 * KS) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmPrepBlks; dsimp only [tmSpecCongr]; rw [hmT]; exact le_trans hAll_t (by clear * - hW_K hW2_K h1_K hK_KT hKT_C10; omega)
  · unfold tmPrepBlks; dsimp only [tmSpecCongr]; rw [hmS]; exact le_trans hAll_s (by clear * - hW_K h1_K hK_KS hKS_C10; omega)

attribute [irreducible] tmPrepBlks

private lemma tmPrepJN_bounds :
    ∀ (X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ) (T : List Bool) (F piBnd : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      R₂ + R₃ + 1 ≤ W → (natEnc (X + L)).length + 1 ≤ W →
      (natEnc clipN).length ≤ W → (natEnc prev).length ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) → (∀ x ∈ F, (natEnc x).length ≤ W) →
      T.length = (L / W₁) * (2 * R₂ * R₃) →
      let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
      let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
        (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
      tmPrepJN.timeOf inp ≤ 10 ^ 11 * Kbase ∧
      tmPrepJN.spaceOf inp ≤ 10 ^ 7 * Kbase := by
  intro X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen inp Kbase
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hW2_K : W ^ 2 ≤ Kbase := by dsimp only [Kbase]; omega
  have hLens := br2_decodeInp_lens hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen
  dsimp only at hLens
  rcases hLens with ⟨hC1L, hC2L, hCfgL, _, _, _, _, _, hDatL, hInL⟩
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hLW : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) (by omega)
  have hW1W : (natEnc W₁).length ≤ W := le_trans hW1Wloc hWW
  have hW2W : (natEnc W₂).length ≤ W := le_trans hW2Wloc hWW
  have hJ0W : (natEnc (X / W₂)).length ≤ W := le_trans (natEnc_length_div_le X W₂) hXW
  have hNumW2W : (natEnc (L / W₂)).length ≤ W := le_trans (natEnc_length_div_le L W₂) hLW
  have hXLL : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hCfg_t, hCfg_s⟩ := br2_fst_ts decodeCfgEnc _ inp hCfgL hDatL
  have ⟨hC1_t, hC1_s⟩ := br2_comp_ts _ (TM2Spec.fst TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc) inp hCfg_t hCfg_s
    (br2_fst_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).1
    (br2_fst_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).2 hInL hCfgL hC1L
  have ⟨hXL_t, hXL_s⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc nat2Enc) inp hC1_t hC1_s
    (br2_fst_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).1 (br2_fst_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).2 hInL hC1L hXLL
  have ⟨hW12_t, hW12_s⟩ := br2_comp_ts _ (TM2Spec.snd nat2Enc nat2Enc) inp hC1_t hC1_s
    (br2_snd_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).1 (br2_snd_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).2 hInL hC1L hW12L
  have ⟨hX_t0, hX_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) inp hXL_t hXL_s
    (br2_fst_ts natEnc natEnc (X, L) hXW hLW).1 (br2_fst_ts natEnc natEnc (X, L) hXW hLW).2 hInL hXLL hXW
  have ⟨hL_t0, hL_s0⟩ := br2_comp_ts _ (TM2Spec.snd natEnc natEnc) inp hXL_t hXL_s
    (br2_snd_ts natEnc natEnc (X, L) hXW hLW).1 (br2_snd_ts natEnc natEnc (X, L) hXW hLW).2 hInL hXLL hLW
  have ⟨hW2_t0, hW2_s0⟩ := br2_comp_ts _ (TM2Spec.snd natEnc natEnc) inp hW12_t hW12_s
    (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).1 (br2_snd_ts natEnc natEnc (W₁, W₂) hW1W hW2W).2 hInL hW12L hW2W
  have hX_t := le_trans hX_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hX_s := le_trans hX_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have hL_t := le_trans hL_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hL_s := le_trans hL_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have hW2_t := le_trans hW2_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hW2_s := le_trans hW2_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have hdiv_t : ∀ a b, (natEnc a).length ≤ W → (natEnc b).length ≤ W → tmNatDiv.timeOf (a, b) ≤ 3 * 10 ^ 9 * W ^ 2 := by
    intro a b ha hb
    have h0 := tmNatDiv_timeOf_le (a, b); dsimp only at h0
    have h1 : ((natEnc a).length + (natEnc b).length + 1) ^ 2 ≤ 9 * W ^ 2 := by
      have : (natEnc a).length + (natEnc b).length + 1 ≤ 3 * W := by omega
      calc _ ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 9 * W ^ 2 := by ring
    have hW2_pos : 1 ≤ W ^ 2 := Nat.pow_pos hW
    clear * - h0 h1 hW2_pos; omega
  have hdiv_s : ∀ a b, (natEnc a).length ≤ W → (natEnc b).length ≤ W → tmNatDiv.spaceOf (a, b) ≤ 10 ^ 5 * W := by
    intro a b ha hb; have h0 := tmNatDiv_spaceOf_le (a, b); dsimp only at h0; clear * - h0 ha hb hW; omega
  have ⟨hJ0p_t, hJ0p_s, hJ0p_o⟩ := br2_pair_ts _ _ inp hX_t hX_s hW2_t hW2_s hInL hXW hW2W
  have ⟨hJ0_t, hJ0_s⟩ := br2_comp_ts _ tmNatDiv inp hJ0p_t hJ0p_s (hdiv_t X W₂ hXW hW2W) (hdiv_s X W₂ hXW hW2W) hInL hJ0p_o hJ0W
  have ⟨hN2p_t, hN2p_s, hN2p_o⟩ := br2_pair_ts _ _ inp hL_t hL_s hW2_t hW2_s hInL hLW hW2W
  have ⟨hN2_t, hN2_s⟩ := br2_comp_ts _ tmNatDiv inp hN2p_t hN2p_s (hdiv_t L W₂ hLW hW2W) (hdiv_s L W₂ hLW hW2W) hInL hN2p_o hNumW2W
  have ⟨hAll_t, hAll_s, _⟩ := br2_pair_ts _ _ inp hJ0_t hJ0_s hN2_t hN2_s hInL hJ0W hNumW2W
  refine ⟨?_, ?_⟩
  · unfold tmPrepJN; dsimp only [tmSpecCongr]; exact le_trans hAll_t (by clear * - hW_K hW2_K h1_K; omega)
  · unfold tmPrepJN; dsimp only [tmSpecCongr]; exact le_trans hAll_s (by clear * - hW_K h1_K; omega)

attribute [irreducible] tmPrepJN

private lemma tmPrepDecoded_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ) (T : List Bool) (F piBnd : List ℕ),
      1 ≤ R₂ → 1 ≤ R₃ → 1 ≤ Wloc → Wloc ≤ W →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ R₂ + 1 →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      R₂ + R₃ + 1 ≤ W → (natEnc (X + L)).length + 1 ≤ W →
      (natEnc clipN).length ≤ W → (natEnc prev).length ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) → (∀ x ∈ F, (natEnc x).length ≤ W) →
      T.length = (L / W₁) * (2 * R₂ * R₃) →
      let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
      let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
        (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
      (tmPrepDecoded M).timeOf inp ≤ C * ((L / W₁ + 1) * (R₂ + R₃ + 1) ^ 7 + Kbase + mulTimeBound M (2 * W)) ∧
      (tmPrepDecoded M).spaceOf inp ≤ C * (Kbase + mulSpace M (2 * W)) := by
  obtain ⟨Cb, hCb⟩ := tmPrepBlks_bounds M
  let C0 := Cb + 10 ^ 11
  refine ⟨10 * C0, fun X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
      hR₂ hR₃ hWloc hWW hPl hW1R2 hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen => ?_⟩
  intro inp Kbase
  let KT := (L / W₁ + 1) * (R₂ + R₃ + 1) ^ 7 + Kbase + mulTimeBound M (2 * W)
  let KS := Kbase + mulSpace M (2 * W)
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hK_KT : Kbase ≤ KT := by dsimp only [KT]; omega
  have hK_KS : Kbase ≤ KS := by dsimp only [KS]; omega
  have hS1 : 1 ≤ (R₂ + 1) * (R₃ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hS_K : (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1)) ≤ Kbase := by
    have := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_right ((R₂ + 1) * (R₃ + 1)) ((R₃ + 1) * Wloc))
    dsimp only [Kbase]; omega
  have hR3Wloc_K : (L / W₁ + 1) * ((R₃ + 1) * Wloc) ≤ Kbase := by
    have := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_left ((R₃ + 1) * Wloc) ((R₂ + 1) * (R₃ + 1)))
    dsimp only [Kbase]; omega
  have hInL := (br2_decodeInp_lens hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen).2.2.2.2.2.2.2.2.2
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hLW : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) (by omega)
  have hJNL : (nat2Enc (X / W₂, L / W₂)).length ≤ 5 * W := by
    rw [pairBitEnc_length]; dsimp only
    have := le_trans (natEnc_length_div_le X W₂) hXW
    have := le_trans (natEnc_length_div_le L W₂) hLW; omega
  have hBlksL : (listBitEnc (listBitEnc (listBitEnc natEnc)) (chunkLinear (W₂ / W₁) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)))).length ≤ 40 * Kbase := by
    have h1 := listBitEnc_chunkLinear_length_le (listBitEnc natEnc) (W₂ / W₁) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T))
    have h2 : (listBitEnc (listBitEnc natEnc) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T))).length ≤ 10 * Kbase :=
      le_trans (br2_decodedSubs_len_le hR₂ hR₃ hWloc hW1Wloc hTlen) (Nat.mul_le_mul_left 10 hR3Wloc_K)
    have h3 : (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)).length ≤ Kbase := by
      have hB1_pos : 0 < 2 * R₂ * R₃ := by positivity
      dsimp only [decodeAllSubblocks]
      rw [List.length_map, (chunkLinear_length_of_mul (c := 2 * R₂ * R₃) (r := L / W₁) hB1_pos T hTlen).1]
      have : L / W₁ ≤ (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1)) := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hS1); omega
    clear * - h1 h2 h3; omega
  have hb := hCb X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hR₂ hR₃ hWloc hWW hPl hW1R2 hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen
  dsimp only at hb
  have hjn := tmPrepJN_bounds X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen
  dsimp only at hjn
  have hCb_le : Cb ≤ C0 := by dsimp only [C0]; omega
  have hb_t : (tmPrepBlks M).timeOf inp ≤ C0 * KT := le_trans hb.1 (Nat.mul_le_mul_right KT hCb_le)
  have hb_s : (tmPrepBlks M).spaceOf inp ≤ C0 * KS := le_trans hb.2 (Nat.mul_le_mul_right KS hCb_le)
  have ⟨hAll_t, hAll_s, _⟩ := br2_pair_ts (tmPrepBlks M) tmPrepJN inp hb_t hb_s hjn.1 hjn.2 hInL hBlksL hJNL
  have hKT_C11 : 10 ^ 11 * KT ≤ C0 * KT := Nat.mul_le_mul_right KT (by dsimp only [C0]; omega)
  have hKS_C11 : 10 ^ 11 * KS ≤ C0 * KS := Nat.mul_le_mul_right KS (by dsimp only [C0]; omega)
  have hmT : 10 * C0 * KT = 10 * (C0 * KT) := by ring
  have hmS : 10 * C0 * KS = 10 * (C0 * KS) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmPrepDecoded; dsimp only [tmSpecCongr]; rw [hmT]; exact le_trans hAll_t (by clear * - hW_K h1_K hK_KT hKT_C11; omega)
  · unfold tmPrepDecoded; dsimp only [tmSpecCongr]; rw [hmS]; exact le_trans hAll_s (by clear * - hW_K h1_K hK_KS hKS_C11; omega)

attribute [irreducible] tmPrepDecoded

private lemma tmPrepSt0_bounds :
    ∀ (X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ) (T : List Bool) (F piBnd : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      R₂ + R₃ + 1 ≤ W → (natEnc (X + L)).length + 1 ≤ W →
      (natEnc clipN).length ≤ W → (natEnc prev).length ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) → (∀ x ∈ F, (natEnc x).length ≤ W) →
      T.length = (L / W₁) * (2 * R₂ * R₃) →
      let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
      let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
        (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
      tmPrepSt0.timeOf inp ≤ 10 ^ 7 * Kbase ∧
      tmPrepSt0.spaceOf inp ≤ 10 ^ 6 * Kbase := by
  intro X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen inp Kbase
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hLens := br2_decodeInp_lens hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen
  dsimp only at hLens
  rcases hLens with ⟨hC1L, hC2L, hCfgL, _, _, hPiL, hTFL, hPPL, hDatL, hInL⟩
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hLW : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) (by omega)
  have hW1W : (natEnc W₁).length ≤ W := le_trans hW1Wloc hWW
  have hW2W : (natEnc W₂).length ≤ W := le_trans hW2Wloc hWW
  have hR2W : (natEnc R₂).length ≤ W := le_trans (natEnc_length_le_self R₂) (by omega)
  have hR3W : (natEnc R₃).length ≤ W := le_trans (natEnc_length_le_self R₃) (by omega)
  have hPW : (natEnc P).length ≤ W := le_trans hPl (by omega)
  have hXLL : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hW12L : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hR23L : (nat2Enc (R₂, R₃)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hPCL : (nat2Enc (P, clipN)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hCfg_t, hCfg_s⟩ := br2_fst_ts decodeCfgEnc _ inp hCfgL hDatL
  have ⟨hDat_t, hDat_s⟩ := br2_snd_ts decodeCfgEnc _ inp hCfgL hDatL
  have ⟨hC1_t, hC1_s⟩ := br2_comp_ts _ (TM2Spec.fst TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc) inp hCfg_t hCfg_s
    (br2_fst_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).1
    (br2_fst_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).2 hInL hCfgL hC1L
  have ⟨hC2_t, hC2_s⟩ := br2_comp_ts _ (TM2Spec.snd TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc) inp hCfg_t hCfg_s
    (br2_snd_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).1
    (br2_snd_ts TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc inp.1 hC1L hC2L).2 hInL hCfgL hC2L
  have ⟨hXL_t, hXL_s⟩ := br2_comp_ts _ (TM2Spec.fst nat2Enc nat2Enc) inp hC1_t hC1_s
    (br2_fst_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).1 (br2_fst_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).2 hInL hC1L hXLL
  have ⟨hX_t0, hX_s0⟩ := br2_comp_ts _ (TM2Spec.fst natEnc natEnc) inp hXL_t hXL_s
    (br2_fst_ts natEnc natEnc (X, L) hXW hLW).1 (br2_fst_ts natEnc natEnc (X, L) hXW hLW).2 hInL hXLL hXW
  have ⟨hW12_t0, hW12_s0⟩ := br2_comp_ts _ (TM2Spec.snd nat2Enc nat2Enc) inp hC1_t hC1_s
    (br2_snd_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).1 (br2_snd_ts nat2Enc nat2Enc inp.1.1 hXLL hW12L).2 hInL hC1L hW12L
  have ⟨hPC_t, hPC_s⟩ := br2_comp_ts _ (TM2Spec.snd nat2Enc nat2Enc) inp hC2_t hC2_s
    (br2_snd_ts nat2Enc nat2Enc inp.1.2 hR23L hPCL).1 (br2_snd_ts nat2Enc nat2Enc inp.1.2 hR23L hPCL).2 hInL hC2L hPCL
  have ⟨hCl_t0, hCl_s0⟩ := br2_comp_ts _ (TM2Spec.snd natEnc natEnc) inp hPC_t hPC_s
    (br2_snd_ts natEnc natEnc (P, clipN) hPW hClipW).1 (br2_snd_ts natEnc natEnc (P, clipN) hPW hClipW).2 hInL hPCL hClipW
  have ⟨hPP_t, hPP_s⟩ := br2_comp_ts _ (TM2Spec.snd _ _) inp hDat_t hDat_s
    (br2_snd_ts _ _ inp.2 hTFL hPPL).1 (br2_snd_ts _ _ inp.2 hTFL hPPL).2 hInL hDatL hPPL
  have ⟨hPr_t0, hPr_s0⟩ := br2_comp_ts _ (TM2Spec.snd (listBitEnc natEnc) natEnc) inp hPP_t hPP_s
    (br2_snd_ts (listBitEnc natEnc) natEnc (piBnd, prev) hPiL hPrevW).1
    (br2_snd_ts (listBitEnc natEnc) natEnc (piBnd, prev) hPiL hPrevW).2 hInL hPPL hPrevW
  have hX_t := le_trans hX_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hX_s := le_trans hX_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have hW12_t := le_trans hW12_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hW12_s := le_trans hW12_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have hCl_t := le_trans hCl_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hCl_s := le_trans hCl_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have hPr_t := le_trans hPr_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hPr_s := le_trans hPr_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * Kbase)
  have ⟨hWCl_t, hWCl_s, hWCl_o⟩ := br2_pair_ts _ _ inp hW12_t hW12_s hCl_t hCl_s hInL hW12L hClipW
  have ⟨hXP_t, hXP_s, hXP_o⟩ := br2_pair_ts _ _ inp hX_t hX_s hPr_t hPr_s hInL hXW hPrevW
  have ⟨hAll_t, hAll_s, _⟩ := br2_pair_ts _ _ inp hWCl_t hWCl_s hXP_t hXP_s hInL hWCl_o hXP_o
  refine ⟨?_, ?_⟩
  · unfold tmPrepSt0; dsimp only [tmSpecCongr]; exact le_trans hAll_t (by clear * - hW_K h1_K; omega)
  · unfold tmPrepSt0; dsimp only [tmSpecCongr]; exact le_trans hAll_s (by clear * - hW_K h1_K; omega)

attribute [irreducible] tmPrepSt0

private lemma tmPrepCF_bounds :
    ∃ C : ℕ, ∀ (X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ) (T : List Bool) (F piBnd : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      R₂ + R₃ + 1 ≤ W → (natEnc (X + L)).length + 1 ≤ W →
      (natEnc clipN).length ≤ W → (natEnc prev).length ≤ W →
      (natEnc piBnd.length).length + 1 ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) →
      F.Pairwise (· < ·) → (∀ x ∈ F, (natEnc x).length ≤ W) →
      T.length = (L / W₁) * (2 * R₂ * R₃) →
      X / W₂ + L / W₂ ≤ piBnd.length →
      let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
      let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
        (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
      tmPrepCF.timeOf (inp, (X / W₂, L / W₂)) ≤ C * Kbase ∧
      tmPrepCF.spaceOf (inp, (X / W₂, L / W₂)) ≤ C * Kbase := by
  obtain ⟨Csl, hCsl⟩ := tmSliceBlockCounts_bounds
  obtain ⟨Cfl, hCfl⟩ := tmFlagRangeFromSorted_bounds
  let C0 := Csl + Cfl + 10 ^ 7
  refine ⟨100 * C0, fun X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
      hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiLenW hPiElemW hFpw hFElemW hTlen hPiLen => ?_⟩
  intro inp Kbase
  let j0 := X / W₂; let numW2 := L / W₂; let r2 := (inp, (j0, numW2))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hNumW2_K : (numW2 + 1) * W ≤ Kbase := by dsimp only [Kbase, numW2]; omega
  have hPiF_K : (piBnd.length + F.length + 1) * W ≤ Kbase := by dsimp only [Kbase]; omega
  have hLens := br2_decodeInp_lens hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen
  dsimp only at hLens
  rcases hLens with ⟨_, _, hCfgL, hTL, hFL, hPiL, hTFL, hPPL, hDatL, hInL⟩
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hLW : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) (by omega)
  have hJ0W : (natEnc j0).length ≤ W := le_trans (natEnc_length_div_le X W₂) hXW
  have hNumW2W : (natEnc numW2).length ≤ W := le_trans (natEnc_length_div_le L W₂) hLW
  have hJ0NumW : (natEnc (j0 + numW2)).length + 1 ≤ W := by
    have : j0 + numW2 ≤ X + L := by have := Nat.div_le_self X W₂; have := Nat.div_le_self L W₂; omega
    have := natEnc_length_mono this; omega
  have hJNL : (nat2Enc (j0, numW2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hP2L : (pairBitEnc decodeIntervalInputEnc nat2Enc r2).length ≤ 500 * Kbase := by
    rw [pairBitEnc_length]; dsimp only [r2, inp]; clear * - hInL hJNL hW_K h1_K; omega
  have hCntsL : (listBitEnc natEnc (sliceBlockCounts ((j0, numW2), piBnd))).length ≤ 4 * Kbase := by
    have h1 := br2_listBitEnc_nat_le (sliceBlockCounts ((j0, numW2), piBnd)) W
      (sliceBlockCounts_mem_natEnc_le j0 numW2 W piBnd hPiElemW)
    have hlen := sliceBlockCounts_length_le j0 numW2 piBnd
    have h2 : piBnd.length * (2 * W + 2) ≤ 4 * ((piBnd.length + F.length + 1) * W) := by
      calc _ ≤ (piBnd.length + F.length + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * ((piBnd.length + F.length + 1) * W) := by ring
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen) (le_trans h2 (Nat.mul_le_mul_left 4 hPiF_K)))
  have hFlgsL : (listBitEnc boolBitEnc (flagRangeFromSorted ((j0, numW2), F))).length ≤ 4 * Kbase := by
    rw [br2_listBitEnc_bool_len, flagRangeFromSorted_spec hFpw, List.length_map, List.length_range]
    have : numW2 ≤ (numW2 + 1) * W := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hW)
    omega
  have ⟨hIn_t, hIn_s⟩ := br2_fst_ts decodeIntervalInputEnc nat2Enc r2 hInL hJNL
  have ⟨hJN_t, hJN_s⟩ := br2_snd_ts decodeIntervalInputEnc nat2Enc r2 hInL hJNL
  have ⟨hDat_t, hDat_s⟩ := br2_comp_ts _ (TM2Spec.snd decodeCfgEnc _) r2 hIn_t hIn_s
    (br2_snd_ts decodeCfgEnc _ inp hCfgL hDatL).1 (br2_snd_ts decodeCfgEnc _ inp hCfgL hDatL).2 hP2L hInL hDatL
  have ⟨hTF_t, hTF_s⟩ := br2_comp_ts _ (TM2Spec.fst _ _) r2 hDat_t hDat_s
    (br2_fst_ts _ _ inp.2 hTFL hPPL).1 (br2_fst_ts _ _ inp.2 hTFL hPPL).2 hP2L hDatL hTFL
  have ⟨hF_t0, hF_s0⟩ := br2_comp_ts _ (TM2Spec.snd (listBitEnc boolBitEnc) (listBitEnc natEnc)) r2 hTF_t hTF_s
    (br2_snd_ts (listBitEnc boolBitEnc) (listBitEnc natEnc) (T, F) hTL hFL).1
    (br2_snd_ts (listBitEnc boolBitEnc) (listBitEnc natEnc) (T, F) hTL hFL).2 hP2L hTFL hFL
  have ⟨hPP_t, hPP_s⟩ := br2_comp_ts _ (TM2Spec.snd _ _) r2 hDat_t hDat_s
    (br2_snd_ts _ _ inp.2 hTFL hPPL).1 (br2_snd_ts _ _ inp.2 hTFL hPPL).2 hP2L hDatL hPPL
  have ⟨hPi_t0, hPi_s0⟩ := br2_comp_ts _ (TM2Spec.fst (listBitEnc natEnc) natEnc) r2 hPP_t hPP_s
    (br2_fst_ts (listBitEnc natEnc) natEnc (piBnd, prev) hPiL hPrevW).1
    (br2_fst_ts (listBitEnc natEnc) natEnc (piBnd, prev) hPiL hPrevW).2 hP2L hPPL hPiL
  have hF_t := le_trans hF_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 6 * Kbase)
  have hF_s := le_trans hF_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have hPi_t := le_trans hPi_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 6 * Kbase)
  have hPi_s := le_trans hPi_s0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 5 * Kbase)
  have ⟨hCnIn_t, hCnIn_s, hCnIn_o⟩ := br2_pair_ts _ _ r2 hJN_t hJN_s hPi_t hPi_s hP2L hJNL hPiL
  have ⟨hFlIn_t, hFlIn_s, hFlIn_o⟩ := br2_pair_ts _ _ r2 hJN_t hJN_s hF_t hF_s hP2L hJNL hFL
  have hsl := hCsl j0 numW2 W piBnd hW (by omega) hPiLenW hPiElemW
  have hfl := hCfl j0 numW2 W F hW hJ0NumW hFpw hFElemW
  have hCsl_le : Csl ≤ C0 := by dsimp only [C0]; omega
  have hCfl_le : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hpi_le_K : (piBnd.length + 1) * W ≤ Kbase := le_trans (Nat.mul_le_mul_right W (by omega)) hPiF_K
  have hfn_le_K : (F.length + numW2 + 1) * W ≤ 2 * Kbase := by
    have h1 : (F.length + numW2 + 1) * W = (F.length + 1) * W + numW2 * W := by ring
    have h2 : (F.length + 1) * W ≤ Kbase := le_trans (Nat.mul_le_mul_right W (by omega)) hPiF_K
    have h3 : numW2 * W ≤ Kbase := le_trans (Nat.mul_le_mul_right W (Nat.le_succ _)) hNumW2_K
    omega
  have hsl_t : tmSliceBlockCounts.timeOf ((j0, numW2), piBnd) ≤ C0 * Kbase := le_trans hsl.1 (Nat.mul_le_mul hCsl_le hpi_le_K)
  have hsl_s : tmSliceBlockCounts.spaceOf ((j0, numW2), piBnd) ≤ C0 * Kbase := le_trans hsl.2 (Nat.mul_le_mul hCsl_le hpi_le_K)
  have hfl_t : tmFlagRangeFromSorted.timeOf ((j0, numW2), F) ≤ 2 * (C0 * Kbase) := by
    have hr : C0 * (2 * Kbase) = 2 * (C0 * Kbase) := by ring
    exact le_trans hfl.1 (hr ▸ Nat.mul_le_mul hCfl_le hfn_le_K)
  have hfl_s : tmFlagRangeFromSorted.spaceOf ((j0, numW2), F) ≤ 2 * (C0 * Kbase) := by
    have hr : C0 * (2 * Kbase) = 2 * (C0 * Kbase) := by ring
    exact le_trans hfl.2 (hr ▸ Nat.mul_le_mul hCfl_le hfn_le_K)
  have ⟨hCnts_t, hCnts_s⟩ := br2_comp_ts _ tmSliceBlockCounts r2 hCnIn_t hCnIn_s hsl_t hsl_s hP2L hCnIn_o hCntsL
  have ⟨hFlgs_t, hFlgs_s⟩ := br2_comp_ts _ tmFlagRangeFromSorted r2 hFlIn_t hFlIn_s hfl_t hfl_s hP2L hFlIn_o hFlgsL
  have ⟨hAll_t, hAll_s, _⟩ := br2_pair_ts _ _ r2 hCnts_t hCnts_s hFlgs_t hFlgs_s hP2L hCntsL hFlgsL
  have hK_C7 : 10 ^ 7 * Kbase ≤ C0 * Kbase := Nat.mul_le_mul_right Kbase (by dsimp only [C0]; omega)
  have hm : 100 * C0 * Kbase = 100 * (C0 * Kbase) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmPrepCF; dsimp only [tmSpecCongr]; rw [hm]; exact le_trans hAll_t (by clear * - hW_K h1_K hK_C7; omega)
  · unfold tmPrepCF; dsimp only [tmSpecCongr]; rw [hm]; exact le_trans hAll_s (by clear * - hW_K h1_K hK_C7; omega)

attribute [irreducible] tmPrepCF

private lemma tmPrepCountsFlags_bounds :
    ∃ C : ℕ, ∀ (X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ) (T : List Bool) (F piBnd : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      R₂ + R₃ + 1 ≤ W → (natEnc (X + L)).length + 1 ≤ W →
      (natEnc clipN).length ≤ W → (natEnc prev).length ≤ W →
      (natEnc piBnd.length).length + 1 ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) →
      F.Pairwise (· < ·) → (∀ x ∈ F, (natEnc x).length ≤ W) →
      T.length = (L / W₁) * (2 * R₂ * R₃) →
      X / W₂ + L / W₂ ≤ piBnd.length →
      let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
      let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
        (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
      tmPrepCountsFlags.timeOf (inp, (X / W₂, L / W₂)) ≤ C * Kbase ∧
      tmPrepCountsFlags.spaceOf (inp, (X / W₂, L / W₂)) ≤ C * Kbase := by
  obtain ⟨Ccf, hCcf⟩ := tmPrepCF_bounds
  let C0 := Ccf + 10 ^ 7
  refine ⟨100 * C0, fun X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
      hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiLenW hPiElemW hFpw hFElemW hTlen hPiLen => ?_⟩
  intro inp Kbase
  let j0 := X / W₂; let numW2 := L / W₂; let r2 := (inp, (j0, numW2))
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hNumW2_K : (numW2 + 1) * W ≤ Kbase := by dsimp only [Kbase, numW2]; omega
  have hPiF_K : (piBnd.length + F.length + 1) * W ≤ Kbase := by dsimp only [Kbase]; omega
  have hInL := (br2_decodeInp_lens hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen).2.2.2.2.2.2.2.2.2
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hLW : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) (by omega)
  have hW1W : (natEnc W₁).length ≤ W := le_trans hW1Wloc hWW
  have hW2W : (natEnc W₂).length ≤ W := le_trans hW2Wloc hWW
  have hJNL : (nat2Enc (j0, numW2)).length ≤ 5 * W := by
    rw [pairBitEnc_length]; dsimp only [j0, numW2]
    have := le_trans (natEnc_length_div_le X W₂) hXW; have := le_trans (natEnc_length_div_le L W₂) hLW; omega
  have hP2L : (pairBitEnc decodeIntervalInputEnc nat2Enc r2).length ≤ 500 * Kbase := by
    rw [pairBitEnc_length]; dsimp only [r2, inp]; clear * - hInL hJNL hW_K h1_K; omega
  have hSt0L : (w2ScanStateEnc (((W₁, W₂), clipN), (X, prev))).length ≤ 40 * W := by
    have h1 : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 : (pairBitEnc nat2Enc natEnc ((W₁, W₂), clipN)).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h3 : (nat2Enc (X, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    rw [pairBitEnc_length]; dsimp only; omega
  have hCntsL : (listBitEnc natEnc (sliceBlockCounts ((j0, numW2), piBnd))).length ≤ 4 * Kbase := by
    have h1 := br2_listBitEnc_nat_le (sliceBlockCounts ((j0, numW2), piBnd)) W
      (sliceBlockCounts_mem_natEnc_le j0 numW2 W piBnd hPiElemW)
    have hlen := sliceBlockCounts_length_le j0 numW2 piBnd
    have h2 : piBnd.length * (2 * W + 2) ≤ 4 * ((piBnd.length + F.length + 1) * W) := by
      calc _ ≤ (piBnd.length + F.length + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * ((piBnd.length + F.length + 1) * W) := by ring
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen) (le_trans h2 (Nat.mul_le_mul_left 4 hPiF_K)))
  have hFlgsL : (listBitEnc boolBitEnc (flagRangeFromSorted ((j0, numW2), F))).length ≤ 4 * Kbase := by
    rw [br2_listBitEnc_bool_len, flagRangeFromSorted_spec hFpw, List.length_map, List.length_range]
    have : numW2 ≤ (numW2 + 1) * W := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hW)
    omega
  have hCFL : (pairBitEnc (listBitEnc natEnc) (listBitEnc boolBitEnc)
      (sliceBlockCounts ((j0, numW2), piBnd), flagRangeFromSorted ((j0, numW2), F))).length ≤ 14 * Kbase := by
    rw [pairBitEnc_length]; dsimp only; clear * - hCntsL hFlgsL h1_K; omega
  have ⟨hF_t, hF_s⟩ := br2_fst_ts decodeIntervalInputEnc nat2Enc r2 hInL hJNL
  have hst := tmPrepSt0_bounds X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen
  dsimp only at hst
  have ⟨hSt_t, hSt_s⟩ := br2_comp_ts (TM2Spec.fst decodeIntervalInputEnc nat2Enc) tmPrepSt0 r2 hF_t hF_s hst.1 hst.2 hP2L hInL hSt0L
  have hcf := hCcf X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiLenW hPiElemW hFpw hFElemW hTlen hPiLen
  dsimp only at hcf
  have hCcf_le : Ccf ≤ C0 := by dsimp only [C0]; omega
  have hcf_t : tmPrepCF.timeOf r2 ≤ C0 * Kbase := le_trans hcf.1 (Nat.mul_le_mul_right Kbase hCcf_le)
  have hcf_s : tmPrepCF.spaceOf r2 ≤ C0 * Kbase := le_trans hcf.2 (Nat.mul_le_mul_right Kbase hCcf_le)
  have ⟨hAll_t, hAll_s, _⟩ := br2_pair_ts _ tmPrepCF r2 hSt_t hSt_s hcf_t hcf_s hP2L hSt0L hCFL
  have hK_C7 : 10 ^ 7 * Kbase ≤ C0 * Kbase := Nat.mul_le_mul_right Kbase (by dsimp only [C0]; omega)
  have hm : 100 * C0 * Kbase = 100 * (C0 * Kbase) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmPrepCountsFlags; dsimp only [tmSpecCongr]; rw [hm]; exact le_trans hAll_t (by clear * - hW_K h1_K hK_C7; omega)
  · unfold tmPrepCountsFlags; dsimp only [tmSpecCongr]; rw [hm]; exact le_trans hAll_s (by clear * - hW_K h1_K hK_C7; omega)

attribute [irreducible] tmPrepCountsFlags

private lemma tmPrepZip_bounds
    {decodedBlocks : List (List (List ℕ))} {st0 : W2ScanState} {trueCounts : List ℕ} {flags : List Bool}
    {Kbase W : ℕ} (h1_K : 1 ≤ Kbase) (hW_K : W ≤ Kbase)
    (hBlksL : (listBitEnc (listBitEnc (listBitEnc natEnc)) decodedBlocks).length ≤ 40 * Kbase)
    (hSt0L : (w2ScanStateEnc st0).length ≤ 40 * W)
    (hCntsL : (listBitEnc natEnc trueCounts).length ≤ 4 * Kbase)
    (hFlgsL : (listBitEnc boolBitEnc flags).length ≤ 4 * Kbase) :
    tmPrepZip.timeOf (decodedBlocks, (st0, (trueCounts, flags))) ≤ 10 ^ 6 * Kbase ∧
    tmPrepZip.spaceOf (decodedBlocks, (st0, (trueCounts, flags))) ≤ 10 ^ 5 * Kbase := by
  let eBlks := listBitEnc (listBitEnc (listBitEnc natEnc))
  let eCF := pairBitEnc (listBitEnc natEnc) (listBitEnc boolBitEnc)
  let eR := pairBitEnc w2ScanStateEnc eCF
  let r3 := (decodedBlocks, (st0, (trueCounts, flags)))
  have hCFL : (eCF (trueCounts, flags)).length ≤ 14 * Kbase := by
    dsimp only [eCF]; rw [pairBitEnc_length]; dsimp only; clear * - hCntsL hFlgsL h1_K; omega
  have hRL : (eR (st0, (trueCounts, flags))).length ≤ 100 * Kbase := by
    dsimp only [eR]; rw [pairBitEnc_length]; dsimp only; clear * - hSt0L hCFL hW_K h1_K; omega
  have hP3L : (pairBitEnc eBlks eR r3).length ≤ 200 * Kbase := by
    rw [pairBitEnc_length]; dsimp only [r3, eBlks]; clear * - hBlksL hRL h1_K; omega
  have hZipCFL : (listBitEnc (pairBitEnc natEnc boolBitEnc) (trueCounts.zip flags)).length ≤ 12 * Kbase := by
    have := CompressedConvolution.listBitEnc_zip_length_le natEnc boolBitEnc trueCounts flags; clear * - this hCntsL hFlgsL; omega
  have hBlksRecL : (listBitEnc blkItemEnc (decodedBlocks.zip (trueCounts.zip flags))).length ≤ 100 * Kbase := by
    have h1 := CompressedConvolution.listBitEnc_zip_length_le (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc) decodedBlocks (trueCounts.zip flags)
    dsimp only [blkItemEnc]; clear * - h1 hBlksL hZipCFL; omega
  have ⟨hBl_t, hBl_s⟩ := br2_fst_ts eBlks eR r3 hBlksL hRL
  have ⟨hR_t, hR_s⟩ := br2_snd_ts eBlks eR r3 hBlksL hRL
  have ⟨hSt_t, hSt_s⟩ := br2_comp_ts _ (TM2Spec.fst w2ScanStateEnc eCF) r3 hR_t hR_s
    (br2_fst_ts w2ScanStateEnc eCF _ hSt0L hCFL).1 (br2_fst_ts w2ScanStateEnc eCF _ hSt0L hCFL).2 hP3L hRL hSt0L
  have ⟨hCF_t, hCF_s⟩ := br2_comp_ts _ (TM2Spec.snd w2ScanStateEnc eCF) r3 hR_t hR_s
    (br2_snd_ts w2ScanStateEnc eCF _ hSt0L hCFL).1 (br2_snd_ts w2ScanStateEnc eCF _ hSt0L hCFL).2 hP3L hRL hCFL
  have hz1_t : (CompressedConvolution.tmZipList natEnc boolBitEnc).timeOf (trueCounts, flags) ≤ 400 * Kbase := by
    have := CompressedConvolution.tmZipList_timeOf_le natEnc boolBitEnc (trueCounts, flags); dsimp only at this; clear * - this hCntsL hFlgsL h1_K; omega
  have hz1_s : (CompressedConvolution.tmZipList natEnc boolBitEnc).spaceOf (trueCounts, flags) ≤ 200 * Kbase := by
    have := CompressedConvolution.tmZipList_spaceOf_le natEnc boolBitEnc (trueCounts, flags); dsimp only at this; clear * - this hCntsL hFlgsL h1_K; omega
  have ⟨hZ1_t, hZ1_s⟩ := br2_comp_ts _ (CompressedConvolution.tmZipList natEnc boolBitEnc) r3 hCF_t hCF_s hz1_t hz1_s hP3L hCFL hZipCFL
  have ⟨hZ2p_t, hZ2p_s, hZ2p_o⟩ := br2_pair_ts _ _ r3 hBl_t hBl_s hZ1_t hZ1_s hP3L hBlksL hZipCFL
  have hz2_t : (CompressedConvolution.tmZipList (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc)).timeOf (decodedBlocks, trueCounts.zip flags) ≤ 2500 * Kbase := by
    have := CompressedConvolution.tmZipList_timeOf_le (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc) (decodedBlocks, trueCounts.zip flags)
    dsimp only at this; clear * - this hBlksL hZipCFL h1_K; omega
  have hz2_s : (CompressedConvolution.tmZipList (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc)).spaceOf (decodedBlocks, trueCounts.zip flags) ≤ 1000 * Kbase := by
    have := CompressedConvolution.tmZipList_spaceOf_le (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc) (decodedBlocks, trueCounts.zip flags)
    dsimp only at this; clear * - this hBlksL hZipCFL h1_K; omega
  have ⟨hZ2_t, hZ2_s⟩ := br2_comp_ts _ _ r3 hZ2p_t hZ2p_s hz2_t hz2_s hP3L hZ2p_o hBlksRecL
  have ⟨hAll_t, hAll_s, _⟩ := br2_pair_ts _ _ r3 hSt_t hSt_s hZ2_t hZ2_s hP3L hSt0L hBlksRecL
  refine ⟨?_, ?_⟩
  · change tmPrepZip.timeOf r3 ≤ _
    unfold tmPrepZip; rw [br2_tmSpecCongr_timeOf]; exact le_trans hAll_t (by clear * - hW_K h1_K; omega)
  · change tmPrepZip.spaceOf r3 ≤ _
    unfold tmPrepZip; rw [br2_tmSpecCongr_spaceOf]; exact le_trans hAll_s (by clear * - hW_K h1_K; omega)

attribute [irreducible] tmPrepZip

private lemma tmPrepBlockRecords_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ) (T : List Bool) (F piBnd : List ℕ),
      1 ≤ R₂ → 1 ≤ R₃ → 1 ≤ Wloc → Wloc ≤ W →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ R₂ + 1 →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      R₂ + R₃ + 1 ≤ W → (natEnc (X + L)).length + 1 ≤ W →
      (natEnc clipN).length ≤ W → (natEnc prev).length ≤ W →
      (natEnc piBnd.length).length + 1 ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) →
      F.Pairwise (· < ·) → (∀ x ∈ F, (natEnc x).length ≤ W) →
      T.length = (L / W₁) * (2 * R₂ * R₃) →
      X / W₂ + L / W₂ ≤ piBnd.length →
      let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
      let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
        (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
      (tmPrepBlockRecords M).timeOf inp ≤ C * ((L / W₁ + 1) * (R₂ + R₃ + 1) ^ 7 + Kbase + mulTimeBound M (2 * W)) ∧
      (tmPrepBlockRecords M).spaceOf inp ≤ C * (Kbase + mulSpace M (2 * W)) := by
  obtain ⟨Cd, hCd⟩ := tmPrepDecoded_bounds M
  obtain ⟨Ccf, hCcf⟩ := tmPrepCountsFlags_bounds
  let C0 := Cd + Ccf + 10 ^ 6
  refine ⟨100 * C0, fun X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
      hR₂ hR₃ hWloc hWW hPl hW1R2 hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiLenW hPiElemW hFpw hFElemW hTlen hPiLen => ?_⟩
  intro inp Kbase
  let j0 := X / W₂; let numW2 := L / W₂
  let KT := (L / W₁ + 1) * (R₂ + R₃ + 1) ^ 7 + Kbase + mulTimeBound M (2 * W)
  let KS := Kbase + mulSpace M (2 * W)
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hK_KT : Kbase ≤ KT := by dsimp only [KT]; omega
  have hK_KS : Kbase ≤ KS := by dsimp only [KS]; omega
  have hS1 : 1 ≤ (R₂ + 1) * (R₃ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hS_K : (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1)) ≤ Kbase := by
    have := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_right ((R₂ + 1) * (R₃ + 1)) ((R₃ + 1) * Wloc))
    dsimp only [Kbase]; omega
  have hR3Wloc_K : (L / W₁ + 1) * ((R₃ + 1) * Wloc) ≤ Kbase := by
    have := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_left ((R₃ + 1) * Wloc) ((R₂ + 1) * (R₃ + 1)))
    dsimp only [Kbase]; omega
  have hNumW2_K : (numW2 + 1) * W ≤ Kbase := by dsimp only [Kbase, numW2]; omega
  have hPiF_K : (piBnd.length + F.length + 1) * W ≤ Kbase := by dsimp only [Kbase]; omega
  have hInL := (br2_decodeInp_lens hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen).2.2.2.2.2.2.2.2.2
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hLW : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) (by omega)
  have hW1W : (natEnc W₁).length ≤ W := le_trans hW1Wloc hWW
  have hW2W : (natEnc W₂).length ≤ W := le_trans hW2Wloc hWW
  let decodedBlocks := chunkLinear (W₂ / W₁) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T))
  let trueCounts := sliceBlockCounts ((j0, numW2), piBnd)
  let flags := flagRangeFromSorted ((j0, numW2), F)
  let st0 : W2ScanState := (((W₁, W₂), clipN), (X, prev))
  have hBlksL : (listBitEnc (listBitEnc (listBitEnc natEnc)) decodedBlocks).length ≤ 40 * Kbase := by
    have h1 := listBitEnc_chunkLinear_length_le (listBitEnc natEnc) (W₂ / W₁) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T))
    have h2 : (listBitEnc (listBitEnc natEnc) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T))).length ≤ 10 * Kbase :=
      le_trans (br2_decodedSubs_len_le hR₂ hR₃ hWloc hW1Wloc hTlen) (Nat.mul_le_mul_left 10 hR3Wloc_K)
    have h3 : (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)).length ≤ Kbase := by
      have hB1_pos : 0 < 2 * R₂ * R₃ := by positivity
      dsimp only [decodeAllSubblocks]
      rw [List.length_map, (chunkLinear_length_of_mul (c := 2 * R₂ * R₃) (r := L / W₁) hB1_pos T hTlen).1]
      have : L / W₁ ≤ (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1)) := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hS1); omega
    dsimp only [decodedBlocks]; clear * - h1 h2 h3; omega
  have hJNL : (nat2Enc (j0, numW2)).length ≤ 5 * W := by
    rw [pairBitEnc_length]; dsimp only [j0, numW2]
    have := le_trans (natEnc_length_div_le X W₂) hXW; have := le_trans (natEnc_length_div_le L W₂) hLW; omega
  have hSt0L : (w2ScanStateEnc st0).length ≤ 40 * W := by
    have h1 : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 : (pairBitEnc nat2Enc natEnc ((W₁, W₂), clipN)).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h3 : (nat2Enc (X, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    rw [pairBitEnc_length]; dsimp only [st0]; omega
  have hCntsL : (listBitEnc natEnc trueCounts).length ≤ 4 * Kbase := by
    have h1 := br2_listBitEnc_nat_le trueCounts W (sliceBlockCounts_mem_natEnc_le j0 numW2 W piBnd hPiElemW)
    have hlen := sliceBlockCounts_length_le j0 numW2 piBnd
    have h2 : piBnd.length * (2 * W + 2) ≤ 4 * ((piBnd.length + F.length + 1) * W) := by
      calc _ ≤ (piBnd.length + F.length + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * ((piBnd.length + F.length + 1) * W) := by ring
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen) (le_trans h2 (Nat.mul_le_mul_left 4 hPiF_K)))
  have hFlgsL : (listBitEnc boolBitEnc flags).length ≤ 4 * Kbase := by
    rw [br2_listBitEnc_bool_len]; dsimp only [flags]
    rw [flagRangeFromSorted_spec hFpw, List.length_map, List.length_range]
    have : numW2 ≤ (numW2 + 1) * W := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hW); omega
  have hBlksRecL : (listBitEnc blkItemEnc (decodedBlocks.zip (trueCounts.zip flags))).length ≤ 100 * Kbase := by
    have h1 := CompressedConvolution.listBitEnc_zip_length_le (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc) decodedBlocks (trueCounts.zip flags)
    have h2 := CompressedConvolution.listBitEnc_zip_length_le natEnc boolBitEnc trueCounts flags
    dsimp only [blkItemEnc]; clear * - h1 h2 hBlksL hCntsL hFlgsL; omega
  have hA1 := hCd X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hR₂ hR₃ hWloc hWW hPl hW1R2 hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen
  dsimp only at hA1
  have hA2 := hCcf X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiLenW hPiElemW hFpw hFElemW hTlen hPiLen
  dsimp only at hA2
  have hA3 := tmPrepZip_bounds h1_K hW_K hBlksL hSt0L hCntsL hFlgsL
  have hCd_le : Cd ≤ C0 := by dsimp only [C0]; omega
  have hCcf_le : Ccf ≤ C0 := by dsimp only [C0]; omega
  have hA1_t : (tmPrepDecoded M).timeOf inp ≤ C0 * KT := le_trans hA1.1 (Nat.mul_le_mul_right KT hCd_le)
  have hA1_s : (tmPrepDecoded M).spaceOf inp ≤ C0 * KS := le_trans hA1.2 (Nat.mul_le_mul_right KS hCd_le)
  have hA1OutL : (pairBitEnc (listBitEnc (listBitEnc (listBitEnc natEnc))) nat2Enc (decodedBlocks, (j0, numW2))).length ≤ 90 * Kbase := by
    rw [pairBitEnc_length]; dsimp only; clear * - hBlksL hJNL hW_K h1_K; omega
  have ⟨hBl_t, hBl_s⟩ := br2_comp_ts (tmPrepDecoded M) (TM2Spec.fst _ nat2Enc) inp hA1_t hA1_s
    (br2_fst_ts _ nat2Enc _ hBlksL hJNL).1 (br2_fst_ts _ nat2Enc _ hBlksL hJNL).2 hInL hA1OutL hBlksL
  have ⟨hJN_t, hJN_s⟩ := br2_comp_ts (tmPrepDecoded M) (TM2Spec.snd _ nat2Enc) inp hA1_t hA1_s
    (br2_snd_ts _ nat2Enc _ hBlksL hJNL).1 (br2_snd_ts _ nat2Enc _ hBlksL hJNL).2 hInL hA1OutL hJNL
  have ⟨hId_t, hId_s⟩ := br2_id_ts decodeIntervalInputEnc inp hInL
  have ⟨hCFin_t, hCFin_s, hCFin_o⟩ := br2_pair_ts _ _ inp hId_t hId_s hJN_t hJN_s hInL hInL hJNL
  have hA2OutL : (pairBitEnc w2ScanStateEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc boolBitEnc)) (st0, (trueCounts, flags))).length ≤ 100 * Kbase := by
    have hCFL : (pairBitEnc (listBitEnc natEnc) (listBitEnc boolBitEnc) (trueCounts, flags)).length ≤ 14 * Kbase := by
      rw [pairBitEnc_length]; dsimp only; clear * - hCntsL hFlgsL h1_K; omega
    rw [pairBitEnc_length]; dsimp only; clear * - hSt0L hCFL hW_K h1_K; omega
  have hA2_tK : tmPrepCountsFlags.timeOf (inp, (j0, numW2)) ≤ C0 * KT :=
    le_trans hA2.1 (Nat.mul_le_mul hCcf_le hK_KT)
  have hA2_sK : tmPrepCountsFlags.spaceOf (inp, (j0, numW2)) ≤ C0 * KS :=
    le_trans hA2.2 (Nat.mul_le_mul hCcf_le hK_KS)
  have ⟨hCF_t, hCF_s⟩ := br2_comp_ts _ tmPrepCountsFlags inp hCFin_t hCFin_s hA2_tK hA2_sK hInL hCFin_o hA2OutL
  have ⟨hZipIn_t, hZipIn_s, hZipIn_o⟩ := br2_pair_ts _ _ inp hBl_t hBl_s hCF_t hCF_s hInL hBlksL hA2OutL
  have hPrepOutL : (pairBitEnc w2ScanStateEnc (listBitEnc blkItemEnc) (st0, decodedBlocks.zip (trueCounts.zip flags))).length ≤ 200 * Kbase := by
    rw [pairBitEnc_length]; dsimp only; clear * - hSt0L hBlksRecL hW_K h1_K; omega
  have hA3_tK : tmPrepZip.timeOf (decodedBlocks, (st0, (trueCounts, flags))) ≤ 10 ^ 6 * KT := le_trans hA3.1 (Nat.mul_le_mul_left _ hK_KT)
  have hA3_sK : tmPrepZip.spaceOf (decodedBlocks, (st0, (trueCounts, flags))) ≤ 10 ^ 5 * KS := le_trans hA3.2 (Nat.mul_le_mul_left _ hK_KS)
  have ⟨hAll_t, hAll_s⟩ := br2_comp_ts _ tmPrepZip inp hZipIn_t hZipIn_s hA3_tK hA3_sK hInL hZipIn_o hPrepOutL
  have hKT_C6 : 10 ^ 6 * KT ≤ C0 * KT := Nat.mul_le_mul_right KT (by dsimp only [C0]; omega)
  have hKS_C6 : 10 ^ 6 * KS ≤ C0 * KS := Nat.mul_le_mul_right KS (by dsimp only [C0]; omega)
  have hmT : 100 * C0 * KT = 100 * (C0 * KT) := by ring
  have hmS : 100 * C0 * KS = 100 * (C0 * KS) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmPrepBlockRecords; dsimp only [tmSpecCongr]; rw [hmT]; exact le_trans hAll_t (by clear * - hW_K h1_K hK_KT hKT_C6; omega)
  · unfold tmPrepBlockRecords; dsimp only [tmSpecCongr]; rw [hmS]; exact le_trans hAll_s (by clear * - hW_K h1_K hK_KS hKS_C6; omega)

attribute [irreducible] tmPrepBlockRecords

private lemma tmRunBlockScan_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ) (T : List Bool) (F piBnd : List ℕ),
      1 ≤ R₂ → 1 ≤ R₃ → 1 ≤ W₁ → W₁ ∣ W₂ → 1 ≤ W₂ → W₂ ∣ X → W₂ ∣ L →
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      (natEnc (X + L)).length + 1 ≤ W →
      (natEnc clipN).length ≤ W → (natEnc prev).length ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) →
      F.Pairwise (· < ·) →
      T.length = (L / W₁) * (2 * R₂ * R₃) →
      (W₂ / W₁) * R₃ ≤ W₂ →
      let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
      let numAks := aksRepairCount inp
      let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
        (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
      (tmRunBlockScan M).timeOf (prepBlockRecords inp) ≤
        C * (Kbase + numAks * ((W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1))) ∧
      (tmRunBlockScan M).spaceOf (prepBlockRecords inp) ≤
        C * (Kbase + (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W) + numAks * ((W₂ + 1) * Wloc)) ∧
      (pairBitEnc natEnc (listBitEnc natEnc) (decodeCertifyInterval inp)).length ≤
        36 * (Kbase + numAks * ((W₂ + 1) * Wloc)) := by
  obtain ⟨Cw2, hCw2⟩ := tmW2Step_bounds M
  obtain ⟨Crev, hCrev⟩ := hasTSO_tmListReverse natEnc
  let C0 := Cw2 + Crev + 10 ^ 9
  refine ⟨10 ^ 4 * C0, fun X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
      hR₂ hR₃ hW₁_pos hW₁_dvd_W₂ hW₂_pos hW₂_dvd_X hW₂_dvd_L hWloc hWW
      hW1Wloc hW2Wloc hXLW hClipW hPrevW hPiElemW hFpw hTlen hqR3Le => ?_⟩
  intro inp numAks Kbase
  let q := W₂ / W₁; let j0 := X / W₂; let numW2 := L / W₂; let numW1 := L / W₁
  let B₁ := 2 * R₂ * R₃; let S := (R₂ + 1) * (R₃ + 1)
  let Tblk := (W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1)
  let Sblk := (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W)
  let KT := Kbase + numAks * Tblk
  let KS := Kbase + Sblk + numAks * ((W₂ + 1) * Wloc)
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hqW1 : q * W₁ = W₂ := Nat.div_mul_cancel hW₁_dvd_W₂
  have hnumW2 : numW2 * W₂ = L := Nat.div_mul_cancel hW₂_dvd_L
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_right (by rw [hqW1]; omega)
  have hB1_pos : 0 < B₁ := by dsimp only [B₁]; positivity
  have hLdiv : numW1 = numW2 * q := by
    dsimp only [numW1]; have h1 : numW2 * q * W₁ = L := by rw [mul_assoc, hqW1, hnumW2]
    rw [← h1, Nat.mul_div_cancel _ (by omega)]
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hW1W : (natEnc W₁).length ≤ W := le_trans hW1Wloc hWW
  have hW2W : (natEnc W₂).length ≤ W := le_trans hW2Wloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hK_KT : Kbase ≤ KT := by dsimp only [KT]; omega
  have hK_KS : Kbase ≤ KS := by dsimp only [KS]; omega
  have h1_KT : 1 ≤ KT := le_trans h1_K hK_KT
  have h1_KS : 1 ≤ KS := le_trans h1_K hK_KS
  have hS1 : 1 ≤ S := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hS_K : (numW1 + 1) * S ≤ Kbase := by
    have := Nat.mul_le_mul_left (numW1 + 1) (Nat.le_add_right S ((R₃ + 1) * Wloc))
    dsimp only [Kbase, numW1, S] at this ⊢; omega
  have hR3Wloc_K : (numW1 + 1) * ((R₃ + 1) * Wloc) ≤ Kbase := by
    have := Nat.mul_le_mul_left (numW1 + 1) (Nat.le_add_left ((R₃ + 1) * Wloc) S)
    dsimp only [Kbase, numW1, S] at this ⊢; omega
  have hNumW2_K : (numW2 + 1) * W ≤ Kbase := by dsimp only [Kbase, numW2]; omega
  have hPiF_K : (piBnd.length + F.length + 1) * W ≤ Kbase := by dsimp only [Kbase]; omega
  let decodedSubs := decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)
  have hT_cm := chunkLinear_length_of_mul (c := B₁) (r := numW1) hB1_pos T hTlen
  have hdec_len : decodedSubs.length = numW2 * q := by
    dsimp only [decodedSubs, decodeAllSubblocks]; rw [List.length_map, hT_cm.1, hLdiv]
  have hdec_each_len : ∀ us ∈ decodedSubs, us.length ≤ R₃ := by
    intro us hus; dsimp only [decodedSubs, decodeAllSubblocks] at hus
    rcases List.mem_map.mp hus with ⟨_, _, rfl⟩; exact syndromeDecode_length_le _
  have hdec_each_lt : ∀ us ∈ decodedSubs, ∀ u ∈ us, u < W₁ := by
    intro us hus u hu; dsimp only [decodedSubs, decodeAllSubblocks] at hus
    rcases List.mem_map.mp hus with ⟨_, _, rfl⟩; exact syndromeDecode_lt_W1 _ u hu
  have hDecSubsL : (listBitEnc (listBitEnc natEnc) decodedSubs).length ≤ 10 * Kbase :=
    le_trans (br2_decodedSubs_len_le hR₂ hR₃ hWloc hW1Wloc hTlen) (Nat.mul_le_mul_left 10 hR3Wloc_K)
  have hblk_cm := chunkLinear_length_of_mul (c := q) (r := numW2) hq_pos decodedSubs hdec_len
  let decodedBlocks := chunkLinear q decodedSubs
  have hBlksL : (listBitEnc (listBitEnc (listBitEnc natEnc)) decodedBlocks).length ≤ 40 * Kbase := by
    have h1 := listBitEnc_chunkLinear_length_le (listBitEnc natEnc) q decodedSubs
    have hlen_le : decodedSubs.length ≤ Kbase := by
      rw [hdec_len, ← hLdiv]; have : numW1 ≤ (numW1 + 1) * S := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hS1); omega
    dsimp only [decodedBlocks]; clear * - h1 hDecSubsL hlen_le; omega
  let trueCounts := sliceBlockCounts ((j0, numW2), piBnd)
  let flags := flagRangeFromSorted ((j0, numW2), F)
  have hCntsElemW : ∀ x ∈ trueCounts, (natEnc x).length ≤ W :=
    sliceBlockCounts_mem_natEnc_le j0 numW2 W piBnd hPiElemW
  have hCntsL : (listBitEnc natEnc trueCounts).length ≤ 4 * Kbase := by
    have h1 := br2_listBitEnc_nat_le trueCounts W hCntsElemW
    have hlen := sliceBlockCounts_length_le j0 numW2 piBnd
    have h2 : piBnd.length * (2 * W + 2) ≤ 4 * ((piBnd.length + F.length + 1) * W) := by
      calc _ ≤ (piBnd.length + F.length + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * ((piBnd.length + F.length + 1) * W) := by ring
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen) (le_trans h2 (Nat.mul_le_mul_left 4 hPiF_K)))
  have hFlgsL : (listBitEnc boolBitEnc flags).length ≤ 4 * Kbase := by
    rw [br2_listBitEnc_bool_len]; dsimp only [flags]
    rw [flagRangeFromSorted_spec hFpw, List.length_map, List.length_range]
    have : numW2 ≤ (numW2 + 1) * W := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hW); omega
  let st0 : W2ScanState := (((W₁, W₂), clipN), (X, prev))
  have hSt0L : (w2ScanStateEnc st0).length ≤ 40 * W := by
    have h1 : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 : (pairBitEnc nat2Enc natEnc ((W₁, W₂), clipN)).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h3 : (nat2Enc (X, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    rw [pairBitEnc_length]; dsimp only [st0]; omega
  let blks := decodedBlocks.zip (trueCounts.zip flags)
  have hBlksRecL : (listBitEnc blkItemEnc blks).length ≤ 100 * Kbase := by
    have h1 := CompressedConvolution.listBitEnc_zip_length_le (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc) decodedBlocks (trueCounts.zip flags)
    have h2 := CompressedConvolution.listBitEnc_zip_length_le natEnc boolBitEnc trueCounts flags
    dsimp only [blks, blkItemEnc]; clear * - h1 h2 hBlksL hCntsL hFlgsL; omega
  have hBlks_len_le : blks.length ≤ numW2 := by
    dsimp only [blks]; rw [List.length_zip, hblk_cm.1]; exact Nat.min_le_left _ _
  have hBlks_valid : ∀ blk ∈ blks,
      blk.1.length = q ∧ (∀ us ∈ blk.1, us.length ≤ R₃ ∧ ∀ u ∈ us, u < W₁) ∧
      blk.1.flatten.length ≤ W₂ ∧ (natEnc blk.2.1).length ≤ W := by
    intro blk hblk
    have h1 := List.of_mem_zip hblk; have h2 := List.of_mem_zip h1.2
    have hbl_len : blk.1.length = q := hblk_cm.2.1 blk.1 h1.1
    have hbl_sub : ∀ us ∈ blk.1, us.length ≤ R₃ ∧ ∀ u ∈ us, u < W₁ := by
      intro us hus
      rcases List.getElem_of_mem h1.1 with ⟨k, hk, hget⟩
      have hk_n : k < numW2 := by rwa [hblk_cm.1] at hk
      have hgd : blk.1 = decodedBlocks.getD k [] := by
        rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
      rw [hgd, hblk_cm.2.2 k hk_n] at hus
      have hus' : us ∈ decodedSubs := List.mem_of_mem_drop (List.mem_of_mem_take hus)
      exact ⟨hdec_each_len us hus', hdec_each_lt us hus'⟩
    have hflat_le : blk.1.flatten.length ≤ W₂ := by
      have hgen : ∀ ss : List (List ℕ), (∀ us ∈ ss, us.length ≤ R₃) → ss.flatten.length ≤ ss.length * R₃ := by
        intro ss; induction ss with
        | nil => intro _; simp
        | cons us rest ih =>
          intro h; simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have := h us (List.mem_cons_self ..); have := ih (fun v hv => h v (List.mem_cons_of_mem us hv)); omega
      exact le_trans (hgen blk.1 (fun us hus => (hbl_sub us hus).1)) (by rw [hbl_len]; exact hqR3Le)
    exact ⟨hbl_len, hbl_sub, hflat_le, hCntsElemW blk.2.1 h2.1⟩
  have hScanMeta : ∀ (bs : List (List (List ℕ) × (ℕ × Bool))) (base pr : ℕ),
      base + bs.length * W₂ ≤ X + L → (natEnc pr).length ≤ W →
      (∀ blk ∈ bs, blk.1.length = q ∧ (∀ us ∈ blk.1, us.length ≤ R₃ ∧ ∀ u ∈ us, u < W₁) ∧
        blk.1.flatten.length ≤ W₂ ∧ (natEnc blk.2.1).length ≤ W) →
      let st : W2ScanState := (((W₁, W₂), clipN), (base, pr))
      let res := listScanRev w2StepFn st bs
      let nAks := (bs.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length
      res.1.1 = ((W₁, W₂), clipN) ∧ res.1.2.1 = base + bs.length * W₂ ∧ (natEnc res.1.2.2).length ≤ W ∧
      (listBitEnc natEnc res.2).length ≤
        8 * (bs.length * (W + (q * R₃ + 1) * Wloc) + nAks * ((W₂ + 1) * Wloc)) ∧
      PrimeCounting.listScanTime w2ScanStateEnc blkItemEnc natEnc w2StepFn (tmW2Step M).timeOf st bs ≤
        bs.length * (3 * C0 * (W + (q + q * R₃ + 1) * Wloc)) + nAks * (3 * C0 * Tblk) ∧
      PrimeCounting.listScanSpace w2ScanStateEnc blkItemEnc natEnc w2StepFn (tmW2Step M).spaceOf st bs ≤
        2 * C0 * (W + (q + q * R₃ + 1) * Wloc + Sblk) := by
    intro bs; induction bs with
    | nil =>
      intro base pr hbd hpr _
      simp only [List.length_nil, zero_mul, add_zero] at hbd
      simp only [listScanRev, List.length_nil, zero_mul, add_zero, List.filter_nil,
        PrimeCounting.listScanTime, PrimeCounting.listScanSpace, listBitEnc]
      have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono hbd) (by omega)
      have hStL : (w2ScanStateEnc (((W₁, W₂), clipN), (base, pr))).length ≤ 40 * W := by
        have h1 : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
        have h2 : (pairBitEnc nat2Enc natEnc ((W₁, W₂), clipN)).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only; omega
        have h3 : (nat2Enc (base, pr)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
        rw [pairBitEnc_length]; dsimp only; omega
      have hW_C : 10 ^ 9 * W ≤ C0 * W := Nat.mul_le_mul_right W (by dsimp only [C0]; omega)
      have hW_tot : C0 * W ≤ 2 * C0 * (W + (q + q * R₃ + 1) * Wloc + Sblk) :=
        Nat.mul_le_mul (by omega) (by omega)
      refine ⟨trivial, trivial, hpr, Nat.zero_le _, Nat.zero_le _, ?_⟩
      clear * - hStL hW hW_C hW_tot; omega
    | cons blk rest ih =>
      intro base pr hbd hpr hall
      have hblk := hall blk (List.mem_cons_self ..)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hbd
      have hEndW : (natEnc (base + W₂)).length + 1 ≤ W := by
        have := natEnc_length_mono (by omega : base + W₂ ≤ X + L); omega
      have hBaseW : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (by omega : base ≤ X + L)) (by omega)
      let st : W2ScanState := (((W₁, W₂), clipN), (base, pr))
      let offs := certifyW2GetOffs ((W₁, W₂), (base, blk))
      let clipped := clipLocalOffsets (((base, W₂), clipN), offs)
      let enc := encodeLocalOffsets ((base, pr), clipped)
      have hOffsLt : ∀ r ∈ offs, r < W₂ := by
        intro r hr; unfold offs certifyW2GetOffs at hr; dsimp only at hr
        split_ifs at hr
        · exact (mem_aksOffsetsInBlock.mp hr).1
        · have := flattenSubblockOffsets_lt W₁ blk.1 (fun us hus => (hblk.2.1 us hus).2) r hr
          rw [hblk.1, hqW1] at this; exact this
        · exact (mem_aksOffsetsInBlock.mp hr).1
      have hClipW' : ∀ x ∈ clipped, (natEnc x).length ≤ Wloc ∧ (natEnc (base + x)).length ≤ W := fun x hx =>
        have hx' := hOffsLt x (clipLocalOffsets_mem hx)
        ⟨le_trans (natEnc_length_mono (le_of_lt hx')) hW2Wloc,
         le_trans (natEnc_length_mono (by omega : base + x ≤ base + W₂)) (by omega)⟩
      have hEncOut := br2_encodeLocalOffsets_out_bounds hWloc hWW hpr hClipW'
      have hEnc1W : (natEnc enc.1).length ≤ W := hEncOut.1
      have hrec := ih (base + W₂) enc.1 (by omega) hEnc1W (fun b hb => hall b (List.mem_cons_of_mem blk hb))
      have hflat_qR3 : blk.1.flatten.length ≤ q * R₃ := by
        have hgen : ∀ ss : List (List ℕ), (∀ us ∈ ss, us.length ≤ R₃) → ss.flatten.length ≤ ss.length * R₃ := by
          intro ss; induction ss with
          | nil => intro _; simp
          | cons us rt ih' =>
            intro h; simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
            have := h us (List.mem_cons_self ..); have := ih' (fun v hv => h v (List.mem_cons_of_mem us hv)); omega
        have := hgen blk.1 (fun us hus => (hblk.2.1 us hus).1); rwa [hblk.1] at this
      have hst := hCw2 W₁ W₂ clipN base pr blk.2.1 W Wloc blk.2.2 blk.1
        hWloc hWW hW1Wloc hW2Wloc hClipW hEndW hpr hblk.2.2.2 (hblk.1.symm ▸ hqW1)
        (fun us hus => (hblk.2.1 us hus).2) hblk.2.2.1
      dsimp only at hst
      have hCw2_le : Cw2 ≤ C0 := by dsimp only [C0]; omega
      let needs := w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2
      have hKlin_le : W + (blk.1.length + blk.1.flatten.length + 1) * Wloc ≤ W + (q + q * R₃ + 1) * Wloc := by
        rw [hblk.1]; exact Nat.add_le_add_left (Nat.mul_le_mul_right Wloc (by omega)) W
      have hOffsLen : offs.length ≤ if needs then W₂ else q * R₃ := by
        have hflatLen := flattenSubblockOffsets_length_eq W₁ blk.1
        have haksLen : (aksOffsetsInBlock (base, W₂)).length ≤ W₂ := by
          unfold aksOffsetsInBlock; exact le_trans (List.length_filter_le _ _) (by simp)
        unfold offs certifyW2GetOffs; dsimp only
        cases hf : blk.2.2 with
        | true => simp [needs, w2BlockNeedsAks, hf, haksLen]
        | false =>
          by_cases he : (flattenSubblockOffsets (W₁, blk.1)).length = blk.2.1
          · have hneed : needs = false := by simp [needs, w2BlockNeedsAks, hf, he]
            rw [hneed, decide_eq_true he]; simp only [↓reduceIte, Bool.false_eq_true]
            rw [hflatLen]; exact hflat_qR3
          · simp [needs, w2BlockNeedsAks, hf, he, haksLen]
      have hEmitL : (listBitEnc natEnc enc.2.reverse).length ≤
          8 * (W + (q * R₃ + 1) * Wloc + if needs then (W₂ + 1) * Wloc else 0) := by
        rw [PrimeCounting.listBitEnc_reverse_length]
        have hClipLen : clipped.length ≤ offs.length := clipLocalOffsets_length_le _
        have hEnc2L : (listBitEnc natEnc enc.2).length ≤ 8 * (W + (offs.length + 1) * Wloc) :=
          le_trans hEncOut.2 (Nat.mul_le_mul_left 8 (by
            have := Nat.mul_le_mul_right Wloc (Nat.add_le_add_right hClipLen 1); omega))
        have h1 : (offs.length + 1) * Wloc ≤ (q * R₃ + 1) * Wloc + if needs then (W₂ + 1) * Wloc else 0 := by
          cases hn : needs with
          | true =>
            simp only [hn, ↓reduceIte] at hOffsLen ⊢
            have := Nat.mul_le_mul_right Wloc (Nat.add_le_add_right hOffsLen 1); omega
          | false =>
            simp only [hn, Bool.false_eq_true, ↓reduceIte] at hOffsLen ⊢
            exact Nat.mul_le_mul_right Wloc (Nat.add_le_add_right hOffsLen 1)
        exact le_trans hEnc2L (Nat.mul_le_mul_left 8 (by omega))
      have hSt1L : (w2ScanStateEnc st).length ≤ 40 * W := by
        have h1 : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
        have h2 : (pairBitEnc nat2Enc natEnc ((W₁, W₂), clipN)).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only; omega
        have h3 : (nat2Enc (base, pr)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
        rw [pairBitEnc_length]; dsimp only [st]; omega
      have hSt2L : (w2ScanStateEnc (((W₁, W₂), clipN), (base + W₂, enc.1))).length ≤ 40 * W := by
        have h1 : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
        have h2 : (pairBitEnc nat2Enc natEnc ((W₁, W₂), clipN)).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only; omega
        have h3 : (nat2Enc (base + W₂, enc.1)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
        rw [pairBitEnc_length]; dsimp only; omega
      have hBlkL : (blkItemEnc blk).length ≤ 30 * (W + (q + q * R₃ + 1) * Wloc) := by
        have hgen : ∀ ss : List (List ℕ), (∀ us ∈ ss, ∀ u ∈ us, u < W₁) →
            (listBitEnc (listBitEnc natEnc) ss).length ≤ (ss.length + ss.flatten.length) * (4 * Wloc + 4) := by
          intro ss; induction ss with
          | nil => intro _; simp [listBitEnc]
          | cons us rt ih' =>
            intro hlt
            have husL := br2_listBitEnc_nat_le us Wloc (fun u hu => le_trans (natEnc_length_mono (le_of_lt (hlt us (List.mem_cons_self ..) u hu))) hW1Wloc)
            have hrc := ih' (fun v hv => hlt v (List.mem_cons_of_mem us hv))
            rw [br2_listBitEnc_cons_len, List.length_cons, List.flatten_cons, List.length_append]
            have hr : (rt.length + 1 + (us.length + rt.flatten.length)) * (4 * Wloc + 4) =
                (1 + us.length) * (4 * Wloc + 4) + (rt.length + rt.flatten.length) * (4 * Wloc + 4) := by ring
            have h1 : 2 * (us.length * (2 * Wloc + 2)) + 2 ≤ (1 + us.length) * (4 * Wloc + 4) := by
              have : 2 * (us.length * (2 * Wloc + 2)) = us.length * (4 * Wloc + 4) := by ring
              have : (1 + us.length) * (4 * Wloc + 4) = (4 * Wloc + 4) + us.length * (4 * Wloc + 4) := by ring
              omega
            clear * - husL hrc hr h1; omega
        have hSuL : (listBitEnc (listBitEnc natEnc) blk.1).length ≤ 10 * ((q + q * R₃ + 1) * Wloc) := by
          have h1 := hgen blk.1 (fun us hus => (hblk.2.1 us hus).2)
          rw [hblk.1] at h1
          calc _ ≤ (q + q * R₃ + 1) * (10 * Wloc) := le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
            _ = 10 * ((q + q * R₃ + 1) * Wloc) := by ring
        have hCFL : (pairBitEnc natEnc boolBitEnc blk.2).length ≤ 5 * W := by
          rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; have := hblk.2.2.2; clear * - this hW; omega
        rw [pairBitEnc_length]; clear * - hSuL hCFL hW; omega
      dsimp only at hrec ⊢
      simp only [listScanRev, w2StepFn, List.length_cons, List.filter_cons,
        PrimeCounting.listScanTime, PrimeCounting.listScanSpace]
      have hbase_assoc : base + W₂ + rest.length * W₂ = base + (rest.length + 1) * W₂ := by ring
      refine ⟨hrec.1, by rw [← hbase_assoc]; exact hrec.2.1, hrec.2.2.1, ?_, ?_, ?_⟩
      · rw [listBitEnc_append, List.length_append]
        have hrec_l := hrec.2.2.2.1
        cases hn : needs with
        | true =>
          simp only [hn, ↓reduceIte] at hEmitL
          simp only [needs] at hn; rw [hn]; simp only [List.length_cons, ↓reduceIte]
          have hr1 : 8 * ((rest.length + 1) * (W + (q * R₃ + 1) * Wloc) +
              ((rest.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length + 1) * ((W₂ + 1) * Wloc)) =
              8 * (rest.length * (W + (q * R₃ + 1) * Wloc) +
                (rest.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length * ((W₂ + 1) * Wloc)) +
              8 * (W + (q * R₃ + 1) * Wloc + (W₂ + 1) * Wloc) := by ring
          rw [hr1]; exact Nat.add_le_add hrec_l hEmitL
        | false =>
          simp only [hn, Bool.false_eq_true, ↓reduceIte, add_zero] at hEmitL
          simp only [needs] at hn; rw [hn]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hr1 : 8 * ((rest.length + 1) * (W + (q * R₃ + 1) * Wloc) +
              (rest.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length * ((W₂ + 1) * Wloc)) =
              8 * (rest.length * (W + (q * R₃ + 1) * Wloc) +
                (rest.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length * ((W₂ + 1) * Wloc)) +
              8 * (W + (q * R₃ + 1) * Wloc) := by ring
          rw [hr1]; exact Nat.add_le_add hrec_l hEmitL
      · have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
        have hW2loc_T : (W₂ + 1) * Wloc ≤ Tblk :=
          le_trans (Nat.mul_le_mul_left _ (le_trans hWW hW27)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have hStepC : 10 ^ 9 * (W + (q + q * R₃ + 1) * Wloc) ≤ C0 * (W + (q + q * R₃ + 1) * Wloc) :=
          Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
        have hTblkC : 10 ^ 9 * Tblk ≤ C0 * Tblk := Nat.mul_le_mul_right Tblk (by dsimp only [C0]; omega)
        have hqr3_le : (q * R₃ + 1) * Wloc ≤ (q + q * R₃ + 1) * Wloc := Nat.mul_le_mul_right Wloc (by omega)
        cases hn : needs with
        | true =>
          simp only [hn, ↓reduceIte] at hEmitL
          simp only [needs] at hn; rw [hn]; simp only [List.length_cons, ↓reduceIte]
          simp only [hn, ↓reduceIte] at hst
          have hst_t : (tmW2Step M).timeOf (st, blk) ≤ C0 * (W + (q + q * R₃ + 1) * Wloc) + C0 * Tblk := by
            have := le_trans hst.1 (Nat.mul_le_mul hCw2_le (Nat.add_le_add_right hKlin_le Tblk))
            rw [Nat.mul_add] at this; exact this
          have hr : (rest.length + 1) * (3 * C0 * (W + (q + q * R₃ + 1) * Wloc)) +
              ((rest.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length + 1) * (3 * C0 * Tblk) =
              3 * (C0 * (W + (q + q * R₃ + 1) * Wloc)) + 3 * (C0 * Tblk) +
              (rest.length * (3 * C0 * (W + (q + q * R₃ + 1) * Wloc)) +
                (rest.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length * (3 * C0 * Tblk)) := by ring
          rw [hr]
          have hrec_t := hrec.2.2.2.2.1
          dsimp only [st, enc, clipped, offs] at hst_t hrec_t hSt1L hSt2L hEmitL
          clear * - hst_t hrec_t hSt1L hSt2L hBlkL hEmitL hW2loc_T hStepC hTblkC hqr3_le hW; omega
        | false =>
          simp only [hn, Bool.false_eq_true, ↓reduceIte, add_zero] at hEmitL
          simp only [needs] at hn; rw [hn]; simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hn, Bool.false_eq_true, ↓reduceIte, add_zero] at hst
          have hst_t : (tmW2Step M).timeOf (st, blk) ≤ C0 * (W + (q + q * R₃ + 1) * Wloc) :=
            le_trans hst.1 (Nat.mul_le_mul hCw2_le hKlin_le)
          have hr : (rest.length + 1) * (3 * C0 * (W + (q + q * R₃ + 1) * Wloc)) +
              (rest.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length * (3 * C0 * Tblk) =
              3 * (C0 * (W + (q + q * R₃ + 1) * Wloc)) +
              (rest.length * (3 * C0 * (W + (q + q * R₃ + 1) * Wloc)) +
                (rest.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length * (3 * C0 * Tblk)) := by ring
          rw [hr]
          have hrec_t := hrec.2.2.2.2.1
          dsimp only [st, enc, clipped, offs] at hst_t hrec_t hSt1L hSt2L hEmitL
          clear * - hst_t hrec_t hSt1L hSt2L hBlkL hEmitL hStepC hqr3_le hW; omega
      · have hW2loc_S : (W₂ + 1) * Wloc ≤ Sblk := by
          have : (W₂ + 1) * Wloc ≤ (W₂ + 1) * W := Nat.mul_le_mul_left _ hWW
          dsimp only [Sblk]; omega
        have hSall_C : 10 ^ 9 * (W + (q + q * R₃ + 1) * Wloc + Sblk) ≤ C0 * (W + (q + q * R₃ + 1) * Wloc + Sblk) :=
          Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
        have hqr3_le : (q * R₃ + 1) * Wloc ≤ (q + q * R₃ + 1) * Wloc := Nat.mul_le_mul_right Wloc (by omega)
        have hst_s : (tmW2Step M).spaceOf (st, blk) ≤ C0 * (W + (q + q * R₃ + 1) * Wloc + Sblk) := by
          have h1 : (if needs then Sblk else 0) ≤ Sblk := by split_ifs <;> omega
          exact le_trans hst.2 (Nat.mul_le_mul hCw2_le (Nat.add_le_add hKlin_le h1))
        have hEmitL' : (listBitEnc natEnc enc.2.reverse).length ≤ 8 * (W + (q * R₃ + 1) * Wloc + Sblk) := by
          have h1 : (if needs then (W₂ + 1) * Wloc else 0) ≤ Sblk := by split_ifs; exact hW2loc_S; exact Nat.zero_le _
          exact le_trans hEmitL (Nat.mul_le_mul_left 8 (by omega))
        have hr2 : 2 * C0 * (W + (q + q * R₃ + 1) * Wloc + Sblk) = 2 * (C0 * (W + (q + q * R₃ + 1) * Wloc + Sblk)) := by ring
        rw [hr2]
        dsimp only [st, enc, clipped, offs] at hst_s hSt1L hSt2L hEmitL'
        exact max_le (max_le (by clear * - hst_s; omega)
          (by clear * - hSt1L hSt2L hBlkL hEmitL' hSall_C hqr3_le hW; omega)) (hr2 ▸ hrec.2.2.2.2.2)
  have hSM := hScanMeta blks X prev (by have := Nat.mul_le_mul_right W₂ hBlks_len_le; omega) hPrevW hBlks_valid
  dsimp only at hSM
  have hqR3_tot : blks.length * (W + (q + q * R₃ + 1) * Wloc) ≤ 4 * Kbase := by
    have h1 : blks.length * W ≤ (numW2 + 1) * W := Nat.mul_le_mul_right W (by omega)
    have h2 : blks.length * (q * Wloc) ≤ (numW1 + 1) * ((R₃ + 1) * Wloc) := by
      calc blks.length * (q * Wloc) ≤ (numW2 * q) * Wloc := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_right Wloc (Nat.mul_le_mul_right q hBlks_len_le)
        _ = numW1 * Wloc := by rw [hLdiv]
        _ ≤ (numW1 + 1) * ((R₃ + 1) * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_mul_of_pos_left Wloc (Nat.succ_pos _))
    have h3 : blks.length * (q * R₃ * Wloc) ≤ (numW1 + 1) * ((R₃ + 1) * Wloc) := by
      calc blks.length * (q * R₃ * Wloc) = (blks.length * q) * (R₃ * Wloc) := by ring
        _ ≤ (numW2 * q) * (R₃ * Wloc) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right q hBlks_len_le)
        _ = numW1 * (R₃ * Wloc) := by rw [hLdiv]
        _ ≤ (numW1 + 1) * ((R₃ + 1) * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right Wloc (Nat.le_succ _))
    have h4 : blks.length * Wloc ≤ (numW2 + 1) * W := Nat.mul_le_mul (by omega) hWW
    have h5 : blks.length * (W + (q + q * R₃ + 1) * Wloc) =
        blks.length * W + blks.length * (q * Wloc) + blks.length * (q * R₃ * Wloc) + blks.length * Wloc := by ring
    rw [h5]; clear * - h1 h2 h3 h4 hNumW2_K hR3Wloc_K; omega
  have hOneStep_S : W + (q + q * R₃ + 1) * Wloc ≤ 3 * Sblk := by
    have hq_le : q ≤ W₂ := Nat.div_le_self W₂ W₁
    have h1 : q + q * R₃ + 1 ≤ 2 * (W₂ + 1) := by dsimp only [q] at hq_le ⊢; clear * - hq_le hqR3Le; omega
    have h2 : (q + q * R₃ + 1) * Wloc ≤ 2 * ((W₂ + 1) * W) := by
      calc (q + q * R₃ + 1) * Wloc ≤ (2 * (W₂ + 1)) * W := Nat.mul_le_mul h1 hWW
        _ = 2 * ((W₂ + 1) * W) := by ring
    have hW_Sb : W ≤ (W₂ + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
    dsimp only [Sblk]; clear * - h2 hW_Sb; omega
  let res := listScanRev w2StepFn st0 blks
  have hResStL : (w2ScanStateEnc res.1).length ≤ 40 * W := by
    have h1 : res.1.1 = ((W₁, W₂), clipN) := hSM.1
    have h2 : res.1.2.1 = X + blks.length * W₂ := hSM.2.1
    have h3 : (natEnc res.1.2.2).length ≤ W := hSM.2.2.1
    have hEnd : (natEnc (X + blks.length * W₂)).length ≤ W := by
      have hle : blks.length * W₂ ≤ L := le_trans (Nat.mul_le_mul_right W₂ hBlks_len_le) (le_of_eq hnumW2)
      exact le_trans (natEnc_length_mono (by omega : X + blks.length * W₂ ≤ X + L)) (by omega)
    have hA : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have hB : (pairBitEnc nat2Enc natEnc res.1.1).length ≤ 13 * W := by rw [h1, pairBitEnc_length]; dsimp only; omega
    have hC : (nat2Enc res.1.2).length ≤ 5 * W := by rw [pairBitEnc_length, h2]; clear * - hEnd h3 hW; omega
    rw [pairBitEnc_length]; clear * - hB hC hW; omega
  have hRes2L : (listBitEnc natEnc res.2).length ≤ 32 * Kbase + 8 * (numAks * ((W₂ + 1) * Wloc)) := by
    have h1 := hSM.2.2.2.1
    have h2 : blks.length * (W + (q * R₃ + 1) * Wloc) ≤ 4 * Kbase :=
      le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right Wloc (by omega)) W)) hqR3_tot
    have h3 : (blks.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length = numAks := rfl
    rw [h3] at h1
    dsimp only [res, st0]; clear * - h1 h2; omega
  have hRes2L_KS : (listBitEnc natEnc res.2).length ≤ 32 * KS := by
    have h1 : numAks * ((W₂ + 1) * Wloc) ≤ KS := by dsimp only [KS]; omega
    clear * - hRes2L hK_KS h1; omega
  have hRes2L_KT : (listBitEnc natEnc res.2).length ≤ 32 * KT := by
    have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
    have h1 : (W₂ + 1) * Wloc ≤ Tblk :=
      le_trans (Nat.mul_le_mul_left _ (le_trans hWW hW27)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have h2 : numAks * ((W₂ + 1) * Wloc) ≤ numAks * Tblk := Nat.mul_le_mul_left numAks h1
    dsimp only [KT]; clear * - hRes2L h2; omega
  have hScanInL : (pairBitEnc w2ScanStateEnc (listBitEnc blkItemEnc) (st0, blks)).length ≤ 200 * Kbase := by
    rw [pairBitEnc_length]; dsimp only; clear * - hSt0L hBlksRecL hW_K h1_K; omega
  have hScanOutL_KS : (pairBitEnc w2ScanStateEnc (listBitEnc natEnc) res).length ≤ 120 * KS := by
    rw [pairBitEnc_length]; clear * - hResStL hRes2L_KS hW_K hK_KS h1_KS; omega
  have hScanOutL_KT : (pairBitEnc w2ScanStateEnc (listBitEnc natEnc) res).length ≤ 120 * KT := by
    rw [pairBitEnc_length]; clear * - hResStL hRes2L_KT hW_K hK_KT h1_KT; omega
  have hSc_t : (tmListScanStream (tmW2Step M)).timeOf (st0, blks) ≤ 20 * (C0 * KT) := by
    have ht := tmListScanStream_timeOf_le (tmW2Step M) (st0, blks); dsimp only at ht
    have h1 : blks.length * (3 * C0 * (W + (q + q * R₃ + 1) * Wloc)) ≤ 12 * (C0 * KT) := by
      calc blks.length * (3 * C0 * (W + (q + q * R₃ + 1) * Wloc))
          = 3 * (C0 * (blks.length * (W + (q + q * R₃ + 1) * Wloc))) := by ring
        _ ≤ 3 * (C0 * (4 * Kbase)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left C0 hqR3_tot)
        _ = 12 * (C0 * Kbase) := by ring
        _ ≤ 12 * (C0 * KT) := Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left C0 hK_KT)
    have h2 : (blks.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length * (3 * C0 * Tblk) ≤ 3 * (C0 * KT) := by
      have h3 : (blks.filter (fun blk => w2BlockNeedsAks W₁ blk.1 blk.2.1 blk.2.2)).length = numAks := rfl
      rw [h3]
      have h4 : numAks * Tblk ≤ KT := by dsimp only [KT]; omega
      calc numAks * (3 * C0 * Tblk) = 3 * (C0 * (numAks * Tblk)) := by ring
        _ ≤ 3 * (C0 * KT) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left C0 h4)
    have hSM_t := hSM.2.2.2.2.1
    have hKT_C9 : 10 ^ 9 * KT ≤ C0 * KT := Nat.mul_le_mul_right KT (by dsimp only [C0]; omega)
    dsimp only [res, st0] at ht hSt0L hResStL ⊢
    clear * - ht hSM_t h1 h2 hSt0L hBlksRecL hResStL hW_K hK_KT h1_KT hKT_C9; omega
  have hSc_s : (tmListScanStream (tmW2Step M)).spaceOf (st0, blks) ≤ 20 * (C0 * KS) := by
    have hs := tmListScanStream_spaceOf_le (tmW2Step M) (st0, blks); dsimp only at hs
    have hSM_s := hSM.2.2.2.2.2
    have hSblk_KS : Sblk ≤ KS := by dsimp only [KS]; omega
    have h1 : 2 * C0 * (W + (q + q * R₃ + 1) * Wloc + Sblk) ≤ 8 * (C0 * KS) := by
      have ha : W + (q + q * R₃ + 1) * Wloc + Sblk ≤ 4 * KS := by clear * - hOneStep_S hSblk_KS; omega
      calc 2 * C0 * (W + (q + q * R₃ + 1) * Wloc + Sblk) ≤ 2 * C0 * (4 * KS) := Nat.mul_le_mul_left _ ha
        _ = 8 * (C0 * KS) := by ring
    have hKS_C9 : 10 ^ 9 * KS ≤ C0 * KS := Nat.mul_le_mul_right KS (by dsimp only [C0]; omega)
    dsimp only [res, st0] at hs hSt0L hResStL hRes2L_KS ⊢
    clear * - hs hSM_s h1 hSt0L hBlksRecL hResStL hRes2L_KS hW_K hK_KS h1_KS hKS_C9; omega
  have ⟨hF1_t, hF1_s⟩ := br2_fst_ts w2ScanStateEnc (listBitEnc natEnc) res hResStL hRes2L_KS
  have hF1_tT := (br2_fst_ts w2ScanStateEnc (listBitEnc natEnc) res hResStL hRes2L_KT).1
  have ⟨hS1_t, hS1_s⟩ := br2_snd_ts w2ScanStateEnc (listBitEnc natEnc) res hResStL hRes2L_KS
  have hS1_tT := (br2_snd_ts w2ScanStateEnc (listBitEnc natEnc) res hResStL hRes2L_KT).1
  have hStFin_t := (br2_comp_ts _ (TM2Spec.fst w2ScanStateEnc (listBitEnc natEnc)) (st0, blks)
    hSc_t hSc_s hF1_tT hF1_s hScanInL hScanOutL_KT hResStL).1
  have hStFin_s := (br2_comp_ts _ (TM2Spec.fst w2ScanStateEnc (listBitEnc natEnc)) (st0, blks)
    hSc_t hSc_s hF1_tT hF1_s hScanInL hScanOutL_KS hResStL).2
  have hResCfgL : (pairBitEnc nat2Enc natEnc res.1.1).length ≤ 13 * W := by
    have h1 : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    rw [hSM.1, pairBitEnc_length]; dsimp only; clear * - h1 hClipW hW; omega
  have hResEndW : (natEnc res.1.2.1).length ≤ W := by
    rw [hSM.2.1]
    have hle : blks.length * W₂ ≤ L := le_trans (Nat.mul_le_mul_right W₂ hBlks_len_le) (le_of_eq hnumW2)
    exact le_trans (natEnc_length_mono (by omega : X + blks.length * W₂ ≤ X + L)) (by omega)
  have hResPrW : (natEnc res.1.2.2).length ≤ W := hSM.2.2.1
  have hResBPL : (nat2Enc res.1.2).length ≤ 5 * W := by rw [pairBitEnc_length]; clear * - hResEndW hResPrW hW; omega
  have ⟨hBP_t, hBP_s⟩ := br2_comp_ts _ (TM2Spec.snd (pairBitEnc nat2Enc natEnc) nat2Enc) (st0, blks)
    hStFin_t hStFin_s (br2_snd_ts _ nat2Enc res.1 hResCfgL hResBPL).1 (br2_snd_ts _ nat2Enc res.1 hResCfgL hResBPL).2 hScanInL hResStL hResBPL
  have ⟨hPrF_t, hPrF_s⟩ := br2_comp_ts _ (TM2Spec.snd natEnc natEnc) (st0, blks)
    hBP_t hBP_s (br2_snd_ts natEnc natEnc res.1.2 hResEndW hResPrW).1 (br2_snd_ts natEnc natEnc res.1.2 hResEndW hResPrW).2 hScanInL hResBPL hResPrW
  have hG0_t := (br2_comp_ts _ (TM2Spec.snd w2ScanStateEnc (listBitEnc natEnc)) (st0, blks)
    hSc_t hSc_s hS1_tT hS1_s hScanInL hScanOutL_KT hRes2L_KT).1
  have hG0_s := (br2_comp_ts _ (TM2Spec.snd w2ScanStateEnc (listBitEnc natEnc)) (st0, blks)
    hSc_t hSc_s hS1_tT hS1_s hScanInL hScanOutL_KS hRes2L_KS).2
  have hrev := hCrev res.2 trivial; dsimp only at hrev
  have hCrev_le : Crev ≤ C0 := by dsimp only [C0]; omega
  have hrev_t : (tmListReverse natEnc).timeOf res.2 ≤ 33 * (C0 * KT) := by
    have hr : C0 * (33 * KT) = 33 * (C0 * KT) := by ring
    exact le_trans hrev.1 (hr ▸ Nat.mul_le_mul hCrev_le (by clear * - hRes2L_KT h1_KT; omega))
  have hrev_s : (tmListReverse natEnc).spaceOf res.2 ≤ 33 * (C0 * KS) := by
    have hr : C0 * (33 * KS) = 33 * (C0 * KS) := by ring
    exact le_trans hrev.2.1 (hr ▸ Nat.mul_le_mul hCrev_le (by clear * - hRes2L_KS h1_KS; omega))
  have hRevOut_KT : (listBitEnc natEnc res.2.reverse).length ≤ 32 * KT := by rw [PrimeCounting.listBitEnc_reverse_length]; exact hRes2L_KT
  have hRevOut_KS : (listBitEnc natEnc res.2.reverse).length ≤ 32 * KS := by rw [PrimeCounting.listBitEnc_reverse_length]; exact hRes2L_KS
  have hGa_t := (br2_comp_ts _ (tmListReverse natEnc) (st0, blks) hG0_t hG0_s hrev_t hrev_s hScanInL hRes2L_KT hRevOut_KT).1
  have hGa_s := (br2_comp_ts _ (tmListReverse natEnc) (st0, blks) hG0_t hG0_s hrev_t hrev_s hScanInL hRes2L_KS hRevOut_KS).2
  have hAll_t := (br2_pair_ts _ _ (st0, blks) hPrF_t hPrF_s hGa_t hGa_s hScanInL hResPrW hRevOut_KT).1
  have hAll_s := (br2_pair_ts _ _ (st0, blks) hPrF_t hPrF_s hGa_t hGa_s hScanInL hResPrW hRevOut_KS).2.1
  have hKT_C9 : 10 ^ 9 * KT ≤ C0 * KT := Nat.mul_le_mul_right KT (by dsimp only [C0]; omega)
  have hKS_C9 : 10 ^ 9 * KS ≤ C0 * KS := Nat.mul_le_mul_right KS (by dsimp only [C0]; omega)
  have hmT : 10 ^ 4 * C0 * KT = 10 ^ 4 * (C0 * KT) := by ring
  have hmS : 10 ^ 4 * C0 * KS = 10 ^ 4 * (C0 * KS) := by ring
  refine ⟨?_, ?_, ?_⟩
  · change (tmRunBlockScan M).timeOf (st0, blks) ≤ 10 ^ 4 * C0 * KT
    unfold tmRunBlockScan; dsimp only [tmSpecCongr]; rw [hmT]
    exact le_trans hAll_t (by clear * - hW_K hK_KT h1_KT hKT_C9; omega)
  · rw [show Kbase + (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W) + numAks * ((W₂ + 1) * Wloc) = KS by
      dsimp only [KS, Sblk]; ring]
    change (tmRunBlockScan M).spaceOf (st0, blks) ≤ 10 ^ 4 * C0 * KS
    unfold tmRunBlockScan; dsimp only [tmSpecCongr]; rw [hmS]
    exact le_trans hAll_s (by clear * - hW_K hK_KS h1_KS hKS_C9; omega)
  · unfold decodeCertifyInterval prepBlockRecords; dsimp only [inp]; rw [pairBitEnc_length]; dsimp only
    change 2 * (natEnc res.1.2.2).length + 2 + (listBitEnc natEnc res.2.reverse).length ≤ _
    rw [PrimeCounting.listBitEnc_reverse_length]; clear * - hResPrW hRes2L hW_K h1_K; omega

attribute [irreducible] tmRunBlockScan

lemma tmDecodeCertifyInterval_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (X L W₁ W₂ R₂ R₃ P clipN prev W Wloc : ℕ) (T : List Bool) (F piBnd : List ℕ),
      1 ≤ R₂ → 1 ≤ R₃ → 1 ≤ W₁ → W₁ ∣ W₂ → 1 ≤ W₂ → W₂ ∣ X → W₂ ∣ L →
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc P).length ≤ R₂ + 1 → (natEnc W₁).length ≤ R₂ + 1 →
      (natEnc W₁).length ≤ Wloc → (natEnc W₂).length ≤ Wloc →
      R₂ + R₃ + 1 ≤ W →
      (natEnc (X + L)).length + 1 ≤ W →
      (natEnc clipN).length ≤ W →
      (natEnc prev).length ≤ W →
      (natEnc piBnd.length).length + 1 ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) →
      F.Pairwise (· < ·) →
      (∀ x ∈ F, (natEnc x).length ≤ W) →
      T.length = (L / W₁) * (2 * R₂ * R₃) →
      X / W₂ + L / W₂ ≤ piBnd.length →
      (W₂ / W₁) * R₃ ≤ W₂ →
      let inp : DecodeIntervalInput := ((((X, L), (W₁, W₂)), ((R₂, R₃), (P, clipN))), ((T, F), (piBnd, prev)))
      let numAks := aksRepairCount inp
      let Kbase := (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1) + (R₃ + 1) * Wloc) +
        (L / W₂ + 1) * W + (piBnd.length + F.length + 1) * W + W ^ 2
      (tmDecodeCertifyInterval M).timeOf inp ≤
        C * ((L / W₁ + 1) * (R₂ + R₃ + 1) ^ 7 + Kbase + mulTimeBound M (2 * W) +
          numAks * ((W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1))) ∧
      (tmDecodeCertifyInterval M).spaceOf inp ≤
        C * (Kbase + (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W) + numAks * ((W₂ + 1) * Wloc)) := by
  obtain ⟨Cp, hCp⟩ := tmPrepBlockRecords_bounds M
  obtain ⟨Cr, hCr⟩ := tmRunBlockScan_bounds M
  let C0 := Cp + Cr + 10 ^ 5
  refine ⟨100 * C0, fun X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
      hR₂ hR₃ hW₁_pos hW₁_dvd_W₂ hW₂_pos hW₂_dvd_X hW₂_dvd_L hWloc hWW
      hPl hW1R2 hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiLenW hPiElemW hFpw hFElemW
      hTlen hPiLen hqR3Le => ?_⟩
  intro inp numAks Kbase
  let Tblk := (W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1)
  let Sblk := (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W)
  let KT := (L / W₁ + 1) * (R₂ + R₃ + 1) ^ 7 + Kbase + mulTimeBound M (2 * W) + numAks * Tblk
  let KS := Kbase + Sblk + numAks * ((W₂ + 1) * Wloc)
  have hW : 1 ≤ W := le_trans hWloc hWW
  have hW_K : W ≤ Kbase := le_trans (by nlinarith : W ≤ W ^ 2) (by dsimp only [Kbase]; omega)
  have h1_K : 1 ≤ Kbase := le_trans hW hW_K
  have hK_KT : Kbase ≤ KT := by dsimp only [KT]; omega
  have hK_KS : Kbase ≤ KS := by dsimp only [KS]; omega
  have h1_KT : 1 ≤ KT := le_trans h1_K hK_KT
  have h1_KS : 1 ≤ KS := le_trans h1_K hK_KS
  have hInL := (br2_decodeInp_lens hWloc hWW hPl hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiElemW hFElemW hTlen).2.2.2.2.2.2.2.2.2
  have hS1 : 1 ≤ (R₂ + 1) * (R₃ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hS_K : (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1)) ≤ Kbase := by
    have := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_right ((R₂ + 1) * (R₃ + 1)) ((R₃ + 1) * Wloc))
    dsimp only [Kbase]; omega
  have hR3Wloc_K : (L / W₁ + 1) * ((R₃ + 1) * Wloc) ≤ Kbase := by
    have := Nat.mul_le_mul_left (L / W₁ + 1) (Nat.le_add_left ((R₃ + 1) * Wloc) ((R₂ + 1) * (R₃ + 1)))
    dsimp only [Kbase]; omega
  have hNumW2_K : (L / W₂ + 1) * W ≤ Kbase := by dsimp only [Kbase]; omega
  have hPiF_K : (piBnd.length + F.length + 1) * W ≤ Kbase := by dsimp only [Kbase]; omega
  have hXW : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by omega)
  have hW1W : (natEnc W₁).length ≤ W := le_trans hW1Wloc hWW
  have hW2W : (natEnc W₂).length ≤ W := le_trans hW2Wloc hWW
  have hPrepOutL : (pairBitEnc w2ScanStateEnc (listBitEnc blkItemEnc) (prepBlockRecords inp)).length ≤ 200 * Kbase := by
    unfold prepBlockRecords; dsimp only [inp]
    have hSt0L : (w2ScanStateEnc (((W₁, W₂), clipN), (X, prev))).length ≤ 40 * W := by
      have h1 : (nat2Enc (W₁, W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
      have h2 : (pairBitEnc nat2Enc natEnc ((W₁, W₂), clipN)).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only; omega
      have h3 : (nat2Enc (X, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
      rw [pairBitEnc_length]; dsimp only; omega
    have hBlksL : (listBitEnc (listBitEnc (listBitEnc natEnc)) (chunkLinear (W₂ / W₁) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)))).length ≤ 40 * Kbase := by
      have h1 := listBitEnc_chunkLinear_length_le (listBitEnc natEnc) (W₂ / W₁) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T))
      have h2 : (listBitEnc (listBitEnc natEnc) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T))).length ≤ 10 * Kbase :=
        le_trans (br2_decodedSubs_len_le hR₂ hR₃ hWloc hW1Wloc hTlen) (Nat.mul_le_mul_left 10 hR3Wloc_K)
      have h3 : (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)).length ≤ Kbase := by
        have hB1_pos : 0 < 2 * R₂ * R₃ := by positivity
        dsimp only [decodeAllSubblocks]
        rw [List.length_map, (chunkLinear_length_of_mul (c := 2 * R₂ * R₃) (r := L / W₁) hB1_pos T hTlen).1]
        have : L / W₁ ≤ (L / W₁ + 1) * ((R₂ + 1) * (R₃ + 1)) := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hS1); omega
      clear * - h1 h2 h3; omega
    have hCntsL : (listBitEnc natEnc (sliceBlockCounts ((X / W₂, L / W₂), piBnd))).length ≤ 4 * Kbase := by
      have h1 := br2_listBitEnc_nat_le (sliceBlockCounts ((X / W₂, L / W₂), piBnd)) W
        (sliceBlockCounts_mem_natEnc_le (X / W₂) (L / W₂) W piBnd hPiElemW)
      have hlen := sliceBlockCounts_length_le (X / W₂) (L / W₂) piBnd
      have h2 : piBnd.length * (2 * W + 2) ≤ 4 * ((piBnd.length + F.length + 1) * W) := by
        calc _ ≤ (piBnd.length + F.length + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ = 4 * ((piBnd.length + F.length + 1) * W) := by ring
      exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen) (le_trans h2 (Nat.mul_le_mul_left 4 hPiF_K)))
    have hFlgsL : (listBitEnc boolBitEnc (flagRangeFromSorted ((X / W₂, L / W₂), F))).length ≤ 4 * Kbase := by
      rw [br2_listBitEnc_bool_len, flagRangeFromSorted_spec hFpw, List.length_map, List.length_range]
      have : L / W₂ ≤ (L / W₂ + 1) * W := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hW); omega
    have hBlksRecL : (listBitEnc blkItemEnc ((chunkLinear (W₂ / W₁) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T))).zip
        ((sliceBlockCounts ((X / W₂, L / W₂), piBnd)).zip (flagRangeFromSorted ((X / W₂, L / W₂), F))))).length ≤ 100 * Kbase := by
      have h1 := CompressedConvolution.listBitEnc_zip_length_le (listBitEnc (listBitEnc natEnc)) (pairBitEnc natEnc boolBitEnc)
        (chunkLinear (W₂ / W₁) (decodeAllSubblocks (((R₂, R₃), (W₁, P)), T)))
        ((sliceBlockCounts ((X / W₂, L / W₂), piBnd)).zip (flagRangeFromSorted ((X / W₂, L / W₂), F)))
      have h2 := CompressedConvolution.listBitEnc_zip_length_le natEnc boolBitEnc
        (sliceBlockCounts ((X / W₂, L / W₂), piBnd)) (flagRangeFromSorted ((X / W₂, L / W₂), F))
      dsimp only [blkItemEnc]; clear * - h1 h2 hBlksL hCntsL hFlgsL; omega
    rw [pairBitEnc_length]; dsimp only; clear * - hSt0L hBlksRecL hW_K h1_K; omega
  have hp := hCp X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hR₂ hR₃ hWloc hWW hPl hW1R2 hW1Wloc hW2Wloc hR23W hXLW hClipW hPrevW hPiLenW hPiElemW hFpw hFElemW hTlen hPiLen
  dsimp only at hp
  have hr := hCr X L W₁ W₂ R₂ R₃ P clipN prev W Wloc T F piBnd
    hR₂ hR₃ hW₁_pos hW₁_dvd_W₂ hW₂_pos hW₂_dvd_X hW₂_dvd_L hWloc hWW
    hW1Wloc hW2Wloc hXLW hClipW hPrevW hPiElemW hFpw hTlen hqR3Le
  dsimp only at hr
  have hCp_le : Cp ≤ C0 := by dsimp only [C0]; omega
  have hCr_le : Cr ≤ C0 := by dsimp only [C0]; omega
  have hp_t : (tmPrepBlockRecords M).timeOf inp ≤ C0 * KT :=
    le_trans hp.1 (Nat.mul_le_mul hCp_le (by dsimp only [KT]; omega))
  have hp_s : (tmPrepBlockRecords M).spaceOf inp ≤ C0 * KS :=
    le_trans hp.2 (Nat.mul_le_mul hCp_le (by dsimp only [KS, Sblk]; omega))
  have hr_t : (tmRunBlockScan M).timeOf (prepBlockRecords inp) ≤ C0 * KT :=
    le_trans hr.1 (Nat.mul_le_mul hCr_le (by dsimp only [KT, Tblk, numAks, inp]; omega))
  have hr_s : (tmRunBlockScan M).spaceOf (prepBlockRecords inp) ≤ C0 * KS :=
    le_trans hr.2.1 (Nat.mul_le_mul hCr_le (by dsimp only [KS, Sblk, numAks, inp]; omega))
  have hOutL_KT : (pairBitEnc natEnc (listBitEnc natEnc) (decodeCertifyInterval inp)).length ≤ 36 * KT := by
    have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
    have h1 : (W₂ + 1) * Wloc ≤ Tblk :=
      le_trans (Nat.mul_le_mul_left _ (le_trans hWW hW27)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have h2 : numAks * ((W₂ + 1) * Wloc) ≤ numAks * Tblk := Nat.mul_le_mul_left numAks h1
    exact le_trans hr.2.2 (Nat.mul_le_mul_left 36 (by dsimp only [KT, numAks, inp] at h2 ⊢; omega))
  have hOutL_KS : (pairBitEnc natEnc (listBitEnc natEnc) (decodeCertifyInterval inp)).length ≤ 36 * KS :=
    le_trans hr.2.2 (Nat.mul_le_mul_left 36 (by dsimp only [KS, numAks, inp]; omega))
  have hAll_t := (br2_comp_ts (tmPrepBlockRecords M) (tmRunBlockScan M) inp hp_t hp_s hr_t hr_s hInL hPrepOutL hOutL_KT).1
  have hAll_s := (br2_comp_ts (tmPrepBlockRecords M) (tmRunBlockScan M) inp hp_t hp_s hr_t hr_s hInL hPrepOutL hOutL_KS).2
  have hKT_C5 : 10 ^ 5 * KT ≤ C0 * KT := Nat.mul_le_mul_right KT (by dsimp only [C0]; omega)
  have hKS_C5 : 10 ^ 5 * KS ≤ C0 * KS := Nat.mul_le_mul_right KS (by dsimp only [C0]; omega)
  have hmT : 100 * C0 * KT = 100 * (C0 * KT) := by ring
  have hmS : 100 * C0 * KS = 100 * (C0 * KS) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmDecodeCertifyInterval; dsimp only [tmSpecCongr]; rw [hmT]
    exact le_trans hAll_t (by clear * - hK_KT h1_KT hKT_C5; omega)
  · rw [show Kbase + (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W) + numAks * ((W₂ + 1) * Wloc) = KS by
      dsimp only [KS, Sblk]; ring]
    unfold tmDecodeCertifyInterval; dsimp only [tmSpecCongr]; rw [hmS]
    exact le_trans hAll_s (by clear * - hK_KS h1_KS hKS_C5; omega)

attribute [irreducible] tmDecodeCertifyInterval

/-! ## Section 7: Selberg Sieve Crowded-Block Bound (`crowdedW2Blocks_card_le`) -/

/-- Bounds the number of crowded `W₂`-blocks in `[X, X + L)` via `PrimeMTM.selberg_prime_crowding`
at threshold `k = R₃ + 1`. -/
theorem crowdedW2Blocks_card_le :
    ∃ (W₀ : ℕ) (C₀ : ℝ), 256 ≤ W₀ ∧ 0 < C₀ ∧
    ∃ N₀ : ℕ, ∀ (n X L W₁ W₂ R₃ : ℕ),
      N₀ ≤ n → Squarefree W₁ → W₀ ≤ W₁ → (W₁ : ℝ) ≤ Real.log n / 12 → W₁ ∣ n →
      W₁ ∣ W₂ → 1 ≤ W₂ → W₂ ∣ X → W₂ ∣ L →
      Real.sqrt n ≤ (X : ℝ) → X + L ≤ n →
      ((R₃ + 1 : ℕ) : ℝ) ≤ Real.sqrt W₁ / 2 →
      ((crowdedW2Blocks X L W₁ W₂ R₃).card : ℝ) ≤
        2 * (n : ℝ) / (W₁ : ℝ) * (60 * Real.exp 1 * (W₁ : ℝ) / Real.log n) ^ (R₃ + 1) +
        (W₁ : ℝ) ^ (R₃ + 1) * (n : ℝ) ^ ((2 : ℝ) / 3) * (C₀ * Real.log n) ^ (2 * (R₃ + 1)) := by
  obtain ⟨W₀, C₀, hW₀, hC₀, N₀, hSelb⟩ := PrimeMTM.selberg_prime_crowding
  refine ⟨W₀, C₀, hW₀, hC₀, N₀, fun n X L W₁ W₂ R₃ hn hsq hW1 hW1log hW1n hW1W2 hW2pos hW2X hW2L hXsqrt hXLn hR3le => ?_⟩
  have hselb := hSelb n W₁ (R₃ + 1) hn hsq hW1 hW1log hW1n (Nat.succ_pos R₃) hR3le
  refine le_trans ?_ hselb
  norm_cast
  let q := W₂ / W₁
  have hW1_pos : 0 < W₁ := by omega
  have hqW1 : q * W₁ = W₂ := Nat.div_mul_cancel hW1W2
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_right (by rw [hqW1]; omega)
  have hW1_dvd_X : W₁ ∣ X := dvd_trans hW1W2 hW2X
  have hXdiv : (X / W₁) * W₁ = X := Nat.div_mul_cancel hW1_dvd_X
  have hXdiv_q : X / W₁ = (X / W₂) * q := by
    have h1 : (X / W₂) * q * W₁ = X := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2X]
    calc X / W₁ = ((X / W₂) * q * W₁) / W₁ := by rw [h1]
      _ = (X / W₂) * q := Nat.mul_div_cancel _ hW1_pos
  let S_sub := (Finset.range (n / W₁)).filter (fun j : ℕ =>
    Real.sqrt n ≤ ((j * W₁ : ℕ) : ℝ) ∧
    R₃ + 1 ≤ ((Finset.Ico (j * W₁) ((j + 1) * W₁)).filter Nat.Prime).card)
  -- Each crowded `W₂`-block `k` chooses a crowded `W₁`-subblock `i(k) < q`, mapping injectively to `X / W₁ + k * q + i(k) ∈ S_sub`
  have hex : ∀ k ∈ crowdedW2Blocks X L W₁ W₂ R₃,
      ∃ j ∈ S_sub, j / q = X / W₂ + k := by
    intro k hk
    unfold crowdedW2Blocks at hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hk_lt, i, hi_lt, hcard⟩
    let j := X / W₁ + (k * q + i)
    refine ⟨j, ?_, ?_⟩
    · simp only [S_sub, Finset.mem_filter, Finset.mem_range]
      have hjW1 : j * W₁ = X + (k * q + i) * W₁ := by
        dsimp only [j]; rw [Nat.add_mul, hXdiv]
      have hj1W1 : (j + 1) * W₁ = X + (k * q + i + 1) * W₁ := by
        dsimp only [j]
        have h1 : (X / W₁ + (k * q + i) + 1) * W₁ = (X / W₁) * W₁ + (k * q + i + 1) * W₁ := by ring
        rw [h1, hXdiv]
      have hj_lt : j < n / W₁ := by
        have h1 : (k * q + i + 1) * W₁ ≤ L := by
          have ha : k * q + i + 1 ≤ (k + 1) * q := by
            have : (k + 1) * q = k * q + q := by ring
            dsimp only [q] at *; omega
          have hb : (k + 1) * q ≤ (L / W₂) * q := Nat.mul_le_mul_right q hk_lt
          calc (k * q + i + 1) * W₁ ≤ (L / W₂) * q * W₁ := Nat.mul_le_mul_right W₁ (le_trans ha hb)
            _ = (L / W₂) * W₂ := by rw [mul_assoc, hqW1]
            _ = L := Nat.div_mul_cancel hW2L
        have h2 : (j + 1) * W₁ ≤ n := by rw [hj1W1]; omega
        have h3 : j * W₁ < n := by
          have : (j + 1) * W₁ = j * W₁ + W₁ := by ring
          omega
        exact (Nat.lt_div_iff_mul_lt' hW1n j).mpr (by rw [mul_comm]; exact h3)
      refine ⟨hj_lt, ?_, ?_⟩
      · have hle : (X : ℝ) ≤ ((j * W₁ : ℕ) : ℝ) := by exact_mod_cast (by rw [hjW1]; omega : X ≤ j * W₁)
        linarith
      · have heq : ((Finset.Ico (j * W₁) ((j + 1) * W₁)).filter Nat.Prime).card =
            ((Finset.Ico (X + (k * q + i) * W₁) (X + (k * q + i + 1) * W₁)).filter Nat.Prime).card := by
          rw [hjW1, hj1W1]
        rw [heq]; dsimp only [q]; omega
    · dsimp only [j]; rw [hXdiv_q]
      have h1 : (X / W₂) * q + (k * q + i) = (X / W₂ + k) * q + i := by ring
      rw [h1, mul_comm (X / W₂ + k) q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hi_lt, add_zero]
  classical
  choose f hf_mem hf_div using hex
  refine Finset.card_le_card_of_injOn (fun k => if hk : k ∈ crowdedW2Blocks X L W₁ W₂ R₃ then f k hk else 0) ?_ ?_
  · intro k hk
    have hk' : k ∈ crowdedW2Blocks X L W₁ W₂ R₃ := hk
    change (if hk : k ∈ crowdedW2Blocks X L W₁ W₂ R₃ then f k hk else 0) ∈ (S_sub : Set ℕ)
    simp only [hk', ↓reduceDIte]; exact hf_mem k hk'
  · intro k1 hk1 k2 hk2 heq
    have hk1' : k1 ∈ crowdedW2Blocks X L W₁ W₂ R₃ := hk1
    have hk2' : k2 ∈ crowdedW2Blocks X L W₁ W₂ R₃ := hk2
    dsimp only at heq
    simp only [hk1', hk2', ↓reduceDIte] at heq
    have h1 := hf_div k1 hk1'
    have h2 := hf_div k2 hk2'
    rw [heq] at h1; omega

end PrimeFinTM2.TM2.Main
