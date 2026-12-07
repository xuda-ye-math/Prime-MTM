import PrimeFinTM2.GapEnumeration.GapStreamSyndromeXor
import PrimeFinTM2.SyndromeDecoding.TableFreeSyndromeDecoder
import PrimeFinTM2.PrimalityTesting.AKSMachine
import PrimeFinTM2.PrimeCounting.BatchPrimeCounting
import PrimeFinTM2.GapEnumeration.StreamOutputBridges

/-!
# Block-Repair Building Blocks

Provides the verified `TM2Spec` building blocks of `BlockDecodeCertifyRepair.lean`:

1. **Syndrome Word Packer & Algebraic Bridge**:
   - `bitsToNat`, `bitsToSyndromeWords`, `tmBitsToSyndromeWords`: splits a `B₁ = 2 R₂ R₃`-bit
     subblock syndrome into `2 R₃` LSB-first `R₂`-bit words in `O(B₁ + R₃ R₂²)` time and
     `O(B₁ + R₂)` space.
   - `bitsToSyndromeWords_spec`: proves exact agreement with `PrimeMTM.syndrome` over
     `AdjoinRoot (natToPolyF2 P)`, directly feeding `syndromeDecode_one_sided_weight_certification`.
2. **Block AKS Sweep**:
   - `aksOffsetsInBlock`, `tmAksOffsetsInBlock M`: scans `[base, base + W₂)` with `tmAksIsPrime M`
     and returns the ascending list of local offsets `r < W₂` where `base + r` is prime.
3. **Linear-Scan Boundary-Count Slicer**:
   - `sliceBlockCounts`, `tmSliceBlockCounts`: extracts per-`W₂`-block prime counts
     `π((j₀ + k + 1) W₂ - 1) - π((j₀ + k) W₂ - 1)` from `tmBatchPrimeCount`'s output array `piBnd`.
4. **Linear-Scan Sorted-Flag Indicator**:
   - `flagRangeFromSorted`, `tmFlagRangeFromSorted`: expands a strictly increasing flag list `F`
     into the Boolean indicator `[decide (j₀ + k ∈ F) | k < numW2]` in `O((|F| + numW2 + 1) W)` time.
5. **Local-Offset Flattening & Local-Arithmetic Gap Encoding**:
   - `flattenSubblockOffsets`, `tmFlattenSubblockOffsets`: merges `q` subblock offset lists into
     ascending local `W₂`-offsets `u + r * W₁ < W₂`.
   - `gapEncodeFromPrev`, `encodeLocalOffsets`, `tmEncodeLocalOffsets`: encodes local offsets
     `offs` (`< W₂`) into true prime gaps using only `O(1)` `W`-bit operations per `W₂`-block and
     `O((|offs| + 1) |W₂|)` local-offset operations (avoiding any `O(π(N) log N) = O(N)` blowup!).
-/

open Turing Computability StateTransition Finset BigOperators Polynomial
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.StackProg
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair PrimeFinTM2.TM2.PrimalityTesting

namespace PrimeFinTM2.TM2.Main

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatBitLen tmNatISqrt tmNatDiv tmNatMod
  tmNatDivMod tmNatAdd tmNatSub tmNatEq tmNatLe tmNatLt tmNatMod2 tmRange tmListScanMap
  tmListFlatten tmReplicate tmMergeSortNat tmEvalChannelPhi tmListCons
  tmSyndromeDecode tmAksIsPrime

/-! ## Local Flat Time/Space Combinator Helpers -/

private lemma br_listBitEnc_cons_len {α : Type} (ea : α → List Bool) (x : α) (xs : List α) :
    (listBitEnc ea (x :: xs)).length = 2 * (ea x).length + 2 + (listBitEnc ea xs).length := by
  simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]

lemma natEnc_len_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) : (natEnc n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; rw [natEnc_length_zero]
  | succ k ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [natEnc_length_zero]; exact Nat.zero_le _
    · have hdiv : n / 2 < 2 ^ k := by rw [pow_succ] at h; omega
      have hrec := ih hdiv
      have hlen : (natEnc n).length = (natEnc (n / 2)).length + 1 := by
        have := congrArg List.length (natEnc_cons_div_mod hn0); simpa using this
      omega

private lemma br_natEnc_len_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) : (natEnc n).length ≤ k :=
  natEnc_len_le_of_lt_pow h

private lemma br_comp_ts {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ s₁ t₂ s₂ la lb lc : ℕ}
    (ht₁ : M₁.timeOf a ≤ t₁) (hs₁ : M₁.spaceOf a ≤ s₁)
    (ht₂ : M₂.timeOf (f a) ≤ t₂) (hs₂ : M₂.spaceOf (f a) ≤ s₂)
    (hla : (ea a).length ≤ la) (hlb : (eb (f a)).length ≤ lb)
    (hlc : (ec (g (f a))).length ≤ lc) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 4 * la + 4 * lb + 4 * lc + 18 ∧
    (TM2Spec.comp M₁ M₂).spaceOf a ≤ s₁ + s₂ + 2 * la + 2 * lb + 2 * lc + 6 := by
  refine ⟨?_, ?_⟩
  · rw [tm2Spec_comp_timeOf]; clear * - ht₁ ht₂ hla hlb hlc; omega
  · have hsp := tm2Spec_comp_spaceOf_le M₁ M₂ a
    clear * - hsp hs₁ hs₂ hla hlb hlc; omega

private lemma br_pair_ts {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ s₁ t₂ s₂ la lb lc : ℕ}
    (ht₁ : M₁.timeOf a ≤ t₁) (hs₁ : M₁.spaceOf a ≤ s₁)
    (ht₂ : M₂.timeOf a ≤ t₂) (hs₂ : M₂.spaceOf a ≤ s₂)
    (hla : (ea a).length ≤ la) (hlb : (eb (f a)).length ≤ lb) (hlc : (ec (g a)).length ≤ lc) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 6 * la + 4 * lb + 4 * lc + 22 ∧
    (TM2Spec.pair M₁ M₂).spaceOf a ≤ s₁ + s₂ + 3 * la + 3 * lb + 2 * lc + 8 ∧
    (pairBitEnc eb ec (f a, g a)).length ≤ 2 * lb + lc + 2 := by
  have hp : (pairBitEnc eb ec (f a, g a)).length ≤ 2 * lb + lc + 2 := by
    rw [pairBitEnc_length]; dsimp only; clear * - hlb hlc; omega
  refine ⟨?_, ?_, hp⟩
  · rw [tm2Spec_pair_timeOf]; clear * - ht₁ ht₂ hla hlb hlc; omega
  · have hsp := tm2Spec_pair_spaceOf_le M₁ M₂ a
    clear * - hsp hs₁ hs₂ hla hlb hlc; omega

private lemma br_cond_ts {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (Mp : TM2Spec ea boolBitEnc p) (Mt : TM2Spec ea eb f) (Mf : TM2Spec ea eb g) (a : α)
    {tp sp tb sb la lb : ℕ}
    (htp : Mp.timeOf a ≤ tp) (hsp : Mp.spaceOf a ≤ sp)
    (htb : (if p a then Mt.timeOf a else Mf.timeOf a) ≤ tb)
    (hsb : (if p a then Mt.spaceOf a else Mf.spaceOf a) ≤ sb)
    (hla : (ea a).length ≤ la) (hlb : (eb (if p a then f a else g a)).length ≤ lb) :
    (TM2Spec.cond Mp Mt Mf).timeOf a ≤ 2 * tp + 2 * tb + 8 * la + 6 * lb + 30 ∧
    (TM2Spec.cond Mp Mt Mf).spaceOf a ≤ sp + sb + 4 * la + 3 * lb + 14 := by
  refine ⟨?_, ?_⟩
  · rw [tm2Spec_cond_timeOf]; clear * - htp htb hla hlb; omega
  · have hcs := tm2Spec_cond_spaceOf_le Mp Mt Mf a
    clear * - hcs hsp hsb hla hlb; omega

private lemma br_fst_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β)
    {la lb : ℕ} (hla : (ea p.1).length ≤ la) (hlb : (eb p.2).length ≤ lb) :
    (TM2Spec.fst ea eb).timeOf p ≤ 10 * la + 8 * lb + 24 ∧
    (TM2Spec.fst ea eb).spaceOf p ≤ 6 * la + 4 * lb + 10 := by
  rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; omega

private lemma br_snd_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β)
    {la lb : ℕ} (hla : (ea p.1).length ≤ la) (hlb : (eb p.2).length ≤ lb) :
    (TM2Spec.snd ea eb).timeOf p ≤ 10 * la + 8 * lb + 24 ∧
    (TM2Spec.snd ea eb).spaceOf p ≤ 6 * la + 4 * lb + 10 := by
  rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; omega

private lemma br_id_ts {α : Type} (ea : α → List Bool) (a : α) {la : ℕ} (hla : (ea a).length ≤ la) :
    (TM2Spec.id ea).timeOf a ≤ 4 * la + 8 ∧ (TM2Spec.id ea).spaceOf a ≤ 3 * la + 4 := by
  rw [tm2Spec_id_timeOf, tm2Spec_id_spaceOf]; omega

private lemma br_const_ts {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (b : β) (a : α)
    {la lb : ℕ} (hla : (ea a).length ≤ la) (hlb : (eb b).length ≤ lb) :
    (TM2Spec.const ea eb b).timeOf a ≤ 4 * la + 4 * lb + 12 ∧
    (TM2Spec.const ea eb b).spaceOf a ≤ 2 * la + 2 * lb + 4 := by
  rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]; omega

private lemma br_listBitEnc_bool_len (bs : List Bool) :
    (listBitEnc boolBitEnc bs).length = 4 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [br_listBitEnc_cons_len, ih]; simp only [boolBitEnc, List.length_cons, List.length_nil]; omega

private lemma br_listBitEnc_unit_len (us : List Unit) :
    (listBitEnc unitEnc us).length = 2 * us.length := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    rw [br_listBitEnc_cons_len, ih]; simp only [unitEnc, List.length_nil, List.length_cons]; omega

private lemma br_listBitEnc_nat_le (xs : List ℕ) (W : ℕ) (hW : ∀ x ∈ xs, (natEnc x).length ≤ W) :
    (listBitEnc natEnc xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    rw [br_listBitEnc_cons_len, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hW x (List.mem_cons_self ..)
    have hr := ih (fun y hy => hW y (List.mem_cons_of_mem x hy))
    clear * - hx hr; omega

/-! ## Section 1: Syndrome Word Packer (`bitsToNat`, `bitsToSyndromeWords`) & Algebraic Bridge -/

/-- LSB-first bit-list-to-natural evaluation: `bitsToNat [b₀, b₁, ...] = ∑ k, b_k * 2^k`. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * bitsToNat bs + if b then 1 else 0

lemma bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b rest ih =>
    simp only [bitsToNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma bitsToNat_testBit (bs : List Bool) (k : ℕ) :
    (bitsToNat bs).testBit k = bs.getD k false := by
  induction bs generalizing k with
  | nil => simp [bitsToNat]
  | cons b rest ih =>
    cases k with
    | zero =>
      simp only [bitsToNat, List.getD_cons_zero]
      cases b <;> simp [Nat.testBit_zero]
    | succ k =>
      simp only [bitsToNat, List.getD_cons_succ, Nat.testBit_succ]
      have hdiv : (2 * bitsToNat rest + if b then 1 else 0) / 2 = bitsToNat rest := by
        cases b
        · simp
        · simp; omega
      rw [hdiv, ih k]

lemma bitsToNat_eq_foldl_reverse (bs : List Bool) :
    bitsToNat bs = bs.reverse.foldl (fun acc b => acc + acc + if b then 1 else 0) 0 := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [bitsToNat, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← ih]
    omega

/-- Pack a `B₁ = 2 R₂ R₃`-bit syndrome list into `2 R₃` LSB-first `R₂`-bit natural words. -/
def bitsToSyndromeWords (R₂ : ℕ) (bits : List Bool) : List ℕ :=
  (chunkLinear R₂ bits).map bitsToNat

/-- Auxiliary indexing lemma for `chunkLinear`: the `j`-th chunk's `k`-th element (`k < c`)
is the `(j * c + k)`-th element of the original list whenever `xs.length = m * c`. -/
lemma chunkLinear_getElem_getD {α : Type} (d : α) (c : ℕ) (hc : 1 ≤ c) :
    ∀ (m : ℕ) (xs : List α), xs.length = m * c →
      ∀ j (hj : j < (chunkLinear c xs).length) k, k < c →
        ((chunkLinear c xs)[j]'hj).length = c ∧
        ((chunkLinear c xs)[j]'hj).getD k d = xs.getD (j * c + k) d := by
  intro m xs hlen j hj k hk
  have hcm := chunkLinear_length_of_mul (c := c) (r := m) (by omega) xs hlen
  have hj_m : j < m := by rw [← hcm.1]; exact hj
  have hget_eq : (chunkLinear c xs)[j]'hj = (xs.drop (j * c)).take c := by
    have h1 := hcm.2.2 j hj_m
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h1
    exact h1
  refine ⟨hcm.2.1 _ (List.getElem_mem hj), ?_⟩
  rw [hget_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left_iff.mpr (fun h => absurd hk h), List.getElem?_drop]

/-- **Algebraic Bridge (`bitsToSyndromeWords_spec`)**:
Converting `B₁ = 2 R₂ R₃` channel syndrome bits (`syndromeBit`) into `2 R₃` `R₂`-bit words
via `bitsToSyndromeWords` reproduces `PrimeMTM.syndrome` over `AdjoinRoot (natToPolyF2 P)` exactly! -/
theorem bitsToSyndromeWords_spec {W₁ R₂ R₃ P : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂)
    (hR₂ : 1 ≤ R₂) (bits : List Bool) (v : ℕ → Bool)
    (hlen : bits.length = 2 * R₂ * R₃)
    (hbits : ∀ t < 2 * R₂ * R₃, bits.getD t false = syndromeBit W₁ R₂ P t v) :
    let zWords := bitsToSyndromeWords R₂ bits
    zWords.length = 2 * R₃ ∧
    maxBits zWords ≤ R₂ + 1 ∧
    (let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
     ∀ j (hj : j < 2 * R₃),
       mkF P (zWords[j]'(by
         dsimp only [zWords, bitsToSyndromeWords]
         rw [List.length_map, (chunkLinear_length_of_mul (c := R₂) (r := 2 * R₃) (by omega) bits (by rw [hlen]; ring)).1]
         exact hj)) =
         PrimeMTM.syndrome (fun u : Fin W₁ => mkF P (u.val + 1))
           (fun u : Fin W₁ => if v u.val then (1 : ZMod 2) else 0) j) := by
  intro zWords
  have hP_ne : P ≠ 0 := by
    intro h0; subst h0; simp at hdeg; omega
  have hlen_mul : bits.length = (2 * R₃) * R₂ := by rw [hlen]; ring
  have hcm := chunkLinear_length_of_mul (c := R₂) (r := 2 * R₃) (by omega) bits hlen_mul
  have hchunk_len : (chunkLinear R₂ bits).length = 2 * R₃ := hcm.1
  have hz_len : zWords.length = 2 * R₃ := by
    dsimp only [zWords, bitsToSyndromeWords]; rw [List.length_map, hchunk_len]
  have hmax : maxBits zWords ≤ R₂ + 1 := by
    have hall : ∀ w ∈ zWords, (natEnc w).length ≤ R₂ + 1 := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨ch, hch, rfl⟩
      have hch_len : ch.length = R₂ := hcm.2.1 ch hch
      have hlt : bitsToNat ch < 2 ^ R₂ := hch_len ▸ bitsToNat_lt_two_pow ch
      exact le_trans (br_natEnc_len_le_of_lt_pow hlt) (Nat.le_succ R₂)
    have hmb : ∀ ls : List ℕ, (∀ w ∈ ls, (natEnc w).length ≤ R₂ + 1) → maxBits ls ≤ R₂ + 1 := by
      intro ls
      induction ls with
      | nil => intro _; simp [maxBits]
      | cons a as ih =>
        intro ha
        simp only [maxBits]
        exact max_le (ha a (List.mem_cons_self ..)) (ih fun y hy => ha y (List.mem_cons_of_mem a hy))
    exact hmb zWords hall
  refine ⟨hz_len, hmax, ?_⟩
  intro _ j hj
  have hj_ch : j < (chunkLinear R₂ bits).length := by rw [hchunk_len]; exact hj
  have hget : zWords[j]'(by rw [hz_len]; exact hj) = bitsToNat ((chunkLinear R₂ bits)[j]'hj_ch) := by
    change (List.map bitsToNat (chunkLinear R₂ bits))[j]'(by rw [List.length_map, hchunk_len]; exact hj) =
      bitsToNat ((chunkLinear R₂ bits)[j]'hj_ch)
    exact List.getElem_map _
  rw [hget]
  have hpoly_eq : natToPolyF2 (bitsToNat ((chunkLinear R₂ bits)[j]'hj_ch)) =
      ∑ u : Fin W₁, if v u.val then natToPolyF2 (f2PowMod (u.val + 1) j P) else 0 := by
    ext k
    rw [natToPolyF2_coeff, bitsToNat_testBit, Polynomial.finsetSum_coeff]
    by_cases hk : k < R₂
    · have hch_info := chunkLinear_getElem_getD false R₂ hR₂ (2 * R₃) bits hlen_mul j hj_ch k hk
      rw [hch_info.2]
      have ht_lt : j * R₂ + k < 2 * R₂ * R₃ := by
        have h1 : (j + 1) * R₂ ≤ (2 * R₃) * R₂ := Nat.mul_le_mul_right R₂ hj
        have h2 : (j + 1) * R₂ = j * R₂ + R₂ := by ring
        have h3 : (2 * R₃) * R₂ = 2 * R₂ * R₃ := by ring
        omega
      rw [hbits (j * R₂ + k) ht_lt]
      unfold syndromeBit
      have hphi : ∀ u : ℕ, evalChannelPhi ((u, j * R₂ + k), (R₂, P)) =
          (f2PowMod (u + 1) j P).testBit k := by
        intro u
        unfold evalChannelPhi
        have hdiv : (j * R₂ + k) / R₂ = j := by
          rw [mul_comm j R₂, Nat.mul_add_div (by omega : 0 < R₂), Nat.div_eq_of_lt hk, add_zero]
        have hmod : (j * R₂ + k) % R₂ = k := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
        rw [hdiv, hmod]
      have hcast_mod : ∀ n : ℕ, (if decide (n % 2 = 1) then (1 : ZMod 2) else 0) = (n : ZMod 2) := by
        intro n
        have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
        have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases h2 with h0 | h1
        · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
          conv_rhs => rw [← Nat.div_add_mod n 2, h0, add_zero]
          rw [Nat.cast_mul, h2z, zero_mul]
        · simp only [h1, decide_true, ↓reduceIte]
          conv_rhs => rw [← Nat.div_add_mod n 2, h1]
          rw [Nat.cast_add, Nat.cast_mul, h2z, zero_mul, zero_add, Nat.cast_one]
      rw [hcast_mod, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hphi u.val]
      cases v u.val with
      | false => simp
      | true =>
        simp only [Bool.true_and, ↓reduceIte, natToPolyF2_coeff]
        cases (f2PowMod (u.val + 1) j P).testBit k <;> simp
    · have hch_len : ((chunkLinear R₂ bits)[j]'hj_ch).length = R₂ :=
        (chunkLinear_getElem_getD false R₂ hR₂ (2 * R₃) bits hlen_mul j hj_ch 0 hR₂).1
      have hnone : ((chunkLinear R₂ bits)[j]'hj_ch).getD k false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hnone]; simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs with hv
      · have hmod := natToPolyF2_f2PowMod (a := u.val + 1) (e := j) (P := P) hP_ne
        rw [hmod]
        by_cases hrem0 : (natToPolyF2 (u.val + 1)) ^ j % natToPolyF2 P = 0
        · rw [hrem0, Polynomial.coeff_zero]
        · have hdeg_lt : ((natToPolyF2 (u.val + 1)) ^ j % natToPolyF2 P).natDegree < R₂ := by
            rw [← hdeg]
            exact Polynomial.natDegree_mod_lt _ (by rw [hdeg]; omega)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [Polynomial.coeff_zero]
  unfold mkF
  rw [hpoly_eq, map_sum]
  unfold PrimeMTM.syndrome
  refine Finset.sum_congr rfl fun u _ => ?_
  cases hv : v u.val with
  | false =>
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp [hv, h01]
  | true =>
    simp only [hv, ↓reduceIte, natToPolyF2_f2PowMod (a := u.val + 1) (e := j) (P := P) hP_ne]
    have hdiv := EuclideanDomain.div_add_mod ((natToPolyF2 (u.val + 1)) ^ j) (natToPolyF2 P)
    have hsub : (natToPolyF2 (u.val + 1)) ^ j - (natToPolyF2 (u.val + 1)) ^ j % natToPolyF2 P =
        natToPolyF2 P * ((natToPolyF2 (u.val + 1)) ^ j / natToPolyF2 P) := (eq_sub_of_add_eq hdiv).symm
    have h0 : AdjoinRoot.mk (natToPolyF2 P)
        ((natToPolyF2 (u.val + 1)) ^ j - (natToPolyF2 (u.val + 1)) ^ j % natToPolyF2 P) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr ⟨_, hsub⟩
    rw [map_sub] at h0
    have heq := (sub_eq_zero.mp h0).symm
    rw [heq, map_pow]

/-- Step function for `tmBitsToNat`: `(acc, b) ↦ (acc + acc) + (if b then 1 else 0)`. -/
def bitsToNatStepFn (p : ℕ × Bool) : ℕ :=
  p.1 + p.1 + if p.2 then 1 else 0

private noncomputable def tmBitsToNatStep :
    TM2Spec (pairBitEnc natEnc boolBitEnc) natEnc bitsToNatStepFn :=
  let ea := pairBitEnc natEnc boolBitEnc
  let mAcc := TM2Spec.fst natEnc boolBitEnc
  let mBit := TM2Spec.snd natEnc boolBitEnc
  let mDbl := TM2Spec.comp (TM2Spec.pair mAcc mAcc) tmNatAdd
  let mInc := TM2Spec.cond mBit (TM2Spec.const ea natEnc 1) (TM2Spec.const ea natEnc 0)
  let mRaw := TM2Spec.comp (TM2Spec.pair mDbl mInc) tmNatAdd
  tmSpecCongr mRaw (fun p => by unfold bitsToNatStepFn; rfl)

private lemma tmBitsToNatStep_bounds (p : ℕ × Bool) :
    tmBitsToNatStep.timeOf p ≤ 5000 * ((natEnc p.1).length + 1) ∧
    tmBitsToNatStep.spaceOf p ≤ 1000 * ((natEnc p.1).length + 1) := by
  let L := (natEnc p.1).length + 1
  have hInL : (pairBitEnc natEnc boolBitEnc p).length ≤ 2 * L + 2 := by
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; dsimp only [L]; omega
  have hAccL : (natEnc p.1).length ≤ L := by dsimp only [L]; omega
  have hBitL : (boolBitEnc p.2).length ≤ 1 := by simp [boolBitEnc]
  have hDblL : (natEnc (p.1 + p.1)).length ≤ L :=
    le_trans (natEnc_length_add_le p.1 p.1) (by dsimp only [L]; omega)
  have hIncL : (natEnc (if p.2 then 1 else 0)).length ≤ 1 := by
    cases p.2 <;> simp [natEnc_length_zero, natEnc_length_one]
  have hOutL : (natEnc (bitsToNatStepFn p)).length ≤ L + 1 := by
    unfold bitsToNatStepFn
    have h1 := natEnc_length_add_le (p.1 + p.1) (if p.2 then 1 else 0)
    clear * - h1 hDblL hIncL; dsimp only [L] at *; omega
  have ⟨hF_t, hF_s⟩ := br_fst_ts natEnc boolBitEnc p hAccL hBitL
  have ⟨hS_t, hS_s⟩ := br_snd_ts natEnc boolBitEnc p hAccL hBitL
  have ⟨hDp_t, hDp_s, hDp_o⟩ := br_pair_ts _ _ p hF_t hF_s hF_t hF_s hInL hAccL hAccL
  have hadd1_t : tmNatAdd.timeOf (p.1, p.1) ≤ 60 * L :=
    le_trans (tmNatAdd_timeOf_le (p.1, p.1)) (by dsimp only [L]; omega)
  have hadd1_s : tmNatAdd.spaceOf (p.1, p.1) ≤ 30 * L :=
    le_trans (tmNatAdd_spaceOf_le (p.1, p.1)) (by dsimp only [L]; omega)
  have ⟨hDbl_t, hDbl_s⟩ := br_comp_ts _ tmNatAdd p hDp_t hDp_s hadd1_t hadd1_s hInL hDp_o hDblL
  have ⟨hC1_t, hC1_s⟩ := br_const_ts (pairBitEnc natEnc boolBitEnc) natEnc 1 p hInL (lb := 1) (by rw [natEnc_length_one])
  have ⟨hC0_t, hC0_s⟩ := br_const_ts (pairBitEnc natEnc boolBitEnc) natEnc 0 p hInL (lb := 1) (by rw [natEnc_length_zero]; omega)
  have hbr_t : (if p.2 then (TM2Spec.const (pairBitEnc natEnc boolBitEnc) natEnc 1).timeOf p
      else (TM2Spec.const (pairBitEnc natEnc boolBitEnc) natEnc 0).timeOf p) ≤ 8 * L + 24 := by
    cases p.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> clear * - hC1_t hC0_t <;> omega
  have hbr_s : (if p.2 then (TM2Spec.const (pairBitEnc natEnc boolBitEnc) natEnc 1).spaceOf p
      else (TM2Spec.const (pairBitEnc natEnc boolBitEnc) natEnc 0).spaceOf p) ≤ 4 * L + 10 := by
    cases p.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> clear * - hC1_s hC0_s <;> omega
  have ⟨hInc_t, hInc_s⟩ := br_cond_ts _ _ _ p hS_t hS_s hbr_t hbr_s hInL hIncL
  have ⟨hAp_t, hAp_s, hAp_o⟩ := br_pair_ts _ _ p hDbl_t hDbl_s hInc_t hInc_s hInL hDblL hIncL
  have hadd2_t : tmNatAdd.timeOf (p.1 + p.1, if p.2 then 1 else 0) ≤ 60 * L :=
    le_trans (tmNatAdd_timeOf_le _) (by dsimp only; clear * - hDblL hIncL; dsimp only [L] at *; omega)
  have hadd2_s : tmNatAdd.spaceOf (p.1 + p.1, if p.2 then 1 else 0) ≤ 30 * L :=
    le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; clear * - hDblL hIncL; dsimp only [L] at *; omega)
  have ⟨hAll_t, hAll_s⟩ := br_comp_ts _ tmNatAdd p hAp_t hAp_s hadd2_t hadd2_s hInL hAp_o hOutL
  have hL1 : 1 ≤ L := Nat.succ_pos _
  refine ⟨?_, ?_⟩
  · change (TM2Spec.comp _ tmNatAdd).timeOf p ≤ 5000 * L; clear * - hAll_t hL1; omega
  · change (TM2Spec.comp _ tmNatAdd).spaceOf p ≤ 1000 * L; clear * - hAll_s hL1; omega

attribute [irreducible] tmBitsToNatStep

/-- `TM2Spec` evaluating `bitsToNat : List Bool → ℕ` in `O((|bs| + 1)²)` time and `O(|bs| + 1)` space. -/
noncomputable def tmBitsToNat : TM2Spec (listBitEnc boolBitEnc) natEnc bitsToNat :=
  let mRev := CompressedConvolution.tmListRev boolBitEnc
  let mPair := TM2Spec.pair (TM2Spec.const (listBitEnc boolBitEnc) natEnc 0) mRev
  let mFold := CompressedConvolution.tmListFoldl natEnc boolBitEnc bitsToNatStepFn tmBitsToNatStep
  tmSpecCongr (TM2Spec.comp mPair mFold) (fun bs => by
    dsimp only; rw [bitsToNat_eq_foldl_reverse]; rfl)

lemma tmBitsToNat_bounds (bs : List Bool) :
    tmBitsToNat.timeOf bs ≤ 10 ^ 6 * (bs.length + 1) ^ 2 ∧
    tmBitsToNat.spaceOf bs ≤ 10 ^ 5 * (bs.length + 1) := by
  let L := bs.length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hInL : (listBitEnc boolBitEnc bs).length ≤ 4 * L := by
    rw [br_listBitEnc_bool_len]; dsimp only [L]; omega
  have hRevL : (listBitEnc boolBitEnc bs.reverse).length ≤ 4 * L := by
    rw [br_listBitEnc_bool_len, List.length_reverse]; dsimp only [L]; omega
  have hOutL : (natEnc (bitsToNat bs)).length ≤ L :=
    le_trans (br_natEnc_len_le_of_lt_pow (bitsToNat_lt_two_pow bs)) (by dsimp only [L]; omega)
  have hRev_t : (CompressedConvolution.tmListRev boolBitEnc).timeOf bs ≤ 200 * L := by
    have := CompressedConvolution.tmListRev_timeOf_le boolBitEnc bs; rw [br_listBitEnc_bool_len] at this; dsimp only [L]; omega
  have hRev_s : (CompressedConvolution.tmListRev boolBitEnc).spaceOf bs ≤ 60 * L := by
    have := CompressedConvolution.tmListRev_spaceOf_le boolBitEnc bs; rw [br_listBitEnc_bool_len] at this; dsimp only [L]; omega
  have h0L : (natEnc 0).length ≤ 1 := by rw [natEnc_length_zero]; exact Nat.zero_le 1
  have ⟨hC0_t, hC0_s⟩ := br_const_ts (listBitEnc boolBitEnc) natEnc 0 bs hInL h0L
  have ⟨hP_t, hP_s, hP_o⟩ := br_pair_ts _ _ bs hC0_t hC0_s hRev_t hRev_s hInL h0L hRevL
  have hfold_inv : ∀ (k : ℕ) (s : ℕ) (b : Bool) (hk : k < bs.reverse.length),
      s = (bs.reverse.take k).foldl (fun st x => bitsToNatStepFn (st, x)) 0 →
      b = bs.reverse[k] →
      (natEnc s).length ≤ L ∧ (natEnc (bitsToNatStepFn (s, b))).length ≤ L := by
    have hlt_pow : ∀ (ys : List Bool),
        ys.foldl (fun st x => bitsToNatStepFn (st, x)) 0 < 2 ^ ys.length := by
      intro ys
      induction ys using List.reverseRecOn with
      | nil => simp
      | append_singleton ys b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, pow_succ]
        have hstep : ∀ s, bitsToNatStepFn (s, b) = s + s + if b then 1 else 0 := fun _ => rfl
        rw [hstep]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> clear * - ih <;> omega
    intro k s b hk hs _
    have hk_le : k < bs.length := by simpa using hk
    have hs_lt : s < 2 ^ k := by
      rw [hs]
      have hlen : (bs.reverse.take k).length = k := by rw [List.length_take, Nat.min_eq_left (le_of_lt hk)]
      have h1 := hlt_pow (bs.reverse.take k)
      rw [hlen] at h1; exact h1
    have hs_L : (natEnc s).length ≤ L :=
      le_trans (br_natEnc_len_le_of_lt_pow hs_lt) (by dsimp only [L]; omega)
    have hnext_lt : bitsToNatStepFn (s, b) < 2 ^ (k + 1) := by
      dsimp only [bitsToNatStepFn]; rw [pow_succ]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> clear * - hs_lt <;> omega
    have hnext_L : (natEnc (bitsToNatStepFn (s, b))).length ≤ L :=
      le_trans (br_natEnc_len_le_of_lt_pow hnext_lt) (by dsimp only [L]; omega)
    exact ⟨hs_L, hnext_L⟩
  have hF_t : (CompressedConvolution.tmListFoldl natEnc boolBitEnc bitsToNatStepFn tmBitsToNatStep).timeOf (0, bs.reverse) ≤
      10 ^ 5 * L ^ 2 := by
    have ht := CompressedConvolution.tmListFoldl_timeOf_le natEnc boolBitEnc bitsToNatStepFn tmBitsToNatStep
      0 bs.reverse (5000 * (L + 1)) L (by rw [natEnc_length_zero]; omega)
      (fun k s b hk hs hb => by
        have hi := hfold_inv k s b hk hs hb
        have hst := (tmBitsToNatStep_bounds (s, b)).1
        dsimp only at hst
        exact ⟨le_trans hst (Nat.mul_le_mul_left 5000 (Nat.add_le_add_right hi.1 1)), hi.1, hi.2⟩)
    rw [List.length_reverse, br_listBitEnc_bool_len, List.length_reverse] at ht
    have h1 : 8 * bs.length * (5000 * (L + 1) + 40 * L + 80) ≤ 9 * 10 ^ 4 * L ^ 2 := by
      have ha : 8 * bs.length ≤ 8 * L := by dsimp only [L]; omega
      have hb : 5000 * (L + 1) + 40 * L + 80 ≤ 11000 * L := by clear * - hL1; omega
      calc _ ≤ (8 * L) * (11000 * L) := Nat.mul_le_mul ha hb
        _ = 88000 * L ^ 2 := by ring
        _ ≤ 9 * 10 ^ 4 * L ^ 2 := Nat.mul_le_mul_right _ (by decide)
    have h2 : L ≤ L ^ 2 := by clear * - hL1; nlinarith
    clear * - ht h1 h2 hL1; dsimp only [L] at *; omega
  have hF_s : (CompressedConvolution.tmListFoldl natEnc boolBitEnc bitsToNatStepFn tmBitsToNatStep).spaceOf (0, bs.reverse) ≤
      4 * 10 ^ 4 * L := by
    have hs := CompressedConvolution.tmListFoldl_spaceOf_le natEnc boolBitEnc bitsToNatStepFn tmBitsToNatStep
      0 bs.reverse (1000 * (L + 1)) L 1 (by rw [natEnc_length_zero]; omega)
      (fun k s b hk hs hb => by
        have hi := hfold_inv k s b hk hs hb
        have hst := (tmBitsToNatStep_bounds (s, b)).2
        dsimp only at hst
        exact ⟨le_trans hst (Nat.mul_le_mul_left 1000 (Nat.add_le_add_right hi.1 1)), hi.1, by simp [boolBitEnc], hi.2⟩)
    rw [br_listBitEnc_bool_len, List.length_reverse] at hs
    clear * - hs hL1; dsimp only [L] at *; omega
  have hOutL' : (natEnc (bs.reverse.foldl (fun s a => bitsToNatStepFn (s, a)) 0)).length ≤ L := by
    have heq : bs.reverse.foldl (fun s a => bitsToNatStepFn (s, a)) 0 = bitsToNat bs :=
      (bitsToNat_eq_foldl_reverse bs).symm
    rw [heq]; exact hOutL
  have ⟨hAll_t, hAll_s⟩ := br_comp_ts _ _ bs hP_t hP_s hF_t hF_s hInL hP_o hOutL'
  have hL_sq : L ≤ L ^ 2 := by clear * - hL1; nlinarith
  refine ⟨?_, ?_⟩
  · change (TM2Spec.comp _ _).timeOf bs ≤ 10 ^ 6 * L ^ 2; clear * - hAll_t hL_sq hL1; omega
  · change (TM2Spec.comp _ _).spaceOf bs ≤ 10 ^ 5 * L; clear * - hAll_s hL1; omega

attribute [irreducible] tmBitsToNat

/-- `TM2Spec` packing `(R₂, bits)` into `bitsToSyndromeWords R₂ bits` in `O((|bits| + 1)(R₂ + 1))`
time and `O(|bits| + R₂ + 1)` space. -/
noncomputable def tmBitsToSyndromeWords :
    TM2Spec (pairBitEnc natEnc (listBitEnc boolBitEnc)) (listBitEnc natEnc)
      (fun p => bitsToSyndromeWords p.1 p.2) :=
  TM2Spec.comp (tmChunkLinear boolBitEnc) (CompressedConvolution.tmListMap (listBitEnc boolBitEnc) natEnc bitsToNat tmBitsToNat)

lemma tmBitsToSyndromeWords_bounds (R₂ R₃ : ℕ) (bits : List Bool)
    (hR₂ : 1 ≤ R₂) (hlen : bits.length = 2 * R₂ * R₃) :
    tmBitsToSyndromeWords.timeOf (R₂, bits) ≤ 10 ^ 11 * ((2 * R₃ + 1) * (R₂ + 1) ^ 2) ∧
    tmBitsToSyndromeWords.spaceOf (R₂, bits) ≤ 10 ^ 8 * ((2 * R₃ + 1) * (R₂ + 1)) := by
  let B1 := 2 * R₂ * R₃
  let chunks := chunkLinear R₂ bits
  have hlen_mul : bits.length = (2 * R₃) * R₂ := by rw [hlen]; ring
  have hcm := chunkLinear_length_of_mul (c := R₂) (r := 2 * R₃) (by omega) bits hlen_mul
  have hch_len : chunks.length = 2 * R₃ := hcm.1
  have hch_each : ∀ ch ∈ chunks, ch.length = R₂ := hcm.2.1
  have hR2L : (natEnc R₂).length ≤ R₂ := natEnc_length_le_self R₂
  have hBitsL : (listBitEnc boolBitEnc bits).length = 4 * B1 := by
    rw [br_listBitEnc_bool_len, hlen]
  have hB1_le : B1 ≤ (2 * R₃ + 1) * (R₂ + 1) := by
    have : (2 * R₃ + 1) * (R₂ + 1) = 2 * R₂ * R₃ + 2 * R₃ + R₂ + 1 := by ring
    dsimp only [B1]; omega
  have hInL : (pairBitEnc natEnc (listBitEnc boolBitEnc) (R₂, bits)).length ≤ 8 * ((2 * R₃ + 1) * (R₂ + 1)) := by
    rw [pairBitEnc_length]; dsimp only; rw [hBitsL]
    have hR2_le : R₂ ≤ (2 * R₃ + 1) * (R₂ + 1) := le_trans (Nat.le_succ R₂) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h1_le : 1 ≤ (2 * R₃ + 1) * (R₂ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    clear * - hR2L hR2_le hB1_le h1_le; omega
  have hChL : (listBitEnc (listBitEnc boolBitEnc) chunks).length ≤ 14 * ((2 * R₃ + 1) * (R₂ + 1)) := by
    have h1 := listBitEnc_chunkLinear_length_le boolBitEnc R₂ bits
    rw [hBitsL, hlen] at h1
    have h1_le : 1 ≤ (2 * R₃ + 1) * (R₂ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    dsimp only [chunks, B1] at h1 hB1_le ⊢
    clear * - h1 hB1_le h1_le; omega
  have hOutL : (listBitEnc natEnc (bitsToSyndromeWords R₂ bits)).length ≤ 4 * ((2 * R₃ + 1) * (R₂ + 1)) := by
    unfold bitsToSyndromeWords
    have hbd := br_listBitEnc_nat_le (chunks.map bitsToNat) R₂ (fun w hw => by
      rcases List.mem_map.mp hw with ⟨ch, hch, rfl⟩
      have hlt : bitsToNat ch < 2 ^ R₂ := (hch_each ch hch) ▸ bitsToNat_lt_two_pow ch
      exact br_natEnc_len_le_of_lt_pow hlt)
    rw [List.length_map, hch_len] at hbd
    have h1 : (2 * R₃) * (2 * R₂ + 2) ≤ 4 * ((2 * R₃ + 1) * (R₂ + 1)) := by
      have ha : (2 * R₃) * (2 * R₂ + 2) = 4 * (R₂ * R₃) + 4 * R₃ := by ring
      have hb : 4 * ((2 * R₃ + 1) * (R₂ + 1)) = 8 * (R₂ * R₃) + 8 * R₃ + 4 * R₂ + 4 := by ring
      rw [ha, hb]; omega
    exact le_trans hbd h1
  have hCk_t : (tmChunkLinear boolBitEnc).timeOf (R₂, bits) ≤ 10 ^ 4 * ((2 * R₃ + 1) * (R₂ + 1) ^ 2) := by
    have ht := tmChunkLinear_timeOf_le boolBitEnc R₂ bits
    rw [hBitsL, hlen] at ht
    have hR2_le : R₂ ≤ (2 * R₃ + 1) * (R₂ + 1) := le_trans (Nat.le_succ R₂) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hmul : (2 * R₃ + 1) * (R₂ + 1) ≤ (2 * R₃ + 1) * (R₂ + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (by clear * - hR₂; nlinarith)
    have hmul2 : B1 * (10 * (natEnc R₂).length + 38) ≤ 48 * ((2 * R₃ + 1) * (R₂ + 1) ^ 2) := by
      have ha : 10 * (natEnc R₂).length + 38 ≤ 48 * (R₂ + 1) := by clear * - hR2L; omega
      calc B1 * (10 * (natEnc R₂).length + 38)
          ≤ ((2 * R₃ + 1) * (R₂ + 1)) * (48 * (R₂ + 1)) := Nat.mul_le_mul hB1_le ha
        _ = 48 * ((2 * R₃ + 1) * (R₂ + 1) ^ 2) := by ring
    have h1_le : 1 ≤ (2 * R₃ + 1) * (R₂ + 1) ^ 2 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    dsimp only [B1] at hmul2 hB1_le
    clear * - ht hR2L hR2_le hB1_le hmul hmul2 h1_le; omega
  have hCk_s : (tmChunkLinear boolBitEnc).spaceOf (R₂, bits) ≤ 10 ^ 4 * ((2 * R₃ + 1) * (R₂ + 1)) := by
    have hs := tmChunkLinear_spaceOf_le boolBitEnc R₂ bits
    rw [hBitsL, hlen] at hs
    have hR2_le : R₂ ≤ (2 * R₃ + 1) * (R₂ + 1) := le_trans (Nat.le_succ R₂) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h1_le : 1 ≤ (2 * R₃ + 1) * (R₂ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    dsimp only [B1] at hB1_le
    clear * - hs hR2L hR2_le hB1_le h1_le; omega
  have hMap_t : (CompressedConvolution.tmListMap (listBitEnc boolBitEnc) natEnc bitsToNat tmBitsToNat).timeOf chunks ≤
      2 * 10 ^ 10 * ((2 * R₃ + 1) * (R₂ + 1) ^ 2) := by
    have ht := CompressedConvolution.tmListMap_timeOf_le (listBitEnc boolBitEnc) natEnc bitsToNat tmBitsToNat chunks
      (2 * 10 ^ 6 * (R₂ + 1) ^ 2) (fun ch hch => by
        have hc := (tmBitsToNat_bounds ch).1
        have hlen_ch := hch_each ch hch
        rw [hlen_ch] at hc
        have hbl : (listBitEnc boolBitEnc ch).length = 4 * R₂ := by rw [br_listBitEnc_bool_len, hlen_ch]
        have hnl : (natEnc (bitsToNat ch)).length ≤ R₂ :=
          br_natEnc_len_le_of_lt_pow (by rw [← hlen_ch]; exact bitsToNat_lt_two_pow ch)
        have hsq : R₂ + 1 ≤ (R₂ + 1) ^ 2 := by clear * - hR₂; nlinarith
        clear * - hc hbl hnl hsq; omega)
    rw [hch_len] at ht
    have hprod : 1100 * (2 * R₃) * (2 * 10 ^ 6 * (R₂ + 1) ^ 2 + 1) ≤ 10 ^ 10 * ((2 * R₃ + 1) * (R₂ + 1) ^ 2) := by
      have h1 : 2 * 10 ^ 6 * (R₂ + 1) ^ 2 + 1 ≤ 3 * 10 ^ 6 * (R₂ + 1) ^ 2 := by
        have : 1 ≤ (R₂ + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _); omega
      have h2 : 1100 * (2 * R₃) ≤ 1100 * (2 * R₃ + 1) := by omega
      calc _ ≤ (1100 * (2 * R₃ + 1)) * (3 * 10 ^ 6 * (R₂ + 1) ^ 2) := Nat.mul_le_mul h2 h1
        _ = 33 * 10 ^ 8 * ((2 * R₃ + 1) * (R₂ + 1) ^ 2) := by ring
        _ ≤ 10 ^ 10 * ((2 * R₃ + 1) * (R₂ + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
    have hmul : (2 * R₃ + 1) * (R₂ + 1) ≤ (2 * R₃ + 1) * (R₂ + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (by clear * - hR₂; nlinarith)
    have h1_le : 1 ≤ (2 * R₃ + 1) * (R₂ + 1) ^ 2 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    dsimp only [chunks, bitsToSyndromeWords] at ht hChL hOutL ⊢
    clear * - ht hprod hChL hOutL hmul h1_le; omega
  have hMap_s : (CompressedConvolution.tmListMap (listBitEnc boolBitEnc) natEnc bitsToNat tmBitsToNat).spaceOf chunks ≤
      10 ^ 7 * ((2 * R₃ + 1) * (R₂ + 1)) := by
    have hs := CompressedConvolution.tmListMap_spaceOf_le (listBitEnc boolBitEnc) natEnc bitsToNat tmBitsToNat chunks
      (2 * 10 ^ 5 * (R₂ + 1)) (fun ch hch => by
        have hc := (tmBitsToNat_bounds ch).2
        have hlen_ch := hch_each ch hch
        rw [hlen_ch] at hc
        have hbl : (listBitEnc boolBitEnc ch).length = 4 * R₂ := by rw [br_listBitEnc_bool_len, hlen_ch]
        have hnl : (natEnc (bitsToNat ch)).length ≤ R₂ :=
          br_natEnc_len_le_of_lt_pow (by rw [← hlen_ch]; exact bitsToNat_lt_two_pow ch)
        clear * - hc hbl hnl; omega)
    have hR2_le : R₂ + 1 ≤ (2 * R₃ + 1) * (R₂ + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h1_le : 1 ≤ (2 * R₃ + 1) * (R₂ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    dsimp only [chunks, bitsToSyndromeWords] at hs hChL hOutL ⊢
    clear * - hs hChL hOutL hR2_le h1_le; omega
  have ⟨hAll_t, hAll_s⟩ := br_comp_ts (tmChunkLinear boolBitEnc) _ (R₂, bits)
    hCk_t hCk_s hMap_t hMap_s hInL hChL hOutL
  have hmul : (2 * R₃ + 1) * (R₂ + 1) ≤ (2 * R₃ + 1) * (R₂ + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (by clear * - hR₂; nlinarith)
  have h1_le : 1 ≤ (2 * R₃ + 1) * (R₂ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨?_, ?_⟩
  · change (TM2Spec.comp _ _).timeOf (R₂, bits) ≤ _; clear * - hAll_t hmul h1_le; omega
  · change (TM2Spec.comp _ _).spaceOf (R₂, bits) ≤ _; clear * - hAll_s h1_le; omega

attribute [irreducible] tmBitsToSyndromeWords

/-! ## Section 2: Block AKS Sweep (`aksOffsetsInBlock`, `tmAksOffsetsInBlock`) -/

/-- Ascending local offsets `r < W₂` such that `base + r` is prime. -/
def aksOffsetsInBlock (p : ℕ × ℕ) : List ℕ :=
  (List.range p.2).filter (fun r => decide (p.1 + r).Prime)

lemma aksOffsetsInBlock_sorted (base W₂ : ℕ) :
    (aksOffsetsInBlock (base, W₂)).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

lemma mem_aksOffsetsInBlock {base W₂ r : ℕ} :
    r ∈ aksOffsetsInBlock (base, W₂) ↔ r < W₂ ∧ (base + r).Prime := by
  simp [aksOffsetsInBlock]

private def aksStepFn (q : (ℕ × ℕ) × Unit) : List ℕ × (ℕ × ℕ) :=
  (if decide q.1.2.Prime then [q.1.1] else [], (q.1.1 + 1, q.1.2 + 1))

private lemma listScanRev_aksStepFn (base : ℕ) :
    ∀ (cnt r : ℕ),
      (listScanRev aksStepFn (r, base + r) (List.replicate cnt ())).2.reverse =
        ((List.range cnt).map (r + ·)).filter (fun k => decide (base + k).Prime)
  | 0, r => by simp [listScanRev]
  | cnt + 1, r => by
    have hstep : base + r + 1 = base + (r + 1) := by omega
    have ih := listScanRev_aksStepFn base cnt (r + 1)
    simp only [List.replicate_succ, listScanRev, aksStepFn, hstep,
      List.range_succ_eq_map, List.map_cons, List.map_map, add_zero, List.filter_cons]
    have hmap : (List.range cnt).map ((fun x => r + x) ∘ Nat.succ) = (List.range cnt).map (r + 1 + ·) := by
      apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]; omega
    rw [hmap, ← ih]
    by_cases hp : (base + r).Prime
    · simp [hp]
    · simp [hp]

private noncomputable def tmAksStep (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc unitEnc) (pairBitEnc (listBitEnc natEnc) nat2Enc) aksStepFn :=
  let ea := pairBitEnc nat2Enc unitEnc
  let mSt := TM2Spec.fst nat2Enc unitEnc
  let mR := TM2Spec.comp mSt (TM2Spec.fst natEnc natEnc)
  let mCur := TM2Spec.comp mSt (TM2Spec.snd natEnc natEnc)
  let mPrime := TM2Spec.comp mCur (tmAksIsPrime M)
  let mSing := TM2Spec.comp (TM2Spec.pair mR (TM2Spec.const ea (listBitEnc natEnc) [])) (tmListCons natEnc)
  let mEmit := TM2Spec.cond mPrime mSing (TM2Spec.const ea (listBitEnc natEnc) [])
  let mR1 := TM2Spec.comp (TM2Spec.pair mR (TM2Spec.const ea natEnc 1)) tmNatAdd
  let mCur1 := TM2Spec.comp (TM2Spec.pair mCur (TM2Spec.const ea natEnc 1)) tmNatAdd
  let mRaw := TM2Spec.pair mEmit (TM2Spec.pair mR1 mCur1)
  tmSpecCongr mRaw (fun q => by unfold aksStepFn; rfl)

private lemma tmAksStep_bounds (M : MulSpec) (r cur W : ℕ)
    (hW : 1 ≤ W) (hr : (natEnc r).length + 1 ≤ W) (hcur : (natEnc cur).length + 1 ≤ W) :
    (tmAksStep M).timeOf ((r, cur), ()) ≤
      10 ^ 40 * W ^ 27 * (mulTimeBound M (2 * W) + 1) ∧
    (tmAksStep M).spaceOf ((r, cur), ()) ≤
      10 ^ 40 * (W ^ 27 + mulSpace M (2 * W)) := by
  let q : (ℕ × ℕ) × Unit := ((r, cur), ())
  have hrL : (natEnc r).length ≤ W := by omega
  have hcurL : (natEnc cur).length ≤ W := by omega
  have hR1L : (natEnc (r + 1)).length ≤ W := le_trans (PrimeCounting.natEnc_length_succ_le r) hr
  have hCur1L : (natEnc (cur + 1)).length ≤ W := le_trans (PrimeCounting.natEnc_length_succ_le cur) hcur
  have hStL : (nat2Enc (r, cur)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat2Enc unitEnc q).length ≤ 12 * W := by
    rw [pairBitEnc_length]; dsimp only [q]; simp only [unitEnc, List.length_nil]; clear * - hStL hW; omega
  have hSingL : (listBitEnc natEnc [r]).length ≤ 4 * W := by
    rw [br_listBitEnc_cons_len]; simp only [listBitEnc, List.length_nil]; clear * - hrL hW; omega
  have hEmitL : (listBitEnc natEnc (if decide cur.Prime then [r] else [])).length ≤ 4 * W := by
    split_ifs
    · exact hSingL
    · simp [listBitEnc]
  have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
  have hW1_27 : 1 ≤ W ^ 27 := Nat.one_le_pow 27 W hW
  have hAks_t : (tmAksIsPrime M).timeOf cur ≤ 10 ^ 38 * W ^ 27 * (mulTimeBound M (2 * W) + 1) := by
    have h0 := tmAksIsPrime_timeOf_le M cur
    have h1 := Nat.pow_le_pow_left hcur 27
    have h2 : mulTimeBound M (2 * ((natEnc cur).length + 1)) ≤ mulTimeBound M (2 * W) :=
      mulTimeBound_mono M (by omega)
    calc (tmAksIsPrime M).timeOf cur
        ≤ 10 ^ 38 * ((natEnc cur).length + 1) ^ 27 * (mulTimeBound M (2 * ((natEnc cur).length + 1)) + 1) := h0
      _ ≤ 10 ^ 38 * W ^ 27 * (mulTimeBound M (2 * W) + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.add_le_add_right h2 1)
  have hAks_s : (tmAksIsPrime M).spaceOf cur ≤ 10 ^ 38 * (W ^ 27 + mulSpace M (2 * W)) := by
    have h0 := tmAksIsPrime_spaceOf_le M cur
    have h1 := Nat.pow_le_pow_left hcur 27
    have h2 : mulTimeBound M (2 * ((natEnc cur).length + 1)) * maxPushCount M.tm ≤ mulSpace M (2 * W) :=
      Nat.mul_le_mul_right _ (mulTimeBound_mono M (by omega))
    have h3 : 10 ^ 38 * mulTimeBound M (2 * ((natEnc cur).length + 1)) * maxPushCount M.tm =
        10 ^ 38 * (mulTimeBound M (2 * ((natEnc cur).length + 1)) * maxPushCount M.tm) := by ring
    rw [h3] at h0
    have h4 : 10 ^ 38 * (W ^ 27 + mulSpace M (2 * W)) = 10 ^ 38 * W ^ 27 + 10 ^ 38 * mulSpace M (2 * W) := by ring
    have h5 := Nat.mul_le_mul_left (10 ^ 38) h1
    have h6 := Nat.mul_le_mul_left (10 ^ 38) h2
    clear * - h0 h4 h5 h6; omega
  let TA := W ^ 27 * (mulTimeBound M (2 * W) + 1)
  let SA := W ^ 27 + mulSpace M (2 * W)
  have hW_TA : W ≤ TA := le_trans hW27 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h1_TA : 1 ≤ TA := le_trans hW hW_TA
  have hW_SA : W ≤ SA := le_trans hW27 (Nat.le_add_right _ _)
  have h1_SA : 1 ≤ SA := le_trans hW hW_SA
  have hU0 : (unitEnc ()).length ≤ 0 := le_rfl
  have hB1 : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have hNil0 : (listBitEnc natEnc ([] : List ℕ)).length ≤ 0 := le_rfl
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have ⟨hSt_t, hSt_s⟩ := br_fst_ts nat2Enc unitEnc q hStL hU0
  have ⟨hRf_t, hRf_s⟩ := br_fst_ts natEnc natEnc (r, cur) hrL hcurL
  have ⟨hCf_t, hCf_s⟩ := br_snd_ts natEnc natEnc (r, cur) hrL hcurL
  have ⟨hR_t, hR_s⟩ := br_comp_ts _ _ q hSt_t hSt_s hRf_t hRf_s hInL hStL hrL
  have ⟨hCur_t, hCur_s⟩ := br_comp_ts _ _ q hSt_t hSt_s hCf_t hCf_s hInL hStL hcurL
  have ⟨hPr_t0, hPr_s0⟩ := br_comp_ts _ (tmAksIsPrime M) q hCur_t hCur_s hAks_t hAks_s hInL hcurL (hB1 _)
  have hPr_t : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc unitEnc) (TM2Spec.snd natEnc natEnc)) (tmAksIsPrime M)).timeOf q ≤
      3 * 10 ^ 38 * TA := by
    have hr1 : 10 ^ 38 * W ^ 27 * (mulTimeBound M (2 * W) + 1) = 10 ^ 38 * TA := by dsimp only [TA]; ring
    clear * - hPr_t0 hr1 hW_TA h1_TA; omega
  have hPr_s : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc unitEnc) (TM2Spec.snd natEnc natEnc)) (tmAksIsPrime M)).spaceOf q ≤
      2 * 10 ^ 38 * SA := by
    dsimp only [SA]; clear * - hPr_s0 hW_SA h1_SA; omega
  have ⟨hCNil_t, hCNil_s⟩ := br_const_ts (pairBitEnc nat2Enc unitEnc) (listBitEnc natEnc) [] q hInL hNil0
  have ⟨hSp_t, hSp_s, hSp_o⟩ := br_pair_ts _ _ q hR_t hR_s hCNil_t hCNil_s hInL hrL hNil0
  have hcons_t : (tmListCons natEnc).timeOf (r, []) ≤ 40 * W := by
    have h := tmListCons_timeOf_le natEnc (r, []); simp only [listBitEnc, List.length_nil] at h; clear * - h hrL hW; omega
  have hcons_s : (tmListCons natEnc).spaceOf (r, []) ≤ 20 * W := by
    have h := tmListCons_spaceOf_le natEnc (r, []); simp only [listBitEnc, List.length_nil] at h; clear * - h hrL hW; omega
  have ⟨hSing_t, hSing_s⟩ := br_comp_ts _ (tmListCons natEnc) q hSp_t hSp_s hcons_t hcons_s hInL hSp_o hSingL
  let mSing := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst nat2Enc unitEnc) (TM2Spec.fst natEnc natEnc))
      (TM2Spec.const (pairBitEnc nat2Enc unitEnc) (listBitEnc natEnc) [])) (tmListCons natEnc)
  let mCNil := TM2Spec.const (pairBitEnc nat2Enc unitEnc) (listBitEnc natEnc) []
  have hbr_t : (if decide cur.Prime then mSing.timeOf q else mCNil.timeOf q) ≤ 4000 * W := by
    split_ifs <;> dsimp only [mSing, mCNil] <;> clear * - hSing_t hCNil_t hW <;> omega
  have hbr_s : (if decide cur.Prime then mSing.spaceOf q else mCNil.spaceOf q) ≤ 1000 * W := by
    split_ifs <;> dsimp only [mSing, mCNil] <;> clear * - hSing_s hCNil_s hW <;> omega
  have ⟨hEm_t0, hEm_s0⟩ := br_cond_ts _ mSing mCNil q hPr_t hPr_s hbr_t hbr_s hInL hEmitL
  have hEm_t := le_trans hEm_t0 (by clear * - hW_TA h1_TA; omega : _ ≤ 7 * 10 ^ 38 * TA)
  have hEm_s := le_trans hEm_s0 (by clear * - hW_SA h1_SA; omega : _ ≤ 3 * 10 ^ 38 * SA)
  have ⟨hC1_t, hC1_s⟩ := br_const_ts (pairBitEnc nat2Enc unitEnc) natEnc 1 q hInL h1L
  have ⟨hR1p_t, hR1p_s, hR1p_o⟩ := br_pair_ts _ _ q hR_t hR_s hC1_t hC1_s hInL hrL h1L
  have ⟨hC1p_t, hC1p_s, hC1p_o⟩ := br_pair_ts _ _ q hCur_t hCur_s hC1_t hC1_s hInL hcurL h1L
  have haddR_t : tmNatAdd.timeOf (r, 1) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [natEnc_length_one]; clear * - hrL hW; omega)
  have haddR_s : tmNatAdd.spaceOf (r, 1) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [natEnc_length_one]; clear * - hrL hW; omega)
  have haddC_t : tmNatAdd.timeOf (cur, 1) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [natEnc_length_one]; clear * - hcurL hW; omega)
  have haddC_s : tmNatAdd.spaceOf (cur, 1) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [natEnc_length_one]; clear * - hcurL hW; omega)
  have ⟨hR1_t, hR1_s⟩ := br_comp_ts _ tmNatAdd q hR1p_t hR1p_s haddR_t haddR_s hInL hR1p_o hR1L
  have ⟨hCur1_t, hCur1_s⟩ := br_comp_ts _ tmNatAdd q hC1p_t hC1p_s haddC_t haddC_s hInL hC1p_o hCur1L
  have ⟨hNSt_t, hNSt_s, hNSt_o⟩ := br_pair_ts _ _ q hR1_t hR1_s hCur1_t hCur1_s hInL hR1L hCur1L
  have ⟨hAll_t, hAll_s, _⟩ := br_pair_ts _ _ q hEm_t hEm_s hNSt_t hNSt_s hInL hEmitL hNSt_o
  have hTA_eq : 10 ^ 40 * W ^ 27 * (mulTimeBound M (2 * W) + 1) = 10 ^ 40 * TA := by dsimp only [TA]; ring
  dsimp only [mSing, mCNil] at hAll_t hAll_s
  refine ⟨?_, ?_⟩
  · change (TM2Spec.pair _ _).timeOf q ≤ _; rw [hTA_eq]; clear * - hAll_t hW_TA h1_TA; omega
  · change (TM2Spec.pair _ _).spaceOf q ≤ 10 ^ 40 * SA; clear * - hAll_s hW_SA h1_SA; omega

attribute [irreducible] tmAksStep

/-- Deterministic `FinTM2` AKS block sweep returning all local prime offsets `r < W₂` in `[base, base + W₂)`. -/
noncomputable def tmAksOffsetsInBlock (M : MulSpec) :
    TM2Spec nat2Enc (listBitEnc natEnc) aksOffsetsInBlock :=
  let mBase := TM2Spec.fst natEnc natEnc
  let mW2 := TM2Spec.snd natEnc natEnc
  let mSt0 := TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) mBase
  let mUnits := TM2Spec.comp (TM2Spec.pair mW2 (TM2Spec.const nat2Enc unitEnc ())) (tmReplicate unitEnc)
  let mScan := TM2Spec.comp (TM2Spec.pair mSt0 mUnits) (tmListScanStream (tmAksStep M))
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd nat2Enc (listBitEnc natEnc))) (tmListReverse natEnc)
  tmSpecCongr mRaw (fun p => by
    dsimp only
    have h := listScanRev_aksStepFn p.1 p.2 0
    simp only [add_zero, zero_add] at h
    have h2 : (List.range p.2).map (fun x => x) = List.range p.2 := List.map_id _
    rw [h2] at h; exact h)

lemma tmAksOffsetsInBlock_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (base W₂ W : ℕ),
      1 ≤ W → (natEnc (base + W₂)).length + 1 ≤ W →
      (tmAksOffsetsInBlock M).timeOf (base, W₂) ≤
        C * ((W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1)) ∧
      (tmAksOffsetsInBlock M).spaceOf (base, W₂) ≤
        C * ((W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W)) := by
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate unitEnc
  obtain ⟨Crev, hCrev⟩ := hasTSO_tmListReverse natEnc
  let C0 := Crep + Crev + 1
  refine ⟨10 ^ 44 * C0, fun base W₂ W hW hBW => ?_⟩
  let p : ℕ × ℕ := (base, W₂)
  have hBaseL : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right base W₂)) (by omega)
  have hW2L : (natEnc W₂).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left W₂ base)) (by omega)
  have hInL : (nat2Enc p).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only [p]; omega
  have hSt0L : (nat2Enc (0, base)).length ≤ 3 * W := by
    rw [pairBitEnc_length]; simp only [natEnc_length_zero]; clear * - hBaseL hW; omega
  have hUL : (listBitEnc unitEnc (List.replicate W₂ ())).length = 2 * W₂ := by
    rw [br_listBitEnc_unit_len, List.length_replicate]
  let BT := (W₂ + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1)
  let BS := (W₂ + 1) * W + W ^ 27 + mulSpace M (2 * W)
  have hW27 : W ≤ W ^ 27 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hW (by decide))
  have hW2_BT : (W₂ + 1) * W ≤ BT := by
    have h1 : (W₂ + 1) * W ≤ (W₂ + 1) * W ^ 27 := Nat.mul_le_mul_left _ hW27
    exact le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hW_BT : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W (Nat.succ_pos W₂)) hW2_BT
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have hW2_BS : (W₂ + 1) * W ≤ BS := by dsimp only [BS]; omega
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (Nat.succ_pos W₂)) hW2_BS
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hScanEq : (listScanRev aksStepFn (0, base) (List.replicate W₂ ())).1 = (W₂, base + W₂) := by
    have hgen : ∀ (cnt r : ℕ), (listScanRev aksStepFn (r, base + r) (List.replicate cnt ())).1 = (r + cnt, base + (r + cnt)) := by
      intro cnt; induction cnt with
      | zero => intro r; simp [listScanRev]
      | succ cnt ih =>
        intro r
        have hs : base + r + 1 = base + (r + 1) := by omega
        simp only [List.replicate_succ, listScanRev, aksStepFn, hs, ih (r + 1)]
        have : r + 1 + cnt = r + (cnt + 1) := by omega
        rw [this]
    simpa using hgen W₂ 0
  have hEmRevEq : (listScanRev aksStepFn (0, base) (List.replicate W₂ ())).2 = (aksOffsetsInBlock (base, W₂)).reverse := by
    have h := listScanRev_aksStepFn base W₂ 0
    simp only [add_zero, zero_add] at h
    have h2 : (List.range W₂).map (fun x => x) = List.range W₂ := List.map_id _
    rw [h2] at h
    have := congrArg List.reverse h; simpa [aksOffsetsInBlock] using this
  have hEmLen : (listBitEnc natEnc (aksOffsetsInBlock (base, W₂))).length ≤ 4 * ((W₂ + 1) * W) := by
    have hbd := br_listBitEnc_nat_le (aksOffsetsInBlock (base, W₂)) W (fun r hr =>
      le_trans (natEnc_length_mono (le_of_lt (mem_aksOffsetsInBlock.mp hr).1)) hW2L)
    have hcnt : (aksOffsetsInBlock (base, W₂)).length ≤ W₂ := by
      unfold aksOffsetsInBlock; exact le_trans (List.length_filter_le _ _) (by simp)
    have h1 : W₂ * (2 * W + 2) ≤ 4 * ((W₂ + 1) * W) := by
      have ha : 2 * W + 2 ≤ 4 * W := by omega
      calc _ ≤ (W₂ + 1) * (4 * W) := Nat.mul_le_mul (Nat.le_succ W₂) ha
        _ = 4 * ((W₂ + 1) * W) := by ring
    exact le_trans hbd (le_trans (Nat.mul_le_mul_right _ hcnt) h1)
  have hEmRevL : (listBitEnc natEnc (aksOffsetsInBlock (base, W₂)).reverse).length ≤ 4 * ((W₂ + 1) * W) := by
    rw [PrimeCounting.listBitEnc_reverse_length]; exact hEmLen
  -- Bound `listScanTime` and `listScanSpace` over `List.replicate W₂ ()`
  have hScanTS :
      PrimeCounting.listScanTime nat2Enc unitEnc natEnc aksStepFn (tmAksStep M).timeOf (0, base) (List.replicate W₂ ()) ≤
        10 ^ 41 * BT ∧
      PrimeCounting.listScanSpace nat2Enc unitEnc natEnc aksStepFn (tmAksStep M).spaceOf (0, base) (List.replicate W₂ ()) ≤
        10 ^ 41 * BS := by
    have hgen : ∀ (cnt r : ℕ), r + cnt ≤ W₂ →
        PrimeCounting.listScanTime nat2Enc unitEnc natEnc aksStepFn (tmAksStep M).timeOf (r, base + r) (List.replicate cnt ()) ≤
          cnt * (3 * 10 ^ 40 * W ^ 27 * (mulTimeBound M (2 * W) + 1)) ∧
        PrimeCounting.listScanSpace nat2Enc unitEnc natEnc aksStepFn (tmAksStep M).spaceOf (r, base + r) (List.replicate cnt ()) ≤
          2 * 10 ^ 40 * (W ^ 27 + mulSpace M (2 * W)) + 100 * W := by
      intro cnt; induction cnt with
      | zero =>
        intro r hrc
        simp only [List.replicate_zero, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, zero_mul, le_refl, true_and]
        have hrL' : (natEnc r).length ≤ W := le_trans (natEnc_length_mono (by omega : r ≤ base + W₂)) (by omega)
        have hcurL' : (natEnc (base + r)).length ≤ W := le_trans (natEnc_length_mono (by omega : base + r ≤ base + W₂)) (by omega)
        have hStLen : (nat2Enc (r, base + r)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
        clear * - hStLen hW; omega
      | succ cnt ih =>
        intro r hrc
        have hrL' : (natEnc r).length + 1 ≤ W := by
          have h1 := natEnc_length_mono (by omega : r ≤ base + W₂); omega
        have hcurL' : (natEnc (base + r)).length + 1 ≤ W := by
          have h1 := natEnc_length_mono (by omega : base + r ≤ base + W₂); omega
        have hst := tmAksStep_bounds M r (base + r) W hW hrL' hcurL'
        have hs : base + r + 1 = base + (r + 1) := by omega
        have hrec := ih (r + 1) (by omega)
        simp only [List.replicate_succ, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, aksStepFn, hs]
        have hStLen : (nat2Enc (r, base + r)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
        have hStLen1 : (nat2Enc (r + 1, base + (r + 1))).length ≤ 5 * W := by
          rw [pairBitEnc_length]; dsimp only
          have h1 := PrimeCounting.natEnc_length_succ_le r; have h2 := PrimeCounting.natEnc_length_succ_le (base + r)
          have h3 : base + r + 1 = base + (r + 1) := by omega
          rw [← h3]; clear * - h1 h2 hrL' hcurL'; omega
        have hEL : (listBitEnc natEnc (if decide (base + r).Prime then [r] else [])).length ≤ 4 * W := by
          split_ifs
          · rw [br_listBitEnc_cons_len]; simp only [listBitEnc, List.length_nil]; clear * - hrL' hW; omega
          · simp [listBitEnc]
        have hUL0 : (unitEnc ()).length = 0 := rfl
        have hW_TA : W ≤ W ^ 27 * (mulTimeBound M (2 * W) + 1) :=
          le_trans hW27 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have h1_TA : 1 ≤ W ^ 27 * (mulTimeBound M (2 * W) + 1) := le_trans hW hW_TA
        refine ⟨?_, ?_⟩
        · have h1 : (cnt + 1) * (3 * 10 ^ 40 * W ^ 27 * (mulTimeBound M (2 * W) + 1)) =
              3 * 10 ^ 40 * (W ^ 27 * (mulTimeBound M (2 * W) + 1)) +
                cnt * (3 * 10 ^ 40 * W ^ 27 * (mulTimeBound M (2 * W) + 1)) := by ring
          have h2 : 10 ^ 40 * W ^ 27 * (mulTimeBound M (2 * W) + 1) =
              10 ^ 40 * (W ^ 27 * (mulTimeBound M (2 * W) + 1)) := by ring
          rw [h1, hUL0]; rw [h2] at hst
          clear * - hst hrec hStLen hStLen1 hEL hW_TA h1_TA; omega
        · rw [hUL0]
          exact max_le (max_le (by clear * - hst; omega) (by clear * - hStLen hStLen1 hEL hW; omega)) hrec.2
    have h0 := hgen W₂ 0 (by omega)
    simp only [add_zero] at h0
    refine ⟨?_, ?_⟩
    · have h1 : W₂ * (3 * 10 ^ 40 * W ^ 27 * (mulTimeBound M (2 * W) + 1)) ≤ 3 * 10 ^ 40 * BT := by
        have hr : W₂ * (3 * 10 ^ 40 * W ^ 27 * (mulTimeBound M (2 * W) + 1)) =
            3 * 10 ^ 40 * (W₂ * W ^ 27 * (mulTimeBound M (2 * W) + 1)) := by ring
        rw [hr]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ W₂)))
      exact le_trans h0.1 (le_trans h1 (Nat.mul_le_mul_right _ (by decide)))
    · have h1 : W ^ 27 + mulSpace M (2 * W) ≤ BS := by dsimp only [BS]; omega
      clear * - h0 h1 hW_BS; omega
  -- Assemble the outer combinators cleanly
  have h0L : (natEnc 0).length ≤ 1 := by rw [natEnc_length_zero]; exact Nat.zero_le 1
  have hU0 : (unitEnc ()).length ≤ 0 := le_rfl
  have ⟨hF_t, hF_s⟩ := br_fst_ts natEnc natEnc p hBaseL hW2L
  have ⟨hS_t, hS_s⟩ := br_snd_ts natEnc natEnc p hBaseL hW2L
  have ⟨hC0_t, hC0_s⟩ := br_const_ts nat2Enc natEnc 0 p hInL h0L
  have ⟨hSt0_t, hSt0_s, hSt0_o⟩ := br_pair_ts _ _ p hC0_t hC0_s hF_t hF_s hInL h0L hBaseL
  have ⟨hCu_t, hCu_s⟩ := br_const_ts nat2Enc unitEnc () p hInL hU0
  have ⟨hUp_t, hUp_s, hUp_o⟩ := br_pair_ts _ _ p hS_t hS_s hCu_t hCu_s hInL hW2L hU0
  have hrep := hCrep (W₂, ()) trivial; dsimp only at hrep
  have hrep_bd : (W₂ + 1) * ((natEnc W₂).length + (unitEnc ()).length + 1) ≤ 2 * ((W₂ + 1) * W) := by
    have h1 : (natEnc W₂).length + (unitEnc ()).length + 1 ≤ 2 * W := by simp [unitEnc]; omega
    calc _ ≤ (W₂ + 1) * (2 * W) := Nat.mul_le_mul_left _ h1
      _ = 2 * ((W₂ + 1) * W) := by ring
  have hCrep_le : Crep ≤ C0 := by dsimp only [C0]; omega
  have hCrev_le : Crev ≤ C0 := by dsimp only [C0]; omega
  have hrep_t : (tmReplicate unitEnc).timeOf (W₂, ()) ≤ 2 * (C0 * BT) := by
    have := Nat.mul_le_mul hCrep_le (le_trans hrep_bd (Nat.mul_le_mul_left 2 hW2_BT))
    have hr : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
    exact le_trans hrep.1 (hr ▸ this)
  have hrep_s : (tmReplicate unitEnc).spaceOf (W₂, ()) ≤ 2 * (C0 * BS) := by
    have := Nat.mul_le_mul hCrep_le (le_trans hrep_bd (Nat.mul_le_mul_left 2 hW2_BS))
    have hr : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
    exact le_trans hrep.2.1 (hr ▸ this)
  have hUL_bd : (listBitEnc unitEnc (List.replicate W₂ ())).length ≤ 2 * ((W₂ + 1) * W) := by
    rw [hUL]; have : W₂ ≤ (W₂ + 1) * W := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hW); omega
  have ⟨hUn_t, hUn_s⟩ := br_comp_ts _ (tmReplicate unitEnc) p hUp_t hUp_s hrep_t hrep_s hInL hUp_o hUL_bd
  have ⟨hScIn_t, hScIn_s, hScIn_o⟩ := br_pair_ts _ _ p hSt0_t hSt0_s hUn_t hUn_s hInL hSt0_o hUL_bd
  have hScOutL : (pairBitEnc nat2Enc (listBitEnc natEnc) (listScanRev aksStepFn (0, base) (List.replicate W₂ ()))).length ≤
      20 * ((W₂ + 1) * W) := by
    rw [pairBitEnc_length, hScanEq, hEmRevEq]
    have h1 : (nat2Enc (W₂, base + W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 : W ≤ (W₂ + 1) * W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    clear * - h1 h2 hEmRevL hW; omega
  have hStFinL0 : (nat2Enc (W₂, base + W₂)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hSc_t : (tmListScanStream (tmAksStep M)).timeOf ((0, base), List.replicate W₂ ()) ≤ 10 ^ 42 * (C0 * BT) := by
    have ht := tmListScanStream_timeOf_le (tmAksStep M) ((0, base), List.replicate W₂ ())
    dsimp only at ht; rw [hScanEq, hUL] at ht
    have h1 : W₂ ≤ (W₂ + 1) * W := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hW)
    clear * - ht hScanTS hSt0L hStFinL0 h1 hW2_BT hW_BT h1_BT hBT_C; omega
  have hSc_s : (tmListScanStream (tmAksStep M)).spaceOf ((0, base), List.replicate W₂ ()) ≤ 10 ^ 42 * (C0 * BS) := by
    have hs := tmListScanStream_spaceOf_le (tmAksStep M) ((0, base), List.replicate W₂ ())
    dsimp only at hs; rw [hScanEq, hEmRevEq, hUL] at hs
    have h1 : W₂ ≤ (W₂ + 1) * W := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hW)
    clear * - hs hScanTS hSt0L hStFinL0 hEmRevL h1 hW2_BS hW_BS h1_BS hBS_C; omega
  have ⟨hMSc_t, hMSc_s⟩ := br_comp_ts _ _ p hScIn_t hScIn_s hSc_t hSc_s hInL hScIn_o hScOutL
  have hStFinL : (nat2Enc (listScanRev aksStepFn (0, base) (List.replicate W₂ ())).1).length ≤ 5 * W := by
    rw [hScanEq, pairBitEnc_length]; dsimp only; omega
  have hEmRevL' : (listBitEnc natEnc (listScanRev aksStepFn (0, base) (List.replicate W₂ ())).2).length ≤ 4 * ((W₂ + 1) * W) := by
    rw [hEmRevEq]; exact hEmRevL
  have ⟨hSnd_t, hSnd_s⟩ := br_snd_ts nat2Enc (listBitEnc natEnc) _ hStFinL hEmRevL'
  have ⟨hMRevIn_t, hMRevIn_s⟩ := br_comp_ts _ _ p hMSc_t hMSc_s hSnd_t hSnd_s hInL hScOutL hEmRevL'
  have hrev := hCrev (aksOffsetsInBlock (base, W₂)).reverse trivial; dsimp only at hrev
  have hrev_t : (tmListReverse natEnc).timeOf (listScanRev aksStepFn (0, base) (List.replicate W₂ ())).2 ≤ 5 * (C0 * BT) := by
    rw [hEmRevEq]
    have h1 : (listBitEnc natEnc (aksOffsetsInBlock (base, W₂)).reverse).length + 1 ≤ 5 * BT := by
      clear * - hEmRevL hW2_BT h1_BT; omega
    have hr : C0 * (5 * BT) = 5 * (C0 * BT) := by ring
    exact le_trans hrev.1 (hr ▸ Nat.mul_le_mul hCrev_le h1)
  have hrev_s : (tmListReverse natEnc).spaceOf (listScanRev aksStepFn (0, base) (List.replicate W₂ ())).2 ≤ 5 * (C0 * BS) := by
    rw [hEmRevEq]
    have h1 : (listBitEnc natEnc (aksOffsetsInBlock (base, W₂)).reverse).length + 1 ≤ 5 * BS := by
      clear * - hEmRevL hW2_BS h1_BS; omega
    have hr : C0 * (5 * BS) = 5 * (C0 * BS) := by ring
    exact le_trans hrev.2.1 (hr ▸ Nat.mul_le_mul hCrev_le h1)
  have hOutL' : (listBitEnc natEnc (listScanRev aksStepFn (0, base) (List.replicate W₂ ())).2.reverse).length ≤ 4 * ((W₂ + 1) * W) := by
    rw [hEmRevEq, List.reverse_reverse]; exact hEmLen
  have ⟨hAll_t, hAll_s⟩ := br_comp_ts _ (tmListReverse natEnc) p hMRevIn_t hMRevIn_s hrev_t hrev_s hInL hEmRevL' hOutL'
  have hmT : 10 ^ 44 * C0 * BT = 10 ^ 44 * (C0 * BT) := by ring
  have hmS : 10 ^ 44 * C0 * BS = 10 ^ 44 * (C0 * BS) := by ring
  refine ⟨?_, ?_⟩
  · change (TM2Spec.comp _ (tmListReverse natEnc)).timeOf p ≤ 10 ^ 44 * C0 * BT
    rw [hmT]; clear * - hAll_t hW2_BT hW_BT h1_BT hBT_C; omega
  · change (TM2Spec.comp _ (tmListReverse natEnc)).spaceOf p ≤ 10 ^ 44 * C0 * BS
    rw [hmS]; clear * - hAll_s hW2_BS hW_BS h1_BS hBS_C; omega

attribute [irreducible] tmAksOffsetsInBlock

/-! ## Section 3: Linear-Scan Boundary-Count Slicer (`sliceBlockCounts`, `tmSliceBlockCounts`) -/

private def sliceCntStepFn (q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) :
    List ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let lo := q.1.1.1; let hi := q.1.1.2
  let idx := q.1.2.1; let prev := q.1.2.2; let cur := q.2
  (if decide (lo ≤ idx) && decide (idx < hi) then [cur - prev] else [],
   ((lo, hi), (idx + 1, cur)))

/-- Extract per-`W₂`-block prime counts for blocks `j ∈ [j0, j0 + numW2)` from `piBnd`
where `piBnd[j] = π((j + 1) * W₂ - 1)`. -/
def sliceBlockCounts (p : (ℕ × ℕ) × List ℕ) : List ℕ :=
  (listScanRev sliceCntStepFn ((p.1.1, p.1.1 + p.1.2), (0, 0)) p.2).2.reverse

private lemma listScanRev_sliceCntStepFn (lo hi : ℕ) :
    ∀ (xs : List ℕ) (idx prev : ℕ),
      (listScanRev sliceCntStepFn ((lo, hi), (idx, prev)) xs).2.reverse =
        ((List.range xs.length).filter (fun k => decide (lo ≤ idx + k) && decide (idx + k < hi))).map
          (fun k => xs.getD k 0 - if k = 0 then prev else xs.getD (k - 1) 0)
  | [], _, _ => by simp [listScanRev]
  | x :: xs, idx, prev => by
    have ih := listScanRev_sliceCntStepFn lo hi xs (idx + 1) x
    simp only [listScanRev, sliceCntStepFn, List.length_cons]
    have hrest :
        (((List.range xs.length).filter (fun k => decide (lo ≤ idx + (k + 1)) && decide (idx + (k + 1) < hi))).map
          (fun k => (x :: xs).getD (k + 1) 0 - if k + 1 = 0 then prev else (x :: xs).getD k 0)) =
        ((List.range xs.length).filter (fun k => decide (lo ≤ idx + 1 + k) && decide (idx + 1 + k < hi))).map
          (fun k => xs.getD k 0 - if k = 0 then x else xs.getD (k - 1) 0) := by
      have hf : (List.range xs.length).filter (fun k => decide (lo ≤ idx + (k + 1)) && decide (idx + (k + 1) < hi)) =
          (List.range xs.length).filter (fun k => decide (lo ≤ idx + 1 + k) && decide (idx + 1 + k < hi)) := by
        apply List.filter_congr; intro k _; have hadd : idx + (k + 1) = idx + 1 + k := by omega
        simp only [hadd]
      rw [hf]
      apply List.map_congr_left; intro k _
      cases k with
      | zero => simp
      | succ k => simp
    have hstep_rhs :
        ((List.range (xs.length + 1)).filter (fun k => decide (lo ≤ idx + k) && decide (idx + k < hi))).map
          (fun k => (x :: xs).getD k 0 - if k = 0 then prev else (x :: xs).getD (k - 1) 0) =
        (if decide (lo ≤ idx) && decide (idx < hi) then [x - prev] else []) ++
          ((List.range xs.length).filter (fun k => decide (lo ≤ idx + 1 + k) && decide (idx + 1 + k < hi))).map
            (fun k => xs.getD k 0 - if k = 0 then x else xs.getD (k - 1) 0) := by
      rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
      simp only [add_zero]
      cases h0 : decide (lo ≤ idx) && decide (idx < hi) with
      | true =>
        simp only [↓reduceIte, List.map_cons, List.getD_cons_zero, List.singleton_append, List.map_map]
        exact congrArg ((x - prev) :: ·) hrest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map_map]
        exact hrest
    rw [hstep_rhs]
    cases h0 : decide (lo ≤ idx) && decide (idx < hi) with
    | true =>
      simp only [↓reduceIte, List.reverse_append, List.reverse_singleton, List.singleton_append, ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append, ih]

lemma primePi_sub_eq_card_Ico {a b : ℕ} (hab : a ≤ b) :
    PrimeMTM.primePi b - PrimeMTM.primePi a = ((Finset.Ioc a b).filter Nat.Prime).card := by
  unfold PrimeMTM.primePi
  have hsub : (Finset.Icc 1 a).filter Nat.Prime ⊆ (Finset.Icc 1 b).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab)
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨_, hpb⟩, hp⟩, hnot⟩
    have hgt : a < p := by
      by_contra hle; exact hnot ⟨⟨hp.one_le, by omega⟩, hp⟩
    exact ⟨⟨hgt, hpb⟩, hp⟩
  · rintro ⟨⟨hpa, hpb⟩, hp⟩
    exact ⟨⟨⟨hp.one_le, hpb⟩, hp⟩, fun h => by omega⟩

lemma sliceBlockCounts_length_le (j0 numW2 : ℕ) (piBnd : List ℕ) :
    (sliceBlockCounts ((j0, numW2), piBnd)).length ≤ piBnd.length := by
  unfold sliceBlockCounts
  rw [listScanRev_sliceCntStepFn, List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

lemma sliceBlockCounts_mem_natEnc_le (j0 numW2 W : ℕ) (piBnd : List ℕ)
    (hElem : ∀ x ∈ piBnd, (natEnc x).length ≤ W) :
    ∀ c ∈ sliceBlockCounts ((j0, numW2), piBnd), (natEnc c).length ≤ W := by
  intro c hc
  unfold sliceBlockCounts at hc
  rw [listScanRev_sliceCntStepFn] at hc
  rcases List.mem_map.mp hc with ⟨k, hk, rfl⟩
  have hk_lt : k < piBnd.length := List.mem_range.mp (List.mem_filter.mp hk).1
  have hmem : piBnd.getD k 0 ∈ piBnd := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]; exact List.getElem_mem hk_lt
  exact le_trans (natEnc_length_sub_le _ _) (hElem _ hmem)

/-- Exact prime-count specification of `sliceBlockCounts` on `tmBatchPrimeCount`'s output array `piBnd`. -/
theorem sliceBlockCounts_spec {W₂ j0 numW2 : ℕ} (hW₂ : 1 ≤ W₂) (piBnd : List ℕ)
    (hlen : j0 + numW2 ≤ piBnd.length)
    (hpi : ∀ j < piBnd.length, piBnd.getD j 0 = PrimeMTM.primePi ((j + 1) * W₂ - 1)) :
    sliceBlockCounts ((j0, numW2), piBnd) =
      (List.range numW2).map (fun k => ((Finset.Ico ((j0 + k) * W₂) ((j0 + k + 1) * W₂)).filter Nat.Prime).card) := by
  unfold sliceBlockCounts
  rw [listScanRev_sliceCntStepFn]
  have hfilt : (List.range piBnd.length).filter (fun k => decide (j0 ≤ 0 + k) && decide (0 + k < j0 + numW2)) =
      (List.range numW2).map (j0 + ·) := by
    have h1 : (List.range piBnd.length).filter (fun k => decide (j0 ≤ 0 + k) && decide (0 + k < j0 + numW2)) =
        (List.range piBnd.length).filter (fun k => decide (j0 ≤ k ∧ k < j0 + numW2)) := by
      apply List.filter_congr; intro k _; simp
    rw [h1]
    -- Both are strictly increasing with the exact same elements
    have hpw1 : ((List.range piBnd.length).filter (fun k => decide (j0 ≤ k ∧ k < j0 + numW2))).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    have hpw2 : ((List.range numW2).map (j0 + ·)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun {a b} hab => by omega)
    have hperm : ((List.range piBnd.length).filter (fun k => decide (j0 ≤ k ∧ k < j0 + numW2))).Perm
        ((List.range numW2).map (j0 + ·)) := by
      rw [List.perm_ext_iff_of_nodup (hpw1.imp ne_of_lt) (hpw2.imp ne_of_lt)]
      intro x; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨_, hx1, hx2⟩; exact ⟨x - j0, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨by omega, by omega, by omega⟩
    exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      (hpw1.imp le_of_lt) (hpw2.imp le_of_lt)
  rw [hfilt, List.map_map]
  apply List.map_congr_left
  intro k hk
  have hk_lt : k < numW2 := List.mem_range.mp hk
  dsimp only [Function.comp_apply]
  have hcur := hpi (j0 + k) (by omega)
  rw [hcur]
  by_cases hj0 : j0 + k = 0
  · simp only [hj0, ↓reduceIte, Nat.sub_zero, zero_add, one_mul, zero_mul]
    unfold PrimeMTM.primePi
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨_, hpb⟩, hp⟩; exact ⟨⟨Nat.zero_le p, by omega⟩, hp⟩
    · rintro ⟨⟨_, hpb⟩, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  · simp only [hj0, ↓reduceIte]
    have hprev := hpi (j0 + k - 1) (by omega)
    have hpred : j0 + k - 1 + 1 = j0 + k := by omega
    rw [hprev, hpred]
    have hle : (j0 + k) * W₂ - 1 ≤ (j0 + k + 1) * W₂ - 1 := by
      have : (j0 + k) * W₂ ≤ (j0 + k + 1) * W₂ := Nat.mul_le_mul_right W₂ (by omega)
      omega
    rw [primePi_sub_eq_card_Ico hle]
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
    have hpos1 : 1 ≤ (j0 + k) * W₂ := Nat.mul_pos (by omega) hW₂
    have hpos2 : 1 ≤ (j0 + k + 1) * W₂ := Nat.mul_pos (by omega) hW₂
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, by omega⟩, hp⟩

private noncomputable def tmSliceCntStep :
    TM2Spec (pairBitEnc TapeSubroutines.nat4Enc natEnc) (pairBitEnc (listBitEnc natEnc) TapeSubroutines.nat4Enc) sliceCntStepFn :=
  let ea := pairBitEnc TapeSubroutines.nat4Enc natEnc
  let mSt := TM2Spec.fst TapeSubroutines.nat4Enc natEnc
  let mLH := TM2Spec.comp mSt (TM2Spec.fst nat2Enc nat2Enc)
  let mIP := TM2Spec.comp mSt (TM2Spec.snd nat2Enc nat2Enc)
  let mLo := TM2Spec.comp mLH (TM2Spec.fst natEnc natEnc)
  let mHi := TM2Spec.comp mLH (TM2Spec.snd natEnc natEnc)
  let mIdx := TM2Spec.comp mIP (TM2Spec.fst natEnc natEnc)
  let mPrev := TM2Spec.comp mIP (TM2Spec.snd natEnc natEnc)
  let mCur := TM2Spec.snd TapeSubroutines.nat4Enc natEnc
  let mC1 := TM2Spec.comp (TM2Spec.pair mLo mIdx) tmNatLe
  let mC2 := TM2Spec.comp (TM2Spec.pair mIdx mHi) tmNatLt
  let mInR := TM2Spec.cond mC1 mC2 (TM2Spec.const ea boolBitEnc false)
  let mDiff := TM2Spec.comp (TM2Spec.pair mCur mPrev) tmNatSub
  let mSing := TM2Spec.comp (TM2Spec.pair mDiff (TM2Spec.const ea (listBitEnc natEnc) [])) (tmListCons natEnc)
  let mEmit := TM2Spec.cond mInR mSing (TM2Spec.const ea (listBitEnc natEnc) [])
  let mIdx1 := TM2Spec.comp (TM2Spec.pair mIdx (TM2Spec.const ea natEnc 1)) tmNatAdd
  let mRaw := TM2Spec.pair mEmit (TM2Spec.pair mLH (TM2Spec.pair mIdx1 mCur))
  tmSpecCongr mRaw (fun q => by
    dsimp only [sliceCntStepFn]; cases decide (q.1.1.1 ≤ q.1.2.1) <;> cases decide (q.1.2.1 < q.1.1.2) <;> rfl)

private lemma tmSliceCntStep_bounds (lo hi idx prev cur W : ℕ)
    (hW : 1 ≤ W) (hlo : (natEnc lo).length ≤ W) (hhi : (natEnc hi).length ≤ W)
    (hidx : (natEnc idx).length + 1 ≤ W) (hprev : (natEnc prev).length ≤ W) (hcur : (natEnc cur).length ≤ W) :
    tmSliceCntStep.timeOf (((lo, hi), (idx, prev)), cur) ≤ 10 ^ 6 * W ∧
    tmSliceCntStep.spaceOf (((lo, hi), (idx, prev)), cur) ≤ 10 ^ 5 * W := by
  let q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ := (((lo, hi), (idx, prev)), cur)
  have hidxL : (natEnc idx).length ≤ W := by omega
  have hidx1L : (natEnc (idx + 1)).length ≤ W := le_trans (PrimeCounting.natEnc_length_succ_le idx) hidx
  have hdiffL : (natEnc (cur - prev)).length ≤ W := le_trans (natEnc_length_sub_le cur prev) hcur
  have hLHL : (nat2Enc (lo, hi)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hIPL : (nat2Enc (idx, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hStL : (TapeSubroutines.nat4Enc ((lo, hi), (idx, prev))).length ≤ 17 * W := by rw [pairBitEnc_length]; dsimp only; clear * - hLHL hIPL hW; omega
  have hInL : (pairBitEnc TapeSubroutines.nat4Enc natEnc q).length ≤ 37 * W := by rw [pairBitEnc_length]; dsimp only [q]; clear * - hStL hcur hW; omega
  have hSingL : (listBitEnc natEnc [cur - prev]).length ≤ 4 * W := by
    rw [br_listBitEnc_cons_len]; simp only [listBitEnc, List.length_nil]; clear * - hdiffL hW; omega
  have hEmitL : (listBitEnc natEnc (if decide (lo ≤ idx) && decide (idx < hi) then [cur - prev] else [])).length ≤ 4 * W := by
    split_ifs
    · exact hSingL
    · simp [listBitEnc]
  have ⟨hSt_t, hSt_s⟩ := br_fst_ts TapeSubroutines.nat4Enc natEnc q hStL hcur
  have ⟨hCur_t, hCur_s⟩ := br_snd_ts TapeSubroutines.nat4Enc natEnc q hStL hcur
  have ⟨hLHf_t, hLHf_s⟩ := br_fst_ts nat2Enc nat2Enc ((lo, hi), (idx, prev)) hLHL hIPL
  have ⟨hIPf_t, hIPf_s⟩ := br_snd_ts nat2Enc nat2Enc ((lo, hi), (idx, prev)) hLHL hIPL
  have ⟨hLH_t, hLH_s⟩ := br_comp_ts _ _ q hSt_t hSt_s hLHf_t hLHf_s hInL hStL hLHL
  have ⟨hIP_t, hIP_s⟩ := br_comp_ts _ _ q hSt_t hSt_s hIPf_t hIPf_s hInL hStL hIPL
  have ⟨hLo_t, hLo_s⟩ := br_comp_ts _ (TM2Spec.fst natEnc natEnc) q hLH_t hLH_s (br_fst_ts natEnc natEnc (lo, hi) hlo hhi).1 (br_fst_ts natEnc natEnc (lo, hi) hlo hhi).2 hInL hLHL hlo
  have ⟨hHi_t, hHi_s⟩ := br_comp_ts _ (TM2Spec.snd natEnc natEnc) q hLH_t hLH_s (br_snd_ts natEnc natEnc (lo, hi) hlo hhi).1 (br_snd_ts natEnc natEnc (lo, hi) hlo hhi).2 hInL hLHL hhi
  have ⟨hIdx_t, hIdx_s⟩ := br_comp_ts _ (TM2Spec.fst natEnc natEnc) q hIP_t hIP_s (br_fst_ts natEnc natEnc (idx, prev) hidxL hprev).1 (br_fst_ts natEnc natEnc (idx, prev) hidxL hprev).2 hInL hIPL hidxL
  have ⟨hPrev_t, hPrev_s⟩ := br_comp_ts _ (TM2Spec.snd natEnc natEnc) q hIP_t hIP_s (br_snd_ts natEnc natEnc (idx, prev) hidxL hprev).1 (br_snd_ts natEnc natEnc (idx, prev) hidxL hprev).2 hInL hIPL hprev
  have ⟨hC1p_t, hC1p_s, hC1p_o⟩ := br_pair_ts _ _ q hLo_t hLo_s hIdx_t hIdx_s hInL hlo hidxL
  have ⟨hC2p_t, hC2p_s, hC2p_o⟩ := br_pair_ts _ _ q hIdx_t hIdx_s hHi_t hHi_s hInL hidxL hhi
  have hle_t : tmNatLe.timeOf (lo, idx) ≤ 60 * W := le_trans (tmNatLe_timeOf_le _) (by dsimp only; clear * - hlo hidxL hW; omega)
  have hle_s : tmNatLe.spaceOf (lo, idx) ≤ 30 * W := le_trans (tmNatLe_spaceOf_le _) (by dsimp only; clear * - hlo hidxL hW; omega)
  have hlt_t : tmNatLt.timeOf (idx, hi) ≤ 60 * W := le_trans (tmNatLt_timeOf_le _) (by dsimp only; clear * - hidxL hhi hW; omega)
  have hlt_s : tmNatLt.spaceOf (idx, hi) ≤ 30 * W := le_trans (tmNatLt_spaceOf_le _) (by dsimp only; clear * - hidxL hhi hW; omega)
  have hB1 : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have ⟨hC1_t, hC1_s⟩ := br_comp_ts _ tmNatLe q hC1p_t hC1p_s hle_t hle_s hInL hC1p_o (hB1 _)
  have ⟨hC2_t, hC2_s⟩ := br_comp_ts _ tmNatLt q hC2p_t hC2p_s hlt_t hlt_s hInL hC2p_o (hB1 _)
  have ⟨hCF_t, hCF_s⟩ := br_const_ts (pairBitEnc TapeSubroutines.nat4Enc natEnc) boolBitEnc false q hInL (hB1 false)
  let ea := pairBitEnc TapeSubroutines.nat4Enc natEnc
  let mSt := TM2Spec.fst TapeSubroutines.nat4Enc natEnc
  let mLH := TM2Spec.comp mSt (TM2Spec.fst nat2Enc nat2Enc)
  let mIP := TM2Spec.comp mSt (TM2Spec.snd nat2Enc nat2Enc)
  let mLo := TM2Spec.comp mLH (TM2Spec.fst natEnc natEnc)
  let mHi := TM2Spec.comp mLH (TM2Spec.snd natEnc natEnc)
  let mIdx := TM2Spec.comp mIP (TM2Spec.fst natEnc natEnc)
  let mPrev := TM2Spec.comp mIP (TM2Spec.snd natEnc natEnc)
  let mCur := TM2Spec.snd TapeSubroutines.nat4Enc natEnc
  let mC1 := TM2Spec.comp (TM2Spec.pair mLo mIdx) tmNatLe
  let mC2 := TM2Spec.comp (TM2Spec.pair mIdx mHi) tmNatLt
  let mCF := TM2Spec.const ea boolBitEnc false
  let mInR := TM2Spec.cond mC1 mC2 mCF
  let mDiff := TM2Spec.comp (TM2Spec.pair mCur mPrev) tmNatSub
  let mCNil := TM2Spec.const ea (listBitEnc natEnc) []
  let mSing := TM2Spec.comp (TM2Spec.pair mDiff mCNil) (tmListCons natEnc)
  have hbr1_t : (if decide (lo ≤ idx) then mC2.timeOf q else mCF.timeOf q) ≤ 2 * 10 ^ 4 * W := by
    split_ifs <;> dsimp only [mC2, mCF, mIdx, mHi, mIP, mLH, mSt, ea] <;> clear * - hC2_t hCF_t hW <;> omega
  have hbr1_s : (if decide (lo ≤ idx) then mC2.spaceOf q else mCF.spaceOf q) ≤ 3000 * W := by
    split_ifs <;> dsimp only [mC2, mCF, mIdx, mHi, mIP, mLH, mSt, ea] <;> clear * - hC2_s hCF_s hW <;> omega
  have ⟨hInR_t, hInR_s⟩ := br_cond_ts mC1 mC2 mCF q hC1_t hC1_s hbr1_t hbr1_s hInL (hB1 _)
  have ⟨hDp_t, hDp_s, hDp_o⟩ := br_pair_ts _ _ q hCur_t hCur_s hPrev_t hPrev_s hInL hcur hprev
  have hsub_t : tmNatSub.timeOf (cur, prev) ≤ 60 * W := le_trans (tmNatSub_timeOf_le _) (by dsimp only; clear * - hcur hprev hW; omega)
  have hsub_s : tmNatSub.spaceOf (cur, prev) ≤ 30 * W := le_trans (tmNatSub_spaceOf_le _) (by dsimp only; clear * - hcur hprev hW; omega)
  have ⟨hDiff_t, hDiff_s⟩ := br_comp_ts _ tmNatSub q hDp_t hDp_s hsub_t hsub_s hInL hDp_o hdiffL
  have hNil0 : (listBitEnc natEnc ([] : List ℕ)).length ≤ 0 := le_rfl
  have ⟨hCNil_t, hCNil_s⟩ := br_const_ts (pairBitEnc TapeSubroutines.nat4Enc natEnc) (listBitEnc natEnc) [] q hInL hNil0
  have ⟨hSp_t, hSp_s, hSp_o⟩ := br_pair_ts _ _ q hDiff_t hDiff_s hCNil_t hCNil_s hInL hdiffL hNil0
  have hcons_t : (tmListCons natEnc).timeOf (cur - prev, []) ≤ 40 * W := by
    have h := tmListCons_timeOf_le natEnc (cur - prev, []); simp only [listBitEnc, List.length_nil] at h; clear * - h hdiffL hW; omega
  have hcons_s : (tmListCons natEnc).spaceOf (cur - prev, []) ≤ 20 * W := by
    have h := tmListCons_spaceOf_le natEnc (cur - prev, []); simp only [listBitEnc, List.length_nil] at h; clear * - h hdiffL hW; omega
  have ⟨hSing_t, hSing_s⟩ := br_comp_ts _ (tmListCons natEnc) q hSp_t hSp_s hcons_t hcons_s hInL hSp_o hSingL
  have hbr2_t : (if (if decide (lo ≤ idx) then decide (idx < hi) else false) then mSing.timeOf q else mCNil.timeOf q) ≤ 5 * 10 ^ 4 * W := by
    split_ifs <;> dsimp only [mSing, mCNil, mDiff, mCur, mPrev, mIP, mSt, ea] <;> clear * - hSing_t hCNil_t hW <;> omega
  have hbr2_s : (if (if decide (lo ≤ idx) then decide (idx < hi) else false) then mSing.spaceOf q else mCNil.spaceOf q) ≤ 6000 * W := by
    split_ifs <;> dsimp only [mSing, mCNil, mDiff, mCur, mPrev, mIP, mSt, ea] <;> clear * - hSing_s hCNil_s hW <;> omega
  have hEmitL' : (listBitEnc natEnc (if (if decide (lo ≤ idx) then decide (idx < hi) else false) then [cur - prev] else [])).length ≤ 4 * W := by
    split_ifs <;> first | exact hSingL | simp [listBitEnc]
  have ⟨hEm_t, hEm_s⟩ := br_cond_ts mInR mSing mCNil q hInR_t hInR_s hbr2_t hbr2_s hInL hEmitL'
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have ⟨hC1c_t, hC1c_s⟩ := br_const_ts (pairBitEnc TapeSubroutines.nat4Enc natEnc) natEnc 1 q hInL h1L
  have ⟨hI1p_t, hI1p_s, hI1p_o⟩ := br_pair_ts _ _ q hIdx_t hIdx_s hC1c_t hC1c_s hInL hidxL h1L
  have hadd_t : tmNatAdd.timeOf (idx, 1) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [natEnc_length_one]; clear * - hidxL hW; omega)
  have hadd_s : tmNatAdd.spaceOf (idx, 1) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [natEnc_length_one]; clear * - hidxL hW; omega)
  have ⟨hI1_t, hI1_s⟩ := br_comp_ts _ tmNatAdd q hI1p_t hI1p_s hadd_t hadd_s hInL hI1p_o hidx1L
  have ⟨hN2_t, hN2_s, hN2_o⟩ := br_pair_ts _ _ q hI1_t hI1_s hCur_t hCur_s hInL hidx1L hcur
  have ⟨hNSt_t, hNSt_s, hNSt_o⟩ := br_pair_ts _ _ q hLH_t hLH_s hN2_t hN2_s hInL hLHL hN2_o
  have ⟨hAll_t, hAll_s, _⟩ := br_pair_ts _ _ q hEm_t hEm_s hNSt_t hNSt_s hInL hEmitL' hNSt_o
  dsimp only [mInR, mC1, mC2, mCF, mSing, mCNil, mDiff, mLo, mHi, mIdx, mPrev, mCur, mIP, mLH, mSt, ea] at hAll_t hAll_s
  refine ⟨?_, ?_⟩
  · change (TM2Spec.pair _ _).timeOf q ≤ _; clear * - hAll_t hW; omega
  · change (TM2Spec.pair _ _).spaceOf q ≤ _; clear * - hAll_s hW; omega

attribute [irreducible] tmSliceCntStep

/-- Linear-scan `TM2Spec` slicing per-`W₂`-block counts from `piBnd`. -/
noncomputable def tmSliceBlockCounts :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc)) (listBitEnc natEnc) sliceBlockCounts :=
  let ea := pairBitEnc nat2Enc (listBitEnc natEnc)
  let mJ0 := TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc natEnc)) (TM2Spec.fst natEnc natEnc)
  let mNum := TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc natEnc)) (TM2Spec.snd natEnc natEnc)
  let mHi := TM2Spec.comp (TM2Spec.pair mJ0 mNum) tmNatAdd
  let mSt0 := TM2Spec.pair (TM2Spec.pair mJ0 mHi) (TM2Spec.const ea nat2Enc (0, 0))
  let mScan := TM2Spec.comp (TM2Spec.pair mSt0 (TM2Spec.snd nat2Enc (listBitEnc natEnc)))
    (tmListScanStream tmSliceCntStep)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd TapeSubroutines.nat4Enc (listBitEnc natEnc))) (tmListReverse natEnc)
  tmSpecCongr mRaw (fun _ => rfl)

lemma tmSliceBlockCounts_bounds :
    ∃ C : ℕ, ∀ (j0 numW2 W : ℕ) (piBnd : List ℕ),
      1 ≤ W → (natEnc (j0 + numW2)).length ≤ W → (natEnc piBnd.length).length + 1 ≤ W →
      (∀ x ∈ piBnd, (natEnc x).length ≤ W) →
      tmSliceBlockCounts.timeOf ((j0, numW2), piBnd) ≤ C * ((piBnd.length + 1) * W) ∧
      tmSliceBlockCounts.spaceOf ((j0, numW2), piBnd) ≤ C * ((piBnd.length + 1) * W) := by
  obtain ⟨Crev, hCrev⟩ := hasTSO_tmListReverse natEnc
  let C0 := Crev + 1
  refine ⟨10 ^ 9 * C0, fun j0 numW2 W piBnd hW hHiW hLenW hElemW => ?_⟩
  let p : (ℕ × ℕ) × List ℕ := ((j0, numW2), piBnd)
  let K := (piBnd.length + 1) * W
  have hW_K : W ≤ K := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hJ0L : (natEnc j0).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right j0 numW2)) hHiW
  have hNumL : (natEnc numW2).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left numW2 j0)) hHiW
  have hJNL : (nat2Enc (j0, numW2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hPiL : (listBitEnc natEnc piBnd).length ≤ 4 * K := by
    have h1 := br_listBitEnc_nat_le piBnd W hElemW
    have h2 : piBnd.length * (2 * W + 2) ≤ 4 * K := by
      have ha : 2 * W + 2 ≤ 4 * W := by omega
      calc _ ≤ (piBnd.length + 1) * (4 * W) := Nat.mul_le_mul (Nat.le_succ _) ha
        _ = 4 * K := by dsimp only [K]; ring
    exact le_trans h1 h2
  have hInL : (pairBitEnc nat2Enc (listBitEnc natEnc) p).length ≤ 16 * K := by
    rw [pairBitEnc_length]; dsimp only [p]; clear * - hJNL hPiL hW_K h1_K; omega
  -- Bound final state & emitted reversed list of `listScanRev sliceCntStepFn`
  have hScanMeta :
      ∀ (xs : List ℕ) (idx prev : ℕ),
        idx + xs.length ≤ piBnd.length → (natEnc prev).length ≤ W → (∀ x ∈ xs, (natEnc x).length ≤ W) →
        (TapeSubroutines.nat4Enc (listScanRev sliceCntStepFn ((j0, j0 + numW2), (idx, prev)) xs).1).length ≤ 17 * W ∧
        (listBitEnc natEnc (listScanRev sliceCntStepFn ((j0, j0 + numW2), (idx, prev)) xs).2).length ≤
          4 * ((xs.length + 1) * W) ∧
        PrimeCounting.listScanTime TapeSubroutines.nat4Enc natEnc natEnc sliceCntStepFn tmSliceCntStep.timeOf
          ((j0, j0 + numW2), (idx, prev)) xs ≤ xs.length * (3 * 10 ^ 6 * W) ∧
        PrimeCounting.listScanSpace TapeSubroutines.nat4Enc natEnc natEnc sliceCntStepFn tmSliceCntStep.spaceOf
          ((j0, j0 + numW2), (idx, prev)) xs ≤ 2 * 10 ^ 5 * W := by
    intro xs
    induction xs with
    | nil =>
      intro idx prev hix hpr _
      simp only [listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, listBitEnc, List.length_nil]
      have hidxW : (natEnc idx).length ≤ W := le_trans (natEnc_length_mono (by omega : idx ≤ piBnd.length)) (by omega)
      have hStL : (TapeSubroutines.nat4Enc ((j0, j0 + numW2), (idx, prev))).length ≤ 17 * W := by
        rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]; dsimp only; clear * - hJ0L hHiW hidxW hpr hW; omega
      refine ⟨hStL, Nat.zero_le _, Nat.zero_le _, by clear * - hStL hW; omega⟩
    | cons x rest ih =>
      intro idx prev hix hpr hxall
      have hxW : (natEnc x).length ≤ W := hxall x (List.mem_cons_self ..)
      have hidx1W : (natEnc idx).length + 1 ≤ W := by
        have h1 := natEnc_length_mono (by simp at hix; omega : idx ≤ piBnd.length); omega
      have hrec := ih (idx + 1) x (by simp at hix; omega) hxW (fun y hy => hxall y (List.mem_cons_of_mem x hy))
      have hst := tmSliceCntStep_bounds j0 (j0 + numW2) idx prev x W hW hJ0L hHiW hidx1W hpr hxW
      simp only [listScanRev, sliceCntStepFn, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_cons]
      have hEL : (listBitEnc natEnc (if decide (j0 ≤ idx) && decide (idx < j0 + numW2) then [x - prev] else [])).length ≤ 4 * W := by
        split_ifs
        · rw [br_listBitEnc_cons_len]; simp only [listBitEnc, List.length_nil]
          have := natEnc_length_sub_le x prev; clear * - this hxW hW; omega
        · simp [listBitEnc]
      have hS1L : (TapeSubroutines.nat4Enc ((j0, j0 + numW2), (idx, prev))).length ≤ 17 * W := by
        rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]; dsimp only; clear * - hJ0L hHiW hidx1W hpr hW; omega
      have hS2L : (TapeSubroutines.nat4Enc ((j0, j0 + numW2), (idx + 1, x))).length ≤ 17 * W := by
        rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]; dsimp only
        have := PrimeCounting.natEnc_length_succ_le idx; clear * - this hJ0L hHiW hidx1W hxW hW; omega
      refine ⟨hrec.1, ?_, ?_, ?_⟩
      · rw [listBitEnc_append, List.length_append]
        have hr : 4 * ((rest.length + 1 + 1) * W) = 4 * ((rest.length + 1) * W) + 4 * W := by ring
        rw [hr]; exact Nat.add_le_add hrec.2.1 hEL
      · have hr : (rest.length + 1) * (3 * 10 ^ 6 * W) = 3 * 10 ^ 6 * W + rest.length * (3 * 10 ^ 6 * W) := by ring
        rw [hr]; clear * - hst hrec hS1L hS2L hEL hxW hW; omega
      · exact max_le (max_le (by clear * - hst hW; omega) (by clear * - hS1L hS2L hEL hxW hW; omega)) hrec.2.2.2
  have hMeta := hScanMeta piBnd 0 0 (by omega) (by rw [natEnc_length_zero]; omega) hElemW
  have hEmRevL : (listBitEnc natEnc (listScanRev sliceCntStepFn ((j0, j0 + numW2), (0, 0)) piBnd).2).length ≤ 4 * K := hMeta.2.1
  have hOutL : (listBitEnc natEnc (sliceBlockCounts p)).length ≤ 4 * K := by
    unfold sliceBlockCounts; rw [PrimeCounting.listBitEnc_reverse_length]; exact hEmRevL
  have ⟨hF_t, hF_s⟩ := br_fst_ts nat2Enc (listBitEnc natEnc) p hJNL hPiL
  have ⟨hS_t, hS_s⟩ := br_snd_ts nat2Enc (listBitEnc natEnc) p hJNL hPiL
  have ⟨hJ0_t, hJ0_s⟩ := br_comp_ts _ (TM2Spec.fst natEnc natEnc) p hF_t hF_s (br_fst_ts natEnc natEnc (j0, numW2) hJ0L hNumL).1 (br_fst_ts natEnc natEnc (j0, numW2) hJ0L hNumL).2 hInL hJNL hJ0L
  have ⟨hNum_t, hNum_s⟩ := br_comp_ts _ (TM2Spec.snd natEnc natEnc) p hF_t hF_s (br_snd_ts natEnc natEnc (j0, numW2) hJ0L hNumL).1 (br_snd_ts natEnc natEnc (j0, numW2) hJ0L hNumL).2 hInL hJNL hNumL
  have ⟨hHp_t, hHp_s, hHp_o⟩ := br_pair_ts _ _ p hJ0_t hJ0_s hNum_t hNum_s hInL hJ0L hNumL
  have hadd_t : tmNatAdd.timeOf (j0, numW2) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; clear * - hJ0L hNumL hW; omega)
  have hadd_s : tmNatAdd.spaceOf (j0, numW2) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; clear * - hJ0L hNumL hW; omega)
  have ⟨hHi_t, hHi_s⟩ := br_comp_ts _ tmNatAdd p hHp_t hHp_s hadd_t hadd_s hInL hHp_o hHiW
  have ⟨hLH_t, hLH_s, hLH_o⟩ := br_pair_ts _ _ p hJ0_t hJ0_s hHi_t hHi_s hInL hJ0L hHiW
  have hZ2L : (nat2Enc (0, 0)).length ≤ 2 := by rw [pairBitEnc_length]; simp [natEnc_length_zero]
  have ⟨hCZ_t, hCZ_s⟩ := br_const_ts (pairBitEnc nat2Enc (listBitEnc natEnc)) nat2Enc (0, 0) p hInL hZ2L
  have ⟨hSt0_t, hSt0_s, hSt0_o⟩ := br_pair_ts _ _ p hLH_t hLH_s hCZ_t hCZ_s hInL hLH_o hZ2L
  have ⟨hScIn_t, hScIn_s, hScIn_o⟩ := br_pair_ts _ _ p hSt0_t hSt0_s hS_t hS_s hInL hSt0_o hPiL
  have hSt0L : (TapeSubroutines.nat4Enc ((j0, j0 + numW2), (0, 0))).length ≤ 17 * W := by
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]; simp only [natEnc_length_zero]; clear * - hJ0L hHiW hW; omega
  have hScOutL : (pairBitEnc TapeSubroutines.nat4Enc (listBitEnc natEnc) (listScanRev sliceCntStepFn ((j0, j0 + numW2), (0, 0)) piBnd)).length ≤ 40 * K := by
    rw [pairBitEnc_length]; clear * - hMeta hW_K h1_K; omega
  have hSc_t : (tmListScanStream tmSliceCntStep).timeOf (((j0, j0 + numW2), (0, 0)), piBnd) ≤ 10 ^ 7 * K := by
    have ht := tmListScanStream_timeOf_le tmSliceCntStep (((j0, j0 + numW2), (0, 0)), piBnd)
    dsimp only at ht
    have hmul : piBnd.length * (3 * 10 ^ 6 * W) ≤ 3 * 10 ^ 6 * K := by
      have : piBnd.length * (3 * 10 ^ 6 * W) = 3 * 10 ^ 6 * (piBnd.length * W) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W (Nat.le_succ _))
    clear * - ht hMeta hmul hSt0L hPiL hW_K h1_K; omega
  have hSc_s : (tmListScanStream tmSliceCntStep).spaceOf (((j0, j0 + numW2), (0, 0)), piBnd) ≤ 10 ^ 7 * K := by
    have hs := tmListScanStream_spaceOf_le tmSliceCntStep (((j0, j0 + numW2), (0, 0)), piBnd)
    dsimp only at hs; clear * - hs hMeta hSt0L hPiL hW_K h1_K; omega
  have ⟨hMSc_t, hMSc_s⟩ := br_comp_ts _ _ p hScIn_t hScIn_s hSc_t hSc_s hInL hScIn_o hScOutL
  have ⟨hSnd_t, hSnd_s⟩ := br_snd_ts TapeSubroutines.nat4Enc (listBitEnc natEnc) _ hMeta.1 hEmRevL
  have ⟨hMRevIn_t, hMRevIn_s⟩ := br_comp_ts _ _ p hMSc_t hMSc_s hSnd_t hSnd_s hInL hScOutL hEmRevL
  have hrev := hCrev (listScanRev sliceCntStepFn ((j0, j0 + numW2), (0, 0)) piBnd).2 trivial; dsimp only at hrev
  have hCrev_le : Crev ≤ C0 := by dsimp only [C0]; omega
  have hrev_t : (tmListReverse natEnc).timeOf (listScanRev sliceCntStepFn ((j0, j0 + numW2), (0, 0)) piBnd).2 ≤ 5 * (C0 * K) := by
    have h1 : (listBitEnc natEnc (listScanRev sliceCntStepFn ((j0, j0 + numW2), (0, 0)) piBnd).2).length + 1 ≤ 5 * K := by
      clear * - hEmRevL h1_K; omega
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hrev.1 (hr ▸ Nat.mul_le_mul hCrev_le h1)
  have hrev_s : (tmListReverse natEnc).spaceOf (listScanRev sliceCntStepFn ((j0, j0 + numW2), (0, 0)) piBnd).2 ≤ 5 * (C0 * K) := by
    have h1 : (listBitEnc natEnc (listScanRev sliceCntStepFn ((j0, j0 + numW2), (0, 0)) piBnd).2).length + 1 ≤ 5 * K := by
      clear * - hEmRevL h1_K; omega
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hrev.2.1 (hr ▸ Nat.mul_le_mul hCrev_le h1)
  have ⟨hAll_t, hAll_s⟩ := br_comp_ts _ (tmListReverse natEnc) p hMRevIn_t hMRevIn_s hrev_t hrev_s hInL hEmRevL hOutL
  have hm : 10 ^ 9 * C0 * K = 10 ^ 9 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · change (TM2Spec.comp _ (tmListReverse natEnc)).timeOf p ≤ 10 ^ 9 * C0 * K
    rw [hm]; clear * - hAll_t hW_K h1_K hK_C; omega
  · change (TM2Spec.comp _ (tmListReverse natEnc)).spaceOf p ≤ 10 ^ 9 * C0 * K
    rw [hm]; clear * - hAll_s hW_K h1_K hK_C; omega

attribute [irreducible] tmSliceBlockCounts

/-! ## Section 4: Linear-Scan Sorted-Flag Range Indicator (`flagRangeFromSorted`, `tmFlagRangeFromSorted`) -/

private def filterRangeStepFn (q : (ℕ × ℕ) × ℕ) : List ℕ × (ℕ × ℕ) :=
  (if decide (q.1.1 ≤ q.2) && decide (q.2 < q.1.2) then [q.2] else [], q.1)

private def expandFlagsStepFn (q : ℕ × ℕ) : List Bool × ℕ :=
  (true :: List.replicate (q.2 - q.1) false, q.2 + 1)

/-- Convert a strictly increasing flag list `F` into the length-`numW2` Boolean indicator
`[decide (j0 + k ∈ F) | k < numW2]`. -/
def flagRangeFromSorted (p : (ℕ × ℕ) × List ℕ) : List Bool :=
  let j0 := p.1.1; let numW2 := p.1.2; let hi := j0 + numW2
  let fIn := (listScanRev filterRangeStepFn (j0, hi) p.2).2.reverse
  let res := listScanRev expandFlagsStepFn j0 fIn
  res.2.reverse ++ List.replicate (hi - res.1) false

private lemma listScanRev_filterRangeStepFn (lo hi : ℕ) (xs : List ℕ) :
    (listScanRev filterRangeStepFn (lo, hi) xs).2.reverse =
      xs.filter (fun j => decide (lo ≤ j) && decide (j < hi)) := by
  induction xs with
  | nil => simp [listScanRev]
  | cons x rest ih =>
    simp only [listScanRev, filterRangeStepFn, List.filter_cons]
    cases decide (lo ≤ x) && decide (x < hi) <;> simp [ih]

private lemma listScanRev_expandFlags_spec (hi : ℕ) :
    ∀ (fs : List ℕ) (cur : ℕ),
      cur ≤ hi →
      fs.Pairwise (· < ·) →
      (∀ x ∈ fs, cur ≤ x ∧ x < hi) →
      let res := listScanRev expandFlagsStepFn cur fs
      res.1 ≤ hi ∧
      res.2.reverse ++ List.replicate (hi - res.1) false =
        (List.range (hi - cur)).map (fun k => decide (cur + k ∈ fs))
  | [], cur, hcur, _, _ => by
    simp only [listScanRev, List.reverse_nil, List.nil_append, List.not_mem_nil, decide_false]
    refine ⟨hcur, ?_⟩
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2; simp
  | x :: rest, cur, hcur, hpw, hbd => by
    rcases List.pairwise_cons.mp hpw with ⟨hx_lt, hrest_pw⟩
    have hx := hbd x (List.mem_cons_self ..)
    have hrest_bd : ∀ y ∈ rest, x + 1 ≤ y ∧ y < hi := fun y hy =>
      ⟨Nat.succ_le_of_lt (hx_lt y hy), (hbd y (List.mem_cons_of_mem x hy)).2⟩
    have ih := listScanRev_expandFlags_spec hi rest (x + 1) (by omega) hrest_pw hrest_bd
    dsimp only at ih ⊢
    simp only [listScanRev, expandFlagsStepFn]
    refine ⟨ih.1, ?_⟩
    rw [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc]
    have htail : [true] ++ ((listScanRev expandFlagsStepFn (x + 1) rest).2.reverse ++
        List.replicate (hi - (listScanRev expandFlagsStepFn (x + 1) rest).1) false) =
      true :: (List.range (hi - (x + 1))).map (fun k => decide (x + 1 + k ∈ rest)) := by
      rw [ih.2]; rfl
    rw [List.append_assoc, htail]
    have hsplit : hi - cur = (x - cur) + (1 + (hi - (x + 1))) := by omega
    apply List.ext_getElem
    · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_map, List.length_range]
      omega
    · intro k hk1 hk2
      have hk_lt : k < hi - cur := by simpa using hk2
      rw [List.getElem_map, List.getElem_range]
      by_cases hk1' : k < x - cur
      · rw [List.getElem_append_left (by simp [hk1']), List.getElem_replicate]
        symm; simp only [decide_eq_false_iff_not, List.mem_cons, not_or]
        refine ⟨by omega, fun hm => ?_⟩
        have := (hrest_bd (cur + k) hm).1; omega
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases hk2' : k = x - cur
        · have hz : k - (List.replicate (x - cur) false).length = 0 := by simp [hk2']
          simp only [hz, List.getElem_cons_zero]
          symm; simp only [decide_eq_true_eq, List.mem_cons]
          left; omega
        · have hpos : k - (List.replicate (x - cur) false).length = (k - (x - cur) - 1) + 1 := by
            rw [List.length_replicate]; omega
          simp only [hpos, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          have hidx : cur + k = x + 1 + (k - (x - cur) - 1) := by omega
          rw [hidx]; simp only [List.mem_cons]
          have hne : x + 1 + (k - (x - cur) - 1) ≠ x := by omega
          simp [hne]

/-- **Exact Specification of `flagRangeFromSorted`**:
On any strictly increasing flag list `F`, returns `[decide (j0 + k ∈ F) | k < numW2]`. -/
theorem flagRangeFromSorted_spec {j0 numW2 : ℕ} {F : List ℕ} (hF : F.Pairwise (· < ·)) :
    flagRangeFromSorted ((j0, numW2), F) =
      (List.range numW2).map (fun k => decide (j0 + k ∈ F)) := by
  unfold flagRangeFromSorted
  dsimp only
  rw [listScanRev_filterRangeStepFn]
  let fIn := F.filter (fun j => decide (j0 ≤ j) && decide (j < j0 + numW2))
  have hpw : fIn.Pairwise (· < ·) := hF.filter _
  have hbd : ∀ x ∈ fIn, j0 ≤ x ∧ x < j0 + numW2 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
  have hspec := (listScanRev_expandFlags_spec (j0 + numW2) fIn j0 (by omega) hpw hbd).2
  have hsub : j0 + numW2 - j0 = numW2 := Nat.add_sub_cancel_left j0 numW2
  rw [hsub] at hspec
  rw [hspec]
  apply List.map_congr_left
  intro k hk
  have hk_lt : k < numW2 := List.mem_range.mp hk
  have hiff : j0 + k ∈ fIn ↔ j0 + k ∈ F := by
    simp only [fIn, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact And.left
    · intro h; exact ⟨h, by omega, by omega⟩
  simp [hiff]

private noncomputable def tmFilterRangeStep :
    TM2Spec (pairBitEnc nat2Enc natEnc) (pairBitEnc (listBitEnc natEnc) nat2Enc) filterRangeStepFn :=
  let ea := pairBitEnc nat2Enc natEnc
  let mLH := TM2Spec.fst nat2Enc natEnc
  let mLo := TM2Spec.comp mLH (TM2Spec.fst natEnc natEnc)
  let mHi := TM2Spec.comp mLH (TM2Spec.snd natEnc natEnc)
  let mX := TM2Spec.snd nat2Enc natEnc
  let mC1 := TM2Spec.comp (TM2Spec.pair mLo mX) tmNatLe
  let mC2 := TM2Spec.comp (TM2Spec.pair mX mHi) tmNatLt
  let mInR := TM2Spec.cond mC1 mC2 (TM2Spec.const ea boolBitEnc false)
  let mSing := TM2Spec.comp (TM2Spec.pair mX (TM2Spec.const ea (listBitEnc natEnc) [])) (tmListCons natEnc)
  let mEmit := TM2Spec.cond mInR mSing (TM2Spec.const ea (listBitEnc natEnc) [])
  let mRaw := TM2Spec.pair mEmit mLH
  tmSpecCongr mRaw (fun q => by
    dsimp only [filterRangeStepFn]; cases decide (q.1.1 ≤ q.2) <;> cases decide (q.2 < q.1.2) <;> rfl)

private lemma tmFilterRangeStep_bounds (lo hi x W : ℕ)
    (hW : 1 ≤ W) (hlo : (natEnc lo).length ≤ W) (hhi : (natEnc hi).length ≤ W) (hx : (natEnc x).length ≤ W) :
    tmFilterRangeStep.timeOf ((lo, hi), x) ≤ 10 ^ 5 * W ∧
    tmFilterRangeStep.spaceOf ((lo, hi), x) ≤ 10 ^ 4 * W := by
  let q : (ℕ × ℕ) × ℕ := ((lo, hi), x)
  have hLHL : (nat2Enc (lo, hi)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat2Enc natEnc q).length ≤ 13 * W := by rw [pairBitEnc_length]; dsimp only [q]; clear * - hLHL hx hW; omega
  have hSingL : (listBitEnc natEnc [x]).length ≤ 4 * W := by
    rw [br_listBitEnc_cons_len]; simp only [listBitEnc, List.length_nil]; clear * - hx hW; omega
  have hEmitL' : (listBitEnc natEnc (if (if decide (lo ≤ x) then decide (x < hi) else false) then [x] else [])).length ≤ 4 * W := by
    split_ifs <;> first | exact hSingL | simp [listBitEnc]
  have ⟨hLH_t, hLH_s⟩ := br_fst_ts nat2Enc natEnc q hLHL hx
  have ⟨hX_t, hX_s⟩ := br_snd_ts nat2Enc natEnc q hLHL hx
  have ⟨hLo_t, hLo_s⟩ := br_comp_ts _ (TM2Spec.fst natEnc natEnc) q hLH_t hLH_s (br_fst_ts natEnc natEnc (lo, hi) hlo hhi).1 (br_fst_ts natEnc natEnc (lo, hi) hlo hhi).2 hInL hLHL hlo
  have ⟨hHi_t, hHi_s⟩ := br_comp_ts _ (TM2Spec.snd natEnc natEnc) q hLH_t hLH_s (br_snd_ts natEnc natEnc (lo, hi) hlo hhi).1 (br_snd_ts natEnc natEnc (lo, hi) hlo hhi).2 hInL hLHL hhi
  have ⟨hC1p_t, hC1p_s, hC1p_o⟩ := br_pair_ts _ _ q hLo_t hLo_s hX_t hX_s hInL hlo hx
  have ⟨hC2p_t, hC2p_s, hC2p_o⟩ := br_pair_ts _ _ q hX_t hX_s hHi_t hHi_s hInL hx hhi
  have hle_t : tmNatLe.timeOf (lo, x) ≤ 60 * W := le_trans (tmNatLe_timeOf_le _) (by dsimp only; clear * - hlo hx hW; omega)
  have hle_s : tmNatLe.spaceOf (lo, x) ≤ 30 * W := le_trans (tmNatLe_spaceOf_le _) (by dsimp only; clear * - hlo hx hW; omega)
  have hlt_t : tmNatLt.timeOf (x, hi) ≤ 60 * W := le_trans (tmNatLt_timeOf_le _) (by dsimp only; clear * - hx hhi hW; omega)
  have hlt_s : tmNatLt.spaceOf (x, hi) ≤ 30 * W := le_trans (tmNatLt_spaceOf_le _) (by dsimp only; clear * - hx hhi hW; omega)
  have hB1 : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have ⟨hC1_t, hC1_s⟩ := br_comp_ts _ tmNatLe q hC1p_t hC1p_s hle_t hle_s hInL hC1p_o (hB1 _)
  have ⟨hC2_t, hC2_s⟩ := br_comp_ts _ tmNatLt q hC2p_t hC2p_s hlt_t hlt_s hInL hC2p_o (hB1 _)
  have ⟨hCF_t, hCF_s⟩ := br_const_ts (pairBitEnc nat2Enc natEnc) boolBitEnc false q hInL (hB1 false)
  let ea := pairBitEnc nat2Enc natEnc
  let mLH := TM2Spec.fst nat2Enc natEnc
  let mX := TM2Spec.snd nat2Enc natEnc
  let mLo := TM2Spec.comp mLH (TM2Spec.fst natEnc natEnc)
  let mHi := TM2Spec.comp mLH (TM2Spec.snd natEnc natEnc)
  let mC1 := TM2Spec.comp (TM2Spec.pair mLo mX) tmNatLe
  let mC2 := TM2Spec.comp (TM2Spec.pair mX mHi) tmNatLt
  let mCF := TM2Spec.const ea boolBitEnc false
  let mInR := TM2Spec.cond mC1 mC2 mCF
  let mCNil := TM2Spec.const ea (listBitEnc natEnc) []
  let mSing := TM2Spec.comp (TM2Spec.pair mX mCNil) (tmListCons natEnc)
  have hbr1_t : (if decide (lo ≤ x) then mC2.timeOf q else mCF.timeOf q) ≤ 5000 * W := by
    split_ifs <;> dsimp only [mC2, mCF, mX, mHi, mLH, ea] <;> clear * - hC2_t hCF_t hW <;> omega
  have hbr1_s : (if decide (lo ≤ x) then mC2.spaceOf q else mCF.spaceOf q) ≤ 1500 * W := by
    split_ifs <;> dsimp only [mC2, mCF, mX, mHi, mLH, ea] <;> clear * - hC2_s hCF_s hW <;> omega
  have ⟨hInR_t, hInR_s⟩ := br_cond_ts mC1 mC2 mCF q hC1_t hC1_s hbr1_t hbr1_s hInL (hB1 _)
  have hNil0 : (listBitEnc natEnc ([] : List ℕ)).length ≤ 0 := le_rfl
  have ⟨hCNil_t, hCNil_s⟩ := br_const_ts (pairBitEnc nat2Enc natEnc) (listBitEnc natEnc) [] q hInL hNil0
  have ⟨hSp_t, hSp_s, hSp_o⟩ := br_pair_ts _ _ q hX_t hX_s hCNil_t hCNil_s hInL hx hNil0
  have hcons_t : (tmListCons natEnc).timeOf (x, []) ≤ 40 * W := by
    have h := tmListCons_timeOf_le natEnc (x, []); simp only [listBitEnc, List.length_nil] at h; clear * - h hx hW; omega
  have hcons_s : (tmListCons natEnc).spaceOf (x, []) ≤ 20 * W := by
    have h := tmListCons_spaceOf_le natEnc (x, []); simp only [listBitEnc, List.length_nil] at h; clear * - h hx hW; omega
  have ⟨hSing_t, hSing_s⟩ := br_comp_ts _ (tmListCons natEnc) q hSp_t hSp_s hcons_t hcons_s hInL hSp_o hSingL
  have hbr2_t : (if (if decide (lo ≤ x) then decide (x < hi) else false) then mSing.timeOf q else mCNil.timeOf q) ≤ 5000 * W := by
    split_ifs <;> dsimp only [mSing, mCNil, mX, ea] <;> clear * - hSing_t hCNil_t hW <;> omega
  have hbr2_s : (if (if decide (lo ≤ x) then decide (x < hi) else false) then mSing.spaceOf q else mCNil.spaceOf q) ≤ 1500 * W := by
    split_ifs <;> dsimp only [mSing, mCNil, mX, ea] <;> clear * - hSing_s hCNil_s hW <;> omega
  have ⟨hEm_t, hEm_s⟩ := br_cond_ts mInR mSing mCNil q hInR_t hInR_s hbr2_t hbr2_s hInL hEmitL'
  have ⟨hAll_t, hAll_s, _⟩ := br_pair_ts _ _ q hEm_t hEm_s hLH_t hLH_s hInL hEmitL' hLHL
  dsimp only [mInR, mC1, mC2, mCF, mSing, mCNil, mLo, mHi, mX, mLH, ea] at hAll_t hAll_s
  refine ⟨?_, ?_⟩
  · change (TM2Spec.pair _ _).timeOf q ≤ _; clear * - hAll_t hW; omega
  · change (TM2Spec.pair _ _).spaceOf q ≤ _; clear * - hAll_s hW; omega

attribute [irreducible] tmFilterRangeStep

private noncomputable def tmExpandFlagsStep :
    TM2Spec nat2Enc (pairBitEnc (listBitEnc boolBitEnc) natEnc) expandFlagsStepFn :=
  let mCur := TM2Spec.fst natEnc natEnc
  let mJ := TM2Spec.snd natEnc natEnc
  let mGap := TM2Spec.comp (TM2Spec.pair mJ mCur) tmNatSub
  let mRep := TM2Spec.comp (TM2Spec.pair mGap (TM2Spec.const nat2Enc boolBitEnc false)) (tmReplicate boolBitEnc)
  let mEmit := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc true) mRep) (tmListCons boolBitEnc)
  let mNext := TM2Spec.comp (TM2Spec.pair mJ (TM2Spec.const nat2Enc natEnc 1)) tmNatAdd
  tmSpecCongr (TM2Spec.pair mEmit mNext) (fun _ => rfl)

private lemma tmExpandFlagsStep_bounds :
    ∃ C : ℕ, ∀ (cur j W : ℕ),
      1 ≤ W → (natEnc cur).length ≤ W → (natEnc j).length + 1 ≤ W →
      tmExpandFlagsStep.timeOf (cur, j) ≤ C * ((j - cur + 1) * W) ∧
      tmExpandFlagsStep.spaceOf (cur, j) ≤ C * ((j - cur + 1) * W) := by
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate boolBitEnc
  let C0 := Crep + 1
  refine ⟨10 ^ 5 * C0, fun cur j W hW hcur hj => ?_⟩
  let g := j - cur
  let K := (g + 1) * W
  have hW_K : W ≤ K := Nat.le_mul_of_pos_left W (Nat.succ_pos g)
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hjL : (natEnc j).length ≤ W := by omega
  have hj1L : (natEnc (j + 1)).length ≤ W := le_trans (PrimeCounting.natEnc_length_succ_le j) hj
  have hgL : (natEnc g).length ≤ W := le_trans (natEnc_length_sub_le j cur) hjL
  have hInL : (nat2Enc (cur, j)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hRepL : (listBitEnc boolBitEnc (List.replicate g false)).length ≤ 4 * K := by
    rw [br_listBitEnc_bool_len, List.length_replicate]
    have : g ≤ K := le_trans (Nat.le_succ g) (Nat.le_mul_of_pos_right _ hW); omega
  have hEmL : (listBitEnc boolBitEnc (true :: List.replicate g false)).length ≤ 8 * K := by
    rw [br_listBitEnc_bool_len, List.length_cons, List.length_replicate]
    have : g + 1 ≤ K := Nat.le_mul_of_pos_right _ hW; omega
  have ⟨hCur_t, hCur_s⟩ := br_fst_ts natEnc natEnc (cur, j) hcur hjL
  have ⟨hJ_t, hJ_s⟩ := br_snd_ts natEnc natEnc (cur, j) hcur hjL
  have ⟨hGp_t, hGp_s, hGp_o⟩ := br_pair_ts _ _ (cur, j) hJ_t hJ_s hCur_t hCur_s hInL hjL hcur
  have hsub_t : tmNatSub.timeOf (j, cur) ≤ 60 * W := le_trans (tmNatSub_timeOf_le _) (by dsimp only; clear * - hjL hcur hW; omega)
  have hsub_s : tmNatSub.spaceOf (j, cur) ≤ 30 * W := le_trans (tmNatSub_spaceOf_le _) (by dsimp only; clear * - hjL hcur hW; omega)
  have ⟨hG_t, hG_s⟩ := br_comp_ts _ tmNatSub (cur, j) hGp_t hGp_s hsub_t hsub_s hInL hGp_o hgL
  have hB1 : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have ⟨hCF_t, hCF_s⟩ := br_const_ts nat2Enc boolBitEnc false (cur, j) hInL (hB1 false)
  have ⟨hRp_t, hRp_s, hRp_o⟩ := br_pair_ts _ _ (cur, j) hG_t hG_s hCF_t hCF_s hInL hgL (hB1 false)
  have hrep := hCrep (g, false) trivial; dsimp only at hrep
  have hrep_bd : (g + 1) * ((natEnc g).length + (boolBitEnc false).length + 1) ≤ 3 * K := by
    have h1 : (natEnc g).length + (boolBitEnc false).length + 1 ≤ 3 * W := by simp [boolBitEnc]; omega
    calc _ ≤ (g + 1) * (3 * W) := Nat.mul_le_mul_left _ h1
      _ = 3 * K := by dsimp only [K]; ring
  have hCrep_le : Crep ≤ C0 := by dsimp only [C0]; omega
  have hrep_t : (tmReplicate boolBitEnc).timeOf (g, false) ≤ 3 * (C0 * K) := by
    have hr : C0 * (3 * K) = 3 * (C0 * K) := by ring
    exact le_trans hrep.1 (hr ▸ Nat.mul_le_mul hCrep_le hrep_bd)
  have hrep_s : (tmReplicate boolBitEnc).spaceOf (g, false) ≤ 3 * (C0 * K) := by
    have hr : C0 * (3 * K) = 3 * (C0 * K) := by ring
    exact le_trans hrep.2.1 (hr ▸ Nat.mul_le_mul hCrep_le hrep_bd)
  have ⟨hRep_t, hRep_s⟩ := br_comp_ts _ (tmReplicate boolBitEnc) (cur, j) hRp_t hRp_s hrep_t hrep_s hInL hRp_o hRepL
  have ⟨hCT_t, hCT_s⟩ := br_const_ts nat2Enc boolBitEnc true (cur, j) hInL (hB1 true)
  have ⟨hCp_t, hCp_s, hCp_o⟩ := br_pair_ts _ _ (cur, j) hCT_t hCT_s hRep_t hRep_s hInL (hB1 true) hRepL
  have hcons_t : (tmListCons boolBitEnc).timeOf (true, List.replicate g false) ≤ 50 * K := by
    have h := tmListCons_timeOf_le boolBitEnc (true, List.replicate g false)
    dsimp only at h; simp only [boolBitEnc, List.length_singleton] at h; clear * - h hRepL h1_K; omega
  have hcons_s : (tmListCons boolBitEnc).spaceOf (true, List.replicate g false) ≤ 30 * K := by
    have h := tmListCons_spaceOf_le boolBitEnc (true, List.replicate g false)
    dsimp only at h; simp only [boolBitEnc, List.length_singleton] at h; clear * - h hRepL h1_K; omega
  have ⟨hEm_t, hEm_s⟩ := br_comp_ts _ (tmListCons boolBitEnc) (cur, j) hCp_t hCp_s hcons_t hcons_s hInL hCp_o hEmL
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have ⟨hC1_t, hC1_s⟩ := br_const_ts nat2Enc natEnc 1 (cur, j) hInL h1L
  have ⟨hNp_t, hNp_s, hNp_o⟩ := br_pair_ts _ _ (cur, j) hJ_t hJ_s hC1_t hC1_s hInL hjL h1L
  have hadd_t : tmNatAdd.timeOf (j, 1) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; rw [natEnc_length_one]; clear * - hjL hW; omega)
  have hadd_s : tmNatAdd.spaceOf (j, 1) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; rw [natEnc_length_one]; clear * - hjL hW; omega)
  have ⟨hN_t, hN_s⟩ := br_comp_ts _ tmNatAdd (cur, j) hNp_t hNp_s hadd_t hadd_s hInL hNp_o hj1L
  have ⟨hAll_t, hAll_s, _⟩ := br_pair_ts _ _ (cur, j) hEm_t hEm_s hN_t hN_s hInL hEmL hj1L
  have hm : 10 ^ 5 * C0 * K = 10 ^ 5 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · change (TM2Spec.pair _ _).timeOf (cur, j) ≤ 10 ^ 5 * C0 * K; rw [hm]; clear * - hAll_t hW_K h1_K hK_C; omega
  · change (TM2Spec.pair _ _).spaceOf (cur, j) ≤ 10 ^ 5 * C0 * K; rw [hm]; clear * - hAll_s hW_K h1_K hK_C; omega

attribute [irreducible] tmExpandFlagsStep

private def flagFiltFn (p : (ℕ × ℕ) × List ℕ) : (ℕ × ℕ) × List ℕ :=
  ((p.1.1, p.1.1 + p.1.2), (listScanRev filterRangeStepFn (p.1.1, p.1.1 + p.1.2) p.2).2.reverse)

private noncomputable def tmFlagFiltSub :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc)) (pairBitEnc nat2Enc (listBitEnc natEnc)) flagFiltFn :=
  let mJ0 := TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc natEnc)) (TM2Spec.fst natEnc natEnc)
  let mNum := TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc natEnc)) (TM2Spec.snd natEnc natEnc)
  let mHi := TM2Spec.comp (TM2Spec.pair mJ0 mNum) tmNatAdd
  let mLH := TM2Spec.pair mJ0 mHi
  let mF := TM2Spec.snd nat2Enc (listBitEnc natEnc)
  let mFiltScan := TM2Spec.comp (TM2Spec.pair mLH mF) (tmListScanStream tmFilterRangeStep)
  let mFIn := TM2Spec.comp (TM2Spec.comp mFiltScan (TM2Spec.snd nat2Enc (listBitEnc natEnc))) (tmListReverse natEnc)
  tmSpecCongr (TM2Spec.pair mLH mFIn) (fun _ => rfl)

private lemma tmFlagFiltSub_bounds :
    ∃ C : ℕ, ∀ (j0 numW2 W : ℕ) (F : List ℕ),
      1 ≤ W → (natEnc (j0 + numW2)).length ≤ W → (∀ x ∈ F, (natEnc x).length ≤ W) →
      tmFlagFiltSub.timeOf ((j0, numW2), F) ≤ C * ((F.length + numW2 + 1) * W) ∧
      tmFlagFiltSub.spaceOf ((j0, numW2), F) ≤ C * ((F.length + numW2 + 1) * W) := by
  obtain ⟨CrevN, hCrevN⟩ := hasTSO_tmListReverse natEnc
  let C0 := CrevN + 1
  refine ⟨10 ^ 8 * C0, fun j0 numW2 W F hW hHiW hFW => ?_⟩
  let p : (ℕ × ℕ) × List ℕ := ((j0, numW2), F)
  let K := (F.length + numW2 + 1) * W
  have hW_K : W ≤ K := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hJ0L : (natEnc j0).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right j0 numW2)) hHiW
  have hNumL : (natEnc numW2).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left numW2 j0)) hHiW
  have hJNL : (nat2Enc (j0, numW2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hLHL : (nat2Enc (j0, j0 + numW2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hFL : (listBitEnc natEnc F).length ≤ 4 * K := by
    have h1 := br_listBitEnc_nat_le F W hFW
    have h2 : F.length * (2 * W + 2) ≤ 4 * K := by
      have ha : 2 * W + 2 ≤ 4 * W := by omega
      calc _ ≤ (F.length + numW2 + 1) * (4 * W) := Nat.mul_le_mul (by omega) ha
        _ = 4 * K := by dsimp only [K]; ring
    exact le_trans h1 h2
  have hInL : (pairBitEnc nat2Enc (listBitEnc natEnc) p).length ≤ 16 * K := by
    rw [pairBitEnc_length]; dsimp only [p]; clear * - hJNL hFL hW_K h1_K; omega
  have hFiltMeta : ∀ xs : List ℕ, (∀ x ∈ xs, (natEnc x).length ≤ W) →
      (listScanRev filterRangeStepFn (j0, j0 + numW2) xs).1 = (j0, j0 + numW2) ∧
      (listBitEnc natEnc (listScanRev filterRangeStepFn (j0, j0 + numW2) xs).2).length ≤ 4 * ((xs.length + 1) * W) ∧
      PrimeCounting.listScanTime nat2Enc natEnc natEnc filterRangeStepFn tmFilterRangeStep.timeOf (j0, j0 + numW2) xs ≤
        xs.length * (3 * 10 ^ 5 * W) ∧
      PrimeCounting.listScanSpace nat2Enc natEnc natEnc filterRangeStepFn tmFilterRangeStep.spaceOf (j0, j0 + numW2) xs ≤
        2 * 10 ^ 4 * W := by
    intro xs; induction xs with
    | nil =>
      intro _
      simp only [listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, listBitEnc, List.length_nil]
      exact ⟨trivial, Nat.zero_le _, Nat.zero_le _, by clear * - hLHL hW; omega⟩
    | cons x rest ih =>
      intro hxall
      have hxW := hxall x (List.mem_cons_self ..)
      have hrec := ih (fun y hy => hxall y (List.mem_cons_of_mem x hy))
      have hst := tmFilterRangeStep_bounds j0 (j0 + numW2) x W hW hJ0L hHiW hxW
      simp only [listScanRev, filterRangeStepFn, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_cons]
      have hEL : (listBitEnc natEnc (if decide (j0 ≤ x) && decide (x < j0 + numW2) then [x] else [])).length ≤ 4 * W := by
        split_ifs
        · rw [br_listBitEnc_cons_len]; simp only [listBitEnc, List.length_nil]; clear * - hxW hW; omega
        · simp [listBitEnc]
      refine ⟨hrec.1, ?_, ?_, ?_⟩
      · rw [listBitEnc_append, List.length_append]
        have hr : 4 * ((rest.length + 1 + 1) * W) = 4 * ((rest.length + 1) * W) + 4 * W := by ring
        rw [hr]; exact Nat.add_le_add hrec.2.1 hEL
      · have hr : (rest.length + 1) * (3 * 10 ^ 5 * W) = 3 * 10 ^ 5 * W + rest.length * (3 * 10 ^ 5 * W) := by ring
        rw [hr]; clear * - hst hrec hLHL hEL hxW hW; omega
      · exact max_le (max_le (by clear * - hst hW; omega) (by clear * - hLHL hEL hxW hW; omega)) hrec.2.2.2
  have hFM := hFiltMeta F hFW
  have hFM_emL : (listBitEnc natEnc (listScanRev filterRangeStepFn (j0, j0 + numW2) F).2).length ≤ 4 * K :=
    le_trans hFM.2.1 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right W (by omega)))
  have hfInL : (listBitEnc natEnc (listScanRev filterRangeStepFn (j0, j0 + numW2) F).2.reverse).length ≤ 4 * K := by
    rw [PrimeCounting.listBitEnc_reverse_length]; exact hFM_emL
  have ⟨hF_t, hF_s⟩ := br_fst_ts nat2Enc (listBitEnc natEnc) p hJNL hFL
  have ⟨hS_t, hS_s⟩ := br_snd_ts nat2Enc (listBitEnc natEnc) p hJNL hFL
  have ⟨hJ0_t0, hJ0_s0⟩ := br_comp_ts _ (TM2Spec.fst natEnc natEnc) p hF_t hF_s (br_fst_ts natEnc natEnc (j0, numW2) hJ0L hNumL).1 (br_fst_ts natEnc natEnc (j0, numW2) hJ0L hNumL).2 hInL hJNL hJ0L
  have ⟨hNum_t0, hNum_s0⟩ := br_comp_ts _ (TM2Spec.snd natEnc natEnc) p hF_t hF_s (br_snd_ts natEnc natEnc (j0, numW2) hJ0L hNumL).1 (br_snd_ts natEnc natEnc (j0, numW2) hJ0L hNumL).2 hInL hJNL hNumL
  have hJ0_t := le_trans hJ0_t0 (by clear * - hW_K h1_K; omega : _ ≤ 600 * K)
  have hJ0_s := le_trans hJ0_s0 (by clear * - hW_K h1_K; omega : _ ≤ 300 * K)
  have hNum_t := le_trans hNum_t0 (by clear * - hW_K h1_K; omega : _ ≤ 600 * K)
  have hNum_s := le_trans hNum_s0 (by clear * - hW_K h1_K; omega : _ ≤ 300 * K)
  have ⟨hHp_t, hHp_s, hHp_o⟩ := br_pair_ts _ _ p hJ0_t hJ0_s hNum_t hNum_s hInL hJ0L hNumL
  have hadd_t : tmNatAdd.timeOf (j0, numW2) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; clear * - hJ0L hNumL hW; omega)
  have hadd_s : tmNatAdd.spaceOf (j0, numW2) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; clear * - hJ0L hNumL hW; omega)
  have ⟨hHi_t0, hHi_s0⟩ := br_comp_ts _ tmNatAdd p hHp_t hHp_s hadd_t hadd_s hInL hHp_o hHiW
  have hHi_t := le_trans hHi_t0 (by clear * - hW_K h1_K; omega : _ ≤ 10 ^ 4 * K)
  have hHi_s := le_trans hHi_s0 (by clear * - hW_K h1_K; omega : _ ≤ 5000 * K)
  have ⟨hLH_t, hLH_s, hLH_o⟩ := br_pair_ts _ _ p hJ0_t hJ0_s hHi_t hHi_s hInL hJ0L hHiW
  have ⟨hFScIn_t, hFScIn_s, hFScIn_o⟩ := br_pair_ts _ _ p hLH_t hLH_s hS_t hS_s hInL hLH_o hFL
  have hFSc_t : (tmListScanStream tmFilterRangeStep).timeOf ((j0, j0 + numW2), F) ≤ 10 ^ 6 * K := by
    have ht := tmListScanStream_timeOf_le tmFilterRangeStep ((j0, j0 + numW2), F)
    dsimp only at ht; rw [hFM.1] at ht
    have hmul : F.length * (3 * 10 ^ 5 * W) ≤ 3 * 10 ^ 5 * K := by
      have : F.length * (3 * 10 ^ 5 * W) = 3 * 10 ^ 5 * (F.length * W) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W (by omega))
    clear * - ht hFM hFM_emL hmul hLHL hFL hW_K h1_K; omega
  have hFSc_s : (tmListScanStream tmFilterRangeStep).spaceOf ((j0, j0 + numW2), F) ≤ 10 ^ 6 * K := by
    have hs := tmListScanStream_spaceOf_le tmFilterRangeStep ((j0, j0 + numW2), F)
    dsimp only at hs; rw [hFM.1] at hs
    clear * - hs hFM hFM_emL hLHL hFL hW_K h1_K; omega
  have hFScOutL : (pairBitEnc nat2Enc (listBitEnc natEnc) (listScanRev filterRangeStepFn (j0, j0 + numW2) F)).length ≤ 16 * K := by
    rw [pairBitEnc_length, hFM.1]; clear * - hLHL hFM_emL hW_K h1_K; omega
  have ⟨hMFSc_t0, hMFSc_s0⟩ := br_comp_ts _ _ p hFScIn_t hFScIn_s hFSc_t hFSc_s hInL hFScIn_o hFScOutL
  have hMFSc_t := le_trans hMFSc_t0 (by clear * - hW_K h1_K; omega : _ ≤ 3 * 10 ^ 6 * K)
  have hMFSc_s := le_trans hMFSc_s0 (by clear * - hW_K h1_K; omega : _ ≤ 2 * 10 ^ 6 * K)
  have hFM1L : (nat2Enc (listScanRev filterRangeStepFn (j0, j0 + numW2) F).1).length ≤ 5 * W := by rw [hFM.1]; exact hLHL
  have ⟨hFSnd_t, hFSnd_s⟩ := br_snd_ts nat2Enc (listBitEnc natEnc) _ hFM1L hFM_emL
  have ⟨hFIn0_t, hFIn0_s⟩ := br_comp_ts _ _ p hMFSc_t hMFSc_s hFSnd_t hFSnd_s hInL hFScOutL hFM_emL
  have hrevN := hCrevN (listScanRev filterRangeStepFn (j0, j0 + numW2) F).2 trivial; dsimp only at hrevN
  have hCrevN_le : CrevN ≤ C0 := by dsimp only [C0]; omega
  have hrevN_t : (tmListReverse natEnc).timeOf (listScanRev filterRangeStepFn (j0, j0 + numW2) F).2 ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hrevN.1 (hr ▸ Nat.mul_le_mul hCrevN_le (by clear * - hFM_emL h1_K; omega))
  have hrevN_s : (tmListReverse natEnc).spaceOf (listScanRev filterRangeStepFn (j0, j0 + numW2) F).2 ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hrevN.2.1 (hr ▸ Nat.mul_le_mul hCrevN_le (by clear * - hFM_emL h1_K; omega))
  have ⟨hFIn_t0, hFIn_s0⟩ := br_comp_ts _ (tmListReverse natEnc) p hFIn0_t hFIn0_s hrevN_t hrevN_s hInL hFM_emL hfInL
  have hFIn_t := le_trans hFIn_t0 (by clear * - hW_K h1_K hK_C; omega : _ ≤ 2 * 10 ^ 7 * (C0 * K))
  have hFIn_s := le_trans hFIn_s0 (by clear * - hW_K h1_K hK_C; omega : _ ≤ 5 * 10 ^ 6 * (C0 * K))
  have ⟨hAll_t, hAll_s, _⟩ := br_pair_ts _ _ p hLH_t hLH_s hFIn_t hFIn_s hInL hLH_o hfInL
  have hm : 10 ^ 8 * C0 * K = 10 ^ 8 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmFlagFiltSub; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - hW_K h1_K hK_C; omega)
  · unfold tmFlagFiltSub; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - hW_K h1_K hK_C; omega)

attribute [irreducible] tmFlagFiltSub

private def flagExpFn (q : (ℕ × ℕ) × List ℕ) : ℕ × (ℕ × List Bool) :=
  (q.1.2, listScanRev expandFlagsStepFn q.1.1 q.2)

private noncomputable def tmFlagExpSub :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc))
      (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc))) flagExpFn :=
  let mLH := TM2Spec.fst nat2Enc (listBitEnc natEnc)
  let mJ0 := TM2Spec.comp mLH (TM2Spec.fst natEnc natEnc)
  let mHi := TM2Spec.comp mLH (TM2Spec.snd natEnc natEnc)
  let mFIn := TM2Spec.snd nat2Enc (listBitEnc natEnc)
  let mExp := TM2Spec.comp (TM2Spec.pair mJ0 mFIn) (tmListScanStream tmExpandFlagsStep)
  tmSpecCongr (TM2Spec.pair mHi mExp) (fun _ => rfl)

private lemma tmFlagExpSub_bounds :
    ∃ C : ℕ, ∀ (j0 numW2 W : ℕ) (fIn : List ℕ),
      1 ≤ W → (natEnc (j0 + numW2)).length + 1 ≤ W →
      fIn.Pairwise (· < ·) → (∀ x ∈ fIn, j0 ≤ x ∧ x < j0 + numW2) →
      let res := listScanRev expandFlagsStepFn j0 fIn
      j0 ≤ res.1 ∧ res.1 ≤ j0 + numW2 ∧ res.2.length = res.1 - j0 ∧
      tmFlagExpSub.timeOf ((j0, j0 + numW2), fIn) ≤ C * ((fIn.length + numW2 + 1) * W) ∧
      tmFlagExpSub.spaceOf ((j0, j0 + numW2), fIn) ≤ C * ((fIn.length + numW2 + 1) * W) := by
  obtain ⟨Cexp, hCexp⟩ := tmExpandFlagsStep_bounds
  let C0 := Cexp + 1
  refine ⟨10 ^ 5 * C0, fun j0 numW2 W fIn hW hHi1W hfPw hfBd => ?_⟩
  let q : (ℕ × ℕ) × List ℕ := ((j0, j0 + numW2), fIn)
  let K := (fIn.length + numW2 + 1) * W
  have hW_K : W ≤ K := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hHiW : (natEnc (j0 + numW2)).length ≤ W := by omega
  have hJ0L : (natEnc j0).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right j0 numW2)) hHiW
  have hLHL : (nat2Enc (j0, j0 + numW2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hfInL : (listBitEnc natEnc fIn).length ≤ 4 * K := by
    have h1 := br_listBitEnc_nat_le fIn W (fun x hx => le_trans (natEnc_length_mono (le_of_lt (hfBd x hx).2)) hHiW)
    have h2 : fIn.length * (2 * W + 2) ≤ 4 * K := by
      have ha : 2 * W + 2 ≤ 4 * W := by omega
      calc _ ≤ (fIn.length + numW2 + 1) * (4 * W) := Nat.mul_le_mul (by omega) ha
        _ = 4 * K := by dsimp only [K]; ring
    exact le_trans h1 h2
  have hInL : (pairBitEnc nat2Enc (listBitEnc natEnc) q).length ≤ 16 * K := by
    rw [pairBitEnc_length]; dsimp only [q]; clear * - hLHL hfInL hW_K h1_K; omega
  have hExpMeta : ∀ (fs : List ℕ) (cur : ℕ),
      cur ≤ j0 + numW2 → fs.Pairwise (· < ·) → (∀ x ∈ fs, cur ≤ x ∧ x < j0 + numW2) →
      let res := listScanRev expandFlagsStepFn cur fs
      cur ≤ res.1 ∧ res.1 ≤ j0 + numW2 ∧
      res.2.length = res.1 - cur ∧
      PrimeCounting.listScanTime natEnc natEnc boolBitEnc expandFlagsStepFn tmExpandFlagsStep.timeOf cur fs ≤
        (res.1 - cur) * (2 * C0 * W + 300 * W) ∧
      PrimeCounting.listScanSpace natEnc natEnc boolBitEnc expandFlagsStepFn tmExpandFlagsStep.spaceOf cur fs ≤
        2 * C0 * ((j0 + numW2 - cur + 1) * W) + 300 * ((j0 + numW2 - cur + 1) * W) := by
    intro fs; induction fs with
    | nil =>
      intro cur hcur _ _
      simp only [listScanRev, List.length_nil, Nat.sub_self, PrimeCounting.listScanTime, PrimeCounting.listScanSpace]
      have hcurW : (natEnc cur).length ≤ W := le_trans (natEnc_length_mono hcur) hHiW
      have hW_rem : W ≤ (j0 + numW2 - cur + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
      exact ⟨le_rfl, hcur, trivial, Nat.zero_le _, by clear * - hcurW hW_rem hW; omega⟩
    | cons x rest ih =>
      intro cur hcur hpw hbd
      rcases List.pairwise_cons.mp hpw with ⟨hx_lt, hrest_pw⟩
      have hx := hbd x (List.mem_cons_self ..)
      have hrest_bd : ∀ y ∈ rest, x + 1 ≤ y ∧ y < j0 + numW2 := fun y hy =>
        ⟨Nat.succ_le_of_lt (hx_lt y hy), (hbd y (List.mem_cons_of_mem x hy)).2⟩
      have hrec := ih (x + 1) (by omega) hrest_pw hrest_bd
      have hcurW : (natEnc cur).length ≤ W := le_trans (natEnc_length_mono (by omega : cur ≤ j0 + numW2)) hHiW
      have hx1W : (natEnc x).length + 1 ≤ W := by
        have h1 : (natEnc x).length ≤ (natEnc (j0 + numW2)).length := natEnc_length_mono (by omega)
        clear * - h1 hHi1W; omega
      have hst := hCexp cur x W hW hcurW hx1W
      have hCexp_le : Cexp ≤ C0 := by dsimp only [C0]; omega
      dsimp only at hrec ⊢
      simp only [listScanRev, expandFlagsStepFn, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
        List.length_append, List.length_cons, List.length_replicate]
      have hEL : (listBitEnc boolBitEnc (true :: List.replicate (x - cur) false)).length = 4 * (x - cur + 1) := by
        rw [br_listBitEnc_bool_len, List.length_cons, List.length_replicate]
      have hx1L : (natEnc (x + 1)).length ≤ W := le_trans (PrimeCounting.natEnc_length_succ_le x) hx1W
      have hsub_add : (listScanRev expandFlagsStepFn (x + 1) rest).1 - cur =
          (x - cur + 1) + ((listScanRev expandFlagsStepFn (x + 1) rest).1 - (x + 1)) := by
        have := hrec.1; omega
      have hst_t : tmExpandFlagsStep.timeOf (cur, x) ≤ C0 * ((x - cur + 1) * W) :=
        le_trans hst.1 (Nat.mul_le_mul_right _ hCexp_le)
      have hst_s : tmExpandFlagsStep.spaceOf (cur, x) ≤ C0 * ((x - cur + 1) * W) :=
        le_trans hst.2 (Nat.mul_le_mul_right _ hCexp_le)
      have hW_step : W ≤ (x - cur + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
      have hgap_step : x - cur + 1 ≤ (x - cur + 1) * W := Nat.le_mul_of_pos_right _ hW
      have h1_step : 1 ≤ (x - cur + 1) * W := le_trans hW hW_step
      refine ⟨by have := hrec.1; omega, hrec.2.1, by have := hrec.2.2.1; omega, ?_, ?_⟩
      · rw [hsub_add, Nat.add_mul, hEL]
        have hr1 : (x - cur + 1) * (2 * C0 * W + 300 * W) = 2 * (C0 * ((x - cur + 1) * W)) + 300 * ((x - cur + 1) * W) := by ring
        rw [hr1]
        clear * - hst_t hrec hcurW hx1W hx1L hW_step hgap_step h1_step; omega
      · rw [hEL]
        have hgap_le : x - cur + 1 ≤ j0 + numW2 - cur + 1 := by omega
        have hrem_le : j0 + numW2 - (x + 1) + 1 ≤ j0 + numW2 - cur + 1 := by omega
        have hM1 : (x - cur + 1) * W ≤ (j0 + numW2 - cur + 1) * W := Nat.mul_le_mul_right W hgap_le
        have hM2 : (j0 + numW2 - (x + 1) + 1) * W ≤ (j0 + numW2 - cur + 1) * W := Nat.mul_le_mul_right W hrem_le
        have hrec_s : PrimeCounting.listScanSpace natEnc natEnc boolBitEnc expandFlagsStepFn tmExpandFlagsStep.spaceOf (x + 1) rest ≤
            2 * C0 * ((j0 + numW2 - cur + 1) * W) + 300 * ((j0 + numW2 - cur + 1) * W) :=
          le_trans hrec.2.2.2.2 (Nat.add_le_add (Nat.mul_le_mul_left _ hM2) (Nat.mul_le_mul_left _ hM2))
        have hr1 : 2 * C0 * ((j0 + numW2 - cur + 1) * W) = 2 * (C0 * ((j0 + numW2 - cur + 1) * W)) := by ring
        have hst_s' : C0 * ((x - cur + 1) * W) ≤ C0 * ((j0 + numW2 - cur + 1) * W) := Nat.mul_le_mul_left C0 hM1
        have hcur_s : max (tmExpandFlagsStep.spaceOf (cur, x))
            (3 * (natEnc cur).length + 2 * (natEnc x).length + 4 * (4 * (x - cur + 1)) + 2 * (natEnc (x + 1)).length + 8) ≤
            2 * C0 * ((j0 + numW2 - cur + 1) * W) + 300 * ((j0 + numW2 - cur + 1) * W) :=
          max_le
            (by rw [hr1]; clear * - hst_s hst_s'; omega)
            (by clear * - hM1 hcurW hx1W hx1L hW_step hgap_step h1_step; omega)
        exact max_le hcur_s hrec_s
  have hEM := hExpMeta fIn j0 (by omega) hfPw hfBd
  dsimp only at hEM
  let res := listScanRev expandFlagsStepFn j0 fIn
  have hRes1L : (natEnc res.1).length ≤ W := le_trans (natEnc_length_mono hEM.2.1) hHiW
  have hRes2L : (listBitEnc boolBitEnc res.2).length ≤ 4 * K := by
    rw [br_listBitEnc_bool_len, hEM.2.2.1]
    have h1 : res.1 - j0 ≤ numW2 := by dsimp only [res]; have := hEM.2.1; omega
    have h2 : numW2 ≤ K := le_trans (by omega : numW2 ≤ fIn.length + numW2 + 1) (Nat.le_mul_of_pos_right _ hW)
    omega
  have hEScOutL : (pairBitEnc natEnc (listBitEnc boolBitEnc) res).length ≤ 10 * K := by
    rw [pairBitEnc_length]; clear * - hRes1L hRes2L hW_K h1_K; omega
  have ⟨hLH_t, hLH_s⟩ := br_fst_ts nat2Enc (listBitEnc natEnc) q hLHL hfInL
  have ⟨hFI_t, hFI_s⟩ := br_snd_ts nat2Enc (listBitEnc natEnc) q hLHL hfInL
  have ⟨hJ0_t0, hJ0_s0⟩ := br_comp_ts _ (TM2Spec.fst natEnc natEnc) q hLH_t hLH_s (br_fst_ts natEnc natEnc (j0, j0 + numW2) hJ0L hHiW).1 (br_fst_ts natEnc natEnc (j0, j0 + numW2) hJ0L hHiW).2 hInL hLHL hJ0L
  have ⟨hHi_t0, hHi_s0⟩ := br_comp_ts _ (TM2Spec.snd natEnc natEnc) q hLH_t hLH_s (br_snd_ts natEnc natEnc (j0, j0 + numW2) hJ0L hHiW).1 (br_snd_ts natEnc natEnc (j0, j0 + numW2) hJ0L hHiW).2 hInL hLHL hHiW
  have hJ0_t := le_trans hJ0_t0 (by clear * - hW_K h1_K; omega : _ ≤ 600 * K)
  have hJ0_s := le_trans hJ0_s0 (by clear * - hW_K h1_K; omega : _ ≤ 300 * K)
  have hHi_t := le_trans hHi_t0 (by clear * - hW_K h1_K; omega : _ ≤ 600 * K)
  have hHi_s := le_trans hHi_s0 (by clear * - hW_K h1_K; omega : _ ≤ 300 * K)
  have ⟨hEScIn_t, hEScIn_s, hEScIn_o⟩ := br_pair_ts _ _ q hJ0_t hJ0_s hFI_t hFI_s hInL hJ0L hfInL
  have hESc_t : (tmListScanStream tmExpandFlagsStep).timeOf (j0, fIn) ≤ 10 ^ 4 * (C0 * K) := by
    have ht := tmListScanStream_timeOf_le tmExpandFlagsStep (j0, fIn)
    dsimp only at ht
    have hmul : (res.1 - j0) * (2 * C0 * W + 300 * W) ≤ 302 * (C0 * K) := by
      have h1 : res.1 - j0 ≤ fIn.length + numW2 + 1 := by dsimp only [res]; have := hEM.2.1; omega
      have h2 : 2 * C0 * W + 300 * W ≤ 302 * (C0 * W) := by
        have hr : 2 * C0 * W = 2 * (C0 * W) := by ring
        have hcw : W ≤ C0 * W := Nat.le_mul_of_pos_left W hC1
        rw [hr]; clear * - hcw; omega
      calc _ ≤ (fIn.length + numW2 + 1) * (302 * (C0 * W)) := Nat.mul_le_mul h1 h2
        _ = 302 * (C0 * K) := by dsimp only [K]; ring
    dsimp only [res] at hmul hRes1L hRes2L
    clear * - ht hEM hmul hJ0L hfInL hRes1L hRes2L hW_K h1_K hK_C; omega
  have hESc_s : (tmListScanStream tmExpandFlagsStep).spaceOf (j0, fIn) ≤ 10 ^ 4 * (C0 * K) := by
    have hs := tmListScanStream_spaceOf_le tmExpandFlagsStep (j0, fIn)
    dsimp only at hs
    have hsub : j0 + numW2 - j0 = numW2 := Nat.add_sub_cancel_left j0 numW2
    have hnumK : (numW2 + 1) * W ≤ K := Nat.mul_le_mul_right W (by omega)
    have hsp : 2 * C0 * ((j0 + numW2 - j0 + 1) * W) + 300 * ((j0 + numW2 - j0 + 1) * W) ≤ 302 * (C0 * K) := by
      rw [hsub]
      have h1 : 2 * C0 * ((numW2 + 1) * W) ≤ 2 * (C0 * K) := by
        have hr : 2 * C0 * ((numW2 + 1) * W) = 2 * (C0 * ((numW2 + 1) * W)) := by ring
        rw [hr]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C0 hnumK)
      have h2 : 300 * ((numW2 + 1) * W) ≤ 300 * (C0 * K) := Nat.mul_le_mul_left 300 (le_trans hnumK hK_C)
      clear * - h1 h2; omega
    dsimp only [res] at hRes1L hRes2L
    clear * - hs hEM hsp hJ0L hfInL hRes1L hRes2L hW_K h1_K hK_C; omega
  have ⟨hMExp_t, hMExp_s⟩ := br_comp_ts _ _ q hEScIn_t hEScIn_s hESc_t hESc_s hInL hEScIn_o hEScOutL
  have ⟨hAll_t, hAll_s, _⟩ := br_pair_ts _ _ q hHi_t hHi_s hMExp_t hMExp_s hInL hHiW hEScOutL
  have hm : 10 ^ 5 * C0 * K = 10 ^ 5 * (C0 * K) := by ring
  refine ⟨hEM.1, hEM.2.1, hEM.2.2.1, ?_, ?_⟩
  · unfold tmFlagExpSub; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - hW_K h1_K hK_C; omega)
  · unfold tmFlagExpSub; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - hW_K h1_K hK_C; omega)

attribute [irreducible] tmFlagExpSub

private def flagTailFn (r : ℕ × (ℕ × List Bool)) : List Bool :=
  r.2.2.reverse ++ List.replicate (r.1 - r.2.1) false

private noncomputable def tmFlagTailSub :
    TM2Spec (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc))) (listBitEnc boolBitEnc) flagTailFn :=
  let ea := pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc))
  let mHi := TM2Spec.fst natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc))
  let mRes := TM2Spec.snd natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc))
  let mCur := TM2Spec.comp mRes (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mPref := TM2Spec.comp (TM2Spec.comp mRes (TM2Spec.snd natEnc (listBitEnc boolBitEnc))) (tmListReverse boolBitEnc)
  let mRem := TM2Spec.comp (TM2Spec.pair mHi mCur) tmNatSub
  let mTail := TM2Spec.comp (TM2Spec.pair mRem (TM2Spec.const ea boolBitEnc false)) (tmReplicate boolBitEnc)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mPref mTail) (tmListAppend boolBitEnc)) (fun _ => rfl)

private lemma tmFlagTailSub_bounds :
    ∃ C : ℕ, ∀ (hi cur numW2 W : ℕ) (prefRev : List Bool),
      1 ≤ W → (natEnc hi).length ≤ W → cur ≤ hi → hi - cur ≤ numW2 → prefRev.length ≤ numW2 →
      tmFlagTailSub.timeOf (hi, (cur, prefRev)) ≤ C * ((numW2 + 1) * W) ∧
      tmFlagTailSub.spaceOf (hi, (cur, prefRev)) ≤ C * ((numW2 + 1) * W) := by
  obtain ⟨CrevB, hCrevB⟩ := hasTSO_tmListReverse boolBitEnc
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate boolBitEnc
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend boolBitEnc
  let C0 := CrevB + Crep + Capp + 1
  refine ⟨10 ^ 5 * C0, fun hi cur numW2 W prefRev hW hHiW hCurLe hRemLe hPrefLen => ?_⟩
  let r : ℕ × (ℕ × List Bool) := (hi, (cur, prefRev))
  let K := (numW2 + 1) * W
  have hW_K : W ≤ K := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hCurW : (natEnc cur).length ≤ W := le_trans (natEnc_length_mono hCurLe) hHiW
  have hRemW : (natEnc (hi - cur)).length ≤ W := le_trans (natEnc_length_sub_le hi cur) hHiW
  have hNumK : numW2 ≤ K := le_trans (Nat.le_succ numW2) (Nat.le_mul_of_pos_right _ hW)
  have hPrefRevL : (listBitEnc boolBitEnc prefRev).length ≤ 4 * K := by
    rw [br_listBitEnc_bool_len]; omega
  have hPrefL : (listBitEnc boolBitEnc prefRev.reverse).length ≤ 4 * K := by
    rw [PrimeCounting.listBitEnc_reverse_length]; exact hPrefRevL
  have hTailL : (listBitEnc boolBitEnc (List.replicate (hi - cur) false)).length ≤ 4 * K := by
    rw [br_listBitEnc_bool_len, List.length_replicate]; omega
  have hOutL : (listBitEnc boolBitEnc (prefRev.reverse ++ List.replicate (hi - cur) false)).length ≤ 8 * K := by
    rw [listBitEnc_append, List.length_append]; omega
  have hResL : (pairBitEnc natEnc (listBitEnc boolBitEnc) (cur, prefRev)).length ≤ 10 * K := by
    rw [pairBitEnc_length]; dsimp only; clear * - hCurW hPrefRevL hW_K h1_K; omega
  have hInL : (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc)) r).length ≤ 14 * K := by
    rw [pairBitEnc_length]; dsimp only [r]; clear * - hHiW hResL hW_K h1_K; omega
  have ⟨hHi_t, hHi_s⟩ := br_fst_ts natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc)) r hHiW hResL
  have ⟨hRes_t, hRes_s⟩ := br_snd_ts natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc)) r hHiW hResL
  have ⟨hCur_t0, hCur_s0⟩ := br_comp_ts _ (TM2Spec.fst natEnc (listBitEnc boolBitEnc)) r hRes_t hRes_s (br_fst_ts natEnc (listBitEnc boolBitEnc) (cur, prefRev) hCurW hPrefRevL).1 (br_fst_ts natEnc (listBitEnc boolBitEnc) (cur, prefRev) hCurW hPrefRevL).2 hInL hResL hCurW
  have ⟨hPR_t0, hPR_s0⟩ := br_comp_ts _ (TM2Spec.snd natEnc (listBitEnc boolBitEnc)) r hRes_t hRes_s (br_snd_ts natEnc (listBitEnc boolBitEnc) (cur, prefRev) hCurW hPrefRevL).1 (br_snd_ts natEnc (listBitEnc boolBitEnc) (cur, prefRev) hCurW hPrefRevL).2 hInL hResL hPrefRevL
  have hCur_t := le_trans hCur_t0 (by clear * - hW_K h1_K; omega : _ ≤ 600 * K)
  have hCur_s := le_trans hCur_s0 (by clear * - hW_K h1_K; omega : _ ≤ 300 * K)
  have hPR_t := le_trans hPR_t0 (by clear * - hW_K h1_K; omega : _ ≤ 600 * K)
  have hPR_s := le_trans hPR_s0 (by clear * - hW_K h1_K; omega : _ ≤ 300 * K)
  have hrevB := hCrevB prefRev trivial; dsimp only at hrevB
  have hCrevB_le : CrevB ≤ C0 := by dsimp only [C0]; omega
  have hCrep_le : Crep ≤ C0 := by dsimp only [C0]; omega
  have hCapp_le : Capp ≤ C0 := by dsimp only [C0]; omega
  have hrevB_t : (tmListReverse boolBitEnc).timeOf prefRev ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hrevB.1 (hr ▸ Nat.mul_le_mul hCrevB_le (by clear * - hPrefRevL h1_K; omega))
  have hrevB_s : (tmListReverse boolBitEnc).spaceOf prefRev ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hrevB.2.1 (hr ▸ Nat.mul_le_mul hCrevB_le (by clear * - hPrefRevL h1_K; omega))
  have ⟨hPref_t0, hPref_s0⟩ := br_comp_ts _ (tmListReverse boolBitEnc) r hPR_t hPR_s hrevB_t hrevB_s hInL hPrefRevL hPrefL
  have hPref_t := le_trans hPref_t0 (by clear * - hW_K h1_K hK_C; omega : _ ≤ 3000 * (C0 * K))
  have hPref_s := le_trans hPref_s0 (by clear * - hW_K h1_K hK_C; omega : _ ≤ 1000 * (C0 * K))
  have ⟨hRmp_t, hRmp_s, hRmp_o⟩ := br_pair_ts _ _ r hHi_t hHi_s hCur_t hCur_s hInL hHiW hCurW
  have hsub_t : tmNatSub.timeOf (hi, cur) ≤ 60 * W := le_trans (tmNatSub_timeOf_le _) (by dsimp only; clear * - hHiW hCurW hW; omega)
  have hsub_s : tmNatSub.spaceOf (hi, cur) ≤ 30 * W := le_trans (tmNatSub_spaceOf_le _) (by dsimp only; clear * - hHiW hCurW hW; omega)
  have ⟨hRm_t, hRm_s⟩ := br_comp_ts _ tmNatSub r hRmp_t hRmp_s hsub_t hsub_s hInL hRmp_o hRemW
  have hB1 : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have ⟨hCFb_t, hCFb_s⟩ := br_const_ts _ boolBitEnc false r hInL (hB1 false)
  have ⟨hTlp_t, hTlp_s, hTlp_o⟩ := br_pair_ts _ _ r hRm_t hRm_s hCFb_t hCFb_s hInL hRemW (hB1 false)
  have hrep := hCrep (hi - cur, false) trivial; dsimp only at hrep
  have hrep_bd : (hi - cur + 1) * ((natEnc (hi - cur)).length + (boolBitEnc false).length + 1) ≤ 3 * K := by
    have h1 : hi - cur + 1 ≤ numW2 + 1 := by omega
    have h2 : (natEnc (hi - cur)).length + (boolBitEnc false).length + 1 ≤ 3 * W := by simp [boolBitEnc]; omega
    calc _ ≤ (numW2 + 1) * (3 * W) := Nat.mul_le_mul h1 h2
      _ = 3 * K := by dsimp only [K]; ring
  have hrep_t : (tmReplicate boolBitEnc).timeOf (hi - cur, false) ≤ 3 * (C0 * K) := by
    have hr : C0 * (3 * K) = 3 * (C0 * K) := by ring
    exact le_trans hrep.1 (hr ▸ Nat.mul_le_mul hCrep_le hrep_bd)
  have hrep_s : (tmReplicate boolBitEnc).spaceOf (hi - cur, false) ≤ 3 * (C0 * K) := by
    have hr : C0 * (3 * K) = 3 * (C0 * K) := by ring
    exact le_trans hrep.2.1 (hr ▸ Nat.mul_le_mul hCrep_le hrep_bd)
  have ⟨hTl_t0, hTl_s0⟩ := br_comp_ts _ (tmReplicate boolBitEnc) r hTlp_t hTlp_s hrep_t hrep_s hInL hTlp_o hTailL
  have hTl_t := le_trans hTl_t0 (by clear * - hW_K h1_K hK_C; omega : _ ≤ 2 * 10 ^ 4 * (C0 * K))
  have hTl_s := le_trans hTl_s0 (by clear * - hW_K h1_K hK_C; omega : _ ≤ 5000 * (C0 * K))
  have ⟨hAp_t, hAp_s, hAp_o⟩ := br_pair_ts _ _ r hPref_t hPref_s hTl_t hTl_s hInL hPrefL hTailL
  have happ := hCapp (prefRev.reverse, List.replicate (hi - cur) false) trivial; dsimp only at happ
  have happ_bd : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (prefRev.reverse, List.replicate (hi - cur) false)).length + 1 ≤ 15 * K := by
    rw [pairBitEnc_length]; dsimp only; clear * - hPrefL hTailL h1_K; omega
  have happ_t : (tmListAppend boolBitEnc).timeOf (prefRev.reverse, List.replicate (hi - cur) false) ≤ 15 * (C0 * K) := by
    have hr : C0 * (15 * K) = 15 * (C0 * K) := by ring
    exact le_trans happ.1 (hr ▸ Nat.mul_le_mul hCapp_le happ_bd)
  have happ_s : (tmListAppend boolBitEnc).spaceOf (prefRev.reverse, List.replicate (hi - cur) false) ≤ 15 * (C0 * K) := by
    have hr : C0 * (15 * K) = 15 * (C0 * K) := by ring
    exact le_trans happ.2.1 (hr ▸ Nat.mul_le_mul hCapp_le happ_bd)
  have ⟨hAll_t, hAll_s⟩ := br_comp_ts _ (tmListAppend boolBitEnc) r hAp_t hAp_s happ_t happ_s hInL hAp_o hOutL
  have hm : 10 ^ 5 * C0 * K = 10 ^ 5 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmFlagTailSub; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - hW_K h1_K hK_C; omega)
  · unfold tmFlagTailSub; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - hW_K h1_K hK_C; omega)

attribute [irreducible] tmFlagTailSub

/-- Linear-scan `TM2Spec` computing `flagRangeFromSorted ((j0, numW2), F)`. -/
noncomputable def tmFlagRangeFromSorted :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc)) (listBitEnc boolBitEnc) flagRangeFromSorted :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmFlagFiltSub tmFlagExpSub) tmFlagTailSub) (fun _ => rfl)

lemma tmFlagRangeFromSorted_bounds :
    ∃ C : ℕ, ∀ (j0 numW2 W : ℕ) (F : List ℕ),
      1 ≤ W → (natEnc (j0 + numW2)).length + 1 ≤ W →
      F.Pairwise (· < ·) → (∀ x ∈ F, (natEnc x).length ≤ W) →
      tmFlagRangeFromSorted.timeOf ((j0, numW2), F) ≤ C * ((F.length + numW2 + 1) * W) ∧
      tmFlagRangeFromSorted.spaceOf ((j0, numW2), F) ≤ C * ((F.length + numW2 + 1) * W) := by
  obtain ⟨Cf, hCf⟩ := tmFlagFiltSub_bounds
  obtain ⟨Ce, hCe⟩ := tmFlagExpSub_bounds
  obtain ⟨Ct, hCt⟩ := tmFlagTailSub_bounds
  let C0 := Cf + Ce + Ct + 1
  refine ⟨1000 * C0, fun j0 numW2 W F hW hHi1W hFpw hFW => ?_⟩
  let p : (ℕ × ℕ) × List ℕ := ((j0, numW2), F)
  let K := (F.length + numW2 + 1) * W
  have hW_K : W ≤ K := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hHiW : (natEnc (j0 + numW2)).length ≤ W := by omega
  have hJ0L : (natEnc j0).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right j0 numW2)) hHiW
  have hNumL : (natEnc numW2).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left numW2 j0)) hHiW
  have hJNL : (nat2Enc (j0, numW2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hLHL : (nat2Enc (j0, j0 + numW2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hFL : (listBitEnc natEnc F).length ≤ 4 * K := by
    have h1 := br_listBitEnc_nat_le F W hFW
    have h2 : F.length * (2 * W + 2) ≤ 4 * K := by
      calc _ ≤ (F.length + numW2 + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * K := by dsimp only [K]; ring
    exact le_trans h1 h2
  have hInL : (pairBitEnc nat2Enc (listBitEnc natEnc) p).length ≤ 16 * K := by
    rw [pairBitEnc_length]; dsimp only [p]; clear * - hJNL hFL hW_K h1_K; omega
  let fIn := (listScanRev filterRangeStepFn (j0, j0 + numW2) F).2.reverse
  have hfIn_eq : fIn = F.filter (fun j => decide (j0 ≤ j) && decide (j < j0 + numW2)) :=
    listScanRev_filterRangeStepFn j0 (j0 + numW2) F
  have hfIn_pw : fIn.Pairwise (· < ·) := by rw [hfIn_eq]; exact hFpw.filter _
  have hfIn_bd : ∀ x ∈ fIn, j0 ≤ x ∧ x < j0 + numW2 := fun x hx => by
    rw [hfIn_eq] at hx; have := (List.mem_filter.mp hx).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
  have hfIn_len_le : fIn.length ≤ F.length := by rw [hfIn_eq]; exact List.length_filter_le _ _
  have hfInL : (listBitEnc natEnc fIn).length ≤ 4 * K := by
    have h1 := br_listBitEnc_nat_le fIn W (fun x hx => le_trans (natEnc_length_mono (le_of_lt (hfIn_bd x hx).2)) hHiW)
    have h2 : fIn.length * (2 * W + 2) ≤ 4 * K := by
      calc _ ≤ (F.length + numW2 + 1) * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * K := by dsimp only [K]; ring
    exact le_trans h1 h2
  have hMid1L : (pairBitEnc nat2Enc (listBitEnc natEnc) (flagFiltFn p)).length ≤ 16 * K := by
    unfold flagFiltFn; dsimp only [p]; rw [pairBitEnc_length]; dsimp only
    dsimp only [fIn] at hfInL; clear * - hLHL hfInL hW_K h1_K; omega
  have h1 := hCf j0 numW2 W F hW hHiW hFW
  have h2 := hCe j0 numW2 W fIn hW hHi1W hfIn_pw hfIn_bd
  dsimp only at h2
  let res := listScanRev expandFlagsStepFn j0 fIn
  have hCurW : (natEnc res.1).length ≤ W := le_trans (natEnc_length_mono h2.2.1) hHiW
  have hRemLe : j0 + numW2 - res.1 ≤ numW2 := by dsimp only [res]; have := h2.1; omega
  have hPrefLen : res.2.length ≤ numW2 := by dsimp only [res]; have := h2.2.2.1; have := h2.2.1; omega
  have h3 := hCt (j0 + numW2) res.1 numW2 W res.2 hW hHiW h2.2.1 hRemLe hPrefLen
  have hNumK : numW2 ≤ K := le_trans (by omega : numW2 ≤ F.length + numW2 + 1) (Nat.le_mul_of_pos_right _ hW)
  have hRes2L : (listBitEnc boolBitEnc res.2).length ≤ 4 * K := by rw [br_listBitEnc_bool_len]; omega
  have hMid2L : (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc)) (flagExpFn (flagFiltFn p))).length ≤ 20 * K := by
    unfold flagExpFn flagFiltFn; dsimp only [p]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
    change 2 * (natEnc (j0 + numW2)).length + 2 + (2 * (natEnc res.1).length + 2 + (listBitEnc boolBitEnc res.2).length) ≤ 20 * K
    clear * - hHiW hCurW hRes2L hW_K h1_K; omega
  have hOutL : (listBitEnc boolBitEnc (flagTailFn (flagExpFn (flagFiltFn p)))).length ≤ 8 * K := by
    unfold flagTailFn flagExpFn flagFiltFn; dsimp only [p]
    change (listBitEnc boolBitEnc (res.2.reverse ++ List.replicate (j0 + numW2 - res.1) false)).length ≤ 8 * K
    rw [listBitEnc_append, List.length_append, PrimeCounting.listBitEnc_reverse_length,
      br_listBitEnc_bool_len (List.replicate (j0 + numW2 - res.1) false), List.length_replicate]
    clear * - hRes2L hRemLe hNumK; omega
  have hCf_le : Cf ≤ C0 := by dsimp only [C0]; omega
  have hCe_le : Ce ≤ C0 := by dsimp only [C0]; omega
  have hCt_le : Ct ≤ C0 := by dsimp only [C0]; omega
  have hF_t : tmFlagFiltSub.timeOf p ≤ C0 * K := le_trans h1.1 (Nat.mul_le_mul_right K hCf_le)
  have hF_s : tmFlagFiltSub.spaceOf p ≤ C0 * K := le_trans h1.2 (Nat.mul_le_mul_right K hCf_le)
  have hK2_le : (fIn.length + numW2 + 1) * W ≤ K := Nat.mul_le_mul_right W (by omega)
  have hE_t : tmFlagExpSub.timeOf (flagFiltFn p) ≤ C0 * K := le_trans h2.2.2.2.1 (Nat.mul_le_mul hCe_le hK2_le)
  have hE_s : tmFlagExpSub.spaceOf (flagFiltFn p) ≤ C0 * K := le_trans h2.2.2.2.2 (Nat.mul_le_mul hCe_le hK2_le)
  have hK3_le : (numW2 + 1) * W ≤ K := Nat.mul_le_mul_right W (by omega)
  have hT_t : tmFlagTailSub.timeOf (flagExpFn (flagFiltFn p)) ≤ C0 * K := le_trans h3.1 (Nat.mul_le_mul hCt_le hK3_le)
  have hT_s : tmFlagTailSub.spaceOf (flagExpFn (flagFiltFn p)) ≤ C0 * K := le_trans h3.2 (Nat.mul_le_mul hCt_le hK3_le)
  have ⟨hFE_t, hFE_s⟩ := br_comp_ts tmFlagFiltSub tmFlagExpSub p hF_t hF_s hE_t hE_s hInL hMid1L hMid2L
  have ⟨hAll_t, hAll_s⟩ := br_comp_ts _ tmFlagTailSub p hFE_t hFE_s hT_t hT_s hInL hMid2L hOutL
  have hm : 1000 * C0 * K = 1000 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmFlagRangeFromSorted; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - hW_K h1_K hK_C; omega)
  · unfold tmFlagRangeFromSorted; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - hW_K h1_K hK_C; omega)

attribute [irreducible] tmFlagRangeFromSorted

/-! ## Section 5: Subblock Offset Flattening & Local-Arithmetic Gap Encoding -/

/-- Shift step: given state `(W₁, off0)` and a subblock offset list `us`, emits `us.map (off0 + ·)`
and advances `off0 ↦ off0 + W₁`. -/
private def shiftSubStepFn (q : (ℕ × ℕ) × List ℕ) : (ℕ × ℕ) × List ℕ :=
  ((q.1.1, q.1.2 + q.1.1), q.2.map (q.1.2 + ·))

/-- Flatten `q` subblock offset lists (each relative to `r * W₁`) into a single ascending list of
local `W₂`-offsets `< q * W₁`. -/
def flattenSubblockOffsets (p : ℕ × List (List ℕ)) : List ℕ :=
  (listScanMap shiftSubStepFn (p.1, 0) p.2).flatten

lemma flattenSubblockOffsets_spec (W₁ : ℕ) :
    ∀ (subLists : List (List ℕ)) (off0 : ℕ),
      (listScanMap shiftSubStepFn (W₁, off0) subLists).flatten =
        ((List.range subLists.length).map (fun r => (subLists.getD r []).map (fun u => off0 + r * W₁ + u))).flatten
  | [], _ => rfl
  | us :: rest, off0 => by
    have ih := flattenSubblockOffsets_spec W₁ rest (off0 + W₁)
    simp only [listScanMap, shiftSubStepFn, List.flatten_cons, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, zero_mul, add_zero,
      List.getD_cons_zero]
    rw [ih]
    congr 1; congr 1
    apply List.map_congr_left; intro r _
    dsimp only [Function.comp_apply]
    simp only [List.getD_cons_succ]
    apply List.map_congr_left; intro u _
    have : off0 + W₁ + r * W₁ + u = off0 + (r + 1) * W₁ + u := by ring
    exact this

lemma flattenSubblockOffsets_length_eq (W₁ : ℕ) (subs : List (List ℕ)) :
    (flattenSubblockOffsets (W₁, subs)).length = subs.flatten.length := by
  unfold flattenSubblockOffsets
  have hgen : ∀ (off0 : ℕ) (ss : List (List ℕ)),
      (listScanMap shiftSubStepFn (W₁, off0) ss).flatten.length = ss.flatten.length := by
    intro off0 ss; induction ss generalizing off0 with
    | nil => simp [listScanMap]
    | cons us rest ih => simp [listScanMap, shiftSubStepFn, ih]
  exact hgen 0 subs

lemma flattenSubblockOffsets_lt (W₁ : ℕ) (subs : List (List ℕ))
    (hSubLt : ∀ us ∈ subs, ∀ u ∈ us, u < W₁) :
    ∀ r ∈ flattenSubblockOffsets (W₁, subs), r < subs.length * W₁ := by
  unfold flattenSubblockOffsets
  have hgen : ∀ (off0 : ℕ) (ss : List (List ℕ)),
      (∀ us ∈ ss, ∀ u ∈ us, u < W₁) →
      ∀ r ∈ (listScanMap shiftSubStepFn (W₁, off0) ss).flatten, r < off0 + ss.length * W₁ := by
    intro off0 ss; induction ss generalizing off0 with
    | nil => intro _ _ h; simp [listScanMap] at h
    | cons us rest ih =>
      intro hlt r hr
      simp only [listScanMap, shiftSubStepFn, List.flatten_cons, List.mem_append, List.mem_map] at hr
      rcases hr with ⟨u, hu, rfl⟩ | hrest
      · have := hlt us (List.mem_cons_self ..) u hu
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · have := ih (off0 + W₁) (fun v hv => hlt v (List.mem_cons_of_mem us hv)) r hrest
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  intro r hr; have := hgen 0 subs hSubLt r hr; omega

lemma flattenSubblockOffsets_pairwise_mem (W₁ : ℕ) (subs : List (List ℕ))
    (hSubLt : ∀ us ∈ subs, ∀ u ∈ us, u < W₁)
    (hSubPw : ∀ us ∈ subs, us.Pairwise (· < ·)) :
    (flattenSubblockOffsets (W₁, subs)).Pairwise (· < ·) ∧
    ∀ r, r ∈ flattenSubblockOffsets (W₁, subs) ↔
      ∃ i < subs.length, ∃ u ∈ subs.getD i [], r = i * W₁ + u := by
  have hgen : ∀ (off0 : ℕ) (ss : List (List ℕ)),
      (∀ us ∈ ss, ∀ u ∈ us, u < W₁) → (∀ us ∈ ss, us.Pairwise (· < ·)) →
      ((listScanMap shiftSubStepFn (W₁, off0) ss).flatten).Pairwise (· < ·) ∧
      ∀ r, r ∈ (listScanMap shiftSubStepFn (W₁, off0) ss).flatten ↔
        ∃ i < ss.length, ∃ u ∈ ss.getD i [], r = off0 + i * W₁ + u := by
    intro off0 ss; induction ss generalizing off0 with
    | nil => intro _ _; simp [listScanMap]
    | cons us rest ih =>
      intro hlt hpw
      have hrec := ih (off0 + W₁) (fun v hv => hlt v (List.mem_cons_of_mem us hv))
        (fun v hv => hpw v (List.mem_cons_of_mem us hv))
      have hus_lt := hlt us (List.mem_cons_self ..)
      have hus_pw := hpw us (List.mem_cons_self ..)
      simp only [listScanMap, shiftSubStepFn, List.flatten_cons]
      constructor
      · rw [List.pairwise_append]
        refine ⟨by rw [List.pairwise_map]; exact hus_pw.imp (fun {a b} hab => by omega), hrec.1, ?_⟩
        intro a ha b hb
        rcases List.mem_map.mp ha with ⟨u, hu, rfl⟩
        rw [hrec.2] at hb
        rcases hb with ⟨i, _, v, _, rfl⟩
        have := hus_lt u hu; omega
      · intro r; rw [List.mem_append, List.mem_map, hrec.2]
        constructor
        · rintro (⟨u, hu, rfl⟩ | ⟨i, hi, u, hu, rfl⟩)
          · exact ⟨0, Nat.succ_pos _, u, hu, by omega⟩
          · exact ⟨i + 1, Nat.succ_lt_succ hi, u, hu, by rw [Nat.add_mul, one_mul]; omega⟩
        · rintro ⟨i, hi, u, hu, rfl⟩
          cases i with
          | zero => left; exact ⟨u, hu, by omega⟩
          | succ i =>
            right; exact ⟨i, Nat.lt_of_succ_lt_succ hi, u, hu, by rw [Nat.add_mul, one_mul]; omega⟩
  have h := hgen 0 subs hSubLt hSubPw
  refine ⟨h.1, fun r => ?_⟩
  rw [show flattenSubblockOffsets (W₁, subs) = (listScanMap shiftSubStepFn (W₁, 0) subs).flatten from rfl, h.2]
  simp only [zero_add]

private noncomputable def tmShiftList :
    TM2Spec (pairBitEnc natEnc (listBitEnc natEnc)) (listBitEnc natEnc) (fun q => q.2.map (q.1 + ·)) :=
  let mStep : TM2Spec nat2Enc nat2Enc (fun p => (p.1, p.1 + p.2)) :=
    TM2Spec.pair (TM2Spec.fst natEnc natEnc) tmNatAdd
  tmSpecCongr (CompressedConvolution.tmListScanMap natEnc natEnc natEnc (fun p => (p.1, p.1 + p.2)) mStep)
    (fun q => listScanMap_const (fun a b => a + b) q.1 q.2)

private lemma tmShiftList_bounds (off0 W : ℕ) (us : List ℕ)
    (hW : 1 ≤ W) (hoff : (natEnc off0).length ≤ W)
    (hus : ∀ u ∈ us, (natEnc u).length ≤ W ∧ (natEnc (off0 + u)).length ≤ W) :
    tmShiftList.timeOf (off0, us) ≤ 10 ^ 5 * ((us.length + 1) * W) ∧
    tmShiftList.spaceOf (off0, us) ≤ 10 ^ 4 * ((us.length + 1) * W) := by
  let mStep : TM2Spec nat2Enc nat2Enc (fun p => (p.1, p.1 + p.2)) :=
    TM2Spec.pair (TM2Spec.fst natEnc natEnc) tmNatAdd
  have hStep : ∀ u ∈ us, mStep.timeOf (off0, u) ≤ 400 * W ∧ mStep.spaceOf (off0, u) ≤ 200 * W := by
    intro u hu
    have huW := hus u hu
    have hInL : (nat2Enc (off0, u)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have ⟨hF_t, hF_s⟩ := br_fst_ts natEnc natEnc (off0, u) hoff huW.1
    have hadd_t : tmNatAdd.timeOf (off0, u) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; clear * - hoff huW hW; omega)
    have hadd_s : tmNatAdd.spaceOf (off0, u) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; clear * - hoff huW hW; omega)
    have ⟨hp_t, hp_s, _⟩ := br_pair_ts _ tmNatAdd (off0, u) hF_t hF_s hadd_t hadd_s hInL hoff huW.2
    exact ⟨by dsimp only [mStep]; clear * - hp_t hW; omega, by dsimp only [mStep]; clear * - hp_s hW; omega⟩
  have hUsL : (listBitEnc natEnc us).length ≤ 4 * ((us.length + 1) * W) := by
    have h1 := br_listBitEnc_nat_le us W (fun u hu => (hus u hu).1)
    have h2 : us.length * (2 * W + 2) ≤ 4 * ((us.length + 1) * W) := by
      calc _ ≤ (us.length + 1) * (4 * W) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((us.length + 1) * W) := by ring
    exact le_trans h1 h2
  have hOutL : (listBitEnc natEnc (us.map (off0 + ·))).length ≤ 4 * ((us.length + 1) * W) := by
    have h1 := br_listBitEnc_nat_le (us.map (off0 + ·)) W (fun y hy => by
      rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩; exact (hus u hu).2)
    rw [List.length_map] at h1
    have h2 : us.length * (2 * W + 2) ≤ 4 * ((us.length + 1) * W) := by
      calc _ ≤ (us.length + 1) * (4 * W) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((us.length + 1) * W) := by ring
    exact le_trans h1 h2
  have hScT := CompressedConvolution.tmListScanMap_timeOf_le natEnc natEnc natEnc (fun p => (p.1, p.1 + p.2)) mStep (off0, us)
  have hScS := CompressedConvolution.tmListScanMap_spaceOf_le natEnc natEnc natEnc (fun p => (p.1, p.1 + p.2)) mStep (off0, us)
  dsimp only at hScT hScS
  rw [listScanMap_const] at hScT hScS
  have hTimeSum := listScanTime_le_of_uniform (fun p : ℕ × ℕ => (p.1, p.1 + p.2))
    (fun q => 2 * mStep.timeOf q + 6 * (natEnc q.1).length + 8 * (natEnc q.2).length +
      18 * (natEnc q.1).length + 6 * (natEnc (q.1 + q.2)).length + 52)
    (fun s => s = off0) (1000 * W) off0 us rfl (fun s u hs hu => by
      subst hs; have hst := (hStep u hu).1; have huW := hus u hu
      exact ⟨by dsimp only; clear * - hst hoff huW hW; omega, rfl⟩)
  have hSpaceMax := listScanSpace_le_of_uniform (fun p : ℕ × ℕ => (p.1, p.1 + p.2))
    (fun q => mStep.spaceOf q + 4 * (natEnc q.1).length + 2 * (natEnc q.2).length +
      4 * (natEnc q.1).length + 2 * (natEnc (q.1 + q.2)).length + 12)
    (fun s => s = off0) (300 * W) off0 us rfl (fun s u hs hu => by
      subst hs; have hst := (hStep u hu).2; have huW := hus u hu
      exact ⟨by dsimp only; clear * - hst hoff huW hW; omega, rfl⟩)
  have hW_K : W ≤ (us.length + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have h1_K : 1 ≤ (us.length + 1) * W := le_trans hW hW_K
  have hmul : us.length * (1000 * W) ≤ 1000 * ((us.length + 1) * W) := by
    have : us.length * (1000 * W) = 1000 * (us.length * W) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W (Nat.le_succ _))
  have hInP : (pairBitEnc natEnc (listBitEnc natEnc) (off0, us)).length ≤ 10 * ((us.length + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only; clear * - hoff hUsL hW_K h1_K; omega
  have hOutL_hadd : (listBitEnc natEnc (List.map (HAdd.hAdd off0) us)).length ≤ 4 * ((us.length + 1) * W) := hOutL
  refine ⟨?_, ?_⟩
  · unfold tmShiftList; dsimp only [tmSpecCongr]
    exact le_trans hScT (by clear * - hTimeSum hmul hoff hUsL hOutL hOutL_hadd hInP hW_K h1_K; omega)
  · unfold tmShiftList; dsimp only [tmSpecCongr]
    exact le_trans hScS (by clear * - hSpaceMax hoff hUsL hOutL hOutL_hadd hInP hW_K h1_K; omega)

attribute [irreducible] tmShiftList

private noncomputable def tmShiftSubStep :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc)) (pairBitEnc nat2Enc (listBitEnc natEnc)) shiftSubStepFn :=
  let mSt := TM2Spec.fst nat2Enc (listBitEnc natEnc)
  let mW1 := TM2Spec.comp mSt (TM2Spec.fst natEnc natEnc)
  let mOff := TM2Spec.comp mSt (TM2Spec.snd natEnc natEnc)
  let mUs := TM2Spec.snd nat2Enc (listBitEnc natEnc)
  let mNextOff := TM2Spec.comp (TM2Spec.pair mOff mW1) tmNatAdd
  let mShifted := TM2Spec.comp (TM2Spec.pair mOff mUs) tmShiftList
  tmSpecCongr (TM2Spec.pair (TM2Spec.pair mW1 mNextOff) mShifted) (fun _ => rfl)

private lemma tmShiftSubStep_bounds (W₁ off0 W : ℕ) (us : List ℕ)
    (hW : 1 ≤ W) (hW1 : (natEnc W₁).length ≤ W) (hoff : (natEnc off0).length ≤ W)
    (hoffNext : (natEnc (off0 + W₁)).length ≤ W)
    (hus : ∀ u ∈ us, (natEnc u).length ≤ W ∧ (natEnc (off0 + u)).length ≤ W) :
    tmShiftSubStep.timeOf ((W₁, off0), us) ≤ 10 ^ 6 * ((us.length + 1) * W) ∧
    tmShiftSubStep.spaceOf ((W₁, off0), us) ≤ 10 ^ 5 * ((us.length + 1) * W) := by
  let q : (ℕ × ℕ) × List ℕ := ((W₁, off0), us)
  let K := (us.length + 1) * W
  have hW_K : W ≤ K := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hStL : (nat2Enc (W₁, off0)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hUsL : (listBitEnc natEnc us).length ≤ 4 * K := by
    have h1 := br_listBitEnc_nat_le us W (fun u hu => (hus u hu).1)
    have h2 : us.length * (2 * W + 2) ≤ 4 * K := by
      calc _ ≤ (us.length + 1) * (4 * W) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * K := by dsimp only [K]; ring
    exact le_trans h1 h2
  have hShL : (listBitEnc natEnc (us.map (off0 + ·))).length ≤ 4 * K := by
    have h1 := br_listBitEnc_nat_le (us.map (off0 + ·)) W (fun y hy => by
      rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩; exact (hus u hu).2)
    rw [List.length_map] at h1
    have h2 : us.length * (2 * W + 2) ≤ 4 * K := by
      calc _ ≤ (us.length + 1) * (4 * W) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * K := by dsimp only [K]; ring
    exact le_trans h1 h2
  have hInL : (pairBitEnc nat2Enc (listBitEnc natEnc) q).length ≤ 16 * K := by
    rw [pairBitEnc_length]; dsimp only [q]; clear * - hStL hUsL hW_K h1_K; omega
  have ⟨hSt_t, hSt_s⟩ := br_fst_ts nat2Enc (listBitEnc natEnc) q hStL hUsL
  have ⟨hUs_t, hUs_s⟩ := br_snd_ts nat2Enc (listBitEnc natEnc) q hStL hUsL
  have ⟨hW1_t, hW1_s⟩ := br_comp_ts _ (TM2Spec.fst natEnc natEnc) q hSt_t hSt_s (br_fst_ts natEnc natEnc (W₁, off0) hW1 hoff).1 (br_fst_ts natEnc natEnc (W₁, off0) hW1 hoff).2 hInL hStL hW1
  have ⟨hOff_t, hOff_s⟩ := br_comp_ts _ (TM2Spec.snd natEnc natEnc) q hSt_t hSt_s (br_snd_ts natEnc natEnc (W₁, off0) hW1 hoff).1 (br_snd_ts natEnc natEnc (W₁, off0) hW1 hoff).2 hInL hStL hoff
  have ⟨hNp_t, hNp_s, hNp_o⟩ := br_pair_ts _ _ q hOff_t hOff_s hW1_t hW1_s hInL hoff hW1
  have hadd_t : tmNatAdd.timeOf (off0, W₁) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; clear * - hoff hW1 hW; omega)
  have hadd_s : tmNatAdd.spaceOf (off0, W₁) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; clear * - hoff hW1 hW; omega)
  have ⟨hNO_t, hNO_s⟩ := br_comp_ts _ tmNatAdd q hNp_t hNp_s hadd_t hadd_s hInL hNp_o hoffNext
  have ⟨hNSt_t, hNSt_s, hNSt_o⟩ := br_pair_ts _ _ q hW1_t hW1_s hNO_t hNO_s hInL hW1 hoffNext
  have ⟨hSp_t, hSp_s, hSp_o⟩ := br_pair_ts _ _ q hOff_t hOff_s hUs_t hUs_s hInL hoff hUsL
  have hsh := tmShiftList_bounds off0 W us hW hoff hus
  have ⟨hSh_t, hSh_s⟩ := br_comp_ts _ tmShiftList q hSp_t hSp_s hsh.1 hsh.2 hInL hSp_o hShL
  have ⟨hAll_t, hAll_s, _⟩ := br_pair_ts _ _ q hNSt_t hNSt_s hSh_t hSh_s hInL hNSt_o hShL
  refine ⟨?_, ?_⟩
  · change (TM2Spec.pair _ _).timeOf q ≤ _; clear * - hAll_t hW_K h1_K; omega
  · change (TM2Spec.pair _ _).spaceOf q ≤ _; clear * - hAll_s hW_K h1_K; omega

attribute [irreducible] tmShiftSubStep

/-- Linear-time `TM2Spec` flattening `q` subblock offset lists into ascending local `W₂`-offsets. -/
noncomputable def tmFlattenSubblockOffsets :
    TM2Spec (pairBitEnc natEnc (listBitEnc (listBitEnc natEnc))) (listBitEnc natEnc)
      flattenSubblockOffsets :=
  let ea := pairBitEnc natEnc (listBitEnc (listBitEnc natEnc))
  let mW1 := TM2Spec.fst natEnc (listBitEnc (listBitEnc natEnc))
  let mSubs := TM2Spec.snd natEnc (listBitEnc (listBitEnc natEnc))
  let mSt0 := TM2Spec.pair mW1 (TM2Spec.const ea natEnc 0)
  let mScan := TM2Spec.comp (TM2Spec.pair mSt0 mSubs)
    (CompressedConvolution.tmListScanMap nat2Enc (listBitEnc natEnc) (listBitEnc natEnc) shiftSubStepFn tmShiftSubStep)
  tmSpecCongr (TM2Spec.comp mScan (CompressedConvolution.tmListFlatten natEnc)) (fun _ => rfl)

lemma tmFlattenSubblockOffsets_bounds :
    ∃ C : ℕ, ∀ (W₁ W : ℕ) (subs : List (List ℕ)),
      1 ≤ W → (natEnc W₁).length ≤ W → (natEnc (subs.length * W₁)).length ≤ W →
      (∀ us ∈ subs, ∀ u ∈ us, u < W₁) →
      let tot := subs.length + subs.flatten.length + 1
      tmFlattenSubblockOffsets.timeOf (W₁, subs) ≤ C * (tot * W) ∧
      tmFlattenSubblockOffsets.spaceOf (W₁, subs) ≤ C * (tot * W) := by
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  let C0 := Cfl + 1
  refine ⟨10 ^ 8 * C0, fun W₁ W subs hW hW1W hW2W hSubLt => ?_⟩
  intro tot
  let p : ℕ × List (List ℕ) := (W₁, subs)
  let K := tot * W
  have hW_K : W ≤ K := Nat.le_mul_of_pos_left W (by dsimp only [tot]; omega)
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hSubsL : (listBitEnc (listBitEnc natEnc) subs).length ≤ 10 * K := by
    have hgen : ∀ ss : List (List ℕ), (∀ us ∈ ss, ∀ u ∈ us, u < W₁) →
        (listBitEnc (listBitEnc natEnc) ss).length ≤ (ss.length + ss.flatten.length) * (4 * W + 4) := by
      intro ss; induction ss with
      | nil => intro _; simp [listBitEnc]
      | cons us rest ih =>
        intro hlt
        have husL : (listBitEnc natEnc us).length ≤ us.length * (2 * W + 2) :=
          br_listBitEnc_nat_le us W (fun u hu => le_trans (natEnc_length_mono (le_of_lt (hlt us (List.mem_cons_self ..) u hu))) hW1W)
        have hrec := ih (fun v hv => hlt v (List.mem_cons_of_mem us hv))
        rw [br_listBitEnc_cons_len, List.length_cons, List.flatten_cons, List.length_append]
        have hr : (rest.length + 1 + (us.length + rest.flatten.length)) * (4 * W + 4) =
            (1 + us.length) * (4 * W + 4) + (rest.length + rest.flatten.length) * (4 * W + 4) := by ring
        have h1 : 2 * (us.length * (2 * W + 2)) + 2 ≤ (1 + us.length) * (4 * W + 4) := by
          have : 2 * (us.length * (2 * W + 2)) = us.length * (4 * W + 4) := by ring
          have : (1 + us.length) * (4 * W + 4) = (4 * W + 4) + us.length * (4 * W + 4) := by ring
          omega
        clear * - husL hrec hr h1; omega
    have h1 := hgen subs hSubLt
    have h2 : (subs.length + subs.flatten.length) * (4 * W + 4) ≤ 10 * K := by
      have ha : 4 * W + 4 ≤ 10 * W := by omega
      calc _ ≤ tot * (10 * W) := Nat.mul_le_mul (by dsimp only [tot]; omega) ha
        _ = 10 * K := by dsimp only [K]; ring
    exact le_trans h1 h2
  have hInL : (pairBitEnc natEnc (listBitEnc (listBitEnc natEnc)) p).length ≤ 14 * K := by
    rw [pairBitEnc_length]; dsimp only [p]; clear * - hW1W hSubsL hW_K h1_K; omega
  -- Bound `listScanMap shiftSubStepFn`
  have hScanMeta : ∀ (ss : List (List ℕ)) (off0 : ℕ),
      off0 + ss.length * W₁ ≤ subs.length * W₁ →
      (∀ us ∈ ss, ∀ u ∈ us, u < W₁) →
      (listBitEnc (listBitEnc natEnc) (listScanMap shiftSubStepFn (W₁, off0) ss)).length ≤
        (ss.length + ss.flatten.length) * (4 * W + 4) ∧
      listScanTime shiftSubStepFn
        (fun q => 2 * tmShiftSubStep.timeOf q + 6 * (nat2Enc q.1).length + 8 * (listBitEnc natEnc q.2).length +
          18 * (nat2Enc (shiftSubStepFn q).1).length + 6 * (listBitEnc natEnc (shiftSubStepFn q).2).length + 52)
        (W₁, off0) ss ≤ (ss.length + ss.flatten.length) * (3 * 10 ^ 6 * W) ∧
      listScanSpace shiftSubStepFn
        (fun q => tmShiftSubStep.spaceOf q + 4 * (nat2Enc q.1).length + 2 * (listBitEnc natEnc q.2).length +
          4 * (nat2Enc (shiftSubStepFn q).1).length + 2 * (listBitEnc natEnc (shiftSubStepFn q).2).length + 12)
        (W₁, off0) ss ≤ 2 * 10 ^ 5 * ((ss.flatten.length + 1) * W) := by
    intro ss; induction ss with
    | nil => intro off0 _ _; simp [listScanMap, CompressedConvolution.listScanTime, CompressedConvolution.listScanSpace, listBitEnc]
    | cons us rest ih =>
      intro off0 hbd hlt
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hbd
      have hoffW : (natEnc off0).length ≤ W := le_trans (natEnc_length_mono (by omega : off0 ≤ subs.length * W₁)) hW2W
      have hoffNW : (natEnc (off0 + W₁)).length ≤ W := le_trans (natEnc_length_mono (by omega : off0 + W₁ ≤ subs.length * W₁)) hW2W
      have hus_bd : ∀ u ∈ us, (natEnc u).length ≤ W ∧ (natEnc (off0 + u)).length ≤ W := fun u hu =>
        have hlt_u : u < W₁ := hlt us (List.mem_cons_self ..) u hu
        ⟨le_trans (natEnc_length_mono (le_of_lt hlt_u)) hW1W,
         le_trans (natEnc_length_mono (by omega : off0 + u ≤ subs.length * W₁)) hW2W⟩
      have hst := tmShiftSubStep_bounds W₁ off0 W us hW hW1W hoffW hoffNW hus_bd
      have hrec := ih (off0 + W₁) (by omega) (fun v hv => hlt v (List.mem_cons_of_mem us hv))
      have hUsL : (listBitEnc natEnc us).length ≤ (us.length + 1) * (2 * W + 2) :=
        le_trans (br_listBitEnc_nat_le us W (fun u hu => (hus_bd u hu).1)) (Nat.mul_le_mul_right _ (Nat.le_succ _))
      have hUsL4 : (listBitEnc natEnc us).length ≤ 4 * ((us.length + 1) * W) := by
        calc _ ≤ (us.length + 1) * (4 * W) := le_trans hUsL (Nat.mul_le_mul_left _ (by omega))
          _ = 4 * ((us.length + 1) * W) := by ring
      have hShL4 : (listBitEnc natEnc (us.map (off0 + ·))).length ≤ 4 * ((us.length + 1) * W) := by
        have h1 := br_listBitEnc_nat_le (us.map (off0 + ·)) W (fun y hy => by
          rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩; exact (hus_bd u hu).2)
        rw [List.length_map] at h1
        calc _ ≤ (us.length + 1) * (4 * W) := le_trans h1 (Nat.mul_le_mul (Nat.le_succ _) (by omega))
          _ = 4 * ((us.length + 1) * W) := by ring
      have hSt1L : (nat2Enc (W₁, off0)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
      have hSt2L : (nat2Enc (W₁, off0 + W₁)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
      have hW_uW : W ≤ (us.length + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
      have h1_uW : 1 ≤ (us.length + 1) * W := le_trans hW hW_uW
      simp only [listScanMap, shiftSubStepFn, CompressedConvolution.listScanTime, CompressedConvolution.listScanSpace, List.length_cons,
        List.flatten_cons, List.length_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [br_listBitEnc_cons_len]
        have hr : (rest.length + 1 + (us.length + rest.flatten.length)) * (4 * W + 4) =
            (1 + us.length) * (4 * W + 4) + (rest.length + rest.flatten.length) * (4 * W + 4) := by ring
        have hShL_ex : (listBitEnc natEnc (us.map (off0 + ·))).length ≤ us.length * (2 * W + 2) := by
          have h1 := br_listBitEnc_nat_le (us.map (off0 + ·)) W (fun y hy => by
            rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩; exact (hus_bd u hu).2)
          simpa using h1
        have h1 : 2 * (us.length * (2 * W + 2)) + 2 ≤ (1 + us.length) * (4 * W + 4) := by
          have : 2 * (us.length * (2 * W + 2)) = us.length * (4 * W + 4) := by ring
          have : (1 + us.length) * (4 * W + 4) = (4 * W + 4) + us.length * (4 * W + 4) := by ring
          omega
        clear * - hShL_ex hrec hr h1; omega
      · have hr : (rest.length + 1 + (us.length + rest.flatten.length)) * (3 * 10 ^ 6 * W) =
            3 * 10 ^ 6 * ((us.length + 1) * W) + (rest.length + rest.flatten.length) * (3 * 10 ^ 6 * W) := by ring
        rw [hr]
        have hstep_t : 2 * tmShiftSubStep.timeOf ((W₁, off0), us) + 6 * (nat2Enc (W₁, off0)).length +
            8 * (listBitEnc natEnc us).length + 18 * (nat2Enc (W₁, off0 + W₁)).length +
            6 * (listBitEnc natEnc (us.map (off0 + ·))).length + 52 ≤ 3 * 10 ^ 6 * ((us.length + 1) * W) := by
          have hst1 := hst.1; clear * - hst1 hSt1L hSt2L hUsL4 hShL4 hW_uW h1_uW; omega
        exact Nat.add_le_add hstep_t hrec.2.1
      · have h1 : (us.length + 1) * W ≤ (us.length + rest.flatten.length + 1) * W :=
          Nat.mul_le_mul_right W (by omega)
        have h2 : (rest.flatten.length + 1) * W ≤ (us.length + rest.flatten.length + 1) * W :=
          Nat.mul_le_mul_right W (by omega)
        have hst2 : tmShiftSubStep.spaceOf ((W₁, off0), us) ≤ 10 ^ 5 * ((us.length + rest.flatten.length + 1) * W) :=
          le_trans hst.2 (Nat.mul_le_mul_left _ h1)
        exact max_le
          (by clear * - hst2 hSt1L hSt2L hUsL4 hShL4 hW_uW h1_uW h1; omega)
          (le_trans hrec.2.2 (Nat.mul_le_mul_left _ h2))
  have hSM := hScanMeta subs 0 (by omega) hSubLt
  let shifted := listScanMap shiftSubStepFn (W₁, 0) subs
  have hShiftedL : (listBitEnc (listBitEnc natEnc) shifted).length ≤ 10 * K := by
    have h2 : (subs.length + subs.flatten.length) * (4 * W + 4) ≤ 10 * K := by
      calc _ ≤ tot * (10 * W) := Nat.mul_le_mul (by dsimp only [tot]; omega) (by omega)
        _ = 10 * K := by dsimp only [K]; ring
    exact le_trans hSM.1 h2
  have hOutL : (listBitEnc natEnc shifted.flatten).length ≤ 10 * K :=
    le_trans (listBitEnc_flatten_le natEnc shifted) hShiftedL
  have h0L : (natEnc 0).length ≤ 1 := by rw [natEnc_length_zero]; exact Nat.zero_le 1
  have ⟨hW1_t, hW1_s⟩ := br_fst_ts natEnc (listBitEnc (listBitEnc natEnc)) p hW1W hSubsL
  have ⟨hSb_t, hSb_s⟩ := br_snd_ts natEnc (listBitEnc (listBitEnc natEnc)) p hW1W hSubsL
  have ⟨hC0_t, hC0_s⟩ := br_const_ts (pairBitEnc natEnc (listBitEnc (listBitEnc natEnc))) natEnc 0 p hInL h0L
  have ⟨hSt0_t, hSt0_s, hSt0_o⟩ := br_pair_ts _ _ p hW1_t hW1_s hC0_t hC0_s hInL hW1W h0L
  have ⟨hScIn_t, hScIn_s, hScIn_o⟩ := br_pair_ts _ _ p hSt0_t hSt0_s hSb_t hSb_s hInL hSt0_o hSubsL
  have hSt0L : (nat2Enc (W₁, 0)).length ≤ 4 * W := by rw [pairBitEnc_length]; simp only [natEnc_length_zero]; clear * - hW1W hW; omega
  have hSc_t : (CompressedConvolution.tmListScanMap nat2Enc (listBitEnc natEnc) (listBitEnc natEnc) shiftSubStepFn tmShiftSubStep).timeOf ((W₁, 0), subs) ≤
      4 * 10 ^ 6 * K := by
    have ht := CompressedConvolution.tmListScanMap_timeOf_le nat2Enc (listBitEnc natEnc) (listBitEnc natEnc) shiftSubStepFn tmShiftSubStep ((W₁, 0), subs)
    dsimp only at ht
    have hmul : (subs.length + subs.flatten.length) * (3 * 10 ^ 6 * W) ≤ 3 * 10 ^ 6 * K := by
      have : (subs.length + subs.flatten.length) * (3 * 10 ^ 6 * W) = 3 * 10 ^ 6 * ((subs.length + subs.flatten.length) * W) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W (by dsimp only [tot]; omega))
    dsimp only [shifted] at hShiftedL
    clear * - ht hSM hmul hSt0L hShiftedL hW_K h1_K; omega
  have hSc_s : (CompressedConvolution.tmListScanMap nat2Enc (listBitEnc natEnc) (listBitEnc natEnc) shiftSubStepFn tmShiftSubStep).spaceOf ((W₁, 0), subs) ≤
      10 ^ 6 * K := by
    have hs := CompressedConvolution.tmListScanMap_spaceOf_le nat2Enc (listBitEnc natEnc) (listBitEnc natEnc) shiftSubStepFn tmShiftSubStep ((W₁, 0), subs)
    dsimp only at hs
    have h1 : (subs.flatten.length + 1) * W ≤ K := Nat.mul_le_mul_right W (by dsimp only [tot]; omega)
    have hP : (pairBitEnc nat2Enc (listBitEnc (listBitEnc natEnc)) ((W₁, 0), subs)).length ≤ 20 * K := by
      rw [pairBitEnc_length]; dsimp only; clear * - hSt0L hSubsL hW_K h1_K; omega
    dsimp only [shifted] at hShiftedL
    clear * - hs hSM h1 hP hSt0L hShiftedL hW_K h1_K; omega
  have ⟨hMSc_t, hMSc_s⟩ := br_comp_ts _ _ p hScIn_t hScIn_s hSc_t hSc_s hInL hScIn_o hShiftedL
  have hfl := hCfl shifted trivial; dsimp only at hfl
  have hCfl_le : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hfl_t : (CompressedConvolution.tmListFlatten natEnc).timeOf shifted ≤ 11 * (C0 * K) := by
    have hr : C0 * (11 * K) = 11 * (C0 * K) := by ring
    exact le_trans hfl.1 (hr ▸ Nat.mul_le_mul hCfl_le (by clear * - hShiftedL h1_K; omega))
  have hfl_s : (CompressedConvolution.tmListFlatten natEnc).spaceOf shifted ≤ 11 * (C0 * K) := by
    have hr : C0 * (11 * K) = 11 * (C0 * K) := by ring
    exact le_trans hfl.2.1 (hr ▸ Nat.mul_le_mul hCfl_le (by clear * - hShiftedL h1_K; omega))
  have ⟨hAll_t, hAll_s⟩ := br_comp_ts _ (CompressedConvolution.tmListFlatten natEnc) p hMSc_t hMSc_s hfl_t hfl_s hInL hShiftedL hOutL
  have hm : 10 ^ 8 * C0 * K = 10 ^ 8 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · change (TM2Spec.comp _ (CompressedConvolution.tmListFlatten natEnc)).timeOf p ≤ 10 ^ 8 * C0 * K
    rw [hm]; clear * - hAll_t hW_K h1_K hK_C; omega
  · change (TM2Spec.comp _ (CompressedConvolution.tmListFlatten natEnc)).spaceOf p ≤ 10 ^ 8 * C0 * K
    rw [hm]; clear * - hAll_s hW_K h1_K hK_C; omega

attribute [irreducible] tmFlattenSubblockOffsets

/-! ### Local-Arithmetic Gap Encoding (`gapEncodeFromPrev`, `encodeLocalOffsets`, `tmEncodeLocalOffsets`) -/

/-- Incremental gap-encoded prime encoder taking a plain `ℕ` previous prime (`prev = 0` initially, since
every prime is `≥ 2` and `p - 0 = p`). -/
def gapEncodeFromPrev (prev : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (prev, [])
  | p :: ps => (ps.getLastD p, (p - prev) :: gapEncodeAux p ps)

lemma gapEncodeFromPrev_nil (prev : ℕ) : gapEncodeFromPrev prev [] = (prev, []) := rfl

lemma gapEncodeFromPrev_primesUpTo (N : ℕ) :
    (gapEncodeFromPrev 0 (primesUpTo N)).2 = primeGapsUpTo N := by
  unfold primeGapsUpTo gapEncodeFromPrev
  cases primesUpTo N <;> simp

private lemma gapEncodeAux_append_local (prev : ℕ) (xs ys : List ℕ) :
    gapEncodeAux prev (xs ++ ys) = gapEncodeAux prev xs ++ gapEncodeAux (xs.getLastD prev) ys := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, gapEncodeAux, List.getLastD_cons, ih x]

private lemma getLastD_append_local (d : ℕ) (xs ys : List ℕ) :
    (xs ++ ys).getLastD d = ys.getLastD (xs.getLastD d) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, List.getLastD_cons, ih x]

/-- Exact concatenation homomorphism for `gapEncodeFromPrev` (unconditional on all `prev : ℕ`!). -/
theorem gapEncodeFromPrev_append (prev : ℕ) (ps₁ ps₂ : List ℕ) :
    gapEncodeFromPrev prev (ps₁ ++ ps₂) =
      let r₁ := gapEncodeFromPrev prev ps₁
      let r₂ := gapEncodeFromPrev r₁.1 ps₂
      (r₂.1, r₁.2 ++ r₂.2) := by
  cases ps₁ with
  | nil => simp [gapEncodeFromPrev]
  | cons p ps =>
    cases ps₂ with
    | nil => simp [gapEncodeFromPrev]
    | cons q qs =>
      simp only [List.cons_append, gapEncodeFromPrev, gapEncodeAux_append_local,
        getLastD_append_local, List.getLastD_cons, gapEncodeAux]

private lemma gapEncodeAux_map_add (base prev : ℕ) (rs : List ℕ) :
    gapEncodeAux (base + prev) (rs.map (base + ·)) = gapEncodeAux prev rs := by
  induction rs generalizing prev with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, gapEncodeAux, Nat.add_sub_add_left, ih r]

private lemma getLastD_map_add (base d : ℕ) (rs : List ℕ) :
    (rs.map (base + ·)).getLastD (base + d) = base + rs.getLastD d := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, List.getLastD_cons, ih r]

private def localGapStepFn (q : ℕ × ℕ) : List ℕ × ℕ := ([q.2 - q.1], q.2)

private lemma listScanRev_localGapStepFn :
    ∀ (rs : List ℕ) (prev : ℕ),
      (listScanRev localGapStepFn prev rs).1 = rs.getLastD prev ∧
      (listScanRev localGapStepFn prev rs).2.reverse = gapEncodeAux prev rs
  | [], prev => by simp [listScanRev, gapEncodeAux]
  | r :: rest, prev => by
    have ih := listScanRev_localGapStepFn rest r
    simp only [listScanRev, localGapStepFn, List.getLastD_cons, gapEncodeAux,
      List.reverse_append, List.reverse_singleton, List.singleton_append, ih.1, ih.2, and_self]

/-- Local-arithmetic gap encoder: given `((base, prev), offs)` where `offs` are local `W₂`-offsets,
computes `gapEncodeFromPrev prev (offs.map (base + ·))` using ONLY `O(1)` `W`-bit operations and
`O((|offs| + 1) |W₂|)` local-offset operations! -/
def encodeLocalOffsets (p : (ℕ × ℕ) × List ℕ) : ℕ × List ℕ :=
  let base := p.1.1; let prev := p.1.2; let offs := p.2
  if offs.isEmpty then (prev, [])
  else
    let r0 := offs.headD 0
    let rs := offs.tail
    let p0 := base + r0
    let g0 := p0 - prev
    let scan := listScanRev localGapStepFn r0 rs
    (base + scan.1, g0 :: scan.2.reverse)

/-- Exact identity: `encodeLocalOffsets ((base, prev), offs) = gapEncodeFromPrev prev (offs.map (base + ·))`. -/
theorem encodeLocalOffsets_eq (base prev : ℕ) (offs : List ℕ) :
    encodeLocalOffsets ((base, prev), offs) = gapEncodeFromPrev prev (offs.map (base + ·)) := by
  cases offs with
  | nil => simp [encodeLocalOffsets, gapEncodeFromPrev]
  | cons r0 rs =>
    simp only [encodeLocalOffsets, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, List.map_cons, gapEncodeFromPrev]
    have hs := listScanRev_localGapStepFn rs r0
    rw [hs.1, hs.2, gapEncodeAux_map_add, getLastD_map_add]

private noncomputable def tmLocalGapStep :
    TM2Spec nat2Enc (pairBitEnc (listBitEnc natEnc) natEnc) localGapStepFn :=
  let mPrev := TM2Spec.fst natEnc natEnc
  let mCur := TM2Spec.snd natEnc natEnc
  let mDiff := TM2Spec.comp (TM2Spec.pair mCur mPrev) tmNatSub
  let mSing := TM2Spec.comp (TM2Spec.pair mDiff (TM2Spec.const nat2Enc (listBitEnc natEnc) [])) (tmListCons natEnc)
  tmSpecCongr (TM2Spec.pair mSing mCur) (fun _ => rfl)

private lemma tmLocalGapStep_bounds (prev cur Wloc : ℕ)
    (hW : 1 ≤ Wloc) (hp : (natEnc prev).length ≤ Wloc) (hc : (natEnc cur).length ≤ Wloc) :
    tmLocalGapStep.timeOf (prev, cur) ≤ 10 ^ 4 * Wloc ∧
    tmLocalGapStep.spaceOf (prev, cur) ≤ 2000 * Wloc := by
  have hInL : (nat2Enc (prev, cur)).length ≤ 5 * Wloc := by rw [pairBitEnc_length]; dsimp only; omega
  have hDiffL : (natEnc (cur - prev)).length ≤ Wloc := le_trans (natEnc_length_sub_le cur prev) hc
  have hSingL : (listBitEnc natEnc [cur - prev]).length ≤ 4 * Wloc := by
    rw [br_listBitEnc_cons_len]; simp only [listBitEnc, List.length_nil]; clear * - hDiffL hW; omega
  have ⟨hP_t, hP_s⟩ := br_fst_ts natEnc natEnc (prev, cur) hp hc
  have ⟨hC_t, hC_s⟩ := br_snd_ts natEnc natEnc (prev, cur) hp hc
  have ⟨hSp_t, hSp_s, hSp_o⟩ := br_pair_ts _ _ (prev, cur) hC_t hC_s hP_t hP_s hInL hc hp
  have hsub_t : tmNatSub.timeOf (cur, prev) ≤ 60 * Wloc := le_trans (tmNatSub_timeOf_le _) (by dsimp only; clear * - hc hp hW; omega)
  have hsub_s : tmNatSub.spaceOf (cur, prev) ≤ 30 * Wloc := le_trans (tmNatSub_spaceOf_le _) (by dsimp only; clear * - hc hp hW; omega)
  have ⟨hD_t, hD_s⟩ := br_comp_ts _ tmNatSub (prev, cur) hSp_t hSp_s hsub_t hsub_s hInL hSp_o hDiffL
  have hNil0 : (listBitEnc natEnc ([] : List ℕ)).length ≤ 0 := le_rfl
  have ⟨hCN_t, hCN_s⟩ := br_const_ts nat2Enc (listBitEnc natEnc) [] (prev, cur) hInL hNil0
  have ⟨hCp_t, hCp_s, hCp_o⟩ := br_pair_ts _ _ (prev, cur) hD_t hD_s hCN_t hCN_s hInL hDiffL hNil0
  have hcons_t : (tmListCons natEnc).timeOf (cur - prev, []) ≤ 40 * Wloc := by
    have h := tmListCons_timeOf_le natEnc (cur - prev, []); simp only [listBitEnc, List.length_nil] at h; clear * - h hDiffL hW; omega
  have hcons_s : (tmListCons natEnc).spaceOf (cur - prev, []) ≤ 20 * Wloc := by
    have h := tmListCons_spaceOf_le natEnc (cur - prev, []); simp only [listBitEnc, List.length_nil] at h; clear * - h hDiffL hW; omega
  have ⟨hSg_t, hSg_s⟩ := br_comp_ts _ (tmListCons natEnc) (prev, cur) hCp_t hCp_s hcons_t hcons_s hInL hCp_o hSingL
  have ⟨hAll_t, hAll_s, _⟩ := br_pair_ts _ _ (prev, cur) hSg_t hSg_s hC_t hC_s hInL hSingL hc
  refine ⟨?_, ?_⟩
  · change (TM2Spec.pair _ _).timeOf (prev, cur) ≤ _; clear * - hAll_t hW; omega
  · change (TM2Spec.pair _ _).spaceOf (prev, cur) ≤ _; clear * - hAll_s hW; omega

attribute [irreducible] tmLocalGapStep

private lemma br_getLastD_mem_cons {α : Type} (x : α) (xs : List α) : xs.getLastD x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y rest ih =>
    simp only [List.getLastD_cons]
    exact List.mem_cons_of_mem x (ih y)

private noncomputable def encLocNilBr :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc)) (pairBitEnc natEnc (listBitEnc natEnc))
      (fun p => (p.1.2, [])) :=
  let ea := pairBitEnc nat2Enc (listBitEnc natEnc)
  let mPrev := TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc natEnc)) (TM2Spec.snd natEnc natEnc)
  TM2Spec.pair mPrev (TM2Spec.const ea (listBitEnc natEnc) [])

private noncomputable def encLocConsBr :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc)) (pairBitEnc natEnc (listBitEnc natEnc))
      (fun p =>
        let r0 := p.2.headD 0
        let rs := p.2.tail
        let scan := listScanRev localGapStepFn r0 rs
        (p.1.1 + scan.1, (p.1.1 + r0 - p.1.2) :: scan.2.reverse)) :=
  let mBP := TM2Spec.fst nat2Enc (listBitEnc natEnc)
  let mBase := TM2Spec.comp mBP (TM2Spec.fst natEnc natEnc)
  let mPrev := TM2Spec.comp mBP (TM2Spec.snd natEnc natEnc)
  let mOffs := TM2Spec.snd nat2Enc (listBitEnc natEnc)
  let mR0 := TM2Spec.comp mOffs (tmListHeadD natEnc 0 rfl)
  let mRs := TM2Spec.comp mOffs (tmListTail natEnc 0 rfl)
  let mP0 := TM2Spec.comp (TM2Spec.pair mBase mR0) tmNatAdd
  let mG0 := TM2Spec.comp (TM2Spec.pair mP0 mPrev) tmNatSub
  let mScan := TM2Spec.comp (TM2Spec.pair mR0 mRs) (tmListScanStream tmLocalGapStep)
  let mLastR := TM2Spec.comp mScan (TM2Spec.fst natEnc (listBitEnc natEnc))
  let mRevG := TM2Spec.comp mScan (TM2Spec.snd natEnc (listBitEnc natEnc))
  let mTailG := TM2Spec.comp mRevG (tmListReverse natEnc)
  let mLastP := TM2Spec.comp (TM2Spec.pair mBase mLastR) tmNatAdd
  let mGaps := TM2Spec.comp (TM2Spec.pair mG0 mTailG) (tmListCons natEnc)
  tmSpecCongr (TM2Spec.pair mLastP mGaps) (fun _ => rfl)

private lemma encLocNilBr_bounds (base prev W Wloc : ℕ)
    (hWloc : 1 ≤ Wloc) (hWW : Wloc ≤ W)
    (hBaseW : (natEnc base).length ≤ W) (hPrevW : (natEnc prev).length ≤ W) :
    encLocNilBr.timeOf ((base, prev), []) ≤ 10 ^ 4 * (W + Wloc) ∧
    encLocNilBr.spaceOf ((base, prev), []) ≤ 5000 * (W + Wloc) := by
  let p : (ℕ × ℕ) × List ℕ := ((base, prev), [])
  let K := W + Wloc
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have h1_K : 1 ≤ K := by dsimp only [K]; omega
  have hBPL : (nat2Enc (base, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hNil0 : (listBitEnc natEnc ([] : List ℕ)).length ≤ 0 := le_rfl
  have hInL : (pairBitEnc nat2Enc (listBitEnc natEnc) p).length ≤ 16 * K := by
    rw [pairBitEnc_length]; dsimp only [p]; simp only [listBitEnc, List.length_nil]; clear * - hBPL hW_K h1_K; omega
  have ⟨hBP_t, hBP_s⟩ := br_fst_ts nat2Enc (listBitEnc natEnc) p hBPL hNil0
  have ⟨hPr_t0, hPr_s0⟩ := br_comp_ts _ (TM2Spec.snd natEnc natEnc) p hBP_t hBP_s
    (br_snd_ts natEnc natEnc (base, prev) hBaseW hPrevW).1 (br_snd_ts natEnc natEnc (base, prev) hBaseW hPrevW).2 hInL hBPL hPrevW
  have hPr_t := le_trans hPr_t0 (by clear * - hW_K h1_K; omega : _ ≤ 600 * K)
  have hPr_s := le_trans hPr_s0 (by clear * - hW_K h1_K; omega : _ ≤ 300 * K)
  have ⟨hCN_t, hCN_s⟩ := br_const_ts (pairBitEnc nat2Enc (listBitEnc natEnc)) (listBitEnc natEnc) [] p hInL hNil0
  have ⟨hNil_t, hNil_s, _⟩ := br_pair_ts _ _ p hPr_t hPr_s hCN_t hCN_s hInL hPrevW hNil0
  refine ⟨?_, ?_⟩
  · unfold encLocNilBr; dsimp only; exact le_trans hNil_t (by clear * - hW_K h1_K; omega)
  · unfold encLocNilBr; dsimp only; exact le_trans hNil_s (by clear * - hW_K h1_K; omega)

private lemma encLocConsBr_bounds :
    ∃ C : ℕ, ∀ (base prev W Wloc r0 : ℕ) (rs : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc base).length ≤ W → (natEnc prev).length ≤ W →
      (∀ r ∈ r0 :: rs, (natEnc r).length ≤ Wloc ∧ (natEnc (base + r)).length ≤ W) →
      encLocConsBr.timeOf ((base, prev), r0 :: rs) ≤ C * (W + ((r0 :: rs).length + 1) * Wloc) ∧
      encLocConsBr.spaceOf ((base, prev), r0 :: rs) ≤ C * (W + ((r0 :: rs).length + 1) * Wloc) := by
  obtain ⟨Chd, hChd⟩ := isLin_tmListHeadD natEnc 0 rfl
  obtain ⟨Ctl, hCtl⟩ := isLin_tmListTail natEnc 0 rfl
  obtain ⟨Crev, hCrev⟩ := hasTSO_tmListReverse natEnc
  let C0 := Chd + Ctl + Crev + 1
  refine ⟨3 * 10 ^ 9 * C0, fun base prev W Wloc r0 rs hWloc hWW hBaseW hPrevW hOffs => ?_⟩
  let offs := r0 :: rs
  let p : (ℕ × ℕ) × List ℕ := ((base, prev), offs)
  let K := W + (offs.length + 1) * Wloc
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have hWloc_K : Wloc ≤ K := le_trans hWW hW_K
  have h1_K : 1 ≤ K := le_trans hWloc hWloc_K
  have hOW_K : (offs.length + 1) * Wloc ≤ K := by dsimp only [K]; omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hBPL : (nat2Enc (base, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hOffsL : (listBitEnc natEnc offs).length ≤ 4 * ((offs.length + 1) * Wloc) := by
    have h1 := br_listBitEnc_nat_le offs Wloc (fun r hr => (hOffs r hr).1)
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * ((offs.length + 1) * Wloc) := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
    exact le_trans h1 h2
  have hInL : (pairBitEnc nat2Enc (listBitEnc natEnc) p).length ≤ 16 * K := by
    rw [pairBitEnc_length]; dsimp only [p]; clear * - hBPL hOffsL hW_K hOW_K h1_K; omega
  have ⟨hBP_t, hBP_s⟩ := br_fst_ts nat2Enc (listBitEnc natEnc) p hBPL hOffsL
  have ⟨hOf_t, hOf_s⟩ := br_snd_ts nat2Enc (listBitEnc natEnc) p hBPL hOffsL
  have ⟨hBa_t0, hBa_s0⟩ := br_comp_ts _ (TM2Spec.fst natEnc natEnc) p hBP_t hBP_s (br_fst_ts natEnc natEnc (base, prev) hBaseW hPrevW).1 (br_fst_ts natEnc natEnc (base, prev) hBaseW hPrevW).2 hInL hBPL hBaseW
  have ⟨hPr_t0, hPr_s0⟩ := br_comp_ts _ (TM2Spec.snd natEnc natEnc) p hBP_t hBP_s (br_snd_ts natEnc natEnc (base, prev) hBaseW hPrevW).1 (br_snd_ts natEnc natEnc (base, prev) hBaseW hPrevW).2 hInL hBPL hPrevW
  have hBa_t := le_trans hBa_t0 (by clear * - hW_K hOW_K h1_K; omega : _ ≤ 600 * K)
  have hBa_s := le_trans hBa_s0 (by clear * - hW_K hOW_K h1_K; omega : _ ≤ 300 * K)
  have hPr_t := le_trans hPr_t0 (by clear * - hW_K hOW_K h1_K; omega : _ ≤ 600 * K)
  have hPr_s := le_trans hPr_s0 (by clear * - hW_K hOW_K h1_K; omega : _ ≤ 300 * K)
  have hr0_info := hOffs r0 (List.mem_cons_self ..)
  have hrs_info : ∀ r ∈ rs, (natEnc r).length ≤ Wloc ∧ (natEnc (base + r)).length ≤ W :=
    fun r hr => hOffs r (List.mem_cons_of_mem r0 hr)
  have hhd := hChd (r0 :: rs); dsimp only at hhd
  have htl := hCtl (r0 :: rs); dsimp only at htl
  have hChd_le : Chd ≤ C0 := by dsimp only [C0]; omega
  have hCtl_le : Ctl ≤ C0 := by dsimp only [C0]; omega
  have hCrev_le : Crev ≤ C0 := by dsimp only [C0]; omega
  have hOffsL_cons : (listBitEnc natEnc (r0 :: rs)).length ≤ 4 * K := by
    dsimp only [offs] at hOffsL hOW_K; omega
  have hhd_t : (tmListHeadD natEnc 0 rfl).timeOf (r0 :: rs) ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hhd.1 (hr ▸ Nat.mul_le_mul hChd_le (by clear * - hOffsL_cons h1_K; omega))
  have hhd_s : (tmListHeadD natEnc 0 rfl).spaceOf (r0 :: rs) ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hhd.2.1 (hr ▸ Nat.mul_le_mul hChd_le (by clear * - hOffsL_cons h1_K; omega))
  have htl_t : (tmListTail natEnc 0 rfl).timeOf (r0 :: rs) ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans htl.1 (hr ▸ Nat.mul_le_mul hCtl_le (by clear * - hOffsL_cons h1_K; omega))
  have htl_s : (tmListTail natEnc 0 rfl).spaceOf (r0 :: rs) ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans htl.2.1 (hr ▸ Nat.mul_le_mul hCtl_le (by clear * - hOffsL_cons h1_K; omega))
  have hRsL : (listBitEnc natEnc rs).length ≤ 4 * ((rs.length + 1) * Wloc) := by
    have h1 := br_listBitEnc_nat_le rs Wloc (fun r hr => (hrs_info r hr).1)
    have h2 : rs.length * (2 * Wloc + 2) ≤ 4 * ((rs.length + 1) * Wloc) := by
      calc _ ≤ (rs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((rs.length + 1) * Wloc) := by ring
    exact le_trans h1 h2
  have hRsL_K : (listBitEnc natEnc rs).length ≤ 4 * K := by
    have h1 : (rs.length + 1) * Wloc ≤ K := le_trans (Nat.mul_le_mul_right Wloc (by dsimp only [offs]; simp)) hOW_K
    omega
  have ⟨hR0_t0, hR0_s0⟩ := br_comp_ts _ (tmListHeadD natEnc 0 rfl) p hOf_t hOf_s hhd_t hhd_s hInL hOffsL hr0_info.1
  have ⟨hRs_t0, hRs_s0⟩ := br_comp_ts _ (tmListTail natEnc 0 rfl) p hOf_t hOf_s htl_t htl_s hInL hOffsL hRsL_K
  have hR0_t := le_trans hR0_t0 (by clear * - hW_K hOW_K hWloc_K h1_K hK_C; omega : _ ≤ 1000 * (C0 * K))
  have hR0_s := le_trans hR0_s0 (by clear * - hW_K hOW_K hWloc_K h1_K hK_C; omega : _ ≤ 500 * (C0 * K))
  have hRs_t := le_trans hRs_t0 (by clear * - hW_K hOW_K h1_K hK_C; omega : _ ≤ 1000 * (C0 * K))
  have hRs_s := le_trans hRs_s0 (by clear * - hW_K hOW_K h1_K hK_C; omega : _ ≤ 500 * (C0 * K))
  have hP0W : (natEnc (base + r0)).length ≤ W := hr0_info.2
  have hG0W : (natEnc (base + r0 - prev)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hP0W
  have ⟨hP0p_t, hP0p_s, hP0p_o⟩ := br_pair_ts _ _ p hBa_t hBa_s hR0_t hR0_s hInL hBaseW hr0_info.1
  have hadd0_t : tmNatAdd.timeOf (base, r0) ≤ 60 * W := le_trans (tmNatAdd_timeOf_le _) (by dsimp only; clear * - hBaseW hr0_info hWW hWloc; omega)
  have hadd0_s : tmNatAdd.spaceOf (base, r0) ≤ 30 * W := le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; clear * - hBaseW hr0_info hWW hWloc; omega)
  have ⟨hP0_t0, hP0_s0⟩ := br_comp_ts _ tmNatAdd p hP0p_t hP0p_s hadd0_t hadd0_s hInL hP0p_o hP0W
  have hP0_t := le_trans hP0_t0 (by clear * - hW_K hWloc_K h1_K hK_C; omega : _ ≤ 10 ^ 4 * (C0 * K))
  have hP0_s := le_trans hP0_s0 (by clear * - hW_K hWloc_K h1_K hK_C; omega : _ ≤ 5000 * (C0 * K))
  have ⟨hG0p_t, hG0p_s, hG0p_o⟩ := br_pair_ts _ _ p hP0_t hP0_s hPr_t hPr_s hInL hP0W hPrevW
  have hsub0_t : tmNatSub.timeOf (base + r0, prev) ≤ 60 * W := le_trans (tmNatSub_timeOf_le _) (by dsimp only; clear * - hP0W hPrevW hWW hWloc; omega)
  have hsub0_s : tmNatSub.spaceOf (base + r0, prev) ≤ 30 * W := le_trans (tmNatSub_spaceOf_le _) (by dsimp only; clear * - hP0W hPrevW hWW hWloc; omega)
  have ⟨hG0_t0, hG0_s0⟩ := br_comp_ts _ tmNatSub p hG0p_t hG0p_s hsub0_t hsub0_s hInL hG0p_o hG0W
  have hG0_t := le_trans hG0_t0 (by clear * - hW_K h1_K hK_C; omega : _ ≤ 10 ^ 5 * (C0 * K))
  have hG0_s := le_trans hG0_s0 (by clear * - hW_K h1_K hK_C; omega : _ ≤ 5 * 10 ^ 4 * (C0 * K))
  have hScanMeta : ∀ (ys : List ℕ) (pr : ℕ),
      (natEnc pr).length ≤ Wloc → (∀ y ∈ ys, (natEnc y).length ≤ Wloc) →
      (listBitEnc natEnc (listScanRev localGapStepFn pr ys).2).length ≤ 4 * ((ys.length + 1) * Wloc) ∧
      PrimeCounting.listScanTime natEnc natEnc natEnc localGapStepFn tmLocalGapStep.timeOf pr ys ≤
        ys.length * (3 * 10 ^ 4 * Wloc) ∧
      PrimeCounting.listScanSpace natEnc natEnc natEnc localGapStepFn tmLocalGapStep.spaceOf pr ys ≤
        4000 * Wloc := by
    intro ys; induction ys with
    | nil =>
      intro pr hpr _
      simp only [listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, listBitEnc, List.length_nil]
      exact ⟨Nat.zero_le _, Nat.zero_le _, by clear * - hpr hWloc; omega⟩
    | cons y rest ih =>
      intro pr hpr hyall
      have hy := hyall y (List.mem_cons_self ..)
      have hrec := ih y hy (fun z hz => hyall z (List.mem_cons_of_mem y hz))
      have hst := tmLocalGapStep_bounds pr y Wloc hWloc hpr hy
      simp only [listScanRev, localGapStepFn, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_cons]
      have hEL : (listBitEnc natEnc [y - pr]).length ≤ 4 * Wloc := by
        rw [br_listBitEnc_cons_len]; simp only [listBitEnc, List.length_nil]
        have := natEnc_length_sub_le y pr; clear * - this hy hWloc; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [listBitEnc_append, List.length_append]
        have hr : 4 * ((rest.length + 1 + 1) * Wloc) = 4 * ((rest.length + 1) * Wloc) + 4 * Wloc := by ring
        rw [hr]; exact Nat.add_le_add hrec.1 hEL
      · have hr : (rest.length + 1) * (3 * 10 ^ 4 * Wloc) = 3 * 10 ^ 4 * Wloc + rest.length * (3 * 10 ^ 4 * Wloc) := by ring
        rw [hr]; clear * - hst hrec hpr hy hEL hWloc; omega
      · exact max_le (max_le (by clear * - hst hWloc; omega) (by clear * - hpr hy hEL hWloc; omega)) hrec.2.2
  have hSM := hScanMeta rs r0 hr0_info.1 (fun r hr => (hrs_info r hr).1)
  let scan := listScanRev localGapStepFn r0 rs
  have hLastR_mem : scan.1 ∈ r0 :: rs := by
    dsimp only [scan]; rw [(listScanRev_localGapStepFn rs r0).1]; exact br_getLastD_mem_cons r0 rs
  have hLR1 : (natEnc scan.1).length ≤ Wloc := (hOffs scan.1 hLastR_mem).1
  have hLR2 : (natEnc (base + scan.1)).length ≤ W := (hOffs scan.1 hLastR_mem).2
  have hScan2L : (listBitEnc natEnc scan.2).length ≤ 4 * K := by
    have h1 : (rs.length + 1) * Wloc ≤ K := le_trans (Nat.mul_le_mul_right Wloc (by dsimp only [offs]; simp)) hOW_K
    dsimp only [scan]; exact le_trans hSM.1 (Nat.mul_le_mul_left 4 h1)
  have hTailGL : (listBitEnc natEnc scan.2.reverse).length ≤ 4 * K := by
    rw [PrimeCounting.listBitEnc_reverse_length]; exact hScan2L
  have hScanOutL : (pairBitEnc natEnc (listBitEnc natEnc) scan).length ≤ 10 * K := by
    rw [pairBitEnc_length]; clear * - hLR1 hScan2L hWloc_K h1_K; omega
  have ⟨hScIn_t, hScIn_s, hScIn_o⟩ := br_pair_ts _ _ p hR0_t hR0_s hRs_t hRs_s hInL hr0_info.1 hRsL_K
  have hSc_t : (tmListScanStream tmLocalGapStep).timeOf (r0, rs) ≤ 10 ^ 6 * K := by
    have ht := tmListScanStream_timeOf_le tmLocalGapStep (r0, rs)
    dsimp only at ht
    have hmul : rs.length * (3 * 10 ^ 4 * Wloc) ≤ 3 * 10 ^ 4 * K := by
      have : rs.length * (3 * 10 ^ 4 * Wloc) = 3 * 10 ^ 4 * (rs.length * Wloc) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right Wloc (by dsimp only [offs]; simp only [List.length_cons]; omega)) hOW_K)
    have hLR1' : (natEnc (listScanRev localGapStepFn r0 rs).1).length ≤ Wloc := hLR1
    have hS2' : (listBitEnc natEnc (listScanRev localGapStepFn r0 rs).2).length ≤ 4 * K := hScan2L
    clear * - ht hSM hmul hr0_info hRsL_K hLR1' hS2' hWloc_K h1_K; omega
  have hSc_s : (tmListScanStream tmLocalGapStep).spaceOf (r0, rs) ≤ 10 ^ 5 * K := by
    have hs := tmListScanStream_spaceOf_le tmLocalGapStep (r0, rs)
    dsimp only at hs
    have hLR1' : (natEnc (listScanRev localGapStepFn r0 rs).1).length ≤ Wloc := hLR1
    have hS2' : (listBitEnc natEnc (listScanRev localGapStepFn r0 rs).2).length ≤ 4 * K := hScan2L
    clear * - hs hSM hr0_info hRsL_K hLR1' hS2' hWloc_K h1_K; omega
  have ⟨hMSc_t0, hMSc_s0⟩ := br_comp_ts _ _ p hScIn_t hScIn_s hSc_t hSc_s hInL hScIn_o hScanOutL
  have hMSc_t := le_trans hMSc_t0 (by clear * - hW_K hWloc_K h1_K hK_C; omega : _ ≤ 10 ^ 7 * (C0 * K))
  have hMSc_s := le_trans hMSc_s0 (by clear * - hW_K hWloc_K h1_K hK_C; omega : _ ≤ 2 * 10 ^ 6 * (C0 * K))
  have ⟨hLR_t0, hLR_s0⟩ := br_comp_ts _ (TM2Spec.fst natEnc (listBitEnc natEnc)) p hMSc_t hMSc_s (br_fst_ts natEnc (listBitEnc natEnc) scan hLR1 hScan2L).1 (br_fst_ts natEnc (listBitEnc natEnc) scan hLR1 hScan2L).2 hInL hScanOutL hLR1
  have ⟨hRG_t0, hRG_s0⟩ := br_comp_ts _ (TM2Spec.snd natEnc (listBitEnc natEnc)) p hMSc_t hMSc_s (br_snd_ts natEnc (listBitEnc natEnc) scan hLR1 hScan2L).1 (br_snd_ts natEnc (listBitEnc natEnc) scan hLR1 hScan2L).2 hInL hScanOutL hScan2L
  have hrev := hCrev scan.2 trivial; dsimp only at hrev
  have hrev_t : (tmListReverse natEnc).timeOf scan.2 ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hrev.1 (hr ▸ Nat.mul_le_mul hCrev_le (by clear * - hScan2L h1_K; omega))
  have hrev_s : (tmListReverse natEnc).spaceOf scan.2 ≤ 5 * (C0 * K) := by
    have hr : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hrev.2.1 (hr ▸ Nat.mul_le_mul hCrev_le (by clear * - hScan2L h1_K; omega))
  have ⟨hTG_t0, hTG_s0⟩ := br_comp_ts _ (tmListReverse natEnc) p hRG_t0 hRG_s0 hrev_t hrev_s hInL hScan2L hTailGL
  have hLR_t := le_trans hLR_t0 (by clear * - hW_K hWloc_K h1_K hK_C; omega : _ ≤ 10 ^ 8 * (C0 * K))
  have hLR_s := le_trans hLR_s0 (by clear * - hW_K hWloc_K h1_K hK_C; omega : _ ≤ 2 * 10 ^ 7 * (C0 * K))
  have hTG_t := le_trans hTG_t0 (by clear * - hW_K hWloc_K h1_K hK_C; omega : _ ≤ 10 ^ 8 * (C0 * K))
  have hTG_s := le_trans hTG_s0 (by clear * - hW_K hWloc_K h1_K hK_C; omega : _ ≤ 2 * 10 ^ 7 * (C0 * K))
  have ⟨hLPp_t, hLPp_s, hLPp_o⟩ := br_pair_ts _ _ p hBa_t hBa_s hLR_t hLR_s hInL hBaseW hLR1
  have haddL_t : tmNatAdd.timeOf (base, scan.1) ≤ 60 * W :=
    le_trans (tmNatAdd_timeOf_le (base, scan.1)) (by dsimp only; clear * - hBaseW hLR1 hWW hWloc; omega)
  have haddL_s : tmNatAdd.spaceOf (base, scan.1) ≤ 30 * W :=
    le_trans (tmNatAdd_spaceOf_le (base, scan.1)) (by dsimp only; clear * - hBaseW hLR1 hWW hWloc; omega)
  have ⟨hLP_t, hLP_s⟩ := br_comp_ts _ tmNatAdd p hLPp_t hLPp_s haddL_t haddL_s hInL hLPp_o hLR2
  have ⟨hGp_t, hGp_s, hGp_o⟩ := br_pair_ts _ _ p hG0_t hG0_s hTG_t hTG_s hInL hG0W hTailGL
  have hGapsL : (listBitEnc natEnc ((base + r0 - prev) :: scan.2.reverse)).length ≤ 8 * K := by
    rw [br_listBitEnc_cons_len]; clear * - hG0W hTailGL hW_K h1_K; omega
  have hcons_t : (tmListCons natEnc).timeOf (base + r0 - prev, scan.2.reverse) ≤ 50 * K := by
    have h := tmListCons_timeOf_le natEnc (base + r0 - prev, scan.2.reverse)
    dsimp only at h; clear * - h hG0W hTailGL hW_K h1_K; omega
  have hcons_s : (tmListCons natEnc).spaceOf (base + r0 - prev, scan.2.reverse) ≤ 30 * K := by
    have h := tmListCons_spaceOf_le natEnc (base + r0 - prev, scan.2.reverse)
    dsimp only at h; clear * - h hG0W hTailGL hW_K h1_K; omega
  have ⟨hGaps_t, hGaps_s⟩ := br_comp_ts _ (tmListCons natEnc) p hGp_t hGp_s hcons_t hcons_s hInL hGp_o hGapsL
  have ⟨hCons_t, hCons_s, _⟩ := br_pair_ts _ _ p hLP_t hLP_s hGaps_t hGaps_s hInL hLR2 hGapsL
  have hm : 3 * 10 ^ 9 * C0 * K = 3 * 10 ^ 9 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold encLocConsBr; dsimp only [tmSpecCongr]; rw [hm]; exact le_trans hCons_t (by clear * - hW_K hWloc_K h1_K hK_C; omega)
  · unfold encLocConsBr; dsimp only [tmSpecCongr]; rw [hm]; exact le_trans hCons_s (by clear * - hW_K hWloc_K h1_K hK_C; omega)

attribute [irreducible] encLocNilBr encLocConsBr

/-- Local-arithmetic `FinTM2` gap encoder: `O(W + (|offs| + 1) * Wloc)` time and space! -/
noncomputable def tmEncodeLocalOffsets :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc natEnc)) (pairBitEnc natEnc (listBitEnc natEnc))
      encodeLocalOffsets :=
  let mIsNil := TM2Spec.comp (TM2Spec.snd nat2Enc (listBitEnc natEnc)) (tmListIsNil natEnc)
  tmSpecCongr (TM2Spec.cond mIsNil encLocNilBr encLocConsBr) (fun p => by
    unfold encodeLocalOffsets; cases p.2 <;> rfl)

lemma tmEncodeLocalOffsets_bounds :
    ∃ C : ℕ, ∀ (base prev W Wloc : ℕ) (offs : List ℕ),
      1 ≤ Wloc → Wloc ≤ W →
      (natEnc base).length ≤ W → (natEnc prev).length ≤ W →
      (∀ r ∈ offs, (natEnc r).length ≤ Wloc ∧ (natEnc (base + r)).length ≤ W) →
      tmEncodeLocalOffsets.timeOf ((base, prev), offs) ≤ C * (W + (offs.length + 1) * Wloc) ∧
      tmEncodeLocalOffsets.spaceOf ((base, prev), offs) ≤ C * (W + (offs.length + 1) * Wloc) := by
  obtain ⟨Ccons, hCcons⟩ := encLocConsBr_bounds
  let C0 := Ccons + 10 ^ 4
  refine ⟨10 * C0, fun base prev W Wloc offs hWloc hWW hBaseW hPrevW hOffs => ?_⟩
  let p : (ℕ × ℕ) × List ℕ := ((base, prev), offs)
  let K := W + (offs.length + 1) * Wloc
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have hWloc_K : Wloc ≤ K := le_trans hWW hW_K
  have h1_K : 1 ≤ K := le_trans hWloc hWloc_K
  have hOW_K : (offs.length + 1) * Wloc ≤ K := by dsimp only [K]; omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hBPL : (nat2Enc (base, prev)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hOffsL : (listBitEnc natEnc offs).length ≤ 4 * ((offs.length + 1) * Wloc) := by
    have h1 := br_listBitEnc_nat_le offs Wloc (fun r hr => (hOffs r hr).1)
    have h2 : offs.length * (2 * Wloc + 2) ≤ 4 * ((offs.length + 1) * Wloc) := by
      calc _ ≤ (offs.length + 1) * (4 * Wloc) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
        _ = 4 * ((offs.length + 1) * Wloc) := by ring
    exact le_trans h1 h2
  have hInL : (pairBitEnc nat2Enc (listBitEnc natEnc) p).length ≤ 16 * K := by
    rw [pairBitEnc_length]; dsimp only [p]; clear * - hBPL hOffsL hW_K hOW_K h1_K; omega
  have ⟨hOf_t, hOf_s⟩ := br_snd_ts nat2Enc (listBitEnc natEnc) p hBPL hOffsL
  have hisNil_t : (tmListIsNil natEnc).timeOf offs ≤ 20 * K := by
    have h := tmListIsNil_timeOf_le natEnc offs; clear * - h hOffsL hOW_K h1_K; omega
  have hisNil_s : (tmListIsNil natEnc).spaceOf offs ≤ 12 * K := by
    have h := tmListIsNil_spaceOf_le natEnc offs; clear * - h hOffsL hOW_K h1_K; omega
  have hB1 : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have ⟨hIsN_t0, hIsN_s0⟩ := br_comp_ts _ (tmListIsNil natEnc) p hOf_t hOf_s hisNil_t hisNil_s hInL hOffsL (hB1 _)
  have hIsN_t := le_trans hIsN_t0 (by clear * - hW_K hOW_K h1_K; omega : _ ≤ 600 * K)
  have hIsN_s := le_trans hIsN_s0 (by clear * - hW_K hOW_K h1_K; omega : _ ≤ 300 * K)
  have hOutL : (pairBitEnc natEnc (listBitEnc natEnc)
      (if offs.isEmpty then (prev, []) else
        (base + (listScanRev localGapStepFn (offs.headD 0) offs.tail).1,
         (base + offs.headD 0 - prev) :: (listScanRev localGapStepFn (offs.headD 0) offs.tail).2.reverse))).length ≤
      14 * K := by
    cases offs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, pairBitEnc_length, listBitEnc, List.length_nil]
      clear * - hPrevW hW_K h1_K; omega
    | cons r0 rs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, pairBitEnc_length]
      have hr0_info := hOffs r0 (List.mem_cons_self ..)
      have hLastR_mem : (listScanRev localGapStepFn r0 rs).1 ∈ r0 :: rs := by
        rw [(listScanRev_localGapStepFn rs r0).1]; exact br_getLastD_mem_cons r0 rs
      have hLR2 : (natEnc (base + (listScanRev localGapStepFn r0 rs).1)).length ≤ W := (hOffs _ hLastR_mem).2
      have hG0W : (natEnc (base + r0 - prev)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hr0_info.2
      have hTailGL : (listBitEnc natEnc (listScanRev localGapStepFn r0 rs).2.reverse).length ≤ 4 * K := by
        rw [(listScanRev_localGapStepFn rs r0).2]
        have hbd : ∀ g ∈ gapEncodeAux r0 rs, (natEnc g).length ≤ Wloc := by
          have hgen : ∀ (pr : ℕ) (ys : List ℕ), (∀ y ∈ ys, (natEnc y).length ≤ Wloc) →
              ∀ g ∈ gapEncodeAux pr ys, (natEnc g).length ≤ Wloc := by
            intro pr ys; induction ys generalizing pr with
            | nil => intro _ _ h; cases h
            | cons y rest ih =>
              intro hall g hg
              simp only [gapEncodeAux, List.mem_cons] at hg
              rcases hg with rfl | hrest
              · exact le_trans (natEnc_length_sub_le y pr) (hall y (List.mem_cons_self ..))
              · exact ih y (fun z hz => hall z (List.mem_cons_of_mem y hz)) g hrest
          exact hgen r0 rs (fun r hr => (hOffs r (List.mem_cons_of_mem r0 hr)).1)
        have hlen : (gapEncodeAux r0 rs).length = rs.length := by
          have hgen : ∀ (pr : ℕ) (ys : List ℕ), (gapEncodeAux pr ys).length = ys.length := by
            intro pr ys; induction ys generalizing pr with
            | nil => rfl
            | cons y rest ih => simp [gapEncodeAux, ih]
          exact hgen r0 rs
        have h1 := br_listBitEnc_nat_le (gapEncodeAux r0 rs) Wloc hbd
        rw [hlen] at h1
        have h2 : rs.length * (2 * Wloc + 2) ≤ 4 * K := by
          have ha : rs.length ≤ (r0 :: rs).length + 1 := by simp only [List.length_cons]; omega
          have hb : 2 * Wloc + 2 ≤ 4 * Wloc := by omega
          calc _ ≤ ((r0 :: rs).length + 1) * (4 * Wloc) := Nat.mul_le_mul ha hb
            _ = 4 * (((r0 :: rs).length + 1) * Wloc) := by ring
            _ ≤ 4 * K := Nat.mul_le_mul_left 4 hOW_K
        exact le_trans h1 h2
      rw [br_listBitEnc_cons_len]; clear * - hLR2 hG0W hTailGL hW_K h1_K; omega
  have hbr : (if offs.isEmpty then encLocNilBr.timeOf p else encLocConsBr.timeOf p) ≤ C0 * K ∧
      (if offs.isEmpty then encLocNilBr.spaceOf p else encLocConsBr.spaceOf p) ≤ C0 * K := by
    cases offs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      have hn := encLocNilBr_bounds base prev W Wloc hWloc hWW hBaseW hPrevW
      have hKeq : W + Wloc = K := by dsimp only [K]; simp
      have hC_ge : 10 ^ 4 ≤ C0 := by dsimp only [C0]; omega
      rw [hKeq] at hn
      exact ⟨le_trans hn.1 (Nat.mul_le_mul_right K hC_ge), le_trans hn.2 (Nat.mul_le_mul_right K (by omega))⟩
    | cons r0 rs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hc := hCcons base prev W Wloc r0 rs hWloc hWW hBaseW hPrevW hOffs
      have hC_ge : Ccons ≤ C0 := by dsimp only [C0]; omega
      exact ⟨le_trans hc.1 (Nat.mul_le_mul_right K hC_ge), le_trans hc.2 (Nat.mul_le_mul_right K hC_ge)⟩
  have ⟨hAll_t, hAll_s⟩ := br_cond_ts _ encLocNilBr encLocConsBr p hIsN_t hIsN_s hbr.1 hbr.2 hInL hOutL
  have hK_C4 : 10 ^ 4 * K ≤ C0 * K := Nat.mul_le_mul_right K (by dsimp only [C0]; omega)
  have hm : 10 * C0 * K = 10 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmEncodeLocalOffsets; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_t (by clear * - hW_K h1_K hK_C4; omega)
  · unfold tmEncodeLocalOffsets; dsimp only [tmSpecCongr]; rw [hm]
    exact le_trans hAll_s (by clear * - hW_K h1_K hK_C4; omega)

attribute [irreducible] tmEncodeLocalOffsets

end PrimeFinTM2.TM2.Main
