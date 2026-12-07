import PrimeFinTM2.TapeSubroutines.ListAndKroneckerPrimitives
import PrimeFinTM2.PrimeCounting.LogApproximantSieveMathematics

/-!
# Polynomial Bridge & Kronecker Multiplication over `ZMod q` (`tmPolyMulModQ`)

Provides:
1. `listToPoly`, `coeff_listToPoly`, `listToPoly_mod_eq`, truncation homomorphisms.
2. `kroneckerPack_eq_sum`, `base_digit_extract`, `kroneckerStride`, `polyMulModQ`, and
   `listToPoly_polyMulModQ`: proves Kronecker packing + single integer multiplication +
   unpacking + reduction mod `q` computes `truncPoly m (listToPoly q f * listToPoly q g)` exactly.
3. `tmListModQ`, `tmKroneckerStride`, and `tmPolyMulModQ (M)` on `FinTM2` with explicit time and
   space bounds.
-/

open Finset BigOperators Polynomial Turing Computability StateTransition
open PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.PrimeCounting

section PolyMulModQSection

/-- Encoding for dense coefficient lists of polynomials over `ℕ`. -/
abbrev polyEnc : List ℕ → List Bool := listBitEnc natEnc

/-! ### Pure Polynomial Bridge & Kronecker Multiplication -/

/-- Interpret a coefficient list `cs : List ℕ` as a polynomial in `(ZMod q)[X]`. -/
noncomputable def listToPoly (q : ℕ) (cs : List ℕ) : Polynomial (ZMod q) :=
  ∑ i ∈ Finset.range cs.length, C ((cs.getD i 0 : ℕ) : ZMod q) * X ^ i

lemma coeff_listToPoly (q : ℕ) (cs : List ℕ) (i : ℕ) :
    (listToPoly q cs).coeff i = ((cs.getD i 0 : ℕ) : ZMod q) := by
  unfold listToPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < cs.length
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [Ne.symm hbi]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · have hzero : cs.getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : cs.length ≤ i)]
    rw [hzero, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < cs.length := Finset.mem_range.mp hb
    have hne : i ≠ b := by omega
    simp [hne]

lemma listToPoly_mod_eq (q : ℕ) (cs : List ℕ) :
    listToPoly q (cs.map (· % q)) = listToPoly q cs := by
  ext i
  rw [coeff_listToPoly, coeff_listToPoly]
  by_cases hi : i < cs.length
  · have hi' : i < (cs.map (· % q)).length := by simpa using hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.getD_some, List.getElem_map]
    exact ZMod.natCast_mod _ q
  · have hi' : (cs.map (· % q)).length ≤ i := by simpa using Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none hi']

lemma listToPoly_singleton (q c : ℕ) :
    listToPoly q [c] = C ((c : ℕ) : ZMod q) := by
  ext i
  rw [coeff_listToPoly, Polynomial.coeff_C]
  cases i with
  | zero => simp
  | succ j => simp

lemma truncPoly_mul_left {R : Type*} [CommRing R] (m : ℕ) (f g : Polynomial R) :
    truncPoly m (truncPoly m f * g) = truncPoly m (f * g) := by
  ext i
  rw [coeff_truncPoly, coeff_truncPoly]
  split_ifs with hi
  · rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have ha : ab.1 < m := by have := Finset.mem_antidiagonal.mp hab; omega
    rw [coeff_truncPoly, ite_eq_left_iff.mpr (fun h => absurd ha h)]
  · rfl

lemma truncPoly_mul_right {R : Type*} [CommRing R] (m : ℕ) (f g : Polynomial R) :
    truncPoly m (f * truncPoly m g) = truncPoly m (f * g) := by
  rw [mul_comm, truncPoly_mul_left, mul_comm]

lemma truncPoly_add {R : Type*} [CommRing R] (m : ℕ) (f g : Polynomial R) :
    truncPoly m (f + g) = truncPoly m f + truncPoly m g := by
  ext i
  rw [Polynomial.coeff_add, coeff_truncPoly, coeff_truncPoly, coeff_truncPoly, Polynomial.coeff_add]
  split_ifs <;> simp

lemma truncPoly_sub {R : Type*} [CommRing R] (m : ℕ) (f g : Polynomial R) :
    truncPoly m (f - g) = truncPoly m f - truncPoly m g := by
  ext i
  rw [Polynomial.coeff_sub, coeff_truncPoly, coeff_truncPoly, coeff_truncPoly, Polynomial.coeff_sub]
  split_ifs <;> simp

lemma truncPoly_truncPoly_of_le {R : Type*} [Semiring R] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : Polynomial R) :
    truncPoly m₁ (truncPoly m₂ f) = truncPoly m₁ f := by
  ext i
  rw [coeff_truncPoly, coeff_truncPoly, coeff_truncPoly]
  split_ifs <;> first | rfl | omega

/-- Base-`2^B` expansion of `kroneckerPack B cs` when all entries are `< 2^B`. -/
lemma kroneckerPack_eq_sum (B : ℕ) (cs : List ℕ) (hcs : ∀ c ∈ cs, c < 2 ^ B) :
    kroneckerPack B cs = ∑ i ∈ Finset.range cs.length, cs.getD i 0 * (2 ^ B) ^ i := by
  induction cs with
  | nil => simp [kroneckerPack]
  | cons c cs ih =>
    rw [kroneckerPack, List.length_cons, Finset.sum_range_succ']
    have hc : c < 2 ^ B := hcs c (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hcs x (List.mem_cons_of_mem c hx))
    rw [Nat.mod_eq_of_lt hc, hrest, Finset.mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring

/-- Base-`R` digit extraction: if `∀ k < N, c k < R`, then `(∑_{k < N} c k * R^k) / R^i % R = c i` for `i < N`. -/
lemma base_digit_extract {R N : ℕ} (hR : 1 ≤ R) (c : ℕ → ℕ) (hc : ∀ k < N, c k < R) :
    ∀ i < N, (∑ k ∈ Finset.range N, c k * R ^ k) / R ^ i % R = c i := by
  intro i hi
  have hlow_all : ∀ j ≤ N, ∑ k ∈ Finset.range j, c k * R ^ k < R ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := ih (by omega)
      have h2 : c r ≤ R - 1 := by have := hc r (by omega); omega
      have h3 : c r * R ^ r ≤ (R - 1) * R ^ r := Nat.mul_le_mul_right _ h2
      have h4 : (R - 1) * R ^ r + R ^ r = R ^ r * R := by
        zify [hR]; ring
      omega
  have hlow : ∑ k ∈ Finset.range i, c k * R ^ k < R ^ i := hlow_all i (by omega)
  have hsplit : ∑ k ∈ Finset.range N, c k * R ^ k =
      (∑ k ∈ Finset.range i, c k * R ^ k) +
        R ^ i * (c i + R * ∑ j ∈ Finset.range (N - (i + 1)), c (i + 1 + j) * R ^ j) := by
    have h1 : Finset.range N = Finset.range (i + 1) ∪ Finset.Ico (i + 1) N := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (i + 1)) (Finset.Ico (i + 1) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
    have htail : ∑ k ∈ Finset.Ico (i + 1) N, c k * R ^ k =
        R ^ i * (R * ∑ j ∈ Finset.range (N - (i + 1)), c (i + 1 + j) * R ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_nbij' (fun k => k - (i + 1)) (fun j => i + 1 + j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; omega
      · intro j _; omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have hexp : k = i + 1 + (k - (i + 1)) := by omega
        conv_lhs => rw [hexp]
        rw [pow_add, pow_succ]; ring
    rw [htail]; ring
  have hRi_pos : 0 < R ^ i := pow_pos (by omega) i
  rw [hsplit, Nat.add_mul_div_left _ _ hRi_pos, Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc i hi)]

/-- Bit stride `B` for Kronecker polynomial multiplication mod `(X^m, q)`. -/
def kroneckerStride (q m : ℕ) : ℕ :=
  2 * (natEnc q).length + (natEnc m).length + 4

/-- Kronecker-packed polynomial multiplication modulo `(X^m, q)`. -/
def polyMulModQ (q m : ℕ) (f g : List ℕ) : List ℕ :=
  let B := kroneckerStride q m
  (kroneckerUnpack B m (kroneckerPack B f * kroneckerPack B g)).map (· % q)

lemma polyMulModQ_length (q m : ℕ) (f g : List ℕ) :
    (polyMulModQ q m f g).length = m := by
  simp [polyMulModQ, kroneckerUnpack_length]

lemma polyMulModQ_mem_lt {q m : ℕ} (hq : 1 ≤ q) {f g : List ℕ} {c : ℕ}
    (hc : c ∈ polyMulModQ q m f g) : c < q := by
  dsimp only [polyMulModQ] at hc
  rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
  exact Nat.mod_lt x (by omega)

lemma lt_two_pow_natEnc_length (x : ℕ) : x < 2 ^ (natEnc x).length := by
  by_cases hx : x = 0
  · subst hx; simp [natEnc_length_zero]
  · have hlen := natLog2_eq_natEnc_length_sub_one x
    have hpos : 1 ≤ (natEnc x).length := natEnc_length_pos_iff.mpr hx
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) x
    have heq : (Nat.log 2 x).succ = (natEnc x).length := by omega
    rwa [heq] at hlt

/-- **Kronecker Polynomial Multiplication Correctness**:
If `1 ≤ q`, all entries of `f, g` are `< q`, and `f.length ≤ m`, `g.length ≤ m`, then
`listToPoly q (polyMulModQ q m f g) = truncPoly m (listToPoly q f * listToPoly q g)`. -/
theorem listToPoly_polyMulModQ {q m : ℕ} (hq : 1 ≤ q) {f g : List ℕ}
    (hf : ∀ c ∈ f, c < q) (hg : ∀ c ∈ g, c < q)
    (hflen : f.length ≤ m) (hglen : g.length ≤ m) :
    listToPoly q (polyMulModQ q m f g) = truncPoly m (listToPoly q f * listToPoly q g) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [polyMulModQ, kroneckerUnpack, listToPoly, truncPoly]
  · set B := kroneckerStride q m
    set R := 2 ^ B
    have hR1 : 1 ≤ R := Nat.one_le_pow B 2 (by omega)
    have hq_lt_pow : q < 2 ^ (natEnc q).length := lt_two_pow_natEnc_length q
    have hm_lt_pow : m < 2 ^ (natEnc m).length := lt_two_pow_natEnc_length m
    have hmq2_lt_R : m * q * q < R := by
      have h1 : m * q < 2 ^ (natEnc m).length * 2 ^ (natEnc q).length :=
        Nat.mul_lt_mul'' hm_lt_pow hq_lt_pow
      have h2 : m * q * q < (2 ^ (natEnc m).length * 2 ^ (natEnc q).length) * 2 ^ (natEnc q).length :=
        Nat.mul_lt_mul'' h1 hq_lt_pow
      have h3 : (2 ^ (natEnc m).length * 2 ^ (natEnc q).length) * 2 ^ (natEnc q).length =
          2 ^ (2 * (natEnc q).length + (natEnc m).length) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h4 : 2 ^ (2 * (natEnc q).length + (natEnc m).length) ≤ R :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [B, kroneckerStride]; omega)
      omega
    have hq_lt_R : q < R := by
      have h1 : q ≤ m * q := Nat.le_mul_of_pos_left q hm
      have h2 : m * q ≤ m * q * q := Nat.le_mul_of_pos_right _ hq
      omega
    have hfB : ∀ c ∈ f, c < R := fun c hc => lt_trans (hf c hc) hq_lt_R
    have hgB : ∀ c ∈ g, c < R := fun c hc => lt_trans (hg c hc) hq_lt_R
    have hpack_f := kroneckerPack_eq_sum B f hfB
    have hpack_g := kroneckerPack_eq_sum B g hgB
    set conv : ℕ → ℕ := fun k => ∑ ab ∈ Finset.antidiagonal k, f.getD ab.1 0 * g.getD ab.2 0
    set N := max m (f.length + g.length)
    have hconv_lt : ∀ k < N, conv k < R := by
      intro k _
      have hsub : (Finset.antidiagonal k).filter (fun ab => ab.1 < f.length) ⊆
          (Finset.range f.length).image (fun a => (a, k - a)) := by
        intro ab hab
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_image, Finset.mem_range] at hab ⊢
        refine ⟨ab.1, hab.2, ?_⟩
        ext <;> simp; omega
      have hsum_eq : conv k = ∑ ab ∈ (Finset.antidiagonal k).filter (fun ab => ab.1 < f.length),
          f.getD ab.1 0 * g.getD ab.2 0 := by
        dsimp only [conv]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro ab hab hnot
        simp only [Finset.mem_filter] at hnot
        have hge : f.length ≤ ab.1 := by
          have : ¬ ab.1 < f.length := fun hlt => hnot ⟨hab, hlt⟩
          omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [hsum_eq]
      have hterm : ∀ ab ∈ (Finset.antidiagonal k).filter (fun ab => ab.1 < f.length),
          f.getD ab.1 0 * g.getD ab.2 0 ≤ q * q := by
        intro ab hab
        have hf_le : f.getD ab.1 0 ≤ q := by
          by_cases h1 : ab.1 < f.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
            exact le_of_lt (hf _ (List.getElem_mem h1))
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h1)]
        have hg_le : g.getD ab.2 0 ≤ q := by
          by_cases h2 : ab.2 < g.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
            exact le_of_lt (hg _ (List.getElem_mem h2))
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h2)]
        exact Nat.mul_le_mul hf_le hg_le
      have hle1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, smul_eq_mul] at hle1
      have hcard : ((Finset.antidiagonal k).filter (fun ab => ab.1 < f.length)).card ≤ m := by
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simpa using hflen))
      have hle2 : ((Finset.antidiagonal k).filter (fun ab => ab.1 < f.length)).card * (q * q) ≤ m * q * q := by
        have := Nat.mul_le_mul_right (q * q) hcard
        linarith
      exact lt_of_le_of_lt (le_trans hle1 hle2) hmq2_lt_R
    have hprod_eq : kroneckerPack B f * kroneckerPack B g = ∑ k ∈ Finset.range N, conv k * R ^ k := by
      rw [hpack_f, hpack_g]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hfib : ∑ x ∈ Finset.range f.length ×ˢ Finset.range g.length,
          (f.getD x.1 0 * R ^ x.1) * (g.getD x.2 0 * R ^ x.2) =
          ∑ k ∈ Finset.range N, ∑ x ∈ (Finset.range f.length ×ˢ Finset.range g.length).filter (fun p => p.1 + p.2 = k),
            (f.getD x.1 0 * R ^ x.1) * (g.getD x.2 0 * R ^ x.2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
        intro x hx
        simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
        dsimp only [N]; omega
      rw [hfib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [conv]
      rw [Finset.sum_mul]
      have hfilt_eq : ∑ x ∈ (Finset.range f.length ×ˢ Finset.range g.length).filter (fun p => p.1 + p.2 = k),
          (f.getD x.1 0 * R ^ x.1) * (g.getD x.2 0 * R ^ x.2) =
          ∑ x ∈ (Finset.range f.length ×ˢ Finset.range g.length).filter (fun p => p.1 + p.2 = k),
            f.getD x.1 0 * g.getD x.2 0 * R ^ k := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hsum := (Finset.mem_filter.mp hx).2
        rw [← hsum, pow_add]; ring
      rw [hfilt_eq]
      apply Finset.sum_subset
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
        exact hx.2
      · intro x hx hnot
        simp only [Finset.mem_antidiagonal] at hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnot
        by_cases h1 : x.1 < f.length
        · have h2 : g.length ≤ x.2 := by
            by_contra hlt; exact hnot ⟨⟨h1, by omega⟩, hx⟩
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h2]
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h1)]
    ext i
    unfold polyMulModQ; dsimp only
    have hBeq : kroneckerStride q m = B := rfl
    rw [hBeq, listToPoly_mod_eq, coeff_listToPoly, coeff_truncPoly]
    split_ifs with hi
    · have hi' : i < (kroneckerUnpack B m (kroneckerPack B f * kroneckerPack B g)).length := by
        rw [kroneckerUnpack_length]; exact hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      rw [kroneckerUnpack_getElem B m _ i hi, hprod_eq]
      have hdigit := base_digit_extract hR1 conv hconv_lt i (lt_of_lt_of_le hi (le_max_left _ _))
      have hpow_eq : 2 ^ (i * B) = R ^ i := by dsimp only [R]; rw [mul_comm, pow_mul]
      have hBeq2 : 2 ^ B = R := rfl
      rw [hpow_eq, hBeq2, hdigit]
      dsimp only [conv]
      rw [Polynomial.coeff_mul, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [coeff_listToPoly, coeff_listToPoly, Nat.cast_mul]
    · have hlen_u : (kroneckerUnpack B m (kroneckerPack B f * kroneckerPack B g)).length ≤ i := by
        rw [kroneckerUnpack_length]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen_u]

/-! ### FinTM2 Helper `tmListModQ` -/

private def listModQStepFn (p : ℕ × ℕ) : List ℕ × ℕ :=
  ([p.2 % p.1], p.1)

private noncomputable def tmListModQStep :
    TM2Spec nat2Enc (pairBitEnc polyEnc natEnc) listModQStepFn :=
  let mSwap := TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)
  let mEmit := TM2Spec.comp (TM2Spec.comp mSwap tmNatMod) (tmSingleton natEnc)
  let mRaw := TM2Spec.pair mEmit (TM2Spec.fst natEnc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmListModQStep_cost (p : ℕ × ℕ) :
    let W := (natEnc p.1).length + (natEnc p.2).length + 1
    tmListModQStep.timeOf p ≤ 6 * 10 ^ 9 * W ^ 2 ∧
    tmListModQStep.spaceOf p ≤ 60000 * W := by
  set W := (natEnc p.1).length + (natEnc p.2).length + 1
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hInL : (nat2Enc p).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hInL' : (pairBitEnc natEnc natEnc p).length ≤ 3 * W := hInL
  have hModL : (natEnc (p.2 % p.1)).length ≤ W :=
    le_trans (natEnc_length_mod_le p.2 p.1) (by dsimp only [W]; omega)
  have hEmitL : (polyEnc [p.2 % p.1]).length ≤ 4 * W := by
    dsimp only [polyEnc]; rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hEmitL' : (listBitEnc natEnc [p.2 % p.1]).length ≤ 4 * W := hEmitL
  have hFstT : (TM2Spec.fst natEnc natEnc).timeOf p ≤ 12 * W := by
    simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega
  have hFstS : (TM2Spec.fst natEnc natEnc).spaceOf p ≤ 12 * W := by
    simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega
  have hSndT : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 12 * W := by
    simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega
  have hSndS : (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 12 * W := by
    simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega
  have hModT : tmNatMod.timeOf (p.2, p.1) ≤ 6 * 10 ^ 8 * W ^ 2 := by
    have ht := tmNatMod_timeOf_le (p.2, p.1)
    dsimp only [Prod.fst, Prod.snd] at ht
    have hEq : (natEnc p.2).length + (natEnc p.1).length + 1 = W := by dsimp only [W]; omega
    rw [hEq] at ht; nlinarith only [ht, hW1, hWleW2]
  have hModS : tmNatMod.spaceOf (p.2, p.1) ≤ 44000 * W := by
    have hs := tmNatMod_spaceOf_le (p.2, p.1)
    dsimp only [Prod.fst, Prod.snd] at hs
    have hEq : (natEnc p.2).length + (natEnc p.1).length + 1 = W := by dsimp only [W]; omega
    rw [hEq] at hs; omega
  dsimp only [tmListModQStep, TM2Spec.weaken]
  constructor
  · have hSwT : (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 200 * W :=
      le_trans (pair_t (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p hSndT hFstT (l := 6 * W)
        (by dsimp only [W] at hInL' ⊢; omega)) (by omega)
    have hMT := comp_t _ tmNatMod p hSwT hModT (l := 8 * W)
      (by simp only [pairBitEnc_length]; dsimp only [W] at hInL' hModL ⊢; omega)
    have hEmT := comp_t _ (tmSingleton natEnc) p hMT (tmSingleton_cost natEnc (p.2 % p.1)).1 (l := 10 * W)
      (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hAll := pair_t _ (TM2Spec.fst natEnc natEnc) p hEmT hFstT (l := 10 * W)
      (by dsimp only [Prod.fst, Prod.snd, W] at hInL' hEmitL' ⊢; omega)
    exact le_trans hAll (by omega)
  · have hSwS := pair_s_flat (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p hSndS hFstS
      (l := 6 * W) (s := 100 * W) (by dsimp only [W] at hInL' ⊢; omega) (by omega) (by omega)
    have hMS := comp_s_flat _ tmNatMod p hSwS hModS (l := 8 * W) (s := 48000 * W)
      (by simp only [pairBitEnc_length]; dsimp only [W] at hInL' hModL ⊢; omega)
      (by omega) (by omega)
    have hEmS := comp_s_flat _ (tmSingleton natEnc) p hMS (tmSingleton_cost natEnc (p.2 % p.1)).2
      (l := 10 * W) (s := 52000 * W) (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    exact pair_s_flat _ (TM2Spec.fst natEnc natEnc) p hEmS hFstS (l := 10 * W) (s := 60000 * W)
      (by dsimp only [Prod.fst, Prod.snd, W] at hInL' hEmitL' ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmListModQStep

private lemma listScanRev_listModQ_eq (q : ℕ) (xs : List ℕ) :
    (listScanRev listModQStepFn q xs).1 = q ∧
    (listScanRev listModQStepFn q xs).2.reverse = xs.map (· % q) := by
  have h1 : ∀ ys, (listScanRev listModQStepFn q ys).1 = q ∧
      (listScanRev listModQStepFn q ys).2 = (ys.map (· % q)).reverse := by
    intro ys
    induction ys with
    | nil => simp [listScanRev]
    | cons x ys ih =>
      rw [listScanRev]
      have hst : listModQStepFn (q, x) = ([x % q], q) := rfl
      rw [hst]
      simp [ih.1, ih.2]
  exact ⟨(h1 xs).1, by rw [(h1 xs).2, List.reverse_reverse]⟩

/-- Map `(q, xs) ↦ xs.map (· % q)` on `FinTM2` in `O(xs.length * (Lq + B)^2)` time and
`O(|xs| + Lq + B)` space (where `B` bounds bit-lengths of elements of `xs`). -/
noncomputable def tmListModQ :
    TM2Spec (pairBitEnc natEnc polyEnc) polyEnc (fun p => p.2.map (· % p.1)) :=
  let mRaw := TM2Spec.comp
    (TM2Spec.comp (tmListScanStream tmListModQStep) (TM2Spec.snd natEnc polyEnc))
    (tmListReverse natEnc)
  mRaw.weaken (fun p => (listScanRev_listModQ_eq p.1 p.2).2)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmListModQ_cost (p : ℕ × List ℕ) {B : ℕ}
    (hB : ∀ c ∈ p.2, (natEnc c).length ≤ B) :
    let W := (natEnc p.1).length + B + 1
    tmListModQ.timeOf p ≤ 10 ^ 11 * (p.2.length + 1) * W ^ 2 ∧
    tmListModQ.spaceOf p ≤ 10 ^ 5 * W + 40 * (polyEnc p.2).length := by
  set q := p.1; set xs := p.2
  set W := (natEnc q).length + B + 1
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hXsL : (polyEnc xs).length ≤ xs.length * (2 * B + 2) :=
    listBitEnc_length_le_mul natEnc hB
  have hXsL_W : (polyEnc xs).length ≤ 2 * (xs.length * W) := by
    have h1 : 2 * B + 2 ≤ 2 * W := by dsimp only [W]; omega
    have h2 := Nat.mul_le_mul_left xs.length h1
    linarith
  have hMapB : ∀ c ∈ xs.map (· % q), (natEnc c).length ≤ B := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
    exact le_trans (natEnc_length_mod_le x q) (hB x hx)
  have hOutL : (polyEnc (xs.map (· % q))).length ≤ (polyEnc xs).length := by
    have hlen : ∀ ys : List ℕ, (listBitEnc natEnc (ys.map (· % q))).length ≤ (listBitEnc natEnc ys).length := by
      intro ys
      induction ys with
      | nil => simp [listBitEnc]
      | cons y ys ih =>
        rw [List.map_cons, listBitEnc_cons_length, listBitEnc_cons_length]
        have := natEnc_length_mod_le y q
        omega
    exact hlen xs
  have hScanEq := listScanRev_listModQ_eq q xs
  have hRevL : (polyEnc (listScanRev listModQStepFn q xs).2).length ≤ (polyEnc xs).length := by
    rw [← listBitEnc_reverse_length, hScanEq.2]; exact hOutL
  have hInL : (pairBitEnc natEnc polyEnc p).length ≤ 2 * W + (polyEnc xs).length + 2 := by
    rw [pairBitEnc_length natEnc polyEnc]; dsimp only [q, xs, W]; omega
  have hScanOutL : (pairBitEnc natEnc polyEnc (listScanRev listModQStepFn q xs)).length ≤
      2 * W + (polyEnc xs).length + 2 := by
    rw [pairBitEnc_length natEnc polyEnc, hScanEq.1]; dsimp only [W]; omega
  have hScanTime : listScanTime natEnc natEnc natEnc listModQStepFn tmListModQStep.timeOf q xs ≤
      xs.length * (13 * 10 ^ 9 * W ^ 2) := by
    suffices ∀ ys : List ℕ, (∀ c ∈ ys, (natEnc c).length ≤ B) →
        listScanTime natEnc natEnc natEnc listModQStepFn tmListModQStep.timeOf q ys ≤
          ys.length * (13 * 10 ^ 9 * W ^ 2) by
      exact this xs hB
    intro ys hys
    induction ys with
    | nil => simp [listScanTime]
    | cons y ys ih =>
      rw [listScanTime, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hy : (natEnc y).length ≤ B := hys y (List.mem_cons_self ..)
      have hst := tmListModQStep_cost (q, y)
      dsimp only at hst
      have hWq : (natEnc q).length + (natEnc y).length + 1 ≤ W := by dsimp only [W]; omega
      have hsq : ((natEnc q).length + (natEnc y).length + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hWq 2
      have hstT : tmListModQStep.timeOf (q, y) ≤ 6 * 10 ^ 9 * W ^ 2 := by nlinarith only [hst.1, hsq]
      have hEmL : (listBitEnc natEnc [y % q]).length ≤ 4 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        have := natEnc_length_mod_le y q; dsimp only [W]; omega
      have hrest := ih (fun c hc => hys c (List.mem_cons_of_mem y hc))
      dsimp only [listModQStepFn] at hrest ⊢
      have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
      have hyW : (natEnc y).length ≤ W := by dsimp only [W]; omega
      have hstep_le : 2 * tmListModQStep.timeOf (q, y) + 18 * (natEnc q).length + 12 * (natEnc y).length +
          16 * (listBitEnc natEnc [y % q]).length + 12 * (natEnc q).length + 50 ≤ 13 * 10 ^ 9 * W ^ 2 := by
        nlinarith only [hstT, hqW, hyW, hEmL, hW1, hWleW2]
      linarith
  have hScanSpace : listScanSpace natEnc natEnc natEnc listModQStepFn tmListModQStep.spaceOf q xs ≤
      70000 * W := by
    suffices ∀ ys : List ℕ, (∀ c ∈ ys, (natEnc c).length ≤ B) →
        listScanSpace natEnc natEnc natEnc listModQStepFn tmListModQStep.spaceOf q ys ≤
          70000 * W by
      exact this xs hB
    intro ys hys
    induction ys with
    | nil => simp [listScanSpace]; dsimp only [W]; omega
    | cons y ys ih =>
      rw [listScanSpace]
      have hy : (natEnc y).length ≤ B := hys y (List.mem_cons_self ..)
      have hst := tmListModQStep_cost (q, y)
      dsimp only at hst
      have hWq : (natEnc q).length + (natEnc y).length + 1 ≤ W := by dsimp only [W]; omega
      have hstS : tmListModQStep.spaceOf (q, y) ≤ 60000 * W := by omega
      have hEmL : (listBitEnc natEnc [y % q]).length ≤ 4 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        have := natEnc_length_mod_le y q; dsimp only [W]; omega
      have hrest := ih (fun c hc => hys c (List.mem_cons_of_mem y hc))
      dsimp only [listModQStepFn]
      have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
      have hyW : (natEnc y).length ≤ W := by dsimp only [W]; omega
      exact max_le (max_le (le_trans hstS (by omega)) (by omega)) hrest
  have hScanT : (tmListScanStream tmListModQStep).timeOf p ≤ 15 * 10 ^ 9 * ((xs.length + 1) * W ^ 2) := by
    have hs := tmListScanStream_timeOf_le tmListModQStep p
    have h1 : xs.length * (13 * 10 ^ 9 * W ^ 2) ≤ 13 * 10 ^ 9 * ((xs.length + 1) * W ^ 2) := by
      have : xs.length * W ^ 2 ≤ (xs.length + 1) * W ^ 2 := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have h2 : (polyEnc xs).length ≤ 2 * ((xs.length + 1) * W ^ 2) := by
      have : xs.length * W ≤ (xs.length + 1) * W ^ 2 := Nat.mul_le_mul (by omega) hWleW2
      linarith
    have h3 : W ≤ (xs.length + 1) * W ^ 2 := le_trans hWleW2 (Nat.le_mul_of_pos_left _ (by omega))
    have hqW : (natEnc p.1).length ≤ W := by dsimp only [W, q]; omega
    have hEq1 : (listScanRev listModQStepFn p.1 p.2).1 = p.1 := hScanEq.1
    rw [hEq1] at hs
    dsimp only [q, xs, polyEnc] at hs hScanTime h1 h2 h3 hRevL ⊢
    linarith
  have hScanS : (tmListScanStream tmListModQStep).spaceOf p ≤ 72000 * W + 10 * (polyEnc xs).length := by
    have hs := tmListScanStream_spaceOf_le tmListModQStep p
    have hqW : (natEnc p.1).length ≤ W := by dsimp only [W, q]; omega
    have hEq1 : (listScanRev listModQStepFn p.1 p.2).1 = p.1 := hScanEq.1
    rw [hEq1] at hs
    dsimp only [q, xs, polyEnc] at hs hScanSpace hRevL ⊢
    omega
  dsimp only [tmListModQ, TM2Spec.weaken]
  constructor
  · have hSndT : (TM2Spec.snd natEnc polyEnc).timeOf (listScanRev listModQStepFn q xs) ≤
        8 * W + 4 * (polyEnc xs).length + 12 := by
      simp only [tm2Spec_snd_timeOf, hScanEq.1]; dsimp only [W]; omega
    have hC1 := comp_t (tmListScanStream tmListModQStep) (TM2Spec.snd natEnc polyEnc) p hScanT hSndT
      (l := 6 * W + 3 * (polyEnc xs).length + 6)
      (by dsimp only [q, xs, polyEnc] at hInL hScanOutL hRevL ⊢; omega)
    have hRevT : (tmListReverse natEnc).timeOf (listScanRev listModQStepFn q xs).2 ≤
        8 * (polyEnc xs).length + 6 :=
      le_trans (tmListReverse_timeOf_le natEnc _) (by dsimp only [polyEnc] at hRevL ⊢; omega)
    have hAll := comp_t _ (tmListReverse natEnc) p hC1 hRevT
      (l := 4 * W + 3 * (polyEnc xs).length + 6)
      (by dsimp only [q, xs, polyEnc] at hInL hRevL hOutL hScanEq ⊢; rw [hScanEq.2]; omega)
    have hXsW2 : (polyEnc xs).length ≤ 2 * ((xs.length + 1) * W ^ 2) := by
      have : xs.length * W ≤ (xs.length + 1) * W ^ 2 := Nat.mul_le_mul (by omega) hWleW2
      linarith
    have hW_W2 : W ≤ (xs.length + 1) * W ^ 2 := le_trans hWleW2 (Nat.le_mul_of_pos_left _ (by omega))
    have hrFinal : 10 ^ 11 * (xs.length + 1) * W ^ 2 = 10 ^ 11 * ((xs.length + 1) * W ^ 2) := by ring
    change _ ≤ 10 ^ 11 * (xs.length + 1) * W ^ 2
    rw [hrFinal]
    exact le_trans hAll (by omega)
  · have hSndS : (TM2Spec.snd natEnc polyEnc).spaceOf (listScanRev listModQStepFn q xs) ≤
        6 * W + 4 * (polyEnc xs).length + 6 := by
      simp only [tm2Spec_snd_spaceOf, hScanEq.1]; dsimp only [W]; omega
    have hC1 := comp_s_flat (tmListScanStream tmListModQStep) (TM2Spec.snd natEnc polyEnc) p hScanS hSndS
      (l := 6 * W + 3 * (polyEnc xs).length + 6) (s := 80000 * W + 24 * (polyEnc xs).length)
      (by dsimp only [q, xs, polyEnc] at hInL hScanOutL hRevL ⊢; omega) (by omega) (by omega)
    have hRevS : (tmListReverse natEnc).spaceOf (listScanRev listModQStepFn q xs).2 ≤
        3 * (polyEnc xs).length + 1 :=
      le_trans (tmListReverse_spaceOf_le natEnc _) (by dsimp only [polyEnc] at hRevL ⊢; omega)
    exact comp_s_flat _ (tmListReverse natEnc) p hC1 hRevS
      (l := 4 * W + 3 * (polyEnc xs).length + 6) (s := 10 ^ 5 * W + 40 * (polyEnc xs).length)
      (by dsimp only [q, xs, polyEnc] at hInL hRevL hOutL hScanEq ⊢; rw [hScanEq.2]; omega)
      (by omega) (by omega)

attribute [irreducible] tmListModQ

/-! ### FinTM2 Compilation of `kroneckerStride` and `polyMulModQ` -/

/-- Compute `kroneckerStride q m = 2 * (natEnc q).length + (natEnc m).length + 4` on `FinTM2`. -/
noncomputable def tmKroneckerStride :
    TM2Spec nat2Enc natEnc (fun p => kroneckerStride p.1 p.2) :=
  let mQ := TM2Spec.comp (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatBitLen) tmNatShiftL1
  let mM := TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatBitLen
  let mSum := TM2Spec.comp (TM2Spec.pair mQ mM) tmNatAdd
  let mRaw := TM2Spec.comp (TM2Spec.pair mSum (TM2Spec.const nat2Enc natEnc 4)) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmKroneckerStride_cost (p : ℕ × ℕ) :
    let W := (natEnc p.1).length + (natEnc p.2).length + 4
    tmKroneckerStride.timeOf p ≤ 30000 * W ∧
    tmKroneckerStride.spaceOf p ≤ 1000 * W := by
  set W := (natEnc p.1).length + (natEnc p.2).length + 4
  have hW1 : 4 ≤ W := by dsimp only [W]; omega
  have h4L : (natEnc 4).length = 3 := by decide
  have hInL : (nat2Enc p).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hInL' : (pairBitEnc natEnc natEnc p).length ≤ 3 * W := hInL
  have hQL : (natEnc (natEnc p.1).length).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have h2QL : (natEnc (2 * (natEnc p.1).length)).length ≤ 2 * W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hML : (natEnc (natEnc p.2).length).length ≤ W := le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hSumL : (natEnc (2 * (natEnc p.1).length + (natEnc p.2).length)).length ≤ 3 * W :=
    le_trans (natEnc_length_le_self _) (by dsimp only [W]; omega)
  have hBL : (natEnc (kroneckerStride p.1 p.2)).length ≤ 3 * W :=
    le_trans (natEnc_length_le_self _) (by dsimp only [kroneckerStride, W]; omega)
  have hFstT : (TM2Spec.fst natEnc natEnc).timeOf p ≤ 12 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega
  have hFstS : (TM2Spec.fst natEnc natEnc).spaceOf p ≤ 12 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega
  have hSndT : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 12 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega
  have hSndS : (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 12 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega
  have hC4T : (TM2Spec.const nat2Enc natEnc 4).timeOf p ≤ 30 * W := by simp only [tm2Spec_const_timeOf]; omega
  have hC4S : (TM2Spec.const nat2Enc natEnc 4).spaceOf p ≤ 15 * W := by simp only [tm2Spec_const_spaceOf, h4L]; omega
  dsimp only [tmKroneckerStride, TM2Spec.weaken]
  constructor
  · have hQ1T : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatBitLen).timeOf p ≤ 200 * W :=
      le_trans (comp_t (TM2Spec.fst natEnc natEnc) tmNatBitLen p hFstT (tmNatBitLen_timeOf_le p.1) (l := 6 * W)
        (by dsimp only [W] at hInL' hQL ⊢; omega)) (by dsimp only [W]; omega)
    have hQT : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatBitLen) tmNatShiftL1).timeOf p ≤ 600 * W :=
      le_trans (comp_t _ tmNatShiftL1 p hQ1T (tmNatShiftL1_timeOf_le _) (l := 7 * W) (by omega)) (by omega)
    have hMT : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatBitLen).timeOf p ≤ 200 * W :=
      le_trans (comp_t (TM2Spec.snd natEnc natEnc) tmNatBitLen p hSndT (tmNatBitLen_timeOf_le p.2) (l := 6 * W)
        (by dsimp only [W] at hInL' hML ⊢; omega)) (by dsimp only [W]; omega)
    have hP1T := pair_t _ _ p hQT hMT (l := 7 * W) (by omega)
    have hSumT : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatBitLen) tmNatShiftL1) (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatBitLen)) tmNatAdd).timeOf p ≤ 5000 * W := by
      refine le_trans (comp_t _ tmNatAdd p hP1T (tmNatAdd_timeOf_le (2 * (natEnc p.1).length, (natEnc p.2).length))
        (l := 12 * W) ?_) ?_
      · simp only [pairBitEnc_length]; omega
      · dsimp only [Prod.fst, Prod.snd]; omega
    have hP2T := pair_t _ (TM2Spec.const nat2Enc natEnc 4) p hSumT hC4T (l := 8 * W) (by dsimp only [Prod.fst, Prod.snd]; rw [h4L]; omega)
    have hAll := comp_t _ tmNatAdd p hP2T (tmNatAdd_timeOf_le (2 * (natEnc p.1).length + (natEnc p.2).length, 4))
      (l := 16 * W)
      (by simp only [pairBitEnc_length]; rw [h4L]; dsimp only [kroneckerStride] at hBL ⊢; omega)
    exact le_trans hAll (by dsimp only [Prod.fst, Prod.snd]; rw [h4L]; omega)
  · have hQ1S := comp_s_flat (TM2Spec.fst natEnc natEnc) tmNatBitLen p hFstS (tmNatBitLen_spaceOf_le p.1)
      (l := 6 * W) (s := 80 * W) (by dsimp only [W] at hInL' hQL ⊢; omega) (by omega) (by dsimp only [W]; omega)
    have hQS := comp_s_flat _ tmNatShiftL1 p hQ1S (tmNatShiftL1_spaceOf_le _) (l := 7 * W) (s := 150 * W)
      (by omega) (by omega) (by omega)
    have hMS := comp_s_flat (TM2Spec.snd natEnc natEnc) tmNatBitLen p hSndS (tmNatBitLen_spaceOf_le p.2)
      (l := 6 * W) (s := 80 * W) (by dsimp only [W] at hInL' hML ⊢; omega) (by omega) (by dsimp only [W]; omega)
    have hP1S := pair_s_flat _ _ p hQS hMS (l := 7 * W) (s := 280 * W) (by omega) (by omega) (by omega)
    have hSumS := comp_s_flat _ tmNatAdd p hP1S (tmNatAdd_spaceOf_le (2 * (natEnc p.1).length, (natEnc p.2).length))
      (l := 12 * W) (s := 450 * W)
      (by simp only [pairBitEnc_length]; omega) (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hP2S := pair_s_flat _ (TM2Spec.const nat2Enc natEnc 4) p hSumS hC4S (l := 8 * W) (s := 650 * W)
      (by dsimp only [Prod.fst, Prod.snd]; rw [h4L]; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatAdd p hP2S (tmNatAdd_spaceOf_le (2 * (natEnc p.1).length + (natEnc p.2).length, 4))
      (l := 16 * W) (s := 1000 * W)
      (by simp only [pairBitEnc_length]; rw [h4L]; dsimp only [kroneckerStride] at hBL ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h4L]; omega)

attribute [irreducible] tmKroneckerStride

private abbrev polyMulInEnc : (ℕ × ℕ) × (List ℕ × List ℕ) → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)

private noncomputable def tmPolyMulProjQ : TM2Spec polyMulInEnc natEnc (fun p => p.1.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmPolyMulProjM : TM2Spec polyMulInEnc natEnc (fun p => p.1.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmPolyMulProjB : TM2Spec polyMulInEnc natEnc (fun p => kroneckerStride p.1.1 p.1.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) tmKroneckerStride
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmPolyMulProjF : TM2Spec polyMulInEnc polyEnc (fun p => p.2.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmPolyMulProjG : TM2Spec polyMulInEnc polyEnc (fun p => p.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyMulProjs_cost (p : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + 4
    let S := (polyEnc p.2.1).length + (polyEnc p.2.2).length + W
    (tmPolyMulProjQ.timeOf p ≤ 300 * S ∧ tmPolyMulProjQ.spaceOf p ≤ 60 * S) ∧
    (tmPolyMulProjM.timeOf p ≤ 300 * S ∧ tmPolyMulProjM.spaceOf p ≤ 60 * S) ∧
    (tmPolyMulProjB.timeOf p ≤ 70000 * S ∧ tmPolyMulProjB.spaceOf p ≤ 1200 * S) ∧
    (tmPolyMulProjF.timeOf p ≤ 300 * S ∧ tmPolyMulProjF.spaceOf p ≤ 60 * S) ∧
    (tmPolyMulProjG.timeOf p ≤ 300 * S ∧ tmPolyMulProjG.spaceOf p ≤ 60 * S) := by
  set W := (natEnc p.1.1).length + (natEnc p.1.2).length + 4
  set S := (polyEnc p.2.1).length + (polyEnc p.2.2).length + W
  have hW1 : 4 ≤ W := by dsimp only [W]; omega
  have hWS : W ≤ S := by dsimp only [S]; omega
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hN2L' : (pairBitEnc natEnc natEnc p.1).length ≤ 3 * W := hN2L
  have hP2L : (pairBitEnc polyEnc polyEnc p.2).length ≤ 2 * (polyEnc p.2.1).length + (polyEnc p.2.2).length + 2 := by
    rw [pairBitEnc_length polyEnc polyEnc]; omega
  have hInL : (polyMulInEnc p).length ≤ 7 * S := by
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc)]; omega
  have hInL' : (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) p).length ≤ 7 * S := hInL
  have hBL : (natEnc (kroneckerStride p.1.1 p.1.2)).length ≤ 3 * W :=
    le_trans (natEnc_length_le_self _) (by dsimp only [kroneckerStride, W]; omega)
  have hFstT : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf p ≤ 30 * S := by
    simp only [tm2Spec_fst_timeOf]; omega
  have hFstS : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf p ≤ 20 * S := by
    simp only [tm2Spec_fst_spaceOf]; omega
  have hSndT : (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf p ≤ 30 * S := by
    simp only [tm2Spec_snd_timeOf]; omega
  have hSndS : (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf p ≤ 20 * S := by
    simp only [tm2Spec_snd_spaceOf]; omega
  have hQT0 : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega
  have hQS0 : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega
  have hMT0 : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega
  have hMS0 : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega
  have hFT0 : (TM2Spec.fst polyEnc polyEnc).timeOf p.2 ≤ 12 * S := by simp only [tm2Spec_fst_timeOf]; omega
  have hFS0 : (TM2Spec.fst polyEnc polyEnc).spaceOf p.2 ≤ 12 * S := by simp only [tm2Spec_fst_spaceOf]; omega
  have hGT0 : (TM2Spec.snd polyEnc polyEnc).timeOf p.2 ≤ 12 * S := by simp only [tm2Spec_snd_timeOf]; omega
  have hGS0 : (TM2Spec.snd polyEnc polyEnc).spaceOf p.2 ≤ 12 * S := by simp only [tm2Spec_snd_spaceOf]; omega
  have hBC := tmKroneckerStride_cost p.1
  have hBT0 : tmKroneckerStride.timeOf p.1 ≤ 30000 * W := hBC.1
  have hBS0 : tmKroneckerStride.spaceOf p.1 ≤ 1000 * W := hBC.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [tmPolyMulProjQ, TM2Spec.weaken]
    exact le_trans (comp_t (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc) p hFstT hQT0
      (l := 12 * S) (by dsimp only [W, S] at hInL' hN2L ⊢; omega)) (by omega)
  · dsimp only [tmPolyMulProjQ, TM2Spec.weaken]
    exact comp_s_flat (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc) p hFstS hQS0
      (l := 12 * S) (s := 60 * S) (by dsimp only [W, S] at hInL' hN2L ⊢; omega) (by omega) (by omega)
  · dsimp only [tmPolyMulProjM, TM2Spec.weaken]
    exact le_trans (comp_t (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc) p hFstT hMT0
      (l := 12 * S) (by dsimp only [W, S] at hInL' hN2L ⊢; omega)) (by omega)
  · dsimp only [tmPolyMulProjM, TM2Spec.weaken]
    exact comp_s_flat (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc) p hFstS hMS0
      (l := 12 * S) (s := 60 * S) (by dsimp only [W, S] at hInL' hN2L ⊢; omega) (by omega) (by omega)
  · dsimp only [tmPolyMulProjB, TM2Spec.weaken]
    exact le_trans (comp_t (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) tmKroneckerStride p hFstT hBT0
      (l := 14 * S) (by omega)) (by omega)
  · dsimp only [tmPolyMulProjB, TM2Spec.weaken]
    exact comp_s_flat (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) tmKroneckerStride p hFstS hBS0
      (l := 14 * S) (s := 1200 * S) (by omega) (by omega) (by omega)
  · dsimp only [tmPolyMulProjF, TM2Spec.weaken]
    exact le_trans (comp_t (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc) p hSndT hFT0
      (l := 12 * S) (by dsimp only [S] at hInL' hP2L ⊢; omega)) (by omega)
  · dsimp only [tmPolyMulProjF, TM2Spec.weaken]
    exact comp_s_flat (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc) p hSndS hFS0
      (l := 12 * S) (s := 60 * S) (by dsimp only [S] at hInL' hP2L ⊢; omega) (by omega) (by omega)
  · dsimp only [tmPolyMulProjG, TM2Spec.weaken]
    exact le_trans (comp_t (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc) p hSndT hGT0
      (l := 12 * S) (by dsimp only [S] at hInL' hP2L ⊢; omega)) (by omega)
  · dsimp only [tmPolyMulProjG, TM2Spec.weaken]
    exact comp_s_flat (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc) p hSndS hGS0
      (l := 12 * S) (s := 60 * S) (by dsimp only [S] at hInL' hP2L ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmPolyMulProjQ tmPolyMulProjM tmPolyMulProjB tmPolyMulProjF tmPolyMulProjG

private noncomputable def tmPolyMulProd (M : MulSpec) :
    TM2Spec polyMulInEnc natEnc (fun p =>
      let B := kroneckerStride p.1.1 p.1.2
      kroneckerPack B p.2.1 * kroneckerPack B p.2.2) :=
  let mPF := TM2Spec.comp (TM2Spec.pair tmPolyMulProjB tmPolyMulProjF) tmKroneckerPack
  let mPG := TM2Spec.comp (TM2Spec.pair tmPolyMulProjB tmPolyMulProjG) tmKroneckerPack
  let mRaw := TM2Spec.comp (TM2Spec.pair mPF mPG) (tmNatMul M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyMulProd_cost (M : MulSpec) (p : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    let B := kroneckerStride p.1.1 p.1.2
    let N := max p.1.2 (max p.2.1.length p.2.2.length) + 1
    let S := (polyEnc p.2.1).length + (polyEnc p.2.2).length + B
    (tmPolyMulProd M).timeOf p ≤
      10 * mulTimeBound M (2 * N * B) + 5 * 10 ^ 7 * (N * B + B ^ 2 + S) ∧
    (tmPolyMulProd M).spaceOf p ≤
      4 * mulSpace M (2 * N * B) + 4000 * (N * B + S) := by
  set q := p.1.1; set m := p.1.2; set f := p.2.1; set g := p.2.2
  set W := (natEnc q).length + (natEnc m).length + 4
  set B := kroneckerStride q m
  set N := max m (max f.length g.length) + 1
  set S := (polyEnc f).length + (polyEnc g).length + B
  set S0 := (polyEnc f).length + (polyEnc g).length + W
  set M0 := mulTimeBound M (2 * N * B)
  set MS := mulSpace M (2 * N * B)
  have hB_ge_W : W ≤ B := by dsimp only [W, B, kroneckerStride]; omega
  have hB_le_2W : B ≤ 2 * W := by dsimp only [W, B, kroneckerStride]; omega
  have hS0_S : S0 ≤ S := by dsimp only [S0, S]; omega
  have hB1 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hInL : (polyMulInEnc p).length ≤ 7 * S := by
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), nat2Enc_length, pairBitEnc_length polyEnc polyEnc]
    dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hPF_L : (natEnc (kroneckerPack B f)).length ≤ N * B := by
    have h1 := natEnc_length_kroneckerPack_le B f
    have h2 : B * f.length ≤ N * B := by rw [mul_comm B]; exact Nat.mul_le_mul_right B (by dsimp only [N]; omega)
    omega
  have hPG_L : (natEnc (kroneckerPack B g)).length ≤ N * B := by
    have h1 := natEnc_length_kroneckerPack_le B g
    have h2 : B * g.length ≤ N * B := by rw [mul_comm B]; exact Nat.mul_le_mul_right B (by dsimp only [N]; omega)
    omega
  have hProd_L : (natEnc (kroneckerPack B f * kroneckerPack B g)).length ≤ 2 * (N * B) + 1 := by
    have h1 := natEnc_length_mul_le (kroneckerPack B f) (kroneckerPack B g)
    linarith
  have hfS : (polyEnc f).length ≤ S := by dsimp only [S]; omega
  have hgS : (polyEnc g).length ≤ S := by dsimp only [S]; omega
  have hB_le_S : B ≤ S := by dsimp only [S]; omega
  have h2NB : 2 * (N * B) = 2 * N * B := by ring
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hB_B2 : B ≤ B ^ 2 := by nlinarith only [hB1]
  have hProjs := tmPolyMulProjs_cost p
  have hBT : tmPolyMulProjB.timeOf p ≤ 70000 * S := le_trans hProjs.2.2.1.1 (Nat.mul_le_mul_left _ hS0_S)
  have hBS : tmPolyMulProjB.spaceOf p ≤ 1200 * S := le_trans hProjs.2.2.1.2 (Nat.mul_le_mul_left _ hS0_S)
  have hFT : tmPolyMulProjF.timeOf p ≤ 300 * S := le_trans hProjs.2.2.2.1.1 (Nat.mul_le_mul_left _ hS0_S)
  have hFS : tmPolyMulProjF.spaceOf p ≤ 60 * S := le_trans hProjs.2.2.2.1.2 (Nat.mul_le_mul_left _ hS0_S)
  have hGT : tmPolyMulProjG.timeOf p ≤ 300 * S := le_trans hProjs.2.2.2.2.1 (Nat.mul_le_mul_left _ hS0_S)
  have hGS : tmPolyMulProjG.spaceOf p ≤ 60 * S := le_trans hProjs.2.2.2.2.2 (Nat.mul_le_mul_left _ hS0_S)
  have hPackFT : tmKroneckerPack.timeOf (B, f) ≤ 2 * 10 ^ 6 * (N * B + B ^ 2 + S) := by
    have ht := tmKroneckerPack_timeOf_le (B, f)
    dsimp only [Prod.fst, Prod.snd] at ht
    have h1 : (B + 1) * ((natEnc B).length + f.length + 1) ≤ 2 * B * (B + N) := by
      have : (natEnc B).length + f.length + 1 ≤ B + N := by dsimp only [N]; omega
      nlinarith only [hB1, this]
    have h2 : 2 * B * (B + N) = 2 * B ^ 2 + 2 * (N * B) := by ring
    have hfS : (polyEnc f).length ≤ S := by dsimp only [S]; omega
    nlinarith only [ht, h1, h2, hfS, hB1, hB_NB, hB_B2]
  have hPackFS : tmKroneckerPack.spaceOf (B, f) ≤ 800 * (N * B + S) := by
    have hs := tmKroneckerPack_spaceOf_le (B, f)
    dsimp only [Prod.fst, Prod.snd] at hs
    have h1 : (B + 1) * (f.length + 1) ≤ 2 * (N * B) := by
      have : f.length + 1 ≤ N := by dsimp only [N]; omega
      nlinarith only [hB1, this]
    have hfS : (polyEnc f).length ≤ S := by dsimp only [S]; omega
    have hBS_le : B ≤ S := by dsimp only [S]; omega
    nlinarith only [hs, h1, hfS, hBL, hB1, hBS_le]
  have hPackGT : tmKroneckerPack.timeOf (B, g) ≤ 2 * 10 ^ 6 * (N * B + B ^ 2 + S) := by
    have ht := tmKroneckerPack_timeOf_le (B, g)
    dsimp only [Prod.fst, Prod.snd] at ht
    have h1 : (B + 1) * ((natEnc B).length + g.length + 1) ≤ 2 * B * (B + N) := by
      have : (natEnc B).length + g.length + 1 ≤ B + N := by dsimp only [N]; omega
      nlinarith only [hB1, this]
    have h2 : 2 * B * (B + N) = 2 * B ^ 2 + 2 * (N * B) := by ring
    have hgS : (polyEnc g).length ≤ S := by dsimp only [S]; omega
    nlinarith only [ht, h1, h2, hgS, hB1, hB_NB, hB_B2]
  have hPackGS : tmKroneckerPack.spaceOf (B, g) ≤ 800 * (N * B + S) := by
    have hs := tmKroneckerPack_spaceOf_le (B, g)
    dsimp only [Prod.fst, Prod.snd] at hs
    have h1 : (B + 1) * (g.length + 1) ≤ 2 * (N * B) := by
      have : g.length + 1 ≤ N := by dsimp only [N]; omega
      nlinarith only [hB1, this]
    have hgS : (polyEnc g).length ≤ S := by dsimp only [S]; omega
    have hBS_le : B ≤ S := by dsimp only [S]; omega
    nlinarith only [hs, h1, hgS, hBL, hB1, hBS_le]
  have hMulT : (tmNatMul M).timeOf (kroneckerPack B f, kroneckerPack B g) ≤ 2 * M0 + 120 * (N * B) := by
    have ht := tmNatMul_timeOf_le M (kroneckerPack B f, kroneckerPack B g)
    have hm : M.time ((natEnc (kroneckerPack B f)).length + (natEnc (kroneckerPack B g)).length) ≤ M0 :=
      le_mulTimeBound M (by omega)
    dsimp only [Prod.fst, Prod.snd] at ht; omega
  have hMulS : (tmNatMul M).spaceOf (kroneckerPack B f, kroneckerPack B g) ≤ MS + 40 * (N * B) := by
    have hs := tmNatMul_spaceOf_le M (kroneckerPack B f, kroneckerPack B g)
    have hms : M.time ((natEnc (kroneckerPack B f)).length + (natEnc (kroneckerPack B g)).length) * maxPushCount M.tm ≤ MS :=
      le_mulSpace M (by omega)
    dsimp only [Prod.fst, Prod.snd] at hs; omega
  have hBL_S : (natEnc (kroneckerStride p.1.1 p.1.2)).length ≤ S := le_trans hBL hB_le_S
  have hfS' : (polyEnc p.2.1).length ≤ S := hfS
  have hgS' : (polyEnc p.2.2).length ≤ S := hgS
  have hPF_L' : (natEnc (kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.1)).length ≤ N * B := hPF_L
  have hPG_L' : (natEnc (kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.2)).length ≤ N * B := hPG_L
  have hProd_L' : (natEnc (kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.1 * kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.2)).length ≤ 2 * (N * B) + 1 := hProd_L
  dsimp only [tmPolyMulProd, TM2Spec.weaken]
  constructor
  · have hP1T : (TM2Spec.pair tmPolyMulProjB tmPolyMulProjF).timeOf p ≤ 150000 * S :=
      le_trans (pair_t tmPolyMulProjB tmPolyMulProjF p hBT hFT (l := 10 * S) (by omega)) (by omega)
    have hPFT : (TM2Spec.comp (TM2Spec.pair tmPolyMulProjB tmPolyMulProjF) tmKroneckerPack).timeOf p ≤ 5 * 10 ^ 6 * (N * B + B ^ 2 + S) :=
      le_trans (comp_t _ tmKroneckerPack p hP1T hPackFT (l := 12 * S + N * B)
        (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd]; omega)) (by omega)
    have hP2T : (TM2Spec.pair tmPolyMulProjB tmPolyMulProjG).timeOf p ≤ 150000 * S :=
      le_trans (pair_t tmPolyMulProjB tmPolyMulProjG p hBT hGT (l := 10 * S) (by omega)) (by omega)
    have hPGT : (TM2Spec.comp (TM2Spec.pair tmPolyMulProjB tmPolyMulProjG) tmKroneckerPack).timeOf p ≤ 5 * 10 ^ 6 * (N * B + B ^ 2 + S) :=
      le_trans (comp_t _ tmKroneckerPack p hP2T hPackGT (l := 12 * S + N * B)
        (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd]; omega)) (by omega)
    have hPairT := pair_t _ _ p hPFT hPGT (l := 8 * S + 2 * (N * B)) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hAll := comp_t _ (tmNatMul M) p hPairT hMulT (l := 8 * S + 6 * (N * B))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
    exact le_trans hAll (by omega)
  · have hP1S := pair_s_flat tmPolyMulProjB tmPolyMulProjF p hBS hFS (l := 10 * S) (s := 1400 * S)
      (by omega) (by omega) (by omega)
    have hPFS := comp_s_flat _ tmKroneckerPack p hP1S hPackFS (l := 12 * S + N * B) (s := 2000 * (N * B + S))
      (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hP2S := pair_s_flat tmPolyMulProjB tmPolyMulProjG p hBS hGS (l := 10 * S) (s := 1400 * S)
      (by omega) (by omega) (by omega)
    have hPGS := comp_s_flat _ tmKroneckerPack p hP2S hPackGS (l := 12 * S + N * B) (s := 2000 * (N * B + S))
      (by rw [pairBitEnc_length natEnc polyEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hPairS := pair_s_flat _ _ p hPFS hPGS (l := 8 * S + 2 * (N * B)) (s := 2500 * (N * B + S))
      (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    exact comp_s_flat _ (tmNatMul M) p hPairS hMulS (l := 8 * S + 6 * (N * B))
      (s := 4 * MS + 4000 * (N * B + S))
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
      (by omega) (by omega)

attribute [irreducible] tmPolyMulProd

private noncomputable def tmPolyMulUnpack (M : MulSpec) :
    TM2Spec polyMulInEnc polyEnc (fun p =>
      let B := kroneckerStride p.1.1 p.1.2
      kroneckerUnpack B p.1.2 (kroneckerPack B p.2.1 * kroneckerPack B p.2.2)) :=
  let mArg := TM2Spec.pair tmPolyMulProjB (TM2Spec.pair tmPolyMulProjM (tmPolyMulProd M))
  let mRaw := TM2Spec.comp mArg tmKroneckerUnpack
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyMulUnpack_cost (M : MulSpec) (p : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    let B := kroneckerStride p.1.1 p.1.2
    let N := max p.1.2 (max p.2.1.length p.2.2.length) + 1
    let S := (polyEnc p.2.1).length + (polyEnc p.2.2).length + B
    (tmPolyMulUnpack M).timeOf p ≤
      100 * mulTimeBound M (2 * N * B) + 6 * 10 ^ 8 * (N * B + B ^ 2 + S) ∧
    (tmPolyMulUnpack M).spaceOf p ≤
      10 * mulSpace M (2 * N * B) + 20000 * (N * B + S) := by
  set q := p.1.1; set m := p.1.2; set f := p.2.1; set g := p.2.2
  set W := (natEnc q).length + (natEnc m).length + 4
  set B := kroneckerStride q m
  set N := max m (max f.length g.length) + 1
  set S := (polyEnc f).length + (polyEnc g).length + B
  set S0 := (polyEnc f).length + (polyEnc g).length + W
  set M0 := mulTimeBound M (2 * N * B)
  set MS := mulSpace M (2 * N * B)
  have hS0_S : S0 ≤ S := by dsimp only [S0, S, W, B, kroneckerStride]; omega
  have hB1 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hML : (natEnc m).length ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hInL : (polyMulInEnc p).length ≤ 7 * S := by
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), nat2Enc_length, pairBitEnc_length polyEnc polyEnc]
    dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hProd_L : (natEnc (kroneckerPack B f * kroneckerPack B g)).length ≤ 2 * (N * B) + 1 := by
    have h1 := natEnc_length_mul_le (kroneckerPack B f) (kroneckerPack B g)
    have h2 : (natEnc (kroneckerPack B f)).length ≤ N * B :=
      le_trans (natEnc_length_kroneckerPack_le B f) (by rw [mul_comm B]; exact Nat.mul_le_mul_right B (by dsimp only [N]; omega))
    have h3 : (natEnc (kroneckerPack B g)).length ≤ N * B :=
      le_trans (natEnc_length_kroneckerPack_le B g) (by rw [mul_comm B]; exact Nat.mul_le_mul_right B (by dsimp only [N]; omega))
    linarith
  have hUnp_L : (polyEnc (kroneckerUnpack B m (kroneckerPack B f * kroneckerPack B g))).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_kroneckerUnpack_length_le B m (kroneckerPack B f * kroneckerPack B g)
    have h2 : m * (2 * B + 2) ≤ 4 * (N * B) := by
      have : m ≤ N := by dsimp only [N]; omega
      nlinarith only [hB1, this]
    exact le_trans h1 h2
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hB_B2 : B ≤ B ^ 2 := by nlinarith only [hB1]
  have hProjs := tmPolyMulProjs_cost p
  have hBT : tmPolyMulProjB.timeOf p ≤ 70000 * S := le_trans hProjs.2.2.1.1 (Nat.mul_le_mul_left _ hS0_S)
  have hBS : tmPolyMulProjB.spaceOf p ≤ 1200 * S := le_trans hProjs.2.2.1.2 (Nat.mul_le_mul_left _ hS0_S)
  have hMT : tmPolyMulProjM.timeOf p ≤ 300 * S := le_trans hProjs.2.1.1 (Nat.mul_le_mul_left _ hS0_S)
  have hMS_p : tmPolyMulProjM.spaceOf p ≤ 60 * S := le_trans hProjs.2.1.2 (Nat.mul_le_mul_left _ hS0_S)
  have hProdC := tmPolyMulProd_cost M p
  have hProdT : (tmPolyMulProd M).timeOf p ≤ 10 * M0 + 5 * 10 ^ 7 * (N * B + B ^ 2 + S) := hProdC.1
  have hProdS : (tmPolyMulProd M).spaceOf p ≤ 4 * MS + 4000 * (N * B + S) := hProdC.2
  have hUnpT : tmKroneckerUnpack.timeOf (B, (m, kroneckerPack B f * kroneckerPack B g)) ≤
      2 * 10 ^ 7 * (N * B + B ^ 2) := by
    have ht := tmKroneckerUnpack_timeOf_le (B, (m, kroneckerPack B f * kroneckerPack B g))
    dsimp only [Prod.fst, Prod.snd] at ht
    have h1 : (B + 1) * ((natEnc B).length + m + 1) ≤ 2 * B ^ 2 + 2 * (N * B) := by
      have : (natEnc B).length + m + 1 ≤ B + N := by dsimp only [N]; omega
      nlinarith only [hB1, this]
    have h2 : (m + 1) * ((natEnc m).length + 1) ≤ 2 * (N * B) := by
      have : m + 1 ≤ N := by dsimp only [N]; omega
      nlinarith only [hML, hB1, this]
    nlinarith only [ht, h1, h2, hProd_L, hB1, hB_NB, hB_B2]
  have hUnpS : tmKroneckerUnpack.spaceOf (B, (m, kroneckerPack B f * kroneckerPack B g)) ≤
      6000 * (N * B) := by
    have hs := tmKroneckerUnpack_spaceOf_le (B, (m, kroneckerPack B f * kroneckerPack B g))
    dsimp only [Prod.fst, Prod.snd] at hs
    have h1 : (B + 1) * (m + 1) ≤ 2 * (N * B) := by
      have : m + 1 ≤ N := by dsimp only [N]; omega
      nlinarith only [hB1, this]
    nlinarith only [hs, h1, hBL, hML, hProd_L, hB1, hB_NB]
  have hB_le_S : B ≤ S := by dsimp only [S]; omega
  have hBL' : (natEnc (kroneckerStride p.1.1 p.1.2)).length ≤ S := le_trans hBL hB_le_S
  have hML' : (natEnc p.1.2).length ≤ S := le_trans hML hB_le_S
  have hProd_L' : (natEnc (kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.1 * kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.2)).length ≤ 2 * (N * B) + 1 := hProd_L
  have hUnp_L' : (listBitEnc natEnc (kroneckerUnpack (kroneckerStride p.1.1 p.1.2) p.1.2 (kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.1 * kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.2))).length ≤ 4 * (N * B) := hUnp_L
  have hP1L : (pairBitEnc natEnc natEnc (p.1.2, kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.1 * kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.2)).length ≤ 2 * S + 2 * (N * B) + 4 := by
    rw [pairBitEnc_length natEnc natEnc]; dsimp only; omega
  have hArgL : (pairBitEnc natEnc (pairBitEnc natEnc natEnc) (kroneckerStride p.1.1 p.1.2, (p.1.2, kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.1 * kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.2))).length ≤ 4 * S + 2 * (N * B) + 8 := by
    rw [pairBitEnc_length natEnc (pairBitEnc natEnc natEnc)]; dsimp only; omega
  have hArgL' : (nat3Enc (kroneckerStride p.1.1 p.1.2, (p.1.2, kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.1 * kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.2))).length ≤ 4 * S + 2 * (N * B) + 8 := hArgL
  have hArgL'' : (pairBitEnc natEnc nat2Enc (kroneckerStride p.1.1 p.1.2, (p.1.2, kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.1 * kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.2))).length ≤ 4 * S + 2 * (N * B) + 8 := hArgL
  dsimp only [tmPolyMulUnpack, TM2Spec.weaken]
  constructor
  · have hP1T := pair_t tmPolyMulProjM (tmPolyMulProd M) p hMT hProdT (l := 8 * S + 3 * (N * B)) (by dsimp only; omega)
    have hArgT := pair_t tmPolyMulProjB _ p hBT hP1T (l := 12 * S + 6 * (N * B)) (by dsimp only; omega)
    have hAll := comp_t _ tmKroneckerUnpack p hArgT hUnpT (l := 16 * S + 14 * (N * B)) (by dsimp only; omega)
    exact le_trans hAll (by omega)
  · have hP1S := pair_s_flat tmPolyMulProjM (tmPolyMulProd M) p hMS_p hProdS (l := 8 * S + 3 * (N * B))
      (s := 5 * MS + 6000 * (N * B + S)) (by dsimp only; omega) (by omega) (by omega)
    have hArgS := pair_s_flat tmPolyMulProjB _ p hBS hP1S (l := 12 * S + 6 * (N * B))
      (s := 6 * MS + 10000 * (N * B + S)) (by dsimp only; omega) (by omega) (by omega)
    exact comp_s_flat _ tmKroneckerUnpack p hArgS hUnpS (l := 16 * S + 14 * (N * B))
      (s := 10 * MS + 20000 * (N * B + S)) (by dsimp only; omega)
      (by omega) (by omega)

attribute [irreducible] tmPolyMulUnpack

/-- Single-multiplication Kronecker polynomial product `((q, m), (f, g)) ↦ polyMulModQ q m f g`
on `FinTM2` in `O(mulTimeBound M (2*N*B) + N * B^2 + |f| + |g|)` time and
`O(mulSpace M (2*N*B) + N * B + |f| + |g|)` space. -/
noncomputable def tmPolyMulModQ (M : MulSpec) :
    TM2Spec polyMulInEnc polyEnc (fun p => polyMulModQ p.1.1 p.1.2 p.2.1 p.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmPolyMulProjQ (tmPolyMulUnpack M)) tmListModQ
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmPolyMulModQ_cost (M : MulSpec) (p : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    let B := kroneckerStride p.1.1 p.1.2
    let N := max p.1.2 (max p.2.1.length p.2.2.length) + 1
    let S := (polyEnc p.2.1).length + (polyEnc p.2.2).length + B
    (tmPolyMulModQ M).timeOf p ≤
      400 * mulTimeBound M (2 * N * B) + 10 ^ 12 * (N * B ^ 2 + S) ∧
    (tmPolyMulModQ M).spaceOf p ≤
      20 * mulSpace M (2 * N * B) + 10 ^ 6 * (N * B + S) := by
  set q := p.1.1; set m := p.1.2; set f := p.2.1; set g := p.2.2
  set W := (natEnc q).length + (natEnc m).length + 4
  set B := kroneckerStride q m
  set N := max m (max f.length g.length) + 1
  set S := (polyEnc f).length + (polyEnc g).length + B
  set S0 := (polyEnc f).length + (polyEnc g).length + W
  set M0 := mulTimeBound M (2 * N * B)
  set MS := mulSpace M (2 * N * B)
  set unp := kroneckerUnpack B m (kroneckerPack B f * kroneckerPack B g)
  have hS0_S : S0 ≤ S := by dsimp only [S0, S, W, B, kroneckerStride]; omega
  have hB1 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hQL : (natEnc q).length ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hInL : (polyMulInEnc p).length ≤ 7 * S := by
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), nat2Enc_length, pairBitEnc_length polyEnc polyEnc]
    dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hunp_mem : ∀ c ∈ unp, (natEnc c).length ≤ B := by
    intro c hc
    have hlt : c < 2 ^ B := kroneckerUnpack_mem_lt hc
    by_cases hc0 : c = 0
    · subst hc0; simp [natEnc_length_zero]
    · have hlog : Nat.log 2 c < B := (Nat.log_lt_iff_lt_pow (by omega) hc0).mpr hlt
      have hlen := natLog2_eq_natEnc_length_sub_one c
      have hpos : 1 ≤ (natEnc c).length := natEnc_length_pos_iff.mpr hc0
      omega
  have hunp_L : (polyEnc unp).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_kroneckerUnpack_length_le B m (kroneckerPack B f * kroneckerPack B g)
    have h2 : m * (2 * B + 2) ≤ 4 * (N * B) := by
      have : m ≤ N := by dsimp only [N]; omega
      nlinarith only [hB1, this]
    exact le_trans h1 h2
  have hOut_L : (polyEnc (polyMulModQ q m f g)).length ≤ 4 * (N * B) := by
    have hlen : ∀ ys : List ℕ, (listBitEnc natEnc (ys.map (· % q))).length ≤ (listBitEnc natEnc ys).length := by
      intro ys; induction ys with
      | nil => simp [listBitEnc]
      | cons y ys ih => rw [List.map_cons, listBitEnc_cons_length, listBitEnc_cons_length]; have := natEnc_length_mod_le y q; omega
    exact le_trans (hlen unp) hunp_L
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB1] : B ≤ B ^ 2)
  have hB2_NB2 : B ^ 2 ≤ N * B ^ 2 := Nat.le_mul_of_pos_left _ hN1
  have hProjs := tmPolyMulProjs_cost p
  have hQT : tmPolyMulProjQ.timeOf p ≤ 300 * S := le_trans hProjs.1.1 (Nat.mul_le_mul_left _ hS0_S)
  have hQS : tmPolyMulProjQ.spaceOf p ≤ 60 * S := le_trans hProjs.1.2 (Nat.mul_le_mul_left _ hS0_S)
  have hUnpC := tmPolyMulUnpack_cost M p
  have hUnpT : (tmPolyMulUnpack M).timeOf p ≤ 100 * M0 + 6 * 10 ^ 8 * (N * B + B ^ 2 + S) := hUnpC.1
  have hUnpS : (tmPolyMulUnpack M).spaceOf p ≤ 10 * MS + 20000 * (N * B + S) := hUnpC.2
  have hModC := tmListModQ_cost (q, unp) hunp_mem
  dsimp only [Prod.fst, Prod.snd] at hModC
  have hModT : tmListModQ.timeOf (q, unp) ≤ 4 * 10 ^ 11 * (N * B ^ 2) := by
    have hlen : unp.length + 1 ≤ N := by dsimp only [unp, N]; rw [kroneckerUnpack_length]; omega
    have hWle : (natEnc q).length + B + 1 ≤ 2 * B := by omega
    have hsq : ((natEnc q).length + B + 1) ^ 2 ≤ 4 * B ^ 2 := by nlinarith only [hWle]
    have hprod : (unp.length + 1) * ((natEnc q).length + B + 1) ^ 2 ≤ N * (4 * B ^ 2) :=
      Nat.mul_le_mul hlen hsq
    have hr1 : 10 ^ 11 * (unp.length + 1) * ((natEnc q).length + B + 1) ^ 2 =
        10 ^ 11 * ((unp.length + 1) * ((natEnc q).length + B + 1) ^ 2) := by ring
    rw [hr1] at hModC
    have h2 := Nat.mul_le_mul_left (10 ^ 11) hprod
    have hr2 : 10 ^ 11 * (N * (4 * B ^ 2)) = 4 * 10 ^ 11 * (N * B ^ 2) := by ring
    rw [hr2] at h2
    exact le_trans hModC.1 (by omega)
  have hModS : tmListModQ.spaceOf (q, unp) ≤ 4 * 10 ^ 5 * (N * B) := by
    have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
    have hWle : (natEnc q).length + B + 1 ≤ 2 * B := by omega
    nlinarith only [hModC.2, hWle, hB_NB, hunp_L]
  have hB_le_S : B ≤ S := by dsimp only [S]; omega
  have hQL' : (natEnc p.1.1).length ≤ S := le_trans hQL hB_le_S
  have hunp_L' : (polyEnc (kroneckerUnpack (kroneckerStride p.1.1 p.1.2) p.1.2 (kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.1 * kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.2))).length ≤ 4 * (N * B) := hunp_L
  have hOut_L' : (polyEnc (polyMulModQ p.1.1 p.1.2 p.2.1 p.2.2)).length ≤ 4 * (N * B) := hOut_L
  have hPairL : (pairBitEnc natEnc polyEnc (p.1.1, kroneckerUnpack (kroneckerStride p.1.1 p.1.2) p.1.2 (kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.1 * kroneckerPack (kroneckerStride p.1.1 p.1.2) p.2.2))).length ≤ 2 * S + 4 * (N * B) + 4 := by
    rw [pairBitEnc_length natEnc polyEnc]; dsimp only; omega
  dsimp only [tmPolyMulModQ, TM2Spec.weaken]
  constructor
  · have hPairT := pair_t tmPolyMulProjQ (tmPolyMulUnpack M) p hQT hUnpT (l := 10 * S + 5 * (N * B)) (by dsimp only; omega)
    have hAll := comp_t _ tmListModQ p hPairT hModT (l := 12 * S + 12 * (N * B)) (by dsimp only [polyMulModQ] at hOut_L' ⊢; omega)
    exact le_trans hAll (by omega)
  · have hPairS := pair_s_flat tmPolyMulProjQ (tmPolyMulUnpack M) p hQS hUnpS
      (l := 10 * S + 5 * (N * B)) (s := 15 * MS + 30000 * (N * B + S)) (by dsimp only; omega) (by omega) (by omega)
    exact comp_s_flat _ tmListModQ p hPairS hModS
      (l := 12 * S + 12 * (N * B)) (s := 20 * MS + 10 ^ 6 * (N * B + S))
      (by dsimp only [polyMulModQ] at hOut_L' ⊢; omega)
      (by omega) (by omega)

attribute [irreducible] tmPolyMulModQ

end PolyMulModQSection

end PrimeFinTM2.TM2.PrimeCounting
