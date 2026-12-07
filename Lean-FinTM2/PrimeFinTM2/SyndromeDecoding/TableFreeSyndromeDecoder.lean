import PrimeFinTM2.SyndromeDecoding.PolynomialArithmeticOverBinaryField
import PrimeFinTM2.SyndromeDecoding.KeyEquationDecoderMathematics
import PrimeFinTM2.TapeSubroutines.MergeSort

/-!
# Table-Free Syndrome Decoding on `Turing.FinTM2`

Formalizes the complete table-free characteristic-two syndrome decoder of Lemma 10
(`Paper/main.tex` Section 6.1) on Mathlib's `Turing.FinTM2` via `TM2Spec`, importing the
`F[X]` polynomial arithmetic engine from `PolynomialArithmeticOverBinaryField.lean`:

1. **Pure-Math Trace-Splitting & Reciprocal Locator (`Section 1`)**:
   - Frobenius trace `Tr_a(X) = ∑_{i < R₂} (a X)^{2^i}` over `F = AdjoinRoot (natToPolyF2 P) ≅ 𝔽_{2^{R₂}}`:
     idempotence `Tr_a(r) ∈ {0, 1}`, basis separation (`∀ d ≠ 0, ∃ k < R₂, Tr_{α^k}(d) ≠ 0`),
     and exact squarefree splitting of `∏_{r ∈ S} (X - C r)` across all `R₂` basis elements.
   - Exact factorization `sugiyamaLocator R₃ (syndromePoly ξ v (2 * R₃)) = C c * X^m * errorLocator ξ (binSupp v)`
     and reciprocal identity `rev(L₀) = C c * ∏_{u ∈ binSupp v} (X - C (ξ u))`.
2. **Sugiyama EEA & Monic Reciprocal (`Section 4`)**:
   - `tmSugiyamaLocator`, `tmLocatorToMonicRev`, and `polyOfList_fLocatorToMonicRev_of_low_weight`.
3. **Deterministic Trace-Splitting Factorization (`Section 5`)**:
   - `tmFPolyTraceMod`, `tmTraceSplitOne`, `tmTraceSplit`, and completeness theorem `fTraceSplit_complete`.
4. **Top-Level Table-Free Decoder (`Section 6`)**:
   - `tmBuildSyndromePoly`, `tmExtractRoots`, `tmMergeSortNat`, `tmVerifyDecoded`, and
     `tmSyndromeDecode` in `O((R₂ + R₃ + 1)^7)` bit time and `O((R₂ + 1)(R₃ + 1))` peak stack space
     (zero linear `W₁` dependence!), discharging `PrimeMTM.one_sided_weight_certification`.
-/

open Finset BigOperators Polynomial Turing Computability PrimeMTM
open PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields

namespace PrimeFinTM2.TM2.Repair

/-! ## Section 1: Pure-Math Foundations (Trace-Splitting & Reciprocal Sugiyama Locator) -/

section PureMath

/-! ### 1.1 Finite-Field Trace & Basis Separation over `AdjoinRoot (natToPolyF2 P)` -/

/-- The `F₂`-linear trace polynomial `Tr_a(X) = ∑_{i < R} (C a * X)^{2^i}` over a field `F`. -/
noncomputable def tracePoly {F : Type*} [CommRing F] (a : F) (R : ℕ) : Polynomial F :=
  ∑ i ∈ Finset.range R, (Polynomial.C a * Polynomial.X) ^ (2 ^ i)

lemma tracePoly_eval {F : Type*} [CommRing F] (a r : F) (R : ℕ) :
    (tracePoly a R).eval r = ∑ i ∈ Finset.range R, (a * r) ^ (2 ^ i) := by
  unfold tracePoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma tracePoly_eval_add {F : Type*} [CommRing F] [CharP F 2] (a r₁ r₂ : F) (R : ℕ) :
    (tracePoly a R).eval (r₁ + r₂) = (tracePoly a R).eval r₁ + (tracePoly a R).eval r₂ := by
  rw [tracePoly_eval, tracePoly_eval, tracePoly_eval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, add_pow_char_pow]

lemma tracePoly_eval_sub {F : Type*} [CommRing F] [CharP F 2] (a r₁ r₂ : F) (R : ℕ) :
    (tracePoly a R).eval (r₁ - r₂) = (tracePoly a R).eval r₁ - (tracePoly a R).eval r₂ := by
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, tracePoly_eval_add]

lemma tracePoly_eval_zero {F : Type*} [CommRing F] (a : F) (R : ℕ) :
    (tracePoly a R).eval 0 = 0 := by
  rw [tracePoly_eval]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_zero, zero_pow (pow_ne_zero i (by decide))]

lemma tracePoly_eval_mul {F : Type*} [CommRing F] (a b r : F) (R : ℕ) :
    (tracePoly (a * b) R).eval r = (tracePoly a R).eval (b * r) := by
  rw [tracePoly_eval, tracePoly_eval]
  refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc]

lemma tracePoly_eval_sum {F : Type*} [CommRing F] [CharP F 2] {ι : Type*}
    (s : Finset ι) (a : F) (g : ι → F) (R : ℕ) :
    (tracePoly a R).eval (∑ j ∈ s, g j) = ∑ j ∈ s, (tracePoly a R).eval (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tracePoly_eval_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, tracePoly_eval_add, ih, Finset.sum_insert hx]

lemma tracePoly_eval_sq_add_self {F : Type*} [CommRing F] [CharP F 2] (a r : F) (R : ℕ)
    (hfix : (a * r) ^ (2 ^ R) = a * r) :
    ((tracePoly a R).eval r) ^ 2 + (tracePoly a R).eval r = 0 := by
  rw [tracePoly_eval]
  have hsq : ∀ n : ℕ, (∑ i ∈ Finset.range n, (a * r) ^ (2 ^ i)) ^ 2 =
      ∑ i ∈ Finset.range n, (a * r) ^ (2 ^ (i + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_pow_char, ih, Finset.sum_range_succ, ← pow_mul,
        ← Nat.pow_succ]
  rw [hsq R]
  cases R with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [pow_zero, pow_one]
    have hsum : (∑ i ∈ Finset.range k, (a * r) ^ (2 ^ (i + 1))) + (a * r) ^ (2 ^ (k + 1)) +
        ((∑ i ∈ Finset.range k, (a * r) ^ (2 ^ (i + 1))) + a * r) =
        ((∑ i ∈ Finset.range k, (a * r) ^ (2 ^ (i + 1))) +
          (∑ i ∈ Finset.range k, (a * r) ^ (2 ^ (i + 1)))) +
        ((a * r) ^ (2 ^ (k + 1)) + a * r) := by ring
    rw [hsum, hfix, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

lemma tracePoly_eval_zero_or_one {F : Type*} [Field F] [CharP F 2] (a r : F) (R : ℕ)
    (hfix : (a * r) ^ (2 ^ R) = a * r) :
    (tracePoly a R).eval r = 0 ∨ (tracePoly a R).eval r = 1 := by
  have h := tracePoly_eval_sq_add_self a r R hfix
  have hfac : (tracePoly a R).eval r * ((tracePoly a R).eval r + 1) = 0 := by
    calc _ = ((tracePoly a R).eval r) ^ 2 + (tracePoly a R).eval r := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · right
    have hsub : (tracePoly a R).eval r - 1 = 0 := by rwa [CharTwo.sub_eq_add]
    exact sub_eq_zero.mp hsub

lemma tracePoly_one_ne_zero {F : Type*} [Field F] {R : ℕ} (hR : 1 ≤ R) :
    tracePoly (1 : F) R ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial F => p.coeff 1) h0
  rw [Polynomial.coeff_zero] at hc
  unfold tracePoly at hc
  rw [Polynomial.finsetSum_coeff] at hc
  have hsum : ∑ i ∈ Finset.range R, ((Polynomial.C (1 : F) * Polynomial.X) ^ (2 ^ i)).coeff 1 = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      simp only [map_one, one_mul, Polynomial.coeff_X_pow]
      have hgt : 1 < 2 ^ i := one_lt_pow₀ (by decide) hi0
      simp [show 1 ≠ 2 ^ i by omega]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hsum] at hc
  exact one_ne_zero hc

lemma tracePoly_one_natDegree_lt {F : Type*} [Field F] (R : ℕ) :
    (tracePoly (1 : F) R).natDegree < 2 ^ R := by
  unfold tracePoly
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_lt]
  refine ⟨pow_pos (by decide) R, fun i hi => ?_⟩
  have hi_lt : i < R := Finset.mem_range.mp hi
  have h1 : ((Polynomial.C (1 : F) * Polynomial.X) ^ (2 ^ i)).natDegree = 2 ^ i := by
    simp
  dsimp only [Function.comp_apply]
  rw [h1]
  exact Nat.pow_lt_pow_right (by decide) hi_lt

/-- On `F = AdjoinRoot (natToPolyF2 P)` for irreducible degree-`R` `P`, every element satisfies
`x^(2^R) = x`. -/
lemma adjoinRoot_pow_two_pow_eq_self {P R : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R) (hR : 1 ≤ R) :
    ∀ x : AdjoinRoot (natToPolyF2 P), x ^ (2 ^ R) = x := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have _ : CharP (AdjoinRoot (natToPolyF2 P)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (natToPolyF2 P))).injective 2
  have hP0 : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hMon : (natToPolyF2 P).Monic := natToPolyF2_monic hP0
  have hdvd : natToPolyF2 P ∣ (Polynomial.X ^ (2 ^ R) - Polynomial.X) := by
    have hr := (rabin_irreducible_iff hMon (by omega)).mp hIrr
    rw [hdeg] at hr
    exact hr.1
  have hroot : (AdjoinRoot.root (natToPolyF2 P)) ^ (2 ^ R) = AdjoinRoot.root (natToPolyF2 P) :=
    dvd_X_pow_sub_X_iff_root_pow.mp hdvd
  exact frobenius_pow_algHom_fixed hroot

/-- Every element of `AdjoinRoot (natToPolyF2 P)` is represented by a `ZMod 2`-linear combination
of `1, α, ..., α^{R-1}` where `α = AdjoinRoot.root (natToPolyF2 P)`. -/
lemma adjoinRoot_exists_basis_sum {P R : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R) (hR : 1 ≤ R)
    (z : AdjoinRoot (natToPolyF2 P)) :
    ∃ c : ℕ → ZMod 2,
      z = ∑ k ∈ Finset.range R,
        (algebraMap (ZMod 2) (AdjoinRoot (natToPolyF2 P)) (c k)) *
          (AdjoinRoot.root (natToPolyF2 P)) ^ k := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  set r := g % natToPolyF2 P
  have hP0 : natToPolyF2 P ≠ 0 := hIrr.ne_zero
  have hr_mk : AdjoinRoot.mk (natToPolyF2 P) r = AdjoinRoot.mk (natToPolyF2 P) g := by
    have hdiv := EuclideanDomain.div_add_mod g (natToPolyF2 P)
    have hsub : g - r = natToPolyF2 P * (g / natToPolyF2 P) := (eq_sub_of_add_eq hdiv).symm
    have h0 : AdjoinRoot.mk (natToPolyF2 P) (g - r) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr ⟨g / natToPolyF2 P, hsub⟩
    rw [map_sub] at h0
    exact (sub_eq_zero.mp h0).symm
  have hr_deg : r.natDegree < R := by
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.natDegree_zero]; omega
    · have hlt := Polynomial.degree_mod_lt g hP0
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hP0, hdeg] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  refine ⟨fun k => r.coeff k, ?_⟩
  rw [← hr_mk, ← AdjoinRoot.aeval_eq]
  conv_lhs => rw [Polynomial.as_sum_range' r R hr_deg]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.aeval_monomial]

/-- **Basis Trace Separation Lemma**: For any nonzero `d ∈ F = AdjoinRoot (natToPolyF2 P)`,
there exists `k < R` such that `Tr_{α^k}(d) ≠ 0`. -/
theorem exists_basis_trace_ne_zero {P R : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R) (hR : 1 ≤ R)
    {d : AdjoinRoot (natToPolyF2 P)} (hd : d ≠ 0) :
    ∃ k < R, (tracePoly ((AdjoinRoot.root (natToPolyF2 P)) ^ k) R).eval d ≠ 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have _ : CharP (AdjoinRoot (natToPolyF2 P)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (natToPolyF2 P))).injective 2
  have hcard_nat : Nat.card (AdjoinRoot (natToPolyF2 P)) = 2 ^ R := by
    rw [adjoinRoot_card_eq hIrr.ne_zero, hdeg]
  have _ : Finite (AdjoinRoot (natToPolyF2 P)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_nat]; positivity)
  let _ : Fintype (AdjoinRoot (natToPolyF2 P)) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot (natToPolyF2 P)) = 2 ^ R := by
    rw [← Nat.card_eq_fintype_card, hcard_nat]
  -- Step 1: `∃ y : AdjoinRoot (natToPolyF2 P), (tracePoly 1 R).eval y ≠ 0`.
  have hy_ex : ∃ y : AdjoinRoot (natToPolyF2 P), (tracePoly (1 : AdjoinRoot (natToPolyF2 P)) R).eval y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hne := tracePoly_one_ne_zero (F := AdjoinRoot (natToPolyF2 P)) hR
    have hdeg_lt := tracePoly_one_natDegree_lt (F := AdjoinRoot (natToPolyF2 P)) R
    have hsub : (Finset.univ : Finset (AdjoinRoot (natToPolyF2 P))) ⊆
        (tracePoly (1 : AdjoinRoot (natToPolyF2 P)) R).roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hall x
    have hle1 : Fintype.card (AdjoinRoot (natToPolyF2 P)) ≤
        (tracePoly (1 : AdjoinRoot (natToPolyF2 P)) R).roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : (tracePoly (1 : AdjoinRoot (natToPolyF2 P)) R).roots.toFinset.card ≤
        (tracePoly (1 : AdjoinRoot (natToPolyF2 P)) R).roots.card := Multiset.toFinset_card_le _
    have hle3 : (tracePoly (1 : AdjoinRoot (natToPolyF2 P)) R).roots.card ≤
        (tracePoly (1 : AdjoinRoot (natToPolyF2 P)) R).natDegree := Polynomial.card_roots' _
    omega
  rcases hy_ex with ⟨y, hy⟩
  -- Step 2: Expand `y * d⁻¹ = ∑_{k < R} c_k α^k`, so `y = ∑_{k < R} c_k (α^k * d)`.
  rcases adjoinRoot_exists_basis_sum hIrr hdeg hR (y * d⁻¹) with ⟨c, hc⟩
  have hy_eq : y = ∑ k ∈ Finset.range R,
      (algebraMap (ZMod 2) (AdjoinRoot (natToPolyF2 P)) (c k)) *
        ((AdjoinRoot.root (natToPolyF2 P)) ^ k * d) := by
    have h1 : y = (y * d⁻¹) * d := by rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
    rw [h1, hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Step 3: Apply `ZMod 2`-linearity of `tracePoly 1 R`.
  rw [hy_eq, tracePoly_eval_sum] at hy
  by_contra hnone
  push Not at hnone
  apply hy
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk_lt : k < R := Finset.mem_range.mp hk
  have hck : c k = 0 ∨ c k = 1 := by
    generalize c k = b; fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hck with h0 | h1
  · rw [h0, map_zero, zero_mul, tracePoly_eval_zero]
  · rw [h1, map_one, one_mul, ← tracePoly_eval_mul, one_mul]
    exact hnone k hk_lt

/-! ### 1.2 Monic Squarefree Products of Linear Factors & Splitting -/

/-- Monic squarefree polynomial `∏_{r ∈ S} (X - C r)` with exact root set `S`. -/
noncomputable def prodLin {F : Type*} [CommRing F] (S : Finset F) : Polynomial F :=
  ∏ r ∈ S, (Polynomial.X - Polynomial.C r)

lemma prodLin_empty {F : Type*} [CommRing F] : prodLin (∅ : Finset F) = 1 := by
  simp [prodLin]

lemma prodLin_singleton {F : Type*} [CommRing F] (r : F) :
    prodLin ({r} : Finset F) = Polynomial.X - Polynomial.C r := by
  simp [prodLin]

lemma prodLin_monic {F : Type*} [CommRing F] (S : Finset F) : (prodLin S).Monic :=
  Polynomial.monic_prod_of_monic S _ fun r _ => Polynomial.monic_X_sub_C r

lemma prodLin_ne_zero {F : Type*} [Field F] (S : Finset F) : prodLin S ≠ 0 :=
  (prodLin_monic S).ne_zero

lemma prodLin_natDegree {F : Type*} [Field F] (S : Finset F) :
    (prodLin S).natDegree = S.card := by
  unfold prodLin
  rw [Polynomial.natDegree_prod S _ (fun r _ => (Polynomial.monic_X_sub_C r).ne_zero)]
  simp

lemma prodLin_eval_eq_zero_iff {F : Type*} [Field F] (S : Finset F) (x : F) :
    (prodLin S).eval x = 0 ↔ x ∈ S := by
  unfold prodLin
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

lemma prodLin_union_disjoint {F : Type*} [CommRing F] [DecidableEq F] {S₀ S₁ : Finset F}
    (hdisj : Disjoint S₀ S₁) :
    prodLin (S₀ ∪ S₁) = prodLin S₀ * prodLin S₁ := by
  unfold prodLin; exact Finset.prod_union hdisj

lemma prodLin_dvd_of_eval_zero {F : Type*} [Field F] (S : Finset F) (g : Polynomial F)
    (heval : ∀ r ∈ S, g.eval r = 0) :
    prodLin S ∣ g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [prodLin]
  | insert r s hr ih =>
    rw [prodLin, Finset.prod_insert hr]
    have h1 : (Polynomial.X - Polynomial.C r) ∣ g :=
      Polynomial.dvd_iff_isRoot.mpr (heval r (Finset.mem_insert_self r s))
    have h2 : prodLin s ∣ g := ih fun x hx => heval x (Finset.mem_insert_of_mem hx)
    have hcop : IsCoprime (Polynomial.X - Polynomial.C r) (prodLin s) := by
      refine IsCoprime.prod_right fun x hx => ?_
      have hirr : Irreducible (Polynomial.X - Polynomial.C r) := Polynomial.irreducible_X_sub_C r
      refine hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hroot : (Polynomial.X - Polynomial.C x).eval r = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
      exact hr (hroot ▸ hx)
    exact hcop.mul_dvd h1 h2

lemma prodLin_isCoprime_of_eval_ne_zero {F : Type*} [Field F] (S : Finset F) (g : Polynomial F)
    (heval : ∀ r ∈ S, g.eval r ≠ 0) :
    IsCoprime (prodLin S) g := by
  unfold prodLin
  refine IsCoprime.prod_left fun r hr => ?_
  have hirr : Irreducible (Polynomial.X - Polynomial.C r) := Polynomial.irreducible_X_sub_C r
  exact hirr.coprime_iff_not_dvd.mpr fun hdvd => heval r hr (Polynomial.dvd_iff_isRoot.mp hdvd)

/-- **Exact Squarefree Splitting Lemma**: If `S` is partitioned into `S₀` (where `g` vanishes)
and `S₁` (where `g` does not vanish), and `h` is ANY monic polynomial that is a common divisor
of `prodLin S` and `t` (with `t % prodLin S = g % prodLin S`) and is divisible by every common
divisor of `prodLin S` and `t`, then `h = prodLin S₀` and `prodLin S / h = prodLin S₁`! -/
theorem prodLin_gcd_eq_filter {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (g t h : Polynomial F)
    (ht : t % prodLin S = g % prodLin S)
    (hMon : h.Monic) (hdvd1 : h ∣ prodLin S) (hdvd2 : h ∣ t)
    (hmax : ∀ d : Polynomial F, d ∣ prodLin S → d ∣ t → d ∣ h) :
    h = prodLin (S.filter (fun r => g.eval r = 0)) ∧
    prodLin S / h = prodLin (S.filter (fun r => g.eval r ≠ 0)) := by
  set S₀ := S.filter (fun r => g.eval r = 0)
  set S₁ := S.filter (fun r => g.eval r ≠ 0)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro r hr0 hr1
    exact (Finset.mem_filter.mp hr1).2 (Finset.mem_filter.mp hr0).2
  have hunion : S₀ ∪ S₁ = S := by
    ext r; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]; tauto
  have hprod : prodLin S = prodLin S₀ * prodLin S₁ := by
    rw [← hunion, prodLin_union_disjoint hdisj]
  -- `prodLin S ∣ (t - g)` from `t % prodLin S = g % prodLin S`.
  have hdvd_tg : prodLin S ∣ (t - g) := by
    have h1 := EuclideanDomain.div_add_mod t (prodLin S)
    have h2 := EuclideanDomain.div_add_mod g (prodLin S)
    refine ⟨t / prodLin S - g / prodLin S, ?_⟩
    linear_combination -h1 + h2 + ht
  -- `prodLin S₀ ∣ g`, hence `prodLin S₀ ∣ t`.
  have hS0_dvd_S : prodLin S₀ ∣ prodLin S := ⟨prodLin S₁, hprod⟩
  have hS0_dvd_g : prodLin S₀ ∣ g := prodLin_dvd_of_eval_zero S₀ g fun r hr => (Finset.mem_filter.mp hr).2
  have hS0_dvd_t : prodLin S₀ ∣ t := by
    have hsub : prodLin S₀ ∣ (t - g) := dvd_trans hS0_dvd_S hdvd_tg
    simpa using dvd_add hsub hS0_dvd_g
  -- Thus `prodLin S₀ ∣ h`.
  have hS0_dvd_h : prodLin S₀ ∣ h := hmax (prodLin S₀) hS0_dvd_S hS0_dvd_t
  -- Conversely, `IsCoprime (prodLin S₁) g`, hence `IsCoprime (prodLin S₁) t`, so `h ∣ prodLin S₀`.
  have hcop_g : IsCoprime (prodLin S₁) g :=
    prodLin_isCoprime_of_eval_ne_zero S₁ g fun r hr => (Finset.mem_filter.mp hr).2
  have hcop_t : IsCoprime (prodLin S₁) t := by
    rcases hdvd_tg with ⟨q, hq⟩
    rcases hcop_g with ⟨u, v, huv⟩
    refine ⟨u - v * (prodLin S₀ * q), v, ?_⟩
    have ht_eq : t = g + prodLin S₀ * prodLin S₁ * q := by
      rw [← hprod]; linear_combination hq
    rw [ht_eq]; linear_combination huv
  have hh_dvd_S0 : h ∣ prodLin S₀ := by
    have hcop_h : IsCoprime (prodLin S₁) h := by
      rcases hcop_t with ⟨u, v, huv⟩
      rcases hdvd2 with ⟨q, rfl⟩
      exact ⟨u, v * q, by linear_combination huv⟩
    have hdvd_prod : h ∣ prodLin S₁ * prodLin S₀ := by rwa [mul_comm, ← hprod]
    exact hcop_h.symm.dvd_of_dvd_mul_left hdvd_prod
  have hh_eq : h = prodLin S₀ :=
    Polynomial.eq_of_monic_of_associated hMon (prodLin_monic S₀) (associated_of_dvd_dvd hh_dvd_S0 hS0_dvd_h)
  refine ⟨hh_eq, ?_⟩
  rw [hh_eq, hprod]
  exact mul_div_cancel_left₀ (prodLin S₁) (prodLin_ne_zero S₀)

/-! ### 1.3 Reciprocal Polynomial & Exact Factorization of `sugiyamaLocator` -/

/-- Bounded-degree reversal `polyRevFin d p = ∑_{i ≤ d} p_i X^{d - i}`. -/
noncomputable def polyRevFin {F : Type*} [CommRing F] (d : ℕ) (p : Polynomial F) : Polynomial F :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)

lemma polyRevFin_coeff {F : Type*} [CommRing F] (d : ℕ) (p : Polynomial F) (j : ℕ) :
    (polyRevFin d p).coeff j = if j ≤ d then p.coeff (d - j) else 0 := by
  unfold polyRevFin
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ d
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single (d - j)]
    · have hsub : d - (d - j) = j := by omega
      simp [hsub]
    · intro i hi hne
      have hi_le : i ≤ d := by have := Finset.mem_range.mp hi; omega
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne' : j ≠ d - i := by omega
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : j ≠ d - i := by omega
    simp [hne]

lemma polyRevFin_C_mul {F : Type*} [CommRing F] (d : ℕ) (c : F) (p : Polynomial F) :
    polyRevFin d (Polynomial.C c * p) = Polynomial.C c * polyRevFin d p := by
  ext j
  rw [polyRevFin_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, polyRevFin_coeff]
  split_ifs <;> simp

lemma polyRevFin_X_pow_mul {F : Type*} [CommRing F] (d m : ℕ) (p : Polynomial F) :
    polyRevFin (d + m) (Polynomial.X ^ m * p) = polyRevFin d p := by
  ext j
  rw [polyRevFin_coeff, polyRevFin_coeff]
  by_cases hj : j ≤ d
  · have hj' : j ≤ d + m := by omega
    simp only [hj, hj', ↓reduceIte]
    have hsub : d + m - j = m + (d - j) := by omega
    rw [hsub, Polynomial.coeff_X_pow_mul']
    simp
  · by_cases hj' : j ≤ d + m
    · simp only [hj, hj', ↓reduceIte]
      have hlt : d + m - j < m := by omega
      rw [Polynomial.coeff_X_pow_mul']
      simp [show ¬ m ≤ d + m - j by omega]
    · simp [hj, hj']

lemma polyRevFin_mul {F : Type*} [CommRing F] {d₁ d₂ : ℕ} {p q : Polynomial F}
    (hp : ∀ i > d₁, p.coeff i = 0) (hq : ∀ i > d₂, q.coeff i = 0) :
    polyRevFin (d₁ + d₂) (p * q) = polyRevFin d₁ p * polyRevFin d₂ q := by
  ext j
  rw [polyRevFin_coeff, Polynomial.coeff_mul]
  by_cases hj : j ≤ d₁ + d₂
  · simp only [hj, ↓reduceIte, Polynomial.coeff_mul]
    -- Reindex `(u, v)` with `u + v = d₁ + d₂ - j` via `(d₁ - u, d₂ - v)` when `u ≤ d₁ ∧ v ≤ d₂`.
    have hsum1 : ∑ x ∈ Finset.antidiagonal (d₁ + d₂ - j), p.coeff x.1 * q.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal (d₁ + d₂ - j)).filter (fun x => x.1 ≤ d₁ ∧ x.2 ≤ d₂),
          p.coeff x.1 * q.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      simp only [Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [hp x.1 h1, zero_mul]
      · rw [hq x.2 h2, mul_zero]
    have hsum2 : ∑ x ∈ Finset.antidiagonal j, (polyRevFin d₁ p).coeff x.1 * (polyRevFin d₂ q).coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal j).filter (fun x : ℕ × ℕ => x.1 ≤ d₁ ∧ x.2 ≤ d₂),
          p.coeff (d₁ - x.1) * q.coeff (d₂ - x.2) := by
      have hsub2 : ∑ x ∈ Finset.antidiagonal j, (polyRevFin d₁ p).coeff x.1 * (polyRevFin d₂ q).coeff x.2 =
          ∑ x ∈ (Finset.antidiagonal j).filter (fun x : ℕ × ℕ => x.1 ≤ d₁ ∧ x.2 ≤ d₂),
            (polyRevFin d₁ p).coeff x.1 * (polyRevFin d₂ q).coeff x.2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
        simp only [Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [polyRevFin_coeff d₁ p x.1, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), zero_mul]
        · rw [polyRevFin_coeff d₂ q x.2, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), mul_zero]
      rw [hsub2]
      refine Finset.sum_congr rfl fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      rw [polyRevFin_coeff, polyRevFin_coeff, ite_eq_left_iff.mpr (fun h => absurd h1 h),
        ite_eq_left_iff.mpr (fun h => absurd h2 h)]
    rw [hsum1, hsum2]
    refine Finset.sum_bij (fun x _ => (d₁ - x.1, d₂ - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hanti, h1, h2⟩
      rw [Finset.mem_antidiagonal] at hanti
      refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_filter.mp hx₁ with ⟨_, h11, h12⟩
      rcases Finset.mem_filter.mp hx₂ with ⟨_, h21, h22⟩
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hanti, h1, h2⟩
      rw [Finset.mem_antidiagonal] at hanti
      refine ⟨(d₁ - y.1, d₂ - y.2), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega),
        by omega, by omega⟩, Prod.ext (by omega) (by omega)⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, h1, h2⟩
      simp [show d₁ - (d₁ - x.1) = x.1 by omega, show d₂ - (d₂ - x.2) = x.2 by omega]
  · simp only [hj, ↓reduceIte, Polynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : x.1 ≤ d₁
    · have h2 : ¬ x.2 ≤ d₂ := by omega
      rw [polyRevFin_coeff d₂ q x.2, ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
    · rw [polyRevFin_coeff d₁ p x.1, ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]

lemma polyRevFin_errorLocator {F : Type*} [Field F] [DecidableEq F] {W₁ : ℕ}
    {ξ : Fin W₁ → F} (hξ_inj : Function.Injective ξ) (hξ_nz : ∀ u, ξ u ≠ 0)
    (S : Finset (Fin W₁)) :
    polyRevFin S.card (errorLocator ξ S) = prodLin (S.image ξ) := by
  induction S using Finset.induction_on with
  | empty =>
    ext j; rw [polyRevFin_coeff]
    simp only [Finset.card_empty, Finset.image_empty, errorLocator, prodLin, Finset.prod_empty,
      Nat.le_zero, Polynomial.coeff_one]
    cases j <;> simp
  | insert u s hu ih =>
    rw [Finset.card_insert_of_notMem hu, Finset.image_insert, prodLin,
      Finset.prod_insert (by intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwu⟩; exact hu (hξ_inj hwu ▸ hw))]
    have hloc : errorLocator ξ (insert u s) = (1 - Polynomial.C (ξ u) * Polynomial.X) * errorLocator ξ s := by
      unfold errorLocator; exact Finset.prod_insert hu
    rw [hloc, Nat.add_comm s.card 1]
    have hmul := polyRevFin_mul (d₁ := 1) (d₂ := s.card)
      (p := 1 - Polynomial.C (ξ u) * Polynomial.X) (q := errorLocator ξ s)
      (fun i hi => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
        have hi0 : i ≠ 0 := by omega
        have hi1 : i ≠ 1 := by omega
        simp [hi0, hi1])
      (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [errorLocator_natDegree hξ_nz s]; omega))
    rw [hmul, ih]
    congr 1
    ext j
    rw [polyRevFin_coeff]
    rcases j with _ | _ | j' <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Over a field, every divisor of `C c * X^k` (with `c ≠ 0`) is of the form `C c' * X^m`
for some `c' ≠ 0` and `m ≤ k`. -/
lemma dvd_C_mul_X_pow_iff {F : Type*} [Field F] {k : ℕ} {c : F} (hc : c ≠ 0)
    {g : Polynomial F} (hdvd : g ∣ Polynomial.C c * Polynomial.X ^ k) :
    ∃ (c' : F) (m : ℕ), c' ≠ 0 ∧ m ≤ k ∧ g = Polynomial.C c' * Polynomial.X ^ m := by
  have hunit : IsUnit (Polynomial.C c) := (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
  have hdvdX : g ∣ Polynomial.X ^ k := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨Polynomial.C c⁻¹ * q, ?_⟩
    have hmul := congrArg (fun p => Polynomial.C c⁻¹ * p) hq
    have hcc : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    calc Polynomial.X ^ k = (Polynomial.C c⁻¹ * Polynomial.C c) * Polynomial.X ^ k := by rw [hcc, one_mul]
      _ = Polynomial.C c⁻¹ * (Polynomial.C c * Polynomial.X ^ k) := by rw [mul_assoc]
      _ = Polynomial.C c⁻¹ * (g * q) := hmul
      _ = g * (Polynomial.C c⁻¹ * q) := by ring
  clear hc hunit hdvd
  induction k generalizing g with
  | zero =>
    rw [pow_zero] at hdvdX
    have hu : IsUnit g := isUnit_of_dvd_one hdvdX
    have hdeg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : g.coeff 0 ≠ 0 := fun h0 => hu.ne_zero (by rw [hC, h0, map_zero])
    exact ⟨g.coeff 0, 0, hc0, le_rfl, by simpa using hC⟩
  | succ k ih =>
    by_cases h0 : g.eval 0 = 0
    · have hXdvd : Polynomial.X ∣ g := by
        simpa using Polynomial.dvd_iff_isRoot.mpr h0
      rcases hXdvd with ⟨g', rfl⟩
      have hdvd' : g' ∣ Polynomial.X ^ k := by
        rcases hdvdX with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hmul : Polynomial.X * Polynomial.X ^ k = Polynomial.X * (g' * q) := by
          rw [← pow_succ', hq, mul_assoc]
        exact mul_left_cancel₀ Polynomial.X_ne_zero hmul
      rcases ih hdvd' with ⟨c', m, hc', hm, rfl⟩
      exact ⟨c', m + 1, hc', by omega, by rw [pow_succ']; ring⟩
    · have hcop : IsCoprime g Polynomial.X := by
        have hirr : Irreducible (Polynomial.X : Polynomial F) := Polynomial.irreducible_X
        refine (hirr.coprime_iff_not_dvd.mpr fun hX => h0 ?_).symm
        rcases hX with ⟨q, rfl⟩
        simp
      have hcopPow : IsCoprime g (Polynomial.X ^ (k + 1)) := hcop.pow_right
      have hu : IsUnit g := by
        rcases hcopPow with ⟨u, v, huv⟩
        rcases hdvdX with ⟨q, hq⟩
        exact isUnit_iff_exists_inv.mpr ⟨u + v * q, by linear_combination huv - v * hq⟩
      have hdeg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : g.coeff 0 ≠ 0 := fun hz => hu.ne_zero (by rw [hC, hz, map_zero])
      exact ⟨g.coeff 0, 0, hc0, Nat.zero_le _, by simpa using hC⟩

-- Replicate the private invariant of `sugiyamaAux` locally so we get the exact
-- polynomial factorization `sugiyamaLocator = C c * X^m * Λ` without editing `KeyEquationDecoderMathematics.lean`.
private structure LocalSugiyamaInv {F : Type*} [Field F] (t : ℕ) (S : Polynomial F)
    (rPrev rCur tPrev tCur : Polynomial F) : Prop where
  dvdPrev : (Polynomial.X : Polynomial F) ^ (2 * t) ∣ (rPrev - tPrev * S)
  dvdCur : (Polynomial.X : Polynomial F) ^ (2 * t) ∣ (rCur - tCur * S)
  detInv : ∃ c : F, c ≠ 0 ∧ tPrev * rCur - tCur * rPrev = Polynomial.C c * Polynomial.X ^ (2 * t)
  rPrev_ne : rPrev ≠ 0
  rPrev_ge : t ≤ rPrev.natDegree
  rCur_lt : rCur = 0 ∨ rCur.natDegree < rPrev.natDegree
  tCur_ne : tCur ≠ 0
  deg_sum : tCur.natDegree + rPrev.natDegree = 2 * t
  tPrev_lt : tPrev = 0 ∨ tPrev.natDegree < tCur.natDegree

private lemma local_sugiyamaAux_spec {F : Type*} [Field F] [DecidableEq F]
    {t : ℕ} {S : Polynomial F} :
    ∀ (fuel : ℕ) (rPrev rCur tPrev tCur : Polynomial F),
      LocalSugiyamaInv t S rPrev rCur tPrev tCur →
      (rCur = 0 ∨ rCur.natDegree < fuel) →
      let res := sugiyamaAux t fuel rPrev rCur tPrev tCur
      (res.1 = 0 ∨ res.1.natDegree < t) ∧
      res.2 ≠ 0 ∧
      res.2.natDegree ≤ t ∧
      (Polynomial.X : Polynomial F) ^ (2 * t) ∣ (res.1 - res.2 * S) ∧
      ∃ (tP rP : Polynomial F) (c : F), c ≠ 0 ∧
        tP * res.1 - res.2 * rP = Polynomial.C c * Polynomial.X ^ (2 * t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rPrev rCur tPrev tCur hInv hfuel
    have hr0 : rCur = 0 := by rcases hfuel with h | h <;> [exact h; omega]
    rcases hInv.detInv with ⟨c, hc, hdet⟩
    dsimp only [sugiyamaAux]
    exact ⟨Or.inl hr0, hInv.tCur_ne, by have := hInv.deg_sum; have := hInv.rPrev_ge; omega,
      hInv.dvdCur, tPrev, rPrev, c, hc, hdet⟩
  | succ f ih =>
    intro rPrev rCur tPrev tCur hInv hfuel
    dsimp only [sugiyamaAux]
    split_ifs with hstop
    · rcases hInv.detInv with ⟨c, hc, hdet⟩
      dsimp only
      exact ⟨hstop, hInv.tCur_ne, by have := hInv.deg_sum; have := hInv.rPrev_ge; omega,
        hInv.dvdCur, tPrev, rPrev, c, hc, hdet⟩
    · push Not at hstop
      rcases hstop with ⟨hrCur_ne, hrCur_ge⟩
      set q := rPrev / rCur
      set rNext := rPrev % rCur
      set tNext := tPrev - q * tCur
      have hrCur_lt_rPrev : rCur.natDegree < rPrev.natDegree :=
        hInv.rCur_lt.resolve_left hrCur_ne
      have hdiv_eq : rCur * q + rNext = rPrev := EuclideanDomain.div_add_mod rPrev rCur
      have hrNext_sub : rNext = rPrev - q * rCur := by linear_combination hdiv_eq
      have hrNext_lt : rNext = 0 ∨ rNext.natDegree < rCur.natDegree := by
        by_cases h0 : rNext = 0
        · exact Or.inl h0
        · right
          have hdeg := Polynomial.degree_mod_lt rPrev hrCur_ne
          rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hrCur_ne] at hdeg
          exact WithBot.coe_lt_coe.mp hdeg
      have hq_ne : q ≠ 0 := by
        intro hq0
        have hrEq : rNext = rPrev := by rw [hrNext_sub, hq0, zero_mul, sub_zero]
        rcases hrNext_lt with h0 | hlt
        · exact hInv.rPrev_ne (hrEq.symm.trans h0)
        · rw [hrEq] at hlt; omega
      have hq_deg : q.natDegree = rPrev.natDegree - rCur.natDegree := by
        have hmul_deg : (rCur * q).natDegree = rCur.natDegree + q.natDegree :=
          Polynomial.natDegree_mul hrCur_ne hq_ne
        have hrPrev_deg : rPrev.natDegree = (rCur * q).natDegree := by
          rw [← hdiv_eq]
          rcases hrNext_lt with h0 | hlt
          · simp [h0]
          · exact Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
        omega
      have hqt_deg : (q * tCur).natDegree = q.natDegree + tCur.natDegree :=
        Polynomial.natDegree_mul hq_ne hInv.tCur_ne
      have hqt_gt_tCur : tCur.natDegree < (q * tCur).natDegree := by
        rw [hqt_deg, hq_deg]; omega
      have htNext_deg : tNext.natDegree = (q * tCur).natDegree := by
        rcases hInv.tPrev_lt with ht0 | htlt
        · simp [tNext, ht0]
        · exact Polynomial.natDegree_sub_eq_right_of_natDegree_lt (lt_trans htlt hqt_gt_tCur)
      have htNext_ne : tNext ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at htNext_deg; omega
      have hdvdNext : (Polynomial.X : Polynomial F) ^ (2 * t) ∣ (rNext - tNext * S) := by
        have hrew : rNext - tNext * S = (rPrev - tPrev * S) - q * (rCur - tCur * S) := by
          rw [hrNext_sub]; dsimp only [tNext]; ring
        rw [hrew]; exact dvd_sub hInv.dvdPrev (dvd_mul_of_dvd_right hInv.dvdCur q)
      have hdetNext : ∃ c : F, c ≠ 0 ∧ tCur * rNext - tNext * rCur = Polynomial.C c * Polynomial.X ^ (2 * t) := by
        rcases hInv.detInv with ⟨c, hc, hdet⟩
        refine ⟨-c, neg_ne_zero.mpr hc, ?_⟩
        have hrew : tCur * rNext - tNext * rCur = -(tPrev * rCur - tCur * rPrev) := by
          rw [hrNext_sub]; dsimp only [tNext]; ring
        rw [hrew, hdet, map_neg]; ring
      refine ih rCur rNext tCur tNext
        { dvdPrev := hInv.dvdCur, dvdCur := hdvdNext, detInv := hdetNext,
          rPrev_ne := hrCur_ne, rPrev_ge := hrCur_ge, rCur_lt := hrNext_lt,
          tCur_ne := htNext_ne,
          deg_sum := by rw [htNext_deg, hqt_deg, hq_deg]; have := hInv.deg_sum; omega,
          tPrev_lt := Or.inr (by rw [htNext_deg]; exact hqt_gt_tCur) } ?_
      rcases hrNext_lt with h0 | hlt
      · exact Or.inl h0
      · right; have hcur_lt : rCur.natDegree < f + 1 := hfuel.resolve_left hrCur_ne; omega

/-- **Exact Factorization of `sugiyamaLocator` for Low-Weight Vectors**:
For `0 < R₃`, injective nonzero `ξ`, and `binWt v ≤ R₃`,
`sugiyamaLocator R₃ (syndromePoly ξ v (2 * R₃)) = C c * X^m * errorLocator ξ (binSupp v)`
for some `c ≠ 0` and `m ≤ R₃` (with `m + binWt v ≤ R₃`). -/
theorem sugiyamaLocator_eq_C_mul_X_pow_mul_errorLocator {F : Type*} [Field F] [DecidableEq F]
    {W₁ R₃ : ℕ} (hR₃ : 0 < R₃) {ξ : Fin W₁ → F} (hξ_inj : Function.Injective ξ)
    (hξ_nz : ∀ u, ξ u ≠ 0) {v : Fin W₁ → ZMod 2} (hw : binWt v ≤ R₃) :
    ∃ (c : F) (m : ℕ), c ≠ 0 ∧ m + binWt v ≤ R₃ ∧
      sugiyamaLocator R₃ (syndromePoly ξ v (2 * R₃)) =
        Polynomial.C c * Polynomial.X ^ m * errorLocator ξ (binSupp v) := by
  set S := syndromePoly ξ v (2 * R₃)
  set supp := binSupp v
  set Λ := errorLocator ξ supp
  set Ω := errorEvaluator ξ supp
  have hS_deg : S.natDegree < 2 * R₃ := syndromePoly_natDegree_lt ξ v (by omega)
  have hInv0 : LocalSugiyamaInv R₃ S (Polynomial.X ^ (2 * R₃)) S 0 1 := {
    dvdPrev := by simp
    dvdCur := by simp
    detInv := ⟨-1, by simp, by simp⟩
    rPrev_ne := pow_ne_zero (2 * R₃) Polynomial.X_ne_zero
    rPrev_ge := by rw [Polynomial.natDegree_X_pow]; omega
    rCur_lt := by rw [Polynomial.natDegree_X_pow]; exact Or.inr hS_deg
    tCur_ne := one_ne_zero
    deg_sum := by simp
    tPrev_lt := Or.inl rfl
  }
  have hres := local_sugiyamaAux_spec (2 * R₃ + 1) (Polynomial.X ^ (2 * R₃)) S 0 1 hInv0 (Or.inr (by omega))
  dsimp only at hres
  set r := (sugiyamaAux R₃ (2 * R₃ + 1) (Polynomial.X ^ (2 * R₃)) S 0 1).1
  set L := (sugiyamaAux R₃ (2 * R₃ + 1) (Polynomial.X ^ (2 * R₃)) S 0 1).2
  rcases hres with ⟨hr_deg, hL_ne, hL_deg, hdvd_rL, tP, rP, c0, hc0_ne, hdet⟩
  have hkey : (Polynomial.X : Polynomial F) ^ (2 * R₃) ∣ (Λ * S - Ω) := syndrome_key_equation ξ v (2 * R₃)
  have hdvd_diff : (Polynomial.X : Polynomial F) ^ (2 * R₃) ∣ (Λ * r - Ω * L) := by
    have hrew : Λ * r - Ω * L = Λ * (r - L * S) + L * (Λ * S - Ω) := by ring
    rw [hrew]; exact dvd_add (dvd_mul_of_dvd_right hdvd_rL Λ) (dvd_mul_of_dvd_right hkey L)
  have hΛ_ne : Λ ≠ 0 := by
    intro h0; have hev : Λ.eval 0 = 1 := errorLocator_eval_zero ξ supp
    rw [h0, Polynomial.eval_zero] at hev; exact zero_ne_one hev
  have hΛ_deg : Λ.natDegree = binWt v := errorLocator_natDegree hξ_nz supp
  have hΩ_deg : Ω.natDegree < R₃ := errorEvaluator_natDegree_lt ξ supp hw hR₃
  have heq_mul : Λ * r = Ω * L := sub_eq_zero.mp (by
    by_contra hne
    have hle1 : (Λ * r).natDegree < 2 * R₃ := by
      rcases hr_deg with hr0 | hlt
      · rw [hr0]; simp; omega
      · exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    have hle2 : (Ω * L).natDegree < 2 * R₃ :=
      lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    have hdiff_lt : (Λ * r - Ω * L).natDegree < 2 * R₃ :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hle1 hle2)
    have hge : 2 * R₃ ≤ (Λ * r - Ω * L).natDegree := by
      have := Polynomial.natDegree_le_of_dvd hdvd_diff hne
      rwa [Polynomial.natDegree_X_pow] at this
    omega)
  have hcop : IsCoprime Ω Λ := error_locator_coprime hξ_inj hξ_nz supp
  rcases hcop.symm.dvd_of_dvd_mul_left ⟨r, heq_mul.symm⟩ with ⟨g, hgL⟩
  have hgr : r = g * Ω := mul_left_cancel₀ hΛ_ne (by rw [heq_mul, hgL]; ring)
  have hg_dvd : g ∣ Polynomial.C c0 * Polynomial.X ^ (2 * R₃) :=
    ⟨tP * Ω - Λ * rP, by rw [← hdet, hgr, hgL]; ring⟩
  rcases dvd_C_mul_X_pow_iff hc0_ne hg_dvd with ⟨c', m, hc'_ne, _, rfl⟩
  have hL_eq : L = Polynomial.C c' * Polynomial.X ^ m * Λ := by rw [hgL]; ring
  have hcm_ne : Polynomial.C c' * Polynomial.X ^ m ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc'_ne) (pow_ne_zero m Polynomial.X_ne_zero)
  have hcm_deg : (Polynomial.C c' * Polynomial.X ^ m).natDegree = m := by
    rw [Polynomial.natDegree_C_mul hc'_ne, Polynomial.natDegree_X_pow]
  have hdeg_eq : L.natDegree = m + binWt v := by
    rw [hL_eq, Polynomial.natDegree_mul hcm_ne hΛ_ne, hcm_deg, hΛ_deg]
  exact ⟨c', m, hc'_ne, by omega, hL_eq⟩


lemma polyOfList_reverse_eq_polyRevFin (P : ℕ) {f : List ℕ} (hf : f ≠ []) :
    polyOfList P f.reverse = polyRevFin (f.length - 1) (polyOfList P f) := by
  induction f with
  | nil => exact absurd rfl hf
  | cons c cs ih =>
    cases cs with
    | nil =>
      ext j
      rw [polyRevFin_coeff]
      simp only [List.reverse_singleton, List.length_singleton, Nat.sub_self, polyOfList_cons,
        List.length_nil, pow_zero, mul_one, polyOfList_nil, add_zero]
      cases j with
      | zero => simp
      | succ j' => simp
    | cons c' cs' =>
      have hne : c' :: cs' ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne
      simp only [List.reverse_cons, List.length_cons, Nat.add_sub_cancel] at ih' ⊢
      rw [polyOfList_append, ih']
      simp only [List.length_singleton, pow_one, polyOfList_cons, List.length_nil, pow_zero,
        mul_one, polyOfList_nil, add_zero]
      ext j
      rw [Polynomial.coeff_add, Polynomial.coeff_C, polyRevFin_coeff]
      cases j with
      | zero =>
        simp only [Polynomial.coeff_mul_X_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, zero_add]
        exact (polyOfList_coeff_top P c (c' :: cs')).symm
      | succ j' =>
        simp only [Polynomial.coeff_mul_X, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          add_zero, polyRevFin_coeff]
        by_cases hj : j' + 1 ≤ cs'.length + 1
        · have hj' : j' ≤ cs'.length := by omega
          simp only [hj, hj', ↓reduceIte]
          have hsub : cs'.length + 1 - (j' + 1) = cs'.length - j' := by omega
          rw [hsub]
          conv_rhs => rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [ite_eq_right_iff.mpr (fun h => by simp at h; omega), mul_zero, zero_add]
        · have hj' : ¬ j' ≤ cs'.length := by omega
          simp only [hj, hj', ↓reduceIte]


end PureMath

/-!
## Section 4: Sugiyama EEA Locator & Monic Reciprocal (`tmSugiyamaLocator`, `tmLocatorToMonicRev`)
-/

section SugiyamaTM

private lemma natEnc_one_length : (natEnc 1).length = 1 := by decide

/-- MSB-first representation of `X^m` (`1 :: replicate m 0`). -/
def xPowList (m : ℕ) : List ℕ := 1 :: List.replicate m 0

lemma xPowList_length (m : ℕ) : (xPowList m).length = m + 1 := by
  simp [xPowList]

lemma xPowList_trimmed (m : ℕ) : PolyTrimmed (xPowList m) := by
  simp [xPowList, PolyTrimmed]

lemma maxBits_replicate_zero (m : ℕ) : maxBits (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, maxBits, natEnc_length_zero, ih]

lemma xPowList_maxBits (m : ℕ) : maxBits (xPowList m) = 1 := by
  simp [xPowList, maxBits, maxBits_replicate_zero, natEnc_one_length]

lemma xPowList_bounded {R₂ : ℕ} (hR₂ : 1 ≤ R₂) (m : ℕ) : PolyBounded R₂ (xPowList m) :=
  maxBits_le_iff.mp (by rw [xPowList_maxBits]; omega)

lemma polyOfList_replicate_zero (P m : ℕ) : polyOfList P (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, polyOfList_cons, mkF_zero, ih]

lemma polyOfList_xPowList (P m : ℕ) :
    polyOfList P (xPowList m) = (Polynomial.X : Polynomial (AdjoinRoot (natToPolyF2 P))) ^ m := by
  simp [xPowList, polyOfList_cons, mkF_one, polyOfList_replicate_zero]

private def xPowStepFn (p : ℕ × List ℕ) : (ℕ × List ℕ) ⊕ List ℕ :=
  if decide (p.1 = 0) then .inr (1 :: p.2) else .inl (p.1 - 1, 0 :: p.2)

private noncomputable def tmXPowStep :
    TM2Spec (pairBitEnc natEnc polyEnc) (sumBitEnc (pairBitEnc natEnc polyEnc) polyEnc) xPowStepFn :=
  let mK := TM2Spec.fst natEnc polyEnc
  let mAcc := TM2Spec.snd natEnc polyEnc
  let mRet := TM2Spec.comp
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc polyEnc) natEnc 1) mAcc) (tmListCons natEnc))
    (tmInr (pairBitEnc natEnc polyEnc) polyEnc)
  let mNext := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp mK tmSub1)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc polyEnc) natEnc 0) mAcc) (tmListCons natEnc)))
    (tmInl (pairBitEnc natEnc polyEnc) polyEnc)
  let mFull := TM2Spec.cond (TM2Spec.comp mK tmIsZero) mRet mNext
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmXPowStep : IsLin tmXPowStep := by
  have hK := isLin_fst natEnc polyEnc
  have hAcc := isLin_snd natEnc polyEnc
  have hRet := isLin_comp (isLin_comp (isLin_pair (isLin_const _ _ 1) hAcc) (isLin_tmListCons natEnc))
    (isLin_inr (pairBitEnc natEnc polyEnc) polyEnc)
  have hNext := isLin_comp
    (isLin_pair (isLin_comp hK isLin_tmSub1)
      (isLin_comp (isLin_pair (isLin_const _ _ 0) hAcc) (isLin_tmListCons natEnc)))
    (isLin_inl (pairBitEnc natEnc polyEnc) polyEnc)
  rcases isLin_cond (isLin_comp hK isLin_tmIsZero) hRet hNext with ⟨c, hc⟩
  exact ⟨c, fun x => hc x⟩

private noncomputable def tmXPowLoop :
    TM2Spec (pairBitEnc natEnc polyEnc) polyEnc (fun p => 1 :: (List.replicate p.1 0 ++ p.2)) :=
  let W : ℕ × List ℕ → ℕ := fun p => 4 * (p.1 + (polyEnc p.2).length + (natEnc p.1).length + 2)
  tmLoopTS
    (fun p => 1 :: (List.replicate p.1 0 ++ p.2))
    tmXPowStep (hasTS_of_isLin (fun _ => ⟨le_rfl, le_rfl⟩) isLin_tmXPowStep)
    (fun p₀ y => y.1 ≤ p₀.1 ∧ (polyEnc y.2).length + 2 * y.1 = (polyEnc p₀.2).length + 2 * p₀.1)
    (fun y => y.1) (fun p₀ => p₀.1 + 1) W W
    (fun _ => ⟨le_rfl, rfl⟩)
    (fun _ => le_rfl)
    (fun p₀ y hy => by
      rcases hy with ⟨hk, hlen⟩
      have hencK : (natEnc y.1).length ≤ (natEnc p₀.1).length := natEnc_length_mono hk
      have hEncY : (pairBitEnc natEnc polyEnc y).length + 1 ≤ W p₀ := by
        rw [pairBitEnc_length]; dsimp only [W]; omega
      refine ⟨hEncY, hEncY, by omega, le_rfl, ?_⟩
      dsimp only [xPowStepFn]
      cases hk0 : y.1 with
      | zero => simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, Nat.add_sub_cancel]
        have hcons : (polyEnc (0 :: y.2)).length = (polyEnc y.2).length + 2 := by
          change (pairBitEnc natEnc polyEnc (0, y.2)).length = (polyEnc y.2).length + 2
          rw [pairBitEnc_length]; simp only [natEnc_length_zero]; omega
        refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
        rw [List.replicate_succ', List.append_assoc, List.singleton_append])

/-- Compiled `TM2Spec` for `xPowList m = 1 :: replicate m 0`. -/
noncomputable def tmXPowList : TM2Spec natEnc polyEnc xPowList :=
  let mFull := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.id natEnc) (tmListNil natEnc natEnc)) tmXPowLoop
  mFull.weaken (fun m => by simp [xPowList])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmXPowList :
    HasTS (fun m => (m + 1) ^ 2) (fun m => m + 1) tmXPowList := by
  have hLoop : HasTS (fun p : ℕ × List ℕ => (p.1 + 1) * (p.1 + (polyEnc p.2).length + (natEnc p.1).length + 2))
      (fun p : ℕ × List ℕ => p.1 + (polyEnc p.2).length + (natEnc p.1).length + 2) tmXPowLoop := by
    unfold tmXPowLoop
    refine hasTS_mono 20 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨2, fun p => by
        have hrep : (polyEnc (List.replicate p.1 0 ++ p.2)).length = 2 * p.1 + (polyEnc p.2).length := by
          induction p.1 with
          | zero => simp
          | succ k ih =>
            simp only [List.replicate_succ, List.cons_append]
            change (pairBitEnc natEnc polyEnc (0, List.replicate k 0 ++ p.2)).length = _
            rw [pairBitEnc_length]; simp only [natEnc_length_zero]; omega
        change (pairBitEnc natEnc polyEnc (1, List.replicate p.1 0 ++ p.2)).length ≤ _
        rw [pairBitEnc_length, natEnc_one_length, hrep, pairBitEnc_length]; omega⟩)
    · intro p
      rw [pairBitEnc_length]
      have h1 : p.1 + (polyEnc p.2).length + (natEnc p.1).length + 2 ≤
          (p.1 + 1) * (p.1 + (polyEnc p.2).length + (natEnc p.1).length + 2) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h2 : (p.1 + 1) * (4 * (p.1 + (polyEnc p.2).length + (natEnc p.1).length + 2) + 1) ≤
          5 * ((p.1 + 1) * (p.1 + (polyEnc p.2).length + (natEnc p.1).length + 2)) := by
        calc _ ≤ (p.1 + 1) * (5 * (p.1 + (polyEnc p.2).length + (natEnc p.1).length + 2)) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 5 * ((p.1 + 1) * (p.1 + (polyEnc p.2).length + (natEnc p.1).length + 2)) := by ring
      omega
    · intro p; rw [pairBitEnc_length]; omega
  have hV : ValidTL natEnc (fun m => 4 * (m + 1) ^ 2) (fun m => 4 * (m + 1)) := fun m => by
    dsimp only
    have hm := natEnc_length_le_self m
    have hsq : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    exact ⟨by omega, by omega⟩
  have hComp := hasTS_comp_gen hV 1
    (fun m => by
      have hm := natEnc_length_le_self m
      simp only [polyEnc, listBitEnc, List.length_nil, add_zero]
      have h : (m + 1) * (m + (natEnc m).length + 2) ≤ 2 * (m + 1) ^ 2 := by
        calc _ ≤ (m + 1) * (2 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (m + 1) ^ 2 := by ring
      omega)
    (fun m => by
      have hm := natEnc_length_le_self m
      simp only [polyEnc, listBitEnc, List.length_nil, add_zero]; omega)
    (hasTS_of_isLin hV (isLin_pair (isLin_id natEnc) (isLin_tmListNil natEnc natEnc))) hLoop
  unfold tmXPowList
  exact hasTS_mono 4 (fun _ => le_rfl) (fun _ => le_rfl) (hasTS_weaken _ hComp)

/-- Bit-level Sugiyama EEA loop over `F_2[x]/(P)[X]` (MSB-first `List ℕ`).
Includes the guard `2 * R₃ + 2 < tNext.length` which never fires on valid Sugiyama runs
(where `tNext.length + rCur.length ≤ 2 * R₃ + 2`), keeping all intermediate sizes unconditionally `O(R₃)`. -/
def fSugiyamaAux (R₂ R₃ P : ℕ) : ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, rCur, _, tCur => (rCur, tCur)
  | fuel + 1, rPrev, rCur, tPrev, tCur =>
    if P = 0 then (rCur, tCur)
    else if rCur.isEmpty then (rCur, tCur)
    else if rCur.length ≤ R₃ then (rCur, tCur)
    else
      let qr := fPolyDivMod rPrev rCur R₂ P
      let tNext := fPolyAdd tPrev (fPolyMul qr.1 tCur P)
      if 2 * R₃ + 2 < tNext.length then (rCur, tCur)
      else fSugiyamaAux R₂ R₃ P fuel rCur qr.2 tCur tNext

/-- Sugiyama error-locator polynomial `L(X)` in MSB-first `List ℕ` form. -/
def fSugiyamaLocator (R₂ R₃ P : ℕ) (S : List ℕ) : List ℕ :=
  let St := fPolyTrim S
  if R₃ = 0 || P = 0 || 2 * R₃ < St.length then []
  else (fSugiyamaAux R₂ R₃ P (2 * R₃ + 1) (xPowList (2 * R₃)) St [] [1]).2

/-- Unconditional structural bounds for `fSugiyamaAux` (valid for ALL `P`, even composite!). -/
lemma fSugiyamaAux_bounds {R₂ R₃ P M : ℕ} (hP : P ≠ 0) (hPM : (natEnc P).length ≤ M) :
    ∀ (fuel : ℕ) (rPrev rCur tPrev tCur : List ℕ),
      PolyTrimmed rPrev → PolyTrimmed rCur → PolyTrimmed tPrev → PolyTrimmed tCur →
      rCur.length < rPrev.length →
      rPrev.length ≤ 2 * R₃ + 1 →
      tPrev.length + rPrev.length ≤ 2 * R₃ + 2 →
      tCur.length + rPrev.length ≤ 2 * R₃ + 2 →
      maxBits rPrev ≤ M → maxBits rCur ≤ M → maxBits tPrev ≤ M → maxBits tCur ≤ M →
      let res := fSugiyamaAux R₂ R₃ P fuel rPrev rCur tPrev tCur
      PolyTrimmed res.1 ∧ PolyTrimmed res.2 ∧
      res.1.length ≤ 2 * R₃ + 1 ∧ res.2.length ≤ 2 * R₃ + 2 ∧
      maxBits res.1 ≤ M ∧ maxBits res.2 ≤ M := by
  intro fuel
  induction fuel with
  | zero =>
    intro rPrev rCur tPrev tCur _ htrC _ htrT hlt hrP _ htC _ hmC _ hmT
    simp only [fSugiyamaAux]
    exact ⟨htrC, htrT, by omega, by omega, hmC, hmT⟩
  | succ f ih =>
    intro rPrev rCur tPrev tCur htrP htrC htrTp htrTc hlt hrP htP htC hmP hmC hmTp hmTc
    unfold fSugiyamaAux; dsimp only; simp only [hP, ↓reduceIte]
    by_cases he : rCur.isEmpty = true
    · simp only [he, ↓reduceIte]; exact ⟨htrC, htrTc, by omega, by omega, hmC, hmTc⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : rCur.length ≤ R₃
      · simp only [hle, ↓reduceIte]; exact ⟨htrC, htrTc, by omega, by omega, hmC, hmTc⟩
      · simp only [hle, ↓reduceIte]
        have hrc_ne : rCur ≠ [] := fun h0 => he (by simp [h0])
        have hrc_tr : fPolyTrim rCur = rCur := fPolyTrim_eq_self_of_trimmed htrC
        have hdm_tr := fPolyDivMod_trimmed rPrev rCur R₂ P
        have hdm_L := fPolyDivMod_length_le rPrev rCur R₂ P
        have hdm_M := fPolyDivMod_maxBits_le rPrev rCur R₂ P
        have hqL : (fPolyDivMod rPrev rCur R₂ P).1.length ≤ rPrev.length - rCur.length + 1 := by
          have := hdm_L.2.2.1 (by rwa [hrc_tr]); rwa [hrc_tr] at this
        have hrL : (fPolyDivMod rPrev rCur R₂ P).2.length < rCur.length := by
          have := hdm_L.2.2.2 hP (by rwa [hrc_tr]); rwa [hrc_tr] at this
        have hprodL : (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P).length + rCur.length ≤ 2 * R₃ + 2 := by
          by_cases hq0 : (fPolyDivMod rPrev rCur R₂ P).1 = []
          · simp [hq0, fPolyMul, fPolyMulLoop]; omega
          · by_cases ht0 : tCur = []
            · rw [ht0]
              have := fPolyMul_length_le (fPolyDivMod rPrev rCur R₂ P).1 [] P
              simp only [List.length_nil, add_zero] at this; omega
            · have := fPolyMul_length_le_sub_one (fPolyDivMod rPrev rCur R₂ P).1 tCur P hq0 ht0; omega
        have hmulM := fPolyMul_maxBits_le (fPolyDivMod rPrev rCur R₂ P).1 tCur P
        have haddTr := fPolyAdd_trimmed tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)
        have haddL := fPolyAdd_length_le tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)
        have haddM := fPolyAdd_maxBits_le tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)
        have htNextL : (fPolyAdd tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)).length +
            rCur.length ≤ 2 * R₃ + 2 := by omega
        have hng : ¬(2 * R₃ + 2 < (fPolyAdd tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)).length) := by omega
        simp only [hng, ↓reduceIte]
        exact ih rCur (fPolyDivMod rPrev rCur R₂ P).2 tCur
          (fPolyAdd tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P))
          htrC hdm_tr.2 htrTc haddTr hrL (by omega) (by omega) htNextL
          hmC (by omega) hmTc (by omega)

/-- Exact bound on `maxBits` of the `t` component alone (independent of `maxBits S`!). -/
lemma fSugiyamaAux_t_maxBits {R₂ R₃ P : ℕ} (hP : P ≠ 0) :
    ∀ (fuel : ℕ) (rPrev rCur tPrev tCur : List ℕ),
      maxBits tPrev ≤ max 1 ((natEnc P).length - 1) →
      maxBits tCur ≤ max 1 ((natEnc P).length - 1) →
      maxBits (fSugiyamaAux R₂ R₃ P fuel rPrev rCur tPrev tCur).2 ≤ max 1 ((natEnc P).length - 1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ htC; exact htC
  | succ f ih =>
    intro rPrev rCur tPrev tCur htP htC
    unfold fSugiyamaAux; dsimp only; simp only [hP, ↓reduceIte]
    split_ifs
    · exact htC
    · exact htC
    · exact htC
    · apply ih
      · exact htC
      · have hm := fPolyMul_maxBits_lt hP (fPolyDivMod rPrev rCur R₂ P).1 tCur
        have ha := fPolyAdd_maxBits_le tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)
        omega

lemma fSugiyamaLocator_bounds (R₂ R₃ P : ℕ) (S : List ℕ) :
    PolyTrimmed (fSugiyamaLocator R₂ R₃ P S) ∧
    (fSugiyamaLocator R₂ R₃ P S).length ≤ 2 * R₃ + 2 ∧
    maxBits (fSugiyamaLocator R₂ R₃ P S) ≤ max 1 (natEnc P).length ∧
    (P ≠ 0 → maxBits (fSugiyamaLocator R₂ R₃ P S) ≤ max 1 ((natEnc P).length - 1)) := by
  unfold fSugiyamaLocator; dsimp only
  by_cases hcond : (decide (R₃ = 0) || decide (P = 0) || decide (2 * R₃ < (fPolyTrim S).length)) = true
  · simp only [hcond, ↓reduceIte]
    exact ⟨trivial, by simp, by simp [maxBits], fun _ => by simp [maxBits]⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hR3 : R₃ ≠ 0 := by intro h0; apply hcond; simp [h0]
    have hP : P ≠ 0 := by intro h0; apply hcond; simp [h0]
    have hSL : (fPolyTrim S).length ≤ 2 * R₃ := by
      by_contra hgt; apply hcond; simp [show 2 * R₃ < (fPolyTrim S).length by omega]
    set M := max (maxBits S) (max 1 (natEnc P).length)
    have hbd := fSugiyamaAux_bounds (R₂ := R₂) (R₃ := R₃) (M := M) hP (by dsimp only [M]; omega)
      (2 * R₃ + 1) (xPowList (2 * R₃)) (fPolyTrim S) [] [1]
      (xPowList_trimmed _) (fPolyTrim_trimmed S) trivial (by simp [PolyTrimmed])
      (by rw [xPowList_length]; omega) (by rw [xPowList_length])
      (by rw [xPowList_length]; simp) (by rw [xPowList_length]; simp; omega)
      (by rw [xPowList_maxBits]; dsimp only [M]; omega)
      (le_trans (fPolyTrim_maxBits_le S) (by dsimp only [M]; omega))
      (by simp [maxBits]) (by simp [maxBits, natEnc_one_length]; dsimp only [M]; omega)
    have htM := fSugiyamaAux_t_maxBits (R₂ := R₂) (R₃ := R₃) hP
      (2 * R₃ + 1) (xPowList (2 * R₃)) (fPolyTrim S) [] [1]
      (by simp [maxBits]) (by simp [maxBits, natEnc_one_length])
    exact ⟨hbd.2.1, hbd.2.2.2.1, by omega, fun _ => htM⟩

/-- Exact algebraic correspondence between `fSugiyamaAux` and `sugiyamaAux`. -/
theorem polyOfList_fSugiyamaAux {P R₂ R₃ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    (fuel : ℕ) (rPrev rCur tPrev tCur : List ℕ)
    (htrP : PolyTrimmed rPrev) (htrC : PolyTrimmed rCur)
    (hbdP : PolyBounded R₂ rPrev) (hbdC : PolyBounded R₂ rCur)
    (hbdTp : PolyBounded R₂ tPrev) (hbdTc : PolyBounded R₂ tCur)
    (hlt : rCur.length < rPrev.length)
    (hrP : rPrev.length ≤ 2 * R₃ + 1)
    (hrTp : tPrev.length + rPrev.length ≤ 2 * R₃ + 2)
    (hrTc : tCur.length + rPrev.length ≤ 2 * R₃ + 2) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    let res := fSugiyamaAux R₂ R₃ P fuel rPrev rCur tPrev tCur
    let ref := sugiyamaAux R₃ fuel (polyOfList P rPrev) (polyOfList P rCur)
      (polyOfList P tPrev) (polyOfList P tCur)
    polyOfList P res.1 = ref.1 ∧ polyOfList P res.2 = ref.2 := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : CharP (AdjoinRoot (natToPolyF2 P)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (natToPolyF2 P))).injective 2
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hPlen : (natEnc P).length = R₂ + 1 := natEnc_length_of_natDegree hP hdeg
  induction fuel generalizing rPrev rCur tPrev tCur with
  | zero => exact ⟨rfl, rfl⟩
  | succ f ih =>
    unfold fSugiyamaAux sugiyamaAux; dsimp only; simp only [hP, ↓reduceIte]
    by_cases he : rCur.isEmpty = true
    · have hrc0 : rCur = [] := List.isEmpty_iff.mp he
      subst hrc0; simp
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hrc_ne : rCur ≠ [] := fun h0 => he (by simp [h0])
      have hpC_ne : polyOfList P rCur ≠ 0 :=
        fun h0 => hrc_ne ((polyOfList_eq_zero_iff_of_trimmed hdeg htrC hbdC).mp h0)
      have hdegC : (polyOfList P rCur).natDegree = rCur.length - 1 := by
        cases hrc : rCur with
        | nil => exact absurd hrc hrc_ne
        | cons c cs =>
          rw [hrc] at htrC hbdC
          have hc0 : 0 < c := Nat.pos_of_ne_zero htrC
          have hclt : c < 2 ^ R₂ := polyBounded_lt_two_pow hbdC c (List.mem_cons_self ..)
          simpa using polyOfList_natDegree_eq (mkF_ne_zero_of_lt hdeg hc0 hclt)
      have hrc_pos : 0 < rCur.length := List.length_pos_iff.mpr hrc_ne
      simp only [hpC_ne]
      by_cases hle : rCur.length ≤ R₃
      · have hlt_deg : (polyOfList P rCur).natDegree < R₃ := by omega
        simp [hle, hlt_deg]
      · have hge_deg : ¬(polyOfList P rCur).natDegree < R₃ := by omega
        simp only [hle, hge_deg, ↓reduceIte]
        have hrc_tr : fPolyTrim rCur = rCur := fPolyTrim_eq_self_of_trimmed htrC
        have hdm_L := fPolyDivMod_length_le rPrev rCur R₂ P
        have hqL : (fPolyDivMod rPrev rCur R₂ P).1.length ≤ rPrev.length - rCur.length + 1 := by
          have := hdm_L.2.2.1 (by rwa [hrc_tr]); rwa [hrc_tr] at this
        have hrL : (fPolyDivMod rPrev rCur R₂ P).2.length < rCur.length := by
          have := hdm_L.2.2.2 hP (by rwa [hrc_tr]); rwa [hrc_tr] at this
        have hprodL : (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P).length + rCur.length ≤ 2 * R₃ + 2 := by
          by_cases hq0 : (fPolyDivMod rPrev rCur R₂ P).1 = []
          · simp [hq0, fPolyMul, fPolyMulLoop]; omega
          · by_cases ht0 : tCur = []
            · rw [ht0]
              have := fPolyMul_length_le (fPolyDivMod rPrev rCur R₂ P).1 [] P
              simp only [List.length_nil, add_zero] at this; omega
            · have := fPolyMul_length_le_sub_one (fPolyDivMod rPrev rCur R₂ P).1 tCur P hq0 ht0; omega
        have haddL := fPolyAdd_length_le tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)
        have htNextL : (fPolyAdd tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)).length +
            rCur.length ≤ 2 * R₃ + 2 := by omega
        have hng : ¬(2 * R₃ + 2 < (fPolyAdd tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)).length) := by omega
        simp only [hng, ↓reduceIte]
        have hdm := polyOfList_fPolyDivMod hIrr hdeg hR₂ rPrev hbdC hpC_ne
        have hdm_tr := fPolyDivMod_trimmed rPrev rCur R₂ P
        have hdm_M := fPolyDivMod_maxBits_lt hP rPrev rCur R₂
        have hr_bd : PolyBounded R₂ (fPolyDivMod rPrev rCur R₂ P).2 :=
          maxBits_le_iff.mp (by have := maxBits_le_iff.mpr hbdP; omega)
        have htNext_bd : PolyBounded R₂ (fPolyAdd tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)) := by
          have hm := fPolyMul_maxBits_lt hP (fPolyDivMod rPrev rCur R₂ P).1 tCur
          have ha := fPolyAdd_maxBits_le tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)
          have htp := maxBits_le_iff.mpr hbdTp
          exact maxBits_le_iff.mp (by omega)
        have hrec := ih rCur (fPolyDivMod rPrev rCur R₂ P).2 tCur
          (fPolyAdd tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P))
          htrC hdm_tr.2 hbdC hr_bd hbdTc htNext_bd hrL (by omega) (by omega) htNextL
        have htNext_eq :
            polyOfList P (fPolyAdd tPrev (fPolyMul (fPolyDivMod rPrev rCur R₂ P).1 tCur P)) =
            polyOfList P tPrev - polyOfList P rPrev / polyOfList P rCur * polyOfList P tCur := by
          rw [polyOfList_fPolyAdd, polyOfList_fPolyMul hP, hdm.1, CharTwo.sub_eq_add]
        rw [hdm.2, htNext_eq] at hrec
        exact hrec

theorem polyOfList_fSugiyamaLocator {P R₂ R₃ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂)
    (hR₂ : 1 ≤ R₂) (hR₃ : 1 ≤ R₃)
    {S : List ℕ} (hS_bd : PolyBounded R₂ S) (hS_len : (fPolyTrim S).length ≤ 2 * R₃) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    polyOfList P (fSugiyamaLocator R₂ R₃ P S) = sugiyamaLocator R₃ (polyOfList P S) := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  unfold fSugiyamaLocator sugiyamaLocator; dsimp only
  have hcond : (decide (R₃ = 0) || decide (P = 0) || decide (2 * R₃ < (fPolyTrim S).length)) = false := by
    have h1 : decide (R₃ = 0) = false := decide_eq_false (by omega)
    have h2 : decide (P = 0) = false := decide_eq_false hP
    have h3 : decide (2 * R₃ < (fPolyTrim S).length) = false := decide_eq_false (by omega)
    simp [h1, h2, h3]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  have hSt_bd : PolyBounded R₂ (fPolyTrim S) :=
    maxBits_le_iff.mp (le_trans (fPolyTrim_maxBits_le S) (maxBits_le_iff.mpr hS_bd))
  have h1_bd : PolyBounded R₂ [1] :=
    maxBits_le_iff.mp (by simp [maxBits, natEnc_one_length]; omega)
  have h := (polyOfList_fSugiyamaAux (R₃ := R₃) hIrr hdeg hR₂ (2 * R₃ + 1)
    (xPowList (2 * R₃)) (fPolyTrim S) [] [1]
    (xPowList_trimmed _) (fPolyTrim_trimmed S) (xPowList_bounded hR₂ _) hSt_bd
    (maxBits_le_iff.mp (by simp [maxBits])) h1_bd
    (by rw [xPowList_length]; omega) (by rw [xPowList_length])
    (by rw [xPowList_length]; simp) (by rw [xPowList_length]; simp; omega)).2
  simp only [polyOfList_xPowList, polyOfList_fPolyTrim, polyOfList_nil, polyOfList_cons,
    List.length_nil, pow_zero, mul_one, add_zero, mkF_one, map_one] at h
  exact h

/-- Strip `X^m`, reverse, normalize monic, and guard `2 ≤ length ≤ R₃ + 1`. -/
def fLocatorToMonicRev (R₂ R₃ P : ℕ) (L : List ℕ) : List ℕ :=
  let H := fPolyMonic (fPolyTrim L.reverse) R₂ P
  if H.length ≤ 1 || R₃ + 1 < H.length then [] else H

lemma fLocatorToMonicRev_bounds (R₂ R₃ P : ℕ) (L : List ℕ) :
    PolyTrimmed (fLocatorToMonicRev R₂ R₃ P L) ∧
    (fLocatorToMonicRev R₂ R₃ P L = [] ∨
      (2 ≤ (fLocatorToMonicRev R₂ R₃ P L).length ∧ (fLocatorToMonicRev R₂ R₃ P L).length ≤ R₃ + 1)) ∧
    maxBits (fLocatorToMonicRev R₂ R₃ P L) ≤ (natEnc P).length ∧
    (P ≠ 0 → maxBits (fLocatorToMonicRev R₂ R₃ P L) ≤ (natEnc P).length - 1) := by
  unfold fLocatorToMonicRev; dsimp only
  set H := fPolyMonic (fPolyTrim L.reverse) R₂ P
  by_cases hc : (decide (H.length ≤ 1) || decide (R₃ + 1 < H.length)) = true
  · simp only [hc, ↓reduceIte]
    exact ⟨trivial, Or.inl trivial, by simp [maxBits], fun _ => by simp [maxBits]⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hgt : 2 ≤ H.length := by
      by_contra h; apply hc; simp [show H.length ≤ 1 by omega]
    have hle : H.length ≤ R₃ + 1 := by
      by_contra h; apply hc; simp [show R₃ + 1 < H.length by omega]
    exact ⟨fPolyMonic_trimmed _ _ _, Or.inr ⟨hgt, hle⟩,
      fPolyMonic_maxBits_le _ _ _, fun hP => fPolyMonic_maxBits_lt hP _ _⟩

/-- **Exact Reciprocal Recovery Theorem**:
For any low-weight nonzero error vector `v` (`1 ≤ binWt v ≤ R₃`), `fLocatorToMonicRev` applied
to `fSugiyamaLocator` recovers the exact monic polynomial `prodLin ((binSupp v).image ξ)`! -/
theorem polyOfList_fLocatorToMonicRev_of_low_weight {P R₂ R₃ W₁ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂)
    (hR₂ : 1 ≤ R₂) (hR₃ : 1 ≤ R₃)
    (ξ : Fin W₁ → AdjoinRoot (natToPolyF2 P))
    (hξ_inj : Function.Injective ξ) (hξ_nz : ∀ u, ξ u ≠ 0)
    (v : Fin W₁ → ZMod 2) (hw_pos : 1 ≤ PrimeMTM.binWt v) (hw : PrimeMTM.binWt v ≤ R₃)
    {S : List ℕ} (hS_bd : PolyBounded R₂ S) (hS_len : (fPolyTrim S).length ≤ 2 * R₃)
    (hS_eq : let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
      polyOfList P S = syndromePoly ξ v (2 * R₃)) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    let L := fSugiyamaLocator R₂ R₃ P S
    let H := fLocatorToMonicRev R₂ R₃ P L
    polyOfList P H = prodLin ((PrimeMTM.binSupp v).image ξ) ∧
    PolyTrimmed H ∧ PolyBounded R₂ H ∧
    2 ≤ H.length ∧ H.length = PrimeMTM.binWt v + 1 := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hPlen : (natEnc P).length = R₂ + 1 := natEnc_length_of_natDegree hP hdeg
  set L := fSugiyamaLocator R₂ R₃ P S
  have hL_bd_all := fSugiyamaLocator_bounds R₂ R₃ P S
  have hL_tr : PolyTrimmed L := hL_bd_all.1
  have hL_bd : PolyBounded R₂ L := maxBits_le_iff.mp (by
    have := hL_bd_all.2.2.2 hP; dsimp only [L]; omega)
  have hL_alg : polyOfList P L = sugiyamaLocator R₃ (syndromePoly ξ v (2 * R₃)) := by
    rw [← hS_eq]; exact polyOfList_fSugiyamaLocator hIrr hdeg hR₂ hR₃ hS_bd hS_len
  rcases sugiyamaLocator_eq_C_mul_X_pow_mul_errorLocator (by omega : 0 < R₃) hξ_inj hξ_nz hw with
    ⟨c', m, hc'_ne, _, hL_fac⟩
  rw [← hL_alg] at hL_fac
  have hΛ_ne : PrimeMTM.errorLocator ξ (PrimeMTM.binSupp v) ≠ 0 := by
    intro h0
    have hev := PrimeMTM.errorLocator_eval_zero ξ (PrimeMTM.binSupp v)
    rw [h0, Polynomial.eval_zero] at hev; exact zero_ne_one hev
  have hL_pne : polyOfList P L ≠ 0 := by
    rw [hL_fac]
    exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hc'_ne) (pow_ne_zero m Polynomial.X_ne_zero)) hΛ_ne
  have hL_deg : (polyOfList P L).natDegree = m + PrimeMTM.binWt v := by
    rw [hL_fac, Polynomial.natDegree_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hc'_ne) (pow_ne_zero m Polynomial.X_ne_zero)) hΛ_ne,
      Polynomial.natDegree_C_mul hc'_ne, Polynomial.natDegree_X_pow,
      PrimeMTM.errorLocator_natDegree hξ_nz]
    rfl
  have hL_ne : L ≠ [] := fun h0 => hL_pne (by rw [h0]; rfl)
  have hL_len_eq : L.length - 1 = m + PrimeMTM.binWt v := by
    cases hL : L with
    | nil => exact absurd hL hL_ne
    | cons l0 ls =>
      rw [hL] at hL_tr hL_bd hL_deg
      have hl0_pos : 0 < l0 := Nat.pos_of_ne_zero hL_tr
      have hl0_lt : l0 < 2 ^ R₂ := polyBounded_lt_two_pow hL_bd l0 (List.mem_cons_self ..)
      have hdegL := polyOfList_natDegree_eq (cs := ls) (mkF_ne_zero_of_lt hdeg hl0_pos hl0_lt)
      simp only [List.length_cons, Nat.add_sub_cancel]
      omega
  have hrev_eq : polyOfList P (fPolyTrim L.reverse) =
      Polynomial.C c' * prodLin ((PrimeMTM.binSupp v).image ξ) := by
    rw [polyOfList_fPolyTrim, polyOfList_reverse_eq_polyRevFin P hL_ne, hL_len_eq, hL_fac,
      mul_assoc, polyRevFin_C_mul, add_comm m (PrimeMTM.binWt v), polyRevFin_X_pow_mul,
      PrimeMTM.binWt, polyRevFin_errorLocator hξ_inj hξ_nz (PrimeMTM.binSupp v)]
  have hrev_bd : PolyBounded R₂ (fPolyTrim L.reverse) := by
    have h1 := fPolyTrim_maxBits_le L.reverse
    have h2 : maxBits L.reverse = maxBits L := by
      -- Prove via List.mem equivalence:
      have hle1 : maxBits L.reverse ≤ maxBits L := maxBits_le_iff.mpr fun a ha =>
        (maxBits_le_iff.mp le_rfl) a (List.mem_reverse.mp ha)
      have hle2 : maxBits L ≤ maxBits L.reverse := maxBits_le_iff.mpr fun a ha =>
        (maxBits_le_iff.mp le_rfl) a (List.mem_reverse.mpr ha)
      omega
    exact maxBits_le_iff.mp (by have := maxBits_le_iff.mpr hL_bd; omega)
  set H₀ := fPolyMonic (fPolyTrim L.reverse) R₂ P
  have hH0_eq : polyOfList P H₀ = prodLin ((PrimeMTM.binSupp v).image ξ) := by
    have hne : polyOfList P (fPolyTrim L.reverse) ≠ 0 := by
      rw [hrev_eq]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc'_ne) (prodLin_ne_zero _)
    have hm := polyOfList_fPolyMonic hIrr hdeg hR₂ hrev_bd
    simp only [hne, ↓reduceIte] at hm
    have hlc : (polyOfList P (fPolyTrim L.reverse)).leadingCoeff = c' := by
      rw [hrev_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (prodLin_monic _).leadingCoeff, mul_one]
    rw [hm, hlc, hrev_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc'_ne, map_one, one_mul]
  have hH0_tr : PolyTrimmed H₀ := fPolyMonic_trimmed _ _ _
  have hH0_bd : PolyBounded R₂ H₀ :=
    maxBits_le_iff.mp (by have := fPolyMonic_maxBits_lt hP (fPolyTrim L.reverse) R₂; dsimp only [H₀]; omega)
  have hH0_ne : H₀ ≠ [] := fun h0 => prodLin_ne_zero _ (by rw [← hH0_eq, h0]; rfl)
  have hH0_deg : (polyOfList P H₀).natDegree = PrimeMTM.binWt v := by
    rw [hH0_eq, prodLin_natDegree, Finset.card_image_of_injective _ hξ_inj]
    rfl
  have hH0_len : H₀.length = PrimeMTM.binWt v + 1 := by
    cases hH : H₀ with
    | nil => exact absurd hH hH0_ne
    | cons h0 hs =>
      rw [hH] at hH0_tr hH0_bd hH0_deg
      have hh0_pos : 0 < h0 := Nat.pos_of_ne_zero hH0_tr
      have hh0_lt : h0 < 2 ^ R₂ := polyBounded_lt_two_pow hH0_bd h0 (List.mem_cons_self ..)
      have hd := polyOfList_natDegree_eq (cs := hs) (mkF_ne_zero_of_lt hdeg hh0_pos hh0_lt)
      simp only [List.length_cons]
      omega
  have hguard : (decide (H₀.length ≤ 1) || decide (R₃ + 1 < H₀.length)) = false := by
    have h1 : decide (H₀.length ≤ 1) = false := decide_eq_false (by omega)
    have h2 : decide (R₃ + 1 < H₀.length) = false := decide_eq_false (by omega)
    simp [h1, h2]
  have hH_eq : fLocatorToMonicRev R₂ R₃ P L = H₀ := by
    unfold fLocatorToMonicRev; dsimp only; simp [H₀, hguard]
  dsimp only
  rw [hH_eq]
  exact ⟨hH0_eq, hH0_tr, hH0_bd, by omega, hH0_len⟩

/-! ### 4.1 `TM2Spec` Compilation of `tmSugiyamaLocator` and `tmLocatorToMonicRev` -/

private abbrev sugStateEnc :
    ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc)
    (pairBitEnc natEnc (pairBitEnc (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)))

private def fSugiyamaStepFn
    (x : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) :
    (((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) ⊕ (List ℕ × List ℕ) :=
  let R₂ := x.1.1.1; let P := x.1.1.2; let R₃ := x.1.2
  let fuel := x.2.1
  let rPrev := x.2.2.1.1; let rCur := x.2.2.1.2
  let tPrev := x.2.2.2.1; let tCur := x.2.2.2.2
  if decide (fuel = 0) then .inr (rCur, tCur)
  else if decide (P = 0) then .inr (rCur, tCur)
  else if rCur.isEmpty then .inr (rCur, tCur)
  else if decide (rCur.length ≤ R₃) then .inr (rCur, tCur)
  else
    let qr := fPolyDivMod rPrev rCur R₂ P
    let tNext := fPolyAdd tPrev (fPolyMul qr.1 tCur P)
    if decide (2 * R₃ + 1 + 1 < tNext.length) then .inr (rCur, tCur)
    else .inl (x.1, (fuel - 1, ((rCur, qr.2), (tCur, tNext))))

private def fSugiyamaStepCoreFn
    (x : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) :
    (((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) × (List ℕ × List ℕ) :=
  let qr := fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2
  (x, (qr.2, fPolyAdd x.2.2.2.1 (fPolyMul qr.1 x.2.2.2.2 x.1.1.2)))

private noncomputable def tmSugiyamaStepCore :
    TM2Spec sugStateEnc (pairBitEnc sugStateEnc (pairBitEnc polyEnc polyEnc)) fSugiyamaStepCoreFn :=
  let eCfg := pairBitEnc nat2Enc natEnc
  let ePol4 := pairBitEnc (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)
  let mCfg := TM2Spec.fst eCfg (pairBitEnc natEnc ePol4)
  let mRP := TM2Spec.comp mCfg (TM2Spec.fst nat2Enc natEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mRest := TM2Spec.snd eCfg (pairBitEnc natEnc ePol4)
  let mPol4 := TM2Spec.comp mRest (TM2Spec.snd natEnc ePol4)
  let mRPair := TM2Spec.comp mPol4 (TM2Spec.fst (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc))
  let mTPair := TM2Spec.comp mPol4 (TM2Spec.snd (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc))
  let mRPrev := TM2Spec.comp mRPair (TM2Spec.fst polyEnc polyEnc)
  let mRCur := TM2Spec.comp mRPair (TM2Spec.snd polyEnc polyEnc)
  let mTPrev := TM2Spec.comp mTPair (TM2Spec.fst polyEnc polyEnc)
  let mTCur := TM2Spec.comp mTPair (TM2Spec.snd polyEnc polyEnc)
  let mQR := TM2Spec.comp (TM2Spec.pair mRP (TM2Spec.pair mRPrev mRCur)) tmFPolyDivMod
  let mQ := TM2Spec.comp mQR (TM2Spec.fst polyEnc polyEnc)
  let mRem := TM2Spec.comp mQR (TM2Spec.snd polyEnc polyEnc)
  let mProd := TM2Spec.comp (TM2Spec.pair mP (TM2Spec.pair mQ mTCur)) tmFPolyMul
  let mTNext := TM2Spec.comp (TM2Spec.pair mTPrev mProd) tmFPolyAdd
  let mFull := TM2Spec.pair (TM2Spec.id sugStateEnc) (TM2Spec.pair mRem mTNext)
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private def fSugiyamaStepCheckFn
    (p : (((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) × (List ℕ × List ℕ)) :
    (((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) ⊕ (List ℕ × List ℕ) :=
  if decide (2 * p.1.1.2 + 1 + 1 < p.2.2.length) then .inr (p.1.2.2.1.2, p.1.2.2.2.2)
  else .inl (p.1.1, (p.1.2.1 - 1, ((p.1.2.2.1.2, p.2.1), (p.1.2.2.2.2, p.2.2))))

private noncomputable def tmSugiyamaStepCheck :
    TM2Spec (pairBitEnc sugStateEnc (pairBitEnc polyEnc polyEnc))
      (sumBitEnc sugStateEnc (pairBitEnc polyEnc polyEnc)) fSugiyamaStepCheckFn :=
  let eCfg := pairBitEnc nat2Enc natEnc
  let ePol4 := pairBitEnc (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)
  let mX := TM2Spec.fst sugStateEnc (pairBitEnc polyEnc polyEnc)
  let mRT := TM2Spec.snd sugStateEnc (pairBitEnc polyEnc polyEnc)
  let mRem := TM2Spec.comp mRT (TM2Spec.fst polyEnc polyEnc)
  let mTNext := TM2Spec.comp mRT (TM2Spec.snd polyEnc polyEnc)
  let mCfg := TM2Spec.comp mX (TM2Spec.fst eCfg (pairBitEnc natEnc ePol4))
  let mR₃ := TM2Spec.comp mCfg (TM2Spec.snd nat2Enc natEnc)
  let mRest := TM2Spec.comp mX (TM2Spec.snd eCfg (pairBitEnc natEnc ePol4))
  let mFuel := TM2Spec.comp mRest (TM2Spec.fst natEnc ePol4)
  let mPol4 := TM2Spec.comp mRest (TM2Spec.snd natEnc ePol4)
  let mRCur := TM2Spec.comp (TM2Spec.comp mPol4 (TM2Spec.fst (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)))
    (TM2Spec.snd polyEnc polyEnc)
  let mTCur := TM2Spec.comp (TM2Spec.comp mPol4 (TM2Spec.snd (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)))
    (TM2Spec.snd polyEnc polyEnc)
  let mLim := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mR₃ tmNatShiftL1) tmAdd1) tmAdd1
  let mLenTNext := TM2Spec.comp mTNext (tmListLen natEnc 0 rfl)
  let mRet := TM2Spec.comp (TM2Spec.pair mRCur mTCur) (tmInr sugStateEnc (pairBitEnc polyEnc polyEnc))
  let mNext := TM2Spec.comp
    (TM2Spec.pair mCfg (TM2Spec.pair (TM2Spec.comp mFuel tmSub1)
      (TM2Spec.pair (TM2Spec.pair mRCur mRem) (TM2Spec.pair mTCur mTNext))))
    (tmInl sugStateEnc (pairBitEnc polyEnc polyEnc))
  let mFull := TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mLim mLenTNext) tmNatLt) mRet mNext
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmSugiyamaStep :
    TM2Spec sugStateEnc (sumBitEnc sugStateEnc (pairBitEnc polyEnc polyEnc)) fSugiyamaStepFn :=
  let eCfg := pairBitEnc nat2Enc natEnc
  let ePol4 := pairBitEnc (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)
  let mCfg := TM2Spec.fst eCfg (pairBitEnc natEnc ePol4)
  let mRP := TM2Spec.comp mCfg (TM2Spec.fst nat2Enc natEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mR₃ := TM2Spec.comp mCfg (TM2Spec.snd nat2Enc natEnc)
  let mRest := TM2Spec.snd eCfg (pairBitEnc natEnc ePol4)
  let mFuel := TM2Spec.comp mRest (TM2Spec.fst natEnc ePol4)
  let mPol4 := TM2Spec.comp mRest (TM2Spec.snd natEnc ePol4)
  let mRPair := TM2Spec.comp mPol4 (TM2Spec.fst (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc))
  let mTPair := TM2Spec.comp mPol4 (TM2Spec.snd (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc))
  let mRCur := TM2Spec.comp mRPair (TM2Spec.snd polyEnc polyEnc)
  let mTCur := TM2Spec.comp mTPair (TM2Spec.snd polyEnc polyEnc)
  let mRet := TM2Spec.comp (TM2Spec.pair mRCur mTCur) (tmInr sugStateEnc (pairBitEnc polyEnc polyEnc))
  let mLenRCur := TM2Spec.comp mRCur (tmListLen natEnc 0 rfl)
  let mStepInner := TM2Spec.comp tmSugiyamaStepCore tmSugiyamaStepCheck
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mFuel tmIsZero) mRet
      (TM2Spec.cond (TM2Spec.comp mP tmIsZero) mRet
        (TM2Spec.cond (TM2Spec.comp mRCur (tmListIsNil natEnc)) mRet
          (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mLenRCur mR₃) tmNatLe) mRet mStepInner)))
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmSugiyamaStepCheck :
    HasTS
      (fun p : (((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) × (List ℕ × List ℕ) =>
        (p.2.2.length + 1) * ((polyEnc p.2.2).length + 1) +
          (pairBitEnc sugStateEnc (pairBitEnc polyEnc polyEnc) p).length + 1)
      (fun p : (((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) × (List ℕ × List ℕ) =>
        (pairBitEnc sugStateEnc (pairBitEnc polyEnc polyEnc) p).length + 1)
      tmSugiyamaStepCheck := by
  let eIn := pairBitEnc sugStateEnc (pairBitEnc polyEnc polyEnc)
  let T : _ → ℕ := fun p => (p.2.2.length + 1) * ((polyEnc p.2.2).length + 1) + (eIn p).length + 1
  let L : _ → ℕ := fun p => (eIn p).length + 1
  have hV : ValidTL eIn T L := fun p => ⟨le_rfl, by dsimp only [T, L]; omega⟩
  let eCfg := pairBitEnc nat2Enc natEnc
  let ePol4 := pairBitEnc (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)
  have hX : IsLin (TM2Spec.fst sugStateEnc (pairBitEnc polyEnc polyEnc)) := isLin_fst _ _
  have hRT : IsLin (TM2Spec.snd sugStateEnc (pairBitEnc polyEnc polyEnc)) := isLin_snd _ _
  have hRem := isLin_comp hRT (isLin_fst polyEnc polyEnc)
  have hTNext := isLin_comp hRT (isLin_snd polyEnc polyEnc)
  have hCfg := isLin_comp hX (isLin_fst eCfg (pairBitEnc natEnc ePol4))
  have hR₃ := isLin_comp hCfg (isLin_snd nat2Enc natEnc)
  have hRest := isLin_comp hX (isLin_snd eCfg (pairBitEnc natEnc ePol4))
  have hFuel := isLin_comp hRest (isLin_fst natEnc ePol4)
  have hPol4 := isLin_comp hRest (isLin_snd natEnc ePol4)
  have hRCur := isLin_comp (isLin_comp hPol4 (isLin_fst (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)))
    (isLin_snd polyEnc polyEnc)
  have hTCur := isLin_comp (isLin_comp hPol4 (isLin_snd (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)))
    (isLin_snd polyEnc polyEnc)
  have hLim := hasTS_of_isLin hV
    (isLin_comp (isLin_comp (isLin_comp hR₃ isLin_tmNatShiftL1) isLin_tmAdd1) isLin_tmAdd1)
  have hLenTNext := hasTS_comp_gen hV 1
    (fun p => by dsimp only [T, polyEnc]; omega)
    (fun p => by
      dsimp only [L, eIn]
      rw [pairBitEnc_length sugStateEnc, pairBitEnc_length polyEnc]
      dsimp only [polyEnc]; omega)
    (hasTS_of_isLin hV hTNext) (hasTS_tmListLen natEnc 0 rfl)
  have hRet := hasTS_of_isLin hV
    (isLin_comp (isLin_pair hRCur hTCur) (isLin_inr sugStateEnc (pairBitEnc polyEnc polyEnc)))
  have hNext := hasTS_of_isLin hV
    (isLin_comp (isLin_pair hCfg (isLin_pair (isLin_comp hFuel isLin_tmSub1)
      (isLin_pair (isLin_pair hRCur hRem) (isLin_pair hTCur hTNext))))
      (isLin_inl sugStateEnc (pairBitEnc polyEnc polyEnc)))
  unfold tmSugiyamaStepCheck
  exact hasTS_weaken _
    (hasTS_cond hV (hasTS_comp_lin hV (hasTS_pair hV hLim hLenTNext) isLin_tmNatLt) hRet hNext)

private lemma hasTS_tmSugiyamaStepCore :
    HasTS
      (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
        let D := x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
        let M := maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
          (natEnc x.1.1.2).length + 1
        (x.1.1.1 + 1) * (M ^ 2 + (natEnc x.1.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M +
          (natEnc x.1.2).length + (natEnc x.2.1).length)
      (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
        let D := x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
        let M := maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
          (natEnc x.1.1.2).length + 1
        D * M + (natEnc x.1.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length)
      tmSugiyamaStepCore := by
  let D : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
  let M : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
      (natEnc x.1.1.2).length + 1
  let T : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x +
      (natEnc x.1.2).length + (natEnc x.2.1).length
  let L : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    D x * M x + (natEnc x.1.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length
  have hEncDM : ∀ x, (sugStateEnc x).length + 1 ≤ 80 * L x := fun x => by
    dsimp only [L, D, M, sugStateEnc]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hRP_E : (polyEnc x.2.2.1.1).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.1.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hRC_E : (polyEnc x.2.2.1.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.1.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hTP_E : (polyEnc x.2.2.2.1).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hTC_E : (polyEnc x.2.2.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length,
      pairBitEnc_length, pairBitEnc_length]
    dsimp only [D, M] at h1 hRP_E hRC_E hTP_E hTC_E hP ⊢
    clear * - h1 hRP_E hRC_E hTP_E hTC_E hP; omega
  have hV : ValidTL sugStateEnc (fun x => 80 * T x) (fun x => 80 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  let eCfg := pairBitEnc nat2Enc natEnc
  let ePol4 := pairBitEnc (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)
  have hCfg : IsLin (TM2Spec.fst eCfg (pairBitEnc natEnc ePol4)) := isLin_fst _ _
  have hRP := isLin_comp hCfg (isLin_fst nat2Enc natEnc)
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hRest : IsLin (TM2Spec.snd eCfg (pairBitEnc natEnc ePol4)) := isLin_snd _ _
  have hPol4 := isLin_comp hRest (isLin_snd natEnc ePol4)
  have hRPair := isLin_comp hPol4 (isLin_fst (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc))
  have hTPair := isLin_comp hPol4 (isLin_snd (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc))
  have hRPrev := isLin_comp hRPair (isLin_fst polyEnc polyEnc)
  have hRCur := isLin_comp hRPair (isLin_snd polyEnc polyEnc)
  have hTPrev := isLin_comp hTPair (isLin_fst polyEnc polyEnc)
  have hTCur := isLin_comp hTPair (isLin_snd polyEnc polyEnc)
  have hQR := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hD : x.2.2.1.1.length + x.2.2.1.2.length + 1 ≤ D x := by dsimp only [D]; omega
      have hM : maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + (natEnc x.1.1.2).length + 1 ≤ M x := by dsimp only [M]; omega
      have h1 := Nat.mul_le_mul_left (x.1.1.1 + 1) (by have := Nat.pow_le_pow_left hM 2; omega :
        (maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + (natEnc x.1.1.2).length + 1) ^ 2 + (natEnc x.1.1.1).length + 1 ≤
          M x ^ 2 + (natEnc x.1.1.1).length + 1)
      have h2 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hM 2)
      have h3 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 3) hM
      dsimp only [D, M] at h1 h2 h3 ⊢; clear * - h1 h2 h3; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hm := Nat.mul_le_mul
        (by dsimp only [D]; omega : x.2.2.1.1.length + x.2.2.1.2.length + 1 ≤ D x)
        (by dsimp only [M]; omega : maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + (natEnc x.1.1.2).length + 1 ≤ M x)
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_pair hV (hasTS_of_isLin hV hRPrev) (hasTS_of_isLin hV hRCur)))
    hasTS_tmFPolyDivMod
  have hQ := hasTS_comp_lin hV hQR (isLin_fst polyEnc polyEnc)
  have hRem := hasTS_comp_lin hV hQR (isLin_snd polyEnc polyEnc)
  have hProd := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [T, D, M]
      have hqL := (fPolyDivMod_length_le x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1
      have hqM := (fPolyDivMod_maxBits_le x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1
      have hD : (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1.length + x.2.2.2.2.length + 1 ≤ D x := by
        dsimp only [D]; omega
      have hM : maxBits (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 + maxBits x.2.2.2.2 +
          (natEnc x.1.1.2).length + 1 ≤ 2 * M x := by dsimp only [M]; omega
      have h2 : ((fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1.length + x.2.2.2.2.length + 1) ^ 2 *
          (maxBits (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 + maxBits x.2.2.2.2 +
            (natEnc x.1.1.2).length + 1) ^ 2 ≤ 4 * (D x ^ 2 * M x ^ 2) := by
        calc _ ≤ D x ^ 2 * (2 * M x) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hM 2)
          _ = 4 * (D x ^ 2 * M x ^ 2) := by ring
      have h3 : ((fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1.length + x.2.2.2.2.length + 1) ^ 3 *
          (maxBits (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 + maxBits x.2.2.2.2 +
            (natEnc x.1.1.2).length + 1) ≤ 2 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 3 * (2 * M x) := Nat.mul_le_mul (Nat.pow_le_pow_left hD 3) hM
          _ = 2 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at h2 h3 ⊢; clear * - h2 h3; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hqL := (fPolyDivMod_length_le x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1
      have hqM := (fPolyDivMod_maxBits_le x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1
      have hD : (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1.length + x.2.2.2.2.length + 1 ≤ D x := by
        dsimp only [D]; omega
      have hM : maxBits (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 + maxBits x.2.2.2.2 +
          (natEnc x.1.1.2).length + 1 ≤ 2 * M x := by dsimp only [M]; omega
      have hm : ((fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1.length + x.2.2.2.2.length + 1) *
          (maxBits (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 + maxBits x.2.2.2.2 +
            (natEnc x.1.1.2).length + 1) ≤ 2 * (D x * M x) := by
        calc _ ≤ D x * (2 * M x) := Nat.mul_le_mul hD hM
          _ = 2 * (D x * M x) := by ring
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hP) (hasTS_pair hV hQ (hasTS_of_isLin hV hTCur))) hasTS_tmFPolyMul
  have hTNext := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [T, D, M]
      have hqL := (fPolyDivMod_length_le x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1
      have hmL := fPolyMul_length_le (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2
      have hmM := fPolyMul_maxBits_le (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2
      set p := fPolyMul (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hpE : (polyEnc p).length ≤ 2 * (D x * M x) := by
        calc _ ≤ p.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      have htpE : (polyEnc x.2.2.2.1).length ≤ 2 * (D x * M x) := by
        calc _ ≤ x.2.2.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      have hDsum : x.2.2.2.1.length + p.length + 1 ≤ 2 * D x ^ 2 := by
        have hDsq : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        dsimp only [D] at hDsq ⊢; omega
      have hmul : (x.2.2.2.1.length + p.length + 1) * ((polyEnc x.2.2.2.1).length + (polyEnc p).length + 1) ≤
          10 * (D x ^ 3 * M x) := by
        calc _ ≤ (2 * D x ^ 2) * (5 * (D x * M x)) := Nat.mul_le_mul hDsum (by clear * - hpE htpE h1; omega)
          _ = 10 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hqL := (fPolyDivMod_length_le x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1
      have hmL := fPolyMul_length_le (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2
      have hmM := fPolyMul_maxBits_le (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2
      set p := fPolyMul (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hpE : (polyEnc p).length ≤ 2 * (D x * M x) := by
        calc _ ≤ p.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      have htpE : (polyEnc x.2.2.2.1).length ≤ 2 * (D x * M x) := by
        calc _ ≤ x.2.2.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      dsimp only [D, M] at hpE htpE h1 ⊢; clear * - hpE htpE h1; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hTPrev) hProd) hasTS_tmFPolyAdd
  unfold tmSugiyamaStepCore
  exact hasTS_mono 80 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_pair hV (hasTS_of_isLin hV (isLin_id sugStateEnc)) (hasTS_pair hV hRem hTNext)))

private lemma sugStateEnc_length_le (x : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) :
    let D := x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
    let M := maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
      (natEnc x.1.1.2).length + 1
    (sugStateEnc x).length + 1 ≤
      80 * (D * M + (natEnc x.1.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length) := by
  dsimp only [sugStateEnc]
  set D := x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
  set M := maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
    (natEnc x.1.1.2).length + 1
  have h1 : 1 ≤ D * M := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
  have hRP_E : (polyEnc x.2.2.1.1).length ≤ 2 * (D * M) := by
    calc _ ≤ x.2.2.1.1.length * (2 * M) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
      _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
      _ = 2 * (D * M) := by ring
  have hRC_E : (polyEnc x.2.2.1.2).length ≤ 2 * (D * M) := by
    calc _ ≤ x.2.2.1.2.length * (2 * M) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
      _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
      _ = 2 * (D * M) := by ring
  have hTP_E : (polyEnc x.2.2.2.1).length ≤ 2 * (D * M) := by
    calc _ ≤ x.2.2.2.1.length * (2 * M) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
      _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
      _ = 2 * (D * M) := by ring
  have hTC_E : (polyEnc x.2.2.2.2).length ≤ 2 * (D * M) := by
    calc _ ≤ x.2.2.2.2.length * (2 * M) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
      _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
      _ = 2 * (D * M) := by ring
  have hP : (natEnc x.1.1.2).length + 1 ≤ D * M :=
    le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
  rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length,
    pairBitEnc_length, pairBitEnc_length]
  omega

private lemma fSugiyamaStepCoreFn_bounds
    (x : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) :
    let D := x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
    let M := maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
      (natEnc x.1.1.2).length + 1
    let p := fSugiyamaStepCoreFn x
    (p.2.2.length + 1) * ((polyEnc p.2.2).length + 1) ≤ 6 * (D ^ 3 * M) ∧
    (pairBitEnc sugStateEnc (pairBitEnc polyEnc polyEnc) p).length + 1 ≤
      170 * (D * M + (natEnc x.1.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length) := by
  dsimp only [fSugiyamaStepCoreFn]
  set D := x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
  set M := maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
    (natEnc x.1.1.2).length + 1
  have hqL := (fPolyDivMod_length_le x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1
  have hrL := (fPolyDivMod_length_le x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).2.1
  have hrM := (fPolyDivMod_maxBits_le x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).2
  have hmL := fPolyMul_length_le (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2
  have hmM := fPolyMul_maxBits_le (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2
  set rem := (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).2
  set tn := fPolyAdd x.2.2.2.1 (fPolyMul (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2)
  have htnL : tn.length ≤ D := by
    have h := fPolyAdd_length_le x.2.2.2.1 (fPolyMul (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2)
    dsimp only [tn, D] at h ⊢; omega
  have htnM : maxBits tn ≤ M - 1 := by
    have h := fPolyAdd_maxBits_le x.2.2.2.1 (fPolyMul (fPolyDivMod x.2.2.1.1 x.2.2.1.2 x.1.1.1 x.1.1.2).1 x.2.2.2.2 x.1.1.2)
    dsimp only [tn, M] at h ⊢; omega
  have h1 : 1 ≤ D * M := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
  have hremE : (polyEnc rem).length ≤ 2 * (D * M) := by
    calc _ ≤ rem.length * (2 * M) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [rem, M] at hrM ⊢; omega))
      _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ (by dsimp only [rem, D] at hrL ⊢; omega)
      _ = 2 * (D * M) := by ring
  have htnE : (polyEnc tn).length ≤ 2 * (D * M) := by
    calc _ ≤ tn.length * (2 * M) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M] at htnM ⊢; omega))
      _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ htnL
      _ = 2 * (D * M) := by ring
  have hEncX : (sugStateEnc x).length + 1 ≤
      80 * (D * M + (natEnc x.1.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length) :=
    sugStateEnc_length_le x
  have hDsq : tn.length + 1 ≤ 2 * D ^ 2 := by
    have : D ≤ D ^ 2 := by dsimp only [D]; nlinarith
    omega
  refine ⟨?_, ?_⟩
  · calc (tn.length + 1) * ((polyEnc tn).length + 1)
        ≤ (2 * D ^ 2) * (3 * (D * M)) := Nat.mul_le_mul hDsq (by omega)
      _ = 6 * (D ^ 3 * M) := by ring
  · rw [pairBitEnc_length sugStateEnc, pairBitEnc_length polyEnc]; dsimp only
    clear * - hEncX hremE htnE h1; omega

private lemma hasTS_tmSugiyamaStepInner :
    HasTS
      (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
        let D := x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
        let M := maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
          (natEnc x.1.1.2).length + 1
        (x.1.1.1 + 1) * (M ^ 2 + (natEnc x.1.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M +
          (natEnc x.1.2).length + (natEnc x.2.1).length)
      (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
        let D := x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
        let M := maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
          (natEnc x.1.1.2).length + 1
        D * M + (natEnc x.1.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length)
      (TM2Spec.comp tmSugiyamaStepCore tmSugiyamaStepCheck) := by
  let D : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
  let M : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
      (natEnc x.1.1.2).length + 1
  let T : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x +
      (natEnc x.1.2).length + (natEnc x.2.1).length
  let L : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    D x * M x + (natEnc x.1.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length
  have hV : ValidTL sugStateEnc (fun x => 80 * T x) (fun x => 80 * L x) := fun x => by
    refine ⟨sugStateEnc_length_le x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  have hStepCore : HasTS (fun x => 80 * T x) (fun x => 80 * L x) tmSugiyamaStepCore :=
    hasTS_mono 1 (fun _ => by dsimp only [T, D, M]; omega) (fun _ => by dsimp only [L, D, M]; omega)
      hasTS_tmSugiyamaStepCore
  exact hasTS_mono 80 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_comp_gen hV 4
      (fun x => by
        rcases fSugiyamaStepCoreFn_bounds x with ⟨hmul, hEnc⟩
        have hDM_le : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
          Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
        have hR2_le : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
        dsimp only [T, D, M] at hDM_le hR2_le ⊢
        clear * - hmul hEnc hDM_le hR2_le; omega)
      (fun x => by
        have hEnc := (fSugiyamaStepCoreFn_bounds x).2
        dsimp only [L, D, M]; clear * - hEnc; omega)
      hStepCore hasTS_tmSugiyamaStepCheck)

private lemma hasTS_tmSugiyamaStep :
    HasTS
      (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
        let D := x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
        let M := maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
          (natEnc x.1.1.2).length + 1
        (x.1.1.1 + 1) * (M ^ 2 + (natEnc x.1.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M +
          (natEnc x.1.2).length + (natEnc x.2.1).length)
      (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
        let D := x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
        let M := maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
          (natEnc x.1.1.2).length + 1
        D * M + (natEnc x.1.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length)
      tmSugiyamaStep := by
  let D : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 1
  let M : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    maxBits x.2.2.1.1 + maxBits x.2.2.1.2 + maxBits x.2.2.2.1 + maxBits x.2.2.2.2 +
      (natEnc x.1.1.2).length + 1
  let T : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x +
      (natEnc x.1.2).length + (natEnc x.2.1).length
  let L : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    D x * M x + (natEnc x.1.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length
  have hV : ValidTL sugStateEnc (fun x => 80 * T x) (fun x => 80 * L x) := fun x => by
    refine ⟨sugStateEnc_length_le x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  let eCfg := pairBitEnc nat2Enc natEnc
  let ePol4 := pairBitEnc (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc)
  have hCfg : IsLin (TM2Spec.fst eCfg (pairBitEnc natEnc ePol4)) := isLin_fst _ _
  have hRP := isLin_comp hCfg (isLin_fst nat2Enc natEnc)
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hR₃ := isLin_comp hCfg (isLin_snd nat2Enc natEnc)
  have hRest : IsLin (TM2Spec.snd eCfg (pairBitEnc natEnc ePol4)) := isLin_snd _ _
  have hFuel := isLin_comp hRest (isLin_fst natEnc ePol4)
  have hPol4 := isLin_comp hRest (isLin_snd natEnc ePol4)
  have hRPair := isLin_comp hPol4 (isLin_fst (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc))
  have hTPair := isLin_comp hPol4 (isLin_snd (pairBitEnc polyEnc polyEnc) (pairBitEnc polyEnc polyEnc))
  have hRCur := isLin_comp hRPair (isLin_snd polyEnc polyEnc)
  have hTCur := isLin_comp hTPair (isLin_snd polyEnc polyEnc)
  have hRet := hasTS_of_isLin hV
    (isLin_comp (isLin_pair hRCur hTCur) (isLin_inr sugStateEnc (pairBitEnc polyEnc polyEnc)))
  have hStepInner : HasTS (fun x => 80 * T x) (fun x => 80 * L x)
      (TM2Spec.comp tmSugiyamaStepCore tmSugiyamaStepCheck) :=
    hasTS_mono 1 (fun _ => by dsimp only [T, D, M]; omega) (fun _ => by dsimp only [L, D, M]; omega)
      hasTS_tmSugiyamaStepInner
  have hLenRCur := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hrcE : (listBitEnc natEnc x.2.2.1.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2.2.1.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.2.1.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [polyEnc] at h; clear * - h h1; omega
      have hDsq : x.2.2.1.2.length + 1 ≤ D x ^ 2 := by
        have : x.2.2.1.2.length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : (x.2.2.1.2.length + 1) * ((listBitEnc natEnc x.2.2.1.2).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hDsq hrcE
          _ = 3 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      have h := sugStateEnc_length_le x; dsimp only [sugStateEnc] at h
      rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length,
        pairBitEnc_length, pairBitEnc_length] at h
      dsimp only [L, D, M, polyEnc] at h ⊢; omega)
    (hasTS_of_isLin hV hRCur) (hasTS_tmListLen natEnc 0 rfl)
  have hRaw :=
    hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hFuel isLin_tmIsZero)) hRet
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero)) hRet
        (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hRCur (isLin_tmListIsNil natEnc))) hRet
          (hasTS_cond hV (hasTS_comp_lin hV (hasTS_pair hV hLenRCur (hasTS_of_isLin hV hR₃)) isLin_tmNatLe)
            hRet hStepInner)))
  unfold tmSugiyamaStep
  exact hasTS_mono 80 (fun _ => le_rfl) (fun _ => le_rfl) (hasTS_weaken _ hRaw)

/-- Unconditional size bounds for `fSugiyamaAux` on arbitrary inputs (used by `tmSugiyamaAuxLoop`). -/
private lemma fSugiyamaAux_arb_bounds (R₂ R₃ P : ℕ) :
    ∀ (fuel : ℕ) (rPrev rCur tPrev tCur : List ℕ),
      let res := fSugiyamaAux R₂ R₃ P fuel rPrev rCur tPrev tCur
      let Lr := max rPrev.length rCur.length
      let Lt := max tPrev.length (max tCur.length (2 * R₃ + 2))
      let M := max (maxBits rPrev) (max (maxBits rCur) (max (maxBits tPrev) (max (maxBits tCur) (natEnc P).length)))
      res.1.length ≤ Lr ∧ res.2.length ≤ Lt ∧ maxBits res.1 ≤ M ∧ maxBits res.2 ≤ M := by
  intro fuel
  induction fuel with
  | zero => intro rPrev rCur tPrev tCur; simp [fSugiyamaAux]
  | succ f ih =>
    intro rPrev rCur tPrev tCur
    unfold fSugiyamaAux; dsimp only
    split_ifs with hP he hle hgt
    · exact ⟨le_max_right _ _, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨le_max_right _ _, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨le_max_right _ _, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨le_max_right _ _, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · set qr := fPolyDivMod rPrev rCur R₂ P
      set prod := fPolyMul qr.1 tCur P
      set tNext := fPolyAdd tPrev prod
      have hrL : qr.2.length ≤ rPrev.length := (fPolyDivMod_length_le rPrev rCur R₂ P).2.1
      have hrM : maxBits qr.2 ≤ max (maxBits rPrev) (natEnc P).length :=
        (fPolyDivMod_maxBits_le rPrev rCur R₂ P).2
      have hmM : maxBits prod ≤ (natEnc P).length := fPolyMul_maxBits_le qr.1 tCur P
      have haM : maxBits tNext ≤ max (maxBits tPrev) (maxBits prod) := fPolyAdd_maxBits_le tPrev prod
      have htNL : tNext.length ≤ 2 * R₃ + 2 := by omega
      rcases ih rCur qr.2 tCur tNext with ⟨h1, h2, h3, h4⟩
      have hLr : max rCur.length qr.2.length ≤ max rPrev.length rCur.length := by clear * - hrL; omega
      have hLt : max tCur.length (max tNext.length (2 * R₃ + 2)) ≤
          max tPrev.length (max tCur.length (2 * R₃ + 2)) := by clear * - htNL; omega
      have hM : max (maxBits rCur) (max (maxBits qr.2) (max (maxBits tCur) (max (maxBits tNext) (natEnc P).length))) ≤
          max (maxBits rPrev) (max (maxBits rCur) (max (maxBits tPrev) (max (maxBits tCur) (natEnc P).length))) := by
        have hM1 : maxBits qr.2 ≤ max (maxBits rPrev) (natEnc P).length := hrM
        have hM2 : maxBits tNext ≤ max (maxBits tPrev) (natEnc P).length := by clear * - hmM haM; omega
        clear * - hM1 hM2; omega
      exact ⟨le_trans h1 hLr, le_trans h2 hLt, le_trans h3 hM, le_trans h4 hM⟩

private noncomputable def tmSugiyamaAuxLoop :
    TM2Spec sugStateEnc (pairBitEnc polyEnc polyEnc)
      (fun x => fSugiyamaAux x.1.1.1 x.1.2 x.1.1.2 x.2.1
        x.2.2.1.1 x.2.2.1.2 x.2.2.2.1 x.2.2.2.2) :=
  let D₀ : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    x.2.2.1.1.length + x.2.2.1.2.length + x.2.2.2.1.length + x.2.2.2.2.length + 2 * x.1.2 + 3
  let Mmax : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    max (maxBits x.2.2.1.1) (max (maxBits x.2.2.1.2)
      (max (maxBits x.2.2.2.1) (max (maxBits x.2.2.2.2) (natEnc x.1.1.2).length))) + 1
  let W : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    200 * (D₀ x * Mmax x) + 8 * (natEnc x.1.1.1).length + 8 * (natEnc x.1.2).length + 8 * (natEnc x.2.1).length
  let Tmax : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → ℕ := fun x =>
    (x.1.1.1 + 1) * ((6 * Mmax x) ^ 2 + (natEnc x.1.1.1).length + 1) +
      (5 * D₀ x) ^ 2 * (6 * Mmax x) ^ 2 + (5 * D₀ x) ^ 3 * (6 * Mmax x) + W x
  let Inv : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) →
      ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) → Prop := fun x₀ y =>
    y.1 = x₀.1 ∧ y.2.1 ≤ x₀.2.1 ∧
    y.2.2.1.1.length ≤ D₀ x₀ ∧ y.2.2.1.2.length ≤ D₀ x₀ ∧
    y.2.2.2.1.length ≤ D₀ x₀ ∧ y.2.2.2.2.length ≤ D₀ x₀ ∧
    maxBits y.2.2.1.1 + 1 ≤ Mmax x₀ ∧ maxBits y.2.2.1.2 + 1 ≤ Mmax x₀ ∧
    maxBits y.2.2.2.1 + 1 ≤ Mmax x₀ ∧ maxBits y.2.2.2.2 + 1 ≤ Mmax x₀
  tmLoopTS
    (fun x => fSugiyamaAux x.1.1.1 x.1.2 x.1.1.2 x.2.1 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1 x.2.2.2.2)
    tmSugiyamaStep hasTS_tmSugiyamaStep
    Inv (fun y => y.2.1) (fun x₀ => x₀.2.1 + 1) Tmax W
    (fun x₀ => by dsimp only [Inv, D₀, Mmax]; exact ⟨rfl, le_rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
    (fun _ => le_rfl)
    (fun x₀ y hInv => by
      rcases hInv with ⟨h1, hfLe, hl1, hl2, hl3, hl4, hm1, hm2, hm3, hm4⟩
      have hyR2 : y.1.1.1 = x₀.1.1.1 := congrArg (fun p => p.1.1) h1
      have hyP : y.1.1.2 = x₀.1.1.2 := congrArg (fun p => p.1.2) h1
      have hyR3 : y.1.2 = x₀.1.2 := congrArg Prod.snd h1
      have hfEnc : (natEnc y.2.1).length ≤ (natEnc x₀.2.1).length := natEnc_length_mono hfLe
      have hDy : y.2.2.1.1.length + y.2.2.1.2.length + y.2.2.2.1.length + y.2.2.2.2.length + 1 ≤ 5 * D₀ x₀ := by
        dsimp only [D₀] at hl1 hl2 hl3 hl4 ⊢; omega
      have hMy : maxBits y.2.2.1.1 + maxBits y.2.2.1.2 + maxBits y.2.2.2.1 + maxBits y.2.2.2.2 +
          (natEnc x₀.1.1.2).length + 1 ≤ 6 * Mmax x₀ := by
        dsimp only [Mmax] at hm1 hm2 hm3 hm4 ⊢; omega
      have hT : (y.1.1.1 + 1) * ((maxBits y.2.2.1.1 + maxBits y.2.2.1.2 + maxBits y.2.2.2.1 +
              maxBits y.2.2.2.2 + (natEnc y.1.1.2).length + 1) ^ 2 + (natEnc y.1.1.1).length + 1) +
            (y.2.2.1.1.length + y.2.2.1.2.length + y.2.2.2.1.length + y.2.2.2.2.length + 1) ^ 2 *
              (maxBits y.2.2.1.1 + maxBits y.2.2.1.2 + maxBits y.2.2.2.1 + maxBits y.2.2.2.2 +
                (natEnc y.1.1.2).length + 1) ^ 2 +
            (y.2.2.1.1.length + y.2.2.1.2.length + y.2.2.2.1.length + y.2.2.2.2.length + 1) ^ 3 *
              (maxBits y.2.2.1.1 + maxBits y.2.2.1.2 + maxBits y.2.2.2.1 + maxBits y.2.2.2.2 +
                (natEnc y.1.1.2).length + 1) +
            (natEnc y.1.2).length + (natEnc y.2.1).length ≤ Tmax x₀ := by
        rw [hyR2, hyP, hyR3]; dsimp only [Tmax, W]
        have hA := Nat.mul_le_mul_left (x₀.1.1.1 + 1) (by have := Nat.pow_le_pow_left hMy 2; omega :
          (maxBits y.2.2.1.1 + maxBits y.2.2.1.2 + maxBits y.2.2.2.1 + maxBits y.2.2.2.2 +
            (natEnc x₀.1.1.2).length + 1) ^ 2 + (natEnc x₀.1.1.1).length + 1 ≤
          (6 * Mmax x₀) ^ 2 + (natEnc x₀.1.1.1).length + 1)
        have hB := Nat.mul_le_mul (Nat.pow_le_pow_left hDy 2) (Nat.pow_le_pow_left hMy 2)
        have hC := Nat.mul_le_mul (Nat.pow_le_pow_left hDy 3) hMy
        clear * - hA hB hC hfEnc; omega
      have hS : (y.2.2.1.1.length + y.2.2.1.2.length + y.2.2.2.1.length + y.2.2.2.2.length + 1) *
            (maxBits y.2.2.1.1 + maxBits y.2.2.1.2 + maxBits y.2.2.2.1 + maxBits y.2.2.2.2 +
              (natEnc y.1.1.2).length + 1) +
            (natEnc y.1.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length ≤ W x₀ := by
        rw [hyR2, hyP, hyR3]; dsimp only [W]
        have hm : (y.2.2.1.1.length + y.2.2.1.2.length + y.2.2.2.1.length + y.2.2.2.2.length + 1) *
            (maxBits y.2.2.1.1 + maxBits y.2.2.1.2 + maxBits y.2.2.2.1 + maxBits y.2.2.2.2 +
              (natEnc x₀.1.1.2).length + 1) ≤ 30 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ (5 * D₀ x₀) * (6 * Mmax x₀) := Nat.mul_le_mul hDy hMy
            _ = 30 * (D₀ x₀ * Mmax x₀) := by ring
        clear * - hm hfEnc; omega
      have hEncY : (sugStateEnc y).length ≤ W x₀ := by
        dsimp only [W, sugStateEnc]
        have h1DM : 1 ≤ D₀ x₀ * Mmax x₀ := Nat.mul_pos (by dsimp only [D₀]; omega) (by dsimp only [Mmax]; omega)
        have he1 : (polyEnc y.2.2.1.1).length ≤ 2 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ y.2.2.1.1.length * (2 * Mmax x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
            _ ≤ D₀ x₀ * (2 * Mmax x₀) := Nat.mul_le_mul_right _ hl1
            _ = 2 * (D₀ x₀ * Mmax x₀) := by ring
        have he2 : (polyEnc y.2.2.1.2).length ≤ 2 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ y.2.2.1.2.length * (2 * Mmax x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
            _ ≤ D₀ x₀ * (2 * Mmax x₀) := Nat.mul_le_mul_right _ hl2
            _ = 2 * (D₀ x₀ * Mmax x₀) := by ring
        have he3 : (polyEnc y.2.2.2.1).length ≤ 2 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ y.2.2.2.1.length * (2 * Mmax x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
            _ ≤ D₀ x₀ * (2 * Mmax x₀) := Nat.mul_le_mul_right _ hl3
            _ = 2 * (D₀ x₀ * Mmax x₀) := by ring
        have he4 : (polyEnc y.2.2.2.2).length ≤ 2 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ y.2.2.2.2.length * (2 * Mmax x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
            _ ≤ D₀ x₀ * (2 * Mmax x₀) := Nat.mul_le_mul_right _ hl4
            _ = 2 * (D₀ x₀ * Mmax x₀) := by ring
        have hP : (natEnc x₀.1.1.2).length + 1 ≤ D₀ x₀ * Mmax x₀ :=
          le_trans (by dsimp only [Mmax]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D₀]; omega))
        rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length,
          pairBitEnc_length, pairBitEnc_length, hyR2, hyP, hyR3]
        clear * - he1 he2 he3 he4 hP h1DM hfEnc; omega
      refine ⟨hT, hS, hEncY, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [fSugiyamaStepFn]
      cases hfl : y.2.1 with
      | zero => simp [fSugiyamaAux]
      | succ f =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, Nat.add_sub_cancel]
        by_cases hP : y.1.1.2 = 0
        · simp [fSugiyamaAux, hP]
        · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases he : y.2.2.1.2.isEmpty = true
          · simp [fSugiyamaAux, hP, he]
          · simp only [he, Bool.false_eq_true, ↓reduceIte]
            by_cases hle : y.2.2.1.2.length ≤ y.1.2
            · simp [fSugiyamaAux, hP, he, hle]
            · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases hgt : 2 * y.1.2 + 1 + 1 <
                  (fPolyAdd y.2.2.2.1 (fPolyMul (fPolyDivMod y.2.2.1.1 y.2.2.1.2 y.1.1.1 y.1.1.2).1 y.2.2.2.2 y.1.1.2)).length
              · simp [fSugiyamaAux, hP, he, hle, hgt]
              · have hgt' : ¬(2 * y.1.2 + 2 <
                    (fPolyAdd y.2.2.2.1 (fPolyMul (fPolyDivMod y.2.2.1.1 y.2.2.1.2 y.1.1.1 y.1.1.2).1 y.2.2.2.2 y.1.1.2)).length) := by omega
                simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hrL := (fPolyDivMod_length_le y.2.2.1.1 y.2.2.1.2 y.1.1.1 y.1.1.2).2.1
                have hrM := (fPolyDivMod_maxBits_le y.2.2.1.1 y.2.2.1.2 y.1.1.1 y.1.1.2).2
                have hmM := fPolyMul_maxBits_le (fPolyDivMod y.2.2.1.1 y.2.2.1.2 y.1.1.1 y.1.1.2).1 y.2.2.2.2 y.1.1.2
                have haM := fPolyAdd_maxBits_le y.2.2.2.1
                  (fPolyMul (fPolyDivMod y.2.2.1.1 y.2.2.1.2 y.1.1.1 y.1.1.2).1 y.2.2.2.2 y.1.1.2)
                have hP_le : (natEnc y.1.1.2).length + 1 ≤ Mmax x₀ := by rw [hyP]; dsimp only [Mmax]; omega
                have hR3_le : 2 * y.1.2 + 2 ≤ D₀ x₀ := by rw [hyR3]; dsimp only [D₀]; omega
                refine ⟨⟨h1, ?_, hl2, ?_, hl4, ?_, hm2, ?_, hm4, ?_⟩, ?_, ?_⟩
                · dsimp only; omega
                · dsimp only; omega
                · dsimp only; omega
                · dsimp only; omega
                · dsimp only; omega
                · simp only [fSugiyamaAux, hP, he, hle, hgt', Bool.false_eq_true, ↓reduceIte]
                · omega)

/-- Compiled `TM2Spec` for `fSugiyamaLocator R₂ R₃ P S`. -/
noncomputable def tmSugiyamaLocator :
    TM2Spec (pairBitEnc (pairBitEnc nat2Enc natEnc) polyEnc) polyEnc
      (fun x => fSugiyamaLocator x.1.1.1 x.1.2 x.1.1.2 x.2) :=
  let eIn := pairBitEnc (pairBitEnc nat2Enc natEnc) polyEnc
  let mCfg := TM2Spec.fst (pairBitEnc nat2Enc natEnc) polyEnc
  let mRP := TM2Spec.comp mCfg (TM2Spec.fst nat2Enc natEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mR₃ := TM2Spec.comp mCfg (TM2Spec.snd nat2Enc natEnc)
  let mS := TM2Spec.snd (pairBitEnc nat2Enc natEnc) polyEnc
  let mSt := TM2Spec.comp mS tmFPolyTrim
  let m2R3 := TM2Spec.comp mR₃ tmNatShiftL1
  let mFuel := TM2Spec.comp m2R3 tmAdd1
  let mXPow := TM2Spec.comp m2R3 tmXPowList
  let mLenSt := TM2Spec.comp mSt (tmListLen natEnc 0 rfl)
  let mZero := tmListNil eIn natEnc
  let mOne := TM2Spec.comp (TM2Spec.pair (TM2Spec.const eIn natEnc 1) mZero) (tmListCons natEnc)
  let mInit := TM2Spec.pair mCfg
    (TM2Spec.pair mFuel (TM2Spec.pair (TM2Spec.pair mXPow mSt) (TM2Spec.pair mZero mOne)))
  let mRun := TM2Spec.comp (TM2Spec.comp mInit tmSugiyamaAuxLoop) (TM2Spec.snd polyEnc polyEnc)
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mR₃ tmIsZero) mZero
      (TM2Spec.cond (TM2Spec.comp mP tmIsZero) mZero
        (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair m2R3 mLenSt) tmNatLt) mZero mRun))
  mFull.weaken (fun x => by
      dsimp only [mFull, mRun, mInit, mOne, mZero, mLenSt, mXPow, mFuel, m2R3, mSt, mS, mR₃, mP,
        mRP, mCfg, fSugiyamaLocator, TM2Spec.cond, TM2Spec.comp, TM2Spec.pair, TM2Spec.fst,
        TM2Spec.snd, TM2Spec.const]
      by_cases hR3 : x.1.2 = 0 <;> by_cases hP : x.1.1.2 = 0 <;>
        by_cases hlt : 2 * x.1.2 < (fPolyTrim x.2).length <;> simp [hR3, hP, hlt])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmSugiyamaLocator :
    HasTS
      (fun x : ((ℕ × ℕ) × ℕ) × List ℕ =>
        let D := x.2.length + x.1.2 + 1
        let M := maxBits x.2 + (natEnc x.1.1.2).length + 1
        (x.1.2 + 1) * ((x.1.1.1 + 1) * (M ^ 2 + (natEnc x.1.1.1).length + 1) +
          D ^ 2 * M ^ 2 + D ^ 3 * M))
      (fun x : ((ℕ × ℕ) × ℕ) × List ℕ =>
        let D := x.2.length + x.1.2 + 1
        let M := maxBits x.2 + (natEnc x.1.1.2).length + 1
        D * M + (natEnc x.1.1.1).length)
      tmSugiyamaLocator := by
  let eIn := pairBitEnc (pairBitEnc nat2Enc natEnc) polyEnc
  let D : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x => x.2.length + x.1.2 + 1
  let M : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x => maxBits x.2 + (natEnc x.1.1.2).length + 1
  let T : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x =>
    (x.1.2 + 1) * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) +
      D x ^ 2 * M x ^ 2 + D x ^ 3 * M x)
  let L : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x => D x * M x + (natEnc x.1.1.1).length
  have hEncDM : ∀ x, (eIn x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [eIn, L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hSE : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    have hR3 : (natEnc x.1.2).length ≤ D x * M x :=
      le_trans (le_trans (natEnc_length_le_self _) (by dsimp only [D]; omega))
        (Nat.le_mul_of_pos_right _ (by dsimp only [M]; omega))
    rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len]
    dsimp only [D, M] at h1 hSE hP hR3 ⊢; clear * - h1 hSE hP hR3; omega
  have hV : ValidTL eIn (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x ≤ T x :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [T] at h3; clear * - h1 h2 h3; omega
  have hAuxLoop : HasTS
      (fun y : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
        let Dy := y.2.2.1.1.length + y.2.2.1.2.length + y.2.2.2.1.length + y.2.2.2.2.length + 2 * y.1.2 + 3
        let My := max (maxBits y.2.2.1.1) (max (maxBits y.2.2.1.2)
          (max (maxBits y.2.2.2.1) (max (maxBits y.2.2.2.2) (natEnc y.1.1.2).length))) + 1
        (y.2.1 + 1) * ((y.1.1.1 + 1) * (My ^ 2 + (natEnc y.1.1.1).length + 1) +
          Dy ^ 2 * My ^ 2 + Dy ^ 3 * My + (natEnc y.1.2).length + (natEnc y.2.1).length))
      (fun y : ((ℕ × ℕ) × ℕ) × (ℕ × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) =>
        let Dy := y.2.2.1.1.length + y.2.2.1.2.length + y.2.2.2.1.length + y.2.2.2.2.length + 2 * y.1.2 + 3
        let My := max (maxBits y.2.2.1.1) (max (maxBits y.2.2.1.2)
          (max (maxBits y.2.2.2.1) (max (maxBits y.2.2.2.2) (natEnc y.1.1.2).length))) + 1
        Dy * My + (natEnc y.1.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length)
      tmSugiyamaAuxLoop := by
    unfold tmSugiyamaAuxLoop
    refine hasTS_mono 3000 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨1, fun y => by
        set Dy := y.2.2.1.1.length + y.2.2.1.2.length + y.2.2.2.1.length + y.2.2.2.2.length + 2 * y.1.2 + 3
        set My := max (maxBits y.2.2.1.1) (max (maxBits y.2.2.1.2)
          (max (maxBits y.2.2.2.1) (max (maxBits y.2.2.2.2) (natEnc y.1.1.2).length))) + 1
        have hbd := fSugiyamaAux_arb_bounds y.1.1.1 y.1.2 y.1.1.2 y.2.1
          y.2.2.1.1 y.2.2.1.2 y.2.2.2.1 y.2.2.2.2
        have h1DM : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
        have hr1E : (polyEnc (fSugiyamaAux y.1.1.1 y.1.2 y.1.1.2 y.2.1 y.2.2.1.1 y.2.2.1.2 y.2.2.2.1 y.2.2.2.2).1).length ≤
            2 * (Dy * My) := by
          calc _ ≤ _ * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hr2E : (polyEnc (fSugiyamaAux y.1.1.1 y.1.2 y.1.1.2 y.2.1 y.2.2.1.1 y.2.2.1.2 y.2.2.2.1 y.2.2.2.2).2).length ≤
            2 * (Dy * My) := by
          calc _ ≤ _ * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        rw [pairBitEnc_length]
        dsimp only [Dy, My] at hr1E hr2E h1DM ⊢; clear * - hr1E hr2E h1DM; omega⟩)
    · intro y
      set Dy := y.2.2.1.1.length + y.2.2.1.2.length + y.2.2.2.1.length + y.2.2.2.2.length + 2 * y.1.2 + 3
      set My := max (maxBits y.2.2.1.1) (max (maxBits y.2.2.1.2)
        (max (maxBits y.2.2.2.1) (max (maxBits y.2.2.2.2) (natEnc y.1.1.2).length))) + 1
      have h1DM : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
      have hDM_le : Dy * My ≤ Dy ^ 2 * My ^ 2 :=
        Nat.mul_le_mul (by dsimp only [Dy]; nlinarith) (by dsimp only [My]; nlinarith)
      have hR2_le : (natEnc y.1.1.1).length ≤ (y.1.1.1 + 1) * (My ^ 2 + (natEnc y.1.1.1).length + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      have hEncY : (sugStateEnc y).length ≤ 200 * (Dy * My) + 8 * (natEnc y.1.1.1).length +
          8 * (natEnc y.1.2).length + 8 * (natEnc y.2.1).length := by
        have he1 : (polyEnc y.2.2.1.1).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.1.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have he2 : (polyEnc y.2.2.1.2).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.1.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have he3 : (polyEnc y.2.2.2.1).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have he4 : (polyEnc y.2.2.2.2).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hP : (natEnc y.1.1.2).length + 1 ≤ Dy * My :=
          le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
        dsimp only [sugStateEnc]
        rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length,
          pairBitEnc_length, pairBitEnc_length]
        clear * - he1 he2 he3 he4 hP h1DM; omega
      set Core := (y.1.1.1 + 1) * (My ^ 2 + (natEnc y.1.1.1).length + 1) +
        Dy ^ 2 * My ^ 2 + Dy ^ 3 * My + (natEnc y.1.2).length + (natEnc y.2.1).length
      have hA : (y.1.1.1 + 1) * ((6 * My) ^ 2 + (natEnc y.1.1.1).length + 1) ≤ 36 * Core := by
        have hsq : (6 * My) ^ 2 = 36 * My ^ 2 := by ring
        have h1 : (y.1.1.1 + 1) * ((6 * My) ^ 2 + (natEnc y.1.1.1).length + 1) ≤
            36 * ((y.1.1.1 + 1) * (My ^ 2 + (natEnc y.1.1.1).length + 1)) := by
          rw [hsq]
          calc _ ≤ (y.1.1.1 + 1) * (36 * (My ^ 2 + (natEnc y.1.1.1).length + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 36 * ((y.1.1.1 + 1) * (My ^ 2 + (natEnc y.1.1.1).length + 1)) := by ring
        dsimp only [Core]; clear * - h1; omega
      have hB : (5 * Dy) ^ 2 * (6 * My) ^ 2 ≤ 900 * Core := by
        have : (5 * Dy) ^ 2 * (6 * My) ^ 2 = 900 * (Dy ^ 2 * My ^ 2) := by ring
        dsimp only [Core]; rw [this]; omega
      have hC : (5 * Dy) ^ 3 * (6 * My) ≤ 750 * Core := by
        have : (5 * Dy) ^ 3 * (6 * My) = 750 * (Dy ^ 3 * My) := by ring
        dsimp only [Core]; rw [this]; omega
      have hW_Core : 200 * (Dy * My) + 8 * (natEnc y.1.1.1).length +
          8 * (natEnc y.1.2).length + 8 * (natEnc y.2.1).length ≤ 200 * Core := by
        dsimp only [Core]; clear * - hDM_le hR2_le; omega
      have h1_Core : 1 ≤ Core := by dsimp only [Core]; clear * - h1DM hDM_le; omega
      have hSt : (y.1.1.1 + 1) * ((6 * My) ^ 2 + (natEnc y.1.1.1).length + 1) +
            (5 * Dy) ^ 2 * (6 * My) ^ 2 + (5 * Dy) ^ 3 * (6 * My) +
            (200 * (Dy * My) + 8 * (natEnc y.1.1.1).length + 8 * (natEnc y.1.2).length + 8 * (natEnc y.2.1).length) + 1 ≤
          2000 * Core := by clear * - hA hB hC hW_Core h1_Core; omega
      have hMul : (y.2.1 + 1) *
            ((y.1.1.1 + 1) * ((6 * My) ^ 2 + (natEnc y.1.1.1).length + 1) +
              (5 * Dy) ^ 2 * (6 * My) ^ 2 + (5 * Dy) ^ 3 * (6 * My) +
              (200 * (Dy * My) + 8 * (natEnc y.1.1.1).length + 8 * (natEnc y.1.2).length + 8 * (natEnc y.2.1).length) + 1) ≤
          2000 * ((y.2.1 + 1) * Core) := by
        calc _ ≤ (y.2.1 + 1) * (2000 * Core) := Nat.mul_le_mul_left _ hSt
          _ = 2000 * ((y.2.1 + 1) * Core) := by ring
      have hCore_le : Core ≤ (y.2.1 + 1) * Core := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [Core, Dy, My] at hMul hCore_le hW_Core hEncY h1_Core ⊢
      clear * - hMul hCore_le hW_Core hEncY h1_Core; omega
    · intro y
      set Dy := y.2.2.1.1.length + y.2.2.1.2.length + y.2.2.2.1.length + y.2.2.2.2.length + 2 * y.1.2 + 3
      set My := max (maxBits y.2.2.1.1) (max (maxBits y.2.2.1.2)
        (max (maxBits y.2.2.2.1) (max (maxBits y.2.2.2.2) (natEnc y.1.1.2).length))) + 1
      have h1DM : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
      have he1 : (polyEnc y.2.2.1.1).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.1.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have he2 : (polyEnc y.2.2.1.2).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.1.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have he3 : (polyEnc y.2.2.2.1).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have he4 : (polyEnc y.2.2.2.2).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have hP : (natEnc y.1.1.2).length + 1 ≤ Dy * My :=
        le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
      dsimp only [sugStateEnc]
      rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length,
        pairBitEnc_length, pairBitEnc_length]
      dsimp only [Dy, My] at he1 he2 he3 he4 hP h1DM ⊢
      clear * - he1 he2 he3 he4 hP h1DM; omega
  have hCfg : IsLin (TM2Spec.fst (pairBitEnc nat2Enc natEnc) polyEnc) := isLin_fst _ _
  have hRP := isLin_comp hCfg (isLin_fst nat2Enc natEnc)
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hR₃ := isLin_comp hCfg (isLin_snd nat2Enc natEnc)
  have hS : IsLin (TM2Spec.snd (pairBitEnc nat2Enc natEnc) polyEnc) := isLin_snd _ _
  have hSt := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hSE : (polyEnc x.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        clear * - h h1; omega
      have hDsq : x.2.length + 1 ≤ D x ^ 2 := by
        have : x.2.length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : (x.2.length + 1) * ((polyEnc x.2).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hDsq hSE
          _ = 3 * (D x ^ 3 * M x) := by ring
      have hR3 : D x ^ 3 * M x ≤ (x.1.2 + 1) * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) +
          D x ^ 2 * M x ^ 2 + D x ^ 3 * M x) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [D, M] at hmul hR3 ⊢; clear * - hmul hR3; omega)
    (fun x => by
      have h := hEncDM x; dsimp only [eIn] at h; rw [pairBitEnc_length] at h; omega)
    (hasTS_of_isLin hV hS) hasTS_tmFPolyTrim
  have h2R3 := isLin_comp hR₃ isLin_tmNatShiftL1
  have hFuel := isLin_comp h2R3 isLin_tmAdd1
  have hXPow := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : (2 * x.1.2 + 1) ^ 2 ≤ 4 * D x ^ 2 := by
        have : 2 * x.1.2 + 1 ≤ 2 * D x := by dsimp only [D]; omega
        calc _ ≤ (2 * D x) ^ 2 := Nat.pow_le_pow_left this 2
          _ = 4 * D x ^ 2 := by ring
      have h2 : D x ^ 2 ≤ D x ^ 2 * M x ^ 2 := Nat.le_mul_of_pos_right _ (by dsimp only [M]; positivity)
      have h3 : D x ^ 2 * M x ^ 2 ≤ (x.1.2 + 1) * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) +
          D x ^ 2 * M x ^ 2 + D x ^ 3 * M x) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [D, M] at h1 h2 h3 ⊢; clear * - h1 h2 h3; omega)
    (fun x => by
      dsimp only [L, D, M]
      have h1 : 2 * x.1.2 + 1 ≤ 2 * (D x * M x) := by
        have : 2 * x.1.2 + 1 ≤ 2 * D x := by dsimp only [D]; omega
        exact le_trans this (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by dsimp only [M]; omega)))
      dsimp only [D, M] at h1 ⊢; clear * - h1; omega)
    (hasTS_of_isLin hV h2R3) hasTS_tmXPowList
  have hLenSt := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have htrL := fPolyTrim_length_le x.2
      have htrE := fPolyTrim_polyEnc_length_le x.2
      have hSE : (listBitEnc natEnc (fPolyTrim x.2)).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [polyEnc] at htrE h; clear * - htrE h h1; omega
      have hDsq : (fPolyTrim x.2).length + 1 ≤ D x ^ 2 := by
        have : (fPolyTrim x.2).length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : ((fPolyTrim x.2).length + 1) * ((listBitEnc natEnc (fPolyTrim x.2)).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hDsq hSE
          _ = 3 * (D x ^ 3 * M x) := by ring
      have hR3 : D x ^ 3 * M x ≤ (x.1.2 + 1) * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) +
          D x ^ 2 * M x ^ 2 + D x ^ 3 * M x) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [D, M] at hmul hR3 ⊢; clear * - hmul hR3; omega)
    (fun x => by
      have htrE := fPolyTrim_polyEnc_length_le x.2
      have h := hEncDM x; dsimp only [eIn] at h; rw [pairBitEnc_length] at h
      dsimp only [polyEnc] at htrE h ⊢; omega)
    hSt (hasTS_tmListLen natEnc 0 rfl)
  have hZero := hasTS_of_isLin hV (isLin_tmListNil eIn natEnc)
  have hOne := hasTS_of_isLin hV
    (isLin_comp (isLin_pair (isLin_const eIn natEnc 1) (isLin_tmListNil eIn natEnc)) (isLin_tmListCons natEnc))
  have hInit := hasTS_pair hV (hasTS_of_isLin hV hCfg)
    (hasTS_pair hV (hasTS_of_isLin hV hFuel)
      (hasTS_pair hV (hasTS_pair hV hXPow hSt) (hasTS_pair hV hZero hOne)))
  have hRunLoop := hasTS_comp_gen hV 400
    (fun x => by
      dsimp only [T, D, M]
      have htrL := fPolyTrim_length_le x.2
      have htrM := fPolyTrim_maxBits_le x.2
      have hDy : (xPowList (x.1.2 * 2)).length + (fPolyTrim x.2).length + ([] : List ℕ).length +
          ([1] : List ℕ).length + 2 * x.1.2 + 3 ≤ 6 * D x := by
        rw [xPowList_length]; simp only [List.length_nil, List.length_singleton]; dsimp only [D]; omega
      have hMy : max (maxBits (xPowList (x.1.2 * 2))) (max (maxBits (fPolyTrim x.2))
          (max (maxBits []) (max (maxBits [1]) (natEnc x.1.1.2).length))) + 1 ≤ 2 * M x := by
        rw [xPowList_maxBits]; simp only [maxBits, natEnc_one_length]; dsimp only [M]; omega
      have hR3E : (natEnc x.1.2).length ≤ D x ^ 2 * M x ^ 2 := by
        have h1 : (natEnc x.1.2).length ≤ D x := le_trans (natEnc_length_le_self _) (by dsimp only [D]; omega)
        have h2 : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        exact le_trans (le_trans h1 h2) (Nat.le_mul_of_pos_right _ (by dsimp only [M]; positivity))
      have hFE : (natEnc (x.1.2 * 2 + 1)).length ≤ 3 * (D x ^ 2 * M x ^ 2) := by
        have h1 : (natEnc (x.1.2 * 2 + 1)).length ≤ 3 * D x := le_trans (natEnc_length_le_self _) (by dsimp only [D]; omega)
        have h2 : D x ≤ D x ^ 2 * M x ^ 2 := le_trans (by dsimp only [D]; nlinarith)
          (Nat.le_mul_of_pos_right _ (by dsimp only [M]; positivity))
        clear * - h1 h2; omega
      set Dy := (xPowList (x.1.2 * 2)).length + (fPolyTrim x.2).length + ([] : List ℕ).length +
        ([1] : List ℕ).length + 2 * x.1.2 + 3
      set My := max (maxBits (xPowList (x.1.2 * 2))) (max (maxBits (fPolyTrim x.2))
        (max (maxBits []) (max (maxBits [1]) (natEnc x.1.1.2).length))) + 1
      have hA : (x.1.1.1 + 1) * (My ^ 2 + (natEnc x.1.1.1).length + 1) ≤
          4 * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1)) := by
        have hsq : My ^ 2 ≤ 4 * M x ^ 2 := by
          calc _ ≤ (2 * M x) ^ 2 := Nat.pow_le_pow_left hMy 2
            _ = 4 * M x ^ 2 := by ring
        calc _ ≤ (x.1.1.1 + 1) * (4 * (M x ^ 2 + (natEnc x.1.1.1).length + 1)) :=
              Nat.mul_le_mul_left _ (by clear * - hsq; omega)
          _ = 4 * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1)) := by ring
      have hB : Dy ^ 2 * My ^ 2 ≤ 144 * (D x ^ 2 * M x ^ 2) := by
        calc _ ≤ (6 * D x) ^ 2 * (2 * M x) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hDy 2) (Nat.pow_le_pow_left hMy 2)
          _ = 144 * (D x ^ 2 * M x ^ 2) := by ring
      have hC : Dy ^ 3 * My ≤ 432 * (D x ^ 3 * M x) := by
        calc _ ≤ (6 * D x) ^ 3 * (2 * M x) := Nat.mul_le_mul (Nat.pow_le_pow_left hDy 3) hMy
          _ = 432 * (D x ^ 3 * M x) := by ring
      set Core := (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x
      have hInner : (x.1.1.1 + 1) * (My ^ 2 + (natEnc x.1.1.1).length + 1) + Dy ^ 2 * My ^ 2 + Dy ^ 3 * My +
          (natEnc x.1.2).length + (natEnc (x.1.2 * 2 + 1)).length ≤ 600 * Core := by
        dsimp only [Core]; clear * - hA hB hC hR3E hFE; omega
      have hAll : (x.1.2 * 2 + 1 + 1) *
          ((x.1.1.1 + 1) * (My ^ 2 + (natEnc x.1.1.1).length + 1) + Dy ^ 2 * My ^ 2 + Dy ^ 3 * My +
            (natEnc x.1.2).length + (natEnc (x.1.2 * 2 + 1)).length) ≤ 1200 * ((x.1.2 + 1) * Core) := by
        calc _ ≤ (2 * (x.1.2 + 1)) * (600 * Core) := Nat.mul_le_mul (by omega) hInner
          _ = 1200 * ((x.1.2 + 1) * Core) := by ring
      have hcomm : x.1.2 * 2 = 2 * x.1.2 := Nat.mul_comm _ _
      dsimp only [Core, Dy, My, D, M] at hAll ⊢; rw [hcomm] at hAll; clear * - hAll; omega)
    (fun x => by
      dsimp only [L, D, M]
      have htrL := fPolyTrim_length_le x.2
      have htrM := fPolyTrim_maxBits_le x.2
      have hDy : (xPowList (x.1.2 * 2)).length + (fPolyTrim x.2).length + ([] : List ℕ).length +
          ([1] : List ℕ).length + 2 * x.1.2 + 3 ≤ 6 * D x := by
        rw [xPowList_length]; simp only [List.length_nil, List.length_singleton]; dsimp only [D]; omega
      have hMy : max (maxBits (xPowList (x.1.2 * 2))) (max (maxBits (fPolyTrim x.2))
          (max (maxBits []) (max (maxBits [1]) (natEnc x.1.1.2).length))) + 1 ≤ 2 * M x := by
        rw [xPowList_maxBits]; simp only [maxBits, natEnc_one_length]; dsimp only [M]; omega
      have hDM : ((xPowList (x.1.2 * 2)).length + (fPolyTrim x.2).length + ([] : List ℕ).length +
            ([1] : List ℕ).length + 2 * x.1.2 + 3) *
          (max (maxBits (xPowList (x.1.2 * 2))) (max (maxBits (fPolyTrim x.2))
            (max (maxBits []) (max (maxBits [1]) (natEnc x.1.1.2).length))) + 1) ≤ 12 * (D x * M x) := by
        calc _ ≤ (6 * D x) * (2 * M x) := Nat.mul_le_mul hDy hMy
          _ = 12 * (D x * M x) := by ring
      have hR3 : (natEnc x.1.2).length ≤ D x * M x :=
        le_trans (le_trans (natEnc_length_le_self _) (by dsimp only [D]; omega))
          (Nat.le_mul_of_pos_right _ (by dsimp only [M]; omega))
      have hFE : (natEnc (x.1.2 * 2 + 1)).length ≤ 3 * (D x * M x) :=
        le_trans (le_trans (natEnc_length_le_self _) (by dsimp only [D]; omega))
          (Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right _ (by dsimp only [M]; omega)))
      have hcomm : x.1.2 * 2 = 2 * x.1.2 := Nat.mul_comm _ _
      dsimp only [D, M] at hDM hR3 hFE ⊢; rw [hcomm] at hDM hFE; clear * - hDM hR3 hFE; omega)
    hInit hAuxLoop
  have hRun := hasTS_comp_lin hV hRunLoop (isLin_snd polyEnc polyEnc)
  unfold tmSugiyamaLocator
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hR₃ isLin_tmIsZero)) hZero
        (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero)) hZero
          (hasTS_cond hV (hasTS_comp_lin hV (hasTS_pair hV (hasTS_of_isLin hV h2R3) hLenSt) isLin_tmNatLt)
            hZero hRun))))

/-- Compiled `TM2Spec` for `fLocatorToMonicRev R₂ R₃ P L`. -/
noncomputable def tmLocatorToMonicRev :
    TM2Spec (pairBitEnc (pairBitEnc nat2Enc natEnc) polyEnc) polyEnc
      (fun x => fLocatorToMonicRev x.1.1.1 x.1.2 x.1.1.2 x.2) :=
  let eIn := pairBitEnc (pairBitEnc nat2Enc natEnc) polyEnc
  let mCfg := TM2Spec.fst (pairBitEnc nat2Enc natEnc) polyEnc
  let mRP := TM2Spec.comp mCfg (TM2Spec.fst nat2Enc natEnc)
  let mR₃ := TM2Spec.comp mCfg (TM2Spec.snd nat2Enc natEnc)
  let mL := TM2Spec.snd (pairBitEnc nat2Enc natEnc) polyEnc
  let mRev := TM2Spec.comp mL (tmListRev natEnc 0 rfl)
  let mTr := TM2Spec.comp mRev tmFPolyTrim
  let mH := TM2Spec.comp (TM2Spec.pair mRP mTr) tmFPolyMonic
  let mLenH := TM2Spec.comp mH (tmListLen natEnc 0 rfl)
  let mR3p1 := TM2Spec.comp mR₃ tmAdd1
  let mZero := tmListNil eIn natEnc
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mLenH tmLeOne) mZero
      (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mR3p1 mLenH) tmNatLt) mZero mH)
  mFull.weaken (fun x => by
      dsimp only [mFull, mZero, mR3p1, mLenH, mH, mTr, mRev, mL, mR₃, mRP, mCfg,
        fLocatorToMonicRev, TM2Spec.cond, TM2Spec.comp, TM2Spec.pair, TM2Spec.fst, TM2Spec.snd]
      set H := fPolyMonic (fPolyTrim x.2.reverse) x.1.1.1 x.1.1.2
      by_cases h1 : H.length ≤ 1 <;> by_cases h2 : x.1.2 + 1 < H.length <;> simp [h1, h2])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmLocatorToMonicRev :
    HasTS
      (fun x : ((ℕ × ℕ) × ℕ) × List ℕ =>
        let D := x.2.length + 1
        let M := maxBits x.2 + (natEnc x.1.1.2).length + 1
        (x.1.1.1 + 1) * (M ^ 2 + (natEnc x.1.1.1).length + 1) +
          D * M ^ 2 + D ^ 2 * M + (natEnc x.1.2).length)
      (fun x : ((ℕ × ℕ) × ℕ) × List ℕ =>
        let D := x.2.length + 1
        let M := maxBits x.2 + (natEnc x.1.1.2).length + 1
        D * M + (natEnc x.1.1.1).length + (natEnc x.1.2).length)
      tmLocatorToMonicRev := by
  let eIn := pairBitEnc (pairBitEnc nat2Enc natEnc) polyEnc
  let D : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x => x.2.length + 1
  let M : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x => maxBits x.2 + (natEnc x.1.1.2).length + 1
  let T : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x =>
    (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) +
      D x * M x ^ 2 + D x ^ 2 * M x + (natEnc x.1.2).length
  let L : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x =>
    D x * M x + (natEnc x.1.1.1).length + (natEnc x.1.2).length
  have hEncDM : ∀ x, (eIn x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [eIn, L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hLE : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len]
    dsimp only [D, M] at h1 hLE hP ⊢; clear * - h1 hLE hP; omega
  have hV : ValidTL eIn (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x * M x ^ 2 := Nat.mul_le_mul_left _ (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  have hMaxRev : ∀ l : List ℕ, maxBits l.reverse = maxBits l := fun l => by
    have h1 : maxBits l.reverse ≤ maxBits l := maxBits_le_iff.mpr fun a ha =>
      (maxBits_le_iff.mp le_rfl) a (List.mem_reverse.mp ha)
    have h2 : maxBits l ≤ maxBits l.reverse := maxBits_le_iff.mpr fun a ha =>
      (maxBits_le_iff.mp le_rfl) a (List.mem_reverse.mpr ha)
    omega
  have hCfg : IsLin (TM2Spec.fst (pairBitEnc nat2Enc natEnc) polyEnc) := isLin_fst _ _
  have hRP := isLin_comp hCfg (isLin_fst nat2Enc natEnc)
  have hR₃ := isLin_comp hCfg (isLin_snd nat2Enc natEnc)
  have hL : IsLin (TM2Spec.snd (pairBitEnc nat2Enc natEnc) polyEnc) := isLin_snd _ _
  have hRev := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hLE : (listBitEnc natEnc x.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [polyEnc] at h; clear * - h h1; omega
      have hmul : (x.2.length + 1) * ((listBitEnc natEnc x.2).length + 1) ≤ 3 * (D x ^ 2 * M x) := by
        calc _ ≤ D x * (3 * (D x * M x)) := Nat.mul_le_mul (by dsimp only [D]; omega) hLE
          _ = 3 * (D x ^ 2 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      have h := hEncDM x; dsimp only [eIn] at h; rw [pairBitEnc_length] at h
      dsimp only [polyEnc] at h ⊢; omega)
    (hasTS_of_isLin hV hL) (hasTS_tmListRev natEnc 0 rfl)
  have hTr := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M, polyEnc]; simp only [List.length_reverse, listBitEnc_reverse_length]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hLE : (listBitEnc natEnc x.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [polyEnc] at h; clear * - h h1; omega
      have hmul : (x.2.length + 1) * ((listBitEnc natEnc x.2).length + 1) ≤ 3 * (D x ^ 2 * M x) := by
        calc _ ≤ D x * (3 * (D x * M x)) := Nat.mul_le_mul (by dsimp only [D]; omega) hLE
          _ = 3 * (D x ^ 2 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [polyEnc]; rw [listBitEnc_reverse_length]
      have h := hEncDM x; dsimp only [eIn] at h; rw [pairBitEnc_length] at h
      dsimp only [polyEnc] at h ⊢; omega)
    hRev hasTS_tmFPolyTrim
  have hH := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have htrL := fPolyTrim_length_le x.2.reverse
      have htrM := fPolyTrim_maxBits_le x.2.reverse
      rw [List.length_reverse] at htrL
      rw [hMaxRev] at htrM
      have hD : (fPolyTrim x.2.reverse).length + 1 ≤ D x := by dsimp only [D]; omega
      have hM : maxBits (fPolyTrim x.2.reverse) + (natEnc x.1.1.2).length + 1 ≤ M x := by dsimp only [M]; omega
      have h1 := Nat.mul_le_mul_left (x.1.1.1 + 1) (by have := Nat.pow_le_pow_left hM 2; omega :
        (maxBits (fPolyTrim x.2.reverse) + (natEnc x.1.1.2).length + 1) ^ 2 + (natEnc x.1.1.1).length + 1 ≤
          M x ^ 2 + (natEnc x.1.1.1).length + 1)
      have h2 := Nat.mul_le_mul hD (Nat.pow_le_pow_left hM 2)
      have h3 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) hM
      dsimp only [D, M] at h1 h2 h3 ⊢; clear * - h1 h2 h3; omega)
    (fun x => by
      dsimp only [L, D, M]
      have htrL := fPolyTrim_length_le x.2.reverse
      have htrM := fPolyTrim_maxBits_le x.2.reverse
      rw [List.length_reverse] at htrL; rw [hMaxRev] at htrM
      have hm := Nat.mul_le_mul
        (by dsimp only [D]; omega : (fPolyTrim x.2.reverse).length + 1 ≤ D x)
        (by dsimp only [M]; omega : maxBits (fPolyTrim x.2.reverse) + (natEnc x.1.1.2).length + 1 ≤ M x)
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hRP) hTr) hasTS_tmFPolyMonic
  have hLenH := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hHL := fPolyMonic_length_le (fPolyTrim x.2.reverse) x.1.1.1 x.1.1.2
      have htrL := fPolyTrim_length_le x.2.reverse
      rw [List.length_reverse] at htrL
      have hHM := fPolyMonic_maxBits_le (fPolyTrim x.2.reverse) x.1.1.1 x.1.1.2
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      set H := fPolyMonic (fPolyTrim x.2.reverse) x.1.1.1 x.1.1.2
      have hHE : (listBitEnc natEnc H).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc H).length ≤ 2 * (D x * M x) := by
          calc _ ≤ H.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [polyEnc] at h; clear * - h h1; omega
      have hmul : (H.length + 1) * ((listBitEnc natEnc H).length + 1) ≤ 3 * (D x ^ 2 * M x) := by
        calc _ ≤ D x * (3 * (D x * M x)) := Nat.mul_le_mul (by dsimp only [D]; omega) hHE
          _ = 3 * (D x ^ 2 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hHL := fPolyMonic_length_le (fPolyTrim x.2.reverse) x.1.1.1 x.1.1.2
      have htrL := fPolyTrim_length_le x.2.reverse; rw [List.length_reverse] at htrL
      have hHM := fPolyMonic_maxBits_le (fPolyTrim x.2.reverse) x.1.1.1 x.1.1.2
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      set H := fPolyMonic (fPolyTrim x.2.reverse) x.1.1.1 x.1.1.2
      have hHE : (listBitEnc natEnc H).length ≤ 2 * (D x * M x) := by
        have h : (polyEnc H).length ≤ 2 * (D x * M x) := by
          calc _ ≤ H.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        exact h
      dsimp only [D, M] at hHE h1 ⊢; clear * - hHE h1; omega)
    hH (hasTS_tmListLen natEnc 0 rfl)
  have hZero := hasTS_of_isLin hV (isLin_tmListNil eIn natEnc)
  have hR3p1 := hasTS_of_isLin hV (isLin_comp hR₃ isLin_tmAdd1)
  unfold tmLocatorToMonicRev
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_comp_lin hV hLenH isLin_tmLeOne) hZero
        (hasTS_cond hV (hasTS_comp_lin hV (hasTS_pair hV hR3p1 hLenH) isLin_tmNatLt) hZero hH)))

end SugiyamaTM

/-!
## Section 5: Deterministic Trace-Splitting Factorization (`tmFPolyTraceMod`, `tmTraceSplitOne`, `tmTraceSplit`)
-/

section TraceSplit

/-! ### 5.1 Modular Trace Polynomial (`fPolyTraceMod`, `tmFPolyTraceMod`) -/

/-- Repeated squaring-and-accumulating loop for `∑_{i < R₂} (a X)^{2^i} mod f`. -/
def fPolyTraceModLoop (R₂ P : ℕ) (f : List ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | rem + 1, cur, acc =>
    if P = 0 || (fPolyTrim f).isEmpty then acc
    else
      let cur' := fPolySqMod cur f R₂ P
      let acc' := fPolyAdd acc cur'
      fPolyTraceModLoop R₂ P f rem cur' acc'

/-- Compute `Tr_a(X) mod f(X) = ∑_{i=0}^{R₂-1} (a X)^{2^i} mod f(X)` over `F_2[x]/(P)[X]`. -/
def fPolyTraceMod (a : ℕ) (f : List ℕ) (R₂ P : ℕ) : List ℕ :=
  if R₂ = 0 || P = 0 || (fPolyTrim f).isEmpty then []
  else
    let init := (fPolyDivMod (fPolyTrim [f2Rem a P, 0]) f R₂ P).2
    fPolyTraceModLoop R₂ P f (R₂ - 1) init init

private lemma fPolyTraceModLoop_bounds {R₂ P : ℕ} (hP : P ≠ 0) {f : List ℕ} (hf : fPolyTrim f ≠ []) :
    ∀ (rem : ℕ) (cur acc : List ℕ),
      PolyTrimmed acc →
      acc.length < (fPolyTrim f).length →
      maxBits acc ≤ (natEnc P).length - 1 →
      let res := fPolyTraceModLoop R₂ P f rem cur acc
      PolyTrimmed res ∧ res.length < (fPolyTrim f).length ∧ maxBits res ≤ (natEnc P).length - 1 := by
  have hfe : (fPolyTrim f).isEmpty = false := by
    cases h : fPolyTrim f with | nil => exact absurd h hf | cons _ _ => rfl
  intro rem
  induction rem with
  | zero => intro _ acc htr hlen hmb; exact ⟨htr, hlen, hmb⟩
  | succ r ih =>
    intro cur acc _ hlen hmb
    unfold fPolyTraceModLoop; dsimp only; simp only [hP, decide_false, hfe, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hsqL := fPolySqMod_length_lt hP cur hf R₂
    have hsqM := fPolySqMod_maxBits_lt hP cur f R₂
    have haTr := fPolyAdd_trimmed acc (fPolySqMod cur f R₂ P)
    have haL := fPolyAdd_length_le acc (fPolySqMod cur f R₂ P)
    have haM := fPolyAdd_maxBits_le acc (fPolySqMod cur f R₂ P)
    exact ih _ _ haTr (by omega) (by omega)

private lemma fPolyTraceModLoop_arb_bounds (R₂ P : ℕ) (f : List ℕ) :
    ∀ (rem : ℕ) (cur acc : List ℕ),
      let res := fPolyTraceModLoop R₂ P f rem cur acc
      res.length ≤ max acc.length f.length ∧
      maxBits res ≤ max (maxBits acc) (natEnc P).length := by
  intro rem
  induction rem with
  | zero => intro _ acc; simp [fPolyTraceModLoop]
  | succ r ih =>
    intro cur acc
    unfold fPolyTraceModLoop; dsimp only
    by_cases hc : (decide (P = 0) || (fPolyTrim f).isEmpty) = true
    · simp only [hc, ↓reduceIte]; exact ⟨le_max_left _ _, le_max_left _ _⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hP : P ≠ 0 := by intro h0; apply hc; simp [h0]
      have hf : fPolyTrim f ≠ [] := by intro h0; apply hc; simp [h0]
      have hsqL : (fPolySqMod cur f R₂ P).length ≤ f.length := by
        have h1 := fPolySqMod_length_lt hP cur hf R₂
        have h2 := fPolyTrim_length_le f; omega
      have hsqM := fPolySqMod_maxBits_le cur f R₂ P
      have haL := fPolyAdd_length_le acc (fPolySqMod cur f R₂ P)
      have haM := fPolyAdd_maxBits_le acc (fPolySqMod cur f R₂ P)
      have hrec := ih (fPolySqMod cur f R₂ P) (fPolyAdd acc (fPolySqMod cur f R₂ P))
      exact ⟨by omega, by omega⟩

lemma fPolyTraceMod_bounds (a : ℕ) (f : List ℕ) (R₂ P : ℕ) :
    PolyTrimmed (fPolyTraceMod a f R₂ P) ∧
    (fPolyTraceMod a f R₂ P).length ≤ f.length ∧
    maxBits (fPolyTraceMod a f R₂ P) ≤ (natEnc P).length ∧
    (P ≠ 0 → maxBits (fPolyTraceMod a f R₂ P) ≤ (natEnc P).length - 1) ∧
    (P ≠ 0 → fPolyTrim f ≠ [] → (fPolyTraceMod a f R₂ P).length < (fPolyTrim f).length) := by
  unfold fPolyTraceMod; dsimp only
  by_cases hc : (decide (R₂ = 0) || decide (P = 0) || (fPolyTrim f).isEmpty) = true
  · simp only [hc, ↓reduceIte]
    refine ⟨trivial, by simp, by simp [maxBits], fun _ => by simp [maxBits], fun _ hf => ?_⟩
    simp only [List.length_nil]
    exact List.length_pos_iff.mpr hf
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hP : P ≠ 0 := by intro h0; apply hc; simp [h0]
    have hf_ne : fPolyTrim f ≠ [] := by intro h0; apply hc; simp [h0]
    set init := (fPolyDivMod (fPolyTrim [f2Rem a P, 0]) f R₂ P).2
    have hinit_tr : PolyTrimmed init := (fPolyDivMod_trimmed (fPolyTrim [f2Rem a P, 0]) f R₂ P).2
    have hinit_lt : init.length < (fPolyTrim f).length :=
      (fPolyDivMod_length_le (fPolyTrim [f2Rem a P, 0]) f R₂ P).2.2.2 hP hf_ne
    have hinit_M : maxBits init ≤ (natEnc P).length - 1 := by
      have h1 := (fPolyDivMod_maxBits_lt hP (fPolyTrim [f2Rem a P, 0]) f R₂).2
      have h2 := fPolyTrim_maxBits_le [f2Rem a P, 0]
      have h3 : maxBits [f2Rem a P, 0] ≤ (natEnc P).length - 1 := by
        have hrem := f2Rem_length_lt (a := a) hP
        simp only [maxBits, natEnc_length_zero]; omega
      dsimp only [init]; omega
    have hbd := fPolyTraceModLoop_bounds (R₂ := R₂) hP hf_ne (R₂ - 1) init init hinit_tr hinit_lt hinit_M
    have hfL := fPolyTrim_length_le f
    exact ⟨hbd.1, by omega, by omega, fun _ => hbd.2.2, fun _ _ => hbd.2.1⟩

private lemma poly_sq_mod_eq {F : Type*} [Field F] (p m : Polynomial F) :
    (p % m) ^ 2 % m = p ^ 2 % m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hdiv := EuclideanDomain.div_add_mod p m
    have hd1 := Polynomial.degree_mod_lt ((p % m) ^ 2) hm
    have hd2 := Polynomial.degree_mod_lt (p ^ 2) hm
    have hE1 := EuclideanDomain.div_add_mod ((p % m) ^ 2) m
    have hE2 := EuclideanDomain.div_add_mod (p ^ 2) m
    have hdvd : m ∣ ((p % m) ^ 2 % m - p ^ 2 % m) := by
      refine ⟨p ^ 2 / m - (p % m) ^ 2 / m - (p / m) * (p + p % m), ?_⟩
      linear_combination hE1 - hE2 + (p + p % m) * hdiv
    by_contra hne
    have hdiff_ne : (p % m) ^ 2 % m - p ^ 2 % m ≠ 0 := sub_ne_zero.mpr hne
    have hge : m.degree ≤ ((p % m) ^ 2 % m - p ^ 2 % m).degree := Polynomial.degree_le_of_dvd hdvd hdiff_ne
    have hlt : ((p % m) ^ 2 % m - p ^ 2 % m).degree < m.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hd1 hd2)
    exact not_lt_of_ge hge hlt

private lemma polyOfList_fPolyTraceModLoop {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    (α : AdjoinRoot (natToPolyF2 P)) {f : List ℕ} (hf_bd : PolyBounded R₂ f) (hf_ne : polyOfList P f ≠ 0)
    (rem j : ℕ) (cur acc : List ℕ)
    (hcur : let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
      polyOfList P cur = (Polynomial.C α * Polynomial.X) ^ (2 ^ j) % polyOfList P f)
    (hacc : let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
      polyOfList P acc = (∑ i ∈ Finset.range (j + 1), (Polynomial.C α * Polynomial.X) ^ (2 ^ i)) % polyOfList P f) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    polyOfList P (fPolyTraceModLoop R₂ P f rem cur acc) =
      (∑ i ∈ Finset.range (j + 1 + rem), (Polynomial.C α * Polynomial.X) ^ (2 ^ i)) % polyOfList P f := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hf_ne_list : fPolyTrim f ≠ [] := fun h0 => hf_ne (by rw [← polyOfList_fPolyTrim P f, h0]; rfl)
  have hfe : (fPolyTrim f).isEmpty = false := by
    cases h : fPolyTrim f with | nil => exact absurd h hf_ne_list | cons _ _ => rfl
  induction rem generalizing j cur acc with
  | zero => simpa [fPolyTraceModLoop] using hacc
  | succ r ih =>
    unfold fPolyTraceModLoop; dsimp only
    simp only [hP, decide_false, hfe, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hcur' : polyOfList P (fPolySqMod cur f R₂ P) =
        (Polynomial.C α * Polynomial.X) ^ (2 ^ (j + 1)) % polyOfList P f := by
      rw [polyOfList_fPolySqMod hIrr hdeg hR₂ cur hf_bd hf_ne, hcur, poly_sq_mod_eq, ← pow_mul,
        show 2 ^ j * 2 = 2 ^ (j + 1) by rw [pow_succ]]
    have hacc' : polyOfList P (fPolyAdd acc (fPolySqMod cur f R₂ P)) =
        (∑ i ∈ Finset.range (j + 1 + 1), (Polynomial.C α * Polynomial.X) ^ (2 ^ i)) % polyOfList P f := by
      rw [polyOfList_fPolyAdd, hacc, hcur', Finset.sum_range_succ _ (j + 1), Polynomial.add_mod]
    have hrec := ih (j + 1) _ _ hcur' hacc'
    rwa [show j + 1 + 1 + r = j + 1 + (r + 1) by omega] at hrec

/-- **Exact Algebraic Specification of `fPolyTraceMod`**:
For irreducible degree-`R₂` `P` (`R₂ ≥ 1`) and nonzero bounded `f`,
`polyOfList P (fPolyTraceMod a f R₂ P) = tracePoly (mkF P a) R₂ % polyOfList P f`. -/
theorem polyOfList_fPolyTraceMod {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    (a : ℕ) {f : List ℕ} (hf_bd : PolyBounded R₂ f) (hf_ne : polyOfList P f ≠ 0) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    polyOfList P (fPolyTraceMod a f R₂ P) = tracePoly (mkF P a) R₂ % polyOfList P f := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hf_ne_list : fPolyTrim f ≠ [] := fun h0 => hf_ne (by rw [← polyOfList_fPolyTrim P f, h0]; rfl)
  unfold fPolyTraceMod; dsimp only
  have hc : (decide (R₂ = 0) || decide (P = 0) || (fPolyTrim f).isEmpty) = false := by
    have h1 : decide (R₂ = 0) = false := decide_eq_false (by omega)
    have h2 : decide (P = 0) = false := decide_eq_false hP
    have h3 : (fPolyTrim f).isEmpty = false := by
      cases h : fPolyTrim f with | nil => exact absurd h hf_ne_list | cons _ _ => rfl
    simp [h1, h2, h3]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  have hinit : polyOfList P (fPolyDivMod (fPolyTrim [f2Rem a P, 0]) f R₂ P).2 =
      (Polynomial.C (mkF P a) * Polynomial.X) ^ (2 ^ 0) % polyOfList P f := by
    rw [(polyOfList_fPolyDivMod hIrr hdeg hR₂ _ hf_bd hf_ne).2, polyOfList_fPolyTrim]
    simp [polyOfList_cons, mkF_f2Rem, mkF_zero]
  have hacc0 : polyOfList P (fPolyDivMod (fPolyTrim [f2Rem a P, 0]) f R₂ P).2 =
      (∑ i ∈ Finset.range (0 + 1), (Polynomial.C (mkF P a) * Polynomial.X) ^ (2 ^ i)) % polyOfList P f := by
    simpa using hinit
  have h := polyOfList_fPolyTraceModLoop hIrr hdeg hR₂ (mkF P a) hf_bd hf_ne (R₂ - 1) 0 _ _ hinit hacc0
  rw [show 0 + 1 + (R₂ - 1) = R₂ by omega] at h
  exact h

private abbrev trStateEnc : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc polyEnc) (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))

private def fPolyTraceModStepFn (x : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ))) :
    (((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ))) ⊕ List ℕ :=
  if decide (x.2.1 = 0) then .inr x.2.2.2
  else if decide (x.1.1.2 = 0) then .inr x.2.2.2
  else if (fPolyTrim x.1.2).isEmpty then .inr x.2.2.2
  else
    let cur' := fPolySqMod x.2.2.1 x.1.2 x.1.1.1 x.1.1.2
    let acc' := fPolyAdd x.2.2.2 cur'
    .inl (x.1, (x.2.1 - 1, (cur', acc')))

private noncomputable def tmFPolyTraceModStep :
    TM2Spec trStateEnc (sumBitEnc trStateEnc polyEnc) fPolyTraceModStepFn :=
  let eCfg := pairBitEnc nat2Enc polyEnc
  let eBody := pairBitEnc natEnc (pairBitEnc polyEnc polyEnc)
  let mCfg := TM2Spec.fst eCfg eBody
  let mRP := TM2Spec.comp mCfg (TM2Spec.fst nat2Enc polyEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mF := TM2Spec.comp mCfg (TM2Spec.snd nat2Enc polyEnc)
  let mFT := TM2Spec.comp mF tmFPolyTrim
  let mBody := TM2Spec.snd eCfg eBody
  let mRem := TM2Spec.comp mBody (TM2Spec.fst natEnc (pairBitEnc polyEnc polyEnc))
  let mCA := TM2Spec.comp mBody (TM2Spec.snd natEnc (pairBitEnc polyEnc polyEnc))
  let mCur := TM2Spec.comp mCA (TM2Spec.fst polyEnc polyEnc)
  let mAcc := TM2Spec.comp mCA (TM2Spec.snd polyEnc polyEnc)
  let mCur' := TM2Spec.comp (TM2Spec.pair mRP (TM2Spec.pair mCur mF)) tmFPolySqMod
  let mAcc' := TM2Spec.comp (TM2Spec.pair mAcc mCur') tmFPolyAdd
  let mRet := TM2Spec.comp mAcc (tmInr trStateEnc polyEnc)
  let mNext := TM2Spec.comp
    (TM2Spec.pair mCfg (TM2Spec.pair (TM2Spec.comp mRem tmSub1) (TM2Spec.pair mCur' mAcc')))
    (tmInl trStateEnc polyEnc)
  let mFull := TM2Spec.cond (TM2Spec.comp mRem tmIsZero) mRet
    (TM2Spec.cond (TM2Spec.comp mP tmIsZero) mRet
      (TM2Spec.cond (TM2Spec.comp mFT (tmListIsNil natEnc)) mRet mNext))
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFPolyTraceModStep :
    HasTS
      (fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) =>
        let D := x.1.2.length + x.2.2.1.length + x.2.2.2.length + 1
        let M := maxBits x.1.2 + maxBits x.2.2.1 + maxBits x.2.2.2 + (natEnc x.1.1.2).length + 1
        (x.1.1.1 + 1) * (M ^ 2 + (natEnc x.1.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M +
          (natEnc x.2.1).length)
      (fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) =>
        let D := x.1.2.length + x.2.2.1.length + x.2.2.2.length + 1
        let M := maxBits x.1.2 + maxBits x.2.2.1 + maxBits x.2.2.2 + (natEnc x.1.1.2).length + 1
        D * M + (natEnc x.1.1.1).length + (natEnc x.2.1).length)
      tmFPolyTraceModStep := by
  let D : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    x.1.2.length + x.2.2.1.length + x.2.2.2.length + 1
  let M : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    maxBits x.1.2 + maxBits x.2.2.1 + maxBits x.2.2.2 + (natEnc x.1.1.2).length + 1
  let T : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x +
      (natEnc x.2.1).length
  let L : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    D x * M x + (natEnc x.1.1.1).length + (natEnc x.2.1).length
  have hEncDM : ∀ x, (trStateEnc x).length + 1 ≤ 40 * L x := fun x => by
    dsimp only [L, D, M, trStateEnc]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hfE : (polyEnc x.1.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.1.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hcE : (polyEnc x.2.2.1).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have haE : (polyEnc x.2.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]
    dsimp only [D, M] at h1 hfE hcE haE hP ⊢; clear * - h1 hfE hcE haE hP; omega
  have hV : ValidTL trStateEnc (fun x => 40 * T x) (fun x => 40 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  let eCfg := pairBitEnc nat2Enc polyEnc
  let eBody := pairBitEnc natEnc (pairBitEnc polyEnc polyEnc)
  have hCfg : IsLin (TM2Spec.fst eCfg eBody) := isLin_fst _ _
  have hRP := isLin_comp hCfg (isLin_fst nat2Enc polyEnc)
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hF := isLin_comp hCfg (isLin_snd nat2Enc polyEnc)
  have hFT := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hfE : (polyEnc x.1.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.1.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.1.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        clear * - h h1; omega
      have hDsq : x.1.2.length + 1 ≤ D x ^ 2 := by
        have : x.1.2.length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : (x.1.2.length + 1) * ((polyEnc x.1.2).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hDsq hfE
          _ = 3 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      have h := hEncDM x; dsimp only [trStateEnc] at h
      rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length] at h; omega)
    (hasTS_of_isLin hV hF) hasTS_tmFPolyTrim
  have hBody : IsLin (TM2Spec.snd eCfg eBody) := isLin_snd _ _
  have hRem := isLin_comp hBody (isLin_fst natEnc (pairBitEnc polyEnc polyEnc))
  have hCA := isLin_comp hBody (isLin_snd natEnc (pairBitEnc polyEnc polyEnc))
  have hCur := isLin_comp hCA (isLin_fst polyEnc polyEnc)
  have hAcc := isLin_comp hCA (isLin_snd polyEnc polyEnc)
  have hCur' := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hD : x.2.2.1.length + x.1.2.length + 1 ≤ D x := by dsimp only [D]; omega
      have hM : maxBits x.2.2.1 + maxBits x.1.2 + (natEnc x.1.1.2).length + 1 ≤ M x := by dsimp only [M]; omega
      have h1 := Nat.mul_le_mul_left (x.1.1.1 + 1) (by have := Nat.pow_le_pow_left hM 2; omega :
        (maxBits x.2.2.1 + maxBits x.1.2 + (natEnc x.1.1.2).length + 1) ^ 2 + (natEnc x.1.1.1).length + 1 ≤
          M x ^ 2 + (natEnc x.1.1.1).length + 1)
      have h2 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hM 2)
      have h3 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 3) hM
      dsimp only [D, M] at h1 h2 h3 ⊢; clear * - h1 h2 h3; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hm := Nat.mul_le_mul
        (by dsimp only [D]; omega : x.2.2.1.length + x.1.2.length + 1 ≤ D x)
        (by dsimp only [M]; omega : maxBits x.2.2.1 + maxBits x.1.2 + (natEnc x.1.1.2).length + 1 ≤ M x)
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_pair hV (hasTS_of_isLin hV hCur) (hasTS_of_isLin hV hF)))
    hasTS_tmFPolySqMod
  have hSqLen : ∀ x : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)),
      (fPolySqMod x.2.2.1 x.1.2 x.1.1.1 x.1.1.2).length ≤ 2 * x.2.2.1.length := fun x => by
    unfold fPolySqMod
    exact le_trans (fPolyDivMod_length_le _ _ _ _).2.1
      (by have := fPolyMul_length_le x.2.2.1 x.2.2.1 x.1.1.2; omega)
  have hAcc' := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [T, D, M]
      have hsqL := hSqLen x
      have hsqM := fPolySqMod_maxBits_le x.2.2.1 x.1.2 x.1.1.1 x.1.1.2
      set sqp := fPolySqMod x.2.2.1 x.1.2 x.1.1.1 x.1.1.2
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hsqE : (polyEnc sqp).length ≤ 4 * (D x * M x) := by
        calc _ ≤ sqp.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ (2 * D x) * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 4 * (D x * M x) := by ring
      have haE : (polyEnc x.2.2.2).length ≤ 2 * (D x * M x) := by
        calc _ ≤ x.2.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      have hDsum : x.2.2.2.length + sqp.length + 1 ≤ 2 * D x ^ 2 := by
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        dsimp only [D] at this ⊢; omega
      have hmul : (x.2.2.2.length + sqp.length + 1) * ((polyEnc x.2.2.2).length + (polyEnc sqp).length + 1) ≤
          14 * (D x ^ 3 * M x) := by
        calc _ ≤ (2 * D x ^ 2) * (7 * (D x * M x)) := Nat.mul_le_mul hDsum (by clear * - hsqE haE h1; omega)
          _ = 14 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hsqL := hSqLen x
      have hsqM := fPolySqMod_maxBits_le x.2.2.1 x.1.2 x.1.1.1 x.1.1.2
      set sqp := fPolySqMod x.2.2.1 x.1.2 x.1.1.1 x.1.1.2
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hsqE : (polyEnc sqp).length ≤ 4 * (D x * M x) := by
        calc _ ≤ sqp.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ (2 * D x) * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 4 * (D x * M x) := by ring
      have haE : (polyEnc x.2.2.2).length ≤ 2 * (D x * M x) := by
        calc _ ≤ x.2.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      dsimp only [D, M] at hsqE haE h1 ⊢; clear * - hsqE haE h1; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hAcc) hCur') hasTS_tmFPolyAdd
  have hRet := hasTS_of_isLin hV (isLin_comp hAcc (isLin_inr trStateEnc polyEnc))
  have hNext := hasTS_comp_lin hV
    (hasTS_pair hV (hasTS_of_isLin hV hCfg)
      (hasTS_pair hV (hasTS_of_isLin hV (isLin_comp hRem isLin_tmSub1)) (hasTS_pair hV hCur' hAcc')))
    (isLin_inl trStateEnc polyEnc)
  unfold tmFPolyTraceModStep
  exact hasTS_mono 40 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hRem isLin_tmIsZero)) hRet
        (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero)) hRet
          (hasTS_cond hV (hasTS_comp_lin hV hFT (isLin_tmListIsNil natEnc)) hRet hNext))))

private noncomputable def tmFPolyTraceModLoop :
    TM2Spec trStateEnc polyEnc (fun x => fPolyTraceModLoop x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let D₀ : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    x.1.2.length + x.2.2.1.length + x.2.2.2.length + 1
  let Mmax : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    max (maxBits x.1.2) (max (maxBits x.2.2.1) (max (maxBits x.2.2.2) (natEnc x.1.1.2).length)) + 1
  let W : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    100 * (D₀ x * Mmax x) + 8 * (natEnc x.1.1.1).length + 8 * (natEnc x.2.1).length
  let Tmax : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    (x.1.1.1 + 1) * ((5 * Mmax x) ^ 2 + (natEnc x.1.1.1).length + 1) +
      (3 * D₀ x) ^ 2 * (5 * Mmax x) ^ 2 + (3 * D₀ x) ^ 3 * (5 * Mmax x) + W x
  let Inv : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) →
      ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → Prop := fun x₀ y =>
    y.1 = x₀.1 ∧ y.2.1 ≤ x₀.2.1 ∧
    y.2.2.1.length ≤ D₀ x₀ ∧ y.2.2.2.length ≤ D₀ x₀ ∧
    maxBits y.2.2.1 + 1 ≤ Mmax x₀ ∧ maxBits y.2.2.2 + 1 ≤ Mmax x₀
  tmLoopTS
    (fun x => fPolyTraceModLoop x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    tmFPolyTraceModStep hasTS_tmFPolyTraceModStep
    Inv (fun y => y.2.1) (fun x₀ => x₀.2.1 + 1) Tmax W
    (fun x₀ => by dsimp only [Inv, D₀, Mmax]; exact ⟨rfl, le_rfl, by omega, by omega, by omega, by omega⟩)
    (fun _ => le_rfl)
    (fun x₀ y hInv => by
      rcases hInv with ⟨h1, hremLe, hl1, hl2, hm1, hm2⟩
      have hyR2 : y.1.1.1 = x₀.1.1.1 := congrArg (fun p => p.1.1) h1
      have hyP : y.1.1.2 = x₀.1.1.2 := congrArg (fun p => p.1.2) h1
      have hyF : y.1.2 = x₀.1.2 := congrArg Prod.snd h1
      have hremEnc : (natEnc y.2.1).length ≤ (natEnc x₀.2.1).length := natEnc_length_mono hremLe
      have hDy : y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1 ≤ 3 * D₀ x₀ := by
        rw [hyF]; dsimp only [D₀] at hl1 hl2 ⊢; omega
      have hMy : maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc x₀.1.1.2).length + 1 ≤ 5 * Mmax x₀ := by
        rw [hyF]; dsimp only [Mmax] at hm1 hm2 ⊢; omega
      have hT : (y.1.1.1 + 1) * ((maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc y.1.1.2).length + 1) ^ 2 +
            (natEnc y.1.1.1).length + 1) +
          (y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1) ^ 2 *
            (maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc y.1.1.2).length + 1) ^ 2 +
          (y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1) ^ 3 *
            (maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc y.1.1.2).length + 1) +
          (natEnc y.2.1).length ≤ Tmax x₀ := by
        rw [hyR2, hyP]; dsimp only [Tmax, W]
        have hA := Nat.mul_le_mul_left (x₀.1.1.1 + 1) (by have := Nat.pow_le_pow_left hMy 2; omega :
          (maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc x₀.1.1.2).length + 1) ^ 2 +
            (natEnc x₀.1.1.1).length + 1 ≤ (5 * Mmax x₀) ^ 2 + (natEnc x₀.1.1.1).length + 1)
        have hB := Nat.mul_le_mul (Nat.pow_le_pow_left hDy 2) (Nat.pow_le_pow_left hMy 2)
        have hC := Nat.mul_le_mul (Nat.pow_le_pow_left hDy 3) hMy
        clear * - hA hB hC hremEnc; omega
      have hS : (y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1) *
          (maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc y.1.1.2).length + 1) +
          (natEnc y.1.1.1).length + (natEnc y.2.1).length ≤ W x₀ := by
        rw [hyR2, hyP]; dsimp only [W]
        have hm : (y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1) *
            (maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc x₀.1.1.2).length + 1) ≤
            15 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ (3 * D₀ x₀) * (5 * Mmax x₀) := Nat.mul_le_mul hDy hMy
            _ = 15 * (D₀ x₀ * Mmax x₀) := by ring
        clear * - hm hremEnc; omega
      have hEncY : (trStateEnc y).length ≤ W x₀ := by
        dsimp only [W, trStateEnc]
        have h1DM : 1 ≤ D₀ x₀ * Mmax x₀ := Nat.mul_pos (by dsimp only [D₀]; omega) (by dsimp only [Mmax]; omega)
        have hfE : (polyEnc y.1.2).length ≤ 2 * (D₀ x₀ * Mmax x₀) := by
          rw [hyF]
          calc _ ≤ x₀.1.2.length * (2 * Mmax x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [Mmax]; omega))
            _ ≤ D₀ x₀ * (2 * Mmax x₀) := Nat.mul_le_mul_right _ (by dsimp only [D₀]; omega)
            _ = 2 * (D₀ x₀ * Mmax x₀) := by ring
        have hcE : (polyEnc y.2.2.1).length ≤ 2 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ y.2.2.1.length * (2 * Mmax x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
            _ ≤ D₀ x₀ * (2 * Mmax x₀) := Nat.mul_le_mul_right _ hl1
            _ = 2 * (D₀ x₀ * Mmax x₀) := by ring
        have haE : (polyEnc y.2.2.2).length ≤ 2 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ y.2.2.2.length * (2 * Mmax x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
            _ ≤ D₀ x₀ * (2 * Mmax x₀) := Nat.mul_le_mul_right _ hl2
            _ = 2 * (D₀ x₀ * Mmax x₀) := by ring
        have hP : (natEnc x₀.1.1.2).length + 1 ≤ D₀ x₀ * Mmax x₀ :=
          le_trans (by dsimp only [Mmax]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D₀]; omega))
        rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length, hyR2, hyP]
        clear * - hfE hcE haE hP h1DM hremEnc; omega
      refine ⟨hT, hS, hEncY, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [fPolyTraceModStepFn]
      cases hr : y.2.1 with
      | zero => simp [fPolyTraceModLoop]
      | succ r =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, Nat.add_sub_cancel]
        by_cases hP : y.1.1.2 = 0
        · simp [fPolyTraceModLoop, hP]
        · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hf : (fPolyTrim y.1.2).isEmpty = true
          · simp [fPolyTraceModLoop, hP, hf]
          · simp only [hf, Bool.false_eq_true, ↓reduceIte]
            have hf_ne : fPolyTrim y.1.2 ≠ [] := fun h0 => hf (by simp [h0])
            have hsqL : (fPolySqMod y.2.2.1 y.1.2 y.1.1.1 y.1.1.2).length ≤ y.1.2.length := by
              have h1 := fPolySqMod_length_lt hP y.2.2.1 hf_ne y.1.1.1
              have h2 := fPolyTrim_length_le y.1.2; omega
            have hsqM := fPolySqMod_maxBits_le y.2.2.1 y.1.2 y.1.1.1 y.1.1.2
            have haL := fPolyAdd_length_le y.2.2.2 (fPolySqMod y.2.2.1 y.1.2 y.1.1.1 y.1.1.2)
            have haM := fPolyAdd_maxBits_le y.2.2.2 (fPolySqMod y.2.2.1 y.1.2 y.1.1.1 y.1.1.2)
            have hfL_le : y.1.2.length ≤ D₀ x₀ := by rw [hyF]; dsimp only [D₀]; omega
            have hP_le : (natEnc y.1.1.2).length + 1 ≤ Mmax x₀ := by rw [hyP]; dsimp only [Mmax]; omega
            refine ⟨⟨h1, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
            · dsimp only; omega
            · dsimp only; omega
            · dsimp only; omega
            · dsimp only; omega
            · dsimp only; omega
            · simp only [fPolyTraceModLoop, hP, decide_false, hf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            · omega)

/-- Compiled `TM2Spec` for `fPolyTraceMod a f R₂ P` taking `((R₂, P), (a, f))`. -/
noncomputable def tmFPolyTraceMod :
    TM2Spec (pairBitEnc nat2Enc (pairBitEnc natEnc polyEnc)) polyEnc
      (fun x => fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) :=
  let eIn := pairBitEnc nat2Enc (pairBitEnc natEnc polyEnc)
  let mRP := TM2Spec.fst nat2Enc (pairBitEnc natEnc polyEnc)
  let mR₂ := TM2Spec.comp mRP (TM2Spec.fst natEnc natEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mAF := TM2Spec.snd nat2Enc (pairBitEnc natEnc polyEnc)
  let mA := TM2Spec.comp mAF (TM2Spec.fst natEnc polyEnc)
  let mF := TM2Spec.comp mAF (TM2Spec.snd natEnc polyEnc)
  let mFT := TM2Spec.comp mF tmFPolyTrim
  let mZero := tmListNil eIn natEnc
  let mARem := TM2Spec.comp (TM2Spec.pair mA mP) tmF2Rem
  let mLin := TM2Spec.comp
    (TM2Spec.pair mARem
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const eIn natEnc 0) mZero) (tmListCons natEnc)))
    (tmListCons natEnc)
  let mLinT := TM2Spec.comp mLin tmFPolyTrim
  let mInit := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mRP (TM2Spec.pair mLinT mF)) tmFPolyDivMod)
    (TM2Spec.snd polyEnc polyEnc)
  let mLoopIn := TM2Spec.pair (TM2Spec.pair mRP mF)
    (TM2Spec.pair (TM2Spec.comp mR₂ tmSub1) (TM2Spec.pair mInit mInit))
  let mRun := TM2Spec.comp mLoopIn tmFPolyTraceModLoop
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mR₂ tmIsZero) mZero
      (TM2Spec.cond (TM2Spec.comp mP tmIsZero) mZero
        (TM2Spec.cond (TM2Spec.comp mFT (tmListIsNil natEnc)) mZero mRun))
  mFull.weaken (fun x => by
      dsimp only [mFull, mRun, mLoopIn, mInit, mLinT, mLin, mARem, mZero, mFT, mF, mA, mAF, mP,
        mR₂, mRP, fPolyTraceMod, TM2Spec.cond, TM2Spec.comp, TM2Spec.pair, TM2Spec.fst, TM2Spec.snd,
        TM2Spec.const]
      by_cases hR2 : x.1.1 = 0 <;> by_cases hP : x.1.2 = 0 <;>
        by_cases hf : (fPolyTrim x.2.2).isEmpty = true <;> simp [hR2, hP, hf])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFPolyTraceModLoop :
    HasTS
      (fun y : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) =>
        let Dy := y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1
        let My := max (maxBits y.1.2) (max (maxBits y.2.2.1) (max (maxBits y.2.2.2) (natEnc y.1.1.2).length)) + 1
        (y.2.1 + 1) * ((y.1.1.1 + 1) * (My ^ 2 + (natEnc y.1.1.1).length + 1) +
          Dy ^ 2 * My ^ 2 + Dy ^ 3 * My + (natEnc y.2.1).length))
      (fun y : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) =>
        let Dy := y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1
        let My := max (maxBits y.1.2) (max (maxBits y.2.2.1) (max (maxBits y.2.2.2) (natEnc y.1.1.2).length)) + 1
        Dy * My + (natEnc y.1.1.1).length + (natEnc y.2.1).length)
      tmFPolyTraceModLoop := by
  unfold tmFPolyTraceModLoop
  refine hasTS_mono 1200 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
    ⟨1, fun y => by
      set Dy := y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1
      set My := max (maxBits y.1.2) (max (maxBits y.2.2.1) (max (maxBits y.2.2.2) (natEnc y.1.1.2).length)) + 1
      have hbd := fPolyTraceModLoop_arb_bounds y.1.1.1 y.1.1.2 y.1.2 y.2.1 y.2.2.1 y.2.2.2
      have hE : (polyEnc (fPolyTraceModLoop y.1.1.1 y.1.1.2 y.1.2 y.2.1 y.2.2.1 y.2.2.2)).length ≤ 2 * (Dy * My) := by
        calc _ ≤ _ * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      dsimp only [Dy, My] at hE ⊢; clear * - hE; omega⟩)
  · intro y
    set Dy := y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1
    set My := max (maxBits y.1.2) (max (maxBits y.2.2.1) (max (maxBits y.2.2.2) (natEnc y.1.1.2).length)) + 1
    have h1DM : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
    have hDM_le : Dy * My ≤ Dy ^ 2 * My ^ 2 :=
      Nat.mul_le_mul (by dsimp only [Dy]; nlinarith) (by dsimp only [My]; nlinarith)
    have hR2_le : (natEnc y.1.1.1).length ≤ (y.1.1.1 + 1) * (My ^ 2 + (natEnc y.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have hEncY : (trStateEnc y).length ≤ 100 * (Dy * My) + 8 * (natEnc y.1.1.1).length + 8 * (natEnc y.2.1).length := by
      have hfE : (polyEnc y.1.2).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.1.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have hcE : (polyEnc y.2.2.1).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have haE : (polyEnc y.2.2.2).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have hP : (natEnc y.1.1.2).length + 1 ≤ Dy * My :=
        le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
      dsimp only [trStateEnc]
      rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]
      clear * - hfE hcE haE hP h1DM; omega
    set Core := (y.1.1.1 + 1) * (My ^ 2 + (natEnc y.1.1.1).length + 1) +
      Dy ^ 2 * My ^ 2 + Dy ^ 3 * My + (natEnc y.2.1).length
    have hA : (y.1.1.1 + 1) * ((5 * My) ^ 2 + (natEnc y.1.1.1).length + 1) ≤ 25 * Core := by
      have hsq : (5 * My) ^ 2 = 25 * My ^ 2 := by ring
      have h1 : (y.1.1.1 + 1) * ((5 * My) ^ 2 + (natEnc y.1.1.1).length + 1) ≤
          25 * ((y.1.1.1 + 1) * (My ^ 2 + (natEnc y.1.1.1).length + 1)) := by
        rw [hsq]
        calc _ ≤ (y.1.1.1 + 1) * (25 * (My ^ 2 + (natEnc y.1.1.1).length + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 25 * ((y.1.1.1 + 1) * (My ^ 2 + (natEnc y.1.1.1).length + 1)) := by ring
      dsimp only [Core]; clear * - h1; omega
    have hB : (3 * Dy) ^ 2 * (5 * My) ^ 2 ≤ 225 * Core := by
      have : (3 * Dy) ^ 2 * (5 * My) ^ 2 = 225 * (Dy ^ 2 * My ^ 2) := by ring
      dsimp only [Core]; rw [this]; omega
    have hC : (3 * Dy) ^ 3 * (5 * My) ≤ 135 * Core := by
      have : (3 * Dy) ^ 3 * (5 * My) = 135 * (Dy ^ 3 * My) := by ring
      dsimp only [Core]; rw [this]; omega
    have hW_Core : 100 * (Dy * My) + 8 * (natEnc y.1.1.1).length + 8 * (natEnc y.2.1).length ≤ 100 * Core := by
      dsimp only [Core]; clear * - hDM_le hR2_le; omega
    have h1_Core : 1 ≤ Core := by dsimp only [Core]; clear * - h1DM hDM_le; omega
    have hSt : (y.1.1.1 + 1) * ((5 * My) ^ 2 + (natEnc y.1.1.1).length + 1) +
          (3 * Dy) ^ 2 * (5 * My) ^ 2 + (3 * Dy) ^ 3 * (5 * My) +
          (100 * (Dy * My) + 8 * (natEnc y.1.1.1).length + 8 * (natEnc y.2.1).length) + 1 ≤
        500 * Core := by clear * - hA hB hC hW_Core h1_Core; omega
    have hMul : (y.2.1 + 1) *
          ((y.1.1.1 + 1) * ((5 * My) ^ 2 + (natEnc y.1.1.1).length + 1) +
            (3 * Dy) ^ 2 * (5 * My) ^ 2 + (3 * Dy) ^ 3 * (5 * My) +
            (100 * (Dy * My) + 8 * (natEnc y.1.1.1).length + 8 * (natEnc y.2.1).length) + 1) ≤
        500 * ((y.2.1 + 1) * Core) := by
      calc _ ≤ (y.2.1 + 1) * (500 * Core) := Nat.mul_le_mul_left _ hSt
        _ = 500 * ((y.2.1 + 1) * Core) := by ring
    have hCore_le : Core ≤ (y.2.1 + 1) * Core := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [Core, Dy, My] at hMul hCore_le hW_Core hEncY h1_Core ⊢
    clear * - hMul hCore_le hW_Core hEncY h1_Core; omega
  · intro y
    set Dy := y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1
    set My := max (maxBits y.1.2) (max (maxBits y.2.2.1) (max (maxBits y.2.2.2) (natEnc y.1.1.2).length)) + 1
    have h1DM : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
    have hfE : (polyEnc y.1.2).length ≤ 2 * (Dy * My) := by
      calc _ ≤ y.1.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
        _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
        _ = 2 * (Dy * My) := by ring
    have hcE : (polyEnc y.2.2.1).length ≤ 2 * (Dy * My) := by
      calc _ ≤ y.2.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
        _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
        _ = 2 * (Dy * My) := by ring
    have haE : (polyEnc y.2.2.2).length ≤ 2 * (Dy * My) := by
      calc _ ≤ y.2.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
        _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
        _ = 2 * (Dy * My) := by ring
    have hP : (natEnc y.1.1.2).length + 1 ≤ Dy * My :=
      le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
    dsimp only [trStateEnc]
    rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]
    dsimp only [Dy, My] at hfE hcE haE hP h1DM ⊢; clear * - hfE hcE haE hP h1DM; omega

private lemma hasTS_tmFPolyTraceMod :
    HasTS
      (fun x : (ℕ × ℕ) × (ℕ × List ℕ) =>
        let D := x.2.2.length + 1
        let M := maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1
        (x.1.1 + 1) * ((x.1.1 + 1) * (M ^ 2 + (natEnc x.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M))
      (fun x : (ℕ × ℕ) × (ℕ × List ℕ) =>
        let D := x.2.2.length + 1
        let M := maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1
        D * M + (natEnc x.1.1).length)
      tmFPolyTraceMod := by
  let eIn := pairBitEnc nat2Enc (pairBitEnc natEnc polyEnc)
  let D : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x => x.2.2.length + 1
  let M : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x =>
    maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1
  let T : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x =>
    (x.1.1 + 1) * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x)
  let L : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x => D x * M x + (natEnc x.1.1).length
  have hEncDM : ∀ x, (eIn x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [eIn, L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hfE : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hAP : (natEnc x.1.2).length + (natEnc x.2.1).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
    dsimp only [D, M] at h1 hfE hAP ⊢; clear * - h1 hfE hAP; omega
  have hV : ValidTL eIn (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x ≤ T x :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [T] at h3; clear * - h1 h2 h3; omega
  have hRP : IsLin (TM2Spec.fst nat2Enc (pairBitEnc natEnc polyEnc)) := isLin_fst _ _
  have hR₂ := isLin_comp hRP (isLin_fst natEnc natEnc)
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hAF : IsLin (TM2Spec.snd nat2Enc (pairBitEnc natEnc polyEnc)) := isLin_snd _ _
  have hA := isLin_comp hAF (isLin_fst natEnc polyEnc)
  have hF := isLin_comp hAF (isLin_snd natEnc polyEnc)
  have hFT := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hfE : (polyEnc x.2.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        clear * - h h1; omega
      have hDsq : x.2.2.length + 1 ≤ D x ^ 2 := by
        have : x.2.2.length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : (x.2.2.length + 1) * ((polyEnc x.2.2).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hDsq hfE
          _ = 3 * (D x ^ 3 * M x) := by ring
      have hT : D x ^ 3 * M x ≤ T x :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [T, D, M] at hmul hT ⊢; clear * - hmul hT; omega)
    (fun x => by
      have h := hEncDM x; dsimp only [eIn] at h; rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length] at h; omega)
    (hasTS_of_isLin hV hF) hasTS_tmFPolyTrim
  have hZero := hasTS_of_isLin hV (isLin_tmListNil eIn natEnc)
  have hARem := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hsq : ((natEnc x.2.1).length + (natEnc x.1.2).length + 1) ^ 2 ≤ M x ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      have hM2 : M x ^ 2 ≤ D x ^ 2 * M x ^ 2 := Nat.le_mul_of_pos_left _ (by dsimp only [D]; positivity)
      have hT : D x ^ 2 * M x ^ 2 ≤ T x := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [T, D, M] at hsq hM2 hT ⊢; clear * - hsq hM2 hT; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hm : (natEnc x.2.1).length + (natEnc x.1.2).length + 1 ≤ D x * M x :=
        le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hA) (hasTS_of_isLin hV hP)) hasTS_tmF2Rem
  have hLin := hasTS_comp_lin hV
    (hasTS_pair hV hARem
      (hasTS_of_isLin hV (isLin_comp (isLin_pair (isLin_const eIn natEnc 0) (isLin_tmListNil eIn natEnc))
        (isLin_tmListCons natEnc))))
    (isLin_tmListCons natEnc)
  have hLinT := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hrem := f2Rem_length_le x.2.1 x.1.2
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hE : (polyEnc [f2Rem x.2.1 x.1.2, 0]).length ≤ 4 * M x := by
        have h := polyEnc_length_le_mul_maxBits [f2Rem x.2.1 x.1.2, 0]
        simp only [List.length_cons, List.length_nil, maxBits, natEnc_length_zero] at h
        dsimp only [M]; omega
      have hM : M x ≤ D x ^ 3 * M x := Nat.le_mul_of_pos_left _ (by dsimp only [D]; positivity)
      have hT : D x ^ 3 * M x ≤ T x := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      simp only [List.length_cons, List.length_nil]
      dsimp only [T, D, M] at hE hM hT h1 ⊢; clear * - hE hM hT h1; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hrem := f2Rem_length_le x.2.1 x.1.2
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hE : (polyEnc [f2Rem x.2.1 x.1.2, 0]).length ≤ 4 * (D x * M x) := by
        have h := polyEnc_length_le_mul_maxBits [f2Rem x.2.1 x.1.2, 0]
        simp only [List.length_cons, List.length_nil, maxBits, natEnc_length_zero] at h
        have hM : M x ≤ D x * M x := Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega)
        dsimp only [M] at hM ⊢; clear * - h hrem hM; omega
      dsimp only [D, M] at hE h1 ⊢; clear * - hE h1; omega)
    hLin hasTS_tmFPolyTrim
  have hInit := hasTS_comp_lin hV
    (hasTS_comp_gen hV 4
      (fun x => by
        dsimp only [T, D, M]
        have hrem := f2Rem_length_le x.2.1 x.1.2
        have hlL : (fPolyTrim [f2Rem x.2.1 x.1.2, 0]).length ≤ 2 := by
          have := fPolyTrim_length_le [f2Rem x.2.1 x.1.2, 0]; simp at this; omega
        have hlM : maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) ≤ M x := by
          have h1 := fPolyTrim_maxBits_le [f2Rem x.2.1 x.1.2, 0]
          simp only [maxBits, natEnc_length_zero] at h1; dsimp only [M]; omega
        have hD : (fPolyTrim [f2Rem x.2.1 x.1.2, 0]).length + x.2.2.length + 1 ≤ 3 * D x := by dsimp only [D]; omega
        have hM : maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) + maxBits x.2.2 + (natEnc x.1.2).length + 1 ≤ 2 * M x := by
          dsimp only [M] at hlM ⊢; omega
        have h1 : (x.1.1 + 1) * ((maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) + maxBits x.2.2 + (natEnc x.1.2).length + 1) ^ 2 +
              (natEnc x.1.1).length + 1) ≤ 4 * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1)) := by
          have hsq : (maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) + maxBits x.2.2 + (natEnc x.1.2).length + 1) ^ 2 ≤ 4 * M x ^ 2 := by
            calc _ ≤ (2 * M x) ^ 2 := Nat.pow_le_pow_left hM 2
              _ = 4 * M x ^ 2 := by ring
          calc _ ≤ (x.1.1 + 1) * (4 * (M x ^ 2 + (natEnc x.1.1).length + 1)) := Nat.mul_le_mul_left _ (by clear * - hsq; omega)
            _ = 4 * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1)) := by ring
        have h2 : ((fPolyTrim [f2Rem x.2.1 x.1.2, 0]).length + x.2.2.length + 1) ^ 2 *
              (maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) + maxBits x.2.2 + (natEnc x.1.2).length + 1) ^ 2 ≤
            36 * (D x ^ 2 * M x ^ 2) := by
          calc _ ≤ (3 * D x) ^ 2 * (2 * M x) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hM 2)
            _ = 36 * (D x ^ 2 * M x ^ 2) := by ring
        have h3 : ((fPolyTrim [f2Rem x.2.1 x.1.2, 0]).length + x.2.2.length + 1) ^ 3 *
              (maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) + maxBits x.2.2 + (natEnc x.1.2).length + 1) ≤
            54 * (D x ^ 3 * M x) := by
          calc _ ≤ (3 * D x) ^ 3 * (2 * M x) := Nat.mul_le_mul (Nat.pow_le_pow_left hD 3) hM
            _ = 54 * (D x ^ 3 * M x) := by ring
        have hCore : (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x ≤ T x :=
          Nat.le_mul_of_pos_left _ (by omega)
        dsimp only [T, D, M] at h1 h2 h3 hCore ⊢; clear * - h1 h2 h3 hCore; omega)
      (fun x => by
        dsimp only [L, D, M]
        have hrem := f2Rem_length_le x.2.1 x.1.2
        have hlL : (fPolyTrim [f2Rem x.2.1 x.1.2, 0]).length ≤ 2 := by
          have := fPolyTrim_length_le [f2Rem x.2.1 x.1.2, 0]; simp at this; omega
        have hlM : maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) ≤ M x := by
          have h1 := fPolyTrim_maxBits_le [f2Rem x.2.1 x.1.2, 0]
          simp only [maxBits, natEnc_length_zero] at h1; dsimp only [M]; omega
        have hD : (fPolyTrim [f2Rem x.2.1 x.1.2, 0]).length + x.2.2.length + 1 ≤ 3 * D x := by dsimp only [D]; omega
        have hM : maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) + maxBits x.2.2 + (natEnc x.1.2).length + 1 ≤ 2 * M x := by
          dsimp only [M] at hlM ⊢; omega
        have hm : ((fPolyTrim [f2Rem x.2.1 x.1.2, 0]).length + x.2.2.length + 1) *
            (maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) + maxBits x.2.2 + (natEnc x.1.2).length + 1) ≤ 6 * (D x * M x) := by
          calc _ ≤ (3 * D x) * (2 * M x) := Nat.mul_le_mul hD hM
            _ = 6 * (D x * M x) := by ring
        dsimp only [D, M] at hm ⊢; clear * - hm; omega)
      (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_pair hV hLinT (hasTS_of_isLin hV hF)))
      hasTS_tmFPolyDivMod)
    (isLin_snd polyEnc polyEnc)
  have hRun := hasTS_comp_gen hV 40
    (fun x => by
      dsimp only [T, D, M]
      have hrem := f2Rem_length_le x.2.1 x.1.2
      have hlL : (fPolyTrim [f2Rem x.2.1 x.1.2, 0]).length ≤ 2 := by
        have := fPolyTrim_length_le [f2Rem x.2.1 x.1.2, 0]; simp at this; omega
      have hlM : maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) ≤ M x := by
        have h1 := fPolyTrim_maxBits_le [f2Rem x.2.1 x.1.2, 0]
        simp only [maxBits, natEnc_length_zero] at h1; dsimp only [M]; omega
      set init := (fPolyDivMod (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) x.2.2 x.1.1 x.1.2).2
      have hiL : init.length ≤ 2 := le_trans (fPolyDivMod_length_le _ _ _ _).2.1 hlL
      have hiM : maxBits init ≤ M x := by
        have := (fPolyDivMod_maxBits_le (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) x.2.2 x.1.1 x.1.2).2
        dsimp only [init, M] at hlM ⊢; omega
      have hDy : x.2.2.length + init.length + init.length + 1 ≤ 5 * D x := by dsimp only [D]; omega
      have hMy : max (maxBits x.2.2) (max (maxBits init) (max (maxBits init) (natEnc x.1.2).length)) + 1 ≤ 2 * M x := by
        dsimp only [M] at hiM ⊢; omega
      set Dy := x.2.2.length + init.length + init.length + 1
      set My := max (maxBits x.2.2) (max (maxBits init) (max (maxBits init) (natEnc x.1.2).length)) + 1
      have hA : (x.1.1 + 1) * (My ^ 2 + (natEnc x.1.1).length + 1) ≤
          4 * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1)) := by
        have hsq : My ^ 2 ≤ 4 * M x ^ 2 := by
          calc _ ≤ (2 * M x) ^ 2 := Nat.pow_le_pow_left hMy 2
            _ = 4 * M x ^ 2 := by ring
        calc _ ≤ (x.1.1 + 1) * (4 * (M x ^ 2 + (natEnc x.1.1).length + 1)) := Nat.mul_le_mul_left _ (by clear * - hsq; omega)
          _ = 4 * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1)) := by ring
      have hB : Dy ^ 2 * My ^ 2 ≤ 100 * (D x ^ 2 * M x ^ 2) := by
        calc _ ≤ (5 * D x) ^ 2 * (2 * M x) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hDy 2) (Nat.pow_le_pow_left hMy 2)
          _ = 100 * (D x ^ 2 * M x ^ 2) := by ring
      have hC : Dy ^ 3 * My ≤ 250 * (D x ^ 3 * M x) := by
        calc _ ≤ (5 * D x) ^ 3 * (2 * M x) := Nat.mul_le_mul (Nat.pow_le_pow_left hDy 3) hMy
          _ = 250 * (D x ^ 3 * M x) := by ring
      have hSubEnc : (natEnc (x.1.1 - 1)).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
        le_trans (natEnc_length_mono (Nat.sub_le _ _))
          (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega)))
      set Core := (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x
      have hInner : (x.1.1 + 1) * (My ^ 2 + (natEnc x.1.1).length + 1) + Dy ^ 2 * My ^ 2 + Dy ^ 3 * My +
          (natEnc (x.1.1 - 1)).length ≤ 400 * Core := by
        dsimp only [Core]; clear * - hA hB hC hSubEnc; omega
      have hAll : (x.1.1 - 1 + 1) *
          ((x.1.1 + 1) * (My ^ 2 + (natEnc x.1.1).length + 1) + Dy ^ 2 * My ^ 2 + Dy ^ 3 * My +
            (natEnc (x.1.1 - 1)).length) ≤ 400 * ((x.1.1 + 1) * Core) := by
        calc _ ≤ (x.1.1 + 1) * (400 * Core) := Nat.mul_le_mul (by omega) hInner
          _ = 400 * ((x.1.1 + 1) * Core) := by ring
      dsimp only [Core, Dy, My, init, D, M] at hAll ⊢; clear * - hAll; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hrem := f2Rem_length_le x.2.1 x.1.2
      have hlL : (fPolyTrim [f2Rem x.2.1 x.1.2, 0]).length ≤ 2 := by
        have := fPolyTrim_length_le [f2Rem x.2.1 x.1.2, 0]; simp at this; omega
      have hlM : maxBits (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) ≤ M x := by
        have h1 := fPolyTrim_maxBits_le [f2Rem x.2.1 x.1.2, 0]
        simp only [maxBits, natEnc_length_zero] at h1; dsimp only [M]; omega
      set init := (fPolyDivMod (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) x.2.2 x.1.1 x.1.2).2
      have hiL : init.length ≤ 2 := le_trans (fPolyDivMod_length_le _ _ _ _).2.1 hlL
      have hiM : maxBits init ≤ M x := by
        have := (fPolyDivMod_maxBits_le (fPolyTrim [f2Rem x.2.1 x.1.2, 0]) x.2.2 x.1.1 x.1.2).2
        dsimp only [init, M] at hlM ⊢; omega
      have hDy : x.2.2.length + init.length + init.length + 1 ≤ 5 * D x := by dsimp only [D]; omega
      have hMy : max (maxBits x.2.2) (max (maxBits init) (max (maxBits init) (natEnc x.1.2).length)) + 1 ≤ 2 * M x := by
        dsimp only [M] at hiM ⊢; omega
      have hDM : (x.2.2.length + init.length + init.length + 1) *
          (max (maxBits x.2.2) (max (maxBits init) (max (maxBits init) (natEnc x.1.2).length)) + 1) ≤ 10 * (D x * M x) := by
        calc _ ≤ (5 * D x) * (2 * M x) := Nat.mul_le_mul hDy hMy
          _ = 10 * (D x * M x) := by ring
      have hSubEnc : (natEnc (x.1.1 - 1)).length ≤ (natEnc x.1.1).length := natEnc_length_mono (Nat.sub_le _ _)
      dsimp only [init, D, M] at hDM hSubEnc ⊢; clear * - hDM hSubEnc; omega)
    (hasTS_pair hV (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_of_isLin hV hF))
      (hasTS_pair hV (hasTS_of_isLin hV (isLin_comp hR₂ isLin_tmSub1)) (hasTS_pair hV hInit hInit)))
    hasTS_tmFPolyTraceModLoop
  unfold tmFPolyTraceMod
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hR₂ isLin_tmIsZero)) hZero
        (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero)) hZero
          (hasTS_cond hV (hasTS_comp_lin hV hFT (isLin_tmListIsNil natEnc)) hZero hRun))))

/-! ### 5.2 Single-Factor Trace Split (`fTraceSplitOne`, `tmTraceSplitOne`) -/

/-- Attempt to split a single monic factor `f` using `Tr_a(X) mod f(X)`.
Returns `.inl f` if no nontrivial split occurs, or `.inr (g₁, g₂)` with `2 ≤ g₁.length`, `2 ≤ g₂.length`,
and `g₁.length + g₂.length ≤ f.length + 1`. -/
def fTraceSplitOne (a : ℕ) (f : List ℕ) (R₂ P : ℕ) : List ℕ ⊕ (List ℕ × List ℕ) :=
  if f.length ≤ 2 || P = 0 || R₂ = 0 then .inl f
  else
    let tr := fPolyTraceMod a f R₂ P
    let g₁ := fPolyGcd f tr R₂ P
    if g₁.length ≤ 1 || f.length ≤ g₁.length then .inl f
    else
      let g₂ := fPolyMonic (fPolyDivMod f g₁ R₂ P).1 R₂ P
      if g₂.length ≤ 1 || f.length + 1 < g₁.length + g₂.length then .inl f
      else .inr (g₁, g₂)

/-- Unconditional structural invariants of `fTraceSplitOne` (valid for ALL `P`, even composite!). -/
lemma fTraceSplitOne_bounds (a : ℕ) (f : List ℕ) (R₂ P : ℕ) :
    match fTraceSplitOne a f R₂ P with
    | .inl g => g = f
    | .inr (g₁, g₂) =>
      PolyTrimmed g₁ ∧ PolyTrimmed g₂ ∧
      2 ≤ g₁.length ∧ 2 ≤ g₂.length ∧
      g₁.length < f.length ∧ g₂.length < f.length ∧
      g₁.length + g₂.length ≤ f.length + 1 ∧
      maxBits g₁ ≤ (natEnc P).length ∧ maxBits g₂ ≤ (natEnc P).length := by
  unfold fTraceSplitOne; dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rfl
  · have hg1_ge : 2 ≤ (fPolyGcd f (fPolyTraceMod a f R₂ P) R₂ P).length := by
      by_contra h; apply h2; simp [show (fPolyGcd f (fPolyTraceMod a f R₂ P) R₂ P).length ≤ 1 by omega]
    have hg1_lt : (fPolyGcd f (fPolyTraceMod a f R₂ P) R₂ P).length < f.length := by
      by_contra h; apply h2; simp [show f.length ≤ (fPolyGcd f (fPolyTraceMod a f R₂ P) R₂ P).length by omega]
    set g₁ := fPolyGcd f (fPolyTraceMod a f R₂ P) R₂ P
    set g₂ := fPolyMonic (fPolyDivMod f g₁ R₂ P).1 R₂ P
    have hg2_ge : 2 ≤ g₂.length := by
      by_contra h; apply h3; simp [show g₂.length ≤ 1 by omega]
    have hsum : g₁.length + g₂.length ≤ f.length + 1 := by
      by_contra h; apply h3; simp [show f.length + 1 < g₁.length + g₂.length by omega]
    exact ⟨fPolyGcd_trimmed _ _ _ _, fPolyMonic_trimmed _ _ _,
      hg1_ge, hg2_ge, hg1_lt, by omega, hsum,
      fPolyGcd_maxBits_le _ _ _ _, fPolyMonic_maxBits_le _ _ _⟩

/-- **Exact Algebraic Specification of `fTraceSplitOne`**:
Splits `prodLin S` into `prodLin S₀` and `prodLin S₁` according to `Tr_a(r) = 0` vs `Tr_a(r) = 1`. -/
theorem fTraceSplitOne_spec {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    (a : ℕ) {f : List ℕ} {S : Finset (AdjoinRoot (natToPolyF2 P))}
    (hf_eq : polyOfList P f = prodLin S)
    (hf_tr : PolyTrimmed f) (hf_bd : PolyBounded R₂ f) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    let S₀ := S.filter (fun r => (tracePoly (mkF P a) R₂).eval r = 0)
    let S₁ := S.filter (fun r => (tracePoly (mkF P a) R₂).eval r ≠ 0)
    (S₀ = ∅ ∨ S₁ = ∅ → fTraceSplitOne a f R₂ P = .inl f) ∧
    (S₀.Nonempty → S₁.Nonempty →
      ∃ g₁ g₂, fTraceSplitOne a f R₂ P = .inr (g₁, g₂) ∧
        polyOfList P g₁ = prodLin S₀ ∧ polyOfList P g₂ = prodLin S₁ ∧
        PolyTrimmed g₁ ∧ PolyTrimmed g₂ ∧ PolyBounded R₂ g₁ ∧ PolyBounded R₂ g₂) := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hPlen : (natEnc P).length = R₂ + 1 := natEnc_length_of_natDegree hP hdeg
  have hf_pne : polyOfList P f ≠ 0 := by rw [hf_eq]; exact prodLin_ne_zero S
  have hf_ne : f ≠ [] := fun h0 => hf_pne (by rw [h0]; rfl)
  have hf_len : f.length = S.card + 1 := by
    cases h : f with
    | nil => exact absurd h hf_ne
    | cons c cs =>
      rw [h] at hf_tr hf_bd hf_eq
      have hc0 : 0 < c := Nat.pos_of_ne_zero hf_tr
      have hclt : c < 2 ^ R₂ := polyBounded_lt_two_pow hf_bd c (List.mem_cons_self ..)
      have hd := polyOfList_natDegree_eq (cs := cs) (mkF_ne_zero_of_lt hdeg hc0 hclt)
      rw [hf_eq, prodLin_natDegree] at hd
      simp only [List.length_cons]; omega
  set S₀ := S.filter (fun r => (tracePoly (mkF P a) R₂).eval r = 0)
  set S₁ := S.filter (fun r => (tracePoly (mkF P a) R₂).eval r ≠ 0)
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S₀ ∪ S₁ = S := by
    ext r; simp only [Finset.mem_union, S₀, S₁, Finset.mem_filter]; tauto
  have hcard_sum : S₀.card + S₁.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Compute algebraic properties of `tr`, `g₁`, `g₂` whenever `f.length > 2`:
  have hSplitCore : ∀ (hgt2 : 2 < f.length),
      let tr := fPolyTraceMod a f R₂ P
      let g₁ := fPolyGcd f tr R₂ P
      polyOfList P g₁ = prodLin S₀ ∧
      g₁.length = S₀.card + 1 ∧
      PolyTrimmed g₁ ∧ PolyBounded R₂ g₁ := fun hgt2 => by
    set tr := fPolyTraceMod a f R₂ P
    set g₁ := fPolyGcd f tr R₂ P
    have htr_bd : PolyBounded R₂ tr :=
      maxBits_le_iff.mp (by have := (fPolyTraceMod_bounds a f R₂ P).2.2.2.1 hP; dsimp only [tr]; omega)
    have htr_alg : polyOfList P tr = tracePoly (mkF P a) R₂ % prodLin S := by
      rw [← hf_eq]; exact polyOfList_fPolyTraceMod hIrr hdeg hR₂ a hf_bd hf_pne
    have hgcd := polyOfList_fPolyGcd hIrr hdeg hR₂ hf_bd htr_bd (Or.inl hf_pne)
    rw [hf_eq] at hgcd
    have hmod_tg : polyOfList P tr % prodLin S = tracePoly (mkF P a) R₂ % prodLin S := by
      rw [htr_alg]
      exact (Polynomial.mod_eq_self_iff (prodLin_ne_zero S)).mpr (Polynomial.degree_mod_lt _ (prodLin_ne_zero S))
    have hfilt := prodLin_gcd_eq_filter S (tracePoly (mkF P a) R₂) (polyOfList P tr)
      (polyOfList P g₁) hmod_tg hgcd.1 hgcd.2.1 hgcd.2.2.1 hgcd.2.2.2
    have hg1_eq : polyOfList P g₁ = prodLin S₀ := hfilt.1
    have hg1_tr : PolyTrimmed g₁ := fPolyGcd_trimmed f tr R₂ P
    have hg1_bd : PolyBounded R₂ g₁ :=
      maxBits_le_iff.mp (by have := fPolyGcd_maxBits_lt hP f tr R₂; dsimp only [g₁]; omega)
    have hg1_ne : g₁ ≠ [] := fun h0 => prodLin_ne_zero S₀ (by rw [← hg1_eq, h0]; rfl)
    have hg1_len : g₁.length = S₀.card + 1 := by
      cases h : g₁ with
      | nil => exact absurd h hg1_ne
      | cons c cs =>
        rw [h] at hg1_tr hg1_bd hg1_eq
        have hc0 : 0 < c := Nat.pos_of_ne_zero hg1_tr
        have hclt : c < 2 ^ R₂ := polyBounded_lt_two_pow hg1_bd c (List.mem_cons_self ..)
        have hd := polyOfList_natDegree_eq (cs := cs) (mkF_ne_zero_of_lt hdeg hc0 hclt)
        rw [hg1_eq, prodLin_natDegree] at hd
        simp only [List.length_cons]; omega
    exact ⟨hg1_eq, hg1_len, hg1_tr, hg1_bd⟩
  constructor
  · intro htriv
    unfold fTraceSplitOne; dsimp only
    by_cases h1 : (decide (f.length ≤ 2) || decide (P = 0) || decide (R₂ = 0)) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hgt2 : 2 < f.length := by by_contra h; apply h1; simp [show f.length ≤ 2 by omega]
      rcases hSplitCore hgt2 with ⟨_, hg1_len, _, _⟩
      have h2 : (decide ((fPolyGcd f (fPolyTraceMod a f R₂ P) R₂ P).length ≤ 1) ||
          decide (f.length ≤ (fPolyGcd f (fPolyTraceMod a f R₂ P) R₂ P).length)) = true := by
        rcases htriv with h0 | h0
        · have hc0 : S₀.card = 0 := by dsimp only [S₀]; rw [h0]; rfl
          simp [show (fPolyGcd f (fPolyTraceMod a f R₂ P) R₂ P).length ≤ 1 by omega]
        · have hc1 : S₁.card = 0 := by dsimp only [S₁]; rw [h0]; rfl
          simp [show f.length ≤ (fPolyGcd f (fPolyTraceMod a f R₂ P) R₂ P).length by omega]
      simp [h2]
  · intro hS0 hS1
    have hc0 : 1 ≤ S₀.card := Finset.card_pos.mpr hS0
    have hc1 : 1 ≤ S₁.card := Finset.card_pos.mpr hS1
    have hgt2 : 2 < f.length := by omega
    rcases hSplitCore hgt2 with ⟨hg1_eq, hg1_len, hg1_tr, hg1_bd⟩
    set tr := fPolyTraceMod a f R₂ P
    set g₁ := fPolyGcd f tr R₂ P
    set g₂ := fPolyMonic (fPolyDivMod f g₁ R₂ P).1 R₂ P
    have hg1_pne : polyOfList P g₁ ≠ 0 := by rw [hg1_eq]; exact prodLin_ne_zero S₀
    have hq_eq : polyOfList P (fPolyDivMod f g₁ R₂ P).1 = prodLin S₁ := by
      have hdm := (polyOfList_fPolyDivMod hIrr hdeg hR₂ f hg1_bd hg1_pne).1
      rw [hdm, hf_eq, hg1_eq]
      have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : S₀ ∪ S₁ = S := by
        ext r; simp only [Finset.mem_union, S₀, S₁, Finset.mem_filter]; tauto
      have hprod : prodLin S = prodLin S₀ * prodLin S₁ := by
        rw [← hunion, prodLin_union_disjoint hdisj]
      rw [hprod]
      exact mul_div_cancel_left₀ (prodLin S₁) (prodLin_ne_zero S₀)
    have hq_bd : PolyBounded R₂ (fPolyDivMod f g₁ R₂ P).1 :=
      maxBits_le_iff.mp (by have := (fPolyDivMod_maxBits_lt hP f g₁ R₂).1; omega)
    have hg2_eq : polyOfList P g₂ = prodLin S₁ := by
      have hm := polyOfList_fPolyMonic hIrr hdeg hR₂ hq_bd
      have hne : polyOfList P (fPolyDivMod f g₁ R₂ P).1 ≠ 0 := by rw [hq_eq]; exact prodLin_ne_zero S₁
      simp only [hne, ↓reduceIte] at hm
      rw [hm, hq_eq, (prodLin_monic S₁).leadingCoeff, inv_one, map_one, one_mul]
    have hg2_tr : PolyTrimmed g₂ := fPolyMonic_trimmed _ _ _
    have hg2_bd : PolyBounded R₂ g₂ :=
      maxBits_le_iff.mp (by have := fPolyMonic_maxBits_lt hP (fPolyDivMod f g₁ R₂ P).1 R₂; dsimp only [g₂]; omega)
    have hg2_ne : g₂ ≠ [] := fun h0 => prodLin_ne_zero S₁ (by rw [← hg2_eq, h0]; rfl)
    have hg2_len : g₂.length = S₁.card + 1 := by
      cases h : g₂ with
      | nil => exact absurd h hg2_ne
      | cons c cs =>
        rw [h] at hg2_tr hg2_bd hg2_eq
        have hc0' : 0 < c := Nat.pos_of_ne_zero hg2_tr
        have hclt' : c < 2 ^ R₂ := polyBounded_lt_two_pow hg2_bd c (List.mem_cons_self ..)
        have hd := polyOfList_natDegree_eq (cs := cs) (mkF_ne_zero_of_lt hdeg hc0' hclt')
        rw [hg2_eq, prodLin_natDegree] at hd
        simp only [List.length_cons]; omega
    have hc1_cond : (decide (f.length ≤ 2) || decide (P = 0) || decide (R₂ = 0)) = false := by
      have h1 : decide (f.length ≤ 2) = false := decide_eq_false (by omega)
      have h2 : decide (P = 0) = false := decide_eq_false hP
      have h3 : decide (R₂ = 0) = false := decide_eq_false (by omega)
      simp [h1, h2, h3]
    have hc2_cond : (decide (g₁.length ≤ 1) || decide (f.length ≤ g₁.length)) = false := by
      have h1 : decide (g₁.length ≤ 1) = false := decide_eq_false (by omega)
      have h2 : decide (f.length ≤ g₁.length) = false := decide_eq_false (by omega)
      simp [h1, h2]
    have hc3_cond : (decide (g₂.length ≤ 1) || decide (f.length + 1 < g₁.length + g₂.length)) = false := by
      have h1 : decide (g₂.length ≤ 1) = false := decide_eq_false (by omega)
      have h2 : decide (f.length + 1 < g₁.length + g₂.length) = false := decide_eq_false (by omega)
      simp [h1, h2]
    refine ⟨g₁, g₂, ?_, hg1_eq, hg2_eq, hg1_tr, hg2_tr, hg1_bd, hg2_bd⟩
    unfold fTraceSplitOne; dsimp only
    simp only [hc1_cond, Bool.false_eq_true, ↓reduceIte]
    change (if (decide (g₁.length ≤ 1) || decide (f.length ≤ g₁.length)) = true then Sum.inl f
      else if (decide (g₂.length ≤ 1) || decide (f.length + 1 < g₁.length + g₂.length)) = true then Sum.inl f
      else Sum.inr (g₁, g₂)) = Sum.inr (g₁, g₂)
    simp only [hc2_cond, hc3_cond, Bool.false_eq_true, ↓reduceIte]

/-! ### 5.2b `TM2Spec` Compilation of `tmTraceSplitOne` (staged for flat AST) -/

private abbrev splitInEnc : (ℕ × ℕ) × (ℕ × List ℕ) → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc natEnc polyEnc)

private def splitToTagged : List ℕ ⊕ (List ℕ × List ℕ) → Bool × (List ℕ × List ℕ)
  | .inl f => (false, (f, []))
  | .inr p => (true, p)

private abbrev splitOutEnc : Bool × (List ℕ × List ℕ) → List Bool :=
  pairBitEnc boolBitEnc (pairBitEnc polyEnc polyEnc)

private def fTraceSplitStage1Fn (x : (ℕ × ℕ) × (ℕ × List ℕ)) :
    ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ :=
  (x, fPolyGcd x.2.2 (fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) x.1.1 x.1.2)

private noncomputable def tmTraceSplitStage1 :
    TM2Spec splitInEnc (pairBitEnc splitInEnc polyEnc) fTraceSplitStage1Fn :=
  let mRP := TM2Spec.fst nat2Enc (pairBitEnc natEnc polyEnc)
  let mF := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc natEnc polyEnc)) (TM2Spec.snd natEnc polyEnc)
  let mTr := tmFPolyTraceMod
  let mG1 := TM2Spec.comp (TM2Spec.pair mRP (TM2Spec.pair mF mTr)) tmFPolyGcd
  let mFull := TM2Spec.pair (TM2Spec.id splitInEnc) mG1
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private def fTraceSplitStage2Fn (p : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ) :
    Bool × (List ℕ × List ℕ) :=
  let f := p.1.2.2; let g₁ := p.2
  if decide (g₁.length ≤ 1) then (false, (f, []))
  else if decide (f.length ≤ g₁.length) then (false, (f, []))
  else
    let g₂ := fPolyMonic (fPolyDivMod f g₁ p.1.1.1 p.1.1.2).1 p.1.1.1 p.1.1.2
    if decide (g₂.length ≤ 1) then (false, (f, []))
    else if decide (f.length + 1 < g₁.length + g₂.length) then (false, (f, []))
    else (true, (g₁, g₂))

private def fTraceSplitStage2CoreFn (p : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ) :
    (((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ) × List ℕ :=
  (p, fPolyMonic (fPolyDivMod p.1.2.2 p.2 p.1.1.1 p.1.1.2).1 p.1.1.1 p.1.1.2)

private noncomputable def tmTraceSplitStage2Core :
    TM2Spec (pairBitEnc splitInEnc polyEnc) (pairBitEnc (pairBitEnc splitInEnc polyEnc) polyEnc)
      fTraceSplitStage2CoreFn :=
  let mX := TM2Spec.fst splitInEnc polyEnc
  let mG1 := TM2Spec.snd splitInEnc polyEnc
  let mRP := TM2Spec.comp mX (TM2Spec.fst nat2Enc (pairBitEnc natEnc polyEnc))
  let mF := TM2Spec.comp (TM2Spec.comp mX (TM2Spec.snd nat2Enc (pairBitEnc natEnc polyEnc)))
    (TM2Spec.snd natEnc polyEnc)
  let mQ := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mRP (TM2Spec.pair mF mG1)) tmFPolyDivMod)
    (TM2Spec.fst polyEnc polyEnc)
  let mG2 := TM2Spec.comp (TM2Spec.pair mRP mQ) tmFPolyMonic
  let mFull := TM2Spec.pair (TM2Spec.id (pairBitEnc splitInEnc polyEnc)) mG2
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private def fTraceSplitStage2CheckFn (q : (((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ) × List ℕ) :
    Bool × (List ℕ × List ℕ) :=
  let f := q.1.1.2.2; let g₁ := q.1.2; let g₂ := q.2
  if decide (g₂.length ≤ 1) then (false, (f, []))
  else if decide (f.length + 1 < g₁.length + g₂.length) then (false, (f, []))
  else (true, (g₁, g₂))

private noncomputable def tmTraceSplitStage2Check :
    TM2Spec (pairBitEnc (pairBitEnc splitInEnc polyEnc) polyEnc) splitOutEnc fTraceSplitStage2CheckFn :=
  let eP := pairBitEnc splitInEnc polyEnc
  let eQ := pairBitEnc eP polyEnc
  let mP := TM2Spec.fst eP polyEnc
  let mG2 := TM2Spec.snd eP polyEnc
  let mX := TM2Spec.comp mP (TM2Spec.fst splitInEnc polyEnc)
  let mG1 := TM2Spec.comp mP (TM2Spec.snd splitInEnc polyEnc)
  let mF := TM2Spec.comp (TM2Spec.comp mX (TM2Spec.snd nat2Enc (pairBitEnc natEnc polyEnc)))
    (TM2Spec.snd natEnc polyEnc)
  let mLF := TM2Spec.comp mF (tmListLen natEnc 0 rfl)
  let mLG1 := TM2Spec.comp mG1 (tmListLen natEnc 0 rfl)
  let mLG2 := TM2Spec.comp mG2 (tmListLen natEnc 0 rfl)
  let mRetF := TM2Spec.pair (TM2Spec.const eQ boolBitEnc false) (TM2Spec.pair mF (tmListNil eQ natEnc))
  let mRetPair := TM2Spec.pair (TM2Spec.const eQ boolBitEnc true) (TM2Spec.pair mG1 mG2)
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mLG2 tmLeOne) mRetF
      (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mLF tmAdd1)
          (TM2Spec.comp (TM2Spec.pair mLG1 mLG2) tmNatAdd)) tmNatLt) mRetF mRetPair)
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmTraceSplitStage2 :
    TM2Spec (pairBitEnc splitInEnc polyEnc) splitOutEnc fTraceSplitStage2Fn :=
  let eP := pairBitEnc splitInEnc polyEnc
  let mX := TM2Spec.fst splitInEnc polyEnc
  let mG1 := TM2Spec.snd splitInEnc polyEnc
  let mF := TM2Spec.comp (TM2Spec.comp mX (TM2Spec.snd nat2Enc (pairBitEnc natEnc polyEnc)))
    (TM2Spec.snd natEnc polyEnc)
  let mLF := TM2Spec.comp mF (tmListLen natEnc 0 rfl)
  let mLG1 := TM2Spec.comp mG1 (tmListLen natEnc 0 rfl)
  let mRetF := TM2Spec.pair (TM2Spec.const eP boolBitEnc false) (TM2Spec.pair mF (tmListNil eP natEnc))
  let mElse := TM2Spec.comp tmTraceSplitStage2Core tmTraceSplitStage2Check
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mLG1 tmLeOne) mRetF
      (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mLF mLG1) tmNatLe) mRetF mElse)
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Compiled `TM2Spec` for `splitToTagged (fTraceSplitOne a f R₂ P)` taking `((R₂, P), (a, f))`. -/
noncomputable def tmTraceSplitOne :
    TM2Spec splitInEnc splitOutEnc (fun x => splitToTagged (fTraceSplitOne x.2.1 x.2.2 x.1.1 x.1.2)) :=
  let mRP := TM2Spec.fst nat2Enc (pairBitEnc natEnc polyEnc)
  let mR₂ := TM2Spec.comp mRP (TM2Spec.fst natEnc natEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mF := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc natEnc polyEnc)) (TM2Spec.snd natEnc polyEnc)
  let mLF := TM2Spec.comp mF (tmListLen natEnc 0 rfl)
  let mRetF := TM2Spec.pair (TM2Spec.const splitInEnc boolBitEnc false)
    (TM2Spec.pair mF (tmListNil splitInEnc natEnc))
  let mBody := TM2Spec.comp tmTraceSplitStage1 tmTraceSplitStage2
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mLF tmLeTwo) mRetF
      (TM2Spec.cond (TM2Spec.comp mP tmIsZero) mRetF
        (TM2Spec.cond (TM2Spec.comp mR₂ tmIsZero) mRetF mBody))
  mFull.weaken (fun x => by
      dsimp only [mFull, mBody, mRetF, mLF, mF, mP, mR₂, mRP, fTraceSplitOne, splitToTagged,
        fTraceSplitStage2Fn, fTraceSplitStage1Fn,
        TM2Spec.cond, TM2Spec.comp, TM2Spec.pair, TM2Spec.fst, TM2Spec.snd]
      by_cases h1 : x.2.2.length ≤ 2 <;> by_cases h2 : x.1.2 = 0 <;> by_cases h3 : x.1.1 = 0
      all_goals try simp [h1, h2, h3]
      set g₁ := fPolyGcd x.2.2 (fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) x.1.1 x.1.2
      set g₂ := fPolyMonic (fPolyDivMod x.2.2 g₁ x.1.1 x.1.2).1 x.1.1 x.1.2
      by_cases h4 : g₁.length ≤ 1 <;> by_cases h5 : x.2.2.length ≤ g₁.length <;>
        by_cases h6 : g₂.length ≤ 1 <;> by_cases h7 : x.2.2.length + 1 < g₁.length + g₂.length <;>
        simp [h4, h5, h6, h7])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmTraceSplitStage1 :
    HasTS
      (fun x : (ℕ × ℕ) × (ℕ × List ℕ) =>
        let D := x.2.2.length + 1
        let M := maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1
        (x.1.1 + D) * ((x.1.1 + 1) * (M ^ 2 + (natEnc x.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M))
      (fun x : (ℕ × ℕ) × (ℕ × List ℕ) =>
        let D := x.2.2.length + 1
        let M := maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1
        D * M + (natEnc x.1.1).length)
      tmTraceSplitStage1 := by
  let D : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x => x.2.2.length + 1
  let M : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x =>
    maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1
  let T : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x =>
    (x.1.1 + D x) * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x)
  let L : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x => D x * M x + (natEnc x.1.1).length
  have hEncDM : ∀ x, (splitInEnc x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [splitInEnc, L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hfE : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hAP : (natEnc x.1.2).length + (natEnc x.2.1).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
    dsimp only [D, M] at h1 hfE hAP ⊢; clear * - h1 hfE hAP; omega
  have hV : ValidTL splitInEnc (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have hD1 : 1 ≤ x.1.1 + D x := by dsimp only [D]; omega
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x ≤ T x :=
      Nat.le_mul_of_pos_left _ hD1
    dsimp only [T] at h3; clear * - h1 h2 h3; omega
  have hRP : IsLin (TM2Spec.fst nat2Enc (pairBitEnc natEnc polyEnc)) := isLin_fst _ _
  have hF := isLin_comp (isLin_snd nat2Enc (pairBitEnc natEnc polyEnc)) (isLin_snd natEnc polyEnc)
  have hTr : HasTS (fun x => 20 * T x) (fun x => 20 * L x) tmFPolyTraceMod :=
    hasTS_mono 1
      (fun x => by
        dsimp only [T, D, M]
        have h : x.1.1 + 1 ≤ x.1.1 + (x.2.2.length + 1) := by omega
        have := Nat.mul_le_mul_right
          ((x.1.1 + 1) * ((maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1) ^ 2 +
            (natEnc x.1.1).length + 1) +
            (x.2.2.length + 1) ^ 2 * (maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1) ^ 2 +
            (x.2.2.length + 1) ^ 3 * (maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1)) h
        omega)
      (fun x => by dsimp only [L, D, M]; omega)
      hasTS_tmFPolyTraceMod
  have hG1 := hasTS_comp_gen hV 40
    (fun x => by
      dsimp only [T, D, M]
      have htrL := (fPolyTraceMod_bounds x.2.1 x.2.2 x.1.1 x.1.2).2.1
      have htrM := (fPolyTraceMod_bounds x.2.1 x.2.2 x.1.1 x.1.2).2.2.1
      set tr := fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2
      have hDg : x.2.2.length + tr.length + 1 ≤ 2 * D x := by dsimp only [D]; omega
      have hMg : maxBits x.2.2 + maxBits tr + (natEnc x.1.2).length + 1 ≤ 2 * M x := by dsimp only [M]; omega
      have h1 : (x.1.1 + 1) * ((maxBits x.2.2 + maxBits tr + (natEnc x.1.2).length + 1) ^ 2 +
            (natEnc x.1.1).length + 1) ≤ 4 * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1)) := by
        have hsq : (maxBits x.2.2 + maxBits tr + (natEnc x.1.2).length + 1) ^ 2 ≤ 4 * M x ^ 2 := by
          calc _ ≤ (2 * M x) ^ 2 := Nat.pow_le_pow_left hMg 2
            _ = 4 * M x ^ 2 := by ring
        calc _ ≤ (x.1.1 + 1) * (4 * (M x ^ 2 + (natEnc x.1.1).length + 1)) := Nat.mul_le_mul_left _ (by clear * - hsq; omega)
          _ = 4 * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1)) := by ring
      have h2 : (x.2.2.length + tr.length + 1) ^ 2 *
            (maxBits x.2.2 + maxBits tr + (natEnc x.1.2).length + 1) ^ 2 ≤ 16 * (D x ^ 2 * M x ^ 2) := by
        calc _ ≤ (2 * D x) ^ 2 * (2 * M x) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hDg 2) (Nat.pow_le_pow_left hMg 2)
          _ = 16 * (D x ^ 2 * M x ^ 2) := by ring
      have h3 : (x.2.2.length + tr.length + 1) ^ 3 *
            (maxBits x.2.2 + maxBits tr + (natEnc x.1.2).length + 1) ≤ 16 * (D x ^ 3 * M x) := by
        calc _ ≤ (2 * D x) ^ 3 * (2 * M x) := Nat.mul_le_mul (Nat.pow_le_pow_left hDg 3) hMg
          _ = 16 * (D x ^ 3 * M x) := by ring
      set Core := (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x
      have hAll : (x.2.2.length + tr.length + 1) *
          ((x.1.1 + 1) * ((maxBits x.2.2 + maxBits tr + (natEnc x.1.2).length + 1) ^ 2 + (natEnc x.1.1).length + 1) +
            (x.2.2.length + tr.length + 1) ^ 2 * (maxBits x.2.2 + maxBits tr + (natEnc x.1.2).length + 1) ^ 2 +
            (x.2.2.length + tr.length + 1) ^ 3 * (maxBits x.2.2 + maxBits tr + (natEnc x.1.2).length + 1)) ≤
          40 * ((x.1.1 + D x) * Core) := by
        calc _ ≤ (2 * (x.1.1 + D x)) * (16 * Core) :=
              Nat.mul_le_mul (by omega) (by dsimp only [Core]; clear * - h1 h2 h3; omega)
          _ = 32 * ((x.1.1 + D x) * Core) := by ring
          _ ≤ 40 * ((x.1.1 + D x) * Core) := by omega
      dsimp only [Core, tr, D, M] at hAll ⊢; clear * - hAll; omega)
    (fun x => by
      dsimp only [L, D, M]
      have htrL := (fPolyTraceMod_bounds x.2.1 x.2.2 x.1.1 x.1.2).2.1
      have htrM := (fPolyTraceMod_bounds x.2.1 x.2.2 x.1.1 x.1.2).2.2.1
      set tr := fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2
      have hDg : x.2.2.length + tr.length + 1 ≤ 2 * D x := by dsimp only [D]; omega
      have hMg : maxBits x.2.2 + maxBits tr + (natEnc x.1.2).length + 1 ≤ 2 * M x := by dsimp only [M]; omega
      have hm : (x.2.2.length + tr.length + 1) *
          (maxBits x.2.2 + maxBits tr + (natEnc x.1.2).length + 1) ≤ 4 * (D x * M x) := by
        calc _ ≤ (2 * D x) * (2 * M x) := Nat.mul_le_mul hDg hMg
          _ = 4 * (D x * M x) := by ring
      dsimp only [tr, D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_pair hV (hasTS_of_isLin hV hF) hTr)) hasTS_tmFPolyGcd
  unfold tmTraceSplitStage1
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_pair hV (hasTS_of_isLin hV (isLin_id splitInEnc)) hG1))

private lemma hasTS_tmTraceSplitStage2Check :
    HasTS
      (fun q : (((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ) × List ℕ =>
        (q.1.1.2.2.length + q.1.2.length + q.2.length + 1) *
          ((polyEnc q.1.1.2.2).length + (polyEnc q.1.2).length + (polyEnc q.2).length + 1) +
        (pairBitEnc (pairBitEnc splitInEnc polyEnc) polyEnc q).length + 1)
      (fun q : (((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ) × List ℕ =>
        (pairBitEnc (pairBitEnc splitInEnc polyEnc) polyEnc q).length + 1)
      tmTraceSplitStage2Check := by
  let eP := pairBitEnc splitInEnc polyEnc
  let eQ := pairBitEnc eP polyEnc
  let T : _ → ℕ := fun q =>
    (q.1.1.2.2.length + q.1.2.length + q.2.length + 1) *
      ((polyEnc q.1.1.2.2).length + (polyEnc q.1.2).length + (polyEnc q.2).length + 1) +
    (eQ q).length + 1
  let L : _ → ℕ := fun q => (eQ q).length + 1
  have hV : ValidTL eQ T L := fun q => ⟨le_rfl, by dsimp only [T, L]; omega⟩
  have hP : IsLin (TM2Spec.fst eP polyEnc) := isLin_fst _ _
  have hG2 : IsLin (TM2Spec.snd eP polyEnc) := isLin_snd _ _
  have hX := isLin_comp hP (isLin_fst splitInEnc polyEnc)
  have hG1 := isLin_comp hP (isLin_snd splitInEnc polyEnc)
  have hF := isLin_comp (isLin_comp hX (isLin_snd nat2Enc (pairBitEnc natEnc polyEnc))) (isLin_snd natEnc polyEnc)
  have hLF := hasTS_comp_gen hV 1
    (fun q => by
      dsimp only [T, polyEnc]
      have := Nat.mul_le_mul (by omega : q.1.1.2.2.length + 1 ≤ q.1.1.2.2.length + q.1.2.length + q.2.length + 1)
        (by omega : (listBitEnc natEnc q.1.1.2.2).length + 1 ≤
          (listBitEnc natEnc q.1.1.2.2).length + (listBitEnc natEnc q.1.2).length + (listBitEnc natEnc q.2).length + 1)
      clear * - this; omega)
    (fun q => by
      dsimp only [L, eQ, eP, splitInEnc]
      rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
      dsimp only [polyEnc]; omega)
    (hasTS_of_isLin hV hF) (hasTS_tmListLen natEnc 0 rfl)
  have hLG1 := hasTS_comp_gen hV 1
    (fun q => by
      dsimp only [T, polyEnc]
      have := Nat.mul_le_mul (by omega : q.1.2.length + 1 ≤ q.1.1.2.2.length + q.1.2.length + q.2.length + 1)
        (by omega : (listBitEnc natEnc q.1.2).length + 1 ≤
          (listBitEnc natEnc q.1.1.2.2).length + (listBitEnc natEnc q.1.2).length + (listBitEnc natEnc q.2).length + 1)
      clear * - this; omega)
    (fun q => by
      dsimp only [L, eQ, eP]
      rw [pairBitEnc_length, pairBitEnc_length splitInEnc]
      dsimp only [polyEnc]; omega)
    (hasTS_of_isLin hV hG1) (hasTS_tmListLen natEnc 0 rfl)
  have hLG2 := hasTS_comp_gen hV 1
    (fun q => by
      dsimp only [T, polyEnc]
      have := Nat.mul_le_mul (by omega : q.2.length + 1 ≤ q.1.1.2.2.length + q.1.2.length + q.2.length + 1)
        (by omega : (listBitEnc natEnc q.2).length + 1 ≤
          (listBitEnc natEnc q.1.1.2.2).length + (listBitEnc natEnc q.1.2).length + (listBitEnc natEnc q.2).length + 1)
      clear * - this; omega)
    (fun q => by
      dsimp only [L, eQ]
      rw [pairBitEnc_length eP]; dsimp only [polyEnc]; omega)
    (hasTS_of_isLin hV hG2) (hasTS_tmListLen natEnc 0 rfl)
  have hRetF := hasTS_of_isLin hV
    (isLin_pair (isLin_const eQ boolBitEnc false) (isLin_pair hF (isLin_tmListNil eQ natEnc)))
  have hRetPair := hasTS_of_isLin hV
    (isLin_pair (isLin_const eQ boolBitEnc true) (isLin_pair hG1 hG2))
  unfold tmTraceSplitStage2Check
  exact hasTS_weaken _
    (hasTS_cond hV (hasTS_comp_lin hV hLG2 isLin_tmLeOne) hRetF
      (hasTS_cond hV (hasTS_comp_lin hV
          (hasTS_pair hV (hasTS_comp_lin hV hLF isLin_tmAdd1)
            (hasTS_comp_lin hV (hasTS_pair hV hLG1 hLG2) isLin_tmNatAdd)) isLin_tmNatLt)
        hRetF hRetPair))

private lemma hasTS_tmTraceSplitStage2Core :
    HasTS
      (fun p : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ =>
        let D := p.1.2.2.length + p.2.length + 1
        let M := maxBits p.1.2.2 + maxBits p.2 + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1
        (p.1.1.1 + 1) * (M ^ 2 + (natEnc p.1.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M)
      (fun p : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ =>
        let D := p.1.2.2.length + p.2.length + 1
        let M := maxBits p.1.2.2 + maxBits p.2 + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1
        D * M + (natEnc p.1.1.1).length)
      tmTraceSplitStage2Core := by
  let eP := pairBitEnc splitInEnc polyEnc
  let D : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ → ℕ := fun p => p.1.2.2.length + p.2.length + 1
  let M : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ → ℕ := fun p =>
    maxBits p.1.2.2 + maxBits p.2 + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1
  let T : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ → ℕ := fun p =>
    (p.1.1.1 + 1) * (M p ^ 2 + (natEnc p.1.1.1).length + 1) + D p ^ 2 * M p ^ 2 + D p ^ 3 * M p
  let L : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ → ℕ := fun p => D p * M p + (natEnc p.1.1.1).length
  have hEncDM : ∀ p, (eP p).length + 1 ≤ 40 * L p := fun p => by
    dsimp only [eP, splitInEnc, L, D, M]
    have h1 : 1 ≤ D p * M p := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hfE : (polyEnc p.1.2.2).length ≤ 2 * (D p * M p) := by
      calc _ ≤ p.1.2.2.length * (2 * M p) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D p * (2 * M p) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D p * M p) := by ring
    have hgE : (polyEnc p.2).length ≤ 2 * (D p * M p) := by
      calc _ ≤ p.2.length * (2 * M p) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D p * (2 * M p) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D p * M p) := by ring
    have hAP : (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1 ≤ D p * M p :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
    dsimp only [D, M] at h1 hfE hgE hAP ⊢; clear * - h1 hfE hgE hAP; omega
  have hV : ValidTL eP (fun p => 40 * T p) (fun p => 40 * L p) := fun p => by
    refine ⟨hEncDM p, ?_⟩
    dsimp only [T, L]
    have h1 : D p * M p ≤ D p ^ 2 * M p ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc p.1.1.1).length ≤ (p.1.1.1 + 1) * (M p ^ 2 + (natEnc p.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  have hX : IsLin (TM2Spec.fst splitInEnc polyEnc) := isLin_fst _ _
  have hG1 : IsLin (TM2Spec.snd splitInEnc polyEnc) := isLin_snd _ _
  have hRP := isLin_comp hX (isLin_fst nat2Enc (pairBitEnc natEnc polyEnc))
  have hF := isLin_comp (isLin_comp hX (isLin_snd nat2Enc (pairBitEnc natEnc polyEnc))) (isLin_snd natEnc polyEnc)
  have hQ := hasTS_comp_lin hV
    (hasTS_comp_gen hV 1
      (fun p => by
        dsimp only [T, D, M]
        have hM : maxBits p.1.2.2 + maxBits p.2 + (natEnc p.1.1.2).length + 1 ≤ M p := by dsimp only [M]; omega
        have h1 := Nat.mul_le_mul_left (p.1.1.1 + 1) (by have := Nat.pow_le_pow_left hM 2; omega :
          (maxBits p.1.2.2 + maxBits p.2 + (natEnc p.1.1.2).length + 1) ^ 2 + (natEnc p.1.1.1).length + 1 ≤
            M p ^ 2 + (natEnc p.1.1.1).length + 1)
        have h2 := Nat.mul_le_mul_left (D p ^ 2) (Nat.pow_le_pow_left hM 2)
        have h3 := Nat.mul_le_mul_left (D p ^ 3) hM
        dsimp only [D, M] at h1 h2 h3 ⊢; clear * - h1 h2 h3; omega)
      (fun p => by
        dsimp only [L, D, M]
        have hm := Nat.mul_le_mul_left (D p)
          (by dsimp only [M]; omega : maxBits p.1.2.2 + maxBits p.2 + (natEnc p.1.1.2).length + 1 ≤ M p)
        dsimp only [D, M] at hm ⊢; clear * - hm; omega)
      (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_pair hV (hasTS_of_isLin hV hF) (hasTS_of_isLin hV hG1)))
      hasTS_tmFPolyDivMod)
    (isLin_fst polyEnc polyEnc)
  have hG2 := hasTS_comp_gen hV 4
    (fun p => by
      dsimp only [T, D, M]
      have hqL := (fPolyDivMod_length_le p.1.2.2 p.2 p.1.1.1 p.1.1.2).1
      have hqM := (fPolyDivMod_maxBits_le p.1.2.2 p.2 p.1.1.1 p.1.1.2).1
      set q := (fPolyDivMod p.1.2.2 p.2 p.1.1.1 p.1.1.2).1
      have hDq : q.length + 1 ≤ D p := by dsimp only [D]; omega
      have hMq : maxBits q + (natEnc p.1.1.2).length + 1 ≤ 2 * M p := by dsimp only [M]; omega
      have h1 : (p.1.1.1 + 1) * ((maxBits q + (natEnc p.1.1.2).length + 1) ^ 2 + (natEnc p.1.1.1).length + 1) ≤
          4 * ((p.1.1.1 + 1) * (M p ^ 2 + (natEnc p.1.1.1).length + 1)) := by
        have hsq : (maxBits q + (natEnc p.1.1.2).length + 1) ^ 2 ≤ 4 * M p ^ 2 := by
          calc _ ≤ (2 * M p) ^ 2 := Nat.pow_le_pow_left hMq 2
            _ = 4 * M p ^ 2 := by ring
        calc _ ≤ (p.1.1.1 + 1) * (4 * (M p ^ 2 + (natEnc p.1.1.1).length + 1)) := Nat.mul_le_mul_left _ (by clear * - hsq; omega)
          _ = 4 * ((p.1.1.1 + 1) * (M p ^ 2 + (natEnc p.1.1.1).length + 1)) := by ring
      have h2 : (q.length + 1) * (maxBits q + (natEnc p.1.1.2).length + 1) ^ 2 ≤ 4 * (D p ^ 2 * M p ^ 2) := by
        have hDsq : D p ≤ D p ^ 2 := by dsimp only [D]; nlinarith
        calc _ ≤ D p ^ 2 * (2 * M p) ^ 2 := Nat.mul_le_mul (le_trans hDq hDsq) (Nat.pow_le_pow_left hMq 2)
          _ = 4 * (D p ^ 2 * M p ^ 2) := by ring
      have h3 : (q.length + 1) ^ 2 * (maxBits q + (natEnc p.1.1.2).length + 1) ≤ 2 * (D p ^ 3 * M p) := by
        have hD3 : D p ^ 2 ≤ D p ^ 3 :=
          calc D p ^ 2 = D p ^ 2 * 1 := (mul_one _).symm
            _ ≤ D p ^ 2 * D p := Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
            _ = D p ^ 3 := by ring
        calc _ ≤ D p ^ 3 * (2 * M p) := Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left hDq 2) hD3) hMq
          _ = 2 * (D p ^ 3 * M p) := by ring
      dsimp only [q, D, M] at h1 h2 h3 ⊢; clear * - h1 h2 h3; omega)
    (fun p => by
      dsimp only [L, D, M]
      have hqL := (fPolyDivMod_length_le p.1.2.2 p.2 p.1.1.1 p.1.1.2).1
      have hqM := (fPolyDivMod_maxBits_le p.1.2.2 p.2 p.1.1.1 p.1.1.2).1
      set q := (fPolyDivMod p.1.2.2 p.2 p.1.1.1 p.1.1.2).1
      have hm : (q.length + 1) * (maxBits q + (natEnc p.1.1.2).length + 1) ≤ 2 * (D p * M p) := by
        calc _ ≤ D p * (2 * M p) := Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [M]; omega)
          _ = 2 * (D p * M p) := by ring
      dsimp only [q, D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hRP) hQ) hasTS_tmFPolyMonic
  unfold tmTraceSplitStage2Core
  exact hasTS_mono 40 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_pair hV (hasTS_of_isLin hV (isLin_id eP)) hG2))

private lemma hasTS_tmTraceSplitStage2 :
    HasTS
      (fun p : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ =>
        let D := p.1.2.2.length + p.2.length + 1
        let M := maxBits p.1.2.2 + maxBits p.2 + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1
        (p.1.1.1 + 1) * (M ^ 2 + (natEnc p.1.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M)
      (fun p : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ =>
        let D := p.1.2.2.length + p.2.length + 1
        let M := maxBits p.1.2.2 + maxBits p.2 + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1
        D * M + (natEnc p.1.1.1).length)
      tmTraceSplitStage2 := by
  let eP := pairBitEnc splitInEnc polyEnc
  let D : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ → ℕ := fun p => p.1.2.2.length + p.2.length + 1
  let M : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ → ℕ := fun p =>
    maxBits p.1.2.2 + maxBits p.2 + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1
  let T : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ → ℕ := fun p =>
    (p.1.1.1 + 1) * (M p ^ 2 + (natEnc p.1.1.1).length + 1) + D p ^ 2 * M p ^ 2 + D p ^ 3 * M p
  let L : ((ℕ × ℕ) × (ℕ × List ℕ)) × List ℕ → ℕ := fun p => D p * M p + (natEnc p.1.1.1).length
  have hEncDM : ∀ p, (eP p).length + 1 ≤ 40 * L p := fun p => by
    dsimp only [eP, splitInEnc, L, D, M]
    have h1 : 1 ≤ D p * M p := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hfE : (polyEnc p.1.2.2).length ≤ 2 * (D p * M p) := by
      calc _ ≤ p.1.2.2.length * (2 * M p) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D p * (2 * M p) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D p * M p) := by ring
    have hgE : (polyEnc p.2).length ≤ 2 * (D p * M p) := by
      calc _ ≤ p.2.length * (2 * M p) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D p * (2 * M p) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D p * M p) := by ring
    have hAP : (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1 ≤ D p * M p :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
    dsimp only [D, M] at h1 hfE hgE hAP ⊢; clear * - h1 hfE hgE hAP; omega
  have hV : ValidTL eP (fun p => 40 * T p) (fun p => 40 * L p) := fun p => by
    refine ⟨hEncDM p, ?_⟩
    dsimp only [T, L]
    have h1 : D p * M p ≤ D p ^ 2 * M p ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc p.1.1.1).length ≤ (p.1.1.1 + 1) * (M p ^ 2 + (natEnc p.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  have hX : IsLin (TM2Spec.fst splitInEnc polyEnc) := isLin_fst _ _
  have hG1 : IsLin (TM2Spec.snd splitInEnc polyEnc) := isLin_snd _ _
  have hF := isLin_comp (isLin_comp hX (isLin_snd nat2Enc (pairBitEnc natEnc polyEnc))) (isLin_snd natEnc polyEnc)
  have hLF := hasTS_comp_gen hV 1
    (fun p => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D p * M p := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hfE : (listBitEnc natEnc p.1.2.2).length + 1 ≤ 3 * (D p * M p) := by
        have h : (polyEnc p.1.2.2).length ≤ 2 * (D p * M p) := by
          calc _ ≤ p.1.2.2.length * (2 * M p) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D p * (2 * M p) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D p * M p) := by ring
        dsimp only [polyEnc] at h; clear * - h h1; omega
      have hDsq : p.1.2.2.length + 1 ≤ D p ^ 2 := by
        have : p.1.2.2.length + 1 ≤ D p := by dsimp only [D]; omega
        have : D p ≤ D p ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : (p.1.2.2.length + 1) * ((listBitEnc natEnc p.1.2.2).length + 1) ≤ 3 * (D p ^ 3 * M p) := by
        calc _ ≤ D p ^ 2 * (3 * (D p * M p)) := Nat.mul_le_mul hDsq hfE
          _ = 3 * (D p ^ 3 * M p) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun p => by
      have h := hEncDM p; dsimp only [eP, splitInEnc] at h
      rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length] at h
      dsimp only [polyEnc] at h ⊢; omega)
    (hasTS_of_isLin hV hF) (hasTS_tmListLen natEnc 0 rfl)
  have hLG1 := hasTS_comp_gen hV 1
    (fun p => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D p * M p := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hgE : (listBitEnc natEnc p.2).length + 1 ≤ 3 * (D p * M p) := by
        have h : (polyEnc p.2).length ≤ 2 * (D p * M p) := by
          calc _ ≤ p.2.length * (2 * M p) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D p * (2 * M p) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D p * M p) := by ring
        dsimp only [polyEnc] at h; clear * - h h1; omega
      have hDsq : p.2.length + 1 ≤ D p ^ 2 := by
        have : p.2.length + 1 ≤ D p := by dsimp only [D]; omega
        have : D p ≤ D p ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : (p.2.length + 1) * ((listBitEnc natEnc p.2).length + 1) ≤ 3 * (D p ^ 3 * M p) := by
        calc _ ≤ D p ^ 2 * (3 * (D p * M p)) := Nat.mul_le_mul hDsq hgE
          _ = 3 * (D p ^ 3 * M p) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun p => by
      have h := hEncDM p; dsimp only [eP] at h; rw [pairBitEnc_length splitInEnc] at h
      dsimp only [polyEnc] at h ⊢; omega)
    (hasTS_of_isLin hV hG1) (hasTS_tmListLen natEnc 0 rfl)
  have hRetF := hasTS_of_isLin hV
    (isLin_pair (isLin_const eP boolBitEnc false) (isLin_pair hF (isLin_tmListNil eP natEnc)))
  have hCore : HasTS (fun p => 40 * T p) (fun p => 40 * L p) tmTraceSplitStage2Core :=
    hasTS_mono 1 (fun _ => by dsimp only [T, D, M]; omega) (fun _ => by dsimp only [L, D, M]; omega)
      hasTS_tmTraceSplitStage2Core
  have hElse := hasTS_comp_gen hV 4
    (fun p => by
      dsimp only [T, D, M, fTraceSplitStage2CoreFn]
      have hg2L : (fPolyMonic (fPolyDivMod p.1.2.2 p.2 p.1.1.1 p.1.1.2).1 p.1.1.1 p.1.1.2).length ≤ p.1.2.2.length :=
        le_trans (fPolyMonic_length_le _ _ _) (fPolyDivMod_length_le _ _ _ _).1
      have hg2M := fPolyMonic_maxBits_le (fPolyDivMod p.1.2.2 p.2 p.1.1.1 p.1.1.2).1 p.1.1.1 p.1.1.2
      set g₂ := fPolyMonic (fPolyDivMod p.1.2.2 p.2 p.1.1.1 p.1.1.2).1 p.1.1.1 p.1.1.2
      have h1 : 1 ≤ D p * M p := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hfE : (polyEnc p.1.2.2).length ≤ 2 * (D p * M p) := by
        calc _ ≤ p.1.2.2.length * (2 * M p) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D p * (2 * M p) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D p * M p) := by ring
      have hg1E : (polyEnc p.2).length ≤ 2 * (D p * M p) := by
        calc _ ≤ p.2.length * (2 * M p) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D p * (2 * M p) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D p * M p) := by ring
      have hg2E : (polyEnc g₂).length ≤ 2 * (D p * M p) := by
        calc _ ≤ g₂.length * (2 * M p) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D p * (2 * M p) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D p * M p) := by ring
      have hDsum : p.1.2.2.length + p.2.length + g₂.length + 1 ≤ 2 * D p ^ 2 := by
        have hDsq : D p ≤ D p ^ 2 := by dsimp only [D]; nlinarith
        dsimp only [D] at hDsq ⊢; omega
      have hmul : (p.1.2.2.length + p.2.length + g₂.length + 1) *
          ((polyEnc p.1.2.2).length + (polyEnc p.2).length + (polyEnc g₂).length + 1) ≤ 14 * (D p ^ 3 * M p) := by
        calc _ ≤ (2 * D p ^ 2) * (7 * (D p * M p)) := Nat.mul_le_mul hDsum (by clear * - hfE hg1E hg2E h1; omega)
          _ = 14 * (D p ^ 3 * M p) := by ring
      have hEncP := hEncDM p; dsimp only [L] at hEncP
      have hEncQ : (pairBitEnc eP polyEnc (p, g₂)).length + 1 ≤ 90 * (D p * M p + (natEnc p.1.1.1).length) := by
        rw [pairBitEnc_length eP]; dsimp only; clear * - hEncP hg2E h1; omega
      have hDM_le : D p * M p ≤ D p ^ 2 * M p ^ 2 :=
        Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
      have hR2_le : (natEnc p.1.1.1).length ≤ (p.1.1.1 + 1) * (M p ^ 2 + (natEnc p.1.1.1).length + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [eP, D, M] at hmul hEncQ hDM_le hR2_le ⊢
      clear * - hmul hEncQ hDM_le hR2_le; omega)
    (fun p => by
      dsimp only [L, D, M, fTraceSplitStage2CoreFn]
      have hg2L : (fPolyMonic (fPolyDivMod p.1.2.2 p.2 p.1.1.1 p.1.1.2).1 p.1.1.1 p.1.1.2).length ≤ p.1.2.2.length :=
        le_trans (fPolyMonic_length_le _ _ _) (fPolyDivMod_length_le _ _ _ _).1
      have hg2M := fPolyMonic_maxBits_le (fPolyDivMod p.1.2.2 p.2 p.1.1.1 p.1.1.2).1 p.1.1.1 p.1.1.2
      set g₂ := fPolyMonic (fPolyDivMod p.1.2.2 p.2 p.1.1.1 p.1.1.2).1 p.1.1.1 p.1.1.2
      have h1 : 1 ≤ D p * M p := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hg2E : (polyEnc g₂).length ≤ 2 * (D p * M p) := by
        calc _ ≤ g₂.length * (2 * M p) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D p * (2 * M p) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D p * M p) := by ring
      have hEncP := hEncDM p; dsimp only [L] at hEncP
      rw [pairBitEnc_length eP]; dsimp only
      dsimp only [eP, D, M] at hEncP hg2E h1 ⊢; clear * - hEncP hg2E h1; omega)
    hCore hasTS_tmTraceSplitStage2Check
  unfold tmTraceSplitStage2
  exact hasTS_mono 40 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_comp_lin hV hLG1 isLin_tmLeOne) hRetF
        (hasTS_cond hV (hasTS_comp_lin hV (hasTS_pair hV hLF hLG1) isLin_tmNatLe) hRetF hElse)))

private lemma hasTS_tmTraceSplitOne :
    HasTS
      (fun x : (ℕ × ℕ) × (ℕ × List ℕ) =>
        let D := x.2.2.length + 1
        let M := maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1
        (x.1.1 + D) * ((x.1.1 + 1) * (M ^ 2 + (natEnc x.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M))
      (fun x : (ℕ × ℕ) × (ℕ × List ℕ) =>
        let D := x.2.2.length + 1
        let M := maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1
        D * M + (natEnc x.1.1).length)
      tmTraceSplitOne := by
  let D : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x => x.2.2.length + 1
  let M : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x =>
    maxBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1).length + 1
  let T : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x =>
    (x.1.1 + D x) * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x)
  let L : (ℕ × ℕ) × (ℕ × List ℕ) → ℕ := fun x => D x * M x + (natEnc x.1.1).length
  have hEncDM : ∀ x, (splitInEnc x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [splitInEnc, L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hfE : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hAP : (natEnc x.1.2).length + (natEnc x.2.1).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
    dsimp only [D, M] at h1 hfE hAP ⊢; clear * - h1 hfE hAP; omega
  have hV : ValidTL splitInEnc (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have hD1 : 1 ≤ x.1.1 + D x := by dsimp only [D]; omega
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x ≤ T x :=
      Nat.le_mul_of_pos_left _ hD1
    dsimp only [T] at h3; clear * - h1 h2 h3; omega
  have hRP : IsLin (TM2Spec.fst nat2Enc (pairBitEnc natEnc polyEnc)) := isLin_fst _ _
  have hR₂ := isLin_comp hRP (isLin_fst natEnc natEnc)
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hF := isLin_comp (isLin_snd nat2Enc (pairBitEnc natEnc polyEnc)) (isLin_snd natEnc polyEnc)
  have hLF := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hfE : (listBitEnc natEnc x.2.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [polyEnc] at h; clear * - h h1; omega
      have hDsq : x.2.2.length + 1 ≤ D x ^ 2 := by
        have : x.2.2.length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : (x.2.2.length + 1) * ((listBitEnc natEnc x.2.2).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hDsq hfE
          _ = 3 * (D x ^ 3 * M x) := by ring
      have hT : D x ^ 3 * M x ≤ T x := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
      dsimp only [T, D, M] at hmul hT ⊢; clear * - hmul hT; omega)
    (fun x => by
      have h := hEncDM x; dsimp only [splitInEnc] at h
      rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length] at h; dsimp only [polyEnc] at h ⊢; omega)
    (hasTS_of_isLin hV hF) (hasTS_tmListLen natEnc 0 rfl)
  have hRetF := hasTS_of_isLin hV
    (isLin_pair (isLin_const splitInEnc boolBitEnc false) (isLin_pair hF (isLin_tmListNil splitInEnc natEnc)))
  have hStage1 : HasTS (fun x => 20 * T x) (fun x => 20 * L x) tmTraceSplitStage1 :=
    hasTS_mono 1 (fun _ => by dsimp only [T, D, M]; omega) (fun _ => by dsimp only [L, D, M]; omega)
      hasTS_tmTraceSplitStage1
  have hBody := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [T, D, M, fTraceSplitStage1Fn]
      have htrL := (fPolyTraceMod_bounds x.2.1 x.2.2 x.1.1 x.1.2).2.1
      have hg1L : (fPolyGcd x.2.2 (fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) x.1.1 x.1.2).length ≤ x.2.2.length := by
        have := fPolyGcd_length_le x.2.2 (fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) x.1.1 x.1.2; omega
      have hg1M := fPolyGcd_maxBits_le x.2.2 (fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) x.1.1 x.1.2
      set g₁ := fPolyGcd x.2.2 (fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) x.1.1 x.1.2
      have hDg : x.2.2.length + g₁.length + 1 ≤ 2 * D x := by dsimp only [D]; omega
      have hMg : maxBits x.2.2 + maxBits g₁ + (natEnc x.1.2).length + (natEnc x.2.1).length + 1 ≤ 2 * M x := by
        dsimp only [M]; omega
      have h1 : (x.1.1 + 1) * ((maxBits x.2.2 + maxBits g₁ + (natEnc x.1.2).length + (natEnc x.2.1).length + 1) ^ 2 +
            (natEnc x.1.1).length + 1) ≤ 4 * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1)) := by
        have hsq : (maxBits x.2.2 + maxBits g₁ + (natEnc x.1.2).length + (natEnc x.2.1).length + 1) ^ 2 ≤ 4 * M x ^ 2 := by
          calc _ ≤ (2 * M x) ^ 2 := Nat.pow_le_pow_left hMg 2
            _ = 4 * M x ^ 2 := by ring
        calc _ ≤ (x.1.1 + 1) * (4 * (M x ^ 2 + (natEnc x.1.1).length + 1)) := Nat.mul_le_mul_left _ (by clear * - hsq; omega)
          _ = 4 * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1)) := by ring
      have h2 : (x.2.2.length + g₁.length + 1) ^ 2 *
            (maxBits x.2.2 + maxBits g₁ + (natEnc x.1.2).length + (natEnc x.2.1).length + 1) ^ 2 ≤
          16 * (D x ^ 2 * M x ^ 2) := by
        calc _ ≤ (2 * D x) ^ 2 * (2 * M x) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hDg 2) (Nat.pow_le_pow_left hMg 2)
          _ = 16 * (D x ^ 2 * M x ^ 2) := by ring
      have h3 : (x.2.2.length + g₁.length + 1) ^ 3 *
            (maxBits x.2.2 + maxBits g₁ + (natEnc x.1.2).length + (natEnc x.2.1).length + 1) ≤
          16 * (D x ^ 3 * M x) := by
        calc _ ≤ (2 * D x) ^ 3 * (2 * M x) := Nat.mul_le_mul (Nat.pow_le_pow_left hDg 3) hMg
          _ = 16 * (D x ^ 3 * M x) := by ring
      have hCore : (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x ≤ T x :=
        Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega)
      dsimp only [T, g₁, D, M] at h1 h2 h3 hCore ⊢; clear * - h1 h2 h3 hCore; omega)
    (fun x => by
      dsimp only [L, D, M, fTraceSplitStage1Fn]
      have htrL := (fPolyTraceMod_bounds x.2.1 x.2.2 x.1.1 x.1.2).2.1
      have hg1L : (fPolyGcd x.2.2 (fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) x.1.1 x.1.2).length ≤ x.2.2.length := by
        have := fPolyGcd_length_le x.2.2 (fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) x.1.1 x.1.2; omega
      have hg1M := fPolyGcd_maxBits_le x.2.2 (fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) x.1.1 x.1.2
      set g₁ := fPolyGcd x.2.2 (fPolyTraceMod x.2.1 x.2.2 x.1.1 x.1.2) x.1.1 x.1.2
      have hm : (x.2.2.length + g₁.length + 1) *
          (maxBits x.2.2 + maxBits g₁ + (natEnc x.1.2).length + (natEnc x.2.1).length + 1) ≤ 4 * (D x * M x) := by
        calc _ ≤ (2 * D x) * (2 * M x) := Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [M]; omega)
          _ = 4 * (D x * M x) := by ring
      dsimp only [g₁, D, M] at hm ⊢; clear * - hm; omega)
    hStage1 hasTS_tmTraceSplitStage2
  unfold tmTraceSplitOne
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_comp_lin hV hLF isLin_tmLeTwo) hRetF
        (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero)) hRetF
          (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hR₂ isLin_tmIsZero)) hRetF hBody))))

/-! ### 5.3 Full Deterministic Trace-Splitting (`fTraceSplitRound`, `fTraceSplit`, `tmTraceSplit`) -/

/-- Degree weight of a polynomial list: `max 1 (f.length - 1)`. Always `≥ 1`, with `f.length ≤ 2 * degWt f`,
and non-increasing under every split returned by `fTraceSplitOne` (even for arbitrary/composite `P`)! -/
def degWt (f : List ℕ) : ℕ := max 1 (f.length - 1)

/-- Sum of degree weights across a list of factor polynomials. -/
def degWtSum (fs : List (List ℕ)) : ℕ := (fs.map degWt).sum

/-- Maximum coefficient bit-length across a list of polynomials. -/
def maxListBits : List (List ℕ) → ℕ
  | [] => 0
  | f :: fs => max (maxBits f) (maxListBits fs)

lemma degWt_pos (f : List ℕ) : 1 ≤ degWt f := le_max_left 1 _

lemma length_le_two_mul_degWt (f : List ℕ) : f.length ≤ 2 * degWt f := by
  unfold degWt; omega

lemma degWtSum_nil : degWtSum [] = 0 := rfl

lemma degWtSum_cons (f : List ℕ) (fs : List (List ℕ)) :
    degWtSum (f :: fs) = degWt f + degWtSum fs := rfl

lemma length_le_degWtSum (fs : List (List ℕ)) : fs.length ≤ degWtSum fs := by
  induction fs with
  | nil => simp [degWtSum]
  | cons f fs ih =>
    simp only [degWtSum_cons, List.length_cons]
    have := degWt_pos f; omega

lemma mem_degWt_le_degWtSum {f : List ℕ} {fs : List (List ℕ)} (hf : f ∈ fs) :
    degWt f ≤ degWtSum fs := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    simp only [degWtSum_cons]
    rcases List.mem_cons.mp hf with rfl | hmem
    · omega
    · have := ih hmem; omega

lemma mem_length_le_two_mul_degWtSum {f : List ℕ} {fs : List (List ℕ)} (hf : f ∈ fs) :
    f.length ≤ 2 * degWtSum fs :=
  le_trans (length_le_two_mul_degWt f) (Nat.mul_le_mul_left 2 (mem_degWt_le_degWtSum hf))

lemma headD_length_le_two_mul_degWtSum (fs : List (List ℕ)) :
    (fs.headD []).length ≤ 2 * degWtSum fs := by
  cases fs with
  | nil => simp
  | cons f rest =>
    exact mem_length_le_two_mul_degWtSum (List.mem_cons_self ..)

lemma mem_maxBits_le_maxListBits {f : List ℕ} {fs : List (List ℕ)} (hf : f ∈ fs) :
    maxBits f ≤ maxListBits fs := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    simp only [maxListBits]
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

lemma headD_maxBits_le_maxListBits (fs : List (List ℕ)) :
    maxBits (fs.headD []) ≤ maxListBits fs := by
  cases fs with
  | nil => simp [maxBits]
  | cons f rest => exact le_max_left _ _

lemma polyListEnc_length_le (fs : List (List ℕ)) :
    (polyListEnc fs).length ≤ 10 * degWtSum fs * (maxListBits fs + 1) := by
  induction fs with
  | nil => simp [polyListEnc, listBitEnc]
  | cons f rest ih =>
    have hcons : (polyListEnc (f :: rest)).length = 2 * (polyEnc f).length + 2 + (polyListEnc rest).length := by
      simp only [polyListEnc, listBitEnc_length, List.map_cons, List.sum_cons]
    rw [hcons, degWtSum_cons, maxListBits]
    set M := max (maxBits f) (maxListBits rest)
    have hM1 : maxBits f ≤ M := le_max_left _ _
    have hM2 : maxListBits rest ≤ M := le_max_right _ _
    have hfE : (polyEnc f).length ≤ 4 * degWt f * (M + 1) := by
      have h1 := polyEnc_length_le_mul_maxBits f
      have h2 := length_le_two_mul_degWt f
      calc (polyEnc f).length ≤ f.length * (2 * maxBits f + 2) := h1
        _ ≤ (2 * degWt f) * (2 * M + 2) := Nat.mul_le_mul h2 (by omega)
        _ = 4 * degWt f * (M + 1) := by ring
    have h2le : 2 ≤ 2 * degWt f * (M + 1) := by
      have h1 : 1 ≤ degWt f := degWt_pos f
      have h2 : 1 ≤ M + 1 := by omega
      have hmul : 1 ≤ degWt f * (M + 1) := Nat.mul_pos h1 h2
      have hrew : 2 * degWt f * (M + 1) = 2 * (degWt f * (M + 1)) := by ring
      omega
    have htail : (polyListEnc rest).length ≤ 10 * degWtSum rest * (M + 1) :=
      le_trans ih (Nat.mul_le_mul_left (10 * degWtSum rest) (Nat.add_le_add_right hM2 1))
    have hexp : 10 * (degWt f + degWtSum rest) * (M + 1) =
        10 * degWt f * (M + 1) + 10 * degWtSum rest * (M + 1) := by ring
    have hhead : 2 * (polyEnc f).length + 2 ≤ 10 * degWt f * (M + 1) := by
      have : 10 * degWt f * (M + 1) = 2 * (4 * degWt f * (M + 1)) + 2 * degWt f * (M + 1) := by ring
      omega
    rw [hexp]; clear * - hhead htail; omega

/-- Process every factor in `rem`, pushing unsplit or split factors onto `acc`. -/
def fTraceSplitRoundLoop (R₂ P a : ℕ) : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], acc => acc
  | f :: rest, acc =>
    match fTraceSplitOne a f R₂ P with
    | .inl g => fTraceSplitRoundLoop R₂ P a rest (g :: acc)
    | .inr (g₁, g₂) => fTraceSplitRoundLoop R₂ P a rest (g₁ :: g₂ :: acc)

/-- Single trace-splitting round for basis element `a` across all factors in `fs`. -/
def fTraceSplitRound (a : ℕ) (fs : List (List ℕ)) (R₂ P : ℕ) : List (List ℕ) :=
  fTraceSplitRoundLoop R₂ P a fs []

/-- Outer `R₂`-round trace-splitting loop doubling `a ↦ 2 * a` at each round. -/
def fTraceSplitLoop (R₂ P : ℕ) : ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | 0, _, fs => fs
  | rem + 1, a, fs => fTraceSplitLoop R₂ P rem (2 * a) (fTraceSplitRound a fs R₂ P)

/-- Top-level deterministic trace-splitting factorization of a monic squarefree `H` over `𝔽₂[x]/(P)`. -/
def fTraceSplit (H : List ℕ) (R₂ P : ℕ) : List (List ℕ) :=
  if decide (R₂ = 0) || decide (P = 0) || decide (H.length ≤ 1) then []
  else fTraceSplitLoop R₂ P R₂ 1 [H]

lemma fTraceSplitRoundLoop_bounds (R₂ P a : ℕ) :
    ∀ rem acc : List (List ℕ),
      degWtSum (fTraceSplitRoundLoop R₂ P a rem acc) ≤ degWtSum rem + degWtSum acc ∧
      maxListBits (fTraceSplitRoundLoop R₂ P a rem acc) ≤
        max (maxListBits rem) (max (maxListBits acc) (natEnc P).length) ∧
      ((∀ f ∈ rem, 2 ≤ f.length) → (∀ f ∈ acc, 2 ≤ f.length) →
        ∀ f ∈ fTraceSplitRoundLoop R₂ P a rem acc, 2 ≤ f.length) := by
  intro rem
  induction rem with
  | nil =>
    intro acc
    simp only [fTraceSplitRoundLoop, degWtSum_nil, zero_add, maxListBits]
    exact ⟨le_rfl, le_trans (le_max_left _ _) (le_max_right _ _), fun _ hacc => hacc⟩
  | cons f rest ih =>
    intro acc
    unfold fTraceSplitRoundLoop
    have hbd := fTraceSplitOne_bounds a f R₂ P
    cases hsp : fTraceSplitOne a f R₂ P with
    | inl g =>
      rw [hsp] at hbd
      rcases ih (g :: acc) with ⟨hW, hM, hL⟩
      rw [hbd] at hW hM hL ⊢
      simp only [degWtSum_cons, maxListBits] at hW hM ⊢
      refine ⟨by omega, by omega, fun hrem hacc => ?_⟩
      exact hL (fun u hu => hrem u (List.mem_cons_of_mem _ hu))
        (fun u hu => by rcases List.mem_cons.mp hu with rfl | hu'
                        · exact hrem u (List.mem_cons_self ..)
                        · exact hacc u hu')
    | inr p =>
      rcases p with ⟨g₁, g₂⟩
      rw [hsp] at hbd
      rcases hbd with ⟨_, _, hg1_ge, hg2_ge, hg1_lt, _, hsum, hg1M, hg2M⟩
      rcases ih (g₁ :: g₂ :: acc) with ⟨hW, hM, hL⟩
      simp only [degWtSum_cons, maxListBits] at hW hM ⊢
      have hw_split : degWt g₁ + degWt g₂ ≤ degWt f := by unfold degWt; omega
      refine ⟨by omega, by omega, fun hrem hacc => ?_⟩
      exact hL (fun u hu => hrem u (List.mem_cons_of_mem _ hu))
        (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu1
          · exact hg1_ge
          · rcases List.mem_cons.mp hu1 with rfl | hu2
            · exact hg2_ge
            · exact hacc u hu2)

lemma fTraceSplitRound_bounds (a : ℕ) (fs : List (List ℕ)) (R₂ P : ℕ) :
    degWtSum (fTraceSplitRound a fs R₂ P) ≤ degWtSum fs ∧
    maxListBits (fTraceSplitRound a fs R₂ P) ≤ max (maxListBits fs) (natEnc P).length ∧
    ((∀ f ∈ fs, 2 ≤ f.length) → ∀ f ∈ fTraceSplitRound a fs R₂ P, 2 ≤ f.length) := by
  have h := fTraceSplitRoundLoop_bounds R₂ P a fs []
  simp only [fTraceSplitRound, degWtSum_nil, add_zero, maxListBits] at h ⊢
  exact ⟨h.1, by omega, fun hfs => h.2.2 hfs (fun _ h => by cases h)⟩

lemma fTraceSplitLoop_bounds (R₂ P : ℕ) :
    ∀ rem a fs,
      degWtSum (fTraceSplitLoop R₂ P rem a fs) ≤ degWtSum fs ∧
      maxListBits (fTraceSplitLoop R₂ P rem a fs) ≤ max (maxListBits fs) (natEnc P).length ∧
      ((∀ f ∈ fs, 2 ≤ f.length) → ∀ f ∈ fTraceSplitLoop R₂ P rem a fs, 2 ≤ f.length) := by
  intro rem
  induction rem with
  | zero =>
    intro a fs
    simp only [fTraceSplitLoop]
    exact ⟨le_rfl, le_max_left _ _, id⟩
  | succ r ih =>
    intro a fs
    unfold fTraceSplitLoop
    have hr := fTraceSplitRound_bounds a fs R₂ P
    have hrec := ih (2 * a) (fTraceSplitRound a fs R₂ P)
    refine ⟨le_trans hrec.1 hr.1, ?_, fun hfs => hrec.2.2 (hr.2.2 hfs)⟩
    omega

lemma fTraceSplit_bounds (H : List ℕ) (R₂ P : ℕ) :
    degWtSum (fTraceSplit H R₂ P) ≤ H.length - 1 ∧
    (fTraceSplit H R₂ P).length ≤ H.length - 1 ∧
    maxListBits (fTraceSplit H R₂ P) ≤ max (maxBits H) (natEnc P).length ∧
    (∀ f ∈ fTraceSplit H R₂ P, 2 ≤ f.length) := by
  unfold fTraceSplit
  split_ifs with h
  · simp [degWtSum, maxListBits]
  · have hH : 2 ≤ H.length := by
      by_contra hlt; apply h; simp [show H.length ≤ 1 by omega]
    have hb := fTraceSplitLoop_bounds R₂ P R₂ 1 [H]
    have hw : degWtSum [H] = H.length - 1 := by
      simp only [degWtSum_cons, degWtSum_nil, add_zero, degWt]; omega
    have hm : maxListBits [H] = maxBits H := by simp [maxListBits]
    rw [hw, hm] at hb
    refine ⟨hb.1, le_trans (length_le_degWtSum _) hb.1, hb.2.1,
      hb.2.2 (fun f hf => by simp at hf; subst hf; exact hH)⟩

/-! ### 5.4 Pure-Math Completeness Proof of `fTraceSplit` -/

private def SplitInv (P R₂ k : ℕ) (S : Finset (AdjoinRoot (natToPolyF2 P))) (fs : List (List ℕ)) : Prop :=
  ∃ (parts : List (Finset (AdjoinRoot (natToPolyF2 P)))) (hlen : parts.length = fs.length),
    (∀ i (hi : i < fs.length),
      let pi := parts[i]'(by omega)
      let fi := fs[i]
      pi.Nonempty ∧
      polyOfList P fi = prodLin pi ∧
      PolyTrimmed fi ∧ PolyBounded R₂ fi ∧
      ∀ r₁ ∈ pi, ∀ r₂ ∈ pi, ∀ j < k,
        (tracePoly (mkF P (2 ^ j)) R₂).eval r₁ = (tracePoly (mkF P (2 ^ j)) R₂).eval r₂) ∧
    parts.Pairwise Disjoint ∧
    parts.foldr (· ∪ ·) ∅ = S

private lemma splitInv_cons {P R₂ k : ℕ} {S p : Finset (AdjoinRoot (natToPolyF2 P))}
    {f : List ℕ} {fs : List (List ℕ)}
    (hInv : SplitInv P R₂ k S fs)
    (hp_ne : p.Nonempty) (hf_eq : polyOfList P f = prodLin p)
    (hf_tr : PolyTrimmed f) (hf_bd : PolyBounded R₂ f)
    (hagree : ∀ r₁ ∈ p, ∀ r₂ ∈ p, ∀ j < k,
      (tracePoly (mkF P (2 ^ j)) R₂).eval r₁ = (tracePoly (mkF P (2 ^ j)) R₂).eval r₂)
    (hdisj : Disjoint p S) :
    SplitInv P R₂ k (p ∪ S) (f :: fs) := by
  rcases hInv with ⟨parts, hlen, hmem, hpw, hfold⟩
  refine ⟨p :: parts, by simp [hlen], ?_, ?_, by simp [hfold]⟩
  · intro i hi
    cases i with
    | zero => exact ⟨hp_ne, hf_eq, hf_tr, hf_bd, hagree⟩
    | succ i' => exact hmem i' (by simp at hi; omega)
  · rw [List.pairwise_cons]
    refine ⟨fun q hq => ?_, hpw⟩
    have hq_sub : q ⊆ S := by
      rw [← hfold]
      clear hlen hmem hpw hfold hdisj
      induction parts with
      | nil => cases hq
      | cons a as ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Finset.subset_union_left
        · exact Finset.Subset.trans (ih hq') Finset.subset_union_right
    exact Disjoint.mono_right hq_sub hdisj

private lemma fTraceSplitRoundLoop_splitInv {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    (k : ℕ) (S : Finset (AdjoinRoot (natToPolyF2 P))) :
    ∀ rem acc : List (List ℕ),
      ∀ S_rem S_acc : Finset (AdjoinRoot (natToPolyF2 P)),
        SplitInv P R₂ k S_rem rem →
        SplitInv P R₂ (k + 1) S_acc acc →
        Disjoint S_rem S_acc →
        S_rem ∪ S_acc = S →
        SplitInv P R₂ (k + 1) S (fTraceSplitRoundLoop R₂ P (2 ^ k) rem acc) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have _ : CharP (AdjoinRoot (natToPolyF2 P)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (natToPolyF2 P))).injective 2
  have hfix : ∀ x : AdjoinRoot (natToPolyF2 P), x ^ (2 ^ R₂) = x :=
    adjoinRoot_pow_two_pow_eq_self hIrr hdeg hR₂
  intro rem
  induction rem with
  | nil =>
    intro acc S_rem S_acc hRem hAcc _ hunion
    rcases hRem with ⟨parts, hlen, _, _, hfold⟩
    cases parts with
    | nil =>
      simp only [List.foldr_nil] at hfold
      subst hfold; simp only [Finset.empty_union] at hunion; subst hunion
      exact hAcc
    | cons _ _ => simp at hlen
  | cons f rest ih =>
    intro acc S_rem S_acc hRem hAcc hdisj_ra hunion_ra
    rcases hRem with ⟨parts, hlen, hmem, hpw, hfold⟩
    cases parts with
    | nil => simp at hlen
    | cons p ps =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.foldr_cons] at hfold
      rcases List.pairwise_cons.mp hpw with ⟨hp_disj, hps_pw⟩
      set S_rest := ps.foldr (· ∪ ·) ∅
      have hRem_rest : SplitInv P R₂ k S_rest rest :=
        ⟨ps, hlen, fun i hi => hmem (i + 1) (by simp; omega), hps_pw, rfl⟩
      have hmem0 := hmem 0 (by simp)
      simp only [List.getElem_cons_zero] at hmem0
      rcases hmem0 with ⟨hp_ne, hf_eq, hf_tr, hf_bd, hp_agree⟩
      have hp_disj_rest : Disjoint p S_rest := by
        have haux : ∀ qs : List (Finset (AdjoinRoot (natToPolyF2 P))),
            (∀ u ∈ qs, Disjoint p u) → Disjoint p (qs.foldr (· ∪ ·) ∅) := by
          intro qs
          induction qs with
          | nil => intro _; simp
          | cons q qs ihq =>
            intro hq
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hq q (List.mem_cons_self ..), ihq (fun u hu => hq u (List.mem_cons_of_mem _ hu))⟩
        exact haux ps hp_disj
      have hp_disj_acc : Disjoint p S_acc :=
        Disjoint.mono_left (by rw [← hfold]; exact Finset.subset_union_left) hdisj_ra
      have hrest_disj_acc : Disjoint S_rest S_acc :=
        Disjoint.mono_left (by rw [← hfold]; exact Finset.subset_union_right) hdisj_ra
      set S₀ := p.filter (fun r => (tracePoly (mkF P (2 ^ k)) R₂).eval r = 0)
      set S₁ := p.filter (fun r => (tracePoly (mkF P (2 ^ k)) R₂).eval r ≠ 0)
      have h01_disj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have h01_union : S₀ ∪ S₁ = p := by
        ext r; simp only [Finset.mem_union, S₀, S₁, Finset.mem_filter]; tauto
      have h0_agree : ∀ r₁ ∈ S₀, ∀ r₂ ∈ S₀, ∀ j < k + 1,
          (tracePoly (mkF P (2 ^ j)) R₂).eval r₁ = (tracePoly (mkF P (2 ^ j)) R₂).eval r₂ := by
        intro r₁ hr1 r₂ hr2 j hj
        rcases Finset.mem_filter.mp hr1 with ⟨hr1p, h1⟩
        rcases Finset.mem_filter.mp hr2 with ⟨hr2p, h2⟩
        by_cases hjk : j = k
        · subst hjk; rw [h1, h2]
        · exact hp_agree r₁ hr1p r₂ hr2p j (by omega)
      have h1_agree : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₁, ∀ j < k + 1,
          (tracePoly (mkF P (2 ^ j)) R₂).eval r₁ = (tracePoly (mkF P (2 ^ j)) R₂).eval r₂ := by
        intro r₁ hr1 r₂ hr2 j hj
        rcases Finset.mem_filter.mp hr1 with ⟨hr1p, h1⟩
        rcases Finset.mem_filter.mp hr2 with ⟨hr2p, h2⟩
        by_cases hjk : j = k
        · subst hjk
          have hv1 := (tracePoly_eval_zero_or_one (mkF P (2 ^ j)) r₁ R₂ (hfix _)).resolve_left h1
          have hv2 := (tracePoly_eval_zero_or_one (mkF P (2 ^ j)) r₂ R₂ (hfix _)).resolve_left h2
          rw [hv1, hv2]
        · exact hp_agree r₁ hr1p r₂ hr2p j (by omega)
      have hspec := fTraceSplitOne_spec hIrr hdeg hR₂ (2 ^ k) hf_eq hf_tr hf_bd
      unfold fTraceSplitRoundLoop
      by_cases hS0 : S₀ = ∅
      · have hres := hspec.1 (Or.inl hS0)
        rw [hres]; dsimp only
        have hp_eq_S1 : p = S₁ := by rw [← h01_union, hS0, Finset.empty_union]
        have hp_agree' : ∀ r₁ ∈ p, ∀ r₂ ∈ p, ∀ j < k + 1,
            (tracePoly (mkF P (2 ^ j)) R₂).eval r₁ = (tracePoly (mkF P (2 ^ j)) R₂).eval r₂ := by
          rw [hp_eq_S1]; exact h1_agree
        have hAcc' := splitInv_cons hAcc hp_ne hf_eq hf_tr hf_bd hp_agree' hp_disj_acc
        have hdisj' : Disjoint S_rest (p ∪ S_acc) :=
          Finset.disjoint_union_right.mpr ⟨hp_disj_rest.symm, hrest_disj_acc⟩
        have hunion' : S_rest ∪ (p ∪ S_acc) = S := by
          rw [← hunion_ra, ← hfold]; ext x; simp only [Finset.mem_union]; tauto
        exact ih (f :: acc) S_rest (p ∪ S_acc) hRem_rest hAcc' hdisj' hunion'
      · by_cases hS1 : S₁ = ∅
        · have hres := hspec.1 (Or.inr hS1)
          rw [hres]; dsimp only
          have hp_eq_S0 : p = S₀ := by rw [← h01_union, hS1, Finset.union_empty]
          have hp_agree' : ∀ r₁ ∈ p, ∀ r₂ ∈ p, ∀ j < k + 1,
              (tracePoly (mkF P (2 ^ j)) R₂).eval r₁ = (tracePoly (mkF P (2 ^ j)) R₂).eval r₂ := by
            rw [hp_eq_S0]; exact h0_agree
          have hAcc' := splitInv_cons hAcc hp_ne hf_eq hf_tr hf_bd hp_agree' hp_disj_acc
          have hdisj' : Disjoint S_rest (p ∪ S_acc) :=
            Finset.disjoint_union_right.mpr ⟨hp_disj_rest.symm, hrest_disj_acc⟩
          have hunion' : S_rest ∪ (p ∪ S_acc) = S := by
            rw [← hunion_ra, ← hfold]; ext x; simp only [Finset.mem_union]; tauto
          exact ih (f :: acc) S_rest (p ∪ S_acc) hRem_rest hAcc' hdisj' hunion'
        · have hS0_ne : S₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
          have hS1_ne : S₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS1
          rcases hspec.2 hS0_ne hS1_ne with ⟨g₁, g₂, hres, hg1_eq, hg2_eq, hg1_tr, hg2_tr, hg1_bd, hg2_bd⟩
          rw [hres]; dsimp only
          have hS1_disj_acc : Disjoint S₁ S_acc :=
            Disjoint.mono_left (by rw [← h01_union]; exact Finset.subset_union_right) hp_disj_acc
          have hS0_disj_acc : Disjoint S₀ S_acc :=
            Disjoint.mono_left (by rw [← h01_union]; exact Finset.subset_union_left) hp_disj_acc
          have hAcc1 := splitInv_cons hAcc hS1_ne hg2_eq hg2_tr hg2_bd h1_agree hS1_disj_acc
          have hS0_disj_1acc : Disjoint S₀ (S₁ ∪ S_acc) :=
            Finset.disjoint_union_right.mpr ⟨h01_disj, hS0_disj_acc⟩
          have hAcc2 := splitInv_cons hAcc1 hS0_ne hg1_eq hg1_tr hg1_bd h0_agree hS0_disj_1acc
          have hdisj' : Disjoint S_rest (S₀ ∪ (S₁ ∪ S_acc)) := by
            rw [← Finset.union_assoc, h01_union]
            exact Finset.disjoint_union_right.mpr ⟨hp_disj_rest.symm, hrest_disj_acc⟩
          have hunion' : S_rest ∪ (S₀ ∪ (S₁ ∪ S_acc)) = S := by
            ext x
            have h1 := Finset.ext_iff.mp h01_union x
            have h2 := Finset.ext_iff.mp hunion_ra x
            have h3 := Finset.ext_iff.mp hfold x
            simp only [Finset.mem_union] at h1 h2 h3 ⊢; clear * - h1 h2 h3; tauto
          exact ih (g₁ :: g₂ :: acc) S_rest (S₀ ∪ (S₁ ∪ S_acc)) hRem_rest hAcc2 hdisj' hunion'

private lemma fTraceSplitLoop_splitInv {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    (S : Finset (AdjoinRoot (natToPolyF2 P))) :
    ∀ rem k fs, SplitInv P R₂ k S fs →
      SplitInv P R₂ (k + rem) S (fTraceSplitLoop R₂ P rem (2 ^ k) fs) := by
  intro rem
  induction rem with
  | zero => intro k fs h; simpa [fTraceSplitLoop] using h
  | succ r ih =>
    intro k fs hInv
    unfold fTraceSplitLoop
    have hround : SplitInv P R₂ (k + 1) S (fTraceSplitRound (2 ^ k) fs R₂ P) :=
      fTraceSplitRoundLoop_splitInv hIrr hdeg hR₂ k S fs [] S ∅ hInv
        ⟨[], rfl, fun _ hi => by simp at hi, List.Pairwise.nil, rfl⟩
        (Finset.disjoint_empty_right S) (Finset.union_empty S)
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
    rw [hpow]
    have hrec := ih (k + 1) (fTraceSplitRound (2 ^ k) fs R₂ P) hround
    rwa [show k + 1 + r = k + (r + 1) by omega] at hrec

/-- **Completeness of Deterministic Trace-Splitting (`fTraceSplit`)**:
For irreducible degree-`R₂` `P` (`R₂ ≥ 1`) and any nonempty `S ⊆ F = AdjoinRoot (natToPolyF2 P)`,
running `fTraceSplit H R₂ P` on `H` representing `∏_{r ∈ S} (X - C r)` splits `H` completely into
linear monic factors `[1, c]` with `c < 2 ^ R₂`, pairwise distinct roots, and exact root set `S`. -/
theorem fTraceSplit_complete {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    {H : List ℕ} {S : Finset (AdjoinRoot (natToPolyF2 P))}
    (hS_ne : S.Nonempty) (hH_eq : polyOfList P H = prodLin S)
    (hH_tr : PolyTrimmed H) (hH_bd : PolyBounded R₂ H) :
    let fs := fTraceSplit H R₂ P
    (∀ f ∈ fs, ∃ c < 2 ^ R₂, f = [1, c] ∧ mkF P c ∈ S) ∧
    (fs.map (fun f => f.tail.headD 0)).Nodup ∧
    (fs.map (fun f => f.tail.headD 0)).toFinset.image (mkF P) = S ∧
    fs.length = S.card := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have _ : CharP (AdjoinRoot (natToPolyF2 P)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (natToPolyF2 P))).injective 2
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hH_pne : polyOfList P H ≠ 0 := by rw [hH_eq]; exact prodLin_ne_zero S
  have hH_ne : H ≠ [] := fun h0 => hH_pne (by rw [h0]; rfl)
  have hH_len : H.length = S.card + 1 := by
    cases h : H with
    | nil => exact absurd h hH_ne
    | cons c cs =>
      rw [h] at hH_tr hH_bd hH_eq
      have hc0 : 0 < c := Nat.pos_of_ne_zero hH_tr
      have hclt : c < 2 ^ R₂ := polyBounded_lt_two_pow hH_bd c (List.mem_cons_self ..)
      have hd := polyOfList_natDegree_eq (cs := cs) (mkF_ne_zero_of_lt hdeg hc0 hclt)
      rw [hH_eq, prodLin_natDegree] at hd
      simp only [List.length_cons]; omega
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hcond : (decide (R₂ = 0) || decide (P = 0) || decide (H.length ≤ 1)) = false := by
    have h1 : decide (R₂ = 0) = false := decide_eq_false (by omega)
    have h2 : decide (P = 0) = false := decide_eq_false hP
    have h3 : decide (H.length ≤ 1) = false := decide_eq_false (by omega)
    simp [h1, h2, h3]
  have hfs_eq : fTraceSplit H R₂ P = fTraceSplitLoop R₂ P R₂ (2 ^ 0) [H] := by
    unfold fTraceSplit; simp only [hcond, Bool.false_eq_true, ↓reduceIte, pow_zero]
  have hinit : SplitInv P R₂ 0 S [H] := by
    refine ⟨[S], rfl, ?_, List.pairwise_singleton _ _, by simp⟩
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨hS_ne, hH_eq, hH_tr, hH_bd, fun _ _ _ _ j hj => by omega⟩
  have hEnd : SplitInv P R₂ R₂ S (fTraceSplit H R₂ P) := by
    rw [hfs_eq]
    simpa [zero_add] using fTraceSplitLoop_splitInv hIrr hdeg hR₂ S R₂ 0 [H] hinit
  rcases hEnd with ⟨parts, hlen, hmem, hpw, hfold⟩
  set fs := fTraceSplit H R₂ P
  -- Every part `parts[i]` has cardinality 1 by `exists_basis_trace_ne_zero`!
  have hPartSingle : ∀ i (hi : i < fs.length),
      ∃ r : AdjoinRoot (natToPolyF2 P), parts[i]'(by omega) = {r} ∧ r ∈ S ∧
        ∃ c < 2 ^ R₂, fs[i] = [1, c] ∧ mkF P c = r := by
    intro i hi
    rcases hmem i hi with ⟨hp_ne, hf_eq, hf_tr, hf_bd, hp_agree⟩
    rcases hp_ne with ⟨r, hr⟩
    have hp_sub : parts[i]'(by omega) = {r} := by
      ext x; simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have hdiff : x - r ≠ 0 := sub_ne_zero.mpr hne
        rcases exists_basis_trace_ne_zero hIrr hdeg hR₂ hdiff with ⟨j, hj, htr_ne⟩
        rw [← mkF_two_pow P j, tracePoly_eval_sub, sub_ne_zero] at htr_ne
        exact htr_ne (hp_agree x hx r hr j hj)
      · rintro rfl; exact hr
    have hrS : r ∈ S := by
      rw [← hfold]
      have hfold_mem : ∀ (qs : List (Finset (AdjoinRoot (natToPolyF2 P)))) (q : Finset (AdjoinRoot (natToPolyF2 P))),
          q ∈ qs → r ∈ q → r ∈ qs.foldr (· ∪ ·) ∅ := by
        intro qs
        induction qs with
        | nil => intro _ h; cases h
        | cons a as ih =>
          intro q hq hrq
          simp only [List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Or.inl hrq
          · exact Or.inr (ih q hq' hrq)
      exact hfold_mem parts (parts[i]'(by omega)) (List.getElem_mem (by omega)) hr
    have hf_len : fs[i].length = 2 := by
      have hf_ne : fs[i] ≠ [] := fun h0 => prodLin_ne_zero _ (by rw [← hf_eq, h0]; rfl)
      cases h : fs[i] with
      | nil => exact absurd h hf_ne
      | cons c cs =>
        rw [h] at hf_tr hf_bd hf_eq
        have hc0 : 0 < c := Nat.pos_of_ne_zero hf_tr
        have hclt : c < 2 ^ R₂ := polyBounded_lt_two_pow hf_bd c (List.mem_cons_self ..)
        have hd := polyOfList_natDegree_eq (cs := cs) (mkF_ne_zero_of_lt hdeg hc0 hclt)
        rw [hf_eq, hp_sub, prodLin_natDegree, Finset.card_singleton] at hd
        simp only [List.length_cons]; omega
    rcases List.length_eq_two.mp hf_len with ⟨c₁, c₀, hfi⟩
    rw [hfi] at hf_eq hf_bd
    have hc1_lt : c₁ < 2 ^ R₂ := polyBounded_lt_two_pow hf_bd c₁ (by simp)
    have hc0_lt : c₀ < 2 ^ R₂ := polyBounded_lt_two_pow hf_bd c₀ (by simp)
    have hpoly : Polynomial.C (mkF P c₁) * Polynomial.X + Polynomial.C (mkF P c₀) =
        Polynomial.X - Polynomial.C r := by
      simpa [polyOfList, prodLin, hp_sub] using hf_eq
    have h1_lt : 1 < 2 ^ R₂ := by
      have : 2 ^ 1 ≤ 2 ^ R₂ := Nat.pow_le_pow_right (by decide) hR₂; omega
    have hc1_eq : c₁ = 1 := by
      have hcoeff := congrArg (fun q : Polynomial (AdjoinRoot (natToPolyF2 P)) => q.coeff 1) hpoly
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Nat.one_ne_zero, ↓reduceIte, add_zero, Polynomial.coeff_sub, Polynomial.coeff_X_one,
        sub_zero] at hcoeff
      exact mkF_inj_of_lt hIrr hdeg hc1_lt h1_lt (by rw [hcoeff, mkF_one])
    have hc0_eq : mkF P c₀ = r := by
      have hcoeff := congrArg (fun q : Polynomial (AdjoinRoot (natToPolyF2 P)) => q.coeff 0) hpoly
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Nat.zero_ne_one,
        ↓reduceIte, zero_add, Polynomial.coeff_sub, Polynomial.coeff_X_zero, zero_sub] at hcoeff
      rw [hcoeff, CharTwo.neg_eq]
    subst hc1_eq
    exact ⟨r, hp_sub, hrS, c₀, hc0_lt, hfi, hc0_eq⟩
  have h1 : ∀ f ∈ fs, ∃ c < 2 ^ R₂, f = [1, c] ∧ mkF P c ∈ S := by
    intro f hf
    rcases List.mem_iff_getElem.mp hf with ⟨i, hi, rfl⟩
    rcases hPartSingle i hi with ⟨r, _, hrS, c, hclt, hfi, hcr⟩
    exact ⟨c, hclt, hfi, hcr ▸ hrS⟩
  have h2 : (fs.map (fun f => f.tail.headD 0)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [List.getElem_map] at hij
    have hi : i.val < fs.length := by simpa using i.isLt
    have hj : j.val < fs.length := by simpa using j.isLt
    rcases hPartSingle i.val hi with ⟨ri, hpi, _, ci, _, hfi, hci⟩
    rcases hPartSingle j.val hj with ⟨rj, hpj, _, cj, _, hfj, hcj⟩
    rw [hfi, hfj] at hij
    simp only [List.tail_cons, List.headD_cons] at hij
    have hreq : ri = rj := by rw [← hci, ← hcj, hij]
    by_contra hne_ij
    have hval_ne : i.val ≠ j.val := fun h => hne_ij (Fin.ext h)
    have hdisj_ij : Disjoint (parts[i.val]'(by omega)) (parts[j.val]'(by omega)) := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hlt
      · exact (List.pairwise_iff_getElem.mp hpw j.val i.val (by omega) (by omega) hgt).symm
    rw [hpi, hpj, hreq] at hdisj_ij
    exact Finset.disjoint_singleton.mp hdisj_ij rfl
  have h3 : (fs.map (fun f => f.tail.headD 0)).toFinset.image (mkF P) = S := by
    ext r
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨c, ⟨f, hf, rfl⟩, rfl⟩
      rcases h1 f hf with ⟨c', _, rfl, hc'S⟩
      simpa using hc'S
    · intro hrS
      rw [← hfold] at hrS
      have hex_p : ∃ q ∈ parts, r ∈ q := by
        have haux : ∀ qs : List (Finset (AdjoinRoot (natToPolyF2 P))),
            r ∈ qs.foldr (· ∪ ·) ∅ → ∃ q ∈ qs, r ∈ q := by
          intro qs
          induction qs with
          | nil => intro h; simp at h
          | cons q qs ih =>
            intro h
            simp only [List.foldr_cons, Finset.mem_union] at h
            rcases h with hrq | hrqs
            · exact ⟨q, List.mem_cons_self .., hrq⟩
            · rcases ih hrqs with ⟨q', hq', hrq'⟩
              exact ⟨q', List.mem_cons_of_mem _ hq', hrq'⟩
        exact haux parts hrS
      rcases hex_p with ⟨q, hq_mem, hrq⟩
      rcases List.mem_iff_getElem.mp hq_mem with ⟨i, hi, rfl⟩
      rcases hPartSingle i (by omega) with ⟨ri, hpi, _, ci, _, hfi, hci⟩
      rw [hpi, Finset.mem_singleton] at hrq; subst hrq
      refine ⟨ci, ⟨fs[i]'(by omega), List.getElem_mem (by omega), ?_⟩, hci⟩
      rw [hfi]; rfl
  have h4 : fs.length = S.card := by
    rw [← h3]
    have hinj : Set.InjOn (mkF P) ((fs.map (fun f => f.tail.headD 0)).toFinset : Set ℕ) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at ha hb
      rcases ha with ⟨fa, hfa, rfl⟩; rcases hb with ⟨fb, hfb, rfl⟩
      rcases h1 fa hfa with ⟨ca, hca, rfl, _⟩; rcases h1 fb hfb with ⟨cb, hcb, rfl, _⟩
      exact mkF_inj_of_lt hIrr hdeg hca hcb heq
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup h2, List.length_map]
  exact ⟨h1, h2, h3, h4⟩

/-! ### 5.5 `TM2Spec` Compilation of `tmTraceSplitRound` and `tmTraceSplit` -/

private abbrev splitRoundStEnc : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc)

private def fTraceSplitRoundCoreFn (st : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ))) :
    (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ))) × (Bool × (List ℕ × List ℕ)) :=
  let f := st.2.1.headD []
  let rest := st.2.1.tail
  (((st.1.1, st.1.2), (rest, st.2.2)), splitToTagged (fTraceSplitOne st.1.2 f st.1.1.1 st.1.1.2))

private noncomputable def tmTraceSplitRoundCore :
    TM2Spec splitRoundStEnc (pairBitEnc splitRoundStEnc splitOutEnc) fTraceSplitRoundCoreFn :=
  let mP1 := TM2Spec.fst (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc)
  let mRP := TM2Spec.comp mP1 (TM2Spec.fst nat2Enc natEnc)
  let mA := TM2Spec.comp mP1 (TM2Spec.snd nat2Enc natEnc)
  let mP2 := TM2Spec.snd (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc)
  let mRem := TM2Spec.comp mP2 (TM2Spec.fst polyListEnc polyListEnc)
  let mAcc := TM2Spec.comp mP2 (TM2Spec.snd polyListEnc polyListEnc)
  let mF := TM2Spec.comp mRem (tmListHeadD polyEnc [] rfl)
  let mRest := TM2Spec.comp mRem (tmListTail polyEnc [] rfl)
  let mStNext := TM2Spec.pair mP1 (TM2Spec.pair mRest mAcc)
  let mSplit := TM2Spec.comp (TM2Spec.pair mRP (TM2Spec.pair mA mF)) tmTraceSplitOne
  let mFull := TM2Spec.pair mStNext mSplit
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private def fTraceSplitRoundPushFn
    (p : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ))) × (Bool × (List ℕ × List ℕ))) :
    (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ))) ⊕ List (List ℕ) :=
  let st := p.1; let res := p.2
  if res.1 then .inl (st.1, (st.2.1, res.2.1 :: res.2.2 :: st.2.2))
  else .inl (st.1, (st.2.1, res.2.1 :: st.2.2))

private noncomputable def tmTraceSplitRoundPush :
    TM2Spec (pairBitEnc splitRoundStEnc splitOutEnc) (sumBitEnc splitRoundStEnc polyListEnc)
      fTraceSplitRoundPushFn :=
  let mSt := TM2Spec.fst splitRoundStEnc splitOutEnc
  let mRes := TM2Spec.snd splitRoundStEnc splitOutEnc
  let mFlag := TM2Spec.comp mRes (TM2Spec.fst boolBitEnc (pairBitEnc polyEnc polyEnc))
  let mPair := TM2Spec.comp mRes (TM2Spec.snd boolBitEnc (pairBitEnc polyEnc polyEnc))
  let mG1 := TM2Spec.comp mPair (TM2Spec.fst polyEnc polyEnc)
  let mG2 := TM2Spec.comp mPair (TM2Spec.snd polyEnc polyEnc)
  let mP1 := TM2Spec.comp mSt (TM2Spec.fst (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc))
  let mP2 := TM2Spec.comp mSt (TM2Spec.snd (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc))
  let mRest := TM2Spec.comp mP2 (TM2Spec.fst polyListEnc polyListEnc)
  let mAcc := TM2Spec.comp mP2 (TM2Spec.snd polyListEnc polyListEnc)
  let mAcc1 := TM2Spec.comp (TM2Spec.pair mG1 mAcc) (tmListCons polyEnc)
  let mAcc2 := TM2Spec.comp (TM2Spec.pair mG1 (TM2Spec.comp (TM2Spec.pair mG2 mAcc) (tmListCons polyEnc)))
    (tmListCons polyEnc)
  let mTrue := TM2Spec.comp (TM2Spec.pair mP1 (TM2Spec.pair mRest mAcc2)) (tmInl splitRoundStEnc polyListEnc)
  let mFalse := TM2Spec.comp (TM2Spec.pair mP1 (TM2Spec.pair mRest mAcc1)) (tmInl splitRoundStEnc polyListEnc)
  let mFull := TM2Spec.cond mFlag mTrue mFalse
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmTraceSplitRoundPush : IsLin tmTraceSplitRoundPush := by
  have hSt := isLin_fst splitRoundStEnc splitOutEnc
  have hRes := isLin_snd splitRoundStEnc splitOutEnc
  have hFlag := isLin_comp hRes (isLin_fst boolBitEnc (pairBitEnc polyEnc polyEnc))
  have hPair := isLin_comp hRes (isLin_snd boolBitEnc (pairBitEnc polyEnc polyEnc))
  have hG1 := isLin_comp hPair (isLin_fst polyEnc polyEnc)
  have hG2 := isLin_comp hPair (isLin_snd polyEnc polyEnc)
  have hP1 := isLin_comp hSt (isLin_fst (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc))
  have hP2 := isLin_comp hSt (isLin_snd (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc))
  have hRest := isLin_comp hP2 (isLin_fst polyListEnc polyListEnc)
  have hAcc := isLin_comp hP2 (isLin_snd polyListEnc polyListEnc)
  have hAcc1 := isLin_comp (isLin_pair hG1 hAcc) (isLin_tmListCons polyEnc)
  have hAcc2 := isLin_comp (isLin_pair hG1 (isLin_comp (isLin_pair hG2 hAcc) (isLin_tmListCons polyEnc)))
    (isLin_tmListCons polyEnc)
  unfold tmTraceSplitRoundPush
  exact hasTS_weaken _ (isLin_cond hFlag
    (isLin_comp (isLin_pair hP1 (isLin_pair hRest hAcc2)) (isLin_inl splitRoundStEnc polyListEnc))
    (isLin_comp (isLin_pair hP1 (isLin_pair hRest hAcc1)) (isLin_inl splitRoundStEnc polyListEnc)))

private lemma splitRoundStEnc_length_le (st : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ))) :
    let K := degWtSum st.2.1 + degWtSum st.2.2 + 1
    let M := maxListBits st.2.1 + maxListBits st.2.2 + (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1
    (splitRoundStEnc st).length + 1 ≤ 60 * (K * M + (natEnc st.1.1.1).length) := by
  dsimp only [splitRoundStEnc]
  set K := degWtSum st.2.1 + degWtSum st.2.2 + 1
  set M := maxListBits st.2.1 + maxListBits st.2.2 + (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1
  have h1 : 1 ≤ K * M := Nat.mul_pos (by omega) (by omega)
  have hL1 : (polyListEnc st.2.1).length ≤ 10 * (K * M) := by
    calc (polyListEnc st.2.1).length ≤ 10 * degWtSum st.2.1 * (maxListBits st.2.1 + 1) := polyListEnc_length_le _
      _ ≤ 10 * K * M := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) (by omega)
      _ = 10 * (K * M) := by ring
  have hL2 : (polyListEnc st.2.2).length ≤ 10 * (K * M) := by
    calc (polyListEnc st.2.2).length ≤ 10 * degWtSum st.2.2 * (maxListBits st.2.2 + 1) := polyListEnc_length_le _
      _ ≤ 10 * K * M := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) (by omega)
      _ = 10 * (K * M) := by ring
  have hPA : (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1 ≤ K * M :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  rw [pairBitEnc_length (pairBitEnc nat2Enc natEnc), pairBitEnc_length nat2Enc, nat2Enc_len,
    pairBitEnc_length polyListEnc]
  omega

private lemma hasTS_tmTraceSplitRoundCore :
    HasTS
      (fun st : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) =>
        let K := degWtSum st.2.1 + degWtSum st.2.2 + 1
        let M := maxListBits st.2.1 + maxListBits st.2.2 + (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1
        (st.1.1.1 + K) * ((st.1.1.1 + 1) * (M ^ 2 + (natEnc st.1.1.1).length + 1) + K ^ 2 * M ^ 2 + K ^ 3 * M))
      (fun st : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) =>
        let K := degWtSum st.2.1 + degWtSum st.2.2 + 1
        let M := maxListBits st.2.1 + maxListBits st.2.2 + (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1
        K * M + (natEnc st.1.1.1).length)
      tmTraceSplitRoundCore := by
  let K : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun st => degWtSum st.2.1 + degWtSum st.2.2 + 1
  let M : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun st => maxListBits st.2.1 + maxListBits st.2.2 + (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1
  let T : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun st => (st.1.1.1 + K st) *
      ((st.1.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1.1).length + 1) + K st ^ 2 * M st ^ 2 + K st ^ 3 * M st)
  let L : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun st => K st * M st + (natEnc st.1.1.1).length
  have hV : ValidTL splitRoundStEnc (fun st => 60 * T st) (fun st => 60 * L st) := fun st => by
    refine ⟨splitRoundStEnc_length_le st, ?_⟩
    dsimp only [T, L]
    have hK1 : 1 ≤ st.1.1.1 + K st := by dsimp only [K]; omega
    have h1 : K st * M st ≤ K st ^ 2 * M st ^ 2 :=
      Nat.mul_le_mul (by dsimp only [K]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc st.1.1.1).length ≤ (st.1.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (st.1.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1.1).length + 1) + K st ^ 2 * M st ^ 2 + K st ^ 3 * M st ≤ T st :=
      Nat.le_mul_of_pos_left _ hK1
    dsimp only [T] at h3; clear * - h1 h2 h3; omega
  have hP1 := isLin_fst (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc)
  have hRP := isLin_comp hP1 (isLin_fst nat2Enc natEnc)
  have hA := isLin_comp hP1 (isLin_snd nat2Enc natEnc)
  have hP2 := isLin_snd (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc)
  have hRem := isLin_comp hP2 (isLin_fst polyListEnc polyListEnc)
  have hAcc := isLin_comp hP2 (isLin_snd polyListEnc polyListEnc)
  have hF := isLin_comp hRem (isLin_tmListHeadD polyEnc [] rfl)
  have hRest := isLin_comp hRem (isLin_tmListTail polyEnc [] rfl)
  have hStNext := hasTS_of_isLin hV (isLin_pair hP1 (isLin_pair hRest hAcc))
  have hSplit := hasTS_comp_gen hV 40
    (fun st => by
      dsimp only [T, K, M]
      have hfL : (st.2.1.headD []).length ≤ 2 * degWtSum st.2.1 := headD_length_le_two_mul_degWtSum st.2.1
      have hfM : maxBits (st.2.1.headD []) ≤ maxListBits st.2.1 := headD_maxBits_le_maxListBits st.2.1
      set Df := (st.2.1.headD []).length + 1
      set Mf := maxBits (st.2.1.headD []) + (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1
      have hDle : Df ≤ 2 * K st := by dsimp only [Df, K]; omega
      have hMle : Mf ≤ M st := by dsimp only [Mf, M]; omega
      have h1 : (st.1.1.1 + 1) * (Mf ^ 2 + (natEnc st.1.1.1).length + 1) ≤
          (st.1.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1.1).length + 1) :=
        Nat.mul_le_mul_left _ (by have := Nat.pow_le_pow_left hMle 2; omega)
      have h2 : Df ^ 2 * Mf ^ 2 ≤ 4 * (K st ^ 2 * M st ^ 2) := by
        calc Df ^ 2 * Mf ^ 2 ≤ (2 * K st) ^ 2 * M st ^ 2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hDle 2) (Nat.pow_le_pow_left hMle 2)
          _ = 4 * (K st ^ 2 * M st ^ 2) := by ring
      have h3 : Df ^ 3 * Mf ≤ 8 * (K st ^ 3 * M st) := by
        calc Df ^ 3 * Mf ≤ (2 * K st) ^ 3 * M st :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hDle 3) hMle
          _ = 8 * (K st ^ 3 * M st) := by ring
      set Core := (st.1.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1.1).length + 1) + K st ^ 2 * M st ^ 2 + K st ^ 3 * M st
      have hAll : (st.1.1.1 + Df) *
          ((st.1.1.1 + 1) * (Mf ^ 2 + (natEnc st.1.1.1).length + 1) + Df ^ 2 * Mf ^ 2 + Df ^ 3 * Mf) ≤
          16 * ((st.1.1.1 + K st) * Core) := by
        calc _ ≤ (2 * (st.1.1.1 + K st)) * (8 * Core) :=
              Nat.mul_le_mul (by omega) (by dsimp only [Core]; clear * - h1 h2 h3; omega)
          _ = 16 * ((st.1.1.1 + K st) * Core) := by ring
      dsimp only [Core, Df, Mf, K, M] at hAll ⊢; clear * - hAll; omega)
    (fun st => by
      dsimp only [L, K, M]
      have hfL : (st.2.1.headD []).length ≤ 2 * degWtSum st.2.1 := headD_length_le_two_mul_degWtSum st.2.1
      have hfM : maxBits (st.2.1.headD []) ≤ maxListBits st.2.1 := headD_maxBits_le_maxListBits st.2.1
      have hm : ((st.2.1.headD []).length + 1) *
          (maxBits (st.2.1.headD []) + (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1) ≤
          2 * (K st * M st) := by
        calc _ ≤ (2 * K st) * M st := Nat.mul_le_mul (by dsimp only [K]; omega) (by dsimp only [M]; omega)
          _ = 2 * (K st * M st) := by ring
      dsimp only [K, M] at hm ⊢; clear * - hm; omega)
    (hasTS_of_isLin hV (isLin_pair hRP (isLin_pair hA hF))) hasTS_tmTraceSplitOne
  unfold tmTraceSplitRoundCore
  exact hasTS_mono 60 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_pair hV hStNext hSplit))

private def fTraceSplitRoundStepFn (st : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ))) :
    (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ))) ⊕ List (List ℕ) :=
  if st.2.1.isEmpty then .inr st.2.2
  else fTraceSplitRoundPushFn (fTraceSplitRoundCoreFn st)

private noncomputable def tmTraceSplitRoundStep :
    TM2Spec splitRoundStEnc (sumBitEnc splitRoundStEnc polyListEnc) fTraceSplitRoundStepFn :=
  let mP2 := TM2Spec.snd (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc)
  let mRem := TM2Spec.comp mP2 (TM2Spec.fst polyListEnc polyListEnc)
  let mAcc := TM2Spec.comp mP2 (TM2Spec.snd polyListEnc polyListEnc)
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mRem (tmListIsNil polyEnc))
      (TM2Spec.comp mAcc (tmInr splitRoundStEnc polyListEnc))
      (TM2Spec.comp tmTraceSplitRoundCore tmTraceSplitRoundPush)
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmTraceSplitRoundStep :
    HasTS
      (fun st : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) =>
        let K := degWtSum st.2.1 + degWtSum st.2.2 + 1
        let M := maxListBits st.2.1 + maxListBits st.2.2 + (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1
        (st.1.1.1 + K) * ((st.1.1.1 + 1) * (M ^ 2 + (natEnc st.1.1.1).length + 1) + K ^ 2 * M ^ 2 + K ^ 3 * M))
      (fun st : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) =>
        let K := degWtSum st.2.1 + degWtSum st.2.2 + 1
        let M := maxListBits st.2.1 + maxListBits st.2.2 + (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1
        K * M + (natEnc st.1.1.1).length)
      tmTraceSplitRoundStep := by
  let K : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun st => degWtSum st.2.1 + degWtSum st.2.2 + 1
  let M : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun st => maxListBits st.2.1 + maxListBits st.2.2 + (natEnc st.1.1.2).length + (natEnc st.1.2).length + 1
  let T : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun st => (st.1.1.1 + K st) *
      ((st.1.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1.1).length + 1) + K st ^ 2 * M st ^ 2 + K st ^ 3 * M st)
  let L : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun st => K st * M st + (natEnc st.1.1.1).length
  have hV : ValidTL splitRoundStEnc (fun st => 60 * T st) (fun st => 60 * L st) := fun st => by
    refine ⟨splitRoundStEnc_length_le st, ?_⟩
    dsimp only [T, L]
    have hK1 : 1 ≤ st.1.1.1 + K st := by dsimp only [K]; omega
    have h1 : K st * M st ≤ K st ^ 2 * M st ^ 2 :=
      Nat.mul_le_mul (by dsimp only [K]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc st.1.1.1).length ≤ (st.1.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (st.1.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1.1).length + 1) + K st ^ 2 * M st ^ 2 + K st ^ 3 * M st ≤ T st :=
      Nat.le_mul_of_pos_left _ hK1
    dsimp only [T] at h3; clear * - h1 h2 h3; omega
  have hP2 := isLin_snd (pairBitEnc nat2Enc natEnc) (pairBitEnc polyListEnc polyListEnc)
  have hRem := isLin_comp hP2 (isLin_fst polyListEnc polyListEnc)
  have hAcc := isLin_comp hP2 (isLin_snd polyListEnc polyListEnc)
  have hCore : HasTS (fun st => 60 * T st) (fun st => 60 * L st) tmTraceSplitRoundCore :=
    hasTS_mono 1 (fun _ => by dsimp only [T, K, M]; omega) (fun _ => by dsimp only [L, K, M]; omega)
      hasTS_tmTraceSplitRoundCore
  unfold tmTraceSplitRoundStep
  exact hasTS_mono 60 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hRem (isLin_tmListIsNil polyEnc)))
        (hasTS_of_isLin hV (isLin_comp hAcc (isLin_inr splitRoundStEnc polyListEnc)))
        (hasTS_comp_lin hV hCore isLin_tmTraceSplitRoundPush)))

private noncomputable def tmTraceSplitRoundLoop :
    TM2Spec splitRoundStEnc polyListEnc
      (fun st => fTraceSplitRoundLoop st.1.1.1 st.1.1.2 st.1.2 st.2.1 st.2.2) :=
  let K : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun x => degWtSum x.2.1 + degWtSum x.2.2 + 1
  let M : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun x => maxListBits x.2.1 + maxListBits x.2.2 + (natEnc x.1.1.2).length + (natEnc x.1.2).length + 1
  let Tmax : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun x => 180 * ((x.1.1.1 + K x) *
      ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + K x ^ 2 * M x ^ 2 + K x ^ 3 * M x))
  let W : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun x => 180 * (K x * M x + (natEnc x.1.1.1).length)
  tmLoopTS
    (fun st => fTraceSplitRoundLoop st.1.1.1 st.1.1.2 st.1.2 st.2.1 st.2.2)
    tmTraceSplitRoundStep hasTS_tmTraceSplitRoundStep
    (fun x₀ y =>
      y.1 = x₀.1 ∧
      degWtSum y.2.1 + degWtSum y.2.2 ≤ degWtSum x₀.2.1 + degWtSum x₀.2.2 ∧
      maxListBits y.2.1 ≤ max (maxListBits x₀.2.1) (max (maxListBits x₀.2.2) (natEnc x₀.1.1.2).length) ∧
      maxListBits y.2.2 ≤ max (maxListBits x₀.2.1) (max (maxListBits x₀.2.2) (natEnc x₀.1.1.2).length))
    (fun y => y.2.1.length) K Tmax W
    (fun _ => ⟨rfl, le_rfl, le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _)⟩)
    (fun x₀ => by dsimp only [K]; have := length_le_degWtSum x₀.2.1; omega)
    (fun x₀ y ⟨h1eq, hWle, hM1, hM2⟩ => by
      have hR2 : y.1.1.1 = x₀.1.1.1 := by rw [h1eq]
      have hP : y.1.1.2 = x₀.1.1.2 := by rw [h1eq]
      have hA : y.1.2 = x₀.1.2 := by rw [h1eq]
      have hKy : K y ≤ K x₀ := by dsimp only [K]; omega
      have hMy : M y ≤ 3 * M x₀ := by dsimp only [M]; rw [hP, hA]; omega
      have hTm : (y.1.1.1 + K y) *
          ((y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) + K y ^ 2 * M y ^ 2 + K y ^ 3 * M y) ≤
          Tmax x₀ := by
        dsimp only [Tmax]; rw [hR2]
        have h1 : (x₀.1.1.1 + 1) * (M y ^ 2 + (natEnc x₀.1.1.1).length + 1) ≤
            9 * ((x₀.1.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1.1).length + 1)) := by
          have hsq : M y ^ 2 ≤ 9 * M x₀ ^ 2 := by
            calc M y ^ 2 ≤ (3 * M x₀) ^ 2 := Nat.pow_le_pow_left hMy 2
              _ = 9 * M x₀ ^ 2 := by ring
          calc _ ≤ (x₀.1.1.1 + 1) * (9 * (M x₀ ^ 2 + (natEnc x₀.1.1.1).length + 1)) :=
                Nat.mul_le_mul_left _ (by clear * - hsq; omega)
            _ = 9 * ((x₀.1.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1.1).length + 1)) := by ring
        have h2 : K y ^ 2 * M y ^ 2 ≤ 9 * (K x₀ ^ 2 * M x₀ ^ 2) := by
          calc _ ≤ K x₀ ^ 2 * (3 * M x₀) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hKy 2) (Nat.pow_le_pow_left hMy 2)
            _ = 9 * (K x₀ ^ 2 * M x₀ ^ 2) := by ring
        have h3 : K y ^ 3 * M y ≤ 3 * (K x₀ ^ 3 * M x₀) := by
          calc _ ≤ K x₀ ^ 3 * (3 * M x₀) := Nat.mul_le_mul (Nat.pow_le_pow_left hKy 3) hMy
            _ = 3 * (K x₀ ^ 3 * M x₀) := by ring
        set Core := (x₀.1.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1.1).length + 1) + K x₀ ^ 2 * M x₀ ^ 2 + K x₀ ^ 3 * M x₀
        have hAll : (x₀.1.1.1 + K y) *
            ((x₀.1.1.1 + 1) * (M y ^ 2 + (natEnc x₀.1.1.1).length + 1) + K y ^ 2 * M y ^ 2 + K y ^ 3 * M y) ≤
            9 * ((x₀.1.1.1 + K x₀) * Core) := by
          calc _ ≤ (x₀.1.1.1 + K x₀) * (9 * Core) :=
                Nat.mul_le_mul (by omega) (by dsimp only [Core]; clear * - h1 h2 h3; omega)
            _ = 9 * ((x₀.1.1.1 + K x₀) * Core) := by ring
        dsimp only [Core] at hAll ⊢; clear * - hAll; omega
      have hKMy : K y * M y ≤ 3 * (K x₀ * M x₀) := by
        calc K y * M y ≤ K x₀ * (3 * M x₀) := Nat.mul_le_mul hKy hMy
          _ = 3 * (K x₀ * M x₀) := by ring
      have hLm : K y * M y + (natEnc y.1.1.1).length ≤ W x₀ := by
        dsimp only [W]; rw [hR2]; clear * - hKMy; omega
      have hWy : (splitRoundStEnc y).length ≤ W x₀ := by
        have h := splitRoundStEnc_length_le y
        dsimp only [W, K, M] at h hKMy ⊢; rw [hR2] at h; clear * - h hKMy; omega
      have hWT : W x₀ ≤ Tmax x₀ := by
        dsimp only [W, Tmax]
        have hK1 : 1 ≤ x₀.1.1.1 + K x₀ := by dsimp only [K]; omega
        have h1 : K x₀ * M x₀ ≤ K x₀ ^ 2 * M x₀ ^ 2 :=
          Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
        have h2 : (natEnc x₀.1.1.1).length ≤ (x₀.1.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1.1).length + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
        have h3 : (x₀.1.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1.1).length + 1) +
            K x₀ ^ 2 * M x₀ ^ 2 + K x₀ ^ 3 * M x₀ ≤
            (x₀.1.1.1 + K x₀) * ((x₀.1.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1.1).length + 1) +
              K x₀ ^ 2 * M x₀ ^ 2 + K x₀ ^ 3 * M x₀) := Nat.le_mul_of_pos_left _ hK1
        clear * - h1 h2 h3; omega
      refine ⟨hTm, hLm, hWy, hWT, ?_⟩
      clear hTm hLm hWy hWT hKy hMy hKMy hR2 hA
      rcases y with ⟨p1, ⟨rem, acc⟩⟩
      dsimp only at h1eq hWle hM1 hM2 hP ⊢
      cases rem with
      | nil =>
        simp only [fTraceSplitRoundStepFn, List.isEmpty_nil, ↓reduceIte, fTraceSplitRoundLoop]
      | cons f rest =>
        simp only [fTraceSplitRoundStepFn, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          fTraceSplitRoundPushFn, fTraceSplitRoundCoreFn, List.headD_cons, List.tail_cons]
        have hbd := fTraceSplitOne_bounds p1.2 f p1.1.1 p1.1.2
        have hcases : (∃ g, fTraceSplitOne p1.2 f p1.1.1 p1.1.2 = .inl g) ∨
            (∃ p, fTraceSplitOne p1.2 f p1.1.1 p1.1.2 = .inr p) := by
          cases fTraceSplitOne p1.2 f p1.1.1 p1.1.2 <;> simp
        rcases hcases with ⟨g, hsp⟩ | ⟨⟨g₁, g₂⟩, hsp⟩
        · rw [hsp] at hbd
          simp only [hsp, splitToTagged, Bool.false_eq_true, ↓reduceIte]
          simp only [degWtSum_cons, maxListBits] at hWle hM1
          rw [hbd]
          refine ⟨⟨h1eq, by simp only [degWtSum_cons]; clear * - hWle; omega, by clear * - hM1; omega,
            by simp only [maxListBits]; clear * - hM1 hM2; omega⟩, ?_, by simp⟩
          conv_rhs => unfold fTraceSplitRoundLoop; rw [hsp, hbd]
        · rw [hsp] at hbd
          rcases hbd with ⟨_, _, hg1_ge, hg2_ge, hg1_lt, _, hsum, hg1M, hg2M⟩
          simp only [hsp, splitToTagged, ↓reduceIte]
          simp only [degWtSum_cons, maxListBits] at hWle hM1
          have hw_sp : degWt g₁ + degWt g₂ ≤ degWt f := by
            unfold degWt; clear * - hg1_ge hg2_ge hg1_lt hsum; omega
          refine ⟨⟨h1eq, by simp only [degWtSum_cons]; clear * - hWle hw_sp; omega,
            by clear * - hM1; omega,
            by simp only [maxListBits]; rw [hP] at hg1M hg2M; clear * - hM2 hg1M hg2M; omega⟩, ?_, by simp⟩
          conv_rhs => unfold fTraceSplitRoundLoop; rw [hsp])

private lemma hasTS_tmTraceSplitRoundLoop :
    HasTS
      (fun x : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) =>
        let K := degWtSum x.2.1 + degWtSum x.2.2 + 1
        let M := maxListBits x.2.1 + maxListBits x.2.2 + (natEnc x.1.1.2).length + (natEnc x.1.2).length + 1
        K * (x.1.1.1 + K) * ((x.1.1.1 + 1) * (M ^ 2 + (natEnc x.1.1.1).length + 1) + K ^ 2 * M ^ 2 + K ^ 3 * M))
      (fun x : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) =>
        let K := degWtSum x.2.1 + degWtSum x.2.2 + 1
        let M := maxListBits x.2.1 + maxListBits x.2.2 + (natEnc x.1.1.2).length + (natEnc x.1.2).length + 1
        K * M + (natEnc x.1.1.1).length)
      tmTraceSplitRoundLoop := by
  let K : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun x => degWtSum x.2.1 + degWtSum x.2.2 + 1
  let M : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) → ℕ :=
    fun x => maxListBits x.2.1 + maxListBits x.2.2 + (natEnc x.1.1.2).length + (natEnc x.1.2).length + 1
  unfold tmTraceSplitRoundLoop
  refine hasTS_mono 600 (fun x => ?_) (fun x => ?_)
    (tmLoopTS_hasTS _ tmTraceSplitRoundStep hasTS_tmTraceSplitRoundStep _ _ _ _ _ _ _ _
      ⟨10, fun x => by
        have hbd := fTraceSplitRoundLoop_bounds x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2
        set out := fTraceSplitRoundLoop x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2
        have hE : (polyListEnc out).length ≤ 10 * (K x * M x) := by
          calc (polyListEnc out).length ≤ 10 * degWtSum out * (maxListBits out + 1) := polyListEnc_length_le out
            _ ≤ 10 * K x * M x := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by dsimp only [K]; omega))
                  (by dsimp only [M]; omega)
            _ = 10 * (K x * M x) := by ring
        dsimp only [K, M] at hE ⊢; clear * - hE; omega⟩)
  · have hEnc := splitRoundStEnc_length_le x
    set Core := (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + K x ^ 2 * M x ^ 2 + K x ^ 3 * M x
    have hCore1 : 1 ≤ Core := by
      have hpos : 1 ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
        Nat.mul_pos (by omega) (by omega)
      dsimp only [Core]; clear * - hpos; omega
    have hTpos : 1 ≤ (x.1.1.1 + K x) * Core := Nat.mul_pos (by dsimp only [K]; omega) hCore1
    have hKpos : 1 ≤ K x := by dsimp only [K]; omega
    have h1 : K x * M x ≤ K x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
    have h2 : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have hLle : K x * M x + (natEnc x.1.1.1).length ≤ K x * (x.1.1.1 + K x) * Core := by
      have hA : K x * M x + (natEnc x.1.1.1).length ≤ Core := by dsimp only [Core]; clear * - h1 h2; omega
      calc _ ≤ 1 * Core := by omega
        _ ≤ (K x * (x.1.1.1 + K x)) * Core := Nat.mul_le_mul_right Core (Nat.mul_pos hKpos (by dsimp only [K]; omega))
        _ = K x * (x.1.1.1 + K x) * Core := by ring
    have hMul : K x * (180 * ((x.1.1.1 + K x) * Core) + 1) ≤ 181 * (K x * (x.1.1.1 + K x) * Core) := by
      calc K x * (180 * ((x.1.1.1 + K x) * Core) + 1)
          ≤ K x * (181 * ((x.1.1.1 + K x) * Core)) := Nat.mul_le_mul_left _ (by clear * - hTpos; omega)
        _ = 181 * (K x * (x.1.1.1 + K x) * Core) := by ring
    dsimp only [Core, K, M] at hEnc hLle hMul ⊢
    clear * - hEnc hLle hMul; omega
  · have hEnc := splitRoundStEnc_length_le x
    dsimp only [K, M] at hEnc ⊢; clear * - hEnc; omega

private abbrev splitRoundInEnc : ((ℕ × ℕ) × ℕ) × List (List ℕ) → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc) polyListEnc

private noncomputable def tmTraceSplitRound :
    TM2Spec splitRoundInEnc polyListEnc (fun x => fTraceSplitRound x.1.2 x.2 x.1.1.1 x.1.1.2) :=
  let mP1 := TM2Spec.fst (pairBitEnc nat2Enc natEnc) polyListEnc
  let mFs := TM2Spec.snd (pairBitEnc nat2Enc natEnc) polyListEnc
  let mFull := TM2Spec.comp
    (TM2Spec.pair mP1 (TM2Spec.pair mFs (tmListNil splitRoundInEnc polyEnc)))
    tmTraceSplitRoundLoop
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmTraceSplitRound :
    HasTS
      (fun x : ((ℕ × ℕ) × ℕ) × List (List ℕ) =>
        let K := degWtSum x.2 + 1
        let M := maxListBits x.2 + (natEnc x.1.1.2).length + (natEnc x.1.2).length + 1
        K * (x.1.1.1 + K) * ((x.1.1.1 + 1) * (M ^ 2 + (natEnc x.1.1.1).length + 1) + K ^ 2 * M ^ 2 + K ^ 3 * M))
      (fun x : ((ℕ × ℕ) × ℕ) × List (List ℕ) =>
        let K := degWtSum x.2 + 1
        let M := maxListBits x.2 + (natEnc x.1.1.2).length + (natEnc x.1.2).length + 1
        K * M + (natEnc x.1.1.1).length)
      tmTraceSplitRound := by
  let K : ((ℕ × ℕ) × ℕ) × List (List ℕ) → ℕ := fun x => degWtSum x.2 + 1
  let M : ((ℕ × ℕ) × ℕ) × List (List ℕ) → ℕ :=
    fun x => maxListBits x.2 + (natEnc x.1.1.2).length + (natEnc x.1.2).length + 1
  let T : ((ℕ × ℕ) × ℕ) × List (List ℕ) → ℕ := fun x =>
    K x * (x.1.1.1 + K x) * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + K x ^ 2 * M x ^ 2 + K x ^ 3 * M x)
  let L : ((ℕ × ℕ) × ℕ) × List (List ℕ) → ℕ := fun x => K x * M x + (natEnc x.1.1.1).length
  have hEnc : ∀ x, (splitRoundInEnc x).length + 1 ≤ 30 * L x := fun x => by
    dsimp only [splitRoundInEnc, L, K, M]
    have h1 : 1 ≤ K x * M x := Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [M]; omega)
    have hL : (polyListEnc x.2).length ≤ 10 * (K x * M x) := by
      calc (polyListEnc x.2).length ≤ 10 * degWtSum x.2 * (maxListBits x.2 + 1) := polyListEnc_length_le x.2
        _ ≤ 10 * K x * M x := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by dsimp only [K]; omega))
              (by dsimp only [M]; omega)
        _ = 10 * (K x * M x) := by ring
    have hPA : (natEnc x.1.1.2).length + (natEnc x.1.2).length + 1 ≤ K x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [K]; omega))
    rw [pairBitEnc_length (pairBitEnc nat2Enc natEnc), pairBitEnc_length nat2Enc, nat2Enc_len]
    dsimp only [K, M] at h1 hL hPA ⊢; clear * - h1 hL hPA; omega
  have hV : ValidTL splitRoundInEnc (fun x => 30 * T x) (fun x => 30 * L x) := fun x => by
    refine ⟨hEnc x, ?_⟩
    dsimp only [T, L]
    have h1 : K x * M x ≤ K x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [K]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + K x ^ 2 * M x ^ 2 + K x ^ 3 * M x ≤ T x := by
      dsimp only [T]
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [K]; omega)))
    dsimp only [T] at h3; clear * - h1 h2 h3; omega
  have hPrep := hasTS_of_isLin hV
    (isLin_pair (isLin_fst (pairBitEnc nat2Enc natEnc) polyListEnc)
      (isLin_pair (isLin_snd (pairBitEnc nat2Enc natEnc) polyListEnc)
        (isLin_tmListNil splitRoundInEnc polyEnc)))
  unfold tmTraceSplitRound
  exact hasTS_mono 30 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_comp_gen hV 1
        (fun x => by dsimp only [T, K, M, degWtSum_nil, maxListBits]; simp only [add_zero]; omega)
        (fun x => by dsimp only [L, K, M, degWtSum_nil, maxListBits]; simp only [add_zero]; omega)
        hPrep hasTS_tmTraceSplitRoundLoop))

private abbrev splitLoopStEnc : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc nat2Enc polyListEnc)

private def fTraceSplitLoopStepFn (st : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ))) :
    ((ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ))) ⊕ List (List ℕ) :=
  if st.2.1.1 = 0 then .inr st.2.2
  else .inl (st.1, ((st.2.1.1 - 1, 2 * st.2.1.2), fTraceSplitRound st.2.1.2 st.2.2 st.1.1 st.1.2))

private noncomputable def tmTraceSplitLoopStep :
    TM2Spec splitLoopStEnc (sumBitEnc splitLoopStEnc polyListEnc) fTraceSplitLoopStepFn :=
  let mRP := TM2Spec.fst nat2Enc (pairBitEnc nat2Enc polyListEnc)
  let mP2 := TM2Spec.snd nat2Enc (pairBitEnc nat2Enc polyListEnc)
  let mRA := TM2Spec.comp mP2 (TM2Spec.fst nat2Enc polyListEnc)
  let mRem := TM2Spec.comp mRA (TM2Spec.fst natEnc natEnc)
  let mA := TM2Spec.comp mRA (TM2Spec.snd natEnc natEnc)
  let mFs := TM2Spec.comp mP2 (TM2Spec.snd nat2Enc polyListEnc)
  let mNextFs := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mRP mA) mFs) tmTraceSplitRound
  let mNextSt := TM2Spec.pair mRP
    (TM2Spec.pair (TM2Spec.pair (TM2Spec.comp mRem tmSub1) (TM2Spec.comp mA tmNatShiftL1)) mNextFs)
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mRem tmIsZero)
      (TM2Spec.comp mFs (tmInr splitLoopStEnc polyListEnc))
      (TM2Spec.comp mNextSt (tmInl splitLoopStEnc polyListEnc))
  mFull.weaken (fun x => by
      dsimp only [mFull, mNextSt, mNextFs, mFs, mA, mRem, mRA, mP2, mRP, fTraceSplitLoopStepFn,
        TM2Spec.cond, TM2Spec.comp, TM2Spec.pair, TM2Spec.fst, TM2Spec.snd]
      by_cases h0 : x.2.1.1 = 0 <;> simp [h0])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma splitLoopStEnc_length_le (st : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ))) :
    let K := degWtSum st.2.2 + 1
    let M := maxListBits st.2.2 + (natEnc st.1.2).length + (natEnc st.2.1.2).length + 1
    (splitLoopStEnc st).length + 1 ≤ 30 * (K * M + (natEnc st.1.1).length + (natEnc st.2.1.1).length) := by
  dsimp only [splitLoopStEnc]
  set K := degWtSum st.2.2 + 1
  set M := maxListBits st.2.2 + (natEnc st.1.2).length + (natEnc st.2.1.2).length + 1
  have h1 : 1 ≤ K * M := Nat.mul_pos (by omega) (by omega)
  have hL : (polyListEnc st.2.2).length ≤ 10 * (K * M) := by
    calc (polyListEnc st.2.2).length ≤ 10 * degWtSum st.2.2 * (maxListBits st.2.2 + 1) := polyListEnc_length_le _
      _ ≤ 10 * K * M := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) (by omega)
      _ = 10 * (K * M) := by ring
  have hPA : (natEnc st.1.2).length + (natEnc st.2.1.2).length + 1 ≤ K * M :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  rw [pairBitEnc_length nat2Enc, nat2Enc_len, pairBitEnc_length nat2Enc, nat2Enc_len]
  omega

private lemma hasTS_tmTraceSplitLoopStep :
    HasTS
      (fun st : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) =>
        let K := degWtSum st.2.2 + 1
        let M := maxListBits st.2.2 + (natEnc st.1.2).length + (natEnc st.2.1.2).length + 1
        K * (st.1.1 + K) * ((st.1.1 + 1) * (M ^ 2 + (natEnc st.1.1).length + 1) + K ^ 2 * M ^ 2 + K ^ 3 * M) +
          (natEnc st.2.1.1).length)
      (fun st : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) =>
        let K := degWtSum st.2.2 + 1
        let M := maxListBits st.2.2 + (natEnc st.1.2).length + (natEnc st.2.1.2).length + 1
        K * M + (natEnc st.1.1).length + (natEnc st.2.1.1).length)
      tmTraceSplitLoopStep := by
  let K : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → ℕ := fun st => degWtSum st.2.2 + 1
  let M : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → ℕ :=
    fun st => maxListBits st.2.2 + (natEnc st.1.2).length + (natEnc st.2.1.2).length + 1
  let T : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → ℕ := fun st =>
    K st * (st.1.1 + K st) * ((st.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1).length + 1) + K st ^ 2 * M st ^ 2 + K st ^ 3 * M st) +
      (natEnc st.2.1.1).length
  let L : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → ℕ :=
    fun st => K st * M st + (natEnc st.1.1).length + (natEnc st.2.1.1).length
  have hV : ValidTL splitLoopStEnc (fun st => 30 * T st) (fun st => 30 * L st) := fun st => by
    refine ⟨splitLoopStEnc_length_le st, ?_⟩
    dsimp only [T, L]
    have h1 : K st * M st ≤ K st ^ 2 * M st ^ 2 :=
      Nat.mul_le_mul (by dsimp only [K]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc st.1.1).length ≤ (st.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (st.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1).length + 1) + K st ^ 2 * M st ^ 2 + K st ^ 3 * M st ≤
        K st * (st.1.1 + K st) *
          ((st.1.1 + 1) * (M st ^ 2 + (natEnc st.1.1).length + 1) + K st ^ 2 * M st ^ 2 + K st ^ 3 * M st) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [K]; omega))
    clear * - h1 h2 h3; omega
  have hRP := isLin_fst nat2Enc (pairBitEnc nat2Enc polyListEnc)
  have hP2 := isLin_snd nat2Enc (pairBitEnc nat2Enc polyListEnc)
  have hRA := isLin_comp hP2 (isLin_fst nat2Enc polyListEnc)
  have hRem := isLin_comp hRA (isLin_fst natEnc natEnc)
  have hA := isLin_comp hRA (isLin_snd natEnc natEnc)
  have hFs := isLin_comp hP2 (isLin_snd nat2Enc polyListEnc)
  have hNextFs := hasTS_comp_gen hV 1
    (fun st => by dsimp only [T, K, M]; omega)
    (fun st => by dsimp only [L, K, M]; omega)
    (hasTS_of_isLin hV (isLin_pair (isLin_pair hRP hA) hFs))
    hasTS_tmTraceSplitRound
  have hNextSt := hasTS_pair hV (hasTS_of_isLin hV hRP)
    (hasTS_pair hV (hasTS_of_isLin hV (isLin_pair (isLin_comp hRem isLin_tmSub1) (isLin_comp hA isLin_tmNatShiftL1)))
      hNextFs)
  unfold tmTraceSplitLoopStep
  exact hasTS_mono 30 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hRem isLin_tmIsZero))
        (hasTS_of_isLin hV (isLin_comp hFs (isLin_inr splitLoopStEnc polyListEnc)))
        (hasTS_comp_lin hV hNextSt (isLin_inl splitLoopStEnc polyListEnc))))

private noncomputable def tmTraceSplitLoop :
    TM2Spec splitLoopStEnc polyListEnc
      (fun st => fTraceSplitLoop st.1.1 st.1.2 st.2.1.1 st.2.1.2 st.2.2) :=
  let K : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → ℕ := fun x => degWtSum x.2.2 + 1
  let M : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → ℕ :=
    fun x => maxListBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1.2).length + x.2.1.1 + 1
  let Tmax : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → ℕ := fun x =>
    180 * (K x * (x.1.1 + K x) *
      ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + K x ^ 2 * M x ^ 2 + K x ^ 3 * M x) +
      (natEnc x.2.1.1).length)
  let W : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → ℕ :=
    fun x => 60 * (K x * M x + (natEnc x.1.1).length + (natEnc x.2.1.1).length)
  tmLoopTS
    (fun st => fTraceSplitLoop st.1.1 st.1.2 st.2.1.1 st.2.1.2 st.2.2)
    tmTraceSplitLoopStep hasTS_tmTraceSplitLoopStep
    (fun x₀ y =>
      y.1 = x₀.1 ∧
      y.2.1.1 ≤ x₀.2.1.1 ∧
      y.2.1.1 + (natEnc y.2.1.2).length ≤ x₀.2.1.1 + (natEnc x₀.2.1.2).length ∧
      degWtSum y.2.2 ≤ degWtSum x₀.2.2 ∧
      maxListBits y.2.2 ≤ max (maxListBits x₀.2.2) (natEnc x₀.1.2).length)
    (fun y => y.2.1.1) (fun x => x.2.1.1 + 1) Tmax W
    (fun _ => ⟨rfl, le_rfl, le_rfl, le_rfl, le_max_left _ _⟩)
    (fun _ => le_rfl)
    (fun x₀ y ⟨h1eq, hrem_le, ha_le, hW_le, hM_le⟩ => by
      have hR2 : y.1.1 = x₀.1.1 := by rw [h1eq]
      have hP : y.1.2 = x₀.1.2 := by rw [h1eq]
      have hKy : K y ≤ K x₀ := by dsimp only [K]; omega
      have hMy : maxListBits y.2.2 + (natEnc y.1.2).length + (natEnc y.2.1.2).length + 1 ≤ 2 * M x₀ := by
        dsimp only [M]; rw [hP]; omega
      have hRemEnc : (natEnc y.2.1.1).length ≤ (natEnc x₀.2.1.1).length := natEnc_length_mono hrem_le
      set My := maxListBits y.2.2 + (natEnc y.1.2).length + (natEnc y.2.1.2).length + 1
      have hTm : K y * (y.1.1 + K y) *
          ((y.1.1 + 1) * (My ^ 2 + (natEnc y.1.1).length + 1) + K y ^ 2 * My ^ 2 + K y ^ 3 * My) +
          (natEnc y.2.1.1).length ≤ Tmax x₀ := by
        dsimp only [Tmax]; rw [hR2]
        have h1 : (x₀.1.1 + 1) * (My ^ 2 + (natEnc x₀.1.1).length + 1) ≤
            4 * ((x₀.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1).length + 1)) := by
          have hsq : My ^ 2 ≤ 4 * M x₀ ^ 2 := by
            calc My ^ 2 ≤ (2 * M x₀) ^ 2 := Nat.pow_le_pow_left hMy 2
              _ = 4 * M x₀ ^ 2 := by ring
          calc _ ≤ (x₀.1.1 + 1) * (4 * (M x₀ ^ 2 + (natEnc x₀.1.1).length + 1)) :=
                Nat.mul_le_mul_left _ (by clear * - hsq; omega)
            _ = 4 * ((x₀.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1).length + 1)) := by ring
        have h2 : K y ^ 2 * My ^ 2 ≤ 4 * (K x₀ ^ 2 * M x₀ ^ 2) := by
          calc _ ≤ K x₀ ^ 2 * (2 * M x₀) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hKy 2) (Nat.pow_le_pow_left hMy 2)
            _ = 4 * (K x₀ ^ 2 * M x₀ ^ 2) := by ring
        have h3 : K y ^ 3 * My ≤ 2 * (K x₀ ^ 3 * M x₀) := by
          calc _ ≤ K x₀ ^ 3 * (2 * M x₀) := Nat.mul_le_mul (Nat.pow_le_pow_left hKy 3) hMy
            _ = 2 * (K x₀ ^ 3 * M x₀) := by ring
        set Core := (x₀.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1).length + 1) + K x₀ ^ 2 * M x₀ ^ 2 + K x₀ ^ 3 * M x₀
        have hAll : K y * (x₀.1.1 + K y) *
            ((x₀.1.1 + 1) * (My ^ 2 + (natEnc x₀.1.1).length + 1) + K y ^ 2 * My ^ 2 + K y ^ 3 * My) ≤
            4 * (K x₀ * (x₀.1.1 + K x₀) * Core) := by
          calc _ ≤ (K x₀ * (x₀.1.1 + K x₀)) * (4 * Core) :=
                Nat.mul_le_mul (Nat.mul_le_mul hKy (by omega)) (by dsimp only [Core]; clear * - h1 h2 h3; omega)
            _ = 4 * (K x₀ * (x₀.1.1 + K x₀) * Core) := by ring
        dsimp only [Core] at hAll ⊢; clear * - hAll hRemEnc; omega
      have hKMy : K y * My ≤ 2 * (K x₀ * M x₀) := by
        calc K y * My ≤ K x₀ * (2 * M x₀) := Nat.mul_le_mul hKy hMy
          _ = 2 * (K x₀ * M x₀) := by ring
      have hLm : K y * My + (natEnc y.1.1).length + (natEnc y.2.1.1).length ≤ W x₀ := by
        dsimp only [W]; rw [hR2]; clear * - hKMy hRemEnc; omega
      have hWy : (splitLoopStEnc y).length ≤ W x₀ := by
        have h := splitLoopStEnc_length_le y
        dsimp only [W, K, My] at h hKMy ⊢; rw [hR2] at h; clear * - h hKMy hRemEnc; omega
      have hWT : W x₀ ≤ Tmax x₀ := by
        dsimp only [W, Tmax]
        have h1 : K x₀ * M x₀ ≤ K x₀ ^ 2 * M x₀ ^ 2 :=
          Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
        have h2 : (natEnc x₀.1.1).length ≤ (x₀.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1).length + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
        have h3 : (x₀.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1).length + 1) + K x₀ ^ 2 * M x₀ ^ 2 + K x₀ ^ 3 * M x₀ ≤
            K x₀ * (x₀.1.1 + K x₀) *
              ((x₀.1.1 + 1) * (M x₀ ^ 2 + (natEnc x₀.1.1).length + 1) + K x₀ ^ 2 * M x₀ ^ 2 + K x₀ ^ 3 * M x₀) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [K]; omega))
        clear * - h1 h2 h3; omega
      refine ⟨hTm, hLm, hWy, hWT, ?_⟩
      clear hTm hLm hWy hWT hKy hMy hKMy hR2 hRemEnc My
      rcases y with ⟨p1, ⟨⟨rem, a⟩, fs⟩⟩
      dsimp only at h1eq hrem_le ha_le hW_le hM_le hP ⊢
      cases rem with
      | zero =>
        simp only [fTraceSplitLoopStepFn, ↓reduceIte, fTraceSplitLoop]
      | succ r =>
        simp only [fTraceSplitLoopStepFn, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hrb := fTraceSplitRound_bounds a fs p1.1 p1.2
        have h2a : (natEnc (2 * a)).length ≤ (natEnc a).length + 1 := natEnc_length_two_mul_le _
        refine ⟨⟨h1eq, by clear * - hrem_le; omega, by clear * - ha_le h2a; omega,
          le_trans hrb.1 hW_le, ?_⟩, rfl, by omega⟩
        rw [hP] at hrb ⊢; clear * - hrb hM_le; omega)

private lemma hasTS_tmTraceSplitLoop :
    HasTS
      (fun x : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) =>
        let K := degWtSum x.2.2 + 1
        let M := maxListBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1.2).length + x.2.1.1 + 1
        (x.2.1.1 + 1) * K * (x.1.1 + K) *
          ((x.1.1 + 1) * (M ^ 2 + (natEnc x.1.1).length + 1) + K ^ 2 * M ^ 2 + K ^ 3 * M))
      (fun x : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) =>
        let K := degWtSum x.2.2 + 1
        let M := maxListBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1.2).length + x.2.1.1 + 1
        K * M + (natEnc x.1.1).length + (natEnc x.2.1.1).length)
      tmTraceSplitLoop := by
  let K : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → ℕ := fun x => degWtSum x.2.2 + 1
  let M : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ)) → ℕ :=
    fun x => maxListBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1.2).length + x.2.1.1 + 1
  unfold tmTraceSplitLoop
  refine hasTS_mono 600 (fun x => ?_) (fun x => ?_)
    (tmLoopTS_hasTS _ tmTraceSplitLoopStep hasTS_tmTraceSplitLoopStep _ _ _ _ _ _ _ _
      ⟨10, fun x => by
        have hbd := fTraceSplitLoop_bounds x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2
        set out := fTraceSplitLoop x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2
        have hE : (polyListEnc out).length ≤ 10 * (K x * M x) := by
          calc (polyListEnc out).length ≤ 10 * degWtSum out * (maxListBits out + 1) := polyListEnc_length_le out
            _ ≤ 10 * K x * M x := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by dsimp only [K]; omega))
                  (by dsimp only [M]; omega)
            _ = 10 * (K x * M x) := by ring
        dsimp only [K, M] at hE ⊢; clear * - hE; omega⟩)
  · have hEnc := splitLoopStEnc_length_le x
    have hEncM : (splitLoopStEnc x).length + 1 ≤ 30 * (K x * M x + (natEnc x.1.1).length + (natEnc x.2.1.1).length) := by
      have hm : K x * (maxListBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1.2).length + 1) ≤ K x * M x :=
        Nat.mul_le_mul_left _ (by dsimp only [M]; omega)
      dsimp only [K, M] at hEnc hm ⊢; clear * - hEnc hm; omega
    set Core := (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + K x ^ 2 * M x ^ 2 + K x ^ 3 * M x
    set B := K x * (x.1.1 + K x) * Core
    have hCore1 : 1 ≤ Core := by
      have hpos : 1 ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
        Nat.mul_pos (by omega) (by omega)
      dsimp only [Core]; clear * - hpos; omega
    have hBpos : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [K]; omega)) hCore1
    have hRemLe : (natEnc x.2.1.1).length ≤ Core := by
      have h1 : (natEnc x.2.1.1).length ≤ x.2.1.1 := natEnc_length_le_self _
      have h2 : x.2.1.1 ≤ M x ^ 2 := le_trans (by dsimp only [M]; omega) (Nat.le_self_pow (by decide) _)
      have h3 : M x ^ 2 ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [Core]; clear * - h1 h2 h3; omega
    have hCoreLeB : Core ≤ B :=
      Nat.le_mul_of_pos_left Core (Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [K]; omega))
    have hRemLeB : (natEnc x.2.1.1).length ≤ B := le_trans hRemLe hCoreLeB
    have h1 : K x * M x ≤ K x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
    have h2 : (natEnc x.1.1).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have hLleB : K x * M x + (natEnc x.1.1).length + (natEnc x.2.1.1).length ≤ 2 * B := by
      have : K x * M x + (natEnc x.1.1).length ≤ Core := by dsimp only [Core]; clear * - h1 h2; omega
      clear * - this hCoreLeB hRemLeB; omega
    have hBleAll : B ≤ (x.2.1.1 + 1) * B := Nat.le_mul_of_pos_left B (by omega)
    have hStep : (x.2.1.1 + 1) * (180 * (B + (natEnc x.2.1.1).length) + 1) ≤ 361 * ((x.2.1.1 + 1) * B) := by
      calc _ ≤ (x.2.1.1 + 1) * (361 * B) := Nat.mul_le_mul_left _ (by clear * - hRemLeB hBpos; omega)
        _ = 361 * ((x.2.1.1 + 1) * B) := by ring
    have hAssoc : (x.2.1.1 + 1) * B = (x.2.1.1 + 1) * K x * (x.1.1 + K x) * Core := by dsimp only [B]; ring
    dsimp only [B, Core, K, M] at hEncM hLleB hBleAll hStep hAssoc ⊢
    clear * - hEncM hLleB hBleAll hStep hAssoc; omega
  · have hEnc := splitLoopStEnc_length_le x
    have hm : K x * (maxListBits x.2.2 + (natEnc x.1.2).length + (natEnc x.2.1.2).length + 1) ≤ K x * M x :=
      Nat.mul_le_mul_left _ (by dsimp only [M]; omega)
    dsimp only [K, M] at hEnc hm ⊢; clear * - hEnc hm; omega

/-- Compiled `TM2Spec` for deterministic trace-splitting `fTraceSplit H R₂ P` taking `((R₂, P), H)`. -/
noncomputable def tmTraceSplit :
    TM2Spec (pairBitEnc nat2Enc polyEnc) polyListEnc (fun x => fTraceSplit x.2 x.1.1 x.1.2) :=
  let eIn := pairBitEnc nat2Enc polyEnc
  let mRP := TM2Spec.fst nat2Enc polyEnc
  let mR₂ := TM2Spec.comp mRP (TM2Spec.fst natEnc natEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mH := TM2Spec.snd nat2Enc polyEnc
  let mLH := TM2Spec.comp mH (tmListLen natEnc 0 rfl)
  let mEmpty := tmListNil eIn polyEnc
  let mInitFs := TM2Spec.comp (TM2Spec.pair mH (tmListNil eIn polyEnc)) (tmListCons polyEnc)
  let mRun := TM2Spec.comp
    (TM2Spec.pair mRP (TM2Spec.pair (TM2Spec.pair mR₂ (TM2Spec.const eIn natEnc 1)) mInitFs))
    tmTraceSplitLoop
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mR₂ tmIsZero) mEmpty
      (TM2Spec.cond (TM2Spec.comp mP tmIsZero) mEmpty
        (TM2Spec.cond (TM2Spec.comp mLH tmLeOne) mEmpty mRun))
  mFull.weaken (fun x => by
      dsimp only [mFull, mRun, mInitFs, mEmpty, mLH, mH, mP, mR₂, mRP, fTraceSplit,
        TM2Spec.cond, TM2Spec.comp, TM2Spec.pair, TM2Spec.fst, TM2Spec.snd, TM2Spec.const, tmListNil,
        tmListCons, tmListLen]
      by_cases h1 : x.1.1 = 0 <;> by_cases h2 : x.1.2 = 0 <;> by_cases h3 : x.2.length ≤ 1 <;>
        simp [h1, h2, h3])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmTraceSplit :
    HasTS
      (fun x : (ℕ × ℕ) × List ℕ =>
        let K := x.2.length + 1
        let M := maxBits x.2 + (natEnc x.1.2).length + x.1.1 + 2
        (x.1.1 + 1) * K * (x.1.1 + K) *
          ((x.1.1 + 1) * (M ^ 2 + (natEnc x.1.1).length + 1) + K ^ 2 * M ^ 2 + K ^ 3 * M))
      (fun x : (ℕ × ℕ) × List ℕ =>
        let K := x.2.length + 1
        let M := maxBits x.2 + (natEnc x.1.2).length + x.1.1 + 2
        K * M + (natEnc x.1.1).length)
      tmTraceSplit := by
  let eIn := pairBitEnc nat2Enc polyEnc
  let K : (ℕ × ℕ) × List ℕ → ℕ := fun x => x.2.length + 1
  let M : (ℕ × ℕ) × List ℕ → ℕ := fun x => maxBits x.2 + (natEnc x.1.2).length + x.1.1 + 2
  let T : (ℕ × ℕ) × List ℕ → ℕ := fun x =>
    (x.1.1 + 1) * K x * (x.1.1 + K x) *
      ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + K x ^ 2 * M x ^ 2 + K x ^ 3 * M x)
  let L : (ℕ × ℕ) × List ℕ → ℕ := fun x => K x * M x + (natEnc x.1.1).length
  have hEnc : ∀ x, (eIn x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [eIn, L, K, M]
    have h1 : 1 ≤ K x * M x := Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [M]; omega)
    have hH : (polyEnc x.2).length ≤ 2 * (K x * M x) := by
      calc (polyEnc x.2).length ≤ x.2.length * (2 * M x) :=
            le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ K x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
        _ = 2 * (K x * M x) := by ring
    have hP : (natEnc x.1.2).length + 1 ≤ K x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [K]; omega))
    rw [pairBitEnc_length nat2Enc, nat2Enc_len]; dsimp only [K, M] at h1 hH hP ⊢; clear * - h1 hH hP; omega
  have hV : ValidTL eIn (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEnc x, ?_⟩
    dsimp only [T, L]
    have h1 : K x * M x ≤ K x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [K]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + K x ^ 2 * M x ^ 2 + K x ^ 3 * M x ≤ T x := by
      dsimp only [T]
      exact Nat.le_mul_of_pos_left _
        (Nat.mul_pos (Nat.mul_pos (by omega) (by dsimp only [K]; omega)) (by dsimp only [K]; omega))
    dsimp only [T] at h3; clear * - h1 h2 h3; omega
  have hRP := isLin_fst nat2Enc polyEnc
  have hR₂ := isLin_comp hRP (isLin_fst natEnc natEnc)
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hH := isLin_snd nat2Enc polyEnc
  have hLH := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, K, M]
      have h1 : 1 ≤ K x * M x := Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [M]; omega)
      have hHE : (listBitEnc natEnc x.2).length + 1 ≤ 3 * (K x * M x) := by
        have h : (polyEnc x.2).length ≤ 2 * (K x * M x) := by
          calc _ ≤ x.2.length * (2 * M x) :=
                le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ K x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
            _ = 2 * (K x * M x) := by ring
        dsimp only [polyEnc] at h; clear * - h h1; omega
      have hKsq : x.2.length + 1 ≤ K x ^ 2 := by dsimp only [K]; nlinarith
      have hmul : (x.2.length + 1) * ((listBitEnc natEnc x.2).length + 1) ≤ 3 * (K x ^ 3 * M x) := by
        calc _ ≤ K x ^ 2 * (3 * (K x * M x)) := Nat.mul_le_mul hKsq hHE
          _ = 3 * (K x ^ 3 * M x) := by ring
      have hT : K x ^ 3 * M x ≤ T x :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _
          (Nat.mul_pos (Nat.mul_pos (by omega) (by dsimp only [K]; omega)) (by dsimp only [K]; omega)))
      dsimp only [T, K, M] at hmul hT ⊢; clear * - hmul hT; omega)
    (fun x => by
      have h := hEnc x; dsimp only [eIn] at h; rw [pairBitEnc_length nat2Enc] at h
      dsimp only [polyEnc] at h ⊢; omega)
    (hasTS_of_isLin hV hH) (hasTS_tmListLen natEnc 0 rfl)
  have hEmpty := hasTS_of_isLin hV (isLin_tmListNil eIn polyEnc)
  have hInitFs := isLin_comp (isLin_pair hH (isLin_tmListNil eIn polyEnc)) (isLin_tmListCons polyEnc)
  have hPrep := hasTS_of_isLin hV
    (isLin_pair hRP (isLin_pair (isLin_pair hR₂ (isLin_const eIn natEnc 1)) hInitFs))
  have hRun := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [T, K, M]
      have hdw : degWtSum [x.2] + 1 ≤ 2 * K x := by
        simp only [degWtSum_cons, degWtSum_nil, add_zero, degWt, K]; omega
      have hmb : maxListBits [x.2] + (natEnc x.1.2).length + (natEnc 1).length + x.1.1 + 1 ≤ M x := by
        simp only [maxListBits, natEnc_one_length, M]; omega
      set K' := degWtSum [x.2] + 1
      set M' := maxListBits [x.2] + (natEnc x.1.2).length + (natEnc 1).length + x.1.1 + 1
      have h1 : (x.1.1 + 1) * (M' ^ 2 + (natEnc x.1.1).length + 1) ≤
          (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
        Nat.mul_le_mul_left _ (by have := Nat.pow_le_pow_left hmb 2; omega)
      have h2 : K' ^ 2 * M' ^ 2 ≤ 4 * (K x ^ 2 * M x ^ 2) := by
        calc _ ≤ (2 * K x) ^ 2 * M x ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hdw 2) (Nat.pow_le_pow_left hmb 2)
          _ = 4 * (K x ^ 2 * M x ^ 2) := by ring
      have h3 : K' ^ 3 * M' ≤ 8 * (K x ^ 3 * M x) := by
        calc _ ≤ (2 * K x) ^ 3 * M x := Nat.mul_le_mul (Nat.pow_le_pow_left hdw 3) hmb
          _ = 8 * (K x ^ 3 * M x) := by ring
      set Core := (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + K x ^ 2 * M x ^ 2 + K x ^ 3 * M x
      have hAll : (x.1.1 + 1) * K' * (x.1.1 + K') *
          ((x.1.1 + 1) * (M' ^ 2 + (natEnc x.1.1).length + 1) + K' ^ 2 * M' ^ 2 + K' ^ 3 * M') ≤
          32 * ((x.1.1 + 1) * K x * (x.1.1 + K x) * Core) := by
        calc _ ≤ ((x.1.1 + 1) * (2 * K x) * (2 * (x.1.1 + K x))) * (8 * Core) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hdw) (by omega))
                (by dsimp only [Core]; clear * - h1 h2 h3; omega)
          _ = 32 * ((x.1.1 + 1) * K x * (x.1.1 + K x) * Core) := by ring
      dsimp only [Core, K', M', K, M] at hAll ⊢; clear * - hAll; omega)
    (fun x => by
      dsimp only [L, K, M]
      have hdw : degWtSum [x.2] + 1 ≤ 2 * K x := by
        simp only [degWtSum_cons, degWtSum_nil, add_zero, degWt, K]; omega
      have hmb : maxListBits [x.2] + (natEnc x.1.2).length + (natEnc 1).length + x.1.1 + 1 ≤ M x := by
        simp only [maxListBits, natEnc_one_length, M]; omega
      have hm : (degWtSum [x.2] + 1) * (maxListBits [x.2] + (natEnc x.1.2).length + (natEnc 1).length + x.1.1 + 1) ≤
          2 * (K x * M x) := by
        calc _ ≤ (2 * K x) * M x := Nat.mul_le_mul hdw hmb
          _ = 2 * (K x * M x) := by ring
      dsimp only [K, M] at hm ⊢; clear * - hm; omega)
    hPrep hasTS_tmTraceSplitLoop
  unfold tmTraceSplit
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hR₂ isLin_tmIsZero)) hEmpty
        (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero)) hEmpty
          (hasTS_cond hV (hasTS_comp_lin hV hLH isLin_tmLeOne) hEmpty hRun))))

end TraceSplit

/-! ## Section 6: Top-Level Table-Free Syndrome Decoder (`tmSyndromeDecode`) -/

section SyndromeDecodeTop

/-! ### 6.1 Syndrome Polynomial Builder (`fBuildSyndromePoly`, `tmBuildSyndromePoly`) -/

/-- Consume up to `rem` syndrome words from `ws`, reducing each modulo `P` and prepending onto `acc`
to produce the MSB-first coefficient list directly. -/
def fBuildSyndromeLoop (P : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | rem + 1, w :: ws, acc => fBuildSyndromeLoop P rem ws (f2Rem w P :: acc)

/-- Build the canonical trimmed MSB-first syndrome polynomial from `zWords` (taking up to `2 * R₃` words). -/
def fBuildSyndromePoly (R₃ P : ℕ) (zWords : List ℕ) : List ℕ :=
  fPolyTrim (fBuildSyndromeLoop P (2 * R₃) zWords [])

lemma fBuildSyndromeLoop_bounds (P : ℕ) :
    ∀ rem ws acc,
      (fBuildSyndromeLoop P rem ws acc).length ≤ min rem ws.length + acc.length ∧
      maxBits (fBuildSyndromeLoop P rem ws acc) ≤ max (maxBits acc) (max (maxBits ws) (natEnc P).length) ∧
      (P ≠ 0 → maxBits acc ≤ (natEnc P).length - 1 →
        maxBits (fBuildSyndromeLoop P rem ws acc) ≤ (natEnc P).length - 1) ∧
      ((∀ w ∈ ws, w = 0) → (∀ c ∈ acc, c = 0) →
        ∀ c ∈ fBuildSyndromeLoop P rem ws acc, c = 0) := by
  intro rem
  induction rem with
  | zero =>
    intro ws acc
    simp only [fBuildSyndromeLoop, Nat.zero_min, zero_add]
    exact ⟨le_rfl, le_max_left _ _, fun _ h => h, fun _ hacc => hacc⟩
  | succ r ih =>
    intro ws acc
    cases ws with
    | nil =>
      simp only [fBuildSyndromeLoop, List.length_nil, Nat.min_zero, zero_add]
      exact ⟨le_rfl, le_max_left _ _, fun _ h => h, fun _ hacc => hacc⟩
    | cons w rest =>
      unfold fBuildSyndromeLoop
      rcases ih rest (f2Rem w P :: acc) with ⟨hL, hM, hMlt, hZero⟩
      have hremL := f2Rem_length_le w P
      simp only [List.length_cons, maxBits] at hL hM hMlt ⊢
      refine ⟨by omega, by omega, fun hP hacc => ?_, fun hws hacc => ?_⟩
      · have hlt := f2Rem_length_lt (a := w) hP
        exact hMlt hP (by omega)
      · have hw0 : w = 0 := hws w (List.mem_cons_self ..)
        have hrem0 : f2Rem w P = 0 := by
          subst hw0
          by_cases hP : P = 0
          · simp [f2Rem, hP]
          · exact natToPolyF2_eq_zero_iff.mp (by rw [natToPolyF2_f2Rem]; simp)
        exact hZero (fun u hu => hws u (List.mem_cons_of_mem _ hu))
          (fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hrem0
            · exact hacc c hc')

lemma fBuildSyndromePoly_bounds (R₃ P : ℕ) (zWords : List ℕ) :
    (fBuildSyndromePoly R₃ P zWords).length ≤ min (2 * R₃) zWords.length ∧
    PolyTrimmed (fBuildSyndromePoly R₃ P zWords) ∧
    maxBits (fBuildSyndromePoly R₃ P zWords) ≤ max (maxBits zWords) (natEnc P).length ∧
    (P ≠ 0 → maxBits (fBuildSyndromePoly R₃ P zWords) ≤ (natEnc P).length - 1) ∧
    ((∀ w ∈ zWords, w = 0) → fBuildSyndromePoly R₃ P zWords = []) := by
  unfold fBuildSyndromePoly
  rcases fBuildSyndromeLoop_bounds P (2 * R₃) zWords [] with ⟨hL, hM, hMlt, hZero⟩
  simp only [List.length_nil, add_zero, maxBits] at hL hM hMlt
  refine ⟨le_trans (fPolyTrim_length_le _) hL, fPolyTrim_trimmed _,
    le_trans (fPolyTrim_maxBits_le _) (by omega),
    fun hP => le_trans (fPolyTrim_maxBits_le _) (hMlt hP (Nat.zero_le _)),
    fun hz => ?_⟩
  have hall0 : ∀ c ∈ fBuildSyndromeLoop P (2 * R₃) zWords [], c = 0 :=
    hZero hz (fun _ h => by cases h)
  -- Trimming an all-zero list gives `[]`:
  have htrim0 : ∀ l : List ℕ, (∀ c ∈ l, c = 0) → fPolyTrim l = [] := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro hc
      have hc0 : c = 0 := hc c (List.mem_cons_self ..)
      subst hc0
      simpa [fPolyTrim] using ih (fun u hu => hc u (List.mem_cons_of_mem _ hu))
  exact htrim0 _ hall0

lemma polyOfList_fBuildSyndromeLoop (P : ℕ) :
    ∀ rem ws acc,
      polyOfList P (fBuildSyndromeLoop P rem ws acc) =
        polyOfList P acc +
          ∑ j ∈ Finset.range (min rem ws.length),
            Polynomial.C (mkF P (ws.getD j 0)) * Polynomial.X ^ (acc.length + j) := by
  intro rem
  induction rem with
  | zero =>
    intro ws acc
    simp [fBuildSyndromeLoop]
  | succ r ih =>
    intro ws acc
    cases ws with
    | nil => simp [fBuildSyndromeLoop]
    | cons w rest =>
      unfold fBuildSyndromeLoop
      rw [ih rest (f2Rem w P :: acc), polyOfList_cons, mkF_f2Rem]
      have hmin : min (r + 1) (w :: rest).length = min r rest.length + 1 := by
        simp only [List.length_cons]; omega
      rw [hmin, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, add_zero]
      have hcongr : ∑ k ∈ Finset.range (min r rest.length),
          Polynomial.C (mkF P (rest.getD k 0)) * Polynomial.X ^ (acc.length + 1 + k) =
          ∑ k ∈ Finset.range (min r rest.length),
          Polynomial.C (mkF P (rest.getD k 0)) * Polynomial.X ^ (acc.length + (k + 1)) := by
        refine Finset.sum_congr rfl fun k _ => by rw [show acc.length + 1 + k = acc.length + (k + 1) by omega]
      rw [hcongr]; ring

lemma polyOfList_fBuildSyndromePoly {P R₃ W₁ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P))
    {v : Fin W₁ → ZMod 2} {zWords : List ℕ}
    (hz_len : zWords.length = 2 * R₃)
    (hz_eq : let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
      ∀ j (hj : j < 2 * R₃), mkF P (zWords[j]'(by omega)) =
        PrimeMTM.syndrome (fun u : Fin W₁ => mkF P (u.val + 1)) v j) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    polyOfList P (fBuildSyndromePoly R₃ P zWords) =
      syndromePoly (fun u : Fin W₁ => mkF P (u.val + 1)) v (2 * R₃) := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  unfold fBuildSyndromePoly
  rw [polyOfList_fPolyTrim, polyOfList_fBuildSyndromeLoop]
  simp only [polyOfList_nil, zero_add, List.length_nil, hz_len, min_self]
  unfold syndromePoly
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < 2 * R₃ := Finset.mem_range.mp hj
  have hget : zWords.getD j 0 = zWords[j]'(by omega) := by
    simp [List.getD, List.getElem?_eq_getElem (by omega : j < zWords.length)]
  rw [hget, hz_eq j hj_lt]

private abbrev buildSynStEnc : ℕ × (ℕ × (List ℕ × List ℕ)) → List Bool :=
  pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))

private def fBuildSyndromeStepFn (st : ℕ × (ℕ × (List ℕ × List ℕ))) :
    (ℕ × (ℕ × (List ℕ × List ℕ))) ⊕ List ℕ :=
  if st.2.1 = 0 then .inr st.2.2.2
  else if st.2.2.1.isEmpty then .inr st.2.2.2
  else .inl (st.1, (st.2.1 - 1, (st.2.2.1.tail, f2Rem (st.2.2.1.headD 0) st.1 :: st.2.2.2)))

private noncomputable def tmBuildSyndromeStep :
    TM2Spec buildSynStEnc (sumBitEnc buildSynStEnc polyEnc) fBuildSyndromeStepFn :=
  let mP := TM2Spec.fst natEnc (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))
  let mS1 := TM2Spec.snd natEnc (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))
  let mRem := TM2Spec.comp mS1 (TM2Spec.fst natEnc (pairBitEnc polyEnc polyEnc))
  let mPair := TM2Spec.comp mS1 (TM2Spec.snd natEnc (pairBitEnc polyEnc polyEnc))
  let mWs := TM2Spec.comp mPair (TM2Spec.fst polyEnc polyEnc)
  let mAcc := TM2Spec.comp mPair (TM2Spec.snd polyEnc polyEnc)
  let mRet := TM2Spec.comp mAcc (tmInr buildSynStEnc polyEnc)
  let mW := TM2Spec.comp mWs (tmListHeadD natEnc 0 rfl)
  let mTail := TM2Spec.comp mWs (tmListTail natEnc 0 rfl)
  let mWRem := TM2Spec.comp (TM2Spec.pair mW mP) tmF2Rem
  let mAcc' := TM2Spec.comp (TM2Spec.pair mWRem mAcc) (tmListCons natEnc)
  let mNext := TM2Spec.comp
    (TM2Spec.pair mP (TM2Spec.pair (TM2Spec.comp mRem tmSub1) (TM2Spec.pair mTail mAcc')))
    (tmInl buildSynStEnc polyEnc)
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mRem tmIsZero) mRet
      (TM2Spec.cond (TM2Spec.comp mWs (tmListIsNil natEnc)) mRet mNext)
  mFull.weaken (fun x => by
      dsimp only [mFull, mNext, mAcc', mWRem, mTail, mW, mRet, mAcc, mWs, mPair, mRem, mS1, mP,
        fBuildSyndromeStepFn, TM2Spec.cond, TM2Spec.comp, TM2Spec.pair, TM2Spec.fst, TM2Spec.snd]
      by_cases h1 : x.2.1 = 0 <;> by_cases h2 : x.2.2.1.isEmpty <;> simp [h1, h2])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma buildSynStEnc_length_le (st : ℕ × (ℕ × (List ℕ × List ℕ))) :
    let D := st.2.2.1.length + st.2.2.2.length + 1
    let M := maxBits st.2.2.1 + maxBits st.2.2.2 + (natEnc st.1).length + 1
    (buildSynStEnc st).length + 1 ≤ 20 * (D * M + (natEnc st.2.1).length) := by
  dsimp only [buildSynStEnc]
  set D := st.2.2.1.length + st.2.2.2.length + 1
  set M := maxBits st.2.2.1 + maxBits st.2.2.2 + (natEnc st.1).length + 1
  have h1 : 1 ≤ D * M := Nat.mul_pos (by omega) (by omega)
  have hE1 : (polyEnc st.2.2.1).length ≤ 2 * (D * M) := by
    calc _ ≤ st.2.2.1.length * (2 * M) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (D * M) := by ring
  have hE2 : (polyEnc st.2.2.2).length ≤ 2 * (D * M) := by
    calc _ ≤ st.2.2.2.length * (2 * M) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (D * M) := by ring
  have hP : (natEnc st.1).length + 1 ≤ D * M := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  rw [pairBitEnc_length natEnc, pairBitEnc_length natEnc, pairBitEnc_length polyEnc]
  omega

private lemma hasTS_tmBuildSyndromeStep :
    HasTS
      (fun st : ℕ × (ℕ × (List ℕ × List ℕ)) =>
        let D := st.2.2.1.length + st.2.2.2.length + 1
        let M := maxBits st.2.2.1 + maxBits st.2.2.2 + (natEnc st.1).length + 1
        M ^ 2 + D * M + (natEnc st.2.1).length)
      (fun st : ℕ × (ℕ × (List ℕ × List ℕ)) =>
        let D := st.2.2.1.length + st.2.2.2.length + 1
        let M := maxBits st.2.2.1 + maxBits st.2.2.2 + (natEnc st.1).length + 1
        D * M + (natEnc st.2.1).length)
      tmBuildSyndromeStep := by
  let D : ℕ × (ℕ × (List ℕ × List ℕ)) → ℕ := fun st => st.2.2.1.length + st.2.2.2.length + 1
  let M : ℕ × (ℕ × (List ℕ × List ℕ)) → ℕ :=
    fun st => maxBits st.2.2.1 + maxBits st.2.2.2 + (natEnc st.1).length + 1
  let T : ℕ × (ℕ × (List ℕ × List ℕ)) → ℕ := fun st => M st ^ 2 + D st * M st + (natEnc st.2.1).length
  let L : ℕ × (ℕ × (List ℕ × List ℕ)) → ℕ := fun st => D st * M st + (natEnc st.2.1).length
  have hV : ValidTL buildSynStEnc (fun st => 20 * T st) (fun st => 20 * L st) := fun st =>
    ⟨buildSynStEnc_length_le st, by dsimp only [T, L]; omega⟩
  have hP := isLin_fst natEnc (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))
  have hS1 := isLin_snd natEnc (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))
  have hRem := isLin_comp hS1 (isLin_fst natEnc (pairBitEnc polyEnc polyEnc))
  have hPair := isLin_comp hS1 (isLin_snd natEnc (pairBitEnc polyEnc polyEnc))
  have hWs := isLin_comp hPair (isLin_fst polyEnc polyEnc)
  have hAcc := isLin_comp hPair (isLin_snd polyEnc polyEnc)
  have hRet := hasTS_of_isLin hV (isLin_comp hAcc (isLin_inr buildSynStEnc polyEnc))
  have hW := isLin_comp hWs (isLin_tmListHeadD natEnc 0 rfl)
  have hTail := isLin_comp hWs (isLin_tmListTail natEnc 0 rfl)
  have hWRem := hasTS_comp_gen hV 1
    (fun st => by
      dsimp only [T, M]
      have hw : (natEnc (st.2.2.1.headD 0)).length ≤ maxBits st.2.2.1 := by
        cases st.2.2.1 with | nil => simp [maxBits, natEnc_length_zero] | cons a _ => simp [maxBits]
      have hsq : ((natEnc (st.2.2.1.headD 0)).length + (natEnc st.1).length + 1) ^ 2 ≤ M st ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      dsimp only [M] at hsq ⊢; clear * - hsq; omega)
    (fun st => by
      dsimp only [L, D, M]
      have hw : (natEnc (st.2.2.1.headD 0)).length ≤ maxBits st.2.2.1 := by
        cases st.2.2.1 with | nil => simp [maxBits, natEnc_length_zero] | cons a _ => simp [maxBits]
      have hm : (natEnc (st.2.2.1.headD 0)).length + (natEnc st.1).length + 1 ≤ D st * M st :=
        le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_of_isLin hV (isLin_pair hW hP)) hasTS_tmF2Rem
  have hAcc' := hasTS_comp_lin hV (hasTS_pair hV hWRem (hasTS_of_isLin hV hAcc)) (isLin_tmListCons natEnc)
  have hNext := hasTS_comp_lin hV
    (hasTS_pair hV (hasTS_of_isLin hV hP)
      (hasTS_pair hV (hasTS_of_isLin hV (isLin_comp hRem isLin_tmSub1))
        (hasTS_pair hV (hasTS_of_isLin hV hTail) hAcc')))
    (isLin_inl buildSynStEnc polyEnc)
  unfold tmBuildSyndromeStep
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hRem isLin_tmIsZero)) hRet
        (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hWs (isLin_tmListIsNil natEnc))) hRet hNext)))

private noncomputable def tmBuildSyndromeLoop :
    TM2Spec buildSynStEnc polyEnc (fun st => fBuildSyndromeLoop st.1 st.2.1 st.2.2.1 st.2.2.2) :=
  let D : ℕ × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x => x.2.2.1.length + x.2.2.2.length + 1
  let M : ℕ × (ℕ × (List ℕ × List ℕ)) → ℕ :=
    fun x => maxBits x.2.2.1 + maxBits x.2.2.2 + (natEnc x.1).length + 1
  let Tmax : ℕ × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x => 60 * (M x ^ 2 + D x * M x + (natEnc x.2.1).length)
  let W : ℕ × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x => 60 * (D x * M x + (natEnc x.2.1).length)
  tmLoopTS
    (fun st => fBuildSyndromeLoop st.1 st.2.1 st.2.2.1 st.2.2.2)
    tmBuildSyndromeStep hasTS_tmBuildSyndromeStep
    (fun x₀ y =>
      y.1 = x₀.1 ∧
      y.2.1 ≤ x₀.2.1 ∧
      y.2.2.1.length + y.2.2.2.length ≤ x₀.2.2.1.length + x₀.2.2.2.length ∧
      maxBits y.2.2.1 ≤ maxBits x₀.2.2.1 ∧
      maxBits y.2.2.2 ≤ max (maxBits x₀.2.2.1) (max (maxBits x₀.2.2.2) (natEnc x₀.1).length))
    (fun y => min y.2.1 y.2.2.1.length) D Tmax W
    (fun _ => ⟨rfl, le_rfl, le_rfl, le_rfl, le_trans (le_max_left _ _) (le_max_right _ _)⟩)
    (fun x₀ => by dsimp only [D]; omega)
    (fun x₀ y ⟨hP, hrem, hlen, hM1, hM2⟩ => by
      have hDy : D y ≤ D x₀ := by dsimp only [D]; omega
      have hMy : M y ≤ 2 * M x₀ := by dsimp only [M]; rw [hP]; omega
      have hRemE : (natEnc y.2.1).length ≤ (natEnc x₀.2.1).length := natEnc_length_mono hrem
      have hDM : D y * M y ≤ 2 * (D x₀ * M x₀) := by
        calc _ ≤ D x₀ * (2 * M x₀) := Nat.mul_le_mul hDy hMy
          _ = 2 * (D x₀ * M x₀) := by ring
      have hTm : M y ^ 2 + D y * M y + (natEnc y.2.1).length ≤ Tmax x₀ := by
        dsimp only [Tmax]
        have hsq : M y ^ 2 ≤ 4 * M x₀ ^ 2 := by
          calc _ ≤ (2 * M x₀) ^ 2 := Nat.pow_le_pow_left hMy 2
            _ = 4 * M x₀ ^ 2 := by ring
        clear * - hsq hDM hRemE; omega
      have hLm : D y * M y + (natEnc y.2.1).length ≤ W x₀ := by
        dsimp only [W]; clear * - hDM hRemE; omega
      have hWy : (buildSynStEnc y).length ≤ W x₀ := by
        have h := buildSynStEnc_length_le y
        dsimp only [W, D, M] at h hDM ⊢; clear * - h hDM hRemE; omega
      have hWT : W x₀ ≤ Tmax x₀ := by dsimp only [W, Tmax]; omega
      refine ⟨hTm, hLm, hWy, hWT, ?_⟩
      clear hTm hLm hWy hWT hDy hMy hDM hRemE
      rcases y with ⟨P, ⟨rem, ⟨ws, acc⟩⟩⟩
      dsimp only at hP hrem hlen hM1 hM2 ⊢
      cases rem with
      | zero => simp only [fBuildSyndromeStepFn, ↓reduceIte, fBuildSyndromeLoop]
      | succ r =>
        cases ws with
        | nil =>
          simp only [fBuildSyndromeStepFn, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            List.isEmpty_nil, ↓reduceIte, fBuildSyndromeLoop]
        | cons w rest =>
          simp only [fBuildSyndromeStepFn, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
            List.headD_cons, List.tail_cons]
          have hremL := f2Rem_length_le w P
          simp only [List.length_cons, maxBits] at hlen hM1 ⊢
          refine ⟨⟨hP, by omega, by omega, by omega, by rw [hP] at hremL ⊢; omega⟩, rfl, by omega⟩)

private lemma hasTS_tmBuildSyndromeLoop :
    HasTS
      (fun x : ℕ × (ℕ × (List ℕ × List ℕ)) =>
        let D := x.2.2.1.length + x.2.2.2.length + 1
        let M := maxBits x.2.2.1 + maxBits x.2.2.2 + (natEnc x.1).length + 1
        D * (M ^ 2 + D * M + (natEnc x.2.1).length))
      (fun x : ℕ × (ℕ × (List ℕ × List ℕ)) =>
        let D := x.2.2.1.length + x.2.2.2.length + 1
        let M := maxBits x.2.2.1 + maxBits x.2.2.2 + (natEnc x.1).length + 1
        D * M + (natEnc x.2.1).length)
      tmBuildSyndromeLoop := by
  let D : ℕ × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x => x.2.2.1.length + x.2.2.2.length + 1
  let M : ℕ × (ℕ × (List ℕ × List ℕ)) → ℕ :=
    fun x => maxBits x.2.2.1 + maxBits x.2.2.2 + (natEnc x.1).length + 1
  unfold tmBuildSyndromeLoop
  refine hasTS_mono 200 (fun x => ?_) (fun x => ?_)
    (tmLoopTS_hasTS _ tmBuildSyndromeStep hasTS_tmBuildSyndromeStep _ _ _ _ _ _ _ _
      ⟨4, fun x => by
        rcases fBuildSyndromeLoop_bounds x.1 x.2.1 x.2.2.1 x.2.2.2 with ⟨hL, hM, _, _⟩
        set out := fBuildSyndromeLoop x.1 x.2.1 x.2.2.1 x.2.2.2
        have hE : (polyEnc out).length ≤ 2 * (D x * M x) := by
          calc (polyEnc out).length ≤ out.length * (2 * maxBits out + 2) := polyEnc_length_le_mul_maxBits out
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [M]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [D, M] at hE ⊢; clear * - hE; omega⟩)
  · have hEnc := buildSynStEnc_length_le x
    set B := M x ^ 2 + D x * M x + (natEnc x.2.1).length
    have hB1 : 1 ≤ B := by
      have : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      dsimp only [B]; clear * - this; omega
    have hStep : D x * (60 * B + 1) ≤ 61 * (D x * B) := by
      calc _ ≤ D x * (61 * B) := Nat.mul_le_mul_left _ (by clear * - hB1; omega)
        _ = 61 * (D x * B) := by ring
    have hLle : D x * M x + (natEnc x.2.1).length ≤ D x * B :=
      le_trans (by dsimp only [B]; omega) (Nat.le_mul_of_pos_left B (by dsimp only [D]; omega))
    dsimp only [B, D, M] at hEnc hStep hLle ⊢; clear * - hEnc hStep hLle; omega
  · have hEnc := buildSynStEnc_length_le x
    dsimp only [D, M] at hEnc ⊢; clear * - hEnc; omega

/-- Compiled `TM2Spec` for `fBuildSyndromePoly R₃ P zWords` taking `((R₃, P), zWords)`. -/
noncomputable def tmBuildSyndromePoly :
    TM2Spec (pairBitEnc nat2Enc polyEnc) polyEnc (fun x => fBuildSyndromePoly x.1.1 x.1.2 x.2) :=
  let eIn := pairBitEnc nat2Enc polyEnc
  let mRP := TM2Spec.fst nat2Enc polyEnc
  let mR₃ := TM2Spec.comp mRP (TM2Spec.fst natEnc natEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mZ := TM2Spec.snd nat2Enc polyEnc
  let mLoop := TM2Spec.comp
    (TM2Spec.pair mP (TM2Spec.pair (TM2Spec.comp mR₃ tmNatShiftL1) (TM2Spec.pair mZ (tmListNil eIn natEnc))))
    tmBuildSyndromeLoop
  let mFull := TM2Spec.comp mLoop tmFPolyTrim
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmBuildSyndromePoly :
    HasTS
      (fun x : (ℕ × ℕ) × List ℕ =>
        let D := x.2.length + 1
        let M := maxBits x.2 + (natEnc x.1.2).length + 1
        D * (M ^ 2 + D * M + (natEnc x.1.1).length))
      (fun x : (ℕ × ℕ) × List ℕ =>
        let D := x.2.length + 1
        let M := maxBits x.2 + (natEnc x.1.2).length + 1
        D * M + (natEnc x.1.1).length)
      tmBuildSyndromePoly := by
  let eIn := pairBitEnc nat2Enc polyEnc
  let D : (ℕ × ℕ) × List ℕ → ℕ := fun x => x.2.length + 1
  let M : (ℕ × ℕ) × List ℕ → ℕ := fun x => maxBits x.2 + (natEnc x.1.2).length + 1
  let T : (ℕ × ℕ) × List ℕ → ℕ := fun x => D x * (M x ^ 2 + D x * M x + (natEnc x.1.1).length)
  let L : (ℕ × ℕ) × List ℕ → ℕ := fun x => D x * M x + (natEnc x.1.1).length
  have hEnc : ∀ x, (eIn x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [eIn, L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hZ : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length nat2Enc, nat2Enc_len]; dsimp only [D, M] at h1 hZ hP ⊢; clear * - h1 hZ hP; omega
  have hV : ValidTL eIn (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEnc x, ?_⟩
    have hD : 1 ≤ D x := by dsimp only [D]; omega
    have h := Nat.le_mul_of_pos_left (M x ^ 2 + D x * M x + (natEnc x.1.1).length) hD
    dsimp only [T, L]; clear * - h; omega
  have hRP := isLin_fst nat2Enc polyEnc
  have hR₃ := isLin_comp hRP (isLin_fst natEnc natEnc)
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hZ := isLin_snd nat2Enc polyEnc
  have hPrep := hasTS_of_isLin hV
    (isLin_pair hP (isLin_pair (isLin_comp hR₃ isLin_tmNatShiftL1) (isLin_pair hZ (isLin_tmListNil eIn natEnc))))
  have hLoop := hasTS_comp_gen hV 2
    (fun x => by
      dsimp only [T, D, M]; simp only [List.length_nil, add_zero, maxBits]
      have h2r : (natEnc (2 * x.1.1)).length ≤ (natEnc x.1.1).length + 1 := natEnc_length_two_mul_le _
      have hM1 : 1 ≤ M x ^ 2 := Nat.pow_pos (by dsimp only [M]; omega)
      have hmul : D x * (M x ^ 2 + D x * M x + (natEnc (2 * x.1.1)).length) ≤
          2 * (D x * (M x ^ 2 + D x * M x + (natEnc x.1.1).length)) := by
        calc _ ≤ D x * (2 * (M x ^ 2 + D x * M x + (natEnc x.1.1).length)) :=
              Nat.mul_le_mul_left _ (by clear * - h2r hM1; omega)
          _ = 2 * (D x * (M x ^ 2 + D x * M x + (natEnc x.1.1).length)) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]; simp only [List.length_nil, add_zero, maxBits]
      have h2r : (natEnc (2 * x.1.1)).length ≤ (natEnc x.1.1).length + 1 := natEnc_length_two_mul_le _
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      dsimp only [D, M] at h1 ⊢; clear * - h2r h1; omega)
    hPrep hasTS_tmBuildSyndromeLoop
  unfold tmBuildSyndromePoly
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_comp_gen hV 4
        (fun x => by
          dsimp only [T, D, M]
          rcases fBuildSyndromeLoop_bounds x.1.2 (2 * x.1.1) x.2 [] with ⟨hL, hM, _, _⟩
          simp only [List.length_nil, add_zero, maxBits] at hL hM
          set out := fBuildSyndromeLoop x.1.2 (2 * x.1.1) x.2 []
          have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
          have hE : (polyEnc out).length + 1 ≤ 3 * (D x * M x) := by
            have h : (polyEnc out).length ≤ 2 * (D x * M x) := by
              calc _ ≤ out.length * (2 * maxBits out + 2) := polyEnc_length_le_mul_maxBits out
                _ ≤ D x * (2 * M x) := Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [M]; omega)
                _ = 2 * (D x * M x) := by ring
            clear * - h h1; omega
          have hmul : (out.length + 1) * ((polyEnc out).length + 1) ≤ 3 * (D x * (D x * M x)) := by
            calc _ ≤ D x * (3 * (D x * M x)) := Nat.mul_le_mul (by dsimp only [D]; omega) hE
              _ = 3 * (D x * (D x * M x)) := by ring
          have hle : D x * (D x * M x) ≤ D x * (M x ^ 2 + D x * M x + (natEnc x.1.1).length) :=
            Nat.mul_le_mul_left _ (by omega)
          dsimp only [out, D, M] at hmul hle ⊢; clear * - hmul hle; omega)
        (fun x => by
          dsimp only [L, D, M]
          rcases fBuildSyndromeLoop_bounds x.1.2 (2 * x.1.1) x.2 [] with ⟨hL, hM, _, _⟩
          simp only [List.length_nil, add_zero, maxBits] at hL hM
          set out := fBuildSyndromeLoop x.1.2 (2 * x.1.1) x.2 []
          have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
          have hE : (polyEnc out).length ≤ 2 * (D x * M x) := by
            calc _ ≤ out.length * (2 * maxBits out + 2) := polyEnc_length_le_mul_maxBits out
              _ ≤ D x * (2 * M x) := Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [M]; omega)
              _ = 2 * (D x * M x) := by ring
          dsimp only [out, D, M] at hE h1 ⊢; clear * - hE h1; omega)
        hLoop hasTS_tmFPolyTrim))

/-! ### 6.2 Linear-Factor Root Extraction (`fExtractRoots`, `tmExtractRoots`) -/

/-- Extract `c - 1` from each linear monic factor `[1, c]` with `1 ≤ c ≤ W₁`, short-circuiting to `[]`
on any non-linear or out-of-range factor. -/
def fExtractRootsLoop (W₁ : ℕ) : List (List ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | f :: rest, acc =>
    if decide (f.length = 2) then
      if decide (f.headD 0 = 1) then
        if decide (1 ≤ f.tail.headD 0) then
          if decide (f.tail.headD 0 ≤ W₁) then
            fExtractRootsLoop W₁ rest ((f.tail.headD 0 - 1) :: acc)
          else []
        else []
      else []
    else []

/-- Extract candidate positions in `{0, ..., W₁ - 1}` from trace-split factor list `fs`. -/
def fExtractRoots (W₁ : ℕ) (fs : List (List ℕ)) : List ℕ :=
  fExtractRootsLoop W₁ fs []

lemma fExtractRootsLoop_bounds (W₁ : ℕ) :
    ∀ rem acc,
      (fExtractRootsLoop W₁ rem acc).length ≤ rem.length + acc.length ∧
      maxBits (fExtractRootsLoop W₁ rem acc) ≤ max (maxListBits rem) (maxBits acc) ∧
      ((∀ u ∈ acc, u < W₁) → ∀ u ∈ fExtractRootsLoop W₁ rem acc, u < W₁) := by
  intro rem
  induction rem with
  | nil =>
    intro acc
    simp only [fExtractRootsLoop, List.length_nil, zero_add, maxListBits]
    exact ⟨le_rfl, le_max_right _ _, id⟩
  | cons f rest ih =>
    intro acc
    unfold fExtractRootsLoop
    split_ifs with h1 h2 h3 h4
    · rcases ih ((f.tail.headD 0 - 1) :: acc) with ⟨hL, hM, hLt⟩
      have hc_le : (natEnc (f.tail.headD 0 - 1)).length ≤ maxBits f := by
        refine le_trans (natEnc_length_sub_le _ 1) ?_
        cases f with
        | nil => simp [maxBits, natEnc_length_zero]
        | cons _ cs =>
          cases cs with
          | nil => simp [maxBits, natEnc_length_zero]
          | cons c _ => simp only [List.tail_cons, List.headD_cons, maxBits]; omega
      simp only [List.length_cons, maxBits, maxListBits] at hL hM ⊢
      refine ⟨by omega, by omega, fun hacc => hLt fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp only [decide_eq_true_eq] at h3 h4; omega
      · exact hacc u hu'
    all_goals simp [maxBits]

lemma fExtractRoots_bounds (W₁ : ℕ) (fs : List (List ℕ)) :
    (fExtractRoots W₁ fs).length ≤ fs.length ∧
    maxBits (fExtractRoots W₁ fs) ≤ maxListBits fs ∧
    ∀ u ∈ fExtractRoots W₁ fs, u < W₁ := by
  have h := fExtractRootsLoop_bounds W₁ fs []
  simp only [fExtractRoots, List.length_nil, add_zero, maxBits] at h ⊢
  exact ⟨h.1, by omega, h.2.2 (fun _ h0 => by cases h0)⟩

lemma fExtractRootsLoop_of_linear (W₁ : ℕ) :
    ∀ rem acc, (∀ f ∈ rem, ∃ c, f = [1, c] ∧ 1 ≤ c ∧ c ≤ W₁) →
      fExtractRootsLoop W₁ rem acc = (rem.map (fun f => f.tail.headD 0 - 1)).reverse ++ acc := by
  intro rem
  induction rem with
  | nil => intro acc _; simp [fExtractRootsLoop]
  | cons f rest ih =>
    intro acc hlin
    rcases hlin f (List.mem_cons_self ..) with ⟨c, rfl, hc1, hcW⟩
    unfold fExtractRootsLoop
    simp only [List.length_cons, List.length_nil, List.headD_cons, List.tail_cons,
      decide_true, hc1, hcW, ↓reduceIte]
    rw [ih ((c - 1) :: acc) (fun u hu => hlin u (List.mem_cons_of_mem _ hu))]
    simp [List.reverse_cons, List.append_assoc]

lemma fExtractRoots_of_linear (W₁ : ℕ) (fs : List (List ℕ))
    (hlin : ∀ f ∈ fs, ∃ c, f = [1, c] ∧ 1 ≤ c ∧ c ≤ W₁) :
    fExtractRoots W₁ fs = (fs.map (fun f => f.tail.headD 0 - 1)).reverse := by
  simpa [fExtractRoots] using fExtractRootsLoop_of_linear W₁ fs [] hlin

private abbrev extStEnc : ℕ × (List (List ℕ) × List ℕ) → List Bool :=
  pairBitEnc natEnc (pairBitEnc polyListEnc polyEnc)

private def fExtractRootsStepFn (st : ℕ × (List (List ℕ) × List ℕ)) :
    (ℕ × (List (List ℕ) × List ℕ)) ⊕ List ℕ :=
  if st.2.1.isEmpty then .inr st.2.2
  else
    let f := st.2.1.headD []
    let c := f.tail.headD 0
    if decide (f.length = 2) then
      if decide (f.headD 0 = 1) then
        if decide (1 ≤ c) then
          if decide (c ≤ st.1) then .inl (st.1, (st.2.1.tail, (c - 1) :: st.2.2))
          else .inr []
        else .inr []
      else .inr []
    else .inr []

private noncomputable def tmExtractRootsStep :
    TM2Spec extStEnc (sumBitEnc extStEnc polyEnc) fExtractRootsStepFn :=
  let mW₁ := TM2Spec.fst natEnc (pairBitEnc polyListEnc polyEnc)
  let mP := TM2Spec.snd natEnc (pairBitEnc polyListEnc polyEnc)
  let mRem := TM2Spec.comp mP (TM2Spec.fst polyListEnc polyEnc)
  let mAcc := TM2Spec.comp mP (TM2Spec.snd polyListEnc polyEnc)
  let mF := TM2Spec.comp mRem (tmListHeadD polyEnc [] rfl)
  let mTail := TM2Spec.comp mRem (tmListTail polyEnc [] rfl)
  let mLenF := TM2Spec.comp mF (tmListLen natEnc 0 rfl)
  let mC1 := TM2Spec.comp mF (tmListHeadD natEnc 0 rfl)
  let mC0 := TM2Spec.comp (TM2Spec.comp mF (tmListTail natEnc 0 rfl)) (tmListHeadD natEnc 0 rfl)
  let mRetAcc := TM2Spec.comp mAcc (tmInr extStEnc polyEnc)
  let mRetNil := TM2Spec.comp (tmListNil extStEnc natEnc) (tmInr extStEnc polyEnc)
  let mNext := TM2Spec.comp
    (TM2Spec.pair mW₁ (TM2Spec.pair mTail (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mC0 tmSub1) mAcc) (tmListCons natEnc))))
    (tmInl extStEnc polyEnc)
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mRem (tmListIsNil polyEnc)) mRetAcc
      (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mLenF (TM2Spec.const extStEnc natEnc 2)) tmNatEq)
        (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mC1 (TM2Spec.const extStEnc natEnc 1)) tmNatEq)
          (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair (TM2Spec.const extStEnc natEnc 1) mC0) tmNatLe)
            (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mC0 mW₁) tmNatLe) mNext mRetNil)
            mRetNil)
          mRetNil)
        mRetNil)
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma extStEnc_length_le (st : ℕ × (List (List ℕ) × List ℕ)) :
    let K := degWtSum st.2.1 + st.2.2.length + 1
    let M := maxListBits st.2.1 + maxBits st.2.2 + 1
    (extStEnc st).length + 1 ≤ 30 * (K * M + (natEnc st.1).length) := by
  dsimp only [extStEnc]
  set K := degWtSum st.2.1 + st.2.2.length + 1
  set M := maxListBits st.2.1 + maxBits st.2.2 + 1
  have h1 : 1 ≤ K * M := Nat.mul_pos (by omega) (by omega)
  have hL1 : (polyListEnc st.2.1).length ≤ 10 * (K * M) := by
    calc _ ≤ 10 * degWtSum st.2.1 * (maxListBits st.2.1 + 1) := polyListEnc_length_le _
      _ ≤ 10 * K * M := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) (by omega)
      _ = 10 * (K * M) := by ring
  have hL2 : (polyEnc st.2.2).length ≤ 2 * (K * M) := by
    calc _ ≤ st.2.2.length * (2 * M) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ K * (2 * M) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (K * M) := by ring
  rw [pairBitEnc_length natEnc, pairBitEnc_length polyListEnc]; omega

private lemma hasTS_tmExtractRootsStep :
    HasTS
      (fun st : ℕ × (List (List ℕ) × List ℕ) =>
        let K := degWtSum st.2.1 + st.2.2.length + 1
        let M := maxListBits st.2.1 + maxBits st.2.2 + 1
        K ^ 2 * M + (natEnc st.1).length)
      (fun st : ℕ × (List (List ℕ) × List ℕ) =>
        let K := degWtSum st.2.1 + st.2.2.length + 1
        let M := maxListBits st.2.1 + maxBits st.2.2 + 1
        K * M + (natEnc st.1).length)
      tmExtractRootsStep := by
  let K : ℕ × (List (List ℕ) × List ℕ) → ℕ := fun st => degWtSum st.2.1 + st.2.2.length + 1
  let M : ℕ × (List (List ℕ) × List ℕ) → ℕ := fun st => maxListBits st.2.1 + maxBits st.2.2 + 1
  let T : ℕ × (List (List ℕ) × List ℕ) → ℕ := fun st => K st ^ 2 * M st + (natEnc st.1).length
  let L : ℕ × (List (List ℕ) × List ℕ) → ℕ := fun st => K st * M st + (natEnc st.1).length
  have hV : ValidTL extStEnc (fun st => 30 * T st) (fun st => 30 * L st) := fun st => by
    refine ⟨extStEnc_length_le st, ?_⟩
    dsimp only [T, L]
    have : K st * M st ≤ K st ^ 2 * M st := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    omega
  have hW₁ := isLin_fst natEnc (pairBitEnc polyListEnc polyEnc)
  have hP := isLin_snd natEnc (pairBitEnc polyListEnc polyEnc)
  have hRem := isLin_comp hP (isLin_fst polyListEnc polyEnc)
  have hAcc := isLin_comp hP (isLin_snd polyListEnc polyEnc)
  have hF := isLin_comp hRem (isLin_tmListHeadD polyEnc [] rfl)
  have hTail := isLin_comp hRem (isLin_tmListTail polyEnc [] rfl)
  have hLenF := hasTS_comp_gen hV 1
    (fun st => by
      dsimp only [T, K, M]
      have hfL := headD_length_le_two_mul_degWtSum st.2.1
      have hfM := headD_maxBits_le_maxListBits st.2.1
      have h1 : 1 ≤ K st * M st := Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [M]; omega)
      have hfE : (listBitEnc natEnc (st.2.1.headD [])).length + 1 ≤ 5 * (K st * M st) := by
        have h : (polyEnc (st.2.1.headD [])).length ≤ 4 * (K st * M st) := by
          calc _ ≤ (st.2.1.headD []).length * (2 * M st) :=
                le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ (2 * K st) * (2 * M st) := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
            _ = 4 * (K st * M st) := by ring
        dsimp only [polyEnc] at h; clear * - h h1; omega
      have hmul : ((st.2.1.headD []).length + 1) * ((listBitEnc natEnc (st.2.1.headD [])).length + 1) ≤
          10 * (K st ^ 2 * M st) := by
        calc _ ≤ (2 * K st) * (5 * (K st * M st)) := Nat.mul_le_mul (by dsimp only [K]; omega) hfE
          _ = 10 * (K st ^ 2 * M st) := by ring
      dsimp only [K, M] at hmul ⊢; clear * - hmul; omega)
    (fun st => by
      dsimp only [L, K, M]
      have hfL := headD_length_le_two_mul_degWtSum st.2.1
      have hfM := headD_maxBits_le_maxListBits st.2.1
      have h1 : 1 ≤ K st * M st := Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [M]; omega)
      have h : (polyEnc (st.2.1.headD [])).length ≤ 4 * (K st * M st) := by
        calc _ ≤ (st.2.1.headD []).length * (2 * M st) :=
              le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ (2 * K st) * (2 * M st) := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
          _ = 4 * (K st * M st) := by ring
      dsimp only [polyEnc, K, M] at h h1 ⊢; clear * - h h1; omega)
    (hasTS_of_isLin hV hF) (hasTS_tmListLen natEnc 0 rfl)
  have hC1 := isLin_comp hF (isLin_tmListHeadD natEnc 0 rfl)
  have hC0 := isLin_comp (isLin_comp hF (isLin_tmListTail natEnc 0 rfl)) (isLin_tmListHeadD natEnc 0 rfl)
  have hRetAcc := hasTS_of_isLin hV (isLin_comp hAcc (isLin_inr extStEnc polyEnc))
  have hRetNil := hasTS_of_isLin hV (isLin_comp (isLin_tmListNil extStEnc natEnc) (isLin_inr extStEnc polyEnc))
  have hNext := hasTS_of_isLin hV
    (isLin_comp (isLin_pair hW₁ (isLin_pair hTail
      (isLin_comp (isLin_pair (isLin_comp hC0 isLin_tmSub1) hAcc) (isLin_tmListCons natEnc))))
      (isLin_inl extStEnc polyEnc))
  unfold tmExtractRootsStep
  exact hasTS_mono 30 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hRem (isLin_tmListIsNil polyEnc))) hRetAcc
        (hasTS_cond hV (hasTS_comp_lin hV (hasTS_pair hV hLenF (hasTS_of_isLin hV (isLin_const extStEnc natEnc 2))) isLin_tmNatEq)
          (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp (isLin_pair hC1 (isLin_const extStEnc natEnc 1)) isLin_tmNatEq))
            (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp (isLin_pair (isLin_const extStEnc natEnc 1) hC0) isLin_tmNatLe))
              (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp (isLin_pair hC0 hW₁) isLin_tmNatLe)) hNext hRetNil)
              hRetNil)
            hRetNil)
          hRetNil)))

private noncomputable def tmExtractRootsLoop :
    TM2Spec extStEnc polyEnc (fun st => fExtractRootsLoop st.1 st.2.1 st.2.2) :=
  let K : ℕ × (List (List ℕ) × List ℕ) → ℕ := fun x => degWtSum x.2.1 + x.2.2.length + 1
  let M : ℕ × (List (List ℕ) × List ℕ) → ℕ := fun x => maxListBits x.2.1 + maxBits x.2.2 + 1
  let Tmax : ℕ × (List (List ℕ) × List ℕ) → ℕ := fun x => 60 * (K x ^ 2 * M x + (natEnc x.1).length)
  let W : ℕ × (List (List ℕ) × List ℕ) → ℕ := fun x => 60 * (K x * M x + (natEnc x.1).length)
  tmLoopTS
    (fun st => fExtractRootsLoop st.1 st.2.1 st.2.2)
    tmExtractRootsStep hasTS_tmExtractRootsStep
    (fun x₀ y =>
      y.1 = x₀.1 ∧
      degWtSum y.2.1 + y.2.2.length ≤ degWtSum x₀.2.1 + x₀.2.2.length ∧
      maxListBits y.2.1 ≤ maxListBits x₀.2.1 ∧
      maxBits y.2.2 ≤ max (maxListBits x₀.2.1) (maxBits x₀.2.2))
    (fun y => y.2.1.length) K Tmax W
    (fun _ => ⟨rfl, le_rfl, le_rfl, le_max_right _ _⟩)
    (fun x₀ => by dsimp only [K]; have := length_le_degWtSum x₀.2.1; omega)
    (fun x₀ y ⟨hW1, hKle, hM1, hM2⟩ => by
      have hKy : K y ≤ K x₀ := by dsimp only [K]; omega
      have hMy : M y ≤ 2 * M x₀ := by dsimp only [M]; omega
      have hKM : K y * M y ≤ 2 * (K x₀ * M x₀) := by
        calc _ ≤ K x₀ * (2 * M x₀) := Nat.mul_le_mul hKy hMy
          _ = 2 * (K x₀ * M x₀) := by ring
      have hTm : K y ^ 2 * M y + (natEnc y.1).length ≤ Tmax x₀ := by
        dsimp only [Tmax]; rw [hW1]
        have hm : K y ^ 2 * M y ≤ 2 * (K x₀ ^ 2 * M x₀) := by
          calc _ ≤ K x₀ ^ 2 * (2 * M x₀) := Nat.mul_le_mul (Nat.pow_le_pow_left hKy 2) hMy
            _ = 2 * (K x₀ ^ 2 * M x₀) := by ring
        clear * - hm; omega
      have hLm : K y * M y + (natEnc y.1).length ≤ W x₀ := by
        dsimp only [W]; rw [hW1]; clear * - hKM; omega
      have hWy : (extStEnc y).length ≤ W x₀ := by
        have h := extStEnc_length_le y
        dsimp only [W, K, M] at h hKM ⊢; rw [hW1] at h; clear * - h hKM; omega
      have hWT : W x₀ ≤ Tmax x₀ := by
        dsimp only [W, Tmax]
        have : K x₀ * M x₀ ≤ K x₀ ^ 2 * M x₀ := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
        omega
      refine ⟨hTm, hLm, hWy, hWT, ?_⟩
      clear hTm hLm hWy hWT hKy hMy hKM
      rcases y with ⟨W₁, ⟨rem, acc⟩⟩
      dsimp only at hW1 hKle hM1 hM2 ⊢
      cases rem with
      | nil => simp only [fExtractRootsStepFn, List.isEmpty_nil, ↓reduceIte, fExtractRootsLoop]
      | cons f rest =>
        dsimp only [fExtractRootsStepFn, List.isEmpty_cons, List.headD_cons, List.tail_cons]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : f.length = 2
        · have h1t : decide (f.length = 2) = true := decide_eq_true h1
          by_cases h2 : f.headD 0 = 1
          · have h2t : decide (f.headD 0 = 1) = true := decide_eq_true h2
            by_cases h3 : 1 ≤ f.tail.headD 0
            · have h3t : decide (1 ≤ f.tail.headD 0) = true := decide_eq_true h3
              by_cases h4 : f.tail.headD 0 ≤ W₁
              · have h4t : decide (f.tail.headD 0 ≤ W₁) = true := decide_eq_true h4
                simp only [h1t, h2t, h3t, h4t, ↓reduceIte]
                have hdw : 1 ≤ degWt f := degWt_pos f
                have hc_le : (natEnc (f.tail.headD 0 - 1)).length ≤ maxBits f := by
                  refine le_trans (natEnc_length_sub_le _ 1) ?_
                  cases f with
                  | nil => simp [maxBits, natEnc_length_zero]
                  | cons _ cs =>
                    cases cs with
                    | nil => simp [maxBits, natEnc_length_zero]
                    | cons c _ => simp only [List.tail_cons, List.headD_cons, maxBits]; omega
                simp only [degWtSum_cons, maxListBits, List.length_cons] at hKle hM1 ⊢
                refine ⟨⟨hW1, by clear * - hKle hdw; omega, by clear * - hM1; omega,
                  by simp only [maxBits]; clear * - hM1 hM2 hc_le; omega⟩, ?_, by omega⟩
                conv_rhs => unfold fExtractRootsLoop
                simp only [h1t, h2t, h3t, h4t, ↓reduceIte]
              · have h4f : decide (f.tail.headD 0 ≤ W₁) = false := decide_eq_false h4
                simp only [h1t, h2t, h3t, h4f, Bool.false_eq_true, ↓reduceIte]
                conv_rhs => unfold fExtractRootsLoop
                simp only [h1t, h2t, h3t, h4f, Bool.false_eq_true, ↓reduceIte]
            · have h3f : decide (1 ≤ f.tail.headD 0) = false := decide_eq_false h3
              simp only [h1t, h2t, h3f, Bool.false_eq_true, ↓reduceIte]
              conv_rhs => unfold fExtractRootsLoop
              simp only [h1t, h2t, h3f, Bool.false_eq_true, ↓reduceIte]
          · have h2f : decide (f.headD 0 = 1) = false := decide_eq_false h2
            simp only [h1t, h2f, Bool.false_eq_true, ↓reduceIte]
            conv_rhs => unfold fExtractRootsLoop
            simp only [h1t, h2f, Bool.false_eq_true, ↓reduceIte]
        · have h1f : decide (f.length = 2) = false := decide_eq_false h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          conv_rhs => unfold fExtractRootsLoop
          simp only [h1f, Bool.false_eq_true, ↓reduceIte])

private lemma hasTS_tmExtractRootsLoop :
    HasTS
      (fun x : ℕ × (List (List ℕ) × List ℕ) =>
        let K := degWtSum x.2.1 + x.2.2.length + 1
        let M := maxListBits x.2.1 + maxBits x.2.2 + 1
        K * (K ^ 2 * M + (natEnc x.1).length))
      (fun x : ℕ × (List (List ℕ) × List ℕ) =>
        let K := degWtSum x.2.1 + x.2.2.length + 1
        let M := maxListBits x.2.1 + maxBits x.2.2 + 1
        K * M + (natEnc x.1).length)
      tmExtractRootsLoop := by
  let K : ℕ × (List (List ℕ) × List ℕ) → ℕ := fun x => degWtSum x.2.1 + x.2.2.length + 1
  let M : ℕ × (List (List ℕ) × List ℕ) → ℕ := fun x => maxListBits x.2.1 + maxBits x.2.2 + 1
  unfold tmExtractRootsLoop
  refine hasTS_mono 200 (fun x => ?_) (fun x => ?_)
    (tmLoopTS_hasTS _ tmExtractRootsStep hasTS_tmExtractRootsStep _ _ _ _ _ _ _ _
      ⟨4, fun x => by
        rcases fExtractRootsLoop_bounds x.1 x.2.1 x.2.2 with ⟨hL, hM, _⟩
        set out := fExtractRootsLoop x.1 x.2.1 x.2.2
        have hlen : out.length ≤ K x := by
          have := length_le_degWtSum x.2.1; dsimp only [K]; omega
        have hE : (polyEnc out).length ≤ 2 * (K x * M x) := by
          calc _ ≤ out.length * (2 * maxBits out + 2) := polyEnc_length_le_mul_maxBits out
            _ ≤ K x * (2 * M x) := Nat.mul_le_mul hlen (by dsimp only [M]; omega)
            _ = 2 * (K x * M x) := by ring
        dsimp only [K, M] at hE ⊢; clear * - hE; omega⟩)
  · have hEnc := extStEnc_length_le x
    set B := K x ^ 2 * M x + (natEnc x.1).length
    have hB1 : 1 ≤ B := by
      have : 1 ≤ K x ^ 2 * M x := Nat.mul_pos (by dsimp only [K]; positivity) (by dsimp only [M]; omega)
      dsimp only [B]; clear * - this; omega
    have hStep : K x * (60 * B + 1) ≤ 61 * (K x * B) := by
      calc _ ≤ K x * (61 * B) := Nat.mul_le_mul_left _ (by clear * - hB1; omega)
        _ = 61 * (K x * B) := by ring
    have hKM : K x * M x ≤ K x ^ 2 * M x := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    have hLle : K x * M x + (natEnc x.1).length ≤ K x * B :=
      le_trans (by dsimp only [B]; clear * - hKM; omega) (Nat.le_mul_of_pos_left B (by dsimp only [K]; omega))
    dsimp only [B, K, M] at hEnc hStep hLle ⊢; clear * - hEnc hStep hLle; omega
  · have hEnc := extStEnc_length_le x
    dsimp only [K, M] at hEnc ⊢; clear * - hEnc; omega

/-- Compiled `TM2Spec` for `fExtractRoots W₁ fs` taking `(W₁, fs)`. -/
noncomputable def tmExtractRoots :
    TM2Spec (pairBitEnc natEnc polyListEnc) polyEnc (fun x => fExtractRoots x.1 x.2) :=
  let eIn := pairBitEnc natEnc polyListEnc
  let mFull := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.fst natEnc polyListEnc)
      (TM2Spec.pair (TM2Spec.snd natEnc polyListEnc) (tmListNil eIn natEnc)))
    tmExtractRootsLoop
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmExtractRoots :
    HasTS
      (fun x : ℕ × List (List ℕ) =>
        let K := degWtSum x.2 + 1
        let M := maxListBits x.2 + 1
        K * (K ^ 2 * M + (natEnc x.1).length))
      (fun x : ℕ × List (List ℕ) =>
        let K := degWtSum x.2 + 1
        let M := maxListBits x.2 + 1
        K * M + (natEnc x.1).length)
      tmExtractRoots := by
  let eIn := pairBitEnc natEnc polyListEnc
  let K : ℕ × List (List ℕ) → ℕ := fun x => degWtSum x.2 + 1
  let M : ℕ × List (List ℕ) → ℕ := fun x => maxListBits x.2 + 1
  let T : ℕ × List (List ℕ) → ℕ := fun x => K x * (K x ^ 2 * M x + (natEnc x.1).length)
  let L : ℕ × List (List ℕ) → ℕ := fun x => K x * M x + (natEnc x.1).length
  have hEnc : ∀ x, (eIn x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [eIn, L, K, M]
    have h1 : 1 ≤ K x * M x := Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [M]; omega)
    have hL : (polyListEnc x.2).length ≤ 10 * (K x * M x) := by
      calc _ ≤ 10 * degWtSum x.2 * (maxListBits x.2 + 1) := polyListEnc_length_le x.2
        _ ≤ 10 * K x * M x := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by dsimp only [K]; omega)) (by dsimp only [M]; omega)
        _ = 10 * (K x * M x) := by ring
    rw [pairBitEnc_length natEnc]; dsimp only [K, M] at h1 hL ⊢; clear * - h1 hL; omega
  have hV : ValidTL eIn (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEnc x, ?_⟩
    dsimp only [T, L]
    have h1 : K x * M x ≤ K x ^ 2 * M x := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    have h2 : K x ^ 2 * M x + (natEnc x.1).length ≤ T x :=
      Nat.le_mul_of_pos_left _ (by dsimp only [K]; omega)
    dsimp only [T] at h2; clear * - h1 h2; omega
  have hPrep := hasTS_of_isLin hV
    (isLin_pair (isLin_fst natEnc polyListEnc)
      (isLin_pair (isLin_snd natEnc polyListEnc) (isLin_tmListNil eIn natEnc)))
  unfold tmExtractRoots
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_comp_gen hV 1
        (fun x => by dsimp only [T, K, M]; simp only [List.length_nil, add_zero, maxBits]; omega)
        (fun x => by dsimp only [L, K, M]; simp only [List.length_nil, add_zero, maxBits]; omega)
        hPrep hasTS_tmExtractRootsLoop))

/-! ### 6.3 Sorting Wrapper (`hasTS_tmMergeSortNat`) -/

private lemma maxKeyBitsNat_le_maxBits (xs : List ℕ) : maxKeyBitsNat xs ≤ maxBits xs := by
  unfold maxKeyBitsNat maxKeyBitsRec
  refine foldl_max_le _ (Nat.zero_le _) fun r hr => ?_
  simp only [List.mem_map] at hr
  rcases hr with ⟨n, hn, rfl⟩
  exact mem_length_le_maxBits hn

private lemma maxBits_mergeSortNat (xs : List ℕ) : maxBits (mergeSortNat xs) = maxBits xs := by
  have hperm := mergeSortNat_perm xs
  apply le_antisymm
  · exact maxBits_le_iff.mpr fun c hc => mem_length_le_maxBits (hperm.mem_iff.mp hc)
  · exact maxBits_le_iff.mpr fun c hc => mem_length_le_maxBits (hperm.mem_iff.mpr hc)

private lemma hasTS_tmMergeSortNat :
    HasTS
      (fun xs : List ℕ => (xs.length + 1) ^ 2 * (maxBits xs + 1))
      (fun xs : List ℕ => (xs.length + 1) * (maxBits xs + 1))
      tmMergeSortNat := by
  refine ⟨20000, fun xs => ?_⟩
  dsimp only
  have h1 : 1 ≤ (xs.length + 1) * (maxBits xs + 1) := Nat.mul_pos (by omega) (by omega)
  have hE : (polyEnc xs).length ≤ 2 * ((xs.length + 1) * (maxBits xs + 1)) := by
    calc (polyEnc xs).length ≤ xs.length * (2 * maxBits xs + 2) := polyEnc_length_le_mul_maxBits xs
      _ ≤ (xs.length + 1) * (2 * (maxBits xs + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * ((xs.length + 1) * (maxBits xs + 1)) := by ring
  have hE_nat : (natListEnc xs).length ≤ 2 * ((xs.length + 1) * (maxBits xs + 1)) := hE
  have hLog : Nat.log 2 (xs.length + 1) + 2 ≤ 3 * (xs.length + 1) := by
    have : Nat.log 2 (xs.length + 1) ≤ xs.length + 1 := Nat.log_le_self 2 (xs.length + 1)
    omega
  have hW : maxKeyBitsNat xs ≤ maxBits xs := maxKeyBitsNat_le_maxBits xs
  have hOut : (polyEnc (mergeSortNat xs)).length ≤ 2 * ((xs.length + 1) * (maxBits xs + 1)) := by
    have hlen : (mergeSortNat xs).length = xs.length := (mergeSortNat_perm xs).length_eq
    have hmb : maxBits (mergeSortNat xs) = maxBits xs := maxBits_mergeSortNat xs
    calc (polyEnc (mergeSortNat xs)).length
        ≤ (mergeSortNat xs).length * (2 * maxBits (mergeSortNat xs) + 2) := polyEnc_length_le_mul_maxBits _
      _ = xs.length * (2 * maxBits xs + 2) := by rw [hlen, hmb]
      _ ≤ (xs.length + 1) * (2 * (maxBits xs + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * ((xs.length + 1) * (maxBits xs + 1)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have ht := tmMergeSortNat_timeOf_le xs
    have hIn : (natListEnc xs).length + xs.length * (maxKeyBitsNat xs + 1) + 1 ≤
        4 * ((xs.length + 1) * (maxBits xs + 1)) := by
      have hm : xs.length * (maxKeyBitsNat xs + 1) ≤ (xs.length + 1) * (maxBits xs + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      clear * - hE_nat hm h1; omega
    have hmul : 1200 * (Nat.log 2 (xs.length + 1) + 2) *
        ((natListEnc xs).length + xs.length * (maxKeyBitsNat xs + 1) + 1) ≤
        14400 * ((xs.length + 1) ^ 2 * (maxBits xs + 1)) := by
      calc _ ≤ 1200 * (3 * (xs.length + 1)) * (4 * ((xs.length + 1) * (maxBits xs + 1))) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1200 hLog) hIn
        _ = 14400 * ((xs.length + 1) ^ 2 * (maxBits xs + 1)) := by ring
    clear * - ht hmul; omega
  · have hs := tmMergeSortNat_spaceOf_le xs
    clear * - hs hE_nat h1; omega
  · exact le_trans hOut (by clear * - h1; omega)

/-! ### 6.4 Strict-Ascending & Bounds Verifier (`fVerifyDecoded`, `tmVerifyDecoded`) -/

/-- Check that `prev < cur < ... < W₁` strictly along `rest`. -/
def fCheckStrictLtLoop (W₁ : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, cur :: rest =>
    if decide (prev < cur) then
      if decide (cur < W₁) then fCheckStrictLtLoop W₁ cur rest else false
    else false

/-- Check that `xs` is strictly increasing and every element is `< W₁`. -/
def fCheckStrictLt (W₁ : ℕ) : List ℕ → Bool
  | [] => true
  | u :: rest => if decide (u < W₁) then fCheckStrictLtLoop W₁ u rest else false

/-- Verify `xs.length ≤ R₃`, `xs.Pairwise (· < ·)`, and `∀ u ∈ xs, u < W₁`, returning `xs` or `[]`. -/
def fVerifyDecoded (R₃ W₁ : ℕ) (xs : List ℕ) : List ℕ :=
  if decide (xs.length ≤ R₃) then
    if fCheckStrictLt W₁ xs then xs else []
  else []

lemma fCheckStrictLtLoop_iff (W₁ : ℕ) :
    ∀ rest prev,
      fCheckStrictLtLoop W₁ prev rest = true ↔
        (∀ u ∈ rest, prev < u ∧ u < W₁) ∧ rest.Pairwise (· < ·) := by
  intro rest
  induction rest with
  | nil => intro prev; simp [fCheckStrictLtLoop]
  | cons cur tail ih =>
    intro prev
    unfold fCheckStrictLtLoop
    constructor
    · intro h
      split_ifs at h with h1 h2
      simp only [decide_eq_true_eq] at h1 h2
      rcases (ih cur).mp h with ⟨hmem, hpw⟩
      refine ⟨fun u hu => ?_, List.pairwise_cons.mpr ⟨fun u hu => (hmem u hu).1, hpw⟩⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨h1, h2⟩
      · exact ⟨lt_trans h1 (hmem u hu').1, (hmem u hu').2⟩
    · rintro ⟨hmem, hpw⟩
      rcases hmem cur (List.mem_cons_self ..) with ⟨h1, h2⟩
      rcases List.pairwise_cons.mp hpw with ⟨hcur_lt, htail_pw⟩
      simp only [h1, h2, decide_true, ↓reduceIte]
      exact (ih cur).mpr ⟨fun u hu => ⟨hcur_lt u hu, (hmem u (List.mem_cons_of_mem _ hu)).2⟩, htail_pw⟩

lemma fCheckStrictLt_iff (W₁ : ℕ) (xs : List ℕ) :
    fCheckStrictLt W₁ xs = true ↔ xs.Pairwise (· < ·) ∧ ∀ u ∈ xs, u < W₁ := by
  cases xs with
  | nil => simp [fCheckStrictLt]
  | cons u rest =>
    constructor
    · intro h
      dsimp only [fCheckStrictLt] at h
      split_ifs at h with hu
      simp only [decide_eq_true_eq] at hu
      rcases (fCheckStrictLtLoop_iff W₁ rest u).mp h with ⟨hmem, hpw⟩
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => (hmem v hv).1, hpw⟩, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hu
      · exact (hmem v hv').2
    · rintro ⟨hpw, hlt⟩
      rcases List.pairwise_cons.mp hpw with ⟨hu_lt, hrest_pw⟩
      have huW : u < W₁ := hlt u (List.mem_cons_self ..)
      dsimp only [fCheckStrictLt]
      simp only [huW, decide_true, ↓reduceIte]
      exact (fCheckStrictLtLoop_iff W₁ rest u).mpr
        ⟨fun v hv => ⟨hu_lt v hv, hlt v (List.mem_cons_of_mem _ hv)⟩, hrest_pw⟩

lemma fVerifyDecoded_length_le (R₃ W₁ : ℕ) (xs : List ℕ) :
    (fVerifyDecoded R₃ W₁ xs).length ≤ R₃ := by
  unfold fVerifyDecoded
  split_ifs with h1 _
  · exact of_decide_eq_true h1
  · simp
  · simp

lemma fVerifyDecoded_lt (R₃ W₁ : ℕ) (xs : List ℕ) :
    ∀ u ∈ fVerifyDecoded R₃ W₁ xs, u < W₁ := by
  unfold fVerifyDecoded
  split_ifs with _ h2
  · exact ((fCheckStrictLt_iff W₁ xs).mp h2).2
  · intro _ h; cases h
  · intro _ h; cases h

lemma fVerifyDecoded_pairwise_lt (R₃ W₁ : ℕ) (xs : List ℕ) :
    (fVerifyDecoded R₃ W₁ xs).Pairwise (· < ·) := by
  unfold fVerifyDecoded
  split_ifs with _ h2
  · exact ((fCheckStrictLt_iff W₁ xs).mp h2).1
  · exact List.Pairwise.nil
  · exact List.Pairwise.nil

lemma fVerifyDecoded_eq_self {R₃ W₁ : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ R₃) (hpw : xs.Pairwise (· < ·)) (hlt : ∀ u ∈ xs, u < W₁) :
    fVerifyDecoded R₃ W₁ xs = xs := by
  unfold fVerifyDecoded
  have h1 : decide (xs.length ≤ R₃) = true := decide_eq_true hlen
  have h2 : fCheckStrictLt W₁ xs = true := (fCheckStrictLt_iff W₁ xs).mpr ⟨hpw, hlt⟩
  simp [h1, h2]

private abbrev chkStEnc : (ℕ × ℕ) × List ℕ → List Bool :=
  pairBitEnc nat2Enc polyEnc

private def fCheckStrictLtStepFn (st : (ℕ × ℕ) × List ℕ) : ((ℕ × ℕ) × List ℕ) ⊕ Bool :=
  if st.2.isEmpty then .inr true
  else
    let cur := st.2.headD 0
    if decide (st.1.2 < cur) then
      if decide (cur < st.1.1) then .inl ((st.1.1, cur), st.2.tail)
      else .inr false
    else .inr false

private noncomputable def tmCheckStrictLtStep :
    TM2Spec chkStEnc (sumBitEnc chkStEnc boolBitEnc) fCheckStrictLtStepFn :=
  let mWP := TM2Spec.fst nat2Enc polyEnc
  let mW₁ := TM2Spec.comp mWP (TM2Spec.fst natEnc natEnc)
  let mPrev := TM2Spec.comp mWP (TM2Spec.snd natEnc natEnc)
  let mRest := TM2Spec.snd nat2Enc polyEnc
  let mCur := TM2Spec.comp mRest (tmListHeadD natEnc 0 rfl)
  let mTail := TM2Spec.comp mRest (tmListTail natEnc 0 rfl)
  let mTrue := TM2Spec.comp (TM2Spec.const chkStEnc boolBitEnc true) (tmInr chkStEnc boolBitEnc)
  let mFalse := TM2Spec.comp (TM2Spec.const chkStEnc boolBitEnc false) (tmInr chkStEnc boolBitEnc)
  let mNext := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mW₁ mCur) mTail) (tmInl chkStEnc boolBitEnc)
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mRest (tmListIsNil natEnc)) mTrue
      (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mPrev mCur) tmNatLt)
        (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mCur mW₁) tmNatLt) mNext mFalse)
        mFalse)
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmCheckStrictLtStep : IsLin tmCheckStrictLtStep := by
  have hWP := isLin_fst nat2Enc polyEnc
  have hW₁ := isLin_comp hWP (isLin_fst natEnc natEnc)
  have hPrev := isLin_comp hWP (isLin_snd natEnc natEnc)
  have hRest := isLin_snd nat2Enc polyEnc
  have hCur := isLin_comp hRest (isLin_tmListHeadD natEnc 0 rfl)
  have hTail := isLin_comp hRest (isLin_tmListTail natEnc 0 rfl)
  have hTrue := isLin_comp (isLin_const chkStEnc boolBitEnc true) (isLin_inr chkStEnc boolBitEnc)
  have hFalse := isLin_comp (isLin_const chkStEnc boolBitEnc false) (isLin_inr chkStEnc boolBitEnc)
  have hNext := isLin_comp (isLin_pair (isLin_pair hW₁ hCur) hTail) (isLin_inl chkStEnc boolBitEnc)
  unfold tmCheckStrictLtStep
  exact hasTS_weaken _
    (isLin_cond (isLin_comp hRest (isLin_tmListIsNil natEnc)) hTrue
      (isLin_cond (isLin_comp (isLin_pair hPrev hCur) isLin_tmNatLt)
        (isLin_cond (isLin_comp (isLin_pair hCur hW₁) isLin_tmNatLt) hNext hFalse)
        hFalse))

private lemma chkStEnc_length_le (st : (ℕ × ℕ) × List ℕ) :
    let D := st.2.length + 1
    let M := max (natEnc st.1.2).length (maxBits st.2) + 1
    (chkStEnc st).length + 1 ≤ 20 * (D * M + (natEnc st.1.1).length) := by
  dsimp only [chkStEnc]
  set D := st.2.length + 1
  set M := max (natEnc st.1.2).length (maxBits st.2) + 1
  have h1 : 1 ≤ D * M := Nat.mul_pos (by omega) (by omega)
  have hE : (polyEnc st.2).length ≤ 2 * (D * M) := by
    calc _ ≤ st.2.length * (2 * M) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (D * M) := by ring
  have hPrev : (natEnc st.1.2).length + 1 ≤ D * M := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  rw [pairBitEnc_length nat2Enc, nat2Enc_len]; omega

private noncomputable def tmCheckStrictLtLoop :
    TM2Spec chkStEnc boolBitEnc (fun st => fCheckStrictLtLoop st.1.1 st.1.2 st.2) :=
  let D : (ℕ × ℕ) × List ℕ → ℕ := fun x => x.2.length + 1
  let M : (ℕ × ℕ) × List ℕ → ℕ := fun x => max (natEnc x.1.2).length (maxBits x.2) + 1
  let W : (ℕ × ℕ) × List ℕ → ℕ := fun x => 20 * (D x * M x + (natEnc x.1.1).length)
  tmLoopTS
    (fun st => fCheckStrictLtLoop st.1.1 st.1.2 st.2)
    tmCheckStrictLtStep isLin_tmCheckStrictLtStep
    (fun x₀ y =>
      y.1.1 = x₀.1.1 ∧
      y.2.length ≤ x₀.2.length ∧
      max (natEnc y.1.2).length (maxBits y.2) ≤ max (natEnc x₀.1.2).length (maxBits x₀.2))
    (fun y => y.2.length) D W W
    (fun _ => ⟨rfl, le_rfl, le_rfl⟩)
    (fun _ => le_rfl)
    (fun x₀ y ⟨hW1, hlen, hM⟩ => by
      have hEnc : (chkStEnc y).length + 1 ≤ W x₀ := by
        have h := chkStEnc_length_le y
        have hDM : (y.2.length + 1) * (max (natEnc y.1.2).length (maxBits y.2) + 1) ≤ D x₀ * M x₀ :=
          Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [M]; omega)
        dsimp only [W] at ⊢; rw [hW1] at h; clear * - h hDM; omega
      refine ⟨hEnc, hEnc, by clear * - hEnc; omega, le_rfl, ?_⟩
      clear hEnc
      rcases y with ⟨⟨W₁, prev⟩, rest⟩
      dsimp only at hW1 hlen hM ⊢
      cases rest with
      | nil => simp only [fCheckStrictLtStepFn, List.isEmpty_nil, ↓reduceIte, fCheckStrictLtLoop]
      | cons cur tail =>
        dsimp only [fCheckStrictLtStepFn, List.isEmpty_cons, List.headD_cons, List.tail_cons]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : prev < cur
        · have h1t : decide (prev < cur) = true := decide_eq_true h1
          by_cases h2 : cur < W₁
          · have h2t : decide (cur < W₁) = true := decide_eq_true h2
            simp only [h1t, h2t, ↓reduceIte]
            simp only [List.length_cons, maxBits] at hlen hM ⊢
            refine ⟨⟨hW1, by omega, by omega⟩, ?_, by omega⟩
            conv_rhs => unfold fCheckStrictLtLoop
            simp only [h1t, h2t, ↓reduceIte]
          · have h2f : decide (cur < W₁) = false := decide_eq_false h2
            simp only [h1t, h2f, Bool.false_eq_true, ↓reduceIte]
            conv_rhs => unfold fCheckStrictLtLoop
            simp only [h1t, h2f, Bool.false_eq_true, ↓reduceIte]
        · have h1f : decide (prev < cur) = false := decide_eq_false h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          conv_rhs => unfold fCheckStrictLtLoop
          simp only [h1f, Bool.false_eq_true, ↓reduceIte])

private lemma hasTS_tmCheckStrictLtLoop :
    HasTS
      (fun x : (ℕ × ℕ) × List ℕ =>
        let D := x.2.length + 1
        let M := max (natEnc x.1.2).length (maxBits x.2) + 1
        D * (D * M + (natEnc x.1.1).length))
      (fun x : (ℕ × ℕ) × List ℕ =>
        let D := x.2.length + 1
        let M := max (natEnc x.1.2).length (maxBits x.2) + 1
        D * M + (natEnc x.1.1).length)
      tmCheckStrictLtLoop := by
  let D : (ℕ × ℕ) × List ℕ → ℕ := fun x => x.2.length + 1
  let M : (ℕ × ℕ) × List ℕ → ℕ := fun x => max (natEnc x.1.2).length (maxBits x.2) + 1
  unfold tmCheckStrictLtLoop
  refine hasTS_mono 100 (fun x => ?_) (fun x => ?_)
    (tmLoopTS_hasTS _ tmCheckStrictLtStep isLin_tmCheckStrictLtStep _ _ _ _ _ _ _ _
      ⟨2, fun x => by simp only [boolBitEnc, List.length_singleton]; omega⟩)
  · have hEnc := chkStEnc_length_le x
    set B := D x * M x + (natEnc x.1.1).length
    have hB1 : 1 ≤ B := by
      have : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      dsimp only [B]; clear * - this; omega
    have hStep : D x * (20 * B + 1) ≤ 21 * (D x * B) := by
      calc _ ≤ D x * (21 * B) := Nat.mul_le_mul_left _ (by clear * - hB1; omega)
        _ = 21 * (D x * B) := by ring
    have hLle : B ≤ D x * B := Nat.le_mul_of_pos_left B (by dsimp only [D]; omega)
    dsimp only [B, D, M] at hEnc hStep hLle ⊢; clear * - hEnc hStep hLle; omega
  · have hEnc := chkStEnc_length_le x
    dsimp only [D, M] at hEnc ⊢; clear * - hEnc; omega

private noncomputable def tmCheckStrictLt :
    TM2Spec (pairBitEnc natEnc polyEnc) boolBitEnc (fun x => fCheckStrictLt x.1 x.2) :=
  let eIn := pairBitEnc natEnc polyEnc
  let mW₁ := TM2Spec.fst natEnc polyEnc
  let mXs := TM2Spec.snd natEnc polyEnc
  let mU := TM2Spec.comp mXs (tmListHeadD natEnc 0 rfl)
  let mTail := TM2Spec.comp mXs (tmListTail natEnc 0 rfl)
  let mLoop := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mW₁ mU) mTail) tmCheckStrictLtLoop
  let mFull :=
    TM2Spec.cond (TM2Spec.comp mXs (tmListIsNil natEnc))
      (TM2Spec.const eIn boolBitEnc true)
      (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mU mW₁) tmNatLt)
        mLoop (TM2Spec.const eIn boolBitEnc false))
  mFull.weaken (fun x => by
      dsimp only [mFull, mLoop, mTail, mU, mXs, mW₁, TM2Spec.cond, TM2Spec.comp, TM2Spec.pair,
        TM2Spec.fst, TM2Spec.snd, TM2Spec.const]
      cases x.2 with
      | nil => simp [fCheckStrictLt]
      | cons u rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
          fCheckStrictLt]
        rfl)
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmCheckStrictLt :
    HasTS
      (fun x : ℕ × List ℕ =>
        let D := x.2.length + 1
        let M := maxBits x.2 + 1
        D * (D * M + (natEnc x.1).length))
      (fun x : ℕ × List ℕ =>
        let D := x.2.length + 1
        let M := maxBits x.2 + 1
        D * M + (natEnc x.1).length)
      tmCheckStrictLt := by
  let eIn := pairBitEnc natEnc polyEnc
  let D : ℕ × List ℕ → ℕ := fun x => x.2.length + 1
  let M : ℕ × List ℕ → ℕ := fun x => maxBits x.2 + 1
  let T : ℕ × List ℕ → ℕ := fun x => D x * (D x * M x + (natEnc x.1).length)
  let L : ℕ × List ℕ → ℕ := fun x => D x * M x + (natEnc x.1).length
  have hEnc : ∀ x, (eIn x).length + 1 ≤ 10 * L x := fun x => by
    dsimp only [eIn, L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hE : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    rw [pairBitEnc_length natEnc]; dsimp only [D, M] at h1 hE ⊢; clear * - h1 hE; omega
  have hV : ValidTL eIn (fun x => 10 * T x) (fun x => 10 * L x) := fun x => by
    refine ⟨hEnc x, ?_⟩
    have hD : 1 ≤ D x := by dsimp only [D]; omega
    have h := Nat.le_mul_of_pos_left (D x * M x + (natEnc x.1).length) hD
    dsimp only [T, L]; clear * - h; omega
  have hW₁ := isLin_fst natEnc polyEnc
  have hXs := isLin_snd natEnc polyEnc
  have hU := isLin_comp hXs (isLin_tmListHeadD natEnc 0 rfl)
  have hTail := isLin_comp hXs (isLin_tmListTail natEnc 0 rfl)
  have hLoop := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have htl : x.2.tail.length + 1 ≤ D x := by cases h : x.2 <;> simp [D, h]
      have hm : max (natEnc (x.2.headD 0)).length (maxBits x.2.tail) + 1 ≤ M x := by
        cases h : x.2 <;> simp [M, maxBits, natEnc_length_zero, h]
      have hDM : (x.2.tail.length + 1) * (max (natEnc (x.2.headD 0)).length (maxBits x.2.tail) + 1) ≤ D x * M x :=
        Nat.mul_le_mul htl hm
      have hmul := Nat.mul_le_mul htl (by clear * - hDM; omega :
        (x.2.tail.length + 1) * (max (natEnc (x.2.headD 0)).length (maxBits x.2.tail) + 1) + (natEnc x.1).length ≤
          D x * M x + (natEnc x.1).length)
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have htl : x.2.tail.length + 1 ≤ D x := by cases h : x.2 <;> simp [D, h]
      have hm : max (natEnc (x.2.headD 0)).length (maxBits x.2.tail) + 1 ≤ M x := by
        cases h : x.2 <;> simp [M, maxBits, natEnc_length_zero, h]
      have hDM := Nat.mul_le_mul htl hm
      dsimp only [D, M] at hDM ⊢; clear * - hDM; omega)
    (hasTS_of_isLin hV (isLin_pair (isLin_pair hW₁ hU) hTail)) hasTS_tmCheckStrictLtLoop
  unfold tmCheckStrictLt
  exact hasTS_mono 10 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hXs (isLin_tmListIsNil natEnc)))
        (hasTS_of_isLin hV (isLin_const eIn boolBitEnc true))
        (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp (isLin_pair hU hW₁) isLin_tmNatLt))
          hLoop (hasTS_of_isLin hV (isLin_const eIn boolBitEnc false)))))

/-- Compiled `TM2Spec` for `fVerifyDecoded R₃ W₁ xs` taking `((R₃, W₁), xs)`. -/
noncomputable def tmVerifyDecoded :
    TM2Spec (pairBitEnc nat2Enc polyEnc) polyEnc (fun x => fVerifyDecoded x.1.1 x.1.2 x.2) :=
  let eIn := pairBitEnc nat2Enc polyEnc
  let mRW := TM2Spec.fst nat2Enc polyEnc
  let mR₃ := TM2Spec.comp mRW (TM2Spec.fst natEnc natEnc)
  let mW₁ := TM2Spec.comp mRW (TM2Spec.snd natEnc natEnc)
  let mXs := TM2Spec.snd nat2Enc polyEnc
  let mLen := TM2Spec.comp mXs (tmListLen natEnc 0 rfl)
  let mChk := TM2Spec.comp (TM2Spec.pair mW₁ mXs) tmCheckStrictLt
  let mNil := tmListNil eIn natEnc
  let mFull :=
    TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mLen mR₃) tmNatLe)
      (TM2Spec.cond mChk mXs mNil) mNil
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmVerifyDecoded :
    HasTS
      (fun x : (ℕ × ℕ) × List ℕ =>
        let D := x.2.length + 1
        let M := maxBits x.2 + 1
        D * (D * M + (natEnc x.1.2).length) + (natEnc x.1.1).length)
      (fun x : (ℕ × ℕ) × List ℕ =>
        let D := x.2.length + 1
        let M := maxBits x.2 + 1
        D * M + (natEnc x.1.2).length + (natEnc x.1.1).length)
      tmVerifyDecoded := by
  let eIn := pairBitEnc nat2Enc polyEnc
  let D : (ℕ × ℕ) × List ℕ → ℕ := fun x => x.2.length + 1
  let M : (ℕ × ℕ) × List ℕ → ℕ := fun x => maxBits x.2 + 1
  let T : (ℕ × ℕ) × List ℕ → ℕ := fun x => D x * (D x * M x + (natEnc x.1.2).length) + (natEnc x.1.1).length
  let L : (ℕ × ℕ) × List ℕ → ℕ := fun x => D x * M x + (natEnc x.1.2).length + (natEnc x.1.1).length
  have hEnc : ∀ x, (eIn x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [eIn, L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hE : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    rw [pairBitEnc_length nat2Enc, nat2Enc_len]; dsimp only [D, M] at h1 hE ⊢; clear * - h1 hE; omega
  have hV : ValidTL eIn (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEnc x, ?_⟩
    have hD : 1 ≤ D x := by dsimp only [D]; omega
    have h := Nat.le_mul_of_pos_left (D x * M x + (natEnc x.1.2).length) hD
    dsimp only [T, L]; clear * - h; omega
  have hRW := isLin_fst nat2Enc polyEnc
  have hR₃ := isLin_comp hRW (isLin_fst natEnc natEnc)
  have hW₁ := isLin_comp hRW (isLin_snd natEnc natEnc)
  have hXs := isLin_snd nat2Enc polyEnc
  have hLen := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hE : (listBitEnc natEnc x.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [polyEnc] at h; clear * - h h1; omega
      have hmul : (x.2.length + 1) * ((listBitEnc natEnc x.2).length + 1) ≤ 3 * (D x * (D x * M x)) := by
        calc _ ≤ D x * (3 * (D x * M x)) := Nat.mul_le_mul (by dsimp only [D]; omega) hE
          _ = 3 * (D x * (D x * M x)) := by ring
      have hle : D x * (D x * M x) ≤ D x * (D x * M x + (natEnc x.1.2).length) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [D, M] at hmul hle ⊢; clear * - hmul hle; omega)
    (fun x => by
      have h := hEnc x; dsimp only [eIn] at h; rw [pairBitEnc_length nat2Enc] at h
      dsimp only [polyEnc] at h ⊢; omega)
    (hasTS_of_isLin hV hXs) (hasTS_tmListLen natEnc 0 rfl)
  have hChk := hasTS_comp_gen hV 1
    (fun x => by dsimp only [T, D, M]; omega)
    (fun x => by dsimp only [L, D, M]; omega)
    (hasTS_of_isLin hV (isLin_pair hW₁ hXs)) hasTS_tmCheckStrictLt
  have hNil := hasTS_of_isLin hV (isLin_tmListNil eIn natEnc)
  unfold tmVerifyDecoded
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_comp_lin hV (hasTS_pair hV hLen (hasTS_of_isLin hV hR₃)) isLin_tmNatLe)
        (hasTS_cond hV hChk (hasTS_of_isLin hV hXs) hNil) hNil))

/-! ### 6.5 Top-Level Decoder (`syndromeDecode`, `tmSyndromeDecode`) & Exported Theorems -/

/-- Stage 1b: Given `(((R₂, R₃), (W₁, P)), S)`, compute the monic reciprocal locator `H` (or `[]` if `S = []`). -/
private def fDecodeToHAfterS (y : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) : List ℕ :=
  if y.2.isEmpty then []
  else fLocatorToMonicRev y.1.1.1 y.1.1.2 y.1.2.2 (fSugiyamaLocator y.1.1.1 y.1.1.2 y.1.2.2 y.2)

/-- Stage 1: Given `(((R₂, R₃), (W₁, P)), zWords)`, build the syndrome polynomial `S` and compute
the monic reciprocal locator `H` of degree `≤ R₃` (or `[]` on zero syndrome / failure). -/
def fDecodeToH (x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) : List ℕ :=
  fDecodeToHAfterS (x.1, fBuildSyndromePoly x.1.1.2 x.1.2.2 x.2)

/-- Stage 2: Given `(((R₂, R₃), (W₁, P)), H)`, run deterministic trace-splitting over `𝔽₂[x]/(P)`,
extract roots in `{0, ..., W₁ - 1}`, sort ascending via `mergeSortNat`, and certify `≤ R₃` & `< W₁`. -/
def fDecodeFromH (y : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) : List ℕ :=
  if y.2.isEmpty then []
  else fVerifyDecoded y.1.1.2 y.1.2.1 (mergeSortNat (fExtractRoots y.1.2.1 (fTraceSplit y.2 y.1.1.1 y.1.2.2)))

/-- **Top-Level Table-Free Characteristic-Two Syndrome Decoder (Lemma 10, `Paper/main.tex` Section 6.1)**:
Given `(((R₂, R₃), (W₁, P)), zWords)`, recovers the ascending list of error positions in `{0, ..., W₁ - 1}`
of length `≤ R₃` using Sugiyama EEA + monic reciprocal + deterministic trace-splitting + merge sort,
with NO `O(W₁)` Chien search loop. -/
def syndromeDecode (x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) : List ℕ :=
  fDecodeFromH (x.1, fDecodeToH x)

lemma fDecodeToH_bounds (x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) :
    (fDecodeToH x).length ≤ x.1.1.2 + 1 ∧
    maxBits (fDecodeToH x) ≤ (natEnc x.1.2.2).length := by
  unfold fDecodeToH fDecodeToHAfterS
  dsimp only
  split_ifs
  · simp [maxBits]
  · have hb := fLocatorToMonicRev_bounds x.1.1.1 x.1.1.2 x.1.2.2
      (fSugiyamaLocator x.1.1.1 x.1.1.2 x.1.2.2 (fBuildSyndromePoly x.1.1.2 x.1.2.2 x.2))
    refine ⟨?_, hb.2.2.1⟩
    rcases hb.2.1 with h0 | ⟨_, hle⟩
    · rw [h0]; simp
    · exact hle

private noncomputable def tmDecodeToHAfterS :
    TM2Spec (pairBitEnc nat4Enc polyEnc) polyEnc fDecodeToHAfterS :=
  let eIn := pairBitEnc nat4Enc polyEnc
  let mP4 := TM2Spec.fst nat4Enc polyEnc
  let mR23 := TM2Spec.comp mP4 (TM2Spec.fst nat2Enc nat2Enc)
  let mWP := TM2Spec.comp mP4 (TM2Spec.snd nat2Enc nat2Enc)
  let mR₂ := TM2Spec.comp mR23 (TM2Spec.fst natEnc natEnc)
  let mR₃ := TM2Spec.comp mR23 (TM2Spec.snd natEnc natEnc)
  let mP := TM2Spec.comp mWP (TM2Spec.snd natEnc natEnc)
  let mCfg := TM2Spec.pair (TM2Spec.pair mR₂ mP) mR₃
  let mS := TM2Spec.snd nat4Enc polyEnc
  let mL := TM2Spec.comp (TM2Spec.pair mCfg mS) tmSugiyamaLocator
  let mH := TM2Spec.comp (TM2Spec.pair mCfg mL) tmLocatorToMonicRev
  let mFull := TM2Spec.cond (TM2Spec.comp mS (tmListIsNil natEnc)) (tmListNil eIn natEnc) mH
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmDecodeToHAfterS :
    HasTS
      (fun y : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ =>
        let D := y.1.1.2 + y.2.length + 1
        let M := maxBits y.2 + (natEnc y.1.2.2).length + 1
        (y.1.1.2 + 1) * ((y.1.1.1 + 1) * (M ^ 2 + (natEnc y.1.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M) +
          (natEnc y.1.1.2).length + (natEnc y.1.2.1).length)
      (fun y : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ =>
        let D := y.1.1.2 + y.2.length + 1
        let M := maxBits y.2 + (natEnc y.1.2.2).length + 1
        D * M + (natEnc y.1.1.1).length + (natEnc y.1.1.2).length + (natEnc y.1.2.1).length)
      tmDecodeToHAfterS := by
  let eIn := pairBitEnc nat4Enc polyEnc
  let D : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun y => y.1.1.2 + y.2.length + 1
  let M : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun y => maxBits y.2 + (natEnc y.1.2.2).length + 1
  let T : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun y =>
    (y.1.1.2 + 1) * ((y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) + D y ^ 2 * M y ^ 2 + D y ^ 3 * M y) +
      (natEnc y.1.1.2).length + (natEnc y.1.2.1).length
  let L : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun y =>
    D y * M y + (natEnc y.1.1.1).length + (natEnc y.1.1.2).length + (natEnc y.1.2.1).length
  have hEnc : ∀ y, (eIn y).length + 1 ≤ 40 * L y := fun y => by
    dsimp only [eIn, L, D, M]
    have h1 : 1 ≤ D y * M y := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hS : (polyEnc y.2).length ≤ 2 * (D y * M y) := by
      calc _ ≤ y.2.length * (2 * M y) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D y * (2 * M y) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D y * M y) := by ring
    have hP : (natEnc y.1.2.2).length + 1 ≤ D y * M y :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length nat4Enc, nat4Enc_len]; dsimp only [D, M] at h1 hS hP ⊢; clear * - h1 hS hP; omega
  have hV : ValidTL eIn (fun y => 40 * T y) (fun y => 40 * L y) := fun y => by
    refine ⟨hEnc y, ?_⟩
    dsimp only [T, L]
    have h1 : D y * M y ≤ D y ^ 2 * M y ^ 2 :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
    have h2 : (natEnc y.1.1.1).length ≤ (y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) + D y ^ 2 * M y ^ 2 + D y ^ 3 * M y ≤
        (y.1.1.2 + 1) * ((y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) + D y ^ 2 * M y ^ 2 + D y ^ 3 * M y) :=
      Nat.le_mul_of_pos_left _ (by omega)
    clear * - h1 h2 h3; omega
  have hP4 := isLin_fst nat4Enc polyEnc
  have hR23 := isLin_comp hP4 (isLin_fst nat2Enc nat2Enc)
  have hWP := isLin_comp hP4 (isLin_snd nat2Enc nat2Enc)
  have hR₂ := isLin_comp hR23 (isLin_fst natEnc natEnc)
  have hR₃ := isLin_comp hR23 (isLin_snd natEnc natEnc)
  have hP := isLin_comp hWP (isLin_snd natEnc natEnc)
  have hCfg := isLin_pair (isLin_pair hR₂ hP) hR₃
  have hS := isLin_snd nat4Enc polyEnc
  have hL := hasTS_comp_gen hV 1
    (fun y => by dsimp only [T, D, M]; rw [Nat.add_comm y.2.length y.1.1.2]; omega)
    (fun y => by dsimp only [L, D, M]; rw [Nat.add_comm y.2.length y.1.1.2]; omega)
    (hasTS_of_isLin hV (isLin_pair hCfg hS)) hasTS_tmSugiyamaLocator
  have hH := hasTS_comp_gen hV 4
    (fun y => by
      dsimp only [T, D, M]
      have hLb := fSugiyamaLocator_bounds y.1.1.1 y.1.1.2 y.1.2.2 y.2
      set loc := fSugiyamaLocator y.1.1.1 y.1.1.2 y.1.2.2 y.2
      have hDl : loc.length + 1 ≤ 3 * D y := by dsimp only [D]; omega
      have hMl : maxBits loc + (natEnc y.1.2.2).length + 1 ≤ 2 * M y := by
        have := hLb.2.2.1; dsimp only [M]; omega
      have h1 : (y.1.1.1 + 1) * ((maxBits loc + (natEnc y.1.2.2).length + 1) ^ 2 + (natEnc y.1.1.1).length + 1) ≤
          4 * ((y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1)) := by
        have hsq : (maxBits loc + (natEnc y.1.2.2).length + 1) ^ 2 ≤ 4 * M y ^ 2 := by
          calc _ ≤ (2 * M y) ^ 2 := Nat.pow_le_pow_left hMl 2
            _ = 4 * M y ^ 2 := by ring
        calc _ ≤ (y.1.1.1 + 1) * (4 * (M y ^ 2 + (natEnc y.1.1.1).length + 1)) :=
              Nat.mul_le_mul_left _ (by clear * - hsq; omega)
          _ = 4 * ((y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1)) := by ring
      have h2 : (loc.length + 1) * (maxBits loc + (natEnc y.1.2.2).length + 1) ^ 2 ≤ 12 * (D y ^ 2 * M y ^ 2) := by
        have hDsq : D y ≤ D y ^ 2 := Nat.le_self_pow (by decide) _
        calc _ ≤ (3 * D y ^ 2) * (2 * M y) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hMl 2)
          _ = 12 * (D y ^ 2 * M y ^ 2) := by ring
      have h3 : (loc.length + 1) ^ 2 * (maxBits loc + (natEnc y.1.2.2).length + 1) ≤ 18 * (D y ^ 3 * M y) := by
        have hD3 : D y ^ 2 ≤ D y ^ 3 :=
          calc D y ^ 2 = D y ^ 2 * 1 := (mul_one _).symm
            _ ≤ D y ^ 2 * D y := Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
            _ = D y ^ 3 := by ring
        calc _ ≤ (3 * D y) ^ 2 * (2 * M y) := Nat.mul_le_mul (Nat.pow_le_pow_left hDl 2) hMl
          _ = 18 * (D y ^ 2 * M y) := by ring
          _ ≤ 18 * (D y ^ 3 * M y) := Nat.mul_le_mul_left 18 (Nat.mul_le_mul_right _ hD3)
      have hCore : (y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) + D y ^ 2 * M y ^ 2 + D y ^ 3 * M y ≤
          (y.1.1.2 + 1) * ((y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) + D y ^ 2 * M y ^ 2 + D y ^ 3 * M y) :=
        Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [loc, D, M] at h1 h2 h3 hCore ⊢; clear * - h1 h2 h3 hCore; omega)
    (fun y => by
      dsimp only [L, D, M]
      have hLb := fSugiyamaLocator_bounds y.1.1.1 y.1.1.2 y.1.2.2 y.2
      set loc := fSugiyamaLocator y.1.1.1 y.1.1.2 y.1.2.2 y.2
      have hDl : loc.length + 1 ≤ 3 * D y := by dsimp only [D]; omega
      have hMl : maxBits loc + (natEnc y.1.2.2).length + 1 ≤ 2 * M y := by
        have := hLb.2.2.1; dsimp only [M]; omega
      have hm : (loc.length + 1) * (maxBits loc + (natEnc y.1.2.2).length + 1) ≤ 6 * (D y * M y) := by
        calc _ ≤ (3 * D y) * (2 * M y) := Nat.mul_le_mul hDl hMl
          _ = 6 * (D y * M y) := by ring
      dsimp only [loc, D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hCfg) hL) hasTS_tmLocatorToMonicRev
  unfold tmDecodeToHAfterS
  exact hasTS_mono 40 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hS (isLin_tmListIsNil natEnc)))
        (hasTS_of_isLin hV (isLin_tmListNil eIn natEnc)) hH))

private noncomputable def tmDecodeToH :
    TM2Spec (pairBitEnc nat4Enc polyEnc) polyEnc fDecodeToH :=
  let mP4 := TM2Spec.fst nat4Enc polyEnc
  let mR₃ := TM2Spec.comp (TM2Spec.comp mP4 (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mP := TM2Spec.comp (TM2Spec.comp mP4 (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mZ := TM2Spec.snd nat4Enc polyEnc
  let mS := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR₃ mP) mZ) tmBuildSyndromePoly
  let mFull := TM2Spec.comp (TM2Spec.pair mP4 mS) tmDecodeToHAfterS
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmDecodeToH :
    HasTS
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ =>
        let D := x.1.1.2 + x.2.length + 1
        let M := maxBits x.2 + (natEnc x.1.2.2).length + 1
        (x.1.1.2 + 1) * ((x.1.1.1 + 1) * (M ^ 2 + (natEnc x.1.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M) +
          D * (M ^ 2 + D * M + (natEnc x.1.1.2).length) + (natEnc x.1.2.1).length)
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ =>
        let D := x.1.1.2 + x.2.length + 1
        let M := maxBits x.2 + (natEnc x.1.2.2).length + 1
        D * M + (natEnc x.1.1.1).length + (natEnc x.1.1.2).length + (natEnc x.1.2.1).length)
      tmDecodeToH := by
  let eIn := pairBitEnc nat4Enc polyEnc
  let D : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun x => x.1.1.2 + x.2.length + 1
  let M : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun x => maxBits x.2 + (natEnc x.1.2.2).length + 1
  let T : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun x =>
    (x.1.1.2 + 1) * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x) +
      D x * (M x ^ 2 + D x * M x + (natEnc x.1.1.2).length) + (natEnc x.1.2.1).length
  let L : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun x =>
    D x * M x + (natEnc x.1.1.1).length + (natEnc x.1.1.2).length + (natEnc x.1.2.1).length
  have hEnc : ∀ x, (eIn x).length + 1 ≤ 40 * L x := fun x => by
    dsimp only [eIn, L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hZ : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.2.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length nat4Enc, nat4Enc_len]; dsimp only [D, M] at h1 hZ hP ⊢; clear * - h1 hZ hP; omega
  have hV : ValidTL eIn (fun x => 40 * T x) (fun x => 40 * L x) := fun x => by
    refine ⟨hEnc x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
    have h2 : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x ≤
        (x.1.1.2 + 1) * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h4 : (natEnc x.1.1.2).length ≤ D x * (M x ^ 2 + D x * M x + (natEnc x.1.1.2).length) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    clear * - h1 h2 h3 h4; omega
  have hP4 := isLin_fst nat4Enc polyEnc
  have hR₃ := isLin_comp (isLin_comp hP4 (isLin_fst nat2Enc nat2Enc)) (isLin_snd natEnc natEnc)
  have hP := isLin_comp (isLin_comp hP4 (isLin_snd nat2Enc nat2Enc)) (isLin_snd natEnc natEnc)
  have hZ := isLin_snd nat4Enc polyEnc
  have hS := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : x.2.length + 1 ≤ D x := by dsimp only [D]; omega
      have h2 : (x.2.length + 1) * M x ≤ D x * M x := Nat.mul_le_mul_right _ h1
      have h3 := Nat.mul_le_mul h1 (by clear * - h2; omega :
        M x ^ 2 + (x.2.length + 1) * M x + (natEnc x.1.1.2).length ≤
          M x ^ 2 + D x * M x + (natEnc x.1.1.2).length)
      dsimp only [D, M] at h3 ⊢; clear * - h3; omega)
    (fun x => by
      dsimp only [L, D, M]
      have h := Nat.mul_le_mul_right (M x) (by dsimp only [D]; omega : x.2.length + 1 ≤ D x)
      dsimp only [D, M] at h ⊢; clear * - h; omega)
    (hasTS_of_isLin hV (isLin_pair (isLin_pair hR₃ hP) hZ)) hasTS_tmBuildSyndromePoly
  unfold tmDecodeToH
  exact hasTS_mono 40 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_comp_gen hV 4
        (fun x => by
          dsimp only [T, D, M]
          have hSb := fBuildSyndromePoly_bounds x.1.1.2 x.1.2.2 x.2
          set s := fBuildSyndromePoly x.1.1.2 x.1.2.2 x.2
          have hDs : x.1.1.2 + s.length + 1 ≤ D x := by dsimp only [D]; omega
          have hMs : maxBits s + (natEnc x.1.2.2).length + 1 ≤ 2 * M x := by dsimp only [M]; omega
          have h1 : (x.1.1.1 + 1) * ((maxBits s + (natEnc x.1.2.2).length + 1) ^ 2 + (natEnc x.1.1.1).length + 1) ≤
              4 * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1)) := by
            have hsq : (maxBits s + (natEnc x.1.2.2).length + 1) ^ 2 ≤ 4 * M x ^ 2 := by
              calc _ ≤ (2 * M x) ^ 2 := Nat.pow_le_pow_left hMs 2
                _ = 4 * M x ^ 2 := by ring
            calc _ ≤ (x.1.1.1 + 1) * (4 * (M x ^ 2 + (natEnc x.1.1.1).length + 1)) :=
                  Nat.mul_le_mul_left _ (by clear * - hsq; omega)
              _ = 4 * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1)) := by ring
          have h2 : (x.1.1.2 + s.length + 1) ^ 2 * (maxBits s + (natEnc x.1.2.2).length + 1) ^ 2 ≤
              4 * (D x ^ 2 * M x ^ 2) := by
            calc _ ≤ D x ^ 2 * (2 * M x) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hDs 2) (Nat.pow_le_pow_left hMs 2)
              _ = 4 * (D x ^ 2 * M x ^ 2) := by ring
          have h3 : (x.1.1.2 + s.length + 1) ^ 3 * (maxBits s + (natEnc x.1.2.2).length + 1) ≤
              2 * (D x ^ 3 * M x) := by
            calc _ ≤ D x ^ 3 * (2 * M x) := Nat.mul_le_mul (Nat.pow_le_pow_left hDs 3) hMs
              _ = 2 * (D x ^ 3 * M x) := by ring
          have hAll : (x.1.1.2 + 1) *
              ((x.1.1.1 + 1) * ((maxBits s + (natEnc x.1.2.2).length + 1) ^ 2 + (natEnc x.1.1.1).length + 1) +
                (x.1.1.2 + s.length + 1) ^ 2 * (maxBits s + (natEnc x.1.2.2).length + 1) ^ 2 +
                (x.1.1.2 + s.length + 1) ^ 3 * (maxBits s + (natEnc x.1.2.2).length + 1)) ≤
              4 * ((x.1.1.2 + 1) * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) +
                D x ^ 2 * M x ^ 2 + D x ^ 3 * M x)) := by
            calc _ ≤ (x.1.1.2 + 1) * (4 * ((x.1.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1.1).length + 1) +
                  D x ^ 2 * M x ^ 2 + D x ^ 3 * M x)) :=
                  Nat.mul_le_mul_left _ (by clear * - h1 h2 h3; omega)
              _ = _ := by ring
          have hR3 : (natEnc x.1.1.2).length ≤ D x * (M x ^ 2 + D x * M x + (natEnc x.1.1.2).length) :=
            le_trans (by omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
          dsimp only [s, D, M] at hAll hR3 ⊢; clear * - hAll hR3; omega)
        (fun x => by
          dsimp only [L, D, M]
          have hSb := fBuildSyndromePoly_bounds x.1.1.2 x.1.2.2 x.2
          set s := fBuildSyndromePoly x.1.1.2 x.1.2.2 x.2
          have hDs : x.1.1.2 + s.length + 1 ≤ D x := by dsimp only [D]; omega
          have hMs : maxBits s + (natEnc x.1.2.2).length + 1 ≤ 2 * M x := by dsimp only [M]; omega
          have hm : (x.1.1.2 + s.length + 1) * (maxBits s + (natEnc x.1.2.2).length + 1) ≤ 2 * (D x * M x) := by
            calc _ ≤ D x * (2 * M x) := Nat.mul_le_mul hDs hMs
              _ = 2 * (D x * M x) := by ring
          dsimp only [s, D, M] at hm ⊢; clear * - hm; omega)
        (hasTS_pair hV (hasTS_of_isLin hV hP4) hS) hasTS_tmDecodeToHAfterS))

private noncomputable def tmDecodeFromH :
    TM2Spec (pairBitEnc nat4Enc polyEnc) polyEnc fDecodeFromH :=
  let eIn := pairBitEnc nat4Enc polyEnc
  let mP4 := TM2Spec.fst nat4Enc polyEnc
  let mR23 := TM2Spec.comp mP4 (TM2Spec.fst nat2Enc nat2Enc)
  let mWP := TM2Spec.comp mP4 (TM2Spec.snd nat2Enc nat2Enc)
  let mR₂ := TM2Spec.comp mR23 (TM2Spec.fst natEnc natEnc)
  let mR₃ := TM2Spec.comp mR23 (TM2Spec.snd natEnc natEnc)
  let mW₁ := TM2Spec.comp mWP (TM2Spec.fst natEnc natEnc)
  let mP := TM2Spec.comp mWP (TM2Spec.snd natEnc natEnc)
  let mH := TM2Spec.snd nat4Enc polyEnc
  let mFs := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR₂ mP) mH) tmTraceSplit
  let mRaw := TM2Spec.comp (TM2Spec.pair mW₁ mFs) tmExtractRoots
  let mSorted := TM2Spec.comp mRaw tmMergeSortNat
  let mVer := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mR₃ mW₁) mSorted) tmVerifyDecoded
  let mFull := TM2Spec.cond (TM2Spec.comp mH (tmListIsNil natEnc)) (tmListNil eIn natEnc) mVer
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmDecodeFromH :
    HasTS
      (fun y : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ =>
        let K := y.2.length + 1
        let M := maxBits y.2 + (natEnc y.1.2.2).length + y.1.1.1 + 2
        (y.1.1.1 + 1) * K * (y.1.1.1 + K) *
          ((y.1.1.1 + 1) * (M ^ 2 + (natEnc y.1.1.1).length + 1) + K ^ 2 * M ^ 2 + K ^ 3 * M) +
          K * (natEnc y.1.2.1).length + (natEnc y.1.1.2).length)
      (fun y : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ =>
        let K := y.2.length + 1
        let M := maxBits y.2 + (natEnc y.1.2.2).length + y.1.1.1 + 2
        K * M + (natEnc y.1.1.1).length + (natEnc y.1.1.2).length + (natEnc y.1.2.1).length)
      tmDecodeFromH := by
  let eIn := pairBitEnc nat4Enc polyEnc
  let K : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun y => y.2.length + 1
  let M : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun y => maxBits y.2 + (natEnc y.1.2.2).length + y.1.1.1 + 2
  let T : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun y =>
    (y.1.1.1 + 1) * K y * (y.1.1.1 + K y) *
      ((y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) + K y ^ 2 * M y ^ 2 + K y ^ 3 * M y) +
      K y * (natEnc y.1.2.1).length + (natEnc y.1.1.2).length
  let L : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun y =>
    K y * M y + (natEnc y.1.1.1).length + (natEnc y.1.1.2).length + (natEnc y.1.2.1).length
  have hEnc : ∀ y, (eIn y).length + 1 ≤ 40 * L y := fun y => by
    dsimp only [eIn, L, K, M]
    have h1 : 1 ≤ K y * M y := Nat.mul_pos (by dsimp only [K]; omega) (by dsimp only [M]; omega)
    have hH : (polyEnc y.2).length ≤ 2 * (K y * M y) := by
      calc _ ≤ y.2.length * (2 * M y) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ K y * (2 * M y) := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
        _ = 2 * (K y * M y) := by ring
    have hP : (natEnc y.1.2.2).length + 1 ≤ K y * M y :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [K]; omega))
    rw [pairBitEnc_length nat4Enc, nat4Enc_len]; dsimp only [K, M] at h1 hH hP ⊢; clear * - h1 hH hP; omega
  have hV : ValidTL eIn (fun y => 40 * T y) (fun y => 40 * L y) := fun y => by
    refine ⟨hEnc y, ?_⟩
    dsimp only [T, L]
    have h1 : K y * M y ≤ K y ^ 2 * M y ^ 2 :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
    have h2 : (natEnc y.1.1.1).length ≤ (y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) + K y ^ 2 * M y ^ 2 + K y ^ 3 * M y ≤
        (y.1.1.1 + 1) * K y * (y.1.1.1 + K y) *
          ((y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) + K y ^ 2 * M y ^ 2 + K y ^ 3 * M y) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by omega) (by dsimp only [K]; omega)) (by dsimp only [K]; omega))
    have h4 : (natEnc y.1.2.1).length ≤ K y * (natEnc y.1.2.1).length :=
      Nat.le_mul_of_pos_left _ (by dsimp only [K]; omega)
    clear * - h1 h2 h3 h4; omega
  have hP4 := isLin_fst nat4Enc polyEnc
  have hR23 := isLin_comp hP4 (isLin_fst nat2Enc nat2Enc)
  have hWP := isLin_comp hP4 (isLin_snd nat2Enc nat2Enc)
  have hR₂ := isLin_comp hR23 (isLin_fst natEnc natEnc)
  have hR₃ := isLin_comp hR23 (isLin_snd natEnc natEnc)
  have hW₁ := isLin_comp hWP (isLin_fst natEnc natEnc)
  have hP := isLin_comp hWP (isLin_snd natEnc natEnc)
  have hH := isLin_snd nat4Enc polyEnc
  have hFs := hasTS_comp_gen hV 1
    (fun y => by dsimp only [T, K, M]; omega)
    (fun y => by dsimp only [L, K, M]; omega)
    (hasTS_of_isLin hV (isLin_pair (isLin_pair hR₂ hP) hH)) hasTS_tmTraceSplit
  have hK3M_le_T : ∀ y, K y * (K y ^ 2 * M y) ≤ T y := fun y => by
    dsimp only [T]
    have h1 : K y * (K y ^ 2 * M y) = K y ^ 3 * M y := by ring
    have h2 : K y ^ 3 * M y ≤
        (y.1.1.1 + 1) * K y * (y.1.1.1 + K y) *
          ((y.1.1.1 + 1) * (M y ^ 2 + (natEnc y.1.1.1).length + 1) + K y ^ 2 * M y ^ 2 + K y ^ 3 * M y) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (Nat.mul_pos (by omega) (by dsimp only [K]; omega)) (by dsimp only [K]; omega)))
    clear * - h1 h2; omega
  have hRaw := hasTS_comp_gen hV 2
    (fun y => by
      have hfb := fTraceSplit_bounds y.2 y.1.1.1 y.1.2.2
      set fs := fTraceSplit y.2 y.1.1.1 y.1.2.2
      have hKf : degWtSum fs + 1 ≤ K y := by dsimp only [K]; omega
      have hMf : maxListBits fs + 1 ≤ M y := by dsimp only [M]; omega
      have h1 : (degWtSum fs + 1) * ((degWtSum fs + 1) ^ 2 * (maxListBits fs + 1)) ≤ K y * (K y ^ 2 * M y) :=
        Nat.mul_le_mul hKf (Nat.mul_le_mul (Nat.pow_le_pow_left hKf 2) hMf)
      have h2 : (degWtSum fs + 1) * (natEnc y.1.2.1).length ≤ K y * (natEnc y.1.2.1).length :=
        Nat.mul_le_mul_right _ hKf
      have h3 := hK3M_le_T y
      have hexp : (degWtSum fs + 1) * ((degWtSum fs + 1) ^ 2 * (maxListBits fs + 1) + (natEnc y.1.2.1).length) =
          (degWtSum fs + 1) * ((degWtSum fs + 1) ^ 2 * (maxListBits fs + 1)) +
            (degWtSum fs + 1) * (natEnc y.1.2.1).length := by ring
      dsimp only [T, fs] at h1 h2 h3 hexp ⊢; clear * - h1 h2 h3 hexp; omega)
    (fun y => by
      have hfb := fTraceSplit_bounds y.2 y.1.1.1 y.1.2.2
      set fs := fTraceSplit y.2 y.1.1.1 y.1.2.2
      have hm : (degWtSum fs + 1) * (maxListBits fs + 1) ≤ K y * M y :=
        Nat.mul_le_mul (by dsimp only [K]; omega) (by dsimp only [M]; omega)
      dsimp only [L, fs] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hW₁) hFs) hasTS_tmExtractRoots
  have hSorted := hasTS_comp_gen hV 2
    (fun y => by
      have hfb := fTraceSplit_bounds y.2 y.1.1.1 y.1.2.2
      have heb := fExtractRoots_bounds y.1.2.1 (fTraceSplit y.2 y.1.1.1 y.1.2.2)
      set raw := fExtractRoots y.1.2.1 (fTraceSplit y.2 y.1.1.1 y.1.2.2)
      have hKr : raw.length + 1 ≤ K y := by dsimp only [K]; omega
      have hMr : maxBits raw + 1 ≤ M y := by dsimp only [M]; omega
      have h1 : (raw.length + 1) ^ 2 * (maxBits raw + 1) ≤ K y * (K y ^ 2 * M y) := by
        have hsq : K y ^ 2 ≤ K y * K y ^ 2 := Nat.le_mul_of_pos_left _ (by dsimp only [K]; omega)
        calc _ ≤ K y ^ 2 * M y := Nat.mul_le_mul (Nat.pow_le_pow_left hKr 2) hMr
          _ ≤ (K y * K y ^ 2) * M y := Nat.mul_le_mul_right _ hsq
          _ = K y * (K y ^ 2 * M y) := by ring
      have h2 := hK3M_le_T y
      dsimp only [raw] at h1 ⊢; clear * - h1 h2; omega)
    (fun y => by
      have hfb := fTraceSplit_bounds y.2 y.1.1.1 y.1.2.2
      have heb := fExtractRoots_bounds y.1.2.1 (fTraceSplit y.2 y.1.1.1 y.1.2.2)
      set raw := fExtractRoots y.1.2.1 (fTraceSplit y.2 y.1.1.1 y.1.2.2)
      have hm : (raw.length + 1) * (maxBits raw + 1) ≤ K y * M y :=
        Nat.mul_le_mul (by dsimp only [K]; omega) (by dsimp only [M]; omega)
      dsimp only [L, raw] at hm ⊢; clear * - hm; omega)
    hRaw hasTS_tmMergeSortNat
  have hVer := hasTS_comp_gen hV 2
    (fun y => by
      have hfb := fTraceSplit_bounds y.2 y.1.1.1 y.1.2.2
      have heb := fExtractRoots_bounds y.1.2.1 (fTraceSplit y.2 y.1.1.1 y.1.2.2)
      set raw := fExtractRoots y.1.2.1 (fTraceSplit y.2 y.1.1.1 y.1.2.2)
      set s := mergeSortNat raw
      have hsl : s.length = raw.length := (mergeSortNat_perm raw).length_eq
      have hsm : maxBits s = maxBits raw := maxBits_mergeSortNat raw
      have hKs : s.length + 1 ≤ K y := by dsimp only [K]; omega
      have hMs : maxBits s + 1 ≤ M y := by dsimp only [M]; omega
      have h1 : (s.length + 1) * ((s.length + 1) * (maxBits s + 1)) ≤ K y * (K y ^ 2 * M y) := by
        have hsq : K y ^ 2 ≤ K y * K y ^ 2 := Nat.le_mul_of_pos_left _ (by dsimp only [K]; omega)
        calc _ ≤ K y * (K y * M y) := Nat.mul_le_mul hKs (Nat.mul_le_mul hKs hMs)
          _ = K y ^ 2 * M y := by ring
          _ ≤ (K y * K y ^ 2) * M y := Nat.mul_le_mul_right _ hsq
          _ = K y * (K y ^ 2 * M y) := by ring
      have h2 : (s.length + 1) * (natEnc y.1.2.1).length ≤ K y * (natEnc y.1.2.1).length :=
        Nat.mul_le_mul_right _ hKs
      have h3 := hK3M_le_T y
      have hexp : (s.length + 1) * ((s.length + 1) * (maxBits s + 1) + (natEnc y.1.2.1).length) =
          (s.length + 1) * ((s.length + 1) * (maxBits s + 1)) + (s.length + 1) * (natEnc y.1.2.1).length := by ring
      dsimp only [T, s, raw] at h1 h2 h3 hexp ⊢; clear * - h1 h2 h3 hexp; omega)
    (fun y => by
      have hfb := fTraceSplit_bounds y.2 y.1.1.1 y.1.2.2
      have heb := fExtractRoots_bounds y.1.2.1 (fTraceSplit y.2 y.1.1.1 y.1.2.2)
      set raw := fExtractRoots y.1.2.1 (fTraceSplit y.2 y.1.1.1 y.1.2.2)
      set s := mergeSortNat raw
      have hsl : s.length = raw.length := (mergeSortNat_perm raw).length_eq
      have hsm : maxBits s = maxBits raw := maxBits_mergeSortNat raw
      have hm : (s.length + 1) * (maxBits s + 1) ≤ K y * M y :=
        Nat.mul_le_mul (by dsimp only [K]; omega) (by dsimp only [M]; omega)
      dsimp only [L, s, raw] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV (isLin_pair hR₃ hW₁)) hSorted) hasTS_tmVerifyDecoded
  unfold tmDecodeFromH
  exact hasTS_mono 40 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hH (isLin_tmListIsNil natEnc)))
        (hasTS_of_isLin hV (isLin_tmListNil eIn natEnc)) hVer))

/-- **Compiled `TM2Spec` Table-Free Syndrome Decoder (Lemma 10)**:
Runs on Mathlib's `Turing.FinTM2`, taking `(((R₂, R₃), (W₁, P)), zWords)` encoded with
`pairBitEnc nat4Enc polyEnc` and outputting the sorted list of decoded error positions via `polyEnc`. -/
noncomputable def tmSyndromeDecode :
    TM2Spec (pairBitEnc nat4Enc polyEnc) polyEnc syndromeDecode :=
  let mFull := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst nat4Enc polyEnc) tmDecodeToH) tmDecodeFromH
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-! ### 6.6 Exported Correctness Theorems (Unconditional Bounds, Low-Weight Exactness & Certification) -/

/-- Unconditional output weight bound: `syndromeDecode` NEVER returns more than `R₃` positions. -/
theorem syndromeDecode_length_le (x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) :
    (syndromeDecode x).length ≤ x.1.1.2 := by
  unfold syndromeDecode fDecodeFromH
  split_ifs
  · simp
  · exact fVerifyDecoded_length_le _ _ _

/-- Unconditional range bound: every position returned by `syndromeDecode` is strictly `< W₁`. -/
theorem syndromeDecode_lt_W1 (x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) :
    ∀ u ∈ syndromeDecode x, u < x.1.2.1 := by
  unfold syndromeDecode fDecodeFromH
  split_ifs
  · intro _ h; cases h
  · exact fVerifyDecoded_lt _ _ _

/-- Unconditional strict-ascending order: `syndromeDecode` always returns a strictly sorted list
(hence duplicate-free). -/
theorem syndromeDecode_pairwise_lt (x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) :
    (syndromeDecode x).Pairwise (· < ·) := by
  unfold syndromeDecode fDecodeFromH
  split_ifs
  · exact List.Pairwise.nil
  · exact fVerifyDecoded_pairwise_lt _ _ _

/-- Zero-syndrome property: an all-zero syndrome word list always decodes to `[]`. -/
theorem syndromeDecode_zero_syndrome (R₂ R₃ W₁ P : ℕ) (zWords : List ℕ)
    (hz : ∀ w ∈ zWords, w = 0) :
    syndromeDecode (((R₂, R₃), (W₁, P)), zWords) = [] := by
  have hS0 : fBuildSyndromePoly R₃ P zWords = [] := (fBuildSyndromePoly_bounds R₃ P zWords).2.2.2.2 hz
  simp [syndromeDecode, fDecodeFromH, fDecodeToH, fDecodeToHAfterS, hS0]

/-- **Main Algebraic Exactness Theorem (Lemma 10, `Paper/main.tex` Section 6.1)**:
For any irreducible degree-`R₂` polynomial `P` over `𝔽₂` (`1 ≤ R₂`, `1 ≤ R₃`), block width
`W₁ ≤ 2 ^ R₂ - 1`, binary error vector `v : Fin W₁ → ZMod 2` of Hamming weight `binWt v ≤ R₃`,
and syndrome list `zWords` of length `2 * R₃` encoding `PrimeMTM.syndrome (u ↦ mkF P (u + 1)) v j`,
`syndromeDecode` recovers the **exact** sorted support of `v`. -/
theorem syndromeDecode_exact_of_low_weight {R₂ R₃ W₁ P : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂)
    (hR₂ : 1 ≤ R₂) (hR₃ : 1 ≤ R₃) (hW₁ : W₁ ≤ 2 ^ R₂ - 1)
    (v : Fin W₁ → ZMod 2) (hwt : PrimeMTM.binWt v ≤ R₃)
    (zWords : List ℕ) (hz_len : zWords.length = 2 * R₃)
    (hz_eq : let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
      ∀ j (hj : j < 2 * R₃), mkF P (zWords[j]'(by omega)) =
        PrimeMTM.syndrome (fun u : Fin W₁ => mkF P (u.val + 1)) v j) :
    let out := syndromeDecode (((R₂, R₃), (W₁, P)), zWords)
    out.toFinset = (PrimeMTM.binSupp v).image Fin.val ∧
    out.length = PrimeMTM.binWt v ∧
    ∀ u : Fin W₁, u.val ∈ out ↔ v u = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have _ : CharP (AdjoinRoot (natToPolyF2 P)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (natToPolyF2 P))).injective 2
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hPlen : (natEnc P).length = R₂ + 1 := natEnc_length_of_natDegree hP hdeg
  let ξ : Fin W₁ → AdjoinRoot (natToPolyF2 P) := fun u => mkF P (u.val + 1)
  have hpow_pos : 1 ≤ 2 ^ R₂ := Nat.one_le_pow R₂ 2 (by decide)
  have hξ_nz : ∀ u : Fin W₁, ξ u ≠ 0 := fun u =>
    mkF_ne_zero_of_lt hdeg (by omega) (by have := u.isLt; omega)
  have hξ_inj : Function.Injective ξ := fun u₁ u₂ heq => by
    have h1 := mkF_inj_of_lt hIrr hdeg (by have := u₁.isLt; omega) (by have := u₂.isLt; omega) heq
    exact Fin.ext (by omega)
  set S := fBuildSyndromePoly R₃ P zWords
  have hSb := fBuildSyndromePoly_bounds R₃ P zWords
  have hS_tr : PolyTrimmed S := hSb.2.1
  have hS_bd : PolyBounded R₂ S := maxBits_le_iff.mp (by have := hSb.2.2.2.1 hP; dsimp only [S]; omega)
  have hS_alg : polyOfList P S = syndromePoly ξ v (2 * R₃) :=
    polyOfList_fBuildSyndromePoly hIrr hz_len hz_eq
  by_cases hwt0 : PrimeMTM.binWt v = 0
  · have hsupp_empty : PrimeMTM.binSupp v = ∅ := Finset.card_eq_zero.mp hwt0
    have hv0 : ∀ u : Fin W₁, v u ≠ 1 := fun u hu => by
      have : u ∈ PrimeMTM.binSupp v := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      rw [hsupp_empty] at this; exact Finset.notMem_empty u this
    have hsyn0 : syndromePoly ξ v (2 * R₃) = 0 := by
      unfold syndromePoly PrimeMTM.syndrome
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : (∑ u : Fin W₁, if v u = 1 then ξ u ^ j else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => ite_eq_right_iff.mpr fun h => absurd h (hv0 u)
      simp [h0]
    rw [hsyn0] at hS_alg
    have hS_nil : S = [] := (polyOfList_eq_zero_iff_of_trimmed hdeg hS_tr hS_bd).mp hS_alg
    have hout : syndromeDecode (((R₂, R₃), (W₁, P)), zWords) = [] := by
      simp [syndromeDecode, fDecodeFromH, fDecodeToH, fDecodeToHAfterS, S, hS_nil]
    rw [hout]
    exact ⟨by simp [hsupp_empty], by simp [hwt0], fun u => by simp [hv0 u]⟩
  · have hwt_pos : 1 ≤ PrimeMTM.binWt v := Nat.pos_of_ne_zero hwt0
    have hS_ne : S ≠ [] := by
      intro hnil
      have hsyn0 : syndromePoly ξ v (2 * R₃) = 0 := by rw [← hS_alg, hnil]; rfl
      have hEq : ∀ j < 2 * R₃, PrimeMTM.syndrome ξ v j = PrimeMTM.syndrome ξ (fun _ => 0) j := by
        intro j hj
        have hc := congrArg (fun p : Polynomial (AdjoinRoot (natToPolyF2 P)) => p.coeff j) hsyn0
        rw [Polynomial.coeff_zero] at hc
        unfold syndromePoly at hc
        rw [Polynomial.finsetSum_coeff] at hc
        have hsum : ∑ k ∈ Finset.range (2 * R₃),
            (Polynomial.C (PrimeMTM.syndrome ξ v k) * Polynomial.X ^ k).coeff j =
            PrimeMTM.syndrome ξ v j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
          · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem
        rw [hsum] at hc
        have hzero : PrimeMTM.syndrome ξ (fun _ : Fin W₁ => (0 : ZMod 2)) j = 0 := by
          unfold PrimeMTM.syndrome; simp
        rw [hc, hzero]
      have hwt_z : PrimeMTM.binWt (fun _ : Fin W₁ => (0 : ZMod 2)) ≤ R₃ := by
        unfold PrimeMTM.binWt PrimeMTM.binSupp; simp
      have hv_eq := PrimeMTM.syndrome_inj_on_low_weight hξ_inj hwt hwt_z hEq
      have hsupp_eq : PrimeMTM.binSupp v = ∅ := by rw [hv_eq]; unfold PrimeMTM.binSupp; simp
      unfold PrimeMTM.binWt at hwt_pos; rw [hsupp_eq] at hwt_pos; simp at hwt_pos
    have hS_empty : S.isEmpty = false := by cases h : S with | nil => exact absurd h hS_ne | cons _ _ => rfl
    set L := fSugiyamaLocator R₂ R₃ P S
    set H := fLocatorToMonicRev R₂ R₃ P L
    have hS_len : S.length ≤ 2 * R₃ := le_trans hSb.1 (Nat.min_le_left _ _)
    have hH_spec := polyOfList_fLocatorToMonicRev_of_low_weight hIrr hdeg hR₂ hR₃ ξ hξ_inj hξ_nz v hwt_pos hwt
      hS_bd (le_trans (fPolyTrim_length_le S) hS_len) hS_alg
    rcases hH_spec with ⟨hH_eq, hH_tr, hH_bd, _, hH_len⟩
    have hH_ne : H ≠ [] := fun h0 => by dsimp only [H, L] at h0; rw [h0] at hH_len; simp at hH_len
    have hH_empty : H.isEmpty = false := by cases h : H with | nil => exact absurd h hH_ne | cons _ _ => rfl
    set rootSet : Finset (AdjoinRoot (natToPolyF2 P)) := (PrimeMTM.binSupp v).image ξ
    have hrootSet_ne : rootSet.Nonempty := by
      have : (PrimeMTM.binSupp v).Nonempty := Finset.card_pos.mp hwt_pos
      exact this.image ξ
    have hSplit := fTraceSplit_complete hIrr hdeg hR₂ hrootSet_ne hH_eq hH_tr hH_bd
    set fs := fTraceSplit H R₂ P
    rcases hSplit with ⟨hfs_lin, hfs_nodup, hfs_img, hfs_len⟩
    have hfs_range : ∀ f ∈ fs, ∃ c, f = [1, c] ∧ 1 ≤ c ∧ c ≤ W₁ := by
      intro f hf
      rcases hfs_lin f hf with ⟨c, hclt, rfl, hcmem⟩
      rcases Finset.mem_image.mp hcmem with ⟨u, _, hu_eq⟩
      have hcu : c = u.val + 1 :=
        mkF_inj_of_lt hIrr hdeg hclt (by have := u.isLt; omega) hu_eq.symm
      exact ⟨c, rfl, by omega, by have := u.isLt; omega⟩
    set raw := fExtractRoots W₁ fs
    have hraw_eq : raw = (fs.map (fun f => f.tail.headD 0 - 1)).reverse :=
      fExtractRoots_of_linear W₁ fs hfs_range
    have hraw_nodup : raw.Nodup := by
      rw [hraw_eq, List.nodup_reverse]
      have hmap_eq : fs.map (fun f => f.tail.headD 0 - 1) = (fs.map (fun f => f.tail.headD 0)).map (· - 1) := by
        rw [List.map_map]; rfl
      rw [hmap_eq]
      refine hfs_nodup.map_on ?_
      intro a ha b hb hab
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨fa, hfa, rfl⟩; rcases hb with ⟨fb, hfb, rfl⟩
      rcases hfs_range fa hfa with ⟨ca, rfl, hca1, _⟩
      rcases hfs_range fb hfb with ⟨cb, rfl, hcb1, _⟩
      simp only [List.tail_cons, List.headD_cons] at hab ⊢
      omega
    have hraw_toFinset : raw.toFinset = (PrimeMTM.binSupp v).image Fin.val := by
      ext m
      simp only [Finset.mem_image, List.mem_toFinset, hraw_eq, List.mem_reverse, List.mem_map]
      constructor
      · rintro ⟨f, hf, rfl⟩
        rcases hfs_lin f hf with ⟨c, hclt, rfl, hcmem⟩
        rcases Finset.mem_image.mp hcmem with ⟨u, hu, hu_eq⟩
        have hcu : c = u.val + 1 :=
          mkF_inj_of_lt hIrr hdeg hclt (by have := u.isLt; omega) hu_eq.symm
        exact ⟨u, hu, by simp [hcu]⟩
      · rintro ⟨u, hu, rfl⟩
        have hmem_img : ξ u ∈ (fs.map (fun f => f.tail.headD 0)).toFinset.image (mkF P) := by
          rw [hfs_img]; exact Finset.mem_image_of_mem ξ hu
        rcases Finset.mem_image.mp hmem_img with ⟨c, hc_mem, hc_eq⟩
        simp only [List.mem_toFinset, List.mem_map] at hc_mem
        rcases hc_mem with ⟨f, hf, rfl⟩
        rcases hfs_lin f hf with ⟨c', hc'lt, rfl, _⟩
        simp only [List.tail_cons, List.headD_cons] at hc_eq ⊢
        have hc'u : c' = u.val + 1 :=
          mkF_inj_of_lt hIrr hdeg hc'lt (by have := u.isLt; omega) hc_eq
        exact ⟨[1, c'], hf, by simp [hc'u]⟩
    set sorted := mergeSortNat raw
    have hperm : sorted.Perm raw := mergeSortNat_perm raw
    have hsorted_nodup : sorted.Nodup := hperm.nodup_iff.mpr hraw_nodup
    have hsorted_le : sorted.Pairwise (· ≤ ·) := mergeSortNat_sorted raw
    have hsorted_lt : sorted.Pairwise (· < ·) := by
      have haux : ∀ l : List ℕ, l.Nodup → l.Pairwise (· ≤ ·) → l.Pairwise (· < ·) := by
        intro l
        induction l with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons a as ih =>
          intro hnd hle
          rcases List.nodup_cons.mp hnd with ⟨ha_not, has_nd⟩
          rcases List.pairwise_cons.mp hle with ⟨ha_le, has_le⟩
          exact List.pairwise_cons.mpr ⟨fun b hb => lt_of_le_of_ne (ha_le b hb) (fun heq => ha_not (heq ▸ hb)),
            ih has_nd has_le⟩
      exact haux sorted hsorted_nodup hsorted_le
    have hsorted_toFinset : sorted.toFinset = (PrimeMTM.binSupp v).image Fin.val := by
      rw [← hraw_toFinset]; ext x; simp [hperm.mem_iff]
    have hsorted_len : sorted.length = PrimeMTM.binWt v := by
      rw [hperm.length_eq, hraw_eq, List.length_reverse, List.length_map, hfs_len]
      exact Finset.card_image_of_injective _ hξ_inj
    have hsorted_ltW : ∀ m ∈ sorted, m < W₁ := fun m hm => by
      have : m ∈ (PrimeMTM.binSupp v).image Fin.val := by rw [← hsorted_toFinset]; exact List.mem_toFinset.mpr hm
      rcases Finset.mem_image.mp this with ⟨u, _, rfl⟩
      exact u.isLt
    have hout_eq : syndromeDecode (((R₂, R₃), (W₁, P)), zWords) = sorted := by
      have htoH : fDecodeToH (((R₂, R₃), (W₁, P)), zWords) = H := by
        simp [fDecodeToH, fDecodeToHAfterS, S, hS_empty, L, H]
      dsimp only [syndromeDecode]
      rw [htoH]
      dsimp only [fDecodeFromH]
      simp only [hH_empty, Bool.false_eq_true, ↓reduceIte]
      exact fVerifyDecoded_eq_self (by dsimp only [sorted, raw, fs] at hsorted_len; omega) hsorted_lt hsorted_ltW
    rw [hout_eq]
    refine ⟨hsorted_toFinset, hsorted_len, fun u => ?_⟩
    rw [← List.mem_toFinset, hsorted_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hwu⟩
      have heq : w = u := Fin.ext hwu
      subst heq
      exact (Finset.mem_filter.mp hw).2
    · intro hu
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩

/-- **Direct Discharge of One-Sided Weight Certification (Section 6.3, Eq. (6.6))**:
Applying `syndromeDecode` across `q` subblocks directly satisfies both hypotheses of
`PrimeMTM.one_sided_weight_certification`, certifying exact subblock-wise recovery from total weight alone. -/
theorem syndromeDecode_one_sided_weight_certification {q R₂ R₃ W₁ P : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂)
    (hR₂ : 1 ≤ R₂) (hR₃ : 1 ≤ R₃) (hW₁ : W₁ ≤ 2 ^ R₂ - 1)
    (v : Fin q → Fin W₁ → ZMod 2) (zWords : Fin q → List ℕ)
    (hz_len : ∀ i, (zWords i).length = 2 * R₃)
    (hz_eq : let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
      ∀ i j (hj : j < 2 * R₃), mkF P ((zWords i)[j]'(by rw [hz_len i]; exact hj)) =
        PrimeMTM.syndrome (fun u : Fin W₁ => mkF P (u.val + 1)) (v i) j) :
    let T : Fin q → Finset ℕ := fun i => (PrimeMTM.binSupp (v i)).image Fin.val
    let U : Fin q → Finset ℕ := fun i => (syndromeDecode (((R₂, R₃), (W₁, P)), zWords i)).toFinset
    (∑ i, (U i).card ≤ ∑ i, (T i).card) ∧
      ((∑ i, (U i).card = ∑ i, (T i).card) ↔ ∀ i, (T i).card ≤ R₃ ∧ U i = T i) := by
  let T : Fin q → Finset ℕ := fun i => (PrimeMTM.binSupp (v i)).image Fin.val
  let U : Fin q → Finset ℕ := fun i => (syndromeDecode (((R₂, R₃), (W₁, P)), zWords i)).toFinset
  have hT_card : ∀ i, (T i).card = PrimeMTM.binWt (v i) := fun i =>
    Finset.card_image_of_injective _ Fin.val_injective
  refine PrimeMTM.one_sided_weight_certification T U ?_ ?_
  · intro i hTi
    rw [hT_card i] at hTi
    exact (syndromeDecode_exact_of_low_weight hIrr hdeg hR₂ hR₃ hW₁ (v i) hTi (zWords i) (hz_len i) (hz_eq i)).1
  · intro i
    exact le_trans (List.toFinset_card_le _) (syndromeDecode_length_le _)

/-! ### 6.7 Exported Time & Space Complexity Theorems (Lemma 10: `poly(R₂, R₃)` Time, `O(R₂ R₃)` Space, ZERO `W₁` Factor!) -/

private lemma hasTS_tmSyndromeDecode :
    HasTS
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ =>
        let D := x.1.1.2 + x.2.length + 1
        let K := x.1.1.2 + 2
        let M₁ := maxBits x.2 + (natEnc x.1.2.2).length + 1
        let M₂ := 2 * (natEnc x.1.2.2).length + x.1.1.1 + 2
        (x.1.1.2 + 1) * ((x.1.1.1 + 1) * (M₁ ^ 2 + (natEnc x.1.1.1).length + 1) + D ^ 2 * M₁ ^ 2 + D ^ 3 * M₁) +
          D * (M₁ ^ 2 + D * M₁ + (natEnc x.1.1.2).length) +
          (x.1.1.1 + 1) * K * (x.1.1.1 + K) *
            ((x.1.1.1 + 1) * (M₂ ^ 2 + (natEnc x.1.1.1).length + 1) + K ^ 2 * M₂ ^ 2 + K ^ 3 * M₂) +
          K * (natEnc x.1.2.1).length)
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ =>
        let D := x.1.1.2 + x.2.length + 1
        let K := x.1.1.2 + 2
        let M₁ := maxBits x.2 + (natEnc x.1.2.2).length + 1
        let M₂ := 2 * (natEnc x.1.2.2).length + x.1.1.1 + 2
        D * M₁ + K * M₂ + (natEnc x.1.1.1).length + (natEnc x.1.1.2).length + (natEnc x.1.2.1).length)
      tmSyndromeDecode := by
  let eIn := pairBitEnc nat4Enc polyEnc
  let D : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun x => x.1.1.2 + x.2.length + 1
  let K : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun x => x.1.1.2 + 2
  let M₁ : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun x => maxBits x.2 + (natEnc x.1.2.2).length + 1
  let M₂ : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun x => 2 * (natEnc x.1.2.2).length + x.1.1.1 + 2
  let T : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun x =>
    (x.1.1.2 + 1) * ((x.1.1.1 + 1) * (M₁ x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M₁ x ^ 2 + D x ^ 3 * M₁ x) +
      D x * (M₁ x ^ 2 + D x * M₁ x + (natEnc x.1.1.2).length) +
      (x.1.1.1 + 1) * K x * (x.1.1.1 + K x) *
        ((x.1.1.1 + 1) * (M₂ x ^ 2 + (natEnc x.1.1.1).length + 1) + K x ^ 2 * M₂ x ^ 2 + K x ^ 3 * M₂ x) +
      K x * (natEnc x.1.2.1).length
  let L : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ → ℕ := fun x =>
    D x * M₁ x + K x * M₂ x + (natEnc x.1.1.1).length + (natEnc x.1.1.2).length + (natEnc x.1.2.1).length
  have hEnc : ∀ x, (eIn x).length + 1 ≤ 40 * L x := fun x => by
    dsimp only [eIn, L, D, M₁]
    have h1 : 1 ≤ D x * M₁ x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M₁]; omega)
    have hZ : (polyEnc x.2).length ≤ 2 * (D x * M₁ x) := by
      calc _ ≤ x.2.length * (2 * M₁ x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M₁]; omega))
        _ ≤ D x * (2 * M₁ x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M₁ x) := by ring
    have hP : (natEnc x.1.2.2).length + 1 ≤ D x * M₁ x :=
      le_trans (by dsimp only [M₁]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length nat4Enc, nat4Enc_len]; dsimp only [D, M₁] at h1 hZ hP ⊢; clear * - h1 hZ hP; omega
  have hV : ValidTL eIn (fun x => 40 * T x) (fun x => 40 * L x) := fun x => by
    refine ⟨hEnc x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M₁ x ≤ D x ^ 2 * M₁ x ^ 2 :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
    have h2 : (natEnc x.1.1.1).length ≤ (x.1.1.1 + 1) * (M₁ x ^ 2 + (natEnc x.1.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (x.1.1.1 + 1) * (M₁ x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M₁ x ^ 2 + D x ^ 3 * M₁ x ≤
        (x.1.1.2 + 1) * ((x.1.1.1 + 1) * (M₁ x ^ 2 + (natEnc x.1.1.1).length + 1) + D x ^ 2 * M₁ x ^ 2 + D x ^ 3 * M₁ x) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h4 : K x * M₂ x ≤ K x ^ 2 * M₂ x ^ 2 :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
    have h5 : K x ^ 2 * M₂ x ^ 2 ≤
        (x.1.1.1 + 1) * K x * (x.1.1.1 + K x) *
          ((x.1.1.1 + 1) * (M₂ x ^ 2 + (natEnc x.1.1.1).length + 1) + K x ^ 2 * M₂ x ^ 2 + K x ^ 3 * M₂ x) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (Nat.mul_pos (by omega) (by dsimp only [K]; omega)) (by dsimp only [K]; omega)))
    have h6 : (natEnc x.1.1.2).length ≤ D x * (M₁ x ^ 2 + D x * M₁ x + (natEnc x.1.1.2).length) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    have h7 : (natEnc x.1.2.1).length ≤ K x * (natEnc x.1.2.1).length :=
      Nat.le_mul_of_pos_left _ (by dsimp only [K]; omega)
    clear * - h1 h2 h3 h4 h5 h6 h7; omega
  have hToH : HasTS (fun x => 40 * T x) (fun x => 40 * L x) tmDecodeToH :=
    hasTS_mono 1
      (fun x => by
        dsimp only [T, D, K, M₁]
        have h : (natEnc x.1.2.1).length ≤ K x * (natEnc x.1.2.1).length :=
          Nat.le_mul_of_pos_left _ (by dsimp only [K]; omega)
        dsimp only [K] at h ⊢; clear * - h; omega)
      (fun x => by dsimp only [L, D, M₁]; omega)
      hasTS_tmDecodeToH
  unfold tmSyndromeDecode
  exact hasTS_mono 40 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _
      (hasTS_comp_gen hV 1
        (fun x => by
          dsimp only [T, D, K, M₁, M₂]
          rcases fDecodeToH_bounds x with ⟨hHL, hHM⟩
          set H := fDecodeToH x
          have hKh : H.length + 1 ≤ K x := by dsimp only [K]; omega
          have hMh : maxBits H + (natEnc x.1.2.2).length + x.1.1.1 + 2 ≤ M₂ x := by dsimp only [M₂]; omega
          have h1 : (x.1.1.1 + 1) * ((maxBits H + (natEnc x.1.2.2).length + x.1.1.1 + 2) ^ 2 + (natEnc x.1.1.1).length + 1) ≤
              (x.1.1.1 + 1) * (M₂ x ^ 2 + (natEnc x.1.1.1).length + 1) :=
            Nat.mul_le_mul_left _ (by have := Nat.pow_le_pow_left hMh 2; omega)
          have h2 : (H.length + 1) ^ 2 * (maxBits H + (natEnc x.1.2.2).length + x.1.1.1 + 2) ^ 2 ≤
              K x ^ 2 * M₂ x ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hKh 2) (Nat.pow_le_pow_left hMh 2)
          have h3 : (H.length + 1) ^ 3 * (maxBits H + (natEnc x.1.2.2).length + x.1.1.1 + 2) ≤
              K x ^ 3 * M₂ x := Nat.mul_le_mul (Nat.pow_le_pow_left hKh 3) hMh
          have hProd : (x.1.1.1 + 1) * (H.length + 1) * (x.1.1.1 + (H.length + 1)) *
              ((x.1.1.1 + 1) * ((maxBits H + (natEnc x.1.2.2).length + x.1.1.1 + 2) ^ 2 + (natEnc x.1.1.1).length + 1) +
                (H.length + 1) ^ 2 * (maxBits H + (natEnc x.1.2.2).length + x.1.1.1 + 2) ^ 2 +
                (H.length + 1) ^ 3 * (maxBits H + (natEnc x.1.2.2).length + x.1.1.1 + 2)) ≤
              (x.1.1.1 + 1) * K x * (x.1.1.1 + K x) *
                ((x.1.1.1 + 1) * (M₂ x ^ 2 + (natEnc x.1.1.1).length + 1) + K x ^ 2 * M₂ x ^ 2 + K x ^ 3 * M₂ x) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hKh) (by omega)) (by clear * - h1 h2 h3; omega)
          have hW : (H.length + 1) * (natEnc x.1.2.1).length ≤ K x * (natEnc x.1.2.1).length :=
            Nat.mul_le_mul_right _ hKh
          have hR3 : (natEnc x.1.1.2).length ≤ D x * (M₁ x ^ 2 + D x * M₁ x + (natEnc x.1.1.2).length) :=
            le_trans (by omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
          dsimp only [H, D, K, M₁, M₂] at hProd hW hR3 ⊢; clear * - hProd hW hR3; omega)
        (fun x => by
          dsimp only [L, K, M₂]
          rcases fDecodeToH_bounds x with ⟨hHL, hHM⟩
          set H := fDecodeToH x
          have hm : (H.length + 1) * (maxBits H + (natEnc x.1.2.2).length + x.1.1.1 + 2) ≤ K x * M₂ x :=
            Nat.mul_le_mul (by dsimp only [K]; omega) (by dsimp only [M₂]; omega)
          dsimp only [H, K, M₂] at hm ⊢; clear * - hm; omega)
        (hasTS_pair hV (hasTS_of_isLin hV (isLin_fst nat4Enc polyEnc)) hToH) hasTS_tmDecodeFromH))

/-- **Time Complexity of `tmSyndromeDecode` (Lemma 10)**:
On any valid subblock decoding instance (`zWords.length ≤ 2 * R₃`, field words `< 2^{R₂}`,
degree-`R₂` modulus `P`, and `W₁ < 2^{R₂}`), `tmSyndromeDecode` runs in `O((R₂ + R₃ + 1)^7)` bit steps —
completely polynomial in `(R₂, R₃)` with **ZERO linear `W₁` dependence**! -/
theorem tmSyndromeDecode_timeOf_le :
    ∃ C : ℕ, ∀ (R₂ R₃ W₁ P : ℕ) (zWords : List ℕ),
      zWords.length ≤ 2 * R₃ →
      maxBits zWords ≤ R₂ + 1 →
      (natEnc P).length ≤ R₂ + 1 →
      (natEnc W₁).length ≤ R₂ + 1 →
      tmSyndromeDecode.timeOf (((R₂, R₃), (W₁, P)), zWords) ≤ C * (R₂ + R₃ + 1) ^ 7 := by
  rcases hasTS_tmSyndromeDecode with ⟨C₀, hC₀⟩
  refine ⟨C₀ * 100000, fun R₂ R₃ W₁ P zWords hzl hzm hPl hWl => ?_⟩
  set N := R₂ + R₃ + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hpow_mono : ∀ a b : ℕ, a ≤ b → N ^ a ≤ N ^ b := fun a b hab => Nat.pow_le_pow_right hN1 hab
  have hD : R₃ + zWords.length + 1 ≤ 3 * N := by dsimp only [N]; omega
  have hK : R₃ + 2 ≤ 2 * N := by dsimp only [N]; omega
  have hM1 : maxBits zWords + (natEnc P).length + 1 ≤ 3 * N := by dsimp only [N]; omega
  have hM2 : 2 * (natEnc P).length + R₂ + 2 ≤ 4 * N := by dsimp only [N]; omega
  have hR2E : (natEnc R₂).length ≤ N := le_trans (natEnc_length_le_self R₂) (by dsimp only [N]; omega)
  have hR3E : (natEnc R₃).length ≤ N := le_trans (natEnc_length_le_self R₃) (by dsimp only [N]; omega)
  have hWE : (natEnc W₁).length ≤ N := by dsimp only [N]; omega
  set D := R₃ + zWords.length + 1
  set K := R₃ + 2
  set M₁ := maxBits zWords + (natEnc P).length + 1
  set M₂ := 2 * (natEnc P).length + R₂ + 2
  have hT1 : (R₃ + 1) * ((R₂ + 1) * (M₁ ^ 2 + (natEnc R₂).length + 1) + D ^ 2 * M₁ ^ 2 + D ^ 3 * M₁) ≤
      200 * N ^ 7 := by
    have ha : (R₂ + 1) * (M₁ ^ 2 + (natEnc R₂).length + 1) ≤ 11 * N ^ 3 := by
      have hsq : M₁ ^ 2 ≤ 9 * N ^ 2 := by
        calc M₁ ^ 2 ≤ (3 * N) ^ 2 := Nat.pow_le_pow_left hM1 2
          _ = 9 * N ^ 2 := by ring
      have hlin : (natEnc R₂).length + 1 ≤ 2 * N ^ 2 := by
        have := hpow_mono 1 2 (by decide); simp only [pow_one] at this; omega
      calc _ ≤ N * (11 * N ^ 2) := Nat.mul_le_mul (by dsimp only [N]; omega) (by clear * - hsq hlin; omega)
        _ = 11 * N ^ 3 := by ring
    have hb : D ^ 2 * M₁ ^ 2 ≤ 81 * N ^ 4 := by
      calc _ ≤ (3 * N) ^ 2 * (3 * N) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hM1 2)
        _ = 81 * N ^ 4 := by ring
    have hc : D ^ 3 * M₁ ≤ 81 * N ^ 4 := by
      calc _ ≤ (3 * N) ^ 3 * (3 * N) := Nat.mul_le_mul (Nat.pow_le_pow_left hD 3) hM1
        _ = 81 * N ^ 4 := by ring
    have h34 : N ^ 3 ≤ N ^ 4 := hpow_mono 3 4 (by decide)
    have h57 : N ^ 5 ≤ N ^ 7 := hpow_mono 5 7 (by decide)
    calc _ ≤ N * (173 * N ^ 4) := Nat.mul_le_mul (by dsimp only [N]; omega) (by clear * - ha hb hc h34; omega)
      _ = 173 * N ^ 5 := by ring
      _ ≤ 200 * N ^ 7 := by clear * - h57; omega
  have hT2 : D * (M₁ ^ 2 + D * M₁ + (natEnc R₃).length) ≤ 60 * N ^ 7 := by
    have ha : M₁ ^ 2 ≤ 9 * N ^ 2 := by
      calc _ ≤ (3 * N) ^ 2 := Nat.pow_le_pow_left hM1 2
        _ = 9 * N ^ 2 := by ring
    have hb : D * M₁ ≤ 9 * N ^ 2 := by
      calc _ ≤ (3 * N) * (3 * N) := Nat.mul_le_mul hD hM1
        _ = 9 * N ^ 2 := by ring
    have hc : (natEnc R₃).length ≤ N ^ 2 := le_trans hR3E (by have := hpow_mono 1 2 (by decide); simpa using this)
    have h37 : N ^ 3 ≤ N ^ 7 := hpow_mono 3 7 (by decide)
    calc _ ≤ (3 * N) * (19 * N ^ 2) := Nat.mul_le_mul hD (by clear * - ha hb hc; omega)
      _ = 57 * N ^ 3 := by ring
      _ ≤ 60 * N ^ 7 := by clear * - h37; omega
  have hT3 : (R₂ + 1) * K * (R₂ + K) *
      ((R₂ + 1) * (M₂ ^ 2 + (natEnc R₂).length + 1) + K ^ 2 * M₂ ^ 2 + K ^ 3 * M₂) ≤ 2000 * N ^ 7 := by
    have ha : (R₂ + 1) * (M₂ ^ 2 + (natEnc R₂).length + 1) ≤ 18 * N ^ 3 := by
      have hsq : M₂ ^ 2 ≤ 16 * N ^ 2 := by
        calc _ ≤ (4 * N) ^ 2 := Nat.pow_le_pow_left hM2 2
          _ = 16 * N ^ 2 := by ring
      have hlin : (natEnc R₂).length + 1 ≤ 2 * N ^ 2 := by
        have := hpow_mono 1 2 (by decide); simp only [pow_one] at this; omega
      calc _ ≤ N * (18 * N ^ 2) := Nat.mul_le_mul (by dsimp only [N]; omega) (by clear * - hsq hlin; omega)
        _ = 18 * N ^ 3 := by ring
    have hb : K ^ 2 * M₂ ^ 2 ≤ 64 * N ^ 4 := by
      calc _ ≤ (2 * N) ^ 2 * (4 * N) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hK 2) (Nat.pow_le_pow_left hM2 2)
        _ = 64 * N ^ 4 := by ring
    have hc : K ^ 3 * M₂ ≤ 32 * N ^ 4 := by
      calc _ ≤ (2 * N) ^ 3 * (4 * N) := Nat.mul_le_mul (Nat.pow_le_pow_left hK 3) hM2
        _ = 32 * N ^ 4 := by ring
    have h34 : N ^ 3 ≤ N ^ 4 := hpow_mono 3 4 (by decide)
    have hfront : (R₂ + 1) * K * (R₂ + K) ≤ 6 * N ^ 3 := by
      calc _ ≤ N * (2 * N) * (3 * N) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [N]; omega) hK) (by dsimp only [N]; omega)
        _ = 6 * N ^ 3 := by ring
    calc _ ≤ (6 * N ^ 3) * (114 * N ^ 4) := Nat.mul_le_mul hfront (by clear * - ha hb hc h34; omega)
      _ = 684 * N ^ 7 := by ring
      _ ≤ 2000 * N ^ 7 := by omega
  have hT4 : K * (natEnc W₁).length ≤ 2 * N ^ 7 := by
    have h27 : N ^ 2 ≤ N ^ 7 := hpow_mono 2 7 (by decide)
    calc _ ≤ (2 * N) * N := Nat.mul_le_mul hK hWE
      _ = 2 * N ^ 2 := by ring
      _ ≤ 2 * N ^ 7 := by clear * - h27; omega
  have ht := (hC₀ (((R₂, R₃), (W₁, P)), zWords)).1
  have htot :
      (R₃ + 1) * ((R₂ + 1) * (M₁ ^ 2 + (natEnc R₂).length + 1) + D ^ 2 * M₁ ^ 2 + D ^ 3 * M₁) +
        D * (M₁ ^ 2 + D * M₁ + (natEnc R₃).length) +
        (R₂ + 1) * K * (R₂ + K) *
          ((R₂ + 1) * (M₂ ^ 2 + (natEnc R₂).length + 1) + K ^ 2 * M₂ ^ 2 + K ^ 3 * M₂) +
        K * (natEnc W₁).length ≤ 100000 * N ^ 7 := by
    clear * - hT1 hT2 hT3 hT4; omega
  calc tmSyndromeDecode.timeOf (((R₂, R₃), (W₁, P)), zWords)
      ≤ C₀ * _ := ht
    _ ≤ C₀ * (100000 * N ^ 7) := Nat.mul_le_mul_left C₀ htot
    _ = C₀ * 100000 * N ^ 7 := by ring

/-- **Space Complexity of `tmSyndromeDecode` (Lemma 10)**:
On any valid subblock decoding instance (`zWords.length ≤ 2 * R₃`, field words `< 2^{R₂}`,
degree-`R₂` modulus `P`, and `W₁ < 2^{R₂}`), `tmSyndromeDecode` uses ONLY `O((R₂ + 1) * (R₃ + 1))`
peak total stack space — matching Lemma 10's `O(R₂ R₃)` working space with **ZERO `W₁` factor**! -/
theorem tmSyndromeDecode_spaceOf_le :
    ∃ C : ℕ, ∀ (R₂ R₃ W₁ P : ℕ) (zWords : List ℕ),
      zWords.length ≤ 2 * R₃ →
      maxBits zWords ≤ R₂ + 1 →
      (natEnc P).length ≤ R₂ + 1 →
      (natEnc W₁).length ≤ R₂ + 1 →
      tmSyndromeDecode.spaceOf (((R₂, R₃), (W₁, P)), zWords) ≤ C * ((R₂ + 1) * (R₃ + 1)) := by
  rcases hasTS_tmSyndromeDecode with ⟨C₀, hC₀⟩
  refine ⟨C₀ * 40, fun R₂ R₃ W₁ P zWords hzl hzm hPl hWl => ?_⟩
  have hD : R₃ + zWords.length + 1 ≤ 3 * (R₃ + 1) := by omega
  have hK : R₃ + 2 ≤ 2 * (R₃ + 1) := by omega
  have hM1 : maxBits zWords + (natEnc P).length + 1 ≤ 3 * (R₂ + 1) := by omega
  have hM2 : 2 * (natEnc P).length + R₂ + 2 ≤ 4 * (R₂ + 1) := by omega
  have h1 : (R₃ + zWords.length + 1) * (maxBits zWords + (natEnc P).length + 1) ≤ 9 * ((R₂ + 1) * (R₃ + 1)) := by
    calc _ ≤ (3 * (R₃ + 1)) * (3 * (R₂ + 1)) := Nat.mul_le_mul hD hM1
      _ = 9 * ((R₂ + 1) * (R₃ + 1)) := by ring
  have h2 : (R₃ + 2) * (2 * (natEnc P).length + R₂ + 2) ≤ 8 * ((R₂ + 1) * (R₃ + 1)) := by
    calc _ ≤ (2 * (R₃ + 1)) * (4 * (R₂ + 1)) := Nat.mul_le_mul hK hM2
      _ = 8 * ((R₂ + 1) * (R₃ + 1)) := by ring
  have hR2E : (natEnc R₂).length ≤ (R₂ + 1) * (R₃ + 1) :=
    le_trans (le_trans (natEnc_length_le_self R₂) (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  have hR3E : (natEnc R₃).length ≤ (R₂ + 1) * (R₃ + 1) :=
    le_trans (le_trans (natEnc_length_le_self R₃) (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
  have hWE : (natEnc W₁).length ≤ (R₂ + 1) * (R₃ + 1) :=
    le_trans hWl (Nat.le_mul_of_pos_right _ (by omega))
  have hs := (hC₀ (((R₂, R₃), (W₁, P)), zWords)).2.1
  have htot :
      (R₃ + zWords.length + 1) * (maxBits zWords + (natEnc P).length + 1) +
        (R₃ + 2) * (2 * (natEnc P).length + R₂ + 2) +
        (natEnc R₂).length + (natEnc R₃).length + (natEnc W₁).length ≤ 40 * ((R₂ + 1) * (R₃ + 1)) := by
    clear * - h1 h2 hR2E hR3E hWE; omega
  calc tmSyndromeDecode.spaceOf (((R₂, R₃), (W₁, P)), zWords)
      ≤ C₀ * _ := hs
    _ ≤ C₀ * (40 * ((R₂ + 1) * (R₃ + 1))) := Nat.mul_le_mul_left C₀ htot
    _ = C₀ * 40 * ((R₂ + 1) * (R₃ + 1)) := by ring

end SyndromeDecodeTop

end PrimeFinTM2.TM2.Repair
