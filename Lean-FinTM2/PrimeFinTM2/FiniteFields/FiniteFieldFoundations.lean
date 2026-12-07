import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import PrimeFinTM2.PrimalityTesting.AKSCorrectness

/-!
# Finite Field Pure-Math Foundations

Provides the unconditional algebraic theorems used by the finite-field machines of this module
and by the Bertrand prime search of `PrimeCounting`:
1. `exists_monic_irreducible_of_natDegree`: for every prime `p` and `R ≥ 1`, there exists a monic
   irreducible polynomial `P ∈ (ZMod p)[X]` of `natDegree = R`.
2. `rabin_irreducible_iff`: Rabin's deterministic irreducibility test for monic degree-`R`
   polynomials over `ZMod p` (covering both `K = F_{p_0}[u]/(P)` with `R = 4` and `F_{2^{R_2}}`
   with `p = 2, R = R_2`).
3. `adjoinRoot_card_eq`, `orderOf_eq_iff_prime_divisors`: exact multiplicative generator
   characterization in `K = (ZMod p)[X]/(P)` and primitive `m`-th root extraction for `m ∣ p^4 - 1`.
4. `prime_dvd_p4_sub_one_iff`: prime factors of `p^4 - 1` come from `p - 1`, `p + 1`, `p^2 + 1`.
5. `findBertrandPrime`: deterministic Bertrand prime search using `PrimalityTesting.aksCheck`.
-/

open Polynomial

namespace PrimeFinTM2.TM2.FiniteFields

/-! ### Elementary Divisibility Lemma for `p^d - 1 ∣ p^R - 1` -/

lemma pow_sub_one_dvd_pow_sub_one_of_dvd {p d R : ℕ} (hdR : d ∣ R) :
    p ^ d - 1 ∣ p ^ R - 1 := by
  rcases hdR with ⟨k, rfl⟩
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (p ^ d) 1 k

lemma dvd_of_pow_sub_one_dvd_pow_sub_one {p d R : ℕ} (hp : 2 ≤ p) (hd : 0 < d)
    (hdvd : p ^ d - 1 ∣ p ^ R - 1) : d ∣ R := by
  have hpd_gt1 : 1 < p ^ d := one_lt_pow₀ (by omega) (by omega)
  have hmod : p ^ R ≡ p ^ (R % d) [MOD (p ^ d - 1)] := by
    have hdiv : R = d * (R / d) + R % d := (Nat.div_add_mod R d).symm
    have hpd1 : p ^ d ≡ 1 [MOD (p ^ d - 1)] :=
      ((Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    simpa using (hpd1.pow (R / d)).mul_right (p ^ (R % d))
  have hR1 : p ^ R ≡ 1 [MOD (p ^ d - 1)] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow R p (by omega))).mpr hdvd).symm
  have hr1 : p ^ (R % d) ≡ 1 [MOD (p ^ d - 1)] := hmod.symm.trans hR1
  have hr_dvd : p ^ d - 1 ∣ p ^ (R % d) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow (R % d) p (by omega))).mp hr1.symm
  have hr_lt : R % d < d := Nat.mod_lt R hd
  have hpow_lt : p ^ (R % d) < p ^ d := Nat.pow_lt_pow_right (by omega) hr_lt
  have hsub_lt : p ^ (R % d) - 1 < p ^ d - 1 := by omega
  have hsub_zero : p ^ (R % d) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hr_dvd hsub_lt
  have hpow_le1 : p ^ (R % d) ≤ 1 := by omega
  have hrem0 : R % d = 0 := by
    by_contra hne
    have : 1 < p ^ (R % d) := one_lt_pow₀ (by omega) hne
    omega
  exact Nat.dvd_of_mod_eq_zero hrem0

/-! ### Existence of Monic Irreducible Polynomials over `ZMod p` -/

/-- For every prime `p` and every degree `R ≥ 1`, there exists a monic irreducible polynomial
`P ∈ (ZMod p)[X]` of `natDegree = R`. -/
theorem exists_monic_irreducible_of_natDegree (p : ℕ) [Fact p.Prime] {R : ℕ} (hR : 1 ≤ R) :
    ∃ P : Polynomial (ZMod p), P.Monic ∧ Irreducible P ∧ P.natDegree = R := by
  let L := GaloisField p R
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  let x : L := (g : L)
  have hx_int : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  refine ⟨minpoly (ZMod p) x, minpoly.monic hx_int, minpoly.irreducible hx_int, ?_⟩
  have htop : IntermediateField.adjoin (ZMod p) ({x} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    by_cases hy : y = 0
    · subst hy; exact zero_mem _
    · let uy : Lˣ := Units.mk0 y hy
      rcases hg uy with ⟨k, hk⟩
      have hy_eq : y = x ^ k := by
        have hcoe := congr_arg (fun u : Lˣ => (u : L)) hk
        simpa [uy, x] using hcoe.symm
      rw [hy_eq]
      exact zpow_mem (IntermediateField.subset_adjoin (ZMod p) _ (Set.mem_singleton x)) k
  have hfin : Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({x} : Set L)) =
      (minpoly (ZMod p) x).natDegree := IntermediateField.adjoin.finrank hx_int
  have hfin_top : Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({x} : Set L)) =
      Module.finrank (ZMod p) L := by
    rw [htop]
    exact (IntermediateField.topEquiv (F := ZMod p) (E := L)).toLinearEquiv.finrank_eq
  have hgal : Module.finrank (ZMod p) L = R := GaloisField.finrank p (by omega)
  omega

/-! ### Cardinality and Frobenius Endomorphism on `AdjoinRoot P` -/

lemma adjoinRoot_card_eq {p : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    Nat.card (AdjoinRoot P) = p ^ P.natDegree := by
  let pb := AdjoinRoot.powerBasis hP
  have heq : Nat.card (AdjoinRoot P) = Nat.card (Fin pb.dim → ZMod p) :=
    Nat.card_congr pb.basis.equivFun.toEquiv
  rw [heq, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card,
    AdjoinRoot.powerBasis_dim]

lemma frobenius_pow_algHom_fixed {p : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)}
    [CharP (AdjoinRoot P) p]
    {k : ℕ} (hroot : (AdjoinRoot.root P) ^ (p ^ k) = AdjoinRoot.root P) :
    ∀ x : AdjoinRoot P, x ^ (p ^ k) = x := by
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    rw [← AdjoinRoot.aeval_eq]
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add, add_pow_char_pow, ih₁, ih₂]
    | monomial n a =>
      rw [aeval_monomial, mul_pow, ← pow_mul, mul_comm n, pow_mul, hroot]
      congr 1
      have ha : ∀ j : ℕ, a ^ (p ^ j) = a := by
        intro j
        induction j with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [← map_pow, ha k]

lemma dvd_X_pow_sub_X_iff_root_pow {p : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)} {m : ℕ} :
    P ∣ (X ^ m - X) ↔ (AdjoinRoot.root P) ^ m = AdjoinRoot.root P := by
  rw [← sub_eq_zero]
  have heval : aeval (AdjoinRoot.root P) (X ^ m - X : Polynomial (ZMod p)) =
      (AdjoinRoot.root P) ^ m - AdjoinRoot.root P := by
    simp
  rw [← heval, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]

/-! ### General Rabin's Irreducibility Test over `ZMod p` -/

/-- **Rabin's Irreducibility Test (General Degree `R ≥ 1` over `ZMod p`)**:
A monic polynomial `P ∈ (ZMod p)[X]` of degree `R ≥ 1` is irreducible if and only if
1. `P ∣ (X^(p^R) - X)`, and
2. for every prime `ℓ ∣ R`, `IsCoprime (X^(p^(R / ℓ)) - X) P`. -/
theorem rabin_irreducible_iff {p : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)}
    (hMon : P.Monic) (hR : 1 ≤ P.natDegree) :
    Irreducible P ↔
      P ∣ (X ^ (p ^ P.natDegree) - X) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ P.natDegree → IsCoprime (X ^ (p ^ (P.natDegree / ℓ)) - X) P := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hP0 : P ≠ 0 := hMon.ne_zero
  set R := P.natDegree
  constructor
  · intro hIrr
    have _ : Fact (Irreducible P) := ⟨hIrr⟩
    have _ : CharP (AdjoinRoot P) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot P)).injective p
    have hcard_nat : Nat.card (AdjoinRoot P) = p ^ R := adjoinRoot_card_eq hP0
    have hfin_inst : Finite (AdjoinRoot P) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hcard_nat]
      exact pow_ne_zero R (Fact.out : p.Prime).ne_zero
    let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
    have hcard : Fintype.card (AdjoinRoot P) = p ^ R := by
      rw [← Nat.card_eq_fintype_card, hcard_nat]
    constructor
    · rw [dvd_X_pow_sub_X_iff_root_pow, ← hcard]
      exact FiniteField.pow_card (AdjoinRoot.root P)
    · intro ℓ hℓ hℓR
      by_contra hnotcop
      have hdvd : P ∣ (X ^ (p ^ (R / ℓ)) - X) := by
        let g := EuclideanDomain.gcd (X ^ (p ^ (R / ℓ)) - X) P
        have hgP : g ∣ P := EuclideanDomain.gcd_dvd_right _ _
        have hgX : g ∣ (X ^ (p ^ (R / ℓ)) - X) := EuclideanDomain.gcd_dvd_left _ _
        rcases hgP with ⟨b, hb⟩
        rcases hIrr.isUnit_or_isUnit hb with hgu | hbu
        · exfalso
          refine hnotcop ?_
          rw [← EuclideanDomain.gcd_isUnit_iff]
          exact hgu
        · exact (associated_of_dvd_dvd ⟨b, hb⟩ ⟨hbu.unit⁻¹.val, by
            calc g = g * (b * hbu.unit⁻¹.val) := by simp
              _ = P * hbu.unit⁻¹.val := by rw [← mul_assoc, ← hb]⟩).symm.dvd.trans hgX
      have hroot : (AdjoinRoot.root P) ^ (p ^ (R / ℓ)) = AdjoinRoot.root P :=
        dvd_X_pow_sub_X_iff_root_pow.mp hdvd
      have hall : ∀ x : AdjoinRoot P, x ^ (p ^ (R / ℓ)) = x :=
        frobenius_pow_algHom_fixed hroot
      let q : Polynomial (AdjoinRoot P) := X ^ (p ^ (R / ℓ)) - X
      have hq_deg : q.natDegree = p ^ (R / ℓ) := by
        have hgt : 1 < p ^ (R / ℓ) := by
          have hpos : 0 < R / ℓ := Nat.div_pos (Nat.le_of_dvd (by omega) hℓR) hℓ.pos
          exact one_lt_pow₀ (by omega) (by omega)
        have hlt : (X : Polynomial (AdjoinRoot P)).natDegree <
            (X ^ (p ^ (R / ℓ)) : Polynomial (AdjoinRoot P)).natDegree := by
          simp [hgt]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have hq0 : q ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hq_deg
        have := pow_pos (Fact.out : p.Prime).pos (R / ℓ)
        omega
      have hroots_sub : (Finset.univ : Finset (AdjoinRoot P)) ⊆ q.roots.toFinset := by
        intro x _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot.def]
        simp [q, hall x]
      have hcard_le : Fintype.card (AdjoinRoot P) ≤ q.roots.card := by
        calc Fintype.card (AdjoinRoot P) = (Finset.univ : Finset (AdjoinRoot P)).card := rfl
          _ ≤ q.roots.toFinset.card := Finset.card_le_card hroots_sub
          _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      have hle_deg : Fintype.card (AdjoinRoot P) ≤ p ^ (R / ℓ) :=
        hcard_le.trans (hq_deg ▸ Polynomial.card_roots' q)
      rw [hcard] at hle_deg
      have hdiv_lt : R / ℓ < R := Nat.div_lt_self (by omega) hℓ.one_lt
      have hpow_lt : p ^ (R / ℓ) < p ^ R := Nat.pow_lt_pow_right (by omega) hdiv_lt
      omega
  · rintro ⟨hdvdR, hcop⟩
    by_contra hnotirr
    -- Since `P` is monic of degree `R ≥ 1`, it is not a unit, so it has a proper irreducible factor `Q`.
    have hnotu : ¬ IsUnit P := by
      intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    -- Factor `P` into a non-trivial product `A * B`
    have hreducible : ∃ Q : Polynomial (ZMod p), Irreducible Q ∧ Q ∣ P ∧ 1 ≤ Q.natDegree ∧ Q.natDegree < R := by
      have hne_u : ∃ A B, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
        rw [irreducible_iff] at hnotirr
        push Not at hnotirr
        exact hnotirr hnotu
      rcases hne_u with ⟨A, B, hAB, hAu, hBu⟩
      have hA0 : A ≠ 0 := fun h => hP0 (by rw [hAB, h, zero_mul])
      have hB0 : B ≠ 0 := fun h => hP0 (by rw [hAB, h, mul_zero])
      have hAdeg : 1 ≤ A.natDegree := by
        by_contra h
        have h0 : A.natDegree = 0 := by omega
        exact hAu (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hA0, h0]; rfl))
      have hBdeg : 1 ≤ B.natDegree := by
        by_contra h
        have h0 : B.natDegree = 0 := by omega
        exact hBu (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hB0, h0]; rfl))
      have hsum : A.natDegree + B.natDegree = R := by
        rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB]
      obtain ⟨Q, hQirr, hQA⟩ := WfDvdMonoid.exists_irreducible_factor hAu hA0
      have hQP : Q ∣ P := hQA.trans ⟨B, hAB⟩
      have hQ0 : Q ≠ 0 := hQirr.ne_zero
      have hQdeg_pos : 1 ≤ Q.natDegree := by
        by_contra h
        have h0 : Q.natDegree = 0 := by omega
        exact hQirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hQ0, h0]; rfl))
      have hQdeg_le : Q.natDegree ≤ A.natDegree := Polynomial.natDegree_le_of_dvd hQA hA0
      exact ⟨Q, hQirr, hQP, hQdeg_pos, by omega⟩
    rcases hreducible with ⟨Q, hQirr, hQP, hd_pos, hd_lt⟩
    set d := Q.natDegree
    have _ : Fact (Irreducible Q) := ⟨hQirr⟩
    have _ : CharP (AdjoinRoot Q) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot Q)).injective p
    have hcard_nat : Nat.card (AdjoinRoot Q) = p ^ d := adjoinRoot_card_eq hQirr.ne_zero
    have hfin_inst : Finite (AdjoinRoot Q) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hcard_nat]
      exact pow_ne_zero d (Fact.out : p.Prime).ne_zero
    let _ : Fintype (AdjoinRoot Q) := Fintype.ofFinite (AdjoinRoot Q)
    have hcard : Fintype.card (AdjoinRoot Q) = p ^ d := by
      rw [← Nat.card_eq_fintype_card, hcard_nat]
    -- Since `Q ∣ P ∣ X^(p^R) - X`, every element of `AdjoinRoot Q` satisfies `x^(p^R) = x`.
    have hQdvdR : Q ∣ (X ^ (p ^ R) - X) := hQP.trans hdvdR
    have hallR : ∀ x : AdjoinRoot Q, x ^ (p ^ R) = x :=
      frobenius_pow_algHom_fixed (dvd_X_pow_sub_X_iff_root_pow.mp hQdvdR)
    -- Using a generator of `(AdjoinRoot Q)ˣ`, deduce `(p^d - 1) ∣ (p^R - 1)`, hence `d ∣ R`!
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (AdjoinRoot Q)ˣ)
    have hord_g : orderOf g = p ^ d - 1 := by
      have hcard_u : Fintype.card (AdjoinRoot Q)ˣ = p ^ d - 1 := by
        rw [Fintype.card_units, hcard]
      rw [← hcard_u, ← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hg
    have hgR : g ^ (p ^ R - 1) = 1 := by
      apply Units.ext
      have hmul : ((g : AdjoinRoot Q) ^ (p ^ R - 1)) * (g : AdjoinRoot Q) = (g : AdjoinRoot Q) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow R p (by omega))]
        exact hallR (g : AdjoinRoot Q)
      exact mul_right_cancel₀ g.ne_zero (by simpa using hmul)
    have hdvd_pow : p ^ d - 1 ∣ p ^ R - 1 := by
      rw [← hord_g]
      exact orderOf_dvd_of_pow_eq_one hgR
    have hdR : d ∣ R := dvd_of_pow_sub_one_dvd_pow_sub_one hp2 hd_pos hdvd_pow
    -- Let `ℓ` be a prime dividing `R / d ≥ 2`. Then `ℓ ∣ R` and `d ∣ R / ℓ`.
    have hq_ge2 : 2 ≤ R / d := by
      rcases hdR with ⟨k, hk⟩
      have hk_ge2 : 2 ≤ k := by nlinarith
      have : R / d = k := by rw [hk, Nat.mul_div_cancel_left k hd_pos]
      omega
    obtain ⟨ℓ, hℓ, hℓq⟩ := Nat.exists_prime_and_dvd (by omega : R / d ≠ 1)
    have hℓR : ℓ ∣ R := hℓq.trans (Nat.div_dvd_of_dvd hdR)
    have hd_Rdivℓ : d ∣ R / ℓ := by
      rcases hdR with ⟨k, hk⟩
      have hkq : R / d = k := by rw [hk, Nat.mul_div_cancel_left k hd_pos]
      rw [hkq] at hℓq
      rcases hℓq with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hR_eq : R = ℓ * (d * m) := by rw [hk, hm]; ring
      rw [hR_eq, Nat.mul_div_cancel_left (d * m) hℓ.pos]
    -- Since `d ∣ R / ℓ`, `p^d - 1 ∣ p^(R/ℓ) - 1`, so `Q ∣ X^(p^(R/ℓ)) - X`!
    have hQdvd_sub : Q ∣ (X ^ (p ^ (R / ℓ)) - X) := by
      rw [dvd_X_pow_sub_X_iff_root_pow]
      by_cases hr0 : AdjoinRoot.root Q = 0
      · rw [hr0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
      · let ur : (AdjoinRoot Q)ˣ := Units.mk0 (AdjoinRoot.root Q) hr0
        have hur_pow : ur ^ (p ^ d - 1) = 1 := by
          have hcard_u : Fintype.card (AdjoinRoot Q)ˣ = p ^ d - 1 := by
            rw [Fintype.card_units, hcard]
          rw [← hcard_u]
          exact pow_card_eq_one
        have hdvd_m : p ^ d - 1 ∣ p ^ (R / ℓ) - 1 :=
          pow_sub_one_dvd_pow_sub_one_of_dvd hd_Rdivℓ
        rcases hdvd_m with ⟨t, ht⟩
        have hur_R : ur ^ (p ^ (R / ℓ) - 1) = 1 := by
          rw [ht, pow_mul, hur_pow, one_pow]
        have hcoe : (AdjoinRoot.root Q) ^ (p ^ (R / ℓ) - 1) = 1 := by
          simpa [ur] using congr_arg (fun u : (AdjoinRoot Q)ˣ => (u : AdjoinRoot Q)) hur_R
        have hpos : 1 ≤ p ^ (R / ℓ) := Nat.one_le_pow _ _ (by omega)
        calc (AdjoinRoot.root Q) ^ (p ^ (R / ℓ))
            = (AdjoinRoot.root Q) ^ (p ^ (R / ℓ) - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
          _ = (AdjoinRoot.root Q) ^ (p ^ (R / ℓ) - 1) * AdjoinRoot.root Q := pow_succ _ _
          _ = AdjoinRoot.root Q := by rw [hcoe, one_mul]
    -- Contradiction with `IsCoprime (X^(p^(R/ℓ)) - X) P`!
    have hQunit : IsUnit Q := (hcop ℓ hℓ hℓR).isUnit_of_dvd' hQdvd_sub hQP
    exact hQirr.not_isUnit hQunit

/-- Specialization of Rabin's test to degree 4 (for `K = F_{p_0}[u]/(P)`). -/
theorem rabin_quartic_irreducible_iff {p : ℕ} [Fact p.Prime] {P : Polynomial (ZMod p)}
    (hMon : P.Monic) (hdeg : P.natDegree = 4) :
    Irreducible P ↔ P ∣ (X ^ (p ^ 4) - X) ∧ IsCoprime (X ^ (p ^ 2) - X) P := by
  rw [rabin_irreducible_iff hMon (by omega), hdeg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 2 Nat.prime_two (by decide)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ℓ hℓ hℓ4 => ?_⟩
    have hℓ2 : ℓ = 2 := by
      have hle : ℓ ≤ 4 := Nat.le_of_dvd (by omega) hℓ4
      have hge : 2 ≤ ℓ := hℓ.two_le
      interval_cases ℓ <;> first | rfl | exact absurd hℓ (by decide) | exact absurd hℓ4 (by decide)
    subst hℓ2
    exact h2

/-! ### Multiplicative Generator & Prime Factors of `p^4 - 1` -/

/-- Exact criterion for an element of a finite group of order `M` to have exact order `M`
(used to verify a multiplicative generator `γ ∈ Kˣ` with `M = p₀^4 - 1`). -/
theorem orderOf_eq_iff_prime_divisors {G : Type*} [Group G] {g : G} {M : ℕ} (hM : 0 < M)
    (hgM : g ^ M = 1) :
    orderOf g = M ↔ ∀ q : ℕ, q.Prime → q ∣ M → g ^ (M / q) ≠ 1 := by
  constructor
  · intro hord q hq hqM h1
    have hdvd : orderOf g ∣ M / q := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hlt : M / q < M := Nat.div_lt_self hM hq.one_lt
    have hpos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd hM hqM) hq.pos
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  · intro hne
    have hdvd : orderOf g ∣ M := orderOf_dvd_of_pow_eq_one hgM
    have hord_pos : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨M, hM, hgM⟩)
    by_contra hneM
    have hlt : orderOf g < M := lt_of_le_of_ne (Nat.le_of_dvd hM hdvd) hneM
    have hq_ge2 : 2 ≤ M / orderOf g := by
      rcases hdvd with ⟨k, hk⟩
      have hk2 : 2 ≤ k := by nlinarith
      have : M / orderOf g = k := by rw [hk, Nat.mul_div_cancel_left k hord_pos]
      omega
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : M / orderOf g ≠ 1)
    have hqM : q ∣ M := hqd.trans (Nat.div_dvd_of_dvd hdvd)
    have hord_dvd : orderOf g ∣ M / q := by
      rcases hdvd with ⟨k, hk⟩
      have hkq : M / orderOf g = k := by rw [hk, Nat.mul_div_cancel_left k hord_pos]
      rw [hkq] at hqd
      rcases hqd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hMeq : M = q * (orderOf g * t) := by rw [hk, ht]; ring
      rw [hMeq, Nat.mul_div_cancel_left _ hq.pos]
    rcases hord_dvd with ⟨t, ht⟩
    have hg1 : g ^ (M / q) = 1 := by
      rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hne q hq hqM hg1

/-- Factorization identity `p^4 - 1 = (p - 1) * (p + 1) * (p^2 + 1)` for `p ≥ 1`. -/
lemma p4_sub_one_factor (p : ℕ) (hp : 1 ≤ p) :
    p ^ 4 - 1 = (p - 1) * (p + 1) * (p ^ 2 + 1) := by
  zify [hp, Nat.one_le_pow 4 p hp]
  ring

/-- Every prime divisor of `p^4 - 1` divides one of `p - 1`, `p + 1`, or `p^2 + 1`. -/
theorem prime_dvd_p4_sub_one_iff {p q : ℕ} (hp : 1 ≤ p) (hq : q.Prime) :
    q ∣ (p ^ 4 - 1) ↔ q ∣ (p - 1) ∨ q ∣ (p + 1) ∨ q ∣ (p ^ 2 + 1) := by
  rw [p4_sub_one_factor p hp, hq.dvd_mul, hq.dvd_mul]
  tauto

/-! ### Deterministic Bertrand Prime Search via `PrimalityTesting.aksCheck` -/

/-- Bounded linear search starting at `m + 1` for the first prime `≤ 2 * m` using `aksCheck`. -/
def findBertrandPrimeAux : ℕ → ℕ → ℕ
  | _, 0 => 0
  | cur, fuel + 1 =>
    if PrimeFinTM2.TM2.PrimalityTesting.aksCheck cur then cur
    else findBertrandPrimeAux (cur + 1) fuel

/-- Deterministic prime in `(m, 2m]` for any `m ≥ 1`, using `PrimalityTesting.aksCheck`. -/
def findBertrandPrime (m : ℕ) : ℕ :=
  findBertrandPrimeAux (m + 1) m

lemma findBertrandPrimeAux_spec :
    ∀ (fuel cur : ℕ), (∃ p, cur ≤ p ∧ p < cur + fuel ∧ p.Prime) →
      let r := findBertrandPrimeAux cur fuel
      cur ≤ r ∧ r < cur + fuel ∧ r.Prime := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur ⟨p, h1, h2, _⟩; omega
  | succ f ih =>
    intro cur ⟨p, h1, h2, hp⟩
    dsimp only [findBertrandPrimeAux]
    split_ifs with haks
    · have hcur : cur.Prime := (PrimeFinTM2.TM2.PrimalityTesting.aksCheck_iff_prime cur).mp haks
      exact ⟨le_rfl, by omega, hcur⟩
    · have hcur_not : ¬ cur.Prime := fun hc =>
        haks ((PrimeFinTM2.TM2.PrimalityTesting.aksCheck_iff_prime cur).mpr hc)
      have hne : cur ≠ p := fun heq => hcur_not (heq ▸ hp)
      have hex : ∃ q, cur + 1 ≤ q ∧ q < (cur + 1) + f ∧ q.Prime :=
        ⟨p, by omega, by omega, hp⟩
      rcases ih (cur + 1) hex with ⟨ha, hb, hc⟩
      exact ⟨by omega, by omega, hc⟩

/-- **Deterministic Bertrand Prime Construction**:
For every `m ≥ 1`, `findBertrandPrime m` returns a prime `p` with `m < p ≤ 2 * m`. -/
theorem findBertrandPrime_spec {m : ℕ} (hm : 1 ≤ m) :
    let p := findBertrandPrime m
    m < p ∧ p ≤ 2 * m ∧ p.Prime := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hex : ∃ q, m + 1 ≤ q ∧ q < (m + 1) + m ∧ q.Prime :=
    ⟨p, by omega, by omega, hp⟩
  rcases findBertrandPrimeAux_spec m (m + 1) hex with ⟨ha, hb, hc⟩
  dsimp only [findBertrandPrime]
  exact ⟨by omega, by omega, hc⟩

end PrimeFinTM2.TM2.FiniteFields
