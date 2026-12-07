import PrimeFinTM2.FiniteFields.BinaryExtensionField
import PrimeFinTM2.TapeSubroutines.SmallPrimeSieve

/-!
# Table-Free $\mathbb{F}_{2^R}$ Operations, Rabin Irreducible Search & Channel Evaluation

Builds the remaining six table-free $\mathbb{F}_{2^R} = \mathbb{F}_2[x]/(P(x))$ `TM2Spec` machines
on top of `BinaryExtensionField.lean` (`tmF2Rem`, `tmF2MulMod`):

1. **`tmF2PowMod`**: modular exponentiation `(a, (e, P)) ↦ a^e mod P` via binary repeated squaring
   in $O((|e|+1)(|a|+|P|+1)^2 + (|e|+1)^2)$ time and $O(|a|+|e|+|P|+1)$ space.
2. **`tmF2SqPowMod`**: iterated Frobenius squaring `(a, (k, P)) ↦ a^(2^k) mod P`
   in $O((k+1)((|a|+|P|+1)^2 + |k| + 1))$ time and $O(|a|+|k|+|P|+1)$ space.
3. **`tmF2Gcd`**: Euclidean polynomial GCD `(a, b) ↦ f2Gcd a b` in $\mathbb{F}_2[x]$
   with `f2Gcd a b = 1 ↔ IsCoprime (natToPolyF2 a) (natToPolyF2 b)`,
   in $O((|a|+|b|+1)^3)$ time and $O(|a|+|b|+1)$ space.
4. **`tmF2Inv`**: Frobenius-chain inversion `(a, (R, P)) ↦ a^(2^R - 2) mod P`
   with `f2MulMod a (f2Inv a R P) P = 1` for irreducible degree-`R` `P` and `0 < a < 2^R`,
   in $O((R+1)((|a|+|P|+1)^2 + |R| + 1))$ time and $O(|a|+|R|+|P|+1)$ space.
5. **`tmFindIrredF2`**: deterministic Rabin search `R ↦ findIrredF2 R ∈ [2^R, 2^(R+1))`
   producing a monic irreducible polynomial of degree `R ≥ 1` over $\mathbb{F}_2$,
   in $O(2^R (R+1)^6 + 1)$ time and $O((R+1)^2 + 1)$ space.
6. **`tmEvalChannelPhi`**: table-free channel bit `((u, t), (R, P)) ↦ ((f2PowMod (u+1) (t/R) P).testBit (t%R))`
   in $O((|t|+1)(|u|+R+|P|+1)^2 + (|t|+1)^2)$ time and $O(|u|+|t|+|R|+|P|+1)$ space,
   together with the injective nonzero embedding into `AdjoinRoot (natToPolyF2 P)`.
-/

open Polynomial Turing Computability PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.FiniteFields

/-! ## Section 1: Algebraic Lemmas & `HasTS` Complexity Calculus -/

lemma polyF2_pow_mod (f P : Polynomial (ZMod 2)) (k : ℕ) :
    ((f % P) ^ k) % P = (f ^ k) % P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← polyF2_mul_mod_left ((f % P) ^ k) (f % P) P, ih,
      polyF2_mul_mod_left, polyF2_mul_mod_right]

lemma polyF2_add_mod (f g P : Polynomial (ZMod 2)) :
    (f + g) % P = (f % P + g % P) % P := by
  conv_lhs => rw [← EuclideanDomain.div_add_mod f P, ← EuclideanDomain.div_add_mod g P]
  have h : P * (f / P) + f % P + (P * (g / P) + g % P) =
      (f % P + g % P) + (f / P + g / P) * P := by ring
  rw [h]
  exact polyF2_add_mul_mod (f % P + g % P) P (f / P + g / P)

lemma polyF2_dvd_sub_iff_mod_eq {f g P : Polynomial (ZMod 2)} (hP : P ≠ 0) :
    P ∣ (f - g) ↔ f % P = g % P := by
  rw [← EuclideanDomain.mod_eq_zero, polyF2_sub_eq_add, polyF2_add_mod]
  have hlt : (f % P + g % P).degree < P.degree :=
    lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (Polynomial.degree_mod_lt f hP) (Polynomial.degree_mod_lt g hP))
  rw [polyF2_mod_eq_self_of_degree_lt hlt]
  constructor
  · intro h
    have hsub : f % P - g % P = 0 := by rw [polyF2_sub_eq_add]; exact h
    exact sub_eq_zero.mp hsub
  · intro h
    rw [h, ← polyF2_sub_eq_add, sub_self]

lemma polyF2_isCoprime_mod_left_iff (f P : Polynomial (ZMod 2)) :
    IsCoprime (f % P) P ↔ IsCoprime f P := by
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨u, v - u * (f / P), ?_⟩
    have h := EuclideanDomain.div_add_mod f P
    calc u * f + (v - u * (f / P)) * P
        = u * (P * (f / P) + f % P) + (v - u * (f / P)) * P := by rw [h]
      _ = u * (f % P) + v * P := by ring
      _ = 1 := huv
  · rintro ⟨u, v, huv⟩
    refine ⟨u, v + u * (f / P), ?_⟩
    have h := EuclideanDomain.div_add_mod f P
    calc u * (f % P) + (v + u * (f / P)) * P
        = u * (P * (f / P) + f % P) + v * P := by ring
      _ = u * f + v * P := by rw [h]
      _ = 1 := huv

private lemma nat2Enc_len (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

private lemma nat3Enc_len (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length =
      2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

private lemma nat4Enc_len (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc p).length =
      4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
        2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

/-- Admissible `(T, L)` complexity profile for encoding `ea`: `(ea x).length + 1 ≤ L x ≤ T x`. -/
private def ValidTL {α : Type} (ea : α → List Bool) (T L : α → ℕ) : Prop :=
  ∀ x, (ea x).length + 1 ≤ L x ∧ L x ≤ T x

/-- Uniform time `O(T)`, space `O(L)`, and output-length `O(L)` predicate for `TM2Spec`. -/
private def HasTS {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (T L : α → ℕ) (M : TM2Spec ea eb f) : Prop :=
  ∃ C : ℕ, ∀ x, M.timeOf x ≤ C * T x ∧ M.spaceOf x ≤ C * L x ∧ (eb (f x)).length ≤ C * L x

private abbrev IsLin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : TM2Spec ea eb f) : Prop :=
  HasTS (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) M

private abbrev IsQuad {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : TM2Spec ea eb f) : Prop :=
  HasTS (fun x => ((ea x).length + 1) ^ 2) (fun x => (ea x).length + 1) M

private lemma validTL_lin {α : Type} (ea : α → List Bool) :
    ValidTL ea (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) :=
  fun _ => ⟨le_rfl, le_rfl⟩

private lemma validTL_quad {α : Type} (ea : α → List Bool) :
    ValidTL ea (fun x => ((ea x).length + 1) ^ 2) (fun x => (ea x).length + 1) :=
  fun x => ⟨le_rfl, by nlinarith⟩

private lemma validTL_add_enc {α : Type} (ea : α → List Bool) (F : α → ℕ) :
    ValidTL ea (fun x => F x + (ea x).length + 1) (fun x => (ea x).length + 1) :=
  fun x => ⟨le_rfl, by dsimp only; omega⟩

private lemma hasTS_mono {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T L T' L' : α → ℕ} {M : TM2Spec ea eb f} (K : ℕ)
    (hT : ∀ x, T x ≤ K * T' x) (hL : ∀ x, L x ≤ K * L' x) (hM : HasTS T L M) :
    HasTS T' L' M := by
  rcases hM with ⟨C, hC⟩
  refine ⟨C * K, fun x => ?_⟩
  rcases hC x with ⟨ht, hs, ho⟩
  exact ⟨le_trans ht (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hT x)),
    le_trans hs (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hL x)),
    le_trans ho (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hL x))⟩

private lemma hasTS_of_isLin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T L : α → ℕ} {M : TM2Spec ea eb f} (hV : ValidTL ea T L) (hM : IsLin M) :
    HasTS T L M :=
  hasTS_mono 1 (fun x => by have := hV x; omega) (fun x => by have := hV x; omega) hM

private lemma hasTS_weaken {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f g : α → β} {T L : α → ℕ} {M : TM2Spec ea eb f} (hfg : ∀ x, f x = g x) (hM : HasTS T L M) :
    HasTS T L (M.weaken hfg M.timeOf M.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)) := by
  rcases hM with ⟨C, hC⟩
  exact ⟨C, fun x => ⟨(hC x).1, (hC x).2.1, by rw [← hfg x]; exact (hC x).2.2⟩⟩

private lemma hasTS_pair {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {T L : α → ℕ}
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea ec g}
    (hV : ValidTL ea T L) (h₁ : HasTS T L M₁) (h₂ : HasTS T L M₂) :
    HasTS T L (TM2Spec.pair M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩; rcases h₂ with ⟨C₂, hC₂⟩
  refine ⟨6 * C₁ + 6 * C₂ + 28, fun x => ?_⟩
  rcases hV x with ⟨hEa, hLT⟩
  rcases hC₁ x with ⟨ht1, hs1, ho1⟩; rcases hC₂ x with ⟨ht2, hs2, ho2⟩
  have ho1T : (eb (f x)).length ≤ C₁ * T x := le_trans ho1 (Nat.mul_le_mul_left C₁ hLT)
  have ho2T : (ec (g x)).length ≤ C₂ * T x := le_trans ho2 (Nat.mul_le_mul_left C₂ hLT)
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_pair_timeOf]
    have hexp : (6 * C₁ + 6 * C₂ + 28) * T x = 6 * (C₁ * T x) + 6 * (C₂ * T x) + 28 * T x := by ring
    rw [hexp]; clear * - ht1 ht2 ho1T ho2T hEa hLT; omega
  · have hsp := tm2Spec_pair_spaceOf_le M₁ M₂ x
    have hexp : (6 * C₁ + 6 * C₂ + 28) * L x = 6 * (C₁ * L x) + 6 * (C₂ * L x) + 28 * L x := by ring
    rw [hexp]; clear * - hsp hs1 hs2 ho1 ho2 hEa; omega
  · dsimp only; rw [pairBitEnc_length]; dsimp only
    have hexp : (6 * C₁ + 6 * C₂ + 28) * L x = 6 * (C₁ * L x) + 6 * (C₂ * L x) + 28 * L x := by ring
    rw [hexp]; clear * - ho1 ho2 hEa; omega

private lemma hasTS_cond {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β} {T L : α → ℕ}
    {M_test : TM2Spec ea boolBitEnc p} {M_t : TM2Spec ea eb f} {M_f : TM2Spec ea eb g}
    (hV : ValidTL ea T L) (hTest : HasTS T L M_test) (ht : HasTS T L M_t) (hf : HasTS T L M_f) :
    HasTS T L (TM2Spec.cond M_test M_t M_f) := by
  rcases hTest with ⟨C₀, hC₀⟩; rcases ht with ⟨C₁, hC₁⟩; rcases hf with ⟨C₂, hC₂⟩
  refine ⟨2 * C₀ + 6 * (C₁ + C₂) + 28, fun x => ?_⟩
  rcases hV x with ⟨hEa, hLT⟩
  rcases hC₀ x with ⟨ht0, hs0, _⟩; rcases hC₁ x with ⟨ht1, hs1, ho1⟩; rcases hC₂ x with ⟨ht2, hs2, ho2⟩
  have hbrT : (if p x then M_t.timeOf x else M_f.timeOf x) ≤ (C₁ + C₂) * T x := by
    have hadd : (C₁ + C₂) * T x = C₁ * T x + C₂ * T x := by ring
    split_ifs <;> [omega; omega]
  have hbrS : (if p x then M_t.spaceOf x else M_f.spaceOf x) ≤ (C₁ + C₂) * L x := by
    have hadd : (C₁ + C₂) * L x = C₁ * L x + C₂ * L x := by ring
    split_ifs <;> [omega; omega]
  have hbrO : (eb (if p x then f x else g x)).length ≤ (C₁ + C₂) * L x := by
    have hadd : (C₁ + C₂) * L x = C₁ * L x + C₂ * L x := by ring
    split_ifs <;> [omega; omega]
  have hbrOT : (eb (if p x then f x else g x)).length ≤ (C₁ + C₂) * T x :=
    le_trans hbrO (Nat.mul_le_mul_left _ hLT)
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_cond_timeOf]
    have hexp : (2 * C₀ + 6 * (C₁ + C₂) + 28) * T x =
        2 * (C₀ * T x) + 6 * ((C₁ + C₂) * T x) + 28 * T x := by ring
    rw [hexp]; clear * - ht0 hbrT hbrOT hEa hLT; omega
  · have hsp := tm2Spec_cond_spaceOf_le M_test M_t M_f x
    have hexp : (2 * C₀ + 6 * (C₁ + C₂) + 28) * L x =
        2 * (C₀ * L x) + 6 * ((C₁ + C₂) * L x) + 28 * L x := by ring
    rw [hexp]; clear * - hsp hs0 hbrS hbrO hEa; omega
  · dsimp only
    have hexp : (2 * C₀ + 6 * (C₁ + C₂) + 28) * L x =
        2 * (C₀ * L x) + 6 * ((C₁ + C₂) * L x) + 28 * L x := by ring
    rw [hexp]; clear * - hbrO; omega

private lemma hasTS_comp_gen {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {T L : α → ℕ} {T₂ L₂ : β → ℕ}
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (hV : ValidTL ea T L) (K : ℕ)
    (hT : ∀ x, T₂ (f x) ≤ K * T x) (hL : ∀ x, L₂ (f x) ≤ K * L x)
    (h₁ : HasTS T L M₁) (h₂ : HasTS T₂ L₂ M₂) :
    HasTS T L (TM2Spec.comp M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩; rcases h₂ with ⟨C₂, hC₂⟩
  refine ⟨6 * C₁ + 6 * (C₂ * K) + 24, fun x => ?_⟩
  rcases hV x with ⟨hEa, hLT⟩
  rcases hC₁ x with ⟨ht1, hs1, ho1⟩; rcases hC₂ (f x) with ⟨ht2, hs2, ho2⟩
  have ht2' : M₂.timeOf (f x) ≤ (C₂ * K) * T x :=
    le_trans ht2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ (hT x))
  have hs2' : M₂.spaceOf (f x) ≤ (C₂ * K) * L x :=
    le_trans hs2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ (hL x))
  have ho2' : (ec (g (f x))).length ≤ (C₂ * K) * L x :=
    le_trans ho2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ (hL x))
  have ho1T : (eb (f x)).length ≤ C₁ * T x := le_trans ho1 (Nat.mul_le_mul_left C₁ hLT)
  have ho2T : (ec (g (f x))).length ≤ (C₂ * K) * T x := le_trans ho2' (Nat.mul_le_mul_left _ hLT)
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_comp_timeOf]
    have hexp : (6 * C₁ + 6 * (C₂ * K) + 24) * T x =
        6 * (C₁ * T x) + 6 * ((C₂ * K) * T x) + 24 * T x := by ring
    rw [hexp]; clear * - ht1 ht2' ho1T ho2T hEa hLT; omega
  · have hsp := tm2Spec_comp_spaceOf_le M₁ M₂ x
    have hexp : (6 * C₁ + 6 * (C₂ * K) + 24) * L x =
        6 * (C₁ * L x) + 6 * ((C₂ * K) * L x) + 24 * L x := by ring
    rw [hexp]; clear * - hsp hs1 hs2' ho1 ho2' hEa; omega
  · dsimp only
    have hexp : (6 * C₁ + 6 * (C₂ * K) + 24) * L x =
        6 * (C₁ * L x) + 6 * ((C₂ * K) * L x) + 24 * L x := by ring
    rw [hexp]; clear * - ho2'; omega

private lemma hasTS_comp_lin {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {T L : α → ℕ}
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (hV : ValidTL ea T L) (h₁ : HasTS T L M₁) (h₂ : IsLin M₂) :
    HasTS T L (TM2Spec.comp M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  refine hasTS_comp_gen hV (C₁ + 1) ?_ ?_ ⟨C₁, hC₁⟩ h₂
  · intro x
    have h1 := (hC₁ x).2.2; have h2 := hV x
    have h3 : (eb (f x)).length + 1 ≤ (C₁ + 1) * L x := by
      have hexp : (C₁ + 1) * L x = C₁ * L x + L x := by ring
      rw [hexp]; clear * - h1 h2; omega
    exact le_trans h3 (Nat.mul_le_mul_left _ h2.2)
  · intro x
    have h1 := (hC₁ x).2.2; have h2 := hV x
    have hexp : (C₁ + 1) * L x = C₁ * L x + L x := by ring
    rw [hexp]; clear * - h1 h2; omega

private lemma isLin_id {α : Type} (ea : α → List Bool) : IsLin (TM2Spec.id ea) :=
  ⟨6, fun x => by dsimp only; exact ⟨by rw [tm2Spec_id_timeOf]; omega, by rw [tm2Spec_id_spaceOf]; omega, by omega⟩⟩

private lemma isLin_const {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) :
    IsLin (TM2Spec.const ea eb c) :=
  ⟨(eb c).length + 6, fun x => by
    dsimp only
    exact ⟨by rw [tm2Spec_const_timeOf]; nlinarith,
     by rw [tm2Spec_const_spaceOf]; nlinarith, by nlinarith⟩⟩

private lemma isLin_fst {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (TM2Spec.fst ea eb) :=
  ⟨10, fun p => by
    dsimp only; have h := pairBitEnc_length ea eb p
    exact ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega, by omega⟩⟩

private lemma isLin_snd {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (TM2Spec.snd ea eb) :=
  ⟨10, fun p => by
    dsimp only; have h := pairBitEnc_length ea eb p
    exact ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega, by omega⟩⟩

private lemma isLin_inl {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (tmInl ea eb) :=
  ⟨8, fun a => by
    dsimp only
    exact ⟨le_trans (tmInl_timeOf_le ea eb a) (by omega),
      le_trans (tmInl_spaceOf_le ea eb a) (by omega),
      by simp only [sumBitEnc, List.length_cons]; omega⟩⟩

private lemma isLin_inr {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (tmInr ea eb) :=
  ⟨8, fun b => by
    dsimp only
    exact ⟨le_trans (tmInr_timeOf_le ea eb b) (by omega),
      le_trans (tmInr_spaceOf_le ea eb b) (by omega),
      by simp only [sumBitEnc, List.length_cons]; omega⟩⟩

private lemma isLin_comp {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (h₁ : IsLin M₁) (h₂ : IsLin M₂) : IsLin (TM2Spec.comp M₁ M₂) :=
  hasTS_comp_lin (validTL_lin ea) h₁ h₂

private lemma isLin_pair {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea ec g}
    (h₁ : IsLin M₁) (h₂ : IsLin M₂) : IsLin (TM2Spec.pair M₁ M₂) :=
  hasTS_pair (validTL_lin ea) h₁ h₂

private lemma isLin_cond {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    {M_test : TM2Spec ea boolBitEnc p} {M_t : TM2Spec ea eb f} {M_f : TM2Spec ea eb g}
    (hTest : IsLin M_test) (ht : IsLin M_t) (hf : IsLin M_f) :
    IsLin (TM2Spec.cond M_test M_t M_f) :=
  hasTS_cond (validTL_lin ea) hTest ht hf

private lemma isQuad_of_isLin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {M : TM2Spec ea eb f} (h : IsLin M) : IsQuad M :=
  hasTS_of_isLin (validTL_quad ea) h

private lemma isQuad_comp {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (h₁ : IsQuad M₁) (h₂ : IsQuad M₂) : IsQuad (TM2Spec.comp M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  refine hasTS_comp_gen (validTL_quad ea) ((C₁ + 1) ^ 2) ?_ ?_ ⟨C₁, hC₁⟩ h₂
  · intro x
    have h1 := (hC₁ x).2.2
    have hle : (eb (f x)).length + 1 ≤ (C₁ + 1) * ((ea x).length + 1) := by nlinarith
    calc ((eb (f x)).length + 1) ^ 2 ≤ ((C₁ + 1) * ((ea x).length + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
      _ = (C₁ + 1) ^ 2 * ((ea x).length + 1) ^ 2 := by ring
  · intro x
    have h1 := (hC₁ x).2.2
    have hle : (eb (f x)).length + 1 ≤ (C₁ + 1) * ((ea x).length + 1) := by nlinarith
    have hsq : C₁ + 1 ≤ (C₁ + 1) ^ 2 := by nlinarith
    exact le_trans hle (Nat.mul_le_mul_right _ hsq)

private lemma isQuad_pair {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea ec g}
    (h₁ : IsQuad M₁) (h₂ : IsQuad M₂) : IsQuad (TM2Spec.pair M₁ M₂) :=
  hasTS_pair (validTL_quad ea) h₁ h₂

private lemma isQuad_cond {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    {M_test : TM2Spec ea boolBitEnc p} {M_t : TM2Spec ea eb f} {M_f : TM2Spec ea eb g}
    (hTest : IsQuad M_test) (ht : IsQuad M_t) (hf : IsQuad M_f) :
    IsQuad (TM2Spec.cond M_test M_t M_f) :=
  hasTS_cond (validTL_quad ea) hTest ht hf

private lemma isLin_tmNatAdd : IsLin tmNatAdd :=
  ⟨34, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p; have ho := natEnc_length_add_le p.1 p.2
    exact ⟨le_trans (tmNatAdd_timeOf_le p) (by omega),
      le_trans (tmNatAdd_spaceOf_le p) (by omega), by omega⟩⟩

private lemma isLin_tmNatSub : IsLin tmNatSub :=
  ⟨34, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p; have ho := natEnc_length_sub_le p.1 p.2
    exact ⟨le_trans (tmNatSub_timeOf_le p) (by omega),
      le_trans (tmNatSub_spaceOf_le p) (by omega), by omega⟩⟩

private lemma isLin_tmNatXor : IsLin tmNatXor :=
  ⟨34, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p; have ho := natEnc_length_xor_le p.1 p.2
    exact ⟨le_trans (tmNatXor_timeOf_le p) (by omega),
      le_trans (tmNatXor_spaceOf_le p) (by omega), by omega⟩⟩

private lemma isLin_tmNatEq : IsLin tmNatEq :=
  ⟨20, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p
    exact ⟨le_trans (tmNatEq_timeOf_le p) (by omega),
      le_trans (tmNatEq_spaceOf_le p) (by omega),
      by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

private lemma isLin_tmNatLe : IsLin tmNatLe :=
  ⟨20, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p
    exact ⟨le_trans (tmNatLe_timeOf_le p) (by omega),
      le_trans (tmNatLe_spaceOf_le p) (by omega),
      by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

private lemma isLin_tmNatLt : IsLin tmNatLt :=
  ⟨20, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p
    exact ⟨le_trans (tmNatLt_timeOf_le p) (by omega),
      le_trans (tmNatLt_spaceOf_le p) (by omega),
      by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

private lemma isLin_tmNatShiftL1 : IsLin tmNatShiftL1 :=
  ⟨14, fun n => by
    dsimp only
    exact ⟨le_trans (tmNatShiftL1_timeOf_le n) (by omega),
      le_trans (tmNatShiftL1_spaceOf_le n) (by omega),
      le_trans (natEnc_length_two_mul_le n) (by omega)⟩⟩

private lemma isLin_tmNatShiftR1 : IsLin tmNatShiftR1 :=
  ⟨12, fun n => by
    dsimp only
    exact ⟨le_trans (tmNatShiftR1_timeOf_le n) (by omega),
      le_trans (tmNatShiftR1_spaceOf_le n) (by omega),
      le_trans (natEnc_length_div_le n 2) (by omega)⟩⟩

private lemma isLin_tmNatMod2 : IsLin tmNatMod2 :=
  ⟨8, fun n => by
    dsimp only
    exact ⟨le_trans (tmNatMod2_timeOf_le n) (by omega),
      le_trans (tmNatMod2_spaceOf_le n) (by omega),
      by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

private lemma isQuad_tmF2Rem : IsQuad tmF2Rem := by
  rcases tmF2Rem_timeOf_le with ⟨C₁, hC₁⟩; rcases tmF2Rem_spaceOf_le with ⟨C₂, hC₂⟩
  refine ⟨2 * (C₁ + C₂) + 4, fun p => ?_⟩
  dsimp only
  have hp := nat2Enc_len p; have ho := f2Rem_length_le p.1 p.2
  have hL : (natEnc p.1).length + (natEnc p.2).length + 1 ≤ (nat2Enc p).length + 1 := by omega
  have hLsq : ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 ≤ ((nat2Enc p).length + 1) ^ 2 :=
    Nat.pow_le_pow_left hL 2
  have h1sq : 1 ≤ ((nat2Enc p).length + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have ht := hC₁ p; have hm := Nat.mul_le_mul_left C₁ hLsq; have h1 := Nat.mul_le_mul_left C₁ h1sq
    have hexp : (2 * (C₁ + C₂) + 4) * ((nat2Enc p).length + 1) ^ 2 =
        2 * (C₁ * ((nat2Enc p).length + 1) ^ 2) + 2 * (C₂ * ((nat2Enc p).length + 1) ^ 2) +
          4 * ((nat2Enc p).length + 1) ^ 2 := by ring
    rw [hexp]; clear * - ht hm h1; omega
  · have hs := hC₂ p; have hm := Nat.mul_le_mul_left C₂ hL
    have h1 : C₂ ≤ C₂ * ((nat2Enc p).length + 1) := Nat.le_mul_of_pos_right C₂ (by omega)
    have hexp : (2 * (C₁ + C₂) + 4) * ((nat2Enc p).length + 1) =
        2 * (C₁ * ((nat2Enc p).length + 1)) + 2 * (C₂ * ((nat2Enc p).length + 1)) +
          4 * ((nat2Enc p).length + 1) := by ring
    rw [hexp]; clear * - hs hm h1; omega
  · have h1 : (nat2Enc p).length + 1 ≤ (2 * (C₁ + C₂) + 4) * ((nat2Enc p).length + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    clear * - hp ho h1; omega

private lemma hasTS_tmF2Rem :
    HasTS (fun p => ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2)
      (fun p => (natEnc p.1).length + (natEnc p.2).length + 1) tmF2Rem := by
  rcases tmF2Rem_timeOf_le with ⟨C₁, hC₁⟩; rcases tmF2Rem_spaceOf_le with ⟨C₂, hC₂⟩
  refine ⟨2 * (C₁ + C₂) + 2, fun p => ?_⟩
  dsimp only
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have h1 : 1 ≤ L := by dsimp only [L]; omega
  have h1sq : 1 ≤ L ^ 2 := by nlinarith
  have ho := f2Rem_length_le p.1 p.2
  refine ⟨?_, ?_, ?_⟩
  · have ht := hC₁ p; have h1m := Nat.mul_le_mul_left C₁ h1sq
    have hexp : (2 * (C₁ + C₂) + 2) * L ^ 2 = 2 * (C₁ * L ^ 2) + 2 * (C₂ * L ^ 2) + 2 * L ^ 2 := by ring
    rw [hexp]; dsimp only [L] at h1m ⊢; clear * - ht h1m; omega
  · have hs := hC₂ p; have h1m := Nat.mul_le_mul_left C₂ h1
    have hexp : (2 * (C₁ + C₂) + 2) * L = 2 * (C₁ * L) + 2 * (C₂ * L) + 2 * L := by ring
    rw [hexp]; dsimp only [L] at h1m ⊢; clear * - hs h1m; omega
  · have h2 : L ≤ (2 * (C₁ + C₂) + 2) * L := Nat.le_mul_of_pos_left _ (by omega)
    have hLdef : (natEnc p.1).length + (natEnc p.2).length + 1 = L := rfl
    clear * - ho h2 hLdef; omega

private lemma hasTS_tmF2MulMod :
    HasTS (fun p => ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 2)
      (fun p => (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) tmF2MulMod := by
  rcases tmF2MulMod_timeOf_le with ⟨C₁, hC₁⟩; rcases tmF2MulMod_spaceOf_le with ⟨C₂, hC₂⟩
  refine ⟨2 * (C₁ + C₂) + 2, fun p => ?_⟩
  dsimp only
  set L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
  have h1 : 1 ≤ L := by dsimp only [L]; omega
  have h1sq : 1 ≤ L ^ 2 := by nlinarith
  have ho := f2MulMod_length_le p.1 p.2.1 p.2.2
  refine ⟨?_, ?_, ?_⟩
  · have ht := hC₁ p; have h1m := Nat.mul_le_mul_left C₁ h1sq
    have hexp : (2 * (C₁ + C₂) + 2) * L ^ 2 = 2 * (C₁ * L ^ 2) + 2 * (C₂ * L ^ 2) + 2 * L ^ 2 := by ring
    rw [hexp]; dsimp only [L] at h1m ⊢; clear * - ht h1m; omega
  · have hs := hC₂ p; have h1m := Nat.mul_le_mul_left C₂ h1
    have hexp : (2 * (C₁ + C₂) + 2) * L = 2 * (C₁ * L) + 2 * (C₂ * L) + 2 * L := by ring
    rw [hexp]; dsimp only [L] at h1m ⊢; clear * - hs h1m; omega
  · have h2 : L ≤ (2 * (C₁ + C₂) + 2) * L := Nat.le_mul_of_pos_left _ (by omega)
    have hLdef : (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1 = L := rfl
    clear * - ho h2 hLdef; omega

private lemma hasTS_tmNatDivMod :
    HasTS (fun p => ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2)
      (fun p => (natEnc p.1).length + (natEnc p.2).length + 1) tmNatDivMod := by
  refine ⟨280000000, fun p => ?_⟩
  dsimp only
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have h1 : 1 ≤ L := by dsimp only [L]; omega
  have h1sq : 1 ≤ L ^ 2 := by nlinarith
  have hd := natEnc_length_div_le p.1 p.2; have hm := natEnc_length_mod_le p.1 p.2
  exact ⟨le_trans (tmNatDivMod_timeOf_le p) (by dsimp only [L] at h1sq ⊢; linarith only [h1sq]),
    le_trans (tmNatDivMod_spaceOf_le p) (by dsimp only [L]; omega),
    by rw [nat2Enc_len]; dsimp only [L]; omega⟩

private noncomputable def tmIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq
private noncomputable def tmLeOne : TM2Spec natEnc boolBitEnc (fun n => decide (n ≤ 1)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatLe
private noncomputable def tmEqOne : TM2Spec natEnc boolBitEnc (fun n => decide (n = 1)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatEq
private noncomputable def tmAdd1 : TM2Spec natEnc natEnc (fun n => n + 1) :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
private noncomputable def tmSub1 : TM2Spec natEnc natEnc (fun n => n - 1) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub

private noncomputable def tmProj3_1 : TM2Spec nat3Enc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc nat2Enc
private noncomputable def tmProj3_2 : TM2Spec nat3Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj3_3 : TM2Spec nat3Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)

private noncomputable def tmProj4_1 : TM2Spec nat4Enc natEnc (fun p => p.1.1) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj4_2 : TM2Spec nat4Enc natEnc (fun p => p.1.2) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
private noncomputable def tmProj4_3 : TM2Spec nat4Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj4_4 : TM2Spec nat4Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma isLin_tmIsZero : IsLin tmIsZero :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatEq
private lemma isLin_tmLeOne : IsLin tmLeOne :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatLe
private lemma isLin_tmEqOne : IsLin tmEqOne :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatEq
private lemma isLin_tmAdd1 : IsLin tmAdd1 :=
  hasTS_weaken (fun _ => rfl) (isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatAdd)
private lemma isLin_tmSub1 : IsLin tmSub1 :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatSub
private lemma isLin_tmProj3_1 : IsLin tmProj3_1 := isLin_fst _ _
private lemma isLin_tmProj3_2 : IsLin tmProj3_2 := isLin_comp (isLin_snd _ _) (isLin_fst _ _)
private lemma isLin_tmProj3_3 : IsLin tmProj3_3 := isLin_comp (isLin_snd _ _) (isLin_snd _ _)
private lemma isLin_tmProj4_1 : IsLin tmProj4_1 := isLin_comp (isLin_fst _ _) (isLin_fst _ _)
private lemma isLin_tmProj4_2 : IsLin tmProj4_2 := isLin_comp (isLin_fst _ _) (isLin_snd _ _)
private lemma isLin_tmProj4_3 : IsLin tmProj4_3 := isLin_comp (isLin_snd _ _) (isLin_fst _ _)
private lemma isLin_tmProj4_4 : IsLin tmProj4_4 := isLin_comp (isLin_snd _ _) (isLin_snd _ _)

/-- Generic loop wrapper for a step machine `M` with `HasTS Tstep Lstep M`. -/
private noncomputable def tmLoopTS
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    {Tstep Lstep : α → ℕ} (M : TM2Spec ea (sumBitEnc ea eb) step)
    (hTS : HasTS Tstep Lstep M)
    (I : α → α → Prop) (Φ : α → ℕ) (K Tmax W : α → ℕ)
    (hinit : ∀ x₀, I x₀ x₀)
    (hK : ∀ x₀, Φ x₀ + 1 ≤ K x₀)
    (hstep : ∀ x₀ y, I x₀ y →
      Tstep y ≤ Tmax x₀ ∧ Lstep y ≤ W x₀ ∧ (ea y).length ≤ W x₀ ∧ W x₀ ≤ Tmax x₀ ∧
      match step y with
      | .inr b => b = final y
      | .inl y' => I x₀ y' ∧ final y' = final y ∧ Φ y' < Φ y) :
    TM2Spec ea eb final :=
  let C := Classical.choose hTS
  tmLoopBounded final M
    (fun x₀ => K x₀ * ((6 * C + 16) * (Tmax x₀ + 1)))
    (fun x₀ => (C + 1) * (W x₀ + 1))
    (fun x₀ => by
      have hC := Classical.choose_spec hTS
      refine loopTrace_of_measure_le (I x₀) Φ final (K x₀)
        ((6 * C + 16) * (Tmax x₀ + 1)) ((C + 1) * (W x₀ + 1))
        (fun y hy => by
          rcases hstep x₀ y hy with ⟨hTm, hLm, hWy, hWT, hcase⟩
          rcases hC y with ⟨ht, hs, ho⟩
          have ht' : M.timeOf y ≤ C * Tmax x₀ := le_trans ht (Nat.mul_le_mul_left C hTm)
          have hs' : M.spaceOf y ≤ C * W x₀ := le_trans hs (Nat.mul_le_mul_left C hLm)
          have hoW : (sumBitEnc ea eb (step y)).length ≤ C * W x₀ :=
            le_trans ho (Nat.mul_le_mul_left C hLm)
          have hoT : (sumBitEnc ea eb (step y)).length ≤ C * Tmax x₀ :=
            le_trans hoW (Nat.mul_le_mul_left C hWT)
          have hTexp : (6 * C + 16) * (Tmax x₀ + 1) = 6 * (C * Tmax x₀) + 6 * C + 16 * Tmax x₀ + 16 := by ring
          have hSexp : (C + 1) * (W x₀ + 1) = C * W x₀ + C + W x₀ + 1 := by ring
          cases hs_eq : step y with
          | inl x' =>
            rw [hs_eq] at hoW hoT hcase; simp only [sumBitEnc, List.length_cons] at hoW hoT
            refine ⟨?_, max_le ?_ (max_le ?_ ?_), hcase⟩
            · dsimp only [C] at ht' hoT hTexp ⊢; clear * - ht' hoT hWy hWT hTexp; omega
            · dsimp only [C] at hs' hSexp ⊢; clear * - hs' hSexp; omega
            · clear * - hWy hSexp; omega
            · dsimp only [C] at hoW hSexp ⊢; clear * - hoW hSexp; omega
          | inr b =>
            rw [hs_eq] at hoW hoT hcase; simp only [sumBitEnc, List.length_cons] at hoW hoT
            refine ⟨?_, max_le ?_ (max_le ?_ ?_), hcase⟩
            · dsimp only [C] at ht' hoT hTexp ⊢; clear * - ht' hoT hWy hWT hTexp; omega
            · dsimp only [C] at hs' hSexp ⊢; clear * - hs' hSexp; omega
            · clear * - hWy hSexp; omega
            · dsimp only [C] at hoW hSexp ⊢; clear * - hoW hSexp; omega)
        x₀ (hinit x₀) (hK x₀))

private lemma tmLoopTS_hasTS
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    {Tstep Lstep : α → ℕ} (M : TM2Spec ea (sumBitEnc ea eb) step)
    (hTS : HasTS Tstep Lstep M)
    (I : α → α → Prop) (Φ : α → ℕ) (K Tmax W : α → ℕ) (hinit hK hstep)
    (hout : ∃ D : ℕ, ∀ x, (eb (final x)).length ≤ D * (W x + (ea x).length + 1)) :
    HasTS (fun x => K x * (Tmax x + 1) + W x + (ea x).length + 1)
      (fun x => W x + (ea x).length + 1)
      (tmLoopTS final M hTS I Φ K Tmax W hinit hK hstep) := by
  rcases hout with ⟨D, hD⟩
  set c := Classical.choose hTS
  refine ⟨6 * c + 4 * D + 24, fun x => ?_⟩
  dsimp only [tmLoopTS]; rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  have ho := hD x
  have hmul : K x * ((6 * c + 16) * (Tmax x + 1)) = (6 * c + 16) * (K x * (Tmax x + 1)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hexp : (6 * c + 4 * D + 24) * (K x * (Tmax x + 1) + W x + (ea x).length + 1) =
        (6 * c + 4 * D + 24) * (K x * (Tmax x + 1)) +
        (6 * c + 4 * D + 24) * (W x + (ea x).length + 1) := by ring
    have h4 : 4 * (eb (final x)).length ≤ (4 * D) * (W x + (ea x).length + 1) := by
      have := Nat.mul_le_mul_left 4 ho; linarith only [this]
    have hc1 : (6 * c + 16) * (K x * (Tmax x + 1)) ≤ (6 * c + 4 * D + 24) * (K x * (Tmax x + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h24 : 4 * (ea x).length + 14 ≤ 24 * (W x + (ea x).length + 1) := by omega
    have h4D : (4 * D) * (W x + (ea x).length + 1) + 24 * (W x + (ea x).length + 1) ≤
        (6 * c + 4 * D + 24) * (W x + (ea x).length + 1) := by
      have : (4 * D + 24) * (W x + (ea x).length + 1) =
          (4 * D) * (W x + (ea x).length + 1) + 24 * (W x + (ea x).length + 1) := by ring
      rw [← this]; exact Nat.mul_le_mul_right _ (by omega)
    rw [hmul, hexp]; linarith only [h4, hc1, h24, h4D]
  · have hmax : max ((c + 1) * (W x + 1)) (max (ea x).length (eb (final x)).length) ≤
        (c + 1) * (W x + 1) + (ea x).length + (eb (final x)).length := by omega
    have hW1 : (c + 1) * (W x + 1) ≤ (c + 1) * (W x + (ea x).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hexp : (6 * c + 4 * D + 24) * (W x + (ea x).length + 1) =
        (c + 1) * (W x + (ea x).length + 1) + 2 * (D * (W x + (ea x).length + 1)) +
        (5 * c + 2 * D + 23) * (W x + (ea x).length + 1) := by ring
    have h23 : 2 * (ea x).length + 1 ≤ (5 * c + 2 * D + 23) * (W x + (ea x).length + 1) := by nlinarith
    change max ((c + 1) * (W x + 1)) (max (ea x).length (eb (final x)).length) + 1 + (ea x).length +
      (eb (final x)).length ≤ _
    rw [hexp]; clear * - hmax hW1 ho h23; omega
  · exact le_trans ho (Nat.mul_le_mul_right _ (by omega))

/-! ## Section 2: Modular Exponentiation in $\mathbb{F}_{2^R}$ (`f2PowMod`, `tmF2PowMod`) -/

/-- Binary repeated-squaring loop computing `(acc * base^e) mod P` in `(ZMod 2)[X]` (0 when `P = 0`). -/
def f2PowModLoop (acc base e P : ℕ) : ℕ :=
  if hP : P = 0 then 0
  else if he : e = 0 then acc
  else
    let acc' := if e % 2 = 1 then f2MulMod acc base P else acc
    let base' := f2MulMod base base P
    f2PowModLoop acc' base' (e / 2) P
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)

/-- Modular polynomial exponentiation `a^e mod P` in `(ZMod 2)[X]` (returning `0` when `P = 0`). -/
def f2PowMod (a e P : ℕ) : ℕ :=
  if P = 0 then 0
  else f2PowModLoop (f2Rem 1 P) (f2Rem a P) e P

private lemma f2PowModLoop_length_le :
    ∀ (e acc base P : ℕ),
      (natEnc (f2PowModLoop acc base e P)).length ≤ max (natEnc acc).length (natEnc P).length := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro acc base P
    rw [f2PowModLoop]
    by_cases hP : P = 0
    · simp only [hP, ↓reduceDIte, natEnc_length_zero]; omega
    · by_cases he : e = 0
      · simp only [hP, he, ↓reduceDIte]; exact le_max_left _ _
      · simp only [hP, he, ↓reduceDIte]
        have hdiv : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
        have hrec := ih (e / 2) hdiv (if e % 2 = 1 then f2MulMod acc base P else acc)
          (f2MulMod base base P) P
        have hacc' : (natEnc (if e % 2 = 1 then f2MulMod acc base P else acc)).length ≤
            max (natEnc acc).length (natEnc P).length := by
          split_ifs
          · exact le_trans (le_of_lt (f2MulMod_length_lt hP)) (le_max_right _ _)
          · exact le_max_left _ _
        omega

private lemma f2PowModLoop_spec {P : ℕ} (hP : P ≠ 0) :
    ∀ (e acc base : ℕ), (natEnc acc).length < (natEnc P).length →
      (natEnc (f2PowModLoop acc base e P)).length < (natEnc P).length ∧
      natToPolyF2 (f2PowModLoop acc base e P) =
        (natToPolyF2 acc * (natToPolyF2 base) ^ e) % natToPolyF2 P := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro acc base hacc
    rw [f2PowModLoop]; simp only [hP, ↓reduceDIte]
    by_cases he : e = 0
    · simp only [he, ↓reduceDIte]; subst he
      refine ⟨hacc, ?_⟩
      rw [pow_zero, mul_one]
      exact (polyF2_mod_eq_self_of_degree_lt ((natEnc_length_lt_iff_degree_lt hP).mp hacc)).symm
    · simp only [he, ↓reduceDIte]
      set acc' := if e % 2 = 1 then f2MulMod acc base P else acc
      set base' := f2MulMod base base P
      have hacc' : (natEnc acc').length < (natEnc P).length := by
        dsimp only [acc']; split_ifs
        · exact f2MulMod_length_lt hP
        · exact hacc
      have hdiv : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
      rcases ih (e / 2) hdiv acc' base' hacc' with ⟨hlen, hpoly⟩
      refine ⟨hlen, ?_⟩
      rw [hpoly]
      have hbase' : natToPolyF2 base' = (natToPolyF2 base ^ 2) % natToPolyF2 P := by
        dsimp only [base']; rw [natToPolyF2_f2MulMod, sq]
      have hbase'_pow : ((natToPolyF2 base') ^ (e / 2)) % natToPolyF2 P =
          ((natToPolyF2 base) ^ (2 * (e / 2))) % natToPolyF2 P := by
        rw [hbase', polyF2_pow_mod, ← pow_mul]
      rw [← polyF2_mul_mod_right _ ((natToPolyF2 base') ^ (e / 2)), hbase'_pow, polyF2_mul_mod_right]
      dsimp only [acc']
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · simp only [h0, zero_ne_one, ↓reduceIte]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]
      · simp only [h1, ↓reduceIte, natToPolyF2_f2MulMod, polyF2_mul_mod_left]
        have heq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [heq, pow_succ']
        congr 1; ring

/-- Exact algebraic specification of `f2PowMod`: for `P ≠ 0`,
`natToPolyF2 (f2PowMod a e P) = (natToPolyF2 a) ^ e % natToPolyF2 P`. -/
theorem natToPolyF2_f2PowMod {a e P : ℕ} (hP : P ≠ 0) :
    natToPolyF2 (f2PowMod a e P) = (natToPolyF2 a) ^ e % natToPolyF2 P := by
  unfold f2PowMod; simp only [hP, ↓reduceIte]
  have hspec := (f2PowModLoop_spec hP e (f2Rem 1 P) (f2Rem a P) (f2Rem_length_lt hP)).2
  rw [hspec, natToPolyF2_f2Rem, natToPolyF2_f2Rem, natToPolyF2_one, polyF2_mul_mod_left, one_mul,
    polyF2_pow_mod]

lemma f2PowMod_length_lt {a e P : ℕ} (hP : P ≠ 0) :
    (natEnc (f2PowMod a e P)).length < (natEnc P).length := by
  unfold f2PowMod; simp only [hP, ↓reduceIte]
  exact (f2PowModLoop_spec hP e (f2Rem 1 P) (f2Rem a P) (f2Rem_length_lt hP)).1

lemma f2PowMod_length_le (a e P : ℕ) : (natEnc (f2PowMod a e P)).length ≤ (natEnc P).length := by
  by_cases hP : P = 0
  · subst hP; simp [f2PowMod]
  · exact le_of_lt (f2PowMod_length_lt hP)

private def f2PowModStepFn (x : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.2 = 0) then .inr 0
  else if decide (x.2.1 = 0) then .inr x.1.1
  else
    let acc' := if decide (x.2.1 % 2 = 1) then f2MulMod x.1.1 x.1.2 x.2.2 else x.1.1
    let base' := f2MulMod x.1.2 x.1.2 x.2.2
    .inl ((acc', base'), (x.2.1 / 2, x.2.2))

private noncomputable def tmF2PowModStep :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) f2PowModStepFn :=
  let mMulAcc := TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) tmF2MulMod
  let mAcc := TM2Spec.cond (TM2Spec.comp tmProj4_3 tmNatMod2) mMulAcc tmProj4_1
  let mBase := TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.pair tmProj4_2 tmProj4_4)) tmF2MulMod
  let mTail := TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_4
  let mNext := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mAcc mBase) mTail) (tmInl nat4Enc natEnc)
  let mRaw := TM2Spec.cond (TM2Spec.comp tmProj4_4 tmIsZero)
    (TM2Spec.comp (TM2Spec.const nat4Enc natEnc 0) (tmInr nat4Enc natEnc))
    (TM2Spec.cond (TM2Spec.comp tmProj4_3 tmIsZero)
      (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc)) mNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmF2PowModStep :
    HasTS
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) ^ 2 +
          (nat4Enc x).length + 1)
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (nat4Enc x).length + 1)
      tmF2PowModStep := by
  let F : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) ^ 2
  have hV := validTL_add_enc nat4Enc F
  have hMulAcc : HasTS (fun x => F x + (nat4Enc x).length + 1) (fun x => (nat4Enc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) tmF2MulMod) :=
    hasTS_comp_gen hV 1
      (fun x => by dsimp only [F]; omega)
      (fun x => by dsimp only; rw [nat4Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj4_1 (isLin_pair isLin_tmProj4_2 isLin_tmProj4_4)))
      hasTS_tmF2MulMod
  have hAcc : HasTS (fun x => F x + (nat4Enc x).length + 1) (fun x => (nat4Enc x).length + 1)
      (TM2Spec.cond (TM2Spec.comp tmProj4_3 tmNatMod2)
        (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) tmF2MulMod) tmProj4_1) :=
    hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj4_3 isLin_tmNatMod2))
      hMulAcc (hasTS_of_isLin hV isLin_tmProj4_1)
  have hBase : HasTS (fun x => F x + (nat4Enc x).length + 1) (fun x => (nat4Enc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.pair tmProj4_2 tmProj4_4)) tmF2MulMod) :=
    hasTS_comp_gen hV 4
      (fun x => by
        dsimp only [F]
        have hle : (natEnc x.1.2).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1 ≤
            2 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) := by omega
        calc _ ≤ (2 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1)) ^ 2 :=
              Nat.pow_le_pow_left hle 2
          _ = 4 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) ^ 2 := by ring
          _ ≤ _ := by omega)
      (fun x => by dsimp only; rw [nat4Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj4_2 (isLin_pair isLin_tmProj4_2 isLin_tmProj4_4)))
      hasTS_tmF2MulMod
  have hNext := hasTS_comp_lin hV
    (hasTS_pair hV (hasTS_pair hV hAcc hBase)
      (hasTS_of_isLin hV (isLin_pair (isLin_comp isLin_tmProj4_3 isLin_tmNatShiftR1) isLin_tmProj4_4)))
    (isLin_inl nat4Enc natEnc)
  exact hasTS_weaken (fun _ => rfl)
    (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj4_4 isLin_tmIsZero))
      (hasTS_of_isLin hV (isLin_comp (isLin_const nat4Enc natEnc 0) (isLin_inr _ _)))
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj4_3 isLin_tmIsZero))
        (hasTS_of_isLin hV (isLin_comp isLin_tmProj4_1 (isLin_inr _ _))) hNext))

private noncomputable def tmF2PowModLoop :
    TM2Spec nat4Enc natEnc (fun x => f2PowModLoop x.1.1 x.1.2 x.2.1 x.2.2) :=
  let B : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length
  let W : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x => 8 * B x + 2 * (natEnc x.2.1).length + 10
  let Tmax : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x => (3 * B x + 1) ^ 2 + W x + 1
  tmLoopTS (fun x => f2PowModLoop x.1.1 x.1.2 x.2.1 x.2.2) tmF2PowModStep hasTS_tmF2PowModStep
    (fun x₀ y => y.2.2 = x₀.2.2 ∧
      (natEnc y.1.1).length ≤ B x₀ ∧ (natEnc y.1.2).length ≤ B x₀ ∧
      (natEnc y.2.1).length ≤ (natEnc x₀.2.1).length)
    (fun y => (natEnc y.2.1).length)
    (fun x₀ => (natEnc x₀.2.1).length + 1)
    Tmax W
    (fun x₀ => ⟨rfl, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_rfl⟩)
    (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hyP, hy1, hy2, hye⟩
      have hPB : (natEnc y.2.2).length ≤ B x₀ := by rw [hyP]; exact le_max_right _ _
      have hy4 : (nat4Enc y).length + 1 ≤ W x₀ := by rw [nat4Enc_len]; dsimp only [W]; omega
      have hsq : ((natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.2).length + 1) ^ 2 ≤
          (3 * B x₀ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      refine ⟨by dsimp only [Tmax]; omega, hy4, by omega, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [f2PowModStepFn]
      by_cases hP : y.2.2 = 0
      · simp only [hP, decide_true, ↓reduceIte]
        conv_rhs => rw [f2PowModLoop]; simp only [hP, ↓reduceDIte]
      · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases he : y.2.1 = 0
        · simp only [he, decide_true, ↓reduceIte]
          conv_rhs => rw [f2PowModLoop]; simp only [hP, he, ↓reduceDIte]
        · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hdiv_lt : (natEnc (y.2.1 / 2)).length < (natEnc y.2.1).length := by
            have := congrArg List.length (natEnc_cons_div_mod he); simp only [List.length_cons] at this; omega
          have hm1 := f2MulMod_length_lt (a := y.1.1) (b := y.1.2) hP
          have hm2 := f2MulMod_length_lt (a := y.1.2) (b := y.1.2) hP
          refine ⟨⟨hyP, by split_ifs <;> omega, by omega, by omega⟩, ?_, hdiv_lt⟩
          conv_rhs => rw [f2PowModLoop]; simp only [hP, he, ↓reduceDIte]
          by_cases hodd : y.2.1 % 2 = 1 <;> simp [hodd])

private lemma hasTS_tmF2PowModLoop :
    HasTS
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        ((natEnc x.2.1).length + 1) *
          ((max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length + 1) ^ 2 +
            (natEnc x.2.1).length + 1))
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length +
          (natEnc x.2.1).length + 1)
      tmF2PowModLoop := by
  unfold tmF2PowModLoop
  refine hasTS_mono 40 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
    ⟨1, fun x => by dsimp only; have := f2PowModLoop_length_le x.2.1 x.1.1 x.1.2 x.2.2; omega⟩)
  · intro x
    dsimp only
    set B := max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length
    set E := (natEnc x.2.1).length
    have hx4 : (nat4Enc x).length ≤ 8 * B + 2 * E + 8 := by rw [nat4Enc_len]; dsimp only [B, E]; omega
    have hBsq : (3 * B + 1) ^ 2 ≤ 9 * (B + 1) ^ 2 := by nlinarith
    have hBlin : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
    have hStep : (3 * B + 1) ^ 2 + (8 * B + 2 * E + 10) + 1 + 1 ≤ 20 * ((B + 1) ^ 2 + E + 1) := by
      clear * - hBsq hBlin; omega
    have hMul : (E + 1) * ((3 * B + 1) ^ 2 + (8 * B + 2 * E + 10) + 1 + 1) ≤
        20 * ((E + 1) * ((B + 1) ^ 2 + E + 1)) := by
      calc _ ≤ (E + 1) * (20 * ((B + 1) ^ 2 + E + 1)) := Nat.mul_le_mul_left (E + 1) hStep
        _ = 20 * ((E + 1) * ((B + 1) ^ 2 + E + 1)) := by ring
    have h1 : (B + 1) ^ 2 + E + 1 ≤ (E + 1) * ((B + 1) ^ 2 + E + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hTail : (8 * B + 2 * E + 10) + (nat4Enc x).length + 1 ≤ 20 * ((E + 1) * ((B + 1) ^ 2 + E + 1)) := by
      clear * - hx4 hBlin h1; omega
    clear * - hMul hTail; omega
  · intro x
    dsimp only
    set B := max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length
    set E := (natEnc x.2.1).length
    have hx4 : (nat4Enc x).length ≤ 8 * B + 2 * E + 8 := by rw [nat4Enc_len]; dsimp only [B, E]; omega
    omega

/-- Table-free modular exponentiation `(a, (e, P)) ↦ f2PowMod a e P` in `(ZMod 2)[X]`. -/
noncomputable def tmF2PowMod : TM2Spec nat3Enc natEnc (fun p => f2PowMod p.1 p.2.1 p.2.2) :=
  let mInit := TM2Spec.pair
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_3) tmF2Rem)
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem))
    (TM2Spec.pair tmProj3_2 tmProj3_3)
  let mFull := TM2Spec.cond (TM2Spec.comp tmProj3_3 tmIsZero)
    (TM2Spec.const nat3Enc natEnc 0)
    (TM2Spec.comp mInit tmF2PowModLoop)
  mFull.weaken
    (fun p => by dsimp only [f2PowMod, mFull, mInit]; by_cases hP : p.2.2 = 0 <;> simp [hP])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmF2PowMod :
    HasTS
      (fun p : ℕ × (ℕ × ℕ) =>
        ((natEnc p.2.1).length + 1) * ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 +
          ((natEnc p.2.1).length + 1) ^ 2)
      (fun p : ℕ × (ℕ × ℕ) =>
        (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1)
      tmF2PowMod := by
  let F : ℕ × (ℕ × ℕ) → ℕ := fun p =>
    ((natEnc p.2.1).length + 1) * ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 +
      ((natEnc p.2.1).length + 1) ^ 2
  have hV := validTL_add_enc nat3Enc F
  have hRem1 : HasTS (fun p => F p + (nat3Enc p).length + 1) (fun p => (nat3Enc p).length + 1)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_3) tmF2Rem) :=
    hasTS_comp_gen hV 4
      (fun p => by
        dsimp only [F]; rw [natEnc_length_one]
        have h1 : 1 + (natEnc p.2.2).length + 1 ≤ 2 * ((natEnc p.1).length + (natEnc p.2.2).length + 1) := by omega
        have h2 : (1 + (natEnc p.2.2).length + 1) ^ 2 ≤ 4 * ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 := by
          calc _ ≤ (2 * ((natEnc p.1).length + (natEnc p.2.2).length + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 4 * ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 := by ring
        have h3 : ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 ≤
            ((natEnc p.2.1).length + 1) * ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 :=
          Nat.le_mul_of_pos_left _ (by omega)
        clear * - h2 h3; omega)
      (fun p => by dsimp only; rw [nat3Enc_len, natEnc_length_one]; omega)
      (hasTS_of_isLin hV (isLin_pair (isLin_const nat3Enc natEnc 1) isLin_tmProj3_3))
      hasTS_tmF2Rem
  have hRem2 : HasTS (fun p => F p + (nat3Enc p).length + 1) (fun p => (nat3Enc p).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem) :=
    hasTS_comp_gen hV 1
      (fun p => by
        dsimp only [F]
        have h3 : ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 ≤
            ((natEnc p.2.1).length + 1) * ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 :=
          Nat.le_mul_of_pos_left _ (by omega)
        clear * - h3; omega)
      (fun p => by dsimp only; rw [nat3Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj3_1 isLin_tmProj3_3))
      hasTS_tmF2Rem
  have hInit := hasTS_pair hV (hasTS_pair hV hRem1 hRem2)
    (hasTS_of_isLin hV (isLin_pair isLin_tmProj3_2 isLin_tmProj3_3))
  have hLoop := hasTS_comp_gen hV 4
    (fun p => by
      dsimp only [F]
      have hr1 : (natEnc (f2Rem 1 p.2.2)).length ≤ 1 := by
        have := f2Rem_length_le 1 p.2.2; rw [natEnc_length_one] at this; exact this
      have hr2 := f2Rem_length_le p.1 p.2.2
      set A := (natEnc p.1).length + (natEnc p.2.2).length + 1
      set E := (natEnc p.2.1).length
      have hB : max (max (natEnc (f2Rem 1 p.2.2)).length (natEnc (f2Rem p.1 p.2.2)).length) (natEnc p.2.2).length + 1 ≤
          2 * A := by dsimp only [A]; omega
      have hBsq : (max (max (natEnc (f2Rem 1 p.2.2)).length (natEnc (f2Rem p.1 p.2.2)).length) (natEnc p.2.2).length + 1) ^ 2 ≤
          4 * A ^ 2 := by
        calc _ ≤ (2 * A) ^ 2 := Nat.pow_le_pow_left hB 2
          _ = 4 * A ^ 2 := by ring
      have hStep : (max (max (natEnc (f2Rem 1 p.2.2)).length (natEnc (f2Rem p.1 p.2.2)).length) (natEnc p.2.2).length + 1) ^ 2 + E + 1 ≤
          4 * A ^ 2 + (E + 1) := by omega
      have hMul : (E + 1) * ((max (max (natEnc (f2Rem 1 p.2.2)).length (natEnc (f2Rem p.1 p.2.2)).length) (natEnc p.2.2).length + 1) ^ 2 + E + 1) ≤
          4 * ((E + 1) * A ^ 2) + (E + 1) ^ 2 := by
        calc _ ≤ (E + 1) * (4 * A ^ 2 + (E + 1)) := Nat.mul_le_mul_left (E + 1) hStep
          _ = 4 * ((E + 1) * A ^ 2) + (E + 1) ^ 2 := by ring
      clear * - hMul; omega)
    (fun p => by
      dsimp only
      have hr1 : (natEnc (f2Rem 1 p.2.2)).length ≤ 1 := by
        have := f2Rem_length_le 1 p.2.2; rw [natEnc_length_one] at this; exact this
      have hr2 := f2Rem_length_le p.1 p.2.2
      rw [nat3Enc_len]; omega)
    hInit hasTS_tmF2PowModLoop
  unfold tmF2PowMod
  refine hasTS_mono 8 ?_ ?_ (hasTS_weaken _
    (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj3_3 isLin_tmIsZero))
      (hasTS_of_isLin hV (isLin_const nat3Enc natEnc 0)) hLoop))
  · intro p
    dsimp only [F]; rw [nat3Enc_len]
    set A := (natEnc p.1).length + (natEnc p.2.2).length + 1
    set E := (natEnc p.2.1).length
    have hAsq : A ≤ A ^ 2 := by dsimp only [A]; nlinarith
    have hEsq : E + 1 ≤ (E + 1) ^ 2 := by nlinarith
    have hA1 : A ^ 2 ≤ (E + 1) * A ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    have hEnc : 2 * (natEnc p.1).length + 2 * E + (natEnc p.2.2).length + 4 + 1 ≤
        5 * ((E + 1) * A ^ 2) + 2 * (E + 1) ^ 2 := by
      dsimp only [A] at hAsq hA1 ⊢; clear * - hAsq hEsq hA1; omega
    clear * - hEnc; omega
  · intro p; rw [nat3Enc_len]; omega

lemma tmF2PowMod_timeOf_le :
    ∃ C : ℕ, ∀ p : ℕ × (ℕ × ℕ),
      tmF2PowMod.timeOf p ≤
        C * (((natEnc p.2.1).length + 1) * ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 +
          ((natEnc p.2.1).length + 1) ^ 2) + C := by
  rcases hasTS_tmF2PowMod with ⟨C, hC⟩
  exact ⟨C, fun p => le_trans (hC p).1 (Nat.le_add_right _ C)⟩

lemma tmF2PowMod_spaceOf_le :
    ∃ C : ℕ, ∀ p : ℕ × (ℕ × ℕ),
      tmF2PowMod.spaceOf p ≤
        C * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + C := by
  rcases hasTS_tmF2PowMod with ⟨C, hC⟩
  exact ⟨C, fun p => le_trans (hC p).2.1 (Nat.le_add_right _ C)⟩

/-! ## Section 3: Iterated Frobenius Squaring (`f2SqPowMod`, `tmF2SqPowMod`) -/

/-- Loop computing `cur^(2^k) mod P` via `k` squarings (0 when `P = 0`). -/
def f2SqPowModLoop (cur k P : ℕ) : ℕ :=
  if P = 0 then 0
  else match k with
  | 0 => cur
  | k' + 1 => f2SqPowModLoop (f2MulMod cur cur P) k' P

/-- Iterated Frobenius squaring `a^(2^k) mod P` in `(ZMod 2)[X]` (0 when `P = 0`). -/
def f2SqPowMod (a k P : ℕ) : ℕ :=
  if P = 0 then 0
  else f2SqPowModLoop (f2Rem a P) k P

private lemma f2SqPowModLoop_length_le (cur k P : ℕ) :
    (natEnc (f2SqPowModLoop cur k P)).length ≤ max (natEnc cur).length (natEnc P).length := by
  induction k generalizing cur with
  | zero =>
    unfold f2SqPowModLoop
    by_cases hP : P = 0 <;> simp [hP]
  | succ k ih =>
    unfold f2SqPowModLoop
    by_cases hP : P = 0
    · simp [hP]
    · simp only [hP, ↓reduceIte]
      have hm := f2MulMod_length_lt (a := cur) (b := cur) hP
      have hrec := ih (f2MulMod cur cur P)
      omega

private lemma f2SqPowModLoop_spec {P : ℕ} (hP : P ≠ 0) :
    ∀ (k cur : ℕ), (natEnc cur).length < (natEnc P).length →
      (natEnc (f2SqPowModLoop cur k P)).length < (natEnc P).length ∧
      natToPolyF2 (f2SqPowModLoop cur k P) = (natToPolyF2 cur) ^ (2 ^ k) % natToPolyF2 P := by
  intro k
  induction k with
  | zero =>
    intro cur hcur
    unfold f2SqPowModLoop; simp only [hP, ↓reduceIte]
    refine ⟨hcur, ?_⟩
    rw [pow_zero, pow_one]
    exact (polyF2_mod_eq_self_of_degree_lt ((natEnc_length_lt_iff_degree_lt hP).mp hcur)).symm
  | succ k ih =>
    intro cur hcur
    unfold f2SqPowModLoop; simp only [hP, ↓reduceIte]
    rcases ih (f2MulMod cur cur P) (f2MulMod_length_lt hP) with ⟨hlen, hpoly⟩
    refine ⟨hlen, ?_⟩
    rw [hpoly, natToPolyF2_f2MulMod, ← sq, polyF2_pow_mod, ← pow_mul, ← pow_succ']

/-- Exact algebraic specification of `f2SqPowMod`: for `P ≠ 0`,
`natToPolyF2 (f2SqPowMod a k P) = (natToPolyF2 a) ^ (2 ^ k) % natToPolyF2 P`. -/
theorem natToPolyF2_f2SqPowMod {a k P : ℕ} (hP : P ≠ 0) :
    natToPolyF2 (f2SqPowMod a k P) = (natToPolyF2 a) ^ (2 ^ k) % natToPolyF2 P := by
  unfold f2SqPowMod; simp only [hP, ↓reduceIte]
  rw [(f2SqPowModLoop_spec hP k (f2Rem a P) (f2Rem_length_lt hP)).2, natToPolyF2_f2Rem, polyF2_pow_mod]

lemma f2SqPowMod_length_lt {a k P : ℕ} (hP : P ≠ 0) :
    (natEnc (f2SqPowMod a k P)).length < (natEnc P).length := by
  unfold f2SqPowMod; simp only [hP, ↓reduceIte]
  exact (f2SqPowModLoop_spec hP k (f2Rem a P) (f2Rem_length_lt hP)).1

lemma f2SqPowMod_length_le (a k P : ℕ) :
    (natEnc (f2SqPowMod a k P)).length ≤ (natEnc P).length := by
  by_cases hP : P = 0
  · subst hP; simp [f2SqPowMod]
  · exact le_of_lt (f2SqPowMod_length_lt hP)

private def f2SqPowModStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.2 = 0) then .inr 0
  else if decide (x.2.1 = 0) then .inr x.1
  else .inl (f2MulMod x.1 x.1 x.2.2, (x.2.1 - 1, x.2.2))

private noncomputable def tmF2SqPowModStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc) f2SqPowModStepFn :=
  let mSq := TM2Spec.comp (TM2Spec.pair tmProj3_1 (TM2Spec.pair tmProj3_1 tmProj3_3)) tmF2MulMod
  let mNext := TM2Spec.comp
    (TM2Spec.pair mSq (TM2Spec.pair (TM2Spec.comp tmProj3_2 tmSub1) tmProj3_3))
    (tmInl nat3Enc natEnc)
  let mRaw := TM2Spec.cond (TM2Spec.comp tmProj3_3 tmIsZero)
    (TM2Spec.comp (TM2Spec.const nat3Enc natEnc 0) (tmInr nat3Enc natEnc))
    (TM2Spec.cond (TM2Spec.comp tmProj3_2 tmIsZero)
      (TM2Spec.comp tmProj3_1 (tmInr nat3Enc natEnc)) mNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmF2SqPowModStep :
    HasTS
      (fun x : ℕ × (ℕ × ℕ) =>
        ((natEnc x.1).length + (natEnc x.2.2).length + 1) ^ 2 + (nat3Enc x).length + 1)
      (fun x : ℕ × (ℕ × ℕ) => (nat3Enc x).length + 1)
      tmF2SqPowModStep := by
  let F : ℕ × (ℕ × ℕ) → ℕ := fun x => ((natEnc x.1).length + (natEnc x.2.2).length + 1) ^ 2
  have hV := validTL_add_enc nat3Enc F
  have hSq : HasTS (fun x => F x + (nat3Enc x).length + 1) (fun x => (nat3Enc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 (TM2Spec.pair tmProj3_1 tmProj3_3)) tmF2MulMod) :=
    hasTS_comp_gen hV 4
      (fun x => by
        dsimp only [F]
        have hle : (natEnc x.1).length + (natEnc x.1).length + (natEnc x.2.2).length + 1 ≤
            2 * ((natEnc x.1).length + (natEnc x.2.2).length + 1) := by omega
        calc _ ≤ (2 * ((natEnc x.1).length + (natEnc x.2.2).length + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
          _ = 4 * ((natEnc x.1).length + (natEnc x.2.2).length + 1) ^ 2 := by ring
          _ ≤ _ := by omega)
      (fun x => by dsimp only; rw [nat3Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj3_1 (isLin_pair isLin_tmProj3_1 isLin_tmProj3_3)))
      hasTS_tmF2MulMod
  have hNext := hasTS_comp_lin hV
    (hasTS_pair hV hSq (hasTS_of_isLin hV (isLin_pair (isLin_comp isLin_tmProj3_2 isLin_tmSub1) isLin_tmProj3_3)))
    (isLin_inl nat3Enc natEnc)
  exact hasTS_weaken (fun _ => rfl)
    (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj3_3 isLin_tmIsZero))
      (hasTS_of_isLin hV (isLin_comp (isLin_const nat3Enc natEnc 0) (isLin_inr _ _)))
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj3_2 isLin_tmIsZero))
        (hasTS_of_isLin hV (isLin_comp isLin_tmProj3_1 (isLin_inr _ _))) hNext))

private noncomputable def tmF2SqPowModLoop :
    TM2Spec nat3Enc natEnc (fun x => f2SqPowModLoop x.1 x.2.1 x.2.2) :=
  let B : ℕ × (ℕ × ℕ) → ℕ := fun x => max (natEnc x.1).length (natEnc x.2.2).length
  let W : ℕ × (ℕ × ℕ) → ℕ := fun x => 4 * B x + 2 * (natEnc x.2.1).length + 6
  let Tmax : ℕ × (ℕ × ℕ) → ℕ := fun x => (2 * B x + 1) ^ 2 + W x + 1
  tmLoopTS (fun x => f2SqPowModLoop x.1 x.2.1 x.2.2) tmF2SqPowModStep hasTS_tmF2SqPowModStep
    (fun x₀ y => y.2.2 = x₀.2.2 ∧ (natEnc y.1).length ≤ B x₀ ∧ y.2.1 ≤ x₀.2.1)
    (fun y => y.2.1)
    (fun x₀ => x₀.2.1 + 1)
    Tmax W
    (fun _ => ⟨rfl, le_max_left _ _, le_rfl⟩)
    (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hyP, hy1, hyk⟩
      have hPB : (natEnc y.2.2).length ≤ B x₀ := by rw [hyP]; exact le_max_right _ _
      have hykL : (natEnc y.2.1).length ≤ (natEnc x₀.2.1).length := natEnc_length_mono hyk
      have hy3 : (nat3Enc y).length + 1 ≤ W x₀ := by rw [nat3Enc_len]; dsimp only [W]; omega
      have hsq : ((natEnc y.1).length + (natEnc y.2.2).length + 1) ^ 2 ≤ (2 * B x₀ + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      refine ⟨by dsimp only [Tmax]; omega, hy3, by omega, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [f2SqPowModStepFn]
      by_cases hP : y.2.2 = 0
      · simp only [hP, decide_true, ↓reduceIte]; unfold f2SqPowModLoop; simp
      · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hk : y.2.1 with
        | zero =>
          simp only [decide_true, ↓reduceIte]; unfold f2SqPowModLoop; simp [hP]
        | succ k' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, Nat.add_sub_cancel]
          have hm := f2MulMod_length_lt (a := y.1) (b := y.1) hP
          refine ⟨⟨hyP, by omega, by omega⟩, ?_, by omega⟩
          conv_rhs => unfold f2SqPowModLoop
          simp [hP])

private lemma hasTS_tmF2SqPowModLoop :
    HasTS
      (fun x : ℕ × (ℕ × ℕ) =>
        (x.2.1 + 1) * ((max (natEnc x.1).length (natEnc x.2.2).length + 1) ^ 2 +
          (natEnc x.2.1).length + 1))
      (fun x : ℕ × (ℕ × ℕ) =>
        max (natEnc x.1).length (natEnc x.2.2).length + (natEnc x.2.1).length + 1)
      tmF2SqPowModLoop := by
  unfold tmF2SqPowModLoop
  refine hasTS_mono 24 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
    ⟨1, fun x => by dsimp only; have := f2SqPowModLoop_length_le x.1 x.2.1 x.2.2; omega⟩)
  · intro x
    dsimp only
    set B := max (natEnc x.1).length (natEnc x.2.2).length
    set K := (natEnc x.2.1).length
    have hx3 : (nat3Enc x).length ≤ 4 * B + 2 * K + 4 := by rw [nat3Enc_len]; dsimp only [B, K]; omega
    have hBsq : (2 * B + 1) ^ 2 ≤ 4 * (B + 1) ^ 2 := by nlinarith
    have hBlin : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
    have hStep : (2 * B + 1) ^ 2 + (4 * B + 2 * K + 6) + 1 + 1 ≤ 12 * ((B + 1) ^ 2 + K + 1) := by
      clear * - hBsq hBlin; omega
    have hMul : (x.2.1 + 1) * ((2 * B + 1) ^ 2 + (4 * B + 2 * K + 6) + 1 + 1) ≤
        12 * ((x.2.1 + 1) * ((B + 1) ^ 2 + K + 1)) := by
      calc _ ≤ (x.2.1 + 1) * (12 * ((B + 1) ^ 2 + K + 1)) := Nat.mul_le_mul_left _ hStep
        _ = 12 * ((x.2.1 + 1) * ((B + 1) ^ 2 + K + 1)) := by ring
    have h1 : (B + 1) ^ 2 + K + 1 ≤ (x.2.1 + 1) * ((B + 1) ^ 2 + K + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hTail : (4 * B + 2 * K + 6) + (nat3Enc x).length + 1 ≤ 12 * ((x.2.1 + 1) * ((B + 1) ^ 2 + K + 1)) := by
      clear * - hx3 hBlin h1; omega
    clear * - hMul hTail; omega
  · intro x
    dsimp only
    set B := max (natEnc x.1).length (natEnc x.2.2).length
    set K := (natEnc x.2.1).length
    have hx3 : (nat3Enc x).length ≤ 4 * B + 2 * K + 4 := by rw [nat3Enc_len]; dsimp only [B, K]; omega
    omega

/-- Table-free iterated Frobenius squaring `(a, (k, P)) ↦ f2SqPowMod a k P` in `(ZMod 2)[X]`. -/
noncomputable def tmF2SqPowMod : TM2Spec nat3Enc natEnc (fun p => f2SqPowMod p.1 p.2.1 p.2.2) :=
  let mInit := TM2Spec.pair
    (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem)
    (TM2Spec.pair tmProj3_2 tmProj3_3)
  let mFull := TM2Spec.cond (TM2Spec.comp tmProj3_3 tmIsZero)
    (TM2Spec.const nat3Enc natEnc 0)
    (TM2Spec.comp mInit tmF2SqPowModLoop)
  mFull.weaken
    (fun p => by dsimp only [f2SqPowMod, mFull, mInit]; by_cases hP : p.2.2 = 0 <;> simp [hP])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmF2SqPowMod :
    HasTS
      (fun p : ℕ × (ℕ × ℕ) =>
        (p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 +
          (natEnc p.2.1).length + 1))
      (fun p : ℕ × (ℕ × ℕ) =>
        (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1)
      tmF2SqPowMod := by
  let F : ℕ × (ℕ × ℕ) → ℕ := fun p =>
    (p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 + (natEnc p.2.1).length + 1)
  have hV := validTL_add_enc nat3Enc F
  have hRem : HasTS (fun p => F p + (nat3Enc p).length + 1) (fun p => (nat3Enc p).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem) :=
    hasTS_comp_gen hV 1
      (fun p => by
        dsimp only [F]
        have h1 : ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 ≤
            (p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 + (natEnc p.2.1).length + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
        clear * - h1; omega)
      (fun p => by dsimp only; rw [nat3Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj3_1 isLin_tmProj3_3))
      hasTS_tmF2Rem
  have hInit := hasTS_pair hV hRem (hasTS_of_isLin hV (isLin_pair isLin_tmProj3_2 isLin_tmProj3_3))
  have hLoop := hasTS_comp_gen hV 1
    (fun p => by
      dsimp only [F]
      have hr := f2Rem_length_le p.1 p.2.2
      have hB : max (natEnc (f2Rem p.1 p.2.2)).length (natEnc p.2.2).length + 1 ≤
          (natEnc p.1).length + (natEnc p.2.2).length + 1 := by omega
      have hBsq := Nat.pow_le_pow_left hB 2
      have hMul := Nat.mul_le_mul_left (p.2.1 + 1) (by omega :
        (max (natEnc (f2Rem p.1 p.2.2)).length (natEnc p.2.2).length + 1) ^ 2 + (natEnc p.2.1).length + 1 ≤
        ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 + (natEnc p.2.1).length + 1)
      clear * - hMul; omega)
    (fun p => by dsimp only; have := f2Rem_length_le p.1 p.2.2; rw [nat3Enc_len]; omega)
    hInit hasTS_tmF2SqPowModLoop
  unfold tmF2SqPowMod
  refine hasTS_mono 8 ?_ ?_ (hasTS_weaken _
    (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj3_3 isLin_tmIsZero))
      (hasTS_of_isLin hV (isLin_const nat3Enc natEnc 0)) hLoop))
  · intro p
    dsimp only [F]; rw [nat3Enc_len]
    set A := (natEnc p.1).length + (natEnc p.2.2).length + 1
    set K := (natEnc p.2.1).length
    have hAsq : A ≤ A ^ 2 := by dsimp only [A]; nlinarith
    have h1 : A ^ 2 + K + 1 ≤ (p.2.1 + 1) * (A ^ 2 + K + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hEnc : 2 * (natEnc p.1).length + 2 * K + (natEnc p.2.2).length + 4 + 1 ≤ 5 * (A ^ 2 + K + 1) := by
      dsimp only [A] at hAsq ⊢; clear * - hAsq; omega
    clear * - h1 hEnc; omega
  · intro p; rw [nat3Enc_len]; omega

lemma tmF2SqPowMod_timeOf_le :
    ∃ C : ℕ, ∀ p : ℕ × (ℕ × ℕ),
      tmF2SqPowMod.timeOf p ≤
        C * ((p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 +
          (natEnc p.2.1).length + 1)) + C := by
  rcases hasTS_tmF2SqPowMod with ⟨C, hC⟩
  exact ⟨C, fun p => le_trans (hC p).1 (Nat.le_add_right _ C)⟩

lemma tmF2SqPowMod_spaceOf_le :
    ∃ C : ℕ, ∀ p : ℕ × (ℕ × ℕ),
      tmF2SqPowMod.spaceOf p ≤
        C * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + C := by
  rcases hasTS_tmF2SqPowMod with ⟨C, hC⟩
  exact ⟨C, fun p => le_trans (hC p).2.1 (Nat.le_add_right _ C)⟩

/-! ## Section 4: Euclidean Polynomial GCD in $\mathbb{F}_2[x]$ (`f2Gcd`, `tmF2Gcd`) -/

/-- Euclidean polynomial GCD in `(ZMod 2)[X]`. -/
def f2Gcd (a b : ℕ) : ℕ :=
  if _h : b = 0 then a
  else f2Gcd b (f2Rem a b)
termination_by (natEnc b).length
decreasing_by exact f2Rem_length_lt _h

lemma f2Gcd_length_le (a b : ℕ) :
    (natEnc (f2Gcd a b)).length ≤ max (natEnc a).length (natEnc b).length := by
  generalize hk : (natEnc b).length = k
  induction k using Nat.strong_induction_on generalizing a b with
  | h k ih =>
    rw [f2Gcd]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceDIte]; exact le_max_left _ _
    · simp only [hb, ↓reduceDIte]
      have hlt : (natEnc (f2Rem a b)).length < k := hk ▸ f2Rem_length_lt hb
      have hrec := ih _ hlt b (f2Rem a b) rfl
      omega

private lemma dvd_natToPolyF2_f2Gcd_iff (a b : ℕ) (d : Polynomial (ZMod 2)) :
    d ∣ natToPolyF2 (f2Gcd a b) ↔ d ∣ natToPolyF2 a ∧ d ∣ natToPolyF2 b := by
  generalize hk : (natEnc b).length = k
  induction k using Nat.strong_induction_on generalizing a b with
  | h k ih =>
    rw [f2Gcd]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceDIte, natToPolyF2_zero, dvd_zero, and_true]
    · simp only [hb, ↓reduceDIte]
      have hlt : (natEnc (f2Rem a b)).length < k := hk ▸ f2Rem_length_lt hb
      rw [ih _ hlt b (f2Rem a b) rfl, natToPolyF2_f2Rem]
      have hdiv := EuclideanDomain.div_add_mod (natToPolyF2 a) (natToPolyF2 b)
      constructor
      · rintro ⟨hdb, hdr⟩
        refine ⟨?_, hdb⟩
        rw [← hdiv]
        exact dvd_add (dvd_mul_of_dvd_left hdb _) hdr
      · rintro ⟨hda, hdb⟩
        refine ⟨hdb, ?_⟩
        have hrem : natToPolyF2 a % natToPolyF2 b =
            natToPolyF2 a - natToPolyF2 b * (natToPolyF2 a / natToPolyF2 b) :=
          eq_sub_of_add_eq' hdiv
        rw [hrem]
        exact dvd_sub hda (dvd_mul_of_dvd_left hdb _)

/-- Exact coprimality characterization of `f2Gcd` in `(ZMod 2)[X]`. -/
theorem f2Gcd_eq_one_iff_isCoprime (a b : ℕ) :
    f2Gcd a b = 1 ↔ IsCoprime (natToPolyF2 a) (natToPolyF2 b) := by
  constructor
  · intro h1
    rw [← EuclideanDomain.gcd_isUnit_iff]
    have hdvd : EuclideanDomain.gcd (natToPolyF2 a) (natToPolyF2 b) ∣ natToPolyF2 (f2Gcd a b) :=
      (dvd_natToPolyF2_f2Gcd_iff a b _).mpr
        ⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩
    rw [h1, natToPolyF2_one] at hdvd
    exact isUnit_of_dvd_one hdvd
  · intro hcop
    have hboth := (dvd_natToPolyF2_f2Gcd_iff a b (natToPolyF2 (f2Gcd a b))).mp dvd_rfl
    have hu : IsUnit (natToPolyF2 (f2Gcd a b)) := hcop.isUnit_of_dvd' hboth.1 hboth.2
    have hpoly : natToPolyF2 (f2Gcd a b) = natToPolyF2 1 := by
      rw [natToPolyF2_one]; exact isUnit_polyF2_iff.mp hu
    exact natToPolyF2_injective hpoly

private def f2GcdStepFn (x : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if decide (x.2 = 0) then .inr x.1 else .inl (x.2, f2Rem x.1 x.2)

private noncomputable def tmF2GcdStep :
    TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) f2GcdStepFn :=
  let mRaw := TM2Spec.cond (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero)
    (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc))
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) tmF2Rem) (tmInl nat2Enc natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isQuad_tmF2GcdStep : IsQuad tmF2GcdStep :=
  hasTS_weaken (fun _ => rfl)
    (isQuad_cond
      (isQuad_of_isLin (isLin_comp (isLin_snd _ _) isLin_tmIsZero))
      (isQuad_of_isLin (isLin_comp (isLin_fst _ _) (isLin_inr _ _)))
      (isQuad_comp (isQuad_pair (isQuad_of_isLin (isLin_snd _ _)) isQuad_tmF2Rem)
        (isQuad_of_isLin (isLin_inl _ _))))

/-- Table-free Euclidean polynomial GCD `(a, b) ↦ f2Gcd a b` in `(ZMod 2)[X]`. -/
noncomputable def tmF2Gcd : TM2Spec nat2Enc natEnc (fun p => f2Gcd p.1 p.2) :=
  let W : ℕ × ℕ → ℕ := fun p => 3 * max (natEnc p.1).length (natEnc p.2).length + 3
  tmLoopTS (fun p => f2Gcd p.1 p.2) tmF2GcdStep isQuad_tmF2GcdStep
    (fun p₀ y => (natEnc y.1).length ≤ max (natEnc p₀.1).length (natEnc p₀.2).length ∧
      (natEnc y.2).length ≤ max (natEnc p₀.1).length (natEnc p₀.2).length)
    (fun y => (natEnc y.2).length)
    (fun p₀ => (natEnc p₀.2).length + 1)
    (fun p₀ => (W p₀) ^ 2) W
    (fun _ => ⟨le_max_left _ _, le_max_right _ _⟩)
    (fun _ => le_rfl)
    (fun p₀ y hy => by
      have hy2 : (nat2Enc y).length + 1 ≤ W p₀ := by rw [nat2Enc_len]; dsimp only [W]; omega
      have hsq : ((nat2Enc y).length + 1) ^ 2 ≤ (W p₀) ^ 2 := Nat.pow_le_pow_left hy2 2
      have hWsq : W p₀ ≤ (W p₀) ^ 2 := by dsimp only [W]; nlinarith
      refine ⟨hsq, hy2, by omega, hWsq, ?_⟩
      dsimp only [f2GcdStepFn]
      by_cases hb : y.2 = 0
      · simp only [hb, decide_true, ↓reduceIte]; conv_rhs => rw [f2Gcd]; simp [hb]
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlt := f2Rem_length_lt (a := y.1) hb
        refine ⟨⟨hy.2, by omega⟩, ?_, hlt⟩
        conv_rhs => rw [f2Gcd]; simp [hb])

private lemma hasTS_tmF2Gcd :
    HasTS (fun p : ℕ × ℕ => ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 3)
      (fun p : ℕ × ℕ => (natEnc p.1).length + (natEnc p.2).length + 1) tmF2Gcd := by
  unfold tmF2Gcd
  refine hasTS_mono 20 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
    ⟨1, fun p => by have := f2Gcd_length_le p.1 p.2; omega⟩)
  · intro p
    dsimp only
    set L := (natEnc p.1).length + (natEnc p.2).length + 1
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hW : 3 * max (natEnc p.1).length (natEnc p.2).length + 3 ≤ 3 * L := by dsimp only [L]; omega
    have hWsq : (3 * max (natEnc p.1).length (natEnc p.2).length + 3) ^ 2 + 1 ≤ 10 * L ^ 2 := by
      have h1 : 1 ≤ L ^ 2 := by nlinarith
      have h2 : (3 * max (natEnc p.1).length (natEnc p.2).length + 3) ^ 2 ≤ 9 * L ^ 2 := by
        calc _ ≤ (3 * L) ^ 2 := Nat.pow_le_pow_left hW 2
          _ = 9 * L ^ 2 := by ring
      clear * - h1 h2; omega
    have hK : (natEnc p.2).length + 1 ≤ L := by dsimp only [L]; omega
    have hMul : ((natEnc p.2).length + 1) * ((3 * max (natEnc p.1).length (natEnc p.2).length + 3) ^ 2 + 1) ≤
        10 * L ^ 3 := by
      calc _ ≤ L * (10 * L ^ 2) := Nat.mul_le_mul hK hWsq
        _ = 10 * L ^ 3 := by ring
    have hLcube : L ≤ L ^ 3 := by nlinarith
    have hp2 : (nat2Enc p).length ≤ 3 * L := by rw [nat2Enc_len]; dsimp only [L]; omega
    clear * - hMul hW hp2 hLcube; omega
  · intro p
    rw [nat2Enc_len]; omega

lemma tmF2Gcd_timeOf_le :
    ∃ C : ℕ, ∀ p : ℕ × ℕ,
      tmF2Gcd.timeOf p ≤ C * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 3 + C := by
  rcases hasTS_tmF2Gcd with ⟨C, hC⟩
  exact ⟨C, fun p => le_trans (hC p).1 (Nat.le_add_right _ C)⟩

lemma tmF2Gcd_spaceOf_le :
    ∃ C : ℕ, ∀ p : ℕ × ℕ,
      tmF2Gcd.spaceOf p ≤ C * ((natEnc p.1).length + (natEnc p.2).length + 1) + C := by
  rcases hasTS_tmF2Gcd with ⟨C, hC⟩
  exact ⟨C, fun p => le_trans (hC p).2.1 (Nat.le_add_right _ C)⟩

/-! ## Section 5: Frobenius-Chain Inversion in $\mathbb{F}_{2^R}$ (`f2Inv`, `tmF2Inv`) -/

/-- Frobenius-chain loop computing `(acc * cur^(2^(rem+1) - 2)) mod P` (0 when `P = 0`). -/
def f2InvLoop (acc cur rem P : ℕ) : ℕ :=
  if P = 0 then 0
  else match rem with
  | 0 => acc
  | r + 1 =>
    let cur' := f2MulMod cur cur P
    let acc' := f2MulMod acc cur' P
    f2InvLoop acc' cur' r P

/-- Multiplicative inverse `a^(2^R - 2) mod P` in `𝔽_{2^R} = 𝔽₂[X]/(P)` (0 when `P = 0`). -/
def f2Inv (a R P : ℕ) : ℕ :=
  if P = 0 then 0
  else f2InvLoop (f2Rem 1 P) (f2Rem a P) (R - 1) P

private lemma f2InvLoop_length_le (acc cur rem P : ℕ) :
    (natEnc (f2InvLoop acc cur rem P)).length ≤ max (natEnc acc).length (natEnc P).length := by
  induction rem generalizing acc cur with
  | zero =>
    unfold f2InvLoop
    by_cases hP : P = 0 <;> simp [hP]
  | succ r ih =>
    unfold f2InvLoop
    by_cases hP : P = 0
    · simp [hP]
    · simp only [hP, ↓reduceIte]
      have hrec := ih (f2MulMod acc (f2MulMod cur cur P) P) (f2MulMod cur cur P)
      have hm := f2MulMod_length_lt (a := acc) (b := f2MulMod cur cur P) hP
      omega

private lemma f2InvLoop_spec {P : ℕ} (hP : P ≠ 0) :
    ∀ (rem acc cur : ℕ), (natEnc acc).length < (natEnc P).length →
      (natEnc (f2InvLoop acc cur rem P)).length < (natEnc P).length ∧
      natToPolyF2 (f2InvLoop acc cur rem P) =
        (natToPolyF2 acc * (natToPolyF2 cur) ^ (2 ^ (rem + 1) - 2)) % natToPolyF2 P := by
  intro rem
  induction rem with
  | zero =>
    intro acc cur hacc
    unfold f2InvLoop; simp only [hP, ↓reduceIte]
    refine ⟨hacc, ?_⟩
    have h0 : 2 ^ (0 + 1) - 2 = 0 := rfl
    rw [h0, pow_zero, mul_one]
    exact (polyF2_mod_eq_self_of_degree_lt ((natEnc_length_lt_iff_degree_lt hP).mp hacc)).symm
  | succ r ih =>
    intro acc cur hacc
    unfold f2InvLoop; simp only [hP, ↓reduceIte]
    set cur' := f2MulMod cur cur P
    set acc' := f2MulMod acc cur' P
    rcases ih acc' cur' (f2MulMod_length_lt hP) with ⟨hlen, hpoly⟩
    refine ⟨hlen, ?_⟩
    rw [hpoly]
    have hcur' : natToPolyF2 cur' = (natToPolyF2 cur ^ 2) % natToPolyF2 P := by
      dsimp only [cur']; rw [natToPolyF2_f2MulMod, sq]
    have hacc' : natToPolyF2 acc' = (natToPolyF2 acc * natToPolyF2 cur ^ 2) % natToPolyF2 P := by
      dsimp only [acc']; rw [natToPolyF2_f2MulMod, hcur', polyF2_mul_mod_right]
    rw [hacc', hcur', polyF2_mul_mod_left, ← polyF2_mul_mod_right _ (((natToPolyF2 cur ^ 2) % natToPolyF2 P) ^ _),
      polyF2_pow_mod, polyF2_mul_mod_right, ← pow_mul, mul_assoc, ← pow_add]
    have hexp : 2 + 2 * (2 ^ (r + 1) - 2) = 2 ^ (r + 1 + 1) - 2 := by
      have hge : 2 ≤ 2 ^ (r + 1) := by
        have := Nat.one_le_pow r 2 (by decide)
        rw [Nat.pow_succ]; omega
      rw [Nat.pow_succ]; omega
    rw [hexp]

theorem natToPolyF2_f2Inv {a R P : ℕ} (hP : P ≠ 0) (hR : 1 ≤ R) :
    natToPolyF2 (f2Inv a R P) = (natToPolyF2 a) ^ (2 ^ R - 2) % natToPolyF2 P := by
  unfold f2Inv; simp only [hP, ↓reduceIte]
  have hspec := (f2InvLoop_spec hP (R - 1) (f2Rem 1 P) (f2Rem a P) (f2Rem_length_lt hP)).2
  have hRsub : R - 1 + 1 = R := by omega
  rw [hRsub] at hspec
  rw [hspec, natToPolyF2_f2Rem, natToPolyF2_f2Rem, natToPolyF2_one, polyF2_mul_mod_left, one_mul,
    polyF2_pow_mod]

/-- Exact multiplicative-inverse correctness in `𝔽_{2^R} = 𝔽₂[X]/(P)`:
if `natToPolyF2 P` is irreducible of degree `R ≥ 1` and `0 < a < 2^R`,
then `f2MulMod a (f2Inv a R P) P = 1`. -/
theorem f2MulMod_f2Inv_eq_one {a R P : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R)
    (hR : 1 ≤ R) (ha0 : 0 < a) (ha : a < 2 ^ R) :
    f2MulMod a (f2Inv a R P) P = 1 := by
  have hP0 : natToPolyF2 P ≠ 0 := hIrr.ne_zero
  have hP : P ≠ 0 := fun h => hP0 (by rw [h, natToPolyF2_zero])
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hcard_nat : Nat.card (AdjoinRoot (natToPolyF2 P)) = 2 ^ R := by
    rw [adjoinRoot_card_eq hP0, hdeg]
  have _ : Finite (AdjoinRoot (natToPolyF2 P)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_nat]; positivity)
  let _ : Fintype (AdjoinRoot (natToPolyF2 P)) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot (natToPolyF2 P)) = 2 ^ R := by
    rw [← Nat.card_eq_fintype_card, hcard_nat]
  set α : AdjoinRoot (natToPolyF2 P) := AdjoinRoot.mk (natToPolyF2 P) (natToPolyF2 a)
  have hα0 : α ≠ 0 := by
    intro h0
    have hdvd : natToPolyF2 P ∣ natToPolyF2 a := AdjoinRoot.mk_eq_zero.mp h0
    have ha_ne : natToPolyF2 a ≠ 0 := fun h => by
      have := natToPolyF2_eq_zero_iff.mp h; omega
    have hle : (natToPolyF2 P).natDegree ≤ (natToPolyF2 a).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd ha_ne
    have halog : (natToPolyF2 a).natDegree < R := by
      rw [natToPolyF2_natDegree (by omega)]
      exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ha
    omega
  let uα : (AdjoinRoot (natToPolyF2 P))ˣ := Units.mk0 α hα0
  have hu_pow : uα ^ (2 ^ R - 1) = 1 := by
    have hcu : Fintype.card (AdjoinRoot (natToPolyF2 P))ˣ = 2 ^ R - 1 := by
      rw [Fintype.card_units, hcard]
    rw [← hcu]; exact pow_card_eq_one
  have hα_pow : α ^ (2 ^ R - 1) = 1 := by
    simpa [uα] using congr_arg (fun u : (AdjoinRoot (natToPolyF2 P))ˣ => (u : AdjoinRoot (natToPolyF2 P))) hu_pow
  have hdvd1 : natToPolyF2 P ∣ ((natToPolyF2 a) ^ (2 ^ R - 1) - 1) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one]
    exact sub_eq_zero.mpr hα_pow
  have hmod1 : (natToPolyF2 a) ^ (2 ^ R - 1) % natToPolyF2 P = 1 % natToPolyF2 P :=
    (polyF2_dvd_sub_iff_mod_eq hP0).mp hdvd1
  have h1mod : (1 : Polynomial (ZMod 2)) % natToPolyF2 P = 1 := by
    apply polyF2_mod_eq_self_of_degree_lt
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hP0, hdeg]
    exact_mod_cast hR
  apply natToPolyF2_injective
  rw [natToPolyF2_f2MulMod, natToPolyF2_f2Inv hP hR, polyF2_mul_mod_right, ← pow_succ']
  have hexp : 2 ^ R - 2 + 1 = 2 ^ R - 1 := by
    have : 2 ≤ 2 ^ R := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) hR
    omega
  rw [hexp, hmod1, h1mod, natToPolyF2_one]

private def f2InvStepFn (x : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.2 = 0) then .inr 0
  else if decide (x.2.1 = 0) then .inr x.1.1
  else
    let cur' := f2MulMod x.1.2 x.1.2 x.2.2
    let acc' := f2MulMod x.1.1 cur' x.2.2
    .inl ((acc', cur'), (x.2.1 - 1, x.2.2))

private noncomputable def tmF2InvStep :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) f2InvStepFn :=
  let mCur' := TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.pair tmProj4_2 tmProj4_4)) tmF2MulMod
  let mStage1 := TM2Spec.pair (TM2Spec.pair tmProj4_1 mCur')
    (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmSub1) tmProj4_4)
  let mAcc' := TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) tmF2MulMod
  let mStage2 := TM2Spec.pair (TM2Spec.pair mAcc' tmProj4_2) (TM2Spec.snd nat2Enc nat2Enc)
  let mNext := TM2Spec.comp (TM2Spec.comp mStage1 mStage2) (tmInl nat4Enc natEnc)
  let mRaw := TM2Spec.cond (TM2Spec.comp tmProj4_4 tmIsZero)
    (TM2Spec.comp (TM2Spec.const nat4Enc natEnc 0) (tmInr nat4Enc natEnc))
    (TM2Spec.cond (TM2Spec.comp tmProj4_3 tmIsZero)
      (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc)) mNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmF2InvStep :
    HasTS
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) ^ 2 +
          (nat4Enc x).length + 1)
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (nat4Enc x).length + 1)
      tmF2InvStep := by
  let F : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) ^ 2
  have hV := validTL_add_enc nat4Enc F
  have hCur' : HasTS (fun x => F x + (nat4Enc x).length + 1) (fun x => (nat4Enc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.pair tmProj4_2 tmProj4_4)) tmF2MulMod) :=
    hasTS_comp_gen hV 4
      (fun x => by
        dsimp only [F]
        have hle : (natEnc x.1.2).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1 ≤
            2 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) := by omega
        calc _ ≤ (2 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1)) ^ 2 :=
              Nat.pow_le_pow_left hle 2
          _ = 4 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) ^ 2 := by ring
          _ ≤ _ := by omega)
      (fun x => by dsimp only; rw [nat4Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj4_2 (isLin_pair isLin_tmProj4_2 isLin_tmProj4_4)))
      hasTS_tmF2MulMod
  have hStage1 := hasTS_pair hV (hasTS_pair hV (hasTS_of_isLin hV isLin_tmProj4_1) hCur')
    (hasTS_of_isLin hV (isLin_pair (isLin_comp isLin_tmProj4_3 isLin_tmSub1) isLin_tmProj4_4))
  have hAcc' : HasTS (fun x => F x + (nat4Enc x).length + 1) (fun x => (nat4Enc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) tmF2MulMod) :=
    hasTS_comp_gen hV 1
      (fun x => by dsimp only [F]; omega)
      (fun x => by dsimp only; rw [nat4Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj4_1 (isLin_pair isLin_tmProj4_2 isLin_tmProj4_4)))
      hasTS_tmF2MulMod
  have hStage2 := hasTS_pair hV (hasTS_pair hV hAcc' (hasTS_of_isLin hV isLin_tmProj4_2))
    (hasTS_of_isLin hV (isLin_snd nat2Enc nat2Enc))
  have hBoth := hasTS_comp_gen hV 16
    (fun x => by
      dsimp only [F]
      have hm := f2MulMod_length_le x.1.2 x.1.2 x.2.2
      have hs := natEnc_length_sub_le x.2.1 1
      have hle : (natEnc x.1.1).length + (natEnc (f2MulMod x.1.2 x.1.2 x.2.2)).length +
          (natEnc x.2.2).length + 1 ≤
          2 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) := by omega
      have hsq : ((natEnc x.1.1).length + (natEnc (f2MulMod x.1.2 x.1.2 x.2.2)).length +
          (natEnc x.2.2).length + 1) ^ 2 ≤
          4 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) ^ 2 := by
        calc _ ≤ (2 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1)) ^ 2 :=
              Nat.pow_le_pow_left hle 2
          _ = 4 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1) ^ 2 := by ring
      have h4 : (nat4Enc ((x.1.1, f2MulMod x.1.2 x.1.2 x.2.2), (x.2.1 - 1, x.2.2))).length + 1 ≤
          2 * ((nat4Enc x).length + 1) := by rw [nat4Enc_len, nat4Enc_len]; dsimp only; omega
      clear * - hsq h4; omega)
    (fun x => by
      dsimp only
      have hm := f2MulMod_length_le x.1.2 x.1.2 x.2.2
      have hs := natEnc_length_sub_le x.2.1 1
      rw [nat4Enc_len, nat4Enc_len]; dsimp only; omega)
    hStage1 hStage2
  have hNext := hasTS_comp_lin hV hBoth (isLin_inl nat4Enc natEnc)
  exact hasTS_weaken (fun _ => rfl)
    (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj4_4 isLin_tmIsZero))
      (hasTS_of_isLin hV (isLin_comp (isLin_const nat4Enc natEnc 0) (isLin_inr _ _)))
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj4_3 isLin_tmIsZero))
        (hasTS_of_isLin hV (isLin_comp isLin_tmProj4_1 (isLin_inr _ _))) hNext))

private noncomputable def tmF2InvLoop :
    TM2Spec nat4Enc natEnc (fun x => f2InvLoop x.1.1 x.1.2 x.2.1 x.2.2) :=
  let B : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length
  let W : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x => 8 * B x + 2 * (natEnc x.2.1).length + 10
  let Tmax : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x => (3 * B x + 1) ^ 2 + W x + 1
  tmLoopTS (fun x => f2InvLoop x.1.1 x.1.2 x.2.1 x.2.2) tmF2InvStep hasTS_tmF2InvStep
    (fun x₀ y => y.2.2 = x₀.2.2 ∧ (natEnc y.1.1).length ≤ B x₀ ∧
      (natEnc y.1.2).length ≤ B x₀ ∧ y.2.1 ≤ x₀.2.1)
    (fun y => y.2.1)
    (fun x₀ => x₀.2.1 + 1)
    Tmax W
    (fun _ => ⟨rfl, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_rfl⟩)
    (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hyP, hy1, hy2, hyr⟩
      have hPB : (natEnc y.2.2).length ≤ B x₀ := by rw [hyP]; exact le_max_right _ _
      have hyrL : (natEnc y.2.1).length ≤ (natEnc x₀.2.1).length := natEnc_length_mono hyr
      have hy4 : (nat4Enc y).length + 1 ≤ W x₀ := by rw [nat4Enc_len]; dsimp only [W]; omega
      have hsq : ((natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.2).length + 1) ^ 2 ≤
          (3 * B x₀ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      refine ⟨by dsimp only [Tmax]; omega, hy4, by omega, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [f2InvStepFn]
      by_cases hP : y.2.2 = 0
      · simp only [hP, decide_true, ↓reduceIte]; unfold f2InvLoop; simp
      · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hr : y.2.1 with
        | zero => simp only [decide_true, ↓reduceIte]; unfold f2InvLoop; simp [hP]
        | succ r' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, Nat.add_sub_cancel]
          have hm1 := f2MulMod_length_lt (a := y.1.2) (b := y.1.2) hP
          have hm2 := f2MulMod_length_lt (a := y.1.1) (b := f2MulMod y.1.2 y.1.2 y.2.2) hP
          refine ⟨⟨hyP, by omega, by omega, by omega⟩, ?_, by omega⟩
          conv_rhs => unfold f2InvLoop
          simp [hP])

private lemma hasTS_tmF2InvLoop :
    HasTS
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        (x.2.1 + 1) *
          ((max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length + 1) ^ 2 +
            (natEnc x.2.1).length + 1))
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length +
          (natEnc x.2.1).length + 1)
      tmF2InvLoop := by
  unfold tmF2InvLoop
  refine hasTS_mono 40 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
    ⟨1, fun x => by dsimp only; have := f2InvLoop_length_le x.1.1 x.1.2 x.2.1 x.2.2; omega⟩)
  · intro x
    dsimp only
    set B := max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length
    set E := (natEnc x.2.1).length
    have hx4 : (nat4Enc x).length ≤ 8 * B + 2 * E + 8 := by rw [nat4Enc_len]; dsimp only [B, E]; omega
    have hBsq : (3 * B + 1) ^ 2 ≤ 9 * (B + 1) ^ 2 := by nlinarith
    have hBlin : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
    have hStep : (3 * B + 1) ^ 2 + (8 * B + 2 * E + 10) + 1 + 1 ≤ 20 * ((B + 1) ^ 2 + E + 1) := by
      clear * - hBsq hBlin; omega
    have hMul : (x.2.1 + 1) * ((3 * B + 1) ^ 2 + (8 * B + 2 * E + 10) + 1 + 1) ≤
        20 * ((x.2.1 + 1) * ((B + 1) ^ 2 + E + 1)) := by
      calc _ ≤ (x.2.1 + 1) * (20 * ((B + 1) ^ 2 + E + 1)) := Nat.mul_le_mul_left _ hStep
        _ = 20 * ((x.2.1 + 1) * ((B + 1) ^ 2 + E + 1)) := by ring
    have h1 : (B + 1) ^ 2 + E + 1 ≤ (x.2.1 + 1) * ((B + 1) ^ 2 + E + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hTail : (8 * B + 2 * E + 10) + (nat4Enc x).length + 1 ≤ 20 * ((x.2.1 + 1) * ((B + 1) ^ 2 + E + 1)) := by
      clear * - hx4 hBlin h1; omega
    clear * - hMul hTail; omega
  · intro x
    dsimp only
    set B := max (max (natEnc x.1.1).length (natEnc x.1.2).length) (natEnc x.2.2).length
    set E := (natEnc x.2.1).length
    have hx4 : (nat4Enc x).length ≤ 8 * B + 2 * E + 8 := by rw [nat4Enc_len]; dsimp only [B, E]; omega
    omega

/-- Table-free multiplicative inversion `(a, (R, P)) ↦ f2Inv a R P` in `𝔽_{2^R}`. -/
noncomputable def tmF2Inv : TM2Spec nat3Enc natEnc (fun p => f2Inv p.1 p.2.1 p.2.2) :=
  let mInit := TM2Spec.pair
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_3) tmF2Rem)
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem))
    (TM2Spec.pair (TM2Spec.comp tmProj3_2 tmSub1) tmProj3_3)
  let mFull := TM2Spec.cond (TM2Spec.comp tmProj3_3 tmIsZero)
    (TM2Spec.const nat3Enc natEnc 0)
    (TM2Spec.comp mInit tmF2InvLoop)
  mFull.weaken
    (fun p => by dsimp only [f2Inv, mFull, mInit]; by_cases hP : p.2.2 = 0 <;> simp [hP])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmF2Inv :
    HasTS
      (fun p : ℕ × (ℕ × ℕ) =>
        (p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 +
          (natEnc p.2.1).length + 1))
      (fun p : ℕ × (ℕ × ℕ) =>
        (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1)
      tmF2Inv := by
  let F : ℕ × (ℕ × ℕ) → ℕ := fun p =>
    (p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 + (natEnc p.2.1).length + 1)
  have hV := validTL_add_enc nat3Enc F
  have hRem1 : HasTS (fun p => F p + (nat3Enc p).length + 1) (fun p => (nat3Enc p).length + 1)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_3) tmF2Rem) :=
    hasTS_comp_gen hV 4
      (fun p => by
        dsimp only [F]; rw [natEnc_length_one]
        have h1 : 1 + (natEnc p.2.2).length + 1 ≤ 2 * ((natEnc p.1).length + (natEnc p.2.2).length + 1) := by omega
        have h2 : (1 + (natEnc p.2.2).length + 1) ^ 2 ≤ 4 * ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 := by
          calc _ ≤ (2 * ((natEnc p.1).length + (natEnc p.2.2).length + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 4 * ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 := by ring
        have h3 : ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 ≤
            (p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 + (natEnc p.2.1).length + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
        clear * - h2 h3; omega)
      (fun p => by dsimp only; rw [nat3Enc_len, natEnc_length_one]; omega)
      (hasTS_of_isLin hV (isLin_pair (isLin_const nat3Enc natEnc 1) isLin_tmProj3_3))
      hasTS_tmF2Rem
  have hRem2 : HasTS (fun p => F p + (nat3Enc p).length + 1) (fun p => (nat3Enc p).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem) :=
    hasTS_comp_gen hV 1
      (fun p => by
        dsimp only [F]
        have h3 : ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 ≤
            (p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 + (natEnc p.2.1).length + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
        clear * - h3; omega)
      (fun p => by dsimp only; rw [nat3Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj3_1 isLin_tmProj3_3))
      hasTS_tmF2Rem
  have hInit := hasTS_pair hV (hasTS_pair hV hRem1 hRem2)
    (hasTS_of_isLin hV (isLin_pair (isLin_comp isLin_tmProj3_2 isLin_tmSub1) isLin_tmProj3_3))
  have hLoop := hasTS_comp_gen hV 4
    (fun p => by
      dsimp only [F]
      have hr1 : (natEnc (f2Rem 1 p.2.2)).length ≤ 1 := by
        have := f2Rem_length_le 1 p.2.2; rw [natEnc_length_one] at this; exact this
      have hr2 := f2Rem_length_le p.1 p.2.2
      have hsub := natEnc_length_sub_le p.2.1 1
      set A := (natEnc p.1).length + (natEnc p.2.2).length + 1
      have hB : max (max (natEnc (f2Rem 1 p.2.2)).length (natEnc (f2Rem p.1 p.2.2)).length) (natEnc p.2.2).length + 1 ≤
          2 * A := by dsimp only [A]; omega
      have hBsq : (max (max (natEnc (f2Rem 1 p.2.2)).length (natEnc (f2Rem p.1 p.2.2)).length) (natEnc p.2.2).length + 1) ^ 2 ≤
          4 * A ^ 2 := by
        calc _ ≤ (2 * A) ^ 2 := Nat.pow_le_pow_left hB 2
          _ = 4 * A ^ 2 := by ring
      have hStep : (max (max (natEnc (f2Rem 1 p.2.2)).length (natEnc (f2Rem p.1 p.2.2)).length) (natEnc p.2.2).length + 1) ^ 2 +
          (natEnc (p.2.1 - 1)).length + 1 ≤ 4 * (A ^ 2 + (natEnc p.2.1).length + 1) := by omega
      have hMul : (p.2.1 - 1 + 1) * ((max (max (natEnc (f2Rem 1 p.2.2)).length (natEnc (f2Rem p.1 p.2.2)).length) (natEnc p.2.2).length + 1) ^ 2 +
          (natEnc (p.2.1 - 1)).length + 1) ≤ 4 * ((p.2.1 + 1) * (A ^ 2 + (natEnc p.2.1).length + 1)) := by
        calc _ ≤ (p.2.1 + 1) * (4 * (A ^ 2 + (natEnc p.2.1).length + 1)) := Nat.mul_le_mul (by omega) hStep
          _ = 4 * ((p.2.1 + 1) * (A ^ 2 + (natEnc p.2.1).length + 1)) := by ring
      clear * - hMul; omega)
    (fun p => by
      dsimp only
      have hr1 : (natEnc (f2Rem 1 p.2.2)).length ≤ 1 := by
        have := f2Rem_length_le 1 p.2.2; rw [natEnc_length_one] at this; exact this
      have hr2 := f2Rem_length_le p.1 p.2.2
      have hsub := natEnc_length_sub_le p.2.1 1
      rw [nat3Enc_len]; omega)
    hInit hasTS_tmF2InvLoop
  unfold tmF2Inv
  refine hasTS_mono 8 ?_ ?_ (hasTS_weaken _
    (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj3_3 isLin_tmIsZero))
      (hasTS_of_isLin hV (isLin_const nat3Enc natEnc 0)) hLoop))
  · intro p
    dsimp only [F]; rw [nat3Enc_len]
    set A := (natEnc p.1).length + (natEnc p.2.2).length + 1
    set K := (natEnc p.2.1).length
    have hAsq : A ≤ A ^ 2 := by dsimp only [A]; nlinarith
    have h1 : A ^ 2 + K + 1 ≤ (p.2.1 + 1) * (A ^ 2 + K + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hEnc : 2 * (natEnc p.1).length + 2 * K + (natEnc p.2.2).length + 4 + 1 ≤ 5 * (A ^ 2 + K + 1) := by
      dsimp only [A] at hAsq ⊢; clear * - hAsq; omega
    clear * - h1 hEnc; omega
  · intro p; rw [nat3Enc_len]; omega

lemma tmF2Inv_timeOf_le :
    ∃ C : ℕ, ∀ p : ℕ × (ℕ × ℕ),
      tmF2Inv.timeOf p ≤
        C * ((p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 +
          (natEnc p.2.1).length + 1)) + C := by
  rcases hasTS_tmF2Inv with ⟨C, hC⟩
  exact ⟨C, fun p => le_trans (hC p).1 (Nat.le_add_right _ C)⟩

lemma tmF2Inv_spaceOf_le :
    ∃ C : ℕ, ∀ p : ℕ × (ℕ × ℕ),
      tmF2Inv.spaceOf p ≤
        C * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + C := by
  rcases hasTS_tmF2Inv with ⟨C, hC⟩
  exact ⟨C, fun p => le_trans (hC p).2.1 (Nat.le_add_right _ C)⟩

/-! ## Section 6: Deterministic Irreducible Degree-`R` Polynomial Search (`findIrredF2`, `tmFindIrredF2`) -/

private lemma hasTS_tmNatDiv :
    HasTS (fun p : ℕ × ℕ => ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2)
      (fun p : ℕ × ℕ => (natEnc p.1).length + (natEnc p.2).length + 1) tmNatDiv := by
  refine ⟨600000000, fun p => ?_⟩
  dsimp only
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have h1 : 1 ≤ L := by dsimp only [L]; omega
  have h1sq : 1 ≤ L ^ 2 := by nlinarith
  have hd := natEnc_length_div_le p.1 p.2
  exact ⟨le_trans (tmNatDiv_timeOf_le p) (by dsimp only [L] at h1sq ⊢; linarith only [h1sq]),
    le_trans (tmNatDiv_spaceOf_le p) (by dsimp only [L]; omega),
    by dsimp only [L]; omega⟩

private lemma hasTS_tmNatMod :
    HasTS (fun p : ℕ × ℕ => ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2)
      (fun p : ℕ × ℕ => (natEnc p.1).length + (natEnc p.2).length + 1) tmNatMod := by
  refine ⟨600000000, fun p => ?_⟩
  dsimp only
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have h1 : 1 ≤ L := by dsimp only [L]; omega
  have h1sq : 1 ≤ L ^ 2 := by nlinarith
  have hm := natEnc_length_mod_le p.1 p.2
  exact ⟨le_trans (tmNatMod_timeOf_le p) (by dsimp only [L] at h1sq ⊢; linarith only [h1sq]),
    le_trans (tmNatMod_spaceOf_le p) (by dsimp only [L]; omega),
    by dsimp only [L]; omega⟩

private lemma hasTS_tmIsPrimeTrial :
    HasTS (fun n : ℕ => (Nat.sqrt n + 1) * ((natEnc n).length + 1) ^ 2)
      (fun n : ℕ => (natEnc n).length + 1) tmIsPrimeTrial := by
  refine ⟨2000000000000, fun n => ?_⟩
  dsimp only
  set L := (natEnc n).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have h1 : 1 ≤ (Nat.sqrt n + 1) * L ^ 2 := by nlinarith
  refine ⟨?_, le_trans (tmIsPrimeTrial_spaceOf_le n) (by dsimp only [L]; omega),
    by simp only [boolBitEnc, List.length_singleton]; dsimp only [L]; omega⟩
  have ht := tmIsPrimeTrial_timeOf_le n
  have hmul : 1000000000000 * (Nat.sqrt n + 1) * L ^ 2 =
      1000000000000 * ((Nat.sqrt n + 1) * L ^ 2) := by ring
  dsimp only [L] at hmul h1 ⊢; linarith only [ht, hmul, h1]

/-- Helper loop computing `acc * 2^rem` by `rem` left-shifts. -/
private def pow2Loop (acc rem : ℕ) : ℕ :=
  match rem with
  | 0 => acc
  | r + 1 => pow2Loop (2 * acc) r

private lemma pow2Loop_eq (acc rem : ℕ) : pow2Loop acc rem = acc * 2 ^ rem := by
  induction rem generalizing acc with
  | zero => simp [pow2Loop]
  | succ r ih => unfold pow2Loop; rw [ih]; ring

private def pow2StepFn (x : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if decide (x.2 = 0) then .inr x.1 else .inl (2 * x.1, x.2 - 1)

private noncomputable def tmPow2Step : TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) pow2StepFn :=
  let mRaw := TM2Spec.cond (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero)
    (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc))
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatShiftL1)
      (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmSub1)) (tmInl nat2Enc natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmPow2Step : IsLin tmPow2Step :=
  hasTS_weaken (fun _ => rfl) (isLin_cond (isLin_comp (isLin_snd _ _) isLin_tmIsZero)
    (isLin_comp (isLin_fst _ _) (isLin_inr _ _))
    (isLin_comp (isLin_pair (isLin_comp (isLin_fst _ _) isLin_tmNatShiftL1)
      (isLin_comp (isLin_snd _ _) isLin_tmSub1)) (isLin_inl _ _)))

private noncomputable def tmPow2Loop : TM2Spec nat2Enc natEnc (fun x => pow2Loop x.1 x.2) :=
  let W : ℕ × ℕ → ℕ := fun x => 2 * ((natEnc x.1).length + x.2) + (natEnc x.2).length + 3
  tmLoopTS (fun x => pow2Loop x.1 x.2) tmPow2Step isLin_tmPow2Step
    (fun x₀ y => (natEnc y.1).length + y.2 ≤ (natEnc x₀.1).length + x₀.2 ∧ y.2 ≤ x₀.2)
    (fun y => y.2) (fun x₀ => x₀.2 + 1) W W
    (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => le_rfl)
    (fun x₀ y hy => by
      have hy2L : (natEnc y.2).length ≤ (natEnc x₀.2).length := natEnc_length_mono hy.2
      have hlen : (nat2Enc y).length + 1 ≤ W x₀ := by rw [nat2Enc_len]; dsimp only [W]; omega
      refine ⟨hlen, hlen, by omega, le_rfl, ?_⟩
      dsimp only [pow2StepFn]
      cases hr : y.2 with
      | zero => simp only [decide_true, ↓reduceIte]; rfl
      | succ r' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, Nat.add_sub_cancel]
        have h2 := natEnc_length_two_mul_le y.1
        refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
        rfl)

private noncomputable def tmPow2 : TM2Spec natEnc natEnc (fun R => 2 ^ R) :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc 1) (TM2Spec.id natEnc)) tmPow2Loop
  m.weaken (fun R => by dsimp only [m]; rw [pow2Loop_eq, one_mul])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma natEnc_length_two_pow (R : ℕ) : (natEnc (2 ^ R)).length = R + 1 := by
  have hpos : 2 ^ R ≠ 0 := pow_ne_zero R (by decide)
  rw [natEnc_length_eq_log2_add_one hpos, Nat.log_pow (by decide)]

private lemma hasTS_tmPow2 :
    HasTS (fun R : ℕ => (R + 1) ^ 2) (fun R : ℕ => R + 1) tmPow2 := by
  have hLoopRaw : HasTS
      (fun x : ℕ × ℕ => (x.2 + 1) * ((natEnc x.1).length + x.2 + 1))
      (fun x : ℕ × ℕ => (natEnc x.1).length + x.2 + 1) tmPow2Loop := by
    unfold tmPow2Loop
    refine hasTS_mono 12 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨1, fun x => by
        rw [pow2Loop_eq]
        have hm := natEnc_length_mul_le x.1 (2 ^ x.2)
        rw [natEnc_length_two_pow] at hm; omega⟩)
    · intro x
      have h2L := natEnc_length_le_self x.2
      have hx2 : (nat2Enc x).length ≤ 2 * (natEnc x.1).length + x.2 + 2 := by rw [nat2Enc_len]; omega
      have hstep : 2 * ((natEnc x.1).length + x.2) + (natEnc x.2).length + 3 + 1 ≤
          4 * ((natEnc x.1).length + x.2 + 1) := by omega
      have hmul : (x.2 + 1) * (2 * ((natEnc x.1).length + x.2) + (natEnc x.2).length + 3 + 1) ≤
          4 * ((x.2 + 1) * ((natEnc x.1).length + x.2 + 1)) := by
        calc _ ≤ (x.2 + 1) * (4 * ((natEnc x.1).length + x.2 + 1)) := Nat.mul_le_mul_left _ hstep
          _ = 4 * ((x.2 + 1) * ((natEnc x.1).length + x.2 + 1)) := by ring
      have h1 : (natEnc x.1).length + x.2 + 1 ≤ (x.2 + 1) * ((natEnc x.1).length + x.2 + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      clear * - hmul h1 h2L hx2; omega
    · intro x
      have h2L := natEnc_length_le_self x.2
      have hx2 : (nat2Enc x).length ≤ 2 * (natEnc x.1).length + x.2 + 2 := by rw [nat2Enc_len]; omega
      omega
  have hV : ValidTL natEnc (fun R => (R + 1) ^ 2) (fun R => R + 1) := fun R => by
    dsimp only; have := natEnc_length_le_self R; exact ⟨by omega, by nlinarith⟩
  unfold tmPow2
  exact hasTS_weaken _ (hasTS_comp_gen hV 2
    (fun R => by dsimp only; rw [natEnc_length_one]; nlinarith)
    (fun R => by dsimp only; rw [natEnc_length_one]; omega)
    (hasTS_of_isLin hV (isLin_pair (isLin_const natEnc natEnc 1) (isLin_id natEnc)))
    hLoopRaw)

/-- Check Rabin's coprimality condition for all prime divisors `ℓ ∣ R` with `2 ≤ ℓ ≤ k`. -/
def rabinDivLoop (P R k : ℕ) : Bool :=
  if _h : k ≤ 1 then true
  else
    let ok :=
      if decide (R % k = 0) then
        if decide k.Prime then
          decide (f2Gcd (f2SqPowMod 2 (R / k) P ^^^ f2Rem 2 P) P = 1)
        else true
      else true
    if ok then rabinDivLoop P R (k - 1) else false
termination_by k

/-- Deterministic Rabin irreducibility test for a monic degree-`R` polynomial `P`. -/
def rabinCheckF2 (R P : ℕ) : Bool :=
  if decide (f2SqPowMod 2 R P = f2Rem 2 P) then rabinDivLoop P R R
  else false

private lemma rabinDivLoop_eq_true_iff (P R : ℕ) :
    ∀ k : ℕ, rabinDivLoop P R k = true ↔
      ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ k → ℓ.Prime → ℓ ∣ R →
        f2Gcd (f2SqPowMod 2 (R / ℓ) P ^^^ f2Rem 2 P) P = 1 := by
  intro k
  induction k with
  | zero =>
    unfold rabinDivLoop; simp; omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; unfold rabinDivLoop; simp; omega
    · rw [rabinDivLoop]
      have hnotle : ¬ (k + 1 ≤ 1) := by omega
      simp only [hnotle, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases hdvd : R % (k + 1) = 0
      · by_cases hp : (k + 1).Prime
        · simp only [hdvd, decide_true, ↓reduceIte, hp]
          by_cases hg : f2Gcd (f2SqPowMod 2 (R / (k + 1)) P ^^^ f2Rem 2 P) P = 1
          · simp only [hg, decide_true, ↓reduceIte, ih]
            constructor
            · intro h ℓ h2 hle hℓp hℓR
              by_cases heq : ℓ = k + 1
              · subst heq; exact hg
              · exact h ℓ h2 (by omega) hℓp hℓR
            · intro h ℓ h2 hle hℓp hℓR; exact h ℓ h2 (by omega) hℓp hℓR
          · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
            exact ⟨k + 1, by omega, le_rfl, hp, Nat.dvd_of_mod_eq_zero hdvd, hg⟩
        · simp only [hdvd, decide_true, ↓reduceIte, hp, decide_false, Bool.false_eq_true, ih]
          constructor
          · intro h ℓ h2 hle hℓp hℓR
            have hne : ℓ ≠ k + 1 := fun heq => hp (heq ▸ hℓp)
            exact h ℓ h2 (by omega) hℓp hℓR
          · intro h ℓ h2 hle hℓp hℓR; exact h ℓ h2 (by omega) hℓp hℓR
      · simp only [hdvd, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · intro h ℓ h2 hle hℓp hℓR
          have hne : ℓ ≠ k + 1 := fun heq => hdvd (Nat.mod_eq_zero_of_dvd (heq ▸ hℓR))
          exact h ℓ h2 (by omega) hℓp hℓR
        · intro h ℓ h2 hle hℓp hℓR; exact h ℓ h2 (by omega) hℓp hℓR

/-- Exact soundness and completeness of `rabinCheckF2` for degree-`R` polynomials over `𝔽₂`. -/
theorem rabinCheckF2_iff {R P : ℕ} (hP : P ≠ 0) (hdeg : (natToPolyF2 P).natDegree = R) (hR : 1 ≤ R) :
    rabinCheckF2 R P = true ↔ Irreducible (natToPolyF2 P) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP0 : natToPolyF2 P ≠ 0 := fun h => hP (natToPolyF2_eq_zero_iff.mp h)
  rw [rabin_irreducible_iff (natToPolyF2_monic hP) (hdeg ▸ hR), hdeg]
  have hcond1 : f2SqPowMod 2 R P = f2Rem 2 P ↔ natToPolyF2 P ∣ (Polynomial.X ^ (2 ^ R) - Polynomial.X) := by
    rw [polyF2_dvd_sub_iff_mod_eq hP0]
    constructor
    · intro h
      have hp := congrArg natToPolyF2 h
      rwa [natToPolyF2_f2SqPowMod hP, natToPolyF2_f2Rem, natToPolyF2_two] at hp
    · intro h
      apply natToPolyF2_injective
      rw [natToPolyF2_f2SqPowMod hP, natToPolyF2_f2Rem, natToPolyF2_two]
      exact h
  have hcond2 : ∀ m : ℕ,
      f2Gcd (f2SqPowMod 2 m P ^^^ f2Rem 2 P) P = 1 ↔
        IsCoprime (Polynomial.X ^ (2 ^ m) - Polynomial.X) (natToPolyF2 P) := by
    intro m
    have hmod_eq : natToPolyF2 (f2SqPowMod 2 m P ^^^ f2Rem 2 P) =
        (Polynomial.X ^ (2 ^ m) - Polynomial.X) % natToPolyF2 P := by
      rw [natToPolyF2_xor, natToPolyF2_f2SqPowMod hP, natToPolyF2_f2Rem, natToPolyF2_two,
        polyF2_sub_eq_add, polyF2_add_mod]
      have hlt : (Polynomial.X ^ (2 ^ m) % natToPolyF2 P + Polynomial.X % natToPolyF2 P).degree <
          (natToPolyF2 P).degree :=
        lt_of_le_of_lt (Polynomial.degree_add_le _ _)
          (max_lt (Polynomial.degree_mod_lt _ hP0) (Polynomial.degree_mod_lt _ hP0))
      exact (polyF2_mod_eq_self_of_degree_lt hlt).symm
    rw [f2Gcd_eq_one_iff_isCoprime, hmod_eq, polyF2_isCoprime_mod_left_iff]
  unfold rabinCheckF2
  by_cases h1 : f2SqPowMod 2 R P = f2Rem 2 P
  · simp only [h1, decide_true, ↓reduceIte, rabinDivLoop_eq_true_iff]
    constructor
    · intro h
      refine ⟨hcond1.mp h1, fun ℓ hℓp hℓR => (hcond2 (R / ℓ)).mp ?_⟩
      exact h ℓ hℓp.two_le (Nat.le_of_dvd (by omega) hℓR) hℓp hℓR
    · rintro ⟨_, h⟩ ℓ _ _ hℓp hℓR
      exact (hcond2 (R / ℓ)).mpr (h ℓ hℓp hℓR)
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, false_iff]
    rintro ⟨hdvd, _⟩; exact h1 (hcond1.mpr hdvd)

private def rabinDivStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ Bool :=
  if decide (x.2.2 ≤ 1) then .inr true
  else
    let ok :=
      if decide (x.2.1 % x.2.2 = 0) then
        if decide x.2.2.Prime then
          decide (f2Gcd (f2SqPowMod 2 (x.2.1 / x.2.2) x.1 ^^^ f2Rem 2 x.1) x.1 = 1)
        else true
      else true
    if ok then .inl (x.1, (x.2.1, x.2.2 - 1)) else .inr false

private noncomputable def tmRabinDivStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc boolBitEnc) rabinDivStepFn :=
  let mMod0 := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) tmNatMod) tmIsZero
  let mPrime := TM2Spec.comp tmProj3_3 tmIsPrimeTrial
  let mDiv := TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) tmNatDiv
  let mSq := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 2) (TM2Spec.pair mDiv tmProj3_1)) tmF2SqPowMod
  let mRem2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 2) tmProj3_1) tmF2Rem
  let mGcd1 := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mSq mRem2) tmNatXor) tmProj3_1) tmF2Gcd) tmEqOne
  let mOk := TM2Spec.cond mMod0
    (TM2Spec.cond mPrime mGcd1 (TM2Spec.const nat3Enc boolBitEnc true))
    (TM2Spec.const nat3Enc boolBitEnc true)
  let mNext := TM2Spec.comp (TM2Spec.pair tmProj3_1 (TM2Spec.pair tmProj3_2 (TM2Spec.comp tmProj3_3 tmSub1)))
    (tmInl nat3Enc boolBitEnc)
  let mRaw := TM2Spec.cond (TM2Spec.comp tmProj3_3 tmLeOne)
    (TM2Spec.comp (TM2Spec.const nat3Enc boolBitEnc true) (tmInr nat3Enc boolBitEnc))
    (TM2Spec.cond mOk mNext (TM2Spec.comp (TM2Spec.const nat3Enc boolBitEnc false) (tmInr nat3Enc boolBitEnc)))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmRabinDivStep :
    HasTS
      (fun x : ℕ × (ℕ × ℕ) =>
        (x.2.1 + x.2.2 + 1) * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2) ^ 3 +
          (nat3Enc x).length + 1)
      (fun x : ℕ × (ℕ × ℕ) => (nat3Enc x).length + 1)
      tmRabinDivStep := by
  let F : ℕ × (ℕ × ℕ) → ℕ := fun x =>
    (x.2.1 + x.2.2 + 1) * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2) ^ 3
  have hV := validTL_add_enc nat3Enc F
  have hMod : HasTS (fun x => F x + (nat3Enc x).length + 1) (fun x => (nat3Enc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) tmNatMod) :=
    hasTS_comp_gen hV 1
      (fun x => by
        dsimp only [F]
        set M := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2
        have h1 : (natEnc x.2.1).length + (natEnc x.2.2).length + 1 ≤ M := by dsimp only [M]; omega
        have h2 : ((natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 ≤ M ^ 3 := by
          have hM1 : 1 ≤ M := by dsimp only [M]; omega
          calc _ ≤ M ^ 2 := Nat.pow_le_pow_left h1 2
            _ ≤ M ^ 3 := by nlinarith
        have h3 : M ^ 3 ≤ (x.2.1 + x.2.2 + 1) * M ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
        clear * - h2 h3; omega)
      (fun x => by dsimp only; rw [nat3Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj3_2 isLin_tmProj3_3)) hasTS_tmNatMod
  have hMod0 := hasTS_comp_lin hV hMod isLin_tmIsZero
  have hPrime : HasTS (fun x => F x + (nat3Enc x).length + 1) (fun x => (nat3Enc x).length + 1)
      (TM2Spec.comp tmProj3_3 tmIsPrimeTrial) :=
    hasTS_comp_gen hV 1
      (fun x => by
        dsimp only [F]
        set M := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2
        have hs := Nat.sqrt_le_self x.2.2
        have h1 : (natEnc x.2.2).length + 1 ≤ M := by dsimp only [M]; omega
        have h2 : ((natEnc x.2.2).length + 1) ^ 2 ≤ M ^ 3 := by
          have hM1 : 1 ≤ M := by dsimp only [M]; omega
          calc _ ≤ M ^ 2 := Nat.pow_le_pow_left h1 2
            _ ≤ M ^ 3 := by nlinarith
        have h3 := Nat.mul_le_mul (by omega : Nat.sqrt x.2.2 + 1 ≤ x.2.1 + x.2.2 + 1) h2
        clear * - h3; omega)
      (fun x => by rw [nat3Enc_len]; omega)
      (hasTS_of_isLin hV isLin_tmProj3_3) hasTS_tmIsPrimeTrial
  have hDiv : HasTS (fun x => F x + (nat3Enc x).length + 1) (fun x => (nat3Enc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) tmNatDiv) :=
    hasTS_comp_gen hV 1
      (fun x => by
        dsimp only [F]
        set M := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2
        have h1 : (natEnc x.2.1).length + (natEnc x.2.2).length + 1 ≤ M := by dsimp only [M]; omega
        have h2 : ((natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 ≤ M ^ 3 := by
          have hM1 : 1 ≤ M := by dsimp only [M]; omega
          calc _ ≤ M ^ 2 := Nat.pow_le_pow_left h1 2
            _ ≤ M ^ 3 := by nlinarith
        have h3 : M ^ 3 ≤ (x.2.1 + x.2.2 + 1) * M ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
        clear * - h2 h3; omega)
      (fun x => by dsimp only; rw [nat3Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj3_2 isLin_tmProj3_3)) hasTS_tmNatDiv
  have hSq : HasTS (fun x => F x + (nat3Enc x).length + 1) (fun x => (nat3Enc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 2) (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) tmNatDiv) tmProj3_1)) tmF2SqPowMod) :=
    hasTS_comp_gen hV 4
      (fun x => by
        dsimp only [F]
        have h2len : (natEnc 2).length = 2 := rfl
        have hdle : x.2.1 / x.2.2 ≤ x.2.1 := Nat.div_le_self _ _
        have hdL : (natEnc (x.2.1 / x.2.2)).length ≤ (natEnc x.2.1).length := natEnc_length_div_le _ _
        set M := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2
        have hM1 : 1 ≤ M := by dsimp only [M]; omega
        have hbase : 2 + (natEnc x.1).length + 1 ≤ 2 * M := by dsimp only [M]; omega
        have hsq : (2 + (natEnc x.1).length + 1) ^ 2 ≤ 4 * M ^ 2 := by
          calc _ ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left hbase 2
            _ = 4 * M ^ 2 := by ring
        have hterm : (2 + (natEnc x.1).length + 1) ^ 2 + (natEnc (x.2.1 / x.2.2)).length + 1 ≤ 4 * M ^ 3 := by
          have hM2ge : 2 ≤ M := by dsimp only [M]; omega
          have hM2 : 4 * M ^ 2 + M ≤ 4 * M ^ 3 := by nlinarith
          have hhd : (natEnc (x.2.1 / x.2.2)).length + 1 ≤ M := by dsimp only [M]; omega
          clear * - hsq hM2 hhd; omega
        rw [h2len]
        have hmul : (x.2.1 / x.2.2 + 1) * ((2 + (natEnc x.1).length + 1) ^ 2 + (natEnc (x.2.1 / x.2.2)).length + 1) ≤
            4 * ((x.2.1 + x.2.2 + 1) * M ^ 3) := by
          calc _ ≤ (x.2.1 + x.2.2 + 1) * (4 * M ^ 3) := Nat.mul_le_mul (by omega) hterm
            _ = 4 * ((x.2.1 + x.2.2 + 1) * M ^ 3) := by ring
        clear * - hmul; omega)
      (fun x => by
        dsimp only
        have h2len : (natEnc 2).length = 2 := rfl
        have hdL := natEnc_length_div_le x.2.1 x.2.2
        rw [h2len, nat3Enc_len]; omega)
      (hasTS_pair hV (hasTS_of_isLin hV (isLin_const nat3Enc natEnc 2))
        (hasTS_pair hV hDiv (hasTS_of_isLin hV isLin_tmProj3_1)))
      hasTS_tmF2SqPowMod
  have hRem2 : HasTS (fun x => F x + (nat3Enc x).length + 1) (fun x => (nat3Enc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 2) tmProj3_1) tmF2Rem) :=
    hasTS_comp_gen hV 4
      (fun x => by
        dsimp only [F]
        have h2len : (natEnc 2).length = 2 := rfl
        rw [h2len]
        set M := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2
        have hM2 : 2 ≤ M := by dsimp only [M]; omega
        have hbase : 2 + (natEnc x.1).length + 1 ≤ 2 * M := by dsimp only [M]; omega
        have hsq : (2 + (natEnc x.1).length + 1) ^ 2 ≤ 4 * M ^ 3 := by
          calc _ ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left hbase 2
            _ = 4 * M ^ 2 := by ring
            _ ≤ 4 * M ^ 3 := by nlinarith
        have h3 : M ^ 3 ≤ (x.2.1 + x.2.2 + 1) * M ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
        clear * - hsq h3; omega)
      (fun x => by dsimp only; have h2len : (natEnc 2).length = 2 := rfl; rw [h2len, nat3Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair (isLin_const nat3Enc natEnc 2) isLin_tmProj3_1))
      hasTS_tmF2Rem
  have hXor := hasTS_comp_lin hV (hasTS_pair hV hSq hRem2) isLin_tmNatXor
  have hGcd := hasTS_comp_gen hV 8
    (fun x => by
      dsimp only [F]
      have hsqL := f2SqPowMod_length_le 2 (x.2.1 / x.2.2) x.1
      have hremL : (natEnc (f2Rem 2 x.1)).length ≤ 2 := by
        have := f2Rem_length_le 2 x.1; exact this
      have hxorL := natEnc_length_xor_le (f2SqPowMod 2 (x.2.1 / x.2.2) x.1) (f2Rem 2 x.1)
      set M := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2
      have hbase : (natEnc (f2SqPowMod 2 (x.2.1 / x.2.2) x.1 ^^^ f2Rem 2 x.1)).length + (natEnc x.1).length + 1 ≤
          2 * M := by dsimp only [M]; omega
      have hcube : ((natEnc (f2SqPowMod 2 (x.2.1 / x.2.2) x.1 ^^^ f2Rem 2 x.1)).length + (natEnc x.1).length + 1) ^ 3 ≤
          8 * M ^ 3 := by
        calc _ ≤ (2 * M) ^ 3 := Nat.pow_le_pow_left hbase 3
          _ = 8 * M ^ 3 := by ring
      have h3 : M ^ 3 ≤ (x.2.1 + x.2.2 + 1) * M ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
      clear * - hcube h3; omega)
    (fun x => by
      dsimp only
      have hsqL := f2SqPowMod_length_le 2 (x.2.1 / x.2.2) x.1
      have hremL : (natEnc (f2Rem 2 x.1)).length ≤ 2 := f2Rem_length_le 2 x.1
      have hxorL := natEnc_length_xor_le (f2SqPowMod 2 (x.2.1 / x.2.2) x.1) (f2Rem 2 x.1)
      rw [nat3Enc_len]; omega)
    (hasTS_pair hV hXor (hasTS_of_isLin hV isLin_tmProj3_1)) hasTS_tmF2Gcd
  have hGcd1 := hasTS_comp_lin hV hGcd isLin_tmEqOne
  have hOk := hasTS_cond hV hMod0
    (hasTS_cond hV hPrime hGcd1 (hasTS_of_isLin hV (isLin_const nat3Enc boolBitEnc true)))
    (hasTS_of_isLin hV (isLin_const nat3Enc boolBitEnc true))
  have hNext := hasTS_of_isLin hV (isLin_comp
    (isLin_pair isLin_tmProj3_1 (isLin_pair isLin_tmProj3_2 (isLin_comp isLin_tmProj3_3 isLin_tmSub1)))
    (isLin_inl nat3Enc boolBitEnc))
  exact hasTS_weaken (fun _ => rfl)
    (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj3_3 isLin_tmLeOne))
      (hasTS_of_isLin hV (isLin_comp (isLin_const nat3Enc boolBitEnc true) (isLin_inr _ _)))
      (hasTS_cond hV hOk hNext
        (hasTS_of_isLin hV (isLin_comp (isLin_const nat3Enc boolBitEnc false) (isLin_inr _ _)))))

private noncomputable def tmRabinDivLoop :
    TM2Spec nat3Enc boolBitEnc (fun x => rabinDivLoop x.1 x.2.1 x.2.2) :=
  let W : ℕ × (ℕ × ℕ) → ℕ := fun x =>
    2 * (natEnc x.1).length + 2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 5
  let Tmax : ℕ × (ℕ × ℕ) → ℕ := fun x =>
    (x.2.1 + x.2.2 + 1) * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2) ^ 3 + W x + 1
  tmLoopTS (fun x => rabinDivLoop x.1 x.2.1 x.2.2) tmRabinDivStep hasTS_tmRabinDivStep
    (fun x₀ y => y.1 = x₀.1 ∧ y.2.1 = x₀.2.1 ∧ y.2.2 ≤ x₀.2.2)
    (fun y => y.2.2) (fun x₀ => x₀.2.2 + 1) Tmax W
    (fun _ => ⟨rfl, rfl, le_rfl⟩) (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hy1, hy2, hy3⟩
      have hykL : (natEnc y.2.2).length ≤ (natEnc x₀.2.2).length := natEnc_length_mono hy3
      have hy3L : (nat3Enc y).length + 1 ≤ W x₀ := by rw [nat3Enc_len, hy1, hy2]; dsimp only [W]; omega
      have hcube : ((natEnc y.1).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 2) ^ 3 ≤
          ((natEnc x₀.1).length + (natEnc x₀.2.1).length + (natEnc x₀.2.2).length + 2) ^ 3 :=
        Nat.pow_le_pow_left (by rw [hy1, hy2]; omega) 3
      have hprod := Nat.mul_le_mul (by rw [hy2]; omega : y.2.1 + y.2.2 + 1 ≤ x₀.2.1 + x₀.2.2 + 1) hcube
      refine ⟨by dsimp only [Tmax]; omega, hy3L, by omega, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [rabinDivStepFn]
      by_cases hle : y.2.2 ≤ 1
      · simp only [hle, decide_true, ↓reduceIte]; conv_rhs => rw [rabinDivLoop]; simp [hle]
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hok : (if decide (y.2.1 % y.2.2 = 0) = true then
            if decide y.2.2.Prime = true then
              decide (f2Gcd (f2SqPowMod 2 (y.2.1 / y.2.2) y.1 ^^^ f2Rem 2 y.1) y.1 = 1)
            else true else true) = true
        · simp only [hok, ↓reduceIte]
          refine ⟨⟨hy1, hy2, by omega⟩, ?_, by omega⟩
          conv_rhs => rw [rabinDivLoop]; simp only [hle, ↓reduceDIte, hok, ↓reduceIte]
        · have hokf : (if decide (y.2.1 % y.2.2 = 0) = true then
              if decide y.2.2.Prime = true then
                decide (f2Gcd (f2SqPowMod 2 (y.2.1 / y.2.2) y.1 ^^^ f2Rem 2 y.1) y.1 = 1)
              else true else true) = false := Bool.eq_false_iff.mpr hok
          simp only [hokf, Bool.false_eq_true, ↓reduceIte]
          conv_rhs => rw [rabinDivLoop]; simp only [hle, ↓reduceDIte, hokf, Bool.false_eq_true, ↓reduceIte])

private noncomputable def tmRabinCheckF2 :
    TM2Spec nat2Enc boolBitEnc (fun p => rabinCheckF2 p.1 p.2) :=
  let mSq := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 2)
    (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc))) tmF2SqPowMod
  let mRem := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 2) (TM2Spec.snd natEnc natEnc)) tmF2Rem
  let mTest := TM2Spec.comp (TM2Spec.pair mSq mRem) tmNatEq
  let mDiv := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc)
    (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.fst natEnc natEnc))) tmRabinDivLoop
  let mRaw := TM2Spec.cond mTest mDiv (TM2Spec.const nat2Enc boolBitEnc false)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmRabinCheckF2 :
    HasTS
      (fun p : ℕ × ℕ => (p.1 + 1) ^ 2 * ((natEnc p.1).length + (natEnc p.2).length + 2) ^ 3)
      (fun p : ℕ × ℕ => (natEnc p.1).length + (natEnc p.2).length + 1)
      tmRabinCheckF2 := by
  have hDivLoop : HasTS
      (fun x : ℕ × (ℕ × ℕ) =>
        (x.2.2 + 1) * (x.2.1 + x.2.2 + 1) *
          ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2) ^ 3)
      (fun x : ℕ × (ℕ × ℕ) => (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1)
      tmRabinDivLoop := by
    unfold tmRabinDivLoop
    refine hasTS_mono 24 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨1, fun _ => by simp only [boolBitEnc, List.length_singleton]; omega⟩)
    · intro x; dsimp only
      set M := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2
      have hM2 : 2 ≤ M := by dsimp only [M]; omega
      have hWle : 2 * (natEnc x.1).length + 2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 5 + 1 + 1 ≤ 4 * M := by
        dsimp only [M]; omega
      have hMsq : 4 ≤ M ^ 2 := by nlinarith
      have hM3 : 4 * M ≤ 4 * M ^ 3 := by nlinarith
      have hA : (x.2.1 + x.2.2 + 1) * M ^ 3 +
          (2 * (natEnc x.1).length + 2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 5) + 1 + 1 ≤
          5 * ((x.2.1 + x.2.2 + 1) * M ^ 3) := by
        have h1 : M ^ 3 ≤ (x.2.1 + x.2.2 + 1) * M ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
        clear * - hWle hM3 h1; omega
      have hMul : (x.2.2 + 1) * ((x.2.1 + x.2.2 + 1) * M ^ 3 +
          (2 * (natEnc x.1).length + 2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 5) + 1 + 1) ≤
          5 * ((x.2.2 + 1) * (x.2.1 + x.2.2 + 1) * M ^ 3) := by
        calc _ ≤ (x.2.2 + 1) * (5 * ((x.2.1 + x.2.2 + 1) * M ^ 3)) := Nat.mul_le_mul_left _ hA
          _ = 5 * ((x.2.2 + 1) * (x.2.1 + x.2.2 + 1) * M ^ 3) := by ring
      have hx3 : (nat3Enc x).length ≤ 4 * M := by rw [nat3Enc_len]; dsimp only [M]; omega
      have h1 : M ^ 3 ≤ (x.2.2 + 1) * (x.2.1 + x.2.2 + 1) * M ^ 3 :=
        Nat.le_mul_of_pos_left _ (by nlinarith)
      clear * - hMul hWle hx3 hM3 h1; omega
    · intro x; rw [nat3Enc_len]; omega
  let F : ℕ × ℕ → ℕ := fun p => (p.1 + 1) ^ 2 * ((natEnc p.1).length + (natEnc p.2).length + 2) ^ 3
  have hV := validTL_add_enc nat2Enc F
  have hSq : HasTS (fun p => F p + (nat2Enc p).length + 1) (fun p => (nat2Enc p).length + 1)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 2)
        (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc))) tmF2SqPowMod) :=
    hasTS_comp_gen hV 4
      (fun p => by
        dsimp only [F]
        have h2len : (natEnc 2).length = 2 := rfl
        rw [h2len]
        set M := (natEnc p.1).length + (natEnc p.2).length + 2
        have hM2 : 2 ≤ M := by dsimp only [M]; omega
        have hbase : 2 + (natEnc p.2).length + 1 ≤ 2 * M := by dsimp only [M]; omega
        have hsq : (2 + (natEnc p.2).length + 1) ^ 2 ≤ 4 * M ^ 2 := by
          calc _ ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left hbase 2
            _ = 4 * M ^ 2 := by ring
        have hterm : (2 + (natEnc p.2).length + 1) ^ 2 + (natEnc p.1).length + 1 ≤ 4 * M ^ 3 := by
          have hM3 : 4 * M ^ 2 + M ≤ 4 * M ^ 3 := by nlinarith
          have hp1M : (natEnc p.1).length + 1 ≤ M := by dsimp only [M]; omega
          clear * - hsq hM3 hp1M; omega
        have hR : p.1 + 1 ≤ (p.1 + 1) ^ 2 := by nlinarith
        have hmul : (p.1 + 1) * ((2 + (natEnc p.2).length + 1) ^ 2 + (natEnc p.1).length + 1) ≤
            4 * ((p.1 + 1) ^ 2 * M ^ 3) := by
          calc _ ≤ (p.1 + 1) ^ 2 * (4 * M ^ 3) := Nat.mul_le_mul hR hterm
            _ = 4 * ((p.1 + 1) ^ 2 * M ^ 3) := by ring
        clear * - hmul; omega)
      (fun p => by dsimp only; have h2len : (natEnc 2).length = 2 := rfl; rw [h2len, nat2Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair (isLin_const nat2Enc natEnc 2) (isLin_pair (isLin_fst _ _) (isLin_snd _ _))))
      hasTS_tmF2SqPowMod
  have hRem : HasTS (fun p => F p + (nat2Enc p).length + 1) (fun p => (nat2Enc p).length + 1)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 2) (TM2Spec.snd natEnc natEnc)) tmF2Rem) :=
    hasTS_comp_gen hV 4
      (fun p => by
        dsimp only [F]
        have h2len : (natEnc 2).length = 2 := rfl
        rw [h2len]
        set M := (natEnc p.1).length + (natEnc p.2).length + 2
        have hM2 : 2 ≤ M := by dsimp only [M]; omega
        have hbase : 2 + (natEnc p.2).length + 1 ≤ 2 * M := by dsimp only [M]; omega
        have hsq : (2 + (natEnc p.2).length + 1) ^ 2 ≤ 4 * M ^ 3 := by
          calc _ ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left hbase 2
            _ = 4 * M ^ 2 := by ring
            _ ≤ 4 * M ^ 3 := by nlinarith
        have h1 : M ^ 3 ≤ (p.1 + 1) ^ 2 * M ^ 3 :=
          Nat.le_mul_of_pos_left _ (Nat.one_le_pow 2 (p.1 + 1) (by omega))
        clear * - hsq h1; omega)
      (fun p => by dsimp only; have h2len : (natEnc 2).length = 2 := rfl; rw [h2len, nat2Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair (isLin_const nat2Enc natEnc 2) (isLin_snd _ _)))
      hasTS_tmF2Rem
  have hTest := hasTS_comp_lin hV (hasTS_pair hV hSq hRem) isLin_tmNatEq
  have hDiv := hasTS_comp_gen hV 16
    (fun p => by
      dsimp only [F]
      set M := (natEnc p.1).length + (natEnc p.2).length + 2
      have h1 : (natEnc p.2).length + (natEnc p.1).length + (natEnc p.1).length + 2 ≤ 2 * M := by
        dsimp only [M]; omega
      have hcube : ((natEnc p.2).length + (natEnc p.1).length + (natEnc p.1).length + 2) ^ 3 ≤ 8 * M ^ 3 := by
        calc _ ≤ (2 * M) ^ 3 := Nat.pow_le_pow_left h1 3
          _ = 8 * M ^ 3 := by ring
      have hR : (p.1 + 1) * (p.1 + p.1 + 1) ≤ 2 * (p.1 + 1) ^ 2 := by nlinarith
      have hmul : (p.1 + 1) * (p.1 + p.1 + 1) *
          ((natEnc p.2).length + (natEnc p.1).length + (natEnc p.1).length + 2) ^ 3 ≤
          16 * ((p.1 + 1) ^ 2 * M ^ 3) := by
        calc _ ≤ (2 * (p.1 + 1) ^ 2) * (8 * M ^ 3) := Nat.mul_le_mul hR hcube
          _ = 16 * ((p.1 + 1) ^ 2 * M ^ 3) := by ring
      clear * - hmul; omega)
    (fun p => by dsimp only; rw [nat2Enc_len]; omega)
    (hasTS_of_isLin hV (isLin_pair (isLin_snd _ _) (isLin_pair (isLin_fst _ _) (isLin_fst _ _))))
    hDivLoop
  unfold tmRabinCheckF2
  refine hasTS_mono 8 ?_ ?_ (hasTS_weaken _
    (hasTS_cond hV hTest hDiv (hasTS_of_isLin hV (isLin_const nat2Enc boolBitEnc false))))
  · intro p
    dsimp only [F]; rw [nat2Enc_len]
    set M := (natEnc p.1).length + (natEnc p.2).length + 2
    have hM2 : 2 ≤ M := by dsimp only [M]; omega
    have hMsq : 4 ≤ M ^ 2 := by nlinarith
    have hM3 : 3 * M ≤ 3 * M ^ 3 := by nlinarith
    have h1 : M ^ 3 ≤ (p.1 + 1) ^ 2 * M ^ 3 :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow 2 (p.1 + 1) (by omega))
    have hEnc : 2 * (natEnc p.1).length + 2 + (natEnc p.2).length + 1 ≤ 3 * M := by dsimp only [M]; omega
    clear * - hEnc hM3 h1; omega
  · intro p; rw [nat2Enc_len]; omega

/-- Deterministic search over `[cur, lim)` for the first Rabin-irreducible degree-`R` polynomial. -/
def findIrredF2Loop (R cur lim : ℕ) : ℕ :=
  if _h : cur < lim then
    if rabinCheckF2 R cur then cur
    else findIrredF2Loop R (cur + 1) lim
  else 0
termination_by lim - cur

/-- Deterministic monic irreducible degree-`R` polynomial in `(ZMod 2)[X]` (encoded in `[2^R, 2^(R+1))`). -/
def findIrredF2 (R : ℕ) : ℕ :=
  let lo := 2 ^ R
  findIrredF2Loop R lo (2 * lo)

private lemma findIrredF2Loop_length_le (R cur lim : ℕ) :
    (natEnc (findIrredF2Loop R cur lim)).length ≤ (natEnc lim).length := by
  generalize hd : lim - cur = d
  induction d using Nat.strong_induction_on generalizing cur with
  | h d ih =>
    rw [findIrredF2Loop]
    by_cases hlt : cur < lim
    · simp only [hlt, ↓reduceDIte]
      by_cases hr : rabinCheckF2 R cur = true
      · simp only [hr, ↓reduceIte]; exact natEnc_length_mono (le_of_lt hlt)
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        exact ih (lim - (cur + 1)) (by omega) (cur + 1) rfl
    · simp only [hlt, ↓reduceDIte, natEnc_length_zero]; omega

private lemma findIrredF2Loop_spec {R : ℕ} :
    ∀ (d cur lim : ℕ), lim - cur = d →
      (∃ P₀, cur ≤ P₀ ∧ P₀ < lim ∧ rabinCheckF2 R P₀ = true) →
      let P := findIrredF2Loop R cur lim
      cur ≤ P ∧ P < lim ∧ rabinCheckF2 R P = true := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro cur lim hd ⟨P₀, hge, hlt, hok⟩
    have hcl : cur < lim := by omega
    dsimp only; rw [findIrredF2Loop]; simp only [hcl, ↓reduceDIte]
    by_cases hr : rabinCheckF2 R cur = true
    · simp only [hr, ↓reduceIte]; exact ⟨le_rfl, hcl, trivial⟩
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      have hne : cur ≠ P₀ := fun heq => hr (heq ▸ hok)
      rcases ih (lim - (cur + 1)) (by omega) (cur + 1) lim rfl ⟨P₀, by omega, hlt, hok⟩ with ⟨h1, h2, h3⟩
      exact ⟨by omega, h2, h3⟩

/-- **Deterministic Irreducible Degree-`R` Polynomial Specification**:
For every `R ≥ 1`, `findIrredF2 R` lies in `[2^R, 2^(R+1))`, and `natToPolyF2 (findIrredF2 R)`
is a monic irreducible polynomial in `(ZMod 2)[X]` of `natDegree = R`. -/
theorem findIrredF2_spec {R : ℕ} (hR : 1 ≤ R) :
    let P := findIrredF2 R
    2 ^ R ≤ P ∧ P < 2 ^ (R + 1) ∧
    Irreducible (natToPolyF2 P) ∧ (natToPolyF2 P).natDegree = R := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f, hfMon, hfIrr, hfDeg⟩ := exists_monic_irreducible_of_natDegree 2 hR
  obtain ⟨P₀, rfl⟩ := natToPolyF2_surjective f
  have hP0_ne : P₀ ≠ 0 := fun h => hfMon.ne_zero (by rw [h, natToPolyF2_zero])
  have hP0_rng : 2 ^ R ≤ P₀ ∧ P₀ < 2 ^ (R + 1) :=
    natToPolyF2_natDegree_eq_iff.mp ⟨hP0_ne, hfDeg⟩
  have hP0_rab : rabinCheckF2 R P₀ = true :=
    (rabinCheckF2_iff hP0_ne hfDeg hR).mpr hfIrr
  have h2pow : 2 * 2 ^ R = 2 ^ (R + 1) := by rw [Nat.pow_succ]; ring
  have hloop := findIrredF2Loop_spec (R := R) (2 * 2 ^ R - 2 ^ R) (2 ^ R) (2 * 2 ^ R) rfl
    ⟨P₀, hP0_rng.1, h2pow ▸ hP0_rng.2, hP0_rab⟩
  dsimp only [findIrredF2]
  have hge : 2 ^ R ≤ findIrredF2Loop R (2 ^ R) (2 * 2 ^ R) := hloop.1
  have hlt : findIrredF2Loop R (2 ^ R) (2 * 2 ^ R) < 2 ^ (R + 1) := h2pow ▸ hloop.2.1
  have hdeg_pair := natToPolyF2_natDegree_eq_iff.mpr ⟨hge, hlt⟩
  exact ⟨hge, hlt, (rabinCheckF2_iff hdeg_pair.1 hdeg_pair.2 hR).mp hloop.2.2, hdeg_pair.2⟩

private def findIrredF2StepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.1 < x.2.2) then
    if rabinCheckF2 x.1 x.2.1 then .inr x.2.1
    else .inl (x.1, (x.2.1 + 1, x.2.2))
  else .inr 0

private noncomputable def tmFindIrredF2Step :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc) findIrredF2StepFn :=
  let mLt := TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) tmNatLt
  let mRab := TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) tmRabinCheckF2
  let mNext := TM2Spec.comp
    (TM2Spec.pair tmProj3_1 (TM2Spec.pair (TM2Spec.comp tmProj3_2 tmAdd1) tmProj3_3))
    (tmInl nat3Enc natEnc)
  let mRaw := TM2Spec.cond mLt
    (TM2Spec.cond mRab (TM2Spec.comp tmProj3_2 (tmInr nat3Enc natEnc)) mNext)
    (TM2Spec.comp (TM2Spec.const nat3Enc natEnc 0) (tmInr nat3Enc natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFindIrredF2Step :
    HasTS
      (fun x : ℕ × (ℕ × ℕ) =>
        (x.1 + 1) ^ 2 * ((natEnc x.1).length + (natEnc x.2.1).length + 2) ^ 3 + (nat3Enc x).length + 1)
      (fun x : ℕ × (ℕ × ℕ) => (nat3Enc x).length + 1)
      tmFindIrredF2Step := by
  let F : ℕ × (ℕ × ℕ) → ℕ := fun x =>
    (x.1 + 1) ^ 2 * ((natEnc x.1).length + (natEnc x.2.1).length + 2) ^ 3
  have hV := validTL_add_enc nat3Enc F
  have hRab := hasTS_comp_gen hV 1
    (fun x => by dsimp only [F]; omega)
    (fun x => by dsimp only; rw [nat3Enc_len]; omega)
    (hasTS_of_isLin hV (isLin_pair isLin_tmProj3_1 isLin_tmProj3_2))
    hasTS_tmRabinCheckF2
  exact hasTS_weaken (fun _ => rfl)
    (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp (isLin_pair isLin_tmProj3_2 isLin_tmProj3_3) isLin_tmNatLt))
      (hasTS_cond hV hRab
        (hasTS_of_isLin hV (isLin_comp isLin_tmProj3_2 (isLin_inr _ _)))
        (hasTS_of_isLin hV (isLin_comp
          (isLin_pair isLin_tmProj3_1 (isLin_pair (isLin_comp isLin_tmProj3_2 isLin_tmAdd1) isLin_tmProj3_3))
          (isLin_inl _ _))))
      (hasTS_of_isLin hV (isLin_comp (isLin_const nat3Enc natEnc 0) (isLin_inr _ _))))

private noncomputable def tmFindIrredF2Loop :
    TM2Spec nat3Enc natEnc (fun x => findIrredF2Loop x.1 x.2.1 x.2.2) :=
  let B : ℕ × (ℕ × ℕ) → ℕ := fun x => max (natEnc x.2.1).length (natEnc x.2.2).length
  let W : ℕ × (ℕ × ℕ) → ℕ := fun x => 2 * (natEnc x.1).length + 3 * B x + 5
  let Tmax : ℕ × (ℕ × ℕ) → ℕ := fun x =>
    (x.1 + 1) ^ 2 * ((natEnc x.1).length + B x + 2) ^ 3 + W x + 1
  tmLoopTS (fun x => findIrredF2Loop x.1 x.2.1 x.2.2) tmFindIrredF2Step hasTS_tmFindIrredF2Step
    (fun x₀ y => y.1 = x₀.1 ∧ y.2.2 = x₀.2.2 ∧ (natEnc y.2.1).length ≤ B x₀)
    (fun y => y.2.2 - y.2.1) (fun x₀ => x₀.2.2 - x₀.2.1 + 1) Tmax W
    (fun _ => ⟨rfl, rfl, le_max_left _ _⟩) (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hy1, hy3, hy2⟩
      have hlimB : (natEnc y.2.2).length ≤ B x₀ := by rw [hy3]; exact le_max_right _ _
      have hy3L : (nat3Enc y).length + 1 ≤ W x₀ := by rw [nat3Enc_len, hy1]; dsimp only [W]; omega
      have hcube : ((natEnc y.1).length + (natEnc y.2.1).length + 2) ^ 3 ≤
          ((natEnc x₀.1).length + B x₀ + 2) ^ 3 := Nat.pow_le_pow_left (by rw [hy1]; omega) 3
      have hprod : (y.1 + 1) ^ 2 * ((natEnc y.1).length + (natEnc y.2.1).length + 2) ^ 3 ≤
          (x₀.1 + 1) ^ 2 * ((natEnc x₀.1).length + B x₀ + 2) ^ 3 := by
        rw [hy1] at hcube ⊢; exact Nat.mul_le_mul_left _ hcube
      refine ⟨by dsimp only [Tmax]; omega, hy3L, by omega, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [findIrredF2StepFn]
      by_cases hlt : y.2.1 < y.2.2
      · simp only [hlt, decide_true, ↓reduceIte]
        by_cases hr : rabinCheckF2 y.1 y.2.1 = true
        · simp only [hr, ↓reduceIte]; conv_rhs => rw [findIrredF2Loop]; simp [hlt, hr]
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          have hincL : (natEnc (y.2.1 + 1)).length ≤ B x₀ :=
            le_trans (natEnc_length_mono (by omega : y.2.1 + 1 ≤ y.2.2)) hlimB
          refine ⟨⟨hy1, hy3, hincL⟩, ?_, by omega⟩
          conv_rhs => rw [findIrredF2Loop]; simp [hlt, hr]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        conv_rhs => rw [findIrredF2Loop]; simp [hlt])

/-- Table-free deterministic Rabin search `R ↦ findIrredF2 R` producing a monic irreducible
degree-`R` polynomial in `(ZMod 2)[X]`. -/
noncomputable def tmFindIrredF2 : TM2Spec natEnc natEnc findIrredF2 :=
  let mInit := TM2Spec.pair (TM2Spec.id natEnc)
    (TM2Spec.pair tmPow2 (TM2Spec.comp tmPow2 tmNatShiftL1))
  let mFull := TM2Spec.comp mInit tmFindIrredF2Loop
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFindIrredF2 :
    HasTS (fun R : ℕ => 2 ^ R * (R + 1) ^ 6 + 1) (fun R : ℕ => (R + 1) ^ 2 + 1) tmFindIrredF2 := by
  have hLoop : HasTS
      (fun x : ℕ × (ℕ × ℕ) =>
        (x.2.2 - x.2.1 + 1) * ((x.1 + 1) ^ 2 * ((natEnc x.1).length + max (natEnc x.2.1).length (natEnc x.2.2).length + 2) ^ 3 +
          (natEnc x.1).length + max (natEnc x.2.1).length (natEnc x.2.2).length + 1))
      (fun x : ℕ × (ℕ × ℕ) =>
        (natEnc x.1).length + max (natEnc x.2.1).length (natEnc x.2.2).length + 1)
      tmFindIrredF2Loop := by
    unfold tmFindIrredF2Loop
    refine hasTS_mono 24 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨1, fun x => by
        dsimp only
        have := findIrredF2Loop_length_le x.1 x.2.1 x.2.2
        have : (natEnc x.2.2).length ≤ max (natEnc x.2.1).length (natEnc x.2.2).length := le_max_right _ _
        omega⟩)
    · intro x; dsimp only
      set B := max (natEnc x.2.1).length (natEnc x.2.2).length
      set M := (natEnc x.1).length + B + 2
      have hWle : 2 * (natEnc x.1).length + 3 * B + 5 + 1 + 1 ≤ 7 * ((natEnc x.1).length + B + 1) := by omega
      have hA : (x.1 + 1) ^ 2 * M ^ 3 + (2 * (natEnc x.1).length + 3 * B + 5) + 1 + 1 ≤
          8 * ((x.1 + 1) ^ 2 * M ^ 3 + (natEnc x.1).length + B + 1) := by omega
      have hMul : (x.2.2 - x.2.1 + 1) * ((x.1 + 1) ^ 2 * M ^ 3 + (2 * (natEnc x.1).length + 3 * B + 5) + 1 + 1) ≤
          8 * ((x.2.2 - x.2.1 + 1) * ((x.1 + 1) ^ 2 * M ^ 3 + (natEnc x.1).length + B + 1)) := by
        calc _ ≤ (x.2.2 - x.2.1 + 1) * (8 * ((x.1 + 1) ^ 2 * M ^ 3 + (natEnc x.1).length + B + 1)) :=
              Nat.mul_le_mul_left _ hA
          _ = 8 * ((x.2.2 - x.2.1 + 1) * ((x.1 + 1) ^ 2 * M ^ 3 + (natEnc x.1).length + B + 1)) := by ring
      have hx3 : (nat3Enc x).length ≤ 3 * ((natEnc x.1).length + B + 1) + 1 := by
        rw [nat3Enc_len]; dsimp only [B]; omega
      have h1 : (natEnc x.1).length + B + 1 ≤
          (x.2.2 - x.2.1 + 1) * ((x.1 + 1) ^ 2 * M ^ 3 + (natEnc x.1).length + B + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      clear * - hMul hWle hx3 h1; omega
    · intro x; dsimp only; rw [nat3Enc_len]; omega
  have hV : ValidTL natEnc (fun R => 2 ^ R * (R + 1) ^ 6 + 1) (fun R => (R + 1) ^ 2 + 1) := fun R => by
    dsimp only
    have hRL := natEnc_length_le_self R
    have h1 : 1 ≤ 2 ^ R := Nat.one_le_pow R 2 (by decide)
    have hsq : (R + 1) ^ 2 ≤ (R + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hmul : (R + 1) ^ 6 ≤ 2 ^ R * (R + 1) ^ 6 := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨by nlinarith, by omega⟩
  have hPow2' : HasTS (fun R => 2 ^ R * (R + 1) ^ 6 + 1) (fun R => (R + 1) ^ 2 + 1) tmPow2 :=
    hasTS_mono 1
      (fun R => by
        have h1 : 1 ≤ 2 ^ R := Nat.one_le_pow R 2 (by decide)
        have hsq : (R + 1) ^ 2 ≤ (R + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
        have hmul : (R + 1) ^ 6 ≤ 2 ^ R * (R + 1) ^ 6 := Nat.le_mul_of_pos_left _ (by omega)
        omega)
      (fun R => by nlinarith) hasTS_tmPow2
  have hInit := hasTS_pair hV (hasTS_of_isLin hV (isLin_id natEnc))
    (hasTS_pair hV hPow2' (hasTS_comp_lin hV hPow2' isLin_tmNatShiftL1))
  unfold tmFindIrredF2
  exact hasTS_weaken _ (hasTS_comp_gen hV 140
    (fun R => by
      dsimp only
      have hRL := natEnc_length_le_self R
      have hlo : (natEnc (2 ^ R)).length = R + 1 := natEnc_length_two_pow R
      have hhi : (natEnc (2 * 2 ^ R)).length = R + 2 := by
        have : 2 * 2 ^ R = 2 ^ (R + 1) := by rw [Nat.pow_succ]; ring
        rw [this, natEnc_length_two_pow]
      rw [hlo, hhi]
      have hsub : 2 * 2 ^ R - 2 ^ R + 1 ≤ 2 * 2 ^ R := by
        have := Nat.one_le_pow R 2 (by decide); omega
      have hM : (natEnc R).length + max (R + 1) (R + 2) + 2 ≤ 4 * (R + 1) := by omega
      have hM3 : ((natEnc R).length + max (R + 1) (R + 2) + 2) ^ 3 ≤ 64 * (R + 1) ^ 3 := by
        calc _ ≤ (4 * (R + 1)) ^ 3 := Nat.pow_le_pow_left hM 3
          _ = 64 * (R + 1) ^ 3 := by ring
      have hR1 : R + 1 ≤ (R + 1) ^ 6 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ R + 1) (by decide : 1 ≤ 6)
      have hR5 : (R + 1) ^ 5 ≤ (R + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
      have hTerm : (R + 1) ^ 2 * ((natEnc R).length + max (R + 1) (R + 2) + 2) ^ 3 +
          (natEnc R).length + max (R + 1) (R + 2) + 1 ≤ 68 * (R + 1) ^ 6 := by
        have h1 : (R + 1) ^ 2 * ((natEnc R).length + max (R + 1) (R + 2) + 2) ^ 3 ≤ 64 * (R + 1) ^ 5 := by
          calc _ ≤ (R + 1) ^ 2 * (64 * (R + 1) ^ 3) := Nat.mul_le_mul_left _ hM3
            _ = 64 * (R + 1) ^ 5 := by ring
        have h2 : (natEnc R).length + max (R + 1) (R + 2) + 1 ≤ 4 * (R + 1) := by omega
        clear * - h1 h2 hR1 hR5; omega
      have hProd : (2 * 2 ^ R - 2 ^ R + 1) *
          ((R + 1) ^ 2 * ((natEnc R).length + max (R + 1) (R + 2) + 2) ^ 3 +
            (natEnc R).length + max (R + 1) (R + 2) + 1) ≤ 136 * (2 ^ R * (R + 1) ^ 6) := by
        calc _ ≤ (2 * 2 ^ R) * (68 * (R + 1) ^ 6) := Nat.mul_le_mul hsub hTerm
          _ = 136 * (2 ^ R * (R + 1) ^ 6) := by ring
      clear * - hProd; omega)
    (fun R => by
      dsimp only
      have hRL := natEnc_length_le_self R
      have hlo : (natEnc (2 ^ R)).length = R + 1 := natEnc_length_two_pow R
      have hhi : (natEnc (2 * 2 ^ R)).length = R + 2 := by
        have : 2 * 2 ^ R = 2 ^ (R + 1) := by rw [Nat.pow_succ]; ring
        rw [this, natEnc_length_two_pow]
      rw [hlo, hhi]
      have hsq : R + 1 ≤ (R + 1) ^ 2 := by nlinarith
      clear * - hRL hsq; omega)
    hInit hLoop)

lemma tmFindIrredF2_timeOf_le :
    ∃ C : ℕ, ∀ R : ℕ, tmFindIrredF2.timeOf R ≤ C * (2 ^ R * (R + 1) ^ 6 + 1) + C := by
  rcases hasTS_tmFindIrredF2 with ⟨C, hC⟩
  exact ⟨C, fun R => le_trans (hC R).1 (Nat.le_add_right _ C)⟩

lemma tmFindIrredF2_spaceOf_le :
    ∃ C : ℕ, ∀ R : ℕ, tmFindIrredF2.spaceOf R ≤ C * ((R + 1) ^ 2 + 1) + C := by
  rcases hasTS_tmFindIrredF2 with ⟨C, hC⟩
  exact ⟨C, fun R => le_trans (hC R).2.1 (Nat.le_add_right _ C)⟩

/-! ## Section 7: Table-Free Channel Evaluation (`tmEvalChannelPhi`) & `AdjoinRoot` Embedding -/

/-- Bit-extraction loop `natTestBitFn n k = n.testBit k`, terminating in at most `|n| + 1` steps. -/
private def natTestBitFn (n k : ℕ) : Bool :=
  if _h : n = 0 then false
  else if k = 0 then decide (n % 2 = 1)
  else natTestBitFn (n / 2) (k - 1)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

private lemma natTestBitFn_eq (n k : ℕ) : natTestBitFn n k = n.testBit k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [natTestBitFn]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceDIte]
      cases k with
      | zero =>
        simp only [↓reduceIte, Nat.testBit_zero]
      | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Nat.testBit_succ]
        exact ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) k'

private def natTestBitStepFn (x : ℕ × ℕ) : (ℕ × ℕ) ⊕ Bool :=
  if decide (x.1 = 0) then .inr false
  else if decide (x.2 = 0) then .inr (decide (x.1 % 2 = 1))
  else .inl (x.1 / 2, x.2 - 1)

private noncomputable def tmNatTestBitStep :
    TM2Spec nat2Enc (sumBitEnc nat2Enc boolBitEnc) natTestBitStepFn :=
  let mRaw := TM2Spec.cond (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmIsZero)
    (TM2Spec.comp (TM2Spec.const nat2Enc boolBitEnc false) (tmInr nat2Enc boolBitEnc))
    (TM2Spec.cond (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero)
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatMod2) (tmInr nat2Enc boolBitEnc))
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatShiftR1)
        (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmSub1)) (tmInl nat2Enc boolBitEnc)))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmNatTestBitStep : IsLin tmNatTestBitStep :=
  hasTS_weaken (fun _ => rfl) (isLin_cond (isLin_comp (isLin_fst _ _) isLin_tmIsZero)
    (isLin_comp (isLin_const _ _ _) (isLin_inr _ _))
    (isLin_cond (isLin_comp (isLin_snd _ _) isLin_tmIsZero)
      (isLin_comp (isLin_comp (isLin_fst _ _) isLin_tmNatMod2) (isLin_inr _ _))
      (isLin_comp (isLin_pair (isLin_comp (isLin_fst _ _) isLin_tmNatShiftR1)
        (isLin_comp (isLin_snd _ _) isLin_tmSub1)) (isLin_inl _ _))))

private noncomputable def tmNatTestBit : TM2Spec nat2Enc boolBitEnc (fun p => p.1.testBit p.2) :=
  let W : ℕ × ℕ → ℕ := fun p => 2 * (natEnc p.1).length + (natEnc p.2).length + 3
  let mLoop := tmLoopTS (fun p => natTestBitFn p.1 p.2) tmNatTestBitStep isLin_tmNatTestBitStep
    (fun p₀ y => (natEnc y.1).length ≤ (natEnc p₀.1).length ∧ (natEnc y.2).length ≤ (natEnc p₀.2).length)
    (fun y => (natEnc y.1).length) (fun p₀ => (natEnc p₀.1).length + 1) W W
    (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => le_rfl)
    (fun p₀ y hy => by
      have hlen : (nat2Enc y).length + 1 ≤ W p₀ := by rw [nat2Enc_len]; dsimp only [W]; omega
      refine ⟨hlen, hlen, by omega, le_rfl, ?_⟩
      dsimp only [natTestBitStepFn]
      by_cases hn : y.1 = 0
      · simp only [hn, decide_true, ↓reduceIte]; conv_rhs => rw [natTestBitFn]; simp [hn]
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hk : y.2 = 0
        · simp only [hk, decide_true, ↓reduceIte]; conv_rhs => rw [natTestBitFn]; simp [hn, hk]
        · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hdiv_lt : (natEnc (y.1 / 2)).length < (natEnc y.1).length := by
            have := congrArg List.length (natEnc_cons_div_mod hn); simp only [List.length_cons] at this; omega
          have hsub := natEnc_length_sub_le y.2 1
          refine ⟨⟨by omega, by omega⟩, ?_, hdiv_lt⟩
          conv_rhs => rw [natTestBitFn]; simp [hn, hk])
  mLoop.weaken (fun p => natTestBitFn_eq p.1 p.2) mLoop.timeOf mLoop.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmNatTestBit :
    HasTS
      (fun p : ℕ × ℕ => ((natEnc p.1).length + 1) * ((natEnc p.1).length + (natEnc p.2).length + 1))
      (fun p : ℕ × ℕ => (natEnc p.1).length + (natEnc p.2).length + 1)
      tmNatTestBit := by
  unfold tmNatTestBit
  refine hasTS_mono 12 ?_ ?_ (hasTS_weaken _ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
    ⟨1, fun _ => by simp only [boolBitEnc, List.length_singleton]; omega⟩))
  · intro p
    have hp2 : (nat2Enc p).length ≤ 2 * (natEnc p.1).length + (natEnc p.2).length + 2 := by rw [nat2Enc_len]; omega
    have hstep : 2 * (natEnc p.1).length + (natEnc p.2).length + 3 + 1 ≤
        4 * ((natEnc p.1).length + (natEnc p.2).length + 1) := by omega
    have hmul : ((natEnc p.1).length + 1) * (2 * (natEnc p.1).length + (natEnc p.2).length + 3 + 1) ≤
        4 * (((natEnc p.1).length + 1) * ((natEnc p.1).length + (natEnc p.2).length + 1)) := by
      calc _ ≤ ((natEnc p.1).length + 1) * (4 * ((natEnc p.1).length + (natEnc p.2).length + 1)) :=
            Nat.mul_le_mul_left _ hstep
        _ = 4 * (((natEnc p.1).length + 1) * ((natEnc p.1).length + (natEnc p.2).length + 1)) := by ring
    have h1 : (natEnc p.1).length + (natEnc p.2).length + 1 ≤
        ((natEnc p.1).length + 1) * ((natEnc p.1).length + (natEnc p.2).length + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    clear * - hmul h1 hp2; omega
  · intro p; rw [nat2Enc_len]; omega

/-- Table-free on-the-fly channel bit `((u, t), (R, P)) ↦ ((u+1)^(t/R) mod P).testBit (t%R)`. -/
def evalChannelPhi (x : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  (f2PowMod (x.1.1 + 1) (x.1.2 / x.2.1) x.2.2).testBit (x.1.2 % x.2.1)

/-- Table-free `TM2Spec` computing `evalChannelPhi` on the fly without lookup tables. -/
noncomputable def tmEvalChannelPhi : TM2Spec nat4Enc boolBitEnc evalChannelPhi :=
  let mDivMod := TM2Spec.comp (TM2Spec.pair tmProj4_2 tmProj4_3) tmNatDivMod
  let mQ := TM2Spec.comp mDivMod (TM2Spec.fst natEnc natEnc)
  let mR := TM2Spec.comp mDivMod (TM2Spec.snd natEnc natEnc)
  let mPow := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp tmProj4_1 tmAdd1) (TM2Spec.pair mQ tmProj4_4))
    tmF2PowMod
  let mFull := TM2Spec.comp (TM2Spec.pair mPow mR) tmNatTestBit
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmEvalChannelPhi :
    HasTS
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        ((natEnc x.1.2).length + 1) *
          ((natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
          ((natEnc x.1.2).length + 1) ^ 2)
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        (natEnc x.1.1).length + (natEnc x.1.2).length +
          (natEnc x.2.1).length + (natEnc x.2.2).length + 1)
      tmEvalChannelPhi := by
  let F : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    ((natEnc x.1.2).length + 1) *
      ((natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
      ((natEnc x.1.2).length + 1) ^ 2
  have hV := validTL_add_enc nat4Enc F
  have hDivMod : HasTS (fun x => F x + (nat4Enc x).length + 1) (fun x => (nat4Enc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair tmProj4_2 tmProj4_3) tmNatDivMod) :=
    hasTS_comp_gen hV 4
      (fun x => by
        dsimp only [F]
        set T := (natEnc x.1.2).length + 1
        set B := (natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
        have h1 : (natEnc x.1.2).length + (natEnc x.2.1).length + 1 ≤ T + B := by dsimp only [T, B]; omega
        have h2 : ((natEnc x.1.2).length + (natEnc x.2.1).length + 1) ^ 2 ≤ 2 * T ^ 2 + 2 * B ^ 2 := by
          calc _ ≤ (T + B) ^ 2 := Nat.pow_le_pow_left h1 2
            _ ≤ 2 * T ^ 2 + 2 * B ^ 2 := by zify; nlinarith [sq_nonneg ((T : ℤ) - B)]
        have h3 : B ^ 2 ≤ T * B ^ 2 := Nat.le_mul_of_pos_left _ (by dsimp only [T]; omega)
        clear * - h2 h3; omega)
      (fun x => by dsimp only; rw [nat4Enc_len]; omega)
      (hasTS_of_isLin hV (isLin_pair isLin_tmProj4_2 isLin_tmProj4_3))
      hasTS_tmNatDivMod
  have hQ := hasTS_comp_lin hV hDivMod (isLin_fst natEnc natEnc)
  have hR := hasTS_comp_lin hV hDivMod (isLin_snd natEnc natEnc)
  have hPow := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [F]
      have haddL : (natEnc (x.1.1 + 1)).length ≤ (natEnc x.1.1).length + 1 := by
        by_cases h0 : x.1.1 = 0
        · simp [h0, natEnc_length_one]
        · have hp := natEnc_length_pos_iff.mpr h0
          have ha := natEnc_length_add_le x.1.1 1; rw [natEnc_length_one] at ha; omega
      have hqL : (natEnc (x.1.2 / x.2.1)).length ≤ (natEnc x.1.2).length := natEnc_length_div_le _ _
      set T := (natEnc x.1.2).length + 1
      set B := (natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
      have h1 : (natEnc (x.1.1 + 1)).length + (natEnc x.2.2).length + 1 ≤ 2 * B := by dsimp only [B]; omega
      have h2 : ((natEnc (x.1.1 + 1)).length + (natEnc x.2.2).length + 1) ^ 2 ≤ 4 * B ^ 2 := by
        calc _ ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 4 * B ^ 2 := by ring
      have h3 : ((natEnc (x.1.2 / x.2.1)).length + 1) *
          ((natEnc (x.1.1 + 1)).length + (natEnc x.2.2).length + 1) ^ 2 ≤ 4 * (T * B ^ 2) := by
        calc _ ≤ T * (4 * B ^ 2) := Nat.mul_le_mul (by dsimp only [T]; omega) h2
          _ = 4 * (T * B ^ 2) := by ring
      have h4 : ((natEnc (x.1.2 / x.2.1)).length + 1) ^ 2 ≤ T ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [T]; omega) 2
      clear * - h3 h4; omega)
    (fun x => by
      dsimp only
      have haddL : (natEnc (x.1.1 + 1)).length ≤ (natEnc x.1.1).length + 1 := by
        by_cases h0 : x.1.1 = 0
        · simp [h0, natEnc_length_one]
        · have hp := natEnc_length_pos_iff.mpr h0
          have ha := natEnc_length_add_le x.1.1 1; rw [natEnc_length_one] at ha; omega
      have hqL := natEnc_length_div_le x.1.2 x.2.1
      rw [nat4Enc_len]; omega)
    (hasTS_pair hV (hasTS_of_isLin hV (isLin_comp isLin_tmProj4_1 isLin_tmAdd1))
      (hasTS_pair hV hQ (hasTS_of_isLin hV isLin_tmProj4_4)))
    hasTS_tmF2PowMod
  have hBit := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [F]
      have hpL := f2PowMod_length_le (x.1.1 + 1) (x.1.2 / x.2.1) x.2.2
      have hmL := natEnc_length_mod_le x.1.2 x.2.1
      set T := (natEnc x.1.2).length + 1
      set B := (natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
      have h1 : (natEnc (f2PowMod (x.1.1 + 1) (x.1.2 / x.2.1) x.2.2)).length + 1 ≤ B := by dsimp only [B]; omega
      have h2 : (natEnc (f2PowMod (x.1.1 + 1) (x.1.2 / x.2.1) x.2.2)).length +
          (natEnc (x.1.2 % x.2.1)).length + 1 ≤ B + T := by dsimp only [B, T]; omega
      have h3 : ((natEnc (f2PowMod (x.1.1 + 1) (x.1.2 / x.2.1) x.2.2)).length + 1) *
          ((natEnc (f2PowMod (x.1.1 + 1) (x.1.2 / x.2.1) x.2.2)).length + (natEnc (x.1.2 % x.2.1)).length + 1) ≤
          B * (B + T) := Nat.mul_le_mul h1 h2
      have hBT : B * (B + T) ≤ 2 * (T * B ^ 2) + T ^ 2 := by
        have hB1 : 1 ≤ B := by dsimp only [B]; omega
        have hT1 : 1 ≤ T := by dsimp only [T]; omega
        have hBB : B * B ≤ T * B ^ 2 := by rw [← sq]; exact Nat.le_mul_of_pos_left _ hT1
        have hBT1 : B * T ≤ T * B ^ 2 := by
          have hBsq : B ≤ B ^ 2 := by nlinarith
          calc B * T = T * B := by ring
            _ ≤ T * B ^ 2 := Nat.mul_le_mul_left T hBsq
        rw [mul_add]; clear * - hBB hBT1; omega
      clear * - h3 hBT; omega)
    (fun x => by
      dsimp only
      have hpL := f2PowMod_length_le (x.1.1 + 1) (x.1.2 / x.2.1) x.2.2
      have hmL := natEnc_length_mod_le x.1.2 x.2.1
      rw [nat4Enc_len]; omega)
    (hasTS_pair hV hPow hR) hasTS_tmNatTestBit
  unfold tmEvalChannelPhi
  refine hasTS_mono 12 ?_ ?_ (hasTS_weaken _ hBit)
  · intro x
    dsimp only [F]; rw [nat4Enc_len]
    set T := (natEnc x.1.2).length + 1
    set B := (natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    have hB1 : 1 ≤ B := by dsimp only [B]; omega
    have hBsq : B ≤ B ^ 2 := by nlinarith
    have hTsq : T ≤ T ^ 2 := by dsimp only [T]; nlinarith
    have h1 : B ^ 2 ≤ T * B ^ 2 := Nat.le_mul_of_pos_left _ (by dsimp only [T]; omega)
    have hEnc : 4 * (natEnc x.1.1).length + 2 * (natEnc x.1.2).length + 2 * (natEnc x.2.1).length +
        (natEnc x.2.2).length + 8 + 1 ≤ 9 * (T * B ^ 2) + 2 * T ^ 2 := by
      dsimp only [B, T] at hBsq hTsq h1 ⊢; clear * - hBsq hTsq h1; omega
    clear * - hEnc; omega
  · intro x; rw [nat4Enc_len]; omega

lemma tmEvalChannelPhi_timeOf_le :
    ∃ C : ℕ, ∀ x : (ℕ × ℕ) × (ℕ × ℕ),
      tmEvalChannelPhi.timeOf x ≤
        C * (((natEnc x.1.2).length + 1) *
          ((natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
          ((natEnc x.1.2).length + 1) ^ 2) + C := by
  rcases hasTS_tmEvalChannelPhi with ⟨C, hC⟩
  exact ⟨C, fun x => le_trans (hC x).1 (Nat.le_add_right _ C)⟩

lemma tmEvalChannelPhi_spaceOf_le :
    ∃ C : ℕ, ∀ x : (ℕ × ℕ) × (ℕ × ℕ),
      tmEvalChannelPhi.spaceOf x ≤
        C * ((natEnc x.1.1).length + (natEnc x.1.2).length +
          (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + C := by
  rcases hasTS_tmEvalChannelPhi with ⟨C, hC⟩
  exact ⟨C, fun x => le_trans (hC x).2.1 (Nat.le_add_right _ C)⟩

/-- Exact coefficient characterization of `evalChannelPhi` in `(ZMod 2)[X] / (natToPolyF2 P)`. -/
theorem evalChannelPhi_eq_coeff {u t R P : ℕ} (hP : P ≠ 0) :
    (if evalChannelPhi ((u, t), (R, P)) then (1 : ZMod 2) else 0) =
      ((natToPolyF2 (u + 1)) ^ (t / R) % natToPolyF2 P).coeff (t % R) := by
  unfold evalChannelPhi
  rw [← natToPolyF2_coeff, natToPolyF2_f2PowMod hP]

/-- Nonzero injective embedding `u ↦ AdjoinRoot.mk (natToPolyF2 P) (natToPolyF2 (u + 1))`
of `Fin W₁` into the finite field `AdjoinRoot (natToPolyF2 P) ≅ 𝔽_{2^R}` whenever `W₁ ≤ 2^R - 1`. -/
theorem adjoinRoot_emb_nonzero_inj {R P W₁ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R)
    (hW : W₁ ≤ 2 ^ R - 1) :
    let ξ : Fin W₁ → AdjoinRoot (natToPolyF2 P) :=
      fun u => AdjoinRoot.mk (natToPolyF2 P) (natToPolyF2 (u.1 + 1))
    (∀ u : Fin W₁, ξ u ≠ 0) ∧ Function.Injective ξ := by
  have hP0 : natToPolyF2 P ≠ 0 := hIrr.ne_zero
  have hlt_deg : ∀ n : ℕ, 0 < n → n < 2 ^ R → (natToPolyF2 n).natDegree < (natToPolyF2 P).natDegree := by
    intro n hn0 hnlt
    rw [hdeg, natToPolyF2_natDegree (by omega)]
    exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hnlt
  constructor
  · intro u h0
    have hdvd : natToPolyF2 P ∣ natToPolyF2 (u.1 + 1) := AdjoinRoot.mk_eq_zero.mp h0
    have hne : natToPolyF2 (u.1 + 1) ≠ 0 := fun h => by
      have := natToPolyF2_eq_zero_iff.mp h; omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt := hlt_deg (u.1 + 1) (by omega) (by omega)
    omega
  · intro u₁ u₂ heq
    have hsub0 : AdjoinRoot.mk (natToPolyF2 P) (natToPolyF2 (u₁.1 + 1) - natToPolyF2 (u₂.1 + 1)) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr heq
    have hdvd : natToPolyF2 P ∣ natToPolyF2 ((u₁.1 + 1) ^^^ (u₂.1 + 1)) := by
      rw [← natToPolyF2_sub]; exact AdjoinRoot.mk_eq_zero.mp hsub0
    have hxor_lt : (u₁.1 + 1) ^^^ (u₂.1 + 1) < 2 ^ R :=
      Nat.xor_lt_two_pow (by omega) (by omega)
    have hxor0 : (u₁.1 + 1) ^^^ (u₂.1 + 1) = 0 := by
      by_contra hne
      have hne_poly : natToPolyF2 ((u₁.1 + 1) ^^^ (u₂.1 + 1)) ≠ 0 :=
        fun h => hne (natToPolyF2_eq_zero_iff.mp h)
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne_poly
      have hlt := hlt_deg _ (Nat.pos_of_ne_zero hne) hxor_lt
      omega
    have hu_eq : u₁.1 + 1 = u₂.1 + 1 := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      have htb := congrArg (fun n => n.testBit i) hxor0
      rw [Nat.testBit_xor, Nat.zero_testBit] at htb
      cases h1 : (u₁.1 + 1).testBit i <;> cases h2 : (u₂.1 + 1).testBit i <;> simp [h1, h2] at htb ⊢
    exact Fin.ext (by omega)

end PrimeFinTM2.TM2.FiniteFields
