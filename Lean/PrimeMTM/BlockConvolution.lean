import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Characteristic-Two Kronecker Packing, Compressed Convolution, and H₃ Dyadic Shift
(Section 4.3: Lemma 9 and Proposition 1)

Formalizes:
1. Zero-carry characteristic-two Kronecker slice recovery (`kronecker_f2_mul_slice`):
   Kronecker substitution `Y ↦ x^(2d)` embeds `(ZMod 2)[z][Y]` multiplication into `(ZMod 2)[x]`
   with zero carry interference.
2. Lemma 9, Stage 2 (`horizontal_compressed_identity`): exact algebraic identity for
   `Z_t(X) = ∑_α ∑_{η ∈ {0,1}} X^η U_α(X) V_{α,t,η}(X)` over any commutative semiring.
3. Proposition 1 (`h3_dyadic_shift_identity`, `h3_block_transform_identity`,
   `h3_dyadic_block_index_shift`, `h3_two_pass_intervals_disjoint`, `h3_stage2_slice_packing`):
   exact shift and block-transform identities for `H₃` (Eqs. (4.13)–(4.14)), including segment
   base `y_s`, midpoint `σ₀`, half-width `d_ℓ`, two-pass disjoint monotone `w`-intervals
   `[σ₀, σ₀ + 3 d_ℓ - 3]`, and disjoint `2 Q`-slice packing.
-/

open Finset BigOperators Polynomial

namespace PrimeMTM

/-- Kronecker packing `Y ↦ x^(2d)` from `(R[z])[Y]` to `R[x]`. -/
noncomputable def kroneckerPack {R : Type*} [Semiring R] (d : ℕ) (F : Polynomial (Polynomial R)) :
    Polynomial R :=
  F.sum fun k fk => fk * Polynomial.X ^ (2 * d * k)

lemma coeff_kroneckerPack_of_lt {R : Type*} [Semiring R] {d : ℕ}
    {F : Polynomial (Polynomial R)} (hdeg : ∀ k, ∀ s ≥ 2 * d, (F.coeff k).coeff s = 0)
    (k s : ℕ) (hs : s < 2 * d) :
    (kroneckerPack d F).coeff (2 * d * k + s) = (F.coeff k).coeff s := by
  unfold kroneckerPack
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ F.support,
      (F.coeff j * Polynomial.X ^ (2 * d * j)).coeff (2 * d * k + s) =
        if j = k then (F.coeff k).coeff s else 0 := by
    intro j _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hjk : j = k
    · subst hjk
      have hle : 2 * d * j ≤ 2 * d * j + s := Nat.le_add_right _ _
      simp [hle]
    · simp only [hjk, ↓reduceIte]
      split_ifs with h1
      · have hj_lt : j < k := by
          by_contra h
          push Not at h
          have hgt : k + 1 ≤ j := lt_of_le_of_ne h (Ne.symm hjk)
          have hmul : 2 * d * (k + 1) ≤ 2 * d * j := Nat.mul_le_mul_left (2 * d) hgt
          have : 2 * d * k + 2 * d ≤ 2 * d * j := by linarith
          omega
        have hmul : 2 * d * (j + 1) ≤ 2 * d * k := Nat.mul_le_mul_left (2 * d) hj_lt
        have hge : 2 * d ≤ 2 * d * k + s - 2 * d * j := by
          have : 2 * d * j + 2 * d ≤ 2 * d * k := by linarith
          omega
        exact hdeg j _ hge
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hk, Polynomial.coeff_zero]

/-- `kroneckerPack` is a ring homomorphism `Polynomial (Polynomial R) →+* Polynomial R`. -/
lemma kroneckerPack_eq_eval₂ {R : Type*} [CommSemiring R] (d : ℕ)
    (F : Polynomial (Polynomial R)) :
    kroneckerPack d F = Polynomial.eval₂ (RingHom.id (Polynomial R)) (Polynomial.X ^ (2 * d)) F := by
  unfold kroneckerPack
  simp only [Polynomial.eval₂_eq_sum, RingHom.id_apply, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pow_mul]

lemma kroneckerPack_mul {R : Type*} [CommSemiring R] (d : ℕ)
    (F₁ F₂ : Polynomial (Polynomial R)) :
    kroneckerPack d (F₁ * F₂) = kroneckerPack d F₁ * kroneckerPack d F₂ := by
  rw [kroneckerPack_eq_eval₂, kroneckerPack_eq_eval₂, kroneckerPack_eq_eval₂,
      Polynomial.eval₂_mul]

/-- **Zero-Carry Kronecker Slice Recovery in Characteristic 2 (Section 4.3):**
For any `F₁, F₂ ∈ ((ZMod 2)[z])[Y]` whose coefficients all have degree strictly less than `d`,
the product `F₁ * F₂` has all coefficients of degree strictly less than `2 * d`, and every
`2 * d`-bit slice of `kroneckerPack d F₁ * kroneckerPack d F₂` equals the exact unreduced
convolution coefficient `(F₁ * F₂).coeff k`. -/
theorem kronecker_f2_mul_slice (d : ℕ) (F₁ F₂ : Polynomial (Polynomial (ZMod 2)))
    (h₁ : ∀ k, ∀ s ≥ d, (F₁.coeff k).coeff s = 0)
    (h₂ : ∀ k, ∀ s ≥ d, (F₂.coeff k).coeff s = 0)
    (k s : ℕ) (hs : s < 2 * d) :
    (kroneckerPack d F₁ * kroneckerPack d F₂).coeff (2 * d * k + s) =
      ((F₁ * F₂).coeff k).coeff s := by
  rw [← kroneckerPack_mul]
  apply coeff_kroneckerPack_of_lt _ k s hs
  intro m t ht
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro x _
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro y hy
  rw [Finset.mem_antidiagonal] at hy
  by_cases hy1 : y.1 < d
  · have hy2 : d ≤ y.2 := by omega
    rw [h₂ x.2 y.2 hy2, mul_zero]
  · push Not at hy1
    rw [h₁ x.1 y.1 hy1, zero_mul]

/-- **Lemma 9, Stage 2 (Horizontal Compressed Convolution Identity):**
Over any commutative semiring `K`, let `W1 > 0`, `Q > 0`, `F, G : ℕ → K`, and `φ : ℕ → K`.
Define `U_α(X) = ∑_{i < Q} F(i W₁ + α) X^i` and
`V_{α,η}(X) = ∑_{j < Q} (∑_{β < W₁, (α + β)/W₁ = η} G(j W₁ + β) φ((α + β) % W₁)) X^j`.
Then the `r`-th coefficient of `Z(X) = ∑_{α < W₁} ∑_{η < 2} X^η U_α(X) V_{α,η}(X)` equals the
linearly compressed horizontal convolution over all pairs `(u, v)` with `u, v < Q * W₁` whose
sum lies in the `r`-th `W₁`-block `[r W₁, (r + 1) W₁)`. -/
theorem horizontal_compressed_identity {K : Type*} [CommSemiring K]
    (W1 Q : ℕ) (hW1 : 0 < W1) (F G φ : ℕ → K) (r : ℕ) :
    let U : ℕ → Polynomial K := fun α =>
      ∑ i ∈ Finset.range Q, Polynomial.C (F (i * W1 + α)) * Polynomial.X ^ i
    let V : ℕ → ℕ → Polynomial K := fun α η =>
      ∑ j ∈ Finset.range Q,
        Polynomial.C (∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
          G (j * W1 + β) * φ ((α + β) % W1)) * Polynomial.X ^ j
    let Z : Polynomial K :=
      ∑ α ∈ Finset.range W1, ∑ η ∈ Finset.range 2, Polynomial.X ^ η * U α * V α η
    Z.coeff r =
      ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
        if (u + v) / W1 = r then F u * G v * φ ((u + v) % W1) else 0 := by
  intro U V Z
  have hZ : Z.coeff r =
      ∑ α ∈ Finset.range W1, ∑ η ∈ Finset.range 2,
        ∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
          ∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
            if i + j + η = r then F (i * W1 + α) * G (j * W1 + β) * φ ((α + β) % W1) else 0 := by
    dsimp only [Z, U, V]
    simp only [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun η _ => ?_
    have hexpand :
        Polynomial.X ^ η * (∑ i ∈ Finset.range Q, Polynomial.C (F (i * W1 + α)) * Polynomial.X ^ i) *
          (∑ j ∈ Finset.range Q,
            Polynomial.C (∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
              G (j * W1 + β) * φ ((α + β) % W1)) * Polynomial.X ^ j) =
        ∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
          Polynomial.X ^ η * (Polynomial.C (F (i * W1 + α)) * Polynomial.X ^ i) *
            (Polynomial.C (∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
              G (j * W1 + β) * φ ((α + β) % W1)) * Polynomial.X ^ j) := by
      have h1 : Polynomial.X ^ η *
          (∑ i ∈ Finset.range Q, Polynomial.C (F (i * W1 + α)) * Polynomial.X ^ i) =
          ∑ i ∈ Finset.range Q, Polynomial.X ^ η * (Polynomial.C (F (i * W1 + α)) * Polynomial.X ^ i) :=
        Finset.mul_sum _ _ _
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hexpand, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul :
        Polynomial.X ^ η * (Polynomial.C (F (i * W1 + α)) * Polynomial.X ^ i) *
          (Polynomial.C (∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
              G (j * W1 + β) * φ ((α + β) % W1)) * Polynomial.X ^ j) =
          Polynomial.C (F (i * W1 + α) *
            (∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
              G (j * W1 + β) * φ ((α + β) % W1))) * Polynomial.X ^ (i + j + η) := by
      simp only [map_mul]
      ring
    rw [hmul, Polynomial.coeff_C_mul_X_pow]
    by_cases h : i + j + η = r
    · simp only [h, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    · have h' : r ≠ i + j + η := Ne.symm h
      simp [h, h']
  rw [hZ]
  have hcollapse :
      (∑ α ∈ Finset.range W1, ∑ η ∈ Finset.range 2,
        ∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
          ∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
            if i + j + η = r then F (i * W1 + α) * G (j * W1 + β) * φ ((α + β) % W1) else 0) =
      ∑ i ∈ Finset.range Q, ∑ α ∈ Finset.range W1,
        ∑ j ∈ Finset.range Q, ∑ β ∈ Finset.range W1,
          if (i * W1 + α + (j * W1 + β)) / W1 = r then
            F (i * W1 + α) * G (j * W1 + β) * φ ((i * W1 + α + (j * W1 + β)) % W1)
          else 0 := by
    trans (∑ α ∈ Finset.range W1, ∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
        ∑ β ∈ Finset.range W1,
          if i + j + (α + β) / W1 = r then F (i * W1 + α) * G (j * W1 + β) * φ ((α + β) % W1) else 0)
    · refine Finset.sum_congr rfl fun α hα => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hαW : α < W1 := Finset.mem_range.mp hα
      have hreplace :
          (∑ η ∈ Finset.range 2,
            ∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
              if i + j + η = r then F (i * W1 + α) * G (j * W1 + β) * φ ((α + β) % W1) else 0) =
          ∑ η ∈ Finset.range 2,
            ∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
              if i + j + (α + β) / W1 = r then
                F (i * W1 + α) * G (j * W1 + β) * φ ((α + β) % W1)
              else 0 := by
        refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun β hβ => ?_
        rw [(Finset.mem_filter.mp hβ).2]
      rw [hreplace, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun β _ => rfl
        ext β
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨η, _, hβ, _⟩; exact hβ
        · intro hβ
          exact ⟨(α + β) / W1, Nat.div_lt_of_lt_mul (by omega), hβ, rfl⟩
      · intro η₁ _ η₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro β hβ1 hβ2
        exact hne ((Finset.mem_filter.mp hβ1).2.symm.trans (Finset.mem_filter.mp hβ2).2)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
      have hdiv : (i * W1 + α + (j * W1 + β)) / W1 = i + j + (α + β) / W1 := by
        have hrew : i * W1 + α + (j * W1 + β) = (α + β) + (i + j) * W1 := by ring
        rw [hrew, Nat.add_mul_div_right _ _ hW1]
        omega
      have hmod : (i * W1 + α + (j * W1 + β)) % W1 = (α + β) % W1 := by
        have hrew : i * W1 + α + (j * W1 + β) = (α + β) + (i + j) * W1 := by ring
        rw [hrew, Nat.add_mul_mod_self_right]
      rw [hdiv, hmod]
  rw [hcollapse]
  have hsum_split : ∀ (f : ℕ → K),
      ∑ i ∈ Finset.range Q, ∑ α ∈ Finset.range W1, f (i * W1 + α) =
        ∑ u ∈ Finset.range (Q * W1), f u := by
    intro f
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 * W1 + p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1 h2 ⊢
      have : (p.1 + 1) * W1 ≤ Q * W1 := Nat.mul_le_mul_right W1 h1
      linarith
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨_, h1b⟩
      rcases Finset.mem_product.mp hp₂ with ⟨_, h2b⟩
      rw [Finset.mem_range] at h1b h2b
      have hq : p₁.1 = p₂.1 := by
        have h1 : (p₁.1 * W1 + p₁.2) / W1 = p₁.1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt h1b, zero_add]
        have h2 : (p₂.1 * W1 + p₂.2) / W1 = p₂.1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt h2b, zero_add]
        rw [← h1, heq, h2]
      have hr : p₁.2 = p₂.2 := by
        have h1 : (p₁.1 * W1 + p₁.2) % W1 = p₁.2 := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1b]
        have h2 : (p₂.1 * W1 + p₂.2) % W1 = p₂.2 := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2b]
        rw [← h1, heq, h2]
      exact Prod.ext hq hr
    · intro u hu
      rw [Finset.mem_range] at hu
      refine ⟨(u / W1, u % W1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.mem_range]; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      · rw [Finset.mem_range]; exact Nat.mod_lt u hW1
      · exact Nat.div_add_mod' u W1
    · intro p _; rfl
  have hinner : ∀ u : ℕ,
      (∑ j ∈ Finset.range Q, ∑ β ∈ Finset.range W1,
          if (u + (j * W1 + β)) / W1 = r then F u * G (j * W1 + β) * φ ((u + (j * W1 + β)) % W1) else 0) =
      ∑ v ∈ Finset.range (Q * W1),
          if (u + v) / W1 = r then F u * G v * φ ((u + v) % W1) else 0 := fun u =>
    hsum_split (fun v => if (u + v) / W1 = r then F u * G v * φ ((u + v) % W1) else 0)
  simp_rw [hinner]
  exact hsum_split (fun u => ∑ v ∈ Finset.range (Q * W1),
    if (u + v) / W1 = r then F u * G v * φ ((u + v) % W1) else 0)

/-- **Proposition 1 (H₃ Dyadic Splitting Shift Identity):**
For odd `a`, `b ≥ 1`, `u = a²`, `v = 4 b²`, and a dyadic split `[x₀, x₀ + 2 L₂)` where
`2 * W3 ∣ x₀` and `2 * W3 ∣ L2`, if `u ∈ [x₀ + L₂, x₀ + 2 L₂)` and `v ∈ [x₀, x₀ + L₂)`, then:
1. `u ≠ v` and `v < u`;
2. `W3 ∣ (x₀ + L₂) / 2`;
3. `u - (x₀ + L₂) < L₂` and `(x₀ + L₂) / 2 - 2 * b² < L₂`;
4. `u - v / 2 = (x₀ + L₂) / 2 + (u - (x₀ + L₂)) + ((x₀ + L₂) / 2 - 2 * b²)`. -/
theorem h3_dyadic_shift_identity {a b W3 x0 L2 : ℕ}
    (_ha : Odd a) (_hb : 1 ≤ b)
    (hx0 : 2 * W3 ∣ x0) (hL2 : 2 * W3 ∣ L2)
    (hu_lo : x0 + L2 ≤ a ^ 2) (hu_hi : a ^ 2 < x0 + 2 * L2)
    (hv_lo : x0 ≤ 4 * b ^ 2) (hv_hi : 4 * b ^ 2 < x0 + L2) :
    a ^ 2 ≠ 4 * b ^ 2 ∧
    W3 ∣ (x0 + L2) / 2 ∧
    a ^ 2 - (x0 + L2) < L2 ∧
    (x0 + L2) / 2 - 2 * b ^ 2 < L2 ∧
    a ^ 2 - (4 * b ^ 2) / 2 =
      (x0 + L2) / 2 + (a ^ 2 - (x0 + L2)) + ((x0 + L2) / 2 - 2 * b ^ 2) := by
  rcases hx0 with ⟨k₁, rfl⟩
  rcases hL2 with ⟨k₂, rfl⟩
  have hhalf : (2 * W3 * k₁ + 2 * W3 * k₂) / 2 = W3 * (k₁ + k₂) := by
    have : 2 * W3 * k₁ + 2 * W3 * k₂ = 2 * (W3 * (k₁ + k₂)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  have hdiv_v : (4 * b ^ 2) / 2 = 2 * b ^ 2 := by omega
  rw [hhalf, hdiv_v]
  have hW2 : 2 * W3 * k₁ = 2 * (W3 * k₁) := by ring
  have hL2' : 2 * W3 * k₂ = 2 * (W3 * k₂) := by ring
  have hsum2 : W3 * (k₁ + k₂) = W3 * k₁ + W3 * k₂ := by ring
  refine ⟨by omega, ⟨k₁ + k₂, rfl⟩, by omega, by omega, by omega⟩

/-- **Proposition 1, Eq. (4.13) (Block-Transform Identity for `H₃` on Segment Base `y_s`):**
Partitioning `[y_s, y_s + h L₂)` into blocks of length `L₂` with `2 * W3 ∣ y_s` and
`2 * W3 ∣ L₂`, for any off-diagonal pair `σ' < σ` with
`y_s + σ L₂ ≤ a² < y_s + (σ + 1) L₂` and `y_s + σ' L₂ ≤ 4 b² < y_s + (σ' + 1) L₂`, setting
`w := 2 * σ - σ' - 1` guarantees:
1. `4 * b² < a²` (so `a > 2 * b` holds automatically);
2. `1 ≤ w` and `W3 ∣ (y_s + w * L₂) / 2`;
3. `a² - (y_s + σ * L₂) < L₂` and `(y_s + (σ' + 1) * L₂) / 2 - 2 * b² < L₂`;
4. `a² - 2 * b² = (y_s + w * L₂) / 2 + (a² - (y_s + σ * L₂)) + ((y_s + (σ' + 1) * L₂) / 2 - 2 * b²)`. -/
theorem h3_block_transform_identity {a b W3 ys L2 σ σ' : ℕ}
    (hys : 2 * W3 ∣ ys) (hL2 : 2 * W3 ∣ L2) (hL2_pos : 0 < L2) (hσσ' : σ' < σ)
    (ha_lo : ys + σ * L2 ≤ a ^ 2) (ha_hi : a ^ 2 < ys + (σ + 1) * L2)
    (hb_lo : ys + σ' * L2 ≤ 4 * b ^ 2) (hb_hi : 4 * b ^ 2 < ys + (σ' + 1) * L2) :
    4 * b ^ 2 < a ^ 2 ∧
    1 ≤ 2 * σ - σ' - 1 ∧
    W3 ∣ (ys + (2 * σ - σ' - 1) * L2) / 2 ∧
    a ^ 2 - (ys + σ * L2) < L2 ∧
    (ys + (σ' + 1) * L2) / 2 - 2 * b ^ 2 < L2 ∧
    a ^ 2 - 2 * b ^ 2 =
      (ys + (2 * σ - σ' - 1) * L2) / 2 + (a ^ 2 - (ys + σ * L2)) +
        ((ys + (σ' + 1) * L2) / 2 - 2 * b ^ 2) := by
  rcases hys with ⟨s, rfl⟩
  rcases hL2 with ⟨k, rfl⟩
  have hhalf_w : (2 * W3 * s + (2 * σ - σ' - 1) * (2 * W3 * k)) / 2 =
      W3 * (s + (2 * σ - σ' - 1) * k) := by
    have : 2 * W3 * s + (2 * σ - σ' - 1) * (2 * W3 * k) =
        2 * (W3 * (s + (2 * σ - σ' - 1) * k)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  have hhalf_b : (2 * W3 * s + (σ' + 1) * (2 * W3 * k)) / 2 =
      W3 * (s + (σ' + 1) * k) := by
    have : 2 * W3 * s + (σ' + 1) * (2 * W3 * k) =
        2 * (W3 * (s + (σ' + 1) * k)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  rw [hhalf_w, hhalf_b]
  have h1 : (σ' + 1) * (2 * W3 * k) ≤ σ * (2 * W3 * k) := Nat.mul_le_mul_right _ hσσ'
  have hlt : 4 * b ^ 2 < a ^ 2 := lt_of_lt_of_le hb_hi (le_trans (Nat.add_le_add_left h1 _) ha_lo)
  have h2b_le : 2 * b ^ 2 ≤ W3 * (s + (σ' + 1) * k) := by
    have : 4 * b ^ 2 < 2 * (W3 * (s + (σ' + 1) * k)) := by linarith
    omega
  have h2b_ge : W3 * (s + σ' * k) ≤ 2 * b ^ 2 := by
    have : 2 * (W3 * (s + σ' * k)) ≤ 4 * b ^ 2 := by linarith
    omega
  refine ⟨hlt, by omega, ⟨s + (2 * σ - σ' - 1) * k, rfl⟩, ?_, ?_, ?_⟩
  · have : (σ + 1) * (2 * W3 * k) = σ * (2 * W3 * k) + 2 * W3 * k := by ring
    omega
  · have hdiff : W3 * (s + (σ' + 1) * k) = W3 * (s + σ' * k) + W3 * k := by ring
    have h2Wk : 2 * (W3 * k) = 2 * W3 * k := by ring
    have hWk_pos : 0 < W3 * k := by omega
    omega
  · have hw_nat : (2 * σ - σ' - 1) + (σ' + 1) = 2 * σ := by omega
    have hmul : W3 * (s + (2 * σ - σ' - 1) * k) + W3 * (s + (σ' + 1) * k) =
        2 * W3 * s + σ * (2 * W3 * k) := by
      calc W3 * (s + (2 * σ - σ' - 1) * k) + W3 * (s + (σ' + 1) * k)
          = 2 * W3 * s + ((2 * σ - σ' - 1) + (σ' + 1)) * (W3 * k) := by ring
        _ = 2 * W3 * s + (2 * σ) * (W3 * k) := by rw [hw_nat]
        _ = 2 * W3 * s + σ * (2 * W3 * k) := by ring
    omega

/-- **Proposition 1 (Stage 2 Dyadic Block-Index Shift Identity):**
For any dyadic block with midpoint `σ₀ ≥ d_ℓ ≥ 1`, pairing
`σ = σ₀ + σ_t` and `σ' = σ₀ - 1 - σ'_t` (`σ_t, σ'_t < d_ℓ`) gives `σ' < σ` and
`2 * σ - σ' - 1 = σ₀ + (2 * σ_t + σ'_t)`. -/
theorem h3_dyadic_block_index_shift {σ0 d_l σ_t σ'_t : ℕ}
    (_hd : 1 ≤ d_l) (_hσ0 : d_l ≤ σ0) (_hσ : σ_t < d_l) (hσ' : σ'_t < d_l) :
    (σ0 - 1 - σ'_t) < (σ0 + σ_t) ∧
    2 * (σ0 + σ_t) - (σ0 - 1 - σ'_t) - 1 = σ0 + (2 * σ_t + σ'_t) := by
  omega

/-- **Proposition 1, Stage 2 (Two-Pass Disjoint Monotone `w`-Intervals):**
At dyadic level `ℓ` with `d_ℓ ≥ 1`, any two midpoints `σ₀₁, σ₀₂` in the same parity pass
(`σ₀₁ ≡ σ₀₂ ≡ d_ℓ` or `3 d_ℓ (mod 4 d_ℓ)`, so `σ₀₁ + 4 * d_ℓ ≤ σ₀₂`) produce output indices
`w₁ = σ₀₁ + 2 * σ_t₁ + σ'_t₁ ∈ [σ₀₁, σ₀₁ + 3 * d_ℓ - 3]` and
`w₂ = σ₀₂ + 2 * σ_t₂ + σ'_t₂ ∈ [σ₀₂, σ₀₂ + 3 * d_ℓ - 3]` satisfying `w₁ < σ₀₂ ≤ w₂`.
Hence within each of the two ascending passes, all output `w`-intervals are strictly disjoint
and monotone, allowing linear-pass MTM accumulation. -/
theorem h3_two_pass_intervals_disjoint {d_l σ0₁ σ0₂ σ_t₁ σ'_t₁ σ_t₂ σ'_t₂ : ℕ}
    (_hd : 1 ≤ d_l) (hsep : σ0₁ + 4 * d_l ≤ σ0₂)
    (h1 : σ_t₁ < d_l) (h1' : σ'_t₁ < d_l)
    (h2 : σ_t₂ < d_l) (h2' : σ'_t₂ < d_l) :
    (σ0₁ ≤ σ0₁ + (2 * σ_t₁ + σ'_t₁) ∧ σ0₁ + (2 * σ_t₁ + σ'_t₁) ≤ σ0₁ + 3 * d_l - 3) ∧
    (σ0₂ ≤ σ0₂ + (2 * σ_t₂ + σ'_t₂) ∧ σ0₂ + (2 * σ_t₂ + σ'_t₂) ≤ σ0₂ + 3 * d_l - 3) ∧
    σ0₁ + (2 * σ_t₁ + σ'_t₁) < σ0₂ + (2 * σ_t₂ + σ'_t₂) := by
  omega

/-- **Proposition 1, Stage 2 (Disjoint `2 Q`-Slice Packing Identity):**
Let `U σ_t, V σ'_t ∈ K[X]` have `natDegree < Q` (with `Q ≥ 1`), and `η ≤ 1`. Packing
`𝒰(X) = ∑_{σ_t < d_ℓ} U(σ_t) * X^(4 Q σ_t)` and `𝒱(X) = ∑_{σ'_t < d_ℓ} V(σ'_t) * X^(2 Q σ'_t)`,
for every slice index `s` and offset `r0 < 2 Q`, the coefficient of `X^(2 Q s + r0)` in
`X^η * 𝒰(X) * 𝒱(X)` equals the exact sum over `2 σ_t + σ'_t = s` of the `r0`-th coefficient
of `X^η * U(σ_t) * V(σ'_t)`, with zero cross-slice overlap. -/
theorem h3_stage2_slice_packing {K : Type*} [CommRing K] {Q d_l η : ℕ}
    (_hQ : 0 < Q) (hη : η ≤ 1)
    (U V : ℕ → Polynomial K)
    (hU : ∀ i < d_l, ∀ d ≥ Q, (U i).coeff d = 0)
    (hV : ∀ j < d_l, ∀ d ≥ Q, (V j).coeff d = 0)
    (s r0 : ℕ) (hr0 : r0 < 2 * Q) :
    (Polynomial.X ^ η *
      (∑ i ∈ Finset.range d_l, U i * Polynomial.X ^ (4 * Q * i)) *
      (∑ j ∈ Finset.range d_l, V j * Polynomial.X ^ (2 * Q * j))).coeff (2 * Q * s + r0) =
    ∑ i ∈ Finset.range d_l, ∑ j ∈ Finset.range d_l,
      if 2 * i + j = s then (Polynomial.X ^ η * U i * V j).coeff r0 else 0 := by
  have hexp :
      Polynomial.X ^ η *
        (∑ i ∈ Finset.range d_l, U i * Polynomial.X ^ (4 * Q * i)) *
        (∑ j ∈ Finset.range d_l, V j * Polynomial.X ^ (2 * Q * j)) =
      ∑ i ∈ Finset.range d_l, ∑ j ∈ Finset.range d_l,
        (Polynomial.X ^ η * U i * V j) * Polynomial.X ^ (2 * Q * (2 * i + j)) := by
    have hleft : Polynomial.X ^ η * (∑ i ∈ Finset.range d_l, U i * Polynomial.X ^ (4 * Q * i)) =
        ∑ i ∈ Finset.range d_l, Polynomial.X ^ η * (U i * Polynomial.X ^ (4 * Q * i)) :=
      Finset.mul_sum _ _ _
    rw [hleft, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow : Polynomial.X ^ (4 * Q * i) * Polynomial.X ^ (2 * Q * j) =
        (Polynomial.X : Polynomial K) ^ (2 * Q * (2 * i + j)) := by
      rw [← pow_add]
      congr 1; ring
    calc Polynomial.X ^ η * (U i * Polynomial.X ^ (4 * Q * i)) * (V j * Polynomial.X ^ (2 * Q * j))
        = (Polynomial.X ^ η * U i * V j) * (Polynomial.X ^ (4 * Q * i) * Polynomial.X ^ (2 * Q * j)) := by ring
      _ = (Polynomial.X ^ η * U i * V j) * Polynomial.X ^ (2 * Q * (2 * i + j)) := by rw [hpow]
  rw [hexp, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  -- Show `(X^η * U i * V j).coeff m = 0` for all `m ≥ 2 * Q`.
  have hvanish : ∀ m ≥ 2 * Q, (Polynomial.X ^ η * U i * V j).coeff m = 0 := by
    intro m hm
    rw [mul_assoc, Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : Q ≤ x.1
      · rw [hU i hi x.1 hx1, zero_mul]
      · have hx2 : Q ≤ x.2 := by omega
        rw [hV j hj x.2 hx2, mul_zero]
    · rfl
  rw [mul_comm (Polynomial.X ^ η * U i * V j), Polynomial.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · subst h2
    have hsub : 2 * Q * (2 * i + j) + r0 - 2 * Q * (2 * i + j) = r0 := by omega
    rw [hsub]
  · apply hvanish
    have hlt : 2 * i + j < s := by
      by_contra hge
      push Not at hge
      have hgt : s < 2 * i + j := lt_of_le_of_ne hge (Ne.symm h2)
      have hmul1 : 2 * Q * (s + 1) ≤ 2 * Q * (2 * i + j) := Nat.mul_le_mul_left (2 * Q) hgt
      have hmul2 : 2 * Q * (s + 1) = 2 * Q * s + 2 * Q := by ring
      omega
    have hmul3 : 2 * Q * (2 * i + j + 1) ≤ 2 * Q * s := Nat.mul_le_mul_left (2 * Q) hlt
    have hmul4 : 2 * Q * (2 * i + j + 1) = 2 * Q * (2 * i + j) + 2 * Q := by ring
    omega
  · exfalso; subst h2; omega
  · rfl

end PrimeMTM
