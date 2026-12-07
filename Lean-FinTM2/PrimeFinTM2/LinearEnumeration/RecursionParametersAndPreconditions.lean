import PrimeFinTM2.GapEnumeration.AsymptoticsTargetsAndPrecomputationPhases
import PrimeFinTM2.GapEnumeration.MachineAsymptoticTimeAndSpace

/-!
# Theorem 1 Concrete Parameters, Recursion-Tree Invariants & Precondition Discharge

Establishes the concrete parameter wiring, recursive interval invariants, recursion-tree
summability bounds, short-interval prime bounds, and precondition discharge for Theorem 1
(`Paper/main.tex`, Section 6.3, Eqs. (6.8)–(6.12)):

1. **Concrete Theorem 1 Parameters (`Section 1`)**:
   - `thm1NPrime p := p.K * p.L0`, `thm1ConvBitN p`, `thm1BatchT p`, `thm1ConvB p`, `thm1ConvB3 p`.
   - Interval-dependent `thm1OuterConvParams p L`, `thm1NearE p`, `thm1NearP p L`,
     `thm1NearL2 p L`, `thm1NearConvParams p L` (scaled cleanly to the recursive interval length `L`).
   - Uniform bit-width proxies `thm1WorkW p`, `thm1WorkWs p`, alignment unit `thm1AlignUnit p := 2 * p.B2 * p.W3`.
   - Large-multiplier cutoff `thm1AM K0 M := max 3 ⌈⌈√K₀⌉ / M⌉`, child aligned interval
     `thm1ChildInterval U X L a`, and streaming chunk size `thm1ChunkSize p`.
   - Decidable guard `thm1FastGuard N p : Bool`.
2. **Recursive Interval Invariants & Non-Straddling (`Section 2`)**:
   - `RecInv p s d X L M` (alignment, non-straddling of every `2 m L₀`, `L₀ / M² ≤ L ≤ 2 L₀ / M²`,
     `X < K₀ L`, `X + L ≤ 2 K₀ L₀ / M²`, `X + L ≤ n'`, `3^d ≤ M`, `M² < K₀`).
   - Exact root (`thm1RecInv_root`) and child (`thm1RecInv_child`) preservation, plus the
     non-straddling dichotomy `X_a + L_a ≤ 2 L₀ ∨ 2 L₀ ≤ X_a` (part of `thm1RecInv_child`).
   - `thm1AM` exact bounds: `K₀ ≤ (M * A_M)²` (so `a ≥ A_M` only uses primes `< 2 L₀`) and
     `3 ≤ a < A_M → (M * a)² < K₀` (so every recursive branch stays strictly inside `U_{K₀}`).
3. **Recursion-Tree Tuple Set `U_{K₀}` (`Section 3`)**:
   - `recTuples K0 : Finset (List ℕ)` of odd-integer tuples `(a₁, …, a_d)` (`aᵢ ≥ 3`, `prod < √K₀`).
   - Proves `∑ t ∈ recTuples K0, 1 / (t.prod : ℝ)^2 ≤ 18 / 13` and `(recTuples K0).card < 2 * K0`
     via `PrimeMTM.odd_recip_sq_sum_le` and `PrimeMTM.recursive_tuple_count_bound`.
4. **Precondition Discharge for Any Recursive Interval (`Section 4`)**:
   - `thm1FastGuard_implies_batch_preconds`
   - `thm1FastGuard_implies_evalPrec` (`EvalIntervalPrec` for any `(X, L)` with `U ∣ X, U ∣ L, U ≤ L ≤ 2 L₀, X + L ≤ n', X < K₀ L`)
   - `thm1FastGuard_implies_evalSizeHyp` (`EvalIntervalSizeHyp` for any such `(X, L)`)
5. **Short-Interval Prime Count & Eventual Validity (`Section 5`)**:
   - `primes_in_Ico_card_le`: every interval `[a, a + Δ)` (`Δ ≥ 10^6`) holds `≤ C * Δ / log Δ` primes
     (corollary of `short_interval_sifted_le` and `chebyshev_primeCounting_bounds`).
   - `eventually_thm1Params_basic` and pure threshold `thm1ThresholdN0`.
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: Concrete Theorem 1 Parameters & Decidable Guard -/

/-- Total Theorem 1 sieve upper bound `n' = K₀ * L₀`. -/
def thm1NPrime (p : SieveParams) : ℕ := p.K * p.L0

/-- Bit-width proxy `|n'| + 1` for `n' = p.K * p.L0`. -/
def thm1ConvBitN (p : SieveParams) : ℕ := (natEnc (thm1NPrime p)).length + 1

/-- Batch prime-counting precision parameter `T ≈ n' / 2^(60 * |N1hat|)` on `[0, n')`. -/
def thm1BatchT (p : SieveParams) : ℕ :=
  let n' := thm1NPrime p
  let L := thm1ConvBitN p
  let denom := 2 ^ (60 * (natEnc p.N1hat).length)
  min n' (max (2 * L + 4) (n' / denom + 1))

/-- Common Theorem 1 convolution fixed-point precision `B = 12 * bitN' + 2 * B₂ * R₄ + 80`. -/
def thm1ConvB (p : SieveParams) : ℕ :=
  12 * thm1ConvBitN p + 2 * p.B2 * p.R4 + 80

/-- Common Theorem 1 convolution Kronecker width `B₃ = 2 * B + 20 * bitN' + 4 * B₂ * R₄ + 100`. -/
def thm1ConvB3 (p : SieveParams) : ℕ :=
  2 * thm1ConvB p + 20 * thm1ConvBitN p + 4 * p.B2 * p.R4 + 100

/-- Outer convolution parameters (`cp`) tailored to any aligned interval length `L`. -/
def thm1OuterConvParams (p : SieveParams) (L : ℕ) : ConvParams :=
  let denom := p.B2 * p.W3
  let P := if denom = 0 then 1 else max 1 ((2 * L) / denom)
  let s := max 2 (natEnc (2 * P)).length
  let B := thm1ConvB p
  let B3 := thm1ConvB3 p
  ((((p.W1, p.Q), (p.B2, p.R4)), ((P, s), (B, B3))), ((p.B1, p.R2), (p.irredF2, p.W2)))

/-- Dyadic depth `e = max 1 (10 * |N1hat| + 2)` for `H₃` near-diagonal (`h = 2^e = Θ(N₁^10)`). -/
def thm1NearE (p : SieveParams) : ℕ :=
  max 1 (10 * (natEnc p.N1hat).length + 2)

/-- Even `P_near ≥ 2` such that `2^e * (P_near * B₂ * W₃) ≥ 4 * L`. -/
def thm1NearP (p : SieveParams) (L : ℕ) : ℕ :=
  let e := thm1NearE p
  let unit := 2 * 2 ^ e * p.B2 * p.W3
  if unit = 0 then 2
  else 2 * max 1 ((4 * L + unit - 1) / unit)

/-- Near-diagonal dyadic block length `L₂ = P_near * B₂ * W₃` tailored to `L`. -/
def thm1NearL2 (p : SieveParams) (L : ℕ) : ℕ :=
  thm1NearP p L * p.B2 * p.W3

/-- Inner `H₃` near-diagonal dyadic convolution parameters (`cpNear`) tailored to `L`. -/
def thm1NearConvParams (p : SieveParams) (L : ℕ) : ConvParams :=
  let P := thm1NearP p L
  let s := max 2 (natEnc (2 * P)).length
  let B := thm1ConvB p
  let B3 := thm1ConvB3 p
  ((((p.W1, p.Q), (p.B2, p.R4)), ((P, s), (B, B3))), ((p.B1, p.R2), (p.irredF2, p.W2)))

/-- Uniform bit-width parameter `W = O(N₁)` for all Theorem 1 submachines. -/
def thm1WorkW (p : SieveParams) : ℕ :=
  600 * thm1ConvBitN p + 120 * p.B2 * p.R4 + 4000

/-- Small bit-width parameter `Ws = O(N₂)` for `tmXorGapStreamIntoTape`. -/
def thm1WorkWs (p : SieveParams) : ℕ := thm2WorkWs p

/-- Alignment unit `U = 2 * B₂ * W₃` for Theorem 1 recursive intervals. -/
def thm1AlignUnit (p : SieveParams) : ℕ := 2 * p.B2 * p.W3

/-- Exact integer ceiling square root `⌈√k⌉`. -/
def thm1CeilSqrt (k : ℕ) : ℕ :=
  let r := Nat.sqrt k
  if r * r = k then r else r + 1

/-- Large-multiplier threshold `A_M := max 3 ⌈⌈√K₀⌉ / M⌉`. -/
def thm1AM (K0 M : ℕ) : ℕ :=
  if M = 0 then 3
  else max 3 ((thm1CeilSqrt K0 + M - 1) / M)

/-- Minimal `U`-aligned covering interval `[X_a, X_a + L_a)` for `[X / a², (X + L) / a²)`. -/
def thm1ChildInterval (U X L a : ℕ) : ℕ × ℕ :=
  let a2 := a * a
  if U = 0 ∨ a2 = 0 then (0, 0)
  else
    let loRaw := X / a2
    let hiRaw := (X + L + a2 - 1) / a2
    let Xa := (loRaw / U) * U
    let hiA := ((hiRaw + U - 1) / U) * U
    (Xa, hiA - Xa)

/-- Streaming binary-output prime chunk count `kChunk = max 1 (L₀ * R₁² / N1hat²)`. -/
def thm1ChunkSize (p : SieveParams) : ℕ :=
  if p.N1hat = 0 then 1 else max 1 ((p.L0 * (p.R1 * p.R1)) / (p.N1hat * p.N1hat))

/-- Decidable fast-path guard for Theorem 1 (discharging all preconditions of `tmBatchPrimeCount`,
`EvalIntervalPrec`, `EvalIntervalSizeHyp`, `RecInv`, and `tmDecodeCertifyInterval`). -/
def thm1FastGuard (N : ℕ) (p : SieveParams) : Bool :=
  let n' := thm1NPrime p
  let T := thm1BatchT p
  let Lbit := thm1ConvBitN p
  let Δ₀ := disagreementRadius n' Lbit T
  let U := thm1AlignUnit p
  let cpMax := thm1OuterConvParams p (2 * p.L0)
  let cpNearMax := thm1NearConvParams p (2 * p.L0)
  let e := thm1NearE p
  let L2Max := thm1NearL2 p (2 * p.L0)
  let W := thm1WorkW p
  decide (
    100 ≤ N ∧ N < n' ∧ n' ≤ 2 * N ∧
    4 ≤ p.K ∧ 4 ≤ 2 * p.L0 ∧ 2 * p.L0 ≤ N ∧
    1 ≤ p.N1hat ∧ 1 ≤ p.W1 ∧ 2 ≤ p.W2 ∧ 1 ≤ p.W3 ∧ 1 ≤ p.Q ∧
    1 ≤ p.R1 ∧ 2 ≤ p.R2 ∧ 1 ≤ p.R3 ∧ 1 ≤ p.R4 ∧ 1 ≤ p.B1 ∧ 1 ≤ p.B2 ∧ 2 ≤ p.L0 ∧
    p.Q * p.W1 = p.W3 ∧ p.B1 = 2 * p.R2 * p.R3 ∧
    p.W2 ≤ n' ∧
    2 * Lbit + 4 ≤ T ∧ T ≤ n' ∧ 2 * Δ₀ + 1 < p.W2 ∧
    U ∣ p.L0 ∧ 1 ≤ U ∧
    (2 * U + 2) * (2 * p.K * p.K) ≤ p.L0 ∧
    2 ^ e * U * p.K ≤ p.L0 ∧
    2 ^ e ≤ n' ∧
    cpJ cpMax ≤ 4 * n' ∧ cpJ cpNearMax ≤ 4 * n' ∧
    (convParamsEnc cpMax).length + (convParamsEnc cpNearMax).length + 200 ≤ W ∧
    (natEnc (100 * n' + 200 * p.L0 + 100 * p.W3 + 100 * L2Max +
      100 * (cpJ cpMax + cpJ cpNearMax + 1) * p.B2 * p.W3 + 100)).length ≤ W ∧
    thm1WorkWs p ≤ W ∧
    p.B2 * p.R4 ≤ p.N1hat ∧ p.N1hat ≤ 2 * Lbit ∧
    (p.W2 / p.W1) * p.R3 ≤ p.W2
  )

lemma thm1FastGuard_eq_true_iff (N : ℕ) (p : SieveParams) :
    thm1FastGuard N p = true ↔
      let n' := thm1NPrime p
      let T := thm1BatchT p
      let Lbit := thm1ConvBitN p
      let Δ₀ := disagreementRadius n' Lbit T
      let U := thm1AlignUnit p
      let cpMax := thm1OuterConvParams p (2 * p.L0)
      let cpNearMax := thm1NearConvParams p (2 * p.L0)
      let e := thm1NearE p
      let L2Max := thm1NearL2 p (2 * p.L0)
      let W := thm1WorkW p
      100 ≤ N ∧ N < n' ∧ n' ≤ 2 * N ∧
      4 ≤ p.K ∧ 4 ≤ 2 * p.L0 ∧ 2 * p.L0 ≤ N ∧
      1 ≤ p.N1hat ∧ 1 ≤ p.W1 ∧ 2 ≤ p.W2 ∧ 1 ≤ p.W3 ∧ 1 ≤ p.Q ∧
      1 ≤ p.R1 ∧ 2 ≤ p.R2 ∧ 1 ≤ p.R3 ∧ 1 ≤ p.R4 ∧ 1 ≤ p.B1 ∧ 1 ≤ p.B2 ∧ 2 ≤ p.L0 ∧
      p.Q * p.W1 = p.W3 ∧ p.B1 = 2 * p.R2 * p.R3 ∧
      p.W2 ≤ n' ∧
      2 * Lbit + 4 ≤ T ∧ T ≤ n' ∧ 2 * Δ₀ + 1 < p.W2 ∧
      U ∣ p.L0 ∧ 1 ≤ U ∧
      (2 * U + 2) * (2 * p.K * p.K) ≤ p.L0 ∧
      2 ^ e * U * p.K ≤ p.L0 ∧
      2 ^ e ≤ n' ∧
      cpJ cpMax ≤ 4 * n' ∧ cpJ cpNearMax ≤ 4 * n' ∧
      (convParamsEnc cpMax).length + (convParamsEnc cpNearMax).length + 200 ≤ W ∧
      (natEnc (100 * n' + 200 * p.L0 + 100 * p.W3 + 100 * L2Max +
        100 * (cpJ cpMax + cpJ cpNearMax + 1) * p.B2 * p.W3 + 100)).length ≤ W ∧
      thm1WorkWs p ≤ W ∧
      p.B2 * p.R4 ≤ p.N1hat ∧ p.N1hat ≤ 2 * Lbit ∧
      (p.W2 / p.W1) * p.R3 ≤ p.W2 := by
  unfold thm1FastGuard
  simp only [decide_eq_true_eq]

/-! ## Section 2: `thm1AM`, Child Intervals, Non-Straddling & `RecInv` -/

lemma thm1CeilSqrt_spec (k : ℕ) :
    k ≤ (thm1CeilSqrt k) ^ 2 ∧ (1 ≤ k → (thm1CeilSqrt k - 1) ^ 2 < k) := by
  unfold thm1CeilSqrt
  dsimp only
  set r := Nat.sqrt k
  have hr_le : r * r ≤ k := Nat.sqrt_le k
  have hr_lt : k < (r + 1) * (r + 1) := Nat.lt_succ_sqrt k
  split_ifs with heq
  · refine ⟨by nlinarith, fun hk1 => ?_⟩
    have hr1 : 1 ≤ r := by nlinarith
    have hsub : (r - 1) ^ 2 < r * r := by
      have h1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr1
      nlinarith
    linarith [heq, hsub]
  · refine ⟨by nlinarith, fun _ => ?_⟩
    have hlt : r * r < k := by omega
    simpa [sq] using hlt

lemma thm1CeilSqrt_le (k : ℕ) : thm1CeilSqrt k ≤ Nat.sqrt k + 1 := by
  unfold thm1CeilSqrt; dsimp only; split_ifs <;> omega

lemma thm1AM_ge_three (K0 M : ℕ) : 3 ≤ thm1AM K0 M := by
  unfold thm1AM; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- Key property 1 of `thm1AM`: for `M ≥ 1`, `K₀ ≤ (M * thm1AM K0 M)²`, so every odd `a ≥ A_M`
with `a² p < 2 K₀ L₀ / M²` satisfies `p < 2 L₀` (all required primes lie on `P_base`). -/
lemma thm1AM_mul_sq_ge {K0 M : ℕ} (hM : 1 ≤ M) :
    K0 ≤ (M * thm1AM K0 M) ^ 2 := by
  unfold thm1AM
  have hMne : M ≠ 0 := by omega
  simp only [hMne, ↓reduceIte]
  set sK := thm1CeilSqrt K0
  have h1 : sK ≤ M * ((sK + M - 1) / M) := by
    have hmod := Nat.div_add_mod (sK + M - 1) M
    have hlt := Nat.mod_lt (sK + M - 1) hM
    omega
  have h2 : sK ≤ M * max 3 ((sK + M - 1) / M) :=
    le_trans h1 (Nat.mul_le_mul_left M (le_max_right _ _))
  exact le_trans (thm1CeilSqrt_spec K0).1 (Nat.pow_le_pow_left h2 2)

/-- Key property 2 of `thm1AM`: every `a ∈ [3, thm1AM K0 M)` satisfies `(M * a)² < K₀`! -/
lemma thm1AM_branch_lt {K0 M a : ℕ} (hK : 1 ≤ K0) (hM : 1 ≤ M)
    (ha3 : 3 ≤ a) (ha_lt : a < thm1AM K0 M) :
    (M * a) ^ 2 < K0 := by
  unfold thm1AM at ha_lt
  have hMne : M ≠ 0 := by omega
  simp only [hMne, ↓reduceIte] at ha_lt
  set sK := thm1CeilSqrt K0
  have hlt_ceil : a < (sK + M - 1) / M := by omega
  have ha1 : a + 1 ≤ (sK + M - 1) / M := hlt_ceil
  have hmul : M * (a + 1) ≤ sK + M - 1 := by
    have hle := Nat.mul_le_mul_left M ha1
    exact le_trans hle (Nat.mul_div_le (sK + M - 1) M)
  have hMa_lt : M * a < sK := by
    have hmul_eq : M * (a + 1) = M * a + M := by ring
    omega
  have hMa_le : M * a ≤ sK - 1 := by omega
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hMa_le 2) ((thm1CeilSqrt_spec K0).2 hK)

/-- Real lower bound `√K₀ / M ≤ thm1AM K0 M`. -/
lemma real_sqrt_div_le_thm1AM {K0 M : ℕ} (hM : 1 ≤ M) :
    Real.sqrt (K0 : ℝ) / (M : ℝ) ≤ (thm1AM K0 M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [div_le_iff₀ hM_pos]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hnat : K0 ≤ (thm1AM K0 M * M) ^ 2 := by
    rw [mul_comm]; exact thm1AM_mul_sq_ge hM
  exact_mod_cast hnat

/-- Exact specification of `thm1ChildInterval U X L a`. -/
lemma thm1ChildInterval_spec {U X L a : ℕ} (hU : 1 ≤ U) (hL : 1 ≤ L) (ha : 1 ≤ a) :
    let ch := thm1ChildInterval U X L a
    let a2 := a * a
    U ∣ ch.1 ∧ U ∣ ch.2 ∧ U ≤ ch.2 ∧
    ch.1 * a2 ≤ X ∧ X < (ch.1 + U) * a2 ∧
    X + L ≤ (ch.1 + ch.2) * a2 ∧
    (ch.1 + ch.2) * a2 ≤ X + L + (U + 1) * a2 ∧
    L ≤ ch.2 * a2 ∧
    ch.2 * a2 ≤ L + (2 * U + 2) * a2 ∧
    ch.1 * L ≤ X * ch.2 ∧
    ch.1 ≤ (X + a2 - 1) / a2 ∧
    (X + L + a2 - 1) / a2 ≤ ch.1 + ch.2 := by
  have ha2 : 1 ≤ a * a := Nat.mul_pos ha ha
  have hne : ¬ (U = 0 ∨ a * a = 0) := by omega
  dsimp only [thm1ChildInterval]
  simp only [hne, ↓reduceIte]
  set a2 := a * a
  set loRaw := X / a2
  set hiRaw := (X + L + a2 - 1) / a2
  set Xa := (loRaw / U) * U
  set hiA := ((hiRaw + U - 1) / U) * U
  have hlo_lt_hi : loRaw < hiRaw := by
    have h1 : X + a2 ≤ X + L + a2 - 1 := by omega
    have h2 : (X + a2) / a2 ≤ (X + L + a2 - 1) / a2 := Nat.div_le_div_right h1
    rw [Nat.add_div_right X ha2] at h2
    exact Nat.lt_of_succ_le h2
  have hXa_le_lo : Xa ≤ loRaw := Nat.div_mul_le_self loRaw U
  have hlo_lt_XaU : loRaw < Xa + U := by
    have hmod := Nat.div_add_mod loRaw U
    have hlt := Nat.mod_lt loRaw hU
    rw [mul_comm] at hmod; omega
  have hhiRaw_le_hiA : hiRaw ≤ hiA := by
    have hmod := Nat.div_add_mod (hiRaw + U - 1) U
    have hlt := Nat.mod_lt (hiRaw + U - 1) hU
    rw [mul_comm] at hmod; omega
  have hhiA_lt_hiRawU : hiA < hiRaw + U := by
    have h1 : hiA ≤ hiRaw + U - 1 := Nat.div_mul_le_self (hiRaw + U - 1) U
    omega
  have hXa_lt_hiA : Xa < hiA := lt_of_le_of_lt hXa_le_lo (lt_of_lt_of_le hlo_lt_hi hhiRaw_le_hiA)
  have hU_dvd_Xa : U ∣ Xa := dvd_mul_left U _
  have hU_dvd_hiA : U ∣ hiA := dvd_mul_left U _
  have hU_dvd_La : U ∣ hiA - Xa := Nat.dvd_sub hU_dvd_hiA hU_dvd_Xa
  have hLa_ge_U : U ≤ hiA - Xa := Nat.le_of_dvd (by omega) hU_dvd_La
  have hXa_hiA : Xa + (hiA - Xa) = hiA := Nat.add_sub_cancel' (le_of_lt hXa_lt_hiA)
  have hlo_a2_le : loRaw * a2 ≤ X := Nat.div_mul_le_self X a2
  have hX_lt_lo1 : X < (loRaw + 1) * a2 := by
    have hmod := Nat.div_add_mod X a2
    have hlt := Nat.mod_lt X ha2
    have h1 : (loRaw + 1) * a2 = a2 * (X / a2) + a2 := by dsimp only [loRaw]; ring
    omega
  have hXa_a2_le : Xa * a2 ≤ X := le_trans (Nat.mul_le_mul_right a2 hXa_le_lo) hlo_a2_le
  have hX_lt_XaU : X < (Xa + U) * a2 :=
    lt_of_lt_of_le hX_lt_lo1 (Nat.mul_le_mul_right a2 (by omega))
  have hXL_le_hiRaw : X + L ≤ hiRaw * a2 := by
    have hmod := Nat.div_add_mod (X + L + a2 - 1) a2
    have hlt := Nat.mod_lt (X + L + a2 - 1) ha2
    have h1 : hiRaw * a2 = a2 * ((X + L + a2 - 1) / a2) := by dsimp only [hiRaw]; ring
    omega
  have hXL_le_hiA : X + L ≤ hiA * a2 := le_trans hXL_le_hiRaw (Nat.mul_le_mul_right a2 hhiRaw_le_hiA)
  have hhiRaw_a2_le : hiRaw * a2 ≤ X + L + a2 - 1 := Nat.div_mul_le_self (X + L + a2 - 1) a2
  have hhiA_a2_le : hiA * a2 ≤ X + L + (U + 1) * a2 := by
    have h1 : hiA * a2 ≤ (hiRaw + U) * a2 := Nat.mul_le_mul_right a2 (le_of_lt hhiA_lt_hiRawU)
    have h2 : (hiRaw + U) * a2 = hiRaw * a2 + U * a2 := by ring
    have h3 : (U + 1) * a2 = U * a2 + a2 := by ring
    omega
  have hL_le_La : L ≤ (hiA - Xa) * a2 := by
    have hsub : (hiA - Xa) * a2 = hiA * a2 - Xa * a2 := Nat.sub_mul hiA Xa a2
    omega
  have hLa_le : (hiA - Xa) * a2 ≤ L + (2 * U + 2) * a2 := by
    have hsub : (hiA - Xa) * a2 = hiA * a2 - Xa * a2 := Nat.sub_mul hiA Xa a2
    have h1 : hiA * a2 ≤ (Xa + U) * a2 + L + (U + 1) * a2 := by omega
    have h2 : (Xa + U) * a2 + (U + 1) * a2 = Xa * a2 + (2 * U + 1) * a2 := by ring
    have h3 : (2 * U + 1) * a2 ≤ (2 * U + 2) * a2 := Nat.mul_le_mul_right a2 (by omega)
    omega
  have hratio : Xa * L ≤ X * (hiA - Xa) := by
    have h1 : Xa * L * a2 ≤ X * (hiA - Xa) * a2 := by
      calc Xa * L * a2 = (Xa * a2) * L := by ring
        _ ≤ X * ((hiA - Xa) * a2) := Nat.mul_le_mul hXa_a2_le hL_le_La
        _ = X * (hiA - Xa) * a2 := by ring
    exact Nat.le_of_mul_le_mul_right h1 ha2
  have hXa_le_ceilX : Xa ≤ (X + a2 - 1) / a2 :=
    le_trans hXa_le_lo (Nat.div_le_div_right (by omega))
  rw [hXa_hiA]
  exact ⟨hU_dvd_Xa, hU_dvd_La, hLa_ge_U, hXa_a2_le, hX_lt_XaU, hXL_le_hiA, hhiA_a2_le,
    hL_le_La, hLa_le, hratio, hXa_le_ceilX, hhiRaw_le_hiA⟩

/-- Recursive interval invariant `RecInv p s d X L M` along any root-to-leaf path from segment
`[s * p.L0, (s + 1) * p.L0)` (`2 ≤ s < p.K`) at depth `d` and odd multiplier product `M`. -/
structure RecInv (p : SieveParams) (s d X L M : ℕ) : Prop where
  hs_lo : 2 ≤ s
  hs_hi : s < p.K
  hM_odd : Odd M
  hM_ge : 3 ^ d ≤ M
  hM_sq_lt : M * M < p.K
  hd_le : d ≤ p.K
  hU_X : thm1AlignUnit p ∣ X
  hU_L : thm1AlignUnit p ∣ L
  hL_ge_U : thm1AlignUnit p ≤ L
  hL_lo : p.L0 ≤ L * (M * M)
  hL_hi_lin : (2 * p.K) * (L * (M * M)) ≤ (2 * p.K + d) * p.L0
  hX_lt_KL : X < p.K * L
  hXL_hi_lin : (2 * p.K) * ((X + L) * (M * M)) ≤ (2 * p.K + d) * (p.K * p.L0)
  hXL_le_n' : X + L ≤ thm1NPrime p
  hNonStradLo : ∀ m : ℕ, 2 * m * (M * M) ≤ s → 2 * m * p.L0 ≤ X
  hNonStradHi : ∀ m : ℕ, s + 1 ≤ 2 * m * (M * M) → X + L ≤ 2 * m * p.L0

lemma RecInv.hM_pos {p s d X L M} (h : RecInv p s d X L M) : 1 ≤ M := by
  have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  exact le_trans h1 h.hM_ge

/-- From `RecInv`, `L * M² ≤ 2 * L₀` (so `L ≤ 2 * L₀ / M² ≤ 2 * L₀ / 9^d`). -/
lemma RecInv.hL_le_two_L0 {p s d X L M} (h : RecInv p s d X L M) (hK : 1 ≤ p.K) :
    L * (M * M) ≤ 2 * p.L0 := by
  have h1 : (2 * p.K + d) * p.L0 ≤ (4 * p.K) * p.L0 :=
    Nat.mul_le_mul_right p.L0 (by have := h.hd_le; omega)
  have h2 : (2 * p.K) * (L * (M * M)) ≤ (2 * p.K) * (2 * p.L0) := by
    have hr : (4 * p.K) * p.L0 = (2 * p.K) * (2 * p.L0) := by ring
    linarith [h.hL_hi_lin, h1, hr]
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- From `RecInv`, `(X + L) * M² ≤ 2 * K₀ * L₀` (so `X + L ≤ 2 * n' / M²`). -/
lemma RecInv.hXL_le_two_n' {p s d X L M} (h : RecInv p s d X L M) (hK : 1 ≤ p.K) :
    (X + L) * (M * M) ≤ 2 * thm1NPrime p := by
  have h1 : (2 * p.K + d) * (p.K * p.L0) ≤ (4 * p.K) * (p.K * p.L0) :=
    Nat.mul_le_mul_right (p.K * p.L0) (by have := h.hd_le; omega)
  have h2 : (2 * p.K) * ((X + L) * (M * M)) ≤ (2 * p.K) * (2 * (p.K * p.L0)) := by
    have hr : (4 * p.K) * (p.K * p.L0) = (2 * p.K) * (2 * (p.K * p.L0)) := by ring
    linarith [h.hXL_hi_lin, h1, hr]
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

lemma RecInv.hL_le_two_L0_div_9pow {p s d X L M} (h : RecInv p s d X L M) (hK : 1 ≤ p.K) :
    L * 9 ^ d ≤ 2 * p.L0 := by
  have h9 : 9 ^ d ≤ M * M := by
    calc 9 ^ d = (3 * 3) ^ d := by norm_num
      _ = 3 ^ d * 3 ^ d := Nat.mul_pow 3 3 d
      _ ≤ M * M := Nat.mul_le_mul h.hM_ge h.hM_ge
  exact le_trans (Nat.mul_le_mul_left L h9) (h.hL_le_two_L0 hK)

lemma RecInv.hL_ge_L0_div_K {p s d X L M} (h : RecInv p s d X L M) :
    p.L0 ≤ L * p.K :=
  le_trans h.hL_lo (Nat.mul_le_mul_left L (le_of_lt h.hM_sq_lt))

/-- Every root segment `[s * p.L0, (s + 1) * p.L0)` (`2 ≤ s < p.K`) satisfies `RecInv p s 0`. -/
lemma thm1RecInv_root {p : SieveParams} {s : ℕ}
    (hK4 : 4 ≤ p.K) (hU_dvd : thm1AlignUnit p ∣ p.L0) (hL0_pos : 1 ≤ p.L0)
    (hs_lo : 2 ≤ s) (hs_hi : s < p.K) :
    RecInv p s 0 (s * p.L0) p.L0 1 where
  hs_lo := hs_lo
  hs_hi := hs_hi
  hM_odd := ⟨0, rfl⟩
  hM_ge := le_rfl
  hM_sq_lt := by omega
  hd_le := Nat.zero_le _
  hU_X := dvd_mul_of_dvd_right hU_dvd s
  hU_L := hU_dvd
  hL_ge_U := Nat.le_of_dvd hL0_pos hU_dvd
  hL_lo := by simp
  hL_hi_lin := by simp
  hX_lt_KL := Nat.mul_lt_mul_of_pos_right hs_hi hL0_pos
  hXL_hi_lin := by
    have h1 : s * p.L0 + p.L0 = (s + 1) * p.L0 := by ring
    rw [h1]; simp only [mul_one, add_zero]
    exact Nat.mul_le_mul_left (2 * p.K) (Nat.mul_le_mul_right p.L0 hs_hi)
  hXL_le_n' := by
    unfold thm1NPrime
    have h1 : s * p.L0 + p.L0 = (s + 1) * p.L0 := by ring
    rw [h1]; exact Nat.mul_le_mul_right p.L0 hs_hi
  hNonStradLo := fun m hm => by
    simp only [mul_one] at hm
    have h1 : 2 * m * p.L0 ≤ s * p.L0 := Nat.mul_le_mul_right p.L0 hm
    exact h1
  hNonStradHi := fun m hm => by
    simp only [mul_one] at hm
    have h1 : s * p.L0 + p.L0 = (s + 1) * p.L0 := by ring
    rw [h1]; exact Nat.mul_le_mul_right p.L0 hm

/-- **Child Invariant & Non-Straddling Preservation (`RecInv` step):**
For any `RecInv p s d X L M` and any odd `a ∈ [3, thm1AM p.K M)`, the aligned child interval
`(X_a, L_a) = thm1ChildInterval (thm1AlignUnit p) X L a` satisfies `RecInv p s (d + 1) X_a L_a (M * a)`
AND never straddles `2 * p.L0` (`X_a + L_a ≤ 2 * p.L0 ∨ 2 * p.L0 ≤ X_a`)! -/
theorem thm1RecInv_child {p : SieveParams} {s d X L M a : ℕ}
    (h : RecInv p s d X L M)
    (hK4 : 4 ≤ p.K) (hU_pos : 1 ≤ thm1AlignUnit p) (hU_dvd : thm1AlignUnit p ∣ p.L0)
    (hRound : (2 * thm1AlignUnit p + 2) * (2 * p.K * p.K) ≤ p.L0)
    (ha_odd : Odd a) (ha3 : 3 ≤ a) (ha_lt : a < thm1AM p.K M) :
    let ch := thm1ChildInterval (thm1AlignUnit p) X L a
    RecInv p s (d + 1) ch.1 ch.2 (M * a) ∧
    (ch.1 + ch.2 ≤ 2 * p.L0 ∨ 2 * p.L0 ≤ ch.1) := by
  set U := thm1AlignUnit p
  set ch := thm1ChildInterval U X L a
  have hM_pos : 1 ≤ M := h.hM_pos
  have hL_pos : 1 ≤ L := le_trans hU_pos h.hL_ge_U
  have hcs := thm1ChildInterval_spec (X := X) hU_pos hL_pos (by omega : 1 ≤ a)
  dsimp only at hcs
  rcases hcs with ⟨hUXa, hULa, hLaU, hXa_a2, _, hXL_hiA, hhiA_le, hL_La, hLa_le, hratio, _, _⟩
  have hMa_sq_lt : (M * a) * (M * a) < p.K := by
    have h1 := thm1AM_branch_lt (by omega : 1 ≤ p.K) hM_pos ha3 ha_lt
    simpa [sq] using h1
  have h3d1_le : 3 ^ (d + 1) ≤ M * a := by
    rw [pow_succ]; exact Nat.mul_le_mul h.hM_ge ha3
  have hd1_le : d + 1 ≤ p.K := by
    have hlt_pow : d + 1 < 3 ^ (d + 1) := by
      have h2 := Nat.lt_two_pow_self (n := d + 1)
      have h23 : 2 ^ (d + 1) ≤ 3 ^ (d + 1) := Nat.pow_le_pow_left (by decide) _
      omega
    have hMa_le_K : M * a < p.K := by
      have h1 : M * a ≤ (M * a) * (M * a) := Nat.le_mul_self (M * a)
      omega
    omega
  have hMa_odd : Odd (M * a) := h.hM_odd.mul ha_odd
  -- Lower bound `p.L0 ≤ ch.2 * (M * a)²`
  have hLa_lo : p.L0 ≤ ch.2 * ((M * a) * (M * a)) := by
    calc p.L0 ≤ L * (M * M) := h.hL_lo
      _ ≤ (ch.2 * (a * a)) * (M * M) := Nat.mul_le_mul_right (M * M) hL_La
      _ = ch.2 * ((M * a) * (M * a)) := by ring
  -- Linear upper bound `(2 * K) * (ch.2 * (M * a)²) ≤ (2 * K + d + 1) * L₀`
  have hLa_hi_lin : (2 * p.K) * (ch.2 * ((M * a) * (M * a))) ≤ (2 * p.K + (d + 1)) * p.L0 := by
    have h1 : ch.2 * ((M * a) * (M * a)) = (ch.2 * (a * a)) * (M * M) := by ring
    rw [h1]
    have h2 : (ch.2 * (a * a)) * (M * M) ≤ L * (M * M) + (2 * U + 2) * ((M * a) * (M * a)) := by
      have hm := Nat.mul_le_mul_right (M * M) hLa_le
      have hr : (L + (2 * U + 2) * (a * a)) * (M * M) =
          L * (M * M) + (2 * U + 2) * ((M * a) * (M * a)) := by ring
      exact le_trans hm (le_of_eq hr)
    have h3 : (2 * p.K) * ((2 * U + 2) * ((M * a) * (M * a))) ≤ p.L0 := by
      have hMa_K : (M * a) * (M * a) ≤ p.K := le_of_lt hMa_sq_lt
      calc (2 * p.K) * ((2 * U + 2) * ((M * a) * (M * a)))
          ≤ (2 * p.K) * ((2 * U + 2) * p.K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hMa_K)
        _ = (2 * U + 2) * (2 * p.K * p.K) := by ring
        _ ≤ p.L0 := hRound
    have hmul := Nat.mul_le_mul_left (2 * p.K) h2
    rw [Nat.mul_add] at hmul
    have hr2 : (2 * p.K + (d + 1)) * p.L0 = (2 * p.K + d) * p.L0 + p.L0 := by ring
    linarith [hmul, h.hL_hi_lin, h3, hr2]
  -- Ratio bound `ch.1 < p.K * ch.2`
  have hXa_lt_KLa : ch.1 < p.K * ch.2 := by
    have hch2_pos : 0 < ch.2 := Nat.lt_of_lt_of_le hU_pos hLaU
    have h1 : ch.1 * L < (p.K * ch.2) * L := by
      calc ch.1 * L ≤ X * ch.2 := hratio
        _ < (p.K * L) * ch.2 := Nat.mul_lt_mul_of_pos_right h.hX_lt_KL hch2_pos
        _ = (p.K * ch.2) * L := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  -- Linear upper bound on `(ch.1 + ch.2) * (M * a)²`
  have hXL_hi_lin : (2 * p.K) * ((ch.1 + ch.2) * ((M * a) * (M * a))) ≤
      (2 * p.K + (d + 1)) * (p.K * p.L0) := by
    have h1 : (ch.1 + ch.2) * ((M * a) * (M * a)) = ((ch.1 + ch.2) * (a * a)) * (M * M) := by ring
    rw [h1]
    have h2 : ((ch.1 + ch.2) * (a * a)) * (M * M) ≤
        (X + L) * (M * M) + (U + 1) * ((M * a) * (M * a)) := by
      have hm := Nat.mul_le_mul_right (M * M) hhiA_le
      have hr : (X + L + (U + 1) * (a * a)) * (M * M) =
          (X + L) * (M * M) + (U + 1) * ((M * a) * (M * a)) := by ring
      exact le_trans hm (le_of_eq hr)
    have h3 : (2 * p.K) * ((U + 1) * ((M * a) * (M * a))) ≤ p.K * p.L0 := by
      have hMa_K : (M * a) * (M * a) ≤ p.K := le_of_lt hMa_sq_lt
      have hU_le : U + 1 ≤ 2 * U + 2 := by omega
      calc (2 * p.K) * ((U + 1) * ((M * a) * (M * a)))
          ≤ (2 * p.K) * ((2 * U + 2) * p.K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hU_le hMa_K)
        _ = (2 * U + 2) * (2 * p.K * p.K) := by ring
        _ ≤ p.L0 := hRound
        _ ≤ p.K * p.L0 := Nat.le_mul_of_pos_left p.L0 (by omega)
    have hmul := Nat.mul_le_mul_left (2 * p.K) h2
    rw [Nat.mul_add] at hmul
    have hr2 : (2 * p.K + (d + 1)) * (p.K * p.L0) = (2 * p.K + d) * (p.K * p.L0) + p.K * p.L0 := by ring
    linarith [hmul, h.hXL_hi_lin, h3, hr2]
  -- `ch.1 + ch.2 ≤ n'` (since `M * a ≥ 3`, `(M * a)² ≥ 9`, and `(2K + d + 1) / (2K * 9) ≤ 4 / 18 < 1`)
  have hXL_le_n' : ch.1 + ch.2 ≤ thm1NPrime p := by
    have hMa9 : 9 ≤ (M * a) * (M * a) := by
      have : 3 ≤ M * a := le_trans (by omega : 3 ≤ a) (Nat.le_mul_of_pos_left a hM_pos)
      nlinarith
    have h1 : (2 * p.K) * ((ch.1 + ch.2) * 9) ≤ (4 * p.K) * (p.K * p.L0) := by
      have ha : (ch.1 + ch.2) * 9 ≤ (ch.1 + ch.2) * ((M * a) * (M * a)) :=
        Nat.mul_le_mul_left _ hMa9
      have hb : (2 * p.K + (d + 1)) * (p.K * p.L0) ≤ (4 * p.K) * (p.K * p.L0) :=
        Nat.mul_le_mul_right _ (by omega)
      exact le_trans (Nat.mul_le_mul_left (2 * p.K) ha) (le_trans hXL_hi_lin hb)
    have h2 : (2 * p.K) * (ch.1 + ch.2) ≤ (2 * p.K) * (p.K * p.L0) := by
      have hle : (4 * p.K) * (p.K * p.L0) ≤ (18 * p.K) * (p.K * p.L0) :=
        Nat.mul_le_mul_right _ (by omega)
      have hr1 : (2 * p.K) * ((ch.1 + ch.2) * 9) = 9 * ((2 * p.K) * (ch.1 + ch.2)) := by ring
      have hr2 : (18 * p.K) * (p.K * p.L0) = 9 * ((2 * p.K) * (p.K * p.L0)) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  -- Non-straddling induction for all `m : ℕ`
  have hNSLo : ∀ m : ℕ, 2 * m * ((M * a) * (M * a)) ≤ s → 2 * m * p.L0 ≤ ch.1 := by
    intro m hm
    have hm' : 2 * (m * (a * a)) * (M * M) ≤ s := by
      have hr : 2 * (m * (a * a)) * (M * M) = 2 * m * ((M * a) * (M * a)) := by ring
      omega
    have hXge : 2 * (m * (a * a)) * p.L0 ≤ X := h.hNonStradLo (m * (a * a)) hm'
    have ha2_pos : 0 < a * a := Nat.mul_pos (by omega) (by omega)
    have hdiv : 2 * m * p.L0 ≤ X / (a * a) := by
      rw [Nat.le_div_iff_mul_le ha2_pos]
      have hr : 2 * m * p.L0 * (a * a) = 2 * (m * (a * a)) * p.L0 := by ring
      omega
    have hU_dvd_2m : U ∣ 2 * m * p.L0 := dvd_mul_of_dvd_right hU_dvd (2 * m)
    rcases hU_dvd_2m with ⟨q, hq⟩
    have hne : ¬ (U = 0 ∨ a * a = 0) := by omega
    dsimp only [ch, thm1ChildInterval]
    simp only [hne, ↓reduceIte]
    have hq_le : q ≤ (X / (a * a)) / U := by
      rw [Nat.le_div_iff_mul_le hU_pos]
      rw [mul_comm, ← hq]; exact hdiv
    rw [hq, mul_comm U q]
    exact Nat.mul_le_mul_right U hq_le
  have hNSHi : ∀ m : ℕ, s + 1 ≤ 2 * m * ((M * a) * (M * a)) → ch.1 + ch.2 ≤ 2 * m * p.L0 := by
    intro m hm
    have hm' : s + 1 ≤ 2 * (m * (a * a)) * (M * M) := by
      have hr : 2 * (m * (a * a)) * (M * M) = 2 * m * ((M * a) * (M * a)) := by ring
      omega
    have hXLle : X + L ≤ 2 * (m * (a * a)) * p.L0 := h.hNonStradHi (m * (a * a)) hm'
    have ha2_pos : 0 < a * a := Nat.mul_pos (by omega) (by omega)
    have hhi_le : (X + L + a * a - 1) / (a * a) ≤ 2 * m * p.L0 := by
      rw [Nat.div_le_iff_le_mul_add_pred ha2_pos]
      have hr : a * a * (2 * m * p.L0) = 2 * (m * (a * a)) * p.L0 := by ring
      rw [hr]; omega
    have hU_dvd_2m : U ∣ 2 * m * p.L0 := dvd_mul_of_dvd_right hU_dvd (2 * m)
    rcases hU_dvd_2m with ⟨q, hq⟩
    have hne : ¬ (U = 0 ∨ a * a = 0) := by omega
    have hXa_lt_hiA : ch.1 + ch.2 = (((X + L + a * a - 1) / (a * a) + U - 1) / U) * U := by
      dsimp only [ch, thm1ChildInterval]
      simp only [hne, ↓reduceIte]
      have hlo_lt_hi : X / (a * a) < (X + L + a * a - 1) / (a * a) := by
        have h1 : X + a * a ≤ X + L + a * a - 1 := by omega
        have h2 := Nat.div_le_div_right (c := a * a) h1
        rw [Nat.add_div_right X ha2_pos] at h2; omega
      have h1 : (X / (a * a) / U) * U ≤ X / (a * a) := Nat.div_mul_le_self _ _
      have h2 : (X + L + a * a - 1) / (a * a) ≤ (((X + L + a * a - 1) / (a * a) + U - 1) / U) * U := by
        have hmod := Nat.div_add_mod ((X + L + a * a - 1) / (a * a) + U - 1) U
        have hlt := Nat.mod_lt ((X + L + a * a - 1) / (a * a) + U - 1) hU_pos
        rw [mul_comm] at hmod; omega
      omega
    rw [hXa_lt_hiA, hq, mul_comm U q]
    refine Nat.mul_le_mul_right U ?_
    rw [Nat.div_le_iff_le_mul_add_pred hU_pos, ← hq]
    omega
  have hinv : RecInv p s (d + 1) ch.1 ch.2 (M * a) :=
    ⟨h.hs_lo, h.hs_hi, hMa_odd, h3d1_le, hMa_sq_lt, hd1_le,
      hUXa, hULa, hLaU, hLa_lo, hLa_hi_lin, hXa_lt_KLa, hXL_hi_lin, hXL_le_n', hNSLo, hNSHi⟩
  refine ⟨hinv, ?_⟩
  by_cases hle : 2 * 1 * ((M * a) * (M * a)) ≤ s
  · right; simpa using hNSLo 1 hle
  · left; simpa using hNSHi 1 (by omega)

/-! ## Section 3: Recursion-Tree Tuple Set `U_{K₀}` & `18/13` / `2 K₀` Bounds -/

/-- Set of odd integers `a ≥ 3` with `a² < B`. -/
def oddStepsLt (B : ℕ) : Finset ℕ :=
  (Finset.range B).filter (fun a => Odd a ∧ 3 ≤ a ∧ a * a < B)

lemma mem_oddStepsLt {B a : ℕ} :
    a ∈ oddStepsLt B ↔ Odd a ∧ 3 ≤ a ∧ a * a < B := by
  simp only [oddStepsLt, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨ho, h3, hsq⟩
    have ha_lt : a < B := lt_of_le_of_lt (Nat.le_mul_self a) hsq
    exact ⟨ha_lt, ho, h3, hsq⟩

/-- Sum of `1 / a²` over `a ∈ oddStepsLt B` is `≤ 5 / 18` (from `PrimeMTM.odd_recip_sq_sum_le`). -/
lemma sum_inv_sq_oddStepsLt_le (B : ℕ) :
    ∑ a ∈ oddStepsLt B, (1 : ℝ) / (a : ℝ) ^ 2 ≤ 5 / 18 := by
  have hsub : oddStepsLt B ⊆ (Finset.Icc 1 B).image (fun k => 2 * k + 1) := by
    intro a ha
    rcases mem_oddStepsLt.mp ha with ⟨⟨k, rfl⟩, h3, hsq⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
    have : 2 * k + 1 < B := lt_of_le_of_lt (Nat.le_mul_self _) hsq
    omega
  have hle1 : ∑ a ∈ oddStepsLt B, (1 : ℝ) / (a : ℝ) ^ 2 ≤
      ∑ a ∈ (Finset.Icc 1 B).image (fun k : ℕ => 2 * k + 1), (1 : ℝ) / (a : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hinj : Set.InjOn (fun k : ℕ => 2 * k + 1) (Finset.Icc 1 B : Set ℕ) := by
    intro x _ y _ h; dsimp only at h; omega
  rw [Finset.sum_image hinj] at hle1
  have hcast : ∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / ((Nat.cast (2 * k + 1) : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
  rw [hcast] at hle1
  exact le_trans hle1 (PrimeMTM.odd_recip_sq_sum_le B)

/-- Length-`d` tuples of odd integers `aᵢ ≥ 3` with `(t.prod)² < K₀`. -/
def recTuplesDepth (K0 : ℕ) : ℕ → Finset (List ℕ)
  | 0 => if 1 < K0 then {[]} else ∅
  | d + 1 =>
      ((recTuplesDepth K0 d).biUnion fun t =>
        (oddStepsLt K0).image fun a => a :: t).filter (fun t => t.prod * t.prod < K0)

lemma mem_recTuplesDepth {K0 : ℕ} :
    ∀ {d : ℕ} {t : List ℕ},
      t ∈ recTuplesDepth K0 d ↔
        t.length = d ∧ (∀ a ∈ t, Odd a ∧ 3 ≤ a) ∧ t.prod * t.prod < K0 := by
  intro d
  induction d with
  | zero =>
    intro t
    dsimp only [recTuplesDepth]
    split_ifs with hK
    · simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, by simpa using hK⟩
      · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hlen, _, hsq⟩
      rw [List.eq_nil_of_length_eq_zero hlen] at hsq; simp at hsq; omega
  | succ d ih =>
    intro t
    simp only [recTuplesDepth, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨rest, hrest, a, ha, rfl⟩, hsq⟩
      rcases ih.mp hrest with ⟨hlen, hall, _⟩
      rcases mem_oddStepsLt.mp ha with ⟨ha_odd, ha3, _⟩
      refine ⟨by simp [hlen], fun x hx => ?_, hsq⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨ha_odd, ha3⟩
      · exact hall x hx'
    · rintro ⟨hlen, hall, hsq⟩
      cases t with
      | nil => simp at hlen
      | cons a rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have ha_spec := hall a List.mem_cons_self
        have hrest_spec : ∀ x ∈ rest, Odd x ∧ 3 ≤ x := fun x hx => hall x (List.mem_cons_of_mem a hx)
        have hrest_pos : 1 ≤ rest.prod := by
          have haux : ∀ ls : List ℕ, (∀ x ∈ ls, 3 ≤ x) → 1 ≤ ls.prod := by
            intro ls; induction ls with
            | nil => intro _; exact le_rfl
            | cons y ys ihy =>
              intro hy; rw [List.prod_cons]
              exact Nat.mul_pos (by have := hy y List.mem_cons_self; omega)
                (ihy fun z hz => hy z (List.mem_cons_of_mem y hz))
          exact haux rest (fun x hx => (hrest_spec x hx).2)
        have ha_sq : a * a < K0 := by
          rw [List.prod_cons] at hsq
          have h1 : a * a ≤ (a * rest.prod) * (a * rest.prod) := by
            have : a ≤ a * rest.prod := Nat.le_mul_of_pos_right a hrest_pos
            exact Nat.mul_le_mul this this
          omega
        have hrest_sq : rest.prod * rest.prod < K0 := by
          rw [List.prod_cons] at hsq
          have h1 : rest.prod ≤ a * rest.prod := Nat.le_mul_of_pos_left _ (by omega)
          have h2 : rest.prod * rest.prod ≤ (a * rest.prod) * (a * rest.prod) := Nat.mul_le_mul h1 h1
          omega
        exact ⟨⟨rest, ih.mpr ⟨hlen, hrest_spec, hrest_sq⟩, a, mem_oddStepsLt.mpr ⟨ha_spec.1, ha_spec.2, ha_sq⟩, rfl⟩, hsq⟩

/-- Sum of `1 / (t.prod)²` over depth-`d` tuples is `≤ (5 / 18)^d`. -/
lemma sum_inv_sq_recTuplesDepth_le (K0 d : ℕ) :
    ∑ t ∈ recTuplesDepth K0 d, (1 : ℝ) / (t.prod : ℝ) ^ 2 ≤ (5 / 18 : ℝ) ^ d := by
  induction d with
  | zero =>
    dsimp only [recTuplesDepth]; split_ifs <;> norm_num
  | succ d ih =>
    have hsub : recTuplesDepth K0 (d + 1) ⊆
        (recTuplesDepth K0 d).biUnion (fun t => (oddStepsLt K0).image fun a => a :: t) :=
      Finset.filter_subset _ _
    have hle1 : ∑ t ∈ recTuplesDepth K0 (d + 1), (1 : ℝ) / (t.prod : ℝ) ^ 2 ≤
        ∑ t ∈ (recTuplesDepth K0 d).biUnion (fun t => (oddStepsLt K0).image fun a => a :: t),
          (1 : ℝ) / (t.prod : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hdisj : Set.PairwiseDisjoint (recTuplesDepth K0 d : Set (List ℕ))
        (fun t => (oddStepsLt K0).image fun a => a :: t) := by
      intro t1 _ t2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a2, _, heq⟩
      exact hne (List.cons.inj heq).2.symm
    rw [Finset.sum_biUnion hdisj] at hle1
    have hinner : ∀ t ∈ recTuplesDepth K0 d,
        ∑ x ∈ (oddStepsLt K0).image (fun a => a :: t), (1 : ℝ) / (x.prod : ℝ) ^ 2 =
          ((1 : ℝ) / (t.prod : ℝ) ^ 2) * ∑ a ∈ oddStepsLt K0, (1 : ℝ) / (a : ℝ) ^ 2 := by
      intro t _
      have hinj : Set.InjOn (fun a : ℕ => a :: t) (oddStepsLt K0 : Set ℕ) := by
        intro a1 _ a2 _ h; exact (List.cons.inj h).1
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [List.prod_cons, Nat.cast_mul]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul] at hle1
    have hprod_le : (∑ t ∈ recTuplesDepth K0 d, (1 : ℝ) / (t.prod : ℝ) ^ 2) *
        (∑ a ∈ oddStepsLt K0, (1 : ℝ) / (a : ℝ) ^ 2) ≤ (5 / 18 : ℝ) ^ d * (5 / 18 : ℝ) :=
      mul_le_mul ih (sum_inv_sq_oddStepsLt_le K0) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    rw [pow_succ]
    exact le_trans hle1 hprod_le

/-- Complete recursion-tree tuple set `U_{K₀}` (all tuples of odd `aᵢ ≥ 3` with `(t.prod)² < K₀`). -/
def recTuples (K0 : ℕ) : Finset (List ℕ) :=
  (Finset.range (K0 + 1)).biUnion (recTuplesDepth K0)

lemma mem_recTuples {K0 : ℕ} {t : List ℕ} :
    t ∈ recTuples K0 ↔ (∀ a ∈ t, Odd a ∧ 3 ≤ a) ∧ t.prod * t.prod < K0 := by
  simp only [recTuples, Finset.mem_biUnion, Finset.mem_range, mem_recTuplesDepth]
  constructor
  · rintro ⟨d, _, _, hall, hsq⟩; exact ⟨hall, hsq⟩
  · rintro ⟨hall, hsq⟩
    have hpow : 3 ^ t.length ≤ t.prod := by
      have haux : ∀ ls : List ℕ, (∀ x ∈ ls, 3 ≤ x) → 3 ^ ls.length ≤ ls.prod := by
        intro ls; induction ls with
        | nil => intro _; exact le_rfl
        | cons x xs ih =>
          intro hx; simp only [List.length_cons, List.prod_cons, pow_succ]
          have h1 := hx x List.mem_cons_self
          have h2 := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
          rw [mul_comm (3 ^ xs.length) 3]
          exact Nat.mul_le_mul h1 h2
      exact haux t (fun x hx => (hall x hx).2)
    have hlen_lt : t.length < K0 + 1 := by
      have h1 : t.length < 3 ^ t.length :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
      have h2 : t.prod ≤ t.prod * t.prod := Nat.le_mul_self _
      omega
    exact ⟨t.length, hlen_lt, rfl, hall, hsq⟩

/-- **Paper Eq. (6.12) (`recTuples` Inverse-Square Sum & Cardinality Bound):**
`∑ t ∈ recTuples K0, 1 / (t.prod)² ≤ 18 / 13` and `(recTuples K0).card < 2 * K0` (for `K₀ ≥ 1`). -/
theorem recTuples_sum_and_card {K0 : ℕ} (hK : 1 ≤ K0) :
    (∑ t ∈ recTuples K0, (1 : ℝ) / (t.prod : ℝ) ^ 2 ≤ 18 / 13) ∧
    (recTuples K0).card < 2 * K0 := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (K0 + 1) : Set ℕ) (recTuplesDepth K0) := by
    intro d1 _ d2 _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact hne ((mem_recTuplesDepth.mp ht1).1.symm.trans (mem_recTuplesDepth.mp ht2).1)
  have hsum_le : ∑ t ∈ recTuples K0, (1 : ℝ) / (t.prod : ℝ) ^ 2 ≤ 18 / 13 := by
    unfold recTuples
    rw [Finset.sum_biUnion hdisj]
    calc ∑ d ∈ Finset.range (K0 + 1), ∑ t ∈ recTuplesDepth K0 d, (1 : ℝ) / (t.prod : ℝ) ^ 2
        ≤ ∑ d ∈ Finset.range (K0 + 1), (5 / 18 : ℝ) ^ d :=
          Finset.sum_le_sum fun d _ => sum_inv_sq_recTuplesDepth_le K0 d
      _ ≤ 18 / 13 := by
          rw [geom_sum_eq (by norm_num : (5 / 18 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (5 / 18 : ℝ) ^ (K0 + 1) := by positivity
          have hr : ((5 / 18 : ℝ) ^ (K0 + 1) - 1) / (5 / 18 - 1) =
              (18 / 13 : ℝ) * (1 - (5 / 18 : ℝ) ^ (K0 + 1)) := by ring
          linarith
  have hcard_R := (PrimeMTM.recursive_tuple_count_bound (K0 + 1) (recTuples K0)
    (M := fun t => (t.prod : ℝ)) (K := (K0 : ℝ)) (by exact_mod_cast hK)
    (fun t ht => by
      have hall := (mem_recTuples.mp ht).1
      have hpos : 1 ≤ t.prod := by
        have haux : ∀ ls : List ℕ, (∀ x ∈ ls, 3 ≤ x) → 1 ≤ ls.prod := by
          intro ls; induction ls with
          | nil => intro _; exact le_rfl
          | cons x xs ih =>
            intro hx; rw [List.prod_cons]
            exact Nat.mul_pos (by have := hx x List.mem_cons_self; omega)
              (ih fun y hy => hx y (List.mem_cons_of_mem x hy))
        exact haux t (fun x hx => (hall x hx).2)
      exact_mod_cast hpos)
    (fun t ht => by
      have hsq := (mem_recTuples.mp ht).2
      have : (t.prod : ℝ) ^ 2 = ((t.prod * t.prod : ℕ) : ℝ) := by push_cast; ring
      rw [this]; exact_mod_cast hsq)
    hsum_le).2
  refine ⟨hsum_le, ?_⟩
  exact_mod_cast hcard_R

/-! ## Section 4: Precondition Discharge for Any Recursive Interval `(X, L)` -/

/-- Helper bound (as in `GapEnumeration/DerivedParametersAndPreconditions.lean`): every `packWeightedCoeff`, `packUnweightedCoeff`,
and weighted sum of `xs` is `≤ xs.length * 2^(B₂ * R₄)`. -/
private lemma thm1_packCoeffs_le {B2 W3 : ℕ} (hB2 : 1 ≤ B2) (hW3 : 1 ≤ W3) (R4 : ℕ)
    (xs : List ℕ) (u k : ℕ) :
    packWeightedCoeff B2 W3 R4 xs u k ≤ xs.length * 2 ^ (B2 * R4) ∧
    packUnweightedCoeff B2 W3 xs u k ≤ xs.length * 2 ^ (B2 * R4) ∧
    (xs.map fun x => 2 ^ (R4 * ((x / W3) % B2))).sum ≤ xs.length * 2 ^ (B2 * R4) := by
  have hsum_le : ∀ (ls : List ℕ) (f : ℕ → ℕ) (B : ℕ), (∀ x ∈ ls, f x ≤ B) → (ls.map f).sum ≤ ls.length * B := by
    intro ls f B hf
    induction ls with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hf a List.mem_cons_self
      have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      omega
  have hterm : ∀ x ∈ xs, 2 ^ (R4 * ((x / W3) % B2)) ≤ 2 ^ (B2 * R4) := fun x _ => by
    apply Nat.pow_le_pow_right (by decide)
    have hlt : (x / W3) % B2 < B2 := Nat.mod_lt _ hB2
    have h1 : R4 * ((x / W3) % B2) ≤ R4 * B2 := Nat.mul_le_mul_left R4 (le_of_lt hlt)
    rw [mul_comm R4 B2] at h1; exact h1
  have h3 := hsum_le xs _ _ hterm
  have hcnt_sum : ∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u) ≤ xs.length := by
    clear hterm h3
    induction xs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib]
      have hbeq : ∑ j ∈ Finset.range B2, (if (a == (k * B2 + j) * W3 + u) then 1 else 0) ≤ 1 := by
        by_cases hex : ∃ j0 ∈ Finset.range B2, a = (k * B2 + j0) * W3 + u
        · rcases hex with ⟨j0, hj0, ha⟩
          rw [Finset.sum_eq_single j0]
          · simp [ha]
          · intro j _ hne
            have hne' : a ≠ (k * B2 + j) * W3 + u := by
              rw [ha]; intro heq
              have h1 : (k * B2 + j0) * W3 = (k * B2 + j) * W3 := by omega
              have h2 : k * B2 + j0 = k * B2 + j := Nat.eq_of_mul_eq_mul_right hW3 h1
              omega
            simp [hne']
          · intro hnot; exact absurd hj0 hnot
        · push Not at hex
          have h0 : ∑ j ∈ Finset.range B2, (if (a == (k * B2 + j) * W3 + u) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [hex j hj]
          omega
      omega
  have h1 : packWeightedCoeff B2 W3 R4 xs u k ≤ xs.length * 2 ^ (B2 * R4) := by
    unfold packWeightedCoeff
    calc ∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u) * (2 ^ R4) ^ j
        ≤ ∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u) * 2 ^ (B2 * R4) := by
          refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by rw [mul_comm B2 R4]; exact Nat.mul_le_mul_left R4 (le_of_lt (Finset.mem_range.mp hj)))
      _ = (∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u)) * 2 ^ (B2 * R4) := (Finset.sum_mul ..).symm
      _ ≤ xs.length * 2 ^ (B2 * R4) := Nat.mul_le_mul_right _ hcnt_sum
  have h2 : packUnweightedCoeff B2 W3 xs u k ≤ xs.length * 2 ^ (B2 * R4) := by
    unfold packUnweightedCoeff
    exact le_trans hcnt_sum (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
  exact ⟨h1, h2, h3⟩

/-- Monotonicity of `cpJ (thm1OuterConvParams p L)` and `cpJ (thm1NearConvParams p L)` in `L`. -/
lemma thm1Outer_cpJ_mono {p : SieveParams} {L L' : ℕ} (h : L ≤ L') :
    cpP (thm1OuterConvParams p L) ≤ cpP (thm1OuterConvParams p L') ∧
    cpS (thm1OuterConvParams p L) ≤ cpS (thm1OuterConvParams p L') ∧
    cpJ (thm1OuterConvParams p L) ≤ cpJ (thm1OuterConvParams p L') := by
  have hP : cpP (thm1OuterConvParams p L) ≤ cpP (thm1OuterConvParams p L') := by
    dsimp only [thm1OuterConvParams, cpP]; split_ifs
    · exact le_rfl
    · exact max_le_max_left 1 (Nat.div_le_div_right (by omega))
  have hS : cpS (thm1OuterConvParams p L) ≤ cpS (thm1OuterConvParams p L') := by
    dsimp only [thm1OuterConvParams, cpS]
    exact max_le_max_left 2 (natEnc_length_mono (Nat.mul_le_mul_left 2 hP))
  exact ⟨hP, hS, Nat.pow_le_pow_right (by decide) hS⟩

lemma thm1Near_cpJ_mono {p : SieveParams} {L L' : ℕ} (h : L ≤ L') :
    cpP (thm1NearConvParams p L) ≤ cpP (thm1NearConvParams p L') ∧
    cpS (thm1NearConvParams p L) ≤ cpS (thm1NearConvParams p L') ∧
    cpJ (thm1NearConvParams p L) ≤ cpJ (thm1NearConvParams p L') ∧
    thm1NearL2 p L ≤ thm1NearL2 p L' := by
  have hP : thm1NearP p L ≤ thm1NearP p L' := by
    dsimp only [thm1NearP]; split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul_left 2 (max_le_max_left 1 (Nat.div_le_div_right (by omega)))
  have hS : cpS (thm1NearConvParams p L) ≤ cpS (thm1NearConvParams p L') := by
    dsimp only [thm1NearConvParams, cpS]
    exact max_le_max_left 2 (natEnc_length_mono (by omega))
  have hL2 : thm1NearL2 p L ≤ thm1NearL2 p L' :=
    Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 hP)
  exact ⟨hP, hS, Nat.pow_le_pow_right (by decide) hS, hL2⟩

/-- Discharge `tmBatchPrimeCount` preconditions on `[0, n')` from `thm1FastGuard N p = true`. -/
theorem thm1FastGuard_implies_batch_preconds (N : ℕ) (p : SieveParams)
    (hg : thm1FastGuard N p = true) :
    let n' := thm1NPrime p
    1 ≤ n' ∧ 2 ≤ p.W2 ∧ p.W2 ≤ n' ∧
    2 * ((natEnc n').length + 1) + 4 ≤ thm1BatchT p ∧
    thm1BatchT p ≤ n' ∧
    2 * disagreementRadius n' ((natEnc n').length + 1) (thm1BatchT p) + 1 < p.W2 := by
  have h := (thm1FastGuard_eq_true_iff N p).mp hg
  dsimp only [thm1ConvBitN] at h
  rcases h with ⟨hN100, hNn', _, _, _, _, _, _, hW2, _, _, _, _, _, _, _, _, _, _, _, hW2n', hTlo, hTn', h2Δ, _⟩
  exact ⟨by omega, hW2, hW2n', hTlo, hTn', h2Δ⟩

private lemma thm1Outer_multiConvPrec (p : SieveParams) (L : ℕ) (pairs : List (List ℕ × List ℕ))
    (hW1 : 1 ≤ p.W1) (hQ : 1 ≤ p.Q) (hB2 : 1 ≤ p.B2) (hR4 : 1 ≤ p.R4)
    (_hL : 2 ≤ L) (hQW1 : p.Q * p.W1 = p.W3) (_hU_L : thm1AlignUnit p ∣ L)
    (hW3_le_n' : p.W3 ≤ thm1NPrime p) (_hn'_pos : 1 ≤ thm1NPrime p)
    (hJ_le : cpJ (thm1OuterConvParams p L) ≤ 4 * thm1NPrime p)
    (hK_le : pairs.length ≤ 4 * thm1NPrime p)
    (hpairs_len : ∀ pr ∈ pairs, pr.1.length ≤ 4 * thm1NPrime p + 2 ∧ pr.2.length ≤ 4 * thm1NPrime p + 2) :
    MultiConvPrec (thm1OuterConvParams p L) pairs ((4 * thm1NPrime p + 2) * 2 ^ (p.B2 * p.R4)) := by
  set n' := thm1NPrime p
  set cp := thm1OuterConvParams p L
  set bitN := thm1ConvBitN p
  set A := (4 * n' + 2) * 2 ^ (p.B2 * p.R4)
  have hbitN_lt : n' < 2 ^ bitN := by
    have := TapeSubroutines.lt_two_pow_natEnc_length n'
    have hle : 2 ^ (natEnc n').length ≤ 2 ^ bitN :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hP_ge1 : 1 ≤ cpP cp := by
    dsimp only [cp, thm1OuterConvParams, cpP]; split_ifs
    · exact le_rfl
    · exact le_max_left 1 _
  have h2PJ : 2 * cpP cp ≤ cpJ cp := by
    dsimp only [cp, thm1OuterConvParams, cpP, cpJ, cpS]
    set P := if p.B2 * p.W3 = 0 then 1 else max 1 ((2 * L) / (p.B2 * p.W3))
    have h1 : 2 * P < 2 ^ (natEnc (2 * P)).length := TapeSubroutines.lt_two_pow_natEnc_length (2 * P)
    have h2 : 2 ^ (natEnc (2 * P)).length ≤ 2 ^ max 2 (natEnc (2 * P)).length :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega
  have hW1_le_n' : p.W1 ≤ n' := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_left p.W1 hQ) hW3_le_n'
  have hQ_le_n' : p.Q ≤ n' := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_right p.Q hW1) hW3_le_n'
  have hW3_1 : cpW3 cp + 1 ≤ 2 ^ (bitN + 1) := by
    have hcpW3 : cpW3 cp = p.W3 := hQW1
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hW1_1 : cpW1 cp + 1 ≤ 2 ^ (bitN + 1) := by
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    dsimp only [cp, thm1OuterConvParams, cpW1]; omega
  have hK_1 : pairs.length + 1 ≤ 2 ^ (bitN + 3) := by
    have : 2 ^ (bitN + 3) = 8 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hJ_pow : cpJ cp ≤ 2 ^ (bitN + 2) := by
    have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hQ_pow : cpQ cp ≤ 2 ^ (bitN + 2) := by
    have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
    dsimp only [cp, thm1OuterConvParams, cpQ]; omega
  have hA1_le : A + 1 ≤ 2 ^ (bitN + 3 + p.B2 * p.R4) := by
    dsimp only [A]
    have h1 : 4 * n' + 3 ≤ 2 ^ (bitN + 3) := by
      have : 2 ^ (bitN + 3) = 8 * 2 ^ bitN := by rw [pow_add]; ring
      omega
    have h2 : (4 * n' + 2) * 2 ^ (p.B2 * p.R4) + 1 ≤ (4 * n' + 3) * 2 ^ (p.B2 * p.R4) := by
      have : 1 ≤ 2 ^ (p.B2 * p.R4) := Nat.one_le_two_pow; nlinarith
    calc A + 1 ≤ (4 * n' + 3) * 2 ^ (p.B2 * p.R4) := h2
      _ ≤ 2 ^ (bitN + 3) * 2 ^ (p.B2 * p.R4) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (bitN + 3 + p.B2 * p.R4) := (pow_add 2 _ _).symm
  have hB_eq : cpB cp = 12 * bitN + 2 * p.B2 * p.R4 + 80 := rfl
  have hB3_eq : cpB3 cp = 2 * cpB cp + 20 * bitN + 4 * p.B2 * p.R4 + 100 := rfl
  have hbr2 : 2 * p.B2 * p.R4 = 2 * (p.B2 * p.R4) := by ring
  have hbr4 : 4 * p.B2 * p.R4 = 4 * (p.B2 * p.R4) := by ring
  have hcpW3_pos : 1 ≤ cpW3 cp := Nat.mul_pos hQ hW1
  have hPrecB : 2 ^ 25 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpW1 cp + 1) *
      (cpJ cp) ^ 4 * (A + 1) ^ 2 ≤ 2 ^ cpB cp := by
    calc 2 ^ 25 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpW1 cp + 1) * (cpJ cp) ^ 4 * (A + 1) ^ 2
        ≤ 2 ^ 25 * 2 ^ (bitN + 3) * (2 ^ (bitN + 1)) ^ 2 * 2 ^ (bitN + 1) *
            (2 ^ (bitN + 2)) ^ 4 * (2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2 := by gcongr
      _ = 2 ^ (10 * bitN + 2 * (p.B2 * p.R4) + 45) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ cpB cp := Nat.pow_le_pow_right (by decide) (by rw [hB_eq, hbr2]; omega)
  have hMk_le : 2 ^ 6 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpJ cp) ^ 2 * (A + 1) ^ 2 * 2 ^ cpB cp ≤
      2 ^ (cpB cp + 7 * bitN + 2 * (p.B2 * p.R4) + 25) := by
    calc 2 ^ 6 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpJ cp) ^ 2 * (A + 1) ^ 2 * 2 ^ cpB cp
        ≤ 2 ^ 6 * 2 ^ (bitN + 3) * (2 ^ (bitN + 1)) ^ 2 * (2 ^ (bitN + 2)) ^ 2 *
            (2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2 * 2 ^ cpB cp := by gcongr
      _ = 2 ^ (cpB cp + 7 * bitN + 2 * (p.B2 * p.R4) + 21) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (cpB cp + 7 * bitN + 2 * (p.B2 * p.R4) + 25) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hW1, hQ, hB2, hR4, hP_ge1, by rw [hB_eq]; omega, by dsimp only [cp, thm1OuterConvParams, cpS]; exact le_max_left _ _,
    h2PJ, fun pr hpr u _ k _ => ?_, hPrecB, ?_, ?_⟩
  · have hl := hpairs_len pr hpr
    have hc1 := thm1_packCoeffs_le hB2 hcpW3_pos p.R4 pr.1 u k
    have hc2 := thm1_packCoeffs_le hB2 hcpW3_pos p.R4 pr.2 u k
    exact ⟨le_trans hc1.1 (Nat.mul_le_mul_right _ hl.1),
           le_trans hc2.1 (Nat.mul_le_mul_right _ hl.2),
           le_trans hc1.2.1 (Nat.mul_le_mul_right _ hl.1),
           le_trans hc2.2.1 (Nat.mul_le_mul_right _ hl.2)⟩
  · exact le_trans hMk_le (Nat.pow_le_pow_right (by decide) (by rw [hB3_eq, hbr4]; omega))
  · have hmax : max (cpJ cp) (cpQ cp) ≤ 2 ^ (bitN + 2) := max_le hJ_pow hQ_pow
    calc max (cpJ cp) (cpQ cp) * (2 ^ 6 * (pairs.length + 1) * (cpW3 cp + 1) ^ 2 * (cpJ cp) ^ 2 * (A + 1) ^ 2 * 2 ^ cpB cp) ^ 2
        ≤ 2 ^ (bitN + 2) * (2 ^ (cpB cp + 7 * bitN + 2 * (p.B2 * p.R4) + 25)) ^ 2 := by gcongr
      _ = 2 ^ (2 * cpB cp + 15 * bitN + 4 * (p.B2 * p.R4) + 52) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ < 2 ^ cpB3 cp := Nat.pow_lt_pow_right (by decide) (by rw [hB3_eq, hbr4]; omega)

private lemma thm1Near_dyadicConvPrec (p : SieveParams) (L : ℕ)
    (hW1 : 1 ≤ p.W1) (hQ : 1 ≤ p.Q) (hB2 : 1 ≤ p.B2) (hR4 : 1 ≤ p.R4)
    (hQW1 : p.Q * p.W1 = p.W3) (hW3_le_n' : p.W3 ≤ thm1NPrime p) (hn'_pos : 1 ≤ thm1NPrime p)
    (he_pow : 2 ^ thm1NearE p ≤ thm1NPrime p) (hJ_le : cpJ (thm1NearConvParams p L) ≤ 4 * thm1NPrime p) :
    DyadicConvPrec (thm1NearConvParams p L) (thm1NearE p)
      ((4 * thm1NPrime p + 2) * 2 ^ (p.B2 * p.R4)) ((4 * thm1NPrime p + 2) * 2 ^ (p.B2 * p.R4)) := by
  set n' := thm1NPrime p
  set cp := thm1NearConvParams p L
  set e := thm1NearE p
  set bitN := thm1ConvBitN p
  set A := (4 * n' + 2) * 2 ^ (p.B2 * p.R4)
  have hbitN_lt : n' < 2 ^ bitN := by
    have := TapeSubroutines.lt_two_pow_natEnc_length n'
    have hle : 2 ^ (natEnc n').length ≤ 2 ^ bitN :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hP_ge2 : 2 ≤ cpP cp := by
    dsimp only [cp, thm1NearConvParams, cpP, thm1NearP]; split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul_left 2 (le_max_left 1 _)
  have h2PJ : 2 * cpP cp ≤ cpJ cp := by
    dsimp only [cp, thm1NearConvParams, cpP, cpJ, cpS]
    set P := thm1NearP p L
    have h1 : 2 * P < 2 ^ (natEnc (2 * P)).length := TapeSubroutines.lt_two_pow_natEnc_length (2 * P)
    have h2 : 2 ^ (natEnc (2 * P)).length ≤ 2 ^ max 2 (natEnc (2 * P)).length :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega
  have hW1_le_n' : p.W1 ≤ n' := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_left p.W1 hQ) hW3_le_n'
  have hQ_le_n' : p.Q ≤ n' := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_right p.Q hW1) hW3_le_n'
  have he_le_n' : e + 1 ≤ 2 ^ (bitN + 1) := by
    have h1 : e < 2 ^ e := Nat.lt_two_pow_self
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have h2e1_le : 2 ^ e + 1 ≤ 2 ^ (bitN + 1) := by
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hW3_1 : cpW3 cp + 1 ≤ 2 ^ (bitN + 1) := by
    have hcpW3 : cpW3 cp = p.W3 := hQW1
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hW1_1 : cpW1 cp + 1 ≤ 2 ^ (bitN + 1) := by
    have : 2 ^ (bitN + 1) = 2 * 2 ^ bitN := by rw [pow_add]; ring
    dsimp only [cp, thm1NearConvParams, cpW1]; omega
  have hJ_pow : cpJ cp ≤ 2 ^ (bitN + 2) := by
    have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hQ_pow : cpQ cp ≤ 2 ^ bitN := by dsimp only [cp, thm1NearConvParams, cpQ]; omega
  have hA1_le : A + 1 ≤ 2 ^ (bitN + 3 + p.B2 * p.R4) := by
    dsimp only [A]
    have h1 : 4 * n' + 3 ≤ 2 ^ (bitN + 3) := by
      have : 2 ^ (bitN + 3) = 8 * 2 ^ bitN := by rw [pow_add]; ring
      omega
    have h2 : (4 * n' + 2) * 2 ^ (p.B2 * p.R4) + 1 ≤ (4 * n' + 3) * 2 ^ (p.B2 * p.R4) := by
      have : 1 ≤ 2 ^ (p.B2 * p.R4) := Nat.one_le_two_pow; nlinarith
    calc A + 1 ≤ (4 * n' + 3) * 2 ^ (p.B2 * p.R4) := h2
      _ ≤ 2 ^ (bitN + 3) * 2 ^ (p.B2 * p.R4) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (bitN + 3 + p.B2 * p.R4) := (pow_add 2 _ _).symm
  have hB_eq : cpB cp = 12 * bitN + 2 * p.B2 * p.R4 + 80 := rfl
  have hB3_eq : cpB3 cp = 2 * cpB cp + 20 * bitN + 4 * p.B2 * p.R4 + 100 := rfl
  have hbr2 : 2 * p.B2 * p.R4 = 2 * (p.B2 * p.R4) := by ring
  have hbr4 : 4 * p.B2 * p.R4 = 4 * (p.B2 * p.R4) := by ring
  refine ⟨by rw [hB_eq]; omega, by dsimp only [cp, thm1NearConvParams, cpS]; exact le_max_left _ _,
    hW1, hQ, hB2, hR4, by omega, by dsimp only [e, thm1NearE]; exact le_max_left _ _, h2PJ, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · calc 2 ^ 27 * (2 ^ e + 1) * (cpW3 cp + 1) ^ 2 * (cpW1 cp + 1) * (e + 1) * (cpJ cp) ^ 4 * (A + 1) ^ 2
        ≤ 2 ^ 27 * 2 ^ (bitN + 1) * (2 ^ (bitN + 1)) ^ 2 * 2 ^ (bitN + 1) * 2 ^ (bitN + 1) *
            (2 ^ (bitN + 2)) ^ 4 * (2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2 := by gcongr
      _ = 2 ^ (11 * bitN + 2 * (p.B2 * p.R4) + 46) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ cpB cp := Nat.pow_le_pow_right (by decide) (by rw [hB_eq, hbr2]; omega)
  · calc cpW1 cp * (2 ^ (cpB cp + 4) * (cpJ cp) ^ 2 * (A + 1))
        ≤ 2 ^ (bitN + 1) * (2 ^ (cpB cp + 4) * (2 ^ (bitN + 2)) ^ 2 * 2 ^ (bitN + 3 + p.B2 * p.R4)) := by gcongr; omega
      _ = 2 ^ (cpB cp + 4 * bitN + p.B2 * p.R4 + 12) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ cpB3 cp := Nat.pow_le_pow_right (by decide) (by rw [hB3_eq, hB_eq, hbr2, hbr4]; omega)
  · calc (4 * cpJ cp) * (2 ^ (cpB cp + 4) * (cpJ cp) ^ 2 * (A + 1)) ^ 2
        ≤ (4 * 2 ^ (bitN + 2)) * (2 ^ (cpB cp + 4) * (2 ^ (bitN + 2)) ^ 2 * 2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2 := by gcongr
      _ = (2 ^ 2 * 2 ^ (bitN + 2)) * (2 ^ (cpB cp + 4) * (2 ^ (bitN + 2)) ^ 2 * 2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2 := by norm_num
      _ = 2 ^ (2 * cpB cp + 7 * bitN + 2 * (p.B2 * p.R4) + 26) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ < 2 ^ cpB3 cp := Nat.pow_lt_pow_right (by decide) (by rw [hB3_eq, hbr4]; omega)
  · have h2e_le : 2 ^ e ≤ 2 ^ bitN := le_trans he_pow (le_of_lt hbitN_lt)
    have hW1_le_pow : cpW1 cp ≤ 2 ^ (bitN + 1) := le_trans (Nat.le_succ _) hW1_1
    calc (4 * cpQ cp * 2 ^ e) * (cpW1 cp * (2 ^ (cpB cp + 4) * (cpJ cp) ^ 2 * (A + 1))) ^ 2
        ≤ (4 * 2 ^ bitN * 2 ^ bitN) * (2 ^ (bitN + 1) * (2 ^ (cpB cp + 4) * (2 ^ (bitN + 2)) ^ 2 * 2 ^ (bitN + 3 + p.B2 * p.R4))) ^ 2 := by gcongr
      _ = (2 ^ 2 * 2 ^ bitN * 2 ^ bitN) * (2 ^ (bitN + 1) * (2 ^ (cpB cp + 4) * (2 ^ (bitN + 2)) ^ 2 * 2 ^ (bitN + 3 + p.B2 * p.R4))) ^ 2 := by norm_num
      _ = 2 ^ (2 * cpB cp + 10 * bitN + 2 * (p.B2 * p.R4) + 26) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ < 2 ^ cpB3 cp := Nat.pow_lt_pow_right (by decide) (by rw [hB3_eq, hbr4]; omega)
  · calc (4 * cpJ cp) * (2 ^ (cpB cp + 4) * (2 ^ e + 1) * (cpW3 cp + 1) ^ 2 * (cpJ cp) ^ 2 * (A + 1) ^ 2) ^ 2
        ≤ (4 * 2 ^ (bitN + 2)) * (2 ^ (cpB cp + 4) * 2 ^ (bitN + 1) * (2 ^ (bitN + 1)) ^ 2 *
            (2 ^ (bitN + 2)) ^ 2 * (2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2) ^ 2 := by gcongr
      _ = (2 ^ 2 * 2 ^ (bitN + 2)) * (2 ^ (cpB cp + 4) * 2 ^ (bitN + 1) * (2 ^ (bitN + 1)) ^ 2 *
            (2 ^ (bitN + 2)) ^ 2 * (2 ^ (bitN + 3 + p.B2 * p.R4)) ^ 2) ^ 2 := by norm_num
      _ = 2 ^ (2 * cpB cp + 15 * bitN + 4 * (p.B2 * p.R4) + 38) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ < 2 ^ cpB3 cp := Nat.pow_lt_pow_right (by decide) (by rw [hB3_eq, hbr4]; omega)

/-- Helper: `2^e * thm1NearL2 p L` satisfies `4 * L ≤ 2^e * L₂ ≤ 16 * L` whenever `2^e * U ≤ L`. -/
lemma thm1NearL2_bounds {p : SieveParams} {L : ℕ}
    (hB2 : 1 ≤ p.B2) (hW3 : 1 ≤ p.W3) (hL_big : 2 ^ thm1NearE p * thm1AlignUnit p ≤ L) :
    4 * L ≤ 2 ^ thm1NearE p * thm1NearL2 p L ∧
    2 ^ thm1NearE p * thm1NearL2 p L ≤ 16 * L ∧
    thm1NearL2 p L ≤ 2 * L := by
  set e := thm1NearE p
  set U := thm1AlignUnit p
  set unit := 2 * 2 ^ e * p.B2 * p.W3
  have hunit_eq : unit = 2 ^ e * U := by dsimp only [unit, U, thm1AlignUnit]; ring
  have hunit_pos : 0 < unit := by
    have : 0 < 2 ^ e := Nat.one_le_two_pow
    have : 0 < p.B2 * p.W3 := Nat.mul_pos hB2 hW3
    dsimp only [unit]; positivity
  have hunit_le_L : unit ≤ L := by rw [hunit_eq]; exact hL_big
  have hmul : 2 ^ e * thm1NearL2 p L = max 1 ((4 * L + unit - 1) / unit) * unit := by
    change 2 ^ e * (thm1NearP p L * p.B2 * p.W3) = _
    unfold thm1NearP
    have hne : 2 * 2 ^ thm1NearE p * p.B2 * p.W3 ≠ 0 := Nat.ne_of_gt hunit_pos
    simp only [hne, ↓reduceIte]
    change 2 ^ e * (2 * max 1 ((4 * L + unit - 1) / unit) * p.B2 * p.W3) = _
    dsimp only [unit]; ring
  have hq_ge1 : 1 ≤ (4 * L + unit - 1) / unit := by
    rw [Nat.le_div_iff_mul_le hunit_pos]; omega
  have hmax_eq : max 1 ((4 * L + unit - 1) / unit) = (4 * L + unit - 1) / unit :=
    max_eq_right hq_ge1
  have hlo : 4 * L ≤ ((4 * L + unit - 1) / unit) * unit := by
    have hmod := Nat.div_add_mod (4 * L + unit - 1) unit
    have hlt := Nat.mod_lt (4 * L + unit - 1) hunit_pos
    rw [mul_comm] at hmod; omega
  have hhi : ((4 * L + unit - 1) / unit) * unit ≤ 4 * L + unit - 1 :=
    Nat.div_mul_le_self (4 * L + unit - 1) unit
  have hhi16 : 2 ^ e * thm1NearL2 p L ≤ 16 * L := by
    rw [hmul, hmax_eq]; omega
  have hL2_le : thm1NearL2 p L ≤ 2 * L := by
    have he2 : 2 ≤ e := by dsimp only [e, thm1NearE]; omega
    have h2e4 : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2
    have h5 : 4 * thm1NearL2 p L ≤ 5 * L := by
      have h1 : 4 * thm1NearL2 p L ≤ 2 ^ e * thm1NearL2 p L := Nat.mul_le_mul_right _ h2e4
      rw [hmul, hmax_eq] at h1
      omega
    omega
  exact ⟨by rw [hmul, hmax_eq]; exact hlo, hhi16, hL2_le⟩

lemma computeSieveParams_R1_eq (N : ℕ) :
    (computeSieveParams N).R1 = max 1 (approxLog (computeSieveParams N).N1hat) := rfl

lemma computeSieveParams_R2_eq (N : ℕ) :
    (computeSieveParams N).R2 = max 2 ((natEnc (computeSieveParams N).W1).length + 1) := rfl

lemma computeSieveParams_R3_eq (N : ℕ) :
    (computeSieveParams N).R3 = (3 * cParam + 15) * (computeSieveParams N).R1 := rfl

lemma computeSieveParams_K_eq (N : ℕ) :
    (computeSieveParams N).K =
      max 1 ((computeSieveParams N).W1 / ((computeSieveParams N).rhoW1 * (computeSieveParams N).R1 ^ 6)) := rfl

lemma computeSieveParams_L0_eq (N : ℕ) :
    let p := computeSieveParams N
    p.L0 = 2 * p.B2 * p.W3 * ((N + 1 + (2 * p.K * p.B2 * p.W3 - 1)) / (2 * p.K * p.B2 * p.W3)) := rfl

private lemma oddSquaresShifted_length_le_hi (lo hi : ℕ) :
    (oddSquaresShifted lo hi).length ≤ hi + 2 := by
  have h := oddSquaresShifted_length_le lo hi
  have hsq : Nat.sqrt hi ≤ hi := Nat.sqrt_le_self hi
  omega

private lemma scaledSquaresShiftedTight_length_le_hi (c lo hi : ℕ) :
    (scaledSquaresShiftedTight c lo hi).length ≤ hi + 2 := by
  have h := scaledSquaresShiftedTight_length_le c lo hi
  have hsq : Nat.sqrt (hi / max 1 c) ≤ hi := le_trans (Nat.sqrt_le_self _) (Nat.div_le_self _ _)
  omega

private lemma h3ReversedSquares_length_le_hi (lo hi : ℕ) :
    (h3ReversedSquares lo hi).length ≤ hi + 2 := by
  have h := h3ReversedSquares_length_le lo hi
  have hsq : Nat.sqrt (hi / 4) ≤ hi := le_trans (Nat.sqrt_le_self _) (Nat.div_le_self _ _)
  omega

section Thm1EvalPrecIrreducible
attribute [local irreducible] computeSieveParams

set_option maxHeartbeats 1200000 in
/-- **Remark 4 Precision Discharge for EVERY Recursive Interval `(X, L)`:**
Under `thm1FastGuard N p = true`, any `U`-aligned interval `(X, L)` with `L₀ ≤ L * p.K`,
`L ≤ 2 * L₀`, `X + L ≤ n'`, `X < p.K * L` satisfies `EvalIntervalPrec`! -/
theorem thm1FastGuard_implies_evalPrec (N : ℕ)
    (hg : thm1FastGuard N (computeSieveParams N) = true)
    {X L : ℕ}
    (hU_X : thm1AlignUnit (computeSieveParams N) ∣ X)
    (hU_L : thm1AlignUnit (computeSieveParams N) ∣ L)
    (hL_ge_U : thm1AlignUnit (computeSieveParams N) ≤ L)
    (hL_lo : (computeSieveParams N).L0 ≤ L * (computeSieveParams N).K)
    (hL_hi : L ≤ 2 * (computeSieveParams N).L0)
    (hXL_le : X + L ≤ thm1NPrime (computeSieveParams N))
    (hX_lt_KL : X < (computeSieveParams N).K * L) :
    let p := computeSieveParams N
    let n' := thm1NPrime p
    let A := (4 * n' + 2) * 2 ^ (p.B2 * p.R4)
    EvalIntervalPrec (thm1OuterConvParams p L) (thm1NearConvParams p L)
      X L (thm1NearE p) (thm1NearL2 p L) n' A A A := by
  set p := computeSieveParams N
  set n' := thm1NPrime p
  set U := thm1AlignUnit p
  set cp := thm1OuterConvParams p L
  set cpNear := thm1NearConvParams p L
  set e := thm1NearE p
  set L2 := thm1NearL2 p L
  set A := (4 * n' + 2) * 2 ^ (p.B2 * p.R4)
  have h := (thm1FastGuard_eq_true_iff N p).mp hg
  rcases h with ⟨hN100, hNn', _, hK4, _, _, hN1hat, hW1, hW2, hW3, hQ, hR1, hR2, hR3, hR4, hB1, hB2, hL0,
    hQW1, hB1eq, hW2n', _, _, _, hU_L0, hU_pos, _, h2eUK, he_pow, hJMax, hJnMax, _, _, _, _, _, _⟩
  have hW1_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
  have hW2_W3 : p.W2 ∣ p.W3 := computeSieveParams_W2_dvd_W3 N
  have hW3_X : p.W3 ∣ X := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hU_X
  have h2W3_L : 2 * p.W3 ∣ L := by rcases hU_L with ⟨k, hk⟩; exact ⟨p.B2 * k, by rw [hk]; unfold U thm1AlignUnit; ring⟩
  have hL_ev : 2 ∣ L := dvd_trans (dvd_mul_right 2 p.W3) h2W3_L
  have hL_ge2 : 2 ≤ L := le_trans (by unfold U thm1AlignUnit; nlinarith : 2 ≤ U) hL_ge_U
  have hn'_pos : 1 ≤ n' := by omega
  have hW3_le_n' : p.W3 ≤ n' := by
    have h1 : p.W3 ≤ L := Nat.le_of_dvd (by omega) (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hU_L)
    omega
  have h2eU_le_L : 2 ^ e * U ≤ L := by
    have h1 : (2 ^ e * U) * p.K ≤ L * p.K := le_trans h2eUK hL_lo
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hL2b := thm1NearL2_bounds hB2 hW3 h2eU_le_L
  have hJ_le : cpJ cp ≤ 4 * n' := le_trans (thm1Outer_cpJ_mono hL_hi).2.2 hJMax
  have hJn_le : cpJ cpNear ≤ 4 * n' := le_trans (thm1Near_cpJ_mono hL_hi).2.2.1 hJnMax
  have h2L_cap : 2 * L ≤ cpP cp * cpB2 cp * cpW3 cp := by
    have hB2W3_pos : 0 < p.B2 * p.W3 := Nat.mul_pos hB2 hW3
    have hB2W3_dvd : p.B2 * p.W3 ∣ 2 * L := by
      rcases hU_L with ⟨k, hk⟩; exact ⟨4 * k, by rw [hk]; unfold U thm1AlignUnit; ring⟩
    dsimp only [cp, thm1OuterConvParams, cpP, cpB2, cpW3, cpQ, cpW1]
    rw [hQW1]; simp only [Nat.ne_of_gt hB2W3_pos, ↓reduceIte]
    have h1 : 2 * L / (p.B2 * p.W3) ≤ max 1 (2 * L / (p.B2 * p.W3)) := le_max_right _ _
    calc 2 * L = (2 * L / (p.B2 * p.W3)) * (p.B2 * p.W3) := (Nat.div_mul_cancel hB2W3_dvd).symm
      _ ≤ max 1 (2 * L / (p.B2 * p.W3)) * (p.B2 * p.W3) := Nat.mul_le_mul_right _ h1
      _ = max 1 (2 * L / (p.B2 * p.W3)) * p.B2 * p.W3 := by ring
  have hPnear_ev : 2 ∣ thm1NearP p L := by
    dsimp only [thm1NearP]; split_ifs
    · exact dvd_refl 2
    · exact dvd_mul_right 2 _
  have h2W3_L2 : 2 * cpW3 cpNear ∣ L2 := by
    have hcpW3 : cpW3 cpNear = p.W3 := hQW1
    rw [hcpW3]; dsimp only [L2, thm1NearL2]
    rcases hPnear_ev with ⟨k, hk⟩
    exact ⟨k * p.B2, by rw [hk]; ring⟩
  have hNear_cov : (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L + 2 ^ e * L2 ≥ 2 * X + 2 * L := by
    by_cases hcond : 2 * L ≤ 2 * X
    · simp only [hcond, ↓reduceIte]
      have hq_ge2 : 2 ≤ (2 * X) / L := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
      have hmod := Nat.div_add_mod (2 * X) L
      have hlt := Nat.mod_lt (2 * X) (by omega : 0 < L)
      have h1 : 2 * X < ((2 * X) / L + 1) * L := by
        have hr : ((2 * X) / L + 1) * L = L * ((2 * X) / L) + L := by ring
        omega
      have h2 : ((2 * X) / L - 1) * L + 2 * L = ((2 * X) / L + 1) * L := by
        have hsub : (2 * X) / L - 1 + 2 = (2 * X) / L + 1 := by omega
        have hr : ((2 * X) / L - 1) * L + 2 * L = ((2 * X) / L - 1 + 2) * L := by ring
        rw [hr, hsub]
      have h4L : 4 * L ≤ 2 ^ e * L2 := hL2b.1
      omega
    · simp only [hcond, ↓reduceIte, zero_mul, zero_add]
      have h4L : 4 * L ≤ 2 ^ e * L2 := hL2b.1
      omega
  have hPnear_ge1 : 1 ≤ cpP cpNear := by
    dsimp only [cpNear, thm1NearConvParams, cpP, thm1NearP]; split_ifs <;> omega
  have hPJ_near : cpP cpNear ≤ cpJ cpNear := by
    dsimp only [cpNear, thm1NearConvParams, cpP, cpJ, cpS]
    set P := thm1NearP p L
    have h1 : 2 * P < 2 ^ (natEnc (2 * P)).length := TapeSubroutines.lt_two_pow_natEnc_length (2 * P)
    have h2 : 2 ^ (natEnc (2 * P)).length ≤ 2 ^ max 2 (natEnc (2 * P)).length :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega
  have hXdivL_le : X / L < p.K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have h2XdivL_le : (2 * X) / L < 2 * p.K := Nat.div_lt_of_lt_mul (by nlinarith)
  have hK_le_n' : p.K ≤ n' := Nat.le_mul_of_pos_right p.K (by omega)
  have hcpW3_eq : cpW3 cp = p.W3 := hQW1
  have hcpNW3_eq : cpW3 cpNear = p.W3 := hQW1
  have hL_le_n' : L ≤ n' := by omega
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn'_pos, hXL_le, hL_ge2, hL_ev,
    hW1, hQ, hB1, hB2, hR4, hW1_W2, by rw [hcpW3_eq]; exact hW2_W3,
    by rw [hcpW3_eq]; exact hW3_X, by rw [hcpW3_eq]; exact h2W3_L,
    h2L_cap, by dsimp only [e, thm1NearE]; exact le_max_left _ _, hPnear_ge1, hPJ_near,
    h2W3_L2, by rw [hcpNW3_eq]; rfl, hNear_cov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- H1 interior
    intro _
    refine thm1Outer_multiConvPrec p L _ hW1 hQ hB2 hR4 hL_ge2 hQW1 hU_L hW3_le_n' hn'_pos hJ_le ?_ ?_
    · simp only [h12InteriorPairs, List.length_map, List.length_range]; omega
    · intro pr hpr
      rcases List.mem_map.mp hpr with ⟨i, hi, rfl⟩
      have hi_lt : i < X / L := List.mem_range.mp hi
      have h1 : (i + 1) * L ≤ X := le_trans (Nat.mul_le_mul_right L hi_lt) (Nat.div_mul_le_self X L)
      exact ⟨le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
             le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega)⟩
  · -- H1 boundary
    refine thm1Outer_multiConvPrec p L _ hW1 hQ hB2 hR4 hL_ge2 hQW1 hU_L hW3_le_n' hn'_pos hJ_le
      (by simp [h12BoundaryPair]; omega) ?_
    intro pr hpr; simp only [h12BoundaryPair, List.mem_singleton] at hpr; subst hpr
    exact ⟨le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
           le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega)⟩
  · -- H2 interior
    intro _
    refine thm1Outer_multiConvPrec p L _ hW1 hQ hB2 hR4 hL_ge2 hQW1 hU_L hW3_le_n' hn'_pos hJ_le ?_ ?_
    · simp only [h12InteriorPairs, List.length_map, List.length_range]; omega
    · intro pr hpr
      rcases List.mem_map.mp hpr with ⟨i, hi, rfl⟩
      have hi_lt : i < X / L := List.mem_range.mp hi
      have h1 : (i + 1) * L ≤ X := le_trans (Nat.mul_le_mul_right L hi_lt) (Nat.div_mul_le_self X L)
      exact ⟨le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
             le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega)⟩
  · -- H2 boundary
    refine thm1Outer_multiConvPrec p L _ hW1 hQ hB2 hR4 hL_ge2 hQW1 hU_L hW3_le_n' hn'_pos hJ_le
      (by simp [h12BoundaryPair]; omega) ?_
    intro pr hpr; simp only [h12BoundaryPair, List.mem_singleton] at hpr; subst hpr
    exact ⟨le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
           le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by omega)⟩
  · -- H3 off-diagonal
    intro _
    refine thm1Outer_multiConvPrec p L _ hW1 hQ hB2 hR4 hL_ge2 hQW1 hU_L hW3_le_n' hn'_pos hJ_le ?_ ?_
    · simp only [h3OffDiagPairs, List.length_map, List.length_range]
      (split_ifs; omega)
    · intro pr hpr
      rcases List.mem_map.mp hpr with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hj_lt : j < (2 * X) / L := by (split_ifs at hj; omega)
      have h2X_div : ((2 * X) / L) * L ≤ 2 * X := Nat.div_mul_le_self (2 * X) L
      have hhi1 : X + (j + 3) * (L / 2) ≤ 4 * n' := by
        have h1 : (j + 3) * (L / 2) ≤ ((2 * X) / L + 2) * L := by
          have : L / 2 ≤ L := Nat.div_le_self _ _
          calc (j + 3) * (L / 2) ≤ ((2 * X) / L + 2) * (L / 2) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ ((2 * X) / L + 2) * L := Nat.mul_le_mul_left _ this
        have h2 : ((2 * X) / L + 2) * L = ((2 * X) / L) * L + 2 * L := by ring
        omega
      have hhi2 : (j + 1) * L ≤ 4 * n' := by
        have h1 : (j + 1) * L ≤ ((2 * X) / L) * L := Nat.mul_le_mul_right L hj_lt
        omega
      exact ⟨le_trans (oddSquaresShifted_length_le_hi _ _) (by omega),
             le_trans (h3ReversedSquares_length_le_hi _ _) (by omega)⟩
  · -- DyadicConvPrec
    exact thm1Near_dyadicConvPrec p L hW1 hQ hB2 hR4 hQW1 hW3_le_n' hn'_pos he_pow hJn_le
  · -- hus_A
    intro yI σ hσ u _ k _
    rw [h3NearUsFn_getD _ _ _ _ _ _ hσ]
    have hcpNW3_pos : 1 ≤ cpW3 cpNear := by rw [hcpNW3_eq]; exact hW3
    have hc := thm1_packCoeffs_le hB2 hcpNW3_pos p.R4
      (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L))) u k
    have hlen : (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L))).length ≤ 4 * n' + 2 :=
      le_trans (oddSquaresShifted_length_le_hi _ _)
        (by have := min_le_right (yI + (σ + 1) * L2) (2 * X + 2 * L); omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_right _ hlen), le_trans hc.2.1 (Nat.mul_le_mul_right _ hlen)⟩
  · -- hvs_A
    intro yI σ' hσ' v _ k _
    rw [h3NearVsFn_getD _ _ _ _ hσ']
    have hcpNW3_pos : 1 ≤ cpW3 cpNear := by rw [hcpNW3_eq]; exact hW3
    have hc := thm1_packCoeffs_le hB2 hcpNW3_pos p.R4
      (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2)) v k
    have hyI_le : yI ≤ 2 * X := by
      dsimp only [yI]; split_ifs
      · exact le_trans (Nat.mul_le_mul_right L (Nat.sub_le _ 1)) (Nat.div_mul_le_self (2 * X) L)
      · simp
    have hhi_le : yI + (σ' + 1) * L2 ≤ 2 * n' + 16 * L := by
      have h1 : (σ' + 1) * L2 ≤ 2 ^ e * L2 := Nat.mul_le_mul_right L2 hσ'
      have h2 : 2 ^ e * L2 ≤ 16 * L := hL2b.2.1; clear * - h1 h2 hyI_le hXL_le; omega
    have hlen : (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2)).length ≤ 4 * n' + 2 := by
      have h1 := h3ReversedSquares_length_le (yI + σ' * L2) (yI + (σ' + 1) * L2)
      have h5 : (yI + (σ' + 1) * L2) / 4 ≤ 5 * n' := by clear * - hhi_le hL_le_n'; omega
      have h2 : Nat.sqrt ((yI + (σ' + 1) * L2) / 4) ≤ 4 * n' :=
        le_trans (Nat.sqrt_le_sqrt h5) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by clear * - hn'_pos; nlinarith only [hn'_pos])))
      clear * - h1 h2; omega
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_right _ hlen), le_trans hc.2.1 (Nat.mul_le_mul_right _ hlen)⟩
  · -- hus_sum
    intro yI σ hσ
    rw [h3NearUsFn_getD _ _ _ _ _ _ hσ]
    have hcpNW3_pos : 1 ≤ cpW3 cpNear := by rw [hcpNW3_eq]; exact hW3
    have hc := thm1_packCoeffs_le hB2 hcpNW3_pos p.R4
      (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L))) 0 0
    have hlen : (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L))).length ≤ 4 * n' + 2 :=
      le_trans (oddSquaresShifted_length_le_hi _ _)
        (by have := min_le_right (yI + (σ + 1) * L2) (2 * X + 2 * L); omega)
    exact ⟨le_trans hc.2.2 (Nat.mul_le_mul_right _ hlen),
           le_trans hlen (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)⟩
  · -- hvs_sum
    intro yI σ' hσ'
    rw [h3NearVsFn_getD _ _ _ _ hσ']
    have hcpNW3_pos : 1 ≤ cpW3 cpNear := by rw [hcpNW3_eq]; exact hW3
    have hc := thm1_packCoeffs_le hB2 hcpNW3_pos p.R4
      (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2)) 0 0
    have hyI_le : yI ≤ 2 * X := by
      dsimp only [yI]; split_ifs
      · exact le_trans (Nat.mul_le_mul_right L (Nat.sub_le _ 1)) (Nat.div_mul_le_self (2 * X) L)
      · simp
    have hhi_le : yI + (σ' + 1) * L2 ≤ 2 * n' + 16 * L := by
      have h1 : (σ' + 1) * L2 ≤ 2 ^ e * L2 := Nat.mul_le_mul_right L2 hσ'
      have h2 : 2 ^ e * L2 ≤ 16 * L := hL2b.2.1; clear * - h1 h2 hyI_le hXL_le; omega
    have hlen : (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2)).length ≤ 4 * n' + 2 := by
      have h1 := h3ReversedSquares_length_le (yI + σ' * L2) (yI + (σ' + 1) * L2)
      have h5 : (yI + (σ' + 1) * L2) / 4 ≤ 5 * n' := by clear * - hhi_le hL_le_n'; omega
      have h2 : Nat.sqrt ((yI + (σ' + 1) * L2) / 4) ≤ 4 * n' :=
        le_trans (Nat.sqrt_le_sqrt h5) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by clear * - hn'_pos; nlinarith only [hn'_pos])))
      clear * - h1 h2; omega
    exact ⟨le_trans hc.2.2 (Nat.mul_le_mul_right _ hlen),
           le_trans hlen (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)⟩

private lemma thm1_natEnc_A_le (p : SieveParams) (hn' : 1 ≤ thm1NPrime p) :
    (natEnc ((4 * thm1NPrime p + 2) * 2 ^ (p.B2 * p.R4))).length ≤ thm1ConvBitN p + p.B2 * p.R4 + 4 := by
  set n' := thm1NPrime p; set bitN := thm1ConvBitN p
  have hbitN_lt : n' < 2 ^ bitN := by
    have := TapeSubroutines.lt_two_pow_natEnc_length n'
    have hle : 2 ^ (natEnc n').length ≤ 2 ^ bitN :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hlt : (4 * n' + 2) * 2 ^ (p.B2 * p.R4) < 2 ^ (bitN + p.B2 * p.R4 + 4) := by
    have h1 : 4 * n' + 2 < 2 ^ (bitN + 4) := by
      have : 2 ^ (bitN + 4) = 16 * 2 ^ bitN := by rw [pow_add]; ring
      omega
    calc (4 * n' + 2) * 2 ^ (p.B2 * p.R4)
        < 2 ^ (bitN + 4) * 2 ^ (p.B2 * p.R4) := Nat.mul_lt_mul_of_pos_right h1 Nat.one_le_two_pow
      _ = 2 ^ (bitN + p.B2 * p.R4 + 4) := by rw [← pow_add]; congr 1; ring
  rw [natEnc_length]; exact Nat.size_le.mpr hlt

set_option maxHeartbeats 1200000 in
private lemma thm1_convParamsEnc_le (p : SieveParams) (c : ConvParams)
    (h100 : 100 < thm1NPrime p) (hW1_n : p.W1 ≤ thm1NPrime p) (hQ_n : p.Q ≤ thm1NPrime p)
    (hW2_n : p.W2 ≤ thm1NPrime p) (hB2_pos : 1 ≤ p.B2) (hR4_pos : 1 ≤ p.R4)
    (hB2R4 : p.B2 * p.R4 ≤ p.N1hat) (hN1_2L : p.N1hat ≤ 2 * thm1ConvBitN p)
    (hR2_le : p.R2 ≤ thm1ConvBitN p + 2) (hR3_le : p.R3 ≤ 400 * thm1ConvBitN p)
    (hB1eq : p.B1 = 2 * p.R2 * p.R3) (hPf2_lt : p.irredF2 < 2 ^ (p.R2 + 1))
    (hc1 : cpW1 c = p.W1) (hc2 : cpQ c = p.Q) (hc3 : cpB2 c = p.B2) (hc4 : cpR4 c = p.R4)
    (hc5 : cpB c = thm1ConvB p) (hc6 : cpB3 c = thm1ConvB3 p)
    (hc7 : cpB1 c = p.B1) (hc8 : cpR2 c = p.R2) (hc9 : cpPf2 c = p.irredF2) (hc10 : cpW2 c = p.W2)
    (hPJ : cpP c ≤ cpJ c) (hJ : cpJ c ≤ 4 * thm1NPrime p) :
    (convParamsEnc c).length ≤ 63 * (thm1ConvBitN p + 8) + 62 := by
  set n' := thm1NPrime p; set bitN := thm1ConvBitN p
  have hbitN_lt : n' < 2 ^ bitN := by
    have h1 := TapeSubroutines.lt_two_pow_natEnc_length n'
    have h2 : 2 ^ (natEnc n').length ≤ 2 ^ bitN :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hbit8 : 8 ≤ bitN := by
    have hsz : 7 ≤ (natEnc n').length := by
      rw [natEnc_length]; by_contra hlt; push Not at hlt
      have h1 : n' < 2 ^ 6 := lt_of_lt_of_le (Nat.lt_size_self n') (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    change 8 ≤ (natEnc n').length + 1; omega
  have hsq_pow : ∀ k, 8 ≤ k → 4 * (k * k) ≤ 2 ^ k := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; nlinarith only [hm, ih]
  have hB2R4_le : p.B2 * p.R4 ≤ 2 * bitN := le_trans hB2R4 hN1_2L
  have hB_le : cpB c ≤ 16 * bitN + 80 := by rw [hc5]; unfold thm1ConvB; linarith only [hB2R4_le]
  have hB3_le : cpB3 c ≤ 60 * bitN + 260 := by rw [hc6]; unfold thm1ConvB3 thm1ConvB; linarith only [hB2R4_le]
  have hlen_lt : ∀ m, m < 2 ^ (bitN + 8) → (natEnc m).length ≤ bitN + 8 := fun m hm => by
    rw [natEnc_length]; exact Nat.size_le.mpr hm
  have hpow8 : 2 ^ (bitN + 8) = 256 * 2 ^ bitN := by rw [pow_add]; ring
  have h2b : 2 ^ bitN ≥ 256 := by
    calc 256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ bitN := Nat.pow_le_pow_right (by decide) hbit8
  have hS_le : cpS c ≤ bitN + 4 := by
    have h1 : 2 ^ cpS c = cpJ c := rfl
    by_contra hgt; push Not at hgt
    have h2 : 2 ^ (bitN + 4) ≤ 2 ^ cpS c := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (bitN + 4) = 16 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hsq := hsq_pow bitN hbit8
  have hlW1 : (natEnc (cpW1 c)).length ≤ bitN + 8 := hlen_lt _ (by rw [hc1, hpow8]; omega)
  have hlQ : (natEnc (cpQ c)).length ≤ bitN + 8 := hlen_lt _ (by rw [hc2, hpow8]; omega)
  have hlB2 : (natEnc (cpB2 c)).length ≤ bitN + 8 := hlen_lt _ (by
    rw [hc3, hpow8]
    have : p.B2 ≤ p.N1hat := le_trans (Nat.le_mul_of_pos_right p.B2 hR4_pos) hB2R4
    nlinarith only [this, hN1_2L, hsq, hbit8])
  have hlR4 : (natEnc (cpR4 c)).length ≤ bitN + 8 := hlen_lt _ (by
    rw [hc4, hpow8]
    have : p.R4 ≤ p.N1hat := le_trans (Nat.le_mul_of_pos_left p.R4 hB2_pos) hB2R4
    nlinarith only [this, hN1_2L, hsq, hbit8])
  have hlP : (natEnc (cpP c)).length ≤ bitN + 8 := hlen_lt _ (by rw [hpow8]; omega)
  have hlS : (natEnc (cpS c)).length ≤ bitN + 8 := hlen_lt _ (by
    rw [hpow8]; nlinarith only [hS_le, hsq, hbit8])
  have hlB : (natEnc (cpB c)).length ≤ bitN + 8 := hlen_lt _ (by
    rw [hpow8]; nlinarith only [hB_le, hsq, hbit8])
  have hlB3 : (natEnc (cpB3 c)).length ≤ bitN + 8 := hlen_lt _ (by
    rw [hpow8]; nlinarith only [hB3_le, hsq, hbit8])
  have hlB1 : (natEnc (cpB1 c)).length ≤ bitN + 8 := hlen_lt _ (by
    rw [hc7, hB1eq, hpow8]
    have h1 : 2 * p.R2 * p.R3 ≤ 2 * (bitN + 2) * (400 * bitN) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hR2_le) hR3_le
    nlinarith only [h1, hsq, hbit8])
  have hlR2 : (natEnc (cpR2 c)).length ≤ bitN + 8 := hlen_lt _ (by
    rw [hc8, hpow8]; nlinarith only [hR2_le, hsq, hbit8])
  have hlPf2 : (natEnc (cpPf2 c)).length ≤ bitN + 8 := by
    rw [hc9, natEnc_length]; exact le_trans (Nat.size_le.mpr hPf2_lt) (by omega)
  have hlW2 : (natEnc (cpW2 c)).length ≤ bitN + 8 := hlen_lt _ (by rw [hc10, hpow8]; omega)
  dsimp only [convParamsEnc, CompressedConvolution.nat4Enc, nat2Enc]
  simp only [pairBitEnc_length]
  change _ ≤ 63 * (bitN + 8) + 62
  dsimp only [cpW1, cpQ, cpB2, cpR4, cpP, cpS, cpB, cpB3, cpB1, cpR2, cpPf2, cpW2] at hlW1 hlQ hlB2 hlR4 hlP hlS hlB hlB3 hlB1 hlR2 hlPf2 hlW2
  linarith only [hlW1, hlQ, hlB2, hlR4, hlP, hlS, hlB, hlB3, hlB1, hlR2, hlPf2, hlW2]

set_option maxHeartbeats 2400000 in
/-- **Remark 4 Size-Hypothesis Discharge for EVERY Recursive Interval `(X, L)`:**
Under `thm1FastGuard N p = true`, any `U`-aligned interval `(X, L)` with `L₀ ≤ L * p.K`,
`L ≤ 2 * L₀`, `X + L ≤ n'`, `X < p.K * L` satisfies `EvalIntervalSizeHyp`! -/
theorem thm1FastGuard_implies_evalSizeHyp (N : ℕ)
    (hg : thm1FastGuard N (computeSieveParams N) = true)
    {X L : ℕ}
    (hU_X : thm1AlignUnit (computeSieveParams N) ∣ X)
    (hU_L : thm1AlignUnit (computeSieveParams N) ∣ L)
    (hL_ge_U : thm1AlignUnit (computeSieveParams N) ≤ L)
    (hL_lo : (computeSieveParams N).L0 ≤ L * (computeSieveParams N).K)
    (hL_hi : L ≤ 2 * (computeSieveParams N).L0)
    (hXL_le : X + L ≤ thm1NPrime (computeSieveParams N))
    (hX_lt_KL : X < (computeSieveParams N).K * L) :
    let p := computeSieveParams N
    EvalIntervalSizeHyp (thm1OuterConvParams p L) (thm1NearConvParams p L)
      X L (thm1NearE p) (thm1NearL2 p L) (thm1WorkW p)
      (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) (genHigherPowerTriples (thm1NPrime p)) := by
  set p := computeSieveParams N
  set n' := thm1NPrime p
  set U := thm1AlignUnit p
  set cp := thm1OuterConvParams p L
  set cpNear := thm1NearConvParams p L
  set e := thm1NearE p
  set L2 := thm1NearL2 p L
  set W := thm1WorkW p
  set bitN := thm1ConvBitN p
  have h := (thm1FastGuard_eq_true_iff N p).mp hg
  rcases h with ⟨hN100, hNn', _, hK4, _, _, hN1hat, hW1, hW2, hW3, hQ, hR1, hR2, hR3, hR4, hB1, hB2, hL0,
    hQW1, hB1eq, hW2n', _, _, _, hU_L0, hU_pos, _, h2eUK, he_pow, hJMax, hJnMax, hEncMax, hBigW,
    _, hB2R4_N1, hN1_bitN, _⟩
  have hW1_sq := computeSieveParams_W1_squarefree N
  have hW1_odd := computeSieveParams_W1_odd N
  have hW3_sq := computeSieveParams_W3_squarefree N
  have hW3_odd := computeSieveParams_W3_odd N
  have hW3_L : p.W3 ∣ L := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hU_L
  have hW1_L : p.W1 ∣ L := dvd_trans (by rw [← hQW1]; exact dvd_mul_left p.W1 p.Q) hW3_L
  have hW3_X : p.W3 ∣ X := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hU_X
  have hW1_X : p.W1 ∣ X := dvd_trans (by rw [← hQW1]; exact dvd_mul_left p.W1 p.Q) hW3_X
  have h2W3_L : 2 * p.W3 ∣ L := by rcases hU_L with ⟨k, hk⟩; exact ⟨p.B2 * k, by rw [hk]; unfold U thm1AlignUnit; ring⟩
  have hL_ev : 2 ∣ L := dvd_trans (dvd_mul_right 2 p.W3) h2W3_L
  have hL_ge2 : 2 ≤ L := le_trans (by unfold U thm1AlignUnit; nlinarith : 2 ≤ U) hL_ge_U
  have hn'_pos : 1 ≤ n' := by omega
  have hL_le_n' : L ≤ n' := by omega
  have hW3_le_n' : p.W3 ≤ n' := le_trans (Nat.le_of_dvd (by omega) hW3_L) hL_le_n'
  have hW1_le_n' : p.W1 ≤ n' := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_left p.W1 hQ) hW3_le_n'
  have hQ_le_n' : p.Q ≤ n' := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_right p.Q hW1) hW3_le_n'
  have h2eU_le_L : 2 ^ e * U ≤ L := Nat.le_of_mul_le_mul_right (le_trans h2eUK hL_lo) (by omega)
  have hL2b := thm1NearL2_bounds hB2 hW3 h2eU_le_L
  have hMonoO := thm1Outer_cpJ_mono (p := p) hL_hi
  have hMonoN := thm1Near_cpJ_mono (p := p) hL_hi
  have hJ_le' : cpJ cp ≤ 4 * n' := le_trans hMonoO.2.2 hJMax
  have hJn_le' : cpJ cpNear ≤ 4 * n' := le_trans hMonoN.2.2.1 hJnMax
  have hPrec := thm1FastGuard_implies_evalPrec N hg hU_X hU_L hL_ge_U hL_lo hL_hi hXL_le hX_lt_KL
  have hbitN_lt : n' < 2 ^ bitN := by
    have := TapeSubroutines.lt_two_pow_natEnc_length n'
    have hle : 2 ^ (natEnc n').length ≤ 2 ^ bitN :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hBig : ∀ m : ℕ, m ≤ 100 * n' + 200 * p.L0 + 100 * p.W3 + 100 * thm1NearL2 p (2 * p.L0) +
      100 * (cpJ (thm1OuterConvParams p (2 * p.L0)) + cpJ (thm1NearConvParams p (2 * p.L0)) + 1) * p.B2 * p.W3 + 100 →
      (natEnc m).length ≤ W :=
    fun m hm => le_trans (natEnc_length_mono hm) hBigW
  have hP_ge1 : 1 ≤ cpP cp := by
    dsimp only [cp, thm1OuterConvParams, cpP]
    have hpos : 0 < p.B2 * p.W3 := Nat.mul_pos hB2 hW3
    simp only [Nat.ne_of_gt hpos, ↓reduceIte]; exact le_max_left _ _
  have hPJ : cpP cp ≤ cpJ cp := by
    have h1 : 2 * cpP cp ≤ cpJ cp := hPrec.hPrec_H1Bnd.h2PJ
    omega
  have hB_cp_eq : cpB cp = 12 * bitN + 2 * p.B2 * p.R4 + 80 := rfl
  have hB_cpN_eq : cpB cpNear = 12 * bitN + 2 * p.B2 * p.R4 + 80 := rfl
  have hBJ : 1000 * (cpJ cp) ^ 2 ≤ 2 ^ cpB cp := by
    have hJ : cpJ cp ≤ 2 ^ (bitN + 2) := by
      have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
      omega
    calc 1000 * (cpJ cp) ^ 2 ≤ 2 ^ 10 * (2 ^ (bitN + 2)) ^ 2 :=
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hJ 2)
      _ = 2 ^ (2 * bitN + 14) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ cpB cp := Nat.pow_le_pow_right (by decide) (by rw [hB_cp_eq]; omega)
  have hBJ_near : 1000 * (cpJ cpNear) ^ 2 ≤ 2 ^ cpB cpNear := by
    have hJ : cpJ cpNear ≤ 2 ^ (bitN + 2) := by
      have : 2 ^ (bitN + 2) = 4 * 2 ^ bitN := by rw [pow_add]; ring
      omega
    calc 1000 * (cpJ cpNear) ^ 2 ≤ 2 ^ 10 * (2 ^ (bitN + 2)) ^ 2 :=
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hJ 2)
      _ = 2 ^ (2 * bitN + 14) := by simp only [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ cpB cpNear := Nat.pow_le_pow_right (by decide) (by rw [hB_cpN_eq]; omega)
  have hS_le : cpS cp ≤ bitN + 4 := by
    have h1 : 2 ^ cpS cp = cpJ cp := rfl
    by_contra hge; push Not at hge
    have h2 : 2 ^ (bitN + 4) ≤ 2 ^ cpS cp := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (bitN + 4) = 16 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hSn_le : cpS cpNear ≤ bitN + 4 := by
    have h1 : 2 ^ cpS cpNear = cpJ cpNear := rfl
    by_contra hge; push Not at hge
    have h2 : 2 ^ (bitN + 4) ≤ 2 ^ cpS cpNear := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (bitN + 4) = 16 * 2 ^ bitN := by rw [pow_add]; ring
    omega
  have hR2_le_b : p.R2 ≤ bitN + 2 := by
    have hR2_def : p.R2 = max 2 ((natEnc p.W1).length + 1) := computeSieveParams_R2_eq N
    have h1 : (natEnc p.W1).length ≤ bitN :=
      le_trans (natEnc_length_mono hW1_le_n') (Nat.le_succ _)
    omega
  have hR3_le_b : p.R3 ≤ 400 * bitN := by
    have hR1_def : p.R1 = max 1 (approxLog p.N1hat) := computeSieveParams_R1_eq N
    have hR3_def : p.R3 = 135 * p.R1 := by simpa [cParam] using computeSieveParams_R3_eq N
    have ha : approxLog p.N1hat ≤ p.N1hat := by
      unfold approxLog
      have hlog : Nat.log 2 p.N1hat < p.N1hat :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
      omega
    have hN1_b : p.N1hat ≤ 2 * bitN := hN1_bitN
    omega
  have hEnc_cp_le : (convParamsEnc cp).length ≤ 100 * bitN + 600 := by
    have hc := thm1_convParamsEnc_le p cp (by omega) hW1_le_n' hQ_le_n' hW2n' hB2 hR4 hB2R4_N1 hN1_bitN
      hR2_le_b hR3_le_b hB1eq (computeSieveParams_irredF2_spec N).2.1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hPJ hJ_le'
    omega
  have hEnc_cpN_le : (convParamsEnc cpNear).length ≤ 100 * bitN + 600 := by
    have hc := thm1_convParamsEnc_le p cpNear (by omega) hW1_le_n' hQ_le_n' hW2n' hB2 hR4 hB2R4_N1 hN1_bitN
      hR2_le_b hR3_le_b hB1eq (computeSieveParams_irredF2_spec N).2.1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hPrec.hPJ_near hJn_le'
    omega
  have hW_eq : W = 600 * bitN + 120 * (p.B2 * p.R4) + 4000 := by dsimp only [W, thm1WorkW]; ring
  have hB_cp_eq' : cpB cp = 12 * bitN + 2 * (p.B2 * p.R4) + 80 := by dsimp only [cp, thm1OuterConvParams, cpB, thm1ConvB]; ring
  have hB3_cp_eq' : cpB3 cp = 44 * bitN + 8 * (p.B2 * p.R4) + 260 := by dsimp only [cp, thm1OuterConvParams, cpB3, thm1ConvB3, thm1ConvB]; ring
  have hB_cpN_eq' : cpB cpNear = 12 * bitN + 2 * (p.B2 * p.R4) + 80 := by dsimp only [cpNear, thm1NearConvParams, cpB, thm1ConvB]; ring
  have hB3_cpN_eq' : cpB3 cpNear = 44 * bitN + 8 * (p.B2 * p.R4) + 260 := by dsimp only [cpNear, thm1NearConvParams, cpB3, thm1ConvB3, thm1ConvB]; ring
  have hcp_W : (convParamsEnc cp).length ≤ W := by rw [hW_eq]; omega
  have hcpNear_W : (convParamsEnc cpNear).length ≤ W := by rw [hW_eq]; omega
  have hW3_cp : cpW3 cp = p.W3 := hQW1
  have hW3_cpN : cpW3 cpNear = p.W3 := hQW1
  set JsumMax := cpJ (thm1OuterConvParams p (2 * p.L0)) + cpJ (thm1NearConvParams p (2 * p.L0)) + 1
  have hJ_Jsum : cpJ cp + 1 ≤ JsumMax := by
    have h1 : cpJ cp ≤ cpJ (thm1OuterConvParams p (2 * p.L0)) := hMonoO.2.2
    dsimp only [JsumMax]; omega
  have hJn_Jsum : cpJ cpNear + 1 ≤ JsumMax := by
    have h1 : cpJ cpNear ≤ cpJ (thm1NearConvParams p (2 * p.L0)) := hMonoN.2.2.1
    dsimp only [JsumMax]; omega
  have hmul100 : 100 * JsumMax * p.B2 * p.W3 = 100 * (JsumMax * p.B2 * p.W3) := by ring
  have hK_le_n' : p.K ≤ n' := Nat.le_mul_of_pos_right p.K (by omega)
  have hXdivL_lt : X / L < p.K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have h2XdivL_lt : (2 * X) / L < 2 * p.K := Nat.div_lt_of_lt_mul (by nlinarith)
  -- Helper builder for `MultiConvSizeHyp` on outer `pairs`:
  have hMakeMC : ∀ (x0 : ℕ) (pairs : List (List ℕ × List ℕ)),
      x0 ≤ n' →
      pairs.length ≤ 2 * n' →
      (∀ pr ∈ pairs,
        (∀ x ∈ pr.1, x < 2 * L) ∧ (∀ y ∈ pr.2, y < 2 * L) ∧
        pr.1.length ≤ 4 * n' + 2 ∧ pr.2.length ≤ 4 * n' + 2 ∧
        (∃ S3 : Finset (ZMod (cpW3 cp)), S3.card ≤ PrimeMTM.rho p.W3 ∧ ∀ x ∈ pr.1, ((x : ℕ) : ZMod (cpW3 cp)) ∈ S3) ∧
        (∃ S3' : Finset (ZMod (cpW3 cp)), S3'.card ≤ PrimeMTM.rho p.W3 ∧ ∀ y ∈ pr.2, ((y : ℕ) : ZMod (cpW3 cp)) ∈ S3') ∧
        (∃ S1 : Finset (ZMod (cpW1 cp)), S1.card ≤ PrimeMTM.rho p.W1 ∧ ∀ x ∈ pr.1, ((x : ℕ) : ZMod (cpW1 cp)) ∈ S1)) →
      MultiConvSizeHyp cp X L x0 pairs W (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) := by
    intro x0 pairs hx0 hK hpairs
    have hKW1_len : (natEnc ((pairs.length + 1) * p.W1 + 1)).length ≤ 3 * bitN + 4 := by
      have h1 : (pairs.length + 1) * p.W1 + 1 < 2 ^ (3 * bitN + 4) := by
        have ha : pairs.length + 1 ≤ 4 * 2 ^ bitN := by omega
        have hb : p.W1 < 2 ^ bitN := by omega
        have hc : (pairs.length + 1) * p.W1 ≤ 4 * 2 ^ bitN * 2 ^ bitN := Nat.mul_le_mul ha (le_of_lt hb)
        have hd : 2 ^ (3 * bitN + 4) = 16 * (2 ^ bitN * 2 ^ bitN) * 2 ^ bitN := by
          rw [pow_add, show 3 * bitN = bitN + bitN + bitN by ring, pow_add, pow_add]; ring
        have he : 1 ≤ 2 ^ bitN := Nat.one_le_two_pow
        have hsq : 2 ^ bitN * 2 ^ bitN ≤ (2 ^ bitN * 2 ^ bitN) * 2 ^ bitN := Nat.le_mul_of_pos_right _ he
        have hsq1 : 1 ≤ 2 ^ bitN * 2 ^ bitN := Nat.mul_pos he he
        linarith only [hc, hd, hsq, hsq1]
      rw [natEnc_length, Nat.size_le]; exact h1
    have hA_len := thm1_natEnc_A_le p hn'_pos
    refine ⟨hW1, hQ, hB1, hB2, hP_ge1, hPJ, by rw [hB_cp_eq']; omega,
      by dsimp only [cp, thm1OuterConvParams, cpS]; exact le_max_left _ _, hBJ,
      by rw [hW3_cp]; exact hW3_L, ?_,
      hBig _ (by omega), hBig _ (by omega), hBig _ (by omega),
      by rw [hW3_cp]; exact hBig _ (by omega),
      by rw [hW3_cp]; exact hBig _ (by
        have h1 : p.B2 * p.W3 ≤ JsumMax * p.B2 * p.W3 := by
          have : 1 ≤ JsumMax := by dsimp only [JsumMax]; omega
          calc p.B2 * p.W3 = 1 * p.B2 * p.W3 := by ring
            _ ≤ JsumMax * p.B2 * p.W3 := Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 this)
        change cpB2 cp * p.W3 ≤ _
        have : cpB2 cp = p.B2 := rfl
        rw [this, hmul100]; omega),
      hBig _ (by omega),
      by exact hBig _ (by
        have h1 : (cpJ cp + 1) * p.B2 ≤ JsumMax * p.B2 * p.W3 :=
          le_trans (Nat.mul_le_mul_right p.B2 hJ_Jsum) (Nat.le_mul_of_pos_right _ hW3)
        have hB2_cp : cpB2 cp = p.B2 := rfl
        rw [hB2_cp, hmul100]; omega),
      by rw [hW3_cp]; exact hBig _ (by
        have h1 : cpJ cp * (p.B2 * p.W3) ≤ JsumMax * p.B2 * p.W3 := by
          have : cpJ cp * (p.B2 * p.W3) = cpJ cp * p.B2 * p.W3 := by ring
          rw [this]; exact Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 (by omega))
        have h2 : (p.B2 + p.B2) * p.W3 ≤ 2 * (JsumMax * p.B2 * p.W3) := by
          have : (p.B2 + p.B2) * p.W3 = 2 * (1 * p.B2 * p.W3) := by ring
          rw [this]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 (by dsimp only [JsumMax]; omega)))
        have hB2_cp : cpB2 cp = p.B2 := rfl
        have hQ_cp : cpQ cp = p.Q := rfl
        have hW1_cp : cpW1 cp = p.W1 := rfl
        rw [hB2_cp, hQ_cp, hW1_cp, show 2 * p.Q * p.W1 = 2 * (p.Q * p.W1) by ring, hQW1, hmul100]
        omega),
      ?_, ?_⟩
    · change (convParamsEnc cp).length + 4 * cpB cp + 4 * cpB3 cp + cpS cp + p.B2 * p.R4 +
          6 * (natEnc ((pairs.length + 1) * p.W1 + 1)).length + 200 ≤ W
      rw [hW_eq, hB_cp_eq', hB3_cp_eq']; clear * - hEnc_cp_le hS_le hKW1_len; omega
    · intro pr hpr
      rcases hpairs pr hpr with ⟨h1, h2, hlen1, hlen2, _, _, _⟩
      have hcpW3_pos : 1 ≤ cpW3 cp := Nat.mul_pos hQ hW1
      have hsum1 := (thm1_packCoeffs_le hB2 hcpW3_pos p.R4 pr.1 0 0).2.2
      have hsum2 := (thm1_packCoeffs_le hB2 hcpW3_pos p.R4 pr.2 0 0).2.2
      have hs1_le : (natEnc ((pr.1.map fun x => 2 ^ (p.R4 * ((x / cpW3 cp) % p.B2))).sum)).length ≤ bitN + p.B2 * p.R4 + 4 :=
        le_trans (natEnc_length_mono (le_trans hsum1 (Nat.mul_le_mul_right _ hlen1))) hA_len
      have hs2_le : (natEnc ((pr.2.map fun y => 2 ^ (p.R4 * ((y / cpW3 cp) % p.B2))).sum)).length ≤ bitN + p.B2 * p.R4 + 4 :=
        le_trans (natEnc_length_mono (le_trans hsum2 (Nat.mul_le_mul_right _ hlen2))) hA_len
      have hl1_le : (natEnc pr.1.length).length ≤ bitN + p.B2 * p.R4 + 4 :=
        le_trans (natEnc_length_mono (le_trans hlen1 (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))) hA_len
      have hl2_le : (natEnc pr.2.length).length ≤ bitN + p.B2 * p.R4 + 4 :=
        le_trans (natEnc_length_mono (le_trans hlen2 (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))) hA_len
      have hB2_cp : cpB2 cp = p.B2 := rfl
      have hR4_cp : cpR4 cp = p.R4 := rfl
      refine ⟨fun x hx => ⟨hBig x (by have := h1 x hx; clear * - this hL_le_n'; omega), lt_of_lt_of_le (h1 x hx) hPrec.h2L_le_cap⟩,
              fun y hy => ⟨hBig y (by have := h2 y hy; clear * - this hL_le_n'; omega), lt_of_lt_of_le (h2 y hy) hPrec.h2L_le_cap⟩,
              by rw [hB2_cp, hR4_cp, hW_eq, hB_cp_eq']; clear * - hs1_le; omega,
              by rw [hB2_cp, hR4_cp, hW_eq, hB_cp_eq']; clear * - hs2_le; omega,
              by rw [hW_eq, hB_cp_eq']; clear * - hl1_le; omega,
              by rw [hW_eq, hB_cp_eq']; clear * - hl2_le; omega⟩
    · intro pr hpr isW
      rcases hpairs pr hpr with ⟨h1, h2, _, _, ⟨S3, hS3c, hS3m⟩, ⟨S3', hS3'c, hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
      dsimp only [stage1PairFastFn]
      refine ⟨le_trans (stage1HalfFastFn_tags_card_le_of_zmod cp true isW (omegaOfCp cp) pr.1 S3 hW1 hQ hP_ge1 hPJ
                (fun x hx => lt_of_lt_of_le (h1 x hx) hPrec.h2L_le_cap) hS3m) hS3c,
              le_trans (stage1HalfFastFn_tags_card_le_of_zmod cp false isW (omegaOfCp cp) pr.2 S3' hW1 hQ hP_ge1 hPJ
                (fun y hy => lt_of_lt_of_le (h2 y hy) hPrec.h2L_le_cap) hS3'm) hS3'c,
              le_trans (stage2PackUTags_card_le_of_zmod cp isW (omegaOfCp cp) pr.1 S1 hW1 hQ hP_ge1 hPJ
                (fun x hx => lt_of_lt_of_le (h1 x hx) hPrec.h2L_le_cap) hS1m) hS1c⟩
  have hcpW3_eq : cpW3 cp = p.W3 := hQW1
  have hcpW3_sq : Squarefree (cpW3 cp) := by rw [hcpW3_eq]; exact hW3_sq
  have hcpW3_odd : Odd (cpW3 cp) := by rw [hcpW3_eq]; exact hW3_odd
  have hcpW1_sq : Squarefree (cpW1 cp) := hW1_sq
  have hcpW1_odd : Odd (cpW1 cp) := hW1_odd
  refine ⟨rfl, rfl, rfl, rfl, rfl, hL_ge2, hL_ev, hW1, hB1, hB2, hW1_L,
    by dsimp only [e, thm1NearE]; exact le_max_left _ _, by dsimp only [thm1WorkW]; omega,
    hcp_W, hcpNear_W, hBig _ (by clear * - hXL_le; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- higherPowerTriples element width
    intro x hx
    have hlt := genHigherPowerTriplesFromPrimes_lt n' (Model.primesUpTo (Nat.sqrt n')) x hx
    exact hBig x (by clear * - hlt; omega)
  · -- H1 interior
    intro _
    refine hMakeMC (X - L) _ (by clear * - hXL_le; omega) (by simp [h12InteriorPairs]; omega) ?_
    intro pr hpr
    rcases List.mem_map.mp hpr with ⟨i, hi, rfl⟩
    have hi_lt : i < X / L := List.mem_range.mp hi
    have h1 : (i + 1) * L ≤ X := le_trans (Nat.mul_le_mul_right L hi_lt) (Nat.div_mul_le_self X L)
    have hhi1 : (i + 1) * L ≤ n' := by clear * - h1 hXL_le; omega
    have hhi2 : X + L - i * L ≤ n' := by clear * - hXL_le; omega
    have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cp) (lo := i * L) (hi := (i + 1) * L) hcpW3_sq hcpW3_odd
    have ⟨S3', hS3'c, hS3'm⟩ := scaledSquaresShiftedTight_zmod_subset (U := cpW3 cp) (c := 4) (lo := X - (i + 1) * L) (hi := X + L - i * L) (by decide) hcpW3_sq hcpW3_odd
    have ⟨S1, hS1c, hS1m⟩ := oddSquaresShifted_zmod_subset (U := cpW1 cp) (lo := i * L) (hi := (i + 1) * L) hcpW1_sq hcpW1_odd
    have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    have hS3'c' : S3'.card ≤ PrimeMTM.rho p.W3 := le_trans hS3'c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    refine ⟨fun x hx => by rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨_, _, _, hhi, rfl⟩; have : (i + 1) * L = i * L + L := (by ring); clear * - hhi this hL_ge2; omega,
            fun y hy => by rw [scaledSquaresShiftedTight_eq (by decide)] at hy; rcases (scaledSquaresShifted_mem_iff (by decide) _ _ y).mp hy with ⟨_, _, _, hhi, rfl⟩; have : (i + 1) * L = i * L + L := (by ring); clear * - hhi h1 this hL_ge2; omega,
            le_trans (oddSquaresShifted_length_le_hi _ _) (by clear * - hhi1; omega),
            le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by clear * - hhi2; omega),
            ⟨S3, hS3c', hS3m⟩, ⟨S3', hS3'c', hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
  · -- H1 boundary
    have hdiv_le : (X / L) * L ≤ X := Nat.div_mul_le_self X L
    have hhi_rem : X + L - (X / L) * L < 2 * L := by
      have hmod := Nat.div_add_mod X L
      rw [mul_comm L (X / L)] at hmod
      have hlt := Nat.mod_lt X (by omega : 0 < L)
      clear * - hmod hlt; omega
    refine hMakeMC ((X / L) * L) _ (by clear * - hdiv_le hXL_le; omega) (by simp [h12BoundaryPair]; omega) ?_
    intro pr hpr; simp only [h12BoundaryPair, List.mem_singleton] at hpr; subst hpr
    have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cp) (lo := (X / L) * L) (hi := X + L) hcpW3_sq hcpW3_odd
    have ⟨S3', hS3'c, hS3'm⟩ := scaledSquaresShiftedTight_zmod_subset (U := cpW3 cp) (c := 4) (lo := 0) (hi := X + L - (X / L) * L) (by decide) hcpW3_sq hcpW3_odd
    have ⟨S1, hS1c, hS1m⟩ := oddSquaresShifted_zmod_subset (U := cpW1 cp) (lo := (X / L) * L) (hi := X + L) hcpW1_sq hcpW1_odd
    have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    have hS3'c' : S3'.card ≤ PrimeMTM.rho p.W3 := le_trans hS3'c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    refine ⟨fun x hx => by rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨_, _, _, hhi, rfl⟩; clear * - hhi hhi_rem; omega,
            fun y hy => by rw [scaledSquaresShiftedTight_eq (by decide)] at hy; rcases (scaledSquaresShifted_mem_iff (by decide) _ _ y).mp hy with ⟨_, _, _, hhi, rfl⟩; clear * - hhi hhi_rem; omega,
            le_trans (oddSquaresShifted_length_le_hi _ _) (by clear * - hXL_le; omega),
            le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by clear * - hXL_le; omega),
            ⟨S3, hS3c', hS3m⟩, ⟨S3', hS3'c', hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
  · -- H2 interior
    intro _
    refine hMakeMC (X - L) _ (by clear * - hXL_le; omega) (by simp [h12InteriorPairs]; omega) ?_
    intro pr hpr
    rcases List.mem_map.mp hpr with ⟨i, hi, rfl⟩
    have hi_lt : i < X / L := List.mem_range.mp hi
    have h1 : (i + 1) * L ≤ X := le_trans (Nat.mul_le_mul_right L hi_lt) (Nat.div_mul_le_self X L)
    have hhi1 : (i + 1) * L ≤ n' := by clear * - h1 hXL_le; omega
    have hhi2 : X + L - i * L ≤ n' := by clear * - hXL_le; omega
    have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cp) (lo := i * L) (hi := (i + 1) * L) hcpW3_sq hcpW3_odd
    have ⟨S3', hS3'c, hS3'm⟩ := scaledSquaresShiftedTight_zmod_subset (U := cpW3 cp) (c := 2) (lo := X - (i + 1) * L) (hi := X + L - i * L) (by decide) hcpW3_sq hcpW3_odd
    have ⟨S1, hS1c, hS1m⟩ := oddSquaresShifted_zmod_subset (U := cpW1 cp) (lo := i * L) (hi := (i + 1) * L) hcpW1_sq hcpW1_odd
    have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    have hS3'c' : S3'.card ≤ PrimeMTM.rho p.W3 := le_trans hS3'c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    refine ⟨fun x hx => by rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨_, _, _, hhi, rfl⟩; have : (i + 1) * L = i * L + L := (by ring); clear * - hhi this hL_ge2; omega,
            fun y hy => by rw [scaledSquaresShiftedTight_eq (by decide)] at hy; rcases (scaledSquaresShifted_mem_iff (by decide) _ _ y).mp hy with ⟨_, _, _, hhi, rfl⟩; have : (i + 1) * L = i * L + L := (by ring); clear * - hhi h1 this hL_ge2; omega,
            le_trans (oddSquaresShifted_length_le_hi _ _) (by clear * - hhi1; omega),
            le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by clear * - hhi2; omega),
            ⟨S3, hS3c', hS3m⟩, ⟨S3', hS3'c', hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
  · -- H2 boundary
    have hdiv_le : (X / L) * L ≤ X := Nat.div_mul_le_self X L
    have hhi_rem : X + L - (X / L) * L < 2 * L := by
      have hmod := Nat.div_add_mod X L
      rw [mul_comm L (X / L)] at hmod
      have hlt := Nat.mod_lt X (by omega : 0 < L)
      clear * - hmod hlt; omega
    refine hMakeMC ((X / L) * L) _ (by clear * - hdiv_le hXL_le; omega) (by simp [h12BoundaryPair]; omega) ?_
    intro pr hpr; simp only [h12BoundaryPair, List.mem_singleton] at hpr; subst hpr
    have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cp) (lo := (X / L) * L) (hi := X + L) hcpW3_sq hcpW3_odd
    have ⟨S3', hS3'c, hS3'm⟩ := scaledSquaresShiftedTight_zmod_subset (U := cpW3 cp) (c := 2) (lo := 0) (hi := X + L - (X / L) * L) (by decide) hcpW3_sq hcpW3_odd
    have ⟨S1, hS1c, hS1m⟩ := oddSquaresShifted_zmod_subset (U := cpW1 cp) (lo := (X / L) * L) (hi := X + L) hcpW1_sq hcpW1_odd
    have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    have hS3'c' : S3'.card ≤ PrimeMTM.rho p.W3 := le_trans hS3'c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    refine ⟨fun x hx => by rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨_, _, _, hhi, rfl⟩; clear * - hhi hhi_rem; omega,
            fun y hy => by rw [scaledSquaresShiftedTight_eq (by decide)] at hy; rcases (scaledSquaresShifted_mem_iff (by decide) _ _ y).mp hy with ⟨_, _, _, hhi, rfl⟩; clear * - hhi hhi_rem; omega,
            le_trans (oddSquaresShifted_length_le_hi _ _) (by clear * - hXL_le; omega),
            le_trans (scaledSquaresShiftedTight_length_le_hi _ _ _) (by clear * - hXL_le; omega),
            ⟨S3, hS3c', hS3m⟩, ⟨S3', hS3'c', hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
  · -- H3 off-diagonal
    intro _
    refine hMakeMC (X - L / 2) _ (by clear * - hXL_le; omega) (by simp only [h3OffDiagPairs, List.length_map, List.length_range]; (split_ifs; omega)) ?_
    intro pr hpr
    rcases List.mem_map.mp hpr with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have hj_lt : j < (2 * X) / L := by (split_ifs at hj; omega)
    have h2X_div : ((2 * X) / L) * L ≤ 2 * X := Nat.div_mul_le_self (2 * X) L
    have hhi1 : X + (j + 3) * (L / 2) ≤ 4 * n' := by
      have h1 : (j + 3) * (L / 2) ≤ ((2 * X) / L + 2) * L := by
        calc (j + 3) * (L / 2) ≤ ((2 * X) / L + 2) * (L / 2) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ ((2 * X) / L + 2) * L := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      have h2 : ((2 * X) / L + 2) * L = ((2 * X) / L) * L + 2 * L := by ring
      clear * - h1 h2 h2X_div hXL_le; omega
    have hhi2 : (j + 1) * L ≤ 4 * n' := by
      have h1 : (j + 1) * L ≤ ((2 * X) / L) * L := Nat.mul_le_mul_right L hj_lt
      clear * - h1 h2X_div hXL_le; omega
    have hhi2_ev : 2 ∣ (j + 1) * L := dvd_mul_of_dvd_right hL_ev (j + 1)
    have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cp) (lo := X + j * (L / 2)) (hi := X + (j + 3) * (L / 2)) hcpW3_sq hcpW3_odd
    have ⟨S3', hS3'c, hS3'm⟩ := h3ReversedSquares_zmod_subset (U := cpW3 cp) (lo := j * L) (hi := (j + 1) * L) hhi2_ev hcpW3_sq hcpW3_odd
    have ⟨S1, hS1c, hS1m⟩ := oddSquaresShifted_zmod_subset (U := cpW1 cp) (lo := X + j * (L / 2)) (hi := X + (j + 3) * (L / 2)) hcpW1_sq hcpW1_odd
    have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    have hS3'c' : S3'.card ≤ PrimeMTM.rho p.W3 := le_trans hS3'c (le_of_eq (congrArg PrimeMTM.rho hcpW3_eq))
    refine ⟨fun x hx => by
              rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨_, _, _, hhi, rfl⟩
              have : (j + 3) * (L / 2) = j * (L / 2) + 3 * (L / 2) := by ring
              omega,
            fun y hy => by
              rcases (h3ReversedSquares_mem_iff hhi2_ev y).mp hy with ⟨b, _, hlo, hhi, rfl⟩
              have h1 : (j + 1) * L = j * L + L := by ring
              omega,
            le_trans (oddSquaresShifted_length_le_hi _ _) (by clear * - hhi1; omega),
            le_trans (h3ReversedSquares_length_le_hi _ _) (by clear * - hhi2; omega),
            ⟨S3, hS3c', hS3m⟩, ⟨S3', hS3'c', hS3'm⟩, ⟨S1, hS1c, hS1m⟩⟩
  · -- H3DyadicSizeHyp
    set yI := (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L
    have hyI_ev : 2 ∣ yI := dvd_mul_of_dvd_right hL_ev _
    have hL2_ev : 2 ∣ L2 := dvd_trans (dvd_mul_right 2 (cpW3 cpNear)) hPrec.h2W3L2
    have hW1_L2 : 2 * cpW1 cpNear ∣ L2 := by
      have h1 : cpW1 cpNear ∣ cpW3 cpNear := dvd_mul_left _ _
      exact dvd_trans (Nat.mul_dvd_mul_left 2 h1) hPrec.h2W3L2
    have hW3_L2 : cpW3 cpNear ∣ L2 := dvd_trans (dvd_mul_left _ 2) hPrec.h2W3L2
    have hyI_le : yI ≤ 2 * X := by
      dsimp only [yI]; split_ifs
      · exact le_trans (Nat.mul_le_mul_right L (Nat.sub_le _ 1)) (Nat.div_mul_le_self (2 * X) L)
      · simp
    have hShift_le : X ≤ yI / 2 + L := by
      by_cases hcond : 2 * L ≤ 2 * X
      · dsimp only [yI]; simp only [hcond, ↓reduceIte]
        have hq : 2 ≤ (2 * X) / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hmod := Nat.div_add_mod (2 * X) L
        have hlt := Nat.mod_lt (2 * X) (by omega : 0 < L)
        have h1 : 2 * X < ((2 * X) / L + 1) * L := by
          have : ((2 * X) / L + 1) * L = L * ((2 * X) / L) + L := by ring
          omega
        have h2 : ((2 * X) / L - 1) * L + 2 * L = ((2 * X) / L + 1) * L := by
          have hsub : (2 * X) / L - 1 + 2 = (2 * X) / L + 1 := by omega
          have : ((2 * X) / L - 1) * L + 2 * L = ((2 * X) / L - 1 + 2) * L := by ring
          rw [this, hsub]
        have hev : 2 ∣ ((2 * X) / L - 1) * L := dvd_mul_of_dvd_right hL_ev _
        omega
      · dsimp only [yI]; simp only [hcond, ↓reduceIte, zero_mul, Nat.zero_div, zero_add]; omega
    have h2eL2_le' : 2 ^ e * L2 ≤ 16 * L := hL2b.2.1
    have hL2_le' : L2 ≤ 2 * L := hL2b.2.2
    have he_pow' : 2 ^ e ≤ n' := he_pow
    have h2e_len : (natEnc (2 ^ e)).length ≤ bitN + 2 :=
      le_trans (natEnc_length_mono he_pow') (by dsimp only [n', bitN, thm1ConvBitN]; omega)
    have hA_len := thm1_natEnc_A_le p hn'_pos
    refine ⟨hW1, hQ, hB1, hB2, by rw [hB3_cpN_eq']; clear * -; omega,
      hPrec.hP_near, hPrec.hPJ_near, by rw [hB_cpN_eq']; clear * -; omega,
      by dsimp only [cpNear, thm1NearConvParams, cpS]; exact le_max_left _ _, hBJ_near,
      hPrec.he, hyI_ev, hL2_ev, hW1_L2, hW3_L2,
      by rw [hW3_cpN]; exact hW3_L,
      hPrec.hL2_eq, hShift_le, ?_,
      hBig _ (by clear * - hXL_le hL_le_n'; omega), hBig _ (by clear * - hL_le_n'; omega), hBig _ (by clear * - hyI_le hXL_le; omega),
      hBig _ (by change e ≤ _; have h1 : e < 2 ^ e := Nat.lt_two_pow_self; clear * - h1 he_pow'; omega),
      hBig _ (by change L2 ≤ _; clear * - hL2_le' hL_le_n'; omega), hBig _ (by change 2 * L2 ≤ _; clear * - hL2_le' hL_le_n'; omega),
      hBig _ (by change yI + 2 ^ e * L2 ≤ _; clear * - hyI_le hXL_le h2eL2_le' hL_le_n'; omega),
      hBig _ (by clear * - hXL_le hL_le_n'; omega),
      by rw [hW3_cpN]; exact hBig _ (by clear * - hW3_le_n'; omega),
      by rw [hW3_cpN]; exact hBig _ (by
        have h1 : p.B2 * p.W3 ≤ JsumMax * p.B2 * p.W3 := by
          have : 1 ≤ JsumMax := by dsimp only [JsumMax]; omega
          calc p.B2 * p.W3 = 1 * p.B2 * p.W3 := by ring
            _ ≤ JsumMax * p.B2 * p.W3 := Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 this)
        have hB2_eq : cpB2 cpNear = p.B2 := rfl
        rw [hB2_eq, hmul100]; clear * - h1; omega),
      hBig _ (by clear * - hJn_le' hXL_le hL_le_n'; omega),
      by exact hBig _ (by
        have h1 : (cpJ cpNear + 1) * p.B2 ≤ JsumMax * p.B2 * p.W3 :=
          le_trans (Nat.mul_le_mul_right p.B2 hJn_Jsum) (Nat.le_mul_of_pos_right _ hW3)
        change (cpJ cpNear + 1) * cpB2 cpNear + 1 ≤ _
        have hB2_eq : cpB2 cpNear = p.B2 := rfl
        rw [hB2_eq, hmul100]; clear * - h1; omega),
      by rw [hW3_cpN]; exact hBig _ (by
        have h1 : cpJ cpNear * (p.B2 * p.W3) ≤ JsumMax * p.B2 * p.W3 := by
          have : cpJ cpNear * (p.B2 * p.W3) = cpJ cpNear * p.B2 * p.W3 := by ring
          rw [this]; exact Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 (by omega))
        have h2 : (p.B2 + p.B2) * p.W3 ≤ 2 * (JsumMax * p.B2 * p.W3) := by
          have : (p.B2 + p.B2) * p.W3 = 2 * (1 * p.B2 * p.W3) := by ring
          rw [this]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p.W3 (Nat.mul_le_mul_right p.B2 (by dsimp only [JsumMax]; omega)))
        have h3 : (yI + 2 * 2 ^ e * L2) / 2 ≤ yI + 2 ^ e * L2 := by
          have h2a : 2 * 2 ^ e * L2 = 2 * (2 ^ e * L2) := by ring
          rw [h2a]; clear * -; omega
        have hB2_eq : cpB2 cpNear = p.B2 := rfl
        have hQ_eq : cpQ cpNear = p.Q := rfl
        have hW1_eq : cpW1 cpNear = p.W1 := rfl
        change (yI + 2 * 2 ^ e * L2) / 2 + 2 * cpQ cpNear * cpW1 cpNear +
            cpJ cpNear * (cpB2 cpNear * p.W3) + (cpB2 cpNear + cpB2 cpNear) * p.W3 ≤ _
        rw [hB2_eq, hQ_eq, hW1_eq, show 2 * p.Q * p.W1 = 2 * (p.Q * p.W1) by ring, hQW1, hmul100]
        clear * - h1 h2 h3 hyI_le h2eL2_le' hXL_le hL_le_n' hW3_le_n'; omega),
      ?_, ?_⟩
    · change (convParamsEnc cpNear).length + 4 * cpB cpNear + 4 * cpB3 cpNear + cpS cpNear +
          p.B2 * p.R4 + (natEnc (2 ^ e)).length + 200 ≤ W
      rw [hW_eq, hB_cpN_eq', hB3_cpN_eq']; clear * - hEnc_cpN_le hSn_le h2e_len; omega
    · -- hblk
      intro isX isW σ hσ
      have hcpNW3 : cpW3 cpNear = p.W3 := hQW1
      have hcpNW3_sq : Squarefree (cpW3 cpNear) := by rw [hcpNW3]; exact hW3_sq
      have hcpNW3_odd : Odd (cpW3 cpNear) := by rw [hcpNW3]; exact hW3_odd
      cases isX
      · simp only [Bool.false_eq_true, ↓reduceIte]
        set xs := h3ReversedSquares (yI + σ * L2) (yI + (σ + 1) * L2)
        have hhi_ev : 2 ∣ yI + (σ + 1) * L2 := dvd_add hyI_ev (dvd_mul_of_dvd_right hL2_ev _)
        have hhi_le : yI + (σ + 1) * L2 ≤ 2 * n' + 16 * L := by
          have hmul : (σ + 1) * L2 ≤ 2 ^ e * L2 := Nat.mul_le_mul_right L2 hσ
          clear * - hmul h2eL2_le' hyI_le hXL_le; omega
        have hlen : xs.length ≤ 4 * n' + 2 := by
          have h1 : xs.length ≤ Nat.sqrt ((yI + (σ + 1) * L2) / 4) - Nat.sqrt ((yI + σ * L2) / 4) + 2 :=
            h3ReversedSquares_length_le (yI + σ * L2) (yI + (σ + 1) * L2)
          have h5 : (yI + (σ + 1) * L2) / 4 ≤ 5 * n' := by clear * - hhi_le hL_le_n'; omega
          have h2 : Nat.sqrt ((yI + (σ + 1) * L2) / 4) ≤ 4 * n' :=
            le_trans (Nat.sqrt_le_sqrt h5) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by clear * - hn'_pos; nlinarith only [hn'_pos])))
          clear * - h1 h2; omega
        have hxs_lt : ∀ x ∈ xs, x < cpP cpNear * cpB2 cpNear * cpW3 cpNear := by
          intro x hx; rw [← hPrec.hL2_eq]
          rcases (h3ReversedSquares_mem_iff hhi_ev x).mp hx with ⟨b, _, hlo, hhi, rfl⟩
          have hadd : yI + (σ + 1) * L2 = (yI + σ * L2) + L2 := by ring
          change (yI + (σ + 1) * L2) / 2 - 2 * b ^ 2 < L2
          clear * - hlo hhi hadd; omega
        have ⟨S3, hS3c, hS3m⟩ := h3ReversedSquares_zmod_subset (U := cpW3 cpNear)
          (lo := yI + σ * L2) (hi := yI + (σ + 1) * L2) hhi_ev hcpNW3_sq hcpNW3_odd
        have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpNW3))
        refine ⟨?_, le_trans (stage1HalfFastFn_tags_card_le_of_zmod cpNear false isW (omegaOfCp cpNear) xs S3
          hW1 hQ hPrec.hP_near hPrec.hPJ_near hxs_lt hS3m) hS3c'⟩
        have hcpNW3_pos : 1 ≤ cpW3 cpNear := Nat.mul_pos hQ hW1
        have hsum_le := (thm1_packCoeffs_le hB2 hcpNW3_pos p.R4 xs 0 0).2.2
        have hval_le : (if isW then (xs.map fun x => 2 ^ (p.R4 * ((x / cpW3 cpNear) % p.B2))).sum else xs.length) ≤
            (4 * n' + 2) * 2 ^ (p.B2 * p.R4) := by
          cases isW
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact le_trans hlen (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
          · simp only [↓reduceIte]
            exact le_trans hsum_le (Nat.mul_le_mul_right _ hlen)
        have hnl := le_trans (natEnc_length_mono hval_le) hA_len
        have hB_t : cpB (thm1NearConvParams p L) = cpB cpNear := rfl
        have hW_t : thm1WorkW p = W := rfl
        have hB2_t : cpB2 (thm1NearConvParams p L) = p.B2 := rfl
        have hR4_t : cpR4 (thm1NearConvParams p L) = p.R4 := rfl
        have hW3_t : cpW3 (thm1NearConvParams p L) = cpW3 cpNear := rfl
        rw [hB2_t, hR4_t, hW3_t, hB_t, hW_t, hW_eq, hB_cpN_eq']; clear * - hnl; omega
      · simp only [↓reduceIte]
        set xs := oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L))
        have hlen : xs.length ≤ 4 * n' + 2 :=
          le_trans (oddSquaresShifted_length_le_hi _ _)
            (by have := min_le_right (yI + (σ + 1) * L2) (2 * X + 2 * L); omega)
        have hxs_lt : ∀ x ∈ xs, x < cpP cpNear * cpB2 cpNear * cpW3 cpNear := by
          intro x hx; rw [← hPrec.hL2_eq]
          rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨a, _, hlo, hhi, rfl⟩
          have h1 : min (yI + (σ + 1) * L2) (2 * X + 2 * L) ≤ yI + (σ + 1) * L2 := min_le_left _ _
          have h2 : yI + (σ + 1) * L2 = (yI + σ * L2) + L2 := by ring
          have hhi' : a ^ 2 < yI + (σ + 1) * L2 := lt_of_lt_of_le hhi h1
          change a ^ 2 - (yI + σ * L2) < L2
          clear * - hlo hhi' h2; omega
        have ⟨S3, hS3c, hS3m⟩ := oddSquaresShifted_zmod_subset (U := cpW3 cpNear)
          (lo := yI + σ * L2) (hi := min (yI + (σ + 1) * L2) (2 * X + 2 * L)) hcpNW3_sq hcpNW3_odd
        have hS3c' : S3.card ≤ PrimeMTM.rho p.W3 := le_trans hS3c (le_of_eq (congrArg PrimeMTM.rho hcpNW3))
        refine ⟨?_, le_trans (stage1HalfFastFn_tags_card_le_of_zmod cpNear true isW (omegaOfCp cpNear) xs S3
          hW1 hQ hPrec.hP_near hPrec.hPJ_near hxs_lt hS3m) hS3c'⟩
        have hcpNW3_pos : 1 ≤ cpW3 cpNear := Nat.mul_pos hQ hW1
        have hsum_le := (thm1_packCoeffs_le hB2 hcpNW3_pos p.R4 xs 0 0).2.2
        have hval_le : (if isW then (xs.map fun x => 2 ^ (p.R4 * ((x / cpW3 cpNear) % p.B2))).sum else xs.length) ≤
            (4 * n' + 2) * 2 ^ (p.B2 * p.R4) := by
          cases isW
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact le_trans hlen (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
          · simp only [↓reduceIte]
            exact le_trans hsum_le (Nat.mul_le_mul_right _ hlen)
        have hnl := le_trans (natEnc_length_mono hval_le) hA_len
        have hB_t : cpB (thm1NearConvParams p L) = cpB cpNear := rfl
        have hW_t : thm1WorkW p = W := rfl
        have hB2_t : cpB2 (thm1NearConvParams p L) = p.B2 := rfl
        have hR4_t : cpR4 (thm1NearConvParams p L) = p.R4 := rfl
        have hW3_t : cpW3 (thm1NearConvParams p L) = cpW3 cpNear := rfl
        rw [hB2_t, hR4_t, hW3_t, hB_t, hW_t, hW_eq, hB_cpN_eq']; clear * - hnl; omega
    · -- hAlLen
      have hW1_yI : cpW1 cpNear ∣ yI := dvd_mul_of_dvd_right hW1_L _
      have hW1_L2' : cpW1 cpNear ∣ L2 := dvd_trans (dvd_mul_left _ 2) hW1_L2
      exact h3DyadicStage1Fn_alphas_card_le_rhoW1 cpNear X L yI e L2 (omegaOfCp cpNear)
        hW1 hQ hPrec.hP_near hPrec.hPJ_near hW1_sq hW1_odd hW1_yI hW1_L2' hPrec.hL2_eq

/-! ## Section 5: Short-Interval Prime Count & Eventual Validity (`eventually_thm1Params_basic`) -/

/-- **Short-Interval Prime Count Bound:**
Every interval `[a, a + Δ)` with `Δ ≥ 10^6` contains at most `C * Δ / log Δ` primes
(combining `NumberTheory.short_interval_sifted_le` for primes `> Δ` and `NumberTheory.chebyshev_primeCounting_bounds`
for primes `≤ Δ`). -/
theorem primes_in_Ico_card_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a Δ : ℕ), 10 ^ 6 ≤ Δ →
      (((Finset.Ico a (a + Δ)).filter Nat.Prime).card : ℝ) ≤ C * (Δ : ℝ) / Real.log (Δ : ℝ) := by
  obtain ⟨_, _, c₂, hc₂, hpi⟩ := chebyshev_primeCounting_bounds
  refine ⟨c₂ + 4, by linarith, fun a Δ hΔ => ?_⟩
  set P := (Finset.Ico a (a + Δ)).filter Nat.Prime
  set P_le := P.filter (fun p => p ≤ Δ)
  set P_gt := P.filter (fun p => ¬ (p ≤ Δ))
  have hpart : P.card = P_le.card + P_gt.card :=
    (Finset.card_filter_add_card_filter_not (s := P) (fun p => p ≤ Δ)).symm
  have hle_sub : P_le ⊆ Nat.primesLE Δ := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    exact Nat.mem_primesLE.mpr ⟨h1.2, h2.2⟩
  have hgt_sub : P_gt ⊆ (Finset.Ico a (a + Δ)).filter (fun m => Nat.Coprime m (_root_.primorial Δ)) := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    refine Finset.mem_filter.mpr ⟨h2.1, ?_⟩
    have hp_gt : Δ < p := by omega
    refine h2.2.coprime_iff_not_dvd.mpr fun hdvd => ?_
    unfold _root_.primorial at hdvd
    rw [h2.2.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨q, hq, hpdvd⟩
    have hq_f := Finset.mem_filter.mp hq
    have hq_le : q ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_f.1)
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq h2.2 hq_f.2).mp hpdvd
    omega
  have hc1 : (P_le.card : ℝ) ≤ c₂ * (Δ : ℝ) / Real.log (Δ : ℝ) := by
    have h1 : P_le.card ≤ (primesUpTo Δ).length := by
      rw [primesUpTo_length_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card hle_sub
    exact le_trans (by exact_mod_cast h1) (hpi Δ (by omega)).2
  have hc2 : (P_gt.card : ℝ) ≤ 3.2 * (Δ : ℝ) / Real.log (Δ : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hgt_sub) (short_interval_sifted_le hΔ a)
  have hlog_pos : 0 < Real.log (Δ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))
  have hcast : (P.card : ℝ) = (P_le.card : ℝ) + (P_gt.card : ℝ) := by exact_mod_cast hpart
  rw [hcast]
  have hrew : (c₂ + 4) * (Δ : ℝ) / Real.log (Δ : ℝ) =
      c₂ * (Δ : ℝ) / Real.log (Δ : ℝ) + 4 * ((Δ : ℝ) / Real.log (Δ : ℝ)) := by ring
  have hrew2 : 3.2 * (Δ : ℝ) / Real.log (Δ : ℝ) = 3.2 * ((Δ : ℝ) / Real.log (Δ : ℝ)) := by ring
  have hnn : 0 ≤ (Δ : ℝ) / Real.log (Δ : ℝ) := div_nonneg (Nat.cast_nonneg _) hlog_pos.le
  linarith only [hc1, hc2, hrew, hrew2, hnn]

set_option maxHeartbeats 1200000 in
/-- Eventual lower and upper bounds on `p.K` (`K₀`) and `p.L0`:
- `p.K ≤ log1 N / (7 * (log2 N)^6)` (and `4 ≤ p.K` eventually),
- `((p.K : ℝ))⁻¹ ≤ 2 * ((PrimeMTM.rho p.W1 : ℝ) / p.W1) * (p.R1 : ℝ)^6`,
- `N < p.K * p.L0 ≤ 2 * N`, `p.L0 ≤ 2 * N / p.K`, `N / p.K ≤ p.L0`. -/
lemma eventually_thm1_K_L0_bounds :
    ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      4 ≤ p.K ∧
      (p.K : ℝ) ≤ l1 / (7 * l2 ^ 6) ∧
      (p.W1 : ℝ) / (2 * (PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) ≤ (p.K : ℝ) ∧
      (N : ℝ) < (thm1NPrime p : ℝ) ∧ (thm1NPrime p : ℝ) ≤ 2 * (N : ℝ) ∧
      (N : ℝ) / (p.K : ℝ) ≤ (p.L0 : ℝ) ∧ (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) ∧
      2 * p.L0 ≤ N ∧
      (2 * thm1AlignUnit p + 2) * (2 * p.K * p.K) ≤ p.L0 ∧
      2 ^ thm1NearE p * thm1AlignUnit p * p.K ≤ p.L0 := by
  -- Use `computeSieveParams_rhoW1_div_le (1/4)` so `W1 / (rhoW1 * R1^6) → ∞`!
  have hrho_small := computeSieveParams_rhoW1_div_le (1 / 4 : ℝ) (by norm_num)
  have hK_grow : ∀ᶠ N : ℕ in atTop,
      (16 : ℝ) * (2 * log2 (N : ℝ)) ^ 6 ≤
        Real.exp ((Real.log 2 - 1 / 4) * (log2 (N : ℝ) / log3 (N : ℝ))) := by
    have hlog2_sub : (0.4 : ℝ) < Real.log 2 - 1 / 4 := by linarith [Real.log_two_gt_d9]
    have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    filter_upwards [tendsto_natCast_log2.eventually (eventually_ge_atTop (1000 : ℝ)),
                    tendsto_natCast_log3.eventually (eventually_ge_atTop (200 : ℝ)),
                    tendsto_natCast_log2.eventually (hlo.bound (show (0 : ℝ) < 1 / 40 by norm_num))] with N hl2 hl3 hsm
    have hl2_pos : 0 < log2 (N : ℝ) := by linarith
    have hl3_pos : 0 < log3 (N : ℝ) := by linarith
    rw [Real.norm_of_nonneg (show 0 ≤ Real.log (log2 (N : ℝ)) from hl3_pos.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hl2_pos.le _)] at hsm
    change log3 (N : ℝ) ≤ (1 / 40) * (log2 (N : ℝ)) ^ (1 / 2 : ℝ) at hsm
    -- `log3 N ≤ l2^(1/2) / 40`, so `l2 / log3 N ≥ 40 * √l2 ≥ 40 * 30 = 1200` and `0.4 * l2 / l3 ≥ 16 * √l2 ≥ 20 * l3`
    have hsq30 : (30 : ℝ) ≤ (log2 (N : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hl2_pos.le]; linarith
    have h1 : 40 * (log2 (N : ℝ)) ^ (1 / 2 : ℝ) ≤ log2 (N : ℝ) / log3 (N : ℝ) := by
      rw [le_div_iff₀ hl3_pos]
      have hmul := mul_le_mul_of_nonneg_left hsm (show 0 ≤ 40 * (log2 (N : ℝ)) ^ (1 / 2 : ℝ) by positivity)
      have hsq : (log2 (N : ℝ)) ^ (1 / 2 : ℝ) * (log2 (N : ℝ)) ^ (1 / 2 : ℝ) = log2 (N : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hl2_pos.le]
      nlinarith only [hmul, hsq]
    have h2 : 16 * (log2 (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (Real.log 2 - 1 / 4) * (log2 (N : ℝ) / log3 (N : ℝ)) := by
      nlinarith only [h1, hlog2_sub, hsq30]
    have h3 : 7 * log3 (N : ℝ) + 10 ≤ 16 * (log2 (N : ℝ)) ^ (1 / 2 : ℝ) := by
      nlinarith only [hsm, hsq30]
    have h4 : (16 : ℝ) * (2 * log2 (N : ℝ)) ^ 6 ≤ Real.exp (7 * log3 (N : ℝ) + 10) := by
      have h1024 : (1024 : ℝ) ≤ Real.exp 10 := by
        have h10 : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
        rw [← Real.exp_nat_mul] at h10; norm_num at h10; linarith only [h10]
      have he7 : Real.exp (7 * log3 (N : ℝ)) = (log2 (N : ℝ)) ^ 7 := by
        rw [show (7 : ℝ) * log3 (N : ℝ) = ((7 : ℕ) : ℝ) * Real.log (log2 (N : ℝ)) by norm_num; rfl,
          Real.exp_nat_mul, Real.exp_log hl2_pos]
      rw [Real.exp_add, he7]
      have hl2_7 : (16 : ℝ) * (2 * log2 (N : ℝ)) ^ 6 = 1024 * (log2 (N : ℝ)) ^ 6 := by ring
      rw [hl2_7]
      have h67 : (log2 (N : ℝ)) ^ 6 ≤ (log2 (N : ℝ)) ^ 7 := by
        have : (1 : ℝ) ≤ log2 (N : ℝ) := by linarith
        nlinarith [pow_nonneg hl2_pos.le 6]
      have hm := mul_le_mul h67 h1024 (by norm_num) (pow_nonneg hl2_pos.le 7)
      linarith [hm, show (log2 (N : ℝ)) ^ 6 * 1024 = 1024 * (log2 (N : ℝ)) ^ 6 by ring]
    exact le_trans h4 (Real.exp_le_exp.mpr (by linarith only [h2, h3]))
  have hN_pow : ∀ᶠ N : ℕ in atTop, (log1 (N : ℝ)) ^ 100 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 400 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlo.bound zero_lt_one),
      tendsto_natCast_log1.eventually (eventually_ge_atTop 2), eventually_ge_atTop 2] with N h1 hl1 hN2
    simp only [one_mul] at h1
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := by dsimp only [log1] at hl1; linarith
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at h1
    have hpow := pow_le_pow_left₀ hlog_nn h1 100
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 400)) 100, ← Real.rpow_mul (Nat.cast_nonneg N)] at hpow
    norm_num at hpow; exact hpow
  filter_upwards [eventually_thm2Params_basic, hrho_small, hK_grow, hN_pow] with N hbas hrho hKg hN100
  dsimp only at hbas
  rcases hbas with ⟨hN, hl1, hl2, hl3, hguard, _, _, _, _, hR1_lo, hR1_hi,
    _, _, _, _, _, hB2_hi, hW1_lo, hW1_hi, _, _, _, _, _, _, _, _, h2e_hi, _, _, hW3_N⟩
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < l1 := by linarith
  have hl2_pos : 0 < l2 := by linarith
  have hW1_pos : (0 : ℝ) < (p.W1 : ℝ) := by linarith
  have hrho_eq : p.rhoW1 = PrimeMTM.rho p.W1 := computeSieveParams_rhoW1_eq N
  have hrho_ge1 : 1 ≤ PrimeMTM.rho p.W1 := by
    unfold PrimeMTM.rho
    exact Finset.one_le_prod fun q hq => by
      have hp := (Nat.mem_primeFactors.mp hq).1; have := hp.two_le; omega
  have hrho_pos : (0 : ℝ) < (PrimeMTM.rho p.W1 : ℝ) := by exact_mod_cast hrho_ge1
  have hR1_pos : (0 : ℝ) < (p.R1 : ℝ) := by linarith
  -- Lower bound on `q_real := W1 / (rhoW1 * R1^6) ≥ 16`:
  have hq_ge16 : (16 : ℝ) ≤ (p.W1 : ℝ) / ((PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) := by
    have hrho_inv : Real.exp ((Real.log 2 - 1 / 4) * (l2 / l3)) ≤ (p.W1 : ℝ) / (PrimeMTM.rho p.W1 : ℝ) := by
      have h1 : (PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ) ≤ Real.exp (-((Real.log 2 - 1 / 4) * (l2 / l3))) := by
        simpa [log2, log3, mul_div_assoc] using hrho
      rw [Real.exp_neg] at h1
      have h2 := inv_anti₀ (div_pos hrho_pos hW1_pos) h1
      rwa [inv_inv, inv_div] at h2
    have hR1_6 : (p.R1 : ℝ) ^ 6 ≤ (2 * l2) ^ 6 := pow_le_pow_left₀ hR1_pos.le hR1_hi 6
    have hdiv_ge : (16 : ℝ) * (p.R1 : ℝ) ^ 6 ≤ (p.W1 : ℝ) / (PrimeMTM.rho p.W1 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hR1_6 (by norm_num)) (le_trans hKg hrho_inv)
    rw [le_div_iff₀ (mul_pos hrho_pos (pow_pos hR1_pos 6))]
    have := (le_div_iff₀ hrho_pos).mp hdiv_ge
    linarith [show 16 * ((PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) = 16 * (p.R1 : ℝ) ^ 6 * (PrimeMTM.rho p.W1 : ℝ) by ring]
  have hK_def : p.K = max 1 (p.W1 / (p.rhoW1 * p.R1 ^ 6)) := computeSieveParams_K_eq N
  have hden_pos : 0 < p.rhoW1 * p.R1 ^ 6 := by
    rw [hrho_eq]; exact Nat.mul_pos hrho_ge1 (pow_pos (by exact_mod_cast hR1_pos) 6)
  have hK_floor_ge : (p.W1 : ℝ) / ((PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) - 1 ≤
      ((p.W1 / (p.rhoW1 * p.R1 ^ 6) : ℕ) : ℝ) := by
    have hmod := Nat.div_add_mod p.W1 (p.rhoW1 * p.R1 ^ 6)
    have hlt := Nat.mod_lt p.W1 hden_pos
    have hcast : (p.W1 : ℝ) < ((p.W1 / (p.rhoW1 * p.R1 ^ 6) : ℕ) : ℝ) * ((p.rhoW1 * p.R1 ^ 6 : ℕ) : ℝ) +
        ((p.rhoW1 * p.R1 ^ 6 : ℕ) : ℝ) := by
      have : p.W1 < (p.W1 / (p.rhoW1 * p.R1 ^ 6)) * (p.rhoW1 * p.R1 ^ 6) + (p.rhoW1 * p.R1 ^ 6) := by
        rw [mul_comm] at hmod; omega
      exact_mod_cast this
    rw [sub_le_iff_le_add]
    have hdp : (0 : ℝ) < ((PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) := by positivity
    rw [div_le_iff₀ hdp]
    rw [hrho_eq] at hcast
    push_cast at hcast
    have hrew : (((p.W1 / (PrimeMTM.rho p.W1 * p.R1 ^ 6) : ℕ) : ℝ) + 1) * ((PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) =
        ((p.W1 / (PrimeMTM.rho p.W1 * p.R1 ^ 6) : ℕ) : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) +
        (PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6 := by ring
    rw [hrho_eq]; linarith only [hcast, hrew]
  have hK_ge15 : (15 : ℝ) ≤ (p.K : ℝ) := by
    have h1 : (p.W1 / (p.rhoW1 * p.R1 ^ 6) : ℕ) ≤ p.K := by rw [hK_def]; exact le_max_right _ _
    have h2 : ((p.W1 / (p.rhoW1 * p.R1 ^ 6) : ℕ) : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast h1
    linarith
  have hK4 : 4 ≤ p.K := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (p.K : ℝ))
  have hK_eq_div : p.K = p.W1 / (p.rhoW1 * p.R1 ^ 6) := by
    rw [hK_def]; exact max_eq_right (by
      have : (15 : ℝ) ≤ ((p.W1 / (p.rhoW1 * p.R1 ^ 6) : ℕ) : ℝ) := by linarith
      exact_mod_cast (by linarith : (1 : ℝ) ≤ ((p.W1 / (p.rhoW1 * p.R1 ^ 6) : ℕ) : ℝ)))
  have hK_lo : (p.W1 : ℝ) / (2 * (PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) ≤ (p.K : ℝ) := by
    rw [hK_eq_div]
    have hrew : (p.W1 : ℝ) / (2 * (PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) =
        ((p.W1 : ℝ) / ((PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6)) / 2 := by ring
    rw [hrew]; linarith
  have hK_hi : (p.K : ℝ) ≤ l1 / (7 * l2 ^ 6) := by
    rw [hK_eq_div]
    have hdiv_le : ((p.W1 / (p.rhoW1 * p.R1 ^ 6) : ℕ) : ℝ) ≤
        (p.W1 : ℝ) / ((PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (p.W1 / (p.rhoW1 * p.R1 ^ 6)) * (p.rhoW1 * p.R1 ^ 6) ≤ p.W1 := Nat.div_mul_le_self _ _
      rw [hrho_eq] at h1 ⊢; exact_mod_cast h1
    have hR1_6_lo : l2 ^ 6 / 64 ≤ (p.R1 : ℝ) ^ 6 := by
      have h1 := pow_le_pow_left₀ (by positivity) hR1_lo 6
      have hr : (l2 / 2) ^ 6 = l2 ^ 6 / 64 := by ring
      linarith
    have hden_ge : l2 ^ 6 / 64 ≤ (PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6 := by
      have h1 : (1 : ℝ) ≤ (PrimeMTM.rho p.W1 : ℝ) := by exact_mod_cast hrho_ge1
      nlinarith only [h1, hR1_6_lo, pow_nonneg hl2_pos.le 6]
    have h2 : (p.W1 : ℝ) / ((PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) ≤ (l1 / 500) / (l2 ^ 6 / 64) :=
      div_le_div₀ (by positivity) hW1_hi (by positivity) hden_ge
    have hrew : (l1 / 500) / (l2 ^ 6 / 64) = (64 / 500) * (l1 / l2 ^ 6) := by ring
    have hrew2 : l1 / (7 * l2 ^ 6) = (1 / 7) * (l1 / l2 ^ 6) := by ring
    have hnn : 0 ≤ l1 / l2 ^ 6 := by positivity
    linarith only [hdiv_le, h2, hrew, hrew2, hnn]
  -- Bounds on `U = 2 * B₂ * W₃`, `step0 = K * U`, `L₀`, and `n' = K * L₀`
  have hU_hi : (thm1AlignUnit p : ℝ) ≤ 2 * l1 * (N : ℝ) ^ (1 / 16 : ℝ) := by
    unfold thm1AlignUnit; push_cast
    have := mul_le_mul hB2_hi hW3_N (by positivity) (by positivity)
    linarith [show 2 * (l1 * (N : ℝ) ^ (1 / 16 : ℝ)) = 2 * l1 * (N : ℝ) ^ (1 / 16 : ℝ) by ring]
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have h1 : (1 : ℝ) ≤ l2 ^ 6 := one_le_pow₀ (by linarith only [hl2])
    exact le_trans hK_hi (div_le_self hl1_pos.le (by linarith only [h1]))
  have hN14_N16 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hN12_N : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 10 := by
    have h100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 100 ≤ N by omega)
    rw [le_div_iff₀ (by norm_num), ← Real.sqrt_eq_rpow]
    have h1 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    have h2 : (10 : ℝ) ≤ Real.sqrt (N : ℝ) := by rw [Real.le_sqrt (by norm_num) hN_pos.le]; linarith only [h100]
    nlinarith only [h1, h2, Real.sqrt_nonneg (N : ℝ)]
  have hstep0_small : (p.K : ℝ) * (thm1AlignUnit p : ℝ) ≤ (N : ℝ) / 100 := by
    have h1 : (p.K : ℝ) * (thm1AlignUnit p : ℝ) ≤ 2 * l1 ^ 2 * (N : ℝ) ^ (1 / 16 : ℝ) := by
      have hm := mul_le_mul hK_le_l1 hU_hi (by positivity) (by positivity)
      linarith [show l1 * (2 * l1 * (N : ℝ) ^ (1 / 16 : ℝ)) = 2 * l1 ^ 2 * (N : ℝ) ^ (1 / 16 : ℝ) by ring]
    have h2 : 200 * l1 ^ 2 ≤ l1 ^ 100 := by
      have h23 : 200 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hl1, pow_nonneg hl1_pos.le 2]
      have h3100 : l1 ^ 3 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
      linarith only [h23, h3100]
    have h3 : 200 * l1 ^ 2 * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_trans h2 hN100) (by positivity)) hN14_N16
    linarith only [h1, h3, hN12_N, hN_pos]
  have hU_pos : 0 < thm1AlignUnit p := by
    have hg := (thm2FastGuard_eq_true_iff N p).mp hguard
    unfold thm1AlignUnit
    have hB2p : 1 ≤ p.B2 := hg.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hW3p : 1 ≤ p.W3 := hg.2.2.2.2.2.1
    positivity
  have hstep0_pos : 0 < p.K * thm1AlignUnit p := Nat.mul_pos (by omega) hU_pos
  have hn'_eq : thm1NPrime p = (p.K * thm1AlignUnit p) *
      ((N + 1 + (p.K * thm1AlignUnit p - 1)) / (p.K * thm1AlignUnit p)) := by
    unfold thm1NPrime thm1AlignUnit
    have hL0_def := computeSieveParams_L0_eq N
    dsimp only at hL0_def
    rw [hL0_def]
    have hr : 2 * p.K * p.B2 * p.W3 = p.K * (2 * p.B2 * p.W3) := by ring
    rw [hr]; ring
  have hN_lt_n' : N < thm1NPrime p := by
    rw [hn'_eq]
    have hmod := Nat.div_add_mod (N + 1 + (p.K * thm1AlignUnit p - 1)) (p.K * thm1AlignUnit p)
    have hlt := Nat.mod_lt (N + 1 + (p.K * thm1AlignUnit p - 1)) hstep0_pos
    omega
  have hn'_le_nat : thm1NPrime p ≤ N + 1 + p.K * thm1AlignUnit p := by
    rw [hn'_eq]
    have h1 : (p.K * thm1AlignUnit p) * ((N + 1 + (p.K * thm1AlignUnit p - 1)) / (p.K * thm1AlignUnit p)) ≤
        N + 1 + (p.K * thm1AlignUnit p - 1) := Nat.mul_div_le _ _
    omega
  have hn'_hi : (thm1NPrime p : ℝ) ≤ 2 * (N : ℝ) := by
    have hc : (thm1NPrime p : ℝ) ≤ (N : ℝ) + 1 + (p.K : ℝ) * (thm1AlignUnit p : ℝ) := by exact_mod_cast hn'_le_nat
    have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith only [hc, hstep0_small, hN1000]
  have hK_pos_R : (0 : ℝ) < (p.K : ℝ) := by linarith only [hK_ge15]
  have hL0_lo : (N : ℝ) / (p.K : ℝ) ≤ (p.L0 : ℝ) := by
    rw [div_le_iff₀ hK_pos_R]
    have h1 : (N : ℝ) < (p.K : ℝ) * (p.L0 : ℝ) := by exact_mod_cast hN_lt_n'
    linarith only [h1]
  have hL0_hi : (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) := by
    rw [le_div_iff₀ hK_pos_R]
    have h1 : (p.K : ℝ) * (p.L0 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn'_hi
    linarith only [h1]
  have h2L0_le_N : 2 * p.L0 ≤ N := by
    have h1 : (2 * p.L0 : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := by
      have hrew : 2 * (2 * (N : ℝ) / (p.K : ℝ)) = 4 * (N : ℝ) / (p.K : ℝ) := by ring
      linarith only [hL0_hi, hrew]
    have h2 : 4 * (N : ℝ) / (p.K : ℝ) ≤ (N : ℝ) := by
      rw [div_le_iff₀ hK_pos_R]; nlinarith only [hK_ge15, hN_pos]
    exact_mod_cast le_trans h1 h2
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hRound : (2 * thm1AlignUnit p + 2) * (2 * p.K * p.K) ≤ p.L0 := by
    have h1 : ((2 * thm1AlignUnit p + 2) * (2 * p.K * p.K) : ℝ) * (p.K : ℝ) ≤ (N : ℝ) := by
      have hU2 : (2 * thm1AlignUnit p + 2 : ℝ) ≤ 6 * l1 * (N : ℝ) ^ (1 / 16 : ℝ) := by
        have h1_le : (1 : ℝ) ≤ l1 * (N : ℝ) ^ (1 / 16 : ℝ) :=
          le_trans (by linarith only [hl1] : (1 : ℝ) ≤ l1)
            (le_mul_of_one_le_right hl1_pos.le (Real.one_le_rpow hN1_R (by norm_num : (0 : ℝ) ≤ 1 / 16)))
        linarith only [hU_hi, h1_le]
      have hK3 : (2 * (p.K : ℝ) * (p.K : ℝ)) * (p.K : ℝ) ≤ 2 * l1 ^ 3 := by
        have h3 : (p.K : ℝ) ^ 3 ≤ l1 ^ 3 := pow_le_pow_left₀ hK_pos_R.le hK_le_l1 3
        linarith only [h3, show 2 * (p.K : ℝ) * (p.K : ℝ) * (p.K : ℝ) = 2 * (p.K : ℝ) ^ 3 by ring]
      have hprod := mul_le_mul hU2 hK3 (by positivity) (by positivity)
      have h12 : 12 * l1 ^ 4 ≤ l1 ^ 100 := by
        have ha : 12 * l1 ^ 4 ≤ l1 ^ 5 := by
          have := mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ l1 by linarith only [hl1]) (pow_nonneg hl1_pos.le 4)
          linarith only [this, show l1 * l1 ^ 4 = l1 ^ 5 by ring]
        have hb : l1 ^ 5 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
        linarith only [ha, hb]
      have hfin : 12 * l1 ^ 4 * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) :=
        le_trans (le_trans (mul_le_mul_of_nonneg_right (le_trans h12 hN100) (by positivity)) hN14_N16)
          (by linarith only [hN12_N, hN_pos])
      linarith only [hprod, hfin, show 6 * l1 * (N : ℝ) ^ (1 / 16 : ℝ) * (2 * l1 ^ 3) =
        12 * l1 ^ 4 * (N : ℝ) ^ (1 / 16 : ℝ) by ring,
        show ((2 * thm1AlignUnit p + 2) * (2 * p.K * p.K) : ℝ) * (p.K : ℝ) =
        (2 * thm1AlignUnit p + 2 : ℝ) * ((2 * (p.K : ℝ) * (p.K : ℝ)) * (p.K : ℝ)) by ring]
    have h2 : ((2 * thm1AlignUnit p + 2) * (2 * p.K * p.K) : ℝ) ≤ (p.L0 : ℝ) :=
      le_trans ((le_div_iff₀ hK_pos_R).mpr h1) hL0_lo
    exact_mod_cast h2
  have h2eUK : 2 ^ thm1NearE p * thm1AlignUnit p * p.K ≤ p.L0 := by
    have h1 : ((2 ^ thm1NearE p : ℕ) : ℝ) * (thm1AlignUnit p : ℝ) * (p.K : ℝ) * (p.K : ℝ) ≤ (N : ℝ) := by
      have hh : ((2 ^ thm1NearE p : ℕ) : ℝ) ≤ 10 ^ 7 * l1 ^ 10 := by
        have hrew : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
        have h2e' : ((2 ^ thm1NearE p : ℕ) : ℝ) ≤ 8192 * (2 * l1) ^ 10 := h2e_hi
        have h10 : 0 ≤ l1 ^ 10 := pow_nonneg hl1_pos.le 10
        linarith only [h2e', hrew, h10]
      have hK2 : (p.K : ℝ) * (p.K : ℝ) ≤ l1 ^ 2 := by nlinarith only [hK_pos_R, hK_le_l1]
      have hm1 := mul_le_mul hh hU_hi (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hK2 (by positivity) (by positivity)
      have h20 : 2 * 10 ^ 7 * l1 ^ 13 ≤ l1 ^ 100 := by
        have ha : 2 * 10 ^ 7 * l1 ^ 13 ≤ l1 ^ 15 := by
          have hsq : (2 * 10 ^ 7 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hl1]
          have hm := mul_le_mul_of_nonneg_right hsq (pow_nonneg hl1_pos.le 13)
          linarith only [hm, show l1 ^ 2 * l1 ^ 13 = l1 ^ 15 by ring]
        have hb : l1 ^ 15 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
        linarith only [ha, hb]
      have hfin : 2 * 10 ^ 7 * l1 ^ 13 * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) :=
        le_trans (le_trans (mul_le_mul_of_nonneg_right (le_trans h20 hN100) (by positivity)) hN14_N16)
          (by linarith only [hN12_N, hN_pos])
      linarith only [hm2, hfin, show 10 ^ 7 * l1 ^ 10 * (2 * l1 * (N : ℝ) ^ (1 / 16 : ℝ)) * l1 ^ 2 =
        2 * 10 ^ 7 * l1 ^ 13 * (N : ℝ) ^ (1 / 16 : ℝ) by ring,
        show ((2 ^ thm1NearE p : ℕ) : ℝ) * (thm1AlignUnit p : ℝ) * (p.K : ℝ) * (p.K : ℝ) =
        ((2 ^ thm1NearE p : ℕ) : ℝ) * (thm1AlignUnit p : ℝ) * ((p.K : ℝ) * (p.K : ℝ)) by ring]
    have h2 : (((2 ^ thm1NearE p * thm1AlignUnit p * p.K : ℕ) : ℝ)) ≤ (p.L0 : ℝ) := by
      push_cast at h1 ⊢; exact le_trans ((le_div_iff₀ hK_pos_R).mpr h1) hL0_lo
    exact_mod_cast h2
  exact ⟨hK4, hK_hi, hK_lo, by exact_mod_cast hN_lt_n', hn'_hi, hL0_lo, hL0_hi, h2L0_le_N, hRound, h2eUK⟩

set_option maxHeartbeats 1200000 in
/-- **Eventual validity of `thm1FastGuard N (computeSieveParams N) = true`!** -/
theorem eventually_thm1FastGuard :
    ∀ᶠ N : ℕ in atTop, thm1FastGuard N (computeSieveParams N) = true := by
  have hN100 : ∀ᶠ N : ℕ in atTop, (log1 (N : ℝ)) ^ 100 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 400 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlo.bound zero_lt_one),
      tendsto_natCast_log1.eventually (eventually_ge_atTop 2), eventually_ge_atTop 2] with N h1 hl1 hN2
    simp only [one_mul] at h1
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := by dsimp only [log1] at hl1; linarith
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at h1
    have hpow := pow_le_pow_left₀ hlog_nn h1 100
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 400)) 100, ← Real.rpow_mul (Nat.cast_nonneg N)] at hpow
    norm_num at hpow; exact hpow
  filter_upwards [eventually_thm2Params_basic, eventually_thm1_K_L0_bounds, hN100] with N hbas hKL h100
  dsimp only at hbas hKL
  rcases hbas with ⟨hN, hl1, hl2, hl3, hguard2, _, _, hN1_lo, hN1_hi, hR1_lo, hR1_hi,
    hR2_hi, hR3_hi, hR4_hi, hB1_hi, hB2_lo, hB2_hi, hW1_lo, hW1_hi, hW2_lo, hW2_hi,
    hW3_lo, hW3_hi, _, _, _, _, h2e_hi, _, _, hW3_N⟩
  rcases hKL with ⟨hK4, hK_hi, _, hn'_lo_R, hn'_hi_R, hL0_lo_R, hL0_hi_R, h2L0_N, hRound, h2eUK⟩
  set p := computeSieveParams N
  set n' := thm1NPrime p
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  have hg2 := (thm2FastGuard_eq_true_iff N p).mp hguard2
  rcases hg2 with ⟨hN100_nat, _, hN1_1, hW1_1, hW2_2, hW3_1, hQ_1, hR1_1, hR2_2, hR3_1, hR4_1,
    hB1_1, hB2_1, _, hQW1, hB1eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB2R4, _⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hl2_pos : 0 < l2 := by linarith only [hl2]
  have hN_lt_n' : N < n' := by exact_mod_cast hn'_lo_R
  have hn'_le_2N : n' ≤ 2 * N := by exact_mod_cast hn'_hi_R
  have hU_dvd_L0 : thm1AlignUnit p ∣ p.L0 := by
    unfold thm1AlignUnit
    have hL0_def := computeSieveParams_L0_eq N
    dsimp only at hL0_def
    rw [hL0_def]; exact dvd_mul_right _ _
  have hU_pos : 1 ≤ thm1AlignUnit p := by
    unfold thm1AlignUnit; exact le_trans (by omega : 1 ≤ 2) (Nat.le_mul_of_pos_right 2 (Nat.mul_pos hB2_1 hW3_1) |>.trans (by rw [mul_assoc]))
  have hL0_ge2 : 2 ≤ p.L0 := by
    have hU2 : 2 ≤ thm1AlignUnit p := by
      unfold thm1AlignUnit
      have h1 : 1 ≤ p.B2 * p.W3 := Nat.mul_pos hB2_1 hW3_1
      have hr : 2 * p.B2 * p.W3 = 2 * (p.B2 * p.W3) := by ring
      rw [hr]; exact Nat.le_mul_of_pos_right 2 h1
    have hL0_pos : 0 < p.L0 := by
      have : 0 < p.K * p.L0 := by unfold n' thm1NPrime at hN_lt_n'; omega
      exact Nat.pos_of_mul_pos_left this
    exact le_trans hU2 (Nat.le_of_dvd hL0_pos hU_dvd_L0)
  have hN14_le_N : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) := by
    have h1 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    rwa [Real.rpow_one] at h1
  -- `W₂ ≤ n'`
  have hW2_le_n' : p.W2 ≤ n' := by
    have h1 : (p.W2 : ℝ) ≤ l1 ^ 92 := by simpa [cParam] using hW2_hi
    have h2 : l1 ^ 92 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
    exact_mod_cast le_trans (le_trans h1 h2) (le_trans h100 (le_trans hN14_le_N hn'_lo_R.le))
  -- Bit length `Lbit = (natEnc n').length + 1` bounds: `l1 ≤ Lbit * log 2` and `Lbit ≤ 4 * l1`
  set Lbit := thm1ConvBitN p
  have hn'_pos_R : (0 : ℝ) < (n' : ℝ) := lt_trans hN_pos hn'_lo_R
  have hLbit_lo : l1 ≤ (Lbit : ℝ) := by
    have h1 := log_div_log2_le_encodeNatBool_length (n := n') (by omega)
    have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hln : l1 ≤ Real.log (n' : ℝ) := Real.log_le_log hN_pos hn'_lo_R.le
    have hdiv : Real.log (n' : ℝ) ≤ Real.log (n' : ℝ) / Real.log 2 :=
      le_div_iff₀ hlog2_pos |>.mpr (by nlinarith only [hlog2_lt1, hln, hl1_pos])
    have hlen_eq : ((encodingNatBool.encode n').length : ℝ) ≤ (Lbit : ℝ) := by
      have hnat : (encodingNatBool.encode n').length ≤ Lbit := Nat.le_succ _
      exact_mod_cast hnat
    linarith only [h1, hln, hdiv, hlen_eq]
  have hLbit_hi : (Lbit : ℝ) ≤ 3 * l1 := by
    have h1 := encodeNatBool_length_le_log_div_log2_add_one (n := n') (by omega)
    have hlog2_ge : (0.5 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog_n' : Real.log (n' : ℝ) ≤ l1 + 1 := by
      have h2 := Real.log_le_log hn'_pos_R hn'_hi_R
      rw [Real.log_mul (by norm_num) hN_pos.ne'] at h2
      change Real.log (n' : ℝ) ≤ Real.log 2 + l1 at h2
      linarith only [h2, Real.log_two_lt_d9]
    have hdiv : Real.log (n' : ℝ) / Real.log 2 ≤ 2 * (l1 + 1) := by
      rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [hlog2_ge, hlog_n', hl1_pos]
    have hlen_eq : (Lbit : ℝ) = ((encodingNatBool.encode n').length : ℝ) + 1 := by
      have hnat : Lbit = (encodingNatBool.encode n').length + 1 := rfl
      exact_mod_cast hnat
    linarith only [h1, hdiv, hlen_eq, hl1]
  have hN1_le_2Lbit : p.N1hat ≤ 2 * Lbit := by
    have h1 : (p.N1hat : ℝ) ≤ 2 * (Lbit : ℝ) := by linarith only [hN1_hi, hLbit_lo]
    exact_mod_cast h1
  -- `2^e ≤ n'`
  have h2e_le_n' : 2 ^ thm1NearE p ≤ n' := by
    have h1 : ((2 ^ thm1NearE p : ℕ) : ℝ) ≤ 10 ^ 7 * l1 ^ 10 := by
      have hrew : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
      have h2e' : ((2 ^ thm1NearE p : ℕ) : ℝ) ≤ 8192 * (2 * l1) ^ 10 := h2e_hi
      have h10 : 0 ≤ l1 ^ 10 := pow_nonneg hl1_pos.le 10
      linarith only [h2e', hrew, h10]
    have h2 : 10 ^ 7 * l1 ^ 10 ≤ l1 ^ 100 := by
      have ha : 10 ^ 7 * l1 ^ 10 ≤ l1 ^ 12 := by
        have hsq : (10 ^ 7 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hl1]
        have hm := mul_le_mul_of_nonneg_right hsq (pow_nonneg hl1_pos.le 10)
        linarith only [hm, show l1 ^ 2 * l1 ^ 10 = l1 ^ 12 by ring]
      exact le_trans ha (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
    exact_mod_cast le_trans h1 (le_trans h2 (le_trans h100 (le_trans hN14_le_N hn'_lo_R.le)))
  -- Batch prime count `T = thm1BatchT p` preconditions:
  set T := thm1BatchT p
  have hT_le_n' : T ≤ n' := min_le_left _ _
  have h2L4_le_n' : 2 * Lbit + 4 ≤ n' := by
    have h1 : (2 * Lbit + 4 : ℝ) ≤ 6 * l1 + 4 := by linarith only [hLbit_hi]
    have h2 : 6 * l1 + 4 ≤ l1 ^ 100 := by
      have hsq : 6 * l1 + 4 ≤ l1 ^ 2 := by nlinarith only [hl1]
      exact le_trans hsq (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
    exact_mod_cast le_trans h1 (le_trans h2 (le_trans h100 (le_trans hN14_le_N hn'_lo_R.le)))
  have h2L4_le_T : 2 * Lbit + 4 ≤ T := le_min h2L4_le_n' (le_max_left _ _)
  have h2Δ_lt_W2 : 2 * disagreementRadius n' Lbit T + 1 < p.W2 := by
    have h2_60_le : ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) ≤ (4 * l1) ^ 60 := by
      have hlen_le : 2 ^ (natEnc p.N1hat).length ≤ 2 * p.N1hat := by
        simpa [natEnc] using (two_pow_encodeNatBool_length_le hN1_1).2
      have h1R : ((2 ^ (natEnc p.N1hat).length : ℕ) : ℝ) ≤ 4 * l1 := by
        have : ((2 ^ (natEnc p.N1hat).length : ℕ) : ℝ) ≤ 2 * (p.N1hat : ℝ) := by exact_mod_cast hlen_le
        linarith
      calc ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ)
          = (((2 ^ (natEnc p.N1hat).length : ℕ) : ℝ)) ^ 60 := by rw [mul_comm, pow_mul]; push_cast; rfl
        _ ≤ (4 * l1) ^ 60 := pow_le_pow_left₀ (by positivity) h1R 60
    have hT_ge : n' / 2 ^ (60 * (natEnc p.N1hat).length) + 1 ≤ T := by
      dsimp only [T, thm1BatchT]
      refine le_min ?_ (le_max_right _ _)
      have h2ge2 : 2 ≤ 2 ^ (60 * (natEnc p.N1hat).length) := by
        have hlen : 1 ≤ (natEnc p.N1hat).length := by rw [natEnc_length]; exact Nat.size_pos.mpr (by omega)
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (60 * (natEnc p.N1hat).length) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv_lt : n' / 2 ^ (60 * (natEnc p.N1hat).length) ≤ n' / 2 := Nat.div_le_div_left h2ge2 (by decide)
      omega
    have hΔ_le : disagreementRadius n' Lbit T ≤ 6 * (Lbit + 1) * 2 ^ (60 * (natEnc p.N1hat).length) + 2 := by
      unfold disagreementRadius
      set D := 2 ^ (60 * (natEnc p.N1hat).length)
      have hD_pos : 0 < D := Nat.one_le_two_pow
      have hmul : n' < T * D := by
        have h1 : n' < (n' / D + 1) * D := by
          have hm := Nat.div_add_mod n' D
          have hl := Nat.mod_lt n' hD_pos
          have hr : (n' / D + 1) * D = D * (n' / D) + D := by ring
          omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right D hT_ge)
      have hdiv : (6 * n' * (Lbit + 1)) / T ≤ 6 * (Lbit + 1) * D := by
        have hT_pos : 0 < T := by omega
        refine (Nat.div_le_iff_le_mul_add_pred hT_pos).mpr ?_
        have h1 : 6 * n' * (Lbit + 1) ≤ 6 * (T * D) * (Lbit + 1) :=
          Nat.mul_le_mul_right (Lbit + 1) (Nat.mul_le_mul_left 6 (le_of_lt hmul))
        have h2 : 6 * (T * D) * (Lbit + 1) = T * (6 * (Lbit + 1) * D) := by ring
        rw [h2] at h1
        exact le_trans h1 (Nat.le_add_right _ _)
      omega
    have hR : (2 * disagreementRadius n' Lbit T + 1 : ℝ) < (p.W2 : ℝ) := by
      have h1 : (disagreementRadius n' Lbit T : ℝ) ≤
          6 * ((Lbit : ℝ) + 1) * ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) + 2 := by
        exact_mod_cast hΔ_le
      have h4_60 : (4 : ℝ) ^ 60 ≤ 10 ^ 37 := by norm_num
      have hpow_eq : (4 * l1) ^ 60 = (4 : ℝ) ^ 60 * l1 ^ 60 := mul_pow _ _ _
      have hL4 : (Lbit : ℝ) + 1 ≤ 4 * l1 := by linarith
      have hprod : 6 * ((Lbit : ℝ) + 1) * ((4 : ℝ) ^ 60 * l1 ^ 60) ≤ 24 * 10 ^ 37 * l1 ^ 61 := by
        have ha : 6 * ((Lbit : ℝ) + 1) ≤ 24 * l1 := by linarith
        have hb : (4 : ℝ) ^ 60 * l1 ^ 60 ≤ 10 ^ 37 * l1 ^ 60 :=
          mul_le_mul_of_nonneg_right h4_60 (pow_nonneg hl1_pos.le 60)
        have hc := mul_le_mul ha hb (by positivity) (by positivity)
        linarith [hc, show 24 * l1 * (10 ^ 37 * l1 ^ 60) = 24 * 10 ^ 37 * l1 ^ 61 by ring]
      have h61 : (1 : ℝ) ≤ l1 ^ 61 := one_le_pow₀ (by linarith)
      have h2 : (2 * disagreementRadius n' Lbit T + 1 : ℝ) ≤ 10 ^ 40 * l1 ^ 61 := by
        have hm := mul_le_mul_of_nonneg_left (hpow_eq ▸ h2_60_le) (show (0 : ℝ) ≤ 6 * ((Lbit : ℝ) + 1) by positivity)
        linarith only [h1, hm, hprod, h61]
      have h3 : 10 ^ 40 * l1 ^ 61 < l1 ^ 91 := by
        have h30 : (10 ^ 40 : ℝ) < l1 ^ 30 := by
          calc (10 ^ 40 : ℝ) < (20000 : ℝ) ^ 30 := by norm_num
            _ ≤ l1 ^ 30 := pow_le_pow_left₀ (by norm_num) hl1 30
        have hsplit : l1 ^ 91 = l1 ^ 30 * l1 ^ 61 := by rw [← pow_add]
        rw [hsplit]; exact mul_lt_mul_of_pos_right h30 (pow_pos hl1_pos 61)
      have hW2_ge : l1 ^ 91 ≤ (p.W2 : ℝ) := by simpa [cParam] using hW2_lo
      linarith only [h2, h3, hW2_ge]
    exact_mod_cast hR
  -- `cpJ cpMax ≤ 4 * n'`, `cpJ cpNearMax ≤ 4 * n'`
  set cpMax := thm1OuterConvParams p (2 * p.L0)
  set cpNearMax := thm1NearConvParams p (2 * p.L0)
  set L2Max := thm1NearL2 p (2 * p.L0)
  have h2L0_le_n' : 2 * p.L0 ≤ n' := by omega
  have h2eU_2L0 : 2 ^ thm1NearE p * thm1AlignUnit p ≤ 2 * p.L0 := by
    have h1 : 2 ^ thm1NearE p * thm1AlignUnit p ≤ 2 ^ thm1NearE p * thm1AlignUnit p * p.K :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hL2Max_b := thm1NearL2_bounds hB2_1 hW3_1 h2eU_2L0
  have hJMax_le : cpJ cpMax ≤ 4 * n' := by
    dsimp only [cpMax, thm1OuterConvParams, cpJ, cpS]
    have hpos : 0 < p.B2 * p.W3 := Nat.mul_pos hB2_1 hW3_1
    simp only [Nat.ne_of_gt hpos, ↓reduceIte]
    set P := max 1 (2 * (2 * p.L0) / (p.B2 * p.W3))
    have hP_le_n' : P ≤ n' := by
      have h2B2W3 : 4 ≤ p.B2 * p.W3 := by
        have : 4 ≤ p.W3 := by
          have h1 : (4 : ℝ) ≤ (p.W3 : ℝ) := by
            have h2 := Real.exp_le_exp.mpr (show (2 : ℝ) ≤ 20 * l2 * l3 by nlinarith only [hl2, hl3])
            have h3 : (4 : ℝ) ≤ Real.exp 2 := by
              have hlt := Real.exp_one_gt_d9
              have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              nlinarith only [hlt, he]
            linarith only [h2, h3, hW3_lo]
          exact_mod_cast h1
        have : p.W3 ≤ p.B2 * p.W3 := Nat.le_mul_of_pos_left p.W3 hB2_1
        omega
      have hdiv : 2 * (2 * p.L0) / (p.B2 * p.W3) ≤ 4 * p.L0 / 4 := by
        have : 2 * (2 * p.L0) = 4 * p.L0 := by ring
        rw [this]; exact Nat.div_le_div_left h2B2W3 (by decide)
      dsimp only [P]; omega
    have h2P_pow : 2 ^ max 2 (natEnc (2 * P)).length ≤ max 4 (4 * P) := by
      by_cases h2 : (natEnc (2 * P)).length ≤ 2
      · rw [max_eq_left h2]; exact le_max_left _ _
      · rw [max_eq_right (by omega)]
        have hle := (two_pow_encodeNatBool_length_le (N := 2 * P) (by dsimp only [P]; omega)).2
        have hle' : 2 ^ (natEnc (2 * P)).length ≤ 4 * P := by
          have : 2 * (2 * P) = 4 * P := by ring
          rw [this] at hle; simpa [natEnc] using hle
        exact le_trans hle' (le_max_right _ _)
    omega
  have hJnMax_le : cpJ cpNearMax ≤ 4 * n' := by
    dsimp only [cpNearMax, thm1NearConvParams, cpJ, cpS]
    set P := thm1NearP p (2 * p.L0)
    have hP_pos : 1 ≤ P := by dsimp only [P, thm1NearP]; split_ifs <;> omega
    have hP_le_n' : P ≤ n' := by
      have h1 : P ≤ L2Max := by
        dsimp only [L2Max, thm1NearL2]
        have : 1 ≤ p.B2 * p.W3 := Nat.mul_pos hB2_1 hW3_1
        calc P = P * 1 := (mul_one P).symm
          _ ≤ P * (p.B2 * p.W3) := Nat.mul_le_mul_left P this
          _ = P * p.B2 * p.W3 := by ring
      have h2 : L2Max ≤ 4 * p.L0 := by have := hL2Max_b.2.2; dsimp only [L2Max]; omega
      have h4L0 : 4 * p.L0 ≤ n' := by
        have := Nat.mul_le_mul_right p.L0 hK4
        unfold n' thm1NPrime; omega
      omega
    have h2P_pow : 2 ^ max 2 (natEnc (2 * P)).length ≤ max 4 (4 * P) := by
      by_cases h2 : (natEnc (2 * P)).length ≤ 2
      · rw [max_eq_left h2]; exact le_max_left _ _
      · rw [max_eq_right (by omega)]
        have hle := (two_pow_encodeNatBool_length_le (N := 2 * P) (by omega)).2
        have hle' : 2 ^ (natEnc (2 * P)).length ≤ 4 * P := by
          have : 2 * (2 * P) = 4 * P := by ring
          rw [this] at hle; simpa [natEnc] using hle
        exact le_trans hle' (le_max_right _ _)
    omega
  have hbitN_lt : n' < 2 ^ Lbit := by
    have := TapeSubroutines.lt_two_pow_natEnc_length n'
    have hle : 2 ^ (natEnc n').length ≤ 2 ^ Lbit :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hW3_le_n' : p.W3 ≤ n' := by
    have h1 : (p.W3 : ℝ) ≤ (N : ℝ) := by
      have hN16 : (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      rw [Real.rpow_one] at hN16
      exact le_trans hW3_N hN16
    have : p.W3 ≤ N := by exact_mod_cast h1
    omega
  have hW1_le_n' : p.W1 ≤ n' := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_left p.W1 hQ_1) hW3_le_n'
  have hQ_le_n' : p.Q ≤ n' := le_trans (by rw [← hQW1]; exact Nat.le_mul_of_pos_right p.Q hW1_1) hW3_le_n'
  have hB2_le_n' : p.B2 ≤ n' := by
    have h1 : (p.B2 : ℝ) ≤ l1 := hB2_hi
    have h2 : l1 ≤ (N : ℝ) := le_trans (le_trans (le_self_pow₀ (by linarith only [hl1]) (by decide)) h100) hN14_le_N
    exact_mod_cast le_trans h1 (le_trans h2 hn'_lo_R.le)
  have hBigW : (natEnc (100 * n' + 200 * p.L0 + 100 * p.W3 + 100 * L2Max +
      100 * (cpJ cpMax + cpJ cpNearMax + 1) * p.B2 * p.W3 + 100)).length ≤ thm1WorkW p := by
    have hlt : 100 * n' + 200 * p.L0 + 100 * p.W3 + 100 * L2Max +
        100 * (cpJ cpMax + cpJ cpNearMax + 1) * p.B2 * p.W3 + 100 < 2 ^ (3 * Lbit + 20) := by
      have h1 : 100 * (cpJ cpMax + cpJ cpNearMax + 1) * p.B2 * p.W3 ≤ 900 * n' * n' * n' := by
        have ha : cpJ cpMax + cpJ cpNearMax + 1 ≤ 9 * n' := by omega
        calc 100 * (cpJ cpMax + cpJ cpNearMax + 1) * p.B2 * p.W3
            ≤ 100 * (9 * n') * n' * n' :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 ha) hB2_le_n') hW3_le_n'
          _ = 900 * n' * n' * n' := by ring
      have hL2_le_n' : L2Max ≤ n' := by
        have := hL2Max_b.2.2
        have : 4 * p.L0 ≤ n' := by unfold n' thm1NPrime; exact Nat.mul_le_mul_right p.L0 hK4
        omega
      have h2 : 100 * n' + 200 * p.L0 + 100 * p.W3 + 100 * L2Max + 100 ≤ 1000 * n' := by omega
      have h3 : 1000 * n' + 900 * n' * n' * n' < 2000 * (2 ^ Lbit) ^ 3 := by
        have hn1 : 1 ≤ n' := by omega
        have hn3 : n' ≤ n' * n' * n' := by nlinarith only [hn1]
        have hpow3 : n' * n' * n' < (2 ^ Lbit) ^ 3 := by
          have : n' ^ 3 < (2 ^ Lbit) ^ 3 := Nat.pow_lt_pow_left hbitN_lt (by decide)
          linarith only [this, show n' ^ 3 = n' * n' * n' by ring]
        linarith only [hn3, hpow3]
      have h4 : 2000 * (2 ^ Lbit) ^ 3 ≤ 2 ^ (3 * Lbit + 20) := by
        have : 2 ^ (3 * Lbit + 20) = 2 ^ 20 * (2 ^ Lbit) ^ 3 := by
          rw [pow_add, mul_comm 3 Lbit, pow_mul, mul_comm]
        rw [this]; exact Nat.mul_le_mul_right _ (by decide)
      omega
    have hsz : (natEnc (100 * n' + 200 * p.L0 + 100 * p.W3 + 100 * L2Max +
        100 * (cpJ cpMax + cpJ cpNearMax + 1) * p.B2 * p.W3 + 100)).length ≤ 3 * Lbit + 20 := by
      rw [natEnc_length, Nat.size_le]; exact hlt
    dsimp only [thm1WorkW]; omega
  have hR2_le_b : p.R2 ≤ Lbit + 2 := by
    have hR2_def : p.R2 = max 2 ((natEnc p.W1).length + 1) := computeSieveParams_R2_eq N
    have h1 : (natEnc p.W1).length ≤ Lbit := le_trans (natEnc_length_mono hW1_le_n') (Nat.le_succ _)
    omega
  have hR3_le_b : p.R3 ≤ 400 * Lbit := by
    have hR1_le : p.R1 ≤ 2 * Lbit := by
      have hl2_le_l1 : l2 ≤ l1 := by
        have h1 : l2 + 1 ≤ Real.exp l2 := Real.add_one_le_exp l2
        have h2 : Real.exp l2 = l1 := Real.exp_log hl1_pos
        linarith only [h1, h2]
      exact_mod_cast (by linarith only [hR1_hi, hl2_le_l1, hLbit_lo] : (p.R1 : ℝ) ≤ 2 * (Lbit : ℝ))
    have hR3_def : p.R3 = 135 * p.R1 := by simpa [cParam] using computeSieveParams_R3_eq N
    omega
  have hEncW : (convParamsEnc cpMax).length + (convParamsEnc cpNearMax).length + 200 ≤ thm1WorkW p := by
    have hPJ1 : cpP cpMax ≤ cpJ cpMax := by
      dsimp only [cpMax, thm1OuterConvParams, cpP, cpJ, cpS]
      set P := if p.B2 * p.W3 = 0 then 1 else max 1 (2 * (2 * p.L0) / (p.B2 * p.W3))
      have h1 : 2 * P < 2 ^ (natEnc (2 * P)).length := TapeSubroutines.lt_two_pow_natEnc_length (2 * P)
      have h2 : 2 ^ (natEnc (2 * P)).length ≤ 2 ^ max 2 (natEnc (2 * P)).length := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      omega
    have hPJ2 : cpP cpNearMax ≤ cpJ cpNearMax := by
      dsimp only [cpNearMax, thm1NearConvParams, cpP, cpJ, cpS]
      set P := thm1NearP p (2 * p.L0)
      have h1 : 2 * P < 2 ^ (natEnc (2 * P)).length := TapeSubroutines.lt_two_pow_natEnc_length (2 * P)
      have h2 : 2 ^ (natEnc (2 * P)).length ≤ 2 ^ max 2 (natEnc (2 * P)).length := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      omega
    have hc1 := thm1_convParamsEnc_le p cpMax (by omega) hW1_le_n' hQ_le_n' hW2_le_n' hB2_1 hR4_1
      hB2R4 hN1_le_2Lbit hR2_le_b hR3_le_b hB1eq (computeSieveParams_irredF2_spec N).2.1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hPJ1 hJMax_le
    have hc2 := thm1_convParamsEnc_le p cpNearMax (by omega) hW1_le_n' hQ_le_n' hW2_le_n' hB2_1 hR4_1
      hB2R4 hN1_le_2Lbit hR2_le_b hR3_le_b hB1eq (computeSieveParams_irredF2_spec N).2.1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hPJ2 hJnMax_le
    dsimp only [thm1WorkW]; omega
  have hWsW : thm1WorkWs p ≤ thm1WorkW p := by
    have hW1_l : (natEnc p.W1).length ≤ Lbit := le_trans (natEnc_length_mono hW1_le_n') (Nat.le_succ _)
    have hR2_l : (natEnc p.R2).length ≤ Lbit + 4 := by
      have : p.R2 < 2 ^ (Lbit + 4) := lt_of_le_of_lt hR2_le_b (by have := Nat.lt_two_pow_self (n := Lbit + 4); omega)
      rw [natEnc_length, Nat.size_le]; exact this
    have hPf2_l : (natEnc p.irredF2).length ≤ Lbit + 8 := by
      have hir : p.irredF2 < 2 ^ (p.R2 + 1) := (computeSieveParams_irredF2_spec N).2.1
      rw [natEnc_length, Nat.size_le]; exact lt_of_lt_of_le hir (Nat.pow_le_pow_right (by decide) (by omega))
    have hB1_l : (natEnc p.B1).length ≤ 2 * Lbit + 8 := by
      have h1 : p.B1 ≤ 800 * (Lbit + 2) * Lbit := by
        rw [hB1eq]; nlinarith only [hR2_le_b, hR3_le_b]
      have hLbit8 : 8 ≤ Lbit := by
        have hsz : 7 ≤ (natEnc n').length := by
          rw [natEnc_length]; by_contra hlt; push Not at hlt
          have : n' < 2 ^ 6 := lt_of_lt_of_le (Nat.lt_size_self n') (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        change 8 ≤ (natEnc n').length + 1; omega
      have hsq_pow : ∀ k, 8 ≤ k → 4 * (k * k) ≤ 2 ^ k := by
        intro k hk; induction k, hk using Nat.le_induction with
        | base => decide
        | succ m hm ih => rw [pow_succ]; nlinarith only [hm, ih]
      have hpow_bit := hsq_pow Lbit hLbit8
      have h2 : 800 * (Lbit + 2) * Lbit < 2 ^ (2 * Lbit + 8) := by
        have h4 : 2 ^ (2 * Lbit + 8) = 256 * 2 ^ Lbit * 2 ^ Lbit := by rw [pow_add, two_mul, pow_add]; ring
        have hlt : Lbit < 2 ^ Lbit := Nat.lt_two_pow_self
        have hsq : Lbit * Lbit ≤ 2 ^ Lbit * 2 ^ Lbit := Nat.mul_le_mul hlt.le hlt.le
        nlinarith only [h4, hlt, hsq, hpow_bit, hLbit8]
      rw [natEnc_length, Nat.size_le]; omega
    have hWs_def : thm1WorkWs p = (natEnc p.W1).length + (natEnc p.B1).length + (natEnc p.R2).length + (natEnc p.irredF2).length + 4 := rfl
    dsimp only [thm1WorkW]; omega
  have hR3_le_W1 : (p.W2 / p.W1) * p.R3 ≤ p.W2 := by
    have hW1_R3 : p.R3 ≤ p.W1 := by
      have h1 : (p.R3 : ℝ) ≤ 1000 * l2 := hR3_hi
      have h2 : 1000 * l2 ≤ l1 / 2000 := by
        have hexp : l1 = Real.exp l2 := (Real.exp_log hl1_pos).symm
        have h4 : l2 ^ 4 / 24 ≤ Real.exp l2 := by
          have := Real.sum_le_exp_of_nonneg hl2_pos.le 5
          simp [Finset.sum_range_succ, Nat.factorial] at this
          have hnn1 : 0 ≤ l2 ^ 2 / 2 := by positivity
          have hnn2 : 0 ≤ l2 ^ 3 / 6 := by positivity
          linarith only [this, hl2_pos, hnn1, hnn2]
        have h3 : (10 ^ 9 : ℝ) ≤ l2 ^ 3 := by
          calc (10 ^ 9 : ℝ) = (1000 : ℝ) ^ 3 := by norm_num
            _ ≤ l2 ^ 3 := pow_le_pow_left₀ (by norm_num) hl2 3
        have h4_eq : l2 ^ 4 = l2 ^ 3 * l2 := by ring
        nlinarith only [hexp, h4, h3, h4_eq, hl2_pos]
      exact_mod_cast le_trans h1 (le_trans h2 hW1_lo)
    calc (p.W2 / p.W1) * p.R3 ≤ (p.W2 / p.W1) * p.W1 := Nat.mul_le_mul_left _ hW1_R3
      _ ≤ p.W2 := Nat.div_mul_le_self _ _
  exact (thm1FastGuard_eq_true_iff N p).mpr
    ⟨hN100_nat, hN_lt_n', hn'_le_2N, hK4, by omega, h2L0_N,
     hN1_1, hW1_1, hW2_2, hW3_1, hQ_1, hR1_1, hR2_2, hR3_1, hR4_1, hB1_1, hB2_1, hL0_ge2,
     hQW1, hB1eq, hW2_le_n', h2L4_le_T, hT_le_n', h2Δ_lt_W2,
     hU_dvd_L0, hU_pos, hRound, h2eUK, h2e_le_n', hJMax_le, hJnMax_le,
     hEncW, hBigW, hWsW, hB2R4, hN1_le_2Lbit, hR3_le_W1⟩

/-- Combined eventual basic parameter bundle for Theorem 1. -/
lemma eventually_thm1Params_basic :
    ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ); let l3 := log3 (N : ℝ)
      1000 ≤ N ∧ 20000 ≤ l1 ∧ 1000 ≤ l2 ∧ 200 ≤ l3 ∧
      thm1FastGuard N p = true ∧
      4 ≤ p.K ∧ (p.K : ℝ) ≤ l1 / (7 * l2 ^ 6) ∧
      (p.W1 : ℝ) / (2 * (PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) ≤ (p.K : ℝ) ∧
      (N : ℝ) < (thm1NPrime p : ℝ) ∧ (thm1NPrime p : ℝ) ≤ 2 * (N : ℝ) ∧
      (N : ℝ) / (p.K : ℝ) ≤ (p.L0 : ℝ) ∧ (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) ∧
      l1 / 2 ≤ (p.N1hat : ℝ) ∧ (p.N1hat : ℝ) ≤ 2 * l1 ∧
      l2 / 2 ≤ (p.R1 : ℝ) ∧ (p.R1 : ℝ) ≤ 2 * l2 ∧
      (p.R2 : ℝ) ≤ 4 * l2 ∧ (p.R3 : ℝ) ≤ 1000 * l2 ∧ (p.R4 : ℝ) ≤ 1000 * l2 ∧
      (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 ∧
      l1 / (50000 * l2) ≤ (p.B2 : ℝ) ∧ (p.B2 : ℝ) ≤ l1 ∧
      l1 / 2000 ≤ (p.W1 : ℝ) ∧ (p.W1 : ℝ) ≤ l1 / 500 ∧
      l1 ^ (2 * cParam + 11) ≤ (p.W2 : ℝ) ∧ (p.W2 : ℝ) ≤ l1 ^ (2 * cParam + 12) ∧
      Real.exp (20 * l2 * l3) ≤ (p.W3 : ℝ) ∧ (p.W3 : ℝ) ≤ Real.exp (45 * l2 * l3) ∧
      (thm1ConvBitN p : ℝ) ≤ 4 * l1 ∧
      (thm1WorkW p : ℝ) ≤ 4000 * l1 ∧
      (thm1NearE p : ℝ) ≤ 40 * l2 ∧
      ((2 ^ thm1NearE p : ℕ) : ℝ) ≤ 8192 * (2 * l1) ^ 10 ∧
      ((PrimeMTM.rho p.W3 : ℝ) / (p.W3 : ℝ)) ≤ l1 ^ (-12 : ℤ) ∧
      (p.W2.divisors.card : ℝ) ≤ l1 ∧
      (p.W3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
  filter_upwards [eventually_thm2Params_basic, eventually_thm1_K_L0_bounds, eventually_thm1FastGuard] with N hbas hKL hg1
  dsimp only at hbas hKL
  rcases hbas with ⟨hN, hl1, hl2, hl3, _, _, _, hN1_lo, hN1_hi, hR1_lo, hR1_hi,
    hR2_hi, hR3_hi, hR4_hi, hB1_hi, hB2_lo, hB2_hi, hW1_lo, hW1_hi, hW2_lo, hW2_hi,
    hW3_lo, hW3_hi, _, _, _, he_hi, h2e_hi, hrho3, hdivW2, hW3_N⟩
  rcases hKL with ⟨hK4, hK_hi, hK_lo, hn'_lo, hn'_hi, hL0_lo, hL0_hi, _, _, _⟩
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hbitN : (thm1ConvBitN p : ℝ) ≤ 4 * l1 := by
    have hN_lt_n' : N < thm1NPrime p := by exact_mod_cast hn'_lo
    have h1 := encodeNatBool_length_le_log_div_log2_add_one (n := thm1NPrime p) (by omega)
    have hlog2_ge : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn'_pos_R : (0 : ℝ) < (thm1NPrime p : ℝ) := lt_trans hN_pos hn'_lo
    have hlog_n' : Real.log (thm1NPrime p : ℝ) ≤ l1 + 1 := by
      have h2 := Real.log_le_log hn'_pos_R hn'_hi
      rw [Real.log_mul (by norm_num) hN_pos.ne'] at h2
      change Real.log (thm1NPrime p : ℝ) ≤ Real.log 2 + l1 at h2
      linarith [Real.log_two_lt_d9]
    have hdiv : Real.log (thm1NPrime p : ℝ) / Real.log 2 ≤ 2 * (l1 + 1) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hlen_eq : (thm1ConvBitN p : ℝ) = ((encodingNatBool.encode (thm1NPrime p)).length : ℝ) + 1 := by
      have hnat : thm1ConvBitN p = (encodingNatBool.encode (thm1NPrime p)).length + 1 := rfl
      exact_mod_cast hnat
    linarith
  have hW_hi : (thm1WorkW p : ℝ) ≤ 4000 * l1 := by
    have hg := (thm1FastGuard_eq_true_iff N p).mp hg1
    have hB2R4 : p.B2 * p.R4 ≤ p.N1hat := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hB2R4_R : (p.B2 : ℝ) * (p.R4 : ℝ) ≤ 2 * l1 := le_trans (by exact_mod_cast hB2R4) hN1_hi
    have hdef : (thm1WorkW p : ℝ) = 600 * (thm1ConvBitN p : ℝ) + 120 * ((p.B2 : ℝ) * (p.R4 : ℝ)) + 4000 := by
      unfold thm1WorkW; push_cast; ring
    linarith
  exact ⟨hN, hl1, hl2, hl3, hg1, hK4, hK_hi, hK_lo, hn'_lo, hn'_hi, hL0_lo, hL0_hi,
    hN1_lo, hN1_hi, hR1_lo, hR1_hi, hR2_hi, hR3_hi, hR4_hi, hB1_hi, hB2_lo, hB2_hi,
    hW1_lo, hW1_hi, hW2_lo, hW2_hi, hW3_lo, hW3_hi, hbitN, hW_hi, he_hi, h2e_hi, hrho3, hdivW2, hW3_N⟩

/-- Pure threshold `thm1ThresholdN0` (independent of multiplier `M`) above which
`eventually_thm1Params_basic` holds unconditionally. -/
noncomputable def thm1ThresholdN0 : ℕ :=
  Classical.choose (eventually_atTop.mp eventually_thm1Params_basic)

lemma thm1ThresholdN0_spec {N : ℕ} (hN : thm1ThresholdN0 ≤ N) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ); let l3 := log3 (N : ℝ)
    1000 ≤ N ∧ 20000 ≤ l1 ∧ 1000 ≤ l2 ∧ 200 ≤ l3 ∧
    thm1FastGuard N p = true ∧
    4 ≤ p.K ∧ (p.K : ℝ) ≤ l1 / (7 * l2 ^ 6) ∧
    (p.W1 : ℝ) / (2 * (PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) ≤ (p.K : ℝ) ∧
    (N : ℝ) < (thm1NPrime p : ℝ) ∧ (thm1NPrime p : ℝ) ≤ 2 * (N : ℝ) ∧
    (N : ℝ) / (p.K : ℝ) ≤ (p.L0 : ℝ) ∧ (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) ∧
    l1 / 2 ≤ (p.N1hat : ℝ) ∧ (p.N1hat : ℝ) ≤ 2 * l1 ∧
    l2 / 2 ≤ (p.R1 : ℝ) ∧ (p.R1 : ℝ) ≤ 2 * l2 ∧
    (p.R2 : ℝ) ≤ 4 * l2 ∧ (p.R3 : ℝ) ≤ 1000 * l2 ∧ (p.R4 : ℝ) ≤ 1000 * l2 ∧
    (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 ∧
    l1 / (50000 * l2) ≤ (p.B2 : ℝ) ∧ (p.B2 : ℝ) ≤ l1 ∧
    l1 / 2000 ≤ (p.W1 : ℝ) ∧ (p.W1 : ℝ) ≤ l1 / 500 ∧
    l1 ^ (2 * cParam + 11) ≤ (p.W2 : ℝ) ∧ (p.W2 : ℝ) ≤ l1 ^ (2 * cParam + 12) ∧
    Real.exp (20 * l2 * l3) ≤ (p.W3 : ℝ) ∧ (p.W3 : ℝ) ≤ Real.exp (45 * l2 * l3) ∧
    (thm1ConvBitN p : ℝ) ≤ 4 * l1 ∧
    (thm1WorkW p : ℝ) ≤ 4000 * l1 ∧
    (thm1NearE p : ℝ) ≤ 40 * l2 ∧
    ((2 ^ thm1NearE p : ℕ) : ℝ) ≤ 8192 * (2 * l1) ^ 10 ∧
    ((PrimeMTM.rho p.W3 : ℝ) / (p.W3 : ℝ)) ≤ l1 ^ (-12 : ℤ) ∧
    (p.W2.divisors.card : ℝ) ≤ l1 ∧
    (p.W3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) :=
  Classical.choose_spec (eventually_atTop.mp eventually_thm1Params_basic) N hN

end Thm1EvalPrecIrreducible

end PrimeFinTM2.TM2.Main

