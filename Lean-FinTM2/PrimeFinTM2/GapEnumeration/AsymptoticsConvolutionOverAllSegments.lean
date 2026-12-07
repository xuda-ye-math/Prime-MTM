import PrimeFinTM2.GapEnumeration.AsymptoticsNearDiagonalH3

/-!
# Theorem 2: Total Time and Peak Space of the Compressed Convolution over All Segments

Proves `eventually_thm2ConvCtx`, `thm2_compressedA_time_sum_isBigO` and
`thm2_compressedA_space_sup_isBigO`.
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section ConvAsympIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

/-- Helper: crude length & `Ntot` bounds for `h12InteriorPairs`, `h12BoundaryPair`, `h3OffDiagPairs`
on segment `S_s = [s * p.L1, (s + 1) * p.L1)` with `s < p.R1`. -/
private lemma thm2_outerPairs_size_bounds
    {M N Cm Mp κ'} (c : Thm2ConvCtx M N Cm Mp κ') {s : ℕ} (hs : s < (computeSieveParams N).R1) :
    let p := computeSieveParams N
    let X := s * p.L1; let L := p.L1
    let l2 := log2 (N : ℝ)
    ((h12InteriorPairs 4 X L).length : ℝ) ≤ 5 * l2 ∧
    ((((h12InteriorPairs 4 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤ 20 * l2 * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((h12BoundaryPair 4 X L).length : ℝ) ≤ 5 * l2 ∧
    ((((h12BoundaryPair 4 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤ 20 * l2 * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((h12InteriorPairs 2 X L).length : ℝ) ≤ 5 * l2 ∧
    ((((h12InteriorPairs 2 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤ 20 * l2 * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((h12BoundaryPair 2 X L).length : ℝ) ≤ 5 * l2 ∧
    ((((h12BoundaryPair 2 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤ 20 * l2 * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((h3OffDiagPairs X L).length : ℝ) ≤ 5 * l2 ∧
    ((((h3OffDiagPairs X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤ 20 * l2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
  set p := computeSieveParams N
  set X := s * p.L1; set L := p.L1
  have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
  have hL_pos : 0 < L := by have := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hXL_le_n : X + L ≤ p.n := by
    have hneq : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hneq]; dsimp only [X, L]
    have h1 : (s + 1) * p.L1 ≤ p.R1 * p.L1 := Nat.mul_le_mul_right p.L1 hs
    linarith [show (s + 1) * p.L1 = s * p.L1 + p.L1 by ring]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
  have hN12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
  have hsq2n : (Nat.sqrt (2 * p.n) : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := natSqrt_cast_le_realSqrt (2 * p.n)
    have h2 : ((2 * p.n : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by push_cast; linarith [c.hn_hi]
    have h3 := Real.sqrt_le_sqrt h2
    have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow (N : ℝ)] at h3
    linarith only [h1, h3]
  have hsum_le : ∀ (ls : List (List ℕ × List ℕ)) (B : ℕ),
      (∀ pr ∈ ls, pr.1.length + pr.2.length ≤ B) →
      (ls.map (fun pr => pr.1.length + pr.2.length)).sum ≤ ls.length * B := by
    intro ls B hB; induction ls with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := hB a List.mem_cons_self
      have := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      omega
  have hXL_div : X / L = s := Nat.mul_div_left s hL_pos
  have h2XL_div : (2 * X) / L = 2 * s := by
    have : 2 * X = (2 * s) * L := by dsimp only [X, L]; ring
    rw [this, Nat.mul_div_left _ hL_pos]
  have hs_le : (s : ℝ) ≤ 2 * log2 (N : ℝ) := le_trans (by exact_mod_cast le_of_lt hs) c.hR1_hi
  have h12Int_all : ∀ c0 : ℕ, 1 ≤ c0 →
      ((h12InteriorPairs c0 X L).length : ℝ) ≤ 5 * log2 (N : ℝ) ∧
      ((((h12InteriorPairs c0 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤ 20 * log2 (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    intro c0 hc0
    have hlen : (h12InteriorPairs c0 X L).length = s := by
      unfold h12InteriorPairs; simp [hXL_div]
    have hbd : ∀ pr ∈ h12InteriorPairs c0 X L, pr.1.length + pr.2.length ≤ 2 * Nat.sqrt (2 * p.n) + 6 := by
      intro pr hpr
      rcases List.mem_map.mp hpr with ⟨i, hi, rfl⟩
      have hi' : i < s := by rw [List.mem_range, hXL_div] at hi; exact hi
      have h1 := oddSquaresShifted_length_le (i * L) ((i + 1) * L)
      have h2 := scaledSquaresShiftedTight_length_le c0 (X - (i + 1) * L) (X + L - i * L)
      have h1' : (i + 1) * L ≤ 2 * p.n := by
        have ha : (i + 1) * L ≤ s * L := Nat.mul_le_mul_right L hi'
        have hb : s * L = X := rfl
        omega
      have h2' : (X + L - i * L) / max 1 c0 ≤ 2 * p.n :=
        le_trans (Nat.div_le_self _ _) (by omega)
      have hs1 := Nat.sqrt_le_sqrt h1'
      have hs2 := Nat.sqrt_le_sqrt h2'
      dsimp only
      omega
    have hS := hsum_le _ _ hbd
    rw [hlen] at hS ⊢
    refine ⟨by linarith only [hs_le, c.hl2], ?_⟩
    have hcast : ((((h12InteriorPairs c0 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
        (s : ℝ) * (2 * (Nat.sqrt (2 * p.n) : ℝ) + 6) := by exact_mod_cast hS
    have hbr : 2 * (Nat.sqrt (2 * p.n) : ℝ) + 6 ≤ 10 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hsq2n, hN12_ge1]
    have hmul := mul_le_mul hs_le hbr (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num))
      (mul_nonneg (by norm_num) (by linarith only [c.hl2]))
    linarith only [hcast, hmul,
      show 2 * log2 (N : ℝ) * (10 * (N : ℝ) ^ ((1 : ℝ) / 2)) = 20 * log2 (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) by ring]
  have h12Bnd_all : ∀ c0 : ℕ, 1 ≤ c0 →
      ((h12BoundaryPair c0 X L).length : ℝ) ≤ 5 * log2 (N : ℝ) ∧
      ((((h12BoundaryPair c0 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤ 20 * log2 (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    intro c0 hc0
    have hlen : (h12BoundaryPair c0 X L).length = 1 := rfl
    have hbd : ∀ pr ∈ h12BoundaryPair c0 X L, pr.1.length + pr.2.length ≤ 2 * Nat.sqrt (2 * p.n) + 6 := by
      intro pr hpr
      unfold h12BoundaryPair at hpr; simp only [List.mem_singleton] at hpr; subst hpr
      have h1 := oddSquaresShifted_length_le ((X / L) * L) (X + L)
      have h2 := scaledSquaresShiftedTight_length_le c0 0 (X + L - (X / L) * L)
      have h1' : X + L ≤ 2 * p.n := by omega
      have h2' : (X + L - (X / L) * L) / max 1 c0 ≤ 2 * p.n := le_trans (Nat.div_le_self _ _) (by omega)
      have hs1 := Nat.sqrt_le_sqrt h1'
      have hs2 := Nat.sqrt_le_sqrt h2'
      dsimp only
      omega
    have hS := hsum_le _ _ hbd
    rw [hlen, one_mul] at hS
    refine ⟨by rw [hlen]; push_cast; linarith only [c.hl2], ?_⟩
    have hcast : ((((h12BoundaryPair c0 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
        2 * (Nat.sqrt (2 * p.n) : ℝ) + 6 := by exact_mod_cast hS
    have hbr : 2 * (Nat.sqrt (2 * p.n) : ℝ) + 6 ≤ 10 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hsq2n, hN12_ge1]
    have h10 : (10 : ℝ) ≤ 20 * log2 (N : ℝ) := by linarith only [c.hl2]
    have hmul := mul_le_mul_of_nonneg_right h10 (by linarith only [hN12_ge1] : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2))
    linarith only [hcast, hbr, hmul]
  have h3Off_all :
      ((h3OffDiagPairs X L).length : ℝ) ≤ 5 * log2 (N : ℝ) ∧
      ((((h3OffDiagPairs X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤ 20 * log2 (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hlen : (h3OffDiagPairs X L).length ≤ 2 * s := by
      unfold h3OffDiagPairs; simp only [List.length_map, List.length_range, h2XL_div]; split_ifs <;> omega
    have hlenR : ((h3OffDiagPairs X L).length : ℝ) ≤ 4 * log2 (N : ℝ) := by
      have : ((h3OffDiagPairs X L).length : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hlen
      linarith only [this, hs_le]
    refine ⟨by linarith only [hlenR, c.hl2], ?_⟩
    have hbd2 : ∀ pr ∈ h3OffDiagPairs X L, pr.1.length + pr.2.length ≤ 2 * Nat.sqrt (2 * p.n) + 6 := by
      intro pr hpr
      unfold h3OffDiagPairs at hpr
      rcases List.mem_map.mp hpr with ⟨j, hj, rfl⟩
      have hj' : j < 2 * s - 1 := by
        rw [List.mem_range, h2XL_div] at hj
        split_ifs at hj <;> omega
      have h1 := oddSquaresShifted_length_le (X + j * (L / 2)) (X + (j + 3) * (L / 2))
      have h2 := h3ReversedSquares_length_le (j * L) ((j + 1) * L)
      have h1' : X + (j + 3) * (L / 2) ≤ 2 * p.n := by
        have h2L : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
        have ha : (j + 3) * (L / 2) ≤ (2 * s + 2) * (L / 2) := Nat.mul_le_mul_right _ (by omega)
        have hb : (2 * s + 2) * (L / 2) = (s + 1) * (2 * (L / 2)) := by ring
        have hc : (s + 1) * (2 * (L / 2)) ≤ (s + 1) * L := Nat.mul_le_mul_left _ h2L
        have hd : (s + 1) * L = X + L := by dsimp only [X, L]; ring
        omega
      have h2' : ((j + 1) * L) / 4 ≤ 2 * p.n := by
        refine le_trans (Nat.div_le_self _ _) ?_
        have ha : (j + 1) * L ≤ (2 * s) * L := Nat.mul_le_mul_right L (by omega)
        have hb : (2 * s) * L = 2 * X := by dsimp only [X, L]; ring
        omega
      have hs1 := Nat.sqrt_le_sqrt h1'
      have hs2 := Nat.sqrt_le_sqrt h2'
      dsimp only
      omega
    have hS2 := hsum_le _ _ hbd2
    have hcast2 : ((((h3OffDiagPairs X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
        ((h3OffDiagPairs X L).length : ℝ) * (2 * (Nat.sqrt (2 * p.n) : ℝ) + 6) := by exact_mod_cast hS2
    have hN12_ge30 : (30 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (900 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 900 ≤ N by have := c.hN; omega)
      have h2 := Real.sqrt_le_sqrt h1
      have hsq900 : Real.sqrt 900 = 30 := by rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq900, Real.sqrt_eq_rpow (N : ℝ)] at h2; exact h2
    have hbr2 : 2 * (Nat.sqrt (2 * p.n) : ℝ) + 6 ≤ 5 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hsq2n, hN12_ge30]
    have hmul := mul_le_mul hlenR hbr2 (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num))
      (mul_nonneg (by norm_num) (by linarith only [c.hl2]))
    linarith only [hcast2, hmul,
      show 4 * log2 (N : ℝ) * (5 * (N : ℝ) ^ ((1 : ℝ) / 2)) = 20 * log2 (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) by ring]
  exact ⟨(h12Int_all 4 (by decide)).1, (h12Int_all 4 (by decide)).2,
         (h12Bnd_all 4 (by decide)).1, (h12Bnd_all 4 (by decide)).2,
         (h12Int_all 2 (by decide)).1, (h12Int_all 2 (by decide)).2,
         (h12Bnd_all 2 (by decide)).1, (h12Bnd_all 2 (by decide)).2,
         h3Off_all.1, h3Off_all.2⟩

set_option maxHeartbeats 3600000 in
/-- Master per-segment bound on `evalIntervalBT` and `evalIntervalBS` for every `s < p.R1`. -/
private lemma thm2_evalInterval_bt_bs_le
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    {s : ℕ} (hs : s < (computeSieveParams N).R1) :
    let p := computeSieveParams N
    let cp := thm2OuterConvParams p
    let cpNear := thm2NearConvParams p
    let e := thm2NearE p
    let L2 := thm2NearL2 p
    let W := thm2WorkW p
    let ρ1 := PrimeMTM.rho p.W1
    let ρ3 := PrimeMTM.rho p.W3
    let hp := genHigherPowerTriples p.n
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ); let l3 := log3 (N : ℝ)
    (evalIntervalBT M cp cpNear (s * p.L1) p.L1 e L2 W ρ1 ρ3 hp : ℝ) ≤
      10 ^ 33 * Cm * ((p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
        (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3) ∧
    (evalIntervalBS M cp cpNear (s * p.L1) p.L1 e L2 W ρ1 ρ3 hp : ℝ) ≤
      10 ^ 22 * Cm * Mp * ((N : ℝ) * l2 / l1) := by
  set p := computeSieveParams N
  set cp := thm2OuterConvParams p; set cpNear := thm2NearConvParams p
  set e := thm2NearE p; set L2 := thm2NearL2 p; set W := thm2WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set hp := genHigherPowerTriples p.n
  set X := s * p.L1; set L := p.L1
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set Tgt := (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3
  set Stgt := (N : ℝ) * l2 / l1
  have hd := ctx_derived c; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, _, _, hW3_pos, hh_pos,
    _, _, hW1_inv, _, hN12, _, h1_div, hl1_k, _, _, _, _⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hl2_ne : l2 ≠ 0 := ne_of_gt hl2_pos
  have hW1_ne : (p.W1 : ℝ) ≠ 0 := ne_of_gt hW1_pos
  have hW3_ne : (p.W3 : ℝ) ≠ 0 := ne_of_gt hW3_pos
  have hT3_le : (N : ℝ) / l1 ^ 3 ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by positivity
    linarith only [this]
  have hT2_le : (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 := by positivity
    have : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
    linarith only [‹0 ≤ (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3›, ‹0 ≤ (N : ℝ) / l1 ^ 3›]
  have hN_div_l1_le : (N : ℝ) / l1 ^ 3 ≤ Stgt := by
    have hl1_3 : l1 ≤ l1 ^ 3 := by
      calc l1 = l1 ^ 1 := (pow_one l1).symm
        _ ≤ l1 ^ 3 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
    have h1 : (N : ℝ) / l1 ^ 3 ≤ (N : ℝ) / l1 := div_le_div_of_nonneg_left hN_pos.le hl1_pos hl1_3
    have h2 : (N : ℝ) / l1 ≤ Stgt := by
      rw [show Stgt = ((N : ℝ) / l1) * l2 by dsimp only [Stgt]; ring]
      exact le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (by linarith only [c.hl2])
    linarith only [h1, h2]
  -- Bound `evalIntervalNumBad` (and hence every stage `mcNumBad` and `h3NearNumBad`!):
  have hNB_real : (evalIntervalNumBad cp cpNear X L e L2 : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
    have hPrec := thm2FastGuard_implies_evalPrec N c.hguard s hs
    have hNB_nat := evalIntervalNumBad_le_witnesses cp cpNear X L e L2 p.n _ _ _ hPrec
    have hcast : (evalIntervalNumBad cp cpNear X L e L2 : ℝ) ≤
        (20 + 8 * ((2 ^ e : ℕ) : ℝ)) * (((Finset.Icc 1 (2 * p.n)).filter
          (fun m => 2 ^ p.R4 ≤ p.W1 * PrimeMTM.tau m)).card : ℝ) + 2 * ((2 ^ e : ℕ) : ℝ) + 1 := by
      have h := Nat.cast_le (α := ℝ).mpr hNB_nat
      have hR4 : cpR4 cp = p.R4 := rfl
      have hW1 : cpW1 cp = p.W1 := rfl
      rw [hR4, hW1] at h
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
    have hh_l1 : ((2 ^ e : ℕ) : ℝ) ≤ 10 ^ 7 * l1 ^ 10 := by
      have h2e : ((2 ^ e : ℕ) : ℝ) ≤ 8192 * (2 * l1) ^ 10 := c.h2e_hi
      have hrew : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
      have h10 : 0 ≤ l1 ^ 10 := pow_nonneg hl1_pos.le 10
      linarith only [h2e, hrew, h10]
    have h1 : 20 + 8 * ((2 ^ e : ℕ) : ℝ) ≤ 10 ^ 8 * l1 ^ 10 := by
      have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hl1])
      linarith only [hh_l1, h1l]
    have h2 := mul_le_mul h1 c.hWset_hi (Nat.cast_nonneg _) (by positivity)
    have hrew : 10 ^ 8 * l1 ^ 10 * ((N : ℝ) / l1 ^ 150) = 10 ^ 8 * ((N : ℝ) / l1 ^ 140) := by
      field_simp [hl1_ne]
    have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hl1])
    have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
    linarith only [hcast, h2, hrew, hh_l1, h1l, hN140]
  have hNB_sub :
      (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0 : ℕ) ≤ evalIntervalNumBad cp cpNear X L e L2 ∧
      mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) ≤ evalIntervalNumBad cp cpNear X L e L2 ∧
      (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0 : ℕ) ≤ evalIntervalNumBad cp cpNear X L e L2 ∧
      mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) ≤ evalIntervalNumBad cp cpNear X L e L2 ∧
      (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0 : ℕ) ≤ evalIntervalNumBad cp cpNear X L e L2 ∧
      h3NearNumBad cpNear X L ((if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L) e L2 ≤ evalIntervalNumBad cp cpNear X L e L2 := by
    unfold evalIntervalNumBad; dsimp only
    generalize (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0) = a1
    generalize mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) = a2
    generalize (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0) = a3
    generalize mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) = a4
    generalize (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) = a5
    generalize h3NearNumBad cpNear X L ((if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L) e L2 = a6
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hpairs := thm2_outerPairs_size_bounds c hs; dsimp only at hpairs
  have hTgt_nn : 0 ≤ Tgt := by positivity
  have hStgt_nn : 0 ≤ Stgt := div_nonneg (mul_nonneg hN_pos.le hl2_pos.le) hl1_pos.le
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hMp1]
  have hZ_T : (0 : ℝ) ≤ 10 ^ 32 * Cm * Tgt := mul_nonneg (mul_nonneg (by norm_num) hCm_nn) hTgt_nn
  have hZ_S : (0 : ℝ) ≤ 10 ^ 20 * Cm * Mp * Stgt := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) hMp_nn) hStgt_nn
  -- Apply the 6 sub-budget lemmas!
  have hM1T : ((if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 32 * Cm * Tgt := by
    split_ifs with hLX
    · have hnb : (mcNumBad cp (X - L) (h12InteriorPairs 4 X L) : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h := hNB_sub.1; simp only [hLX, ↓reduceIte] at h
        exact le_trans (Nat.cast_le.mpr h) hNB_real
      exact thm2_mcTimeBudget_le c (X - L) (h12InteriorPairs 4 X L) hpairs.1 hpairs.2.1 hnb
    · simp only [Nat.cast_zero]; exact hZ_T
  have hM1S : ((if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 20 * Cm * Mp * Stgt := by
    split_ifs with hLX
    · have hnb : (mcNumBad cp (X - L) (h12InteriorPairs 4 X L) : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h := hNB_sub.1; simp only [hLX, ↓reduceIte] at h
        exact le_trans (Nat.cast_le.mpr h) hNB_real
      exact thm2_mcSpaceBudget_le c (X - L) (h12InteriorPairs 4 X L) hpairs.1 hpairs.2.1 hnb
    · simp only [Nat.cast_zero]; exact hZ_S
  have hM2T := thm2_mcTimeBudget_le c ((X / L) * L) (h12BoundaryPair 4 X L) hpairs.2.2.1 hpairs.2.2.2.1
    (le_trans (Nat.cast_le.mpr hNB_sub.2.1) hNB_real)
  have hM2S := thm2_mcSpaceBudget_le c ((X / L) * L) (h12BoundaryPair 4 X L) hpairs.2.2.1 hpairs.2.2.2.1
    (le_trans (Nat.cast_le.mpr hNB_sub.2.1) hNB_real)
  have hM3T : ((if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 32 * Cm * Tgt := by
    split_ifs with hLX
    · have hnb : (mcNumBad cp (X - L) (h12InteriorPairs 2 X L) : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h := hNB_sub.2.2.1; simp only [hLX, ↓reduceIte] at h
        exact le_trans (Nat.cast_le.mpr h) hNB_real
      exact thm2_mcTimeBudget_le c (X - L) (h12InteriorPairs 2 X L) hpairs.2.2.2.2.1 hpairs.2.2.2.2.2.1 hnb
    · simp only [Nat.cast_zero]; exact hZ_T
  have hM3S : ((if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 20 * Cm * Mp * Stgt := by
    split_ifs with hLX
    · have hnb : (mcNumBad cp (X - L) (h12InteriorPairs 2 X L) : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h := hNB_sub.2.2.1; simp only [hLX, ↓reduceIte] at h
        exact le_trans (Nat.cast_le.mpr h) hNB_real
      exact thm2_mcSpaceBudget_le c (X - L) (h12InteriorPairs 2 X L) hpairs.2.2.2.2.1 hpairs.2.2.2.2.2.1 hnb
    · simp only [Nat.cast_zero]; exact hZ_S
  have hM4T := thm2_mcTimeBudget_le c ((X / L) * L) (h12BoundaryPair 2 X L) hpairs.2.2.2.2.2.2.1 hpairs.2.2.2.2.2.2.2.1
    (le_trans (Nat.cast_le.mpr hNB_sub.2.2.2.1) hNB_real)
  have hM4S := thm2_mcSpaceBudget_le c ((X / L) * L) (h12BoundaryPair 2 X L) hpairs.2.2.2.2.2.2.1 hpairs.2.2.2.2.2.2.2.1
    (le_trans (Nat.cast_le.mpr hNB_sub.2.2.2.1) hNB_real)
  have hM5T : ((if 2 * L ≤ 2 * X then mcTimeBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 32 * Cm * Tgt := by
    split_ifs with h2LX
    · have hnb : (mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h := hNB_sub.2.2.2.2.1; simp only [h2LX, ↓reduceIte] at h
        exact le_trans (Nat.cast_le.mpr h) hNB_real
      exact thm2_mcTimeBudget_le c (X - L / 2) (h3OffDiagPairs X L) hpairs.2.2.2.2.2.2.2.2.1 hpairs.2.2.2.2.2.2.2.2.2 hnb
    · simp only [Nat.cast_zero]; exact hZ_T
  have hM5S : ((if 2 * L ≤ 2 * X then mcSpaceBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 20 * Cm * Mp * Stgt := by
    split_ifs with h2LX
    · have hnb : (mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h := hNB_sub.2.2.2.2.1; simp only [h2LX, ↓reduceIte] at h
        exact le_trans (Nat.cast_le.mpr h) hNB_real
      exact thm2_mcSpaceBudget_le c (X - L / 2) (h3OffDiagPairs X L) hpairs.2.2.2.2.2.2.2.2.1 hpairs.2.2.2.2.2.2.2.2.2 hnb
    · simp only [Nat.cast_zero]; exact hZ_S
  set yI := (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L
  have hM6T := thm2_h3NearBT_le c X yI (le_trans (Nat.cast_le.mpr hNB_sub.2.2.2.2.2) hNB_real)
  have hM6S := thm2_h3NearBS_le c X yI (le_trans (Nat.cast_le.mpr hNB_sub.2.2.2.2.2) hNB_real)
  -- Bound the remaining outer glue terms in `evalIntervalBT` and `evalIntervalBS`:
  set numW1 := L / p.W1
  set jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  set h := 2 ^ e
  set S12 := Nat.sqrt (X + L) + X / L + 1
  set S3 := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
  set D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1
  set Pdiag := 32 * D + 1; set Php := hp.length + 1
  set numBad := evalIntervalNumBad cp cpNear X L e L2
  have hB11 : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [c.hB1_hi, c.hl2]
  have hnumW1 : (numW1 : ℝ) ≤ 2000 * (p.L1 : ℝ) / l1 := by
    have h1 : (numW1 : ℝ) ≤ (p.L1 : ℝ) / (p.W1 : ℝ) := by
      rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W1
    have h2 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg p.L1)
    linarith only [h1, h2, show (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) = (p.L1 : ℝ) / (p.W1 : ℝ) by ring, show (p.L1 : ℝ) * (2000 / l1) = 2000 * (p.L1 : ℝ) / l1 by ring]
  have hl1_poly : ∀ k : ℕ, k ≤ 30 → l1 ^ k ≤ (N : ℝ) / l1 ^ 3 := fun k hk => by
    rw [le_div_iff₀ (by positivity)]
    have h1 : l1 ^ k * l1 ^ 3 ≤ l1 ^ 150 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith [c.hl1]) (by omega)
    have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    linarith [c.h150]
  have hInit_TB : (((numW1 : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (W : ℝ)) ≤ 10 ^ 10 * Tgt ∧
      (((numW1 : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (W : ℝ)) ≤ 10 ^ 10 * Stgt := by
    have h1 : (numW1 : ℝ) * ((p.B1 : ℝ) + 1) ≤ 3 * 10 ^ 7 * ((p.L1 : ℝ) * l2 ^ 2 / l1) := by
      have hm := mul_le_mul hnumW1 hB11 (by positivity) (by positivity)
      have hnn : 0 ≤ (p.L1 : ℝ) * l2 ^ 2 / l1 := by positivity
      linarith only [hm, hnn, show 2000 * (p.L1 : ℝ) / l1 * (10001 * l2 ^ 2) = 20002000 * ((p.L1 : ℝ) * l2 ^ 2 / l1) by ring]
    have h2 : ((p.B1 : ℝ) + 1) * (1 + (W : ℝ)) ≤ 10 ^ 8 * l1 ^ 3 := by
      have hl21 : l2 ≤ l1 := c.hl2_le_l1
      have ha : (p.B1 : ℝ) + 1 ≤ 10001 * l1 ^ 2 := by nlinarith only [hB11, hl21, c.hl2]
      have hW' : (W : ℝ) ≤ 4000 * l1 := c.hW_hi
      have hb : 1 + (W : ℝ) ≤ 4001 * l1 := by linarith only [hW', c.hl1]
      have hm := mul_le_mul ha hb (by positivity) (by positivity)
      have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
      linarith only [hm, hl3_nn, show 10001 * l1 ^ 2 * (4001 * l1) = 40014001 * l1 ^ 3 by ring]
    have h3 : l1 ^ 3 ≤ (N : ℝ) / l1 ^ 3 := hl1_poly 3 (by decide)
    have hT : (p.L1 : ℝ) * l2 ^ 2 / l1 ≤ Tgt := by
      have hsub : (p.L1 : ℝ) * l2 ^ 2 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
        calc (p.L1 : ℝ) * l2 ^ 2 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide : 2 ≤ 6)) (Nat.cast_nonneg _)) hl1_pos.le
          _ ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl1_pos _) hl1_k
      linarith only [hsub, hT2_le]
    have hS : (p.L1 : ℝ) * l2 ^ 2 / l1 ≤ 4 * Stgt := by
      have hL1_le : (p.L1 : ℝ) * l2 ≤ 4 * (N : ℝ) := by have := (le_div_iff₀ hl2_pos).mp c.hL1_hi; linarith only [this]
      have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL1_le hl2_pos.le) hl1_pos.le
      linarith only [hm, show (p.L1 : ℝ) * l2 * l2 / l1 = (p.L1 : ℝ) * l2 ^ 2 / l1 by ring,
                show 4 * (N : ℝ) * l2 / l1 = 4 * Stgt by dsimp only [Stgt]; ring]
    have hrew : ((numW1 : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (W : ℝ) =
        (numW1 : ℝ) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (1 + (W : ℝ)) := by ring
    rw [hrew]
    exact ⟨by linarith only [h1, h2, h3, hT, hT3_le, hTgt_nn], by linarith only [h1, h2, h3, hS, hN_div_l1_le, hStgt_nn]⟩
  have hS12_S3 : (S12 : ℝ) ≤ 10 * ((N : ℝ) / l1 ^ 150) ∧ (S3 : ℝ) ≤ 10 * ((N : ℝ) / l1 ^ 150) ∧
      ((X / L : ℕ) : ℝ) + 1 ≤ 3 * l2 ∧ (jLimit : ℝ) + 1 ≤ 5 * l2 := by
    have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
    have hL_pos : 0 < L := by have := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
    have hXL_le_n : X + L ≤ p.n := by
      have hneq : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hneq]; dsimp only [X, L]
      have h1 : (s + 1) * p.L1 ≤ p.R1 * p.L1 := Nat.mul_le_mul_right p.L1 hs
      linarith [show (s + 1) * p.L1 = s * p.L1 + p.L1 by ring]
    clear hg
    have hXL_div : X / L = s := Nat.mul_div_left s hL_pos
    have h2XL_div : (2 * X) / L = 2 * s := by
      have : 2 * X = (2 * s) * L := by dsimp only [X, L]; ring
      rw [this, Nat.mul_div_left _ hL_pos]
    have hs_le : (s : ℝ) ≤ 2 * l2 := le_trans (by exact_mod_cast le_of_lt hs) c.hR1_hi
    have hsq1 : (Nat.sqrt (X + L) : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := natSqrt_cast_le_realSqrt (X + L)
      have h2 : ((X + L : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have ha : ((X + L : ℕ) : ℝ) ≤ (p.n : ℝ) := by exact_mod_cast hXL_le_n
        linarith only [ha, c.hn_hi]
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h3
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hN12_nn : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hN_pos.le _
      nlinarith only [h1, h3, hsq2, hN12_nn]
    have hsq2 : (Nat.sqrt (2 * X + 2 * L) : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := natSqrt_cast_le_realSqrt (2 * X + 2 * L)
      have h2 : ((2 * X + 2 * L : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
        have : 2 * X + 2 * L ≤ 2 * p.n := by omega
        have : ((2 * X + 2 * L : ℕ) : ℝ) ≤ 2 * (p.n : ℝ) := by exact_mod_cast this
        linarith [c.hn_hi]
      have h3 := Real.sqrt_le_sqrt h2
      have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow (N : ℝ)] at h3; linarith only [h1, h3]
    have hj_le : jLimit ≤ 2 * s := by dsimp only [jLimit]; split_ifs <;> omega
    have hjR : (jLimit : ℝ) ≤ 4 * l2 := by
      have h1 : (jLimit : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hj_le
      linarith only [h1, hs_le]
    have hl2_div : l2 ≤ (N : ℝ) / l1 ^ 150 := by
      have : l2 ≤ l1 := c.hl2_le_l1
      have : l1 ≤ (N : ℝ) / l1 ^ 150 := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : l1 * l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          have ha : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := le_trans (by have : l1 ^ 1 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith [c.hl1]) (by decide); simpa using this) c.h150
          exact mul_le_mul ha c.h150 (by positivity) (by positivity)
        rw [← Real.rpow_add hN_pos] at h1
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
        rw [Real.rpow_one] at h2; linarith
      linarith
    refine ⟨?_, ?_, by rw [hXL_div]; linarith [c.hl2], by linarith [c.hl2]⟩
    · dsimp only [S12]; rw [hXL_div]; push_cast; linarith [hN12, h1_div]
    · dsimp only [S3]; push_cast; linarith [hN12, h1_div]
  have hD_le : (D : ℝ) ≤ 10 ^ 7 * ((N : ℝ) / l1 ^ 10) + 10 ^ 8 * l1 ^ 11 := by
    have hlogh : ((Nat.log 2 (h + 1) : ℕ) : ℝ) + 2 ≤ 42 * l2 := by
      have h1 : Nat.log 2 (2 ^ e + 1) ≤ e + 1 := by
        have hlt : 2 ^ e + 1 < 2 ^ (e + 2) := by
          have : 2 ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add]; ring
          have : 1 ≤ 2 ^ e := Nat.one_le_two_pow; omega
        exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hlt)
      have hcast : ((Nat.log 2 (2 ^ e + 1) : ℕ) : ℝ) ≤ (e : ℝ) + 1 := by exact_mod_cast h1
      dsimp only [h]; linarith only [hcast, c.he_hi, c.hl2]
    have hL2_bd : (L2 : ℝ) ≤ 32 * 2 ^ 10 * ((N : ℝ) / (l2 * l1 ^ 10)) + 4 * l1 * (N : ℝ) ^ ((1 : ℝ) / 16) := by
      have ha : 8 * (p.L1 : ℝ) / ((2 ^ e : ℕ) : ℝ) ≤ 32 * 2 ^ 10 * ((N : ℝ) / (l2 * l1 ^ 10)) := by
        have hL1' : (p.L1 : ℝ) ≤ 4 * (N : ℝ) / l2 := c.hL1_hi
        have h1 : 8 * (p.L1 : ℝ) ≤ 32 * (N : ℝ) / l2 := by
          linarith only [hL1', show 8 * (4 * (N : ℝ) / l2) = 32 * (N : ℝ) / l2 by ring]
        have h2 := div_le_div₀ (by positivity) h1 (by positivity) c.h2e_lo
        have hrew : 32 * (N : ℝ) / l2 / (l1 / 2) ^ 10 = 32 * 2 ^ 10 * ((N : ℝ) / (l2 * l1 ^ 10)) := by
          field_simp [hl1_ne, hl2_ne]
        linarith only [h2, hrew]
      have hb : 4 * (p.B2 : ℝ) * (p.W3 : ℝ) ≤ 4 * l1 * (N : ℝ) ^ ((1 : ℝ) / 16) := by
        have := mul_le_mul c.hB2_hi c.hW3_N (Nat.cast_nonneg _) hl1_pos.le
        linarith [show 4 * (p.B2 : ℝ) * (p.W3 : ℝ) = 4 * ((p.B2 : ℝ) * (p.W3 : ℝ)) by ring,
                  show 4 * l1 * (N : ℝ) ^ ((1 : ℝ) / 16) = 4 * (l1 * (N : ℝ) ^ ((1 : ℝ) / 16)) by ring]
      linarith [c.hL2_hi]
    have hprod := mul_le_mul hL2_bd hlogh (by positivity) (by positivity)
    have hrew1 : (32 * 2 ^ 10 * ((N : ℝ) / (l2 * l1 ^ 10)) + 4 * l1 * (N : ℝ) ^ ((1 : ℝ) / 16)) * (42 * l2) =
        32 * 2 ^ 10 * 42 * ((N : ℝ) / l1 ^ 10) + 168 * l1 * l2 * (N : ℝ) ^ ((1 : ℝ) / 16) := by
      field_simp [hl2_ne]; ring
    have hN16' : 168 * l1 * l2 * (N : ℝ) ^ ((1 : ℝ) / 16) ≤ 168 * ((N : ℝ) / l1 ^ 10) := by
      have ha : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) / l1 ^ 150 := by
        have := ctx_derived c; exact this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hb : l1 * l2 * ((N : ℝ) / l1 ^ 150) ≤ (N : ℝ) / l1 ^ 10 := by
        have h1 : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (N : ℝ) / l1 ^ 150 by positivity)
        have h3 : l1 ^ 2 * ((N : ℝ) / l1 ^ 150) = (N : ℝ) / l1 ^ 148 := by field_simp [hl1_ne]
        have h4 : (N : ℝ) / l1 ^ 148 ≤ (N : ℝ) / l1 ^ 10 :=
          div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith [c.hl1]) (by decide))
        linarith
      have := mul_le_mul_of_nonneg_left ha (show 0 ≤ 168 * l1 * l2 by positivity)
      linarith [show 168 * l1 * l2 * ((N : ℝ) / l1 ^ 150) = 168 * (l1 * l2 * ((N : ℝ) / l1 ^ 150)) by ring]
    have hh_l1 : (h : ℝ) + 1 ≤ 2 * 10 ^ 7 * l1 ^ 10 := by
      have : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
      have : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith [c.hl1])
      linarith [c.h2e_hi]
    have h10_11 : l1 ^ 10 ≤ l1 ^ 11 := pow_le_pow_right₀ (by linarith [c.hl1]) (by decide)
    have hD_cast : (D : ℝ) = (L2 : ℝ) * (((Nat.log 2 (h + 1) : ℕ) : ℝ) + 2) + (h : ℝ) + 1 := by
      dsimp only [D]; push_cast; ring
    have hN10_nn : 0 ≤ (N : ℝ) / l1 ^ 10 := by positivity
    have hl11_nn : 0 ≤ l1 ^ 11 := pow_nonneg hl1_pos.le 11
    rw [hD_cast]
    linarith only [hprod, hrew1, hN16', hh_l1, h10_11, hN10_nn, hl11_nn]
  have hD_simple : (D : ℝ) ≤ 2 * 10 ^ 8 * ((N : ℝ) / l1 ^ 10) := by
    have h11 : l1 ^ 11 ≤ (N : ℝ) / l1 ^ 10 := by
      rw [le_div_iff₀ (by positivity)]
      have : l1 ^ 11 * l1 ^ 10 ≤ l1 ^ 150 := by rw [show l1 ^ 11 * l1 ^ 10 = l1 ^ 21 by ring]; exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
      have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      linarith only [this, c.h150, hN4]
    linarith only [hD_le, h11]
  have hRest_T :
      ((S12 : ℝ) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ)) + (((X / L : ℕ) : ℝ) + 1) * (W : ℝ) ^ 2) +
      ((S3 : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((jLimit : ℝ) + 1) * (W : ℝ) ^ 2) +
      ((D : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((h : ℝ) + 1) * (W : ℝ) ^ 2) +
      (Pdiag : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Pdiag : ℕ) : ℝ) + 2)) +
      (Php : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Php : ℕ) : ℝ) + 2)) +
      ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2) ≤
      10 ^ 29 * Cm * ((N : ℝ) / l1 ^ 3) := by
    have hM8 : (mulTimeBound M (8 * W) : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 :=
      le_trans (Nat.cast_le.mpr (mulTimeBound_mono M (by omega : 8 * W ≤ 6000 * W))) c.hTmW_hi
    have hM4 : (mulTimeBound M (4 * W) : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 :=
      le_trans (Nat.cast_le.mpr (mulTimeBound_mono M (by omega : 4 * W ≤ 6000 * W))) c.hTmW_hi
    have hMW : (mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 ^ 2 := by
      have h1 : 10 ^ 9 * Cm * l1 * l2 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left c.hl2_le_l1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hCm_nn) hl1_pos.le)
        linarith only [hm, show 10 ^ 9 * Cm * l1 * l1 = 10 ^ 9 * Cm * l1 ^ 2 by ring]
      have h2 : 4000 * l1 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by nlinarith only [c.hCm1, c.hl1]
      linarith only [hM8, c.hW_hi, h1, h2]
    have hMW4 : (mulTimeBound M (4 * W) : ℝ) + (W : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 ^ 2 := by
      have h1 : 10 ^ 9 * Cm * l1 * l2 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left c.hl2_le_l1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hCm_nn) hl1_pos.le)
        linarith only [hm, show 10 ^ 9 * Cm * l1 * l1 = 10 ^ 9 * Cm * l1 ^ 2 by ring]
      have h2 : 4000 * l1 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by nlinarith only [c.hCm1, c.hl1]
      linarith only [hM4, c.hW_hi, h1, h2]
    have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
    have hW3 : (W : ℝ) ^ 3 ≤ 6.4 * 10 ^ 10 * l1 ^ 3 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg W) c.hW_hi 3
      linarith only [this, show (4000 * l1) ^ 3 = 6.4 * 10 ^ 10 * l1 ^ 3 by ring]
    have hNbig : (10 ^ 12 : ℝ) ≤ (N : ℝ) := by
      have h20 : (10 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp (10 : ℝ)]
      have hp : (10 : ℝ) ^ 20 ≤ (Real.exp 10) ^ 20 := pow_le_pow_left₀ (by norm_num) h20 20
      rw [← Real.exp_nat_mul] at hp
      have hp' : (10 : ℝ) ^ 20 ≤ Real.exp 200 := by
        have : ((20 : ℕ) : ℝ) * 10 = 200 := by norm_num
        rwa [this] at hp
      have he : Real.exp 200 ≤ Real.exp 20000 := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp 20000 ≤ (N : ℝ) := le_trans (Real.exp_le_exp.mpr c.hl1) (le_of_eq (Real.exp_log hN_pos))
      have h3 : (10 ^ 12 : ℝ) ≤ 10 ^ 20 := by norm_num
      linarith only [h3, hp', he, h2]
    have hNsq : (10 ^ 12 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hNbig]
    have hNcb : (10 ^ 12 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by nlinarith only [hNsq, hNbig]
    have hN4_ge : (10 ^ 12 : ℝ) ^ 3 * (N : ℝ) ≤ (N : ℝ) ^ 4 := by nlinarith only [hNcb, hN_pos]
    have hlogPdiag : ((Nat.log 2 Pdiag : ℕ) : ℝ) + 2 ≤ 10 * l1 := by
      refine natLog2_add_le_four_l1 c.hl1 ?_
      have hP : (Pdiag : ℝ) = 32 * (D : ℝ) + 1 := by dsimp only [Pdiag]; push_cast; ring
      have hD_N : (D : ℝ) ≤ 2 * 10 ^ 8 * (N : ℝ) := by
        have : (N : ℝ) / l1 ^ 10 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hl1]))
        linarith only [hD_simple, this]
      linarith only [hP, hD_N, hNbig, hN4_ge]
    have hlogPhp : ((Nat.log 2 Php : ℕ) : ℝ) + 2 ≤ 10 * l1 := by
      refine natLog2_add_le_four_l1 c.hl1 ?_
      have hPhp_le : (Php : ℝ) ≤ 25 * (N : ℝ) / l1 ^ 149 := by
        have h1 : (Php : ℝ) = (hp.length : ℝ) + 1 := by dsimp only [Php]; push_cast; ring
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ≤ (N : ℝ) / l1 ^ 149 := by
          have := mul_le_mul_of_nonneg_right hN12 hl1_pos.le
          have hrew : (N : ℝ) / l1 ^ 150 * l1 = (N : ℝ) / l1 ^ 149 := by field_simp [hl1_ne]
          linarith only [this, hrew]
        have h3 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 149 := le_trans h1_div (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 149 ≤ 150)))
        linarith only [h1, h2, h3, c.hHP_hi, show 25 * (N : ℝ) / l1 ^ 149 = 25 * ((N : ℝ) / l1 ^ 149) by ring]
      have : (N : ℝ) / l1 ^ 149 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hl1]))
      linarith only [hPhp_le, this, hNbig, hN4_ge, show 25 * (N : ℝ) / l1 ^ 149 = 25 * ((N : ℝ) / l1 ^ 149) by ring]
    have hlogNB : ((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2 ≤ 10 * l1 := by
      refine natLog2_add_le_four_l1 c.hl1 ?_
      have hnb_N : (numBad : ℝ) ≤ 2 * 10 ^ 10 * (N : ℝ) := by
        have ha : (N : ℝ) / l1 ^ 140 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hl1]))
        have hb : l1 ^ 10 ≤ (N : ℝ) := le_trans (hl1_poly 10 (by decide)) (div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hl1])))
        linarith only [hNB_real, ha, hb]
      have hl1_N : l1 ≤ (N : ℝ) := by
        have h := Real.add_one_le_exp l1; have heq : Real.exp l1 = (N : ℝ) := Real.exp_log hN_pos; linarith only [h, heq]
      have ha := mul_le_mul (show (numBad : ℝ) + 1 ≤ 3 * 10 ^ 10 * (N : ℝ) by linarith only [hnb_N, hNbig]) (show (p.B2 : ℝ) + 1 ≤ 2 * (N : ℝ) by linarith only [c.hB2_hi, hl1_N, hNbig]) (by positivity) (by positivity)
      have hN2 : 3 * 10 ^ 10 * (N : ℝ) * (2 * (N : ℝ)) + 1 ≤ (N : ℝ) ^ 4 := by nlinarith only [hNsq, hNbig, hN4_ge]
      push_cast; linarith only [ha, hN2]
    -- Now bound each of the 6 pieces by `10^28 * Cm * (N / l1^3)`:
    have hP1 : ((S12 : ℝ) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ)) + (((X / L : ℕ) : ℝ) + 1) * (W : ℝ) ^ 2) +
        ((S3 : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((jLimit : ℝ) + 1) * (W : ℝ) ^ 2) ≤
        10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have ha := mul_le_mul hS12_S3.1 hMW (by positivity) (by positivity)
      have hb := mul_le_mul hS12_S3.2.1 hMW4 (by positivity) (by positivity)
      have hrew : 10 * ((N : ℝ) / l1 ^ 150) * (2 * 10 ^ 9 * Cm * l1 ^ 2) = 2 * 10 ^ 10 * Cm * ((N : ℝ) / l1 ^ 148) := by
        field_simp [hl1_ne]
      have h148 : (N : ℝ) / l1 ^ 148 ≤ (N : ℝ) / l1 ^ 3 :=
        div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
      have hc : ((((X / L : ℕ) : ℝ) + 1) + ((jLimit : ℝ) + 1)) * (W : ℝ) ^ 2 ≤ 2 * 10 ^ 8 * ((N : ℝ) / l1 ^ 3) := by
        have h1 : (((X / L : ℕ) : ℝ) + 1) + ((jLimit : ℝ) + 1) ≤ 8 * l1 := by linarith only [hS12_S3.2.2.1, hS12_S3.2.2.2, c.hl2_le_l1]
        have h2 := mul_le_mul h1 hW2 (by positivity) (by positivity)
        have h3 := hl1_poly 3 (by decide)
        have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
        linarith only [h2, h3, hN3_nn, show 8 * l1 * (16 * 10 ^ 6 * l1 ^ 2) = 1.28 * 10 ^ 8 * l1 ^ 3 by ring]
      have h148m := mul_le_mul_of_nonneg_left h148 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 10) hCm_nn)
      have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left hN3_nn c.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn hN3_nn
      linarith only [ha, hb, hrew, h148m, hc, hN3_cm, hCmN3,
        show ((((X / L : ℕ) : ℝ) + 1) + ((jLimit : ℝ) + 1)) * (W : ℝ) ^ 2 =
          (((X / L : ℕ) : ℝ) + 1) * (W : ℝ) ^ 2 + ((jLimit : ℝ) + 1) * (W : ℝ) ^ 2 by ring,
        show 2 * 10 ^ 10 * Cm * ((N : ℝ) / l1 ^ 3) = 2 * 10 ^ 10 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 12 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hP2 : (D : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((h : ℝ) + 1) * (W : ℝ) ^ 2 ≤
        10 ^ 19 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have ha := mul_le_mul hD_simple hMW4 (by positivity) (by positivity)
      have hrew : 2 * 10 ^ 8 * ((N : ℝ) / l1 ^ 10) * (2 * 10 ^ 9 * Cm * l1 ^ 2) = 4 * 10 ^ 17 * Cm * ((N : ℝ) / l1 ^ 8) := by
        field_simp [hl1_ne]; ring
      have h8 : (N : ℝ) / l1 ^ 8 ≤ (N : ℝ) / l1 ^ 3 :=
        div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
      have hb : ((h : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 4 * 10 ^ 14 * ((N : ℝ) / l1 ^ 3) := by
        have hh1 : (h : ℝ) + 1 ≤ 2 * 10 ^ 7 * l1 ^ 10 := by
          have : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
          have : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hl1])
          linarith only [c.h2e_hi, this, show 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 by ring]
        have h1 := mul_le_mul hh1 hW2 (by positivity) (by positivity)
        have h12 := hl1_poly 12 (by decide)
        have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
        linarith only [h1, h12, hN3_nn, show 2 * 10 ^ 7 * l1 ^ 10 * (16 * 10 ^ 6 * l1 ^ 2) = 3.2 * 10 ^ 14 * l1 ^ 12 by ring]
      have h8m := mul_le_mul_of_nonneg_left h8 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 17) hCm_nn)
      have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left hN3_nn c.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn hN3_nn
      linarith only [ha, hrew, h8m, hb, hN3_cm, hCmN3,
        show 4 * 10 ^ 17 * Cm * ((N : ℝ) / l1 ^ 3) = 4 * 10 ^ 17 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 19 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 19 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hP3 : (Pdiag : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Pdiag : ℕ) : ℝ) + 2)) ≤
        10 ^ 28 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have ha : (Pdiag : ℝ) ≤ 7 * 10 ^ 9 * ((N : ℝ) / l1 ^ 10) := by
        have h1 : (Pdiag : ℝ) = 32 * (D : ℝ) + 1 := by dsimp only [Pdiag]; push_cast; ring
        have h2 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 10 := le_trans h1_div (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 10 ≤ 150)))
        linarith only [h1, hD_simple, h2]
      have hb : ((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Pdiag : ℕ) : ℝ) + 2) ≤ 10 ^ 15 * l1 ^ 5 := by
        have h1 : ((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 ≤ 7 * 10 ^ 14 * l1 ^ 5 := by
          have := mul_le_mul (show (p.B1 : ℝ) + 1 ≤ 10001 * l1 ^ 2 by nlinarith only [hB11, c.hl2_le_l1, c.hl2]) hW3 (by positivity) (by positivity)
          have hl5_nn : 0 ≤ l1 ^ 5 := pow_nonneg hl1_pos.le 5
          linarith only [this, hl5_nn, show 10001 * l1 ^ 2 * (6.4 * 10 ^ 10 * l1 ^ 3) = 6.40064 * 10 ^ 14 * l1 ^ 5 by ring]
        have h2 : (W : ℝ) * (((Nat.log 2 Pdiag : ℕ) : ℝ) + 2) ≤ 40000 * l1 ^ 5 := by
          have := mul_le_mul c.hW_hi hlogPdiag (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (by norm_num) hl1_pos.le)
          have h25 : l1 ^ 2 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          linarith only [this, h25, show 4000 * l1 * (10 * l1) = 40000 * l1 ^ 2 by ring]
        have hl5_nn : 0 ≤ l1 ^ 5 := pow_nonneg hl1_pos.le 5
        linarith only [h1, h2, hl5_nn]
      have hc := mul_le_mul ha hb (add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (pow_nonneg (Nat.cast_nonneg _) 3)) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (by norm_num)))) (mul_nonneg (by norm_num) (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 10)))
      have hrew : 7 * 10 ^ 9 * ((N : ℝ) / l1 ^ 10) * (10 ^ 15 * l1 ^ 5) = 7 * 10 ^ 24 * ((N : ℝ) / l1 ^ 5) := by
        field_simp [hl1_ne]
      have h5 : (N : ℝ) / l1 ^ 5 ≤ (N : ℝ) / l1 ^ 3 :=
        div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
      have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left hN3_nn c.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn hN3_nn
      linarith only [hc, hrew, h5, hN3_cm, hCmN3,
        show 10 ^ 28 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 28 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hP4 : (Php : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Php : ℕ) : ℝ) + 2)) +
        ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2) ≤
        10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hPhp_le : (Php : ℝ) ≤ 25 * ((N : ℝ) / l1 ^ 149) := by
        have h1 : (Php : ℝ) = (hp.length : ℝ) + 1 := by dsimp only [Php]; push_cast; ring
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ≤ (N : ℝ) / l1 ^ 149 := by
          have := mul_le_mul_of_nonneg_right hN12 hl1_pos.le
          have hrew : (N : ℝ) / l1 ^ 150 * l1 = (N : ℝ) / l1 ^ 149 := by field_simp [hl1_ne]
          linarith only [this, hrew]
        have h3 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 149 := le_trans h1_div (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 149 ≤ 150)))
        linarith only [h1, h2, h3, c.hHP_hi]
      have hbr : ((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Php : ℕ) : ℝ) + 2) ≤ 10 ^ 15 * l1 ^ 5 := by
        have h1 : ((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 ≤ 7 * 10 ^ 14 * l1 ^ 5 := by
          have := mul_le_mul (show (p.B1 : ℝ) + 1 ≤ 10001 * l1 ^ 2 by nlinarith only [hB11, c.hl2_le_l1, c.hl2]) hW3 (by positivity) (by positivity)
          have hl5_nn : 0 ≤ l1 ^ 5 := pow_nonneg hl1_pos.le 5
          linarith only [this, hl5_nn, show 10001 * l1 ^ 2 * (6.4 * 10 ^ 10 * l1 ^ 3) = 6.40064 * 10 ^ 14 * l1 ^ 5 by ring]
        have h2 : (W : ℝ) * (((Nat.log 2 Php : ℕ) : ℝ) + 2) ≤ 40000 * l1 ^ 5 := by
          have := mul_le_mul c.hW_hi hlogPhp (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (by norm_num) hl1_pos.le)
          have h25 : l1 ^ 2 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          linarith only [this, h25, show 4000 * l1 * (10 * l1) = 40000 * l1 ^ 2 by ring]
        have hl5_nn : 0 ≤ l1 ^ 5 := pow_nonneg hl1_pos.le 5
        linarith only [h1, h2, hl5_nn]
      have ha := mul_le_mul hPhp_le hbr (add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (pow_nonneg (Nat.cast_nonneg _) 3)) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (by norm_num)))) (mul_nonneg (by norm_num) (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 149)))
      have hrew1 : 25 * ((N : ℝ) / l1 ^ 149) * (10 ^ 15 * l1 ^ 5) = 25 * 10 ^ 15 * ((N : ℝ) / l1 ^ 144) := by
        field_simp [hl1_ne]
      have h144 : (N : ℝ) / l1 ^ 144 ≤ (N : ℝ) / l1 ^ 3 :=
        div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
      have hnb1 : ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2) ≤
          10 ^ 18 * ((N : ℝ) / l1 ^ 3) := by
        have h1 : (numBad : ℝ) + 1 ≤ 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
          have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hl1])
          have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
          linarith only [hNB_real, h1l, hN140]
        have h2 : ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2) ≤ 80000 * l1 ^ 3 := by
          have := mul_le_mul (mul_le_mul (show (p.B2 : ℝ) + 1 ≤ 2 * l1 by linarith only [c.hB2_hi, c.hl1]) c.hW_hi (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hl1_pos.le)) hlogNB (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (mul_nonneg (by norm_num) hl1_pos.le) (mul_nonneg (by norm_num) hl1_pos.le))
          linarith only [this, show 2 * l1 * (4000 * l1) * (10 * l1) = 80000 * l1 ^ 3 by ring]
        have h3 := mul_le_mul h1 h2 (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg _)) (add_nonneg (Nat.cast_nonneg _) (by norm_num))) (mul_nonneg (by norm_num) (add_nonneg (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)) (pow_nonneg hl1_pos.le 10)))
        have hrew2 : 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (80000 * l1 ^ 3) =
            1.6 * 10 ^ 15 * ((N : ℝ) / l1 ^ 137 + l1 ^ 13) := by field_simp [hl1_ne]; ring
        have h137 : (N : ℝ) / l1 ^ 137 ≤ (N : ℝ) / l1 ^ 3 :=
          div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
        have h13 := hl1_poly 13 (by decide)
        have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
        linarith only [h3, hrew2, h137, h13, hN3_nn,
          show ((numBad : ℝ) + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2)) =
            ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2) by ring]
      have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left hN3_nn c.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn hN3_nn
      linarith only [ha, hrew1, h144, hnb1, hN3_cm, hCmN3,
        show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
    linarith only [hP1, hP2, hP3, hP4, hCmN3,
      show 10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 12 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 19 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 19 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 28 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 28 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 29 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 29 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
  have hRest_S :
      ((S12 : ℝ) * (W : ℝ) + (S3 : ℝ) * (W : ℝ) + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ)) +
      ((D : ℝ) * (W : ℝ) + (Pdiag : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + (Php : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + ((p.B1 : ℝ) + 1) * (W : ℝ)) +
      ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) ≤
      10 ^ 19 * Cm * Mp * Stgt := by
    have hM8 : (mulTimeBound M (8 * W) : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 :=
      le_trans (Nat.cast_le.mpr (mulTimeBound_mono M (by omega : 8 * W ≤ 6000 * W))) c.hTmW_hi
    have hB1W : (p.B1 : ℝ) + (W : ℝ) ≤ 1.5 * 10 ^ 4 * l1 ^ 2 := by
      have h1 : (p.B1 : ℝ) ≤ 10000 * l1 ^ 2 := by nlinarith only [c.hB1_hi, c.hl2_le_l1, c.hl2]
      have h2 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
      linarith only [h1, h2, c.hW_hi, sq_nonneg l1]
    have h1 : (S12 : ℝ) * (W : ℝ) + (S3 : ℝ) * (W : ℝ) + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ) ≤
        2 * 10 ^ 9 * Cm * Mp * Stgt := by
      have ha := mul_le_mul (show (S12 : ℝ) + (S3 : ℝ) ≤ 20 * ((N : ℝ) / l1 ^ 150) by linarith only [hS12_S3.1, hS12_S3.2.1]) c.hW_hi (by positivity) (by positivity)
      have hrew : 20 * ((N : ℝ) / l1 ^ 150) * (4000 * l1) = 80000 * ((N : ℝ) / l1 ^ 149) := by field_simp [hl1_ne]; ring
      have h149 : (N : ℝ) / l1 ^ 149 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 149))) hN_div_l1_le
      have hb : (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 10 ^ 9 * Cm * Mp * Stgt := by
        have h1' : l1 * l2 ≤ Stgt := le_trans (le_trans (by nlinarith only [c.hl2_le_l1, hl1_pos]) (hl1_poly 2 (by decide))) hN_div_l1_le
        have h2' := mul_le_mul hM8 c.hMp_ge (Nat.cast_nonneg _) (by positivity)
        have h3' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 10 ^ 9 * Cm * Mp by positivity)
        linarith only [h2', h3', show 10 ^ 9 * Cm * l1 * l2 * Mp = 10 ^ 9 * Cm * Mp * (l1 * l2) by ring]
      have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hCm1, c.hMp1]
      have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hStgt_nn hCM
      have hCmS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hStgt_nn
      linarith only [ha, hrew, h149, hb, hS_cm, hCmS,
        show ((S12 : ℝ) + (S3 : ℝ)) * (W : ℝ) = (S12 : ℝ) * (W : ℝ) + (S3 : ℝ) * (W : ℝ) by ring,
        show 10 ^ 9 * Cm * Mp * Stgt = 10 ^ 9 * (Cm * Mp * Stgt) by ring,
        show 2 * 10 ^ 9 * Cm * Mp * Stgt = 2 * 10 ^ 9 * (Cm * Mp * Stgt) by ring]
    have h2 : (D : ℝ) * (W : ℝ) + (Pdiag : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + (Php : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + ((p.B1 : ℝ) + 1) * (W : ℝ) ≤
        10 ^ 16 * Stgt := by
      have ha : (D : ℝ) * (W : ℝ) ≤ 8 * 10 ^ 11 * Stgt := by
        have := mul_le_mul hD_simple c.hW_hi (by positivity) (by positivity)
        have hrew : 2 * 10 ^ 8 * ((N : ℝ) / l1 ^ 10) * (4000 * l1) = 8 * 10 ^ 11 * ((N : ℝ) / l1 ^ 9) := by field_simp [hl1_ne]; ring
        have h9 : (N : ℝ) / l1 ^ 9 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 9))) hN_div_l1_le
        linarith only [this, hrew, h9]
      have hb : (Pdiag : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) ≤ 2 * 10 ^ 14 * Stgt := by
        have hP : (Pdiag : ℝ) ≤ 7 * 10 ^ 9 * ((N : ℝ) / l1 ^ 10) := by
          have h1' : (Pdiag : ℝ) = 32 * (D : ℝ) + 1 := by dsimp only [Pdiag]; push_cast; ring
          have h2' : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 10 := le_trans h1_div (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 10 ≤ 150)))
          linarith only [h1', hD_simple, h2']
        have := mul_le_mul hP hB1W (by positivity) (by positivity)
        have hrew : 7 * 10 ^ 9 * ((N : ℝ) / l1 ^ 10) * (1.5 * 10 ^ 4 * l1 ^ 2) = 1.05 * 10 ^ 14 * ((N : ℝ) / l1 ^ 8) := by field_simp [hl1_ne]; ring
        have h8 : (N : ℝ) / l1 ^ 8 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 8))) hN_div_l1_le
        linarith only [this, hrew, h8, hStgt_nn]
      have hc : (Php : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) ≤ 10 ^ 6 * Stgt := by
        have hPhp_le : (Php : ℝ) ≤ 25 * ((N : ℝ) / l1 ^ 149) := by
          have h1' : (Php : ℝ) = (hp.length : ℝ) + 1 := by dsimp only [Php]; push_cast; ring
          have h2' : (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ≤ (N : ℝ) / l1 ^ 149 := by
            have := mul_le_mul_of_nonneg_right hN12 hl1_pos.le
            have hrew : (N : ℝ) / l1 ^ 150 * l1 = (N : ℝ) / l1 ^ 149 := by field_simp [hl1_ne]
            linarith only [this, hrew]
          have h3' : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 149 := le_trans h1_div (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 149 ≤ 150)))
          linarith only [h1', h2', h3', c.hHP_hi]
        have := mul_le_mul hPhp_le hB1W (by positivity) (by positivity)
        have hrew : 25 * ((N : ℝ) / l1 ^ 149) * (1.5 * 10 ^ 4 * l1 ^ 2) = 3.75 * 10 ^ 5 * ((N : ℝ) / l1 ^ 147) := by field_simp [hl1_ne]; ring
        have h147 : (N : ℝ) / l1 ^ 147 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 147))) hN_div_l1_le
        linarith only [this, hrew, h147, hStgt_nn]
      have hd' : ((p.B1 : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 8 * Stgt := by
        have := mul_le_mul (show (p.B1 : ℝ) + 1 ≤ 10001 * l1 ^ 2 by nlinarith only [hB11, c.hl2_le_l1, c.hl2]) c.hW_hi (by positivity) (by positivity)
        have h3 := le_trans (hl1_poly 3 (by decide)) hN_div_l1_le
        linarith only [this, h3, hStgt_nn, show 10001 * l1 ^ 2 * (4000 * l1) = 40004000 * l1 ^ 3 by ring]
      linarith only [ha, hb, hc, hd', hStgt_nn]
    have h3 : ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 15 * Stgt := by
      have ha : (numBad : ℝ) + 1 ≤ 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hl1])
        have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
        linarith only [hNB_real, h1l, hN140]
      have hb : ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 8000 * l1 ^ 2 := by
        have := mul_le_mul (show (p.B2 : ℝ) + 1 ≤ 2 * l1 by linarith only [c.hB2_hi, c.hl1]) c.hW_hi (by positivity) (by positivity)
        linarith only [this, show 2 * l1 * (4000 * l1) = 8000 * l1 ^ 2 by ring]
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      have hrew : 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (8000 * l1 ^ 2) =
          1.6 * 10 ^ 14 * ((N : ℝ) / l1 ^ 138 + l1 ^ 12) := by field_simp [hl1_ne]; ring
      have h138 : (N : ℝ) / l1 ^ 138 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 138))) hN_div_l1_le
      have h12 : l1 ^ 12 ≤ Stgt := le_trans (hl1_poly 12 (by decide)) hN_div_l1_le
      linarith only [hc, hrew, h138, h12, hStgt_nn,
        show ((numBad : ℝ) + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ)) = ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) by ring]
    have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hCm1, c.hMp1]
    have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hStgt_nn hCM
    have hCmS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hStgt_nn
    linarith only [h1, h2, h3, hS_cm, hCmS,
      show 2 * 10 ^ 9 * Cm * Mp * Stgt = 2 * 10 ^ 9 * (Cm * Mp * Stgt) by ring,
      show 10 ^ 19 * Cm * Mp * Stgt = 10 ^ 19 * (Cm * Mp * Stgt) by ring]
  have hcastT : (evalIntervalBT M cp cpNear X L e L2 W ρ1 ρ3 hp : ℝ) =
      (((numW1 : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (W : ℝ)) +
      (((if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (mcTimeBudget M cp L ((X / L) * L) (h12BoundaryPair 4 X L) W ρ1 ρ3 : ℝ) +
       ((if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (mcTimeBudget M cp L ((X / L) * L) (h12BoundaryPair 2 X L) W ρ1 ρ3 : ℝ) +
       ((if 2 * L ≤ 2 * X then mcTimeBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (h3NearBT M cpNear X L yI e L2 W ρ1 ρ3 : ℝ)) +
      (((S12 : ℝ) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ)) + (((X / L : ℕ) : ℝ) + 1) * (W : ℝ) ^ 2) +
       ((S3 : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((jLimit : ℝ) + 1) * (W : ℝ) ^ 2) +
       ((D : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((h : ℝ) + 1) * (W : ℝ) ^ 2) +
       (Pdiag : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Pdiag : ℕ) : ℝ) + 2)) +
       (Php : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Php : ℕ) : ℝ) + 2)) +
       ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2)) := by
    unfold evalIntervalBT
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    dsimp only [numW1, jLimit, yI, h, S12, S3, D, Pdiag, Php, numBad]
    rw [hcpW1, hcpB1, hcpB2]
    push_cast; ring
  have hcastS : (evalIntervalBS M cp cpNear X L e L2 W ρ1 ρ3 hp : ℝ) =
      (((numW1 : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (W : ℝ)) +
      (((if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (mcSpaceBudget M cp L ((X / L) * L) (h12BoundaryPair 4 X L) W ρ1 ρ3 : ℝ) +
       ((if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (mcSpaceBudget M cp L ((X / L) * L) (h12BoundaryPair 2 X L) W ρ1 ρ3 : ℝ) +
       ((if 2 * L ≤ 2 * X then mcSpaceBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (h3NearBS M cpNear X L yI e L2 W ρ1 ρ3 : ℝ)) +
      (((S12 : ℝ) * (W : ℝ) + (S3 : ℝ) * (W : ℝ) + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ)) +
       ((D : ℝ) * (W : ℝ) + (Pdiag : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + (Php : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + ((p.B1 : ℝ) + 1) * (W : ℝ)) +
       ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ)) := by
    unfold evalIntervalBS
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    dsimp only [numW1, jLimit, yI, h, S12, S3, D, Pdiag, Php, numBad]
    rw [hcpW1, hcpB1, hcpB2]
    push_cast; ring
  have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hCm1, c.hMp1]
  refine ⟨?_, ?_⟩
  · rw [hcastT]
    change _ ≤ 10 ^ 33 * Cm * Tgt
    have hT_cm : Tgt ≤ Cm * Tgt := le_mul_of_one_le_left hTgt_nn c.hCm1
    have hT3m := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 29) hCm_nn)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    linarith only [hInit_TB.1, hM1T, hM2T, hM3T, hM4T, hM5T, hM6T, hRest_T, hT_cm, hT3m, hCmT,
      show 10 ^ 32 * Cm * Tgt = 10 ^ 32 * (Cm * Tgt) by ring,
      show 10 ^ 29 * Cm * Tgt = 10 ^ 29 * (Cm * Tgt) by ring,
      show 10 ^ 33 * Cm * Tgt = 10 ^ 33 * (Cm * Tgt) by ring]
  · rw [hcastS]
    change _ ≤ 10 ^ 22 * Cm * Mp * Stgt
    have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hStgt_nn hCM
    have hCmS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hStgt_nn
    linarith only [hInit_TB.2, hM1S, hM2S, hM3S, hM4S, hM5S, hM6S, hRest_S, hS_cm, hCmS,
      show 10 ^ 20 * Cm * Mp * Stgt = 10 ^ 20 * (Cm * Mp * Stgt) by ring,
      show 10 ^ 19 * Cm * Mp * Stgt = 10 ^ 19 * (Cm * Mp * Stgt) by ring,
      show 10 ^ 22 * Cm * Mp * Stgt = 10 ^ 22 * (Cm * Mp * Stgt) by ring]

/-! ## Section 3: Eventual `Thm2ConvCtx` & Master Phase 5 Asymptotic Theorems -/

set_option maxHeartbeats 1200000 in
/-- Eventually for large `N`, `Thm2ConvCtx M N Cm Mp κ'` holds! -/
lemma eventually_thm2ConvCtx
    {κ : ℝ} (hκ : 0 < κ) {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    ∃ Cm Mp κ' : ℝ, 1 ≤ Cm ∧ 1 ≤ Mp ∧ 0 < κ' ∧ κ' ≤ 1 / 2 ∧
      ∀ᶠ N : ℕ in atTop, Thm2ConvCtx M N Cm Mp κ' := by
  set κ' := min κ (1 / 2)
  have hκ'_pos : 0 < κ' := lt_min hκ (by norm_num)
  have hκ'_le : κ' ≤ 1 / 2 := min_le_right _ _
  have hκ'_le_κ : κ' ≤ κ := min_le_left _ _
  have hM' : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ')) := by
    refine hM.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 4] with k hk4
    have hlog1 : 1 ≤ Real.log (k : ℝ) := by
      have : Real.exp 1 ≤ (k : ℝ) := by
        have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) this
    have hpow : (Real.log (k : ℝ)) ^ (1 - κ) ≤ (Real.log (k : ℝ)) ^ (1 - κ') :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg (by linarith) _)),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k)
  obtain ⟨Cm, hCm1, hMul_k, hMul_all, _⟩ := mulTimeBound_global_bounds M hκ'_pos hM'
  set Mp : ℝ := (maxPushCount M.tm : ℝ) + 1
  have hMp1 : 1 ≤ Mp := by dsimp only [Mp]; linarith [Nat.cast_nonneg (α := ℝ) (maxPushCount M.tm)]
  have hMp_ge : (maxPushCount M.tm : ℝ) ≤ Mp := by dsimp only [Mp]; linarith
  have h150_ev : ∀ᶠ N : ℕ in atTop, (log1 (N : ℝ)) ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 600)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    filter_upwards [eventually_ge_atTop 10,
                    tendsto_natCast_atTop_atTop.eventually (hlo.bound zero_lt_one),
                    tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N hN hb hl1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    change 2 ≤ Real.log (N : ℝ) at hl1
    rw [one_mul, Real.norm_of_nonneg (by linarith only [hl1]), Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hb
    calc (log1 (N : ℝ)) ^ 150 ≤ ((N : ℝ) ^ ((1 : ℝ) / 600)) ^ 150 := pow_le_pow_left₀ (by linarith only [hl1]) hb 150
      _ = (N : ℝ) ^ (((1 : ℝ) / 600) * (150 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by congr 1; norm_num
  refine ⟨Cm, Mp, κ', hCm1, hMp1, hκ'_pos, hκ'_le, ?_⟩
  filter_upwards [eventually_thm2Params_basic, h150_ev] with N hbas h150
  dsimp only at hbas
  rcases hbas with ⟨hN, hl1, hl2, hl3, hguard, hn_lo, hn_hi, hN1_lo, hN1_hi, hR1_lo, hR1_hi,
    hR2_hi, hR3_hi, hR4_hi, hB1_hi, hB2_lo, hB2_hi, hW1_lo, hW1_hi, hW2_lo, _, hW3_lo, hW3_hi,
    hL1_hi, hbitN_hi, hW_hi, he_hi, h2e_hi, hrho3, _, hW3_N⟩
  set p := computeSieveParams N
  set cp := thm2OuterConvParams p; set cpNear := thm2NearConvParams p
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hl2_pos : 0 < l2 := by linarith only [hl2]
  have hl3_pos : 0 < l3 := by linarith only [hl3]
  have hCm_nn : 0 ≤ Cm := by linarith only [hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [hMp1]
  have hl2_le_l1 : l2 ≤ l1 := by
    have h := Real.add_one_le_exp l2
    have heq : Real.exp l2 = l1 := Real.exp_log (show 0 < log1 (N : ℝ) from hl1_pos)
    linarith only [h, heq]
  have hl3_le_l2 : l3 ≤ l2 := by
    have h := Real.add_one_le_exp l3
    have heq : Real.exp l3 = l2 := Real.exp_log (show 0 < log2 (N : ℝ) from hl2_pos)
    linarith only [h, heq]
  have hg := (thm2FastGuard_eq_true_iff N p).mp hguard
  rcases hg with ⟨_, hN_lt_n, hN1_ge1, hW1_ge1, _, hW3_ge1, hQ_ge1, _, hR2_ge2, _, _, hB1_ge1, hB2_ge1, _,
    hQW1_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, hcpJ_le, hcpNearJ_le, hW_cp_ge, _, _, hB2R4_le, _⟩
  have hW1_pos : (0 : ℝ) < (p.W1 : ℝ) := by exact_mod_cast hW1_ge1
  have hQ_pos : (0 : ℝ) < (p.Q : ℝ) := by exact_mod_cast hQ_ge1
  have hB2_pos : (0 : ℝ) < (p.B2 : ℝ) := by exact_mod_cast hB2_ge1
  have hW3_pos : (0 : ℝ) < (p.W3 : ℝ) := by exact_mod_cast hW3_ge1
  have h2e_lo : (l1 / 2) ^ 10 ≤ ((2 ^ thm2NearE p : ℕ) : ℝ) := by
    have h1 : p.N1hat ^ 10 ≤ 2 ^ thm2NearE p := by
      have ha : p.N1hat ≤ 2 ^ (natEnc p.N1hat).length := le_of_lt (TapeSubroutines.lt_two_pow_natEnc_length p.N1hat)
      have hb : p.N1hat ^ 10 ≤ (2 ^ (natEnc p.N1hat).length) ^ 10 := Nat.pow_le_pow_left ha 10
      rw [← pow_mul, mul_comm] at hb
      have hc : 10 * (natEnc p.N1hat).length ≤ thm2NearE p := by unfold thm2NearE; omega
      exact le_trans hb (Nat.pow_le_pow_right (by decide) hc)
    have hcast : (p.N1hat : ℝ) ^ 10 ≤ ((2 ^ thm2NearE p : ℕ) : ℝ) := by exact_mod_cast h1
    exact le_trans (pow_le_pow_left₀ (by linarith only [hl1_pos]) hN1_lo 10) hcast
  have hB3_eq : (cpB3 cp : ℝ) ≤ 300 * l1 := by
    have hB2R4 : (p.B2 : ℝ) * (p.R4 : ℝ) ≤ (p.N1hat : ℝ) := by exact_mod_cast hB2R4_le
    have hdef : cpB3 cp = 2 * (12 * thm2ConvBitN p + 2 * p.B2 * p.R4 + 80) + 20 * thm2ConvBitN p + 4 * p.B2 * p.R4 + 100 := rfl
    have hcast : (cpB3 cp : ℝ) = 44 * (thm2ConvBitN p : ℝ) + 8 * ((p.B2 : ℝ) * (p.R4 : ℝ)) + 260 := by
      rw [hdef]; push_cast; ring
    linarith only [hcast, hbitN_hi, hB2R4, hN1_hi, hl1]
  have hB3_near_eq : (cpB3 cpNear : ℝ) ≤ 300 * l1 := hB3_eq
  have h4n_len_le : ((natEnc (4 * p.n)).length : ℝ) ≤ 4 * l1 := by
    have h4n_pos : 1 ≤ 4 * p.n := by omega
    have hlen := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one h4n_pos
    have hlog4n : Real.log ((4 * p.n : ℕ) : ℝ) ≤ l1 + 3 := by
      have h1 : ((4 * p.n : ℕ) : ℝ) ≤ 8 * (N : ℝ) := by push_cast; linarith only [hn_hi]
      calc Real.log ((4 * p.n : ℕ) : ℝ) ≤ Real.log (8 * (N : ℝ)) :=
            Real.log_le_log (by exact_mod_cast (show 0 < 4 * p.n by omega)) h1
        _ = Real.log 8 + l1 := by rw [Real.log_mul (by norm_num) hN_pos.ne']; rfl
        _ ≤ l1 + 3 := by
            have h8 : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
            linarith only [h8, Real.log_two_lt_d9]
    have hdiv : Real.log ((4 * p.n : ℕ) : ℝ) / Real.log 2 ≤ 2 * (l1 + 3) := by
      rw [div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
      have hlog2 := Real.log_two_gt_d9
      nlinarith only [hlog4n, hlog2, hl1]
    change ((natEnc (4 * p.n)).length : ℝ) ≤ _ at hlen
    linarith only [hlen, hdiv, hl1]
  have hS_hi : (cpS cp : ℝ) ≤ 4 * l1 := by
    have hs : cpS cp ≤ (natEnc (4 * p.n)).length := by
      have h1 : 2 ^ cpS cp ≤ 4 * p.n := hcpJ_le
      have h2 : 4 * p.n < 2 ^ (natEnc (4 * p.n)).length := TapeSubroutines.lt_two_pow_natEnc_length (4 * p.n)
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2))
    exact le_trans (by exact_mod_cast hs) h4n_len_le
  have hS_near_hi : (cpS cpNear : ℝ) ≤ 4 * l1 := by
    have hs : cpS cpNear ≤ (natEnc (4 * p.n)).length := by
      have h1 : 2 ^ cpS cpNear ≤ 4 * p.n := hcpNearJ_le
      have h2 : 4 * p.n < 2 ^ (natEnc (4 * p.n)).length := TapeSubroutines.lt_two_pow_natEnc_length (4 * p.n)
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2))
    exact le_trans (by exact_mod_cast hs) h4n_len_le
  have hJ_hi : (cpJ cp : ℝ) ≤ 10 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 4 := by
    have hB2W3_pos : 0 < p.B2 * p.W3 := Nat.mul_pos hB2_ge1 hW3_ge1
    have hP_pos : 1 ≤ cpP cp := by
      dsimp only [cp, thm2OuterConvParams, cpP]; simp only [Nat.ne_of_gt hB2W3_pos, ↓reduceIte]; exact le_max_left _ _
    have hJ4P : cpJ cp ≤ 4 * cpP cp := two_pow_max_natEnc_two_mul_le hP_pos
    have hP_le : (cpP cp : ℝ) ≤ 2 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 1 := by
      have hP_def : cpP cp = max 1 ((2 * p.L1) / (p.B2 * p.W3)) := by
        dsimp only [cp, thm2OuterConvParams, cpP]; simp only [Nat.ne_of_gt hB2W3_pos, ↓reduceIte]
      rw [hP_def]
      have hdiv : (((2 * p.L1) / (p.B2 * p.W3) : ℕ) : ℝ) ≤ 2 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have := Nat.div_mul_le_self (2 * p.L1) (p.B2 * p.W3)
        have hcast : (((2 * p.L1) / (p.B2 * p.W3) : ℕ) : ℝ) * ((p.B2 * p.W3 : ℕ) : ℝ) ≤ ((2 * p.L1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hcast : ((max 1 ((2 * p.L1) / (p.B2 * p.W3)) : ℕ) : ℝ) = max 1 (((2 * p.L1) / (p.B2 * p.W3) : ℕ) : ℝ) := by
        push_cast [Nat.cast_max]; rfl
      have hnn_d : 0 ≤ 2 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) := by positivity
      rw [hcast]; exact max_le (by linarith only [hnn_d]) (by linarith only [hdiv])
    have hcast : (cpJ cp : ℝ) ≤ 4 * (cpP cp : ℝ) := by exact_mod_cast hJ4P
    have hnn_d : 0 ≤ (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) := by positivity
    linarith only [hcast, hP_le, hnn_d,
      show 2 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) = 2 * ((p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ))) by ring,
      show 10 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) = 10 * ((p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ))) by ring]
  have hPnear_le : (thm2NearP p : ℝ) ≤ 8 * (p.L1 : ℝ) / (((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ)) + 4 := by
    set unit := 2 * 2 ^ thm2NearE p * p.B2 * p.W3
    have hunit_pos : 0 < unit :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) Nat.one_le_two_pow) hB2_ge1) hW3_ge1
    have hdef : thm2NearP p = 2 * max 1 ((4 * p.L1 + unit - 1) / unit) := by
      unfold thm2NearP; dsimp only; exact ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_gt hunit_pos))
    have hq_le : (4 * p.L1 + unit - 1) / unit ≤ 4 * p.L1 / unit + 1 := by
      have : 4 * p.L1 + unit - 1 ≤ 4 * p.L1 + unit := by omega
      have h1 := Nat.div_le_div_right (c := unit) this
      rw [Nat.add_div_right _ hunit_pos] at h1; exact h1
    have hnat : thm2NearP p ≤ 2 * (4 * p.L1 / unit + 1) := by
      rw [hdef]
      have hm : max 1 ((4 * p.L1 + unit - 1) / unit) ≤ 4 * p.L1 / unit + 1 := max_le (Nat.succ_pos _) hq_le
      omega
    have hdiv : ((4 * p.L1 / unit : ℕ) : ℝ) ≤ 4 * (p.L1 : ℝ) / (unit : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hunit_pos)]
      have := Nat.div_mul_le_self (4 * p.L1) unit
      have hcast : ((4 * p.L1 / unit : ℕ) : ℝ) * (unit : ℝ) ≤ ((4 * p.L1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith only [hcast]
    have hcast : (thm2NearP p : ℝ) ≤ 2 * (((4 * p.L1 / unit : ℕ) : ℝ) + 1) := by
      have h := Nat.cast_le (α := ℝ).mpr hnat; push_cast at h; exact h
    have hunitR : (unit : ℝ) = 2 * ((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ) := by
      dsimp only [unit]; push_cast; ring
    have hrew : 2 * (4 * (p.L1 : ℝ) / (unit : ℝ)) = 4 * (p.L1 : ℝ) / (((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ)) := by
      rw [hunitR]; field_simp [(by positivity : (0 : ℝ) < ((2 ^ thm2NearE p : ℕ) : ℝ)).ne', hB2_pos.ne', hW3_pos.ne']
    have hnn : 0 ≤ (p.L1 : ℝ) / (((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ)) := by positivity
    linarith only [hcast, hdiv, hrew, hnn,
      show 8 * (p.L1 : ℝ) / (((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ)) =
        8 * ((p.L1 : ℝ) / (((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ))) by ring,
      show 4 * (p.L1 : ℝ) / (((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ)) =
        4 * ((p.L1 : ℝ) / (((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ))) by ring]
  have hJ_near_hi : ((2 ^ thm2NearE p : ℕ) : ℝ) * (cpJ cpNear : ℝ) ≤
      32 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * ((2 ^ thm2NearE p : ℕ) : ℝ) := by
    have hP_pos : 1 ≤ cpP cpNear := by
      dsimp only [cpNear, thm2NearConvParams, cpP, thm2NearP]; split_ifs
      · omega
      · exact le_trans (le_max_left 1 _) (Nat.le_mul_of_pos_left _ (by decide))
    have hJ4P : (cpJ cpNear : ℝ) ≤ 4 * (thm2NearP p : ℝ) := by exact_mod_cast two_pow_max_natEnc_two_mul_le hP_pos
    have hJ_le : (cpJ cpNear : ℝ) ≤ 4 * (8 * (p.L1 : ℝ) / (((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ)) + 4) := by
      linarith only [hJ4P, hPnear_le]
    have h1 := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ ((2 ^ thm2NearE p : ℕ) : ℝ))
    have hrew : ((2 ^ thm2NearE p : ℕ) : ℝ) * (4 * (8 * (p.L1 : ℝ) / (((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ)) + 4)) =
        32 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * ((2 ^ thm2NearE p : ℕ) : ℝ) := by
      field_simp [(by positivity : (0 : ℝ) < ((2 ^ thm2NearE p : ℕ) : ℝ)).ne']; ring
    linarith only [h1, hrew]
  have hL2_hi : (thm2NearL2 p : ℝ) ≤
      8 * (p.L1 : ℝ) / ((2 ^ thm2NearE p : ℕ) : ℝ) + 4 * (p.B2 : ℝ) * (p.W3 : ℝ) := by
    have hcast : (thm2NearL2 p : ℝ) = (thm2NearP p : ℝ) * ((p.B2 : ℝ) * (p.W3 : ℝ)) := by
      unfold thm2NearL2; push_cast; ring
    rw [hcast]
    have h1 := mul_le_mul_of_nonneg_right hPnear_le (show 0 ≤ (p.B2 : ℝ) * (p.W3 : ℝ) by positivity)
    have hrew : (8 * (p.L1 : ℝ) / (((2 ^ thm2NearE p : ℕ) : ℝ) * (p.B2 : ℝ) * (p.W3 : ℝ)) + 4) * ((p.B2 : ℝ) * (p.W3 : ℝ)) =
        8 * (p.L1 : ℝ) / ((2 ^ thm2NearE p : ℕ) : ℝ) + 4 * (p.B2 : ℝ) * (p.W3 : ℝ) := by
      field_simp [hB2_pos.ne', hW3_pos.ne']
    linarith only [h1, hrew]
  have hChMax_hi : (stage2ChCostMax p.W1 p.B1 p.R2 p.irredF2 : ℝ) ≤ 10 ^ 6 * l1 ^ 2 := by
    have hB1l : ((natEnc p.B1).length : ℝ) + 1 ≤ 4 * l2 := by
      have hb := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hB1_ge1
      have hlogB1 : Real.log (p.B1 : ℝ) ≤ 2 * l2 := by
        have h1' : (p.B1 : ℝ) ≤ Real.exp (2 * l2) := by
          have hl2_div : 100 * l2 ≤ l1 := by
            have h3 : l2 ≤ 3 * l1 ^ ((1 : ℝ) / 3) := by
              have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hl1_pos ((1 : ℝ) / 3))
              rw [Real.log_rpow hl1_pos] at h
              change Real.log l1 ≤ 3 * l1 ^ ((1 : ℝ) / 3); linarith only [h]
            have hcube : (300 * l1 ^ ((1 : ℝ) / 3)) ^ 3 ≤ l1 ^ 3 := by
              have hc : (300 * l1 ^ ((1 : ℝ) / 3)) ^ 3 = 27 * 10 ^ 6 * l1 := by
                rw [mul_pow, ← Real.rpow_natCast (l1 ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hl1_pos.le]; norm_num
              rw [hc]
              have hsq : (27 * 10 ^ 6 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hl1]
              nlinarith only [hsq, hl1_pos]
            have h300 : 300 * l1 ^ ((1 : ℝ) / 3) ≤ l1 := by
              by_contra hlt; push Not at hlt
              have hsq : l1 ^ 2 < (300 * l1 ^ ((1 : ℝ) / 3)) ^ 2 := by nlinarith only [hlt, hl1_pos]
              have hlt3 : l1 ^ 3 < (300 * l1 ^ ((1 : ℝ) / 3)) ^ 3 := by nlinarith only [hsq, hlt, hl1_pos]
              linarith only [hcube, hlt3]
            linarith only [h3, h300]
          have hB1_sq : (p.B1 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hB1_hi, hl2_div, hl2, hl1]
          have h2' : l1 ^ 2 = Real.exp (2 * l2) := by
            calc l1 ^ 2 = Real.exp (Real.log (l1 ^ 2)) := (Real.exp_log (sq_pos_of_pos hl1_pos)).symm
              _ = Real.exp (2 * l2) := by rw [Real.log_pow]; dsimp only [l2, log2, l1, log1]; norm_num
          linarith only [hB1_sq, h2']
        calc Real.log (p.B1 : ℝ) ≤ Real.log (Real.exp (2 * l2)) := Real.log_le_log (by exact_mod_cast hB1_ge1) h1'
          _ = 2 * l2 := Real.log_exp _
      have hdiv : Real.log (p.B1 : ℝ) / Real.log 2 ≤ 4 * l2 - 3 := by
        rw [div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
        have := Real.log_two_gt_d9; nlinarith only [hlogB1, this, hl2]
      change ((natEnc p.B1).length : ℝ) ≤ _ at hb; linarith only [hb, hdiv]
    have hW1_R2_P : ((natEnc p.W1).length : ℝ) + ((natEnc p.R2).length : ℝ) + ((natEnc p.irredF2).length : ℝ) + 2 ≤ 20 * l2 := by
      have hW1b : ((natEnc p.W1).length : ℝ) ≤ 2 * l2 + 1 := by
        have hb := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hW1_ge1
        have hW1_l1 : (p.W1 : ℝ) ≤ l1 := by linarith only [hW1_hi, hl1]
        have hlog : Real.log (p.W1 : ℝ) ≤ l2 := Real.log_le_log hW1_pos hW1_l1
        have hdiv : Real.log (p.W1 : ℝ) / Real.log 2 ≤ 2 * l2 := by
          rw [div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
          have := Real.log_two_gt_d9; nlinarith only [hlog, this, hl2]
        change ((natEnc p.W1).length : ℝ) ≤ _ at hb; linarith only [hb, hdiv]
      have hR2b : ((natEnc p.R2).length : ℝ) ≤ 2 * l2 := by
        have hb := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega : 1 ≤ p.R2)
        have hR2_l1 : (p.R2 : ℝ) ≤ l1 := by
          have hl2_div : 4 * l2 ≤ l1 := by
            have h3 : l2 ≤ 3 * l1 ^ ((1 : ℝ) / 3) := by
              have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hl1_pos ((1 : ℝ) / 3))
              rw [Real.log_rpow hl1_pos] at h
              change Real.log l1 ≤ 3 * l1 ^ ((1 : ℝ) / 3); linarith only [h]
            have hcube : (12 * l1 ^ ((1 : ℝ) / 3)) ^ 3 ≤ l1 ^ 3 := by
              have hc : (12 * l1 ^ ((1 : ℝ) / 3)) ^ 3 = 1728 * l1 := by
                rw [mul_pow, ← Real.rpow_natCast (l1 ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hl1_pos.le]; norm_num
              rw [hc]
              have hsq : (1728 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hl1]
              nlinarith only [hsq, hl1_pos]
            have h12 : 12 * l1 ^ ((1 : ℝ) / 3) ≤ l1 := by
              by_contra hlt; push Not at hlt
              have hsq : l1 ^ 2 < (12 * l1 ^ ((1 : ℝ) / 3)) ^ 2 := by nlinarith only [hlt, hl1_pos]
              have hlt3 : l1 ^ 3 < (12 * l1 ^ ((1 : ℝ) / 3)) ^ 3 := by nlinarith only [hsq, hlt, hl1_pos]
              linarith only [hcube, hlt3]
            linarith only [h3, h12]
          linarith only [hR2_hi, hl2_div]
        have hlog : Real.log (p.R2 : ℝ) ≤ l2 := Real.log_le_log (by exact_mod_cast (show 0 < p.R2 by omega)) hR2_l1
        have hdiv : Real.log (p.R2 : ℝ) / Real.log 2 ≤ 2 * l2 - 1 := by
          rw [div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
          have := Real.log_two_gt_d9; nlinarith only [hlog, this, hl2]
        change ((natEnc p.R2).length : ℝ) ≤ _ at hb; linarith only [hb, hdiv]
      have hP2b : ((natEnc p.irredF2).length : ℝ) ≤ 5 * l2 := by
        have hlt : p.irredF2 < 2 ^ (p.R2 + 1) := (computeSieveParams_irredF2_spec N).2.1
        have hsz : (natEnc p.irredF2).length ≤ p.R2 + 1 := by rw [natEnc_length]; exact Nat.size_le.mpr hlt
        have hcast : ((natEnc p.irredF2).length : ℝ) ≤ (p.R2 : ℝ) + 1 := by exact_mod_cast hsz
        linarith only [hcast, hR2_hi, hl2]
      linarith only [hW1b, hR2b, hP2b, hl2]
    have hcast : (stage2ChCostMax p.W1 p.B1 p.R2 p.irredF2 : ℝ) =
        (((natEnc p.B1).length : ℝ) + 1) *
          (((natEnc p.W1).length : ℝ) + ((natEnc p.R2).length : ℝ) + ((natEnc p.irredF2).length : ℝ) + 2) ^ 2 +
        (((natEnc p.B1).length : ℝ) + 1) ^ 2 + 1 := by
      unfold stage2ChCostMax; push_cast; ring
    rw [hcast]
    have h1 : 4 * l2 * (20 * l2) ^ 2 = 1600 * l2 ^ 3 := by ring
    have h2 : l2 ^ 3 ≤ l1 ^ 2 := by
      have ha : l2 / 3 ≤ l1 ^ ((1 : ℝ) / 3) := by
        have h1' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hl1_pos ((1 : ℝ) / 3))
        rw [Real.log_rpow hl1_pos] at h1'
        change Real.log l1 / 3 ≤ l1 ^ ((1 : ℝ) / 3); linarith only [h1']
      have hb : (l2 / 3) ^ 3 ≤ (l1 ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) ha 3
      rw [← Real.rpow_natCast (l1 ^ _), ← Real.rpow_mul hl1_pos.le] at hb
      have hsimp : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num
      rw [hsimp, Real.rpow_one] at hb
      have h27 : l2 ^ 3 ≤ 27 * l1 := by linarith only [hb, show (l2 / 3) ^ 3 = l2 ^ 3 / 27 by ring]
      nlinarith only [h27, hl1]
    have hprod := mul_le_mul hB1l (pow_le_pow_left₀ (by positivity) hW1_R2_P 2) (by positivity) (by positivity)
    have hB1sq : (((natEnc p.B1).length : ℝ) + 1) ^ 2 ≤ 16 * l2 ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hB1l 2
      linarith only [h, show (4 * l2) ^ 2 = 16 * l2 ^ 2 by ring]
    have hl2_sq : l2 ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hl2_pos.le hl2_le_l1 2
    nlinarith only [hprod, h1, h2, hB1sq, hl2_sq, hl1]
  have hTmW_hi : (mulTimeBound M (6000 * thm2WorkW p) : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 := by
    have ha := hMul_all (6000 * thm2WorkW p)
    have h1 : ((6000 * thm2WorkW p : ℕ) : ℝ) + 1 ≤ 2.5 * 10 ^ 7 * l1 := by push_cast; linarith only [hW_hi, hl1]
    have hlog : Real.log (((6000 * thm2WorkW p : ℕ) : ℝ) + 2) + 1 ≤ 20 * l2 := by
      have h2 : ((6000 * thm2WorkW p : ℕ) : ℝ) + 2 ≤ l1 ^ 3 := by
        have hsq : (2.6 * 10 ^ 7 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hl1]
        have hcb : (2.6 * 10 ^ 7 : ℝ) * l1 ≤ l1 ^ 3 := by nlinarith only [hsq, hl1_pos]
        push_cast at h1 ⊢; linarith only [h1, hcb, hl1]
      have h3 : Real.log (((6000 * thm2WorkW p : ℕ) : ℝ) + 2) ≤ 3 * l2 := by
        calc Real.log (((6000 * thm2WorkW p : ℕ) : ℝ) + 2) ≤ Real.log (l1 ^ 3) := Real.log_le_log (by positivity) h2
          _ = 3 * l2 := by rw [Real.log_pow]; dsimp only [l2, log2, l1, log1]; push_cast; ring
      linarith only [h3, hl2]
    have hlog_nn : 0 ≤ Real.log (((6000 * thm2WorkW p : ℕ) : ℝ) + 2) + 1 :=
      add_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (6000 * thm2WorkW p)])) (by norm_num)
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm_nn) hlog hlog_nn (mul_nonneg hCm_nn (by linarith only [hl1_pos]))
    have hnn : 0 ≤ Cm * l1 * l2 := mul_nonneg (mul_nonneg hCm_nn hl1_pos.le) hl2_pos.le
    linarith only [ha, hprod, hnn, show Cm * (2.5 * 10 ^ 7 * l1) * (20 * l2) = 5 * 10 ^ 8 * Cm * l1 * l2 by ring]
  have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
    have : p.Q ≤ p.W3 := by rw [← hQW1_eq]; exact Nat.le_mul_of_pos_right p.Q hW1_ge1
    exact_mod_cast this
  have hTmS2_hi : (mulTimeBound M (2 * p.Q * cpB3 cp) : ℝ) ≤ 10 ^ 5 * Cm * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 := by
    have hge3 : 3 ≤ 2 * p.Q * cpB3 cp := by
      have hQ1 : 1 ≤ p.Q := hQ_ge1
      have hB3_ge : 100 ≤ cpB3 cp := by dsimp only [cp, thm2OuterConvParams, cpB3, thm2ConvB3]; omega
      nlinarith only [hQ1, hB3_ge]
    have ha := hMul_k (2 * p.Q * cpB3 cp) hge3
    have hlog : Real.log ((2 * p.Q * cpB3 cp : ℕ) : ℝ) ≤ 50 * l2 * l3 := by
      have h1 : ((2 * p.Q * cpB3 cp : ℕ) : ℝ) ≤ Real.exp (45 * l2 * l3) * (600 * l1) := by
        push_cast
        have := mul_le_mul (le_trans hQ_le_W3 hW3_hi) hB3_eq (Nat.cast_nonneg _) (Real.exp_pos _).le
        linarith [show 2 * (p.Q : ℝ) * (cpB3 cp : ℝ) = 2 * ((p.Q : ℝ) * (cpB3 cp : ℝ)) by ring,
                  show Real.exp (45 * l2 * l3) * (600 * l1) = 2 * (Real.exp (45 * l2 * l3) * (300 * l1)) by ring]
      calc Real.log ((2 * p.Q * cpB3 cp : ℕ) : ℝ) ≤ Real.log (Real.exp (45 * l2 * l3) * (600 * l1)) :=
            Real.log_le_log (by positivity) h1
        _ = 45 * l2 * l3 + (Real.log 600 + l2) := by
            rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_mul (by norm_num) hl1_pos.ne']; rfl
        _ ≤ 50 * l2 * l3 := by
            have h600 : Real.log 600 ≤ 600 := by
              have h := Real.add_one_le_exp (Real.log 600)
              rw [Real.exp_log (by norm_num)] at h; linarith only [h]
            nlinarith only [h600, hl2, hl3]
    have hlog_pow : (Real.log ((2 * p.Q * cpB3 cp : ℕ) : ℝ)) ^ (1 - κ') ≤ 50 * l2 * l3 := by
      have hge1 : 1 ≤ Real.log ((2 * p.Q * cpB3 cp : ℕ) : ℝ) := by
        have h3 : Real.exp 1 ≤ ((2 * p.Q * cpB3 cp : ℕ) : ℝ) := by
          have h3' : (3 : ℝ) ≤ ((2 * p.Q * cpB3 cp : ℕ) : ℝ) := by exact_mod_cast hge3
          linarith only [h3', Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((2 * p.Q * cpB3 cp : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
      calc (Real.log ((2 * p.Q * cpB3 cp : ℕ) : ℝ)) ^ (1 - κ')
          ≤ (Real.log ((2 * p.Q * cpB3 cp : ℕ) : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by linarith only [hκ'_pos])
        _ = Real.log ((2 * p.Q * cpB3 cp : ℕ) : ℝ) := Real.rpow_one _
        _ ≤ 50 * l2 * l3 := hlog
    have hprod := mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg hCm_nn (Nat.cast_nonneg (2 * p.Q * cpB3 cp)))
    push_cast at hprod ha
    have hnn : 0 ≤ Cm * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hl2_pos.le) hl3_pos.le
    linarith only [ha, hprod, hnn,
      show Cm * (2 * (p.Q : ℝ) * (cpB3 cp : ℝ)) * (50 * l2 * l3) = 100 * (Cm * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3) by ring,
      show 10 ^ 5 * Cm * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 = 10 ^ 5 * (Cm * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3) by ring]
  have hTmS1_any : ∀ (cp0 : ConvParams), cpJ cp0 ≤ 4 * p.n → 100 ≤ cpB3 cp0 → (cpB3 cp0 : ℝ) ≤ 300 * l1 →
      (mulTimeBound M (3 * cpJ cp0 * cpB3 cp0) : ℝ) ≤ 20 * Cm * (cpJ cp0 : ℝ) * (cpB3 cp0 : ℝ) * l1 ^ (1 - κ') := by
    intro cp0 hJ4n hB3_100 hB3_le
    have hge3 : 3 ≤ 3 * cpJ cp0 * cpB3 cp0 := by
      have hJ1 : 1 ≤ cpJ cp0 := Nat.one_le_two_pow
      nlinarith only [hJ1, hB3_100]
    have ha := hMul_k (3 * cpJ cp0 * cpB3 cp0) hge3
    have hlog : Real.log ((3 * cpJ cp0 * cpB3 cp0 : ℕ) : ℝ) ≤ 2 * l1 := by
      have h1 : ((3 * cpJ cp0 * cpB3 cp0 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hJ_R : (cpJ cp0 : ℝ) ≤ 8 * (N : ℝ) := by
          have h4n : (cpJ cp0 : ℝ) ≤ 4 * (p.n : ℝ) := by exact_mod_cast hJ4n
          linarith only [h4n, hn_hi]
        have hprod' := mul_le_mul hJ_R hB3_le (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hN_pos.le)
        have hl1_N : 7200 * l1 ≤ (N : ℝ) := by
          have h2 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := h150
          have h3 : 7200 * l1 ≤ l1 ^ 2 := by nlinarith only [hl1]
          have h4 : l1 ^ 2 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
          have h5 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          linarith only [h2, h3, h4, h5]
        have hmulN := mul_le_mul_of_nonneg_left hl1_N hN_pos.le
        push_cast
        linarith only [hprod', hmulN,
          show 3 * ((cpJ cp0 : ℝ) * (cpB3 cp0 : ℝ)) = 3 * (cpJ cp0 : ℝ) * (cpB3 cp0 : ℝ) by ring,
          show 3 * (8 * (N : ℝ) * (300 * l1)) = (N : ℝ) * (7200 * l1) by ring,
          show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
      calc Real.log ((3 * cpJ cp0 * cpB3 cp0 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) :=
            Real.log_le_log (by exact_mod_cast (show 0 < 3 * cpJ cp0 * cpB3 cp0 by omega)) h1
        _ = 2 * l1 := by rw [Real.log_pow]; dsimp only [l1, log1]; push_cast; ring
    have hpow : (Real.log ((3 * cpJ cp0 * cpB3 cp0 : ℕ) : ℝ)) ^ (1 - κ') ≤ 2 * l1 ^ (1 - κ') := by
      have hlog_nn : 0 ≤ Real.log ((3 * cpJ cp0 * cpB3 cp0 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * cpJ cp0 * cpB3 cp0 by omega))
      have h1 := Real.rpow_le_rpow hlog_nn hlog (show (0 : ℝ) ≤ 1 - κ' by linarith only [hκ'_le])
      rw [Real.mul_rpow (by norm_num) hl1_pos.le] at h1
      have h2 : (2 : ℝ) ^ (1 - κ') ≤ 2 := by
        calc (2 : ℝ) ^ (1 - κ') ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hκ'_pos])
          _ = 2 := Real.rpow_one _
      have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hl1_pos.le (1 - κ'))
      linarith only [h1, hm]
    have hprod := mul_le_mul_of_nonneg_left hpow (mul_nonneg hCm_nn (Nat.cast_nonneg (3 * cpJ cp0 * cpB3 cp0)))
    push_cast at ha hprod
    have hnn : 0 ≤ Cm * (cpJ cp0 : ℝ) * (cpB3 cp0 : ℝ) * l1 ^ (1 - κ') :=
      mul_nonneg (mul_nonneg (mul_nonneg hCm_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Real.rpow_nonneg hl1_pos.le _)
    linarith only [ha, hprod, hnn,
      show Cm * (3 * (cpJ cp0 : ℝ) * (cpB3 cp0 : ℝ)) * (2 * l1 ^ (1 - κ')) = 6 * (Cm * (cpJ cp0 : ℝ) * (cpB3 cp0 : ℝ) * l1 ^ (1 - κ')) by ring,
      show 20 * Cm * (cpJ cp0 : ℝ) * (cpB3 cp0 : ℝ) * l1 ^ (1 - κ') = 20 * (Cm * (cpJ cp0 : ℝ) * (cpB3 cp0 : ℝ) * l1 ^ (1 - κ')) by ring]
  have hTmS1_hi := hTmS1_any cp hcpJ_le
    (by dsimp only [cp, thm2OuterConvParams, cpB3, thm2ConvB3]; omega) hB3_eq
  have hTmS1_near_hi := hTmS1_any cpNear hcpNearJ_le
    (by dsimp only [cpNear, thm2NearConvParams, cpB3, thm2ConvB3]; omega) hB3_near_eq
  have hDyMul_each : ∀ ℓ ∈ Finset.range (thm2NearE p),
      (((2 ^ ℓ * mulTimeBound M (8 * p.Q * 2 ^ (thm2NearE p - 1 - ℓ) * cpB3 cpNear) : ℕ) : ℝ)) ≤
        10 ^ 5 * Cm * ((2 ^ thm2NearE p : ℕ) : ℝ) * (p.Q : ℝ) * (cpB3 cpNear : ℝ) * l2 * l3 ∧
      ((mulTimeBound M (8 * p.Q * 2 ^ (thm2NearE p - 1 - ℓ) * cpB3 cpNear) * maxPushCount M.tm : ℕ) : ℝ) ≤
        10 ^ 5 * Cm * Mp * ((2 ^ thm2NearE p : ℕ) : ℝ) * (p.Q : ℝ) * (cpB3 cpNear : ℝ) * l2 * l3 := by
    intro ℓ hℓ
    have hℓ_lt : ℓ < thm2NearE p := Finset.mem_range.mp hℓ
    set k := 8 * p.Q * 2 ^ (thm2NearE p - 1 - ℓ) * cpB3 cpNear
    have hge3 : 3 ≤ k := by
      have hQ1 : 1 ≤ p.Q := hQ_ge1
      have hB3_100 : 100 ≤ cpB3 cpNear := by dsimp only [cpNear, thm2NearConvParams, cpB3, thm2ConvB3]; omega
      have h2p : 1 ≤ 2 ^ (thm2NearE p - 1 - ℓ) := Nat.one_le_two_pow
      have h1 : 1 ≤ p.Q * 2 ^ (thm2NearE p - 1 - ℓ) := Nat.mul_pos hQ1 h2p
      dsimp only [k]; nlinarith only [h1, hB3_100]
    have ha := hMul_k k hge3
    have hpow_le : 2 ^ (thm2NearE p - 1 - ℓ) ≤ 2 ^ thm2NearE p :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hlog : Real.log (k : ℝ) ≤ 100 * l2 * l3 := by
      have h1 : (k : ℝ) ≤ Real.exp (45 * l2 * l3) * (10 ^ 12 * l1 ^ 11) := by
        have hh_l1 : ((2 ^ thm2NearE p : ℕ) : ℝ) ≤ 10 ^ 7 * l1 ^ 10 := by
          have hrew : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
          linarith only [h2e_hi, hrew, pow_nonneg hl1_pos.le 10]
        have hpR : ((2 ^ (thm2NearE p - 1 - ℓ) : ℕ) : ℝ) ≤ 10 ^ 7 * l1 ^ 10 := le_trans (by exact_mod_cast hpow_le) hh_l1
        have h1' := mul_le_mul (le_trans hQ_le_W3 hW3_hi) hpR (Nat.cast_nonneg _) (Real.exp_pos _).le
        have h2' := mul_le_mul h1' hB3_near_eq (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (pow_nonneg hl1_pos.le 10)))
        have hkR : (k : ℝ) = 8 * ((p.Q : ℝ) * ((2 ^ (thm2NearE p - 1 - ℓ) : ℕ) : ℝ) * (cpB3 cpNear : ℝ)) := by
          dsimp only [k]; push_cast; ring
        rw [hkR]
        have hnn : 0 ≤ Real.exp (45 * l2 * l3) * l1 ^ 11 := mul_nonneg (Real.exp_pos _).le (pow_nonneg hl1_pos.le 11)
        linarith only [h2', hnn,
          show 8 * (Real.exp (45 * l2 * l3) * (10 ^ 7 * l1 ^ 10) * (300 * l1)) = 2.4 * 10 ^ 10 * (Real.exp (45 * l2 * l3) * l1 ^ 11) by ring,
          show Real.exp (45 * l2 * l3) * (10 ^ 12 * l1 ^ 11) = 10 ^ 12 * (Real.exp (45 * l2 * l3) * l1 ^ 11) by ring]
      calc Real.log (k : ℝ) ≤ Real.log (Real.exp (45 * l2 * l3) * (10 ^ 12 * l1 ^ 11)) :=
            Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) h1
        _ = 45 * l2 * l3 + (12 * Real.log 10 + 11 * l2) := by
            rw [Real.log_mul (Real.exp_pos _).ne' (mul_ne_zero (by positivity) (pow_ne_zero 11 hl1_pos.ne')),
              Real.log_exp, Real.log_mul (by positivity) (pow_ne_zero 11 hl1_pos.ne'), Real.log_pow, Real.log_pow]
            dsimp only [l2, log2, l1, log1]; push_cast; ring
        _ ≤ 100 * l2 * l3 := by
            have h12 : 12 * Real.log 10 ≤ 100 := by
              have hlog10 : Real.log 10 ≤ 4 := by
                have h10 : (10 : ℝ) ≤ Real.exp 4 := by
                  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
                  have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
                  rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
                calc Real.log 10 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h10
                  _ = 4 := Real.log_exp 4
              linarith only [hlog10]
            nlinarith only [h12, hl2, hl3]
    have hlog_pow : (Real.log (k : ℝ)) ^ (1 - κ') ≤ 100 * l2 * l3 := by
      have hge1 : 1 ≤ Real.log (k : ℝ) := by
        have h3 : Real.exp 1 ≤ (k : ℝ) := by
          have h3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge3
          linarith only [h3', Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
      calc (Real.log (k : ℝ)) ^ (1 - κ') ≤ (Real.log (k : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by linarith only [hκ'_pos])
        _ = Real.log (k : ℝ) := Real.rpow_one _
        _ ≤ 100 * l2 * l3 := hlog
    have hmul_k : (mulTimeBound M k : ℝ) ≤ 100 * Cm * (k : ℝ) * l2 * l3 := by
      have hm := mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg hCm_nn (Nat.cast_nonneg k))
      linarith only [ha, hm, show Cm * (k : ℝ) * (100 * l2 * l3) = 100 * Cm * (k : ℝ) * l2 * l3 by ring]
    have hpow_prod : 2 ^ ℓ * 2 ^ (thm2NearE p - 1 - ℓ) ≤ 2 ^ thm2NearE p := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hmul_k (Nat.cast_nonneg (2 ^ ℓ))
      have hrew : ((2 ^ ℓ : ℕ) : ℝ) * (100 * Cm * (k : ℝ) * l2 * l3) =
          800 * Cm * (((2 ^ ℓ * 2 ^ (thm2NearE p - 1 - ℓ) : ℕ) : ℝ)) * (p.Q : ℝ) * (cpB3 cpNear : ℝ) * l2 * l3 := by
        dsimp only [k]; push_cast; ring
      have hpp : ((2 ^ ℓ * 2 ^ (thm2NearE p - 1 - ℓ) : ℕ) : ℝ) ≤ ((2 ^ thm2NearE p : ℕ) : ℝ) := by exact_mod_cast hpow_prod
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpp (show 0 ≤ 800 * Cm by positivity)) (show 0 ≤ (p.Q : ℝ) * (cpB3 cpNear : ℝ) * l2 * l3 by positivity)
      have hnn := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm_nn (Nat.cast_nonneg (2 ^ thm2NearE p))) (Nat.cast_nonneg p.Q)) (Nat.cast_nonneg (cpB3 cpNear))) hl2_pos.le) hl3_pos.le
      rw [Nat.cast_mul]; linarith only [h1, hrew, h2, hnn]
    · have h1 := mul_le_mul hmul_k hMp_ge (Nat.cast_nonneg _) (by positivity)
      have hrew : 100 * Cm * (k : ℝ) * l2 * l3 * Mp =
          800 * Cm * Mp * ((2 ^ (thm2NearE p - 1 - ℓ) : ℕ) : ℝ) * (p.Q : ℝ) * (cpB3 cpNear : ℝ) * l2 * l3 := by
        dsimp only [k]; push_cast; ring
      have hpp : ((2 ^ (thm2NearE p - 1 - ℓ) : ℕ) : ℝ) ≤ ((2 ^ thm2NearE p : ℕ) : ℝ) := by exact_mod_cast hpow_le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpp (show 0 ≤ 800 * Cm * Mp by positivity)) (show 0 ≤ (p.Q : ℝ) * (cpB3 cpNear : ℝ) * l2 * l3 by positivity)
      have hnn := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm_nn hMp_nn) (Nat.cast_nonneg (2 ^ thm2NearE p))) (Nat.cast_nonneg p.Q)) (Nat.cast_nonneg (cpB3 cpNear))) hl2_pos.le) hl3_pos.le
      rw [Nat.cast_mul]; linarith only [h1, hrew, h2, hnn]
  have hDyMulT_hi : (dyadicMaxLevelMulTime M p.Q (thm2NearE p) (cpB3 cpNear) : ℝ) ≤
      10 ^ 5 * Cm * ((2 ^ thm2NearE p : ℕ) : ℝ) * (p.Q : ℝ) * (cpB3 cpNear : ℝ) * l2 * l3 := by
    have hsup : ∀ B : ℝ, 0 ≤ B → (∀ ℓ ∈ Finset.range (thm2NearE p),
        ((2 ^ ℓ * mulTimeBound M (8 * p.Q * 2 ^ (thm2NearE p - 1 - ℓ) * cpB3 cpNear) : ℕ) : ℝ) ≤ B) →
        (dyadicMaxLevelMulTime M p.Q (thm2NearE p) (cpB3 cpNear) : ℝ) ≤ B := by
      intro B hB hall
      unfold dyadicMaxLevelMulTime
      by_cases hne : (Finset.range (thm2NearE p)).Nonempty
      · obtain ⟨ℓ, hℓ, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (thm2NearE p)) hne
          (fun ℓ => 2 ^ ℓ * mulTimeBound M (8 * p.Q * 2 ^ (thm2NearE p - 1 - ℓ) * cpB3 cpNear))
        rw [hmax]; exact hall ℓ hℓ
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; simp [hB]
    exact hsup _ (by positivity) (fun ℓ hℓ => (hDyMul_each ℓ hℓ).1)
  have hDyMulS_hi : (dyadicMaxLevelMulSpace M p.Q (thm2NearE p) (cpB3 cpNear) : ℝ) ≤
      10 ^ 5 * Cm * Mp * ((2 ^ thm2NearE p : ℕ) : ℝ) * (p.Q : ℝ) * (cpB3 cpNear : ℝ) * l2 * l3 := by
    have hsup : ∀ B : ℝ, 0 ≤ B → (∀ ℓ ∈ Finset.range (thm2NearE p),
        ((mulTimeBound M (8 * p.Q * 2 ^ (thm2NearE p - 1 - ℓ) * cpB3 cpNear) * maxPushCount M.tm : ℕ) : ℝ) ≤ B) →
        (dyadicMaxLevelMulSpace M p.Q (thm2NearE p) (cpB3 cpNear) : ℝ) ≤ B := by
      intro B hB hall
      unfold dyadicMaxLevelMulSpace
      by_cases hne : (Finset.range (thm2NearE p)).Nonempty
      · obtain ⟨ℓ, hℓ, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (thm2NearE p)) hne
          (fun ℓ => mulTimeBound M (8 * p.Q * 2 ^ (thm2NearE p - 1 - ℓ) * cpB3 cpNear) * maxPushCount M.tm)
        rw [hmax]; exact hall ℓ hℓ
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; simp [hB]
    exact hsup _ (by positivity) (fun ℓ hℓ => (hDyMul_each ℓ hℓ).2)
  have hHP_hi : ((genHigherPowerTriples p.n).length : ℝ) ≤ 24 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 := by
    have h1 := genHigherPowerTriples_length_le p.n
    have hsq : (Nat.sqrt p.n : ℝ) + 1 ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have ha := natSqrt_cast_le_realSqrt p.n
      have hb := Real.sqrt_le_sqrt hn_hi
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at hb
      have hsq2 : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_iff]; norm_num
      have hN12 : (30 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h900 := Real.sqrt_le_sqrt (show (900 : ℝ) ≤ (N : ℝ) by exact_mod_cast (show 900 ≤ N by omega))
        rw [show Real.sqrt 900 = 30 by rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_eq_rpow] at h900
        exact h900
      have hmul := mul_le_mul_of_nonneg_right hsq2 (by linarith only [hN12] : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2))
      linarith only [ha, hb, hmul, hN12]
    have hN2 : ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) + 8 : ℕ) : ℝ) ≤ l1 := by
      have h1' := natLog2_le_two_mul_log_add (x := Nat.log 2 (p.n + 2) + 2)
      have h2' := natLog2_le_two_mul_log_add (x := p.n + 2)
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlogN2 : Real.log ((N : ℝ) ^ 2) = 2 * l1 := by rw [Real.log_pow]; dsimp only [l1, log1]; push_cast; ring
      have h3' : ((Nat.log 2 (p.n + 2) + 2 : ℕ) : ℝ) + 2 ≤ 4 * l1 + 4 := by
        have h4 : Real.log (((p.n + 2 : ℕ) : ℝ) + 2) ≤ 2 * l1 := by
          have ha : ((p.n + 2 : ℕ) : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by push_cast; nlinarith only [hn_hi, hN1000]
          have hb := Real.log_le_log (by positivity) ha
          rw [hlogN2] at hb; exact hb
        have h2'' : (Nat.log 2 (p.n + 2) : ℝ) ≤ 2 * Real.log (((p.n + 2 : ℕ) : ℝ) + 2) :=
          le_trans (Nat.cast_le.mpr (Nat.log_mono_right (Nat.le_succ _))) h2'
        push_cast; linarith only [h2'', h4]
      have hlog2 : Real.log (((Nat.log 2 (p.n + 2) + 2 : ℕ) : ℝ) + 2) ≤ Real.log (5 * l1) :=
        Real.log_le_log (by positivity) (by linarith only [h3', hl1])
      have h5l1 : Real.log (5 * l1) ≤ 3 + l2 := by
        rw [Real.log_mul (by norm_num) hl1_pos.ne']
        have hlog5 : Real.log 5 ≤ 3 := by
          have h5e : (5 : ℝ) ≤ Real.exp 3 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
            rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith only [h3]
          calc Real.log 5 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h5e
            _ = 3 := Real.log_exp 3
        change Real.log 5 + l2 ≤ 3 + l2
        linarith only [hlog5]
      have hcast : ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) + 8 : ℕ) : ℝ) =
          (Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8 := by push_cast; ring
      have h1'' : (Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) ≤ 2 * Real.log (((Nat.log 2 (p.n + 2) + 2 : ℕ) : ℝ) + 2) :=
        le_trans (Nat.cast_le.mpr (Nat.log_mono_right (Nat.le_succ _))) h1'
      have hl2_quarter : l2 ≤ l1 / 4 := by
        have hlog16 : Real.log 16 ≤ 4 := by
          have h16 : (16 : ℝ) ≤ Real.exp 4 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
            rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
          calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h16
            _ = 4 := Real.log_exp 4
        have hdiv : l2 = Real.log (l1 / 16) + Real.log 16 := by
          have heq : l1 = (l1 / 16) * 16 := by ring
          change Real.log l1 = Real.log (l1 / 16) + Real.log 16
          conv_lhs => rw [heq]
          rw [Real.log_mul (by linarith only [hl1]) (by norm_num)]
        have hle := Real.log_le_sub_one_of_pos (show 0 < l1 / 16 by linarith only [hl1])
        linarith only [hdiv, hle, hlog16, hl1]
      rw [hcast]; linarith only [h1'', hlog2, h5l1, hl2_quarter, hl1]
    have hcast : ((genHigherPowerTriples p.n).length : ℝ) ≤
        12 * ((Nat.sqrt p.n : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) + 8 : ℕ) : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr h1
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 12)) hN2 (Nat.cast_nonneg _) (by positivity)
    linarith only [hcast, hprod, show 12 * (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) * l1 = 24 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 by ring]
  have hWset_hi : (((Finset.Icc 1 (2 * p.n)).filter (fun m => 2 ^ p.R4 ≤ p.W1 * PrimeMTM.tau m)).card : ℝ) ≤
      (N : ℝ) / l1 ^ 150 := by
    have hmk := tau_overflow_witness_card_le_real (N := 2 * p.n) (W1 := p.W1) (R4 := p.R4) (by omega) hW1_ge1
    have h2n_le : ((2 * p.n : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by push_cast; linarith only [hn_hi]
    have hlog2n : Real.log ((2 * p.n : ℕ) : ℝ) + 1 ≤ 2 * l1 := by
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h1 : ((2 * p.n : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [h2n_le, hN1000]
      have h2 := Real.log_le_log (by exact_mod_cast (show 0 < 2 * p.n by omega)) h1
      have hlogN2 : Real.log ((N : ℝ) ^ 2) = 2 * l1 := by rw [Real.log_pow]; dsimp only [l1, log1]; push_cast; ring
      rw [hlogN2] at h2
      -- Wait: `h2 : log(2*p.n) ≤ 2*l1`, so `+ 1` needs `log(2*p.n) ≤ l1 + 2`!
      have h2' : Real.log ((2 * p.n : ℕ) : ℝ) ≤ Real.log (4 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < 2 * p.n by omega)) h2n_le
      have h4N : Real.log (4 * (N : ℝ)) = Real.log 4 + l1 := by rw [Real.log_mul (by norm_num) hN_pos.ne']; rfl
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have h4e : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e 2
          rw [← Real.exp_nat_mul] at h4e; norm_num at h4e; linarith only [h4e]
        calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
          _ = 2 := Real.log_exp 2
      linarith only [h2', h4N, hlog4, hl1]
    have hR4_lo : 142 * l2 ≤ (p.R4 : ℝ) := by
      have hdef : p.R4 = (3 * cParam + 22) * p.R1 := computeSieveParams_R4_eq N
      have hR1_ge_l2 : l2 ≤ (p.R1 : ℝ) := by
        have hN1_ge : l1 ≤ (p.N1hat : ℝ) := computeSieveParams_N1hat_ge_log1 (by omega : 1 ≤ N)
        have hN1_pos : 1 ≤ p.N1hat := by
          have : (1 : ℝ) ≤ (p.N1hat : ℝ) := by linarith only [hN1_ge, hl1]
          exact_mod_cast this
        have hN2_ge : Real.log (p.N1hat : ℝ) ≤ (p.N2hat : ℝ) := computeSieveParams_N2hat_ge_log hN1_pos
        have hl2_le : l2 ≤ Real.log (p.N1hat : ℝ) := Real.log_le_log hl1_pos hN1_ge
        have hN2_le_R1 : (p.N2hat : ℝ) ≤ (p.R1 : ℝ) := by exact_mod_cast computeSieveParams_N2hat_le_R1 N
        linarith only [hl2_le, hN2_ge, hN2_le_R1]
      have hc142 : 3 * cParam + 22 = 142 := by decide
      rw [hdef, hc142]; push_cast; linarith only [hR1_ge_l2]
    have h2R4_lo : l1 ^ 98 ≤ (2 ^ p.R4 : ℝ) := by
      have h1 : l1 ^ 98 = Real.exp (98 * l2) := by
        have := (Real.exp_log (by positivity : 0 < l1 ^ 98)).symm
        rw [this, Real.log_pow]; dsimp only [l2, log2, l1, log1]; push_cast; ring_nf
      have h2 : (2 ^ p.R4 : ℝ) = Real.exp ((p.R4 : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [h1, h2]
      apply Real.exp_le_exp.mpr
      have := Real.log_two_gt_d9; nlinarith only [hR4_lo, this, hl2]
    have hdiv_lo : l1 ^ 97 ≤ (2 ^ p.R4 : ℝ) / (p.W1 : ℝ) := by
      rw [le_div_iff₀ hW1_pos]
      have hW1_l1 : (p.W1 : ℝ) ≤ l1 := by linarith only [hW1_hi, hl1]
      calc l1 ^ 97 * (p.W1 : ℝ) ≤ l1 ^ 97 * l1 := mul_le_mul_of_nonneg_left hW1_l1 (pow_nonneg hl1_pos.le 97)
        _ = l1 ^ 98 := by ring
        _ ≤ (2 ^ p.R4 : ℝ) := h2R4_lo
    have hsq_lo : l1 ^ 194 ≤ ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (pow_nonneg hl1_pos.le 97) hdiv_lo 2
      linarith only [this, show (l1 ^ 97) ^ 2 = l1 ^ 194 by ring]
    have hnum_le : ((2 * p.n : ℕ) : ℝ) * (Real.log ((2 * p.n : ℕ) : ℝ) + 1) ^ 3 ≤ 32 * (N : ℝ) * l1 ^ 3 := by
      have := mul_le_mul h2n_le (pow_le_pow_left₀ (by positivity) hlog2n 3) (by positivity) (by positivity)
      linarith only [this, show 4 * (N : ℝ) * (2 * l1) ^ 3 = 32 * (N : ℝ) * l1 ^ 3 by ring]
    have hfrac : ((2 * p.n : ℕ) : ℝ) * (Real.log ((2 * p.n : ℕ) : ℝ) + 1) ^ 3 / ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 ≤
        32 * (N : ℝ) / l1 ^ 191 := by
      have h1 := div_le_div₀ (by positivity) hnum_le (pow_pos hl1_pos 194) hsq_lo
      have hrew : 32 * (N : ℝ) * l1 ^ 3 / l1 ^ 194 = 32 * (N : ℝ) / l1 ^ 191 := by field_simp [hl1_pos.ne']
      linarith only [h1, hrew]
    have h32 : 32 * (N : ℝ) / l1 ^ 191 ≤ (N : ℝ) / l1 ^ 150 := by
      rw [div_le_div_iff₀ (pow_pos hl1_pos 191) (pow_pos hl1_pos 150)]
      have h41 : (32 : ℝ) ≤ l1 ^ 41 := le_trans (by norm_num : (32 : ℝ) ≤ (20000 : ℝ) ^ 41) (pow_le_pow_left₀ (by norm_num) hl1 41)
      have hmul := mul_le_mul_of_nonneg_left h41 (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 150))
      linarith only [hmul, show (N : ℝ) * l1 ^ 150 * l1 ^ 41 = (N : ℝ) * l1 ^ 191 by ring]
    exact le_trans hmk (le_trans hfrac h32)
  exact ⟨hN, hl1, hl2, hl3, hl2_le_l1, hl3_le_l2, hCm1, hMp1, hMp_ge, hκ'_pos, hκ'_le, h150,
    hguard, hn_lo, hn_hi, hR1_lo, hR1_hi, hR2_hi, hR3_hi, hR4_hi, hB1_hi, hB2_lo, hB2_hi,
    hW1_lo, hW1_hi, hW3_lo, hW3_hi, hW3_N, hL1_hi, hW_hi, he_hi, h2e_lo, h2e_hi, hrho3,
    hB3_eq, hB3_near_eq, hS_hi, hS_near_hi, hJ_hi, hJ_near_hi, hL2_hi, hChMax_hi,
    hTmW_hi, hTmS2_hi, hTmS1_hi, hTmS1_near_hi, hDyMulT_hi, hDyMulS_hi, hHP_hi, hWset_hi⟩

/-- **Master Phase 5 Time Bound (`tmEvalCompressedSegment` summed over all `R₁` segments):**
For every `ε > 0`, the total time of `tmEvalCompressedSegment M` across all segments `s < R₁`
is `=O[atTop] thm2TimeTarget ε`. -/
theorem thm2_compressedA_time_sum_isBigO
    {κ : ℝ} (hκ : 0 < κ) {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ =>
      let p := computeSieveParams N
      let cp := thm2OuterConvParams p
      let cpNear := thm2NearConvParams p
      let hp := genHigherPowerTriples p.n
      ((∑ s ∈ Finset.range p.R1,
        (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp) : ℕ) : ℝ))
      =O[atTop] thm2TimeTarget ε := by
  obtain ⟨Cseg, hCseg⟩ := tmEvalCompressedSegment_timeOf_le M
  obtain ⟨Cm, Mp, κ', hCm1, _, hκ'_pos, _, hCtx_ev⟩ := eventually_thm2ConvCtx hκ hM
  have hO1 := isBigO_rhoW1_polyLog_gapTime (a := 5) (b := 1) hε
  have hO2 := isBigO_N_div_polyLog_gapTime (a := 6) (b := κ') hκ'_pos hε
  have hO3 := isBigO_N_div_logSq_gapTime hε
  have hOtot : (fun N : ℕ =>
      (N : ℝ) * ((PrimeMTM.rho (computeSieveParams N).W1 : ℝ) / ((computeSieveParams N).W1 : ℝ)) *
        (log2 (N : ℝ)) ^ (5 : ℝ) * (log3 (N : ℝ)) ^ (1 : ℝ) +
      (N : ℝ) * (log2 (N : ℝ)) ^ (6 : ℝ) / (log1 (N : ℝ)) ^ κ' +
      (N : ℝ) / (log1 (N : ℝ)) ^ 2) =O[atTop] thm2TimeTarget ε :=
    (hO1.add hO2).add hO3
  refine IsBigO.trans ?_ hOtot
  refine IsBigO.of_bound (4 * 10 ^ 33 * ((Cseg : ℝ) + 1) * Cm) ?_
  filter_upwards [hCtx_ev] with N c
  set p := computeSieveParams N
  set cp := thm2OuterConvParams p; set cpNear := thm2NearConvParams p
  set hp := genHigherPowerTriples p.n
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hl2]
  have hl3_pos : 0 < l3 := by linarith only [c.hl3]
  have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
  have hsum_le : ((∑ s ∈ Finset.range p.R1,
      (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp) : ℕ) : ℝ) ≤
      (Cseg : ℝ) * ∑ s ∈ Finset.range p.R1,
        (evalIntervalBT M cp cpNear (s * p.L1) p.L1 (thm2NearE p) (thm2NearL2 p)
          (thm2WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) hp : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    have hH := thm2FastGuard_implies_evalSizeHyp N c.hguard s hs'
    have hsL : (natEnc s).length ≤ thm2WorkW p := by
      have hs_le_n : s ≤ p.n := by
        have hneq : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hL1 : 2 ≤ p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have : p.R1 ≤ p.R1 * p.L1 := Nat.le_mul_of_pos_right p.R1 (by omega)
        omega
      have h1 : (natEnc s).length ≤ (natEnc p.n).length := natEnc_length_mono hs_le_n
      have h2 : (natEnc p.n).length ≤ thm2WorkW p := by unfold thm2WorkW thm2ConvBitN; omega
      omega
    exact_mod_cast hCseg cp cpNear s p.L1 (thm2NearE p) (thm2NearL2 p) (thm2WorkW p)
      (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) hp hH hsL
  have hseg_sum : ∑ s ∈ Finset.range p.R1,
      (evalIntervalBT M cp cpNear (s * p.L1) p.L1 (thm2NearE p) (thm2NearL2 p)
        (thm2WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) hp : ℝ) ≤
      10 ^ 33 * Cm * (2 * (N : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
        2 * (N : ℝ) * l2 ^ 6 / l1 ^ κ' + 2 * (N : ℝ) / l1 ^ 2) := by
    have h1 : ∑ s ∈ Finset.range p.R1,
        (evalIntervalBT M cp cpNear (s * p.L1) p.L1 (thm2NearE p) (thm2NearL2 p)
          (thm2WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) hp : ℝ) ≤
        ∑ _s ∈ Finset.range p.R1,
          (10 ^ 33 * Cm * ((p.L1 : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
            (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3)) :=
      Finset.sum_le_sum fun s hs => (thm2_evalInterval_bt_bs_le c (Finset.mem_range.mp hs)).1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hRL : (p.R1 : ℝ) * (p.L1 : ℝ) ≤ 2 * (N : ℝ) := by
      have hneq : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have : (p.R1 : ℝ) * (p.L1 : ℝ) = (p.n : ℝ) := by exact_mod_cast hneq.symm
      linarith only [this, c.hn_hi]
    have hR1_l3 : (p.R1 : ℝ) * ((N : ℝ) / l1 ^ 3) ≤ 2 * (N : ℝ) / l1 ^ 2 := by
      have ha : (p.R1 : ℝ) ≤ 2 * l1 := by linarith only [c.hR1_hi, c.hl2_le_l1]
      have hb := mul_le_mul_of_nonneg_right ha (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      have hrew : 2 * l1 * ((N : ℝ) / l1 ^ 3) = 2 * (N : ℝ) / l1 ^ 2 := by field_simp [hl1_pos.ne']
      linarith only [hb, hrew]
    have hdist : (p.R1 : ℝ) * (10 ^ 33 * Cm * ((p.L1 : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
        (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3)) =
        10 ^ 33 * Cm * (((p.R1 : ℝ) * (p.L1 : ℝ)) * (((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3) +
          ((p.R1 : ℝ) * (p.L1 : ℝ)) * (l2 ^ 6 / l1 ^ κ') + (p.R1 : ℝ) * ((N : ℝ) / l1 ^ 3)) := by ring
    rw [hdist] at h1
    have h2 : ((p.R1 : ℝ) * (p.L1 : ℝ)) * (((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3) +
        ((p.R1 : ℝ) * (p.L1 : ℝ)) * (l2 ^ 6 / l1 ^ κ') + (p.R1 : ℝ) * ((N : ℝ) / l1 ^ 3) ≤
        2 * (N : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
        2 * (N : ℝ) * l2 ^ 6 / l1 ^ κ' + 2 * (N : ℝ) / l1 ^ 2 := by
      have ha := mul_le_mul_of_nonneg_right hRL
        (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg (PrimeMTM.rho p.W1)) (Nat.cast_nonneg p.W1)) (pow_nonneg hl2_pos.le 5)) hl3_pos.le)
      have hb := mul_le_mul_of_nonneg_right hRL (div_nonneg (pow_nonneg hl2_pos.le 6) (Real.rpow_nonneg hl1_pos.le κ'))
      linarith only [ha, hb, hR1_l3,
        show 2 * (N : ℝ) * (((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3) =
          2 * (N : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 by ring,
        show 2 * (N : ℝ) * (l2 ^ 6 / l1 ^ κ') = 2 * (N : ℝ) * l2 ^ 6 / l1 ^ κ' by ring]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (by linarith only [hCm1])))
  have hl2_rpow5 : l2 ^ (5 : ℝ) = l2 ^ 5 := by norm_cast
  have hl3_rpow1 : l3 ^ (1 : ℝ) = l3 := Real.rpow_one l3
  have hl2_rpow6 : l2 ^ (6 : ℝ) = l2 ^ 6 := by norm_cast
  have hrhs_nn : 0 ≤ (N : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ (5 : ℝ) * l3 ^ (1 : ℝ) +
      (N : ℝ) * l2 ^ (6 : ℝ) / l1 ^ κ' + (N : ℝ) / l1 ^ 2 := by
    rw [hl2_rpow5, hl3_rpow1, hl2_rpow6]
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hN_pos.le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (pow_nonneg hl2_pos.le 5)) hl3_pos.le)
      (div_nonneg (mul_nonneg hN_pos.le (pow_nonneg hl2_pos.le 6)) (Real.rpow_nonneg hl1_pos.le _)))
      (div_nonneg hN_pos.le (sq_nonneg l1))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn, hl2_rpow5, hl3_rpow1, hl2_rpow6]
  have hCseg_le : (Cseg : ℝ) ≤ (Cseg : ℝ) + 1 := by linarith only []
  have hcomb := le_trans hsum_le (mul_le_mul hCseg_le hseg_sum (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by linarith only [Nat.cast_nonneg (α := ℝ) Cseg]))
  have hnn_tot : 0 ≤ ((Cseg : ℝ) + 1) * Cm * ((N : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
      (N : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 2) := by
    rw [hl2_rpow5, hl3_rpow1, hl2_rpow6] at hrhs_nn
    exact mul_nonneg (mul_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) Cseg]) (by linarith only [hCm1])) hrhs_nn
  linarith only [hcomb, hnn_tot,
    show ((Cseg : ℝ) + 1) * (10 ^ 33 * Cm * (2 * (N : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
      2 * (N : ℝ) * l2 ^ 6 / l1 ^ κ' + 2 * (N : ℝ) / l1 ^ 2)) =
      2 * 10 ^ 33 * (((Cseg : ℝ) + 1) * Cm * ((N : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
        (N : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 2)) by ring,
    show 4 * 10 ^ 33 * ((Cseg : ℝ) + 1) * Cm * ((N : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
      (N : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 2) =
      4 * 10 ^ 33 * (((Cseg : ℝ) + 1) * Cm * ((N : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
        (N : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 2)) by ring]

/-- **Master Phase 5 Space Bound (`tmEvalCompressedSegment` sup over all `R₁` segments):**
The peak working space of `tmEvalCompressedSegment M` across all segments `s < R₁`
is `=O[atTop] thm2SpaceTarget`. -/
theorem thm2_compressedA_space_sup_isBigO
    {κ : ℝ} (hκ : 0 < κ) {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ =>
      let p := computeSieveParams N
      let cp := thm2OuterConvParams p
      let cpNear := thm2NearConvParams p
      let hp := genHigherPowerTriples p.n
      (((Finset.range p.R1).sup (fun s =>
        (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)) : ℕ) : ℝ))
      =O[atTop] thm2SpaceTarget := by
  obtain ⟨Cseg, hCseg⟩ := tmEvalCompressedSegment_spaceOf_le M
  obtain ⟨Cm, Mp, κ', hCm1, hMp1, _, _, hCtx_ev⟩ := eventually_thm2ConvCtx hκ hM
  refine IsBigO.of_bound (10 ^ 22 * ((Cseg : ℝ) + 1) * Cm * Mp) ?_
  filter_upwards [hCtx_ev] with N c
  set p := computeSieveParams N
  set cp := thm2OuterConvParams p; set cpNear := thm2NearConvParams p
  set hp := genHigherPowerTriples p.n
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
  have hne : (Finset.range p.R1).Nonempty := Finset.nonempty_range_iff.mpr (by have := hg.2.2.2.2.2.2.2.1; omega)
  obtain ⟨s, hs, hsup_eq⟩ := Finset.exists_mem_eq_sup (Finset.range p.R1) hne
    (fun s => (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp))
  have hs' := Finset.mem_range.mp hs
  have hH := thm2FastGuard_implies_evalSizeHyp N c.hguard s hs'
  have hsL : (natEnc s).length ≤ thm2WorkW p := by
    have hs_le_n : s ≤ p.n := by
      have hneq : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hL1 : 2 ≤ p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have : p.R1 ≤ p.R1 * p.L1 := Nat.le_mul_of_pos_right p.R1 (by omega)
      omega
    have h1 : (natEnc s).length ≤ (natEnc p.n).length := natEnc_length_mono hs_le_n
    have h2 : (natEnc p.n).length ≤ thm2WorkW p := by unfold thm2WorkW thm2ConvBitN; omega
    omega
  have hsp_nat := hCseg cp cpNear s p.L1 (thm2NearE p) (thm2NearL2 p) (thm2WorkW p)
    (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) hp hH hsL
  have hsp_bs := (thm2_evalInterval_bt_bs_le c hs').2
  have hsp_R : (((tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp) : ℕ) : ℝ) ≤
      (Cseg : ℝ) * (evalIntervalBS M cp cpNear (s * p.L1) p.L1 (thm2NearE p) (thm2NearL2 p)
        (thm2WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) hp : ℝ) := by exact_mod_cast hsp_nat
  have hStgt_nn : 0 ≤ (N : ℝ) * l2 / l1 := by have := c.hN; have := c.hl1; have := c.hl2; positivity
  dsimp only [thm2SpaceTarget]
  rw [hsup_eq, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hStgt_nn]
  have hCseg_le : (Cseg : ℝ) ≤ (Cseg : ℝ) + 1 := by linarith
  have hcomb := le_trans hsp_R (mul_le_mul hCseg_le hsp_bs (Nat.cast_nonneg _) (by positivity))
  linarith only [hcomb, show 0 ≤ ((Cseg : ℝ) + 1) * Cm * Mp * ((N : ℝ) * l2 / l1) by positivity]

end ConvAsympIrreducible

end PrimeFinTM2.TM2.Main
