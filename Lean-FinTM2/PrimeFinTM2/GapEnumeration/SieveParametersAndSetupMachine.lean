import PrimeFinTM2.GapEnumeration.StreamOutputBridges
import PrimeFinTM2.TapeSubroutines.SmallPrimeSieve
import PrimeFinTM2.FiniteFields.BinaryExtensionFieldOperations
import PrimeMTM.Moduli
import PrimeFinTM2.NumberTheory.ChebyshevPrimeCountingBounds
import PrimeFinTM2.NumberTheory.PrimeStreamOutputLength
import PrimeFinTM2.NumberTheory.SelbergSievePrimeCrowding

/-!
# Sieve Parameters `SieveParams` and the Setup Machine `tmComputeSieveParams`

The concrete `SieveParams` bundle (Section 3 of `Paper/main.tex`), the deterministic `TM2Spec`
parameter-setup machine `tmComputeSieveParams`, the structural guarantees (`W1 ∣ W2 ∣ W3`,
squarefree and odd moduli, `W1 ≤ 2^R2 - 1`, `irredF2` irreducible of degree `R2`,
`rhoW1 = rho W1`), the asymptotic guarantees on `W1`, `W2`, `W3`, `rho W1 / W1`, `rho W3 / W3`,
`2^ω(W2)` and `n`, and time and space bounds polynomial in `log N`.
-/

open Turing Computability StateTransition Asymptotics Filter Real
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.NumberTheory

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: Concrete Constant, `SieveParams` Bundle, Encoding, and Definitions -/

/-- Fixed concrete exponent dominating AKS (`27 + 2`) and `tmBatchPrimeCount` (`38`). -/
def cParam : ℕ := 40

/-- Full Section-3 sieve parameter bundle for input threshold `N`. -/
structure SieveParams where
  N : ℕ
  N1hat : ℕ
  N2hat : ℕ
  N3hat : ℕ
  W1 : ℕ
  W2 : ℕ
  W3 : ℕ
  Q : ℕ
  R1 : ℕ
  R2 : ℕ
  R3 : ℕ
  R4 : ℕ
  B1 : ℕ
  B2 : ℕ
  L1 : ℕ
  n : ℕ
  rhoW1 : ℕ
  K : ℕ
  L0 : ℕ
  Nbase : ℕ
  irredF2 : ℕ
  deriving DecidableEq

/-- Balanced nested-pair representation type for `SieveParams`. -/
abbrev SieveParamsTuple :=
  ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) ×
  (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)

/-- Canonical `pairBitEnc`-based bit encoding for `SieveParamsTuple`. -/
def paramsTupleEnc : SieveParamsTuple → List Bool :=
  pairBitEnc
    (pairBitEnc
      (pairBitEnc nat4Enc nat4Enc)
      (pairBitEnc nat4Enc nat4Enc))
    (pairBitEnc nat4Enc natEnc)

/-- Flatten `SieveParams` into its balanced nested-pair representation. -/
def paramsToTuple (p : SieveParams) : SieveParamsTuple :=
  (((((p.N, p.N1hat), (p.N2hat, p.N3hat)), ((p.W1, p.W2), (p.W3, p.Q))),
    (((p.R1, p.R2), (p.R3, p.R4)), ((p.B1, p.B2), (p.L1, p.n)))),
   (((p.rhoW1, p.K), (p.L0, p.Nbase)), p.irredF2))

/-- Inverse of `paramsToTuple`. -/
def tupleToParams (t : SieveParamsTuple) : SieveParams :=
  { N := t.1.1.1.1.1
    N1hat := t.1.1.1.1.2
    N2hat := t.1.1.1.2.1
    N3hat := t.1.1.1.2.2
    W1 := t.1.1.2.1.1
    W2 := t.1.1.2.1.2
    W3 := t.1.1.2.2.1
    Q := t.1.1.2.2.2
    R1 := t.1.2.1.1.1
    R2 := t.1.2.1.1.2
    R3 := t.1.2.1.2.1
    R4 := t.1.2.1.2.2
    B1 := t.1.2.2.1.1
    B2 := t.1.2.2.1.2
    L1 := t.1.2.2.2.1
    n := t.1.2.2.2.2
    rhoW1 := t.2.1.1.1
    K := t.2.1.1.2
    L0 := t.2.1.2.1
    Nbase := t.2.1.2.2
    irredF2 := t.2.2 }

lemma tupleToParams_paramsToTuple (p : SieveParams) : tupleToParams (paramsToTuple p) = p := by
  cases p; rfl

lemma paramsToTuple_tupleToParams (t : SieveParamsTuple) : paramsToTuple (tupleToParams t) = t := by
  rcases t with ⟨⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩⟩
  rfl

/-- Canonical bit encoding of `SieveParams` via nested pairs of `natEnc`. -/
def paramsEnc (p : SieveParams) : List Bool := paramsTupleEnc (paramsToTuple p)

/-- Zero-drift integer upper approximation of `Real.log x`:
`Real.log x ≤ approxLog x ≤ 1.0013 * Real.log x + 2` for all `x ≥ 1`. -/
def approxLog (x : ℕ) : ℕ := (694 * (Nat.log 2 x + 1)) / 1000 + 1

/-- Bounded search for the smallest prime in `[cur, lim]`, returning `1` if none exists. -/
def findPrimeAboveLoop (cur lim : ℕ) : ℕ :=
  if _h : lim < cur then 1
  else if Nat.Prime cur then cur
  else findPrimeAboveLoop (cur + 1) lim
termination_by lim + 1 - cur

/-- First prime in `(m, 2 * m]` (guaranteed prime by Bertrand's postulate for `m ≥ 1`). -/
def findPrimeAbove (m : ℕ) : ℕ := findPrimeAboveLoop (m + 1) (2 * m)

/-- Deleted prime factor `pDel ∈ {1, 3, p*}` reducing `U1 = oddPrimorialAbove T1` into `[T1, 3 * T1]`. -/
def computePDel (T1 U1 : ℕ) : ℕ :=
  if U1 ≤ 3 * T1 then 1
  else if U1 < 4 * T1 then (if U1 % 3 = 0 then 3 else 1)
  else
    let m := U1 / (2 * T1)
    let p := findPrimeAbove m
    if p ≠ 0 ∧ U1 % p = 0 then p else 1

/-- Trial-division loop computing `PrimeMTM.rho u` for any odd squarefree `u` whose prime
factors are all `≤ lim`. -/
def rhoBoundedLoop (acc d rem lim : ℕ) : ℕ :=
  if _h : rem ≤ 1 ∨ lim < d ∨ d < 3 then acc
  else if rem % d = 0 then rhoBoundedLoop (acc * ((d + 1) / 2)) (d + 2) (rem / d) lim
  else rhoBoundedLoop acc (d + 2) rem lim
termination_by lim + 1 - d

/-- Exact computable `PrimeMTM.rho u` for odd squarefree `u` with all prime factors `≤ lim`. -/
def rhoBounded (u lim : ℕ) : ℕ := rhoBoundedLoop 1 3 u lim

/-- Exact parameter-setup function mapping `N` to the complete Section-3 `SieveParams` bundle. -/
noncomputable def computeSieveParams (N : ℕ) : SieveParams :=
  let N1hat := approxLog N
  let N2hat := approxLog N1hat
  let N3hat := approxLog N2hat
  let T1 := N1hat / 2000 + 1
  let U1 := oddPrimorialAbove T1
  let pDel := computePDel T1 U1
  let W1 := U1 / pDel
  let B2Target := max T1 (N1hat ^ (2 * cParam + 11) * pDel)
  let U2 := oddPrimorialAbove B2Target
  let W2 := U2 / pDel
  let B3Target := max B2Target (2 ^ (30 * N2hat * N3hat))
  let W3 := oddPrimorialAbove B3Target
  let Q := W3 / W1
  let R1 := max 1 N2hat
  let R2 := max 2 ((natEnc W1).length + 1)
  let R3 := (3 * cParam + 15) * R1
  let R4 := (3 * cParam + 22) * R1
  let B1 := 2 * R2 * R3
  let B2 := max 1 (N1hat / (12 * R4))
  let step1 := 2 * R1 * B2 * W3
  let L1 := 2 * B2 * W3 * ((N + 1 + (step1 - 1)) / step1)
  let n := R1 * L1
  let rhoW1 := rhoBounded W1 (2 * T1 + 2)
  let K := max 1 (W1 / (rhoW1 * R1 ^ 6))
  let step0 := 2 * K * B2 * W3
  let L0 := 2 * B2 * W3 * ((N + 1 + (step0 - 1)) / step0)
  let Nbase := 2 * L0
  let irredF2 := findIrredF2 R2
  { N, N1hat, N2hat, N3hat, W1, W2, W3, Q, R1, R2, R3, R4, B1, B2, L1, n,
    rhoW1, K, L0, Nbase, irredF2 }

/-! ## Section 2: Unconditional Structural Guarantees -/

private lemma findPrimeAboveLoop_spec (cur lim : ℕ) :
    findPrimeAboveLoop cur lim ≤ lim + 1 ∧
    (findPrimeAboveLoop cur lim = 1 ∨
      ((findPrimeAboveLoop cur lim).Prime ∧ cur ≤ findPrimeAboveLoop cur lim ∧
        findPrimeAboveLoop cur lim ≤ lim)) := by
  fun_induction findPrimeAboveLoop cur lim with
  | case1 cur h => exact ⟨by omega, .inl rfl⟩
  | case2 cur h hp => exact ⟨by omega, .inr ⟨hp, le_rfl, by omega⟩⟩
  | case3 cur h hp ih =>
    refine ⟨ih.1, ?_⟩
    rcases ih.2 with h1 | ⟨hp', hle1, hle2⟩
    · exact .inl h1
    · exact .inr ⟨hp', by omega, hle2⟩

private lemma findPrimeAboveLoop_prime_of_exists (cur lim : ℕ)
    (hex : ∃ p, p.Prime ∧ cur ≤ p ∧ p ≤ lim) :
    (findPrimeAboveLoop cur lim).Prime ∧
    cur ≤ findPrimeAboveLoop cur lim ∧ findPrimeAboveLoop cur lim ≤ lim := by
  fun_induction findPrimeAboveLoop cur lim with
  | case1 cur h =>
    rcases hex with ⟨p, _, h1, h2⟩; omega
  | case2 cur h hp =>
    exact ⟨hp, le_rfl, by omega⟩
  | case3 cur h hp ih =>
    rcases hex with ⟨p, hp', h1, h2⟩
    have hne : p ≠ cur := fun heq => hp (heq ▸ hp')
    have hrec := ih ⟨p, hp', by omega, h2⟩
    exact ⟨hrec.1, by omega, hrec.2.2⟩

lemma findPrimeAbove_le (m : ℕ) : findPrimeAbove m ≤ 2 * m + 1 :=
  (findPrimeAboveLoop_spec (m + 1) (2 * m)).1

lemma findPrimeAbove_spec {m : ℕ} (hm : 1 ≤ m) :
    (findPrimeAbove m).Prime ∧ m < findPrimeAbove m ∧ findPrimeAbove m ≤ 2 * m := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have h := findPrimeAboveLoop_prime_of_exists (m + 1) (2 * m) ⟨p, hp, by omega, hle⟩
  dsimp only [findPrimeAbove]
  exact ⟨h.1, by omega, h.2.2⟩

private lemma computePDel_dvd (T1 U1 : ℕ) : computePDel T1 U1 ∣ U1 := by
  unfold computePDel
  by_cases h1 : U1 ≤ 3 * T1
  · simp [h1]
  · by_cases h2 : U1 < 4 * T1
    · by_cases h3 : U1 % 3 = 0
      · simp [h1, h2, h3]; exact Nat.dvd_of_mod_eq_zero h3
      · simp [h1, h2, h3]
    · dsimp only
      simp only [h1, h2, ↓reduceIte]
      split_ifs with h4
      · exact Nat.dvd_of_mod_eq_zero h4.2
      · exact one_dvd U1

private lemma computePDel_pos (T1 U1 : ℕ) : 1 ≤ computePDel T1 U1 := by
  unfold computePDel
  by_cases h1 : U1 ≤ 3 * T1
  · simp [h1]
  · by_cases h2 : U1 < 4 * T1
    · by_cases h3 : U1 % 3 = 0 <;> simp [h1, h2, h3]
    · dsimp only
      simp only [h1, h2, ↓reduceIte]
      split_ifs with h4
      · exact Nat.pos_of_ne_zero h4.1
      · omega

private lemma computePDel_eq_one_or_odd_prime (T1 U1 : ℕ) (hodd : Odd U1) :
    computePDel T1 U1 = 1 ∨
      ((computePDel T1 U1).Prime ∧ computePDel T1 U1 ≠ 2 ∧ computePDel T1 U1 ∣ U1) := by
  have h2ndvd : ¬ (2 ∣ U1) := by
    rcases hodd with ⟨k, hk⟩; omega
  unfold computePDel
  by_cases h1 : U1 ≤ 3 * T1
  · simp [h1]
  · by_cases h2 : U1 < 4 * T1
    · by_cases h3 : U1 % 3 = 0
      · simp only [h1, h2, h3, ↓reduceIte]
        exact .inr ⟨by decide, by decide, Nat.dvd_of_mod_eq_zero h3⟩
      · simp [h1, h2, h3]
    · dsimp only
      simp only [h1, h2, ↓reduceIte]
      split_ifs with h4
      · have hdvd : findPrimeAbove (U1 / (2 * T1)) ∣ U1 := Nat.dvd_of_mod_eq_zero h4.2
        rcases (findPrimeAboveLoop_spec _ _).2 with h1' | ⟨hp, _, _⟩
        · exact .inl h1'
        · refine .inr ⟨hp, fun h2eq => h2ndvd (h2eq ▸ hdvd), hdvd⟩
      · exact .inl rfl

private lemma odd_of_dvd_odd {a b : ℕ} (h : a ∣ b) (hb : Odd b) : Odd a := by
  rcases h with ⟨k, rfl⟩
  exact (Nat.odd_mul.mp hb).1

private lemma squarefree_of_dvd {a b : ℕ} (h : a ∣ b) (hb : Squarefree b) : Squarefree a :=
  hb.squarefree_of_dvd h

private lemma oddPrimorial_eq_prod_erase_two (y : ℕ) :
    PrimeMTM.oddPrimorial y = ∏ p ∈ (Nat.primesLE y).erase 2, p := by
  unfold PrimeMTM.oddPrimorial
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Nat.mem_primesLE]
  constructor
  · rintro ⟨hlt, hp, hne2⟩
    exact ⟨hne2, by omega, hp⟩
  · rintro ⟨hne2, hle, hp⟩
    exact ⟨by omega, hp, hne2⟩

private lemma oddPrimorial_two_eq_one : PrimeMTM.oddPrimorial 2 = 1 := by
  rw [oddPrimorial_eq_prod_erase_two]
  have : (Nat.primesLE 2).erase 2 = ∅ := by
    ext p
    simp only [Finset.mem_erase, Nat.mem_primesLE, Finset.notMem_empty, iff_false]
    rintro ⟨hne2, hle, hp⟩
    have := hp.two_le
    omega
  rw [this, Finset.prod_empty]

private lemma oddPrimorial_le_pow {y : ℕ} (hy : 1 ≤ y) : PrimeMTM.oddPrimorial y ≤ y ^ (y + 1) := by
  unfold PrimeMTM.oddPrimorial
  calc ∏ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ p ≠ 2), p
      ≤ ∏ _p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ p ≠ 2), y :=
        Finset.prod_le_prod fun p hp => by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
    _ = y ^ ((Finset.range (y + 1)).filter (fun p => p.Prime ∧ p ≠ 2)).card := Finset.prod_const _
    _ ≤ y ^ (y + 1) := Nat.pow_le_pow_right (by omega)
          (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range]))

private lemma oddPrimorialAbove_lt_mul {B : ℕ} (hB : 2 ≤ B) :
    oddPrimorialAbove B < B * oddPrimorialStop B := by
  set y := oddPrimorialStop B
  have hy2 : 2 ≤ y := two_le_oddPrimorialStop B
  have hy3 : 3 ≤ y := by
    by_contra hlt
    have hy_eq : y = 2 := by omega
    have hge := le_oddPrimorialAbove B
    change B ≤ PrimeMTM.oddPrimorial y at hge
    rw [hy_eq, oddPrimorial_two_eq_one] at hge
    omega
  have hprev : PrimeMTM.oddPrimorial (y - 1) < B :=
    oddPrimorial_lt_of_lt_stop (by omega) (by omega)
  have hstep : PrimeMTM.oddPrimorial y ≤ PrimeMTM.oddPrimorial (y - 1) * y := by
    have hsub : y = (y - 1) + 1 := by omega
    conv_lhs => rw [hsub]
    rw [oddPrimorial_succ]
    split_ifs
    · rw [← hsub]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  have hmul : PrimeMTM.oddPrimorial (y - 1) * y < B * y :=
    Nat.mul_lt_mul_of_pos_right hprev (by omega)
  exact lt_of_le_of_lt hstep hmul

private lemma computePDel_bounds_of_ge_three {T1 : ℕ} (hT1 : 3 ≤ T1) :
    let U1 := oddPrimorialAbove T1
    let pDel := computePDel T1 U1
    T1 ≤ U1 / pDel ∧ U1 / pDel ≤ 3 * T1 := by
  set U1 := oddPrimorialAbove T1
  have hU1_ge : T1 ≤ U1 := le_oddPrimorialAbove T1
  have hU1_lt : U1 < T1 * oddPrimorialStop T1 := oddPrimorialAbove_lt_mul (by omega)
  have hy3 : 3 ≤ oddPrimorialStop T1 := by
    by_contra hlt
    have h2 : oddPrimorialStop T1 = 2 := by
      have := two_le_oddPrimorialStop T1; omega
    have : U1 = PrimeMTM.oddPrimorial 2 := by dsimp [U1, oddPrimorialAbove]; rw [h2]
    rw [oddPrimorial_two_eq_one] at this
    omega
  have h3dvd : 3 ∣ U1 :=
    PrimeMTM.dvd_oddPrimorial_of_odd_prime (by decide) (by decide) hy3
  unfold computePDel
  by_cases h1 : U1 ≤ 3 * T1
  · dsimp only
    rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), Nat.div_one]
    exact ⟨hU1_ge, h1⟩
  · by_cases h2 : U1 < 4 * T1
    · have hmod : U1 % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
      simp only [h1, h2, hmod, ↓reduceIte]
      have hmul : 3 * (U1 / 3) = U1 := Nat.mul_div_cancel' h3dvd
      omega
    · dsimp only
      simp only [h1, h2, ↓reduceIte]
      split_ifs with h4
      · set m := U1 / (2 * T1)
        have hm2 : 2 ≤ m := by
          have : 2 * (2 * T1) ≤ U1 := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr this
        obtain ⟨hp, hmlt, hple⟩ := findPrimeAbove_spec (m := m) (by omega)
        set p := findPrimeAbove m
        have hdvd : p ∣ U1 := Nat.dvd_of_mod_eq_zero h4.2
        have hmul : p * (U1 / p) = U1 := Nat.mul_div_cancel' hdvd
        have h2mT_le : 2 * m * T1 ≤ U1 := by
          have := Nat.mul_div_le U1 (2 * T1)
          dsimp only [m]; linarith
        have hU1_lt_m1 : U1 < (m + 1) * (2 * T1) := by
          have := Nat.lt_div_mul_add (a := U1) (b := 2 * T1) (by omega)
          dsimp only [m]; linarith
        have hlo : T1 ≤ U1 / p := by
          have : p * T1 ≤ p * (U1 / p) := by
            rw [hmul]; exact le_trans (Nat.mul_le_mul_right T1 hple) h2mT_le
          exact Nat.le_of_mul_le_mul_left this hp.pos
        have hhi : U1 / p ≤ 3 * T1 := by
          have : p * (U1 / p) < p * (2 * T1) := by
            rw [hmul]
            have : (m + 1) * (2 * T1) ≤ p * (2 * T1) := Nat.mul_le_mul_right _ (by omega)
            exact lt_of_lt_of_le hU1_lt_m1 this
          have hlt2 : U1 / p < 2 * T1 := Nat.lt_of_mul_lt_mul_left this
          omega
        exact ⟨hlo, hhi⟩
      · exfalso
        set m := U1 / (2 * T1)
        have hm2 : 2 ≤ m := by
          have : 2 * (2 * T1) ≤ U1 := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr this
        obtain ⟨hp, hmlt, hple⟩ := findPrimeAbove_spec (m := m) (by omega)
        have hp_ne2 : findPrimeAbove m ≠ 2 := by omega
        have h2m_lt_y : 2 * m < oddPrimorialStop T1 := by
          have h2mT_le : 2 * m * T1 ≤ U1 := by
            have := Nat.mul_div_le U1 (2 * T1); dsimp only [m]; linarith
          have : 2 * m * T1 < oddPrimorialStop T1 * T1 := by
            linarith [h2mT_le, hU1_lt]
          exact Nat.lt_of_mul_lt_mul_right this
        have hp_le_y : findPrimeAbove m ≤ oddPrimorialStop T1 := by omega
        have hdvd : findPrimeAbove m ∣ U1 :=
          PrimeMTM.dvd_oddPrimorial_of_odd_prime hp hp_ne2 hp_le_y
        exact h4 ⟨hp.ne_zero, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma rhoBoundedLoop_eq (acc d rem lim : ℕ)
    (hd3 : 3 ≤ d) (hdOdd : Odd d) (hsq : Squarefree rem) (hodd : Odd rem)
    (hmin : ∀ p, p.Prime → p ∣ rem → d ≤ p)
    (hmax : ∀ p, p.Prime → p ∣ rem → p ≤ lim) :
    rhoBoundedLoop acc d rem lim = acc * PrimeMTM.rho rem := by
  fun_induction rhoBoundedLoop acc d rem lim with
  | case1 acc d rem hstop =>
    have hrem1 : rem = 1 := by
      rcases hstop with hle | hgt | hdlt
      · have hpos : 0 < rem := Nat.pos_of_ne_zero hsq.ne_zero
        omega
      · by_contra hne1
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
        have h1 := hmin p hp hdvd
        have h2 := hmax p hp hdvd
        omega
      · omega
    subst hrem1
    simp [PrimeMTM.rho]
  | case2 acc d rem hstop hmod ih =>
    have hdvd : d ∣ rem := Nat.dvd_of_mod_eq_zero hmod
    have hdPrime : d.Prime := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hpr : p ∣ rem := dvd_trans hpd hdvd
      have hdp : d ≤ p := hmin p hp hpr
      have hpd_le : p ≤ d := Nat.le_of_dvd (by omega) hpd
      have : p = d := by omega
      exact this ▸ hp
    have hd_ne2 : d ≠ 2 := by omega
    have hdiv_sq : Squarefree (rem / d) := squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd) hsq
    have hdiv_odd : Odd (rem / d) := odd_of_dvd_odd (Nat.div_dvd_of_dvd hdvd) hodd
    have hdiv_ndvd : ¬ (d ∣ rem / d) := by
      intro hdd
      have hsqd : d * d ∣ rem := by
        rcases hdd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc rem = d * (rem / d) := (Nat.mul_div_cancel' hdvd).symm
          _ = d * (d * k) := by rw [hk]
          _ = d * d * k := by ring
      exact hdPrime.ne_one (Nat.isUnit_iff.mp (hsq d hsqd))
    have hdiv_min : ∀ p, p.Prime → p ∣ rem / d → d + 2 ≤ p := by
      intro p hp hpd
      have hpr : p ∣ rem := dvd_trans hpd (Nat.div_dvd_of_dvd hdvd)
      have hge : d ≤ p := hmin p hp hpr
      have hne : p ≠ d := fun heq => hdiv_ndvd (heq ▸ hpd)
      have hpOdd : p % 2 = 1 := by
        have := hp.eq_two_or_odd; omega
      rcases hdOdd with ⟨k, hk⟩
      omega
    have hdiv_max : ∀ p, p.Prime → p ∣ rem / d → p ≤ lim := fun p hp hpd =>
      hmax p hp (dvd_trans hpd (Nat.div_dvd_of_dvd hdvd))
    have hdOdd2 : Odd (d + 2) := by rcases hdOdd with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩
    rw [ih (by omega) hdOdd2 hdiv_sq hdiv_odd hdiv_min hdiv_max]
    have hd_mem : d ∈ rem.primeFactors := Nat.mem_primeFactors.mpr ⟨hdPrime, hdvd, hsq.ne_zero⟩
    have hrho : PrimeMTM.rho rem = ((d + 1) / 2) * PrimeMTM.rho (rem / d) := by
      unfold PrimeMTM.rho
      rw [PrimeMTM.primeFactors_div_prime_of_squarefree hsq hdPrime hdvd,
        ← Finset.mul_prod_erase _ _ hd_mem]
    rw [hrho]; ring
  | case3 acc d rem hstop hmod ih =>
    have hndvd : ¬ (d ∣ rem) := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
    have hmin2 : ∀ p, p.Prime → p ∣ rem → d + 2 ≤ p := by
      intro p hp hpr
      have hge : d ≤ p := hmin p hp hpr
      have hne : p ≠ d := fun heq => hndvd (heq ▸ hpr)
      have hpOdd : p % 2 = 1 := by
        have := hp.eq_two_or_odd; omega
      rcases hdOdd with ⟨k, hk⟩
      omega
    have hdOdd2 : Odd (d + 2) := by rcases hdOdd with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩
    exact ih (by omega) hdOdd2 hsq hodd hmin2 hmax

lemma rhoBounded_eq_rho {u lim : ℕ} (hsq : Squarefree u) (hodd : Odd u)
    (hmax : ∀ p, p.Prime → p ∣ u → p ≤ lim) :
    rhoBounded u lim = PrimeMTM.rho u := by
  have hmin : ∀ p, p.Prime → p ∣ u → 3 ≤ p := by
    intro p hp hdvd
    have h2 : p ≠ 2 := by
      intro heq; subst heq
      rcases hodd with ⟨k, hk⟩; rcases hdvd with ⟨m, hm⟩; omega
    have := hp.two_le; omega
  simpa [rhoBounded] using rhoBoundedLoop_eq 1 3 u lim le_rfl (by decide) hsq hodd hmin hmax

lemma rhoBoundedLoop_le (acc d rem lim : ℕ) (hd : 3 ≤ d) :
    rhoBoundedLoop acc d rem lim ≤ acc * max 1 rem := by
  fun_induction rhoBoundedLoop acc d rem lim with
  | case1 acc d rem _ =>
    exact Nat.le_mul_of_pos_right acc (by omega)
  | case2 acc d rem hstop hmod ih =>
    have h1 := ih (by omega)
    have hhd : (d + 1) / 2 ≤ d := by omega
    have hdv : d ∣ rem := Nat.dvd_of_mod_eq_zero hmod
    have hrem_pos : 1 ≤ rem := by omega
    have hdiv_pos : 1 ≤ rem / d := by
      have hlt : d ≤ rem := Nat.le_of_dvd (by omega) hdv
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmax1 : max 1 (rem / d) = rem / d := max_eq_right hdiv_pos
    have hmax2 : max 1 rem = rem := max_eq_right hrem_pos
    rw [hmax1] at h1
    rw [hmax2]
    calc _ ≤ acc * ((d + 1) / 2) * (rem / d) := h1
      _ = acc * (((d + 1) / 2) * (rem / d)) := by ring
      _ ≤ acc * (d * (rem / d)) := Nat.mul_le_mul_left acc (Nat.mul_le_mul_right _ hhd)
      _ = acc * rem := by rw [Nat.mul_div_cancel' hdv]
  | case3 acc d rem _ _ ih =>
    exact ih (by omega)

lemma rhoBounded_le (u lim : ℕ) : rhoBounded u lim ≤ max 1 u := by
  simpa [rhoBounded] using rhoBoundedLoop_le 1 3 u lim le_rfl

theorem computeSieveParams_W1_dvd_W2 (N : ℕ) :
    (computeSieveParams N).W1 ∣ (computeSieveParams N).W2 := by
  dsimp only [computeSieveParams]
  set T1 := approxLog N / 2000 + 1
  set U1 := oddPrimorialAbove T1
  set pDel := computePDel T1 U1
  set B2Target := max T1 (approxLog N ^ (2 * cParam + 11) * pDel)
  set U2 := oddPrimorialAbove B2Target
  have h12 : U1 ∣ U2 := oddPrimorialAbove_dvd_of_le (le_max_left _ _)
  have hp1 : pDel ∣ U1 := computePDel_dvd T1 U1
  have hp2 : pDel ∣ U2 := dvd_trans hp1 h12
  rcases h12 with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hp_pos : 0 < pDel := computePDel_pos T1 U1
  have hmul : pDel * (U2 / pDel) = pDel * ((U1 / pDel) * k) := by
    rw [Nat.mul_div_cancel' hp2, hk, ← mul_assoc, Nat.mul_div_cancel' hp1]
  exact Nat.eq_of_mul_eq_mul_left hp_pos hmul

theorem computeSieveParams_W2_dvd_W3 (N : ℕ) :
    (computeSieveParams N).W2 ∣ (computeSieveParams N).W3 := by
  dsimp only [computeSieveParams]
  set T1 := approxLog N / 2000 + 1
  set U1 := oddPrimorialAbove T1
  set pDel := computePDel T1 U1
  set B2Target := max T1 (approxLog N ^ (2 * cParam + 11) * pDel)
  set U2 := oddPrimorialAbove B2Target
  set W3 := oddPrimorialAbove (max B2Target (2 ^ (30 * approxLog (approxLog N) * approxLog (approxLog (approxLog N)))))
  have h23 : U2 ∣ W3 := oddPrimorialAbove_dvd_of_le (le_max_left _ _)
  have hp2 : pDel ∣ U2 := dvd_trans (computePDel_dvd T1 U1) (oddPrimorialAbove_dvd_of_le (le_max_left _ _))
  exact dvd_trans (Nat.div_dvd_of_dvd hp2) h23

theorem computeSieveParams_W1_dvd_W3 (N : ℕ) :
    (computeSieveParams N).W1 ∣ (computeSieveParams N).W3 :=
  dvd_trans (computeSieveParams_W1_dvd_W2 N) (computeSieveParams_W2_dvd_W3 N)

theorem computeSieveParams_W1_mul_Q (N : ℕ) :
    (computeSieveParams N).W1 * (computeSieveParams N).Q = (computeSieveParams N).W3 :=
  Nat.mul_div_cancel' (computeSieveParams_W1_dvd_W3 N)

theorem computeSieveParams_W3_squarefree (N : ℕ) : Squarefree (computeSieveParams N).W3 :=
  oddPrimorialAbove_squarefree _

theorem computeSieveParams_W3_odd (N : ℕ) : Odd (computeSieveParams N).W3 :=
  oddPrimorialAbove_odd _

theorem computeSieveParams_W2_squarefree (N : ℕ) : Squarefree (computeSieveParams N).W2 :=
  squarefree_of_dvd (computeSieveParams_W2_dvd_W3 N) (computeSieveParams_W3_squarefree N)

theorem computeSieveParams_W2_odd (N : ℕ) : Odd (computeSieveParams N).W2 :=
  odd_of_dvd_odd (computeSieveParams_W2_dvd_W3 N) (computeSieveParams_W3_odd N)

theorem computeSieveParams_W1_squarefree (N : ℕ) : Squarefree (computeSieveParams N).W1 :=
  squarefree_of_dvd (computeSieveParams_W1_dvd_W3 N) (computeSieveParams_W3_squarefree N)

theorem computeSieveParams_W1_odd (N : ℕ) : Odd (computeSieveParams N).W1 :=
  odd_of_dvd_odd (computeSieveParams_W1_dvd_W3 N) (computeSieveParams_W3_odd N)

theorem computeSieveParams_W1_le_two_pow_R2_sub_one (N : ℕ) :
    (computeSieveParams N).W1 ≤ 2 ^ (computeSieveParams N).R2 - 1 := by
  set p := computeSieveParams N
  have hlt : p.W1 < 2 ^ (natEnc p.W1).length := lt_two_pow_natEnc_length p.W1
  have hpow : 2 ^ (natEnc p.W1).length ≤ 2 ^ p.R2 :=
    Nat.pow_le_pow_right (by decide) (by dsimp only [p, computeSieveParams]; omega)
  omega

theorem computeSieveParams_irredF2_spec (N : ℕ) :
    2 ^ (computeSieveParams N).R2 ≤ (computeSieveParams N).irredF2 ∧
    (computeSieveParams N).irredF2 < 2 ^ ((computeSieveParams N).R2 + 1) ∧
    Irreducible (natToPolyF2 (computeSieveParams N).irredF2) ∧
    (natToPolyF2 (computeSieveParams N).irredF2).natDegree = (computeSieveParams N).R2 := by
  have hR2 : 1 ≤ (computeSieveParams N).R2 := by dsimp only [computeSieveParams]; omega
  exact findIrredF2_spec hR2

theorem computeSieveParams_rhoW1_eq (N : ℕ) :
    (computeSieveParams N).rhoW1 = PrimeMTM.rho (computeSieveParams N).W1 := by
  set T1 := approxLog N / 2000 + 1
  set U1 := oddPrimorialAbove T1
  set pDel := computePDel T1 U1
  have hW1_dvd_U1 : (computeSieveParams N).W1 ∣ U1 := Nat.div_dvd_of_dvd (computePDel_dvd T1 U1)
  have hmax : ∀ q, q.Prime → q ∣ (computeSieveParams N).W1 → q ≤ 2 * T1 + 2 := by
    intro q hq hdvd
    have hqU1 : q ∣ U1 := dvd_trans hdvd hW1_dvd_U1
    have hq_mem : q ∈ U1.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqU1, (oddPrimorialAbove_squarefree T1).ne_zero⟩
    have hq_le_stop : q ≤ oddPrimorialStop T1 := by
      have hU1eq : U1 = PrimeMTM.oddPrimorial (oddPrimorialStop T1) := rfl
      rw [hU1eq] at hqU1
      by_contra hgt
      have hcop : Nat.Coprime q (PrimeMTM.oddPrimorial (oddPrimorialStop T1)) := by
        rw [oddPrimorial_eq_prod_erase_two]
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hr_mem : r ∈ Nat.primesLE (oddPrimorialStop T1) := (Finset.mem_erase.mp hr).2
        have hr_le : r ≤ oddPrimorialStop T1 := (Nat.mem_primesLE.mp hr_mem).1
        have hr_p : r.Prime := (Nat.mem_primesLE.mp hr_mem).2
        exact (Nat.coprime_primes hq hr_p).mpr (by omega)
      exact hq.ne_one (hcop.eq_one_of_dvd hqU1)
    exact le_trans hq_le_stop (oddPrimorialStop_le_two_mul_add_two T1)
  exact rhoBounded_eq_rho (computeSieveParams_W1_squarefree N) (computeSieveParams_W1_odd N) hmax

theorem computeSieveParams_W3_dvd_L1 (N : ℕ) :
    (computeSieveParams N).W3 ∣ (computeSieveParams N).L1 := by
  dsimp only [computeSieveParams]
  set R1 := max 1 (approxLog (approxLog N))
  set B2 := max 1 (approxLog N / (12 * ((3 * cParam + 22) * R1)))
  set W3 := oddPrimorialAbove (max (max (approxLog N / 2000 + 1)
    (approxLog N ^ (2 * cParam + 11) * computePDel (approxLog N / 2000 + 1)
      (oddPrimorialAbove (approxLog N / 2000 + 1))))
    (2 ^ (30 * approxLog (approxLog N) * approxLog (approxLog (approxLog N)))))
  exact ⟨2 * B2 * ((N + 1 + (2 * R1 * B2 * W3 - 1)) / (2 * R1 * B2 * W3)), by ring⟩

theorem computeSieveParams_L1_dvd_n (N : ℕ) :
    (computeSieveParams N).L1 ∣ (computeSieveParams N).n :=
  ⟨(computeSieveParams N).R1, mul_comm _ _⟩

theorem computeSieveParams_W3_dvd_L0 (N : ℕ) :
    (computeSieveParams N).W3 ∣ (computeSieveParams N).L0 := by
  dsimp only [computeSieveParams]
  set R1 := max 1 (approxLog (approxLog N))
  set B2 := max 1 (approxLog N / (12 * ((3 * cParam + 22) * R1)))
  set W1 := oddPrimorialAbove (approxLog N / 2000 + 1) /
    computePDel (approxLog N / 2000 + 1) (oddPrimorialAbove (approxLog N / 2000 + 1))
  set rhoW1 := rhoBounded W1 (2 * (approxLog N / 2000 + 1) + 2)
  set K := max 1 (W1 / (rhoW1 * R1 ^ 6))
  set W3 := oddPrimorialAbove (max (max (approxLog N / 2000 + 1)
    (approxLog N ^ (2 * cParam + 11) * computePDel (approxLog N / 2000 + 1)
      (oddPrimorialAbove (approxLog N / 2000 + 1))))
    (2 ^ (30 * approxLog (approxLog N) * approxLog (approxLog (approxLog N)))))
  exact ⟨2 * B2 * ((N + 1 + (2 * K * B2 * W3 - 1)) / (2 * K * B2 * W3)), by ring⟩

theorem computeSieveParams_lt_n (N : ℕ) : N < (computeSieveParams N).n := by
  dsimp only [computeSieveParams]
  set R1 := max 1 (approxLog (approxLog N))
  set B2 := max 1 (approxLog N / (12 * ((3 * cParam + 22) * R1)))
  set W3 := oddPrimorialAbove (max (max (approxLog N / 2000 + 1)
    (approxLog N ^ (2 * cParam + 11) * computePDel (approxLog N / 2000 + 1)
      (oddPrimorialAbove (approxLog N / 2000 + 1))))
    (2 ^ (30 * approxLog (approxLog N) * approxLog (approxLog (approxLog N)))))
  set step1 := 2 * R1 * B2 * W3
  have hW3 : 1 ≤ W3 := Nat.pos_of_ne_zero (oddPrimorialAbove_squarefree _).ne_zero
  have hR1 : 1 ≤ R1 := le_max_left _ _
  have hB2 : 1 ≤ B2 := le_max_left _ _
  have hstep : 1 ≤ step1 := by
    have h1 : 1 ≤ R1 * B2 := Nat.mul_pos hR1 hB2
    have h2 : 1 ≤ R1 * B2 * W3 := Nat.mul_pos h1 hW3
    have h3 : step1 = 2 * (R1 * B2 * W3) := by dsimp only [step1]; ring
    omega
  have hmul_eq : R1 * (2 * B2 * W3 * ((N + 1 + (step1 - 1)) / step1)) =
      step1 * ((N + 1 + (step1 - 1)) / step1) := by dsimp only [step1]; ring
  rw [hmul_eq]
  have hdiv : N + 1 ≤ step1 * ((N + 1 + (step1 - 1)) / step1) := by
    have hrem := Nat.div_add_mod (N + 1 + (step1 - 1)) step1
    have hmod := Nat.mod_lt (N + 1 + (step1 - 1)) hstep
    omega
  omega

/-! ## Section 3: Elementary `rho` Decay Lemma and All Asymptotic Guarantees -/

lemma approxLog_bounds {x : ℕ} (hx : 1 ≤ x) :
    Real.log (x : ℝ) ≤ (approxLog x : ℝ) ∧
    (approxLog x : ℝ) ≤ (1.0013 : ℝ) * Real.log (x : ℝ) + 2 := by
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_pow : (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 x + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have hlog_lt : Real.log (x : ℝ) < ((Nat.log 2 x + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log hxpos hlt_pow
    rwa [Real.log_pow] at h
  have hge_pow : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have hlog_ge : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (by positivity) hge_pow
    rwa [Real.log_pow] at h
  have hdiv_ge : (694 : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) / 1000 <
      (((694 * (Nat.log 2 x + 1)) / 1000 + 1 : ℕ) : ℝ) := by
    have hmod := Nat.div_add_mod (694 * (Nat.log 2 x + 1)) 1000
    have hmlt := Nat.mod_lt (694 * (Nat.log 2 x + 1)) (by decide : 0 < 1000)
    have hcast : (694 * (Nat.log 2 x + 1) : ℝ) <
        1000 * (((694 * (Nat.log 2 x + 1)) / 1000 + 1 : ℕ) : ℝ) := by
      have : 694 * (Nat.log 2 x + 1) < 1000 * ((694 * (Nat.log 2 x + 1)) / 1000 + 1) := by omega
      exact_mod_cast this
    push_cast at hcast ⊢
    linarith
  have hdiv_le : (((694 * (Nat.log 2 x + 1)) / 1000 : ℕ) : ℝ) ≤
      (694 : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) / 1000 := by
    have hmul : 1000 * ((694 * (Nat.log 2 x + 1)) / 1000) ≤ 694 * (Nat.log 2 x + 1) :=
      Nat.mul_div_le _ _
    have hcast : (1000 : ℝ) * (((694 * (Nat.log 2 x + 1)) / 1000 : ℕ) : ℝ) ≤
        (694 : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    linarith
  constructor
  · unfold approxLog
    have h1 : ((Nat.log 2 x + 1 : ℕ) : ℝ) * Real.log 2 ≤
        (694 : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) / 1000 := by
      have hn : (0 : ℝ) ≤ ((Nat.log 2 x + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  · unfold approxLog
    have hnat_le : (Nat.log 2 x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog_ge
    have hratio : (694 : ℝ) / (1000 * Real.log 2) ≤ (1.0013 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
    have hcast_eq : (((694 * (Nat.log 2 x + 1)) / 1000 + 1 : ℕ) : ℝ) =
        (((694 * (Nat.log 2 x + 1)) / 1000 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast_eq]
    have hstep1 : (694 : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) / 1000 =
        (694 / 1000 : ℝ) * (Nat.log 2 x : ℝ) + 694 / 1000 := by push_cast; ring
    have hstep2 : (694 / 1000 : ℝ) * (Real.log (x : ℝ) / Real.log 2) =
        ((694 : ℝ) / (1000 * Real.log 2)) * Real.log (x : ℝ) := by ring
    have hstep3 : ((694 : ℝ) / (1000 * Real.log 2)) * Real.log (x : ℝ) ≤
        (1.0013 : ℝ) * Real.log (x : ℝ) := mul_le_mul_of_nonneg_right hratio hlog_nn
    nlinarith

/-- Elementary upper bound on `rho (oddPrimorial y) / oddPrimorial y` using only
`mertens_inv_prod_le` and `oddPrimorial y ≤ y ^ ω(oddPrimorial y)` (zero PNT!). -/
theorem rho_oddPrimorial_div_le {y : ℕ} (hy : 19 ≤ y) :
    ((PrimeMTM.rho (PrimeMTM.oddPrimorial y) : ℝ) / (PrimeMTM.oddPrimorial y : ℝ)) ≤
      (3.8 : ℝ) * Real.log (y : ℝ) *
        Real.exp (-Real.log 2 * (Real.log (PrimeMTM.oddPrimorial y : ℝ) / Real.log (y : ℝ))) := by
  set U := PrimeMTM.oddPrimorial y
  set S := (Nat.primesLE y).erase 2
  have hS_primes : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.mp (Finset.mem_erase.mp hp).2).2
  have hS_ne2 : ∀ p ∈ S, p ≠ 2 := fun p hp => (Finset.mem_erase.mp hp).1
  have hS_le : ∀ p ∈ S, p ≤ y := fun p hp => (Nat.mem_primesLE.mp (Finset.mem_erase.mp hp).2).1
  have hU_eq : U = ∏ p ∈ S, p := oddPrimorial_eq_prod_erase_two y
  have hU_pf : U.primeFactors = S := by
    ext p
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      rw [hU_eq] at hdvd
      have hex : ∃ q ∈ S, p ∣ q := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd
      rcases hex with ⟨q, hqS, hpq⟩
      have hqp : q.Prime := hS_primes q hqS
      rcases (Nat.dvd_prime hqp).mp hpq with h1 | rfl
      · exact absurd h1 hp.ne_one
      · exact hqS
    · intro hpS
      refine ⟨hS_primes p hpS, ?_, (PrimeMTM.oddPrimorial_pos y).ne'⟩
      rw [hU_eq]
      exact Finset.dvd_prod_of_mem _ hpS
  -- Step 1: exact product identity `rho U / U = (1/2)^|S| * ∏_{p ∈ S} (1 + 1/p)`
  have hprod_eq : (PrimeMTM.rho U : ℝ) / (U : ℝ) =
      ((1 / 2 : ℝ) ^ S.card) * ∏ p ∈ S, (1 + (1 : ℝ) / (p : ℝ)) := by
    unfold PrimeMTM.rho
    rw [hU_pf, hU_eq]
    push_cast
    rw [← Finset.prod_div_distrib]
    have hterm : ∀ p ∈ S, ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) =
        (1 / 2 : ℝ) * (1 + (1 : ℝ) / (p : ℝ)) := by
      intro p hpS
      have hp := hS_primes p hpS
      have hp2 := hS_ne2 p hpS
      have hpOdd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
      have hhalf : (2 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) + 1 := by
        have : 2 * ((p + 1) / 2) = p + 1 := by omega
        exact_mod_cast this
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      field_simp
      linarith
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
  -- Step 2: `∏_{p ∈ S} (1 + 1/p) ≤ ∏_{p ≤ y} (1 - 1/p)⁻¹ ≤ 3.8 * log y`
  have hmertens : ∏ p ∈ S, (1 + (1 : ℝ) / (p : ℝ)) ≤ (3.8 : ℝ) * Real.log (y : ℝ) := by
    have h1 : ∏ p ∈ S, (1 + (1 : ℝ) / (p : ℝ)) ≤
        ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
      refine PrimeMTM.real_prod_le_prod (fun p hpS => by positivity) (fun p hpS => ?_)
      have hp := hS_primes p hpS
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hpos : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
        rw [← one_div, sub_pos, div_lt_one (by linarith)]; exact hp_gt1
      rw [← one_div, le_div_iff₀ hpos, ← one_div]
      have hsq : (1 + 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) = 1 - (1 / (p : ℝ)) ^ 2 := by ring
      rw [hsq]
      nlinarith [sq_nonneg (1 / (p : ℝ))]
    have h2 : ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ≤
        ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹)⁻¹ := by
      have hge1 : ∀ p ∈ Nat.primesLE y, 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := fun p hp => by
        have hp_p := (Nat.mem_primesLE.mp hp).2
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_p.one_lt
        have hpos : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
          rw [← one_div, sub_pos, div_lt_one (by linarith)]; exact hp_gt1
        rw [one_le_inv₀ hpos, ← one_div]
        have : (0 : ℝ) < 1 / (p : ℝ) := by positivity
        linarith
      exact PrimeMTM.real_prod_le_prod_of_subset (Finset.erase_subset 2 _)
        (fun p hp => le_trans zero_le_one (hge1 p hp)) (fun p hp _ => hge1 p hp)
    exact le_trans (le_trans h1 h2) (PrimeMTM.mertens_inv_prod_le hy)
  -- Step 3: `U ≤ y ^ S.card`, so `S.card ≥ log U / log y`
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hlogy_pos : (0 : ℝ) < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hU_le_pow : (U : ℝ) ≤ (y : ℝ) ^ S.card := by
    have hnat : U ≤ y ^ S.card := by
      rw [hU_eq]
      calc ∏ p ∈ S, p ≤ ∏ _p ∈ S, y := Finset.prod_le_prod fun p hp => hS_le p hp
        _ = y ^ S.card := by rw [Finset.prod_const]
    exact_mod_cast hnat
  have hcard_ge : Real.log (U : ℝ) / Real.log (y : ℝ) ≤ (S.card : ℝ) := by
    rw [div_le_iff₀ hlogy_pos]
    have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (PrimeMTM.oddPrimorial_pos y)
    have h := Real.log_le_log hUpos hU_le_pow
    rwa [Real.log_pow] at h
  -- Step 4: `(1/2)^|S| = exp(-log 2 * |S|) ≤ exp(-log 2 * log U / log y)`
  have hhalf_pow : ((1 / 2 : ℝ) ^ S.card) ≤
      Real.exp (-Real.log 2 * (Real.log (U : ℝ) / Real.log (y : ℝ))) := by
    have heq : ((1 / 2 : ℝ) ^ S.card) = Real.exp (-Real.log 2 * (S.card : ℝ)) := by
      rw [show -Real.log 2 * (S.card : ℝ) = (S.card : ℝ) * Real.log (1 / 2 : ℝ) by
        rw [one_div, Real.log_inv]; ring]
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  rw [hprod_eq]
  have hprod_nn : 0 ≤ ∏ p ∈ S, (1 + (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  calc ((1 / 2 : ℝ) ^ S.card) * ∏ p ∈ S, (1 + (1 : ℝ) / (p : ℝ))
      ≤ Real.exp (-Real.log 2 * (Real.log (U : ℝ) / Real.log (y : ℝ))) *
          ((3.8 : ℝ) * Real.log (y : ℝ)) :=
        mul_le_mul hhalf_pow hmertens hprod_nn (Real.exp_nonneg _)
    _ = (3.8 : ℝ) * Real.log (y : ℝ) *
          Real.exp (-Real.log 2 * (Real.log (U : ℝ) / Real.log (y : ℝ))) := by ring

private lemma tendsto_natCast_log1 : Tendsto (fun N : ℕ => log1 (N : ℝ)) atTop atTop :=
  tendsto_log1_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_natCast_log2 : Tendsto (fun N : ℕ => log2 (N : ℝ)) atTop atTop :=
  tendsto_log2_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_natCast_log3 : Tendsto (fun N : ℕ => log3 (N : ℝ)) atTop atTop :=
  tendsto_log3_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_natCast_log2_div_log3 :
    Tendsto (fun N : ℕ => log2 (N : ℝ) / log3 (N : ℝ)) atTop atTop :=
  tendsto_log2_div_log3_atTop.comp tendsto_natCast_atTop_atTop

theorem computeSieveParams_W1_bounds :
    ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) / 2000 ≤ ((computeSieveParams N).W1 : ℝ) ∧
      ((computeSieveParams N).W1 : ℝ) ≤ Real.log (N : ℝ) / 500 := by
  have h1 : ∀ᶠ N : ℕ in atTop, (20000 : ℝ) ≤ Real.log (N : ℝ) :=
    tendsto_natCast_log1.eventually (eventually_ge_atTop 20000)
  filter_upwards [h1, eventually_ge_atTop 2] with N hlog hN2
  obtain ⟨hlo_hat, hhi_hat⟩ := approxLog_bounds (x := N) (by omega)
  set T1 := approxLog N / 2000 + 1
  have hT1_ge3 : 3 ≤ T1 := by
    have : (20000 : ℝ) ≤ (approxLog N : ℝ) := le_trans hlog hlo_hat
    have hnat : 20000 ≤ approxLog N := by exact_mod_cast this
    dsimp only [T1]; omega
  obtain ⟨hW1_lo, hW1_hi⟩ := computePDel_bounds_of_ge_three hT1_ge3
  have hT1_ge_log : Real.log (N : ℝ) / 2000 ≤ (T1 : ℝ) := by
    have hmod := Nat.div_add_mod (approxLog N) 2000
    have hmlt := Nat.mod_lt (approxLog N) (by decide : 0 < 2000)
    have hnat : approxLog N < 2000 * T1 := by dsimp only [T1]; omega
    have hcast : (approxLog N : ℝ) < 2000 * (T1 : ℝ) := by exact_mod_cast hnat
    linarith
  have hT1_le_log : (T1 : ℝ) ≤ (1.0013 / 2000 : ℝ) * Real.log (N : ℝ) + 2 := by
    have hmul : 2000 * (approxLog N / 2000) ≤ approxLog N := Nat.mul_div_le _ _
    have hcast : (2000 : ℝ) * ((approxLog N / 2000 : ℕ) : ℝ) ≤ (approxLog N : ℝ) := by
      exact_mod_cast hmul
    have hTeq : (T1 : ℝ) = ((approxLog N / 2000 : ℕ) : ℝ) + 1 := by
      dsimp only [T1]; push_cast; ring
    linarith
  have hW1_lo_R : (T1 : ℝ) ≤ ((computeSieveParams N).W1 : ℝ) := by exact_mod_cast hW1_lo
  have hW1_hi_R : ((computeSieveParams N).W1 : ℝ) ≤ 3 * (T1 : ℝ) := by exact_mod_cast hW1_hi
  constructor <;> linarith

theorem computeSieveParams_W2_bounds :
    ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (2 * cParam + 11) ≤ ((computeSieveParams N).W2 : ℝ) ∧
      ((computeSieveParams N).W2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * cParam + 12) := by
  obtain ⟨Csm, hCsm1, hCsm⟩ := oddPrimorialStop_smooth
  have hlog_big : ∀ᶠ N : ℕ in atTop, (20000 : ℝ) ≤ Real.log (N : ℝ) :=
    tendsto_natCast_log1.eventually (eventually_ge_atTop 20000)
  -- `log2 N / log1 N → 0`, so `(2 * Csm * 300) * log2 N + 10000 ≤ log1 N / 4` eventually
  have hratio : Tendsto (fun N : ℕ => log2 (N : ℝ) / log1 (N : ℝ)) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using h
    exact h'.comp tendsto_natCast_log1
  have hsm : ∀ᶠ N : ℕ in atTop,
      ((Csm : ℝ) * (400 * log2 (N : ℝ) + 1000)) ≤ Real.log (N : ℝ) / 4 := by
    have h1 := hratio.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (8 * (400 * (Csm : ℝ) + 1))))
    have h2 := tendsto_natCast_log1.eventually
      (eventually_ge_atTop (8 * ((Csm : ℝ) * 1000 + 1)))
    filter_upwards [h1, h2] with N hr hl
    dsimp only [log1] at hl hr
    have hlpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith [show (1 : ℝ) ≤ (Csm : ℝ) by exact_mod_cast hCsm1]
    have hr' : log2 (N : ℝ) < Real.log (N : ℝ) / (8 * (400 * (Csm : ℝ) + 1)) := by
      have hdiv := (div_lt_iff₀ hlpos).mp hr
      linarith [show 1 / (8 * (400 * (Csm : ℝ) + 1)) * Real.log (N : ℝ) =
        Real.log (N : ℝ) / (8 * (400 * (Csm : ℝ) + 1)) by ring]
    have hCpos : (0 : ℝ) < 400 * (Csm : ℝ) + 1 := by positivity
    have h1' : (Csm : ℝ) * 400 * log2 (N : ℝ) ≤ Real.log (N : ℝ) / 8 := by
      have hle : (Csm : ℝ) * 400 ≤ 400 * (Csm : ℝ) + 1 := by linarith
      have hnn : (0 : ℝ) ≤ log2 (N : ℝ) := by
        dsimp only [log2, log1]
        exact Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (Csm : ℝ) by exact_mod_cast hCsm1])
      calc (Csm : ℝ) * 400 * log2 (N : ℝ)
          ≤ (400 * (Csm : ℝ) + 1) * log2 (N : ℝ) := mul_le_mul_of_nonneg_right hle hnn
        _ ≤ (400 * (Csm : ℝ) + 1) * (Real.log (N : ℝ) / (8 * (400 * (Csm : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hr'.le hCpos.le
        _ = Real.log (N : ℝ) / 8 := by field_simp
    linarith
  filter_upwards [hlog_big, hsm, eventually_ge_atTop 2] with N hlog hsm_N hN2
  obtain ⟨hlo_hat, hhi_hat⟩ := approxLog_bounds (x := N) (by omega)
  set N1 := approxLog N
  set T1 := N1 / 2000 + 1
  set U1 := oddPrimorialAbove T1
  set pDel := computePDel T1 U1
  set B2T := max T1 (N1 ^ (2 * cParam + 11) * pDel)
  set U2 := oddPrimorialAbove B2T
  have hpDel_pos : 1 ≤ pDel := computePDel_pos T1 U1
  have hN1_ge : 20000 ≤ N1 := by exact_mod_cast le_trans hlog hlo_hat
  have hB2T_eq : B2T = N1 ^ (2 * cParam + 11) * pDel := by
    apply max_eq_right
    have hpow : N1 ≤ N1 ^ (2 * cParam + 11) :=
      Nat.le_self_pow (by decide : 2 * cParam + 11 ≠ 0) N1
    have : T1 ≤ N1 := by dsimp only [T1]; omega
    exact le_trans this (le_trans hpow (Nat.le_mul_of_pos_right _ hpDel_pos))
  -- Lower bound: `(log N)^91 ≤ N1^91 ≤ W2`
  have hlo_W2 : (Real.log (N : ℝ)) ^ (2 * cParam + 11) ≤ ((computeSieveParams N).W2 : ℝ) := by
    have hnat : N1 ^ (2 * cParam + 11) ≤ U2 / pDel := by
      have hge : N1 ^ (2 * cParam + 11) * pDel ≤ U2 := by
        rw [← hB2T_eq]; exact le_oddPrimorialAbove B2T
      exact (Nat.le_div_iff_mul_le hpDel_pos).mpr hge
    have hcast : ((N1 : ℝ) ^ (2 * cParam + 11)) ≤ ((computeSieveParams N).W2 : ℝ) := by
      exact_mod_cast hnat
    exact le_trans (pow_le_pow_left₀ (by linarith) hlo_hat _) hcast
  -- Upper bound: `W2 ≤ N1^91 * oddPrimorialStop B2T ≤ (log N)^92`
  have hB2T_ge2 : 2 ≤ B2T := by
    rw [hB2T_eq]
    have h1 : 2 ≤ N1 ^ (2 * cParam + 11) := le_trans (by omega) (Nat.le_self_pow (by decide) N1)
    exact le_trans h1 (Nat.le_mul_of_pos_right _ hpDel_pos)
  have hU2_le : U2 ≤ B2T * oddPrimorialStop B2T := oddPrimorialAbove_le_mul hB2T_ge2
  have hW2_le_mul : (computeSieveParams N).W2 ≤ N1 ^ (2 * cParam + 11) * oddPrimorialStop B2T := by
    change U2 / pDel ≤ _
    have hU2_le' : U2 ≤ N1 ^ (2 * cParam + 11) * pDel * oddPrimorialStop B2T := by
      nth_rw 1 [hB2T_eq] at hU2_le
      exact hU2_le
    have hrew : N1 ^ (2 * cParam + 11) * pDel * oddPrimorialStop B2T =
        pDel * (N1 ^ (2 * cParam + 11) * oddPrimorialStop B2T) := by ring
    rw [hrew] at hU2_le'
    exact Nat.div_le_of_le_mul hU2_le'
  -- Bound `|B2T| + 1 ≤ 400 * log2 N + 1000`
  have hB2T_len : ((natEnc B2T).length + 1 : ℝ) ≤ 400 * log2 (N : ℝ) + 1000 := by
    have hN1_len : ((natEnc N1).length : ℝ) ≤ Real.log (N1 : ℝ) / Real.log 2 + 1 :=
      PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega)
    have hT1_len : (natEnc T1).length ≤ (natEnc N1).length :=
      natEnc_length_mono (by dsimp only [T1]; omega)
    have hpDel_len : (natEnc pDel).length ≤ 2 * (natEnc T1).length + 4 := by
      have h1 : pDel ≤ U1 := Nat.le_of_dvd (PrimeMTM.oddPrimorial_pos _) (computePDel_dvd T1 U1)
      have h1' := natEnc_length_mono h1
      have h2 := natEnc_length_oddPrimorialAbove_le T1
      dsimp only [U1] at h1'
      omega
    have hpow_len : ∀ k, (natEnc (N1 ^ k)).length ≤ k * (natEnc N1).length + 1 := by
      intro k
      induction k with
      | zero => simp [natEnc_one]
      | succ k _ =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [pow_succ]
          by_cases h0 : N1 ^ k * N1 = 0
          · rw [h0, natEnc_zero]; simp
          · have hN1_lt : N1 < 2 ^ (natEnc N1).length := lt_two_pow_natEnc_length N1
            have hlt : N1 ^ k < 2 ^ (k * (natEnc N1).length) := by
              calc N1 ^ k < (2 ^ (natEnc N1).length) ^ k := Nat.pow_lt_pow_left hN1_lt hk0
                _ = 2 ^ (k * (natEnc N1).length) := by rw [← pow_mul, mul_comm]
            have hprod_lt : N1 ^ k * N1 < 2 ^ ((k + 1) * (natEnc N1).length) := by
              calc N1 ^ k * N1 < 2 ^ (k * (natEnc N1).length) * 2 ^ (natEnc N1).length :=
                    Nat.mul_lt_mul'' hlt hN1_lt
                _ = 2 ^ ((k + 1) * (natEnc N1).length) := by rw [← pow_add]; congr 1; ring
            have hlog := Nat.log_lt_of_lt_pow h0 hprod_lt
            rw [natEnc_length_eq_log2_add_one h0]
            omega
    have hB2_nat : (natEnc B2T).length ≤ 93 * (natEnc N1).length + 10 := by
      rw [hB2T_eq]
      have h1 := natEnc_length_mul_le (N1 ^ (2 * cParam + 11)) pDel
      have h2 := hpow_len (2 * cParam + 11)
      dsimp only [cParam, natEnc] at h1 h2 hpDel_len hT1_len ⊢
      omega
    have hlogN1 : Real.log (N1 : ℝ) ≤ log2 (N : ℝ) + 1 := by
      have hN1_le_2log : (N1 : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
      have h := Real.log_le_log (by positivity) hN1_le_2log
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      have hlog2_hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      dsimp only [log2, log1]; linarith
    have hlog2_lo : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hN1_len' : ((natEnc N1).length : ℝ) ≤ 2 * (log2 (N : ℝ) + 1) + 1 := by
      have hnn : 0 ≤ Real.log (N1 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N1))
      have hdiv : Real.log (N1 : ℝ) / Real.log 2 ≤ 2 * Real.log (N1 : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hlog2_lo])]
        nlinarith only [hnn, hlog2_lo]
      linarith only [hN1_len, hdiv, hlogN1]
    have hB2_cast : ((natEnc B2T).length : ℝ) ≤ 93 * ((natEnc N1).length : ℝ) + 10 := by
      exact_mod_cast hB2_nat
    linarith
  have hstop_le : (oddPrimorialStop B2T : ℝ) ≤ Real.log (N : ℝ) / 4 := by
    have h1 : (oddPrimorialStop B2T : ℝ) ≤ (Csm : ℝ) * ((natEnc B2T).length + 1 : ℝ) := by
      exact_mod_cast hCsm B2T
    exact le_trans (le_trans h1 (mul_le_mul_of_nonneg_left hB2T_len (Nat.cast_nonneg _))) hsm_N
  -- `(N1 / log N)^91 ≤ (1.002)^91 < 4`
  have hN1_ratio : (N1 : ℝ) ^ (2 * cParam + 11) ≤ 4 * (Real.log (N : ℝ)) ^ (2 * cParam + 11) := by
    have hle1 : (N1 : ℝ) ≤ (1.002 : ℝ) * Real.log (N : ℝ) := by linarith
    have hpow : (N1 : ℝ) ^ (2 * cParam + 11) ≤ ((1.002 : ℝ) * Real.log (N : ℝ)) ^ (2 * cParam + 11) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle1 _
    rw [mul_pow] at hpow
    have hc : ((1.002 : ℝ) ^ (2 * cParam + 11)) ≤ 4 := by
      have h1 : (1.002 : ℝ) ≤ Real.exp 0.002 := by linarith [Real.add_one_le_exp (0.002 : ℝ)]
      have h2 : (1.002 : ℝ) ^ (2 * cParam + 11) ≤ (Real.exp 0.002) ^ (2 * cParam + 11) :=
        pow_le_pow_left₀ (by norm_num) h1 _
      rw [← Real.exp_nat_mul] at h2
      have h3 : Real.exp (((2 * cParam + 11 : ℕ) : ℝ) * 0.002) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        dsimp only [cParam]; norm_num
      linarith [Real.exp_one_lt_d9]
    exact le_trans hpow (mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) _))
  refine ⟨hlo_W2, ?_⟩
  have hW2_cast : ((computeSieveParams N).W2 : ℝ) ≤
      (N1 : ℝ) ^ (2 * cParam + 11) * (oddPrimorialStop B2T : ℝ) := by
    exact_mod_cast hW2_le_mul
  calc ((computeSieveParams N).W2 : ℝ)
      ≤ (N1 : ℝ) ^ (2 * cParam + 11) * (oddPrimorialStop B2T : ℝ) := hW2_cast
    _ ≤ (4 * (Real.log (N : ℝ)) ^ (2 * cParam + 11)) * (Real.log (N : ℝ) / 4) :=
        mul_le_mul hN1_ratio hstop_le (Nat.cast_nonneg _) (by positivity)
    _ = (Real.log (N : ℝ)) ^ (2 * cParam + 12) := by
        rw [show 2 * cParam + 12 = (2 * cParam + 11) + 1 by rfl, pow_succ]; ring

theorem computeSieveParams_W3_bounds :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (20 * log2 (N : ℝ) * log3 (N : ℝ)) ≤ ((computeSieveParams N).W3 : ℝ) ∧
      ((computeSieveParams N).W3 : ℝ) ≤ Real.exp (45 * log2 (N : ℝ) * log3 (N : ℝ)) := by
  obtain ⟨Csm, hCsm1, hCsm⟩ := oddPrimorialStop_smooth
  have hlog1_big : ∀ᶠ N : ℕ in atTop, (20000 : ℝ) ≤ log1 (N : ℝ) :=
    tendsto_natCast_log1.eventually (eventually_ge_atTop 20000)
  have hlog2_big : ∀ᶠ N : ℕ in atTop, (1000 : ℝ) ≤ log2 (N : ℝ) :=
    tendsto_natCast_log2.eventually (eventually_ge_atTop 1000)
  have hlog3_big : ∀ᶠ N : ℕ in atTop, (200 : ℝ) ≤ log3 (N : ℝ) :=
    tendsto_natCast_log3.eventually (eventually_ge_atTop 200)
  -- Also `log (Csm * (100 * log2 N * log3 N + 100)) ≤ log2 N * log3 N` eventually
  have hsm_log : ∀ᶠ N : ℕ in atTop,
      ((Csm : ℝ) * (40 * log2 (N : ℝ) * log3 (N : ℝ) + 100)) ≤
        Real.exp (log2 (N : ℝ) * log3 (N : ℝ)) := by
    filter_upwards [tendsto_natCast_log2.eventually (eventually_ge_atTop (40 * (Csm : ℝ) + 100)),
      hlog3_big] with N hl2 hl3
    have hl2_nn : (0 : ℝ) ≤ log2 (N : ℝ) := by linarith [show (1 : ℝ) ≤ (Csm : ℝ) by exact_mod_cast hCsm1]
    have hl3_nn : (0 : ℝ) ≤ log3 (N : ℝ) := by linarith
    have hlin : (Csm : ℝ) * (40 * log2 (N : ℝ) * log3 (N : ℝ) + 100) ≤
        ((log2 (N : ℝ) * log3 (N : ℝ)) ^ 2) / 2 := by
      have h1 : (Csm : ℝ) * 40 ≤ log2 (N : ℝ) := by linarith
      have h2 : (Csm : ℝ) * 100 ≤ log2 (N : ℝ) * log3 (N : ℝ) := by nlinarith
      have hprod_ge4 : (4 : ℝ) ≤ log2 (N : ℝ) * log3 (N : ℝ) := by nlinarith
      have ht1 : (Csm : ℝ) * (40 * log2 (N : ℝ) * log3 (N : ℝ)) ≤
          ((log2 (N : ℝ) * log3 (N : ℝ)) ^ 2) / 4 := by
        have hstep1 : (Csm : ℝ) * 40 * (log2 (N : ℝ) * log3 (N : ℝ)) ≤
            log2 (N : ℝ) * (log2 (N : ℝ) * log3 (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hl2_nn hl3_nn)
        have hstep2 : log2 (N : ℝ) * (log2 (N : ℝ) * log3 (N : ℝ)) ≤
            ((log2 (N : ℝ) * log3 (N : ℝ)) ^ 2) / 4 := by
          have : 4 * (log2 (N : ℝ) * (log2 (N : ℝ) * log3 (N : ℝ))) ≤
              log3 (N : ℝ) * (log2 (N : ℝ) * (log2 (N : ℝ) * log3 (N : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hl2_nn (mul_nonneg hl2_nn hl3_nn))
          linarith [show log3 (N : ℝ) * (log2 (N : ℝ) * (log2 (N : ℝ) * log3 (N : ℝ))) =
            (log2 (N : ℝ) * log3 (N : ℝ)) ^ 2 by ring]
        linarith
      have ht2 : (Csm : ℝ) * 100 ≤ ((log2 (N : ℝ) * log3 (N : ℝ)) ^ 2) / 4 := by
        nlinarith [sq_nonneg (log2 (N : ℝ) * log3 (N : ℝ) - 2)]
      linarith
    have hexp_sq : ((log2 (N : ℝ) * log3 (N : ℝ)) ^ 2) / 2 ≤
        Real.exp (log2 (N : ℝ) * log3 (N : ℝ)) := by
      have hx : 0 ≤ log2 (N : ℝ) * log3 (N : ℝ) := mul_nonneg hl2_nn hl3_nn
      have h := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    exact le_trans hlin hexp_sq
  filter_upwards [hlog1_big, hlog2_big, hlog3_big, hsm_log, eventually_ge_atTop 2] with
    N hl1 hl2 hl3 hsm_N hN2
  set N1 := approxLog N
  set N2 := approxLog N1
  set N3 := approxLog N2
  have hN1_ge1 : 1 ≤ N1 := by unfold N1 approxLog; omega
  have hN2_ge1 : 1 ≤ N2 := by unfold N2 approxLog; omega
  have hN3_ge1 : 1 ≤ N3 := by unfold N3 approxLog; omega
  obtain ⟨hN1_lo, hN1_hi⟩ := approxLog_bounds (x := N) (by omega)
  obtain ⟨hN2_lo, hN2_hi⟩ := approxLog_bounds (x := N1) hN1_ge1
  obtain ⟨hN3_lo, hN3_hi⟩ := approxLog_bounds (x := N2) hN2_ge1
  have hl1_pos : (0 : ℝ) < Real.log (N : ℝ) := by dsimp only [log1] at hl1; linarith
  have hN2_ge_log2 : log2 (N : ℝ) ≤ (N2 : ℝ) := by
    have h := Real.log_le_log hl1_pos hN1_lo
    dsimp only [log2, log1]; exact le_trans h hN2_lo
  have hN3_ge_log3 : log3 (N : ℝ) ≤ (N3 : ℝ) := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < log2 (N : ℝ)) hN2_ge_log2
    dsimp only [log3]; exact le_trans h hN3_lo
  have hN2_le_log2 : (N2 : ℝ) ≤ (1.01 : ℝ) * log2 (N : ℝ) := by
    have hN1_le_2 : (N1 : ℝ) ≤ 2 * log1 (N : ℝ) := by dsimp only [log1] at hl1 ⊢; linarith
    have hlogN1 : Real.log (N1 : ℝ) ≤ log2 (N : ℝ) + 1 := by
      have h := Real.log_le_log (by positivity) hN1_le_2
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      dsimp only [log2, log1] at h ⊢; linarith
    linarith
  have hN3_le_log3 : (N3 : ℝ) ≤ (1.02 : ℝ) * log3 (N : ℝ) := by
    have hN2_le_2 : (N2 : ℝ) ≤ 2 * log2 (N : ℝ) := by linarith
    have hlogN2 : Real.log (N2 : ℝ) ≤ log3 (N : ℝ) + 1 := by
      have h := Real.log_le_log (by positivity) hN2_le_2
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hlog2_eq : Real.log (log2 (N : ℝ)) = log3 (N : ℝ) := rfl
      rw [hlog2_eq] at h; linarith
    linarith
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  -- Lower bound: `exp(20 * log2 * log3) ≤ 2^(30 * N2 * N3) ≤ B3Target ≤ W3`
  have hpow_ge : Real.exp (20 * log2 (N : ℝ) * log3 (N : ℝ)) ≤
      ((2 ^ (30 * N2 * N3) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have hprod : log2 (N : ℝ) * log3 (N : ℝ) ≤ (N2 : ℝ) * (N3 : ℝ) :=
      mul_le_mul hN2_ge_log2 hN3_ge_log3 (by linarith) (by linarith)
    have hprod_nn : (0 : ℝ) ≤ log2 (N : ℝ) * log3 (N : ℝ) := by nlinarith
    push_cast
    have h1 : (20 : ℝ) * log2 (N : ℝ) * log3 (N : ℝ) ≤ (30 * Real.log 2) * (log2 (N : ℝ) * log3 (N : ℝ)) := by
      calc (20 : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)
          = 20 * (log2 (N : ℝ) * log3 (N : ℝ)) := by ring
        _ ≤ (30 * Real.log 2) * (log2 (N : ℝ) * log3 (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hprod_nn
    have h2 : (30 * Real.log 2) * (log2 (N : ℝ) * log3 (N : ℝ)) ≤
        Real.log 2 * (30 * (N2 : ℝ) * (N3 : ℝ)) := by
      have : Real.log 2 * (30 * (N2 : ℝ) * (N3 : ℝ)) = (30 * Real.log 2) * ((N2 : ℝ) * (N3 : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hprod (by linarith)
    linarith
  have hW3_ge : Real.exp (20 * log2 (N : ℝ) * log3 (N : ℝ)) ≤ ((computeSieveParams N).W3 : ℝ) := by
    have hle : 2 ^ (30 * N2 * N3) ≤ (computeSieveParams N).W3 :=
      le_trans (le_max_right _ _) (le_oddPrimorialAbove _)
    exact le_trans hpow_ge (by exact_mod_cast hle)
  -- Show `B2Target ≤ 2^(30 * N2 * N3)` so `B3Target = 2^(30 * N2 * N3)`!
  set T1 := N1 / 2000 + 1
  set U1 := oddPrimorialAbove T1
  set pDel := computePDel T1 U1
  set B2T := max T1 (N1 ^ (2 * cParam + 11) * pDel)
  have hN1_ge20k : 20000 ≤ N1 := by
    dsimp only [log1] at hl1
    exact_mod_cast le_trans hl1 hN1_lo
  have hB2T_le_pow : B2T ≤ 2 ^ (30 * N2 * N3) := by
    have hT1_le_N1 : T1 ≤ N1 := by dsimp only [T1]; omega
    have hU1_le : U1 ≤ T1 * (2 * T1 + 2) := by
      have hT1_ge2 : 2 ≤ T1 := by dsimp only [T1]; omega
      exact le_trans (oddPrimorialAbove_le_mul hT1_ge2)
        (Nat.mul_le_mul_left T1 (oddPrimorialStop_le_two_mul_add_two T1))
    have hpDel_le : pDel ≤ U1 := Nat.le_of_dvd (PrimeMTM.oddPrimorial_pos _) (computePDel_dvd T1 U1)
    have hU1_le_N1_3 : U1 ≤ N1 ^ 3 := by
      have h1 : 2 * T1 + 2 ≤ N1 * N1 := by
        have : N1 ≤ N1 * N1 := Nat.le_mul_self N1
        dsimp only [T1]; omega
      calc U1 ≤ T1 * (2 * T1 + 2) := hU1_le
        _ ≤ N1 * (N1 * N1) := Nat.mul_le_mul hT1_le_N1 h1
        _ = N1 ^ 3 := by ring
    have hB2T_le_N1 : B2T ≤ N1 ^ 95 := by
      apply max_le
      · exact le_trans hT1_le_N1 (Nat.le_self_pow (by decide) N1)
      · calc N1 ^ (2 * cParam + 11) * pDel
            ≤ N1 ^ 91 * N1 ^ 3 := Nat.mul_le_mul_left _ (le_trans hpDel_le hU1_le_N1_3)
          _ = N1 ^ 94 := by ring
          _ ≤ N1 ^ 95 := Nat.pow_le_pow_right hN1_ge1 (by omega)
    have hN1_95_R : ((N1 ^ 95 : ℕ) : ℝ) ≤ ((2 ^ (30 * N2 * N3) : ℕ) : ℝ) := by
      have hN1_le_exp : (N1 : ℝ) ≤ Real.exp (2 * log2 (N : ℝ)) := by
        have h1 : (N1 : ℝ) ≤ 2 * Real.log (N : ℝ) := by dsimp only [log1] at hl1; linarith
        have h2 : Real.log (N : ℝ) = Real.exp (log2 (N : ℝ)) := by
          dsimp only [log2, log1]; exact (Real.exp_log hl1_pos).symm
        have h3 : (2 : ℝ) ≤ Real.exp (log2 (N : ℝ)) := by
          have := Real.add_one_le_exp (log2 (N : ℝ)); linarith
        calc (N1 : ℝ) ≤ 2 * Real.exp (log2 (N : ℝ)) := by rw [← h2]; exact h1
          _ ≤ Real.exp (log2 (N : ℝ)) * Real.exp (log2 (N : ℝ)) :=
              mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
          _ = Real.exp (2 * log2 (N : ℝ)) := by rw [← Real.exp_add]; ring_nf
      have h1 : ((N1 ^ 95 : ℕ) : ℝ) ≤ Real.exp (190 * log2 (N : ℝ)) := by
        push_cast
        calc (N1 : ℝ) ^ 95 ≤ (Real.exp (2 * log2 (N : ℝ))) ^ 95 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hN1_le_exp 95
          _ = Real.exp (190 * log2 (N : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have h2 : Real.exp (190 * log2 (N : ℝ)) ≤ Real.exp (20 * log2 (N : ℝ) * log3 (N : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : (190 : ℝ) ≤ 20 * log3 (N : ℝ) := by linarith
        have := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ log2 (N : ℝ))
        linarith
      exact le_trans (le_trans h1 h2) hpow_ge
    exact le_trans hB2T_le_N1 (by exact_mod_cast hN1_95_R)
  set B3T := max B2T (2 ^ (30 * N2 * N3))
  have hB3T_eq : B3T = 2 ^ (30 * N2 * N3) := max_eq_right hB2T_le_pow
  have hB3T_ge2 : 2 ≤ B3T := by
    rw [hB3T_eq]
    have h1 : 1 ≤ 30 * N2 * N3 := by
      have : 1 ≤ N2 * N3 := Nat.mul_pos hN2_ge1 hN3_ge1
      have : 30 * N2 * N3 = 30 * (N2 * N3) := by ring
      omega
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
  have hW3_le_mul : (computeSieveParams N).W3 ≤ B3T * oddPrimorialStop B3T :=
    oddPrimorialAbove_le_mul hB3T_ge2
  -- Bound `B3T ≤ exp(25 * log2 * log3)` and `oddPrimorialStop B3T ≤ exp(log2 * log3)`
  have hB3T_le_exp : (B3T : ℝ) ≤ Real.exp (25 * log2 (N : ℝ) * log3 (N : ℝ)) := by
    rw [hB3T_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have hprod : (N2 : ℝ) * (N3 : ℝ) ≤ (1.01 * 1.02 : ℝ) * (log2 (N : ℝ) * log3 (N : ℝ)) := by
      calc (N2 : ℝ) * (N3 : ℝ) ≤ (1.01 * log2 (N : ℝ)) * (1.02 * log3 (N : ℝ)) :=
            mul_le_mul hN2_le_log2 hN3_le_log3 (Nat.cast_nonneg _) (by linarith)
        _ = (1.01 * 1.02 : ℝ) * (log2 (N : ℝ) * log3 (N : ℝ)) := by ring
    push_cast
    have h1 : Real.log 2 * (30 * (N2 : ℝ) * (N3 : ℝ)) ≤
        (30 * 0.694) * ((1.01 * 1.02 : ℝ) * (log2 (N : ℝ) * log3 (N : ℝ))) := by
      have hlog_mul : Real.log 2 * (30 * (N2 : ℝ) * (N3 : ℝ)) ≤
          (30 * 0.694) * ((N2 : ℝ) * (N3 : ℝ)) := by
        have : Real.log 2 * (30 * (N2 : ℝ) * (N3 : ℝ)) = (30 * Real.log 2) * ((N2 : ℝ) * (N3 : ℝ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact le_trans hlog_mul (mul_le_mul_of_nonneg_left hprod (by norm_num))
    have hprod_nn : (0 : ℝ) ≤ log2 (N : ℝ) * log3 (N : ℝ) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hstop_le_exp : (oddPrimorialStop B3T : ℝ) ≤ Real.exp (log2 (N : ℝ) * log3 (N : ℝ)) := by
    have hlen : (natEnc B3T).length = 30 * N2 * N3 + 1 := by
      rw [hB3T_eq, natEnc_length_eq_log2_add_one (by positivity), Nat.log_pow (by decide : 1 < 2)]
    have h1 : (oddPrimorialStop B3T : ℝ) ≤ (Csm : ℝ) * ((30 * N2 * N3 + 2 : ℕ) : ℝ) := by
      have := hCsm B3T
      rw [hlen] at this
      exact_mod_cast this
    have h2 : ((30 * N2 * N3 + 2 : ℕ) : ℝ) ≤ 40 * log2 (N : ℝ) * log3 (N : ℝ) + 100 := by
      have hprod : (N2 : ℝ) * (N3 : ℝ) ≤ (1.01 * 1.02 : ℝ) * (log2 (N : ℝ) * log3 (N : ℝ)) := by
        calc (N2 : ℝ) * (N3 : ℝ) ≤ (1.01 * log2 (N : ℝ)) * (1.02 * log3 (N : ℝ)) :=
              mul_le_mul hN2_le_log2 hN3_le_log3 (Nat.cast_nonneg _) (by linarith)
          _ = (1.01 * 1.02 : ℝ) * (log2 (N : ℝ) * log3 (N : ℝ)) := by ring
      have hprod_nn : (0 : ℝ) ≤ log2 (N : ℝ) * log3 (N : ℝ) :=
        mul_nonneg (by linarith) (by linarith)
      push_cast; linarith
    exact le_trans (le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))) hsm_N
  refine ⟨hW3_ge, ?_⟩
  have hcast : ((computeSieveParams N).W3 : ℝ) ≤ (B3T : ℝ) * (oddPrimorialStop B3T : ℝ) := by
    exact_mod_cast hW3_le_mul
  have hprod_nn : (0 : ℝ) ≤ log2 (N : ℝ) * log3 (N : ℝ) :=
    mul_nonneg (by linarith) (by linarith)
  calc ((computeSieveParams N).W3 : ℝ)
      ≤ (B3T : ℝ) * (oddPrimorialStop B3T : ℝ) := hcast
    _ ≤ Real.exp (25 * log2 (N : ℝ) * log3 (N : ℝ)) * Real.exp (log2 (N : ℝ) * log3 (N : ℝ)) :=
        mul_le_mul hB3T_le_exp hstop_le_exp (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (26 * log2 (N : ℝ) * log3 (N : ℝ)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (45 * log2 (N : ℝ) * log3 (N : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)

theorem computeSieveParams_rhoW1_div_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ((PrimeMTM.rho (computeSieveParams N).W1 : ℝ) / ((computeSieveParams N).W1 : ℝ)) ≤
        Real.exp (-((Real.log 2 - ε) * log2 (N : ℝ) / log3 (N : ℝ))) := by
  obtain ⟨Csm, hCsm1, hCsm⟩ := oddPrimorialStop_smooth
  -- Constant `C1 := Csm * 4 + 20`: eventually `y1 := oddPrimorialStop T1 ≤ C1 * log2 N`
  set C1 : ℝ := (Csm : ℝ) * 4 + 20
  have hC1_pos : (0 : ℝ) < C1 := by positivity
  -- Use `log2 / log3 → ∞` and `log3 → ∞` to absorb all `O(1)` and `log log3` error terms into `ε`!
  have h1 : ∀ᶠ N : ℕ in atTop, (20000 : ℝ) ≤ log1 (N : ℝ) :=
    tendsto_natCast_log1.eventually (eventually_ge_atTop 20000)
  -- `U1 ≥ T1 ≥ log1 N / 2000`, so `y1 = oddPrimorialStop T1 ≥ 19` eventually (since `oddPrimorial 18 ≤ 18^19`)
  have hy19 : ∀ᶠ N : ℕ in atTop, (2000 * ((18 ^ 19 + 1 : ℕ) : ℝ)) ≤ log1 (N : ℝ) :=
    tendsto_natCast_log1.eventually (eventually_ge_atTop _)
  -- `(log (7.6 * (log3 N + log C1))) / (log2 N / log3 N) → 0`
  have hratio_log : ∀ᶠ N : ℕ in atTop,
      Real.log (7.6 * (log3 (N : ℝ) + Real.log C1)) ≤
        (ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ)) := by
    have hlog_sub : ∀ᶠ N : ℕ in atTop,
        7.6 * (log3 (N : ℝ) + Real.log C1) ≤ Real.exp ((ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ))) := by
      have hsq : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have hsqN : Tendsto (fun N : ℕ => (log3 (N : ℝ)) ^ 2 / log2 (N : ℝ)) atTop (nhds 0) :=
        hsq.comp tendsto_natCast_log2
      have hsmall := hsqN.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 32))
      filter_upwards [hsmall, tendsto_natCast_log3.eventually (eventually_ge_atTop (max 10 (|Real.log C1| + 1))),
        tendsto_natCast_log2.eventually (eventually_ge_atTop 10)] with N hs hl3 hl2
      have hl3_pos : (0 : ℝ) < log3 (N : ℝ) := by linarith [le_max_left (10 : ℝ) (|Real.log C1| + 1)]
      have hl2_pos : (0 : ℝ) < log2 (N : ℝ) := by linarith
      have hC1_le : Real.log C1 ≤ log3 (N : ℝ) :=
        le_trans (le_abs_self _) (by linarith [le_max_right (10 : ℝ) (|Real.log C1| + 1)])
      have h16 : 7.6 * (log3 (N : ℝ) + Real.log C1) ≤ 16 * log3 (N : ℝ) := by linarith
      have hdiv : 16 * log3 (N : ℝ) ≤ (ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ)) := by
        rw [div_lt_iff₀ hl2_pos] at hs
        rw [← mul_div_assoc, le_div_iff₀ hl3_pos]
        have : (log3 (N : ℝ)) ^ 2 = log3 (N : ℝ) * log3 (N : ℝ) := sq _
        nlinarith
      have hexp := Real.add_one_le_exp ((ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ)))
      linarith
    filter_upwards [hlog_sub, tendsto_natCast_log3.eventually (eventually_ge_atTop (|Real.log C1| + 2))] with
      N hsub hl3
    have hpos : (0 : ℝ) < 7.6 * (log3 (N : ℝ) + Real.log C1) := by
      have : -Real.log C1 ≤ |Real.log C1| := neg_le_abs _
      linarith
    have := Real.log_le_log hpos hsub
    rwa [Real.log_exp] at this
  -- Also `(log 2) * (log2 N - log 2000) / (log3 N + log C1) ≥ (log 2 - ε/2) * (log2 N / log3 N)` eventually
  have hmain_ratio : ∀ᶠ N : ℕ in atTop,
      (Real.log 2 - ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ)) ≤
        Real.log 2 * ((log2 (N : ℝ) - Real.log 2000) / (log3 (N : ℝ) + Real.log C1)) := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hL3 : ∀ᶠ N : ℕ in atTop, max 10 ((4 * Real.log 2 / ε) * (|Real.log C1| + 1)) ≤ log3 (N : ℝ) :=
      tendsto_natCast_log3.eventually (eventually_ge_atTop _)
    have hL2 : ∀ᶠ N : ℕ in atTop, max 100 ((4 * Real.log 2 / ε) * (Real.log 2000 + 1)) ≤ log2 (N : ℝ) :=
      tendsto_natCast_log2.eventually (eventually_ge_atTop _)
    filter_upwards [hL3, hL2] with N hl3 hl2
    have hl3_ge10 : (10 : ℝ) ≤ log3 (N : ℝ) := le_trans (le_max_left _ _) hl3
    have hl2_ge100 : (100 : ℝ) ≤ log2 (N : ℝ) := le_trans (le_max_left _ _) hl2
    have hC1_bound : Real.log 2 * Real.log C1 ≤ (ε / 4) * log3 (N : ℝ) := by
      have h1 : (4 * Real.log 2 / ε) * (|Real.log C1| + 1) ≤ log3 (N : ℝ) := le_trans (le_max_right _ _) hl3
      have h2 : Real.log 2 * (|Real.log C1| + 1) ≤ (ε / 4) * log3 (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 4)
        have hEq : (ε / 4) * ((4 * Real.log 2 / ε) * (|Real.log C1| + 1)) =
            Real.log 2 * (|Real.log C1| + 1) := by field_simp
        linarith
      nlinarith [le_abs_self (Real.log C1)]
    have h2000_bound : Real.log 2 * Real.log 2000 ≤ (ε / 4) * log2 (N : ℝ) := by
      have h1 : (4 * Real.log 2 / ε) * (Real.log 2000 + 1) ≤ log2 (N : ℝ) := le_trans (le_max_right _ _) hl2
      have h2 : Real.log 2 * (Real.log 2000 + 1) ≤ (ε / 4) * log2 (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 4)
        have hEq : (ε / 4) * ((4 * Real.log 2 / ε) * (Real.log 2000 + 1)) =
            Real.log 2 * (Real.log 2000 + 1) := by field_simp
        linarith
      nlinarith
    have hden_pos : (0 : ℝ) < log3 (N : ℝ) + Real.log C1 := by
      have h1 : Real.log C1 ≥ 0 := Real.log_nonneg (by dsimp only [C1]; linarith [show (1 : ℝ) ≤ (Csm : ℝ) by exact_mod_cast hCsm1])
      linarith
    have hden2_pos : (0 : ℝ) < log3 (N : ℝ) := by linarith
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hden2_pos hden_pos]
    -- Need `(log 2 - ε/2) * log2 * (log3 + log C1) ≤ log 2 * (log2 - log 2000) * log3`
    have hC1_nn : (0 : ℝ) ≤ Real.log C1 := Real.log_nonneg (by dsimp only [C1]; linarith [show (1 : ℝ) ≤ (Csm : ℝ) by exact_mod_cast hCsm1])
    have hdiff : Real.log 2 * (log2 (N : ℝ) - Real.log 2000) * log3 (N : ℝ) -
        (Real.log 2 - ε / 2) * log2 (N : ℝ) * (log3 (N : ℝ) + Real.log C1) =
        log2 (N : ℝ) * ((ε / 4) * log3 (N : ℝ) - Real.log 2 * Real.log C1) +
        log3 (N : ℝ) * ((ε / 4) * log2 (N : ℝ) - Real.log 2 * Real.log 2000) +
        (ε / 2) * log2 (N : ℝ) * Real.log C1 := by ring
    have ht1 : (0 : ℝ) ≤ log2 (N : ℝ) * ((ε / 4) * log3 (N : ℝ) - Real.log 2 * Real.log C1) :=
      mul_nonneg (by linarith) (by linarith)
    have ht2 : (0 : ℝ) ≤ log3 (N : ℝ) * ((ε / 4) * log2 (N : ℝ) - Real.log 2 * Real.log 2000) :=
      mul_nonneg (by linarith) (by linarith)
    have ht3 : (0 : ℝ) ≤ (ε / 2) * log2 (N : ℝ) * Real.log C1 := by positivity
    linarith
  filter_upwards [h1, hy19, hratio_log, hmain_ratio,
    tendsto_natCast_log2.eventually (eventually_ge_atTop 100),
    tendsto_natCast_log3.eventually (eventually_ge_atTop 10),
    eventually_ge_atTop 2] with N hl1 hy19_N hrl hmr hl2 hl3 hN2
  set T1 := approxLog N / 2000 + 1
  set U1 := oddPrimorialAbove T1
  set y1 := oddPrimorialStop T1
  obtain ⟨hlo_hat, hhi_hat⟩ := approxLog_bounds (x := N) (by omega)
  have hT1_ge_log : log1 (N : ℝ) / 2000 ≤ (T1 : ℝ) := by
    have hmod := Nat.div_add_mod (approxLog N) 2000
    have hmlt := Nat.mod_lt (approxLog N) (by decide : 0 < 2000)
    have hnat : approxLog N < 2000 * T1 := by dsimp only [T1]; omega
    have hcast : (approxLog N : ℝ) < 2000 * (T1 : ℝ) := by exact_mod_cast hnat
    dsimp only [log1]; linarith
  have hT1_ge18 : 18 ^ 19 + 1 ≤ T1 := by
    have : ((18 ^ 19 + 1 : ℕ) : ℝ) ≤ (T1 : ℝ) := by linarith
    exact_mod_cast this
  have hy1_ge19 : 19 ≤ y1 := by
    by_contra hlt
    have hle18 : y1 ≤ 18 := by omega
    have hU1_le : U1 ≤ PrimeMTM.oddPrimorial 18 :=
      Nat.le_of_dvd (PrimeMTM.oddPrimorial_pos 18) (PrimeMTM.oddPrimorial_dvd_oddPrimorial hle18)
    have h18 : PrimeMTM.oddPrimorial 18 ≤ 18 ^ 19 := oddPrimorial_le_pow (by decide)
    have hge : T1 ≤ U1 := le_oddPrimorialAbove T1
    omega
  -- `rho W1 / W1 ≤ 2 * (rho U1 / U1)`
  have hrho_step : ((PrimeMTM.rho (computeSieveParams N).W1 : ℝ) / ((computeSieveParams N).W1 : ℝ)) ≤
      2 * ((PrimeMTM.rho U1 : ℝ) / (U1 : ℝ)) := by
    change (PrimeMTM.rho (U1 / computePDel T1 U1) : ℝ) / ((U1 / computePDel T1 U1 : ℕ) : ℝ) ≤ _
    rcases computePDel_eq_one_or_odd_prime T1 U1 (oddPrimorialAbove_odd T1) with h1 | ⟨hp, hp2, hdvd⟩
    · rw [h1, Nat.div_one]
      have : (0 : ℝ) ≤ (PrimeMTM.rho U1 : ℝ) / (U1 : ℝ) := by positivity
      linarith
    · exact PrimeMTM.rho_div_ratio_le_two (oddPrimorialAbove_squarefree T1) hp hp2 hdvd
  -- Bound `y1 ≤ C1 * log2 N`
  have hy1_le : (y1 : ℝ) ≤ C1 * log2 (N : ℝ) := by
    have hT1_le : (T1 : ℝ) ≤ log1 (N : ℝ) := by
      have hmul : 2000 * (approxLog N / 2000) ≤ approxLog N := Nat.mul_div_le _ _
      have hcast : (2000 : ℝ) * ((approxLog N / 2000 : ℕ) : ℝ) ≤ (approxLog N : ℝ) := by
        exact_mod_cast hmul
      have hTeq : (T1 : ℝ) = ((approxLog N / 2000 : ℕ) : ℝ) + 1 := by
        dsimp only [T1]; push_cast; ring
      dsimp only [log1] at hl1 ⊢; linarith
    have hT1_len : ((natEnc T1).length : ℝ) ≤ Real.log (T1 : ℝ) / Real.log 2 + 1 :=
      PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega)
    have hlogT1 : Real.log (T1 : ℝ) ≤ log2 (N : ℝ) :=
      Real.log_le_log (by positivity) hT1_le
    have hlog2_lo : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlen_le : ((natEnc T1).length + 1 : ℝ) ≤ 4 * log2 (N : ℝ) := by
      have hnn : 0 ≤ Real.log (T1 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T1))
      have hdiv : Real.log (T1 : ℝ) / Real.log 2 ≤ 2 * Real.log (T1 : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hlog2_lo])]
        nlinarith only [hnn, hlog2_lo]
      linarith only [hT1_len, hdiv, hlogT1, hl2]
    have hsm1 : (y1 : ℝ) ≤ (Csm : ℝ) * ((natEnc T1).length + 1 : ℝ) := by exact_mod_cast hCsm T1
    calc (y1 : ℝ) ≤ (Csm : ℝ) * (4 * log2 (N : ℝ)) :=
          le_trans hsm1 (mul_le_mul_of_nonneg_left hlen_le (Nat.cast_nonneg _))
      _ ≤ C1 * log2 (N : ℝ) := by
          have : (Csm : ℝ) * (4 * log2 (N : ℝ)) = ((Csm : ℝ) * 4) * log2 (N : ℝ) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by dsimp only [C1]; linarith) (by linarith only [hl2])
  have hlogy1_le : Real.log (y1 : ℝ) ≤ log3 (N : ℝ) + Real.log C1 := by
    have h := Real.log_le_log (by positivity) hy1_le
    rw [Real.log_mul hC1_pos.ne' (by linarith)] at h
    have hlog2_eq : Real.log (log2 (N : ℝ)) = log3 (N : ℝ) := rfl
    rw [hlog2_eq] at h; linarith
  have hlogy1_pos : (0 : ℝ) < Real.log (y1 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y1))
  have hlogU1_ge : log2 (N : ℝ) - Real.log 2000 ≤ Real.log (U1 : ℝ) := by
    have hge : log1 (N : ℝ) / 2000 ≤ (U1 : ℝ) :=
      le_trans hT1_ge_log (by exact_mod_cast le_oddPrimorialAbove T1)
    have h := Real.log_le_log (by linarith : (0 : ℝ) < log1 (N : ℝ) / 2000) hge
    rw [Real.log_div (by linarith) (by norm_num)] at h
    dsimp only [log2]; exact h
  have hU1_div_y1 : (log2 (N : ℝ) - Real.log 2000) / (log3 (N : ℝ) + Real.log C1) ≤
      Real.log (U1 : ℝ) / Real.log (y1 : ℝ) := by
    have hnum_nn : 0 ≤ log2 (N : ℝ) - Real.log 2000 := by
      have : Real.log 2000 < 10 := by
        have h1 : (2000 : ℝ) < Real.exp 10 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 7
          simp [Finset.sum_range_succ, Nat.factorial] at this
          norm_num at this; linarith
        have := Real.log_lt_log (by norm_num) h1
        rwa [Real.log_exp] at this
      linarith
    have hlogU1_nn : 0 ≤ Real.log (U1 : ℝ) := le_trans hnum_nn hlogU1_ge
    exact div_le_div₀ hlogU1_nn hlogU1_ge hlogy1_pos hlogy1_le
  -- Combine `rho_oddPrimorial_div_le` + `hrho_step` + `hrl` + `hmr`!
  have hmain := rho_oddPrimorial_div_le hy1_ge19
  have hC1_ge1 : (1 : ℝ) ≤ C1 := by
    dsimp only [C1]; linarith [show (1 : ℝ) ≤ (Csm : ℝ) by exact_mod_cast hCsm1]
  have h76_pos : (0 : ℝ) < 7.6 * (log3 (N : ℝ) + Real.log C1) := by
    have : 0 ≤ Real.log C1 := Real.log_nonneg hC1_ge1
    linarith
  have hpref : (7.6 : ℝ) * Real.log (y1 : ℝ) ≤
      Real.exp ((ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ))) := by
    have h1 : (7.6 : ℝ) * Real.log (y1 : ℝ) ≤ 7.6 * (log3 (N : ℝ) + Real.log C1) := by linarith
    have h2 : 7.6 * (log3 (N : ℝ) + Real.log C1) =
        Real.exp (Real.log (7.6 * (log3 (N : ℝ) + Real.log C1))) := (Real.exp_log h76_pos).symm
    rw [h2] at h1
    exact le_trans h1 (Real.exp_le_exp.mpr hrl)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_main : Real.exp (-Real.log 2 * (Real.log (U1 : ℝ) / Real.log (y1 : ℝ))) ≤
      Real.exp (-((Real.log 2 - ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ)))) := by
    apply Real.exp_le_exp.mpr
    have : (Real.log 2 - ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ)) ≤
        Real.log 2 * (Real.log (U1 : ℝ) / Real.log (y1 : ℝ)) :=
      le_trans hmr (mul_le_mul_of_nonneg_left hU1_div_y1 hlog2_pos.le)
    linarith
  calc ((PrimeMTM.rho (computeSieveParams N).W1 : ℝ) / ((computeSieveParams N).W1 : ℝ))
      ≤ 2 * ((PrimeMTM.rho U1 : ℝ) / (U1 : ℝ)) := hrho_step
    _ ≤ 2 * ((3.8 : ℝ) * Real.log (y1 : ℝ) *
          Real.exp (-Real.log 2 * (Real.log (U1 : ℝ) / Real.log (y1 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = ((7.6 : ℝ) * Real.log (y1 : ℝ)) *
          Real.exp (-Real.log 2 * (Real.log (U1 : ℝ) / Real.log (y1 : ℝ))) := by ring
    _ ≤ Real.exp ((ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ))) *
          Real.exp (-((Real.log 2 - ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ)))) :=
        mul_le_mul hpref hexp_main (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (-((Real.log 2 - ε) * log2 (N : ℝ) / log3 (N : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring

theorem computeSieveParams_rhoW3_div_le :
    ∀ᶠ N : ℕ in atTop,
      ((PrimeMTM.rho (computeSieveParams N).W3 : ℝ) / ((computeSieveParams N).W3 : ℝ)) ≤
        (Real.log (N : ℝ)) ^ (-12 : ℤ) := by
  obtain ⟨Csm, hCsm1, hCsm⟩ := oddPrimorialStop_smooth
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsmall3 : ∀ᶠ N : ℕ in atTop, Real.log (log3 (N : ℝ)) / log3 (N : ℝ) < (0.005 : ℝ) :=
    (hlog_div.comp tendsto_natCast_log3).eventually (Iio_mem_nhds (by norm_num))
  have hsmall2 : ∀ᶠ N : ℕ in atTop, log3 (N : ℝ) / log2 (N : ℝ) < (0.05 : ℝ) :=
    (hlog_div.comp tendsto_natCast_log2).eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [computeSieveParams_W3_bounds, hsmall3, hsmall2,
    tendsto_natCast_log1.eventually (eventually_ge_atTop 20000),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 1000),
    tendsto_natCast_log3.eventually (eventually_ge_atTop (max 200 (200 * (|Real.log (100 * (Csm : ℝ) + 1)| + 1)))),
    eventually_ge_atTop 2] with N hW3 hs3 hs2 hl1 hl2 hl3 hN2
  set W3 := (computeSieveParams N).W3
  set N1 := approxLog N
  set N2 := approxLog N1
  set N3 := approxLog N2
  set T1 := N1 / 2000 + 1
  set U1 := oddPrimorialAbove T1
  set pDel := computePDel T1 U1
  set B2T := max T1 (N1 ^ (2 * cParam + 11) * pDel)
  set B3T := max B2T (2 ^ (30 * N2 * N3))
  set y3 := oddPrimorialStop B3T
  have hy3_ge19 : 19 ≤ y3 := by
    by_contra hlt
    have hle18 : y3 ≤ 18 := by omega
    have hW3_le : W3 ≤ PrimeMTM.oddPrimorial 18 :=
      Nat.le_of_dvd (PrimeMTM.oddPrimorial_pos 18) (PrimeMTM.oddPrimorial_dvd_oddPrimorial hle18)
    have h18 : PrimeMTM.oddPrimorial 18 ≤ 18 ^ 19 := oddPrimorial_le_pow (by decide)
    have hW3_R : (W3 : ℝ) ≤ (18 : ℝ) ^ 19 := by
      have : W3 ≤ 18 ^ 19 := le_trans hW3_le h18
      exact_mod_cast this
    have h18_lt_exp4 : (18 : ℝ) < Real.exp 4 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      norm_num at h; linarith
    have hpow_lt : (18 : ℝ) ^ 19 < Real.exp 76 := by
      have h1 : (18 : ℝ) ^ 19 < (Real.exp 4) ^ 19 :=
        pow_lt_pow_left₀ h18_lt_exp4 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at h1
      rw [show ((19 : ℕ) : ℝ) * 4 = 76 by norm_num] at h1
      exact h1
    have hexp_ge : Real.exp 76 ≤ Real.exp (20 * log2 (N : ℝ) * log3 (N : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hl3_200 : (200 : ℝ) ≤ log3 (N : ℝ) := le_trans (le_max_left _ _) hl3
      nlinarith
    linarith [hW3.1]
  have hlogW3_ge : 20 * log2 (N : ℝ) * log3 (N : ℝ) ≤ Real.log (W3 : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hW3.1
    rwa [Real.log_exp] at h
  -- Bound `y3 ≤ (100 * Csm + 1) * log2 N * log3 N` via `W3 ≤ exp(45 * log2 * log3)` and `B3T ≤ W3`!
  have hy3_le : (y3 : ℝ) ≤ (100 * (Csm : ℝ) + 1) * log2 (N : ℝ) * log3 (N : ℝ) := by
    have hB3_le_W3 : B3T ≤ W3 := le_oddPrimorialAbove B3T
    have hB3_ge1 : 1 ≤ B3T := le_trans (by omega : 1 ≤ T1) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hB3_len : ((natEnc B3T).length : ℝ) ≤ Real.log (B3T : ℝ) / Real.log 2 + 1 :=
      PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hB3_ge1
    have hlogB3 : Real.log (B3T : ℝ) ≤ 45 * log2 (N : ℝ) * log3 (N : ℝ) := by
      have h1 : (B3T : ℝ) ≤ Real.exp (45 * log2 (N : ℝ) * log3 (N : ℝ)) :=
        le_trans (by exact_mod_cast hB3_le_W3) hW3.2
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_exp] at h2
    have hlog2_lo : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnn : 0 ≤ Real.log (B3T : ℝ) := Real.log_nonneg (by exact_mod_cast hB3_ge1)
    have hdiv : Real.log (B3T : ℝ) / Real.log 2 ≤ 2 * Real.log (B3T : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hl3_200 : (200 : ℝ) ≤ log3 (N : ℝ) := le_trans (le_max_left _ _) hl3
    have hlen_le : ((natEnc B3T).length + 1 : ℝ) ≤ 100 * log2 (N : ℝ) * log3 (N : ℝ) := by nlinarith
    have hsm1 : (y3 : ℝ) ≤ (Csm : ℝ) * ((natEnc B3T).length + 1 : ℝ) := by exact_mod_cast hCsm B3T
    calc (y3 : ℝ) ≤ (Csm : ℝ) * (100 * log2 (N : ℝ) * log3 (N : ℝ)) :=
          le_trans hsm1 (mul_le_mul_of_nonneg_left hlen_le (Nat.cast_nonneg _))
      _ ≤ (100 * (Csm : ℝ) + 1) * log2 (N : ℝ) * log3 (N : ℝ) := by nlinarith
  have hl3_200 : (200 : ℝ) ≤ log3 (N : ℝ) := le_trans (le_max_left _ _) hl3
  have hlogy3_le : Real.log (y3 : ℝ) ≤ (1.01 : ℝ) * log3 (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hy3_le
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (by linarith)] at h1
    have hC_le : Real.log (100 * (Csm : ℝ) + 1) ≤ (0.005 : ℝ) * log3 (N : ℝ) := by
      have h2 := le_trans (le_max_right _ _) hl3
      have h3 : Real.log (100 * (Csm : ℝ) + 1) ≤ |Real.log (100 * (Csm : ℝ) + 1)| := le_abs_self _
      linarith
    have hL3_le : Real.log (log3 (N : ℝ)) ≤ (0.005 : ℝ) * log3 (N : ℝ) := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < log3 (N : ℝ))).mp hs3
      linarith
    have hlog2_eq : Real.log (log2 (N : ℝ)) = log3 (N : ℝ) := rfl
    rw [hlog2_eq] at h1
    linarith
  have hlogy3_pos : (0 : ℝ) < Real.log (y3 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y3))
  have hratio : (19.5 : ℝ) * log2 (N : ℝ) ≤ Real.log (W3 : ℝ) / Real.log (y3 : ℝ) := by
    rw [le_div_iff₀ hlogy3_pos]
    calc (19.5 : ℝ) * log2 (N : ℝ) * Real.log (y3 : ℝ)
        ≤ (19.5 : ℝ) * log2 (N : ℝ) * ((1.01 : ℝ) * log3 (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogy3_le (by positivity)
      _ ≤ 20 * log2 (N : ℝ) * log3 (N : ℝ) := by nlinarith
      _ ≤ Real.log (W3 : ℝ) := hlogW3_ge
  have hmain := rho_oddPrimorial_div_le hy3_ge19
  have h38_le : (3.8 : ℝ) * Real.log (y3 : ℝ) ≤ Real.exp (log2 (N : ℝ)) := by
    have h1 : (3.8 : ℝ) * Real.log (y3 : ℝ) ≤ 4 * log3 (N : ℝ) := by linarith
    have h2 : 4 * log3 (N : ℝ) ≤ log2 (N : ℝ) := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < log2 (N : ℝ))).mp hs2
      linarith
    have h3 := Real.add_one_le_exp (log2 (N : ℝ))
    linarith
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := by dsimp only [log1] at hl1; linarith
  have hzpow : (Real.log (N : ℝ)) ^ (-12 : ℤ) = Real.exp (-12 * log2 (N : ℝ)) := by
    rw [zpow_neg, zpow_ofNat, neg_mul, Real.exp_neg,
      show (12 : ℝ) * log2 (N : ℝ) = ((12 : ℕ) : ℝ) * Real.log (Real.log (N : ℝ)) by
        dsimp only [log2, log1]; norm_num,
      Real.exp_nat_mul, Real.exp_log hlogN_pos]
  rw [hzpow]
  calc ((PrimeMTM.rho W3 : ℝ) / (W3 : ℝ))
      ≤ (3.8 : ℝ) * Real.log (y3 : ℝ) *
          Real.exp (-Real.log 2 * (Real.log (W3 : ℝ) / Real.log (y3 : ℝ))) := hmain
    _ ≤ Real.exp (log2 (N : ℝ)) *
          Real.exp (-Real.log 2 * ((19.5 : ℝ) * log2 (N : ℝ))) := by
        apply mul_le_mul h38_le _ (Real.exp_nonneg _) (Real.exp_nonneg _)
        apply Real.exp_le_exp.mpr
        have : (0 : ℝ) < Real.log 2 := by linarith
        nlinarith
    _ = Real.exp ((1 - 19.5 * Real.log 2) * log2 (N : ℝ)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-12 * log2 (N : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)

theorem computeSieveParams_two_pow_omega_W2_le :
    ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ ((computeSieveParams N).W2.primeFactors.card) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) := by
  obtain ⟨Csm, hCsm1, hCsm⟩ := oddPrimorialStop_smooth
  have hlog_big : ∀ᶠ N : ℕ in atTop, (20000 : ℝ) ≤ log1 (N : ℝ) :=
    tendsto_natCast_log1.eventually (eventually_ge_atTop 20000)
  have hL3_big : ∀ᶠ N : ℕ in atTop, (5000 * (Csm : ℝ) + 100) ≤ log3 (N : ℝ) :=
    tendsto_natCast_log3.eventually (eventually_ge_atTop _)
  filter_upwards [hlog_big, hL3_big, computeSieveParams_W2_bounds,
    tendsto_natCast_log2.eventually (eventually_ge_atTop 1000),
    eventually_ge_atTop 2] with N hl1 hl3 hW2 hl2 hN2
  set N1 := approxLog N
  set T1 := N1 / 2000 + 1
  set U1 := oddPrimorialAbove T1
  set pDel := computePDel T1 U1
  set B2T := max T1 (N1 ^ (2 * cParam + 11) * pDel)
  set U2 := oddPrimorialAbove B2T
  set y2 := oddPrimorialStop B2T
  set W2 := (computeSieveParams N).W2
  have hW2_dvd_U2 : W2 ∣ U2 := Nat.div_dvd_of_dvd (dvd_trans (computePDel_dvd T1 U1)
    (oddPrimorialAbove_dvd_of_le (le_max_left _ _)))
  -- `W2.primeFactors.card ≤ (Nat.primesLE y2).card = Nat.primeCounting y2`
  have hpf_sub : W2.primeFactors ⊆ Nat.primesLE y2 := by
    intro p hp
    have ⟨hp_p, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp_U2 : p ∣ U2 := dvd_trans hp_dvd hW2_dvd_U2
    have hpy : p ≤ y2 := by
      by_contra hgt
      have hcop : Nat.Coprime p (PrimeMTM.oddPrimorial y2) := by
        rw [oddPrimorial_eq_prod_erase_two]
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq' := Nat.mem_primesLE.mp (Finset.mem_erase.mp hq).2
        exact (Nat.coprime_primes hp_p hq'.2).mpr (by omega)
      exact hp_p.ne_one (hcop.eq_one_of_dvd hp_U2)
    exact Nat.mem_primesLE.mpr ⟨hpy, hp_p⟩
  have hcard_le : W2.primeFactors.card ≤ Nat.primeCounting y2 := by
    have h1 : W2.primeFactors.card ≤ (Nat.primesLE y2).card := Finset.card_le_card hpf_sub
    have h2 : (Nat.primesLE y2).card = Nat.primeCounting y2 := by
      rw [← PrimeFinTM2.NumberTheory.primesUpTo_toFinset, List.toFinset_card_of_nodup (PrimeFinTM2.NumberTheory.primesUpTo_nodup y2),
        PrimeFinTM2.NumberTheory.primesUpTo_length_eq_primeCounting]
    omega
  -- Bound `y2 ≤ 500 * Csm * log2 N`
  have hB2_ge2 : 2 ≤ B2T := by
    have hN1_ge : 20000 ≤ N1 := by exact_mod_cast le_trans hl1 (approxLog_bounds (x := N) (by omega)).1
    have hpDel_pos : 1 ≤ pDel := computePDel_pos T1 U1
    have h1 : 2 ≤ N1 ^ (2 * cParam + 11) := le_trans (by omega) (Nat.le_self_pow (by decide) N1)
    exact le_trans (le_trans h1 (Nat.le_mul_of_pos_right _ hpDel_pos)) (le_max_right _ _)
  have hy2_le : (y2 : ℝ) ≤ 500 * (Csm : ℝ) * log2 (N : ℝ) := by
    have hB2_le_W2 : B2T ≤ W2 * pDel := by
      have hp2 : pDel ∣ U2 := dvd_trans (computePDel_dvd T1 U1) (oddPrimorialAbove_dvd_of_le (le_max_left _ _))
      have : W2 * pDel = U2 := Nat.div_mul_cancel hp2
      rw [this]; exact le_oddPrimorialAbove B2T
    have hW2p_le : (B2T : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * cParam + 15) := by
      have hU1_le : U1 ≤ T1 * (2 * T1 + 2) := by
        have hN1_ge : 20000 ≤ N1 := by exact_mod_cast le_trans hl1 (approxLog_bounds (x := N) (by omega)).1
        have hT1_ge2 : 2 ≤ T1 := by dsimp only [T1]; omega
        exact le_trans (oddPrimorialAbove_le_mul hT1_ge2)
          (Nat.mul_le_mul_left T1 (oddPrimorialStop_le_two_mul_add_two T1))
      have hpDel_le_R : (pDel : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := by
        have h1 : pDel ≤ U1 := Nat.le_of_dvd (PrimeMTM.oddPrimorial_pos _) (computePDel_dvd T1 U1)
        have h2 : (T1 : ℝ) ≤ Real.log (N : ℝ) := by
          have hhi := (approxLog_bounds (x := N) (by omega)).2
          have hmul : 2000 * (N1 / 2000) ≤ N1 := Nat.mul_div_le _ _
          have hcast : (2000 : ℝ) * ((N1 / 2000 : ℕ) : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hmul
          have hTeq : (T1 : ℝ) = ((N1 / 2000 : ℕ) : ℝ) + 1 := by dsimp only [T1]; push_cast; ring
          dsimp only [log1] at hl1; linarith
        have hU1_R : (U1 : ℝ) ≤ (T1 : ℝ) * (2 * (T1 : ℝ) + 2) := by exact_mod_cast hU1_le
        have hp_R : (pDel : ℝ) ≤ (U1 : ℝ) := by exact_mod_cast h1
        dsimp only [log1] at hl1
        nlinarith [sq_nonneg (Real.log (N : ℝ))]
      calc (B2T : ℝ) ≤ (W2 : ℝ) * (pDel : ℝ) := by exact_mod_cast hB2_le_W2
        _ ≤ (Real.log (N : ℝ)) ^ (2 * cParam + 12) * (Real.log (N : ℝ)) ^ 3 :=
            mul_le_mul hW2.2 hpDel_le_R (Nat.cast_nonneg _) (by dsimp only [log1] at hl1; positivity)
        _ = (Real.log (N : ℝ)) ^ (2 * cParam + 15) := by rw [← pow_add]
    have hlogB2 : Real.log (B2T : ℝ) ≤ 100 * log2 (N : ℝ) := by
      have h := Real.log_le_log (by positivity) hW2p_le
      rw [Real.log_pow] at h
      dsimp only [cParam, log2, log1] at h hl2 ⊢
      push_cast at h
      linarith
    have hlen : ((natEnc B2T).length : ℝ) ≤ Real.log (B2T : ℝ) / Real.log 2 + 1 :=
      PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega)
    have hlog2_lo : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log (B2T : ℝ) / Real.log 2 ≤ 2 * Real.log (B2T : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have hnn : 0 ≤ Real.log (B2T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B2T))
      nlinarith
    have hlen_le : ((natEnc B2T).length + 1 : ℝ) ≤ 500 * log2 (N : ℝ) := by linarith
    have hsm1 : (y2 : ℝ) ≤ (Csm : ℝ) * ((natEnc B2T).length + 1 : ℝ) := by exact_mod_cast hCsm B2T
    calc (y2 : ℝ) ≤ (Csm : ℝ) * (500 * log2 (N : ℝ)) :=
          le_trans hsm1 (mul_le_mul_of_nonneg_left hlen_le (Nat.cast_nonneg _))
      _ = 500 * (Csm : ℝ) * log2 (N : ℝ) := by ring
  -- Now bound `π(y2) ≤ 5 * y2 / log y2`, OR if `y2 < log2 N` then `π(y2) ≤ y2 ≤ log2 N` directly!
  have hcard_R : (W2.primeFactors.card : ℝ) ≤ log2 (N : ℝ) := by
    by_cases hy2_small : (y2 : ℝ) ≤ log2 (N : ℝ)
    · have h1 : Nat.primeCounting y2 ≤ y2 := by
        have hsub : Nat.primesLE y2 ⊆ Finset.Icc 1 y2 := fun p hp =>
          Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc
        have h2 : (Nat.primesLE y2).card = Nat.primeCounting y2 := by
          rw [← PrimeFinTM2.NumberTheory.primesUpTo_toFinset,
            List.toFinset_card_of_nodup (PrimeFinTM2.NumberTheory.primesUpTo_nodup y2),
            PrimeFinTM2.NumberTheory.primesUpTo_length_eq_primeCounting]
        omega
      have : (W2.primeFactors.card : ℝ) ≤ (y2 : ℝ) := by exact_mod_cast le_trans hcard_le h1
      linarith
    · push Not at hy2_small
      have hy2_ge2 : 2 ≤ y2 := two_le_oddPrimorialStop B2T
      have hpi := PrimeMTM.chebyshev_pi_upper hy2_ge2
      have hlogy2 : log3 (N : ℝ) ≤ Real.log (y2 : ℝ) := by
        change Real.log (log2 (N : ℝ)) ≤ Real.log (y2 : ℝ)
        exact Real.log_le_log (by linarith only [hl2]) hy2_small.le
      have hCsm_nn : (0 : ℝ) ≤ (Csm : ℝ) := Nat.cast_nonneg Csm
      have hl3_pos : (0 : ℝ) < log3 (N : ℝ) := by linarith only [hl3, hCsm_nn]
      have hlogy2_pos : (0 : ℝ) < Real.log (y2 : ℝ) := by linarith only [hl3_pos, hlogy2]
      have hcard_le_pi : (W2.primeFactors.card : ℝ) ≤ (Nat.primeCounting y2 : ℝ) := by
        exact_mod_cast hcard_le
      calc (W2.primeFactors.card : ℝ)
          ≤ 5 * (y2 : ℝ) / Real.log (y2 : ℝ) := le_trans hcard_le_pi hpi
        _ ≤ 5 * (500 * (Csm : ℝ) * log2 (N : ℝ)) / log3 (N : ℝ) :=
            div_le_div₀ (by positivity) (by nlinarith) (by linarith) hlogy2
        _ = (2500 * (Csm : ℝ) / log3 (N : ℝ)) * log2 (N : ℝ) := by ring
        _ ≤ 1 * log2 (N : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            rw [div_le_one (by linarith)]
            linarith
        _ = log2 (N : ℝ) := one_mul _
  -- Finally `2^card = exp(log 2 * card) ≤ exp(log2 N) = log N = (log N)^(1:ℝ)`!
  rw [Real.rpow_one]
  have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := by dsimp only [log1] at hl1; linarith
  have h2pow : (2 : ℝ) ^ W2.primeFactors.card = Real.exp ((W2.primeFactors.card : ℝ) * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  rw [h2pow, ← Real.exp_log hlogN_pos]
  apply Real.exp_le_exp.mpr
  have hlog2_hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  dsimp only [log2, log1] at hcard_R ⊢
  nlinarith

theorem computeSieveParams_n_bounds :
    ∀ᶠ N : ℕ in atTop,
      N < (computeSieveParams N).n ∧ (computeSieveParams N).n ≤ 2 * N := by
  -- Show `1 + 2 * R1 * B2 * W3 ≤ N` eventually because `log (2 * R1 * B2 * W3) = o(log N)`!
  have hdiv : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hsmall : ∀ᶠ N : ℕ in atTop, (log2 (N : ℝ)) ^ 2 / log1 (N : ℝ) < (1 / 100 : ℝ) :=
    (hdiv.comp tendsto_natCast_log1).eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [computeSieveParams_W3_bounds, hsmall,
    tendsto_natCast_log1.eventually (eventually_ge_atTop 20000),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 100),
    tendsto_natCast_log3.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 2] with N hW3 hsm hl1 hl2 hl3 hN2
  refine ⟨computeSieveParams_lt_n N, ?_⟩
  set p := computeSieveParams N
  set step1 := 2 * p.R1 * p.B2 * p.W3
  have hW3_pos : 1 ≤ p.W3 := Nat.pos_of_ne_zero (computeSieveParams_W3_squarefree N).ne_zero
  have hR1_pos : 1 ≤ p.R1 := by dsimp only [p, computeSieveParams]; exact le_max_left _ _
  have hB2_pos : 1 ≤ p.B2 := by dsimp only [p, computeSieveParams]; exact le_max_left _ _
  have hstep_pos : 1 ≤ step1 := by
    have h1 : 1 ≤ p.R1 * p.B2 := Nat.mul_pos hR1_pos hB2_pos
    have h2 : 1 ≤ p.R1 * p.B2 * p.W3 := Nat.mul_pos h1 hW3_pos
    have h3 : step1 = 2 * (p.R1 * p.B2 * p.W3) := by dsimp only [step1]; ring
    omega
  have hn_eq : p.n = step1 * ((N + 1 + (step1 - 1)) / step1) := by
    dsimp only [p, step1, computeSieveParams]; ring
  have hn_le : p.n ≤ N + step1 := by
    rw [hn_eq]
    have hmul := Nat.mul_div_le (N + 1 + (step1 - 1)) step1
    omega
  -- Prove `step1 ≤ N`!
  have hstep_le_N : (step1 : ℝ) ≤ (N : ℝ) := by
    have hN1_le : (p.N1hat : ℝ) ≤ 2 * log1 (N : ℝ) := by
      have h := (approxLog_bounds (x := N) (by omega)).2
      dsimp only [p, computeSieveParams, log1] at hl1 ⊢; linarith
    have hR1_le : (p.R1 : ℝ) ≤ 2 * log1 (N : ℝ) := by
      dsimp only [p, computeSieveParams]
      have h2 := (approxLog_bounds (x := approxLog N) (by unfold approxLog; omega)).2
      have hlogN1 : Real.log (approxLog N : ℝ) ≤ log1 (N : ℝ) := by
        have hlt : (approxLog N : ℝ) ≤ 2 * log1 (N : ℝ) := hN1_le
        have hl := Real.log_le_log (by unfold approxLog; positivity) hlt
        rw [Real.log_mul (by norm_num) (by linarith)] at hl
        have hlog2_le : log2 (N : ℝ) ≤ log1 (N : ℝ) - 1 := by
          have := Real.add_one_le_exp (log2 (N : ℝ))
          have hexp : Real.exp (log2 (N : ℝ)) = log1 (N : ℝ) := by
            change Real.exp (Real.log (log1 (N : ℝ))) = log1 (N : ℝ)
            exact Real.exp_log (by linarith)
          rw [hexp] at this
          linarith
        have hlog1_eq : Real.log (log1 (N : ℝ)) = log2 (N : ℝ) := rfl
        rw [hlog1_eq] at hl
        linarith [Real.log_two_lt_d9]
      have hmax : ((max 1 (approxLog (approxLog N)) : ℕ) : ℝ) =
          max 1 (approxLog (approxLog N) : ℝ) := by push_cast; rfl
      rw [hmax]
      exact max_le (by linarith) (by linarith)
    have hB2_le : (p.B2 : ℝ) ≤ 2 * log1 (N : ℝ) := by
      dsimp only [p, computeSieveParams]
      have hmax : ((max 1 (approxLog N / (12 * ((3 * cParam + 22) * max 1 (approxLog (approxLog N))))) : ℕ) : ℝ) =
          max 1 ((approxLog N / (12 * ((3 * cParam + 22) * max 1 (approxLog (approxLog N)))) : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hmax]
      apply max_le (by linarith)
      have hdiv_le : approxLog N / (12 * ((3 * cParam + 22) * max 1 (approxLog (approxLog N)))) ≤ approxLog N :=
        Nat.div_le_self _ _
      exact le_trans (by exact_mod_cast hdiv_le) hN1_le
    have hpref : (2 * (p.R1 : ℝ) * (p.B2 : ℝ)) ≤ Real.exp (3 * log2 (N : ℝ)) := by
      have h1 : 2 * (p.R1 : ℝ) * (p.B2 : ℝ) ≤ 8 * (log1 (N : ℝ)) ^ 2 := by nlinarith
      have h8 : (8 : ℝ) ≤ log1 (N : ℝ) := by linarith
      have h2 : 8 * (log1 (N : ℝ)) ^ 2 ≤ (log1 (N : ℝ)) ^ 3 := by nlinarith
      have h3 : (log1 (N : ℝ)) ^ 3 = Real.exp (3 * log2 (N : ℝ)) := by
        have hrew : (3 : ℝ) * log2 (N : ℝ) = ((3 : ℕ) : ℝ) * Real.log (log1 (N : ℝ)) := by
          change (3 : ℝ) * Real.log (log1 (N : ℝ)) = _; norm_num
        rw [hrew, Real.exp_nat_mul, Real.exp_log (by linarith)]
      linarith
    have hstep_R : (step1 : ℝ) = (2 * (p.R1 : ℝ) * (p.B2 : ℝ)) * (p.W3 : ℝ) := by
      dsimp only [step1]; push_cast; ring
    have hl3_le_l2 : log3 (N : ℝ) ≤ log2 (N : ℝ) := by
      have h := Real.add_one_le_exp (log3 (N : ℝ))
      have hexp : Real.exp (log3 (N : ℝ)) = log2 (N : ℝ) := by
        change Real.exp (Real.log (log2 (N : ℝ))) = log2 (N : ℝ)
        exact Real.exp_log (by linarith)
      rw [hexp] at h
      linarith
    have hpow_bd : 3 * log2 (N : ℝ) + 45 * log2 (N : ℝ) * log3 (N : ℝ) ≤ log1 (N : ℝ) := by
      have h1 : (log2 (N : ℝ)) ^ 2 < (1 / 100 : ℝ) * log1 (N : ℝ) :=
        (div_lt_iff₀ (by linarith : (0 : ℝ) < log1 (N : ℝ))).mp hsm
      nlinarith
    calc (step1 : ℝ)
        ≤ Real.exp (3 * log2 (N : ℝ)) * Real.exp (45 * log2 (N : ℝ) * log3 (N : ℝ)) := by
          rw [hstep_R]; exact mul_le_mul hpref hW3.2 (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (3 * log2 (N : ℝ) + 45 * log2 (N : ℝ) * log3 (N : ℝ)) := by rw [← Real.exp_add]
      _ ≤ Real.exp (log1 (N : ℝ)) := Real.exp_le_exp.mpr hpow_bd
      _ = (N : ℝ) := by dsimp only [log1]; exact Real.exp_log (by positivity)
  have hstep_le_N_nat : step1 ≤ N := by exact_mod_cast hstep_le_N
  omega

/-! ## Section 4: Flat 3-Tuple Complexity Calculus (`ValidTSO`, `HasTSO`) -/

/-- Admissible `(T, S, O)` complexity profile for encoding `ea`:
`(ea x).length + 1 ≤ O x`, `O x ≤ S x`, and `O x ≤ T x`.
Separating output size `O` from space `S` prevents `maxPushCount M.tm` from
ever polluting time bounds `T` during `TM2Spec` compositions! -/
private def ValidTSO {α : Type} (ea : α → List Bool) (T S O : α → ℕ) : Prop :=
  ∀ x, (ea x).length + 1 ≤ O x ∧ O x ≤ S x ∧ O x ≤ T x

/-- Uniform time `O(T)`, space `O(S)`, and output-length `O(O)` predicate for `TM2Spec`. -/
private def HasTSO {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (T S O : α → ℕ) (M : TM2Spec ea eb f) : Prop :=
  ∃ C : ℕ, ∀ x, M.timeOf x ≤ C * T x ∧ M.spaceOf x ≤ C * S x ∧ (eb (f x)).length ≤ C * O x

private abbrev IsLinO {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : TM2Spec ea eb f) : Prop :=
  HasTSO (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) M

private lemma hasTSO_mono {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T S O T' S' O' : α → ℕ} {M : TM2Spec ea eb f} (K : ℕ)
    (hT : ∀ x, T x ≤ K * T' x) (hS : ∀ x, S x ≤ K * S' x) (hO : ∀ x, O x ≤ K * O' x)
    (hM : HasTSO T S O M) : HasTSO T' S' O' M := by
  rcases hM with ⟨C, hC⟩
  refine ⟨C * K, fun x => ?_⟩
  rcases hC x with ⟨ht, hs, ho⟩
  exact ⟨le_trans ht (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hT x)),
    le_trans hs (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hS x)),
    le_trans ho (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hO x))⟩

private lemma hasTSO_of_isLin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T S O : α → ℕ} {M : TM2Spec ea eb f} (hV : ValidTSO ea T S O) (hM : IsLinO M) :
    HasTSO T S O M :=
  hasTSO_mono 1
    (fun x => by have := hV x; omega)
    (fun x => by have := hV x; omega)
    (fun x => by have := hV x; omega) hM

private lemma hasTSO_weaken {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f g : α → β} {T S O : α → ℕ} {M : TM2Spec ea eb f} (hfg : ∀ x, f x = g x)
    (hM : HasTSO T S O M) :
    HasTSO T S O (M.weaken hfg M.timeOf M.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)) := by
  rcases hM with ⟨C, hC⟩
  exact ⟨C, fun x => ⟨(hC x).1, (hC x).2.1, by rw [← hfg x]; exact (hC x).2.2⟩⟩

private lemma hasTSO_pair {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {T S O : α → ℕ}
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea ec g}
    (hV : ValidTSO ea T S O) (h₁ : HasTSO T S O M₁) (h₂ : HasTSO T S O M₂) :
    HasTSO T S O (TM2Spec.pair M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩; rcases h₂ with ⟨C₂, hC₂⟩
  refine ⟨6 * C₁ + 6 * C₂ + 28, fun x => ?_⟩
  rcases hV x with ⟨hEa, hOS, hOT⟩
  rcases hC₁ x with ⟨ht1, hs1, ho1⟩; rcases hC₂ x with ⟨ht2, hs2, ho2⟩
  have ho1T : (eb (f x)).length ≤ C₁ * T x := le_trans ho1 (Nat.mul_le_mul_left C₁ hOT)
  have ho2T : (ec (g x)).length ≤ C₂ * T x := le_trans ho2 (Nat.mul_le_mul_left C₂ hOT)
  have ho1S : (eb (f x)).length ≤ C₁ * S x := le_trans ho1 (Nat.mul_le_mul_left C₁ hOS)
  have ho2S : (ec (g x)).length ≤ C₂ * S x := le_trans ho2 (Nat.mul_le_mul_left C₂ hOS)
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_pair_timeOf]
    have hexp : (6 * C₁ + 6 * C₂ + 28) * T x = 6 * (C₁ * T x) + 6 * (C₂ * T x) + 28 * T x := by ring
    rw [hexp]; clear * - ht1 ht2 ho1T ho2T hEa hOT; omega
  · have hsp := tm2Spec_pair_spaceOf_le M₁ M₂ x
    have hexp : (6 * C₁ + 6 * C₂ + 28) * S x = 6 * (C₁ * S x) + 6 * (C₂ * S x) + 28 * S x := by ring
    rw [hexp]; clear * - hsp hs1 hs2 ho1S ho2S hEa hOS; omega
  · dsimp only; rw [pairBitEnc_length]; dsimp only
    have hexp : (6 * C₁ + 6 * C₂ + 28) * O x = 6 * (C₁ * O x) + 6 * (C₂ * O x) + 28 * O x := by ring
    rw [hexp]; clear * - ho1 ho2 hEa; omega

private lemma hasTSO_cond {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β} {T S O : α → ℕ}
    {M_test : TM2Spec ea boolBitEnc p} {M_t : TM2Spec ea eb f} {M_f : TM2Spec ea eb g}
    (hV : ValidTSO ea T S O)
    (hTest : HasTSO T S O M_test) (ht : HasTSO T S O M_t) (hf : HasTSO T S O M_f) :
    HasTSO T S O (TM2Spec.cond M_test M_t M_f) := by
  rcases hTest with ⟨C₀, hC₀⟩; rcases ht with ⟨C₁, hC₁⟩; rcases hf with ⟨C₂, hC₂⟩
  refine ⟨2 * C₀ + 6 * (C₁ + C₂) + 28, fun x => ?_⟩
  rcases hV x with ⟨hEa, hOS, hOT⟩
  rcases hC₀ x with ⟨ht0, hs0, _⟩; rcases hC₁ x with ⟨ht1, hs1, ho1⟩; rcases hC₂ x with ⟨ht2, hs2, ho2⟩
  have hbrT : (if p x then M_t.timeOf x else M_f.timeOf x) ≤ (C₁ + C₂) * T x := by
    have : (C₁ + C₂) * T x = C₁ * T x + C₂ * T x := by ring
    split_ifs <;> omega
  have hbrS : (if p x then M_t.spaceOf x else M_f.spaceOf x) ≤ (C₁ + C₂) * S x := by
    have : (C₁ + C₂) * S x = C₁ * S x + C₂ * S x := by ring
    split_ifs <;> omega
  have hbrO : (eb (if p x then f x else g x)).length ≤ (C₁ + C₂) * O x := by
    have : (C₁ + C₂) * O x = C₁ * O x + C₂ * O x := by ring
    split_ifs <;> omega
  have hbrOT : (eb (if p x then f x else g x)).length ≤ (C₁ + C₂) * T x :=
    le_trans hbrO (Nat.mul_le_mul_left _ hOT)
  have hbrOS : (eb (if p x then f x else g x)).length ≤ (C₁ + C₂) * S x :=
    le_trans hbrO (Nat.mul_le_mul_left _ hOS)
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_cond_timeOf]
    have hexp : (2 * C₀ + 6 * (C₁ + C₂) + 28) * T x =
        2 * (C₀ * T x) + 6 * ((C₁ + C₂) * T x) + 28 * T x := by ring
    rw [hexp]; clear * - ht0 hbrT hbrOT hEa hOT; omega
  · have hsp := tm2Spec_cond_spaceOf_le M_test M_t M_f x
    have hexp : (2 * C₀ + 6 * (C₁ + C₂) + 28) * S x =
        2 * (C₀ * S x) + 6 * ((C₁ + C₂) * S x) + 28 * S x := by ring
    rw [hexp]; clear * - hsp hs0 hbrS hbrOS hEa hOS; omega
  · dsimp only
    have hexp : (2 * C₀ + 6 * (C₁ + C₂) + 28) * O x =
        2 * (C₀ * O x) + 6 * ((C₁ + C₂) * O x) + 28 * O x := by ring
    rw [hexp]; clear * - hbrO; omega

private lemma hasTSO_comp_gen {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {T S O : α → ℕ} {T₂ S₂ O₂ : β → ℕ}
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (hV : ValidTSO ea T S O) (K : ℕ)
    (hT : ∀ x, T₂ (f x) ≤ K * T x) (hS : ∀ x, S₂ (f x) ≤ K * S x) (hO : ∀ x, O₂ (f x) ≤ K * O x)
    (h₁ : HasTSO T S O M₁) (h₂ : HasTSO T₂ S₂ O₂ M₂) :
    HasTSO T S O (TM2Spec.comp M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩; rcases h₂ with ⟨C₂, hC₂⟩
  refine ⟨6 * C₁ + 6 * (C₂ * K) + 24, fun x => ?_⟩
  rcases hV x with ⟨hEa, hOS, hOT⟩
  rcases hC₁ x with ⟨ht1, hs1, ho1⟩; rcases hC₂ (f x) with ⟨ht2, hs2, ho2⟩
  have ht2' : M₂.timeOf (f x) ≤ (C₂ * K) * T x :=
    le_trans ht2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ (hT x))
  have hs2' : M₂.spaceOf (f x) ≤ (C₂ * K) * S x :=
    le_trans hs2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ (hS x))
  have ho2' : (ec (g (f x))).length ≤ (C₂ * K) * O x :=
    le_trans ho2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ (hO x))
  have ho1T : (eb (f x)).length ≤ C₁ * T x := le_trans ho1 (Nat.mul_le_mul_left C₁ hOT)
  have ho2T : (ec (g (f x))).length ≤ (C₂ * K) * T x := le_trans ho2' (Nat.mul_le_mul_left _ hOT)
  have ho1S : (eb (f x)).length ≤ C₁ * S x := le_trans ho1 (Nat.mul_le_mul_left C₁ hOS)
  have ho2S : (ec (g (f x))).length ≤ (C₂ * K) * S x := le_trans ho2' (Nat.mul_le_mul_left _ hOS)
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_comp_timeOf]
    have hexp : (6 * C₁ + 6 * (C₂ * K) + 24) * T x =
        6 * (C₁ * T x) + 6 * ((C₂ * K) * T x) + 24 * T x := by ring
    rw [hexp]; clear * - ht1 ht2' ho1T ho2T hEa hOT; omega
  · have hsp := tm2Spec_comp_spaceOf_le M₁ M₂ x
    have hexp : (6 * C₁ + 6 * (C₂ * K) + 24) * S x =
        6 * (C₁ * S x) + 6 * ((C₂ * K) * S x) + 24 * S x := by ring
    rw [hexp]; clear * - hsp hs1 hs2' ho1S ho2S hEa hOS; omega
  · dsimp only
    have hexp : (6 * C₁ + 6 * (C₂ * K) + 24) * O x =
        6 * (C₁ * O x) + 6 * ((C₂ * K) * O x) + 24 * O x := by ring
    rw [hexp]; clear * - ho2'; omega

private lemma hasTSO_comp_lin {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {T S O : α → ℕ}
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (hV : ValidTSO ea T S O) (h₁ : HasTSO T S O M₁) (h₂ : IsLinO M₂) :
    HasTSO T S O (TM2Spec.comp M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  refine hasTSO_comp_gen hV (C₁ + 1) ?_ ?_ ?_ ⟨C₁, hC₁⟩ h₂
  · intro x; have h1 := (hC₁ x).2.2; have h2 := hV x
    have : (C₁ + 1) * T x = C₁ * T x + T x := by ring
    have : C₁ * O x ≤ C₁ * T x := Nat.mul_le_mul_left C₁ h2.2.2
    omega
  · intro x; have h1 := (hC₁ x).2.2; have h2 := hV x
    have : (C₁ + 1) * S x = C₁ * S x + S x := by ring
    have : C₁ * O x ≤ C₁ * S x := Nat.mul_le_mul_left C₁ h2.2.1
    omega
  · intro x; have h1 := (hC₁ x).2.2; have h2 := hV x
    have : (C₁ + 1) * O x = C₁ * O x + O x := by ring
    omega

private lemma hasTSO_comp_quad {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {T S O : α → ℕ}
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (hV : ValidTSO ea T S O) (hsq : ∀ x, (O x) ^ 2 ≤ T x)
    (h₁ : HasTSO T S O M₁)
    (h₂ : HasTSO (fun y => ((eb y).length + 1) ^ 2) (fun y => (eb y).length + 1)
      (fun y => (eb y).length + 1) M₂) :
    HasTSO T S O (TM2Spec.comp M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  refine hasTSO_comp_gen hV ((C₁ + 1) ^ 2) ?_ ?_ ?_ ⟨C₁, hC₁⟩ h₂
  · intro x
    have h1 := (hC₁ x).2.2; have h2 := hV x
    have h3 : (eb (f x)).length + 1 ≤ (C₁ + 1) * O x := by
      have : (C₁ + 1) * O x = C₁ * O x + O x := by ring
      omega
    calc ((eb (f x)).length + 1) ^ 2 ≤ ((C₁ + 1) * O x) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (C₁ + 1) ^ 2 * (O x) ^ 2 := by ring
      _ ≤ (C₁ + 1) ^ 2 * T x := Nat.mul_le_mul_left _ (hsq x)
  · intro x
    have h1 := (hC₁ x).2.2; have h2 := hV x
    have h3 : (eb (f x)).length + 1 ≤ (C₁ + 1) * O x := by
      have : (C₁ + 1) * O x = C₁ * O x + O x := by ring
      omega
    have h4 : C₁ + 1 ≤ (C₁ + 1) ^ 2 := by nlinarith
    calc (eb (f x)).length + 1 ≤ (C₁ + 1) * O x := h3
      _ ≤ (C₁ + 1) ^ 2 * S x := Nat.mul_le_mul h4 h2.2.1
  · intro x
    have h1 := (hC₁ x).2.2; have h2 := hV x
    have h3 : (eb (f x)).length + 1 ≤ (C₁ + 1) * O x := by
      have : (C₁ + 1) * O x = C₁ * O x + O x := by ring
      omega
    have h4 : C₁ + 1 ≤ (C₁ + 1) ^ 2 := by nlinarith
    exact le_trans h3 (Nat.mul_le_mul_right _ h4)

-- Standard linear/quadratic/mul `HasTSO` wrappers for `BinaryArithmetic.lean` primitives:

private lemma isLinO_id {α : Type} (ea : α → List Bool) : IsLinO (TM2Spec.id ea) :=
  ⟨8, fun x => by simp [tm2Spec_id_timeOf, tm2Spec_id_spaceOf]; omega⟩

private lemma isLinO_const {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (b : β) :
    IsLinO (TM2Spec.const ea eb b) :=
  ⟨2 * (eb b).length + 10, fun x => by
    rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]
    have h1 : 1 ≤ (ea x).length + 1 := by omega
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith⟩

private lemma nat2Enc_length (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + (natEnc p.2).length + 2 := by
  have h := pairBitEnc_length natEnc natEnc p
  dsimp only [nat2Enc]
  omega

private lemma isLinO_fst {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLinO (TM2Spec.fst ea eb) :=
  ⟨12, fun p => by
    dsimp only
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, pairBitEnc_length]
    omega⟩

private lemma isLinO_snd {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLinO (TM2Spec.snd ea eb) :=
  ⟨12, fun p => by
    dsimp only
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, pairBitEnc_length]
    omega⟩

private lemma isLinO_natAdd : IsLinO tmNatAdd :=
  ⟨40, fun p => by
    dsimp only
    have ht := tmNatAdd_timeOf_le p; have hs := tmNatAdd_spaceOf_le p
    have ho := natEnc_length_add_le p.1 p.2
    rw [pairBitEnc_length]; omega⟩

private lemma isLinO_natSub : IsLinO tmNatSub :=
  ⟨40, fun p => by
    dsimp only
    have ht := tmNatSub_timeOf_le p; have hs := tmNatSub_spaceOf_le p
    have ho := natEnc_length_sub_le p.1 p.2
    rw [pairBitEnc_length]; omega⟩

private lemma isLinO_natEq : IsLinO tmNatEq :=
  ⟨40, fun p => by
    dsimp only
    have ht := tmNatEq_timeOf_le p; have hs := tmNatEq_spaceOf_le p
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; omega⟩

private lemma isLinO_natLe : IsLinO tmNatLe :=
  ⟨60, fun p => by
    dsimp only
    have ht := tmNatLe_timeOf_le p; have hs := tmNatLe_spaceOf_le p
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; omega⟩

private lemma isLinO_natLt : IsLinO tmNatLt :=
  ⟨60, fun p => by
    dsimp only
    have ht := tmNatLt_timeOf_le p; have hs := tmNatLt_spaceOf_le p
    rw [pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; omega⟩

private lemma isLinO_natShiftL1 : IsLinO tmNatShiftL1 :=
  ⟨20, fun n => by
    dsimp only
    have ht := tmNatShiftL1_timeOf_le n; have hs := tmNatShiftL1_spaceOf_le n
    have ho : (natEnc (2 * n)).length ≤ (natEnc n).length + 1 := by
      have := natEnc_length_add_le n n
      rw [max_self, ← two_mul] at this
      exact this
    omega⟩

private lemma isLinO_natShiftR1 : IsLinO tmNatShiftR1 :=
  ⟨20, fun n => by
    dsimp only
    have ht := tmNatShiftR1_timeOf_le n; have hs := tmNatShiftR1_spaceOf_le n
    have ho := natEnc_length_div_le n 2
    omega⟩

private lemma isLinO_natBitLen : IsLinO tmNatBitLen :=
  ⟨100, fun n => by
    dsimp only
    have ht := tmNatBitLen_timeOf_le n; have hs := tmNatBitLen_spaceOf_le n
    have ho := natEnc_length_le_self (natEnc n).length
    omega⟩

private lemma isLinO_natLog2 : IsLinO tmNatLog2 :=
  ⟨400, fun n => by
    dsimp only
    have ht := tmNatLog2_timeOf_le n; have hs := tmNatLog2_spaceOf_le n
    have ho : (natEnc (Nat.log 2 n)).length ≤ (natEnc n).length :=
      natEnc_length_mono (Nat.log_le_self 2 n)
    omega⟩

private lemma isLinO_boolNot : IsLinO tmBoolNot :=
  ⟨10, fun b => by
    dsimp only
    have ht := tmBoolNot_timeOf_le b; have hs := tmBoolNot_spaceOf_le b
    simp only [boolBitEnc, List.length_singleton]; omega⟩

private lemma hasTSO_natDiv :
    HasTSO (fun p => ((nat2Enc p).length + 1) ^ 2) (fun p => (nat2Enc p).length + 1)
      (fun p => (nat2Enc p).length + 1) tmNatDiv :=
  ⟨600000000, fun p => by
    dsimp only
    have ht := tmNatDiv_timeOf_le p; have hs := tmNatDiv_spaceOf_le p
    have ho := natEnc_length_div_le p.1 p.2
    rw [nat2Enc_length]
    have h1 : (natEnc p.1).length + (natEnc p.2).length + 1 ≤
        2 * (natEnc p.1).length + (natEnc p.2).length + 3 := by omega
    have h2 : ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 ≤
        (2 * (natEnc p.1).length + (natEnc p.2).length + 3) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : 1 ≤ (2 * (natEnc p.1).length + (natEnc p.2).length + 3) ^ 2 := by nlinarith
    refine ⟨by nlinarith, by omega, by omega⟩⟩

private lemma hasTSO_natMod :
    HasTSO (fun p => ((nat2Enc p).length + 1) ^ 2) (fun p => (nat2Enc p).length + 1)
      (fun p => (nat2Enc p).length + 1) tmNatMod :=
  ⟨600000000, fun p => by
    dsimp only
    have ht := tmNatMod_timeOf_le p; have hs := tmNatMod_spaceOf_le p
    have ho := natEnc_length_mod_le p.1 p.2
    rw [nat2Enc_length]
    have h1 : (natEnc p.1).length + (natEnc p.2).length + 1 ≤
        2 * (natEnc p.1).length + (natEnc p.2).length + 3 := by omega
    have h2 : ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 ≤
        (2 * (natEnc p.1).length + (natEnc p.2).length + 3) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : 1 ≤ (2 * (natEnc p.1).length + (natEnc p.2).length + 3) ^ 2 := by nlinarith
    refine ⟨by nlinarith, by omega, by omega⟩⟩

private lemma hasTSO_natMul
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSO
      (fun p => mulTimeBound M ((natEnc p.1).length + (natEnc p.2).length) + (nat2Enc p).length + 1)
      (fun p => mulTimeBound M ((natEnc p.1).length + (natEnc p.2).length) * maxPushCount M.tm +
        (nat2Enc p).length + 1)
      (fun p => (nat2Enc p).length + 1)
      (tmNatMul M) :=
  ⟨100, fun p => by
    dsimp only
    have ht := tmNatMul_timeOf_le M p
    have hs := tmNatMul_spaceOf_le M p
    have hm := le_mulTimeBound M (le_refl ((natEnc p.1).length + (natEnc p.2).length))
    have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hm
    have ho := natEnc_length_mul_le p.1 p.2
    rw [nat2Enc_length]
    refine ⟨by omega, by omega, by omega⟩⟩

private lemma natMax_eq (p : ℕ × ℕ) : (if decide (p.1 ≤ p.2) = true then p.2 else p.1) = max p.1 p.2 := by
  by_cases h : p.1 ≤ p.2
  · simp [h]
  · simp [h, max_eq_left (by omega : p.2 ≤ p.1)]

/-- Convenient max combinator `TM2Spec nat2Enc natEnc (fun p => max p.1 p.2)`. -/
private noncomputable def tmNatMax : TM2Spec nat2Enc natEnc (fun p => max p.1 p.2) :=
  let raw := TM2Spec.cond tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)
  raw.weaken natMax_eq raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLinO_natMax : IsLinO tmNatMax := by
  have hV : ValidTSO nat2Enc (fun x => (nat2Enc x).length + 1)
      (fun x => (nat2Enc x).length + 1) (fun x => (nat2Enc x).length + 1) :=
    fun _ => ⟨le_rfl, le_rfl, le_rfl⟩
  exact hasTSO_weaken natMax_eq (hasTSO_cond hV isLinO_natLe (isLinO_snd _ _) (isLinO_fst _ _))

/-! ## Section 5: Helper `TM2Spec` Subroutines for `computeSieveParams` -/

/-- `TM2Spec` computing `approxLog x = (694 * (Nat.log 2 x + 1)) / 1000 + 1` in `O((|x|+1)^2)` time,
`O(|x|+1)` space, and `O(|x|+1)` output length. -/
private noncomputable def tmApproxLog
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec natEnc natEnc approxLog :=
  let mLog1 := TM2Spec.comp (TM2Spec.pair tmNatLog2 (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  let mMul := TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc 694) mLog1) (tmNatMul M)
  let mDiv := TM2Spec.comp (TM2Spec.pair mMul (TM2Spec.const natEnc natEnc 1000)) tmNatDiv
  let raw := TM2Spec.comp (TM2Spec.pair mDiv (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  raw.weaken (fun _ => rfl) raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTSO_tmApproxLog
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSO
      (fun x => ((natEnc x).length + 1) ^ 2 + mulTimeBound M ((natEnc x).length + 20))
      (fun x => ((natEnc x).length + 1) + mulTimeBound M ((natEnc x).length + 20) * maxPushCount M.tm)
      (fun x => (natEnc x).length + 1)
      (tmApproxLog M) := by
  set T : ℕ → ℕ := fun x => ((natEnc x).length + 1) ^ 2 + mulTimeBound M ((natEnc x).length + 20)
  set S : ℕ → ℕ := fun x => ((natEnc x).length + 1) + mulTimeBound M ((natEnc x).length + 20) * maxPushCount M.tm
  set O : ℕ → ℕ := fun x => (natEnc x).length + 1
  have hV : ValidTSO natEnc T S O := fun x => ⟨le_rfl, by dsimp only [S, O]; omega, by dsimp only [T, O]; nlinarith⟩
  have hsq : ∀ x, (O x) ^ 2 ≤ T x := fun x => by dsimp only [T, O]; omega
  have hLog1 : HasTSO T S O (TM2Spec.comp (TM2Spec.pair tmNatLog2 (TM2Spec.const natEnc natEnc 1)) tmNatAdd) :=
    hasTSO_comp_lin hV (hasTSO_pair hV (hasTSO_of_isLin hV isLinO_natLog2)
      (hasTSO_of_isLin hV (isLinO_const natEnc natEnc 1))) isLinO_natAdd
  have hMul : HasTSO T S O (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.const natEnc natEnc 694)
        (TM2Spec.comp (TM2Spec.pair tmNatLog2 (TM2Spec.const natEnc natEnc 1)) tmNatAdd))
      (tmNatMul M)) := by
    have hArg := hasTSO_pair hV (hasTSO_of_isLin hV (isLinO_const natEnc natEnc 694)) hLog1
    refine hasTSO_comp_gen hV 40 ?_ ?_ ?_ hArg (hasTSO_natMul M)
    · intro x
      dsimp only [T]
      have h694 : (natEnc 694).length ≤ 12 := by decide
      have hL1 : (natEnc (Nat.log 2 x + 1)).length ≤ (natEnc x).length + 2 := by
        have h1 := natEnc_length_add_le (Nat.log 2 x) 1
        have h2 := natEnc_length_mono (Nat.log_le_self 2 x)
        have h3 : (natEnc 1).length = 1 := rfl
        rw [h3] at h1; omega
      have hmb := mulTimeBound_mono M (show (natEnc 694).length + (natEnc (Nat.log 2 x + 1)).length ≤
        (natEnc x).length + 20 by omega)
      rw [nat2Enc_length]; dsimp only; nlinarith
    · intro x
      dsimp only [S]
      have h694 : (natEnc 694).length ≤ 12 := by decide
      have hL1 : (natEnc (Nat.log 2 x + 1)).length ≤ (natEnc x).length + 2 := by
        have h1 := natEnc_length_add_le (Nat.log 2 x) 1
        have h2 := natEnc_length_mono (Nat.log_le_self 2 x)
        have h3 : (natEnc 1).length = 1 := rfl
        rw [h3] at h1; omega
      have hmb := Nat.mul_le_mul_right (maxPushCount M.tm)
        (mulTimeBound_mono M (show (natEnc 694).length + (natEnc (Nat.log 2 x + 1)).length ≤
          (natEnc x).length + 20 by omega))
      rw [nat2Enc_length]; dsimp only; omega
    · intro x
      dsimp only [O]
      have h694 : (natEnc 694).length ≤ 12 := by decide
      have hL1 : (natEnc (Nat.log 2 x + 1)).length ≤ (natEnc x).length + 2 := by
        have h1 := natEnc_length_add_le (Nat.log 2 x) 1
        have h2 := natEnc_length_mono (Nat.log_le_self 2 x)
        have h3 : (natEnc 1).length = 1 := rfl
        rw [h3] at h1; omega
      rw [nat2Enc_length]; dsimp only; omega
  have hDiv : HasTSO T S O (TM2Spec.comp (TM2Spec.pair _ (TM2Spec.const natEnc natEnc 1000)) tmNatDiv) :=
    hasTSO_comp_quad hV hsq (hasTSO_pair hV hMul (hasTSO_of_isLin hV (isLinO_const natEnc natEnc 1000))) hasTSO_natDiv
  unfold tmApproxLog
  exact hasTSO_weaken (fun _ => rfl)
    (hasTSO_comp_lin hV (hasTSO_pair hV hDiv (hasTSO_of_isLin hV (isLinO_const natEnc natEnc 1))) isLinO_natAdd)

/-- `TM2Spec` computing `e ↦ 2 ^ e` via `tmLoopBounded` in `O((e + 1)^2)` time and `O(e + 1)` space. -/
private def twoPowStep (st : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if st.1 = 0 then .inr st.2 else .inl (st.1 - 1, 2 * st.2)

private noncomputable def tmTwoPowStep : TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) twoPowStep :=
  let mTest := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 0)) tmNatEq
  let mDone := TM2Spec.comp (TM2Spec.snd natEnc natEnc) (tmInr nat2Enc natEnc)
  let mNext := TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatSub)
      (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatShiftL1))
    (tmInl nat2Enc natEnc)
  (TM2Spec.cond mTest mDone mNext).weaken
    (fun st => by
      change (if decide (st.1 = 0) then .inr st.2 else .inl (st.1 - 1, 2 * st.2)) = twoPowStep st
      by_cases h : st.1 = 0 <;> simp [twoPowStep, h])
    (TM2Spec.cond mTest mDone mNext).timeOf (TM2Spec.cond mTest mDone mNext).spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLinO_tmTwoPowStep : IsLinO tmTwoPowStep := by
  have hV : ValidTSO nat2Enc (fun p => (nat2Enc p).length + 1)
      (fun p => (nat2Enc p).length + 1) (fun p => (nat2Enc p).length + 1) :=
    fun _ => ⟨le_rfl, le_rfl, le_rfl⟩
  have hInl : IsLinO (tmInl nat2Enc natEnc) :=
    ⟨10, fun p => by
      dsimp only
      have ht := tmInl_timeOf_le nat2Enc natEnc p
      have hs := tmInl_spaceOf_le nat2Enc natEnc p
      exact ⟨by omega, by omega, by simp [sumBitEnc]⟩⟩
  have hInr : IsLinO (tmInr nat2Enc natEnc) :=
    ⟨10, fun n => by
      dsimp only
      have ht := tmInr_timeOf_le nat2Enc natEnc n
      have hs := tmInr_spaceOf_le nat2Enc natEnc n
      exact ⟨by omega, by omega, by simp [sumBitEnc]⟩⟩
  have hTest := hasTSO_comp_lin hV (hasTSO_pair hV (isLinO_fst _ _) (isLinO_const _ _ 0)) isLinO_natEq
  have hDone := hasTSO_comp_lin hV (isLinO_snd _ _) hInr
  have hSub := hasTSO_comp_lin hV (hasTSO_pair hV (isLinO_fst _ _) (isLinO_const _ _ 1)) isLinO_natSub
  have hSh := hasTSO_comp_lin hV (isLinO_snd _ _) isLinO_natShiftL1
  have hNext := hasTSO_comp_lin hV (hasTSO_pair hV hSub hSh) hInl
  unfold tmTwoPowStep
  exact hasTSO_weaken _ (hasTSO_cond hV hTest hDone hNext)

private noncomputable def cStepTwoPow : ℕ := Classical.choose isLinO_tmTwoPowStep

private noncomputable def tmTwoPow : TM2Spec natEnc natEnc (fun e => 2 ^ e) :=
  let Cstep : ℕ := cStepTwoPow
  have hCstep := Classical.choose_spec isLinO_tmTwoPowStep
  let mLoop : TM2Spec nat2Enc natEnc (fun st => st.2 * 2 ^ st.1) :=
    tmLoopBounded (fun st : ℕ × ℕ => st.2 * 2 ^ st.1) tmTwoPowStep
      (fun st => (st.1 + 1) * ((4 * Cstep + 16) * (2 * (natEnc st.1).length + ((natEnc st.2).length + st.1) + 4) + 50))
      (fun st => (4 * Cstep + 16) * (2 * (natEnc st.1).length + ((natEnc st.2).length + st.1) + 4) + 50)
      (fun st0 => by
        let B := 2 * (natEnc st0.1).length + ((natEnc st0.2).length + st0.1) + 4
        have hI : ∀ st : ℕ × ℕ,
            st.2 * 2 ^ st.1 = st0.2 * 2 ^ st0.1 ∧
            st.1 ≤ st0.1 ∧
            (natEnc st.2).length + st.1 ≤ (natEnc st0.2).length + st0.1 →
            (match twoPowStep st with
              | .inr b => b = st0.2 * 2 ^ st0.1
              | .inl st' => (st'.2 * 2 ^ st'.1 = st0.2 * 2 ^ st0.1 ∧
                  st'.1 ≤ st0.1 ∧
                  (natEnc st'.2).length + st'.1 ≤ (natEnc st0.2).length + st0.1) ∧
                  st'.2 * 2 ^ st'.1 = st0.2 * 2 ^ st0.1 ∧
                  st'.1 < st.1) ∧
            2 * tmTwoPowStep.timeOf st + 4 * (nat2Enc st).length +
              4 * (match twoPowStep st with | .inl st' => (nat2Enc st').length | .inr b => (natEnc b).length) + 12 ≤
              (4 * Cstep + 16) * B + 50 ∧
            max (tmTwoPowStep.spaceOf st) (max (nat2Enc st).length
              (match twoPowStep st with | .inl st' => (nat2Enc st').length | .inr b => (natEnc b).length)) ≤
              (4 * Cstep + 16) * B + 50 := by
          intro st ⟨hinv, hle1, hlen⟩
          have hstLen : (nat2Enc st).length + 1 ≤ B := by
            rw [nat2Enc_length]
            have := natEnc_length_mono hle1
            dsimp only [B]; omega
          rcases hCstep st with ⟨ht, hs, _⟩
          have hht : tmTwoPowStep.timeOf st ≤ Cstep * B := le_trans ht (Nat.mul_le_mul_left Cstep hstLen)
          have hhs : tmTwoPowStep.spaceOf st ≤ Cstep * B := le_trans hs (Nat.mul_le_mul_left Cstep hstLen)
          have hmul4 : (4 * Cstep + 16) * B = 4 * (Cstep * B) + 16 * B := by ring
          by_cases h0 : st.1 = 0
          · simp only [twoPowStep, h0, ↓reduceIte, pow_zero, mul_one] at hinv ⊢
            have h2len : (natEnc st.2).length ≤ B := by dsimp only [B]; omega
            refine ⟨hinv, ?_, ?_⟩
            · omega
            · exact max_le (by omega) (max_le (by omega) (by omega))
          · simp only [twoPowStep, h0, ↓reduceIte]
            have hinv' : (2 * st.2) * 2 ^ (st.1 - 1) = st0.2 * 2 ^ st0.1 := by
              have hsub : st.1 = (st.1 - 1) + 1 := by omega
              rw [← hinv]
              conv_rhs => rw [hsub, pow_succ]
              ring
            have h2len : (natEnc (2 * st.2)).length ≤ (natEnc st.2).length + 1 := by
              have := natEnc_length_add_le st.2 st.2
              rw [max_self, ← two_mul] at this
              exact this
            have hlen' : (natEnc (2 * st.2)).length + (st.1 - 1) ≤ (natEnc st0.2).length + st0.1 := by omega
            have hst'Len : (nat2Enc (st.1 - 1, 2 * st.2)).length ≤ B := by
              rw [nat2Enc_length]
              have := natEnc_length_mono (show st.1 - 1 ≤ st0.1 by omega)
              dsimp only [B]; omega
            refine ⟨⟨⟨hinv', by omega, hlen'⟩, hinv', by omega⟩, ?_, ?_⟩
            · omega
            · exact max_le (by omega) (max_le (by omega) (by omega))
        exact loopTrace_of_measure
          (I := fun st : ℕ × ℕ => st.2 * 2 ^ st.1 = st0.2 * 2 ^ st0.1 ∧
            st.1 ≤ st0.1 ∧ (natEnc st.2).length + st.1 ≤ (natEnc st0.2).length + st0.1)
          (Φ := fun st => st.1)
          (final := fun st => st.2 * 2 ^ st.1)
          (stepT := (4 * Cstep + 16) * B + 50)
          (stepS := (4 * Cstep + 16) * B + 50)
          (fun st hst => by
            have ⟨h1, h2, h3⟩ := hI st hst
            refine ⟨by convert h2 using 1; cases twoPowStep st <;> rfl,
              by convert h3 using 1; cases twoPowStep st <;> rfl, ?_⟩
            cases hst' : twoPowStep st with
            | inr b => rw [hst'] at h1; exact h1.trans hst.1.symm
            | inl st' =>
              rw [hst'] at h1
              exact ⟨h1.1, h1.2.1.trans hst.1.symm, h1.2.2⟩)
          st0 ⟨rfl, le_rfl, le_rfl⟩)
  let raw := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) mLoop
  raw.weaken (fun e => by change 1 * 2 ^ e = 2 ^ e; rw [one_mul])
    raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTSO_tmTwoPow :
    HasTSO (fun e => (e + 1) ^ 2) (fun e => e + 1) (fun e => e + 1) tmTwoPow := by
  let Cstep : ℕ := cStepTwoPow
  have hLoopT : ∀ e : ℕ,
      (tmTwoPow).timeOf e ≤ (200 * Cstep + 1000) * (e + 1) ^ 2 := by
    intro e
    dsimp only [tmTwoPow]
    rw [tm2Spec_weaken_timeOf, tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tmLoopBounded_timeOf]
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, nat2Enc_length, natEnc_length_one, one_mul]
    have heL : (natEnc e).length ≤ e := natEnc_length_le_self e
    have hpowL : (natEnc (2 ^ e)).length ≤ e + 1 := by
      rw [natEnc_length_eq_log2_add_one (by positivity), Nat.log_pow (by decide : 1 < 2)]
    have hB : 2 * (natEnc e).length + (1 + e) + 4 ≤ 5 * (e + 1) := by omega
    have hstep : (4 * Cstep + 16) * (2 * (natEnc e).length + (1 + e) + 4) + 50 ≤
        (20 * Cstep + 130) * (e + 1) := by
      calc (4 * Cstep + 16) * (2 * (natEnc e).length + (1 + e) + 4) + 50
          ≤ (4 * Cstep + 16) * (5 * (e + 1)) + 50 * (e + 1) := by
            have := Nat.mul_le_mul_left (4 * Cstep + 16) hB; omega
        _ = (20 * Cstep + 130) * (e + 1) := by ring
    have hmul : (e + 1) * ((4 * Cstep + 16) * (2 * (natEnc e).length + (1 + e) + 4) + 50) ≤
        (20 * Cstep + 130) * (e + 1) ^ 2 := by
      calc _ ≤ (e + 1) * ((20 * Cstep + 130) * (e + 1)) := Nat.mul_le_mul_left _ hstep
        _ = (20 * Cstep + 130) * (e + 1) ^ 2 := by ring
    have h1 : e + 1 ≤ (e + 1) ^ 2 := by nlinarith
    have h2 : 740 * (e + 1) ^ 2 ≤ (160 * Cstep + 740) * (e + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have hexp : (200 * Cstep + 1000) * (e + 1) ^ 2 =
        2 * ((20 * Cstep + 130) * (e + 1) ^ 2) + (160 * Cstep + 740) * (e + 1) ^ 2 := by ring
    dsimp only [Cstep] at hmul h2 hexp ⊢
    omega
  have hLoopS : ∀ e : ℕ,
      (tmTwoPow).spaceOf e ≤ (200 * Cstep + 1000) * (e + 1) := by
    intro e
    dsimp only [tmTwoPow]
    rw [tm2Spec_weaken_spaceOf]
    refine le_trans (tm2Spec_comp_spaceOf_le _ _ e) ?_
    have h2 := tm2Spec_pair_spaceOf_le (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) e
    rw [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf] at h2
    rw [tmLoopBounded_spaceOf]
    simp only [nat2Enc_length, natEnc_length_one, one_mul] at h2 ⊢
    have heL : (natEnc e).length ≤ e := natEnc_length_le_self e
    have hpowL : (natEnc (2 ^ e)).length ≤ e + 1 := by
      rw [natEnc_length_eq_log2_add_one (by positivity), Nat.log_pow (by decide : 1 < 2)]
    have hB : 2 * (natEnc e).length + (1 + e) + 4 ≤ 5 * (e + 1) := by omega
    have hstep : (4 * Cstep + 16) * (2 * (natEnc e).length + (1 + e) + 4) + 50 ≤
        (20 * Cstep + 130) * (e + 1) := by
      calc (4 * Cstep + 16) * (2 * (natEnc e).length + (1 + e) + 4) + 50
          ≤ (4 * Cstep + 16) * (5 * (e + 1)) + 50 * (e + 1) := by
            have := Nat.mul_le_mul_left (4 * Cstep + 16) hB; omega
        _ = (20 * Cstep + 130) * (e + 1) := by ring
    have h2' : 870 * (e + 1) ≤ (180 * Cstep + 870) * (e + 1) := Nat.mul_le_mul_right _ (by omega)
    have hexp : (200 * Cstep + 1000) * (e + 1) =
        (20 * Cstep + 130) * (e + 1) + (180 * Cstep + 870) * (e + 1) := by ring
    dsimp only [Cstep] at hstep h2' hexp ⊢
    omega
  refine ⟨200 * Cstep + 1000, fun e => ⟨hLoopT e, hLoopS e, ?_⟩⟩
  have hpowL : (natEnc (2 ^ e)).length ≤ e + 1 := by
    rw [natEnc_length_eq_log2_add_one (by positivity), Nat.log_pow (by decide : 1 < 2)]
  nlinarith

/-- Straight-line squaring machine `x ↦ x * x`. -/
private noncomputable def tmNatSq
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec natEnc natEnc (fun x => x * x) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.id natEnc)) (tmNatMul M)

/-- Straight-line `x ↦ x ^ k` by binary exponentiation (no expression blowup). -/
private noncomputable def tmNatPowConst
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    (k : ℕ) → TM2Spec natEnc natEnc (fun x => x ^ k)
  | 0 =>
    (TM2Spec.const natEnc natEnc 1).weaken (fun _ => by simp)
      (TM2Spec.const natEnc natEnc 1).timeOf (TM2Spec.const natEnc natEnc 1).spaceOf
      (fun _ => le_rfl) (fun _ => le_rfl)
  | k + 1 =>
    let half := tmNatPowConst M ((k + 1) / 2)
    let sq := TM2Spec.comp half (tmNatSq M)
    if h : (k + 1) % 2 = 0 then
      sq.weaken (fun x => by
        rw [← pow_add]; congr 1; omega)
        sq.timeOf sq.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
    else
      let raw := TM2Spec.comp (TM2Spec.pair sq (TM2Spec.id natEnc)) (tmNatMul M)
      raw.weaken (fun x => by
        change ((x ^ ((k + 1) / 2)) * (x ^ ((k + 1) / 2))) * x = x ^ (k + 1)
        rw [← pow_add, ← pow_succ]; congr 1; omega)
        raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Straight-line `x ↦ x ^ 6`. -/
private noncomputable def tmNatPow6
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec natEnc natEnc (fun x => x ^ 6) :=
  tmNatPowConst M 6

/-- Straight-line `x ↦ x ^ (2 * cParam + 11)` (`= x ^ 91`). -/
private noncomputable def tmNatPow91
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec natEnc natEnc (fun x => x ^ (2 * cParam + 11)) :=
  tmNatPowConst M (2 * cParam + 11)

private lemma natEnc_length_pow_le (x k : ℕ) : (natEnc (x ^ k)).length ≤ k * (natEnc x).length + 1 := by
  induction k with
  | zero => simp [natEnc_one]
  | succ k _ =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [pow_succ]
      by_cases h0 : x ^ k * x = 0
      · rw [h0, natEnc_zero]; simp
      · have hxk : x ^ k < 2 ^ (k * (natEnc x).length) := by
          calc x ^ k < (2 ^ (natEnc x).length) ^ k :=
                  Nat.pow_lt_pow_left (lt_two_pow_natEnc_length x) hk0
            _ = 2 ^ (k * (natEnc x).length) := by rw [← pow_mul, mul_comm]
        have hprod : x ^ k * x < 2 ^ ((k + 1) * (natEnc x).length) := by
          calc x ^ k * x < 2 ^ (k * (natEnc x).length) * 2 ^ (natEnc x).length :=
                Nat.mul_lt_mul'' hxk (lt_two_pow_natEnc_length x)
            _ = 2 ^ ((k + 1) * (natEnc x).length) := by rw [← pow_add]; congr 1; ring
        have hlog := Nat.log_lt_of_lt_pow h0 hprod
        rw [natEnc_length_eq_log2_add_one h0]
        omega

private lemma hasTSO_mul_at {α : Type} {ea : α → List Bool} {f g : α → ℕ}
    {M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {T S O : α → ℕ} {Bmul : α → ℕ}
    {Mf : TM2Spec ea natEnc f} {Mg : TM2Spec ea natEnc g}
    (hV : ValidTSO ea T S O)
    (hB : ∀ x, (natEnc (f x)).length + (natEnc (g x)).length ≤ Bmul x)
    (hMT : ∀ x, mulTimeBound M (Bmul x) ≤ T x)
    (hMS : ∀ x, mulTimeBound M (Bmul x) * maxPushCount M.tm ≤ S x)
    (hf : HasTSO T S O Mf) (hg : HasTSO T S O Mg) :
    HasTSO T S O (TM2Spec.comp (TM2Spec.pair Mf Mg) (tmNatMul M)) := by
  have hPair := hasTSO_pair hV hf hg
  rcases hPair with ⟨Cp, hCp⟩
  refine hasTSO_comp_gen hV (Cp + 2) ?_ ?_ ?_ ⟨Cp, hCp⟩ (hasTSO_natMul M)
  · intro x
    dsimp only
    have h1 := mulTimeBound_mono M (hB x)
    have h2 := hMT x
    have h3 : (nat2Enc (f x, g x)).length ≤ Cp * O x := (hCp x).2.2
    have h4 := (hV x).2.2
    have h5 : Cp * O x ≤ Cp * T x := Nat.mul_le_mul_left Cp h4
    have h6 : (Cp + 2) * T x = Cp * T x + 2 * T x := by ring
    have h7 : 1 ≤ T x := by have := (hV x).1; omega
    omega
  · intro x
    dsimp only
    have h1 := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (hB x))
    have h2 := hMS x
    have h3 : (nat2Enc (f x, g x)).length ≤ Cp * O x := (hCp x).2.2
    have h4 := (hV x).2.1
    have h5 : Cp * O x ≤ Cp * S x := Nat.mul_le_mul_left Cp h4
    have h6 : (Cp + 2) * S x = Cp * S x + 2 * S x := by ring
    have h7 : 1 ≤ S x := by have := (hV x).1; omega
    omega
  · intro x
    have h3 : (nat2Enc (f x, g x)).length ≤ Cp * O x := (hCp x).2.2
    have h6 : (Cp + 2) * O x = Cp * O x + 2 * O x := by ring
    have h7 : 1 ≤ O x := by have := (hV x).1; omega
    omega

private lemma hasTSO_tmNatPowConst
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∀ k : ℕ,
      HasTSO
        (fun x => mulTimeBound M (k * (natEnc x).length + 4) + (natEnc x).length + 1)
        (fun x => mulTimeBound M (k * (natEnc x).length + 4) * maxPushCount M.tm + (natEnc x).length + 1)
        (fun x => (natEnc x).length + 1)
        (tmNatPowConst M k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      unfold tmNatPowConst
      have hV : ValidTSO natEnc
          (fun x => mulTimeBound M (0 * (natEnc x).length + 4) + (natEnc x).length + 1)
          (fun x => mulTimeBound M (0 * (natEnc x).length + 4) * maxPushCount M.tm + (natEnc x).length + 1)
          (fun x => (natEnc x).length + 1) :=
        fun _ => ⟨le_rfl, by dsimp only; omega, by dsimp only; omega⟩
      exact hasTSO_weaken _ (hasTSO_of_isLin hV (isLinO_const natEnc natEnc 1))
    | succ k =>
      set k' := k + 1
      set T : ℕ → ℕ := fun x => mulTimeBound M (k' * (natEnc x).length + 4) + (natEnc x).length + 1
      set S : ℕ → ℕ := fun x => mulTimeBound M (k' * (natEnc x).length + 4) * maxPushCount M.tm + (natEnc x).length + 1
      set O : ℕ → ℕ := fun x => (natEnc x).length + 1
      have hV : ValidTSO natEnc T S O := fun _ => ⟨le_rfl, by dsimp only [S, O]; omega, by dsimp only [T, O]; omega⟩
      have hMT : ∀ x, mulTimeBound M (k' * (natEnc x).length + 4) ≤ T x := fun _ => by dsimp only [T]; omega
      have hMS : ∀ x, mulTimeBound M (k' * (natEnc x).length + 4) * maxPushCount M.tm ≤ S x := fun _ => by dsimp only [S]; omega
      have hHalfRaw := ih (k' / 2) (by dsimp only [k']; omega)
      have hHalf : HasTSO T S O (tmNatPowConst M (k' / 2)) := by
        refine hasTSO_mono 1 (fun x => ?_) (fun x => ?_) (fun x => ?_) hHalfRaw
        · dsimp only [T]; rw [one_mul]
          have hm : k' / 2 * (natEnc x).length + 4 ≤ k' * (natEnc x).length + 4 := by
            have := Nat.mul_le_mul_right (natEnc x).length (Nat.div_le_self k' 2); omega
          have := mulTimeBound_mono M hm; omega
        · dsimp only [S]; rw [one_mul]
          have hm : k' / 2 * (natEnc x).length + 4 ≤ k' * (natEnc x).length + 4 := by
            have := Nat.mul_le_mul_right (natEnc x).length (Nat.div_le_self k' 2); omega
          have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M hm); omega
        · dsimp only [O]; omega
      have hSqBase : HasTSO
          (fun y => mulTimeBound M (2 * (natEnc y).length + 2) + (natEnc y).length + 1)
          (fun y => mulTimeBound M (2 * (natEnc y).length + 2) * maxPushCount M.tm + (natEnc y).length + 1)
          (fun y => (natEnc y).length + 1) (tmNatSq M) :=
        hasTSO_mul_at (M := M) (Bmul := fun y => 2 * (natEnc y).length + 2)
          (fun _ => ⟨le_rfl, by omega, by omega⟩) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
          (hasTSO_of_isLin (fun _ => ⟨le_rfl, by omega, by omega⟩) (isLinO_id _))
          (hasTSO_of_isLin (fun _ => ⟨le_rfl, by omega, by omega⟩) (isLinO_id _))
      have hSq : HasTSO T S O (TM2Spec.comp (tmNatPowConst M (k' / 2)) (tmNatSq M)) := by
        refine hasTSO_comp_gen hV (k' + 4) ?_ ?_ ?_ hHalf hSqBase
        · intro x
          have h1 := natEnc_length_pow_le x (k' / 2)
          have h2le : 2 * (k' / 2) ≤ k' := by omega
          have h2mul : 2 * ((k' / 2) * (natEnc x).length) ≤ k' * (natEnc x).length := by
            calc 2 * ((k' / 2) * (natEnc x).length) = (2 * (k' / 2)) * (natEnc x).length := by ring
              _ ≤ k' * (natEnc x).length := Nat.mul_le_mul_right _ h2le
          have hmb := mulTimeBound_mono M (show 2 * (natEnc (x ^ (k' / 2))).length + 2 ≤ k' * (natEnc x).length + 4 by omega)
          have hTexp : (k' + 4) * T x = (k' + 4) * mulTimeBound M (k' * (natEnc x).length + 4) +
              (k' + 4) * (natEnc x).length + (k' + 4) := by dsimp only [T]; ring
          have h1m : 1 * mulTimeBound M (k' * (natEnc x).length + 4) ≤
              (k' + 4) * mulTimeBound M (k' * (natEnc x).length + 4) := Nat.mul_le_mul_right _ (by omega)
          have h1l : (k' / 2) * (natEnc x).length ≤ (k' + 4) * (natEnc x).length := Nat.mul_le_mul_right _ (by omega)
          rw [hTexp]; omega
        · intro x
          have h1 := natEnc_length_pow_le x (k' / 2)
          have h2le : 2 * (k' / 2) ≤ k' := by omega
          have h2mul : 2 * ((k' / 2) * (natEnc x).length) ≤ k' * (natEnc x).length := by
            calc 2 * ((k' / 2) * (natEnc x).length) = (2 * (k' / 2)) * (natEnc x).length := by ring
              _ ≤ k' * (natEnc x).length := Nat.mul_le_mul_right _ h2le
          have hmb := Nat.mul_le_mul_right (maxPushCount M.tm)
            (mulTimeBound_mono M (show 2 * (natEnc (x ^ (k' / 2))).length + 2 ≤ k' * (natEnc x).length + 4 by omega))
          have hSexp : (k' + 4) * S x = (k' + 4) * (mulTimeBound M (k' * (natEnc x).length + 4) * maxPushCount M.tm) +
              (k' + 4) * (natEnc x).length + (k' + 4) := by dsimp only [S]; ring
          have h1m : 1 * (mulTimeBound M (k' * (natEnc x).length + 4) * maxPushCount M.tm) ≤
              (k' + 4) * (mulTimeBound M (k' * (natEnc x).length + 4) * maxPushCount M.tm) :=
            Nat.mul_le_mul_right _ (by omega)
          have h1l : (k' / 2) * (natEnc x).length ≤ (k' + 4) * (natEnc x).length := Nat.mul_le_mul_right _ (by omega)
          rw [hSexp]; omega
        · intro x
          have h1 := natEnc_length_pow_le x (k' / 2)
          have hOexp : (k' + 4) * O x = (k' + 4) * (natEnc x).length + (k' + 4) := by dsimp only [O]; ring
          have h1l : (k' / 2) * (natEnc x).length ≤ (k' + 4) * (natEnc x).length := Nat.mul_le_mul_right _ (by omega)
          rw [hOexp]; omega
      rw [tmNatPowConst]
      dsimp only
      split_ifs with heven
      · exact hasTSO_weaken _ hSq
      · have hOdd := hasTSO_mul_at (M := M) hV
          (Bmul := fun x => k' * (natEnc x).length + 4)
          (fun x => by
            have hpow_eq : x ^ (k' / 2) * x ^ (k' / 2) = x ^ (2 * (k' / 2)) := by
              rw [← pow_add, two_mul]
            have h1 : (natEnc (x ^ (k' / 2) * x ^ (k' / 2))).length ≤ (2 * (k' / 2)) * (natEnc x).length + 1 := by
              rw [hpow_eq]; exact natEnc_length_pow_le x (2 * (k' / 2))
            have h2 : (2 * (k' / 2)) * (natEnc x).length + (natEnc x).length = (2 * (k' / 2) + 1) * (natEnc x).length := by ring
            have h3 : 2 * (k' / 2) + 1 = k' := by dsimp only [k']; omega
            rw [h3] at h2
            omega)
          hMT hMS hSq (hasTSO_of_isLin hV (isLinO_id _))
        exact hasTSO_weaken _ hOdd

private lemma hasTSO_tmNatPow6
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSO
      (fun x => mulTimeBound M (6 * (natEnc x).length + 6) + (natEnc x).length + 1)
      (fun x => mulTimeBound M (6 * (natEnc x).length + 6) * maxPushCount M.tm + (natEnc x).length + 1)
      (fun x => (natEnc x).length + 1)
      (tmNatPow6 M) := by
  refine hasTSO_mono 1 (fun x => ?_) (fun x => ?_) (fun _ => by omega) (hasTSO_tmNatPowConst M 6)
  · rw [one_mul]; have := mulTimeBound_mono M (show 6 * (natEnc x).length + 4 ≤ 6 * (natEnc x).length + 6 by omega); omega
  · rw [one_mul]
    have := Nat.mul_le_mul_right (maxPushCount M.tm)
      (mulTimeBound_mono M (show 6 * (natEnc x).length + 4 ≤ 6 * (natEnc x).length + 6 by omega)); omega

private lemma hasTSO_tmNatPow91
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSO
      (fun x => mulTimeBound M (92 * (natEnc x).length + 20) + (natEnc x).length + 1)
      (fun x => mulTimeBound M (92 * (natEnc x).length + 20) * maxPushCount M.tm + (natEnc x).length + 1)
      (fun x => (natEnc x).length + 1)
      (tmNatPow91 M) := by
  refine hasTSO_mono 1 (fun x => ?_) (fun x => ?_) (fun _ => by omega) (hasTSO_tmNatPowConst M (2 * cParam + 11))
  · rw [one_mul]
    have := mulTimeBound_mono M (show (2 * cParam + 11) * (natEnc x).length + 4 ≤ 92 * (natEnc x).length + 20 by
      dsimp only [cParam]; omega)
    omega
  · rw [one_mul]
    have := Nat.mul_le_mul_right (maxPushCount M.tm)
      (mulTimeBound_mono M (show (2 * cParam + 11) * (natEnc x).length + 4 ≤ 92 * (natEnc x).length + 20 by
        dsimp only [cParam]; omega))
    omega

/-- `TM2Spec` computing `findPrimeAbove m` via `tmLoopBounded` + `tmIsPrimeTrial`. -/
private def findPrimeStep (st : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if st.2 < st.1 then .inr 1
  else if decide st.1.Prime then .inr st.1
  else .inl (st.1 + 1, st.2)

private noncomputable def tmFindPrimeStep : TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) findPrimeStep :=
  let mLt := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatLt
  let mPrime := TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmIsPrimeTrial
  let mOne := TM2Spec.comp (TM2Spec.const nat2Enc natEnc 1) (tmInr nat2Enc natEnc)
  let mCur := TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc)
  let mNext := TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatAdd)
      (TM2Spec.snd natEnc natEnc))
    (tmInl nat2Enc natEnc)
  let raw := TM2Spec.cond mLt mOne (TM2Spec.cond mPrime mCur mNext)
  raw.weaken (fun st => by
    change (if decide (st.2 < st.1) then .inr 1
      else if decide st.1.Prime then .inr st.1 else .inl (st.1 + 1, st.2)) = findPrimeStep st
    by_cases h1 : st.2 < st.1 <;> simp [findPrimeStep, h1])
    raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTSO_tmFindPrimeStep :
    HasTSO
      (fun st => (Nat.sqrt st.1 + 1) * ((nat2Enc st).length + 1) ^ 2)
      (fun st => (nat2Enc st).length + 1)
      (fun st => (nat2Enc st).length + 1)
      tmFindPrimeStep := by
  set T : ℕ × ℕ → ℕ := fun st => (Nat.sqrt st.1 + 1) * ((nat2Enc st).length + 1) ^ 2
  set S : ℕ × ℕ → ℕ := fun st => (nat2Enc st).length + 1
  have hV : ValidTSO nat2Enc T S S := fun st => ⟨le_rfl, le_rfl, by
    dsimp only [T, S]
    have h1 : (nat2Enc st).length + 1 ≤ ((nat2Enc st).length + 1) ^ 2 := by nlinarith
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))⟩
  have hInl : IsLinO (tmInl nat2Enc natEnc) :=
    ⟨10, fun p => by
      dsimp only
      have ht := tmInl_timeOf_le nat2Enc natEnc p
      have hs := tmInl_spaceOf_le nat2Enc natEnc p
      exact ⟨by omega, by omega, by simp [sumBitEnc]⟩⟩
  have hInr : IsLinO (tmInr nat2Enc natEnc) :=
    ⟨10, fun n => by
      dsimp only
      have ht := tmInr_timeOf_le nat2Enc natEnc n
      have hs := tmInr_spaceOf_le nat2Enc natEnc n
      exact ⟨by omega, by omega, by simp [sumBitEnc]⟩⟩
  have hPrimeBase : HasTSO
      (fun n => (Nat.sqrt n + 1) * ((natEnc n).length + 1) ^ 2)
      (fun n => (natEnc n).length + 1) (fun n => (natEnc n).length + 1) tmIsPrimeTrial :=
    ⟨2000000000000, fun n => by
      dsimp only
      have ht := tmIsPrimeTrial_timeOf_le n; have hs := tmIsPrimeTrial_spaceOf_le n
      have h1 : 1 ≤ (Nat.sqrt n + 1) * ((natEnc n).length + 1) ^ 2 :=
        Nat.mul_pos (by omega) (by positivity)
      simp only [boolBitEnc, List.length_singleton]
      exact ⟨by nlinarith, by omega, by omega⟩⟩
  have hLt := hasTSO_comp_lin hV (hasTSO_pair hV (hasTSO_of_isLin hV (isLinO_snd _ _))
    (hasTSO_of_isLin hV (isLinO_fst _ _))) isLinO_natLt
  have hPrime := hasTSO_comp_gen hV 1
    (fun st => by
      dsimp only [T]; rw [one_mul, nat2Enc_length]
      have hle : (natEnc st.1).length + 1 ≤ 2 * (natEnc st.1).length + (natEnc st.2).length + 3 := by omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))
    (fun st => by dsimp only [S]; rw [one_mul, nat2Enc_length]; omega)
    (fun st => by dsimp only [S]; rw [one_mul, nat2Enc_length]; omega)
    (hasTSO_of_isLin hV (isLinO_fst _ _)) hPrimeBase
  have hOne := hasTSO_comp_lin hV (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 1)) hInr
  have hCur := hasTSO_comp_lin hV (hasTSO_of_isLin hV (isLinO_fst _ _)) hInr
  have hAdd := hasTSO_comp_lin hV (hasTSO_pair hV (hasTSO_of_isLin hV (isLinO_fst _ _))
    (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 1))) isLinO_natAdd
  have hNext := hasTSO_comp_lin hV (hasTSO_pair hV hAdd (hasTSO_of_isLin hV (isLinO_snd _ _))) hInl
  unfold tmFindPrimeStep
  exact hasTSO_weaken _ (hasTSO_cond hV hLt hOne (hasTSO_cond hV hPrime hCur hNext))

private noncomputable def cStepFindPrime : ℕ := Classical.choose hasTSO_tmFindPrimeStep

private noncomputable def tmFindPrimeAbove : TM2Spec natEnc natEnc findPrimeAbove :=
  let Cstep : ℕ := cStepFindPrime
  have hCstep := Classical.choose_spec hasTSO_tmFindPrimeStep
  let mLoop : TM2Spec nat2Enc natEnc (fun st => findPrimeAboveLoop st.1 st.2) :=
    tmLoopBounded (fun st : ℕ × ℕ => findPrimeAboveLoop st.1 st.2) tmFindPrimeStep
      (fun st => (st.2 + 1 - st.1 + 1) *
        ((4 * Cstep + 16) * ((Nat.sqrt (max st.1 st.2) + 1) * (3 * (natEnc (max st.1 st.2 + 1)).length + 4) ^ 2) + 50))
      (fun st => (4 * Cstep + 16) * (3 * (natEnc (max st.1 st.2 + 1)).length + 4) + 50)
      (fun st0 => by
        set M := max st0.1 st0.2
        set B := 3 * (natEnc (M + 1)).length + 4
        set Tst := (4 * Cstep + 16) * ((Nat.sqrt M + 1) * B ^ 2) + 50
        set Sst := (4 * Cstep + 16) * B + 50
        have hTst_exp : (4 * Cstep + 16) * ((Nat.sqrt M + 1) * B ^ 2) =
            4 * (Cstep * ((Nat.sqrt M + 1) * B ^ 2)) + 16 * ((Nat.sqrt M + 1) * B ^ 2) := by ring
        have hSst_exp : (4 * Cstep + 16) * B = 4 * (Cstep * B) + 16 * B := by ring
        have hI : ∀ st : ℕ × ℕ,
            st.2 = st0.2 ∧ st0.1 ≤ st.1 ∧ st.1 ≤ st0.2 + 1 ∧
            findPrimeAboveLoop st.1 st.2 = findPrimeAboveLoop st0.1 st0.2 →
            (match findPrimeStep st with
              | .inr b => b = findPrimeAboveLoop st0.1 st0.2
              | .inl st' => (st'.2 = st0.2 ∧ st0.1 ≤ st'.1 ∧ st'.1 ≤ st0.2 + 1 ∧
                  findPrimeAboveLoop st'.1 st'.2 = findPrimeAboveLoop st0.1 st0.2) ∧
                  findPrimeAboveLoop st'.1 st'.2 = findPrimeAboveLoop st0.1 st0.2 ∧
                  (st'.2 + 1 - st'.1) < (st.2 + 1 - st.1)) ∧
            2 * tmFindPrimeStep.timeOf st + 4 * (nat2Enc st).length +
              4 * (match findPrimeStep st with | .inl st' => (nat2Enc st').length | .inr b => (natEnc b).length) + 12 ≤
              Tst ∧
            max (tmFindPrimeStep.spaceOf st) (max (nat2Enc st).length
              (match findPrimeStep st with | .inl st' => (nat2Enc st').length | .inr b => (natEnc b).length)) ≤
              Sst := by
          intro st ⟨hst2, hge, hle, hinv⟩
          have hst1_le : st.1 ≤ M + 1 := by dsimp only [M]; omega
          have hst2_le : st.2 ≤ M + 1 := by dsimp only [M]; omega
          have hEnc : (nat2Enc st).length + 1 ≤ B := by
            rw [nat2Enc_length]
            have h1 := natEnc_length_mono hst1_le
            have h2 := natEnc_length_mono hst2_le
            dsimp only [B]; omega
          have hBsq : B ≤ B ^ 2 := by dsimp only [B]; nlinarith
          have hB_le_TB : B ≤ (Nat.sqrt M + 1) * B ^ 2 :=
            le_trans hBsq (Nat.le_mul_of_pos_left _ (by omega))
          rcases hCstep st with ⟨ht, hs, _⟩
          have hhs : tmFindPrimeStep.spaceOf st ≤ Cstep * B :=
            le_trans hs (Nat.mul_le_mul_left Cstep hEnc)
          by_cases hgt : st.2 < st.1
          · have hst1_eq : st.1 = st0.2 + 1 := by omega
            have hsq : Nat.sqrt st.1 ≤ Nat.sqrt M + 1 := by
              have h1 : st.1 ≤ (Nat.sqrt M + 1) * (Nat.sqrt M + 1) := by
                have := Nat.lt_succ_sqrt M; dsimp only [M] at *; nlinarith
              exact (Nat.sqrt_le_sqrt h1).trans (by rw [Nat.sqrt_eq])
            have hht : tmFindPrimeStep.timeOf st ≤ 2 * (Cstep * ((Nat.sqrt M + 1) * B ^ 2)) := by
              have h1 : (Nat.sqrt st.1 + 1) * ((nat2Enc st).length + 1) ^ 2 ≤
                  2 * (Nat.sqrt M + 1) * B ^ 2 := by
                have h2 : Nat.sqrt st.1 + 1 ≤ 2 * (Nat.sqrt M + 1) := by omega
                calc _ ≤ (2 * (Nat.sqrt M + 1)) * B ^ 2 :=
                      Nat.mul_le_mul h2 (Nat.pow_le_pow_left hEnc 2)
                  _ = 2 * (Nat.sqrt M + 1) * B ^ 2 := by ring
              calc tmFindPrimeStep.timeOf st ≤ Cstep * ((Nat.sqrt st.1 + 1) * ((nat2Enc st).length + 1) ^ 2) := ht
                _ ≤ Cstep * (2 * (Nat.sqrt M + 1) * B ^ 2) := Nat.mul_le_mul_left _ h1
                _ = 2 * (Cstep * ((Nat.sqrt M + 1) * B ^ 2)) := by ring
            have heq1 : findPrimeAboveLoop st.1 st.2 = 1 := by
              rw [findPrimeAboveLoop]; simp [hgt]
            simp only [findPrimeStep, hgt, ↓reduceIte, natEnc_length_one]
            refine ⟨by rw [← hinv, heq1], ?_, max_le (by dsimp only [Sst]; omega) (max_le (by dsimp only [Sst]; omega) (by dsimp only [Sst, B]; omega))⟩
            dsimp only [Tst]; omega
          · have hst1_leM : st.1 ≤ M := by dsimp only [M]; omega
            have hsq : Nat.sqrt st.1 ≤ Nat.sqrt M := Nat.sqrt_le_sqrt hst1_leM
            have hht : tmFindPrimeStep.timeOf st ≤ Cstep * ((Nat.sqrt M + 1) * B ^ 2) :=
              le_trans ht (Nat.mul_le_mul_left Cstep (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hEnc 2)))
            by_cases hp : st.1.Prime
            · have heq : findPrimeAboveLoop st.1 st.2 = st.1 := by
                rw [findPrimeAboveLoop]; simp [hgt, hp]
              simp only [findPrimeStep, hgt, hp, ↓reduceIte, decide_true]
              have h1L : (natEnc st.1).length ≤ B := by
                have := natEnc_length_mono hst1_le; dsimp only [B]; omega
              refine ⟨by rw [← hinv, heq], ?_, max_le (by dsimp only [Sst]; omega) (max_le (by dsimp only [Sst]; omega) (by dsimp only [Sst]; omega))⟩
              dsimp only [Tst]; omega
            · have heq : findPrimeAboveLoop st.1 st.2 = findPrimeAboveLoop (st.1 + 1) st.2 := by
                rw [findPrimeAboveLoop]; simp [hgt, hp]
              simp only [findPrimeStep, hgt, hp, ↓reduceIte, decide_false, Bool.false_eq_true]
              have hnextL : (nat2Enc (st.1 + 1, st.2)).length ≤ B := by
                rw [nat2Enc_length]
                have h1 := natEnc_length_mono (show st.1 + 1 ≤ M + 1 by omega)
                have h2 := natEnc_length_mono hst2_le
                dsimp only [B]; omega
              refine ⟨⟨⟨hst2, by omega, by omega, by rw [← hinv, heq]⟩, by rw [← hinv, heq], by omega⟩,
                ?_, max_le (by dsimp only [Sst]; omega) (max_le (by dsimp only [Sst]; omega) (by dsimp only [Sst]; omega))⟩
              dsimp only [Tst]; omega
        by_cases hvalid : st0.1 ≤ st0.2 + 1
        · exact loopTrace_of_measure
            (I := fun st : ℕ × ℕ => st.2 = st0.2 ∧ st0.1 ≤ st.1 ∧ st.1 ≤ st0.2 + 1 ∧
              findPrimeAboveLoop st.1 st.2 = findPrimeAboveLoop st0.1 st0.2)
            (Φ := fun st => st.2 + 1 - st.1) (final := fun st => findPrimeAboveLoop st.1 st.2)
            (stepT := Tst) (stepS := Sst)
            (fun st hst => by
              have ⟨h1, h2, h3⟩ := hI st hst
              refine ⟨by convert h2 using 1; cases findPrimeStep st <;> rfl,
                by convert h3 using 1; cases findPrimeStep st <;> rfl, ?_⟩
              cases hst' : findPrimeStep st with
              | inr b => rw [hst'] at h1; exact h1.trans hst.2.2.2.symm
              | inl st' =>
                rw [hst'] at h1
                exact ⟨h1.1, h1.2.1.trans hst.2.2.2.symm, h1.2.2⟩)
            st0 ⟨rfl, le_rfl, hvalid, rfl⟩
        · -- `st0.2 < st0.1`: terminates in 1 step!
          have hgt : st0.2 < st0.1 := by omega
          have heq1 : findPrimeAboveLoop st0.1 st0.2 = 1 := by rw [findPrimeAboveLoop]; simp [hgt]
          have hstep0 : findPrimeStep st0 = .inr 1 := by simp [findPrimeStep, hgt]
          have hEnc : (nat2Enc st0).length + 1 ≤ B := by
            rw [nat2Enc_length]
            have h1 := natEnc_length_mono (show st0.1 ≤ M + 1 by dsimp only [M]; omega)
            have h2 := natEnc_length_mono (show st0.2 ≤ M + 1 by dsimp only [M]; omega)
            dsimp only [B]; omega
          rcases hCstep st0 with ⟨ht, hs, _⟩
          have hsq : Nat.sqrt st0.1 ≤ Nat.sqrt M := Nat.sqrt_le_sqrt (le_max_left _ _)
          have hht : tmFindPrimeStep.timeOf st0 ≤ Cstep * ((Nat.sqrt M + 1) * B ^ 2) :=
            le_trans ht (Nat.mul_le_mul_left Cstep (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hEnc 2)))
          have hhs : tmFindPrimeStep.spaceOf st0 ≤ Cstep * B :=
            le_trans hs (Nat.mul_le_mul_left Cstep hEnc)
          have hcnt : 1 ≤ st0.2 + 1 - st0.1 + 1 := by omega
          have hBsq : B ≤ (Nat.sqrt M + 1) * B ^ 2 :=
            le_trans (by dsimp only [B]; nlinarith) (Nat.le_mul_of_pos_left _ (by omega))
          refine ⟨2 * tmFindPrimeStep.timeOf st0 + 4 * (nat2Enc st0).length + 4 * (natEnc 1).length + 12,
            max (tmFindPrimeStep.spaceOf st0) (max (nat2Enc st0).length (natEnc 1).length), ?_, ?_, ?_⟩
          · rw [natEnc_length_one]
            exact le_trans (show _ ≤ Tst by dsimp only [Tst]; omega) (Nat.le_mul_of_pos_left _ hcnt)
          · rw [natEnc_length_one]
            exact max_le (by dsimp only [Sst]; omega) (max_le (by dsimp only [Sst]; omega) (by dsimp only [Sst, B]; omega))
          · rw [heq1]
            convert LoopTrace.done hstep0 using 1 <;> simp [hstep0])
  let mInit := TM2Spec.pair
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd)
    tmNatShiftL1
  let raw := TM2Spec.comp mInit mLoop
  raw.weaken (fun _ => rfl) raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTSO_tmFindPrimeAbove :
    HasTSO
      (fun m => (m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2)
      (fun m => (natEnc m).length + 1)
      (fun m => (natEnc m).length + 1)
      tmFindPrimeAbove := by
  let Cstep : ℕ := cStepFindPrime
  refine ⟨2000 * Cstep + 10000, fun m => ?_⟩
  have hL : (natEnc (m + 1)).length ≤ (natEnc m).length + 1 := by
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have h1 := natEnc_length_add_le m 1
      have hpos : 1 ≤ (natEnc m).length := by rw [natEnc_length_eq_log2_add_one hm0]; omega
      rw [natEnc_length_one] at h1; omega
  have h2L : (natEnc (2 * m)).length ≤ (natEnc m).length + 1 := by
    have := natEnc_length_add_le m m
    rw [max_self, ← two_mul] at this
    exact this
  have hmaxL : (natEnc (max (m + 1) (2 * m) + 1)).length ≤ (natEnc m).length + 3 := by
    have hle : max (m + 1) (2 * m) + 1 ≤ 2 * m + 2 := by omega
    have h1 := natEnc_length_mono hle
    have h2 := natEnc_length_add_le (2 * m) 2
    have h3 : (natEnc 2).length = 2 := rfl
    rw [h3] at h2; omega
  have houtL : (natEnc (findPrimeAbove m)).length ≤ (natEnc m).length + 2 := by
    have h1 := natEnc_length_mono (findPrimeAbove_le m)
    have h2 := natEnc_length_add_le (2 * m) 1
    rw [natEnc_length_one] at h2; omega
  have hsq : Nat.sqrt (max (m + 1) (2 * m)) ≤ Nat.sqrt (2 * m + 1) :=
    Nat.sqrt_le_sqrt (by omega)
  have hcnt : 2 * m + 1 - (m + 1) + 1 ≤ m + 1 := by omega
  have hB : 3 * (natEnc (max (m + 1) (2 * m) + 1)).length + 4 ≤ 13 * ((natEnc m).length + 1) := by omega
  have hBsq : (3 * (natEnc (max (m + 1) (2 * m) + 1)).length + 4) ^ 2 ≤
      169 * ((natEnc m).length + 1) ^ 2 := by
    calc _ ≤ (13 * ((natEnc m).length + 1)) ^ 2 := Nat.pow_le_pow_left hB 2
      _ = 169 * ((natEnc m).length + 1) ^ 2 := by ring
  have hP_pos : 1 ≤ (m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
  have hL_le_P : (natEnc m).length + 1 ≤ (m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2 := by
    have h1 : (natEnc m).length + 1 ≤ ((natEnc m).length + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ (m + 1) * (Nat.sqrt (2 * m + 1) + 1) := Nat.mul_pos (by omega) (by omega)
    exact le_trans h1 (Nat.le_mul_of_pos_left _ h2)
  refine ⟨?_, ?_, by
    dsimp only
    have hmul : 10000 * ((natEnc m).length + 1) ≤ (2000 * Cstep + 10000) * ((natEnc m).length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega⟩
  · dsimp only [tmFindPrimeAbove, TM2Spec.weaken]
    rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tm2Spec_comp_timeOf, tm2Spec_pair_timeOf,
      tmLoopBounded_timeOf]
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, nat2Enc_length, natEnc_length_one]
    have hadd := tmNatAdd_timeOf_le (m, 1)
    have hsh := tmNatShiftL1_timeOf_le m
    rw [natEnc_length_one] at hadd
    have hprod : (2 * m + 1 - (m + 1) + 1) *
        ((4 * Cstep + 16) * ((Nat.sqrt (max (m + 1) (2 * m)) + 1) *
          (3 * (natEnc (max (m + 1) (2 * m) + 1)).length + 4) ^ 2) + 50) ≤
        (676 * Cstep + 2754) * ((m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) := by
      have h1 : (Nat.sqrt (max (m + 1) (2 * m)) + 1) *
          (3 * (natEnc (max (m + 1) (2 * m) + 1)).length + 4) ^ 2 ≤
          169 * ((Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) := by
        calc _ ≤ (Nat.sqrt (2 * m + 1) + 1) * (169 * ((natEnc m).length + 1) ^ 2) :=
              Nat.mul_le_mul (by omega) hBsq
          _ = 169 * ((Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) := by ring
      have h2 : 1 ≤ (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2 :=
        Nat.mul_pos (by omega) (by positivity)
      have h3 : (4 * Cstep + 16) * ((Nat.sqrt (max (m + 1) (2 * m)) + 1) *
          (3 * (natEnc (max (m + 1) (2 * m) + 1)).length + 4) ^ 2) + 50 ≤
          (676 * Cstep + 2754) * ((Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) := by
        calc _ ≤ (4 * Cstep + 16) * (169 * ((Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2)) +
              50 * ((Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) := by
              have := Nat.mul_le_mul_left (4 * Cstep + 16) h1; omega
          _ = (676 * Cstep + 2754) * ((Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) := by ring
      calc _ ≤ (m + 1) * ((676 * Cstep + 2754) * ((Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2)) :=
            Nat.mul_le_mul hcnt h3
        _ = (676 * Cstep + 2754) * ((m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) := by ring
    change _ ≤ (2000 * Cstep + 10000) * ((m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2)
    have hrem : 4492 * ((m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) ≤
        (648 * Cstep + 4492) * ((m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (2000 * Cstep + 10000) * ((m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) =
        2 * ((676 * Cstep + 2754) * ((m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2)) +
        (648 * Cstep + 4492) * ((m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2) := by ring
    dsimp only [Cstep, findPrimeAbove] at hprod hrem hexp houtL hadd ⊢
    rw [hexp]; omega
  · dsimp only [tmFindPrimeAbove, TM2Spec.weaken]
    refine le_trans (tm2Spec_comp_spaceOf_le _ _ m) ?_
    have hp1 := tm2Spec_pair_spaceOf_le
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd)
      tmNatShiftL1 m
    have hc1 := tm2Spec_comp_spaceOf_le
      (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd m
    have hp2 := tm2Spec_pair_spaceOf_le (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) m
    rw [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf] at hp2
    rw [tmLoopBounded_spaceOf]
    have hadd := tmNatAdd_spaceOf_le (m, 1)
    have hsh := tmNatShiftL1_spaceOf_le m
    simp only [nat2Enc_length, natEnc_length_one] at hp1 hc1 hp2 hadd ⊢
    have hstepS : (4 * Cstep + 16) * (3 * (natEnc (max (m + 1) (2 * m) + 1)).length + 4) + 50 ≤
        (52 * Cstep + 258) * ((natEnc m).length + 1) := by
      calc _ ≤ (4 * Cstep + 16) * (13 * ((natEnc m).length + 1)) + 50 * ((natEnc m).length + 1) := by
            have := Nat.mul_le_mul_left (4 * Cstep + 16) hB; omega
        _ = (52 * Cstep + 258) * ((natEnc m).length + 1) := by ring
    have hremS : 9742 * ((natEnc m).length + 1) ≤ (1948 * Cstep + 9742) * ((natEnc m).length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (2000 * Cstep + 10000) * ((natEnc m).length + 1) =
        (52 * Cstep + 258) * ((natEnc m).length + 1) +
        (1948 * Cstep + 9742) * ((natEnc m).length + 1) := by ring
    dsimp only [Cstep, findPrimeAbove] at hstepS hremS hexp houtL hadd ⊢
    rw [hexp]; omega

/-- `TM2Spec` computing `computePDel T1 U1`. -/
private noncomputable def tmComputePDel : TM2Spec nat2Enc natEnc (fun p => computePDel p.1 p.2) :=
  -- 3 * T1 = 2 * T1 + T1, 4 * T1 = 2 * (2 * T1)
  let m2T := TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatShiftL1
  let m3T := TM2Spec.comp (TM2Spec.pair m2T (TM2Spec.fst natEnc natEnc)) tmNatAdd
  let m4T := TM2Spec.comp m2T tmNatShiftL1
  let mCond1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) m3T) tmNatLe
  let mCond2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) m4T) tmNatLt
  let mMod3 := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 3)) tmNatMod)
      (TM2Spec.const nat2Enc natEnc 0))
    tmNatEq
  let mBranch2 := TM2Spec.cond mMod3 (TM2Spec.const nat2Enc natEnc 3) (TM2Spec.const nat2Enc natEnc 1)
  -- Branch 3: `m = U1 / (2 * T1)`, `p = findPrimeAbove m`, check `p ≠ 0 ∧ U1 % p = 0`
  let mM := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) m2T) tmNatDiv
  let mP := TM2Spec.comp mM tmFindPrimeAbove
  let mPNe0 := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mP (TM2Spec.const nat2Enc natEnc 0)) tmNatEq) tmBoolNot
  let mModP := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) mP) tmNatMod)
    (TM2Spec.const nat2Enc natEnc 0)) tmNatEq
  let mBranch3 := TM2Spec.cond mPNe0
    (TM2Spec.cond mModP mP (TM2Spec.const nat2Enc natEnc 1))
    (TM2Spec.const nat2Enc natEnc 1)
  let raw := TM2Spec.cond mCond1 (TM2Spec.const nat2Enc natEnc 1)
    (TM2Spec.cond mCond2 mBranch2 mBranch3)
  raw.weaken (fun p => by
    have h3 : 2 * p.1 + p.1 = 3 * p.1 := by ring
    have h4 : 2 * (2 * p.1) = 4 * p.1 := by ring
    change (if decide (p.2 ≤ 2 * p.1 + p.1) then 1
      else if decide (p.2 < 2 * (2 * p.1)) then (if decide (p.2 % 3 = 0) then 3 else 1)
      else if !decide (findPrimeAbove (p.2 / (2 * p.1)) = 0) then
        (if decide (p.2 % findPrimeAbove (p.2 / (2 * p.1)) = 0) then findPrimeAbove (p.2 / (2 * p.1)) else 1)
      else 1) = computePDel p.1 p.2
    rw [h3, h4]
    unfold computePDel
    by_cases h1 : p.2 ≤ 3 * p.1
    · simp [h1]
    · by_cases h2 : p.2 < 4 * p.1
      · simp [h1, h2]
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hp0 : findPrimeAbove (p.2 / (2 * p.1)) = 0
        · simp [hp0]
        · by_cases hmod : p.2 % findPrimeAbove (p.2 / (2 * p.1)) = 0 <;> simp [hp0, hmod])
    raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTSO_tmComputePDel :
    HasTSO
      (fun p => (p.2 / (2 * p.1) + 1) ^ 2 * ((nat2Enc p).length + 1) ^ 2)
      (fun p => (nat2Enc p).length + 1)
      (fun p => (nat2Enc p).length + 1)
      tmComputePDel := by
  set T : ℕ × ℕ → ℕ := fun p => (p.2 / (2 * p.1) + 1) ^ 2 * ((nat2Enc p).length + 1) ^ 2
  set S : ℕ × ℕ → ℕ := fun p => (nat2Enc p).length + 1
  have hV : ValidTSO nat2Enc T S S := fun p => ⟨le_rfl, le_rfl, by
    dsimp only [T, S]
    have h1 : (nat2Enc p).length + 1 ≤ ((nat2Enc p).length + 1) ^ 2 := by nlinarith
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by positivity))⟩
  have hsq : ∀ p, (S p) ^ 2 ≤ T p := fun p => by
    dsimp only [T, S]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hFst : HasTSO T S S (TM2Spec.fst natEnc natEnc) := hasTSO_of_isLin hV (isLinO_fst _ _)
  have hSnd : HasTSO T S S (TM2Spec.snd natEnc natEnc) := hasTSO_of_isLin hV (isLinO_snd _ _)
  have h2T := hasTSO_comp_lin hV hFst isLinO_natShiftL1
  have h3T := hasTSO_comp_lin hV (hasTSO_pair hV h2T hFst) isLinO_natAdd
  have h4T := hasTSO_comp_lin hV h2T isLinO_natShiftL1
  have hCond1 := hasTSO_comp_lin hV (hasTSO_pair hV hSnd h3T) isLinO_natLe
  have hCond2 := hasTSO_comp_lin hV (hasTSO_pair hV hSnd h4T) isLinO_natLt
  have hMod3 := hasTSO_comp_lin hV
    (hasTSO_pair hV (hasTSO_comp_quad hV hsq (hasTSO_pair hV hSnd (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 3))) hasTSO_natMod)
      (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 0))) isLinO_natEq
  have hBranch2 := hasTSO_cond hV hMod3 (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 3))
    (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 1))
  have hM := hasTSO_comp_quad hV hsq (hasTSO_pair hV hSnd h2T) hasTSO_natDiv
  have hP : HasTSO T S S (TM2Spec.comp
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc)
        (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatShiftL1)) tmNatDiv)
      tmFindPrimeAbove) := by
    refine hasTSO_comp_gen hV 4 ?_ ?_ ?_ hM hasTSO_tmFindPrimeAbove
    · intro p
      set m := p.2 / (2 * p.1)
      have hmL : (natEnc m).length ≤ (natEnc p.2).length := natEnc_length_div_le p.2 (2 * p.1)
      have hsq_le : Nat.sqrt (2 * m + 1) + 1 ≤ 2 * (m + 1) := by
        have h1 : Nat.sqrt (2 * m + 1) ≤ 2 * m + 1 := Nat.sqrt_le_self _
        omega
      have hlen_le : (natEnc m).length + 1 ≤ (nat2Enc p).length + 1 := by rw [nat2Enc_length]; omega
      dsimp only [T]
      calc (m + 1) * (Nat.sqrt (2 * m + 1) + 1) * ((natEnc m).length + 1) ^ 2
          ≤ (m + 1) * (2 * (m + 1)) * ((nat2Enc p).length + 1) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq_le) (Nat.pow_le_pow_left hlen_le 2)
        _ = 2 * ((m + 1) ^ 2 * ((nat2Enc p).length + 1) ^ 2) := by ring
        _ ≤ 4 * ((m + 1) ^ 2 * ((nat2Enc p).length + 1) ^ 2) := by omega
    · intro p
      have hmL : (natEnc (p.2 / (2 * p.1))).length ≤ (natEnc p.2).length := natEnc_length_div_le _ _
      dsimp only [S]; rw [nat2Enc_length]; omega
    · intro p
      have hmL : (natEnc (p.2 / (2 * p.1))).length ≤ (natEnc p.2).length := natEnc_length_div_le _ _
      dsimp only [S]; rw [nat2Enc_length]; omega
  have hPNe0 := hasTSO_comp_lin hV (hasTSO_comp_lin hV
    (hasTSO_pair hV hP (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 0))) isLinO_natEq) isLinO_boolNot
  have hModP := hasTSO_comp_lin hV
    (hasTSO_pair hV (hasTSO_comp_quad hV hsq (hasTSO_pair hV hSnd hP) hasTSO_natMod)
      (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 0))) isLinO_natEq
  have hBranch3 := hasTSO_cond hV hPNe0
    (hasTSO_cond hV hModP hP (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 1)))
    (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 1))
  unfold tmComputePDel
  exact hasTSO_weaken _ (hasTSO_cond hV hCond1 (hasTSO_of_isLin hV (isLinO_const nat2Enc natEnc 1))
    (hasTSO_cond hV hCond2 hBranch2 hBranch3))

/-- `TM2Spec` computing `rhoBounded u lim = rhoBoundedLoop 1 3 u lim` in
`O((lim + 1) * (mulTimeBound M (O(|u| + |lim|)) + (|u| + |lim| + 1)^2))` time and
`O(mulTimeBound M (O(|u| + |lim|)) * maxPushCount M.tm + |u| + |lim| + 1)` space. -/
private def rhoStep (st : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ ℕ :=
  -- st = ((acc, d), (rem, lim))
  if st.2.1 ≤ 1 then .inr st.1.1
  else if st.2.2 < st.1.2 then .inr st.1.1
  else if st.1.2 < 3 then .inr st.1.1
  else if st.2.1 % st.1.2 = 0 then
    .inl ((st.1.1 * ((st.1.2 + 1) / 2), st.1.2 + 2), (st.2.1 / st.1.2, st.2.2))
  else
    .inl ((st.1.1, st.1.2 + 2), (st.2.1, st.2.2))

private noncomputable def tmRhoStep
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) rhoStep :=
  let mAcc := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mD := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mRem := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mLim := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mRemLe1 := TM2Spec.comp (TM2Spec.pair mRem (TM2Spec.const nat4Enc natEnc 1)) tmNatLe
  let mLimLtD := TM2Spec.comp (TM2Spec.pair mLim mD) tmNatLt
  let mDLt3 := TM2Spec.comp (TM2Spec.pair mD (TM2Spec.const nat4Enc natEnc 3)) tmNatLt
  let mDone := TM2Spec.comp mAcc (tmInr nat4Enc natEnc)
  let mDivTest := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mRem mD) tmNatMod)
    (TM2Spec.const nat4Enc natEnc 0)) tmNatEq
  let mD2 := TM2Spec.comp (TM2Spec.pair mD (TM2Spec.const nat4Enc natEnc 2)) tmNatAdd
  let mHalf := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mD (TM2Spec.const nat4Enc natEnc 1)) tmNatAdd) tmNatShiftR1
  let mAcc' := TM2Spec.comp (TM2Spec.pair mAcc mHalf) (tmNatMul M)
  let mRem' := TM2Spec.comp (TM2Spec.pair mRem mD) tmNatDiv
  let mYes := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mAcc' mD2) (TM2Spec.pair mRem' mLim)) (tmInl nat4Enc natEnc)
  let mNo := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mAcc mD2) (TM2Spec.pair mRem mLim)) (tmInl nat4Enc natEnc)
  let raw := TM2Spec.cond mRemLe1 mDone
    (TM2Spec.cond mLimLtD mDone (TM2Spec.cond mDLt3 mDone (TM2Spec.cond mDivTest mYes mNo)))
  raw.weaken (fun st => by
    change (if decide (st.2.1 ≤ 1) then .inr st.1.1
      else if decide (st.2.2 < st.1.2) then .inr st.1.1
      else if decide (st.1.2 < 3) then .inr st.1.1
      else if decide (st.2.1 % st.1.2 = 0) then
        .inl ((st.1.1 * ((st.1.2 + 1) / 2), st.1.2 + 2), (st.2.1 / st.1.2, st.2.2))
      else .inl ((st.1.1, st.1.2 + 2), (st.2.1, st.2.2))) = rhoStep st
    unfold rhoStep
    by_cases h1 : st.2.1 ≤ 1
    · simp [h1]
    · by_cases h2 : st.2.2 < st.1.2
      · simp [h1, h2]
      · by_cases h3 : st.1.2 < 3
        · simp [h1, h2, h3]
        · by_cases h4 : st.2.1 % st.1.2 = 0 <;> simp [h1, h2, h3, h4])
    raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTSO_tmRhoStep
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSO
      (fun st => mulTimeBound M ((nat4Enc st).length + 2) + ((nat4Enc st).length + 1) ^ 2)
      (fun st => mulTimeBound M ((nat4Enc st).length + 2) * maxPushCount M.tm + (nat4Enc st).length + 1)
      (fun st => (nat4Enc st).length + 1)
      (tmRhoStep M) := by
  set T : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun st =>
    mulTimeBound M ((nat4Enc st).length + 2) + ((nat4Enc st).length + 1) ^ 2
  set S : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun st =>
    mulTimeBound M ((nat4Enc st).length + 2) * maxPushCount M.tm + (nat4Enc st).length + 1
  set O : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun st => (nat4Enc st).length + 1
  have hV : ValidTSO nat4Enc T S O := fun st =>
    ⟨le_rfl, by dsimp only [S, O]; omega, by dsimp only [T, O]; nlinarith⟩
  have hsq : ∀ st, (O st) ^ 2 ≤ T st := fun st => by dsimp only [T, O]; omega
  have hInl : IsLinO (tmInl nat4Enc natEnc) :=
    ⟨10, fun p => by
      dsimp only
      have ht := tmInl_timeOf_le nat4Enc natEnc p
      have hs := tmInl_spaceOf_le nat4Enc natEnc p
      exact ⟨by omega, by omega, by simp [sumBitEnc]⟩⟩
  have hInr : IsLinO (tmInr nat4Enc natEnc) :=
    ⟨10, fun n => by
      dsimp only
      have ht := tmInr_timeOf_le nat4Enc natEnc n
      have hs := tmInr_spaceOf_le nat4Enc natEnc n
      exact ⟨by omega, by omega, by simp [sumBitEnc]⟩⟩
  have hAcc := hasTSO_comp_lin hV (hasTSO_of_isLin hV (isLinO_fst nat2Enc nat2Enc)) (isLinO_fst natEnc natEnc)
  have hD := hasTSO_comp_lin hV (hasTSO_of_isLin hV (isLinO_fst nat2Enc nat2Enc)) (isLinO_snd natEnc natEnc)
  have hRem := hasTSO_comp_lin hV (hasTSO_of_isLin hV (isLinO_snd nat2Enc nat2Enc)) (isLinO_fst natEnc natEnc)
  have hLim := hasTSO_comp_lin hV (hasTSO_of_isLin hV (isLinO_snd nat2Enc nat2Enc)) (isLinO_snd natEnc natEnc)
  have hRemLe1 := hasTSO_comp_lin hV (hasTSO_pair hV hRem (hasTSO_of_isLin hV (isLinO_const nat4Enc natEnc 1))) isLinO_natLe
  have hLimLtD := hasTSO_comp_lin hV (hasTSO_pair hV hLim hD) isLinO_natLt
  have hDLt3 := hasTSO_comp_lin hV (hasTSO_pair hV hD (hasTSO_of_isLin hV (isLinO_const nat4Enc natEnc 3))) isLinO_natLt
  have hDone := hasTSO_comp_lin hV hAcc hInr
  have hDivTest := hasTSO_comp_lin hV (hasTSO_pair hV
    (hasTSO_comp_quad hV hsq (hasTSO_pair hV hRem hD) hasTSO_natMod)
    (hasTSO_of_isLin hV (isLinO_const nat4Enc natEnc 0))) isLinO_natEq
  have hD2 := hasTSO_comp_lin hV (hasTSO_pair hV hD (hasTSO_of_isLin hV (isLinO_const nat4Enc natEnc 2))) isLinO_natAdd
  have hHalf := hasTSO_comp_lin hV (hasTSO_comp_lin hV
    (hasTSO_pair hV hD (hasTSO_of_isLin hV (isLinO_const nat4Enc natEnc 1))) isLinO_natAdd) isLinO_natShiftR1
  have hAcc' := hasTSO_mul_at (M := M) hV
    (Bmul := fun st => (nat4Enc st).length + 2)
    (fun st => by
      dsimp only
      have h1 : (natEnc ((st.1.2 + 1) / 2)).length ≤ (natEnc st.1.2).length + 1 := by
        by_cases h0 : st.1.2 = 0
        · rw [h0]; decide
        · have hdiv := natEnc_length_div_le (st.1.2 + 1) 2
          have hadd := natEnc_length_add_le st.1.2 1
          have hpos : 1 ≤ (natEnc st.1.2).length := by rw [natEnc_length_eq_log2_add_one h0]; omega
          rw [natEnc_length_one] at hadd; omega
      have h4 : (nat4Enc st).length = 4 * (natEnc st.1.1).length + 2 * (natEnc st.1.2).length +
          2 * (natEnc st.2.1).length + (natEnc st.2.2).length + 8 := by
        simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega
      omega)
    (fun st => by dsimp only [T]; omega)
    (fun st => by dsimp only [S]; omega)
    hAcc hHalf
  have hRem' := hasTSO_comp_quad hV hsq (hasTSO_pair hV hRem hD) hasTSO_natDiv
  have hYes := hasTSO_comp_lin hV (hasTSO_pair hV (hasTSO_pair hV hAcc' hD2) (hasTSO_pair hV hRem' hLim)) hInl
  have hNo := hasTSO_comp_lin hV (hasTSO_pair hV (hasTSO_pair hV hAcc hD2) (hasTSO_pair hV hRem hLim)) hInl
  unfold tmRhoStep
  exact hasTSO_weaken _ (hasTSO_cond hV hRemLe1 hDone
    (hasTSO_cond hV hLimLtD hDone (hasTSO_cond hV hDLt3 hDone (hasTSO_cond hV hDivTest hYes hNo))))

private noncomputable def cStepRho
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) : ℕ :=
  Classical.choose (hasTSO_tmRhoStep M)

private noncomputable def tmRhoBounded
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat2Enc natEnc (fun p => rhoBounded p.1 p.2) :=
  let Cstep : ℕ := cStepRho M
  have hCstep := Classical.choose_spec (hasTSO_tmRhoStep M)
  let mLoop : TM2Spec nat4Enc natEnc (fun st => rhoBoundedLoop st.1.1 st.1.2 st.2.1 st.2.2) :=
    tmLoopBounded (fun st : (ℕ × ℕ) × (ℕ × ℕ) => rhoBoundedLoop st.1.1 st.1.2 st.2.1 st.2.2) (tmRhoStep M)
      (fun st => (st.2.2 + 1 - st.1.2 + 1) *
        ((4 * Cstep + 16) * (mulTimeBound M (8 * ((natEnc (max 1 st.1.1 * max 1 st.2.1)).length + (natEnc (max st.1.2 st.2.2 + 2)).length) + 20) +
          (8 * ((natEnc (max 1 st.1.1 * max 1 st.2.1)).length + (natEnc (max st.1.2 st.2.2 + 2)).length) + 20) ^ 2) + 80))
      (fun st => (4 * Cstep + 16) * (mulTimeBound M (8 * ((natEnc (max 1 st.1.1 * max 1 st.2.1)).length + (natEnc (max st.1.2 st.2.2 + 2)).length) + 20) *
          maxPushCount M.tm + (8 * ((natEnc (max 1 st.1.1 * max 1 st.2.1)).length + (natEnc (max st.1.2 st.2.2 + 2)).length) + 20)) + 80)
      (fun st0 => by
        set P0 := max 1 st0.1.1 * max 1 st0.2.1
        set D0 := max st0.1.2 st0.2.2 + 2
        set B := 8 * ((natEnc P0).length + (natEnc D0).length) + 20
        set Tst := (4 * Cstep + 16) * (mulTimeBound M B + B ^ 2) + 80
        set Sst := (4 * Cstep + 16) * (mulTimeBound M B * maxPushCount M.tm + B) + 80
        have hTst_exp : (4 * Cstep + 16) * (mulTimeBound M B + B ^ 2) =
            4 * (Cstep * (mulTimeBound M B + B ^ 2)) + 16 * (mulTimeBound M B + B ^ 2) := by ring
        have hSst_exp : (4 * Cstep + 16) * (mulTimeBound M B * maxPushCount M.tm + B) =
            4 * (Cstep * (mulTimeBound M B * maxPushCount M.tm + B)) +
            16 * (mulTimeBound M B * maxPushCount M.tm + B) := by ring
        have hB4 : ∀ st : (ℕ × ℕ) × (ℕ × ℕ),
            st.1.1 ≤ P0 → st.2.1 ≤ P0 → st.1.2 ≤ D0 → st.2.2 ≤ D0 →
            (nat4Enc st).length + 2 ≤ B := by
          intro st h1 h2 h3 h4
          have h4eq : (nat4Enc st).length = 4 * (natEnc st.1.1).length + 2 * (natEnc st.1.2).length +
              2 * (natEnc st.2.1).length + (natEnc st.2.2).length + 8 := by
            simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega
          have := natEnc_length_mono h1; have := natEnc_length_mono h2
          have := natEnc_length_mono h3; have := natEnc_length_mono h4
          dsimp only [B]; omega
        by_cases hstop0 : st0.2.1 ≤ 1 ∨ st0.2.2 < st0.1.2 ∨ st0.1.2 < 3
        · -- Immediate 1-step halt!
          have heq : rhoBoundedLoop st0.1.1 st0.1.2 st0.2.1 st0.2.2 = st0.1.1 := by
            rw [rhoBoundedLoop]; simp [hstop0]
          have hstep0 : rhoStep st0 = .inr st0.1.1 := by
            unfold rhoStep
            rcases hstop0 with h1 | h2 | h3
            · simp [h1]
            · by_cases h1 : st0.2.1 ≤ 1 <;> simp [h1, h2]
            · by_cases h1 : st0.2.1 ≤ 1
              · simp [h1]
              · by_cases h2 : st0.2.2 < st0.1.2 <;> simp [h1, h2, h3]
          have ha_le : st0.1.1 ≤ P0 :=
            le_trans (le_max_right 1 _) (Nat.le_mul_of_pos_right _ (by omega))
          have hr_le : st0.2.1 ≤ P0 :=
            le_trans (le_max_right 1 _) (Nat.le_mul_of_pos_left _ (by omega))
          have hEnc : (nat4Enc st0).length + 2 ≤ B :=
            hB4 st0 ha_le hr_le (by dsimp only [D0]; omega) (by dsimp only [D0]; omega)
          rcases hCstep st0 with ⟨ht, hs, _⟩
          dsimp only at ht hs
          have hmb := mulTimeBound_mono M hEnc
          have hBsq : ((nat4Enc st0).length + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have hht : (tmRhoStep M).timeOf st0 ≤ Cstep * (mulTimeBound M B + B ^ 2) :=
            le_trans ht (Nat.mul_le_mul_left Cstep (by omega))
          have hhs : (tmRhoStep M).spaceOf st0 ≤ Cstep * (mulTimeBound M B * maxPushCount M.tm + B) :=
            le_trans hs (Nat.mul_le_mul_left Cstep (by
              have := Nat.mul_le_mul_right (maxPushCount M.tm) hmb; omega))
          have haL : (natEnc st0.1.1).length ≤ B := by
            have := natEnc_length_mono ha_le; dsimp only [B]; omega
          have hB_le_sq : B ≤ B ^ 2 := by dsimp only [B]; nlinarith
          refine ⟨2 * (tmRhoStep M).timeOf st0 + 4 * (nat4Enc st0).length + 4 * (natEnc st0.1.1).length + 12,
            max ((tmRhoStep M).spaceOf st0) (max (nat4Enc st0).length (natEnc st0.1.1).length), ?_, ?_, ?_⟩
          · exact le_trans (show _ ≤ Tst by dsimp only [Tst]; omega) (Nat.le_mul_of_pos_left _ (by omega))
          · exact max_le (by dsimp only [Sst]; omega) (max_le (by dsimp only [Sst]; omega) (by dsimp only [Sst]; omega))
          · rw [heq]
            convert LoopTrace.done hstep0 using 1 <;> simp [hstep0]
        · push Not at hstop0
          rcases hstop0 with ⟨_, hdlim, hd3⟩
          have hI : ∀ st : (ℕ × ℕ) × (ℕ × ℕ),
              st.2.2 = st0.2.2 ∧ 3 ≤ st.1.2 ∧ st.1.2 ≤ st0.2.2 + 2 ∧
              st.1.1 * max 1 st.2.1 ≤ P0 ∧ st.2.1 ≤ st0.2.1 ∧
              rhoBoundedLoop st.1.1 st.1.2 st.2.1 st.2.2 = rhoBoundedLoop st0.1.1 st0.1.2 st0.2.1 st0.2.2 →
              (match rhoStep st with
                | .inr b => b = rhoBoundedLoop st0.1.1 st0.1.2 st0.2.1 st0.2.2
                | .inl st' => (st'.2.2 = st0.2.2 ∧ 3 ≤ st'.1.2 ∧ st'.1.2 ≤ st0.2.2 + 2 ∧
                    st'.1.1 * max 1 st'.2.1 ≤ P0 ∧ st'.2.1 ≤ st0.2.1 ∧
                    rhoBoundedLoop st'.1.1 st'.1.2 st'.2.1 st'.2.2 = rhoBoundedLoop st0.1.1 st0.1.2 st0.2.1 st0.2.2) ∧
                    rhoBoundedLoop st'.1.1 st'.1.2 st'.2.1 st'.2.2 = rhoBoundedLoop st0.1.1 st0.1.2 st0.2.1 st0.2.2 ∧
                    (st'.2.2 + 1 - st'.1.2) < (st.2.2 + 1 - st.1.2)) ∧
              2 * (tmRhoStep M).timeOf st + 4 * (nat4Enc st).length +
                4 * (match rhoStep st with | .inl st' => (nat4Enc st').length | .inr b => (natEnc b).length) + 12 ≤ Tst ∧
              max ((tmRhoStep M).spaceOf st) (max (nat4Enc st).length
                (match rhoStep st with | .inl st' => (nat4Enc st').length | .inr b => (natEnc b).length)) ≤ Sst := by
            intro st ⟨hlim, hst_d3, hst_dlim, hprod, hrem_le, hinv⟩
            have hst_a_le : st.1.1 ≤ P0 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hprod
            have hst_r_le : st.2.1 ≤ P0 :=
              le_trans hrem_le (le_trans (le_max_right 1 _) (Nat.le_mul_of_pos_left _ (by omega)))
            have hEnc : (nat4Enc st).length + 2 ≤ B :=
              hB4 st hst_a_le hst_r_le (by dsimp only [D0]; omega) (by dsimp only [D0]; omega)
            rcases hCstep st with ⟨ht, hs, _⟩
            dsimp only at ht hs
            have hmb := mulTimeBound_mono M hEnc
            have hBsq : ((nat4Enc st).length + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have hht : (tmRhoStep M).timeOf st ≤ Cstep * (mulTimeBound M B + B ^ 2) :=
              le_trans ht (Nat.mul_le_mul_left Cstep (by omega))
            have hhs : (tmRhoStep M).spaceOf st ≤ Cstep * (mulTimeBound M B * maxPushCount M.tm + B) := by
              have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hmb
              exact le_trans hs (Nat.mul_le_mul_left Cstep (by omega))
            have hB_le_sq : B ≤ B ^ 2 := by dsimp only [B]; nlinarith
            have hnot3 : ¬ (st.1.2 < 3) := by omega
            by_cases h1 : st.2.1 ≤ 1
            · have heq : rhoBoundedLoop st.1.1 st.1.2 st.2.1 st.2.2 = st.1.1 := by
                rw [rhoBoundedLoop]; simp [h1]
              simp only [rhoStep, h1, ↓reduceIte]
              have haL : (natEnc st.1.1).length ≤ B := by
                have := natEnc_length_mono hst_a_le; dsimp only [B]; omega
              refine ⟨by rw [← hinv, heq], by dsimp only [Tst]; omega,
                max_le (by dsimp only [Sst]; omega) (max_le (by dsimp only [Sst]; omega) (by dsimp only [Sst]; omega))⟩
            · by_cases h2 : st.2.2 < st.1.2
              · have heq : rhoBoundedLoop st.1.1 st.1.2 st.2.1 st.2.2 = st.1.1 := by
                  rw [rhoBoundedLoop]; simp [h1, h2]
                simp only [rhoStep, h1, h2, ↓reduceIte]
                have haL : (natEnc st.1.1).length ≤ B := by
                  have := natEnc_length_mono hst_a_le; dsimp only [B]; omega
                refine ⟨by rw [← hinv, heq], by dsimp only [Tst]; omega,
                  max_le (by dsimp only [Sst]; omega) (max_le (by dsimp only [Sst]; omega) (by dsimp only [Sst]; omega))⟩
              · by_cases h3 : st.2.1 % st.1.2 = 0
                · have heq : rhoBoundedLoop st.1.1 st.1.2 st.2.1 st.2.2 =
                      rhoBoundedLoop (st.1.1 * ((st.1.2 + 1) / 2)) (st.1.2 + 2) (st.2.1 / st.1.2) st.2.2 := by
                    rw [rhoBoundedLoop]; simp [h1, h2, hnot3, h3]
                  simp only [rhoStep, h1, h2, hnot3, h3, ↓reduceIte]
                  have hdv : st.1.2 ∣ st.2.1 := Nat.dvd_of_mod_eq_zero h3
                  have hdiv_pos : 1 ≤ st.2.1 / st.1.2 := by
                    have hle : st.1.2 ≤ st.2.1 := Nat.le_of_dvd (by omega) hdv
                    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
                  have hprod' : (st.1.1 * ((st.1.2 + 1) / 2)) * max 1 (st.2.1 / st.1.2) ≤ P0 := by
                    rw [max_eq_right hdiv_pos]
                    have hhd : (st.1.2 + 1) / 2 ≤ st.1.2 := by omega
                    have hmax_r : max 1 st.2.1 = st.2.1 := max_eq_right (by omega)
                    rw [hmax_r] at hprod
                    calc st.1.1 * ((st.1.2 + 1) / 2) * (st.2.1 / st.1.2)
                        = st.1.1 * (((st.1.2 + 1) / 2) * (st.2.1 / st.1.2)) := by ring
                      _ ≤ st.1.1 * (st.1.2 * (st.2.1 / st.1.2)) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hhd)
                      _ = st.1.1 * st.2.1 := by rw [Nat.mul_div_cancel' hdv]
                      _ ≤ P0 := hprod
                  have ha'_le : st.1.1 * ((st.1.2 + 1) / 2) ≤ P0 :=
                    le_trans (Nat.le_mul_of_pos_right _ (by omega)) hprod'
                  have hr'_le : st.2.1 / st.1.2 ≤ st0.2.1 := le_trans (Nat.div_le_self _ _) hrem_le
                  have hnextL : (nat4Enc ((st.1.1 * ((st.1.2 + 1) / 2), st.1.2 + 2), (st.2.1 / st.1.2, st.2.2))).length ≤ B := by
                    have := hB4 ((st.1.1 * ((st.1.2 + 1) / 2), st.1.2 + 2), (st.2.1 / st.1.2, st.2.2))
                      ha'_le (le_trans hr'_le (le_trans (le_max_right 1 _) (Nat.le_mul_of_pos_left _ (by omega))))
                      (by dsimp only [D0]; omega) (by dsimp only [D0]; omega)
                    omega
                  refine ⟨⟨⟨hlim, by omega, by omega, hprod', hr'_le, by rw [← hinv, heq]⟩, by rw [← hinv, heq], by omega⟩,
                    by dsimp only [Tst]; omega,
                    max_le (by dsimp only [Sst]; omega) (max_le (by dsimp only [Sst]; omega) (by dsimp only [Sst]; omega))⟩
                · have heq : rhoBoundedLoop st.1.1 st.1.2 st.2.1 st.2.2 =
                      rhoBoundedLoop st.1.1 (st.1.2 + 2) st.2.1 st.2.2 := by
                    rw [rhoBoundedLoop]; simp [h1, h2, hnot3, h3]
                  simp only [rhoStep, h1, h2, hnot3, h3, ↓reduceIte]
                  have hnextL : (nat4Enc ((st.1.1, st.1.2 + 2), (st.2.1, st.2.2))).length ≤ B := by
                    have := hB4 ((st.1.1, st.1.2 + 2), (st.2.1, st.2.2))
                      hst_a_le hst_r_le (by dsimp only [D0]; omega) (by dsimp only [D0]; omega)
                    omega
                  refine ⟨⟨⟨hlim, by omega, by omega, hprod, hrem_le, by rw [← hinv, heq]⟩, by rw [← hinv, heq], by omega⟩,
                    by dsimp only [Tst]; omega,
                    max_le (by dsimp only [Sst]; omega) (max_le (by dsimp only [Sst]; omega) (by dsimp only [Sst]; omega))⟩
          have hinit_prod : st0.1.1 * max 1 st0.2.1 ≤ P0 :=
            Nat.mul_le_mul_right _ (le_max_right 1 _)
          exact loopTrace_of_measure
            (I := fun st : (ℕ × ℕ) × (ℕ × ℕ) =>
              st.2.2 = st0.2.2 ∧ 3 ≤ st.1.2 ∧ st.1.2 ≤ st0.2.2 + 2 ∧
              st.1.1 * max 1 st.2.1 ≤ P0 ∧ st.2.1 ≤ st0.2.1 ∧
              rhoBoundedLoop st.1.1 st.1.2 st.2.1 st.2.2 = rhoBoundedLoop st0.1.1 st0.1.2 st0.2.1 st0.2.2)
            (Φ := fun st => st.2.2 + 1 - st.1.2)
            (final := fun st => rhoBoundedLoop st.1.1 st.1.2 st.2.1 st.2.2)
            (stepT := Tst) (stepS := Sst)
            (fun st hst => by
              have ⟨h1, h2, h3⟩ := hI st hst
              refine ⟨by convert h2 using 1; cases rhoStep st <;> rfl,
                by convert h3 using 1; cases rhoStep st <;> rfl, ?_⟩
              cases hst' : rhoStep st with
              | inr b => rw [hst'] at h1; exact h1.trans hst.2.2.2.2.2.symm
              | inl st' =>
                rw [hst'] at h1
                exact ⟨h1.1, h1.2.1.trans hst.2.2.2.2.2.symm, h1.2.2⟩)
            st0 ⟨rfl, hd3, by omega, hinit_prod, le_rfl, rfl⟩)
  let raw := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc nat2Enc (1, 3)) (TM2Spec.id nat2Enc)) mLoop
  raw.weaken (fun _ => rfl) raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-! ## Section 6: Full `tmComputeSieveParams` Assembly and Flat Complexity Bounds -/

/-- Convenience bit-length bound for `approxLog x`: `approxLog x ≤ (natEnc x).length + 2`. -/
private lemma approxLog_le_bitlen_add_two (x : ℕ) : approxLog x ≤ (natEnc x).length + 2 := by
  unfold approxLog
  have hlog : Nat.log 2 x ≤ (natEnc x).length := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [natEnc_length_eq_log2_add_one hx]; omega
  omega

/-- Elementary quadratic-log bound: `(Nat.log 2 m + 3) ^ 2 ≤ 4 * m + 16` for all `m : ℕ`. -/
private lemma log2_add_three_sq_le (m : ℕ) : (Nat.log 2 m + 3) ^ 2 ≤ 4 * m + 16 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
    have hind : ∀ k : ℕ, (k + 3) ^ 2 ≤ 4 * 2 ^ k + 16 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        cases k with
        | zero => decide
        | succ k' =>
          cases k' with
          | zero => decide
          | succ k'' =>
            have h1 : 2 ^ (k'' + 3) = 2 * 2 ^ (k'' + 2) := by rw [pow_succ]; ring
            have h2 : 2 * k'' + 11 ≤ 4 * 2 ^ (k'' + 2) := by
              clear ih h1
              induction k'' with
              | zero => decide
              | succ j ihj =>
                rw [pow_succ]; omega
            nlinarith
    have h1 := hind (Nat.log 2 m)
    omega

/-- Uniform linear-in-`|N|` bound on `30 * N2hat * N3hat`: `≤ 120 * ((natEnc N).length + 1) + 600`. -/
private lemma exponent_W3_le (N : ℕ) :
    30 * approxLog (approxLog N) * approxLog (approxLog (approxLog N)) ≤
      120 * ((natEnc N).length + 1) + 600 := by
  set N1 := approxLog N
  have hN1 : N1 ≤ (natEnc N).length + 2 := approxLog_le_bitlen_add_two N
  have hN2 : approxLog N1 ≤ Nat.log 2 N1 + 2 := by unfold approxLog; omega
  have hN3 : approxLog (approxLog N1) ≤ Nat.log 2 N1 + 3 := by
    have h1 : approxLog (approxLog N1) ≤ Nat.log 2 (approxLog N1) + 2 := by unfold approxLog; omega
    have h2 : Nat.log 2 (approxLog N1) ≤ Nat.log 2 N1 + 1 := by
      by_cases h0 : N1 = 0
      · unfold N1 approxLog at h0; omega
      · have hle : approxLog N1 ≤ N1 * 2 := by
          have := Nat.log_le_self 2 N1; unfold approxLog; omega
        have := Nat.log_mono_right (b := 2) hle
        rw [Nat.log_mul_base (by decide) h0] at this
        omega
    omega
  have hsq := log2_add_three_sq_le N1
  have hprod : approxLog N1 * approxLog (approxLog N1) ≤ (Nat.log 2 N1 + 3) ^ 2 := by
    nlinarith
  nlinarith

/-- Uniform `O(L)` bit-length bounds on every intermediate quantity of `computeSieveParams N`,
where `L := (natEnc N).length + 1`. -/
private lemma param_bitlens_le (N : ℕ) :
    let L := (natEnc N).length + 1
    let N1 := approxLog N
    let N2 := approxLog N1
    let N3 := approxLog N2
    let T1 := N1 / 2000 + 1
    let U1 := oddPrimorialAbove T1
    let pDel := computePDel T1 U1
    let W1 := U1 / pDel
    let B2T := max T1 (N1 ^ (2 * cParam + 11) * pDel)
    let U2 := oddPrimorialAbove B2T
    let W2 := U2 / pDel
    let B3T := max B2T (2 ^ (30 * N2 * N3))
    let W3 := oddPrimorialAbove B3T
    (natEnc N1).length ≤ 2 * L ∧
    (natEnc N2).length ≤ 4 * L ∧
    (natEnc N3).length ≤ 6 * L ∧
    (natEnc T1).length ≤ 2 * L ∧
    (natEnc U1).length ≤ 8 * L ∧
    (natEnc pDel).length ≤ 8 * L ∧
    (natEnc W1).length ≤ 8 * L ∧
    (natEnc B2T).length ≤ 200 * L ∧
    (natEnc U2).length ≤ 410 * L ∧
    (natEnc W2).length ≤ 410 * L ∧
    (natEnc B3T).length ≤ 750 * L ∧
    (natEnc W3).length ≤ 1510 * L ∧
    U1 / (2 * T1) ≤ 2 * L + 6 ∧
    2 * T1 + 2 ≤ 2 * L + 6 ∧
    W1 ≤ 28 * L ^ 2 := by
  set L := (natEnc N).length + 1
  have hL1 : 1 ≤ L := by omega
  set N1 := approxLog N
  set N2 := approxLog N1
  set N3 := approxLog N2
  set T1 := N1 / 2000 + 1
  set U1 := oddPrimorialAbove T1
  set pDel := computePDel T1 U1
  set W1 := U1 / pDel
  set B2T := max T1 (N1 ^ (2 * cParam + 11) * pDel)
  set U2 := oddPrimorialAbove B2T
  set W2 := U2 / pDel
  set B3T := max B2T (2 ^ (30 * N2 * N3))
  set W3 := oddPrimorialAbove B3T
  have hN1_val : N1 ≤ L + 1 := by dsimp only [N1, L]; exact approxLog_le_bitlen_add_two N
  have hN1L : (natEnc N1).length ≤ 2 * L :=
    le_trans (natEnc_length_le_self N1) (by omega)
  have hN2L : (natEnc N2).length ≤ 4 * L := by
    have h1 := natEnc_length_le_self N2
    have h2 : N2 ≤ (natEnc N1).length + 2 := approxLog_le_bitlen_add_two N1
    omega
  have hN3L : (natEnc N3).length ≤ 6 * L := by
    have h1 := natEnc_length_le_self N3
    have h2 : N3 ≤ (natEnc N2).length + 2 := approxLog_le_bitlen_add_two N2
    omega
  have hT1_val : T1 ≤ L + 2 := by dsimp only [T1]; omega
  have hT1L : (natEnc T1).length ≤ 2 * L :=
    le_trans (natEnc_length_le_self T1) (by omega)
  have hU1L : (natEnc U1).length ≤ 8 * L :=
    le_trans (natEnc_length_oddPrimorialAbove_le T1) (by omega)
  have hpDel_le_U1 : pDel ≤ U1 := Nat.le_of_dvd (PrimeMTM.oddPrimorial_pos _) (computePDel_dvd T1 U1)
  have hpDelL : (natEnc pDel).length ≤ 8 * L := le_trans (natEnc_length_mono hpDel_le_U1) hU1L
  have hW1L : (natEnc W1).length ≤ 8 * L := le_trans (natEnc_length_div_le U1 pDel) hU1L
  have hB2TL : (natEnc B2T).length ≤ 200 * L := by
    have hpow : (natEnc (N1 ^ 91)).length ≤ 91 * (natEnc N1).length + 1 := natEnc_length_pow_le N1 91
    have hmul : (natEnc (N1 ^ 91 * pDel)).length ≤ (natEnc (N1 ^ 91)).length + (natEnc pDel).length :=
      natEnc_length_mul_le (N1 ^ 91) pDel
    have hB2T_eq : B2T = max T1 (N1 ^ 91 * pDel) := rfl
    rw [hB2T_eq]
    by_cases h : T1 ≤ N1 ^ 91 * pDel
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega)]; omega
  have hU2L : (natEnc U2).length ≤ 410 * L :=
    le_trans (natEnc_length_oddPrimorialAbove_le B2T) (by omega)
  have hW2L : (natEnc W2).length ≤ 410 * L := le_trans (natEnc_length_div_le U2 pDel) hU2L
  have hB3TL : (natEnc B3T).length ≤ 750 * L := by
    have hexp : 30 * N2 * N3 ≤ 120 * L + 600 := by
      dsimp only [N2, N3, N1, L]; exact exponent_W3_le N
    have hpowL : (natEnc (2 ^ (30 * N2 * N3))).length = 30 * N2 * N3 + 1 := by
      rw [natEnc_length_eq_log2_add_one (by positivity), Nat.log_pow (by decide : 1 < 2)]
    have hB3T_eq : B3T = max B2T (2 ^ (30 * N2 * N3)) := rfl
    rw [hB3T_eq]
    by_cases h : B2T ≤ 2 ^ (30 * N2 * N3)
    · rw [max_eq_right h, hpowL]; omega
    · rw [max_eq_left (by omega)]; omega
  have hW3L : (natEnc W3).length ≤ 1510 * L :=
    le_trans (natEnc_length_oddPrimorialAbove_le B3T) (by omega)
  have hU1_div : U1 / (2 * T1) ≤ 2 * L + 6 := by
    by_cases hT2 : 2 ≤ T1
    · have h1 := oddPrimorialAbove_le_mul hT2
      have h2 := oddPrimorialStop_le_two_mul_add_two T1
      have h3 : U1 ≤ (2 * T1) * (T1 + 1) := by
        calc U1 ≤ T1 * oddPrimorialStop T1 := h1
          _ ≤ T1 * (2 * T1 + 2) := Nat.mul_le_mul_left T1 h2
          _ = (2 * T1) * (T1 + 1) := by ring
      have h4 : U1 / (2 * T1) ≤ T1 + 1 := Nat.div_le_of_le_mul h3
      omega
    · have hT1_eq1 : T1 = 1 := by dsimp only [T1]; omega
      have hU1_eq1 : U1 = 1 := by
        dsimp only [U1, oddPrimorialAbove]
        rw [oddPrimorialStop_eq_two_of_le_one (by omega), oddPrimorial_two_eq_one]
      rw [hU1_eq1, hT1_eq1]; omega
  have hW1_val : W1 ≤ 28 * L ^ 2 := by
    have hW1_le_U1 : W1 ≤ U1 := Nat.div_le_self U1 pDel
    by_cases hT2 : 2 ≤ T1
    · have h1 := oddPrimorialAbove_le_mul hT2
      have h2 := oddPrimorialStop_le_two_mul_add_two T1
      have h3 : U1 ≤ T1 * (2 * T1 + 2) := le_trans h1 (Nat.mul_le_mul_left T1 h2)
      nlinarith
    · have hU1_eq1 : U1 = 1 := by
        dsimp only [U1, oddPrimorialAbove]
        rw [oddPrimorialStop_eq_two_of_le_one (by omega), oddPrimorial_two_eq_one]
      nlinarith
  exact ⟨hN1L, hN2L, hN3L, hT1L, hU1L, hpDelL, hW1L, hB2TL, hU2L, hW2L, hB3TL, hW3L,
    hU1_div, by omega, hW1_val⟩

/-- Zero-overhead post-composition by an encoding-preserving bijection `g : β → γ`. -/
private def tmMapOut {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List βΓ}
    {f : α → β} (g : β → γ) (M : TM2Spec ea eb f) (h : ∀ b, eb b = ec (g b)) :
    TM2Spec ea ec (fun a => g (f a)) where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  timeOf := M.timeOf
  spaceOf := M.spaceOf
  runs a := by
    have hr := M.runs a
    rw [h (f a)] at hr
    exact hr

private lemma hasTSO_tmOddPrimorialAbove
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSO
      (fun B => ((natEnc B).length + 1) * (mulTimeBound M (2 * (natEnc B).length + 4) + ((natEnc B).length + 1) ^ 3) + 1)
      (fun B => mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm + (natEnc B).length + 1)
      (fun B => (natEnc B).length + 1)
      (tmOddPrimorialAbove M) := by
  obtain ⟨Cp, _, hCp⟩ := tmOddPrimorialAbove_timeOf_le
  refine ⟨max (2 * Cp) 2000000, fun B => ?_⟩
  have ht := hCp M B
  have hs := tmOddPrimorialAbove_spaceOf_le M B
  have ho := natEnc_length_oddPrimorialAbove_le B
  have hC1 : Cp ≤ max (2 * Cp) 2000000 := le_trans (by omega) (le_max_left _ _)
  have hC2 : 2000000 ≤ max (2 * Cp) 2000000 := le_max_right _ _
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Cp * ((natEnc B).length + 1) * (mulTimeBound M (2 * (natEnc B).length + 4) + ((natEnc B).length + 1) ^ 3) + Cp =
        Cp * (((natEnc B).length + 1) * (mulTimeBound M (2 * (natEnc B).length + 4) + ((natEnc B).length + 1) ^ 3) + 1) := by ring
    exact le_trans ht (h1 ▸ Nat.mul_le_mul_right _ hC1)
  · dsimp only
    have h1 : mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm +
        710000 * ((natEnc B).length + 1) + 710000 ≤
        2000000 * (mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm + (natEnc B).length + 1) := by
      have hu := Nat.le_mul_of_pos_left
        (mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm) (by decide : 0 < 2000000)
      have hv : 710000 * ((natEnc B).length + 1) + 710000 ≤ 2000000 * ((natEnc B).length + 1) := by omega
      calc _ = mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm +
              (710000 * ((natEnc B).length + 1) + 710000) := by rw [Nat.add_assoc]
        _ ≤ 2000000 * (mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm) +
              2000000 * ((natEnc B).length + 1) := Nat.add_le_add hu hv
        _ = 2000000 * (mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm + (natEnc B).length + 1) := by
              rw [← Nat.mul_add, Nat.add_assoc]
    exact le_trans hs (le_trans h1 (Nat.mul_le_mul_right _ hC2))
  · dsimp only
    have h1 : 2 * (natEnc B).length + 1 ≤ 2000000 * ((natEnc B).length + 1) := by omega
    exact le_trans ho (le_trans h1 (Nat.mul_le_mul_right _ hC2))

private lemma hasTSO_tmRhoBounded
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSO
      (fun p : ℕ × ℕ => (p.2 + 1) * (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) +
        ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2))
      (fun p : ℕ × ℕ => mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) * maxPushCount M.tm +
        (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p : ℕ × ℕ => (natEnc p.1).length + (natEnc p.2).length + 1)
      (tmRhoBounded M) := by
  let Cstep : ℕ := cStepRho M
  refine ⟨100000 * Cstep + 500000, fun p => ?_⟩
  set A := (natEnc p.1).length + (natEnc p.2).length + 1
  have hB_le : 8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20 ≤ 16 * A + 80 := by
    have h1 : (natEnc (max 1 1 * max 1 p.1)).length ≤ (natEnc p.1).length + 1 := by
      rw [max_self, one_mul]; by_cases h : 1 ≤ p.1
      · rw [max_eq_right h]; omega
      · rw [max_eq_left (by omega), natEnc_length_one]; omega
    have h2 : (natEnc (max 3 p.2 + 2)).length ≤ (natEnc p.2).length + 4 := by
      have ha := natEnc_length_add_le (max 3 p.2) 2
      have h3 : (natEnc 3).length = 2 := rfl
      have h2' : (natEnc 2).length = 2 := rfl
      by_cases h : 3 ≤ p.2
      · rw [max_eq_right h] at ha ⊢; omega
      · rw [max_eq_left (by omega)] at ha ⊢; omega
    dsimp only [A]; omega
  have hmb := mulTimeBound_mono M (show 8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20 ≤
    16 * ((natEnc p.1).length + (natEnc p.2).length) + 100 by dsimp only [A] at hB_le; omega)
  have ho : (natEnc (rhoBounded p.1 p.2)).length ≤ (natEnc p.1).length + 1 := by
    have hle := rhoBounded_le p.1 p.2
    have h1 := natEnc_length_mono hle
    by_cases h : 1 ≤ p.1
    · rw [max_eq_right h] at h1; omega
    · rw [max_eq_left (by omega), natEnc_length_one] at h1; omega
  have h13L : (nat2Enc (1, 3)).length = 6 := by decide
  have hC_ge : 500000 ≤ 100000 * Cstep + 500000 := by omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [tmRhoBounded, TM2Spec.weaken]
    rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tmLoopBounded_timeOf]
    simp only [tm2Spec_const_timeOf, tm2Spec_id_timeOf, pairBitEnc_length, h13L]
    have hcnt : p.2 + 1 - 3 + 1 ≤ p.2 + 1 := by omega
    have hsqB : (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20) ^ 2 ≤
        (96 * A) ^ 2 := Nat.pow_le_pow_left (by dsimp only [A] at hB_le ⊢; omega) 2
    have h96 : (96 * A) ^ 2 = 9216 * A ^ 2 := by ring
    have hAsq : A ≤ A ^ 2 := by dsimp only [A]; nlinarith
    have hA_le_prod : A ≤ (p.2 + 1) * (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) + A ^ 2) :=
      le_trans hAsq (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega)))
    have h1_le_prod : 1 ≤ (p.2 + 1) * (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) + A ^ 2) :=
      le_trans (by dsimp only [A]; omega) hA_le_prod
    set P := (p.2 + 1) * (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) + A ^ 2)
    have hprod : (p.2 + 1 - 3 + 1) *
        ((4 * Cstep + 16) * (mulTimeBound M (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20) +
          (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20) ^ 2) + 80) ≤
        (37000 * Cstep + 150000) * P := by
      have hA1 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A (by dsimp only [A]; omega)
      have hinner : (4 * Cstep + 16) * (mulTimeBound M (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20) +
          (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20) ^ 2) + 80 ≤
          (37000 * Cstep + 150000) * (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) + A ^ 2) := by
        have hstep : mulTimeBound M (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20) +
            (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20) ^ 2 ≤
            9216 * (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) + A ^ 2) := by omega
        calc _ ≤ (4 * Cstep + 16) * (9216 * (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) + A ^ 2)) +
              80 * (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) + A ^ 2) := by
              have := Nat.mul_le_mul_left (4 * Cstep + 16) hstep; omega
          _ = (36864 * Cstep + 147536) * (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) + A ^ 2) := by ring
          _ ≤ (37000 * Cstep + 150000) * (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) + A ^ 2) :=
              Nat.mul_le_mul_right _ (by omega)
      calc _ ≤ (p.2 + 1) * ((37000 * Cstep + 150000) *
            (mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) + A ^ 2)) :=
            Nat.mul_le_mul hcnt hinner
        _ = (37000 * Cstep + 150000) * P := by dsimp only [P]; ring
    have hrem : 200000 * P ≤ (26000 * Cstep + 200000) * P := Nat.mul_le_mul_right _ (by omega)
    have hexp : (100000 * Cstep + 500000) * P =
        2 * ((37000 * Cstep + 150000) * P) + (26000 * Cstep + 200000) * P := by ring
    dsimp only [Cstep, P, A, rhoBounded] at hprod hrem hexp hA_le_prod h1_le_prod ho ⊢
    rw [hexp]; omega
  · dsimp only [tmRhoBounded, TM2Spec.weaken]
    refine le_trans (tm2Spec_comp_spaceOf_le _ _ p) ?_
    have hp := tm2Spec_pair_spaceOf_le (TM2Spec.const nat2Enc nat2Enc (1, 3)) (TM2Spec.id nat2Enc) p
    rw [tm2Spec_const_spaceOf, tm2Spec_id_spaceOf] at hp
    rw [tmLoopBounded_spaceOf]
    simp only [pairBitEnc_length, h13L] at hp ⊢
    have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hmb
    set Qs := mulTimeBound M (16 * ((natEnc p.1).length + (natEnc p.2).length) + 100) * maxPushCount M.tm +
      (natEnc p.1).length + (natEnc p.2).length + 1
    have hstep : (4 * Cstep + 16) * (mulTimeBound M (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20) *
        maxPushCount M.tm + (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20)) + 80 ≤
        (400 * Cstep + 2000) * Qs := by
      have hle1 : mulTimeBound M (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20) *
          maxPushCount M.tm + (8 * ((natEnc (max 1 1 * max 1 p.1)).length + (natEnc (max 3 p.2 + 2)).length) + 20) ≤
          96 * Qs := by dsimp only [Qs, A] at hB_le ⊢; omega
      calc _ ≤ (4 * Cstep + 16) * (96 * Qs) + 80 * Qs := by
            have := Nat.mul_le_mul_left (4 * Cstep + 16) hle1; have : 1 ≤ Qs := by dsimp only [Qs]; omega
            omega
        _ = (384 * Cstep + 1616) * Qs := by ring
        _ ≤ (400 * Cstep + 2000) * Qs := Nat.mul_le_mul_right _ (by omega)
    have hrem : 498000 * Qs ≤ (99600 * Cstep + 498000) * Qs := Nat.mul_le_mul_right _ (by omega)
    have hexp : (100000 * Cstep + 500000) * Qs =
        (400 * Cstep + 2000) * Qs + (99600 * Cstep + 498000) * Qs := by ring
    dsimp only [Cstep, Qs, A, rhoBounded] at hstep hrem hexp hB_le ho ⊢
    rw [hexp]; omega
  · dsimp only
    have h1 := Nat.mul_le_mul_right ((natEnc p.1).length + (natEnc p.2).length + 1) hC_ge
    omega

private lemma hasTSO_tmFindIrredF2 :
    HasTSO (fun R => 2 ^ R * (R + 1) ^ 6 + 1) (fun R => (R + 1) ^ 2 + 1) (fun R => R + 1) tmFindIrredF2 := by
  obtain ⟨Ct, hCt⟩ := tmFindIrredF2_timeOf_le
  obtain ⟨Cs, hCs⟩ := tmFindIrredF2_spaceOf_le
  refine ⟨max (2 * Ct) (max (2 * Cs) 4), fun R => ?_⟩
  have ht := hCt R; have hs := hCs R
  have ho : (natEnc (findIrredF2 R)).length ≤ R + 1 := by
    by_cases hR : 1 ≤ R
    · have hlt := (findIrredF2_spec hR).2.1
      by_cases h0 : findIrredF2 R = 0
      · rw [h0, natEnc_zero]; simp
      · rw [natEnc_length_eq_log2_add_one h0]
        have := Nat.log_lt_of_lt_pow h0 hlt; omega
    · have h0 : R = 0 := by omega
      subst h0
      have hle1 : findIrredF2 0 ≤ 1 := by
        unfold findIrredF2
        dsimp only
        rw [findIrredF2Loop]
        split_ifs
        · exact le_rfl
        · rw [findIrredF2Loop]; simp
        · omega
      have := natEnc_length_mono hle1
      rw [natEnc_length_one] at this; omega
  have h1 : 1 ≤ 2 ^ R * (R + 1) ^ 6 + 1 := by omega
  have h2 : 1 ≤ (R + 1) ^ 2 + 1 := by omega
  have hCt_le : 2 * Ct ≤ max (2 * Ct) (max (2 * Cs) 4) := le_max_left _ _
  have hCs_le : 2 * Cs ≤ max (2 * Ct) (max (2 * Cs) 4) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h4_le : 4 ≤ max (2 * Ct) (max (2 * Cs) 4) := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private abbrev ParamL (N : ℕ) : ℕ := (natEnc N).length + 1

private abbrev ParamT
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (N : ℕ) : ℕ :=
  (ParamL N) ^ 8 + ParamL N * mulTimeBound M (5000 * ParamL N)

private abbrev ParamS
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (N : ℕ) : ℕ :=
  (ParamL N) ^ 2 + mulTimeBound M (5000 * ParamL N) * maxPushCount M.tm

private abbrev ParamMach
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (f : ℕ → ℕ) :=
  { m : TM2Spec natEnc natEnc f // HasTSO (ParamT M) (ParamS M) ParamL m }

private lemma validTSO_param
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ValidTSO natEnc (ParamT M) (ParamS M) ParamL := fun N => by
  have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
  have hL2 : ParamL N ≤ (ParamL N) ^ 2 := by nlinarith
  have hL8 : ParamL N ≤ (ParamL N) ^ 8 := le_trans hL2 (Nat.pow_le_pow_right hL1 (by omega))
  exact ⟨le_rfl, by dsimp only [ParamS]; omega, by dsimp only [ParamT]; omega⟩

private lemma paramL_sq_le_T
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (N : ℕ) :
    (ParamL N) ^ 2 ≤ ParamT M N := by
  have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
  have h28 : (ParamL N) ^ 2 ≤ (ParamL N) ^ 8 := Nat.pow_le_pow_right hL1 (by omega)
  dsimp only [ParamT]; omega

private lemma paramMT_le_T
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (N : ℕ) :
    mulTimeBound M (5000 * ParamL N) ≤ ParamT M N := by
  have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
  have h1 : mulTimeBound M (5000 * ParamL N) ≤ ParamL N * mulTimeBound M (5000 * ParamL N) :=
    Nat.le_mul_of_pos_left _ hL1
  dsimp only [ParamT]; omega

private lemma paramMS_le_S
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (N : ℕ) :
    mulTimeBound M (5000 * ParamL N) * maxPushCount M.tm ≤ ParamS M N := by
  dsimp only [ParamS]; omega

private noncomputable def pmCastF
    {M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {f g : ℕ → ℕ} (hfg : ∀ N, f N = g N) (pm : ParamMach M f) : ParamMach M g :=
  ⟨pm.1.weaken hfg pm.1.timeOf pm.1.spaceOf (fun _ => le_rfl) (fun _ => le_rfl),
    hasTSO_weaken hfg pm.2⟩

private noncomputable def pmConst
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (c : ℕ) :
    ParamMach M (fun _ => c) :=
  ⟨TM2Spec.const natEnc natEnc c, hasTSO_of_isLin (validTSO_param M) (isLinO_const natEnc natEnc c)⟩

private noncomputable def pmAdd
    {M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {f g : ℕ → ℕ} (pf : ParamMach M f) (pg : ParamMach M g) :
    ParamMach M (fun N => f N + g N) :=
  ⟨TM2Spec.comp (TM2Spec.pair pf.1 pg.1) tmNatAdd,
    hasTSO_comp_lin (validTSO_param M) (hasTSO_pair (validTSO_param M) pf.2 pg.2) isLinO_natAdd⟩

private noncomputable def pmSub
    {M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {f g : ℕ → ℕ} (pf : ParamMach M f) (pg : ParamMach M g) :
    ParamMach M (fun N => f N - g N) :=
  ⟨TM2Spec.comp (TM2Spec.pair pf.1 pg.1) tmNatSub,
    hasTSO_comp_lin (validTSO_param M) (hasTSO_pair (validTSO_param M) pf.2 pg.2) isLinO_natSub⟩

private noncomputable def pmMax
    {M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {f g : ℕ → ℕ} (pf : ParamMach M f) (pg : ParamMach M g) :
    ParamMach M (fun N => max (f N) (g N)) :=
  ⟨TM2Spec.comp (TM2Spec.pair pf.1 pg.1) tmNatMax,
    hasTSO_comp_lin (validTSO_param M) (hasTSO_pair (validTSO_param M) pf.2 pg.2) isLinO_natMax⟩

private noncomputable def pmDiv
    {M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {f g : ℕ → ℕ} (pf : ParamMach M f) (pg : ParamMach M g) :
    ParamMach M (fun N => f N / g N) :=
  ⟨TM2Spec.comp (TM2Spec.pair pf.1 pg.1) tmNatDiv,
    hasTSO_comp_quad (validTSO_param M) (paramL_sq_le_T M)
      (hasTSO_pair (validTSO_param M) pf.2 pg.2) hasTSO_natDiv⟩

private noncomputable def pmShL1
    {M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {f : ℕ → ℕ} (pf : ParamMach M f) : ParamMach M (fun N => 2 * f N) :=
  ⟨TM2Spec.comp pf.1 tmNatShiftL1, hasTSO_comp_lin (validTSO_param M) pf.2 isLinO_natShiftL1⟩

private noncomputable def pmMul
    {M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {f g : ℕ → ℕ} (hB : ∀ N, (natEnc (f N)).length + (natEnc (g N)).length ≤ 5000 * ParamL N)
    (pf : ParamMach M f) (pg : ParamMach M g) : ParamMach M (fun N => f N * g N) :=
  ⟨TM2Spec.comp (TM2Spec.pair pf.1 pg.1) (tmNatMul M),
    hasTSO_mul_at (M := M) (validTSO_param M) (Bmul := fun N => 5000 * ParamL N)
      hB (paramMT_le_T M) (paramMS_le_S M) pf.2 pg.2⟩

private noncomputable def pmOddPrim
    {M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {f : ℕ → ℕ} (hlen : ∀ N, (natEnc (f N)).length ≤ 1000 * ParamL N) (pf : ParamMach M f) :
    ParamMach M (fun N => oddPrimorialAbove (f N)) :=
  ⟨TM2Spec.comp pf.1 (tmOddPrimorialAbove M), by
    refine hasTSO_comp_gen (validTSO_param M) 2000000000000 ?_ ?_ ?_ pf.2 (hasTSO_tmOddPrimorialAbove M)
    · intro N
      have h1 := hlen N
      have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have h2 : (natEnc (f N)).length + 1 ≤ 1001 * ParamL N := by omega
      have hmb := mulTimeBound_mono M (show 2 * (natEnc (f N)).length + 4 ≤ 5000 * ParamL N by omega)
      have hcube : ((natEnc (f N)).length + 1) ^ 3 ≤ 1001 ^ 3 * (ParamL N) ^ 3 := by
        calc _ ≤ (1001 * ParamL N) ^ 3 := Nat.pow_le_pow_left h2 3
          _ = 1001 ^ 3 * (ParamL N) ^ 3 := by ring
      have hL48 : (ParamL N) ^ 4 ≤ (ParamL N) ^ 8 := Nat.pow_le_pow_right hL1 (by omega)
      have h18 : 1 ≤ (ParamL N) ^ 8 := Nat.one_le_pow 8 (ParamL N) hL1
      have hprod : ((natEnc (f N)).length + 1) *
          (mulTimeBound M (2 * (natEnc (f N)).length + 4) + ((natEnc (f N)).length + 1) ^ 3) ≤
          (1001 * ParamL N) * (mulTimeBound M (5000 * ParamL N) + 1001 ^ 3 * (ParamL N) ^ 3) :=
        Nat.mul_le_mul h2 (by omega)
      have hpow4 : (1001 * ParamL N) * (mulTimeBound M (5000 * ParamL N) + 1001 ^ 3 * (ParamL N) ^ 3) =
          1001 * (ParamL N * mulTimeBound M (5000 * ParamL N)) + 1001 ^ 4 * (ParamL N) ^ 4 := by ring
      dsimp only [ParamT]; omega
    · intro N
      have h1 := hlen N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hL2 : ParamL N ≤ (ParamL N) ^ 2 := by nlinarith
      have hmb := Nat.mul_le_mul_right (maxPushCount M.tm)
        (mulTimeBound_mono M (show 2 * (natEnc (f N)).length + 4 ≤ 5000 * ParamL N by omega))
      dsimp only [ParamS]; omega
    · intro N; have := hlen N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      omega⟩

private noncomputable def pmApprox
    {M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {f : ℕ → ℕ} (hlen : ∀ N, (natEnc (f N)).length ≤ 10 * ParamL N) (pf : ParamMach M f) :
    ParamMach M (fun N => approxLog (f N)) :=
  ⟨TM2Spec.comp pf.1 (tmApproxLog M), by
    refine hasTSO_comp_gen (validTSO_param M) 200 ?_ ?_ ?_ pf.2 (hasTSO_tmApproxLog M)
    · intro N
      have h1 := hlen N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have h2 : ((natEnc (f N)).length + 1) ^ 2 ≤ 121 * (ParamL N) ^ 2 := by
        calc _ ≤ (11 * ParamL N) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 121 * (ParamL N) ^ 2 := by ring
      have hmb := mulTimeBound_mono M (show (natEnc (f N)).length + 20 ≤ 5000 * ParamL N by omega)
      have h28 : (ParamL N) ^ 2 ≤ (ParamL N) ^ 8 := Nat.pow_le_pow_right hL1 (by omega)
      have hm1 : mulTimeBound M (5000 * ParamL N) ≤ ParamL N * mulTimeBound M (5000 * ParamL N) :=
        Nat.le_mul_of_pos_left _ hL1
      dsimp only [ParamT]; omega
    · intro N
      have h1 := hlen N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hL2 : ParamL N ≤ (ParamL N) ^ 2 := by nlinarith
      have hmb := Nat.mul_le_mul_right (maxPushCount M.tm)
        (mulTimeBound_mono M (show (natEnc (f N)).length + 20 ≤ 5000 * ParamL N by omega))
      dsimp only [ParamS]; omega
    · intro N; have := hlen N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      omega⟩

-- Bit-length bounds for derived fields used in modular assembly.
private lemma pm_hR1L (N : ℕ) : (natEnc (computeSieveParams N).R1).length ≤ 4 * ParamL N := by
  have h2 := (param_bitlens_le N).2.1; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
  dsimp only [computeSieveParams, ParamL] at h2 ⊢
  by_cases h : 1 ≤ approxLog (approxLog N)
  · rw [max_eq_right h]; omega
  · rw [max_eq_left (by omega), natEnc_length_one]; omega

private lemma pm_hR2L (N : ℕ) : (natEnc (computeSieveParams N).R2).length ≤ 10 * ParamL N := by
  have hw := (param_bitlens_le N).2.2.2.2.2.2.1; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
  dsimp only [computeSieveParams, ParamL] at hw ⊢
  have h1 := natEnc_length_le_self (max 2 ((natEnc (oddPrimorialAbove (approxLog N / 2000 + 1) /
    computePDel (approxLog N / 2000 + 1) (oddPrimorialAbove (approxLog N / 2000 + 1)))).length + 1))
  omega

private lemma pm_hB2L (N : ℕ) : (natEnc (computeSieveParams N).B2).length ≤ 2 * ParamL N := by
  have h1 := (param_bitlens_le N).1
  have hd := natEnc_length_div_le (computeSieveParams N).N1hat (12 * (computeSieveParams N).R4)
  have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
  have hB2eq : (computeSieveParams N).B2 = max 1 ((computeSieveParams N).N1hat / (12 * (computeSieveParams N).R4)) := rfl
  rw [hB2eq]
  by_cases h : 1 ≤ (computeSieveParams N).N1hat / (12 * (computeSieveParams N).R4)
  · rw [max_eq_right h]; dsimp only [computeSieveParams, ParamL] at h1 hd ⊢; omega
  · rw [max_eq_left (by omega), natEnc_length_one]; omega

private lemma pm_hW3L (N : ℕ) : (natEnc (computeSieveParams N).W3).length ≤ 1510 * ParamL N := by
  have := (param_bitlens_le N).2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega

private lemma pm_h2B2W3L (N : ℕ) :
    (natEnc (2 * (computeSieveParams N).B2 * (computeSieveParams N).W3)).length ≤ 1520 * ParamL N := by
  have h1 := pm_hB2L N; have h2 := pm_hW3L N
  have hsh : (natEnc (2 * (computeSieveParams N).B2)).length ≤ (natEnc (computeSieveParams N).B2).length + 1 := by
    have := natEnc_length_add_le (computeSieveParams N).B2 (computeSieveParams N).B2
    rw [max_self, ← two_mul] at this; exact this
  have hm := natEnc_length_mul_le (2 * (computeSieveParams N).B2) (computeSieveParams N).W3
  have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
  omega

private lemma pm_hL1L (N : ℕ) : (natEnc (computeSieveParams N).L1).length ≤ 3080 * ParamL N := by
  have h1 := pm_h2B2W3L N; have h2 := pm_hR1L N
  set p := computeSieveParams N
  have hst : (natEnc (2 * p.R1 * p.B2 * p.W3)).length ≤ 1530 * ParamL N := by
    have hrew : 2 * p.R1 * p.B2 * p.W3 = p.R1 * (2 * p.B2 * p.W3) := by ring
    rw [hrew]; have := natEnc_length_mul_le p.R1 (2 * p.B2 * p.W3); omega
  have hq : (natEnc ((N + 1 + (2 * p.R1 * p.B2 * p.W3 - 1)) / (2 * p.R1 * p.B2 * p.W3))).length ≤ 1540 * ParamL N := by
    have hd := natEnc_length_div_le (N + 1 + (2 * p.R1 * p.B2 * p.W3 - 1)) (2 * p.R1 * p.B2 * p.W3)
    have ha1 := natEnc_length_add_le (N + 1) (2 * p.R1 * p.B2 * p.W3 - 1)
    have ha2 := natEnc_length_add_le N 1
    have hs1 := natEnc_length_sub_le (2 * p.R1 * p.B2 * p.W3) 1
    have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
    rw [natEnc_length_one] at ha2; dsimp only [ParamL] at *; omega
  have hm := natEnc_length_mul_le (2 * p.B2 * p.W3) ((N + 1 + (2 * p.R1 * p.B2 * p.W3 - 1)) / (2 * p.R1 * p.B2 * p.W3))
  have hEq : p.L1 = 2 * p.B2 * p.W3 * ((N + 1 + (2 * p.R1 * p.B2 * p.W3 - 1)) / (2 * p.R1 * p.B2 * p.W3)) := rfl
  rw [hEq]; omega

private lemma pm_hKL (N : ℕ) : (natEnc (computeSieveParams N).K).length ≤ 9 * ParamL N := by
  have hwL : (natEnc (computeSieveParams N).W1).length ≤ 8 * ParamL N := by
    have := (param_bitlens_le N).2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega
  have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
  have hd := natEnc_length_div_le (computeSieveParams N).W1 ((computeSieveParams N).rhoW1 * (computeSieveParams N).R1 ^ 6)
  have hKeq : (computeSieveParams N).K = max 1 ((computeSieveParams N).W1 / ((computeSieveParams N).rhoW1 * (computeSieveParams N).R1 ^ 6)) := rfl
  rw [hKeq]
  by_cases h : 1 ≤ (computeSieveParams N).W1 / ((computeSieveParams N).rhoW1 * (computeSieveParams N).R1 ^ 6)
  · rw [max_eq_right h]; omega
  · rw [max_eq_left (by omega), natEnc_length_one]; omega

-- Modular field machines (each tiny and opaque to downstream steps).
private noncomputable def pmN (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).N) :=
  ⟨TM2Spec.id natEnc, hasTSO_of_isLin (validTSO_param M) (isLinO_id _)⟩

private noncomputable def pmN1 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).N1hat) :=
  pmCastF (fun _ => rfl) ⟨tmApproxLog M, by
    refine hasTSO_mono 20 ?_ ?_ ?_ (hasTSO_tmApproxLog M)
    · intro N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hmb := mulTimeBound_mono M (show (natEnc N).length + 20 ≤ 5000 * ParamL N by dsimp only [ParamL]; omega)
      have h28 : (ParamL N) ^ 2 ≤ (ParamL N) ^ 8 := Nat.pow_le_pow_right hL1 (by omega)
      have hm1 : mulTimeBound M (5000 * ParamL N) ≤ ParamL N * mulTimeBound M (5000 * ParamL N) :=
        Nat.le_mul_of_pos_left _ hL1
      dsimp only [ParamT, ParamL] at h28 hm1 hmb ⊢; omega
    · intro N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hL2 : ParamL N ≤ (ParamL N) ^ 2 := by nlinarith
      have hmb := Nat.mul_le_mul_right (maxPushCount M.tm)
        (mulTimeBound_mono M (show (natEnc N).length + 20 ≤ 5000 * ParamL N by dsimp only [ParamL]; omega))
      dsimp only [ParamS, ParamL] at hL2 hmb ⊢; omega
    · intro N; dsimp only [ParamL]; omega⟩

private noncomputable def pmN2 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).N2hat) :=
  pmCastF (fun _ => rfl) (pmApprox (fun N => by
    have := (param_bitlens_le N).1; dsimp only [computeSieveParams, ParamL] at *; omega) (pmN1 M))

private noncomputable def pmN3 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).N3hat) :=
  pmCastF (fun _ => rfl) (pmApprox (fun N => by
    have := (param_bitlens_le N).2.1; dsimp only [computeSieveParams, ParamL] at *; omega) (pmN2 M))

private noncomputable def pmT1 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).N1hat / 2000 + 1) :=
  pmAdd (pmDiv (pmN1 M) (pmConst M 2000)) (pmConst M 1)

private noncomputable def pmU1 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => oddPrimorialAbove ((computeSieveParams N).N1hat / 2000 + 1)) :=
  pmOddPrim (fun N => by
    have := (param_bitlens_le N).2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega) (pmT1 M)

private noncomputable def pmPDel (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N =>
      computePDel ((computeSieveParams N).N1hat / 2000 + 1)
        (oddPrimorialAbove ((computeSieveParams N).N1hat / 2000 + 1))) :=
  ⟨TM2Spec.comp (TM2Spec.pair (pmT1 M).1 (pmU1 M).1) tmComputePDel, by
    refine hasTSO_comp_gen (validTSO_param M) 100000 ?_ ?_ ?_
      (hasTSO_pair (validTSO_param M) (pmT1 M).2 (pmU1 M).2) hasTSO_tmComputePDel
    · intro N
      have hb := param_bitlens_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hdiv : oddPrimorialAbove (approxLog N / 2000 + 1) / (2 * (approxLog N / 2000 + 1)) + 1 ≤ 9 * ParamL N := by
        have := hb.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [ParamL] at *; omega
      have hEnc : (nat2Enc (approxLog N / 2000 + 1, oddPrimorialAbove (approxLog N / 2000 + 1))).length + 1 ≤ 15 * ParamL N := by
        rw [nat2Enc_length]; have := hb.2.2.2.1; have := hb.2.2.2.2.1; dsimp only [ParamL] at *; omega
      have hprod : (oddPrimorialAbove (approxLog N / 2000 + 1) / (2 * (approxLog N / 2000 + 1)) + 1) ^ 2 *
          ((nat2Enc (approxLog N / 2000 + 1, oddPrimorialAbove (approxLog N / 2000 + 1))).length + 1) ^ 2 ≤
          (9 * ParamL N) ^ 2 * (15 * ParamL N) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hdiv 2) (Nat.pow_le_pow_left hEnc 2)
      have h48 : (ParamL N) ^ 4 ≤ (ParamL N) ^ 8 := Nat.pow_le_pow_right hL1 (by omega)
      have h915 : (9 * ParamL N) ^ 2 * (15 * ParamL N) ^ 2 = 18225 * (ParamL N) ^ 4 := by ring
      dsimp only [ParamT, computeSieveParams]; omega
    · intro N
      have hb := param_bitlens_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hL2 : ParamL N ≤ (ParamL N) ^ 2 := by nlinarith
      dsimp only [ParamS, computeSieveParams]
      rw [nat2Enc_length]; have := hb.2.2.2.1; have := hb.2.2.2.2.1; dsimp only [ParamL] at *; omega
    · intro N
      have hb := param_bitlens_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      dsimp only [computeSieveParams]
      rw [nat2Enc_length]; have := hb.2.2.2.1; have := hb.2.2.2.2.1; dsimp only [ParamL] at *; omega⟩

private noncomputable def pmW1 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).W1) :=
  pmCastF (fun _ => rfl) (pmDiv (pmU1 M) (pmPDel M))

private noncomputable def pmN1Pow91 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).N1hat ^ (2 * cParam + 11)) :=
  let m := TM2Spec.comp (pmN1 M).1 (tmNatPow91 M)
  have hm : HasTSO (ParamT M) (ParamS M) ParamL m := by
      refine hasTSO_comp_gen (validTSO_param M) 4 ?_ ?_ ?_ (pmN1 M).2 (hasTSO_tmNatPow91 M)
      · intro N
        have h1 := (param_bitlens_le N).1; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
        have hmb := mulTimeBound_mono M (show 92 * (natEnc (approxLog N)).length + 20 ≤ 5000 * ParamL N by
          dsimp only [ParamL] at *; omega)
        have h18 : ParamL N ≤ (ParamL N) ^ 8 := Nat.le_self_pow (by decide) _
        have hm1 : mulTimeBound M (5000 * ParamL N) ≤ ParamL N * mulTimeBound M (5000 * ParamL N) :=
          Nat.le_mul_of_pos_left _ hL1
        dsimp only [ParamT, ParamL, computeSieveParams] at *; omega
      · intro N
        have h1 := (param_bitlens_le N).1; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
        have hL2 : ParamL N ≤ (ParamL N) ^ 2 := by nlinarith
        have hmb := Nat.mul_le_mul_right (maxPushCount M.tm)
          (mulTimeBound_mono M (show 92 * (natEnc (approxLog N)).length + 20 ≤ 5000 * ParamL N by
            dsimp only [ParamL] at *; omega))
        dsimp only [ParamS, ParamL, computeSieveParams] at *; omega
      · intro N; have h1 := (param_bitlens_le N).1; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
        dsimp only [computeSieveParams, ParamL] at h1 ⊢; omega
  pmCastF (fun _ => rfl) ⟨m, hm⟩

private noncomputable def pmB2T (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => max ((computeSieveParams N).N1hat / 2000 + 1)
      ((computeSieveParams N).N1hat ^ (2 * cParam + 11) *
        computePDel ((computeSieveParams N).N1hat / 2000 + 1)
          (oddPrimorialAbove ((computeSieveParams N).N1hat / 2000 + 1)))) :=
  pmMax (pmT1 M) (pmMul (fun N => by
    have h1 := (param_bitlens_le N).1; have h2 := (param_bitlens_le N).2.2.2.2.2.1
    have hpow := natEnc_length_pow_le (approxLog N) (2 * cParam + 11)
    have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
    dsimp only [cParam, computeSieveParams, ParamL] at h1 h2 hpow ⊢; omega) (pmN1Pow91 M) (pmPDel M))

private noncomputable def pmW2 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).W2) :=
  pmCastF (fun _ => rfl) (pmDiv (pmOddPrim (fun N => by
    have := (param_bitlens_le N).2.2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega) (pmB2T M)) (pmPDel M))

private noncomputable def pmTwoPowW3 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => 2 ^ (30 * (computeSieveParams N).N2hat * (computeSieveParams N).N3hat)) :=
  let m30N2 := pmMul (fun N => by
    have h30 : (natEnc 30).length ≤ 6 := by decide
    have h2 := (param_bitlens_le N).2.1; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
    dsimp only [computeSieveParams, ParamL] at h2 ⊢; omega) (pmConst M 30) (pmN2 M)
  let mExpW3 := pmMul (fun N => by
    have h30 : (natEnc 30).length ≤ 6 := by decide
    have h2 := (param_bitlens_le N).2.1; have h3 := (param_bitlens_le N).2.2.1
    have hm := natEnc_length_mul_le 30 (approxLog (approxLog N))
    have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
    dsimp only [computeSieveParams, ParamL] at h2 h3 hm ⊢; omega) m30N2 (pmN3 M)
  ⟨TM2Spec.comp mExpW3.1 tmTwoPow, by
    refine hasTSO_comp_gen (validTSO_param M) 1000000 ?_ ?_ ?_ mExpW3.2 hasTSO_tmTwoPow
    · intro N
      have he := exponent_W3_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hle : 30 * approxLog (approxLog N) * approxLog (approxLog (approxLog N)) + 1 ≤ 721 * ParamL N := by
        dsimp only [ParamL] at *; omega
      have hsq1 : (30 * approxLog (approxLog N) * approxLog (approxLog (approxLog N)) + 1) ^ 2 ≤
          721 ^ 2 * (ParamL N) ^ 2 := by
        calc _ ≤ (721 * ParamL N) ^ 2 := Nat.pow_le_pow_left hle 2
          _ = 721 ^ 2 * (ParamL N) ^ 2 := by ring
      have h28 : (ParamL N) ^ 2 ≤ (ParamL N) ^ 8 := Nat.pow_le_pow_right hL1 (by omega)
      dsimp only [ParamT, computeSieveParams]; omega
    · intro N
      have he := exponent_W3_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hL2 : ParamL N ≤ (ParamL N) ^ 2 := by nlinarith
      dsimp only [ParamS, computeSieveParams, ParamL] at *; omega
    · intro N
      have he := exponent_W3_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      dsimp only [computeSieveParams, ParamL] at *; omega⟩

private noncomputable def pmW3 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).W3) :=
  pmCastF (fun _ => rfl) (pmOddPrim (fun N => by
    have := (param_bitlens_le N).2.2.2.2.2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega)
    (pmMax (pmB2T M) (pmTwoPowW3 M)))

private noncomputable def pmQ (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).Q) :=
  pmCastF (fun _ => rfl) (pmDiv (pmW3 M) (pmW1 M))

private noncomputable def pmR1 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).R1) :=
  pmCastF (fun _ => rfl) (pmMax (pmConst M 1) (pmN2 M))

private noncomputable def pmR2 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).R2) :=
  let mLen := TM2Spec.comp (pmW1 M).1 tmNatBitLen
  let mLenW1 : ParamMach M (fun N => (natEnc (computeSieveParams N).W1).length) :=
    pmCastF (fun _ => rfl) ⟨mLen, hasTSO_comp_lin (validTSO_param M) (pmW1 M).2 isLinO_natBitLen⟩
  let raw := pmMax (pmConst M 2) (pmAdd mLenW1 (pmConst M 1))
  pmCastF (fun _ => rfl) raw

private noncomputable def pmR3 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).R3) :=
  let raw := pmMul (fun N => by
    have hc : (natEnc (3 * cParam + 15)).length ≤ 10 := by decide
    have := pm_hR1L N
    have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
    omega) (pmConst M (3 * cParam + 15)) (pmR1 M)
  pmCastF (fun _ => rfl) raw

private noncomputable def pmR4 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).R4) :=
  let raw := pmMul (fun N => by
    have hc : (natEnc (3 * cParam + 22)).length ≤ 10 := by decide
    have := pm_hR1L N
    have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
    omega) (pmConst M (3 * cParam + 22)) (pmR1 M)
  pmCastF (fun _ => rfl) raw

private noncomputable def pmB1 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).B1) :=
  let raw := pmMul (fun N => by
    have h1 := pm_hR2L N; have h2 := pm_hR1L N
    have hsh : (natEnc (2 * (computeSieveParams N).R2)).length ≤ (natEnc (computeSieveParams N).R2).length + 1 := by
      have := natEnc_length_add_le (computeSieveParams N).R2 (computeSieveParams N).R2
      rw [max_self, ← two_mul] at this; exact this
    have hm := natEnc_length_mul_le (3 * cParam + 15) (computeSieveParams N).R1
    have hc : (natEnc (3 * cParam + 15)).length ≤ 10 := by decide
    have hR3eq : (computeSieveParams N).R3 = (3 * cParam + 15) * (computeSieveParams N).R1 := rfl
    have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
    rw [hR3eq]; omega) (pmShL1 (pmR2 M)) (pmR3 M)
  pmCastF (fun _ => rfl) raw

private noncomputable def pmB2 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).B2) :=
  let m12R4 := pmMul (fun N => by
    have h12 : (natEnc 12).length ≤ 5 := by decide
    have hm := natEnc_length_mul_le (3 * cParam + 22) (computeSieveParams N).R1
    have hc : (natEnc (3 * cParam + 22)).length ≤ 10 := by decide
    have hR4eq : (computeSieveParams N).R4 = (3 * cParam + 22) * (computeSieveParams N).R1 := rfl
    have := pm_hR1L N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
    rw [hR4eq]; omega) (pmConst M 12) (pmR4 M)
  pmCastF (fun _ => rfl) (pmMax (pmConst M 1) (pmDiv (pmN1 M) m12R4))

private noncomputable def pm2B2W3 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => 2 * (computeSieveParams N).B2 * (computeSieveParams N).W3) :=
  pmMul (fun N => by
    have h1 := pm_hB2L N; have h2 := pm_hW3L N
    have hsh : (natEnc (2 * (computeSieveParams N).B2)).length ≤ (natEnc (computeSieveParams N).B2).length + 1 := by
      have := natEnc_length_add_le (computeSieveParams N).B2 (computeSieveParams N).B2
      rw [max_self, ← two_mul] at this; exact this
    have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
    omega) (pmShL1 (pmB2 M)) (pmW3 M)

private noncomputable def pmL1 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).L1) :=
  let mStep1 := pmMul (fun N => by have := pm_hR1L N; have := pm_h2B2W3L N; omega) (pmR1 M) (pm2B2W3 M)
  let mN1Plus := pmAdd (pmN M) (pmConst M 1)
  let mL1_div := pmDiv (pmAdd mN1Plus (pmSub mStep1 (pmConst M 1))) mStep1
  pmCastF (fun N => by
      set p := computeSieveParams N
      have hstep1 : p.R1 * (2 * p.B2 * p.W3) = 2 * p.R1 * p.B2 * p.W3 := by ring
      change 2 * p.B2 * p.W3 * ((p.N + 1 + (p.R1 * (2 * p.B2 * p.W3) - 1)) / (p.R1 * (2 * p.B2 * p.W3))) = p.L1
      rw [hstep1]; rfl)
    (pmMul (fun N => by
      have h1 := pm_h2B2W3L N; have h2 := pm_hR1L N
      set st1 := (computeSieveParams N).R1 * (2 * (computeSieveParams N).B2 * (computeSieveParams N).W3)
      have hst : (natEnc st1).length ≤ 1530 * ParamL N := by
        have hm := natEnc_length_mul_le (computeSieveParams N).R1 (2 * (computeSieveParams N).B2 * (computeSieveParams N).W3)
        dsimp only [st1]; omega
      have hq : (natEnc ((N + 1 + (st1 - 1)) / st1)).length ≤ 1540 * ParamL N := by
        have hd := natEnc_length_div_le (N + 1 + (st1 - 1)) st1
        have ha1 := natEnc_length_add_le (N + 1) (st1 - 1)
        have ha2 := natEnc_length_add_le N 1
        have hs1 := natEnc_length_sub_le st1 1
        have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
        rw [natEnc_length_one] at ha2; dsimp only [ParamL] at *; omega
      have hNeq : (computeSieveParams N).N = N := rfl
      rw [hNeq]; omega) (pm2B2W3 M) mL1_div)

private noncomputable def pm_n (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).n) :=
  let raw := pmMul (fun N => by have := pm_hR1L N; have := pm_hL1L N; omega) (pmR1 M) (pmL1 M)
  pmCastF (fun _ => rfl) raw

private lemma computeSieveParams_rhoW1_def (N : ℕ) :
    rhoBounded ((computeSieveParams N).W1, 2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2).1
      ((computeSieveParams N).W1, 2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2).2 =
      (computeSieveParams N).rhoW1 := rfl

private noncomputable def pmRhoW1 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).rhoW1) :=
  let mLimRho := pmAdd (pmShL1 (pmT1 M)) (pmConst M 2)
  let m := TM2Spec.comp (TM2Spec.pair (pmW1 M).1 mLimRho.1) (tmRhoBounded M)
  have hm : HasTSO (ParamT M) (ParamS M) ParamL m := by
    refine hasTSO_comp_gen (validTSO_param M) 10000 ?_ ?_ ?_
      (hasTSO_pair (validTSO_param M) (pmW1 M).2 mLimRho.2) (hasTSO_tmRhoBounded M)
    · intro N
      have hb := param_bitlens_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hlim : 2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2 + 1 ≤ 9 * ParamL N := by
        have := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega
      have hwL : (natEnc (computeSieveParams N).W1).length ≤ 8 * ParamL N := by
        have := hb.2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega
      have hlimL : (natEnc (2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2)).length ≤ 10 * ParamL N :=
        le_trans (natEnc_length_le_self _) (by omega)
      have hmb := mulTimeBound_mono M (show 16 * ((natEnc (computeSieveParams N).W1).length +
        (natEnc (2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2)).length) + 100 ≤ 5000 * ParamL N by omega)
      have hsq1 : ((natEnc (computeSieveParams N).W1).length +
          (natEnc (2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2)).length + 1) ^ 2 ≤ 400 * (ParamL N) ^ 2 := by
        calc _ ≤ (20 * ParamL N) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 400 * (ParamL N) ^ 2 := by ring
      have h38 : (ParamL N) ^ 3 ≤ (ParamL N) ^ 8 := Nat.pow_le_pow_right hL1 (by omega)
      have hprod : (2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2 + 1) *
          (mulTimeBound M (16 * ((natEnc (computeSieveParams N).W1).length +
            (natEnc (2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2)).length) + 100) +
            ((natEnc (computeSieveParams N).W1).length +
              (natEnc (2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2)).length + 1) ^ 2) ≤
          (9 * ParamL N) * (mulTimeBound M (5000 * ParamL N) + 400 * (ParamL N) ^ 2) :=
        Nat.mul_le_mul hlim (by omega)
      have hexp : (9 * ParamL N) * (mulTimeBound M (5000 * ParamL N) + 400 * (ParamL N) ^ 2) =
          9 * (ParamL N * mulTimeBound M (5000 * ParamL N)) + 3600 * (ParamL N) ^ 3 := by ring
      dsimp only [ParamT]; omega
    · intro N
      have hb := param_bitlens_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hL2 : ParamL N ≤ (ParamL N) ^ 2 := by nlinarith
      have hlim : 2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2 ≤ 8 * ParamL N := by
        have := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega
      have hwL : (natEnc (computeSieveParams N).W1).length ≤ 8 * ParamL N := by
        have := hb.2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega
      have hlimL : (natEnc (2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2)).length ≤ 10 * ParamL N :=
        le_trans (natEnc_length_le_self _) (by omega)
      have hmb := Nat.mul_le_mul_right (maxPushCount M.tm)
        (mulTimeBound_mono M (show 16 * ((natEnc (computeSieveParams N).W1).length +
          (natEnc (2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2)).length) + 100 ≤ 5000 * ParamL N by omega))
      dsimp only [ParamS]; omega
    · intro N
      have hb := param_bitlens_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hlim : 2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2 ≤ 8 * ParamL N := by
        have := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega
      have hwL : (natEnc (computeSieveParams N).W1).length ≤ 8 * ParamL N := by
        have := hb.2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega
      have hlimL : (natEnc (2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2)).length ≤ 10 * ParamL N :=
        le_trans (natEnc_length_le_self _) (by omega)
      dsimp only; omega
  pmCastF computeSieveParams_rhoW1_def ⟨m, hm⟩

private lemma computeSieveParams_K_def (N : ℕ) :
    max 1 ((computeSieveParams N).W1 / ((computeSieveParams N).rhoW1 * (computeSieveParams N).R1 ^ 6)) =
      (computeSieveParams N).K := rfl

private noncomputable def pmK (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).K) :=
  let m6 := TM2Spec.comp (pmR1 M).1 (tmNatPow6 M)
  have hm6 : HasTSO (ParamT M) (ParamS M) ParamL m6 := by
    refine hasTSO_comp_gen (validTSO_param M) 8 ?_ ?_ ?_ (pmR1 M).2 (hasTSO_tmNatPow6 M)
    · intro N; have := pm_hR1L N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hmb := mulTimeBound_mono M (show 6 * (natEnc (computeSieveParams N).R1).length + 6 ≤ 5000 * ParamL N by omega)
      have hm1 : mulTimeBound M (5000 * ParamL N) ≤ ParamL N * mulTimeBound M (5000 * ParamL N) :=
        Nat.le_mul_of_pos_left _ hL1
      have h18 : ParamL N ≤ (ParamL N) ^ 8 := Nat.le_self_pow (by decide) _
      dsimp only [ParamT]; omega
    · intro N; have := pm_hR1L N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hL2 : ParamL N ≤ (ParamL N) ^ 2 := by nlinarith
      have hmb := Nat.mul_le_mul_right (maxPushCount M.tm)
        (mulTimeBound_mono M (show 6 * (natEnc (computeSieveParams N).R1).length + 6 ≤ 5000 * ParamL N by omega))
      dsimp only [ParamS]; omega
    · intro N; have := pm_hR1L N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      omega
  let mR1Pow6 : ParamMach M (fun N => (computeSieveParams N).R1 ^ 6) := pmCastF (fun _ => rfl) ⟨m6, hm6⟩
  let mDenK := pmMul (fun N => by
    have hwL : (natEnc (computeSieveParams N).W1).length ≤ 8 * ParamL N := by
      have := (param_bitlens_le N).2.2.2.2.2.2.1; dsimp only [computeSieveParams, ParamL] at *; omega
    have hrL : (natEnc (computeSieveParams N).rhoW1).length ≤ 9 * ParamL N := by
      have h1 := natEnc_length_mono (rhoBounded_le (computeSieveParams N).W1 (2 * ((computeSieveParams N).N1hat / 2000 + 1) + 2))
      have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      by_cases h : 1 ≤ (computeSieveParams N).W1
      · rw [max_eq_right h] at h1; exact le_trans h1 (by omega)
      · rw [max_eq_left (by omega), natEnc_length_one] at h1; exact le_trans h1 (by omega)
    have hp6 := natEnc_length_pow_le (computeSieveParams N).R1 6
    have hr1 := pm_hR1L N
    have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
    omega) (pmRhoW1 M) mR1Pow6
  let raw := pmMax (pmConst M 1) (pmDiv (pmW1 M) mDenK)
  pmCastF computeSieveParams_K_def raw

private noncomputable def pmL0 (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).L0) :=
  let mStep0 := pmMul (fun N => by have := pm_hKL N; have := pm_h2B2W3L N; omega) (pmK M) (pm2B2W3 M)
  let mN1Plus := pmAdd (pmN M) (pmConst M 1)
  let mL0_div := pmDiv (pmAdd mN1Plus (pmSub mStep0 (pmConst M 1))) mStep0
  pmCastF (fun N => by
      set p := computeSieveParams N
      have hstep0 : p.K * (2 * p.B2 * p.W3) = 2 * p.K * p.B2 * p.W3 := by ring
      change 2 * p.B2 * p.W3 * ((p.N + 1 + (p.K * (2 * p.B2 * p.W3) - 1)) / (p.K * (2 * p.B2 * p.W3))) = p.L0
      rw [hstep0]; rfl)
    (pmMul (fun N => by
      have h1 := pm_h2B2W3L N; have h2 := pm_hKL N
      set st0 := (computeSieveParams N).K * (2 * (computeSieveParams N).B2 * (computeSieveParams N).W3)
      have hst : (natEnc st0).length ≤ 1540 * ParamL N := by
        have hm := natEnc_length_mul_le (computeSieveParams N).K (2 * (computeSieveParams N).B2 * (computeSieveParams N).W3)
        dsimp only [st0]; omega
      have hq : (natEnc ((N + 1 + (st0 - 1)) / st0)).length ≤ 1550 * ParamL N := by
        have hd := natEnc_length_div_le (N + 1 + (st0 - 1)) st0
        have ha1 := natEnc_length_add_le (N + 1) (st0 - 1)
        have ha2 := natEnc_length_add_le N 1
        have hs1 := natEnc_length_sub_le st0 1
        have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
        rw [natEnc_length_one] at ha2; dsimp only [ParamL] at *; omega
      have hNeq : (computeSieveParams N).N = N := rfl
      rw [hNeq]; omega) (pm2B2W3 M) mL0_div)

private noncomputable def pmNbase (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).Nbase) :=
  pmCastF (fun _ => rfl) (pmShL1 (pmL0 M))

private lemma computeSieveParams_irredF2_def (N : ℕ) :
    findIrredF2 (computeSieveParams N).R2 = (computeSieveParams N).irredF2 := rfl

private noncomputable def pmIrred (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ParamMach M (fun N => (computeSieveParams N).irredF2) :=
  let m := TM2Spec.comp (pmR2 M).1 tmFindIrredF2
  have hm : HasTSO (ParamT M) (ParamS M) ParamL m := by
    refine hasTSO_comp_gen (validTSO_param M) 10000000000 ?_ ?_ ?_ (pmR2 M).2 hasTSO_tmFindIrredF2
    · intro N
      have hb := param_bitlens_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      set W1 := (computeSieveParams N).W1
      set R2 := (computeSieveParams N).R2
      have hW1_pos : 1 ≤ W1 := Nat.pos_of_ne_zero (computeSieveParams_W1_squarefree N).ne_zero
      have hW1_val : W1 ≤ 28 * (ParamL N) ^ 2 := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hpow_W1 : 2 ^ (natEnc W1).length ≤ 2 * W1 := (two_pow_encodeNatBool_length_le hW1_pos).2
      have h2R2 : 2 ^ R2 ≤ 112 * (ParamL N) ^ 2 := by
        have hR2eq : R2 = max 2 ((natEnc W1).length + 1) := rfl
        rw [hR2eq]
        by_cases h : 2 ≤ (natEnc W1).length + 1
        · rw [max_eq_right h, pow_succ]; nlinarith
        · rw [max_eq_left (by omega)]; nlinarith
      have hR2_le : R2 + 1 ≤ 10 * ParamL N := by
        have hwL := hb.2.2.2.2.2.2.1
        have hR2eq : R2 = max 2 ((natEnc W1).length + 1) := rfl
        rw [hR2eq]; dsimp only [W1, computeSieveParams, ParamL] at hwL ⊢; omega
      have hR2_6 : (R2 + 1) ^ 6 ≤ 10 ^ 6 * (ParamL N) ^ 6 := by
        calc _ ≤ (10 * ParamL N) ^ 6 := Nat.pow_le_pow_left hR2_le 6
          _ = 10 ^ 6 * (ParamL N) ^ 6 := by ring
      have hprod : 2 ^ R2 * (R2 + 1) ^ 6 ≤ (112 * (ParamL N) ^ 2) * (10 ^ 6 * (ParamL N) ^ 6) :=
        Nat.mul_le_mul h2R2 hR2_6
      have h18 : 1 ≤ (ParamL N) ^ 8 := Nat.one_le_pow 8 (ParamL N) hL1
      have hexp : (112 * (ParamL N) ^ 2) * (10 ^ 6 * (ParamL N) ^ 6) = 112000000 * (ParamL N) ^ 8 := by ring
      dsimp only [ParamT]; omega
    · intro N
      have hb := param_bitlens_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hwL := hb.2.2.2.2.2.2.1
      have hR2_le : (computeSieveParams N).R2 + 1 ≤ 10 * ParamL N := by
        dsimp only [computeSieveParams, ParamL] at hwL ⊢; omega
      have hsqR : ((computeSieveParams N).R2 + 1) ^ 2 ≤ 100 * (ParamL N) ^ 2 := by
        calc _ ≤ (10 * ParamL N) ^ 2 := Nat.pow_le_pow_left hR2_le 2
          _ = 100 * (ParamL N) ^ 2 := by ring
      have h12 : 1 ≤ (ParamL N) ^ 2 := Nat.one_le_pow 2 (ParamL N) hL1
      dsimp only [ParamS]; omega
    · intro N
      have hb := param_bitlens_le N; have hL1 : 1 ≤ ParamL N := by dsimp only [ParamL]; omega
      have hwL := hb.2.2.2.2.2.2.1
      have hR2_le : (computeSieveParams N).R2 + 1 ≤ 10 * ParamL N := by
        dsimp only [computeSieveParams, ParamL] at hwL ⊢; omega
      omega
  pmCastF computeSieveParams_irredF2_def ⟨m, hm⟩

/-- Single-pass bundled construction of `tmComputeSieveParams M` together with its flat
`(T, S, L)` complexity certificate `HasTSO`. -/
private noncomputable def tmComputeSieveParamsBundled
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    let L : ℕ → ℕ := fun N => (natEnc N).length + 1
    { m : TM2Spec natEnc paramsEnc computeSieveParams //
      HasTSO
        (fun N => (L N) ^ 8 + L N * mulTimeBound M (5000 * L N))
        (fun N => (L N) ^ 2 + mulTimeBound M (5000 * L N) * maxPushCount M.tm)
        L m } :=
  let hV := validTSO_param M
  let mG1 := TM2Spec.pair (TM2Spec.pair (pmN M).1 (pmN1 M).1) (TM2Spec.pair (pmN2 M).1 (pmN3 M).1)
  let hG1 := hasTSO_pair hV (hasTSO_pair hV (pmN M).2 (pmN1 M).2) (hasTSO_pair hV (pmN2 M).2 (pmN3 M).2)
  let mG2 := TM2Spec.pair (TM2Spec.pair (pmW1 M).1 (pmW2 M).1) (TM2Spec.pair (pmW3 M).1 (pmQ M).1)
  let hG2 := hasTSO_pair hV (hasTSO_pair hV (pmW1 M).2 (pmW2 M).2) (hasTSO_pair hV (pmW3 M).2 (pmQ M).2)
  let mG3 := TM2Spec.pair (TM2Spec.pair (pmR1 M).1 (pmR2 M).1) (TM2Spec.pair (pmR3 M).1 (pmR4 M).1)
  let hG3 := hasTSO_pair hV (hasTSO_pair hV (pmR1 M).2 (pmR2 M).2) (hasTSO_pair hV (pmR3 M).2 (pmR4 M).2)
  let mG4 := TM2Spec.pair (TM2Spec.pair (pmB1 M).1 (pmB2 M).1) (TM2Spec.pair (pmL1 M).1 (pm_n M).1)
  let hG4 := hasTSO_pair hV (hasTSO_pair hV (pmB1 M).2 (pmB2 M).2) (hasTSO_pair hV (pmL1 M).2 (pm_n M).2)
  let mG5 := TM2Spec.pair (TM2Spec.pair (pmRhoW1 M).1 (pmK M).1) (TM2Spec.pair (pmL0 M).1 (pmNbase M).1)
  let hG5 := hasTSO_pair hV (hasTSO_pair hV (pmRhoW1 M).2 (pmK M).2) (hasTSO_pair hV (pmL0 M).2 (pmNbase M).2)
  let mTuple : TM2Spec natEnc paramsTupleEnc (fun N => paramsToTuple (computeSieveParams N)) :=
    TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mG1 mG2) (TM2Spec.pair mG3 mG4)) (TM2Spec.pair mG5 (pmIrred M).1)
  let hTuple : HasTSO (ParamT M) (ParamS M) ParamL mTuple :=
    hasTSO_pair hV (hasTSO_pair hV (hasTSO_pair hV hG1 hG2) (hasTSO_pair hV hG3 hG4))
      (hasTSO_pair hV hG5 (pmIrred M).2)
  let mMapped := tmMapOut tupleToParams mTuple (fun t => by dsimp only [paramsEnc]; rw [paramsToTuple_tupleToParams])
  let hEq : ∀ N, tupleToParams (paramsToTuple (computeSieveParams N)) = computeSieveParams N :=
    fun N => tupleToParams_paramsToTuple (computeSieveParams N)
  ⟨mMapped.weaken hEq mMapped.timeOf mMapped.spaceOf (fun _ => le_rfl) (fun _ => le_rfl),
    hasTSO_weaken hEq hTuple⟩

/-- Full deterministic `TM2Spec` machine computing `N ↦ computeSieveParams N` over `paramsEnc`. -/
noncomputable def tmComputeSieveParams
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec natEnc paramsEnc computeSieveParams :=
  (tmComputeSieveParamsBundled M).1

private lemma hasTSO_tmComputeSieveParams
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    let L : ℕ → ℕ := fun N => (natEnc N).length + 1
    HasTSO
      (fun N => (L N) ^ 8 + L N * mulTimeBound M (5000 * L N))
      (fun N => (L N) ^ 2 + mulTimeBound M (5000 * L N) * maxPushCount M.tm)
      L
      (tmComputeSieveParams M) :=
  (tmComputeSieveParamsBundled M).2

/-- Flat polynomial-in-`|N|` time bound for `tmComputeSieveParams M`:
`O((|N|+1)^8 + (|N|+1) * mulTimeBound M (5000 * (|N|+1)))` uniformly for ALL `N : ℕ`. -/
theorem tmComputeSieveParams_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ N : ℕ,
      let L := (natEnc N).length + 1
      (tmComputeSieveParams M).timeOf N ≤ C * (L ^ 8 + L * mulTimeBound M (5000 * L)) := by
  rcases hasTSO_tmComputeSieveParams M with ⟨C, hC⟩
  exact ⟨C, fun N => (hC N).1⟩

/-- Flat polynomial-in-`|N|` space bound for `tmComputeSieveParams M`:
`O((|N|+1)^2 + mulTimeBound M (5000 * (|N|+1)) * maxPushCount M.tm)` uniformly for ALL `N : ℕ`. -/
theorem tmComputeSieveParams_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ N : ℕ,
      let L := (natEnc N).length + 1
      (tmComputeSieveParams M).spaceOf N ≤ C * (L ^ 2 + mulTimeBound M (5000 * L) * maxPushCount M.tm) := by
  rcases hasTSO_tmComputeSieveParams M with ⟨C, hC⟩
  exact ⟨C, fun N => (hC N).2.1⟩

/-- Output bit-length bound for `paramsEnc (computeSieveParams N)`: linear `O(|N| + 1)`. -/
theorem paramsEnc_computeSieveParams_length_le :
    ∃ C : ℕ, ∀ N : ℕ, (paramsEnc (computeSieveParams N)).length ≤ C * ((natEnc N).length + 1) := by
  -- Use `param_bitlens_le` directly (no multiplier needed!).
  refine ⟨100000, fun N => ?_⟩
  set L := (natEnc N).length + 1
  have hL1 : 1 ≤ L := by omega
  have hb := param_bitlens_le N
  set p := computeSieveParams N
  have hQ : (natEnc p.Q).length ≤ 1510 * L := le_trans (natEnc_length_div_le p.W3 p.W1) hb.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1 : (natEnc p.R1).length ≤ 4 * L := by
    have h2 := hb.2.1; dsimp only [p, computeSieveParams]
    by_cases h : 1 ≤ approxLog (approxLog N)
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega), natEnc_length_one]; omega
  have hR2 : (natEnc p.R2).length ≤ 10 * L := by
    have hw := hb.2.2.2.2.2.2.1; dsimp only [p, computeSieveParams]
    exact le_trans (natEnc_length_le_self _) (by omega)
  have hR3 : (natEnc p.R3).length ≤ 14 * L := by
    have hc : (natEnc (3 * cParam + 15)).length ≤ 10 := by decide
    have hm := natEnc_length_mul_le (3 * cParam + 15) p.R1
    have hEq : p.R3 = (3 * cParam + 15) * p.R1 := rfl
    rw [hEq]; omega
  have hR4 : (natEnc p.R4).length ≤ 14 * L := by
    have hc : (natEnc (3 * cParam + 22)).length ≤ 10 := by decide
    have hm := natEnc_length_mul_le (3 * cParam + 22) p.R1
    have hEq : p.R4 = (3 * cParam + 22) * p.R1 := rfl
    rw [hEq]; omega
  have hB1 : (natEnc p.B1).length ≤ 28 * L := by
    have hm1 := natEnc_length_mul_le 2 p.R2
    have hm2 := natEnc_length_mul_le (2 * p.R2) p.R3
    have h2 : (natEnc 2).length = 2 := rfl
    have hEq : p.B1 = 2 * p.R2 * p.R3 := rfl
    rw [hEq]; omega
  have hB2 : (natEnc p.B2).length ≤ 2 * L := by
    have h1 := hb.1; have hd := natEnc_length_div_le p.N1hat (12 * p.R4)
    have hEq : p.B2 = max 1 (p.N1hat / (12 * p.R4)) := rfl
    rw [hEq]
    by_cases h : 1 ≤ p.N1hat / (12 * p.R4)
    · rw [max_eq_right h]; exact le_trans hd h1
    · rw [max_eq_left (by omega), natEnc_length_one]; omega
  have h2B2W3 : (natEnc (2 * p.B2 * p.W3)).length ≤ 1520 * L := by
    have hm1 := natEnc_length_mul_le 2 p.B2
    have hm2 := natEnc_length_mul_le (2 * p.B2) p.W3
    have h2 : (natEnc 2).length = 2 := rfl
    have hW3 : (natEnc p.W3).length ≤ 1510 * L := hb.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hL1 : (natEnc p.L1).length ≤ 3080 * L := by
    have hst : (natEnc (2 * p.R1 * p.B2 * p.W3)).length ≤ 1530 * L := by
      have hrew : 2 * p.R1 * p.B2 * p.W3 = p.R1 * (2 * p.B2 * p.W3) := by ring
      rw [hrew]; have := natEnc_length_mul_le p.R1 (2 * p.B2 * p.W3); omega
    have hq : (natEnc ((N + 1 + (2 * p.R1 * p.B2 * p.W3 - 1)) / (2 * p.R1 * p.B2 * p.W3))).length ≤ 1540 * L := by
      have hd := natEnc_length_div_le (N + 1 + (2 * p.R1 * p.B2 * p.W3 - 1)) (2 * p.R1 * p.B2 * p.W3)
      have ha1 := natEnc_length_add_le (N + 1) (2 * p.R1 * p.B2 * p.W3 - 1)
      have ha2 := natEnc_length_add_le N 1
      have hs1 := natEnc_length_sub_le (2 * p.R1 * p.B2 * p.W3) 1
      rw [natEnc_length_one] at ha2; dsimp only [L] at *; omega
    have hm := natEnc_length_mul_le (2 * p.B2 * p.W3) ((N + 1 + (2 * p.R1 * p.B2 * p.W3 - 1)) / (2 * p.R1 * p.B2 * p.W3))
    have hEq : p.L1 = 2 * p.B2 * p.W3 * ((N + 1 + (2 * p.R1 * p.B2 * p.W3 - 1)) / (2 * p.R1 * p.B2 * p.W3)) := rfl
    rw [hEq]; omega
  have hn : (natEnc p.n).length ≤ 3090 * L := by
    have hm := natEnc_length_mul_le p.R1 p.L1
    have hEq : p.n = p.R1 * p.L1 := rfl
    rw [hEq]; omega
  have hrho : (natEnc p.rhoW1).length ≤ 9 * L := by
    have h1 := natEnc_length_mono (rhoBounded_le p.W1 (2 * (p.N1hat / 2000 + 1) + 2))
    have hw : (natEnc p.W1).length ≤ 8 * L := hb.2.2.2.2.2.2.1
    have hEq : p.rhoW1 = rhoBounded p.W1 (2 * (p.N1hat / 2000 + 1) + 2) := rfl
    rw [hEq]
    by_cases h : 1 ≤ p.W1
    · rw [max_eq_right h] at h1; omega
    · rw [max_eq_left (by omega), natEnc_length_one] at h1; omega
  have hK : (natEnc p.K).length ≤ 9 * L := by
    have hw : (natEnc p.W1).length ≤ 8 * L := hb.2.2.2.2.2.2.1
    have hd := natEnc_length_div_le p.W1 (p.rhoW1 * p.R1 ^ 6)
    have hEq : p.K = max 1 (p.W1 / (p.rhoW1 * p.R1 ^ 6)) := rfl
    rw [hEq]
    by_cases h : 1 ≤ p.W1 / (p.rhoW1 * p.R1 ^ 6)
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega), natEnc_length_one]; omega
  have hL0 : (natEnc p.L0).length ≤ 3090 * L := by
    have hst : (natEnc (2 * p.K * p.B2 * p.W3)).length ≤ 1540 * L := by
      have hrew : 2 * p.K * p.B2 * p.W3 = p.K * (2 * p.B2 * p.W3) := by ring
      rw [hrew]; have := natEnc_length_mul_le p.K (2 * p.B2 * p.W3); omega
    have hq : (natEnc ((N + 1 + (2 * p.K * p.B2 * p.W3 - 1)) / (2 * p.K * p.B2 * p.W3))).length ≤ 1550 * L := by
      have hd := natEnc_length_div_le (N + 1 + (2 * p.K * p.B2 * p.W3 - 1)) (2 * p.K * p.B2 * p.W3)
      have ha1 := natEnc_length_add_le (N + 1) (2 * p.K * p.B2 * p.W3 - 1)
      have ha2 := natEnc_length_add_le N 1
      have hs1 := natEnc_length_sub_le (2 * p.K * p.B2 * p.W3) 1
      rw [natEnc_length_one] at ha2; dsimp only [L] at *; omega
    have hm := natEnc_length_mul_le (2 * p.B2 * p.W3) ((N + 1 + (2 * p.K * p.B2 * p.W3 - 1)) / (2 * p.K * p.B2 * p.W3))
    have hEq : p.L0 = 2 * p.B2 * p.W3 * ((N + 1 + (2 * p.K * p.B2 * p.W3 - 1)) / (2 * p.K * p.B2 * p.W3)) := rfl
    rw [hEq]; omega
  have hNbase : (natEnc p.Nbase).length ≤ 3092 * L := by
    have hm := natEnc_length_add_le p.L0 p.L0
    have hEq : p.Nbase = 2 * p.L0 := rfl
    rw [hEq, two_mul]; omega
  have hIrred : (natEnc p.irredF2).length ≤ 10 * L := by
    have hspec := computeSieveParams_irredF2_spec N
    have hne : p.irredF2 ≠ 0 := by
      have h1 : 1 ≤ 2 ^ p.R2 := Nat.one_le_pow _ _ (by decide)
      have h2 := hspec.1; dsimp only [p] at *; omega
    have hlog := Nat.log_lt_of_lt_pow hne hspec.2.1
    rw [natEnc_length_eq_log2_add_one hne]
    have hw := hb.2.2.2.2.2.2.1; dsimp only [p, computeSieveParams] at hlog ⊢; omega
  simp only [paramsEnc, paramsTupleEnc, paramsToTuple, nat4Enc, nat2Enc, pairBitEnc_length]
  have hN_len : (natEnc p.N).length ≤ L := by dsimp only [p, computeSieveParams, L]; omega
  have hN1 := hb.1; have hN2 := hb.2.1; have hN3 := hb.2.2.1
  have hW1 := hb.2.2.2.2.2.2.1; have hW2 := hb.2.2.2.2.2.2.2.2.2.1; have hW3 := hb.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [p, computeSieveParams] at hQ hR1 hR2 hR3 hR4 hB1 hB2 hL1 hn hrho hK hL0 hNbase hIrred hN_len ⊢
  omega

/-- Asymptotic corollary: under `MulInTime κ` (`κ > 0`), both the time and working space of
`tmComputeSieveParams M` are `O((Real.log N)^8)` (and hence `o(N / (Real.log N)^2)`). -/
theorem tmComputeSieveParams_isLittleO_of_mulInTime {κ : ℝ} (hκ : 0 < κ) (hMul : MulInTime κ) :
    ∃ M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2),
      ((fun N : ℕ => ((tmComputeSieveParams M).timeOf N : ℝ)) =o[atTop]
        (fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ)) ^ 2)) ∧
      ((fun N : ℕ => ((tmComputeSieveParams M).spaceOf N : ℝ)) =o[atTop]
        (fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ)) ^ 2)) := by
  obtain ⟨M, hM_O⟩ := mulInTime_gives_mulTimeBound hκ hMul
  refine ⟨M, ?_, ?_⟩
  · -- First show `mulTimeBound M (5000 * L) ≤ C' * L^2` eventually, so `timeOf N ≤ C'' * (log N)^8`!
    obtain ⟨Cm, hCm_pos, hCm⟩ := hM_O.exists_pos
    obtain ⟨Ct, hCt⟩ := tmComputeSieveParams_timeOf_le M
    -- `((log N)^10) / N → 0`, which gives `((log N)^8) =o (N / (log N)^2)`!
    have hlog10 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 10 / (N : ℝ)) atTop (nhds 0) := by
      have h : Tendsto (fun x : ℝ => (Real.log x) ^ 10 / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 10 one_ne_zero
      exact h.comp tendsto_natCast_atTop_atTop
    have hEvM : ∀ᶠ N : ℕ in atTop,
        (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ) ≤
          Cm * ((5000 * ((natEnc N).length + 1) : ℕ) : ℝ) ^ 2 := by
      have hTend : Tendsto (fun N : ℕ => 5000 * ((natEnc N).length + 1)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => by
          obtain ⟨N0, hN0⟩ := Filter.tendsto_atTop_atTop.mp tendsto_encodeNatBool_length_atTop b
          exact ⟨N0, fun N hN => by
            have hle : b ≤ (natEnc N).length := hN0 N hN
            omega⟩
      have hEv := hTend.eventually (hCm.bound.and (eventually_ge_atTop 2))
      filter_upwards [hEv] with N ⟨hb, hge2⟩
      set k := 5000 * ((natEnc N).length + 1)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogk_ge0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) := by
        have := Real.add_one_le_exp (Real.log (k : ℝ)); rw [Real.exp_log hk_pos] at this; linarith
      have hrpow_le : (Real.log (k : ℝ)) ^ (1 - κ) ≤ (k : ℝ) := by
        by_cases h1 : 1 ≤ Real.log (k : ℝ)
        · calc (Real.log (k : ℝ)) ^ (1 - κ) ≤ (Real.log (k : ℝ)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
            _ = Real.log (k : ℝ) := Real.rpow_one _
            _ ≤ (k : ℝ) := hlogk_le
        · push Not at h1
          have hge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          by_cases h0 : Real.log (k : ℝ) = 0
          · rw [h0]
            by_cases h1k : 1 - κ = 0
            · rw [h1k, Real.rpow_zero]; exact hge1
            · rw [Real.zero_rpow h1k]; linarith
          · have hpos : 0 < Real.log (k : ℝ) := lt_of_le_of_ne hlogk_ge0 (Ne.symm h0)
            by_cases hexp : 0 ≤ 1 - κ
            · calc (Real.log (k : ℝ)) ^ (1 - κ) ≤ (1 : ℝ) ^ (1 - κ) :=
                    Real.rpow_le_rpow hpos.le h1.le hexp
                _ = 1 := Real.one_rpow _
                _ ≤ (k : ℝ) := hge1
            · -- Since `k ≥ 2`, `log k ≥ log 2 > 0.5`; wait: `k = 5000 * (|N|+1) ≥ 5000`, so `log k ≥ 1` ALWAYS!
              exfalso
              have hk5000 : (5000 : ℝ) ≤ (k : ℝ) := by
                have : 5000 ≤ k := by dsimp only [k]; omega
                exact_mod_cast this
              have h3 : Real.exp 1 < 5000 := by linarith [Real.exp_one_lt_d9]
              have h4 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 hk5000)
              rw [Real.log_exp] at h4
              linarith
      have hnorm : |(mulTimeBound M k : ℝ)| ≤ Cm * |(k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)| := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb; exact hb
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)] at hnorm
      calc (mulTimeBound M k : ℝ) ≤ Cm * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := hnorm
        _ ≤ Cm * ((k : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hk_pos.le) hCm_pos.le
        _ = Cm * (k : ℝ) ^ 2 := by ring
    -- Convert to `=o[atTop] (fun N => N / (log N)^2)` via `Asymptotics.isLittleO_iff`
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hCtot_pos : (0 : ℝ) < ((Ct : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2) * (3 : ℝ) ^ 8 := by positivity
    have hsm := hlog10.eventually (Iio_mem_nhds (by positivity :
      (0 : ℝ) < c / (((Ct : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2) * (3 : ℝ) ^ 8)))
    filter_upwards [hEvM, hsm, tendsto_natCast_log1.eventually (eventually_ge_atTop 10),
      eventually_ge_atTop 2] with N hMN hsmN hl1 hN2
    have hL_le : (((natEnc N).length + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
      have h1 := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega : 1 ≤ N)
      have hlog2_lo : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; dsimp only [log1] at hl1; nlinarith
      push_cast; dsimp only [log1] at hl1; linarith
    set Lr : ℝ := (((natEnc N).length + 1 : ℕ) : ℝ)
    have hLr_ge1 : (1 : ℝ) ≤ Lr := by dsimp only [Lr]; exact_mod_cast (by omega : 1 ≤ (natEnc N).length + 1)
    have hT_cast : ((tmComputeSieveParams M).timeOf N : ℝ) ≤
        (Ct : ℝ) * (Lr ^ 8 + Lr * (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ)) := by
      have h : (tmComputeSieveParams M).timeOf N ≤
          Ct * (((natEnc N).length + 1) ^ 8 + ((natEnc N).length + 1) * mulTimeBound M (5000 * ((natEnc N).length + 1))) :=
        hCt N
      have h' : ((tmComputeSieveParams M).timeOf N : ℝ) ≤
          ((Ct * (((natEnc N).length + 1) ^ 8 + ((natEnc N).length + 1) * mulTimeBound M (5000 * ((natEnc N).length + 1))) : ℕ) : ℝ) :=
        Nat.cast_le.mpr h
      dsimp only [Lr]
      push_cast at h' ⊢
      exact h'
    have hT_poly : ((tmComputeSieveParams M).timeOf N : ℝ) ≤
        ((Ct : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2) * Lr ^ 8 := by
      have h38 : Lr ^ 3 ≤ Lr ^ 8 := pow_le_pow_right₀ hLr_ge1 (by omega)
      have h5000 : ((5000 * ((natEnc N).length + 1) : ℕ) : ℝ) ^ 2 = 5000 ^ 2 * Lr ^ 2 := by
        dsimp only [Lr]; push_cast; ring
      rw [h5000] at hMN
      have hmul : Lr * (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ) ≤
          (Cm + 1) * 5000 ^ 2 * Lr ^ 8 := by
        calc Lr * (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ)
            ≤ Lr * (Cm * (5000 ^ 2 * Lr ^ 2)) := mul_le_mul_of_nonneg_left hMN (by linarith)
          _ = Cm * 5000 ^ 2 * Lr ^ 3 := by ring
          _ ≤ (Cm + 1) * 5000 ^ 2 * Lr ^ 8 := by nlinarith [hCm_pos]
      have hsum : Lr ^ 8 + Lr * (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ) ≤
          (1 + (Cm + 1) * 5000 ^ 2) * Lr ^ 8 := by linarith
      calc ((tmComputeSieveParams M).timeOf N : ℝ)
          ≤ (Ct : ℝ) * ((1 + (Cm + 1) * 5000 ^ 2) * Lr ^ 8) :=
            le_trans hT_cast (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
        _ ≤ ((Ct : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2) * Lr ^ 8 := by
            have : (0 : ℝ) ≤ (1 + (Cm + 1) * 5000 ^ 2) * Lr ^ 8 := by positivity
            nlinarith
    have hLr8 : Lr ^ 8 ≤ (3 : ℝ) ^ 8 * (Real.log (N : ℝ)) ^ 8 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hL_le 8
    have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := by dsimp only [log1] at hl1; linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (by positivity)]
    have hdiv_lt : ((Ct : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2) * (3 : ℝ) ^ 8 *
        (Real.log (N : ℝ)) ^ 10 ≤ c * (N : ℝ) := by
      have h2 := (lt_div_iff₀' hCtot_pos).mp (by
        have : (Real.log (N : ℝ)) ^ 10 / (N : ℝ) <
            c / (((Ct : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2) * (3 : ℝ) ^ 8) := hsmN
        exact this)
      rw [← mul_div_assoc] at h2
      have h3 := (div_lt_iff₀ hN_pos).mp h2
      linarith
    rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (N : ℝ)) ^ 2)]
    calc ((tmComputeSieveParams M).timeOf N : ℝ) * (Real.log (N : ℝ)) ^ 2
        ≤ (((Ct : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2) * ((3 : ℝ) ^ 8 * (Real.log (N : ℝ)) ^ 8)) *
            (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans hT_poly (mul_le_mul_of_nonneg_left hLr8 (by positivity))) (by positivity)
      _ = ((Ct : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2) * (3 : ℝ) ^ 8 * (Real.log (N : ℝ)) ^ 10 := by ring
      _ ≤ c * (N : ℝ) := hdiv_lt
  · -- Same 15-line proof for `spaceOf N`!
    obtain ⟨Cm, hCm_pos, hCm⟩ := hM_O.exists_pos
    obtain ⟨Cs, hCs⟩ := tmComputeSieveParams_spaceOf_le M
    have hlog4 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) atTop (nhds 0) := by
      have h : Tendsto (fun x : ℝ => (Real.log x) ^ 4 / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
      exact h.comp tendsto_natCast_atTop_atTop
    have hEvM : ∀ᶠ N : ℕ in atTop,
        (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ) ≤
          Cm * ((5000 * ((natEnc N).length + 1) : ℕ) : ℝ) ^ 2 := by
      have hTend : Tendsto (fun N : ℕ => 5000 * ((natEnc N).length + 1)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => by
          obtain ⟨N0, hN0⟩ := Filter.tendsto_atTop_atTop.mp tendsto_encodeNatBool_length_atTop b
          exact ⟨N0, fun N hN => by
            have hle : b ≤ (natEnc N).length := hN0 N hN
            omega⟩
      have hEv := hTend.eventually (hCm.bound.and (eventually_ge_atTop 2))
      filter_upwards [hEv] with N ⟨hb, hge2⟩
      set k := 5000 * ((natEnc N).length + 1)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) := by
        have := Real.add_one_le_exp (Real.log (k : ℝ)); rw [Real.exp_log hk_pos] at this; linarith
      have hk5000 : (5000 : ℝ) ≤ (k : ℝ) := by
        have : 5000 ≤ k := by dsimp only [k]; omega
        exact_mod_cast this
      have hlogk_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
        have h3 : Real.exp 1 < 5000 := by linarith [Real.exp_one_lt_d9]
        have h4 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 hk5000)
        rw [Real.log_exp] at h4; linarith
      have hrpow_le : (Real.log (k : ℝ)) ^ (1 - κ) ≤ (k : ℝ) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le hlogk_ge1 (by linarith : 1 - κ ≤ (1 : ℝ)))
          (by rw [Real.rpow_one]; exact hlogk_le)
      have hnorm : |(mulTimeBound M k : ℝ)| ≤ Cm * |(k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)| := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb; exact hb
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)] at hnorm
      calc (mulTimeBound M k : ℝ) ≤ Cm * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := hnorm
        _ ≤ Cm * ((k : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hk_pos.le) hCm_pos.le
        _ = Cm * (k : ℝ) ^ 2 := by ring
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set Ksp : ℝ := ((Cs : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2 * ((maxPushCount M.tm : ℝ) + 1)) * (3 : ℝ) ^ 2
    have hKsp_pos : (0 : ℝ) < Ksp := by positivity
    have hsm := hlog4.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < c / Ksp))
    filter_upwards [hEvM, hsm, tendsto_natCast_log1.eventually (eventually_ge_atTop 10),
      eventually_ge_atTop 2] with N hMN hsmN hl1 hN2
    have hL_le : (((natEnc N).length + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
      have h1 := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega : 1 ≤ N)
      have hlog2_lo : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; dsimp only [log1] at hl1; nlinarith
      push_cast; dsimp only [log1] at hl1; linarith
    set Lr : ℝ := (((natEnc N).length + 1 : ℕ) : ℝ)
    have hS_cast : ((tmComputeSieveParams M).spaceOf N : ℝ) ≤
        (Cs : ℝ) * (Lr ^ 2 + (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ) * (maxPushCount M.tm : ℝ)) := by
      have h : (tmComputeSieveParams M).spaceOf N ≤
          Cs * (((natEnc N).length + 1) ^ 2 + mulTimeBound M (5000 * ((natEnc N).length + 1)) * maxPushCount M.tm) :=
        hCs N
      have h' : ((tmComputeSieveParams M).spaceOf N : ℝ) ≤
          ((Cs * (((natEnc N).length + 1) ^ 2 + mulTimeBound M (5000 * ((natEnc N).length + 1)) * maxPushCount M.tm) : ℕ) : ℝ) :=
        Nat.cast_le.mpr h
      dsimp only [Lr]
      push_cast at h' ⊢
      exact h'
    have h5000 : ((5000 * ((natEnc N).length + 1) : ℕ) : ℝ) ^ 2 = 5000 ^ 2 * Lr ^ 2 := by
      dsimp only [Lr]; push_cast; ring
    rw [h5000] at hMN
    have hS_poly : ((tmComputeSieveParams M).spaceOf N : ℝ) ≤
        Ksp * (Real.log (N : ℝ)) ^ 2 := by
      have hmul : (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ) * (maxPushCount M.tm : ℝ) ≤
          (Cm + 1) * 5000 ^ 2 * ((maxPushCount M.tm : ℝ) + 1) * Lr ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hMN (Nat.cast_nonneg (maxPushCount M.tm))
        nlinarith [hCm_pos, sq_nonneg Lr]
      have hsum : Lr ^ 2 + (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ) * (maxPushCount M.tm : ℝ) ≤
          (1 + (Cm + 1) * 5000 ^ 2 * ((maxPushCount M.tm : ℝ) + 1)) * Lr ^ 2 := by linarith
      have hLr2 : Lr ^ 2 ≤ (3 : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hL_le 2
      calc ((tmComputeSieveParams M).spaceOf N : ℝ)
          ≤ (Cs : ℝ) * ((1 + (Cm + 1) * 5000 ^ 2 * ((maxPushCount M.tm : ℝ) + 1)) * Lr ^ 2) :=
            le_trans hS_cast (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
        _ ≤ ((Cs : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2 * ((maxPushCount M.tm : ℝ) + 1)) * Lr ^ 2 := by
            have : (0 : ℝ) ≤ (1 + (Cm + 1) * 5000 ^ 2 * ((maxPushCount M.tm : ℝ) + 1)) * Lr ^ 2 := by positivity
            nlinarith
        _ ≤ ((Cs : ℝ) + 1) * (1 + (Cm + 1) * 5000 ^ 2 * ((maxPushCount M.tm : ℝ) + 1)) *
              ((3 : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hLr2 (by positivity)
        _ = Ksp * (Real.log (N : ℝ)) ^ 2 := by dsimp only [Ksp]; ring
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := by dsimp only [log1] at hl1; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (by positivity)]
    have hdiv_lt : Ksp * (Real.log (N : ℝ)) ^ 4 ≤ c * (N : ℝ) := by
      have h2 := (lt_div_iff₀' hKsp_pos).mp hsmN
      rw [← mul_div_assoc] at h2
      have h3 := (div_lt_iff₀ hN_pos).mp h2
      linarith
    rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (N : ℝ)) ^ 2)]
    calc ((tmComputeSieveParams M).spaceOf N : ℝ) * (Real.log (N : ℝ)) ^ 2
        ≤ (Ksp * (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hS_poly (by positivity)
      _ = Ksp * (Real.log (N : ℝ)) ^ 4 := by ring
      _ ≤ c * (N : ℝ) := hdiv_lt

end PrimeFinTM2.TM2.Main
