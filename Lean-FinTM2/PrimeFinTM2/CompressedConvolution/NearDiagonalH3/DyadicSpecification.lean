import PrimeFinTM2.CompressedConvolution.Generators.PointListSyndromeXor
import PrimeMTM.BlockConvolution

/-!
# H₃ Near-Diagonal Dyadic Stage 2 — Pure Specification, Exactness & Rounding

Formalizes the pure algebraic & fixed-point error theory for **Proposition 1 / Remark 4**
(`H₃` near-diagonal off-diagonal dyadic block splitting, Section 4.3, Eqs. (4.15)–(4.16)):
1. Unique dyadic partition of `0 ≤ σ' < σ < 2^e` across `e` levels (`dyadic_pair_unique`).
2. Packed `4 Q`-stride / `2 Q`-stride polynomial multiplication (`dyadicBlockMulFn`) using
   `PrimeMTM.h3_stage2_slice_packing` and `polyMulFxScaledPairFn_spec_gen`.
3. Two-pass disjoint monotone accumulation (`dyadicLevelPassFn`) using
   `PrimeMTM.h3_two_pass_intervals_disjoint`.
4. Exact complex error bound (`dyadicNodeFlatFn_error_le`) linking `dyadicStage2Fn` to
   `PrimeMTM.horizontal_compressed_identity` and `PrimeMTM.h3_dyadic_block_index_shift`.
5. Exact Stage-3 Bluestein IDFT integer recovery (`dyadic_stage123_exact`) for every
   output block `w < 2 * h` (`w = 2 σ - σ' - 1`).
-/

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

namespace PrimeFinTM2.TM2.CompressedConvolution

/-! ## Section 1: Pure Dyadic Stage 2 Pipeline Definitions -/

/-- Type alias for a single node's sparse residue-value pairs `(tag, z)`. -/
abbrev NodePairs := List (ℕ × FxComplex)
abbrev nodePairsEnc : NodePairs → List Bool := listBitEnc (pairBitEnc natEnc fxComplexEnc)

/-- Filter `uPairs` (sorted by `tag = α * Q + i`) to those with `tag / Q = α`, mapping to `(tag % Q, z)`. -/
def filterUForAlphaStep (ctx : ℕ × ℕ) (p : ℕ × FxComplex) : List (ℕ × FxComplex) :=
  if decide (p.1 / ctx.1 = ctx.2) then [(p.1 % ctx.1, p.2)] else []

def filterUForAlpha (Q α : ℕ) (uPairs : NodePairs) : NodePairs :=
  (listScanMap (fun q : (ℕ × ℕ) × (ℕ × FxComplex) => (q.1, filterUForAlphaStep q.1 q.2)) (Q, α) uPairs).flatten

/-- Expand strictly-ascending `(i, z)` pairs in `[0, Q)` into a length-`Q` `FxComplex` list. -/
def expandUForAlphaStep (p : ℕ × (ℕ × FxComplex)) : ℕ × List FxComplex :=
  let prev := p.1; let i := p.2.1; let z := p.2.2
  (i + 1, List.replicate (i - prev) (0, 0) ++ [z])

def stage2BuildUForAlpha (Q α : ℕ) (uPairs : NodePairs) : List FxComplex :=
  let filt := filterUForAlpha Q α uPairs
  let raw := (listScanMap expandUForAlphaStep 0 (filt ++ [(Q, (0, 0))])).flatten
  raw.take Q

/-- Pack `d` length-`Q` polynomials `U_0, ..., U_{d-1}` at stride `4 * Q` (total length `4 * Q * d`). -/
def dyadicPackU (Q : ℕ) (uSlice : List (List FxComplex)) : List FxComplex :=
  (listScanMap (fun q : List FxComplex × List FxComplex => (q.1, q.2 ++ q.1))
    (List.replicate (3 * Q) (0, 0)) uSlice).flatten

/-- Pack `d` length-`Q` polynomials `V_0, ..., V_{d-1}` reversed at stride `2 * Q`, padded to length `4 * Q * d`. -/
def dyadicPackV (Q d : ℕ) (vSlice : List (List FxComplex)) : List FxComplex :=
  let packed := (listScanMap (fun q : List FxComplex × List FxComplex => (q.1, q.2 ++ q.1))
    (List.replicate Q (0, 0)) vSlice.reverse).flatten
  packed ++ List.replicate (2 * Q * d) (0, 0)

/-- Multiply one dyadic block `(uSlice, v0Slice, v1Slice)` of half-width `d` via
`polyMulFxScaledPairFn` and slice to the `2 * Q * (3 * d - 2)` active output coefficients. -/
def dyadicBlockMulFn (B B3 Q d : ℕ)
    (uSlice v0Slice v1Slice : List (List FxComplex)) : List FxComplex :=
  let uP := dyadicPackU Q uSlice
  let v0P := dyadicPackV Q d v0Slice
  let v1P := dyadicPackV Q d v1Slice
  let prod := polyMulFxScaledPairFn ((B, B3), (uP, (v0P, v1P)))
  prod.take (2 * Q * (3 * d - 2))

/-- Evaluate one block `b < 2^ℓ` at level `ℓ` (`d = 2^(e - 1 - ℓ)`, midpoint `σ0 = (2*b + 1) * d`)
and append `tailPad` zeros. -/
def dyadicBlockAt (B B3 Q d tailPad : ℕ)
    (U_list V0_list V1_list : List (List FxComplex)) (b : ℕ) : List FxComplex :=
  let σ0 := (2 * b + 1) * d
  let uSl := (U_list.drop σ0).take d
  let v0Sl := (V0_list.drop (σ0 - d)).take d
  let v1Sl := (V1_list.drop (σ0 - d)).take d
  dyadicBlockMulFn B B3 Q d uSl v0Sl v1Sl ++ List.replicate tailPad (0, 0)

/-- Evaluate one dyadic level `ℓ < e` (`h = 2^e`, `d = 2^(e - 1 - ℓ)`) in two disjoint passes,
returning a flat `FxComplex` vector of length `4 * Q * h` (`2 * h` slices of length `2 * Q`). -/
def dyadicLevelPassFn (B B3 Q e : ℕ)
    (U_list V0_list V1_list : List (List FxComplex)) (ℓ : ℕ) : List FxComplex :=
  let h := 2 ^ e
  let d := 2 ^ (e - 1 - ℓ)
  if ℓ = 0 then
    List.replicate (2 * Q * d) (0, 0) ++
      dyadicBlockAt B B3 Q d 0 U_list V0_list V1_list 0 ++
      List.replicate (4 * Q) (0, 0)
  else
    let half := 2 ^ (ℓ - 1)
    let gapPad := 2 * Q * (d + 2)
    let pass0 :=
      List.replicate (2 * Q * d) (0, 0) ++
      ((List.range half).map fun m => dyadicBlockAt B B3 Q d gapPad U_list V0_list V1_list (2 * m)).flatten ++
      List.replicate (2 * Q * (h - d)) (0, 0)
    let pass1 :=
      List.replicate (2 * Q * (3 * d)) (0, 0) ++
      ((List.range half).map fun m => dyadicBlockAt B B3 Q d gapPad U_list V0_list V1_list (2 * m + 1)).flatten ++
      List.replicate (2 * Q * (h - 3 * d)) (0, 0)
    fxAddLists (pass0, pass1)

/-- Sum `dyadicLevelPassFn` across all `ℓ < e` for one residue class `α`. -/
def dyadicAlphaLevelsFn (B B3 Q e : ℕ)
    (U_list V0_list V1_list : List (List FxComplex)) : List FxComplex :=
  (List.range e).foldl
    (fun acc ℓ => fxAddLists (acc, dyadicLevelPassFn B B3 Q e U_list V0_list V1_list ℓ))
    (List.replicate (4 * Q * 2 ^ e) (0, 0))

/-- Evaluate one node `k`: fold across all `α ∈ alphas` and chunk into `2 * h` rows of length `2 * Q`. -/
def dyadicNodeFlatFn (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
    (uNode vNode : List NodePairs) : List FxComplex :=
  let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp
  let R2 := cpR2 cp; let P_f2 := cpPf2 cp; let B := cpB cp; let B3 := cpB3 cp
  alphas.foldl (fun acc α =>
    let U_list := uNode.map (stage2BuildUForAlpha Q α)
    let vctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), α))
    let V01 := vNode.map (stage2BuildV01 vctx)
    let V0_list := V01.map Prod.fst
    let V1_list := V01.map Prod.snd
    fxAddLists (acc, dyadicAlphaLevelsFn B B3 Q e U_list V0_list V1_list))
    (List.replicate (4 * Q * 2 ^ e) (0, 0))

def dyadicNodeRowsFn (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
    (uNode vNode : List NodePairs) : List (List FxComplex) :=
  chunkExactFast (2 * 2 ^ e) (2 * cpQ cp) (dyadicNodeFlatFn cp e t alphas uNode vNode)

/-- Full dyadic Stage 2 across all `J` nodes, transposed from `(k < J, w < 2*h)` to `(w < 2*h, k < J)`.
Output entry `w` is a `J × (2 * Q)` matrix ready to pass directly into `stage3Fn`! -/
def dyadicStage2Fn (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
    (uByNode vByNode : List (List NodePairs)) : List (List (List FxComplex)) :=
  let J := cpJ cp
  let twoH := 2 * 2 ^ e
  let rowsByNode := (uByNode.zip vByNode).map fun uv => dyadicNodeRowsFn cp e t alphas uv.1 uv.2
  let transposed := matTransposeD [] J twoH rowsByNode.flatten
  chunkExactFast twoH J transposed

/-! ## Section 2: Unique Dyadic Partition & Helper Specifications -/

/-- **Unique Dyadic Partition (`dyadic_pair_unique`):**
Every off-diagonal pair `0 ≤ σ' < σ < 2^e` (`e ≥ 1`) belongs to a UNIQUE level `ℓ < e` and
UNIQUE block `b < 2^ℓ` with midpoint `σ0 = (2 * b + 1) * 2^(e - 1 - ℓ)` such that
`σ0 - 2^(e - 1 - ℓ) ≤ σ' < σ0 ≤ σ < σ0 + 2^(e - 1 - ℓ)`. -/
lemma dyadic_pair_unique {e : ℕ} (he : 1 ≤ e) {σ' σ : ℕ} (h1 : σ' < σ) (h2 : σ < 2 ^ e) :
    ∃! p : ℕ × ℕ, p.1 < e ∧ p.2 < 2 ^ p.1 ∧
      let d := 2 ^ (e - 1 - p.1)
      let σ0 := (2 * p.2 + 1) * d
      σ0 - d ≤ σ' ∧ σ' < σ0 ∧ σ0 ≤ σ ∧ σ < σ0 + d := by
  induction e generalizing σ' σ with
  | zero => omega
  | succ e' ih =>
    by_cases he0 : e' = 0
    · subst he0
      refine ⟨(0, 0), by simp; omega, ?_⟩
      rintro ⟨ℓ, b⟩ ⟨hℓ, hb, hcond⟩
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      have hb0 : b = 0 := by simpa using hb
      subst hb0; rfl
    · have he' : 1 ≤ e' := by omega
      set d0 := 2 ^ e'
      have hpow : 2 ^ (e' + 1) = 2 * d0 := by dsimp only [d0]; ring
      by_cases hcross : σ' < d0 ∧ d0 ≤ σ
      · -- Crosses top midpoint `d0` ⇒ uniquely `(0, 0)`!
        refine ⟨(0, 0), ?_, ?_⟩
        · dsimp only
          have hsub : e' + 1 - 1 - 0 = e' := by omega
          rw [hsub]; change 0 < e' + 1 ∧ 0 < 1 ∧ _
          refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩ <;> dsimp only [d0] at hcross h2 ⊢ <;> omega
        · rintro ⟨ℓ, b⟩ ⟨hℓ, hb, hcond⟩
          by_cases hℓ0 : ℓ = 0
          · subst hℓ0; have hb0 : b = 0 := by simpa using hb
            subst hb0; rfl
          · -- If `ℓ ≥ 1`, then `σ0 = (2*b + 1) * d` with `d ≤ d0/2`; interval `[σ0 - d, σ0 + d)`
            -- lies wholly in `[0, d0)` or wholly in `[d0, 2*d0)`, contradicting `σ' < d0 ≤ σ`!
            exfalso
            dsimp only at hcond
            set d := 2 ^ (e' + 1 - 1 - ℓ)
            have hpow_split : 2 ^ (ℓ - 1) * (2 * d) = d0 := by
              dsimp only [d, d0]
              have : 2 ^ (ℓ - 1) * (2 * 2 ^ (e' + 1 - 1 - ℓ)) = 2 ^ ((ℓ - 1) + 1 + (e' + 1 - 1 - ℓ)) := by ring
              rw [this]; congr 1; omega
            have hpos_d : 1 ≤ d := Nat.one_le_two_pow
            by_cases hb_lo : b < 2 ^ (ℓ - 1)
            · have hle : (b + 1) * (2 * d) ≤ d0 := by
                calc (b + 1) * (2 * d) ≤ 2 ^ (ℓ - 1) * (2 * d) := Nat.mul_le_mul_right _ hb_lo
                  _ = d0 := hpow_split
              have : (2 * b + 1) * d + d = (b + 1) * (2 * d) := by ring
              omega
            · have hge : d0 ≤ b * (2 * d) := by
                calc d0 = 2 ^ (ℓ - 1) * (2 * d) := hpow_split.symm
                  _ ≤ b * (2 * d) := Nat.mul_le_mul_right _ (by omega)
              have hsub_d : (2 * b + 1) * d = b * (2 * d) + d := by ring
              omega
      · by_cases hboth_lo : σ < d0
        · -- Both in `[0, d0)` ⇒ uniquely `(ℓ' + 1, b')` from IH!
          obtain ⟨⟨ℓ', b'⟩, hok, huniq⟩ := ih he' h1 hboth_lo
          refine ⟨(ℓ' + 1, b'), ?_, ?_⟩
          · dsimp only at hok ⊢
            have hsub : e' + 1 - 1 - (ℓ' + 1) = e' - 1 - ℓ' := by omega
            rw [hsub]
            refine ⟨by omega, ?_, hok.2.2⟩
            have : 2 ^ ℓ' ≤ 2 ^ (ℓ' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · rintro ⟨ℓ, b⟩ ⟨hℓ, hb, hcond⟩
            dsimp only at hcond
            by_cases hℓ0 : ℓ = 0
            · subst hℓ0; have hb0 : b = 0 := by simpa using hb
              subst hb0
              have hsub : e' + 1 - 1 - 0 = e' := by omega
              rw [hsub] at hcond; dsimp only [d0] at hboth_lo; omega
            · obtain ⟨ℓ1, rfl⟩ : ∃ ℓ1, ℓ = ℓ1 + 1 := ⟨ℓ - 1, by omega⟩
              have hsub : e' + 1 - 1 - (ℓ1 + 1) = e' - 1 - ℓ1 := by omega
              rw [hsub] at hcond
              have hb_lt : b < 2 ^ ℓ1 := by
                by_contra hge; push Not at hge
                have hd_pow : 2 ^ ℓ1 * (2 * 2 ^ (e' - 1 - ℓ1)) = d0 := by
                  dsimp only [d0]
                  have : 2 ^ ℓ1 * (2 * 2 ^ (e' - 1 - ℓ1)) = 2 ^ (ℓ1 + 1 + (e' - 1 - ℓ1)) := by ring
                  rw [this]; congr 1; omega
                have h1' : d0 ≤ b * (2 * 2 ^ (e' - 1 - ℓ1)) := by
                  rw [← hd_pow]; exact Nat.mul_le_mul_right _ hge
                have h2' : (2 * b + 1) * 2 ^ (e' - 1 - ℓ1) ≥ b * (2 * 2 ^ (e' - 1 - ℓ1)) := by
                  have : (2 * b + 1) * 2 ^ (e' - 1 - ℓ1) = b * (2 * 2 ^ (e' - 1 - ℓ1)) + 2 ^ (e' - 1 - ℓ1) := by ring
                  omega
                omega
              have heq := huniq (ℓ1, b) ⟨by omega, hb_lt, hcond⟩
              injection heq with h1e h2e
              exact Prod.ext (by omega) h2e
        · -- Both in `[d0, 2*d0)` ⇒ uniquely `(ℓ' + 1, b' + 2^ℓ')` from IH!
          have hlo' : d0 ≤ σ' := by omega
          have hlo : d0 ≤ σ := by omega
          obtain ⟨⟨ℓ', b'⟩, hok, huniq⟩ := ih he' (by omega : σ' - d0 < σ - d0) (by omega : σ - d0 < d0)
          refine ⟨(ℓ' + 1, b' + 2 ^ ℓ'), ?_, ?_⟩
          · dsimp only at hok ⊢
            have hsub : e' + 1 - 1 - (ℓ' + 1) = e' - 1 - ℓ' := by omega
            rw [hsub]
            have hpow_l : 2 ^ ℓ' * (2 * 2 ^ (e' - 1 - ℓ')) = d0 := by
              dsimp only [d0]
              have : 2 ^ ℓ' * (2 * 2 ^ (e' - 1 - ℓ')) = 2 ^ (ℓ' + 1 + (e' - 1 - ℓ')) := by ring
              rw [this]; congr 1; omega
            have hshift : (2 * (b' + 2 ^ ℓ') + 1) * 2 ^ (e' - 1 - ℓ') =
                d0 + (2 * b' + 1) * 2 ^ (e' - 1 - ℓ') := by
              rw [← hpow_l]; ring
            rw [hshift]
            have hpow_succ : 2 ^ (ℓ' + 1) = 2 ^ ℓ' + 2 ^ ℓ' := by ring
            have hd_le : 2 ^ (e' - 1 - ℓ') ≤ (2 * b' + 1) * 2 ^ (e' - 1 - ℓ') :=
              Nat.le_mul_of_pos_left _ (by omega)
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          · rintro ⟨ℓ, b⟩ ⟨hℓ, hb, hcond⟩
            dsimp only at hcond
            by_cases hℓ0 : ℓ = 0
            · subst hℓ0; have hb0 : b = 0 := by simpa using hb
              subst hb0
              have hsub : e' + 1 - 1 - 0 = e' := by omega
              rw [hsub] at hcond; dsimp only [d0] at hlo'; omega
            · obtain ⟨ℓ1, rfl⟩ : ∃ ℓ1, ℓ = ℓ1 + 1 := ⟨ℓ - 1, by omega⟩
              have hsub : e' + 1 - 1 - (ℓ1 + 1) = e' - 1 - ℓ1 := by omega
              rw [hsub] at hcond
              have hpow_l : 2 ^ ℓ1 * (2 * 2 ^ (e' - 1 - ℓ1)) = d0 := by
                dsimp only [d0]
                have : 2 ^ ℓ1 * (2 * 2 ^ (e' - 1 - ℓ1)) = 2 ^ (ℓ1 + 1 + (e' - 1 - ℓ1)) := by ring
                rw [this]; congr 1; omega
              have hb_ge : 2 ^ ℓ1 ≤ b := by
                by_contra hlt; push Not at hlt
                have h1' : (b + 1) * (2 * 2 ^ (e' - 1 - ℓ1)) ≤ d0 := by
                  rw [← hpow_l]; exact Nat.mul_le_mul_right _ hlt
                have h2' : (2 * b + 1) * 2 ^ (e' - 1 - ℓ1) + 2 ^ (e' - 1 - ℓ1) =
                    (b + 1) * (2 * 2 ^ (e' - 1 - ℓ1)) := by ring
                omega
              set b1 := b - 2 ^ ℓ1
              have hb_eq : b = b1 + 2 ^ ℓ1 := by omega
              have hpow_succ : 2 ^ (ℓ1 + 1) = 2 ^ ℓ1 + 2 ^ ℓ1 := by ring
              have hb' : b < 2 ^ (ℓ1 + 1) := hb
              have hb1_lt : b1 < 2 ^ ℓ1 := by omega
              have hshift : (2 * b + 1) * 2 ^ (e' - 1 - ℓ1) =
                  d0 + (2 * b1 + 1) * 2 ^ (e' - 1 - ℓ1) := by
                rw [hb_eq, ← hpow_l]; ring
              rw [hshift] at hcond
              have hd_le : 2 ^ (e' - 1 - ℓ1) ≤ (2 * b1 + 1) * 2 ^ (e' - 1 - ℓ1) :=
                Nat.le_mul_of_pos_left _ (by omega)
              have huniq_in : ℓ1 < e' ∧ b1 < 2 ^ ℓ1 ∧
                  (2 * b1 + 1) * 2 ^ (e' - 1 - ℓ1) - 2 ^ (e' - 1 - ℓ1) ≤ σ' - d0 ∧
                  σ' - d0 < (2 * b1 + 1) * 2 ^ (e' - 1 - ℓ1) ∧
                  (2 * b1 + 1) * 2 ^ (e' - 1 - ℓ1) ≤ σ - d0 ∧
                  σ - d0 < (2 * b1 + 1) * 2 ^ (e' - 1 - ℓ1) + 2 ^ (e' - 1 - ℓ1) := by
                exact ⟨by omega, hb1_lt, by omega, by omega, by omega, by omega⟩
              have heq := huniq (ℓ1, b1) huniq_in
              injection heq with h1e h2e
              subst h1e; subst h2e
              exact Prod.ext rfl hb_eq

/-- Exact correctness of `stage2BuildUForAlpha`. -/
lemma stage2BuildUForAlpha_spec {W1 Q : ℕ} (hW1 : 1 ≤ W1) (hQ : 1 ≤ Q) {α : ℕ} (hα : α < W1)
    (uTags : List ℕ) (uSlice : List FxComplex)
    (hpw : uTags.Pairwise (· < ·))
    (hlt : ∀ t ∈ uTags, t < Q * W1)
    (hlen : uSlice.length = uTags.length) :
    let F_k : ℕ → FxComplex := fun u => stage1Lookup uTags uSlice (stage1Tag true W1 Q u)
    stage2BuildUForAlpha Q α (uTags.zip uSlice) = stage2BuildU W1 Q F_k α := by
  intro F_k
  -- Step 1: characterize `filt := filterUForAlpha Q α (uTags.zip uSlice)`
  set uPairs := uTags.zip uSlice
  have hufst : uPairs.map Prod.fst = uTags := by
    dsimp only [uPairs]; rw [List.map_fst_zip (by omega)]
  have hupw : (uPairs.map Prod.fst).Pairwise (· < ·) := hufst ▸ hpw
  set filt := filterUForAlpha Q α uPairs
  have hfilt_eq : filt = uPairs.flatMap (filterUForAlphaStep (Q, α)) := by
    dsimp only [filt, filterUForAlpha]
    rw [listScanMap_constState_eq (g := fun ctx p => filterUForAlphaStep ctx p)]
    induction uPairs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have hfilt_spec : ∀ (ps : NodePairs),
      (ps.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ ps, p.1 < Q * W1) →
      let fs := ps.flatMap (filterUForAlphaStep (Q, α))
      (fs.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ fs, p.1 < Q) ∧
      (∀ i < Q, stage1Lookup (fs.map Prod.fst) (fs.map Prod.snd) i =
        stage1Lookup (ps.map Prod.fst) (ps.map Prod.snd) (α * Q + i)) := by
    intro ps; induction ps with
    | nil =>
      intro _ _
      simp [stage1Lookup]
    | cons p rest ih =>
      intro hpw_p hlt_p
      rw [List.map_cons, List.pairwise_cons] at hpw_p
      have hp_lt := hlt_p p List.mem_cons_self
      have hrec := ih hpw_p.2 (fun x hx => hlt_p x (List.mem_cons_of_mem p hx))
      dsimp only at hrec
      simp only [List.flatMap_cons]
      unfold filterUForAlphaStep; dsimp only
      by_cases hdiv : p.1 / Q = α
      · simp only [hdiv, decide_true, ↓reduceIte, List.cons_append, List.nil_append]
        have hp_mod : p.1 % Q < Q := Nat.mod_lt p.1 (by omega)
        have hp_eq : p.1 = α * Q + p.1 % Q := by
          have := Nat.div_add_mod p.1 Q; rw [hdiv, mul_comm] at this; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun j hj => ?_, hrec.1⟩
          rcases List.mem_map.mp hj with ⟨q, hq, rfl⟩
          rcases List.mem_flatMap.mp hq with ⟨r, hr, hqr⟩
          split_ifs at hqr with hrdiv
          · rcases List.mem_singleton.mp hqr with rfl
            have hr_div : r.1 / Q = α := of_decide_eq_true hrdiv
            have hr_gt : p.1 < r.1 := hpw_p.1 r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
            have hr_eq : r.1 = α * Q + r.1 % Q := by
              have := Nat.div_add_mod r.1 Q; rw [hr_div, mul_comm] at this; omega
            omega
          · simp at hqr
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact hp_mod
          · exact hrec.2.1 q hqr
        · intro i hi
          simp only [List.map_cons, stage1Lookup]
          by_cases him : p.1 % Q = i
          · have hpeq : p.1 = α * Q + i := by omega
            simp only [him, ↓reduceIte]; simp only [hpeq, ↓reduceIte]
          · have hpne : p.1 ≠ α * Q + i := by omega
            simp only [him, hpne, ↓reduceIte]
            exact hrec.2.2 i hi
      · simp only [hdiv, decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        refine ⟨hrec.1, hrec.2.1, fun i hi => ?_⟩
        simp only [List.map_cons, stage1Lookup]
        have hpne : p.1 ≠ α * Q + i := by
          intro heq
          have h1 : p.1 / Q = α := by
            rw [heq, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
          exact hdiv h1
        simp only [hpne, ↓reduceIte]
        exact hrec.2.2 i hi
  have hfs := hfilt_spec uPairs hupw (fun p hp => by
    have : p.1 ∈ uTags := hufst ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
    exact hlt p.1 this)
  rw [← hfilt_eq] at hfs
  -- Step 2: characterize `expandUForAlphaStep` scan!
  have hexp_aux : ∀ (prev : ℕ) (fs : NodePairs),
      prev ≤ Q →
      (fs.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ fs, prev ≤ p.1 ∧ p.1 < Q) →
      let raw := (listScanMap expandUForAlphaStep prev (fs ++ [(Q, (0, 0))])).flatten
      raw.length = (Q - prev) + 1 ∧
      ∀ i, prev ≤ i → i < Q →
        raw.getD (i - prev) (0, 0) = stage1Lookup (fs.map Prod.fst) (fs.map Prod.snd) i := by
    intro prev fs; induction fs generalizing prev with
    | nil =>
      intro hprev _ _
      simp only [List.nil_append, listScanMap, expandUForAlphaStep, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.length_append, List.length_replicate,
        List.length_singleton, List.map_nil, stage1Lookup]
      refine ⟨trivial, fun i hpi hiQ => ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
      simp [show i - prev < Q - prev by omega]
    | cons p rest ih =>
      intro hprev hpw_f hmem_f
      rw [List.map_cons, List.pairwise_cons] at hpw_f
      have hp := hmem_f p List.mem_cons_self
      have hrest : ∀ q ∈ rest, p.1 + 1 ≤ q.1 ∧ q.1 < Q := fun q hq => by
        have hq' := hmem_f q (List.mem_cons_of_mem p hq)
        have hlt_q := hpw_f.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        exact ⟨by omega, hq'.2⟩
      have hrec := ih (p.1 + 1) (by omega) hpw_f.2 hrest
      dsimp only at hrec
      simp only [List.cons_append, listScanMap, expandUForAlphaStep, List.flatten_cons]
      refine ⟨?_, ?_⟩
      · rw [List.length_append, List.length_append, List.length_replicate, List.length_singleton, hrec.1]
        omega
      · intro i hpi hiQ
        rw [List.append_assoc, List.singleton_append]
        by_cases hilt : i < p.1
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
          simp only [List.getElem?_replicate, show i - prev < p.1 - prev by omega, ↓reduceIte, Option.getD_some]
          symm
          have hnot : ∀ q ∈ p :: rest, q.1 ≠ i := fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hqr
            · omega
            · have := (hrest q hqr).1; omega
          have hlookup0 : ∀ (l : NodePairs), (∀ q ∈ l, q.1 ≠ i) →
              stage1Lookup (l.map Prod.fst) (l.map Prod.snd) i = (0, 0) := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons q tl ih2 =>
              intro hn; simp only [List.map_cons, stage1Lookup, hn q List.mem_cons_self, ↓reduceIte]
              exact ih2 (fun x hx => hn x (List.mem_cons_of_mem q hx))
          exact hlookup0 (p :: rest) hnot
        · by_cases hieq : i = p.1
          · subst hieq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_replicate,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            simp [stage1Lookup]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.length_replicate]
            have hpos : 1 ≤ i - prev - (p.1 - prev) := by omega
            have hsub1 : i - prev - (p.1 - prev) = (i - (p.1 + 1)) + 1 := by omega
            rw [hsub1, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD, hrec.2 i (by omega) hiQ]
            simp only [List.map_cons, stage1Lookup, show ¬ (p.1 = i) by omega, ↓reduceIte]
  have hexp := hexp_aux 0 filt (Nat.zero_le Q) hfs.1 (fun p hp => ⟨Nat.zero_le _, hfs.2.1 p hp⟩)
  dsimp only at hexp
  -- Compare `stage2BuildUForAlpha Q α uPairs` with `stage2BuildU W1 Q F_k α` elementwise!
  have hlen1 : (stage2BuildUForAlpha Q α uPairs).length = Q := by
    unfold stage2BuildUForAlpha; rw [List.length_take, hexp.1]; omega
  have hlen2 : (stage2BuildU W1 Q F_k α).length = Q := by simp [stage2BuildU]
  refine List.ext_getElem (by rw [hlen1, hlen2]) fun i hi1 hi2 => ?_
  have hiQ : i < Q := by omega
  have h1 : (stage2BuildUForAlpha Q α uPairs)[i] =
      (stage2BuildUForAlpha Q α uPairs).getD i (0, 0) := by
    simp [List.getD_eq_getElem?_getD, hi1]
  have h2 : (stage2BuildU W1 Q F_k α)[i] =
      (stage2BuildU W1 Q F_k α).getD i (0, 0) := by
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [h1, h2]
  unfold stage2BuildUForAlpha
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiQ, ← List.getD_eq_getElem?_getD]
  have h0 := hexp.2 i (Nat.zero_le i) hiQ
  simp only [Nat.sub_zero] at h0
  rw [h0, hfs.2.2 i hiQ]
  have husnd : uPairs.map Prod.snd = uSlice := by
    dsimp only [uPairs]; rw [List.map_snd_zip (by omega)]
  rw [hufst, husnd]
  simp only [stage2BuildU, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hiQ,
    Option.map_some, Option.getD_some, F_k, stage1Tag, ↓reduceIte]
  have hmod : (i * W1 + α) % W1 = α := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hα]
  have hdiv : (i * W1 + α) / W1 = i := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hα, zero_add]
  rw [hmod, hdiv]

/-! ### Packing, Block-Mul & Two-Pass Exactness Lemmas -/

lemma dyadicPackU_length {Q : ℕ} (uSlice : List (List FxComplex))
    (hlen : ∀ p ∈ uSlice, p.length = Q) :
    (dyadicPackU Q uSlice).length = 4 * Q * uSlice.length := by
  unfold dyadicPackU
  rw [listScanMap_constState_eq (g := fun pad p => p ++ pad)]
  induction uSlice with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_replicate,
      List.length_cons, hlen p List.mem_cons_self, ih (fun q hq => hlen q (List.mem_cons_of_mem p hq))]
    ring

lemma dyadicPackU_getD {Q : ℕ} (hQ : 1 ≤ Q) (uSlice : List (List FxComplex))
    (hlen : ∀ p ∈ uSlice, p.length = Q) (idx : ℕ) :
    (dyadicPackU Q uSlice).getD idx (0, 0) =
      if idx % (4 * Q) < Q then
        (uSlice.getD (idx / (4 * Q)) []).getD (idx % (4 * Q)) (0, 0)
      else (0, 0) := by
  unfold dyadicPackU
  rw [listScanMap_constState_eq (g := fun pad p => p ++ pad)]
  induction uSlice generalizing idx with
  | nil => simp
  | cons p rest ih =>
    have hp := hlen p List.mem_cons_self
    simp only [List.map_cons, List.flatten_cons]
    by_cases hlt : idx < 4 * Q
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hp]; omega)]
      have hdiv0 : idx / (4 * Q) = 0 := Nat.div_eq_of_lt hlt
      have hmod0 : idx % (4 * Q) = idx := Nat.mod_eq_of_lt hlt
      rw [hdiv0, hmod0, List.getD_cons_zero]
      by_cases hiQ : idx < Q
      · simp only [hiQ, ↓reduceIte]
        rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      · simp only [hiQ, ↓reduceIte]
        rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
        simp [show idx - p.length < 3 * Q by omega]
    · have hge : (p ++ List.replicate (3 * Q) (0, 0)).length ≤ idx := by simp [hp]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, ← List.getD_eq_getElem?_getD]
      have hplen : (p ++ List.replicate (3 * Q) (0, 0)).length = 4 * Q := by simp [hp]; omega
      rw [hplen, ih (fun q hq => hlen q (List.mem_cons_of_mem p hq)) (idx - 4 * Q)]
      have hmod : (idx - 4 * Q) % (4 * Q) = idx % (4 * Q) := by
        have h1 : idx = (idx - 4 * Q) + 4 * Q := by omega
        conv_rhs => rw [h1, Nat.add_mod_right]
      have hdiv : (idx - 4 * Q) / (4 * Q) + 1 = idx / (4 * Q) := by
        have h1 : idx = (idx - 4 * Q) + 4 * Q := by omega
        conv_rhs => rw [h1, Nat.add_div_right _ (by omega)]
      rw [hmod, ← hdiv, List.getD_cons_succ]

lemma dyadicPackV_length {Q d : ℕ} (vSlice : List (List FxComplex))
    (hd : vSlice.length = d) (hlen : ∀ p ∈ vSlice, p.length = Q) :
    (dyadicPackV Q d vSlice).length = 4 * Q * d := by
  unfold dyadicPackV
  rw [listScanMap_constState_eq (g := fun pad p => p ++ pad), List.length_append, List.length_replicate]
  have h1 : ∀ (ls : List (List FxComplex)), (∀ p ∈ ls, p.length = Q) →
      (ls.map fun p => p ++ List.replicate Q (0, 0)).flatten.length = 2 * Q * ls.length := by
    intro ls; induction ls with
    | nil => intro _; simp
    | cons p rest ih =>
      intro h; simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_replicate,
        List.length_cons, h p List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem p hq))]
      ring
  rw [h1 vSlice.reverse (fun p hp => hlen p (List.mem_reverse.mp hp)), List.length_reverse, hd]
  ring

lemma dyadicPackV_getD {Q d : ℕ} (hQ : 1 ≤ Q) (vSlice : List (List FxComplex))
    (hd : vSlice.length = d) (hlen : ∀ p ∈ vSlice, p.length = Q) (idx : ℕ) :
    (dyadicPackV Q d vSlice).getD idx (0, 0) =
      if idx / (2 * Q) < d ∧ idx % (2 * Q) < Q then
        (vSlice.getD (d - 1 - idx / (2 * Q)) []).getD (idx % (2 * Q)) (0, 0)
      else (0, 0) := by
  unfold dyadicPackV
  rw [listScanMap_constState_eq (g := fun pad p => p ++ pad)]
  have hpack_get : ∀ (ls : List (List FxComplex)), (∀ p ∈ ls, p.length = Q) →
      ∀ k, (ls.map fun p => p ++ List.replicate Q (0, 0)).flatten.getD k (0, 0) =
        if k % (2 * Q) < Q then (ls.getD (k / (2 * Q)) []).getD (k % (2 * Q)) (0, 0) else (0, 0) := by
    intro ls; induction ls with
    | nil => intro _ _; simp
    | cons p rest ih =>
      intro h k
      have hp := h p List.mem_cons_self
      simp only [List.map_cons, List.flatten_cons]
      by_cases hlt : k < 2 * Q
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hp]; omega)]
        rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, List.getD_cons_zero]
        by_cases hkQ : k < Q
        · simp only [hkQ, ↓reduceIte]
          rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        · simp only [hkQ, ↓reduceIte]
          rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
          simp [show k - p.length < Q by omega]
      · have hplen : (p ++ List.replicate Q (0, 0)).length = 2 * Q := by simp [hp]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hplen, ← List.getD_eq_getElem?_getD]
        rw [ih (fun q hq => h q (List.mem_cons_of_mem p hq)) (k - 2 * Q)]
        have hmod : (k - 2 * Q) % (2 * Q) = k % (2 * Q) := by
          have h1 : k = (k - 2 * Q) + 2 * Q := by omega
          conv_rhs => rw [h1, Nat.add_mod_right]
        have hdiv : (k - 2 * Q) / (2 * Q) + 1 = k / (2 * Q) := by
          have h1 : k = (k - 2 * Q) + 2 * Q := by omega
          conv_rhs => rw [h1, Nat.add_div_right _ (by omega)]
        rw [hmod, ← hdiv, List.getD_cons_succ]
  have hpack_len : (vSlice.reverse.map fun p => p ++ List.replicate Q (0, 0)).flatten.length = 2 * Q * d := by
    have h1 : ∀ (ls : List (List FxComplex)), (∀ p ∈ ls, p.length = Q) →
        (ls.map fun p => p ++ List.replicate Q (0, 0)).flatten.length = 2 * Q * ls.length := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons p rest ih =>
        intro h; simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_replicate,
          List.length_cons, h p List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem p hq))]
        ring
    rw [h1 vSlice.reverse (fun p hp => hlen p (List.mem_reverse.mp hp)), List.length_reverse, hd]
  by_cases hlt : idx < 2 * Q * d
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hpack_len]; exact hlt), ← List.getD_eq_getElem?_getD]
    rw [hpack_get vSlice.reverse (fun p hp => hlen p (List.mem_reverse.mp hp)) idx]
    have hdiv_lt : idx / (2 * Q) < d := Nat.div_lt_of_lt_mul hlt
    simp only [hdiv_lt, true_and]
    by_cases hmod : idx % (2 * Q) < Q
    · simp only [hmod, ↓reduceIte]
      have hrev : vSlice.reverse.getD (idx / (2 * Q)) [] = vSlice.getD (d - 1 - idx / (2 * Q)) [] := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_reverse (by rw [hd]; exact hdiv_lt), hd]
      rw [hrev]
    · simp [hmod]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpack_len]; omega), hpack_len]
    have hge : d ≤ idx / (2 * Q) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    have hnot : ¬ (idx / (2 * Q) < d) := by omega
    simp only [hnot, false_and, ↓reduceIte]
    by_cases hlt2 : idx - 2 * Q * d < 2 * Q * d
    · simp [hlt2]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- Complex polynomial associated to a length-`Q` `FxComplex` list. -/
noncomputable def fxPoly (B : ℕ) (xs : List FxComplex) : Polynomial ℂ :=
  ∑ i ∈ Finset.range xs.length, Polynomial.C (toComplex B (xs.getD i (0, 0))) * Polynomial.X ^ i

lemma fxPoly_coeff (B : ℕ) (xs : List FxComplex) (k : ℕ) :
    (fxPoly B xs).coeff k = if k < xs.length then toComplex B (xs.getD k (0, 0)) else 0 := by
  unfold fxPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < xs.length
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro i _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp [show k ≠ i by omega]

/-- **Core Block-Mul Complex Error Bound (`dyadicBlockMulFn_slice_error`):**
Using `PrimeMTM.h3_stage2_slice_packing` and `polyMulFxScaledPairFn_spec_gen`, every slice
`(s, r0)` (`s < 3*d - 2`, `r0 < 2*Q`) of `dyadicBlockMulFn` equals the exact sum over `2*i + j = s`
of `(fxPoly(U_i) * fxPoly(V0_{d-1-j}) + X * fxPoly(U_i) * fxPoly(V1_{d-1-j})).coeff r0`
up to fixed-point shift rounding error `≤ 4 / 2^B`! -/
theorem dyadicBlockMulFn_slice_error {B B3 Q d M : ℕ}
    (hQ : 1 ≤ Q) (hd : 1 ≤ d)
    (uSlice v0Slice v1Slice : List (List FxComplex))
    (hu_d : uSlice.length = d) (hv0_d : v0Slice.length = d) (hv1_d : v1Slice.length = d)
    (hu_Q : ∀ p ∈ uSlice, p.length = Q)
    (hv0_Q : ∀ p ∈ v0Slice, p.length = Q)
    (hv1_Q : ∀ p ∈ v1Slice, p.length = Q)
    (hB3_u : ∀ p ∈ uSlice, ∀ z ∈ p, z.1.natAbs < M ∧ z.2.natAbs < M)
    (hB3_v0 : ∀ p ∈ v0Slice, ∀ w ∈ p, w.1.natAbs < M ∧ w.2.natAbs < M)
    (hB3_v1 : ∀ p ∈ v1Slice, ∀ w ∈ p, w.1.natAbs < M ∧ w.2.natAbs < M)
    (hM_pos : 1 ≤ M) (hM : M ≤ 2 ^ B3) (hB3_Q : (4 * Q * d) * M ^ 2 < 2 ^ B3)
    (s r0 : ℕ) (hs : s < 3 * d - 2) (hr0 : r0 < 2 * Q) :
    ‖toComplex B ((dyadicBlockMulFn B B3 Q d uSlice v0Slice v1Slice).getD (2 * Q * s + r0) (0, 0)) -
      ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        if 2 * i + j = s then
          (fxPoly B (uSlice.getD i []) * fxPoly B (v0Slice.getD (d - 1 - j) []) +
           Polynomial.X * fxPoly B (uSlice.getD i []) * fxPoly B (v1Slice.getD (d - 1 - j) [])).coeff r0
        else 0‖ ≤ 4 / (2 : ℝ) ^ B := by
  set uP := dyadicPackU Q uSlice
  set v0P := dyadicPackV Q d v0Slice
  set v1P := dyadicPackV Q d v1Slice
  have huP_len : uP.length = 4 * Q * d := by rw [dyadicPackU_length uSlice hu_Q, hu_d]
  have hv0P_len : v0P.length = 4 * Q * d := dyadicPackV_length v0Slice hv0_d hv0_Q
  have hv1P_len : v1P.length = 4 * Q * d := dyadicPackV_length v1Slice hv1_d hv1_Q
  have huP_M : ∀ z ∈ uP, z.1.natAbs < M ∧ z.2.natAbs < M := by
    intro z hz
    dsimp only [uP, dyadicPackU] at hz
    rw [listScanMap_constState_eq (g := fun pad p => p ++ pad), List.mem_flatten] at hz
    rcases hz with ⟨l, hl, hzl⟩
    rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
    rcases List.mem_append.mp hzl with hz1 | hz2
    · exact hB3_u p hp z hz1
    · rw [List.eq_of_mem_replicate hz2]; exact ⟨hM_pos, hM_pos⟩
  have hvP_M : ∀ (vs : List (List FxComplex)),
      (∀ p ∈ vs, ∀ w ∈ p, w.1.natAbs < M ∧ w.2.natAbs < M) →
      ∀ z ∈ dyadicPackV Q d vs, z.1.natAbs < M ∧ z.2.natAbs < M := by
    intro vs hvs z hz
    dsimp only [dyadicPackV] at hz
    rw [listScanMap_constState_eq (g := fun pad p => p ++ pad)] at hz
    rcases List.mem_append.mp hz with hz1 | hz2
    · rcases List.mem_flatten.mp hz1 with ⟨l, hl, hzl⟩
      rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
      rcases List.mem_append.mp hzl with hz1a | hz1b
      · exact hvs p (List.mem_reverse.mp hp) z hz1a
      · rw [List.eq_of_mem_replicate hz1b]; exact ⟨hM_pos, hM_pos⟩
    · rw [List.eq_of_mem_replicate hz2]; exact ⟨hM_pos, hM_pos⟩
  set idx := 2 * Q * s + r0
  have hidx_lt : idx < 2 * Q * (3 * d - 2) := by
    have h1 : s + 1 ≤ 3 * d - 2 := hs
    have h2 : 2 * Q * (s + 1) ≤ 2 * Q * (3 * d - 2) := Nat.mul_le_mul_left (2 * Q) h1
    have h3 : 2 * Q * (s + 1) = 2 * Q * s + 2 * Q := by ring
    omega
  have hidx_lt2 : idx < 2 * (4 * Q * d) := by
    have : 2 * Q * (3 * d - 2) ≤ 2 * (4 * Q * d) := by
      have ha : 3 * d - 2 ≤ 4 * d := by omega
      calc 2 * Q * (3 * d - 2) ≤ 2 * Q * (4 * d) := Nat.mul_le_mul_left _ ha
        _ = 2 * (4 * Q * d) := by ring
    omega
  have htake : (dyadicBlockMulFn B B3 Q d uSlice v0Slice v1Slice).getD idx (0, 0) =
      (polyMulFxScaledPairFn ((B, B3), (uP, (v0P, v1P)))).getD idx (0, 0) := by
    unfold dyadicBlockMulFn; dsimp only [uP, v0P, v1P]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx_lt, ← List.getD_eq_getElem?_getD]
  rw [htake, polyMulFxScaledPairFn_spec_gen uP v0P v1P huP_len hv0P_len hv1P_len
    huP_M (hvP_M v0Slice hB3_v0) (hvP_M v1Slice hB3_v1) hM hB3_Q idx hidx_lt2]
  rw [toComplex_fxAdd]
  -- Exact complex identities for `uP`, `v0P`, `v1P` as packed polynomials!
  have hpoly_uP : fxPoly B uP = ∑ i ∈ Finset.range d, fxPoly B (uSlice.getD i []) * Polynomial.X ^ (4 * Q * i) := by
    ext k
    rw [fxPoly_coeff, Polynomial.finsetSum_coeff]
    by_cases hk : k < 4 * Q * d
    · rw [huP_len]; simp only [hk, ↓reduceIte]
      rw [dyadicPackU_getD hQ uSlice hu_Q k]
      have hdiv_lt : k / (4 * Q) < d := Nat.div_lt_of_lt_mul hk
      rw [Finset.sum_eq_single (k / (4 * Q))]
      · rw [Polynomial.coeff_mul_X_pow']
        have hle : 4 * Q * (k / (4 * Q)) ≤ k := Nat.mul_div_le k (4 * Q)
        simp only [hle, ↓reduceIte, fxPoly_coeff]
        have hsub : k - 4 * Q * (k / (4 * Q)) = k % (4 * Q) := by
          have := Nat.div_add_mod k (4 * Q); omega
        have hlen_i : (uSlice.getD (k / (4 * Q)) []).length = Q := by
          have hget : uSlice.getD (k / (4 * Q)) [] = uSlice[k / (4 * Q)]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, show k / (4 * Q) < uSlice.length by omega]
          rw [hget]; exact hu_Q _ (List.getElem_mem _)
        rw [hsub, hlen_i]; split_ifs <;> simp [toComplex]
      · intro i hi hne
        rw [Polynomial.coeff_mul_X_pow']
        split_ifs with hle
        · rw [fxPoly_coeff]
          have hi_lt : i < d := Finset.mem_range.mp hi
          have hlen_i : (uSlice.getD i []).length = Q := by
            have hget : uSlice.getD i [] = uSlice[i]'(by omega) := by
              simp [List.getD_eq_getElem?_getD, show i < uSlice.length by omega]
            rw [hget]; exact hu_Q _ (List.getElem_mem _)
          have hnot : ¬ (k - 4 * Q * i < Q) := by
            have hi_lt_div : i < k / (4 * Q) := by
              have h1 : i ≤ k / (4 * Q) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
              omega
            have h2 : 4 * Q * (i + 1) ≤ 4 * Q * (k / (4 * Q)) := Nat.mul_le_mul_left _ hi_lt_div
            have h3 : 4 * Q * (k / (4 * Q)) ≤ k := Nat.mul_div_le k (4 * Q)
            have h4 : 4 * Q * (i + 1) = 4 * Q * i + 4 * Q := by ring
            omega
          rw [hlen_i]; simp [hnot]
        · rfl
      · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
    · rw [huP_len]; simp only [hk, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun i hi => ?_
      rw [Polynomial.coeff_mul_X_pow']
      split_ifs with hle
      · rw [fxPoly_coeff]
        have hi_lt : i < d := Finset.mem_range.mp hi
        have hlen_i : (uSlice.getD i []).length = Q := by
          have hget : uSlice.getD i [] = uSlice[i]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, show i < uSlice.length by omega]
          rw [hget]; exact hu_Q _ (List.getElem_mem _)
        have h1 : 4 * Q * (i + 1) ≤ 4 * Q * d := Nat.mul_le_mul_left _ hi_lt
        have h2 : 4 * Q * (i + 1) = 4 * Q * i + 4 * Q := by ring
        rw [hlen_i]; simp [show ¬ (k - 4 * Q * i < Q) by omega]
      · rfl
  have hpoly_vP : ∀ (vs : List (List FxComplex)), vs.length = d → (∀ p ∈ vs, p.length = Q) →
      fxPoly B (dyadicPackV Q d vs) =
        ∑ j ∈ Finset.range d, fxPoly B (vs.getD (d - 1 - j) []) * Polynomial.X ^ (2 * Q * j) := by
    intro vs hvs_d hvs_Q
    ext k
    rw [fxPoly_coeff, Polynomial.finsetSum_coeff, dyadicPackV_length vs hvs_d hvs_Q]
    by_cases hk : k < 2 * Q * d
    · have hk4 : k < 4 * Q * d := by nlinarith
      simp only [hk4, ↓reduceIte]
      rw [dyadicPackV_getD hQ vs hvs_d hvs_Q k]
      have hdiv_lt : k / (2 * Q) < d := Nat.div_lt_of_lt_mul hk
      simp only [hdiv_lt, true_and]
      rw [Finset.sum_eq_single (k / (2 * Q))]
      · rw [Polynomial.coeff_mul_X_pow']
        have hle : 2 * Q * (k / (2 * Q)) ≤ k := Nat.mul_div_le k (2 * Q)
        simp only [hle, ↓reduceIte, fxPoly_coeff]
        have hsub : k - 2 * Q * (k / (2 * Q)) = k % (2 * Q) := by
          have := Nat.div_add_mod k (2 * Q); omega
        have hlen_j : (vs.getD (d - 1 - k / (2 * Q)) []).length = Q := by
          have hlt_v : d - 1 - k / (2 * Q) < vs.length := by
            rw [hvs_d]
            exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd) Nat.zero_lt_one)
          have hget : vs.getD (d - 1 - k / (2 * Q)) [] = vs[d - 1 - k / (2 * Q)]'hlt_v := by
            simp [List.getD_eq_getElem?_getD, hlt_v]
          rw [hget]; exact hvs_Q _ (List.getElem_mem _)
        rw [hsub, hlen_j]; split_ifs <;> simp [toComplex]
      · intro j hj hne
        rw [Polynomial.coeff_mul_X_pow']
        split_ifs with hle
        · rw [fxPoly_coeff]
          have hj_lt : j < d := Finset.mem_range.mp hj
          have hlen_j : (vs.getD (d - 1 - j) []).length = Q := by
            have hlt_v : d - 1 - j < vs.length := by rw [hvs_d]; omega
            have hget : vs.getD (d - 1 - j) [] = vs[d - 1 - j]'hlt_v := by
              simp [List.getD_eq_getElem?_getD, hlt_v]
            rw [hget]; exact hvs_Q _ (List.getElem_mem _)
          have hnot : ¬ (k - 2 * Q * j < Q) := by
            have hj_lt_div : j < k / (2 * Q) := by
              have h1 : j ≤ k / (2 * Q) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
              omega
            have h2 : 2 * Q * (j + 1) ≤ 2 * Q * (k / (2 * Q)) := Nat.mul_le_mul_left _ hj_lt_div
            have h3 : 2 * Q * (k / (2 * Q)) ≤ k := Nat.mul_div_le k (2 * Q)
            have h4 : 2 * Q * (j + 1) = 2 * Q * j + 2 * Q := by ring
            omega
          rw [hlen_j]; simp [hnot]
        · rfl
      · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
    · have hzero_lhs : (if k < 4 * Q * d then toComplex B ((dyadicPackV Q d vs).getD k (0, 0)) else 0) = 0 := by
        split_ifs with hk4
        · rw [dyadicPackV_getD hQ vs hvs_d hvs_Q k]
          have hge : d ≤ k / (2 * Q) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
          have hnot : ¬ (k / (2 * Q) < d) := by omega
          simp [hnot, toComplex]
        · rfl
      rw [hzero_lhs]; symm
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Polynomial.coeff_mul_X_pow']
      split_ifs with hle
      · rw [fxPoly_coeff]
        have hj_lt : j < d := Finset.mem_range.mp hj
        have hlen_j : (vs.getD (d - 1 - j) []).length = Q := by
          have hlt_v : d - 1 - j < vs.length := by rw [hvs_d]; omega
          have hget : vs.getD (d - 1 - j) [] = vs[d - 1 - j]'hlt_v := by
            simp [List.getD_eq_getElem?_getD, hlt_v]
          rw [hget]; exact hvs_Q _ (List.getElem_mem _)
        have h1 : 2 * Q * (j + 1) ≤ 2 * Q * d := Nat.mul_le_mul_left _ hj_lt
        have h2 : 2 * Q * (j + 1) = 2 * Q * j + 2 * Q := by ring
        rw [hlen_j]; simp [show ¬ (k - 2 * Q * j < Q) by omega]
      · rfl
  -- Bound each of the two `polyMulFxScaledShift` terms via `norm_toComplex_fxShiftR_sub_le` + `toComplex_polyMulFxCoeff` + `h3_stage2_slice_packing`!
  have hshift_err : ∀ (η : ℕ) (hη : η ≤ 1) (vs : List (List FxComplex)),
      vs.length = d → (∀ p ∈ vs, p.length = Q) →
      ‖toComplex B ((polyMulFxScaledShift B (4 * Q * d) η uP (dyadicPackV Q d vs)).getD idx (0, 0)) -
        ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          if 2 * i + j = s then
            (Polynomial.X ^ η * fxPoly B (uSlice.getD i []) * fxPoly B (vs.getD (d - 1 - j) [])).coeff r0
          else 0‖ ≤ 2 / (2 : ℝ) ^ B := by
    intro η hη vs hvs_d hvs_Q
    have hpack_id := h3_stage2_slice_packing (K := ℂ) (Q := Q) (d_l := d) (η := η) (by omega) hη
      (fun i => fxPoly B (uSlice.getD i []))
      (fun j => fxPoly B (vs.getD (d - 1 - j) []))
      (fun i hi deg hdeg => by
        rw [fxPoly_coeff]
        have hlen_i : (uSlice.getD i []).length = Q := by
          have hget : uSlice.getD i [] = uSlice[i]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, show i < uSlice.length by omega]
          rw [hget]; exact hu_Q _ (List.getElem_mem _)
        rw [hlen_i]; simp [show ¬ (deg < Q) by omega])
      (fun j hj deg hdeg => by
        rw [fxPoly_coeff]
        have hlen_j : (vs.getD (d - 1 - j) []).length = Q := by
          have hget : vs.getD (d - 1 - j) [] = vs[d - 1 - j]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, show d - 1 - j < vs.length by omega]
          rw [hget]; exact hvs_Q _ (List.getElem_mem _)
        rw [hlen_j]; simp [show ¬ (deg < Q) by omega])
      s r0 hr0
    rw [← hpoly_uP, ← hpoly_vP vs hvs_d hvs_Q] at hpack_id
    rw [← hpack_id]
    simp only [polyMulFxScaledShift, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hidx_lt2, Option.map_some, Option.getD_some]
    by_cases hlt_η : idx < η
    · simp only [hlt_η, ↓reduceIte]
      have hidx0 : idx = 0 := by omega
      have hη1 : η = 1 := by omega
      subst hη1
      have hcoeff0 : (Polynomial.X ^ 1 * fxPoly B uP * fxPoly B (dyadicPackV Q d vs)).coeff idx = 0 := by
        rw [hidx0, pow_one, mul_assoc, Polynomial.coeff_X_mul_zero]
      rw [hcoeff0, show toComplex B (0, 0) = 0 by simp [toComplex], sub_self, norm_zero]
      positivity
    · simp only [hlt_η, ↓reduceIte]
      have hmul_coeff : (Polynomial.X ^ η * fxPoly B uP * fxPoly B (dyadicPackV Q d vs)).coeff idx =
          ∑ a ∈ Finset.range uP.length, ∑ b ∈ Finset.range (dyadicPackV Q d vs).length,
            if a + b = idx - η then
              toComplex B (uP.getD a (0, 0)) * toComplex B ((dyadicPackV Q d vs).getD b (0, 0))
            else 0 := by
        rw [mul_assoc, Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h => absurd (by omega) h), Polynomial.coeff_mul]
        -- Match `antidiagonal (idx - η)` with `range uP.length × range vP.length`!
        have hanti : ∑ x ∈ Finset.antidiagonal (idx - η), (fxPoly B uP).coeff x.1 * (fxPoly B (dyadicPackV Q d vs)).coeff x.2 =
            ∑ a ∈ Finset.range uP.length, ∑ b ∈ Finset.range (dyadicPackV Q d vs).length,
              if a + b = idx - η then
                toComplex B (uP.getD a (0, 0)) * toComplex B ((dyadicPackV Q d vs).getD b (0, 0))
              else 0 := by
          rw [← Finset.sum_product']
          have hl : ∑ x ∈ Finset.antidiagonal (idx - η), (fxPoly B uP).coeff x.1 * (fxPoly B (dyadicPackV Q d vs)).coeff x.2 =
              ∑ x ∈ (Finset.antidiagonal (idx - η)).filter (fun x => x.1 < uP.length ∧ x.2 < (dyadicPackV Q d vs).length),
                toComplex B (uP.getD x.1 (0, 0)) * toComplex B ((dyadicPackV Q d vs).getD x.2 (0, 0)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [fxPoly_coeff, fxPoly_coeff]
            by_cases h1 : x.1 < uP.length <;> by_cases h2 : x.2 < (dyadicPackV Q d vs).length <;> simp [h1, h2]
          rw [hl, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_range]
          tauto
        exact hanti
      rw [hmul_coeff, ← toComplex_polyMulFxCoeff B uP (dyadicPackV Q d vs) (idx - η), ← sub_sub]
      exact norm_toComplex_fxShiftR_sub_le B (polyMulFxCoeff uP (dyadicPackV Q d vs) (idx - η))
  have h0 := hshift_err 0 (by omega) v0Slice hv0_d hv0_Q
  have h1 := hshift_err 1 le_rfl v1Slice hv1_d hv1_Q
  have hcomb :
      (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        if 2 * i + j = s then
          (fxPoly B (uSlice.getD i []) * fxPoly B (v0Slice.getD (d - 1 - j) []) +
           Polynomial.X * fxPoly B (uSlice.getD i []) * fxPoly B (v1Slice.getD (d - 1 - j) [])).coeff r0
        else 0) =
      (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        if 2 * i + j = s then
          (Polynomial.X ^ 0 * fxPoly B (uSlice.getD i []) * fxPoly B (v0Slice.getD (d - 1 - j) [])).coeff r0
        else 0) +
      (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        if 2 * i + j = s then
          (Polynomial.X ^ 1 * fxPoly B (uSlice.getD i []) * fxPoly B (v1Slice.getD (d - 1 - j) [])).coeff r0
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : 2 * i + j = s
    · simp only [hij, ↓reduceIte, pow_zero, one_mul, pow_one, Polynomial.coeff_add]
    · simp [hij]
  rw [hcomb]
  have hsub_eq :
      (toComplex B ((polyMulFxScaledShift B (4 * Q * d) 0 uP v0P).getD idx (0, 0)) +
       toComplex B ((polyMulFxScaledShift B (4 * Q * d) 1 uP v1P).getD idx (0, 0))) -
      ((∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          if 2 * i + j = s then
            (Polynomial.X ^ 0 * fxPoly B (uSlice.getD i []) * fxPoly B (v0Slice.getD (d - 1 - j) [])).coeff r0
          else 0) +
       (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          if 2 * i + j = s then
            (Polynomial.X ^ 1 * fxPoly B (uSlice.getD i []) * fxPoly B (v1Slice.getD (d - 1 - j) [])).coeff r0
          else 0)) =
      (toComplex B ((polyMulFxScaledShift B (4 * Q * d) 0 uP v0P).getD idx (0, 0)) -
        ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          if 2 * i + j = s then
            (Polynomial.X ^ 0 * fxPoly B (uSlice.getD i []) * fxPoly B (v0Slice.getD (d - 1 - j) [])).coeff r0
          else 0) +
      (toComplex B ((polyMulFxScaledShift B (4 * Q * d) 1 uP v1P).getD idx (0, 0)) -
        ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          if 2 * i + j = s then
            (Polynomial.X ^ 1 * fxPoly B (uSlice.getD i []) * fxPoly B (v1Slice.getD (d - 1 - j) [])).coeff r0
          else 0) := by ring
  rw [hsub_eq]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 2 / (2 : ℝ) ^ B + 2 / (2 : ℝ) ^ B := add_le_add h0 h1
    _ = 4 / (2 : ℝ) ^ B := by ring

/-- Length of `dyadicBlockMulFn`. -/
lemma dyadicBlockMulFn_length {B B3 Q d : ℕ} (hd : 1 ≤ d)
    (uSlice v0Slice v1Slice : List (List FxComplex))
    (hu_d : uSlice.length = d) (hv0_d : v0Slice.length = d) (hv1_d : v1Slice.length = d)
    (hu_Q : ∀ p ∈ uSlice, p.length = Q) (hv0_Q : ∀ p ∈ v0Slice, p.length = Q) (hv1_Q : ∀ p ∈ v1Slice, p.length = Q) :
    (dyadicBlockMulFn B B3 Q d uSlice v0Slice v1Slice).length = 2 * Q * (3 * d - 2) := by
  unfold dyadicBlockMulFn
  rw [List.length_take, polyMulFxScaledPairFn_length, dyadicPackU_length uSlice hu_Q,
    dyadicPackV_length v0Slice hv0_d hv0_Q, hu_d]
  · have : 2 * Q * (3 * d - 2) ≤ 4 * Q * d + 4 * Q * d := by
      have ha : 3 * d - 2 ≤ 4 * d := by omega
      calc 2 * Q * (3 * d - 2) ≤ 2 * Q * (4 * d) := Nat.mul_le_mul_left _ ha
        _ = 4 * Q * d + 4 * Q * d := by ring
    exact min_eq_left this
  · rw [dyadicPackV_length v0Slice hv0_d hv0_Q, dyadicPackV_length v1Slice hv1_d hv1_Q]

/-- Length and exact slot decomposition of `dyadicLevelPassFn`. -/
lemma dyadicLevelPassFn_spec {B B3 Q e : ℕ} (_hQ : 1 ≤ Q) (_he : 1 ≤ e)
    (U_list V0_list V1_list : List (List FxComplex))
    (hU : U_list.length = 2 ^ e) (hV0 : V0_list.length = 2 ^ e) (hV1 : V1_list.length = 2 ^ e)
    (hUQ : ∀ p ∈ U_list, p.length = Q) (hV0Q : ∀ p ∈ V0_list, p.length = Q) (hV1Q : ∀ p ∈ V1_list, p.length = Q)
    (ℓ : ℕ) (hℓ : ℓ < e) :
    let h := 2 ^ e
    let d := 2 ^ (e - 1 - ℓ)
    let out := dyadicLevelPassFn B B3 Q e U_list V0_list V1_list ℓ
    out.length = 4 * Q * h ∧
    (∀ w < 2 * h, ∀ r0 < 2 * Q,
      toComplex B (out.getD (w * (2 * Q) + r0) (0, 0)) =
        ∑ b ∈ Finset.range (2 ^ ℓ),
          let σ0 := (2 * b + 1) * d
          if σ0 ≤ w ∧ w < σ0 + (3 * d - 2) then
            toComplex B ((dyadicBlockMulFn B B3 Q d
              ((U_list.drop σ0).take d) ((V0_list.drop (σ0 - d)).take d) ((V1_list.drop (σ0 - d)).take d)).getD
              (2 * Q * (w - σ0) + r0) (0, 0))
          else 0) := by
  intro h d out
  have hd_pos : 1 ≤ d := Nat.one_le_two_pow
  have h2ℓd : 2 ^ ℓ * (2 * d) = h := by
    dsimp only [h, d]
    have : 2 ^ ℓ * (2 * 2 ^ (e - 1 - ℓ)) = 2 ^ (ℓ + 1 + (e - 1 - ℓ)) := by ring
    rw [this]; congr 1; omega
  have hblk_len : ∀ b < 2 ^ ℓ, ∀ tailPad,
      (dyadicBlockAt B B3 Q d tailPad U_list V0_list V1_list b).length = 2 * Q * (3 * d - 2) + tailPad := by
    intro b hb tailPad
    unfold dyadicBlockAt
    have hσ0_hi : (2 * b + 1) * d + d ≤ h := by
      have : (2 * b + 1) * d + d = (b + 1) * (2 * d) := by ring
      rw [this, ← h2ℓd]; exact Nat.mul_le_mul_right _ hb
    rw [List.length_append, List.length_replicate]
    rw [dyadicBlockMulFn_length hd_pos _ _ _
      (by rw [List.length_take, List.length_drop, hU]; omega)
      (by rw [List.length_take, List.length_drop, hV0]; omega)
      (by rw [List.length_take, List.length_drop, hV1]; omega)
      (fun p hp => hUQ p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
      (fun p hp => hV0Q p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
      (fun p hp => hV1Q p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))]
  -- Helper for uniform-block flatten indexing:
  have hflat_unif : ∀ (stepLen : ℕ) (blks : List (List FxComplex)),
      (∀ x ∈ blks, x.length = stepLen) →
      blks.flatten.length = blks.length * stepLen ∧
      (∀ (m idx : ℕ), m < blks.length → idx < stepLen →
        blks.flatten.getD (m * stepLen + idx) (0, 0) = (blks.getD m []).getD idx (0, 0)) := by
    intro stepLen blks
    induction blks with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hlen
      have hhd := hlen hd List.mem_cons_self
      have hrec := ih (fun x hx => hlen x (List.mem_cons_of_mem hd hx))
      refine ⟨by simp [hhd, hrec.1]; ring, fun m idx hm hidx => ?_⟩
      cases m with
      | zero =>
        simp only [zero_mul, zero_add, List.flatten_cons, List.getD_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      | succ m' =>
        simp only [List.flatten_cons, List.getD_cons_succ]
        have hge : hd.length ≤ (m' + 1) * stepLen + idx := by rw [hhd]; nlinarith
        have hsub : (m' + 1) * stepLen + idx - hd.length = m' * stepLen + idx := by
          rw [hhd]; have : (m' + 1) * stepLen = m' * stepLen + stepLen := by ring
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub, ← List.getD_eq_getElem?_getD]
        exact hrec.2 m' idx (by simp at hm; omega) hidx
  by_cases hℓ0 : ℓ = 0
  · -- Top level `ℓ = 0`: `2 * d = h`, single block `b = 0`, `σ0 = d`!
    subst hℓ0
    have h2d_h : 2 * d = h := by simpa using h2ℓd
    have hout_eq : out = List.replicate (2 * Q * d) (0, 0) ++
        dyadicBlockAt B B3 Q d 0 U_list V0_list V1_list 0 ++ List.replicate (4 * Q) (0, 0) := by
      simp [out, dyadicLevelPassFn, d]
    have hb0_len : (dyadicBlockAt B B3 Q d 0 U_list V0_list V1_list 0).length = 2 * Q * (3 * d - 2) := by
      simpa using hblk_len 0 (by decide) 0
    have hlen_out : out.length = 4 * Q * h := by
      rw [hout_eq, List.length_append, List.length_append, List.length_replicate, hb0_len,
        List.length_replicate, ← h2d_h]
      have h3d : 2 * Q * (3 * d - 2) + 4 * Q = 6 * Q * d := by
        have : 3 * d = (3 * d - 2) + 2 := by omega
        calc 2 * Q * (3 * d - 2) + 4 * Q = 2 * Q * ((3 * d - 2) + 2) := by ring
          _ = 2 * Q * (3 * d) := by rw [← this]
          _ = 6 * Q * d := by ring
      linarith
    refine ⟨hlen_out, fun w hw r0 hr0 => ?_⟩
    rw [hout_eq, List.append_assoc]
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, one_mul]
    by_cases hlo : w < d
    · have hidx_lt : w * (2 * Q) + r0 < 2 * Q * d := by
        have : (w + 1) * (2 * Q) ≤ d * (2 * Q) := Nat.mul_le_mul_right _ hlo
        linarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
      simp [hidx_lt, show ¬ (d ≤ w) by omega, toComplex]
    · by_cases hhi : w < d + (3 * d - 2)
      · have hge1 : 2 * Q * d ≤ w * (2 * Q) + r0 := by
          have : d * (2 * Q) ≤ w * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
          linarith
        have hsub1 : w * (2 * Q) + r0 - 2 * Q * d = 2 * Q * (w - d) + r0 := by
          have h1 : w = d + (w - d) := by omega
          have h2 : (d + (w - d)) * (2 * Q) = 2 * Q * d + 2 * Q * (w - d) := by ring
          calc w * (2 * Q) + r0 - 2 * Q * d = (d + (w - d)) * (2 * Q) + r0 - 2 * Q * d := by rw [← h1]
            _ = 2 * Q * d + 2 * Q * (w - d) + r0 - 2 * Q * d := by rw [h2]
            _ = 2 * Q * (w - d) + r0 := by omega
        have hlt2 : 2 * Q * (w - d) + r0 < 2 * Q * (3 * d - 2) := by
          have : (w - d + 1) * (2 * Q) ≤ (3 * d - 2) * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
          linarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
          List.length_replicate, hsub1, List.getElem?_append_left (by rw [hb0_len]; exact hlt2),
          ← List.getD_eq_getElem?_getD]
        simp only [show d ≤ w ∧ w < d + (3 * d - 2) from ⟨by omega, hhi⟩]
        unfold dyadicBlockAt; simp [List.append_nil]
      · have hge1 : 2 * Q * d ≤ w * (2 * Q) + r0 := by
          have : d * (2 * Q) ≤ w * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
          linarith
        have hge2 : (dyadicBlockAt B B3 Q d 0 U_list V0_list V1_list 0).length ≤ w * (2 * Q) + r0 - 2 * Q * d := by
          rw [hb0_len]
          have h1 : d + (3 * d - 2) ≤ w := by omega
          have h2 : (d + (3 * d - 2)) * (2 * Q) ≤ w * (2 * Q) := Nat.mul_le_mul_right _ h1
          have h3 : (d + (3 * d - 2)) * (2 * Q) = 2 * Q * d + 2 * Q * (3 * d - 2) := by ring
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
          List.length_replicate, List.getElem?_append_right hge2]
        have hlt3 : w * (2 * Q) + r0 - 2 * Q * d - (dyadicBlockAt B B3 Q d 0 U_list V0_list V1_list 0).length < 4 * Q := by
          rw [hb0_len]
          have h1 : w + 1 ≤ 2 * h := hw
          have h2 : (w + 1) * (2 * Q) ≤ (2 * h) * (2 * Q) := Nat.mul_le_mul_right _ h1
          have h2' : (w + 1) * (2 * Q) = w * (2 * Q) + 2 * Q := by ring
          have h3 : 2 * Q * d + 2 * Q * (3 * d - 2) + 4 * Q = 2 * h * (2 * Q) := by
            rw [← h2d_h]
            have : (3 * d - 2) + 2 = 3 * d := by omega
            calc 2 * Q * d + 2 * Q * (3 * d - 2) + 4 * Q = 2 * Q * d + 2 * Q * ((3 * d - 2) + 2) := by ring
              _ = 2 * Q * d + 2 * Q * (3 * d) := by rw [this]
              _ = 2 * (2 * d) * (2 * Q) := by ring
          omega
        simp [hlt3, show ¬ (d ≤ w ∧ w < d + (3 * d - 2)) by omega, toComplex]
  · -- Level `ℓ ≥ 1`: two disjoint passes `pass0` (even `b = 2*m`) and `pass1` (odd `b = 2*m + 1`)!
    set half := 2 ^ (ℓ - 1)
    have h2half : 2 * half = 2 ^ ℓ := by
      dsimp only [half]
      have : 2 * 2 ^ (ℓ - 1) = 2 ^ (ℓ - 1 + 1) := by ring
      rw [this]; congr 1; omega
    have h4half_d : 4 * half * d = h := by rw [← h2ℓd, ← h2half]; ring
    have h4d_le_h : 4 * d ≤ h := by
      rw [← h4half_d]
      have h1 : 1 ≤ half := Nat.one_le_two_pow
      nlinarith
    set gapPad := 2 * Q * (d + 2)
    have hstep_len : 2 * Q * (3 * d - 2) + gapPad = 8 * Q * d := by
      dsimp only [gapPad]
      have : (3 * d - 2) + (d + 2) = 4 * d := by omega
      calc 2 * Q * (3 * d - 2) + 2 * Q * (d + 2) = 2 * Q * ((3 * d - 2) + (d + 2)) := by ring
        _ = 2 * Q * (4 * d) := by rw [this]
        _ = 8 * Q * d := by ring
    -- Analyze a single pass `parity ∈ {0, 1}` (leading `2 * Q * ((2*parity + 1) * d)`, blocks `2*m + parity`)
    have hpass_spec : ∀ (parity : ℕ), parity ≤ 1 →
        let lead := (2 * parity + 1) * d
        let mid := ((List.range half).map fun m => dyadicBlockAt B B3 Q d gapPad U_list V0_list V1_list (2 * m + parity)).flatten
        let pass := List.replicate (2 * Q * lead) (0, 0) ++ mid ++ List.replicate (2 * Q * (h - lead)) (0, 0)
        pass.length = 4 * Q * h ∧
        ∀ w < 2 * h, ∀ r0 < 2 * Q,
          toComplex B (pass.getD (w * (2 * Q) + r0) (0, 0)) =
            ∑ m ∈ Finset.range half,
              let b := 2 * m + parity
              let σ0 := (2 * b + 1) * d
              if σ0 ≤ w ∧ w < σ0 + (3 * d - 2) then
                toComplex B ((dyadicBlockMulFn B B3 Q d
                  ((U_list.drop σ0).take d) ((V0_list.drop (σ0 - d)).take d) ((V1_list.drop (σ0 - d)).take d)).getD
                  (2 * Q * (w - σ0) + r0) (0, 0))
              else 0 := by
      intro parity hpar lead mid pass
      have hlead_le_h : lead ≤ h := by
        have : (2 * parity + 1) * d ≤ 3 * d := Nat.mul_le_mul_right d (by omega)
        dsimp only [lead]; omega
      have hmid_spec := hflat_unif (8 * Q * d)
        ((List.range half).map fun m => dyadicBlockAt B B3 Q d gapPad U_list V0_list V1_list (2 * m + parity))
        (fun x hx => by
          rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
          have hm' := List.mem_range.mp hm
          rw [hblk_len (2 * m + parity) (by omega) gapPad, hstep_len])
      have hmid_len : mid.length = 2 * Q * h := by
        dsimp only [mid]; rw [hmid_spec.1, List.length_map, List.length_range, ← h4half_d]; ring
      have hpass_len : pass.length = 4 * Q * h := by
        dsimp only [pass]; rw [List.length_append, List.length_append, List.length_replicate,
          hmid_len, List.length_replicate]
        have : lead + (h - lead) = h := by omega
        calc 2 * Q * lead + 2 * Q * h + 2 * Q * (h - lead) =
              2 * Q * (lead + (h - lead)) + 2 * Q * h := by ring
          _ = 2 * Q * h + 2 * Q * h := by rw [this]
          _ = 4 * Q * h := by ring
      refine ⟨hpass_len, fun w hw r0 hr0 => ?_⟩
      dsimp only [pass]; rw [List.append_assoc]
      -- Each `m < half` owns `w ∈ [lead + 4*m*d, lead + 4*(m+1)*d)`.
      by_cases hlo : w < lead
      · have hidx_lt : w * (2 * Q) + r0 < 2 * Q * lead := by
          have : (w + 1) * (2 * Q) ≤ lead * (2 * Q) := Nat.mul_le_mul_right _ hlo
          linarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
        simp only [List.getElem?_replicate, hidx_lt, ↓reduceIte, Option.getD_some, show toComplex B (0, 0) = 0 by simp [toComplex]]
        symm; refine Finset.sum_eq_zero fun m _ => ?_
        have hσ : lead ≤ (2 * (2 * m + parity) + 1) * d := by dsimp only [lead]; nlinarith
        simp [show ¬ ((2 * (2 * m + parity) + 1) * d ≤ w) by omega]
      · by_cases hmid_in : w < lead + h
        · have hge1 : 2 * Q * lead ≤ w * (2 * Q) + r0 := by
            have : lead * (2 * Q) ≤ w * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
            linarith
          have hsub1 : w * (2 * Q) + r0 - 2 * Q * lead = 2 * Q * (w - lead) + r0 := by
            have h1 : w = lead + (w - lead) := by omega
            have h2 : (lead + (w - lead)) * (2 * Q) = 2 * Q * lead + 2 * Q * (w - lead) := by ring
            calc w * (2 * Q) + r0 - 2 * Q * lead = (lead + (w - lead)) * (2 * Q) + r0 - 2 * Q * lead := by rw [← h1]
              _ = 2 * Q * lead + 2 * Q * (w - lead) + r0 - 2 * Q * lead := by rw [h2]
              _ = 2 * Q * (w - lead) + r0 := by omega
          have hlt_mid : 2 * Q * (w - lead) + r0 < mid.length := by
            rw [hmid_len]
            have : (w - lead + 1) * (2 * Q) ≤ h * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
            linarith
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
            List.length_replicate, hsub1, List.getElem?_append_left hlt_mid, ← List.getD_eq_getElem?_getD]
          set m0 := (w - lead) / (4 * d)
          have hm0_lt : m0 < half := Nat.div_lt_of_lt_mul (by
            have hrew : 4 * d * half = h := by rw [← h4half_d]; ring
            rw [hrew]; omega)
          have hpos_split : 2 * Q * (w - lead) + r0 = m0 * (8 * Q * d) + (2 * Q * ((w - lead) % (4 * d)) + r0) := by
            have hdm := Nat.div_add_mod (w - lead) (4 * d)
            calc 2 * Q * (w - lead) + r0 = 2 * Q * (4 * d * m0 + (w - lead) % (4 * d)) + r0 := by rw [hdm]
              _ = m0 * (8 * Q * d) + (2 * Q * ((w - lead) % (4 * d)) + r0) := by ring
          have hrem_lt : 2 * Q * ((w - lead) % (4 * d)) + r0 < 8 * Q * d := by
            have hm_lt : (w - lead) % (4 * d) < 4 * d := Nat.mod_lt _ (by omega)
            have : ((w - lead) % (4 * d) + 1) * (2 * Q) ≤ (4 * d) * (2 * Q) := Nat.mul_le_mul_right _ hm_lt
            linarith
          rw [hpos_split, hmid_spec.2 m0 (2 * Q * ((w - lead) % (4 * d)) + r0) (by simp [hm0_lt]) hrem_lt]
          have hget_m0 : ((List.range half).map fun m => dyadicBlockAt B B3 Q d gapPad U_list V0_list V1_list (2 * m + parity)).getD m0 [] =
              dyadicBlockAt B B3 Q d gapPad U_list V0_list V1_list (2 * m0 + parity) := by
            simp [List.getD_eq_getElem?_getD, hm0_lt]
          rw [hget_m0]
          -- On RHS, ONLY `m = m0` can satisfy `σ0 ≤ w < σ0 + (3 * d - 2)`!
          rw [Finset.sum_eq_single m0]
          · set σ0 := (2 * (2 * m0 + parity) + 1) * d
            have hσ0_eq : σ0 = lead + 4 * d * m0 := by dsimp only [σ0, lead]; ring
            have hdm_m0 : 4 * d * m0 + (w - lead) % (4 * d) = w - lead := Nat.div_add_mod (w - lead) (4 * d)
            have hw_sub : w - σ0 = (w - lead) % (4 * d) := by omega
            have hσ0_le : σ0 ≤ w := by omega
            unfold dyadicBlockAt
            have hmul_len : (dyadicBlockMulFn B B3 Q d ((U_list.drop σ0).take d)
                ((V0_list.drop (σ0 - d)).take d) ((V1_list.drop (σ0 - d)).take d)).length = 2 * Q * (3 * d - 2) := by
              have hσ0_hi : σ0 + d ≤ h := by
                have : σ0 + d = (2 * m0 + parity + 1) * (2 * d) := by dsimp only [σ0]; ring
                rw [this, ← h2ℓd]; exact Nat.mul_le_mul_right _ (by omega)
              exact dyadicBlockMulFn_length hd_pos _ _ _
                (by rw [List.length_take, List.length_drop, hU]; omega)
                (by rw [List.length_take, List.length_drop, hV0]; omega)
                (by rw [List.length_take, List.length_drop, hV1]; omega)
                (fun p hp => hUQ p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
                (fun p hp => hV0Q p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
                (fun p hp => hV1Q p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
            by_cases hin : w < σ0 + (3 * d - 2)
            · simp only [hσ0_le, hin, and_self, ↓reduceIte, ← hw_sub]
              have hlt_b : 2 * Q * (w - σ0) + r0 < 2 * Q * (3 * d - 2) := by
                have : (w - σ0 + 1) * (2 * Q) ≤ (3 * d - 2) * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
                linarith
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hmul_len]; exact hlt_b),
                ← List.getD_eq_getElem?_getD]
            · simp only [hσ0_le, hin, and_false, ↓reduceIte, ← hw_sub]
              have hge_b : 2 * Q * (3 * d - 2) ≤ 2 * Q * (w - σ0) + r0 := by
                have : (3 * d - 2) * (2 * Q) ≤ (w - σ0) * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
                linarith
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hmul_len]; exact hge_b), hmul_len]
              have hlt_g : 2 * Q * (w - σ0) + r0 - 2 * Q * (3 * d - 2) < gapPad := by
                have hgap_sum : 2 * Q * (3 * d - 2) + gapPad = 8 * Q * d := by
                  dsimp only [gapPad]
                  have : (3 * d - 2) + (d + 2) = 4 * d := by omega
                  calc 2 * Q * (3 * d - 2) + 2 * Q * (d + 2) = 2 * Q * ((3 * d - 2) + (d + 2)) := by ring
                    _ = 2 * Q * (4 * d) := by rw [this]
                    _ = 8 * Q * d := by ring
                have hrem' : 2 * Q * (w - σ0) + r0 < 2 * Q * (3 * d - 2) + gapPad := by
                  rw [hw_sub, hgap_sum]; exact hrem_lt
                exact Nat.sub_lt_left_of_lt_add hge_b hrem'
              simp [hlt_g, toComplex]
          · intro m _ hne
            have hσm : (2 * (2 * m + parity) + 1) * d = lead + 4 * d * m := by dsimp only [lead]; ring
            have hdm_m0 : 4 * d * m0 + (w - lead) % (4 * d) = w - lead := Nat.div_add_mod (w - lead) (4 * d)
            have hmod_lt : (w - lead) % (4 * d) < 4 * d := Nat.mod_lt _ (by omega)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : 4 * d * (m + 1) ≤ 4 * d * m0 := Nat.mul_le_mul_left _ hlt
              have : 4 * d * (m + 1) = 4 * d * m + 4 * d := by ring
              simp [hσm, show ¬ (w < lead + 4 * d * m + (3 * d - 2)) by omega]
            · have : 4 * d * (m0 + 1) ≤ 4 * d * m := Nat.mul_le_mul_left _ hgt
              have : 4 * d * (m0 + 1) = 4 * d * m0 + 4 * d := by ring
              simp [hσm, show ¬ (lead + 4 * d * m ≤ w) by omega]
          · intro hnot; exact absurd (Finset.mem_range.mpr hm0_lt) hnot
        · -- `w ≥ lead + h`: tail zeros!
          have hge1 : 2 * Q * lead ≤ w * (2 * Q) + r0 := by
            have : lead * (2 * Q) ≤ w * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
            linarith
          have hge2 : mid.length ≤ w * (2 * Q) + r0 - 2 * Q * lead := by
            rw [hmid_len]
            have h1 : (lead + h) * (2 * Q) ≤ w * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
            have h2 : (lead + h) * (2 * Q) = 2 * Q * lead + 2 * Q * h := by ring
            omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
            List.length_replicate, List.getElem?_append_right hge2, hmid_len]
          have hlt_tail : w * (2 * Q) + r0 - 2 * Q * lead - 2 * Q * h < 2 * Q * (h - lead) := by
            have h1 : (w + 1) * (2 * Q) ≤ (2 * h) * (2 * Q) := Nat.mul_le_mul_right _ hw
            have h1' : (w + 1) * (2 * Q) = w * (2 * Q) + 2 * Q := by ring
            have h2 : lead + (h - lead) = h := by omega
            have h3 : 2 * Q * lead + 2 * Q * h + 2 * Q * (h - lead) = 2 * h * (2 * Q) := by
              calc 2 * Q * lead + 2 * Q * h + 2 * Q * (h - lead) = 2 * Q * (lead + (h - lead)) + 2 * Q * h := by ring
                _ = 2 * Q * h + 2 * Q * h := by rw [h2]
                _ = 2 * h * (2 * Q) := by ring
            omega
          simp only [List.getElem?_replicate, hlt_tail, ↓reduceIte, Option.getD_some,
            show toComplex B (0, 0) = 0 by simp [toComplex]]
          symm; refine Finset.sum_eq_zero fun m hm => ?_
          have hm' := List.mem_range.mp hm
          have hσm : (2 * (2 * m + parity) + 1) * d = lead + 4 * d * m := by dsimp only [lead]; ring
          have : 4 * d * (m + 1) ≤ h := by
            rw [← h4half_d]
            calc 4 * d * (m + 1) ≤ 4 * d * half := Nat.mul_le_mul_left _ hm'
              _ = 4 * half * d := by ring
          have : 4 * d * (m + 1) = 4 * d * m + 4 * d := by ring
          simp [hσm, show ¬ (w < lead + 4 * d * m + (3 * d - 2)) by omega]
    have hp0 := hpass_spec 0 (by decide)
    have hp1 := hpass_spec 1 le_rfl
    have hout_eq : out = fxAddLists (
        List.replicate (2 * Q * d) (0, 0) ++
          ((List.range half).map fun m => dyadicBlockAt B B3 Q d gapPad U_list V0_list V1_list (2 * m)).flatten ++
          List.replicate (2 * Q * (h - d)) (0, 0),
        List.replicate (2 * Q * (3 * d)) (0, 0) ++
          ((List.range half).map fun m => dyadicBlockAt B B3 Q d gapPad U_list V0_list V1_list (2 * m + 1)).flatten ++
          List.replicate (2 * Q * (h - 3 * d)) (0, 0)) := by
      simp [out, dyadicLevelPassFn, hℓ0, half, gapPad, d, h]
    have hp0_l : (List.replicate (2 * Q * d) (0, 0) ++
        ((List.range half).map fun m => dyadicBlockAt B B3 Q d gapPad U_list V0_list V1_list (2 * m)).flatten ++
        List.replicate (2 * Q * (h - d)) (0, 0)).length = 4 * Q * h := by
      simpa using hp0.1
    have hp1_l : (List.replicate (2 * Q * (3 * d)) (0, 0) ++
        ((List.range half).map fun m => dyadicBlockAt B B3 Q d gapPad U_list V0_list V1_list (2 * m + 1)).flatten ++
        List.replicate (2 * Q * (h - 3 * d)) (0, 0)).length = 4 * Q * h := by
      simpa using hp1.1
    refine ⟨by rw [hout_eq, fxAddLists_length, hp0_l, hp1_l, min_self], fun w hw r0 hr0 => ?_⟩
    have hidx_lt : w * (2 * Q) + r0 < 4 * Q * h := by
      have : (w + 1) * (2 * Q) ≤ (2 * h) * (2 * Q) := Nat.mul_le_mul_right _ hw
      linarith
    rw [hout_eq, fxAddLists_getD _ _ (by omega) (by omega), toComplex_fxAdd]
    have h0' := hp0.2 w hw r0 hr0
    have h1' := hp1.2 w hw r0 hr0
    simp only [mul_zero, zero_add, one_mul, add_zero] at h0'
    simp only [mul_one] at h1'
    rw [h0', h1']
    -- Split `Finset.range (2^ℓ)` into even `2*m` and odd `2*m + 1` (`m < half`)!
    rw [← h2half]
    set f : ℕ → ℂ := fun b =>
      if (2 * b + 1) * d ≤ w ∧ w < (2 * b + 1) * d + (3 * d - 2) then
        toComplex B ((dyadicBlockMulFn B B3 Q d
          ((U_list.drop ((2 * b + 1) * d)).take d)
          ((V0_list.drop ((2 * b + 1) * d - d)).take d)
          ((V1_list.drop ((2 * b + 1) * d - d)).take d)).getD
          (2 * Q * (w - (2 * b + 1) * d) + r0) (0, 0))
      else 0
    change (∑ m ∈ Finset.range half, f (2 * m)) + (∑ m ∈ Finset.range half, f (2 * m + 1)) =
      ∑ b ∈ Finset.range (2 * half), f b
    rw [← Finset.sum_add_distrib]
    clear hp0 hp1 hp0_l hp1_l hout_eq h0' h1' hpass_spec hblk_len hflat_unif
    induction half with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

/-! ## Section 3: Exact Dyadic Stage 2 Error Bound & Bluestein IDFT Rounding -/

/-- Complex foldl helper for `fxAddLists`. -/
private lemma toComplex_foldl_fxAddLists {α : Type} (B L : ℕ) (f : α → List FxComplex)
    (xs : List α) (hflen : ∀ x ∈ xs, (f x).length = L) (acc : List FxComplex) (hacc : acc.length = L) :
    (xs.foldl (fun a x => fxAddLists (a, f x)) acc).length = L ∧
    ∀ idx < L, toComplex B ((xs.foldl (fun a x => fxAddLists (a, f x)) acc).getD idx (0, 0)) =
      toComplex B (acc.getD idx (0, 0)) + (xs.map fun x => toComplex B ((f x).getD idx (0, 0))).sum := by
  induction xs generalizing acc with
  | nil => simp [hacc]
  | cons x rest ih =>
    have hfx := hflen x List.mem_cons_self
    have hacc' : (fxAddLists (acc, f x)).length = L := by rw [fxAddLists_length, hacc, hfx, min_self]
    have hrec := ih (fun y hy => hflen y (List.mem_cons_of_mem x hy)) (fxAddLists (acc, f x)) hacc'
    refine ⟨hrec.1, fun idx hidx => ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [hrec.2 idx hidx, fxAddLists_getD _ _ (by omega) (by omega), toComplex_fxAdd]
    ring

set_option maxHeartbeats 600000 in
/-- **Dyadic Stage 2 Exact Complex Error Bound (`dyadicNodeFlatFn_error_le`):**
At a single node `k`, given exact DFT evaluations `(FStar σ, GStar σ')` and fixed-point
Stage 1 outputs `(uNode, vNode)` approximating them within `E_dft`, for EVERY `w < 2 * h`
and EVERY `r0 < 2 * Q`:
`toComplex B ((dyadicNodeFlatFn ...).getD (w * (2 * Q) + r0) (0, 0))` approximates
`∑ σ < h, ∑ σ' < h, if σ' < σ ∧ 2*σ - σ' - 1 = w then ∑ u < W3, ∑ v < W3, if (u+v)/W1 = r0 then FStar σ u * GStar σ' v * φ_t((u+v)%W1) else 0 else 0`
within explicit error `h * (8 * W3 * W1 * (M_dft + 1) * E_dft + 4 * e * W1 / 2^B)`! -/
theorem dyadicNodeFlatFn_error_le
    {cp : ConvParams} {e t M : ℕ}
    (hW1 : 1 ≤ cpW1 cp) (hQ : 1 ≤ cpQ cp) (he : 1 ≤ e)
    (alphas : List ℕ) (hal_pw : alphas.Pairwise (· < ·)) (hal_lt : ∀ α ∈ alphas, α < cpW1 cp)
    (uTagsList vTagsList : List (List ℕ))
    (uSlices vSlices : List (List FxComplex))
    (huL : uTagsList.length = 2 ^ e) (hvL : vTagsList.length = 2 ^ e)
    (husL : uSlices.length = 2 ^ e) (hvsL : vSlices.length = 2 ^ e)
    (hu_ok : ∀ σ < 2 ^ e,
      let ut := uTagsList.getD σ []; let us := uSlices.getD σ []
      ut.Pairwise (· < ·) ∧ (∀ tag ∈ ut, tag < cpW3 cp ∧ tag / cpQ cp ∈ alphas) ∧ us.length = ut.length)
    (hv_ok : ∀ σ' < 2 ^ e,
      let vt := vTagsList.getD σ' []; let vs := vSlices.getD σ' []
      vt.Pairwise (· < ·) ∧ (∀ v ∈ vt, v < cpW3 cp) ∧ vs.length = vt.length)
    (hM_pos : 1 ≤ M) (hW1M : cpW1 cp * M ≤ 2 ^ cpB3 cp)
    (hB3_bound : (4 * cpQ cp * 2 ^ e) * (cpW1 cp * M) ^ 2 < 2 ^ cpB3 cp)
    (habs_u : ∀ σ < 2 ^ e, ∀ z ∈ uSlices.getD σ [], z.1.natAbs < M ∧ z.2.natAbs < M)
    (habs_v : ∀ σ' < 2 ^ e, ∀ z ∈ vSlices.getD σ' [], z.1.natAbs < M ∧ z.2.natAbs < M)
    (FStar GStar : ℕ → ℕ → ℂ)
    {M_dft E_dft : ℝ} (hMd : 0 ≤ M_dft) (hEd : 0 ≤ E_dft) (hEd1 : E_dft ≤ 1)
    (happrox : ∀ σ < 2 ^ e, ∀ u < cpW3 cp,
      let F_fx := stage1Lookup (uTagsList.getD σ []) (uSlices.getD σ []) (stage1Tag true (cpW1 cp) (cpQ cp) u)
      let G_fx := stage1Lookup (vTagsList.getD σ []) (vSlices.getD σ []) u
      ‖toComplex (cpB cp) F_fx - FStar σ u‖ ≤ E_dft ∧
      ‖toComplex (cpB cp) G_fx - GStar σ u‖ ≤ E_dft ∧
      ‖FStar σ u‖ ≤ M_dft ∧ ‖GStar σ u‖ ≤ M_dft) :
    let uNode : List NodePairs := (uTagsList.zip uSlices).map fun p => p.1.zip p.2
    let vNode : List NodePairs := (vTagsList.zip vSlices).map fun p => p.1.zip p.2
    let out := dyadicNodeFlatFn cp e t alphas uNode vNode
    out.length = 4 * cpQ cp * 2 ^ e ∧
    ∀ w < 2 * 2 ^ e, ∀ r0 < 2 * cpQ cp,
      ‖toComplex (cpB cp) (out.getD (w * (2 * cpQ cp) + r0) (0, 0)) -
        ∑ σ ∈ Finset.range (2 ^ e), ∑ σ' ∈ Finset.range (2 ^ e),
          if σ' < σ ∧ 2 * σ - σ' - 1 = w then
            ∑ u ∈ Finset.range (cpW3 cp), ∑ v ∈ Finset.range (cpW3 cp),
              if (u + v) / cpW1 cp = r0 then
                FStar σ u * GStar σ' v *
                  (if channelPhi (cpB1 cp) (cpR2 cp) (cpPf2 cp) t ((u + v) % cpW1 cp) = true then (1 : ℂ) else 0)
              else 0
          else 0‖ ≤
      (2 ^ e : ℝ) * (8 * (cpW3 cp : ℝ) * (cpW1 cp : ℝ) * (M_dft + 1) * E_dft +
        8 * (e : ℝ) * (cpW1 cp : ℝ) / (2 : ℝ) ^ (cpB cp)) := by
  intro uNode vNode out
  set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp
  set R2 := cpR2 cp; set P_f2 := cpPf2 cp; set B := cpB cp; set B3 := cpB3 cp
  set h := 2 ^ e
  have huNode_len : uNode.length = h := by simp [uNode, huL, husL, h]
  have hvNode_len : vNode.length = h := by simp [vNode, hvL, hvsL, h]
  have huNode_get : ∀ σ < h, uNode.getD σ [] = (uTagsList.getD σ []).zip (uSlices.getD σ []) := fun σ hσ => by
    simp [uNode, List.getD_eq_getElem?_getD, huL, husL, hσ, h]
  have hvNode_get : ∀ σ' < h, vNode.getD σ' [] = (vTagsList.getD σ' []).zip (vSlices.getD σ' []) := fun σ' hσ' => by
    simp [vNode, List.getD_eq_getElem?_getD, hvL, hvsL, hσ', h]
  let F_fx : ℕ → ℕ → FxComplex := fun σ u =>
    stage1Lookup (uTagsList.getD σ []) (uSlices.getD σ []) (stage1Tag true W1 Q u)
  let G_fx : ℕ → ℕ → FxComplex := fun σ' v =>
    stage1Lookup (vTagsList.getD σ' []) (vSlices.getD σ' []) v
  -- Exact lookup properties for `U_list`, `V0_list`, `V1_list` at any `α < W1`
  have hUV_for_alpha : ∀ α < W1,
      let U_list := uNode.map (stage2BuildUForAlpha Q α)
      let vctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), α))
      let V01 := vNode.map (stage2BuildV01 vctx)
      let V0_list := V01.map Prod.fst
      let V1_list := V01.map Prod.snd
      U_list.length = h ∧ V0_list.length = h ∧ V1_list.length = h ∧
      (∀ p ∈ U_list, p.length = Q) ∧ (∀ p ∈ V0_list, p.length = Q) ∧ (∀ p ∈ V1_list, p.length = Q) ∧
      (∀ σ < h, U_list.getD σ [] = stage2BuildU W1 Q (F_fx σ) α) ∧
      (∀ σ' < h, V0_list.getD σ' [] = stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 0) ∧
      (∀ σ' < h, V1_list.getD σ' [] = stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 1) ∧
      (∀ p ∈ U_list, ∀ z ∈ p, z.1.natAbs < W1 * M ∧ z.2.natAbs < W1 * M) ∧
      (∀ p ∈ V0_list, ∀ z ∈ p, z.1.natAbs < W1 * M ∧ z.2.natAbs < W1 * M) ∧
      (∀ p ∈ V1_list, ∀ z ∈ p, z.1.natAbs < W1 * M ∧ z.2.natAbs < W1 * M) := by
    intro α hα U_list vctx V01 V0_list V1_list
    have hU_get : ∀ σ < h, U_list.getD σ [] = stage2BuildU W1 Q (F_fx σ) α := fun σ hσ => by
      dsimp only [U_list]
      have h1 : (uNode.map (stage2BuildUForAlpha Q α)).getD σ [] =
          stage2BuildUForAlpha Q α (uNode.getD σ []) := by
        simp [List.getD_eq_getElem?_getD, huNode_len, hσ]
      rw [h1, huNode_get σ hσ]
      have hok := hu_ok σ hσ
      exact stage2BuildUForAlpha_spec hW1 hQ hα _ _ hok.1 (fun tag htag => (hok.2.1 tag htag).1) hok.2.2
    have hV01_get : ∀ σ' < h, V01.getD σ' ([], []) =
        (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 0, stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 1) := fun σ' hσ' => by
      dsimp only [V01]
      have h1 : (vNode.map (stage2BuildV01 vctx)).getD σ' ([], []) =
          stage2BuildV01 vctx (vNode.getD σ' []) := by
        simp [List.getD_eq_getElem?_getD, hvNode_len, hσ']
      rw [h1, hvNode_get σ' hσ']
      have hok := hv_ok σ' hσ'
      exact stage2BuildV01_spec hW1 hQ hα _ _ hok.1 hok.2.1 hok.2.2
    have hV0_get : ∀ σ' < h, V0_list.getD σ' [] = stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 0 := fun σ' hσ' => by
      have h1 : V0_list.getD σ' [] = (V01.getD σ' ([], [])).1 := by
        dsimp only [V0_list, V01]; simp [List.getD_eq_getElem?_getD, hvNode_len, hσ']
      rw [h1, hV01_get σ' hσ']
    have hV1_get : ∀ σ' < h, V1_list.getD σ' [] = stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 1 := fun σ' hσ' => by
      have h1 : V1_list.getD σ' [] = (V01.getD σ' ([], [])).2 := by
        dsimp only [V1_list, V01]; simp [List.getD_eq_getElem?_getD, hvNode_len, hσ']
      rw [h1, hV01_get σ' hσ']
    have hU_len : U_list.length = h := by simp [U_list, huNode_len]
    have hV0_len : V0_list.length = h := by simp [V0_list, V01, hvNode_len]
    have hV1_len : V1_list.length = h := by simp [V1_list, V01, hvNode_len]
    -- Element magnitude bounds (`< W1 * M`):
    have hF_abs : ∀ σ < h, ∀ u, (F_fx σ u).1.natAbs < M ∧ (F_fx σ u).2.natAbs < M := fun σ hσ u => by
      have hmem_or : F_fx σ u = (0, 0) ∨ F_fx σ u ∈ uSlices.getD σ [] := by
        have hgen : ∀ (ts : List ℕ) (zs : List FxComplex) (k : ℕ),
            stage1Lookup ts zs k = (0, 0) ∨ stage1Lookup ts zs k ∈ zs := by
          intro ts; induction ts with
          | nil => intro _ _; left; rfl
          | cons a ta ih =>
            intro zs k; cases zs with
            | nil => left; rfl
            | cons z tz =>
              unfold stage1Lookup; split_ifs
              · right; exact List.mem_cons_self
              · rcases ih tz k with h0 | hm
                · left; exact h0
                · right; exact List.mem_cons_of_mem z hm
        exact hgen _ _ _
      rcases hmem_or with h0 | hm
      · rw [h0]; exact ⟨hM_pos, hM_pos⟩
      · exact habs_u σ hσ _ hm
    have hG_abs : ∀ σ' < h, ∀ v, (G_fx σ' v).1.natAbs < M ∧ (G_fx σ' v).2.natAbs < M := fun σ' hσ' v => by
      have hmem_or : G_fx σ' v = (0, 0) ∨ G_fx σ' v ∈ vSlices.getD σ' [] := by
        have hgen : ∀ (ts : List ℕ) (zs : List FxComplex) (k : ℕ),
            stage1Lookup ts zs k = (0, 0) ∨ stage1Lookup ts zs k ∈ zs := by
          intro ts; induction ts with
          | nil => intro _ _; left; rfl
          | cons a ta ih =>
            intro zs k; cases zs with
            | nil => left; rfl
            | cons z tz =>
              unfold stage1Lookup; split_ifs
              · right; exact List.mem_cons_self
              · rcases ih tz k with h0 | hm
                · left; exact h0
                · right; exact List.mem_cons_of_mem z hm
        exact hgen _ _ _
      rcases hmem_or with h0 | hm
      · rw [h0]; exact ⟨hM_pos, hM_pos⟩
      · exact habs_v σ' hσ' _ hm
    have hV_abs : ∀ σ' < h, ∀ η, ∀ z ∈ stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α η,
        z.1.natAbs < W1 * M ∧ z.2.natAbs < W1 * M := by
      intro σ' hσ' η z hz
      unfold stage2BuildV at hz
      rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
      have hfold_le : ∀ (s : Finset ℕ) (f : ℕ → FxComplex),
          (∀ x ∈ s, (f x).1.natAbs < M ∧ (f x).2.natAbs < M) →
          (s.fold fxAdd (0, 0) f).1.natAbs ≤ s.card * (M - 1) ∧
          (s.fold fxAdd (0, 0) f).2.natAbs ≤ s.card * (M - 1) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s' ha ih =>
          intro hf
          have ha_bd := hf a (Finset.mem_insert_self a s')
          have hr := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          rw [Finset.fold_insert ha, Finset.card_insert_of_notMem ha]
          have h1 : ((fxAdd (f a) (s'.fold fxAdd (0, 0) f)).1).natAbs ≤
              (f a).1.natAbs + (s'.fold fxAdd (0, 0) f).1.natAbs := Int.natAbs_add_le _ _
          have h2 : ((fxAdd (f a) (s'.fold fxAdd (0, 0) f)).2).natAbs ≤
              (f a).2.natAbs + (s'.fold fxAdd (0, 0) f).2.natAbs := Int.natAbs_add_le _ _
          have h3 : (s'.card + 1) * (M - 1) = s'.card * (M - 1) + (M - 1) := by ring
          exact ⟨by omega, by omega⟩
      have h0 := hfold_le (Finset.range W1)
        (fun β => if (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then G_fx σ' (j * W1 + β) else (0, 0))
        fun β _ => by
          split_ifs
          · exact hG_abs σ' hσ' _
          · exact ⟨hM_pos, hM_pos⟩
      rw [Finset.card_range] at h0
      have h2 : W1 * (M - 1) + W1 = W1 * M := by
        calc W1 * (M - 1) + W1 = W1 * ((M - 1) + 1) := by ring
          _ = W1 * M := by rw [Nat.sub_add_cancel hM_pos]
      have hW1_pos : 1 ≤ W1 := hW1
      exact ⟨by omega, by omega⟩
    refine ⟨hU_len, hV0_len, hV1_len, ?_, ?_, ?_, hU_get, hV0_get, hV1_get, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_iff_getElem.mp hp with ⟨σ, hσ, rfl⟩
      have hσh : σ < h := by omega
      have hget : U_list[σ] = U_list.getD σ [] := by simp [List.getD_eq_getElem?_getD, hσ]
      rw [hget, hU_get σ hσh]; simp [stage2BuildU]
    · intro p hp; rcases List.mem_iff_getElem.mp hp with ⟨σ', hσ', rfl⟩
      have hσh : σ' < h := by omega
      have hget : V0_list[σ'] = V0_list.getD σ' [] := by simp [List.getD_eq_getElem?_getD, hσ']
      rw [hget, hV0_get σ' hσh]; simp [stage2BuildV]
    · intro p hp; rcases List.mem_iff_getElem.mp hp with ⟨σ', hσ', rfl⟩
      have hσh : σ' < h := by omega
      have hget : V1_list[σ'] = V1_list.getD σ' [] := by simp [List.getD_eq_getElem?_getD, hσ']
      rw [hget, hV1_get σ' hσh]; simp [stage2BuildV]
    · intro p hp z hz; rcases List.mem_iff_getElem.mp hp with ⟨σ, hσ, rfl⟩
      have hσh : σ < h := by omega
      have hget : U_list[σ] = U_list.getD σ [] := by simp [List.getD_eq_getElem?_getD, hσ]
      rw [hget, hU_get σ hσh] at hz
      rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
      have ha := hF_abs σ hσh (i * W1 + α)
      have hMle : M ≤ W1 * M := Nat.le_mul_of_pos_left M hW1
      exact ⟨lt_of_lt_of_le ha.1 hMle, lt_of_lt_of_le ha.2 hMle⟩
    · intro p hp z hz; rcases List.mem_iff_getElem.mp hp with ⟨σ', hσ', rfl⟩
      have hσh : σ' < h := by omega
      have hget : V0_list[σ'] = V0_list.getD σ' [] := by simp [List.getD_eq_getElem?_getD, hσ']
      rw [hget, hV0_get σ' hσh] at hz
      exact hV_abs σ' hσh 0 z hz
    · intro p hp z hz; rcases List.mem_iff_getElem.mp hp with ⟨σ', hσ', rfl⟩
      have hσh : σ' < h := by omega
      have hget : V1_list[σ'] = V1_list.getD σ' [] := by simp [List.getD_eq_getElem?_getD, hσ']
      rw [hget, hV1_get σ' hσh] at hz
      exact hV_abs σ' hσh 1 z hz
  -- Apply `toComplex_foldl_fxAddLists` over `alphas` and `List.range e`!
  have halpha_step : ∀ α ∈ alphas,
      let U_list := uNode.map (stage2BuildUForAlpha Q α)
      let vctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), α))
      let V01 := vNode.map (stage2BuildV01 vctx)
      let V0_list := V01.map Prod.fst
      let V1_list := V01.map Prod.snd
      (dyadicAlphaLevelsFn B B3 Q e U_list V0_list V1_list).length = 4 * Q * h ∧
      ∀ w < 2 * h, ∀ r0 < 2 * Q,
        ‖toComplex B ((dyadicAlphaLevelsFn B B3 Q e U_list V0_list V1_list).getD (w * (2 * Q) + r0) (0, 0)) -
          ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
            if σ' < σ ∧ 2 * σ - σ' - 1 = w then
              (fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 0) +
               Polynomial.X * fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 1)).coeff r0
            else 0‖ ≤ 8 * (e : ℝ) / (2 : ℝ) ^ B := by
    intro α hαm
    have hα : α < W1 := hal_lt α hαm
    have huv := hUV_for_alpha α hα
    dsimp only at huv ⊢
    set U_list := uNode.map (stage2BuildUForAlpha Q α)
    set vctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), α))
    set V01 := vNode.map (stage2BuildV01 vctx)
    set V0_list := V01.map Prod.fst
    set V1_list := V01.map Prod.snd
    have hlev_len : ∀ ℓ ∈ List.range e, (dyadicLevelPassFn B B3 Q e U_list V0_list V1_list ℓ).length = 4 * Q * h :=
      fun ℓ hℓ => (dyadicLevelPassFn_spec hQ he U_list V0_list V1_list huv.1 huv.2.1 huv.2.2.1
        huv.2.2.2.1 huv.2.2.2.2.1 huv.2.2.2.2.2.1 ℓ (List.mem_range.mp hℓ)).1
    have hfold := toComplex_foldl_fxAddLists B (4 * Q * h)
      (dyadicLevelPassFn B B3 Q e U_list V0_list V1_list) (List.range e) hlev_len
      (List.replicate (4 * Q * h) (0, 0)) List.length_replicate
    refine ⟨hfold.1, fun w hw r0 hr0 => ?_⟩
    have hidx_lt : w * (2 * Q) + r0 < 4 * Q * h := by
      have : (w + 1) * (2 * Q) ≤ (2 * h) * (2 * Q) := Nat.mul_le_mul_right _ hw
      linarith
    rw [dyadicAlphaLevelsFn, hfold.2 (w * (2 * Q) + r0) hidx_lt]
    have hzero_init : toComplex B ((List.replicate (4 * Q * h) (0, 0)).getD (w * (2 * Q) + r0) (0, 0)) = 0 := by
      simp [List.getD_eq_getElem?_getD, hidx_lt, toComplex]
    rw [hzero_init, zero_add]
    have hsum_range : ∀ (n : ℕ) (f : ℕ → ℂ), ((List.range n).map f).sum = ∑ ℓ ∈ Finset.range n, f ℓ := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    rw [hsum_range]
    -- Rewrite exact target sum over `(σ, σ')` as sum over `(ℓ, b, i, j)` via `dyadic_pair_unique`!
    let term : ℕ → ℕ → ℂ := fun σ σ' =>
      (fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 0) +
       Polynomial.X * fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 1)).coeff r0
    have hreidx :
        (∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
          if σ' < σ ∧ 2 * σ - σ' - 1 = w then term σ σ' else 0) =
        ∑ ℓ ∈ Finset.range e, ∑ b ∈ Finset.range (2 ^ ℓ),
          let d := 2 ^ (e - 1 - ℓ)
          let σ0 := (2 * b + 1) * d
          if σ0 ≤ w ∧ w < σ0 + (3 * d - 2) then
            ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
              if 2 * i + j = w - σ0 then term (σ0 + i) (σ0 - 1 - j) else 0
          else 0 := by
      -- Express each `(σ, σ')` with `σ' < σ` as unique `(ℓ, b)` and sum over `(i, j)`!
      have hinner_eq : ∀ ℓ ∈ Finset.range e, ∀ b ∈ Finset.range (2 ^ ℓ),
          let d := 2 ^ (e - 1 - ℓ)
          let σ0 := (2 * b + 1) * d
          (if σ0 ≤ w ∧ w < σ0 + (3 * d - 2) then
            ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
              if 2 * i + j = w - σ0 then term (σ0 + i) (σ0 - 1 - j) else 0
          else 0) =
          ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
            if σ' < σ ∧ 2 * σ - σ' - 1 = w ∧ σ0 - d ≤ σ' ∧ σ' < σ0 ∧ σ0 ≤ σ ∧ σ < σ0 + d then
              term σ σ'
            else 0 := by
        intro ℓ hℓ b hb d σ0
        have hℓ' : ℓ < e := Finset.mem_range.mp hℓ
        have hb' : b < 2 ^ ℓ := Finset.mem_range.mp hb
        have hd_pos : 1 ≤ d := Nat.one_le_two_pow
        have h2ℓd : 2 ^ ℓ * (2 * d) = h := by
          dsimp only [h, d]
          have : 2 ^ ℓ * (2 * 2 ^ (e - 1 - ℓ)) = 2 ^ (ℓ + 1 + (e - 1 - ℓ)) := by ring
          rw [this]; congr 1; omega
        have hσ0_hi : σ0 + d ≤ h := by
          have : σ0 + d = (b + 1) * (2 * d) := by dsimp only [σ0]; ring
          rw [this, ← h2ℓd]; exact Nat.mul_le_mul_right _ hb'
        have hd_le_σ0 : d ≤ σ0 := Nat.le_mul_of_pos_left d (by omega)
        -- Push outer `if` inside and match via bijection `(i, j) ↦ (σ0 + i, σ0 - 1 - j)`!
        have hl : (if σ0 ≤ w ∧ w < σ0 + (3 * d - 2) then
            ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
              if 2 * i + j = w - σ0 then term (σ0 + i) (σ0 - 1 - j) else 0
          else 0) =
            ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
              if σ0 + (2 * i + j) = w then term (σ0 + i) (σ0 - 1 - j) else 0 := by
          by_cases hwin : σ0 ≤ w ∧ w < σ0 + (3 * d - 2)
          · rw [ite_eq_left_iff.mpr (fun h => absurd hwin h)]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have : (2 * i + j = w - σ0) ↔ (σ0 + (2 * i + j) = w) := by omega
            simp [this]
          · simp only [hwin, ↓reduceIte]; symm
            refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
            have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
            simp [show σ0 + (2 * i + j) ≠ w by omega]
        rw [hl, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => (σ0 + p.1, σ0 - 1 - p.2)) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          have hsh := h3_dyadic_block_index_shift hd_pos hd_le_σ0 hp.1.1 hp.1.2
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, hsh.1, by rw [hsh.2, hp.2], by omega, by omega, by omega, by omega⟩
        · intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp1 hp2
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          exact Prod.ext (by omega) (by omega)
        · intro q hq
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
          rcases hq with ⟨_, hlt, hw_eq, h1, h2, h3, h4⟩
          refine ⟨(q.1 - σ0, σ0 - 1 - q.2), ?_, Prod.ext (by omega) (by omega)⟩
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun b hb => hinner_eq ℓ hℓ b hb]
      -- Swap `∑ ℓ, ∑ b` inside `∑ σ, ∑ σ'` and collapse via `dyadic_pair_unique`!
      conv_rhs =>
        arg 2; ext ℓ; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      conv_rhs =>
        arg 2; ext ℓ; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ' hσ' => ?_
      have hσ_lt : σ < h := Finset.mem_range.mp hσ
      by_cases hcond : σ' < σ ∧ 2 * σ - σ' - 1 = w
      · simp only [hcond.1, hcond.2, true_and, and_self, ↓reduceIte]
        obtain ⟨⟨ℓ0, b0⟩, ⟨hℓ0, hb0, hbox0⟩, huniq⟩ := dyadic_pair_unique he hcond.1 hσ_lt
        symm
        rw [Finset.sum_eq_single ℓ0]
        · rw [Finset.sum_eq_single b0]
          · simp [hbox0]
          · intro b hb hne
            have hnot : ¬ ((2 * b + 1) * 2 ^ (e - 1 - ℓ0) - 2 ^ (e - 1 - ℓ0) ≤ σ' ∧
                σ' < (2 * b + 1) * 2 ^ (e - 1 - ℓ0) ∧
                (2 * b + 1) * 2 ^ (e - 1 - ℓ0) ≤ σ ∧
                σ < (2 * b + 1) * 2 ^ (e - 1 - ℓ0) + 2 ^ (e - 1 - ℓ0)) := by
              intro hc
              have heq := huniq (ℓ0, b) ⟨hℓ0, Finset.mem_range.mp hb, hc⟩
              exact hne (congrArg Prod.snd heq)
            exact ite_eq_right_iff.mpr fun hc => absurd hc hnot
          · intro hnot; exact absurd (Finset.mem_range.mpr hb0) hnot
        · intro ℓ hℓ hne
          refine Finset.sum_eq_zero fun b hb => ?_
          have hnot : ¬ ((2 * b + 1) * 2 ^ (e - 1 - ℓ) - 2 ^ (e - 1 - ℓ) ≤ σ' ∧
              σ' < (2 * b + 1) * 2 ^ (e - 1 - ℓ) ∧
              (2 * b + 1) * 2 ^ (e - 1 - ℓ) ≤ σ ∧
              σ < (2 * b + 1) * 2 ^ (e - 1 - ℓ) + 2 ^ (e - 1 - ℓ)) := by
            intro hc
            have heq := huniq (ℓ, b) ⟨Finset.mem_range.mp hℓ, Finset.mem_range.mp hb, hc⟩
            exact hne (congrArg Prod.fst heq)
          exact ite_eq_right_iff.mpr fun hc => absurd hc hnot
        · intro hnot; exact absurd (Finset.mem_range.mpr hℓ0) hnot
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hcond)]
        symm; refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun b _ => ?_
        exact ite_eq_right_iff.mpr fun hc => absurd ⟨hc.1, hc.2.1⟩ hcond
    rw [hreidx, ← Finset.sum_sub_distrib]
    have hlev_err : ∀ ℓ ∈ Finset.range e,
        ‖toComplex B ((dyadicLevelPassFn B B3 Q e U_list V0_list V1_list ℓ).getD (w * (2 * Q) + r0) (0, 0)) -
          ∑ b ∈ Finset.range (2 ^ ℓ),
            let d := 2 ^ (e - 1 - ℓ)
            let σ0 := (2 * b + 1) * d
            if σ0 ≤ w ∧ w < σ0 + (3 * d - 2) then
              ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
                if 2 * i + j = w - σ0 then term (σ0 + i) (σ0 - 1 - j) else 0
            else 0‖ ≤ 8 / (2 : ℝ) ^ B := by
      intro ℓ hℓ
      have hℓ' : ℓ < e := Finset.mem_range.mp hℓ
      set d := 2 ^ (e - 1 - ℓ)
      have hd_pos : 1 ≤ d := Nat.one_le_two_pow
      have h2ℓd : 2 ^ ℓ * (2 * d) = h := by
        dsimp only [h, d]
        have : 2 ^ ℓ * (2 * 2 ^ (e - 1 - ℓ)) = 2 ^ (ℓ + 1 + (e - 1 - ℓ)) := by ring
        rw [this]; congr 1; omega
      have hpass := (dyadicLevelPassFn_spec (B := B) (B3 := B3) hQ he U_list V0_list V1_list huv.1 huv.2.1 huv.2.2.1
        huv.2.2.2.1 huv.2.2.2.2.1 huv.2.2.2.2.2.1 ℓ hℓ').2 w hw r0 hr0
      rw [hpass, ← Finset.sum_sub_distrib]
      -- At level `ℓ`, at most 2 blocks `b < 2^ℓ` (at most one even and at most one odd) satisfy
      -- `σ0 ≤ w < σ0 + (3 * d - 2)`! Bound each active block by `4 / 2^B`!
      have hblk_err : ∀ b ∈ Finset.range (2 ^ ℓ),
          ‖(if (2 * b + 1) * d ≤ w ∧ w < (2 * b + 1) * d + (3 * d - 2) then
              toComplex B ((dyadicBlockMulFn B B3 Q d
                ((U_list.drop ((2 * b + 1) * d)).take d)
                ((V0_list.drop ((2 * b + 1) * d - d)).take d)
                ((V1_list.drop ((2 * b + 1) * d - d)).take d)).getD
                (2 * Q * (w - (2 * b + 1) * d) + r0) (0, 0))
            else 0) -
           (if (2 * b + 1) * d ≤ w ∧ w < (2 * b + 1) * d + (3 * d - 2) then
              ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
                if 2 * i + j = w - (2 * b + 1) * d then term ((2 * b + 1) * d + i) ((2 * b + 1) * d - 1 - j) else 0
            else 0)‖ ≤
          if (2 * b + 1) * d ≤ w ∧ w < (2 * b + 1) * d + (3 * d - 2) then 4 / (2 : ℝ) ^ B else 0 := by
        intro b hb
        have hb' : b < 2 ^ ℓ := Finset.mem_range.mp hb
        set σ0 := (2 * b + 1) * d
        by_cases hwin : σ0 ≤ w ∧ w < σ0 + (3 * d - 2)
        · simp only [hwin]
          have hσ0_hi : σ0 + d ≤ h := by
            have : σ0 + d = (b + 1) * (2 * d) := by dsimp only [σ0]; ring
            rw [this, ← h2ℓd]; exact Nat.mul_le_mul_right _ hb'
          have hd_le_h : d ≤ h := by
            have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
            nlinarith
          have hB3_d : (4 * Q * d) * (W1 * M) ^ 2 < 2 ^ B3 := by
            calc (4 * Q * d) * (W1 * M) ^ 2 ≤ (4 * Q * h) * (W1 * M) ^ 2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd_le_h)
              _ < 2 ^ B3 := hB3_bound
          have hbm := dyadicBlockMulFn_slice_error (B := B) (B3 := B3) (Q := Q) (d := d) (M := W1 * M)
            hQ hd_pos
            ((U_list.drop σ0).take d) ((V0_list.drop (σ0 - d)).take d) ((V1_list.drop (σ0 - d)).take d)
            (by rw [List.length_take, List.length_drop, huv.1]; omega)
            (by rw [List.length_take, List.length_drop, huv.2.1]; omega)
            (by rw [List.length_take, List.length_drop, huv.2.2.1]; omega)
            (fun p hp => huv.2.2.2.1 p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
            (fun p hp => huv.2.2.2.2.1 p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
            (fun p hp => huv.2.2.2.2.2.1 p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
            (fun p hp => huv.2.2.2.2.2.2.2.2.2.1 p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
            (fun p hp => huv.2.2.2.2.2.2.2.2.2.2.1 p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
            (fun p hp => huv.2.2.2.2.2.2.2.2.2.2.2 p (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
            (Nat.mul_pos hW1 hM_pos) hW1M hB3_d (w - σ0) r0 (by omega) hr0
          -- Match slice `.getD` with `stage2BuildU` / `stage2BuildV`!
          have hmatch : ∀ i ∈ Finset.range d, ∀ j ∈ Finset.range d,
              (fxPoly B (((U_list.drop σ0).take d).getD i []) *
                fxPoly B (((V0_list.drop (σ0 - d)).take d).getD (d - 1 - j) []) +
               Polynomial.X * fxPoly B (((U_list.drop σ0).take d).getD i []) *
                fxPoly B (((V1_list.drop (σ0 - d)).take d).getD (d - 1 - j) [])).coeff r0 =
              term (σ0 + i) (σ0 - 1 - j) := by
            intro i hi j hj
            have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
            have h1 : ((U_list.drop σ0).take d).getD i [] = stage2BuildU W1 Q (F_fx (σ0 + i)) α := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi', List.getElem?_drop,
                ← List.getD_eq_getElem?_getD, huv.2.2.2.2.2.2.1 (σ0 + i) (by omega)]
            have h2 : ((V0_list.drop (σ0 - d)).take d).getD (d - 1 - j) [] =
                stage2BuildV W1 Q B1 R2 P_f2 t (G_fx (σ0 - 1 - j)) α 0 := by
              have hdj : d - 1 - j < d := by omega
              have hidx_v : (σ0 - d) + (d - 1 - j) = σ0 - 1 - j := by
                have : d ≤ σ0 := Nat.le_mul_of_pos_left d (by omega); omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hdj, List.getElem?_drop,
                hidx_v, ← List.getD_eq_getElem?_getD, huv.2.2.2.2.2.2.2.1 (σ0 - 1 - j) (by omega)]
            have h3 : ((V1_list.drop (σ0 - d)).take d).getD (d - 1 - j) [] =
                stage2BuildV W1 Q B1 R2 P_f2 t (G_fx (σ0 - 1 - j)) α 1 := by
              have hdj : d - 1 - j < d := by omega
              have hidx_v : (σ0 - d) + (d - 1 - j) = σ0 - 1 - j := by
                have : d ≤ σ0 := Nat.le_mul_of_pos_left d (by omega); omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hdj, List.getElem?_drop,
                hidx_v, ← List.getD_eq_getElem?_getD, huv.2.2.2.2.2.2.2.2.1 (σ0 - 1 - j) (by omega)]
            rw [h1, h2, h3]
          have hsum_eq : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
              if 2 * i + j = w - σ0 then
                (fxPoly B (((U_list.drop σ0).take d).getD i []) *
                  fxPoly B (((V0_list.drop (σ0 - d)).take d).getD (d - 1 - j) []) +
                 Polynomial.X * fxPoly B (((U_list.drop σ0).take d).getD i []) *
                  fxPoly B (((V1_list.drop (σ0 - d)).take d).getD (d - 1 - j) [])).coeff r0
              else 0) =
              ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
                if 2 * i + j = w - σ0 then term (σ0 + i) (σ0 - 1 - j) else 0 := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
            split_ifs
            · exact hmatch i hi j hj
            · rfl
          rw [← hsum_eq]; exact hbm
        · simp [hwin]
      -- At most 2 active `b` satisfy `(2*b+1)*d ≤ w < (2*b+1)*d + 3*d - 2`: any two differ by at most 1!
      have hcard_le2 : ((Finset.range (2 ^ ℓ)).filter fun b =>
          (2 * b + 1) * d ≤ w ∧ w < (2 * b + 1) * d + (3 * d - 2)).card ≤ 2 := by
        set S := (Finset.range (2 ^ ℓ)).filter fun b =>
          (2 * b + 1) * d ≤ w ∧ w < (2 * b + 1) * d + (3 * d - 2)
        by_cases hne : S.Nonempty
        · set bmin := S.min' hne
          have hbmin : bmin ∈ Finset.range (2 ^ ℓ) ∧ ((2 * bmin + 1) * d ≤ w ∧ w < (2 * bmin + 1) * d + (3 * d - 2)) :=
            Finset.mem_filter.mp (S.min'_mem hne)
          have hsub : S ⊆ {bmin, bmin + 1} := by
            intro b hb
            have hle : bmin ≤ b := S.min'_le b hb
            have hbf := Finset.mem_filter.mp hb
            have hlt2 : b ≤ bmin + 1 := by
              by_contra hgt; push Not at hgt
              have h1 : (2 * (bmin + 2) + 1) * d ≤ (2 * b + 1) * d := Nat.mul_le_mul_right d (by omega)
              have h2 : (2 * (bmin + 2) + 1) * d = (2 * bmin + 1) * d + 4 * d := by ring
              omega
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          calc S.card ≤ ({bmin, bmin + 1} : Finset ℕ).card := Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      calc ‖∑ b ∈ Finset.range (2 ^ ℓ), _‖
          ≤ ∑ b ∈ Finset.range (2 ^ ℓ), ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ b ∈ Finset.range (2 ^ ℓ),
              if (2 * b + 1) * d ≤ w ∧ w < (2 * b + 1) * d + (3 * d - 2) then 4 / (2 : ℝ) ^ B else 0 :=
            Finset.sum_le_sum hblk_err
        _ = (((Finset.range (2 ^ ℓ)).filter fun b =>
              (2 * b + 1) * d ≤ w ∧ w < (2 * b + 1) * d + (3 * d - 2)).card : ℝ) * (4 / (2 : ℝ) ^ B) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) * (4 / (2 : ℝ) ^ B) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le2) (by positivity)
        _ = 8 / (2 : ℝ) ^ B := by ring
    calc ‖∑ ℓ ∈ Finset.range e, _‖
        ≤ ∑ ℓ ∈ Finset.range e, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _ℓ ∈ Finset.range e, (8 / (2 : ℝ) ^ B) := Finset.sum_le_sum hlev_err
      _ = 8 * (e : ℝ) / (2 : ℝ) ^ B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Now fold across `α ∈ alphas`!
  have hfold_al := toComplex_foldl_fxAddLists B (4 * Q * h)
    (fun α =>
      let U_list := uNode.map (stage2BuildUForAlpha Q α)
      let vctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), α))
      let V01 := vNode.map (stage2BuildV01 vctx)
      dyadicAlphaLevelsFn B B3 Q e U_list (V01.map Prod.fst) (V01.map Prod.snd))
    alphas (fun α hα => (halpha_step α hα).1)
    (List.replicate (4 * Q * h) (0, 0)) List.length_replicate
  refine ⟨hfold_al.1, fun w hw r0 hr0 => ?_⟩
  have hidx_lt : w * (2 * Q) + r0 < 4 * Q * h := by
    have : (w + 1) * (2 * Q) ≤ (2 * h) * (2 * Q) := Nat.mul_le_mul_right _ hw
    linarith
  dsimp only [out, dyadicNodeFlatFn]
  rw [hfold_al.2 (w * (2 * Q) + r0) hidx_lt]
  have hzero_init : toComplex B ((List.replicate (4 * Q * h) (0, 0)).getD (w * (2 * Q) + r0) (0, 0)) = 0 := by
    simp [List.getD_eq_getElem?_getD, hidx_lt, toComplex]
  rw [hzero_init, zero_add]
  -- Define the exact complex polynomial value at fixed-point DFT values `F_fx`, `G_fx`:
  let midTerm : ℕ → ℕ → ℂ := fun σ σ' =>
    ∑ u ∈ Finset.range (cpW3 cp), ∑ v ∈ Finset.range (cpW3 cp),
      if (u + v) / W1 = r0 then
        toComplex B (F_fx σ u) * toComplex B (G_fx σ' v) *
          (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
      else 0
  -- Step A: Show `∑ α ∈ alphas, (exact alpha term) = ∑ σ, ∑ σ', if σ' < σ ∧ 2*σ - σ' - 1 = w then midTerm σ σ' else 0`
  -- using `PrimeMTM.horizontal_compressed_identity`!
  have hal_nodup : alphas.Nodup := hal_pw.imp (fun h => ne_of_lt h)
  have hlist_to_finset : ∀ (f : ℕ → ℂ), (alphas.map f).sum = ∑ α ∈ alphas.toFinset, f α := by
    intro f
    have hgen : ∀ (l : List ℕ), l.Nodup → (l.map f).sum = ∑ α ∈ l.toFinset, f α := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        have hnot : a ∉ tl.toFinset := by simpa using hnd.1
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hnd.2]
    exact hgen alphas hal_nodup
  have hmid_eq :
      (alphas.map fun α =>
        ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
          if σ' < σ ∧ 2 * σ - σ' - 1 = w then
            (fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 0) +
             Polynomial.X * fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 1)).coeff r0
          else 0).sum =
      ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
        if σ' < σ ∧ 2 * σ - σ' - 1 = w then midTerm σ σ' else 0 := by
    rw [hlist_to_finset, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ' hσ' => ?_
    have hσ_lt : σ < h := Finset.mem_range.mp hσ
    by_cases hcond : σ' < σ ∧ 2 * σ - σ' - 1 = w
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hcond hc)]
      -- Extend `alphas.toFinset` to `Finset.range W1`: for `α ∉ alphas`, `F_fx σ (i * W1 + α) = (0, 0)`!
      have hsub : alphas.toFinset ⊆ Finset.range W1 := fun α hα =>
        Finset.mem_range.mpr (hal_lt α (List.mem_toFinset.mp hα))
      have hvanish : ∀ α ∈ Finset.range W1, α ∉ alphas.toFinset →
          (fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 0) +
           Polynomial.X * fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 1)).coeff r0 = 0 := by
        intro α hα hnot
        have hα_lt : α < W1 := Finset.mem_range.mp hα
        have hU0 : fxPoly B (stage2BuildU W1 Q (F_fx σ) α) = 0 := by
          ext k; rw [fxPoly_coeff, Polynomial.coeff_zero]
          split_ifs with hk
          · have hkQ : k < Q := by simpa [stage2BuildU] using hk
            have hgetU : (stage2BuildU W1 Q (F_fx σ) α).getD k (0, 0) = F_fx σ (k * W1 + α) := by
              simp [stage2BuildU, List.getD_eq_getElem?_getD, hkQ]
            rw [hgetU]
            have hmod : (k * W1 + α) % W1 = α := by
              rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hα_lt]
            have hdiv : (k * W1 + α) / W1 = k := by
              rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hα_lt, zero_add]
            have htag_eq : stage1Tag true W1 Q (k * W1 + α) = α * Q + k := by
              unfold stage1Tag; simp only [↓reduceIte, hmod, hdiv]
            have hF_eq : F_fx σ (k * W1 + α) = stage1Lookup (uTagsList.getD σ []) (uSlices.getD σ []) (α * Q + k) := by
              dsimp only [F_fx]; rw [htag_eq]
            have hnot_tag : α * Q + k ∉ uTagsList.getD σ [] := by
              intro hm
              have hmem_al := ((hu_ok σ hσ_lt).2.1 _ hm).2
              have hdivQ : (α * Q + k) / Q = α := by
                rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hkQ, zero_add]
              rw [hdivQ] at hmem_al
              exact hnot (List.mem_toFinset.mpr hmem_al)
            have hlk0 : ∀ (ts : List ℕ) (zs : List FxComplex) (key : ℕ), key ∉ ts → stage1Lookup ts zs key = (0, 0) := by
              intro ts; induction ts with
              | nil => intro _ _ _; rfl
              | cons a ta ih =>
                intro zs key hkn; cases zs with
                | nil => rfl
                | cons z tz =>
                  unfold stage1Lookup
                  have hne : a ≠ key := fun h => hkn (h ▸ List.mem_cons_self)
                  simp [hne, ih tz key (fun hm => hkn (List.mem_cons_of_mem a hm))]
            rw [hF_eq, hlk0 _ _ _ hnot_tag]; simp [toComplex]
          · rfl
        rw [hU0, zero_mul, mul_zero, zero_mul, add_zero, Polynomial.coeff_zero]
      have hite_l : (∑ α ∈ alphas.toFinset,
          if σ' < σ ∧ 2 * σ - σ' - 1 = w then
            (fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 0) +
             Polynomial.X * fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 1)).coeff r0
          else 0) =
          ∑ α ∈ alphas.toFinset,
            (fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 0) +
             Polynomial.X * fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 1)).coeff r0 :=
        Finset.sum_congr rfl fun _ _ => ite_eq_left_iff.mpr (fun hc => absurd hcond hc)
      rw [hite_l, Finset.sum_subset hsub hvanish]
      -- Match with `PrimeMTM.horizontal_compressed_identity`!
      have hcid := horizontal_compressed_identity (K := ℂ) W1 Q (by omega)
        (fun u => toComplex B (F_fx σ u))
        (fun v => toComplex B (G_fx σ' v))
        (fun u => if channelPhi B1 R2 P_f2 t u = true then (1 : ℂ) else 0) r0
      dsimp only at hcid
      have hrew : (∑ α ∈ Finset.range W1,
          (fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 0) +
           Polynomial.X * fxPoly B (stage2BuildU W1 Q (F_fx σ) α) * fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α 1)).coeff r0) =
          (∑ α ∈ Finset.range W1, ∑ η ∈ Finset.range 2,
            Polynomial.X ^ η *
              (∑ i ∈ Finset.range Q, Polynomial.C (toComplex B (F_fx σ (i * W1 + α))) * Polynomial.X ^ i) *
              (∑ j ∈ Finset.range Q,
                Polynomial.C (∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
                  toComplex B (G_fx σ' (j * W1 + β)) *
                    (if channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then (1 : ℂ) else 0)) * Polynomial.X ^ j)).coeff r0 := by
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one]
        have hUpoly : fxPoly B (stage2BuildU W1 Q (F_fx σ) α) =
            ∑ i ∈ Finset.range Q, Polynomial.C (toComplex B (F_fx σ (i * W1 + α))) * Polynomial.X ^ i := by
          unfold fxPoly; simp only [stage2BuildU, List.length_map, List.length_range]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hiQ := Finset.mem_range.mp hi
          simp [List.getD_eq_getElem?_getD, hiQ]
        have hVpoly : ∀ η, fxPoly B (stage2BuildV W1 Q B1 R2 P_f2 t (G_fx σ') α η) =
            ∑ j ∈ Finset.range Q,
              Polynomial.C (∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
                toComplex B (G_fx σ' (j * W1 + β)) *
                  (if channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then (1 : ℂ) else 0)) * Polynomial.X ^ j := by
          intro η; unfold fxPoly; simp only [stage2BuildV, List.length_map, List.length_range]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjQ := Finset.mem_range.mp hj
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjQ,
            Option.map_some, Option.getD_some]
          congr 2
          have hfoldC : ∀ (s : Finset ℕ) (f : ℕ → FxComplex),
              toComplex B (s.fold fxAdd (0, 0) f) = ∑ β ∈ s, toComplex B (f β) := by
            intro s f; classical
            induction s using Finset.induction_on with
            | empty => simp [toComplex]
            | insert a s' ha ih => rw [Finset.fold_insert ha, toComplex_fxAdd, ih, Finset.sum_insert ha]
          rw [hfoldC, Finset.sum_filter]
          refine Finset.sum_congr rfl fun β _ => ?_
          by_cases h1 : (α + β) / W1 = η <;> by_cases h2 : channelPhi B1 R2 P_f2 t ((α + β) % W1) = true <;>
            simp [h1, h2, toComplex]
        rw [hUpoly, hVpoly 0, hVpoly 1]
      rw [hrew, hcid]; rfl
    · simp [hcond]
  -- Step B: Triangle inequality: `‖out - exact‖ ≤ ‖out - mid‖ + ‖mid - exact‖`!
  have herr_A :
      ‖(alphas.map fun α =>
          toComplex B ((dyadicAlphaLevelsFn B B3 Q e (uNode.map (stage2BuildUForAlpha Q α))
            ((vNode.map (stage2BuildV01 (((W1, Q), (B1, R2)), ((P_f2, t), α)))).map Prod.fst)
            ((vNode.map (stage2BuildV01 (((W1, Q), (B1, R2)), ((P_f2, t), α)))).map Prod.snd)).getD (w * (2 * Q) + r0) (0, 0))).sum -
        (∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
          if σ' < σ ∧ 2 * σ - σ' - 1 = w then midTerm σ σ' else 0)‖ ≤
      8 * (e : ℝ) * (W1 : ℝ) / (2 : ℝ) ^ B := by
    rw [← hmid_eq, hlist_to_finset, hlist_to_finset, ← Finset.sum_sub_distrib]
    have hcard_al : alphas.toFinset.card ≤ W1 := by
      calc alphas.toFinset.card ≤ (Finset.range W1).card :=
            Finset.card_le_card (fun α hα => Finset.mem_range.mpr (hal_lt α (List.mem_toFinset.mp hα)))
        _ = W1 := Finset.card_range W1
    calc ‖∑ α ∈ alphas.toFinset, _‖
        ≤ ∑ α ∈ alphas.toFinset, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _α ∈ alphas.toFinset, (8 * (e : ℝ) / (2 : ℝ) ^ B) :=
          Finset.sum_le_sum fun α hα => (halpha_step α (List.mem_toFinset.mp hα)).2 w hw r0 hr0
      _ = (alphas.toFinset.card : ℝ) * (8 * (e : ℝ) / (2 : ℝ) ^ B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (W1 : ℝ) * (8 * (e : ℝ) / (2 : ℝ) ^ B) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_al) (by positivity)
      _ = 8 * (e : ℝ) * (W1 : ℝ) / (2 : ℝ) ^ B := by ring
  -- Step C: Bound `‖mid - exact‖`!
  -- Notice: for each fixed `w`, for each `σ < h`, there is AT MOST ONE `σ' < h` with `2*σ - σ' - 1 = w`!
  have herr_B :
      ‖(∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
          if σ' < σ ∧ 2 * σ - σ' - 1 = w then midTerm σ σ' else 0) -
       (∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
          if σ' < σ ∧ 2 * σ - σ' - 1 = w then
            ∑ u ∈ Finset.range (cpW3 cp), ∑ v ∈ Finset.range (cpW3 cp),
              if (u + v) / W1 = r0 then
                FStar σ u * GStar σ' v *
                  (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
              else 0
          else 0)‖ ≤
      (h : ℝ) * (8 * (cpW3 cp : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft) := by
    rw [← Finset.sum_sub_distrib]
    have hσ_bound : ∀ σ ∈ Finset.range h,
        ‖(∑ σ' ∈ Finset.range h, if σ' < σ ∧ 2 * σ - σ' - 1 = w then midTerm σ σ' else 0) -
         (∑ σ' ∈ Finset.range h, if σ' < σ ∧ 2 * σ - σ' - 1 = w then
            ∑ u ∈ Finset.range (cpW3 cp), ∑ v ∈ Finset.range (cpW3 cp),
              if (u + v) / W1 = r0 then
                FStar σ u * GStar σ' v *
                  (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
              else 0
          else 0)‖ ≤ 8 * (cpW3 cp : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft := by
      intro σ hσ
      have hσ_lt : σ < h := Finset.mem_range.mp hσ
      rw [← Finset.sum_sub_distrib]
      -- At most one `σ' < h` satisfies `σ' < σ ∧ 2 * σ - σ' - 1 = w` (namely `σ' = 2 * σ - 1 - w`)!
      by_cases hex : ∃ σ' < h, σ' < σ ∧ 2 * σ - σ' - 1 = w
      · rcases hex with ⟨σ'0, hσ'0_h, hσ'0_lt, hσ'0_w⟩
        rw [Finset.sum_eq_single σ'0]
        · simp only [hσ'0_lt, hσ'0_w, and_self, ↓reduceIte]
          dsimp only [midTerm]
          rw [← Finset.sum_sub_distrib]
          -- For each `u < W3`, at most `W1` values of `v < W3` satisfy `(u + v) / W1 = r0`!
          have hu_err : ∀ u ∈ Finset.range (cpW3 cp),
              ‖(∑ v ∈ Finset.range (cpW3 cp),
                  if (u + v) / W1 = r0 then
                    toComplex B (F_fx σ u) * toComplex B (G_fx σ'0 v) *
                      (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
                  else 0) -
               (∑ v ∈ Finset.range (cpW3 cp),
                  if (u + v) / W1 = r0 then
                    FStar σ u * GStar σ'0 v *
                      (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
                  else 0)‖ ≤ 8 * (W1 : ℝ) * (M_dft + 1) * E_dft := by
            intro u hu
            have hu' : u < cpW3 cp := Finset.mem_range.mp hu
            rw [← Finset.sum_sub_distrib]
            have hv_err : ∀ v ∈ Finset.range (cpW3 cp),
                ‖(if (u + v) / W1 = r0 then
                    toComplex B (F_fx σ u) * toComplex B (G_fx σ'0 v) *
                      (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
                  else 0) -
                 (if (u + v) / W1 = r0 then
                    FStar σ u * GStar σ'0 v *
                      (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
                  else 0)‖ ≤
                if (u + v) / W1 = r0 then 8 * (M_dft + 1) * E_dft else 0 := by
              intro v hv
              have hv' : v < cpW3 cp := Finset.mem_range.mp hv
              by_cases hdiv : (u + v) / W1 = r0
              · simp only [hdiv, ↓reduceIte]
                by_cases hφ : channelPhi B1 R2 P_f2 t ((u + v) % W1) = true
                · simp only [hφ, ↓reduceIte, mul_one]
                  have ha := happrox σ hσ_lt u hu'
                  have hb := happrox σ'0 hσ'0_h v hv'
                  have hsplit : toComplex B (F_fx σ u) * toComplex B (G_fx σ'0 v) - FStar σ u * GStar σ'0 v =
                      (toComplex B (F_fx σ u) - FStar σ u) * (toComplex B (G_fx σ'0 v) - GStar σ'0 v) +
                      (toComplex B (F_fx σ u) - FStar σ u) * GStar σ'0 v +
                      FStar σ u * (toComplex B (G_fx σ'0 v) - GStar σ'0 v) := by ring
                  rw [hsplit]
                  have h1 : ‖(toComplex B (F_fx σ u) - FStar σ u) * (toComplex B (G_fx σ'0 v) - GStar σ'0 v)‖ ≤ E_dft := by
                    rw [norm_mul]
                    calc _ ≤ E_dft * E_dft := mul_le_mul ha.1 hb.2.1 (norm_nonneg _) hEd
                      _ ≤ 1 * E_dft := mul_le_mul_of_nonneg_right hEd1 hEd
                      _ = E_dft := one_mul E_dft
                  have h2 : ‖(toComplex B (F_fx σ u) - FStar σ u) * GStar σ'0 v‖ ≤ E_dft * M_dft := by
                    rw [norm_mul]; exact mul_le_mul ha.1 hb.2.2.2 (norm_nonneg _) hEd
                  have h3 : ‖FStar σ u * (toComplex B (G_fx σ'0 v) - GStar σ'0 v)‖ ≤ M_dft * E_dft := by
                    rw [norm_mul]; exact mul_le_mul ha.2.2.1 hb.2.1 (norm_nonneg _) hMd
                  have htri1 := norm_add_le
                    ((toComplex B (F_fx σ u) - FStar σ u) * (toComplex B (G_fx σ'0 v) - GStar σ'0 v) +
                      (toComplex B (F_fx σ u) - FStar σ u) * GStar σ'0 v)
                    (FStar σ u * (toComplex B (G_fx σ'0 v) - GStar σ'0 v))
                  have htri2 := norm_add_le
                    ((toComplex B (F_fx σ u) - FStar σ u) * (toComplex B (G_fx σ'0 v) - GStar σ'0 v))
                    ((toComplex B (F_fx σ u) - FStar σ u) * GStar σ'0 v)
                  nlinarith only [htri1, htri2, h1, h2, h3, hMd, hEd]
                · simp [hφ]
                  exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (by linarith [hMd])) hEd
              · simp [hdiv]
            -- Count of `v ∈ range W3` with `(u + v) / W1 = r0` is `≤ W1`!
            have hv_card : ((Finset.range (cpW3 cp)).filter fun v => (u + v) / W1 = r0).card ≤ W1 := by
              have hsub : ((Finset.range (cpW3 cp)).filter fun v => (u + v) / W1 = r0) ⊆
                  Finset.Ico (r0 * W1 - u) (r0 * W1 + W1 - u) := by
                intro v hv
                have hdiv := (Finset.mem_filter.mp hv).2
                rw [Finset.mem_Ico]
                have hlo : r0 * W1 ≤ u + v := by
                  rw [← hdiv, mul_comm]; exact Nat.mul_div_le (u + v) W1
                have hhi : u + v < r0 * W1 + W1 := by
                  have hdm := Nat.div_add_mod (u + v) W1
                  have hml := Nat.mod_lt (u + v) hW1
                  rw [hdiv, mul_comm] at hdm; omega
                omega
              calc _ ≤ (Finset.Ico (r0 * W1 - u) (r0 * W1 + W1 - u)).card := Finset.card_le_card hsub
                _ = (r0 * W1 + W1 - u) - (r0 * W1 - u) := Nat.card_Ico _ _
                _ ≤ W1 := by omega
            calc ‖∑ v ∈ Finset.range (cpW3 cp), _‖
                ≤ ∑ v ∈ Finset.range (cpW3 cp), ‖_‖ := norm_sum_le _ _
              _ ≤ ∑ v ∈ Finset.range (cpW3 cp),
                    if (u + v) / W1 = r0 then 8 * (M_dft + 1) * E_dft else 0 := Finset.sum_le_sum hv_err
              _ = (((Finset.range (cpW3 cp)).filter fun v => (u + v) / W1 = r0).card : ℝ) * (8 * (M_dft + 1) * E_dft) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              _ ≤ (W1 : ℝ) * (8 * (M_dft + 1) * E_dft) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hv_card)
                    (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hEd)
              _ = 8 * (W1 : ℝ) * (M_dft + 1) * E_dft := by ring
          calc ‖∑ u ∈ Finset.range (cpW3 cp), _‖
              ≤ ∑ u ∈ Finset.range (cpW3 cp), ‖_‖ := norm_sum_le _ _
            _ ≤ ∑ _u ∈ Finset.range (cpW3 cp), (8 * (W1 : ℝ) * (M_dft + 1) * E_dft) := Finset.sum_le_sum hu_err
            _ = 8 * (cpW3 cp : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        · intro σ' _ hne
          have hnot : ¬ (σ' < σ ∧ 2 * σ - σ' - 1 = w) := by rintro ⟨h1, h2⟩; exact hne (by omega)
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_range.mpr hσ'0_h) hnot
      · have h0 : ∀ σ' ∈ Finset.range h, ¬ (σ' < σ ∧ 2 * σ - σ' - 1 = w) :=
          fun σ' hσ' hc => hex ⟨σ', Finset.mem_range.mp hσ', hc⟩
        rw [Finset.sum_eq_zero (fun σ' hσ' => by simp [h0 σ' hσ']), norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by linarith only [hMd])) hEd
    calc ‖∑ σ ∈ Finset.range h, _‖
        ≤ ∑ σ ∈ Finset.range h, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _σ ∈ Finset.range h, (8 * (cpW3 cp : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft) := Finset.sum_le_sum hσ_bound
      _ = (h : ℝ) * (8 * (cpW3 cp : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Combine Step A and Step B via triangle inequality!
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ e)
  have htri := norm_add_le
    ((alphas.map fun α =>
        toComplex B ((dyadicAlphaLevelsFn B B3 Q e (uNode.map (stage2BuildUForAlpha Q α))
          ((vNode.map (stage2BuildV01 (((W1, Q), (B1, R2)), ((P_f2, t), α)))).map Prod.fst)
          ((vNode.map (stage2BuildV01 (((W1, Q), (B1, R2)), ((P_f2, t), α)))).map Prod.snd)).getD (w * (2 * Q) + r0) (0, 0))).sum -
      ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h, if σ' < σ ∧ 2 * σ - σ' - 1 = w then midTerm σ σ' else 0)
    ((∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h, if σ' < σ ∧ 2 * σ - σ' - 1 = w then midTerm σ σ' else 0) -
      ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
        if σ' < σ ∧ 2 * σ - σ' - 1 = w then
          ∑ u ∈ Finset.range (cpW3 cp), ∑ v ∈ Finset.range (cpW3 cp),
            if (u + v) / W1 = r0 then
              FStar σ u * GStar σ' v *
                (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
            else 0
        else 0)
  have hsub_add :
      ((alphas.map fun α =>
          toComplex B ((dyadicAlphaLevelsFn B B3 Q e (uNode.map (stage2BuildUForAlpha Q α))
            ((vNode.map (stage2BuildV01 (((W1, Q), (B1, R2)), ((P_f2, t), α)))).map Prod.fst)
            ((vNode.map (stage2BuildV01 (((W1, Q), (B1, R2)), ((P_f2, t), α)))).map Prod.snd)).getD (w * (2 * Q) + r0) (0, 0))).sum -
        ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h, if σ' < σ ∧ 2 * σ - σ' - 1 = w then midTerm σ σ' else 0) +
      ((∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h, if σ' < σ ∧ 2 * σ - σ' - 1 = w then midTerm σ σ' else 0) -
        ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
          if σ' < σ ∧ 2 * σ - σ' - 1 = w then
            ∑ u ∈ Finset.range (cpW3 cp), ∑ v ∈ Finset.range (cpW3 cp),
              if (u + v) / W1 = r0 then
                FStar σ u * GStar σ' v *
                  (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
              else 0
          else 0) =
      (alphas.map fun α =>
        toComplex B ((dyadicAlphaLevelsFn B B3 Q e (uNode.map (stage2BuildUForAlpha Q α))
          ((vNode.map (stage2BuildV01 (((W1, Q), (B1, R2)), ((P_f2, t), α)))).map Prod.fst)
          ((vNode.map (stage2BuildV01 (((W1, Q), (B1, R2)), ((P_f2, t), α)))).map Prod.snd)).getD (w * (2 * Q) + r0) (0, 0))).sum -
      ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
        if σ' < σ ∧ 2 * σ - σ' - 1 = w then
          ∑ u ∈ Finset.range (cpW3 cp), ∑ v ∈ Finset.range (cpW3 cp),
            if (u + v) / W1 = r0 then
              FStar σ u * GStar σ' v *
                (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
            else 0
        else 0 := by ring
  rw [hsub_add] at htri
  have h1_mul : 8 * (e : ℝ) * (W1 : ℝ) / (2 : ℝ) ^ B ≤ (h : ℝ) * (8 * (e : ℝ) * (W1 : ℝ) / (2 : ℝ) ^ B) :=
    le_mul_of_one_le_left (by positivity) hh1
  calc _ ≤ _ + _ := htri
    _ ≤ 8 * (e : ℝ) * (W1 : ℝ) / (2 : ℝ) ^ B + (h : ℝ) * (8 * (cpW3 cp : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft) :=
        add_le_add herr_A herr_B
    _ ≤ (h : ℝ) * (8 * (e : ℝ) * (W1 : ℝ) / (2 : ℝ) ^ B) + (h : ℝ) * (8 * (cpW3 cp : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft) :=
        add_le_add h1_mul le_rfl
    _ = (2 ^ e : ℝ) * (8 * (cpW3 cp : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft + 8 * (e : ℝ) * (W1 : ℝ) / (2 : ℝ) ^ B) := by
        have hh_cast : (h : ℝ) = (2 : ℝ) ^ e := by simp [h]
        rw [hh_cast]; ring

/-- List of off-diagonal pairs `(us_σ, vs_{σ'})` with `0 ≤ σ' < σ < h` and `2 * σ - σ' - 1 = w`. -/
def dyadicPairsForW (h w : ℕ) (us vs : List (List ℕ)) : List (List ℕ × List ℕ) :=
  (List.range h).flatMap fun σ =>
    (List.range σ).filterMap fun σ' =>
      if 2 * σ - σ' - 1 = w then some (us.getD σ [], vs.getD σ' []) else none

lemma multiPairConv_dyadicPairsForW (h w : ℕ) (us vs : List (List ℕ)) (d : ℕ) :
    multiPairConv (dyadicPairsForW h w us vs) d =
      ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
        if σ' < σ ∧ 2 * σ - σ' - 1 = w then
          listConv (us.getD σ []) (vs.getD σ' []) d
        else 0 := by
  unfold multiPairConv dyadicPairsForW
  have hsum_range : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  have hsum_flatMap : ∀ {α β : Type} (l : List α) (g : α → List β) (f : β → ℕ),
      ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
    intro α β l g f; induction l with
    | nil => simp
    | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [hsum_flatMap, hsum_range]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσ_lt : σ < h := Finset.mem_range.mp hσ
  have hfilt : ∀ (k : ℕ),
      (((List.range k).filterMap fun σ' =>
          if 2 * σ - σ' - 1 = w then some (us.getD σ [], vs.getD σ' []) else none).map
        fun p => listConv p.1 p.2 d).sum =
      ∑ σ' ∈ Finset.range k,
        if 2 * σ - σ' - 1 = w then listConv (us.getD σ []) (vs.getD σ' []) d else 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
      congr 1
      by_cases hw : 2 * σ - k - 1 = w <;> simp [hw]
  rw [hfilt σ]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (le_of_lt hσ_lt))]
  · refine Finset.sum_congr rfl fun σ' hσ' => ?_
    have hlt : σ' < σ := Finset.mem_range.mp hσ'
    simp [hlt]
  · intro σ' _ hnot
    have hge : ¬ (σ' < σ) := by simpa [Finset.mem_range] using hnot
    simp [hge]

private lemma dyadicPairsForW_map_sum (h w : ℕ) (us vs : List (List ℕ)) (f : List ℕ × List ℕ → ℕ) :
    ((dyadicPairsForW h w us vs).map f).sum =
      ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
        if σ' < σ ∧ 2 * σ - σ' - 1 = w then f (us.getD σ [], vs.getD σ' []) else 0 := by
  unfold dyadicPairsForW
  have hsr : ∀ (n : ℕ) (g : ℕ → ℕ), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
    intro n g; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  have hsfm : ∀ {α β : Type} (l : List α) (g : α → List β) (hfn : β → ℕ),
      ((l.flatMap g).map hfn).sum = (l.map fun x => ((g x).map hfn).sum).sum := by
    intro α β l g hfn; induction l with
    | nil => simp
    | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [hsfm, hsr]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσ_lt := Finset.mem_range.mp hσ
  have hf1 : ∀ k, (((List.range k).filterMap fun σ' =>
      if 2 * σ - σ' - 1 = w then some (us.getD σ [], vs.getD σ' []) else none).map f).sum =
      ∑ σ' ∈ Finset.range k, if 2 * σ - σ' - 1 = w then f (us.getD σ [], vs.getD σ' []) else 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      congr 1; by_cases hw : 2 * σ - k - 1 = w <;> simp [hw]
  rw [hf1 σ]; symm
  rw [← Finset.sum_subset (Finset.range_mono (le_of_lt hσ_lt))]
  · refine Finset.sum_congr rfl fun σ' hσ' => by simp [Finset.mem_range.mp hσ']
  · intro σ' _ hnot; simp [show ¬ (σ' < σ) by simpa [Finset.mem_range] using hnot]

/-- **Precision Bundle for Dyadic Stage 1 + 2 + 3 (`DyadicConvPrec`):**
Matches `MultiConvPrec` with `K = 2^e`, entry bound `A`, column-sum bound `A_sum`, and
Kronecker modulus `2 ^ B3`. -/
structure DyadicConvPrec (cp : ConvParams) (e A A_sum : ℕ) : Prop where
  hB : 4 ≤ cpB cp
  hs : 2 ≤ cpS cp
  hW1 : 1 ≤ cpW1 cp
  hQ : 1 ≤ cpQ cp
  hB2 : 1 ≤ cpB2 cp
  hR4 : 1 ≤ cpR4 cp
  hP : 1 ≤ cpP cp
  he : 1 ≤ e
  h2PJ : 2 * cpP cp ≤ cpJ cp
  hA_le : A ≤ A_sum
  hPrecB : 2 ^ 27 * (2 ^ e + 1) * (cpW3 cp + 1) ^ 2 * (cpW1 cp + 1) * (e + 1) *
    (cpJ cp) ^ 4 * (A + 1) ^ 2 ≤ 2 ^ cpB cp
  hM_le_B3 : cpW1 cp * (2 ^ (cpB cp + 4) * (cpJ cp) ^ 2 * (A_sum + 1)) ≤ 2 ^ cpB3 cp
  hB3_S1 : (4 * cpJ cp) * (2 ^ (cpB cp + 4) * (cpJ cp) ^ 2 * (A_sum + 1)) ^ 2 < 2 ^ cpB3 cp
  hB3_S2 : (4 * cpQ cp * 2 ^ e) * (cpW1 cp * (2 ^ (cpB cp + 4) * (cpJ cp) ^ 2 * (A + 1))) ^ 2 < 2 ^ cpB3 cp
  hB3_S3 : (4 * cpJ cp) * (2 ^ (cpB cp + 4) * (2 ^ e + 1) * (cpW3 cp + 1) ^ 2 * (cpJ cp) ^ 2 * (A + 1) ^ 2) ^ 2 < 2 ^ cpB3 cp

/-- Helper: `bluesteinDFTFixed` output entries are bounded in magnitude by `2 * J * (A + 1) * 2^B`
when input entries are `≤ A` and `1000 * J^2 ≤ 2^B`. -/
private lemma bluesteinDFTFixed_natList_natAbs_le
    {B s J A : ℕ} (hB : 4 ≤ B) (hs : 2 ≤ s) (hJ : J = 2 ^ s)
    (hBJ : 1000 * J ^ 2 ≤ 2 ^ B)
    (col : List ℕ) (_hcol_len : col.length ≤ J) (hcol_A : ∀ j < col.length, col.getD j 0 ≤ A) :
    let ω := omegaOfCp ⟨(((1, 1), (1, 1)), ((1, s), (B, 1))), ((1, 1), (1, 1))⟩
    ∀ k < J,
      let z := (bluesteinDFTFixed B ω (natListToFx B J col)).getD k (0, 0)
      z.1.natAbs < 2 ^ (B + 4) * J ^ 2 * (A + 1) ∧
      z.2.natAbs < 2 ^ (B + 4) * J ^ 2 * (A + 1) := by
  intro ω k hk
  have hJ_pos : 0 < J := by rw [hJ]; positivity
  have hS_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  set S : ℝ := (2 : ℝ) ^ B
  set ε : ℝ := 49 / S
  have hω_err : ‖toComplex B ω - omega J‖ ≤ ε := by
    rw [hJ]; exact norm_toComplex_halfAngleFixed_sub_omega hB hs
  have hsmall : (10 : ℝ) * (J : ℝ) ^ 2 * (2 * ε + 2 / S) ≤ 1 := by
    have hBJ_r : (1000 : ℝ) * (J : ℝ) ^ 2 ≤ S := by dsimp only [S]; exact_mod_cast hBJ
    have hrew : (10 : ℝ) * (J : ℝ) ^ 2 * (2 * ε + 2 / S) = (1000 * (J : ℝ) ^ 2) / S := by
      dsimp only [ε]; ring
    rw [hrew, div_le_one hS_pos]; exact hBJ_r
  have hnorm_a : ∀ j < J, ‖toComplex B ((natListToFx B J col).getD j (0, 0))‖ ≤ (A : ℝ) := by
    intro j hj
    have hget : (natListToFx B J col).getD j (0, 0) = (((col.getD j 0 : ℕ) : ℤ) * (2 : ℤ) ^ B, 0) := by
      unfold natListToFx; simp [List.getD_eq_getElem?_getD, hj]
    rw [hget]; unfold toComplex
    have hre : ((((col.getD j 0 : ℕ) : ℤ) * (2 : ℤ) ^ B : ℤ) : ℝ) / (2 : ℝ) ^ B = (col.getD j 0 : ℝ) := by
      push_cast; field_simp [ne_of_gt hS_pos]
    rw [hre]; simp only [Int.cast_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    by_cases hjl : j < col.length
    · exact_mod_cast hcol_A j hjl
    · have h0 : col.getD j 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      simp only [h0, Nat.cast_zero]; exact Nat.cast_nonneg (α := ℝ) A
  have herr := bluesteinDFTFixed_error_le hJ_pos (norm_omega J) (omega_ne_zero J) (by positivity)
    hω_err hsmall (natListToFx B J col) (by simp [natListToFx]) (Nat.cast_nonneg (α := ℝ) A) hnorm_a hk
  have hdft_norm : ‖∑ j ∈ Finset.range J, toComplex B ((natListToFx B J col).getD j (0, 0)) * (omega J) ^ (j * k)‖ ≤
      (J : ℝ) * (A : ℝ) := by
    calc ‖∑ j ∈ Finset.range J, _‖ ≤ ∑ j ∈ Finset.range J, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range J, (A : ℝ) := Finset.sum_le_sum fun j hj => by
            rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]
            exact hnorm_a j (Finset.mem_range.mp hj)
      _ = (J : ℝ) * (A : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set z := (bluesteinDFTFixed B ω (natListToFx B J col)).getD k (0, 0)
  have hnorm_z : ‖toComplex B z‖ ≤ (J : ℝ) * (A : ℝ) + 10 * (J : ℝ) * ((A : ℝ) + 1) := by
    have htri := norm_sub_norm_le (toComplex B z)
      (∑ j ∈ Finset.range J, toComplex B ((natListToFx B J col).getD j (0, 0)) * (omega J) ^ (j * k))
    have h1 : 10 * (J : ℝ) * ((A : ℝ) + 1) * ((10 : ℝ) * (J : ℝ) ^ 2 * (2 * ε + 2 / S)) ≤
        10 * (J : ℝ) * ((A : ℝ) + 1) :=
      mul_le_of_le_one_right (by positivity) hsmall
    have h5 : ‖toComplex B z - ∑ j ∈ Finset.range J, toComplex B ((natListToFx B J col).getD j (0, 0)) * (omega J) ^ (j * k)‖ ≤
        10 * (J : ℝ) * ((A : ℝ) + 1) := le_trans herr h1
    linarith only [htri, h5, hdft_norm]
  have hbound : ‖toComplex B z‖ < (2 ^ 4 * (J : ℝ) ^ 2 * ((A : ℝ) + 1)) := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
    have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hJ12 : (J : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith only [hJ1]
    have h5 : (J : ℝ) * (A : ℝ) + 10 * (J : ℝ) * ((A : ℝ) + 1) ≤ 11 * (J : ℝ) * ((A : ℝ) + 1) := by linarith
    have h6 : 11 * (J : ℝ) * ((A : ℝ) + 1) ≤ 11 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) := by nlinarith only [hJ12, hA0]
    have h7 : (1 : ℝ) ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) := by nlinarith only [hJ1, hA0]
    linarith only [hnorm_z, h5, h6, h7]
  obtain ⟨ha1, ha2⟩ := fxComplex_natAbs_le_of_norm_toComplex (le_of_lt hbound)
  have hlt1 : (z.1.natAbs : ℝ) < (2 : ℝ) ^ (B + 4) * (J : ℝ) ^ 2 * ((A : ℝ) + 1) := by
    have h1 := fxComplex_natAbs_le_of_norm_toComplex (le_refl ‖toComplex B z‖)
    have h2 : ‖toComplex B z‖ * (2 : ℝ) ^ B < (2 ^ 4 * (J : ℝ) ^ 2 * ((A : ℝ) + 1)) * (2 : ℝ) ^ B :=
      mul_lt_mul_of_pos_right hbound hS_pos
    have h3 : (2 ^ 4 * (J : ℝ) ^ 2 * ((A : ℝ) + 1)) * (2 : ℝ) ^ B = (2 : ℝ) ^ (B + 4) * (J : ℝ) ^ 2 * ((A : ℝ) + 1) := by
      rw [pow_add]; ring
    linarith only [h1.1, h2, h3]
  have hlt2 : (z.2.natAbs : ℝ) < (2 : ℝ) ^ (B + 4) * (J : ℝ) ^ 2 * ((A : ℝ) + 1) := by
    have h1 := fxComplex_natAbs_le_of_norm_toComplex (le_refl ‖toComplex B z‖)
    have h2 : ‖toComplex B z‖ * (2 : ℝ) ^ B < (2 ^ 4 * (J : ℝ) ^ 2 * ((A : ℝ) + 1)) * (2 : ℝ) ^ B :=
      mul_lt_mul_of_pos_right hbound hS_pos
    have h3 : (2 ^ 4 * (J : ℝ) ^ 2 * ((A : ℝ) + 1)) * (2 : ℝ) ^ B = (2 : ℝ) ^ (B + 4) * (J : ℝ) ^ 2 * ((A : ℝ) + 1) := by
      rw [pow_add]; ring
    linarith only [h1.2, h2, h3]
  have _ := ha1; have _ := ha2
  constructor
  · exact_mod_cast (by push_cast; exact hlt1 : ((z.1.natAbs : ℕ) : ℝ) < ((2 ^ (B + 4) * J ^ 2 * (A + 1) : ℕ) : ℝ))
  · exact_mod_cast (by push_cast; exact hlt2 : ((z.2.natAbs : ℕ) : ℝ) < ((2 ^ (B + 4) * J ^ 2 * (A + 1) : ℕ) : ℝ))

set_option maxHeartbeats 400000 in
/-- Helper: Stage-3 Bluestein IDFT exact integer recovery given node-level approximation
within `E_z` and exact IDFT values `target r m : ℕ`. -/
private theorem dyadic_stage3_idft_exact
    (cp : ConvParams) (e A A_sum : ℕ) (hPrec : DyadicConvPrec cp e A A_sum)
    (Zw : List (List FxComplex)) (hZw_len : Zw.length = cpJ cp)
    (hZw_row : ∀ row ∈ Zw, row.length = 2 * cpQ cp)
    (ZStar : ℕ → ℕ → ℂ) (target : ℕ → ℕ → ℕ)
    (hZStar_norm : ∀ r < 2 * cpQ cp, ∀ k < cpJ cp,
      ‖ZStar r k‖ ≤ (2 ^ e : ℝ) * (cpW3 cp : ℝ) ^ 2 * ((cpJ cp : ℝ) * (A : ℝ)) ^ 2)
    (hNode_approx : ∀ r < 2 * cpQ cp, ∀ k < cpJ cp,
      ‖toComplex (cpB cp) ((Zw.getD k []).getD r (0, 0)) - ZStar r k‖ ≤
        (2 ^ e : ℝ) * (8 * (cpW3 cp : ℝ) * (cpW1 cp : ℝ) * ((cpJ cp : ℝ) * (A : ℝ) + 1) *
          (10 * (cpJ cp : ℝ) * ((A : ℝ) + 1) * (1000 * (cpJ cp : ℝ) ^ 2 / (2 : ℝ) ^ cpB cp)) +
          8 * (e : ℝ) * (cpW1 cp : ℝ) / (2 : ℝ) ^ cpB cp))
    (hidft_eq : ∀ r < 2 * cpQ cp, ∀ m < cpJ cp, idft (cpJ cp) (ZStar r) m = (target r m : ℂ)) :
    let I_w := stage3Fn ((cp, omegaOfCp cp), Zw)
    I_w.length = 2 * cpQ cp * cpJ cp ∧
    ∀ r < 2 * cpQ cp, ∀ m < cpJ cp, I_w.getD (r * cpJ cp + m) 0 = target r m := by
  intro I_w
  set W1 := cpW1 cp; set Q := cpQ cp; set s := cpS cp; set B := cpB cp; set B3 := cpB3 cp
  set W3 := cpW3 cp; set J := cpJ cp; set h := 2 ^ e; set ω := omegaOfCp cp
  have hB := hPrec.hB; have hs := hPrec.hs; have hW1 := hPrec.hW1; have hQ := hPrec.hQ
  have hJ_pos : 0 < J := by dsimp only [J, cpJ]; positivity
  have hJ1 : 1 ≤ J := hJ_pos
  have hBJ : 1000 * J ^ 2 ≤ 2 ^ B := by
    have hJ2 : 1 ≤ J ^ 2 := by nlinarith only [hJ1]
    have hJ24 : J ^ 2 ≤ J ^ 4 := by
      calc J ^ 2 = J ^ 2 * 1 := (mul_one _).symm
        _ ≤ J ^ 2 * J ^ 2 := Nat.mul_le_mul_left _ hJ2
        _ = J ^ 4 := by ring
    have h1 : 1000 * J ^ 2 ≤ 2 ^ 27 * J ^ 4 := by nlinarith only [hJ24]
    have h2 : 2 ^ 27 * J ^ 4 ≤ 2 ^ 27 * (h + 1) * (W3 + 1) ^ 2 * (W1 + 1) * (e + 1) * J ^ 4 * (A + 1) ^ 2 := by
      have ha : 0 < (h + 1) * (W3 + 1) ^ 2 * (W1 + 1) * (e + 1) * (A + 1) ^ 2 := by positivity
      have hb : 2 ^ 27 * (h + 1) * (W3 + 1) ^ 2 * (W1 + 1) * (e + 1) * J ^ 4 * (A + 1) ^ 2 =
          (2 ^ 27 * J ^ 4) * ((h + 1) * (W3 + 1) ^ 2 * (W1 + 1) * (e + 1) * (A + 1) ^ 2) := by ring
      rw [hb]; exact Nat.le_mul_of_pos_right _ ha
    exact le_trans h1 (le_trans h2 hPrec.hPrecB)
  set S : ℝ := (2 : ℝ) ^ B
  have hS_pos : 0 < S := by positivity
  set ε : ℝ := 49 / S
  have hε_nn : 0 ≤ ε := by positivity
  have hω_err : ‖toComplex B ω - omega J‖ ≤ ε := norm_toComplex_halfAngleFixed_sub_omega hB hs
  have hω_conj_err : ‖toComplex B (fxConj ω) - (omega J)⁻¹‖ ≤ ε := by
    rw [toComplex_fxConj, omega_inv_eq_conj, ← map_sub, Complex.norm_conj]; exact hω_err
  have hE_ch_small : (10 : ℝ) * (J : ℝ) ^ 2 * (2 * ε + 2 / S) ≤ 1 := by
    have hBJ_r : (1000 : ℝ) * (J : ℝ) ^ 2 ≤ S := by dsimp only [S]; exact_mod_cast hBJ
    have hrew : (10 : ℝ) * (J : ℝ) ^ 2 * (2 * ε + 2 / S) = (1000 * (J : ℝ) ^ 2) / S := by dsimp only [ε]; ring
    rw [hrew, div_le_one hS_pos]; exact hBJ_r
  have hh_cast : (h : ℝ) = (2 : ℝ) ^ e := by simp [h]
  have hPrec_r : (2 ^ 27 : ℝ) * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) *
      ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 ≤ S := by
    have hnat : ((2 ^ 27 * (h + 1) * (W3 + 1) ^ 2 * (W1 + 1) * (e + 1) * J ^ 4 * (A + 1) ^ 2 : ℕ) : ℝ) ≤
        ((2 ^ B : ℕ) : ℝ) := by exact_mod_cast hPrec.hPrecB
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, S] using hnat
  set M_dft : ℝ := (J : ℝ) * (A : ℝ)
  set E_dft : ℝ := 10 * (J : ℝ) * ((A : ℝ) + 1) * (1000 * (J : ℝ) ^ 2 / S)
  set E_z : ℝ := (h : ℝ) * (8 * (W3 : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft + 8 * (e : ℝ) * (W1 : ℝ) / S)
  have hEz_le : E_z ≤ 1 / 8 := by
    have hJ1_r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
    have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hW3_0 : (0 : ℝ) ≤ (W3 : ℝ) := Nat.cast_nonneg W3
    have hW1_0 : (0 : ℝ) ≤ (W1 : ℝ) := Nat.cast_nonneg W1
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have hEd_num : E_dft * S = 10000 * (J : ℝ) ^ 3 * ((A : ℝ) + 1) := by
      dsimp only [E_dft]; field_simp [ne_of_gt hS_pos]; ring
    have hMd1 : M_dft + 1 ≤ (J : ℝ) * ((A : ℝ) + 1) := by dsimp only [M_dft]; nlinarith only [hJ1_r, hA0]
    have hnum : E_z * S ≤ 100000 * (h : ℝ) * (W3 : ℝ) * (W1 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
      have hrew : E_z * S = (h : ℝ) * (8 * (W3 : ℝ) * (W1 : ℝ) * (M_dft + 1) * (E_dft * S) + 8 * (e : ℝ) * (W1 : ℝ)) := by
        dsimp only [E_z]; field_simp [ne_of_gt hS_pos]
      rw [hrew, hEd_num]
      have hprod1 : (M_dft + 1) * (10000 * (J : ℝ) ^ 3 * ((A : ℝ) + 1)) ≤ 10000 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
        calc _ ≤ ((J : ℝ) * ((A : ℝ) + 1)) * (10000 * (J : ℝ) ^ 3 * ((A : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hMd1 (by positivity)
          _ = 10000 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by ring
      have h1 : 8 * (W3 : ℝ) * (W1 : ℝ) * (M_dft + 1) * (10000 * (J : ℝ) ^ 3 * ((A : ℝ) + 1)) ≤
          80000 * (W3 : ℝ) * (W1 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
        have ha : 8 * (W3 : ℝ) * (W1 : ℝ) * (M_dft + 1) * (10000 * (J : ℝ) ^ 3 * ((A : ℝ) + 1)) ≤
            80000 * (W3 : ℝ) * (W1 : ℝ) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
          have : 8 * (W3 : ℝ) * (W1 : ℝ) * (M_dft + 1) * (10000 * (J : ℝ) ^ 3 * ((A : ℝ) + 1)) =
              (8 * (W3 : ℝ) * (W1 : ℝ)) * ((M_dft + 1) * (10000 * (J : ℝ) ^ 3 * ((A : ℝ) + 1))) := by ring
          rw [this]
          calc _ ≤ (8 * (W3 : ℝ) * (W1 : ℝ)) * (10000 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) :=
                mul_le_mul_of_nonneg_left hprod1 (by positivity)
            _ = 80000 * (W3 : ℝ) * (W1 : ℝ) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by ring
        have he1 : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (e : ℝ) from Nat.cast_nonneg _]
        calc _ ≤ (80000 * (W3 : ℝ) * (W1 : ℝ) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) * 1 := by linarith
          _ ≤ (80000 * (W3 : ℝ) * (W1 : ℝ) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) * ((e : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left he1 (by positivity)
          _ = 80000 * (W3 : ℝ) * (W1 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by ring
      have h2 : 8 * (e : ℝ) * (W1 : ℝ) ≤ 8 * (W3 : ℝ) * (W1 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
        have hW3_1 : (1 : ℝ) ≤ (W3 : ℝ) := by exact_mod_cast (Nat.mul_pos hQ hW1 : 0 < W3)
        have hJ2 : (1 : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith only [hJ1_r]
        have hJ4 : (1 : ℝ) ≤ (J : ℝ) ^ 4 := by nlinarith only [hJ2]
        have hA2 : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := by nlinarith only [hA0]
        have h1' : (1 : ℝ) ≤ (W3 : ℝ) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 :=
          mul_le_mul (mul_le_mul hW3_1 hJ4 (by norm_num) (by positivity)) hA2 (by norm_num) (by positivity) |> le_trans (by norm_num)
        have hmul1 : (e : ℝ) ≤ (W3 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
          calc (e : ℝ) ≤ ((e : ℝ) + 1) * 1 := by linarith
            _ ≤ ((e : ℝ) + 1) * ((W3 : ℝ) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) :=
                mul_le_mul_of_nonneg_left h1' (by positivity)
            _ = (W3 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by ring
        calc 8 * (e : ℝ) * (W1 : ℝ) = (8 * (W1 : ℝ)) * (e : ℝ) := by ring
          _ ≤ (8 * (W1 : ℝ)) * ((W3 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hmul1 (by positivity)
          _ = 8 * (W3 : ℝ) * (W1 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by ring
      calc (h : ℝ) * (8 * (W3 : ℝ) * (W1 : ℝ) * (M_dft + 1) * (10000 * (J : ℝ) ^ 3 * ((A : ℝ) + 1)) + 8 * (e : ℝ) * (W1 : ℝ))
          ≤ (h : ℝ) * (80000 * (W3 : ℝ) * (W1 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 +
              8 * (W3 : ℝ) * (W1 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hh0
        _ ≤ 100000 * (h : ℝ) * (W3 : ℝ) * (W1 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
            have : 0 ≤ (h : ℝ) * (W3 : ℝ) * (W1 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by positivity
            linarith
    have h8 : 8 * (E_z * S) ≤ S := by
      have hW3_le : (W3 : ℝ) ≤ ((W3 : ℝ) + 1) ^ 2 := by nlinarith only [hW3_0]
      have ha : (h : ℝ) * (W3 : ℝ) * (W1 : ℝ) ≤ ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) := by
        have h1' : (h : ℝ) * (W3 : ℝ) ≤ ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 :=
          mul_le_mul (by linarith) hW3_le hW3_0 (by positivity)
        exact mul_le_mul h1' (by linarith) hW1_0 (by positivity)
      have hb : 0 ≤ ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by positivity
      have hc : ((h : ℝ) * (W3 : ℝ) * (W1 : ℝ)) * (((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) ≤
          (((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1)) * (((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right ha hb
      have hcmp : 8 * (100000 * (h : ℝ) * (W3 : ℝ) * (W1 : ℝ) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) ≤
          (2 ^ 27 : ℝ) * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
        have hnn : 0 ≤ ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by positivity
        linarith only [hc, hnn]
      linarith only [hnum, hcmp, hPrec_r]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact (mul_le_mul_iff_of_pos_right hS_pos).mp (by linarith only [h8])
  set X_Z : ℝ := (h : ℝ) * (W3 : ℝ) ^ 2 * M_dft ^ 2 + E_z
  have hXZ_nn : 0 ≤ X_Z := by positivity
  have hXZ_le : X_Z ≤ ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
    dsimp only [X_Z, M_dft]
    have hb : ((J : ℝ) * (A : ℝ)) ^ 2 ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2) (by positivity)
    have hc : (h : ℝ) * (W3 : ℝ) ^ 2 * ((J : ℝ) * (A : ℝ)) ^ 2 ≤
        (h : ℝ) * (W3 : ℝ) ^ 2 * ((J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have hgap : (h : ℝ) * (W3 : ℝ) ^ 2 + 1 ≤ ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      have : (0 : ℝ) ≤ (W3 : ℝ) := Nat.cast_nonneg W3
      nlinarith
    have hJA1 : (1 : ℝ) ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
      have hJ1_r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      have : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
      nlinarith
    nlinarith only [hc, hgap, hJA1, hEz_le]
  have hZ_norm : ∀ r < 2 * Q, ∀ k < J, ‖toComplex B ((Zw.getD k []).getD r (0, 0))‖ ≤ X_Z := by
    intro r hr k hk
    have h1 := norm_sub_norm_le (toComplex B ((Zw.getD k []).getD r (0, 0))) (ZStar r k)
    have h2 : ‖toComplex B ((Zw.getD k []).getD r (0, 0)) - ZStar r k‖ ≤ E_z := by
      simpa only [E_z, E_dft, M_dft, S, hh_cast] using hNode_approx r hr k hk
    have h3 : ‖ZStar r k‖ ≤ (h : ℝ) * (W3 : ℝ) ^ 2 * M_dft ^ 2 := by
      simpa only [M_dft, hh_cast] using hZStar_norm r hr k hk
    dsimp only [X_Z]; linarith only [h1, h2, h3]
  have hIDFT_exact : ∀ r < 2 * Q,
      let col := (List.range J).map fun k => (Zw.getD k []).getD r (0, 0)
      bluesteinIDFTFn (B, (B3, (s, (ω, col)))) = bluesteinIDFTFixed B s ω col := by
    intro r hr col
    set M_s3 : ℕ := 2 ^ (B + 4) * (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2
    have hch := chirpState_natAbs_and_enc hB hs (by simpa [J, cpJ] using hBJ) true
    have hch_lt : ∀ r0 < 2 * J,
        (chirpFixed B (fxConj ω) r0).1.natAbs < 2 ^ (B + 2) ∧
        (chirpFixed B (fxConj ω) r0).2.natAbs < 2 ^ (B + 2) := by
      intro r0 hr0
      have hc := hch r0 (by simpa [J, cpJ] using hr0)
      exact ⟨by simpa [chirpFixed, ω, omegaOfCp] using hc.2.2.1,
             by simpa [chirpFixed, ω, omegaOfCp] using hc.2.2.2.1⟩
    have hpow2_le : 2 ^ (B + 2) ≤ M_s3 := by
      dsimp only [M_s3]
      have h1 : 2 ^ (B + 2) ≤ 2 ^ (B + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 0 < (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 := by positivity
      have h3 : 2 ^ (B + 4) * (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 =
          2 ^ (B + 4) * ((h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2) := by ring
      rw [h3]; exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
    have hM_le_B3 : M_s3 ≤ 2 ^ B3 := by
      have h1 : M_s3 ≤ (4 * J) * M_s3 ^ 2 := by
        have ha : 1 ≤ 4 * J := by omega
        have hb : M_s3 ≤ M_s3 ^ 2 := Nat.le_self_pow (by decide) _
        nlinarith only [ha, hb]
      exact le_of_lt (lt_of_le_of_lt h1 hPrec.hB3_S3)
    have hcol_le : ∀ k < J,
        let z := col.getD k (0, 0)
        z.1.natAbs ≤ 2 ^ B * (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 ∧
        z.2.natAbs ≤ 2 ^ B * (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 := by
      intro k hk
      have hget : col.getD k (0, 0) = (Zw.getD k []).getD r (0, 0) := by
        dsimp only [col]; simp [List.getD_eq_getElem?_getD, hk]
      rw [hget]
      obtain ⟨h1, h2⟩ := fxComplex_natAbs_le_of_norm_toComplex (le_trans (hZ_norm r hr k hk) hXZ_le)
      have hrew : ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * (2 : ℝ) ^ B =
          ((2 ^ B * (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hrew] at h1 h2
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hu_M : ∀ k < col.length,
        let z := fxMul B (col.getD k (0, 0)) (fxConj (chirpFixed B (fxConj ω) k))
        z.1.natAbs < M_s3 ∧ z.2.natAbs < M_s3 := by
      intro k hk
      have hkJ : k < J := by simpa [col] using hk
      have ha := hcol_le k hkJ
      have hc := hch_lt k (by omega)
      have hfm := fxMul_natAbs_le B _ (fxConj (chirpFixed B (fxConj ω) k)) ha.1 ha.2
        (by simpa [fxConj] using le_of_lt hc.1) (by simpa [fxConj] using le_of_lt hc.2)
      have hdiv : 2 * (2 ^ B * (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2) * 2 ^ (B + 2) / 2 ^ B < M_s3 := by
        have hrew : 2 * (2 ^ B * (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2) * 2 ^ (B + 2) =
            (2 ^ (B + 3) * (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2) * 2 ^ B := by
          rw [show B + 3 = (B + 2) + 1 by omega, pow_succ]; ring
        rw [hrew, Nat.mul_div_cancel _ (by positivity)]
        dsimp only [M_s3]
        have h1 : 2 ^ (B + 3) < 2 ^ (B + 4) := Nat.pow_lt_pow_right (by decide) (by omega)
        have h2 : 0 < (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 := by positivity
        have h3 : 2 ^ (B + 3) * (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 =
            2 ^ (B + 3) * ((h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2) := by ring
        have h4 : 2 ^ (B + 4) * (h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2 =
            2 ^ (B + 4) * ((h + 1) * (W3 + 1) ^ 2 * J ^ 2 * (A + 1) ^ 2) := by ring
        rw [h3, h4]; exact Nat.mul_lt_mul_of_pos_right h1 h2
      exact ⟨lt_of_le_of_lt hfm.1 hdiv, lt_of_le_of_lt hfm.2 hdiv⟩
    have hv_M : ∀ r0 < 2 * col.length,
        (chirpFixed B (fxConj ω) r0).1.natAbs < M_s3 ∧ (chirpFixed B (fxConj ω) r0).2.natAbs < M_s3 := by
      intro r0 hr0
      have hc := hch_lt r0 (by simpa [col] using hr0)
      exact ⟨lt_of_lt_of_le hc.1 hpow2_le, lt_of_lt_of_le hc.2 hpow2_le⟩
    have hB3_j : col.length * M_s3 ^ 2 < 2 ^ B3 := by
      have hlen : col.length = J := by simp [col]
      rw [hlen]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : J ≤ 4 * J)) hPrec.hB3_S3
    exact bluesteinIDFTFn_exact_gen B B3 s M_s3 ω col hu_M hv_M hM_le_B3 hB3_j
  have hS3 := stage3Fn_spec cp ω Zw hQ hZw_len hZw_row hIDFT_exact
  refine ⟨hS3.1, fun r hr m hm => ?_⟩
  rw [hS3.2 r hr m hm]
  set col := (List.range J).map fun k => (Zw.getD k []).getD r (0, 0)
  set dftConj := bluesteinDFTFixed B (fxConj ω) col
  have hconj_err := bluesteinDFTFixed_error_le hJ_pos (by rw [norm_inv, norm_omega, inv_one])
    (inv_ne_zero (omega_ne_zero J)) hε_nn hω_conj_err hE_ch_small col
    (by simp [col]) hXZ_nn
    (fun k hk => by
      have hget : col.getD k (0, 0) = (Zw.getD k []).getD r (0, 0) := by simp [col, List.getD_eq_getElem?_getD, hk]
      rw [hget]; exact hZ_norm r hr k hk) hm
  have hget_idft : (bluesteinIDFTFixed B s ω col).getD m (0, 0) =
      (intDivPow2 s (dftConj.getD m (0, 0)).1, intDivPow2 s (dftConj.getD m (0, 0)).2) := by
    unfold bluesteinIDFTFixed
    have hcol_len : col.length = J := by dsimp only [col]; rw [List.length_map, List.length_range]
    have hlen_c : dftConj.length = J := by
      dsimp only [dftConj]; unfold bluesteinDFTFixed
      rw [List.length_map, List.length_range, hcol_len]
    have hm_c : m < dftConj.length := by rw [hlen_c]; exact hm
    change (dftConj.map fun z => (intDivPow2 s z.1, intDivPow2 s z.2)).getD m (0, 0) = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hm_c, Option.map_some, Option.getD_some, Option.getD_some]
  have hshift_s_err : ‖toComplex B ((bluesteinIDFTFixed B s ω col).getD m (0, 0)) -
      ((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0))‖ ≤ 2 / S := by
    rw [hget_idft]; set z0 := dftConj.getD m (0, 0)
    have h1 := abs_intDivPow2_sub_le s z0.1
    have h2 := abs_intDivPow2_sub_le s z0.2
    have hrew : toComplex B (intDivPow2 s z0.1, intDivPow2 s z0.2) - ((J : ℂ)⁻¹) * toComplex B z0 =
        Complex.ofReal (((intDivPow2 s z0.1 : ℝ) - (z0.1 : ℝ) / (J : ℝ)) / S) +
        Complex.ofReal (((intDivPow2 s z0.2 : ℝ) - (z0.2 : ℝ) / (J : ℝ)) / S) * Complex.I := by
      unfold toComplex
      have hS_ne : (2 : ℂ) ^ B ≠ 0 := pow_ne_zero B (by norm_num)
      have hJ_ne : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      push_cast [J, S, cpJ]; field_simp [hS_ne, hJ_ne]; ring
    rw [hrew]
    calc ‖_ + _‖ ≤ ‖Complex.ofReal (((intDivPow2 s z0.1 : ℝ) - (z0.1 : ℝ) / (J : ℝ)) / S)‖ +
          ‖Complex.ofReal (((intDivPow2 s z0.2 : ℝ) - (z0.2 : ℝ) / (J : ℝ)) / S) * Complex.I‖ := norm_add_le _ _
      _ = |(intDivPow2 s z0.1 : ℝ) - (z0.1 : ℝ) / (J : ℝ)| / S +
          |(intDivPow2 s z0.2 : ℝ) - (z0.2 : ℝ) / (J : ℝ)| / S := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        simp only [Real.norm_eq_abs, abs_div, abs_of_pos hS_pos]
      _ ≤ 1 / S + 1 / S := add_le_add
          (div_le_div_of_nonneg_right (by simpa [J, cpJ] using h1) hS_pos.le)
          (div_le_div_of_nonneg_right (by simpa [J, cpJ] using h2) hS_pos.le)
      _ = 2 / S := by ring
  have hidft_diff : ‖((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J,
        toComplex B (col.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)) - idft J (ZStar r) m‖ ≤ E_z := by
    unfold idft
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
    have hsum_le : ‖∑ k ∈ Finset.range J,
        (toComplex B (col.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m) -
         ZStar r k * ((omega J)⁻¹) ^ (m * k))‖ ≤ (J : ℝ) * E_z := by
      calc ‖∑ k ∈ Finset.range J, _‖ ≤ ∑ k ∈ Finset.range J, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range J, E_z := Finset.sum_le_sum fun k hk => by
            have hkJ := Finset.mem_range.mp hk
            rw [mul_comm k m, ← sub_mul, norm_mul, norm_pow, norm_inv, norm_omega, inv_one, one_pow, mul_one]
            have hget : col.getD k (0, 0) = (Zw.getD k []).getD r (0, 0) := by simp [col, List.getD_eq_getElem?_getD, hkJ]
            rw [hget]
            simpa only [E_z, E_dft, M_dft, S, hh_cast] using hNode_approx r hr k hkJ
        _ = (J : ℝ) * E_z := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hJpos_r : (0 : ℝ) < (J : ℝ) := by positivity
    calc (J : ℝ)⁻¹ * ‖_‖ ≤ (J : ℝ)⁻¹ * ((J : ℝ) * E_z) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hJpos_r.le)
      _ = E_z := by field_simp [ne_of_gt hJpos_r]
  have hinv_conj : ‖((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0)) -
      ((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J, toComplex B (col.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m))‖ ≤
      10 * (X_Z + 1) * (1000 * (J : ℝ) ^ 2 / S) := by
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    have hJpos_r : (0 : ℝ) < (J : ℝ) := by positivity
    have hE_rew : (10 : ℝ) * (J : ℝ) ^ 2 * (2 * ε + 2 / S) = 1000 * (J : ℝ) ^ 2 / S := by dsimp only [ε]; ring
    have hconj' : ‖toComplex B (dftConj.getD m (0, 0)) -
        ∑ k ∈ Finset.range J, toComplex B (col.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)‖ ≤
        10 * (J : ℝ) * (X_Z + 1) * (1000 * (J : ℝ) ^ 2 / S) := by
      have h0 := hconj_err; dsimp only at h0; rw [hE_rew] at h0; exact h0
    calc (J : ℝ)⁻¹ * ‖_‖ ≤ (J : ℝ)⁻¹ * (10 * (J : ℝ) * (X_Z + 1) * (1000 * (J : ℝ) ^ 2 / S)) :=
          mul_le_mul_of_nonneg_left hconj' (inv_nonneg.mpr hJpos_r.le)
      _ = 10 * (X_Z + 1) * (1000 * (J : ℝ) ^ 2 / S) := by field_simp [ne_of_gt hJpos_r]
  have hterm_small : 10 * (X_Z + 1) * (1000 * (J : ℝ) ^ 2 / S) + 2 / S ≤ 1 / 4 := by
    have hpos1 : (1 : ℝ) ≤ ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
      have hJ1_r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      have ha : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith only [show (0 : ℝ) ≤ (h : ℝ) from Nat.cast_nonneg _]
      have hb : (1 : ℝ) ≤ ((W3 : ℝ) + 1) ^ 2 := by nlinarith only [show (0 : ℝ) ≤ (W3 : ℝ) from Nat.cast_nonneg _]
      have hc : (1 : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith only [hJ1_r]
      have hd : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := by nlinarith only [show (0 : ℝ) ≤ (A : ℝ) from Nat.cast_nonneg _]
      exact mul_le_mul (mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity) (by positivity)) hd (by positivity) (by positivity) |> le_trans (by norm_num)
    have hnum : 4 * (10 * (X_Z + 1) * (1000 * (J : ℝ) ^ 2) + 2) ≤ S := by
      have hJ2_le : (1 : ℝ) ≤ (J : ℝ) ^ 2 := by
        have hJ1_r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        nlinarith only [hJ1_r]
      have h1' : 10 * (X_Z + 1) * (1000 * (J : ℝ) ^ 2) + 2 ≤
          20002 * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
        have hx1 : X_Z + 1 ≤ 2 * (((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2) := by
          linarith only [hXZ_le, hpos1]
        have ha : 10 * (X_Z + 1) * (1000 * (J : ℝ) ^ 2) ≤
            20000 * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
          calc _ ≤ 10 * (2 * (((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2)) * (1000 * (J : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 (by norm_num)) (by positivity)
            _ = 20000 * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by ring
        have hb : (1 : ℝ) ≤ ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
          calc (1 : ℝ) ≤ (((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2) * (J : ℝ) ^ 2 :=
                mul_le_mul hpos1 hJ2_le (by norm_num) (by positivity) |> le_trans (by norm_num)
            _ = ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by ring
        linarith only [ha, hb]
      have hW1e : (1 : ℝ) ≤ ((W1 : ℝ) + 1) * ((e : ℝ) + 1) := by
        nlinarith only [show (0 : ℝ) ≤ (W1 : ℝ) from Nat.cast_nonneg W1, show (0 : ℝ) ≤ (e : ℝ) from Nat.cast_nonneg e]
      have hS1 : (2 ^ 27 : ℝ) * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 ≤ S := by
        have hm : (2 ^ 27 : ℝ) * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 ≤
            (2 ^ 27 : ℝ) * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
          calc _ = ((2 ^ 27 : ℝ) * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) * 1 := by ring
            _ ≤ ((2 ^ 27 : ℝ) * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) * (((W1 : ℝ) + 1) * ((e : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hW1e (by positivity)
            _ = _ := by ring
        exact le_trans hm hPrec_r
      have hnn_term : (0 : ℝ) ≤ ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by positivity
      linarith only [h1', hS1, hnn_term]
    have hrew : 10 * (X_Z + 1) * (1000 * (J : ℝ) ^ 2 / S) + 2 / S =
        (10 * (X_Z + 1) * (1000 * (J : ℝ) ^ 2) + 2) / S := by ring
    rw [hrew, div_le_iff₀ hS_pos]; linarith only [hnum]
  have htotal_err : ‖toComplex B ((bluesteinIDFTFixed B s ω col).getD m (0, 0)) - (target r m : ℂ)‖ < 1 / 2 := by
    rw [← hidft_eq r hr m hm]
    have hsplit : toComplex B ((bluesteinIDFTFixed B s ω col).getD m (0, 0)) - idft J (ZStar r) m =
        (toComplex B ((bluesteinIDFTFixed B s ω col).getD m (0, 0)) - ((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0))) +
        (((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0)) -
          ((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J, toComplex B (col.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m))) +
        (((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J, toComplex B (col.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)) -
          idft J (ZStar r) m) := by ring
    rw [hsplit]
    have ht1 := norm_add_le
      ((toComplex B ((bluesteinIDFTFixed B s ω col).getD m (0, 0)) - ((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0))) +
        (((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0)) -
          ((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J, toComplex B (col.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m))))
      (((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J, toComplex B (col.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)) -
        idft J (ZStar r) m)
    have ht2 := norm_add_le
      (toComplex B ((bluesteinIDFTFixed B s ω col).getD m (0, 0)) - ((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0)))
      (((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0)) -
        ((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J, toComplex B (col.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)))
    linarith only [ht1, ht2, hshift_s_err, hinv_conj, hidft_diff, hterm_small, hEz_le]
  exact fxRoundNat_exact (by omega) htotal_err

set_option maxHeartbeats 600000 in
/-- **Exact Bluestein IDFT Integer Recovery for Dyadic Stage 2 + 3 (`dyadic_stage123_exact`):**
Given `h = 2^e` block polynomial lists `(us, vs)` supported in `[0, P * B2 * W3)` whose packed
entries are `≤ A` and total column-weight sums are `≤ A_sum`, executing Stage 1 (`stage1HalfFastFn`)
on each `σ < h`, transposing to node-major order, running `dyadicStage2Fn`, and running `stage3Fn`
on each output block `w < 2 * h` recovers the EXACT packed weighted integers `I_{w, t}` (`t ≤ B1`)
and unweighted companion integers `E_w` for `pairs_w := dyadicPairsForW h w us vs`! -/
theorem dyadic_stage123_exact
    (cp : ConvParams) (e A A_sum : ℕ) (us vs : List (List ℕ))
    (husL : us.length = 2 ^ e) (hvsL : vs.length = 2 ^ e)
    (hus_lt : ∀ σ < 2 ^ e, ∀ a ∈ us.getD σ [], a < cpP cp * cpB2 cp * cpW3 cp)
    (hvs_lt : ∀ σ' < 2 ^ e, ∀ b ∈ vs.getD σ' [], b < cpP cp * cpB2 cp * cpW3 cp)
    (hus_A : ∀ σ < 2 ^ e, ∀ u < cpW3 cp, ∀ k < cpP cp,
      packWeightedCoeff (cpB2 cp) (cpW3 cp) (cpR4 cp) (us.getD σ []) u k ≤ A ∧
      packUnweightedCoeff (cpB2 cp) (cpW3 cp) (us.getD σ []) u k ≤ A)
    (hvs_A : ∀ σ' < 2 ^ e, ∀ v < cpW3 cp, ∀ k < cpP cp,
      packWeightedCoeff (cpB2 cp) (cpW3 cp) (cpR4 cp) (vs.getD σ' []) v k ≤ A ∧
      packUnweightedCoeff (cpB2 cp) (cpW3 cp) (vs.getD σ' []) v k ≤ A)
    (hus_sum : ∀ σ < 2 ^ e,
      ((us.getD σ []).map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum ≤ A_sum ∧
      (us.getD σ []).length ≤ A_sum)
    (hvs_sum : ∀ σ' < 2 ^ e,
      ((vs.getD σ' []).map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum ≤ A_sum ∧
      (vs.getD σ' []).length ≤ A_sum)
    (hPrec : DyadicConvPrec cp e A A_sum)
    (alphas : List ℕ) (hal_pw : alphas.Pairwise (· < ·)) (hal_lt : ∀ α ∈ alphas, α < cpW1 cp)
    (hal_cov : ∀ (isW : Bool) (σ : ℕ), σ < 2 ^ e →
      ∀ tag ∈ (stage1HalfFastFn ((cp, (true, isW)), (omegaOfCp cp, us.getD σ []))).1,
        tag / cpQ cp ∈ alphas) :
    let h := 2 ^ e
    let J := cpJ cp
    let ω := omegaOfCp cp
    let buildNode : Bool → List (List NodePairs) × List (List NodePairs) := fun isW =>
      let uS1 := us.map fun xs => stage1HalfFastFn ((cp, (true, isW)), (ω, xs))
      let vS1 := vs.map fun ys => stage1HalfFastFn ((cp, (false, isW)), (ω, ys))
      let uZ := uS1.map fun s => s.2.map (s.1.zip ·)
      let vZ := vS1.map fun s => s.2.map (s.1.zip ·)
      (chunkExactFast J h (matTransposeD [] h J uZ.flatten),
       chunkExactFast J h (matTransposeD [] h J vZ.flatten))
    (∀ t ≤ cpB1 cp,
      let uv := buildNode true
      let Zall := dyadicStage2Fn cp e t alphas uv.1 uv.2
      Zall.length = 2 * h ∧
      ∀ w < 2 * h,
        let I_w := stage3Fn ((cp, ω), Zall.getD w [])
        I_w.length = 2 * cpQ cp * J ∧
        ∀ r < 2 * cpQ cp, ∀ k < J,
          I_w.getD (r * J + k) 0 =
            ∑ j ∈ Finset.range (2 * cpB2 cp),
              multiPairBlockCoeff (cpW1 cp) (cpQ cp) (cpB1 cp) (cpB2 cp) (cpR2 cp) (cpPf2 cp) (cpP cp)
                (dyadicPairsForW h w us vs) r t k j * (2 ^ cpR4 cp) ^ j) ∧
    (let uv := buildNode false
     let Zall := dyadicStage2Fn cp e (cpB1 cp) alphas uv.1 uv.2
     Zall.length = 2 * h ∧
     ∀ w < 2 * h,
       let E_w := stage3Fn ((cp, ω), Zall.getD w [])
       E_w.length = 2 * cpQ cp * J ∧
       ∀ r < 2 * cpQ cp, ∀ k < J,
         E_w.getD (r * J + k) 0 =
           ∑ j ∈ Finset.range (2 * cpB2 cp),
             multiPairBlockCoeff (cpW1 cp) (cpQ cp) (cpB1 cp) (cpB2 cp) (cpR2 cp) (cpPf2 cp) (cpP cp)
               (dyadicPairsForW h w us vs) r (cpB1 cp) k j) := by
  intro h J ω buildNode
  set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set R2 := cpR2 cp; set P_f2 := cpPf2 cp; set R4 := cpR4 cp; set P := cpP cp
  set s := cpS cp; set B := cpB cp; set B3 := cpB3 cp; set W3 := cpW3 cp
  have hJ_pos : 0 < J := by dsimp only [J, cpJ]; positivity
  have hJ1 : 1 ≤ J := hJ_pos
  have hJ_ge4 : (4 : ℝ) ≤ (J : ℝ) := by
    have : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hPrec.hs
    exact_mod_cast this
  have hB := hPrec.hB; have hs := hPrec.hs; have hW1 := hPrec.hW1; have hQ := hPrec.hQ
  have he := hPrec.he; have hP := hPrec.hP; have h2PJ := hPrec.h2PJ
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hBJ : 1000 * J ^ 2 ≤ 2 ^ B := by
    have h1 : 1000 * J ^ 2 ≤ 2 ^ 27 * J ^ 4 := by
      have hJ2 : 1 ≤ J ^ 2 := by nlinarith only [hJ1]
      have hJ24 : J ^ 2 ≤ J ^ 4 := by
        calc J ^ 2 = J ^ 2 * 1 := (mul_one _).symm
          _ ≤ J ^ 2 * J ^ 2 := Nat.mul_le_mul_left _ hJ2
          _ = J ^ 4 := by ring
      nlinarith only [hJ24]
    have h2 : 2 ^ 27 * J ^ 4 ≤ 2 ^ 27 * (h + 1) * (W3 + 1) ^ 2 * (W1 + 1) * (e + 1) * J ^ 4 * (A + 1) ^ 2 := by
      have ha : 0 < (h + 1) * (W3 + 1) ^ 2 * (W1 + 1) * (e + 1) * (A + 1) ^ 2 := by positivity
      have hb : 2 ^ 27 * (h + 1) * (W3 + 1) ^ 2 * (W1 + 1) * (e + 1) * J ^ 4 * (A + 1) ^ 2 =
          (2 ^ 27 * J ^ 4) * ((h + 1) * (W3 + 1) ^ 2 * (W1 + 1) * (e + 1) * (A + 1) ^ 2) := by ring
      rw [hb]; exact Nat.le_mul_of_pos_right _ ha
    exact le_trans h1 (le_trans h2 hPrec.hPrecB)
  set S : ℝ := (2 : ℝ) ^ B
  have hS_pos : 0 < S := by positivity
  set ε : ℝ := 49 / S
  have hε_nn : 0 ≤ ε := by positivity
  have hω_err : ‖toComplex B ω - omega J‖ ≤ ε :=
    norm_toComplex_halfAngleFixed_sub_omega hB hs
  have hω_conj_err : ‖toComplex B (fxConj ω) - (omega J)⁻¹‖ ≤ ε := by
    rw [toComplex_fxConj, omega_inv_eq_conj, ← map_sub, Complex.norm_conj]
    exact hω_err
  have hE_ch_small : (10 : ℝ) * (J : ℝ) ^ 2 * (2 * ε + 2 / S) ≤ 1 := by
    have hBJ_r : (1000 : ℝ) * (J : ℝ) ^ 2 ≤ S := by dsimp only [S]; exact_mod_cast hBJ
    have hrew : (10 : ℝ) * (J : ℝ) ^ 2 * (2 * ε + 2 / S) = (1000 * (J : ℝ) ^ 2) / S := by
      dsimp only [ε]; ring
    rw [hrew, div_le_one hS_pos]; exact hBJ_r
  -- Helper: `chunkExactFast` length & `.getD` specification:
  have hchunk_spec : ∀ {α : Type} (d0 : α) (n k : ℕ) (xs : List α), xs.length = n * k →
      let ch := chunkExactFast n k xs
      ch.length = n ∧ ∀ i < n, (ch.getD i []).length = k ∧
        ∀ j < k, (ch.getD i []).getD j d0 = xs.getD (i * k + j) d0 := by
    intro α d0 n k xs hlen
    rw [chunkExactFast_eq_chunkExact _ hlen]
    unfold chunkExact
    refine ⟨by simp, fun i hi => ?_⟩
    have hget_i : ((List.range n).map fun i => (xs.drop (i * k)).take k).getD i [] = (xs.drop (i * k)).take k := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hget_i]
    have h1 : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right k hi
    have h2 : (i + 1) * k = i * k + k := by ring
    refine ⟨by rw [List.length_take, List.length_drop, hlen]; omega, fun j hj => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  -- Helper: `bluesteinDFTFn` equals `bluesteinDFTFixed` on any length-`P` column with entries `≤ A_sum`!
  have hDFT_eq : ∀ (col : List ℕ), col.length = P → (∀ j < P, col.getD j 0 ≤ A_sum) →
      bluesteinDFTFn (B, (B3, (ω, natListToFx B J col))) = bluesteinDFTFixed B ω (natListToFx B J col) := by
    intro col hcol hA
    set M_s1 : ℕ := 2 ^ (B + 4) * J ^ 2 * (A_sum + 1)
    have hch := chirpState_natAbs_and_enc hB hs (by simpa [J, cpJ] using hBJ) false
    have hch_lt : ∀ r < 2 * J, (chirpFixed B ω r).1.natAbs < 2 ^ (B + 2) ∧ (chirpFixed B ω r).2.natAbs < 2 ^ (B + 2) := by
      intro r hr
      have hc := hch r (by simpa [J, cpJ] using hr)
      exact ⟨by simpa [chirpFixed, ω, omegaOfCp] using hc.2.2.1,
             by simpa [chirpFixed, ω, omegaOfCp] using hc.2.2.2.1⟩
    have hpow2_le : 2 ^ (B + 2) ≤ M_s1 := by
      dsimp only [M_s1]
      have h1 : 2 ^ (B + 2) ≤ 2 ^ (B + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 0 < J ^ 2 * (A_sum + 1) := by positivity
      have h3 : 2 ^ (B + 4) * J ^ 2 * (A_sum + 1) = 2 ^ (B + 4) * (J ^ 2 * (A_sum + 1)) := by ring
      rw [h3]; exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
    have hu_M : ∀ j < (natListToFx B J col).length,
        let z := fxMul B ((natListToFx B J col).getD j (0, 0)) (fxConj (chirpFixed B ω j))
        z.1.natAbs < M_s1 ∧ z.2.natAbs < M_s1 := by
      intro j hj
      have hjJ : j < J := by simpa [natListToFx] using hj
      have hget : (natListToFx B J col).getD j (0, 0) = (((col.getD j 0 : ℕ) : ℤ) * (2 : ℤ) ^ B, 0) := by
        unfold natListToFx; simp [List.getD_eq_getElem?_getD, hjJ]
      have hle_j : col.getD j 0 ≤ A_sum := by
        by_cases hjP : j < P
        · exact hA j hjP
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
      have ha1 : ((natListToFx B J col).getD j (0, 0)).1.natAbs ≤ A_sum * 2 ^ B := by
        rw [hget]
        simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
        have h2 : (2 : ℤ).natAbs = 2 := rfl
        rw [h2]
        exact Nat.mul_le_mul_right _ hle_j
      have ha2 : ((natListToFx B J col).getD j (0, 0)).2.natAbs ≤ A_sum * 2 ^ B := by rw [hget]; simp
      have hc := hch_lt j (by omega)
      have hfm := fxMul_natAbs_le B _ (fxConj (chirpFixed B ω j)) ha1 ha2
        (by simpa [fxConj] using le_of_lt hc.1) (by simpa [fxConj] using le_of_lt hc.2)
      have hdiv : 2 * (A_sum * 2 ^ B) * 2 ^ (B + 2) / 2 ^ B < M_s1 := by
        have hrew : 2 * (A_sum * 2 ^ B) * 2 ^ (B + 2) = (A_sum * 2 ^ (B + 3)) * 2 ^ B := by
          rw [show B + 3 = (B + 2) + 1 by omega, pow_succ]; ring
        rw [hrew, Nat.mul_div_cancel _ (by positivity)]
        have h1 : 2 ^ (B + 3) < 2 ^ (B + 4) := Nat.pow_lt_pow_right (by decide) (by omega)
        have hJ1' : 1 ≤ J ^ 2 := by
          have : 0 < J ^ 2 := by positivity
          omega
        dsimp only [M_s1]
        have h2 : A_sum * 2 ^ (B + 3) < (A_sum + 1) * 2 ^ (B + 4) := by
          calc A_sum * 2 ^ (B + 3) ≤ A_sum * 2 ^ (B + 4) := Nat.mul_le_mul_left _ (le_of_lt h1)
            _ < A_sum * 2 ^ (B + 4) + 2 ^ (B + 4) := Nat.lt_add_of_pos_right (by positivity)
            _ = (A_sum + 1) * 2 ^ (B + 4) := by ring
        have h3 : (A_sum + 1) * 2 ^ (B + 4) ≤ 2 ^ (B + 4) * J ^ 2 * (A_sum + 1) := by
          have : 2 ^ (B + 4) * J ^ 2 * (A_sum + 1) = ((A_sum + 1) * 2 ^ (B + 4)) * J ^ 2 := by ring
          rw [this]; exact Nat.le_mul_of_pos_right _ hJ1'
        omega
      exact ⟨lt_of_le_of_lt hfm.1 hdiv, lt_of_le_of_lt hfm.2 hdiv⟩
    have hv_M : ∀ r < 2 * (natListToFx B J col).length,
        (chirpFixed B ω r).1.natAbs < M_s1 ∧ (chirpFixed B ω r).2.natAbs < M_s1 := by
      intro r hr
      have hc := hch_lt r (by simpa [natListToFx] using hr)
      exact ⟨lt_of_lt_of_le hc.1 hpow2_le, lt_of_lt_of_le hc.2 hpow2_le⟩
    have hB3_j : (natListToFx B J col).length * M_s1 ^ 2 < 2 ^ B3 := by
      have hlen : (natListToFx B J col).length = J := by simp [natListToFx]
      rw [hlen]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : J ≤ 4 * J)) hPrec.hB3_S1
    exact bluesteinDFTFn_exact_gen B B3 M_s1 ω (natListToFx B J col) hu_M hv_M
      (le_trans (Nat.le_mul_of_pos_left M_s1 hW1) hPrec.hM_le_B3) hB3_j
  -- Unified proof for `(isW : Bool)` and channel `t ≤ B1`!
  have hmain : ∀ (isW : Bool) (t : ℕ), t ≤ B1 →
      let uv := buildNode isW
      let Zall := dyadicStage2Fn cp e t alphas uv.1 uv.2
      Zall.length = 2 * h ∧
      ∀ w < 2 * h,
        let I_w := stage3Fn ((cp, ω), Zall.getD w [])
        I_w.length = 2 * Q * J ∧
        ∀ r < 2 * Q, ∀ m < J,
          I_w.getD (r * J + m) 0 =
            ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
              if σ' < σ ∧ 2 * σ - σ' - 1 = w then
                ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
                  if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                    polyMulNatCoeff
                      (if isW then packWeightedCol B2 W3 R4 P (us.getD σ []) u else packUnweightedCol B2 W3 P (us.getD σ []) u)
                      (if isW then packWeightedCol B2 W3 R4 P (vs.getD σ' []) v else packUnweightedCol B2 W3 P (vs.getD σ' []) v) m
                  else 0
              else 0 := by
    intro isW t ht uv Zall
    set uS1 := us.map fun xs => stage1HalfFastFn ((cp, (true, isW)), (ω, xs))
    set vS1 := vs.map fun ys => stage1HalfFastFn ((cp, (false, isW)), (ω, ys))
    set uZ := uS1.map fun st => st.2.map (st.1.zip ·)
    set vZ := vS1.map fun st => st.2.map (st.1.zip ·)
    set M1 : ℕ := 2 ^ (B + 4) * J ^ 2 * (A + 1)
    have hM1_pos : 1 ≤ M1 := by
      dsimp only [M1]
      have : 0 < 2 ^ (B + 4) * J ^ 2 * (A + 1) := by positivity
      omega
    have hcol_le_A : ∀ (xs : List ℕ),
        (∀ u < W3, ∀ k < P, packWeightedCoeff B2 W3 R4 xs u k ≤ A ∧ packUnweightedCoeff B2 W3 xs u k ≤ A) →
        ∀ u < W3, ∀ j < P,
          (if isW then packWeightedCol B2 W3 R4 P xs u else packUnweightedCol B2 W3 P xs u).getD j 0 ≤ A := by
      intro xs hA u hu j hj
      cases isW
      · simp only [Bool.false_eq_true, ↓reduceIte, packUnweightedCol_getD xs u j hj]; exact (hA u hu j hj).2
      · simp only [↓reduceIte, packWeightedCol_getD xs u j hj]; exact (hA u hu j hj).1
    -- Stage 1 exactness for every `σ < h`:
    have huS1_spec : ∀ σ < h,
        let st := uS1.getD σ ([], [])
        st.1.Pairwise (· < ·) ∧ (∀ tag ∈ st.1, tag < W3 ∧ tag / Q ∈ alphas) ∧
        st.2.length = J ∧ (∀ k < J, (st.2.getD k []).length = st.1.length) ∧
        (∀ k < J, ∀ u < W3,
          stage1Lookup st.1 (st.2.getD k []) (stage1Tag true W1 Q u) =
            (bluesteinDFTFixed B ω (natListToFx B J
              (if isW then packWeightedCol B2 W3 R4 P (us.getD σ []) u else packUnweightedCol B2 W3 P (us.getD σ []) u))).getD k (0, 0)) ∧
        (∀ k < J, ∀ z ∈ st.2.getD k [], z.1.natAbs < M1 ∧ z.2.natAbs < M1) := by
      intro σ hσ
      have hget : uS1.getD σ ([], []) = stage1HalfFastFn ((cp, (true, isW)), (ω, us.getD σ [])) := by
        dsimp only [uS1]; simp [List.getD_eq_getElem?_getD, husL, hσ, h]
      rw [hget]
      have hfast := stage1HalfFastFn_eq_stage1HalfFn cp true isW ω (us.getD σ []) hP (by omega)
      have hspec := stage1HalfFn_spec cp true isW ω (us.getD σ []) hW1 hQ hPrec.hB2 hP (hus_lt σ hσ)
        (fun col hcol hle => hDFT_eq col hcol fun j hj => by
          have h1 := hle j hj
          cases isW
          · simp only [Bool.false_eq_true, ↓reduceIte] at h1; exact le_trans h1 (hus_sum σ hσ).2
          · simp only [↓reduceIte] at h1; exact le_trans h1 (hus_sum σ hσ).1)
      rw [← hfast] at hspec
      have hmem_getD : ∀ {α : Type} (l : List α) (i : ℕ) (d0 : α), i < l.length → l.getD i d0 ∈ l := by
        intro α l i d0 hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      refine ⟨hspec.1, fun tag htag => ⟨hspec.2.1 tag htag, hal_cov isW σ hσ tag htag⟩,
        hspec.2.2.1, fun k hk => hspec.2.2.2.1 _ (hmem_getD _ k [] (by rw [hspec.2.2.1]; exact hk)),
        fun k hk u hu => hspec.2.2.2.2 u hu k hk, ?_⟩
      -- Bound `z ∈ st.2.getD k []` by linking each index `i < st.1.length` to its tag `stage1Tag true W1 Q u`!
      intro k hk z hz
      set st := stage1HalfFastFn ((cp, (true, isW)), (ω, us.getD σ []))
      have hlen_k : (st.2.getD k []).length = st.1.length :=
        hspec.2.2.2.1 _ (hmem_getD _ k [] (by rw [hspec.2.2.1]; exact hk))
      rcases List.mem_iff_getElem.mp hz with ⟨i, hi, rfl⟩
      have hi_tags : i < st.1.length := by omega
      set tag := st.1[i]'hi_tags
      have htag_lt : tag < W3 := hspec.2.1 tag (List.getElem_mem hi_tags)
      set u := (tag % Q) * W1 + tag / Q
      have hu_lt : u < W3 := by
        have hm : tag % Q < Q := Nat.mod_lt tag hQ
        have hd : tag / Q < W1 := Nat.div_lt_of_lt_mul (by dsimp only [W3, cpW3] at htag_lt; exact htag_lt)
        have h1 : (tag % Q + 1) * W1 ≤ Q * W1 := Nat.mul_le_mul_right W1 hm
        have h2 : (tag % Q + 1) * W1 = (tag % Q) * W1 + W1 := by ring
        have hW3_eq : W3 = Q * W1 := rfl
        dsimp only [u]; omega
      have hutag : stage1Tag true W1 Q u = tag := by
        unfold stage1Tag; simp only [↓reduceIte]
        have hd : tag / Q < W1 := Nat.div_lt_of_lt_mul (by dsimp only [W3, cpW3] at htag_lt; exact htag_lt)
        have hrew : u = tag / Q + (tag % Q) * W1 := add_comm _ _
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd,
          Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt hd, zero_add,
          mul_comm (tag / Q) Q, Nat.div_add_mod tag Q]
      have hlookup_eq : stage1Lookup st.1 (st.2.getD k []) tag = (st.2.getD k [])[i]'hi := by
        have hgen : ∀ (ts : List ℕ) (zs : List FxComplex) (idx : ℕ) (h1 : idx < ts.length) (h2 : idx < zs.length),
            ts.Pairwise (· < ·) → stage1Lookup ts zs (ts[idx]'h1) = zs[idx]'h2 := by
          intro ts; induction ts with
          | nil => intro _ _ h1; simp at h1
          | cons a ta ih =>
            intro zs idx h1 h2 hpw; cases zs with
            | nil => simp at h2
            | cons b tb =>
              cases idx with
              | zero => simp [stage1Lookup]
              | succ idx' =>
                rw [List.pairwise_cons] at hpw
                have hlt_a : a < ta[idx']'(by simp at h1; omega) := hpw.1 _ (List.getElem_mem _)
                simp only [List.getElem_cons_succ, stage1Lookup, show a ≠ ta[idx']'(by simp at h1; omega) by omega, ↓reduceIte]
                exact ih tb idx' (by simp at h1; omega) (by simp at h2; omega) hpw.2
        exact hgen st.1 (st.2.getD k []) i hi_tags hi hspec.1
      rw [← hlookup_eq, ← hutag, hspec.2.2.2.2 u hu_lt k hk]
      have hcol_len : (if isW then packWeightedCol B2 W3 R4 P (us.getD σ []) u else packUnweightedCol B2 W3 P (us.getD σ []) u).length = P := by
        cases isW <;> simp [packWeightedCol, packUnweightedCol]
      have hPJ : P ≤ J := by omega
      exact bluesteinDFTFixed_natList_natAbs_le hB hs rfl hBJ _ (by rw [hcol_len]; exact hPJ)
        (fun j hj => hcol_le_A (us.getD σ []) (hus_A σ hσ) u hu_lt j (by rw [← hcol_len]; exact hj)) k hk
    have hvS1_spec : ∀ σ' < h,
        let st := vS1.getD σ' ([], [])
        st.1.Pairwise (· < ·) ∧ (∀ v ∈ st.1, v < W3) ∧
        st.2.length = J ∧ (∀ k < J, (st.2.getD k []).length = st.1.length) ∧
        (∀ k < J, ∀ v < W3,
          stage1Lookup st.1 (st.2.getD k []) v =
            (bluesteinDFTFixed B ω (natListToFx B J
              (if isW then packWeightedCol B2 W3 R4 P (vs.getD σ' []) v else packUnweightedCol B2 W3 P (vs.getD σ' []) v))).getD k (0, 0)) ∧
        (∀ k < J, ∀ z ∈ st.2.getD k [], z.1.natAbs < M1 ∧ z.2.natAbs < M1) := by
      intro σ' hσ'
      have hget : vS1.getD σ' ([], []) = stage1HalfFastFn ((cp, (false, isW)), (ω, vs.getD σ' [])) := by
        dsimp only [vS1]; simp [List.getD_eq_getElem?_getD, hvsL, hσ', h]
      rw [hget]
      have hfast := stage1HalfFastFn_eq_stage1HalfFn cp false isW ω (vs.getD σ' []) hP (by omega)
      have hspec := stage1HalfFn_spec cp false isW ω (vs.getD σ' []) hW1 hQ hPrec.hB2 hP (hvs_lt σ' hσ')
        (fun col hcol hle => hDFT_eq col hcol fun j hj => by
          have h1 := hle j hj
          cases isW
          · simp only [Bool.false_eq_true, ↓reduceIte] at h1; exact le_trans h1 (hvs_sum σ' hσ').2
          · simp only [↓reduceIte] at h1; exact le_trans h1 (hvs_sum σ' hσ').1)
      rw [← hfast] at hspec
      have hmem_getD : ∀ {α : Type} (l : List α) (i : ℕ) (d0 : α), i < l.length → l.getD i d0 ∈ l := by
        intro α l i d0 hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      refine ⟨hspec.1, hspec.2.1,
        hspec.2.2.1, fun k hk => hspec.2.2.2.1 _ (hmem_getD _ k [] (by rw [hspec.2.2.1]; exact hk)),
        fun k hk v hv => by simpa [stage1Tag] using hspec.2.2.2.2 v hv k hk, ?_⟩
      intro k hk z hz
      set st := stage1HalfFastFn ((cp, (false, isW)), (ω, vs.getD σ' []))
      have hlen_k : (st.2.getD k []).length = st.1.length :=
        hspec.2.2.2.1 _ (hmem_getD _ k [] (by rw [hspec.2.2.1]; exact hk))
      rcases List.mem_iff_getElem.mp hz with ⟨i, hi, rfl⟩
      have hi_tags : i < st.1.length := by omega
      set v := st.1[i]'hi_tags
      have hv_lt : v < W3 := hspec.2.1 v (List.getElem_mem hi_tags)
      have hlookup_eq : stage1Lookup st.1 (st.2.getD k []) v = (st.2.getD k [])[i]'hi := by
        have hgen : ∀ (ts : List ℕ) (zs : List FxComplex) (idx : ℕ) (h1 : idx < ts.length) (h2 : idx < zs.length),
            ts.Pairwise (· < ·) → stage1Lookup ts zs (ts[idx]'h1) = zs[idx]'h2 := by
          intro ts; induction ts with
          | nil => intro _ _ h1; simp at h1
          | cons a ta ih =>
            intro zs idx h1 h2 hpw; cases zs with
            | nil => simp at h2
            | cons b tb =>
              cases idx with
              | zero => simp [stage1Lookup]
              | succ idx' =>
                rw [List.pairwise_cons] at hpw
                have hlt_a : a < ta[idx']'(by simp at h1; omega) := hpw.1 _ (List.getElem_mem _)
                simp only [List.getElem_cons_succ, stage1Lookup, show a ≠ ta[idx']'(by simp at h1; omega) by omega, ↓reduceIte]
                exact ih tb idx' (by simp at h1; omega) (by simp at h2; omega) hpw.2
        exact hgen st.1 (st.2.getD k []) i hi_tags hi hspec.1
      rw [← hlookup_eq]
      have hlk := hspec.2.2.2.2 v hv_lt k hk
      simp only [stage1Tag, Bool.false_eq_true, ↓reduceIte] at hlk
      rw [hlk]
      have hcol_len : (if isW then packWeightedCol B2 W3 R4 P (vs.getD σ' []) v else packUnweightedCol B2 W3 P (vs.getD σ' []) v).length = P := by
        cases isW <;> simp [packWeightedCol, packUnweightedCol]
      have hPJ : P ≤ J := by omega
      exact bluesteinDFTFixed_natList_natAbs_le hB hs rfl hBJ _ (by rw [hcol_len]; exact hPJ)
        (fun j hj => hcol_le_A (vs.getD σ' []) (hvs_A σ' hσ') v hv_lt j (by rw [← hcol_len]; exact hj)) k hk
    -- Characterize the transposed node inputs `uv.1[k][σ]` and `uv.2[k][σ']`!
    have hchunk_trans : ∀ {α : Type} (d0 : α) (rows : List (List α)) (R C : ℕ),
        rows.length = R → (∀ r ∈ rows, r.length = C) →
        let tr := chunkExactFast C R (matTransposeD d0 R C rows.flatten)
        tr.length = C ∧ ∀ k < C, (tr.getD k []).length = R ∧
          ∀ σ < R, (tr.getD k []).getD σ d0 = (rows.getD σ []).getD k d0 := by
      intro α d0 rows R C hrows hrowC tr
      have hfl_get : ∀ σ < R, ∀ k < C, rows.flatten.getD (σ * C + k) d0 = (rows.getD σ []).getD k d0 := by
        have h1 : ∀ (ls : List (List α)), (∀ r ∈ ls, r.length = C) →
            ∀ σ < ls.length, ∀ k < C, ls.flatten.getD (σ * C + k) d0 = (ls.getD σ []).getD k d0 := by
          intro ls; induction ls with
          | nil => intro _ _ h; simp at h
          | cons hd tl ih =>
            intro hr σ hσ k hk
            have hhd := hr hd List.mem_cons_self
            cases σ with
            | zero =>
              simp only [zero_mul, zero_add, List.flatten_cons, List.getD_cons_zero]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
            | succ σ' =>
              simp only [List.flatten_cons, List.getD_cons_succ]
              have hge : hd.length ≤ (σ' + 1) * C + k := by rw [hhd]; nlinarith
              have hsub : (σ' + 1) * C + k - hd.length = σ' * C + k := by
                rw [hhd]
                have : (σ' + 1) * C = σ' * C + C := by ring
                omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub, ← List.getD_eq_getElem?_getD]
              exact ih (fun x hx => hr x (List.mem_cons_of_mem hd hx)) σ' (by simp at hσ; omega) k hk
        intro σ hσ k hk; exact h1 rows hrowC σ (by omega) k hk
      have htr_len : (matTransposeD d0 R C rows.flatten).length = C * R := matTransposeD_length _ _ _ _
      have hch := hchunk_spec d0 C R (matTransposeD d0 R C rows.flatten) htr_len
      refine ⟨hch.1, fun k hk => ⟨(hch.2 k hk).1, fun σ hσ => ?_⟩⟩
      rw [(hch.2 k hk).2 σ hσ, matTransposeD_getD d0 R C rows.flatten hk hσ, hfl_get σ hσ k hk]
    have huZ_len : uZ.length = h := by simp [uZ, uS1, husL, h]
    have hvZ_len : vZ.length = h := by simp [vZ, vS1, hvsL, h]
    have huZ_rowJ : ∀ r ∈ uZ, r.length = J := fun r hr => by
      rcases List.mem_iff_getElem.mp hr with ⟨σ, hσ, rfl⟩
      have hσh : σ < h := by omega
      have h1 : uZ[σ] = (uS1.getD σ ([], [])).2.map ((uS1.getD σ ([], [])).1.zip ·) := by
        dsimp only [uZ]; simp [List.getD_eq_getElem?_getD, show σ < uS1.length by simp [uS1, husL, h, hσh]]
      rw [h1, List.length_map, (huS1_spec σ hσh).2.2.1]
    have hvZ_rowJ : ∀ r ∈ vZ, r.length = J := fun r hr => by
      rcases List.mem_iff_getElem.mp hr with ⟨σ', hσ', rfl⟩
      have hσh : σ' < h := by omega
      have h1 : vZ[σ'] = (vS1.getD σ' ([], [])).2.map ((vS1.getD σ' ([], [])).1.zip ·) := by
        dsimp only [vZ]; simp [List.getD_eq_getElem?_getD, show σ' < vS1.length by simp [vS1, hvsL, h, hσh]]
      rw [h1, List.length_map, (hvS1_spec σ' hσh).2.2.1]
    have huv1 := hchunk_trans ([] : NodePairs) uZ h J huZ_len huZ_rowJ
    have huv2 := hchunk_trans ([] : NodePairs) vZ h J hvZ_len hvZ_rowJ
    -- Define exact complex DFTs `exactU σ u k` and `exactV σ' v k`:
    let aC : ℕ → ℕ → ℕ → ℂ := fun σ u j =>
      let col := if isW then packWeightedCol B2 W3 R4 P (us.getD σ []) u else packUnweightedCol B2 W3 P (us.getD σ []) u
      if j < col.length then ((col.getD j 0 : ℕ) : ℂ) else 0
    let bC : ℕ → ℕ → ℕ → ℂ := fun σ' v j =>
      let col := if isW then packWeightedCol B2 W3 R4 P (vs.getD σ' []) v else packUnweightedCol B2 W3 P (vs.getD σ' []) v
      if j < col.length then ((col.getD j 0 : ℕ) : ℂ) else 0
    let exactU : ℕ → ℕ → ℕ → ℂ := fun σ u k => dft J (aC σ u) k
    let exactV : ℕ → ℕ → ℕ → ℂ := fun σ' v k => dft J (bC σ' v) k
    set M_dft : ℝ := (J : ℝ) * (A : ℝ)
    set E_dft : ℝ := 10 * (J : ℝ) * ((A : ℝ) + 1) * (1000 * (J : ℝ) ^ 2 / S)
    have hMdft_nn : 0 ≤ M_dft := by positivity
    have hEdft_nn : 0 ≤ E_dft := by positivity
    have hPrec_r : (2 ^ 27 : ℝ) * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) *
        ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 ≤ S := by
      have hnat : ((2 ^ 27 * (h + 1) * (W3 + 1) ^ 2 * (W1 + 1) * (e + 1) * J ^ 4 * (A + 1) ^ 2 : ℕ) : ℝ) ≤
          ((2 ^ B : ℕ) : ℝ) := by exact_mod_cast hPrec.hPrecB
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, S] using hnat
    have hEdft_le1 : E_dft ≤ 1 := by
      have hJ1_r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
      have h1 : 10 * (J : ℝ) * ((A : ℝ) + 1) * (1000 * (J : ℝ) ^ 2) ≤ S := by
        have hbase : (1 : ℝ) ≤ ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) * ((e : ℝ) + 1) := by
          have ha : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (h : ℝ) from Nat.cast_nonneg _]
          have hb : (1 : ℝ) ≤ ((W3 : ℝ) + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ (W3 : ℝ) from Nat.cast_nonneg _]
          have hc : (1 : ℝ) ≤ (W1 : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (W1 : ℝ) from Nat.cast_nonneg _]
          have hd : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (e : ℝ) from Nat.cast_nonneg _]
          exact mul_le_mul (mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity) (by positivity)) hd (by positivity) (by positivity) |> le_trans (by norm_num)
        have hS1 : (2 ^ 27 : ℝ) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 ≤ S := by
          have hmul : (2 ^ 27 : ℝ) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 ≤
              (2 ^ 27 : ℝ) * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
            have hrew : (2 ^ 27 : ℝ) * ((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) * ((e : ℝ) + 1) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 =
                ((2 ^ 27 : ℝ) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) * (((h : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) * ((e : ℝ) + 1)) := by ring
            rw [hrew]; exact le_mul_of_one_le_right (by positivity) hbase
          exact le_trans hmul hPrec_r
        have hJ3 : (J : ℝ) ^ 3 ≤ (J : ℝ) ^ 4 := by
          calc (J : ℝ) ^ 3 = (J : ℝ) ^ 3 * 1 := (mul_one _).symm
            _ ≤ (J : ℝ) ^ 3 * (J : ℝ) := mul_le_mul_of_nonneg_left hJ1_r (by positivity)
            _ = (J : ℝ) ^ 4 := by ring
        have hA1 : (A : ℝ) + 1 ≤ ((A : ℝ) + 1) ^ 2 := by nlinarith only [hA0]
        have hprod : 10 * (J : ℝ) * ((A : ℝ) + 1) * (1000 * (J : ℝ) ^ 2) ≤ 10000 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
          have hja := mul_le_mul hJ3 hA1 (by positivity) (by positivity)
          have hrew : 10 * (J : ℝ) * ((A : ℝ) + 1) * (1000 * (J : ℝ) ^ 2) = 10000 * ((J : ℝ) ^ 3 * ((A : ℝ) + 1)) := by ring
          rw [hrew]; nlinarith only [hja]
        have hnn : (0 : ℝ) ≤ (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by positivity
        linarith only [hprod, hS1, hnn]
      have hrew : E_dft = (10 * (J : ℝ) * ((A : ℝ) + 1) * (1000 * (J : ℝ) ^ 2)) / S := by
        dsimp only [E_dft]; ring
      rw [hrew, div_le_one hS_pos]; exact h1
    -- Stage 1 complex DFT approximation at every node `k < J`, `σ < h`, `u < W3`:
    have hdft_approx : ∀ k < J, ∀ σ < h, ∀ u < W3,
        ‖toComplex B (stage1Lookup (uS1.getD σ ([], [])).1 ((uS1.getD σ ([], [])).2.getD k []) (stage1Tag true W1 Q u)) - exactU σ u k‖ ≤ E_dft ∧
        ‖toComplex B (stage1Lookup (vS1.getD σ ([], [])).1 ((vS1.getD σ ([], [])).2.getD k []) u) - exactV σ u k‖ ≤ E_dft ∧
        ‖exactU σ u k‖ ≤ M_dft ∧ ‖exactV σ u k‖ ≤ M_dft := by
      intro k hk σ hσ u hu
      have hdft_one : ∀ (col : List ℕ), col.length = P → (∀ j < P, col.getD j 0 ≤ A) →
          let fC : ℕ → ℂ := fun j => if j < col.length then ((col.getD j 0 : ℕ) : ℂ) else 0
          ‖toComplex B ((bluesteinDFTFixed B ω (natListToFx B J col)).getD k (0, 0)) - dft J fC k‖ ≤ E_dft ∧
          ‖dft J fC k‖ ≤ M_dft := by
        intro col hcol hA fC
        have hEq_a : ∀ j < J, toComplex B ((natListToFx B J col).getD j (0, 0)) = fC j := by
          intro j hj
          have hget : (natListToFx B J col).getD j (0, 0) = (((col.getD j 0 : ℕ) : ℤ) * (2 : ℤ) ^ B, 0) := by
            unfold natListToFx; simp [List.getD_eq_getElem?_getD, hj]
          rw [hget]; unfold toComplex
          have hre : ((((col.getD j 0 : ℕ) : ℤ) * (2 : ℤ) ^ B : ℤ) : ℝ) / (2 : ℝ) ^ B = (col.getD j 0 : ℝ) := by
            push_cast; field_simp [ne_of_gt hS_pos]
          rw [hre]; simp only [Int.cast_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
          dsimp only [fC]; by_cases hjl : j < col.length
          · simp [hjl]
          · have h0 : col.getD j 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            simp only [hjl, h0, ↓reduceIte, Nat.cast_zero, Complex.ofReal_zero]
        have hnorm_a : ∀ j < J, ‖toComplex B ((natListToFx B J col).getD j (0, 0))‖ ≤ (A : ℝ) := by
          intro j hj; rw [hEq_a j hj]; dsimp only [fC]
          by_cases hjl : j < col.length
          · simp only [hjl, ↓reduceIte, Complex.norm_natCast]; exact_mod_cast hA j (by omega)
          · simp [hjl]
        have herr := bluesteinDFTFixed_error_le hJ_pos (norm_omega J) (omega_ne_zero J) hε_nn
          hω_err hE_ch_small (natListToFx B J col) (by simp [natListToFx]) (Nat.cast_nonneg A) hnorm_a hk
        have hsum_eq : ∑ j ∈ Finset.range J, toComplex B ((natListToFx B J col).getD j (0, 0)) * (omega J) ^ (j * k) =
            dft J fC k := by
          unfold dft; refine Finset.sum_congr rfl fun j hj => by rw [hEq_a j (Finset.mem_range.mp hj)]
        have hE_rew : (10 : ℝ) * (J : ℝ) ^ 2 * (2 * ε + 2 / S) = 1000 * (J : ℝ) ^ 2 / S := by
          dsimp only [ε]; ring
        have herr' : ‖toComplex B ((bluesteinDFTFixed B ω (natListToFx B J col)).getD k (0, 0)) - dft J fC k‖ ≤ E_dft := by
          have h0 := herr; dsimp only at h0; rw [hsum_eq, hE_rew] at h0; exact h0
        refine ⟨herr', ?_⟩
        dsimp only [dft]
        calc ‖∑ j ∈ Finset.range J, fC j * (omega J) ^ (j * k)‖
            ≤ ∑ j ∈ Finset.range J, ‖fC j * (omega J) ^ (j * k)‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range J, (A : ℝ) := Finset.sum_le_sum fun j hj => by
                rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one, ← hEq_a j (Finset.mem_range.mp hj)]
                exact hnorm_a j (Finset.mem_range.mp hj)
          _ = M_dft := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [(huS1_spec σ hσ).2.2.2.2.1 k hk u hu, (hvS1_spec σ hσ).2.2.2.2.1 k hk u hu]
      have hu_d := hdft_one _ (by cases isW <;> simp [packWeightedCol, packUnweightedCol])
        (hcol_le_A (us.getD σ []) (hus_A σ hσ) u hu)
      have hv_d := hdft_one _ (by cases isW <;> simp [packWeightedCol, packUnweightedCol])
        (hcol_le_A (vs.getD σ []) (hvs_A σ hσ) u hu)
      exact ⟨hu_d.1, hv_d.1, hu_d.2, hv_d.2⟩
    -- Apply `dyadicNodeFlatFn_error_le` at every node `k < J`!
    have huv_fst_eq : uv.1 = chunkExactFast J h (matTransposeD ([] : NodePairs) h J uZ.flatten) := rfl
    have huv_snd_eq : uv.2 = chunkExactFast J h (matTransposeD ([] : NodePairs) h J vZ.flatten) := rfl
    have hgetElem_eq_getD : ∀ {α : Type} (l : List α) (i : ℕ) (d0 : α) (hi : i < l.length), l[i]'hi = l.getD i d0 := by
      intro α l i d0 hi; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    set E_z : ℝ := (2 ^ e : ℝ) * (8 * (W3 : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft + 8 * (e : ℝ) * (W1 : ℝ) / S)
    have hNode_err : ∀ k < J,
        let flat := dyadicNodeFlatFn cp e t alphas (uv.1.getD k []) (uv.2.getD k [])
        flat.length = 4 * Q * h ∧
        ∀ w < 2 * h, ∀ r < 2 * Q,
          ‖toComplex B (flat.getD (w * (2 * Q) + r) (0, 0)) -
            ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
              if σ' < σ ∧ 2 * σ - σ' - 1 = w then
                ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
                  if (u + v) / W1 = r then
                    exactU σ u k * exactV σ' v k *
                      (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
                  else 0
              else 0‖ ≤ E_z := by
      intro k hk
      set uTL := uS1.map Prod.fst
      set vTL := vS1.map Prod.fst
      set uSL := uS1.map fun st => st.2.getD k []
      set vSL := vS1.map fun st => st.2.getD k []
      have hmap_getD : ∀ {α β : Type} (f : α → β) (l : List α) (i : ℕ) (da : α) (db : β),
          i < l.length → (l.map f).getD i db = f (l.getD i da) := by
        intro α β f l i da db hi
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Option.getD_some]
      have huTL_get : ∀ σ < h, uTL.getD σ [] = (uS1.getD σ ([], [])).1 := fun σ hσ =>
        hmap_getD Prod.fst uS1 σ ([], []) [] (by simp [uS1, husL, h, hσ])
      have huSL_get : ∀ σ < h, uSL.getD σ [] = (uS1.getD σ ([], [])).2.getD k [] := fun σ hσ =>
        hmap_getD (fun st => st.2.getD k []) uS1 σ ([], []) [] (by simp [uS1, husL, h, hσ])
      have hvTL_get : ∀ σ' < h, vTL.getD σ' [] = (vS1.getD σ' ([], [])).1 := fun σ' hσ' =>
        hmap_getD Prod.fst vS1 σ' ([], []) [] (by simp [vS1, hvsL, h, hσ'])
      have hvSL_get : ∀ σ' < h, vSL.getD σ' [] = (vS1.getD σ' ([], [])).2.getD k [] := fun σ' hσ' =>
        hmap_getD (fun st => st.2.getD k []) vS1 σ' ([], []) [] (by simp [vS1, hvsL, h, hσ'])
      have huNode_eq : uv.1.getD k [] = (uTL.zip uSL).map fun p => p.1.zip p.2 := by
        have hlen_l : (uv.1.getD k []).length = h := by rw [huv_fst_eq]; exact (huv1.2 k hk).1
        have hlen_r : ((uTL.zip uSL).map fun p => p.1.zip p.2).length = h := by
          simp [uTL, uSL, uS1, husL, h]
        refine List.ext_getElem (by rw [hlen_l, hlen_r]) fun σ h1 h2 => ?_
        have hσ : σ < h := by rw [hlen_l] at h1; exact h1
        rw [hgetElem_eq_getD _ σ [] h1, hgetElem_eq_getD _ σ [] h2, huv_fst_eq, (huv1.2 k hk).2 σ hσ]
        have huZ_get : (uZ.getD σ []).getD k [] = (uS1.getD σ ([], [])).1.zip ((uS1.getD σ ([], [])).2.getD k []) := by
          have h1' : uZ.getD σ [] = (uS1.getD σ ([], [])).2.map ((uS1.getD σ ([], [])).1.zip ·) :=
            hmap_getD (fun st => st.2.map (st.1.zip ·)) uS1 σ ([], []) [] (by simp [uS1, husL, h, hσ])
          rw [h1']
          exact hmap_getD ((uS1.getD σ ([], [])).1.zip ·) (uS1.getD σ ([], [])).2 k [] []
            (by rw [(huS1_spec σ hσ).2.2.1]; exact hk)
        rw [huZ_get]
        have hσ_z : σ < (uTL.zip uSL).length := by simp [uTL, uSL, uS1, husL, h, hσ]
        rw [hmap_getD (fun p => p.1.zip p.2) (uTL.zip uSL) σ ([], []) [] hσ_z,
          ← hgetElem_eq_getD (uTL.zip uSL) σ ([], []) hσ_z, List.getElem_zip,
          hgetElem_eq_getD uTL σ [] (by simp [uTL, uS1, husL, h, hσ]),
          hgetElem_eq_getD uSL σ [] (by simp [uSL, uS1, husL, h, hσ]),
          huTL_get σ hσ, huSL_get σ hσ]
      have hvNode_eq : uv.2.getD k [] = (vTL.zip vSL).map fun p => p.1.zip p.2 := by
        have hlen_l : (uv.2.getD k []).length = h := by rw [huv_snd_eq]; exact (huv2.2 k hk).1
        have hlen_r : ((vTL.zip vSL).map fun p => p.1.zip p.2).length = h := by
          simp [vTL, vSL, vS1, hvsL, h]
        refine List.ext_getElem (by rw [hlen_l, hlen_r]) fun σ' h1 h2 => ?_
        have hσ' : σ' < h := by rw [hlen_l] at h1; exact h1
        rw [hgetElem_eq_getD _ σ' [] h1, hgetElem_eq_getD _ σ' [] h2, huv_snd_eq, (huv2.2 k hk).2 σ' hσ']
        have hvZ_get : (vZ.getD σ' []).getD k [] = (vS1.getD σ' ([], [])).1.zip ((vS1.getD σ' ([], [])).2.getD k []) := by
          have h1' : vZ.getD σ' [] = (vS1.getD σ' ([], [])).2.map ((vS1.getD σ' ([], [])).1.zip ·) :=
            hmap_getD (fun st => st.2.map (st.1.zip ·)) vS1 σ' ([], []) [] (by simp [vS1, hvsL, h, hσ'])
          rw [h1']
          exact hmap_getD ((vS1.getD σ' ([], [])).1.zip ·) (vS1.getD σ' ([], [])).2 k [] []
            (by rw [(hvS1_spec σ' hσ').2.2.1]; exact hk)
        rw [hvZ_get]
        have hσ_z : σ' < (vTL.zip vSL).length := by simp [vTL, vSL, vS1, hvsL, h, hσ']
        rw [hmap_getD (fun p => p.1.zip p.2) (vTL.zip vSL) σ' ([], []) [] hσ_z,
          ← hgetElem_eq_getD (vTL.zip vSL) σ' ([], []) hσ_z, List.getElem_zip,
          hgetElem_eq_getD vTL σ' [] (by simp [vTL, vS1, hvsL, h, hσ']),
          hgetElem_eq_getD vSL σ' [] (by simp [vSL, vS1, hvsL, h, hσ']),
          hvTL_get σ' hσ', hvSL_get σ' hσ']
      rw [huNode_eq, hvNode_eq]
      have hW1M1 : W1 * M1 ≤ 2 ^ B3 := by
        have hle : M1 ≤ 2 ^ (B + 4) * J ^ 2 * (A_sum + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hPrec.hA_le 1)
        exact le_trans (Nat.mul_le_mul_left W1 hle) hPrec.hM_le_B3
      exact dyadicNodeFlatFn_error_le (cp := cp) (e := e) (t := t) (M := M1)
        hW1 hQ he alphas hal_pw hal_lt uTL vTL uSL vSL
        (by simp [uTL, uS1, husL]) (by simp [vTL, vS1, hvsL])
        (by simp [uSL, uS1, husL]) (by simp [vSL, vS1, hvsL])
        (fun σ hσ => by rw [huTL_get σ hσ, huSL_get σ hσ]; exact ⟨(huS1_spec σ hσ).1, (huS1_spec σ hσ).2.1, (huS1_spec σ hσ).2.2.2.1 k hk⟩)
        (fun σ' hσ' => by rw [hvTL_get σ' hσ', hvSL_get σ' hσ']; exact ⟨(hvS1_spec σ' hσ').1, (hvS1_spec σ' hσ').2.1, (hvS1_spec σ' hσ').2.2.2.1 k hk⟩)
        hM1_pos hW1M1 hPrec.hB3_S2
        (fun σ hσ => by rw [huSL_get σ hσ]; exact (huS1_spec σ hσ).2.2.2.2.2 k hk)
        (fun σ' hσ' => by rw [hvSL_get σ' hσ']; exact (hvS1_spec σ' hσ').2.2.2.2.2 k hk)
        (fun σ u => exactU σ u k) (fun σ' v => exactV σ' v k)
        hMdft_nn hEdft_nn hEdft_le1
        (fun σ hσ u hu => by rw [huTL_get σ hσ, huSL_get σ hσ, hvTL_get σ hσ, hvSL_get σ hσ]; exact hdft_approx k hk σ hσ u hu)
    -- Characterize `Zall` (transposed `(k < J, w < 2*h) ↦ (w < 2*h, k < J)`):
    set rowsByNode := (uv.1.zip uv.2).map fun p => dyadicNodeRowsFn cp e t alphas p.1 p.2
    have huv1_len : uv.1.length = J := by rw [huv_fst_eq]; exact huv1.1
    have huv2_len : uv.2.length = J := by rw [huv_snd_eq]; exact huv2.1
    have hrows_len : rowsByNode.length = J := by simp [rowsByNode, huv1_len, huv2_len]
    have hrows_get : ∀ k < J, rowsByNode.getD k [] = dyadicNodeRowsFn cp e t alphas (uv.1.getD k []) (uv.2.getD k []) := by
      intro k hk
      have hkz : k < (uv.1.zip uv.2).length := by simp [huv1_len, huv2_len, hk]
      dsimp only [rowsByNode]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkz,
        Option.map_some, Option.getD_some, List.getElem_zip,
        hgetElem_eq_getD uv.1 k [] (by rw [huv1_len]; exact hk),
        hgetElem_eq_getD uv.2 k [] (by rw [huv2_len]; exact hk)]
    have hrows_row : ∀ r ∈ rowsByNode, r.length = 2 * h := by
      intro r hr; rcases List.mem_iff_getElem.mp hr with ⟨k, hk, rfl⟩
      have hkJ : k < J := by omega
      rw [hgetElem_eq_getD rowsByNode k [] hk, hrows_get k hkJ]; unfold dyadicNodeRowsFn
      have hfl : (dyadicNodeFlatFn cp e t alphas (uv.1.getD k []) (uv.2.getD k [])).length = (2 * h) * (2 * Q) := by
        rw [(hNode_err k hkJ).1]; ring
      exact (hchunk_spec ((0, 0) : FxComplex) (2 * h) (2 * Q) _ hfl).1
    have hZall_tr := hchunk_trans ([] : List FxComplex) rowsByNode J (2 * h) hrows_len hrows_row
    refine ⟨hZall_tr.1, fun w hw => ?_⟩
    set Zw := Zall.getD w []
    have hZw_len : Zw.length = J := (hZall_tr.2 w hw).1
    have hZw_get : ∀ k < J, (Zw.getD k []).length = 2 * Q ∧
        ∀ r < 2 * Q, (Zw.getD k []).getD r (0, 0) =
          (dyadicNodeFlatFn cp e t alphas (uv.1.getD k []) (uv.2.getD k [])).getD (w * (2 * Q) + r) (0, 0) := by
      intro k hk
      dsimp only [Zw, Zall, dyadicStage2Fn]
      rw [(hZall_tr.2 w hw).2 k hk, hrows_get k hk]; unfold dyadicNodeRowsFn
      have hfl : (dyadicNodeFlatFn cp e t alphas (uv.1.getD k []) (uv.2.getD k [])).length = (2 * h) * (2 * Q) := by
        rw [(hNode_err k hk).1]; ring
      exact (hchunk_spec ((0, 0) : FxComplex) (2 * h) (2 * Q) _ hfl).2 w hw
    have hZw_row : ∀ row ∈ Zw, row.length = 2 * Q := fun row hr => by
      rcases List.mem_iff_getElem.mp hr with ⟨k, hk, rfl⟩
      have hkJ : k < J := by omega
      rw [hgetElem_eq_getD Zw k [] hk]; exact (hZw_get k hkJ).1
    -- For each `r < 2 * Q`, define `ZStar r k` & `target r m`, and call `dyadic_stage3_idft_exact`!
    let ZStar : ℕ → ℕ → ℂ := fun r k =>
      ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
        if σ' < σ ∧ 2 * σ - σ' - 1 = w then
          ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
            if (u + v) / W1 = r then
              exactU σ u k * exactV σ' v k *
                (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
            else 0
        else 0
    let target : ℕ → ℕ → ℕ := fun r m =>
      ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
        if σ' < σ ∧ 2 * σ - σ' - 1 = w then
          ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
            if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
              polyMulNatCoeff
                (if isW then packWeightedCol B2 W3 R4 P (us.getD σ []) u else packUnweightedCol B2 W3 P (us.getD σ []) u)
                (if isW then packWeightedCol B2 W3 R4 P (vs.getD σ' []) v else packUnweightedCol B2 W3 P (vs.getD σ' []) v) m
            else 0
        else 0
    have hZStar_norm : ∀ r < 2 * Q, ∀ k < J, ‖ZStar r k‖ ≤ (2 ^ e : ℝ) * (W3 : ℝ) ^ 2 * M_dft ^ 2 := by
      intro r _ k hk
      dsimp only [ZStar]
      have hσ_le : ∀ σ ∈ Finset.range h,
          ‖∑ σ' ∈ Finset.range h,
            if σ' < σ ∧ 2 * σ - σ' - 1 = w then
              ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
                if (u + v) / W1 = r then
                  exactU σ u k * exactV σ' v k *
                    (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
                else 0
            else 0‖ ≤ (W3 : ℝ) ^ 2 * M_dft ^ 2 := by
        intro σ hσ
        have hσ_lt := Finset.mem_range.mp hσ
        by_cases hex : ∃ σ' < h, σ' < σ ∧ 2 * σ - σ' - 1 = w
        · rcases hex with ⟨σ'0, hσ'0_h, hσ'0_lt, hσ'0_w⟩
          rw [Finset.sum_eq_single σ'0]
          · simp only [hσ'0_lt, hσ'0_w, and_self, ↓reduceIte]
            calc ‖∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3, _‖
                ≤ ∑ u ∈ Finset.range W3, ‖∑ v ∈ Finset.range W3, _‖ := norm_sum_le _ _
              _ ≤ ∑ _u ∈ Finset.range W3, ((W3 : ℝ) * M_dft ^ 2) := Finset.sum_le_sum fun u hu => by
                  calc ‖∑ v ∈ Finset.range W3, _‖ ≤ ∑ v ∈ Finset.range W3, ‖_‖ := norm_sum_le _ _
                    _ ≤ ∑ _v ∈ Finset.range W3, M_dft ^ 2 := Finset.sum_le_sum fun v hv => by
                        by_cases h1 : (u + v) / W1 = r
                        · simp only [h1, ↓reduceIte]
                          by_cases h2 : channelPhi B1 R2 P_f2 t ((u + v) % W1) = true
                          · simp only [h2, ↓reduceIte, mul_one, norm_mul]
                            have ha := (hdft_approx k hk σ hσ_lt u (Finset.mem_range.mp hu)).2.2.1
                            have hb := (hdft_approx k hk σ'0 hσ'0_h v (Finset.mem_range.mp hv)).2.2.2
                            calc ‖exactU σ u k‖ * ‖exactV σ'0 v k‖ ≤ M_dft * M_dft := mul_le_mul ha hb (norm_nonneg _) hMdft_nn
                              _ = M_dft ^ 2 := (sq M_dft).symm
                          · simp [h2]; exact sq_nonneg M_dft
                        · simp [h1]; exact sq_nonneg M_dft
                    _ = (W3 : ℝ) * M_dft ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ = (W3 : ℝ) ^ 2 * M_dft ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          · intro σ' _ hne; simp [show ¬ (σ' < σ ∧ 2 * σ - σ' - 1 = w) by rintro ⟨h1, h2⟩; exact hne (by omega)]
          · intro hnot; exact absurd (Finset.mem_range.mpr hσ'0_h) hnot
        · have h0 : ∀ σ' ∈ Finset.range h, ¬ (σ' < σ ∧ 2 * σ - σ' - 1 = w) :=
            fun σ' hσ' hc => hex ⟨σ', Finset.mem_range.mp hσ', hc⟩
          rw [Finset.sum_eq_zero (fun σ' hσ' => by simp [h0 σ' hσ']), norm_zero]; positivity
      have hh_cast : (h : ℝ) = (2 : ℝ) ^ e := by simp [h]
      calc ‖∑ σ ∈ Finset.range h, _‖ ≤ ∑ σ ∈ Finset.range h, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _σ ∈ Finset.range h, ((W3 : ℝ) ^ 2 * M_dft ^ 2) := Finset.sum_le_sum hσ_le
        _ = (2 ^ e : ℝ) * (W3 : ℝ) ^ 2 * M_dft ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh_cast]; ring
    have hidft_exact : ∀ r < 2 * Q, ∀ m < J, idft J (ZStar r) m = (target r m : ℂ) := by
      intro r _ m hm
      unfold idft; dsimp only [ZStar, target]
      conv_lhs => arg 2; arg 2; ext k; rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun σ _ => ?_
      conv_lhs => arg 2; arg 2; ext k; rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ => ?_
      by_cases hcond : σ' < σ ∧ 2 * σ - σ' - 1 = w
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        conv_lhs => arg 2; arg 2; ext k; rw [Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        conv_lhs => arg 2; arg 2; ext k; rw [Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hc : (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true
        · simp only [hc.1, hc.2, ↓reduceIte, mul_one, and_self]
          have hcol1_len : (if isW then packWeightedCol B2 W3 R4 P (us.getD σ []) u else packUnweightedCol B2 W3 P (us.getD σ []) u).length = P := by
            cases isW <;> simp [packWeightedCol, packUnweightedCol]
          have hcol2_len : (if isW then packWeightedCol B2 W3 R4 P (vs.getD σ' []) v else packUnweightedCol B2 W3 P (vs.getD σ' []) v).length = P := by
            cases isW <;> simp [packWeightedCol, packUnweightedCol]
          have hconv := idft_dft_mul_eq_conv hJ_pos h2PJ (aC σ u) (bC σ' v)
            (fun j hj => by dsimp only [aC]; rw [hcol1_len]; simp [show ¬ (j < P) by omega])
            (fun j hj => by dsimp only [bC]; rw [hcol2_len]; simp [show ¬ (j < P) by omega]) hm
          change idft J (fun k => dft J (aC σ u) k * dft J (bC σ' v) k) m = _
          rw [hconv]
          unfold polyMulNatCoeff
          rw [hcol1_len, hcol2_len]; push_cast
          refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun j2 hj2 => ?_
          have hj1' := Finset.mem_range.mp hj1; have hj2' := Finset.mem_range.mp hj2
          dsimp only [aC, bC]; rw [hcol1_len, hcol2_len]; simp [hj1', hj2']
        · have hzero : ∀ k, (if (u + v) / W1 = r then
              exactU σ u k * exactV σ' v k *
                (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
            else 0) = 0 := fun k => by
            by_cases h1 : (u + v) / W1 = r
            · have h2 : ¬ (channelPhi B1 R2 P_f2 t ((u + v) % W1) = true) := fun h => hc ⟨h1, h⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
          simp only [hzero, zero_mul, Finset.sum_const_zero, mul_zero, hc, ↓reduceIte]
      · simp only [hcond, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
    exact dyadic_stage3_idft_exact cp e A A_sum hPrec Zw hZw_len hZw_row ZStar target hZStar_norm
      (fun r hr k hk => by rw [(hZw_get k hk).2 r hr]; exact (hNode_err k hk).2 w hw r hr)
      hidft_exact
  refine ⟨fun t ht => ?_, ?_⟩
  · have hm := hmain true t ht
    refine ⟨hm.1, fun w hw => ⟨(hm.2 w hw).1, fun r hr k hk => ?_⟩⟩
    rw [(hm.2 w hw).2 r hr k hk, multiPairBlockCoeff_weighted_sum_eq, dyadicPairsForW_map_sum]
    simp only [↓reduceIte]
    rfl
  · have hm := hmain false B1 le_rfl
    refine ⟨hm.1, fun w hw => ⟨(hm.2 w hw).1, fun r hr k hk => ?_⟩⟩
    rw [(hm.2 w hw).2 r hr k hk, multiPairBlockCoeff_unweighted_sum_eq, dyadicPairsForW_map_sum]
    simp only [Bool.false_eq_true, ↓reduceIte, channelPhi_companion, and_true]
    rfl

end PrimeFinTM2.TM2.CompressedConvolution

