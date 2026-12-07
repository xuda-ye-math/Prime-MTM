import Mathlib.Computability.Encoding
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Sort

/-!
# Canonical Binary & Gap-Encoded Prime Stream Encodings

Defines:
- `primesUpTo N`: ascending list of all primes `p ≤ N`;
- `primeGapsUpTo N`: gap-encoded stream `(2, p₂ - p₁, p₃ - p₂, …)` for `N ≥ 2`;
- `encodeNatList`: delimiter-separated stripped LSB-first binary list encoding over `Option Bool`
  (`some b` = bit, `none` = separator), using Mathlib's `Computability.encodingNatBool`.
-/

open Computability

namespace PrimeFinTM2.Model

/-- Ascending list of all primes `p ≤ N`. -/
def primesUpTo (N : ℕ) : List ℕ :=
  (List.range (N + 1)).filter (fun p => decide (Nat.Prime p))

theorem mem_primesUpTo {N p : ℕ} : p ∈ primesUpTo N ↔ p ≤ N ∧ Nat.Prime p := by
  simp [primesUpTo, Nat.lt_succ_iff]

theorem primesUpTo_pairwise_lt (N : ℕ) : (primesUpTo N).Pairwise (· < ·) := by
  unfold primesUpTo
  exact List.Pairwise.filter _ List.pairwise_lt_range

/-- Consecutive differences starting from `prev`:
`gapEncodeAux prev [x₁, x₂, …] = [x₁ - prev, x₂ - x₁, …]`. -/
def gapEncodeAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, x :: xs => (x - prev) :: gapEncodeAux x xs

/-- Gap-encoded prime stream `(2, p₂ - p₁, p₃ - p₂, …)` for all primes `p ≤ N`. -/
def primeGapsUpTo (N : ℕ) : List ℕ :=
  match primesUpTo N with
  | [] => []
  | p :: ps => p :: gapEncodeAux p ps

/-- Reconstruct an ascending list from its initial element and consecutive gaps. -/
def gapDecodeAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, g :: gs => (prev + g) :: gapDecodeAux (prev + g) gs

def gapDecode : List ℕ → List ℕ
  | [] => []
  | p :: gs => p :: gapDecodeAux p gs

private theorem gapDecodeAux_gapEncodeAux :
    ∀ (prev : ℕ) (ps : List ℕ), ps.Pairwise (· < ·) → (∀ x ∈ ps, prev < x) →
      gapDecodeAux prev (gapEncodeAux prev ps) = ps
  | _, [], _, _ => rfl
  | prev, x :: xs, hpw, hgt => by
    have hpx : prev < x := hgt x (by simp)
    have hadd : prev + (x - prev) = x := Nat.add_sub_cancel' hpx.le
    simp only [gapEncodeAux, gapDecodeAux, hadd]
    congr 1
    exact gapDecodeAux_gapEncodeAux x xs (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1

/-- Exact round-trip: `gapDecode (primeGapsUpTo N) = primesUpTo N`. -/
theorem gapDecode_primeGapsUpTo (N : ℕ) : gapDecode (primeGapsUpTo N) = primesUpTo N := by
  unfold primeGapsUpTo
  have hpw := primesUpTo_pairwise_lt N
  cases h : primesUpTo N with
  | nil => rfl
  | cons p ps =>
    rw [h] at hpw
    simp only [gapDecode]
    congr 1
    exact gapDecodeAux_gapEncodeAux p ps (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1

/-- Encode one natural number as stripped LSB-first binary bits (`some b`) terminated by `none`. -/
def encodeNatDelim (n : ℕ) : List (Option Bool) :=
  (encodingNatBool.encode n).map Option.some ++ [none]

/-- Canonical delimiter-separated stripped binary encoding of a list of natural numbers. -/
def encodeNatList (L : List ℕ) : List (Option Bool) :=
  L.flatMap encodeNatDelim

/-- Exact encoded length: each integer `x` contributes `Nat.size x + 1` symbols. -/
theorem encodeNatList_length (L : List ℕ) :
    (encodeNatList L).length = (L.map (fun x => (encodingNatBool.encode x).length + 1)).sum := by
  induction L with
  | nil => simp [encodeNatList]
  | cons x xs ih =>
    change (encodeNatDelim x ++ encodeNatList xs).length =
      (encodingNatBool.encode x).length + 1 +
        (xs.map (fun y => (encodingNatBool.encode y).length + 1)).sum
    rw [List.length_append, ih]
    simp [encodeNatDelim]

/-- Injectivity of `encodeNatDelim`. -/
theorem encodeNatDelim_injective : Function.Injective encodeNatDelim := by
  intro a b h
  have h1 : (encodingNatBool.encode a).map Option.some = (encodingNatBool.encode b).map Option.some := by
    exact List.append_inj_left' h rfl
  have h2 : encodingNatBool.encode a = encodingNatBool.encode b :=
    List.map_injective_iff.mpr (Option.some_injective Bool) h1
  exact encodingNatBool.encode_injective h2

private theorem no_none_in_map_some (bs : List Bool) : none ∉ bs.map Option.some := by
  simp

private theorem encodeNatDelim_prefix_eq {a b : ℕ} {rest₁ rest₂ : List (Option Bool)}
    (h : encodeNatDelim a ++ rest₁ = encodeNatDelim b ++ rest₂) :
    a = b ∧ rest₁ = rest₂ := by
  unfold encodeNatDelim at h
  rw [List.append_assoc, List.append_assoc] at h
  have hsplit : ∀ (u v : List Bool) (r₁ r₂ : List (Option Bool)),
      u.map Option.some ++ (none :: r₁) = v.map Option.some ++ (none :: r₂) →
      u = v ∧ r₁ = r₂ := by
    intro u
    induction u with
    | nil =>
      intro v r₁ r₂ heq
      cases v with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at heq
        exact ⟨rfl, heq⟩
      | cons b bs =>
        simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append,
          List.cons.injEq] at heq
        exact absurd heq.1 (by simp)
    | cons x xs ih =>
      intro v r₁ r₂ heq
      cases v with
      | nil =>
        simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append,
          List.cons.injEq] at heq
        exact absurd heq.1 (by simp)
      | cons y ys =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at heq
        rcases ih ys r₁ r₂ heq.2 with ⟨hxs, hr⟩
        exact ⟨by rw [heq.1, hxs], hr⟩
  rcases hsplit (encodingNatBool.encode a) (encodingNatBool.encode b) rest₁ rest₂ h with ⟨hab, hr⟩
  exact ⟨encodingNatBool.encode_injective hab, hr⟩

/-- `encodeNatList` is injective: distinct prime or gap lists have distinct binary encodings. -/
theorem encodeNatList_injective : Function.Injective encodeNatList := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ h
    cases L₂ with
    | nil => rfl
    | cons y ys =>
      simp only [encodeNatList, List.flatMap_nil, List.flatMap_cons] at h
      have hne : (encodeNatDelim y ++ ys.flatMap encodeNatDelim) ≠ [] := by
        simp [encodeNatDelim]
      exact absurd h.symm hne
  | cons x xs ih =>
    intro L₂ h
    cases L₂ with
    | nil =>
      simp only [encodeNatList, List.flatMap_nil, List.flatMap_cons] at h
      have hne : (encodeNatDelim x ++ xs.flatMap encodeNatDelim) ≠ [] := by
        simp [encodeNatDelim]
      exact absurd h hne
    | cons y ys =>
      simp only [encodeNatList, List.flatMap_cons] at h
      rcases encodeNatDelim_prefix_eq h with ⟨hxy, hrest⟩
      rw [hxy, ih hrest]

end PrimeFinTM2.Model
