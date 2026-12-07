import PrimeFinTM2.Model.PrimeListEncoding
import PrimeFinTM2.Model.TimeAndWorkSpace
import PrimeFinTM2.Model.MultiplicationInterface
import PrimeFinTM2.Model.InputOutputDiscipline
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Statements Proved in This Repository

The three final statements, on Mathlib's `Turing.FinTM2`. They correspond to Theorems `thm:linear`
and `thm:gap` of `Paper/main.tex`. Each one is a `Prop`; the proofs are in
`PrimeFinTM2/MainTheorems.lean`.

- **`LinearTimePrimeEnumeration`** (Theorem 1): there exists a `FinTM2` with the strict input and
  output discipline (`TM2IODiscipline`) that, given `N` in binary, enumerates all primes `p ≤ N` in
  ascending binary order (`encodeNatList (primesUpTo N)`) with worst-case cost, for every `ε > 0`:
  time `Θ(N)` bit operations and space
  `O((N / log N) * exp(-(log 2 - ε) * log log N / log log log N))` bits.
- **`PrimeEnumerationTimeLowerBound`**: every `FinTM2` that outputs
  `encodeNatList (primesUpTo N)` needs `Ω(N)` bit operations.
- **`SublinearTimeGapEnumeration`** (Theorem 2): there exists a `FinTM2` with the strict input and
  output discipline that, given `N` in binary, outputs the ascending gap-encoded prime stream
  `(2, p₂ - p₁, p₃ - p₂, …)` (`encodeNatList (primeGapsUpTo N)`) with worst-case cost, for every
  `ε > 0`: time `O(N * exp(-(log 2 - ε) * log log N / log log log N))` bit operations and space
  `O(N * log log N / log N)` bits.

The units are those of Definition 1 of `Paper/main.tex`. The time is the number of steps of the
machine, called bit operations, and the space is the number of stack symbols, counted in bits: the
machine is fixed, so each step transfers `O(1)` bits and each symbol holds `O(1)` bits. In Theorem 1
the space is the working space, which excludes the input and output stacks. In Theorem 2 the
statement bounds the total size of all stacks, input and output included, at every step, which
contains the working space.

`LinearTimePrimeEnumerationOfMultiplier` and `SublinearTimeGapEnumerationOfMultiplier` are the same
statements under the hypothesis `SubNLogNMul` (a sub-`n log n` multiplier on `FinTM2`).

The exponent `log 2 - o(1)` of the paper is stated as "for every `ε > 0`"; the two forms are
equivalent because `log log N / log log log N` tends to infinity.
-/

open Turing Computability StateTransition Asymptotics Filter

namespace PrimeFinTM2.Model

/-- Lower bound: every `FinTM2` that enumerates all primes `p ≤ N` in ascending binary order
(`encodeNatList (primesUpTo N)`) needs `Ω(N)` bit operations. -/
def PrimeEnumerationTimeLowerBound : Prop :=
  ∀ M : TM2ComputableInTime encodingNatBool.encode encodeNatList primesUpTo,
    (fun N : ℕ => (N : ℝ)) =O[atTop]
      (fun N : ℕ => (M.time (encodingNatBool.encode N).length : ℝ))

/-- **Theorem 1** (`Paper/main.tex`, Eq. (2.1)): there exists a `FinTM2` with the strict input and
output discipline (`TM2IODiscipline`) that, given `N` in binary, enumerates all primes `p ≤ N` in
ascending binary order with worst-case cost, for every `ε > 0`: time `Θ(N)` bit operations
(`=Θ[atTop]`) and space `O((N / log N) * exp(-(log 2 - ε) * log log N / log log log N))` bits.
The space is the working space, which excludes the input and output stacks. -/
def LinearTimePrimeEnumeration : Prop :=
  ∃ M : TM2ComputableInTimeSpace encodingNatBool.encode encodeNatList primesUpTo,
    TM2IODiscipline M.tm ∧
    (fun N : ℕ => (M.time (encodingNatBool.encode N).length : ℝ)) =Θ[atTop]
      (fun N : ℕ => (N : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => (M.space (encodingNatBool.encode N).length : ℝ)) =O[atTop]
        (fun N : ℕ =>
          ((N : ℝ) / Real.log N) *
            Real.exp (-((Real.log 2 - ε) *
              Real.log (Real.log N) / Real.log (Real.log (Real.log N))))))

/-- **Theorem 2** (`Paper/main.tex`, Eq. (2.2)): there exists a `FinTM2` with the strict input and
output discipline (`TM2IODiscipline`) that, given `N` in binary, outputs the ascending gap-encoded
prime stream `(2, p₂ - p₁, p₃ - p₂, …)` with worst-case cost, for every `ε > 0`: time
`O(N * exp(-(log 2 - ε) * log log N / log log log N))` bit operations and space
`M.space = O(N * log log N / log N)` bits. The space bounds the total size of all stacks at every
step (including `k₀` and `k₁`, hence also `workSpaceCfg`). -/
def SublinearTimeGapEnumeration : Prop :=
  ∃ M : TM2ComputableInTimeSpace encodingNatBool.encode encodeNatList primeGapsUpTo,
    TM2IODiscipline M.tm ∧
    (∀ N : ℕ, ∀ i ≤ (M.outputsFun N).steps, ∀ c : M.tm.Cfg,
      (flip Bind.bind M.tm.step)^[i]
        (some (initList M.tm (List.map M.inputAlphabet.invFun (encodingNatBool.encode N)))) = some c →
      (letI := M.tm.kFin; ∑ k : M.tm.K, (c.stk k).length) ≤
        M.space (encodingNatBool.encode N).length) ∧
    (∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => (M.time (encodingNatBool.encode N).length : ℝ)) =O[atTop]
        (fun N : ℕ =>
          (N : ℝ) *
            Real.exp (-((Real.log 2 - ε) *
              Real.log (Real.log N) / Real.log (Real.log (Real.log N)))))) ∧
    (fun N : ℕ => (M.space (encodingNatBool.encode N).length : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * Real.log (Real.log N) / Real.log N)

/-- Parametric Theorem 1 reduction from any `κ > 0` sub-`n log n` `FinTM2` multiplier. -/
def LinearTimePrimeEnumerationOfMultiplier : Prop :=
  SubNLogNMul → LinearTimePrimeEnumeration

/-- Parametric Theorem 2 reduction from any `κ > 0` sub-`n log n` `FinTM2` multiplier. -/
def SublinearTimeGapEnumerationOfMultiplier : Prop :=
  SubNLogNMul → SublinearTimeGapEnumeration

end PrimeFinTM2.Model
