import PrimeFinTM2.IntegerMultiplication.SubNLogNMultiplication
import PrimeFinTM2.LinearEnumeration.TimeLowerBoundFromOutputLength
import PrimeFinTM2.LinearEnumeration.LinearTimePrimeEnumeration
import PrimeFinTM2.GapEnumeration.SublinearTimeGapEnumeration

/-!
# The Main Theorems on Mathlib's `Turing.FinTM2`

The three final theorems of this repository. Their statements are the propositions of
`PrimeFinTM2/Model/MainStatements.lean`:

- `linearTimePrimeEnumeration : Model.LinearTimePrimeEnumeration` (Theorem 1, `thm:linear` of
  `Paper/main.tex`);
- `primeEnumerationTimeLowerBound : Model.PrimeEnumerationTimeLowerBound` (the `Ω(N)` half of
  Theorem 1);
- `sublinearTimeGapEnumeration : Model.SublinearTimeGapEnumeration` (Theorem 2, `thm:gap`).

Theorems 1 and 2 are proved in `LinearEnumeration` and `GapEnumeration` under the hypothesis
`Model.SubNLogNMul`, a sub-`n log n` integer multiplier on `Turing.FinTM2`. This file discharges
the hypothesis with `subNLogNMul_bridge` of the module `IntegerMultiplication`, which is the
theorem `IntegerMultBounds.MathlibTM2.statement` (whose proof takes `κ = 4223103985 / 2^46`) of

  Kenny Daniel (GitHub user platypii), *Integer multiplication in Lean*,
  <https://github.com/platypii/integer-mult-bounds-lean>,
  commit `94b7e77e6710fe394b1a603a8f940f2f08928f45`.

The lower bound does not use the multiplier.
-/

namespace PrimeFinTM2

/-- Unconditional sub-`n log n` deterministic `Turing.FinTM2` integer multiplication,
definitionally identical to `IntegerMultBounds.MathlibTM2.statement`. -/
theorem subNLogNMul_unconditional : PrimeFinTM2.Model.SubNLogNMul :=
  PrimeFinTM2.TM2.Main.subNLogNMul_bridge

/-- **Lower bound on Mathlib's `Turing.FinTM2`**: every `FinTM2` that, given `N` in binary
(`encodingNatBool.encode N`), enumerates all primes `p ≤ N` in ascending binary order
(`encodeNatList (primesUpTo N)`) needs `Ω(N)` bit operations. -/
theorem primeEnumerationTimeLowerBound : PrimeFinTM2.Model.PrimeEnumerationTimeLowerBound :=
  PrimeFinTM2.TM2.Main.primesUpTo_finTM2_time_lower_bound

/-- **Theorem 1 on Mathlib's `Turing.FinTM2`**: there exists a `FinTM2` with the strict input and
output discipline (`TM2IODiscipline`: `k₀ ≠ k₁`, read/pop-only `k₀`, strictly write-only `k₁`) that,
given `N` in binary, enumerates all primes `p ≤ N` in ascending binary order
(`encodeNatList (primesUpTo N)`) with worst-case cost, for every `ε > 0`: time `Θ(N)` bit operations
(`=Θ[atTop]`) and space `O((N / log N) * exp(-(log 2 - ε) * log log N / log log log N))` bits. -/
theorem linearTimePrimeEnumeration : PrimeFinTM2.Model.LinearTimePrimeEnumeration :=
  PrimeFinTM2.TM2.Main.linearTimePrimeEnumeration_of_multiplier subNLogNMul_unconditional

/-- **Theorem 2 on Mathlib's `Turing.FinTM2`**: there exists a `FinTM2` with the strict input and
output discipline (`TM2IODiscipline`: `k₀ ≠ k₁`, read/pop-only `k₀`, strictly write-only `k₁`) that,
given `N` in binary, outputs the ascending gap-encoded prime stream `(2, p₂ - p₁, p₃ - p₂, …)`
(`encodeNatList (primeGapsUpTo N)`) with worst-case cost, for every `ε > 0`: time
`O(N * exp(-(log 2 - ε) * log log N / log log log N))` bit operations and space
`O(N * log log N / log N)` bits. The space bounds the total size of all stacks at every step
(including `k₀` and `k₁`). -/
theorem sublinearTimeGapEnumeration : PrimeFinTM2.Model.SublinearTimeGapEnumeration :=
  PrimeFinTM2.TM2.Main.sublinearTimeGapEnumeration_of_multiplier subNLogNMul_unconditional

end PrimeFinTM2
