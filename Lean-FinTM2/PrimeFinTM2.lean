import PrimeFinTM2.Model
import PrimeFinTM2.IntegerMultiplication
import PrimeFinTM2.NumberTheory
import PrimeFinTM2.StackMachine
import PrimeFinTM2.TapeSubroutines
import PrimeFinTM2.PrimalityTesting
import PrimeFinTM2.FiniteFields
import PrimeFinTM2.PrimeCounting
import PrimeFinTM2.SyndromeDecoding
import PrimeFinTM2.SquareMultipleElimination
import PrimeFinTM2.CompressedConvolution
import PrimeFinTM2.GapEnumeration
import PrimeFinTM2.LinearEnumeration
import PrimeFinTM2.MainTheorems
import PrimeFinTM2.AxiomAudit

/-!
# `PrimeFinTM2`: prime enumeration in linear bit time on Mathlib's `Turing.FinTM2`

Root file of the library. It imports the fourteen modules in dependency order and then the axiom
audit; the module graph and the description of each module are in `README.md`.

- What is proved: `PrimeFinTM2/Model/MainStatements.lean`.
- The proofs of the final statements: `PrimeFinTM2/MainTheorems.lean`.
- The one imported result, integer multiplication below `n log n` from
  <https://github.com/platypii/integer-mult-bounds-lean>: the module `IntegerMultiplication`.
- The axiom check that runs during the build: `PrimeFinTM2/AxiomAudit.lean`.
-/
