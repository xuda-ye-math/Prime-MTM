import PrimeFinTM2.Model.PrimeListEncoding
import PrimeFinTM2.Model.TimeAndWorkSpace
import PrimeFinTM2.Model.InputOutputDiscipline
import PrimeFinTM2.Model.MultiplicationInterface
import PrimeFinTM2.Model.MainStatements

/-!
# Module `Model`: what is proved, and on which machine

This module imports Mathlib only. A reader who trusts Lean and Mathlib needs to read these five
files, and nothing else in the repository, in order to know what the final theorems state.

| File | Content |
| :--- | :--- |
| `PrimeListEncoding` | `primesUpTo`, `primeGapsUpTo` and the output encoding `encodeNatList` |
| `TimeAndWorkSpace` | `TM2ComputableInTimeSpace`: Mathlib's `TM2ComputableInTime` with a bound on the work stacks |
| `InputOutputDiscipline` | `TM2IODiscipline`: the input stack is never pushed, the output stack never read |
| `MultiplicationInterface` | `SubNLogNMul`: the hypothesis on integer multiplication |
| `MainStatements` | the three final statements |

The machine model is Mathlib's `Turing.FinTM2` (`Mathlib/Computability/TuringMachine/Computable.lean`):
finitely many stacks, a finite control, and one program statement executed per step.
-/
