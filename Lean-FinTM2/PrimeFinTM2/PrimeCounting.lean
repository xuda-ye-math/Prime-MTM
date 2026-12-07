import PrimeFinTM2.PrimeCounting.LogApproximantSieveMathematics
import PrimeFinTM2.PrimeCounting.BertrandPrimeSearch
import PrimeFinTM2.PrimeCounting.IntegerLogApproximant
import PrimeFinTM2.PrimeCounting.PolynomialHByBinarySearch
import PrimeFinTM2.PrimeCounting.PolynomialMultiplicationModQ
import PrimeFinTM2.PrimeCounting.PolynomialLinearOperationsModQ
import PrimeFinTM2.PrimeCounting.NewtonInversionAndExponentialModQ
import PrimeFinTM2.PrimeCounting.LogProductAndSignedCRT
import PrimeFinTM2.PrimeCounting.ApproximateSiftedCounts
import PrimeFinTM2.PrimeCounting.LocalCorrectionMathematics
import PrimeFinTM2.PrimeCounting.LocalCorrectionCongruenceGenerator
import PrimeFinTM2.PrimeCounting.LocalCorrectionMachine
import PrimeFinTM2.PrimeCounting.BatchPrimeCounting

/-!
# Module `PrimeCounting`

Deterministic batch prime counting at spacing `W₂` (Section `sec:counting` and Theorem
`thm:counting` of `Paper/main.tex`): the integer log-approximant, the polynomials `H` and
`G` modulo two primes, Newton iteration, the signed Chinese remainder lift, and the local
corrections.

Files, in dependency order:

- `LogApproximantSieveMathematics`
- `BertrandPrimeSearch`
- `IntegerLogApproximant`
- `PolynomialHByBinarySearch`
- `PolynomialMultiplicationModQ`
- `PolynomialLinearOperationsModQ`
- `NewtonInversionAndExponentialModQ`
- `LogProductAndSignedCRT`
- `ApproximateSiftedCounts`
- `LocalCorrectionMathematics`
- `LocalCorrectionCongruenceGenerator`
- `LocalCorrectionMachine`
- `BatchPrimeCounting`
-/
