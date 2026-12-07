import PrimeFinTM2.LinearEnumeration.TimeLowerBoundFromOutputLength
import PrimeFinTM2.LinearEnumeration.RecursionParametersAndPreconditions
import PrimeFinTM2.LinearEnumeration.RecursionParameterMachinesAndXorPartition
import PrimeFinTM2.LinearEnumeration.RecursiveEliminationMachine
import PrimeFinTM2.LinearEnumeration.RecursiveEliminationCorrectnessAndCost
import PrimeFinTM2.LinearEnumeration.AsymptoticsTargetsAndDecodeXorPerNode
import PrimeFinTM2.LinearEnumeration.AsymptoticsConvolutionContextAndOuterBudgets
import PrimeFinTM2.LinearEnumeration.AsymptoticsConvolutionPerRecursionNode
import PrimeFinTM2.LinearEnumeration.AsymptoticsEliminationDyadicBands
import PrimeFinTM2.LinearEnumeration.AsymptoticsFrameEntryPerRecursionNode
import PrimeFinTM2.LinearEnumeration.AsymptoticsRecursionTreeBaseTapeAndInitialization
import PrimeFinTM2.LinearEnumeration.StreamingMachineAndCorrectness
import PrimeFinTM2.LinearEnumeration.LinearTimePrimeEnumeration

/-!
# Module `LinearEnumeration`

Theorem 1 (`thm:linear` of `Paper/main.tex`): the machine that outputs all primes in
binary in linear time and small working space. Concrete parameters, the recursive
odd-square elimination, the streaming machine and its correctness, the asymptotic bounds,
and the `Ω(N)` lower bound. The last file proves `linearTimePrimeEnumeration_of_multiplier`.

Files, in dependency order:

- `TimeLowerBoundFromOutputLength`
- `RecursionParametersAndPreconditions`
- `RecursionParameterMachinesAndXorPartition`
- `RecursiveEliminationMachine`
- `RecursiveEliminationCorrectnessAndCost`
- `AsymptoticsTargetsAndDecodeXorPerNode`
- `AsymptoticsConvolutionContextAndOuterBudgets`
- `AsymptoticsConvolutionPerRecursionNode`
- `AsymptoticsEliminationDyadicBands`
- `AsymptoticsFrameEntryPerRecursionNode`
- `AsymptoticsRecursionTreeBaseTapeAndInitialization`
- `StreamingMachineAndCorrectness`
- `LinearTimePrimeEnumeration`
-/
