import PrimeFinTM2.GapEnumeration.StreamOutputBridges
import PrimeFinTM2.GapEnumeration.SieveParametersAndSetupMachine
import PrimeFinTM2.GapEnumeration.LinearTimeChunker
import PrimeFinTM2.GapEnumeration.GapStreamSyndromeXor
import PrimeFinTM2.GapEnumeration.BlockRepairBuildingBlocks
import PrimeFinTM2.GapEnumeration.BlockDecodeCertifyRepair
import PrimeFinTM2.GapEnumeration.DerivedParametersAndPreconditions
import PrimeFinTM2.GapEnumeration.AsymptoticsTargetsAndPrecomputationPhases
import PrimeFinTM2.GapEnumeration.AsymptoticsConvolutionOverflowAndOuterBudgets
import PrimeFinTM2.GapEnumeration.AsymptoticsNearDiagonalH3
import PrimeFinTM2.GapEnumeration.AsymptoticsConvolutionOverAllSegments
import PrimeFinTM2.GapEnumeration.AsymptoticsEliminationIntervalsAndDyadicBands
import PrimeFinTM2.GapEnumeration.AsymptoticsEliminationOverAllIntervals
import PrimeFinTM2.GapEnumeration.AsymptoticsXorAndRepairPhases
import PrimeFinTM2.GapEnumeration.MachineSubroutines
import PrimeFinTM2.GapEnumeration.MachineAndCorrectness
import PrimeFinTM2.GapEnumeration.MachineAsymptoticTimeAndSpace
import PrimeFinTM2.GapEnumeration.SublinearTimeGapEnumeration

/-!
# Module `GapEnumeration`

Theorem 2 (`thm:gap` of `Paper/main.tex`): the machine that outputs the gap-encoded prime
stream in sublinear time, together with the streaming-output, parameter and gap-stream
subroutines that `LinearEnumeration` also uses. The machine runs in eight phases: (1) parameter
computation, (2) batch prime counting, (3) higher-power triples, (4) the small-prime sieve,
(5) compressed convolution on each segment, (6) amortized elimination of odd square multiples,
(7) XOR of the gap stream into the syndrome tape, (8) block decoding with count certification
and AKS repair. The asymptotic files bound these phases. The last file proves
`sublinearTimeGapEnumeration_of_multiplier`.

Files, in dependency order:

- `StreamOutputBridges`
- `SieveParametersAndSetupMachine`
- `LinearTimeChunker`
- `GapStreamSyndromeXor`
- `BlockRepairBuildingBlocks`
- `BlockDecodeCertifyRepair`
- `DerivedParametersAndPreconditions`
- `AsymptoticsTargetsAndPrecomputationPhases`
- `AsymptoticsConvolutionOverflowAndOuterBudgets`
- `AsymptoticsNearDiagonalH3`
- `AsymptoticsConvolutionOverAllSegments`
- `AsymptoticsEliminationIntervalsAndDyadicBands`
- `AsymptoticsEliminationOverAllIntervals`
- `AsymptoticsXorAndRepairPhases`
- `MachineSubroutines`
- `MachineAndCorrectness`
- `MachineAsymptoticTimeAndSpace`
- `SublinearTimeGapEnumeration`
-/
