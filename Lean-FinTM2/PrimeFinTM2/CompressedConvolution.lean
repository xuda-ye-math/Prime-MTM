import PrimeFinTM2.CompressedConvolution.Transform.BluesteinTransformMathematics
import PrimeFinTM2.CompressedConvolution.Transform.FixedPointBluesteinTransformAndCarryDetection
import PrimeFinTM2.CompressedConvolution.Stages.ConvolutionMathematics
import PrimeFinTM2.CompressedConvolution.Stages.StageOneAndTwoHelpers
import PrimeFinTM2.CompressedConvolution.Stages.StageOneSpecificationAndPacking
import PrimeFinTM2.CompressedConvolution.Stages.StageOneAssembly
import PrimeFinTM2.CompressedConvolution.Stages.StageTwoFourierAccumulation
import PrimeFinTM2.CompressedConvolution.Stages.StageThreeAndStageFourCompanion
import PrimeFinTM2.CompressedConvolution.Stages.StageFourChannelFolding
import PrimeFinTM2.CompressedConvolution.SingleConvolution.Machine
import PrimeFinTM2.CompressedConvolution.SingleConvolution.SubMachineBounds
import PrimeFinTM2.CompressedConvolution.SingleConvolution.ChannelLoopAndTopLevelBounds
import PrimeFinTM2.CompressedConvolution.Generators.ShiftedSquareListsAndDiagonalPairs
import PrimeFinTM2.CompressedConvolution.Generators.HigherPowerTriples
import PrimeFinTM2.CompressedConvolution.Generators.PointListSyndromeXor
import PrimeFinTM2.CompressedConvolution.Generators.IntervalPairLists
import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.DyadicSpecification
import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.DyadicStageTwoMachines
import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.DyadicStageTwoAssembly
import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.RollingOverlapBuffer
import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.DyadicStageOne
import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.OffDiagonalEvaluation
import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.ComplexityBounds
import PrimeFinTM2.CompressedConvolution.OddSquarePrimeIndicator

/-!
# Module `CompressedConvolution`

Compressed convolution via integer multiplication and the compressed indicator of odd
square-primes (Section `sec:conv`, Lemma `lem:single-conv`, Proposition `prop:compressed-A` and
Remark `rem:interval-A` of `Paper/main.tex`). Subfolders: `Transform` (fixed-point Bluestein
transform, Kronecker integer polynomial multiplication, and the carry detector of Lemma
`lem:carry`), `Stages` (the mathematics of the module and the four stages of one convolution),
`SingleConvolution` (one shifted convolution and its bounds), `Generators` (the input lists and
the point-list syndrome XOR), `NearDiagonalH3` (the near-diagonal part of `H₃`), and the file
`OddSquarePrimeIndicator`.

Files, in dependency order:

- `Transform.BluesteinTransformMathematics`
- `Transform.FixedPointBluesteinTransformAndCarryDetection`
- `Stages.ConvolutionMathematics`
- `Stages.StageOneAndTwoHelpers`
- `Stages.StageOneSpecificationAndPacking`
- `Stages.StageOneAssembly`
- `Stages.StageTwoFourierAccumulation`
- `Stages.StageThreeAndStageFourCompanion`
- `Stages.StageFourChannelFolding`
- `SingleConvolution.Machine`
- `SingleConvolution.SubMachineBounds`
- `SingleConvolution.ChannelLoopAndTopLevelBounds`
- `Generators.ShiftedSquareListsAndDiagonalPairs`
- `Generators.HigherPowerTriples`
- `Generators.PointListSyndromeXor`
- `Generators.IntervalPairLists`
- `NearDiagonalH3.DyadicSpecification`
- `NearDiagonalH3.DyadicStageTwoMachines`
- `NearDiagonalH3.DyadicStageTwoAssembly`
- `NearDiagonalH3.RollingOverlapBuffer`
- `NearDiagonalH3.DyadicStageOne`
- `NearDiagonalH3.OffDiagonalEvaluation`
- `NearDiagonalH3.ComplexityBounds`
- `OddSquarePrimeIndicator`
-/
