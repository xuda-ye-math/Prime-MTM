import PrimeFinTM2.StackMachine.StackProgram
import PrimeFinTM2.StackMachine.SubroutineCall
import PrimeFinTM2.StackMachine.StackPrimitivesAndTwoStackTape
import PrimeFinTM2.StackMachine.MachineEmbedding
import PrimeFinTM2.StackMachine.MultiplierSubroutine
import PrimeFinTM2.StackMachine.MachineFamilyEmbedding
import PrimeFinTM2.StackMachine.Composition
import PrimeFinTM2.StackMachine.LoopAndStreamOutput
import PrimeFinTM2.StackMachine.PairAndConditional
import PrimeFinTM2.StackMachine.StrictInputOutput

/-!
# Module `StackMachine`

A programming layer over Mathlib's `Turing.FinTM2`: structured stack programs with exact
step and space semantics, subroutine calls that restore their work stacks, stack primitives
and a two-stack tape, embedding of one machine or of a finite family of machines into
another, a clean subroutine around an external multiplier, the `TM2Spec` combinators
(composition, loops, streaming output, constants, projections, pairing, conditionals), and
wrappers that enforce the strict input and output discipline (`Model.TM2IODiscipline`).

Files, in dependency order:

- `StackProgram`
- `SubroutineCall`
- `StackPrimitivesAndTwoStackTape`
- `MachineEmbedding`
- `MultiplierSubroutine`
- `MachineFamilyEmbedding`
- `Composition`
- `LoopAndStreamOutput`
- `PairAndConditional`
- `StrictInputOutput`
-/
