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
import Lean.Util.CollectAxioms

/-!
# Axiom audit of the library `PrimeFinTM2`

This file is part of the build. It checks every declaration defined in a module `PrimeFinTM2.*`
and fails, so that the build fails, if one of them depends on an axiom other than `propext`,
`Quot.sound` and `Classical.choice`. A proof that uses `sorry` depends on the axiom `sorryAx` and
is rejected. The check follows each proof into its dependencies, the multiplier library included.

The build log receives the number of declarations checked in each module and the axioms of the
final theorems of `PrimeFinTM2/MainTheorems.lean`.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let root : Name := `PrimeFinTM2
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  let modules : Array Name := #[`Model, `IntegerMultiplication, `NumberTheory, `StackMachine,
    `TapeSubroutines, `PrimalityTesting, `FiniteFields, `PrimeCounting, `SyndromeDecoding,
    `SquareMultipleElimination, `CompressedConvolution, `GapEnumeration, `LinearEnumeration,
    `MainTheorems]
  let finals : Array Name := #[``PrimeFinTM2.linearTimePrimeEnumeration,
    ``PrimeFinTM2.primeEnumerationTimeLowerBound, ``PrimeFinTM2.sublinearTimeGapEnumeration,
    ``PrimeFinTM2.subNLogNMul_unconditional]
  let mut counts : Array Nat := modules.map fun _ => 0
  let mut total : Nat := 0
  let mut used : Array Name := #[]
  for (name, _) in env.constants.toList do
    match env.getModuleIdxFor? name with
    | some idx =>
      let moduleName := env.header.moduleNames[idx.toNat]!
      if root.isPrefixOf moduleName then
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "{name} depends on unapproved axiom {ax}"
          unless used.contains ax do
            used := used.push ax
        if finals.contains name then
          logInfo m!"Axiom audit: '{name}' depends on axioms: {axioms}"
        total := total + 1
        match modules.findIdx? fun m => (root ++ m).isPrefixOf moduleName with
        | some i => counts := counts.modify i (· + 1)
        | none => pure ()
    | none => pure ()
  for i in [0:modules.size] do
    logInfo m!"Axiom audit: {counts[i]!} declarations of {root ++ modules[i]!}"
  logInfo m!"Axiom audit passed for {total} declarations of {root}; axioms used: {used}"
