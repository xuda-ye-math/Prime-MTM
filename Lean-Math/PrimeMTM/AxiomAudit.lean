import PrimeMTM.Moduli
import PrimeMTM.DivisorMoments
import PrimeMTM.CarryDetection
import PrimeMTM.BostanSchost
import PrimeMTM.BlockConvolution
import PrimeMTM.LegendreSieve
import PrimeMTM.SyndromeDecoding
import PrimeMTM.AmortizedElimination
import PrimeMTM.MainTheorem
import Lean.Util.CollectAxioms

/-!
# Axiom audit of the library `PrimeMTM`

This file is part of the build. It checks every declaration defined in a module `PrimeMTM.*` and
fails, so that the build fails, if one of them depends on an axiom other than `propext`,
`Quot.sound` and `Classical.choice`. A proof that uses `sorry` depends on the axiom `sorryAx` and
is rejected. The number of declarations checked in each module is printed in the build log.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let root : Name := `PrimeMTM
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  let modules : Array Name := #[`Moduli, `DivisorMoments, `CarryDetection, `BostanSchost,
    `BlockConvolution, `LegendreSieve, `SyndromeDecoding, `AmortizedElimination, `MainTheorem]
  let mut counts : Array Nat := modules.map fun _ => 0
  let mut total : Nat := 0
  let mut used : Array Name := #[]
  for (name, _) in env.constants.toList do
    match env.getModuleIdxFor? name with
    | some idx =>
      let moduleName := env.header.moduleNames[idx.toNat]!
      if root.isPrefixOf moduleName then
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on unapproved axiom {ax}"
          unless used.contains ax do
            used := used.push ax
        total := total + 1
        match modules.findIdx? fun m => (root ++ m).isPrefixOf moduleName with
        | some i => counts := counts.modify i (· + 1)
        | none => pure ()
    | none => pure ()
  for i in [0:modules.size] do
    logInfo m!"Axiom audit: {counts[i]!} declarations of {root ++ modules[i]!}"
  logInfo m!"Axiom audit passed for {total} declarations of {root}; axioms used: {used}"
