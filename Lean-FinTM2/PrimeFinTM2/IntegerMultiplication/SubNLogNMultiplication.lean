module

import IntegerMultBounds.MathlibTM2.Theorem
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integer Multiplication Below `n log n` on `Turing.FinTM2` (Imported Theorem)

This file is the only place where this library uses a result that it does not prove.

**Source.** Kenny Daniel (GitHub user platypii), *Integer multiplication in Lean*,
<https://github.com/platypii/integer-mult-bounds-lean>,
commit `94b7e77e6710fe394b1a603a8f940f2f08928f45`
(MIT License, Copyright (c) 2026 Kenny Daniel). The commit is pinned in `lakefile.toml`.

**Theorem used.** `IntegerMultBounds.MathlibTM2.statement : IntegerMultBounds.MathlibTM2.Statement`:
for some `κ > 0`, one fixed `Turing.FinTM2` multiplies any two natural numbers, in Mathlib's binary
encodings, in worst-case time `O(n (log n)^(1 - κ))`, where `n` is the length of the encoded input.
Its proof takes `κ = 4223103985 / 2^46` from `IntegerMultBounds.MathlibTM2.mulInTime`.

**How it is used.** `subNLogNMul_bridge` restates that theorem with Mathlib vocabulary only. Its
statement is `PrimeFinTM2.Model.SubNLogNMul` with `SubNLogNMul`, `MulInTime` and `pairEnc`
unfolded, so it proves the hypothesis of
`linearTimePrimeEnumeration_of_multiplier` and `sublinearTimeGapEnumeration_of_multiplier`.
-/

@[expose] public section

namespace PrimeFinTM2.TM2.Main

open Turing Computability Asymptotics Filter

/-- Unconditional sub-`n log n` deterministic `Turing.FinTM2` integer multiplication
re-exported from `IntegerMultBounds.MathlibTM2.statement` through a `module` boundary. -/
theorem subNLogNMul_bridge :
    ∃ κ : ℝ, 0 < κ ∧
      ∃ M : TM2ComputableInTime
          (encodingProd encodingNatBool encodingNatBool).encode
          encodingNatBool.encode
          (fun p : ℕ × ℕ => p.1 * p.2),
        (fun n : ℕ => (M.time n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) * Real.log n ^ (1 - κ) :=
  IntegerMultBounds.MathlibTM2.statement

end PrimeFinTM2.TM2.Main
