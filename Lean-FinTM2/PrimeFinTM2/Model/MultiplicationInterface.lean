import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Sub-`n log n` Multiplication Interface on `Turing.FinTM2`

The prime-enumeration machines use integer multiplication as a black box with the time bound
`O(n (log n)^(1 - κ))` for some `κ > 0`. This file states that hypothesis (`SubNLogNMul`).

The definitions `pairEnc`, `MulInTime` and `SubNLogNMul` below have the same text as, and are
definitionally equal to,
`IntegerMultBounds.MathlibTM2.pairEnc`, `IntegerMultBounds.MathlibTM2.MulInTime` and
`IntegerMultBounds.MathlibTM2.Statement` of

  Kenny Daniel (GitHub user platypii), *Integer multiplication in Lean*,
  <https://github.com/platypii/integer-mult-bounds-lean>,
  file `IntegerMultBounds/MathlibTM2/Statement.lean`,
  commit `94b7e77e6710fe394b1a603a8f940f2f08928f45` (MIT License, Copyright (c) 2026 Kenny Daniel).

They are restated here so that this file imports Mathlib only. The theorem of that repository,
`IntegerMultBounds.MathlibTM2.statement` (whose proof takes `κ = 4223103985 / 2^46`), therefore
proves `SubNLogNMul` with no adapter; see the module `IntegerMultiplication`.
-/

open Turing Computability Asymptotics Filter

namespace PrimeFinTM2.Model

/-- Input encoding for `(a, b)` matching `platypii`: `a` over `Sum.inl`, `b` over `Sum.inr`. -/
abbrev pairEnc : ℕ × ℕ → List (Bool ⊕ Bool) :=
  (encodingProd encodingNatBool encodingNatBool).encode

/-- A fixed deterministic `FinTM2` multiplies any pair `(a, b)` in worst-case time
`O(n (log n)^(1 - κ))`, where `n = (pairEnc (a, b)).length`. -/
def MulInTime (κ : ℝ) : Prop :=
  ∃ M : TM2ComputableInTime pairEnc encodingNatBool.encode (fun p : ℕ × ℕ => p.1 * p.2),
    (fun n : ℕ => (M.time n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) * Real.log n ^ (1 - κ)

/-- Existence of some positive saving exponent `κ > 0` for `FinTM2` integer multiplication. -/
def SubNLogNMul : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ MulInTime κ

end PrimeFinTM2.Model
