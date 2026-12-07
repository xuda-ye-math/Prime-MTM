import PrimeFinTM2.IntegerMultiplication.SubNLogNMultiplication

/-!
# Module `IntegerMultiplication`

Integer multiplication below `n log n` on Mathlib's `Turing.FinTM2`, the one result that this
library uses without proving it (Theorem `thm:openai` of `Paper/main.tex`). It is imported from

  Kenny Daniel (GitHub user platypii), *Integer multiplication in Lean*,
  <https://github.com/platypii/integer-mult-bounds-lean>,
  commit `94b7e77e6710fe394b1a603a8f940f2f08928f45` (MIT License, Copyright (c) 2026 Kenny Daniel).

The module stands alone: it imports Mathlib and that repository, and no other module of this
library. Its theorem `subNLogNMul_bridge` proves the hypothesis `Model.SubNLogNMul`, which
`PrimeFinTM2/MainTheorems.lean` discharges with it.

Files, in dependency order:

- `SubNLogNMultiplication`
-/
