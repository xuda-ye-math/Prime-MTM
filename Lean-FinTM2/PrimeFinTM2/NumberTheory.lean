import PrimeFinTM2.NumberTheory.ChebyshevPrimeCountingBounds
import PrimeFinTM2.NumberTheory.PrimeStreamOutputLength
import PrimeFinTM2.NumberTheory.HarveyQuadraticFormIdentity
import PrimeFinTM2.NumberTheory.SelbergSievePrimeCrowding

/-!
# Module `NumberTheory`

Number-theoretic facts that the machine analysis needs and that the library `PrimeMTM`
(`Lean-Math`) does not contain: Chebyshev bounds on the prime-counting function, the length
of the binary prime list and of the gap stream, primorial growth and smooth squarefree
moduli, Harvey's quadratic-form identity (`thm:harvey` of `Paper/main.tex`) with the
multiplicity bounds of `lem:multiplicity`, and Selberg's sieve with the prime-crowding bound
(`lem:crowding`). No machine appears in this module.

Files, in dependency order:

- `ChebyshevPrimeCountingBounds`
- `PrimeStreamOutputLength`
- `HarveyQuadraticFormIdentity`
- `SelbergSievePrimeCrowding`
-/
