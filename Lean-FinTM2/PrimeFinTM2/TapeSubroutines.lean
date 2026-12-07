import PrimeFinTM2.TapeSubroutines.BinaryArithmetic
import PrimeFinTM2.TapeSubroutines.StrippedCounter
import PrimeFinTM2.TapeSubroutines.MergeSort
import PrimeFinTM2.TapeSubroutines.MatrixTransposition
import PrimeFinTM2.TapeSubroutines.SmallPrimeSieve
import PrimeFinTM2.TapeSubroutines.ListAndKroneckerPrimitives

/-!
# Module `TapeSubroutines`

Verified `FinTM2` subroutines with time and space bounds: binary arithmetic, stripped
counters (`lem:merge`, `eq:gap-delta`), merge sort and matrix transposition (Section
`subsec:external` of `Paper/main.tex`), the small-prime sieve with the squarefree moduli of
`lem:moduli`, and list and Kronecker packing primitives.

Files, in dependency order:

- `BinaryArithmetic`
- `StrippedCounter`
- `MergeSort`
- `MatrixTransposition`
- `SmallPrimeSieve`
- `ListAndKroneckerPrimitives`
-/
