# `Lean-FinTM2`: Theorems 1 and 2 of `Prime-MTM` on Mathlib's `Turing.FinTM2`

This folder contains the Lean 4 library `PrimeFinTM2`. It proves the two main theorems of [`../Paper/main.tex`](../Paper/main.tex) for a concrete machine in Mathlib's finite multi-stack Turing machine model `Turing.FinTM2`, with no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

- The mathematical lemmas come from the library `PrimeMTM` in [`../Lean-Math/`](../Lean-Math/).
- The sub-$n \log n$ integer multiplier is imported from [`platypii/integer-mult-bounds-lean`](https://github.com/platypii/integer-mult-bounds-lean); see [External dependency](#5-external-dependency).
- The library has 277,681 lines of Lean in 119 files; the table of Section 3 gives the lines of each module.
- The log of the full build is [`logs/FullBuild.log`](logs/FullBuild.log); Section 4 summarizes it.

## 1. What is proved

The statements are three propositions of [`PrimeFinTM2/Model/MainStatements.lean`](PrimeFinTM2/Model/MainStatements.lean), and their proofs are three theorems of [`PrimeFinTM2/MainTheorems.lean`](PrimeFinTM2/MainTheorems.lean).

| Theorem in `MainTheorems.lean` | Statement in `Model/MainStatements.lean` | Paper |
| :--- | :--- | :--- |
| `PrimeFinTM2.linearTimePrimeEnumeration` | `Model.LinearTimePrimeEnumeration` | Theorem 1 (`thm:linear`) |
| `PrimeFinTM2.primeEnumerationTimeLowerBound` | `Model.PrimeEnumerationTimeLowerBound` | the $\Omega(N)$ half of Theorem 1 |
| `PrimeFinTM2.sublinearTimeGapEnumeration` | `Model.SublinearTimeGapEnumeration` | Theorem 2 (`thm:gap`) |

In words:

- **Theorem 1.** There exists a `FinTM2` with the strict input and output discipline that, given $N$ in binary, enumerates all primes $p \le N$ in ascending binary order with worst-case cost, for every $\varepsilon > 0$,

$$\text{time } \Theta(N) \text{ bit operations}, \qquad \text{space } O\left(\frac{N}{\log N} \exp\left(-(\log 2 - \varepsilon) \frac{\log\log N}{\log\log\log N}\right)\right) \text{ bits.}$$

- **Lower bound.** Every `FinTM2` that outputs this list needs $\Omega(N)$ bit operations.
- **Theorem 2.** There exists a `FinTM2` with the strict input and output discipline that, given $N$ in binary, outputs the ascending gap-encoded prime stream $(2, p_2 - p_1, p_3 - p_2, \dotsc)$ for all primes $p_1 = 2 < p_2 < \dotsb \le N$ with worst-case cost, for every $\varepsilon > 0$,

$$\text{time } O\left(N \exp\left(-(\log 2 - \varepsilon) \frac{\log\log N}{\log\log\log N}\right)\right) \text{ bit operations}, \qquad \text{space } O\left(\frac{N \log\log N}{\log N}\right) \text{ bits.}$$

The units are those of Definition 1 of the paper. The time is the number of steps of the machine, called bit operations, and the space is the number of stack symbols, counted in bits: the machine is fixed, so each step transfers $O(1)$ bits and each symbol holds $O(1)$ bits. In Theorem 1 the space is the working space, which excludes the input and output stacks. In Theorem 2 the Lean statement bounds the total size of all stacks, input and output included, at every step, which contains the working space.

The paper writes the exponent as $\log 2 - o(1)$. The two forms are equivalent, because $\log\log N / \log\log\log N$ tends to infinity and a constant that depends on $\varepsilon$ is absorbed.

The statements, copied from `Model/MainStatements.lean`:

```lean
def PrimeEnumerationTimeLowerBound : Prop :=
  ∀ M : TM2ComputableInTime encodingNatBool.encode encodeNatList primesUpTo,
    (fun N : ℕ => (N : ℝ)) =O[atTop]
      (fun N : ℕ => (M.time (encodingNatBool.encode N).length : ℝ))

def LinearTimePrimeEnumeration : Prop :=
  ∃ M : TM2ComputableInTimeSpace encodingNatBool.encode encodeNatList primesUpTo,
    TM2IODiscipline M.tm ∧
    (fun N : ℕ => (M.time (encodingNatBool.encode N).length : ℝ)) =Θ[atTop]
      (fun N : ℕ => (N : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => (M.space (encodingNatBool.encode N).length : ℝ)) =O[atTop]
        (fun N : ℕ =>
          ((N : ℝ) / Real.log N) *
            Real.exp (-((Real.log 2 - ε) *
              Real.log (Real.log N) / Real.log (Real.log (Real.log N))))))

def SublinearTimeGapEnumeration : Prop :=
  ∃ M : TM2ComputableInTimeSpace encodingNatBool.encode encodeNatList primeGapsUpTo,
    TM2IODiscipline M.tm ∧
    (∀ N : ℕ, ∀ i ≤ (M.outputsFun N).steps, ∀ c : M.tm.Cfg,
      (flip Bind.bind M.tm.step)^[i]
        (some (initList M.tm (List.map M.inputAlphabet.invFun (encodingNatBool.encode N)))) = some c →
      (letI := M.tm.kFin; ∑ k : M.tm.K, (c.stk k).length) ≤
        M.space (encodingNatBool.encode N).length) ∧
    (∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => (M.time (encodingNatBool.encode N).length : ℝ)) =O[atTop]
        (fun N : ℕ =>
          (N : ℝ) *
            Real.exp (-((Real.log 2 - ε) *
              Real.log (Real.log N) / Real.log (Real.log (Real.log N)))))) ∧
    (fun N : ℕ => (M.space (encodingNatBool.encode N).length : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * Real.log (Real.log N) / Real.log N)
```

## 2. The machine model

The module [`PrimeFinTM2/Model`](PrimeFinTM2/Model.lean) imports Mathlib only. A reader who trusts Lean and Mathlib needs to read its five files, and nothing else, in order to know what the theorems state.

**`Turing.FinTM2`** (Mathlib, `Mathlib/Computability/TuringMachine/Computable.lean`, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`):

- a finite set `K` of stacks, with an input stack `k₀` and an output stack `k₁`;
- a finite set `Λ` of labels and a finite set `σ` of internal states;
- a program `m : Λ → TM2.Stmt`, where a statement is a finite tree of `push`, `peek`, `pop`, `load`, `branch`, and ends with `goto` or `halt`.

One step executes the statement of the current label. The machine starts with the input on `k₀` and all other stacks empty, and it halts with the output on `k₁` and all other stacks empty.

**Time.** `TM2ComputableInTime` (Mathlib) gives a function `time` of the input length that bounds the number of steps on every input of that length, so it is a worst-case bound.

**Working space.** [`Model/TimeAndWorkSpace.lean`](PrimeFinTM2/Model/TimeAndWorkSpace.lean) adds a function `space` of the input length that bounds, at every step of the run, the total number of symbols on the stacks other than `k₀` and `k₁`.

**Input and output discipline.** [`Model/InputOutputDiscipline.lean`](PrimeFinTM2/Model/InputOutputDiscipline.lean) defines `TM2IODiscipline`: the stacks `k₀` and `k₁` are distinct, no statement pushes onto `k₀`, and no statement pops or peeks `k₁`. Without this condition a machine could keep working data on the two stacks that the space bound does not count.

**Encodings.** The input $N$ is Mathlib's `encodingNatBool`: binary, least significant bit first. The output is `encodeNatList` of [`Model/PrimeListEncoding.lean`](PrimeFinTM2/Model/PrimeListEncoding.lean): each number in binary, least significant bit first, followed by a separator symbol, over the alphabet `Option Bool`.

### Correspondence with Definition 1 of the paper

The paper uses a multitape machine with two-way infinite tapes, a read-only input tape, and a write-only output tape whose final content is read from left to right. A `FinTM2` translates into such a machine as follows. This translation is a standard argument and is not formalized here.

- Each stack becomes a tape whose head stays at the top of the stack; `push`, `pop` and `peek` each cost a bounded number of tape steps.
- One `FinTM2` step executes one statement, which performs at most $d$ stack operations, where $d$ is the largest depth of a statement of the program. The tape machine therefore uses at most a constant times the number of `FinTM2` steps.
- The cells visited on a work tape are at most the largest height of its stack plus one, so the working space of the tape machine is at most $k (1 + s)$, where $k$ is the number of work stacks and $s$ is the `FinTM2` working space.
- Under `TM2IODiscipline` the input stack is only popped or peeked, which is a read-only input tape read once from left to right, and the output stack is only pushed, which is a write-only output tape.
- The top of the output stack is the first symbol of the output. The machine therefore writes the output from its last symbol to its first, and the output tape, read from left to right, holds the primes in ascending order.

## 3. Module structure

```mermaid
flowchart TD
    math["Lean-Math (PrimeMTM)"]
    model["Model"]
    nt["NumberTheory"]
    sm["StackMachine"]
    sub["TapeSubroutines"]
    aks["PrimalityTesting"]
    ff["FiniteFields"]
    cnt["PrimeCounting"]
    dec["SyndromeDecoding"]
    elim["SquareMultipleElimination"]
    conv["CompressedConvolution"]
    gap["GapEnumeration"]
    lin["LinearEnumeration"]
    ext["IntegerMultiplication"]
    main["MainTheorems"]

    math --> nt
    model --> nt
    model --> sm
    sm --> sub
    nt --> sub
    math --> sub
    sub --> aks
    aks --> ff
    ff --> cnt
    ff --> dec
    sub --> elim
    ff --> conv
    nt --> conv
    conv --> gap
    cnt --> gap
    dec --> gap
    elim --> gap
    gap --> lin
    lin --> main
    ext --> main
```

The graph shows the edges that carry the structure. A module may import any module above it; no module imports a module below it or beside it.

### File overview

Each module is a folder `PrimeFinTM2/<Module>/` with an aggregator file `PrimeFinTM2/<Module>.lean`, except `MainTheorems`, which is a single file. In every case `lake build PrimeFinTM2.<Module>` builds exactly that module and what it depends on.

The module `IntegerMultiplication` stands alone: it imports Mathlib and the multiplier repository, and no other module of this library.

The file [`PrimeFinTM2/AxiomAudit.lean`](PrimeFinTM2/AxiomAudit.lean) is not a module of the proof. It runs during the build, after all modules, and makes the build fail if a declaration of the library depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

| Module | Content | Paper | Files | Lines |
| :--- | :--- | :--- | ---: | ---: |
| [`Model`](PrimeFinTM2/Model.lean) | Encodings, time and working space, input and output discipline, multiplication interface, the final statements | Definition 1, Theorems 1 and 2 | 6 | 452 |
| [`IntegerMultiplication`](PrimeFinTM2/IntegerMultiplication.lean) | The imported theorem: integer multiplication below $n \log n$ on `Turing.FinTM2` | Theorem `thm:openai` | 2 | 65 |
| [`NumberTheory`](PrimeFinTM2/NumberTheory.lean) | Chebyshev bounds, length of the prime list and of the gap stream, Harvey's quadratic-form identity, Selberg's sieve and prime crowding | Theorem `thm:harvey`, Lemma `lem:crowding` | 5 | 7,139 |
| [`StackMachine`](PrimeFinTM2/StackMachine.lean) | Structured stack programs, subroutine calls, stack primitives and a two-stack tape, machine embedding, composition, loops, streaming output, strict input and output | Definition 1 | 11 | 7,607 |
| [`TapeSubroutines`](PrimeFinTM2/TapeSubroutines.lean) | Binary arithmetic, stripped counters, merge sort, matrix transposition, small-prime sieve, list and Kronecker packing | Section 3.1 | 7 | 27,843 |
| [`PrimalityTesting`](PrimeFinTM2/PrimalityTesting.lean) | AKS: correctness and machine | the bound `eq:aks-cost` | 3 | 10,480 |
| [`FiniteFields`](PrimeFinTM2/FiniteFields.lean) | The binary extension field and its operations | Section 3.2 | 4 | 4,981 |
| [`PrimeCounting`](PrimeFinTM2/PrimeCounting.lean) | Batch prime counting | Section 5, Theorem `thm:counting` | 14 | 36,832 |
| [`SyndromeDecoding`](PrimeFinTM2/SyndromeDecoding.lean) | Table-free syndrome decoding | Lemma `lem:decode` | 4 | 13,899 |
| [`SquareMultipleElimination`](PrimeFinTM2/SquareMultipleElimination.lean) | Amortized elimination of odd square multiples | Lemma `lem:merge`, Proposition `prop:elim` | 2 | 15,353 |
| [`CompressedConvolution`](PrimeFinTM2/CompressedConvolution.lean) | Compressed convolution and the indicator of odd square-primes | Section 4 | 25 | 80,422 |
| [`GapEnumeration`](PrimeFinTM2/GapEnumeration.lean) | Theorem 2: parameters, block repair, gap stream, machine, asymptotics | Proof of Theorem 2 | 19 | 45,434 |
| [`LinearEnumeration`](PrimeFinTM2/LinearEnumeration.lean) | Theorem 1: recursive elimination, machine, asymptotics, output lower bound | Proof of Theorem 1 | 14 | 27,021 |
| [`MainTheorems`](PrimeFinTM2/MainTheorems.lean) | The two unconditional theorems and the lower bound | Theorems 1 and 2 | 1 | 61 |
| `AxiomAudit.lean` and the root file `PrimeFinTM2.lean` | The axiom check and the list of imports | | 2 | 92 |
| **Total** | | | **119** | **277,681** |

### Reading order

1. `Model`
2. `NumberTheory` and `StackMachine` (independent of each other)
3. `TapeSubroutines`
4. `PrimalityTesting`, then `FiniteFields`
5. `PrimeCounting`, `SyndromeDecoding`, `SquareMultipleElimination`, `CompressedConvolution` (mutually independent)
6. `GapEnumeration`
7. `LinearEnumeration`
8. `IntegerMultiplication` and `MainTheorems`

### Namespaces

Module names follow the folders. Namespaces are coarser than the folders:

| Namespace | Used by the modules |
| :--- | :--- |
| `PrimeFinTM2.Model` | `Model` |
| `PrimeFinTM2.NumberTheory`, `PrimeMTM` | `NumberTheory` |
| `PrimeFinTM2.TM2`, `PrimeFinTM2.TM2.StackProg` | `StackMachine` |
| `PrimeFinTM2.TM2.TapeSubroutines` | `TapeSubroutines` |
| `PrimeFinTM2.TM2.PrimalityTesting` | `PrimalityTesting` |
| `PrimeFinTM2.TM2.FiniteFields` | `FiniteFields` |
| `PrimeFinTM2.TM2.PrimeCounting` | `PrimeCounting`, and the file `TapeSubroutines/ListAndKroneckerPrimitives.lean` |
| `PrimeFinTM2.TM2.Repair` | `SyndromeDecoding`, `SquareMultipleElimination` |
| `PrimeFinTM2.TM2.CompressedConvolution` | `CompressedConvolution` |
| `PrimeFinTM2.TM2.Main` | `GapEnumeration`, `LinearEnumeration`, `IntegerMultiplication`, and the file `StackMachine/StrictInputOutput.lean` |
| `PrimeFinTM2` | `MainTheorems` |

### Where the Lean proof departs from the paper

The Lean proof establishes the statements of Section 1, but three of its subroutines differ from the ones described in the paper. The Lean method of each row is described in the docstring of the file named in the last column.

| Step | Paper | Lean | File |
| :--- | :--- | :--- | :--- |
| Polynomial products of Section 4 | Arithmetic in a quartic extension $K \cong \mathbb{F}_{p_0^4}$ with geometric evaluation and interpolation (Lemmas `lem:K-mul`, `lem:geom`) | A fixed-point complex Bluestein transform with exact rounding, reduced to integer multiplication | `CompressedConvolution/Transform/BluesteinTransformMathematics.lean`, `CompressedConvolution/Transform/FixedPointBluesteinTransformAndCarryDetection.lean` |
| Syndrome decoding | Berlekamp–Massey synthesis and trace-splitting factorization (Lemma `lem:decode`) | The extended Euclidean (Sugiyama) key-equation decoder with a Chien search | `SyndromeDecoding/KeyEquationDecoderMathematics.lean` |
| Irreducible polynomial over $\mathbb{F}_2$ | The algorithm of Shoup (Section 3.2, before `eq:Phi`) | A deterministic search with Rabin's irreducibility test | `FiniteFields/BinaryExtensionFieldOperations.lean` |

The multiplier is also a different object: the paper cites a multitape machine, and the Lean proof uses a `Turing.FinTM2` multiplier (Section 5).

## 4. Building and verifying

Requirements: the toolchain of `lean-toolchain` (Lean 4.34.1) and about 30 GB of disk for the dependencies.

The whole library, with the memory capped at 48 GB:

```bash
systemd-run --user --scope -p MemoryMax=48G -- lake --no-ansi build
```

One module and what it depends on:

```bash
lake build PrimeFinTM2.NumberTheory
```

A plain `lake build` also works. The build compiles the fourteen modules and then `PrimeFinTM2/AxiomAudit.lean`, which checks the axioms of every declaration of the library, so a successful build is also a successful axiom check.

The log [`logs/FullBuild.log`](logs/FullBuild.log) records the first command run from an empty build folder, with a timestamp on every line: the toolchain and the pinned dependencies, the build output with a progress line every 30 seconds and the audit messages, the peak memory, the files compiled, the SHA-256 checksum of every source file, and a final `RESULT:` line.

The recorded run:

| Item | Value |
| :--- | :--- |
| Date | 2026-12-06, 22:17:51 to 23:15:18 |
| Machine | AMD Ryzen 9 9950X3D, 64 GB of DDR5 memory at 6000 MT/s |
| Result | `RESULT: BUILD SUCCESS (Lean-FinTM2)`, 14,419 jobs, no error and no warning |
| Duration | 3,446 s |
| Peak memory | 14,287 MiB under the limit of 49,152 MiB |
| Files of this library compiled | 119 of 119 (the build folder was empty at the start) |
| Axiom check | passed for 53,989 declarations; axioms used: `propext`, `Classical.choice`, `Quot.sound` |
| Final theorems | `linearTimePrimeEnumeration`, `primeEnumerationTimeLowerBound` and `sublinearTimeGapEnumeration` each depend on these three axioms only |

Declarations checked per module, from the same log:

| Module | Declarations | Module | Declarations |
| :--- | ---: | :--- | ---: |
| `Model` | 101 | `PrimeCounting` | 11,731 |
| `IntegerMultiplication` | 1 | `SyndromeDecoding` | 2,923 |
| `NumberTheory` | 671 | `SquareMultipleElimination` | 2,567 |
| `StackMachine` | 1,660 | `CompressedConvolution` | 15,405 |
| `TapeSubroutines` | 5,601 | `GapEnumeration` | 6,950 |
| `PrimalityTesting` | 2,617 | `LinearEnumeration` | 2,656 |
| `FiniteFields` | 1,102 | `MainTheorems` | 4 |

## 5. External dependency

The sub-$n \log n$ integer multiplier is not proved in this repository. It is imported from

> Kenny Daniel (GitHub user platypii), *Integer multiplication in Lean*, <https://github.com/platypii/integer-mult-bounds-lean>, commit `94b7e77e6710fe394b1a603a8f940f2f08928f45` (MIT License, Copyright (c) 2026 Kenny Daniel).

The commit history of that repository lists Kenny Daniel and Dan Brumleve. Its README names the mathematical sources of the construction: Douglas Colkitt, *A sharper exponent for integer multiplication* (research draft, <https://github.com/CrocSwap/integer-mult-bounds>); the OpenAI manuscript *Integer multiplication below n log n*; and David Harvey and Joris van der Hoeven, *Integer multiplication in time O(n log n)*.

The theorem used is `IntegerMultBounds.MathlibTM2.statement`: for some $\kappa > 0$, one fixed `Turing.FinTM2` multiplies any two natural numbers, in Mathlib's binary encodings, in worst-case time $O\bigl(n (\log n)^{1 - \kappa}\bigr)$, where $n$ is the length of the encoded input. Its proof takes $\kappa = 4223103985 / 2^{46}$ from `IntegerMultBounds.MathlibTM2.mulInTime`.

Where it enters:

- `lakefile.toml` pins the commit.
- [`PrimeFinTM2/IntegerMultiplication/SubNLogNMultiplication.lean`](PrimeFinTM2/IntegerMultiplication/SubNLogNMultiplication.lean), the one file of the module `IntegerMultiplication`, is the only file that imports it. It restates the theorem as `subNLogNMul_bridge`.
- [`PrimeFinTM2/Model/MultiplicationInterface.lean`](PrimeFinTM2/Model/MultiplicationInterface.lean) states the hypothesis `SubNLogNMul` with Mathlib vocabulary only; its definitions have the same text as `pairEnc`, `MulInTime` and `Statement` of the file `IntegerMultBounds/MathlibTM2/Statement.lean` of that repository, and are definitionally equal to them.
- Everything else is proved under the hypothesis `SubNLogNMul`: `linearTimePrimeEnumeration_of_multiplier` and `sublinearTimeGapEnumeration_of_multiplier` hold for any multiplier with a saving exponent $\kappa > 0$.

```bibtex
@misc{platypii2026lean,
  author       = {Daniel, Kenny},
  title        = {Integer multiplication in {Lean}},
  howpublished = {GitHub repository},
  month        = nov,
  year         = {2026},
  note         = {GitHub user platypii, commit 94b7e77e6710fe394b1a603a8f940f2f08928f45},
  url          = {https://github.com/platypii/integer-mult-bounds-lean}
}
```
