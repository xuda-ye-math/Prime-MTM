# Deterministic Enumeration of Primes in Linear Bit Time on Multitape Turing Machines

## Overview

Writing all primes $p \le N$ in binary requires

$$\sum_{p \le N} \bigl(\lfloor \log_2 p \rfloor + 1\bigr) = (\log_2 e + o(1)) N = \Theta(N) \text{ bits,}$$

imposing an $\Omega(N)$ step lower bound on any fixed-alphabet multitape Turing machine (MTM). This repository contains the paper and accompanying Lean 4 formalization showing that a fixed-tape deterministic MTM matches this lower bound while using sublinear working space:

- **Theorem 1 (Optimal Binary Prime Enumeration):** A deterministic MTM enumerates all primes $p \le N$ in ascending binary order in worst-case bit time $\Theta(N)$ and worst-case working space $O(N \log\log N / \log N)$ bits.
- **Theorem 2 (Strictly Sublinear Gap-Encoded Enumeration):** Under stripped binary gap-encoded output $(2;\, p_2 - p_1,\, p_3 - p_2,\, \dots)$, the same framework runs in worst-case bit time $O\bigl(N \exp(-(\log 2 - o(1)) \log\log N / \log\log\log N)\bigr)$ in the same working space $O(N \log\log N / \log N)$ bits.

The construction combines Harvey's binary quadratic-form generating functions, evaluation over a quartic extension $K \cong \mathbb{F}_{p_0^4}$ via OpenAI's September 23, 2026 sub-$n\log n$ deterministic integer multiplication theorem ($\kappa = 2^{-182}$), exact base-$2^{R_4}$ digit-sum carry detection, deterministic batch prime counting at decoupled spacing, table-free characteristic-two syndrome decoding, and amortized gap-encoded square-multiple elimination.

## Repository Structure

```text
Prime-MTM/
├── README.md                 # Project overview (this file)
├── Paper/
│   ├── main.tex              # Paper LaTeX source
│   ├── refs.bib              # BibTeX bibliography
│   └── main.pdf              # Compiled PDF
└── Lean/
    ├── README.md             # Module-to-paper mapping and verification summary
    ├── verification.log      # Complete build, forbidden-token, and #print axioms log
    ├── lean-toolchain        # leanprover/lean4:v4.33.1
    ├── lakefile.toml         # Lake project configuration
    ├── PrimeMTM.lean         # Root module importing all 9 formalization modules
    └── PrimeMTM/
        ├── Moduli.lean
        ├── BostanSchost.lean
        ├── BlockConvolution.lean
        ├── CarryDetection.lean
        ├── LegendreSieve.lean
        ├── SyndromeDecoding.lean
        ├── DivisorMoments.lean
        ├── AmortizedElimination.lean
        └── MainTheorem.lean
```

## Building the Paper

```bash
cd Paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## Verifying the Lean 4 Formalization

All 9 Lean 4 modules (2,750 lines across 10 files, 50 headline theorems) compile cleanly under Lean `v4.33.1` + Mathlib with 0 errors, 0 warnings, 0 `sorry`, and only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). See [`Lean/verification.log`](Lean/verification.log) for the full transcript, or rebuild locally via:

```bash
cd Lean
lake build
```
