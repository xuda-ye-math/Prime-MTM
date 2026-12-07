# `Lean-Math`: the mathematical lemmas of `Prime-MTM` in Lean 4

This folder contains the Lean 4 library `PrimeMTM`: the algebraic, combinatorial, number-theoretic, potential-function and asymptotic lemmas of [`../Paper/main.tex`](../Paper/main.tex). It contains no Turing machine. The verification of Theorems 1 and 2 on Mathlib's `Turing.FinTM2` is in [`../Lean-FinTM2/`](../Lean-FinTM2/), which uses this library as a dependency.

## Verification summary

| Item | Value |
| :--- | :--- |
| Toolchain | `leanprover/lean4:v4.34.1`, Mathlib `v4.34.1` |
| Source | 2,942 lines: 9 modules `PrimeMTM/*.lean`, the audit file `PrimeMTM/AxiomAudit.lean` and the root file `PrimeMTM.lean` |
| Build | `lake build` passes from an empty build folder: 2026-12-06, 20 s, peak memory 3,844 MiB, 267 declarations checked; log [`logs/FullBuild.log`](logs/FullBuild.log) |
| Axioms | every declaration of the library depends only on `propext`, `Classical.choice`, `Quot.sound`; [`PrimeMTM/AxiomAudit.lean`](PrimeMTM/AxiomAudit.lean) checks this during the build and fails the build otherwise |

## Module map to `main.tex`

| Lean module | Paper reference | Headline theorems |
| :--- | :--- | :--- |
| [`PrimeMTM/Moduli.lean`](PrimeMTM/Moduli.lean) | Section 3.2–3.3: squarefree moduli $W_1 \mid W_2 \mid W_3$ and a binomial bound | `card_squares_zmod_odd_prime`, `exists_block_modulus_W1`, `exists_decoupled_verification_modulus`, `choose_add_sub_one_le_pow` |
| [`PrimeMTM/DivisorMoments.lean`](PrimeMTM/DivisorMoments.lean) | Section 3.3: divisor submultiplicativity, unit uniqueness for $H_1, H_2, H_3$, and $\sum_{m \le X} \tau(m)^2 \le X(\log X + 1)^3$ | `tau_mul_le_mul_tau`, `h1_first_quadrant_unit_unique`, `h2_pos_unit_unique`, `h3_unit_ratio_mem_interval`, `h3_unit_ratio_no_nontrivial_power`, `sum_tau_sq_le` |
| [`PrimeMTM/BostanSchost.lean`](PrimeMTM/BostanSchost.lean) | Section 4.1: Bostan–Schost geometric-progression evaluation and interpolation | `bluestein_exponent_identity`, `bluestein_pow_identity`, `barycentric_prod_identity`, `q_binomial_functional_eq`, `q_binomial_recurrence`, `q_binomial_denom_ne_zero` |
| [`PrimeMTM/CarryDetection.lean`](PrimeMTM/CarryDetection.lean) | Section 4.1–4.2: exact base-$2^b$ digit-sum carry detection and the Kronecker coefficient bound with slice width $B_3$ | `base_carry_sum_identity`, `exact_base_carry_detection`, `kronecker_K_coeff_bound` |
| [`PrimeMTM/BlockConvolution.lean`](PrimeMTM/BlockConvolution.lean) | Section 4.3: $\mathbb{F}_2$ Kronecker packing, horizontal compression, $H_3$ dyadic block transforms and two-pass disjointness | `kronecker_f2_mul_slice`, `horizontal_compressed_identity`, `h3_dyadic_shift_identity`, `h3_block_transform_identity`, `h3_dyadic_block_index_shift`, `h3_two_pass_intervals_disjoint`, `h3_stage2_slice_packing` |
| [`PrimeMTM/LegendreSieve.lean`](PrimeMTM/LegendreSieve.lean) | Section 5: the Legendre exact prime-counting identity | `legendre_sieve_identity` |
| [`PrimeMTM/SyndromeDecoding.lean`](PrimeMTM/SyndromeDecoding.lean) | Sections 3.2, 6.1 and 6.3: $\mathbb{F}_{2^{R_2}}$ syndrome injectivity, error-locator coprimality, one-sided weight certification | `odd_le_two_pow_R2_sub_one`, `syndrome_inj_on_low_weight`, `error_locator_coprime`, `one_sided_weight_certification` |
| [`PrimeMTM/AmortizedElimination.lean`](PrimeMTM/AmortizedElimination.lean) | Sections 6.2–6.3: odd-square uniqueness, Jensen gap-stream bounds, geometric epochs, amortized borrow potential, exact gap counter, odd reciprocal square bound, recursive tuple count and stack-space series | `odd_square_prime_unique`, `t_mul_log_strictMono`, `jensen_gap_stream_bound`, `double_jensen_runs_bound`, `dyadic_r_div_two_pow_lt_two`, `geometric_epoch_sum_le`, `amortized_borrow_case1_bound`, `amortized_borrow_case2_bound`, `gap_counter_exact`, `odd_recip_sq_sum_le`, `recursive_tuple_count_bound`, `recursion_stack_space_sum_le` |
| [`PrimeMTM/MainTheorem.lean`](PrimeMTM/MainTheorem.lean) | Sections 2, 3, 4.3 and 6.3: abstract asymptotic cost assembly, power-saving absorption at $\kappa = 2^{-182}$, $4223103985/2^{46}$ and $0.00363005817$, space and gap-output profiles, overflow margin, integer log approximant | `power_saving_dominates_log2_pow`, `theorem_linear_prime_enumeration`, `theorem_linear_openai_kappa`, `theorem_linear_platypii_kappa`, `theorem_linear_crocswap_kappa`, `segmented_space_isLittleO_linear`, `gap_output_time_isLittleO_linear`, `stage2_dominates_power_saving`, `overflow_exponent_margin`, `log2_integer_upper_approx`, `sub_prime_count_space_isLittleO`, `Kmax_stage2_vanishes` |

## Scope

**Verified here.** The lemmas of the table above. `MainTheorem.lean` verifies the abstract cost assembly: given stage-cost functions that satisfy the bounds derived in the paper, their sum is $O(N)$ for every fixed saving exponent $\kappa > 0$, the space and gap-output profiles are $o(N)$, and the parameter margins hold.

**Not verified here.** No Turing machine is defined or constructed in this folder, and the external theorems cited by the paper are not proved here. Both are done in [`../Lean-FinTM2/`](../Lean-FinTM2/): it constructs the machines on Mathlib's `Turing.FinTM2`, proves the number-theoretic inputs, and imports the sub-$n \log n$ multiplier of [`platypii/integer-mult-bounds-lean`](https://github.com/platypii/integer-mult-bounds-lean).

## Reproducing the verification

The build, with the memory capped at 48 GB:

```bash
systemd-run --user --scope -p MemoryMax=48G -- lake --no-ansi build
```

A plain `lake build` also works. The build compiles the nine modules and then `PrimeMTM/AxiomAudit.lean`, which checks the axioms of every declaration of the library, so a successful build is also a successful axiom check.

The log [`logs/FullBuild.log`](logs/FullBuild.log) records this command run from an empty build folder, with a timestamp on every line: the toolchain and the pinned dependencies, the build output with the audit messages, the peak memory, the SHA-256 checksum of every source file, and a final `RESULT:` line.
