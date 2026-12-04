# Lean 4 Formalization of `Prime-MTM`

This directory contains the Lean 4 (`v4.33.1`, Mathlib) formalization of the **core mathematical, algebraic, combinatorial, number-theoretic, potential-function, and asymptotic-assembly lemmas** accompanying [`../Paper/main.tex`](../Paper/main.tex).

## Verification Summary

- **Toolchain**: `leanprover/lean4:v4.33.1` with Mathlib
- **Source size**: 2,903 lines across 9 modules (`PrimeMTM/*.lean`) and root file `PrimeMTM.lean`
- **Build status**: `lake build` succeeds cleanly (0 errors, 0 warnings)
- **Trust audit**: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `unsafe`, 0 `implemented_by`, 0 `native_decide`
- **Axioms**: Every one of the 56 headline theorems depends solely on standard Lean axioms (`[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`)
- **Full transcript**: see [`verification.log`](verification.log)

## Module Map to `main.tex`

| Lean Module | Paper Reference (`main.tex`) | Formalized Headline Theorems |
|---|---|---|
| [`PrimeMTM/Moduli.lean`](PrimeMTM/Moduli.lean) | Section 3.2–3.3 (Lemma 1 & Lemma 2, squarefree moduli $W_1 \mid W_2 \mid W_3$ & binomial bound) | `card_squares_zmod_odd_prime`, `exists_block_modulus_W1`, `exists_decoupled_verification_modulus`, `choose_add_sub_one_le_pow` |
| [`PrimeMTM/DivisorMoments.lean`](PrimeMTM/DivisorMoments.lean) | Section 3.3 (Lemmas 4–5, divisor submultiplicativity, unit uniqueness for $H_1, H_2, H_3$, and $\sum_{m \le X} \tau(m)^2 \le X(\log X + 1)^3$) | `tau_mul_le_mul_tau`, `h1_first_quadrant_unit_unique`, `h2_pos_unit_unique`, `h3_unit_ratio_mem_interval`, `h3_unit_ratio_no_nontrivial_power`, `sum_tau_sq_le` |
| [`PrimeMTM/BostanSchost.lean`](PrimeMTM/BostanSchost.lean) | Section 4.1 (Lemma 7, Bostan–Schost geometric-progression evaluation & interpolation) | `bluestein_exponent_identity`, `bluestein_pow_identity`, `barycentric_prod_identity`, `q_binomial_functional_eq`, `q_binomial_recurrence`, `q_binomial_denom_ne_zero` |
| [`PrimeMTM/CarryDetection.lean`](PrimeMTM/CarryDetection.lean) | Section 4.1–4.2 (Lemma 6 & Lemma 8, exact base-$2^b$ digit-sum carry detection & Kronecker coefficient bound with slice width $B_3$) | `base_carry_sum_identity`, `exact_base_carry_detection`, `kronecker_K_coeff_bound` |
| [`PrimeMTM/BlockConvolution.lean`](PrimeMTM/BlockConvolution.lean) | Section 4.3 (Lemma 9 & Proposition 1, Eqs. (4.13)–(4.14), $\mathbb{F}_2$ Kronecker packing, horizontal compression, $H_3$ dyadic block transforms & two-pass disjointness) | `kronecker_f2_mul_slice`, `horizontal_compressed_identity`, `h3_dyadic_shift_identity`, `h3_block_transform_identity`, `h3_dyadic_block_index_shift`, `h3_two_pass_intervals_disjoint`, `h3_stage2_slice_packing` |
| [`PrimeMTM/LegendreSieve.lean`](PrimeMTM/LegendreSieve.lean) | Section 5 (Eq. (5.2) & Theorem 5, Legendre exact prime-counting identity) | `legendre_sieve_identity` |
| [`PrimeMTM/SyndromeDecoding.lean`](PrimeMTM/SyndromeDecoding.lean) | Section 3.2, Section 6.1 (Lemma 10), & Section 6.3 (Eq. (6.6), $\mathbb{F}_{2^{R_2}}$ syndrome injectivity, error-locator coprimality, and one-sided weight certification) | `odd_le_two_pow_R2_sub_one`, `syndrome_inj_on_low_weight`, `error_locator_coprime`, `one_sided_weight_certification` |
| [`PrimeMTM/AmortizedElimination.lean`](PrimeMTM/AmortizedElimination.lean) | Section 6.2–6.3 (Eq. (6.1), Lemma 11, Proposition 2, & Theorems 1–2: odd-square uniqueness, Jensen gap-stream / double-Jensen bounds, geometric epochs, amortized borrow potential bounds, exact gap counter, odd reciprocal square bound, recursive tuple count & stack-space series) | `odd_square_prime_unique`, `t_mul_log_strictMono`, `jensen_gap_stream_bound`, `double_jensen_runs_bound`, `dyadic_r_div_two_pow_lt_two`, `geometric_epoch_sum_le`, `amortized_borrow_case1_bound`, `amortized_borrow_case2_bound`, `gap_counter_exact`, `odd_recip_sq_sum_le`, `recursive_tuple_count_bound`, `recursion_stack_space_sum_le` |
| [`PrimeMTM/MainTheorem.lean`](PrimeMTM/MainTheorem.lean) | Section 2 (Theorems 1–2 & Remark 1), Section 3, Section 4.3 (Proposition 1), & Section 6.3 (`K_max`): abstract asymptotic cost assembly (`T_conv`, `T_out`, `T_aux`), power-saving absorption at $\kappa = 2^{-182}$, $4223103985/2^{46}$, and $0.00363005817$, sublinear space & gap-output profiles, $o(N / \log N)$ space & tradeoff profiles, `K_max` Stage 2 vanishing, single-exponent overflow margin, and integer log approximant | `power_saving_dominates_log2_pow`, `theorem_linear_prime_enumeration`, `theorem_linear_openai_kappa`, `theorem_linear_platypii_kappa`, `theorem_linear_crocswap_kappa`, `segmented_space_isLittleO_linear`, `gap_output_time_isLittleO_linear`, `stage2_dominates_power_saving`, `overflow_exponent_margin`, `log2_integer_upper_approx`, `sub_prime_count_space_isLittleO`, `tradeoff_time_space_profiles`, `Kmax_stage2_vanishes` |

## Verification Scope

### What is verified in Lean 4
- All 56 mathematical, algebraic, combinatorial, number-theoretic, potential-function, and asymptotic lemmas listed in the table above, checked with 0 `sorry` and only standard Lean axioms.
- In particular, `MainTheorem.lean` verifies the **abstract asymptotic cost reductions and parameter margins**: given abstract stage-cost functions `T_conv`, `T_out`, `T_aux` satisfying the asymptotic bounds derived in the paper, it proves their sum is $O(N)$ for any fixed saving exponent $\kappa > 0$ (and instantiates this at OpenAI's $\kappa = 2^{-182}$ and the values in Remark 1), proves the space and gap-output profiles are $o(N)$, and proves the Stage 2 dominance and overflow exponent margin.

### What is NOT formalized in Lean 4
- **No Turing machine model or machine construction:** This repository does not import or define a formal Turing machine model (such as Mathlib's `Turing.TM2` / `TM2ComputableInTime`), does not construct an explicit multitape Turing machine, and does not formally verify tape layouts, head movements, step/space semantics, or end-to-end algorithmic correctness of the full prime-enumeration machine.
- **No re-formalization of cited external theorems:** External analytic and complexity results cited by the paper—including OpenAI's sub-$n\log n$ integer multiplication bound (independently formalized in Lean 4 by `platypii/integer-mult-bounds-lean`), AKS primality testing, Selberg's sieve, Shoup's irreducible polynomial construction, and the prime number theorem—are not proved here.
- Establishing that each concrete tape-level subroutine satisfies the asymptotic time/space bounds fed into `MainTheorem.lean` remains part of the human-written proof in [`../Paper/main.tex`](../Paper/main.tex).

## Reproducing the Verification

```bash
cd Lean
lake build
```
