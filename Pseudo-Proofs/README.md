# Deterministic Enumeration of Primes in Linear Bit Time on Multitape Turing Machines — Pseudo Proofs

This directory contains a complete, self-contained, modular **[Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) (PP)** exposition of the main results of *Deterministic Enumeration of Primes in Linear Bit Time on Multitape Turing Machines*:

1. **Optimal linear-time binary prime enumeration** ([linear_enumeration](main_theorems.md#main_theorems::thm::linear_enumeration)): there exists a deterministic multitape Turing machine (MTM) that, given $N \geqslant 2$ in binary, enumerates all primes $p \leqslant N$ in ascending binary order with worst-case cost

   $$
   \text{time } \Theta(N) \text{ bit operations}, \qquad
   \text{space } O\left(\frac{N}{\log N} \exp\left(-\bigl(\log 2 - o(1)\bigr) \frac{\log\log N}{\log\log\log N}\right)\right) \text{ bits.}
   $$

   The time matches the $\Omega(N)$ output-size lower bound ([output_lower_bound](mtm_model.md#mtm_model::prop::output_lower_bound)).
2. **Strictly sublinear gap-encoded prime enumeration** ([gap_sublinear](main_theorems.md#main_theorems::thm::gap_sublinear)): there exists a deterministic MTM that, given $N \geqslant 2$ in binary, outputs the ascending gap-encoded prime stream $(2, p_2 - p_1, p_3 - p_2, \dotsc)$ for all primes $p_1 = 2 < p_2 < \dotsb \leqslant N$ with worst-case cost

   $$
   \text{time } O\left(N \exp\left(-\bigl(\log 2 - o(1)\bigr) \frac{\log\log N}{\log\log\log N}\right)\right) \text{ bit operations}, \qquad
   \text{space } O\left(\frac{N \log\log N}{\log N}\right) \text{ bits.}
   $$
3. **Optimal word-RAM corollary** ([word_ram_optimal](main_theorems.md#main_theorems::cor::word_ram_optimal)): Four Russians block-table simulation yields deterministic $\Theta(N / \log N)$ word-RAM prime enumeration.

Every mathematical concept, parameter, modulus, finite field, generating function, and algorithm state is isolated into explicit `def::` / `as::` anchors with complete `<<` definition-dependency lists across a strictly acyclic 8-module DAG (plus `references.md` and five embedded diagrams in `figures/`).

## Dependency Graph

```mermaid
flowchart TD
    mtm["mtm_model.md"]
    mod["moduli_syndrome.md"]
    nt["nt_bounds.md"]
    fc["field_carry.md"]
    conv["compressed_conv.md"]
    cnt["batch_counting.md"]
    dec["decoding_elim.md"]
    main["main_theorems.md"]

    mtm --> mod
    mtm --> nt
    mod --> nt
    mtm --> fc
    mod --> fc
    mtm --> conv
    mod --> conv
    nt --> conv
    fc --> conv
    mtm --> cnt
    mod --> cnt
    mtm --> dec
    mod --> dec
    mtm --> main
    mod --> main
    nt --> main
    fc --> main
    conv --> main
    cnt --> main
    dec --> main
```

## File Overview

| File | Role & Key Items |
| :--- | :--- |
| [references.md](references.md) | Bibliographic entries with pinpoint theorem and section locations (`ref::Agrawal_Kayal_Saxena_2004`, `ref::Harvey_2026`, `ref::OpenAI_2026`, `ref::Montgomery_Vaughan_2007`, etc.). |
| [mtm_model.md](mtm_model.md) | Deterministic MTM model (with `fig0_mtm.png`), binary/gap output formats, integer iterated-logarithm approximants, tape subroutines, Harvey's quadratic-form identity, and sub-$M \log M$ multiplication: `def::mtm`, `def::output_formats`, `prop::output_lower_bound`, `def::iterated_logs`, `prop::approx_logs`, `def::tape_subroutines`, `def::harvey_forms`, `def::odd_square_prime`, `as::harvey_identity`, `prop::higher_power_count`, `as::sub_nlogn_mul`. |
| [moduli_syndrome.md](moduli_syndrome.md) | Nested squarefree odd moduli $W_1 \mid W_2 \mid W_3$, quadratic-residue density $\rho$, segment/block hierarchy (with `fig1_hierarchy.png`), binary field $F \cong \mathbb{F}_{2^{R_2}}$, and linear syndrome map $\Phi$: `def::primorial_W3`, `def::quad_residue_count`, `lem::rho_W3_bound`, `def::moduli_W1_W2`, `lem::moduli_construction`, `def::encoding_params`, `def::segments_blocks`, `def::binary_field_F`, `def::syndrome_map`, `lem::syndrome_eval`. |
| [nt_bounds.md](nt_bounds.md) | Selberg sieve short-interval prime crowding, AKS repair cost for crowded blocks, class-number-$1$ quadratic-form multiplicity bounds, and divisor second moment: `def::crowded_block`, `lem::prime_crowding`, `lem::crowded_aks`, `def::divisor_function`, `lem::rep_multiplicity`, `lem::tau_second_moment`. |
| [field_carry.md](field_carry.md) | Quartic extension $K \cong \mathbb{F}_{p_0^4}$, Kronecker polynomial multiplication, Bluestein/Bostan–Schost geometric transforms, exact base-$2^b$ digit-sum carry detection, and $K[Y]$ column packing: `def::quartic_field_K`, `lem::K_poly_mul`, `lem::geometric_transform`, `def::base_2b_packing`, `lem::carry_detection`, `def::K_packing_map`. |
| [compressed_conv.md](compressed_conv.md) | Four-stage compressed convolution pipeline (with `fig2_conv_carry.png`), segment-level odd square-prime evaluation with dyadic $H_3$ geometry (with `fig3_h3_geometry.png`), and general aligned-interval Fourier-space accumulation: `def::shifted_convolution`, `def::compressed_tape`, `lem::single_conv`, `def::h3_dyadic_blocks`, `prop::compressed_A`, `prop::interval_A`. |
| [batch_counting.md](batch_counting.md) | Log-approximant sieve, Newton exponential, two-prime CRT lift, and Dirichlet-hyperbola local corrections for batch prime counting at spacing $W_2$: `def::counting_params`, `def::legendre_sifted`, `def::log_approx_series`, `lem::log_approx_agreement`, `thm::batch_prime_counting`. |
| [decoding_elim.md](decoding_elim.md) | Table-free Berlekamp–Massey and Frobenius trace-splitting BCH decoder, amortized LSB-first stripped countdown registers, potential-amortized gap-stream merging, and dyadic-band odd-square elimination: `def::syndrome_decoder`, `lem::table_free_decode`, `def::gap_stream`, `lem::lsb_countdown`, `lem::gap_merge`, `def::dyadic_bands`, `prop::amortized_elim`. |
| [main_theorems.md](main_theorems.md) | Verification-block count certification, sublinear gap-encoded enumeration, self-recursive odd-square elimination $\mathsf{Rec}(X, L, M)$ (with `fig4_recursive_elim.png`), optimal linear-time binary prime enumeration, and word-RAM corollary: `lem::block_certification`, `thm::gap_sublinear`, `def::recursive_params`, `def::recursive_elim`, `thm::linear_enumeration`, `cor::word_ram_optimal`. |

## Reading Order

1. [mtm_model.md](mtm_model.md) (and [references.md](references.md) as needed)
2. [moduli_syndrome.md](moduli_syndrome.md)
3. [nt_bounds.md](nt_bounds.md), [field_carry.md](field_carry.md), [batch_counting.md](batch_counting.md), and [decoding_elim.md](decoding_elim.md) (mutually independent)
4. [compressed_conv.md](compressed_conv.md)
5. [main_theorems.md](main_theorems.md)
