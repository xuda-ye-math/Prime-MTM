---
namespace: main_theorems
imports:
  - mtm_model.md
  - moduli_syndrome.md
  - nt_bounds.md
  - field_carry.md
  - compressed_conv.md
  - batch_counting.md
  - decoding_elim.md
---

# Main Theorems: Sublinear Gap Enumeration and Linear-Time Binary Prime Enumeration

This final module assembles all prior components to prove: (1) strictly sublinear bit time for gap-encoded prime enumeration in $O(N \log\log N / \log N)$ bits of working space, (2) optimal $\Theta(N)$ bit time and $o(N / \log N)$ working space for ascending binary prime enumeration via self-recursive odd-square elimination, and (3) optimal deterministic $\Theta(N / \log N)$ word-RAM prime enumeration via block-table simulation.

---

<a id="main_theorems::lem::block_certification"></a>`lem::block_certification` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::output_formats](mtm_model.md#mtm_model::def::output_formats), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [moduli_syndrome::def::segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks), [moduli_syndrome::def::syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map), [decoding_elim::def::syndrome_decoder](decoding_elim.md#decoding_elim::def::syndrome_decoder)

**Lemma (Exact Verification-Block Count Certification).**
Let $\mathcal{B}_j = [j W_2, (j + 1) W_2)$<sup>[segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks)</sup> be a verification block on which the compressed tape holds the exact prime-indicator syndromes<sup>[syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map)</sup> of every $W_1$-subblock $i \in \{0, \dotsc, W_2 / W_1 - 1\}$. Applying the table-free decoder $\mathcal{D}$ of [table_free_decode](decoding_elim.md#decoding_elim::lem::table_free_decode) to every nonzero $W_1$-subblock produces a candidate list $\mathcal{C}_j$ satisfying
$$
|\mathcal{C}_j| \leqslant \pi\bigl((j + 1) W_2 - 1\bigr) - \pi(j W_2 - 1),
$$
with equality if and only if every $W_1$-subblock in $\mathcal{B}_j$ contains at most $R_3$ primes, in which case $\mathcal{C}_j$ is the exact sorted list of primes in $\mathcal{B}_j$. Consequently, discarding $\mathcal{C}_j$ and rebuilding $\mathcal{B}_j$ via AKS<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup> whenever this inequality is strict certifies the exact prime list of $\mathcal{B}_j$ deterministically.

**Proof.**
Let $\pi_i$ denote the true number of primes in the $i$-th $W_1$-subblock of $\mathcal{B}_j$ ($0 \leqslant i < W_2 / W_1$), so that
$$
\sum_{i = 0}^{W_2 / W_1 - 1} \pi_i = \pi\bigl((j + 1) W_2 - 1\bigr) - \pi(j W_2 - 1).
$$
By part 1 of [table_free_decode](decoding_elim.md#decoding_elim::lem::table_free_decode), every subblock with $\pi_i \leqslant R_3$ returns its exact $\pi_i$ primes; by part 2 of [table_free_decode](decoding_elim.md#decoding_elim::lem::table_free_decode), every crowded subblock with $\pi_i > R_3$ returns at most $R_3 < \pi_i$ positions. Summing over $i$ yields $|\mathcal{C}_j| \leqslant \sum_{i = 0}^{W_2 / W_1 - 1} \pi_i$, with equality if and only if no subblock has $\pi_i > R_3$, which guarantees that every subblock was decoded exactly. $\blacksquare$

---

<a id="main_theorems::thm::gap_sublinear"></a>`thm::gap_sublinear` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::output_formats](mtm_model.md#mtm_model::def::output_formats), [mtm_model::as::harvey_identity](mtm_model.md#mtm_model::as::harvey_identity), [mtm_model::as::sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul)

**Theorem (Sublinear Gap-Encoded Prime Enumeration).**
There exists a deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> that, given $N \geqslant 2$ in binary, outputs the ascending gap-encoded prime stream<sup>[output_formats](mtm_model.md#mtm_model::def::output_formats)</sup> $(2, p_2 - p_1, p_3 - p_2, \dotsc)$ for all primes $p_1 = 2 < p_2 < \dotsb \leqslant N$ with worst-case cost
$$
\text{time } O\!\left(N \exp\!\left(-\bigl(\log 2 - o(1)\bigr) \frac{\log\log N}{\log\log\log N}\right)\right) \text{ bit operations}, \qquad
\text{space } O\!\left(\frac{N \log\log N}{\log N}\right) \text{ bits.}
$$

**Proof.**

1. **Global setup, boundary counts, and higher-power triples.**
   Construct $W_1, W_2, W_3$, the encoding parameters<sup>[encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)</sup>, the binary field $F \cong \mathbb{F}_{2^{R_2}}$<sup>[binary_field_F](moduli_syndrome.md#moduli_syndrome::def::binary_field_F)</sup>, and $(p_0, K, q)$ via [moduli_construction](moduli_syndrome.md#moduli_syndrome::lem::moduli_construction) and part 1 of [K_poly_mul](field_carry.md#field_carry::lem::K_poly_mul) in $n^{1/3 + o(1)}$ bit operations and space. Compute all boundary counts $\pi(j W_2 - 1)$ ($1 \leqslant j \leqslant n / W_2$) via [batch_prime_counting](batch_counting.md#batch_counting::thm::batch_prime_counting) in $O(N / N_1^2)$ bit operations and space. Generate and merge-sort all $O(\sqrt{n} N_2)$ higher-power triples<sup>[higher_power_count](mtm_model.md#mtm_model::prop::higher_power_count)</sup> with $m^2 p^\nu < n$ once in $O(\sqrt{n} N_1^2 N_2)$ bit operations and $O(\sqrt{n} N_1 N_2)$ bits of space.

2. **Segment evaluation and geometric-epoch elimination.**
   Process the $R_1 = \lceil N_2 \rceil$ disjoint segments $\mathcal{S}_s$<sup>[segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks)</sup> in ascending order of $s$, invoking [compressed_A](compressed_conv.md#compressed_conv::prop::compressed_A) to obtain $\mathcal{T}_s$ and $\mathcal{F}_s$ and discarding them before advancing to $\mathcal{S}_{s + 1}$. By part 3 of [compressed_A](compressed_conv.md#compressed_conv::prop::compressed_A), total convolution time satisfies the claimed sublinear bound in $O(N N_2 / N_1)$ bits of space.

   - **Initial segment $\mathcal{S}_0$ via geometric epochs.**
     Enumerate all primes below $n_0$<sup>[dyadic_bands](decoding_elim.md#decoding_elim::def::dyadic_bands)</sup> via a merge-based segmented sieve in $N^{3/5 + o(1)}$ bit operations and $N^{3/10 + o(1)}$ bits of space, recording them on $\mathcal{P}$<sup>[gap_stream](decoding_elim.md#decoding_elim::def::gap_stream)</sup>. Partition $[n_0, L_1)$ into geometric epochs $\mathcal{I}_t := [X_t, X_{t + 1})$ starting at $X_0 := n_0$, setting $X_{t + 1} := L_1$ if $L_1 \leqslant 5 X_t$ and $X_{t + 1} := 4 X_t$ otherwise.

     Every epoch has $W_3$-aligned endpoints and satisfies $X_t / N_1 \leqslant X_{t + 1} - X_t < 8 X_t$ and $X_{t + 1} \leqslant 5 X_t < 9 X_t$. Since every odd $a \geqslant 3$ obeys $a^2 \geqslant 9$, every nontrivial odd square multiple $a^2 p \in \mathcal{I}_t$ has $p < X_{t + 1} / 9 < X_t$, so [amortized_elim](decoding_elim.md#decoding_elim::prop::amortized_elim) with $A_0 = 3$ applies sequentially to every epoch.

   - **Subsequent segments $\mathcal{S}_s$ ($s \geqslant 1$).**
     Every nontrivial odd square multiple $a^2 p \in \mathcal{S}_s$ satisfies $p < (s + 1) L_1 / 9 < s L_1$, so all required primes already reside on $\mathcal{P}$. Applying [amortized_elim](decoding_elim.md#decoding_elim::prop::amortized_elim) with $A_0 = 3$, $X = s L_1$, and $\Delta = L_1 \geqslant X / N_1$ across all $R_1$ segments takes $O(N N_2^3 / N_1)$ bit operations and $O(N N_2 / N_1)$ bits of space.

3. **Decoding, count certification, and AKS repair.**
   After elimination on each epoch of $\mathcal{S}_0$ or each segment $\mathcal{S}_s$, scan the verification blocks $\mathcal{B}_j \subset [n_0, n)$ in ascending order alongside $\mathcal{F}_s$ and the boundary-count tape. If $j \in \mathcal{F}_s$, find all primes in $\mathcal{B}_j$ via AKS; otherwise decode every nonzero $W_1$-subblock using $\mathcal{D}$ from [table_free_decode](decoding_elim.md#decoding_elim::lem::table_free_decode).

   On every $j \notin \mathcal{F}_s$, part 1 of [compressed_A](compressed_conv.md#compressed_conv::prop::compressed_A) and [amortized_elim](decoding_elim.md#decoding_elim::prop::amortized_elim) guarantee that $\mathcal{T}_s$ holds the exact prime-indicator syndromes on $\mathcal{B}_j$, so [block_certification](#main_theorems::lem::block_certification) certifies the exact prime list of $\mathcal{B}_j$ (rebuilding via AKS only on crowded blocks). All decoding calls cost $O((N / N_1) R_2^4 R_3^2) = O(N N_2^6 / N_1)$ bit operations, and all AKS repairs on crowded and overflow blocks cost $o(N / N_1^2)$ bit operations by part 2 of [crowded_aks](nt_bounds.md#nt_bounds::lem::crowded_aks) and part 2 of [compressed_A](compressed_conv.md#compressed_conv::prop::compressed_A).

4. **Gap emission and exact halting at $N$.**
   Emit primes below $n_0$ directly in gap-encoded form. With $p'$ the largest prime below $n_0$, initialize an LSB-first stripped counter $\ell := n_0 / W_1 - \lfloor p' / W_1 \rfloor$, previous offset $u_0 := p' \bmod W_1$, and countdown register $D_1 := N - p'$.

   Scanning each certified $W_1$-subblock in ascending order, at every prime with offset $u \in [0, W_1)$ compute the stripped gap $\delta := \ell W_1 + u - u_0$ (of bit length $b_\delta$) in $O(R_2 (\log(\ell + 2) + 1))$ bit operations and subtract $\delta$ from $D_1$ in amortized $O(b_\delta + 1)$ bit operations via part 1 of [lsb_countdown](decoding_elim.md#decoding_elim::lem::lsb_countdown).

   Halt immediately without emitting if $\delta > D_1$; otherwise append $\delta$ to both $\mathcal{P}$ and the output tape, halt if $D_1 = 0$, and else reset $\ell \leftarrow 0$ and $u_0 \leftarrow u$. Increment $\ell$ after each $W_1$-subblock. By [gap_stream](decoding_elim.md#decoding_elim::def::gap_stream), gap emission takes $O(N N_2^2 / N_1)$ bit operations, so total bit time is governed by Stage 2 of [compressed_A](compressed_conv.md#compressed_conv::prop::compressed_A) within $O(N N_2 / N_1)$ bits of working space. $\blacksquare$

---

<a id="main_theorems::def::recursive_params"></a>`def::recursive_params` << [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [moduli_syndrome::def::primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [moduli_syndrome::def::quad_residue_count](moduli_syndrome.md#moduli_syndrome::def::quad_residue_count), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)

**Definition (Recursive Segment Count $K_0$, Segment Length $L_0$, and Index Tree $\mathcal{U}_{K_0}$).**
Define the recursive segment count $K_0$, aligned segment length $L_0$, and recursive aligned bound $n'$ by
$$
K_0 := \left\lfloor \frac{W_1}{\rho(W_1) R_1^6} \right\rfloor = \exp\!\left(\bigl(\log 2 - o(1)\bigr) \frac{N_2}{N_3}\right), \qquad
L_0 := 2 B_2 W_3 \left\lceil \frac{N + 1}{2 K_0 B_2 W_3} \right\rceil, \qquad
n' := K_0 L_0,
$$
so that $2 B_2 W_3 \mid n' = (1 + o(1)) N$ and $2 L_0 = \Theta(N / K_0) > n_0 > \sqrt{n'}$, partitioning $[0, n')$ into $K_0$ segments $[s L_0, (s + 1) L_0)$ ($0 \leqslant s < K_0$). For any odd integer $M < \sqrt{K_0}$, set the multiplier split threshold
$$
A_M := \max\!\left(3,\; \left\lceil \frac{\sqrt{K_0}}{M} \right\rceil\right).
$$
Let $\mathcal{U}_{K_0}$ denote the set of all tuples $(a_1, \dotsc, a_d)$ of odd integers $a_i \geqslant 3$ ($d \geqslant 0$) satisfying $a_1 \dotsm a_d < \sqrt{K_0}$.

---

<a id="main_theorems::def::recursive_elim"></a>`def::recursive_elim` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [mtm_model::def::odd_square_prime](mtm_model.md#mtm_model::def::odd_square_prime), [moduli_syndrome::def::primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [compressed_conv::def::compressed_tape](compressed_conv.md#compressed_conv::def::compressed_tape), [decoding_elim::def::gap_stream](decoding_elim.md#decoding_elim::def::gap_stream), [def::recursive_params](#main_theorems::def::recursive_params)

**Definition (Self-Recursive Procedure $\mathsf{Rec}(X, L, M)$ and Interval Invariant).**
Instantiate the preceding modules with the recursive aligned bound $n' = K_0 L_0$<sup>[recursive_params](#main_theorems::def::recursive_params)</sup> in place of $n = R_1 L_1$, and suppose a gap-encoded *base prime tape* holds all primes $p \leqslant 2 L_0$, alongside precomputed boundary counts $\pi(j W_2 - 1)$ ($1 \leqslant j \leqslant n' / W_2$) and pre-sorted higher-power triples below $n'$. For any $2 B_2 W_3$-aligned interval $\mathcal{I} = [X, X + L) \subset [2 L_0, n')$ and odd integer $M < \sqrt{K_0}$ obeying the *interval invariant*
$$
\frac{X}{L} < K_0, \qquad
\frac{L_0}{M^2} \leqslant L \leqslant \frac{2 L_0}{M^2}, \qquad
X + L \leqslant \frac{2 n'}{M^2},
$$
define the deterministic recursive procedure $\mathsf{Rec}(X, L, M)$ outputting the gap-encoded primes in $\mathcal{I}$ as follows:

1. evaluate the compressed syndrome tape and overflow list for $\mathcal{I}$ via [interval_A](compressed_conv.md#compressed_conv::prop::interval_A);
2. eliminate all odd multipliers $a \geqslant A_M$ in one call to [amortized_elim](decoding_elim.md#decoding_elim::prop::amortized_elim) with $A_0 = A_M$ over the base prime tape;
3. for each odd $a \in [3, A_M)$ sequentially, cover $[X / a^2, (X + L) / a^2)$ by the minimal $2 B_2 W_3$-aligned interval $\mathcal{I}_a = [X_a, X_a + L_a)$: if $X_a + L_a \leqslant 2 L_0$, read the primes from the base prime tape; otherwise invoke $\mathsf{Rec}(X_a, L_a, M a)$ recursively; clip the resulting gap stream to $[X / a^2, (X + L) / a^2)$, scale gaps by $a^2$, and push nonempty runs onto an online rank-ordered merge stack via [gap_merge](decoding_elim.md#decoding_elim::lem::gap_merge);
4. XOR the merged stream into the syndrome tape of $\mathcal{I}$, then decode and certify every $W_2$-block in $\mathcal{I}$ via [table_free_decode](decoding_elim.md#decoding_elim::lem::table_free_decode), [block_certification](#main_theorems::lem::block_certification), and AKS (rebuilding overflow blocks in $\mathcal{F}_{\mathcal{I}}$ and any block failing count certification).

<p align="center">
  <img src="figures/fig4_recursive_elim.png" alt="Self-recursive odd-square elimination and contiguous stack-tape space" width="1200" />
</p>

<div align="center">

<small><em>Self-recursive odd-square elimination $\mathsf{Rec}(X, L, M)$: partition of $[0, K_0 L_0)$ into the base prime tape $[0, 2 L_0)$ and segments $[s L_0, (s + 1) L_0)$ ($2 \leqslant s < K_0$), dichotomy between large multipliers $a \geqslant A_M$ and non-straddling small multipliers $a \in [3, A_M)$, and exponentially shrinking contiguous stack-tape working space.</em></small>

</div>

---

<a id="main_theorems::thm::linear_enumeration"></a>`thm::linear_enumeration` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::output_formats](mtm_model.md#mtm_model::def::output_formats), [mtm_model::as::harvey_identity](mtm_model.md#mtm_model::as::harvey_identity), [mtm_model::as::sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul)

**Theorem (Optimal Linear-Time, Sublinear-Space Deterministic Prime Enumeration).**
There exists a deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> that, given $N \geqslant 2$ in binary, enumerates all primes $p \leqslant N$ in ascending binary order<sup>[output_formats](mtm_model.md#mtm_model::def::output_formats)</sup> with worst-case cost
$$
\text{time } \Theta(N) \text{ bit operations}, \qquad
\text{space } O\!\left(\frac{N}{\log N} \exp\!\left(-\bigl(\log 2 - o(1)\bigr) \frac{\log\log N}{\log\log\log N}\right)\right) \text{ bits.}
$$

**Proof.**
Instantiate the preceding modules (`nt_bounds` through `decoding_elim`) with the recursive aligned bound $n' := K_0 L_0 = (1 + o(1)) N$<sup>[recursive_params](#main_theorems::def::recursive_params)</sup> in place of $n = R_1 L_1$; since $2 B_2 W_3 \mid n'$ and $2 L_0 > n_0 > \sqrt{n'}$, every hypothesis and complexity bound holds verbatim for $n'$.

Construct the base prime tape up to $2 L_0$ via [gap_sublinear](#main_theorems::thm::gap_sublinear) in $O(N / K_0)$ bit operations and $O(N N_2 / (K_0 N_1))$ bits of working space. Precompute all boundary counts $\pi(j W_2 - 1)$ on $[0, n')$ via [batch_prime_counting](batch_counting.md#batch_counting::thm::batch_prime_counting) and all sorted higher-power triples below $n'$ once, each occupying $o(N / N_1^2)$ bits. Emit primes in $[0, 2 L_0)$ directly from the base prime tape, and then invoke $\mathsf{Rec}(s L_0, L_0, 1)$<sup>[recursive_elim](#main_theorems::def::recursive_elim)</sup> sequentially for $s = 2, \dotsc, K_0 - 1$, storing active recursion frames contiguously from left to right on a single stack tape.

1. **Correctness, non-straddling invariant, and preservation of the interval invariant.**
   At any call $\mathsf{Rec}(X, L, M)$ satisfying [recursive_elim](#main_theorems::def::recursive_elim), every odd $a \geqslant A_M$ with $a^2 p < X + L$ obeys
   $$
   p < \frac{X + L}{A_M^2} \leqslant \frac{2 K_0 L_0}{M^2 A_M^2} \leqslant 2 L_0,
   $$
   so step 2 of [recursive_elim](#main_theorems::def::recursive_elim) finds all needed primes on the base prime tape. For every integer $m \geqslant 1$, $2 B_2 W_3 \mid 2 m L_0$ by [recursive_params](#main_theorems::def::recursive_params). We verify inductively along every root-to-leaf path from $[s L_0, (s + 1) L_0)$ that rounding endpoints outward to multiples of $2 B_2 W_3$ preserves the dichotomy:

   <a id="main_theorems::ineq::no_straddle"></a>`ineq::no_straddle (?n)`
   $$
   s \geqslant 2 m M^2 \implies X \geqslant 2 m L_0, \qquad
   s + 1 \leqslant 2 m M^2 \implies X + L \leqslant 2 m L_0.
   $$

   - **Base case ($M = 1$, $X = s L_0$, $L = L_0$).**
     Both implications hold tautologically.

   - **Inductive step ($M \mapsto M a$).**
     If $s \geqslant 2 m (M a)^2 = 2 (m a^2) M^2$, the inductive hypothesis at $m' = m a^2$ gives $X \geqslant 2 m a^2 L_0$, hence $X / a^2 \geqslant 2 m L_0$, and rounding downward to a multiple of $2 B_2 W_3$ keeps $X_a \geqslant 2 m L_0$ because $2 B_2 W_3 \mid 2 m L_0$. Symmetrically, $s + 1 \leqslant 2 m (M a)^2$ implies $X_a + L_a \leqslant 2 m L_0$.

   Taking $m = 1$ in [no_straddle](#main_theorems::ineq::no_straddle) ensures $\mathcal{I}_a$ never straddles $2 L_0$, so step 3 of [recursive_elim](#main_theorems::def::recursive_elim) is well-defined. Moreover, $2 B_2 W_3 / (L_0 / K_0) = N^{-1 + o(1)} < N_1^{-10} / 2$, so each rounding step inflates $L_a$ and $X_a + L_a$ by at most $1 + N_1^{-10}$ while preserving $X_a / L_a \leqslant X / L < K_0$. Since $(1 + N_1^{-10})^{\lceil \log_9 K_0 \rceil} < 2$, the interval invariant holds at every recursion depth up to $\lceil \log_9 K_0 \rceil$.

2. **Recursion-tree scale sum and contiguous stack-tape space.**
   By telescoping, the odd inverse squares satisfy

   <a id="main_theorems::ineq::odd_sq_sum"></a>`ineq::odd_sq_sum`
   $$
   \sum_{k = 1}^{\infty} \frac{1}{(2 k + 1)^2}
   \leqslant \frac{1}{9} + \sum_{k = 2}^{\infty} \frac{1}{(2 k - 1)(2 k + 1)}
   = \frac{1}{9} + \frac{1}{6}
   = \frac{5}{18} < \frac{1}{3}.
   $$

   Each call spawned from $[s L_0, (s + 1) L_0)$ corresponds to a distinct tuple $(a_1, \dotsc, a_d) \in \mathcal{U}_{K_0}$<sup>[recursive_params](#main_theorems::def::recursive_params)</sup>, so [odd_sq_sum](#main_theorems::ineq::odd_sq_sum) yields

   <a id="main_theorems::ineq::rec_sum"></a>`ineq::rec_sum`
   $$
   \sum_{(a_1, \dotsc, a_d) \in \mathcal{U}_{K_0}} \frac{1}{(a_1 \dotsm a_d)^2}
   \leqslant \sum_{d = 0}^{\infty} \left(\frac{5}{18}\right)^d
   = \frac{18}{13}, \qquad
   |\mathcal{U}_{K_0}| < K_0 \cdot \frac{18}{13} < 2 K_0.
   $$

   At depth $d$, $M \geqslant 3^d$ gives $L \leqslant 2 L_0 / 9^d$, so frame $d$ uses $O(L_0 N_2^2 / (9^d N_1))$ bits by [interval_A](compressed_conv.md#compressed_conv::prop::interval_A) (including $O(L N_2 / N_1)$ bits for the online rank-ordered merge stack of depth $O(N_2 / N_3)$). Summing across all active stack frames plus the base prime tape gives
   $$
   O\!\left(\sum_{d = 0}^{\lceil \log_9 K_0 \rceil} \frac{L_0 N_2^2}{9^d N_1} + \frac{N N_2}{K_0 N_1}\right)
   = O\!\left(\frac{N N_2^2}{K_0 N_1}\right)
   = O\!\left(\frac{N}{N_1} \exp\!\left(-\bigl(\log 2 - o(1)\bigr) \frac{N_2}{N_3}\right)\right)
   $$
   bits by [recursive_params](#main_theorems::def::recursive_params).

3. **Sublinear recursion time and $\Theta(N)$ binary output.**
   Summing [interval_A](compressed_conv.md#compressed_conv::prop::interval_A) over $2 \leqslant s < K_0$ and all tuples in $\mathcal{U}_{K_0}$ via [rec_sum](#main_theorems::ineq::rec_sum) gives total convolution bit time
   $$
   O\!\left(K_0 N \frac{\rho(W_1)}{W_1} N_2^4 N_3 + N \frac{\rho(W_1)}{W_1} N_2^5 N_3 + \frac{N N_2^3}{N_1^\kappa}\right)
   = O\!\left(\frac{N N_3}{N_2^2} + \frac{N N_2^3}{N_1^\kappa}\right)
   = o(N)
   $$
   by [recursive_params](#main_theorems::def::recursive_params). For large-multiplier elimination, $X / A_M \leqslant 2 K_0 L_0 / (M^2 A_M) < 2 K_0 L_0 / M^2$, so summing [amortized_elim](decoding_elim.md#decoding_elim::prop::amortized_elim) via [rec_sum](#main_theorems::ineq::rec_sum) costs $O(K_0 N N_2 / N_1 + N N_2^3 / N_1) = o(N)$ bit operations. Every small multiplier $a \in [3, A_M)$ entering step 3 satisfies $(a_1, \dotsc, a_d, a) \in \mathcal{U}_{K_0}$, so all base-tape scans number fewer than $2 K_0^2$ and cost $O(K_0 N N_2 / N_1) = o(N)$ bit operations. Online rank-stack merges, decoding, boundary scans, and AKS repairs across fewer than $2 K_0^2 = N_1^{o(1)}$ calls add $O(N N_2^6 / N_1) = o(N)$ bit operations.

   - **Binary unpacking.**
     Finally, consume the resulting gap stream while maintaining a running binary prime initialized at $2$, adding each gap and writing its $O(N_1)$ bits to the output tape. Across all $\pi(N)$ primes $p \leqslant N$, this takes $\Theta(N)$ bit operations, matching [output_lower_bound](mtm_model.md#mtm_model::prop::output_lower_bound). $\blacksquare$

---

<a id="main_theorems::cor::word_ram_optimal"></a>`cor::word_ram_optimal` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::output_formats](mtm_model.md#mtm_model::def::output_formats), [mtm_model::as::harvey_identity](mtm_model.md#mtm_model::as::harvey_identity), [mtm_model::as::sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul)

**Corollary (Optimal Deterministic Word-RAM Prime Enumeration).**
In the uniform word-RAM model with word length $w = \Theta(\log N)$ supporting constant-time word memory access, arithmetic, and bitwise operations, all primes $p \leqslant N$ can be enumerated deterministically (one prime per machine word) in asymptotically optimal $\Theta(N / \log N)$ word operations.

**Proof.**
By the prime number theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>, writing $\pi(N) \sim N / \log N$ words requires $\Omega(N / \log N)$ word operations. Let $M$ be the fixed MTM of [linear_enumeration](#main_theorems::thm::linear_enumeration) with $k$ total tapes, state set $Q$, and alphabet $\Sigma$, and set
$$
b := \left\lfloor \frac{\log_2 N}{6 k \log_2 |\Sigma|} \right\rfloor = \Theta(\log N).
$$
Pack each tape into an array of $b$-symbol blocks (one block per word, initialized on demand). In $b$ consecutive steps, each tape head stays within the three-block window centered at its current block.

Precomputing the $b$-step transition table over all $|Q| b^k |\Sigma|^{3 k b} = N^{1/2 + o(1)}$ local configurations takes $N^{1/2 + o(1)} = o(N / \log N)$ word operations, after which simulating $M$'s $\Theta(N)$ bit steps requires $O(N / b) = O(N / \log N)$ table lookups. Scanning the simulated binary output tape in $b$-symbol blocks with an $|\Sigma|^b$-entry parsing table (precomputed in $O(b |\Sigma|^b) = N^{1 / (6 k) + o(1)}$ word operations) unpacks all $\pi(N)$ primes into individual words in $O(N / \log N)$ word operations. $\blacksquare$
