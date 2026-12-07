---
namespace: compressed_conv
imports:
  - mtm_model.md
  - moduli_syndrome.md
  - nt_bounds.md
  - field_carry.md
---

# Compressed Convolution and Segment-Level Evaluation of Odd Square-Primes

This module builds the four-stage compressed convolution pipeline over $K \cong \mathbb{F}_{p_0^4}$, evaluates the compressed odd square-prime indicator $A$ on each segment $\mathcal{S}_s$ via $H_1, H_2$ and the dyadic near-diagonal decomposition of $H_3$, and extends the construction to arbitrary $2 B_2 W_3$-aligned intervals $\mathcal{I} = [X, X + L)$ with Fourier-space accumulation.

---

<a id="compressed_conv::def::shifted_convolution"></a>`def::shifted_convolution` << [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [moduli_syndrome::def::primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [nt_bounds::def::divisor_function](nt_bounds.md#nt_bounds::def::divisor_function)

**Definition (Admissible Shifted Binary Convolution).**
Two binary sequences $f_1, f_2 : \mathbb{Z} \to \{0, 1\}$ supported on $[0, m)$ with discrete convolution
$$
(f_1 \ast f_2)(r) := \sum_{a + b = r} f_1(a) f_2(b)
$$
form an *admissible shifted convolution* at shift $x_0 \geqslant 0$ if:

1. $W_3 \mid m$, $W_3 \mid x_0$, and $n / N_1^6 \leqslant m \leqslant 4 n$<sup>[encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)</sup>;
2. $f_1$ and $f_2$ are given as support lists of size $O(\sqrt{n})$, with supports contained in translates of $d_1$- and $d_2$-multiples of squares modulo $W_3$ for some $\gcd(d_1 d_2, W_3) = 1$;
3. every $r \geqslant 0$ with $(f_1 \ast f_2)(r) > 0$ satisfies $1 \leqslant r + x_0 < 2 n$ and $(f_1 \ast f_2)(r) \leqslant \tau(r + x_0)$<sup>[divisor_function](nt_bounds.md#nt_bounds::def::divisor_function)</sup>.

---

<a id="compressed_conv::def::compressed_tape"></a>`def::compressed_tape` << [moduli_syndrome::def::primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [moduli_syndrome::def::segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks), [moduli_syndrome::def::syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map)

**Definition (Compressed Syndrome Tape and Overflow Flag List).**
For any $W_3$-aligned interval $\mathcal{I} \subset [0, n)$, a *compressed syndrome tape* $\mathcal{T}_{\mathcal{I}}$ is a contiguous bit array of length $(|\mathcal{I}| / W_1) B_1$ bits storing one $B_1$-bit syndrome<sup>[syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map)</sup> for each $W_1$-subblock inside $\mathcal{I}$. For segment $\mathcal{S}_s$, we write $\mathcal{T}_s := \mathcal{T}_{\mathcal{S}_s}$, accompanied by a sorted list $\mathcal{F}_s$ of *flagged* $W_2$-block indices inside $\mathcal{S}_s$ where carry overflow occurred.

<p align="center">
  <img src="figures/fig2_conv_carry.png" alt="Exact digit-sum carry detection and four-stage compressed convolution pipeline" width="1200" />
</p>

<div align="center">

<small><em>Exact digit-sum carry detection across $2 B_2 - 1$ base-$2^{R_4}$ convolution slots (top) and the four-stage compressed convolution pipeline with sequential per-channel evaluation for $t \in \{0, \dotsc, B_1\}$ (bottom).</em></small>

</div>

---

<a id="compressed_conv::lem::single_conv"></a>`lem::single_conv` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [mtm_model::as::sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul), [moduli_syndrome::def::primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [moduli_syndrome::def::segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks), [moduli_syndrome::def::syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map), [nt_bounds::def::divisor_function](nt_bounds.md#nt_bounds::def::divisor_function), [field_carry::def::K_packing_map](field_carry.md#field_carry::def::K_packing_map), [def::shifted_convolution](#compressed_conv::def::shifted_convolution), [def::compressed_tape](#compressed_conv::def::compressed_tape)

**Lemma (Four-Stage Compressed Convolution).**
Let $(f_1, f_2, x_0)$ be an admissible shifted convolution<sup>[shifted_convolution](#compressed_conv::def::shifted_convolution)</sup> on $[0, m)$, and let $\mathcal{I} \subset [0, n)$ be a $W_3$-aligned interval with $|\mathcal{I}| \leqslant m$ and compressed tape $\mathcal{T}_{\mathcal{I}}$<sup>[compressed_tape](#compressed_conv::def::compressed_tape)</sup>. A deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> XORs the compressed syndromes of $r \mapsto (f_1 \ast f_2)(r - x_0) \bmod 2$ on $\mathcal{I}$ into $\mathcal{T}_{\mathcal{I}}$ and emits raw overflow $W_2$-block flags inside $\mathcal{I}$ such that:

1. *(Exactness on unflagged blocks.)* For every unflagged $W_2$-block $\mathcal{B}_j \subset \mathcal{I}$<sup>[segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks)</sup> and every $W_1$-subblock $i$ inside $\mathcal{B}_j$, the corresponding $B_1$-bit field of $\mathcal{T}_{\mathcal{I}}$ receives the exact XOR contribution
   $$
   \Phi\Bigl(\bigl((f_1 \ast f_2)(i W_1 + u - x_0) \bmod 2\bigr)_{u = 0}^{W_1 - 1}\Bigr).
   $$
2. *(Divisor-witnessed overflow flags.)* Every emitted flag is witnessed by some integer $m_0 \in [x_0, x_0 + 2 m) \cap [1, 2 n)$ with $\tau(m_0) \geqslant 2^{R_4} / W_1$, and each such $m_0$ triggers $O(B_2)$ raw flags.
3. *(Time and space complexity.)* The procedure runs in worst-case bit time
   $$
   O\!\left(m \exp\!\left(-\bigl(\log 2 - o(1)\bigr) \frac{N_2}{N_3}\right)\right)
   $$
   and $O(m N_2 / W_1)$ bits of scratch space beyond $\mathcal{T}_{\mathcal{I}}$.

**Proof.**
Set $P := \lceil m / (B_2 W_3) \rceil$ and $J := 2 P - 1$. By [primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), and [quartic_field_K](field_carry.md#field_carry::def::quartic_field_K), we have $J \leqslant 4 n$ and

<a id="compressed_conv::eq::J_size"></a>`eq::J_size`
$$
J = \Theta\!\left(\frac{m R_4}{N_1 W_3}\right), \qquad
J N_1 = \Theta\!\left(\frac{m N_2}{W_3}\right), \qquad
\sqrt{N} \leqslant 7 J B_3 = O(n N_1),
$$

so $\log(7 J B_3) = \Theta(N_1)$ and any call to [geometric_transform](field_carry.md#field_carry::lem::geometric_transform) uses $O(J N_1^2) = o(m / N_1^{10})$ bits of space. We execute a four-stage pipeline across $B_1 + 2$ sequential channel runs: the two companion runs for $\phi_{B_1} \equiv 1$ (base-$2^{R_4}$ packed and unweighted companion packed) followed by the $B_1$ syndrome channels $t \in \{0, \dotsc, B_1 - 1\}$ (base-$2^{R_4}$ packed)<sup>[K_packing_map](field_carry.md#field_carry::def::K_packing_map)</sup>.

1. **Exactness on unflagged blocks.**

   - **Stage 1: Packing and geometric evaluation.**
     Sort the $O(\sqrt{n})$ support elements of $f_1, f_2$ by residue modulo $W_3$ and pack $\widetilde{f}_{1, u}, \widetilde{f}_{2, v} \in K[Y]$ together with their unweighted companion packings<sup>[K_packing_map](field_carry.md#field_carry::def::K_packing_map)</sup>. By [quad_residue_count](moduli_syndrome.md#moduli_syndrome::def::quad_residue_count) and part 2 of [shifted_convolution](#compressed_conv::def::shifted_convolution), each sequence has at most $\rho(W_3)$ nonempty columns modulo $W_3$ and at most $\rho(W_1)$ modulo $W_1$. Evaluate these active columns at $1, q, \dotsc, q^{J - 1}$ via [geometric_transform](field_carry.md#field_carry::lem::geometric_transform) using baseline multiplication<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup>, and transpose to node-major order $(k, u)$.

   - **Stage 2: Syndrome-weighted accumulation in Fourier space.**
     Process the $B_1 + 2$ channel runs sequentially, reusing the Stage 1 tape (using the unweighted companion evaluations for the unweighted $t = B_1$ run and the base-$2^{R_4}$ evaluations for the packed $t = B_1$ run and every $t \in \{0, \dotsc, B_1 - 1\}$). At each node $k \in \{0, \dotsc, J - 1\}$, write $u = i W_1 + \alpha$ and $v = j W_1 + \beta$ with $0 \leqslant i, j < Q$ and at most $\rho(W_1)$ active residues $\alpha, \beta \bmod W_1$, so that
     $$
     u + v = (i + j + \eta) W_1 + \bigl((\alpha + \beta) \bmod W_1\bigr), \qquad
     \eta := \left\lfloor \frac{\alpha + \beta}{W_1} \right\rfloor \in \{0, 1\}.
     $$
     Evaluating $\phi_t((\alpha + \beta) \bmod W_1)$ on the fly via [syndrome_eval](moduli_syndrome.md#moduli_syndrome::lem::syndrome_eval), scan the $O(\rho(W_3))$ active entries of slice $k$ to assemble
     $$
     \begin{aligned}
       \widetilde{U}_\alpha(X) &:= \sum_{i = 0}^{Q - 1} \widetilde{f}_{1, i W_1 + \alpha}(q^k) X^i, \\
       \widetilde{V}_{\alpha, t, \eta}(X) &:= \sum_{j = 0}^{Q - 1} \left(\sum_{\substack{0 \leqslant \beta < W_1 \\ \lfloor (\alpha + \beta) / W_1 \rfloor = \eta}} \widetilde{f}_{2, j W_1 + \beta}(q^k)\, \phi_t\bigl((\alpha + \beta) \bmod W_1\bigr)\right) X^j
     \end{aligned}
     $$
     in $K[X]$ for $\eta \in \{0, 1\}$, and accumulate

     <a id="compressed_conv::eq::Z_stage2"></a>`eq::Z_stage2`
     $$
     Z_{t, k}(X) := \sum_{\alpha} \sum_{\eta = 0}^{1} X^\eta \widetilde{U}_\alpha(X) \widetilde{V}_{\alpha, t, \eta}(X).
     $$

   - **Stage 3: Transposition and inverse geometric interpolation.**
     For each of the $B_1 + 2$ channel runs, transpose the $J \times (2 Q)$ array over $K$ and interpolate all $2 Q$ rows from $1, q, \dotsc, q^{J - 1}$ via [K_poly_mul](field_carry.md#field_carry::lem::K_poly_mul), [geometric_transform](field_carry.md#field_carry::lem::geometric_transform), and [sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul).

   - **Stage 4: Exact integer recovery, carry certification, and parity folding.**
     Fix $r \in \{0, \dotsc, 2 Q - 1\}$, $k \in \{0, \dotsc, J - 1\}$, and $t \in \{0, \dotsc, B_1\}$. For each offset $j \in \{0, \dotsc, 2 B_2 - 2\}$, let $C_{r, t}(k, j) \in \mathbb{Z}_{\geqslant 0}$ sum the channel-$t$ weights of all pairs $(a, b)$ whose $Y$-degrees sum to $k$, inner $B_2$-indices sum to $j$, and $W_1$-quotients plus carry $\eta$ sum to $r$.

     The interpolated $Y^k$-coefficient of $[X^r]\,Z_{t, \cdot}(X)$ in the base-$2^{R_4}$ run represents modulo $p_0$ the integer

     <a id="compressed_conv::eq::I_rep"></a>`eq::I_rep`
     $$
     I_{r, t}(k) := \sum_{j = 0}^{2 B_2 - 2} C_{r, t}(k, j)\, 2^{R_4 j}, \qquad
     0 \leqslant C_{r, t}(k, j) \leqslant C_{r, B_1}(k, j) \leqslant \sum_{u = 0}^{W_1 - 1} \tau\bigl(x_0 + (k B_2 + j) W_3 + r W_1 + u\bigr),
     $$

     with terms outside $[x_0, x_0 + 2 m) \cap [1, 2 n)$ equal to $0$. By [encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), $(2 B_2 - 2) R_4 < N_1 / 6$, so $2^{(2 B_2 - 2) R_4} < e^{0.12 N_1}$. By the classical divisor bound $\max_{m_0 < 2 n} \tau(m_0) = \exp(O(N_1 / N_2))$<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>,
     $$
     I_{r, B_1}(k) \leqslant (2 B_2 - 1)\, e^{0.12 N_1} W_1 \max_{1 \leqslant m_0 < 2 n} \tau(m_0) < e^{N_1 / 3} \leqslant p_0,
     $$
     so every interpolated residue in $[0, p_0)$ equals $I_{r, t}(k)$ exactly, and the unweighted companion run for $t = B_1$ recovers $E_r(k) := \sum_{j = 0}^{2 B_2 - 2} C_{r, B_1}(k, j) < p_0$ exactly.

     Comparing the base-$2^{R_4}$ digit sum $\sum_{j \geqslant 0} d_j$ of $I_{r, B_1}(k)$ with $E_r(k)$ via [carry_detection](field_carry.md#field_carry::lem::carry_detection) and [I_rep](#compressed_conv::eq::I_rep) shows that equality forces
     $$
     C_{r, t}(k, j) \leqslant C_{r, B_1}(k, j) < 2^{R_4} \qquad (0 \leqslant t < B_1,\; 0 \leqslant j \leqslant 2 B_2 - 2),
     $$
     so bit $j R_4$ of $I_{r, t}(k)$ equals $C_{r, t}(k, j) \bmod 2$ identically. For each $0 \leqslant t < B_1$, sweep $k = 0, \dotsc, J - 1$ along row $r$, extract bit $j R_4$ of $I_{r, t}(k)$, and fold the $(B_2 - 1)$-bit overlap with a rolling buffer (flushed after $k = J - 1$).

     Writing each output bit at $r' := r \bmod Q$ and shifted $W_3$-block index
     $$
     \ell := \frac{x_0 - \min \mathcal{I}}{W_3} + k B_2 + j + \left\lfloor \frac{r}{Q} \right\rfloor \qquad \bigl(0 \leqslant \ell < |\mathcal{I}| / W_3\bigr)
     $$
     onto two $Q \times (|\mathcal{I}| / W_3)$ bit arrays ($r < Q$ and $r \geqslant Q$), XORing them in one scan, transposing the $1$-bit matrix to $(\ell, r')$ order, and XORing into bit $t$ of $\mathcal{T}_{\mathcal{I}}$ proves exactness on every unflagged block $\mathcal{B}_j \subset \mathcal{I}$.

2. **Divisor-witnessed overflow flags.**
   Whenever $\sum_{j \geqslant 0} d_j < E_r(k)$ in Stage 4, emit the at most $2 B_2 - 1$ verification-block indices inside $\mathcal{I}$ containing $W_1$-subblock $(r \bmod Q)$ of $W_3$-block $x_0 / W_3 + k B_2 + j + \lfloor r / Q \rfloor$. By [carry_detection](field_carry.md#field_carry::lem::carry_detection) and [I_rep](#compressed_conv::eq::I_rep), failure forces $C_{r, B_1}(k, j) \geqslant 2^{R_4}$ for some $j$, yielding a witness $m_0 \in [x_0, x_0 + 2 m) \cap [1, 2 n)$ with $\tau(m_0) \geqslant 2^{R_4} / W_1$.

   Because $m_0 - x_0$ uniquely fixes $r \bmod Q$ and $k B_2 + j + \lfloor r / Q \rfloor$, at most $2$ choices of $r \in [0, 2 Q)$ and at most $2$ choices of $k$ contain $m_0$, so each witness $m_0$ triggers $O(B_2)$ raw flags.

3. **Time and space complexity.**
   By [rho_W3_bound](moduli_syndrome.md#moduli_syndrome::lem::rho_W3_bound), [J_size](#compressed_conv::eq::J_size), and [tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), sorting the $O(\sqrt{n})$ supports and running Stage 1 takes
   $$
   O\bigl(\rho(W_3) J N_1^2 + \sqrt{n} N_1^2\bigr)
   = O\!\left(m N_1 N_2 \frac{\rho(W_3)}{W_3} + \sqrt{n} N_1^2\right)
   = O\!\left(\frac{m}{N_1^{10}}\right)
   $$
   bit operations and $o(m / N_1^{10})$ bits of scratch space.

   - **Stage 2 cost.**
     Since $\log(7 Q B_3) = O(N_2 N_3)$, each degree-$Q$ product in [Z_stage2](#compressed_conv::eq::Z_stage2) takes $O(Q N_1 N_2 N_3)$ bit operations via part 2 of [K_poly_mul](field_carry.md#field_carry::lem::K_poly_mul) with baseline multiplication<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup>, and assembling the dense polynomials takes $O((Q + \rho(W_3)) N_1)$ bit operations per $\alpha$ (with on-the-fly $\phi_t$ costing $O(N_2^3) = o(N_1)$ via [syndrome_eval](moduli_syndrome.md#moduli_syndrome::lem::syndrome_eval)). Across all $B_1 + 2 = O(N_2^2)$ runs, [rho_W3_bound](moduli_syndrome.md#moduli_syndrome::lem::rho_W3_bound), part 1 of [moduli_construction](moduli_syndrome.md#moduli_syndrome::lem::moduli_construction), and [J_size](#compressed_conv::eq::J_size) give
     $$
     O\Bigl(J B_1 \rho(W_1) \bigl(Q N_1 N_2 N_3 + \rho(W_3) N_1\bigr)\Bigr)
     = O\!\left(m \exp\!\left(-\bigl(\log 2 - o(1)\bigr) \frac{N_2}{N_3}\right)\right)
     $$
     bit operations and $O(J Q N_1) = O(m N_2 / W_1)$ bits of scratch space per run.

   - **Stage 3 and Stage 4 costs.**
     Per channel run, transposing the $J \times (2 Q)$ array takes $O(J Q N_1 \log(\min(J, 2 Q) + 2)) = O(m N_2^2 N_3 / N_1)$ bit operations<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup>. Across all $B_1 + 2$ runs, Stage 3 inverse interpolation takes
     $$
     O\!\left(Q B_1 \cdot \frac{J N_1^2}{N_1^\kappa} + \frac{m N_2^4 N_3}{N_1}\right)
     = O\!\left(\frac{m N_2^3}{N_1^\kappa} + \frac{m N_2^4 N_3}{N_1}\right)
     $$
     bit operations and $O(m N_2 / W_1)$ bits of scratch space per run. In Stage 4, the $1$-bit matrix transposition takes $O((|\mathcal{I}| / W_1) \log(Q + 2)) = O(m N_2 N_3 / N_1)$ bit operations per channel, flag emission costs $o(m / N_1^{10})$ bit operations by [tau_second_moment](nt_bounds.md#nt_bounds::lem::tau_second_moment) and $m \geqslant n / N_1^6$, and Stage 4 totals $O(m N_2^4 / N_1)$ bit operations. Because $N_1^{-\kappa} = o(\exp(-(\log 2) N_2 / N_3))$, Stage 2 dominates and proves part 3. $\blacksquare$

---

<a id="compressed_conv::def::h3_dyadic_blocks"></a>`def::h3_dyadic_blocks` << [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::harvey_forms](mtm_model.md#mtm_model::def::harvey_forms), [moduli_syndrome::def::primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [moduli_syndrome::def::segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks)

**Definition (Near-Diagonal Cut and Dyadic Block Decomposition for $H_3$).**
For a segment $\mathcal{S}_s = [s L_1, (s + 1) L_1)$<sup>[segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks)</sup>, define the vertical cut $y_s := \max(0, 2 s - 1) L_1$, the dyadic grid size $h := 2^{\lceil 5 \log_2 \widehat{N}_1 \rceil} \in [N_1^5, 3 N_1^5)$, and the least multiple $L_2$ of $2 B_2 W_3$ with $h L_2 \geqslant (2 s + 2) L_1 - y_s$. For each $0 \leqslant \sigma < h$, define the block polynomials
$$
\begin{aligned}
  U_\sigma(x) &:= \sum_{\substack{a \geqslant 1 \text{ odd} \\ y_s + \sigma L_2 \leqslant a^2 < y_s + (\sigma + 1) L_2}} x^{a^2 - (y_s + \sigma L_2)}, \\
  V_\sigma(x) &:= \sum_{\substack{b \geqslant 1 \\ y_s + \sigma L_2 \leqslant 4 b^2 < y_s + (\sigma + 1) L_2}} x^{(y_s + (\sigma + 1) L_2) / 2 - 2 b^2}.
\end{aligned}
$$
For every off-diagonal index $w \in \{1, \dotsc, 2 h - 3\}$, group all off-diagonal pairs $0 \leqslant \sigma' < \sigma < h$ with $2 \sigma - \sigma' - 1 = w$ into
$$
H_{3, w}(x) := \sum_{\substack{0 \leqslant \sigma' < \sigma < h \\ 2 \sigma - \sigma' - 1 = w}} U_\sigma(x) V_{\sigma'}(x).
$$

<p align="center">
  <img src="figures/fig3_h3_geometry.png" alt="Geometric decomposition of the (4b^2, a^2)-plane for H_3" width="1200" />
</p>

<div align="center">

<small><em>Geometric decomposition of the $(4 b^2, a^2)$-plane for $H_3(x)$ on $\mathcal{S}_s$ ($s = 3$ shown): vertical separation at $y_s = (2 s - 1) L_1$ between off-diagonal shifted convolutions and the near-diagonal square $[y_s, (2 s + 2) L_1)^2$ (left), and the $h \times h$ dyadic block split ($h = 8$ shown) along constant-$w$ lines $w = 2 \sigma - \sigma' - 1$ plus diagonal enumeration $\sigma' = \sigma$ (right).</em></small>

</div>

---

<a id="compressed_conv::prop::compressed_A"></a>`prop::compressed_A` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [mtm_model::def::odd_square_prime](mtm_model.md#mtm_model::def::odd_square_prime), [mtm_model::as::harvey_identity](mtm_model.md#mtm_model::as::harvey_identity), [mtm_model::as::sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [moduli_syndrome::def::segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks), [moduli_syndrome::def::syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map), [def::compressed_tape](#compressed_conv::def::compressed_tape), [def::h3_dyadic_blocks](#compressed_conv::def::h3_dyadic_blocks)

**Proposition (Segment-Level Compressed Evaluation of Odd Square-Primes).**
Given the pre-sorted list of higher-power triples<sup>[odd_square_prime](mtm_model.md#mtm_model::def::odd_square_prime)</sup> with $m^2 p^\nu \in \mathcal{S}_s$, a deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> computes for any segment $\mathcal{S}_s$ ($0 \leqslant s < R_1$) a compressed tape $\mathcal{T}_s$ of length $O(N N_2 / N_1)$ bits and a sorted overflow flag list $\mathcal{F}_s$<sup>[compressed_tape](#compressed_conv::def::compressed_tape)</sup> such that:

1. *(Exactness on unflagged blocks.)* For every $j \notin \mathcal{F}_s$ with $\mathcal{B}_j \subset \mathcal{S}_s$ and every $W_1$-subblock $i$ inside $\mathcal{B}_j$, the corresponding $B_1$-bit field of $\mathcal{T}_s$ equals $\Phi\bigl((A(i W_1 + u))_{u = 0}^{W_1 - 1}\bigr)$.
2. *(Global overflow bound and AKS repair cost.)* Across all $0 \leqslant s < R_1$,
   $$
   \sum_{s = 0}^{R_1 - 1} |\mathcal{F}_s| = O\bigl(n N_1^6 \cdot N_1^{-(2 \log 2)(3 c + 22)}\bigr),
   $$
   so deterministic AKS testing of all integers in all flagged $W_2$-blocks takes $o(N / N_1^2)$ bit operations and $N_1^{O(1)}$ bits of working space.
3. *(Time and space complexity.)* Computing $\mathcal{T}_s$ and $\mathcal{F}_s$ takes worst-case bit time
   $$
   O\!\left(N \exp\!\left(-\bigl(\log 2 - o(1)\bigr) \frac{N_2}{N_3}\right)\right)
   $$
   and $O(N N_2 / N_1)$ bits of working space; summing over all $R_1 = O(N_2)$ segments preserves this bit-time bound.

**Proof.**
Initialize $\mathcal{T}_s$ to zero ($O(N N_2 / N_1)$ bits) and set $\mathcal{S}_{-1} := \emptyset$. Since $W_3$ is odd, $\gcd(2, W_3) = \gcd(4, W_3) = 1$, and $2 B_2 W_3 \mid L_1$<sup>[encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)</sup>.

1. **Exactness via $H_1, H_2$, $H_3$, and higher-power triples.**

   - **Evaluation of $H_1$ and $H_2$.**
     For $H_1$, loop over $0 \leqslant i \leqslant s$ pairing $a^2 \in \mathcal{S}_i$ (shifted by $i L_1$) with $4 b^2 \in \mathcal{S}_{s - i - 1} \cup \mathcal{S}_{s - i}$ (shifted by $\max(0, s - i - 1) L_1$). Each pair gives an admissible shifted convolution of length $m = 2 L_1$ and shift $x_0 = \max(i, s - 1) L_1$ with sums in $[1, 2 n)$, satisfying the multiplicity bound by [rep_multiplicity](nt_bounds.md#nt_bounds::lem::rep_multiplicity). Evaluate via [single_conv](#compressed_conv::lem::single_conv) and handle $H_2$ identically with $2 b^2$.

   - **Off-diagonal $H_3$ columns ($4 b^2 < y_s$).**
     Any $(a, b)$ with $a \geqslant 2 b$ and $a^2 - 2 b^2 \in \mathcal{S}_s$ satisfies $2 b^2 < (s + 1) L_1$, so $4 b^2 \in [j L_1, (j + 1) L_1)$ for some $0 \leqslant j \leqslant 2 s + 1$ and $a^2 \in [(2 s + j) L_1 / 2,\, (2 s + j + 3) L_1 / 2)$.

     Whenever $s \geqslant 1$ and $j \leqslant 2 s - 2$, we have $(2 s + j) L_1 / 2 \geqslant (j + 1) L_1 > 4 b^2$, enforcing $a > 2 b$ automatically. Setting
     $$
     \tilde{a} := a^2 - \frac{2 s + j}{2} L_1 \in \left[0,\, \frac{3}{2} L_1\right), \qquad
     \tilde{b} := \frac{j + 1}{2} L_1 - 2 b^2 \in \left(0,\, \frac{1}{2} L_1\right]
     $$
     gives $a^2 - 2 b^2 = (s - 1/2) L_1 + \tilde{a} + \tilde{b}$, an admissible shifted convolution of length $m = 2 L_1$ and shift $x_0 = (s - 1/2) L_1$ handled by [single_conv](#compressed_conv::lem::single_conv).

   - **Near-diagonal $H_3$ square ($4 b^2 \geqslant y_s$).**
     For $j \in \{2 s - 1, 2 s, 2 s + 1\} \cap \mathbb{Z}_{\geqslant 0}$, both $a^2$ and $4 b^2$ lie in $[y_s, (2 s + 2) L_1)$ of length $2 L_1$ or $3 L_1$. Partition into $h$ subblocks of width $L_2 \asymp L_1 / N_1^5$<sup>[h3_dyadic_blocks](#compressed_conv::def::h3_dyadic_blocks)</sup> and set $J_1 := 2 L_2 / (B_2 W_3) - 1 = \Theta(L_2 R_4 / (N_1 W_3))$. Off-diagonal block pairs $0 \leqslant \sigma' < \sigma < h$ satisfy $a > 2 b$ and, with $w := 2 \sigma - \sigma' - 1$,

     <a id="compressed_conv::eq::h3_shift"></a>`eq::h3_shift`
     $$
     a^2 - 2 b^2 = \frac{y_s + w L_2}{2} + \bigl(a^2 - y_s - \sigma L_2\bigr) + \left(\frac{y_s + (\sigma' + 1) L_2}{2} - 2 b^2\right),
     $$

     with $W_3 \mid (y_s + w L_2) / 2$. By [rep_multiplicity](nt_bounds.md#nt_bounds::lem::rep_multiplicity), $[x^v]\,H_{3, w}(x) \leqslant \tau((y_s + w L_2) / 2 + v)$ for every $0 \leqslant v < 2 L_2$.

     Execute Stage 1 of [single_conv](#compressed_conv::lem::single_conv) once per block $\sigma$. In Stage 2, dyadically split $0 \leqslant \sigma' < \sigma < h$ across $\log_2 h = O(N_2)$ levels: at level $\ell$ with $d_\ell := h / 2^{\ell + 1}$ and midpoints $\sigma_0 \in \{d_\ell, 3 d_\ell, \dotsc, h - d_\ell\}$, writing $\sigma = \sigma_0 + \tilde{\sigma}$ and $\sigma' = \sigma_0 - 1 - \tilde{\sigma}'$ gives $2 \sigma - \sigma' - 1 = \sigma_0 + 2 \tilde{\sigma} + \tilde{\sigma}'$.

     Packing $\widetilde{U}_{\sigma_0 + \tilde{\sigma}, \alpha}(X)$ at stride $4 Q$ and $\widetilde{V}_{\sigma_0 - 1 - \tilde{\sigma}', \alpha, t, \eta}(X)$ at stride $2 Q$ keeps all $2 Q$-slices disjoint and sums equal-$w$ pairs automatically in two ascending passes per level ($\sigma_0 \equiv d_\ell$ and $\sigma_0 \equiv 3 d_\ell \pmod{4 d_\ell}$).

   - **Stage 3, Stage 4 overlap buffer, diagonal pairs, and higher powers.**
     Transpose $(k, w, r) \mapsto (w, r, k)$ and run Stage 3 inverse interpolation per ascending $w$. In Stage 4, check carries on $t = B_1$; for each $0 \leqslant t < B_1$, fold the $r \geqslant Q$ carries and transpose each block into four chunks $(d_0, d_1, d_2, d_3)$ of $L_2 / (2 W_1)$ bits.

     Merge consecutive $w$-blocks via a three-chunk rolling overlap buffer $(c_0, c_1, c_2) \mapsto (c_1 \oplus d_1,\, c_2 \oplus d_2,\, d_3)$ (skipping the initial $L_2 / (2 W_1)$ blocks when $s = 0$; the final three buffered chunks lie past $(s + 1) L_1$).

     Diagonal pairs ($\sigma' = \sigma$, $a \geqslant 2 b$) number $O(L_2 + \sum_{\sigma = 1}^{h - 1} L_2 / \sigma) = O(L_2 N_2) = O(N / N_1^5)$, are merge-sorted in $O(N / N_1^3)$ bit operations, and are streamed with the pre-sorted higher-power triples into $\mathcal{T}_s$. By [higher_power_count](mtm_model.md#mtm_model::prop::higher_power_count) and part 1 of [single_conv](#compressed_conv::lem::single_conv), this proves part 1.

2. **Global overflow bound and AKS repair cost.**
   By [tau_second_moment](nt_bounds.md#nt_bounds::lem::tau_second_moment), Markov's inequality, and $2^{-2 R_4} \leqslant N_1^{-(2 \log 2)(3 c + 22)}$<sup>[encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)</sup>, at most
   $$
   \frac{2 n \bigl(\log(2 n) + 1\bigr)^3}{(2^{R_4} / W_1)^2}
   = O\bigl(n N_1^5 \cdot N_1^{-(2 \log 2)(3 c + 22)}\bigr)
   $$
   integers $m_0 \in [1, 2 n)$ satisfy $\tau(m_0) \geqslant 2^{R_4} / W_1$. Each $m_0$ enters $O(1)$ segments $\mathcal{S}_s$, hence $O(R_1)$ shifted convolutions or off-diagonal sums $H_{3, w}$ (at most $4$ values of $w$ per segment since $0 \leqslant v < 2 L_2$ in [h3_shift](#compressed_conv::eq::h3_shift)), triggering $O(B_2)$ raw flags per invocation by part 2 of [single_conv](#compressed_conv::lem::single_conv).

   Since $R_1 B_2 = O(N_1)$, sorting and deduplicating all flags into $\mathcal{F}_s$ takes $o(N / N_1^2)$ bit operations and $o(N / N_1^{10})$ bits of space and yields the stated bound on $\sum_s |\mathcal{F}_s|$. Because $2 \log 2 > 4 / 3$ implies $(2 \log 2)(3 c + 22) - (3 c + 18) > c + 11 > 11$, testing all $W_2 \leqslant N_1^{2 c + 12}$ integers in every flagged block via AKS<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup> costs $O(n N_1^{3 c + 18 - (2 \log 2)(3 c + 22)}) = o(N / N_1^2)$ bit operations.

3. **Time and space complexity.**
   For each segment $\mathcal{S}_s$, the $O(R_1)$ shifted convolutions have combined length $O(R_1 L_1) = O(N)$, and the near-diagonal dyadic $H_3$ evaluation satisfies $h J_1 N_1 = \Theta(L_1 N_2 / W_3)$ across $\log_2 h = O(N_2)$ levels, contributing $O(L_1 \exp(-(\log 2 - o(1)) N_2 / N_3))$ bit operations in Stage 2, $O(L_1 N_2^3 / N_1^\kappa + L_1 N_2^4 N_3 / N_1)$ in Stage 3, and $O(L_1 N_2^4 / N_1)$ in Stage 4, all within $O(N N_2 / N_1)$ bits of working space. Summing over all $R_1 = O(N_2)$ segments multiplies the bit time by $O(N_2)$, which is absorbed into the $o(1)$ exponent. $\blacksquare$

---

<a id="compressed_conv::prop::interval_A"></a>`prop::interval_A` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [mtm_model::def::odd_square_prime](mtm_model.md#mtm_model::def::odd_square_prime), [mtm_model::as::harvey_identity](mtm_model.md#mtm_model::as::harvey_identity), [mtm_model::as::sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul), [moduli_syndrome::def::primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [moduli_syndrome::def::quad_residue_count](moduli_syndrome.md#moduli_syndrome::def::quad_residue_count), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [nt_bounds::def::divisor_function](nt_bounds.md#nt_bounds::def::divisor_function), [def::compressed_tape](#compressed_conv::def::compressed_tape)

**Proposition (General Aligned Interval Evaluation with Fourier-Space Accumulation).**
Let $\mathcal{I} = [X, X + L) \subset [0, n)$ be any $2 B_2 W_3$-aligned interval with $L \geqslant n / N_1$ and $r := \lceil X / L \rceil \leqslant N_1$. Given the higher-power triples in $\mathcal{I}$, the construction of [compressed_A](#compressed_conv::prop::compressed_A) computes $\mathcal{T}_{\mathcal{I}}$ and its sorted overflow list $\mathcal{F}_{\mathcal{I}}$<sup>[compressed_tape](#compressed_conv::def::compressed_tape)</sup> with worst-case cost
$$
\text{time } O\!\left((r + 1) L \frac{\rho(W_1)}{W_1} N_2^4 N_3 + L \frac{\rho(W_1)}{W_1} N_2^5 N_3 + \frac{L N_2^3}{N_1^\kappa}\right) \text{ bit operations}, \qquad
\text{space } O\!\left(\frac{L N_2^2}{N_1}\right) \text{ bits,}
$$
with every emitted overflow flag witnessed by some integer $m_0 \in [1, 2 n)$ satisfying $\tau(m_0) \geqslant 2^{R_4} / W_1$ (at most $O\bigl(n N_1^5 \cdot N_1^{-(2 \log 2)(3 c + 22)}\bigr)$ such witnesses globally), each triggering $O(B_2)$ raw flags.

**Proof.**
Partition $[0, X + L)$ into blocks of length $L$. For $H_1$ and $H_2$, each interior index $i$ with $(i + 1) L \leqslant X$ pairs $a^2 \in [i L, (i + 1) L)$ (shifted by $i L$) with $4 b^2$ (for $H_1$) or $2 b^2$ (for $H_2$) in $[X - L - i L,\, X + L - i L)$ (shifted by $X - L - i L$).

Each such interior pair yields a shifted convolution of length $m = 2 L$ at the common shift $x_0 = X - L$.

The $O(1)$ boundary indices with $X - L < i L < X + L$ clip $4 b^2$ or $2 b^2$ to $[0, X + L - i L) \subset [0, 2 L)$ with shift $i L$ and all sums below $2 (X + L) \leqslant 2 n$. For $H_3$, every off-diagonal index $j \leqslant \lfloor 2 X / L \rfloor - 2$ satisfies $X + j L / 2 \geqslant (j + 1) L > 4 b^2$, enforcing $a > 2 b$ at shift $x_0 = X - L / 2$.

With $y := \max(0, \lfloor 2 X / L \rfloor - 1) L$ (divisible by $2 B_2 W_3$), the remaining near-diagonal indices have $a^2, 4 b^2 \in [y, 2 X + 2 L)$ of length in $[2 L, 4 L)$, handled identically to [compressed_A](#compressed_conv::prop::compressed_A).

Because contributing pairs $(a, b)$ are disjoint across $i$ and across $j$, the combined sums still satisfy the multiplicity bound $\leqslant \tau(m_0)$ from [rep_multiplicity](nt_bounds.md#nt_bounds::lem::rep_multiplicity). The Stage 1 tapes for all $O(r + 1)$ pairs occupy $(r + 1) \cdot o(L / N_1^{10}) = o(L / N_1^9)$ bits and are retained while accumulating the Stage 2 Fourier-space polynomials of [single_conv](#compressed_conv::lem::single_conv) channel by channel.

Executing Stage 3 and Stage 4 only $O(1)$ times per interval $\mathcal{I}$, applying part 2 of [single_conv](#compressed_conv::lem::single_conv) and [tau_second_moment](nt_bounds.md#nt_bounds::lem::tau_second_moment) for the overflow witness bound, and summing Stage 2 across $O(r + 1)$ pairs plus the $\log_2 h = O(N_2)$ near-diagonal dyadic $H_3$ levels yield the stated bounds. $\blacksquare$
