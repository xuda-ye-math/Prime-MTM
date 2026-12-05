---
namespace: moduli_syndrome
imports:
  - mtm_model.md
---

# Squarefree Moduli, Encoding Parameters, and Syndrome Map

This module constructs the three nested odd squarefree moduli $W_1 \mid W_2 \mid W_3$, fixes the segment and block parameters, and defines the binary BCH-type syndrome compression map $\Phi : \mathbb{F}_2^{W_1} \to \mathbb{F}_2^{B_1}$. Throughout, $N \geqslant 16$ is sufficiently large, $N_1, N_2, N_3$ and $\widehat{N}_1, \widehat{N}_2, \widehat{N}_3$ are the iterated logarithms and integer approximants<sup>[iterated_logs](mtm_model.md#mtm_model::def::iterated_logs)</sup>, and $c \geqslant 2$ is the AKS/logarithm exponent<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup>.

---

<a id="moduli_syndrome::def::primorial_W3"></a>`def::primorial_W3` << [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs)

**Definition (Primorial Period Modulus $W_3$).**
Define $W_3$ to be the least odd primorial passing the integer exponential test $\lfloor \log_2 W_3 \rfloor \geqslant \bigl\lceil 20 \widehat{N}_2 \widehat{N}_3 / q^{-} \bigr\rceil$ of part 3 of [approx_logs](mtm_model.md#mtm_model::prop::approx_logs). Because this threshold exceeds $\exp(20 N_2 N_3)$ by at most a factor $\exp(O(N_2)) = \exp(o(N_2 N_3))$, the prime number theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup> yields
$$
\log W_3 = (20 + o(1)) N_2 N_3, \qquad
W_3 = N_1^{(20 + o(1)) N_3}, \qquad
\omega(W_3) = (20 + o(1)) N_2,
$$
and the largest prime factor of $W_3$ is $(20 + o(1)) N_2 N_3$.

---

<a id="moduli_syndrome::def::quad_residue_count"></a>`def::quad_residue_count`

**Definition (Quadratic-Residue Density Function $\rho$).**
For every odd squarefree integer $U \geqslant 1$, define the quadratic-residue count
$$
\rho(U) := \prod_{p \mid U} \frac{p + 1}{2}, \qquad
\frac{\rho(U)}{U} = 2^{-\omega(U)} \prod_{p \mid U} \left(1 + \frac{1}{p}\right).
$$
By the Chinese remainder theorem, $\rho(U)$ equals the number of squares in $\mathbb{Z} / U\mathbb{Z}$, and hence also the cardinality of any affine translate of $d$ times the set of squares modulo $U$ whenever $\gcd(d, U) = 1$.

---

<a id="moduli_syndrome::lem::rho_W3_bound"></a>`lem::rho_W3_bound` << [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [def::primorial_W3](#moduli_syndrome::def::primorial_W3), [def::quad_residue_count](#moduli_syndrome::def::quad_residue_count)

**Lemma (Quadratic-Residue Sparsity Modulo $W_3$).**
For sufficiently large $N$, the quadratic-residue density<sup>[quad_residue_count](#moduli_syndrome::def::quad_residue_count)</sup> modulo $W_3$<sup>[primorial_W3](#moduli_syndrome::def::primorial_W3)</sup> satisfies
$$
\frac{\rho(W_3)}{W_3} = N_1^{-20 \log 2 + o(1)} \leqslant N_1^{-12}.
$$

**Proof.**
By [primorial_W3](#moduli_syndrome::def::primorial_W3), $\omega(W_3) = (20 + o(1)) N_2$ and the largest prime dividing $W_3$ is $O(N_2 N_3)$. By Mertens' theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>,
$$
\prod_{p \mid W_3} \left(1 + \frac{1}{p}\right)
\leqslant \prod_{p \leqslant O(N_2 N_3)} \left(1 - \frac{1}{p}\right)^{-1}
= O(N_2 N_3)
= N_1^{o(1)}.
$$
Substituting $\omega(W_3)$ and this product into [quad_residue_count](#moduli_syndrome::def::quad_residue_count) yields
$$
\frac{\rho(W_3)}{W_3} = 2^{-(20 + o(1)) N_2} N_1^{o(1)} = N_1^{-20 \log 2 + o(1)}.
$$
Because $20 \log 2 > 13.86 > 12$, the upper bound $\rho(W_3) / W_3 \leqslant N_1^{-12}$ holds for all sufficiently large $N$. $\blacksquare$

---

<a id="moduli_syndrome::def::moduli_W1_W2"></a>`def::moduli_W1_W2` << [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [def::primorial_W3](#moduli_syndrome::def::primorial_W3)

**Definition (Block Modulus $W_1$ and Verification Modulus $W_2$).**
Let $p_1 = 2 < p_2 = 3 < \dotsb$ be the ascending primes, and let $k \geqslant 2$ be minimal such that $U_1 := \prod_{i = 2}^k p_i \geqslant \widehat{N}_1 / 2000$. Set $r_0 := 1000 U_1 / \widehat{N}_1$; when $U_1 > \widehat{N}_1 / 500$, let $p^\ast$ be the least odd prime satisfying $\lfloor r_0 \rfloor + 1 \leqslant p^\ast < 2 \lfloor r_0 \rfloor$. Define the *block modulus* $W_1$ by
$$
W_1 := \begin{cases}
  U_1, & U_1 \leqslant \widehat{N}_1 / 501, \\
  U_1 / 3, & \widehat{N}_1 / 501 < U_1 \leqslant \widehat{N}_1 / 500, \\
  U_1 / p^\ast, & U_1 > \widehat{N}_1 / 500.
\end{cases}
$$
Define the *verification modulus* $W_2$ by multiplying $W_1$ successively by consecutive odd primes $p > p_k$ until first reaching or exceeding $\widehat{N}_1^{2 c + 11}$, and let $p_m$ denote the largest prime factor of $W_2$.

---

<a id="moduli_syndrome::lem::moduli_construction"></a>`lem::moduli_construction` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [def::primorial_W3](#moduli_syndrome::def::primorial_W3), [def::quad_residue_count](#moduli_syndrome::def::quad_residue_count), [def::moduli_W1_W2](#moduli_syndrome::def::moduli_W1_W2)

**Lemma (Properties and Construction Cost of $W_1$ and $W_2$).**
For sufficiently large $N$, the integers $W_1$ and $W_2$<sup>[moduli_W1_W2](#moduli_syndrome::def::moduli_W1_W2)</sup> are well-defined squarefree odd integers satisfying $W_1 \mid W_2 \mid W_3$, computable on a deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> in $N_1^{O(1)}$ bit operations and $O(N_1)$ bits of working space, with:

1. *(Block modulus range and density.)* $N_1 / 2000 \leqslant W_1 \leqslant N_1 / 500$ and
   $$
   \frac{\rho(W_1)}{W_1} = \exp\!\left(-(1 + o(1)) \frac{N_2 \log 2}{N_3}\right).
   $$
2. *(Verification modulus range and prime-factor count.)* $N_1^{2 c + 11} \leqslant W_2 \leqslant N_1^{2 c + 12}$ and $2^{\omega(W_2)} = N_1^{o(1)}$.

**Proof.**

1. **Block modulus range and density.**
   By minimality of $k$, part 2 of [approx_logs](mtm_model.md#mtm_model::prop::approx_logs), and the prime number theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>,

   <a id="moduli_syndrome::ineq::U1_bounds"></a>`ineq::U1_bounds`
   $$
   \frac{\widehat{N}_1}{2000} \leqslant U_1 < \frac{p_k \widehat{N}_1}{2000}, \qquad p_k = (1 + o(1)) N_2.
   $$

   When $U_1 > \widehat{N}_1 / 500$, [U1_bounds](#moduli_syndrome::ineq::U1_bounds) implies $2 < r_0 < p_k / 2$. Applying Bertrand's postulate<sup>[Hardy_Wright_2008](references.md#references::ref::Hardy_Wright_2008)</sup> to $\lfloor r_0 \rfloor \geqslant 2$ yields an odd prime $p^\ast$ with $r_0 < \lfloor r_0 \rfloor + 1 \leqslant p^\ast < 2 \lfloor r_0 \rfloor \leqslant 2 r_0 < p_k$, so $p^\ast \mid U_1$. Since $k \geqslant 2$ implies $3 \mid U_1$ and $\widehat{N}_1 \in [N_1, N_1 + 2]$, the three branches in [moduli_W1_W2](#moduli_syndrome::def::moduli_W1_W2) satisfy
   $$
   \frac{N_1}{2000} \leqslant W_1 \leqslant \frac{N_1 + 2}{501} \leqslant \frac{N_1}{500}, \qquad
   \frac{U_1}{3} \in \left(\frac{N_1}{1503},\, \frac{N_1 + 2}{1500}\right], \qquad
   \frac{U_1}{p^\ast} \in \left(\frac{\widehat{N}_1}{2000},\, \frac{\widehat{N}_1}{1000}\right),
   $$
   so $W_1 \in [N_1 / 2000, N_1 / 500]$ in every case and $W_1$ is odd and squarefree. Deleting at most one prime factor multiplies $\rho(U_1) / U_1$ by less than $2$, while $\omega(U_1) = \pi(p_k) - 1 = (1 + o(1)) N_2 / N_3$ by [U1_bounds](#moduli_syndrome::ineq::U1_bounds) and the prime number theorem. Combining [quad_residue_count](#moduli_syndrome::def::quad_residue_count) with Mertens' theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup> yields $\prod_{p \mid W_1} (1 + 1/p) = O(N_3) = \exp(O(\log N_3))$, establishing the stated asymptotic for $\rho(W_1) / W_1$.

2. **Verification modulus range, divisibility, and cost.**
   By construction, $W_1 \mid W_2$ and $W_2$ is the odd primorial up to $p_m$ divided by at most one prime $\leqslant p_k$. Minimality of $p_m$ gives $W_2 / p_m < \widehat{N}_1^{2 c + 11} \leqslant W_2$, whence
   $$
   \vartheta(p_{m - 1}) - \log(2 p_k) < (2 c + 11) \log \widehat{N}_1 \leqslant \vartheta(p_m).
   $$
   Since $\log(2 p_k) = O(N_3) = o(N_2)$ by [U1_bounds](#moduli_syndrome::ineq::U1_bounds) and $\log \widehat{N}_1 = N_2 + o(1)$ by part 2 of [approx_logs](mtm_model.md#mtm_model::prop::approx_logs), the prime number theorem gives $p_m = (2 c + 11 + o(1)) N_2$. For large $N$, this is smaller than the largest prime factor $(20 + o(1)) N_2 N_3$ of $W_3$<sup>[primorial_W3](#moduli_syndrome::def::primorial_W3)</sup>, so $W_1 \mid W_2 \mid W_3$. Moreover,
   $$
   W_2 < p_m \widehat{N}_1^{2 c + 11} \leqslant N_1^{2 c + 12}, \qquad
   \omega(W_2) = \pi(p_m) - O(1) = (2 c + 11 + o(1)) \frac{N_2}{N_3},
   $$
   which implies $2^{\omega(W_2)} = \exp(O(N_2 / N_3)) = N_1^{o(1)}$. Finding all primes up to $p_m = O(N_2)$ and locating $p^\ast$ by trial division, then forming the $O(N_2)$-bit products $W_1$ and $W_2$, takes $\operatorname{poly}(N_2) = o(N_1)$ bit operations and $O(N_2) = o(N_1)$ bits of working space. $\blacksquare$

---

<a id="moduli_syndrome::def::encoding_params"></a>`def::encoding_params` << [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [def::primorial_W3](#moduli_syndrome::def::primorial_W3), [def::moduli_W1_W2](#moduli_syndrome::def::moduli_W1_W2)

**Definition (Encoding Parameters and Aligned Bound $n$).**
Define the quotient $Q$, the $\Theta(N_2)$-scale parameters $R_1, R_2, R_3, R_4$, the syndrome width $B_1$, the packing height $B_2$, the segment length $L_1$, and the aligned bound $n$ by
$$
\begin{aligned}
  Q &:= \frac{W_3}{W_1}, &
  R_1 &:= \lceil N_2 \rceil, &
  R_2 &:= \lceil \log_2 W_1 \rceil, \\
  R_3 &:= \bigl\lceil (3 c + 15) N_2 \bigr\rceil, &
  R_4 &:= \bigl\lceil (3 c + 22) N_2 \bigr\rceil, &
  B_1 &:= 2 R_2 R_3, \\
  B_2 &:= \left\lfloor \frac{N_1}{12 R_4} \right\rfloor, &
  L_1 &:= 2 B_2 W_3 \left\lceil \frac{N + 1}{2 R_1 B_2 W_3} \right\rceil, &
  n &:= R_1 L_1.
\end{aligned}
$$
(As in [approx_logs](mtm_model.md#mtm_model::prop::approx_logs), $\widehat{N}_1, \widehat{N}_2, \widehat{N}_3$ replace $N_1, N_2, N_3$ in the MTM computation.) Then $W_1 \mid W_2 \mid W_3 \mid L_1 \mid n$, $n = (1 + o(1)) N$, and the parameter scales satisfy
$$
R_1, R_2, R_3, R_4 = \Theta(N_2), \qquad
B_1 = \Theta(N_2^2), \qquad
B_2 = \Theta\!\left(\frac{N_1}{N_2}\right).
$$

---

<a id="moduli_syndrome::def::segments_blocks"></a>`def::segments_blocks` << [def::primorial_W3](#moduli_syndrome::def::primorial_W3), [def::moduli_W1_W2](#moduli_syndrome::def::moduli_W1_W2), [def::encoding_params](#moduli_syndrome::def::encoding_params)

**Definition (Segments $\mathcal{S}_s$ and Verification Blocks $\mathcal{B}_j$).**
Partition $[0, n)$ into $R_1$ disjoint *segments* of length $L_1$ and $n / W_2$ disjoint *verification blocks* of length $W_2$:
$$
\mathcal{S}_s := [s L_1, (s + 1) L_1) \quad (0 \leqslant s < R_1), \qquad
\mathcal{B}_j := [j W_2, (j + 1) W_2) \quad (0 \leqslant j < n / W_2).
$$
Each segment $\mathcal{S}_s$ is an exact union of $W_3$-periods, each $W_3$-period is an exact union of verification blocks $\mathcal{B}_j$, and each $\mathcal{B}_j$ is an exact union of $W_2 / W_1$ odd-length $W_1$-subblocks $[i W_1, (i + 1) W_1)$.

---

<a id="moduli_syndrome::def::binary_field_F"></a>`def::binary_field_F` << [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [def::moduli_W1_W2](#moduli_syndrome::def::moduli_W1_W2), [def::encoding_params](#moduli_syndrome::def::encoding_params)

**Definition (Binary Extension Field $F$ and Block-Offset Points $\xi_u$).**
Let $F \cong \mathbb{F}_{2^{R_2}}$ be the binary extension field constructed from an irreducible degree-$R_2$ polynomial over $\mathbb{F}_2$ (found deterministically in $\operatorname{poly}(N_2)$ bit operations via Shoup's algorithm<sup>[Shoup_1990](references.md#references::ref::Shoup_1990)</sup>). Because $W_1 \geqslant 3$ is odd and $R_2 = \lceil \log_2 W_1 \rceil$, we have $W_1 \leqslant 2^{R_2} - 1$. For each offset $u \in \{0, \dotsc, W_1 - 1\}$, let $\xi_u \in F^\times$ denote the nonzero field element whose polynomial coefficients over $\mathbb{F}_2$ are the binary digits of $u + 1$.

---

<a id="moduli_syndrome::def::syndrome_map"></a>`def::syndrome_map` << [def::moduli_W1_W2](#moduli_syndrome::def::moduli_W1_W2), [def::encoding_params](#moduli_syndrome::def::encoding_params), [def::binary_field_F](#moduli_syndrome::def::binary_field_F)

**Definition (Linear Syndrome Map $\Phi$).**
Define the $\mathbb{F}_2$-linear *syndrome map* $\Phi : \mathbb{F}_2^{W_1} \to F^{2 R_3} \cong \mathbb{F}_2^{B_1}$ by
$$
\Phi(v) := \left(\sum_{u = 0}^{W_1 - 1} v_u \xi_u^{\ell}\right)_{0 \leqslant \ell < 2 R_3}, \qquad
v = (v_0, \dotsc, v_{W_1 - 1}) \in \mathbb{F}_2^{W_1}.
$$
Write $\phi(u) := \Phi(e_u) \in \mathbb{F}_2^{B_1}$ for the $u$-th basis column ($e_u \in \mathbb{F}_2^{W_1}$), and let $\phi_t(u) \in \{0, 1\}$ denote its $t$-th bit for $0 \leqslant t < B_1$.

<p align="center">
  <img src="figures/fig1_hierarchy.png" alt="Multi-scale modulus hierarchy and syndrome map" width="1200" />
</p>

<div align="center">

<small><em>Multi-scale decomposition of $[0, n)$ into $R_1$ segments $\mathcal{S}_s$ of length $L_1$, $W_3$-periods ($W_3 = Q W_1$), verification blocks $\mathcal{B}_j$ of length $W_2$, and $W_1$-subblocks ($W_1 \mid W_2 \mid W_3$), together with the syndrome compression map $\Phi : \mathbb{F}_2^{W_1} \to \mathbb{F}_2^{B_1}$.</em></small>

</div>

---

<a id="moduli_syndrome::lem::syndrome_eval"></a>`lem::syndrome_eval` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [def::moduli_W1_W2](#moduli_syndrome::def::moduli_W1_W2), [def::encoding_params](#moduli_syndrome::def::encoding_params), [def::binary_field_F](#moduli_syndrome::def::binary_field_F), [def::syndrome_map](#moduli_syndrome::def::syndrome_map)

**Lemma (Table-Free Syndrome Column Evaluation).**
Given any offset $u \in \{0, \dotsc, W_1 - 1\}$, a deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> evaluates $\phi(u) \in \mathbb{F}_2^{B_1}$<sup>[syndrome_map](#moduli_syndrome::def::syndrome_map)</sup> on the fly in $O(R_3 R_2^2) = O(N_2^3)$ bit operations and $O(B_1) = O(N_2^2)$ bits of working space, using no lookup table.

**Proof.**
Form $\xi_u \in F^\times$<sup>[binary_field_F](#moduli_syndrome::def::binary_field_F)</sup> directly from the binary expansion of $u + 1$, initialize $z_0 := 1 \in F$, and compute $z_{\ell + 1} := z_\ell \cdot \xi_u$ in $F \cong \mathbb{F}_{2^{R_2}}$ for $\ell = 0, \dotsc, 2 R_3 - 2$. Each multiplication in $F$ via schoolbook polynomial arithmetic modulo the fixed irreducible degree-$R_2$ polynomial takes $O(R_2^2)$ bit operations and $O(R_2)$ bits of scratch space. Across all $2 R_3$ powers, the total cost is $O(R_3 R_2^2) = O(N_2^3)$ bit operations and $O(B_1)$ bits of space by [encoding_params](#moduli_syndrome::def::encoding_params). $\blacksquare$
