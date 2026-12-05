---
namespace: field_carry
imports:
  - mtm_model.md
  - moduli_syndrome.md
---

# Quartic Extension Arithmetic, Geometric Transforms, and Exact Carry Detection

This module constructs the quartic extension field $K \cong \mathbb{F}_{p_0^4}$ over a base prime $p_0 \asymp n^{1/3}$, proves Kronecker reduction from polynomial multiplication in $K[Y]$ to sub-$M \log M$ integer multiplication, establishes Bluestein geometric evaluation and interpolation at powers of a primitive root $q \in K^\times$, and proves the exact base-$2^b$ digit-sum carry detection lemma.

---

<a id="field_carry::def::quartic_field_K"></a>`def::quartic_field_K` << [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)

**Definition (Quartic Field $K$, Primitive Root $q$, and Kronecker Width $B_3$).**
Let $p_0 \in [n^{1/3}, 2 n^{1/3}]$ be the smallest prime at least $n^{1/3}$<sup>[encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)</sup>, let $P_4(\zeta) \in \mathbb{F}_{p_0}[\zeta]$ be an irreducible degree-$4$ polynomial, and define the quartic extension field
$$
K := \mathbb{F}_{p_0}[\zeta] / (P_4(\zeta)) \cong \mathbb{F}_{p_0^4},
$$
together with a primitive root $q \in K^\times$. Represent each element of $K$ by $4$ integer residues in $[0, p_0)$ of combined width $4 \lceil \log_2 p_0 \rceil = \Theta(N_1)$ bits, and define the *Kronecker slice width*
$$
B_3 := \bigl\lceil \log_2(32 n p_0^2) \bigr\rceil + 1 = \Theta(N_1).
$$
Notice that $|K^\times| = p_0^4 - 1 \geqslant n^{4/3} - 1 > 8 n$ for all sufficiently large $N$.

---

<a id="field_carry::lem::K_poly_mul"></a>`lem::K_poly_mul` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [mtm_model::as::sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [def::quartic_field_K](#field_carry::def::quartic_field_K)

**Lemma (Construction of $K$ and Kronecker Multiplication in $K[Y]$).**
For all sufficiently large $N$:

1. *(Field construction.)* A deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> constructs $(p_0, P_4, q)$<sup>[quartic_field_K](#field_carry::def::quartic_field_K)</sup> in $n^{1/3 + o(1)}$ bit operations and $n^{1/3 + o(1)}$ bits of working space.
2. *(Polynomial multiplication.)* For any $1 \leqslant J \leqslant 8 n$, two polynomials in $K[Y]$ of degree less than $J$ can be multiplied in worst-case bit time
   $$
   M_K(J) \leqslant M_{\mathbb{Z}}(7 J B_3) + O(J N_1 N_2)
   $$
   and $O(J N_1^2)$ bits of working space, where $M_{\mathbb{Z}}(\cdot)$ is the integer-multiplication bound<sup>[sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul)</sup>.

**Proof.**

1. **Field construction.**
   Test consecutive integers starting from $\lceil n^{1/3} \rceil$ via AKS<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup> to find the least prime $p_0 \geqslant n^{1/3}$. By Bertrand's postulate<sup>[Hardy_Wright_2008](references.md#references::ref::Hardy_Wright_2008)</sup>, $p_0 \leqslant 2 n^{1/3}$, so this search takes $O(n^{1/3} N_1^c)$ bit operations and $N_1^{O(1)}$ bits of space. Construct an irreducible quartic $P_4(\zeta) \in \mathbb{F}_{p_0}[\zeta]$ via Shoup's algorithm<sup>[Shoup_1990](references.md#references::ref::Shoup_1990)</sup> in $O(p_0^{1/2} N_1^{O(1)}) = O(n^{1/6 + o(1)})$ bit operations.

   - **Factoring $|K^\times|$ and finding $q$.**
     Factor $p_0^4 - 1 = (p_0 - 1)(p_0 + 1)(p_0^2 + 1)$ completely by trial division up to $p_0$ in $O(n^{1/3} N_1^2)$ bit operations; any remaining cofactor $> 1$ of $p_0^2 + 1$ is prime because $\sqrt{p_0^2 + 1} < p_0 + 1$. Then locate a primitive root $q \in K^\times$ via Shparlinski's deterministic algorithm<sup>[Shparlinski_1996](references.md#references::ref::Shparlinski_1996)</sup> in $(p_0^4)^{1/4 + o(1)} = n^{1/3 + o(1)}$ bit operations and $n^{1/3 + o(1)}$ bits of working space.

2. **Polynomial multiplication.**
   Given $f_1(Y), f_2(Y) \in K[Y]$ of degree less than $J \leqslant 8 n$, write
   $$
   f_1(Y) = \sum_{k = 0}^{J - 1} \sum_{a = 0}^{3} u_{k, a} \zeta^a Y^k, \qquad 0 \leqslant u_{k, a} < p_0,
   $$
   and similarly for $f_2(Y)$. Substitute $\zeta \mapsto 2^{B_3}$ and $Y \mapsto 2^{7 B_3}$ sequentially to obtain two integers of at most $7 J B_3$ bits. Each unreduced $(\zeta^a Y^k)$-coefficient ($0 \leqslant a \leqslant 6$) sums at most $4 J \leqslant 32 n$ products of integers strictly below $p_0$, hence is strictly less than $32 n p_0^2 < 2^{B_3}$ by [quartic_field_K](#field_carry::def::quartic_field_K), preventing inter-slice carries.

   - **Integer product and reduction.**
     Multiplying these two integers via [sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul) takes $M_{\mathbb{Z}}(7 J B_3)$ bit operations and $O(J B_3 \log(J B_3)) = O(J N_1^2)$ bits of working space. Reducing each unpacked slice modulo $p_0$ and modulo $P_4(\zeta)$ via Barrett reduction using baseline multiplication<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup> takes $O(N_1 N_2)$ bit operations per slice, giving the claimed bound. $\blacksquare$

---

<a id="field_carry::lem::geometric_transform"></a>`lem::geometric_transform` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [mtm_model::as::sub_nlogn_mul](mtm_model.md#mtm_model::as::sub_nlogn_mul), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [def::quartic_field_K](#field_carry::def::quartic_field_K)

**Lemma (Geometric Evaluation and Interpolation Over $K$).**
For any $1 \leqslant J \leqslant 4 n$, a deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> can evaluate a polynomial in $K[Y]$ of degree less than $J$ at $1, q, \dotsc, q^{J - 1}$<sup>[quartic_field_K](#field_carry::def::quartic_field_K)</sup>, or interpolate it from those values, in worst-case bit time
$$
O\bigl(M_K(2 J) + J N_1 N_2 + N_1 N_2^2\bigr)
$$
and $O(J N_1^2)$ bits of working space, where $M_K(\cdot)$ is the $K[Y]$-multiplication bound of [K_poly_mul](#field_carry::lem::K_poly_mul).

**Proof.**

1. **Multipoint evaluation via Bluestein's chirp identity.**
   Compute $q^{-1} \in K^\times$ once via degree-$4$ extended GCD and half-GCD inversion in $\mathbb{F}_{p_0}$ in $O(N_1 N_2^2)$ bit operations, then generate the chirp powers $q^{-k(k - 1)/2}$ ($0 \leqslant k < J$) and $q^{k(k - 1)/2}$ ($0 \leqslant k < 2 J - 1$) sequentially via baseline multiplication<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup> in $O(J N_1 N_2)$ bit operations. By the identity
   $$
   i j = \binom{i + j}{2} - \binom{i}{2} - \binom{j}{2},
   $$
   evaluating $f(Y) = \sum_{j = 0}^{J - 1} c_j Y^j$ at $Y = q^i$ reduces to scaling coefficients by $q^{-\binom{j}{2}}$, multiplying two polynomials of degree less than $2 J$ in $K[Y]$, and rescaling outputs by $q^{-\binom{i}{2}}$. By part 2 of [K_poly_mul](#field_carry::lem::K_poly_mul), this takes $O(M_K(2 J) + J N_1 N_2 + N_1 N_2^2)$ bit operations and $O(J N_1^2)$ bits of space.

2. **Interpolation via the $q$-binomial polynomial.**
   Given values $y_0, \dotsc, y_{J - 1} \in K$, define $P_q(Y) := \prod_{j = 0}^{J - 1} (Y - q^j)$ following Bostan–Schost<sup>[Bostan_Schost_2005](references.md#references::ref::Bostan_Schost_2005)</sup>. Because $\operatorname{ord}(q) = p_0^4 - 1 > 4 n \geqslant J$<sup>[quartic_field_K](#field_carry::def::quartic_field_K)</sup>, every factor $q^m - 1$ ($1 \leqslant m \leqslant J$) is nonzero. Both the coefficients of $P_q(Y)$ and the barycentric weights $w_j := 1 / P_q'(q^j)$ therefore satisfy sequential one-step recurrences using $O(J)$ field multiplications and one Montgomery batch inversion<sup>[Montgomery_1987](references.md#references::ref::Montgomery_1987)</sup> in $K$.

   - **Inversion and Lagrange product.**
     The single inversion in $K$ reduces via degree-$4$ extended GCD to $O(1)$ half-GCD inversions in $\mathbb{F}_{p_0}$, costing $O(N_1 N_2^2)$ bit operations. Expanding $(Y - q^j)^{-1} = -q^{-j} \sum_{k \geqslant 0} q^{-k j} Y^k$ inside the Lagrange formula
     $$
     f(Y) \equiv P_q(Y) \sum_{j = 0}^{J - 1} \frac{y_j w_j}{Y - q^j} \pmod{Y^J}
     $$
     reduces interpolation to one chirp evaluation at $q^{-k}$ (part 1) and one degree-$(< 2 J)$ product with $P_q(Y)$ via part 2 of [K_poly_mul](#field_carry::lem::K_poly_mul), matching the stated time and space bounds. $\blacksquare$

---

<a id="field_carry::def::base_2b_packing"></a>`def::base_2b_packing`

**Definition (Base-$2^b$ Slot Packing and Companion Sum).**
For integers $b \geqslant 1$, $L \geqslant 1$, and nonnegative slot values $C_0, \dotsc, C_{L - 1} \in \mathbb{Z}_{\geqslant 0}$, define the *base-$2^b$ packed integer* $I$ and its *unweighted companion sum* $E$ by
$$
I := \sum_{j = 0}^{L - 1} C_j 2^{b j}, \qquad E := \sum_{j = 0}^{L - 1} C_j.
$$
Let $I = \sum_{j \geqslant 0} d_j 2^{b j}$ with $0 \leqslant d_j < 2^b$ denote the unique base-$2^b$ digit expansion of $I$.

---

<a id="field_carry::lem::carry_detection"></a>`lem::carry_detection` << [def::base_2b_packing](#field_carry::def::base_2b_packing)

**Lemma (Exact Digit-Sum Carry Detection).**
For every base-$2^b$ packing $(I, E)$ with base-$2^b$ digits $(d_j)_{j \geqslant 0}$<sup>[base_2b_packing](#field_carry::def::base_2b_packing)</sup>,
$$
\sum_{j \geqslant 0} d_j \leqslant E,
$$
with equality if and only if $C_j < 2^b$ for all $0 \leqslant j < L$; when equality holds, $d_j = C_j$ for all $0 \leqslant j < L$ and $d_j = 0$ for all $j \geqslant L$.

**Proof.**
Extend $C_j := 0$ for $j \geqslant L$, initialize $\gamma_0 := 0$, and define carries $\gamma_{j + 1} \in \mathbb{Z}_{\geqslant 0}$ recursively by
$$
C_j + \gamma_j = d_j + 2^b \gamma_{j + 1} \qquad (j \geqslant 0),
$$
with $\gamma_j = 0$ for all sufficiently large $j$. Summing this identity over all $j \geqslant 0$ and canceling $\sum_{j \geqslant 1} \gamma_j$ yields
$$
E - \sum_{j \geqslant 0} d_j = (2^b - 1) \sum_{j \geqslant 1} \gamma_j \geqslant 0.
$$
Since $2^b - 1 \geqslant 1$ and every $\gamma_j \geqslant 0$, equality holds if and only if $\gamma_j = 0$ for every $j \geqslant 1$, which is equivalent to $C_j = d_j < 2^b$ for all $0 \leqslant j < L$ and $d_j = 0$ for all $j \geqslant L$. $\blacksquare$

---

<a id="field_carry::def::K_packing_map"></a>`def::K_packing_map` << [moduli_syndrome::def::primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [moduli_syndrome::def::syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map), [def::quartic_field_K](#field_carry::def::quartic_field_K), [def::base_2b_packing](#field_carry::def::base_2b_packing)

**Definition (Column Packing in $K[Y]$ and Companion Channel).**
Given a binary sequence $(f_r)_{0 \leqslant r < m}$ with $W_3 \mid m$, set $P := \lceil m / (B_2 W_3) \rceil$<sup>[encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)</sup> and extend $f_r := 0$ for $r \geqslant m$. For each residue column $u \in \{0, \dotsc, W_3 - 1\}$, define the *base-$2^{R_4}$ packed column polynomial*
$$
\widetilde{f}_u(Y) := \sum_{k = 0}^{P - 1} \left(\sum_{j = 0}^{B_2 - 1} f_{(k B_2 + j) W_3 + u}\, 2^{R_4 j}\right) Y^k \in \mathbb{F}_{p_0}[Y] \subset K[Y],
$$
and its *unweighted companion packing* obtained by replacing $2^{R_4 j}$ with $1$. Extend the syndrome bit projections $\phi_t$<sup>[syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map)</sup> by a constant *companion channel* $t = B_1$ with $\phi_{B_1} \equiv 1$, evaluated in two companion runs: one paired with the base-$2^{R_4}$ packing (producing the packed integers $I_{r, B_1}(k)$) and one paired with the unweighted companion packing (producing the unweighted companion sums $E_r(k)$).
