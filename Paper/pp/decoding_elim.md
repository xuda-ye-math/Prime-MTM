---
namespace: decoding_elim
imports:
  - mtm_model.md
  - moduli_syndrome.md
---

# Table-Free Syndrome Decoding and Amortized Square-Multiple Elimination

This module proves deterministic table-free decoding of binary syndromes over $F \cong \mathbb{F}_{2^{R_2}}$ via Berlekamp–Massey synthesis and Frobenius trace splitting, proves linear-time merging of disjoint gap-encoded ascending streams via a bit-potential argument, and combines them across dyadic multiplier bands to eliminate all odd square multiples $a^2 p$ ($a \geqslant A_0$) from a compressed tape interval.

---

<a id="decoding_elim::def::syndrome_decoder"></a>`def::syndrome_decoder` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [moduli_syndrome::def::binary_field_F](moduli_syndrome.md#moduli_syndrome::def::binary_field_F), [moduli_syndrome::def::syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map)

**Definition (Table-Free Syndrome Decoder $\mathcal{D}$).**
A *table-free syndrome decoder* is a deterministic MTM procedure $\mathcal{D}$ mapping any syndrome $z \in \mathbb{F}_2^{B_1}$<sup>[syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map)</sup> to an ascending list of at most $R_3$ positions in $\{0, \dotsc, W_1 - 1\}$<sup>[encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)</sup> without precomputing a lookup table over $F$.

---

<a id="decoding_elim::lem::table_free_decode"></a>`lem::table_free_decode` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [moduli_syndrome::def::binary_field_F](moduli_syndrome.md#moduli_syndrome::def::binary_field_F), [moduli_syndrome::def::syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map), [def::syndrome_decoder](#decoding_elim::def::syndrome_decoder)

**Lemma (Table-Free BCH Decoding via Trace Splitting).**
There exists a deterministic table-free syndrome decoder $\mathcal{D}$<sup>[syndrome_decoder](#decoding_elim::def::syndrome_decoder)</sup> running in $O(R_2^4 R_3^2)$ bit operations and $O(B_1)$ bits of working space such that:

1. *(Exact recovery up to weight $R_3$.)* If $z = \Phi(v)$<sup>[syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map)</sup> for some $v \in \mathbb{F}_2^{W_1}$ with Hamming weight $\operatorname{wt}(v) \leqslant R_3$, then $\mathcal{D}(z)$ returns the exact support of $v$.
2. *(Bounded output for arbitrary syndromes.)* For every $z \in \mathbb{F}_2^{B_1}$, $\mathcal{D}(z)$ returns at most $R_3$ positions, and $\mathcal{D}(0)$ is empty.

**Proof.**
If $z = 0$, return the empty list immediately. Otherwise view $z = (z_0, \dotsc, z_{2 R_3 - 1}) \in F^{2 R_3}$<sup>[binary_field_F](moduli_syndrome.md#moduli_syndrome::def::binary_field_F)</sup>.

1. **Exact recovery up to weight $R_3$.**
   Run Berlekamp–Massey<sup>[Berlekamp_1968](references.md#references::ref::Berlekamp_1968), [Massey_1969](references.md#references::ref::Massey_1969)</sup> over $F$ on $(z_0, \dotsc, z_{2 R_3 - 1})$ in $O(R_3^2 R_2^2)$ bit operations to compute a minimal recurrence $\Lambda(X) \in F[X]$ with $\Lambda(0) = 1$ and degree $r \leqslant 2 R_3$. When $z = \Phi(v)$ has support $\{u_1, \dotsc, u_\ell\}$ with $1 \leqslant \ell \leqslant R_3$, the locator and evaluator polynomials
   $$
   \Lambda_v(X) := \prod_{k = 1}^{\ell} (1 - \xi_{u_k} X), \qquad
   \Omega(X) := \sum_{k = 1}^{\ell} \prod_{j \neq k} (1 - \xi_{u_j} X)
   $$
   satisfy the key equation
   $$
   \sum_{j = 0}^{2 R_3 - 1} z_j X^j \equiv \frac{\Omega(X)}{\Lambda_v(X)} \pmod{X^{2 R_3}}.
   $$
   Because the elements $\xi_u \in F^\times$ are nonzero and pairwise distinct, $\Omega(\xi_{u_k}^{-1}) = \prod_{j \neq k} (1 - \xi_{u_j} \xi_{u_k}^{-1}) \neq 0$ for every $k$, so $\gcd(\Omega, \Lambda_v) = 1$ in characteristic $2$, forcing $\Lambda = \Lambda_v$ and $r = \ell \leqslant R_3$.

   - **Deterministic trace-splitting factorization.**
     Form the reciprocal polynomial $\widetilde{\Lambda}(X) := X^r \Lambda(1 / X)$ and fix an $\mathbb{F}_2$-basis $a_1, \dotsc, a_{R_2}$ of $F$. For $k = 1, \dotsc, R_2$ and each current factor $f(X)$, compute the trace polynomial
     $$
     \operatorname{Tr}_k(X) := \sum_{i = 0}^{R_2 - 1} (a_k X)^{2^i} \bmod f(X)
     $$
     and split $f(X)$ via $\gcd(f, \operatorname{Tr}_k)$ and $\gcd(f, \operatorname{Tr}_k + 1)$. For any two distinct roots $\xi_1 \neq \xi_2 \in F$, the absolute trace $\beta \mapsto \operatorname{Tr}_{F / \mathbb{F}_2}(\beta (\xi_1 - \xi_2))$ is not identically zero on $F$ and therefore separates $\xi_1$ and $\xi_2$ for some basis element $a_k$.

     Any nonlinear irreducible factor whose roots outside $F$ fail to map into $\mathbb{F}_2$ under $\operatorname{Tr}_k$ is discarded, strictly lowering the degree sum below $r$. Each factor $f$ of degree $d$ requires $R_2 - 1$ squarings modulo $f$ in $O(d^2 R_2^3)$ bit operations plus GCDs in $O(d^2 R_2^2)$ bit operations.

     Across all $R_2$ basis elements, since $\sum d^2 \leqslant (\sum d)^2 \leqslant R_3^2$, factorization takes $O(R_2^4 R_3^2)$ bit operations and $O(R_3 R_2) = O(B_1)$ bits of space. Decoding the integer encodings $w \in [1, W_1]$ of the $r$ linear roots $\xi_{u_k}$ yields the exact sorted support $u_k := w - 1$.

2. **Bounded output and self-verification.**
   Before factoring, reject and return the empty list if $r = 0$, $r > R_3$, $\Lambda(0) \neq 1$, or $\gcd(\Lambda, \Lambda') \neq 1$ (since $F$ is perfect, $\gcd(\Lambda, \Lambda') = 1$ certifies squarefreeness).

   After trace splitting, reject unless $\widetilde{\Lambda}$ splits completely into $r$ distinct linear roots in $F$ whose integer encodings lie in $[1, W_1]$ and satisfy $\sum_{k = 1}^r \phi(u_k) = z$ (checked via [syndrome_eval](moduli_syndrome.md#moduli_syndrome::lem::syndrome_eval) in $O(R_3^2 R_2^2)$ bit operations). Thus every call returns at most $R_3$ positions and $\mathcal{D}(0) = \emptyset$. $\blacksquare$

---

<a id="decoding_elim::def::gap_stream"></a>`def::gap_stream` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)

**Definition (Gap-Encoded Ascending Stream and Prime Tape $\mathcal{P}$).**
For an ascending integer sequence $x_1 < \dotsb < x_m$ inside $[X, X')$, its *gap-encoded representation* writes $(x_1;\, \delta_2, \dotsc, \delta_m)$ with consecutive gaps $\delta_k := x_k - x_{k - 1} \geqslant 1$ in binary without leading zeros. By Jensen's inequality for $t \mapsto \log_2(t + 1)$, its bit length is at most
$$
O\bigl(\log(X' + 2)\bigr) + m \left(\log_2\!\left(\frac{X' - X}{m} + 1\right) + 3\right).
$$
For any threshold $X \leqslant n$<sup>[encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)</sup>, we denote by $\mathcal{P}$ a work tape storing all discovered primes $p < X$ in gap-encoded form, which occupies $O(N N_2 / N_1)$ bits.

---

<a id="decoding_elim::lem::lsb_countdown"></a>`lem::lsb_countdown` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm)

**Lemma (Amortized LSB-First Stripped Countdown Register).**
Maintain a positive integer register $D$ initialized to $D_{\mathrm{init}} \geqslant 1$ on a dedicated MTM work tape<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> least-significant-bit (LSB) first with dynamic leading-zero stripping and a most-significant-bit (MSB) sentinel, with the head resting at the LSB of $D$. Over any sequence of $k$ operations, where operation $j$ receives a positive binary integer $\delta_j$ of bit length $b_j$ and either:

1. *(In-place subtraction.)* Tests whether $\delta_j < D$, $\delta_j = D$, or $\delta_j > D$, replacing $D$ by $D - \delta_j$ (stripped) when $\delta_j \leqslant D$, and leaving the prior value $d < \delta_j$ on a scratch tape when $\delta_j > D$; or
2. *(Overwrite reset.)* Overwrites $D$ with a positive integer of bit length at most $b_j$;

the total worst-case bit time is $O\bigl(\log(D_{\mathrm{init}} + 2) + \sum_{j = 1}^{k} (b_j + 1)\bigr)$ and the working space is $O\bigl(\log(D_{\mathrm{init}} + 2) + \max_j b_j\bigr)$ bits.

**Proof.**
Let $C_1 \geqslant 1$ bound head steps per visited bit during subtraction, borrow propagation, MSB-zero stripping, overwrite, and head return, and define the nonnegative potential

<a id="decoding_elim::eq::potential"></a>`eq::potential`
$$
\Psi(D) := C_1 \bigl(\#\{\text{0-bits in } D\} + \operatorname{len}(D)\bigr) \geqslant 0,
$$

with $\Psi(D_{\mathrm{init}}) = O(\log(D_{\mathrm{init}} + 2))$.

1. **In-place subtraction.**
   Copy the lowest $b_j$ bits of $D$ to a scratch tape in $O(b_j)$ steps and subtract $\delta_j$ from $D$ in place, LSB first.

   When $\delta_j \leqslant D$, no borrow passes the MSB sentinel. Updating the lowest $b_j$ bits takes at most $C_1 b_j$ steps and adds at most $b_j$ zero bits.

   A borrow chain visiting $t \geqslant 1$ bits above $b_j$ flips $t - 1$ zero bits to $1$ and one $1$-bit to $0$, so actual steps plus $\Delta \Psi$ from the borrow chain are at most $C_1 t + C_1 (2 - t) = 2 C_1 = O(1)$; stripping $u$ newly created MSB zeros takes at most $C_1 u$ steps and reduces $\operatorname{len}(D)$ by $u$.

   If $\delta_j > D$, then $\operatorname{len}(D) \leqslant b_j$, so the borrow hits the MSB sentinel at position at most $b_j$ in $O(b_j)$ steps, while the scratch tape holds the complete prior value $d < \delta_j$.

2. **Overwrite reset.**
   Writing a positive integer of bit length at most $b_j$ takes $O(b_j + 1)$ steps and increases [potential](#decoding_elim::eq::potential) by at most $2 C_1 b_j$.

Summing actual steps plus $\Delta \Psi(D) = O(b_j + 1)$ over all $k$ operations telescopes against $\Psi(D_{\mathrm{init}})$ and yields $O\bigl(\log(D_{\mathrm{init}} + 2) + \sum_{j = 1}^{k} (b_j + 1)\bigr)$ bit operations within the stated space. $\blacksquare$

---

<a id="decoding_elim::lem::gap_merge"></a>`lem::gap_merge` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [def::gap_stream](#decoding_elim::def::gap_stream)

**Lemma (Linear-Time Potential-Amortized Gap Stream Merge).**
Two disjoint nonempty gap-encoded ascending streams<sup>[gap_stream](#decoding_elim::def::gap_stream)</sup> inside $[X, X')$ of combined bit length $L$ can be merged into one gap-encoded ascending stream on a deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> in $O(\log(X' + 2) + L)$ bit operations and $O(\log(X' + 2) + L)$ bits of working space.

**Proof.**
Write the two streams as $(x_1; \dotsc)$ and $(y_1; \dotsc)$. Emit $\min(x_1, y_1)$, store a $1$-bit flag identifying the winning stream, and initialize an LSB-first stripped countdown register $D_0 := |x_1 - y_1| \geqslant 1$<sup>[lsb_countdown](#decoding_elim::lem::lsb_countdown)</sup>. The loop invariant is that if the winning stream stands at $x$, the other stands at $x + D_0$ with $D_0 \geqslant 1$.

While both streams are active, read the next gap $\delta$ (of bit length $b_\delta$) from the winning stream and apply part 1 of [lsb_countdown](#decoding_elim::lem::lsb_countdown) to $D_0$:

- **No borrow past MSB ($\delta < D_0$).**
  Emit $\delta$; disjointness excludes $\delta = D_0$, so the updated register satisfies $D_0 - \delta \geqslant 1$ and the invariant is preserved.

- **Borrow hits MSB sentinel ($\delta > D_0$).**
  The scratch tape holds the complete prior value $d < \delta$ of $D_0$. Emit $d \geqslant 1$, flip the winning-stream flag, and overwrite $D_0$ with $\delta - d \geqslant 1$ via part 2 of [lsb_countdown](#decoding_elim::lem::lsb_countdown).

Once the winning stream ends, emit $D_0 \geqslant 1$ and copy the remaining gaps from the other stream in $O(\log(X' + 2) + L)$ steps. By [lsb_countdown](#decoding_elim::lem::lsb_countdown), the total cost across all gaps (whose bit lengths sum to $O(L)$) is $O(\log(X' + 2) + L)$ bit operations and working space. $\blacksquare$

---

<a id="decoding_elim::def::dyadic_bands"></a>`def::dyadic_bands` << [moduli_syndrome::def::primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)

**Definition (Base Threshold $n_0$ and Dyadic Multiplier Bands).**
Set $n_0 := W_3 \lceil n^{3/5} / W_3 \rceil$<sup>[primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3)</sup>. For an interval $[X, X') \subset [n_0, n)$ and an integer multiplier threshold $A_0 \geqslant 3$, set $r_0 := \lfloor (\log_2 X) / 4 \rfloor$ and partition all odd multipliers $a \in [A_0, \sqrt{X'}]$ into the *dyadic bands*
$$
\begin{aligned}
  \mathcal{A}_r &:= \bigl\{a \text{ odd} : \max(A_0, 2^r + 1) \leqslant a \leqslant \min(2^{r + 1}, X^{1/4})\bigr\}, \qquad 1 \leqslant r \leqslant r_0,\; 2^{r + 1} \geqslant A_0, \\
  \mathcal{A}_0 &:= \bigl\{a \text{ odd} : \max(A_0, \lfloor X^{1/4} \rfloor + 1) \leqslant a \leqslant \sqrt{X'}\bigr\}.
\end{aligned}
$$
For each odd $a \geqslant A_0$, define the pairwise-disjoint *square-multiple run* $\mathcal{R}_a := \{a^2 p \in [X, X') : p \geqslant 3 \text{ prime}\}$.

---

<a id="decoding_elim::prop::amortized_elim"></a>`prop::amortized_elim` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [moduli_syndrome::def::primorial_W3](moduli_syndrome.md#moduli_syndrome::def::primorial_W3), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [moduli_syndrome::def::syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map), [def::gap_stream](#decoding_elim::def::gap_stream), [def::dyadic_bands](#decoding_elim::def::dyadic_bands)

**Proposition (Amortized Odd-Square Multiple Elimination).**
Fix $[X, X') \subset [n_0, n)$<sup>[dyadic_bands](#decoding_elim::def::dyadic_bands)</sup> with $W_3 \mid X, X'$ and $\Delta := X' - X$ satisfying $X / N_1 \leqslant \Delta \leqslant 8 X$. Let $A_0 \geqslant 3$ be an integer, and suppose the gap-encoded prime tape $\mathcal{P}$<sup>[gap_stream](#decoding_elim::def::gap_stream)</sup> holds all primes $p < X' / A_0^2$ (for $A_0 = 3$, all primes $p < X$ suffice).

Given $\mathcal{P}$ and the compressed $W_1$-block tape for $[X, X')$, a deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> XORs $\phi(a^2 p \bmod W_1)$<sup>[syndrome_map](moduli_syndrome.md#moduli_syndrome::def::syndrome_map)</sup> into the $W_1$-block encoding of every odd square multiple $a^2 p \in [X, X')$ with $a \geqslant A_0$ odd and $p \geqslant 3$ prime with worst-case cost
$$
\text{time } O\!\left(\frac{X N_2}{A_0 N_1} + \frac{\Delta N_2^3}{N_1}\right) \text{ bit operations}, \qquad
\text{working space } O\!\left(\frac{\Delta N_2}{N_1} + \frac{\Delta B_1}{W_1}\right) \text{ bits.}
$$

**Proof.**
Initialize an empty gap-encoded accumulator $\mathcal{M}$ and process the bands [dyadic_bands](#decoding_elim::def::dyadic_bands) in three phases.

1. **Dyadic bands $\mathcal{A}_r$ ($1 \leqslant r \leqslant r_0$, $r$ descending).**
   Iterate $r$ downward from $r_0$ to the least $r_{\min} \geqslant 1$ with $2^{r_{\min} + 1} \geqslant A_0$, skipping empty bands (all are empty if $A_0 > X^{1/4}$). For each $a \in \mathcal{A}_r$, $a^2 p \in [X, X')$ holds if and only if $p \in [\beta_a, \beta_a')$, where $\beta_a := \lceil X / a^2 \rceil$ and $\beta_a' := \lceil X' / a^2 \rceil$. Since $\Delta / a^2 \geqslant X^{1/2} / N_1 \geqslant n^{3/10} / N_1$, the Brun–Titchmarsh theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup> gives $|\mathcal{R}_a| = O(\Delta / (a^2 N_1))$.

   Scanning the prefix of $\mathcal{P}$ up to $\beta_a' < 9 X / a^2 + 1$ with two LSB-first stripped countdown registers $\beta_a - p$ and $\beta_a' - p$ takes $O(X N_2 / (a^2 N_1) + N_1^2)$ bit operations by [lsb_countdown](#decoding_elim::lem::lsb_countdown), and scaling gaps $\delta_k$ by $a^2$ takes $O(r N_2 \Delta / (a^2 N_1))$ bit operations. Summing over $a \in \mathcal{A}_r$ yields
   $$
   O\!\left(\frac{X N_2}{2^r N_1} + \frac{r N_2 \Delta}{2^r N_1} + 2^r N_1^2\right)
   $$
   bit operations.

   - **Band merge and accumulator fold.**
     Merge the $|\mathcal{A}_r| \leqslant 2^r$ pairwise-disjoint runs into one stream $\mathcal{G}_r$ in at most $r$ binary passes via [gap_merge](#decoding_elim::lem::gap_merge). At any intermediate pass with $k \leqslant 2^r$ nonempty runs summing to $m_r = O(\Delta / (2^r N_1))$ elements, Jensen's inequality<sup>[gap_stream](#decoding_elim::def::gap_stream)</sup> bounds their combined bit length by
     $$
     O(2^r N_1) + m_r \left(\log_2\!\left(\frac{k \Delta}{m_r} + 1\right) + 3\right)
     = O\!\left(2^r N_1 + \frac{\Delta (r + N_2)}{2^r N_1}\right)
     = O\!\left(\frac{\Delta N_2}{N_1}\right) \text{ bits.}
     $$
     Because $r$ descends, $|\mathcal{M}| = \sum_{j = r + 1}^{r_0} m_j = O(\Delta / (2^r N_1))$, so merging $\mathcal{G}_r$ into $\mathcal{M}$ and summing over $r_{\min} \leqslant r \leqslant r_0$ ($2^{r_{\min}} \asymp A_0$) takes $O(X N_2 / (A_0 N_1) + \Delta N_2 / N_1)$ bit operations and $O(\Delta N_2 / N_1)$ bits of space.

2. **Tail band $\mathcal{A}_0$ ($a > X^{1/4}$).**
   Every prime $p \geqslant 3$ with $a^2 p < X'$ for some $a \in \mathcal{A}_0$ satisfies
   $$
   p < \frac{X'}{\max(A_0^2, X^{1/2})} \leqslant \frac{X'}{A_0^2}, \qquad
   \#\bigl\{(a, p) : a \in \mathcal{A}_0,\, p \geqslant 3 \text{ prime},\, a^2 p < X'\bigr\}
   \leqslant \sum_{p < 9 X^{1/2}} \sqrt{\frac{X'}{p}} = O(X^{3/4}),
   $$
   so every such $p$ lies on $\mathcal{P}$. Scan odd primes $p \geqslant 3$ in that prefix once, testing $p A_0^2 < X'$ and $p^2 X < (X')^2$ purely in integers, compute the starting odd $a \in \mathcal{A}_0$ via $\lceil \sqrt{X / p} \rceil$, and enumerate all odd $a \in \mathcal{A}_0$ with $X \leqslant a^2 p < X'$.

   Generating, merge-sorting, and merging into $\mathcal{M}$ (bypassing [gap_merge](#decoding_elim::lem::gap_merge) whenever a stream is empty) take $O(\Delta N_2 / N_1)$ bit operations and working space.

3. **Single linear syndrome-XOR pass.**
   The merged stream $(x_1; \delta_2, \dotsc, \delta_m)$ contains $m = O(\Delta / N_1)$ odd square multiples in $[X, X')$. Scanning it once alongside the compressed tape divides each $b_k$-bit gap $\delta_k$ by $W_1$ in $O((b_k + N_2) N_2)$ bit operations to update $u_k := (u_{k - 1} + r_k) \bmod W_1$.

   Advancing the tape head across $\Delta / W_1$ blocks of $B_1$ bits via [lsb_countdown](#decoding_elim::lem::lsb_countdown) takes $O(\Delta B_1 / W_1 + \Delta N_2 / N_1)$ bit operations, and computing and XORing $\phi(u_k)$ on the fly costs $O(N_2^3)$ bit operations per item via [syndrome_eval](moduli_syndrome.md#moduli_syndrome::lem::syndrome_eval), totaling $O(\Delta N_2^3 / N_1)$ bit operations. $\blacksquare$
