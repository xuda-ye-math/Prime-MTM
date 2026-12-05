---
namespace: batch_counting
imports:
  - mtm_model.md
  - moduli_syndrome.md
---

# Deterministic Batch Prime Counting at Decoupled Spacing

This module adapts the log-approximant sieve of Hirsch–Kessler–Mendlovic to a deterministic MTM to compute all exact verification-block boundary prime counts $\pi(j W_2 - 1)$ ($1 \leqslant j \leqslant n / W_2$) simultaneously in $O(N / N_1^2)$ bit operations and working space.

---

<a id="batch_counting::def::counting_params"></a>`def::counting_params` << [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)

**Definition (Batch Prime-Counting Parameters).**
With $c \geqslant 2$<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup> and aligned bound $n$<sup>[encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)</sup>, define
$$
\lambda := \lceil \log_2(n + 1) \rceil = \Theta(N_1), \qquad
T := \left\lfloor \frac{n}{\lambda^{c + 6}} \right\rfloor, \qquad
z_0 := \lfloor \sqrt{n} \rfloor, \qquad
\Pi_0 := \prod_{p \leqslant z_0} p.
$$

---

<a id="batch_counting::def::legendre_sifted"></a>`def::legendre_sifted` << [def::counting_params](#batch_counting::def::counting_params)

**Definition (Legendre Sifted Count $C(x)$).**
For every $x \in [1, n]$, define the sifted sum
$$
C(x) := \sum_{d \mid \Pi_0} \mu(d) \left\lfloor \frac{x}{d} \right\rfloor,
$$
which counts integers in $[1, x]$ having no prime factor $\leqslant z_0$<sup>[counting_params](#batch_counting::def::counting_params)</sup>. By Legendre's identity<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>,
$$
\pi(x) = C(x) - 1 + \pi\bigl(\min(x, z_0)\bigr).
$$

---

<a id="batch_counting::def::log_approx_series"></a>`def::log_approx_series` << [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [def::counting_params](#batch_counting::def::counting_params)

**Definition (Discrete Logarithm Approximant, Generating Polynomials, and Correction Set).**
For $y \in [1, 2]$, define the truncated rational logarithm series
$$
\ell(y) := 2 \sum_{i = 0}^{\lceil 10 \lambda \rceil - 1} \frac{1}{2 i + 1} \left(\frac{y - 1}{y + 1}\right)^{2 i + 1}.
$$
Writing each integer $x \in [1, 2 n]$ uniquely as $x = 2^a y$ with $a \in \mathbb{Z}_{\geqslant 0}$ and $1 \leqslant y < 2$, define the non-decreasing *logarithm approximant*
$$
f(x) := T a + \left\lfloor \frac{T \ell(y)}{\ell(2)} \right\rfloor,
$$
and set degree bound $D := f(n) = \Theta(n / \lambda^{c + 5})$ and *disagreement radius*
$$
\Delta_0 := \left\lceil \frac{4 n (\lambda + 1)}{T} \right\rceil = O(\lambda^{c + 7}).
$$
Define the formal generating polynomials and prefix sums
$$
H(Z) := \sum_{k = 1}^{n} Z^{f(k)}, \qquad
G(Z) := \prod_{p \leqslant z_0} \bigl(1 - Z^{f(p)}\bigr), \qquad
\widetilde{C}(v) := \sum_{i = 0}^{v} [Z^i]\,\bigl(H(Z) G(Z)\bigr) \quad (0 \leqslant v \leqslant D),
$$
and define the *local correction set* around all $W_2$-block boundaries<sup>[moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2)</sup> by
$$
\mathcal{E} := \bigl\{j W_2 + t : 1 \leqslant j \leqslant n / W_2,\; -\Delta_0 - 1 \leqslant t \leqslant \Delta_0 - 1,\; 1 \leqslant j W_2 + t \leqslant 2 n\bigr\}.
$$

---

<a id="batch_counting::lem::log_approx_agreement"></a>`lem::log_approx_agreement` << [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [def::counting_params](#batch_counting::def::counting_params), [def::legendre_sifted](#batch_counting::def::legendre_sifted), [def::log_approx_series](#batch_counting::def::log_approx_series)

**Lemma (Approximation Accuracy and Disagreement Localization).**
For all sufficiently large $N$:

1. *(Monotonicity and additive error.)* The map $f$<sup>[log_approx_series](#batch_counting::def::log_approx_series)</sup> is non-decreasing on $[1, 2 n]$, satisfies $|f(x) - T \log_2 x| \leqslant 2$ for every $x \in [1, 2 n]$, and is evaluable in $O(\lambda^c)$ bit operations and working space.
2. *(Disagreement window.)* If a pair $(k, d)$ with $1 \leqslant k \leqslant n$ and $d \mid \Pi_0$ disagrees between the two inequalities $k d \leqslant x$ and $f(k) + \sum_{p \mid d} f(p) \leqslant f(x)$ for some $x \in [1, n]$, then $m := k d$ satisfies $m < 2 x \leqslant 2 n$ and $|m - x| \leqslant \Delta_0$.
3. *(Disjoint boundary neighborhoods.)* The intervals $[j W_2 - 1 - \Delta_0,\, j W_2 - 1 + \Delta_0]$ for $1 \leqslant j \leqslant n / W_2$ are pairwise disjoint and contained in $\mathcal{E}$.

**Proof.**

1. **Monotonicity and additive error.**
   For $y \in [1, 2]$, $(y - 1) / (y + 1) \in [0, 1/3]$, so the truncation tail of $\ell(y)$ satisfies $|\log y - \ell(y)| < 3^{-20 \lambda} = o(T^{-1})$. Since $\ell(y)$ is strictly increasing with $0 \leqslant \ell(y) < \ell(2)$ on $[1, 2)$, $f(x)$ is non-decreasing across powers of $2$ and satisfies $|f(x) - T \log_2 x| \leqslant 2$. By [tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), evaluating $f(x)$ takes $O(\lambda^c)$ bit operations and space.

2. **Disagreement window.**
   Since $f(p) \geqslant T$ for every prime $p \geqslant 2$ and $D = f(n) \leqslant T \lambda - 1$ (as $n < 2^\lambda$), any $d \mid \Pi_0$ with $\sum_{p \mid d} f(p) \leqslant D$ satisfies $\omega(d) \leqslant \lambda - 1$; likewise, $d \leqslant n < 2^\lambda$ forces $2^{\omega(d)} \leqslant d < 2^\lambda$, so $\omega(d) \leqslant \lambda - 1$ in either case. Applying part 1 to $k$, $x$, and each prime $p \mid d$ gives
   $$
   \left|f(k) + \sum_{p \mid d} f(p) - f(x) - T \log_2\!\left(\frac{m}{x}\right)\right|
   \leqslant 2 \bigl(\omega(d) + 2\bigr) \leqslant 2 (\lambda + 1).
   $$
   Whenever $k d \leqslant x$ and $f(k) + \sum_{p \mid d} f(p) \leqslant f(x)$ disagree, $T \log_2(m / x)$ and $f(k) + \sum_{p \mid d} f(p) - f(x)$ have opposite signs (or one vanishes), forcing
   $$
   \bigl|T \log_2(m / x)\bigr| \leqslant 2 (\lambda + 1).
   $$
   Since $2 (\lambda + 1) / T = o(1)$, this implies $m < 2 x \leqslant 2 n$ for large $N$, and by the mean-value inequality $|e^u - 1| \leqslant 2 |u|$ for $|u| \leqslant 1$,
   $$
   |m - x| \leqslant 2 x \cdot \frac{2 (\log 2)(\lambda + 1)}{T} \leqslant \Delta_0.
   $$

3. **Disjoint boundary neighborhoods.**
   By [log_approx_series](#batch_counting::def::log_approx_series) and part 2 of [moduli_construction](moduli_syndrome.md#moduli_syndrome::lem::moduli_construction), $2 \Delta_0 + 1 = O(N_1^{c + 7}) < N_1^{2 c + 11} \leqslant W_2$ for large $N$, so the neighborhoods around $j W_2 - 1$ are pairwise disjoint and form $\mathcal{E}$. $\blacksquare$

---

<a id="batch_counting::thm::batch_prime_counting"></a>`thm::batch_prime_counting` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::output_formats](mtm_model.md#mtm_model::def::output_formats), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [def::counting_params](#batch_counting::def::counting_params), [def::legendre_sifted](#batch_counting::def::legendre_sifted), [def::log_approx_series](#batch_counting::def::log_approx_series)

**Theorem (Deterministic Batch Prime Counting at Spacing $W_2$).**
A deterministic MTM<sup>[mtm](mtm_model.md#mtm_model::def::mtm)</sup> computes the exact prime counts $\pi(j W_2 - 1)$ for all $1 \leqslant j \leqslant n / W_2$ in ascending order of $j$ in $O(N / N_1^2)$ bit operations and $O(N / N_1^2)$ bits of working space.

**Proof.**
Following the log-approximant framework of Hirsch–Kessler–Mendlovic<sup>[Hirsch_2025](references.md#references::ref::Hirsch_2025)</sup>, we compute the approximate counts $\widetilde{C}(v)$ via two-prime CRT and then apply exact local corrections on $\mathcal{E}$.

1. **Computing $H(Z)$, $G(Z)$, and exact prefix sums $\widetilde{C}(v)$.**
   Since $f$ is non-decreasing (part 1 of [log_approx_agreement](#batch_counting::lem::log_approx_agreement)), $[Z^v]\,H(Z) = k_{\max}(v) - k_{\max}(v - 1)$, where $k_{\max}(v) := \max\{k \in [1, n] : f(k) \leqslant v\}$ is found by binary search in $O(\lambda)$ evaluations of $f$ per $0 \leqslant v \leqslant D$. Computing $H(Z)$ takes $O(D \lambda^{c + 1}) = O(n / N_1^4) = O(N / N_1^2)$ bit operations and $O(D \lambda)$ bits of space.

   - **Two-prime CRT and Newton exponential.**
     Search via AKS<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup> and Bertrand's postulate<sup>[Hardy_Wright_2008](references.md#references::ref::Hardy_Wright_2008)</sup> for two primes $q_1 \in (D + 1, 2 D + 2)$ and $q_2 \in (2 D + 2, 4 D + 4)$ in $O(D N_1^c) = O(n / N_1^5)$ bit operations. For each prime $q_i$, form
     $$
     \log G(Z) = -\sum_{p \leqslant z_0} \sum_{r \geqslant 1} \frac{Z^{r f(p)}}{r} \bmod Z^{D + 1}
     $$
     by merge-sorting its $O(\sqrt{n} \lambda)$ terms. Because $q_i > D + 1$, all denominators $1, \dotsc, D$ are invertible modulo $q_i$. Recover $G(Z) = \exp(\log G(Z)) \bmod Z^{D + 1}$ by Newton iteration and multiply $H(Z) G(Z) \bmod Z^{D + 1}$ via Kronecker substitution and baseline multiplication<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup> in $O(D \lambda^2 \log \lambda) = O(n N_2 / N_1^{c + 3}) = O(N / N_1^2)$ bit operations and $O(D \lambda) = O(N / N_1^2)$ bits of space.

   - **Exactness of CRT lift.**
     By part 2 of [log_approx_agreement](#batch_counting::lem::log_approx_agreement) at $x = n$, every contributing pair $(k, d)$ has $k d \leqslant 2 n$. Since $q_1 q_2 / 2 > (D + 1)^2 > D^2 = \Theta(n^2 / \lambda^{2 c + 10})$, for large $N$
     $$
     \bigl|\widetilde{C}(v)\bigr|
     \leqslant \sum_{m \leqslant 2 n} \tau(m)
     \leqslant 2 n \bigl(\log(2 n) + 1\bigr)
     < D^2
     < \frac{q_1 q_2}{2},
     $$
     so the Chinese remainder theorem recovers every $\widetilde{C}(v)$ ($0 \leqslant v \leqslant D$) exactly.

2. **Exact local corrections on $\mathcal{E}$.**
   Sieve all primes $p \leqslant z_0$ in $O(\sqrt{n} N_1^2 N_2)$ bit operations. For every $p \leqslant z_0$ and $-\Delta_0 - 1 \leqslant t \leqslant \Delta_0 - 1$, solve $W_2 j \equiv -t \pmod p$ for $1 \leqslant j \leqslant n / W_2$ and emit $((j, t), p)$ (skipping $p \mid W_2$ when $p \nmid t$, and emitting all $j$ when $p \mid \gcd(W_2, t)$).

   Merge-sorting the $O\bigl(\Delta_0 (\sqrt{n} + (n / W_2) N_2)\bigr)$ emitted pairs by $(j, t)$ takes
   $$
   O\!\left(\Delta_0 \sqrt{n} N_1^2 + \frac{n N_2}{N_1^{c + 2}}\right) = O\!\left(\frac{N}{N_1^2}\right)
   $$
   bit operations and $o(N / N_1^2)$ bits of working space.

   - **Divisor enumeration and hyperbola bound.**
     Scanning $(j, t)$ in ascending lexicographic order alongside the sorted pair tape supplies all prime factors of $\gcd(m, \Pi_0)$ for each $m = j W_2 + t \in \mathcal{E}$ (still processing $d = 1$ when $\gcd(m, \Pi_0) = 1$). Evaluating $f(p)$ once per distinct prime factor $p \mid \gcd(m, \Pi_0)$ and incrementally enumerating all squarefree $d \mid \gcd(m, \Pi_0)$ with $k := m / d \leqslant n$ accumulates the exact difference
     $$
     \mu(d)\Bigl(\mathbf{1}_{t \leqslant -1} - \mathbf{1}_{f(k) + \sum_{p \mid d} f(p) \leqslant f(j W_2 - 1)}\Bigr)
     $$
     between $C(j W_2 - 1)$ and $\widetilde{C}(f(j W_2 - 1))$ in $O(\lambda^c)$ bit operations per divisor. Setting $g_t := \gcd(W_2, t)$ gives $\tau(g_t) \leqslant 2^{\omega(W_2)}$ and $\tau(j W_2 + t) \leqslant \tau(g_t)\, \tau(j (W_2 / g_t) + t / g_t)$. Because $\gcd(W_2 / g_t,\, t / g_t) = 1$, Dirichlet's hyperbola method<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup> and part 2 of [moduli_construction](moduli_syndrome.md#moduli_syndrome::lem::moduli_construction) yield
     $$
     \sum_{m \in \mathcal{E}} \tau(m)
     \leqslant 2 \sum_{t = -\Delta_0 - 1}^{\Delta_0 - 1} \tau(g_t) \sum_{\substack{d \leqslant \sqrt{2 n} \\ \gcd(d, W_2 / g_t) = 1}} \left(\frac{n}{W_2 d} + 1\right)
     = O\!\left(\Delta_0 N_1^{o(1)} \sqrt{n} + \frac{n}{N_1^{c + 3 - o(1)}}\right).
     $$
     Multiplying by $O(\lambda^c)$ bit operations per divisor gives $O(N / N_1^2)$ bit operations.

3. **Monotone assembly via Legendre's identity.**
   Because $j \mapsto f(j W_2 - 1)$ is non-decreasing, one monotone scan of the prefix-sum tape extracts $\widetilde{C}(f(j W_2 - 1))$, adds the local correction on $\mathcal{E}$, and applies [legendre_sifted](#batch_counting::def::legendre_sifted) to output all $\pi(j W_2 - 1)$ in $O(N / N_1^2)$ bit operations and working space. $\blacksquare$
