---
namespace: nt_bounds
imports:
  - mtm_model.md
  - moduli_syndrome.md
---

# Prime Crowding, Representation Multiplicities, and Divisor Second Moment

This module establishes the three analytic and algebraic number-theoretic bounds that control rare failure events in the deterministic sieve: Selberg's sieve upper bound on crowded prime blocks (controlling AKS repair of undecodable blocks), quadratic-ring unit bounds on representation multiplicities of $H_1, H_2, H_3$, and an elementary divisor second-moment bound (controlling carry-overflow flags).

---

<a id="nt_bounds::def::crowded_block"></a>`def::crowded_block` << [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)

**Definition (Crowded $W_1$-Block).**
A $W_1$-block $[i W_1, (i + 1) W_1) \subset [\sqrt{n}, n)$ is called *crowded* if it contains strictly more than $R_3$ primes<sup>[encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params)</sup>.

---

<a id="nt_bounds::lem::prime_crowding"></a>`lem::prime_crowding`

**Lemma (Short-Interval Prime Crowding via Selberg's Sieve).**
There exist absolute constants $W_0 \geqslant 256$ and $C_0 > 0$ such that for all sufficiently large $n$, every squarefree integer $W_1$ with $W_0 \leqslant W_1 \leqslant (\log n) / 12$ and $W_1 \mid n$, and every integer $k$ with $1 \leqslant k \leqslant \sqrt{W_1} / 2$, the number of blocks $[j W_1, (j + 1) W_1) \subset [\sqrt{n}, n)$ containing at least $k$ primes is at most
$$
\frac{2 n}{W_1} \left(\frac{60 e W_1}{\log n}\right)^k + W_1^k n^{2/3} (C_0 \log n)^{2 k}.
$$

**Proof.**
Define the block-index set $\mathcal{J} := \{j \in \mathbb{Z} : \sqrt{n} / W_1 \leqslant j < n / W_1\}$ and sieve threshold $y := n^{1/3}$. For each $k$-subset $\mathcal{H} = \{u_1 < \dotsb < u_k\} \subset [0, W_1)$ with $\gcd(u_i, W_1) = 1$, define the sifted count
$$
s(\mathcal{H}; \mathcal{J}, y) := \#\left\{j \in \mathcal{J} : p \nmid \prod_{i = 1}^k (j W_1 + u_i) \text{ for all primes } p \leqslant y\right\}.
$$
Every prime $p = j W_1 + u \in [j W_1, (j + 1) W_1)$ with $j \in \mathcal{J}$ satisfies $\gcd(u, W_1) = 1$ and has no prime divisor $\leqslant y$. Summing the $k$-th binomial moment over all such $k$-subsets $\mathcal{H}$ bounds the number of blocks with at least $k$ primes by $\sum_{\mathcal{H}} s(\mathcal{H}; \mathcal{J}, y)$.

1. **Selberg sieve setup and remainder bound.**
   For each prime $p$, define the local root count
   $$
   \eta_{\mathcal{H}}(p) := \#\left\{j \bmod p : p \mid \prod_{i = 1}^k (j W_1 + u_i)\right\}.
   $$
   Then $\eta_{\mathcal{H}}(p) = 0$ for $p \mid W_1$, $\eta_{\mathcal{H}}(p) \leqslant \min(k, p)$ for $p \nmid W_1$, and $\eta_{\mathcal{H}}(p) = k < p$ for $p > W_1$ because $W_1$ is invertible modulo $p$ and $0 \leqslant u_1 < \dotsb < u_k < W_1 < p$. If $\eta_{\mathcal{H}}(p) = p$ for some $p \leqslant W_1$, then $s(\mathcal{H}; \mathcal{J}, y) = 0$. Otherwise, extend $\eta_{\mathcal{H}}$ multiplicatively to squarefree $d$ and set

   <a id="nt_bounds::eq::G_def"></a>`eq::G_def`
   $$
   G_{\mathcal{H}}(y) := \sum_{\substack{d \leqslant y \\ \gcd(d, W_1) = 1}} \mu^2(d) \prod_{p \mid d} \frac{\eta_{\mathcal{H}}(p)}{p - \eta_{\mathcal{H}}(p)}.
   $$

   Applying Selberg's sieve<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup> over primes $p \leqslant y$ with $p \nmid W_1$ gives

   <a id="nt_bounds::ineq::selberg_main"></a>`ineq::selberg_main`
   $$
   s(\mathcal{H}; \mathcal{J}, y)
   \leqslant \frac{|\mathcal{J}|}{G_{\mathcal{H}}(y)} + \left(\sum_{d \leqslant y} \mu^2(d) \eta_{\mathcal{H}}(d)\right)^2.
   $$

   Using $\eta_{\mathcal{H}}(d) \leqslant k^{\omega(d)}$, $1 \leqslant y / d$ for $d \leqslant y$, and $1 + k / p \leqslant e^{k / p}$ with Mertens' theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup> yields
   $$
   \sum_{d \leqslant y} \mu^2(d) \eta_{\mathcal{H}}(d)
   \leqslant y \sum_{d \leqslant y} \frac{\mu^2(d) k^{\omega(d)}}{d}
   \leqslant y \prod_{p \leqslant y} \left(1 + \frac{k}{p}\right)
   \leqslant y (C_0 \log n)^k
   $$
   for an absolute constant $C_0 > 0$. Summing the squared remainder over at most $W_1^k$ subsets $\mathcal{H}$ contributes at most $W_1^k n^{2/3} (C_0 \log n)^{2 k}$.

2. **Factorization and lower bound for $G_{\mathcal{H}}(y)$.**
   Set $\Pi_1 := \prod_{p \leqslant W_1} p$, $\widetilde{\Pi}_1 := \prod_{p \leqslant W_1,\, p \nmid W_1} p$, $y_1 := y / \Pi_1$, and
   $$
   \Sigma_0 := \sum_{\substack{r \leqslant y_1 \\ \gcd(r, \Pi_1) = 1}} \frac{\mu^2(r) k^{\omega(r)}}{r}.
   $$
   By Chebyshev's bound<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>, $\Pi_1 \leqslant e^{2 W_1} \leqslant n^{1/6}$, so $y_1 \geqslant n^{1/6}$ and $\log y_1 \geqslant (\log n) / 6$. Restricting [G_def](#nt_bounds::eq::G_def) to $d = d_1 d_2$ with $d_1 \mid \widetilde{\Pi}_1$, $d_2 \leqslant y_1$, and $\gcd(d_2, \Pi_1) = 1$, and using $1 + \eta / (p - \eta) = (1 - \eta / p)^{-1}$ alongside $k / (p - k) > k / p$ for $p > W_1$, gives

   <a id="nt_bounds::ineq::G_lower"></a>`ineq::G_lower`
   $$
   G_{\mathcal{H}}(y) \geqslant \prod_{p \leqslant W_1} \left(1 - \frac{\eta_{\mathcal{H}}(p)}{p}\right)^{-1} \cdot \Sigma_0.
   $$

   Let $\tau_k(d)$ count ordered $k$-tuples $(a_1, \dotsc, a_k) \in \mathbb{Z}_{\geqslant 1}^k$ with $a_1 \dotsm a_k = d$, so $\tau_k(p^\nu) = \binom{k + \nu - 1}{\nu} \leqslant k^\nu$. Writing each $d$ coprime to $\Pi_1$ uniquely as $d = r t$ ($r$ squarefree, $t$ squarefull, $\gcd(r, t) = 1$) and noting $k \leqslant \sqrt{W_1} / 2 < p / 2$ for $p > W_1$, we obtain
   $$
   \sum_{\nu \geqslant 2} \frac{\tau_k(p^\nu)}{p^\nu}
   \leqslant \sum_{\nu \geqslant 2} \left(\frac{k}{p}\right)^\nu
   \leqslant \frac{2 k^2}{p^2}, \qquad
   \sum_{p > W_1} \frac{1}{p^2}
   < \sum_{m > W_1} \frac{1}{m (m - 1)}
   = \frac{1}{W_1}.
   $$
   Since $\tau_k(r) = k^{\omega(r)}$ and $2 k^2 / W_1 \leqslant 1/2$,
   $$
   \sum_{\substack{d \leqslant y_1 \\ \gcd(d, \Pi_1) = 1}} \frac{\tau_k(d)}{d}
   \leqslant \Sigma_0 \prod_{p > W_1} \left(1 + \frac{2 k^2}{p^2}\right)
   \leqslant \Sigma_0 \exp\!\left(\frac{2 k^2}{W_1}\right)
   \leqslant 2 \Sigma_0.
   $$
   Restricting to $1 \leqslant a_i \leqslant y_1^{1/k}$ and factoring each $m \leqslant y_1^{1/k}$ into $W_1$-smooth and $\Pi_1$-coprime parts yields
   $$
   2 \Sigma_0 \geqslant \left(\sum_{\substack{a \leqslant y_1^{1/k} \\ \gcd(a, \Pi_1) = 1}} \frac{1}{a}\right)^k, \qquad
   \frac{\log y_1}{k} \leqslant \sum_{m \leqslant y_1^{1/k}} \frac{1}{m} \leqslant \prod_{p \leqslant W_1} \left(1 - \frac{1}{p}\right)^{-1} \sum_{\substack{a \leqslant y_1^{1/k} \\ \gcd(a, \Pi_1) = 1}} \frac{1}{a}.
   $$
   By Mertens' theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>, $\prod_{p \leqslant W_1} (1 - 1 / p) \geqslant 1 / (2 \log W_1)$ for $W_1 \geqslant W_0$, which implies

   <a id="nt_bounds::ineq::sigma0_lb"></a>`ineq::sigma0_lb`
   $$
   \Sigma_0 \geqslant \frac{1}{2} \left(\frac{\log y_1}{2 k \log W_1}\right)^k.
   $$

3. **Averaging the local product over all $k$-subsets $\mathcal{H}$.**
   Set $\Sigma := \sum_{\mathcal{H}} \prod_{p \leqslant W_1} (1 - \eta_{\mathcal{H}}(p) / p)$. For each $p \mid \widetilde{\Pi}_1$, substituting $a \equiv -j W_1 \pmod p$ gives
   $$
   1 - \frac{\eta_{\mathcal{H}}(p)}{p} = \frac{1}{p} \sum_{a \bmod p} \prod_{i = 1}^k \mathbf{1}_{p \nmid (u_i - a)}.
   $$
   For each residue $a \bmod \widetilde{\Pi}_1$, let $a' \in [0, \Pi_1)$ satisfy $a' \equiv 0 \pmod{W_1}$ and $a' \equiv a \pmod{\widetilde{\Pi}_1}$, and define
   $$
   \mathcal{N}(a) := \#\bigl\{m \in [-a', W_1 - a') : \gcd(m, \Pi_1) = 1\bigr\}.
   $$
   For $u \in [0, W_1)$, $m := u - a'$ is coprime to $\Pi_1$ if and only if $\gcd(u, W_1) = 1$ and $p \nmid (u - a)$ for every $p \mid \widetilde{\Pi}_1$. Multiplying over $p \mid \widetilde{\Pi}_1$ by the Chinese remainder theorem and summing over all $k$-subsets $\mathcal{H}$ gives $\binom{\mathcal{N}(a)}{k} \leqslant \mathcal{N}(a)^k / k!$ per residue $a$, whence

   <a id="nt_bounds::ineq::sigma_ub"></a>`ineq::sigma_ub`
   $$
   \Sigma \leqslant \frac{1}{k!\, \widetilde{\Pi}_1} \sum_{a \bmod \widetilde{\Pi}_1} \mathcal{N}(a)^k.
   $$

   Setting $z := \lfloor W_1^{1/3} \rfloor \leqslant W_1$ and applying Selberg's sieve<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup> at level $z$ with $\sum_{d \leqslant z} \mu^2(d) / \varphi(d) \geqslant \sum_{m \leqslant z} m^{-1} \geqslant \log z$ yields $\mathcal{N}(a) \leqslant W_1 / \log z + z^2 \leqslant 5 W_1 / \log W_1$ for $W_1 \geqslant W_0$. Substituting into [sigma_ub](#nt_bounds::ineq::sigma_ub) gives $\Sigma \leqslant (5 W_1 / \log W_1)^k / k!$. Combining [selberg_main](#nt_bounds::ineq::selberg_main), [G_lower](#nt_bounds::ineq::G_lower), and [sigma0_lb](#nt_bounds::ineq::sigma0_lb) with $|\mathcal{J}| \leqslant n / W_1$, $k! \geqslant (k / e)^k$, and $\log y_1 \geqslant (\log n) / 6$ gives
   $$
   \sum_{\mathcal{H}} \frac{|\mathcal{J}|}{G_{\mathcal{H}}(y)}
   \leqslant \frac{|\mathcal{J}| \Sigma}{\Sigma_0}
   \leqslant \frac{2 n}{W_1} \cdot \frac{1}{k!} \left(\frac{5 W_1}{\log W_1}\right)^k \left(\frac{2 k \log W_1}{\log y_1}\right)^k
   \leqslant \frac{2 n}{W_1} \left(\frac{60 e W_1}{\log n}\right)^k. \qquad \blacksquare
   $$

---

<a id="nt_bounds::lem::crowded_aks"></a>`lem::crowded_aks` << [mtm_model::def::mtm](mtm_model.md#mtm_model::def::mtm), [mtm_model::def::iterated_logs](mtm_model.md#mtm_model::def::iterated_logs), [mtm_model::def::tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), [moduli_syndrome::def::moduli_W1_W2](moduli_syndrome.md#moduli_syndrome::def::moduli_W1_W2), [moduli_syndrome::def::encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), [moduli_syndrome::def::segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks), [def::crowded_block](#nt_bounds::def::crowded_block)

**Lemma (AKS Repair Cost for Crowded Verification Blocks).**
For sufficiently large $N$:

1. *(Crowded block count.)* The number of verification blocks $\mathcal{B}_j \subset [\sqrt{n}, n)$<sup>[segments_blocks](moduli_syndrome.md#moduli_syndrome::def::segments_blocks)</sup> containing a crowded $W_1$-block<sup>[crowded_block](#nt_bounds::def::crowded_block)</sup> is
   $$
   O\!\left(\frac{n}{W_1} N_1^{-(3 c + 15)} + n^{2/3 + o(1)}\right).
   $$
2. *(AKS repair cost.)* Testing every integer in all such crowded verification blocks via AKS<sup>[tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines)</sup> takes $O(N / N_1^3)$ bit operations and $N_1^{O(1)}$ bits of working space.

**Proof.**

1. **Crowded block count.**
   Because $60 e^2 < 500$, part 1 of [moduli_construction](moduli_syndrome.md#moduli_syndrome::lem::moduli_construction) and [encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params) imply that for large $N$,
   $$
   W_1 \leqslant \frac{N_1}{500} < \frac{\log n}{60 e^2}, \qquad
   R_3 + 1 = \Theta(N_2) \leqslant \frac{\sqrt{W_1}}{2}.
   $$
   Applying [prime_crowding](#nt_bounds::lem::prime_crowding) with $k = R_3 + 1$ and using $60 e W_1 / \log n < e^{-1}$ together with $e^{-R_3} \leqslant N_1^{-(3 c + 15)}$ from [encoding_params](moduli_syndrome.md#moduli_syndrome::def::encoding_params), the number of crowded $W_1$-blocks (and hence of crowded $W_2$-blocks $\mathcal{B}_j$) is at most
   $$
   \frac{2 n}{W_1} e^{-(R_3 + 1)} + W_1^{R_3 + 1} n^{2/3} (C_0 \log n)^{2 R_3 + 2}
   = O\!\left(\frac{n}{W_1} N_1^{-(3 c + 15)} + n^{2/3 + o(1)}\right).
   $$

2. **AKS repair cost.**
   By part 2 of [moduli_construction](moduli_syndrome.md#moduli_syndrome::lem::moduli_construction), each block $\mathcal{B}_j$ has length $W_2 \leqslant N_1^{2 c + 12}$. By [tape_subroutines](mtm_model.md#mtm_model::def::tape_subroutines), testing each integer by AKS costs $O(N_1^c)$ bit operations and $O(N_1^c)$ bits of working space. Multiplying by the count from part 1 yields
   $$
   O\!\left(\frac{n}{W_1} N_1^{-(3 c + 15)} \cdot N_1^{2 c + 12} \cdot N_1^c + n^{2/3 + o(1)}\right)
   = O\!\left(\frac{n}{W_1} N_1^{-3} + n^{2/3 + o(1)}\right)
   = O\!\left(\frac{N}{N_1^3}\right)
   $$
   bit operations and $N_1^{O(1)}$ bits of working space. $\blacksquare$

---

<a id="nt_bounds::def::divisor_function"></a>`def::divisor_function`

**Definition (Divisor Function $\tau$).**
For every integer $m \geqslant 1$, let $\tau(m) := \sum_{d \mid m} 1$ denote the number of positive divisors of $m$.

---

<a id="nt_bounds::lem::rep_multiplicity"></a>`lem::rep_multiplicity` << [mtm_model::def::harvey_forms](mtm_model.md#mtm_model::def::harvey_forms), [def::divisor_function](#nt_bounds::def::divisor_function)

**Lemma (Pointwise Representation Multiplicity Bound).**
For every integer $m \geqslant 1$ and each $i \in \{1, 2, 3\}$, the number $r_i(m)$ of pairs $(a, b)$ contributing to $x^m$ in $H_i(x)$<sup>[harvey_forms](mtm_model.md#mtm_model::def::harvey_forms)</sup> satisfies $r_i(m) \leqslant \tau(m)$<sup>[divisor_function](#nt_bounds::def::divisor_function)</sup>.

**Proof.**
In any quadratic ring of integers $\mathcal{O}$ of class number $1$, each prime power $p^\nu \parallel m$ factors into at most $\nu + 1$ ideals of norm $p^\nu$, so $\mathcal{O}$ contains at most $\prod_{p^\nu \parallel m} (\nu + 1) = \tau(m)$ ideals of norm $m$. It therefore suffices to map the contributing pairs $(a, b)$ injectively into norm-$m$ principal ideals of a class-number-$1$ ring:

1. **Case $H_1$ ($m = a^2 + 4 b^2$, $a \geqslant 1$ odd, $b \geqslant 1$).**
   Map $(a, b) \mapsto (a + 2 b \sqrt{-1}) \subset \mathbb{Z}[\sqrt{-1}]$. Among the four units $\{\pm 1, \pm \sqrt{-1}\}$, at most one places a generator strictly in the open first quadrant, so $r_1(m) \leqslant \tau(m)$.

2. **Case $H_2$ ($m = a^2 + 2 b^2$, $a \geqslant 1$ odd, $b \geqslant 1$).**
   Map $(a, b) \mapsto (a + b \sqrt{-2}) \subset \mathbb{Z}[\sqrt{-2}]$. The only units are $\{\pm 1\}$, and $a > 0$ selects a unique generator per ideal, giving $r_2(m) \leqslant \tau(m)$.

3. **Case $H_3$ ($m = a^2 - 2 b^2$, $a \geqslant 1$ odd, $b \geqslant 1$, $a \geqslant 2 b$).**
   Oddness of $a$ and $a \geqslant 2 b$ force $a > 2 b > 0$. Map $(a, b) \mapsto (a + b \sqrt{2}) \subset \mathbb{Z}[\sqrt{2}]$. The fundamental unit $1 + \sqrt{2}$ has norm $-1$, so the norm-$+1$ units are $\pm (1 + \sqrt{2})^{2 k} = \pm (3 + 2 \sqrt{2})^k$ ($k \in \mathbb{Z}$) with conjugate $\pm (3 + 2 \sqrt{2})^{-k}$. If $(a_1, b_1)$ and $(a_2, b_2)$ generate the same ideal, then
   $$
   a_1 + b_1 \sqrt{2} = \pm (3 + 2 \sqrt{2})^k (a_2 + b_2 \sqrt{2}),
   $$
   which implies
   $$
   \frac{a_1 + b_1 \sqrt{2}}{a_1 - b_1 \sqrt{2}} = (3 + 2 \sqrt{2})^{2 k} \cdot \frac{a_2 + b_2 \sqrt{2}}{a_2 - b_2 \sqrt{2}}.
   $$
   Since $0 < b / a < 1 / 2$ and $(1 + \sqrt{2} / 2) / (1 - \sqrt{2} / 2) = 3 + 2 \sqrt{2}$, each ratio $(a + b \sqrt{2}) / (a - b \sqrt{2})$ lies strictly inside $(1, 3 + 2 \sqrt{2})$. The quotient of two numbers in $(1, 3 + 2 \sqrt{2})$ lies strictly between $(3 + 2 \sqrt{2})^{-1}$ and $3 + 2 \sqrt{2}$, so it cannot equal $(3 + 2 \sqrt{2})^{2 k}$ for any $k \neq 0$. Thus $k = 0$, positivity of $a$ fixes the sign $+1$, and $r_3(m) \leqslant \tau(m)$. $\blacksquare$

---

<a id="nt_bounds::lem::tau_second_moment"></a>`lem::tau_second_moment` << [def::divisor_function](#nt_bounds::def::divisor_function)

**Lemma (Elementary Divisor Second-Moment Bound).**
For every real $X \geqslant 1$,
$$
\sum_{1 \leqslant m \leqslant X} \tau(m)^2 \leqslant X (\log X + 1)^3.
$$

**Proof.**
Every pair $(d_1, d_2)$ of positive divisors of $m \leqslant X$ maps injectively to the triple $(g, a, b) := (\gcd(d_1, d_2),\, d_1 / g,\, d_2 / g)$, which satisfies $g a b = \operatorname{lcm}(d_1, d_2) \mid m$. For each triple $(g, a, b) \in \mathbb{Z}_{\geqslant 1}^3$, at most $X / (g a b)$ integers $m \in [1, X]$ are divisible by $g a b$. Summing over $1 \leqslant g, a, b \leqslant X$ and using $\sum_{1 \leqslant u \leqslant X} u^{-1} \leqslant \log X + 1$ yields
$$
\sum_{1 \leqslant m \leqslant X} \tau(m)^2
\leqslant \sum_{1 \leqslant g, a, b \leqslant X} \frac{X}{g a b}
= X \left(\sum_{1 \leqslant u \leqslant X} \frac{1}{u}\right)^3
\leqslant X (\log X + 1)^3. \qquad \blacksquare
$$
