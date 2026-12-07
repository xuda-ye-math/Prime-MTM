---
namespace: mtm_model
imports: []
---

# Multitape Turing Machine Model, Scales, and External Inputs

This foundational module specifies the deterministic multitape Turing machine (MTM) model, binary and gap-encoded prime output formats, integer-only iterated-logarithm approximants, standard tape subroutines, and the two external theorems entering the proof: Harvey's quadratic-form identity and sub-$M \log M$ integer multiplication. Throughout the repository, all logarithms are natural unless a base is written explicitly, $\omega(m)$ counts distinct prime factors of $m$, implied constants in $O(\cdot)$, $\Omega(\cdot)$, and $\Theta(\cdot)$ are absolute, and $N$ is assumed sufficiently large (bounded $N$ being handled by a fixed table).

---

<a id="mtm_model::def::mtm"></a>`def::mtm`

**Definition (Deterministic Multitape Turing Machine).**
A *deterministic multitape Turing machine* (MTM) has a fixed finite state set $Q$, a fixed finite tape alphabet $\Sigma$, and a fixed number of two-way infinite one-dimensional tapes:

1. a read-only input tape holding an integer $N \geqslant 2$ in binary without leading zeros;
2. a fixed number $r \geqslant 1$ of read-write work tapes;
3. a write-only output tape.

In each step, every tape head moves by an offset in $\{-1, 0, +1\}$ and reads or writes a single symbol in $\Sigma$, transferring $O(1)$ bits. The *output* is the string on the output tape at halting, read from left to right, and the machine may write the cells of the output tape in any order. The *worst-case bit time* is the maximum number of steps until halting with the required output on the output tape, and the *worst-case working space* is the maximum total number of tape cells visited across all $r$ read-write work tapes, excluding the input and output tapes.

<p align="center">
  <img src="figures/fig0_mtm.png" alt="Multitape Turing machine model" width="1200" />
</p>

<div align="center">

<small><em>Multitape Turing machine architecture: a finite-state control over fixed $(Q, \Sigma)$ operates a read-only input tape holding $N \geqslant 2$, a fixed number $r$ of read-write work tapes whose visited cells measure working space, and a write-only output tape emitting either ascending binary primes or gap-encoded primes.</em></small>

</div>

---

<a id="mtm_model::def::output_formats"></a>`def::output_formats` << [def::mtm](#mtm_model::def::mtm)

**Definition (Binary and Gap-Encoded Prime Output Streams).**
Given $N \geqslant 2$, let $p_1 = 2 < p_2 = 3 < \dotsb < p_{\pi(N)} \leqslant N$ be all primes up to $N$, where $\pi(N)$ is the prime-counting function and $\vartheta(N) := \sum_{p \leqslant N} \log p$ is the first Chebyshev function.

1. *(Ascending binary prime list.)* The *binary prime output* is the string listing $p_1, p_2, \dotsc, p_{\pi(N)}$ from left to right in ascending order in binary without leading zeros, separated by a fixed delimiter symbol in $\Sigma$.
2. *(Gap-encoded prime stream.)* The *gap-encoded prime stream* is the string listing from left to right the initial prime $2$ followed by the consecutive prime gaps $(2, p_2 - p_1, p_3 - p_2, \dotsc, p_{\pi(N)} - p_{\pi(N) - 1})$ in binary with leading zeros omitted, separated by a fixed delimiter symbol.

---

<a id="mtm_model::prop::output_lower_bound"></a>`prop::output_lower_bound` << [def::mtm](#mtm_model::def::mtm), [def::output_formats](#mtm_model::def::output_formats)

**Proposition (Linear Output-Size Lower Bound).**
Every deterministic MTM<sup>[mtm](#mtm_model::def::mtm)</sup> that writes the ascending binary prime list<sup>[output_formats](#mtm_model::def::output_formats)</sup> for all primes $p \leqslant N$ requires $\Omega(N)$ bit operations.

**Proof.**
Each prime $p \leqslant N$ requires $\lfloor \log_2 p \rfloor + 1$ binary digits. By the prime number theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>, $\vartheta(N) \sim N$ and $\pi(N) \sim N / \log N$, so the total binary output length satisfies
$$
\sum_{p \leqslant N} \bigl(\lfloor \log_2 p \rfloor + 1\bigr)
= \frac{\vartheta(N)}{\log 2} + O\bigl(\pi(N)\bigr)
= \bigl(\log_2 e + o(1)\bigr) N
= \Theta(N).
$$
Because a fixed-alphabet MTM<sup>[mtm](#mtm_model::def::mtm)</sup> writes at most one symbol per step to its output tape, transferring $O(1)$ bits per step, halting with all $\Theta(N)$ output bits written requires $\Omega(N)$ steps. $\blacksquare$

---

<a id="mtm_model::def::iterated_logs"></a>`def::iterated_logs`

**Definition (Iterated Logarithms and Integer Approximants).**
For every integer $N \geqslant 16$, define the iterated natural logarithms
$$
N_1 := \log N, \qquad N_2 := \log N_1, \qquad N_3 := \log N_2.
$$
Set $m_0 := \bigl\lceil \log_2 \lceil \log_2 N \rceil \bigr\rceil + 1 = O(N_2)$, and define rational lower and upper approximants $q^{-} < \log 2 < q^{+}$ via the $m_0$-term truncation of the series $\log 2 = 2 \sum_{i \geqslant 0} (2 i + 1)^{-1} 3^{-(2 i + 1)}$:
$$
q^{-} := 2 \sum_{i = 0}^{m_0 - 1} \frac{1}{(2 i + 1)\, 3^{2 i + 1}}, \qquad
q^{+} := q^{-} + \frac{3}{4 \cdot 9^{m_0}}.
$$
Define the integer upper approximants iteratively by $\widehat{N}_1 := \bigl\lceil q^{+} \lceil \log_2 N \rceil \bigr\rceil$, $\widehat{N}_2 := \bigl\lceil q^{+} \lceil \log_2 \widehat{N}_1 \rceil \bigr\rceil$, and $\widehat{N}_3 := \bigl\lceil q^{+} \lceil \log_2 \widehat{N}_2 \rceil \bigr\rceil$.

---

<a id="mtm_model::prop::approx_logs"></a>`prop::approx_logs` << [def::mtm](#mtm_model::def::mtm), [def::iterated_logs](#mtm_model::def::iterated_logs)

**Proposition (Integer-Only Parameter Thresholds).**
For all sufficiently large $N$, the rational bounds $q^{-}, q^{+}$ and integer approximants $\widehat{N}_1, \widehat{N}_2, \widehat{N}_3$<sup>[iterated_logs](#mtm_model::def::iterated_logs)</sup> are computable on a deterministic MTM<sup>[mtm](#mtm_model::def::mtm)</sup> in $\operatorname{poly}(N_2)$ bit operations and satisfy:

1. *(Rational accuracy.)* $q^{-} \leqslant \log 2 \leqslant q^{+}$ with $q^{+} - q^{-} < \bigl(4 \lceil \log_2 N \rceil\bigr)^{-1}$ (for every $N \geqslant 16$).
2. *(Additive precision.)* $N_i \leqslant \widehat{N}_i \leqslant N_i + 2$ for each $i \in \{1, 2, 3\}$.
3. *(Integer exponential test.)* For any integer $U \geqslant 1$, the integer inequality $\lfloor \log_2 U \rfloor \geqslant \bigl\lceil 20 \widehat{N}_2 \widehat{N}_3 / q^{-} \bigr\rceil$ implies $U \geqslant \exp(20 N_2 N_3)$ and agrees with the real threshold $\exp(20 N_2 N_3)$ up to a factor $\exp(O(N_2)) = N_1^{O(1)}$.

**Proof.**

1. **Rational accuracy.**
   Every omitted term in $\log 2 - q^{-}$ satisfies $(2 i + 1)^{-1} \leqslant 1$, so the truncation tail is bounded by
   $$
   0 < \log 2 - q^{-}
   \leqslant 2 \sum_{i \geqslant m_0} 3^{-(2 i + 1)}
   = \frac{2}{3^{2 m_0 + 1}} \cdot \frac{1}{1 - 1/9}
   = \frac{3}{4 \cdot 9^{m_0}}.
   $$
   Hence $q^{-} \leqslant \log 2 \leqslant q^{+}$. Because $m_0 \geqslant \log_2 \lceil \log_2 N \rceil + 1$, we have $9^{m_0} > 4^{m_0} \geqslant 4 \lceil \log_2 N \rceil$, giving $q^{+} - q^{-} < \bigl(4 \lceil \log_2 N \rceil\bigr)^{-1}$. Evaluating $m_0 = O(N_2)$ rational terms of $O(N_2)$ bits each takes $\operatorname{poly}(N_2)$ bit operations.

2. **Additive precision.**
   By part 1 and $\lceil \log_2 N \rceil < \log_2 N + 1$,
   $$
   N_1 = (\log 2) \log_2 N
   \leqslant q^{+} \lceil \log_2 N \rceil
   < (\log 2)(\log_2 N + 1) + \frac{1}{4}
   = N_1 + \log 2 + \frac{1}{4}
   < N_1 + 1.
   $$
   Taking the ceiling gives $N_1 \leqslant \widehat{N}_1 \leqslant N_1 + 2$. For $i \in \{2, 3\}$, inductively assuming $N_{i - 1} \leqslant \widehat{N}_{i - 1} \leqslant N_{i - 1} + 2$ yields
   $$
   N_i \leqslant q^{+} \lceil \log_2 \widehat{N}_{i - 1} \rceil
   < \log(N_{i - 1} + 2) + \log 2 + \frac{1}{4}
   = N_i + \log\!\left(1 + \frac{2}{N_{i - 1}}\right) + \log 2 + \frac{1}{4}
   < N_i + 1
   $$
   for all sufficiently large $N$ (since $\log 2 + 1/4 < 0.944 < 1$ and $\log(1 + 2 / N_{i - 1}) = o(1)$), so taking the ceiling gives $N_i \leqslant \widehat{N}_i \leqslant N_i + 2$.

3. **Integer exponential test.**
   Since $q^{-} \leqslant \log 2$ and $\widehat{N}_i \geqslant N_i$, the condition $\lfloor \log_2 U \rfloor \geqslant \bigl\lceil 20 \widehat{N}_2 \widehat{N}_3 / q^{-} \bigr\rceil$ gives $\log_2 U \geqslant 20 N_2 N_3 / \log 2$, so $U \geqslant \exp(20 N_2 N_3)$. Conversely, since $q^{-} = \log 2 - O(N_1^{-1})$ and $\widehat{N}_i \leqslant N_i + 2$, the product difference satisfies $20 \widehat{N}_2 \widehat{N}_3 - 20 N_2 N_3 = O(N_2)$. Hence the integer exponent threshold exceeds $20 N_2 N_3 / \log 2$ by $O(N_2)$, which corresponds to a multiplicative factor $\exp(O(N_2)) = N_1^{O(1)}$ on $U$. $\blacksquare$

---

<a id="mtm_model::def::tape_subroutines"></a>`def::tape_subroutines` << [def::mtm](#mtm_model::def::mtm), [def::iterated_logs](#mtm_model::def::iterated_logs)

**Definition (Standard Deterministic Tape Subroutines and Exponent $c$).**
The algorithm invokes four standard deterministic MTM<sup>[mtm](#mtm_model::def::mtm)</sup> primitives:

1. *(Binary merge sort.)* Sorting $m$ records of $b$ bits takes $O(m b \log(m + 2))$ bit operations and $O(m b)$ bits of working space.
2. *(Matrix transposition.)* Transposing an $r_1 \times r_2$ matrix of $b$-bit entries takes $O\bigl(r_1 r_2 b \log(\min(r_1, r_2) + 2)\bigr)$ bit operations and $O(r_1 r_2 b)$ bits of working space<sup>[Floyd_1972](references.md#references::ref::Floyd_1972), [Harvey_2025](references.md#references::ref::Harvey_2025)</sup>.
3. *(Baseline integer multiplication.)* Multiplying two $M$-bit integers via Harvey–van der Hoeven<sup>[Harvey_vdHoeven_2021](references.md#references::ref::Harvey_vdHoeven_2021)</sup> takes $O(M \log(M + 2))$ bit operations and $O(M)$ bits of working space.
4. *(AKS primality testing and rational logarithms.)* Let $c \geqslant 2$ denote a fixed absolute integer such that for every integer $x \in [1, 4 N]$, both testing primality of $x$ via AKS<sup>[Agrawal_Kayal_Saxena_2004](references.md#references::ref::Agrawal_Kayal_Saxena_2004)</sup> and evaluating an $O(N_1)$-term truncated rational series for $\log(x / 2^{\lfloor \log_2 x \rfloor})$ and $\log 2$ (together with the integer floor of their ratio) run in $O(N_1^c)$ bit operations and $O(N_1^c)$ bits of working space.

---

<a id="mtm_model::def::harvey_forms"></a>`def::harvey_forms`

**Definition (Harvey Quadratic-Form Generating Functions).**
In the formal power series ring $\mathbb{F}_2[[x]]$, define the three binary quadratic-form generating functions
$$
H_1(x) := \sum_{\substack{a \geqslant 1 \text{ odd} \\ b \geqslant 1}} x^{a^2 + 4 b^2}, \qquad
H_2(x) := \sum_{\substack{a \geqslant 1 \text{ odd} \\ b \geqslant 1}} x^{a^2 + 2 b^2}, \qquad
H_3(x) := \sum_{\substack{a \geqslant 1 \text{ odd} \\ b \geqslant 1,\, a \geqslant 2 b}} x^{a^2 - 2 b^2}.
$$

---

<a id="mtm_model::def::odd_square_prime"></a>`def::odd_square_prime`

**Definition (Odd Square-Primes and Higher-Power Triples).**
An integer of the form $m^2 p$ with $m \geqslant 1$ odd and $p \geqslant 3$ prime is called an *odd square-prime*. Because $p$ is the unique prime dividing $m^2 p$ to an odd exponent, the representation $(m, p)$ is unique. Let $A : \mathbb{Z}_{\geqslant 0} \to \mathbb{F}_2$ denote the indicator function of odd square-primes. A *higher-power triple* is a triple $(m, p, \nu)$ with $m \geqslant 1$ odd, $p \geqslant 3$ prime, and $\nu \geqslant 2$.

---

<a id="mtm_model::as::harvey_identity"></a>`as::harvey_identity` << [def::harvey_forms](#mtm_model::def::harvey_forms)

**Assumption (Harvey's Quadratic-Form Identity).**
By the quadratic-form theorem of Harvey<sup>[Harvey_2026](references.md#references::ref::Harvey_2026)</sup>, the generating functions $H_1, H_2, H_3 \in \mathbb{F}_2[[x]]$<sup>[harvey_forms](#mtm_model::def::harvey_forms)</sup> satisfy
$$
H_1(x) + H_2(x) + H_3(x) = \sum_{m \geqslant 1 \text{ odd}} \sum_{p \geqslant 3 \text{ prime}} \sum_{\nu \geqslant 1} x^{m^2 p^\nu}.
$$

---

<a id="mtm_model::prop::higher_power_count"></a>`prop::higher_power_count` << [def::harvey_forms](#mtm_model::def::harvey_forms), [def::odd_square_prime](#mtm_model::def::odd_square_prime), [as::harvey_identity](#mtm_model::as::harvey_identity)

**Proposition (Higher-Power Cancellation and Count).**
For every integer $X \geqslant 16$, the number of higher-power triples<sup>[odd_square_prime](#mtm_model::def::odd_square_prime)</sup> $(m, p, \nu)$ satisfying $m^2 p^\nu < X$ is $O(\sqrt{X} \log\log X)$. Adding $x^{m^2 p^\nu}$ over all such triples (with multiplicities preserved) to $H_1(x) + H_2(x) + H_3(x)$ in $\mathbb{F}_2[[x]]$ cancels every $\nu \geqslant 2$ term and recovers $\sum_{k < X} A(k) x^k$.

**Proof.**
For fixed prime $p \geqslant 3$ and exponent $\nu \geqslant 2$ with $p^\nu < X$, the condition $m^2 p^\nu < X$ constrains $m$ to at most $\sqrt{X / p^\nu}$ odd integers. Summing over $\nu \geqslant 2$ and then over primes $p < \sqrt{X}$ gives
$$
\sum_{\substack{p \geqslant 3 \\ p^2 < X}} \sum_{\nu \geqslant 2} \sqrt{\frac{X}{p^\nu}}
= \sqrt{X} \sum_{3 \leqslant p < \sqrt{X}} \frac{1}{p \bigl(1 - p^{-1/2}\bigr)}
\leqslant 3 \sqrt{X} \sum_{3 \leqslant p < \sqrt{X}} \frac{1}{p}
= O\bigl(\sqrt{X} \log\log X\bigr)
$$
by Mertens' theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>. Over $\mathbb{F}_2[[x]]$, adding every $\nu \geqslant 2$ term back to [harvey_identity](#mtm_model::as::harvey_identity) cancels all $\nu \geqslant 2$ terms modulo $2$, leaving precisely $\sum_{m \geqslant 1 \text{ odd}} \sum_{p \geqslant 3} x^{m^2 p} = \sum_{k \geqslant 0} A(k) x^k$ on degrees below $X$ by uniqueness of odd square-prime representations<sup>[odd_square_prime](#mtm_model::def::odd_square_prime)</sup>. $\blacksquare$

---

<a id="mtm_model::as::sub_nlogn_mul"></a>`as::sub_nlogn_mul` << [def::mtm](#mtm_model::def::mtm)

**Assumption (Sub-$M \log M$ Deterministic Integer Multiplication).**
By the integer multiplication theorem of OpenAI<sup>[OpenAI_2026](references.md#references::ref::OpenAI_2026)</sup>, there exists a fixed deterministic MTM<sup>[mtm](#mtm_model::def::mtm)</sup> multiplying any two $M$-bit integers in worst-case bit time
$$
M_{\mathbb{Z}}(M) = O\Bigl(M \bigl(\log(M + 2)\bigr)^{1 - \kappa}\Bigr), \qquad \kappa := 2^{-182}.
$$
Because each tape head moves at most one cell per step across a fixed number of work tapes, its working space is automatically $O(M_{\mathbb{Z}}(M)) = O(M \log(M + 2))$ bits. (Any fixed saving exponent $\kappa \in (0, 1]$ yields the same asymptotic bounds in the main theorems.)
