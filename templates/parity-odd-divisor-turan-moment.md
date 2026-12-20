# Parity-Wise Odd-Divisor Exclusion and Explicit Turán Second-Moment Template

## Mathematical shape

Upper-bounding the maximum size $|A|$ of a subset $A \subseteq \{1, \dots, N\}$
satisfying a difference-divisibility or local-exclusion constraint where we
decompose by parity into $\mathcal{E} = \{2, 4, \dots, 2\lfloor N/2 \rfloor\}$
and $\mathcal{O} = \{1, 3, \dots, 2\lceil N/2 \rceil - 1\}$ (so
$|A| = \lceil N/2 \rceil + (|E| - |B|)$ with $E = A \cap \mathcal{E}$ and
$B = \mathcal{O} \setminus A$; in particular, the upper bound holds even when
$\mathcal{O}$ itself is not fully admissible, while admissibility of $\mathcal{O}$
supplies the matching lower bound $\lceil N/2 \rceil$), whenever each included
even multiple of an odd divisor $d \ge d_0$ (with $d_0 = 3$, or $d_0 = \max(3, t)$
for a minimum-gap threshold $t$) forces disjoint odd exclusions divisible by $d$:

$$2|E_d| - 1 \le |B_d| \qquad (E_d = \{e \in E : d \mid e\},\ B_d = \{o \in B : d \mid o\}).$$

## Non-origin consumer families

- Difference-divisibility problems of Erdős–Sárközy type ($(b - a) \nmid b$ for $b - a \ge t$, and variants with $(b - a) \nmid a$ or $(b - a) \nmid (a + b)$)
- Parity-asymmetric additive/multiplicative packing in $\{1, \dots, N\}$ where one residue class is admissible and elements of the complementary class forbid neighboring multiples of odd primes
- Explicit finite-$N$ and $(1/2 + O(1/\ln\ln N))N$ density bounds avoiding sieve constants or asymptotic-only Turán–Kubilius invocations

## Method overview

1. **Parity decomposition:** Partition $\{1, \dots, N\} = \mathcal{E} \sqcup \mathcal{O}$ with $m = |\mathcal{E}| = \lfloor N/2 \rfloor$ and $r = |\mathcal{O}| = \lceil N/2 \rceil$. Write $E = A \cap \mathcal{E}$, $O = A \cap \mathcal{O}$, $B = \mathcal{O} \setminus O$, so $|A| = \lceil N/2 \rceil + (|E| - |B|)$.
2. **Odd-divisor exclusion (injection with boundary loss $-1$):**
   - For any odd $d \ge d_0$ (e.g. $d \ge \max(3, t)$ when differences $\ge t$ are constrained) and $e = 2jd \in E_d$, adjacent multiples $2jd$ and $2(j+1)d$ cannot both lie in $E_d$ when difference $2d$ is forbidden, so consecutive indices satisfy $|j_1 - j_2| \ge 2$.
   - Mapping $e \mapsto \{e - d,\ e + d\}$ sends $E_d$ injectively into $B_d$ with at most one boundary element exceeding $N$, yielding the sharp inequality $2|E_d| - 1 \le |B_d|$ (tight at $N = 6, d = 3, A = \{1, 5, 6\}$).
3. **Explicit finite-set Turán second moments:** For any nonempty finite set $S$ of odd primes $p \ge d_0$ with $k = |S|$, $H_S = \sum_{p \in S} 1/p$, and $\omega_S(n) = \#\{p \in S : p \mid n\}$:
   $$V_E = \sum_{e \in \mathcal{E}} (\omega_S(e) - H_S)^2 \le H_S(m + 2k), \qquad V_O = \sum_{o \in \mathcal{O}} (\omega_S(o) - H_S)^2 \le \frac{N}{2} H_S + \frac{(k + H_S)^2}{2}.$$
   Summing $2|E_p| - 1 \le |B_p|$ over $p \in S$ gives $2\sum_{e \in E} \omega_S(e) - k \le \sum_{o \in B} \omega_S(o)$.
4. **Cauchy–Schwarz and completing-the-square elimination:** Recenter $\omega_S(e) = H_S - (H_S - \omega_S(e))$ and $\omega_S(o) = H_S + (\omega_S(o) - H_S)$ to get
   $$H_S(2|E| - |B|) \le 2\sqrt{|E| V_E} + \sqrt{|B| V_O} + k.$$
   For any rational parameter $c \in (1, 2)$, rewrite $H_S(2|E| - |B|) = c H_S(|E| - |B|) + (2 - c)H_S|E| + (c - 1)H_S|B|$ and apply $a\sqrt{t} - bt \le \frac{a^2}{4b}$ ($a \ge 0,\ b > 0,\ t \ge 0$) to both terms:
   $$c H_S(|E| - |B|) \le \frac{V_E}{(2 - c)H_S} + \frac{V_O}{4(c - 1)H_S} + k.$$
   Substituting the moment bounds with $c = 3/2$ gives
   $$|E| - |B| \le \frac{5N}{6 H_S} + \frac{10k}{3 H_S} + \frac{(k + H_S)^2}{6 H_S^2},$$
   and evaluating $g(c) = \frac{1}{2c(2 - c)} + \frac{1}{8c(c - 1)}$ at $c = 7/5$ lowers the leading constant from $g(3/2) = 5/6$ to $g(7/5) = 275/336$ (with $c = 10/7$ giving $49/60$).
   Choosing $S = \{p \text{ odd prime} : d_0 \le p \le N^{1/4}\}$ ($N$ large enough that $S \ne \emptyset$, e.g. $N \ge 81$ for $d_0 = 3$) gives $H_S = \ln\ln N + O_{d_0}(1)$ and $k \le N^{1/4}$, yielding $|A| \le \lceil N/2 \rceil + (5/6 + o(1))N / \ln\ln N$ (or $275/336 + o(1)$ at $c = 7/5$) unconditionally.

## Exact-verification invariants

- **Exact rational arithmetic only:** Verify every step of the inequality chain (`delta <= step_exact <= step_moment <= final_bound`) and rational constant comparison ($g(7/5) = 275/336 < 5/6 = g(3/2)$) using exact `Fraction`/`int` arithmetic (zero floats, reject `bool`-as-`int`).
- **Refuse `python3 -O`:** Guard assertion-based verifiers with `if not __debug__: raise RuntimeError("assertions disabled")`.
- **Exhaustive small-$N$ coverage:** Enumerate all admissible subsets for small $N$ (verifying independent subset counts) and check $2|E_d| - 1 \le |B_d|$ for every odd $d \in [3, N]$ as well as extremal constructions (e.g. odd integers plus odd powers of $2$).
- **Live mutation negative controls:** Drop the $-1$ boundary term in $2|E_d| - 1 \le |B_d|$ and confirm failure on the sharpness witness $N = 6, d = 3, A = \{1, 5, 6\}$.
