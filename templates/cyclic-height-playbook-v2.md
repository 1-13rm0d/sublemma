# Cyclic-Height Playbook v2 (LFL-Free Spectral Inequality Template)

## Mathematical shape

Bounding or excluding solutions to:
- Twisted Nagell–Ljunggren / cyclotomic equations $L_n(x) = D y^j$,
- Pillai and Goormaghtigh exponential Diophantine equations,
- Powerfulness and squarefree-kernel lower bounds for $q^n \pm 1$,

without relying on Baker–Matveev linear forms in logarithms (LFL) for large exponents.

## Non-origin consumer families

- Twisted Nagell–Ljunggren equations
- Pillai / Goormaghtigh equations
- Perfect-power values of binary linear recurrences

## Method overview

1. **Core engine:** Apply the hexagonal cyclic-height inequality
   `global_of_spectral @Spectral.inequality localBridge`
   with $n_{\mathrm{cov}} = 3$, primitive cube root $w$, $\delta = \frac{1}{2}\log 3$,
   flag scales $s_+ = (3/4)^{1/8}$ (short) and $s_- = 12^{-1/8}$ (long), and
   wild prime $p = 3$ ($\mathrm{wild}_3 = 1$, $v_{d,3} = 1/2$, $v_{f,3}^+ = 1/2$,
   $v_{f,3}^- = 0$).
2. **Admissible $p$-adic jets:** Use any map $D : \overline{\mathbb{Q}}_p \to \mathbb{C}_p$
   satisfying:
   - $v_p(D(x+y) - Dx - Dy) \ge \min(v_p(x), v_p(y))$,
   - $v_p(D(xy) - xDy - yDx) \ge v_p(x) + v_p(y)$.
   Define $\lambda_p(u) := \max(0, v_p(u) - v_p(Du))$. It satisfies
   $\lambda_p(uv), \lambda_p(u/v) \le \max(\lambda_p(u), \lambda_p(v))$, and
   for $a \in \mathbb{Z}\setminus\{0\}$, $v_p(Da) \ge 0$.
3. **Two complementary coordinate charts:**
   - **Chart I (Cayley–Belyi ratio):** best when exponent ratios isolate a single normalized ratio.
   - **Chart II (two-sign square-root frame):** non-subsuming complement for symmetric two-sign equations.
4. **Finite-box closure:** Reduce the spectral inequality to a finite parameter box and verify every surviving corner using **exact rational `log`/`exp` enclosures** (never floating-point inequalities).

## Notes on dependencies

- Document any external Lean replay commit or finite-base theorem used for small-base closures (e.g., when a small-base range $y \le 10^5$ relies on a published result rather than the spectral engine alone).
