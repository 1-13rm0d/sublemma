# Reusable Proof Templates

Self-contained, cross-problem proof methods and exact-verification patterns
that apply beyond the originating conjecture. Single-problem arguments do not
belong here — every template in this directory should help with **at least one
other problem family**.

## Index

| Mathematical shape | Template | Non-origin consumer families | Verification pattern |
| --- | --- | --- | --- |
| Exponential Diophantine $L_n(x) = D y^j$, Pillai/Goormaghtigh, or non-powerfulness of $q^n \pm 1$ without Baker–Matveev LFL | [cyclic-height-playbook-v2.md](cyclic-height-playbook-v2.md) | Twisted Nagell–Ljunggren, Pillai/Goormaghtigh, perfect-power values of linear recurrences | Exact rational `log`/`exp` enclosure boxes (no floating-point LFL constants) |
| Can $\prod \sigma(p^e)/p^e$ exceed $k$ under overlapping arithmetic-progression return-order caps? | [merged-modulus-lagrangian-duality.md](merged-modulus-lagrangian-duality.md) | Multiperfect, weird, pseudoperfect, practical, and weighted disjoint packing over overlapping arithmetic progressions | Exact `Fraction`/`int` dual certificate + independent generating-function subcase counts + live mutation controls |
| Signed normalized-cyclotomic Jacobi symbol $\left(\frac{L_i(-u)}{L_j(-u)}\right) = 1$ ($u > 1,\ u \equiv 1 \pmod 4$, odd coprime $i,j$) $\implies L_q(-u) \ne q y^2$ | [signed-cyclotomic-jacobi.md](signed-cyclotomic-jacobi.md) | Signed repunit and cyclotomic Diophantine equations (zero divisor-sum assumptions) | Exact modular/Jacobi symbol check |
| Parity-asymmetric subset exclusion in $\{1, \dots, N\}$ with $2|E_d| - 1 \le |B_d|$ for odd $d \ge 3$ | [parity-odd-divisor-turan-moment.md](parity-odd-divisor-turan-moment.md) | Difference-divisibility problems of Erdős–Sárközy type, parity-asymmetric additive/multiplicative packing in $\{1, \dots, N\}$ | Exact `Fraction`/`int` inequality-chain verifier + exhaustive small-$N$ counts + live $-1$ boundary mutation control |
| Large finite grid/range certificates hitting per-declaration `isDefEq` heartbeats or flat-import timeouts in Lean 4 | [hierarchical-chunked-certificate.md](hierarchical-chunked-certificate.md) | Weak Goldbach / Richstein range stitches, Chebyshev $\theta(x)$ block certificates, multidimensional interval-enclosure proofs | Per-leaf heartbeat cap ($\le 900$ parts / $\le 130$ leaves) + automated straggler bisection + 2-level hierarchical band stitching ($\le 80\text{--}160$ sub-band imports $\to 12\text{--}19$ top imports) |

## Standards for adding a template

1. State the **mathematical shape** (what equation, inequality, or obstruction is handled).
2. Name at least one **non-origin consumer family**.
3. Keep all statements **purely mathematical** (no external workflow or private-repo references required to apply the method).
4. Include **exact-verification invariants** when paired with a finite checker: caller-bound keys, exact integer/rational arithmetic (no `bool`-as-`int` or floats), `python3 -O` refusal in Python checkers, independent expected counts per subcase, and live mutation negative controls.
