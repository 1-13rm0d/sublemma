# bohr-layercake-cert

Compiled Go certifier for Benkoski–Erdős (`erdos:825`) Lemma G' combining Dirichlet denominator `Q = floor(x/K)` for large `q` with Montgomery–Vaughan explicit Brun–Titchmarsh + concave Jensen + lower-Riemann sums for small `q` (ported from `m66se/mathematical#2036`'s `lemmaG_v2_standalone.py`).

## Capabilities

- **High-precision `S(x, m)` upper bound:** Computes conservative outward-rounded `S(x, m) * 10^40` in 280-bit `*big.Float` (~84 decimal digits) using a stdlib `atanh`-series logarithm and exact `*big.Int` ceiling rounding and `icbrt`.
- **Generalized Lemma B sample check:** Exact scaled `int64` regression spot-check (common denominator `1000`, deterministic LCG seed `7`) on `-lemma-b-trials` sampled `(beta, s)` pairs (`lemma_b_sample_pass` / `lemma_b_trials` in JSON); not a universal proof over continuous `(beta, s)`.
- **Lower-Riemann + Brun–Titchmarsh + Rosser–Schoenfeld bounds:** Exact `phi(q)` sieve for `q <= 2500` and Rosser–Schoenfeld upper bound above `2500`, across all six `beta` boxes `[0,1), [1,2), [2,4), [4,8), [8,16), [16,K]`.
- **`theta(B0)` & Benkoski–Erdős constant sweep:** Reproduces `m66se/mathematical#2036` reference values (`B0 = 1,000,000, K = 35 -> theta = 0.236974, M = 2.40521, C = 6.3165` in `~3.6s`; full 5-`B0` sweep `500k..4M` in `~7.2s`, vs. `~243s` in Python).

## Flags & Usage

- `-k N`: Dirichlet denominator parameter `K` (`1..1000`, default `35`).
- `-sweep-k K1,K2,...`: comma-separated list of `K` values to sweep (overrides `-k`).
- `-steps N`: lower-Riemann grid steps per `beta` box (`2..10000`, default `80`).
- `-b0 B1,B2,...`: comma-separated `B0` checkpoints (`500000..100000000`).
- `-lemma-b-trials N`: deterministic rational Lemma B checks (`1..100000`, default `10000`).
- `-format json|markdown`: output format (default `json`).

```bash
go run ./tools/bohr-layercake-cert
go run ./tools/bohr-layercake-cert -sweep-k 30,35,40 -b0 1000000 -steps 120 -format markdown
```
