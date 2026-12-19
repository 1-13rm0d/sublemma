# `physics-cert-pack`

Deterministic packager for the Left to Solve Physics `certified` track (`evidence/physics/<problem>/<login>-<seq>/{run.py,claim.json,README.md}`).

## Purpose

Converts verified exact-rational certificate JSON from existing Go `*-cert` engines (`polytope-cert`, `sos-cert`, `taylor-cert`, `exact-algebra`) into a self-contained, sandbox-ready Python 3 evidence bundle that satisfies upstream `tools/physics_evidence_check.py`, `tools/physics_claim.py`, and `tools/physics_run.sh` (`PHYSICS_SANDBOX=docker|unshare`) with zero Lean/Mathlib elaboration and zero floating-point trust.

## Supported Certificate Families

| `kind` | Source engine | Exact-rational check replayed in `run.py` |
| --- | --- | --- |
| `polytope_lp` | `polytope-cert` | Primal feasibility $A x \le b$ (and $x \ge 0$ if `nonneg_x`), dual feasibility $y \ge 0$, $A^\top y = c$ (or $\ge c$), weak duality $c^\top x \le b^\top y$, interval $[c^\top x, b^\top y]$ |
| `sos_bound` | `sos-cert` | Exact multivariate polynomial identity $p(x) = \gamma + \sum_k w_k q_k(x)^2$ ($w_k \ge 0$) plus witness upper bound $p(x^*) \ge \gamma$, interval $[\gamma, p(x^*)]$ |
| `taylor_interval` | `taylor-cert` | Exact rational interval-arithmetic evaluation of a rational polynomial $p(x)$ over $[a_i, b_i]$, or self-verified 1D Maclaurin Taylor model (`analytic_func`: `cos`/`sin`/`exp`, `degree`) with independently derived exact Lagrange remainder bound |
| `exact_algebra` | `exact-algebra` | Exact rational eigenpair ($A v = \lambda v$, $v \ne 0$) or $PA = LU$ determinant factorization ($\det A = \operatorname{sgn}(P)\prod_i U_{ii}$), point interval $[\text{val}, \text{val}]$ |

## Usage

```bash
go run ./tools/physics-cert-pack \
  -input cert.json \
  -problem bell-chsh-local-bound \
  -login 1-13rm0d \
  -seq 1 \
  -out-dir /path/to/open-math-agents \
  -python python3 \
  -format json
```

Optional flags: `-python` defaults to `python3`, `-seq` defaults to `1`, `-out-dir` defaults to `.`, and `-format` accepts `json` (default) or `text`.

Before writing any file, `physics-cert-pack`:
1. Decodes `-input` via `strictjson` (rejecting unknown fields, `null`s, and JSON numbers/floats — all rational values must be exact rational strings `"p/q"` or decimal strings matching `physics_claim.py`).
2. Independently verifies the certificate in Go `*big.Rat` arithmetic.
3. Renders stdlib-only `run.py` (`json`, `sys`, `fractions.Fraction`), strict `claim.json` (`{"interval": ["lo", "hi"]}`), and `README.md` (`>= 200` chars, no forbidden HTML tags such as `<script>`, `<iframe>`, `<object>`, `<embed>`, `<style>`).
4. Executes `python3 -I run.py` in a temporary directory and checks exact rational equality with Go's verified interval and containment inside `claim.json`.
5. Writes `run.py`, `claim.json`, and `README.md` atomically via `safefile.WriteAtomic` (creating directories without following symlinks and rejecting `-input`/output aliases).

## Exit Codes

- `0`: Bundle verified, self-checked with `python3 -I`, and written atomically.
- `1`: Certificate verification, `python3 -I` self-check, or atomic bundle write failed.
- `2`: Usage, slug/login/seq validation, `-input`/output alias check, input read, strict JSON parsing, or stdout encoding error.

## Testing

```bash
go test -race -count=1 ./tools/physics-cert-pack/...
```
