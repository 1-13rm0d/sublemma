# sos-cert

Zero-dependency Go verifier and Mathlib Lean 4 emitter for exact rational
Sum-of-Squares (`real_sos`) and symmetry-reduced Boolean Sum-of-Squares
(`boolean_sos`) certificates over $\mathbb{Q}[x_1,\dots,x_n]$.

## Usage

```sh
cd tools
go run ./sos-cert -spec cert.json -format json -emit Proof.lean
cat cert.json | go run ./sos-cert -spec - -format markdown
```

### Flags

| Flag | Default | Description |
| --- | --- | --- |
| `-spec` | *(required)* | Path to JSON certificate spec (regular file), or `-` for stdin. |
| `-format` | `json` | Output format: `json` or `markdown`. |
| `-emit` | `""` | Optional output path for the standalone Lean 4 proof (written atomically only when verification succeeds). |

### Exit Codes

- `0`: Certificate verified over exact rationals (and Lean 4 file written if `-emit` was provided).
- `1`: Certificate rejected fail-closed (`negative_weight`, `poly_mismatch`, `nonpositive_multiplier`, `multiplier_not_sos`, `nonpositive_multiplier_weight`, `unsupported_multiplier_zero_set`, `zero_set_negative`, `zero_set_nonzero_multiplier`, `non_invariant_orbit`, `non_integer_target`, `poly_overflow`, `group_overflow`, `square_overflow`).
- `2`: Usage, I/O, or strict JSON schema error (duplicate keys at any depth, unknown fields, trailing tokens, floats, or symlinks).

## Modes

1. **`real_sos`:** Verifies exact rational identity $m(x) \cdot f(x) = \sum_i w_i p_i(x)^2$ with $w_i \in \mathbb{Q}_{\ge 0}$, certifies any non-constant multiplier $m(x)$ as a sum of positive pure linear squares covering every variable (guaranteeing zero set $\{0\}$, e.g. $x^2 + y^2$), verifies $f(0) \ge 0$ (plus any explicit `zero_set_points`), and emits an unconditional standalone Lean 4 proof of $0 \le f(x)$ using standard axioms only (no `native_decide`, no `#eval`, no `sorry`).
2. **`boolean_sos`:** Verifies group-action invariance of `target` and `constraints` under every permutation in `group_generators`, expands `orbit_squares` over the generated permutation group, checks $f(x) - B \equiv \sum_i w_i p_i(x)^2 + \sum_r h_r(x) g_r(x) \pmod{\langle x_k^2 - x_k \rangle}$ over $\mathbb{Q}$, optionally computes `ceil_bound` when `integer_target: true`, and emits a standalone Lean 4 proof.

## Verification

```sh
cd tools
go test -race -count=1 -v ./sos-cert/...
```
