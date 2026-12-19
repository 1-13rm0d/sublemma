# farkas-cert

Zero-dependency Go verifier and standalone Lean 4 emitter for exact rational
Farkas infeasibility and LP weak-duality certificates (`math/big.Rat`).

Applicable to any linear, entropy/non-Shannon, or combinatorial inequality
problem with rational coefficients and dual multipliers.

## Modes

- **`infeasible`**: Given constraints (`le`, `ge`, `eq`) and multipliers $y$
  ($y_i \ge 0$ for `le`, $y_i \le 0$ for `ge`, arbitrary $y_i \in \mathbb{Q}$ for
  `eq`), verifies exact rational identities proving no feasible $x$ exists
  ($\sum y_i A_i = 0$ — or $\ge 0$ when `nonneg_vars: true` — and $\sum y_i b_i < 0$).
- **`bound`**: Verifies an exact rational upper (`ub`: $c \cdot x \le U$) or
  lower (`lb`: $c \cdot x \ge L$) bound implied by the constraints and multipliers.

All emitted Lean 4 proofs use `import Mathlib` over `ℚ`, zero `sorry`, zero
`native_decide`, and standard axioms only (`[propext, Classical.choice, Quot.sound]`).

## Usage

Run from `tools/`:

```sh
go run ./farkas-cert -spec cert.json -format json -emit Cert.lean
cat cert.json | go run ./farkas-cert -spec - -format markdown
```

### Exit Codes

- `0`: Certificate verified (and Lean 4 file written if `-emit` was set).
- `1`: Certificate rejected (invalid signs, mismatched residuals, loose bound, or non-negative RHS).
- `2`: Usage, I/O, or strict JSON schema error.

## Tests

```sh
go vet ./farkas-cert/...
go test -race -count=1 -v ./farkas-cert/...
```
