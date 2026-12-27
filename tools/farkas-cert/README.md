# farkas-cert

Zero-dependency Go verifier and standalone Lean 4 emitter for exact rational
Farkas infeasibility, LP bounds, and primal-dual optimality certificates (`math/big.Rat`).

Applicable to any linear, entropy/non-Shannon, or combinatorial inequality
problem with rational coefficients and dual multipliers.

## Modes

- **`infeasible`**: Given constraints (`le`, `ge`, `eq`) and multipliers $y$
  ($y_i \ge 0$ for `le`, $y_i \le 0$ for `ge`, arbitrary $y_i \in \mathbb{Q}$ for
  `eq`), verifies exact rational identities proving no feasible $x$ exists
  ($\sum y_i A_i = 0$ — or $\ge 0$ when `nonneg_vars: true` — and $\sum y_i b_i < 0$).
- **`bound`**: Verifies an exact rational upper (`ub`: $c \cdot x \le U$) or
  lower (`lb`: $c \cdot x \ge L$) bound implied by the constraints and multipliers.
- **`optimal`** verifies a maximizer of $w^T x$ using `objective` for $w$
  and `primal` for the proposed point. Both arrays have `num_vars` entries.
  Supply integers or fractions as JSON strings. The verifier checks feasibility,
  the same multiplier signs as above, $A^T y = w$ and $b^T y = w^T x$.
  With `nonneg_vars: true` it checks $x ≥ 0$ and allows $A^T y ≥ w$.
  A zero dual is allowed. Omit `sense` and `bound`.
- **`tdi`** also requires integral final multipliers, equivalent to
  `optimal -integral-dual`. This certifies one objective. Proving total dual
  integrality of the system requires a witness for every applicable objective.

### Support reduction and Lean output

For either new mode, `-caratheodory` eliminates rational dependencies in
input order while preserving the full combined normal, including column
slack. The verifier rechecks the resulting witness. Independent active rows
number at most `num_vars`. If integrality is required and reduction produces
fractions, the verifier rechecks the original integral witness, which may
need more rows, or rejects the certificate. JSON reports the final signed
`multipliers` in input order and sets `reduction_reverted` on fallback.

For example, this witness reduces to `["1/2","0","1/2"]`. Adding
`-integral-dual` retains all three original multipliers.

```sh
go run ./farkas-cert -spec - -caratheodory -emit Opt.lean <<'JSON'
{"mode":"optimal","num_vars":2,"primal":["0","0"],"objective":["1","0"],
 "constraints":[{"kind":"le","coeffs":["2","1"],"rhs":"0"},
                {"kind":"le","coeffs":["-3","1"],"rhs":"0"},
                {"kind":"le","coeffs":["0","-1"],"rhs":"0"}],
 "multipliers":["2","1","3"]}
JSON
```

`infeasible` and `bound` emit Mathlib proofs over rationals. The new modes
emit ASCII Lean using only Init. All normalized rows remain for primal
feasibility, including those with zero weight. Matrix, RHS and objective
share a positive scale. Primal and dual scales are independent. Scales
are limited to 65,536 bits and output to 16 MiB. The kernel checks
`Internal.checkCert` and `optimal_upper_bound` proves the bound for every
feasible integer numerator vector with any positive integer denominator.


## Usage

Run from `tools/`:

```sh
go run ./farkas-cert -spec cert.json -format json -emit Cert.lean
cat cert.json | go run ./farkas-cert -spec - -format markdown
```

### Exit Codes

- `0`: Certificate verified (and Lean 4 file written if `-emit` was set).
- `1`: Certificate rejected, including infeasibility of the proposed point, a duality gap or a failed integrality check.
- `2`: Usage, I/O, strict JSON schema or emission error.

## Tests

```sh
go vet ./farkas-cert/...
SUBLEMMA_REQUIRE_LEAN_CORE=1 go test -race -count=1 -v ./farkas-cert/...
```
