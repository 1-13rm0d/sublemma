# exact-algebra

An offline Go CLI for bounded exact matrix and polynomial calculations over
the rationals and comparisons of rational multiples of square roots.

```sh
cd tools
go build -o exact-algebra ./exact-algebra
printf '%s\n' '{"mode":"det","matrix":[[0,"1/2"],[3,4]]}' | ./exact-algebra -spec -
./exact-algebra -spec input.json -format markdown -emit Certificate.lean
lake env lean Certificate.lean
```

## Input

Use a single UTF-8 JSON object. Field names are case-sensitive. Unknown fields,
duplicate keys, nulls in required positions, and trailing JSON are rejected.
Entries and coefficients are JSON integers or strings of the form `"p/q"`
with signed decimal integers and a nonzero denominator. Rows and columns are
nonempty. All indices in reports are zero-based.

| Mode | Required fields | Result |
| --- | --- | --- |
| `det` | `matrix`, a square matrix | `nonsingular` or `singular`, exact determinant, and pivot certificate. Singular results include a nonzero kernel vector. |
| `nullvec` | `matrix`, a rectangular matrix | `singular` for a nontrivial kernel or `nonsingular` for full column rank. Reports the rank and either a kernel vector or a nonsingular minor with source row indices, exact entries, determinant, and pivot certificate. |
| `matrix_identity` | `matrices`, `lhs`, `rhs`, `relation` | `proved` or `refuted` with both exact values. Unequal matrices also report the first differing entry in row-major order. |
| `scalar_compare` | `lhs`, `rhs`, `relation` | `proved` or `refuted` with the actual order, signs and squared magnitudes. |
| `poly_identity` | `variables`, `lhs`, `rhs` | `equal` or `unequal` with both normalized sides. Unequal results include an integer point and both evaluations there. |

Every input also requires `mode`. Output rational values are reduced strings
such as `"0"`, `"-2"`, or `"3/5"`. JSON and Markdown include the SHA-256 of the
original input bytes.

### Checking a disputed inequality

In `scalar_compare`, each operand represents `coeff × √radicand`. Both fields
are required and use the rational input syntax above. The radicand must be
nonnegative. Use `radicand: 1` for an ordinary rational. The relation can be
`<`, `<=`, `>`, `>=`, `=` or `!=`. Expressions and prose are unsupported.

Check two sample inequalities, then reverse the first claim as a negative
control.

```sh
./exact-algebra -spec - -format markdown <<'JSON'
{"mode":"scalar_compare","lhs":{"coeff":4,"radicand":2},"relation":"<","rhs":{"coeff":8,"radicand":1}}
JSON
./exact-algebra -spec - -format markdown <<'JSON'
{"mode":"scalar_compare","lhs":{"coeff":"1/2","radicand":3},"relation":"<","rhs":{"coeff":1,"radicand":1}}
JSON
./exact-algebra -spec - -format markdown <<'JSON'
{"mode":"scalar_compare","lhs":{"coeff":8,"radicand":1},"relation":"<","rhs":{"coeff":4,"radicand":2}}
JSON
```

| Claim | Signs | Squared magnitudes | Actual `order` | `status` |
| --- | --- | --- | --- | --- |
| 4√2 < 8 | +1, +1 | 32 < 64 | `<` | `proved` |
| √3/2 < 1 | +1, +1 | 3/4 < 1 | `<` | `proved` |
| 8 < 4√2 | +1, +1 | 64 > 32 | `>` | `refuted` |

JSON and Markdown preserve the requested `relation`. Each side reports its
reduced `coeff` and `radicand`, `sign` (−1, 0 or 1) and `squared_magnitude`
(`coeff² × radicand`). Compare signs first. Either zero factor makes the
operand zero. For two positives, compare the squares directly. For two
negatives, reverse their order, so −√2 < −1 because 2 > 1.

Attach the input and full report to the disputed line. Keep a `refuted`
result visible even though a completed comparison exits 0. The calculation
cannot validate operand extraction, overrule review or certify the surrounding
theorem. This mode rejects `-format lean` and `-emit` with exit 2.

### Matrix expressions

`matrices` maps names to matrix literals. Names start with an ASCII letter and
contain up to 64 ASCII letters, digits, or underscores. An empty map is valid
for scalar-only claims. Expressions are typed objects.

| Node | Fields | Operand types |
| --- | --- | --- |
| `matrix` | `name` | A key in `matrices` |
| `scalar` | `value` | A rational literal |
| `+`, `-` | `args` | Two scalars or two matrices of identical shape |
| `*` | `args` | Two scalars or two matrices with matching inner dimensions |
| `scale` | `args` | A scalar followed by a matrix |
| `transpose` | `args` | One matrix |
| `trace`, `det`, `inv` | `args` | One square matrix. A singular inverse is an execution error. |
| `pow` | `args`, `exponent` | One scalar or square matrix and an integer exponent from 0 to 64 |

Each node has an `op` holding its node name. The relation is `=`, `!=`, `<`,
or `<=`. Ordering takes scalar operands. Equality and inequality take matching
operand types.

```json
{
  "mode": "matrix_identity",
  "matrices": {"A": [[1, 2], [3, 4]], "I": [[1, 0], [0, 1]]},
  "lhs": {"op": "*", "args": [
    {"op": "matrix", "name": "A"},
    {"op": "inv", "args": [{"op": "matrix", "name": "A"}]}
  ]},
  "rhs": {"op": "matrix", "name": "I"},
  "relation": "="
}
```

### Sparse polynomials

Each side is an array of terms. A term has `coeff` and `powers`, with one
exponent in `[0,256]` for each variable in input order. Variables follow the
same naming rules as matrices and must be distinct. An empty side represents
zero. Constant polynomials can use an empty variable list and empty powers.

```json
{
  "mode": "poly_identity",
  "variables": ["x", "y"],
  "lhs": [{"coeff": 3, "powers": [2, 1]}, {"coeff": 3, "powers": [1, 2]}],
  "rhs": [{"coeff": "6/2", "powers": [1, 2]}, {"coeff": 3, "powers": [2, 1]}]
}
```

Normalization combines repeated monomials, removes zero coefficients, and
sorts exponent tuples lexicographically. For unequal sides, the search
specializes one variable at a time in the order `0, 1, -1, 2, -2, …`, keeping
the first value that preserves a nonzero difference polynomial. A nonzero
polynomial of degree `d` in the selected variable has at most `d` choices
that make all remaining coefficients zero.

## Certificates

Determinant reports record the algorithm, row-swap sign, and each nonzero
pivot's column, swap partner, and value. For step `k` (the pivot's position
in the transcript), swap row `k` with `swap_with` before checking the recorded
value. Replay Bareiss with
`a[i,j] ← (pivot*a[i,j] - a[i,k]*a[k,j])/previousPivot`, starting with
`previousPivot = 1`. An absent pivot implies zero determinant. A completed
Bareiss transcript gives the determinant as the last pivot times the swap sign.
For Gaussian elimination, subtract the pivot row scaled by
`a[i,column]/pivot` from each later row. A column with no available pivot is
skipped. The determinant is zero if there are fewer than `n` pivots,
otherwise it is their product times the swap sign.

Kernel vectors set the first free coordinate to 1 and the other free coordinates
to 0, then solve for the pivot coordinates. Rank minors use the original rows
selected by elimination, in pivot order.

`-format lean` prints Lean source. `-emit FILE` writes the same source
independently of the stdout format. Mathlib checks small determinant formulas,
or checks the permuted matrix against its triangular factors and computes their
diagonal products. A singular square matrix uses its explicit nonzero kernel
witness to prove the determinant vanishes. Full-column-rank certificates prove
that the selected submatrix determinant is nonzero. Matrix identity certificates
prove the actual expression evaluations. Polynomial certificates use `ring`
for equality or check the concrete separating point.

The generated theorem is named `exact_algebra`. These are closed-instance
statements built from the JSON spec; replay the generated file with Mathlib.

## Limits and exit codes

Each spec optionally sets `max_dim` (default and cap 64), `max_bits` (default
4096, cap 16384), and `max_terms` (default 4096, cap 16384). These bounds cover
matrix axes and variable count, input integer and arithmetic intermediate bit
lengths, and sparse term counts or the number of named matrices respectively. Exact rational arithmetic checks
reduced numerators and denominators. Bareiss also checks temporary integer
products and differences. The CLI has a four-million-operation arithmetic
budget, a JSON nesting limit of 64, and an 8 MiB Lean source limit. Use
`-max-bytes` to adjust the input byte limit from its default of 4,194,304.
Lean replay uses its own resource budget.

- **0** means the deterministic check completed.
- **1** means an execution, spec, stdout, or `-emit` I/O error. Budget
  exhaustion is reported on stderr as `budget_exceeded`.
- **2** means invalid flags or invalid spec schema.

The default stdout format is `json`. For output files, all ancestors must
already exist as real directories. Publication rejects symbolic links,
hard-linked destinations, and aliases of the input. `-force` permits atomic
replacement of an existing singly linked regular file. The directory and
destination are rechecked before publication. Use a directory whose writers
you trust, especially with `-force`. Linux with Go 1.24 uses a pinned directory
descriptor via procfs. On other supported POSIX systems, file publication
requires Go 1.25 or newer for root-relative link and rename.
