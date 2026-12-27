# finite-enum

Enumerate finite Cartesian products, verify or search for exact-cover block
designs, derive local row choices from pinned incidence matchings, and emit
Lean 4 certificates for supported modes. The Go CLI runs offline with no external
dependencies.

```sh
cd tools
go run ./finite-enum -spec problem.json -format markdown -emit certificate.lean
lean certificate.lean
```

## Input

Use `-spec FILE` or `-spec -` to read one JSON object. Keys are case-sensitive.
Unknown fields, duplicate keys, nulls, and non-integer numeric fields are
invalid. Each spec requires `max_decisions` (1 through 1,000,000) and
`max_bits` (1 through 4096). The latter bounds the bit length of the magnitude
of integer domain values, literals, table entries, and evaluated results.

```json
{
  "mode": "count",
  "max_decisions": 1000,
  "max_bits": 64,
  "vars": [
    {"name": "x", "kind": "zmod", "size": 5},
    {"name": "y", "kind": "zmod", "size": 5}
  ],
  "predicate": {
    "op": "=",
    "args": [
      {"op": "mod", "args": [{"op": "pow", "args": [{"var": "x"}, 2]}, 5]},
      {"var": "y"}
    ]
  },
  "expected_count": 5
}
```

### Cartesian modes

All Cartesian modes require a `vars` array and a Boolean `predicate`.
Each domain has a unique `name` and one of these forms.

| Kind | Additional fields | Values, in order |
| --- | --- | --- |
| `fin`, `zmod` | Positive `size` | Integers from zero through size minus one |
| `icc` | `lo`, `hi` with `lo <= hi` | The inclusive integer interval in ascending order |
| `bool` | | `false`, then `true` |
| `set` | Nonempty array `values` of distinct integers | Values sorted numerically |

Domain bounds and values are signed 64-bit integers. Residue domains enumerate
canonical representatives. Use explicit `mod` in the predicate for residue
arithmetic. An empty variable array describes a product containing one empty
tuple. The last coordinate changes fastest. Tuple coordinates follow the
variable declaration order. Variable and table names use up to 64 ASCII letters,
digits, and underscores, starting with a letter or underscore. Each spec can
declare up to 64 variables across the two products.

- `forall_check` returns `proved` or the first `counterexample`.
- `forall_exists` also requires `witness_vars`. It tries that product in
  canonical order for each outer tuple. Success reports the complete
  `witnesses` array of `{"a":[...],"b":[...]}` rows. A counterexample is the
  first outer tuple whose entire witness product fails.
- `count` returns `counted` with the exact `count`. Supply a nonnegative
  `expected_count` to obtain `proved` on equality or `mismatch` otherwise.
  `satisfying` lists the canonical prefix of satisfying tuples.
  `max_witnesses` defaults to 1000 and accepts 0 through 1,000,000. The
  report sets `truncated` when it omits rows. Lean emission includes the full
  list.

Each predicate evaluation consumes one decision. The CLI checks the entire
Cartesian bound up front, including the product of both cardinalities for
`forall_exists`. The reported decision count reflects actual evaluations.

### Expressions

Use integer and Boolean literals, variable references such as `{"var":"x"}`,
and operator objects such as `{"op":"+","args":[{"var":"x"},1]}`.
Arguments and results are statically checked. There is no implicit conversion
between integers and Booleans.

| Operators | Semantics |
| --- | --- |
| `+`, `-`, `int_sub`, `*` | Exact binary integer arithmetic |
| `nat_sub` | Subtraction clamped at zero, with nonnegative operands |
| `div`, `mod` | Euclidean quotient and nonnegative remainder with a nonzero divisor |
| `pow`, `powmod` | Nonnegative exponent. `powmod` takes a positive modulus as its third argument |
| `gcd`, `abs` | Nonnegative GCD or absolute value |
| `=`, `!=` | Equality or inequality between values of the same type |
| `<`, `<=`, `>`, `>=` | Integer comparisons |
| `dvd` | The first integer divides the second. Zero divides only zero |
| `and`, `or`, `not`, `implies` | Boolean operations, with short-circuit evaluation |
| `if` | Boolean condition followed by two branches of the same type. Only the selected branch is evaluated |
| `lookup` | Zero-based integer index into a named table |

For lookup, define e.g. `"tables":{"weights":[10,20]}` at the spec root and
use `{"op":"lookup","table":"weights","args":[{"var":"x"}]}`. Each table
must contain at least one integer. An evaluated out-of-bounds lookup or
invalid arithmetic operand produces a runtime error.

### Exact covers

Use `"mode":"set_system"` and an object `"set_system":{"v":7,"k":3,"t":2,...}`.
The point universe is `0..v-1`, with `1 <= t <= k <= v <= 1000000`.
Each block must contain `k` distinct points, blocks must be distinct, and
every `t`-subset must occur in exactly one block. Optional `block_count`
asserts the number of blocks.

- Supply `blocks` as an array of point arrays for verification. Success is
  `verified`. Invalid blocks, repeated incidences, and missing coverage
  produce `mismatch`.
- Omit `blocks` to search. Supply `candidates` to restrict the search to those
  blocks, or omit it to generate every `k`-subset. Algorithm X branches on the
  leftmost lexicographic incidence with the fewest compatible rows and tries
  those rows in lexicographic order. It returns `found` or `mismatch` if no
  cover exists.

Output blocks and their points are sorted. The decision budget charges
generated candidate points, incidence points during incidence construction
or verification, and column and row-compatibility inspections during search.

### Local row choices

Use `"mode":"row_choices"` to derive possible partners for selected coordinates
from a heavy-pair table and optional pinned matchings.

```json
{
  "mode": "row_choices",
  "max_decisions": 100,
  "max_bits": 64,
  "row_choices": {
    "heavy_pairs": [[0,1],[2,3],[4,5]],
    "target": [6,7],
    "requested": [0],
    "pins": [
      {"heavy_pair": [6,8], "rows": [[0,1]]}
    ]
  }
}
```

- `heavy_pairs` is a nonempty table indexed from zero. Each heavy pair,
  including `target` and each pin's `heavy_pair`, consists of two distinct
  nonnegative signed 64-bit labels. Endpoint order does not matter.
- `requested` is a nonempty array of distinct valid table indices whose
  heavy pairs are disjoint from `target`.
- `pins` defaults to `[]`. Each pin requires `heavy_pair` and `rows`. Its
  rows are unordered pairs of distinct valid coordinate indices, with no
  coordinate reused within the matching. The two endpoint heavy pairs and
  the pin's heavy pair must be pairwise disjoint. Empty matchings are valid.

Success returns `computed` and a `row_choices` array ordered by `index`.
Each record contains ascending `candidates` and an `exclusions` object keyed
by partner index. The first applicable `reason` wins: `self`, `target`
(partner intersects the target), `overlap` (endpoint heavy pairs intersect),
or `pinned` (the unordered row occurs in a pin intersecting the target).
A `pinned` exclusion includes the zero-based `pin` index of the first match.

Each requested coordinate costs one decision per table index, plus one per
pin row inspected after the first three exclusion checks. Only pins intersecting
the target are scanned, in input order, stopping at the first matching row.
`max_bits` bounds all heavy labels and the maximum table index. Budget
exhaustion returns no partial choices. This mode supports JSON and Markdown
only; `-emit` and `-format lean` are invalid.

## Output and exit status

- `-format json|markdown|lean` selects stdout format. The default is JSON.
- `-emit FILE` independently writes a Lean certificate on a completed result.
  Use an existing real directory. The CLI rejects output symlinks, hardlinks,
  nonregular files, symlink ancestors, and aliases of input files, including
  redirected stdin. Publication is atomic. Existing files require `-force`.
  Use an output directory whose ancestors are under your control.
- The emitted theorem is named `FiniteEnum.certificate` and states the encoded
  problem over mixed-radix `Fin` indices.
- `-max-bytes N` bounds spec input, defaulting to 4,194,304 bytes.

Exit 0 means `proved`, `counterexample`, `verified`, `found`, `counted`, or
`computed`.
Exit 1 indicates a runtime, spec, or stdout I/O error, a `budget_exceeded` result,
or a `mismatch`. Exit 2 indicates invalid flags or an invalid spec schema.

Certificates use Lean core and `decide +kernel`. The kernel checks the
translated predicate, the complete witness or count table when applicable,
and exact incidence coverage for a block design. The CLI emits source for
checking with Lean 4 core (see the repository's `lean-toolchain`). Its Go
decision budget is separate from Lean's elaboration and reduction limits.
