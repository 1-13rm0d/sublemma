# residue-cert

`residue-cert` checks bounded modular claims offline. The Go CLI uses the standard library. Its Lean output uses Mathlib.

```sh
cd tools
go build -o residue-cert ./residue-cert
./residue-cert -spec cover.json
./residue-cert -spec cover.json -format lean
./residue-cert -spec cover.json -format markdown -emit Cover.lean
```

| Flag | Behavior |
| --- | --- |
| `-spec FILE` | Required UTF-8 JSON object. Use `-` to read stdin. |
| `-format json\|markdown\|lean` | Stdout format. Default `json`. Markdown includes the same evidence as JSON. |
| `-emit FILE` | Also write the Lean certificate atomically. The parent directory must already exist. |
| `-force` | Allow replacement of an existing regular, singly linked output file. Requires `-emit`. |
| `-max-bytes N` | Bound bytes read from the spec. Default 4,194,304. |

Output requires real directory ancestors. Emission refuses symlinks, multiply linked destinations, and aliases of the spec inode, including a regular file redirected into stdin. Output uses Go 1.25+ root-relative publication or an opened directory through procfs on Linux with Go 1.24. Other systems require Go 1.25+ for `-emit`. Use an output directory controlled by the invoking user. Replacement checks the destination immediately before the atomic rename.

Exit **0** means the check completed with one of the documented verdicts. Exit **1** means an I/O, output, or resource error. Resource errors include `budget_exceeded` in stderr. Exit **2** means invalid flags or spec, including null values, duplicate keys, unknown fields, and nonpositive moduli. A failed check emits no certificate. JSON encodes exact integers as decimal numbers. Use a JSON reader that preserves integer precision when consuming large values.

## Covering systems

```json
{
  "mode": "covering",
  "classes": [
    {"residue": 0, "modulus": 2},
    {"residue": 0, "modulus": 3},
    {"residue": 1, "modulus": 4},
    {"residue": 5, "modulus": 6},
    {"residue": 7, "modulus": 12}
  ],
  "distinct_moduli": true,
  "max_lcm": 12
}
```

Set `odd_moduli` or `distinct_moduli` to enforce those restrictions. Both default to false. Optional `min_modulus` sets a positive inclusive minimum. The checker accepts non-coprime moduli and canonicalizes signed residues to `[0, m)`. The empty system has period 1 and leaves residue 0 uncovered.

The checker forms exact LCMs with arbitrary-precision integers and stops as soon as a partial LCM proves a budget breach. A `covered` report gives the zero-based index of the first matching class for each residue and the quotient `LCM / modulus` for each class. The Go renderer computes the reduced witness period as the LCM of the moduli of classes selected by the covering table and emits it as `Period := Fin <period>` for Lean to verify; Lean checks the reduced-period quotients and finite witness table over that period, then transports each integer `n` through `n % period` using divisibility. An `uncovered` report gives the smallest uncovered residue and its reduced residue and the class's reduced residue for every class. Lean checks non-membership for the reported witness.

## Obstructions and reachability

```json
{
  "mode": "obstruction",
  "modulus": 9,
  "max_modulus": 9,
  "variables": [{"name": "x"}],
  "expression": {"op": "pow", "args": [{"op": "var", "name": "x"}, {"op": "const", "value": 2}]},
  "targets": [2]
}
```

Variable names use up to 32 ASCII letters, digits, or underscores and begin with a letter. Each variable ranges over the canonical integer representatives of `ZMod modulus`. A variable can supply `"residues": [0, -1]` to restrict its domain. Lists are reduced, deduplicated, and sorted. An explicit empty list makes the Cartesian product empty.

| Expression | Meaning |
| --- | --- |
| `{"op":"const","value":n}` | Signed integer literal |
| `{"op":"var","name":"x"}` | Canonical integer representative of a declared variable |
| `{"op":"+","args":[a,b]}`, `-`, `*` | Exact integer arithmetic |
| `{"op":"pow","args":[a,e]}` | Exact power with a nonnegative integer exponent |
| `{"op":"mod","args":[a,m]}` | Euclidean remainder with positive modulus |
| `{"op":"powmod","args":[a,e,m]}` | Modular power with nonnegative exponent and positive modulus |

The checker reduces the final expression modulo `modulus`. Intermediate operations have the integer semantics above, so an inner remainder or exponent uses the value at that node. Use either `targets` or a `predicate` object with `op` and `residues`. `=` and `!=` each take one residue. `in_set` and `targets` take a nonempty list.

Both verdicts include the full `table` in lexicographic tuple order. `reached` lists each reached residue in ascending order with its first witness tuple. `reachable` also gives the first tuple satisfying the predicate. For `obstructed`, Lean checks the negated predicate over finite representatives and transports it to `ZMod`, using the given domain restrictions.

## Searching for an obstructing modulus

```json
{
  "mode": "search_obstruction",
  "min_modulus": 2,
  "max_modulus": 12,
  "variables": [
    {"name": "a", "divisible_by": [3]},
    {"name": "b"},
    {"name": "c"},
    {"name": "d"}
  ],
  "expression": {"op": "+", "args": [
    {"op": "+", "args": [
      {"op": "pow", "args": [{"op": "var", "name": "a"}, {"op": "const", "value": 3}]},
      {"op": "pow", "args": [{"op": "var", "name": "b"}, {"op": "const", "value": 3}]}
    ]},
    {"op": "+", "args": [
      {"op": "pow", "args": [{"op": "var", "name": "c"}, {"op": "const", "value": 3}]},
      {"op": "pow", "args": [{"op": "var", "name": "d"}, {"op": "const", "value": 3}]}
    ]}
  ]},
  "targets": [4]
}
```

`search_obstruction` scans candidate moduli in `[min_modulus, max_modulus]` (`min_modulus` defaults to `2` and must be `>= 2`; `max_modulus` must be `>= min_modulus` and `<= 100,000`) and stops at the first **checked** modulus where no assignment satisfies the predicate (`status: "obstructed"`, with `checked_moduli` and `skipped_moduli` reported; a smaller skipped modulus could also obstruct). If at least one modulus is checked and every checked modulus is reachable, the report returns `status: "exhausted"` with a `search` summary (`min_modulus`, `max_modulus`, `checked_moduli`, `skipped_moduli`); requesting `-format lean` or `-emit` on `exhausted` exits `1`. Candidate moduli whose domain Cartesian product exceeds the per-modulus assignment limit are skipped; if every modulus in range is skipped, the command exits `1` with `budget_exceeded`. Aggregate expression-evaluation, domain-preparation, and target-preparation work across the search is capped at `2,000,000`.

Variables reuse the `obstruction` schema and additionally accept nonempty lists of positive integers in `divisible_by` (`d | x`) and `not_divisible_by` (`¬ d | x`). On any variable, `residues` is mutually exclusive with `divisible_by` / `not_divisible_by` (and divisibility guards are rejected in single-modulus `obstruction` mode). At candidate modulus `m`, `d | x` retains residues `r` with `gcd(d, m) | r`, and `¬ d | x` excludes residues `r` with `r % d = 0` whenever `d | m`.

When `search_obstruction` finds an obstruction for a pure polynomial expression (`const`, `var`, `+`, `-`, `*`, and `pow` with a `"const"` nonnegative exponent) without explicit `residues` lists, Lean emission projects out structurally inert variables (variables appearing only inside subexpressions that vanish modulo `m`, reported in `inert_variables`) from `finiteObstruction`. When total declared divisibility guards are at most `64` and every active constrained variable's domain-check cost `m * |domain|` is at most `20,000`, Lean emission outputs both the primary `ZMod m` theorem (`ResidueCert.obstructed`) and a companion integer-facing theorem `ResidueCert.intObstructed` carrying the declared divisibility hypotheses; otherwise (or for expressions using `mod`, `powmod`, non-constant exponents, or explicit `residues`), it emits only the `ZMod m` theorem.

## Power lifts

```json
{
  "mode": "power_lift",
  "base": 3,
  "range": {"min": 2, "max": 10000},
  "filter": "primes",
  "lift": 3
}
```

Supply an inclusive integer `range` or a nonempty `candidates` list of distinct integers, each at least 2. Optional `filter` is `all` (default), `primes`, or `composites`. Filtering uses an exact sieve. For each retained candidate `n`, the modulus is `n ^ lift` with default `lift = 1`. Supply a fixed nonnegative `exponent` or a signed `exponent_offset` with default `-1` so that the exponent is `n - 1`. `target` defaults to 1 and is reduced per modulus.

The report lists each retained candidate, its modular result, and one squaring step per exponent bit from least to most significant. Each step gives the reduced factor, whether it was multiplied into the accumulator, and the reduced accumulator after that step. Composite filtering also records a proper factor of the candidate. `found` gives the zero-based indices of all hits. `exhausted` means every retained candidate in this run missed. Lean checks the residue table with a kernel-verified binary power function, the lift modulus, the applicable prime or factor facts, and the bounded hit or exhaustion claim.

## Multiplicative order

Use `{"mode":"order","base":2,"modulus":1093,"expected_order":364}` to
compute the exact multiplicative order. `base` is a required signed integer;
`modulus` must be at least 2 and coprime to the base. `expected_order` is
optional, must be positive, and a mismatch is an invalid specification (exit
2). The result includes the canonical base, Euler totient, order, and each
prime factor of the order with exponent and the corresponding non-one power
residue. Invalid inputs exit 2; exceeding a budget exits 1 with
`budget_exceeded`.

Exact trial division is bounded to moduli at most 10^12; the prime factors of
the resulting order must be at most 10^6. Integer inputs also use the common
4096-bit limit. Modular powers use `math/big`, so products do not wrap at
2^32. `-format lean` emits `ResidueCert.order`, a theorem about Mathlib's
actual `orderOf` in `ZMod`, using an explicit factorization and binary modular
exponentiation.

## Bounds and proof scope

The LCM table, modulus, assignment count, candidate count, and aggregate squaring transcript are capped at 100,000 entries. Optional `max_assignments` lowers the assignment limit. The checker also bounds expression/cover work, intermediate integer size (4,096 bits), variable count (16), expression nodes (256), and exact prime filtering and range endpoints (1,000,000).

The CLI emits source. Run `lake env lean Cover.lean` in a Mathlib project to check the certificate. Large certificates may require Lean resources beyond those needed for the Go check. In particular, a bounded prime scan establishes exhaustion only over the checked candidates.
