# disc-tree

Index first-order terms in a persistent compressed discrimination tree.
Keep named versions, explore alternative insertions and compare structural
candidates with syntactic unification.

## Example

Save this as `problem.json`. The repeated variable makes `pair` a candidate
for the first query, but no substitution can make the two constants equal.

```json
{
  "alphabet": {"a":0, "b":0, "f":2},
  "operations": [
    {"op":"snapshot","name":"empty"},
    {"op":"insert","term_id":"pair","term":{"fn":"f","args":[{"fn":"a"},{"fn":"b"}]}},
    {"op":"query","term":{"fn":"f","args":[{"var":"x"},{"var":"x"}]}},
    {"op":"snapshot","name":"first"},
    {"op":"rollback","name":"empty"},
    {"op":"insert","term_id":"pair","term":{"var":"y"}},
    {"op":"query","mode":"generalization","term":{"fn":"a"}},
    {"op":"rollback","name":"first"},
    {"op":"enumerate"}
  ]
}
```

Run from `tools/`. Both commands default to stdin (`-spec -`) and exit
nonzero on invalid input.

```sh
go run ./disc-tree -mode run -spec problem.json > transcript.json
go run ./disc-tree -mode verify -spec transcript.json
```

Verification returns `{"status":"verified"}` after rebuilding from the
embedded spec and comparing every result and counter. Check the embedded
spec against the intended input separately. Replay cannot authenticate a
different, internally consistent transcript.

## Contract

Use a JSON object mapping nonblank symbols to nonnegative integer arities.
The symbol `*` is reserved. Each term has either a nonblank `var` name or a
declared `fn` with exactly its ranked number of `args`. Constants may omit
`args`. Names and IDs are case-sensitive strings. Nulls, duplicate keys,
unknown fields, empty optional strings and trailing values fail decoding or
validation. Specs and transcripts are limited to 16 MiB each and 255 and
256 levels of JSON nesting respectively.

- `insert` requires a term and a nonblank `term_id` unique in the live version.
  Distinct IDs may share a term.
- `snapshot` saves the current root and immutable history under a globally
  unique nonblank `name`. `rollback` restores a previously saved name.
  Snapshots remain available across branches. The engine reserves name
  slots before replay. Saving and restoring copy two pointers with zero
  node allocations and expected constant time.
- `query` takes a term. The default `mode` is `unify`. Stored wildcards
  jump to the precomputed end of a query subterm. Query wildcards consume
  one stored subterm by counting open argument slots across edges.
  `generalization` enables only stored wildcards. `exact` compares literal
  flattened symbols, including stars. Both result arrays are sorted by ID.
  `unifiable_matches` filters the selected candidates using Robinson
  unification with variables renamed apart and an occurs check.
- `enumerate` returns `entries` ordered lexicographically by flattened
  sequence then ID, using bytewise string order.

The transcript contains the normalized `spec`, one `results` item per
operation in input order and `invariants` set to `passed`. Unused counters
are zero. Duplicate-ID checks and independent candidate and enumeration
checks scan the live history. Tree counters exclude these checks.

## Invariants and witnesses

Flatten applications in preorder and replace every variable occurrence
with a nullary star. Check that the sum of arity minus one stays nonnegative
on proper prefixes and ends at −1. Thus an edge split has two nonempty
suffixes. Insertion copies the radix path, payload on append and immutable
AVL search paths, preserving prior versions.

For length L and H = floor(log₂(alphabet size + 2)) + 1 (including the
reserved star in the ranked alphabet), Theorem 1 bounds radix allocations
by L + 3, AVL allocations by 6(L + 2)H and AVL steps by 4(L + 2)H.
Allocations count constructed nodes including rotation intermediates.
Steps count nonempty AVL nodes examined during lookup and update.
`shared_children` counts unchanged direct child pointers retained along
the copied path, including children inherited by a split suffix.

For Theorem 2 each query is checked against structural matching over the
original terms. In unify mode every live term is also independently tested
for unifiability. Traversal counts inspected edge symbols (including
mismatches), distinct entered radix nodes including the root, and keyed
AVL searches including misses. In-order scans use no keyed lookups.

Theorem 3 has two broad-traversal tests. For all binary words of unary
symbols of length 4, 6 or 8, querying `f(x,c1)` against `f(w(c0),c0)`
visits at least twice as many positions as terms and returns nothing.
Querying `f(x,x)` against 32 terms `f(u^j(c0),u^j(c1))` returns every ID
as a candidate and no unifiable matches.
