# alpha-dag

Compare named terms up to alpha equivalence, merge equal subterms in an ordered
forest, or verify a canonical constant/application DAG. Run from `tools/` with
Go 1.24 or newer. Each command reads stdin by default. Use `-in path` for a file
or `-in -` for stdin.

```sh
go run ./alpha-dag equiv <<'JSON'
{"left":{"kind":"lam","binder":"x","body":{"kind":"var","name":"x"}},
 "right":{"kind":"lam","binder":"y","body":{"kind":"var","name":"y"}}}
JSON

printf '%s' '{"nodes":[{"app":[1,2]},{"const":"p"},{"const":"p"}],"roots":[0]}' |
  go run ./alpha-dag canonicalize -mode hash -format binary |
  go run ./alpha-dag verify -format binary
```

## Inputs and results

* `canonicalize [-mode sort|hash] [-format json|wire|binary]` accepts one
  `term`, a nonempty array of `terms`, or a table with `nodes` and `roots`.
  Raw tables use the wire constructors below and allow forward references and
  duplicates. Every row must be reachable and the graph must be acyclic.
  The default JSON summary gives nodes, ordered root IDs, raw and canonical
  node counts, their ratio (raw divided by canonical), and a `wire` JSON string
  for constant/application forests. Only those forests support wire and binary output.
* `equiv` accepts `left` and `right` or exactly two `terms`. It reports
  `equivalent`, both root IDs and both counts. Inequality is a successful result.
* `verify [-format json|binary]` checks the exact bytes and reports
  `valid`, node count and root count. Errors go to stderr with nonzero status.

Each term is an object with a `kind` and the fields below.

| Kind | Fields |
| --- | --- |
| `var`, `const` | `name` |
| `app` | `fn`, `arg` |
| `lam`, `pi` | `binder`, `domain` (optional for lambdas), `body` |
| `let` | `binder`, optional `type`, `value`, `body` |

Binders accept optional unsigned 32-bit `info` (default zero). Only the body
sees the new binder. A variable refers to the nearest matching binder by
zero-based de Bruijn index. Free names and constants retain distinct tags.
Omitted domains and types contribute a dedicated `missing` leaf to the counts.
Names are nonempty Unicode scalar strings with no normalization.

Limits are 4 MiB per input JSON or wire payload, 256 JSON container levels,
100,000 nodes and 100,000 roots. Binary framing adds eight bytes. Duplicate
keys, unknown fields, nulls and malformed Unicode are errors.

## Sharing and ordering

Kahn's algorithm processes leaves first, releasing each parent one height
after its tallest child. The default sort mode orders each height by tag,
metadata, payload and ordered child IDs. Symbol comparisons use the actual
strings. Equal adjacent keys receive one ID. This takes O(N log N) key
comparisons and O(N) space for N nodes, plus root and string storage.

Hash mode first interns full keys in chains with one bucket per input node.
Exact comparisons resolve collisions. This pass takes expected O(N) time.
The CLI sorts the reduced graph for deterministic output. Comparing root IDs
within one arena takes O(1). IDs are local to that arena.

## Wire format

```json
{"nodes":[{"const":"p"},{"app":[0,0]}],"roots":[1]}
```

The JSON bytes end at the closing brace. Keys appear in the order shown.
Indices are unsigned decimal without leading zeros. Constants sort by Unicode
scalar sequence, followed by applications in increasing height and then
lexicographic child order. Each application references two earlier rows.
Roots form a nonempty ordered list and may repeat.

Strings follow Python's compact ASCII JSON escaping. Printable ASCII stays
literal except for double quotes and backslashes. Backspace, form feed,
newline, carriage return and tab use short escapes. Other scalars use lowercase
four-digit Unicode escapes, paired for supplementary characters.

Binary output prefixes the exact JSON byte count as an unsigned big-endian
64-bit integer. The verifier requires exact frame exhaustion. It checks strict
ordering at each height, scans backwards for reachability, and compares the
re-encoded bytes with the input without invoking the quotient engine.
