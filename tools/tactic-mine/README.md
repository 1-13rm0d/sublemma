# tactic-mine

Extract Lean 4.35.0-rc2 tactic transitions and validate the resulting JSONL.
Run these commands from `tools/` with Go 1.24 or later. Use trusted Lean
sources and Lake projects because elaboration can execute code.

## Extract

For a standalone file that needs only Lean Core, run

```sh
go run ./tactic-mine extract -files Demo.lean -out demo.jsonl -json
go run ./tactic-mine validate -in demo.jsonl -json
```

For a Lake project with Mathlib sources and cached dependency `.olean` files,
use the project directory containing `.lake/packages/mathlib/`.

```sh
project="$(cd ../lemmas && pwd)"
go run ./tactic-mine extract -lake-dir "$project" \
  -modules Mathlib.Data.Nat.Basic -out nat.jsonl -report nat-report.json \
  -blocklist blocklist.json -timeout 180s -json
go run ./tactic-mine validate -in nat.jsonl -blocklist blocklist.json -json
```

Both commands accept an optional `-blocklist`. Omit the flag for an ungated
run. Repeat `-modules` and `-files` or separate values with commas. A file's
module is its basename without `.lean`, except under the selected Mathlib
root where its relative path determines the dotted name. Conflicting files
with the same module are rejected.

Use `-jobs N` to run up to N modules concurrently (default `1`, range `1..64`).
For identical inputs, JSONL bytes, report module order, retained counts and
hashes match `-jobs 1`. Timing, throughput and memory measurements can vary.
The first module error cancels sibling processes. The driver waits for them
to exit and returns that error without publishing `-out` or `-report`.
The driver holds the batch in memory for global sorting. More concurrent
Lean processes can increase memory use. The timeout defaults to 180 seconds
per Lean process. Set `-lean-bin` and `-mine-lean` to override `lean` and
`tactic-mine/Mine.lean`. Paths are relative to the caller.

To inspect raw events without building Mathlib, run

```sh
script="$PWD/tactic-mine/Mine.lean"
(cd "$project" && lake env lean --run "$script" \
  .lake/packages/mathlib/Mathlib/Data/Nat/Basic.lean Mathlib.Data.Nat.Basic)
```

Standalone usage is `lean --run tactic-mine/Mine.lean Demo.lean Demo`.
The script elaborates the source, walks the InfoTrees and emits raw events
for tactics with an enclosing declaration, a source span and initial goals.
Nested tactics can produce multiple events for a span.

## JSONL contract

Each line is a UTF-8 JSON object with exactly these fields.

| Field | Meaning |
| --- | --- |
| `module`, `decl_name` | Nonempty module and enclosing declaration names |
| `line`, `col` | One-based source line and zero-based Lean column |
| `tactic` | Nonempty trimmed source text |
| `goals_before`, `goals_after` | Arrays of goal strings from `Meta.ppGoal` in the respective metavariable contexts. The first must be nonempty. |
| `constants_used` | Sorted unique constant names from the declaration type and value, excluding internal details and auxiliary recursors |
| `sha256` | Lowercase hex SHA-256 of the compact Go `encoding/json.Marshal` encoding of `[goals_before,tactic,goals_after]`, without a newline |

The Go driver adds the hash and keeps the first row per hash after sorting by
`(module, decl_name, line, col, sha256)`, breaking ties by the constants list.
Validation rejects duplicate keys, nulls, missing or extra fields, invalid
hashes and repeated hashes. The line limit is 16 MiB.

## Contamination and metrics

Supply the nonempty JSON array from `proof-bench` with `problem_id`, `family`
and `module_prefix` on every entry. The optional `statement_sha256` is unused.
The gate matches each value case-sensitively against complete dot-separated
components of either name, including qualified sequences. For example,
`A.B` matches `A.B.C` and `X.A.B` but leaves `A.Beta` alone. A malformed list
or overlap exits 1. Extraction checks raw rows before deduplication and
publishes no new output on contamination. Revalidate with the same list.

`-json` prints the extraction report or validation count. Extraction also
accepts `-report` for a JSON file with `modules` and `total`. Each records
raw and retained counts, wall milliseconds, retained transitions per second,
peak process RSS in KiB (zero when unavailable), and SHA-256 of the exact
retained JSONL bytes including newlines. Module times cover the subprocess.
Total time includes decoding and deduplication, and total RSS is the maximum
across processes. A module whose rows all duplicate earlier rows contributes
an empty byte sequence.
