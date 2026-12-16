# Circuit proof finder

A local Rust CLI for finding accepted six- and seven-input monotone-circuit proofs that
can be transported by input permutation or Boolean duality. Requires Cargo
(Rust 1.75 or newer) and Git. The lookup itself uses only the index file.

Run these commands from the repository root.

```sh
cargo build --release --locked --manifest-path tools/circuit-finder/Cargo.toml
finder=tools/circuit-finder/target/release/circuit-finder
"$finder" index /path/to/pequalnp-proofs /tmp/pnp.cfi upstream/main
"$finder" find /tmp/pnp.cfi 4008241856 3939033216
"$finder" find /tmp/pnp.cfi 4276808426 4008241280
```

Set up `upstream` to point at the proof project's repository and fetch its main
branch before refreshing. Use `refresh` after fetching to update an existing
index from the changed proof files:

```sh
"$finder" refresh /path/to/pequalnp-proofs /tmp/pnp.cfi upstream/main
```

Refresh compares committed trees, so uncommitted work does not enter the
index. The incremental scan uses up to four Git commands, each with at most
512 changed proof paths and a bounded argument list. It falls back to a full
scan if the old commit is missing or the paths exceed those bounds.

Indexing, refreshing, and emitting drafts ignore local Git replacement refs
so a pinned commit always identifies its original tree and proof bytes.

`index` accepts a Git ref or pinned commit, defaults
to `upstream/main`, and scans UTF-8 statements in the files committed at that
revision. The scan reads Lean files as text regardless of Git diff attributes.
Each selected statement line must be valid UTF-8 and free of NUL bytes. A
clean statement can still be indexed if an unrelated line contains a NUL.
Draft emission decodes the full committed proof as UTF-8.

The index recognizes the literal six-input monotone statement whose two table
expressions both use `high * 2 ^ 32 + low` and the standard input-row
encoding. The indexer also accepts a signature with a line break immediately
after the theorem name and colon, followed by one indented statement line.
For this wrapped form, the scan skips a candidate if text before the header
contains a double quote, an escaped identifier opener (`«`), or a backtick
outside comments. This keeps declaration-shaped quotations out of the index.
When several matching signatures occur in one file, the scan requires a
single active header among those matches. An inline hit without a competing
match still uses the text selector.
Other statement shapes, such as definitions that hide the table, fall outside
this scan. A miss means no supported match was found at that revision.

`find` accepts one unsigned 64-bit word or two unsigned 32-bit words in
high/low order. Each word can be decimal or prefixed with `0x`. Each result
is one TSV line with these columns:

1. Source unit ID. The corresponding declaration is
   `PEqualNP.Outside.L_meta_<number>`.
2. Indexed Git commit.
3. Source path within that commit.
4. Source truth table in hexadecimal.
5. Comma-separated permutation, mapping each target input to the source input
   where its bit is placed.
6. Boolean dual flag. If true, complement the inputs and the result.

Every reported mapping is independently evaluated across all 64 inputs.
The index is sorted by canonical truth table, so warm lookups use binary
search and need neither Git nor the Lean checkout. Exit codes are 0 for
success, 1 for no match, and 2 for errors.

The orbit search uses an 11,504-byte precomputed swap schedule to preserve
the order of permutation witnesses. On x86-64 it compares dual candidates
before reversing their bits. Other targets compute the dual directly.

## Look up a batch

Use `find-batch` to look up several tables against one open index. Pipe
UTF-8 TSV with one query per line, starting with a unique, nonempty ID
without control characters, followed by one full word or two high/low words.

```sh
printf 'L-meta-92423\t4276808426\t4008241280\nzero\t0\n' |
  "$finder" find-batch /tmp/pnp.cfi
```

Results follow input order. A match line starts with the query ID and
`match`, followed by the six columns from `find`. Multiple matches for a
query are ordered by source unit number. A miss line contains the query ID
and `miss`. Exit 0 means all queries were processed, including misses.
Invalid input or an index error stops the batch with exit 2. Rows from
completed queries remain on stdout, so check the exit status before using
the output as a complete batch.

## Verify an index and use a match

To investigate an unexpected miss or check an index copied from another
machine, run:

```sh
"$finder" verify /tmp/pnp.cfi
```

`verify` walks every record to check sort order, unique unit IDs, and canonical
keys against the stored truth tables. It also replays each mapping to the
canonical table across all 64 inputs. An index header without records is invalid.
New and updated indexes use `CFIND002`, which checks the stored record count
against the file size before any lookup. This catches a copy that loses or gains
whole records. The current finder can still read `CFIND001` indexes. Rebuild
one with `index` to add the count check, and use the current finder to read new
indexes. A fresh build also confirms coverage of the Git revision.

The examples recover L-meta-44406 and L-meta-48184, accepted in
[#54601](https://github.com/open-goat/pequalnp-proofs/pull/54601) and
[#53439](https://github.com/open-goat/pequalnp-proofs/pull/53439), respectively,
when those proofs are present at the indexed revision. A match is input for
a Lean transport proof. Check the generated file with Lean in the target project.

## Generate a Lean draft

Use a separate scratch destination and pass the target theorem skeleton.

```sh
"$finder" emit-lean /path/to/pequalnp-proofs /tmp/pnp.cfi L-meta-48184 \
  /path/to/pequalnp-proofs/lean/PEqualNP/Outside/L_meta_92423.lean \
  > /tmp/L_meta_92423.lean
```

The emitter reads the source certificate from the exact indexed commit,
verifies its truth table and the transport, preserves the target signature,
and places the certificate and transport in separate namespaces. It
supports source and target tables whose all-ones row is true and rejects
source imports outside the target's permitted imports and Mathlib.

When only one line looks like the table theorem, the header scan skips
ordinary and raw strings, character literals, escaped identifiers, and
comments. It also skips simple syntax quotations and interpolation
expressions in adjacent `s!"`, `m!"`, and `f!"` forms. Spaced forms of those
interpolation prefixes and complex quotations keep the previous
single-header selection.

A permutation-only match can use a smaller transport proof when the standard
draft would exceed the 512 KiB limit.

Use `smallest` in place of the source unit to try all compatible sources for
this truth table and emit the smallest complete draft. This ranks by file
size, a heuristic only. A smaller certificate can still cost more to check.

The generator embeds the source certificate in a single file. Verify the
result with Lean before relying on the transported proof.

The [Lean certificate benchmark notes](benchmarks/lean-certificate.md) record
timings for proof selection and incremental refresh.

## Seven-input monotone proofs

Build a separate index for the `mono7-class-v2` family. Its statements
use a single 128-bit table literal in both the `HasCircuitSize 7` premise and
the `Monotone2` conclusion. The input order is the one in the statement,
with input zero in the least significant position of the assignment index.

```sh
"$finder" mono7 index /path/to/pequalnp-proofs /tmp/mono7.idx upstream/main
"$finder" mono7 find /tmp/mono7.idx 340204474939200438428758136060601497728
"$finder" mono7 emit-lean /path/to/pequalnp-proofs /tmp/mono7.idx smallest \
  /path/to/target-skeleton.lean > /tmp/target-draft.lean
```

The query above transports the table of merged L-meta-114943 by a permutation
and duality. `find` accepts decimal or `0x` hexadecimal. It checks all 5,040
coordinate permutations and their Boolean duals when canonicalizing a table,
then independently checks each returned mapping on all 128 assignments.
The first six TSV fields match those of the six-input finder. The last two
give the committed file size in bytes and a size hint. Rows are sorted by
source bytes within the orbit. `near-limit` means the source and the
unexpanded transport template together reach 512 KiB. `source-over-limit`
means the source alone exceeds that size. Drafting checks the exact final
byte count, including namespaces, imports and the target theorem.

Use `smallest` to rank complete usable drafts or pass a source such as
`L-meta-114943`. The emitter copies its certificate from the indexed
commit, attributes the source, and writes long decimal natural literals
in hexadecimal with the same value. A permutation preserves circuit size
on every table. The dual transport additionally needs both tables to be
true at the all-ones input to justify complementing an output wire.

The index accepts only the explicit literal statement, including its
standard row encoding. For example, merged theorems assuming the input
circuit contains at most one NOT gate cannot be applied to the unrestricted
premise of this family without proving an additional result.
Run `mono7 index` again on a new Git revision to pick up newly merged proofs.

## Recover ordinary AON witnesses from signed DAGs (`polarize`)

Given a six-input signed binary DAG (where wire complements are free, written as
newline- or semicolon-separated `and <w1> <w2>`, `or <w1> <w2>`, and `out <w>`
statements with `~` or `!` marking negated wires), `polarize` selects internal
wire polarities via De Morgan's law and shares at most one materialized `NOT`
gate per wire whose opposite polarity is needed:

```sh
"$finder" polarize --expect-table 18446655015575194881 /path/to/signed.dag
```

- Exhaustively compares all `2^G` polarity assignments for `G <= --exhaustive-limit` (default and maximum `20`), falling back to deterministic multi-start coordinate descent (`local`) for larger DAGs up to 64 gates.
- Independently replays both the signed DAG and the resulting ordinary AND/OR/NOT gate tape across all 64 input rows, refusing to emit a tape on mismatch.
- Reports `signed_binary_gates`, `paid_aon_gates`, and `materialized_nots` separately, labels every output `witness_kind	upper-witness`, keeps both `signed_dag` and `ordinary_tape` (Lean `⟨[...], out⟩` format) available for independent replay, and exits `1` if `--expect-table` does not match or `2` on invalid input/flags/symlinks.
