# Circuit finder benchmarks

These measurements from 2026-11-30 used a local checkout of
[pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs).
Timings depend on the proof and the checkout.

## Choosing a smaller certificate

At revision `0adf845e0225c148891e8c013c497e0c7d30f289`, the original
[L-meta-15999](https://github.com/open-goat/pequalnp-proofs/pull/19888)
and a proof transported from
[L-meta-15331](https://github.com/open-goat/pequalnp-proofs/pull/20006)
had the same theorem signature and used only `propext`, `Classical.choice`
and `Quot.sound`.

Lean 4.36.0 checked the two files in serial ABBA order using
`lake env lean -j 3 -D linter.dupNamespace=false` with `#print axioms` appended.

| Proof | Bytes | Wall time (seconds) |
| --- | ---: | --- |
| Original | 479,772 | 137.90, 140.79 |
| Transported | 40,932 | 53.07, 59.65 |

Peak memory was similar. The `smallest` option ranks drafts by bytes.
Checking time can vary independently of file size.

## Refreshing an index

Updating from `91691b9df` to `0adf845e` changed 178 proof paths and
increased the index from 7,290 to 7,372 entries. Three serial full scans
took 15.495, 15.723 and 15.618 seconds. Incremental refreshes took 0.233,
0.244 and 0.253 seconds. Forward and reverse refreshes matched the
corresponding full scans byte for byte.
