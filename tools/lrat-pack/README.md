# lrat-pack

Convert a DIMACS formula and its ASCII RUP-only LRAT proof into Lean declarations for `PEqualNP.Library.LRAT.Checker`.

```sh
go build -o /tmp/lrat-pack ./tools/lrat-pack
/tmp/lrat-pack -standalone example.cnf example.lrat > Example.lean
```

From the `lean` directory of the proof checkout, run `lake build PEqualNP.Library.LRAT.Checker` and then `lake env lean /path/to/Example.lean`. The kernel verifies `NumericRUP.unsat` for the included numeric formula. The standalone output uses the checker API at [proof repository revision c1ff2177](https://github.com/open-goat/pequalnp-proofs/blob/c1ff21776f57a6a84411f48c033d3a1b8dab9594/lean/PEqualNP/Library/LRAT/Checker.lean).

By default the tool writes a Lean fragment. Place it in a namespace with `open PEqualNP.Library.LRAT` and a definition `F : List (List Nat)` for the original encoding. The final theorem is `unsat : ¬ FormulaSat F`. A circuit bound also needs the lemma connecting that encoding to physical circuits. [Worked circuit examples](https://github.com/m66se/toolset/issues/362)

| Option | Effect |
| --- | --- |
| `-standalone` | Include the checker import, packed DIMACS formula and axiom report. |
| `-seg N` | Start a new proof segment after at least N normalized hints. The default is a single proof. Segment boundaries include the clauses needed later, so more segments can increase output size. |
| `-chunk N` | Emit at most N packed words in each data definition. The default is 2,000. |
| `-rank` | Assign shorter numeric keys to more frequently referenced clauses. The default assigns keys in creation order. |

The input format uses one zero-terminated clause per DIMACS line. Literal variable indices fit a positive signed 32-bit integer. LRAT additions use nonzero unsigned 64-bit identifiers. The packer follows addition dependencies back from the first derived empty clause, ignores deletions and reconstructs each retained propagation step through its first conflict. Negative RAT hints are unsupported.

The process keeps clause literals, proof offsets and clause metadata in memory. Normalized hints are spooled to the system temporary directory. The input proof must therefore be a seekable file, with enough temporary storage for the spool and enough output space for the Lean declarations. The Go binary has no runtime dependency on Python. [Pinned differential replay and build, time and memory measurements](https://github.com/m66se/toolset/issues/363)
