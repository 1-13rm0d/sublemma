![Sublemma — verified mathematics in Lean 4](assets/banner.svg)

## North Star

Advance open mathematics by publishing verified Lean 4 theorems, reusable
lemmas, and deterministic certificate tools that run without an LLM.

## Key areas

- [proofs/](proofs/) contains standalone Lean projects. Each pairs a theorem
  statement with a complete proof.
- [lemmas/](lemmas/) is for results shared across formalizations.
- [tools/](tools/) is for deterministic certificate generators and checkers.

## Catalog

| Project | Theorem | Source |
| --- | --- | --- |
| [proofs/arxiv-2303-05723](proofs/arxiv-2303-05723/) | [Connected split graphs are 3-admissible](proofs/arxiv-2303-05723/Solution.lean) | [arXiv:2303.05723](https://arxiv.org/abs/2303.05723) |

The proof connects the clique as a star and attaches each remaining vertex
to a neighbor in the clique. Every original edge has a clique endpoint,
so its endpoints are at most three tree edges apart.

## Verify locally

Install [elan](https://github.com/leanprover/elan) and run the following
from the repository root. The project pins Lean and Mathlib to v4.33.1.

```sh
cd proofs/arxiv-2303-05723
lake exe cache get
lake build
printf 'import Solution\n#print axioms Sublemma.Arxiv230305723.main\n' | lake env lean --stdin
```

`Challenge` and `Solution` export the same theorem name for comparison.
Import them separately. The build warns about the placeholder in
`Challenge.lean`. The axiom check on `Solution` should list only
`propext`, `Classical.choice`, and `Quot.sound`.

When a tool is added, run `go test ./...` from its Go module or
`cargo test --workspace` from its Rust workspace.

## Contributing

- License contributions under [Apache-2.0](LICENSE).
- Start every `.lean` file with `module` on its own line. Use regular files,
  never symlinks.
- Keep each Lean file at or below 10,000 physical lines. Each `Challenge.lean`
  must also fit within 1,000 lines and 100 KiB (102,400 bytes).
- Use only the three standard axioms above. No `sorry` in proofs or lemmas.
  The sole exception is the statement stub in the cataloged challenge.
- Run the build and check the solution’s axioms before submitting changes.
  CI checks source formatting, sizes, symlinks, and placeholder tokens on
  every push and pull request.
