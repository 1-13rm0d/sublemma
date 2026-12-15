![Sublemma — verified mathematics in Lean 4](assets/banner.svg)

## Math for the masses, one rung at a time

Sublemma is an open-source mathematics project. We simplify hard theorems
by breaking their proofs into a ladder of reusable lemmas. You can prove
one rung and help someone else reach the next. Deterministic tools keep
verification cheap and open to everyone, with no LLM required.

## Key areas

- [lemmas/](lemmas/) is the lemma ladder, a collection of reusable Lean results.
- [tools/](tools/) is for deterministic certificate generators and checkers
  that run without an LLM.
- [proofs/](proofs/) is for standalone, Palomar-ready Lean 4 theorems and disproofs.

## How to contribute together

- Prove a rung in `lemmas/`. Look for a step that other proofs could reuse.
- Package a standalone proof or disproof in `proofs/` so anyone can build it.
- Build or improve a deterministic tool in `tools/` to generate or check
  certificates.

## Verify locally

Install [elan](https://github.com/leanprover/elan), then run this example
from the repository root using the pinned Lean v4.35.0-rc2 toolchain.

```sh
cd proofs/arxiv-2303-05723
lake exe cache get
lake build
printf 'import Solution\n#print axioms Sublemma.Arxiv230305723.main\n' | lake env lean --stdin
```

Check the output of `#print axioms` against the standards below. For tools,
run `go test ./...` from the Go module or `cargo test --workspace` from the
Rust workspace.

## Standards

- License contributions under [Apache-2.0](LICENSE).
- Start every `.lean` file with `module` alone on the first line.
- Limit each `.lean` file to 10,000 physical lines. Each `Challenge.lean`
  must fit within both 1,000 physical lines and 100 KiB.
- Use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
- No `sorry` in proofs or lemmas.
