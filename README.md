![Sublemma — verified mathematics in Lean 4](assets/banner.svg)

## Math for the masses, one rung at a time

Sublemma is an open-source mathematics project. We simplify hard theorems
by breaking their proofs into a ladder of reusable lemmas. You can prove
one rung and help someone else reach the next. Deterministic tools keep
verification cheap and open to everyone, with no LLM required.

## Key areas

- [lemmas/](lemmas/) is the lemma ladder, a collection of reusable Lean results.
- [templates/](templates/) is for cross-problem proof methods and exact-verification patterns that apply beyond one problem family.
- [tools/](tools/) is for deterministic certificate generators and checkers
  that run without an LLM.
- [proofs/](proofs/) is for standalone, Palomar-ready Lean 4 theorems and disproofs.
- [docs/ROADMAP.md](docs/ROADMAP.md) tracks the deterministic-first agent build plan, Sleep Consolidation workflow, and prioritized phase epics.

## How to contribute together

- Open a [GitHub Issue](https://github.com/1-13rm0d/sublemma/issues) for bug
  reports, tool ideas, or lemmas worth simplifying — issues are open to
  everyone.
- Prove a rung in `lemmas/`. Look for a step that other proofs could reuse.
- Package a standalone proof or disproof in `proofs/` so anyone can build it.
- Build or improve a deterministic tool in `tools/` to generate or check
  certificates.

See [CONTRIBUTING.md](CONTRIBUTING.md) for current pull request guidelines
(PRs are currently restricted to collaborators and contributors) and Lean 4
standards.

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

## Field guide to proof terms

| Term | What it means | Famous example |
| --- | --- | --- |
| **Axiom** | A foundational rule accepted without proof as a starting point. | Euclid's parallel postulate (or the Axiom of Choice). |
| **Proposition** | A mathematical statement that is either true or false (in papers, also used for a proved result smaller in scope than a theorem). | "There are infinitely many primes" (true) or "All primes are odd" (false). |
| **Lemma** | A proved stepping-stone result used to build larger proofs — a rung on the ladder. | Euclid's lemma: if a prime divides `a × b`, it divides `a` or `b`. |
| **Theorem** | A major mathematical statement that has been rigorously proved. | The Pythagorean theorem (`a² + b² = c²`). |
| **Corollary** | A result that follows quickly and directly from a theorem just proved. | `√2` is irrational (from unique prime factorization). |
| **Conjecture** | A statement believed to be true, but not yet proved or disproved. | Goldbach's conjecture: every even integer > 2 is the sum of two primes. |

---

Sublemma is supported by [abliminal.com](https://abliminal.com).
