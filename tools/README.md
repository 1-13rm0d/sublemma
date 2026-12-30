# Deterministic certificate tools

| Tool | Language | Purpose |
| --- | --- | --- |
| [abundance-tree-cert](abundance-tree-cert/) | Go | Search bounded prime factorizations and certify divisor-sum exclusions. |
| [additive-order-cert](additive-order-cert/) | Go | Exact branch-and-bound enumerator and checker for finite additive orders on subsets (`weights`, `amp`, `binary`, `enum`, `md`, `pair-shift`, `cyclic`). |
| [alpha-dag](alpha-dag/) | Go | Check alpha equivalence, share identical subterms, and verify canonical constant/application DAGs. |
| [arith-witness](arith-witness/) | Go | Bounded exact integer witness and counterexample search with Lean 4 certificate output. |
| [bohr-layercake-cert](bohr-layercake-cert/) | Go | Exact certifier for explicit Brun–Titchmarsh / layer-cake divisor-sum bounds (`erdos:825` Lemma G'). |
| [catalog-export](catalog-export/) | Go (Python 3 with sqlite3 for DB input) | Read-only normalized JSONL declaration catalog exporter for `sublemma/lemmas/`, `sublemma/proofs/`, and `mathstore.db`. |
| [certkern](certkern/) | Go | Library for generating and replaying search certificates for monotone circuit lower bounds. |
| [chebyshev-theta-cert](chebyshev-theta-cert/) | Go | Certificate generator and standalone Lean 4 emitter for Chebyshev's first function inequality `θ(x) < x`. |
| [circuit-finder](circuit-finder/) | Rust | Index six- and seven-input monotone-circuit proofs and transport them by input permutation or Boolean duality. |
| [circuit-resynth](circuit-resynth/) | Go | Shrink existing fan-in-two Lean `Circuit` witnesses via convex-window SAT resynthesis and full truth-table replay. |
| [circuit-search](circuit-search/) | Go | Anytime bit-parallel CGP/SA + UCB1 + ODC Boolean circuit witness synthesizer for 6-input full and promise truth tables. |
| [circuit-synth](circuit-synth/) | Go | Bounded fan-in-two AND/OR/NOT circuit synthesis from truth tables via SAT CEGAR and graph edge-function constructions. |
| [consolidate-scan](consolidate-scan/) | Go | Rank cross-problem Lean helper matches from catalog-export JSONL and separate existing library matches. |
| [cube-packing-screen](cube-packing-screen/) | Go | Pair-hull packing certificate generator, verifier, positive-draw falsifier, and Lean 4 emitter for up to 6-bit subcube covers. |
| [cyclotomic-square-sweep](cyclotomic-square-sweep/) | Go | Exhaustive modular QR sieve and exact `math/big` square check for cyclotomic polynomials `Φ_d(x)`. |
| [disc-tree](disc-tree/) | Go | Persistent discrimination tree with branching rollback, unification candidates and standalone JSON replay. |
| [egraph-cert](egraph-cert/) | Go | Proof-producing congruence closure for ground equalities with JSON replay and bare-`Init` Lean 4 output. |
| [escalation-sched](escalation-sched/) | Go | Exact Weitzman inspection orders, Luby restart schedules, and policy expectations. |
| [evolve-cex](evolve-cex/) | Rust | Evolutionary/tabu counterexample synthesizer with minimal-witness shrinking and bare-`Init` Lean 4 `decide +kernel` proof emission. |
| [exact-algebra](exact-algebra/) | Go | Exact rational/integer determinant, rank/kernel witness, matrix identity, polynomial identity, and scalar comparison certifier with Mathlib Lean 4 emission. |
| [farkas-cert](farkas-cert/) | Go | Exact rational (`math/big.Rat`) verifier and standalone Lean 4 emitter for Farkas infeasibility and LP bounds (Mathlib), plus primal-dual optimality and integral dual witnesses with optional conic support reduction (bare Init). |
| [finite-enum](finite-enum/) | Go | Bounded exact finite-domain quantifier enumeration, witness/counterexample search, block-design incidence verification, and Lean 4 Core `decide +kernel` emission. |
| [flatness-cert](flatness-cert/) | Go | Verify integer infeasibility trees by unimodular slicing and Farkas certificates. |
| [fourier-cert](fourier-cert/) | Go | Exact cyclotomic (`Q[zeta_m]`) finite abelian group Fourier/Walsh-Hadamard Parseval, convolution, coset restriction, and `F_3^n` cap-set certifier with bare-`Init` Lean 4 emission. |
| [gf2-rabin-cert](gf2-rabin-cert/) | Go | Generate and verify Rabin irreducibility certificates for monic polynomials over GF(2) and optionally emit Lean 4 Core proofs. |
| [groebner-cert](groebner-cert/) | Go | Certify ideal membership, non-membership and Boolean SAT or UNSAT over exact fields and convert Gröbner bases with FGLM. |
| [interval-horner-cert](interval-horner-cert/) | Go | Exact dyadic interval and adaptive integer Horner branch-and-bound certifier with chunked bare-`Init` Lean 4 `decide +kernel` emission. |
| [ldlt-sos-cert](ldlt-sos-cert/) | Go | Exact rational quadratic and Schur split nonnegativity certifier with rational counterexamples and bare-`Init` Lean checks of weighted squares. |
| [lrat-pack](lrat-pack/) | Go | Convert a DIMACS formula and ASCII RUP-only LRAT proof into Lean checker declarations. |
| [mincut-gh-cert](mincut-gh-cert/) | Go | Verify exact rational flows, minimum cuts and terminal Gomory–Hu trees with bare-`Init` Lean proofs. |
| [ncsos-cert](ncsos-cert/) | Go | Exact rational noncommutative sum-of-squares (NC-SOS / NPA hierarchy) dual certifier with bare-`Init` Lean 4 emission. |
| [orbit-cert](orbit-cert/) | Go | Replay integer orbits and certify first hits, cycles, and modular sieve results. |
| [pell-cert](pell-cert/) | Go | Størmer–Lehmer gap-1 `S`-smooth pair completeness certifier via exact Pell fundamental units and bare-`Init` Lean 4 proof emission. |
| [physics-cert-pack](physics-cert-pack/) | Go | Deterministic packager for certified computational-physics evidence bundles (`run.py`, `claim.json`, `README.md`). |
| [pit-frag-cert](pit-frag-cert/) | Go | Check polynomial evaluations over extension fields and sparse rational hitting sets. |
| [premise-search](premise-search/) | Go | Deterministic zero-ML hybrid BM25 + Lean constant overlap premise and template retriever over `catalog-export` JSONL. |
| [presburger-cert](presburger-cert/) | Go | Solve integer linear conjunctions and verify Presburger models or refutation trees. |
| [prime-bound-cert](prime-bound-cert/) | Go | Verify primality certificates and prime bounds, select witnesses, and emit Lean proofs for supported modes. |
| [proof-bench](proof-bench/) | Go | Seal Lean benchmarks, check for training overlap, run portable inference, and score certified proofs per Wh. |
| [rect-cover-screen](rect-cover-screen/) | Go | Screen a finite Boolean matrix for an unrestricted monochrome rectangle cover against a target cap. |
| [rectangle-repair](rectangle-repair/) | Go | Find two-rectangle repairs for partial Boolean matrix covers or return a verifiable odd-cycle obstruction. |
| [repunit-pair-sieve](repunit-pair-sieve/) | Go | Deterministic sieve for ruling out simultaneous odd-prime repunit equalities `L_n(r) = p = L_m(s)`. |
| [res-dag-check](res-dag-check/) | Go | Ordinary-resolution proof DAG verifier and `PHP(4,3)` box-abstraction replay checker. |
| [residue-cert](residue-cert/) | Go | Offline modular covering-system, obstruction/search, power-lift, and multiplicative-order certifier with Mathlib Lean 4 emission. |
| [rup-hints](rup-hints/) | Go | Reconstruct and verify deterministic unit-propagation (RUP) hint indices and emit a Lean 4 replay certificate. |
| [semiring-cert](semiring-cert/) | Go | Normalize and verify sparse commutative semiring and Boolean ring traces, compare expressions and compute Boolean ANF. |
| [sos-cert](sos-cert/) | Go | Exact rational higher-degree real (`real_sos`) and symmetry-reduced Boolean (`boolean_sos`) sum-of-squares certifier over `Q[x_1,...,x_n]` with Mathlib Lean 4 emission. |
| [spoof-opn-check](spoof-opn-check/) | Go | Verify and search for spoof odd perfect factorizations using exact integer arithmetic. |
| [sturm-cert](sturm-cert/) | Go | Isolate distinct real roots and certify strict interval positivity using exact Sturm sequences. |
| [sublemma-t0](sublemma-t0/) | Go | Audit a statement, route deterministic tools and verify Lean proofs or counterexamples. |
| [tactic-mine](tactic-mine/) | Go and Lean | Extract and validate deduplicated Lean tactic transitions with an optional proof-bench contamination check. |
| [treecp-res-cert](treecp-res-cert/) | Go | Verify tree-like Cutting Planes refutations with exact floor division. |
| [unify-cert](unify-cert/) | Go | Solve first-order and Miller pattern equations and verify unification certificates. |
| [vsids-drat-cert](vsids-drat-cert/) | Go | Verify DRAT refutations and audit extension variables. |
| [witness-harvester](witness-harvester/) | Go | Search bounded arithmetic goals for Lean refutations and strengthen affine induction invariants. |

[The routing index](index.json) lists these tools in the same order. Update both
when adding a tool and run `go test ./internal/toolindex`. Invocation templates
use paths relative to `tools/`. Lean constants are search hints. Ranking excludes
libraries and utilities by default and never runs a template.

## Build and test

Run from `tools/`. The Go module requires Go 1.24 or newer and uses only
the standard library. The race detector needs cgo and a C compiler.

```sh
go build -o ../build/ ./abundance-tree-cert ./orbit-cert ./prime-bound-cert
go vet ./...
go test -race ./...
```

The Rust CLIs (`circuit-finder`, `evolve-cex`) require Rust 1.75 or newer and
Cargo (`circuit-finder` tests also use Git). Install rustfmt and Clippy for the
formatting and lint checks.

```sh
cd circuit-finder # or evolve-cex
cargo build --release --locked
cargo fmt --all -- --check
cargo clippy --all-targets -- -D warnings
cargo test --locked
```

## Lean checks

The Go tests check generated Lean Core certificates when Lean is available.
To require these checks with the [repository toolchain](../lean-toolchain),
run from `tools/` with elan installed. The explicit path keeps the same
toolchain when the tests run Lean in temporary directories.

```sh
SUBLEMMA_LEAN_BIN="$(elan which lean)" SUBLEMMA_REQUIRE_LEAN_CORE=1 go test -race ./...
```

Some generated proofs import Mathlib or definitions from a separate proof
project. Check those files in the corresponding Lean project. The Go and
Rust lexer tests share [syntax fixtures](testdata/leanlex-corpus/) that
include deliberately incomplete Lean text.
