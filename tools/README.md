# Deterministic certificate tools

| Tool | Purpose |
| --- | --- |
| [certkern](certkern/) | Go library for generating and replaying search certificates for monotone circuit lower bounds. |
| [abundance-tree-cert](abundance-tree-cert/) | Search bounded prime factorizations and certify divisor-sum exclusions. |
| [orbit-cert](orbit-cert/) | Replay integer orbits and certify first hits, cycles and modular sieve results. |
| [prime-bound-cert](prime-bound-cert/) | Verify primality certificates and prime bounds, select witnesses and emit Lean proofs for supported modes. |
| [circuit-finder](circuit-finder/) | Index local circuit proofs and transport them by input permutation or Boolean duality. |

## Build and test

Run from `tools/`. The Go module requires Go 1.24 or newer and uses only
the standard library. The race detector needs cgo and a C compiler.

```sh
go build -o ../build/ ./abundance-tree-cert ./orbit-cert ./prime-bound-cert
go vet ./...
go test -race ./...
```

The Rust CLI requires Rust 1.75 or newer and Cargo. Its tests use Git.
Install rustfmt and Clippy for the formatting and lint checks.

```sh
cd circuit-finder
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
