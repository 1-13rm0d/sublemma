# `evolve-cex`

Compiled zero-dependency Rust evolutionary / tabu counterexample synthesizer with incremental conflict updates, optional minimal-witness shrinking, and standalone bare `Init` Lean 4.36.0 `decide +kernel` proof emission.

## Supported Objectives

1. **`cap-set` ($\mathbb{F}_3^d$ 3-AP-free cap sets):** Searches for a size-$k$ subset of $\mathbb{F}_3^d$ containing no collinear triple $x + y + z \equiv 0 \pmod 3$, using $O(1)$ swap-delta evaluation via incrementally maintained line-degree counts `line_deg[u]`. Optional `-shrink` checks and records maximality in $\mathbb{F}_3^d$.
2. **`ramsey` ($(s, t)$-Ramsey 2-colorings on $n$ vertices):** Searches for a symmetric 2-coloring of $K_n$ (`n <= 64`, `u64` adjacency bitmasks) with no monochromatic red $K_s$ and no monochromatic blue $K_t$, using conflict-focused incremental clique-count updates on single edge flips. Optional `-shrink` greedily flips red edges to blue while preserving validity until the graph is red-edge minimal (every remaining red edge is blocked by a blue $K_t$).
3. **`sidon` (Sidon / $B_2$ sets in $\{0, \dots, N-1\}$):** Searches for a size-$k$ subset whose pairwise sums $a + b$ ($a \le b$) are all distinct, using incrementally maintained sum-collision counts `sum_count[s]`. Optional `-shrink` checks and records maximality in $\{0, \dots, N-1\}$.

## Build & Test (Zero External Dependencies)

```bash
cargo fmt --manifest-path tools/evolve-cex/Cargo.toml --all -- --check
cargo clippy --manifest-path tools/evolve-cex/Cargo.toml --all-targets -- -D warnings
cargo test --manifest-path tools/evolve-cex/Cargo.toml --locked --offline
cargo build --release --manifest-path tools/evolve-cex/Cargo.toml --locked --offline
```

## CLI Usage

```bash
# 1. Search for a 20-point cap in F_3^4 and emit JSON + Lean 4.36.0 proof
./tools/evolve-cex/target/release/evolve-cex search \
  -mode cap-set -dim 4 -target 20 -seed 42 -max-steps 500000 -shrink \
  -out cap4_20.json -emit-lean cap4_20.lean

# 2. Search for a 24-vertex (4, 5)-Ramsey witness (sharp: R(4, 5) = 25)
./tools/evolve-cex/target/release/evolve-cex search \
  -mode ramsey -n 24 -s 4 -t 5 -seed 42 -max-steps 500000 -shrink \
  -out ramsey24.json -emit-lean ramsey24.lean

# 3. Search for a 12-element Sidon (B_2) set in {0, ..., 99}
./tools/evolve-cex/target/release/evolve-cex search \
  -mode sidon -universe 100 -target 12 -seed 42 -max-steps 500000 -shrink \
  -out sidon100_12.json -emit-lean sidon100_12.lean

# 4. Independently verify any JSON witness (exit 0 = valid, 1 = invalid, 2 = usage/parse error)
./tools/evolve-cex/target/release/evolve-cex verify ramsey24.json

# 5. Re-verify and emit standalone Lean 4.36.0 proof from a JSON witness
./tools/evolve-cex/target/release/evolve-cex emit-lean -witness ramsey24.json -out ramsey24.lean
```

## Benchmarks (`--release`, `-seed 42 -max-steps 500000 -shrink`)

Measured locally on Ubuntu 24.04 (`rustc 1.100.0`, release build):

| Benchmark | Parameters | Seed | Steps (Restarts) | Search Time | Witness JSON | Lean Proof | Peak RSS |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `cap-set` ($\mathbb{F}_3^4$) | `-dim 4 -target 20` | `42` | `5` (`0`) | `0.16 ms` | `300 B` | `2,234 B` | `9.5 MB` |
| `ramsey` ($R(4,5)-1$) | `-n 24 -s 4 -t 5` | `42` | `24,976` (`20`) | `398.22 ms` | `461 B` | `3,095 B` | `9.6 MB` |
| `sidon` ($B_2$) | `-universe 100 -target 12` | `42` | `2,616` (`5`) | `7.85 ms` | `276 B` | `2,212 B` | `9.6 MB` |

## Lean 4.36.0 Trust Boundary

- Emitted `.lean` files are **pure ASCII**, **bare `Init`-only** (zero `import` statements), and prove `EvolveCex.<theorem> : Internal.checkAll = true := by decide +kernel`.
- Strictly forbids `native_decide`, `#eval`, `sorry`, `admit`, `axiom`, `partial def`, `WellFounded.fix`, and `set_option`. All recursive helpers use strictly structural recursion on a single `Nat` or `List` argument, and data lists are chunked to `<= 16` elements inside `namespace EvolveCex.Internal`.
- `emit-lean` is fail-closed: it independently re-verifies the witness and statically lints the emitted Lean source before writing output.
- Bridging `Internal.checkAll = true` to Mathlib definitions of cap sets, Ramsey numbers, or Sidon sets is an explicit external mathematical trust boundary.
