# circuit-search

Zero-dependency Go anytime Boolean circuit witness synthesizer for 6-input full truth tables and promise tables (`#533`, `#504`).

Uses 64-bit bit-parallel Cartesian Genetic Programming + Simulated Annealing (`CGP/SA`), a 5-arm UCB1 move-operator bandit, backward bit-parallel Observability Don't-Care (ODC) sensitivity guidance, dead-gate pruning, and independent whole-table verification. Outputs Lean `Circuit` literals (`⟨[...], out⟩`) directly compatible with `tools/pnp-emit witness`.

## Usage

From the `toolset` repository root:

```sh
go build -trimpath -o /tmp/circuit-search ./tools/circuit-search

# Synthesize an exact <= 8-gate circuit for 3-input parity (x0 ^ x1 ^ x2)
/tmp/circuit-search -truth-hex 0x9696969696969696 -max-gates 8 -timeout 5s

# Synthesize a monotone (0-NOT) circuit on a promise table with '-' don't-cares
/tmp/circuit-search -truth-bin '0---1---1---1---------------------------------------------------' \
  -max-gates 4 -max-not 0 -format json

# Pipe directly into tools/pnp-emit witness
CIRC=$(/tmp/circuit-search -truth-hex 0x6666666666666666 -max-gates 4 -timeout 2s)
/tmp/pnp-emit witness -unit L-meta-131500 -table 0x6666666666666666 -k 4 -circuit "$CIRC" -o target.lean
```

## Flags

- `-truth-hex HEX`: 64-bit hex truth table (`bit r = f(r)` for `r ∈ [0, 63]`). Mutually exclusive with `-truth-bin`.
- `-care-hex HEX`: 64-bit hex care mask (`1` = care, `0` = don't-care; default `0xffffffffffffffff`). Cannot be combined with `-truth-bin`.
- `-truth-bin STR`: 64-character string of `0`, `1`, `-` (index `r` = row `r`; `-` = don't-care).
- `-max-gates K`: maximum gate budget (`0..64`, default `12`).
- `-max-not N`: maximum `.not` gates (`-1` = unlimited, `0` = monotone; default `-1`).
- `-workers J`: parallel restart workers (`1..64`, default `min(NumCPU, 4)`).
- `-timeout DUR`: wall-clock budget (default `5s`; `0` requires `-max-steps > 0`).
- `-max-steps N`: optional per-worker step cap (`0` = unlimited until `-timeout`; combine with `-timeout 0 -seed S -workers J` for deterministic multi-worker runs).
- `-seed S`: base PRNG seed (default `1`).
- `-format lean|json`: output format (default `lean`).
- `-shrink`: prune unreachable dead gates before emitting (default `true`).

## Exit codes

| Exit | Meaning |
| --- | --- |
| `0` | Exact verified circuit witness found. |
| `1` | No witness found within gate/NOT/time/step budget. |
| `2` | Invalid flags, malformed truth table/mask, or internal error. |
