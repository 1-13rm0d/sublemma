# rup-hints

Reconstruct deterministic unit-propagation (RUP) hint indices from an explicitly ordered original clause database and a chronological list of learned clauses, independently re-verify every step, and emit a Lean 4 replay certificate proving the exact learned-clause trace length (`#496`).

## Usage

From the `toolset` repository root:

```sh
go build -trimpath -o /tmp/rup-hints ./tools/rup-hints

# Reconstruct hints from DIMACS CNF + chronological learned clauses
/tmp/rup-hints -cnf base.cnf -learned learned.drup \
  -lean-out replay.lean -status-json status.json -namespace RUPReplay

# Or from a combined JSON trace {base: [[...]], learned: [[...]]}
/tmp/rup-hints -spec trace.json -lean-out replay.lean -status-json status.json
```

## Conventions & Guarantees

- **Clause indexing:** 0-based (`0..len(base)-1` for ordered original clauses, `len(base)..len(base)+i-1` for prior learned clauses).
- **Exact trace length:** `learned_length` proves `learnedSteps.length = N` counting learned clauses including the terminal empty clause `[]`, while keeping `baseClauses` outside that count.
- **Fail-closed validation:** deleted or corrupted dependencies and empty clauses before a unit conflict fail with exit `1` and emit **zero** Lean bytes (no `-lean-out` file written, nothing on `stdout`).
- **Evidence separation:** `-status-json` reports `native_verified` separately from `kernel_checked` (`false` until Lean independently checks the emitted file).

## Exit codes

| Exit | Meaning |
| --- | --- |
| `0` | All learned clauses natively RUP-verified ending in `[]` and Lean certificate emitted. |
| `1` | Validation failure (missing/corrupted dependency, empty clause before conflict: zero Lean bytes emitted) or I/O error (stages output files before commit and removes `-lean-out` if `-status-json` commit fails). |
| `2` | Invalid flags, invalid `-namespace`, or colliding `-lean-out`/`-status-json` paths. |
