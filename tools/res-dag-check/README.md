# res-dag-check

Deterministic zero-LLM ordinary-resolution proof DAG verifier and `PHP(4,3)` `Abstract12` box-abstraction replay checker (`#432` / `#598`).

## Usage

```sh
# Replay and verify the built-in PHP(4,3) Abstract12 box-abstraction lift
go run ./tools/res-dag-check -php43 -format json

# Negative control: cap 55 exits 1 (exceeds cap)
go run ./tools/res-dag-check -php43 -max-lines 55

# Verify an arbitrary ordinary-resolution DAG JSON spec against line/inference caps
go run ./tools/res-dag-check -file proof-dag.json -max-lines 58 -max-inferences 36
```

## Exit codes

| Exit | Meaning |
| --- | --- |
| `0` | Valid ordinary-resolution refutation within all configured caps. |
| `1` | Verification failure (invalid parent/pivot/resolvent/non-empty final clause) or valid refutation exceeding `-max-lines` / `-max-inferences`. |
| `2` | Invalid or conflicting flags, malformed/oversized input (`> 16 MiB`), symlink/non-regular file refusal, or I/O error. |

## Verified `PHP(4,3)` Bounded DAG Search Benchmarks (`#432` / `#598`)

Measured on `open-goat/pequalnp-proofs` (`27536ee38e3b79bbfe5f21ad6e5d39826728cfbd`, `L_pcx_150.lean`) with CaDiCaL 2.1.3, `lrat-trim --forward`, and pinned Lean `v4.36.0` (standard axioms, `0 s` build-slot wait):

### 169-clause width-4 candidate library (exact minimum = 58 lines inside this library)

| Encoding / step | Inference cap (total lines) | Verdict | Wall time | Peak RSS | Independent check |
| --- | --- | --- | ---: | ---: | --- |
| **Unary rank** | 33 (55) | UNSAT | **0.62 s** | 13,716 KiB | `lrat-trim --forward`: **0.05 s** / 5,260 KiB (`s VERIFIED`) |
| **Binary rank** | 33 (55) | UNSAT | 2.52 s | 18,808 KiB | — |
| **Clause-frontier (2 variants)** | 33 (55) | Timeout | >95 s | 26,136–59,036 KiB | — |
| **Unary rank** | 35 (57) | UNSAT | **1.06 s** | 14,964 KiB | `lrat-trim --forward`: **0.06 s** / 5,384 KiB (`s VERIFIED`) |
| **Unary rank** | 36 (58) | **SAT (58-line witness)** | **1.06 s** | 15,364 KiB | Lean `v4.36.0` replay: **4.360 s** / 2,893,136 KiB |

### 1,490-clause expanded width-4 library (56,630 candidate rules, 170 s budget)

| Encoding | Cap 33 peak RSS | Cap 35 peak RSS | Verdict |
| --- | ---: | ---: | --- |
| **Unary rank** | 546,564 KiB | 574,972 KiB | Timeout (170 s) |
| **Lazy dependency-cycle cuts** | **246,908 KiB** | **251,468 KiB** | Timeout (170 s) |

**Takeaway:** Prefer **unary rank** for small/medium candidate clause libraries (~4× faster and lower RSS than binary rank, vs. timeouts for clause-frontier), and **lazy dependency-cycle cuts** when memory dominates on expanded libraries (~2.2× lower RSS). Always verify `s VERIFIED` in `lrat-trim` output (exit `0` alone does not guarantee completeness). Results above are scoped to their stated candidate clause libraries; the unrestricted 52–58 interval for `PHP(4,3)` remains open.
