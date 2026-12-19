# Unrestricted rectangle-cover pre-lease screen (`rect-cover-screen`)

Screens a finite Boolean matrix for an unrestricted monochrome rectangle cover against a target cap under explicit time and enumeration budgets before claiming a lease.

```sh
go run ./tools/rect-cover-screen -spec problem.json -timeout 30s
```

## Input (`-spec FILE|-`)

```json
{
  "matrix": ["011", "101", "110"],
  "target": 0,
  "cap": 2,
  "orbit_restriction": "unrestricted"
}
```

- `matrix`: non-empty list of equal-length `'0'`/`'1'` strings.
- `target`: required `0` or `1` (the color to cover).
- `cap`: required target rectangle budget (`>= 0`).
- `orbit_restriction`: optional, defaults to `"unrestricted"`; any other non-empty value is rejected fail-closed because this screen solves unrestricted covers.

## Flags

- `-spec FILE|-`: JSON specification file (`-` reads stdin).
- `-timeout`: total search budget (default `30s`).
- `-max-rects`: optional cap on enumerated maximal rectangles (`0` = unlimited within `-timeout`).
- `-max-clique-nodes`: optional cap on branch-and-bound nodes in the fooling-set maximum-clique search (`0` = unlimited within `-timeout`).
- `-skip-maximal-enum`: skip maximal rectangle enumeration (still computes fooling-set bound and checked greedy upper witness).

## Output and semantics

Stdout emits a JSON `ScreenResult` with:
- `triage_evidence_only: true` and `kernel_checked: false` (native triage evidence; verify witnesses independently in Lean).
- `maximal_rect_count` and `max_rect_area`, paired with `maximal_rect_count_exact` and `max_rect_area_exact` distinguishing exhaustive enumeration from budgeted/timed-out runs.
- `area_lower_bound` (populated only when `area_lower_bound_exact: true`, i.e., exhaustive enumeration proved `max_rect_area`).
- `fooling_lower_bound`, `fooling_bound_exact`, and `fooling_witness` (independently checked pairwise incompatible target cells; even when `fooling_bound_exact` is `false`, any verified fooling witness is a valid lower bound).
- `upper_witness`, `upper_witness_size`, and `upper_witness_verified` (independently verified against the full matrix: every target cell covered and every non-target cell avoided), with portable 0-based `rows`/`cols` arrays and hex `row_mask`/`col_mask` bitmasks for downstream Lean checking.
- `verdict`: `"EXCEEDED_CAP"` when `best_exact_lower_bound > cap`, `"WITHIN_CAP"` when `upper_witness_size <= cap`, and `"UNDECIDED"` otherwise.

## Exit codes

- `0`: screen completed and JSON emitted.
- `2`: invalid flags, unreadable/malformed spec, or output I/O error.
