# SAT window resynthesis (`circuit-resynth`)

Improves an existing fan-in-two Lean `Circuit` witness by selecting convex windows in random topological orders, asking CaDiCaL for a smaller replacement sub-circuit (using plain window equivalence or observability don't-cares via `-odc`), splicing the replacement in, and replaying every row of the truth table or `-examples` promise file before accepting any change.

```sh
go build -trimpath -o /tmp/circuit-resynth ./tools/circuit-resynth
/tmp/circuit-resynth -circuit witness.lean -odc -plateau -max-win 7 -j 2 -timeout 3m -solver "$(dirname "$(elan which lean)")/cadical" truth.table
```

## Key flags

- `-circuit FILE|-`: initial Lean `Circuit` literal (`⟨[⟨.and, [0, 1]⟩, ...], out⟩`); `-` reads stdin (mutually exclusive with `TABLE_FILE = -`).
- `-examples`: read sparse promise rows (`<bits> <0|1>`, wire zero first) instead of a complete `2^n` truth table.
- `-odc`: encode downstream gates to the final output inside the SAT query with CEGAR row sampling so observability don't-cares are exploited.
- `-plateau`: accept same-size window rewrites to escape local minima.
- `-allow-not`: permit `NOT` gates inside replacement windows (default is monotone `AND`/`OR`).
- `-force-in W,...`: comma-separated primary-input wire indices (`0 .. N-1`) offered as inputs to every window (required when introducing an extra `¬x` primary-input column in an `-examples` promise file so monotone windows can reference it).
- `-max-win N`, `-max-inputs N`, `-max-windows N`: bound window size, input fan-in, and total windows attempted.
- `-seed N`, `-timeout D`, `-j W`, `-stop-file PATH`: deterministic seeding, total time budget, parallel workers, and `STOP`-file abort (canceling in-flight SAT solves, matching `solver-budget`).

## Exit codes

- `0`: verified circuit emitted on stdout (Lean `Circuit` literal) and summary metrics on stderr.
- `2`: invalid flags/inputs, out-of-range `-force-in`, initial circuit fails verification against the specification, fatal SAT solver error (e.g., missing solver binary or malformed solver output), or I/O error.
