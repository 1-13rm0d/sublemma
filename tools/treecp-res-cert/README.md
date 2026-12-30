# treecp-res-cert

Run `go run ./treecp-res-cert -spec proof.json` from `tools/`. Omit
`-spec` or use `-spec -` for stdin. Use `-h` for help. Success writes
a JSON summary with `"status":"verified"`. Errors go to stderr with
nonzero exit. Input is one strict JSON object (1 MiB, depth 48).
Field names are case sensitive. Nulls and duplicate keys are invalid.

Supply arrays `axioms` and `nodes`. A line such as
`{"a":{"1":"2"},"b":"-3"}` means 2x₁ ≤ −3. Keys are decimal variable
IDs 1–128. Coefficients, RHSs, multipliers and divisors are canonical
decimal integer strings (256 bits). Premise indices are zero-based JSON
integers strictly earlier than the current node.

* `kind:"ax"` takes `ax`, a line matching an axiom after dropping zeros.
* `kind:"comb"` takes `j1`, `j2` and nonnegative weights `m1`, `m2`
  for the weighted sum of the two lines.
* `kind:"div"` takes `j` and positive `div`. All coefficients must divide
  exactly by the divisor. The RHS rounds down, including for negative values.

Each derived line may be referenced at most once, even within a single
combination. Axiom leaves may repeat. The last line must have zero
coefficients and negative RHS. Limits are 4096 axioms, 1–4096 nodes,
4096 bits per derived value and 65536 stored entries including RHSs.
Output reports `lines`, `internal_nodes` and `max_width` (nonzero variables).
