# vsids-drat-cert

Run `go run ./vsids-drat-cert -spec proof.json` from `tools/`. Omit
`-spec` or use `-spec -` for stdin. Use `-h` for help. Success writes
a JSON summary with `"status":"verified"`. Errors go to stderr with
nonzero exit. Input is one strict JSON object (1 MiB, depth 48).
Field names are case sensitive. Nulls and duplicate keys are invalid.

Supply `clauses` (array of literal arrays), `steps` and boolean
`allow_extensions`. Each step has `kind` and `clause`.

* `rup` requires a propagation conflict under the negated literals.
  At least one step must derive the empty clause this way.
* `rat` additionally requires a signed `pivot` in the clause. Every
  non-tautological resolvent with an active opposite-pivot partner
  must pass RUP. Input and step clauses containing both signs of a
  variable are rejected, including a partner D containing both −pivot
  and pivot. Only resolvents may be tautological.
* `del` removes one active copy, ignoring literal order.

Variables absent from the initial CNF require extension permission.
Optional `extension_vars` lists distinct positive IDs and must match
the discovered set exactly when nonempty. Output includes sorted
`extension_vars_used`, `rup_steps`, `rat_steps`, `del_steps` and
`rat_extension_steps` (RAT additions mentioning any extension).
The `proof_class` is `pure_rup` or `rat_no_extensions` according to
step labels. Any extension use takes precedence as `rat_with_extensions`,
including use in a RUP addition.

Limits are 4096 initial clauses, 4096 steps, 128 distinct nonzero
literals per clause with magnitude ≤ 4096 and a scan budget of 20
million units (one plus clause length per visited database clause).
