# unify-cert

Solve simultaneous first-order and Miller pattern equations. Verify a
certificate by replaying its derivation and checking the resulting
substitution or failure witness.

## Example

Save this as `problem.json`. The occurrences of `F` and `G` see the same
two binders in opposite orders. The most general solution introduces a
shared fresh metavariable and swaps the arguments in one binding.

```json
{
  "context_depth": 2,
  "equations": [
    {"lhs":{"meta":"F","spine":[1,0]}, "rhs":{"meta":"G","spine":[0,1]}}
  ]
}
```

Run from `tools/`. Both commands default to stdin (`-spec -`).

```sh
go run ./unify-cert -spec problem.json > certificate.json
go run ./unify-cert -mode verify -spec certificate.json
```

Verification prints `{"status":"verified"}`. Invalid input, exhausted
limits and rejected certificates cause a nonzero exit. Either solver
status is a successful computation.

## Input

Supply a nonempty `equations` array of `lhs` and `rhs` pairs. The shared
`context_depth` defaults to zero. Each term has exactly one of these forms.

| Term | Example |
| --- | --- |
| Lambda | `{"body":{"bvar":0,"args":[]}}` |
| Constant application | `{"const":"f","args":[{"meta":"X","spine":[]}]}` |
| Bound head | `{"bvar":1,"args":[]}` |
| Metavariable | `{"meta":"F","spine":[1,0]}` |

Index zero denotes the nearest binder. A spine lists distinct in-scope
indices in application order. Each metavariable has one arity throughout.
First-order problems use constants and empty-spine metavariables.
Supply well-typed β-normal η-long terms. The checker has no signature
for inferring types or validating η-expansion.

An optional top-level `telescopes` object maps metavariables to parameter
lists in spine order and target dependencies. For example, add
`"telescopes":{"F":{"params":[{"name":"n","deps":[]},{"name":"v","deps":["n"]}],"target_deps":["n"]}}`.
Parameter names are unique within a telescope and exclude `target`.
Dependencies name earlier parameters, or any parameter for the target.
Every projection must retain dependencies of retained parameters and the
target. Fresh heads inherit these checks through subsequent projections.

## Certificates and limits

The embedded `spec` defines the problem being verified. Compare it with
the intended input when accepting an external certificate. The ordered
`trace` records binder removal, decomposition, identities, projections
and inversions. Each binding stores an `arity` and a `body` under that
many implicit lambdas. Formal position p has index arity − 1 − p.
`UNIFIABLE` includes the normalized, idempotent `substitution`. Replay
requires the deterministic rule order and fresh names, including for
equivalent solutions with renamed free metavariables.

`NON_UNIFIABLE` includes a `refutation` with zero-based equation index.
Paths start at the equation pair (empty string), descend through
`/body` and `/args/i`, and select `/lhs` or `/rhs` for inversion.
These refer to the replayed terms. Duplicate-spine paths start on an
original input side. `NON_PATTERN` reports an unsupported input that may
have unifiers. `DEP_PRUNE_BLOCKED` reports failure of the supplied
dependency check. Neither proves unrestricted unsatisfiability.

JSON is strict, including exact field spelling, required arrays and no
nulls or duplicate keys. Limits include 16 MiB per document, 1,024
equations, context depth 4,096, 128-byte names, term depth 128, 20,000
nodes per input or normalized substitution, spine length 64, 30,000
steps and 256 substitution hops. A separate work budget bounds expansion
and dependency checks.
