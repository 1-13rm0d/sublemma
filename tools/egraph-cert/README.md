# egraph-cert

Prove ground equalities from equations over constants and a binary application
operation, optionally with commutative and associative-commutative (AC)
operators. Encode a curried term `f a b` as `App(App(f,a),b)`. Supply each
ground rewrite instance as an assumption. The solver performs no matching or
quantifier instantiation.

## Example

Save this as `problem.json` to prove `f a = f b` from `a = b`.

```json
{
  "nodes": [{"const":"a"}, {"const":"b"}, {"const":"f"}, {"app":[2,0]}, {"app":[2,1]}],
  "assumptions": [[0,1]],
  "goal": [3,4]
}
```

Run from `tools/`. The default input is stdin (`-spec -`). Each command
writes its result to stdout and exits nonzero on failure, including a goal
outside the closure.

```sh
go run ./egraph-cert -mode solve -spec problem.json > proof.json
go run ./egraph-cert -mode verify -spec proof.json
go run ./egraph-cert -mode solve -emit-lean -spec problem.json > Ground.lean
lean Ground.lean
```

Verification returns `{"status":"verified"}` for the statement embedded in the
certificate. Compare its nodes, assumptions and goal with the intended problem
before relying on it. The standalone theorem quantifies over an arbitrary
carrier, operation and one value per constant (named by node index). Local
let bindings share applications. No user string becomes Lean source.

## Certificate contract

All indices start at zero. Constant names must be nonempty and unique. Each
application references two strictly earlier nodes. Assumptions and the goal
are ordered pairs of node indices. Use an empty array for no assumptions.
Inputs are strict JSON up to 16 MiB with exact, case-sensitive fields.

Legacy inputs omit both operator counts. Extended inputs require both
`comm_ops` and `ac_ops`, nonnegative integers preserved in the certificate
even when zero. Each count defines a separate namespace starting at zero.
Each node has exactly one constructor. In addition to `const` and `app`,
extended inputs support the following constructors.

- `{"comm":[op,x,y]}` applies a commutative binary operator with
  `0 <= op < comm_ops`. Swapping children is allowed. Regrouping is not.
- `{"ac":[op,[x0,x1,...]]}` applies an operator with `0 <= op < ac_ops`
  to at least two children. Flatten each same-operator expression before
  encoding it. A direct AC child with the same operator is invalid.
  Different operators may nest. Every child must be a strictly earlier
  node for both constructors.

For example, the following goal permutes three slots while preserving
both copies of `a`.

```json
{
  "comm_ops": 0, "ac_ops": 1,
  "nodes": [{"const":"a"}, {"const":"b"}, {"ac":[0,[0,0,1]]}, {"ac":[0,[1,0,0]]}],
  "assumptions": [], "goal": [2,3]
}
```

The solver compares flat multisets of equal arity. It does not expand
children through equations or generate new groupings. Use Go verification
for extended certificates. `-emit-lean` rejects every extended input,
including two zero counts. Lean emission and reflection cover legacy inputs only.

Solve adds `proof_steps` and a step index `root` to the input. Each step is
a single-key object. The verifier computes both endpoints of every step,
including unused ones, and requires the root pair to equal the ordered goal.

| Step | Conclusion or requirement |
| --- | --- |
| `{"Refl":[t]}` | Node `t` equals itself. |
| `{"Assump":[i]}` | Assumption `i`. |
| `{"Symm":[p]}` | Reverse step `p`. |
| `{"Trans":[p,q]}` | Compose steps with matching middle endpoints. |
| `{"Cong":[u,v,pf,px]}` | Given `pf : f = g` and `px : x = y`, require nodes `u = App(f,x)` and `v = App(g,y)`. |
| `{"Comm":[u,v,i0,i1,p0,p1]}` | Same commutative operator, with two matched slots. |
| `{"ACPerm":[u,v,i0,...,iK,p0,...,pK]}` | Same AC operator and equal arity k, with K = k − 1. |

Both permutation rules require exactly 2 + 2k arguments. The k indices
must use each slot of `v` exactly once. Proof `p_h` must establish the
ordered pair from child h of `u` to child i_h of `v`.

All proof dependencies must precede the step. Replay takes linear time in
the certificate size. The bare-Init [reflection module](../../lemmas/Sublemma/Logic/CongruenceCert.lean)
uses the legacy constructor arguments. Its `checkCert_sound` proves that
acceptance implies the goal under any interpretation satisfying the assumptions.

## Construction

The signature table keys on the constructor, operator and child representatives.
Applications preserve order. Commutative and AC nodes sort by representative,
breaking ties by original slot for deterministic matching. Only representatives
enter the child tuple. Merging by combined class and use-list size doubles the weight
behind each moved entry. With expected constant-time table operations,
legacy closure costs O(m + N log N) for m assumptions and N nodes.
Variable-arity nodes also incur sorting costs whenever reindexed.

A separate uncompressed forest records successful merges. Class lengths
select the smaller proof tree in constant time. Reversing its attachment
path costs at most N floor(log₂ N) edge reversals across all merges.
Explanation follows the unique path through the lowest common ancestor.
Congruence premises use strictly older edges, even for cyclic equations.
The extractor memoizes ordered queries and emits dependencies first.
Extraction cost depends on the paths visited and proof size.

## Search for a countermodel

Run `egraph-cert -mode refute -spec FILE` or use `-spec -` for stdin.
Use the same strict solve input above with `nodes`, `assumptions` and
`goal`, optionally including both `comm_ops` and `ac_ops`. Encode unary
calls by application and longer calls by currying or flat AC nodes.

```json
{"nodes":[{"const":"a"},{"app":[0,0]}],"assumptions":[],"goal":[0,1]}
```

For example, modular addition separates this goal.

```json
{"status":"REFUTED","domain_size":2,"constants":{"a":1},"tables":{"app":[0,1,1,0]},"lhs_value":1,"rhs_value":0}
```

For domain size k (2 or 3), constants map names to integers in 0 through
k−1. Each used operation has a row-major integer array of length k²
indexed by k·left + right. Keys are `app`, `comm:i` and `ac:i` for
zero-based operator indices i. Unused operations denote minimum. The
`tables` field is omitted when no operation occurs. The tool checks symmetry
for commutative and AC tables and associativity for AC tables over the
whole domain, then replays all equations and both distinct goal values.

The search tries at most 8,192 models per domain, with a budget of 200,000
combined node, child and assumption visits per domain. A result of
`{"status":"NO_WITNESS"}` leaves the equality undecided.

## Minimum-cost acyclic extraction

From `tools/`, run the following commands with an e-graph and a supplied
nice tree decomposition of its incidence graph. Both modes accept stdin
with `-spec -`. Only `solve` supports `-emit-lean`.

```sh
go run ./egraph-cert -mode extract -spec graph.json > extraction.json
go run ./egraph-cert -mode verify-extract -spec extraction.json
```

A complete `graph.json` for one leaf node is shown below.

```json
{
  "classes": ["R"],
  "nodes": [{"id":"n","class":"R","children":[],"cost":"3/2"}],
  "root": "R",
  "td": {
    "root": "b2",
    "bags": [
      {"id":"b0","kind":"leaf","bag":[],"children":[]},
      {"id":"b1","kind":"intro","bag":["R"],"children":["b0"],"vertex":"R"},
      {"id":"b2","kind":"intro","bag":["R","n"],"children":["b1"],"vertex":"n"}
    ]
  }
}
```

Class and node IDs are unique nonempty strings in a shared namespace.
Each node names its owning class and zero or more child classes. Costs are
unsigned decimal digits or two such strings separated by `/` with a positive
denominator. Arrays are required even when empty. Unknown fields and nulls
are rejected.

Bag IDs form a separate namespace. Bag children point down the rooted tree.
Reading upward, a leaf is empty, an intro adds one vertex to its single
child's bag, a forget removes one, and a join has two children with the
same bag as the parent. Only intro and forget require `vertex`. The top bag
contains the root class. Every node must co-occur with each incident class
in some bag, and each vertex's occurrences must be connected.

Extraction minimizes the exact sum over distinct selected nodes, charging
shared nodes once. Bag-local reachability excludes cycles. The self-checked
output embeds the problem and adds sorted `"selected_nodes":["n"]` and
reduced `"total_cost":"3/2"` for this example. Verification checks the
embedded problem, root and child coverage, global acyclicity by topological
sort, and the exact sum. It prints `{"status":"verified"}` on success.
Verification establishes feasibility and cost only. Compare the embedded
problem with the intended input and rerun extraction to check optimality.

Limits are 256 classes, 256 nodes, 4096 bags, eight vertices per bag,
4096 bytes across node cost strings and 8208 bytes for a claimed total.
Extraction allows 100,000 cumulative table entries and 2,000,000 join
pairs. Invalid inputs, exceeded limits and infeasible extraction requests
exit nonzero.
