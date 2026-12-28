# egraph-cert

Prove ground equalities from equations over constants and a binary application
operation. Encode a curried term `f a b` as `App(App(f,a),b)`. Supply each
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

All proof dependencies must precede the step. Replay takes linear time in
nodes, assumptions and steps. The bare-Init [reflection module](../../lemmas/Sublemma/Logic/CongruenceCert.lean)
uses the same constructor arguments. Its `checkCert_sound` proves that
acceptance implies the goal under any interpretation satisfying the assumptions.

## Construction

The signature table indexes applications by the representatives of both
children. Merging by combined class and use-list size doubles the weight
behind each moved entry. With expected constant-time table operations,
closure costs O(m + N log N) for m assumptions and N nodes.

A separate uncompressed forest records successful merges. Class lengths
select the smaller proof tree in constant time. Reversing its attachment
path costs at most N floor(log₂ N) edge reversals across all merges.
Explanation follows the unique path through the lowest common ancestor.
Congruence premises use strictly older edges, even for cyclic equations.
The extractor memoizes ordered queries and emits dependencies first.
Extraction cost depends on the paths visited and proof size.
