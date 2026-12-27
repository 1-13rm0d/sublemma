# mincut-gh-cert

Check a supplied undirected flow and cut or a terminal Gomory–Hu cut tree.
The checker uses exact rational arithmetic and does not solve for missing flows.

From `tools/`, run `go run ./mincut-gh-cert -spec - -emit Cut.lean` with this input.

```json
{
  "mode": "mincut",
  "num_vertices": 3,
  "edges": [{"u": 1, "v": 0, "cap": "3/2"}, {"u": 1, "v": 2, "cap": "2"}],
  "s": 0, "t": 2, "flow": ["-3/2", "3/2"], "cut": [0]
}
```

The value is `3/2`. The negative entry sends flow from 0 to 1. Each edge has
one signed flow in input order. Parallel edges have separate entries. Loops
must respect capacity and contribute zero to balance and cut capacity.
The cut contains the source and excludes the sink. The checker requires
conservation elsewhere and equality of source outflow and crossing capacity.

The following tree certifies three terminal pairs with two witnesses.

```json
{
  "mode": "gomory-hu",
  "num_vertices": 3,
  "edges": [{"u": 1, "v": 0, "cap": "3/2"}, {"u": 1, "v": 2, "cap": "2"}],
  "terminals": [0, 1, 2],
  "tree_edges": [
    {"u": 0, "v": 1, "label": "3/2", "flow": ["-3/2", "0"], "cut": [0]},
    {"u": 1, "v": 2, "label": "2", "flow": ["0", "2"], "cut": [0, 1]}
  ]
}
```

For k distinct terminals, supply k − 1 tree edges. A singleton uses an empty
array. Each witness is oriented from u to v and its label must equal the
certified value. Connectivity and the edge count give a tree. Each cut must
cross exactly its own tree edge, so the terminals on its source side form
the entire u-component after deletion. Nonterminal vertices can occur on
either side. After reading the input, Go uses O(k |E| + k²) arithmetic and
tree checks plus linear work in the supplied cut lists.

## Input and output

- Vertex indices are integers from 0 through `num_vertices - 1`. Cuts and
  terminal lists contain distinct indices. The terminal limit is 65,535.
- Capacities, flows and labels are strings of at most 256 characters matching
  `^-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?$`. Capacities are nonnegative.
- All illustrated fields are required for their respective mode. Only
  `namespace` (default `Sublemma.Cert.MinCut`) and `theorem` (default
  `certified_cut`) are optional. Use ASCII Lean identifiers, dotted only
  for namespaces. Duplicate keys, unknown keys, nulls and inputs over
  4 MiB are rejected.
- `-spec` accepts a path or `-` for stdin. The default `-format json`
  reports the mode, terminal and certified pair counts, and the value for
  a single cut. Use `-format text` for a single line. Errors exit with code 2.
- Optional `-emit` atomically publishes a new file without overwriting.
  Run `lean -DwarningAsError=true Cut.lean` to check it. The CLI screens
  source lexically. Kernel checking is a separate step.

## Proof boundary

Go multiplies capacities, flows and labels by their common denominator
LCM `M` (at most 65,536 bits, with a conservative size estimate and 16 MiB
source limit). Lean checks positivity of `M` and the scaled integer data
using `decide +kernel`. Divide values by `M` to recover original units.
The JSON translation and scaling are outside the Lean proof.

`mincut_sound` proves optimality against every Boolean cut by summing vertex
balances, then identifies the optimum with a finite search value without
evaluating that search. `gomory_hu_sound` gives an attaining edge for every
distinct terminal pair. Its fundamental cut is complemented when necessary.
The checker verifies routes for all ordered pairs. Every competing cut
crosses some route edge, so weak duality bounds its capacity below by the
least path label. Kernel replay can cost substantially more than Go checking,
and large instances may exceed Lean resource limits.
