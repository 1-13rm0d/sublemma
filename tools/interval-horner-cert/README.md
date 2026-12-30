# `interval-horner-cert`

Zero-dependency Go CLI for exact dyadic interval and adaptive integer Horner
branch-and-bound certification, emitting standalone bare-`Init` Lean 4
`decide +kernel` certificates (with automatic 2-level hierarchical band
stitching when the per-chunk `BoxTree` leaf cap of `<= 130` is exceeded).

Graduates the QMC757 FastCert v6 architecture alongside
`lemmas/Sublemma/Data/IntervalBoxSplit.lean`,
`lemmas/Sublemma/Analysis/IntegerHorner.lean`, and
`templates/hierarchical-chunked-certificate.md`.

## CLI Usage

Run from `tools/` with Go 1.24+:

```sh
# Certify from a JSON spec file and emit an atomic bare-Init Lean 4 certificate
go run ./interval-horner-cert -spec spec.json -emit proof.lean -format json

# Read strict JSON spec from stdin and print human-readable text summary
go run ./interval-horner-cert -spec - -format text < spec.json
```

Flags:
- `-spec <file|->` (required): strict JSON spec path (bounded regular file, no symlinks) or `-` for stdin.
- `-emit <file>` (optional): atomic no-clobber destination (via `tools/internal/safefile`) for the standalone bare-`Init` Lean 4 proof.
- `-format json|text` (default `json`): output summary format.

Exit codes: `0` certified, `1` certificate/bound rejected, `2` CLI/JSON/I/O error.

## JSON Spec

```json
{
  "id": "horner-demo",
  "scale": "1000",
  "domain": { "q": ["0", "1000"] },
  "horner_coeffs": ["1000", "-500", "250"],
  "seed": "0",
  "sense": "ge",
  "strict": false,
  "target": "700",
  "min_k_deg": 1,
  "k_deg": 3,
  "max_depth": 16,
  "max_leaves": 10000,
  "max_leaves_per_chunk": 130,
  "max_chunks_per_band": 80,
  "namespace": "IntervalHornerCert",
  "theorem": "certified_bound"
}
```

- Provide either `horner_coeffs` (univariate scaled integer Horner with adaptive degree escalation from `min_k_deg` to `k_deg`), `terms` (multivariate `[{coeff, eq, er, eh}]` over a 1D/2D/3D `(q, r, h)` box), or `mode: "bernstein_positivity"` (exact-rational `*big.Rat` Bernstein-basis positivity over contiguous rational subintervals with `O(d^2)` Horner cross-checking and a `500,000` combined workload cap `len(subintervals)*(degree+1)^2`; `-emit` is not supported in `bernstein_positivity` mode).
- `max_leaves_per_chunk` is hard-capped at `130` `BoxTree` leaves per chunk; when `total_leaves > max_leaves_per_chunk`, the emitter automatically splits the certified `BoxTree` into `<= max_leaves_per_chunk` chunks grouped into Level-1 sub-band namespaces (`Band_0`, `Band_1`, ...) and stitches them at Level 2 with `exists_splitQ` / `exists_splitR` / `exists_splitH`.

## Trust Boundary & Verification

- Emitted `.lean` files are **pure ASCII**, **bare `Init`-only** (zero `import` statements), use strictly structural recursion, and are statically linted before publication to reject `sorry`, `admit`, `native_decide`, `axiom`, `partial`, `unsafe`, `set_option`, and `#` commands.
- Every certificate is independently replayed in exact `math/big` arithmetic (`VerifyTree`) prior to emission; mutated bounds, tightened targets, or tampered Horner coefficients fail closed.

## Exact positivity certificates

From `tools/`, run either example below with
`go run ./interval-horner-cert -spec example.json -format json`.
Use `-spec -` for stdin or `-format text` for a verdict only. The binary exits
0 on certification, 1 on rejection or inconclusive search, and 2 on CLI,
JSON or I/O errors. All three rational modes reject `-emit` with exit 2.

For the two modes below, `id` is optional and `relation` defaults to `">`.
Use `">="` to allow zero. Rational values are strings containing decimal
integers or fractions with positive integer denominators, such as `"-3/7"`.
Numerators and denominators are limited to 4096 bits, including intermediate
results. JSON is limited to 8 MiB and depth 32. Unknown fields, nulls,
duplicate keys and fields from other modes are rejected.

### Taylor positivity (Frontier #13)

```json
{
  "mode": "taylor_positivity",
  "taylor_domain": {"x": ["-1", "1"]},
  "taylor_order": 8,
  "taylor_dag": [
    {"op":"var","name":"x"},
    {"op":"exp","args":[0]},
    {"op":"const","value":"1"},
    {"op":"sub","args":[1,2]},
    {"op":"sub","args":[3,0]},
    {"op":"const","value":"1/100"},
    {"op":"add","args":[4,5]}
  ]
}
```

The last node is the expression. Each argument is a zero-based index of a
strictly earlier node. Use `name` for a domain variable and `value` for a
constant. Unary operations are `neg`, `exp`, `sin`, `log` and `pow` (also
requires integer `exp` from 0 through 64). Binary operations are `add`,
`sub`, `mul` and `div`. Each domain entry is a closed ordered pair. There
must be 1–16 variables and 1–256 nodes. A divisor containing zero gives
`DIV_CONTAINS_ZERO`. Log requires a strictly positive lower endpoint.
Dependency can widen enclosures even for repeated references to one node.

`taylor_order` defaults to 8. It sets the exponential degree, sine index
(degree twice the index plus one), and local log degree. The exponential
uses monotonic endpoint bounds with a Lagrange derivative bound of 1
for nonpositive inputs and 3 raised to the endpoint ceiling otherwise
(ceiling at most 64). Sine uses a symmetric remainder and clips to
[-1,1]. Log uses the midpoint artanh series and a local log series with
geometric tail bounds. `taylor_center_order` sets the last artanh index
and defaults to `taylor_order`. Both orders range from 0 through 32.

Alternatively, supply one variable and `taylor_poly_coeffs` in ascending
power order in place of the DAG, e.g. `["109/900","-2/3","1"]` on
`{"x":["0","1"]}`. Degree is limited to 64. Each box uses normalized
derivatives at its midpoint and, if truncated, an interval evaluation
of the next normalized derivative times the corresponding displacement
power. At full degree the remainder vanishes.

Search bisects the widest axis (lexicographic tie break). It stops on
a certified leaf, a proven violation on the box or its midpoint
(`NONPOSITIVE_BOX`), or an exhausted budget. `max_depth` defaults to 24
(range 0–24, root depth 0) and `max_boxes` to 4096 (range 1–4096,
including internal nodes). `taylor_ops` and `taylor_comparisons` count
scalar endpoint arithmetic and comparisons per rational DAG evaluation,
each at most eight times the node count. Each endpoint power counts once.
The counters exclude series, polynomial and tree work. Zero counts may be omitted.

Copy the result's `taylor_certificate` into the original spec to skip
search. A split contains exactly `axis`, `mid`, `left` and `right`.
A leaf contains `box` in domain format and `enclosure` as an endpoint
pair. Use canonical reduced rational strings as emitted. Replay starts at
the original domain, reconstructs both children at each exact midpoint,
checks every leaf box and recomputes its enclosure and relation. Generated
trees undergo the same replay before success.

### Pólya and Bernstein elevation (Frontier #67)

```json
{
  "mode": "polya_bernstein",
  "polya_num_vars": 2,
  "polya_degree": 2,
  "polya_terms": [
    {"exps":[2,0],"coeff":"6/5"},
    {"exps":[1,1],"coeff":"-8/5"},
    {"exps":[0,2],"coeff":"6/5"}
  ],
  "polya_lambda": "1/5",
  "polya_elevation_n": 5
}
```

Specify 1–6 variables and homogeneous degree d from 0 through 16.
Exponent vectors must be distinct, nonnegative and sum to d. Omitted
input terms are zero. For two variables, replace `polya_terms` with
`coeffs` of length d+1 in ascending power order to homogenize
each term as c_i x^i (x+y)^(d-i). The example corresponds to
`"coeffs":["6/5","-4","4"]`.

Set `polya_elevation_n` for one N or omit it for automatic search up to
`polya_max_elevation` (default 64). Both range from 0 through 64 and are
mutually exclusive. Every complete homogeneous basis must fit 4096 terms.
The result reports `l` = max |c_alpha| alpha!/d!. An optional positive
`polya_lambda` gives `threshold` = d(d-1)L/(2 lambda) - d and
`recommended_n` = max(0, floor(threshold)+1). Lambda is a search hint.
The checker does not certify that it is a lower bound. Search starts
at the recommendation if supplied and within the cap, otherwise at 0,
and returns the first successful N in that range.

`elevation_n`, `elevated_terms` and `min_elevated_coeff` describe
(sum x_i)^N f on the standard simplex. Replay recomputes the entire
coefficient table and checks the requested sign, including implicit zeros.
For two variables and k=d+N, `bernstein_coeffs` are ordered by increasing
x exponent j and equal C_(j,k-j)/binom(k,j). The checker evaluates every
grid error |b_j - f(j/k,1-j/k)| and reports `max_bernstein_grid_error`.
It verifies that this maximum is bounded by `bernstein_err_exact` =
2L (k^d - k falling d)/k^d, itself bounded by `bernstein_err_simple` =
d(d-1)L/k. For k=0 the constant has zero error and both bounds are zero.
A failed sign check can still report these diagnostics with `ok:false`.

To verify a saved result, set `polya_elevation_n` to its `elevation_n`,
remove any search cap and copy `elevated_terms` to `polya_elevated_terms`
and/or `bernstein_coeffs` to `polya_bernstein_coeffs`. Claims must match
exactly, including every zero coefficient. Term order is immaterial.
