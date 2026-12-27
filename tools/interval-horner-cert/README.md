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
