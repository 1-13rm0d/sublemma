# chebyshev-theta-cert

Zero-dependency Go certificate generator and standalone Lean 4 emitter for
Chebyshev's first function inequality:

```lean
theorem <theorem> (x : ℝ) (hx : (<lo> : ℝ) < x)
    (hx' : x ≤ <hi>) : Chebyshev.theta x < x
```

The emitted proof uses pure `import Mathlib`, zero `sorry`, zero `native_decide`,
zero `maxHeartbeats` overrides, and depends only on standard axioms
(`[propext, Classical.choice, Quot.sound]`).

## Method

1. **Exact degree-9 `atanh` upper bound on `Real.log`:** For every integer `m`
   with `2^e ≤ m < 2^(e+1)`, sets `u = (m - 2^e)/(m + 2^e)` and certifies
   `scale * log m ≤ c` via exact arbitrary-precision integer arithmetic paired
   with Mathlib's `Real.log_two_lt_d9`.
2. **Geometric-series bitmask sieve (`geomMask`):** Proves every prime `p ∈ [lo, lo+W)`
   survives the bitmask `(((1 <<< (q * p)) - 1) / ((1 <<< p) - 1)) <<< r` for all
   primes `≤ floor(sqrt(hi))`.
3. **Branchless SWAR 64-bit popcount (`pop64`):** Proved equal to exact bit count
   without `bv_decide`.
4. **Two-phase `decide +kernel` verification:**
   - Phase 1 certifies `scale * Chebyshev.theta lo ≤ acc_lo` from `[1, lo]`.
   - Phase 2 checks `acc' < a * scale` at every sub-block `[a, a + sub_w)` in
     `(lo, hi]` using monotonicity of `Chebyshev.theta`.

## Usage

Run from `tools/`:

```sh
go run ./chebyshev-theta-cert -lo 10000000 -hi 20000000 -format json -emit Theta20M.lean
go run ./chebyshev-theta-cert -spec spec.json -format markdown -emit Proof.lean
```

### Flags

| Flag | Default | Description |
| --- | --- | --- |
| `-spec` | *(optional)* | Path to strict JSON spec file, or `-` for stdin. |
| `-lo` | *(required without `-spec`)* | Exclusive lower endpoint (`> floor(sqrt(hi))`). |
| `-hi` | *(required without `-spec`)* | Inclusive upper endpoint (`> lo`, `<= 10^9`). |
| `-subw` | `512` | Sub-block width (multiple of `64`, `<= 65536`). |
| `-subs-per-block` | `128` | Sub-blocks per `decide +kernel` block (`<= 1024`). |
| `-scale` | `1000000` | Integer scaling factor (`<= 10^9`). |
| `-namespace` | `ChebyshevThetaCert` | Lean 4 namespace. |
| `-theorem` | `theta_lt_on_<lo>_<hi>` | Top-level theorem name inside namespace. |
| `-format` | `json` | Output format: `json` or `markdown`. |
| `-emit` | `""` | Optional no-clobber path for the standalone Lean 4 proof. |

### Exit Codes

- `0`: Certificate verified (and Lean 4 file emitted if `-emit` was set).
- `1`: Bound failed on at least one sub-block or endpoint.
- `2`: Usage, I/O, or strict schema validation error.

## Tests

```sh
go test -race -count=1 -v ./chebyshev-theta-cert/...
```
