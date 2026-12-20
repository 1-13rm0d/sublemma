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

1. **Exact degree-9 `atanh` + per-block tangent upper bound on `Real.log` (`logTanNat`):**
   - For small primes `≤ floor(sqrt(hi))`, Phase 1 leading blocks with `lo < 4 * blockW`
     (including block 0), and partial tails, sets `u = (m - 2^e)/(m + 2^e)` with
     `2^e ≤ m < 2^(e+1)` and certifies `scale * log m ≤ c` via exact arbitrary-precision
     integer arithmetic paired with Mathlib's `Real.log_two_lt_d9`.
   - For all remaining blocks (default tangent mode), checks one `(e0, c0)` at each block
     start `lo0` and bounds every sub-block via `logTanNat lo0 m scale c0 = c0 + ceil(scale * (m - lo0) / lo0)`
     using `log(m / lo0) ≤ (m - lo0) / lo0`.
   - If tangent slack causes a tight interval to miss the strict bound, `Generate`
     automatically falls back to exact per-sub-block `atanh` bounds (`checkSubSums` /
     `checkSubBounds`) so previously certifiable ranges remain supported.
2. **Chunked shared-base geometric-series sieve (`geomBase`, `sieveBadWithBases`):**
   - Groups up to `16` blocks per `decide +kernel` chunk, precomputing
     `geomBase p W = ((1 <<< (q * p)) - 1) / ((1 <<< p) - 1)` once per chunk and
     restricting to the prime prefix `smallPrimes.take nP` covering primes `≤ floor(sqrt(chunk_hi))`.
   - Proves small-prime completeness in `500`-wide `smallPrimes_complete_chunk` theorems
     instead of a single large `decide +kernel` call.
   - Isolates all helper definitions and lemmas inside a nested `Internal` namespace so
     caller-chosen theorem names (other than `Internal`) cannot collide with internal declarations.
3. **Masked branchless SWAR 64-bit popcount (`pop64`, symbolic `subK`):**
   - Proves `pop64` equal to exact bit count without `bv_decide`.
   - Masks each sub-block window (`m &&& maskSub`) before calling `popNat` and keeps
     `subK` symbolic inside recursive checkers to avoid eager kernel unfolding during induction.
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
| `-subs-per-block` | `128` | Sub-blocks per kernel block (`<= 1024`). |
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
go vet ./chebyshev-theta-cert/...
go test -race -count=1 -v ./chebyshev-theta-cert/...
```
