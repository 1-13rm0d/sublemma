# flatness-cert

Run `go run ./flatness-cert -spec proof.json` from `tools/`. Omit
`-spec` or use `-spec -` for stdin. Use `-h` for help. Success writes
a JSON summary with `"status":"verified"`. Errors go to stderr with
nonzero exit. Input is one strict JSON object (1 MiB, depth 48).
Field names are case sensitive. Nulls and duplicate keys are invalid.

Supply `A` (matrix), `b` (one entry per row) and `root` to prove
that no integer vector satisfies A x ≤ b. Write all numbers except
row indices as canonical strings, e.g. `"0"`, `"-2"` or `"3/4"`.
Fractions must be reduced with positive denominator. Each numerator
and denominator is limited to 128 bits.

* A leaf has `kind:"farkas"` and `y`, one nonnegative multiplier per
  row. The weighted coefficients must vanish and the weighted RHS
  must be negative. In dimension zero, a zero-based numeric `row`
  with negative RHS may replace `y`.
* A positive-dimensional `kind:"branch"` has primitive integer vector
  `c`, square unimodular integer matrix `U` with cᵀU = (1,0,…),
  integer `lo`, `hi`, and multiplier vectors `low_y`, `high_y`.
  Their final entries multiply the appended inequalities cᵀx ≤ lo−1
  and −cᵀx ≤ −hi−1 respectively.
* Its required `slices` array contains exactly one `{"k":"…","child":…}`
  per integer from lo through hi, in any order (empty if lo > hi).
  Each child checks x = U(k,z) in one fewer dimension.

Limits are 1–64 rows, 0–8 dimensions, 128 slices per branch and 256
nodes. Output includes `dimension` and the count of Farkas `leaves`.
