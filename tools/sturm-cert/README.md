# sturm-cert

Decide strict positivity on a closed rational interval, isolate distinct real
roots, or verify a positivity certificate. All arithmetic uses Go's standard
library arbitrary-precision integers and rationals.

## Usage

Run from `tools/`. The first example checks that `(x² − 1)² + 1/1000` is
positive throughout `[-2, 2]`, then verifies the certificate.

```sh
go run ./sturm-cert --out positive.json <<'JSON'
{"mode":"positivity","poly":["1001/1000","0","-2","0","1"],"interval":["-2","2"]}
JSON
go run ./sturm-cert --mode verify --spec positive.json

go run ./sturm-cert <<'JSON'
{"mode":"isolate","poly":["0","-1","0","1"]}
JSON
```

Input defaults to stdin (`--spec -`). Use a regular file without symlinks
for `--spec PATH`. The input limit is 16 MiB. Output defaults to stdout.
`--out PATH` atomically creates a new file using the repository's safefile
backend. Existing destinations and input aliases are rejected.

The mode can be supplied in the request or via `--mode`. Generation requests
accept optional `"schema_version":1`. Write coefficients in ascending power
order as decimal integer strings or fractions with positive denominators.
Omit leading zeros, spaces, plus signs, decimal points and exponents.
Trailing zero coefficients are trimmed. The polynomial must be nonzero.
Unknown or duplicate keys, nulls, invalid UTF-8 and trailing data fail.

## Results

- **positivity** requires `interval: [a,b]` with rational strings and `a < b`.
  Schema version 1 returns `poly`, `interval`, the square-free part `p_sf`,
  `scaled_sturm_seq`, `scales`, and `sign_counts` containing `v_a`, `v_b`,
  `p_a_sign` and `p_b_sign`. Check `certified` even on exit 0. A false result
  includes a `witness` with either a nonpositive endpoint `x` or an open
  `interval` isolating a root.
- **isolate** returns `roots` in increasing order. Each open `interval` has
  nonroot endpoints with opposite square-free signs and a variation drop of
  one. An `exact` field records a root encountered at a midpoint. Bisection
  starts at the symmetric Cauchy bound for the square-free part.
- **verify** reads the complete positivity result with `--mode verify`, or
  accepts a JSON object with `"mode":"verify"` and the result under
  `certificate`. Success returns `"verified":true`. Verification recomputes
  the monic gcd reduction and primitive chain in O(d²) rational operations
  without isolation. It compares all fields including canonical rational
  strings and primitive scales. Object key order is irrelevant. The caller
  should match the certified polynomial and interval to the intended claim.

Invalid requests, failed verification and I/O errors exit nonzero.
Arithmetic cost depends on coefficient bit lengths and isolation depth.

The [Lean module](../../lemmas/Sublemma/Algebra/SturmSign.lean) proves the
root and sign results separately. Its chain condition uses the positive
scaling identity at divisor zeros and a nonvanishing tail. The Go verifier
checks the full primitive sequence. It does not invoke Lean.

## Search for a negative value

Use `sturm-cert -mode refute -spec FILE` or `-spec -` for stdin.
Supply exactly version 1 and a nonempty array of rational strings in
**ascending power order** (constant first). The zero polynomial is allowed.
The optional two-string `interval` is closed, with lo ≤ hi. Omit it to
search the real line.

```json
{"version":1,"poly":["0","-1","1"],"interval":["0","1"]}
```

This returns `{"status":"REFUTED","witness":"1/2","value":"-1/4"}`.
Both numbers are reduced rational strings. The tool checks the point
against the interval and evaluates the original coefficients by Horner's rule.
It samples endpoints, a midpoint and integers, using a Cauchy bound for
unbounded searches. Sturm root counts guide up to 256 bisections.

Search uses at most 257 trimmed coefficients. For n trimmed coefficients,
n times the total numerator and denominator bit lengths (including interval
bounds) must be at most 65,536 for sampling and 8,192 for Sturm subdivision,
which also requires degree ≤ 24. Exhaustion or no negative sample yields
`{"status":"NO_WITNESS"}`. This gives no positivity guarantee.
