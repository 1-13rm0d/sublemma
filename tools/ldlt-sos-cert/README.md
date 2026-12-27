# ldlt-sos-cert

Decide global nonnegativity over the reals with exact rational arithmetic.
From `tools/`, build the binary to preserve the three exit codes.

```sh
go build -o ../build/ldlt-sos-cert ./ldlt-sos-cert
echo '{"mode":"quadratic","dim":1,"q":[["2"]],"b":["-1"],"c":"1/2"}' |
  ../build/ldlt-sos-cert -spec - -emit "$PWD/Square.lean"
lean "$PWD/Square.lean"
```

Use `-spec path.json` for a file. Output defaults to JSON. Use `-format text`
for a summary. Exit 0 means certified. Exit 1 means refuted and includes
a reason, the rational `witness` in input coordinate order and the strictly
negative `witness_value`. Refutation skips emission. Exit 2 means an input,
I/O or emission error. The optional `-emit` destination must be new.

## Inputs

Supply one strict JSON object of at most 4 MiB. Use strings for rationals,
such as `"0"`, `"-5"` or `"3/7"` (maximum 256 characters, positive
denominator, no leading zeros). Dimensions, indices and exponents are
JSON integers. Duplicate keys, unknown fields and nulls are rejected.
Optional ASCII Lean names `namespace` and `theorem` default to
`Sublemma.Cert.LDLTSOS` and `certified_sos`.

* `quadratic` checks `zᵀQz + 2bᵀz + c`. Supply `dim` from 0 through 256
  and a symmetric square matrix `q` of that size. Optional `b` has
  length `dim` or is empty. Missing linear and constant terms are zero.
* `schur_split` checks `u(x[k]) + q(x)`. Supply `n` from 1 through 257,
  zero-based `k < n`, `u_coeffs` in ascending powers through degree 256,
  and up to 65,536 `q_terms`. Each term has a rational `coeff` and `n`
  nonnegative `exponents` of total degree at most two. Empty arrays
  represent zero. Repeated monomials add.

This split represents the square of `x[1] + x[0]/2`.

```json
{"mode":"schur_split","n":2,"k":0,"u_coeffs":["0","0","1/4"],
 "q_terms":[{"coeff":"1","exponents":[1,1]},{"coeff":"1","exponents":[0,2]}]}
```

## Verification boundary

Go reconstructs the pivoted LDLᵀ factors, checks both linear solves, and
completes the square. For a nonconstant residual it uses square-free
factorization and Sturm root counts to detect real roots of odd multiplicity.
It evaluates each counterexample against the original polynomial.

The standalone ASCII Lean file checks the integer-scaled matrix, positive
weights, shift equations and residual identity by kernel reduction. It also
checks the constant residual sign in quadratic mode and proves that the
weighted sum of squares is nonnegative for every integer vector. The
univariate sign decision in split mode remains in Go. The separate Mathlib
module `Sublemma.Algebra.QuadraticSOS` proves the real polynomial identities.
Emission limits the scale to 65,536 bits and applies a conservative 16 MiB
size budget. Large instances can require substantial arithmetic and Lean
kernel resources.

Run `SUBLEMMA_REQUIRE_LEAN_CORE=1 go test ./ldlt-sos-cert` from `tools/`
with `SUBLEMMA_LEAN_BIN` pointing to the pinned Lean executable to check
the generated files and tamper controls.
