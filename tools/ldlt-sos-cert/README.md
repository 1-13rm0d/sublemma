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

## Repair a numerical Gram matrix

Use `ldlt-sos-cert repair -spec FILE|-` with optional `-format json|text`.
For example, this repairs a Gram matrix for `2x⁴ + (13/4)x²y² + 4y⁴`.

```sh
../build/ldlt-sos-cert repair -spec - <<'JSON'
{"monomials":[[2,0],[1,1],[0,2]],
 "poly":[{"exp":[4,0],"coeff":"2"},{"exp":[2,2],"coeff":"13/4"},{"exp":[0,4],"coeff":"4"}],
 "approx_gram":[["2.0","0","0"],["0","3","0"],["0","0","4"]],
 "margin_delta":"1/2"}
JSON
```

The same strict 4 MiB JSON limit applies. Keys are case-sensitive.
Repair also accepts finite decimal strings such as `"-1.25"` and `"0.005"`
within the 256-character rational limit. Both sides of the decimal point
need digits. Exponent notation and whitespace are invalid.

* `monomials` lists the basis z in matrix order. Supply 1–256 distinct
  exponent vectors of equal length (1–256), with entries from 0 through 256.
* `poly` contains one or more terms with unique `exp` vectors and string
  `coeff` values. Each vector must sum two basis vectors, possibly equal.
  Omitted coefficients are zero.
* `approx_gram` is a symmetric square matrix of strings, one row per basis
  element. All arithmetic uses exact integers and rationals.
* Optional `precision_bits` is an integer from 0 through 256. Positive B
  rounds entries to multiples of 2⁻ᴮ, with ties toward positive infinity.
  Zero or omission skips rounding unless a margin is supplied.
* Optional `margin_delta` is a positive string giving a proposed lower
  eigenvalue bound δ₀. The initial coefficient residual norm ρ must be
  strictly below δ₀. Automatic rounding chooses the smallest B ≥ 0 with
  2m·2⁻ᴮ ≤ δ₀ − ρ for basis size m, including integer rounding at B = 0.
  The example gives ρ = 1/4 and B = 5.

The repair distributes each coefficient discrepancy equally across all
ordered pairs producing that exponent. JSON reports the resulting matrix
`repaired_gram`, resolved `precision_bits` and squared Frobenius norm
`residual_frob_sq` of this correction alone. Go checks the polynomial
identity and correction norm. After rounding it checks each denominator
against m·Dₚ·2ᴮ, where Dₚ is the LCM of the polynomial denominators.
With a margin, the correction norm must be at most δ₀ − m·2⁻⁽ᴮ⁺¹⁾,
which must be positive.

Exit 0 (`PSD_CERTIFIED`) requires exact diagonal-pivoted LDLᵀ verification
of the repaired matrix and expansion of the weighted squares back to the
input polynomial. The zero-based `perm` orders both matrix axes for
`l_matrix * diag(diag) * transpose(l_matrix)`. Each `sos_terms` entry
gives a positive `weight` multiplying the square of its sparse `terms`.
Text output summarizes the result. Repair checks the final PSD property
directly in Go. It neither verifies the proposed initial eigenvalue bound
nor emits Lean code.

Exit 1 reports `MARGIN_VIOLATION` (including automatic precision above
256), `NEGATIVE_DIAGONAL_PIVOT` or `NONZERO_OFFDIAG_WITH_ZERO_DIAG`.
Failure leaves polynomial nonnegativity undecided. Exit 2 reports invalid
input, I/O errors or failed internal identity checks on stderr.

## Refute a Gram matrix

Run `ldlt-sos-cert refute -spec FILE [-format json|text]` with a regular
file or `-` for stdin. The sole field is `gram`, a symmetric square array
of 1–256 rows of exact integer or fraction strings (positive denominators,
up to 256 characters per entry). The 4 MiB input limit applies.

```json
{"gram":[["1","2"],["2","1"]]}
```

The default JSON output for this example is
`{"ok":true,"status":"REFUTED","witness":["1","-2"],"quad_form":"-3"}`.
The witness gives rational coordinates in input order. The tool recomputes
the strictly negative quadratic form on the input matrix. A successful
factorization gives `{"ok":true,"status":"PSD_CERTIFIED"}`, including
singular PSD matrices. Text prints the same status and, when present, the
vector and value. Both outcomes exit 0. Errors exit 2.
