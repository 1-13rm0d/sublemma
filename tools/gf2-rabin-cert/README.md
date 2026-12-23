# gf2-rabin-cert

Generate and verify compact Rabin irreducibility certificates for monic
polynomials over GF(2), and optionally emit a self-contained Lean 4 Core
certificate.

The tool computes missing witnesses, checks supplied witnesses, and reports
the result for the entire input batch. Lean output is published only after
all polynomials have passed.

## Quick start

Run these commands from the repository root.

```sh
go build -o gf2-rabin-cert ./gf2-rabin-cert
```

Create `spec.json`:

```json
{
  "polys": [
    {"exponents": [2, 1, 0]},
    {"exponents": [6, 1, 0]},
    {"exponents": [8, 4, 3, 1, 0]}
  ]
}
```

Generate a report without writing Lean source:

```sh
./gf2-rabin-cert -spec spec.json
```

Emit a standalone Lean certificate:

```sh
./gf2-rabin-cert -spec spec.json -emit Certificate.lean
```

Read from stdin and emit a standalone certificate:

```sh
./gf2-rabin-cert -spec - -wrapper standalone -emit Certificate.lean \
  -format markdown -force < spec.json
```

`-force` permits replacement of an existing output file. Without it,
publication fails rather than overwriting the file.

## Certificate design

A polynomial is represented by its nonzero exponents. For example,
`[8, 4, 3, 1, 0]` represents the AES polynomial
`X^8 + X^4 + X^3 + X + 1`.

Let `f` have degree `d`, and let `q` range over the distinct prime factors
of `d`. Rabin's criterion requires:

1. `X^(2^d) = X (mod f)`.
2. For every such `q`, `gcd(f, X^(2^(d/q)) + X) = 1`.

Addition and subtraction coincide in characteristic two.

### Recomputed checkpoints

Starting with `y_0 = X`, the checker recomputes the Frobenius sequence

```text
y_(i+1) = y_i^2 (mod f).
```

The relevant checkpoints are `y_(d/q)` and the final residue `y_d`.
Intermediate residues are not supplied as trusted certificate data.
Recomputation keeps the witness compact and ties each checkpoint to the
input polynomial.

### One inverse per distinct prime factor

For each distinct prime factor `q`, the witness supplies a single
polynomial `v_q` satisfying

```text
v_q * (y_(d/q) + X) = 1 (mod f).
```

This modular inverse establishes the required coprimality without storing
a second Bezout coefficient or an extended-Euclidean trace. Repeated
prime factors require no additional inverses: degree 8 needs one inverse,
degree 12 needs two, and degrees 30 and 60 need three.

### Stride-15 Kronecker spread-form folding

Binary polynomials use an integer bit encoding: bit `i` is the coefficient
of `X^i`.

For multiplication, the Kronecker representation spreads coefficients
into integer lanes spaced 15 bits apart. Integer multiplication computes
the coefficient convolution in these lanes. The supported degree bounds
keep the convolution coefficients from overflowing their lanes.

Taking coefficient parity recovers GF(2) arithmetic. Spread-form folding
uses the modulus relation

```text
X^d = sum X^e, for the lower nonzero exponents e of f.
```

High-degree terms are folded back into the residue range. This avoids
materializing a large certificate of intermediate polynomial products.
The Go tests compare this operation against independent carryless
multiplication followed by polynomial remainder.

## Lean theorem scope

The emitted source targets **Lean 4 (pinned `v4.35.0-rc2`), Bare Init**. It checks the
complete concrete GF(2)[X] Rabin-criterion obligations:

- The indicated factors are prime and form the complete set of distinct
  prime divisors of the degree.
- The Frobenius checkpoints are recomputed from the original polynomial.
- The final Frobenius residue satisfies `X^(2^d) = X (mod f)`.
- Every required checkpoint satisfies the single-inverse identity
  `v * (y + X) = 1 (mod f)`.

The certificate establishes these computational obligations in Lean Core.
It does not import Mathlib or claim a Mathlib theorem of the form
`Irreducible (f : Polynomial (ZMod 2))`. Lifting the checked representation
and Rabin criterion to that abstract polynomial theorem is outside the
Bare Init scope.

Emitted standalone certificates use compact witness obligations. Emitted
source is ASCII, contains no double quotes, and does not rely on `sorry`,
`axiom`, `native_decide`, or `Elab.async`.

## JSON input

The top-level object contains a nonempty `polys` array.

| Field | Type | Required | Meaning |
| --- | --- | --- | --- |
| `polys` | array | yes | Polynomial specifications |
| `polys[].label` | string | no | Optional ASCII identifier (`[A-Za-z0-9_]+`); defaults to `poly_<index>` |
| `polys[].exponents` | integer array | yes | Strictly descending nonzero-term exponents, ending in `0` |
| `polys[].witness` | object | no | Existing witness to verify instead of building one |
| `witness.degree` | integer | yes | Degree of the polynomial |
| `witness.inverses` | array | yes | One inverse per distinct prime factor, in increasing factor order |
| `inverses[].prime_factor` | integer | yes | Prime divisor of the degree |
| `inverses[].inverse_hex` | string | yes | Hexadecimal encoding of the inverse polynomial |

The first exponent is the degree and must be at least 2. All listed
coefficients are implicitly 1. Exponents must not repeat, and the
constant coefficient must be present.

An inverse encodes a polynomial as a bitset, using the same coefficient
ordering as the arithmetic implementation. It is not an ordinary integer
inverse modulo the integer encoding of `f`.

For example, the polynomial `X^2 + X + 1` has degree 2 and a single prime
factor, 2. Its checkpoint is `X^2 = X + 1 (mod f)`, so the checkpoint
plus `X` is 1 and its inverse is 1.

Omit `witness` to request construction. A supplied witness is checked,
not silently repaired or replaced. Construction and verification can be
mixed in the same batch.

The parser rejects malformed input, duplicate and unknown fields,
invalid polynomial shapes, and inputs exceeding the configured resource
limits. Degree, term count, polynomial count, and input byte limits are
enforced by the implementation. Input reads are bounded before JSON
parsing.

## CLI flags

| Flag | Default | Description |
| --- | --- | --- |
| `-spec` | required | JSON input file, or `-` for stdin |
| `-format` | `json` | Report format: `json` or `markdown` |
| `-emit` | unset | Optional Lean destination path |
| `-wrapper` | `standalone` | Lean wrapper: `standalone` |
| `-force` | `false` | Allow atomic replacement of an existing output |
| `-timing` | `false` | Print elapsed time to stderr |

Positional arguments are not accepted. The report goes to stdout;
diagnostics and optional timing go to stderr.

## Report

JSON reports contain the following fields:

| Field | Meaning |
| --- | --- |
| `ok` | Whether the entire operation succeeded |
| `status` | `certified`, `verified`, `reducible`, `rejected`, or `error` |
| `poly_count` | Number of input polynomials |
| `total_inverses` | Number of inverses in successfully processed witnesses |
| `estimated_lean_bytes` | Estimated source size, or actual source byte count when emitted |
| `emitted_path` | Successfully published Lean path, omitted otherwise |
| `spec_sha256` | SHA-256 of the original input bytes, including whitespace |
| `error` | Failure description, omitted on success |

`certified` means at least one witness was constructed and all
polynomials passed. `verified` means every witness was supplied and
accepted. `reducible` identifies a failed irreducibility check during
construction. `rejected` identifies an invalid supplied witness.
`error` covers other operational failures, including publication errors.

Markdown reports display the same information with sanitized and escaped
fields.

## Exit codes

| Code | Meaning |
| --- | --- |
| `0` | Successful certification or verification |
| `1` | Reducible polynomial, rejected witness, or operational failure |
| `2` | Invalid CLI usage, unreadable input, or invalid specification |

Failed batches do not publish partial Lean certificates.

## Tests

From the repository root:

```sh
go test ./gf2-rabin-cert
```

For verbose, uncached execution:

```sh
go test -count=1 -v ./gf2-rabin-cert
```

The suite covers known irreducible and reducible polynomials, composite
degrees with multiple distinct prime factors, witness mutation, JSON
validation, spread-form arithmetic, CLI reports, and atomic publication.

Lean integration tests exercise the standalone wrapper and
verify the generated source using
the repository's Lean 4 (pinned `v4.35.0-rc2`) Core harness, and check that changing an
inverse hex literal causes kernel rejection. The Lean integration tests
require the repository's Lean toolchain and harness prerequisites.
