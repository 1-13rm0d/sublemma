# pit-frag-cert

Run `go run ./pit-frag-cert -spec proof.json` from `tools/`. Omit
`-spec` or use `-spec -` for stdin. Use `-h` for help. Success writes
a JSON summary with `"status":"verified"`. Errors go to stderr with
nonzero exit. Input is one strict JSON object (1 MiB, depth 48).
Field names are case sensitive. Nulls and duplicate keys are invalid.

Supply `mode` and `num_vars` (1–12). Each term has nonzero `coeff`
and `exponents`, one nonnegative integer per variable. Tuples must
be distinct. Output echoes the verified mode.

## extension_field

Supply prime `p` ≤ 32749, `r` in 1–16, `degree_bound` in 0–1000000
strictly below pʳ, and `mod_poly`, a monic polynomial of degree r.
The checker verifies primality by trial division and irreducibility
by Rabin's test. Supply `poly` (up to 256 terms of total degree at
most the bound) and `point` (one length-r vector per variable).
All coefficients are integer residues 0 through p−1, constant first
in vectors and modulus. Evaluation must be nonzero in the quotient field.

## sparse_hitting_set

Supply `max_terms` t in 1–64 and `terms` (at most t entries).
Use canonical rational strings such as `"-2"` and `"1/3"` with reduced
128-bit numerator and positive 128-bit denominator. Use an empty array
for the zero polynomial. For multiple variables supply `kronecker_base`
D in 2–65536 exceeding every exponent. The mapped degree Σ eᵢ Dⁱ
(indexing from zero) must be ≤ 4096. For one variable D is optional
and the degree is the original exponent.

For `claim:"nonzero"`, supply `hit_index` k in 0 through t−1 with
nonzero evaluation at 2ᵏ. For `claim:"zero"`, omit the index. All t
evaluations must vanish. Distinct mapped degrees give distinct
Vandermonde nodes, so these tests suffice over the rationals.
