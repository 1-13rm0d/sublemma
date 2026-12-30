# presburger-cert

Solve a conjunction of linear integer constraints. Verify a satisfying
assignment or replay an integer infeasibility proof without running search.

## Example

Save this as `problem.json`. The only possible value is 3.

```json
{
  "num_vars": 1,
  "constraints": [
    {"kind":"le","coeffs":["2"],"rhs":"7"},
    {"kind":"le","coeffs":["-1"],"rhs":"-1"},
    {"kind":"ne","coeffs":["1"],"rhs":"1"},
    {"kind":"divides","coeffs":["1"],"modulus":"2","offset":"1"}
  ]
}
```

Run from `tools/`. Both commands default to stdin (`-spec -`).

```sh
go run ./presburger-cert -mode solve -spec problem.json > certificate.json
go run ./presburger-cert -mode verify -spec certificate.json
```

Verification prints `{"status":"verified"}`. Both solver statuses succeed.
Malformed input, failed verification and resource exhaustion exit nonzero.

## Input

Supply a positive JSON integer `num_vars` and a `constraints` array.
An empty array is true. Each constraint has a `kind` and a `coeffs` array
with one entry per variable in order from index zero. Write coefficients,
right sides, moduli and offsets as decimal integer strings. Only zero may
begin with zero. Omit whitespace, plus signs and negative zero.

| Kind | Additional fields | Condition for coefficient vector a |
| --- | --- | --- |
| `le` | `rhs` b | a·x ≤ b |
| `eq` | `rhs` b | a·x = b |
| `ne` | `rhs` b | a·x ≠ b |
| `divides` | `modulus` m, `offset` c | m divides a·x + c |
| `not_divides` | `modulus` m, `offset` c | m does not divide a·x + c |

Moduli must be positive. Negate both sides to express a lower bound.
For example, Boolean variables have rows −x ≤ 0 and x ≤ 1. The clause
x ∨ ¬y ∨ z becomes −x + y − z ≤ 0. This encoding of three distinct
literals per clause keeps absolute coefficients and right sides at most 2.

## Certificates

The certificate contains the exact `spec` and a `status`. Compare the
embedded spec with the intended problem when accepting external proofs.
For `SAT`, `model` lists decimal values for the original variables only.
The checker evaluates each original constraint directly.

For `UNSAT`, `refutation` is a tree. Row and constraint indices are
zero-based. Scan constraints in order. Each `le` adds one row. Each
equality adds its ≤ row followed by the negated row. Each `divides`
appends a fresh quotient variable q and the equality a·x − mq = −c.
Earlier rows have zero coefficients for later variables. The remaining
constraints add rows when split.

| Node kind | Replay rule |
| --- | --- |
| `farkas` | One nonnegative `multipliers` entry per active row, as a decimal integer or reduced fraction string such as `"1/2"`. The weighted columns vanish and the weighted right side is negative. |
| `gcd` | `rows` names two opposite inequalities forming an equality, or two such pairs with two signed integer strings in `weights` combining the equalities. The coefficient GCD fails to divide the right side, including the case 0 = b with b ≠ 0. |
| `split` | For integer strings `coeffs` a spanning all current variables and `bound` k, append a·x ≤ k on `left` and −a·x ≤ −k−1 on `right`. |
| `diseq_split` | Resolve `constraint_index` by appending a·x ≤ b−1 on `left` and −a·x ≤ −b−1 on `right`. |
| `not_divides_split` | Resolve `constraint_index` with `children` for remainders r from 1 through m−1 in order. Each appends a fresh q and a·x − mq = r−c. Modulus 1 requires an empty array. |
| `box` | Once all cases are resolved, check `bound` B and replay `child` with xᵢ ≤ B then −xᵢ ≤ B for every coordinate in order, including quotients. |

The solver uses exact dual simplex with Bland's rule. An infeasible
dictionary row supplies Farkas multipliers through the slack columns.
For a fractional relaxation, the solver introduces a box before branching
at the floor of a fractional coordinate.

Frontier #31 Theorem 1 uses the current m rows and n variables. Splitting
free variables and adding slacks gives 2n + m columns and rank m. Let M
be the maximum of 1 and the absolute entries of the matrix and right side.
The checker requires B ≥ (2n + m + 1)Δ, where Δ is the integer square root
of m^m M^(2m), or 1 for zero rows. Feasibility then guarantees a witness
inside the box.

## Limits

- 4 MiB per JSON document, 32 original variables, 96 constraints,
  256 bits per input integer and modulus at most 32 for `not_divides`.
- 96 tree levels and 4095 nodes, including attempted search nodes.
  Each pivot charges the full dictionary size against 20 million cells.
- 8192 bits per proof integer, rational numerator or denominator,
  simplex entry component and running Farkas sum component. The conservative
  radicand estimate m(bitlen(m) + 2 bitlen(M)) must fit 16384 bits.

Search can exhaust these limits even on feasible inputs. A limit error
establishes neither satisfiability nor infeasibility.
