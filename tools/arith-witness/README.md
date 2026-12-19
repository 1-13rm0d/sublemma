# arith-witness

`arith-witness` is a zero-dependency Go CLI for bounded, exact integer
witness and counterexample search. It can verify a supplied assignment and
emit a Lean 4 certificate for elaboration in a Mathlib project.

```sh
go build -o build/arith-witness ./tools/arith-witness
build/arith-witness -spec problem.json
build/arith-witness -spec problem.json -verify-witness '{"n":"10"}'
build/arith-witness -spec problem.json -wrapper oma -emit Certificate.lean
lake env lean Certificate.lean
```

## Problem JSON

```json
{
  "id": "square-counterexample",
  "mode": "forall_refute",
  "vars": [{"name": "n", "domain": "nat", "min": 4, "max": "100"}],
  "guards": [],
  "predicate": ["not", ["composite", "n"]],
  "max_nodes": 100000,
  "max_bits": 128
}
```

Use `exists` to find an assignment satisfying the guards and predicate.
Use `forall_refute` to find an assignment satisfying the guards and falsifying
the predicate. Every variable has an inclusive interval and domain `nat` or
`int`. A variable can require `"prime": true` and/or
`"mod_eq": [modulus, residue]`, with positive modulus and canonical
nonnegative residue. Optional `symmetry` holds boolean filters such as
`["<=", "x", "y"]`. Optional `tables` maps names to nonempty integer arrays
for bounded recurrence or sequence data. `["lookup","terms","n"]` reads
the zero-based index `n`.

Integer operands use JSON integers, decimal strings, or declared variable
names. Boolean operands use `true`, `false`, or predicate expressions.
Operations use prefix arrays.

| Operations | Semantics |
| --- | --- |
| `+`, `*`, `int_sub`, `-` | Exact signed arithmetic. `-` is an alias of `int_sub`. |
| `nat_sub` | Both operands must be nonnegative. Computes `max(0, a-b)`. |
| `div`, `div_euclid`, `mod` | Euclidean division, with remainder in `[0, abs(b))`. |
| `div_trunc`, `mod_trunc` | Quotient rounds toward zero, with corresponding signed remainder. |
| `pow`, `powmod` | Nonnegative exponent up to `2^32-1`. `powmod` requires positive modulus and reduces after each multiply. |
| `factorial` | Nonnegative input up to `2^32-1`, subject to the bit and work limits. |
| `gcd`, `lcm`, `isqrt` | Nonnegative gcd and lcm. Integer square root rounds down and requires nonnegative input. |
| `=`, `!=`, `<`, `<=`, `>`, `>=` | Integer comparisons. |
| `dvd`, `prime`, `composite`, `is_square` | `dvd(a,b)` asks whether `a` divides `b`, including `0 ∣ 0`. Primality and compositeness are false below 2. Negative values are never squares. |
| `and`, `or`, `not`, `implies` | Boolean logic. Operands are evaluated left to right with short-circuiting. `and` and `or` take at least two operands. |

Both limits are required. `max_bits` is in `[1, 1048576]` and bounds literals,
inputs and integer expression results. `max_nodes` bounds the expression tree
at intake and separately meters search traversal, expression evaluation and
iterative arithmetic. Evaluation errors include zero divisors, invalid operator
arguments, out-of-range table indices and bit-limit violations. Prime testing
uses deterministic Miller–Rabin through unsigned 64 bits and exact trial
division beyond that range. Composite results carry checked proper divisors.
Large primes and composites with large factors can consume the work budget.

## Search and verification

Search orders tuples by increasing maximum absolute coordinate, then by
lexicographic order in the declared variable order. It jumps empty magnitude
ranges and skips disallowed residues during enumeration.

- `-max-evals N` limits the number of assignments admitted past interval,
  residue, prime and symmetry filters. Such assignments increment `evaluated`
  before guard evaluation. `predicate_evaluated` counts the predicate attempts
  after the guards pass. `visited` counts complete enumerated assignments
  before prime and symmetry filtering.
- `-timeout D` applies a positive Go duration to search or verification.
  `elapsed_ms` covers that stage and uses whole milliseconds.
- `searched_intervals` lists the inclusive coordinate extrema of the evaluated
  assignments, in variable order. Filters and early termination can leave gaps
  inside these extrema.
- `-verify-witness JSON` accepts a variable-to-integer object or an envelope
  such as `{"witness":{"n":10},"divisors":{"10":2}}`. It checks the assignment,
  including the bounds, filters, guards and required predicate result. The
  optional divisor map uses composite values as decimal keys. Every supplied
  divisor must be proper and used by the evaluation. Missing divisor evidence
  is recomputed within budget.
- `-spec -` reads stdin. `-max-bytes N` bounds the bytes in each input and
  defaults to 4,194,304. `-format` supports `json` (default), `markdown`
  and `lean`. On unsuccessful searches, Lean format prints status comments.

Exit 0 means `found` or `exhausted`. Exit 1 means runtime/I/O failure,
`invalid_witness`, or `budget_exceeded`. Exit 2 means invalid flags or spec
schema. For search, `-require-found` uses exit 3 for both `exhausted` and
`budget_exceeded`. Only a fully traversed bounded domain reports
`exhausted`.

## Lean certificates

`-format lean` writes a deterministic certificate to stdout on success.
`-emit FILE` writes the same certificate atomically to an existing real
directory. The destination must be new unless `-force` is supplied, and
input aliases, symlinks, hardlinks and nonregular destinations are rejected.
Go 1.25 and later use directory-relative publication. Linux on Go 1.24
uses a directory descriptor via procfs. On other Go 1.24 platforms, use
a directory whose ancestry you control. The CLI rechecks its identity
immediately before path-based publication.

The default theorem derives its statement from the declared Nat/Int binders,
prime and residue hypotheses, guards, and predicate. Bounds and symmetry
filters restrict search. `-wrapper oma` names the theorem `OMA.solution`
for an existential proof and `OMA.disproof` for a universal refutation.
Optional `imports` adds modules after the required Mathlib imports. Optional
`"target_theorem": {"name": "My.witness", "type": "∃ n : Nat, n = 4"}`
uses a given single-line Lean type and standalone name. In refutation mode
supply the original proposition as the type. The emitter negates it and
pushes negation through the quantifiers before inserting the tuple. The target must simplify to
goals the tuple and closing tactics can prove.

Run Lean with the imports available in your project. Lean checks the claimed
type independently of the Go evaluator. A finite lookup table or a modular
reduction of a quantified statement may need a separate Lean argument to
connect the computed witness to the original definition or theorem.

## Finite-Band Chunked OMA Mode (`-finite-band`)

For bounded finite-band OMA leaves (`#1623`), pass `-finite-band spec.json`
(mutually exclusive with `-spec`, `-verify-witness`, `-wrapper`, `-max-evals`,
`-timeout`, and `-require-found`; supports `-emit`, `-force`, `-format json|markdown|lean`,
and `-max-bytes`) to search/re-verify witnesses in Go and emit a single-import,
double-quote-free Lean 4 proof chunked into `<= 50` rows per `decide +kernel`
declaration and `<= 50` chunk declarations per file:

- `palindrome_free`: verifies `∀ x ∈ [min, max], ∀ e ∈ exponents, ¬ IsDecimalPalindrome (x ^ e)`.
- `witness_tuple`: searches or independently re-verifies witness tuples (`sum_of_two_squares`, `sum_of_three_squares`, `sum_eq_n`) across `[min, max]`.
- `prime_in_interval`: searches or independently re-verifies prime witnesses in `cube_plus_n` (`[n^3, n^3 + n]`), `square_plus_n` (`[n^2, n^2 + n]`), or `bertrand` (`(n, 2n]`) and emits a balanced binary product-tree `Nat.gcd` primality certificate with `noncomputable` chunk tables and dynamic tree depth fuel. Supports optional `select_mode: "cheapest"` (default `"first"`) with `candidate_limit` in `1..256` (default `16`, incompatible with explicit `primes`) to choose the prime with the lowest exact `p - 1` factorization cost among the first `candidate_limit` primes in each interval. JSON and markdown reports include `bytes_per_point` and `max_points_per_512kib` to aid batch chunking under the 512 KiB OMA file cap.

If any band point fails verification (e.g. a decimal palindrome hit or a composite supplied prime), `-finite-band` fails closed (exit `1`), emits a counterexample report, and writes no Lean proof.

## Bounded Square-Plus-Square Factor-Pair Helper (`#1652`)

`square_factor_pair.go` provides a reusable, bounded Go library helper and independent `*big.Int` verifier for A282161 quadruples $(x, y, z, w)$ ($x = r^2$, $w > 0$, $x^2 + y^2 + z^2 + w^2 = n$, $(12x)^2 + (5y - 10z)^2 = q^2$) without adding a new solver binary:

- `SearchSquarePlusSquareFactorPair` enumerates ordered positive divisor pairs $u \cdot v = 144x^2$ with $10 \mid (v - u)$, applies the Cauchy–Schwarz bound $d^2 \le 5(n - x^2 - 1)$, solves the binary norm $5n - 5x^2 - d^2 = U^2 + 5w^2$, and returns a `FactorPairReceipt` with distinct outcomes (`palette_hit`, `bounded_slice_exhausted`, `resource_limit`, `full_domain_exhausted`) and separate `generation_time_ns`.
- `ReflectSquareWitness` implements the strictly sufficient reflection shortcut ($y - 2z = 5e > 0 \mapsto (y - 2e, z + 4e)$).
- `VerifySquareWitnessExact` and `VerifyFactorPairReceipt` independently check `n`, canonical ascending deduplicated tuples, exact arithmetic, factor-pair equations, and coverage-bound/outcome consistency.
- `EmitSquareFactorPairLean` emits a standalone `Init`-only Lean 4 module proving both directions of the factor-pair equivalence and tiny one/two-witness acceptance fixtures.
