# orbit-cert

Replay deterministic integer orbits and emit Lean 4 certificates for exact
iterates, first hits, and cycles that avoid a target. The CLI uses Go's standard
library and runs offline. The orbit proofs use Mathlib. The modular sieve
uses only Lean Core. Run these commands from `tools/` with the JSON below
saved as `collatz.json`.

```sh
go build -o ../build/orbit-cert ./orbit-cert
../build/orbit-cert -spec collatz.json
../build/orbit-cert -spec collatz.json -format markdown -emit Collatz.lean
# Check Collatz.lean in a Lean project with Mathlib installed.
# lake env lean Collatz.lean
```

## JSON spec

```json
{
  "id": "collatz",
  "mode": "reach_target",
  "domain": "nat",
  "step": ["if", ["dvd", 2, "x"], ["div", "x", 2], ["+", ["*", 3, "x"], 1]],
  "target": ["=", "x", 1],
  "seeds": {"min": 1, "max": 10},
  "max_steps": 100,
  "max_bits": 64,
  "max_states": 1000,
  "max_trace_len": 32
}
```

- `id` is 1–128 ASCII letters, digits, dots, underscores or hyphens, beginning
  with a letter or digit. `domain` is `nat` or `int`.
- `seeds` is a nonempty array of integers or an inclusive range with exactly
  `min` and `max`. At most 1,000,000 entries are accepted. The scan sorts
  explicit seeds numerically and visits duplicates once. Integer values accept
  plain JSON integers or quoted decimal strings. Natural inputs must be
  nonnegative.
- `reach_target` checks every seed and requires a `target` predicate. A first
  hit can occur at step zero. `cycle_avoid` also requires a target and stops at
  the first proven counterexample in seed order. It may continue past an
  unresolved seed to find a counterexample.
- `fixed_steps` requires `steps`, an integer from 0 to 1,000,000, and evaluates
  that many applications for each seed. Supply `target` only in a search mode.
- For a recurrence of order 2–32, use a step object with `initial` and `next`.
  The `initial` array supplies the oldest terms in chronological order, and
  the seed supplies the remaining, newest term of the initial window. For
  instance, `{"initial":[0],"next":["+","x","x1"]}` and seed 1
  start the Fibonacci window at `[1,0]`. `x` and `x0` refer to the newest
  term and `x1`, `x2`, and so on refer to progressively older terms.
  The target can use the same variables. Cycle detection compares entire
  windows, and results print windows newest first.

### Expression operators

Arrays use prefix notation with the operator first. Numeric and predicate
expressions have distinct types. Predicates also accept JSON `true` and `false`.

| Operators | Meaning |
| --- | --- |
| `+`, `*`, `gcd` | Binary exact addition, multiplication and nonnegative greatest common divisor. |
| `nat_sub`, `int_sub`, `-` | `nat_sub` is `max(0, a − b)`. The other two spellings require the `int` domain and allow negative results. |
| `div`, `mod` | Euclidean quotient and remainder. For a zero divisor the quotient is zero and the remainder is the dividend. |
| `pow`, `isqrt` | Binary power with a nonpositive exponent treated as zero, and unary floor square root with a negative argument treated as zero. |
| `digit_sum`, `digit_prod`, `digit_len`, `reverse_digits` | Binary operations on the digits of the magnitude of the first operand, in the base given by the second. Zero has an empty digit list, with product 1. For base below 2 a nonzero magnitude is a single digit. |
| `smallest_prime_factor`, `largest_prime_factor`, `omega_distinct`, `big_omega`, `phi`, `sigma1` | Unary operations on the magnitude. Prime factors and factor counts of 0 and 1 give zero. `phi` counts coprime residues and `sigma1` sums positive divisors, each with value 0 at 0 and 1 at 1. |
| `=`, `!=`, `<`, `<=`, `>`, `>=`, `dvd` | Binary predicates. `["dvd",a,b]` tests whether `a` divides `b`. Zero divides only zero. |
| `prime`, `composite`, `is_square` | Unary predicates. Primality and compositeness require values at least 2. Negative values are never squares. |
| `and`, `or`, `not`, `if` | Short-circuit Boolean operations. `["if", predicate, then, else]` takes numeric branches and evaluates only the selected branch. |

### Budgets and results

Provide all three positive integer budgets. `max_steps` bounds the number of
transitions per seed, including those reused from a memoized result.
`max_bits` bounds the binary length of each state component, evaluated
literal, and numeric expression result. `max_states` caps the number of
distinct states retained across the whole scan. The endpoint is checked
at exactly `max_steps`. The tool accepts `max_steps` and `max_states` up to
1,000,000 and `max_bits` up to 65,536.

Powers are bounded to exponent 1,000,000. Exact factorization and primality
use unsigned 64-bit magnitudes with trial candidates through 2,000,001.
Exceeding an arithmetic or replay limit gives `unresolved_budget` for the
affected seed. Memoization stores proven outcomes and their exact distances
so a later seed still has to satisfy its own step budget.

Individual outcomes are `hit`, `cycle_avoiding_target`, `fixed_evaluated`, and
`unresolved_budget`. A cycle has an exact prefix and positive period, reported
as `prefix_len` and `period`. Its final reported state repeats the cycle entry.
A completed search across several seeds reports `all_hit` if every seed hit,
or `cycle_avoiding_target` if any seed proved a cycle. An unresolved seed
takes precedence in a `reach_target` or `fixed_steps` report. In `cycle_avoid`,
a proved counterexample takes precedence, and a completed scan containing
only hits reports `all_hit`.

JSON represents state values as decimal strings. It includes the full trace
from index 0 if the terminal step is at most `max_trace_len` (default 1024,
range 0–1,000,000). The cap applies to JSON only. Reports include the input
SHA-256, distinct states, computed transitions, and memo hits.

## Output and certificates

| Flag | Behavior |
| --- | --- |
| `-spec FILE` | Required. Use `-` for stdin. |
| `-format json\|markdown\|lean` | Standard output format. Defaults to JSON. |
| `-emit FILE` | Write Lean on completion, independently of the stdout format. The parent must already exist. |
| `-wrapper standalone\|oma` | The default names the theorem `orbit_certificate`. OMA names it `OMA.solution` or `OMA.disproof`. Further theorems with the same base name gain numeric suffixes. |
| `-force` | Permit atomic replacement of an existing regular, singly linked destination. |
| `-max-bytes N` | Maximum spec size. Defaults to 4,194,304 bytes. |

Output uses a staged, synced file and atomic publication. The tool rejects
symbolic-link path components, hard-linked destination files and aliases of
the input. Use a destination directory you control, especially when running
Go 1.24 on non-Linux platforms where publication uses inspected paths.

Certificates define the exact typed map from the spec. Fixed replay uses
chunked `Function.iterate` equalities. Standalone hit theorems check the target
at the first hit and its absence at every smaller index. The OMA hit theorem
exports an existential witness at the seed, with the checked first-hit trace
in the file. A cycle certificate checks the prefix and cycle, proves the
periodic iterate identity by induction, and derives a counterexample to
universal reachability for the specified map and target. A `cycle_avoid` run
with a counterexample emits that counterexample. Other completed runs emit
the certificates for their recorded outcomes.

Exit status is 0 for completed results, 1 for unresolved budgets or I/O
errors, and 2 for invalid flags or schema. An unresolved run emits no Lean
certificate file. With `-format lean` it prints a Lean comment reporting
the unresolved status.

## Modular sieve mode (`modular_sieve`)

For iterated squaring with positive shifts `b^(2^r) + k` over an exponent range
`[start, stop)` (`0 <= start < stop`), `mode: "modular_sieve"` (`domain: "nat"`)
computes and certifies the exact list of modular sieve survivors `r` where
`gcd(modulus, ∏_{k ∈ offsets} ((b^(2^r) mod modulus) + k)) = 1`.

Required fields: `id`, `mode` (`"modular_sieve"`), `domain` (`"nat"`),
`base` (`>= 2`), `offsets` (nonempty list of distinct positive integers),
`modulus` (`1 < M < b^(2^start)`, validated via capped repeated squaring
testing `v > floor(M / v)` before each squaring), `start`, `stop`,
`chunk_size` (`1..2048`), `max_output_bytes` (`1..524288`), and `max_steps`,
`max_bits`, `max_states` (including setup from `r = 0`). Only `-wrapper standalone`
is supported (`-wrapper oma` exits `2`).

On completion, `orbit-cert` emits a standalone Bare `Init` Lean 4 certificate
(standard axioms only, no `sorry`, no `native_decide`) verifying the first
residue from `r = 0` via bounded setup chunks, every sieve chunk boundary,
complete interval coverage, the exact ordered survivor list (`exact_survivors`),
and the implication that every `r ∈ [start, stop)` with all `b^(2^r) + k` prime
belongs to `survivors` (`simultaneous_primes_subset`). No survivor is claimed prime.
