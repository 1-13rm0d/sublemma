# abundance-tree-cert

Search for, verify, and emit Lean 4 Core certificates for divisor-sum
exclusions over bounded prime-factor slots.

The tool uses branch-and-bound with harmonic-mean prime-interval splits,
exact abundance bounds, composite witnesses, and optional modular
exclusions. A successful certificate covers the entire specified search
box, not just sampled candidates.

For a factorization

```text
n = product(p_i ^ e_i)
```

the abundance ratio is

```text
sigma(n) / n = product(sigma(p_i ^ e_i) / p_i ^ e_i).
```

Bounds on the individual factors allow whole intervals to be excluded
without enumerating every prime or exponent.

## Modes

| Mode | Purpose |
| --- | --- |
| `quasi_perfect` | Exclude candidates satisfying `sigma(n) = 2n + 1`, using the odd, even-exponent search lane. |
| `odd_weird` | Exclude primitive odd weird-number candidates by ruling out abundance (`U`), finding an abundant proper divisor (`L`), or exhibiting a subset of proper divisors summing to the candidate (`S`, opt-in). |
| `ratio_window` | Exclude candidates whose abundance ratio lies in a specified rational window. |

An exclusion applies only to the supplied bounds and assumptions.
In particular, an optional modular restriction must be justified for the
problem under study.

An inconclusive search does not establish that a candidate has the
desired number-theoretic property.

## Quick start

Run these commands from `tools/`.

```sh
go build -o ../build/abundance-tree-cert ./abundance-tree-cert
```

Create `spec.json`:

```json
{
  "mode": "quasi_perfect",
  "odd_only": true,
  "even_exps": true,
  "forbidden_sigma_mod": 3,
  "slots": [
    {
      "min_prime": 3,
      "max_prime": 3,
      "min_exp": 2,
      "max_exp": 0
    },
    {
      "min_prime": 5,
      "max_prime": 0,
      "min_exp": 2,
      "max_exp": 0
    },
    {
      "min_prime": 7,
      "max_prime": 0,
      "min_exp": 2,
      "max_exp": 0
    }
  ],
  "max_nodes": 5000
}
```

Search and print a JSON report:

```sh
../build/abundance-tree-cert -spec spec.json
```

Emit a standalone Lean certificate and print a Markdown report:

```sh
../build/abundance-tree-cert \
  -spec spec.json \
  -format markdown \
  -emit Certificate.lean
```

Read a specification from stdin and emit an OMA certificate:

```sh
../build/abundance-tree-cert \
  -spec - \
  -wrapper oma \
  -emit CertificateOMA.lean < spec.json
```

## JSON specification

The input must be a single JSON object. Unknown fields, duplicate keys,
null values, trailing tokens, and invalid bounds are rejected. The maximum
input size is 4,194,304 bytes.

### Top-level fields

| Field | Type | Meaning |
| --- | --- | --- |
| `mode` | string | Required: `quasi_perfect`, `odd_weird`, or `ratio_window`. |
| `slots` | array | Required ordered list of 2–8 prime-factor slots. |
| `odd_only` | boolean | Restrict the search to odd primes; required for `quasi_perfect` and `odd_weird`. |
| `even_exps` | boolean | Restrict exponents to even values; required for `quasi_perfect`. |
| `subset_sum` | boolean | Enable guarded subset-sum certificates for `odd_weird` only. Defaults to false. |
| `range_split` | boolean | Check the two halves of the first varying prime range separately in Lean. Defaults to false. |
| `forbidden_sigma_mod` | integer | Optional forbidden divisor of the divisor sum; `0` disables the modular exclusion. |
| `target_lo_num` | integer | Lower endpoint numerator for `ratio_window` (required positive). |
| `target_lo_den` | integer | Lower endpoint denominator for `ratio_window` (required positive). |
| `target_hi_num` | integer | Optional upper endpoint numerator for `ratio_window` (`0` disables `L` leaves). |
| `target_hi_den` | integer | Optional upper endpoint denominator for `ratio_window` (`0` when `target_hi_num` is `0`). |
| `max_nodes` | integer | Required node budget, from 1 through 200,000. |
| `tree` | object | Optional pre-built certificate tree. Supplying it selects verification instead of search. |

A nonzero `forbidden_sigma_mod` must be at least 2 and no greater than
1,000,000,000. A modular leaf is applicable when a fixed prime power has
a divisor sum divisible by this modulus.

For `ratio_window`, supply a positive lower endpoint (`target_lo_num / target_lo_den`),
and optionally a positive upper endpoint (`target_hi_num / target_hi_den`) with
`target_lo <= target_hi` (omit both upper fields or set both to `0` to disable `L` leaves).
Use integers rather than floating-point approximations.

### Prime-factor slots

| Field | Type | Meaning |
| --- | --- | --- |
| `min_prime` | integer | Inclusive lower prime bound. |
| `max_prime` | integer | Inclusive upper prime bound; `0` means unbounded. |
| `min_exp` | integer | Inclusive lower exponent bound. |
| `max_exp` | integer | Inclusive upper exponent bound; `0` means unbounded. |

Explicit prime bounds cannot exceed 1,000,000,000. Explicit exponent
bounds cannot exceed 64.

Setting equal nonzero lower and upper bounds fixes a prime or exponent.
A prime interval may include composite integers; the certificate can
exclude them using proper-divisor witnesses.

The zero sentinel for an upper bound represents an open-ended range,
not a fixed value of zero.

Keep slots in increasing prime order, including when an exact slot follows
a free exponent, as in `3^2 7^3+ 11 19`. The Lean checker stably groups exact
slots first for fixed-factor products. Its `product_sort` lemma proves that
this permutation preserves the product of any slot function, including
prime powers and their divisor sums. Propagation, split indices and leaf
witness indices always use the original order.

### Guarded subset sums

With `subset_sum` enabled, search tries an `S` leaf after the ordinary leaves
on a fully fixed box. For example, the following input needs two different
divisor witnesses, one for each possible last prime.

```json
{
  "mode": "odd_weird", "odd_only": true,
  "subset_sum": true, "range_split": true,
  "slots": [
    {"min_prime": 3, "max_prime": 3, "min_exp": 2, "max_exp": 2},
    {"min_prime": 5, "max_prime": 5, "min_exp": 1, "max_exp": 1},
    {"min_prime": 7, "max_prime": 7, "min_exp": 1, "max_exp": 1},
    {"min_prime": 11, "max_prime": 13, "min_exp": 1, "max_exp": 1}
  ],
  "max_nodes": 3
}
```

Go takes up to the 128 smallest proper divisors of `n` in increasing
order. It builds separate tables for the first 112 divisors and the
remaining suffix. Each row represents reachable sums up to `n` as disjoint,
inclusive intervals. Moving the cut to 120 or 128 can reduce the number
of isolated sums in the suffix. For example, the squarefree product
`3 * 5 * 7 * 11 * 13 * 17 * 19` exceeds the row limit at 112 and fits at 120.

Emission tries **112, 120, 128** in order and records the first usable cap
in a Lean comment. One cap must work for the entire tree. Every row must
have **fewer than 300 intervals** and the complete file must be **smaller
than 200 KiB** (204,800 bytes) in either wrapper. Go traces matching sums
back through the two tables and emits only the selected divisors. Lean
checks that they are positive, strictly decreasing, proper divisors of
`n` and sum to `n`. This rules out weirdness.

The bounded search can miss witnesses. Failure to find one leaves that box
inconclusive unless another leaf applies. If no single cap produces a
guarded file, emission fails without publishing a file. The same guard
applies to the standalone estimate when `-emit` is omitted.

### Separate range checks

`range_split` forces a root `SP` on the smallest remaining variable prime,
even when an ordinary leaf could close the root. Budget at least three
nodes. Search uses the usual harmonic midpoint. A supplied tree must split
that same coordinate and may choose any valid midpoint. Each `runPU`
checks its inclusive bounds and subtree independently. The `ext_split`
lemma joins the two proofs using a separate kernel check that the boxes
are exactly the children reconstructed from the parent. This includes
odd rounding, ordering constraints, and any unbounded right tail.

Use this for an exact prefix followed by a prime interval or a heavy root
with two free primes. If every prime is fixed, there is no range to split
and the checker uses one singleton run. Splitting can increase the node
count or prevent an early leaf closure. It leaves subtree packing unchanged.

### Ratio-window example

The following box has one fixed prime and a second prime in `[5, 7]`.
Both exponents are fixed at 2.

```json
{
  "mode": "ratio_window",
  "odd_only": true,
  "slots": [
    {
      "min_prime": 3,
      "max_prime": 3,
      "min_exp": 2,
      "max_exp": 2
    },
    {
      "min_prime": 5,
      "max_prime": 7,
      "min_exp": 2,
      "max_exp": 2
    }
  ],
  "target_lo_num": 44,
  "target_lo_den": 25,
  "target_hi_num": 177,
  "target_hi_den": 100,
  "max_nodes": 5000
}
```

The target window is `[44/25, 177/100]`. The branch with second prime
5 lies above the window, while the branch with second prime 7 lies below
it.

## Certificate verification

When `tree` is present, the CLI calls the verifier rather than searching
for a new certificate.

Tree nodes use the fields `kind`, `slot`, `mid`, `divisor`, `left`, and
`right` as applicable. Slot indices are zero-based. Split nodes carry
their midpoint and child certificates. The verifier independently checks
the resulting sub-boxes and leaf conditions.

Leaf kinds include:

| Kind | Closure |
| --- | --- |
| `U` | An upper abundance bound excludes the box. |
| `L` | A lower abundance bound excludes the box (`quasi_perfect`/`ratio_window`), or a fixed proper non-empty subset of slots has `sigma(d)/d >= 2` (`odd_weird`, proving an abundant proper divisor). |
| `N` | A fixed candidate prime has a proper nontrivial divisor. |
| `X` | A fixed prime power satisfies the forbidden divisor-sum congruence. |
| `S` | A fixed odd candidate is a sum of distinct proper divisors. Supply only `{"kind":"S"}` and enable `subset_sum`. The verifier reconstructs the witness. |

For example, this pre-built certificate excludes an odd-weird search box
using a single upper-bound leaf:

```json
{
  "mode": "odd_weird",
  "odd_only": true,
  "slots": [
    {
      "min_prime": 3,
      "max_prime": 3,
      "min_exp": 1,
      "max_exp": 0
    },
    {
      "min_prime": 5,
      "max_prime": 5,
      "min_exp": 1,
      "max_exp": 0
    },
    {
      "min_prime": 17,
      "max_prime": 99,
      "min_exp": 1,
      "max_exp": 0
    }
  ],
  "max_nodes": 5000,
  "tree": {
    "kind": "U"
  }
}
```

The infinite-exponent upper bound is already strictly below 2:

```text
(3/2) * (5/4) * (17/16) = 255/128 < 2.
```

Invalid midpoint coverage, false leaf witnesses, malformed trees, and
verification resource-limit violations do not produce successful
certificates. Verification depth is limited to 1,024.

## Flags

| Flag | Default | Description |
| --- | --- | --- |
| `-spec PATH` | Required | JSON input file, or `-` for stdin. |
| `-format FORMAT` | `json` | Report format: `json` or `markdown`. |
| `-emit PATH` | Disabled | Atomically publish the Lean certificate at this path. |
| `-wrapper NAME` | `standalone` | Lean wrapper: `standalone` or `oma`. |
| `-force` | `false` | Allow replacement of an existing regular output file. |
| `-timing` | `false` | Print elapsed time to stderr. |
| `-h` | | Show command usage. |

Positional arguments are not accepted.

Output publication uses `safefile.PublishAtomic` with mode `0644`.
Existing files are protected by default. Use `-force` deliberately when
replacing an existing regular file.

## Reports

JSON is written to stdout by default. Diagnostics and optional timing
information go to stderr.

| Field | Meaning |
| --- | --- |
| `ok` | Whether the requested operation completed successfully. |
| `mode` | Selected exclusion mode. |
| `status` | Search, verification, or failure outcome. |
| `node_count` | Number of certificate nodes processed. |
| `leaf_counts` | Counts by leaf kind, when available. |
| `packed_parts` | Number of packed Lean subtree definitions emitted. |
| `estimated_lean_bytes` | Estimated certificate size, or exact source length when emitted. |
| `emitted_path` | Successfully published certificate path, when applicable. |
| `spec_sha256` | Lowercase hexadecimal SHA-256 of the original input bytes. |
| `error` | Failure diagnostic, when applicable. |

The digest includes whitespace and line endings. Semantically equivalent
JSON documents can therefore have different digests.

Use `-format markdown` for a human-readable summary table.

### Status and exit codes

| Exit code | Status | Meaning |
| --- | --- | --- |
| `0` | `excluded` | Search constructed a successful exclusion certificate. |
| `0` | `verified` | The supplied certificate passed verification. |
| `1` | `budget_exceeded` | Search exhausted the node budget. |
| `1` | `inconclusive` | Search could not exclude the entire box. |
| `1` | `rejected` | The supplied certificate failed verification. |
| `1` | `error` | Search, Lean emission, or publication failed. |
| `2` | — | Invalid CLI usage, unreadable input, or invalid specification. |

Report-writing failures also return exit code 1. Help returns exit code 0.

Neither budget exhaustion nor an inconclusive result constitutes an
exclusion.

## Lean 4 certificates

Both wrappers emit Lean 4 Core source using kernel-checked computation
with `decide +kernel`. The generated certificates do not rely on Mathlib,
`native_decide`, `sorry`, custom axioms, or custom `set_option` directives.
The hot loops use Boolean branches, `Nat.ble`, `Nat.blt`, `Nat.beq` and
`Nat.gcd` for divisibility. Soundness lemmas convert successful comparisons
to propositions. The exported theorem asserts acceptance by `checkTree`.

Large certificate trees can be packed into private subtree definitions
to reduce the size of individual expressions. The default subtree packing
threshold is 6,000 characters. OMA output is limited to 524,288 bytes.

Check an emitted certificate with a local Lean 4 installation:

```sh
lean Certificate.lean
lean CertificateOMA.lean
```

The CLI emits source but does not invoke Lean automatically. Running
Lean separately checks elaboration and kernel acceptance of the emitted
certificate.

## Tests

Run these commands from `tools/`.

```sh
go test ./abundance-tree-cert
```

For verbose, uncached execution:

```sh
go test -count=1 -v ./abundance-tree-cert
```

The suite exercises three-, four-, and bounded five-prime quasi-perfect
searches, odd-weird exclusions, ratio-window closures, certificate
tampering, resource limits, strict input validation, CLI reporting,
atomic publication, and subtree packing.

When Lean is available, the suite also elaborates and kernel-checks the generated certificates.

### Local Lean 4.33.1 measurements

On 2026-12-15, the following paired standalone checks ran on Linux amd64
with Lean 4.33.1 (`819816b2`). Each pair used the same input with only
`range_split` changed. Each cell gives wall seconds and peak RSS in KiB
for one fresh Lean process, including elaboration and axiom inspection.

| Fixture in `improvements_test.go` | Off | On |
| --- | ---: | ---: |
| `allExactSpec` (seven exact factors, S) | 0.42 / 500672 | 0.46 / 504904 |
| `exactAfterFreeSpec` (L) | 0.38 / 497032 | 0.44 / 504660 |
| `TestRangeSubsetCLI` (two prime values, S on both sides) | 0.39 / 497140 | 0.47 / 509616 |

For each emitted standalone file, the measurement command was equivalent to

```sh
{ cat Certificate.lean
  printf '\n#print axioms AbundanceTreeCert.certificate\n#print axioms product_sort\n#print axioms subset_sound\n'
} | /usr/bin/time -f '%e s, %M KiB' lean +leanprover/lean4:v4.33.1 --stdin
```

The exported theorem used no axioms with splitting off and only `propext`
with it on. The product and subset lemmas used only `propext` and
`Quot.sound`. These small checks show overhead for the extra declarations.
They do not measure the peak memory benefit on larger inputs.
