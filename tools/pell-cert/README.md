# pell-cert

Zero-dependency Go CLI for **Størmer–Lehmer gap-1 smooth-pair completeness**
verification and unconditional standalone Lean 4 proof emission.

Given a finite set of distinct primes $S$, `pell-cert` determines and certifies
the complete finite set of positive integers $n \ge 1$ such that $n(n+1)$ is
$S$-smooth:

1. Enumerates/verifies all $2^{|S|} - 1$ non-trivial squarefree $S$-smooth
   discriminants $D > 1$.
2. Solves/verifies the fundamental solution $(x_1, y_1)$ of $X^2 - D Y^2 = 1$
   via exact `*big.Int` continued fractions (no floating-point trust), recording
   and verifying the full continued-fraction trace up to the first convergent
   with norm $+1$.
3. Generates/verifies Lucas powers $(x_k, y_k)$ through Lehmer's index bound
   $K = \max(3, (\max S + 1)/2)$, checking exact prime-power factorizations for
   every $S$-smooth hit $(n, n+1)$ and a deterministic non-smoothness divisor
   witness `witness_prime` for every rejected odd-$x_k$ candidate: for witnesses
   $< 2^{64}$, deterministic trial division and 7-base Miller-Rabin verify
   primality and $p \notin S$; for witnesses $\ge 2^{64}$, exact divisibility
   `witness_prime | n(n+1)` and `gcd(witness_prime, p) = 1` for every $p \in S$
   deterministically prove a prime divisor outside $S$ exists (zero
   probabilistic primality anywhere).
4. Emits an unconditional standalone Lean 4 proof (pure Lean 4 core with no
   external imports, no `sorry`, no `axiom`, no `admit`, no `native_decide`,
   and no `#eval`) proving completeness of the $D$-partition, fundamentality of
   each $(x_1, y_1)$, the unconditional $p$-adic LTE tail cutoff beyond $K$, and
   the exact finite solution set.

```sh
cd tools
go build -o pell-cert ./pell-cert
./pell-cert -mode solve -spec smooth7.json -emit Smooth7.lean > smooth7.cert.json
./pell-cert -mode verify -spec smooth7.cert.json -format json
```

## Input formats

### Solve mode (`-mode solve`, default)

```json
{
  "id": "smooth_2_3_5_7",
  "primes": [2, 3, 5, 7]
}
```

- `id` must match `^[A-Za-z][A-Za-z0-9_]{0,63}$`, must not be a reserved Lean 4
  keyword (`Type`, `Prop`, `Sort`, `theorem`, `lemma`, `def`, `macro`,
  `syntax`, `elab`, `notation`, `sorry`, `axiom`, `admit`, `native_decide`,
  etc.), and must not collide with generated Lean declarations or internal
  prefixes (`PellCert`, `solutions`, `disc_*`, `sol_sound_*`, `pell_*`,
  `padic*`).
- `primes` must be a nonempty strictly increasing array of 1–12 prime integers
  in `[2, 251]`. Lehmer's cutoff `cutoff_k` is bounded to `<= 128`, and total
  Lucas-trace bit length across a run is capped at `1,048,576` bits
  (failing closed before unbounded memory growth).
- In `-mode solve -format json`, stdout receives the canonical self-verified
  certificate JSON (version `1`), which can be piped directly into
  `-mode verify -spec -`.

### Verify mode (`-mode verify`)

Accepts an untrusted certificate JSON produced by `solve` or an external tool
with fields `version`, `id`, `primes`, `cutoff_k`, `discriminants`, and
`solutions`. Every JSON object is parsed strictly:

- Recursive case-insensitive duplicate-key rejection on all objects.
- Unknown-field rejection and trailing-token rejection.
- Explicit `null` rejection on all required fields and arrays.
- Exact integer parsing (no floats; canonical non-negative decimal integers or
  decimal strings for `*big.Int` fields).

Verification fails closed on any defect, including:

- Missing, duplicated, or extra squarefree discriminants (must be the exact
  sorted $2^{|S|} - 1$ non-trivial squarefree $S$-smooth discriminants).
- Non-fundamental units (e.g. $(x_2, y_2)$ in place of $(x_1, y_1)$) or broken
  continued-fraction traces.
- Truncating `cutoff_k` or any discriminant's Lucas trace below Lehmer's bound
  $K = \max(3, (\max S + 1)/2)$.
- Invalid hit factorizations, invalid rejection witnesses (composite $< 2^{64}$,
  in-$S$, sharing a factor with $S$, or not dividing $n(n+1)$), or mismatched
  `solutions`.

## CLI flags

| Flag | Behavior |
| --- | --- |
| `-mode solve\|verify` | Operation mode. Defaults to `solve`. |
| `-spec FILE` | Required. Input JSON path, or `-` for stdin. |
| `-format json\|markdown\|lean` | Standard output format. Defaults to `json`. |
| `-emit FILE` | Atomically write the unconditional Lean 4 proof to `FILE` on completion. Parent directory must already exist. |
| `-force` | Permit atomic replacement of an existing regular, singly linked output file. Requires `-emit`. |
| `-max-bytes N` | Maximum input size in bytes (`0 < N < math.MaxInt`). Defaults to `4194304`. |

## Lean 4 emission bounds and safety

- Lean 4 emission fails closed when `|S| > 8`, when any discriminant has
  `y1 > 4096` (finite floor-square-root bracket fundamentality check), when any prime's rank
  of apparition in `pellY` exceeds `4096`, or when the gap between `cutoff_k`
  and the $p$-adic LTE exponential crossover exceeds `64`.
- Input files are opened with `O_NOFOLLOW|O_NONBLOCK` and must be regular files.
- `-emit` writes via `internal/safefile.PublishAtomic` (staged temp file,
  `fsync`, no symlink ancestors, no hard-link clobber, and input-alias rejection
  via `NoAliasPaths`/`NoAliasInfos`).
- Exit codes: `0` on success, `1` on verification failure, emission bound
  failure, or I/O error, and `2` on invalid flags or malformed JSON schema.
