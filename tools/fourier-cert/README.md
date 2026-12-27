# fourier-cert

Verify finite abelian group Fourier / Walsh-Hadamard orthogonality, Parseval
identities, convolution, coset restriction, and `F_3^n` cap-set upper bounds
using exact `Q[zeta_m]` / `Z[zeta_m]` arithmetic (`*big.Int` / `*big.Rat`, zero
`float64`), and emit unconditional standalone Lean 4 proofs.

The CLI uses Go's standard library plus `internal/safefile`
and runs offline. Emitted Lean 4 files use Lean 4 core only (no external
imports, no `native_decide`, no `#eval`, no `sorry`, no `axiom`, no `admit`).

```sh
cd tools
go build -o fourier-cert ./fourier-cert
./fourier-cert -spec cap_f3_2.json
./fourier-cert -spec cap_f3_2.json -format markdown -emit CapF3_2.lean
lean CapF3_2.lean
```

## JSON spec

Top-level fields are strictly validated: duplicate keys (case-insensitive),
unknown fields, trailing tokens, floats, `NaN`/`Inf`, `-0`, zero denominators,
and explicit `null` values on required or typed fields are rejected with exit
code `2`.

### Groups

Every group is a finite abelian group `Z/m_1Z x ... x Z/m_kZ` of order at most
`64` and exponent (cyclotomic conductor) `M = lcm(m_1, ..., m_k)` at most `32`:

- `{"kind": "cyclic", "order": N}` — `Z/NZ` (`1 <= N <= 32`).
- `{"kind": "f2_vec", "dim": n}` — `F_2^n` (`1 <= n <= 6`, `2^n <= 64`).
- `{"kind": "fp_vec", "prime": p, "dim": n}` — `F_p^n` (`p` prime `<= 31`, `1 <= n <= 6`, `p^n <= 64`).
- `{"kind": "product", "moduli": [m_1, ..., m_k]}` — general product (`1 <= k <= 6`, `prod m_i <= 64`, `lcm(m_i) <= 32`).

Group elements and characters are indexed in lexicographic order. Exact
cyclotomic values in `Q[zeta_M] = Q[x] / (Phi_M(x))` accept either a single
exact integer / `"p/q"` rational string (embedded in the constant term) or an
array of length `phi(M)` of exact integers / `"p/q"` rational strings.

### Modes

#### 1. `parseval`

Verifies character-matrix row and column orthogonality (`M * M^* = |G| * I` and
`M^* * M = |G| * I`), exact DFT `f_hat(chi) = sum_g f(g) * conj(chi(g))`,
Parseval identity `sum_chi |f_hat(chi)|^2 = |G| * sum_g |f(g)|^2`, Fourier
inversion `sum_chi f_hat(chi) * chi(g) = |G| * f(g)`, and optional
`coset_character` fiber restriction.

```json
{
  "id": "walsh-hadamard-f2-3",
  "mode": "parseval",
  "group": {"kind": "f2_vec", "dim": 3},
  "function": ["1/2", 1, -1, "3/2", 0, 2, "-1/2", 1],
  "coset_character": [1, 0, 1],
  "expected_parseval": 78
}
```

Optional fields: `theorem_name` (validated non-keyword Lean 4 identifier),
`character_matrix` (`|G| x |G|` override; rejected if orthogonality fails),
`fourier_transform`, `expected_parseval`, `coset_character`.

#### 2. `convolution`

Verifies character orthogonality, exact convolution `(f * h)(g) = sum_x f(x) * h(g - x)`,
the Convolution Theorem `widehat{(f * h)}(chi) = f_hat(chi) * h_hat(chi)`,
Parseval identity and Fourier inversion for `f * h`, and optional
`coset_character` fiber restriction on `f`.

Required fields: `id`, `mode`, `group`, `function`, `function_g`. Optional:
`theorem_name`, `character_matrix`, `expected_convolution`, `coset_character`.

#### 3. `cap_bound`

Verifies an unconditional cap-set upper bound `|A| <= claimed_bound` in `F_3^1`
or `F_3^2` via exact `Z[zeta_3]` Meshulam Parseval / line-fiber contradiction:

```json
{
  "id": "cap-set-f3-2",
  "mode": "cap_bound",
  "group": {"kind": "fp_vec", "prime": 3, "dim": 2},
  "claimed_bound": 4
}
```

For `F_3^2` (`|G| = 9`, `claimed_bound = 4`), every hypothetical cap-set size
`k in {5, 6, 7, 8, 9}` is refuted:
- `k = 5`: every parallel-line direction has fiber counts `{2, 2, 1}`, forcing
  `|f_hat(r)|^2 = 1` for all 8 non-zero characters and total weight
  `5^2 + 8 * 1 = 33 != 9 * 5 = 45`.
- `k = 6`: fiber counts `{2, 2, 2}` force `|f_hat(r)|^2 = 0` and total weight
  `6^2 + 8 * 0 = 36 != 9 * 6 = 54`.
- `k >= 7`: no triple in `{0, 1, 2}^3` sums to `k`.

A false bound such as `claimed_bound: 3` in `F_3^2` fails closed with exit code
`1`, reports that `k = 4` (`Parseval sum = 36` within `[24, 48]`) is not
refuted, attaches a verified 4-point cap counterexample `[[0,0],[0,1],[1,0],[1,1]]`,
and emits no Lean certificate.

Optional fields: `theorem_name`, `character_matrix` (must satisfy exact
orthogonality and match canonical characters), `counterexample` (explicit
distinct points in `F_3^d` checked as a cap set).

## CLI flags and exit codes

| Flag | Behavior |
| --- | --- |
| `-spec FILE` | Required. JSON spec path or `-` for stdin. |
| `-format json\|markdown\|lean` | Standard output format (default `json`). |
| `-emit FILE` | Atomically write the Lean 4 certificate on verification. Parent directory must exist. |
| `-force` | Permit atomic replacement of an existing regular, singly linked output file (requires `-emit`). |
| `-max-bytes N` | Maximum input bytes (default `4194304`; must satisfy `0 < N < math.MaxInt`). |

Input files are opened with `O_NOFOLLOW | O_NONBLOCK` and checked to be regular
files. Output files use `safefile.PublishAtomic` (`0o600`, no symlinks, no
hard-linked overwrite, no aliasing of the input file).

Exit codes:
- `0`: certificate verified (and emitted if `-emit` was given), or `-help`.
- `1`: verification rejected (e.g. broken orthogonality, failed Parseval or
  convolution check, unrefuted cap bound) or I/O error. No `-emit` file is
  written on rejection.
- `2`: invalid CLI flags or JSON schema error.
