# ncsos-cert

Zero-trust exact rational verifier and standalone pure Lean 4 core (`Init`-only, zero Mathlib) certificate emitter for Noncommutative Sum-of-Squares / NPA hierarchy dual certificates.

## Usage

```sh
cd tools
go run ./ncsos-cert -spec cert.json -format json -emit Proof.lean
cat cert.json | go run ./ncsos-cert -spec - -format markdown
go run ./ncsos-cert -spec cert.json -format lean > Proof.lean
```

### Flags

| Flag | Default | Description |
| --- | --- | --- |
| `-spec` | *(required)* | Path to JSON NC-SOS certificate spec (regular file), or `-` for stdin. |
| `-format` | `json` | Output format: `json`, `markdown`, or `lean`. |
| `-emit` | `""` | Optional path to write standalone Lean 4 proof (published atomically before writing stdout, only when verified). |
| `-force` | `false` | Permit replacing an existing regular, singly linked `-emit` output file (requires `-emit`). |
| `-max-bytes` | `4194304` | Maximum bytes allowed in the certificate spec (4 MiB). |

### Exit Codes

- `0`: Certificate verified over exact rationals (and Lean 4 file published atomically if `-emit` was provided).
- `1`: Certificate rejected fail-closed (`status: "rejected"`), Lean emission error, or `-emit` publication error (e.g., no-clobber without `-force`, symlink destination, or input/output aliasing).
- `2`: Usage, I/O, or strict JSON schema error (duplicate keys at any depth, unknown fields, trailing tokens, float literals, unpaired UTF-16 surrogates, invalid Lean identifiers, or symlink `-spec`).

### Statuses and Rejection Reasons

- `status`: `"verified"` or `"rejected"`.
- Rejection `reason` codes:
  - `illicit_same_party_commutation`: Declared `commute` relation between two distinct generators sharing the same non-empty `party`, or any `poly` relation referencing two or more distinct generators from the same non-empty `party` (fail-closed against direct and padded same-party commutators).
  - `negative_weight`: Negative rational weight in `squares` or `gram_blocks[].d`.
  - `gram_not_symmetric`: Optional `gram_blocks[].matrix` is not symmetric.
  - `gram_mismatch`: Optional `gram_blocks[].matrix` does not equal `L D L^T` over exact rationals.
  - `square_overflow`: Expanded Hermitian-square count exceeds `MaxSquares`.
  - `rewrite_overflow`: Rewrite witness steps exceed `MaxRewriteSteps`.
  - `poly_mismatch`: Residual polynomial after reducing modulo ONLY declared relations is nonzero (e.g., undeclared same-party commutation or infeasible refutation such as 3-MUB in `C^2`).
  - `free_algebra_check_failed`: Internal pure free `*-algebra` identity recheck failed.
  - `arithmetic_overflow`: Intermediate exact rational/integer bit length, word length, or term count exceeded caps.
  - `attainment_adjoint_mismatch`, `attainment_relation_violated`, `attainment_state_not_symmetric`, `attainment_state_not_projector`, `attainment_state_trace`, `attainment_value_mismatch`, `attainment_linear_mismatch`: Optional finite-dimensional attaining quantum strategy check failed.

## Fail-Closed Caps

| Cap | Value |
| --- | --- |
| `DefaultMaxSpecBytes` | `4194304` (4 MiB) |
| `MaxAlphabetSize` | `32` |
| `MaxWordLen` | `16` |
| `MaxPolyTerms` | `4096` |
| `MaxRelations` | `256` |
| `MaxGramBlocks` | `32` |
| `MaxGramDim` | `64` |
| `MaxSquares` | `256` |
| `MaxIdealMultipliers` | `512` |
| `MaxRewriteSteps` | `8192` |
| `MaxAttainmentDim` | `16` |
| `MaxInputDigits` | `1024` |
| `MaxBitLen` | `16384` |

## Modes

1. **`bound`** (`direction`: `"upper"` or `"lower"`): Verifies exact free `*-algebra` identity `bound * 1 - objective = sum_i w_i g_i^* g_i + sum_k l_k r_k r'_k` (for `upper`) or `objective - bound * 1 = ...` (for `lower`) modulo ONLY declared relations (`involution`, `projector`, `commute`, `anticommute`, `zero_product`, `poly`), with optional exact `LDL^T` Gram blocks and optional finite-dimensional `attainment` witness over `Q[a, b] / (a^2 - d1, b^2 - d2)`.
2. **`refutation`**: Verifies `-1 = sum_i w_i g_i^* g_i + sum_k l_k r_k r'_k` modulo ONLY declared relations, emitting a standalone pure Lean 4 proof of `False` from any `StarAlg` and positive linear functional `PosState` (`phi(1) > 0`) satisfying the bound relation hypotheses.

## Verification

```sh
SUBLEMMA_REQUIRE_LEAN_CORE=1 go test -race -count=1 -v ./ncsos-cert/...
go vet ./ncsos-cert/...
gofmt -l ncsos-cert
```
