# spoof-opn-check

Exact arbitrary-precision (`math/big`) verifier and bounded search harness for
spoof odd perfect factorizations satisfying $\sigma_{\mathrm{spoof}}(N) = 2N$
(such as Descartes's 1638 factorization with $22021 = 19^2 \cdot 61$ and
Voight's 2003 signed factorization with $-127$).

Useful as a falsification and calibration regression suite for candidate odd
perfect number necessity lemmas: a lemma whose proof uses only pairwise
coprimality and multiplicative divisor-sum formulas (without primality or
positivity of every base) must also hold on Descartes's or Voight's spoof.

## Usage

Run from `tools/`:

```sh
# Verify the built-in Descartes (1638) and Voight (2003) fixtures:
go run ./spoof-opn-check

# Verify a custom JSON array of spoof factorizations:
go run ./spoof-opn-check -spec path/to/spoofs.json

# Search for exact k = 1 Euler spoofs (3 to 5 even-exponent odd prime bases <= 47,
# with per-prime exponent caps 6 for p <= 5, 4 for p <= 11, and 2 otherwise,
# plus solved odd cofactor q^1):
go run ./spoof-opn-check -search -out discovered_spoofs.json
```

## Verification invariants

- Uses `internal/strictjson` to reject unknown fields, duplicate or case-colliding
  keys, JSON `null` values, trailing tokens, empty arrays, and missing required
  fields (`id`, `all_positive`, `base`, `exp`, `is_prime`).
- Rejects empty IDs, empty factor lists, factor counts above 64, even bases,
  $\pm 1$ bases, nonpositive exponents, exponents above 4096, factor bit lengths
  above 65536, non-coprime base pairs, mismatched `is_prime` (positive rational
  prime; negative bases such as $-127$ require `is_prime: false`) or
  `all_positive` claims, and any failure of
  $\prod \sigma_{\mathrm{spoof}}(b_i^{e_i}) = 2 \prod b_i^{e_i}$.
- Computes the exact signed special index $t = \sigma_{\mathrm{spoof}}(m^2) / q^k$
  whenever a unique odd-exponent factor $q^k$ is present (positive for $q > 0$,
  negative for $q < 0$, e.g. $t = 819$ for Descartes and $t = -2751903$ for Voight).
