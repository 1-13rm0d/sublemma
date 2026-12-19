# repunit-pair-sieve

Deterministic, zero-dependency Go sieve for ruling out pairs of distinct odd prime
bases $r < s$ satisfying a simultaneous repunit equality

$$L_n(r) = p = L_m(s)$$

with $r, s \equiv 1 \pmod{\ell}$, $m \equiv n \pmod{\ell}$, and large prime lengths
$n, m$ coprime to $z - 1$ for tested auxiliary primes $z$.

## Method

1. **Local $r$-adic and $s$-adic restrictions:** From $L_m(s) = L_n(r) \equiv 1 + r \pmod{r^2}$:
   - if $s \equiv 1 \pmod r$, then $m \equiv 1 \pmod r$;
   - otherwise $d = \operatorname{ord}_r(s)$ divides $m - 1$ and $s w (m - 1)/d \equiv s - 1 \pmod r$ where $w = ((s^d - 1)/r) \bmod r$ (if $w = 0$, no solution exists).
   Exchanging $r$ and $s$ restricts $n$.
2. **Auxiliary prime elimination:** For primes $z = b r + 1$ and $z = b s + 1$ with even $b \le \text{max-b}$ (and optional $\text{fallback-b}$ for survivors), the tool tests whether the possible pairs $(L_n(r) \bmod z,\, n \bmod \gcd(\ell, z-1))$ and $(L_m(s) \bmod z,\, m \bmod \gcd(\ell, z-1))$ with $\gcd(n, z-1) = \gcd(m, z-1) = 1$ are disjoint.

All modular arithmetic uses exact integer operations (`z < 2^31` is enforced so `(z-1)^2 < 2^64`).

## Build and test

From `tools/`:

```sh
go test -race ./repunit-pair-sieve
go build -o ../build/repunit-pair-sieve ./repunit-pair-sieve
```

## Example

```sh
./repunit-pair-sieve -mod 5 -max-r 1500 -max-b 34 -format json
```
