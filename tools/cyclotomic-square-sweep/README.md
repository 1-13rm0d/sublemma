# cyclotomic-square-sweep

Zero-dependency Go CLI that exhaustively checks whether the cyclotomic polynomial $\Phi_d(x)$ (for any squarefree odd integer $d \ge 3$) takes a perfect-square value at any signed odd integer $x$ with $3 \le |x| < 2^k$.

It filters candidates with a modular quadratic-residue sieve over odd primes $17 \le p \le 223$ and runs an exact `math/big` integer square-root test on every surviving candidate. Exits `0` if no squares are found, and `1` if any survivor is detected (or on invalid input).

## Usage

From `tools/`:

```sh
go test -race ./cyclotomic-square-sweep
go run ./cyclotomic-square-sweep -d 15015 -k 29
```
