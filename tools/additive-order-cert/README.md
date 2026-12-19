# additive-order-cert

Deterministic, zero-dependency Go checker and exact branch-and-bound enumerator for finite additive orders on subsets (Erdős Problem #1100: maximizing adjacent disjoint pairs in sorted subset-sum order).

## Commands

From the repository root:

```sh
cd tools
go run ./additive-order-cert weights -w 4,8,11,14,16
go run ./additive-order-cert amp -a 21,24,42,20,46,33,38,40,10 -eps -384044,-343245,380788,-31868,-13218,35279,-344830,19117,44981
go run ./additive-order-cert md -a 6,12,24,48,96,192,384,510,516,85,170,340 -eps 1,2,4,8,16,32,64,25600,-25600,2560,-2560,2560 -d 3
go run ./additive-order-cert pair-shift -a 1,2,4 -eps 1,2,4 -c 2
go run ./additive-order-cert cyclic -a 1,2,4 -eps 1,2,4 -m 8 -r 3
go run ./additive-order-cert binary -n 12
go run ./additive-order-cert enum -k 6 -target 22
```

- `weights`: verifies strict positivity, overflow-free addition, and distinctness of all $2^k$ subset sums, reporting exact $F(w)$ and minimum subset-sum gap.
- `amp`: verifies level-collision amplification parameters $(a, \epsilon)$ with strict distinctness of $\epsilon(T)$ on every level $\mathcal{F}_s = \{T : a(T) = s\}$, reporting $(L, C_{\mathrm{in}}, C_{\mathrm{bt}}, C, L^{1/m})$.
- `md`: verifies nested-collision amplification parameters $(a, \epsilon, d)$ with unique level extrema $L_s, R_s$ on every level $\mathcal{F}_s$ (interior ties permitted), reporting $(h, d, \mathrm{levels}, M_d, M_d^{1/h})$.
- `pair-shift`: evaluates $M_{-c}(a, \epsilon) + M_{c+1}(a, \epsilon)$ in exact `int64` arithmetic with strict overflow and unique-extrema checks.
- `cyclic`: evaluates the asymmetric cyclic modular-collision count $C_{m,r}(a, \epsilon) = \#\{0 \le u < m : R_u \cap L_{(u+r) \bmod m} = \emptyset\}$ in exact overflow-free `int64` arithmetic, requiring all achieved levels in $[0, m-1]$ with unique level extrema.
- `binary`: constructs and verifies the binary collision amplifier $a^{(n)} = (1, 2, \dots, 2^{n-1}, 2q_n, q_n)$, $\epsilon^{(n)} = (0, \dots, 0, 1, -2)$ for $n \in [1, 18]$, where $q_n = (2^n - (-1)^n)/3$, asserting $L = 2 f_{n+1} + \mathbf{1}_{n \text{ odd}}$.
- `enum`: runs exact lower-half DFS with branch-and-bound (`k` in `[2, 7]`), full `(a)-(c)` additive-order verification on every leaf, and optional even-$k$ independent-set pruning (remaining edges $\le 2 S_{\mathrm{small}} + \mathbf{1}_{\text{last small}}$).

## Tests

```sh
cd tools
go vet ./additive-order-cert/...
go test -race -v ./additive-order-cert/...
```
