# Edge-function benchmarks

For a simple graph, the output is true when the selected vertices contain an
edge. The tool reads the two-input rows to recover the graph. For every
nonempty assignment it removes one vertex and checks that an edge either
persists or joins that vertex to the remaining set. This checks the entire
table in one pass.

Every false row is an independent set. Take one of largest cardinality and
use its complement as a minimum vertex cover of size t. Assign each of the
m edges to one covering endpoint. At each center, OR its assigned neighbors
and AND that result with the center input. Combine all stars by OR. A star
of degree d costs d gates, so this construction costs m+t−1 in total.
This also minimizes the count among ORs of separately built stars. Circuits
with shared intermediate gates or other factorizations may be smaller.

| Full truth table | Rows | Edges | Cover size | Binary gates |
| --- | ---: | ---: | ---: | ---: |
| Petersen edge function | 1,024 | 15 | 6 | 20 |
| Fano point-line incidence | 16,384 | 21 | 7 | 27 |

The table inputs and full-row checks are in `TestDeskGraphBenchmarks`.
The Petersen test uses the ten independent inputs in the desk definition.
The historical SAT files also offered either the AND or the OR of inputs 0
and 1 as an eleventh wire. These constructions use ordinary input wires and
meet the same 20-gate budget. The Fano test uses point coordinates 0–6 and
line coordinates 7–13 with the desk's cyclic incidence convention.
[Archived Petersen generator and file hashes](https://github.com/m66se/toolset/issues/247#issuecomment-7295836494)
· [Petersen definition](https://github.com/open-goat/pequalnp-proofs/blob/3f8ca69acf92f56acf73b1070455176fd6f37f58/lean/PEqualNP/Outside/L_meta_1507.lean)
· [Fano definition](https://github.com/open-goat/pequalnp-proofs/blob/3f8ca69acf92f56acf73b1070455176fd6f37f58/lean/PEqualNP/Defs/PencilGate.lean)

With the compiled CLI pinned to two Ryzen 5 4500U cores, median end-to-end
times over 15 executions were 1.59 ms for Petersen and 3.96 ms for Fano,
including process startup, input parsing and full-row replay. Both reported
`method=graph solver_calls=0`. These timings measure the constructive route.
Use `-no-graph` to exercise the separate CEGAR solver.

## Sparse one-each control

The general side-five table 11902179 constrains 25 of the 1,024 assignments to ten wires. To generate the care rows in wire order and run both bounds from the repository root:

```sh
go build -o /tmp/circuit-synth ./tools/circuit-synth
for ((r=0;r<5;r++)); do
  for ((c=0;c<5;c++)); do
    for ((i=0;i<10;i++)); do printf '%d' "$((i==r || i==5+c))"; done
    printf ' %d\n' "$((11902179 >> (5*r+c) & 1))"
  done
done > /tmp/side-five.rows
for k in 6 7; do
  /tmp/circuit-synth -examples -solver "$(dirname "$(elan which lean)")/cadical" -k "$k" /tmp/side-five.rows
done
```

CaDiCaL 2.1.3 returned UNSAT at six gates after 12 queries with 14 distinct rows. At seven gates it produced a witness after 14 queries with 16 distinct rows. The final circuit replay checked all 25 assignments. Lean 4.36.0 separately checked the emitted literal, its seven gates, earlier-wire reads and all 25 outputs in 14.64 s with only `propext` and `Quot.sound`. A separate Lean structural proof establishes the six-gate exclusion and checks the matching upper bound. This experiment uses the care-set CEGAR method from section 2.6 of Haaswijk's thesis. [Lean proof and exact source](https://github.com/m66se/toolset/issues/338) · [Primary method](https://si2.epfl.ch/~demichel/graduates/theses/winston.pdf#page=68)

## Input support on one-each matrices

Using the 32 × 32 matrix in L-meta-89563, compare the 1,024 promised assignments at the deliberately smaller budget of 60 gates. Each row and each column of the matrix has a different signature. At least 31 wires on each side must reach the output, so at least 61 gates are necessary. At the original desk budget of 167 this particular comparison provides only a partial lower bound. [Original matrix and statement](https://data.pequalnp.com/data/lemma/L-meta-89563.eece7b323e4d.json)

| Sparse input and limit | Without sparse support at `f3e09b7` | With sparse support |
| --- | --- | --- |
| 32 × 32, 60 gates | UNKNOWN at 90.20 s, 12 solver calls, 155,632 KiB | UNSAT in 0.01 s, zero calls, 2,772 KiB |
| Mask 11902179, 4 gates | UNSAT in 0.16 s, nine calls | UNSAT in 0.01 s, zero calls |
| Mask 11902179, 6 gates | UNSAT in 2.18 s, 12 calls | UNSAT in 2.13 s, 13 calls |
| Mask 11902179, 7 gates | SAT in 4.01 s, 14 calls | SAT in 6.34 s, 15 calls |

Both runs used the production CLI, the same bundled CaDiCaL, and a 90-second limit. The five-by-five matrix has two equal rows and two equal columns. Its least possible support is six wires. The size-seven circuit on those 25 promised inputs remained satisfiable and replayed on all rows.

For an arbitrary complete one-each matrix, if the largest equal-row class has size R and the largest equal-column class has size S, its minimum support has size (rows − R) + (columns − S). All omitted row wires must represent identical rows, and all omitted column wires must represent identical columns. Omitting a largest equal class on each side attains the bound. The general sparse input format also supports other promises, for which the clique bound can be weaker.

## Ordering interchangeable primary inputs

The five-wire promise below labels each singleton zero and each pair one. Run the same CaDiCaL executable with a 150-second wall-time limit. The following single runs compare the CEGAR implementation at `f3e09b79f490` with input-symmetry ordering, on a shared Linux host. Solver calls include refinements. Times can vary with host load.

| Instance | Limit in gates | Before | With ordering |
| --- | ---: | --- | --- |
| Five-wire singleton/pair | 9 | UNKNOWN at 150.07 s, 13 calls | UNSAT in 42.08 s, 13 calls |
| Five-wire singleton/pair | 10 | SAT in 6.11 s, 13 calls | SAT in 7.89 s, 12 calls |
| Five-by-five one-each mask 11902179 | 6 | UNSAT in 1.21 s, 12 calls | UNSAT in 1.27 s, 11 calls |
| Five-by-five one-each mask 11902179 | 7 | SAT in 2.34 s, 14 calls | SAT in 1.80 s, 13 calls |

The SAT outputs replayed on all 15 and 25 specified rows respectively. The nine-gate timeout is inconclusive. These measurements show why the reduction is useful for one lower-bound search while giving mixed timings on small positive controls. The ordering follows the ordered-symmetric-variables idea described in [Haaswijk et al., section IV](https://si2.epfl.ch/demichel/publications/archive/2020/winston-exact.pdf#page=6).

```sh
awk 'BEGIN { for (i=0;i<5;i++) for (j=i;j<5;j++) { s=""; for (x=0;x<5;x++) s=s ((x==i||x==j)?"1":"0"); print s,(i!=j) } }' > five.rows
/tmp/circuit-synth -examples -no-graph -k 9 -timeout 150s five.rows
/tmp/circuit-synth -examples -no-graph -k 10 -timeout 150s five.rows
```

## Seven-gate monotone crown control

The six-selector crown control from [Issue #404](https://github.com/m66se/toolset/issues/404) (projected from `L-meta-124271` / `L-meta-80850`) constrains 16 assignments on `Fin 4 × Fin 4` one-hot-or-zero axes: row `r ∈ 0..3` sets wire `r` when `r < 3`, column `c ∈ 0..3` sets wire `3 + c` when `c < 3` (index `3` sets no bit in that half), and the output is `(869 : Nat).testBit (4 * r + c)` (active row masks `[5, 6, 3]` plus a dummy zero row and column).

It demonstrates that minimizing a rectangle or tree/formula representation does not establish the unrestricted monotone DAG gate count: gate sharing (`AND(6, 7)` and `OR(6, 7)`) realizes the table in **7** monotone gates (`[(OR,0,4), (OR,2,5), (AND,6,7), (OR,6,7), (OR,1,8), (OR,3,10), (AND,9,11)]`, output wire `12`), refuting an attempted 8-gate lower bound.

```sh
go build -trimpath -o /tmp/circuit-synth ./tools/circuit-synth
awk 'BEGIN {
  label[0]=5; label[1]=6; label[2]=3; label[3]=0;
  for (r=0;r<4;r++) for (c=0;c<4;c++) {
    for (i=0;i<3;i++) printf "%d", i==r;
    for (i=0;i<3;i++) printf "%d", i==c;
    printf " %d\n", c<3 ? int(label[r]/2^c)%2 : 0;
  }
}' > /tmp/crown6.rows
/tmp/circuit-synth -examples -no-graph -max-not 0 -k 7 -timeout 70s -solver "$(dirname "$(elan which lean)")/cadical" /tmp/crown6.rows
/tmp/circuit-synth -examples -no-graph -max-not 0 -k 6 -timeout 70s -solver "$(dirname "$(elan which lean)")/cadical" /tmp/crown6.rows
```

In native replay (`TestCrown6MonotoneControl` / `TestCrown6MonotoneControlWithCadical`), `-max-not 0 -k 7` returns SAT and replays all 16 rows (8 solver calls, 10 rows, 3.01 s), and `-max-not 0 -k 6` returns UNSAT (7 calls, 9 rows, 2.03 s). Lean 4.36.0 independently verified exact size 7 using a paired-row kernel replay (`59.60 s`, `2,074,844 KiB` peak RSS, standard axioms only). Retain the scope distinction: the larger seven-selector projection (mask `14181`, 20 samples) has a kernel-checked 10-gate witness, while its 9-gate exclusion timed out in both CEGAR (180 s) and direct DAG encodings (270 s) and remains open alongside the original 11-gate impossibility.
