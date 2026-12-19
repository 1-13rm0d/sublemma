# Bounded circuit synthesis

Given a complete Boolean truth table or a list of promised assignments and a budget of at most `k` gates, find a backward-reading fan-in-two AND/OR/NOT circuit and print its Lean `Circuit` literal. A construction for graph edge functions handles the desk's ten-input Petersen and fourteen-input Fano benchmarks. A SAT search with counterexample-guided abstraction refinement (CEGAR) handles general truth tables. [Edge-function benchmarks](benchmarks.md)

```sh
go build -trimpath -o /tmp/circuit-synth ./tools/circuit-synth
printf '0110\n' > /tmp/xor.table
/tmp/circuit-synth -k 4 -solver "$(dirname "$(elan which lean)")/cadical" /tmp/xor.table
```

By default the input file holds one `0` or `1` per assignment, from row zero upward. Wire `i` is bit `i` of the row number, with wire zero changing fastest. ASCII whitespace is ignored. Supply a positive power of two rows, up to 1,048,576 (20 inputs). A single bit specifies a function on zero inputs. Pass `-` for stdin.

Use `-prune-reapplications` to exclude a gate that combines an earlier gate with one of that gate’s own inputs. Absorption, idempotence and complementation guarantee a circuit of minimum size can avoid these gates. The extra clauses can speed up some lower-bound searches and slow down some witness searches. The encoder drops them if required clauses need the storage. [Proof and benchmark cases](https://github.com/m66se/toolset/issues/360)

With `-examples`, each nonblank line contains an input bit string in **wire order** (wire zero first), whitespace, and one output bit. Omitted assignments are unconstrained. Rows must have the same width. Repeated identical observations are counted once and conflicting labels are rejected. Supply at most 4,096 wires, 1,048,576 distinct rows and 64 MiB of distinct input bits stored as ASCII. Each physical line must be shorter than 64 KiB before its newline, including whitespace. For example, the following command returns wire zero with no gates.

```sh
printf '10 1\n01 0\n' | /tmp/circuit-synth -examples -k 0 -
```

`-k` is required. `-max-not` optionally caps the number of `NOT` gates (defaults to `-1`, uncapped; `0` restricts to monotone `AND`/`OR` circuits, `1` allows at most one `NOT` gate, reported as `max_not=N` in stderr and `manifest.json`). `-timeout` sets the total synthesis budget and defaults to five minutes. `-solver` defaults to `cadical` on PATH. Lean toolchains also ship this executable. `-no-graph` exercises the general search even when the table is a graph edge function. Direct boundary cases apply to both input formats. The graph shortcut and bit-flip dependency bound use complete tables. Sparse examples use the input-support bound below.

| Exit | Result |
| --- | --- |
| 0 | SAT. Stdout contains the Lean circuit, and stderr records its size, discovery method, solver calls, refinement rows, and number of original rows verified. |
| 1 | UNSAT. The reported method excludes every circuit within the bound. For CEGAR, this relies on the supplied CaDiCaL executable as the decision oracle. |
| 2 | An invalid input, an output error, or an inconclusive search. Timeouts, unavailable solvers, malformed answers, and encoding resource limits report UNKNOWN. |

A missing output wire denotes false, so the empty circuit represents false. Nullary AND gives true in one gate. An input wire can be the output of an empty circuit. Every generated gate reads earlier wires. Paste the literal into the desk's original `Circuit` definition and check the exact statement there. By default the tool emits neither a Lean lower-bound proof nor an UNSAT certificate.

Pass `-cert-dir DIR` to export an opt-in UNSAT certificate bundle into `DIR` (which must not be a symlink or already contain `manifest.json`, `decisive.cnf`, or `decisive.lrat`). When CEGAR returns UNSAT, `circuit-synth` invokes CaDiCaL with `--no-binary --lrat`, retains the decisive `decisive.cnf` and `decisive.lrat` files, and writes `manifest.json` recording `outcome: "unsat_cegar"`, the gate bound, the decisive care rows in encoder order (wire zero first), CNF dimensions, SHA-256 digests, and the embedded Toolset VCS revision. When a pre-solver bound (`zero-gate` or `support`) decides UNSAT before invoking CaDiCaL, `manifest.json` records `outcome: "unsat_pre_solver"` without CNF or LRAT files. SAT and inconclusive (`UNKNOWN`) runs write no certificate artifacts. Check exported CEGAR bundles independently with `lrat-trim DIR/decisive.cnf DIR/decisive.lrat`.

## General search

1. On a complete table, count the essential input bits by flipping one bit at a time. A connected circuit with `g` binary or unary gates depends on at most `g+1` distinct inputs.
   For sparse specifications with at most 64 wires, compare up to 1,048,576 oppositely labelled row pairs. If only one bit differs, that wire is required. If exactly two differ, an input support must contain at least one endpoint. Group the remaining wires into disjoint cliques of these pairs. Each clique can omit at most one wire. The result is a lower bound on required inputs. Its gate bound can exclude a budget before invoking the solver. Each clique uses only witnessed pairs, so an incomplete scan still gives a valid bound.
2. Encode a prefix of active gates inside the full budget. Only the last active gate must produce the target. Every earlier active gate must feed a later one. Inactive slots remain available for a circuit that uses fewer gates. A single UNSAT result therefore covers all smaller sizes.
3. For a nonconstant target, a smallest circuit can omit constants, copies, duplicate gates, double negations, and all gates outside the output dependency cone. The CNF orders binary operands, represents NOT by one operand, excludes structurally identical gates, and orders adjacent gates by larger operand, smaller operand, then operation. In a lexicographically least topological ordering, swapping an independent descending pair would make the order smaller. A gate reading its immediate predecessor already has a larger operand.
4. Check input swaps on the entire specification before solving the first refinement. A swap must preserve every specified assignment and its label. For each verified class, require each wire to appear no later than the next, allowing two wires to first appear in the same gate. A lexicographically least circuit over all equivalent input renamings and gate orderings satisfies both orders. Discovery uses a bounded number of row comparisons and handles up to 64 inputs. Any unchecked swap leaves the search unrestricted.
5. Start with the first and last specified rows and a row whose label differs from the first. Ask CaDiCaL for a circuit satisfying those examples. Validate the returned assignment against every CNF clause, decode its active gates, and replay on the original truth table. Add the first disagreeing row, retaining the topology and all previous rows. Equal behavior on the current subset never excludes two distinct gates. CaDiCaL receives no known witness or solver seed.
6. Return SAT only after replay on every specified row. UNSAT on a subset excludes a solution on the full table. The solver's exit status must agree with its explicit status line. A timeout, failed check, or CNF storage limit (8,388,608 literal and clause-delimiter entries) leaves the result unknown.

## Small exact controls

```sh
go test ./tools/circuit-synth
printf '0110' | /tmp/circuit-synth -no-graph -solver "$(dirname "$(elan which lean)")/cadical" -k 3 -
printf '0110' | /tmp/circuit-synth -no-graph -solver "$(dirname "$(elan which lean)")/cadical" -k 4 -
```

XOR exhausts three gates and has a four-gate witness. The tests compare the actual CNF and refinement loop with independent raw circuit enumeration on **every** two-input table through four gates and every three-input table through two gates, plus zero- and one-input boundary cases. An independent small DPLL solver keeps these tests replayable without a system SAT solver.

## Multi-output shared synthesis (`-multi-spec`)

Pass `-multi-spec SPEC.json` (with `-k MAX`, `-solver PATH`, and `-timeout`) to synthesize one shared forward `AND`/`OR`/`NOT` tape of at most `MAX` gates with one selected output wire per target column and optional per-output care masks (for example, `L-meta-42701` shared-tape decompositions):

```json
{
  "inputs": 3,
  "constants": [false, true],
  "source_pin": "example-pin",
  "targets": [
    {"name": "out0", "values": "01100110", "care_mask": "11111111"},
    {"name": "out1", "values": "00111100", "care_mask": "10101010"}
  ]
}
```

- Wire indices `0 .. inputs-1` are the primary inputs, `inputs .. inputs+len(constants)-1` are any declared constant wires, and subsequent indices are the synthesized gates.
- Omitting `care_mask` marks all `2^inputs` rows as care rows; `0` bits in `care_mask` are don't-cares for that target column only.
- Stdout emits a JSON `MultiResult` recording `status` (`SAT`, `UNSAT`, or `UNKNOWN`), `source_pin`, `constants`, `care_row_counts`, `chosen_outputs`, the verified `circuit`, `calls`, `rows`, `vars`, `clauses`, `elapsed_ms`, and (on `UNKNOWN` failures) `failing_output`, `failing_row`, and `error`.
- Exit codes match single-output mode: `0` for `SAT` (only after independent replay of every target column on all its care rows), `1` for `UNSAT`, and `2` for invalid flags/specs, I/O errors, or `UNKNOWN` (timeout or solver error).
