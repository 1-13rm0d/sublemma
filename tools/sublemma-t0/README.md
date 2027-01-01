# sublemma-t0

Run from `tools/` with Go 1.24 or newer. The CLI makes no LLM calls.
Use trusted Lean inputs, executables and verifier endpoints. Lean can execute
code during elaboration. Lexical checks provide no sandbox.

```sh
go run ./sublemma-t0 --query 'Farkas LP infeasible'
printf 'theorem goal : 1 + 1 = 2 := by sorry\n' |
  go run ./sublemma-t0 --statement - --verify-local --out verdict.json
go run ./sublemma-t0 --statement goal.lean --lean-url http://localhost:8080
go run ./sublemma-t0 --query 'evolve-cex cap-set 2 3' --verify-local
```

## Inputs and output

Supply `--statement FILE` (`-` reads stdin, 1 MiB maximum), `--query TEXT`,
or both. File inputs for statements must be regular files without symlink
components. A query alongside a statement provides routing hints.
`--index` defaults to `index.json`. `--domain` hints at a domain.
`--min-score` must be finite and positive (default 3). `--budget` sets a
positive overall duration (default `30s`) shared by searches and verification.

Use `--verify-local` with an optional `--lean-bin PATH`, or `--lean-url URL`
for a trusted HTTP(S) base URL. A remote verifier receives the complete
candidate. Without verification, the CLI can only escalate.

By default stdout receives one JSON object. `--out FILE` atomically creates
a file with mode 0644 in an existing directory. Omit `..` components.
`--force` permits replacing a singly linked regular file with permissions
intersected with 0644. Input aliases are rejected. Invalid flags and I/O
errors exit nonzero. An escalation is a successful CLI run.

## Stages

1. `statement_audit` checks UTF-8, non-comment content, token closure and
   balanced delimiters. It extracts routing text and Lean identifiers.
2. `falsifier_prepass` selects the highest qualifying falsifier with matching
   cues for cap sets, Ramsey, Sidon or combinatorial counterexamples
   (`evolve-cex`), or spoof, OPN or divisor sums (`spoof-opn-check`).
   No match produces `skipped_no_match`.
3. `certifier_dispatch` selects at most one qualifying certifier or screen.
   Only dispatchable roles participate. Without a tool artifact, `lean_probe`
   can fill a unique public `theorem` or `lemma` ending in `:= by sorry`
   (including when preceded by proved helper definitions or lemmas), trying
   `omega`, `decide`, `bv_decide` and `grind` in order with `--verify-local`.
   With `--lean-url`, if no tool emits a candidate, the pipeline returns
   `escalate_probabilistic` without making any HTTP requests.
4. `kernel_verify` rechecks hygiene, requires an unambiguous public target
   and rejects proof holes and compiler shortcuts. Local Lean must report
   the target's axioms via `#print axioms`. Remote verification posts
   `lean_code` and `target_decl` to `/certify` and requires HTTP 200 with
   exactly `{"ok":true,"axioms":[]}` or an array containing only
   `propext`, `Classical.choice` and `Quot.sound` (2 MiB response limit).
   Local verification uses the same allowlist. Missing evidence escalates.

## Statement adapters (`--statement`)

When `--statement FILE` contains a self-contained single-target `theorem` or
`lemma` ending in `:= by sorry` (with optional `Mathlib` imports and balanced
`namespace`/`section`/`end` blocks, and no extra `axiom`, `def`, `variable`, or
`open` declarations), `sublemma-t0` can directly translate supported goal shapes
into native tool inputs:

- **`evolve-cex` (`falsifier_prepass`)**: Extracts finite combinatorial
  nonexistence parameters (`cap-set DIM TARGET`, `ramsey N S T`,
  `sidon UNIVERSE TARGET`) from canonical nonexistence goals (e.g.
  `¬ CapSetExists d k`, `∀ S : Finset (Fin d → ZMod 3), IsCapSet S → S.card < k`,
  `RamseyNumber s t ≤ n`, `¬ ∃ G : SimpleGraph (Fin n), G.CliqueFree s ∧ Gᶜ.CliqueFree t`,
  `¬ SidonSetExists u k`, `∀ S : Finset (Fin u), IsSidon S → S.card < k`),
  checks the exact `EvolveCex.Internal` parameters and requires certification
  of `EvolveCex.<thm> : ¬ (<original goal>)` for `refuted_t0`. Witnesses proving
  only `Internal.checkAll = true` leave statement queries unresolved.
- **`arith-witness` (`certifier_dispatch`)**: Parses bounded integer existential
  (`∃ n, lo ≤ n ∧ n ≤ hi ∧ P n` → `mode: "exists"`, resolving `proved_t0`) and
  bounded universal (`∀ n, lo ≤ n → n ≤ hi → P n` → `mode: "forall_refute"`,
  resolving `refuted_t0`) goals into `arith-witness` JSON with
  `target_theorem`, and verifies exact theorem-statement (or exact negation)
  equivalence before certification.
- **`farkas-cert` (`certifier_dispatch`)**: Parses small exact rational (`ℚ`/`Rat`)
  linear infeasibility (`: False`) and linear-bound (`: c·x ≤ b` / `: c·x ≥ b`)
  goals (both `Fin N → ℚ` vector form and scalar `(x y : ℚ)` form), computes
  exact `math/big.Rat` dual multipliers via bounded Simplex, verifies the emitted
  certificate against the exact extracted constraints, and wraps it in a private
  helper bridged to a single public theorem with the exact input signature before
  certification (`proved_t0`).

- **`residue-cert`** handles `orderOf (2 : ZMod 7) = 3`, polynomial
  obstructions such as `∀ x : ZMod 3, x ^ 2 ≠ 2`, and integer goals such as
  `¬ ∃ x : ℤ, x ^ 2 = -1`. Order requires a coprime base and modulus from
  2 through 10^12. Integer searches scan moduli 2 through 64 and require
  the companion `ResidueCert.intObstructed` theorem. Polynomial exponents
  must be nonnegative literals. Each modulus allows at most 100,000 tuples.
- **`finite-enum`** checks universal and universal-existential goals over
  `Fin n`, `ZMod m`, `Bool`, and integer intervals. Use
  `∀ x : ℤ, lo ≤ x ∧ x ≤ hi → ...` or membership in `Finset.Icc` or
  `Set.Icc`. Existential bounds are conjuncts. The adapter checks the
  mixed-radix encodings, predicate and witness proof structure and generates
  a Lean equivalence check for the decoded predicate. The combined product
  is limited to 100,000 decisions with 256-bit arithmetic.

Both adapters support up to 16 variables and privatize native declarations
before proving the original public signature. Negative bases of `^` must be
parenthesized, as in `(-1) ^ 2`. For a counterexample, `finite-enum` checks
the decoded tuple and every possible witness, then proves the negation of
the universally closed statement under its original name (`refuted_t0`).
If a tool fails or emits no artifact, the next matching certifier is tried in order
from `farkas-cert` through `residue-cert`, `finite-enum` and `arith-witness`.

All statement adapters fail closed: unsupported syntax, nonlinear/unbounded
systems, extra hypotheses, renamed constants, or any theorem-statement mismatch
between the emitted artifact and the input `--statement` are rejected (falling
through on unsupported syntax, or rejecting tampered/mismatched artifacts to
`escalate_probabilistic`).

## Native requests

Free text ranks tools. To execute a supported tool, install its binary on
`PATH` and give its exact name, a space and its inputs as `--query`. The
tool must win its routing stage. Index command templates are never executed.

- `evolve-cex cap-set DIM TARGET`, `evolve-cex ramsey N S T` and
  `evolve-cex sidon UNIVERSE TARGET` search with seed 42 and 500000 steps.
  These requests challenge nonexistence of a witness of the specified size.
- `abundance-tree-cert`, `arith-witness`, `chebyshev-theta-cert`,
  `farkas-cert`, `finite-enum`, `gf2-rabin-cert`, `interval-horner-cert`,
  `orbit-cert` and `residue-cert`
  accept their native JSON after the name. The adapter uses `-spec` and `-emit`.
  Mathlib imports require a suitably configured verifier.
- `spoof-opn-check` and `rect-cover-screen` take their native JSON via
  `-spec` and produce no Lean artifact. Their exit codes cannot resolve a goal.

Missing adapters, binaries or parameters leave a route unresolved. A tool
certificate answers its native request only. A separate `--statement`
prevents an unbound `--query` artifact from resolving an unrelated theorem;
only a statement adapter that verifies exact theorem-statement equivalence may
resolve `--statement`. Multi-target artifacts and unsupported declaration names
escalate.

## Verdict

`schema_version` is 1. `verdict` is `proved_t0` for a verified proof,
`refuted_t0` for a verified falsifier witness, or `escalate_probabilistic`.
`reason` explains the outcome. `matched_tools` lists names and `stages`
lists objects with `name`, `status` and optional `detail`. Both are arrays.
`wall_ms` measures pipeline elapsed milliseconds. Resolved verdicts include
`artifact_sha256`, the lowercase SHA-256 of the exact candidate before
appending the local print command, and `verified_axioms` when nonempty.
