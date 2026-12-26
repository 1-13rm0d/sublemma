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
   `omega`, `decide`, `bv_decide` and `grind` in order. Against `--lean-url`,
   each probe first pre-screens via `POST /check` and only invokes strict
   isolated `POST /certify` when `/check` reports `{"ok":true}` (falling back
   fail-closed to `/certify` if `/check` returns HTTP 404/405/501).
4. `kernel_verify` rechecks hygiene, requires an unambiguous public target
   and rejects proof holes and compiler shortcuts. Local Lean must report
   the target's axioms via `#print axioms`. Remote verification posts
   `lean_code` and `target_decl` to `/certify` and requires HTTP 200 with
   exactly `{"ok":true,"axioms":[]}` or an array containing only
   `propext`, `Classical.choice` and `Quot.sound` (2 MiB response limit).
   Local verification uses the same allowlist. Missing evidence escalates.

## Native requests

Free text ranks tools. To execute a supported tool, install its binary on
`PATH` and give its exact name, a space and its inputs as `--query`. The
tool must win its routing stage. Index command templates are never executed.

- `evolve-cex cap-set DIM TARGET`, `evolve-cex ramsey N S T` and
  `evolve-cex sidon UNIVERSE TARGET` search with seed 42 and 500000 steps.
  These requests challenge nonexistence of a witness of the specified size.
- `abundance-tree-cert`, `arith-witness`, `chebyshev-theta-cert`,
  `farkas-cert`, `gf2-rabin-cert` and `orbit-cert` accept their native JSON
  after the name. The adapter uses `-spec` and `-emit`. Mathlib imports
  require a suitably configured verifier.
- `spoof-opn-check` and `rect-cover-screen` take their native JSON via
  `-spec` and produce no Lean artifact. Their exit codes cannot resolve a goal.

Missing adapters, binaries or parameters leave a route unresolved. A tool
certificate answers its native request only. A separate `--statement`
prevents such an artifact from resolving an unrelated theorem. Multi-target
artifacts and unsupported declaration names escalate.

## Verdict

`schema_version` is 1. `verdict` is `proved_t0` for a verified proof,
`refuted_t0` for a verified falsifier witness, or `escalate_probabilistic`.
`reason` explains the outcome. `matched_tools` lists names and `stages`
lists objects with `name`, `status` and optional `detail`. Both are arrays.
`wall_ms` measures pipeline elapsed milliseconds. Resolved verdicts include
`artifact_sha256`, the lowercase SHA-256 of the exact candidate before
appending the local print command, and `verified_axioms` when nonempty.
