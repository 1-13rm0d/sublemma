# certkern

Native Go port of the `GenB-zk` search-certificate kernel (`okU`, `chkT`, `chkG`, `subT`, `pOk`, `cvT`, `laC`, structural invariants, and deterministic `BuildRows`) used by `PEqualNP.Outside` 10-vertex `C4`-free monotone circuit lower-bound proofs.

## Usage

Import `github.com/1-13rm0d/sublemma/tools/certkern` to load and replay certificates in Go. Run the following from `tools/`.

```sh
# Self-contained unit & fail-closed tests
go test -race -count=1 -v ./certkern

# Optional full live-corpus replay against a merged GenB-zk Lean proof
PNP_GENB_REPLAY_FILE=/path/to/L_meta_136408.lean go test -count=1 -v -run TestEnvCorpusReplay ./certkern

# Optional exemplar check: kernel template identity across 136408/136410/136400,
# byte-for-byte re-emission, and hex-mode zk0..zk9 Go replay
PNP_GENB_EXEMPLAR_DIR=/path/to/pequalnp-proofs/lean/PEqualNP/Outside go test -count=1 -v -run TestEnvExemplarTemplate ./certkern
```

Default tests are self-contained (graph 136342 with synthetic free rows and a synthetic kernel-shaped template). They need no `pequalnp-proofs` checkout.

## Generator and emitter

- `gen.go`: mixed-literal (`3^10`) restriction helpers (`ValidZ`, `Refines`, `AllMixed`, `OneStep`).
  - A fail-closed TSV bound `Table` (`Z L secs h1,h2,...`; malformed, out-of-range, conflicting, or dangling-hint rows are errors).
  - `RankHints`, `Prove`, and `BuildLevels`: a bottom-up table with ranked one-step hints, capped per row.
  - `ProveTarget`: proves one row (Z, L) with K = L−1, groups cheap `t`s into `tt`, and splits heavy `t`s into `mFull` H-mask partitions. Pieces are sized by deterministic node counts, and every piece is re-run and must be `false`, with `cvT` checked.
  - `ValidatePlan` and `AssembleSpec`: the minimal hint closure plus chunking.
  - `SelectFree64`, `SelectSpecialZs`, and `AutoPlan`: deterministic 64-row free-input selection (`low-weight` default, `edge-diverse`, `uniform`, `ascending`) and end-to-end 1-call `Z=0, L=17` root planning (`free64` + table build + 1-literal special-row selection/proving + root `tt`/`mFull` splitting + minimal-hint `Spec` assembly). Controlled root benchmark (`Z=0, L=15`, no hints): `low-weight` tied for fewest nodes on both `L_meta_136408` (`11,403` vs `11,459` merged exemplar, `-0.49%`; `11,425` `edge-diverse`, `11,456–11,459` `uniform`) and `L_meta_136342` (`13,635` vs `13,663` `uniform`, `-0.20%`; `13,657` `edge-diverse`).
  - Every search accepts a node budget (`K.Bounded`). Budget exhaustion is `ErrBudgetExhausted`, and a refuted bound is `ErrNotProvable`.
- `emit.go`: `MakeTemplate` extracts the fixed kernel from any merged exemplar at run time. Supply a local exemplar from `pequalnp-proofs`.
  - `ValidateSpec` checks Lean-identifier units, 13 distinct edges, 64 distinct true free rows, bounded chunk/row/hint/mask ranges, and `ph ∈ {0,1}`.
  - `Emit` renders the payload, and `SpecFromCert` extracts it.
  - `CheckEmitted` enforces ≤ 512 KiB, `import PEqualNP.Defs` only, no `sorry`/`axiom`/`native_decide`/`#eval`/`#print`, and namespace discipline.
