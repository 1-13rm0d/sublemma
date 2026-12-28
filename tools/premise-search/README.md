# premise-search

Fast, deterministic, zero-ML hybrid premise and template retriever for Lean 4 proofs (`1-13rm0d/sublemma#41`).

## Features

- **Normalized `schema_version: 1` JSONL catalogs:** Accepts one or more repeatable `--catalog <path>` inputs exported by `tools/catalog-export` (`sublemma_lemma`, `sublemma_proof`, `mathstore_own`, and `mathlib4` sidecars from `#40`), plus optional `--templates-dir` (`templates/*.md`, excluding `README.md`).
- **Hybrid BM25 + IDF-weighted Jaccard ranking:** Uses `tools/internal/leanlex` to tokenize Lean signatures and queries, combining BM25 over identifier/signature/docstring tokens with IDF-weighted Jaccard overlap over `constants_used`, configurable boost for verified `sublemma_lemma` rungs (`--sublemma-boost`), and deterministic tie-breaking (`score desc`, `origin priority`, `decl_name asc`, `module asc`, `source_path asc`, `source_sha256 asc`).
- **Mandatory `--toolchain` isolation:** Normalizes toolchains to canonical `leanprover/lean4:<tag>` and enforces strict toolchain matching for `mathlib4`, `mathstore_own`, and `sublemma_proof` entries (zero cross-toolchain Mathlib leakage), while optionally surfacing verified `sublemma_lemma` rungs tagged with `cross_toolchain: true`.
- **Hygiene & leakage-free evaluation:** Excludes `has_sorry == true`, `visibility == "private"`, and wrapper names (`--exclude-name main,solution`) at index time, and supports `--exclude-problem-id` / `--exclude-sha256` per query for leakage-free held-out Recall@5 / Recall@10 benchmarking.
- **Exact search modes** — `--scan-mode bmw` (default) finds the highest eligible BM25 score, then skips blocks that cannot reach the rounded top-K threshold. Use `--scan-mode linear` for an exhaustive comparison. Both modes support single and batch queries.
- **Index format v2** — Rebuild v1 caches with `--build-index` before using either mode. The new format stores posting bounds and origin flags for blocks of 32 documents. Saving and loading enforce a 768 MiB cache limit.
- **Sub-100ms scale:** Supports both batch JSONL queries (`--queries`) and prebuilt binary `.gob` index persistence (`--build-index` / `--index`).

## Usage

```sh
# Run from tools/
# 1. Single query against one or more catalogs + templates
go run ./premise-search \
  --catalog ../build/catalog.jsonl \
  --templates-dir ../templates \
  --toolchain leanprover/lean4:v4.35.0-rc2 \
  --query "Nat.Prime p → p ^ e ∣ n * (n + 1)" \
  --top-k 10

# 2. Build a reusable binary index for sub-100ms repeated queries
go run ./premise-search \
  --catalog ../build/catalog.jsonl \
  --templates-dir ../templates \
  --build-index ../build/premise.idx

# 3. Batch JSONL query against the prebuilt index
go run ./premise-search \
  --index ../build/premise.idx \
  --toolchain leanprover/lean4:v4.33.1 \
  --queries ../build/queries.jsonl \
  --format jsonl
```

## Extracting Pinned Mathlib4 `.olean` Sidecars (`#40`)

`scripts/export_mathlib.lean.txt` is a standalone dual-toolchain (`v4.33.1` / `v4.35.0-rc2`) native Lean 4 metaprogram template (stored with a `.txt` suffix so repository `*.lean` Palomar proof-hygiene checks remain strict for proof/lemma files). It imports a pinned `Mathlib` `.olean` cache via `Lean.importModules`, skips internal/compiler-generated declarations (`Name.isInternal`, `recOn`, `casesOn`, `noConfusion`, `below`, `eq_<n>`, `match_<n>`, `proof_<n>`), filters to `Mathlib`/`Init`/`Std`/`Batteries`, and emits uncompressed `schema_version: 1` JSONL directly consumable by `premise-search --catalog`:

```sh
# Copy to a .lean scratch path, compile against the pinned toolchain, and run with LEAN_PATH pointing to .lake/*/lib/lean
cp scripts/export_mathlib.lean.txt /tmp/export_mathlib.lean
lean -c /tmp/export_mathlib.c /tmp/export_mathlib.lean
leanc -O2 /tmp/export_mathlib.c -o /tmp/export_mathlib -lleanshared
LD_LIBRARY_PATH="$(lean --print-libdir)" LEAN_PATH="$MATHLIB_LEAN_PATH" \
  /tmp/export_mathlib "leanprover/lean4:v4.33.1" mathlib-v4.33.1.jsonl 4
```
