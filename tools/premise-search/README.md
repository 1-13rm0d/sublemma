# premise-search

Fast, deterministic, zero-ML hybrid premise and template retriever for Lean 4 proofs (`1-13rm0d/sublemma#41`).

## Features

- **Normalized `schema_version: 1` JSONL catalogs:** Accepts one or more repeatable `--catalog <path>` inputs exported by `tools/catalog-export` (`sublemma_lemma`, `sublemma_proof`, `mathstore_own`, and future `mathlib4` sidecars from `#40`), plus optional `--templates-dir` (`templates/*.md`, excluding `README.md`).
- **Hybrid BM25 + IDF-weighted Jaccard ranking:** Uses `tools/internal/leanlex` to tokenize Lean signatures and queries, combining BM25 over identifier/signature/docstring tokens with IDF-weighted Jaccard overlap over `constants_used`, configurable boost for verified `sublemma_lemma` rungs (`--sublemma-boost`), and deterministic tie-breaking (`score desc`, `origin priority`, `decl_name asc`, `module asc`, `source_path asc`, `source_sha256 asc`).
- **Mandatory `--toolchain` isolation:** Normalizes toolchains to canonical `leanprover/lean4:<tag>` and enforces strict toolchain matching for `mathlib4`, `mathstore_own`, and `sublemma_proof` entries (zero cross-toolchain Mathlib leakage), while optionally surfacing verified `sublemma_lemma` rungs tagged with `cross_toolchain: true`.
- **Hygiene & leakage-free evaluation:** Excludes `has_sorry == true`, `visibility == "private"`, and wrapper names (`--exclude-name main,solution`) at index time, and supports `--exclude-problem-id` / `--exclude-sha256` per query for leakage-free held-out Recall@5 / Recall@10 benchmarking.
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
