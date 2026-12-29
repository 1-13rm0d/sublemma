# premise-search

Fast, deterministic, zero-ML hybrid premise and template retriever for Lean 4 proofs (`1-13rm0d/sublemma#41`).

## Features

- **Normalized `schema_version: 1` JSONL catalogs:** Accepts one or more repeatable `--catalog <path>` inputs exported by `tools/catalog-export` (`sublemma_lemma`, `sublemma_proof`, `mathstore_own`, and `mathlib4` sidecars from `#40`), plus optional `--templates-dir` (`templates/*.md`, excluding `README.md`).
- **Hybrid BM25 + IDF-weighted Jaccard ranking:** Uses `tools/internal/leanlex` to tokenize Lean signatures and queries, combining BM25 over identifier/signature/docstring tokens with IDF-weighted Jaccard overlap over `constants_used`, configurable boost for verified `sublemma_lemma` rungs (`--sublemma-boost`), and deterministic tie-breaking (`score desc`, `origin priority`, `decl_name asc`, `module asc`, `source_path asc`, `source_sha256 asc`).
- **Mandatory `--toolchain` isolation:** Normalizes toolchains to canonical `leanprover/lean4:<tag>` and enforces strict toolchain matching for `mathlib4`, `mathstore_own`, and `sublemma_proof` entries (zero cross-toolchain Mathlib leakage), while optionally surfacing verified `sublemma_lemma` rungs tagged with `cross_toolchain: true`.
- **Hygiene & leakage-free evaluation:** Excludes `has_sorry == true`, `visibility == "private"`, and wrapper names (`--exclude-name main,solution`) at index time, and supports `--exclude-problem-id` / `--exclude-sha256` per query for leakage-free held-out Recall@5 / Recall@10 benchmarking.
- **Exact search modes** — `--scan-mode bmw` (default) finds the highest eligible BM25 score, then skips blocks that cannot reach the rounded top-K threshold. Use `--scan-mode linear` for an exhaustive comparison. Both modes support single and batch queries.
- **Index format v3** — Rebuild v1 and v2 caches with `--build-index` before using either mode. Saving and loading enforce a 768 MiB cache limit.
- **Sub-100ms scale:** Supports both batch JSONL queries (`--queries`) and prebuilt binary `.gob` index persistence (`--build-index` / `--index`).

## Compressed postings

Version 3 stores term and constant document IDs as Block-Partitioned Elias–Fano
bit streams. Term frequencies stay in posting order in a separate uint16 slice.
For n IDs below U, the low stream packs the bottom ℓ = floor(log₂(U/n)) bits
of each ID. The high stream sets bit (ID >> ℓ) + i for posting i and ends in
a zero. Empty lists have no payload.

The encoder compares the global bit count G with the sum P for M blocks of
32 postings (including any short final block). Each block subtracts its first
ID and uses the inclusive span as its universe. Its 128-bit header stores the
first and last IDs and a 64-bit payload offset. The encoder partitions only
when **G − P > 128 M**. Ties keep the global stream. Only the last word is padded.

BMW retains score bounds and origin flags for groups of 32 **documents**.
After skipping a group, its NextGEQ cursor finds the first ID at or above the
new group start by selecting the preceding zero and checking low bits.
Adjacent groups resume at the saved bit position. Linear search streams IDs
in order. Token-budget packing uses NextGEQ and Access for membership checks.
Loading validates the encoded lists and recomputes bounds before searching.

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

## Local HTTP server

From `tools/`, load a v3 index once and serve concurrent queries. Restart to
pick up a rebuilt index.

```sh
go run ./premise-search --index ../build/premise.idx --serve 127.0.0.1:8788

# In another terminal
curl http://127.0.0.1:8788/healthz
curl -H 'Content-Type: application/json' -d '{"query":"Nat.Prime","top_k":5}' http://127.0.0.1:8788/query
```

Use a loopback IP or `localhost` (including `[::1]:0` or `127.0.0.1:0`
for an assigned port). Stderr reports the bound address, index version,
document count, and scan mode. For a Unix socket, use `--serve unix:/path/to.sock`
with an unused path in a trusted private directory without symlinks.
SIGINT and SIGTERM drain requests for up to five seconds and remove the socket.

`GET /healthz` reports readiness and index metadata. `POST /query` accepts
one UTF-8 JSON object up to 1 MiB with a nonblank `query` and optional `id`.
Override server defaults with `toolchain`, positive `top_k`, `scan_mode`
(`bmw` or `linear`), and nonnegative `token_budget` (zero disables packing).
String arrays `exclude_problem_ids` and `exclude_sha256s` add to server exclusions.
Responses use the CLI's single-query JSON format. Unknown fields, duplicate
keys, and nulls return HTTP 400. Oversized bodies return HTTP 413.

## Packing premises under a token budget

Add `--top-k 100 --token-budget 512` to pack up to 512 estimated tokens
from the first 100 eligible hits. BMW and linear search both finish their
usual ranking first. The pool contains exactly the hits that the unbudgeted
query would return (at most `--top-k`, default 10). Increase `--top-k` to
consider more alternatives. Packing never refills from below the cutoff.
Results keep their retrieval scores and receive consecutive ranks in selection order.

Omitting the budget or setting it to zero keeps the original ranking.
Batch JSONL rows inherit the CLI budget unless they specify `token_budget`,
including an explicit zero to disable packing. For example,
`{"query":"Nat.Prime Nat.Coprime","top_k":50,"token_budget":256}`.
Budgets must be nonnegative integers.

Each hit costs `(len(decl_name + " : " + type_signature) + 3) / 4` using
UTF-8 byte lengths and integer division. The separator ensures a cost of
at least one. The limit applies to this estimate, excluding output formatting
and metadata. Model tokenizers may count differently.

Each distinct query term and each distinct Lean query constant is a separate
feature. Its posting list determines which hits cover it, including explicit
`constants_used` for constants. With N indexed documents and df matching
documents, a feature contributes `1 + floor(log2(N / df))` once across the
whole selection. Features with no postings contribute nothing.

Continuing modified density-greedy uses a lazy CELF heap to select the
largest uncovered weight per unit cost. It compares densities exactly with
128-bit integer cross-products, breaking ties by earlier retrieval rank
(whose final tie-break is smaller docID). It skips hits that no longer fit
and continues until no feasible hit adds coverage. The best feasible
singleton (earliest rank on ties) replaces the greedy sequence only for
strictly higher coverage. If nothing fits or adds coverage, results are empty.
CELF reproduces full-scan greedy exactly. The modified algorithm guarantees
at least `1 − 1/√e` of optimal weighted coverage within this pool and budget.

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
