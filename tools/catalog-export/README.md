# catalog-export

Read-only normalized JSONL declaration catalog exporter for `sublemma/lemmas/`,
`sublemma/proofs/`, and `mathstore.db` (Phase 1 / `#31`).

## Purpose

Unblocks both **Sleep Consolidation** (`consolidate-scan`, `#33`) and **v1 hybrid
premise retrieval** (`#41`) with one deterministic, zero-dependency Go 1.24 CLI
built on `internal/leanlex` and `internal/safefile`.

When `--mathstore-db` is supplied, the SQLite database is opened strictly
read-only (`file:<path>?mode=ro` + `PRAGMA query_only = ON`) via Python 3's
stdlib `sqlite3` module—never mutating, locking for write, or auto-creating the
database.

## Usage

Run from `tools/`:

```sh
# Export sublemma lemmas and standalone proofs to stdout
go run ./catalog-export --repo-root .. --summary

# Export lemmas only to an atomic JSONL file
go run ./catalog-export --repo-root .. --include-proofs=false --out ../build/lemmas-catalog.jsonl --summary

# Export sublemma lemmas + proofs + read-only mathstore.db
go run ./catalog-export --repo-root .. --mathstore-db /path/to/mathstore.db --out ../build/catalog.jsonl --summary

# Export only mathstore.db
go run ./catalog-export --repo-root "" --include-proofs=false --mathstore-db /path/to/mathstore.db --out ../build/mathstore-catalog.jsonl
```

## JSONL Schema (`schema_version: 1`)

Each line is one normalized Lean 4 declaration sorted deterministically by
`(origin, module, source_path, start_line, decl_name, decl_kind, source_sha256)`:

- `schema_version` (`int`): `1`
- `decl_name` (`string`): fully qualified Lean declaration name (resolving active `namespace` scopes and `_root_.`)
- `decl_kind` (`string`): `lemma`, `theorem`, `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`, `axiom`, `opaque`, or `artifact`
- `visibility` (`string`): `public`, `private`, or `protected`
- `module` (`string`): module name derived from source path or `problem_id`
- `origin` (`string`): `sublemma_lemma`, `sublemma_proof`, or `mathstore_own`
- `type_signature` (`string`): comment-stripped, single-line normalized header before `:=` / `where` / `|`
- `constants_used` (`[]string`): sorted, deduplicated referenced Lean identifiers (excluding keywords, common tactics, signature binder vars, and self)
- `imports` (`[]string`): sorted, deduplicated file imports
- `line_count`, `start_line`, `end_line` (`int`): 1-indexed physical line span
- `lean_toolchain` (`string`): nearest `lean-toolchain` value or `artifacts.toolchain`
- `axioms` (`[]string`): sorted axiom list (populated from `mathstore.db` `artifacts.axioms_json`; `[]` when unverified source-only)
- `axioms_verified` (`bool`): `true` only when backed by a verified `mathstore.db` artifact (`comparator_ready = 1`)
- `has_sorry` (`bool`): `true` if `sorry`, `admit`, or `sorryAx` appears in the declaration tokens
- `source_path` (`string`): repo-relative POSIX path or `mathstore:<problem_id>#<sha256[:12]>`
- `source_sha256` (`string`): SHA-256 hex digest of the source file or artifact
- `docstring`, `problem_id`, `artifact_kind` (`string`, optional): omitted when empty

## Tests

```sh
go test -race -v ./catalog-export
```
