# catalog-export

Read-only normalized JSONL declaration catalog exporter for `sublemma/lemmas/`,
`sublemma/proofs/`, and `mathstore.db` (Phase 1 / `#31`).

## Purpose

The Go CLI uses `internal/leanlex` and `internal/safefile`. Only database
exports require Python 3 with the standard-library `sqlite3` module. Use
`--python` to select a trusted interpreter (default `python3`).

### SQLite modes

Use a stable, checkpointed snapshot by default. The exporter opens the encoded
path with `file:<path>?mode=ro&immutable=1` and `PRAGMA query_only = ON`.
SQLite takes no database locks and writes no sidecars in this mode. A nonempty
`-wal` or `-journal`, or a `-shm` alongside a `-wal`, blocks the read. Keep
the snapshot unchanged during export. A preflight check cannot detect future writes.

For a live database, `--allow-live-db` selects `mode=ro` and the same query-only
pragma. Ordinary reader locks and WAL shared-memory activity are possible.
SQLite may require write access to the directory or existing sidecars.

The extractor accepts a 64-digit hexadecimal artifact `sha256` and normalizes
it to lowercase. `comparator_ready` must be SQL NULL or integer 0 or 1.
`axioms_json` must be a JSON array of nonblank strings. SQL NULL and empty
text mean an empty array. Malformed metadata aborts the export. The subprocess
has a 120-second deadline, a 32 MiB scanner limit per row, a 256 MiB total
stdout limit, a 100,000-row limit and 64 KiB of captured diagnostics.

### Paths and publication

Explicit relative paths resolve from the working directory. `--repo-root`
defaults to `.` and supplies default `lemmas/` and `proofs/` directories,
a fallback toolchain and the base for source paths. Pass an empty root to
disable these defaults. At least one enabled source is required. Symlinks
in input or output paths are refused. Use stable, trusted directories.

Entries are sorted in memory. Standard output streams one record at a time.
File output uses the byte-slice API of `safefile.PublishAtomic`, with a 256 MiB
encoded catalog limit and an existing destination directory. New files use
`0600` with a database input and `0644` otherwise. Existing files are refused
unless `--force` is set. Replacement intersects the existing permissions with
the default and fails if no bits remain. Even with `--force`, output cannot
alias the database, its WAL, SHM or journal paths, discovered Lean sources or
toolchain files. Keep the destination directory under exclusive control during publication.

## Usage

Run from `tools/` after creating `../build/` for the file examples.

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
- `type_signature` (`string`): lexical header before the body or equation clauses, with comments removed and whitespace normalized between tokens
- `constants_used` (`[]string`): sorted lexical identifiers, filtering known keywords, common tactics, typed declaration binders and self references
- `imports` (`[]string`): sorted, deduplicated file imports
- `line_count`, `start_line`, `end_line` (`int`): 1-indexed physical line span
- `lean_toolchain` (`string`): nearest `lean-toolchain` value or `artifacts.toolchain`
- `axioms` (`[]string`): sorted axiom list (populated from `mathstore.db` `artifacts.axioms_json`; `[]` when unverified source-only)
- `axioms_verified` (`bool`): `true` only when backed by a verified `mathstore.db` artifact (`comparator_ready = 1`)
- `has_sorry` (`bool`): `true` if `sorry`, `admit`, or `sorryAx` appears in the declaration tokens
- `source_path` (`string`): repo-relative POSIX path when possible, otherwise the supplied tree path, or `mathstore:<problem_id>#<sha256[:12]>`
- `source_sha256` (`string`): SHA-256 hex digest of the source file or artifact
- `docstring`, `problem_id`, `artifact_kind` (`string`, optional): omitted when empty

Parsing is lexical. Custom syntax, unusual layout, shadowing and nested term
syntax can affect discovery and signature boundaries. `constants_used` may
include local names or miss names matching filtered tokens. It does not resolve
imports, implicit arguments or elaborated dependencies.

A nonblank database snippet with no recognized declarations produces a single
`artifact` record with lexical imports and sorry detection, empty signature and
constants, and `axioms_verified=false` regardless of comparator status. A partially
recognized snippet emits only the recognized declarations. Blank snippets emit no records.

## Tests

```sh
go test -race -v ./catalog-export
```
