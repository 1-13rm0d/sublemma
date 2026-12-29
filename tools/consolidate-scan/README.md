# consolidate-scan

Rank possible Lean helper extractions across problems. Matches that include a
library declaration get their own shortlist so intentional standalone copies
can be reviewed separately. Similarity is lexical and can produce false
positives. Check the cited declarations and toolchains before extracting code.

File publication requires Linux with procfs on Go 1.24, or a supported Unix platform on Go 1.25+.

Run from `tools/` with Go 1.24 or newer. The scanner uses the standard library
and the repository's Lean lexer and safe file helpers. It reads only catalog
data, never follows source locations, and invokes no external programs.

```sh
go run ./catalog-export --repo-root .. | go run ./consolidate-scan
go run ./consolidate-scan --in catalog.jsonl --format json --top 5 --min-sim 0.6
go run ./consolidate-scan --in catalog.jsonl --out-md shortlist.md --out-json shortlist.json --summary
```

| Flag | Behavior |
|---|---|
| `--in` | Catalog-export v1 JSONL, default `-` for stdin. File inputs must be regular with no symlink components. |
| `--top` | Positive maximum per section, default 10. |
| `--c-hdr` | Fixed header and import cost per promoted lemma, default 4 lines. |
| `--c-call` | Replacement cost per member, default 1 line. |
| `--min-mdl-gain` | Minimum net gain in lines, default 1. Set to 0 to include ties. |
| `--gamma` | Alias for `--min-mdl-gain`. If given together, the values must agree. |
| `--exclude-name <csv>` | Replaces the default `main,solution` list. Use `--exclude-name ""` to disable name filtering. Surrounding whitespace is trimmed and duplicates are ignored. Empty items, dots and internal whitespace are errors. |
| `--min-sim` | Finite threshold in (0, 1], default 0.45. |
| `--scan-mode` | `auto` (default) scans all pairs below 256 eligible rows and uses `lsh` from 256 onward. Use `exact` for all pairs at any size or `lsh` to request indexing at any size. |
| `--format` | Stdout format, `markdown` (default) or `json`. |
| `--out-md`, `--out-json` | Write one or both formats to files, suppressing stdout. Use existing directories and no parent traversal. |
| `--force` | Allow replacement of regular single-link files. Default is no-clobber. |
| `--summary` | Emit compact JSON counts for total, eligible and excluded entries to stderr. |

LSH uses deterministic MinHash bands for tokens and constants, plus exact
name and normalized signature lookups. Every candidate must pass the same
exact similarity threshold. LSH can miss matches and change later greedy
clusters. Both indexed modes fall back to exact scanning when the threshold
is too low for the bounded band search (including all values below 0.25).

Limits are 256 MiB total, 32 MiB per line and 500,000 rows. Each line must
contain one object with version 1, a nonblank declaration name and a known
origin. Unknown or duplicate fields, nulls, wrong types and negative line
metadata fail the run. Omitted optional data uses Go zero values.

Use stable, trusted directories during the run. Input and output paths must
be distinct, including hard links. Publication is atomic per file. If the
second write fails, the first can remain published. Files use 0644 or 0600
when **any** input row comes from Mathstore, including excluded rows.
Replacement intersects that mode with existing permissions and refuses an
empty intersection. Protect redirected stdout separately.

## How to read the ranking

All visibilities of lemmas, theorems, defs and abbrevs qualify. The scanner
excludes sorry declarations, Challenge.lean and unverified Mathstore genuine
disproofs. It also matches `--exclude-name` case-sensitively against the
part after the last dot, or the entire name if unqualified. By default this
excludes `main`, `Foo.main`, `solution` and `Foo.solution`, for example.
Proof roots are `proofs/<slug>`.
Library roots use module then source path. Mathstore uses problem ID, module,
then the source path before #. Missing roots cannot seed or join a match.

1. Tokenize signatures with leanlex, dropping comments. Rename undotted
   lowercase identifiers in first-use order, preserving common keywords,
   dotted names, capitals, symbols and delimiters. This approximates binding
   without elaboration. Keep dotted or capitalized constants separately.
2. Average the two token-set Jaccard scores equally. Empty sets contribute
   zero. Exact normalized signatures with over five distinct tokens score 1.
   For matching nonempty short names other than `aux`, add 0.22 (cap 1)
   if signature similarity reaches 0.3 or constants overlap. Without such
   a name match, quarter the signature contribution when either signature
   has at most five distinct tokens.
3. Sort by origin, module, path, start line and declaration name, resolving
   ties by features and member metadata. Reserve same-name groups first,
   then scan remaining declarations. Every member must meet the threshold
   against the seed and come from a different root than the seed. Each
   declaration is used at most once. Worst-case comparisons are quadratic.
4. Score each group with at least two members using two-part minimum
   description length (MDL). For `k` members totaling `T` lines, assume the
   shortest body of `m` lines can replace every member. Pay for that body
   and its header once, then charge one call per original site, including
   the shortest member's site. The net gain is
   `mdl_score = T - m - c_hdr - k * c_call`. Promote when
   `mdl_score >= min_mdl_gain`. Rank each section by descending gain,
   distinct roots (`reuse_count`) and gross savings (`est_lines_saved = T - m`),
   then ascending cluster ID. Apply `--top` separately to each section.
5. Recommend `tools/` if a majority are definitions, abbrevs or computational
   (decision primitives or at least two finite markers such as Fin, Bool and
   Finset.univ). Otherwise recommend `templates/` for an average of at least
   40 lines and `lemmas/` for smaller groups.

Two three-line helpers save three gross lines but cost six lines in overhead
at the defaults. Rejecting the pair prevents three lines of bloat. All MDL
options must be nonnegative integers. Arithmetic overflow fails the scan.

## JSON schema v1

The object contains `schema_version`, `total_entries_read`, `eligible_entries`,
`excluded_entries`, `min_similarity`, `top_limit`, and two ranked arrays,
`new_candidates` and `already_in_lemmas_matches`. Empty arrays serialize as
`[]`.

The report records `c_hdr`, `c_call` and `min_mdl_gain`. Across both sections,
before truncation, `rejected_bloat_clusters` counts negative gains and
`prevented_bloat_lines` sums their absolute values. `rejected_tie_clusters`
counts rejected zero gains and `rejected_below_threshold_clusters` counts
positive gains below the minimum. Singletons contribute to none of these counts.

Each cluster has `rank`, `cluster_id` (canonical seed position),
`pattern_summary`, `already_in_lemmas`, `reuse_count`, `est_lines_saved`,
`mdl_score`, `proposed_dest`, `dest_rationale`, sorted distinct nonempty
`lean_toolchains`, `toolchain_mismatch` (multiple known versions),
`shared_constants` (sorted intersection), the seed's `normalized_signature`,
`avg_similarity` (mean seed-to-peer score), and `members`.

Members carry `decl_name`, `decl_kind`, `visibility`, `origin`, `problem_root`,
`source_path`, `start_line`, `end_line`, `line_count`, `lean_toolchain` and
`axioms_verified`.
