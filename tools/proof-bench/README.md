# proof-bench

Build from `tools/` with `go build -o proof-bench-cli ./proof-bench` (Go 1.24,
standard library and repository packages). Use the binary for exact exit codes.

## Freeze and audit

```sh
./proof-bench-cli seal -candidates pool.jsonl,extra.json \
  -exclude-jsonl train.jsonl,val.jsonl,test.jsonl -exclude-jsonl ab_sample_25.json \
  -out-manifest suite.json -out-blocklist holdout.json
./proof-bench-cli check-leak -manifest suite.json -exclude-jsonl next-train.jsonl -json
./proof-bench-cli check-leak -targets new.json -exclude-jsonl holdout.json
```

Input flags accept repeated or comma-separated paths. Each file (up to 256 MiB)
contains a JSON object, array of objects, JSONL, or a sealed manifest.
Blank JSONL lines are skipped. Each file must supply at least one row. Include
at least one exclusion source. An example candidate follows.

```json
{"task_id":"demo:001","statement":"theorem demo_one : True","decl":"demo_one","family":"truth","module_prefix":"Demo.Logic","stratum":"easy","toolchain":"leanprover/lean4:v4.35.0-rc2","forbidden_constants":["Demo.solution"]}
```

Supply a proof-free Lean header with any required imports, optionally ending
in `:=` or `:= by`. Set `decl` to the fully qualified target if needed.
The four exact, case-sensitive comparisons use

1. `task_id` or `problem_id`.
2. Lowercase hex SHA-256 over UTF-8 `statement`, `goal_statement` or
   `statement_lean` after blanking Lean line and nested block comments,
   removing a trailing `:=` or `:= by` (with any amount of whitespace before
   `by`), trimming and joining whitespace-separated fields with one ASCII space.
   When all three fields are blank, SFT rows use the theorem or lemma header
   from `failed_code`, falling back to `repaired_code`. The header includes
   the preamble and stops before the declaration's first top-level `:=`.
3. `family`, otherwise declaration or ID with a trailing numeric variant
   such as `_2`, `-v3`, `_part4` or `_variant5` removed.
4. `module_prefix`, otherwise `module`, parent of `path`, namespace, qualified
   declaration parent, first project import or ID parent (whole ID if
   undelimited). Import inference skips `Mathlib`, `Init`, `Std`, `Batteries`,
   `Lean` and their submodules.

Declaration inference uses `decl`, `target_decl` or the first theorem/lemma.
The inference scans the header followed by SFT `failed_code` and
`repaired_code`. Supply explicit metadata consistently across sources when
inference is ambiguous. ID-only holdouts need enrichment for a four-axis
audit. Extra dataset fields are ignored.

`check-leak` exits 1 if any target matches an exclusion on any of the four
axes. Otherwise it exits 0, even when targets share a family or module.
Repeated training examples are allowed. Usage, input and I/O errors exit 2.

`check-leak -json` counts one match per target per matching axis in each
comparison. A target can contribute to both counts on the same axis.

- `blocklist_overlap` counts matches against `-exclude-jsonl` and determines
  the leak verdict.
- `intra_target_overlap` counts repeats within the combined targets in ID
  order. Three targets sharing a family contribute two family matches.
- `overlap` remains the sum of both counts and can be positive on exit 0.
- `matches` remains an array of objects with `axis`, `target` and `other`.
  The first `intra_target_overlap` entries identify the previous matching
  target as `other`. The remaining entries identify the last matching exclusion.

`seal -allow-import-prefixes Mathlib,Init,Std,Batteries,Sublemma` filters
candidates before collision checks and selection. Each statement import must
match a listed module or its dot-qualified descendant. Import modifiers are
recognized and comments and strings ignored. Prefixes are trimmed and
deduplicated. Blank list entries fail. An omitted or empty flag preserves
unfiltered sealing and omits `seal_metadata`.

Filtered manifests pin `seal_metadata` with `allow_import_prefixes`,
`excluded_disallowed_import` (candidate count) and `top_excluded_prefixes`.
Each disallowed root counts once per excluded candidate. Counts appear in
descending order with ties by root name, also summarized on stderr.

`seal` exits 1 for any collision inside the retained pool or with exclusions
before selection. Sealing takes the first `-size` tasks in ID order
(default 350, range 300–400), then selects `-canary-size` IDs (default 24)
round-robin across sorted strata (`stratum`, then `tier`, then `default`).
For fixtures, `-allow-small` permits fewer than 300 and clips omitted sizes
to available counts.

Each manifest task needs a nonblank `task_id`, `family` and `module_prefix`.
The manifest contains ordered `tasks` with resolved metadata and
`statement_sha256`, a `canary` ID array, and `sha256` over compact Go JSON
of the typed manifest with the pin omitted. Keep the pin independently
for provenance. The optional blocklist is a JSON array with `problem_id`,
`statement_sha256`, `family` and `module_prefix` per entry. Use it with
`mathstore export-sft --exclude-holdout holdout.json` for ID exclusions and
audit the exported files here for all four axes.

## Run

```sh
./proof-bench-cli run -manifest suite.json -canary-only -dry-run
./proof-bench-cli run -manifest suite.json -canary-only \
  -endpoint https://inference.example/v1 -model lean-repair -api-key-env MODEL_KEY \
  -lean-url http://127.0.0.1:8080 -out-attempts attempts.jsonl
./proof-bench-cli score -attempts attempts.jsonl -json
```

Dry runs print counts without requests or writes. Live runs accept HTTPS or
loopback HTTP, refuse redirects, and send the optional bearer token only to
inference. POST `/v1/chat/completions` receives only `model`, `messages`,
`temperature`, and `max_tokens`. Return one choice with `message.content`
containing the bare proof body. Missing or null content stops the run.
An empty or whitespace-only string records `empty_completion`. Defaults are `-shots 4`,
`-temp-schedule 0.0,0.6,0.85,1.0` (repeat the last temperature),
`-max-tokens 512` and per-request `-timeout 60s`.

A nonempty completion applied to the header counts as apply. With a Lean
worker, POST `lean_code`, `target_decl` and any specified `toolchain` and
`forbidden_constants` to `/check`, then `/certify` after a clean check.
Both return boolean `ok`. Certification requires an `axioms` array.
An HTTP 422 from `/certify` with `ok: false` and a string array of `axioms`
records `certify_ok: false` and normally `error_class: "certify"` and continues the run.
For either failed phase, missing `.olean` object files or unknown module
prefixes in worker errors, stderr or diagnostics set `error_class` to
`infra_env_missing_olean`. Both check and certification are recorded false,
even when the environment failure occurs during certification.
Other non-200 responses and malformed verdicts stop the run.
The runner checks `constants_used` against each forbidden name. An exact match
or a dot-qualified descendant counts as a leak, as does an explicit
`forbidden_constants_ok: false`. A rejection in either phase prevents
certification even if other evidence conflicts. For restricted tasks, at
least one phase must supply a boolean flag or a `constants_used` array
(which may be empty). If both omit evidence, the attempt counts as a
forbidden constant leak and cannot certify. Without a
worker both check and certification remain false. Each run appends validated
rows to a new private file and prints a summary. Request errors stop the run,
preserving prior rows. Use a fresh path for each run.

## Score and energy

Each JSONL object requires nonblank strings `task_id`, `toolchain`, `tier`,
integer `shot_idx` starting at 1, booleans `apply_ok`, `check_ok`, `certify_ok`,
`forbidden_constants_ok`, a non-null string array `axioms`, nonnegative
integers `wall_ms`, `prompt_tokens`, `completion_tokens` and finite nonnegative
numbers `gpu_energy_wh`, `cpu_energy_wh`, `api_cost_usd`. Optional fields are
nonnegative finite `certify_energy_wh` (default 0), lowercase hex
`candidate_sha256`, and strings `model`, `error_class`, `error_message`, `timestamp`.
Unknown fields, nulls, duplicate task/shot pairs and inconsistent verdicts
fail validation. Check requires apply. Certification requires check, clean
constants and only `propext`, `Classical.choice`, `Quot.sound`.

`tasks_total` counts distinct attempted tasks, or **all** tasks with `score -manifest`
(unknown IDs fail). Omit the full manifest for a canary-only denominator.
The scorer accepts the environment class or raw Lean diagnostics in
`error_class` or `error_message`. `infra_env_missing_olean_attempts` counts
matching rows. `infra_env_missing_olean` counts tasks with such a row and
no certification. Subtracting these tasks gives `valid_evaluated_tasks`,
the denominator for apply and pass rates. Only attempts from those valid
tasks contribute to leaks, duplicate rate and energy. A certified task
retains all its attempts. With no valid tasks, rates and total Wh are zero
and energy ratios are null.

Apply@1 uses shot 1. Pass@1, pass@4 and pass@any use certification by
that shot limit. Leak counts are per attempt. Duplicate rate counts repeated
candidate hashes within each task divided by all hashed attempts.

The runner estimates Wh from elapsed HTTP time times `-gpu-watts 72` for
generation and `-cpu-watts 35` separately for checking and certification.
Network latency is included. Missing token usage and unpriced API cost record
zero. A missing or blank toolchain is recorded as `unspecified` and omitted
from worker requests.

For each phase, sum Wh over included attempts, multiply by 3600 and divide
by `valid_evaluated_tasks` to get mean joules per task. With p = pass@any,

```text
Wh/proof = [(E_GPU + E_check)/p + E_certify]/3600
observed Wh/certified proof = total Wh / certified tasks
Certified Proofs / Wh = certified tasks / total Wh
```

Total Wh includes all three phases. Undefined energy ratios serialize as
JSON null. Use `-json` for compact output.

## Exact budget and energy analysis

`stop` and `telemetry` accept a single JSON object per file (up to 256 MiB).
Use `-` for stdin at most once. Keys are case sensitive. Unknown or duplicate
keys, nulls and trailing data fail with exit 2. Rational inputs accept JSON
numbers or quoted signed decimal integers, fractions with positive integer
denominators, and decimals with optional exponent (digits on both sides
of a decimal point, up to four exponent digits and 1024 characters overall).
Rational results are reduced strings. Counts and budgets are JSON integers.

### D4 stopping

```sh
./proof-bench-cli stop -in - <<'JSON'
{"points":[
  {"budget_b":1,"solves_s":1,"cost_wh":1},
  {"budget_b":2,"solves_s":1,"cost_wh":2},
  {"budget_b":4,"solves_s":7,"cost_wh":3}
],"shadow_yield":"5/2"}
JSON
```

Supply at least one point. Positive integer budgets B and positive costs C
must each strictly increase. Solves S must be nonnegative. The optional
`shadow_yield` must be positive. Input defaults to stdin.

`best_yield_b` is the earliest budget maximizing S/C. Each entry in `steps`
covers one adjacent pair from B to the next budget. Its `marginal_yield`
is ΔS/ΔC and `improves_yield` means ΔS C > S ΔC at B. `monotone_hazard`
means these successive marginal yields never increase.

From each supplied budget B, `gittins_index` is the largest slope
(S′−S)/(C′−C) to any later point. The `threshold` is the supplied shadow
yield or S/C at B. Only strict improvement over the threshold sets
`continue`. The first failure gives `gittins_stop_b`, defaulting to the
last budget. In the example the first marginal yield is zero but the
index is 3, so continuing through the plateau is worthwhile.

### Synchronized node energy

```sh
./proof-bench-cli telemetry -trace treatment.json [-baseline baseline.json] [-json]
```

Each trace contains synchronized RAPL CPU and NVML GPU readings over
one shared interval and an array of theorem outcomes. For example,

```json
{"samples":[
  {"ts_ms":0,"rapl_cpu_watts":30,"nvml_gpu_watts":120,"phase":"generate","task_id":"a","wave_id":"w1"},
  {"ts_ms":60000,"rapl_cpu_watts":10,"nvml_gpu_watts":80,"phase":"check"}
],"outcomes":[{"task_id":"a","certified":true,"attempts":2,"first_win_ms":59000,"in_flight_after_win_ms":1000}]}
```

Require at least two strictly increasing nonnegative int64 timestamps
and nonnegative watts for both devices. Sample `wave_id` and `task_id`
are optional strings. Nonempty task tags must match outcomes. Each outcome
requires a unique nonblank string `task_id`, boolean `certified` and
nonnegative integer `attempts`. Optional timing fields shown above are
nonnegative int64 milliseconds. Optional `theorem_wh` is nonnegative.

For each device the trapezoidal contribution in Wh is
(P_start + P_end) × Δms / 7,200,000. The starting sample owns the
interval's phase and task. The example uses 2 Wh. The report includes
`wall_ms`, `cpu_wh`, `gpu_wh` and `total_wh` overall and under `phases`
for generate, check, certify, reject_retry and queue_idle. Node totals
include untagged intervals. Outcomes give `tasks_total` and
`certified_tasks`. Both `certified_proofs_per_wh` and
`wh_per_certified_proof` return null for a zero denominator.
Use `-json` for compact output.

A baseline requires identical task sets. The treatment report gains a
`paired` object with `discordant_gained`, `discordant_lost`,
`certified_delta` and `mcnemar_p` (twice the smaller fair-binomial tail,
capped at one). Its `certified_proofs_per_wh` compares baseline and
treatment, reporting treatment minus baseline and that delta as a
percentage of baseline. Undefined ratios and dependent values are null.

Explicit theorem Wh takes precedence over the sum of tagged intervals.
Only complete, nonempty pairs produce `paired_wh`. It reports mean and
median treatment-minus-baseline Wh and counts of improved (negative),
worsened (positive) and tied differences. The 95% paired percentile
interval `mean_delta_wh_ci95` uses 2,000 resampled means, each drawing
the original task count with replacement from sorted paired differences
using Go PCG seeds (202, 1). Endpoints are nearest ranks 50 and 1950
(one-based). All calculations use exact arithmetic.
