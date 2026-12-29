# Sublemma Agent Build Plan & Roadmap

This document is the master build plan for turning **Sublemma** into a **deterministic-first, probabilistic-second, sleep-consolidated formal mathematics agent**—built incrementally in the smallest usable steps, with strict Lean 4 verification (`v4.35.0-rc2`, `module` header, standard axioms only, zero `sorry`), zero cloud/hardware lock-in (portable cloud GPUs behind plain OpenAI-compatible `/v1/chat/completions`; **zero laptop GPU** serving or training), and optimization around **`Certified Proofs / Watt-Hour (Wh)`**.

## 1. Core Architecture

Sublemma maps onto the four structural layers of a self-improving neuro-symbolic prover:

| Layer | Repository / Store | Role |
| --- | --- | --- |
| **Tier-0 Deterministic Core** | [`tools/`](../tools/) | Exact Go/Rust certificate generators, checkers, and falsifiers (zero LLM tokens). |
| **Strategic Priors** | [`templates/`](../templates/) | Cross-problem proof methods and exact-verification patterns (must serve ≥ 2 families). |
| **Verified Symbolic Memory** | [`lemmas/`](../lemmas/) + `mathstore.db` | Reusable Lean 4 rungs and the ground-truth Lean-proved corpus. |
| **Verified Trajectories** | [`proofs/`](../proofs/) + `mathstore.db` traces | Standalone Lean 4 proofs/disproofs and compiler-error → repair pairs. |

### Two-Speed Self-Improvement ("Sleep Consolidation")

1. **Fast Loop — Symbolic / Hybrid Consolidation (Phases 1–3, zero GPU training):**
   - **Waking:** Solve or refute targets via Tier-0 deterministic tools first, escalating only unresolved goals to a library-grounded bounded prover/repair loop.
   - **Sleep Consolidation (Automated discovery + Manual taste gate):** Scan three sources—**`mathstore.db`** (ground-truth formal corpus), **`m66se/mathematical`** (campaign/frontier context), and **`sublemma`** (curated output)—to cluster duplicated helpers and recurring patterns via dual-index MinHash/LSH (`consolidate-scan`), score candidates by exact two-part MDL gain (`Δ_MDL = T - m - c_hdr - k · c_call`) and frontier unlock value, and manually promote only clean, general abstractions into `lemmas/`, `templates/`, or `tools/`.
2. **Slow Loop — Small Hyper-Specialist Weights (Phases 4–5, cloud-only):**
   - Train narrow 3B–7B LoRA specialists on kernel-verified repair/tactic traces (`5,087` verified repair traces accumulated in `mathstore.db`) on portable cloud GPUs (zero laptop GPU policy), running as Tier-1 behind plain OpenAI-compatible `/v1/chat/completions` against the warm Lean worker, reserving frontier models strictly for hard conceptual leaps.

---

## 2. Honest Current Baseline (Phases 1–4 Complete, Phase 5 Active)

Verified against `1-13rm0d/sublemma` (`main` @ `f504b9c`) and sibling `m66se/toolset` utilities:

| Segment | Actually Built (Verified) | Active Phase 5 Gaps |
| --- | --- | --- |
| **1. Tier-0 Deterministic Core & Router** | `41` Tier-0 deterministic tools indexed in `tools/index.json` (including `egraph-cert`, `sturm-cert`, `mincut-gh-cert`, `ldlt-sos-cert`, `interval-horner-cert`, `farkas-cert`, `evolve-cex`, `lrat-pack`, `circuit-finder`); `sublemma-t0` wrapper chaining audit → falsification → cert tool → kernel check; `tools/internal/leanlex` static linter; bare-Init Lean CI (`SUBLEMMA_REQUIRE_LEAN_CORE=1`). | Data-driven `sublemma-t0` opportunity census across 300 unsolved failures and wiring high-yield Lean adapters ([#111](https://github.com/1-13rm0d/sublemma/issues/111)). |
| **2. Fast Lean Verification Engine** | Warm persistent `lean-worker` daemon (`v4.33.1` + `v4.35.0-rc2` shared-header LSP pools under RAM-weighted budget + isolated `/certify` + `leanchecker`); hardened `/check` & `/certify` with post-hoc transitive `constants_used` (`forbidden_constants`), optional kernel `expected_statement` drift check, and strict `{propext, Classical.choice, Quot.sound}` axiom allowlist (`m66se/toolset#2251`, closing [#107](https://github.com/1-13rm0d/sublemma/issues/107)); `gcp-offload-idle-watch` post-resume grace window (`m66se/toolset#2248`). | Backfill existing `5,087` `mathstore.db` repair traces through hardened `/certify` ([#110](https://github.com/1-13rm0d/sublemma/issues/110)). |
| **3. Verified Symbolic Memory & Retrieval** | Read-only normalized JSONL catalog; `mathstore.db` with `5,087` verified repair traces; pinned `v4.35.0-rc2` Mathlib4 `.olean` sidecar index; `tools/premise-search` with Block-Partitioned Elias-Fano + Two-Stage Hybrid Block-Max WAND (`4.74ms` median retrieval) and exact submodular CELF `--token-budget` packing; `lean-import-trim` gate. | 10-module Mathlib `v4.35.0-rc2` InfoTree tactic-mining pilot (`tools/tactic-mine/`, [#112](https://github.com/1-13rm0d/sublemma/issues/112)). |
| **4. Sleep Consolidation** | `tools/consolidate-scan` with dual-index MinHash/LSH candidate generation and MDL scoring; Sleep Consolidation Cycles 1–3 completed. | Continue periodic promotion from live dogfooding and InfoTree-mined tactics. |
| **5. Bounded Probabilistic Search & Repair** | `p1-lean-ladder` wired end-to-end (`Tier-0 → Tier-1 → Tier-2`) with `sublemma-t0`, `premise-search`, warm `lean-worker`, verified trajectory/repair-trace JSONL logging, and Tier-1 duplicate-collapse mitigations (adaptive temperature ramp, 1-turn compiler-error retry, consecutive-duplicate early-stop via `m66se/toolset#2249`). | Contamination-proof `proof-bench` and `Certified Proofs / Wh` energy ledger ([#108](https://github.com/1-13rm0d/sublemma/issues/108)). |
| **6. Small Hyper-Specialist Models** | Portable cloud `sublemma-repair-3b` LoRA specialist trained and live on cloud GPU behind OpenAI-compatible `/v1/chat/completions` (`1.33 Certified Proofs / Wh`, zero laptop GPU policy). | Live dogfooding on strategy math / Prove2Me Lean runs ([#109](https://github.com/1-13rm0d/sublemma/issues/109)); switch to Proof-Body-Only I/O + Spot-resumable trainer ([#110](https://github.com/1-13rm0d/sublemma/issues/110)). |

---

## 3. Priority Build Order & Phase Epics

Work strictly in **Phase order (`P0 → P1 → P2 → P3 → P4 → P5`)**. Each phase delivers a standalone usable capability without waiting for later phases.

- **Phases 1–4 (`P0`–`P3`, Epics [#27](https://github.com/1-13rm0d/sublemma/issues/27)–[#30](https://github.com/1-13rm0d/sublemma/issues/30)): COMPLETE (`18/18` steps).**
- **Phase 5 (`P4`, Epic [#113](https://github.com/1-13rm0d/sublemma/issues/113)): IN PROGRESS (`1/6` steps complete — [#107](https://github.com/1-13rm0d/sublemma/issues/107) closed via `m66se/toolset#2251`).**

---

### Phase 1 (`P0` — Complete): Foundation — Symbolic Memory, Sleep Consolidation & Lean Throughput
**Epic:** [#27](https://github.com/1-13rm0d/sublemma/issues/27) · **Status:** Complete (`6/6`)

| Order | Priority | Issue | Status | Segment | Smallest Usable Step |
| --- | --- | --- | --- | --- | --- |
| 1.1 | `P0` | [#31](https://github.com/1-13rm0d/sublemma/issues/31) | Done | 3 (Memory) | Export read-only normalized JSONL catalog from `mathstore.db` and `sublemma/lemmas/` |
| 1.2 | `P0` | [#32](https://github.com/1-13rm0d/sublemma/issues/32) | Done | 3 (Memory) | Expand `mathstore.db` with Tier-1 own open questions, counterexamples, and error-repair traces (explicitly tagged by `origin`, `lean_toolchain`, `verified_ok`) |
| 1.3 | `P0` | [#33](https://github.com/1-13rm0d/sublemma/issues/33) | Done | 4 (Consolidation) | Build read-only `consolidate-scan` to cluster duplicated helpers/patterns and score by `reuse_count × lines_saved` |
| 1.4 | `P0` | [#34](https://github.com/1-13rm0d/sublemma/issues/34) | Done | 4 (Consolidation) | Execute first hybrid manual + automated Sleep Consolidation cycle (promote top 2–3 rungs, refactor ≥ 2 proofs, verify line/heartbeat reduction) |
| 1.5 | `P0` | [#35](https://github.com/1-13rm0d/sublemma/issues/35) | Done | 2 (Lean Speed) | Profile 5 representative `mathstore.db` / `sublemma` proofs to split startup vs. import vs. kernel time |
| 1.6 | `P0` | [#36](https://github.com/1-13rm0d/sublemma/issues/36) | Done | 2 (Lean Speed) | Stand up minimal warm persistent Lean 4 worker daemon holding preloaded `Init` + `Sublemma` `.olean`s (≥ 5× speedup) |

---

### Phase 2 (`P1` — Complete): Tier-0 Deterministic Core & Retrieval v1
**Epic:** [#28](https://github.com/1-13rm0d/sublemma/issues/28) · **Status:** Complete (`6/6`) · **Depends on:** [#27](https://github.com/1-13rm0d/sublemma/issues/27)

| Order | Priority | Issue | Status | Segment | Smallest Usable Step |
| --- | --- | --- | --- | --- | --- |
| 2.1 | `P1` | [#37](https://github.com/1-13rm0d/sublemma/issues/37) | Done | 1 (Tier-0) | Add machine-readable router manifest indexing all active deterministic engines in `sublemma/tools/` |
| 2.2 | `P1` | [#38](https://github.com/1-13rm0d/sublemma/issues/38) | Done | 1 (Tier-0) | Build thin Tier-0 CLI wrapper (`sublemma-t0`) chaining statement-audit → bounded `evolve-cex` → top cert tool → Lean kernel check |
| 2.3 | `P1` | [#39](https://github.com/1-13rm0d/sublemma/issues/39) | Done | 1 (Tier-0) | Baseline Tier-0 solve and falsification hit rate on 25 `mathstore.db` items |
| 2.4 | `P1` | [#40](https://github.com/1-13rm0d/sublemma/issues/40) | Done | 3 (Retrieval) | Extract pinned `v4.35.0-rc2` Mathlib4 `.olean` declaration signatures into a read-only retrieval sidecar index |
| 2.5 | `P1` | [#41](https://github.com/1-13rm0d/sublemma/issues/41) | Done | 3 (Retrieval) | Build zero-ML v1 hybrid retriever (BM25 + Lean constant overlap; later upgraded to `4.74ms` Block-EF + BMW + CELF) and benchmark Recall@5 / Recall@10 on 50 held-out proofs |
| 2.6 | `P1` | [#42](https://github.com/1-13rm0d/sublemma/issues/42) | Done | 2 (Lean Speed) | Gate new `sublemma/lemmas/` and `sublemma/proofs/` additions through `lean-import-trim` |

---

### Phase 3 (`P2` — Complete): Library-Grounded Bounded Search & Trajectory Flywheel
**Epic:** [#29](https://github.com/1-13rm0d/sublemma/issues/29) · **Status:** Complete (`3/3`) · **Depends on:** [#27](https://github.com/1-13rm0d/sublemma/issues/27), [#28](https://github.com/1-13rm0d/sublemma/issues/28)

| Order | Priority | Issue | Status | Segment | Smallest Usable Step |
| --- | --- | --- | --- | --- | --- |
| 3.1 | `P2` | [#43](https://github.com/1-13rm0d/sublemma/issues/43) | Done | 5 (Search/Repair) | Wire `sublemma-t0` (#38), top-k retrieved rungs/templates (#41), and warm Lean worker (#36) into bounded prover & `sorry`-repair loop |
| 3.2 | `P2` | [#44](https://github.com/1-13rm0d/sublemma/issues/44) | Done | 5 (Search/Repair) | Standardize append-only verified trajectory JSONL log schema + fail-closed validator across live runs |
| 3.3 | `P2` | [#45](https://github.com/1-13rm0d/sublemma/issues/45) | Done | 5 (Search/Repair) | Run 25-problem A/B benchmark comparing blind prompting vs. Tier-0 + retrieved rungs (solve rate, wall time, tokens/proof) |

---

### Phase 4 (`P3` — Complete): Small Hyper-Specialist Models
**Epic:** [#30](https://github.com/1-13rm0d/sublemma/issues/30) · **Status:** Complete (`3/3`) · **Gate Satisfied:** Warm Lean worker (#36) live AND `5,087` clean verified repair traces accumulated in `mathstore.db`.

| Order | Priority | Issue | Status | Segment | Smallest Usable Step |
| --- | --- | --- | --- | --- | --- |
| 4.1 | `P3` | [#46](https://github.com/1-13rm0d/sublemma/issues/46) | Done | 6 (Specialists) | Export clean single-hole `sorry`-repair SFT dataset from `mathstore.db` + Phase 3 traces |
| 4.2 | `P3` | [#47](https://github.com/1-13rm0d/sublemma/issues/47) | Done | 6 (Specialists) | Train narrow 3B LoRA specialist adapter (`sublemma-repair-3b`) for `(goal + retrieved_lemmas + lean_error) → tactic patch` |
| 4.3 | `P3` | [#48](https://github.com/1-13rm0d/sublemma/issues/48) | Done | 6 (Specialists) | Wire portable cloud `sublemma-repair-3b` as Tier-1 in `p1-lean-ladder` (`1.33 Certified Proofs / Wh`, zero laptop GPU policy) |

---

### Phase 5 (`P4` — Active): Hardening, Portable Tier-1 Deployment & Dogfooding, Proof-Body I/O, and InfoTree Mining
**Epic:** [#113](https://github.com/1-13rm0d/sublemma/issues/113) · **Status:** In Progress (`1/6`) · **Depends on:** Phases 1–4 ([#27](https://github.com/1-13rm0d/sublemma/issues/27)–[#30](https://github.com/1-13rm0d/sublemma/issues/30))

**Usable Milestone:** Hardened `/certify` with zero target/descendant leakage, a contamination-proof `proof-bench` + `Certified Proofs / Wh` energy ledger, a live portable cloud `sublemma-repair-3b` endpoint dogfooded on strategy math / Prove2Me Lean runs, Proof-Body-Only I/O (`>= 70%` fewer output tokens, `0` statement drift) with Spot-resumable training, a data-driven `sublemma-t0` opportunity census, and a 10-module Mathlib `v4.35.0-rc2` InfoTree tactic-mining pilot.

| Order | Priority | Issue | Status | Segment | Smallest Usable Step |
| --- | --- | --- | --- | --- | --- |
| 5.1 | `P4` | [#107](https://github.com/1-13rm0d/sublemma/issues/107) | Done | 2 (Lean Speed) | Harden `lean-worker` `/certify` & `/check` against target/descendant leakage (`constants_used`) and non-standard axioms (`m66se/toolset#2251`) |
| 5.2 | `P4` | [#108](https://github.com/1-13rm0d/sublemma/issues/108) | Open | 5 (Search/Repair) | Build contamination-proof `proof-bench` and `Certified Proofs / Wh` energy ledger |
| 5.3 | `P4` | [#109](https://github.com/1-13rm0d/sublemma/issues/109) | Open | 6 (Specialists) | Deploy portable cloud Tier-1 endpoint (`sublemma-repair-3b`) and dogfood on strategy math / Prove2Me Lean runs |
| 5.4 | `P4` | [#110](https://github.com/1-13rm0d/sublemma/issues/110) | Open | 6 (Specialists) | Switch Tier-1 specialist to Proof-Body-Only I/O, backfill `5,087` traces through hardened `/certify`, and add Spot-resumable trainer |
| 5.5 | `P4` | [#111](https://github.com/1-13rm0d/sublemma/issues/111) | Open | 1 (Tier-0) | Run `sublemma-t0` Opportunity Census across 300 unsolved failures and wire high-yield Lean adapters |
| 5.6 | `P4` | [#112](https://github.com/1-13rm0d/sublemma/issues/112) | Open | 3 (Retrieval) | Run 10-module Mathlib `v4.35.0-rc2` InfoTree tactic-mining pilot (`tools/tactic-mine/`) |

---

### Phase 6 (`P5` — Overview / Next Horizon): Multi-Step RLVR, Subgoal Decomposition & Full-Corpus Tactic Flywheel
**Gate:** Phase 5 ([#113](https://github.com/1-13rm0d/sublemma/issues/113)) complete (`proof-bench` baseline, Proof-Body-Only I/O, live dogfooding traces, and InfoTree pilot validated).

- **Multi-step tactic/repair RLVR (cloud-only):** Train outcome-verified (GRPO/RLVR) specialists against the hardened warm `lean-worker` using `Certified Proofs / Wh` as the primary efficiency objective.
- **Full-corpus Mathlib InfoTree tactic mining:** Scale the Phase 5.6 pilot across Mathlib `v4.35.0-rc2` to populate high-signal tactic-state → next-tactic pairs without target leakage.
- **Automated Tier-0 graduation & closed-loop consolidation:** Continuously graduate recurring Tier-1/Tier-2 proof motifs into zero-LLM Go/Rust certifiers and `lemmas/Sublemma/` rungs, measured on `proof-bench`.

---

## 4. `mathstore.db` Expansion Policy

To prevent version rot and library bloat, `mathstore.db` expands in strict priority tiers with mandatory `origin`, `lean_toolchain`, and `verified_ok` tags:

1. **Tier 1 (Phase 1 — #32):** Own open questions (`prove2.me` / `m66se/mathematical`), verified counterexamples, and compiler-error → repair traces (`5,087` verified traces to date, backfilled through hardened `/certify` in Phase 5.4).
2. **Tier 2 (Phase 2 — #40):** Pinned `v4.35.0-rc2` Mathlib4 `.olean` declaration signatures stored in a **separate read-only retrieval sidecar index** (`tools/premise-search`, `4.74ms` Block-EF + BMW).
3. **Tier 3 (Phases 4–6 — #46 / #112):** Broad external Lean 4 proof corpora and InfoTree-mined tactic traces staged strictly in a separate training store after toolchain/axiom/contamination filtering, never mixed into `mathstore.db`'s core verified tables.
