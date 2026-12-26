# Sublemma Agent Build Plan & Roadmap

This document is the master build plan for turning **Sublemma** into a **deterministic-first, probabilistic-second, sleep-consolidated formal mathematics agent**—built incrementally in the smallest usable steps, with strict Lean 4 verification (`v4.35.0-rc2`, `module` header, standard axioms only, zero `sorry`).

## 1. Core Architecture

Sublemma already maps onto the four structural layers of a self-improving neuro-symbolic prover:

| Layer | Repository / Store | Role |
| --- | --- | --- |
| **Tier-0 Deterministic Core** | [`tools/`](../tools/) | Exact Go/Rust certificate generators, checkers, and falsifiers (zero LLM tokens). |
| **Strategic Priors** | [`templates/`](../templates/) | Cross-problem proof methods and exact-verification patterns (must serve ≥ 2 families). |
| **Verified Symbolic Memory** | [`lemmas/`](../lemmas/) + `mathstore.db` | Reusable Lean 4 rungs and the ground-truth Lean-proved corpus. |
| **Verified Trajectories** | [`proofs/`](../proofs/) + `mathstore.db` traces | Standalone Lean 4 proofs/disproofs and compiler-error → repair pairs. |

### Two-Speed Self-Improvement ("Sleep Consolidation")

1. **Fast Loop — Symbolic / Hybrid Consolidation (Phases 1–3, zero GPU training):**
   - **Waking:** Solve or refute targets via Tier-0 deterministic tools first, escalating only unresolved goals to a library-grounded bounded prover/repair loop.
   - **Sleep Consolidation (Automated discovery + Manual taste gate):** Scan three sources—**`mathstore.db`** (ground-truth formal corpus), **`m66se/mathematical`** (campaign/frontier context), and **`sublemma`** (curated output)—to cluster duplicated helpers and recurring patterns, score candidates by MDL compression (`reuse_count × lines_saved`) and frontier unlock value, and manually promote only clean, general abstractions into `lemmas/`, `templates/`, or `tools/`.
2. **Slow Loop — Small Hyper-Specialist Weights (Phase 4, strictly gated):**
   - Only after Phases 1–3 accumulate **≥ 5K–10K** clean, kernel-verified repair/tactic traces, train narrow 3B–7B LoRA specialists (starting with single-hole `sorry` repair) running locally against the warm Lean worker, reserving frontier models strictly for hard conceptual leaps.

---

## 2. Honest Current Baseline (Already Built vs. Missing)

Verified against `1-13rm0d/sublemma` (`main` @ `215e54e`) and sibling `m66se/toolset` utilities:

| Segment | Actually Built (Verified) | Key Gaps Remaining |
| --- | --- | --- |
| **1. Tier-0 Deterministic Core & Router** | 25 Go/Rust tool packages in [`tools/`](../tools/) (incl. `evolve-cex`, `abundance-tree-cert`, `orbit-cert`, `prime-bound-cert`, `gf2-rabin-cert`, `spoof-opn-check`, `farkas-cert`, `lrat-pack`, `circuit-finder`); `toolset` has `cert-router-match`, `lean-statement-audit`, `lean-profile`. | No `sublemma`-scoped machine-readable tool index; no single `sublemma-t0` wrapper chaining audit → falsification → cert tool → kernel check; no Tier-0 baseline hit rate on `mathstore.db`. |
| **2. Fast Lean Verification Engine** | `toolset` has `lean-import-trim`, `lean-cert-shrink`, `lean-minify`, `lean-profile`; speedup investigation tracked in `m66se/toolset#2163`. | No warm persistent Lean 4 worker daemon; every verification still pays cold-start / import latency. |
| **3. Verified Symbolic Memory & Retrieval** | 9 Mathlib-backed Lean modules in [`lemmas/Sublemma/`](../lemmas/Sublemma/); 4 cross-family playbooks in [`templates/`](../templates/); 8 standalone proofs in [`proofs/`](../proofs/); `mathstore.db` holding our verified Lean proofs. | No normalized read-only export catalog; `mathstore.db` lacks Tier-1 open questions/counterexamples/repair traces; no pinned Mathlib `.olean` sidecar index; no retriever yet. |
| **4. Sleep Consolidation** | Single-file cleanup tools (`lean-cert-shrink`, `lean-import-trim`); documented ≥ 2-family reuse rule in [`templates/README.md`](../templates/README.md). | No automated cross-proof scanner (`consolidate-scan`); no MDL scoring or verified first consolidation cycle. |
| **5. Bounded Probabilistic Search & Repair** | `toolset` has `p1-lean-ladder` (bounded compiler-feedback ladder with zero-trust kernel/axiom checks) and `lean-sorry-harvest` (minimal `sorry`-hole packet extractor/splicer). | Not wired to `sublemma-t0`, not fed retrieved `sublemma` rungs/templates, and no unified training-ready trajectory JSONL schema. |
| **6. Small Hyper-Specialist Models** | *(None yet — intentionally deferred until Phases 1–3 produce clean signal.)* | Needs ≥ 5K–10K clean verified repair/tactic pairs + warm Lean worker before training. |

---

## 3. Priority Build Order & Phase Epics

Work strictly in **Phase order (`P0 → P1 → P2 → P3`)**. Each phase delivers a standalone usable capability without waiting for later phases.

### Shortest Path to Immediate Value (First 3 Moves)
1. **#31 (`P0`)** — Export read-only normalized JSONL catalog from `mathstore.db` + `sublemma/lemmas/` *(unlocks both Sleep Consolidation and Retrieval)*.
2. **#33 (`P0`)** — Run `consolidate-scan` on that catalog to produce the first ranked simplification shortlist.
3. **#35 → #36 (`P0`)** — Profile representative proofs and stand up the warm persistent Lean 4 worker *(unlocks fast iteration across every downstream phase)*.

---

### Phase 1 (`P0` — Immediate Critical Path): Foundation — Symbolic Memory, Sleep Consolidation & Lean Throughput
**Epic:** [#27](https://github.com/1-13rm0d/sublemma/issues/27)

**Usable Milestone:** Queryable read-only formal catalog, Tier-1 `mathstore.db` expansion (open questions, counterexamples, repair traces), first verified hybrid Sleep Consolidation cycle compressing ≥ 2 proofs, and a warm persistent Lean 4 worker (≥ 5× faster repeated checks).

| Order | Priority | Issue | Segment | Smallest Usable Step |
| --- | --- | --- | --- | --- |
| 1.1 | `P0` | [#31](https://github.com/1-13rm0d/sublemma/issues/31) | 3 (Memory) | Export read-only normalized JSONL catalog from `mathstore.db` and `sublemma/lemmas/` |
| 1.2 | `P0` | [#32](https://github.com/1-13rm0d/sublemma/issues/32) | 3 (Memory) | Expand `mathstore.db` with Tier-1 own open questions, counterexamples, and error-repair traces (explicitly tagged by `origin`, `lean_toolchain`, `verified_ok`) |
| 1.3 | `P0` | [#33](https://github.com/1-13rm0d/sublemma/issues/33) | 4 (Consolidation) | Build read-only `consolidate-scan` to cluster duplicated helpers/patterns and score by `reuse_count × lines_saved` |
| 1.4 | `P0` | [#34](https://github.com/1-13rm0d/sublemma/issues/34) | 4 (Consolidation) | Execute first hybrid manual + automated Sleep Consolidation cycle (promote top 2–3 rungs, refactor ≥ 2 proofs, verify line/heartbeat reduction) |
| 1.5 | `P0` | [#35](https://github.com/1-13rm0d/sublemma/issues/35) | 2 (Lean Speed) | Profile 5 representative `mathstore.db` / `sublemma` proofs to split startup vs. import vs. kernel time |
| 1.6 | `P0` | [#36](https://github.com/1-13rm0d/sublemma/issues/36) | 2 (Lean Speed) | Stand up minimal warm persistent Lean 4 worker daemon holding preloaded `Init` + `Sublemma` `.olean`s (≥ 5× speedup) |

---

### Phase 2 (`P1` — Build Second): Tier-0 Deterministic Core & Retrieval v1
**Epic:** [#28](https://github.com/1-13rm0d/sublemma/issues/28) · **Depends on:** [#27](https://github.com/1-13rm0d/sublemma/issues/27)

**Usable Milestone:** Zero-LLM `sublemma-t0` solver/falsifier baselined on 25 `mathstore.db` items, plus a < 100ms zero-ML hybrid retriever spanning `sublemma/lemmas/`, `templates/`, and pinned `v4.35.0-rc2` Mathlib4 `.olean` signatures.

| Order | Priority | Issue | Segment | Smallest Usable Step |
| --- | --- | --- | --- | --- |
| 2.1 | `P1` | [#37](https://github.com/1-13rm0d/sublemma/issues/37) | 1 (Tier-0) | Add machine-readable router manifest indexing all active deterministic engines in `sublemma/tools/` |
| 2.2 | `P1` | [#38](https://github.com/1-13rm0d/sublemma/issues/38) | 1 (Tier-0) | Build thin Tier-0 CLI wrapper (`sublemma-t0`) chaining statement-audit → bounded `evolve-cex` → top cert tool → Lean kernel check |
| 2.3 | `P1` | [#39](https://github.com/1-13rm0d/sublemma/issues/39) | 1 (Tier-0) | Baseline Tier-0 solve and falsification hit rate on 25 `mathstore.db` items |
| 2.4 | `P1` | [#40](https://github.com/1-13rm0d/sublemma/issues/40) | 3 (Retrieval) | Extract pinned `v4.35.0-rc2` Mathlib4 `.olean` declaration signatures into a read-only retrieval sidecar index |
| 2.5 | `P1` | [#41](https://github.com/1-13rm0d/sublemma/issues/41) | 3 (Retrieval) | Build zero-ML v1 hybrid retriever (BM25 + Lean constant overlap) and benchmark Recall@5 / Recall@10 on 50 held-out proofs |
| 2.6 | `P1` | [#42](https://github.com/1-13rm0d/sublemma/issues/42) | 2 (Lean Speed) | Gate new `sublemma/lemmas/` and `sublemma/proofs/` additions through `lean-import-trim` |

---

### Phase 3 (`P2` — Build Third): Library-Grounded Bounded Search & Trajectory Flywheel
**Epic:** [#29](https://github.com/1-13rm0d/sublemma/issues/29) · **Depends on:** [#27](https://github.com/1-13rm0d/sublemma/issues/27), [#28](https://github.com/1-13rm0d/sublemma/issues/28)

**Usable Milestone:** End-to-end deterministic-first agent loop (Tier-0 → retrieve top-k `sublemma` rungs/templates → bounded compiler-feedback repair ladder → warm Lean gate) emitting clean verified trajectories, validated via a 25-problem A/B benchmark.

| Order | Priority | Issue | Segment | Smallest Usable Step |
| --- | --- | --- | --- | --- |
| 3.1 | `P2` | [#43](https://github.com/1-13rm0d/sublemma/issues/43) | 5 (Search/Repair) | Wire `sublemma-t0` (#38), top-k retrieved rungs/templates (#41), and warm Lean worker (#36) into bounded prover & `sorry`-repair loop |
| 3.2 | `P2` | [#44](https://github.com/1-13rm0d/sublemma/issues/44) | 5 (Search/Repair) | Standardize append-only verified trajectory JSONL log schema + fail-closed validator across live runs |
| 3.3 | `P2` | [#45](https://github.com/1-13rm0d/sublemma/issues/45) | 5 (Search/Repair) | Run 25-problem A/B benchmark comparing blind prompting vs. Tier-0 + retrieved rungs (solve rate, wall time, tokens/proof) |

---

### Phase 4 (`P3` — Build Last, Strictly Gated): Small Hyper-Specialist Models
**Epic:** [#30](https://github.com/1-13rm0d/sublemma/issues/30) · **Hard Gate:** Warm Lean worker (#36) live AND ≥ 5K–10K clean verified pairs accumulated in `mathstore.db` (#32) + Phase 3 logs (#44).

**Usable Milestone:** A local 3B–7B Lean hole-repair LoRA specialist running as Tier-1 before frontier escalation, closing ≥ 50% of narrow `lean-sorry-harvest` repair holes at $0 API cost.

| Order | Priority | Issue | Segment | Smallest Usable Step |
| --- | --- | --- | --- | --- |
| 4.1 | `P3` | [#46](https://github.com/1-13rm0d/sublemma/issues/46) | 6 (Specialists) | Export clean single-hole `sorry`-repair SFT dataset from `mathstore.db` + Phase 3 traces (+ optional version-filtered external staging corpus) |
| 4.2 | `P3` | [#47](https://github.com/1-13rm0d/sublemma/issues/47) | 6 (Specialists) | Train narrow 3B–7B LoRA specialist adapter for `(goal + retrieved_lemmas + lean_error) → tactic patch` |
| 4.3 | `P3` | [#48](https://github.com/1-13rm0d/sublemma/issues/48) | 6 (Specialists) | Wire local 3B–7B specialist as Tier-1 in the prover ladder before frontier API escalation and measure local close rate vs. API savings |

---

## 4. `mathstore.db` Expansion Policy

To prevent version rot and library bloat, `mathstore.db` expands in strict priority tiers with mandatory `origin`, `lean_toolchain`, and `verified_ok` tags:

1. **Tier 1 (Phase 1 — #32):** Own open questions (`prove2.me` / `m66se/mathematical`), verified counterexamples, and compiler-error → repair traces.
2. **Tier 2 (Phase 2 — #40):** Pinned `v4.35.0-rc2` Mathlib4 `.olean` declaration signatures stored in a **separate read-only retrieval sidecar index**.
3. **Tier 3 (Phase 4 — #46, deferred):** Broad external Lean 4 proof corpora staged strictly in a separate training store after toolchain/axiom filtering, never mixed into `mathstore.db`'s core verified tables.
