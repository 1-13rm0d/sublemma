# Sleep Consolidation

Use this checklist to promote repeated proof helpers into `lemmas/`.

1. **Export a read-only catalog.** From `tools/`, run
   [catalog-export](../tools/catalog-export/README.md) against the repository
   and a stable, checkpointed mathstore snapshot. Use a fresh output path.

   ```sh
   go run ./catalog-export --repo-root .. --mathstore-db "$SNAPSHOT" --out catalog.jsonl
   ```

2. **Rank clusters.** From the same directory, run
   [consolidate-scan](../tools/consolidate-scan/README.md) and inspect the
   source locations of the highest-ranked matches.

   ```sh
   go run ./consolidate-scan --min-sim 0.65 --top 15 --in catalog.jsonl
   ```

3. **Choose the mathematical abstraction.** Identify the shared statement,
   hypotheses and consumers. Reject matches explained by wrapper names or
   conventions such as `solution`, `H1` and `H2`. Skip intentional Palomar
   standalone copies of helpers already in `lemmas/`.
4. **Port and verify.** Recheck the originals on their source toolchain
   (v4.33.1 for Cycle 1). Extract the shared argument into a documented
   namespace with `module` on line 1, narrow `public import`s and
   `@[expose] public section`. Update `Sublemma.lean` and the library README.
   Run `lake build` from `lemmas/` on the pinned v4.35.0-rc2 toolchain.
   Require zero `sorry` and check every export with `#print axioms`.
   Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
5. **Measure downstream compression.** For at least two distinct proofs,
   prepare paired scratch copies on the same target toolchain. Keep the
   original statement and options fixed. Replace the local helpers with the
   library imports in one copy. Verify both copies and record physical lines
   (`wc -l`) and Lean heartbeats before and after for each proof. Use the
   same measurement scope, including local helper declarations, and report
   shared library costs separately. Leave standalone `proofs/*` packaging
   unchanged.

## Cycle 1 — Log bounds and population counts (#34)

### Promoted rungs (`leanprover/lean4:v4.35.0-rc2`)

- [`Sublemma.Analysis.LogBounds`](../lemmas/Sublemma/Analysis/LogBounds.lean): exact rational `Real.log` upper bounds via the `atanh` series (`log_ratio_le_atanh_ub`, `logUBNum`, `logUBDen`, `checkLogUB`, `log_nat_le_scaled`).
- [`Sublemma.Data.PopCount`](../lemmas/Sublemma/Data/PopCount.lean): SWAR 64-bit population count bridge to `Finset.card` (`popCount`, `popCount_eq_card`, `popCount_add`, `popCount_mod_pow`, `pop8Swar`, `pop2_swar`, `pop8Swar_eq_popCount`, `pop8Swar_le_eight`, `testBit_add_mul_pow`, `byte_and`, `byte_c1`, `byte_c2`, `byte_c3`, `pop64`, `pop64_eq_popCount`, `popNat`, `popNat_eq_popCount`).

Both modules built cleanly under `lake build Sublemma` (pinned `v4.35.0-rc2`) with zero `sorry` and `#print axioms` restricted to `[propext, Classical.choice, Quot.sound]`.

### Before / after downstream compression

Measured on `leanprover/lean4:v4.35.0-rc2` using paired scratch copies of two distinct `mathstore.db` Chebyshev-theta proofs (replacing the duplicated local log-bound and popcount sections with `import Sublemma.Analysis.LogBounds` and `import Sublemma.Data.PopCount`; `ChebyshevTheta.theta_le_40000000` imported the verified compiled `.olean` of `theta_le_20000000` in an isolated namespace). All four runs exited `0` with zero errors.

| Downstream proof | Lines (before → after) | Line Δ | Heartbeats (before → after) | Heartbeat Δ | Wall-clock (before → after) |
|---|---:|---:|---:|---:|---:|
| `ChebyshevTheta.theta_le_20000000` (`#2784c7319a94`) | 1,425 → 870 | -555 (-38.9%) | 31,425,118 → 30,922,821 | -502,297 (-1.6%) | 139.64s → 139.11s |
| `ChebyshevTheta.theta_le_40000000` (`#5cfbcdb6bf08`) | 1,204 → 649 | -555 (-46.1%) | 24,328,142 → 23,074,736 | -1,253,406 (-5.2%) | 148.25s → 144.77s |

Across all 12 matching `ChebyshevTheta` / `LL_DecompF6565` roots surfaced by `consolidate-scan`, these two rungs represent ~4,015+ duplicated lines of reusable proof infrastructure.
