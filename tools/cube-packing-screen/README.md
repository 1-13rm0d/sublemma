# cube-packing-screen

Deterministic zero-LLM pair-hull packing certificate generator, verifier, positive-draw falsifier, and Lean 4 emitter for up to 6-bit subcube-cover lower-bound and upper-bound draws (`#420`).

## Method

For an `n`-variable Boolean truth table `T` (`1 ≤ n ≤ 6`), two positive rows `a ≠ b` are **pair-hull separated** if their subcube hull `{(a & b) | s : s ⊆ (a ^ b)}` contains at least one zero bit of `T`. Any axis-aligned subcube wholly contained in `T` can cover at most one point from a pairwise-separated set `P`, so `|P|` is a sound lower bound on the exact subcube-cover size of `T`.

- **`-mode lower` (default):** searches for a verified `(K + 1)`-point pair-hull packing (`certified_lower_bound`, exit `0`) using exact bitset branch-and-bound with color-class upper bounds, and optionally emits a Lean 4 `CubePackingCertificate` proof (`-emit-lean`, 6-bit only; replayed cleanly in `15.58 s` / standard axioms on Lean `v4.36.0`).
- **`-mode upper`:** runs the same packing screen as a positive-draw falsifier (`falsified_upper_bound`, exit `0`) returning an explicit `(K + 1)`-point witness for a `statement_seems_false` hand-back (e.g., `L-lib-7303`, cap `13` falsified by 14-point packing).
- **Fail-closed inconclusive:** when the maximum pair-hull packing is `≤ K` (e.g., the 4-bit mask `5886`, cap `4` structural control), prints `inconclusive` and exits `1`.

## Usage

```sh
# 6-bit lower-bound certificate (L-lib-7250, cap 14 -> 15-point packing)
go run ./tools/cube-packing-screen -lo 3997358549 -hi 246526819 -cap 14 -mode lower

# 6-bit positive-draw falsifier (L-lib-7303, cap 13 -> falsified_upper_bound)
go run ./tools/cube-packing-screen -lo 3251821434 -hi 3164812159 -cap 13 -mode upper -format json

# Emit a PEqualNP.Defs Lean 4 CubePackingCertificate proof (6-bit only; verify via lake env lean in pequalnp-proofs/lean)
go run ./tools/cube-packing-screen -lo 1136400559 -hi 1128174087 -cap 10 -emit-lean /tmp/CubePackingCertificate.lean

# 4-bit inconclusive structural control (mask 5886, cap 4 -> exits 1)
go run ./tools/cube-packing-screen -vars 4 -table 5886 -cap 4
```

## Exit codes

| Exit | Meaning |
| --- | --- |
| `0` | Verified `(K + 1)`-point pair-hull packing found (`certified_lower_bound` or `falsified_upper_bound`). |
| `1` | Inconclusive (maximum pair-hull packing size `≤ K`). |
| `2` | Invalid or conflicting flags, parse error, symlink/non-regular output refusal, or I/O error. |
