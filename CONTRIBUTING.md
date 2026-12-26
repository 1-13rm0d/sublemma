# Contributing to Sublemma

Thanks for your interest in Sublemma!

## GitHub Issues (open to everyone)

Anyone is welcome to open a [GitHub Issue](https://github.com/1-13rm0d/sublemma/issues) for:

- Bug reports in proofs, lemmas, templates, or tools.
- Ideas for deterministic certificate generators or checkers in `tools/`.
- Lemmas or proof bottlenecks worth simplifying into reusable rungs.

## Pull Requests (collaborators and contributors)

Pull requests are currently restricted to repository collaborators and existing contributors so reviews stay fast and focused.

If you are not yet a collaborator or contributor, please start by opening an issue with your idea, bug report, or proposed lemma before spending time on a pull request. Outside fork pull requests will not run CI without maintainer approval.

## Standards for Lean 4 and tool contributions

All contributions must meet the repository standards checked locally and by the `Palomar hygiene` (`ci.yml`) workflow:

- **License:** All contributions are licensed under [Apache-2.0](LICENSE).
- **No `sorry` placeholders:** Lean 4 proofs and lemmas must be `sorry`-free (no `sorry`, `admit`, or `sorryAx`), except for the single `:= by sorry` statement stub in `proofs/*/Challenge.lean`.
- **Module header:** Every `.lean` file must start with `module` alone on line 1.
- **File limits:** Every `.lean` file must stay within 10,000 physical lines. Each `Challenge.lean` must fit within both 1,000 physical lines and 100 KiB (102,400 bytes).
- **Standard axioms only:** Proofs may rely only on Lean's standard axioms: `propext`, `Classical.choice`, and `Quot.sound`.
- **Narrow Mathlib imports (`lemmas/`):** Prefer narrow leaf `public import Mathlib.*` statements over monolith `public import Mathlib` in `lemmas/Sublemma/` and `lemmas/Sublemma.lean` so `import Sublemma` stays fast and low-RSS. Before opening a PR that adds or edits a `lemmas/` module, check for monolith imports and verify narrow imports with `lean-import-trim` (preserving `public import` on Lean `v4.35.0-rc2` `module` files):

  ```sh
  # Check that no lemmas/ module pulls monolith Mathlib
  git grep -nE '^(public[[:space:]]+)?import[[:space:]]+Mathlib([[:space:]]|--|$)' -- lemmas/

  # Optional: trim a new or updated module using lean-import-trim (from m66se/toolset)
  # Seed -candidates from a pinned Mathlib sidecar (see tools/premise-search/README.md)
  # and verify with `lake build` + `#print axioms` after restoring `public import` if needed.
  lean-import-trim -project lemmas -candidates candidates.txt lemmas/Sublemma/<Area>/<Module>.lean
  ```
- **Local verification:** Verify Lean proofs with `lake build` and `#print axioms` (see [Verify locally](README.md#verify-locally)), and run `go test ./...` or `cargo test --workspace` for tool changes.
