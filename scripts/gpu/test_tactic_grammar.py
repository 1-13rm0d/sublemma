"""Focused tests for tactic grammar emission, preflight and corpus coverage."""

import json
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile
import unittest

import tactic_grammar as tg


class ScopeTests(unittest.TestCase):
    def test_skip_invalid_premises(self):
        quoted = "Batteries.Tactic.«command#help_Option___»"
        extract = tg.extract_in_scope_identifiers
        names = extract("", "", ["Nat.add_comm", quoted, "sorry"], skip_invalid=True)
        self.assertTrue({"Nat.add_comm", "add_comm"} <= set(names))
        self.assertFalse({quoted, "sorry"} & set(names))
        with self.assertRaises(ValueError):
            extract("", "", [quoted])
        for invalid in ("Nat.add_comm", b"name", 42):
            for skip in (True, False):
                with self.assertRaises(ValueError):
                    extract("", "", invalid, skip_invalid=skip)

    def test_wave8_constrained_ngram_incompatibility(self):
        for detail in ("vLLM 0.36.0", "llguidance 1.7.6", "ngram(5)",
                       "structured_outputs.grammar", "EOS token [151645]", "HTTP 500"):
            self.assertIn(detail, tg.CONSTRAINED_NGRAM_INCOMPATIBLE_STACK)

    def test_binders(self):
        header = """
        variable (R : Type) [inst : Ring R] [Group G] {a b : α} ⦃u : β⦄
        def foo := "let hidden := 1"
        lemma aux (p : P) := p -- (ghost : T)
        theorem other := /- (fake : T) /- x -/ let nope := 2 -/ True.intro
        let localName := 1
        """
        stmt = """theorem sample (x y : T) (h : P x) :
          ∀ (m n : T), ∀ i j : T, forall k, ∃ v : T, exists w,
          let z := fun s t => s"""
        names = tg.extract_in_scope_identifiers(header, stmt)
        self.assertEqual(names, sorted(set(names)))
        self.assertTrue(set("R inst a b u foo aux p other localName x y h m n i j k v w z s t".split())
                        <= set(names))
        self.assertFalse(set("Group G Ring hidden ghost fake nope T".split()) & set(names))
        self.assertFalse(tg.FORBIDDEN_IDENTIFIERS & set(tg.extract_in_scope_identifiers(
            "def sorryAx := 0", "(axiom sorry admit : T)")))

    def test_premises(self):
        names = tg.extract_in_scope_identifiers("", "", ["Nat.add_comm"] * 2 + ["my_fact"])
        self.assertTrue({"Nat.add_comm", "add_comm", "my_fact"} <= set(names))
        names = tg.extract_in_scope_identifiers("", "", ["Nat.add_comm", "Int.add_comm"])
        self.assertNotIn("add_comm", names)
        self.assertTrue({"Nat.add_comm", "Int.add_comm"} <= set(names))


class GrammarTests(unittest.TestCase):
    def test_prefix_stops_at_first_marker(self):
        # Walk the emitted character transitions without a parser dependency.
        for fmt, sep in (("lark", ": "), ("gbnf", " ::= ")):
            grammar = tg.build_tactic_grammar(["exact"], fmt)
            rules = dict(line.split(sep, 1) for line in grammar.splitlines())
            for prose in (
                "<think>arbitrary λ (\n</think>",
                "scratch := b: ``lea := by_contra := byexact ",
                "",
            ):
                for marker in (":= by ", ":= by\n", ":= by\t", "```lean\n"):
                    state = "prefix0"
                    for char in prose + marker:
                        matches = []
                        for alternative in rules[state].split(" | "):
                            if alternative.startswith('"'):
                                literal, end = json.JSONDecoder().raw_decode(alternative)
                                target = alternative[end+1:]
                                match = literal == char
                            else:
                                pattern, target = alternative.rsplit(" ", 1)
                                match = re.fullmatch(pattern.strip("/"), char)
                            if match:
                                matches.append(target)
                        self.assertEqual(len(matches), 1)
                        state = matches[0]
                    self.assertTrue(state.startswith("block"))

    def test_valid(self):
        for name in ("A.B.c", "a₁", "α²", "_h'", "exact?", "decide!", *tg.CORE_TACTICS_AND_KEYWORDS):
            self.assertEqual(tg.validate_identifier(name), name)

    def test_invalid(self):
        for name in (None, 3, "", " ", " x", "x y", "x\n", "a\0", '"', "a\\b", "x|y",
                     "a..b", ".x", "x.", "2a", "a.1", "x?!", "a!.b", "Ns.sorry",
                     "x;z", "x[y]", "x*", "²x", *tg.FORBIDDEN_IDENTIFIERS):
            with self.subTest(name=name):
                with self.assertRaises(ValueError):
                    tg.validate_identifier(name)
                with self.assertRaises(ValueError):
                    tg.build_tactic_grammar(["exact", name])
                with self.assertRaises(ValueError):
                    tg.extract_in_scope_identifiers("", "", [name])
        with self.assertRaises(ValueError):
            tg.build_tactic_grammar([])
        with self.assertRaises(ValueError):
            tg.build_tactic_grammar(["x"], "regex")

    def test_numeric_projections(self):
        with self.assertRaises(ValueError):
            tg.validate_identifier("a.1")
        for fmt, sep, digit in (("lark", ": ", "/[0-9]/"), ("gbnf", " ::= ", "[0-9]")):
            grammar = tg.build_tactic_grammar(["a"], fmt, False)
            rules = dict(line.split(sep, 1) for line in grammar.splitlines())
            self.assertIn("ident projection*", rules["word"])
            self.assertEqual(rules["projection"], '"." ' + digit + "+")
            self.assertEqual(rules["ident"], '"a"')

    def test_grammar(self):
        names = ["α'", "exact?", "exact", "α'"]
        for fmt, root in (("lark", "start: "), ("gbnf", "root ::= ")):
            free = tg.build_tactic_grammar(names, fmt)
            self.assertEqual(free, tg.build_tactic_grammar(reversed(names), fmt))
            self.assertTrue(free.startswith(root + "prefix0"))
            self.assertIn(r'"\n```"', free)
            self.assertIn('"exact?" | "exact" | "α\'"', free)
            self.assertEqual(free.count('"exact?"'), 1)
            strict = tg.build_tactic_grammar(names, fmt, False)
            self.assertTrue(strict.startswith(root + 'block | ":= by" ws+ block'))
            self.assertNotIn("prefix", strict)
            for op in ("⟨", "⟩", "⦃", "<;>", "·", "=>", "↔", "⁻¹'"):
                self.assertIn(json.dumps(op, ensure_ascii=False), strict)
            for name in tg.FORBIDDEN_IDENTIFIERS:
                self.assertNotIn(name, free)
            self.assertEqual(tg.build_vllm_extra_body(names, format=fmt),
                             {"structured_outputs": {"grammar": free}})


class PreflightTests(unittest.TestCase):
    allowed = tg.extract_in_scope_identifiers("", "(h : P) (x : Nat)")

    def check(self, text):
        return tg.validate_tactic_block(text, self.allowed)

    def test_wrappers(self):
        for text in (
            "<think>sorry (</think>\n```lean\nexact h\n```\nmore",
            '<think>let us check "foo</think>\ntheorem demo : True := by\n exact h',
            'prose with "unterminated\ntheorem demo : True := by\n exact h',
            "theorem demo (x : Nat) : (let y := x; y = x) := by\n exact h",
            "theorem demo : let y := 1; y = 1 := by\n exact h",
            "theorem demo : True := by\n exact h",
            "exact h",
        ):
            with self.subTest(text=text):
                result = self.check(text)
                self.assertTrue(result.ok, result)
                self.assertEqual(result.to_dict()["tactic_block"], "exact h")

    def test_forbidden_prefix_survives(self):
        for suffix in ("/- ```lean\nexact True.intro\n``` -/",
                       "/- /- ```lean\nexact h\n``` -/ -/",
                       "-- ```lean\nexact h\n```", '"```lean\nexact h\n```"',
                       "\nhaveI : True := by trivial", "\nletI : True := by trivial"):
            with self.subTest(suffix=suffix):
                result = self.check("sorry" + suffix if suffix.startswith("\n") else "exact sorry " + suffix)
                self.assertFalse(result.ok)
                self.assertEqual(result.forbidden, ("sorry",))
        result = self.check('<think>ignored</think>\n```lean\nexact "```" /- ``` -/\nsorry\n```')
        self.assertEqual(result.forbidden, ("sorry",))

    def test_locals(self):
        for text, names in (
            ("intro a\nintros b c\nhave d : True := by trivial\nexact d", "a b c d"),
            ("obtain ⟨a, b⟩ := h\nrcases b with ⟨c, d⟩\nlet z := d\nexact z.mp", "a b c d z"),
            ("rintro ⟨a, b⟩\nset c := a with heq\nexact c.1", "a b c heq"),
            ("induction x with | zero => trivial | succ n ih => exact ih", "n ih"),
            ("cases h with\n| inl a => exact a\n| inr b => exact b", "a b"),
            ("choose y hy using h\nrename_i z\ncase alt a => exact a", "y hy z alt a"),
            ("suffices p : True from p\nexact fun z => z", "p z"),
            ("generalize hx : x = y\nexact hx", "hx y"),
            ("have hh := by exact h\nexact hh", "hh"),
            ("have p : exists k, k = k := ⟨x, rfl⟩\nexact p", "p k"),
        ):
            with self.subTest(text=text):
                result = self.check(text)
                self.assertTrue(result.ok, result)
                self.assertTrue(set(names.split()) <= set(result.local_binders))

    def test_ignored(self):
        for text in ('exact "sorry \\" ("', "exact ')' -- admit [", "exact h /- /- sorry -/ ] -/",
                     "exact h.mp\nexact x.2", "exact (⟨[h], {⦃x⦄}⟩)", "exact x⁻¹",
                     'exact ":= by sorry"', "exact h -- := by admit"):
            self.assertTrue(self.check(text).ok, text)

    def test_negatives(self):
        for bad in ("(", ")", "[", "]", "⟨", "⟩", "⦃", "⦄", "(]", "{[}]"):
            self.assertTrue(self.check("exact h " + bad).unbalanced)
        for bad in tg.FORBIDDEN_IDENTIFIERS:
            self.assertEqual(self.check("intro " + bad).forbidden, (bad,))
        for text in ("", " -- comment", ":= by", "```lean\n```", "exact h /-", 'exact "'):
            self.assertFalse(self.check(text).ok)
        for name in ("Nat.fake_lemma", "unknown_hyp", "h.bogus", "ghost.mp"):
            self.assertEqual(self.check("exact " + name).out_of_scope, (name,))
        self.assertFalse(self.check("exact later\nintro later").ok)
        self.assertFalse(self.check("sorry\nhave h := by trivial").ok)


class CliTests(unittest.TestCase):
    def cli(self, *args, success=True):
        result = subprocess.run([sys.executable, "-I", tg.__file__, *args], text=True,
                                capture_output=True, timeout=10)
        self.assertEqual(result.returncode == 0, success, result.stderr)
        return result.stdout

    def test_emit(self):
        args = ("--emit-grammar", "--theorem", "(foo : True)", "--header", "variable (bar : Nat)",
                "--premise", "Nat.add_comm", "--premise", "fact")
        grammar = self.cli(*args)
        self.assertTrue(grammar.startswith("start:"))
        for name in ("foo", "bar", "add_comm", "fact"):
            self.assertIn(f'"{name}"', grammar)
        self.assertEqual(json.loads(self.cli(*args, "--vllm-extra-body")),
                         {"structured_outputs": {"grammar": grammar}})
        self.assertTrue(self.cli(*args, "--format", "gbnf", "--no-reasoning-prefix").startswith("root ::= block"))

    def test_corpus(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "db ?#%.sqlite"
            args = ("--check-corpus", path)
            self.cli(*args, success=False)
            self.assertFalse(path.exists())
            db = sqlite3.connect(path)
            try:
                db.execute("CREATE TABLE repair_traces(status, theorem_stmt, proof)")
                db.executemany("INSERT INTO repair_traces VALUES (?, '(h : True)', ?)",
                               [("rejected", "sorry"), ("verified", "exact h"),
                                ("accepted", "exact (ghost"), ("verified", "admit")])
                db.commit()
            finally:
                db.close()
            path.chmod(0o444)
            before = path.read_bytes()
            self.assertEqual(json.loads(self.cli(*args)), dict(
                total=3, passed=1, failed=2, coverage_pct=33.33, forbidden_hits=1,
                unbalanced_hits=1, out_of_scope_hits=1, top_out_of_scope=[["ghost", 1]]))
            self.assertEqual(json.loads(self.cli(*args, "--limit", "1"))["passed"], 1)
            self.assertEqual(before, path.read_bytes())

    def test_boolean_filter_and_missing_status(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "trace.db"
            args = ("--check-corpus", path)
            db = sqlite3.connect(path)
            try:
                db.execute("CREATE TABLE repair_traces(completion, retrieved_premises)")
                self.cli(*args, success=False)
                db.execute("ALTER TABLE repair_traces ADD COLUMN verified INTEGER")
                db.executemany("INSERT INTO repair_traces VALUES (?, ?, ?)",
                               [("sorry", None, 0), ("exact fact", '["Ns.fact"]', 1)])
                db.commit()
            finally:
                db.close()
            self.assertEqual(json.loads(self.cli(*args))["passed"], 1)
            self.cli(*args, "--limit", "-1", success=False)

    def test_mathstore_repair_traces_schema(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "mathstore.db"
            db = sqlite3.connect(path)
            try:
                db.execute(
                    "CREATE TABLE repair_traces("
                    "goal_statement TEXT, retrieved_rungs_json TEXT, "
                    "repaired_code TEXT, verified_ok BOOLEAN)"
                )
                db.executemany(
                    "INSERT INTO repair_traces VALUES (?, ?, ?, ?)",
                    [
                        ("theorem t (h : True) : True := by sorry", "[]", "exact h", 1),
                        ("theorem t : True := by sorry", '["Ns.fact"]', "exact fact", 1),
                        ("theorem t : True := by sorry", "[]", "sorry", 0),
                    ],
                )
                db.commit()
            finally:
                db.close()
            out = json.loads(self.cli("--check-corpus", path))
            self.assertEqual(out["total"], 2)
            self.assertEqual(out["passed"], 2)
            self.assertEqual(out["coverage_pct"], 100.0)


if __name__ == "__main__":
    unittest.main()
