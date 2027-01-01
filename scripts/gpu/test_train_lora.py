import math
from types import SimpleNamespace
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import train_lora as train


class TrainTests(unittest.TestCase):
    def parse_training(self, *flags):
        with mock.patch.object(sys, "argv", ["train", *flags]), mock.patch.object(
                train, "run_torch_training") as run:
            train.main()
            return run.call_args.args[0]

    def test_checkpointing(self):
        for flags in ([], ["--gradient-checkpointing"]):
            args = self.parse_training(*flags)
            model = mock.Mock()
            model.config.use_cache = True
            train.configure_checkpointing(model, args.gradient_checkpointing)
            self.assertIs(model.config.use_cache, not flags)
            self.assertEqual(model.mock_calls, [
                mock.call.gradient_checkpointing_enable(),
                mock.call.enable_input_require_grads(),
            ] if flags else [])

    def test_8b_profile(self):
        args = self.parse_training()
        cfg = mock.Mock(hidden_size=4096, intermediate_size=12288)
        self.assertEqual(train.resolve_profile(args, cfg), "8b")
        args.base_model = "Goedel-Prover-V2-8B"
        cfg.hidden_size = 0
        self.assertEqual(train.resolve_profile(args, cfg), "8b")
        explicit = self.parse_training("--loraplus-profile", "8b")
        self.assertEqual(train.resolve_profile(explicit, cfg), "8b")
        params = [(name, mock.Mock(requires_grad=True)) for name in ("lora_A", "lora_B")]
        groups = train.build_loraplus_param_groups(params, "8b", base_lr=0.008)
        self.assertEqual({g["name"]: g["lr"] for g in groups},
                         {"lora_A": 0.001, "lora_B": 0.008})
        train.smoke_groups()

    def test_smoke_output(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def smoke(*args):
                return subprocess.run(
                    [sys.executable, train.__file__, "--synthetic-resume-smoke", *args],
                    env=dict(os.environ, TMPDIR=directory), capture_output=True, text=True, timeout=10)

            existing = root / "real"
            for step in (2, 4):
                checkpoint = existing / f"checkpoint-{step}"
                checkpoint.mkdir(parents=True)
                (checkpoint / "trainer_state.json").write_text("real checkpoint")
            metrics = existing / "metrics.json"
            metrics.write_text("real metrics")
            empty = root / "empty"
            empty.mkdir()
            link = root / "link"
            link.symlink_to(empty)
            for path in (existing, metrics, link):
                with self.subTest(path=path):
                    self.assertNotEqual(smoke("--output-dir", path).returncode, 0)
            self.assertFalse(list(empty.iterdir()))
            for step in (2, 4):
                state = existing / f"checkpoint-{step}/trainer_state.json"
                self.assertEqual(state.read_text(), "real checkpoint")
            self.assertEqual(metrics.read_text(), "real metrics")

            fresh = root / "fresh"
            for args in ((), ("--output-dir", fresh), ("--output-dir", empty)):
                result = smoke(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(json.loads(result.stdout)["smoke"], "synthetic_resume_ok")
            self.assertTrue((fresh / "metrics.json").is_file())
            for step in (2, 4):
                state = fresh / f"checkpoint-{step}/trainer_state.json"
                self.assertEqual(json.loads(state.read_text())["global_step"], step)

    def test_accumulated_loss(self):
        docs = [dict(input_ids=list(range(8)), labels=[-100] * 7 + [7], weight=w)
                for w in (1., 1/3)]
        bins, _ = train.pack_examples(docs, 8, 0)
        self.assertEqual(len(bins), 2)
        weights = [sum(w for w, y in zip(b["weights"], b["labels"]) if y != -100)
                   for b in bins]
        terms = [(loss * w, w) for loss, w in zip((2., 10.), weights)]
        self.assertAlmostEqual(sum(train.normalize_loss(n, w, sum(weights)) for n, w in terms), 4.)
        self.assertAlmostEqual(sum(train.normalize_loss(n, w) for n, w in terms) / 2, 6.)
        with self.assertRaises(ValueError):
            train.normalize_loss(0., 1., 0.)


class TinyTensor(list):
    """Only the two-dimensional slice and boolean gather used by the loss."""

    def __getitem__(self, key):
        if isinstance(key, tuple):
            batch, time = key
            return TinyTensor(row[time] for row in list.__getitem__(self, batch))
        if isinstance(key, list):
            return TinyTensor(x for row, mask in zip(self, key, strict=True)
                              for x, keep in zip(row, mask, strict=True) if keep)
        return super().__getitem__(key)

    def __ne__(self, value):
        return [[x != value for x in row] for row in self]

    def float(self):
        return self

    def __mul__(self, other):
        return TinyTensor(x * y for x, y in zip(self, other, strict=True))

    def sum(self):
        return sum(self)


class SlicedHeadTests(unittest.TestCase):
    def test_resolve(self):
        base = SimpleNamespace(model=lambda: None, lm_head=lambda: None)
        peft = SimpleNamespace(get_base_model=lambda: base)
        for model in (base, peft, SimpleNamespace(module=base), SimpleNamespace(module=peft)):
            self.assertEqual(train.resolve_backbone_and_head(model), (base.model, base.lm_head))
        with self.assertRaises(ValueError):
            train.resolve_backbone_and_head(SimpleNamespace(model=base.model))

    def test_active_rows_and_outputs(self):
        hidden = TinyTensor([[10, 11, 12], [13, 14, 15]])
        inputs = dict(labels=TinyTensor([[9, -100, 2], [8, 1, -100]]),
                      weights=TinyTensor([[9, 9, 2], [9, 3, 9]]))
        logits = TinyTensor([[1], [2]])
        head = mock.Mock(return_value=logits)
        ce = mock.Mock(return_value=TinyTensor([3, 4]))
        result = train.sliced_lm_head_loss(hidden, head, inputs, ce, 10, return_outputs=True)
        self.assertEqual(result, (1.8, {"logits": logits}))
        head.assert_called_once_with([11, 13])
        ce.assert_called_once_with(logits, [2, 1], reduction="none")
        self.assertEqual(train.sliced_lm_head_loss(hidden, head, inputs, ce), 3.6)
        head.reset_mock()
        inputs["labels"] = TinyTensor([[9, -100, -100], [8, -100, -100]])
        with self.assertRaisesRegex(ValueError, "no active"):
            train.sliced_lm_head_loss(hidden, head, inputs, ce)
        head.assert_not_called()

    def test_weighted_softmax_loss_and_gradients(self):
        h = [[[1., .2], [.1, -.2], [.4, .6], [2., 3.]],
             [[-.3, .7], [.9, .1], [-.4, .2], [4., 5.]]]
        w = [[.3, -.7], [.1, .8], [-.6, .5]]
        bias = [.2, -.4, .1]
        labels = [[0, 2, -100, 1], [1, -100, 0, -100]]
        weights = [[9., .5, 9., 2.], [9., 9., 1., 9.]]

        def compute(sliced):
            dh = [[[0., 0.] for _ in batch] for batch in h]
            dw = [[0., 0.] for _ in w]
            db = [0.] * len(bias)
            loss = 0.
            positions = [(i, t) for i in range(2) for t in range(3)
                         if not sliced or labels[i][t + 1] != -100]
            logits = [[b + sum(a * x for a, x in zip(row, h[i][t]))
                       for row, b in zip(w, bias)] for i, t in positions]
            self.assertEqual(len(logits), 3 if sliced else 6)
            for (i, t), z in zip(positions, logits):
                target = labels[i][t + 1]
                scale = 0. if target == -100 else weights[i][t + 1] / 3.5
                exps = [math.exp(x - max(z)) for x in z]
                for j, value in enumerate(exps):
                    p = value / sum(exps)
                    if j == target:
                        loss -= scale * math.log(p)
                    dz = scale * (p - (j == target))
                    db[j] += dz
                    for k in range(2):
                        dw[j][k] += dz * h[i][t][k]
                        dh[i][t][k] += dz * w[j][k]
            return loss, dh, dw, db

        full = compute(False)
        self.assertEqual(compute(True), full)
        for i, batch in enumerate(full[1]):
            for t, grad in enumerate(batch):
                masked = t == 3 or labels[i][t + 1] == -100
                self.assertEqual(grad == [0., 0.], masked)
        self.assertTrue(any(value for row in full[2] for value in row))
        self.assertTrue(any(full[3]))

        def project(rows):
            self.assertEqual(len(rows), 3)
            return TinyTensor([b + sum(a * x for a, x in zip(row, hidden))
                               for row, b in zip(w, bias)] for hidden in rows)

        def ce(logits, targets, reduction):
            self.assertEqual(reduction, "none")
            return TinyTensor(math.log(sum(math.exp(x) for x in row)) - row[target]
                              for row, target in zip(logits, targets, strict=True))

        inputs = dict(labels=TinyTensor(labels), weights=TinyTensor(weights))
        actual = train.sliced_lm_head_loss(TinyTensor(h), project, inputs, ce)
        self.assertAlmostEqual(actual, full[0], places=14)


class PureMathHygieneTests(unittest.TestCase):
    def _dummy_tok(self):
        class DummyTok:
            pad_token_id = 0

            def apply_chat_template(self, msgs, tokenize=False, add_generation_prompt=False):
                out = "".join(f"<{m['role']}>{m['content']}" for m in msgs)
                return out + ("<assistant>" if add_generation_prompt else "")

            def __call__(self, text, add_special_tokens=False):
                return {"input_ids": [1 + b for b in text.encode("utf-8")] or [1]}

        return DummyTok()

    def test_clean_controls_near_misses_and_coreset_roundtrip_parity(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            sft_p = root / "clean.jsonl"
            # Near-miss pure-math identifiers & directives that must NOT be falsely rejected
            sft_p.write_text(
                json.dumps({
                    "prompt": (
                        "import Mathlib.Data.Nat.Basic\n"
                        "open Nat\n"
                        "-- see Definitions and DefaultDef_helper in docstring\n"
                        "/- open Definitions inside comment -/\n"
                        "theorem my_Def_lemma (n : Nat) : n + 0 = n := by sorry"
                    ),
                    "completion": "open Nat in exact Nat.add_zero n",
                }) + "\n" +
                json.dumps({
                    "failed_code": (
                        "import Mathlib.Data.Int.ModEq\n"
                        "theorem open_definitions (a : Int) : a = a := by\n"
                        "  -- Foo.open Definitions and «open» Definitions\n"
                        "  sorry"
                    ),
                    "repaired_code": (
                        "import Mathlib.Data.Int.ModEq\n"
                        "theorem open_definitions (a : Int) : a = a := by\n"
                        "  rfl"
                    ),
                }) + "\n",
                encoding="utf-8",
            )
            rows = train.load_proof_body_rows(sft_p)
            self.assertEqual([r["source"] for r in rows], ["repair_trace", "diff"])
            # Lean identifiers are case-sensitive; desk markers remain case-insensitive.
            for prompt in (
                "Prove True. Use the preceding definitions.",
                "Prove True. Use the preceding Definitions.",
                "def def_id (n : Nat) : Nat := n",
                "def oma_count := 1",
                "def pnp_flag := true",
                "def s_mo_count := 1",
                "#check oma.solution",
                "#check pnp.solution",
                "#check omastatements.Foo",
                "#check pnpstatements.Foo",
                "#check Mathlib.OMAStatements.Foo",
                "#check Mathlib.PnpStatements.Foo",
            ):
                with self.subTest(clean_prompt=prompt):
                    self.assertIsNone(train.check_pure_math_row(prompt, "rfl"))
            for prompt in (
                "PROVE2ME",
                "Open-Math-Agents",
                "MISSION_ID",
                "PEQUALNP",
                "Definitions.Foo",
                "_root_.Definitions",
                "Def_Marker",
                "import Definitions",
                "open Definitions",
                "namespace Definitions",
                "export Definitions",
                "import OMAStatements",
                "import «PnpStatements»",
                "open OMAStatements",
                "open «PnpStatements»",
                "namespace «OMAStatements»",
                "namespace PnpStatements",
                "export OMAStatements",
                "export «PnpStatements»",
                "open _root_.OMAStatements",
                "export «_root_».«PnpStatements»",
                "#check OMAStatements.Foo",
                "#check «PnpStatements».«Foo»",
                "#check _root_.«OMAStatements»",
                "#check «_root_».PnpStatements",
                "#check OMA.solution",
                "#check PNP.solution",
                "#check OMA.S_example",
                "#check PNP.S_example",
                "#check S_mo_291080",
                "#check type_of% @OMA",
                "#check type_of% @PNP",
                "#check type_of% OMA",
                "#check type_of% PNP",
                "Module: «OMAStatements»",
                "Module: «_root_».«PnpStatements»",
            ):
                with self.subTest(rejected_prompt=prompt):
                    self.assertIsNotNone(train.check_pure_math_row(prompt, "rfl"))
            # Verify non-comment dot-access, guillemet-quoted 'open', char/string/raw-string, and apostrophe near-misses pass
            self.assertIsNone(train.check_pure_math_row("Foo.open Definitions", "rfl"))
            self.assertIsNone(train.check_pure_math_row("«open» Definitions", "rfl"))
            self.assertIsNone(train.check_pure_math_row('#check "/-"\ntheorem t : True := by sorry', "rfl"))
            self.assertIsNone(train.check_pure_math_row('let s := "open Definitions"\ntheorem t : True := by sorry', "rfl"))
            self.assertIsNone(train.check_pure_math_row("#check '\"'\ntheorem f' (x' : Nat) : x' = x' := by sorry", "rfl"))
            self.assertIsNone(train.check_pure_math_row('#check r##"hello "# world"##\ntheorem t : True := by sorry', "rfl"))

            info_p = root / "info.jsonl"
            info_rows = [
                {
                    "module": "Mathlib.Data.Nat.Basic",
                    "decl_name": "Nat.add_zero",
                    "goals_before": ["n : Nat", "⊢ n + 0 = n"],
                    "tactic": "rfl",
                    "constants_used": ["Nat.add"],
                },
                {
                    "module": "Mathlib.Data.Nat.Basic",
                    "decl_name": "Nat.zero_add",
                    "goals_before": ["m : Nat", "⊢ 0 + m = m"],
                    "tactic": "exact Nat.zero_add m",
                    "constants_used": ["Nat.zero_add"],
                },
            ]
            info_p.write_text("".join(json.dumps(r) + "\n" for r in info_rows), encoding="utf-8")
            pool = train.info_pool(info_p, 10, seed=42)
            self.assertEqual(len(pool), 2)

            cs_p = root / "coreset.jsonl"
            tok = self._dummy_tok()
            save_args = SimpleNamespace(
                train_jsonl=str(sft_p),
                val_jsonl=str(sft_p),
                load_coreset=None,
                infotree_jsonl=str(info_p),
                infotree_ratio=0.5,
                craig_coreset=False,
                craig_pool_size=10,
                craig_budget=1.0,
                save_coreset=str(cs_p),
                max_seq_len=512,
                seed=42,
            )
            bins_save, _, metrics_save = train.prepare_data(save_args, tok)
            saved_objs = [json.loads(ln) for ln in cs_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(saved_objs), 2)
            self.assertEqual({o["completion"] for o in saved_objs}, {"rfl", "exact Nat.zero_add m"})

            load_args = SimpleNamespace(**{**save_args.__dict__, "save_coreset": None, "load_coreset": str(cs_p), "infotree_jsonl": ""})
            bins_load, _, metrics_load = train.prepare_data(load_args, tok)
            self.assertEqual(metrics_save["dataset_sha256"], metrics_load["dataset_sha256"])
            self.assertEqual(bins_save, bins_load)

            def fake_cosine(shard):
                n = len(shard)
                return [[1_000_000 if i == j else (900_000 if (i // 2) == (j // 2) else 100_000) for j in range(n)] for i in range(n)]

            # Non-binary-exact ratios (0.1, 0.2, 0.3) save & replay cleanly in BOTH uniform and CRAIG modes
            info4_p = root / "info4.jsonl"
            info4_rows = [
                {"module": "Mathlib.Data.Nat.Basic", "decl_name": f"thm_{i}", "goals_before": f"⊢ {i} = {i}", "tactic": "rfl"}
                for i in range(4)
            ]
            info4_p.write_text("".join(json.dumps(r) + "\n" for r in info4_rows), encoding="utf-8")
            for ratio in (0.1, 0.2, 0.3):
                for use_craig in (False, True):
                    with self.subTest(ratio=ratio, craig=use_craig):
                        out_p = root / f"cs_r{ratio}_{use_craig}.jsonl"
                        s_args = SimpleNamespace(
                            train_jsonl=str(sft_p),
                            val_jsonl=str(sft_p),
                            load_coreset=None,
                            infotree_jsonl=str(info4_p),
                            infotree_ratio=ratio,
                            craig_coreset=use_craig,
                            craig_pool_size=4,
                            craig_budget=0.5 if use_craig else 1.0,
                            save_coreset=str(out_p),
                            max_seq_len=512,
                            seed=42,
                        )
                        with mock.patch.object(train, "cosine_matrix", side_effect=fake_cosine):
                            b_s, _, m_s = train.prepare_data(s_args, tok)
                        l_args = SimpleNamespace(**{**s_args.__dict__, "save_coreset": None, "load_coreset": str(out_p), "infotree_jsonl": ""})
                        b_l, _, m_l = train.prepare_data(l_args, tok)
                        self.assertEqual(m_s["dataset_sha256"], m_l["dataset_sha256"])
                        self.assertEqual(b_s, b_l)

            # Genuine multi-shard CRAIG producer -> save -> replay roundtrip (shards [3, 2], ks [2, 1])
            info5_p = root / "info5.jsonl"
            info5_rows = [
                {"module": "Mathlib.Data.Nat.Basic", "decl_name": f"m_{i}", "goals_before": f"⊢ {i} + 0 = {i}", "tactic": "rfl"}
                for i in range(5)
            ]
            info5_p.write_text("".join(json.dumps(r) + "\n" for r in info5_rows), encoding="utf-8")
            ms_cs_p = root / "craig_multishard.jsonl"
            ms_save_args = SimpleNamespace(
                train_jsonl=str(sft_p),
                val_jsonl=str(sft_p),
                load_coreset=None,
                infotree_jsonl=str(info5_p),
                infotree_ratio=0.3,
                craig_coreset=True,
                craig_pool_size=5,
                craig_budget=0.5,
                save_coreset=str(ms_cs_p),
                max_seq_len=512,
                seed=42,
            )
            with mock.patch.object(train, "CRAIG_SHARD_SIZE", 3), \
                    mock.patch.object(train, "cosine_matrix", side_effect=fake_cosine):
                ms_b_save, _, ms_m_save = train.prepare_data(ms_save_args, tok)
                self.assertEqual(ms_m_save["coreset"]["pool_rows"], 5)
                self.assertEqual(ms_m_save["coreset"]["selected_rows"], 3)
                self.assertEqual(ms_m_save["coreset"]["total_gamma"], 5)
                ms_load_args = SimpleNamespace(**{**ms_save_args.__dict__, "save_coreset": None, "load_coreset": str(ms_cs_p), "infotree_jsonl": ""})
                ms_b_load, _, ms_m_load = train.prepare_data(ms_load_args, tok)
                self.assertEqual(ms_m_save["dataset_sha256"], ms_m_load["dataset_sha256"])
                self.assertEqual(ms_b_save, ms_b_load)

            # Independent mutation controls: prompt, completion, order, and gamma must each break replay parity
            mut_prompt = [dict(saved_objs[0], prompt=saved_objs[0]["prompt"] + " "), dict(saved_objs[1])]
            mut_comp = [dict(saved_objs[0], completion=saved_objs[0]["completion"] + " "), dict(saved_objs[1])]
            meta_copy = saved_objs[0]["_metadata"]
            mut_order = [
                dict(saved_objs[1], _metadata=meta_copy),
                {k: v for k, v in saved_objs[0].items() if k != "_metadata"},
            ]
            # Gamma mutation with CRAIG-valid stats (n=3, budget=0.6 => k=2, possible=5, evals=3 => skip=0.4)
            craig_meta = dict(
                meta_copy,
                craig_coreset=True,
                craig_budget=0.6,
                stats=dict(
                    meta_copy["stats"],
                    pool_rows=3,
                    selected_rows=2,
                    total_gamma=3,
                    max_gamma=2,
                    celf_evals=3,
                    celf_skip_frac=0.4,
                ),
            )
            mut_gamma = [
                dict(saved_objs[0], gamma=2, _metadata=craig_meta),
                dict(saved_objs[1], gamma=1),
            ]
            for label, mutated, extra_args in (
                ("prompt", mut_prompt, {}),
                ("completion", mut_comp, {}),
                ("order", mut_order, {}),
                ("gamma", mut_gamma, {"craig_coreset": True, "craig_budget": 0.6, "craig_pool_size": 3}),
            ):
                with self.subTest(mutation=label):
                    mp = root / f"mut_{label}.jsonl"
                    mp.write_text("".join(json.dumps(r) + "\n" for r in mutated), encoding="utf-8")
                    m_args = SimpleNamespace(**{**load_args.__dict__, "load_coreset": str(mp), **extra_args})
                    with self.assertRaisesRegex(ValueError, "Coreset replay changed"):
                        train.prepare_data(m_args, tok)

    def test_platform_artifacts_rejected_across_all_schemas_and_loaders(self):
        cases = [
            ("import_bare_ns", "import Definitions.Foo\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("import_comment_gap", "import /- c -/ Definitions.Foo\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("import_leading_comment", "/- hdr -/ import Definitions.Foo\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("import_quoted_ns", "import «Definitions».Foo\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("import_root_only", "import Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("import_root_qualified", "import _root_.Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("import_all_modifier", "import all Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("import_private_meta", "import private meta Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("import_newline_root", "import\n  Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("import_multiline_nested_comment", "import /- outer /- inner -/\n-/ Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("import_line_comment", "import -- skip\n  «Definitions»\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_bare_ns", "open Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_root_qualified", "open _root_.Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_quoted_ns", "open «Definitions»\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_quoted_root", "open «_root_».«Definitions»\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_scoped", "open scoped Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_multi_ns", "open Nat Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_multiline_multi_ns", "open Nat\n  Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_after_string_comment_delim", '#check "/-"\nopen Definitions\ntheorem t : True := by sorry', "trivial", "prompt", "platform artifact"),
            ("open_after_char_quote", "#check '\"'\nopen Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_after_char_esc_quote", "#check '\\\"'\nopen Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_after_char_hex_quote", "#check '\\x22'\nopen Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_after_char_uni_quote", "#check '\\u0022'\nopen Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("open_after_raw_string", '#check r#"/-"#\nopen Definitions\ntheorem t : True := by sorry', "trivial", "prompt", "platform artifact"),
            ("open_after_raw_string_multi_hash", '#check r##"hello "# "/-"##\nopen Definitions\ntheorem t : True := by sorry', "trivial", "prompt", "platform artifact"),
            ("open_after_zero_hash_raw_backslash", '#check r"foo\\"\nopen Definitions', "trivial", "prompt", "platform artifact"),
            ("unterminated_zero_hash_raw", '#check r"unterminated\nopen Definitions', "trivial", "prompt", "unterminated Lean raw string"),
            ("unterminated_quoted_identifier", '«unterminated\nopen Definitions', "trivial", "prompt", "unterminated Lean quoted identifier"),
            ("unterminated_qualified_identifier", 'Nat.«unterminated\nopen Definitions', "trivial", "prompt", "unterminated Lean quoted identifier"),
            ("unterminated_string_hiding_open", '#check "unterminated\nopen Definitions', "trivial", "prompt", "unterminated Lean string"),
            ("unterminated_raw_string_hiding_open", '#check r#"unterminated\nopen Definitions', "trivial", "prompt", "unterminated Lean raw string"),
            ("unterminated_block_comment_hiding_open", '/- unclosed\nopen Definitions', "trivial", "prompt", "unterminated Lean block comment"),
            ("open_multiline_comment", "open /- c -/\n  «Definitions»\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("namespace_bare", "namespace Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("namespace_root", "namespace _root_.Definitions\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("namespace_quoted", "namespace «Definitions»\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("export_bare", "export Definitions (foo)\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("root_qualified_standalone", "exact _root_.Definitions", "trivial", "prompt", "platform artifact"),
            ("root_qualified_ns", "exact _root_.Definitions.Foo.bar", "trivial", "prompt", "platform artifact"),
            ("bare_ns_ref", "theorem t : Definitions.Foo.P := by sorry", "trivial", "prompt", "platform artifact"),
            ("embedded_module_header", "Module: Definitions\nDeclaration: foo\nGoal state:\n⊢ True", "trivial", "prompt", "platform artifact"),
            ("embedded_module_header_crlf", "Module: Definitions\r\nDeclaration: foo\r\nGoal state:\r\n⊢ True", "trivial", "prompt", "platform artifact"),
            ("embedded_module_header_quoted", "Module: «Definitions»\nDeclaration: foo\nGoal state:\n⊢ True", "trivial", "prompt", "platform artifact"),
            ("embedded_module_header_root", "Module: _root_.Definitions\nDeclaration: foo\nGoal state:\n⊢ True", "trivial", "prompt", "platform artifact"),
            ("def_unicode_suffix", "theorem t : Def_数学 := by sorry", "trivial", "prompt", "platform artifact"),
            ("def_mixed_unicode", "theorem t : Def_Fooα := by sorry", "trivial", "prompt", "platform artifact"),
            ("def_in_completion", "theorem t : True := by sorry", "exact Def_Bar.baz", "completion", "platform artifact"),
            ("open_in_completion", "theorem t : True := by sorry", "open Definitions in trivial", "completion", "platform artifact"),
            ("prove2me_token", "-- prove2me\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("prove2me_url", "-- https://prove2.me/api\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("mission_id", "-- mission_id: 123\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("oma", "-- open-math-agents\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("pequalnp", "-- pequalnp\ntheorem t : True := by sorry", "trivial", "prompt", "platform artifact"),
            ("oma_import", "import OMAStatements.S_mo_291080", "trivial", "prompt", "platform artifact"),
            ("oma_open", "open OMAStatements", "trivial", "prompt", "platform artifact"),
            ("oma_open_quoted", "open «OMAStatements»", "trivial", "prompt", "platform artifact"),
            ("pnp_import", "import PnpStatements.Foo", "trivial", "prompt", "platform artifact"),
            ("pnp_open", "open PnpStatements", "trivial", "prompt", "platform artifact"),
            ("pnp_open_quoted", "open «PnpStatements»", "trivial", "prompt", "platform artifact"),
            ("oma_namespace", "namespace OMAStatements", "trivial", "prompt", "platform artifact"),
            ("pnp_export", "export «PnpStatements»", "trivial", "prompt", "platform artifact"),
            ("oma_wrapper", "theorem OMA.solution : type_of% @OMA.S_mo_291080.main := by sorry", "trivial", "prompt", "platform artifact"),
            ("pnp_wrapper", "theorem PNP.solution : type_of% @PNP.S_pnp_1.main := by sorry", "trivial", "prompt", "platform artifact"),
            ("oma_header", "Context\nModule: OMAStatements\n⊢ True", "trivial", "prompt", "platform artifact"),
            ("pnp_header", "Context\nModule: PnpStatements\n⊢ True", "trivial", "prompt", "platform artifact"),
            ("oma_quoted_header", "Context\nModule: «OMAStatements»\n⊢ True", "trivial", "prompt", "platform artifact"),
            ("pnp_root_header", "Context\nModule: _root_.«PnpStatements»\n⊢ True", "trivial", "prompt", "platform artifact"),
            ("oma_type_of", "#check type_of% @OMA", "trivial", "prompt", "platform artifact"),
            ("pnp_type_of", "#check type_of% @PNP", "trivial", "prompt", "platform artifact"),
            ("oma_statement_id", "#check S_mo_291080", "trivial", "prompt", "platform artifact"),
            ("oma_solution", "⊢ True", "exact OMA.solution", "completion", "platform artifact"),
            ("pnp_solution", "⊢ True", "exact PNP.solution", "completion", "platform artifact"),
        ]
        good_sha = "0" * 64
        base_stats = {"selected_rows": 1, "total_gamma": 1, "pool_rows": 1, "max_gamma": 1, "celf_evals": 0, "celf_skip_frac": 0.0, "cpu_sec": 0.0}
        base_meta = {"seed": 42, "max_seq_len": 128, "ratio": 0.25, "pad": 0, "craig_coreset": False, "craig_budget": 1.0, "dataset_sha256": good_sha, "stats": base_stats}
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            clean_sft = root / "clean_sft.jsonl"
            clean_sft.write_text(json.dumps({"prompt": "⊢ True", "completion": "trivial"}) + "\n", encoding="utf-8")
            for name, prompt, completion, field, kind in cases:
                pat = rf"Pure-math LoRA hygiene rejected .* {kind}.* in {field}"
                with self.subTest(case=name, schema="prompt_completion"):
                    p = root / f"pc_{name}.jsonl"
                    p.write_text("\n" + json.dumps({"prompt": prompt, "completion": completion}) + "\n", encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, pat):
                        train.load_proof_body_rows(p)
                with self.subTest(case=name, schema="diff"):
                    p = root / f"diff_{name}.jsonl"
                    p.write_text(json.dumps({"failed_code": prompt, "repaired_code": completion}) + "\n", encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, pat):
                        train.load_proof_body_rows(p)
                with self.subTest(case=name, schema="infotree"):
                    p = root / f"it_{name}.jsonl"
                    p.write_text(json.dumps({"module": "Mathlib.Foo", "goals_before": prompt, "tactic": completion}) + "\n", encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, pat):
                        train.info_pool(p, 5, seed=42)
                with self.subTest(case=name, schema="coreset_replay"):
                    p = root / f"cs_{name}.jsonl"
                    # Intentionally omit optional 'module' key to verify prompt-only header/directive rejection
                    p.write_text(json.dumps({
                        "prompt": prompt,
                        "completion": completion,
                        "source": "infotree",
                        "gamma": 1,
                        "_metadata": base_meta,
                    }) + "\n", encoding="utf-8")
                    tok_spy = mock.Mock(pad_token_id=0)
                    args = SimpleNamespace(
                        train_jsonl=str(clean_sft), val_jsonl=str(clean_sft),
                        load_coreset=str(p), infotree_jsonl="", infotree_ratio=0.25,
                        craig_coreset=False, craig_budget=1.0, craig_pool_size=5,
                        save_coreset=None, max_seq_len=128, seed=42,
                    )
                    with self.assertRaisesRegex(ValueError, pat):
                        train.prepare_data(args, tok=tok_spy)
                    tok_spy.apply_chat_template.assert_not_called()

    def test_clean_zero_hash_raw_and_quoted_identifiers_across_ingestion_shapes(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for idx, prompt in enumerate(('#check r"foo\\"', '#check «valid_name»')):
                with self.subTest(prompt=prompt):
                    self.assertIsNone(train.check_pure_math_row(prompt, 'trivial'))
                    sft = root / f'clean_sft_{idx}.jsonl'
                    diff = root / f'clean_diff_{idx}.jsonl'
                    info = root / f'clean_info_{idx}.jsonl'
                    saved = root / f'clean_cs_{idx}.jsonl'
                    sft.write_text(json.dumps({'prompt': prompt, 'completion': 'trivial'}) + '\n', encoding='utf-8')
                    diff.write_text(json.dumps({'failed_code': prompt, 'repaired_code': 'trivial'}) + '\n', encoding='utf-8')
                    info.write_text(json.dumps({'module': 'Mathlib.Foo', 'goals_before': prompt, 'tactic': 'trivial'}) + '\n', encoding='utf-8')
                    self.assertEqual(len(train.load_proof_body_rows(sft)), 1)
                    self.assertEqual(len(train.load_proof_body_rows(diff)), 1)
                    self.assertEqual(len(train.info_pool(info, 1, seed=42)), 1)
                    args = SimpleNamespace(
                        train_jsonl=str(sft), val_jsonl=str(sft), load_coreset=None,
                        infotree_jsonl=str(info), infotree_ratio=0.25,
                        craig_coreset=False, craig_budget=1.0, craig_pool_size=5,
                        save_coreset=str(saved), max_seq_len=512, seed=42,
                    )
                    tok = self._dummy_tok()
                    before, _, _ = train.prepare_data(args, tok)
                    args.load_coreset = str(saved)
                    args.save_coreset = None
                    args.infotree_jsonl = ''
                    after, _, _ = train.prepare_data(args, tok)
                    self.assertEqual(before, after)

    def test_near_limit_alphabetic_json_key_diagnostics_are_bounded(self):
        script = (
            'import sys, tempfile\n'
            'from pathlib import Path\n'
            f'sys.path.insert(0, {str(Path(train.__file__).resolve().parent)!r})\n'
            'import train_lora as t\n'
            'with tempfile.TemporaryDirectory() as td:\n'
            '    p = Path(td) / "large.jsonl"\n'
            '    n = min(500000, (t.MAX_JSONL_LINE_BYTES - 128) // 2)\n'
            '    key = "A" * n\n'
            '    for raw, expected in ((\'{"prompt":"x","completion":"rfl","\' + key + \'":1}\', "unsupported SFT schema keys"),\n'
            '                          (\'{"\' + key + \'":1,"\' + key + \'":2}\', "duplicate JSON key")):\n'
            '        p.write_text(raw + "\\n", encoding="utf-8")\n'
            '        try:\n'
            '            t.load_proof_body_rows(p)\n'
            '        except ValueError as exc:\n'
            '            msg = str(exc)\n'
            '            if expected not in msg or len(msg) > 2048 or "A" * 1024 in msg:\n'
            '                raise AssertionError(msg[:2048])\n'
            '        else:\n'
            '            raise AssertionError("large malformed key accepted")\n'
        )
        result = subprocess.run(
            [sys.executable, '-I', '-c', script], capture_output=True, text=True, timeout=10,
        )
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_platform_artifact_diagnostic_never_echoes_url_userinfo(self):
        marker = 'Def_Marker'
        url = 'https' + '://' + 'alice:' + marker + '@host.invalid/'
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / 'url_prompt.jsonl'
            p.write_text(json.dumps({'prompt': url, 'completion': 'trivial'}) + '\n', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'platform artifact') as cm:
                train.load_proof_body_rows(p)
            self.assertNotIn(marker, str(cm.exception))
            self.assertNotIn('alice:', str(cm.exception))
            self.assertIsNone(cm.exception.__cause__)

    def test_linear_scanner_and_post_escape_diagnostic_bounds(self):
        adversarial = ("import " * 30000) + "Mathlib"
        self.assertIsNone(train.check_pure_math_row(adversarial, "rfl"))
        self.assertTrue(train._has_platform_namespace_directive(("import " * 2000) + "all Definitions"))
        self.assertTrue(train._has_platform_namespace_directive(("open " * 2000) + "_root_.«Definitions»"))
        ctrl_key = "\x00\x01\n\t" * 30
        rendered = train._clip_excerpt(ctrl_key)
        self.assertLessEqual(len(rendered), train.MAX_DIAG_EXCERPT)
        long_ident = "Def_" + ("X" * 200)
        reason = train.check_pure_math_row(long_ident, "rfl")
        self.assertIsNotNone(reason)
        self.assertLessEqual(len(train._clip_excerpt(long_ident)), train.MAX_DIAG_EXCERPT)
        self.assertNotIn("X" * 80, reason)

        # Full rendered diagnostic policy: escaped newlines/ANSI, redacted URL userinfo, bounded path, no unsafe cause chain
        with tempfile.TemporaryDirectory() as td:
            marker_one = 'sample_val_one'
            fake_url_1 = "https" + "://" + "u" + ":" + marker_one + "@host.invalid/"
            weird_name = "bad\n\x1b[31m" + fake_url_1 + ("z" * 120) + ".jsonl"
            missing_weird = os.path.join(td, weird_name)
            with self.assertRaises(ValueError) as cm:
                train.load_proof_body_rows(missing_weird)
            msg = str(cm.exception)
            self.assertNotIn("\n", msg)
            self.assertNotIn("\x1b", msg)
            self.assertNotIn(marker_one, msg)
            self.assertNotIn("z" * 80, msg)
            self.assertIsNone(cm.exception.__cause__)
            # Same check for malformed JSON diagnostics with URL userinfo in error path
            marker_two = 'sample_val_two'
            fake_url_2 = "https" + "://" + "alice" + ":" + marker_two + "@example.invalid/a"
            p_url = Path(td) / 'https___x.jsonl'
            p_url.write_bytes(f'{{"{fake_url_2}":1,"{fake_url_2}":2}}\n'.encode("utf-8"))
            with self.assertRaises(ValueError) as cm2:
                train.load_proof_body_rows(p_url)
            self.assertNotIn(marker_two, str(cm2.exception))
            self.assertNotIn("\n", str(cm2.exception))
            self.assertIsNone(cm2.exception.__cause__)

    def test_unsound_completions_and_strict_sft_schemas_rejected(self):
        bad_completions = [
            "sorry",
            "by admit",
            "exact sorryAx _",
            "native_decide",
            "axiom bad : False",
            "/- declaration -/ axiom bad : False",
            "private axiom bad : False",
            "protected axiom bad : False",
            "unsafe def foo := 0",
        ]
        with tempfile.TemporaryDirectory() as td:
            for idx, comp in enumerate(bad_completions):
                with self.subTest(comp=comp):
                    p = Path(td) / f"unsound_{idx}.jsonl"
                    p.write_text(json.dumps({"prompt": "theorem t : True := by sorry", "completion": comp}) + "\n", encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, "Pure-math LoRA hygiene rejected.*line 1: unsound token"):
                        train.load_proof_body_rows(p)

            exact_p = Path(td) / "exact_field.jsonl"
            exact_p.write_text(json.dumps({"prompt": "a" * train.MAX_FIELD_CHARS, "completion": "rfl"}) + "\n", encoding="utf-8")
            self.assertEqual(len(train.load_proof_body_rows(exact_p)), 1)

            malformed_records = [
                ("extra_key_sft", {"prompt": "⊢ True", "completion": "trivial", "module": "Definitions.Foo"}, "unsupported SFT schema keys"),
                ("null_prompt", {"prompt": None, "completion": "trivial"}, "non-string prompt"),
                ("null_completion", {"prompt": "⊢ True", "completion": None}, "non-string completion"),
                ("blank_prompt", {"prompt": "   ", "completion": "trivial"}, "blank prompt"),
                ("blank_completion", {"prompt": "⊢ True", "completion": "\n  "}, "blank completion"),
                ("int_completion", {"prompt": "⊢ True", "completion": 123}, "non-string completion"),
                ("missing_completion", {"prompt": "⊢ True"}, "unsupported SFT schema keys"),
                ("missing_repaired", {"failed_code": "⊢ True"}, "unsupported SFT schema keys"),
                ("ambiguous_schema", {"prompt": "a", "completion": "b", "failed_code": "c", "repaired_code": "d"}, "unsupported SFT schema keys"),
                ("unsupported_schema", {"foo": "bar"}, "unsupported SFT schema keys"),
                ("non_object", ["not", "an", "object"], "expected JSON object"),
                ("oversized_prompt", {"prompt": "a" * (train.MAX_FIELD_CHARS + 1), "completion": "trivial"}, "oversized prompt"),
            ]
            for name, rec, pat in malformed_records:
                with self.subTest(malformed=name):
                    p = Path(td) / f"mal_{name}.jsonl"
                    p.write_text(json.dumps(rec) + "\n", encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, pat):
                        train.load_proof_body_rows(p)

    def test_strict_jsonl_exact_byte_blank_line_and_regular_file_guards_across_all_three_paths(self):
        nested = "[" * (train.MAX_JSON_DEPTH + 2) + "1" + "]" * (train.MAX_JSON_DEPTH + 2)
        bad_raw_cases = [
            ("dup_key", b'{"prompt":"x","completion":"sorry","completion":"trivial"}\n', "duplicate JSON key"),
            ("nan_const", b'{"prompt":"x","completion":"trivial","v":NaN}\n', "nonstandard JSON constant"),
            ("overflow_float", b'{"prompt":"x","completion":"trivial","v":1e9999}\n', "non-finite JSON float"),
            ("pos_underflow_float", b'{"prompt":"x","completion":"trivial","v":1e-9999}\n', "underflowing JSON float"),
            ("neg_underflow_float", b'{"prompt":"x","completion":"trivial","v":-1e-9999}\n', "underflowing JSON float"),
            ("oversized_float_lexeme", b'{"prompt":"x","completion":"trivial","v":0.' + (b"1" * (train.MAX_FLOAT_CHARS + 1)) + b'}\n', "exceeds .* chars"),
            ("oversized_int", b'{"prompt":"x","completion":"trivial","v":' + (b"9" * (train.MAX_INT_DIGITS + 1)) + b'}\n', "exceeds .* digits"),
            ("deep_nesting", b'{"a":' + nested.encode("ascii") + b'}\n', "JSON nesting exceeds"),
            ("utf16_bytes", '{"prompt":"x","completion":"trivial"}\n'.encode("utf-16"), "invalid UTF-8"),
            ("non_json_ws_vt", b"\x0b\n", "invalid JSON"),
            ("non_json_ws_ff", b"\x0c\n", "invalid JSON"),
            ("oversized_ws", (b" " * (train.MAX_JSONL_LINE_BYTES + 1)) + b"\n", "exceeds"),
            ("oversized_unterminated", b'{"prompt":"' + (b"a" * (train.MAX_JSONL_LINE_BYTES + 5)), "exceeds"),
            ("surrogate_escape", b'{"prompt":"\\ud800","completion":"trivial"}\n', "invalid Unicode scalar"),
        ]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            clean_sft = root / "clean_sft.jsonl"
            clean_sft.write_text(json.dumps({"prompt": "⊢ True", "completion": "trivial"}) + "\n", encoding="utf-8")
            for name, raw, pat in bad_raw_cases:
                p = root / f"raw_{name}.jsonl"
                p.write_bytes(raw)
                with self.subTest(path="sft", case=name):
                    with self.assertRaisesRegex(ValueError, pat):
                        train.load_proof_body_rows(p)
                with self.subTest(path="infotree", case=name):
                    with self.assertRaisesRegex(ValueError, pat):
                        train.info_pool(p, 5, seed=42)
                with self.subTest(path="coreset", case=name):
                    args = SimpleNamespace(
                        train_jsonl=str(clean_sft), val_jsonl=str(clean_sft),
                        load_coreset=str(p), infotree_jsonl="", infotree_ratio=0.25,
                        craig_coreset=False, craig_budget=1.0, craig_pool_size=5,
                        save_coreset=None, max_seq_len=128, seed=42,
                    )
                    with self.assertRaisesRegex(ValueError, pat):
                        train.prepare_data(args, tok=self._dummy_tok())

            # True exact MAX_JSONL_LINE_BYTES boundary (limit-1, exact limit, limit+1, with/without \n) across all 3 loaders
            tok = self._dummy_tok()
            cs_ref = root / "cs_ref.jsonl"
            it_ref = root / "it_ref.jsonl"
            it_obj = {"module": "Mathlib.Foo", "goals_before": "⊢ True", "tactic": "trivial"}
            it_ref.write_text(json.dumps(it_obj) + "\n", encoding="utf-8")
            train.prepare_data(
                SimpleNamespace(
                    train_jsonl=str(clean_sft), val_jsonl=str(clean_sft),
                    load_coreset=None, infotree_jsonl=str(it_ref), infotree_ratio=0.25,
                    craig_coreset=False, craig_pool_size=5, craig_budget=1.0,
                    save_coreset=str(cs_ref), max_seq_len=512, seed=42,
                ),
                tok,
            )
            cs_base = cs_ref.read_bytes().rstrip(b"\n")
            sft_base = json.dumps({"prompt": "⊢ True", "completion": "rfl"}).encode("utf-8")
            it_base = json.dumps(it_obj).encode("utf-8")

            def pad_to_exact(base_bytes, target_len, trailing_nl):
                nl = b"\n" if trailing_nl else b""
                pad = target_len - len(base_bytes) - len(nl)
                self.assertGreater(pad, 0)
                out = (b" " * pad) + base_bytes + nl
                self.assertEqual(len(out), target_len)
                return out

            limit = train.MAX_JSONL_LINE_BYTES
            for trailing_nl in (True, False):
                for delta, should_pass in ((-1, True), (0, True), (1, False)):
                    target = limit + delta
                    with self.subTest(loader="sft", delta=delta, nl=trailing_nl):
                        p = root / f"bnd_sft_{delta}_{trailing_nl}.jsonl"
                        p.write_bytes(pad_to_exact(sft_base, target, trailing_nl))
                        if should_pass:
                            self.assertEqual(len(train.load_proof_body_rows(p)), 1)
                        else:
                            with self.assertRaisesRegex(ValueError, "exceeds"):
                                train.load_proof_body_rows(p)
                    with self.subTest(loader="infotree", delta=delta, nl=trailing_nl):
                        p = root / f"bnd_it_{delta}_{trailing_nl}.jsonl"
                        p.write_bytes(pad_to_exact(it_base, target, trailing_nl))
                        if should_pass:
                            self.assertEqual(len(train.info_pool(p, 5, seed=42)), 1)
                        else:
                            with self.assertRaisesRegex(ValueError, "exceeds"):
                                train.info_pool(p, 5, seed=42)
                    with self.subTest(loader="coreset", delta=delta, nl=trailing_nl):
                        p = root / f"bnd_cs_{delta}_{trailing_nl}.jsonl"
                        p.write_bytes(pad_to_exact(cs_base, target, trailing_nl))
                        c_args = SimpleNamespace(
                            train_jsonl=str(clean_sft), val_jsonl=str(clean_sft),
                            load_coreset=str(p), infotree_jsonl="", infotree_ratio=0.25,
                            craig_coreset=False, craig_budget=1.0, craig_pool_size=5,
                            save_coreset=None, max_seq_len=512, seed=42,
                        )
                        if should_pass:
                            bins, _, _ = train.prepare_data(c_args, tok)
                            self.assertTrue(bins)
                        else:
                            with self.assertRaisesRegex(ValueError, "exceeds"):
                                train.prepare_data(c_args, tok)

            # Blank-line physical-line budget across ALL THREE loaders (exact limit & limit+1)
            with mock.patch.object(train, "MAX_DATASET_PHYSICAL_LINES", 5):
                sft_ok = root / "bl_sft_ok.jsonl"
                sft_ok.write_bytes(b"\n\n\n\n" + sft_base + b"\n")
                self.assertEqual(len(train.load_proof_body_rows(sft_ok)), 1)
                sft_bad = root / "bl_sft_bad.jsonl"
                sft_bad.write_bytes(b"\n\n\n\n\n" + sft_base + b"\n")
                with self.assertRaisesRegex(ValueError, "physical lines"):
                    train.load_proof_body_rows(sft_bad)

                it_ok = root / "bl_it_ok.jsonl"
                it_ok.write_bytes(b"\n\n\n\n" + it_base + b"\n")
                self.assertEqual(len(train.info_pool(it_ok, 5, seed=42)), 1)
                it_bad = root / "bl_it_bad.jsonl"
                it_bad.write_bytes(b"\n\n\n\n\n\n")
                with self.assertRaisesRegex(ValueError, "physical lines"):
                    train.info_pool(it_bad, 5, seed=42)

                # In prepare_data, shared budget spans train(1 line) + coreset(3 lines) + val(1 line) = 5 lines
                cs_ok = root / "bl_cs_ok.jsonl"
                cs_ok.write_bytes(b"\n\n" + cs_base + b"\n")
                bins_ok, _, _ = train.prepare_data(
                    SimpleNamespace(
                        train_jsonl=str(clean_sft), val_jsonl=str(clean_sft),
                        load_coreset=str(cs_ok), infotree_jsonl="", infotree_ratio=0.25,
                        craig_coreset=False, craig_budget=1.0, craig_pool_size=5,
                        save_coreset=None, max_seq_len=512, seed=42,
                    ),
                    tok,
                )
                self.assertTrue(bins_ok)
                cs_bad = root / "bl_cs_bad.jsonl"
                cs_bad.write_bytes(b"\n\n\n" + cs_base + b"\n")
                with self.assertRaisesRegex(ValueError, "physical lines"):
                    train.prepare_data(
                        SimpleNamespace(
                            train_jsonl=str(clean_sft), val_jsonl=str(clean_sft),
                            load_coreset=str(cs_bad), infotree_jsonl="", infotree_ratio=0.25,
                            craig_coreset=False, craig_budget=1.0, craig_pool_size=5,
                            save_coreset=None, max_seq_len=512, seed=42,
                        ),
                        tok,
                    )

            # Shared run-wide aggregate record, physical-line, byte, and val hygiene checks strictly BEFORE tokenization
            two_sft = root / "two_sft.jsonl"
            two_bytes = sft_base + b"\n" + sft_base + b"\n"
            two_sft.write_bytes(two_bytes)
            with mock.patch.object(train, "MAX_DATASET_RECORDS", 3):
                self.assertEqual(len(train.load_proof_body_rows(two_sft)), 2)
                tok_spy = mock.Mock(pad_token_id=0)
                with self.assertRaisesRegex(ValueError, "exceeds 3 records"):
                    train.prepare_data(
                        SimpleNamespace(
                            train_jsonl=str(two_sft), val_jsonl=str(two_sft),
                            load_coreset=None, infotree_jsonl="", infotree_ratio=0.0,
                            save_coreset=None, max_seq_len=512, seed=42,
                        ),
                        tok_spy,
                    )
                tok_spy.apply_chat_template.assert_not_called()

            # Aggregate byte budget boundary: exact sum passes, sum-1 rejects BEFORE tokenization
            exact_agg_bytes = len(two_bytes) * 2
            with mock.patch.object(train, "MAX_DATASET_BYTES", exact_agg_bytes):
                bins_b, _, _ = train.prepare_data(
                    SimpleNamespace(
                        train_jsonl=str(two_sft), val_jsonl=str(two_sft),
                        load_coreset=None, infotree_jsonl="", infotree_ratio=0.0,
                        save_coreset=None, max_seq_len=512, seed=42,
                    ),
                    tok,
                )
                self.assertTrue(bins_b)
            with mock.patch.object(train, "MAX_DATASET_BYTES", exact_agg_bytes - 1):
                tok_spy = mock.Mock(pad_token_id=0)
                with self.assertRaisesRegex(ValueError, f"exceeds {exact_agg_bytes - 1} bytes"):
                    train.prepare_data(
                        SimpleNamespace(
                            train_jsonl=str(two_sft), val_jsonl=str(two_sft),
                            load_coreset=None, infotree_jsonl="", infotree_ratio=0.0,
                            save_coreset=None, max_seq_len=512, seed=42,
                        ),
                        tok_spy,
                    )
                tok_spy.apply_chat_template.assert_not_called()

            # Aggregate physical-line overflow across train + val rejects BEFORE tokenization
            with mock.patch.object(train, "MAX_DATASET_PHYSICAL_LINES", 3):
                tok_spy = mock.Mock(pad_token_id=0)
                with self.assertRaisesRegex(ValueError, "exceeds 3 physical lines"):
                    train.prepare_data(
                        SimpleNamespace(
                            train_jsonl=str(two_sft), val_jsonl=str(two_sft),
                            load_coreset=None, infotree_jsonl="", infotree_ratio=0.0,
                            save_coreset=None, max_seq_len=512, seed=42,
                        ),
                        tok_spy,
                    )
                tok_spy.apply_chat_template.assert_not_called()

            # Contaminated and malformed val_jsonl must reject strictly BEFORE tokenization
            for label, val_raw, pat in (
                ("val_contaminated", json.dumps({"prompt": "open Definitions\n⊢ True", "completion": "trivial"}).encode("utf-8") + b"\n", "platform artifact"),
                ("val_malformed", b'{"prompt":"x","completion":"trivial","k":NaN}\n', "nonstandard JSON constant"),
            ):
                with self.subTest(val_case=label):
                    vp = root / f"{label}.jsonl"
                    vp.write_bytes(val_raw)
                    tok_spy = mock.Mock(pad_token_id=0)
                    with self.assertRaisesRegex(ValueError, pat):
                        train.prepare_data(
                            SimpleNamespace(
                                train_jsonl=str(clean_sft), val_jsonl=str(vp),
                                load_coreset=None, infotree_jsonl="", infotree_ratio=0.0,
                                save_coreset=None, max_seq_len=512, seed=42,
                            ),
                            tok_spy,
                        )
                    tok_spy.apply_chat_template.assert_not_called()

            # Final symlink, intermediate ancestor symlink, '..' traversal, and subprocess-bounded FIFO across ALL THREE paths
            sym = root / "link.jsonl"
            sym.symlink_to(clean_sft)
            real_sub = root / "real_sub"
            real_sub.mkdir()
            sub_clean = real_sub / "ok.jsonl"
            sub_clean.write_text(clean_sft.read_text(encoding="utf-8"), encoding="utf-8")
            sym_anc = root / "sym_anc"
            sym_anc.symlink_to(real_sub)
            anc_file = sym_anc / "ok.jsonl"
            dotdot_file = real_sub / ".." / "clean_sft.jsonl"

            for label, bad_path in (("symlink", sym), ("ancestor_symlink", anc_file), ("dotdot", dotdot_file)):
                with self.subTest(kind=label, path="sft"):
                    with self.assertRaises(ValueError):
                        train.load_proof_body_rows(bad_path)
                with self.subTest(kind=label, path="infotree"):
                    with self.assertRaises(ValueError):
                        train.info_pool(bad_path, 5, seed=42)
                with self.subTest(kind=label, path="coreset"):
                    args = SimpleNamespace(
                        train_jsonl=str(clean_sft), val_jsonl=str(clean_sft),
                        load_coreset=str(bad_path), infotree_jsonl="", infotree_ratio=0.25,
                        craig_coreset=False, craig_budget=1.0, craig_pool_size=5,
                        save_coreset=None, max_seq_len=512, seed=42,
                    )
                    with self.assertRaises(ValueError):
                        train.prepare_data(args, tok=tok)

            # Run FIFO checks in an isolated child process with explicit timeout/kill so O_NONBLOCK regressions cannot hang
            fifo = root / "pipe.jsonl"
            os.mkfifo(fifo)
            fifo_script = (
                "import sys, types; "
                f"sys.path.insert(0, {str(Path(train.__file__).resolve().parent)!r}); "
                "import train_lora as t\n"
                "p, clean = sys.argv[1], sys.argv[2]\n"
                "for fn in ("
                "lambda: t.load_proof_body_rows(p), "
                "lambda: t.info_pool(p, 5, seed=42), "
                "lambda: t.prepare_data(types.SimpleNamespace(train_jsonl=clean, val_jsonl=clean, load_coreset=p, infotree_jsonl='', infotree_ratio=0.25, craig_coreset=False, craig_budget=1.0, craig_pool_size=5, save_coreset=None, max_seq_len=512, seed=42), types.SimpleNamespace(pad_token_id=0))"
                "):\n"
                "    try:\n"
                "        fn()\n"
                "        raise SystemExit(2)\n"
                "    except ValueError:\n"
                "        pass\n"
            )
            procs = []
            try:
                proc = subprocess.Popen(
                    [sys.executable, "-I", "-c", fifo_script, str(fifo), str(clean_sft)],
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                )
                procs.append(proc)
                out, err = proc.communicate(timeout=10.0)
            except subprocess.TimeoutExpired:
                self.fail("FIFO input check hung instead of failing closed with O_NONBLOCK")
            finally:
                for child in procs:
                    if child.poll() is None:
                        child.kill()
                    try:
                        child.communicate(timeout=5.0)
                    except Exception:
                        pass
                    for stream in (child.stdout, child.stderr):
                        if stream is not None and not stream.closed:
                            stream.close()
            self.assertEqual(proc.returncode, 0, f"FIFO child failed: {out}\n{err}")

    def test_info_pool_accepts_tactic_mine_exporter_schema(self):
        base = {
            "module": "Mathlib.Data.Nat.Basic",
            "decl_name": "example_true",
            "goals_before": ["⊢ True"],
            "tactic": "trivial",
            "constants_used": ["True.intro"],
            "line": 12,
            "col": 0,
            "sha256": "0123456789abcdef" * 4,
        }
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "tactic_mine.jsonl"
            for name, goals_after in (
                ("closing", []),
                ("remaining", ["⊢ True"]),
                ("string", "⊢ True"),
                ("empty_string", ""),
            ):
                with self.subTest(case=name):
                    rec = {**base, "goals_after": goals_after}
                    if goals_after:
                        rec.update(goals_before=["⊢ True ∧ True"], tactic="constructor <;> try assumption")
                    p.write_text(json.dumps(rec) + "\n", encoding="utf-8")
                    train.info_pool(p, 10, seed=42)

    def test_info_pool_strict_schema_cumulative_budgets_and_mixed_dataset(self):
        good_line = json.dumps({
            "module": "Mathlib.Foo",
            "decl_name": "bar",
            "goals_before": "⊢ True",
            "tactic": "trivial",
        }) + "\n"
        cases = [
            ("bare_definitions_module", {"module": "Definitions", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("bare_definitions_trailing_ws", {"module": "Definitions ", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("root_definitions_module", {"module": "_root_.Definitions", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("bare_oma_module", {"module": "OMAStatements", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("root_oma_module", {"module": "_root_.OMAStatements", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("quoted_oma_module", {"module": "«OMAStatements»", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("quoted_root_oma_module", {"module": "«_root_».«OMAStatements»", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("bare_pnp_module", {"module": "PnpStatements", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("root_pnp_module", {"module": "_root_.PnpStatements", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("quoted_pnp_module", {"module": "«PnpStatements»", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("quoted_root_pnp_module", {"module": "«_root_».«PnpStatements»", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("module_bare_ns", {"module": "Definitions.Foo", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial"}, "module"),
            ("decl_name_def", {"module": "Mathlib.Foo", "decl_name": "Def_Marker.bar", "goals_before": "⊢ True", "tactic": "trivial"}, "decl_name"),
            ("goals_contaminated", {"module": "Mathlib.Foo", "decl_name": "bar", "goals_before": ["⊢ Def_Marker"], "tactic": "trivial"}, "prompt"),
            ("tactic_unsound", {"module": "Mathlib.Foo", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "/- c -/ axiom a : False"}, "completion"),
            ("const_contaminated", {"module": "Mathlib.Foo", "decl_name": "bar", "goals_before": "⊢ True", "tactic": "trivial", "constants_used": ["Def_Foo.x"]}, "constants_used"),
            ("unexpected_key", {"module": "Mathlib.Foo", "goals_before": "⊢ True", "tactic": "trivial", "extra": 1}, "unexpected InfoTree keys"),
            ("missing_tactic", {"module": "Mathlib.Foo", "goals_before": "⊢ True"}, "missing required tactic"),
            ("blank_tactic", {"module": "Mathlib.Foo", "goals_before": "⊢ True", "tactic": "   "}, "blank tactic"),
            ("empty_goals_list", {"module": "Mathlib.Foo", "goals_before": [], "tactic": "trivial"}, "empty goals_before"),
            ("dict_goals", {"module": "Mathlib.Foo", "goals_before": {"⊢ True": 123}, "tactic": "trivial"}, "invalid goals_before"),
            ("too_many_goals", {"module": "Mathlib.Foo", "goals_before": ["a"] * (train.MAX_INFOTREE_GOALS + 1), "tactic": "trivial"}, "exceeds"),
            ("too_many_consts", {"module": "Mathlib.Foo", "goals_before": "⊢ True", "tactic": "trivial", "constants_used": ["c"] * (train.MAX_INFOTREE_CONSTANTS + 1)}, "invalid constants_used"),
            ("too_many_features", {"module": "Mathlib.Foo", "goals_before": " ".join(["x"] * (train.MAX_INFOTREE_FEATURES + 2)), "tactic": "trivial"}, "InfoTree features exceed"),
            ("oversized_padded_tactic", {"module": "Mathlib.Foo", "goals_before": "⊢ True", "tactic": (" " * train.MAX_FIELD_CHARS) + "rfl"}, "oversized tactic"),
            ("template_pushes_prompt_over_limit", {"module": "Mathlib.Foo", "goals_before": "a" * train.MAX_FIELD_CHARS, "tactic": "rfl"}, "oversized prompt"),
            ("falsey_module", {"module": False, "goals_before": "⊢ True", "tactic": "trivial"}, "non-string module"),
            ("null_decl_name", {"module": "Mathlib.Foo", "decl_name": None, "goals_before": "⊢ True", "tactic": "trivial"}, "non-string decl_name"),
            ("int_tactic", {"module": "Mathlib.Foo", "goals_before": "⊢ True", "tactic": 0}, "non-string tactic"),
        ]
        # Producer-shaped tactic-mine InfoTree record.
        producer_row = {
            "module": "Mathlib.Foo",
            "decl_name": "Mathlib.Foo.true_example",
            "line": 12,
            "col": 4,
            "goals_before": ["⊢ True"],
            "tactic": "trivial",
            "goals_after": [],
            "sha256": "0123456789abcdef" * 4,
            "constants_used": ["True.intro"],
        }
        for field in ("line", "col"):
            for label, value in (
                ("negative", -1),
                ("bool", True),
                ("str", "12"),
            ):
                cases.append((f"{field}_{label}", {**producer_row, field: value}, field))
        for label, value in (
            ("uppercase", "ABCDEF0123456789" * 4),
            ("too_short", "a" * 63),
            ("too_long", "a" * 65),
            ("non_str", 123),
        ):
            cases.append((f"sha256_{label}", {**producer_row, "sha256": value}, "sha256"))
        for label, value in (
            ("dict", {"⊢ True": 123}),
            ("non_str_item", ["⊢ True", 123]),
            ("too_many", ["⊢ True"] * (train.MAX_INFOTREE_GOALS + 1)),
            ("oversized", ["a" * (train.MAX_FIELD_CHARS + 1)]),
        ):
            cases.append((f"goals_after_{label}", {**producer_row, "goals_after": value}, "goals_after"))
        for label, value in (
            ("marker", ["⊢ Def_Marker"]),
            ("open_defs", "open Definitions"),
        ):
            cases.append((f"goals_after_{label}", {**producer_row, "goals_after": value}, r".+"))
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for name, rec, expected in cases:
                with self.subTest(case=name):
                    p = root / f"info_{name}.jsonl"
                    p.write_text(good_line + json.dumps(rec) + "\n", encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, rf"Pure-math LoRA hygiene rejected.*line 2.*{expected}"):
                        train.info_pool(p, 10, seed=42)

            for field in ("line", "col"):
                with self.subTest(case=f"{field}_too_many_digits"):
                    rec = {**producer_row, field: 10**32}
                    p = root / f"info_{field}_too_many_digits.jsonl"
                    p.write_text(good_line + json.dumps(rec) + "\n", encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, r"invalid JSON.*line 2.*JSON integer exceeds 32 digits"):
                        train.info_pool(p, 10, seed=42)

            # Accept tactic-mine rows with both closed and remaining goals.
            for name, tactic, goals_after in (
                ("closing", "trivial", []),
                ("remaining", "skip", ["⊢ True"]),
            ):
                with self.subTest(case=f"producer_{name}"):
                    rec = {**producer_row, "tactic": tactic, "goals_after": goals_after}
                    p = root / f"info_producer_{name}.jsonl"
                    p.write_text(json.dumps(rec) + "\n", encoding="utf-8")
                    pool = train.info_pool(p, 10, seed=42)
                    self.assertEqual(len(pool), 1)

            # Cumulative selected-feature budget must reject BEFORE Pass 2 feature materialization
            punct_line = json.dumps({
                "module": "Mathlib.Foo",
                "goals_before": "((((((",
                "tactic": "trivial",
            }) + "\n"  # 1 head + 6 punctuation tokens = 7 features/row
            cum_p = root / "cum_feat.jsonl"
            cum_p.write_text(punct_line * 4, encoding="utf-8")  # 28 total features
            orig_parse = train._parse_infotree_record
            pass2_calls = []

            def spy_parse(*a, **kw):
                if kw.get("build_features"):
                    pass2_calls.append(1)
                return orig_parse(*a, **kw)

            with mock.patch.object(train, "MAX_INFOTREE_TOTAL_FEATURES", 20), \
                    mock.patch.object(train, "_parse_infotree_record", side_effect=spy_parse):
                with self.assertRaisesRegex(ValueError, "selected features .* exceed 20"):
                    train.info_pool(cum_p, 4, seed=42)
                self.assertEqual(pass2_calls, [])

            # Independent pool size cap must reject BEFORE Pass 2
            with mock.patch.object(train, "MAX_INFOTREE_POOL_SIZE", 2), \
                    mock.patch.object(train, "_parse_infotree_record", side_effect=spy_parse):
                with self.assertRaisesRegex(ValueError, "selected pool exceeds 2"):
                    train.info_pool(cum_p, 3, seed=42)
                self.assertEqual(pass2_calls, [])

    def test_info_pool_detects_in_place_mutation_and_oversized_pass2(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "mut.jsonl"
            clean_line = json.dumps({
                "module": "Mathlib.Foo",
                "decl_name": "bar",
                "goals_before": "⊢ True",
                "tactic": "trivial",
            }) + "\n"
            poisoned_line = json.dumps({
                "module": "Mathlib.Foo",
                "decl_name": "bar",
                "goals_before": "⊢ True",
                "tactic": "sorry  ",
            }) + "\n"
            self.assertEqual(len(clean_line.encode("utf-8")), len(poisoned_line.encode("utf-8")))
            p.write_text(clean_line, encoding="utf-8")

            orig_sample = train.random.Random.sample

            def mutate_equal(rng_self, population, k):
                p.write_text(poisoned_line, encoding="utf-8")
                return orig_sample(rng_self, population, k)

            with mock.patch.object(train.random.Random, "sample", mutate_equal):
                with self.assertRaisesRegex(ValueError, "mutated between indexing and sampling.*line 1"):
                    train.info_pool(p, 10, seed=42)

            p.write_text(clean_line, encoding="utf-8")

            def mutate_oversized(rng_self, population, k):
                p.write_bytes(b"a" * (train.MAX_JSONL_LINE_BYTES + 10))
                return orig_sample(rng_self, population, k)

            with mock.patch.object(train.random.Random, "sample", mutate_oversized):
                with self.assertRaisesRegex(ValueError, "exceeds"):
                    train.info_pool(p, 10, seed=42)

    def test_coreset_replay_rejects_contaminated_malformed_and_pre_encoding(self):
        good_sha = "0" * 64
        base_stats = {"selected_rows": 1, "total_gamma": 1, "pool_rows": 1, "max_gamma": 1, "celf_evals": 0, "celf_skip_frac": 0.0, "cpu_sec": 0.0}
        base_meta = {"seed": 42, "max_seq_len": 128, "ratio": 0.25, "pad": 0, "craig_coreset": False, "craig_budget": 1.0, "dataset_sha256": good_sha, "stats": base_stats}
        craig_meta_base = {**base_meta, "craig_coreset": True, "craig_budget": 0.5}
        cases = [
            ("contaminated_prompt", [{"prompt": "import Definitions.Foo\n⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": base_meta}], {}, "platform artifact.*prompt"),
            ("unsound_completion", [{"prompt": "⊢ True", "completion": "sorry", "source": "infotree", "gamma": 1, "_metadata": base_meta}], {}, "unsound token.*completion"),
            ("contaminated_module", [{"prompt": "⊢ True", "completion": "trivial", "module": "Definitions ", "source": "infotree", "gamma": 1, "_metadata": base_meta}], {}, "platform artifact.*module"),
            ("unexpected_row_key", [{"prompt": "⊢ True", "completion": "trivial", "extra": "x", "source": "infotree", "gamma": 1, "_metadata": base_meta}], {}, "unexpected coreset keys"),
            ("unexpected_meta_key", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "rogue": 1}}], {}, "Invalid coreset metadata keys"),
            ("unexpected_stats_key", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "stats": {**base_stats, "rogue": 1}}}], {}, "Invalid coreset stats keys"),
            ("missing_max_gamma", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "stats": {k: v for k, v in base_stats.items() if k != "max_gamma"}}}], {}, "Missing coreset stats keys"),
            ("missing_celf_evals", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "stats": {k: v for k, v in base_stats.items() if k != "celf_evals"}}}], {}, "Missing coreset stats keys"),
            ("missing_celf_skip_frac", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "stats": {k: v for k, v in base_stats.items() if k != "celf_skip_frac"}}}], {}, "Missing coreset stats keys"),
            ("missing_cpu_sec", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "stats": {k: v for k, v in base_stats.items() if k != "cpu_sec"}}}], {}, "Missing coreset stats keys"),
            ("malformed_max_gamma_bool", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "stats": {**base_stats, "max_gamma": False}}}], {}, "Invalid coreset stat max_gamma"),
            ("malformed_cpu_sec_dict", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "stats": {**base_stats, "cpu_sec": {"bad": 1}}}}], {}, "Invalid coreset stat cpu_sec"),
            ("inconsistent_max_gamma", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**craig_meta_base, "stats": {**base_stats, "total_gamma": 2, "pool_rows": 2, "max_gamma": 2, "celf_evals": 2}}}], {"craig_coreset": True, "craig_budget": 0.5}, "Invalid coreset"),
            ("pigeonhole_max_gamma", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**craig_meta_base, "craig_budget": 0.4, "stats": {**base_stats, "selected_rows": 2, "total_gamma": 5, "pool_rows": 5, "max_gamma": 2, "celf_evals": 5}}}], {"craig_coreset": True, "craig_budget": 0.4}, "Invalid coreset stat max_gamma"),
            ("pool_exceeds_producer_cap", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**craig_meta_base, "stats": {**base_stats, "pool_rows": train.MAX_INFOTREE_POOL_SIZE + 1, "selected_rows": 1, "total_gamma": train.MAX_INFOTREE_POOL_SIZE + 1, "max_gamma": train.MAX_INFOTREE_POOL_SIZE + 1, "celf_evals": train.MAX_INFOTREE_POOL_SIZE + 1}}}], {"craig_coreset": True, "craig_budget": 0.5}, "Invalid coreset stat (total_gamma|pool_rows)"),
            # Impossible equal-shard count: pool=3000 -> shards=[1500, 1500], so sum(shard_ks) is always even, never 3
            ("equal_shards_odd_selected", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1500, "_metadata": {**craig_meta_base, "craig_budget": 0.001, "stats": {**base_stats, "pool_rows": 3000, "selected_rows": 3, "total_gamma": 3000, "max_gamma": 1500, "celf_evals": 4499, "celf_skip_frac": 0.0}}}], {"craig_coreset": True, "craig_budget": 0.001}, "Invalid coreset aggregate counts"),
            # Impossible shard-boundary gamma allocation: pool=1501 -> shards=[1500, 1], ks=[1, 1], so gammas MUST be [1500, 1], not [751, 750]
            (
                "impossible_shard_gamma_split",
                [
                    {"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 751, "_metadata": {**craig_meta_base, "craig_budget": 0.0005, "stats": {**base_stats, "pool_rows": 1501, "selected_rows": 2, "total_gamma": 1501, "max_gamma": 751, "celf_evals": 1501, "celf_skip_frac": 0.0}}},
                    {"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 750},
                ],
                {"craig_coreset": True, "craig_budget": 0.0005},
                "Invalid coreset shard gamma sum",
            ),
            ("one_row_nonzero_skip", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**craig_meta_base, "craig_budget": 1.0, "stats": {**base_stats, "pool_rows": 1, "selected_rows": 1, "total_gamma": 1, "max_gamma": 1, "celf_evals": 1, "celf_skip_frac": 0.5}}}], {"craig_coreset": True, "craig_budget": 1.0}, "Invalid coreset CRAIG-mode stats"),
            ("single_shard_wrong_skip", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**craig_meta_base, "stats": {**base_stats, "pool_rows": 4, "selected_rows": 2, "total_gamma": 4, "max_gamma": 3, "celf_evals": 4, "celf_skip_frac": 0.1}}}], {"craig_coreset": True, "craig_budget": 0.5}, "Invalid coreset CRAIG-mode stats"),
            ("tiny_skip_drift_rejected", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**craig_meta_base, "stats": {**base_stats, "pool_rows": 4, "selected_rows": 2, "total_gamma": 4, "max_gamma": 3, "celf_evals": 4, "celf_skip_frac": (1.0 - 4 / 7) + 1e-13}}}], {"craig_coreset": True, "craig_budget": 0.5}, "Invalid coreset CRAIG-mode stats"),
            ("excess_celf_evals", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "stats": {**base_stats, "celf_evals": 10**20}}}], {}, "Invalid coreset stat celf_evals"),
            ("uniform_nonzero_skip", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "stats": {**base_stats, "celf_evals": 0, "celf_skip_frac": 0.5}}}], {}, "Invalid coreset uniform-mode stats"),
            ("craig_evals_below_pool", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**craig_meta_base, "stats": {**base_stats, "pool_rows": 4, "total_gamma": 4, "selected_rows": 2, "max_gamma": 3, "celf_evals": 2}}}], {"craig_coreset": True, "craig_budget": 0.5}, "Invalid coreset CRAIG-mode stats"),
            ("craig_skip_one", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**craig_meta_base, "craig_budget": 1.0, "stats": {**base_stats, "celf_evals": 1, "celf_skip_frac": 1.0}}}], {"craig_coreset": True, "craig_budget": 1.0}, "Invalid coreset CRAIG-mode stats"),
            ("sha_trailing_lf", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "dataset_sha256": good_sha + "\n"}}], {}, "Invalid coreset metadata"),
            ("sha_trailing_crlf", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "dataset_sha256": good_sha + "\r\n"}}], {}, "Invalid coreset metadata"),
            ("sha_embedded_ws", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "dataset_sha256": ("0" * 32) + " " + ("0" * 31)}}], {}, "Invalid coreset metadata"),
            ("sha_uppercase", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "dataset_sha256": "A" * 64}}], {}, "Invalid coreset metadata"),
            ("sha_len_63", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "dataset_sha256": "0" * 63}}], {}, "Invalid coreset metadata"),
            ("sha_len_65", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "dataset_sha256": "0" * 65}}], {}, "Invalid coreset metadata"),
            ("missing_completion", [{"prompt": "⊢ True", "source": "infotree", "gamma": 1, "_metadata": base_meta}], {}, "missing required prompt or completion"),
            ("bool_stats", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": 1, "_metadata": {**base_meta, "stats": {**base_stats, "selected_rows": True}}}], {}, "Invalid coreset stat selected_rows"),
            ("bool_gamma", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": True, "_metadata": base_meta}], {}, "Invalid coreset"),
            ("row_gamma_exceeds_shard", [{"prompt": "⊢ True", "completion": "trivial", "source": "infotree", "gamma": train.CRAIG_SHARD_SIZE + 1, "_metadata": base_meta}], {}, "Invalid coreset"),
        ]
        # Raw-JSON precision/underflow/negative-zero/exact-ratio boundary cases
        raw_prefix = '{"prompt":"⊢ True","completion":"trivial","source":"infotree","gamma":1,"_metadata":{"seed":42,"max_seq_len":128,'
        raw_mid = ',"pad":0,"craig_coreset":false,"craig_budget":1.0,"dataset_sha256":"' + good_sha + '","stats":{'
        raw_numeric_cases = [
            ("neg_underflow_cpu", raw_prefix + '"ratio":0.25' + raw_mid + '"selected_rows":1,"total_gamma":1,"pool_rows":1,"max_gamma":1,"celf_evals":0,"celf_skip_frac":0.0,"cpu_sec":-1e-9999}}}\n', "underflowing JSON float"),
            ("pos_underflow_cpu", raw_prefix + '"ratio":0.25' + raw_mid + '"selected_rows":1,"total_gamma":1,"pool_rows":1,"max_gamma":1,"celf_evals":0,"celf_skip_frac":0.0,"cpu_sec":1e-9999}}}\n', "underflowing JSON float"),
            ("neg_zero_int_cpu", raw_prefix + '"ratio":0.25' + raw_mid + '"selected_rows":1,"total_gamma":1,"pool_rows":1,"max_gamma":1,"celf_evals":0,"celf_skip_frac":0.0,"cpu_sec":-0}}}\n', "negative zero JSON integer"),
            ("neg_zero_int_skip", raw_prefix + '"ratio":0.25' + raw_mid + '"selected_rows":1,"total_gamma":1,"pool_rows":1,"max_gamma":1,"celf_evals":0,"celf_skip_frac":-0,"cpu_sec":0.0}}}\n', "negative zero JSON integer"),
            ("neg_zero_dec_cpu", raw_prefix + '"ratio":0.25' + raw_mid + '"selected_rows":1,"total_gamma":1,"pool_rows":1,"max_gamma":1,"celf_evals":0,"celf_skip_frac":0.0,"cpu_sec":-0.0}}}\n', "Invalid coreset stat cpu_sec"),
            ("neg_zero_exp_skip", raw_prefix + '"ratio":0.25' + raw_mid + '"selected_rows":1,"total_gamma":1,"pool_rows":1,"max_gamma":1,"celf_evals":0,"celf_skip_frac":-0e0,"cpu_sec":0.0}}}\n', "Invalid coreset stat celf_skip_frac"),
            ("neg_zero_exp_ratio", raw_prefix + '"ratio":-0e0' + raw_mid + '"selected_rows":1,"total_gamma":1,"pool_rows":1,"max_gamma":1,"celf_evals":0,"celf_skip_frac":0.0,"cpu_sec":0.0}}}\n', "Invalid coreset metadata"),
            ("skip_above_one_precision", raw_prefix + '"ratio":0.25' + ',"pad":0,"craig_coreset":true,"craig_budget":1.0,"dataset_sha256":"' + good_sha + '","stats":{"selected_rows":1,"total_gamma":1,"pool_rows":1,"max_gamma":1,"celf_evals":1,"celf_skip_frac":1.00000000000000001,"cpu_sec":0.0}}}\n', "Invalid coreset stat celf_skip_frac"),
            ("ratio_rounds_to_one", raw_prefix + '"ratio":0.99999999999999999' + raw_mid + '"selected_rows":1,"total_gamma":1,"pool_rows":1,"max_gamma":1,"celf_evals":0,"celf_skip_frac":0.0,"cpu_sec":0.0}}}\n', "Invalid coreset metadata"),
            ("ratio_same_float_diff_decimal", raw_prefix + '"ratio":0.25000000000000001' + raw_mid + '"selected_rows":1,"total_gamma":1,"pool_rows":1,"max_gamma":1,"celf_evals":0,"celf_skip_frac":0.0,"cpu_sec":0.0}}}\n', "does not match active training settings"),
        ]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tr_p = root / "train.jsonl"
            clean = json.dumps({"prompt": "theorem t : True := by sorry", "completion": "trivial"}) + "\n"
            tr_p.write_text(clean, encoding="utf-8")
            for name, rows_list, extra_args, pat in cases:
                with self.subTest(case=name):
                    cs_p = root / f"cs_{name}.jsonl"
                    cs_p.write_text("".join(json.dumps(r) + "\n" for r in rows_list), encoding="utf-8")
                    tok_spy = mock.Mock(pad_token_id=0)
                    args = SimpleNamespace(
                        train_jsonl=str(tr_p),
                        val_jsonl=str(tr_p),
                        load_coreset=str(cs_p),
                        infotree_jsonl="",
                        infotree_ratio=0.25,
                        craig_coreset=extra_args.get("craig_coreset", False),
                        craig_budget=extra_args.get("craig_budget", 1.0),
                        craig_pool_size=extra_args.get("craig_pool_size", train.MAX_INFOTREE_POOL_SIZE),
                        save_coreset=None,
                        max_seq_len=128,
                        seed=42,
                    )
                    with self.assertRaisesRegex(ValueError, pat):
                        train.prepare_data(args, tok=tok_spy)
                    tok_spy.apply_chat_template.assert_not_called()

            for name, raw_text, pat in raw_numeric_cases:
                with self.subTest(raw_numeric=name):
                    cs_p = root / f"raw_{name}.jsonl"
                    cs_p.write_text(raw_text, encoding="utf-8")
                    tok_spy = mock.Mock(pad_token_id=0)
                    args = SimpleNamespace(
                        train_jsonl=str(tr_p),
                        val_jsonl=str(tr_p),
                        load_coreset=str(cs_p),
                        infotree_jsonl="",
                        infotree_ratio=0.25,
                        craig_coreset=False,
                        craig_budget=1.0,
                        craig_pool_size=5,
                        save_coreset=None,
                        max_seq_len=128,
                        seed=42,
                    )
                    if name == "skip_above_one_precision":
                        args.craig_coreset = True
                    with self.assertRaisesRegex(ValueError, pat):
                        train.prepare_data(args, tok=tok_spy)
                    tok_spy.apply_chat_template.assert_not_called()

            # Empty coreset save must fail closed without creating an empty file
            empty_out = root / "empty_coreset.jsonl"
            args_empty = SimpleNamespace(
                train_jsonl=str(tr_p),
                val_jsonl=str(tr_p),
                load_coreset=None,
                infotree_jsonl="",
                infotree_ratio=0.0,
                craig_coreset=False,
                craig_budget=1.0,
                craig_pool_size=5,
                save_coreset=str(empty_out),
                max_seq_len=128,
                seed=42,
            )
            with self.assertRaisesRegex(ValueError, "Cannot save empty coreset"):
                train.prepare_data(args_empty, tok=self._dummy_tok())
            self.assertFalse(empty_out.exists())

            with self.assertRaisesRegex(ValueError, "Cannot save empty coreset"):
                train._publish_coreset_atomic(empty_out, [], {})
            self.assertFalse(empty_out.exists())

    def test_replay_requested_sample_ceiling_and_zero_ratio_pre_encoding(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            sft = root / 'sft.jsonl'
            info = root / 'info.jsonl'
            sft.write_text(json.dumps({'prompt': '⊢ True', 'completion': 'trivial'}) + '\n', encoding='utf-8')
            info.write_text(''.join(json.dumps({
                'module': 'Mathlib.Foo', 'decl_name': f't{i}',
                'goals_before': f'⊢ {i} = {i}', 'tactic': 'rfl',
            }) + '\n' for i in range(4)), encoding='utf-8')

            for enabled, ceiling in ((False, 1), (True, 3)):
                with self.subTest(craig=enabled):
                    saved = root / f'saved_{enabled}.jsonl'
                    args = SimpleNamespace(
                        train_jsonl=str(sft), val_jsonl=str(sft),
                        load_coreset=None, save_coreset=str(saved),
                        infotree_jsonl=str(info), infotree_ratio=0.25,
                        craig_coreset=enabled, craig_budget=1.0,
                        craig_pool_size=3, seed=42, max_seq_len=512,
                    )
                    tok = self._dummy_tok()
                    def identity(rows):
                        return [[float(i == j) for j in range(len(rows))] for i in range(len(rows))]
                    with mock.patch.object(train, 'cosine_matrix', side_effect=identity):
                        before, _, metrics = train.prepare_data(args, tok)
                    self.assertEqual(metrics['coreset']['pool_rows'], ceiling)
                    args.save_coreset = None
                    args.load_coreset = str(saved)
                    args.infotree_jsonl = ''
                    with mock.patch.object(tok, 'apply_chat_template', wraps=tok.apply_chat_template) as spy:
                        after, _, _ = train.prepare_data(args, tok)
                        spy.assert_called()
                    self.assertEqual(before, after)
                    rows = [json.loads(line) for line in saved.read_text(encoding='utf-8').splitlines()]
                    meta = rows[0]['_metadata']
                    n = ceiling + 1
                    bad_stats = dict(meta['stats'], pool_rows=n, selected_rows=n,
                                     total_gamma=n, max_gamma=1, celf_evals=n if enabled else 0)
                    if enabled:
                        possible = n * n - n * (n - 1) // 2
                        bad_stats['celf_skip_frac'] = 1.0 - n / possible
                    bad_rows = [dict(rows[0], _metadata=dict(meta, stats=bad_stats))] + rows[1:]
                    bad_rows.append({k: v for k, v in rows[-1].items() if k != '_metadata'})
                    oversized = root / f'oversized_{enabled}.jsonl'
                    oversized.write_text(''.join(json.dumps(r) + '\n' for r in bad_rows), encoding='utf-8')
                    args.load_coreset = str(oversized)
                    spy = mock.Mock(pad_token_id=0)
                    with self.assertRaisesRegex(ValueError, 'pool_rows.*requested sample size'):
                        train.prepare_data(args, spy)
                    spy.apply_chat_template.assert_not_called()
                    zero = root / f'zero_{enabled}.jsonl'
                    rows[0]['_metadata'] = dict(meta, ratio=0.0)
                    zero.write_text(''.join(json.dumps(r) + '\n' for r in rows), encoding='utf-8')
                    args.load_coreset = str(zero)
                    args.infotree_ratio = 0.0
                    spy = mock.Mock(pad_token_id=0)
                    with self.assertRaisesRegex(ValueError, 'Invalid coreset metadata'):
                        train.prepare_data(args, spy)
                    spy.apply_chat_template.assert_not_called()

    def test_active_settings_strictly_validated_before_io_and_encoding(self):
        base = dict(
            train_jsonl='unused-sft', val_jsonl='unused-val', load_coreset='unused-replay',
            save_coreset=None, infotree_jsonl='', infotree_ratio=0.25,
            craig_coreset=False, craig_budget=1.0, craig_pool_size=5,
            max_seq_len=128, seed=42,
        )
        missing = object()
        cases = {
            'seed': (missing, None, True, 1.5, 10 ** 32),
            'max_seq_len': (missing, None, False, 7, 128.0, 10 ** 32),
            'pad_token_id': (missing, None, False, 0.0, 10 ** 32),
            'infotree_ratio': (missing, None, True, '0.25', -0.1, 1.0, float('nan'), float('inf'), -float('inf')),
            'craig_coreset': (missing, None, 0, 1, 'false'),
            'craig_budget': (missing, None, True, '1.0', 0, 1.1, float('nan'), float('inf'), -float('inf')),
            'craig_pool_size': (missing, None, True, 0, 5.0, 10 ** 32),
        }
        for field, values in cases.items():
            for value in values:
                with self.subTest(field=field, value=value):
                    settings = dict(base)
                    spy = mock.Mock(pad_token_id=0)
                    if field == 'pad_token_id':
                        if value is missing:
                            del spy.pad_token_id
                        else:
                            spy.pad_token_id = value
                    elif value is missing:
                        del settings[field]
                    else:
                        settings[field] = value
                    with mock.patch.object(train, 'load_proof_body_rows') as loader:
                        with self.assertRaisesRegex(ValueError, field):
                            train.prepare_data(SimpleNamespace(**settings), spy)
                        loader.assert_not_called()
                    spy.apply_chat_template.assert_not_called()
        for mode in ('save', 'select'):
            for field in ('craig_coreset', 'craig_budget', 'craig_pool_size'):
                with self.subTest(mode=mode, missing=field):
                    settings = dict(base, load_coreset=None, infotree_jsonl='info',
                                    save_coreset='out' if mode == 'save' else None)
                    del settings[field]
                    spy = mock.Mock(pad_token_id=0)
                    with mock.patch.object(train, 'load_proof_body_rows') as loader:
                        with self.assertRaisesRegex(ValueError, field):
                            train.prepare_data(SimpleNamespace(**settings), spy)
                        loader.assert_not_called()
                    spy.apply_chat_template.assert_not_called()
        settings = dict(base, craig_coreset=True, craig_pool_size=train.MAX_INFOTREE_POOL_SIZE + 1)
        with mock.patch.object(train, 'load_proof_body_rows') as loader:
            with self.assertRaisesRegex(ValueError, 'craig_pool_size'):
                train.prepare_data(SimpleNamespace(**settings), mock.Mock(pad_token_id=0))
            loader.assert_not_called()

    def test_empty_sft_rejected_before_replay_or_encoding(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            empty = root / 'empty.jsonl'
            valid = root / 'valid.jsonl'
            empty.write_bytes(b'')
            valid.write_text(json.dumps({'prompt': '⊢ True', 'completion': 'trivial'}) + '\n', encoding='utf-8')
            args = SimpleNamespace(
                train_jsonl=str(empty), val_jsonl=str(valid), load_coreset=str(root / 'absent.jsonl'),
                save_coreset=None, infotree_jsonl='', infotree_ratio=0.25,
                craig_coreset=False, craig_budget=1.0, craig_pool_size=5,
                max_seq_len=128, seed=42,
            )
            spy = mock.Mock(pad_token_id=0)
            with self.assertRaisesRegex(ValueError, 'Empty SFT dataset'):
                train.prepare_data(args, spy)
            spy.apply_chat_template.assert_not_called()

    def test_coreset_seed_digit_boundary_save_and_replay(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            sft = root / 'sft.jsonl'
            info = root / 'info.jsonl'
            saved = root / 'seed32.jsonl'
            rejected = root / 'seed33.jsonl'
            sft.write_text(json.dumps({'prompt': '⊢ True', 'completion': 'trivial'}) + '\n', encoding='utf-8')
            info.write_text(json.dumps({'module': 'Mathlib.Foo', 'goals_before': '⊢ True', 'tactic': 'trivial'}) + '\n', encoding='utf-8')
            args = SimpleNamespace(
                train_jsonl=str(sft), val_jsonl=str(sft), load_coreset=None,
                save_coreset=str(saved), infotree_jsonl=str(info), infotree_ratio=0.25,
                craig_coreset=False, craig_budget=1.0, craig_pool_size=5,
                max_seq_len=512, seed=10 ** 32 - 1,
            )
            tok = self._dummy_tok()
            before, _, metrics = train.prepare_data(args, tok)
            self.assertEqual(metrics['seed'], 10 ** 32 - 1)
            self.assertTrue(saved.is_file())
            replay = SimpleNamespace(**{**vars(args), 'load_coreset': str(saved),
                                        'save_coreset': None, 'infotree_jsonl': ''})
            after, _, replay_metrics = train.prepare_data(replay, tok)
            self.assertEqual(before, after)
            self.assertEqual(metrics['dataset_sha256'], replay_metrics['dataset_sha256'])
            args.seed = 10 ** 32
            args.save_coreset = str(rejected)
            spy = mock.Mock(pad_token_id=0)
            with mock.patch.object(train, '_publish_coreset_atomic') as publish:
                with self.assertRaisesRegex(ValueError, 'seed.*32 digits'):
                    train.prepare_data(args, spy)
                publish.assert_not_called()
            spy.apply_chat_template.assert_not_called()
            self.assertFalse(rejected.exists())

    def test_atomic_publication_sanitizes_all_os_errors(self):
        import errno

        with tempfile.TemporaryDirectory() as td:
            pub_marker = 'sample_pub_val'
            url = 'https' + '://' + 'alice:' + pub_marker + '@host.invalid/'
            dst = Path(td) / (url + 'bad\n\x1b[31m.jsonl')
            dst.parent.mkdir(parents=True)
            dst.write_bytes(b'protected')
            row = {'prompt': '⊢ True', 'completion': 'trivial', 'source': 'infotree', 'gamma': 1}

            def check_error(exc):
                msg = str(exc)
                self.assertNotIn(pub_marker, msg)
                self.assertNotIn('alice:', msg)
                self.assertNotIn('\n', msg)
                self.assertNotIn('\x1b', msg)
                self.assertIsNone(exc.__cause__)
                self.assertTrue(exc.__suppress_context__)

            with self.assertRaises(FileExistsError) as cm:
                train._publish_coreset_atomic(dst, [row], {'seed': 42})
            self.assertEqual(cm.exception.errno, errno.EEXIST)
            self.assertIn('coreset destination already exists', str(cm.exception))
            check_error(cm.exception)
            self.assertEqual(dst.read_bytes(), b'protected')
            for owner, attr in ((os, 'link'), (train, '_write_coreset_stream')):
                with self.subTest(operation=attr):
                    failure = OSError(errno.EIO, pub_marker + '\n\x1b[31m', str(dst))
                    with mock.patch.object(owner, attr, side_effect=failure):
                        with self.assertRaisesRegex(ValueError, 'cannot publish coreset') as cm:
                            train._publish_coreset_atomic(dst, [row], {'seed': 42})
                    check_error(cm.exception)
                    self.assertEqual(dst.read_bytes(), b'protected')

    def test_descriptor_failure_paths_do_not_leak_fds(self):
        import errno

        fd_root = Path('/proc/self/fd')
        if not fd_root.is_dir():
            self.skipTest('requires /proc/self/fd')
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            real = root / 'real'
            real.mkdir()
            link = root / 'link'
            link.symlink_to(real, target_is_directory=True)
            row = {'prompt': '⊢ True', 'completion': 'trivial', 'source': 'infotree', 'gamma': 1}
            paths = (root / 'nul\x00ancestor' / 'out.jsonl',
                     link / 'nested' / 'out.jsonl',
                     root / 'missing' / 'nested' / 'out.jsonl')
            real_mkdir = os.mkdir

            def deny_missing(path, mode=0o777, *, dir_fd=None):
                if path == 'missing':
                    raise FileNotFoundError(errno.ENOENT, 'missing directory')
                return real_mkdir(path, mode, dir_fd=dir_fd)

            with mock.patch.object(os, 'mkdir', side_effect=deny_missing):
                before = len(os.listdir(fd_root))
                for _ in range(20):
                    for path in paths:
                        with self.assertRaises(ValueError):
                            with train._open_regular_readonly(path):
                                self.fail('unsafe input path opened')
                        with self.assertRaises(ValueError):
                            train._publish_coreset_atomic(path, [row], {'seed': 42})
                self.assertEqual(len(os.listdir(fd_root)), before)
            self.assertEqual(list(real.iterdir()), [])
            self.assertFalse((root / 'missing').exists())

    def test_coreset_writer_rejects_invalid_gamma_before_publication(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for idx, gamma in enumerate((None, True, 0, -1, 1.0, train.CRAIG_SHARD_SIZE + 1, 10 ** 32)):
                with self.subTest(gamma=gamma):
                    dst = root / f'bad_gamma_{idx}.jsonl'
                    row = {'prompt': '⊢ True', 'completion': 'trivial', 'source': 'infotree', 'gamma': gamma}
                    with self.assertRaisesRegex(ValueError, 'coreset gamma'):
                        train._publish_coreset_atomic(dst, [row], {'seed': 42})
                    self.assertFalse(dst.exists())

    def test_coreset_atomic_publication_no_overwrite_concurrency_and_replay_budget_guards(self):
        import errno

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tr_p = root / "train.jsonl"
            tr_p.write_text(json.dumps({"prompt": "theorem t : True := by sorry", "completion": "trivial"}) + "\n", encoding="utf-8")
            it_p = root / "info.jsonl"
            it_p.write_text(json.dumps({"module": "Mathlib.Foo", "goals_before": "⊢ True", "tactic": "trivial"}) + "\n", encoding="utf-8")
            tok = self._dummy_tok()

            def mk_args(dest):
                return SimpleNamespace(
                    train_jsonl=str(tr_p), val_jsonl=str(tr_p),
                    load_coreset=None, infotree_jsonl=str(it_p), infotree_ratio=0.25,
                    craig_coreset=False, craig_pool_size=5, craig_budget=1.0,
                    save_coreset=str(dest), max_seq_len=512, seed=42,
                )

            # 1. Existing file must NOT be overwritten and remains byte-identical; no stray temp files
            existing = root / "existing.jsonl"
            existing.write_bytes(b"original-protected-bytes\n")
            with self.assertRaises(FileExistsError):
                train.prepare_data(mk_args(existing), tok)
            self.assertEqual(existing.read_bytes(), b"original-protected-bytes\n")
            self.assertEqual([p.name for p in root.glob(".coreset.*")], [])

            # 2. Existing destination symlink must fail closed without touching target
            sym_target = root / "target.txt"
            sym_target.write_bytes(b"do-not-touch\n")
            sym_dst = root / "dst_link.jsonl"
            sym_dst.symlink_to(sym_target)
            with self.assertRaises(FileExistsError):
                train.prepare_data(mk_args(sym_dst), tok)
            self.assertEqual(sym_target.read_bytes(), b"do-not-touch\n")

            # 3. Subprocess-isolated concurrent publication race with explicit kill/reap + winner replay verification
            race_dst = root / "race.jsonl"
            go_flag = root / "go.flag"
            race_script = (
                "import json, os, sys, time, types; "
                f"sys.path.insert(0, {str(Path(train.__file__).resolve().parent)!r}); "
                "import train_lora as t\n"
                "tr, it, dst, go, seed = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])\n"
                "class Tok:\n"
                "    pad_token_id = 0\n"
                "    def apply_chat_template(self, msgs, tokenize=False, add_generation_prompt=False):\n"
                "        return ''.join(f'<{m[\"role\"]}>{m[\"content\"]}' for m in msgs) + ('<assistant>' if add_generation_prompt else '')\n"
                "    def __call__(self, text, add_special_tokens=False):\n"
                "        return {'input_ids': [1 + b for b in text.encode('utf-8')] or [1]}\n"
                "deadline = time.monotonic() + 5.0\n"
                "while not os.path.exists(go):\n"
                "    if time.monotonic() > deadline: raise SystemExit(9)\n"
                "    time.sleep(0.005)\n"
                "a = types.SimpleNamespace(train_jsonl=tr, val_jsonl=tr, load_coreset=None, infotree_jsonl=it, "
                "infotree_ratio=0.25, craig_coreset=False, craig_pool_size=5, craig_budget=1.0, save_coreset=dst, max_seq_len=512, seed=seed)\n"
                "try:\n"
                "    t.prepare_data(a, Tok())\n"
                "    print(json.dumps({'status': 'ok', 'seed': seed}))\n"
                "except FileExistsError:\n"
                "    print(json.dumps({'status': 'eexist', 'seed': seed}))\n"
            )
            procs = []
            outcomes = []
            try:
                for s in (1, 2):
                    p = subprocess.Popen(
                        [sys.executable, "-I", "-c", race_script, str(tr_p), str(it_p), str(race_dst), str(go_flag), str(s)],
                        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                    )
                    procs.append(p)
                go_flag.write_text("go", encoding="utf-8")
                for p in procs:
                    out, err = p.communicate(timeout=10.0)
                    self.assertEqual(p.returncode, 0, f"race worker failed: {out}\n{err}")
                    outcomes.append(json.loads(out.strip()))
            except subprocess.TimeoutExpired:
                self.fail("concurrent publisher child process hung")
            finally:
                for p in procs:
                    if p.poll() is None:
                        p.kill()
                    try:
                        p.communicate(timeout=5.0)
                    except Exception:
                        pass
                    for stream in (p.stdout, p.stderr):
                        if stream is not None and not stream.closed:
                            stream.close()
            self.assertEqual(sorted(x["status"] for x in outcomes), ["eexist", "ok"])
            winner_seed = next(x["seed"] for x in outcomes if x["status"] == "ok")
            self.assertTrue(race_dst.is_file())
            self.assertEqual([p.name for p in root.glob(".coreset.*")], [])
            # Parse and replay the winning artifact, asserting its seed matches the reported winner
            winner_obj = json.loads(race_dst.read_text(encoding="utf-8").splitlines()[0])
            self.assertEqual(winner_obj["_metadata"]["seed"], winner_seed)
            replay_args = SimpleNamespace(**{**mk_args(race_dst).__dict__, "save_coreset": None, "load_coreset": str(race_dst), "infotree_jsonl": "", "seed": winner_seed})
            bins_w, _, _ = train.prepare_data(replay_args, tok)
            self.assertTrue(bins_w)

            # 4. Mid-stream partial serialization failure (record 1 written, record 2 fails) leaves no artifacts
            fail_dir = root / "fail_ser"
            fail_dir.mkdir(mode=0o700)
            fail_dst = fail_dir / "coreset.jsonl"
            rec1 = {"prompt": "⊢ True", "completion": "rfl", "source": "infotree", "gamma": 1}
            rec2 = {"prompt": "a" * 300, "completion": "rfl", "source": "infotree", "gamma": 1}
            rec1_len = len((json.dumps(dict(rec1, _metadata={"seed": 42})) + "\n").encode("utf-8"))
            with mock.patch.object(train, "MAX_JSONL_LINE_BYTES", rec1_len + 20):
                with self.assertRaisesRegex(ValueError, "Serialized coreset record 2 exceeds"):
                    train._publish_coreset_atomic(fail_dst, [rec1, rec2], {"seed": 42})
            self.assertEqual(list(fail_dir.iterdir()), [])

            # 5. Parent directory replacement mid-write still publishes into the pinned original directory inode
            orig_parent = root / "orig_dir"
            moved_parent = root / "moved_dir"
            attacker_parent = root / "attacker_dir"
            orig_parent.mkdir(mode=0o700)
            attacker_parent.mkdir(mode=0o700)
            orig_write = train._write_coreset_stream

            def swap_parent(fd, info, meta, **kw):
                os.rename(orig_parent, moved_parent)
                os.rename(attacker_parent, orig_parent)
                return orig_write(fd, info, meta, **kw)

            with mock.patch.object(train, "_write_coreset_stream", side_effect=swap_parent):
                train._publish_coreset_atomic(
                    orig_parent / "pinned.jsonl",
                    [rec1],
                    {"seed": 42},
                )
            self.assertTrue((moved_parent / "pinned.jsonl").is_file())
            self.assertFalse((orig_parent / "pinned.jsonl").exists())

            # 6. Intermediate symlink ancestor and '..' traversal fail closed without creating subdirectories
            real_target_dir = root / "real_target"
            real_target_dir.mkdir(mode=0o700)
            sym_ancestor = root / "sym_ancestor"
            sym_ancestor.symlink_to(real_target_dir)
            with self.assertRaisesRegex(ValueError, "cannot safely open directory"):
                train._publish_coreset_atomic(sym_ancestor / "nested" / "out.jsonl", [rec1], {"seed": 42})
            self.assertEqual(list(real_target_dir.iterdir()), [])

            with self.assertRaisesRegex(ValueError, "Invalid coreset destination path"):
                train._publish_coreset_atomic(root / "a" / ".." / "out.jsonl", [rec1], {"seed": 42})

            # Ancestor swapped to symlink between mkdir and open fails closed
            race_parent = root / "race_anc"
            race_parent.mkdir(mode=0o700)
            real_mkdir = os.mkdir

            def swap_after_mkdir(path, mode=0o777, *, dir_fd=None):
                real_mkdir(path, mode, dir_fd=dir_fd)
                if path == "sub":
                    os.rmdir(race_parent / "sub")
                    (race_parent / "sub").symlink_to(real_target_dir)

            with mock.patch.object(os, "mkdir", side_effect=swap_after_mkdir):
                with self.assertRaisesRegex(ValueError, "cannot safely open directory"):
                    train._publish_coreset_atomic(race_parent / "sub" / "out.jsonl", [rec1], {"seed": 42})
            self.assertEqual(list(real_target_dir.iterdir()), [])

            # 7. Fail closed when descriptor-bound O_TMPFILE is unavailable (no racy named-temp fallback)
            real_open = os.open

            def no_tmpfile_open(path, flags, *a, **kw):
                if hasattr(os, "O_TMPFILE") and (flags & os.O_TMPFILE) == os.O_TMPFILE:
                    raise OSError(errno.EOPNOTSUPP, "O_TMPFILE unsupported")
                return real_open(path, flags, *a, **kw)

            no_tmp_dir = root / "no_tmpfile_dir"
            no_tmp_dir.mkdir(mode=0o700)
            with mock.patch.object(os, "open", side_effect=no_tmpfile_open):
                with self.assertRaisesRegex(ValueError, "O_TMPFILE coreset publication unavailable"):
                    train._publish_coreset_atomic(no_tmp_dir / "out.jsonl", [rec1], {"seed": 42})
            self.assertEqual(list(no_tmp_dir.iterdir()), [])

            # 8. Deterministic replay-budget-bounded coreset publication with non-ASCII Unicode expansion
            uni_it = root / "uni_info.jsonl"
            uni_it.write_text(
                json.dumps({"module": "Mathlib.Foo", "goals_before": "⊢ " + ("α" * 30), "tactic": "trivial"}, ensure_ascii=False) + "\n",
                encoding="utf-8",
            )
            uni_out_ok = root / "uni_ok.jsonl"
            uni_args = SimpleNamespace(
                train_jsonl=str(tr_p), val_jsonl=str(tr_p),
                load_coreset=None, infotree_jsonl=str(uni_it), infotree_ratio=0.25,
                craig_coreset=False, craig_pool_size=5, craig_budget=1.0,
                save_coreset=str(uni_out_ok), max_seq_len=512, seed=42,
            )
            with mock.patch.object(train.time, "process_time", return_value=100.0):
                train.prepare_data(uni_args, tok)
                sft_val_total = tr_p.stat().st_size * 2
                coreset_bytes = uni_out_ok.read_bytes()
                exact_replay_cap = sft_val_total + len(coreset_bytes)
                self.assertGreater(len(coreset_bytes), uni_it.stat().st_size)

                # At exact replay cap: byte-identical save succeeds AND subsequent replay succeeds
                uni_out_exact = root / "uni_exact.jsonl"
                with mock.patch.object(train, "MAX_DATASET_BYTES", exact_replay_cap):
                    train.prepare_data(SimpleNamespace(**{**uni_args.__dict__, "save_coreset": str(uni_out_exact)}), tok)
                    self.assertEqual(uni_out_exact.read_bytes(), coreset_bytes)
                    bins_rep, _, _ = train.prepare_data(
                        SimpleNamespace(**{**uni_args.__dict__, "save_coreset": None, "load_coreset": str(uni_out_exact), "infotree_jsonl": ""}),
                        tok,
                    )
                    self.assertTrue(bins_rep)

                # At cap - 1: input ingestion still fits, but save fails closed so unreplayable coreset is never published
                uni_out_fail = root / "uni_fail.jsonl"
                with mock.patch.object(train, "MAX_DATASET_BYTES", exact_replay_cap - 1):
                    with self.assertRaisesRegex(ValueError, "remaining replay byte budget"):
                        train.prepare_data(SimpleNamespace(**{**uni_args.__dict__, "save_coreset": str(uni_out_fail)}), tok)
                self.assertFalse(uni_out_fail.exists())
