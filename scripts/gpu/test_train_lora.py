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
