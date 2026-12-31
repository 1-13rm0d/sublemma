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
