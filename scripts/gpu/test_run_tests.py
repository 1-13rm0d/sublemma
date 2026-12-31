from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from types import SimpleNamespace

import run_tests


SCRIPT = Path(__file__).with_name("run_tests.py").resolve()
TEST = """import os, pathlib, time, unittest

class Example(unittest.TestCase):
    def test_example(self):
        self.assertEqual(os.environ['PYTHONDONTWRITEBYTECODE'], '1')
        self.assertEqual(os.environ['PYTHONPATH'].split(os.pathsep)[0], str(pathlib.Path.cwd()))
        print('captured marker')
"""


class RunnerTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def invoke(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), "--dir", str(self.root), *args],
                              capture_output=True, text=True, timeout=15)

    def test_parallel_and_sorted(self):
        for name, peer in (("b", "a"), ("a", "b")):
            (self.root / f"test_{name}.py").write_text(TEST + f"""
        pathlib.Path('{name}').touch()
        deadline = time.monotonic() + 3
        while not pathlib.Path('{peer}').exists():
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.01)
""")
        result = self.invoke("--workers", "2")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertLess(result.stdout.index("PASS test_a.py"), result.stdout.index("PASS test_b.py"))
        self.assertNotIn("captured marker", result.stdout)
        self.assertIn("total wall time", result.stdout)

    def test_failure_and_filter(self):
        (self.root / "test_good.py").write_text(TEST)
        (self.root / "test_bad.py").write_text(TEST + "        self.fail('expected failure marker')\n")
        result = self.invoke()
        self.assertEqual(result.returncode, 1)
        self.assertIn("FAIL test_bad.py", result.stdout)
        self.assertIn("expected failure marker", result.stdout)
        self.assertIn("PASS test_good.py", result.stdout)
        result = self.invoke("--pattern", "test_good.py", "--verbose")
        self.assertEqual(result.returncode, 0)
        self.assertIn("captured marker", result.stdout)

    @unittest.skipUnless(run_tests.os.name == "posix", "process groups require POSIX")
    def test_group_exited_before_kill(self):
        with patch("run_tests.subprocess.Popen") as popen, patch(
                "run_tests.os.killpg", side_effect=ProcessLookupError) as kill:
            proc = popen.return_value.__enter__.return_value
            proc.pid = 123
            proc.wait.side_effect = subprocess.TimeoutExpired("test", 2)
            passed, _, report = run_tests.run_file(
                self.root / "test.py", SimpleNamespace(verbose=False, timeout=2))
            kill.assert_called_once_with(proc.pid, run_tests.signal.SIGKILL)
            self.assertFalse(passed)
            self.assertIn("Timed out after 2s", report)

    def test_timeout(self):
        (self.root / "test_slow.py").write_text(TEST + "        time.sleep(10)\n")
        result = self.invoke("--timeout", "0.1")
        self.assertEqual(result.returncode, 1)
        self.assertIn("Timed out", result.stdout)

    def test_empty_and_invalid(self):
        result = self.invoke()
        self.assertEqual(result.returncode, 1)
        self.assertIn("No test files", result.stderr)
        (self.root / "test_good.py").write_text(TEST)
        for flag, values in [("--workers", ["0", "-1", "x"]), ("--timeout", ["0", "-1", "nan", "inf", "x"])]:
            for value in values:
                with self.subTest(flag=flag, value=value):
                    result = self.invoke(flag, value)
                    self.assertEqual(result.returncode, 1)
                    self.assertIn(flag, result.stderr)
