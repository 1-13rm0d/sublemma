import ctypes
import errno
import os
from pathlib import Path
import shlex
import signal
import subprocess
import sys
import tempfile
import time
import unittest


SCRIPT = Path(__file__).resolve().with_name("serve_vllm.sh")
BOOT = Path("/proc/sys/kernel/random/boot_id").read_text().strip()


def start_time(pid):
    return Path(f"/proc/{pid}/stat").read_bytes().rsplit(b")", 1)[1].split()[19].decode()


QUERY = ["--query-gpu=memory.used", "--format=csv,noheader,nounits"]


class ServeTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.pid = self.root / "server.pid"
        self.log = self.root / "server log"
        self.smi = self.root / "mock smi"
        self.env = {"PATH": f"{self.root}:{os.environ['PATH']}", "TMPDIR": str(self.root),
                    "NVIDIA_SMI_BIN": str(self.smi)}

    def invoke(self, *args, ok=True, **env):
        result = subprocess.run([SCRIPT, *args], cwd=self.root, env=self.env | env,
                                capture_output=True, text=True, timeout=6)
        self.assertEqual(result.returncode == 0, ok, (args, result))
        return result.stdout

    def executable(self, path, body):
        path.write_text("#!/bin/bash\nset -eu\n" + body)
        path.chmod(0o700)

    def test_serve(self):
        default = self.invoke("--model-dir", "my model/", "--dry-run")
        self.assertEqual(default, self.invoke("--model-dir", "my model/", "--preset", "arm3",
                                              "--dry-run", PRESET="bf16-baseline"))
        self.assertEqual(shlex.split(default), [
            "vllm", "serve", "my model/", "--dtype", "bfloat16", "--served-model-name",
            "my model", "--host", "127.0.0.1", "--port", "8081",
            "--quantization", "fp8", "--enable-prefix-caching", "--speculative-config",
            '{"method":"ngram","num_speculative_tokens":5}', "--max-model-len=4096",
            "--gpu-memory-utilization=0.9", "--max-num-seqs=32",
        ])
        options = dict(PRESET="bf16-baseline", MODEL_DIR="model", SERVED_MODEL_NAME="repair", HOST="localhost",
                       PORT="65535", MAX_MODEL_LEN="4096", GPU_MEMORY_UTILIZATION="0.9",
                       MAX_NUM_SEQS="8", PID_FILE=str(self.pid), LOG_FILE=str(self.log))
        flags = [arg for k, v in options.items() for arg in ("--" + k.lower().replace("_", "-"), v)]
        out = self.invoke("--dry-run", **options)
        self.assertEqual(out, self.invoke("--dry-run", *flags))
        self.assertEqual(shlex.split(out.split(" </dev/null")[0]), [
            "setsid", "vllm", "serve", "model", "--dtype", "bfloat16", "--served-model-name",
            "repair", "--host", "localhost", "--port", "65535", "--max-model-len=4096",
            "--gpu-memory-utilization=0.9", "--max-num-seqs=8",
        ])
        self.assertIn(str(self.pid), out)
        self.assertIn(">>" + str(self.log).replace(" ", "\\ "), out)
        self.assertFalse(self.pid.exists() or self.log.exists())
        self.executable(self.root / "vllm", 'echo "$1"')
        self.assertEqual(self.invoke("--model-dir", "."), "serve\n")

    def test_presets_and_overrides(self):
        def args(*flags, **env):
            return shlex.split(self.invoke("--dry-run", *flags, MODEL_DIR="m", **env))

        base = ["vllm", "serve", "m", "--dtype", "bfloat16", "--served-model-name",
                "m", "--host", "127.0.0.1", "--port", "8081"]
        self.assertEqual(args(PRESET="bf16-baseline"), base)
        limits = ["--max-model-len=4096", "--gpu-memory-utilization=0.9", "--max-num-seqs=32"]
        for value in ("0", "false", "no", "off"):
            self.assertEqual(args(ENABLE_PREFIX_CACHING=value, QUANTIZATION="none",
                                  SPECULATIVE_CONFIG="none"), base + limits)
        for value in ("1", "true", "yes", "on"):
            self.assertEqual(args("--preset", "bf16-baseline", ENABLE_PREFIX_CACHING=value),
                             base + ["--enable-prefix-caching"])
        self.assertEqual(args("--no-prefix-caching", "--quantization", "none",
                              "--speculative-config", "none", "--max-num-seqs", "7",
                              ENABLE_PREFIX_CACHING="yes", QUANTIZATION="awq", MAX_NUM_SEQS="9",
                              SPECULATIVE_CONFIG='{"method":"ngram"}'),
                         base + limits[:2] + ["--max-num-seqs=7"])
        config = '{"key": "a b $(touch marker)"}'
        for quant in ("fp8", "awq", "gptq", "bitsandbytes", "fp8_marlin", "awq_marlin", "gptq_marlin"):
            expected = base + ["--quantization", quant, "--enable-prefix-caching",
                               "--speculative-config", config, "--max-num-seqs=999999999"]
            env = dict(PRESET="bf16-baseline", MAX_NUM_SEQS="999999999")
            self.assertEqual(args("--enable-prefix-caching", "--quantization", quant,
                                  "--speculative-config", config, ENABLE_PREFIX_CACHING="off",
                                  QUANTIZATION="none", SPECULATIVE_CONFIG="none", **env), expected)
            self.assertEqual(args(ENABLE_PREFIX_CACHING="on", QUANTIZATION=quant,
                                  SPECULATIVE_CONFIG=config, **env), expected)
        self.assertFalse((self.root / "marker").exists())

    def test_invalid_options(self):
        cases = {
            "PRESET": ["", "arm2", "ARM3"],
            "QUANTIZATION": ["", "fp16", "fp8 --other", "-x"],
            "SPECULATIVE_CONFIG": ["", "-1", "x", "[]", "{}", "null", "true", '"abc"', "5",
                                   '{"x":1} junk', '{"x":NaN}', '{"x":Infinity}', '{"x":1,"x":2}',
                                   r'{"a":["\u0000"]}', r'{"\u0000":1}'],
            "MAX_NUM_SEQS": ["", "0", "01", "-1", "1.1", "1000000000", "3 "],
            "ENABLE_PREFIX_CACHING": ["", "2", "maybe", "true "],
        }
        for key, values in cases.items():
            for value in values:
                with self.subTest(key=key, value=value):
                    self.invoke("--dry-run", MODEL_DIR="m", ok=False, **{key: value})
                    if key != "ENABLE_PREFIX_CACHING":
                        flag = "--" + key.lower().replace("_", "-")
                        self.invoke("--dry-run", flag, value, MODEL_DIR="m", ok=False)

    def test_bad_serve(self):
        self.invoke("--dry-run", ok=False)
        self.invoke("--model-dir", "missing", ok=False)
        for args in [("--port", p) for p in ("0", "65536", "1a", "-1", "")] + [
            ("--unknown",), ("--host", "--dry-run"), ("--model-dir", "-x"),
            ("--log-file",), ("--pid-file", "--host"), ("--timeout", "1"),
            ("--max-num-seqs", "x"), ("--max-model-len", "0"),
            ("--gpu-memory-utilization", "1.1"), ("--gpu-memory-utilization", "0"),
        ]:
            with self.subTest(args=args):
                self.invoke("--dry-run", "--model-dir", ".", *args, ok=False)
        for key in ("MODEL_DIR", "HOST", "SERVED_MODEL_NAME", "PID_FILE", "LOG_FILE", "MAX_NUM_SEQS"):
            self.invoke("--dry-run", ok=False, **{"MODEL_DIR": ".", key: "--bad"})

    def test_stop_dry_and_stale(self):
        dead = subprocess.Popen(["true"], start_new_session=True)
        dead.wait(timeout=2)
        record = f"{dead.pid} 123 {BOOT}\n"
        self.pid.write_text(record)
        out = self.invoke("stop", "--dry-run", PID_FILE=str(self.pid))
        self.assertIn(f"kill -TERM -- -{dead.pid}", out)
        self.invoke("--model-dir", ".", "--pid-file", self.pid, ok=False)
        self.assertEqual(self.pid.read_text(), record)
        self.invoke("stop", "--pid-file", self.pid)
        self.assertFalse(self.pid.exists())

    def test_untrusted_identity(self):
        with subprocess.Popen(["sleep", "30"], start_new_session=True) as proc:
            try:
                pid = proc.pid
                start = start_time(pid)
                wrong_boot = ("0" if BOOT[0] != "0" else "1") + BOOT[1:]
                valid = f"{pid} {start} {BOOT}"
                for record in (str(pid), f"{pid} {start} {wrong_boot}",
                               f"{pid} {int(start)+1} {BOOT}", valid + "\x00",
                               valid + "\n\n", valid + " " * 100, f"{pid} -1 {BOOT}"):
                    with self.subTest(record=record):
                        self.pid.write_text(record)
                        self.invoke("stop", "--pid-file", self.pid, "--timeout", "0.05", ok=False)
                        self.assertIsNone(proc.poll())
                        self.assertEqual(self.pid.read_text(), record)
                self.pid.write_text(valid)
                self.log.hardlink_to(self.pid)
                self.invoke("stop", "--pid-file", self.pid, "--timeout", "0.05", ok=False)
                self.assertIsNone(proc.poll())
                self.assertEqual(self.pid.read_text(), valid)
            finally:
                proc.kill()

    def test_identity_changed_before_escalation(self):
        script = """
import signal
from pathlib import Path

def changed(*_):
    path = Path("server.pid")
    pid, start, boot = path.read_text().split()
    path.write_text(f"{pid} {int(start)+1} {boot}")

signal.signal(signal.SIGTERM, changed)
Path("/proc/self/comm").write_text("name ) with )")
Path("ready").touch()
while True:
    signal.pause()
"""
        with subprocess.Popen([sys.executable, "-c", script], cwd=self.root,
                              start_new_session=True) as proc:
            try:
                for _ in range(100):
                    if (self.root / "ready").exists():
                        break
                    time.sleep(0.01)
                self.assertTrue((self.root / "ready").exists())
                start = start_time(proc.pid)
                self.pid.write_text(f"{proc.pid} {start} {BOOT}")
                self.invoke("stop", "--pid-file", self.pid, "--timeout", "0.3",
                            "--poll-interval", "0.02", ok=False)
                self.assertIsNone(proc.poll())
                self.assertEqual(self.pid.read_text(), f"{proc.pid} {int(start)+1} {BOOT}")
            finally:
                proc.kill()

    def test_bad_pid(self):
        self.invoke("stop", ok=False)
        for path in (self.pid, self.root):
            self.invoke("stop", "--pid-file", path, ok=False)
        for value in ("", "0", "1", "-1", "abc", "2x", "2 3", "2\n3", "2\n\n",
                      " 2", "2\x00", "9999999999999999999"):
            with self.subTest(value=value):
                self.pid.write_text(value)
                self.invoke("stop", "--dry-run", "--pid-file", self.pid, ok=False)
                self.assertEqual(self.pid.read_text(), value)
        self.log.write_text("123\n")
        self.pid.unlink()
        self.pid.symlink_to(self.log)
        self.invoke("stop", "--dry-run", "--pid-file", self.pid, ok=False)

    def test_invalid_poll_options(self):
        self.pid.write_text("123\n")
        for mode, flag in (("stop", "--poll-interval"), ("wait-vram-zero", "--interval")):
            for option in ("--timeout", flag):
                for val in ("0", "-1", "0.00", "abc", "99999999999999999999", "--help"):
                    self.invoke(mode, "--dry-run", option, val, PID_FILE=str(self.pid), ok=False)
            self.invoke(mode, "--dry-run", "--bad", PID_FILE=str(self.pid), ok=False)
        for val in ("-1", "abc", "0.5"):
            self.invoke("wait-vram-zero", "--dry-run", "--max-mib", val, ok=False)

    def test_group_shutdown(self):
        # Adopt and reap the detached session even in containers without init.
        libc = ctypes.CDLL(None)
        original = ctypes.c_int()
        self.assertEqual(libc.prctl(37, ctypes.byref(original), 0, 0, 0), 0)  # GET_CHILD_SUBREAPER
        self.assertEqual(libc.prctl(36, 1, 0, 0, 0), 0)  # SET_CHILD_SUBREAPER
        self.addCleanup(libc.prctl, 36, original.value, 0, 0, 0)
        for mode in ("normal", "leader_ignore", "child_ignore"):
            with self.subTest(mode=mode):
                self.check_group(mode)

    def check_group(self, mode):
        if mode == "leader_ignore":
            body = "trap '' TERM\nsleep 30 &\necho \"$$ $!\"\nwait\n"
        elif mode == "child_ignore":
            body = "bash -c \"trap '' TERM; exec sleep 30\" &\necho \"$$ $!\"\nwait\n"
        else:
            body = 'sleep 30 &\necho "$$ $!"\nwait\n'
        self.executable(self.root / "vllm", body)
        self.log.write_text("")
        self.invoke("--model-dir", ".", "--pid-file", self.pid, "--log-file", self.log)
        leader = int(self.pid.read_text().split()[0])
        try:
            for _ in range(100):
                if self.log.read_text().strip():
                    break
                time.sleep(0.01)
            parent, child = map(int, self.log.read_text().split())
            self.assertEqual(self.pid.read_text(), f"{leader} {start_time(leader)} {BOOT}\n")
            self.assertEqual(parent, leader)
            self.assertEqual(os.getsid(parent), leader)
            self.assertEqual(os.getpgid(child), leader)
            self.invoke("stop", "--pid-file", self.pid, "--dry-run")
            os.killpg(leader, 0)
            statuses = {}
            with subprocess.Popen([SCRIPT, "stop", "--pid-file", self.pid, "--timeout", "0.3",
                                   "--poll-interval", "0.02"], env=self.env) as stop:
                end = time.monotonic() + 5
                while time.monotonic() < end and len(statuses) < 2:
                    try:
                        pid, status = os.waitpid(-leader, os.WNOHANG)
                    except ChildProcessError as exc:
                        if exc.errno != errno.ECHILD:
                            raise
                        time.sleep(0.01)
                        continue
                    if pid:
                        statuses[pid] = os.waitstatus_to_exitcode(status)
                    else:
                        time.sleep(0.01)
                self.assertEqual(stop.wait(timeout=5), 0)
            if mode == "leader_ignore":
                expected = {parent: -signal.SIGKILL, child: -signal.SIGKILL}
            elif mode == "child_ignore":
                expected = {parent: -signal.SIGTERM, child: -signal.SIGKILL}
            else:
                expected = {parent: -signal.SIGTERM, child: -signal.SIGTERM}
            self.assertEqual(statuses, expected)
            self.assertFalse(self.pid.exists())
            with self.assertRaises(ProcessLookupError):
                os.killpg(leader, 0)
        finally:
            try:
                os.killpg(leader, signal.SIGKILL)
                while True:
                    os.waitpid(-leader, 0)
            except (ChildProcessError, ProcessLookupError):
                pass

    def test_query_dry_run(self):
        out = self.invoke("wait-vram-zero", "--dry-run", "--max-mib", "5",
                          "--timeout", "2", "--interval", "0.1")
        self.assertEqual(shlex.split(out.splitlines()[0]), [str(self.smi), *QUERY])
        self.assertIn("timeout=2 interval=0.1 max-mib=5", out)

    def test_query_transition(self):
        for first, last, limit in [("9", "0", "0"), ("0\n20", " 2\n0", "2")]:
            self.executable(self.smi, f"""
[[ "$*" == "{' '.join(QUERY)}" ]]
if [[ -e called ]]; then
    echo '{last}'
else
    touch called
    echo '{first}'
fi
""")
            self.invoke("wait-vram-zero", "--timeout", "2", "--interval", "0.02", "--max-mib", limit)
            (self.root / "called").unlink()

    def test_bad_query(self):
        args = ("wait-vram-zero", "--timeout", "0.2", "--interval", "1")
        self.invoke(*args, ok=False)
        for body in ("echo 1", "exit 0", "echo 0; exit 1", "echo -1", "echo N/A", "echo 0.1",
                     "echo 99999999999999999999", "echo '0\nN/A'", "echo '0\n'", "exec sleep 20"):
            with self.subTest(body=body):
                self.executable(self.smi, body)
                self.invoke(*args, ok=False)
