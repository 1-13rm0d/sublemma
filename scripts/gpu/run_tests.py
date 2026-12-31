"""Run GPU script tests in parallel, one unittest process per file."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time


def run_file(path, args):
    start = time.monotonic()
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONPATH"] = os.pathsep.join(filter(None, (str(path.parent), env.get("PYTHONPATH"))))
    command = [sys.executable, "-m", "unittest"]
    if args.verbose:
        command.append("-v")
    command.append("./" + path.name)
    try:
        # A descendant holding stdout open must not block timeout reporting.
        with tempfile.TemporaryFile() as output:
            with subprocess.Popen(command, cwd=path.parent, env=env, stdout=output,
                                  stderr=subprocess.STDOUT, start_new_session=True) as proc:
                try:
                    passed = proc.wait(timeout=args.timeout) == 0
                    reason = ""
                except subprocess.TimeoutExpired:
                    if os.name == "posix":
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass  # The group exited after wait timed out.
                    else:
                        proc.kill()
                    passed = False
                    reason = f"Timed out after {args.timeout:g}s\n"
            output.seek(0)
            report = reason + output.read().decode(errors="replace")
    except OSError as exc:
        passed, report = False, str(exc)
    return passed, time.monotonic() - start, report


class _Parser(argparse.ArgumentParser):
    def error(self, message):
        raise ValueError(message)


def main(argv=None) -> int:
    parser = _Parser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--pattern", default="test_*.py")
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--timeout", type=float, default=120.0)
    parser.add_argument("--verbose", action="store_true")
    start = time.monotonic()
    try:
        args = parser.parse_args(argv)
        if args.workers < 1:
            parser.error("--workers must be at least 1")
        if not math.isfinite(args.timeout) or args.timeout <= 0:
            parser.error("--timeout must be finite and positive")
        files = sorted(p for p in args.dir.resolve().iterdir()
                       if p.match(args.pattern) and p.is_file())
        if not files:
            parser.error(f"No test files matching {args.pattern!r} in {args.dir}")
    except (ValueError, OSError) as exc:
        print(f"Test runner: {exc}", file=sys.stderr)
        return 1

    failures = 0
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        results = pool.map(lambda path: run_file(path, args), files)
        for path, (passed, elapsed, output) in zip(files, results):
            print(f"{'PASS' if passed else 'FAIL'} {path.name} ({elapsed:.2f}s)")
            if not passed or args.verbose:
                print(output.rstrip())
            failures += int(not passed)
    print(f"{len(files)} files, {failures} failed, total wall time {time.monotonic() - start:.2f}s")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
