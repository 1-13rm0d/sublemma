from contextlib import redirect_stderr, redirect_stdout
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import io
import json
import socket
import threading
import time
import unittest
from unittest.mock import patch

import preflight as pf


READY = b'{"ready":true}'
CHECKS = [(pf.check_vllm_health, "vLLM /health"), (pf.check_lean_worker_healthz, "lean-worker /healthz")]


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_GET(self):
        routes = {"/health": (200, b""), "/healthz": (200, READY),
                  "/custom?q=1": (200, READY), "/redirect": (302, b""),
                  "/500": (500, READY), "/503": (503, READY)}
        if self.path == "/slow":
            time.sleep(0.2)
            return
        status, body = routes.get(self.path, (404, b""))
        if self.path == "/payload":
            status, body = 200, self.server.payload
        self.send_response(status)
        if status == 302:
            self.send_header("Location", "/healthz")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


class PreflightTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        cls.base = f"http://127.0.0.1:{cls.server.server_port}"
        thread = threading.Thread(target=cls.server.serve_forever, args=(0.02,), daemon=True)
        thread.start()
        cls.addClassCleanup(cls.server.server_close)
        cls.addClassCleanup(thread.join)
        cls.addClassCleanup(cls.server.shutdown)

    def test_normalization(self):
        with patch.dict("os.environ", {"http_proxy": "http://127.0.0.1:1", "no_proxy": ""}, clear=True):
            for suffix in ("", "/", "/health"):
                result = pf.run_oracle_preflight(self.base + suffix,
                                                 self.base + (suffix + "z" if suffix == "/health" else suffix))
                self.assertEqual(result["vllm"], dict(ok=True, url=self.base + "/health", status=200))
                self.assertEqual(result["lean_worker"], dict(ok=True, url=self.base + "/healthz",
                                                             status=200, ready=True, payload={"ready": True}))
            for check, _ in CHECKS:
                url = self.base + "/custom?q=1"
                self.assertEqual(check(url)["url"], url)

    def test_http_errors(self):
        with socket.socket() as reserved:
            reserved.bind(("127.0.0.1", 0))
            refused = f"http://127.0.0.1:{reserved.getsockname()[1]}"
            for check, label in CHECKS:
                for url, reason in [(self.base + "/500", "500"), (self.base + "/503", "503"),
                                    (self.base + "/404", "404"), (self.base + "/redirect", "302"),
                                    (self.base + "/slow", "timed out"), (refused, "refused")]:
                    with self.subTest(label=label, url=url):
                        with self.assertRaises(pf.PreflightError) as caught:
                            check(url, timeout_s=0.05 if reason == "timed out" else 2)
                        for part in (url, label, reason):
                            self.assertIn(part, str(caught.exception))

    def test_invalid_payload(self):
        for body in (b"bad", b"\xff", b"[]", b"{}", b'{"ready":false}', b'{"ready":1}',
                     b'{"ready":"true"}', b'{"ready":true,"x":NaN}', b'{"ready":true,"x":Infinity}',
                     READY.ljust(65536) + b"x"):
            with self.subTest(body=body[:40]):
                self.server.payload = body
                with self.assertRaises(pf.PreflightError) as caught:
                    pf.run_oracle_preflight(self.base, self.base + "/payload")
                self.assertIn("lean-worker /healthz", str(caught.exception))
                self.assertIn(self.base + "/payload", str(caught.exception))

    def test_validation_before_network(self):
        with patch("urllib.request.build_opener", side_effect=AssertionError):
            for check, label in CHECKS:
                for url in ("", "file:///etc/passwd", "ftp://host", "http://", "http://:42",
                            " http://host", "http://host/a b", "http://host\n", "http://h\x00",
                            "http://host:bad", "https://["):
                    with self.subTest(url=url), self.assertRaisesRegex(pf.PreflightError, label):
                        check(url)
                for timeout in (0, -1, True, float("nan"), float("inf"), "5"):
                    with self.subTest(timeout=timeout), self.assertRaisesRegex(pf.PreflightError, label):
                        check(self.base, timeout_s=timeout)

    def test_userinfo_never_reaches_opener_or_error(self):
        with patch("urllib.request.build_opener") as opener:
            for check, label in CHECKS:
                for info in ("secretUser", ":secretPass", "secretUser:secretPass", "", ":"):
                    for host in ("host", "[", "host:bad"):
                        with self.subTest(info=info, host=host):
                            with self.assertRaisesRegex(pf.PreflightError, label) as caught:
                                check(f"https://{info}@{host}")
                            self.assertNotIn("secretUser", str(caught.exception))
                            self.assertNotIn("secretPass", str(caught.exception))
            with self.assertRaisesRegex(pf.PreflightError, "lean-worker /healthz"):
                pf.run_oracle_preflight(self.base, "https://secretUser:secretPass@host")
            opener.assert_not_called()

    def test_cli(self):
        args = ["--vllm-url", self.base, "--lean-worker-url", self.base, "--json"]
        with redirect_stdout(io.StringIO()) as out:
            self.assertEqual(pf.main(args), 0)
        self.assertTrue(json.loads(out.getvalue())["lean_worker"]["ready"])
        for extra in (["--timeout", "bad"], ["--unknown"], ["--vllm-url", self.base + "/500"],
                      ["--lean-worker-url", self.base + "/503"]):
            with redirect_stderr(io.StringIO()) as err:
                self.assertEqual(pf.main(args + extra), 1)
            self.assertTrue(err.getvalue())
