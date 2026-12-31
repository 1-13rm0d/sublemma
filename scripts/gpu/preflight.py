"""Check both oracle endpoints before arming a run."""

import argparse
import http.client
import json
import math
import sys
import urllib.error
import urllib.parse
import urllib.request

_LIMIT = 64 * 1024


class PreflightError(RuntimeError):
    pass


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def _endpoint(base, path, timeout_s):
    if not isinstance(base, str) or any(
        c.isspace() or ord(c) < 32 or 127 <= ord(c) <= 159 for c in base
    ):
        raise ValueError("invalid URL or whitespace/control character")
    parts = urllib.parse.urlsplit(base)
    if (parts.scheme not in ("http", "https") or not parts.hostname
            or parts.username is not None or parts.password is not None
            or parts.port == 0 or parts.netloc.endswith(":") or "\\" in parts.netloc):
        raise ValueError("expected HTTP(S) URL with a hostname and valid port")
    if (isinstance(timeout_s, bool) or not isinstance(timeout_s, (int, float))
            or timeout_s <= 0 or not math.isfinite(timeout_s)):
        raise ValueError("timeout must be finite and positive")
    if parts.path in ("", "/"):
        parts = parts._replace(path=path)
    return parts._replace(fragment="").geturl()


def _validated_endpoint(service, path, url, timeout_s):
    try:
        return _endpoint(url, path, timeout_s)
    except (ValueError, OverflowError):
        # Even parser diagnostics can contain fragments of an untrusted URL.
        raise PreflightError(f"{service} {path}: invalid endpoint or timeout") from None


def _get(service, path, url, timeout_s):
    label = f"{service} {path}"
    url = _validated_endpoint(service, path, url, timeout_s)
    try:
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), _NoRedirect())
        with opener.open(url, timeout=timeout_s) as response:
            if response.status != 200:
                raise ValueError(f"HTTP {response.status}")
            body = response.read(_LIMIT)
            if response.length:
                raise ValueError("oversized or truncated response")
            if len(body) == _LIMIT and response.length is None:
                raise ValueError("cannot verify response within 64 KiB")
            return {"ok": True, "url": url, "status": 200}, body
    except urllib.error.HTTPError as exc:
        exc.close()
        raise PreflightError(f"{label} {url}: HTTP {exc.code} {exc.reason}") from exc
    except (ValueError, OverflowError, OSError, http.client.HTTPException) as exc:
        raise PreflightError(f"{label} {url!r}: {exc}") from exc


def check_vllm_health(vllm_url: str, *, timeout_s: float = 5.0) -> dict:
    result, _ = _get("vLLM", "/health", vllm_url, timeout_s)
    return result


def _reject_constant(value):
    raise ValueError(f"invalid JSON constant {value}")


def check_lean_worker_healthz(lean_worker_url: str, *, timeout_s: float = 5.0) -> dict:
    result, body = _get("lean-worker", "/healthz", lean_worker_url, timeout_s)
    try:
        payload = json.loads(body.decode("utf-8"), parse_constant=_reject_constant)
        if not isinstance(payload, dict):
            raise ValueError("expected a JSON object")
        if payload.get("ready") is not True:
            raise ValueError(f"expected ready=true, got ready={payload.get('ready')!r}")
    except (ValueError, RecursionError) as exc:
        raise PreflightError(f"lean-worker /healthz {result['url']}: invalid readiness JSON: {exc}") from exc
    return dict(result, ready=True, payload=payload)


def run_oracle_preflight(vllm_url: str, lean_worker_url: str, *, timeout_s: float = 5.0) -> dict:
    # Validate both endpoints before contacting either service.
    _validated_endpoint("vLLM", "/health", vllm_url, timeout_s)
    _validated_endpoint("lean-worker", "/healthz", lean_worker_url, timeout_s)
    return {
        "vllm": check_vllm_health(vllm_url, timeout_s=timeout_s),
        "lean_worker": check_lean_worker_healthz(lean_worker_url, timeout_s=timeout_s),
    }


class _Parser(argparse.ArgumentParser):
    def error(self, message):
        raise PreflightError(message)


def main(argv=None) -> int:
    parser = _Parser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--vllm-url", default="http://127.0.0.1:8081")
    parser.add_argument("--lean-worker-url", default="http://127.0.0.1:18787")
    parser.add_argument("--timeout", type=float, default=5.0)
    parser.add_argument("--json", action="store_true")
    try:
        args = parser.parse_args(argv)
        result = run_oracle_preflight(args.vllm_url, args.lean_worker_url, timeout_s=args.timeout)
        print(json.dumps(result, allow_nan=False) if args.json else "Oracle preflight passed")
    except (PreflightError, ValueError, RecursionError) as exc:
        print(f"Preflight failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
