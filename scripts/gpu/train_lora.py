#!/usr/bin/env python3
"""Resumable packed LoRA SFT. CRAIG training requires NumPy and SciPy."""
import argparse
from collections import Counter, defaultdict
from decimal import Decimal, InvalidOperation
import errno
import glob
import hashlib
import heapq
import json
import math
import os
from pathlib import Path
import random
import re
import stat
import subprocess
import tempfile
import time


MAX_JSONL_LINE_BYTES = 1_048_576
MAX_DATASET_BYTES = 512 * 1024 * 1024
MAX_DATASET_RECORDS = 500_000
MAX_DATASET_PHYSICAL_LINES = 500_000
MAX_FIELD_CHARS = 262_144
MAX_INFOTREE_GOALS = 512
MAX_INFOTREE_CONSTANTS = 256
MAX_INFOTREE_FEATURES = 8192
MAX_INFOTREE_POOL_SIZE = 100_000
MAX_INFOTREE_TOTAL_FEATURES = 2_000_000
CRAIG_SHARD_SIZE = 1500
MAX_INT_DIGITS = 32
MAX_FLOAT_CHARS = 64
MAX_JSON_DEPTH = 32
MAX_DIAG_EXCERPT = 64
MAX_DIAG_SCAN = 256
MAX_URL_SCHEME_LEN = 32
MAX_DIAG_KEYS = 4

PLATFORM_ROOT_NAMESPACES = frozenset({"definitions", "omastatements", "pnpstatements"})
PLATFORM_ARTIFACT_RE = re.compile(
    r"(?:(?:(?<![\w.])|(?:«_root_»|_root_)\.)(?:«Definitions»|Definitions|«OMAStatements»|OMAStatements|«PnpStatements»|PnpStatements)\.[\w«]"
    r"|(?:«_root_»|_root_)\.(?:«Definitions»|Definitions|«OMAStatements»|OMAStatements|«PnpStatements»|PnpStatements)(?![\w])"
    r"|(?<!\w)Def_\w+"
    r"|(?<!\w)(?:OMA|PNP)\.(?:solution\b|S_\w+)"
    r"|(?<!\w)S_mo_\w+"
    r"|(?<!\w)type_of%\s*@?(?:OMA|PNP)(?:\.|\b)"
    r"|(?i:\bprove2\.?me\b"
    r"|\bmission_id\b"
    r"|\bopen-math-agents\b"
    r"|\bpequalnp\b))"
)
BARE_DEFINITIONS_MODULE_RE = re.compile(
    r"^(?:(?:«_root_»|_root_)\.)?(?:«Definitions»|Definitions|«OMAStatements»|OMAStatements|«PnpStatements»|PnpStatements)(?:\.|$)",
    re.I,
)
INFOTREE_MODULE_HEADER_RE = re.compile(
    r"(?m)^[ \t]*Module:[ \t]*(?:(?:«_root_»|_root_)\.)?(?:«Definitions»|Definitions|«OMAStatements»|OMAStatements|«PnpStatements»|PnpStatements)(?:\.|[ \t\r]*$)",
    re.I,
)
LEAN_IMPORT_MODIFIERS = frozenset({"all", "meta", "public", "private"})
LEAN_OPEN_TERMINATORS = frozenset({
    "in", "theorem", "lemma", "def", "example", "abbrev", "structure", "class",
    "inductive", "instance", "axiom", "section", "end", "variable", "universe",
    "attribute", "set_option", "private", "protected", "noncomputable", "where",
    "by", "exact", "apply", "simp", "rw", "intro", "have", "let", "show", "calc",
    "match",
})
UNSOUND_COMPLETION_RE = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom)\b"
)
SHA256_HEX_RE = re.compile(r"[0-9a-f]{64}")
SFT_PC_KEYS = frozenset({"prompt", "completion"})
SFT_DIFF_KEYS = frozenset({"failed_code", "repaired_code"})
INFOTREE_ALLOWED_KEYS = frozenset({
    "tactic", "goals_before", "goals_after", "module", "decl_name",
    "constants_used", "line", "col", "sha256",
})
CORESET_ALLOWED_KEYS = frozenset({"prompt", "completion", "source", "gamma", "module", "decl_name"})
CORESET_META_KEYS = frozenset({
    "seed", "max_seq_len", "ratio", "pad", "craig_coreset", "craig_budget",
    "dataset_sha256", "stats",
})
CORESET_STATS_KEYS = frozenset({
    "pool_rows", "selected_rows", "total_gamma", "max_gamma",
    "celf_evals", "celf_skip_frac", "cpu_sec",
})


def _is_url_scheme_char(ch):
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z") or ("0" <= ch <= "9") or ch in "+.-"


def _has_valid_scheme_before(text, colon_idx):
    start = colon_idx
    min_start = max(0, colon_idx - MAX_URL_SCHEME_LEN)
    while start > min_start:
        start -= 1
        ch = text[start]
        if not _is_url_scheme_char(ch):
            break
        if ("a" <= ch <= "z") or ("A" <= ch <= "Z"):
            return True
    return False


def _redact_url_credentials(head, *, truncated=False):
    """Linear-time O(len(head)) delimiter-based URL userinfo redactor (no regex backtracking)."""
    out = []
    n = len(head)
    pos = 0
    out_pos = 0
    while pos < n:
        idx = head.find(":/", pos)
        if idx == -1:
            break
        j = idx + 2
        while j < n and head[j] == "/":
            j += 1
        if not _has_valid_scheme_before(head, idx):
            pos = j
            continue
        k = j
        while k < n and head[k] not in ("/", "@") and not head[k].isspace():
            k += 1
        if k < n and head[k] == "@" and k > j:
            out.append(head[out_pos:j])
            out.append("<redacted>@")
            out_pos = pos = k + 1
        elif k == n and truncated and k > j:
            out.append(head[out_pos:j])
            out.append("<redacted>")
            out_pos = n
            break
        else:
            pos = j
    out.append(head[out_pos:])
    return "".join(out)


def _clip_excerpt(text):
    """Render an escaped, credential-redacted single-line diagnostic excerpt strictly <= MAX_DIAG_EXCERPT chars
    using strictly O(1) bounded scanning regardless of untrusted input length."""
    raw = text if isinstance(text, str) else str(text)
    truncated = len(raw) > MAX_DIAG_SCAN
    head = raw[:MAX_DIAG_SCAN].strip()
    sanitized = _redact_url_credentials(head, truncated=truncated)
    rendered = repr(sanitized)
    if len(rendered) > MAX_DIAG_EXCERPT:
        return rendered[: MAX_DIAG_EXCERPT - 3] + "..."
    return rendered


def _clip_path(path):
    return _clip_excerpt(os.fspath(path))


def _safe_os_error(exc):
    code = getattr(exc, "errno", None)
    return errno.errorcode.get(code, type(exc).__name__) if code is not None else type(exc).__name__


def _format_key_list(keys):
    shown = [_clip_excerpt(k) for k in heapq.nsmallest(MAX_DIAG_KEYS, (str(k) for k in keys))]
    extra = len(keys) - len(shown)
    if extra > 0:
        shown.append(f"+{extra} more")
    return "[" + ", ".join(shown) + "]"


def _open_pinned_parent_dir(parent, *, create=False):
    """Walk (and optionally create) `parent` component-by-component via dir_fd +
    O_DIRECTORY|O_NOFOLLOW so intermediate or final symlinks cannot redirect access."""
    if not hasattr(os, "O_NOFOLLOW") or not hasattr(os, "O_DIRECTORY"):
        raise ValueError("platform lacks O_NOFOLLOW/O_DIRECTORY required for safe directory traversal") from None
    raw_parent = os.fspath(parent)
    if not isinstance(raw_parent, str) or "\x00" in raw_parent:
        raise ValueError(f"invalid directory path {_clip_excerpt(raw_parent)}") from None
    parent = Path(raw_parent)
    parts = parent.parts
    if any(p == ".." for p in parts):
        raise ValueError(f"parent traversal ('..') rejected in path {_clip_path(parent)}") from None
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    cur_fd = None
    fd_owned = False
    try:
        if parent.is_absolute():
            cur_fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY)
            comps = parts[1:]
        else:
            cur_fd = os.open(".", os.O_RDONLY | os.O_DIRECTORY)
            comps = parts
        fd_owned = True
        for comp in comps:
            if comp in ("", "."):
                continue
            try:
                next_fd = os.open(comp, flags, dir_fd=cur_fd)
            except FileNotFoundError:
                if not create:
                    raise
                try:
                    os.mkdir(comp, 0o700, dir_fd=cur_fd)
                except FileExistsError:
                    pass
                next_fd = os.open(comp, flags, dir_fd=cur_fd)
            old_fd = cur_fd
            cur_fd = next_fd
            os.close(old_fd)
        fd_owned = False
        return cur_fd
    except OSError as exc:
        raise ValueError(f"cannot safely open directory {_clip_path(parent)} ({_safe_os_error(exc)})") from None
    finally:
        if fd_owned and cur_fd is not None:
            os.close(cur_fd)


def _open_regular_readonly(path):
    """Open a regular file read-only via descriptor-pinned ancestor traversal
    (rejecting NUL bytes, '..' traversal, intermediate/final symlinks, and non-regular files such as FIFOs)."""
    if not hasattr(os, "O_NOFOLLOW") or not hasattr(os, "O_NONBLOCK") or not hasattr(os, "O_DIRECTORY"):
        raise ValueError(f"platform lacks O_NOFOLLOW/O_NONBLOCK/O_DIRECTORY for {_clip_path(path)}") from None
    raw_path = os.fspath(path)
    if not isinstance(raw_path, str) or "\x00" in raw_path:
        raise ValueError(f"invalid input file path {_clip_excerpt(raw_path)}") from None
    p = Path(raw_path)
    if any(part == ".." for part in p.parts) or not p.name or p.name in (".", ".."):
        raise ValueError(f"invalid input file path {_clip_path(path)}") from None
    dir_fd = _open_pinned_parent_dir(p.parent, create=False)
    try:
        flags = os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW
        try:
            fd = os.open(p.name, flags, dir_fd=dir_fd)
        except OSError as exc:
            raise ValueError(f"cannot safely open regular file {_clip_path(path)} ({_safe_os_error(exc)})") from None
    finally:
        os.close(dir_fd)
    fd_owned = True
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"non-regular input file rejected: {_clip_path(path)}") from None
        fh = os.fdopen(fd, "rb")
        fd_owned = False
        return fh
    finally:
        if fd_owned:
            os.close(fd)


class _IngestionBudget:
    """Shared run-wide byte, physical-line (including blanks), and record budget."""

    def __init__(self, *, max_bytes=None, max_lines=None, max_records=None):
        self.max_bytes = MAX_DATASET_BYTES if max_bytes is None else max_bytes
        self.max_lines = MAX_DATASET_PHYSICAL_LINES if max_lines is None else max_lines
        self.max_records = MAX_DATASET_RECORDS if max_records is None else max_records
        self.total_bytes = 0
        self.total_lines = 0
        self.total_records = 0

    def consume_line(self, nbytes, *, source, lineno):
        self.total_bytes += nbytes
        if self.total_bytes > self.max_bytes:
            raise ValueError(f"JSONL dataset exceeds {self.max_bytes} bytes in {_clip_path(source)} line {lineno}")
        self.total_lines += 1
        if self.total_lines > self.max_lines:
            raise ValueError(f"JSONL dataset exceeds {self.max_lines} physical lines in {_clip_path(source)} line {lineno}")

    def consume_record(self, *, source, lineno):
        self.total_records += 1
        if self.total_records > self.max_records:
            raise ValueError(f"JSONL dataset exceeds {self.max_records} records in {_clip_path(source)} line {lineno}")


def _read_bounded_line(stream, *, source, lineno):
    """Read one physical JSONL line up to MAX_JSONL_LINE_BYTES without unbounded allocation."""
    raw = stream.readline(MAX_JSONL_LINE_BYTES + 1)
    if len(raw) > MAX_JSONL_LINE_BYTES:
        raise ValueError(f"JSONL record exceeds {MAX_JSONL_LINE_BYTES} bytes in {_clip_path(source)} line {lineno}")
    return raw


def _iter_bounded_jsonl_lines(stream, *, source, budget):
    """Yield (offset, lineno, raw_line) for non-blank JSONL lines under shared byte,
    physical-line (covering blank lines), and record budgets."""
    lineno = 0
    while True:
        offset = stream.tell()
        raw_line = _read_bounded_line(stream, source=source, lineno=lineno + 1)
        if not raw_line:
            break
        lineno += 1
        budget.consume_line(len(raw_line), source=source, lineno=lineno)
        if not raw_line.strip(b" \t\r\n"):
            continue
        budget.consume_record(source=source, lineno=lineno)
        yield offset, lineno, raw_line


def _reject_duplicate_keys(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate JSON key {_clip_excerpt(k)}")
        obj[k] = v
    return obj


def _reject_json_constant(val):
    raise ValueError(f"nonstandard JSON constant {_clip_excerpt(val)}")


class _ExactFloat(float):
    """Float carrying its exact parsed Decimal lexeme for lossless range validation."""

    __slots__ = ("decimal",)

    def __new__(cls, val, dec):
        obj = super().__new__(cls, val)
        obj.decimal = dec
        return obj


def _parse_finite_float(s):
    if len(s) > MAX_FLOAT_CHARS:
        raise ValueError(f"JSON float exceeds {MAX_FLOAT_CHARS} chars")
    try:
        dec = Decimal(s)
    except InvalidOperation:
        raise ValueError(f"invalid JSON float {_clip_excerpt(s)}") from None
    if not dec.is_finite():
        raise ValueError(f"non-finite JSON float {_clip_excerpt(s)}")
    val = float(s)
    if not math.isfinite(val):
        raise ValueError(f"non-finite JSON float {_clip_excerpt(s)}")
    if dec != 0 and val == 0.0:
        raise ValueError(f"underflowing JSON float {_clip_excerpt(s)}")
    return _ExactFloat(val, dec)


def _parse_bounded_int(s):
    if s == "-0":
        raise ValueError("negative zero JSON integer rejected")
    digits = s[1:] if s.startswith("-") else s
    if len(digits) > MAX_INT_DIGITS:
        raise ValueError(f"JSON integer exceeds {MAX_INT_DIGITS} digits")
    return int(s)


def _validate_unicode_scalar(text, field_name):
    try:
        text.encode("utf-8", errors="strict")
    except UnicodeEncodeError:
        raise ValueError(f"invalid Unicode scalar in {field_name}") from None


def _check_json_tree(obj, max_depth=MAX_JSON_DEPTH):
    """Iteratively enforce nesting depth and valid Unicode scalars across every key and string."""
    stack = [(obj, 1)]
    while stack:
        cur, depth = stack.pop()
        if depth > max_depth:
            raise ValueError(f"JSON nesting exceeds {max_depth}")
        if isinstance(cur, dict):
            for k, v in cur.items():
                if isinstance(k, str):
                    _validate_unicode_scalar(k, "JSON key")
                if isinstance(v, str):
                    _validate_unicode_scalar(v, "JSON string")
                elif isinstance(v, (dict, list)):
                    stack.append((v, depth + 1))
        elif isinstance(cur, list):
            for v in cur:
                if isinstance(v, str):
                    _validate_unicode_scalar(v, "JSON string")
                elif isinstance(v, (dict, list)):
                    stack.append((v, depth + 1))


def parse_strict_json_object(raw_line, *, source, lineno):
    """Decode one bounded JSONL record strictly as a UTF-8 JSON object with
    duplicate-key, exact-Decimal finite-float, bounded-int, Unicode-scalar, and depth guards."""
    src_diag = _clip_path(source)
    if isinstance(raw_line, bytes):
        if len(raw_line) > MAX_JSONL_LINE_BYTES:
            raise ValueError(f"JSONL record exceeds {MAX_JSONL_LINE_BYTES} bytes in {src_diag} line {lineno}")
        try:
            text = raw_line.decode("utf-8", errors="strict")
        except UnicodeDecodeError:
            raise ValueError(f"invalid UTF-8 in {src_diag} line {lineno}") from None
    elif isinstance(raw_line, str):
        try:
            raw_bytes = raw_line.encode("utf-8", errors="strict")
        except UnicodeEncodeError:
            raise ValueError(f"invalid Unicode scalar in {src_diag} line {lineno}") from None
        if len(raw_bytes) > MAX_JSONL_LINE_BYTES:
            raise ValueError(f"JSONL record exceeds {MAX_JSONL_LINE_BYTES} bytes in {src_diag} line {lineno}")
        text = raw_line
    else:
        raise ValueError(f"expected str or bytes record in {src_diag} line {lineno}")
    try:
        obj = json.loads(
            text,
            object_pairs_hook=_reject_duplicate_keys,
            parse_constant=_reject_json_constant,
            parse_float=_parse_finite_float,
            parse_int=_parse_bounded_int,
        )
        _check_json_tree(obj)
    except (ValueError, RecursionError) as exc:
        raise ValueError(f"invalid JSON in {src_diag} line {lineno}: {_clip_excerpt(exc)}") from None
    if not isinstance(obj, dict):
        raise ValueError(f"expected JSON object in {src_diag} line {lineno}, got {type(obj).__name__}")
    return obj


def _read_lean_qualified_name(text, i):
    """Read a dot-separated Lean identifier/guillemet path starting at i."""
    n = len(text)
    segments = []
    first_quoted = False
    while i < n:
        ch = text[i]
        if ch == "«":
            if not segments:
                first_quoted = True
            end_q = text.find("»", i + 1)
            if end_q == -1:
                return None, False, i, "unterminated Lean quoted identifier"
            segments.append(text[i + 1 : end_q])
            i = end_q + 1
        elif ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] in "_'"):
                j += 1
            segments.append(text[i:j])
            i = j
        else:
            break
        if i + 1 < n and text[i] == "." and (text[i + 1] == "«" or text[i + 1].isalpha() or text[i + 1] == "_"):
            i += 1
            continue
        break
    return segments, first_quoted, i, None


def _is_definitions_root_path(segments):
    idx = 0
    while idx < len(segments) and segments[idx] == "_root_":
        idx += 1
    return idx < len(segments) and segments[idx].lower() in PLATFORM_ROOT_NAMESPACES


def _consume_lean_char_literal(text, i):
    """If text[i:] starts a Lean 4 character literal ('x', '\\\"', '\\x22', '\\u0022'),
    return the index immediately after its closing quote; otherwise return -1."""
    n = len(text)
    if i + 2 >= n or text[i] != "'":
        return -1
    if text[i + 1] == "\\":
        j = i + 2
        if j >= n:
            return -1
        esc = text[j]
        if esc == "x":
            if j + 3 < n and all(c in "0123456789abcdefABCDEF" for c in text[j + 1 : j + 3]) and text[j + 3] == "'":
                return j + 4
            return -1
        if esc == "u":
            if j + 5 < n and all(c in "0123456789abcdefABCDEF" for c in text[j + 1 : j + 5]) and text[j + 5] == "'":
                return j + 6
            return -1
        if j + 1 < n and text[j + 1] == "'":
            return j + 2
        return -1
    if text[i + 1] not in ("'", "\\", "\n", "\r") and text[i + 2] == "'":
        return i + 3
    return -1


def _scan_platform_namespace_directive(text):
    """Linear O(n) Lean-aware lexical scan detecting `import`, `open`, `namespace`,
    or `export` directives targeting root `Definitions`, handling Lean char literals,
    string literals, raw strings (r#\"...\"#), line comments, and nested block comments.
    Fails closed on unterminated comments, strings, or raw strings."""
    n = len(text)
    i = 0
    state = None  # None | "import" | "open" | "namespace" | "export"
    open_seen_ns = False
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if ch == "r":
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                hashes = j - (i + 1)
                close_delim = '"' + ("#" * hashes)
                pos = text.find(close_delim, j + 1)
                if pos == -1:
                    return "unterminated Lean raw string"
                i = pos + len(close_delim)
                state = None
                open_seen_ns = False
                continue
        if ch == "'":
            end_ch = _consume_lean_char_literal(text, i)
            if end_ch != -1:
                i = end_ch
            else:
                i += 1
            state = None
            open_seen_ns = False
            continue
        if ch == '"':
            i += 1
            closed = False
            while i < n:
                if text[i] == "\\":
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    closed = True
                    break
                i += 1
            if not closed:
                return "unterminated Lean string literal"
            state = None
            open_seen_ns = False
            continue
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            nl = text.find("\n", i + 2)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    i += 2
                elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth > 0:
                return "unterminated Lean block comment"
            continue
        if ch == "«" or ch.isalpha() or ch == "_":
            segments, first_quoted, i, error = _read_lean_qualified_name(text, i)
            if error is not None:
                return error
            single_kw = segments[0] if len(segments) == 1 and not first_quoted else None
            if state == "import":
                if _is_definitions_root_path(segments):
                    return "platform artifact root namespace directive"
                if single_kw in LEAN_IMPORT_MODIFIERS:
                    continue
                if single_kw in ("import", "open", "namespace", "export"):
                    state = single_kw
                    open_seen_ns = False
                else:
                    state = None
            elif state in ("namespace", "export"):
                if _is_definitions_root_path(segments):
                    return "platform artifact root namespace directive"
                if single_kw in ("import", "open", "namespace", "export"):
                    state = single_kw
                    open_seen_ns = False
                else:
                    state = None
            elif state == "open":
                if _is_definitions_root_path(segments):
                    return "platform artifact root namespace directive"
                if single_kw == "scoped" and not open_seen_ns:
                    continue
                if single_kw in LEAN_OPEN_TERMINATORS:
                    state = None
                    open_seen_ns = False
                elif single_kw in ("import", "open", "namespace", "export"):
                    state = single_kw
                    open_seen_ns = False
                else:
                    open_seen_ns = True
            else:
                if single_kw in ("import", "open", "namespace", "export"):
                    state = single_kw
                    open_seen_ns = False
            continue
        state = None
        open_seen_ns = False
        i += 1
    return None


def _has_platform_namespace_directive(text):
    return _scan_platform_namespace_directive(text) is not None


_has_definitions_import = _has_platform_namespace_directive


def check_pure_math_row(prompt, completion, *, extra_fields=()):
    """Lexical pure-math hygiene check. Rejects missing/non-string/blank/oversized
    required fields, platform-coupled imports/namespaces/headers/identifiers or
    unterminated lexical constructs across all fields, and prohibited completion tokens."""
    for field_name, text, required in (
        ("prompt", prompt, True),
        ("completion", completion, True),
        *((name, val, False) for name, val in extra_fields),
    ):
        if not isinstance(text, str):
            return f"non-string {field_name} ({type(text).__name__})"
        try:
            _validate_unicode_scalar(text, field_name)
        except ValueError as exc:
            return str(exc)
        if len(text) > MAX_FIELD_CHARS:
            return f"oversized {field_name} ({len(text)} > {MAX_FIELD_CHARS} chars)"
        if required and not text.strip():
            return f"blank {field_name}"
        if field_name == "module" and BARE_DEFINITIONS_MODULE_RE.match(text.strip()):
            return "platform artifact root namespace in module"
        if INFOTREE_MODULE_HEADER_RE.search(text):
            return f"platform artifact module header in {field_name}"
        scan_reason = _scan_platform_namespace_directive(text)
        if scan_reason is not None:
            return f"{scan_reason} in {field_name}"
        if PLATFORM_ARTIFACT_RE.search(text):
            return f"platform artifact (root namespace/Def_*/legacy wrapper/desk marker) in {field_name}"
    if UNSOUND_COMPLETION_RE.search(completion):
        return "unsound token (prohibited keyword) in completion"
    return None


def assert_pure_math_row(prompt, completion, *, source, lineno, extra_fields=()):
    reason = check_pure_math_row(prompt, completion, extra_fields=extra_fields)
    if reason is not None:
        raise ValueError(f"Pure-math LoRA hygiene rejected {_clip_path(source)} line {lineno}: {reason}")


def _optional_str_field(record, key, *, source, lineno):
    if key not in record:
        return ""
    val = record[key]
    if not isinstance(val, str):
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {_clip_path(source)} line {lineno}: non-string {key} ({type(val).__name__})"
        )
    return val


def load_proof_body_rows(path, *, budget=None):
    rows = []
    budget = _IngestionBudget() if budget is None else budget
    with _open_regular_readonly(path) as f:
        for _, lineno, raw_line in _iter_bounded_jsonl_lines(f, source=path, budget=budget):
            r = parse_strict_json_object(raw_line, source=path, lineno=lineno)
            keys = set(r)
            if keys == SFT_PC_KEYS:
                prompt, completion, source = r["prompt"], r["completion"], "repair_trace"
            elif keys == SFT_DIFF_KEYS:
                prompt, completion, source = r["failed_code"], r["repaired_code"], "diff"
            else:
                raise ValueError(
                    f"Pure-math LoRA hygiene rejected {_clip_path(path)} line {lineno}: unsupported SFT schema keys {_format_key_list(keys)}"
                )
            assert_pure_math_row(prompt, completion, source=path, lineno=lineno)
            rows.append({"prompt": prompt, "completion": completion, "source": source})
    return rows


def _parse_infotree_record(raw_line, *, source, lineno, build_features=False):
    src_diag = _clip_path(source)
    row = parse_strict_json_object(raw_line, source=source, lineno=lineno)
    unexpected = set(row) - INFOTREE_ALLOWED_KEYS
    if unexpected:
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: unexpected InfoTree keys {_format_key_list(unexpected)}"
        )
    if "tactic" not in row or "goals_before" not in row:
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: missing required tactic or goals_before"
        )
    raw_tactic = row["tactic"]
    if not isinstance(raw_tactic, str):
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: non-string tactic ({type(raw_tactic).__name__})"
        )
    if len(raw_tactic) > MAX_FIELD_CHARS:
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: oversized tactic ({len(raw_tactic)} > {MAX_FIELD_CHARS} chars)"
        )
    raw_goals = row["goals_before"]
    if isinstance(raw_goals, str):
        gb = raw_goals
    elif isinstance(raw_goals, list):
        if not raw_goals:
            raise ValueError(
                f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: empty goals_before list"
            )
        if len(raw_goals) > MAX_INFOTREE_GOALS:
            raise ValueError(
                f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: goals_before exceeds {MAX_INFOTREE_GOALS} entries"
            )
        for idx, item in enumerate(raw_goals):
            if not isinstance(item, str):
                raise ValueError(
                    f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: non-string goals_before[{idx}] ({type(item).__name__})"
                )
        gb = "\n".join(raw_goals)
    else:
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: invalid goals_before ({type(raw_goals).__name__})"
        )
    if len(gb) > MAX_FIELD_CHARS:
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: oversized goals_before ({len(gb)} > {MAX_FIELD_CHARS} chars)"
        )
    tactic = raw_tactic.strip()
    if not tactic or not gb.strip():
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: blank tactic or goals_before"
        )
    module = _optional_str_field(row, "module", source=source, lineno=lineno)
    decl_name = _optional_str_field(row, "decl_name", source=source, lineno=lineno)
    for k in ("line", "col"):
        if k in row:
            try:
                _validate_bounded_int(row[k], k, min_val=0)
            except ValueError:
                raise ValueError(
                    f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: invalid {k}"
                ) from None
    if "sha256" in row and (
        not isinstance(row["sha256"], str) or not SHA256_HEX_RE.fullmatch(row["sha256"])
    ):
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: invalid sha256"
        )
    ga = ""
    if "goals_after" in row:
        raw_ga = row["goals_after"]
        if isinstance(raw_ga, str):
            ga = raw_ga
        elif isinstance(raw_ga, list):
            # Closing tactics legitimately leave an empty goal list.
            if len(raw_ga) > MAX_INFOTREE_GOALS:
                raise ValueError(
                    f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: goals_after exceeds {MAX_INFOTREE_GOALS} items"
                )
            if not all(isinstance(goal, str) for goal in raw_ga):
                raise ValueError(
                    f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: non-string goals_after item"
                )
            ga = "\n".join(raw_ga)
        else:
            raise ValueError(
                f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: invalid goals_after"
            )
        if len(ga) > MAX_FIELD_CHARS:
            raise ValueError(
                f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: oversized goals_after ({len(ga)} > {MAX_FIELD_CHARS} chars)"
            )
    if "constants_used" not in row:
        consts = []
    else:
        consts = row["constants_used"]
        if not isinstance(consts, list) or len(consts) > MAX_INFOTREE_CONSTANTS:
            raise ValueError(
                f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: invalid constants_used"
            )
        for idx, c in enumerate(consts):
            if not isinstance(c, str):
                raise ValueError(
                    f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: non-string constants_used[{idx}]"
                )
    # Validate raw fields first for exact field attribution, then the constructed prompt for replay parity.
    assert_pure_math_row(
        gb,
        tactic,
        source=source,
        lineno=lineno,
        extra_fields=(("module", module), ("decl_name", decl_name), ("goals_after", ga)),
    )
    prompt = f"Module: {module}\nDeclaration: {decl_name}\nGoal state:\n{gb}\nEmit the next Lean 4 tactic:"
    assert_pure_math_row(prompt, tactic, source=source, lineno=lineno)
    for c in consts:
        reason = check_pure_math_row("ok", "ok", extra_fields=(("constants_used", c),))
        if reason is not None:
            raise ValueError(f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: {reason}")
    head = re.match(r"[\w'.!?]+|\S", tactic)[0]
    base_count = 1 + len(consts)
    features = Counter([("head", head), *(("const", c) for c in consts)]) if build_features else None
    total_features = base_count
    for m_tok in re.finditer(r"[\w'.]+|[^\s\w]", gb):
        total_features += 1
        if total_features > MAX_INFOTREE_FEATURES:
            raise ValueError(
                f"Pure-math LoRA hygiene rejected {src_diag} line {lineno}: InfoTree features exceed {MAX_INFOTREE_FEATURES}"
            )
        if build_features:
            features[("goal", m_tok.group(0))] += 1
    if not build_features:
        return head, None, total_features
    return head, dict(prompt=prompt, completion=tactic, source="infotree"), (features, total_features)


def info_pool(path, size, seed, *, budget=None):
    # Pass 1: validate records and index (offset, lineno, raw_sha256, feature_count) without materializing features.
    if type(size) is not int or size < 1:
        raise ValueError("Invalid InfoTree pool size")
    path_diag = _clip_path(path)
    strata = defaultdict(list)
    budget = _IngestionBudget() if budget is None else budget
    with _open_regular_readonly(path) as stream:
        for offset, lineno, line in _iter_bounded_jsonl_lines(stream, source=path, budget=budget):
            head, _, feat_count = _parse_infotree_record(line, source=path, lineno=lineno, build_features=False)
            digest = hashlib.sha256(line).digest()
            strata[head].append((offset, lineno, digest, feat_count))
        n = sum(map(len, strata.values()))
        if not n:
            raise ValueError("No eligible InfoTree rows")
        size = min(size, n)
        if size > MAX_INFOTREE_POOL_SIZE:
            raise ValueError(f"InfoTree selected pool exceeds {MAX_INFOTREE_POOL_SIZE} rows in {path_diag}")
        quotas = {h: size * len(v) // n for h, v in strata.items()}
        order = sorted(strata, key=lambda h: -(size * len(strata[h]) % n))
        for h in order[:size - sum(quotas.values())]:
            quotas[h] += 1
        rng = random.Random(seed)
        selected = [entry for h, v in strata.items() for entry in rng.sample(v, quotas[h])]
        planned_features = sum(entry[3] for entry in selected)
        if planned_features > MAX_INFOTREE_TOTAL_FEATURES:
            raise ValueError(
                f"InfoTree selected features ({planned_features}) exceed {MAX_INFOTREE_TOTAL_FEATURES} in {path_diag}"
            )
        pool = []
        materialized_features = 0
        for offset, rec_lineno, expected_digest, _ in sorted(selected):
            stream.seek(offset)
            raw_line = _read_bounded_line(stream, source=path, lineno=rec_lineno)
            if hashlib.sha256(raw_line).digest() != expected_digest:
                raise ValueError(f"InfoTree record mutated between indexing and sampling in {path_diag} line {rec_lineno}")
            _, row_dict, (features, feat_count) = _parse_infotree_record(
                raw_line, source=path, lineno=rec_lineno, build_features=True
            )
            materialized_features += feat_count
            if materialized_features > MAX_INFOTREE_TOTAL_FEATURES:
                raise ValueError(
                    f"InfoTree selected features exceed {MAX_INFOTREE_TOTAL_FEATURES} in {path_diag} line {rec_lineno}"
                )
            pool.append((row_dict, features))
        rng.shuffle(pool)
        return pool


def cosine_matrix(shard):
    import numpy as np
    from scipy.sparse import csr_matrix

    vocab, cols, values, starts = {}, [], [], [0]
    for _, features in shard:
        for key, count in Counter(features).items():
            cols.append(vocab.setdefault(key, len(vocab)))
            values.append(count)
        starts.append(len(cols))
    x = csr_matrix((values, cols, starts), shape=(len(shard), len(vocab)), dtype=np.float64)
    idf = 1 + np.log((1 + len(shard)) / (1 + np.bincount(cols)))
    x.data *= idf[x.indices]
    norms = np.sqrt(np.asarray(x.multiply(x).sum(axis=1)).ravel())
    x.data /= np.repeat(norms, np.diff(starts))
    sim = np.rint((x @ x.T).toarray() * 1_000_000).astype(np.int32)
    np.fill_diagonal(sim, 1_000_000)
    return sim


def celf(sim, k):
    """Exact lazy greedy. Stale gains are upper bounds by submodularity."""
    n = len(sim)
    if not 1 <= k <= n:
        raise ValueError("Invalid selection count")
    vectorized = hasattr(sim, 'shape')
    if vectorized:
        import numpy as np
        best = np.zeros(n, dtype=np.int32)
        gains = sim.sum(axis=1, dtype=np.int64)
    else:
        best = [0] * n
        gains = map(sum, sim)
    heap = [(-int(g), i, 0) for i, g in enumerate(gains)]
    heapq.heapify(heap)
    chosen, evaluations = [], n
    while len(chosen) < k:
        _, i, stamp = heapq.heappop(heap)
        if stamp != len(chosen):
            if vectorized:
                gain = int(np.maximum(sim[i] - best, 0).sum(dtype=np.int64))
            else:
                gain = sum(max(a - b, 0) for a, b in zip(sim[i], best))
            evaluations += 1
            heapq.heappush(heap, (-gain, i, len(chosen)))
            continue
        chosen.append(i)
        if vectorized:
            np.maximum(best, sim[i], out=best)
        else:
            best = list(map(max, best, sim[i]))

    # Each representative owns itself, even with identical vectors.
    if vectorized:
        owners = sim[chosen].argmax(axis=0)
        owners[chosen] = np.arange(k)
        gamma = np.bincount(owners, minlength=k).tolist()
    else:
        counts = Counter(chosen)
        for j in set(range(n)).difference(chosen):
            counts[max(chosen, key=lambda i: sim[i][j])] += 1
        gamma = [counts[i] for i in chosen]
    assert sum(gamma) == n and min(gamma) >= 1
    return chosen, gamma, evaluations


def _validate_bounded_int(val, name, *, min_val=None, max_val=None):
    """Require a native integer representable by the strict JSON reader."""
    if type(val) is not int:
        raise ValueError(f"Invalid {name}: expected integer")
    # Check the magnitude before conversion, including integers beyond Python's
    # own decimal conversion limit.
    if abs(val) >= 10 ** MAX_INT_DIGITS:
        raise ValueError(f"Invalid {name}: exceeds {MAX_INT_DIGITS} digits")
    if ((min_val is not None and val < min_val) or
            (max_val is not None and val > max_val)):
        raise ValueError(f"Invalid {name}: out of range")
    return val


def _requested_infotree_sample_size(sft_count, *, infotree_ratio, craig_coreset, craig_pool_size):
    """Compute the producer's requested pool ceiling, shared with replay."""
    if (type(infotree_ratio) not in (int, float) or
            not (0 < infotree_ratio < 1)):
        raise ValueError("Invalid infotree_ratio: expected a finite value strictly between zero and one")
    if type(craig_coreset) is not bool:
        raise ValueError("Invalid craig_coreset: expected bool")
    if craig_coreset:
        size = craig_pool_size
    else:
        size = max(1, round(sft_count * infotree_ratio / (1 - infotree_ratio)))
    return _validate_bounded_int(size, "requested InfoTree sample size", min_val=1,
                                 max_val=MAX_INFOTREE_POOL_SIZE)


def _validate_active_settings(args, *, pad_token_id, require_coreset_settings=False):
    """Validate active settings independently of any untrusted replay metadata."""
    active = {
        'seed': _validate_bounded_int(getattr(args, 'seed', None), 'seed'),
        'max_seq_len': _validate_bounded_int(getattr(args, 'max_seq_len', None),
                                             'max_seq_len', min_val=8),
        'pad_token_id': _validate_bounded_int(pad_token_id, 'pad_token_id'),
    }
    ratio = getattr(args, 'infotree_ratio', None)
    if type(ratio) not in (int, float):
        raise ValueError("Invalid infotree_ratio: expected int or float")
    try:
        ratio_dec = _exact_decimal(ratio)
    except ValueError:
        raise ValueError("Invalid infotree_ratio: expected finite number") from None
    if ratio_dec.is_signed() or not (Decimal(0) <= ratio_dec < Decimal(1)):
        raise ValueError("Invalid infotree_ratio: expected 0 <= ratio < 1")
    active['infotree_ratio'] = ratio
    if not require_coreset_settings:
        return active
    enabled = getattr(args, 'craig_coreset', None)
    if type(enabled) is not bool:
        raise ValueError("Invalid craig_coreset: expected bool")
    budget = getattr(args, 'craig_budget', None)
    if type(budget) not in (int, float):
        raise ValueError("Invalid craig_budget: expected int or float")
    try:
        budget_dec = _exact_decimal(budget)
    except ValueError:
        raise ValueError("Invalid craig_budget: expected finite number") from None
    if not (Decimal(0) < budget_dec <= Decimal(1)):
        raise ValueError("Invalid craig_budget: expected 0 < budget <= 1")
    active.update(
        craig_coreset=enabled,
        craig_budget=budget,
        craig_pool_size=_validate_bounded_int(
            getattr(args, 'craig_pool_size', None), 'craig_pool_size', min_val=1,
            max_val=MAX_INFOTREE_POOL_SIZE if enabled else None,
        ),
    )
    return active


def select_info(args, sft_count, *, budget=None):
    start = time.process_time()
    enabled = args.craig_coreset
    size = _requested_infotree_sample_size(
        sft_count, infotree_ratio=args.infotree_ratio, craig_coreset=enabled,
        craig_pool_size=args.craig_pool_size,
    )
    pool = info_pool(args.infotree_jsonl, size, args.seed, budget=budget)
    selected, evaluations, possible = [], 0, 0
    for offset in range(0, len(pool), CRAIG_SHARD_SIZE):
        shard = pool[offset:offset + CRAIG_SHARD_SIZE]
        n = len(shard)
        if enabled:
            k = max(1, round(args.craig_budget * n))
            indices, weights, calls = celf(cosine_matrix(shard), k)
            evaluations += calls
            possible += k * n - k * (k - 1) // 2
        else:
            indices, weights = range(n), [1] * n
        selected.extend(dict(shard[i][0], gamma=w) for i, w in zip(indices, weights))
    stats = dict(pool_rows=len(pool), selected_rows=len(selected),
                 total_gamma=sum(r['gamma'] for r in selected),
                 max_gamma=max(r['gamma'] for r in selected), celf_evals=evaluations,
                 celf_skip_frac=1.0 - evaluations / possible if possible else 0.0,
                 cpu_sec=time.process_time() - start)
    return selected, stats


def pack_examples(examples, limit, pad):
    # First fit over bins still able to accommodate the smallest document.
    capacity = limit // 8 * 8
    minimum = min(len(d['input_ids']) for d in examples)
    bins, remaining = [], {}
    for doc in sorted(examples, key=lambda d: -len(d['input_ids'])):
        n = len(doc['input_ids'])
        if not 0 < n <= capacity or len(doc['labels']) != n:
            raise ValueError("Invalid document length")
        idx = next((i for i, free in remaining.items() if free >= n), len(bins))
        if idx == len(bins):
            bins.append(dict(input_ids=[], labels=[], weights=[], position_ids=[], doc_ids=[]))
            remaining[idx] = capacity
        b = bins[idx]
        segment = b['doc_ids'][-1] + 1 if b['doc_ids'] else 0
        b['input_ids'].extend(doc['input_ids'])
        b['labels'].extend([-100] + doc['labels'][1:])
        b['position_ids'].extend(range(n))
        b['doc_ids'].extend([segment] * n)
        b['weights'].extend([doc['weight']] * n)
        remaining[idx] -= n
        if remaining[idx] < minimum:
            del remaining[idx]
    tokens = sum(len(b['input_ids']) for b in bins)
    for b in bins:
        pad_bin(b, -len(b['input_ids']) % 8, pad)
    stats = dict(num_examples=len(examples), num_bins=len(bins), total_tokens=tokens,
                 padding_waste_pct=100 * (1 - tokens / sum(len(b['input_ids']) for b in bins)),
                 avg_docs_per_bin=len(examples) / len(bins))
    return bins, stats


def pad_bin(b, count, pad):
    for key, value in dict(input_ids=pad, labels=-100, weights=0.,
                           position_ids=0, doc_ids=-1).items():
        b[key].extend([value] * count)


def allowed(query_doc, key_doc, query_pos, key_pos):
    return (query_doc >= 0) & (query_doc == key_doc) & (key_pos <= query_pos)


def build_loraplus_param_groups(named_params, profile, base_lr=2e-4, weight_decay=0.0):
    rates = {'1.5b': dict(lora_B=base_lr, lora_A_hidden=base_lr / 6,
                          lora_A_down=base_lr * (43 / 280)),
             '3b': dict(lora_B=base_lr, lora_A=base_lr / 8),
             '8b': dict(lora_B=base_lr, lora_A=base_lr / 8),
             'off': dict(all=base_lr)}[profile]
    groups = {key: dict(name=key, params=[], lr=lr, weight_decay=weight_decay)
              for key, lr in rates.items()}
    seen = set()
    for name, p in named_params:
        if not p.requires_grad:
            continue
        if id(p) in seen:
            raise ValueError(f"Duplicate parameter {name}")
        seen.add(id(p))
        parts = name.split('.')
        if profile == 'off':
            key = 'all'
        elif ('lora_B' in parts) == ('lora_A' in parts):
            raise ValueError(f"Unassigned or ambiguous parameter {name}")
        elif 'lora_B' in parts:
            key = 'lora_B'
        elif profile in ('3b', '8b'):
            key = 'lora_A'
        else:
            key = 'lora_A_down' if 'down_proj' in parts else 'lora_A_hidden'
        groups[key]['params'].append(p)
    if not seen or sum(len(g['params']) for g in groups.values()) != len(seen):
        raise ValueError("Incomplete trainable parameter coverage")
    return list(groups.values())


def resolve_profile(args, cfg):
    if args.loraplus_profile != 'auto':
        return args.loraplus_profile
    for name, dims in [('1.5b', (1536, 8960)), ('3b', (2048, 11008)), ('8b', (4096, 12288))]:
        if (cfg.hidden_size, cfg.intermediate_size) == dims:
            return name
    for name in ('1.5b', '3b', '8b'):
        if name in args.base_model.lower():
            return name
    raise ValueError("Unknown model dimensions, specify --loraplus-profile")


def encode_rows(rows, tok, max_seq_len):
    docs = []
    for row in rows:
        msgs = [{"role": "user", "content": row["prompt"]},
                {"role": "assistant", "content": row["completion"]}]
        prompt_text = tok.apply_chat_template(msgs[:1], tokenize=False, add_generation_prompt=True)
        full_text = tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=False)
        if not prompt_text or not full_text.startswith(prompt_text) or len(full_text) <= len(prompt_text):
            raise ValueError("Expected a prompt prefix and assistant targets")
        prompt = tok(prompt_text, add_special_tokens=False)["input_ids"]
        comp = tok(full_text[len(prompt_text):], add_special_tokens=False)["input_ids"]
        ids = prompt + comp
        if not prompt or ids[:len(prompt)] != prompt or len(ids) <= len(prompt):
            raise ValueError("Expected a prompt prefix and assistant targets")
        width = max_seq_len // 8 * 8
        start = len(prompt)
        if start >= width:
            if row['source'] != 'infotree':
                continue
            # Preserve every representative's mass by trimming long goals
            # from the left, keeping at least one prompt token.
            start = max(1, width - (len(ids) - len(prompt)))
            ids = ids[len(prompt)-start:]
        ids = ids[:width]
        docs.append(dict(input_ids=ids, labels=[-100] * start + ids[start:],
                         weight=row.get('gamma', 1.0)))
    if rows and not docs:
        raise ValueError("No supervised tokens after truncation")
    return docs


def _exact_decimal(val):
    if type(val) is int:
        return Decimal(val)
    if isinstance(val, _ExactFloat):
        return val.decimal
    if type(val) is float:
        if not math.isfinite(val):
            raise ValueError("non-finite float")
        return Decimal(str(val))
    raise ValueError("expected finite number")


def _coreset_shard_plan(pool_rows, craig_coreset, craig_budget):
    """Derive exact per-shard (sizes, selection counts, possible CELF evals) matching select_info."""
    full, rem = divmod(pool_rows, CRAIG_SHARD_SIZE)
    shards = [CRAIG_SHARD_SIZE] * full + ([rem] if rem else [])
    if craig_coreset:
        shard_ks = [max(1, round(craig_budget * n)) for n in shards]
        possible = sum(k * n - k * (k - 1) // 2 for n, k in zip(shards, shard_ks))
    else:
        shard_ks = list(shards)
        possible = 0
    return shards, shard_ks, possible


def _validate_coreset_meta(replay, *, active, sft_count):
    if not isinstance(replay, dict):
        raise ValueError("Invalid coreset")
    unexpected_meta = set(replay) - CORESET_META_KEYS
    if unexpected_meta:
        raise ValueError(f"Invalid coreset metadata keys {_format_key_list(unexpected_meta)}")
    missing_meta = CORESET_META_KEYS - set(replay)
    if missing_meta:
        raise ValueError(f"Missing coreset metadata keys {_format_key_list(missing_meta)}")
    _validate_bounded_int(replay['seed'], 'coreset metadata seed')
    _validate_bounded_int(replay['max_seq_len'], 'coreset metadata max_seq_len', min_val=8)
    _validate_bounded_int(replay['pad'], 'coreset metadata pad')
    if (type(replay['craig_coreset']) is not bool or
            not isinstance(replay['dataset_sha256'], str) or
            not SHA256_HEX_RE.fullmatch(replay['dataset_sha256'])):
        raise ValueError("Invalid coreset metadata field types or ranges")
    try:
        ratio_dec = _exact_decimal(replay['ratio'])
        budget_dec = _exact_decimal(replay['craig_budget'])
    except ValueError:
        raise ValueError("Invalid coreset metadata field types or ranges") from None
    if (not (Decimal(0) < ratio_dec < Decimal(1)) or
            not (0 < replay['ratio'] < 1) or
            not (Decimal(0) < budget_dec <= Decimal(1)) or
            not (0 < replay['craig_budget'] <= 1) or
            not (active['infotree_ratio'] > 0)):
        raise ValueError("Invalid coreset metadata field types or ranges")
    if (replay['seed'] != active['seed'] or
            replay['max_seq_len'] != active['max_seq_len'] or
            replay['pad'] != active['pad_token_id'] or
            ratio_dec != _exact_decimal(active['infotree_ratio']) or
            replay['ratio'] != active['infotree_ratio'] or
            replay['craig_coreset'] is not active['craig_coreset'] or
            budget_dec != _exact_decimal(active['craig_budget']) or
            replay['craig_budget'] != active['craig_budget']):
        raise ValueError("Coreset replay metadata does not match active training settings")
    requested_size = _requested_infotree_sample_size(
        sft_count, infotree_ratio=active['infotree_ratio'],
        craig_coreset=active['craig_coreset'], craig_pool_size=active['craig_pool_size'],
    )
    stats = replay['stats']
    if not isinstance(stats, dict):
        raise ValueError("Invalid coreset stats")
    unexpected_stats = set(stats) - CORESET_STATS_KEYS
    if unexpected_stats:
        raise ValueError(f"Invalid coreset stats keys {_format_key_list(unexpected_stats)}")
    missing_stats = CORESET_STATS_KEYS - set(stats)
    if missing_stats:
        raise ValueError(f"Missing coreset stats keys {_format_key_list(missing_stats)}")
    for k in ('selected_rows', 'total_gamma', 'pool_rows', 'max_gamma'):
        _validate_bounded_int(stats[k], f'coreset stat {k}', min_val=1,
                              max_val=MAX_INFOTREE_POOL_SIZE)
    pool_rows = stats['pool_rows']
    if pool_rows > requested_size:
        raise ValueError(f"Invalid coreset stat pool_rows: exceeds requested sample size {requested_size}")
    selected_rows = stats['selected_rows']
    total_gamma = stats['total_gamma']
    max_gamma = stats['max_gamma']
    shards, shard_ks, possible = _coreset_shard_plan(
        pool_rows, active['craig_coreset'], active['craig_budget'],
    )
    if total_gamma != pool_rows or selected_rows != sum(shard_ks):
        raise ValueError("Invalid coreset aggregate counts")
    max_feasible_gamma = max(n - k + 1 for n, k in zip(shards, shard_ks))
    if max_gamma > max_feasible_gamma or max_gamma * selected_rows < total_gamma:
        raise ValueError("Invalid coreset stat max_gamma")
    _validate_bounded_int(stats['celf_evals'], 'coreset stat celf_evals',
                          min_val=0, max_val=possible)
    try:
        skip_dec = _exact_decimal(stats['celf_skip_frac'])
    except ValueError:
        raise ValueError("Invalid coreset stat celf_skip_frac") from None
    skip_f = float(stats['celf_skip_frac'])
    if (skip_dec.is_signed() or not (Decimal(0) <= skip_dec <= Decimal(1)) or
            not math.isfinite(skip_f) or not (0.0 <= skip_f <= 1.0)):
        raise ValueError("Invalid coreset stat celf_skip_frac")
    stats['celf_skip_frac'] = skip_f
    if not replay['craig_coreset']:
        if stats['celf_evals'] != 0 or skip_dec != Decimal(0) or max_gamma != 1:
            raise ValueError("Invalid coreset uniform-mode stats")
    else:
        evals = stats['celf_evals']
        if evals < pool_rows or skip_dec >= Decimal(1) or skip_f >= 1.0:
            raise ValueError("Invalid coreset CRAIG-mode stats")
        expected_skip_f = 1.0 - evals / possible
        if skip_dec != Decimal(str(expected_skip_f)) or skip_f != expected_skip_f:
            raise ValueError("Invalid coreset CRAIG-mode stats")
    try:
        cpu_dec = _exact_decimal(stats['cpu_sec'])
    except ValueError:
        raise ValueError("Invalid coreset stat cpu_sec") from None
    cpu_f = float(stats['cpu_sec'])
    if cpu_dec.is_signed() or cpu_dec < Decimal(0) or not math.isfinite(cpu_f) or cpu_f < 0.0:
        raise ValueError("Invalid coreset stat cpu_sec")
    stats['cpu_sec'] = cpu_f
    return stats, shards, shard_ks


def _validate_coreset_row(r, *, source, lineno):
    if ('gamma' not in r or type(r['gamma']) is not int or
            not (1 <= r['gamma'] <= CRAIG_SHARD_SIZE) or r.get('source') != 'infotree'):
        raise ValueError("Invalid coreset")
    unexpected = set(r) - CORESET_ALLOWED_KEYS
    if unexpected:
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {_clip_path(source)} line {lineno}: unexpected coreset keys {_format_key_list(unexpected)}"
        )
    if 'prompt' not in r or 'completion' not in r:
        raise ValueError(
            f"Pure-math LoRA hygiene rejected {_clip_path(source)} line {lineno}: missing required prompt or completion"
        )
    module = _optional_str_field(r, 'module', source=source, lineno=lineno)
    decl_name = _optional_str_field(r, 'decl_name', source=source, lineno=lineno)
    assert_pure_math_row(
        r['prompt'],
        r['completion'],
        source=source,
        lineno=lineno,
        extra_fields=(('module', module), ('decl_name', decl_name)),
    )


def _write_coreset_stream(fd, info, meta, *, max_bytes=None, max_lines=None, max_records=None):
    byte_cap = MAX_DATASET_BYTES if max_bytes is None else max_bytes
    line_cap = MAX_DATASET_PHYSICAL_LINES if max_lines is None else max_lines
    rec_cap = MAX_DATASET_RECORDS if max_records is None else max_records
    if len(info) > rec_cap or len(info) > line_cap:
        raise ValueError(f"Serialized coreset exceeds remaining replay record/line budget ({len(info)} > {min(rec_cap, line_cap)})")
    total_written = 0
    with os.fdopen(fd, 'wb', closefd=False) as f:
        for i, row in enumerate(info):
            _validate_bounded_int(row.get('gamma'), 'coreset gamma', min_val=1,
                                  max_val=CRAIG_SHARD_SIZE)
            line_bytes = (json.dumps(row if i else dict(row, _metadata=meta), allow_nan=False) + '\n').encode('utf-8')
            if len(line_bytes) > MAX_JSONL_LINE_BYTES:
                raise ValueError(f"Serialized coreset record {i + 1} exceeds {MAX_JSONL_LINE_BYTES} bytes")
            total_written += len(line_bytes)
            if total_written > byte_cap:
                raise ValueError(f"Serialized coreset exceeds remaining replay byte budget ({byte_cap} bytes)")
            f.write(line_bytes)
        f.flush()
        os.fsync(fd)


def _publish_coreset_atomic(out_path, info, meta, *, max_bytes=None, max_lines=None, max_records=None):
    """Publish a validated coreset file atomically without overwriting existing targets.
    Walks and pins every ancestor component via dir_fd + O_DIRECTORY|O_NOFOLLOW and
    publishes an unnamed O_TMPFILE inode directly via /proc/self/fd linkat; fails closed
    when descriptor-bound publication primitives are unavailable."""
    if not info:
        raise ValueError("Cannot save empty coreset")

    out_path = Path(out_path)
    if "\x00" in os.fspath(out_path):
        raise ValueError("Invalid coreset destination path: embedded NUL")
    if any(p == ".." for p in out_path.parts):
        raise ValueError(f"Invalid coreset destination path: {_clip_path(out_path)}")
    name = out_path.name
    if not name or name in (".", ".."):
        raise ValueError(f"Invalid coreset destination path: {_clip_path(out_path)}")
    if not hasattr(os, "O_TMPFILE") or not hasattr(os, "O_NOFOLLOW") or not hasattr(os, "O_DIRECTORY"):
        raise ValueError("platform lacks O_TMPFILE/O_NOFOLLOW/O_DIRECTORY required for descriptor-bound coreset publication")
    # Path collapses repeated separators, including the two slashes in a URL.
    # Restore that delimiter only for diagnostic redaction, never for filesystem I/O.
    diag_path = os.fspath(out_path).replace(':/', '://')
    dir_fd = _open_pinned_parent_dir(out_path.parent, create=True)
    try:
        try:
            tmp_fd = os.open(".", os.O_TMPFILE | os.O_WRONLY, 0o600, dir_fd=dir_fd)
        except OSError as exc:
            raise ValueError(
                f"descriptor-bound O_TMPFILE coreset publication unavailable in {_clip_path(out_path.parent)} ({_safe_os_error(exc)})"
            ) from None
        try:
            _write_coreset_stream(
                tmp_fd, info, meta,
                max_bytes=max_bytes, max_lines=max_lines, max_records=max_records,
            )
            try:
                os.link(f"/proc/self/fd/{tmp_fd}", name, dst_dir_fd=dir_fd, follow_symlinks=True)
            except FileExistsError:
                raise FileExistsError(
                    errno.EEXIST, f"coreset destination already exists: {_clip_path(diag_path)}"
                ) from None
        except FileExistsError as exc:
            if exc.errno == errno.EEXIST and exc.__suppress_context__:
                raise
            raise ValueError(
                f"cannot publish coreset {_clip_path(diag_path)} ({_safe_os_error(exc)})"
            ) from None
        except OSError as exc:
            raise ValueError(
                f"cannot publish coreset {_clip_path(diag_path)} ({_safe_os_error(exc)})"
            ) from None
        finally:
            os.close(tmp_fd)
    finally:
        os.close(dir_fd)


def prepare_data(args, tok):
    pad_token_id = getattr(tok, 'pad_token_id', None)
    active = _validate_active_settings(args, pad_token_id=pad_token_id)
    if (args.load_coreset or args.save_coreset or
            (args.infotree_jsonl and active['infotree_ratio'] > 0)):
        active = _validate_active_settings(
            args, pad_token_id=pad_token_id, require_coreset_settings=True,
        )
    budget = _IngestionBudget()
    sft = load_proof_body_rows(args.train_jsonl, budget=budget)
    val_rows = load_proof_body_rows(args.val_jsonl, budget=budget)
    if not sft:
        raise ValueError("Empty SFT dataset")
    sft_val_bytes = budget.total_bytes
    sft_val_lines = budget.total_lines
    sft_val_records = budget.total_records
    info, stats, replay = [], {}, None
    if args.load_coreset:
        info = []
        running_gamma = 0
        max_gamma_seen = 0
        shards, shard_ks = [], []
        shard_idx = 0
        shard_rows_seen = 0
        shard_gamma_sum = 0
        with _open_regular_readonly(args.load_coreset) as f:
            for _, lineno, raw_line in _iter_bounded_jsonl_lines(f, source=args.load_coreset, budget=budget):
                if replay is not None and len(info) >= stats['selected_rows']:
                    raise ValueError("Invalid coreset")
                r = parse_strict_json_object(raw_line, source=args.load_coreset, lineno=lineno)
                if replay is None:
                    if '_metadata' not in r:
                        raise ValueError("Missing coreset metadata")
                    replay = r.pop('_metadata')
                    stats, shards, shard_ks = _validate_coreset_meta(
                        replay, active=active, sft_count=len(sft),
                    )
                _validate_coreset_row(r, source=args.load_coreset, lineno=lineno)
                if shard_idx >= len(shards):
                    raise ValueError("Invalid coreset")
                cur_n, cur_k = shards[shard_idx], shard_ks[shard_idx]
                if r['gamma'] > stats['max_gamma'] or r['gamma'] > cur_n - cur_k + 1:
                    raise ValueError("Invalid coreset stat max_gamma")
                running_gamma += r['gamma']
                if running_gamma > stats['total_gamma']:
                    raise ValueError("Invalid coreset")
                shard_rows_seen += 1
                shard_gamma_sum += r['gamma']
                if shard_gamma_sum > cur_n:
                    raise ValueError("Invalid coreset shard gamma sum")
                if shard_rows_seen == cur_k:
                    if shard_gamma_sum != cur_n:
                        raise ValueError("Invalid coreset shard gamma sum")
                    shard_idx += 1
                    shard_rows_seen = 0
                    shard_gamma_sum = 0
                if r['gamma'] > max_gamma_seen:
                    max_gamma_seen = r['gamma']
                info.append(r)
        if replay is None:
            raise ValueError("Missing coreset metadata")
        if (len(info) != stats['selected_rows'] or running_gamma != stats['total_gamma'] or
                shard_idx != len(shards) or shard_rows_seen != 0):
            raise ValueError("Invalid coreset")
        if stats['max_gamma'] != max_gamma_seen:
            raise ValueError("Invalid coreset stat max_gamma")
    elif args.infotree_jsonl and active['infotree_ratio'] > 0:
        info, stats = select_info(args, len(sft), budget=budget)

    def mass(docs):
        return sum(d['weight'] * sum(y != -100 for y in d['labels']) for d in docs)

    train = encode_rows(sft, tok, active['max_seq_len'])
    extra = encode_rows(info, tok, active['max_seq_len'])
    if not train:
        raise ValueError("Empty SFT dataset")
    if extra:
        ratio = active['infotree_ratio']
        scale = mass(train) * ratio / ((1 - ratio) * mass(extra))
        for d in extra:
            d['weight'] *= scale
        train.extend(extra)
    random.Random(active['seed']).shuffle(train)
    digest = hashlib.sha256()
    for doc in train:
        digest.update(json.dumps(doc, separators=(',', ':')).encode())
    meta = None
    if replay is not None or args.save_coreset:
        meta = dict(
            seed=active['seed'],
            max_seq_len=active['max_seq_len'],
            ratio=active['infotree_ratio'],
            pad=active['pad_token_id'],
            craig_coreset=active['craig_coreset'],
            craig_budget=active['craig_budget'],
            dataset_sha256=digest.hexdigest(),
            stats=stats,
        )
    if replay is not None and meta != replay:
        raise ValueError("Coreset replay changed seed, settings or encoded training data")
    bins, metrics = pack_examples(train, active['max_seq_len'], active['pad_token_id'])
    metrics.update(coreset=stats, dataset_sha256=digest.hexdigest(), seed=active['seed'],
                   dropped_examples=len(sft) + len(info) - len(train))
    val = encode_rows(val_rows, tok, active['max_seq_len'])
    if not val:
        raise ValueError("Empty validation dataset")
    val_bins = pack_examples(val, active['max_seq_len'], active['pad_token_id'])[0]
    if args.save_coreset:
        if not info:
            raise ValueError("Cannot save empty coreset")
        _validate_coreset_meta(meta, active=active, sft_count=len(sft))
        _publish_coreset_atomic(
            args.save_coreset,
            info,
            meta,
            max_bytes=budget.max_bytes - sft_val_bytes,
            max_lines=budget.max_lines - sft_val_lines,
            max_records=budget.max_records - sft_val_records,
        )
    return bins, val_bins, metrics


def write_json(path, data, mode="w"):
    text = json.dumps(data, indent=2, allow_nan=False) + '\n'
    with path.open(mode, encoding='utf8') as f:
        f.write(text)


def verify_export(directory):
    def checksum(path):
        with path.open('rb') as f:
            digest = hashlib.sha256()
            for block in iter(lambda: f.read(1024 * 1024), b''):
                digest.update(block)
            return digest.hexdigest()

    hashes = {p.relative_to(directory).as_posix(): checksum(p)
              for p in sorted(directory.rglob('*')) if p.is_file()}
    write_json(directory / 'sha256sums.json', hashes)
    (directory / 'SHA256SUMS').write_text(''.join(
        f'{digest}  {name}\n' for name, digest in hashes.items()))
    for name, expected in json.loads((directory / 'sha256sums.json').read_text()).items():
        if checksum(directory / name) != expected:
            raise IOError(f"SHA-256 mismatch for {name}")


def supervised_weights(batch):
    return batch['weights'][:, 1:][batch['labels'][:, 1:] != -100].float()


def normalize_loss(weighted_sum, batch_weight, window_weight=None):
    denominator = batch_weight if window_weight is None else window_weight
    if not denominator > 0:
        raise ValueError("Expected positive supervised weight")
    return weighted_sum / denominator


def resolve_backbone_and_head(model):
    """Unwrap DDP and PEFT LoRA, retaining the injected adapter layers."""
    model = getattr(model, "module", model)
    if hasattr(model, "get_base_model"):
        model = model.get_base_model()
    backbone = getattr(model, "model", None)
    if backbone is None:
        backbone = getattr(model, "base_model", None)
    head = getattr(model, "lm_head", None)
    if backbone is model or not callable(backbone) or not callable(head):
        raise ValueError("expected a transformer backbone and lm_head")
    return backbone, head


def sliced_lm_head_loss(hidden, lm_head, inputs, cross_entropy, window_weight=None,
                        return_outputs=False):
    targets = inputs["labels"][:, 1:]
    active = targets != -100
    rows = hidden[:, :-1][active]
    if len(rows) == 0:
        raise ValueError("no active supervised tokens")
    logits = lm_head(rows)
    losses = cross_entropy(logits.float(), targets[active], reduction="none")
    weights = inputs["weights"][:, 1:][active].float()
    loss = normalize_loss((losses * weights).sum(), weights.sum(), window_weight)
    return (loss, {"logits": logits}) if return_outputs else loss


def configure_checkpointing(model, enabled):
    if enabled:
        model.config.use_cache = False
        model.gradient_checkpointing_enable()
        model.enable_input_require_grads()


def run_torch_training(args):
    os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
    import torch
    from peft import LoraConfig, PeftModelForCausalLM
    from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer, Trainer, TrainingArguments, set_seed

    started = time.monotonic()
    set_seed(args.seed)
    out = Path(args.output_dir)
    out.mkdir(parents=True, exist_ok=True)
    tok = AutoTokenizer.from_pretrained(args.base_model, trust_remote_code=False)
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token
    train_ds, val_ds, metrics = prepare_data(args, tok)
    print(json.dumps(metrics), flush=True)
    write_json(out / 'metrics.json', metrics)

    # Older Qwen constructors don't accept a use_kernels keyword.
    cfg = AutoConfig.from_pretrained(args.base_model)
    cfg.use_kernels = False
    profile = resolve_profile(args, cfg)
    model = AutoModelForCausalLM.from_pretrained(
        args.base_model, config=cfg, torch_dtype=torch.bfloat16,
        device_map="auto", attn_implementation="sdpa")
    configure_checkpointing(model, args.gradient_checkpointing)

    class PackedLora(PeftModelForCausalLM):
        # Keep both trainable stages inside the forward wrapped by DDP/Accelerate.
        def forward(self, *args, packed=None, window_weight=None, return_outputs=False, **kwargs):
            if packed is None:
                return super().forward(*args, **kwargs)
            backbone, head = resolve_backbone_and_head(self)
            outputs = backbone(*args, **kwargs, use_cache=False, return_dict=True)
            return sliced_lm_head_loss(outputs.last_hidden_state, head, packed,
                                       torch.nn.functional.cross_entropy, window_weight,
                                       return_outputs)

    model = PackedLora(model, LoraConfig(
        base_model_name_or_path=args.base_model,
        r=args.lora_r, lora_alpha=args.lora_alpha, use_rslora=args.use_rslora,
        lora_dropout=args.lora_dropout, target_modules=args.target_modules.split(','),
        task_type=args.task_type))

    def collate(rows):
        width = max(len(r['input_ids']) for r in rows)
        batch = []
        for row in rows:
            b = {key: list(v) for key, v in row.items()}
            pad_bin(b, width - len(b['input_ids']), tok.pad_token_id)
            batch.append(b)
        return {key: torch.tensor([b[key] for b in batch]) for key in batch[0]}

    class WeightedPackedTrainer(Trainer):
        def create_optimizer(self):
            if self.optimizer is None:
                groups = build_loraplus_param_groups(
                    self.model.named_parameters(remove_duplicate=False), profile,
                    self.args.learning_rate, self.args.weight_decay)
                self.optimizer = torch.optim.AdamW(groups)
            return self.optimizer

        def get_batch_samples(self, *args, **kwargs):
            batches, _ = super().get_batch_samples(*args, **kwargs)
            # Trainer passes this same denominator to each step in the window.
            return batches, sum(supervised_weights(batch).sum() for batch in batches)

        def compute_loss(self, model, inputs, return_outputs=False, num_items_in_batch=None):
            docs = inputs['doc_ids']
            pos = torch.arange(docs.size(1), device=docs.device)
            keep = allowed(docs[:, :, None], docs[:, None, :], pos[:, None], pos[None, :])
            mask = torch.zeros_like(keep, dtype=torch.bfloat16)
            mask.masked_fill_(~keep, torch.finfo(mask.dtype).min)
            return model(input_ids=inputs['input_ids'], position_ids=inputs['position_ids'],
                         attention_mask=mask[:, None], packed=inputs,
                         window_weight=num_items_in_batch, return_outputs=return_outputs)

    targs = TrainingArguments(
        output_dir=args.output_dir,
        num_train_epochs=args.epochs,
        per_device_train_batch_size=args.batch_size,
        gradient_accumulation_steps=args.grad_accum,
        learning_rate=args.lr,
        warmup_steps=int(args.warmup_steps),
        bf16=True,
        remove_unused_columns=False,
        label_names=["labels"],
        prediction_loss_only=True,
        per_device_eval_batch_size=args.batch_size,
        save_strategy="steps",
        save_steps=args.save_steps,
        save_total_limit=3,
        eval_strategy="steps",
        eval_steps=args.save_steps,
        logging_steps=10,
        report_to="none",
        seed=args.seed,
    )
    trainer = WeightedPackedTrainer(
        model=model,
        args=targs,
        train_dataset=train_ds,
        eval_dataset=val_ds,
        data_collator=collate,
    )
    trainer.model_accepts_loss_kwargs = True
    resume = args.resume_from_checkpoint
    if resume == "auto":
        ckpts = sorted(glob.glob(os.path.join(args.output_dir, "checkpoint-*")), key=os.path.getmtime)
        resume = ckpts[-1] if ckpts else None
    result = trainer.train(resume_from_checkpoint=resume)
    evaluation = trainer.evaluate()
    trainer.save_model(str(out / "adapter"))
    if not trainer.is_world_process_zero():
        return
    metrics.update(wall_sec=time.monotonic() - started, train_loss=result.training_loss,
                   eval_loss=evaluation['eval_loss'], loraplus_profile=profile)
    write_json(out / 'train_metrics.json', metrics)
    if args.merge_bf16:
        dest = out / 'merged-bf16'
        dest.mkdir()
        merged = trainer.model.to(dtype=torch.bfloat16).merge_and_unload(safe_merge=True)
        merged.save_pretrained(dest, safe_serialization=True)
        tok.save_pretrained(dest)
        verify_export(dest)
    sync_to_gcs(args.output_dir, args.gcs_ckpt_dir)


def sync_to_gcs(local_dir, gcs_uri):
    if not gcs_uri:
        return
    subprocess.run(["gcloud", "storage", "rsync", "-r", local_dir, gcs_uri], check=True)


def smoke_packing():
    docs = []
    for i, n in enumerate([740, 1300, 1000, 990, 9]):
        ids = [(j + i) % 3 for j in range(n)]
        docs.append(dict(input_ids=ids, labels=ids[:1] + [-100] + ids[2:], weight=0.5 + i))
    bins, stats = pack_examples(docs, 2048, 7)
    assert stats['num_bins'] == 2
    expected = [[docs[1], docs[0]], [docs[2], docs[3], docs[4]]]

    def term(context, pos, target, w):
        logits = [(context + pos + j) % 5 for j in range(3)]
        return w * (math.log(sum(map(math.exp, logits))) - logits[target]), w

    def mean(terms):
        losses, weights = zip(*terms)
        return math.fsum(losses) / math.fsum(weights)

    reference, packed = [], []
    for doc in docs:
        context = 0
        for j in range(1, len(doc['labels'])):
            context += doc['input_ids'][j-1]
            if doc['labels'][j] != -100:
                reference.append(term(context, j-1, doc['labels'][j], doc['weight']))
    for b, segments in zip(bins, expected):
        ids, ds = b['input_ids'], b['doc_ids']
        assert len(ids) <= 2048 and len(ids) % 8 == 0
        start = 0
        for d, segment in enumerate(segments):
            end = start + len(segment['input_ids'])
            assert ids[start:end] == segment['input_ids']
            assert ds[start:end] == [d] * (end-start)
            assert b['position_ids'][start:end] == list(range(end-start))
            assert b['labels'][start] == -100
            start = end
        assert all(x == 7 for x in ids[start:])
        assert all(x == -100 for x in b['labels'][start:])
        for i, d in enumerate(ds):
            context = 0
            for j, other in enumerate(ds):
                visible = allowed(d, other, i, j)
                assert visible == (d >= 0 and d == other and j <= i)
                if visible:
                    context += ids[j]
            if i+1 < len(ids) and b['labels'][i+1] != -100:
                packed.append(term(context, b['position_ids'][i], b['labels'][i+1], b['weights'][i+1]))
    assert mean(packed) == mean(reference)
    return stats


def smoke_celf():
    for points in ([0, 0, 1, 2, 4, 7, 8, 9], [1, 1, 1], [0, 2, 4]):
        sim = [[1_000_000 - abs(i-j)*100_000 for j in points] for i in points]
        n = len(points)
        greedy = []
        for k in range(1, n+1):
            def objective(i):
                return sum(max(sim[r][j] for r in greedy + [i]) for j in range(n))
            greedy.append(max((i for i in range(n) if i not in greedy), key=objective))
            chosen, gamma, _ = celf(sim, k)
            assert chosen == greedy and sum(gamma) == n
            owners = [j if j in greedy else min(greedy, key=lambda i: abs(points[i]-points[j]))
                      for j in range(n)]
            assert gamma == [owners.count(i) for i in greedy]


def smoke_groups():
    class Param:
        requires_grad = True

    params = [(f'{proj}.lora_{side}.default.weight', Param())
              for proj in ('q_proj', 'k_proj', 'v_proj', 'o_proj', 'gate_proj', 'up_proj', 'down_proj')
              for side in 'AB']
    for profile in ('1.5b', '3b', '8b'):
        groups = build_loraplus_param_groups(params, profile)
        assert len(groups) == (3 if profile == '1.5b' else 2)
        rates = {p: g['lr'] for g in groups for p in g['params']}
        assert len(rates) == sum(len(g['params']) for g in groups) == len(params)
        for name, p in params:
            expected = 2e-4 if 'lora_B' in name else (
                2.5e-5 if profile in ('3b', '8b') else 43/1400000 if 'down_proj' in name else 1/30000)
            assert rates[p] == expected
        for bad in [params[0], ('unassigned', Param())]:
            try:
                build_loraplus_param_groups(params + [bad], profile)
            except ValueError:
                continue
            raise AssertionError("Accepted invalid parameter coverage")


def smoke_bpe_boundary():
    """Model the Qwen2.5 assistant newline/indentation merge with synthetic IDs."""
    header = "<|im_start|>assistant\n"
    completion = "  have h : True := by\n  trivial\n"

    class BoundaryTokenizer:
        def apply_chat_template(self, messages, *, tokenize, add_generation_prompt):
            assert not tokenize
            prefix = messages[0]["content"] + "<|im_end|>\n" + header
            if add_generation_prompt:
                return prefix
            return prefix + messages[1]["content"] + "<|im_end|>\n"

        def __call__(self, text, *, add_special_tokens):
            assert not add_special_tokens
            # Collapse newline + indentation before matching standalone indentation.
            pieces = text.replace(header + "  ", header[:-1] + "①").replace("  ", "②")
            return {"input_ids": list(map(ord, pieces))}

    tok = BoundaryTokenizer()
    row = {"prompt": "Prove True", "completion": completion, "source": "repair_trace"}
    prefix = row["prompt"] + "<|im_end|>\n" + header
    suffix = completion + "<|im_end|>\n"
    prompt_ids = tok(prefix, add_special_tokens=False)["input_ids"]
    target_ids = tok(suffix, add_special_tokens=False)["input_ids"]
    concat_ids = tok(prefix + suffix, add_special_tokens=False)["input_ids"]
    assert concat_ids[:len(prompt_ids)] != prompt_ids
    assert target_ids[0] == ord("②")
    doc, = encode_rows([row], tok, 128)
    assert doc["input_ids"][:len(prompt_ids)] == prompt_ids
    assert doc["input_ids"][len(prompt_ids):] == target_ids
    assert doc["labels"] == [-100] * len(prompt_ids) + target_ids


def run_synthetic_resume_smoke(out_dir):
    """Fast local CPU 2-step -> interrupt -> resume-to-step-4 checkpoint continuity test."""
    out = Path(out_dir)
    if any(path.is_symlink() for path in (out, *out.parents)):
        raise ValueError("Smoke output path must not contain symlinks")
    if out.exists():
        if not out.is_dir() or any(out.iterdir()):
            raise ValueError("Smoke output must be a new or empty directory")
    else:
        out.mkdir(parents=True, exist_ok=False)
    # Deterministic toy linear model: y = w * x + b over 4 synthetic steps
    data = [(1.0, 3.0), (2.0, 5.0), (3.0, 7.0), (4.0, 9.0)]
    lr = 0.05

    def step_sgd(w, b, x, y):
        pred = w * x + b
        err = pred - y
        loss = 0.5 * err * err
        w -= lr * err * x
        b -= lr * err
        return w, b, loss

    # Reference uninterrupted 4-step run
    rw, rb = 0.1, 0.0
    ref_losses = []
    for x, y in data:
        rw, rb, l = step_sgd(rw, rb, x, y)
        ref_losses.append(l)

    # Phase 1: run steps 1..2, save checkpoint, simulate interruption
    w, b = 0.1, 0.0
    p1_losses = []
    for step_idx in range(2):
        x, y = data[step_idx]
        w, b, l = step_sgd(w, b, x, y)
        p1_losses.append(l)
    ckpt_dir = os.path.join(out_dir, "checkpoint-2")
    os.makedirs(ckpt_dir, exist_ok=False)
    ckpt_path = os.path.join(ckpt_dir, "trainer_state.json")
    with open(ckpt_path, "x") as f:
        json.dump({"global_step": 2, "w": w, "b": b, "losses": p1_losses}, f)

    # Phase 2: reload checkpoint-2 and resume steps 3..4
    with open(ckpt_path) as f:
        st = json.load(f)
    assert st["global_step"] == 2
    w2, b2, losses2 = st["w"], st["b"], list(st["losses"])
    for step_idx in range(st["global_step"], 4):
        x, y = data[step_idx]
        w2, b2, l = step_sgd(w2, b2, x, y)
        losses2.append(l)
    ckpt4_dir = os.path.join(out_dir, "checkpoint-4")
    os.makedirs(ckpt4_dir, exist_ok=False)
    with open(os.path.join(ckpt4_dir, "trainer_state.json"), "x") as f:
        json.dump({"global_step": 4, "w": w2, "b": b2, "losses": losses2}, f)

    assert (w2, b2, losses2) == (rw, rb, ref_losses)
    stats = smoke_packing()
    smoke_celf()
    smoke_groups()
    smoke_bpe_boundary()
    stats.update(bpe_boundary_parity=True, celf_parity=True, loraplus_parity=True, packed_loss_parity=True)
    write_json(out / 'metrics.json', stats, mode='x')
    print(json.dumps({
        **stats,
        "smoke": "synthetic_resume_ok",
        "phase1_step": 2,
        "resumed_final_step": 4,
        "exact_weight_parity": True,
        "final_loss": round(losses2[-1], 6),
        "checkpoint_dir": ckpt4_dir,
    }))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--synthetic-resume-smoke", action="store_true")
    ap.add_argument("--base-model", default="Qwen/Qwen2.5-Coder-3B-Instruct")
    ap.add_argument("--train-jsonl", default="")
    ap.add_argument("--val-jsonl", default="")
    ap.add_argument("--infotree-jsonl", default="")
    ap.add_argument("--infotree-ratio", type=float, default=0.25)
    ap.add_argument("--output-dir")
    ap.add_argument("--gcs-ckpt-dir", default="")
    ap.add_argument("--resume-from-checkpoint", default=None)
    ap.add_argument("--max-seq-len", type=int, default=2048)
    ap.add_argument("--epochs", type=float, default=2.0)
    ap.add_argument("--batch-size", type=int, default=1)
    ap.add_argument("--grad-accum", type=int, default=16)
    ap.add_argument("--lr", type=float, default=2e-4)
    ap.add_argument("--warmup-steps", type=int, default=50)
    ap.add_argument("--save-steps", type=int, default=100)
    ap.add_argument("--lora-r", type=int, default=16)
    ap.add_argument("--lora-alpha", type=int, default=8)
    ap.add_argument("--lora-dropout", type=float, default=0.05)
    ap.add_argument("--use-rslora", action=argparse.BooleanOptionalAction, default=True)
    ap.add_argument("--target-modules", default="q_proj,k_proj,v_proj,o_proj,gate_proj,up_proj,down_proj")
    ap.add_argument("--task-type", default="CAUSAL_LM")
    ap.add_argument("--gradient-checkpointing", action="store_true")
    ap.add_argument("--loraplus-profile", choices=["auto", "8b", "3b", "1.5b", "off"], default="auto")
    ap.add_argument("--craig-coreset", action=argparse.BooleanOptionalAction)
    ap.add_argument("--craig-budget", type=float, default=0.25)
    ap.add_argument("--craig-pool-size", type=int, default=12000)
    ap.add_argument("--save-coreset")
    ap.add_argument("--load-coreset")
    ap.add_argument("--merge-bf16", action="store_true")
    ap.add_argument("--seed", type=int, default=42)
    args = ap.parse_args()
    if args.synthetic_resume_smoke:
        if not __debug__:
            ap.error("Smoke checks require assertions enabled")
        if args.output_dir is None:
            with tempfile.TemporaryDirectory() as out_dir:
                run_synthetic_resume_smoke(out_dir)
        else:
            run_synthetic_resume_smoke(args.output_dir)
    else:
        if args.output_dir is None:
            args.output_dir = "./lora-v2-out"
        if args.craig_coreset is None:
            args.craig_coreset = bool(args.infotree_jsonl or args.load_coreset)
        if not 0 < args.craig_budget <= 1 or args.craig_pool_size < 1:
            ap.error("CRAIG requires a positive pool and budget in (0,1]")
        if args.max_seq_len < 8 or not 0 <= args.infotree_ratio < 1:
            ap.error("Require max_seq_len >= 8 and infotree_ratio in [0,1)")
        if args.save_coreset and (args.load_coreset or not args.infotree_jsonl or not args.infotree_ratio):
            ap.error("--save-coreset requires fresh InfoTree selection with positive ratio")
        if args.load_coreset and not args.infotree_ratio:
            ap.error("Coreset replay requires a positive InfoTree ratio")
        run_torch_training(args)


if __name__ == "__main__":
    main()
