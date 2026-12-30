"""Build deterministic tactic grammars and check lexical scope without running Lean."""

import argparse
from collections import Counter
from collections.abc import Iterable
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re
import sqlite3
from urllib.parse import quote


# Wave 8: keep unconstrained ngram(5) with post-generation lexical and Lean /check preflight.
CONSTRAINED_NGRAM_INCOMPATIBLE_STACK = (
    "vLLM 0.36.0 + llguidance 1.7.6 + ngram(5) under structured_outputs.grammar "
    "rejected drafted EOS token [151645] with HTTP 500"
)

FORBIDDEN_IDENTIFIERS = frozenset({"sorry", "admit", "sorryAx", "axiom"})
CORE_TACTICS_AND_KEYWORDS = frozenset("""
simp simp_all dsimp simpa rw rwa exact apply intro intros rintro rcases obtain
have haveI let letI set calc ring ring_nf linarith nlinarith omega norm_num norm_cast
push_cast push_neg push Not aesop grind decide trivial rfl constructor left right
ext ext1 funext congr congr! cases induction use refine refine' specialize clear revert subst
contradiction exfalso by_contra by_contra! by_cases field_simp positivity gcongr abel module
tauto fin_cases interval_cases lia split split_ifs convert choose wlog classical
symm trans assumption done change suffices show from rename_i generalize repeat
first try all_goals any_goals focus case next by at with using only in fun match
if then else do where this unfold apply_fun True False And Or Iff Eq Ne
Nat Int Rat Real Complex ℕ ℤ ℚ ℝ ℂ
Fin List Set Finset Option Prod Sum Subtype Bool Prop Type Sort True.intro
And.intro And.left And.right Or.inl Or.inr Eq.refl Eq.symm Eq.trans Iff.intro
Iff.mp Iff.mpr fun_prop continuity measurability filter_upwards nontriviality
bound polyrith exact? apply? rw_search simp? rw? decide_cbv norm_fin ring1
linear_combination zify qify rify lift mod_cast exact_mod_cast assumption_mod_cast
peel gcongr? ac_rfl decide! exists forall true false some none nil cons zero succ
one add mul sub div mod le lt ge gt mem subset univ empty insert union inter
sdiff compl range Icc Ico Ioc Ioo card length map filter foldl foldr sum prod abs
min max pow sqrt exp log sin cos pi fst snd val property mp mpr refl elim rec casesOn ind
""".split()) - FORBIDDEN_IDENTIFIERS

_SEGMENT = r"[^\W\d][\w']*"
_NAME = rf"{_SEGMENT}(?:\.{_SEGMENT})*[?!]?"
_IDENTIFIER = re.compile(_NAME)
_OPEN = dict(zip("([{⟨⦃", ")]}⟩⦄"))
_CLOSE = set(_OPEN.values())


def _forbidden(name):
    return FORBIDDEN_IDENTIFIERS.intersection(name.rstrip("?!").split("."))


def validate_identifier(ident: str) -> str:
    """Accept ordinary unquoted Lean names, excluding placeholder components."""
    if (not isinstance(ident, str) or not _IDENTIFIER.fullmatch(ident)
            or _forbidden(ident) or any(
                not (part[0].isalpha() or part[0] == "_") for part in ident.split(".")
            )):
        raise ValueError(f"Invalid or forbidden Lean identifier: {ident!r}")
    return ident


def _names(values, *, skip_invalid=False):
    if isinstance(values, (str, bytes)) or not isinstance(values, Iterable):
        raise ValueError("Expected an iterable of identifiers")
    names = set()
    for value in values:
        try:
            names.add(validate_identifier(value))
        except ValueError:
            if not skip_invalid:
                raise
    return names


# Scan comment boundaries even inside nested comments, where quotes and --
# have no special significance. Keep newline tokens for tactic boundaries.
_TOKEN = re.compile(
    r'(?P<fence>```lean\b|```)|(?P<comment>/-|-/)|(?P<line>--[^\n]*)|(?P<space>[^\S\n]+)'
    r'|(?P<string>"(?:[^"\\]|\\.)*"|\'(?:[^\'\\\n]|\\.)\')'
    r"|(?P<inverse>⁻¹'?)|(?P<number>[0-9]+(?:\.[0-9]+)?)"
    rf'|(?P<name>{_NAME})|(?P<other>:=|=>|<;>|.)', re.DOTALL
)


def _scan(source, errors):
    pos = depth = 0
    while pos < len(source):
        if depth:
            if source.startswith("/-", pos):
                depth += 1
                pos += 2
            elif source.startswith("-/", pos):
                depth -= 1
                pos += 2
            else:
                pos += 1
            continue
        match = _TOKEN.match(source, pos)
        pos = match.end()
        token = match[0]
        if token == "/-":
            depth = 1
        elif token == "-/":
            errors.append("unexpected comment closer")
        elif token == '"':
            errors.append("unterminated string")
        elif match.lastgroup not in ("space", "line"):
            yield match
    if depth:
        errors.append("unterminated comment")


def _plain(token):
    return "." not in token and token != "_" and _IDENTIFIER.fullmatch(token)


def _binder_run(tokens, start):
    while start < len(tokens) and (_plain(tokens[start]) or tokens[start] == "_"):
        yield start
        start += 1


def extract_in_scope_identifiers(
    header: str, theorem_stmt: str, retrieved_premises: Iterable[str] | None = None,
    *, skip_invalid: bool = False,
) -> list[str]:
    names = set(CORE_TACTICS_AND_KEYWORDS)
    if type(skip_invalid) is not bool:
        raise ValueError("expected boolean skip_invalid")
    premises = _names(() if retrieved_premises is None else retrieved_premises,
                      skip_invalid=skip_invalid)
    names.update(premises)
    tails = Counter(name.split(".")[-1] for name in premises)
    names.update(tail for tail, count in tails.items() if count == 1)
    for source, is_header in ((header, True), (theorem_stmt, False)):
        tokens = [m[0] for m in _scan(source, []) if m[0] != "\n"]
        for i, token in enumerate(tokens):
            if token == "let" or (is_header and token in {"def", "lemma", "theorem"}):
                candidates = tokens[i+1:i+2]
            elif token in {"(", "{", "⦃", "[", "∀", "∃", "forall", "exists", "fun", "λ"}:
                candidates = [tokens[j] for j in _binder_run(tokens, i + 1)]
                end = i + 1 + len(candidates)
                if token in _OPEN and tokens[end:end+1] != [":"]:
                    continue
            else:
                continue
            for name in candidates:
                if name != "_":
                    try:
                        names.add(validate_identifier(name))
                    except ValueError:
                        pass  # Free-form source may contain non-name tokens.
    return sorted(names)


def _literal(text):
    return json.dumps(text, ensure_ascii=False)


def _alternatives(strings):
    return " | ".join(map(_literal, strings))


def _prefix_rules(charset):
    """Stop prose (including <think>...</think>) at the first block marker.

    Each state remembers the longest suffix that could still start a marker.
    A wildcard prefix would also accept arbitrary tactics before a later marker.
    """
    markers = {
        "```lean\n": 'block "\\n```" ws*',
        ":= by ": "block",
        ":= by\n": "block",
        ":= by\t": "block",
        ":= by\r": "block",
    }
    prefixes = sorted({m[:i] for m in markers for i in range(len(m))},
                      key=lambda p: (len(p), p))
    states = {p: f"prefix{i}" for i, p in enumerate(prefixes)}
    escapes = {"\n": r"\n", "\r": r"\r", "\t": r"\t"}
    for prefix in prefixes:
        chars = sorted({p[len(prefix)] for p in [*prefixes, *markers]
                        if p.startswith(prefix) and len(p) > len(prefix)} | {":", "`"})
        excluded = "".join(escapes.get(c, c) for c in chars)
        choices = [charset(f"[^{excluded}]") + " prefix0"]
        for char in chars:
            value = prefix + char
            suffix = next(p for p in reversed(prefixes) if value.endswith(p))
            choices.append(f"{_literal(char)} {markers.get(value, states[suffix])}")
        yield states[prefix], " | ".join(choices)


def build_tactic_grammar(
    allowed_idents: Iterable[str], format: str = "lark", allow_free_reasoning_prefix: bool = True
) -> str:
    """Emit longest names first, breaking ties lexicographically for stable cache keys.

    This constrains tokens and nesting. Lean still checks layout and elaboration.
    """
    if format not in ("lark", "gbnf"):
        raise ValueError(f"Unsupported grammar format: {format}")
    names = sorted(_names(allowed_idents), key=lambda s: (-len(s), s))
    if not names:
        raise ValueError("Expected at least one allowed identifier")
    lark = format == "lark"

    def charset(pattern):
        return f"/{pattern}/" if lark else pattern

    root = "start" if lark else "root"
    rules = {root: "prefix0" if allow_free_reasoning_prefix else 'block | ":= by" ws+ block'}
    if allow_free_reasoning_prefix:
        rules.update(_prefix_rules(charset))
    # A word must end before another can start. Otherwise two permitted
    # identifiers could be concatenated into an arbitrary new name.
    rules.update({
        "block": "ws* (word | symbol word?) (separator+ word)* separator*",
        "separator": "ws | symbol",
        "projection": '"." ' + charset("[0-9]") + "+",
        "word": "ident projection* | number | string | " + _alternatives(["_", "λ", "''", "!", "?"]),
        "ident": _alternatives(names),
        "number": charset("[0-9]") + '+ ("." ' + charset("[0-9]") + "+)?",
        "string": r'"\"" (' + charset(r'[^"\\\n]') + r' | "\\" ' + charset(r'[^\n]') + r')* "\""',
        "ws": charset(r"[ \t\r\n]"),
        "symbol": "group | " + _alternatives(
            "<;> ; · | => ↦ := ← → ↔ ∧ ∨ ¬ ∀ ∃ :: : , @ ∘ ∈ ∉ ⊆ ∪ ∩ × ⁻¹' ⁻¹ "
            "+ - * / ^ = ≠ ≤ ≥ < > % ∣ ∅ ∑ ∏ ∞ ▸ ⊢".split()
        ) + ' | "." ws',
        "group": " | ".join(f'{_literal(a)} (block | ws*) {_literal(b)}' for a, b in _OPEN.items()),
    })
    joiner = ": " if lark else " ::= "
    return "".join(f"{name}{joiner}{rule}\n" for name, rule in rules.items())


def build_vllm_extra_body(
    allowed_idents: Iterable[str], *, format: str = "lark", allow_free_reasoning_prefix: bool = True
) -> dict[str, object]:
    """Pass Lark or GBNF via structured_outputs.grammar for a compatible
    vLLM backend (llguidance/XGrammar). Select the dialect supported by the server.
    """
    grammar = build_tactic_grammar(allowed_idents, format, allow_free_reasoning_prefix)
    return {"structured_outputs": {"grammar": grammar}}


@dataclass(frozen=True)
class ValidationResult:
    ok: bool
    tactic_block: str
    errors: tuple[str, ...]
    forbidden: tuple[str, ...]
    unbalanced: tuple[str, ...]
    out_of_scope: tuple[str, ...]
    local_binders: tuple[str, ...]

    def to_dict(self):
        return asdict(self)


_PROJECTIONS = {"mp", "mpr", "left", "right", "fst", "snd", "val", "property", "symm", "trans"}
_PATTERNS = {"rintro", "obtain", "choose"}
_SINGLE = {"let", "letI", "set", "have", "haveI", "suffices"}


def _proof_tokens(text, errors):
    think = re.match(r"\s*<think>.*?</think>", text, re.DOTALL)
    if think:
        text = text[think.end():]
    # Scan both delimiters with Lean's comment and literal handling. Report
    # lexical errors only on the extracted block, as for declaration wrappers.
    fences = (m for m in _scan(text, []) if m.lastgroup == "fence")
    fence = next((m for m in fences if m[0] == "```lean"), None)
    if fence:
        close = next(fences, None)
        text = text[fence.end():close.start() if close else None]
        if not close:
            errors.append("unterminated Lean fence")
    tokens = []
    start = 0
    depth = 0
    in_decl_header = False
    local_assignment = False
    for match in _scan(text, errors):
        token = match[0]
        if token in _OPEN:
            depth += 1
        elif token in _CLOSE and depth > 0:
            depth -= 1
        if depth == 0:
            if token in {"theorem", "lemma", "example", "def"}:
                in_decl_header = True
                local_assignment = False
            elif (token in _SINGLE or token == "obtain") and not in_decl_header:
                local_assignment = True
        if (not fence and not start and not local_assignment and depth == 0
                and token == "by" and tokens and tokens[-1] == ":="):
            start = match.end()
            tokens.clear()
            errors.clear()
            in_decl_header = False
            continue
        tokens.append(token)
    return text[start:].strip(), tokens


def _local_positions(tokens):
    """Recognize binder positions, leaving types, sources and RHS terms to check."""
    positions = set()
    for i, token in enumerate(tokens):
        j = i + 1
        if token in _SINGLE:
            positions.add(j)
        elif token in {"intro", "intros", "rename_i", "case", "fun", "λ", "∀", "∃", "forall", "exists"}:
            positions.update(_binder_run(tokens, j))
            if j < len(tokens) and tokens[j] in {"(", "{", "⦃"}:
                positions.update(_binder_run(tokens, j + 1))
        elif token == "generalize":
            while j < len(tokens) and tokens[j] not in {"\n", ";", "at"}:
                if tokens[j] == "=":
                    positions.add(j + 1)
                elif tokens[j] == ":":
                    positions.add(j - 1)
                j += 1
        elif token == "|":
            branch = list(_binder_run(tokens, j))
            end = j + len(branch)
            if end < len(tokens) and tokens[end] == "=>":
                positions.update(branch)
        elif token in _PATTERNS or token == "with":
            if token == "with":
                k = i - 1
                while k >= 0 and tokens[k] not in {"\n", ";", "rcases", "set"}:
                    k -= 1
                if k < 0 or tokens[k] not in {"rcases", "set"}:
                    continue
            while j < len(tokens) and tokens[j] != "using":
                if _plain(tokens[j]):
                    positions.add(j)
                elif tokens[j] not in {"⟨", "⟩", "(", ")", ",", "|", "_"}:
                    break
                j += 1
    return positions


def validate_tactic_block(text: str, allowed_idents: Iterable[str]) -> ValidationResult:
    """Fast lexical preflight. Local scope is cumulative in source order."""
    allowed = _names(allowed_idents)
    errors = []
    block, tokens = _proof_tokens(text, errors)
    if not any(t != "\n" for t in tokens):
        errors.append("empty tactic block")
    positions = _local_positions(tokens)
    stack, unbalanced = [], []
    forbidden, unknown, local = set(), set(), set()
    for i, token in enumerate(tokens):
        if token in _OPEN:
            stack.append(token)
        elif token in _CLOSE:
            if stack and _OPEN[stack[-1]] == token:
                stack.pop()
            else:
                unbalanced.append(token)
        elif token not in {"_", "λ"} and _IDENTIFIER.fullmatch(token):
            if bad := _forbidden(token):
                forbidden.update(bad)
            elif i in positions and _plain(token):
                local.add(token)
            elif token not in allowed and token not in local:
                root, *fields = token.split(".")
                if not (fields and (root in local or root in allowed)
                        and all(field in _PROJECTIONS for field in fields)):
                    unknown.add(token)
    unbalanced.extend(stack)
    for label, items in (("forbidden", forbidden), ("unbalanced", unbalanced),
                         ("out of scope", unknown)):
        if items:
            errors.append(f"{label}: {', '.join(sorted(items))}")
    return ValidationResult(not errors, block, tuple(errors), tuple(sorted(forbidden)),
                            tuple(unbalanced), tuple(sorted(unknown)), tuple(sorted(local)))


def _check_corpus(db_path: Path, limit: int):
    if limit <= 0:
        raise ValueError("--limit must be positive")
    db = sqlite3.connect(f"file:{quote(str(db_path))}?mode=ro", uri=True)
    counts = Counter(total=0, passed=0, forbidden_hits=0, unbalanced_hits=0, out_of_scope_hits=0)
    unknown = Counter()
    try:
        db.execute("PRAGMA query_only = ON")
        columns = {row[1] for row in db.execute("PRAGMA table_info(repair_traces)")}

        def column(*options, default=None):
            for option in options:
                if option in columns:
                    return f'"{option}"'
            if default is not None:
                return default
            raise ValueError(f"repair_traces missing column for {options[0]}")

        proof = column("repaired_code", "tactic_block", "proof", "proof_text", "completion", "response", "tactics")
        header = column("header", "lean_header", default="''")
        stmt = column("goal_statement", "theorem_stmt", "theorem_statement", "statement", "theorem", "prompt", default="''")
        premises = column("retrieved_rungs_json", "retrieved_premises", "premises", default="'[]'")
        filters = [f'"{key}" = 1' for key in ("verified_ok", "verified", "accepted", "is_verified", "is_accepted")
                   if key in columns]
        if not filters:
            filters.append(f"lower({column('status', 'verdict', 'result')}) IN ('verified', 'accepted')")
        query = (f"SELECT {header}, {stmt}, {premises}, {proof} FROM repair_traces "
                 f"WHERE {' OR '.join(filters)} LIMIT ?")
        for head, statement, raw, text in db.execute(query, (limit,)):
            names = json.loads(raw or "[]")
            if not isinstance(names, list):
                raise ValueError("Expected a JSON list of retrieved premises")
            allowed = extract_in_scope_identifiers(head or "", statement or "", names)
            result = validate_tactic_block(text or "", allowed)
            counts["total"] += 1
            counts["passed"] += result.ok
            for key in ("forbidden", "unbalanced", "out_of_scope"):
                counts[key + "_hits"] += bool(getattr(result, key))
            unknown.update(result.out_of_scope)
    finally:
        db.close()
    total = counts["total"]
    return dict(counts, failed=total - counts["passed"],
                coverage_pct=round(100 * counts["passed"] / total, 2) if total else 0.0,
                top_out_of_scope=unknown.most_common(20))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--emit-grammar", action="store_true")
    mode.add_argument("--check-corpus", type=Path)
    parser.add_argument("--limit", type=int, default=500)
    parser.add_argument("--theorem", default="")
    parser.add_argument("--header", default="")
    parser.add_argument("--premise", action="append")
    parser.add_argument("--format", choices=("lark", "gbnf"), default="lark")
    parser.add_argument("--no-reasoning-prefix", action="store_true")
    parser.add_argument("--vllm-extra-body", action="store_true")
    args = parser.parse_args()
    try:
        if args.check_corpus is not None:
            print(json.dumps(_check_corpus(args.check_corpus, args.limit)))
        else:
            names = extract_in_scope_identifiers(args.header, args.theorem, args.premise)
            grammar = build_vllm_extra_body(names, format=args.format,
                                             allow_free_reasoning_prefix=not args.no_reasoning_prefix)
            if args.vllm_extra_body:
                print(json.dumps(grammar))
            else:
                print(grammar["structured_outputs"]["grammar"], end="")
    except (sqlite3.Error, ValueError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
