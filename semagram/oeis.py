"""Conjectures from the OEIS: read them, test them against the terms, rank them.

The On-Line Encyclopedia of Integer Sequences (oeis.org) is licensed CC BY-SA 4.0. Every
conjecture kept here is cited by its A-number and links back to its entry. The whole database
is read from the OEIS's own mirror, github.com/oeis/oeisdata, cloned shallow and without a
checkout into `.semagram/corpus/oeisdata/` (git-ignored); the entries are read out of git as
text, in the OEIS internal format, and nothing in them is run.

A conjecture is *tested* when its formula parses and agrees with every known term of the
sequence, and *refuted by the terms* when it parses and some term disagrees. The parser reads
plain arithmetic in `n` and earlier terms `a(n - k)`: `a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3)` or
`a(n) = (n^3 + 5n)/6`. Anything else stays untested.

The ranking puts first what the loop can most likely prove in core Lean: a tested formula, about
a sequence defined by a formula or a recurrence, with nothing about primes, divisors or limits.

An entry may be settled elsewhere. lefttosolve.com's proofs are read from its corpus (`agents.py`);
other published proofs are listed by hand in `research/settled-elsewhere.json`, each source with
where it was read and when. The ranking puts entries proved there last and names the source, and
`cycle` refuses a target that names one, unless it is asked for a second proof.
"""

from __future__ import annotations

import json
import re
import subprocess
from collections.abc import Callable, Iterator
from fractions import Fraction
from pathlib import Path

from . import paths

MIRROR = "https://github.com/oeis/oeisdata.git"
LICENSE = "OEIS, CC BY-SA 4.0 (https://oeis.org/wiki/The_OEIS_End-User_License_Agreement)"

CONJ_RE = re.compile(r"\bconjectur", re.I)
# Words that say a conjecture was settled, unless negated ("no proof") or limited ("verified for n <= 1000").
SETTLED_RE = re.compile(
    r"\b(?:proved|proven|proof|confirmed|verified|established|disproved|disproven|counterexample|false"
    r"|now a theorem|is true|consequence of|follows from)\b",
    re.I,
)
# Before the word: negated or hypothetical ("no proof", "if the conjecture is true").
NEGATED_RE = re.compile(
    r"\b(?:no|not|without|unproved|yet to be|lacks?|lacking|if|whether|assuming|provided|suppose"
    r"|may|might|would|could|then)\b[^.;]{0,80}$",
    re.I,
)
# After it: only so far ("verified for n <= 1000"), or only on a condition.
LIMITED_RE = re.compile(
    r"^[^.;]{0,40}?(?:(?:<=|<|≤)\s*\d|\b(?:up to|to|through|until|below|less than)\s+(?:n\s*=\s*)?\d"
    r"|\bup\s+(?:to|through)\b|\bfirst\s+[\d,]+|\b(?:numerically|computationally|empirically)\b)"
    r"|^\s*,?\s*(?:if|iff|provided|assuming)\b",
    re.I,
)
# "Follows from" settles nothing when what it follows from is itself a conjecture or a hypothesis.
RESTS_RE = re.compile(r"^[^.;]{0,60}?(?:conjectur|hypothes)", re.I)
FORMULA_RE = re.compile(
    r"\ba\(n\)\s*=\s*(?P<rhs>[^;,]+?)(?=\s+for\b|\s+if\b|\s+with\b|\s+-\s+_|[;,]|\.\s|\.?$)"
)
# Where a formula starts to hold: "for n > 2", ", n>2", "(n >= 3)".
FROM_RE = re.compile(r"(?<!\w)n\s*(?P<op>>=|>|≥)\s*(?P<k>-?\d+)")
# Claims that mention a formula but are not "a(n) = formula": limits, sums, existence, extremes.
NOT_FORMULA_RE = re.compile(
    r"\blim|\bsum_|\bsufficiently\b|\binfinit|\bexist|\blargest\b|\bsmallest\b|\bmonoton|\biff\b|"
    r"\bof the form\b|\bno n\b|\bfor hexagons|\bfor squares|\bfor (?:equilateral )?triangles",
    re.I,
)
# A claim about some n only, or one side of an "if": "if n is ...", "for odd n", "for only n = 1".
CONDITION_RE = re.compile(
    r"\s*(?:,\s*)?(?:for\s+)?\b(?:if|only|when(?:ever)?|unless|(?:all\s+)?(?:n\s+(?:is\s+)?)?(?:odd|even|prime)"
    r"|is in)\b"
    r"|.{0,30}?(?:\bmod\b|\(mod)",
    re.I,
)
HARD_WORDS = re.compile(
    r"\b(?:prime|primes|divisor|divisors|sigma|phi|totient|pi\(|log|limit|lim|sqrt|zeta|"
    r"infinitely|asymptotic|density|digits?|base\s+\d+|decimal|binary|partition|partitions)\b",
    re.I,
)
LINE_RE = re.compile(r"^%(?P<tag>[A-Za-z])\s+A(?P<num>\d{6})\s?(?P<text>.*)$")
A_NUMBER_RE = re.compile(r"(?<![A-Za-z0-9])[Aa](\d{6})(?!\d)")

LEFTTOSOLVE = "lefttosolve.com"  # the source read from its corpus; the others come from SETTLED_LIST
SETTLED_LIST = Path("research") / "settled-elsewhere.json"


# --- reading the database ----------------------------------------------------------------------


def corpus() -> Path:
    return paths.state() / "corpus" / "oeisdata"


def parse_entry(text: str) -> dict:
    """One entry in the OEIS internal format, as the fields the rest of this module reads.

    `%S %T %U` hold the terms (unsigned) and `%V %W %X` the signed terms when there are any;
    `%N` is the name, `%C` comments, `%F` formulas, `%O` the offset, `%K` the keywords.
    """
    e: dict = {"number": 0, "name": "", "comment": [], "formula": [], "offset": "0", "keyword": ""}
    unsigned, signed = [], []
    for line in text.splitlines():
        m = LINE_RE.match(line)
        if not m:
            continue
        tag, body = m.group("tag"), m.group("text").strip()
        e["number"] = int(m.group("num"))
        if tag in "STU":
            unsigned.append(body)
        elif tag in "VWX":
            signed.append(body)
        elif tag == "N":
            e["name"] = body
        elif tag == "C":
            e["comment"].append(body)
        elif tag == "F":
            e["formula"].append(body)
        elif tag == "O":
            e["offset"] = body
        elif tag == "K":
            e["keyword"] = body
    e["data"] = "".join(signed or unsigned)
    return e


def _blobs(folder: Path) -> Iterator[str]:
    """The text of every `seq/**/A*.seq` file: from the checkout if there is one, else out of git."""
    if (folder / "seq").is_dir():
        for p in sorted((folder / "seq").rglob("A*.seq")):
            yield p.read_text(encoding="utf-8", errors="replace")
        return
    listing = subprocess.run(
        ["git", "-C", str(folder), "ls-tree", "-r", "HEAD", "seq"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    ).stdout
    shas = [ln.split()[2] for ln in listing.splitlines() if ln.endswith(".seq")]
    with subprocess.Popen(
        ["git", "-C", str(folder), "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as proc:
        assert proc.stdin and proc.stdout
        # Feed the names from a thread-free loop: one request, one answer, so neither pipe fills up.
        for sha in shas:
            proc.stdin.write(sha.encode() + b"\n")
            proc.stdin.flush()
            size = int(proc.stdout.readline().split()[2])
            body = proc.stdout.read(size)
            proc.stdout.read(1)  # the newline after each object
            yield body.decode("utf-8", errors="replace")
        proc.stdin.close()


def load(folder: Path | None = None, only_conjectures: bool = True) -> list[dict]:
    """Every entry of the database (by default only those that mention a conjecture), in A-number order."""
    out = []
    for text in _blobs(folder or corpus()):
        if only_conjectures and not CONJ_RE.search(text):
            continue
        out.append(parse_entry(text))
    return sorted(out, key=lambda e: e["number"])


# --- reading formulas --------------------------------------------------------------------------

TOKEN_RE = re.compile(r"\s*(?:(?P<num>\d+)|(?P<name>[a-z]+)|(?P<op>\*\*|[-+*/^()]))")


class UnparsedError(ValueError):
    pass


def _tokens(text: str) -> list[str]:
    out, i = [], 0
    text = text.replace("−", "-").replace("·", "*").strip()
    while i < len(text):
        m = TOKEN_RE.match(text, i)
        if not m or m.end() == i:
            raise UnparsedError(f"cannot read {text[i:]!r}")
        tok = m.group("num") or m.group("name") or m.group("op")
        out.append("^" if tok == "**" else tok)
        i = m.end()
    return out


class _Parser:
    """Plain arithmetic in `n` and `a(...)`, as a tree of tuples: ("+", x, y), ("n",), ("a", x)."""

    def __init__(self, text: str):
        self.toks = _tokens(text)
        self.i = 0

    def peek(self) -> str | None:
        return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self, want: str | None = None) -> str:
        tok = self.peek()
        if tok is None or (want is not None and tok != want):
            raise UnparsedError(f"expected {want or 'more'}, found {tok}")
        self.i += 1
        return tok

    def parse(self) -> tuple:
        tree = self.expr()
        if self.peek() is not None:
            raise UnparsedError(f"left over: {' '.join(self.toks[self.i :])}")
        return tree

    def expr(self) -> tuple:
        tree = self.term()
        while self.peek() in ("+", "-"):
            op = self.take()
            tree = (op, tree, self.term())
        return tree

    def term(self) -> tuple:
        tree = self.unary()
        while True:
            tok = self.peek()
            if tok in ("*", "/"):
                self.take()
                tree = (tok, tree, self.unary())
            elif tok in ("(", "n", "a"):
                tree = ("*", tree, self.power())  # 2n, 3(n + 1), n(n + 1)
            else:
                return tree

    def unary(self) -> tuple:
        if self.peek() == "-":
            self.take()
            return ("neg", self.unary())
        if self.peek() == "+":
            self.take()
        return self.power()

    def power(self) -> tuple:
        base = self.primary()
        if self.peek() == "^":
            self.take()
            return ("^", base, self.unary())
        return base

    def primary(self) -> tuple:
        tok = self.take()
        if tok.isdigit():
            return ("num", int(tok))
        if tok == "n":
            return ("n",)
        if tok == "a":
            self.take("(")
            arg = self.expr()
            self.take(")")
            return ("a", arg)
        if tok == "(":
            inner = self.expr()
            self.take(")")
            return inner
        raise UnparsedError(f"unknown word {tok!r}")


def parse(text: str) -> tuple:
    return _Parser(text).parse()


def evaluate(tree: tuple, n: int, a: Callable[[int], int]) -> Fraction:
    kind = tree[0]
    if kind == "num":
        return Fraction(tree[1])
    if kind == "n":
        return Fraction(n)
    if kind == "a":
        k = evaluate(tree[1], n, a)
        if k.denominator != 1:
            raise UnparsedError("a(...) of a fraction")
        return Fraction(a(int(k)))
    if kind == "neg":
        return -evaluate(tree[1], n, a)
    x, y = evaluate(tree[1], n, a), evaluate(tree[2], n, a)
    if kind == "+":
        return x + y
    if kind == "-":
        return x - y
    if kind == "*":
        return x * y
    if kind == "/":
        if y == 0:
            raise ZeroDivisionError
        return x / y
    if y.denominator != 1:
        raise UnparsedError("only whole powers")
    if x == 0 and y < 0:
        raise ZeroDivisionError
    if abs(x) not in (0, 1) and abs(y) * max(abs(x.numerator), x.denominator).bit_length() > 100_000:
        raise UnparsedError("too large a power")
    return x ** int(y)


def terms(entry: dict) -> dict[int, int]:
    """The known terms, by index: `offset` says the index of the first one."""
    first = int(str(entry.get("offset", "0")).split(",")[0])
    values = [int(v) for v in str(entry.get("data", "")).split(",") if v.strip()]
    return {first + i: v for i, v in enumerate(values)}


def test_formula(rhs: str, known: dict[int, int], start: int | None = None) -> dict:
    """Check `a(n) = rhs` on every known term from `start` on whose earlier terms are known."""
    try:
        tree = parse(rhs)
    except UnparsedError as e:
        return {"result": "unparsed", "why": str(e)}
    checked = 0
    for n in sorted(known):
        if start is not None and n < start:
            continue
        try:
            value = evaluate(tree, n, lambda k: known[k])
        except KeyError:
            continue  # an earlier term this formula needs is not known
        except (UnparsedError, ZeroDivisionError, OverflowError) as e:
            return {"result": "unparsed", "why": str(e) or type(e).__name__}
        if value != known[n]:
            return {"result": "refuted", "n": n, "expected": known[n], "got": str(value), "checked": checked}
        checked += 1
    # A recurrence with k earlier terms may have been fitted to k terms: those are no evidence.
    needed = 5 + len(_a_terms(tree))
    return {"result": "tested" if checked >= needed else "too few terms", "checked": checked}


def _a_terms(tree: tuple) -> set[tuple]:
    """The distinct a(...) a formula refers to."""
    found = {tree} if tree[0] == "a" else set()
    for t in tree[1:]:
        if isinstance(t, tuple):
            found |= _a_terms(t)
    return found


# --- conjectures -------------------------------------------------------------------------------


def kind_of(text: str) -> str:
    if re.search(r"a\(n\s*[-+]\s*\d+\)", text):
        return "recurrence"
    if re.search(r"\bg\.f\.|\be\.g\.f\.", text, re.I):
        return "generating function"
    if re.search(r"\ba\(n\)\s*=", text):
        return "closed form"
    if re.search(r"[<>≤≥]|\bat most\b|\bat least\b|\bbounded\b", text):
        return "inequality"
    if re.search(r"~|\blimit\b|\basymptot", text, re.I):
        return "asymptotic"
    return "statement"


def definition_kind(name: str) -> str:
    """How the entry defines its sequence, which says how hard it is to define in Lean.

    `formula` and `recurrence` only when the name's own `a(n) = ...` parses as plain arithmetic, so
    the sequence can be written in Lean as it stands; `a(n) = ` anything else is `other formula`.
    """
    m = FORMULA_RE.search(name)
    if m:
        try:
            return "recurrence" if _mentions_a(parse(m.group("rhs"))) else "formula"
        except UnparsedError:
            pass
    if re.match(r"\s*(?:expansion of|g\.f\.)", name, re.I):
        return "generating function"
    if re.match(r"\s*number of\b", name, re.I):
        return "counting"
    return "other formula" if m else "other"


def _mentions_a(tree: tuple) -> bool:
    return bool(_a_terms(tree))


def settles(line: str) -> bool:
    """Does the line say a conjecture was proved or refuted, rather than open or checked so far?"""
    for w in SETTLED_RE.finditer(line):
        after = line[w.end() :]
        rests = w.group(0).lower() in ("consequence of", "follows from") and RESTS_RE.match(after)
        if not NEGATED_RE.search(line[: w.start()]) and not LIMITED_RE.match(after) and not rests:
            return True
    return False


def _claimed_formula(text: str, at: int, known: dict[int, int]) -> tuple[re.Match | None, dict]:
    """The `a(n) = ...` a line claims from position `at` on, and its test against the known terms."""
    claim = text[at:]
    m = FORMULA_RE.search(claim)
    if not m or NOT_FORMULA_RE.search(claim):
        return m, {"result": "no formula"}
    # The sentence the formula sits in: a condition before the claim or a starting index after the
    # formula belongs to it; one in a later sentence does not.
    begun = [s.end() for s in re.finditer(r"[.;]\s", text[:at])]
    before = text[begun[-1] if begun else 0 : at + m.start()]
    ends = re.search(r"[.;](?:\s|$)", claim[m.end() :])
    sentence = claim[: m.end() + (ends.start() if ends else len(claim))]
    frm = FROM_RE.search(sentence)
    start = int(frm.group("k")) + (1 if frm.group("op") == ">" else 0) if frm else None
    if CONDITION_RE.search(before) or CONDITION_RE.match(claim[m.end() :]):
        return m, {"result": "conditional"}  # true only for some n, or one side of an "if"
    if before.rstrip()[-1:] in tuple("*)+-/=^0123456789"):
        return m, {"result": "no formula"}  # `(n + 2)*a(n) = ...`: a(n) is not alone on the left
    test = test_formula(m.group("rhs"), known, start)
    if start is not None:
        test["from"] = start  # the grid's answer key judges a pattern from here on
    return m, test


def formulas(entry: dict) -> list[dict]:
    """Each formula line of an entry that is not a conjecture, read and tested as conjectures are.

    The grid's second key draws on these (`grid/key.py`): formulas the entry states as known, which
    the grid was not tuned on.
    """
    known = terms(entry)
    out = []
    for line in entry.get("formula") or []:
        if CONJ_RE.search(line):
            continue
        text = re.sub(r"\s+-\s+_[^_]+_.*$", "", line).strip()  # drop the contributor and date
        m, test = _claimed_formula(text, 0, known)
        if not m:
            continue
        out.append(
            {
                "a": f"A{int(entry['number']):06d}",
                "name": entry.get("name", ""),
                "text": text,
                "kind": kind_of(text),
                "definition": definition_kind(entry.get("name", "")),
                "formula": m.group("rhs").strip(),
                "test": test,
                "keywords": entry.get("keyword", ""),
            }
        )
    return out


def conjectures(entry: dict) -> list[dict]:
    """Each formula or comment line of an entry that states a conjecture, tested where it parses."""
    lines = [(f, ln) for f in ("formula", "comment") for ln in entry.get(f) or []]
    settled = [ln for _, ln in lines if CONJ_RE.search(ln) and settles(ln)]
    known = terms(entry)
    out = []
    for fld, line in lines:
        if not CONJ_RE.search(line) or settles(line):
            continue
        text = re.sub(r"\s+-\s+_[^_]+_.*$", "", line).strip()  # drop the contributor and date
        said = CONJ_RE.search(text)
        if not said:
            continue  # the word was only in the contributor's signature
        m, test = _claimed_formula(text, said.start(), known)
        out.append(
            {
                "a": f"A{int(entry['number']):06d}",
                "name": entry.get("name", ""),
                "field": fld,
                "text": text,
                "kind": kind_of(text),
                "definition": definition_kind(entry.get("name", "")),
                "formula": m.group("rhs").strip() if m else "",
                "test": test,
                "settled_in_entry": settled[:2],
                "keywords": entry.get("keyword", ""),
                "terms": len(known),
            }
        )
    return out


def score(c: dict) -> float:
    """Higher is more likely provable in core Lean by the loop, now."""
    s = {"tested": 4.0, "too few terms": 1.0, "refuted": -1.0}.get(c["test"]["result"], 0.0)
    s += {"recurrence": 2.0, "closed form": 2.0, "generating function": 1.0, "inequality": 0.5}.get(
        c["kind"], 0
    )
    s += {
        "formula": 3.0,
        "recurrence": 2.5,
        "generating function": 1.5,
        "other formula": 1.0,
        "counting": 0.5,
    }.get(c["definition"], 0)
    if HARD_WORDS.search(c["name"] + " " + c["text"]):
        s -= 3.0
    if c["settled_in_entry"]:
        s -= 4.0  # the entry itself says it was settled: not an open problem
    s -= min(len(c["text"]), 400) / 200  # short claims first
    return round(s, 2)


def rank(entries: list[dict]) -> list[dict]:
    found = [c for e in entries for c in conjectures(e)]
    for c in found:
        c["score"] = score(c)
    return sorted(found, key=lambda c: (-c["score"], c["a"]))


# --- settled elsewhere -------------------------------------------------------------------------
#
# A source is {"about": where it was read, "entries": {A-number: "proved" or "disproved"}}, kept in
# a dict by its name, lefttosolve.com's first.


def settled_lists(root: Path | None = None) -> dict[str, dict]:
    """The sources listed by hand in `research/settled-elsewhere.json`, by name; {} without the file."""
    path = (root or paths.root()) / SETTLED_LIST
    if not path.exists():
        return {}
    out = {}
    for s in json.loads(path.read_text(encoding="utf-8"))["sources"]:
        entries = {a: how for how in ("proved", "disproved") for a in s.get(how, [])}
        out[s["name"]] = {"about": _about(s), "entries": entries}
    return out


def _about(s: dict) -> str:
    """Where a listed source was read: `work, date, doi d; owner/repo at tag t; read date`."""
    work = ", ".join(
        x for x in (s.get("work", s["name"]), s.get("published"), s.get("doi") and f"doi {s['doi']}") if x
    )
    where = s.get("repository", "").removeprefix("https://github.com/")
    if where and s.get("tag"):
        where += f" at tag {s['tag']}"
    return "; ".join(x for x in (work, where, s.get("read") and f"read {s['read']}") if x)


def a_numbers(text: str) -> list[str]:
    """The OEIS A-numbers a text names (`A271061`, or `a271061` in a semagram id), once each."""
    return list(dict.fromkeys(f"A{m.group(1)}" for m in A_NUMBER_RE.finditer(text)))


def settled_mentions(text: str, sources: dict[str, dict]) -> list[dict]:
    """Each OEIS entry the text names that a source settles: its A-number, the source, how, and where."""
    return [
        {"a": a, "by": name, "how": s["entries"][a], "about": s["about"]}
        for a in a_numbers(text)
        for name, s in sources.items()
        if a in s["entries"]
    ]


def by_source(name: str) -> str:
    """How a row names a source: lefttosolve.com is a site, the others are works."""
    return f"on {name}" if name == LEFTTOSOLVE else f"in {name}"


# --- the digest --------------------------------------------------------------------------------


def _cell(text: str, width: int = 140) -> str:
    text = " ".join(text.split()).replace("|", "\\|")
    return text if len(text) <= width else text[: width - 3] + "..."


def mark_elsewhere(ranked: list[dict], sources: dict[str, dict]) -> list[dict]:
    """Note which entries are settled elsewhere, and by which sources (see `settled_lists`).

    A proof there is of all the entry's conjectures together, so a proved entry's conjectures go last.
    A disproof shows only that one of them fails, so a refuted entry's conjectures keep their place
    and are only marked. The order within each group stays the ranking's."""
    for c in ranked:
        c["settled_by"] = {
            name: s["entries"][c["a"]] for name, s in sources.items() if c["a"] in s["entries"]
        }
        hows = set(c["settled_by"].values())
        c["elsewhere"] = "proved" if "proved" in hows else "disproved" if hows else ""
    return sorted(ranked, key=lambda c: c["elsewhere"] == "proved")


def summarize(
    ranked: list[dict], entries: int, source: str, sources: dict[str, dict] | None = None, top: int = 60
) -> dict:
    results = [c["test"]["result"] for c in ranked]
    by_score = sorted(ranked, key=lambda c: (-c["score"], c["a"]))
    proved = [c for c in ranked if c.get("elsewhere") == "proved"]
    refuted = [c for c in ranked if c.get("elsewhere") == "disproved"]

    def settled(name: str, how: str) -> list[dict]:
        return [c for c in ranked if c.get("settled_by", {}).get(name) == how]

    return {
        "source": source,
        "entries": entries,
        "conjectures": len(ranked),
        "tested": results.count("tested"),
        "refuted": results.count("refuted"),
        "untested": len(ranked) - results.count("tested") - results.count("refuted"),
        "settled_in_entry": sum(1 for c in ranked if c["settled_in_entry"]),
        "settled_entries": len({c["a"] for c in ranked if c["settled_in_entry"]}),
        "kinds": {k: sum(1 for c in ranked if c["kind"] == k) for k in sorted({c["kind"] for c in ranked})},
        "license": LICENSE,
        "elsewhere": [
            {
                "name": name,
                "about": s["about"],
                "proved": len(settled(name, "proved")),
                "proved_entries": len({c["a"] for c in settled(name, "proved")}),
                "refuted": len(settled(name, "disproved")),
                "refuted_entries": len({c["a"] for c in settled(name, "disproved")}),
            }
            for name, s in (sources or {}).items()
        ],
        "proved_elsewhere": len(proved),
        "proved_elsewhere_entries": len({c["a"] for c in proved}),
        "proved_elsewhere_in_top": sum(1 for c in by_score[:top] if c.get("elsewhere") == "proved"),
        "refuted_elsewhere": len(refuted),
        "refuted_elsewhere_entries": len({c["a"] for c in refuted}),
    }


def _settled_paragraph(s: dict, top: int) -> list[str]:
    """What the digest says about the entries settled elsewhere, source by source."""
    said = [
        f"**Settled elsewhere:** {s['proved_elsewhere']:,} of the conjectures, in "
        f"{s['proved_elsewhere_entries']:,} entries, sit in an entry proved elsewhere, so they are listed "
        f"last; {s['proved_elsewhere_in_top']} of the first {top} by score are among them."
    ]
    for e in s["elsewhere"]:
        if e["name"] == LEFTTOSOLVE:
            said.append(
                f"lefttosolve.com has proved {e['proved_entries']:,} of those entries in Lean "
                f"({e['about']}). Its statement joins all of an entry's conjectures, as it reads them, so "
                "each of these is settled."
            )
        else:
            said.append(f"{e['name']} proves {e['proved_entries']:,} of them ({e['about']}).")
    if s["refuted_elsewhere"]:
        said.append(
            f"Another {s['refuted_elsewhere']:,}, in {s['refuted_elsewhere_entries']:,} entries, sit in an "
            "entry refuted elsewhere. A refutation shows only that one of the entry's conjectures fails, so "
            "these keep their place, marked in the test column."
        )
    return [" ".join(said), ""]


def markdown(ranked: list[dict], summary: dict, top: int = 60) -> str:
    s = summary
    link = "https://oeis.org/"
    out = [
        "# OEIS conjectures, ranked",
        "",
        f"*Generated by `python -m semagram oeis` from the {s['entries']:,} OEIS entries that mention a "
        f"conjecture, read from {s['source']}. Data: {s['license']}; each row cites its entry.*",
        "",
        f"**Result:** {s['conjectures']:,} conjectures found; {s['tested']:,} parse as formulas and agree "
        f"with every known term, {s['refuted']:,} parse but disagree with a known term, and "
        f"{s['untested']:,} could not be tested by machine. {s['settled_in_entry']:,} of them sit in "
        f"{s['settled_entries']:,} entries where another line says a conjecture was proved or refuted; "
        "lines that say only that a conjecture was checked up to some n stay in as open.",
        "",
        *(_settled_paragraph(s, top) if s.get("elsewhere") else []),
        "Ranked by how likely the loop can prove each in core Lean now: tested first, then sequences "
        "defined by a formula or a recurrence, then short claims; anything about primes, divisors, "
        "digits or limits goes down.",
        "",
        "| # | entry | sequence | conjecture | kind | test | score |",
        "|---|---|---|---|---|---|---|",
    ]
    for i, c in enumerate(ranked[:top], 1):
        t = c["test"]
        test = {"tested": f"holds on {t.get('checked')} terms", "refuted": f"fails at n = {t.get('n')}"}.get(
            t["result"], t["result"]
        )
        for name, how in c.get("settled_by", {}).items():
            test += (
                f"; proved {by_source(name)}"
                if how == "proved"
                else f"; entry refuted in part {by_source(name)}"
            )
        out.append(
            f"| {i} | [{c['a']}]({link}{c['a']}) | {_cell(c['name'], 70)} | {_cell(c['text'])} "
            f"| {c['kind']} | {test} | {c['score']} |"
        )
    refuted = [c for c in ranked if c["test"]["result"] == "refuted" and not c["settled_in_entry"]]
    if refuted:
        out += [
            "",
            "## Disagreeing with the terms",
            "",
            "Each of these parses as a formula but gives a different value from the entry's own terms "
            "at the `n` shown. Most are a missing starting index or a misread of the text; each needs a "
            "look before anyone calls it a counterexample.",
            "",
            "| entry | conjecture | n | term | formula gives |",
            "|---|---|---|---|---|",
        ]
        for c in refuted[:40]:
            t = c["test"]
            out.append(
                f"| [{c['a']}]({link}{c['a']}) | {_cell(c['text'], 110)} | {t['n']} | {t['expected']} "
                f"| {t['got']} |"
            )
    out += [
        "",
        "## Kinds",
        "",
        "| kind | conjectures |",
        "|---|---|",
        *[f"| {k} | {v:,} |" for k, v in sorted(s["kinds"].items(), key=lambda kv: -kv[1])],
        "",
    ]
    return "\n".join(out)


def write(
    entries: list[dict],
    source: str = "the OEIS mirror",
    top: int = 60,
    sources: dict[str, dict] | None = None,
) -> dict:
    """Rank the entries' conjectures and write the digest; `sources` say what is settled elsewhere."""
    ranked = mark_elsewhere(rank(entries), sources or {})
    summary = summarize(ranked, len(entries), source, sources, top)
    out = paths.root() / "research"
    paths.write_atomic(out / "oeis-conjectures.md", markdown(ranked, summary, top))
    paths.write_atomic(
        out / "oeis-conjectures.json",
        json.dumps({"summary": summary, "conjectures": ranked[:500]}, ensure_ascii=False, indent=1) + "\n",
    )
    return summary
