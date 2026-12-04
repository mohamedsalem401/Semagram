"""Plain-text prose from a semagram, set as HTML for the public site (`website.py`).

Semagram prose is written for an LLM and a diff: `n(5n - 3)/2`, `1 + 2 + ... + n`, `F(n + 2)`.
On a page it should read like a paper: variables in italics, exponents raised, a real minus sign,
and references as links. `prose` does that in one pass over the raw text and escapes every piece
it emits, so the result is safe to put straight into a page.

It is never used on Lean text: statements and checks are shown exactly as Lean reads them.
"""

from __future__ import annotations

import html
import re

# Lone letters that are English words; they stay roman unless a bracket follows, as in `a(n)`.
_WORDS = {"a", "A", "I"}

_LINK = re.compile(
    r"(?P<url>https?://[^\s<>()]*[^\s<>().,;:!?'\"])"
    r"|(?P<arxiv>arXiv:(?P<arxiv_id>\d{4}\.\d{4,5}(?:v\d+)?))"
    r"|(?P<oeis>\bA\d{6}\b)"
    r"|(?P<domain>\b(?:[a-z0-9-]+\.)+(?:com|org|net|io|dev|edu)\b(?:/[^\s<>()]*[^\s<>().,;:!?'\"])?)"
    r"|`(?P<code>[^`]+)`"
)

_MATH = re.compile(
    r"(?P<abbr>\b(?:[A-Za-z]\.){2,}|\b(?:etc|cf)\.)"
    r"|(?P<cdots>(?<=[+\-*=·] )\.\.\.(?= [+\-*=·]))"
    r"|(?P<dots>\.\.\.)"
    r"|(?P<op>>=|<=|!=|->)"
    r"|(?P<minus>(?<= )-(?= )|(?<![\w)\]])-(?=[\d(]))"
    r"|(?P<times>(?<= )\*(?= ))"
    r"|\^(?P<sup>\([^()]*\)|-?[^\W_]+)"
    r"|(?P<word>[^\W_]+)(?P<poss>['’][a-z]+)?"
)

_OPS = {">=": "≥", "<=": "≤", "!=": "≠", "->": "→"}


def prose(text: str, links: bool = True) -> str:
    """Prose to HTML: escaped, links made, and the mathematics set as it would be on paper.

    `links=False` is for text that sits inside a link already, such as a title in a list:
    a link inside a link is not valid HTML."""
    out: list[str] = []
    pos = 0
    for m in _LINK.finditer(text):
        out.append(_math(text[pos : m.start()]))
        keep = links or m.group("code") is not None
        out.append(_link(m) if keep else html.escape(m.group(0), quote=False))
        pos = m.end()
    out.append(_math(text[pos:]))
    return "".join(out)


def plain(text: str) -> str:
    """Prose as plain text with the same signs, for titles, descriptions and feeds. Not escaped."""
    text = re.sub(r"(?<=[+\-*=] )\.\.\.(?= [+\-*=])", "⋯", text).replace("...", "…")
    for ascii_, sign in _OPS.items():
        text = text.replace(ascii_, sign)
    text = text.replace(" - ", " − ").replace(" * ", " · ")
    return re.sub(r"\^([0-9])\b", lambda m: "⁰¹²³⁴⁵⁶⁷⁸⁹"[int(m.group(1))], text)


def _link(m: re.Match[str]) -> str:
    if m.group("code") is not None:
        return f"<code>{html.escape(m.group('code'))}</code>"
    if m.group("url"):
        href, label = m.group("url"), m.group("url")
    elif m.group("arxiv"):
        href, label = f"https://arxiv.org/abs/{m.group('arxiv_id')}", m.group("arxiv")
    elif m.group("oeis"):
        href, label = f"https://oeis.org/{m.group('oeis')}", m.group("oeis")
    else:
        href, label = f"https://{m.group('domain')}", m.group("domain")
    return f'<a class="ext" href="{html.escape(href)}">{html.escape(label)}</a>'


def _math(text: str) -> str:
    out: list[str] = []
    pos = 0
    for m in _MATH.finditer(text):
        out.append(html.escape(text[pos : m.start()], quote=False))
        out.append(_sign(m, text))
        pos = m.end()
    out.append(html.escape(text[pos:], quote=False))
    return "".join(out)


def _sign(m: re.Match[str], text: str) -> str:
    kind = m.lastgroup if m.lastgroup != "poss" else "word"
    if kind == "abbr":
        return m.group(0)
    if kind == "cdots":
        return "⋯"
    if kind == "dots":
        return "…"
    if kind == "op":
        return _OPS[m.group("op")]
    if kind == "minus":
        return "−"
    if kind == "times":
        return "·"
    if kind == "sup":
        inner = m.group("sup")
        if inner.startswith("(") and inner.endswith(")"):
            inner = inner[1:-1]
        return f"<sup>{_math(inner)}</sup>"
    return _word(m.group("word"), m.group("poss") or "", text[m.end() : m.end() + 1])


def _word(word: str, possessive: str, after: str) -> str:
    """A lone letter is a variable; so is the letter in `2n`. Anything longer is a word."""
    tail = html.escape(possessive, quote=False)
    if len(word) == 1 and word.isascii() and word.isalpha():
        if word in _WORDS and after != "(":
            return word + tail
        return f"<var>{word}</var>{tail}"
    m = re.fullmatch(r"(\d+)([A-Za-z])", word)
    if m:
        return f"{m.group(1)}<var>{m.group(2)}</var>{tail}"
    return html.escape(word, quote=False) + tail
