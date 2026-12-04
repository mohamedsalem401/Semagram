"""The grid's node-functions, and expressions built from them, computed exactly.

A node-function is one operation on whole sequences: a leaf (`n`, a small constant), a
one-input node (`sq`, `cumsum`) or a two-input node (`+`, `%`). An expression is a tree of them,
written as nested tuples: `("sq", ("tri", ("n",)))` is the square of the n-th triangular number.

This module is the slow, exact half: plain Python integers, so nothing overflows. The bank
(`bank.py`) holds a fast copy of each node on 64-bit integers; this half checks what the bank
finds on terms it did not see, and carries a pattern on past the known terms. A value is `None`
where the expression is undefined (division by a non-positive number, a negative factorial) or
too large to be worth computing.

Each node carries who proposed it and why, so the set can grow by a measured gate (S6, step 7).
"""

from __future__ import annotations

import math
from collections.abc import Callable
from dataclasses import dataclass

Values = list[int | None]

# Exact arithmetic is unbounded, so a tower such as 2^(2^n) would never end. Past these sizes a
# value counts as undefined: no known term of a sequence is that large.
MAX_EXPONENT = 4096
MAX_FACTORIAL = 1000
MAX_BITS = 40_000


@dataclass(frozen=True)
class Node:
    name: str
    arity: int  # 0 for a leaf, else the number of inputs
    exact: Callable[..., Values]  # a leaf takes the length N; the others take whole sequences
    commutative: bool = False
    proposed_by: str = "the S6 probe"
    reason: str = ""


def _each(f: Callable[[int], int | None]) -> Callable[[Values], Values]:
    return lambda xs: [None if x is None else f(x) for x in xs]


def _pairs(f: Callable[[int, int], int | None]) -> Callable[[Values, Values], Values]:
    return lambda xs, ys: [None if x is None or y is None else f(x, y) for x, y in zip(xs, ys, strict=True)]


def _cumsum(xs: Values) -> Values:
    """Running sums from n = 0; undefined from the first undefined term on."""
    out: Values = []
    total: int | None = 0
    for x in xs:
        total = None if total is None or x is None else total + x
        out.append(total)
    return out


def _power(a: int, b: int) -> int | None:
    if b < 0 or b > MAX_EXPONENT:
        return None
    if abs(a) > 1 and b * abs(a).bit_length() > MAX_BITS:
        return None
    return a**b


def _times(a: int, b: int) -> int | None:
    return None if a.bit_length() + b.bit_length() > MAX_BITS else a * b


def _leaf(value: int | None) -> Callable[[int], Values]:
    return (lambda count: list(range(count))) if value is None else (lambda count: [value] * count)


_NODES = [
    Node("n", 0, _leaf(None), reason="the index itself"),
    Node("1", 0, _leaf(1), reason="the unit"),
    Node("2", 0, _leaf(2), reason="parity, halves and doubling"),
    Node("3", 0, _leaf(3), reason="a small prime"),
    Node("5", 0, _leaf(5), reason="a small prime"),
    Node("7", 0, _leaf(7), reason="a small prime"),
    Node("sq", 1, _each(lambda x: _times(x, x)), reason="squares"),
    Node("tri", 1, _each(lambda x: x * (x + 1) // 2), reason="triangular numbers, the sum 1 + ... + x"),
    Node("half", 1, _each(lambda x: x // 2), reason="the floor of a half"),
    Node("cumsum", 1, _cumsum, reason="running sums: a sequence defined by adding up"),
    Node("pow2", 1, _each(lambda x: _power(2, x)), reason="powers of two"),
    Node(
        "fact",
        1,
        _each(lambda x: math.factorial(x) if 0 <= x <= MAX_FACTORIAL else None),
        reason="factorials",
    ),
    Node("+", 2, _pairs(lambda a, b: a + b), commutative=True),
    Node("*", 2, _pairs(_times), commutative=True),
    Node("gcd", 2, _pairs(math.gcd), commutative=True, reason="common factors"),
    Node("-", 2, _pairs(lambda a, b: a - b)),
    Node("//", 2, _pairs(lambda a, b: a // b if b > 0 else None), reason="whole division"),
    Node("%", 2, _pairs(lambda a, b: a % b if b > 0 else None), reason="residues, the jumps of a modulus"),
    Node(
        "pow",
        2,
        _pairs(_power),
        proposed_by="S6 (the maintainer's list names exponentials; the probe had only 2^x)",
        reason="powers with any base",
    ),
]
NODES: dict[str, Node] = {node.name: node for node in _NODES}
DEFAULT: tuple[str, ...] = tuple(NODES)


class UnknownNodeError(KeyError):
    pass


def pick(names: tuple[str, ...] | list[str] | None = None) -> list[Node]:
    """The nodes a run uses, in a fixed order. A run may take any subset; `n` is always in it."""
    wanted = DEFAULT if names is None else tuple(names)
    unknown = [name for name in wanted if name not in NODES]
    if unknown:
        raise UnknownNodeError(
            f"no node-function named {', '.join(unknown)}; the grid has: {' '.join(DEFAULT)}"
        )
    return [NODES[name] for name in DEFAULT if name in wanted or name == "n"]


def evaluate(tree: tuple, count: int, memo: dict[tuple, Values] | None = None) -> Values:
    """The expression's values at n = 0 .. count - 1."""
    memo = {} if memo is None else memo
    if tree not in memo:
        node = NODES[tree[0]]
        memo[tree] = (
            node.exact(count)
            if node.arity == 0
            else node.exact(*(evaluate(t, count, memo) for t in tree[1:]))
        )
    return memo[tree]


def show(tree: tuple) -> str:
    """The expression as text: `sq(tri(n))`, `(n % 7)`."""
    name = tree[0]
    if len(tree) == 1:
        return name
    if len(tree) == 2:
        return f"{name}({show(tree[1])})"
    if name in ("gcd", "pow"):
        return f"{name}({show(tree[1])}, {show(tree[2])})"
    return f"({show(tree[1])} {name} {show(tree[2])})"


def size(tree: tuple) -> int:
    """How many nodes the expression has."""
    return 1 + sum(size(t) for t in tree[1:])
