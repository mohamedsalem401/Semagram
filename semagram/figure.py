"""A semagram's graph drawn as an SVG figure, laid out at build time for the public site.

The site makes no requests to other sites, so it cannot use Mermaid in the page. The graphs are
small (a handful of nodes), so a layered layout in the style of Sugiyama is enough:

1. put each node in a layer, so that edges point down;
2. give each edge that skips layers a point in every layer it crosses, so it can bend around
   the boxes there;
3. order each layer to cut crossings (the barycentre heuristic, swept down and up);
4. centre the layers and draw boxes, curves and relation words.

The output uses class names only (`node`, `kind-picture`, `edge`, ...), so the site's stylesheet
colours it and dark mode works. Text is escaped; node text goes through `typeset.plain`.
"""

from __future__ import annotations

import html
import textwrap
from dataclasses import dataclass, field

from .sgm import Semagram
from .typeset import plain

BOX_W = 212
WRAP = 27  # characters per line at the figure's text size, inside BOX_W
MAX_LINES = 5
LINE_H = 17
PAD = 12
LABEL_H = 16
GAP_X = 28
GAP_Y = 70
DUMMY_W = 14
MARGIN = 18


@dataclass
class Slot:
    """One place in a layer: a node's box, or a point an edge passes through."""

    id: str
    layer: int
    w: float
    h: float = 0.0
    x: float = 0.0  # left
    y: float = 0.0  # top
    kind: str = ""
    label: str = ""
    lines: list[str] = field(default_factory=list)
    text: str = ""

    @property
    def dummy(self) -> bool:
        return not self.kind

    @property
    def cx(self) -> float:
        return self.x + self.w / 2


def layers(sg: Semagram) -> dict[str, int]:
    """Each node's layer: longest path from a source, with sources pulled down to sit just above
    their first successor. Edges that close a cycle are ignored."""
    ids = [n.id for n in sg.nodes]
    succ: dict[str, list[str]] = {i: [] for i in ids}
    for a, b in _acyclic_edges(sg):
        succ[a].append(b)
    pred: dict[str, list[str]] = {i: [] for i in ids}
    for a, outs in succ.items():
        for b in outs:
            pred[b].append(a)

    layer: dict[str, int] = {}

    def depth(v: str) -> int:
        if v not in layer:
            layer[v] = max((depth(u) + 1 for u in pred[v]), default=0)
        return layer[v]

    for v in ids:
        depth(v)
    for v in ids:
        if not pred[v] and succ[v]:
            layer[v] = max(0, min(layer[w] for w in succ[v]) - 1)
    return layer


def _acyclic_edges(sg: Semagram) -> list[tuple[str, str]]:
    """The edges as (from, to), without self-loops and without the edges that close a cycle."""
    adj: dict[str, list[str]] = {n.id: [] for n in sg.nodes}
    for e in sg.edges:
        if e.src != e.dst and e.dst not in adj[e.src]:
            adj[e.src].append(e.dst)
    state: dict[str, int] = {}  # 1 on the current path, 2 done
    kept: list[tuple[str, str]] = []

    def visit(v: str) -> None:
        state[v] = 1
        for w in adj[v]:
            if state.get(w) == 1:
                continue
            kept.append((v, w))
            if w not in state:
                visit(w)
        state[v] = 2

    for n in sg.nodes:
        if n.id not in state:
            visit(n.id)
    return kept


def _box(node_id: str, kind: str, text: str, layer: int) -> Slot:
    shown = plain(text)
    lines = textwrap.wrap(shown, WRAP) or [""]
    if len(lines) > MAX_LINES:
        lines = lines[:MAX_LINES]
        lines[-1] = lines[-1][: WRAP - 1].rstrip() + "…"
    label = kind.upper() if node_id == kind else f"{kind.upper()} · {node_id}"
    h = PAD + LABEL_H + len(lines) * LINE_H + PAD - 4
    return Slot(node_id, layer, BOX_W, h, kind=kind, label=label, lines=lines, text=shown)


@dataclass
class Layout:
    slots: dict[str, Slot]
    rows: list[list[str]]
    paths: list[tuple[str, str, str, list[str]]]  # (from, to, relation, the slots it passes)
    width: float
    height: float


def layout(sg: Semagram) -> Layout:
    """Place every box and every bend. Deterministic: the file's order breaks every tie."""
    layer = layers(sg)
    slots = {n.id: _box(n.id, n.kind, n.text, layer[n.id]) for n in sg.nodes}
    paths: list[tuple[str, str, str, list[str]]] = []
    for k, e in enumerate(sg.edges):
        if e.src == e.dst:
            continue
        chain = [e.src]
        lo, hi = layer[e.src], layer[e.dst]
        for depth_ in range(lo + 1, hi):
            dummy = f"~{k}.{depth_}"
            slots[dummy] = Slot(dummy, depth_, DUMMY_W)
            chain.append(dummy)
        chain.append(e.dst)
        paths.append((e.src, e.dst, e.relation, chain))

    depth_count = max(s.layer for s in slots.values()) + 1
    rows: list[list[str]] = [[] for _ in range(depth_count)]
    for s in slots.values():
        rows[s.layer].append(s.id)

    up: dict[str, list[str]] = {i: [] for i in slots}
    down: dict[str, list[str]] = {i: [] for i in slots}
    for *_, chain in paths:
        for a, b in zip(chain, chain[1:], strict=False):
            if slots[b].layer > slots[a].layer:
                down[a].append(b)
                up[b].append(a)
    for _ in range(4):
        for r in range(1, depth_count):
            _sort_by_barycentre(rows[r], rows[r - 1], up)
        for r in range(depth_count - 2, -1, -1):
            _sort_by_barycentre(rows[r], rows[r + 1], down)

    width = max(sum(slots[i].w for i in row) + GAP_X * (len(row) - 1) for row in rows if row) + 2 * MARGIN
    y = MARGIN
    for row in rows:
        row_h = max((slots[i].h for i in row if not slots[i].dummy), default=LINE_H)
        x = (width - sum(slots[i].w for i in row) - GAP_X * (len(row) - 1)) / 2
        for i in row:
            s = slots[i]
            s.x, s.y = x, y + (row_h - s.h) / 2 if not s.dummy else y
            s.h = s.h if not s.dummy else row_h
            x += s.w + GAP_X
        y += row_h + GAP_Y
    return Layout(slots, rows, paths, width, y - GAP_Y + MARGIN)


def _sort_by_barycentre(row: list[str], fixed: list[str], links: dict[str, list[str]]) -> None:
    """Reorder `row` by the mean place of each slot's links in `fixed`. A slot with no link there
    keeps its place: comparing its index with the others' means would mix two scales."""
    where = {v: i for i, v in enumerate(fixed)}
    scale = len(row) / max(len(fixed), 1)
    movable = [v for v in row if any(u in where for u in links[v])]
    old = {v: i for i, v in enumerate(row)}

    def key(v: str) -> tuple[float, int]:
        near = [where[u] for u in links[v] if u in where]
        return (sum(near) / len(near) * scale, old[v])

    places = [i for i, v in enumerate(row) if v in movable]
    for place, v in zip(places, sorted(movable, key=key), strict=True):
        row[place] = v


def svg(sg: Semagram, title: str = "") -> str:
    """The figure as an inline SVG element."""
    lay = layout(sg)
    uid = f"fig-{sg.id}"
    parts = [
        f'<svg class="semagram-figure" viewBox="0 0 {lay.width:.0f} {lay.height:.0f}" '
        f'width="{lay.width:.0f}" height="{lay.height:.0f}" role="img" aria-labelledby="{uid}-title" '
        f'xmlns="http://www.w3.org/2000/svg">',
        f'<title id="{uid}-title">{html.escape(title or sg.title)}</title>',
        f'<defs><marker id="{uid}-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" '
        f'markerHeight="7" orient="auto-start-reverse">'
        '<path d="M0 0L10 5L0 10z" class="arrowhead"/></marker></defs>',
    ]
    boxes = [(s.x, s.y, s.x + s.w, s.y + s.h) for s in lay.slots.values() if not s.dummy]
    placed: list[tuple[float, float, float, float]] = []
    for src, dst, relation, chain in lay.paths:
        parts.append(_edge(lay, src, dst, relation, chain, uid, boxes, placed))
    for s in lay.slots.values():
        if not s.dummy:
            parts.append(_node(s))
    parts.append("</svg>")
    return "".join(parts)


Box = tuple[float, float, float, float]  # left, top, right, bottom


def _edge(
    lay: Layout,
    src: str,
    dst: str,
    relation: str,
    chain: list[str],
    uid: str,
    boxes: list[Box],
    placed: list[Box],
) -> str:
    a, b = lay.slots[src], lay.slots[dst]
    label = relation.replace("-", " ")
    if b.layer > a.layer:
        points = [(a.cx, a.y + a.h)]
        # Through a layer it skips, the edge runs straight down its own lane beside the boxes,
        # so it bends only in the gaps, where nothing else is drawn.
        for dummy in chain[1:-1]:
            s = lay.slots[dummy]
            points += [(s.cx, s.y), (s.cx, s.y + s.h)]
        points.append((b.cx, b.y))
        d = _smooth(points)
        lx, ly = _label_place(points[0], points[1], label, boxes, placed)
    else:
        # Same layer or upward (an edge that closes a cycle): an arc around the side.
        left = b.cx < a.cx
        sx, sy = (a.x if left else a.x + a.w), a.y + a.h / 2
        ex, ey = (b.x + b.w if left else b.x), b.y + b.h / 2
        bulge = -GAP_Y * 0.6 if b.layer == a.layer else 0
        d = f"M{sx:.1f} {sy:.1f}C{sx:.1f} {sy + bulge:.1f} {ex:.1f} {ey + bulge:.1f} {ex:.1f} {ey:.1f}"
        lx, ly = (sx + ex) / 2, (sy + ey) / 2 + bulge * 0.75
        placed.append(_label_box(lx, ly, label))
    return (
        f'<g class="edge" data-from="{html.escape(src)}" data-to="{html.escape(dst)}">'
        f'<path d="{d}" marker-end="url(#{uid}-arrow)"/>'
        f'<text x="{lx:.1f}" y="{ly + 4:.1f}" text-anchor="middle">{html.escape(label)}</text></g>'
    )


def _label_box(x: float, y: float, label: str) -> Box:
    half = len(label) * 3.3 + 5
    return (x - half, y - 9, x + half, y + 7)


def _label_place(
    p: tuple[float, float], q: tuple[float, float], label: str, boxes: list[Box], placed: list[Box]
):
    """A point on the curve from p to q where the label overlaps no box and no other label.
    Labels that share a gap would otherwise sit on each other where their curves meet."""
    (x1, y1), (x2, y2) = p, q
    dy = (y2 - y1) * 0.5
    candidates = []
    for t in (0.5, 0.38, 0.62, 0.28, 0.72, 0.2, 0.8):
        u = 1 - t
        x = u**3 * x1 + 3 * u * u * t * x1 + 3 * u * t * t * x2 + t**3 * x2
        y = u**3 * y1 + 3 * u * u * t * (y1 + dy) + 3 * u * t * t * (y2 - dy) + t**3 * y2
        candidates.append((x, y))
    for x, y in candidates:
        box = _label_box(x, y, label)
        if not any(_overlap(box, other) for other in boxes + placed):
            placed.append(box)
            return x, y
    x, y = candidates[0]
    placed.append(_label_box(x, y, label))
    return x, y


def _overlap(a: Box, b: Box) -> bool:
    return a[0] < b[2] and b[0] < a[2] and a[1] < b[3] and b[1] < a[3]


def _smooth(points: list[tuple[float, float]]) -> str:
    """A curve through the points that leaves and enters each one vertically."""
    (x0, y0) = points[0]
    d = [f"M{x0:.1f} {y0:.1f}"]
    for (x1, y1), (x2, y2) in zip(points, points[1:], strict=False):
        dy = (y2 - y1) * 0.5
        d.append(f"C{x1:.1f} {y1 + dy:.1f} {x2:.1f} {y2 - dy:.1f} {x2:.1f} {y2:.1f}")
    return "".join(d)


def _node(s: Slot) -> str:
    text_x = s.x + PAD
    rows = "".join(
        f'<tspan x="{text_x:.1f}" dy="{LINE_H if i else 0}">{html.escape(line)}</tspan>'
        for i, line in enumerate(s.lines)
    )
    inner = ""
    if s.kind == "tool":
        inner = (
            f'<rect class="inner" x="{s.x + 4:.1f}" y="{s.y + 4:.1f}" width="{s.w - 8:.1f}" '
            f'height="{s.h - 8:.1f}" rx="7"/>'
        )
    return (
        f'<g class="node kind-{s.kind}" data-node="{html.escape(s.id)}" tabindex="0">'
        f"<title>{html.escape(s.text)}</title>"
        f'<rect x="{s.x:.1f}" y="{s.y:.1f}" width="{s.w:.1f}" height="{s.h:.1f}" rx="10"/>{inner}'
        f'<text class="kind" x="{text_x:.1f}" y="{s.y + PAD + 10:.1f}">{html.escape(s.label)}</text>'
        f'<text class="body" x="{text_x:.1f}" y="{s.y + PAD + LABEL_H + 13:.1f}">{rows}</text></g>'
    )
