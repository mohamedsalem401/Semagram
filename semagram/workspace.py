"""The workspace: which pages sit beside the loop. One source, mosaic/semagram.profile.json, read
both by Mosaic (which tiles them in one window) and by `python -m semagram workspace` (which opens
them as browser tabs for anyone without Mosaic)."""

from __future__ import annotations

import json
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
PROFILE = REPO / "mosaic" / "semagram.profile.json"


def leaves(node: dict) -> list[dict]:
    if node.get("kind") == "leaf":
        return [node]
    return [leaf for child in node.get("children", []) for leaf in leaves(child)]


def validate(node: dict, seen: set[str] | None = None) -> None:
    """The same shape rules Mosaic enforces: unique leaf ids, one size per child, sizes sum to 1."""
    seen = set() if seen is None else seen
    if node.get("kind") == "leaf":
        if not node.get("id") or node["id"] in seen:
            raise ValueError(f"leaf id missing or repeated: {node.get('id')!r}")
        if not str(node.get("url", "")).startswith(("http://", "https://")):
            raise ValueError(f"leaf {node['id']!r} needs an http(s) url")
        seen.add(node["id"])
        return
    if node.get("kind") != "split" or node.get("dir") not in ("row", "col"):
        raise ValueError("a node is a leaf or a split with dir 'row' or 'col'")
    children, sizes = node.get("children", []), node.get("sizes", [])
    if len(children) < 2 or len(children) != len(sizes):
        raise ValueError("a split needs two or more children and one size per child")
    if abs(sum(sizes) - 1) > 1e-3 or any(s <= 0 for s in sizes):
        raise ValueError(f"sizes must be positive and sum to 1, got {sizes}")
    for c in children:
        validate(c, seen)


def load() -> dict:
    profile = json.loads(PROFILE.read_text(encoding="utf-8"))
    validate(profile["root"])
    return profile


def urls() -> list[str]:
    return [leaf["url"] for leaf in leaves(load()["root"])]
