"""A small local viewer: the semagram gallery, the walkthroughs and the answers, read-only.

`python -m semagram serve` opens it on http://127.0.0.1:47940/. It is the main tile of the
Mosaic workspace (mosaic/semagram.profile.json). Standard library only; the page draws Markdown
and Mermaid with two scripts from a CDN, so it needs a network connection to look right.
"""

from __future__ import annotations

import json
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from . import sgm

REPO = Path(__file__).resolve().parent.parent
PAGE = Path(__file__).resolve().parent / "web" / "index.html"
DEFAULT_PORT = 47940


def _docs(folder: str) -> list[dict]:
    d = REPO / folder
    if not d.exists():
        return []

    def order(p: Path):
        digits = "".join(c for c in p.stem if c.isdigit())
        return (int(digits) if digits else 0, p.name)

    return [{"name": p.stem, "text": p.read_text(encoding="utf-8")}
            for p in sorted(d.glob("*.md"), key=order) if p.name.lower() != "readme.md"]


def index() -> dict:
    sgs, problems = sgm.load_dir(REPO / "semagrams")
    return {
        "semagrams": [{
            "id": s.id, "title": s.title, "claim": s.headers.get("claim", ""), "status": s.status,
            "level": s.headers.get("level", ""), "fields": s.fields, "lean": s.lean,
            "steps": [st.text for st in s.steps],
            "matches": [{"target": m.target, "relation": m.relation, "why": m.why} for m in s.matches],
            "mermaid": sgm.to_mermaid(s),
            "text": Path(s.path or "").read_text(encoding="utf-8") if s.path else "",
        } for s in sgs],
        "problems": [str(p) for p in problems],
        "walkthroughs": _docs("walkthroughs"),
        "answers": _docs("answers"),
    }


class Handler(BaseHTTPRequestHandler):
    def _send(self, code: int, body: bytes, ctype: str) -> None:
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:  # noqa: N802 (the stdlib's name)
        path = self.path.split("?", 1)[0]
        if path == "/api/index.json":
            self._send(200, json.dumps(index()).encode(), "application/json; charset=utf-8")
        elif path in ("/", "/index.html"):
            self._send(200, PAGE.read_bytes(), "text/html; charset=utf-8")
        else:
            self._send(404, b"not found", "text/plain; charset=utf-8")

    def log_message(self, fmt: str, *args) -> None:
        pass


def serve(port: int = DEFAULT_PORT) -> None:
    try:
        server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
    except OSError as e:
        raise SystemExit(f"port {port} is in use ({e.strerror}); try `python -m semagram serve --port <another>`")
    print(f"Semagram viewer on http://127.0.0.1:{port}/  (Ctrl+C to stop)")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
