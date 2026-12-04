"""The local server behind the viewer and the window: read-only pages, plus walkthrough answers.

`python -m semagram serve` listens on http://127.0.0.1:47940/ (localhost only). The window
(`app/`, Electron) and the Mosaic tile both load it. The standard library only.

Routes:
    GET  /                                  the page (semagram/web/index.html and its files)
    GET  /api/health                        {"app": "semagram", "root": ...}: lets the window reuse a
                                            server, but only one serving its own folder
    GET  /api/index.json                    semagrams, walkthrough summaries, answers
    GET  /api/doc?path=docs/vision.md       one Markdown or text file of the project, read-only
    GET  /api/walkthroughs/S1               the parsed walkthrough and its saved answers
    PUT  /api/walkthroughs/S1/state         save the draft (on every change)
    POST /api/walkthroughs/S1/finish        publish the answers (answers/S1.md, .json)
    GET  /api/progress                      what Semagram is and where it stands (semagram/progress.py)
    GET  /api/trees/sum-of-fourth-powers    one proof tree: its nodes and its diagram
    GET  /api/notes                         the parked notes, newest first, and the draft
    PUT  /api/notes/draft                   save what is in the notes box {text}
    POST /api/notes                         park a note {text}: notes/YYYY-MM-DD-<slug>.md

Writes accept only JSON from this server's own pages: the Host must be this server, and an
Origin, when the browser sends one, must be too. Another website open in a browser therefore
cannot write answers, even though the server is on the same machine.
"""

from __future__ import annotations

import contextlib
import json
import re
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

from . import notes, paths, progress, sgm, tree, walkthrough

WEB = Path(__file__).resolve().parent / "web"
DEFAULT_PORT = 47940
STATIC = {
    "/": ("index.html", "text/html; charset=utf-8"),
    "/index.html": ("index.html", "text/html; charset=utf-8"),
    "/app.js": ("app.js", "text/javascript; charset=utf-8"),
    "/lib.js": ("lib.js", "text/javascript; charset=utf-8"),
    "/style.css": ("style.css", "text/css; charset=utf-8"),
}
DOC_SUFFIXES = (".md", ".sgm", ".lean", ".json", ".toml")
DOC_DIRS = (
    "",
    "docs",
    "semagrams",
    "walkthroughs",
    "answers",
    "notes",
    "cycles",
    "loop",
    "mosaic",
    "lean",
    "atlas",
    "problems",
    "research",
)
MAX_BODY = 1_000_000


def _docs(folder: Path) -> list[dict]:
    if not folder.exists():
        return []

    def order(p: Path) -> tuple[int, str]:
        digits = "".join(c for c in p.stem if c.isdigit())
        return (int(digits) if digits else 0, p.name)

    return [
        {"name": p.stem, "text": p.read_text(encoding="utf-8")}
        for p in sorted(folder.glob("*.md"), key=order)
        if p.name.lower() != "readme.md"
    ]


def index() -> dict:
    sgs, problems = sgm.load_dir(paths.semagrams())
    return {
        "semagrams": [
            {
                "id": s.id,
                "title": s.title,
                "claim": s.headers.get("claim", ""),
                "status": s.status,
                "level": s.headers.get("level", ""),
                "fields": s.fields,
                "tags": s.tags,
                "lean": s.lean,
                "statement": s.statement,
                "checks": [c.name for c in s.checks],
                "steps": [st.text for st in s.steps],
                "matches": [{"target": m.target, "relation": m.relation, "why": m.why} for m in s.matches],
                "mermaid": sgm.to_mermaid(s),
                "text": Path(s.path).read_text(encoding="utf-8") if s.path else "",
            }
            for s in sgs
        ],
        "problems": [str(p) for p in problems],
        "walkthroughs": [walkthrough.summary(p.stem) for p in walkthrough.files()],
        "answers": _docs(paths.answers()),
    }


def read_doc(rel: str) -> str:
    """A project file by its relative path. Only the folders in DOC_DIRS, never `private/`,
    never a dot-folder, never a path that climbs out."""
    rel = rel.replace("\\", "/").strip("/")
    parts = rel.split("/")
    if not rel or any(p in ("", "..") or p.startswith(".") for p in parts):
        raise PermissionError(rel)
    top = parts[0] if len(parts) > 1 else ""
    if top not in DOC_DIRS or not rel.endswith(DOC_SUFFIXES):
        raise PermissionError(rel)
    for base in (paths.root(), paths.CODE):
        p = (base / rel).resolve()
        if p.is_relative_to(base.resolve()) and p.is_file():
            return p.read_text(encoding="utf-8")
    raise FileNotFoundError(rel)


WT_RE = re.compile(r"^/api/walkthroughs/(S\d+)(/state|/finish)?$")


class Handler(BaseHTTPRequestHandler):
    server_version = "semagram"

    def _send(self, code: int, body: bytes, ctype: str) -> None:
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _json(self, code: int, data: object) -> None:
        self._send(code, json.dumps(data, ensure_ascii=False).encode(), "application/json; charset=utf-8")

    def _own_hosts(self) -> set[str]:
        port = self.server.server_address[1]
        return {f"127.0.0.1:{port}", f"localhost:{port}"}

    def _write_allowed(self) -> bool:
        if self.headers.get("Host") not in self._own_hosts():
            return False
        origin = self.headers.get("Origin")
        if origin is not None and origin not in {f"http://{h}" for h in self._own_hosts()}:
            return False
        return (self.headers.get("Content-Type") or "").startswith("application/json")

    def _body(self) -> dict:
        length = int(self.headers.get("Content-Length") or 0)
        if length > MAX_BODY:
            raise ValueError("body too large")
        data = json.loads(self.rfile.read(length) or b"{}")
        if not isinstance(data, dict):
            raise ValueError("expected a JSON object")
        return data

    def do_GET(self) -> None:  # noqa: N802 (the standard library's name)
        url = urlparse(self.path)
        if url.path.startswith("/api/") and self.headers.get("Host") not in self._own_hosts():
            # A site that re-points its own name at 127.0.0.1 (DNS rebinding) must not read drafts.
            self._json(403, {"error": "reads are answered only for this server's own pages"})
        elif url.path in STATIC:
            name, ctype = STATIC[url.path]
            self._send(200, (WEB / name).read_bytes(), ctype)
        elif url.path == "/api/health":
            self._json(200, {"app": "semagram", "root": str(paths.root())})
        elif url.path == "/api/index.json":
            self._json(200, index())
        elif url.path == "/api/doc":
            rel = (parse_qs(url.query).get("path") or [""])[0]
            try:
                self._json(200, {"path": rel, "text": read_doc(rel)})
            except PermissionError:
                self._json(403, {"error": "not a project document"})
            except FileNotFoundError:
                self._json(404, {"error": "no such document"})
        elif url.path == "/api/notes":
            self._json(200, {"draft": notes.read_draft(), "notes": notes.list_notes()})
        elif url.path == "/api/progress":
            self._json(200, progress.build())
        elif m := re.match(r"^/api/trees/([a-z0-9-]+)$", url.path):
            match = [t for t in tree.load_all()[0] if t.id == m.group(1)]
            if match:
                self._json(200, tree.to_json(match[0]))
            else:
                self._json(404, {"error": "no such tree"})
        elif (m := WT_RE.match(url.path)) and not m.group(2):
            try:
                w = walkthrough.load(m.group(1))
            except FileNotFoundError:
                self._json(404, {"error": "no such walkthrough"})
                return
            except walkthrough.ParseError as e:
                self._json(
                    422,
                    {
                        "error": "the walkthrough has format problems",
                        "problems": [str(p) for p in e.problems],
                    },
                )
                return
            self._json(200, {"walkthrough": w.to_json(), "state": walkthrough.read_state(w.id)})
        else:
            self._json(404, {"error": "not found"})

    def _write(self, handler) -> None:
        if not self._write_allowed():
            self._json(403, {"error": "writes are accepted only from this server's own pages"})
            return
        try:
            body = self._body()
            self._json(200, handler(body))
        except walkthrough.PrivacyRefusedError as e:
            self._json(
                409,
                {"error": str(e), "hits": [{"line": h.line, "kind": h.kind, "text": h.text} for h in e.hits]},
            )
        except (FileNotFoundError, walkthrough.ParseError):
            self._json(404, {"error": "no such walkthrough"})
        except (ValueError, json.JSONDecodeError) as e:
            self._json(400, {"error": str(e)})
        except OSError as e:
            self._json(500, {"error": f"could not write the file: {e.strerror or e}"})

    def do_PUT(self) -> None:  # noqa: N802
        path = urlparse(self.path).path
        m = WT_RE.match(path)
        if m and m.group(2) == "/state":
            self._write(lambda body: {"state": walkthrough.save_draft(m.group(1), body)})
        elif path == "/api/notes/draft":
            self._write(lambda body: notes.save_draft(body.get("text", "")))
        else:
            self._json(404, {"error": "not found"})

    def do_POST(self) -> None:  # noqa: N802
        path = urlparse(self.path).path
        m = WT_RE.match(path)
        if m and m.group(2) == "/finish":
            self._write(lambda body: walkthrough.finish(m.group(1), body))
        elif path == "/api/notes":
            self._write(lambda body: notes.park(body.get("text", "")))
        else:
            self._json(404, {"error": "not found"})

    def log_message(self, format: str, *args: object) -> None:  # noqa: A002 (the standard library's name)
        pass


def make_server(port: int = DEFAULT_PORT) -> ThreadingHTTPServer:
    return ThreadingHTTPServer(("127.0.0.1", port), Handler)


def serve(port: int = DEFAULT_PORT) -> None:
    try:
        server = make_server(port)
    except OSError as e:
        raise SystemExit(
            f"port {port} is in use ({e.strerror}); try `python -m semagram serve --port <another>`"
        ) from e
    # The window waits for this exact line before it loads the page.
    print(f"Semagram viewer on http://127.0.0.1:{server.server_address[1]}/  (Ctrl+C to stop)", flush=True)
    with contextlib.suppress(KeyboardInterrupt):
        server.serve_forever()
