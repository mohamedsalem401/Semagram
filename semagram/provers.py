"""Two more provers: Rocq's Mathematical Components and HOL Light, read as the atlas reads Mathlib.

`python -m semagram provers` reads, as text and never run:

- Rocq (formerly Coq): Mathematical Components and MathComp Analysis (CeCILL-B and CeCILL-C), and
  the proofs built on them of the Odd Order theorem (Feit-Thompson) and the Four Colour theorem
  (CeCILL-B), from their GitHub repositories;
- HOL Light (BSD-2, John Harrison and others), from its GitHub repository.

For each theorem it lists the tactics its proof uses and tags each as the atlas tags Lean's
(logical, algebraic, computational, analytic), so automation, the computational and analytic share
of tagged uses, compares with Mathlib's, the AFP's and the AI-written proofs'. SSReflect hides
much of its automation in switches: `/=` simplifies (counted as `simpl`) and `//` closes trivial
goals (counted as `done`). It writes `atlas/provers.md` and `atlas/provers.json`.
"""

from __future__ import annotations

import json
import re
import statistics
from collections import Counter
from pathlib import Path

from . import paths

AUTOMATION = ("computational", "analytic")
TOP = 12


def _tags(table: dict[str, str]) -> dict[str, str]:
    return {name: tag for tag, names in table.items() for name in names.split()}


ROCQ_TAGS = _tags(
    {
        "logical": "move intro intros apply eapply exact eexact case destruct elim induction split left "
        "right "
        "exists eexists constructor econstructor have suff suffices wlog gen assert pose set specialize "
        "generalize revert clear exfalso contradiction absurd assumption congr f_equal symmetry "
        "transitivity reflexivity tauto intuition firstorder inversion injection discriminate done "
        "trivial auto eauto easy near",
        "algebraic": "rewrite subst ring field under over",
        "computational": "simpl compute vm_compute native_compute cbn cbv lazy red hnf unfold lia omega "
        "decide",
        "analytic": "lra nra psatz interval",
    }
)
ROCQ_SEARCH = {"auto", "eauto", "tauto", "intuition", "firstorder"}
HOL_TAGS = _tags(
    {
        "logical": "GEN_TAC X_GEN_TAC STRIP_TAC DISCH_TAC CONJ_TAC EXISTS_TAC MATCH_MP_TAC MP_TAC "
        "ACCEPT_TAC ASM_CASES_TAC DISJ_CASES_TAC COND_CASES_TAC INDUCT_TAC EQ_TAC X_CHOOSE_TAC "
        "CHOOSE_TAC ABBREV_TAC SPEC_TAC ANTS_TAC ITAUT_TAC CONTR_TAC ASSUME_TAC UNDISCH_TAC "
        "MESON_TAC ASM_MESON_TAC METIS_TAC ASM_METIS_TAC MATCH_ACCEPT_TAC STRUCT_CASES_TAC "
        "LIST_INDUCT_TAC WF_INDUCT_TAC REFL_TAC SUBGOAL_TAC X_META_EXISTS_TAC DISJ1_TAC DISJ2_TAC "
        "INTRO_TAC EXPAND_TAC GEN_REWRITE_TAC",
        "algebraic": "REWRITE_TAC ASM_REWRITE_TAC ONCE_REWRITE_TAC ONCE_ASM_REWRITE_TAC PURE_REWRITE_TAC "
        "PURE_ASM_REWRITE_TAC SUBST1_TAC SUBST_ALL_TAC SUBST_VAR_TAC AP_TERM_TAC AP_THM_TAC "
        "MK_COMB_TAC BINOP_TAC RING_TAC",
        "computational": "SIMP_TAC ASM_SIMP_TAC FULL_SIMP_TAC ARITH_TAC ASM_ARITH_TAC INT_ARITH_TAC "
        "ASM_INT_ARITH_TAC SET_TAC ASM_SET_TAC BOOL_CASES_TAC NUM_REDUCE_TAC REAL_RAT_REDUCE_TAC "
        "CONV_TAC",
        "analytic": "REAL_ARITH_TAC ASM_REAL_ARITH_TAC NORM_ARITH_TAC ASM_NORM_ARITH_TAC VECTOR_ARITH_TAC "
        "REAL_FIELD_TAC REAL_SOS_TAC REAL_POLY_TAC",
    }
)
HOL_SEARCH = {"MESON_TAC", "ASM_MESON_TAC", "METIS_TAC", "ASM_METIS_TAC", "ITAUT_TAC"}

# Fields by path: the first rule whose pattern the file's path (from its library's root) matches.
ROCQ_FIELDS: list[tuple[str, str]] = [
    ("Probability", r"probability"),
    ("Measure theory", r"measure|lebesgue|charge|kernel|giry|borel|esum|ess_sup"),
    ("Topology", r"topology|homotopy|continuous_path|wedge|urysohn|cantor"),
    ("Number theory", r"number_theory|/prime\.v|/div\.v|intdiv|zmodp|cyclotomic|algnum"),
    ("Combinatorics", r"binomial\.v|fingraph|/path\.v|fourcolor"),
    ("Order theory", r"/order/"),
    ("Linear algebra", r"matrix|mxalgebra|mxpoly|mxred|/vector\.v|sesquilinear|spectral|tensor"),
    ("Representation theory", r"group_representation"),
    ("Group theory", r"finite_group|solvable|odd-order"),
    ("Field theory", r"math-comp/field/"),
    ("Ring theory", r"poly|ring|fraction|algebraic_hierarchy"),
    ("Set theory", r"classical"),
    ("Analysis", r"analysis/"),
    ("Algebra", r"math-comp/algebra/"),
    ("Foundations", r"math-comp/boot|ssreflect"),
]
HOL_FIELDS: list[tuple[str, str]] = [
    ("Probability", r"probability|buffon"),
    ("Measure theory", r"measure|lpspaces|integration"),
    ("Topology", r"topology|metric|paths|homology|paracompact|moretop|specialtopologies|jordan"),
    (
        "Number theory",
        r"prime|pocklington|pratt|jacobi|multiplicative|integer|cyclotomic|ant/|baker/|"
        r"divstep|floor|agm|primitive|modmul|sieve|/ec/|pell|fermat|reciprocity|quadratic|wilson|euler|"
        r"fifteen|waring|three_squares|pnt|dirichlet|apery|padics|rabin",
    ),
    (
        "Combinatorics",
        r"binomial|matroids|szemeredi|permutation|ramsey|4ct|graph|partition|wz/|"
        r"cubedissection",
    ),
    ("Group theory", r"grouptheory|symmetric_group|ring_groups|profinite_groups"),
    ("Field theory", r"fieldtheory|finite_fields|galois|normal_basis|puiseux"),
    ("Ring theory", r"ringtheory|ring_det|/poly\.ml|complex_ring|complex_field"),
    ("Linear algebra", r"vectors|determinants|cross|cvectors|clifford|geometric_algebra|quaternions"),
    ("Geometry", r"geom|polytope|convex|flyspeck|tarski|hilbertaxiom|richter|formal_ineqs|platonic"),
    (
        "Logic",
        r"logic|arithmetic/|godel|model/|boyer_moore|qbf|minisat|cadical|mizarlight|tactician|"
        r"word_automata|words|gl/|rqe/|coinduction",
    ),
    ("Set theory", r"(^|/)(sets|wo|card|wf|iter|lists|cart|llist|rstc)\.ml"),
    (
        "Analysis",
        r"multivariate|complex|realanalysis|transc|analysis|calc_real|gamma|derivatives|canal|"
        r"cauchy|functionspaces|(^|/)real\.ml|isum|products|carleson|fourier|green|sarkovskii",
    ),
    ("Foundations", r"^[a-z_]+\.ml$"),
]
# HOL Light's files written by AI, as its CHANGES file records them (entries of 2026 that say a
# file or folder was produced, written or autoformalized by Claude or GPT). Additions an AI made
# inside older files are not split out.
HOL_AI = re.compile(
    r"^(Autoformalization|4CT|ANT|Baker|Probability)/|^Library/(llist|rabin_test)\.ml$|"
    r"^Examples/(coinduction|doomsday)\.ml$|^100/(green|buffon|cubedissection)\.ml$|"
    r"^Multivariate/paracompact\.ml$"
)
MIN_FIELD = 200  # theorems on each side for a like-for-like row
# Each field beside the one AMS subject (MSC2020) it is mostly about, for libraries.py.
MSC = {
    "Number theory": 11,
    "Combinatorics": 5,
    "Order theory": 6,
    "Group theory": 20,
    "Representation theory": 20,
    "Ring theory": 13,
    "Field theory": 12,
    "Linear algebra": 15,
    "Topology": 54,
    "Analysis": 26,
    "Measure theory": 28,
    "Probability": 60,
    "Set theory": 3,
    "Logic": 3,
    "Geometry": 51,
    "Algebra": 8,
}

# --- Rocq -------------------------------------------------------------------------------------

ROCQ_THEOREM = re.compile(
    r"^(?:#\[[^\]]*\]\s*)?(?:(?:Local|Global|Polymorphic|Program)\s+)*"
    r"(Lemma|Theorem|Corollary|Proposition|Fact|Remark)\s+([\w']+)"
)
ROCQ_END = re.compile(r"^(Qed|Defined|Admitted|Abort|Save)\b")
SENTENCE_END = re.compile(r"\.(?=\s|$)")
TACTIC_AT = re.compile(
    r"(?:^|;|\[|\||\bby\b|\bfirst\b|\blast\b|\btry\b|\bdo\s*\d*\s*!?|\brepeat\b|\bnow\b|\bprogress\b|"
    r"\babstract\b|\bsolve\b|\{|\()\s*"
    r"(?!(?:by|first|last|try|do|repeat|now|progress|abstract|solve)\b)([a-z_][\w']*)"
)
SWITCHES = re.compile(r"//=?|/=")


def strip_rocq(text: str) -> str:
    """Coq source without comments (which nest) or strings."""
    out, depth, i, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("*)", i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif text[i] == '"':
            j = text.find('"', i + 1)
            while j != -1 and text.startswith('""', j):  # "" is an escaped quote
                j = text.find('"', j + 2)
            i = n if j == -1 else j + 1
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def rocq_tactics(sentence: str) -> list[str]:
    s = sentence.strip().lstrip("-+*{} \t\n")
    found = [m.group(1) for m in TACTIC_AT.finditer(s) if m.group(1) in ROCQ_TAGS]
    for sw in SWITCHES.findall(s):
        if sw.startswith("//"):
            found.append("done")
        if sw.endswith("="):
            found.append("simpl")
    return found


def rocq_theorems(text: str) -> list[dict]:
    """Each Lemma, Theorem and the like with its proof's tactics, in order."""
    out, cur = [], None
    for sentence in SENTENCE_END.split(strip_rocq(text)):
        s = sentence.strip()
        m = ROCQ_THEOREM.match(s)
        if m:
            cur = {"name": m.group(2), "tactics": [], "admitted": False}
            continue
        if cur is None:
            continue
        end = ROCQ_END.match(s)
        if end:
            cur["admitted"] = end.group(1) in ("Admitted", "Abort")
            out.append(cur)
            cur = None
        elif not re.match(r"^Proof\b(?!\s+using|\s+with)", s) or ":=" in s:
            cur["tactics"] += rocq_tactics(re.sub(r"^Proof\b[^.]*?(using|with)\b\S*", "", s))
    return out


# --- HOL Light --------------------------------------------------------------------------------

HOL_THEOREM = re.compile(r"\blet\s+([A-Za-z_][\w']*)\s*=\s*(?:prove|time\s+prove|prove_by_refinement)\b")
HOL_TACTIC = re.compile(r"\b[A-Z][A-Z0-9_]*_TAC\b")
HOL_COMMENT = re.compile(r"\(\*.*?\*\)", re.S)
HOL_TERM = re.compile(r"`[^`]*`")


def hol_theorems(text: str) -> list[dict]:
    """Each `let NAME = prove (...)` with the tactics of its proof, up to the phrase's `;;`."""
    code = HOL_TERM.sub(" ", HOL_COMMENT.sub(" ", text))
    out = []
    for m in HOL_THEOREM.finditer(code):
        end = code.find(";;", m.end())
        body = code[m.end() : end if end != -1 else len(code)]
        out.append({"name": m.group(1), "tactics": HOL_TACTIC.findall(body), "admitted": False})
    return out


# --- both -------------------------------------------------------------------------------------


def field_of(path: str, rules: list[tuple[str, str]]) -> str:
    p = path.replace("\\", "/").lower()
    return next((name for name, pat in rules if re.search(pat, p)), "Other")


def profile(theorems: list[dict], tags: dict[str, str], search: set[str]) -> dict:
    n = len(theorems)
    uses = Counter(t for th in theorems for t in th["tactics"])
    by_tag: Counter[str] = Counter()
    for t, k in uses.items():
        if t in tags:
            by_tag[tags[t]] += k
    tagged = sum(by_tag.values())
    auto = sum(by_tag[t] for t in AUTOMATION)
    share = lambda k, whole: round(100 * k / whole, 1) if whole else 0.0  # noqa: E731
    in_theorems = Counter(t for th in theorems for t in set(th["tactics"]))
    return {
        "theorems": n,
        "median_tactics": statistics.median(len(th["tactics"]) for th in theorems) if theorems else 0,
        "tactics": {t: share(k, n) for t, k in in_theorems.most_common(TOP)},
        "tags": {t: share(k, tagged) for t, k in by_tag.most_common()},
        "automation": share(auto, tagged),
        "automation_with_search": share(auto + sum(k for t, k in uses.items() if t in search), tagged),
    }


def read_library(root: Path, files: list[Path], reader, rules) -> list[dict]:
    out = []
    for f in files:
        rel = f.relative_to(root).as_posix()
        field = field_of(rel, rules)
        for th in reader(f.read_text(encoding="utf-8", errors="replace")):
            out.append({**th, "field": field, "file": rel})
    return out


def system(name: str, theorems: list[dict], tags, search, libraries: dict[str, int]) -> dict:
    fields = {}
    for f in sorted({t["field"] for t in theorems}):
        ths = [t for t in theorems if t["field"] == f]
        fields[f] = profile(ths, tags, search)
    return {
        "system": name,
        "libraries": libraries,
        "admitted": sum(t["admitted"] for t in theorems),
        "all": profile(theorems, tags, search),
        "fields": fields,
    }


def rocq_files(folder: Path) -> list[Path]:
    skip = re.compile(r"/(test|tests|test_suite|examples|doc|docs|etc|scripts)/|/all_\w+\.v$|/all\.v$")
    return sorted(p for p in folder.rglob("*.v") if not skip.search("/" + p.relative_to(folder).as_posix()))


def hol_files(folder: Path) -> list[Path]:
    skip = re.compile(r"/(unittests|tutorial|help|examples/.*test|proofrecording|prooftrace|meta)/", re.I)
    return sorted(p for p in folder.rglob("*.ml") if not skip.search("/" + p.relative_to(folder).as_posix()))


def build(rocq: dict[str, list[dict]], hol: list[dict], mathlib_automation: float | None = None) -> dict:
    rocq_all = [t for ths in rocq.values() for t in ths]
    out = {"systems": []}
    if rocq_all:
        out["systems"].append(
            system("Rocq", rocq_all, ROCQ_TAGS, ROCQ_SEARCH, {k: len(v) for k, v in rocq.items()})
        )
        out["rocq_libraries"] = {k: profile(v, ROCQ_TAGS, ROCQ_SEARCH) for k, v in rocq.items() if v}
    if hol:
        ai = [t for t in hol if HOL_AI.search(t["file"])]
        human = [t for t in hol if not HOL_AI.search(t["file"])]
        out["systems"].append(
            system(
                "HOL Light", hol, HOL_TAGS, HOL_SEARCH, {"human-written": len(human), "AI-written": len(ai)}
            )
        )
        out["hol_ai"] = ai_against_human(ai, human)
    out["mathlib_automation"] = mathlib_automation
    return out


def ai_against_human(ai: list[dict], human: list[dict]) -> dict:
    """HOL Light's AI-written files against its human-written ones, overall and field by field."""
    rows = []
    for f in sorted({t["field"] for t in ai}):
        a = [t for t in ai if t["field"] == f]
        h = [t for t in human if t["field"] == f]
        if len(a) >= MIN_FIELD and len(h) >= MIN_FIELD:
            pa, ph = profile(a, HOL_TAGS, HOL_SEARCH), profile(h, HOL_TAGS, HOL_SEARCH)
            rows.append(
                [
                    f,
                    len(a),
                    pa["automation"],
                    pa["median_tactics"],
                    len(h),
                    ph["automation"],
                    ph["median_tactics"],
                ]
            )
    return {
        "ai": profile(ai, HOL_TAGS, HOL_SEARCH),
        "human": profile(human, HOL_TAGS, HOL_SEARCH),
        "fields": rows,
    }


def _row(cells: list) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def markdown(r: dict, sources: dict[str, str]) -> str:
    out = [
        "# Two more provers: Rocq and HOL Light",
        "",
        "*Generated by `python -m semagram provers` from the libraries' source, read as text; do not edit "
        "by hand. " + "; ".join(f"{k} at `{v}`" for k, v in sources.items()) + ".*",
        "",
    ]
    for s in r["systems"]:
        a = s["all"]
        libs = ", ".join(f"{k} {v:,}" for k, v in s["libraries"].items())
        out.append(
            f"- **{s['system']}**: {a['theorems']:,} theorems ({libs}); median {a['median_tactics']:g} "
            f"tactic uses a proof; automation {a['automation']}% of tagged uses, "
            f"{a['automation_with_search']}% counting proof search; "
            f"{s['admitted']} proofs admitted or abandoned."
        )
    if r.get("mathlib_automation") is not None:
        out.append(f"- **Mathlib**, for comparison: automation {r['mathlib_automation']}% (atlas/agents.md).")
    out += [
        "",
        "Automation is the computational and analytic share of tagged tactic uses, as the atlas counts "
        "it for Lean. It compares within a system, not across: a HOL Light `REWRITE_TAC` and an SSReflect "
        "`rewrite` are both algebraic, but each does more or less per call than Lean's `rw`.",
    ]
    for s in r["systems"]:
        out += [
            "",
            f"## {s['system']}",
            "",
            "Most used tactics, by share of theorems: "
            + ", ".join(f"`{t}` {v}%" for t, v in s["all"]["tactics"].items())
            + ".",
            "",
            _row(["field", "theorems", "median tactics", "automation", "with search", "top tactics"]),
            _row(["---", "---:", "---:", "---:", "---:", "---"]),
        ]
        rows = sorted(s["fields"].items(), key=lambda kv: -kv[1]["theorems"])
        for f, p in rows:
            top = ", ".join(f"`{t}` {v}%" for t, v in list(p["tactics"].items())[:4])
            out.append(
                _row(
                    [
                        f,
                        f"{p['theorems']:,}",
                        f"{p['median_tactics']:g}",
                        f"{p['automation']}%",
                        f"{p['automation_with_search']}%",
                        top,
                    ]
                )
            )
    if r.get("hol_ai"):
        a, h = r["hol_ai"]["ai"], r["hol_ai"]["human"]
        out += [
            "",
            "## HOL Light: AI-written against human-written",
            "",
            "Since early 2026 HOL Light has taken whole files and folders written by AI (Claude and GPT "
            "models), each recorded in its CHANGES file: the autoformalized Carleson, Four Colour and "
            "forcing proofs among them. They are read here apart from the rest. Lines an AI added to older "
            "files stay with the human-written side.",
            "",
            _row(["", "theorems", "median tactics", "automation", "with search", "top tactics"]),
            _row(["---", "---:", "---:", "---:", "---:", "---"]),
        ]
        for name, p in (("AI-written", a), ("human-written", h)):
            top = ", ".join(f"`{t}` {v}%" for t, v in list(p["tactics"].items())[:4])
            out.append(
                _row(
                    [
                        name,
                        f"{p['theorems']:,}",
                        f"{p['median_tactics']:g}",
                        f"{p['automation']}%",
                        f"{p['automation_with_search']}%",
                        top,
                    ]
                )
            )
        if r["hol_ai"]["fields"]:
            out += [
                "",
                f"Field by field, where each side has {MIN_FIELD} theorems or more:",
                "",
                _row(
                    [
                        "field",
                        "AI theorems",
                        "AI automation",
                        "AI median tactics",
                        "human theorems",
                        "human automation",
                        "human median tactics",
                    ]
                ),
                _row(["---", "---:", "---:", "---:", "---:", "---:", "---:"]),
                *(
                    _row([f, f"{na:,}", f"{aa}%", f"{ma:g}", f"{nh:,}", f"{ah}%", f"{mh:g}"])
                    for f, na, aa, ma, nh, ah, mh in r["hol_ai"]["fields"]
                ),
            ]
    if r.get("rocq_libraries"):
        out += [
            "",
            "## Rocq, by library",
            "",
            _row(["library", "theorems", "median tactics", "automation", "top tactics"]),
            _row(["---", "---:", "---:", "---:", "---"]),
        ]
        for k, p in r["rocq_libraries"].items():
            top = ", ".join(f"`{t}` {v}%" for t, v in list(p["tactics"].items())[:4])
            out.append(
                _row([k, f"{p['theorems']:,}", f"{p['median_tactics']:g}", f"{p['automation']}%", top])
            )
    out.append("")
    return "\n".join(out)


def corpus() -> Path:
    return paths.state() / "corpus"


ROCQ_LIBRARIES = {
    "MathComp": "rocq/math-comp",
    "MathComp Analysis": "rocq/analysis",
    "Odd Order": "rocq/odd-order",
    "Four Colour": "rocq/fourcolor",
}


def _commit(folder: Path) -> str:
    head = folder / ".git" / "HEAD"
    if not head.is_file():
        return "?"
    ref = head.read_text().strip()
    if ref.startswith("ref: "):
        p = folder / ".git" / ref[5:]
        if p.is_file():
            return p.read_text().strip()[:12]
        packed = folder / ".git" / "packed-refs"
        if packed.is_file():
            for line in packed.read_text().splitlines():
                if line.endswith(ref[5:]):
                    return line[:12]
        return "?"
    return ref[:12]


def write(base: Path | None = None, root: Path | None = None) -> dict:
    base = base or corpus()
    root = root or paths.root()
    rocq, sources = {}, {}
    for name, rel in ROCQ_LIBRARIES.items():
        folder = base / rel
        if folder.is_dir():
            rocq[name] = read_library(folder.parent, rocq_files(folder), rocq_theorems, ROCQ_FIELDS)
            sources[name] = _commit(folder)
    hol_dir = base / "hol-light" / "hol-light"
    hol = read_library(hol_dir, hol_files(hol_dir), hol_theorems, HOL_FIELDS) if hol_dir.is_dir() else []
    if hol:
        sources["HOL Light"] = _commit(hol_dir)
    agents = root / "atlas" / "agents.json"
    mathlib = (
        json.loads(agents.read_text(encoding="utf-8"))["automation_share"]["mathlib"]
        if agents.is_file()
        else None
    )
    r = build(rocq, hol, mathlib)
    r["sources"] = sources
    paths.write_atomic(root / "atlas" / "provers.md", markdown(r, sources))
    paths.write_atomic(root / "atlas" / "provers.json", json.dumps(r, ensure_ascii=False, indent=1) + "\n")
    return r
