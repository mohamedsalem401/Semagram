"""Compare every program with the terms in problems.json."""
import importlib
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import ca  # noqa: E402

N_FILES = ["A084068", "A173644", "A245621", "A248982", "A249264", "A249265"]
CA_MAX_N = 8  # count(rule, 8) is stage 255; stage 32767 (n = 15) is out of reach

with open(os.path.join(HERE, "problems.json"), encoding="utf-8") as fh:
    problems = {p["a"]: p for p in json.load(fh)}

failures = []


def report(label, checked, bad):
    if bad:
        failures.append(label)
        print(f"FAIL {label}: {len(bad)} of {checked} differ, e.g. {bad[:3]}")
    else:
        print(f"ok   {label}: {checked} terms match")


for name in N_FILES:
    mod = importlib.import_module(name)
    terms = {int(k): v for k, v in problems[name]["terms"].items()}
    first = int(problems[name]["offset"].split(",")[0])
    if mod.FIRST != first:
        failures.append(f"{name} FIRST")
        print(f"FAIL {name}: FIRST = {mod.FIRST}, offset says {first}")
    t0 = time.time()
    bad = [(n, mod.a(n), v) for n, v in sorted(terms.items()) if mod.a(n) != v]
    report(f"{name} a(n), n = {min(terms)}..{max(terms)} ({time.time() - t0:.1f} s)",
           len(terms), bad)


def check_rule(a_number, rule, why):
    terms = {int(k): v for k, v in problems[a_number]["terms"].items()}
    ns = [n for n in sorted(terms) if n <= CA_MAX_N]
    t0 = time.time()
    bad = [(n, ca.count(rule, n), terms[n]) for n in ns if ca.count(rule, n) != terms[n]]
    report(f"{a_number} rule {rule} ({why}), n = {ns[0]}..{ns[-1]} "
           f"({time.time() - t0:.1f} s)", len(ns), bad)


for a_number, (rule, _, _) in ca.CONJECTURES.items():
    check_rule(a_number, rule, "its rule")

# Requested: 43, 59 for A269815 and the 16 rules for A270222.  The other
# entries' same-sequence rules (153, 501, 505) are checked too.
for a_number, rules in ca.SAME_AS.items():
    for rule in rules:
        check_rule(a_number, rule, "same-sequence conjecture")

print()
print("ALL MATCH" if not failures else f"{len(failures)} FAILED: {failures}")
