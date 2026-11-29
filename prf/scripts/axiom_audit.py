#!/usr/bin/env python3
"""Full-tree axiom audit for `prf/`.

Every `theorem`/`lemma` declaration of the tree (private ones excluded: they are not
reachable by name) is fed to Lean's `#print axioms`, and the audit fails if any declaration

  * depends on `sorryAx` (an unfinished proof), or
  * depends on `Classical.choice` (the project keeps the development choice-free), or
  * cannot be resolved (a stale/renamed name would silently drop a declaration).

Usage:  python3 scripts/axiom_audit.py        (from `prf/`, with `lake` on PATH)

The declaration scanner strips block and line comments first, then tracks
`namespace`/`section`/`end` nesting, so names mentioned inside docstrings are not audited.
"""

import os
import re
import subprocess
import sys

TREE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AUDIT_FILE = os.path.join(TREE, "AxiomAudit.lean")


def strip_comments(src: str) -> str:
    """Blank out `/- ... -/` (nested) and `-- ...` so declarations in docstrings are ignored."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith("/-", i):
            depth, i = 1, i + 2
            continue
        if depth > 0:
            if src.startswith("/-", i):
                depth, i = depth + 1, i + 2
                continue
            if src.startswith("-/", i):
                depth, i = depth - 1, i + 2
                continue
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
            continue
        if src.startswith("--", i):
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?((?:private|protected|noncomputable)\s+)*"
    r"(theorem|lemma|axiom)\s+([^\s{(:\[]+)"
)


def collect():
    decls = []
    for dirpath, dirnames, filenames in os.walk(TREE):
        dirnames[:] = [d for d in dirnames if d not in (".lake", "target", ".git")]
        for fn in sorted(filenames):
            if not fn.endswith(".lean"):
                continue
            path = os.path.join(dirpath, fn)
            if os.path.abspath(path) == AUDIT_FILE:
                continue
            stack = []
            for line in strip_comments(open(path).read()).split("\n"):
                st = line.strip()
                m = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$", st)
                if m:
                    stack.extend(("ns", p) for p in m.group(1).split("."))
                    continue
                m = re.match(r"^section(\s+[A-Za-z_][A-Za-z0-9_.']*)?\s*$", st)
                if m:
                    stack.append(("sec", (m.group(1) or "").strip()))
                    continue
                m = re.match(r"^end(\s+[A-Za-z_][A-Za-z0-9_.']*)?\s*$", st)
                if m:
                    name = (m.group(1) or "").strip()
                    if not name:
                        if stack:
                            stack.pop()
                    else:
                        for p in reversed(name.split(".")):
                            while stack:
                                kind, nm = stack.pop()
                                if kind == "ns" and nm == p:
                                    break
                    continue
                m = DECL.match(line)
                if m and (m.group(1) or "").strip() != "private":
                    ns = [nm for kind, nm in stack if kind == "ns"]
                    decls.append((os.path.relpath(path, TREE),
                                  ".".join(ns + [m.group(3)]), m.group(2)))
    return decls


def main():
    decls = collect()
    axioms = [d for d in decls if d[2] == "axiom"]
    with open(AUDIT_FILE, "w") as f:
        f.write("import Theorems\n\n")
        for _, name, _ in decls:
            f.write(f"#print axioms {name}\n")
    try:
        proc = subprocess.run(["lake", "env", "lean", "AxiomAudit.lean"],
                              cwd=TREE, capture_output=True, text=True)
    finally:
        os.remove(AUDIT_FILE)
    out = proc.stdout + proc.stderr
    bad = []
    for line in out.split("\n"):
        if not line.strip():
            continue
        if "sorryAx" in line or "Classical.choice" in line or "error" in line:
            bad.append(line.strip())
    print(f"declarations audited: {len(decls)}   axiom declarations: {len(axioms)}")
    print(f"lean exit: {proc.returncode}   problems: {len(bad)}")
    for line in bad[:40]:
        print("  " + line)
    if bad or axioms or proc.returncode != 0:
        print("AXIOM AUDIT FAILED")
        return 1
    print("AXIOM AUDIT CLEAN: no sorryAx, no Classical.choice")
    return 0


if __name__ == "__main__":
    sys.exit(main())
