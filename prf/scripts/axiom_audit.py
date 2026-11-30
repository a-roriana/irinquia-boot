#!/usr/bin/env python3
"""Full-tree axiom audit **and TCB-isolation audit** for `prf/`.

Axiom audit
-----------

Every `theorem`/`lemma` declaration of the tree (private ones excluded: they are not
reachable by name) is fed to Lean's `#print axioms`.  The audit uses a strict **allowlist**:
a declaration may only depend on the standard constructive axioms `propext` and
`Quot.sound`.  It fails on

  * `sorryAx` (an unfinished proof), `Classical.choice` (the development is choice-free),
    `Lean.ofReduceBool`, `Lean.trustCompiler` or any other unexpected axiom,
  * an unresolvable name (a stale/renamed declaration would silently drop a check),
  * any Lean `error`/`warning`, or output that is not an axiom report at all.

TCB-isolation audit
-------------------

A human auditor must only ever read `prf/*.lean` (plus the signatures of
`prf/Theorems.lean`); `prf/Proofs/*.lean` is untrusted proof code.  The audit fails if

  1. any root module `prf/*.lean` other than `Theorems.lean` imports a `Proofs.*` module
     (the trusted layer must never depend on the untrusted one);
  2. any *theorem signature* (the text before a depth-0 `:=`) of `prf/Theorems.lean`
     mentions `Proofs.` (only `import` lines and proof bodies may);
  3. any theorem signature of `prf/Theorems.lean` names something that is *declared* in
     `prf/Proofs/` (every type, judgment, constant, helper and witness program reachable
     from a statement must live in `prf/` root);
  4. any declaration of `prf/Proofs/*.lean` sits outside `namespace Irinquia.Proofs`
     (specification must never be smuggled into the untrusted tree);
  5. any root module other than `Theorems.lean` declares a `theorem`/`lemma`/`axiom`
     (root modules are specification only: zero proofs);
  6. `prf/Proofs/*.lean` contains an `opaque`, `instance`, `Coe`, `notation`, `infix`,
     `macro`, `syntax` or `axiom` declaration (no global-instance / syntax loopholes).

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

# Only `Theorems.lean` may contain proofs among the root modules.
ROOT_PROOF_EXEMPT = {"Theorems.lean"}
# ... and only `Theorems.lean` / `Irinquia.lean` may import the untrusted tree.
ROOT_IMPORT_EXEMPT = {"Theorems.lean", "Irinquia.lean"}

# The only axioms the development is allowed to depend on.
AXIOM_ALLOWLIST = {"propext", "Quot.sound"}

# Everything an untrusted `prf/Proofs/*.lean` file must never introduce.
FORBIDDEN_PROOFS_HEAD = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
    r"(opaque|instance|notation|notation3|infix|infixl|infixr|prefix|postfix|"
    r"macro|macro_rules|syntax|syntax_category|declare_syntax_cat|"
    r"elab|elab_rules|initialize|axiom|axioms)\b"
)
FORBIDDEN_COE_HEAD = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:def|abbrev|instance|class|structure|theorem|lemma|example)\s+\S*"
    r"(?:CoeFun|CoeHead|CoeTail|Coe)\b"
)

MOD = r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*"
MOD_CAP = r"((?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*"
ATTRS = r"(?:@\[[^\]]*\]\s*)?"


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
    r"^\s*" + ATTRS + MOD_CAP + r"(theorem|lemma|axiom)\s+([^\s{(:\[]+)"
)

# every kind of named declaration, so that statement-level resolution can see `def`s,
# `inductive`s, `structure`s, `class`es, … and not just theorems
DECL_ALL = re.compile(
    r"^\s*" + ATTRS + r"(?:set_option\s+\S+\s+\S+\s+in\s+)?" + MOD_CAP +
    r"(def|abbrev|theorem|lemma|inductive|structure|class|instance|axiom)\s+([^\s{(:\[]+)"
)

THEOREM_HEAD = re.compile(
    r"^\s*" + ATTRS + MOD + r"(theorem|lemma|axiom)\s+"
)

NS_RE = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$")
SEC_RE = re.compile(r"^section(\s+[A-Za-z_][A-Za-z0-9_.']*)?\s*$")
END_RE = re.compile(r"^end(\s+[A-Za-z_][A-Za-z0-9_.']*)?\s*$")
AXIOM_LINE = re.compile(r"^'(.+)' depends on axioms: \[(.*)\]\s*$")
AXIOM_LINE_NONE = re.compile(r"^'(.+)' does not depend on any axioms\s*$")


def push_ns(stack, name):
    stack.extend(("ns", p) for p in name.split("."))


def pop_ns(stack, name):
    if not name:
        if stack:
            stack.pop()
        return
    for p in reversed(name.split(".")):
        while stack:
            kind, nm = stack.pop()
            if kind == "ns" and nm == p:
                break


def namespaces(stack):
    return [nm for kind, nm in stack if kind == "ns"]


def proof_start(text):
    """Index of the `:=` that starts the proof body, or -1.

    Skips `:=` that occur inside a bracketed group — binder defaults such as
    `(x : Nat := 3)` are part of the *statement*, not of the proof.
    """
    depth = 0
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth = max(0, depth - 1)
        elif c == '"':
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\":
                    i += 1
                i += 1
        elif c == ":" and i + 1 < n and text[i + 1] == "=" and depth == 0:
            return i
        i += 1
    return -1


def collect(regex=DECL):
    """[(relpath, full_name, kind, ns_tuple), ...] for every auditable declaration."""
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
                m = NS_RE.match(st)
                if m:
                    push_ns(stack, m.group(1))
                    continue
                m = SEC_RE.match(st)
                if m:
                    stack.append(("sec", (m.group(1) or "").strip()))
                    continue
                m = END_RE.match(st)
                if m:
                    pop_ns(stack, (m.group(1) or "").strip())
                    continue
                m = regex.match(line)
                if m and (m.group(1) or "").strip() != "private":
                    ns = namespaces(stack)
                    decls.append((os.path.relpath(path, TREE),
                                  ".".join(ns + [m.group(3)]), m.group(2),
                                  tuple(ns)))
    return decls


def collect_all():
    """Every named declaration of the tree (defs, inductives, theorems, …)."""
    return collect(DECL_ALL)


# --------------------------------------------------------------------------------------
# Declaration / signature scanning
# --------------------------------------------------------------------------------------

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def theorem_signatures(path):
    """[(line_no, kind, signature_text), ...] for every `theorem`/`lemma`/`axiom`
    of a comment-stripped file, honouring `@[...]` attributes, multi-modifier prefixes
    and `:=` binder defaults."""
    src = strip_comments(open(path).read())
    lines = src.split("\n")
    out = []
    for i, line in enumerate(lines):
        m = THEOREM_HEAD.match(line)
        if not m:
            continue
        buf, j = line, i
        while proof_start(buf) < 0 and j < len(lines) - 1:
            j += 1
            buf += "\n" + lines[j]
        cut = proof_start(buf)
        sig = buf if cut < 0 else buf[:cut]
        out.append((i + 1, m.group(1), sig))
    return out


def check_theorem_signatures():
    """(2) No theorem signature of `Theorems.lean` may mention `Proofs.`."""
    bad = []
    for ln, _kind, sig in theorem_signatures(os.path.join(TREE, "Theorems.lean")):
        if "Proofs." in sig:
            bad.append(f"Theorems.lean:{ln}: signature mentions `Proofs.`")
    return bad


def resolve(short, ns_chain, index):
    """Resolve `short` the way Lean would from a declaration inside `ns_chain`."""
    for i in range(len(ns_chain), -1, -1):
        cand = ".".join(list(ns_chain[:i]) + [short])
        if cand in index:
            return cand
    hits = [k for k in index if k.endswith("." + short)]
    if len(hits) == 1:
        return hits[0]
    if len(hits) > 1:
        # unambiguous only if they all point at the same file
        if len({index[h] for h in hits}) == 1:
            return hits[0]
    return None


def check_signatures_stay_in_root(decls):
    """(3) Everything a `Theorems.lean` signature names must be declared in `prf/` root."""
    index = {name: file for file, name, _kind, _ns in decls}
    bad = []
    src = strip_comments(open(os.path.join(TREE, "Theorems.lean")).read())
    lines = src.split("\n")
    stack = []
    for i, line in enumerate(lines):
        st = line.strip()
        m = NS_RE.match(st)
        if m:
            push_ns(stack, m.group(1))
            continue
        m = SEC_RE.match(st)
        if m:
            stack.append(("sec", (m.group(1) or "").strip()))
            continue
        m = END_RE.match(st)
        if m:
            pop_ns(stack, (m.group(1) or "").strip())
            continue
        if not THEOREM_HEAD.match(line):
            continue
        buf, j = line, i
        while proof_start(buf) < 0 and j < len(lines) - 1:
            j += 1
            buf += "\n" + lines[j]
        cut = proof_start(buf)
        sig = buf if cut < 0 else buf[:cut]
        chain = tuple(namespaces(stack))
        for tok in sorted(set(IDENT.findall(sig))):
            full = resolve(tok, chain, index)
            if full is None:
                continue
            if index[full].replace(os.sep, "/").startswith("Proofs/"):
                bad.append(f"Theorems.lean:{i + 1}: signature names `{tok}` "
                           f"declared in `{index[full]}`")
    return bad


# --------------------------------------------------------------------------------------
# TCB-isolation checks
# --------------------------------------------------------------------------------------


def check_root_imports():
    """(1) No `prf/*.lean` other than Theorems/Irinquia may import a `Proofs.*` module."""
    bad = []
    for fn in sorted(os.listdir(TREE)):
        if not fn.endswith(".lean") or fn in ROOT_IMPORT_EXEMPT:
            continue
        for i, line in enumerate(open(os.path.join(TREE, fn)), 1):
            if re.match(r"^\s*import\s+Proofs\b", line):
                bad.append(f"{fn}:{i}: trusted root module imports "
                           f"`{line.strip()}`")
    return bad


def check_proofs_namespace():
    """(4) Every declaration of `prf/Proofs/*.lean` must be in `namespace Irinquia.Proofs`."""
    bad = []
    proofs_dir = os.path.join(TREE, "Proofs")
    for fn in sorted(os.listdir(proofs_dir)):
        if not fn.endswith(".lean"):
            continue
        stack = []
        for i, line in enumerate(strip_comments(
                open(os.path.join(proofs_dir, fn)).read()).split("\n"), 1):
            st = line.strip()
            m = NS_RE.match(st)
            if m:
                push_ns(stack, m.group(1))
                continue
            m = SEC_RE.match(st)
            if m:
                stack.append(("sec", (m.group(1) or "").strip()))
                continue
            m = END_RE.match(st)
            if m:
                pop_ns(stack, (m.group(1) or "").strip())
                continue
            if line[:1] in (" ", "\t"):
                continue
            m = DECL_ALL.match(line)
            if m and (m.group(1) or "").strip() != "private":
                ns = ".".join(namespaces(stack))
                if ns != "Irinquia.Proofs":
                    bad.append(f"Proofs/{fn}:{i}: `{m.group(2)} {m.group(3)}` declared "
                               f"in `namespace {ns or '<root>'}` "
                               f"(expected `Irinquia.Proofs`)")
    return bad


def check_root_has_no_proofs():
    """(5) Root `prf/*.lean` (other than `Theorems.lean`) declare no proof at all."""
    bad = []
    for fn in sorted(os.listdir(TREE)):
        if not fn.endswith(".lean") or fn in ROOT_PROOF_EXEMPT:
            continue
        for ln, kind, _sig in theorem_signatures(os.path.join(TREE, fn)):
            bad.append(f"{fn}:{ln}: root module declares `{kind}` "
                       f"(root modules are specification only)")
    return bad


def check_proofs_no_loopholes():
    """(6) `prf/Proofs/*.lean` introduces no global instance / syntax / opaque loophole."""
    bad = []
    proofs_dir = os.path.join(TREE, "Proofs")
    for fn in sorted(os.listdir(proofs_dir)):
        if not fn.endswith(".lean"):
            continue
        for i, line in enumerate(strip_comments(
                open(os.path.join(proofs_dir, fn)).read()).split("\n"), 1):
            m = FORBIDDEN_PROOFS_HEAD.match(line)
            if m:
                bad.append(f"Proofs/{fn}:{i}: forbidden `{m.group(1)}` declaration")
                continue
            m = FORBIDDEN_COE_HEAD.match(line)
            if m:
                bad.append(f"Proofs/{fn}:{i}: forbidden `Coe` declaration "
                           f"(`{line.strip()[:60]}`)")
    return bad


def tcb_audit():
    problems = (check_root_imports()
                + check_theorem_signatures()
                + check_signatures_stay_in_root(collect_all())
                + check_proofs_namespace()
                + check_root_has_no_proofs()
                + check_proofs_no_loopholes())
    print(f"TCB isolation: {len(problems)} problem(s)")
    for p in problems[:40]:
        print("  " + p)
    return problems


# --------------------------------------------------------------------------------------


def axiom_audit(decls, proc):
    """Strict-allowlist parse of the `#print axioms` report."""
    bad = []
    seen = 0
    for line in (proc.stdout + proc.stderr).split("\n"):
        s = line.strip()
        if not s:
            continue
        m = AXIOM_LINE.match(s)
        if m:
            seen += 1
            items = [a.strip() for a in m.group(2).split(",") if a.strip()]
            for a in items:
                if a not in AXIOM_ALLOWLIST:
                    bad.append(f"'{m.group(1)}': unexpected axiom `{a}`")
            continue
        if AXIOM_LINE_NONE.match(s):
            seen += 1
            continue
        low = s.lower()
        if "error" in low or "warning" in low:
            bad.append(s)
        elif any(x in s for x in ("sorryAx", "Classical.choice",
                                  "Lean.ofReduceBool", "Lean.trustCompiler")):
            bad.append(s)
        else:
            bad.append(f"unrecognised audit output: {s}")
    if seen != len(decls):
        bad.append(f"axiom reports: {seen}, declarations: {len(decls)} "
                   f"(a name failed to resolve)")
    return bad


def main():
    decls = collect()
    axioms = [d for d in decls if d[2] == "axiom"]
    tcb_problems = tcb_audit()
    with open(AUDIT_FILE, "w") as f:
        f.write("import Theorems\n\n")
        for d in decls:
            f.write(f"#print axioms {d[1]}\n")
    try:
        proc = subprocess.run(["lake", "env", "lean", "AxiomAudit.lean"],
                              cwd=TREE, capture_output=True, text=True)
    finally:
        os.remove(AUDIT_FILE)
    bad = axiom_audit(decls, proc)
    print(f"declarations audited: {len(decls)}   axiom declarations: {len(axioms)}")
    print(f"allowed axioms: {', '.join(sorted(AXIOM_ALLOWLIST))}")
    print(f"lean exit: {proc.returncode}   problems: {len(bad)}")
    for line in bad[:40]:
        print("  " + line)
    if bad or axioms or proc.returncode != 0 or tcb_problems:
        print("AXIOM/TCB AUDIT FAILED")
        return 1
    print("AXIOM AUDIT CLEAN: allowlist only (propext, Quot.sound), no sorryAx, "
          "no Classical.choice, no Lean.* trust axioms")
    print("TCB ISOLATION CLEAN: root `prf/*.lean` is specification-only and "
          "self-contained; `prf/Proofs/` holds nothing reachable from "
          "Theorems.lean signatures")
    return 0


if __name__ == "__main__":
    sys.exit(main())
