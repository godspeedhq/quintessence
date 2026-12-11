#!/usr/bin/env python3
"""Mechanical check of a candidate's faithfulness table against the Lean tree.

Engineering decision (R7 item 11, hardened after R8 section 6): a row whose
status token claims a Lean artefact (Part A: MATCH, ENC-DONE; Part B: YES,
YES+, CHECK) must

  1. cite only Lean names that are declared in a git-tracked .lean file
     (theorems, definitions, inductive constructors and structure fields), and
  2. cite at least one such name, unless the row is explicitly tagged
     `[by-def]` (a clause that holds by the shape of a definition, which the
     reviewer must then inspect by hand).

It also warns when an unqualified citation resolves to declarations in more
than one namespace (it might name a superseded model's lemma).

It checks existence only, not that a statement matches its clause; that
remains the reviewer's job.

Token handling: every backticked token in the cells before the status token
is checked once a trailing statement (`name : type`) is cut off. Tokens that
are not Lean identifiers (formulas, file names, prose) and a short list of
keywords and core types are skipped. A trailing `*` is a wildcard: at least
one declaration must start with the prefix.

Usage: python scripts/check_table.py foundations/candidates/C-4.8.md [--verbose]
(--verbose lists the ambiguous citations.)
Exit status 1 if any row fails rule 1 or 2.
"""
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

CLAIMING = {"MATCH", "ENC-DONE", "YES", "YES+", "CHECK"}
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque)\s+"
    r"([^\s:({\[]+)"
)
IDENT = re.compile(r"^[A-Za-z_][\w.'?!₀-₉′]*\*?$")
SKIP = {
    "rfl", "simp", "decide", "omega", "by", "match", "true", "false", "id", "fun",
    "intro", "exact", "cases", "induction", "trivial", "Prop", "Type", "Nat", "Int",
    "String", "List", "Option", "Bool", "none", "some", "and", "or", "not", "Iff",
    "Eq", "Prod", "Sum", "Unit", "propext", "Quot.sound", "Classical.choice",
    # Lean core library names (not declared in this repository)
    "min", "max", "List.mergeSort", "Nodup", "List.Nodup", "List.Perm",
}


def declared_names(root: Path) -> dict[str, set[str]]:
    """Map every dotted suffix of every declared name to its full names."""
    files = subprocess.run(
        ["git", "ls-files", "formal/lean/*.lean", "formal/lean/**/*.lean"],
        cwd=root, capture_output=True, text=True, check=True,
    ).stdout.split()
    index: dict[str, set[str]] = defaultdict(set)

    def register(full: str) -> None:
        parts = full.split(".")
        for i in range(len(parts)):
            index[".".join(parts[i:])].add(full)

    for f in files:
        text = (root / f).read_text(encoding="utf-8")
        # drop block/doc comments (keeping line count) and line comments, so
        # prose such as "end without a crash" is not read as `end`
        text = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        stack: list[tuple[str, str]] = []
        owner: str | None = None  # inductive/structure whose body we are in
        for line in text.splitlines():
            if owner and line[:1] in (" ", "\t", "|") and line.strip():
                body = line.strip()
                if m := re.match(r"^\|\s*([^\s:({\[]+)", body):
                    register(f"{owner}.{m.group(1)}")
                    continue
                if m := re.match(r"^(?:\(\s*)?([A-Za-z_][\w'?!₀-₉′]*(?:\s+[A-Za-z_][\w'?!₀-₉′]*)*)\s*:", body):
                    for fld in m.group(1).split():
                        register(f"{owner}.{fld}")
                    continue
                if m := re.match(r"^([A-Za-z_][\w'?!₀-₉′]*)\s*::", body):
                    register(f"{owner}.{m.group(1)}")
                    continue
            elif line.strip():
                owner = None
            if m := re.match(r"^\s*namespace\s+(\S+)", line):
                stack.append(("ns", m.group(1)))
                continue
            if re.match(r"^\s*(?:noncomputable\s+)?section\b", line):
                stack.append(("sec", ""))
                continue
            if re.match(r"^\s*end\b", line):
                if stack:
                    stack.pop()
                continue
            if m := DECL.match(line):
                prefix = [n for k, n in stack if k == "ns" for n in [n]]
                full = ".".join(prefix + [m.group(2)])
                register(full)
                if m.group(1) in ("inductive", "structure", "class"):
                    owner = full
                    # one-line constructors: `inductive T | a | b`
                    for c in re.findall(r"\|\s*([^\s|:({\[]+)", line):
                        register(f"{full}.{c}")
        for m in re.finditer(r"^\s*namespace\s+(\S+)", text, re.M):
            register(m.group(1))
    return index


def split_cells(line: str) -> list[str]:
    body = line.strip().strip("|")
    return [c.strip().replace("\\|", "|") for c in re.split(r"(?<!\\)\|", body)]


def main() -> int:
    spec = Path(sys.argv[1])
    root = Path(__file__).resolve().parent.parent
    index = declared_names(root)
    bad_rows = rows = vacuous = 0
    ambiguous: list[str] = []
    for lineno, line in enumerate(spec.read_text(encoding="utf-8").splitlines(), 1):
        if not line.startswith("| "):
            continue
        cells = split_cells(line)
        status = next((c for c in cells if c in CLAIMING), None)
        if status is None:
            continue
        rows += 1
        idx = cells.index(status)
        cited: list[str] = []
        for c in cells[1:idx]:
            cited += re.findall(r"`([^`]+)`", c)
        missing, found = [], 0
        for tok in cited:
            tok = re.split(r"\s+:\s", tok.strip(), maxsplit=1)[0].strip()
            if not IDENT.match(tok) or tok.endswith(".lean") or tok in SKIP:
                continue
            if tok.endswith("*"):
                pre = tok[:-1]
                if any(k.startswith(pre) for k in index):
                    found += 1
                else:
                    missing.append(tok)
                continue
            if tok in index:
                found += 1
                fulls = index[tok]
                if "." not in tok and len({f.rsplit(".", 1)[0] for f in fulls}) > 1:
                    ambiguous.append(f"{spec.name}:{lineno}: [{cells[0]}] `{tok}` -> {len(fulls)} declarations")
            else:
                missing.append(tok)
        problems = []
        if missing:
            problems.append("missing " + ", ".join(missing))
        if found == 0 and not missing and "[by-def]" not in line:
            problems.append("cites no Lean declaration (tag `[by-def]` if it holds by definition)")
            vacuous += 1
        if problems:
            bad_rows += 1
            print(f"{spec.name}:{lineno}: [{cells[0]}] {status}: " + "; ".join(problems))
    if "--verbose" in sys.argv:
        for a in ambiguous:
            print("warning: ambiguous " + a)
    print(f"checked {rows} claiming rows; {bad_rows} fail ({vacuous} vacuous); "
          f"{len(ambiguous)} ambiguous citations (warnings)")
    return 1 if bad_rows else 0


if __name__ == "__main__":
    sys.exit(main())
