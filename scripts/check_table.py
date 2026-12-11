#!/usr/bin/env python3
"""Mechanical check of a candidate's faithfulness table against the Lean tree.

Engineering decision (R7 item 11): a row whose status token claims a Lean
artefact (Part A: MATCH, ENC-DONE; Part B: YES, YES+, CHECK) must cite only
Lean names that are declared in a git-tracked .lean file. This script lists
every row that cites a name with no declaration. It checks existence only,
not that the statement matches the clause (that is the reviewer's job).
Limitation: only lemma-style names (containing `_` or a prime) are checked;
constructors, structure fields and keywords such as `Val.bot` or `rfl` are
skipped, so a missing field-style name is not reported.

Usage: python scripts/check_table.py foundations/candidates/C-4.6.md
Exit status 1 if any cited name is missing.
"""
import re
import subprocess
import sys
from pathlib import Path

CLAIMING = {"MATCH", "ENC-DONE", "YES", "YES+", "CHECK"}
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque)\s+"
    r"([^\s:({\[]+)",
    re.M,
)
IDENT = re.compile(r"^[A-Za-z_][\w.'₀-₉′]*$")
NS = re.compile(r"^\s*namespace\s+(\S+)", re.M)


def declared_names(root: Path) -> set[str]:
    files = subprocess.run(
        ["git", "ls-files", "formal/lean/*.lean", "formal/lean/**/*.lean"],
        cwd=root, capture_output=True, text=True, check=True,
    ).stdout.split()
    names: set[str] = set()
    for f in files:
        text = (root / f).read_text(encoding="utf-8")
        # drop block and doc comments (keep line count), then line comments, so
        # prose such as "end without a crash" is not read as `end`
        text = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        stack: list[tuple[str, str]] = []  # (kind, name) for namespace/section
        for line in text.splitlines():
            if m := re.match(r"^\s*namespace\s+(\S+)", line):
                stack.append(("ns", m.group(1)))
                continue
            if m := re.match(r"^\s*(?:noncomputable\s+)?section\b\s*(\S*)", line):
                stack.append(("sec", m.group(1)))
                continue
            if m := re.match(r"^\s*end\b\s*(\S*)", line):
                if stack:
                    stack.pop()
                continue
            if m := DECL.match(line):
                prefix = [n for k, n in stack if k == "ns"]
                full = ".".join(prefix + [m.group(1)])
                parts = full.split(".")
                # register every suffix so `C45.inv_meta` and `inv_meta` both resolve
                for i in range(len(parts)):
                    names.add(".".join(parts[i:]))
        for m in NS.finditer(text):
            names.add(m.group(1))
    return names


def main() -> int:
    spec = Path(sys.argv[1])
    root = Path(__file__).resolve().parent.parent
    names = declared_names(root)
    missing_rows = 0
    rows = 0
    for lineno, line in enumerate(spec.read_text(encoding="utf-8").splitlines(), 1):
        if not line.startswith("| "):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        status = next((c for c in cells if c in CLAIMING), None)
        if status is None:
            continue
        rows += 1
        idx = cells.index(status)
        cited = []
        for c in cells[1:idx]:
            cited += re.findall(r"`([^`]+)`", c)
        missing = []
        for tok in cited:
            tok = tok.strip()
            if not IDENT.match(tok) or tok.endswith(".lean"):
                continue  # formula, file or prose fragment, not a lemma name
            last = tok.split(".")[-1]
            if "_" not in last and "'" not in last and "\u2032" not in last:
                continue  # constructor, field or keyword (`rfl`, `Val.bot`): not checked
            if tok not in names:
                missing.append(tok)
        if missing:
            missing_rows += 1
            print(f"{spec.name}:{lineno}: [{cells[0]}] {status}: missing {', '.join(missing)}")
    print(f"checked {rows} claiming rows; {missing_rows} cite undeclared names")
    return 1 if missing_rows else 0


if __name__ == "__main__":
    sys.exit(main())
