"""Audit Lean output and the four deliberate type errors. Run from formal/."""
from pathlib import Path
import re
import sys

def ensure(cond, explanation):
    if not cond:
        raise SystemExit(explanation)

def audit(log):
    expected = re.findall(r"^#print axioms (Erdos265\.\w+)$",
                          Path("ci/Axioms.lean").read_text(), re.M)
    found = re.findall(r"'(Erdos265\.\w+)'\s+depends on axioms:\s*\[([^\]]*)\]", log)
    ensure(len(expected) == 16 and [n for n, _ in found] == expected, "Unexpected theorem list")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for n, names in found:
        axioms = {s.strip() for s in names.split(",")}
        ensure(axioms <= allowed, f"Extra axiom in {n} {axioms - allowed}")
    ensure("sorryAx" not in log and "error" not in log, "Unexpected error in axiom log")
    print("Checked the axiom lists of all sixteen declarations.")

def negatives(log, code):
    ensure(code == 1, f"Unexpected Lean exit code {code}")
    expected = [n for n, line in enumerate(Path("ci/Negative.lean").read_text().splitlines(), 1)
                if line.endswith("-- REJECT")]
    hits = re.findall(r"^(?:.*/)?Negative\.lean:(\d+):\d+: error(?:\([^)]*\))?: Type mismatch", log, re.M)
    ensure(len(expected) == 4 and [int(n) for n in hits] == expected, "Missing a deliberate type mismatch")
    ensure(len(re.findall(r": error(?:\([^)]*\))?:", log)) == 4, "Unexpected additional error")
    print("Lean rejected all four modified statements at the expected lines.")

if __name__ == "__main__":
    audit(Path(sys.argv[1]).read_text())
    negatives(Path(sys.argv[2]).read_text(), int(sys.argv[3]))
