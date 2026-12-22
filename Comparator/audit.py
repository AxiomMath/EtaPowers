"""Check the transitive axioms of the Solution.Basic targets, using Lean's #print axioms."""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    config = json.loads((ROOT / "Comparator/comparator.json").read_text())
    names = config["theorem_names"]
    if not names or len(set(names)) != len(names) or not all(
        re.fullmatch(r"PartitionParityEtaPowers\.Challenge\.\w+", n, re.ASCII) for n in names
    ):
        sys.exit("Expected distinct, fully qualified solution theorem names")
    source = "import Solution.Basic\n" + "".join(f"#print axioms {n}\n" for n in names)
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=source, text=True,
        stdout=subprocess.PIPE,
    )
    print(result.stdout, end="")
    result.check_returncode()
    reports = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        result.stdout,
    )
    if sorted(n for n, _ in reports) != sorted(names):
        sys.exit("Did not receive exactly one axiom report per solution target")
    for name, report in reports:
        axioms = {a.strip() for a in report.split(",") if a.strip()}
        if unexpected := axioms - ALLOWED:
            sys.exit(f"{name} depends on unexpected axioms: {sorted(unexpected)}")


if __name__ == "__main__":
    main()
