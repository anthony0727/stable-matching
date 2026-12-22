"""Offline regression suite: run with Python 3.13 and Node.js 22 on PATH."""

import difflib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SECOND = ROOT / "preprints/The-second-opening-December-22-2026"
BUDGET = ROOT / "preprints/One-hidden-comparison-December-22-2026"
PYTHON = [sys.executable, "-B"]


def check_output(folder: Path) -> None:
    """Run each manuscript's own checker in isolation, without rewriting its output."""
    expected = (folder / "results.txt").read_text(encoding="utf-8").splitlines()
    if folder == BUDGET:
        # The first line records the interpreter used for the published run.
        if not expected[0].startswith("Python "):
            raise ValueError("Missing interpreter version in the budget results")
        expected[0] = "Python " + sys.version.split()[0]
    print(f"Checking {folder.relative_to(ROOT) / 'check.py'}", flush=True)
    output = subprocess.check_output([*PYTHON, "check.py"], cwd=folder, text=True)
    actual = output.splitlines()
    if actual != expected:
        diff = difflib.unified_diff(expected, actual, "results.txt", "check.py output", lineterm="")
        raise SystemExit("\n".join(diff))
    print("PASS: matches results.txt", flush=True)


def main() -> None:
    if not __debug__:
        raise SystemExit("Verification requires assertions: disable -O and PYTHONOPTIMIZE.")
    for folder in (ROOT, SECOND, BUDGET):
        check_output(folder)

    # The public command line must reproduce the downloadable four-couple example.
    example = subprocess.check_output([*PYTHON, "one_edge.py", "-n", "4", "--json"], cwd=ROOT)
    assert json.loads(example) == json.loads((ROOT / "examples/four.json").read_bytes())

    # The enumerator imports the first paper's independent DA and scoring routines.
    subprocess.run(
        [*PYTHON, "enumerate_full.py"],
        cwd=BUDGET,
        env={**os.environ, "PYTHONPATH": str(ROOT)},
        check=True,
    )
    for script in sorted((ROOT / "docs").glob("*.js")):
        subprocess.run(["node", "--check", script], check=True)
    subprocess.run([*PYTHON, "check_visuals.py"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
