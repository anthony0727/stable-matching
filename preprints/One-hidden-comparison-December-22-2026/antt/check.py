"""Check the file and require rejection of three deliberately false strengthenings."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
lib = Path("src/Lib.antt")
source = (here / lib).read_text()

def run(folder, code, expected):
    (folder / lib).write_text(code)
    p = subprocess.run(
        [sys.argv[1], "check", "--no-cache", "-j", "1", "src"],
        cwd=folder, capture_output=True, text=True)
    log = p.stdout + p.stderr
    if p.returncode != expected or (expected and "1 rejected" not in log):
        raise RuntimeError(log)
    if not expected and "11 declaration(s) admitted, 0 rejected, 0 with holes" not in log:
        raise RuntimeError(log)

with TemporaryDirectory() as tmp:
    folder = Path(tmp)
    (folder / "src").mkdir()
    shutil.copy(here / "antt-project.json", folder)
    run(folder, source, 0)
    print("11 declarations checked, no holes, native nat")
    for name, old, new in [
        ("events", "2 * t + 1 ≤ m", "2 * t + 2 ≤ m"),
        ("ceiling", "n * n + 14", "n * n + 13"),
        ("separate", "→ join_at b r right n < join_at b r left n",
                     "→ join_at b r right n + 1 < join_at b r left n"),
    ]:
        if source.count(old) != 1:
            raise ValueError(name)
        run(folder, source.replace(old, new), 1)
        print("rejected false strengthening:", name)
