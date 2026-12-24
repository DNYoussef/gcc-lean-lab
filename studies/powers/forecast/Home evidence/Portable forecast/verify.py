"""Check this exact public reader in a clean, relocated folder with CPython 3.10.21."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from urllib.parse import unquote

HERE = Path(__file__).resolve().parent
MANIFEST = HERE / "Files.csv"
MANIFEST_SHA = "3e98373cc19baf7c7a6340d75b76a88ae3ecfff0d9244dc9b77a7618e738377a"
U = "New equations/Unseen coefficients/"
H = "Home evidence/Shifted inputs/check.py"
COMMANDS = [
    (U + "predict.py", "BEFORE_SCORES_OK 192"),
    (U + "solve.py", "ALL_PRICES_CHECKED 192 105341 1101482"),
    ("New equations/Unseen cost/prices.py", "COST_OK 192"),
    ("New equations/Unseen cost/check.py", "UNSEEN_COST_OK 384"),
    ("New equations/Unseen reference/oracle.py", "UNSEEN_REFERENCE_OK"),
    ("New equations/Unseen reference/check_trials.py", "ALL_EMITTED_STATUSES_CERTIFIED"),
    ("New equations/Unseen failures/check.py", "PASS 7 distinct settings, 12 bills"),
    ("New equations/All proposals/report.py", "ALL_PROPOSALS_OK 544"),
    ("New equations/Domain failures/check.py", "ALL_EMPTY_CAUSES_VERIFIED"),
    ("New equations/Leading transfer proof/check.py", "LOCAL_POLYNOMIALS_OK"),
    (H, "SHIFT_OK 896"),
]


def need(test, message):
    if not test:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def matches(root, rows):
    for row in rows:
        p = root / row["path"]
        need(p.is_file() and p.stat().st_size == int(row["bytes"]) and
             digest(p) == row["sha256"], "manifest mismatch: " + row["path"])


def command(root, script):
    return subprocess.run([sys.executable, "-I", "-S", "-B", str(root / script)],
                          cwd=root.parent, capture_output=True, text=True, timeout=900)


def documents(root, entries):
    links = 0
    for relative in entries:
        if not relative.endswith(".md"):
            continue
        source = root / relative
        for target in re.findall(r"\]\(([^)]+)\)", source.read_text("ascii")):
            target = unquote(target.split("#")[0])
            if target:
                wanted = (source.parent / target).resolve().relative_to(root)
                need(wanted.as_posix() in entries, "omitted document target: " + target)
                links += 1
    worksheet = root / "New equations/Unseen worksheets/Worksheet.md"
    comparison = worksheet.with_name("Comparison.md").read_text("ascii")
    for artifact in (worksheet, root / (U + "Predictions.json")):
        need(re.search(re.escape(artifact.name) + r"\s+" + digest(artifact), comparison),
             "worksheet receipt: " + artifact.name)
    print("LINKS_RESOLVED", links, "WORKSHEET_RECEIPTS_MATCHED", 2, flush=True)
    # Independently transcribed from the four worked sections in Worksheet.md.
    expected = {
        "U001": {(21, 2, 637, 184), (25, 17, 1009, 253)},
        "U065": {(45, 3, 393, 127)},
        "U129": {(67, 2, 637, 184), (65, 14, 877, 226)},
        "U192": {(77, 14, 1165, 292), (75, 59, 2857, 631)},
    }
    forecasts = json.loads((root / (U + "Predictions.json")).read_bytes())
    fields = ("chart", "steps", "literal", "reduced")
    picked = {}
    for line in worksheet.read_text("ascii").splitlines():
        if line.startswith("| U"):
            task, _, _, *nums = [v.strip() for v in line.strip("|").split("|")]
            picked[task] = tuple(map(int, nums))
    need(set(picked) == set(expected), "worksheet cases")
    for task, candidates in expected.items():
        actual = forecasts[task]
        need({tuple(p[f] for f in fields) for p in actual["candidates"]} == candidates,
             "worksheet worked candidates: " + task)
        for bill in ("literal", "reduced"):
            need(tuple(actual[bill][f] for f in fields) == picked[task], "worksheet pick: " + task)
    print("WORKSHEET_COMPARED 7 candidates 8 bill choices", flush=True)


def controls(root, rows):
    expected = "Home evidence/All steps lookup/Choices.csv"
    choices = root / expected
    hidden = choices.with_suffix(".absent")
    choices.rename(hidden)
    try:
        result = command(root, H)
        need(result.returncode != 0 and "FileNotFoundError" in result.stderr and
             "Choices.csv" in result.stderr, "missing sibling did not fail as intended")
        print("MISSING_SIBLING_REJECTED", expected, flush=True)
    finally:
        hidden.rename(choices)
    solver = root / (U + "solve.py")
    data = solver.read_bytes()
    try:
        solver.write_bytes(data + b"\n# portable integrity control\n")
        try:
            matches(root, rows)
        except ValueError as exc:
            need(str(exc) == "manifest mismatch: " + U + "solve.py", str(exc))
        else:
            raise ValueError("accepted altered post-freeze solver")
        print("ALTERED_POSTFREEZE_SOLVER_REJECTED", flush=True)
    finally:
        solver.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=HERE.parents[1],
                        help="folder containing New equations and Home evidence")
    root = parser.parse_args().source.resolve()
    need(sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 10, 21),
         "Use the reference CPython 3.10.21")
    need(digest(MANIFEST) == MANIFEST_SHA, "wrong manifest bytes")
    with MANIFEST.open(encoding="ascii", newline="") as f:
        rows = list(csv.DictReader(f))
    entries = {r["path"] for r in rows}
    need(len(rows) == len(entries) == 45, "manifest count or duplicates")
    matches(root, rows)
    print("SOURCE_MATCHES", len(entries), flush=True)
    with tempfile.TemporaryDirectory(prefix="forecast-check-", dir=HERE) as tmp:
        stage = Path(tmp).resolve() / "Renamed forecast package"
        for relative in sorted(entries):
            destination = stage / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / relative, destination)
        matches(stage, rows)
        controls(stage, rows)
        documents(stage, entries)
        for script, marker in COMMANDS:
            result = command(stage, script)
            success = [s for s in result.stdout.splitlines() if s.startswith(marker)]
            need(result.returncode == 0 and len(success) == 1,
                 script + " failed: " + result.stderr[-1400:] + result.stdout[-300:])
            print(script, "=>", success[0], flush=True)
        matches(stage, rows)
        need({p.relative_to(stage).as_posix() for p in stage.rglob("*") if p.is_file()} == entries,
             "unexpected generated file in the relocated reader")
    print("PORTABLE_FORECAST_OK 45 files 11 replays 2 failing controls", flush=True)


if __name__ == "__main__":
    main()
