"""Check every emitted binary64 estimate against exact outward bounds. No solver."""
import argparse
import csv
import hashlib
import json
import math
import runpy
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPERIMENT = HERE.parent/"Unseen coefficients"
PREDICTIONS_SHA = "8a7326783402d7ba53561e70870951177205c771cc5b1f5a87c641152bb07cbc"
oracle = runpy.run_path(str(HERE/"oracle.py"))
require = oracle["require"]
PPM = oracle["PPM"]


def directed(q, ceiling):
    """Closest representable binary64 on the required side of an exact rational."""
    value = float(q)
    if (ceiling and F(value)<q) or (not ceiling and F(value)>q):
        value = math.nextafter(value, math.inf if ceiling else -math.inf)
    neighbor = math.nextafter(value, -math.inf if ceiling else math.inf)
    valid = F(neighbor)<q<=F(value) if ceiling else F(value)<=q<F(neighbor)
    require(valid, "directed binary64 rounding failed rational witness")
    return value


def band(lo, hi):
    low = directed((1-PPM)*hi, True)
    high = directed((1+PPM)*lo, False)
    # No binary64 can fall into either unresolved sliver around the boundary.
    require(low == directed((1-PPM)*lo, True), "unresolved binary64 lower boundary")
    require(high == directed((1+PPM)*hi, False), "unresolved binary64 upper boundary")
    return low,high


def passed(token, limits):
    if token == "":
        return False
    value = float.fromhex(token)
    require(math.isfinite(value) and value>0 and value.hex()==token, "malformed physical hex")
    return limits[0] <= value <= limits[1]


def check_row(row, limits):
    flags = tuple(passed(row[k],limits) for k in ("literal","reduced"))
    require(row["passed"] in ("0","1"), "malformed pass bit")
    require(all(flags) == (row["passed"]=="1"), f"incorrect joint status at {row['id']}/{row['chart']}/{row['steps']}")
    return flags


def controls():
    limits = band(F(1),F(1))
    require(passed(limits[0].hex(),limits) and passed(limits[1].hex(),limits), "closed band")
    for edge,direction in ((limits[0],-math.inf),(limits[1],math.inf)):
        require(not passed(math.nextafter(edge,direction).hex(),limits), "adjacent float passed")
    row = dict(id="control",chart="0",steps="1",literal=(1.0).hex(),reduced="",passed="1")
    try:
        check_row(row,limits)
    except ValueError as exc:
        require("incorrect joint status" in str(exc), "wrong status failure")
    else:
        raise ValueError("one good estimate was given joint credit")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--package",type=Path,default=EXPERIMENT)
    ap.add_argument("--trials",type=Path)
    ap.add_argument("--controls-only",action="store_true")
    a = ap.parse_args()
    controls()
    print("FLIPPED_BIT_AND_ADJACENT_FLOAT_CONTROLS_OK")
    if a.controls_only:
        return
    ref = oracle["certify"](a.package/"Inputs.csv")
    require(ref==(HERE/"Reference.csv").read_bytes(), "reference changed")
    reference = {r["id"]:band(F(r["lower"]),F(r["upper"])) for r in
                 csv.DictReader(ref.decode("ascii").splitlines())}
    data = (a.package/"Predictions.json").read_bytes()
    require(hashlib.sha256(data).hexdigest()==PREDICTIONS_SHA,"predictions changed")
    predictions = json.loads(data)
    require(set(predictions)==set(reference),"predictions/input task mismatch")
    proposed = {(task,c["chart"],c["steps"]) for task,item in predictions.items()
                for c in item["candidates"]}
    matched, tasks = set(), set()
    pair_counts = [0,0,0,0]
    invalid = [0,0]
    path = a.trials or a.package/"Trials.csv"
    with path.open(encoding="ascii",newline="") as f:
        rows = csv.DictReader(f)
        require(rows.fieldnames==["id","chart","steps","literal","reduced","passed"],"trial schema")
        for row in rows:
            task = row["id"]
            chart, steps = int(row["chart"]),int(row["steps"])
            require(0<=chart<100 and steps>=1 and task in reference, "invalid trial key")
            k = task,chart,steps
            l,r = check_row(row,reference[task])
            pair_counts[2*l+r] += 1
            invalid[0] += row["literal"]==""
            invalid[1] += row["reduced"]==""
            if k in proposed:
                matched.add(k)
            tasks.add(task)
    require(tasks==set(reference),"task missing from trials")
    require(matched==proposed,"frozen candidate missing from trials")
    print("TASKS",len(tasks),"ROWS",sum(pair_counts),"CANDIDATE_KEYS",len(matched))
    print("BOTH_FAIL REDUCED_ONLY LITERAL_ONLY BOTH_PASS",*pair_counts)
    print("EMPTY_LITERAL EMPTY_REDUCED",*invalid)
    h = hashlib.sha256()
    with path.open("rb") as src:
        for block in iter(lambda:src.read(2**20),b""):
            h.update(block)
    print("TRIALS_SHA256",h.hexdigest())
    print("ALL_EMITTED_STATUSES_CERTIFIED")


if __name__=="__main__":
    main()
