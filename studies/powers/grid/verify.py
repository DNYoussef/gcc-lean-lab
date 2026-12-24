"""Rebuild the finite V menu with one worker. No optimizer or saved trials."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import argparse
import csv
import gzip
import math
import sys

HERE = Path(__file__).resolve().parent
MANIFEST = "fea9ee059dfb182dc797ad00c51bf08ab306420a40ea61e3a71ac4645280f389"
COLUMNS = "id index chart steps invalid literal reduced literal_ops reduced_ops literal_rhs reduced_rhs literal_size reduced_size joint"
CASES = "id bill loss valid invalid dominated settings alone tied triples"
FRONTS = "id bill loss index chart steps work size error_rank multiplicity raw_error literal reduced"
IDS = [f"V{i:03}" for i in range(1, 97)]


def need(ok, label):
    if not ok:
        raise ValueError(label)


def check(got, expected, label):
    need(got == expected, f"{label}: got {got}, expected {expected}")


def reject(got, expected, name):
    try:
        check(got, expected, name)
    except ValueError:
        return
    raise RuntimeError(name + " control did not fail")


def file_hash(path):
    h = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()


def row(*fields):
    return (",".join(map(str, fields)) + "\n").encode("ascii")


def inputs(root):
    raw = (HERE / "Pins.sha256").read_bytes()
    check(sha256(raw).hexdigest(), MANIFEST, "manifest")
    pins = {p: h for h, p in (line.split("  ") for line in raw.decode("ascii").splitlines())}
    for rel, expected in pins.items():
        if "/" in rel:
            check(file_hash(root / rel), expected, rel)
    lib = root / "forecast/New equations/Unseen coefficients"
    sys.path.insert(0, str(lib))
    import solve
    for name in ("solve", "predict", "recipe", "audit", "score", "replay"):
        check(Path(sys.modules[name].__file__).resolve(), lib / (name + ".py"), name)
    def load(rel):
        with (root / "clocks" / rel).open(encoding="ascii", newline="") as stream:
            data = list(csv.DictReader(stream))
        check([r["id"] for r in data], IDS, rel)
        return data
    return pins, solve, load("More clocks/Inputs.csv"), load("Second reference/Reference.csv")


def evaluate(task, solver):
    pars = tuple(F(task[k]) for k in "kmn")
    d = {k: float(F(task[k])) for k in ("k", "m", "n", "a", "b", "y0")}
    for t, s in solver.AXES:
        p, q = solver.score.POWERS[t], solver.score.POWERS[s]
        inv = None if s == "log" else float(1 / F(s))
        body, timed = solver.compile_body(*pars, t, s)
        for n in range(1, 129):
            x, calls = solver.score.evaluate(d, t, s, n)
            y = solver.replay.reduced(d, p, q, inv, n, body, timed)
            need(calls == 2*n and x is not None and y is not None, "unexpected failed solve")
            costs = solver.audit.costs(*pars, (t, s, n))
            (w, a), (v, b) = costs["literal"], costs["autonomous_package"]
            yield x, y, w, v, a, b


def archived(stream, name):
    for i in range(12800):
        fields = next(stream)
        c, j = divmod(i, 128)
        check(fields[:5], [name, str(i), str(c), str(j+1), "0"], "ledger identity")
        check(fields[9:11], [str(2*(j+1))]*2, "ledger calls")
        yield (float(fields[5]), float(fields[6]), int(fields[7]), int(fields[8]),
               int(fields[11]), int(fields[12]))


def errors(pairs, unit, target):
    center = unit * target.numerator
    distance, side = [], []
    for x, y in pairs:
        u, v = x * target.denominator - center, y * target.denominator - center
        z = u if abs(u) >= abs(v) else v
        side.append((x if abs(u) >= abs(v) else y, z >= 0))
        distance.append(1000000 * abs(z))
    rank = {d: i for i, d in enumerate(sorted(set(distance) | {center}))}
    return [rank[d] for d in distance], rank[center], side, distance, 1000000 * center


def front(points):
    # Sort by error, work, size. A processed vector with no greater work
    # and no greater size dominates. All aliases of a retained vector count.
    best, kept = {}, {}
    for i in sorted(range(len(points)), key=points.__getitem__):
        key = points[i]
        e, w, s = key
        if key in kept or all(k > s or v > w for k, v in best.items()):
            kept[key] = kept.get(key, 0) + 1
            best[s] = w
    return {i: kept[key] for i, key in enumerate(points) if key in kept}


def controls():
    got = front([(0, 1, 2), (0, 1, 2), (1, 1, 2), (1, 1, 1), (2, 2, 2)])
    check(got, {0: 2, 1: 2, 3: 1}, "tie or dominance")
    reject({0: 1, 3: 1}, got, "dropped alias")
    reject(sha256(row(1.0, 2.0)).digest(), sha256(row(1.0, 2.0000000000000004)).digest(), "one ulp")
    reject(sha256((HERE / "Pins.sha256").read_bytes() + b"x").hexdigest(), MANIFEST, "pin")
    print("GRID_REJECTED_PIN_ENDPOINT_AND_TIE", flush=True)


def process(name, data, ref, bounds, output, totals):
    check(len(data), 12800, name)
    need(all(math.isfinite(z) and z > 0 for d in data for z in d[:2]), "bad endpoint")
    ratios = [(x.as_integer_ratio(), y.as_integer_ratio()) for x, y, *_ in data]
    unit = max(den for pair in ratios for _, den in pair)
    scaled = [(a*(unit//b), c*(unit//d)) for (a, b), (c, d) in ratios]
    lo, hi = F(bounds["lower"]), F(bounds["upper"])
    need(lo <= ref <= hi, "reference outside physical bounds")
    ranks, cut, side, dist, den = errors(scaled, unit, ref)
    for bound in (lo, hi):
        need(errors(scaled, unit, bound)[:3] == (ranks, cut, side), "unstable error order")
    for i, (x, y, w, v, a, b) in enumerate(data):
        c, j = divmod(i, 128)
        n = j + 1
        passed = int(ranks[i] <= cut)
        output["Common.csv"].update(row(name, i, c, n, 0, x, y, w, v, 2*n, 2*n, a, b, passed))
        totals["pass"] += passed
    for col, bill in enumerate(("literal", "reduced")):
        for loss in ("raw", "floor"):
            points = [(r if loss == "raw" else max(r, cut), d[col+2], d[col+4])
                      for r, d in zip(ranks, data, strict=True)]
            members = front(points)
            count = len(members)
            alone = sum(m == 1 for m in members.values())
            unique = len({points[i] for i in members})
            totals[bill, loss] += count
            output["Cases.csv"].update(row(name, bill, loss, len(data), 0, len(data)-count,
                                           count, alone, count-alone, unique))
            for i, copies in members.items():
                e, work, size = points[i]
                output["Frontiers.csv"].update(row(name, bill, loss, i, i//128, i%128+1,
                    work, size, e, copies, float(F(dist[i], den)), *data[i][:2]))


def run(args):
    need(sys.version_info[:3] == (3, 10, 21) and sys.implementation.name == "cpython",
         "use CPython 3.10.21")
    need(sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode,
         "run python -I -S -B verify.py")
    pins, solver, tasks, bounds = inputs(args.powers.resolve())
    controls()
    if args.check:
        print("GRID_INPUTS_OK", len(tasks), "trips")
        return
    expected = ("Common.csv", "Cases.csv", "Frontiers.csv")
    output = {path: sha256(row(*cols.split())) for path, cols in zip(expected, (COLUMNS, CASES, FRONTS))}
    totals = Counter()
    from contextlib import ExitStack
    with ExitStack() as stack:
        if args.archive:
            for path in ("Cells.csv.gz", "Cases.csv", "Frontiers.csv"):
                check(file_hash(args.archive / path), pins[path], path)
            f = stack.enter_context(gzip.open(args.archive / "Cells.csv.gz", "rt", encoding="ascii", newline=""))
            stream = csv.reader(f)
            check(next(stream), COLUMNS.split()+["source"], "archive columns")
        for num, (task, interval) in enumerate(zip(tasks, bounds, strict=True), 1):
            name = task["id"]
            data = list(archived(stream, name) if args.archive else evaluate(task, solver))
            process(name, data, solver.ref(task, 130), interval, output, totals)
            if num == 1 or num % 8 == 0:
                print("THROUGH", name, num*12800, flush=True)
        if args.archive:
            need(next(stream, None) is None, "extra ledger row")
    for path in expected:
        check(output[path].hexdigest(), pins[path], path)
        print("MATCH", path, pins[path])
    print("PASS_PPM", totals["pass"])
    for bill in ("literal", "reduced"):
        print(bill, "raw", totals[bill, "raw"], "floor", totals[bill, "floor"])
    print("GRID_ARCHIVE_OK" if args.archive else "GRID_REBUILD_OK", len(tasks)*12800, "pairs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--powers", type=Path, default=HERE.parent)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--archive", type=Path, metavar="FRONTIER_DIRECTORY")
    run(parser.parse_args())
