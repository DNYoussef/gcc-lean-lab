"""Replay the frozen eight-star timing experiment in MULTISTAR.md."""
import argparse
import csv
import json
from fractions import Fraction
from math import ceil, sqrt
from pathlib import Path

import numpy as np
from astropy.io import fits

if __package__:
    from .replay import file_list, verified
else:
    from replay import file_list, verified

ROOT = Path(__file__).parent
ARCHIVE = "https://archive.stsci.edu/missions/kepler/lightcurves/"
CADENCE = 58.85 / 60
BUDGETS = (2, 4, 8, 16, 32, 64)
METHODS = ("geometry", "edge", "quarter", "random")


def schedules(star, epoch):
    half = 30 * float(star["koi_duration"])
    r, b = float(star["koi_ror"]), float(star["koi_impact"])
    inner = sqrt(max(0, ((1-r)**2-b*b) / ((1+r)**2-b*b)))
    grid = np.arange(1, int(half/CADENCE)+1)*CADENCE
    if len(grid) < max(BUDGETS)//2:
        raise ValueError("insufficient grid for largest budget")
    orders = [np.argsort(abs(grid - fraction*half), kind="stable")
              for fraction in ((1+inner)/2, 0.9, 0.5)]
    rng = np.random.Generator(np.random.PCG64([20261220, int(star["kepid"]), epoch % 2**32]))
    orders.append(rng.permutation(len(grid)))
    return grid, np.array(orders)[:, :max(BUDGETS)//2]


def differences(t, flux, good, grid, span):
    """Pair flux differences after shifting the clock by -1 or +1 minute."""
    shifted = np.array([-1., 1.])[:, None, None]
    requested = np.stack([-grid, grid])[None, :, :] - shifted
    if not len(t):
        t, flux, good = np.array([np.inf]), np.zeros(1), np.zeros(1, dtype=bool)
    right = t.searchsorted(requested)
    before = (right - 1).clip(0, len(t)-1)
    after = right.clip(0, len(t)-1)
    idx = np.where(abs(t[before]-requested) <= abs(t[after]-requested), before, after)
    # Use one representation for each boundary. Subtracting two
    # independently rounded centers could admit the same row twice.
    bins = np.rint(np.stack([-grid, grid])/CADENCE)
    lower = (bins - 0.5)*CADENCE - shifted
    upper = (bins + 0.5)*CADENCE - shifted
    present = (t[idx] >= lower) & (t[idx] < upper)
    outside = (requested < span[0]) | (requested >= span[1])
    losses = np.stack([~present & outside, ~present & ~outside, present & ~good[idx]], axis=1)
    valid = (present & good[idx]).all(axis=1)
    # Bins begin at half a cadence from the midpoint and cannot overlap.
    diff = np.full(valid.shape, np.nan)
    diff[valid] = flux[idx[:, 1][valid]] - flux[idx[:, 0][valid]]
    return diff, losses.sum(axis=2)


def event_scores(diff, orders):
    # Shape is direction, method, budget. Later-brighter votes earlier.
    chosen = diff[:, orders]
    counts = np.isfinite(chosen).cumsum(axis=2)
    sums = np.nancumsum(chosen, axis=2)
    k = np.array(BUDGETS)//2
    scores = (1 + np.sign(sums[:, :, k-1]) * np.array([1, -1])[:, None, None])/2
    scores[:, (2*counts[:, :, k-1] < k).any(axis=0)] = np.nan
    return scores


def read_file(path, star, events):
    with fits.open(path, memmap=False) as h:
        head, tab = h[0].header, h[1].header
        if (head["KEPLERID"], head["DATA_REL"], tab["TIMESYS"],
            tab["BJDREFI"]+tab["BJDREFF"]) != (int(star["kepid"]), 25, "TDB", 2454833):
            raise ValueError(f"unexpected Kepler header in {path}")
        data = h[1].data
        t = data["TIME"]
        idx = np.flatnonzero(np.isfinite(t))
        idx = idx[np.argsort(t[idx], kind="stable")]
        t = t[idx]
        f = data["SAP_FLUX"][idx].astype(float)
        good = (data["SAP_QUALITY"][idx] == 0) & np.isfinite(f) & (f > 0)
        zero, period = float(star["koi_time0bk"]), float(star["koi_period"])
        start, end = tab["TSTART"], tab["TSTOP"]
        for epoch in range(ceil((start-zero)/period), ceil((end-zero)/period)):
            if epoch in events:
                raise ValueError(f"duplicate epoch {epoch} in {path}")
            mid = zero + epoch*period
            grid, orders = schedules(star, epoch)
            pad = (grid[-1]+2)/1440
            lo, hi = t.searchsorted([mid-pad, mid+pad])
            span = ((start-mid)*1440, (end-mid)*1440)
            diff, losses = differences((t[lo:hi]-mid)*1440, f[lo:hi], good[lo:hi], grid, span)
            missed = losses.sum(axis=0)[:, orders].cumsum(axis=2)[:, :, np.array(BUDGETS)//2-1]
            events[epoch] = event_scores(diff, orders), missed
        return len(data)


def read_archive(folder, fetch):
    with (ROOT/"stars.csv").open(encoding="ascii") as stream:
        catalog = list(csv.DictReader(stream))
    stars = {r["kepid"].zfill(9): r for r in catalog}
    if len(catalog) != 8 or len(stars) != 8 or len({r["kepler_name"] for r in catalog}) != 8:
        raise ValueError("expected eight distinct star IDs and names in catalog")
    expected = (ROOT/"files.txt").read_text("ascii").splitlines()
    manifest = file_list(ROOT/"multistar.sha256", 255)
    if [name for _, name in manifest] != expected or {x[4:13] for x in expected} != stars.keys():
        raise ValueError("archive list differs from frozen file list")
    if fetch:
        folder.mkdir(parents=True, exist_ok=True)
    events = {k: {} for k in stars}
    rows = 0
    for digest, name in manifest:
        k = name[4:13]
        base = f"{ARCHIVE}{k[:4]}/{k}/"
        path = verified(folder/name, digest, fetch, base)
        rows += read_file(path, stars[k], events[k])
    return rows, {stars[k]["kepler_name"]: group for k, group in events.items()}

def summarize(events):
    curves, trials = [], []
    for star, by_epoch in events.items():
        epochs = sorted(by_epoch)
        cut = len(epochs)//2
        if not cut:
            raise ValueError(f"missing split for {star}")
        for split, part in (("early", epochs[:cut]), ("late", epochs[cut:])):
            data = np.stack([by_epoch[e][0] for e in part])
            missed = np.stack([by_epoch[e][1] for e in part]).sum(axis=0)
            for j, n in enumerate(BUDGETS):
                values = data[:, :, :, j]
                common = np.isfinite(values).all(axis=(1, 2))
                for e, block in zip(part, values):
                    trials.append(dict(star=star, split=split, epoch=e, readings=n,
                        **{m+"_"+side: float(x) if np.isfinite(x) else ""
                           for side, scores in zip(("early", "late"), block)
                           for m, x in zip(METHODS, scores)}))
                for i, method in enumerate(METHODS):
                    pair = values[:, :, i]
                    valid = pair[np.isfinite(pair).all(axis=1)]
                    hits = valid.sum(axis=0)/2
                    curves.append(dict(star=star, split=split, readings=n, method=method,
                        boundary=int(missed[0, i, j]), gap=int(missed[1, i, j]),
                        invalid=int(missed[2, i, j]), attempts=len(part), scheduled=2*n*len(part), covered=len(valid),
                        earlier_hits=float(2*hits[0]), later_hits=float(2*hits[1]),
                        coverage=len(valid)/len(part),
                        accuracy=float(valid.mean()) if len(valid) else None,
                        credit_per_attempt=float(hits.sum()/len(part)),
                        common=int(common.sum()),
                        common_accuracy=float(pair[common].mean()) if common.any() else None))
    return curves, trials


def constant(curves):
    attempts = sum(x["attempts"] for x in curves
                   if x["method"] == METHODS[0] and x["readings"] == BUDGETS[0])
    return dict(scheduled=0, covered=attempts, attempts=attempts, coverage=1,
                earlier_hits=attempts, later_hits=0, accuracy=.5, pass_target=False)


def evaluate(group):
    coverage = sum(Fraction(x["covered"], x["attempts"]) for x in group)/len(group)
    accuracy = None
    if all(x["covered"] for x in group):
        accuracy = sum(Fraction(x["earlier_hits"]+x["later_hits"])/(2*x["covered"])
                       for x in group)/len(group)
    passed = (min(x["covered"] for x in group) >= 30 and coverage >= Fraction(4, 5)
              and accuracy is not None and accuracy >= Fraction(19, 20))
    return dict(pass_target=passed, accuracy=None if accuracy is None else float(accuracy),
                coverage=float(coverage), scheduled=sum(x["scheduled"] for x in group))


def choose(curves):
    selections, pooled = {}, {}
    names = list(dict.fromkeys(x["star"] for x in curves))
    for name in names + ["shared"]:
        selections[name] = {}
        for method in METHODS:
            candidates = [x for x in curves if x["method"] == method and
                          (name == "shared" or x["star"] == name)]
            grid = {n: {s: evaluate([x for x in candidates if x["readings"] == n
                                     and x["split"] == s]) for s in ("early", "late")}
                    for n in BUDGETS}
            if name == "shared":
                pooled[method] = grid
            budget = next((n for n in BUDGETS if grid[n]["early"]["pass_target"]), None)
            selections[name][method] = dict(readings=budget,
                confirmed=budget is not None and grid[budget]["late"]["pass_target"],
                scores=grid.get(budget))
    return selections, pooled


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="raw Kepler short cadence files")
    parser.add_argument("output", type=Path, help="new directory for CSV and JSON results")
    parser.add_argument("--fetch", action="store_true", help="download missing files from MAST")
    args = parser.parse_args()
    try:
        if args.output.exists():
            raise ValueError("output directory already exists")
        rows, events = read_archive(args.folder, args.fetch)
        curves, trials = summarize(events)
        selected, pooled = choose(curves)
        args.output.mkdir(parents=True)
        for name, table in (("curves", curves), ("trials", trials)):
            with (args.output/(name+".csv")).open("x", newline="", encoding="ascii") as stream:
                writer = csv.DictWriter(stream, fieldnames=table[0], lineterminator="\n")
                writer.writeheader()
                writer.writerows(table)
        result = dict(archive_rows=rows, transits=sum(map(len, events.values())),
                      constant=constant(curves), selected=selected, shared_curves=pooled)
        (args.output/"selection.json").write_text(json.dumps(result, indent=2)+"\n", "ascii")
        print(json.dumps(selected["shared"], indent=2))
    except (OSError, ValueError, KeyError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
