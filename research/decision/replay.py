"""Replay two published central time forecasts for TrES-2b on Kepler DR25."""
import argparse
import csv
import hashlib
import json
import os
import re
from tempfile import TemporaryDirectory
import time
from pathlib import Path
from urllib.request import urlopen

import numpy as np
from astropy.coordinates import get_body_barycentric
from astropy.io import fits
from astropy.time import Time
from astropy.utils import iers

if __package__:
    from .decide import analyze
else:
    from decide import analyze

ARCHIVE = "https://archive.stsci.edu/missions/kepler/lightcurves/0114/011446443/"
OFFSETS = np.r_[34.71, 27.6, 1:121]
SHIFTS = np.arange(-30, 30.25, 0.25)
ARMS = ("planned", "quarter_duration", "uniform55", "uniform120")


def verified(path, digest, fetch, base=ARCHIVE):
    if fetch and not path.exists():
        for attempt in range(4):
            try:
                with urlopen(base + path.name, timeout=60) as response:
                    raw = response.read(10_000_000)
                break
            except OSError:
                if attempt == 3:
                    raise
                time.sleep(2 ** attempt)
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"download checksum mismatch for {path}")
        # Link only a complete file. A concurrent creator wins without
        # being overwritten, and we still check the winning digest below.
        with TemporaryDirectory(dir=path.parent) as work:
            tmp = Path(work) / "download"
            tmp.write_bytes(raw)
            try:
                os.link(tmp, path)
            except FileExistsError:
                pass
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"checksum mismatch for {path}")
    return path


def file_list(path, expected):
    pairs = [line.split() for line in path.read_text("ascii").splitlines()]
    if (len(pairs) != expected or any(len(row) != 2 for row in pairs)
            or len({name for _, name in pairs}) != expected
            or any(not re.fullmatch(r"[0-9a-f]{64}", digest)
                   or not re.fullmatch(r"kplr[0-9]{9}-[0-9]{13}_slc[.]fits", name)
                   for digest, name in pairs)):
        raise ValueError(f"invalid file manifest {path}")
    return pairs


def forecasts(epochs):
    # Approximate HJD UTC -> BJD TDB. Sun displacement projected onto target.
    ra, dec = np.deg2rad([286.808471, 49.3164])
    direction = [np.cos(dec)*np.cos(ra), np.cos(dec)*np.sin(ra), np.sin(dec)]

    def convert(jd):
        t = Time(jd, format="jd", scale="utc")
        sun = get_body_barycentric("sun", t, ephemeris="builtin").xyz.to_value("au").T
        return t.tdb.jd + (sun @ direction) * (499.004783836 / 86400)

    with iers.conf.set_temp("auto_download", False):
        return convert(2453957.63492 + epochs*2.470614), convert(2453957.63479 + epochs*2.470621)


def votes(t, flux, good):
    # Select before applying the mask. Unavailable votes are NaN.
    if not t.size:
        return np.full(len(OFFSETS), np.nan)
    wanted = np.stack([-OFFSETS, OFFSETS])
    distance = abs(t[:, None, None] - wanted)
    distance[t >= 0, 0, :] = np.inf
    distance[t <= 0, 1, :] = np.inf
    indices = distance.argmin(axis=0)
    left, right = indices
    valid = ((distance.min(axis=0) <= 1.05) & good[indices]).all(axis=0) & (left != right)
    result = np.full(len(left), np.nan)
    result[valid] = np.sign(flux[right[valid]] - flux[left[valid]])
    return result


def reference(t, flux):
    return reference_choices(t, flux)[1]


def reference_choices(t, flux):
    """Return (original shift, tie-checked shift) from a single fit."""
    if len(t) < 90 or (t < -70).sum() < 10 or (t > 70).sum() < 10:
        return None, None
    centered = t - t.mean()

    def residual(x):
        slope = (x * centered).sum(axis=-1, keepdims=True) / (centered @ centered)
        return x - x.mean(axis=-1, keepdims=True) - slope * centered

    shape = np.clip((55.2 - abs(t - SHIFTS[:, None])) / 40.98, 0, 1)
    g = residual(shape)
    norm = (g*g).sum(axis=1)
    if norm.min() <= 0:
        return None, None
    # Improvement over the baseline-only fit after profiling nonnegative depth.
    scores = np.maximum(0, -(g * residual(flux)).sum(axis=1))**2 / norm
    i = scores.argmax()
    if i == 0 or i == len(scores)-1 or scores[i] <= 0:
        return None, None
    shift = float(SHIFTS[i])
    # An unresolved plateau must not turn into the first (earliest) shift.
    # This tolerance is numerical, not a statistical confidence interval.
    if np.count_nonzero(np.isclose(scores, scores[i], rtol=1e-12, atol=0)) != 1:
        return shift, None
    return shift, shift


def pools(v):
    return v[:1], v[1:2], v[2:57], v[2:]


def published(epoch):
    return 2453957.6354991 + epoch*2.4706133738


def stress(t, flux, good, magnitude):
    scores = []
    for direction in (-1, 1):
        moved = t + direction*magnitude
        mask = abs(moved) <= 120
        v = votes(moved[mask], flux[mask], good[mask])
        if any(np.isnan(pool).all() for pool in pools(v)):
            return None
        scores.append([(1 - direction*np.nanmean(pool))/2 for pool in pools(v)])
    return scores


def challenge(events):
    result = {}
    for magnitude in (0.25, 1, 2.5, 5):
        values = [x for window in events if (x := stress(*window, magnitude)) is not None]
        item = dict(matched=len(values))
        if values:
            for arm, (earlier, later) in zip(ARMS, np.mean(values, axis=0).T):
                item[arm] = [round(float(x), 8) for x in (earlier, later, (earlier+later)/2)]
        result[str(magnitude)] = item
    return result


def event(q, epoch, early, late, window):
    t, flux, even, good = window
    odd = ~even & good
    shift = reference(t[odd], flux[odd])
    gap = float((late - early)*1440)
    if not 0 < gap < 40.98:
        raise ValueError("forecasts crossed or left the ramp model")
    row = dict(quarter=q, epoch=int(epoch), gap_min=gap, limit_ppm=7000*gap/40.98,
               reference_rows=int(odd.sum()), shift_min=shift)
    v = votes(t[even], flux[even], good[even])
    for name, pool in zip(ARMS, pools(v)):
        valid = pool[np.isfinite(pool)]
        row[name+"_valid"] = len(valid)
        row[name+"_ties"] = int((valid == 0).sum())
        row[name] = None if not len(valid) or shift is None else float(
            (1 - valid.mean()*np.sign(shift))/2)
    row["matched"] = all(row[a] is not None for a in ARMS)
    return row


def replay(folder, fetch):
    manifest = file_list(Path(__file__).with_name("kepler.sha256"), 38)
    blocks, ranges = {}, {}
    rows = 0
    if fetch:
        folder.mkdir(parents=True, exist_ok=True)
    for digest, name in manifest:
        with fits.open(verified(folder/name, digest, fetch), memmap=False) as h:
            head, tab = h[0].header, h[1].header
            if (head["KEPLERID"], head["DATA_REL"], tab["TIMESYS"]) != (11446443, 25, "TDB"):
                raise ValueError(f"unexpected DR25 header in {name}")
            rows += tab["NAXIS2"]
            q = head["QUARTER"]
            if q < 2:
                continue
            zero = tab["BJDREFI"] + tab["BJDREFF"]
            ranges.setdefault(q, []).append((zero + tab["TSTART"], zero + tab["TSTOP"]))
            data = h[1].data
            t = data["TIME"] + zero
            f = data["SAP_FLUX"].astype(float)
            good = (data["SAP_QUALITY"] == 0) & np.isfinite(f) & (f > 0)
            blocks.setdefault(q, []).append((t, f, data["CADENCENO"] % 2 == 0, good))
    epochs = np.arange(390, 1051)
    early, late = forecasts(epochs)
    mids = (early + late)/2
    events, windows = [], []
    for q, parts in sorted(blocks.items()):
        cols = [np.concatenate(items) for items in zip(*parts)]
        order = np.argsort(cols[0])
        cols = [a[order] for a in cols]
        for e, a, b, m in zip(epochs, early, late, mids):
            if not any(start <= m <= stop for start, stop in ranges[q]):
                continue
            lo = cols[0].searchsorted(m - 120/1440)
            hi = cols[0].searchsorted(m + 120/1440, side="right")
            t, f, even, good = (x[lo:hi] for x in cols)
            events.append(event(q, e, a, b, ((t-m)*1440, f, even, good)))
            center = published(e)
            lo, hi = cols[0].searchsorted([center-126/1440, center+126/1440])
            t, f, even, good = (x[lo:hi] for x in cols)
            windows.append(((t[even]-center)*1440, f[even], good[even]))
    return rows, events, windows

def plan(limit, noise):
    # Units are ppm. At ideal times each reading has gap 2*limit.
    def setting(x):
        return dict(radius=noise, means=dict(early=x, late=-x))

    return analyze(dict(targets=dict(early="Raetz", late="Holman"),
        loss=dict(early=dict(early=0, late=10), late=dict(early=10, late=0)),
        tests=dict(slopes=dict(difference=[setting(limit), setting(-limit)]),
                   flat=dict(difference=[setting(0), setting(0)])),
        costs=dict(slopes=2, flat=2), observed=[]))


def summarize(events):
    ref = [x for x in events if x["shift_min"] is not None]
    common = [x for x in events if x["matched"]]

    def wins(group):
        return dict(earlier=sum(x["shift_min"] < 0 for x in group),
                    later=sum(x["shift_min"] > 0 for x in group),
                    tied=sum(x["shift_min"] == 0 for x in group))

    result = dict(attempted=len(events), reference=wins(ref), matched=len(common),
                  matched_wins=wins(common), odd_rows=sum(x["reference_rows"] for x in common))
    for name, size in zip(ARMS, [1, 1, 55, 120]):
        valid = sum(x[name+"_valid"] for x in events)
        result[name] = dict(valid_events=sum(x[name+"_valid"] > 0 for x in events),
            failed_choices=len(events)*size-valid,
            ties=sum(x[name+"_ties"] for x in events),
            agreement=round(sum(x[name] for x in common)/len(common), 8) if common else None)
    return result


def report(rows, events):
    limits = [x["limit_ppm"] for x in events]
    if not limits or len({x["epoch"] for x in events}) != len(events):
        raise ValueError("missing events or duplicate epochs")
    total = summarize(events)
    quarters = {str(q): summarize([x for x in events if x["quarter"] == q])
                for q in sorted({x["quarter"] for x in events})}
    # Only after scoring, compare the two forecasts with the later combined fit.
    ep = np.array([x["epoch"] for x in events])
    early, late = forecasts(ep)
    later_fit = published(ep)
    return dict(archive_rows=rows, total=total, quarters=quarters,
                epoch_range=[int(ep.min()), int(ep.max())],
                gap_minutes=[round(float(x*1440), 5) for x in (min(late-early), max(late-early))],
                ideal_limit_ppm=[round(min(limits), 3), round(max(limits), 3)],
                planned_at_500ppm=sum(plan(v, 500)["next"]["test"] == "slopes" for v in limits),
                later_paper_favors_earlier=int((later_fit < (early+late)/2).sum()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="directory for 38 MAST short cadence files")
    parser.add_argument("--fetch", action="store_true", help="download missing files from MAST")
    parser.add_argument("--events", type=Path, help="new per-event CSV file")
    args = parser.parse_args()
    try:
        rows, events, windows = replay(args.folder, args.fetch)
        result = report(rows, events)
        result["stress"] = challenge(windows)
        if args.events:
            with args.events.open("x", newline="", encoding="ascii") as stream:
                writer = csv.DictWriter(stream, fieldnames=events[0])
                writer.writeheader()
                writer.writerows(events)
        print(json.dumps(result, indent=2))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
