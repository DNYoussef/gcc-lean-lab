"""Reproduce sensitivity checks on local Kepler files."""
import argparse
import json
from pathlib import Path
from unittest.mock import patch

import numpy as np

if __package__:
    from . import multistar, replay
else:
    import multistar, replay


def old_duplicates(t, grid):
    """Count reuses within a direction under the old half-cadence rule."""
    if not len(t):
        return 0
    requested = np.stack([-grid, grid])[None, :, :] - np.array([-1., 1.])[:, None, None]
    right = t.searchsorted(requested)
    lo, hi = (right - 1).clip(0, len(t)-1), right.clip(0, len(t)-1)
    idx = np.where(abs(t[lo]-requested) <= abs(t[hi]-requested), lo, hi)
    delta = t[idx] - requested
    valid = (delta >= -multistar.CADENCE/2) & (delta < multistar.CADENCE/2)
    return sum(int(ok.sum()) - np.unique(i[ok]).size for i, ok in zip(idx, valid))


def profile_gap(t, flux, winner):
    """Refit the profile and compare its best nonnegative shift with its maximum."""
    t, flux = np.asarray(t, dtype=float), np.asarray(flux, dtype=float)
    if t.ndim != 1 or t.shape != flux.shape or t.size < 3:
        raise ValueError("expected matching vectors of at least three samples")
    if not (np.isfinite(t).all() and np.isfinite(flux).all()):
        raise ValueError("nonfinite profile")
    x = t - t.mean()
    span = x @ x
    if not np.isfinite(span) or span <= 0:
        raise ValueError("degenerate time grid")

    def residual(y):
        centered = y - y.mean(-1, keepdims=True)
        return centered - ((centered*x).sum(-1, keepdims=True)/span)*x

    templates = np.clip((55.2-abs(t-replay.SHIFTS[:, None]))/40.98, 0, 1)
    g = residual(templates)
    norm = (g*g).sum(1)
    # A flat profile or a single ramp can leave a roundoff-sized residual.
    # Reject it before scoring a normalized correlation with numerical noise.
    tolerance = np.finfo(float).eps * (templates*templates).sum(1)
    if not np.isfinite(norm).all() or np.any(norm <= tolerance):
        raise ValueError("degenerate template")
    # The fitted intercept absorbs a constant background. Scale the
    # roundoff test by the variation, independent of the zero point.
    centered_flux = flux - flux.mean()
    r = residual(centered_flux)
    noise = np.finfo(float).eps * len(t)
    if not np.isfinite(r).all() or r @ r <= noise**2 * (centered_flux @ centered_flux):
        raise ValueError("degenerate flux")
    scores = np.maximum(0, -(g*r).sum(1))**2/norm
    if not np.isfinite(scores).all() or replay.SHIFTS[scores.argmax()] != winner or scores.max() <= 0:
        raise ValueError("profile disagrees with the retained fit")
    return float(1 - scores[replay.SHIFTS >= 0].max()/scores.max())


def compare_ties(pilot):
    previous = []

    def observed(t, flux):
        old, new = replay.reference_choices(t, flux)
        previous.append(old)
        return new

    with patch.object(replay, "reference", observed):
        _, events, _ = replay.replay(pilot, False)
    changes = [dict(quarter=int(event["quarter"]), epoch=int(event["epoch"]),
                    original=old, checked=event["shift_min"])
               for old, event in zip(previous, events, strict=True)
               if old != event["shift_min"]]
    return dict(attempts=len(events),
                accepted=sum(e["shift_min"] is not None for e in events),
                additional_exclusions=sum(c["checked"] is None for c in changes),
                changed_retained_shifts=sum(c["checked"] is not None and
                                            c["original"] is not None for c in changes),
                changes=changes)


def measure(pilot, multi):
    requests = empty = duplicates = 0
    gaps = []
    differences, reference = multistar.differences, replay.reference

    def counted(t, flux, good, grid, span):
        nonlocal requests, empty, duplicates
        requests += 4*len(grid)
        if not len(t):
            empty += 4*len(grid)
        duplicates += old_duplicates(t, grid)
        return differences(t, flux, good, grid, span)

    def observed(t, flux):
        winner = reference(t, flux)
        if winner is not None:
            if winner > 0:
                raise ValueError("one-sided check requires an earlier or zero shift")
            gaps.append(profile_gap(t, flux, winner))
        return winner

    with patch.object(multistar, "differences", counted):
        multi_rows, _ = multistar.read_archive(multi, False)
    with patch.object(replay, "reference", observed):
        pilot_rows, _, _ = replay.replay(pilot, False)
    if not gaps:
        raise ValueError("no accepted pilot fit")
    return dict(pilot_rows=pilot_rows, multi_rows=multi_rows, requests=requests,
                empty_positions=empty, duplicates=duplicates, references=len(gaps),
                near_ties=sum(g <= 0.01 for g in gaps), minimum_gap=min(gaps))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pilot", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("multi", type=Path, nargs="?")
    mode.add_argument("--compare-ties", action="store_true",
                      help="compare reference choices on the pilot alone")
    args = parser.parse_args()
    result = compare_ties(args.pilot) if args.compare_ties else measure(args.pilot, args.multi)
    print(json.dumps(result, indent=2, allow_nan=False))
