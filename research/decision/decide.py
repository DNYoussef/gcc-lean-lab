"""Finite worst-case decision planning for closed measurement intervals."""
import argparse
import csv
import json
from fractions import Fraction
from functools import lru_cache
from itertools import chain, combinations
from pathlib import Path


def number(x, nonnegative=False):
    if isinstance(x, bool):
        raise ValueError("a Boolean is not a measurement")
    try:
        q = Fraction(str(x))
    except (ValueError, ZeroDivisionError):
        raise ValueError(f"expected a finite number, got {x!r}") from None
    if nonnegative and q < 0:
        raise ValueError(f"negative cost, loss or radius: {x!r}")
    return q


def mapping(x, keys=None):
    if not isinstance(x, dict) or any(not isinstance(k, str) or not k.strip() for k in x):
        raise ValueError("expected a mapping with nonempty names")
    if keys is not None and x.keys() != set(keys):
        raise ValueError(f"expected exactly these names: {sorted(keys)}")
    return x


def unique(pairs):
    out = dict(pairs)
    if len(out) != len(pairs):
        raise ValueError("duplicate JSON keys")
    return out


def load(path):
    with Path(path).open(encoding="utf-8-sig") as stream:
        return json.load(stream, parse_float=Fraction, object_pairs_hook=unique)


def rows(path):
    with Path(path).open(encoding="utf-8-sig", newline="") as stream:
        data = csv.reader(stream, strict=True)
        if next(data, None) != ["test", "value"]:
            raise ValueError("CSV requires test,value header")
        for name, value in data:
            yield {"test": name, "value": value if value.strip() else None}


def interval(spec, labels):
    mapping(spec, ["means", "radius"])
    return ({w: number(x) for w, x in mapping(spec["means"], labels).items()},
            number(spec["radius"], True))


def measurement(spec, labels):
    if "difference" not in mapping(spec):
        return interval(spec, labels)
    pair = mapping(spec, ["difference"])["difference"]
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError("a difference needs two instrument settings")
    # One offset shared within this simultaneous pair cancels. Bounds add.
    (a, r), (b, s) = (interval(item, labels) for item in pair)
    return {w: a[w] - b[w] for w in labels}, r + s


def outcomes(worlds, test):
    # Membership is constant between consecutive endpoints. Keep endpoints
    # themselves because closed intervals can meet in just one point.
    means, radius = test
    edges = sorted({means[w] + side for w in worlds for side in (-radius, radius)})
    probes = edges + [(a + b) / 2 for a, b in zip(edges, edges[1:])]
    seen = set()
    for y in probes:
        subset = tuple(w for w in worlds if abs(y - means[w]) <= radius)
        if subset and subset not in seen:
            seen.add(subset)
            yield y, subset


def analyze(model, extra_rows=()):
    mapping(model, ["targets", "loss", "tests", "observed", "costs"])
    labels = mapping(model["targets"])
    if not labels or any(not isinstance(y, str) or not y.strip() for y in labels.values()):
        raise ValueError("provide at least one world and a nonempty answer for each")
    loss = {a: {w: number(x, True) for w, x in mapping(row, labels).items()}
            for a, row in mapping(model["loss"]).items()}
    if not loss:
        raise ValueError("at least one action required")
    tests = {name: measurement(spec, labels)
             for name, spec in mapping(model["tests"]).items()}
    costs = {i: number(c, True) for i, c in mapping(model["costs"]).items()}
    if not costs.keys() <= tests.keys():
        raise ValueError("unknown test in costs")
    if not isinstance(model["observed"], list):
        raise ValueError("observed must be a list")

    # Per-world sufficient statistics. Extra CSV records are streamed.
    entry = dict.fromkeys(labels, Fraction(0))
    drops = dict.fromkeys(labels, 0)
    used = missing = 0
    for row in chain(model["observed"], extra_rows):
        mapping(row, ["test", "value"])
        name = row["test"]
        if not isinstance(name, str) or name not in tests:
            raise ValueError(f"unknown test {name!r}")
        if row["value"] is None:
            missing += 1
            continue
        used += 1
        y = number(row["value"])
        means, radius = tests[name]
        for w in labels:
            excess = abs(y - means[w]) - radius
            entry[w] = max(entry[w], excess)
            drops[w] += int(excess > 0)
    live = tuple(sorted(w for w in labels if not entry[w]))
    if not live:
        raise ValueError(f"inconsistent observations, minimum uniform radius increase {min(entry.values())}")
    answers = sorted({labels[w] for w in live})
    rivals = [w for w in labels if labels[w] != answers[0]]
    pairs = [(u, v) for u, v in combinations(live, 2) if labels[u] != labels[v]]
    quality = {}
    for name in sorted(costs):
        means, radius = tests[name]
        threshold = min((abs(means[u] - means[v]) / 2 for u, v in pairs), default=None)
        quality[name] = dict(radius=radius, radius_strictly_below=threshold,
                             resolves=threshold is None or radius < threshold)

    def act(worlds):
        return min((max(row[w] for w in worlds), a) for a, row in loss.items())

    @lru_cache(None)
    def plan(worlds, menu):
        # A worst-case adversary can select any reachable outcome. The
        # nested nonempty subsets leave at least one world for each path.
        now, action = act(worlds)
        best, choice = now, None
        for name in menu:
            if costs[name] >= best:
                continue
            rest = tuple(i for i in menu if i != name)
            worst = costs[name]
            for _, subset in outcomes(worlds, tests[name]):
                if subset == worlds:
                    # Can leave us exactly where we started, with one less option.
                    worst = best
                    break
                worst = max(worst, costs[name] + plan(subset, rest)[0])
                if worst >= best:
                    break
            if worst < best:
                best, choice = worst, name
        return best, choice, action

    menu = tuple(sorted(costs))
    now, action = act(live)
    best, choice, _ = plan(live, menu)
    # A new world can change which action minimizes worst loss. Check each
    # admission event, preserving ties. No monotonicity of rankings assumed.
    loses_at = None
    for d in sorted(set(entry.values()) - {0}):
        expanded = tuple(w for w in labels if entry[w] <= d)
        if max(loss[action][w] for w in expanded) > act(expanded)[0]:
            loses_at = d
            break
    branches = []
    if choice is not None:
        rest = tuple(i for i in menu if i != choice)
        for y, subset in outcomes(live, tests[choice]):
            future, nxt, final = plan(subset, rest)
            branches.append(dict(example=y, worlds=list(subset), remaining_cost=future,
                                 next_test=nxt, action_if_stopping=final))
    return {
        "recoverability": dict(unique=len(answers) == 1, answers=answers, worlds=list(live),
                               used=used, missing=missing),
        "information_deficit": dict(distinct_answers=len(answers), bits=(len(answers)-1).bit_length()),
        "evidence_stability": dict(entry=entry, violations=drops, action_loses_optimality_at=loses_at,
            different_answer_at=min((entry[w] for w in rivals), default=None),
            deletions_for_different_answer=min((drops[w] for w in rivals), default=None)),
        "quality": quality,
        "next": dict(test=choice, worst_total=best, branches=branches),
        "stopping": dict(stop=choice is None, act_now=action, worst_loss=now, savings=now-best)
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--csv", type=Path, help="append observations with header test,value")
    args = parser.parse_args()
    try:
        result = analyze(load(args.model), rows(args.csv) if args.csv else ())
    except (OSError, ValueError, csv.Error) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, default=str))


if __name__ == "__main__":
    main()
