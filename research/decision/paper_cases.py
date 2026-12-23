"""Exact arithmetic on published aggregate counts. See PAPER_CASES.md."""
import csv
from fractions import Fraction as F
import json
from math import comb
from pathlib import Path


def upper(k, n):
    """Upper binomial tail at a fair null, including the observed count."""
    if not 0 <= k <= n:
        raise ValueError("invalid count")
    return F(sum(comb(n, i) for i in range(k, n + 1)), 2**n)


def fisher(a, b):
    """Two-sided Fisher test for helper counts in two groups of 16."""
    if not (0 <= a <= 16 and 0 <= b <= 16):
        raise ValueError("invalid group count")
    weights = {i: comb(16, i) * comb(16, a+b-i)
               for i in range(17) if 0 <= a+b-i <= 16}
    return F(sum(x for x in weights.values() if x <= weights[a]), sum(weights.values()))


def infant_choices():
    # Scarf et al. (2012), Results and Fig. 1. Bottom counts hinderer choices.
    cases = {"neutral": (7, 8), "top": (12, 16), "bottom": (12, 16), "both": (8, 16)}
    results = {}
    for label, (k, n) in cases.items():
        p = upper(k, n)
        results[label] = dict(count=[k, n], one_sided=float(p), two_sided=float(min(1, 2*p)),
                              switch_one=float(upper(k-1, n)), remove_one=float(upper(k-1, n-1)),
                              add_opposing=float(upper(k, n+1)))
    a = cases["top"][0]
    b = 16 - cases["bottom"][0]
    p = fisher(a, b)
    changes, i, j = min((abs(a-i)+abs(b-j), i, j)
                        for i in range(17) for j in range(17) if fisher(i, j) >= F(1, 20))
    results["top_vs_bottom"] = dict(helper_counts=[a, b], two_sided=float(p),
                                    min_switches_to_lose_significance=changes,
                                    witness=[i, j], witness_p=float(fisher(i, j)))
    return results


def atari():
    # Mnih et al. (2015), Extended Data Table 2. Keep both reconstructions.
    scores = {}
    with Path(__file__).with_name("atari.csv").open(encoding="ascii") as stream:
        for row in csv.DictReader(stream):
            name = row["game"]
            r, h, d, reported = (F(row[k]) for k in ("random", "human", "dqn", "percent"))
            if not name or name in scores or h <= r:
                raise ValueError("invalid game or reference scores")
            scores[name] = (100*(d-r)/(h-r), reported)
    if len(scores) != 49:
        raise ValueError("incomplete table")
    output = {}
    for col, label in enumerate(("from_displayed_means", "from_printed_percent")):
        ordered = sorted((v[col], name) for name, v in scores.items())
        cutoff, game = ordered[24]
        output[label] = dict(at_least={str(t): sum(s >= t for s, _ in ordered)
                                       for t in (75, 80, 90, 95, 100)},
                             majority_cutoff=float(cutoff), boundary_game=game)
    return output


if __name__ == "__main__":
    print(json.dumps(dict(infant_choices=infant_choices(), atari=atari()), indent=2))
