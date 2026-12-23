"""Review the shared Kepler budget claim under explicit weighting choices."""
import csv
import hashlib
import json
from fractions import Fraction
from itertools import product
from pathlib import Path

ROOT = Path(__file__).parent
METHODS = ("geometry", "edge", "quarter", "random")
BUDGETS = (2, 4, 8, 16, 32, 64)
TARGET = Fraction(95, 100)


def compare(rows, stars):
    # Recompute from directional credits, never from rounded percentages.
    cells = {}
    attempts = {}
    for row in rows:
        star, split = row["star"], row["split"]
        key = star, split, row["method"], int(row["readings"])
        n, c = int(row["attempts"]), int(row["covered"])
        hits = [Fraction(row[k]) for k in ("earlier_hits", "later_hits")]
        if (key in cells or n <= 0 or not 0 <= c <= n
                or attempts.setdefault((star, split), n) != n
                or any(not 0 <= h <= c or h.denominator > 2 for h in hits)):
            raise ValueError(f"invalid or repeated cell {key}")
        cells[key] = n, c, sum(hits)/2
    if len(stars) != 8 or len(set(stars)) != 8 or set(cells) != set(product(stars, ("early", "late"), METHODS, BUDGETS)):
        raise ValueError("expected the complete eight-star grid")

    def score(method, split, budget, policy, omit=None):
        group = [cells[s, split, method, budget] for s in stars if s != omit]
        covered = sum(c for _, c, _ in group)
        total = sum(n for n, _, _ in group)
        if policy == "equal_transits":
            accuracy = sum(h for _, _, h in group)/covered if covered else None
            coverage = Fraction(covered, total)
        else:
            denominators = [n if policy == "charge_misses" else c for n, c, _ in group]
            accuracy = (sum(x[2]/d for x, d in zip(group, denominators))/len(group)
                        if all(denominators) else None)
            coverage = sum(Fraction(c, n) for n, c, _ in group)/len(group)
        ok = (min(c for _, c, _ in group) >= 30 and coverage >= Fraction(4, 5)
              and accuracy is not None and accuracy >= TARGET)
        return dict(accuracy=float(accuracy) if accuracy is not None else None,
                    coverage=float(coverage), passed=ok)

    results = {}
    for policy in ("equal_stars", "equal_transits", "charge_misses"):
        results[policy] = {}
        for m in METHODS:
            early = {b: score(m, "early", b, policy) for b in BUDGETS}
            choice = next((b for b in BUDGETS if early[b]["passed"]), None)
            results[policy][m] = dict(selected=choice, early16=early[16],
                late16=score(m, "late", 16, policy),
                confirmation=score(m, "late", choice, policy) if choice else None)
    leave_one_out = {
        star: {m: next((b for b in BUDGETS if score(m, "early", b, "equal_stars", star)["passed"]), None)
               for m in ("geometry", "edge")} for star in stars
    }
    g = [cells[s, "early", "geometry", 16] for s in stars]
    # Changing one successful directional vote to a tie subtracts 1/4
    # of a paired credit. Above half credit at least one win is certain.
    fragile = None
    if all(c for _, c, _ in g):
        accuracy = sum(h/c for _, c, h in g)/len(g)
        passed = results["equal_stars"]["geometry"]["early16"]["passed"]
        fragile = passed and any(2*h > c and accuracy - Fraction(1, 4*len(g)*c) < TARGET
                                 for _, c, h in g)
    return dict(policies=results, geometry_early16_one_win_to_tie_can_flip=fragile,
                early_equal_stars_omitting=leave_one_out)


def main():
    path = ROOT/"curves.csv"
    with (ROOT/"stars.csv").open(encoding="ascii") as stream:
        stars = [x["kepler_name"] for x in csv.DictReader(stream)]
    data = path.read_bytes()
    result = compare(csv.DictReader(data.decode("ascii").splitlines()), stars)
    result.update(source=path.name, sha256=hashlib.sha256(data).hexdigest(),
                  scope="post hoc sensitivity, synthetic timing shifts, human review only")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
