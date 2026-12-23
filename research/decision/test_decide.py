"""Run with python -B test_decide.py. Examples contain synthetic data."""
import json
import random
import subprocess
import tempfile
import sys
import unittest
from fractions import Fraction
from pathlib import Path

if __package__:
    from .decide import analyze, load
else:
    from decide import analyze, load

HERE = Path(__file__).resolve().parent


def sky():
    return load(HERE / "sky.json")


class DecisionTest(unittest.TestCase):
    def test_sky(self):
        out = analyze(sky())
        self.assertFalse(out["recoverability"]["unique"])
        self.assertEqual(out["information_deficit"]["bits"], 1)
        self.assertEqual(out["evidence_stability"]["entry"]["flare"], 3)
        self.assertEqual(out["quality"]["roll"]["radius_strictly_below"], Fraction(1, 2))
        self.assertEqual(out["next"]["test"], "roll")
        self.assertEqual(out["next"]["worst_total"], 2)
        self.assertEqual(out["stopping"]["act_now"], "defer")
        self.assertEqual(out["stopping"]["savings"], 4)
        self.assertFalse(out["stopping"]["stop"])

    def test_free_redundant_test(self):
        m = sky()
        m["costs"]["repeat"] = 0
        out = analyze(m)
        self.assertEqual(out["next"]["test"], "roll")
        self.assertEqual(out["next"]["worst_total"], 2)

    def test_endpoint(self):
        out = analyze(load(HERE / "physics.json"))
        self.assertFalse(out["quality"]["weak_contrast"]["resolves"])
        self.assertTrue(out["quality"]["strong_contrast"]["resolves"])
        self.assertEqual(out["next"]["test"], "strong_contrast")

    def test_tie_stop_with_ambiguity(self):
        m = sky()
        m["costs"]["roll"] = 6
        out = analyze(m)
        self.assertTrue(out["stopping"]["stop"])
        self.assertIsNone(out["next"]["test"])
        self.assertEqual(out["stopping"]["savings"], 0)

    def test_missing_and_repeated(self):
        m = sky()
        m["observed"] += [{"test": "brightness", "value": None}, {"test": "roll", "value": 1}]
        out = analyze(m)
        self.assertTrue(out["recoverability"]["unique"])
        self.assertEqual(out["information_deficit"]["bits"], 0)
        self.assertEqual(out["evidence_stability"]["different_answer_at"], Fraction(3, 5))
        self.assertEqual(out["evidence_stability"]["deletions_for_different_answer"], 1)
        self.assertTrue(out["stopping"]["stop"])
        self.assertEqual(out["evidence_stability"]["action_loses_optimality_at"], Fraction(3, 5))

    def test_reject_inconsistent(self):
        m = sky()
        m["observed"].append({"test": "brightness", "value": 14})
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            analyze(m)

    def test_validate(self):
        for change in (lambda m: m["tests"]["roll"].update(radius=-1),
                       lambda m: m["loss"]["report"].pop("ghost"),
                       lambda m: m["costs"].update(roll=True),
                       lambda m: m["tests"]["roll"]["means"].update(sky="NaN"),
                       lambda m: m["observed"].append({"test": "absent", "value": 0})):
            m = sky()
            change(m)
            with self.assertRaises(ValueError):
                analyze(m)

    def test_same_answer(self):
        m = sky()
        m["targets"]["ghost"] = "celestial"
        out = analyze(m)
        self.assertTrue(out["recoverability"]["unique"])
        self.assertEqual(out["information_deficit"]["bits"], 0)
        self.assertEqual(out["next"]["test"], "roll")  # losses still distinguish worlds

    def test_synergy(self):
        w = ["00", "01", "10", "11"]
        y = {i: str(int(i[0]) ^ int(i[1])) for i in w}
        m = dict(targets=y, loss={a: {i: 10 * int(y[i] != a) for i in w} for a in "01"},
                 tests={a: dict(radius=0, means={i: int(i[int(a)]) for i in w}) for a in "01"},
                 observed=[], costs={"0": 1, "1": 2})
        for a in "01":
            self.assertTrue(analyze(dict(m, costs={a: 1}))["stopping"]["stop"])
        out = analyze(m)
        self.assertEqual(out["next"]["worst_total"], 3)
        self.assertEqual(out["next"]["test"], "0")
        self.assertEqual(out["next"]["branches"][0]["next_test"], "1")

    def test_oracle(self):
        # Exhaust the half-integer grid for small integer intervals.
        # Each nonempty endpoint or open cell has a representative.
        rng = random.Random(144)
        worlds, menu = "abcd", "xyz"

        def brute(live, available):
            best = min(max(row[w] for w in live) for row in losses.values())
            for name in available:
                t = tests[name]
                children = []
                for i in range(-4, 13):
                    child = [w for w in live if abs(t["means"][w] - i/2) <= t["radius"]]
                    if child:
                        children.append(brute(child, available.replace(name, "")))
                best = min(best, costs[name] + max(children))
            return best

        for _ in range(512):
            losses = {a: {w: rng.randrange(15) for w in worlds} for a in "ABC"}
            tests = {t: dict(means={w: rng.randrange(5) for w in worlds},
                             radius=rng.randrange(3)) for t in menu}
            costs = {t: rng.randrange(4) for t in menu}
            out = analyze(dict(targets={w: w for w in worlds}, loss=losses,
                               tests=tests, observed=[], costs=costs))
            self.assertEqual(out["next"]["worst_total"], brute(worlds, menu))

    def test_csv(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "data.csv"
            path.write_text("test,value\nbrightness,\nroll,0.9\n", encoding="ascii")
            cmd = [sys.executable, "-B", str(HERE / "decide.py"), str(HERE / "sky.json"),
                   "--csv", str(path)]
            out = json.loads(subprocess.check_output(cmd, text=True))
            self.assertEqual(out["recoverability"]["answers"], ["celestial"])
            self.assertEqual(out["recoverability"]["missing"], 1)
            path.write_text("test,value\nunknown,2\n", encoding="ascii")
            run = subprocess.run(cmd, capture_output=True, text=True)
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("unknown test", run.stderr)

    def test_same_offset(self):
        m = load(HERE / "physics.json")
        first = analyze(m)
        for item in m["tests"]["strong_contrast"]["difference"]:
            for w in m["targets"]:
                item["means"][w] += 35
        self.assertEqual(first, analyze(m))

    def test_cli(self):
        run = subprocess.run([sys.executable, "-B", str(HERE / "decide.py"),
                              str(HERE / "sky.json")], capture_output=True, text=True, check=True)
        self.assertEqual(json.loads(run.stdout)["next"]["test"], "roll")


if __name__ == "__main__":
    unittest.main()
