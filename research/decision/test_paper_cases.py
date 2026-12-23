"""Independent known values for the two literature examples."""
import csv
from fractions import Fraction
from pathlib import Path
import unittest

if __package__:
    from . import paper_cases as cases
else:
    import paper_cases as cases


class PaperCaseTest(unittest.TestCase):
    def test_infant_choices(self):
        reports = cases.infant_choices()
        for name, expected in (("neutral", .035), ("top", .038), ("bottom", .038)):
            self.assertEqual(round(reports[name]["one_sided"], 3), expected)
            for change in ("switch_one", "remove_one", "add_opposing", "two_sided"):
                self.assertGreater(reports[name][change], .05)
        self.assertEqual(round(reports["both"]["one_sided"], 2), .60)
        contrast = reports["top_vs_bottom"]
        self.assertAlmostEqual(contrast["two_sided"], .012113710780017295)
        self.assertEqual(contrast["min_switches_to_lose_significance"], 2)
        self.assertGreaterEqual(contrast["witness_p"], .05)
        self.assertEqual(cases.fisher(8, 8), 1)
        with self.assertRaises(ValueError):
            cases.fisher(0, 17)
        with self.assertRaises(ValueError):
            cases.upper(17, 16)

    def test_score_reference(self):
        with Path(cases.__file__).with_name("atari.csv").open(encoding="ascii") as stream:
            scores = list(csv.DictReader(stream))
        for cutoff in (75, 80, 90, 95, 100):
            def qualifies(row):
                base = Fraction(row["random"])
                return 100 * (Fraction(row["dqn"]) - base) >= cutoff * (Fraction(row["human"]) - base)
            self.assertEqual({r["game"] for r in scores if qualifies(r)},
                             {r["game"] for r in scores if Fraction(r["percent"]) >= cutoff})
        for result in cases.atari().values():
            self.assertEqual(result["at_least"], {"75": 29, "80": 26, "90": 26, "95": 24, "100": 23})
            self.assertEqual(result["boundary_game"], "Fishing Derby")
            self.assertEqual(round(result["majority_cutoff"], 1), 93.5)


if __name__ == "__main__":
    unittest.main()
