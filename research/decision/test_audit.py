"""Adversarial controls for replay inputs and numerical boundary cases."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import csv
from unittest.mock import patch

import numpy as np

if __package__:
    from . import replay, multistar, claim_check, diagnostics
else:
    import replay, multistar, claim_check, diagnostics


class AuditTest(unittest.TestCase):
    def test_sensitivity_and_one_directional_tie(self):
        with (multistar.ROOT/"curves.csv").open(encoding="ascii") as stream:
            rows = list(csv.DictReader(stream))
        stars = sorted({r["star"] for r in rows})
        baseline = claim_check.compare(rows, stars)
        policies = baseline["policies"]
        self.assertEqual([policies[x]["edge"]["selected"] for x in
                          ("equal_stars", "equal_transits", "charge_misses")], [32, 16, None])
        self.assertTrue(baseline["geometry_early16_one_win_to_tie_can_flip"])
        choices = [(x["geometry"], x["edge"]) for x in baseline["early_equal_stars_omitting"].values()]
        self.assertCountEqual(choices, [(32, 32)]*5 + [(16, 32)]*2 + [(16, 16)])
        cell = max((r for r in rows if r["method"] == "geometry" and
                    r["split"] == "early" and r["readings"] == "16"),
                   key=lambda r: int(r["covered"]))
        self.assertGreater(float(cell["earlier_hits"]), int(cell["covered"])/2)
        cell["earlier_hits"] = str(float(cell["earlier_hits"])-.5)
        result = claim_check.compare(rows, stars)
        self.assertEqual(result["policies"]["equal_stars"]["geometry"]["selected"], 32)
        for broken in [rows[1:], rows+[rows[0]], [dict(rows[0], covered="-1")]+rows[1:]]:
            with self.assertRaises(ValueError):
                claim_check.compare(broken, stars)

    def test_small_group_can_flip_when_largest_cannot(self):
        with (multistar.ROOT/"curves.csv").open(encoding="ascii") as stream:
            rows = list(csv.DictReader(stream))
        stars = sorted({r["star"] for r in rows})
        for r in rows:
            n, hits = (200, 191) if r["star"] == stars[0] else (40, 38)
            r.update(attempts=n, covered=n, earlier_hits=hits, later_hits=hits)
        self.assertTrue(claim_check.compare(rows, stars)["geometry_early16_one_win_to_tie_can_flip"])
        # Accuracy still clears the target, but the coverage gate already fails.
        for row in rows:
            row["attempts"] = 2 * row["covered"]
        self.assertFalse(claim_check.compare(rows, stars)["geometry_early16_one_win_to_tie_can_flip"])

    def test_half_bin_has_only_one_owner(self):
        c = multistar.CADENCE
        t = 1 + c*np.array([-3., -2., 2.5])
        diff, _ = multistar.differences(t, np.arange(3.), np.ones(3, bool),
                                        c*np.array([2., 3.]), (-10, 10))
        self.assertEqual(diagnostics.old_duplicates(t, c*np.array([2., 3.])), 1)
        self.assertTrue(np.isnan(diff[0, 0]))
        self.assertEqual(diff[0, 1], 2)

    def test_profile_uses_nonnegative_alternatives(self):
        t = np.arange(-120., 101., 2.)  # missing samples change the fitted intercept
        for shift in (-3, 2.25):
            flux = 3 + 0.001*t - 0.2*np.clip((55.2-abs(t-shift))/40.98, 0, 1)
            gap = diagnostics.profile_gap(t, flux, shift)
            self.assertAlmostEqual(diagnostics.profile_gap(t, flux + 1e8, shift), gap, places=7)
            if shift < 0:
                # Compare full fits against the linear baseline, independently
                # of the residual projection used by the archive diagnostic.
                base = np.column_stack((np.ones_like(t), t))
                rss = np.linalg.lstsq(base, flux, rcond=None)[1][0]

                def improvement(s):
                    shape = np.clip((55.2-abs(t-s))/40.98, 0, 1)
                    z = np.column_stack((base, -shape))
                    coef, err, _, _ = np.linalg.lstsq(z, flux, rcond=None)
                    return rss - err[0] if coef[-1] > 0 else 0.

                best = max(improvement(s) for s in replay.SHIFTS if s >= 0)
                self.assertAlmostEqual(gap, 1 - best/improvement(shift), places=12)
                self.assertTrue(0 < gap < 1)
            else:
                self.assertEqual(gap, 0)
            with self.assertRaisesRegex(ValueError, "disagrees"):
                diagnostics.profile_gap(t, flux, -shift)
            with self.assertRaisesRegex(ValueError, "disagrees"):
                diagnostics.profile_gap(t, -flux, shift)

    def test_undefined_profiles_rejected(self):
        for t in (np.ones(4), np.arange(100., 105.), np.array([0., 0., 1.]),
                  np.array([20., 25., 30., 35.]), np.array([-15., -9., 2., 19.])):
            with self.subTest(t=t), self.assertRaisesRegex(ValueError, "degenerate time grid|degenerate template"):
                diagnostics.profile_gap(t, t, replay.SHIFTS[0])
        t = np.arange(-80., 81.)
        for grid, flux in ((t[:2], t[:2]), (t, t[:1]), (t[:, None], t),
                           (t, t[None, :])):
            with self.subTest(shapes=(grid.shape, flux.shape)), self.assertRaisesRegex(
                    ValueError, "matching vectors"):
                diagnostics.profile_gap(grid, flux, replay.SHIFTS[0])
        t = np.arange(-120., 121., 2.)
        for flux in (np.ones_like(t), 0.1 + 0.3*t):
            with self.subTest(flat=flux[0]), self.assertRaisesRegex(ValueError, "degenerate flux"):
                diagnostics.profile_gap(t, flux, replay.SHIFTS[0])
        with patch.object(multistar, "read_archive", return_value=(0, None)), \
                patch.object(replay, "reference", return_value=2.25), \
                patch.object(replay, "replay", side_effect=lambda *_: replay.reference(t, t)), \
                self.assertRaisesRegex(ValueError, "one-sided"):
            diagnostics.measure(None, None)
        flux = t.copy()
        flux[0] = np.nan
        with self.assertRaisesRegex(ValueError, "nonfinite"):
            diagnostics.profile_gap(t, flux, replay.SHIFTS[0])

    def test_plateau_does_not_select_first_direction(self):
        side = np.r_[1:9, 86:114:.5]
        t = np.r_[-side[::-1], side]
        f = np.where(abs(t) < 10, 1., 2.)
        self.assertIsNone(replay.reference(t, f))
        former, current = replay.reference_choices(t, f)
        self.assertIsNotNone(former)
        self.assertIsNone(current)

    def test_reference_comparison(self):
        def simulate(*_):
            events = [dict(quarter=2, epoch=epoch, shift_min=replay.reference(None, None))
                      for epoch in range(5)]
            return 99, events, []
        choices = [(None, None), (2., None), (-2., -2.), (0., 0.), (1., 2.)]
        with patch.object(replay, "reference_choices", side_effect=choices) as score, \
                patch.object(replay, "replay", side_effect=simulate):
            compared = diagnostics.compare_ties(None)
            self.assertEqual(score.call_count, 5)
        self.assertEqual(compared["attempts"], 5)
        self.assertEqual(compared["additional_exclusions"], 1)
        self.assertEqual(compared["changed_retained_shifts"], 1)
        self.assertEqual([(x["quarter"], x["epoch"]) for x in compared["changes"]],
                         [(2, 1), (2, 4)])

    def test_duplicate_file_before_download(self):
        text = Path(replay.__file__).with_name("kepler.sha256").read_text()
        lines = text.splitlines()
        lines[0] = lines[1]
        with patch.object(Path, "read_text", return_value="\n".join(lines)):
            with self.assertRaisesRegex(ValueError, "manifest"):
                replay.replay(Path("absent"), False)

    def test_duplicate_star_key(self):
        with TemporaryDirectory() as folder:
            p = Path(folder)
            rows = (multistar.ROOT/"stars.csv").read_text().splitlines()
            rows[1] = rows[1].replace("Kepler-2 b", "Kepler-3 b")
            (p/"stars.csv").write_text("\n".join(rows), encoding="ascii")
            with patch.object(multistar, "ROOT", p):
                with self.assertRaisesRegex(ValueError, "catalog"):
                    multistar.read_archive(p, False)


if __name__ == "__main__":
    unittest.main()
