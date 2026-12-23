"""Controls for the frozen multi-star experiment."""
import unittest
import numpy as np

if __package__:
    from . import multistar as m
else:
    import multistar as m


class MultiStarTests(unittest.TestCase):
    def test_shape_and_randomization(self):
        star = dict(kepid="42", koi_duration=4, koi_ror=0.1, koi_impact=0)
        grid, order = m.schedules(star, -1)
        for i, target in enumerate([120/1.1, 108, 60]):
            self.assertLess(abs(grid[order[i, 0]]-target), m.CADENCE/2)
        self.assertEqual(len(set(order[3])), 32)
        self.assertEqual(order.tolist(), m.schedules(star, -1)[1].tolist())
        self.assertNotEqual(order[3].tolist(), m.schedules(star, 1)[1][3].tolist())

    def test_unavailable_and_ties(self):
        grid = np.arange(1, 33)*m.CADENCE
        ts = np.r_[-grid[::-1], grid]+1
        mask = np.ones(len(ts), dtype=bool)
        flux = np.arange(64.)
        mask[32] = False
        diff, _ = m.differences(ts, flux, mask, grid, (-60, 60))
        self.assertTrue(np.isnan(diff[0, 0]))
        self.assertEqual(diff[0, 1], 3)
        self.assertTrue(np.isnan(m.differences(ts[:0], flux, mask, grid, (-60, 60))[0]).all())
        order = np.tile(np.arange(32), (4, 1))
        scores = m.event_scores(np.zeros((2, 32)), order)
        self.assertTrue((scores == .5).all())
        broken = np.ones((2, 32))
        broken[1, :2] = np.nan
        scores = m.event_scores(broken, order)
        self.assertTrue(np.isnan(scores[:, :, :2]).all())
        self.assertTrue((scores[0, :, 2] == 1).all())
        self.assertTrue((scores[1, :, 2] == 0).all())

    def test_shift_direction(self):
        t = np.arange(-100., 100., .125)
        grid = np.arange(1, 33)*m.CADENCE
        diff, _ = m.differences(t, np.abs(t)+1000, np.ones(len(t), dtype=bool), grid, (-100, 100))
        self.assertTrue((diff[0] > 0).all() and (diff[1] < 0).all())

    def test_losses_and_constant(self):
        t = np.array([-1., 2., 4.])
        flux = np.array([1., 1., 4.])
        good = np.array([True, False, True])
        # At shift -1 the requested original times are 0 and 2, -1 and 3,
        # then -2 and 4. The file begins at -1.5.
        diff, losses = m.differences(t, flux, good, np.array([1., 2., 3.]), (-1.5, 5))
        self.assertTrue(np.isnan(diff[0]).all())
        self.assertEqual(losses[0].sum(axis=1).tolist(), [1, 2, 1])
        empty = np.full((2, 4, 6), np.nan)
        lost = np.zeros((3, 4, 6), dtype=int)
        lost[1] = np.array(m.BUDGETS)*2
        curves, _ = m.summarize({"fake": {0: (empty, lost), 1: (empty, lost)}})
        baseline = m.constant(curves)
        self.assertEqual(baseline["accuracy"], .5)
        self.assertEqual(baseline["scheduled"], 0)
        self.assertEqual(baseline["covered"], 2)
        self.assertEqual(baseline["earlier_hits"], 2)
        self.assertEqual(baseline["later_hits"], 0)

    def test_cutoffs(self):
        def ok(n, covered, hits):
            row = dict(attempts=n, covered=covered, earlier_hits=hits,
                       later_hits=hits, scheduled=n*4)
            return m.evaluate([row])["pass_target"]
        self.assertTrue(ok(50, 40, 38))
        self.assertFalse(ok(50, 40, 37.5))
        self.assertFalse(ok(51, 40, 40))
        self.assertFalse(ok(29, 29, 29))

    def test_late_failure_does_not_reselect(self):
        scores = np.ones((81, 2, 4, 6))
        scores[:40, :, :, 0] = 0
        scores[40:, :, :, 1] = 0
        scores[40:, :, 1, 2] = np.nan
        epochs = {e: (scores[e], np.zeros((3, 4, 6))) for e in reversed(range(len(scores)))}
        curves, trials = m.summarize({"fake": epochs})
        for split, expected in (("early", range(40)), ("late", range(40, 81))):
            ids = [r["epoch"] for r in trials if r["split"] == split and r["readings"] == 4]
            self.assertEqual(ids, list(expected))
        results, pooled = m.choose(curves)
        self.assertEqual(results["fake"]["edge"]["readings"], 4)
        self.assertFalse(results["shared"]["edge"]["confirmed"])
        self.assertIsNone(pooled["edge"][8]["late"]["accuracy"])
        self.assertTrue(pooled["geometry"][8]["late"]["pass_target"])
        self.assertEqual(pooled["edge"][8]["late"]["scheduled"], 656)


if __name__ == "__main__":
    unittest.main()
