"""Unit and failure controls for the Kepler replay."""
import hashlib
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from io import BytesIO

import numpy as np

if __package__:
    from . import replay as r
else:
    import replay as r


class ReplayTests(unittest.TestCase):
    def test_clock(self):
        e = np.array([423, 998])
        early, late = r.forecasts(e)
        seconds = (early - (2453957.63492 + 2.470614*e))*86400
        self.assertTrue(np.all((seconds > 60) & (seconds < 75)))
        np.testing.assert_allclose((late-early)*1440, [4.07664, 9.87264], atol=0.0001)

    def test_reference_sign_and_boundary(self):
        t = np.arange(-120., 121., 2.)
        for delta in (-3, 0, 2.25, 30):
            flux = 3 + 0.001*t - 0.2*np.clip((55.2-abs(t-delta))/40.98, 0, 1)
            self.assertEqual(r.reference(t, flux), delta if delta != 30 else None)
        self.assertIsNone(r.reference(t, t*0+1))
        self.assertIsNone(r.reference(t[:89], flux[:89]))

    def test_missing_does_not_move_to_neighbor(self):
        t = np.array([-35., -34.71, 34.71])
        flux = np.array([1., 2., 3.])
        mask = np.ones(3, dtype=bool)
        self.assertEqual(r.votes(t, flux, mask)[0], 1)
        self.assertEqual(r.votes(t, -flux, mask)[0], -1)
        self.assertEqual(r.votes(t, flux*0, mask)[0], 0)
        mask[1] = False
        self.assertTrue(np.isnan(r.votes(t, flux, mask)[0]))
        self.assertTrue(np.isnan(r.votes(t[:0], flux[:0], mask[:0])).all())
        self.assertTrue(np.isnan(r.votes(np.array([0.]), flux[:1], mask[:1])).all())

    def test_opposite_sides_of_midpoint(self):
        for ts in ([-1.97, -0.01, 3.91], [-3.91, 0.01, 1.97], [-1.97, 0., 3.91]):
            votes = r.votes(np.array(ts), np.arange(3.), np.ones(3, dtype=bool))
            self.assertTrue(np.isnan(votes[2]))
        t = np.array([-1.97, -0.01, 2.03])
        self.assertEqual(r.votes(t, np.array([1., 3., 2.]), np.ones(3, dtype=bool))[2], 1)

    def test_worst_case_equality(self):
        self.assertEqual(r.plan(697, 696)["next"]["test"], "slopes")
        self.assertTrue(r.plan(697, 697)["stopping"]["stop"])
        self.assertTrue(r.plan(697, 698)["stopping"]["stop"])

    def test_injection_and_missing(self):
        t = np.arange(-126., 126., 0.5)
        good = np.ones(len(t), dtype=bool)
        self.assertEqual(r.challenge([(t, abs(t), good)])["1"]["planned"], [1., 1., 1.])
        self.assertEqual(r.challenge([(t, t, good)])["1"]["planned"], [1., 0., .5])
        self.assertEqual(r.challenge([(t, t, ~good)])["1"]["matched"], 0)

    def test_report_tables_match_results(self):
        import json
        root = Path(__file__).parent
        result = json.loads((root/"results.json").read_text("ascii"))
        rows = [[s.strip() for s in line.strip("|").split("|")]
                for line in (root/"REPORT.md").read_text("ascii").splitlines()
                if line.startswith("| ") and "%" in line]
        self.assertEqual([row[0] for row in rows], [
            "34.71 minutes", "27.6 minutes", "Uniform, 1 to 55 minutes",
            "Uniform, 1 to 120 minutes", "15 seconds", "1 minute", "2.5 minutes", "5 minutes"])
        for arm, size, row in zip(r.ARMS, (1, 1, 55, 120), rows[:4]):
            stats = result["total"][arm]
            self.assertEqual(row[1:4], [str(stats["valid_events"]),
                f'{stats["failed_choices"]} / {size*result["total"]["attempted"]}',
                str(stats["ties"])])
            self.assertEqual(float(row[4].rstrip("%")), round(stats["agreement"]*100, 2))
        for key, row in zip(["0.25", "1", "2.5", "5"], rows[4:]):
            data = result["stress"][key]
            self.assertEqual(row[1], str(data["matched"]))
            self.assertEqual([float(s.rstrip("%")) for s in row[2:]],
                             [round(data[a][2]*100, 1) for a in r.ARMS])

    def test_download_and_damage(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/"test.fits"
            digest = hashlib.sha256(b"exact").hexdigest()
            with patch.object(r, "urlopen", return_value=BytesIO(b"bad")):
                with self.assertRaisesRegex(ValueError, "download checksum"):
                    r.verified(p, digest, True)
            self.assertFalse(p.exists())
            for publish in (patch.object(Path, "write_bytes", side_effect=OSError("interrupted write")),
                            patch.object(r.os, "link", side_effect=OSError("interrupted publication"))):
                with patch.object(r, "urlopen", return_value=BytesIO(b"exact")), publish, \
                        self.assertRaisesRegex(OSError, "interrupted"):
                    r.verified(p, digest, True)
                self.assertEqual(list(Path(d).iterdir()), [])
            with patch.object(r, "urlopen", return_value=BytesIO(b"exact")):
                self.assertEqual(r.verified(p, digest, True), p)
            p.unlink()

            def concurrent_download(tmp, target):
                target.write_bytes(b"damaged")
                raise FileExistsError

            with patch.object(r, "urlopen", return_value=BytesIO(b"exact")), \
                    patch.object(r.os, "link", side_effect=concurrent_download), \
                    self.assertRaisesRegex(ValueError, "checksum"):
                r.verified(p, digest, True)
            with self.assertRaisesRegex(ValueError, "checksum"):
                r.verified(p, digest, True)
            self.assertEqual(p.read_bytes(), b"damaged")


if __name__ == "__main__":
    unittest.main()
