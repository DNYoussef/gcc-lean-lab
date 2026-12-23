# Can two Kepler readings choose the closer transit forecast?

For 317 transits with all methods available, two carefully timed fluxes
agreed with a much denser fit every time. A simpler pair did just as well.
Always choosing the newer forecast, without looking at any flux, also
scored perfectly. The historical test cannot tell us whether the data
were necessary. A separate experiment with artificial clock shifts
shows when the placement of two readings matters on this star.

## What could we have asked in June 2009?

The planet was known. The question was which of two published central
forecasts would land closer to the middle of each eclipse of the star.
Both predict a repeating transit, with slightly different periods.

- [Holman et al. 2007, pp. 9 and 15](https://arxiv.org/pdf/0704.2907#page=9)
  give an initial heliocentric Julian date of 2453957.63479, a period of
  2.470621 days, a duration of 110.4 minutes and ingress of 40.98 minutes.
- [Raetz et al. 2009, equation 3](https://arxiv.org/pdf/0905.1842#page=6)
  give 2453957.63492 and 2.470614 days. This was public before quarter 2.
- [O'Donovan et al. 2006](https://arxiv.org/pdf/astro-ph/0609335#page=2)
  motivate the illustrative depth of 1.4 percent.
- [Raetz et al. 2014, equation 2](https://arxiv.org/pdf/1408.7022#page=13)
  subsequently fit a straight line to 490 ground and space transit times
  with weights. Their epoch zero of 2453957.6354991 and period of
  2.4706133738 days put the predicted center nearer the 2009 forecast
  at all 428 attempted epochs. The later analysis shares data with ours.

The point forecasts differ by 4.08 to 9.87 minutes. Even propagating
only the 2007 period uncertainty of 0.000017 days over 423 periods gives
10.36 minutes. This comparison cannot reject that paper's uncertainty
model. We did not recover the precision of the later period estimate.

## What would we measure?

Request short-cadence flux 34.71 minutes before and after the midpoint
between forecasts, on the two slopes. If the second reading is brighter,
vote for the earlier transit. A common additive baseline cancels.
[TimingDesign](../observer/TimingDesign.lean) proves that a single
reading cannot guarantee separation with that unknown baseline. For
two ideal shifted trapezoids, any symmetric pair covering the common
slopes reaches the best possible separation. This includes the simple
27.6 minute pair for every forecast gap here.

For guaranteed separation, the absolute error per reading must be
strictly below half the flux gap at a slope. At equality even observing
the whole curve can leave both explanations possible under adversarial
errors. With fixed depth, shape and exact request times the threshold
ranges from about 696 to 1686 parts per million of baseline flux.
For 500 parts per million the planner chooses the slope pair in all 428
ideal cases, given a price of two per pair, ten for a wrong answer and
an uninformative flat pair at the same price. The package computes this
design separately from the actual vote. No measured Kepler noise bound
is assumed. Timing offsets, finite exposures, stellar variability,
limb darkening and baseline drift can all violate the ideal model.

## Historical replay

The [frozen procedure](PROTOCOL.md) predates our inspection of the flux.
We knew the published result. We verified 38 [MAST short-cadence files](https://archive.stsci.edu/missions/kepler/lightcurves/0114/011446443/)
with 1,610,208 rows in total. We used quarter 2 onward, through quarter
17, where available. Count one attempt if the predicted midpoint falls
inside a file's time span. Merge months within each quarter. Never fill
a flagged observation with a different one. The archive uses barycentric
dates in TDB. We assumed both historical HJD clocks were UTC and used
Astropy's built-in Sun displacement at the nominal dates and fixed target
coordinates for an approximate conversion. The original clock standards
are a source of uncertainty. See [Eastman et al. 2010](https://arxiv.org/abs/1005.4415)
and the [archive manual](https://archive.stsci.edu/files/live/sites/mast/files/home/missions-and-data/k2/_documents/MAST_Kepler_Archive_Manual_2020.pdf).

**Implementation note, 2026-12-22.** Beyond the frozen exclusions,
[reference](replay.py) rejects an unresolved maximum of the improvement
score. The best value must be unique to relative tolerance 1e-12 with
zero absolute tolerance. A unique best shift of zero still gets half
credit. Replaying all 428 pilot fits with and without this extra check
changed zero fitted shifts and excluded zero additional events.
Run `python -B diagnostics.py raw --compare-ties` with the pilot
archive. This compares both rules on each score vector and lists
any differences by quarter and epoch.

397 of 428 attempts gave usable reference fits. All 397 favored Raetz,
none favored Holman and none tied. On the 317 common events the reference
used 36,801 odd-cadence rows. Either fixed strategy used 634 even-cadence
fluxes. Both also relied on archive timestamps and quality flags.

| Two-reading schedule | Events with a usable choice | Failed choices / attempted | Tied votes | Matched agreement |
|---|---:|---:|---:|---:|
| 34.71 minutes | 353 | 75 / 428 | 0 | 100% |
| 27.6 minutes | 365 | 63 / 428 | 0 | 100% |
| Uniform, 1 to 55 minutes | 407 | 3738 / 23540 | 1 | 94.69% |
| Uniform, 1 to 120 minutes | 407 | 8457 / 51360 | 5 | 71.48% |

Uniform scores average all usable choices per event. Each event has the
same weight. Missed choices are abstentions. The planned and simple
pairs respectively agreed on 347 of 347 and 358 of 358 events with a
reference available to that pair. The simple schedule had better
coverage. These counts do not measure telescope time saved. The reference
shares the star, instrument and assumed shape with the sparse strategy.

## Can the rule recover a change in either direction?

After seeing that the historical answer was one-sided, we specified an
[exploratory challenge](STRESS.md). Move timestamps earlier and later
by a known amount relative to the later paper's clock. Recover the sign
from two measured fluxes. The nominal center comes from that paper.
There is no fit to recenter individual transits. Both signs must be usable
for every strategy. A constant answer now scores 50 percent.

| Shift each way | Paired transits | 34.71 min | 27.6 min | Uniform 55 | Uniform 120 |
|---|---:|---:|---:|---:|---:|
| 15 seconds | 307 | 69.2% | 66.0% | 61.2% | 55.2% |
| 1 minute | 256 | 98.6% | 95.1% | 82.2% | 65.2% |
| 2.5 minutes | 277 | 100% | 100% | 91.1% | 69.0% |
| 5 minutes | 274 | 100% | 100% | 95.6% | 71.9% |

These are paired tests on reused noise. The cohorts differ across rows.
The observed gap between fixed schedules could reflect sampling times,
shape or noise. There is no population confidence claim. A useful next
test would fix a target precision and failure cost before scoring other
stars, compare with existing transit scheduling methods and charge for
misses and calibration. This replay cannot establish a universal sample
saving or the minimum needed to reproduce the original science.

## Reproduce

From research/decision with Python 3.12, in a fresh virtual environment

```sh
python -m pip install ".[kepler]"
observer-decide sky.json
observer-kepler raw --fetch --events events.csv
python -B test_decide.py
python -B test_replay.py
```

The first replay downloads about 162 MB. Reuse the folder offline by
omitting --fetch. Supply a new CSV path each time. Compare printed JSON
with [results.json](results.json), including each quarter. The stress
arrays list earlier, later and mean scores. CSV rows include historical
event counts, scores and fitted shifts in minutes. A negative shift
favors Raetz. Raw data stay at MAST. [Checksums](kepler.sha256) pin our
downloaded copies. This run used NumPy 2.5.5 and Astropy 8.0.3.

From the Lean repository root with its pinned Lean and Mathlib versions

```sh
lake build Research Discovery
lake env lean -DwarningAsError=true research/Audit.lean
```

Lean checks the mathematical bounds. Python and the archived data require
separate checks. See the [planner guide](README.md) for assumptions.
