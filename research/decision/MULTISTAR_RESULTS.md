# Can we schedule fewer measurements across eight Kepler stars?

**Where we measured mattered. The extra value of detailed geometry was
small at the same budget.** Both slope-seeking methods reached the target
on later events with 16 flux readings each. Random placement reached
83.13 percent even with 64. The frozen selection rule chose different
budgets for the two strong methods. The simpler one also succeeded at
the smaller budget in the held-out data.

The [protocol](MULTISTAR.md), [catalog inputs](stars.csv) and
[file list](files.txt) were committed at 398b9d1 before downloading
these 255 files. This was an internal freeze after the one-star pilot.
The pilot star is excluded. We verified checksums for 10,806,258
short-cadence rows and attempted 2,480 transits. Early halves contained
1,238 transits, late halves 1,242. This is a real archive with **artificial
one-minute shifts** in both directions. The two signs reuse a transit.
The catalog already uses Kepler data. Our test holds out later events
from budget selection only. It does not reproduce planet discovery.

## Frozen decision

The target was 95 percent accuracy among covered events and 80 percent
coverage, with at least 30 covered transits per star in each half.
The shared rule uses equal-star means and can pass while some stars fail.
One budget is the number of scheduled readings per transit for one
direction. The replay charges both directions, including abstentions.

| Strategy | Chosen on early half | Early accuracy | Late accuracy | Late coverage | Late scheduled |
|---|---:|---:|---:|---:|---:|
| Geometry | 16 | 95.009% | 95.57% | 91.66% | 39,744 |
| Edge | 32 | 97.425% | 97.36% | 91.94% | 79,488 |
| Quarter | None | - | - | - | - |
| Random | None | - | - | - | - |
| Always earlier | Fixed control (0) | 50% | 50% | 100% | 0 |

Only geometry and edge confirmed a shared selection. The zero-reading
control always gets the earlier sign right and the later sign wrong.
Neither quarter nor random qualified at any tested early budget.
Geometry covered 1,128 later events, with 1,085 earlier and 1,099 later
credits. Edge covered 1,133, with 1,106 and 1,117 credits. Counts pool
events, whereas the percentages give each star equal weight. Giving
abstentions zero credit lowers the equal-star scores to 87.57 and 89.52
percent respectively. The 95 percent goal was conditional on coverage.

Of the geometry reading requests in this later comparison, 64 missed at
file boundaries, 514 were in gaps and 3,795 failed quality or flux checks.
For edge these counts were 128, 1,028 and 7,509. A transit can remain
usable when a scheduled pair fails. The frozen rules require at least
half of the pairs for each sign. We charge for every requested reading.

## Same budget, same question

Geometry targets the middle of a modeled slope using radius ratio, chord
and duration. Edge aims 90 percent of the way from center to outer
contact. Quarter aims halfway. Random uses one seeded permutation per
event. Each method compares the flux on opposite sides of the midpoint.
Here are later accuracies among covered events, averaged over stars.

| Readings | Geometry | Edge | Quarter | Random |
|---:|---:|---:|---:|---:|
| 2 | 83.78% | 83.56% | 53.24% | 61.37% |
| 4 | 88.26% | 87.93% | 55.98% | 63.82% |
| 8 | 91.83% | 92.76% | 57.65% | 66.23% |
| 16 | 95.57% | 95.23% | 58.80% | 72.22% |
| 32 | 97.77% | 97.36% | 58.02% | 77.54% |
| 64 | 97.60% | 97.60% | 61.60% | 83.13% |

At 64 readings both leading methods use the same outermost 32 offset
pairs on each of these eight stars. The order can differ. The final
agreement at that budget reflects identical sets of measurements.
At smaller budgets the chosen sets can differ.

At 16 readings the edge rule scored 94.400 percent early, so it was
required to advance to 32. Its later coverage at 16 was 91.55 percent.
On the 1,080 later events covered by all four methods at 16, geometry
scored 95.50 percent and edge 95.21 percent, with stars weighted equally.
Thus the preselected geometry schedule cost half as much in reading
slots. These data do not establish that the simpler schedule required
twice as many. Both schedules at 16 exceeded 95 percent on just four
of eight individual stars. A post-analysis check omitting one star at
a time found that the early geometry score at 16 still reached 95 percent
in only three of eight subsets. No budgets were changed after this check.

## If a separate budget is chosen for each star

Each entry gives the early choice, its later accuracy and its later
coverage. An asterisk marks a failed confirmation. A dash means no
early choice through 64. Quarter and random never selected on any star.

| Host | Geometry | Edge |
|---|---|---|
| Kepler-2 | 4 / 98.94% / 89.27% | 4 / 99.29% / 88.64% |
| Kepler-3 | 4 / 100.00% / 79.25% * | 4 / 100.00% / 87.74% |
| Kepler-8 | - | - |
| Kepler-13 | 4 / 99.26% / 88.49% | 4 / 99.43% / 85.86% |
| Kepler-6 | 16 / 98.58% / 95.50% | 8 / 95.75% / 95.50% |
| Kepler-5 | 32 / 96.75% / 90.44% | 64 / 93.44% / 89.71% * |
| Kepler-12 | 16 / 93.75% / 96.39% * | 32 / 98.12% / 96.39% |
| Kepler-7 | 32 / 96.94% / 94.23% | 32 / 95.92% / 94.23% |

Both confirmed on four stars. Three tied, and edge used fewer readings
on Kepler-6. No individual comparison with both confirmed favored
geometry on cost. Kepler-8 is the priority failure case. The results
are descriptive, conditional on selected deep short-period transits,
a known clock, fixed metadata, the single random schedule per event
and the tested grid. They imply no general reliability or telescope
time guarantee. A larger archive can always be subsampled. A falling
score at a larger budget tests a particular rule for combining readings.

## What Lean contributes

[TimingDesign](../observer/TimingDesign.lean) explains why different
placements on a common linear ramp can be equally good for two exact
profiles with a shared additive offset. [UnifiedProbe](../observer/UnifiedProbe.lean)
also studies complementary contrasts and adversarial error. Neither
theorem supplies a probability of success for an actual transit. Real
profiles, noise, timing errors and missing data are outside that ideal
model. This study tests the scheduling idea empirically. It supplies
no evidence of a link between physical laws.

## Reproduce

From research/decision in a fresh Python 3.12 environment

```sh
python -m pip install ".[kepler]"
python -B test_multistar.py
observer-multistar raw-multi comparison --fetch
```

Allow about 1.09 GB of downloads. Use a new output directory each time
and omit --fetch once the inputs are cached. The reference environment
used NumPy 2.5.5 and Astropy 8.0.3. Compare [selection.json](selection.json)
and [curves.csv](curves.csv) with the regenerated files. In trials.csv
the split labels refer to time order and the column suffixes to shift
direction. Blank pairs mean abstention. In curves.csv hits give half
credit for ties. Coverage and credit per attempt include all attempted
transits in their denominators. Common means covered by all four
sampling strategies at that budget. [Digests](multistar.sha256) pin
the downloaded files.

Sources include the [NASA KOI field definitions](https://exoplanetarchive.ipac.caltech.edu/docs/API_kepcandidate_columns.html),
[MAST Kepler light curves](https://archive.stsci.edu/missions/kepler/lightcurves/)
and the [Kepler Data Characteristics Handbook](https://stdatu.stsci.edu/kepler/manuals/Data_Characteristics.pdf#page=10).
The [protocol](MULTISTAR.md) includes the exact NASA catalog query.
