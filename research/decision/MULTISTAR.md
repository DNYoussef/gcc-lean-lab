# Frozen multi-star replay plan

Fix before downloading or reading any selected flux. This local commit
records an internal plan. It is not external preregistration. The TrES-2b
pilot and catalog were known. Do not change endpoints after scoring.

## Population and task

Use the first eight distinct non-pilot stars in KOI name order from the
NASA cumulative KOI query below. Exclude KIC 11446443. Use the first
listed planet for each star. The fields and selected values are in
stars.csv. Use all short cadence files sorted by filename at the MAST
Kepler light curve directory for each KIC, listed in files.txt. No
substitution for access problems. Require all 255 files for a full run.

https://exoplanetarchive.ipac.caltech.edu/TAP/sync?query=select+kepid,kepoi_name,kepler_name,koi_period,koi_time0bk,koi_duration,koi_depth,koi_ror,koi_impact+from+cumulative+where+koi_disposition='CONFIRMED'+and+koi_period%3C=6+and+koi_depth%3E=3000+order+by+kepoi_name&format=csv

For each integer epoch whose nominal catalog midpoint falls in a file's
half-open TSTART to TSTOP span, attempt one event. Sort by epoch. Count
gaps, bad flux and boundary losses within that file. Do not use adjacent
files. Duplicate epochs are an error. Use the catalog epoch and period
in BKJD and days. Add either -1 or +1 minute to the timestamp of every
reading. Test both signs on every event. Infer the sign of that injected
clock shift from flux alone at the selected locations. The original
catalog timing residual stays in the data. No fitting or centering on
flux. The archive includes these targets in the catalog estimation.
This tests measurement placement conditional on supplied metadata,
not a prospective prediction, independent discovery, or natural timing
variation. Neither sign is an independent transit.

## Fixed choices

One observation means a scheduled short cadence flux measurement.
Budgets are 2, 4, 8, 16, 32 and 64 observations per sign per transit.
Spend half on each side. No replacements, adaptive stopping, fitted
baselines or tuning. All strategies use the same grid and score rule.

Let H be half the catalog duration in minutes. Candidate pair offsets are
positive integer multiples of 58.85 seconds up to H. Use these orders,
taking the first half-budget offsets. Break distance ties to smaller
offsets. All use duration and timing. Only geometry uses shape.

- Geometry. Order by proximity to the midpoint of the modeled ingress
  or egress. Under a circular disk, constant projected speed and straight
  chord, inner contact time relative to H is the square root of
  max(0, ((1-r)^2-b^2) / ((1+r)^2-b^2)), with radius ratio r and impact
  b. Target the average of inner and outer contact times.
- Edge. Order by proximity to 0.90 H, a simple slope-seeking rule.
- Quarter. Order by proximity to 0.50 H, as in the pilot.
- Random. Permute candidate pairs once per event without replacement
  with NumPy PCG64 SeedSequence [20261220, KIC, epoch modulo 2^32].
  Use the same order for both signs and all budgets.
- Constant. Always choose earlier, costing zero and scoring 50 percent.

For each requested time choose the nearest finite timestamp on that
side (earlier timestamp on ties), before flux filtering. Accept only
within half a cadence, using the lower-inclusive, upper-exclusive bin
centered there. No reused sample. Require positive finite SAP_FLUX and
SAP_QUALITY zero at both ends of a pair. Keep a sign trial if at least
half its pairs are usable, rounding up. Predict earlier when the sum of
later flux minus earlier flux over usable pairs is positive. Exact ties
earn half credit. If either sign is unavailable, abstain on this event
for that method and budget. Charge the entire schedule for abstentions.

## Selection and evaluation

Per star, split chronological attempts at floor(n/2). Select the smallest
tested budget giving at least 95 percent mean accuracy on available
events (average both signs per event), at least 80 percent event
coverage and at least 30 covered transits on the early half. Keep that
budget on the late half and require the same three thresholds for a
confirmed result. No early pass means no selection. A later failure
does not permit moving up the grid. Do not assume monotonicity.

Also choose one shared budget per method by the same rule using the
equal-star means of accuracy and coverage and requiring at least 30
covered per star. Confirm on the late halves in the same way. An
undefined star accuracy prevents a shared pass. Report full budget
curves, counts, directional scores and correct fractions per attempt
(abstentions count as failures there). Report comparison on the
intersection of covered events at equal budgets as a sensitivity check.
Primary comparison is geometry versus edge. Credit fewer readings only
when both selections confirm. Show costs including all scheduled trials.
Claim no minimum beyond the tested grid, population reliability,
significance, or telescope savings. These eight deep short-period
targets are a selected sample. An accuracy cutoff is descriptive.
