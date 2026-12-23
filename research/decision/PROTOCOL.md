# TrES-2b replay protocol

Retrospective, internally frozen before reading the archived flux columns.
Published conclusions and the later full-mission ephemeris were already
known. This is not prospective registration or an independent discovery.

Question: which fixed central time forecast lies closer to the transit
center at each event? Compare Holman 2007 (HJD 2453957.63479, period
2.470621 d) with Raetz 2009 (2453957.63492, 2.470614 d). Do not fit either
forecast to Kepler. Treat HJD as UTC and correct both predicted events
to BJD TDB at the target coordinates from the archive. Use Holman's
110.4 minute total duration and 40.98 minute ingress, a symmetric
trapezoid with illustrative 1.4 percent depth. The midpoint of each
sloping segment is 34.71 minutes from transit center.

Data: all 38 short cadence DR25 files at MAST for KIC 11446443.
Exclude Q0-Q1 to put both forecasts publicly available before the
scored observations. Use SAP_FLUX with finite positive flux and zero
SAP_QUALITY. Use integer even CADENCENO for two-sample strategies
and odd CADENCENO solely for reference. Window is 120 minutes each
side of the midpoint between the two predictions. Analyze events
separately. Do not select a strategy after looking at scores.

Sparse design: request one measurement 34.71 minutes on either side
of the midpoint. Pick nearest even timestamp on each side to the
requested time, then reject if further than 1.05 minutes, unavailable,
flagged or duplicated. Never move to another sample using its flux.
Vote for the earlier prediction if the later measurement is brighter.
Split exact ties evenly. No baseline fit or out-of-event measurements
are inputs to this vote. The vote is a heuristic in real data.

Controls: same rule and budget at 27.6 minutes, and the exact average
over offsets drawn uniformly from integer minutes 1 through 55
(transit-aware) or 1 through 120 (wider window). Report attempted,
valid and matched coverage, abstentions and ties. Compare on common
reference events with a valid planned and heuristic pair and at least
one usable offset in each pool. Uniform controls average valid offsets
equally within each event, then events equally. Also report the fraction
of scheduled choices that fail. Do not count multiple draws as extra
independent transits.

Reference: on the separate odd samples, require at least 90 valid
points including at least 10 on each side beyond 70 minutes. Fit a
trapezoid by ordinary least squares with intercept, linear baseline
and nonnegative depth. Profile time shifts from -30 to +30 minutes
in 0.25 minute steps. Exclude boundary fits or zero depth. The sign of
the fitted shift determines the nearer forecast. Score zero shift as a
half tie. Report per-quarter results and full-reference wins. Check the
aggregate ranking against the published later ephemeris after scoring.

Report nominal hard per-reading tolerance as half the prediction gap
on the two opposite slopes. This is conditional on the ideal template,
fixed point forecasts, exact request times and a shared additive offset.
Report empirical accuracy separately. Do not infer a telescope resource
saving, a significant change in period or new astrophysics from a replay.
The reference uses different cadences of the same instrument and the
same shape model. No iid assumption or population confidence claim.
