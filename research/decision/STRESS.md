# Exploratory timing challenge

Specified after seeing the historical forecast scores, before running this
challenge. Keep this separate from the frozen historical replay.

Use the same attempted events. Treat the later published combined ephemeris
as a nominal clock. Move the recorded timestamps (including actual noise,
flags and gaps) by either sign of 0.25, 1, 2.5 or 5 minutes. For each magnitude
test BOTH signs on the same transit. The task is to recover the direction
of the injected timestamp shift, without access to unshifted times during
classification. There is no centering by fitted transit or removal of
physical timing residuals. Use only the pair flux ordering from the
historical protocol. Do not estimate any parameters from these trials.
Reuse its four offsets/pools and even-cadence rules. Require all four
methods usable for both signs within an event at each magnitude.
Average agreement over the two signs per event and then over events.
Report eligible event counts, both directional scores and their mean.
No odds, significance, independent sample size or telescope savings.
This is an injection test on one star with a later clock and reused noise.
