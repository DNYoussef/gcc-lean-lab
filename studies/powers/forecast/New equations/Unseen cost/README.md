# Independent cost and stopping checks

Run in this folder with Python 3.10 or newer. Keep the adjacent folder
Unseen coefficients with Before scores.md, Inputs.csv, Predictions.json,
Trials.csv and Winners.csv. The checks read files only.

    python -I -B prices.py
    python -I -B check.py

The first command needs only the three frozen input and proposal files.
It checks their hashes, reproduces the 192-case Cartesian ordering and
reconstructs 38,400 cost lines. There are 100 charts per equation and
two bills. No solver or study cost code is imported.

The literal calculation starts at five work units and charges 44 per
step, saving six per log-time step and seven per log-state step. Static
charges are zero for identity, five for log, eight for other time powers
and nine for other state powers.

For the reduced calculation, divide the time exponent plus one by the
time power, then subtract one. Divide the state exponent minus one by
the state power, then add one. A log chart uses the corresponding
numerator directly as a multiplier inside an exponential. Count a
nonunit power or multiplier once, combine log terms in one exponential
and count the products of the remaining factors including any nonunit
coefficient. A zero exponent removes its factor. With a constant time
factor omit the five operations of time-stage work. Charge both endpoint
maps for each changed axis. Static size adds one changed time map and
two changed state maps to the slope expression. Both bills add 32 times
size to the work of one successful run.

The checker independently chooses the prescribed leading state and
deduplicates it against ordinary state. It checks the predicted order,
the integer step ceiling over a rounding interval around each reported
leading coefficient, both bills and the complete tie rule. It does not
re-estimate the leading coefficient or evaluate any physical endpoint.
The preferred state coincides with identity on 32 tasks, leaving 352
distinct proposals across 192 tasks. The two bills picked the same
proposal on 181 tasks and different proposals on 11.

The second command checks every proposed count and every hindsight
first pass. For each bill it finds the minimum price among the recorded
first passes. On each chart, subtract the setup and size charge from
that minimum and divide by the positive per-step work. Round down and
clamp at zero. Every count through that inclusive limit must have been
measured unless the chart has an earlier verified first pass. Every
later count costs more. This applies even when accuracy is nonmonotone.

All ties must appear in Winners.csv. A proposal is an exact hit only
when both its chart and its step count occur in that winning set. An
accurate but unnecessarily expensive choice is separate from a miss.
Hindsight records whether the appropriate chart can win at its true
first passing count. The ordinary comparison keeps both axes unchanged.
The two candidate comparisons keep the prescribed transformed time.

Negative controls change each bill and a step count, drop a cheaper
observation and leave a cost tie untested. The proof of completeness
is conditional on the recorded joint pass bits and stated bills.
Numerical validation of those bits is a separate check.
