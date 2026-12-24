# When a tuned midpoint step can hit an endpoint

Fix the physical start, end, initial state and positive integer step count.
Vary a real parameter in the chart. If every primitive depends continuously
on its inputs and every stage remains in its domain throughout a parameter
interval, the finite midpoint solver's decoded endpoint varies continuously.
Two rigorously opposite signed endpoint errors at the interval ends then give
at least one interior parameter at which the real-arithmetic recurrence hits
the target exactly. At a parameter already strictly inside a tolerance band,
some neighborhood of parameters also passes, relative to the valid set.

## Recurrence and domain

[ContinuousSteps.lean](ContinuousSteps.lean) encodes the initial state and
sets the signed chart-time increment to the difference between the two encoded
physical times divided by the fixed count. In each step it decodes the current
time and state, evaluates the physical field and multiplies by the state
derivative and the reciprocal clock derivative. It takes a half step using
that rate. It decodes the chart-time and chart-state midpoint, reevaluates the
rate there, and updates the original encoded state by a full step with that
midpoint rate. One final state inverse gives the physical endpoint.

Every primitive carries its own domain and a joint continuity proof on that
domain. For clock, state, inverses and derivative factors, the inputs are the
parameter and their argument. For the fixed field, they are physical time
and state. The `Valid` hypothesis checks both clock endpoints, initial state
encoding, every start and midpoint decode and rate, and final decode for
every parameter in the chosen set. The domains can be different. Checking
only the two bracketing runs cannot establish this hypothesis. Continuous
total extensions can be used wherever they agree with the intended operations
at every reached argument. To represent an actual chart, supplied inverses
must be the correct branches and factors the correct derivatives, with a
nonzero clock derivative. The abstract continuity proof only needs the
functions' continuity on the reached domains.

## What follows from the result

The interval and its endpoint signs may be supplied after observing the
target. The theorem gives existence and allows multiple hits. It supplies
neither their locations nor a procedure for predicting them without endpoint
information. The neighborhood at a strict pass is relative to the chosen
parameter set and may be one-sided at an endpoint. On a positive-length
interval it contains other amplitudes. On an isolated valid point it need
only contain that point. For nonzero target and a
relative threshold, use the corresponding absolute tolerance. At exact
threshold equality, a passing parameter can be isolated.

The recurrence uses exact real numbers. Rounding, finite-tolerance inverse
solvers, rejected proposals, clipping or adaptive step selection can change
continuity. A numerical sign readout alone does not certify the signs of the
exact recurrence. The result also does not imply that any such parameter
generalizes to other initial values, step counts or targets.

## Replay

Run [verify.py](verify.py) from this folder with Python 3.10 or newer.
Use the package index described in the [Balanced guide](../Balanced/README.md)
and replace both paths with local files.

```
python -I -B verify.py --manifest "path/to/packages.json" --lean "path/to/lean"
```

The Lean source imports Mathlib only. The checker reads the
[dependency pins](../Balanced/verify.py) after verifying that file's hash.
It uses the local Lean 4.28.0 toolchain with one job at a time.

`endpointContinuous` checks the finite recurrence, `exactHit` checks both
orders of crossing, and `strictPassNeighborhood` gives a positive radius
for every strict pass. The negative control has outputs minus one and plus
one but jumps over zero. Lean proves that it is discontinuous on the interval
and rejects a false continuity certificate.

The [false continuity claim](Wrong.lean.control) must fail. Look for
`JUMP_CONTINUITY_REJECTED` and `CONTINUOUS_STEPS_VERIFIED`.
