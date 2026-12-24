# What a fixed midpoint grid can distinguish

For a fixed physical problem, state chart and positive step count N, the
time chart enters the explicit midpoint updates through its chart-time step
size, its inverse at the start and midpoint of each step, and its reciprocal
derivative at those physical times. Equal values of these quantities give
identical encoded and decoded states at every start, midpoint and end, including
the final answer. The proof also permits an arbitrary constant difference
between the two clock origins. The signed chart-time spans must agree.

[InvisibleClock.lean](InvisibleClock.lean) imports the actual
[midpoint recurrence](../ContinuousSteps/ContinuousSteps.lean).
`Match` specifies the equalities and `sameStages` proves the result by
induction. The rate samples are numbered zero through 2N-1. The last physical
endpoint fixes the grid span and does not require a rate evaluation.

## A family invisible between samples

At normalized input r, start with clock Q and use phase 64 times pi
times Q(r) divided by Q(1). The perturbation adds the squared sine of
this phase times a coefficient. That coefficient is the product of
the parameter, the scale and the square of r(1-r), divided by 64 times
pi. For N = 32 that sine is zero at every original sample. The square
and its first derivative therefore vanish there. `unchangedAtNode` proves
both equalities and `perturbDerivative` gives the full derivative formula.
If the changed clock is strictly increasing on the domain, `inverseSample`
shows that a grid value still decodes to the same physical point.

At normalized clock fraction 1/128, halfway to the first sampled fraction,
the squared sine is one. For a continuous base clock with value zero at the
left edge and a positive value at the right, `offGridExists` supplies an
interior witness where increasing the perturbation parameter strictly
increases the clock value, provided its scale is positive. `continuousFamily`
proves continuous dependence on that parameter at each point. Thus agreement
of all recorded midpoint values does not identify an off-grid clock.

The solver theorem is exact real algebra. It compares runs with the same
state map, physical field and initial data. Applying it to the particular M4
family requires separate evidence of admissibility, correct inverse branches
and the existence of a tuned base clock. Stage agreement alone does
not establish those assumptions, accuracy along an exact trajectory, or any
advantage in cost.

## A control that changes the result

On the unit interval the clock x + x(x-1/2)(x-1) agrees with ordinary time at
zero, one half and one. Its derivative is 3(x-1/2)^2 + 3/4, strictly positive
everywhere and equal to 3/4 at one half. For the constant physical field one,
initial state zero and one midpoint step, the ordinary endpoint is one and
the cubic clock gives four thirds. The first-stage value cannot change the
constant field. The [negative control](Wrong.lean.control) presents the cubic
clock's true midpoint derivative as evidence for derivative one. Lean must
reject it.

## Replay

Use Python 3.10 or newer. From this folder run [verify.py](verify.py)
with the local index described in the [Balanced guide](../Balanced/README.md).
Replace both paths with local files.

```
python -I -B verify.py --manifest "path/to/packages.json" --lean "path/to/lean"
```

The checker verifies the hashes of the [package pins](../Balanced/verify.py)
and the midpoint source. It checks Lean 4.28.0 and the dependency revisions.
It rebuilds ContinuousSteps and InvisibleClock serially and checks the
eight named axiom reports from InvisibleClock. For the independent
continuity check, see the [midpoint guide](../ContinuousSteps/README.md).
Look for `FALSE_SAMPLED_DERIVATIVE_REJECTED` and `INVISIBLE_CLOCK_VERIFIED`.
