# What can a local bound tell us about a whole trip?

Suppose a clock runs at least as fast as spatial distance accumulates at
every point along a route. Even if the traveler turns back or takes a
corner, the elapsed time bounds the distance between the endpoints.
The important question is how to justify that clock comparison.

These four estimates have separate hypotheses. The trip theorem uses
the matched clock result directly. The other three files show how much
can be inferred from derivative bounds, component inequalities or a
choice of where to split a budget. None of them constructs a physical
shell or proves that a proposed material satisfies the hypotheses.

## From a point to the endpoints

[matchedTrip](MatchedTrip.lean#L10) takes a continuous path and a
continuous clock on a closed interval. Both have right derivatives at
every point before the end. The spatial coordinates use the same norm
throughout the trip. Use units with light speed one.

At each such point the lapse A and radial factor q are positive, q is at
most one, and the clock tilt c satisfies the matching bound
`1 + abs(c) <= q/A`. The component along the tilt cannot exceed the
spatial speed in absolute value. Assume the future and causal inequalities
in [warpClockBound](WarpBounds.lean#L10) there as well. The bound gives a
clock rate at least as large as the speed. A mean value estimate for
right derivatives then bounds endpoint separation by elapsed clock time.
This conclusion concerns separation. It does not calculate the route
length or choose the fastest path.

The matching condition matters. In
[warpClockWithoutMatching](WarpBounds.lean#L37), speed one is compatible
with a clock rate of three quarters when matching fails.

## What a derivative can tell us

[compare_variation](Variation.lean#L11) applies to two real functions on
a closed interval. Both functions must have ordinary two-sided derivatives
at every point, including both endpoints. Suppose the absolute derivative
of the first is bounded everywhere by a fixed multiple of the
derivative of the second.
Then the absolute change of the first is bounded by the same multiple
of the change of the second. If the first function vanishes at both
ends, [both_faces](Variation.lean#L46) bounds its size at a cut by the
smaller of the two bounds measured from the ends.

## What a local component test can tell us

For positive radius, lapse and radial factor, [slope](LocalCosts.lean#L12)
turns one assumed component inequality into a bound on absolute slope.
[angular_cost](LocalCosts.lean#L20) uses a slope bound of that form,
a second component inequality and two caps. K bounds the slope parameter
dm itself. The term 2*dm/r^2 has a multiplier p bounded above by h.
The theorem bounds twice the absolute angular term J
times the radius squared. Given that kind of bound,
[total_cost](LocalCosts.lean#L34) bounds a rescaled angular term when the
radius has a positive lower bound and the positive lapse is at most the
radial factor, which is at most one. These are scalar implications. The
component inequalities themselves remain assumptions.

## Worked example with two competing prices

Choose a cut between two positive endpoints. Moving the cut to the
right raises the starting price and lowers or preserves the return
price. Pay the larger of the two. For strictly ordered endpoints,
[balanced_cut](SplitCosts.lean#L106) proves that a cut where the prices
agree exists and minimizes that larger price.

Take endpoints 1 and 2. At a cut r the prices are `6*(r-1)` and
`2/r - r/2`. At the midpoint they are 3 and 7/12, so the larger is 3.
At the [unit_prices](SplitCosts.lean#L148), replace r by
`(6 + 2*sqrt(22))/13`, about 1.18314. Both prices are then about
1.09885. [unit_min_price](SplitCosts.lean#L167) proves the exact minimum.

To use this calculation, assume a signed drop is bounded by the larger
price times a fixed budget at every cut. Evaluating at the equal-price
cut gives [conditional_floor](SplitCosts.lean#L180). A drop of one
requires a budget of at least `(7 + 2*sqrt(22))/18`, about 0.910046.
A zero or negative drop gives no positive lower bound by this argument.
Attaining the minimum price does not show that a physical system can
attain the budget bound.

## Imports and replay

The four files live beside WarpBounds.lean.

- Variation adapts two comparisons from local research notes under
  Connections.Variation. It assumes the derivative comparison and imports
  Mathlib.Analysis.Calculus.Deriv.MeanValue, Mathlib.Tactic.Linarith and
  Mathlib.Tactic.NormNum.
- LocalCosts takes the component inequalities and caps as inputs.
- SplitCosts proves the price minimum. The budget floor additionally
  assumes the payment inequality at every cut. Both cost files use only
  Mathlib.
- MatchedTrip imports Connections.WarpBounds and
  Mathlib.Analysis.Calculus.MeanValue. It assumes pointwise matching.
  Anyone applying it to a model must still prove that condition there.

From the repository root with Lean 4.28.0 and the pinned packages
available, run the following. The four direct checks print the axiom
dependencies of all eighteen theorems in these files. Require successful
exits and all eighteen distinct names in the counts 2, 3, 12 and 1
respectively. Check the printed dependencies separately. Any axiom
other than propext, Classical.choice or Quot.sound fails the check,
even if Lean exits successfully.

~~~text
lake build Connections.WarpBounds
lake env lean -j1 -DwarningAsError=true parts/connections/Connections/Variation.lean
lake env lean -j1 -DwarningAsError=true parts/connections/Connections/LocalCosts.lean
lake env lean -j1 -DwarningAsError=true parts/connections/Connections/SplitCosts.lean
lake env lean -j1 -DwarningAsError=true parts/connections/Connections/MatchedTrip.lean
~~~
