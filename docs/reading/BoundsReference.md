# What the bounds tell you

Each link opens one declaration in a Lean source file. These 34 files
cover six studies. Real arithmetic alone cannot certify a floating-point
implementation. The decision results require the actual possibilities
to be covered by the model. Safety is meaningful only if at least one
world fits the observations.

## When is a midpoint calculation exact?

- [Midpoint.lean, `affine_sum`](../../studies/affine/Midpoint.lean#L20) Midpoint steps integrate a straight line exactly over any finite sequence of nodes, but a [genuine quadratic](../../studies/affine/Midpoint.lean#L33) gives a defect on every nonzero panel.
- [Square.lean, `exactState`](../../studies/affine/Square.lean#L65) Squaring a state whose rate is proportional to time divided by the state makes the transformed steps exact, but recovering a positive solution still requires a branch check.

## How flat can a rate be made?

The M4 rate is twice the time minus the squared state. An alternating
corner sum adds two diagonally opposite values and subtracts the other
two, starting with the lower left and upper right.

- [Rectangle.lean, `m4_no_five_percent`](../../studies/flatten/Rectangle/Rectangle.lean#L188) No positive row and column rescaling brings the M4 values at times 1 and 1.5 and states 0.5 and 1 within five percent of a common positive target.
- [Balanced.lean, `minimax`](../../studies/flatten/Balanced/Balanced.lean#L116) If every subrectangle has nonnegative alternating corner sum, the best uniform fit by a row term plus a column term misses by one quarter of the full corner sum.
- [RelativeDistortion.lean, `optimum`](../../studies/flatten/Relative/RelativeDistortion.lean#L113) A log fit meeting that quarter bound gives the smallest worst relative rate error by targeting the midpoint of the two exponential limits, without bounding endpoint error.
- [PositiveSlack.lean, `m4_density`](../../studies/flatten/PositiveSlack/PositiveSlack.lean#L95) For M4, the log corner sum is at least 32/121 times area on any subrectangle with times from 1 to 1.5 and states from 0.5 to 1.3.
- [Nonunique.lean, `familyOptimal`](../../studies/flatten/Nonunique/Nonunique.lean#L94) On a box of positive width, suppose every subrectangle's corner sum is at least a fixed nonnegative constant times its area. The specified quadratic adjustment stays optimal at every scale from -1 to 1. If the constant and height are positive, different scales give [different midpoint values](../../studies/flatten/Nonunique/Nonunique.lean#L109-L112).
- [CertifiedClock.lean, `optimal`](../../studies/flatten/Certified/CertifiedClock.lean#L136) Under the stated density and size bounds, the specified oscillation of a regular clock preserves the best log fit at any frequency for amplitudes from -1 to 1.
- [BaselineDerivative.lean, `m4_optimal`](../../studies/flatten/Baseline/BaselineDerivative.lean#L68) The explicit M4 clock supplies the required derivative when the upper state lies above one half and at most 1.3, excluding the degenerate formula at one half.
- [ContinuousSteps.lean, `exactHit`](../../studies/flatten/ContinuousSteps/ContinuousSteps.lean#L115) If two endpoint predictions lie strictly on opposite sides of the target and all stages stay valid and continuous across the parameter interval, an exact real parameter exists but a finite menu may miss it.
- [InvisibleClock.lean, `sameStages`](../../studies/flatten/Invisible/InvisibleClock.lean#L61) With a common field and state chart, matching clock increments, sampled physical times and reciprocal clock derivatives gives identical midpoint stages even if the clocks differ between samples.

## Which measurements justify their price?

Assume finitely many worlds and actions, nonnegative losses and prices,
and a limit on how many different tests a plan can buy without repeats.

- [Cells.lean, `represent`](../../studies/decision/Cells.lean#L20) For finitely many closed reading intervals, testing the endpoints and one midpoint between adjacent endpoints recovers every nonempty set of compatible worlds.
- [Rule.lean, `optimal`](../../studies/decision/Rule.lean#L257) With every possible reading branch represented, the rule for stopping or buying another test attains the least worst-case bill among legal decision trees.
- [FiniteRule.lean, `finite_optimal`](../../studies/decision/FiniteRule.lean#L74) The interval samples realize that optimum without assuming the best tree is known.
- [Threshold.lean, `threshold`](../../studies/decision/Threshold.lean#L74) With nonnegative base losses and a failure charge above every safe plan's cost bound, safety is feasible exactly when the least worst-case billed cost falls strictly below that charge.
- [Calibration.lean, `calibrated`](../../studies/decision/Calibration.lean#L100) One plus the sum of all listed prices and the largest base loss suffices as the failure charge even when a plan buys few tests.

## Can two cost tables be distinguished through noise?

- [Recovery.lean, `exact_surcharge`](../../studies/diagonal/Recovery.lean#L61) For the two specified tables and local reading requirements, the minimum extra worst-case bill is twice the smallest integer strictly above twice the error radius, minus one.

## Which tradeoffs must remain available?

A row dominates another if it does at least as well on every score and
better on at least one. The frontier contains every undominated identity.

- [Tradeoffs.lean, `criterion`](../../studies/tradeoffs/Proof/Tradeoffs.lean#L35) A legal choice is strong exactly when it is undominated and no other legal identity ties all three scores.
- [Resolution.lean, `capCriterion`](../../studies/tradeoffs/Proof/Resolution.lean#L37) Restricting eligibility to choices that meet an error cap preserves precisely the strong choices that pass when all scores stay unchanged.
- [Equalize.lean, `resourceTest`](../../studies/tradeoffs/Proof/Equalize.lean#L39) Giving every pass the same error credit at or below the cap makes a passer strong exactly when no other passer matches or improves both resource counts.
- [Witness.lean, `preserved`](../../studies/tradeoffs/Proof/Witness.lean#L50) Under common credit, a retained passer can exclude rows with no smaller costs and at least one higher cost, preserving all frontier and strong identities.
- [Bounds.lean, `strictBounds`](../../studies/tradeoffs/Proof/Bounds.lean#L26) To certify a cut, show that a retained row's upper bounds dominate each discarded row's lower bounds, allowing a different witness for each row.
- [Screen.lean, `mustKeep`](../../studies/tradeoffs/Proof/Screen.lean#L13) A rule using only visible entries must keep any candidate on the frontier of even one allowed completion if it promises to retain every frontier identity.
- [Selection.lean, `globalPass`](../../studies/tradeoffs/Proof/Selection.lean#L35) A passing pool winner by work, size, then error is strong globally exactly when no other pool entry ties its scores and each omitted passer is worse on at least one score.
- [Transfer.lean, `region`](../../studies/tradeoffs/Proof/Transfer.lean#L39) A common screen preserves the frontier and the specified selection if each task has valid bounds and every excluded legal row has a retained legal row whose upper bounds dominate the excluded row's lower bounds on that task.
- [Universal.lean, `universal`](../../studies/tradeoffs/Proof/Universal.lean#L20) Two rules under which no choice beats itself give identical frontiers on every menu exactly when they agree on every pair.

## What do the two recorded menus establish?

- [Table.lean, `menu`](../../studies/tradeoffs/Example%20proof/Table.lean#L629) The 600-row input stores reported binary64 errors as scaled integers, so checking it cannot establish how accurately the solver measured them.
- [Certificate.lean, `exactly`](../../studies/tradeoffs/Example%20proof/Certificate.lean#L67) Exactly eleven identities are strong on that encoded menu, without any claim about missing settings.
- [Measurements.lean, `trials`](../../studies/tradeoffs/Affine%20proof/Measurements.lean#L14) The 85 recorded estimates and resource pairs are supplied data for the reference comparison, with no solver replay.
- [Affine.lean, `falseScreen`](../../studies/tradeoffs/Affine%20proof/Affine.lean#L72) The corrected reference keeps choice 30 strong and makes choice 70 strong too, so the proposed cut would lose 70.

## What does a slope limit imply for a scalar wall?

A wall here is a profile with endpoint values one and zero. Its action integrates
the squared slope weighted by squared radius. These bounds establish
neither a solution of the field equations nor a physically feasible shell.

- [TangentComparison.lean, `supported`](../../studies/warp/Proofs/TangentComparison.lean#L15) A continuous function cannot end lower if each point has a differentiable lower support touching it there with nonnegative derivative.
- [VariableCap.lean, `projection`](../../studies/warp/Proofs/VariableCap.lean#L38) At positive radii, a continuous capped inverse-square slope with total drop one bounds the action of each admissible competitor from below, with an extra term for the slope difference.
- [Ramp.lean, `realized`](../../studies/warp/Proofs/Ramp.lean#L67) The specified ramp and inverse-square pieces form a scalar wall from radius one to two with continuous slope, without asserting a second derivative at the switch.
- [RampCost.lean, `ramp_bound`](../../studies/warp/Proofs/RampCost.lean#L45) Under that ramp limit the action is at least 1114/375 plus the action of the slope difference from the exhibited minimizer.
