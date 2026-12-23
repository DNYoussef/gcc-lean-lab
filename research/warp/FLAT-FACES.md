# What if the wall has to meet a flat interior?

This continues the radial question in README.md. Use the same finite
interval, fixed radii, differentiable profile and continuous derivative.
Matching to constant regions with one continuous derivative forces a zero
slope at each face. No extension with two derivatives is asserted.

The unconstrained minimum is the product of the radii divided by their
difference. Matching.lean proves that equality forces the reciprocal
profile and its derivative at every point of the closed interval. If
the derivative vanishes even once, the cost is strictly greater.

There is nevertheless no fixed penalty. FlatFamily.lean constructs a wall
for each positive even integer p. Let k be the unconstrained minimum and
x be twice the optimal profile minus one. In that coordinate the new
profile is one half plus

    ((p+1) / (2p)) * (x - x^(p+1)/(p+1)).

The slope vanishes at both ends. The exact cost is k plus k/(2p+1).
For a unit inner radius and outer radius two, the minimum is two. The
new family at powers two, four and ten costs 12/5, 20/9 and 44/21.
The theorem flat_approach gives a wall within any positive tolerance.
Together with stationary_slope_cost this identifies the infimum and
proves nonattainment for this family of constraints. No assumption about
a uniform bound on the second derivative was made.

A fixed limit on how fast the slope may drop from a flat inner face
changes the answer. A lower bound follows from the
square in Wall.decompose. Suppose slope vanishes at the inner face and is
Lipschitz with positive constant L. Throughout a layer of width the smaller
of the wall width and k/(2 L b^2), its magnitude is at most k/(2 b^2),
where b is outer radius. The square is then at least k^2/(4 b^2).
Multiplying by that layer width gives a strictly positive penalty at
fixed L. SlopeBudget.lean proves the estimate directly from the weaker
one-sided condition that the derivative at r is at least -L times (r-a).
A limit on slope change is not itself a bound on spacetime curvature.

Run from the repository root with Lean 4.28.0 and the pinned Mathlib.

    lake build Research
    lake env lean research/warp/Matching.lean
    lake env lean research/warp/FlatFamily.lean
    lake env lean research/warp/SlopeBudget.lean

These checks concern the slice-dependent functional. They do not
establish physical feasibility.
