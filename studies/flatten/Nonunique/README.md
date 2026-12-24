# Different fits attain exactly the same optimum

Suppose every subrectangle's mixed increment is at least a fixed positive
number m times its area. Start with the additive fit from
[Balanced rectangle](../Balanced/README.md). The guaranteed room
between its absolute residual and the optimal uniform bound is at least half
of m times the box height times the distance to the nearer vertical edge.

Split the box into four pieces through the point. Pair the two diagonal
pieces and pair the other two. Each pair has total area at least the box
height times that distance. Four times the canonical residual is the first
pair's increment sum minus the second pair's. Four times the optimal bound is
their sum. Subtracting the absolute difference from the sum leaves twice the
smaller pair. This yields the factor of one half.

One may add any function of x to the x term of the fit if its absolute value
stays below or equals this envelope at every x. The perturbed fit attains the
same optimum. Every allowed perturbation is zero at both vertical edges, so
the original four corner witnesses retain their alternating errors.

## A smooth family

For horizontal endpoints a and b with b greater than a, use the quadratic
height (x-a)(b-x)/(b-a). Multiply it by half the product of m and the box
height, then by any real parameter between minus one and one. Each choice
meets the envelope. With positive width, height and m, increasing the parameter
strictly increases the fitted x term at the horizontal midpoint. The state
term stays fixed. This gives a continuum of distinct additive fits, even on
the interior of the box.

For a log-slope fit, such an x-only modification multiplies the corresponding
clock derivative by the exponential of that modification. The smooth quadratic
therefore changes how transformed time steps are distributed. The theorem
preserves the optimal uniform log error. A numerical endpoint error or
pass/fail decision requires additional evidence.

## Reproduce

Run [verify.py](verify.py) in this folder with Python 3.10 or newer.
It reads the pinned source and package revisions from the adjacent
[Balanced folder](../Balanced/README.md). Replace both paths with your
local files. Use the package index described in that guide.

```
python -I -B verify.py --manifest "path/to/packages.json" --lean "path/to/lean"
```

The verifier checks the source and runner hashes of the dependency.
It rebuilds both modules with Lean 4.28.0 using one job at a time.
Look for `DOUBLED_MARGIN_REJECTED` and `NONUNIQUE_OPTIMUM_VERIFIED`.

In [Nonunique.lean](Nonunique.lean), `slack` proves the pointwise bound,
`perturbOptimal` gives the optimum for arbitrary allowed perturbations,
`endpointsZero` checks the corner condition and `familyOptimal` and
`distinctAtMiddle` prove the smooth family's claims. The control doubles
the margin on the unit square with H(x,y) = x*y. At (1/2,0) the canonical
residual is zero, its true slack is one quarter and the proposed doubled
margin is one half. The verifier requires Lean to prove this failure and
reject the reversed inequality in [Wrong.lean.control](Wrong.lean.control).
