# One step for the slope of a hanging cable

The cable model in [OpenStax Calculus Volume 1, section 6.9](https://openstax.org/books/calculus-volume-1/pages/6-9-calculus-of-the-hyperbolic-functions)
appears just before exercises 422-424. Here y denotes the cable's
slope, called S in the book. The independent variable x measures
horizontal position. We want the final slope. Finding the height
would require another integration.

## Recognize the derivative

The field is y' = k sqrt(1 + y^2). Look for a coordinate whose
derivative cancels the square root. The inverse hyperbolic sine
does exactly that. See [NIST DLMF 4.38.9](https://dlmf.nist.gov/4.38.E9).

    z = arsinh(y)
    dz/dx = y' / sqrt(1 + y^2) = k
    y = sinh(z)

The denominator is [positive](HangingCable.lean#L15) for every
real slope, even at zero. [constantRate](HangingCable.lean#L18)
checks the transformed field at every decoded chart value.
[derivative](HangingCable.lean#L23) uses the chain rule along a
differentiable solution. The argument never divides by k.

## Why the update hits the endpoint

Take a <= b. Suppose the trajectory has the stated derivative
everywhere on that closed interval, including two-sided derivatives
at the endpoints. For positive length the mean value theorem gives
a change of k times the length in z. For zero length the chart
round trip alone suffices.

[advance](HangingCable.lean#L36) actually forms a midpoint predictor
and uses its transformed rate. Since both sampled rates equal k, it
returns exactly the endpoint of any such trajectory. This is the
[endpoint theorem](HangingCable.lean#L42). Applying it to half the
interval identifies the decoded predictor with the physical slope
there. Thus [guarded](HangingCable.lean#L63) transfers any proven
physical bounds on the trajectory to that predictor. The bounds
themselves are assumptions. The real chart needs no sign restriction.

## Keep the initial offset

For a numerical illustration choose k = 0.93, an initial slope of
0.60 at x = 0.42 and a final position of 1.97. These are example
inputs, separate from the book's exercise values.

    initial coordinate = arsinh(0.60)
    increment = 0.93 times 1.55 = 1.4415
    endpoint = sinh(arsinh(0.60) + 1.4415)

Using sinh(1.4415) instead assumes the cable started level.
[lostOffset](HangingCable.lean#L79) proves the outputs differ for
every nonzero initial slope, since sinh is injective.

This is separation of variables with an explicit inverse. It
specializes the constant-rate idea to a particular field and checks
the explicit midpoint predictor and reconstruction. It does not
prove existence of a physical cable, a floating-point accuracy
bound or a computational cost advantage.

## Replay

From the gcc-lean-lab repository root use leanprover/lean4:v4.28.0
from lean-toolchain and the compiled dependencies in lake-manifest.json,
including Mathlib revision 8f9d9cff6bd728b17a24e163c9402775d9e6a365.

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/HangingCable.lean

For a negative control in a scratch copy, remove the initial
Real.arsinh y term from advance and try the same proof. The formula
would return zero even on a zero-length step with initial slope one.
