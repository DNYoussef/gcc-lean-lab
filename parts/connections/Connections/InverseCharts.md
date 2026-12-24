# When one Newton step is enough

Find the number between zero and three whose value plus half its square
is four. Start at one. Use the value plus half its square as the new
coordinate. In this coordinate the residual is simply the coordinate
minus four. The tangent is the line itself, so one step takes the
coordinate from one and a half to four.

Decoding matters. Add one to twice the coordinate and take the positive
square root, then subtract one. This gives two. Choosing the negative
square root instead gives minus four. Both numbers solve the equation.
Only two is in the requested interval. A residual check alone misses
the mistake. Lean checks [the inverse on this branch](InverseCharts.lean#L79),
[the step](InverseCharts.lean#L87) and [the wrong answer](InverseCharts.lean#L100).

## How the coordinate update follows

Write U for the chart of the unknown, f for the physical residual, V for
the chart of the residual and g for the residual in the new coordinate.
Near the seed, applying g after U must agree with applying V after f.
Assume all four derivatives exist at the corresponding points.

[The slope identity](InverseCharts.lean#L19) follows by differentiating
the same local function in two ways. The slope of g times the slope of
U equals the slope of V times the slope of f. This argument needs no
derivative of the inverse. Here and below evaluate U and f at the seed,
V at the physical residual and g at the transformed seed.

[The Newton step](InverseCharts.lean#L28) subtracts the transformed
residual divided by the slope of g from the new coordinate. Equivalently,
multiply the transformed residual by the slope of U and divide by the
product of the slopes of V and f to get the amount to subtract. The
denominator product must be nonzero. By the slope identity this
forces both U and g to have nonzero slopes. The theorem records both.
This formula does not claim that Newton in the original coordinate
would take the same step.

## A sufficient test on a bracket

[The one-step theorem](InverseCharts.lean#L45) assumes an interior seed,
a physical root in the closed bracket and a decoder that undoes U
throughout that bracket. The root may be at an endpoint. Assume V maps
zero to zero. Throughout the bracket, the transformed residual must
equal a fixed nonzero multiple of U plus a constant. Assume U, f and V
have the stated derivatives at the seed or its residual, with nonzero
slope for U.

These hypotheses force a nonzero Newton denominator. The line vanishes
at the coordinate of the specified root. Its tangent therefore reaches
that coordinate in one step, and the inverse recovers the physical root.
The theorem establishes a conditional exact-real identity. It supplies
no general root existence test, numerical error bound, convergence
guarantee for nonlinear residuals or claim of cheaper computation.

## Mathematical sources and replay

The derivation uses the chain rule (Mathlib's HasDerivAt.comp), equality
of derivatives for locally equal functions (HasDerivAt.congr_of_eventuallyEq
and HasDerivAt.unique), and the positive square root law (Real.sqrt_sq).
The linked proof supplies both the Newton formula and its hypotheses.
The example is constructed. No numerical study results are used.

Run lake env lean -j1 -DwarningAsError=true path/to/InverseCharts.lean
in a project configured for Lean 4.28.0 and compiled Mathlib revision
8f9d9cff6bd728b17a24e163c9402775d9e6a365.
To inspect dependencies, append a command such as
#print axioms Connections.InverseCharts.oneStep
to a scratch copy. As a negative control in another copy, change the
assertion that the lower branch returns minus four to say it returns
two. The arithmetic proof reduces the changed claim to False.
