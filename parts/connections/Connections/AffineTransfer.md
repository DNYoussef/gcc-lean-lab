# When two midpoint calculations agree

A change of units and origin can preserve every explicit midpoint
step, even when the slope depends on both time and state. Change
the field and the step lengths along with the starting point.

## The test

Take an affine clock T(x)=a*x+b and state S(y)=c*y+d with nonzero
scales a and c. Subtract the offset and divide by the scale to
reverse either map ([inverse](AffineTransfer.lean#L18)).
Call the original slope f and the new one g. Check

    a*g(T(x),S(y)) = c*f(x,y).

This is [Related](AffineTransfer.lean#L27). It expresses the change
in derivative units without dividing by a possibly small scale.

For an original time step h the new step is a*h. The midpoint state
y+h*f(x,y)/2 maps to S(y)+a*h*g(T(x),S(y))/2 because S is affine.
The midpoint time x+h/2 maps to T(x)+a*h/2. Use the same slope
identity at this pair and the full updates agree after mapping.

Lean checks [stage_map](AffineTransfer.lean#L36) and
[step_map](AffineTransfer.lean#L43). Induction gives
[run_map](AffineTransfer.lean#L56) for any finite list of signed
increments, so it also applies to every prefix. Undo S at the end
to recover the original numerical state. Agreement does not imply
that either computation equals the true solution.

## From quadratic drag to growth

Start with y'=0.21*(2.01^2-y^2) at x=0.42 and y=1.005. Set

    X = 0.42 + 2.01*(x-0.42)
    v = 1.005 + y/2.

Then dv/dX = 0.42*v*(1-v/2.01). Substitution makes 2.01 times
the growth slope exactly half the drag slope, as verified in
[bridge](AffineTransfer.lean#L72). The [trip coordinates](AffineTransfer.lean#L85)
start at X=0.42 and v=1.5075. An end time of x=1.97 becomes
X=3.5355. Keeping the original
right-hand side at the new point breaks the first midpoint predictor
for this trip ([wrongField](AffineTransfer.lean#L79)).

The maps identify numerical states in exact arithmetic. The theorem
assumes fields defined everywhere with the displayed identity. For
a physical application check both domains at every stage. Relative
errors can change because of the state offset. Formula size, operation
counts and rounding can also change. A nonlinear chart generally does
not distribute over the predictor increment, so this argument cannot
justify transferring an arbitrary solver choice.

## Replay

From the gcc-lean-lab repository root, use the toolchain in
lean-toolchain (leanprover/lean4:v4.28.0) and compiled dependencies
from lake-manifest.json. The Mathlib revision is
8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Lake supplies the package search path.

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/AffineTransfer.lean

For a negative control in a scratch copy, replace the first stage's
drag field in wrongField with growth and add growth to the definition
list for norm_num. The two stages agree, so the inequality fails.
