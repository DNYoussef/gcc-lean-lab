# What a matched clock bounds

At a single point, take a future-directed motion satisfying the causal
inequality below. When the clock and radial coefficients satisfy the
matching condition, elapsed coordinate time grows at least as fast as
spatial distance. Equality is possible even for motion with positive speed.

Let A be the positive lapse, q a positive radial factor at most one, and c
a signed clock tilt. Along a parametrized motion, let e be the spatial
speed, x the velocity component along the tilt, u the radial component,
and dt the rate of coordinate time. Use units with light speed one. The
algebra needs only the following conditions on these real numbers.

~~~text
matching       1 + abs(c) <= q/A
component      abs(x) <= e
future         dt - c*x >= 0
causal         e^2 - u^2 + (u/q)^2 <= A^2 * (dt - c*x)^2
~~~

Since q is at most one, dividing the radial component by q can only
increase its square. The future condition lets us take the nonnegative
square root on the time side. This gives e <= A*(dt - c*x).
The component bound puts the largest possible tilt contribution at
abs(c)*e. Combining it with matching gives the stronger bound
A*e + (1-q)*e <= A*dt, hence e <= dt.

## What changes without matching?

Set both A and q to one, take c = 1/4, and move with e = 1, x = -1 and
u = 0. With dt = 3/4 the future condition holds and the causal inequality
is an equality. Yet the displayed clock rate of 3/4 is below the spatial
speed of one. This example violates matching. With zero tilt instead and
dt = e = 1, the same coefficients satisfy matching and attain equality.

This is a pointwise comparison under an assumed clock convention. A bound
on a whole trip also needs a consistently matched clock along the path and
hypotheses for integrating the rates. The inequality alone establishes
neither the existence of a physical shell nor a travel time for one.

## Check the result

The [Lean source](WarpBounds.lean) contains the bound and the explicit
counterexample. In a checkout with Lean 4.28.0 and its pinned Mathlib, put
the source at `parts/connections/Connections/WarpBounds.lean` and run
the following from the project root.

~~~text
lake env lean -DwarningAsError=true parts/connections/Connections/WarpBounds.lean
~~~

The final two commands in the source report the axioms of both declarations.
