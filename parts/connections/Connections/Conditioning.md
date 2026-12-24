# When does a small chart error mean a small physical error?

A transformed slope close to one is only half a check. The same chart
can compress two physically different answers into almost the same
number. Check the cost of decoding before deciding that a small chart
residual meets the original tolerance.

## Two checks in different places

Take a solution y of y'=f(y) from time s to time t, with s <= t.
Write z for the scalar chart, g for its derivative, p for y(t) and
q for the proposed physical endpoint. Suppose the following hold.

1. Along the true trajectory, the absolute difference between g*f and
   one is at most d.
2. Across the entire interval joining p to q, the same difference is
   at most e < 1, and |f| is at most M.
3. Re-encode q. Its distance from z(y(s)) + (t-s) is at most r.
   Include any errors in that comparison when supplying r.

The endpoint error in the original units is at most

    M * (r + d*(t-s)) / (1-e).

This is an absolute bound. To claim relative accuracy, divide by a
strictly positive lower bound for |p|. Use an independently justified
enclosure if p is unknown. Checking the derivative only at q does not
certify the interval. The result is conditional on differentiability
throughout the stated sets, including endpoints. It need not hold
between different branches of the same formula.

**By hand.** The derivative of z(y(u))-u lies between -d and d. Its
total change is at most d times the elapsed time by the mean value
theorem. Add r by the triangle inequality. This bounds the distance
between z(p) and z(q). On the joining interval, M times |g| is at
least |g*f|, which is at least 1-e. Apply the mean value theorem to
z itself between p and q. This gives the claimed factor even for a
decreasing chart. The case p=q needs no division.

## A sharp example with a slightly wrong slope

Take constant field 2 and chart z(x)=0.45*x. From state 1 after one
unit of time, the true state is 3. A unit-speed update followed by
a chart error of +0.01 gives target 0.45 + 1 + 0.01 = 1.46. Decoding
gives 146/45. The physical error is 11/45. The bound is exactly

    2 * (0.01 + 0.1) / 0.9 = 11/45.

Even without that last error the assumed unit speed drifts. This
example models the decision to replace a nearly constant slope by
one. It is not the error of a method using the actual constant 0.9.

## Even exact unit speed has a limit

On the positive half-line set z(x)=x^2 and f(x)=1/(2*x). The speed
product is exactly one. Between p and 2p the physical distance is p
but the chart distance is 3*p^2. At p=0.001 the relative physical
error is 100 percent with a chart residual of only 0.000003.
For any proposed nonnegative multiplier C, take p=1/(3*C+1).
For this p, C times the chart distance 3*p^2 is strictly less than
the physical distance p. No uniform
absolute multiplier works all the way down to zero. On a branch
bounded away from zero, the field bound restores the guarantee.

## Reading the results

[Conditioning.lean](Conditioning.lean), namespace Connections.Conditioning,
proves localBound, transfer, drift and endpoint. Theorems squareChart
and noUniform prove the last example. The constant-field arithmetic
is worked above. These are real inequalities. They supply neither a
floating-point error model nor a ranking of numerical solvers.

- Jane Grossman, Michael Grossman and Robert Katz, The First Systems
  of Weighted Differential and Integral Calculus (July 1980 printing),
  section 2.1, printed page 11, and section 2.6, printed pages 19-20,
  measure input with a positive density. If z is that accumulated
  measure, g is the density. With f=1/g the transfer bound uses a
  lower density bound through M. A global inverse is unnecessary for
  this interval calculation. See parts/gk/GrossmanKatz/Weighted.lean,
  hasDerivAt_inverse and hasD_iff_reparam, for the lab's local derivative
  and global reparameterization statements.
- In parts/connections/Connections/ExactChart.lean, IsExactChart.sub_eq
  gives exact unit advance with the reciprocal derivative. Here d and
  e can be nonzero, and the question is what a physical candidate
  inherits from its measured residual. Both arguments use Mathlib's
  exists_hasDerivAt_eq_slope.

Use Lean 4.28.0 with the lab's pinned Mathlib. From the project root,
run the following command.

~~~text
lake env lean -j1 -DwarningAsError=true parts/connections/Connections/Conditioning.lean
~~~
