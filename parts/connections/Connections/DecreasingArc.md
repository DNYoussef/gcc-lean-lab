# How can one midpoint step follow a curved arc?

Start at time 0.20 with height 2.70. Let the slope be minus 0.15
times time divided by height. Find the positive height at time 0.56,
keeping heights between 0.01 and 12.

A clue is the height in the denominator. Differentiating the square
of the height multiplies the slope by twice the height. The denominator
cancels. In ordinary time x, the rate of change of squared height is
now -0.30*x. **The rate is linear in time.** Its average over the
interval equals its value at the midpoint. The rate would be constant
per unit of squared time, but the calculation here keeps ordinary time.

## Work the step

- The initial square is 7.29. The initial slope of the square is -0.06.
  A half step of length 0.18 predicts a square of 7.2792.
- Take its positive square root before evaluating the slope again.
  At time 0.38 the slope of the square is -0.114. The height cancels
  again, even though the predictor only approximates the midpoint.
- The final square is 7.29 - 0.36*0.114 = 7.24896. The answer is
  the positive square root of 7.24896.

[exampleSquares](DecreasingArc.lean#L83) checks the two computed
squares as exact decimal rationals.

## Check the branch before cancelling

Write y for the starting height at a. For a slope of -k*x divided by
the current height, direct integration of the rate of squared height
gives the following candidate for the squared height.

    z(x) = y^2 - k*(x^2-a^2)

Assume 0 <= a < b, k >= 0, 0 < y <= hi and 0 < lo. Check that z(b)
is at least lo squared. Then z(x) stays between z(b) and y squared
throughout the interval. The [path theorem](DecreasingArc.lean#L33)
checks that its positive square root stays in bounds and satisfies
the original differential equation.

The [midpoint calculation](DecreasingArc.lean#L17-L20) still divides
by the predicted height. Its predicted square y^2-k*a*(b-a) lies
below or at the initial square and differs from the final square by
k*b*(b-a), possibly zero. Hence the predicted height is also safe.
The [step theorem](DecreasingArc.lean#L56) checks the initial condition,
the predictor bounds and exact recovery of the stated solution at b.

This constructed example uses the chain rule and elementary algebra.
The proof gives no floating-point guarantee or comparison of cost.
At height zero the original division would be undefined.

## Replay

From the gcc-lean-lab repository root with Lean 4.28.0 and compiled
dependencies from lake-manifest.json, use Mathlib revision
8f9d9cff6bd728b17a24e163c9402775d9e6a365 and run

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/DecreasingArc.lean

In a scratch copy, change the sample time a+(b-a)/2 in finish to a.
The equality of the final squares in step should fail.
