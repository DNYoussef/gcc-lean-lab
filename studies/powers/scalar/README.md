# When does the midpoint error cancel?

For a single real state whose rate depends only on that state, **look at the fifth power of the rate**. If its graph against the state is a straight line, the cubic part of the explicit midpoint error vanishes throughout the interval. A horizontal line counts. Seeing cancellation at one starting point is insufficient.

## Read the four checks in this order

1. [Coefficient.lean](Coefficient.lean) connects the calculation to an actual solution. Explicit midpoint predicts the halfway state using the initial rate, then applies the rate there for the full step. Compare the exact endpoint minus this estimate as the step varies from zero. The values and first two derivatives agree at zero. In `localCoefficient`, the third derivative difference divided by six gives the cubic coefficient. This assumes a local solution, two derivatives of the rate on an open interval and continuity of its second derivative at the starting state.
2. [ScalarLaw.lean](ScalarLaw.lean) gives the interval test. For a twice differentiable rate on a connected open interval, `zero_iff_affine` proves both directions of the straight-line rule. The identity behind it is that the second derivative of the fifth power equals 120 times the squared rate times the cubic coefficient. The proof handles a zero rate separately.
3. [Consequences.lean](Consequences.lean) explains why cancellation alone cannot justify calling the step exact. Under the straight-line condition, an interior zero of the rate forces it to vanish throughout. With a third derivative at the point, `quartic_eq` simplifies the defined fourth-order expression to the rate times the cube of its derivative divided by eight. For a nonhorizontal line, `quartic_sign` shows this is nonzero. These are identities for that expression. The file does not derive it from a fourth derivative of the endpoint error.
4. [Primitive.lean](Primitive.lean) shows what the change of state already encodes. Assume a differentiable change at the point, the chain-rule relation between the nonzero rates there, and a nonhorizontal fifth-power line along the change nearby. Then `primitive` constructs a quantity whose derivative with respect to the original state is the reciprocal of the original rate. For a constant nonzero transformed rate, `constant` simply divides the changed state by that rate.

## What to check before using it

For example, on positive states the fifth root of the state passes the line test. At state one its derivative is one fifth, so the fourth-order expression is one thousandth. The cubic cancellation and this nonzero value coexist.

Where the reciprocal derivative holds along a solution, that quantity advances one unit per unit of time. Recovering the original state can still require solving another equation. These proofs supply no general inverse, solution existence theorem, accumulated error bound, rounding guarantee or cost ranking.
