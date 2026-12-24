# When can one midpoint be enough?

A straight line has the same value at its midpoint as its average over
the interval. [Midpoint.lean](Midpoint.lean) checks this for a single
step and a finite sum. A quadratic supplies a counterexample. Reversing
the endpoints reverses the signed integral.

[Square.lean](Square.lean) starts with a positive state whose derivative
is proportional to time divided by the state. Squaring the state cancels
that denominator. The transformed derivative is linear in time. Recovering
the original state also requires choosing the positive square root.

These statements use exact real arithmetic. Return to the original units
before comparing [numerical errors](../powers/README.md).
