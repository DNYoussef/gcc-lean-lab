SOURCE 7fe19d6b4e1076c957cf903bdc7d2bde07b51a38615058766f04c5e4e58082b8

Shared-chart classification from one translation and one contraction

For global real charts, one translation and one contraction characterize affine transitions under local boundedness. The revised assumptions allow an offset in the contraction law and require boundedness on one open interval in place of continuity at a point.

**Lean theorem target.** Let H be a function from the reals to the reals, bounded in absolute value on some nonempty open interval with finite endpoints. Fix a nonzero real step a and a real factor r whose absolute value lies strictly between zero and one. Then H is affine with nonzero slope if and only if there exist real numbers b, s, and t, with b nonzero, such that for every real x, adding a to x adds b to H(x), and H evaluated at r times x equals s times H(x) plus t. Every witness has b equal to a times the slope, s equal to r, and t equal to one minus r times H(0), with the subtraction performed before multiplication.

**Proof.** An affine function of nonzero slope satisfies both laws with the stated witnesses. For the other direction, the contraction law at zero determines t as one minus s, multiplied by H(0). Thus subtracting H(0) from H gives a function G with the same translation law and a contraction law with zero offset. Also s is nonzero. If s were zero, G would vanish at every real input because multiplication by r is onto, contradicting the nonzero translation increment.

For each nonnegative integer n, the step a times the nth power of r has increment b times the nth power of s for G. Apply the translation law at x divided by the nth power of r, then apply the contraction law n times to both terms. Choose n so that the absolute value of the resulting step d is smaller than the length of the bounded interval. Write c for the corresponding increment divided by d. Both numerator and denominator are nonzero.

Subtract c times x from G(x) to obtain F. The translation identity makes d a period of F. Every real input differs from a point of the interval by an integer multiple of d, so the bound for F on that interval gives a global bound. The contraction identity gives
`F(r*x) - s*F(x) = c*(s-r)*x`.
The left side is bounded globally, forcing s to equal r. Now F at x divided by the nth power of r equals F(x) divided by that same power. Global boundedness forces F(x) to vanish for every x. This gives the claimed affine formula and determines b.

**Negative test.** Extend 1 and the square root of 2 to a basis of the reals over the rationals. Double the coefficient of the square root of 2 and leave all other coefficients unchanged. This bijection satisfies unit translation and halving, yet fixes 0 and 1 while moving the square root of 2. It fails the interval boundedness hypothesis by the theorem.

**Source linkage.** The excerpt's `razor_add` and `razor_mul` motivate the translation and contraction tests. This gives a conditional converse for global real chart transitions. The supplied description of `OB/Port.incompatible` concerns its specific fusion and carry laws.
