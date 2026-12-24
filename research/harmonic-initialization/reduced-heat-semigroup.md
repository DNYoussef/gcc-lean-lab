SOURCE 2ea7000bc6442ac03633f2ef3a9798c96a424064c623a7831c30f44bd342ee4c
# When harmonic initialization gives a semigroup

Take a finite connected graph with positive edge weights and nonempty retained and hidden vertex sets. Write its Laplacian blocks as A, C, C^T, D, with D hidden. The hidden block is positive definite because zero energy with zero retained values forces every value to vanish.

For retained values x, completing the energy square gives the harmonic extension h=-D^(-1)C^T x and minimum energy x^T S x, where S=A-CD^(-1)C^T. Minimizing again subject to a unit difference between two retained vertices preserves the reciprocal minimum, their effective resistance.

The discrete minimum principle makes D^(-1) entrywise nonnegative. A negative minimum for Dv>=0 would propagate to the zero boundary. Thus S has nonpositive off-diagonal entries, and harmonic extension of constants gives zero row sums. Along Mx'=-Sx, for any positive diagonal retained mass M, the derivative of the mass-weighted sum of phi(x_i) is the negative sum over unordered pairs of
(-S_ij)(x_i-x_j)(phi'(x_i)-phi'(x_j)).
Every differentiable convex phi therefore gives monotonicity, including relative entropy for positive densities and uniform masses.

Zero hidden mass enforces y=h. With positive diagonal hidden mass N, put q=y-h and T=M^(-1)S. The block equations give Mx'=-Sx-Cq and q'=-N^(-1)Dq+D^(-1)C^T x'. Integrating the second equation gives initial forcing -C exp(-N^(-1)Dt)q(0) in Mx', plus the negative convolution of x' with kernel C exp(-N^(-1)Dt)D^(-1)C^T.

**Lean theorem target.** Under these hypotheses, the retained solution operators for harmonic initial hidden values form a semigroup exactly when C^T T=0.

Their derivative at zero is -T, so a semigroup must have second derivative T^2. The block equations give the excess M^(-1)CD^(-1)C^T T. Its vanishing forces C^T T=0 by positive definiteness of D^(-1). Conversely, that condition makes x'=-Tx and q=0 solve both equations, so uniqueness gives the semigroup.

**Negative test.** Retain the endpoints of the unit-weight three-vertex path and give the middle vertex unit mass. Equal endpoint masses give a semigroup for harmonic starts. Endpoint masses 1 and 2 give second-derivative excess (1/4,1/8) at x=(1,-1), ruling it out.

U/HarmonicTrace motivates the energy reduction, U/GasketRepair the entropy question, and G/GKRelatives/Resolvent the evolution-level elimination.