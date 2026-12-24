SOURCE 8b5ea8f39382b589828b0e8cba1288fd055e2671229ed68e80e2e679bb01bd55

The general criterion is spectral. In finite dimension let A be a real
symmetric operator. An orthogonal projection P is a real polynomial in A
exactly when P acts as either zero or the identity on each whole eigenspace
of A. Indeed, a polynomial is scalar there and an idempotent scalar is
zero or one. Conversely, interpolate these values at the distinct eigenvalues.
The resulting polynomial agrees with P on an orthonormal eigenbasis.
For a commuting family of real symmetric matrices this says that two
joint modes with the same observed eigenvalue cannot be separated by A
alone. The following example also asks for minimum degree.

E8 contact and orthogonality together recover every mode at degree two

Let C and O be the E8 root adjacencies for inner products one and zero. Each joint eigenspace projector has minimum total polynomial degree two in C and O. In C alone, each requires degree four.

Use the 112 roots with two independently signed unit entries and the 128 vectors with all entries plus or minus one half and an even number of minus signs. Let G be their Gram matrix and H its entrywise square. Pairing each root with its negative gives G = 4I + 2C on odd functions and H = 8I + 2C on even functions. G kills even functions and H kills odd functions.

Summing over roots, each coordinate has second moment sum 60 and fourth moment sum 36. Each pair of distinct squared coordinates has product sum 12. These follow by counting the two root types. Mixed moments with an odd exponent vanish by flipping that coordinate and a coordinate with even exponent. Thus the linear feature frame operator is 60I. The quadratic feature frame operator on symmetric matrices sends X to 24X + 12 trace(X)I, by the fourth moment sums. A feature Gram matrix shares its nonzero eigenvalues with its frame operator. Consequently C has odd eigenvalues 28 and -2 and even eigenvalues 56, 8 and -4. The eigenvalue 56 belongs to constants, since the trace feature is constant on the roots.

O kills odd functions. On even functions, O = J - 2I - 2C, where J is the all-ones matrix. The even eigenvalue pairs are therefore (56,126), (8,-18), and (-4,6). They are noncollinear and have nonzero O coordinates. Dividing the evaluation rows for O, CO, and O squared by their O coordinates gives an invertible affine evaluation matrix. These three polynomials can correct arbitrary even values after an affine polynomial in C fits the two odd values.

Negative test. An affine polynomial vanishing at the three even points is identically zero. One vanishing at both odd points is a multiple of O and cannot isolate one even point. Orthogonality alone merges the odd modes. In C alone, each projector polynomial needs four distinct zeros, and interpolation attains degree four.

Lean target. For the two real adjacency matrices on the coordinate roots above, every joint eigenspace orthogonal projector is represented by a bivariate polynomial of total degree two, and none is represented at degree at most one.

This sharpens the single-observation comparison linked to SV/Verify.py, R/Repair, and IV/Links in the first excerpt.
