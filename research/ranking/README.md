# A continuous comparison over the finite Fusion family

Use the Fusion/Optimization/README.md and sweep.py definitions from the
private archive identified below.
For each of the 2,025 shapes keep the five actual peak scores over the
whole radial interval. Keep only shapes with peak utilization below one.
For each score divide by its smallest value among those shapes. Minimize
the largest of the five ratios. The unique minimizing shape under these
assumptions is (4,4,6,7).

This is a comparison of a prescribed menu using a sufficient stress test.
It is not an optimization over unrestricted functions, a count of the
continuous Pareto set, or a dynamical stability test. The lapse and
orthonormal stress and curvature formulas are analytic inputs. Lean
checks the comparison given the bounds. Python checks their arithmetic.

## Why witnesses suffice

Use z=(r-10)/10, mass m=I_z(a,b), tilt slope magnitude T/200 with
T=d I_z(c,d)/dr. Thus 0 <= m <= 1. The supplied lapse A obeys
`A'/A = m/(r*(r-2*m))`, which lies between zero and `1/(r*(r-2))`.
Integrating back from A(20)=sqrt(0.9) gives
sqrt(1-2/r) <= A <= sqrt(0.9) < 19/20.
Use the continuous endpoint limits of the normalized expressions.
The exponent offsets are positive, so T/m' and T'/m' extend there.

In witness.py, X and Y are the two utilization terms R1 and R2 from
sweep.py. The flux squared is (E0/2)^2 A^2 max(F X^2, Y^2) with
F=1-2m/r. For a lower witness use the lapse lower bound. The untilted
terms E0 and P0 bound density and peak pressure from below. Use the
axial curvature expression dropping its last nonnegative square.
At each of 63 interior radii, exact fractions suffice. If utilization
is at least one anywhere, the shape is ineligible. A surviving witness
test alone never establishes eligibility.

All potentially eligible shapes have peaks above 0.0019, 0.000272,
0.000035, 0.0028 and 0.49 respectively. Every rival still in contention
has flux above 0.00033 or utilization above 0.61. The maxima need not
occur at a common radius. Rejecting a shape at any one point suffices.

## Upper bounds and decision

The polynomial tests certify strict upper bounds on the entire closed
interval. Clear only positive denominators. In positive(), convert power
coefficients to Bernstein coefficients, then subdivide at midpoints by
de Casteljau until every control value is positive. A depth limit fails
closed. The tests imply the following bounds.

- (4,4,6,7) has utilization below 0.534 and flux below 0.000325.
- (4,4,5,6) is eligible and has flux below 0.00030.
- (4,7,7,13) has utilization below 0.505, so is eligible too.

The supplied exact certificate in Fusion/Optimization/certify.py also
gives the first shape density below 0.002022, pressure below 0.0000381
and frame curvature norm below 0.00305. These three bounds are inputs to
the comparison. Use Warp-Fusion-Lean.zip with SHA256
e623285e2ee32881dcbe5d0265fc16e7fa7a9f3db86e67f76d73048ace6850d2.

All four nonflux ratios of the chosen shape are below 1.1. Its flux
ratio is below 1.2. A rival above the utilization threshold has a ratio
above 1.2. A rival above the flux threshold has a ratio above 1.1 and
also strictly greater than the chosen flux ratio because they share a
denominator. This proves strict comparison even without computing the
five exact minima. See Ranking.strict.

## Reproduction

Run `python -I -B witness.py` here with SymPy 1.14. From the lab root,
run `lake env lean research/ranking/Ranking.lean` with the pinned Mathlib.
These public checks take the density, pressure and frame curvature upper
bounds for (4,4,6,7) as inputs where needed. To verify those three bounds
separately, use a matching copy of Warp-Fusion-Lean.zip, which is outside
the repository. Run `python -B certify.py` in Fusion/Optimization.

A test lowering the flux ceiling
to 0.00030 for the chosen shape must fail, as must including the chosen
shape among its own rivals. The inequality argument fails if the rival
utilization threshold is relaxed to 0.50.
