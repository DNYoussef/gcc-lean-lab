# Can a refinement certify one answer?

Sometimes. Suppose a property of the equation and the numerical method guarantees
that the fine answer's absolute error is at most a known fraction q of the coarse
answer's absolute error, with 0 <= q < 1. Subtract the two computed answers in
their original units. The fine error is at most q/(1-q) times that difference
in absolute value. The exact target is unnecessary for this calculation.

The triangle inequality puts the coarse error below the change plus the fine
error. Substituting this into the assumed contraction and rearranging proves
the bound. The factor is sharp: target zero, coarse answer one, fine answer q.
If a third reading has its own justified factor r, take the smaller of two
bounds: the final pair bound, or r times the preceding pair bound.

A measured shrinkage in the differences supplies no such guarantee. Readings
0, 4d, 5d move by 4d and then d, for any positive d. A target of 5d+B+1 makes
the last error larger than any proposed nonnegative B. Only the two recorded
changes are asserted to be nonzero and strictly shrinking. Even eventual
convergence allows this error. Set every later reading equal to the target.
The next change is B+1 and all subsequent changes are zero.

## Q025. A certificate from two recorded midpoint sums

Integrate sin(x)/x over [1/100, 1/2] with uniform composite midpoint sums.
The float readings at 16, 32 and 64 panels were 0.4831136951870036,
0.4831090289765399 and 0.4831078624417859. These are physical integral
estimates. The certificate below uses no reference value for the integral.

1. Write sin(x)/x as the integral of cos(tx) for 0 <= t <= 1. Its negative
   second derivative is the integral of t squared times cos(tx). Since
   7/8 <= 1-(tx)^2/2 <= cos(tx) <= 1, this curvature lies between 7/24 and
   1/3 throughout the interval.
2. On a panel of width h, Taylor's bounds about the midpoint put the midpoint
   overestimate between (7/24)h^3/24 and (1/3)h^3/24. The linear term
   integrates to zero. All panels err in the same direction. Summing them
   gives the same curvature bounds times D = (b-a)^3/(24 n^2). Doubling the
   panel count divides D by four, so the new error is at most 2/7 of the old.
3. Allow 1e-14 absolute readout error at each level. This allowance can be
   checked using exact rational midpoints for the written endpoints: bracket
   sin(x)/x between its alternating Taylor sums through x^14 and x^16,
   multiply by the rational panel width and sum. At all three levels that
   entire enclosure lies within 1e-14 of the displayed binary64 reading.
4. For coarse and fine readings x and y with readout allowances u and v,
   the certified radius is (q*(abs(y-x)+u)+v)/(1-q). A positive lower bound
   for the target magnitude is abs(y) minus the radius. Dividing the radius
   by this lower bound gives a relative bound without knowing the target.

| Final panel count | Absolute error at most | Relative error at most |
| ---: | ---: | ---: |
| 32 | 1.867e-6 | 3.864 ppm |
| 64 | 4.667e-7 | 0.966 ppm |

Thus the 32-to-64 refinement certifies the 64-panel answer at one part per
million. The bound from 16 to 32 leaves the 32-panel answer undecided at that
tolerance. The curvature argument applies to this integrand on this interval.

## What Lean checks

[Refinement.lean](Refinement.lean), module `Connections.Refinement`, proves
bounds on real numbers. `pairBound` and `tripleBound` take contraction of the
actual errors as a hypothesis. `pairSharp` proves sharpness. `roundedPair`
allows absolute discrepancies between reported and exact discretizations,
and `relativeOfAbsolute` converts an absolute bound to a relative one.
`smallChanges` constructs the shrinking-difference counterexample.

For Q025, `fromCurvatureBounds` proves the algebra that takes the stated
coarse lower error and fine upper error to the factor 2/7. The integral
identity, differentiation under the integral, Taylor estimates, and
alternating-series enclosure in the worked example are handwritten
mathematics. Lean assumes these error inequalities. It does not evaluate
sin, integrate, execute the solver, or verify the floating-point readings.

From the repository root, with its locked dependencies installed, run:

```text
lake env lean -j1 -DwarningAsError=true parts/connections/Connections/Refinement.lean
```

The repository uses Lean 4.28.0 and Mathlib v4.28.0, revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The file imports only Mathlib.

## Reproduce the numerical check

Run this block as a Python 3 script. It needs only the standard library and
binary64 floats for reading the three printed decimals. All subsequent
arithmetic is rational, including the decimal interval endpoints. For each
reported reading it verifies the 1e-14 allowance against the exact midpoint
sum enclosed from the formula. It then checks the released bounds. This
checks the total observed rounding discrepancy on these three readings;
it supplies no general per-operation guarantee for other implementations.
It needs neither an atlas file nor a reference value for the integral.

```python
from fractions import Fraction as F
from sys import float_info

if (float_info.radix, float_info.mant_dig) != (2, 53):
    raise ValueError("binary64 readings required")

def sinc_bounds(x):
    term = total = F(1)
    for j in range(1, 9):
        term *= -x*x / ((2*j)*(2*j+1))
        total += term
    return total - term, total  # sums through powers 14 and 16

def check_reading(n, value, allowance):
    a, b = F(1, 100), F(1, 2)
    h = (b-a)/n
    low = high = F(0)
    for i in range(n):
        lo, hi = sinc_bounds(a+(i+F(1, 2))*h)
        low += h*lo
        high += h*hi
    if not value-allowance <= low <= high <= value+allowance:
        raise ValueError("midpoint sum outside reading allowance")

rows = [(16, "0.4831136951870036"),
        (32, "0.4831090289765399"),
        (64, "0.4831078624417859")]
limits = {32: ("1.867e-6", "3.864"), 64: ("4.667e-7", "0.966")}
q, u = F(2, 7), F(1, 10**14)
previous = None
for n, text in rows:
    reading = F.from_float(float(text))
    check_reading(n, reading, u)
    if previous is not None:
        radius = (q*(abs(reading-previous)+u)+u)/(1-q)
        lower = abs(reading)-radius
        if lower <= 0:
            raise ValueError("target magnitude lacks a positive lower bound")
        ppm = 10**6*radius/lower
        abs_limit, ppm_limit = map(F, limits[n])
        if radius > abs_limit or ppm > ppm_limit:
            raise ValueError("printed bound too small")
        print(n, format(float(radius), ".12g"), format(float(ppm), ".12g"))
    previous = reading
print("Q025_CHECKED")
```

The last two numerical lines give absolute and relative bounds before
rounding them upward for display:

```text
32 1.86648420348e-06 3.86349934008
64 4.66613919606e-07 0.965859607276
```
