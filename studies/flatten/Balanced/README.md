# A best additive fit on a whole rectangle

Take any real-valued function H on a closed rectangle. Its rectangular increment
is the sum at the lower-left and upper-right corners minus the sum at the other
two. If every positively oriented subrectangle has nonnegative increment, the
smallest possible uniform error when fitting H by a function of x plus a
function of y equals one quarter of the whole rectangle's increment. The fit
attains that error. This includes rectangles of zero width or height, where the
answer is zero. No continuity or differentiability assumption is needed.

## How to construct the fit

For each x, average the two boundary values directly below and above it. For
each y, average the boundary values to its left and right. Add the two averages
and subtract the mean of the four corners. At any point, draw the horizontal
and vertical lines through it. Four times the remaining error equals the sum
of the lower-left and upper-right subrectangle increments minus the other two.
All four increments are nonnegative and their total is the full increment.
This bounds the absolute error everywhere. The corners attain the bound with
alternating signs.

Subtracting any pair of single-variable functions leaves the corner increment
unchanged. An absolute error bounded by e at the four corners therefore forces
the absolute increment to be at most 4e. This proves optimality against every
additive fit, including fits built with full knowledge of the interior.

## Applying it to a log slope

For the field F(x,y) = k*x - y^2, use H = log(abs(F)). The proved specialization
assumes k >= 0, y >= 0 throughout, and F strictly positive throughout or strictly
negative throughout. On each subrectangle [u,v] by [w,z], the difference between
the two diagonal products of F is k*(v-u)*(z-w)*(z+w). Both products are
positive, so the logarithm preserves their order. This verifies the hypothesis
without integration. The fixed sign of F alone does not imply this direction.
On [8,9] by [-2,-1] with k = 1, F stays positive but the diagonal product ratio
is 32/35.

Four corner values give the optimum error once the increment condition is
proved. The fitting functions themselves use boundary values along all four
edges. To realize them as independent changes of time and state, exponentiate
the fitted log derivatives with their appropriate signs and integrate. Applying
the inverse maps can add further work. The bound concerns the transformed log
slope. It establishes neither the work to realize those maps nor a numerical
solver's endpoint error.

## Replay

From this folder, run [verify.py](verify.py) with Python 3.10 or newer.
Leave assertions enabled. Replace the two paths with local files.

```
python -I -B verify.py --manifest "path/to/packages.json" --lean "path/to/lean"
```

Use Lean 4.28.0. The JSON index has a `packages` list with `name` and `dir`
for Mathlib and the eight dependencies listed in the checker's `PINS`. Use
absolute paths to ordinary Git checkouts with a local `.git` directory
and prebuilt libraries in `.lake/build/lib/lean`. The checker compares
checkout revisions, runs one Lean job at a time in a temporary directory
here and checks the seven axiom reports for proof placeholders.

[Balanced.lean](Balanced.lean) proves the optimum and the log slope
application. [Wrong.lean.control](Wrong.lean.control) tries to certify
error one fifth for H(x,y) = x*y on the unit square. The optimum is one
quarter. The checker requires Lean to reject the false application, and
tests its compiler version check against a modified version string. Look
for `FALSE_FIFTH_REJECTED`, `WRONG_COMPILER_VERSION_REJECTED` and
`BALANCED_RECTANGLE_VERIFIED`.

The [four sample proof](../Rectangle/README.md) measures relative error
after positive row and column scaling.
