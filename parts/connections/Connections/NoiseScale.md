# When a midpoint looks informative

A Newton seed at the midpoint of a bracket is half a bracket width
from either end. Twice its distance to the nearer end divided by the
width is therefore always one for positive width. Lean proves this
[identity](NoiseScale.lean#L10) in real arithmetic.

Try these invented brackets in Python with ordinary binary64 floats.

    for a,b in [(0.1,0.2),(1.0,3.0)]:
        seed = (a+b)/2
        print(2*min(seed-a,b-seed)/(b-a))

The displayed margins are 0.9999999999999998 and 1.0. A test for
exact equality of the computed values would retain the column.

## Two training points can switch places

Use squared Euclidean distance. Take one useful coordinate with
training values -1 and 1, query -1/2. Its training mean is zero and
population standard deviation is one. Squared distances are 1/4
to the first point and 9/4 to the second. The first point wins.

Now give those same points margins 1-2k and 1, and the query margin
1. Take any tiny positive k, for example 2 to the power -53 in the
bracket example. The training mean is 1-k and the [population standard deviation](NoiseScale.lean#L49) is k. The standardized
margins are -1 and 1, with query 1. Add four to the first distance
and zero to the second. Now 17/4 loses to 9/4. Lean checks the
[strict reversal](NoiseScale.lean#L56). The exact constant version
drops the column entirely, avoiding division by zero.

## Why making the noise smaller need not help

Apply one common offset and positive multiplier to this column in
training and at query time. The training mean changes by the same
affine map. Lean proves that [subtracting this mean](NoiseScale.lean#L69)
leaves just the multiplier on each deviation.
Their squares take its square, so the [spread](NoiseScale.lean#L20)
takes the multiplier for any fixed positive variance divisor.
A standardized difference divides two quantities scaled by the same
factor. Every [distance](NoiseScale.lean#L32) stays unchanged, hence
so does the [nearest set including ties](NoiseScale.lean#L41).
The other coordinates and their contributions are held fixed.

[nearestFitted](NoiseScale.lean#L81) puts the steps together.
Start with a nonempty finite training set and a column with positive
fitted spread. Compute the spread again from the changed training
values using the same divisor. For each candidate, being nearest
before the change is equivalent to being nearest after it. The
comparison ranges over all candidate indices. Take those indices
to be the training examples when searching just the training set.
The query and every candidate must undergo the same change.

Fit the scale and any column selection on training inputs alone for
an inductive comparison. Otherwise the questions being evaluated
can change the metric. That separation still allows training
roundoff to set the scale. Check for identities first. If the seed
is always a midpoint in the intended population, omit this descriptor
or encode its exact constant. Reconsider it for off-center seeds.
For a genuinely variable feature, compare its spread with a justified
measurement or arithmetic uncertainty before scaling.

The proof uses real arithmetic on supplied feature values. It does
not model how rounding generates them. Recomputing at a different
precision may change the pattern of deviations or remove them entirely.
No observed change in a particular search or test score follows.

## Replay

From the gcc-lean-lab repository root, use the toolchain in
lean-toolchain (leanprover/lean4:v4.28.0) and compiled dependencies
from lake-manifest.json. The Mathlib revision is
8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Lake supplies the package search path.

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/NoiseScale.lean

For a negative control in a scratch copy, reverse the second comparison
in reversal. The proof reduces the claim to False.
