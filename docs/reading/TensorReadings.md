# Four views of a quartic

How many times must you turn a measuring frame to determine every
homogeneous quartic in eight real variables? With the E8 frame below,
**three views always miss something. Four carefully chosen views suffice.**
The second claim has a reproducible integer certificate. Neither claim
says how well a noisy reconstruction will work.

A view records the value at 120 unit directions, one from each opposite
pair of E8 roots. A quartic takes the same value at both ends. Rotate the
entire frame orthogonally for each view. For gains, measure readings by
Euclidean length and coefficients by the Frobenius length of the symmetric
tensor, counting all ordered entries.

## Why the first 360 readings can still fall short

A quartic has 330 coefficients. Each view measures the same 36-dimensional
space of squared radius times a quadratic, so each additional view can
contribute at most 84 new dimensions. Three views cover at most 288,
leaving at least 42 invisible.

[OrientationBound.lean](https://github.com/DNYoussef/gcc-lean-lab/blob/f8bceed8973ec388c4cb4a643e57315d9a024a58/parts/connections/Connections/FisherOrientation/OrientationBound.lean#L173-L207)
proves in `e8_four_orientations_needed` that a spanning collection needs
at least four views if every row span contains the shared space.
The separate `e8_numbers` checks the arithmetic that 36 plus three
times 84 gives 288. The rank bound for three views follows from the
dimension argument above. The Lean file does not construct the E8 frame
or certify the example below.

Here is how to check the shared space. For one view, form two matrices by
taking one row per direction, its tensor square in one and its fourth
tensor power in the other. Each entry of the quartic row Gram matrix is
the square of the corresponding quadratic entry. Distinct lines have
squared inner product zero or one quarter. Thus the quartic Gram matrix
is one quarter of the quadratic Gram matrix plus three quarters of the
identity.

The [example program](../examples/Orientations/check.py) checks all
pairwise products on a basis of 35 trace-free quadratics and the identity.
The quadratic readings have squared gains 3 and 15 on these orthogonal
parts. Multiplication by squared radius preserves readings on unit vectors
and multiplies squared tensor lengths by 2 and 10/3 respectively.
The lifted parts therefore contribute squared gains 3/2 and 9/2.
These exactly exhaust the quartic Gram matrix on the quadratic output
space. Subtracting their contribution leaves three quarters of projection
onto its 84-dimensional complement. Hence the other input directions
have outputs orthogonal to the lifted readings. The lifted space is
perpendicular to the kernel and lies in the row span. Rotation preserves
that space.

To compare with the Lean hypothesis `hQ`, group ordered tensor entries
that differ only by a permutation. Each group gives one monomial.
In the polynomial expansion of a fourth power its coefficient is the
monomial value times the number of orderings. Dividing each column by
its count gives the evaluation rows. This same invertible change in all
views carries the shared space into every row span and keeps its dimension
at 36.

## Construct four that work

1. Use each pair of coordinate positions in order. Put 2 in the first
   position and 2 then -2 in the second, with zeros elsewhere. Add
   every vector of signs starting positive with an even number of minus
   signs, ordered lexicographically with positive first. Divide all 120 vectors by the square root of eight.
2. Keep this first view. For the next three start afresh with the same
   vectors. Use the hexadecimal codes 123456, abcdef and 314159.
   Number axes from zero. In three successive layers pair axes differing
   by flipping the bit of value 1, then 2, then 4, in increasing order of
   the smaller index. Read each code in base four, least significant
   digit first, one digit per pair. Digits 0 through 3 select the cosine
   and sine numerators (3,4), (4,3), (3,-4), (4,-3). Divide by five.
   Rotate from the lower axis toward the higher for positive sine.
3. Evaluate all 330 degree-four monomials in lexicographic order of their
   four nondecreasing indices. For rank only, strip the vector denominators.
   This rescales rows by nonzero factors. Tensor multiplicities similarly
   rescale columns. These changes need not preserve conditioning.

From the repository root run the following with Python 3.10 or later.

    python -I -B docs/examples/Orientations/check.py

Run without `-O` so the checks are active. Expect three PASS lines ending
with `PASS rank 330, determinant 40 modulo 1009`. A traceback means failure.

The [selected rows](../examples/Orientations/minor.json) use zero-based
indices into the four successive blocks. The determinant of that integer
minor is **40 modulo 1009**. A zero integer could not give this residue.
The real rank is therefore 330. Four identical views and a deliberately
duplicated selected row give zero through actual repetition. A zero residue
alone would be inconclusive.

## What changes with the input

Take squared radius times the difference of the first and last coordinate
squares. Its squared tensor length is 4 and its squared reading length
is 6 per view. The same gain ratio holds for differences of equal-trace
quadratics. The radial quartic instead gives 120 divided by 80/3, or
9/2. Dropping the equal-trace assumption changes the answer.

A unit direction invisible to the first three views lies in the complement
of the common space. Its fourth squared reading length is at most 3/4.
A unit radial direction gives 18 across four views. Every injective stack
of four thus has condition number at least the square root of 24, about
4.90. This is a lower bound. The program does not compute the condition
number of this stack, establish equality or settle recovery on more
restricted input sets.

The [public draft](https://github.com/DNYoussef/gcc-lean-lab/blob/f8bceed8973ec388c4cb4a643e57315d9a024a58/research/e8-tensor-readings/conditioning-and-orientations.md?plain=1#L4-L16)
gives the proposed gains and bound in lines 4-16. The
[Lean file header](https://github.com/DNYoussef/gcc-lean-lab/blob/f8bceed8973ec388c4cb4a643e57315d9a024a58/parts/connections/Connections/FisherOrientation/OrientationBound.lean#L39-L42)
reports a previous private rank certificate. The example program checks
the rotations, selected minor and residue without that private script.
The integer check and geometric argument are separate
from the Lean theorem. No novelty claim is intended.
