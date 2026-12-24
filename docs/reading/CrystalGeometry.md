# When local geometry hides a difference

With the origin fixed, two missing lattice sites can be nearest
neighbors in two different ways. Two triangles can share an edge that
looks easy to flip, yet the surrounding mesh can forbid the move.
In both problems, first decide what the change must preserve.

## Can the two vacancies be matched?

In the [placement question](../../research/crystal-vacancies/two-vacancy-placements.md)
(lines 4-14), one signed permutation of the three coordinates must move
both points. The points may exchange places. The origin stays fixed.

Start at (1,2,3). Try (2,1,3) and (1,3,2) as partners. Each is one
face-centered cubic lattice step away, with squared Euclidean distance
two. The first pair shares an unchanged magnitude of three. The second
shares one. Swapping the endpoints cannot remove that distinction.

For each axis record both magnitudes and whether the coordinate product
is positive, negative or zero. Compare the three records without regard
to axis order. Also try reversing *all* endpoint records together.
Matching records tell you which axes to pair. Match the first nonzero
entry by a sign change. The product sign then forces the other entry
when both are nonzero. This also works with zero or repeated magnitudes.
The placement draft gives a written argument for this rule. It remains
a Lean target. The checker compares the rule with all signed permutations
on the orbits of (1,2,3) and (0,1,1).

For three distinct nonzero magnitudes there are 48 ways to place a
point and only the identity fixes it. Fixing the first leaves 47 possible
partners. Exchanging the points inverts their relative transformation.
Nineteen nonidentity transformations are their own inverse. The other
28 form 14 pairs. That gives **33 placements**. The count need not hold
when a point has additional symmetries.

[VacancyReading.lean, lines 28-65](../../research/crystal-vacancies/VacancyReading.lean#L28-L65)
tests a shorter reading. On each axis multiply the two entries by each
other and by the sum of their squares. Add across axes. For our examples
the totals are 182 and 158. Across this orbit the reading separates
all 33 placements, while distance gives only 23 values.

Change the base to (1,3,8). The partners (8,3,1) and (-8,-1,3) both
give 1202, despite squared distances 98 and 122. Replacing magnitudes
1, 3 and 8 by their ranks 1, 2 and 3 while retaining signs gives
92 and 38. [VacancyReading.transport](../../research/crystal-vacancies/RankReading.lean#L61-L84)
in RankReading.lean requires a sign-compatible relabeling to the base
example and an inverse on the points used. The separate [bounded pair theorem](../../parts/synergetics/Synergetics/PairEncoding.lean#L140-L144)
requires positive scale and all four sites inside its domain. Neither
statement shows that observations through pairDepth identify every pair.

## Can the diagonal be flipped?

The [flip question](../../research/stone-wales-flips/parity-and-flip-blocking.md)
(lines 4-12) concerns closed simplicial surface triangulations with five or six
neighbors per vertex. A flip removes the shared edge of two triangles
and joins the opposite corners. Both endpoints must start with six
neighbors. The corners must start with five and cannot already be joined.

**A legal move.** Stack three five-vertex rings numbered 0-4, 5-9 and
10-14. Cap each end with a pole. Connect each ring vertex to its matching
vertex on the next ring and to the preceding one there, wrapping around.
The middle edge 5 to 6 has opposite corners 1 and 10. Each endpoint
loses a neighbor and each corner gains one. The reverse move works too.
All five middle edges are individually legal among the 45 edges.

**A blocked move.** Start instead with two capped rings. Split every
edge at its midpoint and join the three midpoints in each face. None
of the resulting 120 edges works. In any simplicial subdivision splitting
every old edge, preserving old degrees and giving new vertices degree
six, both proposed corners must be old. All neighbors of an old vertex
are already accounted for by the first point on each incident edge.
Two old vertices can share at most one such point, on their single
common coarse edge. A flip requires two.

On a uniform triangular grid, opposite corners have squared separation
three in fine-edge units. Old corners in the unfolded patch have squared
separation divisible by the square of the refinement frequency. This
blocks every frequency from two up. At frequency three an old edge has
squared length nine, so a fixed divisibility-by-four shortcut fails.

The flip argument is a proposed mathematical result. The
[review record](../../research/stone-wales-flips/stone-wales-flips-review.md)
lists Quota, meaning unapproved (lines 12-13). The Lean statement is
a target. The mesh counts concern these exact examples, without a
physical stability claim.

## Check the examples

Run the [example checker](../examples/CrystalGeometry/check.py) from
the repository root with assertions enabled. Leave out the -O flag.

    python -I -S -B docs/examples/CrystalGeometry/check.py

Expect four lines beginning with PASS. The last line gives an arithmetic
example at frequency three. The mesh refinement test uses frequency two.
