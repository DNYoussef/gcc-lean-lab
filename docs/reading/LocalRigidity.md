# What one bar can stop

A joint can have a nonzero velocity that leaves every bar length
unchanged to first order, yet have nowhere to go. The next test asks
whether any acceleration can keep the lengths fixed to second order.

## Remove one bar

Fix a rigid base with five labelled joints. Take A at the origin, B
three units along the x-axis, C three along the y-axis and D three
along the z-axis. Join every pair of these four. Place E six units
along the x-axis and join it to B, C and D. Hold the tetrahedron
still. The three independent bar directions at E fix its velocity
and its nearby position.

Put a new joint P at (1, 1, 0) and connect it to A, B and C. Remove
the bar to C. The two remaining squared lengths are 2 and 5. Their
difference fixes the first coordinate at 1. The other two coordinates
run around a unit circle.

The missing squared length is 11 minus six times the second coordinate.
Its minimum is 5 at the starting point. Ask for 5 plus 6/25 and there
are two positions. Both have second coordinate 24/25, with last
coordinate either 7/25 or -7/25. Their distances to D differ, so no
rigid motion preserving the labels identifies them. Ask for 5 minus
6/25 and there are none. Reflect C across the xz-plane and the starting
value becomes a maximum of 17. Now a decrease gives the two positions.

## Keep three bars but move one anchor

With the original A, B and C attached, P can have a vertical velocity
to first order. At unit speed, the dot product of each bar vector
from its anchor to P with the acceleration must be minus one.
Subtract the A equation from the other two. Both horizontal acceleration
components must vanish, making the A equation impossible.

Replace the attachment to C with one to E. The three bar vectors
still span a plane, but now all three anchors lie on a line. The
entire circle works. At the starting point a unit vertical velocity
and acceleration (0, -1, 0) satisfy both orders.

The [single-attachment draft](../../research/single-attachment/second-order-rigidity.md)
assumes a base spanning space that is rigid to first order. Once the
base is fixed, three independent bar directions stop all velocity.
If P lies in the affine span of the anchors, subtracting equations as
above forces zero speed. Otherwise, when a perpendicular velocity exists,
an acceleration toward the closest point in the anchor span can cancel
its squared speed. The draft leaves 24 proposed applications conditional.
Its [review](../../research/single-attachment/single-attachment-review.md)
covers only the matching written answer. The record names the requested
models but leaves the actual builder and reviewer identities unverified
(lines 11-13). The general criterion remains a Lean target (draft line 4).
The script tests that criterion only for the two attachments above.
For a separate planar example, see
[`midpoint_flexible`](../../parts/synergetics/Synergetics/RigidityStress.lean#L265)
and [`midpoint_second_order`](../../parts/synergetics/Synergetics/RigidityStress.lean#L320).

## What happens with thirty bars?

Use the public [coordinates and bars](../../parts/crossmath/CrossMath/Struts.lean#L38-L52)
at parameter zero. This is the doubled Jessen frame in
[Izmestiev, Example 2.16, page 11](https://arxiv.org/pdf/1707.02172#page=11).
The Lean theorem [`full_rank`](../../parts/crossmath/CrossMath/FrameMotion.lean#L74)
requires a positive parameter. At zero,
[`singular`](../../parts/crossmath/Observations/Weak.lean#L143)
proves there is nonrigid first-order motion.

The [exact calculation](../examples/Rigidity/check.py) takes the change
from parameter zero to one as a velocity. Every bar has zero initial
length rate, but the distance between joints 0 and 1 changes to first
order. Give each of the 24 triangle edges weight 2 and each of the six
braces weight -3. The weighted rows of the rigidity matrix sum to zero,
so the acceleration terms cancel. Each triangle edge contributes twice
a squared relative speed of 2. Each brace contributes zero. The total
is 96. With all bars present it would have to be zero, by
[`stress_obstruction`](../../parts/synergetics/Synergetics/RigidityStress.lean#L68).

Delete any one bar. The 29 remaining rows are independent. Only the
missing squared length can absorb the 96. Divide by its weight to get
the coefficient of time squared for this choice of velocity.

| Removed bar | Coefficient | Direction giving two nearby shapes |
| --- | ---: | --- |
| Any triangle edge | 48 | Increase |
| Any brace | -32 | Decrease |

Why two? Fix the origin and axes using four labelled joints that
span space. This removes six rigid motions from the 36 coordinates.
Rigid motions change no lengths, so the 29 constraints stay independent
and leave a smooth local curve by the implicit function theorem.
The missing squared length has zero first derivative and nonzero
second derivative, so it turns at the starting point. A sufficiently
small change on the indicated side gives one solution on each branch.
A change on the other side gives none nearby. This counts labelled shapes.

Lean's [`acceleration_expansion`](../../parts/synergetics/Synergetics/RigidityStress.lean#L55)
uses acceleration as the second derivative. See also
[Connelly and Whiteley, Definition 4.1.1, Corollary 5.2.2 and Proposition 6.1.1](https://pi.math.cornell.edu/~connelly/pdf/10.1137_S0895480192229236.pdf)
for the equations, stress test and extension with independent constraints.

The [deletion draft](../../research/bar-deletion-flex/single-bar-flex.md)
also varies the retained lengths. Its [review](../../research/bar-deletion-flex/bar-deletion-flex-review.md)
covers an earlier answer. The record leaves the identities of the models
that built and reviewed it unverified (lines 11-13). No prior approval
applies to the current draft (lines 3-4).
For this thirty-bar frame at fixed retained lengths, the script checks the
ranks, velocity, stress relation and coefficients. The two-or-none count
comes from the smooth local argument above. Neither Lean nor the script
checks that count for this frame. The script does count positions in the
smaller circle example.

Run from the repository root with Python 3.10 or later.

```sh
python -I -S -B docs/examples/Rigidity/check.py
```

Expect `LOCAL_RIGIDITY_OK`. The script uses only the standard library,
reads the two public lists in Struts.lean and rejects the opposite
coefficient sign for each deletion.
