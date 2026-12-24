# Can the hinge get from one position to the other?

Two right triangles share their longest side. Hold the first triangle
fixed. Can the other corner travel from above the fixed face to below
it? Both endpoints fit the same five bars. What matters is whether
the joint may open all the way to a flat square.

## Try the coordinates

Use A at (0,0,0), B at (2,0,0), C at (1,1,0). The moving point
starts at (1,0,1) and ends at (1,0,-1). The common edge AB has
length two. The four shorter bars have squared length two.

The two distances to A and B force the moving point to have first
coordinate one. Its other two coordinates lie on the unit circle.
Height must pass through zero. The only two possibilities then are
C itself and the opposite corner (1,-1,0). Rule out coincidence with
C throughout. If the flat square is also forbidden, no continuous
motion connects the two placements.

Allow the square. During one unit of time, lower the height uniformly
from one to minus one. Choose the negative square root of one minus
height squared for the second coordinate, including zero at the ends.
Halfway through, the triangles form the flat square. This path
preserves the bars. No constraint on speed is assumed.

## What is checked

[HingePath.lean](HingePath.lean) checks the endpoint distances in
`placements`, the only flat possibilities in `planar`, the required
crossing in `must_flat`, the stricter obstruction in `blocked` and
the explicit path in `allowed`. Theorem `halfway` checks its midpoint.
Changing the sign of the square root gives the alternative path
`arcPlus`. Theorems `collision` and `rejected` prove that it reaches C
halfway and fails the motion rule. The model checks corner coincidence.
It has no tests for thickness, other panels or joint hardware.

The separate [sheet theorem](/parts/synergetics/Synergetics/FoldMotionTheorem.lean#L107-L113)
(`Synergetics.Origami.Net.Motion.continuous_sheet_fold`)
provides a continuous fold with face isometries and a collision
condition for one four-panel net. This example isolates a single
joint. Both examples differ from simply finding two static placements.

R. Buckminster Fuller with E. J. Applewhite, Synergetics: Explorations
in the Geometry of Thinking, Estate of R. Buckminster Fuller, electronic
edition, 1997. See [sections 931.10-931.40 and figure 931.10](https://future.buckyverse.org/read/synergetics/manuscriptch10/).
The discussion of tetrahedra distinguishes a corner, a shared edge
and a shared face. Section 931.30 is the specific edge-hinge analogy.
The coordinates and the prohibition on going flat are our interpretation
for a test case. They are not attributed to Fuller.

## Replay

Place the two files together in parts/connections/Connections.
Links assume this installed location in the lab repository.
From the lab root with Lean 4.28.0 and the Mathlib revision pinned by
lake-manifest.json (8f9d9cff6bd728b17a24e163c9402775d9e6a365), run

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/HingePath.lean

In a scratch copy change the sign of the square root in `arc` alone.
The `change` step in the last branch of `allowed` should fail.
Theorem `halfway` should also fail because the midpoint is now C
instead of the opposite corner of the square.
A broken proof alone would prove nothing about the path. The separate
theorem `rejected` proves the failure for that sign.
