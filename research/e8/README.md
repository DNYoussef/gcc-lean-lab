# Reading five E8 modes with two probes

Modes.lean uses the joint eigenvalue pairs from the
[contact and orthogonality study](../e8-mode-recovery/contact-and-orthogonality.md).
The first coordinate is the adjacency
for inner product one on roots of squared length two. The second is the
adjacency for orthogonality. The proof does not construct those matrices.
It checks the claims conditional on the given joint data. Completeness and
nonzero dimensions of each mode are separate inputs for the full application.

The fit solves any assignment on the five pairs using the constant, both
linear terms, the mixed term and the square of the second probe. In particular
project recovers an entire chosen component from any sum of five vectors
with the stated joint actions. No affine formula can implement even one
of the five selectors on this table. The proof uses a single signed
dependence whose five weights are all nonzero.

For a scalar reading use the first probe plus t times the second. Nine
coefficients cause two modes to collide. When t is restricted to the unit
interval the unique largest minimum gap is four at one. Allow negative
weights down to minus one and the optimum becomes six and a half at
minus three quarters. The limiting pairs are the two odd modes versus
the two nonconstant even modes in their respective pairs. No observed
value can fit two levels with errors strictly below half the gap. At
the signed optimum, 24.75 is exactly midway between 28 and 21.5.

This objective assumes a fixed coefficient of one on the first probe
and absolute additive error on the final scalar. It does not optimize
a noise covariance or the condition number of a quartic frame. Unlike
OrbitConsensus, which deliberately averages within orbits, this question
asks which components can still be distinguished. Keep both operations
explicit when composing them.

Check with Lean 4.28 and the lab's pinned mathlib. The file is standalone.
