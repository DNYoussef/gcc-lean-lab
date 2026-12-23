# Exact consensus for joint observations

OrbitConsensus.lean uses the two kernels from the last example of
Synthesis-Verification/Targets.lean, with the first kernel's integer entries
written over the reals. The sites are 240 unit vectors in eight dimensions
with pairwise dot products at most one half. The input permutation preserves
dot products and its square negates every vector.

The first kernel gives weight zero on the diagonal. The orthogonality
kernel also has zero diagonal. Averaging within a block or over four powers
including the identity gives positive diagonal entries. Thus the simple
block and orbit trace test cannot identify those two averages with these
kernels.

The useful projection is the average of a function over four successive
turns. It fixes every invariant function and produces an invariant function.
The criterion proves that a row integrates every such function exactly
when its projection is constantly one. The existing optimal_angles theorem
supplies the geometry. The pair of opposite sites cancels all deviations
except for a deficit along the first axis and an equal excess along its
quarter turn. Averaging over the four sites therefore gives one.

The nonlinear theorem says that applying any common real-valued rule to
an entire orthogonality row gives the same total with the first kernel's
weights as with unit weights. The constant-one rule gives total mass 240. To
compare probabilities, divide both sums by 240. To test a joint event,
use its indicator as the rule. For example, count rows where two specified
entries are both one. The same argument applies to all columns at once.

This statement does not infer global realizability from matching marginal
readings. It starts with an actual joint row at each site. Features which
also depend on the site label need their own invariance proof. The archive's
TwoStage.averaging already proves the row counts, symmetry and product for
the original kernels. The separate quadratic recovery bounds remain outside
this result.

Run Lean 4.28 on OrbitConsensus.lean with the matching compiled lab
dependency tree on LEAN_PATH, including Synergetics.KissingDesign,
Synergetics.KissingEquality and Mathlib.
