SOURCE 779fa44a5f6ce10122e3fd225ca27c9e6414a3df43aa4fed358c6c2b89b42269
A00-N09. A single return count characterizes balanced-block consensus

Partition a 240-element set into four blocks of size 60. Let M average within blocks, and let N_2 average the permutation matrices of the identity and the first three powers of a permutation T whose fourth power is the identity. Let U have every entry equal to 1/240.

**Exact Lean theorem target.** Under these hypotheses, M times N_2 equals U if and only if the trace of M times N_2 is one. Both conditions are equivalent to every T-orbit meeting each block exactly once.

**Proof.** The diagonal entry at x counts the powers, from zero through three, that send x into its own block, divided by 240. The identity contributes exactly one to the trace. Every other contribution is nonnegative, so trace one holds exactly when no positive power below four sends any point into its own block.

If two of the four iterates of a point shared a block, applying the power given by the difference of their indices would send the earlier iterate into its own block. Thus the four iterates occupy distinct blocks. Conversely, if every orbit meets each block once, those four iterates occupy distinct blocks.

For any row x and column y, the product entry counts the four inverse iterates of y that lie in the block of x, divided by 240. Exactly one qualifies when each orbit meets every block once. Hence the product equals U, whose trace is one.

**Negative test.** Use triples (a,b,c) with a and b ranging from 0 to 3 and c from 0 to 14. Take blocks by a and replace N_2 by the permutation matrix S that swaps a and b. Exactly 60 triples have a equal to b, so M times S has trace one. Its entry at row and column (0,0,0) is 1/60. Even a symmetric doubly stochastic replacement therefore fails the trace implication.

The A00-N09 excerpt links the product identity to three quarter-turn hypotheses at `SV/Targets.lean:60`. This deduction gives a single exact acceptance check for the cyclic-average model.
The E8 kernels have zero diagonal. Both averages in this model include
the identity with positive weight, so this direct identification fails.
See [the separate orbit argument](BOUNDARY.md) for the E8 row count.
