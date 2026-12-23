SOURCE 77e38ec5f72f7783db7394137908566707ddb960b77fee805c4143b64315ecf5

# Sharp Gram obstruction after linear gluing

Even when compatible local Gram matrices determine a unique global symmetric matrix, positivity can fail by an exact amount. For unit diagonal and positive semidefinite blocks on every k-element subset of n indices, the smallest uniform diagonal correction is (n-k)/(k-1).

**Lean theorem target.** For integers n and k with 2 <= k <= n and a real number t, the following are equivalent. Adding t times the identity gives a positive semidefinite matrix for every real symmetric n-by-n matrix with unit diagonal and positive semidefinite k-by-k principal submatrices. The number t is at least (n-k)/(k-1), with the quotient taken over the reals.

**Proof.** Compatible blocks determine each entry uniquely because every pair of indices occurs in a block. Fix a vector and average the quadratic forms of its restrictions over all k-element subsets. Each diagonal term occurs with frequency k/n. Each ordered off-diagonal term occurs with frequency k(k-1)/(n(n-1)). Divide the nonnegative average by the second frequency. The result is the global quadratic form plus (n-k)/(k-1) times the squared norm of the vector. This proves sufficiency.

For sharpness, take diagonal entries one and every off-diagonal entry equal to minus one divided by k-1. On a k-element subset, the quadratic form is the sum of squared differences over all unordered pairs of coordinates, divided by k-1. Thus every block is positive semidefinite. Every global row sums to minus (n-k)/(k-1). Evaluating the corrected form on the all-ones vector gives a negative value for any smaller correction.

**Negative test.** Take four indices, triple blocks, and off-diagonal entries of minus one half. All triple blocks pass and agree on overlaps. A correction of one quarter gives quadratic value minus one on the all-ones vector. A correction of one half gives zero there and passes globally.

This quantifies the obstruction in `U/GramObstruction` and uses the distinction between existence and uniqueness in `U/GramGlue`. The linear hypothesis here is entrywise overlap agreement. A common defect theorem linking it to `U/TetraGluing.zero_defect`, `U/MomentClosure.old_test_incomplete`, and the axial and tensor examples remains unproved.
