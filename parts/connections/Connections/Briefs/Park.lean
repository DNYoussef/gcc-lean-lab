import Mathlib

/-!
# Centering is shift invariant (Park brief)

Source: an uncompiled proposed lemma in the private Park brief (not published).

Plain statement: for weights `p` summing to 1, centering `v + a` against `p` gives the same
as centering `v`: `(v j + a) - sum p i (v i + a) = v j - sum p i v i`. It is
the scalar cancellation that makes centered log-probability changes
ignore a common additive shift; the matrix and Fisher-geometry argument in the brief is not
formalized here. Direct finite sum identity, not a corollary of a repo theorem.
-/

namespace Connections.Briefs

/-- If the weights p sum to 1, shifting v by a constant a does not change `v j - sum p i v i`. True
because the weighted sum moves by exactly `a * sum p = a`, cancelling the shift of `v j`. -/
theorem center_shift {I : Type*} [Fintype I] (p v : I -> Real)
    (hp : Finset.sum Finset.univ p = 1) (a : Real) (j : I) :
    (v j + a) - Finset.sum Finset.univ (fun i => p i * (v i + a))
      = v j - Finset.sum Finset.univ (fun i => p i * v i) := by
  -- Expand p i * (v i + a) into p i * v i + p i * a.
  simp_rw [mul_add]
  -- Split the sum into two sums. Factor a out of the second sum and use sum p i = 1.
  rw [Finset.sum_add_distrib, <- Finset.sum_mul, hp]
  -- With S = sum p i * v i, what remains is (v j + a) - (S + 1 * a) = v j - S: the two a cancel.
  ring

end Connections.Briefs
