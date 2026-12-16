import Mathlib

/-!
# Centering is shift invariant (Park brief, Computing-Briefs.zip)

Source: Computing-Briefs.zip, Park, Lean/Extension.lean (`Review.center_shift`,
"proposed, not compiled").

Plain statement: for weights `p` summing to 1, centering `v + a` against `p` gives the same
as centering `v`: `(v j + a) - sum p i (v i + a) = v j - sum p i v i`. The brief's statement
is faithful. It is the scalar cancellation behind "centering log-probability changes removes
a common additive shift"; the matrix and Fisher-geometry argument in the brief is not
formalized here. Direct finite sum identity, not a corollary of a repo theorem.
-/

namespace Connections.Briefs

theorem center_shift {I : Type*} [Fintype I] (p v : I -> Real)
    (hp : Finset.sum Finset.univ p = 1) (a : Real) (j : I) :
    (v j + a) - Finset.sum Finset.univ (fun i => p i * (v i + a))
      = v j - Finset.sum Finset.univ (fun i => p i * v i) := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, <- Finset.sum_mul, hp]
  ring

end Connections.Briefs
