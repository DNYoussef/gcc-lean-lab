import Mathlib

/-!
# Dual replay (Morrison brief)

Source: an uncompiled proposed lemma in the private Morrison brief (not published). The
brief's matrix `H` is 60
times an orthogonal projector. If `H` is 60 times an orthogonal projector, every vector in its
range satisfies the premise below. The premise says only that `H` sends `f` to `60 f`, which
also allows `f = 0`.

Plain statement: if a certificate row `z` satisfies `z H = d (s H)` and `H f = 60 f`,
then `z . f = d (s . f)`. No symmetry of `H` and no projector property is
used; only the eigenvalue-60 hypothesis on `f` and the row identity.

Not a corollary of an existing repo theorem: it is a self-contained finite sum identity.
It replays one dual witness on one `f`; it says nothing about the 899 witnesses or about
whether the symmetry reductions cover every violation.

Idea: for any row vector v, `60 (v . f) = (v H) . f`, by `H f = 60 f` and swapping the order of the
two finite sums. Apply it to `z` and `s`; the row relation gives `60 (z . f) = 60 d (s . f)`, and
cancelling the nonzero 60 gives the claim. No outside source is cited.
-/

namespace Connections.Briefs

/-- If `z H = d (s H)` and `H f = 60 f`, then `z . f = d (s . f)`. Apply the finite-sum identity
`60 (v . f) = (v H) . f` to `z` and `s`; the row relation gives `60 (z . f) = 60 d (s . f)`, and
cancelling 60 gives the claim. It replays a dual witness on one vector f. -/
theorem dual_replay {I : Type*} [Fintype I]
    (H : I -> I -> Real) (s z f : I -> Real) (d : Real)
    (fixed : forall i, Finset.sum Finset.univ (fun j => H i j * f j) = 60 * f i)
    (dual : forall j, Finset.sum Finset.univ (fun i => z i * H i j)
        = d * Finset.sum Finset.univ (fun i => s i * H i j)) :
    Finset.sum Finset.univ (fun i => z i * f i)
      = d * Finset.sum Finset.univ (fun i => s i * f i) := by
  -- For a row v: (v H) . f = sum_j sum_i v_i H_ij f_j; swapping the sums gives sum_i v_i (H f)_i,
  -- which is 60 (v . f) because H f = 60 f.
  have expand (v : I -> Real) :
      60 * Finset.sum Finset.univ (fun i => v i * f i)
        = Finset.sum Finset.univ (fun j => Finset.sum Finset.univ (fun i => v i * H i j) * f j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc 60 * (v i * f i) = v i * (60 * f i) := by ring
      _ = v i * Finset.sum Finset.univ (fun j => H i j * f j) := by rw [fixed i]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  -- Apply the identity to z and s, then use the row relation `z H = d (s H)` term by term.
  have h : 60 * Finset.sum Finset.univ (fun i => z i * f i)
      = 60 * (d * Finset.sum Finset.univ (fun i => s i * f i)) := by
    rw [expand z, mul_left_comm, expand s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dual j, mul_assoc]
  -- The factor 60 is nonzero, so 60 X = 60 Y gives X = Y; `linarith` closes this linear step.
  linarith

end Connections.Briefs
