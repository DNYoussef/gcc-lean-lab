import Mathlib

/-!
# Dual replay (Morrison brief, Computing-Briefs.zip)

Source: Computing-Briefs.zip, Morrison, Lean/Extension.lean (`Review.dual_replay`,
"proposed, not compiled"). Checked against Decoder-style text: the brief's matrix `H` is 60
times an orthogonal projector. If `H` is 60 times an orthogonal projector, every vector in its
range satisfies the premise below. The premise says only that `H` sends `f` to `60 f`, which
also allows `f = 0`.

Plain statement: if a certificate row `z` satisfies `z H = d (s H)` and `f` is fixed by `H`
with eigenvalue 60, then `z . f = d (s . f)`. No symmetry of `H` and no projector property is
used; only the eigenvalue-60 hypothesis on `f` and the row identity. The brief's statement is
faithful and correct as written.

Not a corollary of an existing repo theorem: it is a self-contained finite sum identity.
It replays one dual witness on one `f`; it says nothing about the 899 witnesses or about
whether the symmetry reductions cover every violation.
-/

namespace Connections.Briefs

theorem dual_replay {I : Type*} [Fintype I]
    (H : I -> I -> Real) (s z f : I -> Real) (d : Real)
    (fixed : forall i, Finset.sum Finset.univ (fun j => H i j * f j) = 60 * f i)
    (dual : forall j, Finset.sum Finset.univ (fun i => z i * H i j)
        = d * Finset.sum Finset.univ (fun i => s i * H i j)) :
    Finset.sum Finset.univ (fun i => z i * f i)
      = d * Finset.sum Finset.univ (fun i => s i * f i) := by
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
  have h : 60 * Finset.sum Finset.univ (fun i => z i * f i)
      = 60 * (d * Finset.sum Finset.univ (fun i => s i * f i)) := by
    rw [expand z, mul_left_comm, expand s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dual j, mul_assoc]
  linarith

end Connections.Briefs
