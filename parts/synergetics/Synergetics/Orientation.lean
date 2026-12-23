import Synergetics.Flags

/-!
# The two orientations of A

Claim ids (ledger/status.tsv): syn1_10-C7. Order each chamber from vertex through midpoint
and face center to tetrahedron center. Interchanging the first two parent
vertices pairs each positive chamber with a negative one.

In [Fuller1997], Section 942.10, the regular tetrahedron has
twelve A modules of each sign. Figure 913.01 B and C fixes the
subdivision. Here the determinant in `signedPart` uses a vertex,
an edge midpoint, a face center and the tetrahedron center in
that order.

Each chamber has nonzero volume. Swapping the first two parent
vertices pairs the two signs without changing the set of orders.
This gives `twelve_each` without assigning a physical meaning to
either choice of positive orientation.

References
[Fuller1997] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Estate of R. Buckminster Fuller, electronic edition, 1997.
-/
namespace Synergetics.Flags
noncomputable section
open Finset

/-- The ordered chamber vertices give a signed scalar triple product. -/
def signedPart (σ : Order4) : ℝ :=
  let a := reference (σ 0)
  let b := reference (σ 1)
  let c := reference (σ 2)
  let d := reference (σ 3)
  orient a (mid a b) (faceCenter a b c) (center a b c d)

/-- The known chamber volume rules out a zero scalar triple product. -/
theorem signed_nonzero (σ : Order4) : signedPart σ ≠ 0 := by
  have h := unit_part σ
  rw [part, chamber, hull_relative, tv] at h
  change |signedPart σ| / 2 = 1/24 at h
  intro hz
  rw [hz, abs_zero] at h
  norm_num at h

/-- Swap the first two places in every ordering of the four vertices. -/
def flip : Equiv.Perm Order4 := Equiv.mulRight (Equiv.swap (0 : Fin 4) 1)

/-- The transposition reverses the signed chamber determinant. -/
theorem flip_negates (σ : Order4) : signedPart (flip σ) = -signedPart σ := by
  -- Expand the action of the transposition on the four indices.
  have h0 : flip σ 0 = σ 1 := by simp [flip]
  have h1 : flip σ 1 = σ 0 := by simp [flip]
  have h2 : flip σ 2 = σ 2 := by simp [flip, Equiv.swap_apply_def]
  have h3 : flip σ 3 = σ 3 := by simp [flip, Equiv.swap_apply_def]
  unfold signedPart
  simp only [h0, h1, h2, h3, chamber_orient]
  rw [swap_first]
  ring

/-- Exactly twelve orderings have positive orientation and twelve have negative orientation. -/
theorem twelve_each :
    (univ.filter fun σ : Order4 => 0 < signedPart σ).card = 12 ∧
    (univ.filter fun σ : Order4 => signedPart σ < 0).card = 12 := by
  let pos : Order4 → ℕ := fun σ => if 0 < signedPart σ then 1 else 0
  let neg : Order4 → ℕ := fun σ => if signedPart σ < 0 then 1 else 0
  -- Reindex the positive indicators by the sign-reversing permutation.
  have same : ∑ σ, neg σ = ∑ σ, pos σ := by
    rw [← Equiv.sum_comp flip pos]
    exact sum_congr rfl fun σ _ => by simp [pos, neg, flip_negates]
  -- Every chamber contributes one to the sum of the two counts.
  have both : ∑ σ, pos σ + ∑ σ, neg σ = 24 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _σ : Order4, 1 := by
        apply sum_congr rfl
        intro σ _
        rcases lt_or_gt_of_ne (signed_nonzero σ) with h | h
        · simp [pos, neg, h, not_lt_of_ge h.le]
        · simp [pos, neg, h, not_lt_of_ge h.le]
      _ = 24 := by simp [flags_count]
  simp only [pos, neg, sum_boole, Nat.cast_id] at same both
  omega

end
end Synergetics.Flags
