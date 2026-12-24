import CopyMoments

namespace Reading

/-- Split the number of words into equally sized cells. At each new copy,
multiply either the number of cells or their size by the alphabet size. -/
theorem cell_counts {X A : Type} [Fintype X] [Nonempty X] (f : X -> A) (n : Nat) :
    Exists fun M : Nat => Exists fun L : Nat => And (0 < M) (And (0 < L)
      (And (Fintype.card (Fin n -> X) = M*L)
        (And (Real.log M <= H (copies f n))
          (H (copies f n) - Real.log (Fintype.card X) <= Real.log M)))) := by
  have hN : 0 < Fintype.card X := Fintype.card_pos
  have lo := H_nonneg f
  have hi := H_le_log_card f
  induction n with
  | zero =>
    refine Exists.intro 1 (Exists.intro 1 ?_)
    simp [H_copies]
    linarith
  | succ n ih =>
    refine ih.elim fun M h => h.elim fun L h => ?_
    have hm := h.1
    have hl := h.2.1
    have size := h.2.2.1
    have lower := h.2.2.2.1
    have upper := h.2.2.2.2
    have next : H (copies f (n+1)) = H (copies f n) + H f := by
      rw [H_copies, H_copies, Nat.cast_succ, add_mul, one_mul]
    have count : Fintype.card (Fin (n+1) -> X) = M*L*Fintype.card X := by
      rw [<- size, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ]
    by_cases step : Real.log M + Real.log (Fintype.card X) <= H (copies f (n+1))
    . refine Exists.intro (M*Fintype.card X) (Exists.intro L
        (And.intro (Nat.mul_pos hm hN) (And.intro hl (And.intro ?_ ?_))))
      . rw [count, mul_right_comm]
      . rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hN).ne']
        exact And.intro step (by linarith)
    . refine Exists.intro M (Exists.intro (L*Fintype.card X)
        (And.intro hm (And.intro (Nat.mul_pos hl hN) (And.intro ?_ ?_))))
      . rw [count, mul_assoc]
      . exact And.intro (by linarith) (by linarith)

end Reading

#print axioms Reading.cell_counts
