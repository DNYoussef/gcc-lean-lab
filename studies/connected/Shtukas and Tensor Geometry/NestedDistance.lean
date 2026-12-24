import DistanceLaws
import CopyMoments
import SortedCells
import CellEntropy
import ReadingError
import CellCounts
import ReplicaBound

namespace Reading

variable {X A B : Type} [Fintype X] [Nonempty X]
    (D : DistanceLaws) (f : X -> A) (g : X -> B)

/-- An arbitrary pair admits the entropy difference as a lower bound. -/
theorem entropy_lower : H f - H g <= (D.d f g)^2 := by
  let l := Real.log (Fintype.card X)
  let c := Real.sqrt (Real.log 3 + Real.sqrt (variance f) + l)
  have hl : 0 <= l := Real.log_nonneg (by exact_mod_cast (show 1 <= Fintype.card X from
    Fintype.card_pos))
  have h3 : 0 <= Real.log 3 := Real.log_nonneg (by norm_num)
  have hc : c^2 = Real.log 3 + Real.sqrt (variance f) + l :=
    Real.sq_sqrt (add_nonneg (add_nonneg h3 (Real.sqrt_nonneg _)) hl)
  apply ReplicaBound.upper (D.nonneg f g) (show 0 <= c from Real.sqrt_nonneg _) hl
  intro m hm
  let n := m^4
  have hn : (n : Real) = (m : Real)^4 := Nat.cast_pow _ _
  have hm1 : 1 <= (m : Real) := by exact_mod_cast (show 1 <= m from hm)
  have hm2 : 1 <= (m : Real)^2 := by nlinarith only [hm1, sq_nonneg ((m : Real) - 1)]
  let F := copies f n
  let G := copies g n
  refine (cell_counts f n).elim fun M h => h.elim fun L h => ?_
  obtain hM := h.1
  obtain hL := h.2.1
  obtain he := h.2.2.1
  obtain rate := h.2.2.2.1
  obtain gap := h.2.2.2.2
  refine (sorted_cells F M L hM hL he).elim fun u hu => ?_
  let p := paired F u
  have eu := uniform_entropy u hL he hu.1
  have bound : H p - H F + l <= c^2 * (m : Real)^2 := by
    have err := cell_error F u hM hL he rate hu.2
    have root : Real.sqrt (variance F) = (m : Real)^2 * Real.sqrt (variance f) := by
      rw [variance_copies, hn, Real.sqrt_mul (by positivity),
        show (m : Real)^4 = ((m : Real)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
    rw [root] at err
    rw [hc]
    linarith only [err, mul_le_mul_of_nonneg_left hm2 (add_nonneg h3 hl)]
  have hf := D.nested p F (fun _ _ e => congrArg Prod.fst e)
  have hu' := D.nested p u (fun _ _ e => congrArg Prod.snd e)
  have close : H F - l <= H u := gap.trans eu.ge
  have scale : D.d F G <= (m : Real)^2 * D.d f g := by
    apply le_of_sq_le_sq _ (mul_nonneg (sq_nonneg _) (D.nonneg f g))
    have rep := D.replicate f g n
    rw [hn] at rep
    linarith only [rep]
  refine Exists.intro (D.d u G) (Exists.intro (D.d p F) (Exists.intro (D.d p u) ?_))
  refine { r_nonneg := D.nonneg _ _, u_nonneg := D.nonneg _ _, v_nonneg := D.nonneg _ _,
           triangle := ?_, fine := ?_, surrogate := ?_, lower := ?_ }
  . linarith only [D.triangle u p G, D.triangle p F G, D.symm u p, scale]
  . linarith only [bound, hf, hl]
  . linarith only [bound, hu', close]
  . have low := D.uniform u G hL he hu.1
    have ef : H F = (m : Real)^4 * H f := by rw [H_copies, hn]
    have eg : H G = (m : Real)^4 * H g := by rw [H_copies, hn]
    linarith only [low, close, ef, eg]

theorem nested_distance (refines : forall x y, f x = f y -> g x = g y) :
    (D.d f g)^2 = H f - H g :=
  le_antisymm (D.nested f g refines) (entropy_lower D f g)

theorem nested_agreement (E : DistanceLaws) (refines : forall x y, f x = f y -> g x = g y) :
    D.d f g = E.d f g := by
  have sq := (nested_distance D f g refines).trans (nested_distance E f g refines).symm
  exact le_antisymm (le_of_sq_le_sq sq.le (E.nonneg f g)) (le_of_sq_le_sq sq.ge (D.nonneg f g))

#print axioms entropy_lower
#print axioms nested_distance
#print axioms nested_agreement

end Reading

