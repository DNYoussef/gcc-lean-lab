import DistanceLaws
import CopyMoments
import Mathlib.Data.Real.Sqrt

namespace Reading
open Finset
open scoped Classical

variable {X A B : Type} [Fintype X] [Nonempty X]

theorem H_refinement (f : X -> A) (g : X -> B)
    (refines : forall x y, f x = f y -> g x = g y) : H g <= H f := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  have pos {C : Type} (u : X -> C) : 0 < ((fiber u x).card : Real) :=
    Nat.cast_pos.mpr (card_pos.mpr (Exists.intro x (mem_filter.mpr (And.intro (mem_univ x) rfl))))
  have sub : (fiber f x).card <= (fiber g x).card := by
    apply card_le_card
    intro y hy
    exact mem_filter.mpr (And.intro (mem_univ y) (refines x y (mem_filter.mp hy).2))
  have source : 0 < (Fintype.card X : Real) := Nat.cast_pos.mpr Fintype.card_pos
  exact Real.log_le_log (div_pos source (pos g))
    (div_le_div_of_nonneg_left source.le (pos f) (Nat.cast_le.mpr sub))

/-- A deliberately weak pseudometric. It measures only the entropy gap.
    Distinct reports with equal entropy have zero distance, even off a chain. -/
noncomputable def entropyDistance : DistanceLaws where
  d f g := Real.sqrt (abs (H f - H g))
  nonneg _ _ := Real.sqrt_nonneg _
  symm f g := congrArg Real.sqrt (abs_sub_comm _ _)
  triangle f g h := by
    have a := Real.sqrt_nonneg (abs (H f - H g))
    have b := Real.sqrt_nonneg (abs (H g - H h))
    apply (Real.sqrt_le_left (add_nonneg a b)).mpr
    apply (abs_sub_le (H f) (H g) (H h)).trans
    rw [add_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
    linarith only [mul_nonneg a b]
  nested f g refines := by
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_nonneg (sub_nonneg.mpr (H_refinement f g refines))]
  uniform u g _ _ _ := by
    rw [Real.sq_sqrt (abs_nonneg _)]
    exact le_abs_self _
  replicate f g n := by
    rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _), H_copies, H_copies,
      <- mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]

theorem entropyDistance_zero (f : X -> A) (g : X -> B) (h : H f = H g) :
    entropyDistance.d f g = 0 := by
  simp [entropyDistance, h]

end Reading

#print axioms Reading.H_refinement
#print axioms Reading.entropyDistance
#print axioms Reading.entropyDistance_zero
