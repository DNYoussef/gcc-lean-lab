import ExampleDistance
import ConditionalTriangle

namespace Reading
open Real

variable {X A B C : Type} [Fintype X] [Nonempty X]

private theorem left_le (f : X -> A) (g : X -> B) : H f <= H (paired f g) :=
  H_refinement _ _ (fun _ _ e => congrArg Prod.fst e)

private theorem right_le (f : X -> A) (g : X -> B) : H g <= H (paired f g) :=
  H_refinement _ _ (fun _ _ e => congrArg Prod.snd e)

private theorem flip_H (f : X -> A) (g : X -> B) : H (paired f g) = H (paired g f) :=
  le_antisymm (H_refinement _ _ (fun _ _ e => congrArg Prod.swap e))
    (H_refinement _ _ (fun _ _ e => congrArg Prod.swap e))

theorem paired_copy_entropy (f : X -> A) (g : X -> B) (n : Nat) :
    H (paired (copies f n) (copies g n)) = (n : Real) * H (paired f g) := by
  rw [<- H_copies]
  apply le_antisymm <;> apply H_refinement
  . intro x y e
    exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun e i))
      (funext fun i => congrArg Prod.snd (congrFun e i))
  intro x y e
  exact funext fun i => Prod.ext (congrFun (congrArg Prod.fst e) i)
    (congrFun (congrArg Prod.snd e) i)

private theorem root_triangle (f : X -> A) (g : X -> B) (h : X -> C) :
    sqrt (H (paired f h) - H h) <=
      sqrt (H (paired f g) - H g) + sqrt (H (paired g h) - H h) := by
  apply (sqrt_le_left (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mpr
  apply (conditional_triangle f g h).trans
  rw [add_sq, sq_sqrt (sub_nonneg.mpr (right_le f g)), sq_sqrt (sub_nonneg.mpr (right_le g h))]
  linarith only [mul_nonneg (sqrt_nonneg (H (paired f g) - H g))
    (sqrt_nonneg (H (paired g h) - H h))]

/-- Sum of the two square roots of conditional entropies. -/
noncomputable def upperDistance : DistanceLaws where
  d f g := sqrt (H (paired f g) - H g) + sqrt (H (paired f g) - H f)
  nonneg _ _ := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  symm f g := by rw [flip_H f g, add_comm]
  triangle f g h := by
    have back := root_triangle h g f
    rw [flip_H h f, flip_H h g, flip_H g f] at back
    linarith only [back, root_triangle f g h]
  nested f g refines := by
    have eq : H (paired f g) = H f := le_antisymm
      (H_refinement _ _ (fun x y e => Prod.ext e (refines x y e))) (left_le f g)
    rw [eq, sub_self, sqrt_zero, add_zero, sq_sqrt (sub_nonneg.mpr (H_refinement f g refines))]
  uniform u g _ _ _ := by
    have hu := sub_nonneg.mpr (left_le u g)
    have hg := sub_nonneg.mpr (right_le u g)
    rw [add_sq, sq_sqrt hg, sq_sqrt hu]
    linarith only [hu, mul_nonneg (sqrt_nonneg (H (paired u g) - H g))
      (sqrt_nonneg (H (paired u g) - H u))]
  replicate f g n := by
    rw [paired_copy_entropy, H_copies, H_copies, <- mul_sub, <- mul_sub,
      sqrt_mul (Nat.cast_nonneg n), sqrt_mul (Nat.cast_nonneg n), <- mul_add,
      mul_pow, sq_sqrt (Nat.cast_nonneg n)]

theorem upper_bound (D : DistanceLaws) (f : X -> A) (g : X -> B) :
    D.d f g <= upperDistance.d f g := by
  apply (D.triangle f (paired f g) g).trans
  rw [D.symm f (paired f g), add_comm]
  exact add_le_add
    (le_sqrt_of_sq_le (D.nested _ _ (fun _ _ e => congrArg Prod.snd e)))
    (le_sqrt_of_sq_le (D.nested _ _ (fun _ _ e => congrArg Prod.fst e)))

end Reading

#print axioms Reading.paired_copy_entropy
#print axioms Reading.upperDistance
#print axioms Reading.upper_bound
