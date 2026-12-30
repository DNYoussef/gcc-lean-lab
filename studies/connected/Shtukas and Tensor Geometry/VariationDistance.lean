import FourCorners

/- Variation of information is twice the joint entropy minus both separate
   entropies. It is a textbook quantity. Its square root satisfies every rule in
   DistanceLaws, for all readings of a finite nonempty source counted uniformly.
   The four-corner inequality below is a consequence of strong subadditivity.
   It follows from the triangle inequality for variation of information, also textbook.
   This gives one model of the rules. The rules still allow other distances. -/
namespace Reading.Variation
open Real TwoBits
noncomputable section
variable {X A B C E : Type} [Fintype X] [Nonempty X]

def gap (f : X -> A) (g : X -> B) : Real :=
  2 * H (paired f g) - H f - H g

theorem pair_swap (f : X -> A) (g : X -> B) : H (paired f g) = H (paired g f) :=
  le_antisymm (H_refinement _ _ (fun _ _ e => congrArg Prod.swap e))
    (H_refinement _ _ (fun _ _ e => congrArg Prod.swap e))

theorem gap_symm (f : X -> A) (g : X -> B) : gap f g = gap g f := by
  unfold gap
  rw [pair_swap f g]
  ring

theorem gap_lower (f : X -> A) (g : X -> B) : H f - H g <= gap f g := by
  unfold gap
  linarith only [H_refinement (paired f g) f (fun _ _ e => congrArg Prod.fst e)]

theorem gap_nonneg (f : X -> A) (g : X -> B) : 0 <= gap f g := by
  linarith only [gap_lower f g, gap_lower g f, gap_symm f g]

-- One distance that satisfies all six rules. The proof gives equality for copies.
def model : DistanceLaws where
  d f g := sqrt (gap f g)
  nonneg _ _ := sqrt_nonneg _
  symm f g := by rw [gap_symm f g]
  triangle f g h := by
    apply (sqrt_le_left (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mpr
    rw [add_sq, sq_sqrt (gap_nonneg f g), sq_sqrt (gap_nonneg g h)]
    have cross := mul_nonneg (sqrt_nonneg (gap f g)) (sqrt_nonneg (gap g h))
    unfold gap at *
    linarith only [conditional_triangle f g h, cross]
  nested f g ref := by
    rw [sq_sqrt (gap_nonneg f g)]
    unfold gap
    linarith only [H_refinement f (paired f g) (fun x y e => Prod.ext e (ref x y e))]
  uniform f g _ _ _ := by
    rw [sq_sqrt (gap_nonneg f g)]
    exact gap_lower f g
  replicate f g n := by
    rw [sq_sqrt (gap_nonneg _ _), sq_sqrt (gap_nonneg _ _)]
    unfold gap
    rw [paired_copy_entropy, H_copies, H_copies]
    exact le_of_eq (by ring)

theorem model_square (f : X -> A) (g : X -> B) : model.d f g ^ 2 = gap f g :=
  sq_sqrt (gap_nonneg f g)

-- Go around a, b, c, e. The squared diagonals total at most the squared sides.
theorem four_corners (a : X -> A) (b : X -> B) (c : X -> C) (e : X -> E) :
    model.d a c ^ 2 + model.d b e ^ 2 <=
      model.d a b ^ 2 + model.d b c ^ 2 + model.d c e ^ 2 + model.d e a ^ 2 := by
  simp only [model_square]
  unfold gap
  linarith only [conditional_triangle a b c, conditional_triangle c e a,
    conditional_triangle b c e, conditional_triangle e a b,
    pair_swap c a, pair_swap e b]

-- corner_bound in FourCorners assumes this inequality. Here it is proved for model.
theorem corner_nonneg (c : X -> C) (f : X -> A) (g : X -> B) :
    0 <= cornerSlack model c f g := by
  have h := four_corners f c g (paired f g)
  unfold cornerSlack
  rw [model.symm c g, model.symm g (paired f g), model.symm c (paired f g)] at h
  dsimp only
  linarith only [h]

/- If both readings determine c, the slack is the information they share
   beyond c. -/
theorem corner_information (c : X -> C) (f : X -> A) (g : X -> B)
    (fc : forall x y, f x = f y -> c x = c y)
    (gc : forall x y, g x = g y -> c x = c y) :
    cornerSlack model c f g = H f + H g - H (paired f g) - H c := by
  rw [corner_slack model c f g fc gc, model_square]
  unfold gap
  ring

theorem two_bits : model.d row col ^ 2 = 2 * log 2 /\
    cornerSlack model base row col = 0 := by
  rw [slack, model_square]
  unfold gap
  rw [entropies.2.2.2, entropies.2.1, entropies.2.2.1]
  constructor <;> ring

end

#print axioms model
#print axioms four_corners
#print axioms corner_nonneg
#print axioms corner_information
#print axioms two_bits

end Reading.Variation
