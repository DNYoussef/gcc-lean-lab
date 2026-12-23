import Synergetics.GyroHigherSpace

/-!
# The Poincaré metric on the open unit ball

Every Möbius translation is a distance-preserving bijection. The
explicit geodesic through two points is defined for all real times.

To measure the gap from x to y, move x to the origin and double
the inverse hyperbolic tangent of the new radius. The factor two
matches [GaneaEtAl2018], p. 4, (8), with curvature parameter c
set to one. Formula (10) gives the path used in `geodesic`.

Translation can rotate the displacement, but preserves its length.
See [Suksumran2021], Theorem 4.6, for the general isometry result.
Here the ball lies in any real inner product space. In `geodesic_dist`
the speed is the distance between the two endpoints, even when
they coincide. Neither completeness nor a dimension bound enters
the calculation.

References
[GaneaEtAl2018] Octavian-Eugen Ganea, Gary Becigneul and Thomas Hofmann.
Hyperbolic Neural Networks.
Preprint, version 2, 2018. arxiv:1805.09112

[Suksumran2021] Teerapong Suksumran.
Geometry of gyrogroups via Klein's approach.
Preprint, version 1, 2021. arxiv:2109.02105
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
open Synergetics.Gyro (rapid tanh_bounds tanh_positive tanh_sum rapid_tanh)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The logarithmic radius is nonnegative inside the ball. -/
theorem length_nonneg (x : Ball E) : 0 ≤ length x := by
  have h : 0 < 1-‖x.1‖ := sub_pos.mpr (ball_norm x)
  exact div_nonneg (Real.log_nonneg ((one_le_div h).mpr (by linarith [norm_nonneg x.1])))
    (by norm_num)

/-- Only the origin has zero logarithmic radius. -/
theorem length_eq_zero (x : Ball E) : length x = 0 ↔ x = origin := by
  constructor
  · intro h
    have he := tanh_length x
    rw [h,Real.tanh_zero] at he
    exact Subtype.ext (norm_eq_zero.mp he.symm)
  · rintro rfl
    simp [length,origin,rapid]

/-- On a fixed heading, logarithmic radius measures absolute time. -/
theorem line_len (u : Heading E) (t : ℝ) : length (line u t) = |t| := by
  rw [length,line_norm]
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [← abs_neg (Real.tanh _), ← Real.tanh_neg,
      abs_of_pos (tanh_positive (neg_pos.mpr ht)),rapid_tanh,abs_of_neg ht]
  · simp [rapid]
  · rw [abs_of_pos (tanh_positive ht),rapid_tanh,abs_of_pos ht]

/-- Scaling multiplies logarithmic radius by the absolute scale. -/
theorem length_scale (r : ℝ) (x : Ball E) : length (scale r x) = |r| * length x := by
  by_cases h : x = origin
  · subst x
    rw [scale_origin,(length_eq_zero (origin : Ball E)).mpr rfl,mul_zero]
  rw [scale,dif_neg h,line_len,abs_mul,abs_of_nonneg (length_nonneg x)]

/-- A sharp bound on the radius under Möbius addition. -/
theorem radius_add_le (x y : Ball E) :
    ‖(add x y).1‖ ≤ (‖x.1‖ + ‖y.1‖) / (1 + ‖x.1‖ * ‖y.1‖) := by
  -- Bound the denominator by its value for parallel, equally oriented vectors.
  have hs : den x y ≤ (1 + ‖x.1‖ * ‖y.1‖)^2 := by
    rw [den,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    linarith only [(le_abs_self _).trans (abs_real_inner_le_norm x.1 y.1)]
  -- Both squared radii have the form one minus a common positive gap divided by a denominator.
  let G := (1-⟪x.1,x.1⟫) * (1-⟪y.1,y.1⟫)
  have hp : 0 < G := mul_pos (sub_pos.mpr x.2) (sub_pos.mpr y.2)
  have he : ⟪x.1,x.1⟫+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫ = den x y - G := by
    unfold G den
    ring
  have hf : (‖x.1‖+‖y.1‖)^2 = (1+‖x.1‖*‖y.1‖)^2 - G := by
    unfold G
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,add_sq,div_pow,he,hf,
    div_le_div_iff₀ (den_pos _ _) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs hp.le]

/-- Adding points increases length by at most the length of the second. -/
theorem length_add_le (x y : Ball E) : length (add x y) ≤ length x + length y := by
  have he := radius_add_le x y
  -- Put the upper radius bound in the range of the hyperbolic tangent.
  have hf : ‖(add x y).1‖ ≤ Real.tanh (length x + length y) := by
    rw [tanh_sum,tanh_length,tanh_length]
    exact he
  have hx := sub_pos.mpr (ball_norm (add x y))
  have hy := sub_pos.mpr (abs_lt.mp (tanh_bounds (length x + length y))).2
  -- Compare the two logarithms while both denominators are positive.
  calc
    _ ≤ rapid (Real.tanh (length x + length y)) := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Real.log_le_log (div_pos (by positivity) hx)
      rw [div_le_div_iff₀ hx hy]
      linarith
    _ = _ := rapid_tanh _

/-- Poincaré distance for curvature minus one. This is distinct from
the ambient Euclidean distance inherited by the subtype. -/
def distance (x y : Ball E) : ℝ := 2 * length (add (opposite x) y)

/-- The doubled displacement length is nonnegative. -/
theorem distance_nonneg (x y : Ball E) : 0 ≤ distance x y :=
  mul_nonneg (by norm_num) (length_nonneg _)

/-- Zero displacement forces the two points to agree. -/
theorem distance_eq_zero (x y : Ball E) : distance x y = 0 ↔ x = y := by
  rw [distance,mul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),length_eq_zero]
  constructor
  · intro h
    exact add_injective (opposite x) ((opposite_add x).trans h.symm)
  · rintro rfl
    exact opposite_add x

/-- Exchanging the points preserves their distance. -/
theorem distance_symm (x y : Ball E) : distance x y = distance y x := by
  have h := opposite_sum y (opposite x)
  rw [opposite_opposite] at h
  rw [distance,distance,gyrocommutative (opposite x) y,← h,length,length,gyr_norm]
  simp only [opposite,norm_neg]

/-- Adding a common point on the left preserves distance. -/
theorem distance_translate (a x y : Ball E) :
    distance (add a x) (add a y) = distance x y := by
  rw [distance,distance,translate_difference,length,length,gyr_norm]

/-- A trip through a third point costs at least the direct distance. -/
theorem distance_triangle (x y z : Ball E) :
    distance x z ≤ distance x y + distance y z := by
  -- Split the displacement at the intermediate point.
  have he : add (opposite x) z =
      add (add (opposite x) y) (gyr (opposite x) y (add (opposite y) z)) := by
    rw [← gyroassociative,add_left_cancel]
  -- The extra gyration leaves the second length unchanged.
  have h : length (gyr (opposite x) y (add (opposite y) z)) =
      length (add (opposite y) z) := by
    rw [length,length,gyr_norm]
  rw [distance,distance,distance,he,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (length_add_le _ _).trans (le_of_eq (congrArg (fun a => _ + a) h))

/-- Reversing a scaled point changes the sign of the scale. -/
theorem opposite_scale (s : ℝ) (x : Ball E) :
    opposite (scale s x) = scale (-s) x := by
  rw [← scale_neg_one,← scale_mul,neg_one_mul]

/-- Two scales on one line have a gap proportional to their difference in absolute value. -/
theorem distance_scale (s t : ℝ) (x : Ball E) :
    distance (scale s x) (scale t x) = 2 * |t-s| * length x := by
  rw [distance,opposite_scale,← scale_add,neg_add_eq_sub,length_scale,mul_assoc]

/-- Affinely parametrized geodesic through the given ordered endpoints. -/
def geodesic (x y : Ball E) (t : ℝ) : Ball E :=
  add x (scale t (add (opposite x) y))

/-- At time zero the path starts at the first point. -/
theorem geodesic_start (x y : Ball E) : geodesic x y 0 = x := by
  rw [geodesic,scale_zero,add_origin]

/-- At time one the path reaches the second point. -/
theorem geodesic_end (x y : Ball E) : geodesic x y 1 = y := by
  rw [geodesic,scale_one,add_left_cancel]

/-- Any two times give the same speed law, including times outside the unit interval. -/
theorem geodesic_dist (x y : Ball E) (s t : ℝ) :
    distance (geodesic x y s) (geodesic x y t) = |t-s| * distance x y := by
  rw [geodesic,geodesic,distance_translate,distance_scale,distance]
  ring

end

end Synergetics.GyroHigher
