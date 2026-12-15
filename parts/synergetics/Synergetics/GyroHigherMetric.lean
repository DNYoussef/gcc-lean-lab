import Synergetics.GyroHigherSpace

/-!
# The Poincaré metric on the open unit ball

Every Möbius translation is a distance-preserving bijection. The
explicit geodesic through two points is defined for all real times.
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
open Synergetics.Gyro (rapid tanh_bounds tanh_positive tanh_sum rapid_tanh)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem length_nonneg (x : Ball E) : 0 ≤ length x := by
  have h : 0 < 1-‖x.1‖ := sub_pos.mpr (ball_norm x)
  exact div_nonneg (Real.log_nonneg ((one_le_div h).mpr (by linarith [norm_nonneg x.1])))
    (by norm_num)

theorem length_eq_zero (x : Ball E) : length x = 0 ↔ x = origin := by
  constructor
  · intro h
    have he := tanh_length x
    rw [h,Real.tanh_zero] at he
    exact Subtype.ext (norm_eq_zero.mp he.symm)
  · rintro rfl
    simp [length,origin,rapid]

theorem line_len (u : Heading E) (t : ℝ) : length (line u t) = |t| := by
  rw [length,line_norm]
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [← abs_neg (Real.tanh _), ← Real.tanh_neg,
      abs_of_pos (tanh_positive (neg_pos.mpr ht)),rapid_tanh,abs_of_neg ht]
  · simp [rapid]
  · rw [abs_of_pos (tanh_positive ht),rapid_tanh,abs_of_pos ht]

theorem length_scale (r : ℝ) (x : Ball E) : length (scale r x) = |r| * length x := by
  by_cases h : x = origin
  · subst x
    rw [scale_origin,(length_eq_zero (origin : Ball E)).mpr rfl,mul_zero]
  rw [scale,dif_neg h,line_len,abs_mul,abs_of_nonneg (length_nonneg x)]

/-- A sharp bound on the radius under Möbius addition. -/
theorem radius_add_le (x y : Ball E) :
    ‖(add x y).1‖ ≤ (‖x.1‖ + ‖y.1‖) / (1 + ‖x.1‖ * ‖y.1‖) := by
  have hs : den x y ≤ (1 + ‖x.1‖ * ‖y.1‖)^2 := by
    rw [den,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    linarith only [(le_abs_self _).trans (abs_real_inner_le_norm x.1 y.1)]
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

theorem length_add_le (x y : Ball E) : length (add x y) ≤ length x + length y := by
  have he := radius_add_le x y
  have hf : ‖(add x y).1‖ ≤ Real.tanh (length x + length y) := by
    rw [tanh_sum,tanh_length,tanh_length]
    exact he
  have hx := sub_pos.mpr (ball_norm (add x y))
  have hy := sub_pos.mpr (abs_lt.mp (tanh_bounds (length x + length y))).2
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

theorem distance_nonneg (x y : Ball E) : 0 ≤ distance x y :=
  mul_nonneg (by norm_num) (length_nonneg _)

theorem distance_eq_zero (x y : Ball E) : distance x y = 0 ↔ x = y := by
  rw [distance,mul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),length_eq_zero]
  constructor
  · intro h
    exact add_injective (opposite x) ((opposite_add x).trans h.symm)
  · rintro rfl
    exact opposite_add x

theorem distance_symm (x y : Ball E) : distance x y = distance y x := by
  have h := opposite_sum y (opposite x)
  rw [opposite_opposite] at h
  rw [distance,distance,gyrocommutative (opposite x) y,← h,length,length,gyr_norm]
  simp only [opposite,norm_neg]

theorem distance_translate (a x y : Ball E) :
    distance (add a x) (add a y) = distance x y := by
  rw [distance,distance,translate_difference,length,length,gyr_norm]

theorem distance_triangle (x y z : Ball E) :
    distance x z ≤ distance x y + distance y z := by
  have he : add (opposite x) z =
      add (add (opposite x) y) (gyr (opposite x) y (add (opposite y) z)) := by
    rw [← gyroassociative,add_left_cancel]
  have h : length (gyr (opposite x) y (add (opposite y) z)) =
      length (add (opposite y) z) := by
    rw [length,length,gyr_norm]
  rw [distance,distance,distance,he,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (length_add_le _ _).trans (le_of_eq (congrArg (fun a => _ + a) h))

theorem opposite_scale (s : ℝ) (x : Ball E) :
    opposite (scale s x) = scale (-s) x := by
  rw [← scale_neg_one,← scale_mul,neg_one_mul]

theorem distance_scale (s t : ℝ) (x : Ball E) :
    distance (scale s x) (scale t x) = 2 * |t-s| * length x := by
  rw [distance,opposite_scale,← scale_add,neg_add_eq_sub,length_scale,mul_assoc]

/-- Affinely parametrized geodesic through the given ordered endpoints. -/
def geodesic (x y : Ball E) (t : ℝ) : Ball E :=
  add x (scale t (add (opposite x) y))

theorem geodesic_start (x y : Ball E) : geodesic x y 0 = x := by
  rw [geodesic,scale_zero,add_origin]

theorem geodesic_end (x y : Ball E) : geodesic x y 1 = y := by
  rw [geodesic,scale_one,add_left_cancel]

theorem geodesic_dist (x y : Ball E) (s t : ℝ) :
    distance (geodesic x y s) (geodesic x y t) = |t-s| * distance x y := by
  rw [geodesic,geodesic,distance_translate,distance_scale,distance]
  ring

end

end Synergetics.GyroHigher
