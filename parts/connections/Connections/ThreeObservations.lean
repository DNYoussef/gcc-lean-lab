import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three reports in one real inner product space

Normalize the squared distance from the constant report to the joint
report to one. The two squared distances to these endpoints are model
inputs. They do not prescribe how far apart two incomparable reports
must be. See ObservationGeometry.md for the three-card interpretation.
-/
namespace Connections.ThreeObservations
noncomputable section

def ratio : Real := 1 - 2 * Real.log 2 / (3 * Real.log 3)

-- On three equally likely cards the singleton answer occurs once and
-- has surprise log 3. The other answer has surprise log (3/2) twice.
-- The identity calculation knows those frequencies, not the source type.
theorem three_card_entropy :
    (Real.log 3 + 2 * Real.log (3 / 2)) / 3 / Real.log 3 = ratio := by
  have p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have r : Ne (3 * Real.log 3) 0 := ne_of_gt (by linarith only [p])
  have eq : (1 - ratio) * (3 * Real.log 3) = 2 * Real.log 2 := by
    apply (eq_div_iff r).mp
    unfold ratio
    ring
  rw [Real.log_div (by norm_num : Ne (3 : Real) 0) (by norm_num : Ne (2 : Real) 0)]
  apply (div_eq_iff (ne_of_gt p)).mpr
  linarith only [eq]

-- Strict integer comparisons and monotonicity of the logarithm suffice.
theorem ratio_bounds : 4/7 < ratio /\ ratio < 2/3 := by
  have p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have r : Ne (3 * Real.log 3) 0 := ne_of_gt (by linarith only [p])
  have eq : (1 - ratio) * (3 * Real.log 3) = 2 * Real.log 2 := by
    apply (eq_div_iff r).mp
    unfold ratio
    ring
  have lo : Real.log ((2:Real)^14) < Real.log ((3:Real)^9) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hi : Real.log 3 < Real.log ((2:Real)^2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at lo
  rw [Real.log_pow] at hi
  norm_num at lo hi
  constructor
  . by_contra no
    have bad := mul_le_mul_of_nonneg_right (le_of_not_gt no) p.le
    linarith only [bad, eq, lo]
  . by_contra no
    have bad := mul_le_mul_of_nonneg_right (le_of_not_gt no) p.le
    linarith only [bad, eq, hi]

theorem radius_bounds :
    2/9 < ratio * (1-ratio) /\ ratio * (1-ratio) < 12/49 := by
  have h := ratio_bounds
  constructor
  . have first : 0 < ratio - 1/3 := by linarith [h.1]
    linarith only [mul_pos first (sub_pos.mpr h.2)]
  . have second : 0 < ratio - 3/7 := by linarith [h.1]
    linarith only [mul_pos (sub_pos.mpr h.1) second]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace Real V]

def sq (x : V) : Real := Norm.norm x ^ 2

-- Do not assume the three pair distances agree.
theorem sum_identity (u v w : V) :
    sq (u-v) + sq (u-w) + sq (v-w) + sq (u+v+w)
      = 3 * (sq u + sq v + sq w) := by
  unfold sq
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
      norm_add_sq_real, norm_add_sq_real, inner_add_left]
  ring

def Sides (c j : V) (h : Real) (x : V) :=
  sq (x-c) = h /\ sq (x-j) = 1-h

-- h is the coordinate along the joint axis measured from c.
def center (c j : V) (h : Real) := c + HSMul.hSMul h (j-c)

-- Subtract squared side lengths to fix the component on the joint axis.
theorem residual {c j x : V} {h : Real}
    (unit : sq (j-c) = 1) (sides : Sides c j h x) :
    sq (x-center c j h) = h*(1-h) := by
  have right : sq ((x-c)-(j-c)) = 1-h := by
    rw [sub_sub_sub_cancel_right]
    exact sides.2
  have left := sides.1
  unfold sq at unit left right
  rw [norm_sub_sq_real, unit, left] at right
  have axis : inner Real (x-c) (j-c) = h := by linarith only [right]
  unfold center sq
  rw [<- sub_sub, norm_sub_sq_real, real_inner_smul_right, axis, left,
      norm_smul, mul_pow, unit, Real.norm_eq_abs, sq_abs]
  ring

variable {c j x y z : V} {h s : Real}

theorem pair_bound (unit : sq (j-c) = 1)
    (hx : Sides c j h x) (hy : Sides c j h y) :
    sq (x-y) <= 4*h*(1-h) := by
  let m := center c j h
  have a : sq (x-m) = h*(1-h) := residual unit hx
  have b : sq (y-m) = h*(1-h) := residual unit hy
  have id : sq (x-y) + sq ((x-m)+(y-m)) = 4*h*(1-h) := by
    rw [<- sub_sub_sub_cancel_right x y m]
    unfold sq at a b
    unfold sq
    rw [norm_sub_sq_real, norm_add_sq_real, a, b]
    ring
  linarith only [id, show 0 <= sq ((x-m)+(y-m)) from sq_nonneg _]

-- The squared norm of the residual sum is the unused part of the bound.
theorem simultaneous (unit : sq (j-c) = 1)
    (hx : Sides c j h x) (hy : Sides c j h y) (hz : Sides c j h z) :
    sq (x-y) + sq (x-z) + sq (y-z) <= 9*h*(1-h) := by
  let m := center c j h
  have id := sum_identity (x-m) (y-m) (z-m)
  have a : sq (x-m) = h*(1-h) := residual unit hx
  have b : sq (y-m) = h*(1-h) := residual unit hy
  have d : sq (z-m) = h*(1-h) := residual unit hz
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right, a, b, d] at id
  have nn : 0 <= sq ((x-m)+(y-m)+(z-m)) := sq_nonneg _
  linarith only [id, nn]

theorem common_bound (unit : sq (j-c) = 1)
    (hx : Sides c j h x) (hy : Sides c j h y) (hz : Sides c j h z)
    (xy : sq (x-y) = s) (xz : sq (x-z) = s) (yz : sq (y-z) = s) :
    s <= 3*h*(1-h) := by
  linarith only [simultaneous unit hx hy hz, xy, xz, yz]

-- Even lower bounds of three quarters on all three pairs are inconsistent.
theorem obstruction (unit : sq (j-c) = 1)
    (hx : Sides c j ratio x) (hy : Sides c j ratio y) (hz : Sides c j ratio z)
    (xy : 3/4 <= sq (x-y)) (xz : 3/4 <= sq (x-z)) (yz : 3/4 <= sq (y-z)) :
    False := by
  linarith only [simultaneous unit hx hy hz, xy, xz, yz, radius_bounds.2]

-- In the prescribed contrast lines, there are only two choices.
theorem contrast_lines (unit : sq (j-c) = 1)
    (hx : Sides c j h x) (hy : Sides c j h y)
    (u v : V) (a b : Real) (hu : sq u = 1) (hv : sq v = 1)
    (angle : inner Real u v = -1/2)
    (onX : x - center c j h = HSMul.hSMul a u)
    (onY : y - center c j h = HSMul.hSMul b v) :
    sq (x-y) = h*(1-h) \/ sq (x-y) = 3*h*(1-h) := by
  have ax := residual unit hx
  have byy := residual unit hy
  unfold sq at hu hv ax byy
  rw [onX, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu, mul_one] at ax
  rw [onY, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv, mul_one] at byy
  have step : sq (x-y) = 2*h*(1-h) + a*b := by
    rw [<- sub_sub_sub_cancel_right x y (center c j h), onX, onY]
    unfold sq
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, angle,
        norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, hu, hv, ax, byy]
    ring
  have split : (a-b)*(a+b) = 0 := by linarith only [ax,byy]
  cases mul_eq_zero.mp split with
  | inl eq =>
    right
    rw [sub_eq_zero.mp eq] at step
    linarith only [step,byy]
  | inr eq =>
    left
    rw [eq_neg_of_add_eq_zero_left eq] at step
    linarith only [step,byy]

abbrev Space := EuclideanSpace Real (Fin 3)
def pt (a b d : Real) : Space := WithLp.toLp 2 ![a,b,d]

private theorem coords (a b d r t v : Real) :
    sq (pt a b d - pt r t v) = (a-r)^2 + (b-t)^2 + (d-v)^2 := by
  simp only [sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rfl

-- The two remaining coordinates are free. No prescribed contrast lines.
theorem pair_realized :
    exists c j x y : Space, sq (j-c) = 1 /\
      Sides c j ratio x /\ Sides c j ratio y /\ sq (x-y) = 3/4 := by
  let a := Real.sqrt (ratio*(1-ratio)-3/16)
  let b := Real.sqrt (3/16)
  have ha : a^2 = ratio*(1-ratio)-3/16 :=
    Real.sq_sqrt (by linarith only [radius_bounds.1])
  have hb : b^2 = 3/16 := Real.sq_sqrt (by norm_num)
  refine Exists.intro (pt 0 0 0) (Exists.intro (pt 1 0 0)
    (Exists.intro (pt ratio a b) (Exists.intro (pt ratio a (-b)) ?_)))
  simp only [Sides, coords]
  repeat' constructor
  all_goals linarith only [ha, hb]

-- Three equiangular transverse vectors attain the simultaneous bound.
theorem sharp :
    exists c j x y z : Space, sq (j-c) = 1 /\
      Sides c j ratio x /\ Sides c j ratio y /\ Sides c j ratio z /\
      sq (x-y) = 3*ratio*(1-ratio) /\ sq (x-z) = 3*ratio*(1-ratio) /\
      sq (y-z) = 3*ratio*(1-ratio) := by
  let a := Real.sqrt (ratio*(1-ratio))
  let b := Real.sqrt (3*ratio*(1-ratio)/4)
  have ha : a^2 = ratio*(1-ratio) := Real.sq_sqrt (by linarith only [radius_bounds.1])
  have hb : b^2 = 3*ratio*(1-ratio)/4 := Real.sq_sqrt (by linarith only [radius_bounds.1])
  refine Exists.intro (pt 0 0 0) (Exists.intro (pt 1 0 0) (Exists.intro (pt ratio a 0)
    (Exists.intro (pt ratio (-a/2) b) (Exists.intro (pt ratio (-a/2) (-b)) ?_))))
  simp only [Sides, coords]
  repeat' constructor
  all_goals linarith only [ha, hb]

end
end Connections.ThreeObservations
