import CausalCost
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Angular integration of the causal projection bound in the Euclidean plane. -/
set_option autoImplicit false
noncomputable section
namespace Observer.PlanarCost
open Observer.CausalCost MeasureTheory Real

private theorem abs_sin_integral (a : Real) :
    intervalIntegral (fun t => |sin (t + a)|) 0 Real.pi volume = 2 := by
  have per : Function.Periodic (fun t => |sin t|) Real.pi := by
    intro x
    simp only [sin_add_pi, abs_neg]
  rw [intervalIntegral.integral_comp_add_right (fun t => |sin t|) a,
      zero_add, add_comm Real.pi a, per.intervalIntegral_add_eq a 0, zero_add]
  have eq : Set.EqOn (fun t => |sin t|) sin (Set.uIcc 0 Real.pi) := by
    rw [Set.uIcc_of_le pi_pos.le]
    exact fun _ h => abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h.1 h.2)
  rw [intervalIntegral.integral_congr eq, integral_sin, cos_zero, cos_pi]
  norm_num

/-- The unit normal (sin t, cos t) sweeps all unoriented lines once. -/
def coord (z : Complex) (t : Real) : Real := z.re * sin t + z.im * cos t

theorem continuous_coord (z : Complex) : Continuous (coord z) :=
  (continuous_const.mul continuous_sin).add (continuous_const.mul continuous_cos)

/-- A single edge contributes twice its Euclidean length, even at zero. -/
theorem edge_integral (z w : Complex) :
    intervalIntegral (fun t => |coord z t - coord w t|) 0 Real.pi volume = 2 * dist z w := by
  have eq (t : Real) : |coord z t - coord w t| =
      norm (z - w) * |sin (t + (z - w).arg)| := by
    rw [<- abs_of_nonneg (norm_nonneg (z - w)), <- abs_mul, sin_add]
    congr 1
    rw [mul_add, mul_left_comm, mul_left_comm (norm (z - w)) (cos t),
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, Complex.sub_re, Complex.sub_im]
    unfold coord
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul, abs_sin_integral, Complex.dist_eq, mul_comm]

variable {V : Type} {n m : Nat}

/-- Distance between the two supporting lines normal to this direction. -/
def width (z : V -> Complex) (s : Finset V) (hs : s.Nonempty) (t : Real) : Real :=
  s.sup' hs (fun v => coord (z v) t) - s.inf' hs (fun v => coord (z v) t)

theorem continuous_width (z : V -> Complex) (s : Finset V) (hs : s.Nonempty) :
    Continuous (width z s hs) := by
  have c : forall v, Membership.mem s v -> Continuous (coord (z v)) :=
    fun v _ => continuous_coord (z v)
  exact (Continuous.finset_sup'_apply hs c).sub (Continuous.finset_inf'_apply hs c)

/-- The projection of the full real convex hull is exactly the interval
whose endpoint difference occurs in width. -/
theorem hull_projection (z : V -> Complex) (s : Finset V) (hs : s.Nonempty) (t : Real) :
    Set.image (fun w => coord w t) (convexHull Real (Set.image z (s : Set V))) =
      Set.Icc (s.inf' hs (fun v => coord (z v) t)) (s.sup' hs (fun v => coord (z v) t)) := by
  have lin : IsLinearMap Real (fun w => coord w t) := by
    constructor
    . intro x y
      simp only [coord, Complex.add_re, Complex.add_im]
      ring
    . intro c x
      simp only [coord, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
  rw [lin.image_convexHull, Set.image_image]
  let p := fun v => coord (z v) t
  apply Set.Subset.antisymm
  . apply convexHull_min _ (convex_Icc _ _)
    apply Set.image_subset_iff.mpr
    exact fun _ hv => And.intro (Finset.inf'_le p hv) (Finset.le_sup' p hv)
  . have lo := Finset.exists_mem_eq_inf' hs p
    have hi := Finset.exists_mem_eq_sup' hs p
    apply (convex_convexHull Real _).ordConnected.out'
    . exact subset_convexHull Real _ (Exists.intro lo.choose
        (And.intro lo.choose_spec.1 lo.choose_spec.2.symm))
    . exact subset_convexHull Real _ (Exists.intro hi.choose
        (And.intro hi.choose_spec.1 hi.choose_spec.2.symm))

/-- Cauchy's width-integral convention for hull perimeter. A segment
counts twice and a point has perimeter zero. -/
def perimeter (z : V -> Complex) (s : Finset V) (hs : s.Nonempty) : Real :=
  intervalIntegral (width z s hs) 0 Real.pi volume

theorem perimeter_of_projection (P : Plan V n m) (z : V -> Complex)
    (s : Finset V) (hs : s.Nonempty)
    (proj : forall (p : V -> Real) (u v : V), Membership.mem s u -> Membership.mem s v ->
      p u <= p v -> (p v - p u)*n <= cost P (fun a b => |p a - p b|)) :
    perimeter z s hs / 2 * n <= cost P (fun a b => dist (z a) (z b)) := by
  let edge (i : Fin m) (t : Real) := |coord (z (P.tx i)) t - coord (z (P.rx i)) t|
  have step (t : Real) : width z s hs t * n <= Finset.univ.sum (fun i => edge i t) := by
    let p := fun v => coord (z v) t
    have lo := Finset.exists_mem_eq_inf' hs p
    have hi := Finset.exists_mem_eq_sup' hs p
    change (s.sup' hs p - s.inf' hs p) * n <= _
    rw [lo.choose_spec.2, hi.choose_spec.2]
    apply proj p _ _ lo.choose_spec.1 hi.choose_spec.1
    rw [<- lo.choose_spec.2]
    exact Finset.inf'_le p hi.choose_spec.1
  have ce (i : Fin m) : Continuous (edge i) :=
    ((continuous_coord _).sub (continuous_coord _)).abs
  have he : forall i, Membership.mem Finset.univ i -> IntervalIntegrable (edge i) volume 0 Real.pi :=
    fun i _ => (ce i).intervalIntegrable _ _
  have hsum : Continuous (fun t => Finset.univ.sum (fun i => edge i t)) :=
    continuous_finset_sum _ (fun i _ => ce i)
  have hi : IntervalIntegrable (fun t => Finset.univ.sum (fun i => edge i t))
      volume 0 Real.pi := hsum.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on (f := fun t => width z s hs t * n) pi_pos.le
    (((continuous_width z s hs).mul continuous_const).intervalIntegrable 0 Real.pi)
    hi (fun t _ => step t)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_finset_sum he] at h
  unfold edge at h
  simp_rw [edge_integral] at h
  rw [<- Finset.mul_sum] at h
  unfold perimeter cost
  linarith only [h]

/-- Any nonempty finite family of readers. The source may be included.
The positions of all other sites, including relays, are unrestricted. -/
theorem perimeter_bound (P : Plan V n m) (z : V -> Complex)
    (s : Finset V) (hs : s.Nonempty) (h : Local P)
    (read : forall v, Membership.mem s v -> Reads P v) :
    perimeter z s hs / 2 * n <= cost P (fun a b => dist (z a) (z b)) :=
  perimeter_of_projection P z s hs fun p u v hu hv =>
    projection P h p (read u hu) (read v hv)

end Observer.PlanarCost
