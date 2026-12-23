import GrossmanKatz.Geometric
import GrossmanKatz.Base

/- Finite spherical walls, in geometrized units. The functional is the
   positive radial factor of the Alcubierre Eulerian volume integral.
   We do not assume monotonicity or the field equations here. -/
noncomputable section
namespace Warp
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1200000

def capacity (a b : Real) := a*b/(b-a)
def action (a b : Real) (d : Real -> Real) :=
  intervalIntegral (fun r => r^2 * (d r)^2) a b volume

def Wall (a b : Real) (f d : Real -> Real) : Prop :=
  And (f a = 1) (And (f b = 0)
    (And (ContinuousOn d (Icc a b))
      (forall r, Membership.mem (Icc a b) r -> HasDerivAt f (d r) r)))

def defect (a b : Real) (d : Real -> Real) :=
  intervalIntegral (fun r => (r * d r + capacity a b / r)^2) a b volume

/-- An explicit nonnegative excess over the capacity of the annulus. -/
theorem decompose {a b : Real} (ha : 0 < a) (hab : a < b)
    {f d : Real -> Real} (h : Wall a b f d) :
    action a b d = capacity a b + defect a b d := by
  let k := capacity a b
  let H := fun r => -2*k * f r + k^2 / r
  let D := fun r => -2*k * d r - k^2 / r^2
  have nz (r : Real) (hr : Membership.mem (Icc a b) r) : Not (r = 0) :=
    (ha.trans_le hr.1).ne'
  have hi : IntervalIntegrable D volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact (continuousOn_const.mul h.2.2.1).sub
      (continuousOn_const.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero _ (nz r hr)))
  have hu : IntervalIntegrable (fun r => r^2 * (d r)^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact (continuousOn_id.pow 2).mul (h.2.2.1.pow 2)
  have hd (r : Real) (hr : Membership.mem (uIcc a b) r) : HasDerivAt H (D r) r := by
    rw [uIcc_of_le hab.le] at hr
    have t := ((h.2.2.2 r hr).const_mul (-2*k)).add
      ((hasDerivAt_const r (k^2)).div (hasDerivAt_id' r) (nz r hr))
    refine t.congr_deriv ?_
    simp [D, sub_eq_add_neg, neg_div]
  have prim : intervalIntegral D a b volume = k := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    dsimp only [H]
    rw [h.1, h.2.1]
    have hb := ha.trans hab
    have hba := sub_pos.mpr hab
    unfold k capacity
    field_simp
    ring
  have e : defect a b d = action a b d - k := by
    unfold action
    rw [<- prim, <- intervalIntegral.integral_sub hu hi]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hab.le] at hr
    have hn := nz r hr
    change (r * d r + k / r)^2 = r^2 * (d r)^2 - D r
    unfold D
    field_simp
    ring
  change action a b d = k + defect a b d
  linarith only [e]

def profile (a b r : Real) := capacity a b / r - capacity a b / b
def slope (a b r : Real) := -(capacity a b / r^2)

theorem sharp {a b : Real} (ha : 0 < a) (hab : a < b) :
    And (Wall a b (profile a b) (slope a b))
    (And (action a b (slope a b) = capacity a b)
      (forall f d, Wall a b f d -> capacity a b <= action a b d)) := by
  have nz (r : Real) (hr : Membership.mem (Icc a b) r) : Not (r = 0) :=
    (ha.trans_le hr.1).ne'
  have h : Wall a b (profile a b) (slope a b) := by
    refine And.intro ?_ (And.intro (sub_self _) (And.intro ?_ ?_))
    . have hb := ha.trans hab
      have hba := sub_pos.mpr hab
      unfold profile capacity
      field_simp
    . exact (continuousOn_const.div (continuousOn_id.pow 2)
        (fun r hr => pow_ne_zero _ (nz r hr))).neg
    . intro r hr
      have t := ((hasDerivAt_const r (capacity a b)).div
        (hasDerivAt_id' r) (nz r hr)).sub_const (capacity a b / b)
      refine t.congr_deriv ?_
      simp [slope, neg_div]
  refine And.intro h (And.intro ?_ ?_)
  . have zero : defect a b (slope a b) = intervalIntegral (fun _ => (0:Real)) a b volume := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hab.le] at hr
      have hn := nz r hr
      simp only [slope]
      field_simp
      ring
    rw [decompose ha hab h, zero]
    simp
  . intro f d hw
    rw [decompose ha hab hw]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab.le
      (fun _ _ => sq_nonneg _))

/-- The radial cost is unchanged in geometric radius with the correct weight. -/
theorem geometric_action {a b : Real} (ha : 0 < a) (hab : a < b)
    {f d : Real -> Real} (h : Wall a b f d) :
    GK.integral GK.geometric GK.classical
      (fun x => x.val * (GK.D GK.geometric GK.classical (fun y => f y.val) x)^2)
      (GK.geometric (Real.log a)) (GK.geometric (Real.log b)) =
    capacity a b + defect a b d := by
  have hb := ha.trans hab
  have mem (t : Real) (ht : Membership.mem (uIcc (Real.log a) (Real.log b)) t) :
      Membership.mem (Icc a b) (Real.exp t) := by
    rw [uIcc_of_le (Real.log_le_log ha hab.le)] at ht
    exact And.intro ((Real.log_le_iff_le_exp ha).mp ht.1)
      ((Real.le_log_iff_exp_le hb).mp ht.2)
  let g := fun r => r^2 * (d r)^2
  have cg : ContinuousOn g (image Real.exp (uIcc (Real.log a) (Real.log b))) := by
    apply ContinuousOn.mono ((continuousOn_id.pow 2).mul (h.2.2.1.pow 2))
    intro r hr
    apply Exists.elim hr
    intro t ht
    rw [<- ht.2]
    exact mem t ht.1
  have subst := intervalIntegral.integral_comp_mul_deriv'
    (fun t _ => Real.hasDerivAt_exp t) Real.continuous_exp.continuousOn cg
  rw [Real.exp_log ha, Real.exp_log hb] at subst
  rw [<- decompose ha hab h]
  simp only [GK.integral, GK.classical_apply, Equiv.symm_apply_apply]
  unfold action
  refine Eq.trans ?_ subst
  apply intervalIntegral.integral_congr
  intro t ht
  have hd := (GK.hasD_anageometric (a := GK.geometric t) (f := f) (h.2.2.2 _ (mem t ht))).D_eq
  unfold GK.onPos at hd
  simp only [GK.coord, GK.classical_symm, hd, GK.geometric_apply, Function.comp_apply, g]
  ring

end Warp
#print axioms Warp.geometric_action
#print axioms Warp.sharp
