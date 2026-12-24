import Wall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Variable slope cap on the same scalar comparison functional as
   research/warp/WarpAdvance.lean, Warp.Peak.projection. The limit
   may depend on radius. No constraint equation is assumed. -/
noncomputable section
namespace Warp.Capped
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {a b c : Real} {f d u U : Real -> Real}

def slopeFor (U : Real -> Real) (c t : Real) := -min (U t) (c/t^2)

theorem drop (hab : a <= b) (w : Wall a b f d) :
    intervalIntegral d a b volume = -1 := by
  have res := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
    (fun t ht => w.2.2.2 t (by rwa [uIcc_of_le hab] at ht))
    (w.2.2.1.intervalIntegrable_of_Icc hab)
  simpa [w.1,w.2.1] using res

/-- The cross term omitted by the plain squared-distance bound is a
    nonnegative pointwise product, concentrated on the constrained part. -/
theorem contact {t : Real} (ht : 0 < t) (cap : -(U t) <= d t)
    (hit : u t = slopeFor U c t) :
    0 <= (t^2 * u t + c) * (d t-u t) := by
  unfold slopeFor at hit
  rcases le_total (U t) (c/t^2) with left|right
  . rw [min_eq_left left] at hit
    have h : t^2*U t <= c := by field_simp at left; linarith only [left]
    rw [hit]
    exact mul_nonneg (by linarith only [h]) (sub_nonneg.mpr cap)
  . rw [min_eq_right right] at hit
    have zero : t^2*u t + c = 0 := by rw [hit]; field_simp; ring
    rw [zero,zero_mul]

theorem projection (ha : 0 < a) (hab : a <= b) (w : Wall a b f d)
    (cu : ContinuousOn u (Icc a b)) (du : intervalIntegral u a b volume = -1)
    (cap : forall t, Membership.mem (Icc a b) t -> -U t <= d t)
    (hit : forall t, Membership.mem (Icc a b) t -> u t = slopeFor U c t) :
    action a b u + action a b (fun t => d t-u t) <= action a b d := by
  let v := fun t => d t-u t
  let e := fun (g : Real -> Real) t => t^2*(g t)^2
  have cd := w.2.2.1
  have cv : ContinuousOn v (Icc a b) := cd.sub cu
  have ei (g : Real -> Real) (cg : ContinuousOn g (Icc a b)) :
      IntervalIntegrable (e g) volume a b :=
    ((continuousOn_id.pow 2).mul (cg.pow 2)).intervalIntegrable_of_Icc hab
  let z := fun t => 2*c*v t
  have zi : IntervalIntegrable z volume a b :=
    (continuousOn_const.mul cv).intervalIntegrable_of_Icc hab
  have dz : intervalIntegral z a b volume = 0 := by
    unfold z v
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (cd.intervalIntegrable_of_Icc hab)
        (cu.intervalIntegrable_of_Icc hab),drop hab w,du,sub_self,mul_zero]
  have pt (t : Real) (ht : Membership.mem (Icc a b) t) :
      e u t + e v t <= e d t + z t := by
    unfold e v z
    unfold v
    linarith only [contact (ha.trans_le ht.1) (cap t ht) (hit t ht)]
  have h := intervalIntegral.integral_mono_on hab ((ei u cu).add (ei v cv))
    ((ei d cd).add zi) pt
  rw [intervalIntegral.integral_add (ei u cu) (ei v cv),
      intervalIntegral.integral_add (ei d cd) zi,dz,add_zero] at h
  exact h

end Warp.Capped
#print axioms Warp.Capped.projection
