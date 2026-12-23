import Wall
import IntakeBound

/- This study requires the private Pair build in INTAKE.md.
   It is outside the public build. Compare the supplied wall profile with Warp.profile, using the same
   radial action. This is a scalar estimate, with no physical interpretation. -/
namespace Warp.Cross
open Set
set_option autoImplicit false

variable {a b r : Real} {f : Real -> Real}

/-- Drive's profile class is exactly the local one at the true derivative. -/
theorem valid_iff : Iff (Wall.Valid a b f) (Wall a b f (deriv f)) := by
  constructor
  . intro h
    exact And.intro h.left (And.intro h.right (And.intro h.cont (fun x hx => (h.diff x hx).hasDerivAt)))
  . intro h
    exact { left := h.1, right := h.2.1, diff := fun x hx => (h.2.2.2 x hx).differentiableAt, cont := h.2.2.1 }

/-- The optimizer is the fraction of radial resistance remaining.
    The error weight therefore tends to zero at both faces. -/
theorem resistance_error (ha : 0 < a) (hab : a < b) (hf : Wall.Valid a b f)
    (hr : Membership.mem (Icc a b) r) :
    let p := profile a b r
    capacity a b * (f r - p)^2 <=
      p * (1-p) * (action a b (deriv f) - capacity a b) := by
  intro p
  have opt := (sharp ha hab).1
  rcases hr.1.eq_or_lt with e|har
  . subst r
    unfold p
    simp only [hf.left, opt.1]
    norm_num
  rcases hr.2.eq_or_lt with e|hrb
  . subst r
    unfold p
    simp only [hf.right, opt.2.1]
    norm_num
  let R := Radial.res a r
  let T := Radial.res r b
  let k := capacity a b
  have hk : 0 < k := Wall.capacity_pos ha hab
  have sum : (R+T)*k = 1 := by
    have h : R+T = Radial.res a b := by unfold R T Radial.res; ring
    rw [h, Radial.res_eq ha hab]
    have hb := ha.trans hab
    have d := sub_pos.mpr hab
    unfold k capacity
    field_simp
  have right : T*k = p := by unfold T Radial.res p profile k; ring
  have left : R*k = 1-p := by linarith only [sum, right]
  have h := mul_le_mul_of_nonneg_left (split_cost ha har hrb hf) (sq_nonneg k)
  change k^2 * (R - (R+T)*(1-f r))^2 <=
    k^2 * (R*T*((R+T)*action a b (deriv f)-1)) at h
  have e : k*(R-(R+T)*(1-f r)) = f r-p := by
    rw [mul_sub, <- mul_assoc, mul_comm k (R+T), sum, mul_comm k R, left]
    ring
  rw [<- mul_pow, e] at h
  apply le_trans (mul_le_mul_of_nonneg_left h hk.le)
  change k * _ <= p*(1-p)*(action a b (deriv f)-k)
  rw [<- left, <- right]
  have j : k*((R+T)*action a b (deriv f)-1) = action a b (deriv f)-k := by
    rw [mul_sub, <- mul_assoc, mul_comm k (R+T), sum, one_mul, mul_one]
  rw [<- j]
  exact le_of_eq (by ring)

/-- One bound holds for every radius, including both endpoints. -/
theorem uniform_error (ha : 0 < a) (hab : a < b) (hf : Wall.Valid a b f)
    (hr : Membership.mem (Icc a b) r) :
    4 * capacity a b * (f r - profile a b r)^2 <=
      action a b (deriv f) - capacity a b := by
  have gap := sub_nonneg.mpr ((sharp ha hab).2.2 f (deriv f) (valid_iff.mp hf))
  have h := mul_nonneg (sq_nonneg (2*profile a b r-1)) gap
  linarith only [h, resistance_error ha hab hf hr]

end Warp.Cross

#print axioms Warp.Cross.valid_iff
#print axioms Warp.Cross.resistance_error
#print axioms Warp.Cross.uniform_error
