import GrossmanKatz.Meta

namespace GK.Meta
open Set intervalIntegral

variable {a b : Real} (u v p s : Weight)

private theorem positive_mass (hab : a < b) : 0 < u.mass a b :=
  integral_pos hab u.cont.continuousOn (fun t _ => (u.pos t).le)
    (Exists.intro a (And.intro (left_mem_Icc.mpr hab.le) (u.pos a)))

/-- A single primitive tests whether the second weights have the stated scale. -/
private theorem detect_scale (hab : a < b) (k : Real)
    (test : forall f, SmoothOn f (Icc a b) -> change s f a b = k * change v f a b) :
    forall x, Membership.mem (Icc a b) x -> s x = k * v x := by
  let r := fun x => s x - k * v x
  have hr : Continuous r := s.cont.sub (continuous_const.mul v.cont)
  let f := fun x => intervalIntegral r a x MeasureTheory.volume
  have has (x : Real) : HasDerivAt f (r x) x :=
    (hr.integral_hasStrictDerivAt a x).hasDerivAt
  have df : deriv f = r := funext fun x => (has x).deriv
  have smooth : SmoothOn f (Icc a b) :=
    And.intro (fun x _ => (has x).differentiableAt) (by rw [df]; exact hr.continuousOn)
  have zero : intervalIntegral (fun x => (r x)^2) a b MeasureTheory.volume = 0 := by
    have eq := test f smooth
    unfold change Weight.integral at eq
    rw [df, <- integral_const_mul] at eq
    have expand : (fun x => (r x)^2) = fun x => s x * r x - k * (v x * r x) := by
      funext x
      unfold r
      ring
    rw [expand, integral_sub (f := fun x => s x * r x) (g := fun x => k * (v x * r x))
      ((s.cont.mul hr).intervalIntegrable _ _)
      ((continuous_const.mul (v.cont.mul hr)).intervalIntegrable _ _), eq, sub_self]
  intro x hx
  by_contra ne
  have nonzero : Ne (r x) 0 := sub_ne_zero.mpr ne
  have pos := integral_pos (f := fun t => (r t)^2) hab (hr.pow 2).continuousOn
    (fun t _ => sq_nonneg _) (Exists.intro x (And.intro hx (sq_pos_of_ne_zero nonzero)))
  exact pos.ne' zero

/-- At fixed local ratios, equality on all smooth paths identifies both
    weights up to the same positive scale, the ratio of the input masses. -/
theorem gradient_scale_iff (hab : a < b)
    (ratio : forall x, Membership.mem (Icc a b) x -> v x / u x = s x / p x) :
    (forall f, SmoothOn f (Icc a b) -> gradient u v f a b = gradient p s f a b) <->
    (forall x, Membership.mem (Icc a b) x ->
      p x = (p.mass a b / u.mass a b) * u x /\ s x = (p.mass a b / u.mass a b) * v x) := by
  have hu := positive_mass u hab
  have hp := positive_mass p hab
  let k := p.mass a b / u.mass a b
  have convert (f : Real -> Real) :
      gradient u v f a b = gradient p s f a b <-> change s f a b = k * change v f a b := by
    unfold gradient k
    rw [div_eq_div_iff hu.ne' hp.ne', div_mul_eq_mul_div, eq_div_iff hu.ne', mul_comm (p.mass a b)]
    exact eq_comm
  constructor
  . intro all x hx
    have eq := detect_scale v s hab k (fun f hf => (convert f).mp (all f hf)) x hx
    have cross := (div_eq_div_iff (u.pos x).ne' (p.pos x).ne').mp (ratio x hx)
    rw [eq] at cross
    refine And.intro ?_ eq
    change p x = k * u x
    apply sub_eq_zero.mp
    have zero : v x * (p x - k * u x) = 0 := by rw [mul_sub, cross]; ring
    exact (mul_eq_zero.mp zero).resolve_left (v.pos x).ne'
  intro scales f _
  apply (convert f).mpr
  unfold change Weight.integral
  rw [<- integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab.le] at hx
  dsimp only [k]
  rw [(scales x hx).2, mul_assoc]

theorem gradient_identifies_weights (hab : a < b)
    (ratio : forall x, Membership.mem (Icc a b) x -> v x / u x = s x / p x)
    (mass : p.mass a b = u.mass a b) :
    (forall f, SmoothOn f (Icc a b) -> gradient u v f a b = gradient p s f a b) <->
    (forall x, Membership.mem (Icc a b) x -> p x = u x /\ s x = v x) := by
  rw [gradient_scale_iff u v p s hab ratio, mass, div_self (positive_mass u hab).ne']
  simp only [one_mul]

#print axioms gradient_scale_iff
#print axioms gradient_identifies_weights
end GK.Meta
