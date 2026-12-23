import Wall

namespace Warp
open MeasureTheory Set
set_option autoImplicit false

/-- At the minimum both the slope and the profile are forced throughout
    the closed interval, including both faces. -/
theorem rigid {a b : Real} (ha : 0 < a) (hab : a < b)
    {f d : Real -> Real} (h : Wall a b f d) (eq : action a b d = capacity a b) :
    forall r, Membership.mem (Icc a b) r ->
      And (d r = slope a b r) (f r = profile a b r) := by
  have nz (r : Real) (hr : Membership.mem (Icc a b) r) : Not (r = 0) :=
    (ha.trans_le hr.1).ne'
  let q := fun r => (r * d r + capacity a b / r)^2
  have hc : ContinuousOn q (Icc a b) :=
    ((continuousOn_id.mul h.2.2.1).add (continuousOn_const.div continuousOn_id nz)).pow 2
  have sd (r : Real) (hr : Membership.mem (Icc a b) r) : d r = slope a b r := by
    have hz : r * d r + capacity a b / r = 0 := by
      by_contra bad
      have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hab (continuousOn_const (c := (0 : Real))) hc (fun _ _ => sq_nonneg _)
        (Exists.intro r (And.intro hr (sq_pos_of_ne_zero bad)))
      have pos : 0 < defect a b d := by simpa [q, defect] using lt
      linarith only [pos, decompose ha hab h, eq]
    have hn := nz r hr
    unfold slope
    field_simp at hz
    field_simp
    linarith
  intro r hr
  refine And.intro (sd r hr) ?_
  have sub : Set.Subset (uIcc a r) (Icc a b) := by
    rw [uIcc_of_le hr.1]
    exact Icc_subset_Icc_right hr.2
  have hi : IntervalIntegrable d volume a r :=
    (h.2.2.1.mono sub).intervalIntegrable
  have opt := (sharp ha hab).1
  have left := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => h.2.2.2 t (sub ht)) hi
  have right := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (opt.2.2.2 t (sub ht)).congr_deriv (sd t (sub ht)).symm) hi
  linarith only [left, right, h.1, opt.1]

/-- A single stationary point, even at a face, forces strict excess.
    No uniform lower bound on the size of this excess is claimed. -/
theorem stationary_slope_cost {a b : Real} (ha : 0 < a) (hab : a < b)
    {f d : Real -> Real} (h : Wall a b f d)
    (r : Real) (hr : Membership.mem (Icc a b) r) (hz : d r = 0) :
    capacity a b < action a b d := by
  refine lt_of_le_of_ne ((sharp ha hab).2.2 f d h) ?_
  intro eq
  have e := (rigid ha hab h eq.symm r hr).1
  have hb := ha.trans hab
  have hba := sub_pos.mpr hab
  have hp := ha.trans_le hr.1
  have neg : slope a b r < 0 := by
    unfold slope capacity
    exact neg_neg_of_pos (by positivity)
  linarith

end Warp
#print axioms Warp.rigid
#print axioms Warp.stationary_slope_cost
