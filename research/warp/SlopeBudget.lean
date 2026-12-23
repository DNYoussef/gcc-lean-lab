import Wall

namespace Warp
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A one-sided bound on how fast the slope can drop from a flat
    inner face enforces a uniform penalty in physical radius. -/
theorem slope_budget {a b L : Real} (ha : 0 < a) (hab : a < b) (hL : 0 < L)
    {f d : Real -> Real} (h : Wall a b f d)
    (bound : forall r, Membership.mem (Icc a b) r -> -(L * (r-a)) <= d r) :
    let k := capacity a b
    let w := min (b-a) (k / (2 * L * b^2))
    And (0 < w * (k / (2*b))^2)
      (capacity a b + w * (k / (2*b))^2 <= action a b d) := by
  intro k w
  have hb := ha.trans hab
  have hw := sub_pos.mpr hab
  have hk : 0 < k := by unfold k capacity; positivity
  have wp : 0 < w := lt_min hw (by positivity)
  have aw : a <= a+w := by linarith
  have wb : a+w <= b := by linarith only [show w <= b-a from min_le_left _ _]
  let q := fun r => (r * d r + k / r)^2
  have hc : ContinuousOn q (Icc a b) :=
    ((continuousOn_id.mul h.2.2.1).add (continuousOn_const.div continuousOn_id
      (fun _ hr => (ha.trans_le hr.1).ne'))).pow 2
  have hi : IntervalIntegrable q volume a b := hc.intervalIntegrable_of_Icc hab.le
  have hs : IntervalIntegrable q volume a (a+w) :=
    (hc.mono (Icc_subset_Icc_right wb)).intervalIntegrable_of_Icc aw
  refine And.intro (by positivity) ?_
  rw [decompose ha hab h]
  apply add_le_add_right
  change _ <= intervalIntegral q a b volume
  have large := intervalIntegral.integral_mono_interval (le_refl a) aw wb
    (Filter.Eventually.of_forall (fun r => show 0 <= q r from sq_nonneg _)) hi
  refine le_trans ?_ large
  have pt (r : Real) (hr : Membership.mem (Icc a (a+w)) r) :
      (k / (2*b))^2 <= q r := by
    have ra := hr.1
    have rb := hr.2.trans wb
    have rp := ha.trans_le ra
    have len : r-a <= k/(2*L*b^2) := by
      have h1 := hr.2
      have h2 : w <= k/(2*L*b^2) := min_le_right _ _
      linarith
    have bd : L*(r-a) <= k/(2*b^2) := by
      field_simp at len
      field_simp
      linarith
    have key : r*d r >= -(k/(2*b)) := by
      have h0 := bound r (And.intro ra rb)
      have h1 := mul_le_mul_of_nonneg_left (show -(k/(2*b^2)) <= d r by linarith) rp.le
      have h2 := mul_le_mul_of_nonneg_right rb (show 0 <= k/(2*b^2) by positivity)
      have e : b*(k/(2*b^2)) = k/(2*b) := by field_simp
      linarith
    have ge := div_le_div_of_nonneg_left hk.le rp rb
    have eq : k/b = 2*(k/(2*b)) := by field_simp
    have cmp : k/(2*b) <= r*d r + k/r := by linarith
    exact sq_le_sq' (by linarith [show 0 < k/(2*b) by positivity]) cmp
  have sm := intervalIntegral.integral_mono_on aw intervalIntegrable_const hs pt
  simpa [intervalIntegral.integral_const, smul_eq_mul] using sm

end Warp
#print axioms Warp.slope_budget
