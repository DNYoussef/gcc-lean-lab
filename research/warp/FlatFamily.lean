import Wall

namespace Warp
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A family with zero derivative at both faces. In the centered reciprocal
    coordinate x, the derivative is proportional to 1 - x^p for even p. -/
theorem flat_family {a b : Real} (ha : 0 < a) (hab : a < b)
    (p : Nat) (hp : 0 < p) (he : Even p) :
    Exists fun f => Exists fun d =>
      And (Wall a b f d) (And (d a = 0) (And (d b = 0)
        (action a b d = capacity a b * (1 + 1 / (2*(p:Real)+1))))) := by
  let k := capacity a b
  let x := fun r => 2 * profile a b r - 1
  let c : Real := ((p:Real) + 1) / p
  let f := fun r => 1/2 + c/2 * (x r - (x r)^(p+1) / ((p:Real)+1))
  let d := fun r => -k / r^2 * c * (1 - (x r)^p)
  let H := fun r => -k/2 * c^2 *
    (x r - 2 * (x r)^(p+1) / ((p:Real)+1) + (x r)^(2*p+1) / (2*(p:Real)+1))
  have pp : 0 < (p:Real) := by exact_mod_cast hp
  have opt := (sharp ha hab).1
  have xa : x a = 1 := by norm_num [x, opt.1]
  have xb : x b = -1 := by simp [x, opt.2.1]
  have ep : (-1:Real)^p = 1 := he.neg_one_pow
  have et : (-1:Real)^(2*p) = 1 := by rw [pow_mul]; norm_num
  have nz (r : Real) (hr : Membership.mem (Icc a b) r) : Not (r = 0) :=
    (ha.trans_le hr.1).ne'
  have dx (r : Real) (hr : Membership.mem (Icc a b) r) :
      HasDerivAt x (-2*k / r^2) r := by
    refine (((opt.2.2.2 r hr).const_mul 2).sub_const 1).congr_deriv ?_
    unfold slope k
    ring
  have hc : ContinuousOn d (Icc a b) := by
    have cx : ContinuousOn x (Icc a b) :=
      fun r hr => (dx r hr).continuousAt.continuousWithinAt
    exact ((continuousOn_const.div (continuousOn_id.pow 2)
      (fun r hr => pow_ne_zero _ (nz r hr))).mul continuousOn_const).mul
        (continuousOn_const.sub (cx.pow p))
  refine Exists.intro f (Exists.intro d (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . refine And.intro ?_ (And.intro ?_ (And.intro hc ?_))
    . simp only [f, xa, one_pow, c]
      field_simp
      ring
    . simp only [f, xb, pow_succ, ep, c]
      field_simp
      ring
    . intro r hr
      have t := dx r hr
      refine (((t.sub ((t.pow (p+1)).div_const ((p:Real)+1))).const_mul (c/2)).const_add
        (1/2)).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, d]
      have hn := nz r hr
      field_simp
      ring
  . simp [d, xa]
  . simp [d, xb, ep]
  . have hi : IntervalIntegrable (fun r => r^2 * (d r)^2) volume a b :=
      ((continuousOn_id.pow 2).mul (hc.pow 2)).intervalIntegrable_of_Icc hab.le
    have hH (r : Real) (hr : Membership.mem (uIcc a b) r) :
        HasDerivAt H (r^2 * (d r)^2) r := by
      rw [uIcc_of_le hab.le] at hr
      have t := dx r hr
      have hn := nz r hr
      have t1 := t.sub (((t.pow (p+1)).const_mul 2).div_const ((p:Real)+1))
      have t2 := (t.pow (2*p+1)).div_const (2*(p:Real)+1)
      refine ((t1.add t2).const_mul (-k/2 * c^2)).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        Nat.cast_ofNat, d, mul_comm 2 p, pow_mul]
      field_simp
      ring
    unfold action
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH hi]
    simp only [H, xa, xb, one_pow, pow_succ, ep, et, c, k]
    field_simp
    ring

/-- There is no fixed positive cost penalty for imposing both flat slopes. -/
theorem flat_approach {a b : Real} (ha : 0 < a) (hab : a < b)
    {eps : Real} (heps : 0 < eps) :
    Exists fun f => Exists fun d =>
      And (Wall a b f d) (And (d a = 0) (And (d b = 0)
        (action a b d < capacity a b + eps))) := by
  have hk : 0 < capacity a b := by
    have hb := ha.trans hab
    have hd := sub_pos.mpr hab
    unfold capacity
    positivity
  have ex := exists_nat_gt (capacity a b / eps)
  cases ex
  rename_i n hn
  have hn0 := lt_trans (div_pos hk heps) hn
  have np : 0 < n := by exact_mod_cast hn0
  have fam := flat_family ha hab (2*n) (by omega) (even_two_mul n)
  cases fam
  rename_i f hf
  cases hf
  rename_i d hd
  refine Exists.intro f (Exists.intro d
    (And.intro hd.1 (And.intro hd.2.1 (And.intro hd.2.2.1 ?_))))
  rw [hd.2.2.2, mul_add, mul_one, add_lt_add_iff_left, mul_one_div]
  push_cast
  field_simp at hn
  field_simp
  nlinarith [mul_pos hn0 heps]

end Warp
#print axioms Warp.flat_family
#print axioms Warp.flat_approach
