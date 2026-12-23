import Pair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/- Pair contains the Lab shell constraints and the Drive taper family.
   See INTAKE.md for source isolation and reproduction. -/
noncomputable section
namespace Warp.Cross
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem combine {R T x y U V : Real} (hR : 0 < R) (hT : 0 < T)
    (h : x + y = 1) (hl : x^2 <= R*U) (hr : y^2 <= T*V) :
    (R - (R+T)*x)^2 <= R*T*((R+T)*(U+V)-1) := by
  have l := mul_le_mul_of_nonneg_left hl (show 0 <= T*(R+T) by positivity)
  have r := mul_le_mul_of_nonneg_left hr (show 0 <= R*(R+T) by positivity)
  rw [show y = 1-x by linarith only [h]] at r
  linear_combination l + r

/-- Excess action controls error at every interior radius, with the exact
    two-interval resistance factor. No monotonicity is assumed. -/
theorem split_cost {a b r : Real} (ha : 0 < a) (har : a < r) (hrb : r < b)
    {f : Real -> Real} (hf : Wall.Valid a b f) :
    let R := Radial.res a r
    let T := Radial.res r b
    (R - (R+T)*(1-f r))^2 <= R*T*((R+T)*Wall.action a b f-1) := by
  intro R T
  have hr := ha.trans har
  have L := Icc_subset_Icc_right (a := a) hrb.le
  have B := Icc_subset_Icc_left (b := b) har.le
  have hl := Radial.capacity ha har
    (fun x hx => (hf.diff x (L hx)).hasDerivAt) (hf.cont.mono L)
  have hb := Radial.capacity hr hrb
    (fun x hx => (hf.diff x (B hx)).hasDerivAt) (hf.cont.mono B)
  rw [hf.left] at hl
  rw [hf.right, sub_zero] at hb
  have hc : ContinuousOn (fun t => (t * deriv f t)^2) (Icc a b) :=
    (continuousOn_id.mul hf.cont).pow 2
  have cost : Wall.action a b f =
      Radial.cost a r (deriv f) + Radial.cost r b (deriv f) := by
    unfold Wall.action Radial.cost
    rw [intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono L).intervalIntegrable_of_Icc har.le)
      ((hc.mono B).intervalIntegrable_of_Icc hrb.le)]
    simp only [mul_pow]
  rw [cost]
  exact combine (Radial.res_pos ha har) (Radial.res_pos hr hrb)
    (by ring_nf : 1-f r + f r = 1) hl hb

variable {a b s H : Real}

def allowance (W : Dominant.Wall a b s H) (v r : Real) :=
  6*H*(r-a)*W.m r / (a^2*s^2*v)

/-- A mass-dependent lower bound for the radial cost of a normalized
    covariant shift. This cost is a comparison functional on the shape. -/
theorem edge_gap (W : Dominant.Wall a b s H) {v r : Real} (hv : 0 < v)
    (har : a < r) (hrb : r < b) {f : Real -> Real}
    (hf : Wall.Valid a b f)
    (shift : forall t, Membership.mem (Icc a b) t -> W.w t = v*f t) :
    let R := Radial.res a r
    let T := Radial.res r b
    (max 0 (R - (R+T)*allowance W v r))^2 <=
      R*T*((R+T)*Wall.action a b f-1) := by
  intro R T
  have ha := W.ha
  have hs := W.hs
  have hr : Membership.mem (Icc a b) r := And.intro har.le hrb.le
  have edge := W.edge_law hr
  rw [shift r hr, shift a (left_mem_Icc.mpr W.hab), hf.left, mul_one] at edge
  have cmp : 1 - f r <= allowance W v r := by
    unfold allowance
    have q := mul_le_mul_of_nonneg_left (neg_le_abs (v*f r-v))
      (show 0 <= a^2*s^2 by positivity)
    field_simp
    linarith only [q, edge]
  have hp : 0 < R+T :=
    add_pos (Radial.res_pos ha har) (Radial.res_pos (ha.trans har) hrb)
  have le : R-(R+T)*allowance W v r <= R-(R+T)*(1-f r) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left cmp hp.le) _
  refine le_trans ?_ (split_cost ha har hrb hf)
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (le.trans (le_abs_self _))

/-- A positive deficit at any one interior radius caps the exponent of
    Drive's twice-matched family for shifts obeying Lab's shell test. -/
theorem soft_ceiling (W : Dominant.Wall a b s H) {v r : Real} (hv : 0 < v)
    (har : a < r) (hrb : r < b) {n : Nat} (hn : 0 < n) (he : Even n)
    (shift : forall t, Membership.mem (Icc a b) t ->
      W.w t = v * Wall.soft a b n t) :
    let R := Radial.res a r
    let T := Radial.res r b
    (n:Real) * (max 0 (R - (R+T)*allowance W v r))^2 < R*T := by
  intro R T
  have ha := W.ha
  have hab := har.trans hrb
  have hR : 0 < R := Radial.res_pos ha har
  have hT : 0 < T := Radial.res_pos (ha.trans har) hrb
  have norm : (R+T)*Wall.capacity a b = 1 := by
    have hb := ha.trans hab
    have hr := ha.trans har
    have hw := sub_pos.mpr hab
    unfold R T Radial.res Wall.capacity
    field_simp
    ring_nf
  have gap := edge_gap W hv har hrb (Wall.soft_valid ha hab hn he) shift
  rw [Wall.soft_action ha hab hn he] at gap
  have hn' : 0 < (n:Real) := by exact_mod_cast hn
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left gap hn'.le) ?_
  change (n:Real) * (R*T*((R+T)*(Wall.capacity a b * (1+_))-1)) < R*T
  rw [<- mul_assoc (R+T), norm, one_mul, add_sub_cancel_left, mul_left_comm]
  apply mul_lt_of_lt_one_right (by positivity)
  field_simp
  nlinarith

/-- At one quarter of the total resistance of [1,2], one mass reading can exclude
    every even taper exponent from twelve onwards. -/
theorem quarter_test (W : Dominant.Wall 1 2 s H) {v : Real} (hv : 0 < v)
    {n : Nat} (hn : 0 < n) (he : Even n)
    (shift : forall t, Membership.mem (Icc 1 2) t ->
      W.w t = v * Wall.soft 1 2 n t)
    (mass : 48*H*W.m (8/7) <= 7*s^2*v) : n < 12 := by
  have hs := W.hs
  have bound : allowance W v (8/7) <= 1/8 := by
    unfold allowance
    field_simp
    linarith only [mass]
  have c := soft_ceiling W hv (r := 8/7) (by norm_num) (by norm_num) hn he shift
  dsimp only at c
  rw [show Radial.res 1 (8/7) = 1/8 by norm_num [Radial.res],
      show Radial.res (8/7) 2 = 3/8 by norm_num [Radial.res]] at c
  have d : (1:Real)/16 <= max 0 (1/8 - (1/8+3/8)*allowance W v (8/7)) :=
    le_max_of_le_right (by linarith only [bound])
  have e := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith only [d]) d)
    (show 0 <= (n:Real) by positivity)
  have h : (n:Real) < 12 := by linarith only [e, c]
  exact_mod_cast h

/-- One continuous mass envelope vanishing at the inner radius enforces
    a common positive excess for every normalized profile in this class.
    The gap is uniform even when the candidate shell data vary. -/
theorem uniform_gap (ha : 0 < a) (hab : a < b) (hs : 0 < s) (hH : 0 < H)
    {v : Real} (hv : 0 < v) {M : Real -> Real}
    (cont : ContinuousAt M a) (core : M a = 0) :
    Exists fun e : Real => And (0 < e)
      (forall (W : Dominant.Wall a b s H) (f : Real -> Real),
        (forall t, Membership.mem (Icc a b) t -> W.m t <= M t) ->
        Wall.Valid a b f ->
        (forall t, Membership.mem (Icc a b) t -> W.w t = v*f t) ->
        1 + e <= Radial.res a b * Wall.action a b f) := by
  let S := Radial.res a b
  have hS : 0 < S := Radial.res_pos ha hab
  have hb := ha.trans hab
  let limit := a*s^2*v/(12*H*b*S)
  have hp : 0 < limit := by unfold limit; positivity
  apply Exists.elim (Metric.continuousAt_iff.mp cont limit hp)
  intro d hd
  have hd0 := hd.1
  let r := a + min (d/2) ((b-a)/2)
  have har : a < r := lt_add_of_pos_right _ (lt_min (by linarith) (by linarith))
  have hrb : r < b := by
    unfold r
    linarith only [min_le_right (d/2) ((b-a)/2), hab]
  have hr := ha.trans har
  have dr : dist r a < d := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr har)]
    unfold r
    linarith only [min_le_left (d/2) ((b-a)/2), hd0]
  have mr := hd.2 dr
  rw [Real.dist_eq, core, sub_zero] at mr
  let R := Radial.res a r
  let T := Radial.res r b
  have hR : 0 < R := Radial.res_pos ha har
  have hT : 0 < T := Radial.res_pos hr hrb
  have sum : R+T = S := by unfold R T S Radial.res; ring_nf
  refine Exists.intro ((R/2)^2/(R*T)) (And.intro (by positivity) ?_)
  intro W f cap hf shift
  have mass := (cap r (And.intro har.le hrb.le)).trans
    ((le_abs_self _).trans mr.le)
  have wid := sub_pos.mpr har
  have bound : S * allowance W v r <= R/2 := by
    calc
      _ <= S * (6*H*(r-a)*limit / (a^2*s^2*v)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left mass (by positivity)) (by positivity)) hS.le
      _ = (r-a)/(2*a*b) := by unfold limit; field_simp; ring_nf
      _ <= (r-a)/(2*a*r) :=
        div_le_div_of_nonneg_left wid.le (by positivity)
          (mul_le_mul_of_nonneg_left hrb.le (by positivity))
      _ = R/2 := by unfold R; rw [Radial.res_eq ha har]; ring_nf
  have g := edge_gap W hv har hrb hf shift
  change (max 0 (R - (R+T)*allowance W v r))^2 <= R*T*((R+T)*Wall.action a b f-1) at g
  rw [sum] at g
  have cmp : R/2 <= max 0 (R - S*allowance W v r) :=
    le_max_of_le_right (by linarith only [bound])
  have sq := (sq_le_sq' (by linarith only [hR,cmp]) cmp).trans g
  rw [add_comm, <- le_sub_iff_add_le]
  refine le_trans (div_le_div_of_nonneg_right sq (by positivity)) ?_
  apply le_of_eq
  change R*T*(S*Wall.action a b f - 1)/(R*T) = S*Wall.action a b f-1
  field_simp

end Warp.Cross
#print axioms Warp.Cross.split_cost
#print axioms Warp.Cross.edge_gap
#print axioms Warp.Cross.soft_ceiling
#print axioms Warp.Cross.quarter_test
#print axioms Warp.Cross.uniform_gap
