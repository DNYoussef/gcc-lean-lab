import Nonunique
import PositiveSlack
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
namespace CertifiedClock
open BalancedRectangle
noncomputable section

def strength (K W J : Real) := K*W/(4*J)
def ripple (c D w r : Real) := (c*Real.cos (w*r))*(D*(r*(1-r)))
def logChange (c D w r : Real) := Real.log (1+ripple c D w r)
def fraction (T : Real -> Real) (a b x : Real) := (T x-T a)/(T b-T a)

theorem log_bound {u : Real} (hu : |u| <= 1/2) : |Real.log (1+u)| <= 2*|u| := by
  have uz := abs_le.mp hu
  have pos : 0 < 1+u := by linarith only [uz.1]
  have upper := Real.log_le_sub_one_of_pos pos
  have lower := Real.log_le_sub_one_of_pos (div_pos zero_lt_one pos)
  rw [Real.log_div one_ne_zero pos.ne',Real.log_one] at lower
  have gap : u/(1+u) <= Real.log (1+u) := by
    rw [show u/(1+u) = 1-1/(1+u) by field_simp [pos.ne'] <;> ring]
    linarith only [lower]
  have scale := mul_le_mul_of_nonneg_left (show 1/2 <= 1+u by linarith only [uz.1])
    (show 0 <= 2*|u| by positivity)
  have small : -(2*|u|) <= u/(1+u) := by
    apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [show u/(1+u)*(1+u) = u by field_simp [pos.ne']]
    linarith only [scale,neg_le_abs u]
  exact abs_le.mpr (And.intro (small.trans gap)
    (by linarith only [upper,le_abs_self u,abs_nonneg u]))

theorem ripple_bound {c D w r : Real} (hc : |c| <= 1) (hd : 0 <= D)
    (hr : 0 <= r) (hr1 : r <= 1) :
    |ripple c D w r| <= D*(r*(1-r)) := by
  have nonneg := mul_nonneg hd (mul_nonneg hr (sub_nonneg.mpr hr1))
  have cosBound := Real.abs_cos_le_one (w*r)
  have factor : |c*Real.cos (w*r)| <= 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hc cosBound (abs_nonneg _) zero_le_one
  unfold ripple
  rw [abs_mul,abs_of_nonneg nonneg]
  simpa using mul_le_mul_of_nonneg_right factor nonneg

theorem factor_positive {c D w r : Real} (hc : |c| <= 1) (hd : 0 <= D)
    (hD : D <= 1) (hr : 0 <= r) (hr1 : r <= 1) :
    3/4 <= 1+ripple c D w r := by
  have x := ripple_bound (w:=w) hc hd hr hr1
  have quart : r*(1-r) <= 1/4 := by nlinarith only [sq_nonneg (r-1/2)]
  have prod := mul_le_mul hD quart (mul_nonneg hr (sub_nonneg.mpr hr1)) zero_le_one
  linarith only [x,prod,neg_le_abs (ripple c D w r)]

theorem pointwise {c w K W J r depth : Real} (hc : |c| <= 1) (hK : 0 <= K)
    (hW : 0 < W) (hJ : 0 < J) (small : strength K W J <= 1)
    (hr : 0 <= r) (hr1 : r <= 1) (ends : W*min r (1-r) <= J*depth) :
    |logChange c (strength K W J) w r| <= K/2*depth := by
  let D := strength K W J
  have hd : 0 <= D := by unfold D strength; positivity
  have x := ripple_bound (w:=w) hc hd hr hr1
  have quart : r*(1-r) <= 1/4 := by nlinarith only [sq_nonneg (r-1/2)]
  have limited := mul_le_mul small quart (mul_nonneg hr (sub_nonneg.mpr hr1)) zero_le_one
  have near : |ripple c D w r| <= 1/2 := by change D <= 1 at small; nlinarith only [x,limited,small,quart]
  have depthBound : r*(1-r) <= min r (1-r) :=
    le_min (by nlinarith only [sq_nonneg r]) (by nlinarith only [sq_nonneg (1-r)])
  have coef : 0 <= K/(2*J) := by positivity
  unfold logChange
  calc
    _ <= 2*|ripple c D w r| := log_bound near
    _ <= 2*(D*(r*(1-r))) := by linarith only [x]
    _ <= 2*(D*min r (1-r)) := by
      linarith only [mul_le_mul_of_nonneg_left depthBound hd]
    _ = (K/(2*J))*(W*min r (1-r)) := by unfold D strength; ring
    _ <= (K/(2*J))*(J*depth) := mul_le_mul_of_nonneg_left ends coef
    _ = K/2*depth := by field_simp [hJ.ne']

def Regular (B : Rect) (T J : Real -> Real) : Prop :=
  forall x, InX B x -> HasDerivAt T (J x) x /\ 0 < J x /\ J x <= J B.x1

private theorem segment (B : Rect) {T J : Real -> Real} (regular : Regular B T J)
    {u v : Real} (ul : B.x0 <= u) (uv : u < v) (vh : v <= B.x1) :
    0 < T v-T u /\ T v-T u <= J B.x1*(v-u) := by
  have ctn : ContinuousOn T (Set.Icc u v) := fun x hx =>
    ((regular x (And.intro (ul.trans hx.1) (hx.2.trans vh))).1).continuousAt.continuousWithinAt
  have mid := exists_hasDerivAt_eq_slope T J uv ctn
    (fun x hx => (regular x (And.intro (ul.trans hx.1.le) (hx.2.le.trans vh))).1)
  let x := mid.choose
  have inside := mid.choose_spec.1
  have hj := (regular x (And.intro (ul.trans inside.1.le) (inside.2.le.trans vh))).2
  have gap : 0 < v-u := sub_pos.mpr uv
  have eqn := (eq_div_iff gap.ne').mp mid.choose_spec.2
  change J x*(v-u) = T v-T u at eqn
  rw [<- eqn]
  exact And.intro (mul_pos hj.1 gap) (mul_le_mul_of_nonneg_right hj.2 gap.le)

private theorem segment_le (B : Rect) {T J : Real -> Real} (regular : Regular B T J)
    {u v : Real} (ul : B.x0 <= u) (uv : u <= v) (vh : v <= B.x1) :
    0 <= T v-T u /\ T v-T u <= J B.x1*(v-u) := by
  rcases lt_or_eq_of_le uv with h | h
  next =>
    have both := segment B regular ul h vh
    exact And.intro both.1.le both.2
  next => subst v; simp
theorem normalized_bounds (B : Rect) {T J : Real -> Real} (regular : Regular B T J)
    (width : B.x0 < B.x1) (x : Real) (hx : InX B x) :
    let W := T B.x1-T B.x0
    let r := fraction T B.x0 B.x1 x
    0 <= r /\ r <= 1 /\ W*min r (1-r) <= J B.x1*min (x-B.x0) (B.x1-x) := by
  dsimp only
  let W := T B.x1-T B.x0
  let r := fraction T B.x0 B.x1 x
  have wpos : 0 < W := (segment B regular le_rfl width le_rfl).1
  have l := segment_le B regular le_rfl hx.1 hx.2
  have h := segment_le B regular hx.1 hx.2 le_rfl
  have r0 : 0 <= r := div_nonneg l.1 wpos.le
  have r1 : r <= 1 := (div_le_one wpos).mpr (by change T x-T B.x0 <= W; unfold W; linarith only [h.1])
  have lr : W*r = T x-T B.x0 := by
    change W*((T x-T B.x0)/W) = _
    field_simp [wpos.ne']
  have rr : W*(1-r) = T B.x1-T x := by rw [mul_sub,lr,mul_one]; unfold W; ring
  refine And.intro r0 (And.intro r1 ?_)
  change W*min r (1-r) <= _
  by_cases near : x-B.x0 <= B.x1-x
  next =>
    rw [min_eq_left near]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) wpos.le).trans (lr.trans_le l.2)
  next =>
    rw [min_eq_right (le_of_not_ge near)]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) wpos.le).trans (rr.trans_le h.2)

def wave (B : Rect) (T J : Real -> Real) (m c w x : Real) :=
  logChange c (strength (m*(B.y1-B.y0)) (T B.x1-T B.x0) (J B.x1)) w
    (fraction T B.x0 B.x1 x)

theorem optimal (B : Rect) {T J : Real -> Real} (regular : Regular B T J)
    (width : B.x0 < B.x1) (H : Surface) {m c : Real} (w : Real) (hm : 0 <= m)
    (density : NonuniqueOptimum.Density B H m) (hc : |c| <= 1)
    (budget : m*(B.y1-B.y0)*(B.x1-B.x0) <= 4) :
    Uniform B H (fun x => rowPart B H x + wave B T J m c w x) (colPart B H) (full B H/4) /\
      IsLeast (feasible B H) (full B H/4) := by
  apply NonuniqueOptimum.perturbOptimal B H m hm density
  intro x hx
  have span := segment B regular le_rfl width le_rfl
  have hJ := (regular B.x1 (And.intro B.orderedX le_rfl)).2.1
  have Kpos := mul_nonneg hm (sub_nonneg.mpr B.orderedY)
  have Dsmall : strength (m*(B.y1-B.y0)) (T B.x1-T B.x0) (J B.x1) <= 1 := by
    apply (div_le_one (mul_pos (by norm_num : (0:Real)<4) hJ)).mpr
    have l := mul_le_mul_of_nonneg_left span.2 Kpos
    have r := mul_le_mul_of_nonneg_right budget hJ.le
    nlinarith only [l,r]
  have rb := normalized_bounds B regular width x hx
  exact pointwise hc Kpos span.1 hJ Dsmall rb.1 rb.2.1 rb.2.2

def m4J (h x : Real) := Real.sqrt ((2*x-(1/2:Real)^2)*(2*x-h^2))

theorem m4_optimal {h c : Real} (hlo : 1/2 <= h) (hhi : h <= 13/10)
    (T : Real -> Real) (derivative : forall x : Real, 1 <= x -> x <= 3/2 ->
      HasDerivAt T (m4J h x) x) (hc : |c| <= 1) (w : Real) :
    let B := PositiveSlack.m4Box h hlo
    Uniform B (logFlux 2) (fun x => rowPart B (logFlux 2) x + wave B T (m4J h) (32/121) c w x)
      (colPart B (logFlux 2)) (full B (logFlux 2)/4) /\
      IsLeast (feasible B (logFlux 2)) (full B (logFlux 2)/4) := by
  let B := PositiveSlack.m4Box h hlo
  have regular : Regular B T (m4J h) := by
    intro x hx
    change 1 <= x /\ x <= 3/2 at hx
    have hsq : h^2 <= (13/10:Real)^2 := by
      have prod := mul_nonneg (sub_nonneg.mpr hhi) (show 0 <= 13/10+h by linarith)
      nlinarith only [prod]
    have f : 0 < 2*x-(1/2:Real)^2 := by nlinarith only [hx.1]
    have g : 0 < 2*x-h^2 := by nlinarith only [hx.1,hsq]
    refine And.intro (derivative x hx.1 hx.2) (And.intro (Real.sqrt_pos.mpr (mul_pos f g)) ?_)
    apply Real.sqrt_le_sqrt
    change (2*x-(1/2:Real)^2)*(2*x-h^2) <= (2*(3/2)-(1/2:Real)^2)*(2*(3/2)-h^2)
    apply mul_le_mul (by linarith only [hx.2]) (by linarith only [hx.2]) g.le
    nlinarith
  apply optimal B regular (by norm_num [B,PositiveSlack.m4Box]) (logFlux 2)
    (w:=w) (m:=32/121) (by norm_num) (PositiveSlack.m4_density hlo hhi) hc
  change (32/121:Real)*(h-1/2)*(3/2-1) <= 4
  linarith only [hhi]

theorem midpoint_factor (c D w : Real) :
    1+ripple c D w (1/2) = 1+c*D/4*Real.cos (w/2) := by
  unfold ripple
  rw [show w*(1/2) = w/2 by ring]
  ring

def trigPrimitive (w t : Real) :=
  t*(1-t)*Real.sin (w*t)/w + ((1-2*t)*Real.cos (w*t)-1)/w^2 +
    2*Real.sin (w*t)/w^3

theorem trig_derivative {w : Real} (hw : Ne w 0) (r : Real) :
    HasDerivAt (trigPrimitive w) (r*(1-r)*Real.cos (w*r)) r := by
  have dx := hasDerivAt_id' r
  have dz : HasDerivAt (fun t : Real => w*t) w r := by simpa using dx.const_mul w
  have d1 := ((dx.mul (dx.const_sub 1)).mul dz.sin).div_const w
  have d2 := ((((dx.const_mul 2).const_sub 1).mul dz.cos).sub_const 1).div_const (w^2)
  have d3 := (dz.sin.const_mul 2).div_const (w^3)
  convert (d1.add d2).add d3 using 1 <;> first | rfl | (simp only [Pi.mul_apply]; field_simp [hw]; ring)

def changed (T : Real -> Real) (a b c D w x : Real) :=
  let W := T b-T a
  let r := fraction T a b x
  W*(r + c*D*trigPrimitive w r)

theorem changed_derivative {T : Real -> Real} {a b x J c D w : Real}
    (ht : HasDerivAt T J x) (hw : Ne w 0) (hs : Ne (T b-T a) 0) :
    HasDerivAt (changed T a b c D w)
      (J*(1+ripple c D w (fraction T a b x))) x := by
  let W := T b-T a
  let r := fraction T a b x
  have dr : HasDerivAt (fraction T a b) (J/W) x :=
    (ht.sub_const (T a)).div_const W
  have di := (trig_derivative hw r).comp x dr
  have dv := (dr.add (di.const_mul (c*D))).const_mul W
  convert dv using 1 <;> first | rfl | (unfold ripple r W; field_simp [hs])

end
end CertifiedClock

#print axioms CertifiedClock.log_bound
#print axioms CertifiedClock.ripple_bound
#print axioms CertifiedClock.factor_positive
#print axioms CertifiedClock.normalized_bounds
#print axioms CertifiedClock.optimal
#print axioms CertifiedClock.m4_optimal
#print axioms CertifiedClock.midpoint_factor

#print axioms CertifiedClock.trig_derivative
#print axioms CertifiedClock.changed_derivative
