import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-! Outgoing Vaidya in retarded time, areal radius and equal-area angular
coordinates z = cos(theta), phi. Coordinate calculation on the open chart.
All components are independent of phi. No interior or matching law. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Radiation

inductive Axis where
  | time | radial | polar | azimuth
  deriving DecidableEq
open Axis

def sum4 (f : Axis -> Real) := f time + f radial + f polar + f azimuth

def partialAt (u r z : Real) (f : Real -> Real -> Real -> Real) : Axis -> Real
  | time => deriv (fun t => f t r z) u
  | radial => deriv (fun x => f u x z) r
  | polar => deriv (fun y => f u r y) z
  | azimuth => 0

def metric (m r z : Real) : Axis -> Axis -> Real
  | time, time => 2*m/r - 1
  | time, radial | radial, time => -1
  | polar, polar => r^2 / (1-z^2)
  | azimuth, azimuth => r^2 * (1-z^2)
  | _, _ => 0

def inverse (m r z : Real) : Axis -> Axis -> Real
  | radial, radial => 1 - 2*m/r
  | time, radial | radial, time => -1
  | polar, polar => (1-z^2) / r^2
  | azimuth, azimuth => 1 / (r^2 * (1-z^2))
  | _, _ => 0

/-- Upper index first. The last argument v is the time derivative of m. -/
def connection (m r z v : Real) : Axis -> Axis -> Axis -> Real
  | time, time, time => -m/r^2
  | radial, time, time => -v/r + (1-2*m/r)*m/r^2
  | radial, time, radial | radial, radial, time => m/r^2
  | time, polar, polar => r/(1-z^2)
  | time, azimuth, azimuth => r*(1-z^2)
  | radial, polar, polar => -(r-2*m)/(1-z^2)
  | radial, azimuth, azimuth => -(r-2*m)*(1-z^2)
  | polar, radial, polar | polar, polar, radial
  | azimuth, radial, azimuth | azimuth, azimuth, radial => 1/r
  | polar, polar, polar => z/(1-z^2)
  | polar, azimuth, azimuth => z*(1-z^2)
  | azimuth, polar, azimuth | azimuth, azimuth, polar => -z/(1-z^2)
  | _, _, _ => 0

variable {M : Real -> Real} {u r z v : Real}

theorem invertible (m : Real) (hr : 0 < r) (hz : 0 < 1-z^2) (i j : Axis) :
    sum4 (fun k => inverse m r z i k * metric m r z k j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [sum4, inverse, metric] <;> field_simp

theorem torsion_free (m r z v : Real) (i j k : Axis) :
    connection m r z v k i j = connection m r z v k j i := by
  cases i <;> cases j <;> cases k <;> rfl

private theorem metric_d (hm : HasDerivAt M v u) (hr : 0 < r) (hz : 0 < 1-z^2) :
    deriv (fun t => 2*M t/r - 1) u = 2*v/r /\
    deriv (fun x => 2*M u/x - 1) r = -(2*M u)/r^2 /\
    deriv (fun x => x^2/(1-z^2)) r = 2*r/(1-z^2) /\
    deriv (fun x => x^2*(1-z^2)) r = 2*r*(1-z^2) /\
    deriv (fun y => r^2/(1-y^2)) z = 2*r^2*z/(1-z^2)^2 /\
    deriv (fun y => r^2*(1-y^2)) z = -(2*r^2*z) := by
  have h := hasDerivAt_id' r
  have a := ((hasDerivAt_id' z).fun_pow 2).const_sub 1
  refine And.intro ((((hm.const_mul 2).div_const r).sub_const 1).deriv) ?_
  rw [(((hasDerivAt_const r (2*M u)).fun_div h hr.ne').sub_const 1).deriv,
      ((h.fun_pow 2).div_const (1-z^2)).deriv, ((h.fun_pow 2).mul_const (1-z^2)).deriv,
      ((hasDerivAt_const z (r^2)).fun_div a hz.ne').deriv, (a.const_mul (r^2)).deriv]
  norm_num
  constructor <;> ring

set_option maxHeartbeats 1200000 in
theorem compatibility (hm : HasDerivAt M v u) (hr : 0 < r) (hz : 0 < 1-z^2)
    (i j k : Axis) :
    partialAt u r z (fun t x y => metric (M t) x y j k) i =
      sum4 (fun a => connection (M u) r z v a i j * metric (M u) r z a k +
        connection (M u) r z v a i k * metric (M u) r z j a) := by
  have md := metric_d hm hr hz
  cases i <;> cases j <;> cases k <;>
    simp only [partialAt, metric, sum4, connection, md.1,md.2.1,md.2.2.1,md.2.2.2.1,md.2.2.2.2.1,md.2.2.2.2.2, deriv_const,
      zero_mul, mul_zero, add_zero, zero_add] <;> (try field_simp) <;> ring

def tr (m r z v : Real) (i : Axis) := sum4 (fun a => connection m r z v a i a)

theorem trace_connection (m r z v : Real) (i : Axis) :
    tr m r z v i = if i = radial then 2/r else 0 := by
  cases i <;> simp [tr, sum4, connection] <;> ring

/-- Ricci in coordinates. The derivative of the connection trace is
taken after contraction, so the mass needs only one time derivative. -/
def ricci (M : Real -> Real) (u r z : Real) (i j : Axis) :=
  let C := connection (M u) r z (deriv M u)
  sum4 (fun k => partialAt u r z
    (fun t x y => connection (M t) x y (deriv M t) k i j) k) -
  partialAt u r z (fun t x y => tr (M t) x y (deriv M t) i) j +
  sum4 (fun k => tr (M u) r z (deriv M u) k * C k i j -
    sum4 (fun a => C a j k * C k i a))

def nullForm (q : Real) : Axis -> Axis -> Real
  | time, time => q
  | _, _ => 0

set_option maxHeartbeats 4000000 in
theorem ricci_eq (hm : HasDerivAt M v u) (hr : 0 < r) (hz : 0 < 1-z^2) (i j : Axis) :
    ricci M u r z i j = nullForm (-2*v/r^2) i j := by
  have h := hasDerivAt_id' r
  have k := hasDerivAt_id' z
  have s := (k.fun_pow 2).const_sub 1
  have a := (hm.fun_neg.div_const (r^2)).deriv
  have b := (((hasDerivAt_const r (-v)).fun_div h hr.ne').fun_add
    (((((hasDerivAt_const r (2*M u)).fun_div h hr.ne').const_sub 1).mul_const
      (M u)).fun_div (h.fun_pow 2) (pow_ne_zero 2 hr.ne'))).deriv
  have c := ((hasDerivAt_const r (M u)).fun_div (h.fun_pow 2) (pow_ne_zero 2 hr.ne')).deriv
  have d := ((h.sub_const (2*M u)).fun_neg.div_const (1-z^2)).deriv
  have e := ((h.sub_const (2*M u)).fun_neg.mul_const (1-z^2)).deriv
  have f := (k.fun_div s hz.ne').deriv
  have g := (k.fun_mul s).deriv
  have t := ((hasDerivAt_const r 2).fun_div h hr.ne').deriv
  cases i <;> cases j <;>
    simp only [ricci, trace_connection, sum4, partialAt, connection, nullForm, hm.deriv,
      if_true, if_false, reduceCtorEq, deriv_const, a,b,c,d,e,f,g,t, zero_mul, mul_zero,
      add_zero, zero_add, sub_zero] <;> (try field_simp) <;> ring

def scalar (M : Real -> Real) (u r z : Real) :=
  sum4 (fun i => sum4 (fun j => inverse (M u) r z i j * ricci M u r z i j))

def einstein (M : Real -> Real) (u r z : Real) (i j : Axis) :=
  ricci M u r z i j - scalar M u r z / 2 * metric (M u) r z i j

theorem field (hm : HasDerivAt M v u) (hr : 0 < r) (hz : 0 < 1-z^2)
    (i j : Axis) :
    einstein M u r z i j = nullForm (-2*v/r^2) i j := by
  have s : scalar M u r z = 0 := by
    simp [scalar, sum4, ricci_eq hm hr hz, inverse, nullForm]
  rw [einstein, s, ricci_eq hm hr hz]
  ring

/-- Nonnegative contraction for every vector if the mass does not rise.
The source here is the stress tensor times the positive Einstein coupling. -/
theorem energy_sign (hm : HasDerivAt M v u) (hr : 0 < r) (hz : 0 < 1-z^2)
    (hv : v <= 0) (X : Axis -> Real) :
    0 <= sum4 (fun i => sum4 (fun j => einstein M u r z i j * X i * X j)) := by
  simp only [sum4, field hm hr hz, nullForm, zero_mul, add_zero]
  rw [mul_assoc, <- sq]
  exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)

/-- Increasing r with u and angles fixed is an affinely parametrized
null geodesic. The source is along that null direction. -/
theorem rays (m r z v : Real) (k : Axis) :
    metric m r z radial radial = 0 /\ connection m r z v k radial radial = 0 /\
    inverse m r z k time = if k = radial then -1 else 0 := by
  cases k <;> simp [metric, connection, inverse]

def raised (m r z v : Real) (i j : Axis) :=
  sum4 (fun a => inverse m r z i a * nullForm (-2*v/r^2) a j)

/-- Divergence of the source with its first index raised. The derivative
along a ray cancels the geometric dilution term. -/
theorem local_conservation (M : Real -> Real) (u z : Real) (hr : 0 < r) (j : Axis) :
    let C := connection (M u) r z (deriv M u)
    let S := raised (M u) r z (deriv M u)
    sum4 (fun i => partialAt u r z (fun t x y => raised (M t) x y (deriv M t) i j) i +
      sum4 (fun k => C i i k * S k j - C k i j * S i k)) = 0 := by
  have h := ((hasDerivAt_const r (-2*deriv M u)).fun_div
    ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 hr.ne')).fun_neg.deriv
  cases j <;> simp only [partialAt, raised, inverse, nullForm, connection, sum4, h,
    zero_mul, mul_zero, neg_one_mul, zero_add, add_zero, deriv_const, sub_zero]
  field_simp
  ring

end Observer.Radiation
