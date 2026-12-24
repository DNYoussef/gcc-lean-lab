import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Coordinates
noncomputable section

def jac (p x : Real) := p*x^(p-1)
def back (p v : Real) := v^((1:Real)/p)
def physical (y : Real) := (1/8:Real)*y^((-3:Real)/5)

theorem derivative (p x : Real) (hx : 0 < x) :
    HasDerivAt (fun z : Real => z^p) (jac p x) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

theorem inverse (p v : Real) (hp : Ne p 0) (hv : 0 < v) : (back p v)^p = v := by
  unfold back
  rw [<- Real.rpow_mul hv.le, show (1:Real)/p*p = 1 by field_simp, Real.rpow_one]

def slope (p q v u : Real) :=
  jac q (back q u) * physical (back q u) / jac p (back p v)

theorem transported (p q v u : Real) (hp : Ne p 0) (hq : Ne q 0)
    (hv : 0 < v) (hu : 0 < u) :
    slope p q v u = q/(8*p) * v^(1/p-1) * u^(1-8/(5*q)) := by
  have state : jac q (back q u) * physical (back q u) =
      q/8 * u^(1-8/(5*q)) := by
    have hb : 0 < back q u := Real.rpow_pos_of_pos hu _
    unfold jac physical
    unfold back at hb
    unfold back
    rw [show 1-8/(5*q) = (1/q)*(q-1+(-3:Real)/5) by field_simp; ring,
        Real.rpow_mul hu.le, Real.rpow_add hb]
    ring
  have time : jac p (back p v) * v^(1/p-1) = p := by
    unfold jac back
    rw [<- Real.rpow_mul hv.le, mul_assoc, <- Real.rpow_add hv,
        show 1/p*(p-1)+(1/p-1) = 0 by field_simp; ring, Real.rpow_zero, mul_one]
  have nz : Ne (jac p (back p v)) 0 := by
    unfold jac back
    exact mul_ne_zero hp (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hv _) _).ne'
  unfold slope
  rw [state]
  apply (div_eq_iff nz).mpr
  calc
    _ = q/(8*p) * u^(1-8/(5*q)) * p := by field_simp
    _ = _ := by
      conv_lhs => arg 2; rw [<- time]
      ring

def width (p : Real) := (3/2:Real)^p - 1
def step (p q : Real) :=
  back q (1 + width p * slope p q (1+width p/2) (1+width p/2*slope p q 1 1))

theorem initial (p q : Real) (hp : Ne p 0) (hq : Ne q 0) :
    slope p q 1 1 = q/(8*p) := by
  rw [transported p q 1 1 hp hq zero_lt_one zero_lt_one, Real.one_rpow, Real.one_rpow,
      mul_one, mul_one]

end
end Coordinates
#print axioms Coordinates.transported

