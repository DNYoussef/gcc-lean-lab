import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PowerGuide
noncomputable section
variable {x t : Real}

def exponent (m t : Real) := (m + 1) / t - 1

theorem zero (m : Real) (ht : Ne t 0) : exponent m t = 0 <-> t = m + 1 := by
  rw [exponent, sub_eq_zero, div_eq_iff ht, one_mul, eq_comm]

theorem one (m : Real) (ht : Ne t 0) : exponent m t = 1 <-> t = (m + 1) / 2 := by
  rw [exponent, sub_eq_iff_eq_add, div_eq_iff ht]
  constructor <;> intro h <;> linarith

theorem distinct (m : Real) (ht : Ne t 0) :
    Not (t = m + 1 /\ t = (m + 1) / 2) := by
  intro h
  exact ht (by linarith [h.1, h.2])

theorem reciprocal (t : Real) : exponent (-1) t = -1 := by
  simp [exponent]

theorem inverse (hx : 0 < x) (ht : Ne t 0) :
    (x ^ t) ^ (1 / t) = x := by
  rw [one_div, Real.rpow_rpow_inv hx.le ht]

theorem derivative (hx : 0 < x) (t : Real) :
    HasDerivAt (fun z : Real => z ^ t) (t * x ^ (t - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

-- The signed Jacobian is essential when the new time runs backwards.
theorem transformed (k m : Real) (hx : 0 < x) (ht : Ne t 0) :
    k * x ^ m / (t * x ^ (t - 1)) = (k / t) * (x ^ t) ^ exponent m t := by
  have key : t * exponent m t = m - (t - 1) := by
    unfold exponent
    field_simp
    ring
  rw [<- Real.rpow_mul hx.le, key, Real.rpow_sub hx m (t - 1)]
  ring

theorem valid (hx : 0 < x) (ht : Ne t 0) :
    Ne (t * x ^ (t - 1)) 0 :=
  mul_ne_zero ht (Real.rpow_pos_of_pos hx _).ne'

theorem constantBody (k m : Real) (hx : 0 < x) (ht : Ne t 0) (h : t = m + 1) :
    k * x ^ m / (t * x ^ (t - 1)) = k / t := by
  rw [transformed k m hx ht, (zero m ht).mpr h, Real.rpow_zero, mul_one]

theorem linearBody (k m : Real) (hx : 0 < x) (ht : Ne t 0) (h : t = (m + 1) / 2) :
    k * x ^ m / (t * x ^ (t - 1)) = (k / t) * x ^ t := by
  rw [transformed k m hx ht, (one m ht).mpr h, Real.rpow_one]

theorem control : Not (exponent (7/3) (5/3) = 0) := by
  fail_if_success
    have : exponent (7/3) (5/3) = 0 := by norm_num [exponent]
  norm_num [exponent]

#print axioms zero
#print axioms one
#print axioms distinct
#print axioms reciprocal
#print axioms inverse
#print axioms derivative
#print axioms transformed
#print axioms valid
#print axioms constantBody
#print axioms linearBody
#print axioms control
end
end PowerGuide
