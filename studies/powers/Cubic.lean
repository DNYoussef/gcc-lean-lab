import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Cubic
noncomputable section
variable {s y : Real}

-- Time has already been changed to leave dy/dv = c*y^n.
def degree (n s : Real) := 1 + (n - 1) / s

theorem stateSlope (n c : Real) (hy : 0 < y) (hs : Ne s 0) :
    s * y ^ (s-1) * (c * y ^ n) = s*c * (y ^ s) ^ degree n s := by
  have eq : s * degree n s = s - 1 + n := by
    unfold degree
    field_simp
    ring
  rw [<- Real.rpow_mul hy.le, eq, Real.rpow_add hy]
  ring

-- Each differentiation advances the power by p-1 and multiplies by q.
theorem flowDerivative {u : Real -> Real} {x p : Real}
    (h : HasDerivAt u ((u x) ^ p) x) (hu : 0 < u x) (q : Real) :
    HasDerivAt (fun z => (u z) ^ q) (q * (u x) ^ (q-1+p)) x := by
  rw [Real.rpow_add hu, <- mul_assoc]
  exact (Real.hasDerivAt_rpow_const (p := q) (Or.inl hu.ne')).comp x h

-- The normalized flow starts at one and its initial derivative is one.
-- Exact coefficients follow by differentiating the power law repeatedly.
def exact3 (p : Real) := p * (2*p-1) / 6
def exact4 (p : Real) := p * (2*p-1) * (3*p-2) / 24
def step3 (p : Real) := p * (p-1) / 8
def step4 (p : Real) := p * (p-1) * (p-2) / 48

theorem third (p : Real) : exact3 p - step3 p = p * (5*p-1) / 24 := by
  unfold exact3 step3
  ring

theorem fourth (p : Real) : exact4 p - step4 p = p * (11*p^2-11*p+2) / 48 := by
  unfold exact4 step4
  ring

theorem roots (p : Real) : exact3 p = step3 p <-> p = 0 \/ p = 1/5 := by
  rw [<- sub_eq_zero, third, div_eq_zero_iff, mul_eq_zero]
  norm_num
  constructor
  { intro h
    rcases h with h | h
    { exact Or.inl h }
    exact Or.inr (by linarith) }
  intro h
  rcases h with h | h <;> simp [h]

-- Substitution into (1+z)^r for z = t + a*t^2 + b*t^3 + d*t^4.
def back3 (r a b : Real) := r*b + r*(r-1)*a + r*(r-1)*(r-2)/6
def back4 (r a b d : Real) :=
  r*d + r*(r-1)*(2*b+a^2)/2 + r*(r-1)*(r-2)*a/2 + r*(r-1)*(r-2)*(r-3)/24

-- Physical relative error in powers of the relative physical step.
def physical3 (n s : Real) :=
  let p := degree n s
  s^3 * (back3 (1/s) (p/2) (exact3 p) - back3 (1/s) (p/2) (step3 p))

theorem decode (n : Real) (hs : Ne s 0) :
    physical3 n s = (s+n-1)*(4*s+5*n-5)/24 := by
  unfold physical3 back3 exact3 step3 degree
  dsimp
  field_simp
  ring

theorem choices (n : Real) (hs : Ne s 0) :
    physical3 n s = 0 <-> s = 1-n \/ s = 5*(1-n)/4 := by
  rw [decode n hs, div_eq_zero_iff, mul_eq_zero]
  norm_num
  constructor <;> intro h <;> rcases h with h | h
  { exact Or.inl (by linarith) }
  { exact Or.inr (by linarith) }
  { exact Or.inl (by linarith) }
  exact Or.inr (by linarith)

theorem exceptional (hs : Ne s 0) :
    s^4 * (back4 (1/s) (1/10) (exact3 (1/5)) (exact4 (1/5)) -
      back4 (1/s) (1/10) (step3 (1/5)) (step4 (1/5))) = s^3 / 1000 := by
  unfold back4 exact3 exact4 step3 step4
  field_simp
  ring

theorem nonconstantRoot (n : Real) (hn : Ne n 1) :
    degree n (5*(1-n)/4) = 1/5 := by
  have nz : Ne (1-n) 0 := sub_ne_zero.mpr (Ne.symm hn)
  unfold degree
  field_simp
  ring

theorem unitPower (hs : Ne s 0) : Ne (physical3 1 s) 0 := by
  rw [Ne, choices 1 hs]
  simpa using hs

theorem notExactFourth : Ne (exact4 (1/5)) (step4 (1/5)) := by
  norm_num [exact4, step4]

theorem d08 : degree (2/3) (5/12) = 1/5 /\ physical3 (2/3) (5/12) = 0 := by
  rw [decode _ (by norm_num)]
  norm_num [degree]

#print axioms flowDerivative
#print axioms nonconstantRoot
#print axioms unitPower
#print axioms notExactFourth
#print axioms stateSlope
#print axioms third
#print axioms fourth
#print axioms roots
#print axioms decode
#print axioms choices
#print axioms exceptional
#print axioms d08
end
end Cubic
