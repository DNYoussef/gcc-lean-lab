import Midpoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open AffineMidpoint
namespace SquareState
noncomputable section
variable {k a b y x : Real}

-- Chain rule at any positive state. No solution formula is assumed.
theorem transform {f : Real -> Real} (pos : 0 < f x)
    (ode : HasDerivAt f (k * x / f x) x) :
    HasDerivAt (fun t => f t ^ 2) (2 * k * x) x := by
  convert ode.fun_pow 2 using 1
  norm_num
  field_simp [pos.ne']

theorem recover (hy : 0 < y) : Real.sqrt (y ^ 2) = y :=
  Real.sqrt_sq hy.le

def state (k a y t : Real) := y ^ 2 + k * (t ^ 2 - a ^ 2)
def solution (k a y t : Real) := Real.sqrt (state k a y t)

theorem positive (hk : 0 <= k) (ha : 0 <= a) (hy : 0 < y) (hx : a <= x) :
    0 < state k a y x :=
  add_pos_of_pos_of_nonneg (pow_pos hy 2)
    (mul_nonneg hk (sub_nonneg.mpr (by simpa only [sq] using mul_self_le_mul_self ha hx)))

theorem initial (k a : Real) (hy : 0 < y) : solution k a y a = y := by
  simp [solution, state, recover hy]

theorem solves (hk : 0 <= k) (ha : 0 <= a) (hy : 0 < y) (hx : a <= x) :
    And (0 < solution k a y x)
      (HasDerivAt (solution k a y) (k * x / solution k a y x) x) := by
  have hp := positive hk ha hy hx
  have d : HasDerivAt (state k a y) (2 * k * x) x := by
    unfold state
    have d1 := (hasDerivAt_pow 2 x).sub (hasDerivAt_const x (a ^ 2))
    convert (hasDerivAt_const x (y ^ 2)).add (d1.const_mul k) using 1
    norm_num
    ring
  refine And.intro (Real.sqrt_pos.mpr hp) ?_
  unfold solution
  convert d.sqrt hp.ne' using 1
  ring

theorem decode (hk : 0 <= k) (ha : 0 <= a) (hy : 0 < y) (hx : a <= x) :
    solution k a y x ^ 2 = state k a y x :=
  Real.sq_sqrt (positive hk ha hy hx).le

theorem stage {u h : Real} (hu : 0 < u) (hh : 0 <= h) (hk : 0 <= k) (hx : 0 <= x) :
    And (0 < u + h / 2 * (2 * k * x))
        (0 < u + h * (2 * k * (x + h / 2))) := by
  constructor <;> positivity

def run (k y : Real) (nodes : Nat -> Real) (n : Nat) :=
  y ^ 2 + Finset.sum (Finset.range n)
    (fun i => step (fun t => 2 * k * t + 0) (nodes i) (nodes (i + 1)))

theorem exactState (k y : Real) (nodes : Nat -> Real) (n : Nat) :
    run k y nodes n = state k (nodes 0) y (nodes n) := by
  unfold run
  rw [affine_sum]
  unfold primitive state
  ring

def grid (i : Nat) : Real := 3 / 5 + i / 10

theorem p017 (t : Real) (ht : 3 / 5 <= t) :
    And (0 < solution (3/20) (3/5) (3/4) t)
      (HasDerivAt (solution (3/20) (3/5) (3/4))
        ((3/20) * t / solution (3/20) (3/5) (3/4) t) t) :=
  solves (by norm_num) (by norm_num) (by norm_num) ht

theorem fourSteps :
    And (run (3/20) (3/4) grid 4 = 1317/2000)
      (Real.sqrt (run (3/20) (3/4) grid 4) = solution (3/20) (3/5) (3/4) 1) := by
  rw [exactState]
  norm_num [grid, state, solution]

theorem rejectAltered : Not (run (3/20) (3/4) grid 4 = 1318/2000) := by
  fail_if_success
    have : run (3/20) (3/4) grid 4 = 1318/2000 := by
      rw [exactState]
      norm_num [grid, state]
  rw [fourSteps.1]
  norm_num

#print axioms stage
#print axioms decode
#print axioms rejectAltered
#print axioms transform
#print axioms recover
#print axioms initial
#print axioms solves
#print axioms exactState
#print axioms p017
#print axioms fourSteps
end
end SquareState
