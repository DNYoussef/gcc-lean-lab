import RigidityTransfer
import Mathlib.Data.Real.Sqrt

namespace RigidityTransfer
open Synergetics.Rigidity
open CrossMath.Rigidity (lengthSq)
noncomputable section

/-- In three dimensions the transverse displacement may turn through a circle. -/
theorem interval_iff {t : Real} (ht : 0 <= t) (v : Real) :
    (Exists fun q : Pose 4 3 => And (squareLength q midpointBars = readings t)
      (lengthSq q 1 3 = v)) <-> And (2+t^2-2*t <= v) (v <= 2+t^2+2*t) := by
  constructor
  . intro witness
    refine witness.elim fun q h => ?_
    have bound := sharp q ht h.1
    rw [h.1, h.2, abs_le] at bound
    change And (-(2*t) <= 1+t^2+1-v) (1+t^2+1-v <= 2*t) at bound
    constructor <;> linarith
  intro h
  let y := (2 + t^2 - v) / 2
  have hy : 0 <= t^2 - y^2 := by
    have a : 0 <= t-y := by unfold y; linarith
    have b : 0 <= t+y := by unfold y; linarith
    linarith only [mul_nonneg a b]
  let z := Real.sqrt (t^2 - y^2)
  have hz : z^2 = t^2 - y^2 := Real.sq_sqrt hy
  let q : Pose 4 3 := ![![0,0,0], ![1,y,z], ![2,0,0], ![0,1,0]]
  refine Exists.intro q (And.intro ?_ ?_)
  . funext j
    fin_cases j <;> norm_num [squareLength, q, midpointBars, readings, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> linarith only [hz]
  norm_num [lengthSq, q, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.cons_val_three]
  rw [hz]
  unfold y
  ring

private def inner2 (a b : Fin 2 -> Real) := a 0 * b 0 + a 1 * b 1

private theorem gram (a b x : Fin 2 -> Real) :
    inner2 a a * inner2 b b * inner2 x x + 2 * inner2 a b * inner2 b x * inner2 a x =
    inner2 a a * (inner2 b x)^2 + inner2 b b * (inner2 a x)^2 + inner2 x x * (inner2 a b)^2 := by
  unfold inner2
  ring

/-- Signed projection onto the unit direction from site 0 to site 3.
    That direction is perpendicular to the measured base from 0 to 2. -/
def height (q : Pose 4 2) := inner2 (q 3 - q 0) (q 1 - q 0)

private theorem planar_height {t : Real} (q : Pose 4 2)
    (h : squareLength q midpointBars = readings t) :
    And ((height q)^2 = t^2) (lengthSq q 1 3 = 2 + t^2 - 2*height q) := by
  have r : lengthSq q 1 0 = 1 + t^2 := congrFun h 0
  have s : lengthSq q 2 1 = 1 + t^2 := congrFun h 1
  have u : lengthSq q 2 0 = 4 := congrFun h 2
  have w : lengthSq q 3 0 = 1 := congrFun h 3
  have z : lengthSq q 2 3 = 5 := congrFun h 4
  let a := q 2 - q 0
  let b := q 3 - q 0
  let x := q 1 - q 0
  simp only [lengthSq, Fin.sum_univ_two] at r s u w z
  have aa : inner2 a a = 4 := by simp only [inner2, a, Pi.sub_apply]; linarith only [u]
  have bb : inner2 b b = 1 := by simp only [inner2, b, Pi.sub_apply]; linarith only [w]
  have xx : inner2 x x = 1 + t^2 := by simp only [inner2, x, Pi.sub_apply]; linarith only [r]
  have ab : inner2 a b = 0 := by
    simp only [inner2, a, b, Pi.sub_apply]
    linarith only [u, w, z]
  have ax : inner2 a x = 2 := by
    simp only [inner2, a, x, Pi.sub_apply]
    linarith only [u, r, s]
  constructor
  . have e := gram a b x
    rw [aa, bb, xx, ab, ax] at e
    change (inner2 b x)^2 = _
    linarith only [e]
  . simp only [lengthSq, Fin.sum_univ_two, height, inner2, Pi.sub_apply]
    linarith only [r, w]

theorem planar_iff {t : Real} (ht : 0 <= t) (v : Real) :
    (Exists fun q : Pose 4 2 => And (squareLength q midpointBars = readings t)
      (lengthSq q 1 3 = v)) <-> Or (v = 2+t^2-2*t) (v = 2+t^2+2*t) := by
  constructor
  . intro witness
    refine witness.elim fun q h => ?_
    have e := planar_height q h.1
    have a := Real.sqrt_sq ht
    rw [<- e.1, Real.sqrt_sq_eq_abs] at a
    rcases le_total 0 (height q) with hp | hn
    . rw [abs_of_nonneg hp] at a
      exact Or.inl (by linarith only [h.2, e.2, a])
    . rw [abs_of_nonpos hn] at a
      exact Or.inr (by linarith only [h.2, e.2, a])
  intro h
  rcases h with lo | hi
  . exact Exists.intro (moved t) (And.intro (measured t) ((missing t).trans lo.symm))
  . refine Exists.intro (moved (-t)) (And.intro ?_ ?_)
    . rw [measured]
      simp only [readings, neg_sq]
    . rw [missing, hi]
      ring

/-- A single sign bit supplements the measured lengths. -/
def decode (r : Fin 5 -> Real) (above : Bool) : Real :=
  r 0 + 1 - 2 * (if above then Real.sqrt (r 0 - 1) else -Real.sqrt (r 0 - 1))

theorem one_bit {t : Real} (q : Pose 4 2) (h : squareLength q midpointBars = readings t) :
    decode (squareLength q midpointBars) (decide (0 <= height q)) = lengthSq q 1 3 := by
  have e := planar_height q h
  rw [decode, h, e.2]
  change 1 + t^2 + 1 - 2 * (if decide (0 <= height q) then Real.sqrt (1+t^2-1)
    else -Real.sqrt (1+t^2-1)) = _
  rw [show 1+t^2-1 = (height q)^2 by linarith only [e.1], Real.sqrt_sq_eq_abs]
  by_cases hp : 0 <= height q
  . simp [hp, abs_of_nonneg hp]
    ring
  . simp [hp, abs_of_neg (lt_of_not_ge hp)]
    ring

#print axioms interval_iff
#print axioms planar_iff
#print axioms one_bit

end
end RigidityTransfer

