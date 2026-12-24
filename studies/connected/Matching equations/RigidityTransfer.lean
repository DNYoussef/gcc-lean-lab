import CrossMath.Rigidity
import Synergetics.RigidityStress

/- Five measured squared lengths, one missing squared length (sites 1 and 3).
   The original stress certificate applies at the reference reading. -/
namespace RigidityTransfer
open Synergetics.Rigidity
open CrossMath.Rigidity (lengthSq rate length_expansion)
noncomputable section

theorem exact_at_reference {d : Nat} (q : Pose 4 d)
    (h : squareLength q midpointBars = squareLength midpointSites midpointBars) :
    lengthSq q 1 3 = 2 := by
  have e : lengthSq q 1 3 = lengthSq midpointSites 1 3 := midpoint_universal d q h 1 3
  rw [e]
  norm_num [lengthSq, midpointSites, Fin.sum_univ_two, Matrix.cons_val_three]

def shift : Pose 4 2 := ![![0,0], ![0,1], ![0,0], ![0,0]]

def moved (t : Real) : Pose 4 2 := midpointSites + HSMul.hSMul t shift

def readings (t : Real) : Fin 5 -> Real := ![1+t^2, 1+t^2, 4, 1, 5]

theorem measured (t : Real) : squareLength (moved t) midpointBars = readings t := by
  funext j
  change lengthSq (midpointSites + HSMul.hSMul t shift)
    (midpointBars j).1 (midpointBars j).2 = _
  rw [length_expansion]
  fin_cases j <;> norm_num [readings, midpointBars, lengthSq, rate, midpointSites, shift,
    Fin.sum_univ_two, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

theorem missing (t : Real) : lengthSq (moved t) 1 3 = 2 + t^2 - 2*t := by
  unfold moved
  rw [length_expansion]
  norm_num [lengthSq, rate, midpointSites, shift, Fin.sum_univ_two, Matrix.cons_val_three]
  ring

/-- The two signs of a normal displacement give the same input to every estimator. -/
theorem worst_case (estimate : (Fin 5 -> Real) -> Real) (t : Real) :
    Exists fun p : Pose 4 2 => And (squareLength p midpointBars = readings t)
      (2*t <= abs (estimate (squareLength p midpointBars) - lengthSq p 1 3)) := by
  have neg : squareLength (moved (-t)) midpointBars = readings t := by
    rw [measured]
    simp only [readings, neg_sq]
  by_cases h : 2 + t^2 <= estimate (readings t)
  . refine Exists.intro (moved t) (And.intro (measured t) ?_)
    rw [measured, missing]
    exact le_trans (by linarith) (le_abs_self _)
  . refine Exists.intro (moved (-t)) (And.intro neg ?_)
    rw [neg, missing]
    exact le_trans (by linarith) (neg_le_abs _)

/-- A square in each coordinate bounds the missing distance in every dimension. -/
private theorem energy {d : Nat} (q : Pose 4 d) (s : Real) :
    0 <= 2*lengthSq q 1 0 + 2*lengthSq q 2 1 - lengthSq q 2 0 + 4*s^2*lengthSq q 3 0 +
      2*s*(2*lengthSq q 1 0 + lengthSq q 3 0 - 2*lengthSq q 1 3 - lengthSq q 2 0 +
        lengthSq q 2 3) := by
  simp only [lengthSq, Finset.mul_sum, <- Finset.sum_sub_distrib, <- Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  linarith only [sq_nonneg (2*q 1 i - q 0 i - q 2 i + 2*s*(q 3 i - q 0 i))]

/-- The first reading plus one attains the worst-case bound. The guarantee
    concerns this exact family of reports, not arbitrary measurement noise. -/
theorem sharp {d : Nat} (q : Pose 4 d) {t : Real} (ht : 0 <= t)
    (h : squareLength q midpointBars = readings t) :
    abs (squareLength q midpointBars 0 + 1 - lengthSq q 1 3) <= 2*t := by
  rw [h]
  change abs (1 + t^2 + 1 - lengthSq q 1 3) <= _
  rcases ht.eq_or_lt with e | pos
  . subst t
    have e0 : moved 0 = midpointSites := by simp [moved]
    rw [exact_at_reference q (h.trans ((measured 0).symm.trans
      (congrArg (fun p => squareLength p midpointBars) e0)))]
    norm_num
  have a : lengthSq q 1 0 = 1 + t^2 := congrFun h 0
  have b : lengthSq q 2 1 = 1 + t^2 := congrFun h 1
  have c : lengthSq q 2 0 = 4 := congrFun h 2
  have e : lengthSq q 3 0 = 1 := congrFun h 3
  have f : lengthSq q 2 3 = 5 := congrFun h 4
  have bound (s : Real) := energy q s
  simp only [a, b, c, e, f] at bound
  apply abs_le.mpr
  constructor
  . apply le_of_mul_le_mul_left _ pos
    linarith only [bound t]
  . apply le_of_mul_le_mul_left _ pos
    linarith only [bound (-t)]

#print axioms exact_at_reference
#print axioms measured
#print axioms missing
#print axioms worst_case
#print axioms sharp
end
end RigidityTransfer

