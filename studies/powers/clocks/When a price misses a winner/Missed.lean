import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Missed

inductive Frame where
  | fast
  | middle
  | small
open Frame

def cost : Frame -> Prod Nat Nat
  | fast => (49,17)
  | middle => (157,14)
  | small => (253,10)

theorem strict (j : Frame) (h : Ne j middle) :
    (cost middle).1 < (cost j).1 \/ (cost middle).2 < (cost j).2 := by
  cases j
  next => decide
  next => exact False.elim (h rfl)
  next => decide

noncomputable def total (p : Real) (j : Frame) : Real := (cost j).1 + p * (cost j).2

-- Any menu containing both rivals rules out the middle score.
theorem missed (p : Real) :
    total p fast < total p middle \/ total p small < total p middle := by
  norm_num [total, cost]
  by_cases h : p < 36
  next => left; linarith
  next => right; linarith
end Missed

#print axioms Missed.strict
#print axioms Missed.missed
