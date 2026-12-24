import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Strict funding thresholds when only deployed power enters a contest. -/
namespace Connections.Funding
noncomputable section

/-- The bidder's own power is already included in deployed power. -/
def weighted (bid swing deployed base spend : Real) :=
  bid * swing / (deployed + base + 4 * spend)

def cut (bid swing gap deployed base : Real) :=
  (bid * swing / gap - deployed - base) / 4

variable (bid swing gap deployed base spend : Real)

/-- The gap is the payoff from peace less the payoff after failure.
The swing is the payoff after success less the payoff after failure. -/
theorem strict (pos : 0 < gap) (den : 0 < deployed + base + 4*spend) :
    weighted bid swing deployed base spend < gap <->
      cut bid swing gap deployed base < spend := by
  unfold weighted cut
  have cross : forall a b c : Real, 0 < c -> (a / c < b <-> a < b*c) := by
    intro a b c hc
    field_simp
  rw [cross _ _ _ den, cross _ _ _ (by norm_num : (0:Real) < 4)]
  have h := cross (bid*swing) (4*spend + deployed + base) gap pos
  constructor
  . intro small
    have := h.mpr (by linarith)
    linarith
  . intro large
    have := h.mp (by linarith)
    linarith

/-- When outside power withdraws, the cut increases by a quarter of that power. -/
theorem shift (outside : Real) :
    cut bid swing gap deployed base - cut bid swing gap (deployed+outside) base =
      outside / 4 := by
  unfold cut
  ring

/-- Interval of spending where full resistance passes the strict test
while neutrality fails it, with all other inputs fixed. -/
theorem disagreement (outside : Real) (ho : 0 <= outside) (pos : 0 < gap)
    (den : 0 < deployed + base + 4*spend) :
    (weighted bid swing (deployed+outside) base spend < gap /\
      Not (weighted bid swing deployed base spend < gap)) <->
    (cut bid swing gap deployed base - outside / 4 < spend /\
      spend <= cut bid swing gap deployed base) := by
  rw [strict _ _ _ _ _ _ pos (by linarith), strict _ _ _ _ _ _ pos den, not_lt]
  have eq := shift bid swing gap deployed base outside
  rw [show cut bid swing gap (deployed+outside) base =
    cut bid swing gap deployed base - outside / 4 by linarith]

theorem exampleCuts :
    cut 8 46 18 14 4 = 11/18 /\ cut 8 46 18 8 4 = 19/9 := by
  norm_num [cut]

theorem exampleValues :
    weighted 8 46 14 4 1 < 18 /\
    weighted 8 46 8 4 1 = 23 /\
    weighted 8 46 8 4 2 = 92/5 /\
    weighted 8 46 8 4 3 = 46/3 /\
    weighted 8 46 8 4 (19/9) = 18 := by
  norm_num [weighted]

end
end Connections.Funding
