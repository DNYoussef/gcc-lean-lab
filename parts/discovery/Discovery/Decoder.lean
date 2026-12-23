import Discovery.Majority
import Discovery.Snapshots
import Mathlib.Tactic.Linarith

/- Real-valued model of experiments/snapshot-ring/sim.py, bit and decode.
   The lists contain the two channels of a single state. Bounds on missing
   and out-of-band readings are per channel. No floating-point claim. -/
namespace Discovery.Ring
open State

noncomputable section

def readBit (threshold : Real) (x : Option Real) : Option Bool :=
  x.map fun y => decide (threshold < y)

def lookupState : Option Bool -> Option Bool -> Option State
  | some true, some true => some A
  | some false, some false => some B
  | some true, some false => some C
  | _, _ => none

def intended : State -> Bool -> Bool
  | A, _ => true
  | B, _ => false
  | C, w => !w

def outlier (ideal noise : Real) : Option Real -> Bool
  | none => false
  | some y => decide (noise < abs (y - ideal))

private theorem clean_read (u g p noise y : Real) (i : State) (w : Bool)
    (hg : 0 < g) (hp : g <= p) (hn : 0 <= noise)
    (gap : 2 * noise < g * amplitude u)
    (clean : abs (y - p * snapshot u i w) <= noise) :
    readBit (g * amplitude u / 2) (some y) = some (intended i w) := by
  have ha : 0 < amplitude u := pos_of_mul_pos_right (by linarith : 0 < g * amplitude u) hg.le
  have h := mul_le_mul_of_nonneg_right hp ha.le
  rw [snapshot_eq, abs_le] at clean
  cases i <;> cases w <;> simp [code] at clean <;>
    simp [readBit, intended] <;> linarith

private theorem channel (u g p noise : Real) (i : State) (w : Bool)
    (hg : 0 < g) (hp : g <= p) (hn : 0 <= noise)
    (gap : 2 * noise < g * amplitude u) (xs : List (Option Real))
    (budget : xs.countP Option.isNone +
      2 * xs.countP (outlier (p * snapshot u i w) noise) < xs.length) :
    majorityBit (xs.map (readBit (g * amplitude u / 2))) = some (intended i w) := by
  apply majorityBit_correct _ _ (xs.countP Option.isNone)
    (xs.countP (outlier (p * snapshot u i w) noise))
  case budget => simpa using budget
  case missing =>
    clear budget
    induction xs with
    | nil => simp
    | cons x xs ih => cases x <;> simp [readBit] at * <;> omega
  case wrong =>
    clear budget
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases x with
      | none => simpa [readBit, outlier, List.countP_cons] using ih
      | some y =>
        rw [List.map_cons, List.count_cons, List.countP_cons]
        by_cases hc : abs (y - p * snapshot u i w) <= noise
        next =>
          rw [clean_read u g p noise y i w hg hp hn gap hc]
          cases hbit : intended i w <;> simp [hbit] at ih <;>
            simp [outlier, not_lt.mpr hc] <;> omega
        next =>
          simp [outlier, lt_of_not_ge hc]
          split <;> omega

/-- Decode every pair of admissible channels at the common midpoint threshold. -/
theorem decode_snapshots (u g p noise : Real) (i : State) (xs : Bool -> List (Option Real))
    (hg : 0 < g) (hp : g <= p) (hn : 0 <= noise)
    (gap : 2 * noise < g * amplitude u)
    (budget : forall w, (xs w).countP Option.isNone +
      2 * (xs w).countP (outlier (p * snapshot u i w) noise) < (xs w).length) :
    lookupState (majorityBit ((xs false).map (readBit (g * amplitude u / 2))))
      (majorityBit ((xs true).map (readBit (g * amplitude u / 2)))) = some i := by
  have recover := fun w => channel u g p noise i w hg hp hn gap (xs w) (budget w)
  rw [recover false, recover true]
  cases i <;> rfl

-- Strict comparison matters even when the clean readings avoid the midpoint.
example (t : Real) : readBit t (some t) = some false := by simp [readBit]
example (a b : Real) : outlier a (abs (b - a)) (some b) = false := by simp [outlier]
example : lookupState (some false) (some true) = none := rfl
example (b : Option Bool) : lookupState none b = none := rfl
example (b : Option Bool) : lookupState b none = none := by
  cases b with
  | none => rfl
  | some v => cases v <;> rfl

end
end Discovery.Ring
