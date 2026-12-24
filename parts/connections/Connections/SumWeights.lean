import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Four fixed rows and their four refitted versions. The primary maximum stays unweighted throughout. -/
namespace Connections.SumWeights

structure Row where
  errorScore : Nat
  workScore : Nat
  sizeScore : Nat
  operations : Nat

def peak (r : Row) : Nat :=
  max r.errorScore (max r.workScore r.sizeScore)

def total (r : Row) (e w s : Real) : Real :=
  r.errorScore * e + r.workScore * w + r.sizeScore * s

/-- The first two comparisons, allowing a tie on both. -/
def competitive (a b : Row) (e w s : Real) : Prop :=
  peak a < peak b \/ (peak a = peak b /\ total a e w s <= total b e w s)

/-- Strict preference through the raw work comparison.
Each pair here has different operation counts, so later criteria cannot intervene. -/
def ahead (a b : Row) (e w s : Real) : Prop :=
  peak a < peak b \/ (peak a = peak b /\
    (total a e w s < total b e w s \/
      (total a e w s = total b e w s /\ a.operations < b.operations)))

-- Group 1 of the first nine-group fit. Names end in the local key.
def r132_451 : Row :=
  { errorScore := 158472, workScore := 22027608, sizeScore := 22344552, operations := 139 }
def r132_450 : Row :=
  { errorScore := 11726849, workScore := 20759832, sizeScore := 22344552, operations := 105 }
def r084_450 : Row :=
  { errorScore := 17431920, workScore := 20442888, sizeScore := 21235248, operations := 84 }
def r084_451 : Row :=
  { errorScore := 158472, workScore := 20918300, sizeScore := 21235248, operations := 111 }

theorem tiedPeaks :
    peak r132_451 = 22344552 /\ peak r132_450 = 22344552 /\
    peak r084_450 = 21235248 /\ peak r084_451 = 21235248 := by
  decide

variable (e w s : Real)

/-- The more expensive R132 target loses equality on the sum. -/
theorem r132_iff :
    ahead r132_451 r132_450 e w s <-> 1267776 * w < 11568377 * e := by
  norm_num [ahead, peak, total, r132_451, r132_450, max_def]
  constructor <;> intro h <;> linarith only [h]

/-- The cheaper R084 target wins equality on the sum. -/
theorem r084_iff :
    ahead r084_450 r084_451 e w s <-> 17273448 * e <= 475412 * w := by
  norm_num [ahead, peak, total, r084_450, r084_451, max_def]
  constructor
  . rintro (h | h) <;> linarith only [h]
  . intro h
    exact lt_or_eq_of_le (by linarith only [h])

/-- Even the two relaxed requirements conflict for every positive work weight.
Error and size weights can be arbitrary real numbers. -/
theorem incompatible (hw : 0 < w) :
    Not (competitive r132_451 r132_450 e w s /\
         competitive r084_450 r084_451 e w s) := by
  intro h
  have a := h.1
  have b := h.2
  norm_num [competitive, peak, total, r132_451, r132_450, r084_450, r084_451, max_def] at a b
  linarith only [a, b, hw]

theorem noCommonRefinement (hw : 0 < w) :
    Not (ahead r132_451 r132_450 e w s /\ ahead r084_450 r084_451 e w s) := by
  rw [r132_iff, r084_iff]
  intro h
  have a := h.1
  have b := h.2
  linarith only [a, b, hw]

/-- With a separate choice of weights per question both comparisons can hold. -/
theorem separateWeights :
    ahead r132_451 r132_450 1 1 1 /\ ahead r084_450 r084_451 1 100 1 := by
  rw [r132_iff, r084_iff]
  norm_num

-- The same group after jointly refitting levels. Only these comparisons are certified here.
def new132_451 : Row :=
  { errorScore := 158472, workScore := 158313528, sizeScore := 158313528, operations := 139 }
def new132_450 : Row :=
  { errorScore := 12043872, workScore := 146586600, sizeScore := 158313528, operations := 105 }
def new084_450 : Row :=
  { errorScore := 57049920, workScore := 89695152, sizeScore := 147062016, operations := 84 }
def new084_451 : Row :=
  { errorScore := 158472, workScore := 146745072, sizeScore := 147062016, operations := 111 }

theorem refittedPairs :
    ahead new132_451 new132_450 1 1 1 /\ ahead new084_450 new084_451 1 1 1 := by
  norm_num [ahead, peak, total, new132_451, new132_450, new084_450, new084_451, max_def]

end Connections.SumWeights
