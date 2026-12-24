import Tradeoffs

-- Guide to the three files. All costs are minimized.
-- Tradeoffs: Strong means Pareto with no different choice tied on all costs.
-- Multiple winners can coexist. Dropping a tie can create a false winner.
-- Resolution: a unique effort minimum can pass with arbitrarily bad error.
-- A fixed error cap alone preserves comparison to excluded choices because
-- they lose on error. Strict interval gaps suffice even with dependent data.
-- Bounds: certify exclusions before observing their scores. For each excluded
-- choice use a retained witness, possibly different for each exclusion.
-- Compare its upper bounds to the excluded lower bounds. Strict improvement
-- somewhere preserves Strong via liftStrong. Weak comparison preserves Pareto.
-- Bounds must hold on the original scale. Rounded estimates need not bound it.
-- None of these results establishes empirical accuracy or frame identity.

namespace Tradeoffs
variable {A C : Type} [LE C] [LT C] [Std.IsLinearOrder C] [Std.LawfulOrderLT C]
variable {legal kept : A -> Prop} {lo hi cost : A -> Scores C}

-- For measured retained choices, take hi equal to the measurement.
structure ValidBounds (legal kept : A -> Prop) (lo hi cost : A -> Scores C) : Prop where
  subset : forall z, kept z -> legal z
  upper : forall z, kept z -> NoWorse (cost z) (hi z)
  lower : forall y, legal y -> Not (kept y) -> NoWorse (lo y) (cost y)

theorem strictBounds
    (cert : forall y, legal y -> Not (kept y) ->
      exists z, And (kept z) (Dominates (hi z) (lo y)))
    (valid : ValidBounds legal kept lo hi cost) : SafePruning legal cost kept := by
  refine { subset := valid.subset, witness := ?_ }
  intro y hy out
  apply (cert y hy out).elim
  intro z h
  have upper := valid.upper z h.1
  have lower := valid.lower y hy out
  refine Exists.intro z (And.intro h.1 (And.intro ?_ ?_))
  case refine_1 =>
    exact fun i => Std.le_trans (upper i) (Std.le_trans (h.2.1 i) (lower i))
  case refine_2 =>
    exact h.2.2.elim fun i lt => Exists.intro i
      (Std.lt_of_le_of_lt (upper i) (Std.lt_of_lt_of_le lt (lower i)))

theorem weakBounds
    (cert : forall y, legal y -> Not (kept y) ->
      exists z, And (kept z) (NoWorse (hi z) (lo y)))
    (valid : ValidBounds legal kept lo hi cost) {x : A}
    (p : Pareto kept cost x) : Pareto legal cost x := by
  refine And.intro (valid.subset x p.1) ?_
  intro y hy d
  by_cases k : kept y
  case pos => exact p.2 y k d
  apply (cert y hy k).elim
  intro z h
  have le : NoWorse (cost z) (cost y) := fun i =>
    Std.le_trans (valid.upper z h.1 i) (Std.le_trans (h.2 i) (valid.lower y hy k i))
  apply p.2 z h.1
  refine And.intro (fun i => Std.le_trans (le i) (d.1 i)) ?_
  exact d.2.elim fun i lt => Exists.intro i (Std.lt_of_le_of_lt (le i) lt)

-- Error in millionths. Reporting whole units hides a one-unit raw loss.
def raw (x : Fin 2) (i : Fin 3) : Nat :=
  if i = 0 then 4 + x.val else if i = 1 then 1 - x.val else 1

def reported (x : Fin 2) (i : Fin 3) : Nat :=
  if i = 1 then raw x i / 1000000 else raw x i

theorem rounding : And (Dominates (reported 0) (reported 1))
    (Strong (bounded 2) raw 1) := by
  simp [Strong, bounded, Dominates, NoWorse, Loses, reported, raw, Fin.forall_fin_succ, Fin.exists_fin_succ]

#print axioms strictBounds
#print axioms weakBounds
#print axioms rounding
end Tradeoffs
