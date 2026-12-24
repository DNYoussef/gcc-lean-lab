import Equalize

open Tradeoffs Equalize
namespace Witness
variable {A C : Type} [LE C] [LT C] [Std.IsLinearOrder C] [Std.LawfulOrderLT C]
variable [DecidableLE C] {legal kept : A -> Prop} {raw : A -> Scores C}
variable {w y : A} {z cap : C}

-- Neither the decision nor its certificate needs the excluded error.
def cheaper (raw : A -> Scores C) (w y : A) :=
  raw w 0 <= raw y 0 /\ raw w 2 <= raw y 2 /\
    (raw w 0 < raw y 0 \/ raw w 2 < raw y 2)

theorem dominance (hz : z <= cap) (ok : raw w 1 <= cap) (cut : cheaper raw w y) :
    Dominates (score z cap raw w) (score z cap raw y) := by
  have le := (joint (legal := fun t => t = y) hz ok).mpr
    (fun t ht => by rw [ht]; exact And.intro cut.1 cut.2.1)
  refine And.intro (le y rfl) ?_
  cases cut.2.2 with
  | inl h => exact Exists.intro 0 (by simpa [score] using h)
  | inr h => exact Exists.intro 2 (by simpa [score] using h)

theorem batch (hz : z <= cap) (ok : raw w 1 <= cap) (retain : kept w)
    (sub : forall y, kept y -> legal y)
    (cut : forall y, legal y -> Not (kept y) -> cheaper raw w y) :
    SafePruning legal (score z cap raw) kept := by
  refine { subset := sub, witness := ?_ }
  intro y hy out
  exact Exists.intro w (And.intro retain (dominance hz ok (cut y hy out)))

-- The full set of identities, not just its image in score space.
omit [DecidableLE C] in
theorem front {cost : A -> Scores C} (safe : SafePruning legal cost kept) (x : A) :
    Pareto kept cost x <-> Pareto legal cost x := by
  refine Iff.intro (liftPareto legal cost kept safe) ?_
  intro good
  refine And.intro ?_ (fun y hy => good.2 y (safe.subset y hy))
  apply Classical.byContradiction
  intro out
  exact (safe.witness x good.1 out).elim fun t h => good.2 t (safe.subset t h.1) h.2

omit [DecidableLE C] in
theorem strict {cost : A -> Scores C} (safe : SafePruning legal cost kept) (x : A) :
    Strong kept cost x <-> Strong legal cost x := by
  refine Iff.intro (liftStrong legal cost kept safe) ?_
  intro good
  have p := ((criterion legal cost x).mp good).1
  exact And.intro ((front safe x).mpr p).1 (fun y hy => good.2 y (safe.subset y hy))

theorem preserved (hz : z <= cap) (ok : raw w 1 <= cap) (retain : kept w)
    (sub : forall y, kept y -> legal y)
    (cut : forall y, legal y -> Not (kept y) -> cheaper raw w y) (x : A) :
    (Pareto kept (score z cap raw) x <-> Pareto legal (score z cap raw) x) /\
    (Strong kept (score z cap raw) x <-> Strong legal (score z cap raw) x) := by
  have safe := batch hz ok retain sub cut
  exact And.intro (front safe x) (strict safe x)

theorem rawFailure :
    cheaper trade 0 1 /\ Pareto (bounded 2) trade 1 /\
      Not (Pareto (bounded 2) (score 0 1 trade) 1) := by
  have h : cheaper trade 0 1 := by unfold cheaper; decide
  refine And.intro h (And.intro (((criterion _ _ _).mp (twoStrong 1)).1) ?_)
  intro p
  exact p.2 0 trivial (dominance (by decide) (by decide) h)

theorem tiedFront : forall x, Pareto (bounded 2) (score 0 1 tied) x := by
  intro x
  refine And.intro trivial ?_
  intro y _ h
  exact noLoss.mpr (fun _ => Std.le_refl _) h.2

end Witness

#print axioms Witness.dominance
#print axioms Witness.batch
#print axioms Witness.front
#print axioms Witness.strict
#print axioms Witness.preserved
#print axioms Witness.rawFailure
#print axioms Witness.tiedFront
