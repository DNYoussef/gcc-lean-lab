import HiddenPath

/- Deterministic, fixed finite query budget. No common slope bound on paths.
   Each record contains the query, value and ordinary derivative, newest first. -/
namespace GK.Meta.History

abbrev Transcript := List (Prod Real (Prod Real Real))

def run (ask : Transcript -> Real) (reply : Real -> Prod Real Real) : Nat -> Transcript
  | 0 => []
  | n+1 =>
    let past := run ask reply n
    let x := ask past
    (x, reply x) :: past

noncomputable def response (f : Real -> Real) (x : Real) := (f x, deriv f x)

variable (ask : Transcript -> Real) (n : Nat)

private theorem replay (reply : Real -> Prod Real Real)
    (same : forall row, Membership.mem (run ask (fun _ => (0,0)) n) row ->
      reply row.1 = (0,0)) :
    run ask reply n = run ask (fun _ => (0,0)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run] at same
    have past := ih (fun row h => same row (List.mem_cons_of_mem _ h))
    have now := same _ (List.mem_cons_self)
    simp only [run, past, now]

variable (v : Weight) {a b : Real} (hab : a < b)
    (hv : exists x, Membership.mem (Set.Icc a b) x /\ Ne (v x) (v a))

include hab hv

/-- Only the queries on the zero-reply branch need to be hidden. -/
theorem prescribed (T : Real) :
    exists f : Real -> Real, SmoothOn f Set.univ /\ change v f a b = T /\
      run ask (response f) n = run ask (fun _ => (0,0)) n := by
  classical
  let S := ((run ask (fun _ => (0,0)) n).map Prod.fst).toFinset
  cases hidden_path v hab hv S T
  rename_i f h
  refine Exists.intro f (And.intro h.1 (And.intro h.2.2 (replay ask n _ ?_)))
  intro row mem
  have hit : Membership.mem S row.1 :=
    List.mem_toFinset.mpr (List.mem_map.mpr (Exists.intro row (And.intro mem rfl)))
  have zero := h.2.1 row.1 (Or.inr (Or.inr hit))
  exact Prod.ext zero.1 zero.2

theorem indistinguishable (T U : Real) :
    exists f g : Real -> Real, SmoothOn f Set.univ /\ SmoothOn g Set.univ /\
      change v f a b = T /\ change v g a b = U /\
      run ask (response f) n = run ask (response g) n := by
  cases prescribed ask n v hab hv T
  rename_i f hf
  cases prescribed ask n v hab hv U
  rename_i g hg
  exact Exists.intro f (Exists.intro g (And.intro hf.1 (And.intro hg.1
    (And.intro hf.2.1 (And.intro hg.2.1 (hf.2.2.trans hg.2.2.symm))))))

theorem unbounded_error (estimate : Transcript -> Real) (B : Real) :
    exists f : Real -> Real, SmoothOn f Set.univ /\
      B < abs (change v f a b - estimate (run ask (response f) n)) := by
  cases prescribed ask n v hab hv (estimate (run ask (fun _ => (0,0)) n) + B + 1)
  rename_i f h
  refine Exists.intro f (And.intro h.1 ?_)
  rw [h.2.1, h.2.2]
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith

#print axioms prescribed
#print axioms indistinguishable
#print axioms unbounded_error
end GK.Meta.History
