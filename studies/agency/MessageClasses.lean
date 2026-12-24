import Dispatch
import Messages

set_option autoImplicit false
namespace MessageClasses
open Finset

variable {n m q : Nat} (code : Fin n -> Fin m)

/-- One injective plan per message, with all seats eligible.
    The dispatcher cannot distinguish failures with the same code. -/
def dispatch (q : Nat) : Prop :=
  exists plan : Fin m -> Fin (n-q) -> Fin n,
    (forall i, Function.Injective (plan i)) /\
    forall lost a, Ne (plan (code lost) a) lost

theorem dispatch_iff (hq : q <= n) :
    dispatch code q <-> forall i, Fintype.card {x // code x = i} <= q := by
  have size (i : Fin m) :
      Fintype.card (Fin (n-q)) <= Fintype.card {x // Not (code x = i)} <->
        Fintype.card {x // code x = i} <= q := by
    rw [Fintype.card_subtype_compl (fun x => code x = i), Fintype.card_fin, Fintype.card_fin]
    have h := Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun x => code x = i))
    rw [Fintype.card_fin] at h
    omega
  constructor
  . intro h
    cases h; rename_i plan ok
    intro i
    apply (size i).mp
    have avoid (a : Fin (n-q)) : Not (code (plan i a) = i) := by
      intro same
      have miss := ok.2 (plan i a) a
      rw [same] at miss
      exact miss rfl
    exact Fintype.card_le_of_injective (fun a => Subtype.mk (plan i a) (avoid a))
      (fun _ _ e => ok.1 i (congrArg Subtype.val e))
  intro bound
  let put (i : Fin m) := Classical.choice (Function.Embedding.nonempty_of_card_le
    ((size i).mpr (bound i)))
  refine Exists.intro (fun i a => (put i a).val) (And.intro ?_ ?_)
  . exact fun i _ _ e => (put i).injective (Subtype.ext e)
  exact fun lost a e => (put (code lost) a).property (congrArg code e)

/-- The complete hypergraph has every ordered list of q+1 distinct seats.
    The same code, not merely an alphabet of the same size, is used here. -/
theorem coloring_iff (q : Nat) :
    (forall i, Fintype.card {x // code x = i} <= q) <->
    Messages.soluble (fun _ : Messages.Row (Fin n) q => q)
      (Messages.record (Fin n) q) code := by
  rw [Messages.hypergraph]
  constructor
  . intro bound row i
    by_contra! same
    let put (j : Fin (q+1)) : {x // code x = i} := Subtype.mk (row j) (same j)
    have inj : Function.Injective put := fun _ _ e => row.injective (congrArg Subtype.val e)
    have no := (Fintype.card_le_of_injective put inj).trans (bound i)
    simp at no
  intro cut i
  by_contra! big
  have le : Fintype.card (Fin (q+1)) <= Fintype.card {x // code x = i} := by
    rw [Fintype.card_fin]
    exact big
  cases Function.Embedding.nonempty_of_card_le le; rename_i put
  let row : Messages.Row (Fin n) q :=
    { toFun := fun j => (put j).val
      inj' := fun _ _ e => put.injective (Subtype.ext e) }
  cases cut row i; rename_i j hj
  exact hj (put j).property

theorem bridge (hq : q <= n) :
    dispatch code q <-> Messages.soluble (fun _ : Messages.Row (Fin n) q => q)
      (Messages.record (Fin n) q) code :=
  (dispatch_iff code hq).trans (coloring_iff code q)

/-- Forgetting the decoder gives the public reserve of Dispatch, including
    the empty loss. The positive slack guarantees a seat to name in that case. -/
theorem reserve (pos : 0 < q) (hq : q <= n) (h : dispatch code q) :
    Dispatch.oneLoss (fun _ : Fin (n-q) => (univ : Finset (Fin n))) m := by
  cases h; rename_i plan ok
  refine Exists.intro plan (And.intro ok.1 (And.intro (fun _ _ => mem_univ _) ?_))
  intro lost small
  by_cases someLoss : lost.Nonempty
  . cases card_eq_one.mp (Nat.le_antisymm small (card_pos.mpr someLoss)); rename_i seat eq
    subst lost
    exact Exists.intro (code seat) (fun a mem => ok.2 seat a (mem_singleton.mp mem))
  rw [not_nonempty_iff_eq_empty.mp someLoss]
  exact Exists.intro (code (Fin.mk 0 (by omega))) (fun _ => notMem_empty _)

#print axioms dispatch_iff
#print axioms coloring_iff
#print axioms bridge
#print axioms reserve
end MessageClasses
