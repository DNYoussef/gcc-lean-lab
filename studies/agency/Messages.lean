import Revision

set_option autoImplicit false
noncomputable section
namespace Messages
open Revision Carse.Cooperation

-- Each edge is a list of sender records with at least one entry.
-- Both signers observe the edge name plus their own station on the edge.
-- The sender gets only the label of the current occurrence.
variable {E V M : Type} (last : E -> Nat)

abbrev Scene := Sigma (fun e => Fin (last e + 1))
def localView (i : Bool) (w : Scene last) := (w.1, views (last w.1) i w.2)
def accepts (w : Scene last) (b : Bool) := ends (last w.1) w.2 b

theorem pieces (U : Scene last -> Prop) :
    feasibleOn (localView last) (accepts last) U <->
      forall e, exists x, Not (U (Sigma.mk e x)) := by
  constructor
  . intro ok e
    apply (minimalPath (last e) (fun x => U (Sigma.mk e x))).mp
    cases ok; rename_i f h
    refine Exists.intro (fun x => f (Sigma.mk e x)) (And.intro ?_ ?_)
    . intro x hx
      exact h.1 _ hx
    . intro i
      cases h.2 i; rename_i g hg
      exact Exists.intro (fun s => g (e,s)) (fun x hx => hg _ hx)
  . intro cut
    have ok (e : E) :=
      (minimalPath (last e) (fun x => U (Sigma.mk e x))).mpr (cut e)
    choose f hf using ok
    refine Exists.intro (fun w => f w.1 w.2) (And.intro ?_ ?_)
    . intro w hw
      exact (hf w.1).1 w.2 hw
    . intro i
      choose g hg using fun e => (hf e).2 i
      exact Exists.intro (fun s => g s.1 s.2) (fun w hw => hg w.1 w.2 hw)

def soluble (label : Scene last -> V) (code : V -> M) :=
  exists f, Implementable (fun i w => (localView last i w, code (label w))) f /\
    forall w, accepts last w (f w)

-- With two or more entries per edge, every individual scene permits an
-- answer. For any edge sizes, success is exactly weak hypergraph coloring.
theorem hypergraph (label : Scene last -> V) (code : V -> M) :
    soluble last label code <-> forall e m, exists x,
      Not (code (label (Sigma.mk e x)) = m) := by
  unfold soluble
  rw [publicCode]
  constructor
  . intro ok e m
    have h := ok (fun w => code (label w) = m) (Exists.intro m (fun _ h => h))
    exact (pieces last _).mp h e
  . intro cut U same
    apply (pieces last U).mpr
    cases same; rename_i m hm
    intro e
    cases cut e m; rename_i x hx
    exact Exists.intro x (fun h => hx (hm _ h))

-- If the sender can see all of the world, one bit always suffices when
-- every world permits some action. No agreement problem remains.
theorem fullView {W I R : Type} (obs : I -> W -> R) (ok : W -> Bool -> Prop)
    (pointwise : forall w, exists b, ok w b) :
    exists code : W -> Bool, Implementable (fun i w => (obs i w, code w)) code /\
      forall w, ok w (code w) := by
  choose f hf using pointwise
  exact Exists.intro f (And.intro (fun _ => Exists.intro Prod.snd (fun _ => rfl)) hf)

abbrev Row (V : Type) (q : Nat) := Function.Embedding (Fin (q+1)) V
def record (V : Type) (q : Nat) (w : Scene (fun _ : Row V q => q)) := w.1 w.2

-- Every ordered list of q+1 distinct labels is a path. A code works
-- exactly when every color occurs on at most q labels.
theorem alphabet (V M : Type) [Fintype V] [Fintype M] (q : Nat) :
    (exists code : V -> M, soluble (fun _ : Row V q => q) (record V q) code) <->
      Fintype.card V <= Fintype.card M * q := by
  classical
  constructor
  . intro possible
    cases possible; rename_i code pass
    have boundary := (hypergraph _ _ _).mp pass
    have ub (m : M) : Fintype.card {v // code v = m} <= q := by
      by_contra! h
      have le : Fintype.card (Fin (q+1)) <= Fintype.card {v // code v = m} := by
        rw [Fintype.card_fin]
        exact h
      cases Function.Embedding.nonempty_of_card_le le; rename_i g
      let e : Row V q :=
        { toFun := fun i => (g i).1
          inj' := fun i j eq => g.injective (Subtype.ext eq) }
      cases boundary e m; rename_i i hi
      exact hi (g i).2
    have eq := Fintype.card_congr (Equiv.sigmaFiberEquiv code)
    rw [Fintype.card_sigma] at eq
    rw [<- eq]
    apply le_trans (Finset.sum_le_sum (fun m _ => ub m))
    simp
  . intro bound
    have le : Fintype.card V <= Fintype.card (Prod M (Fin q)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact bound
    cases Function.Embedding.nonempty_of_card_le le; rename_i put
    let code := fun v => (put v).1
    refine Exists.intro code ((hypergraph _ _ _).mpr ?_)
    intro e m
    by_contra! h
    have inj : Function.Injective (fun i => (put (e i)).2) := by
      intro i j same
      exact e.injective (put.injective (Prod.ext ((h i).trans (h j).symm) same))
    have no := Fintype.card_le_of_injective _ inj
    simp at no

-- Feasibility of each individual occurrence and a two-element action menu.
theorem pointwise (q : Nat) (hq : 0 < q) (w : Scene (fun _ : Row V q => q)) :
    exists b, accepts (fun _ : Row V q => q) w b := by
  refine Exists.intro (decide (w.2.val = q)) ?_
  change (w.2.val = 0 -> _ = false) /\ (w.2.val = q -> _ = true)
  constructor
  . intro zero; exact decide_eq_false (by omega)
  . exact fun e => decide_eq_true e

end Messages
