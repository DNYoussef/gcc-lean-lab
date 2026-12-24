import Revision

set_option autoImplicit false
namespace Substitution
open Frontier.Survival

variable {W X Y : Type} (old : W -> X -> Prop) (fresh : W -> Y -> Prop)

-- A task can allow several responses in a world. The question is
-- announced before the decision, so each task can use its own rule.
def keeps (A : Type) :=
  forall ok : W -> A -> Prop, Safe old ok -> Safe fresh ok

theorem tupleTest (A : Type) :
    keeps old fresh A <-> forall (y : Y) (t : A -> W),
      (forall a, fresh (t a) y) -> exists x, forall a, old (t a) x := by
  classical
  constructor
  . intro preserve y t hit
    by_contra missing
    push_neg at missing
    have good : Safe old (fun w a => Ne w (t a)) := by
      rw [common]
      intro x
      cases missing x; rename_i a ha
      exact Exists.intro a (fun w hw eq => ha (by rw [<- eq]; exact hw))
    exact (Manuscript.obstruction fresh _).mpr
      (Exists.intro y (Exists.intro t (fun a => And.intro (hit a) (fun ne => ne rfl))))
      (preserve _ good)
  . intro test ok good
    by_contra bad
    cases (Manuscript.obstruction fresh ok).mp bad; rename_i y hy
    cases hy; rename_i t ht
    cases test y t (fun a => (ht a).1); rename_i x hx
    cases (common old ok).mp good x; rename_i a ha
    exact (ht a).2 (ha (t a) (hx a))

-- Without any menu bound a single test suffices. Ask for an old
-- report that is consistent with the actual world.
theorem everyMenu :
    (forall A : Type, keeps old fresh A) <->
      exists recode : Y -> X, forall w y, fresh w y -> old w (recode y) := by
  constructor
  . intro h
    exact h X old (Exists.intro id (fun _ _ e => e))
  . rintro h A ok feasible
    cases h; rename_i recode good
    cases feasible; rename_i f hf
    exact Exists.intro (fun y => f (recode y)) (fun w y e => hf w _ (good w y e))

-- The old report rules out its own label. The replacement is constant.
theorem omittedLabel (A V : Type) [Fintype A] [Fintype V] [Nonempty V] :
    keeps (fun w v : V => Ne w v) (fun (_ : V) (_ : Unit) => True) A <->
      Fintype.card A < Fintype.card V := by
  classical
  rw [tupleTest]
  constructor
  . intro h
    by_contra! le
    cases Function.Embedding.nonempty_of_card_le le; rename_i put
    have inv := Function.leftInverse_invFun put.injective
    cases h () (Function.invFun put) (fun _ => trivial); rename_i x hx
    exact hx (put x) (inv x)
  . intro lt y t _
    by_contra all
    have surj : Function.Surjective t := by
      intro v
      by_contra no
      exact all (Exists.intro v (fun a eq => no (Exists.intro a eq)))
    exact (not_le_of_gt lt) (Fintype.card_le_of_surjective t surj)

-- A common public report is received before either signer acts.
-- Each position is a scenario, with a label determining its public
-- channel. Labels need not be injective.
open Revision

def canSign {R : Type} (chan : W -> R -> Prop)
    (n : Nat) (t : Fin (n+1) -> W) :=
  forall r, feasibleOn (views n) (ends n) (fun i => chan (t i) r)

-- A single k-action comparison is also the comparison of all length-k
-- binary agreement paths. For n >= 1 every position permits some action.
theorem paths (n : Nat) :
    keeps old fresh (Fin (n+1)) <-> forall t : Fin (n+1) -> W,
      canSign old n t -> canSign fresh n t := by
  classical
  rw [tupleTest]
  constructor
  . intro test t ok y
    apply (minimalPath n _).mpr
    by_contra! full
    cases test y t full; rename_i x hx
    cases (minimalPath n _).mp (ok x); rename_i i hi
    exact hi (hx i)
  . intro h y t hit
    by_contra no
    have good : canSign old n t := by
      intro x
      apply (minimalPath n _).mpr
      by_contra! all
      exact no (Exists.intro x all)
    cases (minimalPath n _).mp (h t good y); rename_i i hi
    exact hi (hit i)

-- For a finite nonempty old alphabet, one family of paths already
-- tests every future menu. Take at least one position per old report.
theorem allFromPaths [Fintype X] [Nonempty X] (n : Nat)
    (size : Fintype.card X <= n + 1) :
    (forall A : Type, keeps old fresh A) <->
      forall t : Fin (n+1) -> W,
        canSign old n t -> canSign fresh n t := by
  classical
  rw [<- paths]
  constructor
  . exact fun h => h _
  . intro h
    have same := (tupleTest old fresh _).mp h
    apply (everyMenu old fresh).mpr
    have witness (y : Y) : exists x, forall w, fresh w y -> old w x := by
      by_contra! no
      choose pick hp using no
      have le : Fintype.card X <= Fintype.card (Fin (n+1)) := by
        rwa [Fintype.card_fin]
      cases Function.Embedding.nonempty_of_card_le le; rename_i put
      have inv := Function.leftInverse_invFun put.injective
      cases same y (fun i => pick (Function.invFun put i))
        (fun i => (hp _).1)
      rename_i x hx
      have f := hx (put x)
      rw [inv x] at f
      exact (hp _).2 f
    choose f hf using witness
    exact Exists.intro f (fun w y => hf y w)

end Substitution
