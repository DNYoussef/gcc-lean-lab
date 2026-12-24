import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Independent Mathlib companion. The simulation need not be injective.
   All runs must terminate in the host, even on exceptional paths. -/
namespace Carse.Structure
universe u v w
def run {P S A : Type u} (rules : S -> (P -> A) -> S)
    (start : S) (policy : Nat -> P -> A) : Nat -> S
  | 0 => start
  | n+1 => rules (run rules start policy n) (policy n)

structure FiniteGame (P S A : Type u) where
  rules : S -> (P -> A) -> S
  terminal : S -> Prop
  absorbing : forall s a, terminal s -> terminal (rules s a)
  terminates : forall s policy, exists t, terminal (run rules s policy t)

structure OpenPlay (G M : Type v) where
  viable : G -> Prop
  step : G -> M -> G
  advance : forall x, viable x -> exists m, viable (step x m)

structure Simulation {G M : Type v} {P S A : Type u}
    (I : OpenPlay G M) (F : FiniteGame P S A) where
  state : G -> S
  liftAction : M -> (P -> A)
  commutes : forall x m, state (I.step x m) = F.rules (state x) (liftAction m)
  avoids : forall x, I.viable x -> Not (F.terminal (state x))

theorem noSimulation {G M : Type v} {P S A : Type u}
    (I : OpenPlay G M) (F : FiniteGame P S A) (sim : Simulation I F)
    (x : G) (hx : I.viable x) : False := by
  let V := {z : G // I.viable z}
  let move (z : V) := Classical.choose (I.advance z.val z.property)
  let next (z : V) : V := Subtype.mk (I.step z.val (move z))
    (Classical.choose_spec (I.advance z.val z.property))
  let path (n : Nat) : V := Nat.rec (Subtype.mk x hx : V) (fun _ z => next z) n
  let policy (n : Nat) := sim.liftAction (move (path n))
  have eq (t : Nat) : sim.state (path t).val = run F.rules (sim.state x) policy t := by
    induction t with
    | zero => rfl
    | succ n ih =>
      change sim.state (I.step (path n).val (move (path n))) = _
      rw [sim.commutes, ih, run]
  cases F.terminates (sim.state x) policy with
  | intro t ht => exact sim.avoids _ (path t).property ((eq t).symm.subst ht)

-- A finite activity may be run inside a particular larger process.
-- This construction says nothing about admission into an arbitrary one.
def containing {P S A : Type u} (F : FiniteGame P S A) :
    OpenPlay (Prod S Nat) (Option (P -> A)) where
  viable := fun _ => True
  step := fun x a => (match a with
    | none => (x.1, x.2+1)
    | some m => (F.rules x.1 m, x.2+1))
  advance := fun _ _ => Exists.intro none trivial

theorem localPlay {P S A : Type u} (F : FiniteGame P S A) (x : S) (n : Nat) (a : P -> A) :
    ((containing F).step (x,n) (some a)).1 = F.rules x a /\
    (containing F).step (x,n) none = (x,n+1) := And.intro rfl rfl

theorem remaining {A : Type u} (works banned : Set A) (hw : works.Infinite)
    (hb : banned.Finite) : (works \ banned).Infinite := hw.diff hb

theorem horizon {X : Type u} (visible : X -> Set X)
    (proper : forall x, Ne (visible x) Set.univ) (path : Nat -> X) (t : Nat) :
    exists y, Not (visible (path t) y) := by
  apply Classical.byContradiction
  intro none
  apply proper (path t)
  ext y
  exact Iff.intro (fun _ => trivial)
    (fun _ => Classical.byContradiction (fun hy => none (Exists.intro y hy)))


theorem threshold {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v c a d : K) (hd : d < 1) (hv : a < v) (h : (c-a)/(v-a) < d) :
    v-a < (v-c)/(1-d) := by
  have p := sub_pos.mpr hd
  have q := sub_pos.mpr hv
  have u := mul_lt_mul_of_pos_right h q
  have cancel (x y : K) (hy : 0 < y) : x / y * y = x := by
    field_simp
  rw [cancel _ _ q] at u
  apply lt_of_mul_lt_mul_right _ p.le
  rw [cancel _ _ p]
  nlinarith

open CategoryTheory

-- Every outgoing map itself must be invertible. Merely reaching an
-- isomorphic object does not suffice.
def MaximalGame {C : Type u} [Category C] (x : C) :=
  forall {z : C} (f : Quiver.Hom x z), IsIso f

-- The single common extension suffices. No pushout is required.
theorem uniqueIfJoint {C : Type u} [Category C] {x y z : C}
    (mx : MaximalGame x) (my : MaximalGame y)
    (a : Quiver.Hom x z) (b : Quiver.Hom y z) : Nonempty (Iso x y) := by
  letI : IsIso a := mx a
  letI : IsIso b := my b
  exact Nonempty.intro ((asIso a).trans (asIso b).symm)

-- The natural-number extension order has common continuations, no maximum
-- and indeed no maximal stage.
theorem everLarger :
    (forall a b : Nat, exists c, a <= c /\ b <= c) /\
    (forall a : Nat, exists b, a <= b /\ Not (b <= a)) := by
  exact And.intro (fun a b => Exists.intro (a+b) (by omega))
    (fun a => Exists.intro (a+1) (by omega))

-- Novel readings somewhere ahead conflict with stabilization everywhere ahead.
def Generative {C : Type u} [Category C] (F : CategoryTheory.Functor C (Type w)) :=
  forall x : C, exists (y : C) (f : Quiver.Hom x y), Not (Function.Surjective (F.map f))

def Settles {C : Type u} [Category C] (F : CategoryTheory.Functor C (Type w)) :=
  exists x : C, forall (y : C) (f : Quiver.Hom x y), Function.Bijective (F.map f)

theorem cannotSettle {C : Type u} [Category C] (F : CategoryTheory.Functor C (Type w))
    (h : Generative F) : Not (Settles F) := by
  intro s
  cases s with
  | intro x stable =>
    cases h x with
    | intro y p =>
      cases p with
      | intro f newReading => exact newReading (stable y f).2

end Carse.Structure

namespace Carse
universe u v
open CategoryTheory

structure NatureBackground (Z : Type u) where
  physStep : Z -> Z

structure MythFunctor (Ctx : Type u) [Category Ctx] where
  interp : CategoryTheory.Functor Ctx (Type v)
  non_stabilizing : forall c : Ctx, exists (d : Ctx) (f : Quiver.Hom c d) (y : interp.obj d),
    forall x : interp.obj c, Ne (interp.map f x) y

structure ExplanationFunctor (Ctx : Type u) [Category Ctx] where
  interp : CategoryTheory.Functor Ctx (Type v)
  settledAt : Ctx
  stabilizes : forall (d : Ctx) (f : Quiver.Hom settledAt d), Function.Bijective (interp.map f)

end Carse
