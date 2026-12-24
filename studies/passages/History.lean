import Carse.Reading
import Carse.Foundations
import Mathlib.CategoryTheory.Category.Preorder

/- Two meanings of "one" at the end of Carse. A link here is an
   extension in a partial order. OneHistory ignores its direction.
   A maximal object has no proper extension. Existence is explicit. -/
set_option autoImplicit false
namespace Carse.Notes
open CategoryTheory Carse.Structure
variable {S : Type} [PartialOrder S]

theorem maxTest (x : S) :
    MaximalGame x <-> forall y, x <= y -> y = x := by
  constructor
  . intro top y xy
    let f := homOfLE xy
    letI : IsIso f := top f
    exact le_antisymm (leOfHom (CategoryTheory.inv f)) xy
  . intro h y f
    have eq := h y (leOfHom f)
    subst y
    have e : f = CategoryStruct.id x := Subsingleton.elim _ _
    rw [e]
    infer_instance

def OneMax (S : Type) [PartialOrder S] :=
  exists m : S, MaximalGame m /\ forall x, MaximalGame x -> x = m

def Connected (S : Type) [PartialOrder S] :=
  OneHistory (fun a b : S => a <= b)

-- Every past with two continuations permits a later joint extension.
def CanRejoin (S : Type) [PartialOrder S] :=
  forall x y z : S, x <= y -> x <= z -> exists w, y <= w /\ z <= w

-- The hypothesis fails on a strictly expanding unbounded chain.
def EndsAbove (S : Type) [PartialOrder S] :=
  forall x : S, exists m, x <= m /\ MaximalGame m

theorem bridge (cover : EndsAbove S) :
    OneMax S <-> Connected S /\ CanRejoin S := by
  have below (m : S) (only : forall x, MaximalGame x -> x = m) (x : S) : x <= m := by
    apply Exists.elim (cover x)
    intro n hn
    rw [only n hn.2] at hn
    exact hn.1
  constructor
  . intro one
    apply Exists.elim one
    intro m hm
    have greatest := below m hm.2
    constructor
    . exact Exists.intro m (fun x => Chain.add (Chain.same m) (Or.inr (greatest x)))
    . exact fun _ y z _ _ => Exists.intro m (And.intro (greatest y) (greatest z))
  . intro both
    apply Exists.elim both.1
    intro base hbase
    apply Exists.elim (cover base)
    intro m bm
    have stable : forall x y : S, x <= y -> (x <= m) = (y <= m) := by
      intro x y xy
      apply propext
      constructor
      . intro xm
        apply Exists.elim (both.2 x y m xy xm)
        intro w hw
        rw [(maxTest m).1 bm.2 w hw.2] at hw
        exact hw.1
      . exact le_trans xy
    refine Exists.intro m (And.intro bm.2 ?_)
    intro x mx
    have eq := constantAlong (link := fun a b : S => a <= b)
      (label := fun n => n <= m) stable (hbase x)
    exact ((maxTest x).1 mx m (Eq.mp eq bm.1)).symm

-- Shared past, incompatible futures.
inductive Fork where
  | root | left | right
  deriving DecidableEq

instance : PartialOrder Fork where
  le a b := a = Fork.root \/ a = b
  le_refl _ := Or.inr rfl
  le_trans a b c ab bc := by
    change a = Fork.root \/ a = b at ab
    cases ab with
    | inl h => exact Or.inl h
    | inr h => subst a; exact bc
  le_antisymm a b ab ba := by
    change a = Fork.root \/ a = b at ab
    change b = Fork.root \/ b = a at ba
    exact ab.elim (fun ha => ba.elim (fun hb => ha.trans hb.symm) Eq.symm) id

theorem fork : Connected Fork /\ EndsAbove Fork /\ Not (OneMax Fork) := by
  have ends (x : Fork) (h : Ne x Fork.root) : MaximalGame x := by
    apply (maxTest x).2
    intro y xy
    change x = Fork.root \/ x = y at xy
    exact (Or.resolve_left xy h).symm
  have l : MaximalGame Fork.left := ends Fork.left (by decide)
  have r : MaximalGame Fork.right := ends Fork.right (by decide)
  have root (x : Fork) : Fork.root <= x := Or.inl rfl
  constructor
  . exact Exists.intro Fork.root (fun y => Chain.add (Chain.same _) (Or.inl (root y)))
  constructor
  . intro x
    cases x with
    | root => exact Exists.intro _ (And.intro (root _) l)
    | left => exact Exists.intro _ (And.intro (le_refl _) l)
    | right => exact Exists.intro _ (And.intro (le_refl _) r)
  . intro one
    apply Exists.elim one
    intro m hm
    exact (show Ne Fork.left Fork.right by decide) ((hm.2 _ l).trans (hm.2 _ r).symm)

-- The isolated point 0 is the only maximal object. Every positive
-- index has a proper successor, so the second component has no maximum.
structure Branch where
  n : Nat

instance : PartialOrder Branch where
  le x y := x.n <= y.n /\ (x.n = 0 <-> y.n = 0)
  le_refl x := And.intro (le_refl x.n) Iff.rfl
  le_trans _ _ _ xy yz := And.intro (le_trans xy.1 yz.1) (xy.2.trans yz.2)
  le_antisymm x y xy yx := by
    cases x
    cases y
    exact congrArg Branch.mk (le_antisymm xy.1 yx.1)

theorem separate : OneMax Branch /\ Not (Connected Branch) := by
  constructor
  . refine Exists.intro (Branch.mk 0) (And.intro ?_ ?_)
    . apply (maxTest _).2
      intro y le
      cases y
      exact congrArg Branch.mk (le.2.mp rfl)
    . intro x mx
      cases x with
      | mk n =>
        by_cases h : n = 0
        . exact congrArg Branch.mk h
        have below : Branch.mk n <= Branch.mk (n+1) :=
          And.intro (Nat.le_succ n) (by change n = 0 <-> n+1 = 0; omega)
        have e := (maxTest _).1 mx _ below
        exact False.elim (Nat.succ_ne_self n (congrArg Branch.n e))
  . intro connected
    apply Exists.elim connected
    intro root chain
    have fixed (x : Branch) := constantAlong (link := fun a b : Branch => a <= b)
      (label := fun z => z.n = 0) (fun _ _ h => propext h.2) (chain x)
    have impossible : (1:Nat) = 0 :=
      Eq.mp ((fixed (Branch.mk 0)).symm.trans (fixed (Branch.mk 1))) rfl
    cases impossible

end Carse.Notes
