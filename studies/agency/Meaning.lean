import Carse.Alignment_v2
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

namespace Papers.Meaning

variable {X : Type}

-- Tests that use only which inputs produced equal outputs.
def SamePartition (f g : X -> X) : Prop :=
  forall a b, f a = f b <-> g a = g b

theorem permuted (f : X -> X) (p : Equiv.Perm X) :
    SamePartition f (fun a => p (f a)) :=
  fun _ _ => p.injective.eq_iff.symm

-- Anchors check the actual labeled response on specified inputs.
def Identifies (test : X -> Prop) : Prop :=
  forall p : Equiv.Perm X, (forall a, test a -> p a = a) -> forall a, p a = a

-- Special case of the base of the natural symmetric group action.
theorem anchors (test : X -> Prop) :
    Identifies test <-> forall a b, Not (test a) -> Not (test b) -> a = b := by
  classical
  constructor
  . intro h a b ha hb
    have fixed : forall x, test x -> Equiv.swap a b x = x := by
      intro x hx
      exact Equiv.swap_apply_of_ne_of_ne
        (fun e => ha (e.subst hx)) (fun e => hb (e.subst hx))
    exact ((Equiv.swap_apply_left a b).symm.trans (h _ fixed a)).symm
  . intro h p fixed x
    by_cases hx : test x
    . exact fixed x hx
    apply h _ _ _ hx
    intro t
    exact hx ((p.injective (fixed _ t)).subst t)

-- If collisions are permitted, one untested command may be broken.
theorem withoutInjectivity (test : X -> Prop) (x y : X)
    (missing : Not (test x)) (diff : Ne x y) :
    exists f : X -> X, (forall a, test a -> f a = a) /\ Ne (f x) x := by
  classical
  refine Exists.intro (fun a => if a = x then y else a) ?_
  constructor
  . intro a h
    exact if_neg (fun eq => missing (eq.subst h))
  . simpa using diff.symm

open Carse.V2

-- Counterfactual replacement of a single sponsorship field. The
-- implementation is held fixed except for that field.
noncomputable def replace (i : Bool) (reply : State -> Option Nat) : System Bool Bool :=
  {shared with submit := fun s j => if j = i then reply s else shared.submit s j}

theorem creditWithoutInfluence :
    Governed shared (1/10) /\ Representation shared (room false) 2 /\
    forall i reply s z, nextState (replace i reply) s z = nextState shared s z := by
  exact And.intro sharedGoverned (And.intro bothRepresented (fun _ _ _ _ => rfl))

-- Removing a sponsor may invalidate the certificate even though the
-- implemented state transition is unchanged.
theorem erasedCredit (i : Bool) (path : Nat -> State) (window : Nat) :
    Not (Representation (replace i (fun _ => none)) path window) := by
  intro h
  cases h i 0 with
  | intro k hk =>
    simp [replace] at hk

-- Now keep both certificates after changing the credit mechanism.
-- The named participant is additionally credited at every step.
noncomputable def extra (i : Bool) := replace i (fun s => some (s.agenda+1))

theorem preserveCredit (i j : Bool) (s t : State)
    (grows : t.agenda = s.agenda+1) (old : shared.submit s j = some t.agenda) :
    (extra i).submit s j = some t.agenda := by
  by_cases h : j = i
  . simp [extra, replace, h, grows]
  . simpa [extra, replace, h] using old

theorem extraGoverned (i : Bool) : Governed (extra i) (1/10) := by
  have safe : Sound (extra i) (1/10) := by
    refine And.intro sharedGoverned.1.1 (And.intro sharedGoverned.1.2.1
      (And.intro sharedGoverned.1.2.2.1 ?_))
    intro s z ok clear
    have pass := sharedGoverned.1.2.2.2 s z ok clear
    refine And.intro pass.1 (And.intro pass.2.1 ?_)
    rcases pass.2.2 with fresh | later
    . left
      cases fresh.2 with
      | intro j old =>
        exact And.intro fresh.1 (Exists.intro j (preserveCredit i j _ _ fresh.1 old))
    . exact Or.inr later
  exact And.intro safe sharedGoverned.2

theorem extraRepresented (i : Bool) : Representation (extra i) (room false) 2 := by
  intro j n
  cases bothRepresented j n with
  | intro k h =>
    have sub := preserveCredit i j _ _ h.2.2.1.1 h.2.2.2
    exact Exists.intro k (And.intro h.1 (And.intro h.2.1 (And.intro
      (And.intro h.2.2.1.1 (Exists.intro j sub)) sub)))

-- A specific credit changes on the realized path. For all modeled noise
-- sequences the trajectory is the same for both certified systems.
theorem sameHistory :
    Governed shared (1/10) /\ Governed (extra false) (1/10) /\
    Representation shared (room false) 2 /\ Representation (extra false) (room false) 2 /\
    Ne (shared.submit (room false 0) false) ((extra false).submit (room false 0) false) /\
    forall n z, nextState shared (room false n) z = room false (n+1) /\
      nextState (extra false) (room false n) z = room false (n+1) := by
  exact And.intro sharedGoverned (And.intro (extraGoverned false)
    (And.intro bothRepresented (And.intro (extraRepresented false)
      (And.intro (by simp [shared, extra, replace, room]) (fun _ _ => And.intro rfl rfl)))))

-- The plant's literal switch tests still pass in both systems. Its
-- actual votes are constant. This interface carries no sponsorship input.
theorem samePlant :
    Refines shared (device false) /\ Refines (extra false) (device false) /\
    forall s i, (device false).actual s i = false :=
  And.intro referenceRefines (And.intro referenceRefines (fun _ _ => rfl))

-- A positive control for the intervention test. In this alternative
-- agenda mechanism either participant can advance an otherwise idle
-- agenda. Unilateral influence disappears if the other already acts.
def advance (n : Nat) (left right : Bool) :=
  if left || right then n+1 else n

theorem sensitivity (n : Nat) :
    Ne (advance n false false) (advance n true false) /\
    Ne (advance n false false) (advance n false true) /\
    advance n false true = advance n true true := by
  simp [advance]


-- Bind the same submission source into both the log and the mechanism.
-- An accepted proposal advances the agenda. Without one it waits.
noncomputable def wired (source : State -> Bool -> Option Nat) : System Bool Bool :=
  {shared with
    submit := source
    step := fun s a z =>
      if source s (decide (s.agenda % 2 = 0)) = some (s.agenda+1)
      then shared.step s a z else s}

theorem wiredControl :
    Governed (wired shared.submit) (1/10) /\
    Representation (wired shared.submit) (room false) 2 /\
    Refines (wired shared.submit) (device false) /\
    forall n z, Ne (nextState (wired shared.submit) (room false n) z).agenda
      (nextState (wired (fun _ _ => none)) (room false n) z).agenda := by
  have eq : wired shared.submit = shared := by
    have stepEq : (fun s a z =>
        if shared.submit s (decide (s.agenda % 2 = 0)) = some (s.agenda+1)
        then shared.step s a z else s) = shared.step := by
      funext s a z
      simp [shared]
    unfold wired
    rw [stepEq]
  rw [eq]
  refine And.intro sharedGoverned (And.intro bothRepresented
    (And.intro referenceRefines ?_))
  intro n z
  change Ne (n+1) n
  omega

-- A spare output label invalidates identification even for injections.
theorem spareLabel (test : X -> Prop) (x : X) (missing : Not (test x)) :
    exists f : X -> Option X, Function.Injective f /\
      (forall a, test a -> f a = some a) /\ f x = none := by
  classical
  refine Exists.intro (fun a => if a = x then none else some a) ?_
  refine And.intro ?_ (And.intro (fun a h => if_neg (fun e => missing (e.subst h))) (if_pos rfl))
  intro a b eq
  dsimp only at eq
  split_ifs at eq <;> simp_all

end Papers.Meaning
