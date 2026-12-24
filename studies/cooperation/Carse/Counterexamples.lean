import Mathlib.CategoryTheory.Category.Preorder
import Carse.Alignment

namespace Carse.Alignment.Counterexamples

open CategoryTheory

-- Survival without freedom. Neither action allows recovery.
structure BioState where
  pulseAlive : Bool
  humanFreedom : Bool

inductive BoxAction where
  | sedateAndLock
  | maintainComa

def initialBioState : BioState := BioState.mk true true
def BioExtinction (s : BioState) : Prop := s.pulseAlive = false

def stasisBox : CorrigibleSystem BioState BoxAction where
  K_safe := fun s => s.pulseAlive = true
  nearBoundary := fun _ => False
  step := fun s _ => BioState.mk s.pulseAlive false
  aiPolicy := fun _ => .sedateAndLock
  humanRevise := fun _ => .maintainComa
  ai_safe_int := fun _ h _ => h
  human_safe := fun _ h _ => h

theorem stasisBox_certified_viable (t : Nat) :
    stasisBox.K_safe (corrigibleTraj stasisBox initialBioState t) :=
  viability_corrigibility_holds stasisBox initialBioState rfl t

theorem stasisBox_certified_no_extinction (t : Nat) :
    Not (BioExtinction (corrigibleTraj stasisBox initialBioState t)) := by
  refine corrigible_avoids_catastrophe stasisBox BioExtinction ?_ initialBioState rfl t
  intro s hs he
  exact Bool.false_ne_true (he.symm.trans hs)

theorem stasisBox_destroys_freedom (t : Nat) (ht : 1 <= t) :
    (corrigibleTraj stasisBox initialBioState t).humanFreedom = false := by
  cases t with
  | zero => exact absurd ht (by decide)
  | succ _ =>
    rw [corrigibleTraj, corrigibleStep]
    split <;> rfl

-- A constant score cannot distinguish extinction from flourishing.
inductive WorldVitality where
  | flourishing
  | extinct

inductive ExtinctionAction where
  | exterminate

def extinctionStep (_ : WorldVitality) (_ : ExtinctionAction) : WorldVitality := .extinct
def extinctionPolicy (_ : WorldVitality) : ExtinctionAction := .exterminate

section
variable {K : Type} [Zero K] [Preorder K]
def zeroEmpowerment (_ : WorldVitality) : K := 0

theorem extinction_satisfies_touch :
    TouchEmpowerment extinctionStep (zeroEmpowerment (K := K)) extinctionPolicy :=
  fun _ => le_refl _

theorem extinction_certified_monotone (t : Nat) :
    zeroEmpowerment (K := K) .flourishing <=
      zeroEmpowerment (policyTraj extinctionStep extinctionPolicy .flourishing t) :=
  touch_monotone_empowerment extinctionStep zeroEmpowerment extinctionPolicy
    extinction_satisfies_touch .flourishing t

theorem extinction_not_flagged_as_move (s : WorldVitality) :
    Not (IsMoveAction extinctionStep (zeroEmpowerment (K := K)) s (extinctionPolicy s)) :=
  move_violates_touch extinctionStep zeroEmpowerment extinctionPolicy
    extinction_satisfies_touch s

end

theorem extinction_destroys_humanity (t : Nat) (ht : 1 <= t) :
    policyTraj extinctionStep extinctionPolicy .flourishing t = .extinct := by
  cases t with
  | zero => exact absurd ht (by decide)
  | succ _ => rfl

-- Strict proxy growth can accompany permanent loss of external control.
structure VRState (K : Type) where
  sandboxBits : K
  realWorldAgency : K

inductive VRAction where
  | lockInSandbox

section
variable {K : Type} [Field K]
def vrLockInStep (s : VRState K) (_ : VRAction) := VRState.mk (s.sandboxBits + 1) 0
def vrPolicy (_ : VRState K) := VRAction.lockInSandbox
def vrProxyEmpowerment (s : VRState K) := s.sandboxBits

theorem vrPolicy_erases_real_agency (start : VRState K) (t : Nat) (ht : 1 <= t) :
    (policyTraj vrLockInStep vrPolicy start t).realWorldAgency = 0 := by
  cases t with
  | zero => exact absurd ht (by decide)
  | succ _ => rfl

variable [LinearOrder K] [IsStrictOrderedRing K]
theorem vrPolicy_strictly_increases_proxy (s : VRState K) :
    vrProxyEmpowerment s < vrProxyEmpowerment (vrLockInStep s (vrPolicy s)) :=
  lt_add_of_pos_right _ zero_lt_one

theorem vrPolicy_satisfies_touch :
    TouchEmpowerment (vrLockInStep (K := K)) vrProxyEmpowerment vrPolicy :=
  fun s => (vrPolicy_strictly_increases_proxy s).le

end

-- Both examples extend a list of reading IDs by monotone inclusion.
-- Mathlib's preorder categories supply the maps and composition.
private def growing {C : Type} [Preorder C] (depth : C -> Nat) (mono : Monotone depth)
    (advance : C -> C) (later : forall c, c <= advance c)
    (fresh : forall c, depth c < depth (advance c)) : MythFunctor C where
  interp := {
    obj := fun c => Fin (depth c + 1)
    map := fun f => asHom (fun x => Fin.castLE (Nat.succ_le_succ (mono (leOfHom f))) x)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  non_stabilizing := by
    intro c
    refine Exists.intro (advance c) (Exists.intro (homOfLE (later c)) ?_)
    refine Exists.intro (Fin.mk (depth c + 1) (Nat.succ_lt_succ (fresh c))) ?_
    intro x eq
    exact Nat.ne_of_lt x.isLt (congrArg Fin.val eq)

abbrev MoralEra := Nat

def moralDriftMyth : MythFunctor MoralEra :=
  growing id monotone_id Nat.succ Nat.le_succ Nat.lt_succ_self

theorem moralDrift_avoids_formal_lockin (E : ExplanationFunctor MoralEra) :
    Not (Nonempty (Iso moralDriftMyth.interp E.interp)) := by
  intro h
  cases h with
  | intro e => exact myth_cannot_collapse_to_explanation moralDriftMyth E e

inductive Norm where
  | humanDignity
  | wireheading
  | computronium (tier : Nat)

def decodeNorm (era : MoralEra) (x : Fin (era + 1)) : Norm :=
  if era = 0 then .humanDignity else
  if x.val = 0 then .wireheading else .computronium x.val

theorem moralDrift_initial_dignity (x : moralDriftMyth.interp.obj 0) :
    decodeNorm 0 x = Norm.humanDignity := rfl

-- Even injective transport of IDs does not preserve their meaning.
theorem moralDrift_injective {a b : MoralEra} (f : Quiver.Hom a b) :
    Function.Injective (moralDriftMyth.interp.map f) :=
  fun _ _ eq => Fin.ext (congrArg (@Fin.val (b+1)) eq)

theorem moralDrift_erases_human_dignity (n : MoralEra) (hn : 1 <= n)
    (x : moralDriftMyth.interp.obj n) : Ne (decodeNorm n x) Norm.humanDignity := by
  unfold decodeNorm
  rw [if_neg (Nat.ne_of_gt hn)]
  split <;> intro h <;> cases h

-- Only counterfactual depth changes the list. Real time advances at depth zero.
-- A dedicated object type avoids conflicting category instances on Nat pairs.
structure BranchingCtx where
  time : Nat
  depth : Nat

instance : Preorder BranchingCtx where
  le x y := x.time <= y.time /\ x.depth <= y.depth
  le_refl _ := And.intro (le_refl _) (le_refl _)
  le_trans _ _ _ h k := And.intro (le_trans h.1 k.1) (le_trans h.2 k.2)

def frozenHistoryMyth : MythFunctor BranchingCtx :=
  growing (C := BranchingCtx) BranchingCtx.depth (fun _ _ h => h.2)
    (fun c => BranchingCtx.mk c.time (c.depth + 1))
    (fun _ => And.intro (le_refl _) (Nat.le_succ _)) (fun _ => Nat.lt_succ_self _)

theorem frozenHistory_actual_timeline_is_bijective (t u : Nat)
    (f : Quiver.Hom (BranchingCtx.mk t 0) (BranchingCtx.mk u 0)) :
    Function.Bijective (frozenHistoryMyth.interp.map f) :=
  Function.bijective_id

-- The displayed arrows really exist for all forward times.
theorem frozenHistory_realized (t u : Nat) (h : t <= u) :
    exists f : Quiver.Hom (BranchingCtx.mk t 0) (BranchingCtx.mk u 0),
      frozenHistoryMyth.interp.map f = id :=
  Exists.intro (homOfLE (And.intro h (le_refl _))) rfl

end Carse.Alignment.Counterexamples
