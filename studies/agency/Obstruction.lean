import Messages

/- A code colors the sender's labels. Even in an infinite scene,
   a finite common action menu gives every failed code a finite,
   monochromatic obstruction. The new code may change its alphabet. -/
set_option autoImplicit false
namespace Obstruction
open Carse.Cooperation Finset

variable {W V R I A M : Type} (obs : I -> W -> R) (label : W -> V)
  (ok : W -> A -> Prop)

def works (code : V -> M) :=
  exists f : W -> A, Implementable (fun i w => (obs i w, code (label w))) f /\
    forall w, ok w (f w)

def mono (s : Finset V) (code : V -> M) :=
  exists m, forall x, Membership.mem s x -> code x = m

theorem chainSupport (code : V -> M) {p q : W}
    (h : Linked (fun i w => (obs i w, code (label w))) p q) :
    exists s : Finset V, Membership.mem s (label p) /\ Membership.mem s (label q) /\
      mono s code /\ forall (D : Type) (d : V -> D),
        mono s d -> Linked (fun i w => (obs i w, d (label w))) p q := by
  classical
  induction h with
  | @same i x y pair =>
    have c : code (label x) = code (label y) := congrArg Prod.snd pair
    refine Exists.intro {label x, label y} ?_
    refine And.intro (by simp) (And.intro (by simp) (And.intro ?_ ?_))
    . refine Exists.intro (code (label y)) ?_
      simp [c]
    . intro D d hd
      cases hd; rename_i m hm
      exact Linked.same i (Prod.ext (show obs i x = obs i y from congrArg Prod.fst pair)
        ((hm _ (by simp)).trans (hm _ (by simp)).symm))
  | refl x =>
    refine Exists.intro {label x} ?_
    refine And.intro (by simp) (And.intro (by simp) (And.intro ?_ ?_))
    . exact Exists.intro (code (label x)) (by simp)
    . exact fun _ _ _ => Linked.refl _
  | rev _ ih =>
    cases ih; rename_i s hs
    exact Exists.intro s (And.intro hs.2.1 (And.intro hs.1 (And.intro hs.2.2.1
      (fun D d e => Linked.rev (hs.2.2.2 D d e)))))
  | @chain x y z _ _ f g =>
    cases f; rename_i s hs
    cases g; rename_i t ht
    refine Exists.intro (Union.union s t) (And.intro (mem_union_left _ hs.1)
      (And.intro (mem_union_right _ ht.2.1) (And.intro ?_ ?_)))
    . cases hs.2.2.1; rename_i j hj
      cases ht.2.2.1; rename_i k hk
      have eq := (hj _ hs.2.1).symm.trans (hk _ ht.1)
      refine Exists.intro k ?_
      intro a ha
      cases mem_union.mp ha with
      | inl e => exact (hj a e).trans eq
      | inr e => exact hk a e
    . intro D d same
      cases same; rename_i m hm
      exact Linked.chain
        (hs.2.2.2 D d (Exists.intro m (fun a ha => hm a (mem_union_left _ ha))))
        (ht.2.2.2 D d (Exists.intro m (fun a ha => hm a (mem_union_right _ ha))))

def bad (s : Finset V) :=
  forall (D : Type) (d : V -> D), mono s d -> Not (works obs label ok d)

theorem failureIff [Fintype A] [Nonempty A] (code : V -> M) :
    Not (works obs label ok code) <->
      exists s : Finset V, s.Nonempty /\ mono s code /\ bad obs label ok s := by
  classical
  constructor
  . intro h
    unfold works at h
    rw [agreementIff] at h
    push Not at h
    cases h; rename_i p hp
    choose q hq using hp
    choose sets hs using fun a => chainSupport obs label code (hq a).1
    let s := Finset.univ.biUnion sets
    have ins (a : A) {v : V} (hv : Membership.mem (sets a) v) :
        Membership.mem s v := mem_biUnion.mpr (Exists.intro a (And.intro (mem_univ a) hv))
    refine Exists.intro s (And.intro ?_ (And.intro ?_ ?_))
    . exact Exists.intro (label p) (ins _ (hs (Classical.arbitrary A)).1)
    . refine Exists.intro (code (label p)) ?_
      intro v hv
      cases mem_biUnion.mp hv; rename_i a hmem
      have av := hmem.2
      cases (hs a).2.2.1; rename_i m hm
      exact (hm v av).trans (hm _ (hs a).1).symm
    . intro D d monoD worksD
      cases (agreementIff _ _).mp worksD p; rename_i a ha
      cases monoD; rename_i m hm
      apply (hq a).2
      exact ha _ ((hs a).2.2.2 D d (Exists.intro m (fun v hv => hm _ (ins a hv))))
  . intro cert
    cases cert; rename_i s hs
    have m := hs.2.1
    have b := hs.2.2
    exact b M code m

-- A nonconstant coloring of all labels cannot be the only requirement
-- on an infinite label space when the menu has finitely many actions.
theorem cannotDemandInfiniteSplit [Infinite V] [Fintype A] [Nonempty A]
    (h : Not (works obs label ok (fun _ => false))) :
    exists d : V -> Bool, (exists a b, Not (d a = d b)) /\ Not (works obs label ok d) := by
  classical
  have cert := (failureIff obs label ok _).mp h
  cases cert; rename_i s hs
  cases hs.1; rename_i p hp
  have bs := hs.2.2
  have out := Infinite.exists_notMem_finset s
  cases out; rename_i q hq
  let d := fun v => decide (Membership.mem s v)
  exact Exists.intro d (And.intro (Exists.intro p (Exists.intro q (by simp [d, hp, hq])))
    (bs _ d (Exists.intro true (fun v hv => by simp [d,hv]))))

-- With infinitely many answers, even signers can require
-- the sender to split the whole infinite set and no proper subset.
theorem infiniteMenu (code : Nat -> M) :
    works (fun (_ : Bool) (_ : Nat) => ()) id (fun w a => Not (a = w)) code <->
      exists x y, Not (code x = code y) := by
  classical
  constructor
  . intro sol
    cases sol; rename_i f hf
    cases hf.1 true; rename_i rule hr
    let y := f 0
    refine Exists.intro 0 (Exists.intro y ?_)
    intro eq
    apply hf.2 y
    have hy := (hr y).symm
    simp only [id] at hy
    rw [<- eq] at hy
    exact hy.trans (hr 0)
  . intro pair
    cases pair; rename_i x h
    cases h; rename_i y ne
    let rule := fun m => if m = code x then y else x
    refine Exists.intro (fun w => rule (code w)) (And.intro ?_ ?_)
    . exact fun _ => Exists.intro (fun z => rule z.2) (fun _ => rfl)
    . intro w
      dsimp [rule]
      split
      . rename_i hit
        intro eq
        exact ne (hit.symm.trans (congrArg code eq.symm))
      . rename_i miss
        exact fun e => miss (congrArg code e.symm)
end Obstruction
