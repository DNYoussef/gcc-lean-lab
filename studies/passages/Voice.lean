import Carse.Cooperation

/- Carse, sections 43, 75-78 and 98. A log can react while a public
   decision stays fixed. Use the existing private-record model. For each
   pair of worlds where a change of reply should make a difference,
   require different public outcomes under the SAME rule for all pairs.
   The pairs, the public projection and the allowed actions are inputs. -/

set_option autoImplicit false
namespace Carse.Voice
open Carse.Cooperation
variable {W I R A O : Type}

theorem projection (allowed : W -> Prop) (record : W -> A) (showToPublic : A -> O)
    (h : Carse.Reply allowed (fun x => showToPublic (record x))) :
    Carse.Reply allowed record := by
  apply Exists.elim h
  intro x ex
  apply Exists.elim ex
  intro y ok
  exact Exists.intro x (Exists.intro y (And.intro ok.1
    (And.intro ok.2.1 (fun eq => ok.2.2 (congrArg showToPublic eq)))))

-- Keep the form of broadcastWithReply. Projecting away the logged
-- answer destroys every distinction for any fixed message.
theorem logged (msg : Bool) :
    Carse.Reply (fun _ => True) (fun b : Bool => (msg,b)) /\
    Not (Carse.Reply (fun _ => True) (fun b : Bool => (msg,b).1)) := by
  refine And.intro ?_ (Carse.ignoredResponses msg _)
  exact Exists.intro false (Exists.intro true (And.intro trivial
    (And.intro trivial (fun e => Bool.false_ne_true (congrArg Prod.snd e)))))

variable (obs : I -> W -> R) (allowed : W -> A -> Prop) (out : A -> O)
    (requests : W -> W -> Prop)

-- A single action must produce the colour and work throughout a component.
-- Several different actions giving that colour separately are insufficient.
def Available (x : W) (o : O) :=
  exists a, out a = o /\ forall y, Linked obs x y -> allowed y a

def ListRule (colour : W -> O) :=
  (forall x, Available obs allowed out x (colour x)) /\
  (forall x y, Linked obs x y -> colour x = colour y) /\
  forall x y, requests x y -> Ne (colour x) (colour y)

def Responsive (f : W -> A) :=
  Implementable obs f /\ (forall x, allowed x (f x)) /\
  forall x y, requests x y -> Ne (out (f x)) (out (f y))

-- This is list colouring of the graph of information components. A
-- request internal to one component becomes a loop and forbids a solution.
theorem colourIff [Nonempty A] :
    (exists f, Responsive obs allowed out requests f) <->
    (exists c, ListRule obs allowed out requests c) := by
  constructor
  . intro yes
    apply Exists.elim yes
    intro f ok
    refine Exists.intro (fun w => out (f w)) (And.intro ?_ (And.intro ?_ ok.2.2))
    . intro x
      refine Exists.intro (f x) (And.intro rfl ?_)
      intro y link
      rw [constantOnLinks obs ok.1 link]
      exact ok.2.1 y
    . intro x y link
      exact congrArg out (constantOnLinks obs ok.1 link)
  . intro yes
    apply Exists.elim yes
    intro c ok
    let ask := fun w a => allowed w a /\ out a = c w
    have feasible : forall x, exists a, forall y, Linked obs x y -> ask y a := by
      intro x
      apply Exists.elim (ok.1 x)
      intro a good
      refine Exists.intro a ?_
      intro y link
      exact And.intro (good.2 y link) (good.1.trans (ok.2.1 x y link))
    apply Exists.elim ((agreementIff obs ask).2 feasible)
    intro f hf
    refine Exists.intro f (And.intro hf.1 (And.intro (fun w => (hf.2 w).1) ?_))
    intro x y edge
    rw [(hf.2 x).2,(hf.2 y).2]
    exact ok.2.2 x y edge

-- Outcome availability checked one world at a time can be spurious.
-- Both hidden worlds can produce the public receipt, but the required
-- private actions disagree. The observer sees neither world bit.
theorem separateActions :
    (forall x : Bool, exists a : Bool, a = x /\ (fun _ : Bool => ()) a = ()) /\
    Not (Available (fun _ : Unit => fun _ : Bool => ()) (fun x a => a = x)
      (fun _ => ()) false ()) := by
  refine And.intro (fun x => Exists.intro x (And.intro rfl rfl)) ?_
  intro existsOne
  apply Exists.elim existsOne
  intro a ok
  have f : a = false := ok.2 false (.refl false)
  have t : a = true := ok.2 true (.same () rfl)
  exact Bool.false_ne_true (f.symm.trans t)

-- Even with perfect information, every requested distinction separately
-- feasible need not make the entire set feasible. Three worlds form a
-- triangle. Each pair could be a different test of public responsiveness.
abbrev clearView (_ : Unit) (w : Fin 3) := w
abbrev openActions (_ : Fin 3) (_ : Bool) := True

theorem onePair (x y : Fin 3) (diff : Ne x y) :
    exists f, Responsive clearView openActions id
      (fun s t => s = x /\ t = y) f := by
  let f := fun w : Fin 3 => decide (w = y)
  refine Exists.intro f (And.intro (fun _ => Exists.intro f (fun _ => rfl))
    (And.intro (fun _ => trivial) ?_))
  intro s t pair
  rw [pair.1,pair.2]
  simp [f,diff]

theorem triangle :
    Not (exists f, Responsive clearView openActions id Ne f) := by
  intro yes
  apply Exists.elim yes
  intro f ok
  have a : Ne (f 0) (f 1) := ok.2.2 0 1 (by decide)
  have b : Ne (f 1) (f 2) := ok.2.2 1 2 (by decide)
  have c : Ne (f 0) (f 2) := ok.2.2 0 2 (by decide)
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> simp_all

end Carse.Voice
