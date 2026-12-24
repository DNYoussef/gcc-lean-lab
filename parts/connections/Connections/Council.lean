import Std

/-! Four worlds. A request varies the guest reply with the vote fixed. -/
namespace Connections.Council

abbrev World := Prod Bool Bool

def ask (u v : World) := u.1 = v.1 /\ Ne u.2 v.2

/-- The action contains the verdict and a copy of the reply. -/
def logbook (reverse : Bool) (w : World) : World :=
  (if reverse then !w.1 else w.1, w.2)

def allowed (reverse : Bool) (w a : World) := a = logbook reverse w

/-- Mirrors Carse.Voice.Responsive (Voice.lean 46-48). Only the optional check in Council.md tests definitional equality. -/
def Test {O : Type} (obs : Bool -> World -> World) (reverse : Bool)
    (out : World -> O) (f : World -> World) :=
  (forall i, exists localRule : World -> World, forall w, localRule (obs i w) = f w) /\
  (forall w, allowed reverse w (f w)) /\
  forall u v, ask u v -> Ne (out (f u)) (out (f v))

def both (_ : Bool) (w : World) := w
def limited (i : Bool) (w : World) : World := if i then w else (w.1, false)

/-- With full access, success is exactly the separation test on the chosen output. -/
theorem visible {O : Type} (reverse : Bool) (out : World -> O) :
    (exists f, Test both reverse out f) <->
    (forall u v, ask u v -> Ne (out (logbook reverse u)) (out (logbook reverse v))) := by
  constructor
  . intro h
    cases h
    rename_i f hf
    intro u v req
    have a : f u = logbook reverse u := hf.2.1 u
    have b : f v = logbook reverse v := hf.2.1 v
    rw [<- a, <- b]
    exact hf.2.2 u v req
  . intro h
    exact Exists.intro (logbook reverse) (And.intro
      (fun _ => Exists.intro (logbook reverse) (fun _ => rfl))
      (And.intro (fun _ => rfl) h))

/-- If one clerk lacks the reply, no common rule separates all requests,
even when actions are unrestricted and the entire result is published. -/
theorem blocked {O : Type} (out : World -> O) (f : World -> World)
    (common : forall i, exists g : World -> World, forall w, g (limited i w) = f w) :
    Not (forall u v, ask u v -> Ne (out (f u)) (out (f v))) := by
  intro sep
  cases common false
  rename_i g localEq
  have h : f (false,false) = f (false,true) :=
    (localEq (false,false)).symm.trans (localEq (false,true))
  exact sep (false,false) (false,true) (And.intro rfl Bool.false_ne_true) (congrArg out h)

/-- Reversing the vote changes every verdict. Neither verdict rule separates
the requested pairs. Publishing the log succeeds with full access only
among the two observation schemes shown here. -/
theorem council :
    (forall w, Ne (logbook false w).1 (logbook true w).1) /\
    (forall r, Not (exists f, Test both r Prod.fst f)) /\
    (forall r, exists f, Test both r id f) /\
    (forall r, Not (exists f, Test limited r id f)) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro w
    change Ne w.1 (!w.1)
    cases w.1 <;> decide
  . intro r
    rw [visible]
    intro sep
    exact sep (false,false) (false,true) (And.intro rfl Bool.false_ne_true) rfl
  . intro r
    rw [visible]
    intro u v req eq
    have h := congrArg Prod.snd eq
    exact req.2 h
  . intro r h
    cases h
    rename_i f hf
    exact blocked id f hf.1 hf.2.2

end Connections.Council
