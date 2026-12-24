import Std

/-! Worst-case error when two specialists must agree on a sum of two counts. -/
namespace Connections.CollectiveObservation

variable {M : Type}

def count (a b : Nat) (x : Bool) := if x then b else a

def fits (answer truth r : Nat) := answer <= truth + r /\ truth <= answer + r

/-- Each specialist gets a private bit and the same public message.
The first output must equal the second in all four possible worlds. -/
def Agree (a b r : Nat) (msg : Bool -> Bool -> M) :=
  exists left right : Bool -> M -> Nat, forall x y,
    left x (msg x y) = right y (msg x y) /\
    fits (left x (msg x y)) (count a b x + count a b y) r

/-- Without a message, agreement links the two opposite corners via a mixed world. -/
theorem silent (a b r : Nat) (order : a <= b) :
    Agree a b r (fun _ _ => ()) <-> b <= a + r := by
  constructor
  . intro h
    cases h with
    | intro left rest =>
      cases rest with
      | intro right l =>
        have p := l false false
        have q := l true false
        have t := l true true
        simp only [fits,count,Bool.false_eq_true,if_false,if_true] at p q t
        omega
  . intro h
    refine Exists.intro (fun _ _ => a+b) (Exists.intro (fun _ _ => a+b) ?_)
    intro x y
    cases x <;> cases y <;> refine And.intro rfl (And.intro ?_ ?_) <;> dsimp [count] <;> omega

/-- Even an arbitrary message alphabet cannot improve the sender's information. -/
theorem senderBound (a b r : Nat) (msg : Bool -> M)
    (ok : Agree a b r (fun x _ => msg x)) : b <= a + 2*r := by
  cases ok with
  | intro left rest =>
    cases rest with
    | intro right l =>
      have p := (l false false).2
      have q := (l false true).2
      simp [fits,count] at p q
      omega

/-- Sending the first bit attains the bound, including odd count differences. -/
theorem oneWay (a b r : Nat) (order : a <= b) :
    Agree a b r (fun x _ => x) <-> b <= a + 2*r := by
  constructor
  . exact senderBound a b r id
  . intro h
    refine Exists.intro (fun x _ => count a b x + (a+b)/2)
      (Exists.intro (fun _ m => count a b m + (a+b)/2) ?_)
    intro x y
    cases x <;> cases y <;> refine And.intro rfl (And.intro ?_ ?_) <;> dsimp [count] <;> omega

/-- An informed source can publish only whether the bits differ.
Each observer then reconstructs the other bit. -/
theorem parity (a b : Nat) : Agree a b 0 xor := by
  refine Exists.intro (fun x m => count a b x + count a b (xor x m))
    (Exists.intro (fun y m => count a b (xor y m) + count a b y) ?_)
  intro x y
  cases x <;> cases y <;> simp [fits]

/-- Apply the two-copy calculation without evaluating the lower count. -/
theorem seven (a b r : Nat) (gap : a + 71850564528600 = b) :
    (Agree a b r (fun _ _ => ()) <-> 71850564528600 <= r) /\
    (Agree a b r (fun x _ => x) <-> 35925282264300 <= r) /\
    Agree a b 0 xor := by
  have order : a <= b := by omega
  rw [silent _ _ _ order, oneWay _ _ _ order]
  refine And.intro ?_ (And.intro ?_ (parity a b)) <;> constructor <;> intro h <;> omega

def report {M : Type} (msg : Bool -> Bool -> M) (i : Bool) (w : Prod Bool Bool) :=
  (if i then w.1 else w.2, msg w.1 w.2)

/-- Unfold the common-action requirement into one decoder per specialist.
Both implications preserve the same pointwise error allowance. -/
theorem commonPolicy {M : Type} (a b r : Nat) (msg : Bool -> Bool -> M) :
    Agree a b r msg <->
    exists policy : Prod Bool Bool -> Nat,
      (forall i : Bool, exists rule : Prod Bool M -> Nat,
        forall w, rule (report msg i w) = policy w) /\
      forall w, fits (policy w) (count a b w.1 + count a b w.2) r := by
  constructor
  . intro ok
    cases ok with
    | intro left rest =>
      cases rest with
      | intro right h =>
        refine Exists.intro (fun w => left w.1 (msg w.1 w.2)) (And.intro ?_ ?_)
        . intro i
          cases i with
          | true => exact Exists.intro (fun p => left p.1 p.2) (fun _ => rfl)
          | false => exact Exists.intro (fun p => right p.1 p.2) (fun w => (h w.1 w.2).1.symm)
        . exact fun w => (h w.1 w.2).2
  . intro h
    cases h with
    | intro policy both =>
      cases both with
      | intro rules accurate =>
        cases rules true with
        | intro left hl =>
          cases rules false with
          | intro right hr =>
            refine Exists.intro (fun x m => left (x,m)) (Exists.intro (fun y m => right (y,m)) ?_)
            intro x y
            have fit := accurate (x,y)
            rw [<- hl (x,y)] at fit
            exact And.intro ((hl (x,y)).trans (hr (x,y)).symm) fit

end Connections.CollectiveObservation
