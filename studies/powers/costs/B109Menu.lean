import Std

namespace B109Menu

-- Positions are time, state and step. Index 5 means identity, 3 means log.
def time (i : Nat) := i / 40
def state (i : Nat) := i / 4 % 10
def steps (i : Nat) := 2^(i % 4)

def slopeSize (t s : Nat) :=
  let base := if t = 5 \/ (t = 4 /\ s = 9) then 2 else if t = 4 then 3 else 4
  base + if s = 3 /\ Not (t = 3) then 1 else 0

-- Each pair is nominal work followed by static size.
def reduced (i : Nat) : Prod Nat Nat :=
  let B := slopeSize (time i) (state i)
  let T := if time i = 5 then 0 else 1
  let S := if state i = 5 then 0 else 1
  (2 + 2*(T+S) + steps i * (5 + 5*T + 2*B), B + T + 2*S)

def charge (axis other : Nat) := if axis = 5 then 0 else if axis = 3 then 5 else other

def literal (i : Nat) : Prod Nat Nat :=
  let rate := 44 - (if time i = 3 then 6 else 0) - (if state i = 3 then 7 else 0)
  (5 + steps i * rate, charge (time i) 8 + charge (state i) 9)

abbrev Loses (i j : Nat) :=
  ((reduced i).1 < (reduced j).1 \/ (reduced i).2 < (reduced j).2) /\
  ((literal i).1 < (literal j).1 \/ (literal i).2 < (literal j).2)

def obligations : List Nat :=
  [20,60,100,140,180,200,204,208,212,216,220,221,222,223,224,228,232,236,260,300,340,380]

def Winner (accepted : Nat -> Prop) (i : Nat) :=
  i < 400 /\ accepted i /\
    forall j : Nat, j < 400 -> Ne j i -> accepted j -> Loses i j

theorem bills :
    reduced 223 = (74,2) /\ literal 223 = (357,0) /\
    reduced 228 = (13,4) /\ literal 228 = (49,9) /\
    literal 204 = literal 228 := by decide

theorem separate : Loses 223 228 /\ Loses 228 223 := by decide

-- Membership means a resource comparison alone does not settle every test.
theorem exactList (j : Nat) (hj : j < 400) :
    Membership.mem obligations j <-> Not (Loses 223 j /\ Loses 228 j) := by
  have checked : (List.range 400).all (fun k =>
      decide (Membership.mem obligations k <-> Not (Loses 223 k /\ Loses 228 k))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked j (List.mem_range.mpr hj))

theorem winners {accepted : Nat -> Prop}
    (h : forall j : Nat, Membership.mem obligations j ->
      (accepted j <-> j = 223 \/ j = 228)) :
    Winner accepted 223 /\ Winner accepted 228 := by
  have other (j : Nat) (hj : j < 400) (ok : accepted j) :
      (j = 223 \/ j = 228) \/ (Loses 223 j /\ Loses 228 j) := by
    by_cases both : Loses 223 j /\ Loses 228 j
    case pos => exact Or.inr both
    exact Or.inl ((h j ((exactList j hj).mpr both)).mp ok)
  constructor
  next =>
    refine And.intro (by decide) (And.intro ((h 223 (by decide)).mpr (Or.inl rfl)) ?_)
    intro j hj ne ok
    exact (other j hj ok).elim (fun e => (e.resolve_left ne).symm.subst separate.1) And.left
  next =>
    refine And.intro (by decide) (And.intro ((h 228 (by decide)).mpr (Or.inr rfl)) ?_)
    intro j hj ne ok
    exact (other j hj ok).elim (fun e => (e.resolve_right ne).symm.subst separate.2) And.right

end B109Menu

#print axioms B109Menu.bills
#print axioms B109Menu.separate
#print axioms B109Menu.exactList
#print axioms B109Menu.winners
