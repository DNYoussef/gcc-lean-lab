import B109Menu

namespace EveryCount

abbrev Bill := Nat -> Prod Nat Nat
def time (i : Nat) := i % 100 / 10
def state (i : Nat) := i % 100 % 10
def steps (i : Nat) := i / 100 + 1

theorem encode {t s n : Nat} (ht : t < 10) (hs : s < 10) (hn : 0 < n) :
    let i := 100*(n-1)+t*10+s
    time i = t /\ state i = s /\ steps i = n := by
  dsimp [time,state,steps]
  omega

def reducedAt (t s n : Nat) : Prod Nat Nat :=
  let B := B109Menu.slopeSize t s
  let T := if t = 5 then 0 else 1
  let S := if s = 5 then 0 else 1
  (2 + 2*(T+S) + n * (5 + 5*T + 2*B), B + T + 2*S)

def literalAt (t s n : Nat) : Prod Nat Nat :=
  let rate := 44 - (if t = 3 then 6 else 0) - (if s = 3 then 7 else 0)
  (5 + n * rate, B109Menu.charge t 8 + B109Menu.charge s 9)

def reduced (i : Nat) := reducedAt (time i) (state i) (steps i)
def literal (i : Nat) := literalAt (time i) (state i) (steps i)

def obligations : List Nat :=
  [3,5,13,15,23,25,30,31,32,33,34,35,36,37,38,39,43,45,50,51,52,53,54,55,56,57,58,59,
   63,65,73,75,83,85,93,95,105,115,125,135,145,153,155,165,175,185,195,205,215,225,
   235,245,253,255,265,275,285,295,305,315,325,335,345,353,355,365,375,385,395,435,453,455]

def fresh : List Nat := [205,215,225,235,245,253,255,265,275,285,295,435,453,455]

-- This translation is used only for counts 1, 2 and 4.
def oldIndex (i : Nat) := 4*(i%100) + (if i/100 = 0 then 0 else if i/100 = 1 then 1 else 2)

abbrev Old (i : Nat) :=
  (steps i = 1 \/ steps i = 2 \/ steps i = 4) /\
  oldIndex i < 400 /\
  B109Menu.time (oldIndex i) = time i /\ B109Menu.state (oldIndex i) = state i /\
  B109Menu.steps (oldIndex i) = steps i /\
  B109Menu.reduced (oldIndex i) = reduced i /\ B109Menu.literal (oldIndex i) = literal i

theorem partition (i : Nat) (hi : Membership.mem obligations i) :
    Membership.mem fresh i \/ Old i := by
  have tab : obligations.all (fun j => decide (Membership.mem fresh j \/ Old j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tab i hi)

theorem bills : reduced 57 = (13,4) /\ reduced 455 = (47,2) /\
    literal 57 = (49,9) /\ literal 455 = (225,0) := by decide

abbrev Dom (f : Bill) (i j : Nat) :=
  (f i).1 <= (f j).1 /\ (f i).2 <= (f j).2 /\
    ((f i).1 < (f j).1 \/ (f i).2 < (f j).2)
abbrev Covered (f : Bill) (i : Nat) := Dom f 57 i \/ Dom f 455 i
def Front (f : Bill) (accepted : Nat -> Prop) (j : Nat) :=
  accepted j /\ forall i, accepted i -> Not (Dom f i j)

private theorem finite (j : Nat) (hj : j < 600) :
    Membership.mem obligations j <-> Not (Covered reduced j /\ Covered literal j) := by
  have tab : (List.range 600).all (fun i => decide
      (Membership.mem obligations i <-> Not (Covered reduced i /\ Covered literal i))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tab j (List.mem_range.mpr hj))

private theorem extend {f : Bill} {k j : Nat}
    (h : Covered f k) (w : (f k).1 <= (f j).1) (z : (f k).2 = (f j).2) :
    Covered f j := by
  have nextRow (i : Nat) (d : Dom f i k) : Dom f i j := by
    unfold Dom at *
    omega
  exact h.imp (nextRow 57) (nextRow 455)

theorem coverage (j : Nat) (hj : Not (Membership.mem obligations j)) :
    Covered reduced j /\ Covered literal j := by
  by_cases early : j < 600
  next => exact Classical.byContradiction (fun bad => hj ((finite j early).mpr bad))
  let k := 500 + j%100
  have kt : time k = time j := by unfold time k; omega
  have ks : state k = state j := by unfold state k; omega
  have kn : steps k <= steps j := by unfold steps k; omega
  have bound : k < 600 := by unfold k; omega
  have small : obligations.all (fun i => decide (i < 500)) = true := by decide +kernel
  have out : Not (Membership.mem obligations k) := by
    intro a
    have lt : k < 500 := of_decide_eq_true (List.all_eq_true.mp small k a)
    unfold k at lt
    omega
  have base : Covered reduced k /\ Covered literal k :=
    Classical.byContradiction (fun bad => out ((finite k bound).mpr bad))
  constructor
  next =>
    apply extend base.1
    next =>
      unfold reduced
      rw [kt,ks]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ kn) _
    next => unfold reduced; rw [kt,ks]; rfl
  next =>
    apply extend base.2
    next =>
      unfold literal
      rw [kt,ks]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ kn) _
    next => unfold literal; rw [kt,ks]; rfl

variable {accepted : Nat -> Prop}
variable (h : forall i : Nat, Membership.mem obligations i ->
  (accepted i <-> i = 57 \/ i = 455))
include h

theorem acceptGoals : accepted 57 /\ accepted 455 :=
  And.intro ((h 57 (by decide)).mpr (Or.inl rfl)) ((h 455 (by decide)).mpr (Or.inr rfl))

theorem rest (j : Nat) (ok : accepted j) :
    (j = 57 \/ j = 455) \/ (Covered reduced j /\ Covered literal j) := by
  by_cases inside : Membership.mem obligations j
  next => exact Or.inl ((h j inside).mp ok)
  exact Or.inr (coverage j inside)

private theorem pair (f : Bill) (a : Not (Covered f 57)) (b : Not (Covered f 455))
    (select : forall i, Covered reduced i /\ Covered literal i -> Covered f i) (j : Nat) :
    Front f accepted j <-> j = 57 \/ j = 455 := by
  have yes := acceptGoals h
  constructor
  next =>
    intro win
    apply (rest h j win.1).elim id
    intro d
    exact False.elim ((select j d).elim (win.2 57 yes.1) (win.2 455 yes.2))
  next =>
    intro e
    have nj : Not (Covered f j) := by
      rcases e with rfl | rfl
      exact a
      exact b
    refine And.intro (e.elim (fun eq => eq.symm.subst yes.1) (fun eq => eq.symm.subst yes.2)) ?_
    intro i hi dom
    apply nj
    have trans (x : Nat) (d : Dom f x i) : Dom f x j := by
      unfold Dom at d dom
      unfold Dom
      omega
    apply (rest h i hi).elim
    next =>
      intro eq
      rcases eq with rfl | rfl
      exact Or.inl dom
      exact Or.inr dom
    next => exact fun c => (select i c).imp (trans 57) (trans 455)

theorem frontiers (j : Nat) :
    (Front reduced accepted j <-> j = 57 \/ j = 455) /\
    (Front literal accepted j <-> j = 57 \/ j = 455) :=
  And.intro (pair h reduced (by decide) (by decide) (fun _ d => d.1) j)
    (pair h literal (by decide) (by decide) (fun _ d => d.2) j)

end EveryCount

#print axioms EveryCount.encode
#print axioms EveryCount.partition
#print axioms EveryCount.bills
#print axioms EveryCount.coverage
#print axioms EveryCount.acceptGoals
#print axioms EveryCount.rest
#print axioms EveryCount.frontiers
