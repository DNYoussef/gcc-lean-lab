import B109Menu

namespace Exhaustion
open B109Menu
abbrev Bill := Nat -> Prod Nat Nat
abbrev Dominates (f : Bill) (i j : Nat) :=
  (f i).1 <= (f j).1 /\ (f i).2 <= (f j).2 /\
  ((f i).1 < (f j).1 \/ (f i).2 < (f j).2)

def Front (f : Bill) (ok : Nat -> Prop) (j : Nat) :=
  j < 400 /\ ok j /\ forall i : Nat, i < 400 -> ok i -> Not (Dominates f i j)

def small : List Nat := [200,204,208,216,220,221,222,223,224,228,232,236]
def extra : List Nat :=
  [12,21,22,52,61,62,92,101,102,120,124,128,132,136,141,142,143,144,148,152,156,
   172,181,182,213,214,215,252,261,262,292,301,302,332,341,342,372,381,382]

abbrev Uncovered (f : Bill) (i : Nat) :=
  Not (Dominates f 223 i \/ Dominates f 228 i)

abbrev Tests (i : Nat) :=
  (Uncovered reduced i <-> Membership.mem small i) /\
  (Membership.mem small i -> Membership.mem obligations i) /\
  (Uncovered literal i <-> Membership.mem obligations i \/ Membership.mem extra i) /\
  (Membership.mem extra i -> Not (Membership.mem obligations i))

theorem lists (i : Nat) (hi : i < 400) : Tests i := by
  have h : (List.range 400).all (fun j => decide (Tests j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

variable {ok : Nat -> Prop}

private theorem complete (f : Bill)
    (a : Winner ok 223) (b : Winner ok 228)
    (miss : forall i, i < 400 -> ok i -> Uncovered f i -> i = 223 \/ i = 228)
    (loss : forall i j, Loses i j -> (f i).1 < (f j).1 \/ (f i).2 < (f j).2)
    (j : Nat) : Front f ok j <-> j = 223 \/ j = 228 := by
  have keep (x : Nat) (w : Winner ok x) : Front f ok x := by
    refine And.intro w.1 (And.intro w.2.1 ?_)
    intro i hi good dom
    by_cases e : i = x
    case pos => subst i; exact dom.2.2.elim (Nat.lt_irrefl _) (Nat.lt_irrefl _)
    exact (loss x i (w.2.2 i hi e good)).elim (Nat.not_lt.mpr dom.1) (Nat.not_lt.mpr dom.2.1)
  constructor
  next =>
    intro h
    exact miss j h.1 h.2.1 (fun d => d.elim (h.2.2 223 a.1 a.2.1) (h.2.2 228 b.1 b.2.1))
  next =>
    intro h
    rcases h with rfl | rfl
    exact keep _ a
    exact keep _ b

variable (h : forall j : Nat, Membership.mem obligations j ->
  (ok j <-> j = 223 \/ j = 228))
include h

theorem reducedFront (j : Nat) : Front reduced ok j <-> j = 223 \/ j = 228 := by
  refine complete reduced (winners h).1 (winners h).2 ?_ (fun _ _ d => d.1) j
  intro i hi good u
  have facts := lists i hi
  exact (h i (facts.2.1 (facts.1.mp u))).mp good

theorem literalFront (reject : forall i, Membership.mem extra i -> Not (ok i))
    (j : Nat) : Front literal ok j <-> j = 223 \/ j = 228 := by
  refine complete literal (winners h).1 (winners h).2 ?_ (fun _ _ d => d.2) j
  intro i hi good u
  exact ((lists i hi).2.2.1.mp u).elim (fun old => (h i old).mp good)
    (fun new => False.elim (reject i new good))

end Exhaustion

#print axioms Exhaustion.lists
#print axioms Exhaustion.reducedFront
#print axioms Exhaustion.literalFront
