import Cut

namespace ClockBlock

abbrev Key := Prod Nat Nat

def anchor : Key := (1,1)

def Block (k : Key) :=
  (86 <= k.1 /\ k.1 <= 89 \/ 96 <= k.1 /\ k.1 <= 99) /\
  1 <= k.2 /\ k.2 <= 128

def keep (k : Key) := Not (Block k)

-- One ppm is 1000000 * unit. Use an exact common denominator.
structure Evidence where
  valid : Key -> Prop
  work : Bool -> Key -> Nat
  size : Bool -> Key -> Nat
  loss : Key -> Nat
  unit : Nat
  positive : 0 < unit
  retained : valid anchor
  upper : loss anchor <= 108745 * unit
  lower : forall k, valid k -> Block k -> 116024 * unit <= loss k
  one : forall k, valid k -> Block k -> k.2 = 1 -> 22000000 * unit <= loss k
  base : forall b, work b anchor = (if b then 15 else 49) /\
    size b anchor = (if b then 5 else 17)
  costs : forall b k, valid k -> Block k ->
    work b k = (if b then 6 + 18*k.2 else 5 + 44*k.2) /\
    size b k = (if b then 7 else 17)

variable (e : Evidence) (b : Bool)

def pass (k : Key) := e.valid k /\ e.loss k <= 1000000 * e.unit

def credit (floor : Bool) (k : Key) :=
  if floor then max (1000000 * e.unit) (e.loss k) else e.loss k

theorem compareKey (k : Key) (h : e.valid k) (cut : Block k) :
    e.work b anchor <= e.work b k /\ e.size b anchor <= e.size b k /\
    e.loss anchor < e.loss k /\ pass e anchor /\
    (e.work b anchor < e.work b k \/ 1000000 * e.unit < e.loss k) := by
  have a := e.base b
  have c := e.costs b k h cut
  have d := e.lower k h cut
  have f := e.one k h cut
  have g := e.upper
  have i := e.positive
  have j := cut.2.1
  clear cut
  refine And.intro ?_ (And.intro ?_ (And.intro (by omega)
    (And.intro (And.intro e.retained (by omega)) ?_)))
  all_goals
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at a c <;> omega

theorem frontiers (floor : Bool) (x : Key) :
    Cut.Front e.valid (Cut.Dom (e.work b) (e.size b) (credit e floor)) x <->
    Cut.Front (fun k => e.valid k /\ keep k)
      (Cut.Dom (e.work b) (e.size b) (credit e floor)) x := by
  apply Cut.pareto
  intro k hk gone
  have h := compareKey e b k hk (Classical.byContradiction gone)
  refine Exists.intro anchor (And.intro e.retained (And.intro (by unfold keep Block anchor; decide) ?_))
  cases floor <;> simp [Cut.Dom, credit] <;> omega

-- Multiplying a rational price by its positive denominator preserves ties.
def price (den num : Nat) (k : Key) := den * e.work b k + num * e.size b k

theorem cheapest (den num : Nat) (pos : 0 < den) (x : Key) :
    Cut.Front (pass e) (fun y z => price e b den num y < price e b den num z) x <->
    Cut.Front (fun k => pass e k /\ keep k)
      (fun y z => price e b den num y < price e b den num z) x := by
  apply Cut.prices
  intro k hk gone
  have h := compareKey e b k hk.1 (Classical.byContradiction gone)
  have lt := h.2.2.2.2.resolve_right (Nat.not_lt_of_le hk.2)
  refine Exists.intro anchor (And.intro h.2.2.2.1 (And.intro (by unfold keep Block anchor; decide) ?_))
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt pos)
    (Nat.mul_le_mul_left num h.2.1)

#print axioms compareKey
#print axioms frontiers
#print axioms cheapest
end ClockBlock
