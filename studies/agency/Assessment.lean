import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Assessment

-- A bid avoids the one assessment. The bidder retains a specified
-- fraction of gross income even on failure. These are modeling choices.
def surplus (gross keep p prize loss : Real) : Real :=
  gross - (keep * gross + p * prize - (1 - p) * loss)

theorem incidence (gross keep p prize loss charge : Real) :
    keep*gross + p*prize - (1-p)*loss < gross - charge <->
    charge < surplus gross keep p prize loss := by
  unfold surplus
  constructor <;> intro h <;> linarith

theorem sunk (gross keep p prize loss charge : Real) :
    keep*gross + p*prize - (1-p)*loss - charge < gross - charge <->
    0 < surplus gross keep p prize loss := by
  unfold surplus
  constructor <;> intro h <;> linarith

-- A common charge must work in all histories.
theorem across {H : Type} (m : H -> Real) (low charge : Real)
    (bound : forall h, low <= m h) (attain : exists h, m h = low) :
    (forall h, charge < m h) <-> charge < low := by
  apply Exists.elim attain
  intro h eh
  exact Iff.intro (fun good => by rw [<- eh]; exact good h) (fun hp h' => lt_of_lt_of_le hp (bound h'))

structure Bounds where
  a : Real
  b : Real
  c : Real
  ab : Real
  ac : Real
  bc : Real
  abc : Real

def Good (m : Bounds) (x y z : Real) : Prop :=
  0 <= x /\ 0 <= y /\ 0 <= z /\
  x < m.a /\ y < m.b /\ z < m.c /\
  x + y < m.ab /\ x + z < m.ac /\ y + z < m.bc /\ x + y + z < m.abc

def Covers (m : Bounds) (t : Real) : Prop :=
  t < m.abc /\ t < m.a + m.b + m.c /\
  t < m.a + m.bc /\ t < m.b + m.ac /\ t < m.c + m.ab /\
  t < m.ab + m.ac /\ t < m.ab + m.bc /\ t < m.ac + m.bc /\
  2*t < m.ab + m.ac + m.bc

theorem necessary (m : Bounds) (x y z : Real) (h : Good m x y z) :
    Covers m (x+y+z) := by
  unfold Good at h
  unfold Covers
  repeat' apply And.intro
  all_goals linarith

theorem splitSum (a b c d t : Real) (left : a < b) (right : c < d)
    (lo : a+c < t) (hi : t < b+d) :
    exists x y : Real, a < x /\ x < b /\ c < y /\ y < d /\ x + y = t := by
  have gap : max a (t-d) < min b (t-c) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact And.intro (And.intro left (by linarith)) (And.intro (by linarith) (by linarith))
  apply Exists.elim (exists_between gap)
  intro x inter
  have hx := inter.1
  have hy := inter.2
  rw [max_lt_iff] at hx
  rw [lt_min_iff] at hy
  refine Exists.intro x (Exists.intro (t-x) ?_)
  exact And.intro hx.1 (And.intro hy.1 (And.intro (by linarith) (And.intro (by linarith) (by ring))))

theorem threeIntervals (a b c x y z t : Real)
    (ha : a < x) (hb : b < y) (hc : c < z)
    (lo : a+b+c < t) (hi : t < x+y+z) :
    exists u v w : Real, a < u /\ u < x /\ b < v /\ v < y /\ c < w /\ w < z /\ u+v+w=t := by
  apply Exists.elim (splitSum (a+b) (x+y) c z t (by linarith) hc lo hi)
  intro r hr
  apply Exists.elim hr
  intro w hw
  apply Exists.elim (splitSum a x b y r ha hb hw.1 hw.2.1)
  intro u hu
  apply Exists.elim hu
  intro v hv
  refine Exists.intro u (Exists.intro v (Exists.intro w ?_))
  repeat' apply And.intro
  all_goals linarith

def Positive (m : Bounds) : Prop :=
  0 < m.a /\ 0 < m.b /\ 0 < m.c /\ 0 < m.ab /\ 0 < m.ac /\ 0 < m.bc /\ 0 < m.abc

theorem sufficient (m : Bounds) (t : Real) (pos : Positive m) (ht : 0 <= t)
    (h : Covers m t) : exists x y z : Real, Good m x y z /\ x+y+z = t := by
  unfold Positive at pos
  unfold Covers at h
  rcases eq_or_lt_of_le ht with e | hpos
  . refine Exists.intro 0 (Exists.intro 0 (Exists.intro 0 ?_))
    unfold Good
    repeat' apply And.intro
    all_goals linarith
  have ha : max 0 (t-m.bc) < m.a := by rw [max_lt_iff]; constructor <;> linarith
  have hb : max 0 (t-m.ac) < m.b := by rw [max_lt_iff]; constructor <;> linarith
  have hc : max 0 (t-m.ab) < m.c := by rw [max_lt_iff]; constructor <;> linarith
  have lo : max 0 (t-m.bc) + max 0 (t-m.ac) + max 0 (t-m.ab) < t := by
    simp only [add_max, max_add, max_lt_iff]
    repeat' apply And.intro
    all_goals linarith
  apply Exists.elim (threeIntervals _ _ _ _ _ _ t ha hb hc lo h.2.1)
  intro x hx
  apply Exists.elim hx
  intro y hy
  apply Exists.elim hy
  intro z hz
  simp only [max_lt_iff] at hz
  refine Exists.intro x (Exists.intro y (Exists.intro z ?_))
  unfold Good
  repeat' apply And.intro
  all_goals linarith

theorem feasible (m : Bounds) (t : Real) (pos : Positive m) (ht : 0 <= t) :
    (exists x y z : Real, Good m x y z /\ x+y+z = t) <-> Covers m t := by
  refine Iff.intro ?_ (sufficient m t pos ht)
  intro e
  apply Exists.elim e
  intro x hx
  apply Exists.elim hx
  intro y hy
  apply Exists.elim hy
  intro z hz
  rw [<- hz.2]
  exact necessary m x y z hz.1

-- The same fee limits apply to the portion avoided by the bid.
theorem avoidable (gross keep p prize loss bill fraction : Real) :
    keep*gross + p*prize - (1-p)*loss - (1-fraction)*bill < gross - bill <->
    fraction*bill < surplus gross keep p prize loss := by
  unfold surplus
  constructor <;> intro h <;> linarith

-- Inputs are minima across finitely many states in the four-date example.
-- The enumeration in assessment.py derives each from the game.
def route : Bounds :=
  {a := 2/3, b := 97/60, c := 4, ab := 87/32, ac := 177/32, bc := 2383/356, abc := 63/16}

def last : Bounds :=
  {a := 2/3, b := 97/60, c := 4, ab := 1961/412, ac := 551/90,
   bc := 2383/356, abc := 4345/436}

theorem routeLimit (t : Real) (ht : 0 <= t) :
    (exists x y z : Real, Good route x y z /\ x+y+z = t) <-> t < 63/16 := by
  rw [feasible _ _ (by norm_num [Positive, route]) ht]
  dsimp [Covers, route]
  constructor
  . intro h
    exact h.1
  . intro h
    repeat' apply And.intro
    all_goals linarith

theorem lastLimit (t : Real) (ht : 0 <= t) :
    (exists x y z : Real, Good last x y z /\ x+y+z = t) <-> t < 377/60 := by
  rw [feasible _ _ (by norm_num [Positive, last]) ht]
  dsimp [Covers, last]
  constructor
  . intro h
    linarith
  . intro h
    repeat' apply And.intro
    all_goals linarith

theorem equalLimit (t : Real) (ht : 0 <= t) :
    Good route (t/3) (t/3) (t/3) <-> t < 2 := by
  dsimp [Good, route]
  constructor
  . intro h
    linarith
  . intro h
    repeat' apply And.intro
    all_goals linarith

theorem terminalExample : Good last (1/2) 1 (5/2) := by
  norm_num [Good, last]

theorem avoidableLimit (f : Real) (hf : 0 <= f) :
    (exists x y z : Real, Good route x y z /\ x+y+z = 4*f) <-> f < 63/64 := by
  rw [routeLimit _ (by linarith)]
  constructor <;> intro h <;> linarith

theorem multipolarOffer :
    surplus (38+29+28) (3/4) (22/32) 37 (3*6) = 63/16 := by
  norm_num [surplus]

-- Two overlapping pairs can be decisive when charges must be nonnegative.
def overlap : Bounds :=
  {a := 5, b := 5, c := 5, ab := 3, ac := 3, bc := 8, abc := 9}

theorem overlappingPairs :
    Not (exists x y z : Real, Good overlap x y z /\ x+y+z = 13/2) := by
  rw [feasible _ _ (by norm_num [Positive, overlap]) (by norm_num)]
  norm_num [Covers, overlap]

end Assessment
