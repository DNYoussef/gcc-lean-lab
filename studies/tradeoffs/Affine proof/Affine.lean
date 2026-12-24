import Measurements
import Tradeoffs
open Tradeoffs

-- Stored endpoints are multiples of 2^-53. The exact integral of
-- 1+x/4 is (b-a)*(1+(a+b)/8). Use units of 2^-109 throughout.
def exactRef : Nat := (right53-left53)*(8*2^53+left53+right53)
def oldRef : Nat := recorded53*2^56
def distance (ref : Nat) (t : Trial) := (t.estimate*2^55-ref)+(ref-t.estimate*2^55)

def score (ref : Nat) (t : Trial) (i : Fin 3) : Nat :=
  if i = 0 then t.work else if i = 1 then distance ref t else t.size

def legal (t : Trial) := List.Mem t trials
def wins (ref i : Nat) := exists t, And (Strong legal (score ref) t) (t.id = i)

def passes (ref : Nat) (x : Trial) :=
  trials.all fun y => decide (y = x) || x.work < y.work ||
    distance ref x < distance ref y || x.size < y.size

theorem coverage : trials.map Trial.id = List.range 85 := by decide +kernel

theorem criterionFor (ref : Nat) (x : Trial) (hx : legal x) :
    passes ref x = true <-> Strong legal (score ref) x := by
  simp only [passes, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  constructor
  case mp =>
    intro h
    refine And.intro hx ?_
    intro y hy ne
    have loss := (h y hy).resolve_left ne
    simpa [Loses, score, Fin.exists_fin_succ] using loss
  case mpr =>
    intro h y hy
    by_cases eq : y = x
    case pos => exact Or.inl eq
    apply Or.inr
    simpa [Loses, score, Fin.exists_fin_succ] using h.2 y hy eq

def ids (ref : Nat) := (trials.filter (passes ref)).map Trial.id

theorem classify (ref i : Nat) : wins ref i <-> Membership.mem (ids ref) i := by
  unfold ids
  rw [List.mem_map]
  constructor
  case mp =>
    intro h
    apply h.elim
    intro t ht
    exact Exists.intro t (And.intro (List.mem_filter.mpr (And.intro ht.1.1
      ((criterionFor ref t ht.1.1).mpr ht.1))) ht.2)
  case mpr =>
    intro h
    apply h.elim
    intro t ht
    have p := List.mem_filter.mp ht.1
    exact Exists.intro t (And.intro ((criterionFor ref t p.1).mp p.2) ht.2)

set_option maxHeartbeats 6000000
theorem recorded : ids oldRef = [30] := by decide +kernel
theorem corrected : ids exactRef = [30,70] := by decide +kernel

theorem comparison :
    left53 < right53 /\
    exactRef = 378621881276167533950101273412895 /\
    trials[30]? = some (trial 30 (2*recorded53) 27 0) /\
    trials[70]? = some (trial 70 (2*(recorded53+1)) 75 18) /\
    exactRef - oldRef = 39721748713407775 /\
    (recorded53+1)*2^56 - exactRef = 32335845324520161 /\
    oldRef + 2^55 < exactRef /\ exactRef < oldRef + 2^56 := by decide +kernel

theorem falseScreen :
    Membership.mem cut 70 /\ Not (Membership.mem cut 30) /\
    wins exactRef 70 /\ Not (wins oldRef 70) /\ wins exactRef 30 /\ wins oldRef 30 := by
  simp only [classify, recorded, corrected]
  decide +kernel

theorem rejectWrongList : Not (ids exactRef = [30]) := by
  fail_if_success
    have : ids exactRef = [30] := by decide +kernel
  rw [corrected]
  decide

#print axioms coverage
#print axioms comparison
#print axioms recorded
#print axioms corrected
#print axioms falseScreen
#print axioms rejectWrongList
