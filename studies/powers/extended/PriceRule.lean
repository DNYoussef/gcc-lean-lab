import Anchors
import EveryPrice

namespace PriceRule
noncomputable section
open EveryCount

variable {f : Bill} {i j : Nat} {p : Real}

def crossing (b : Bill) (x y : Nat) : Real :=
  ((b y).1 - ((b x).1 : Real)) / ((b x).2 - ((b y).2 : Real))

-- Candidate i has less work but more complexity. Even negative prices
-- obey the comparison, though we use only nonnegative prices.
theorem switch (hw : (f i).1 < (f j).1) (hs : (f j).2 < (f i).2) (r : Real) :
    0 < crossing f i j /\
    (total f r i < total f r j <-> r < crossing f i j) /\
    (total f r i = total f r j <-> r = crossing f i j) /\
    (total f r j < total f r i <-> crossing f i j < r) := by
  have d : 0 < ((f i).2 : Real) - (f j).2 := sub_pos.mpr (by exact_mod_cast hs)
  unfold total crossing
  refine And.intro (div_pos (sub_pos.mpr (by exact_mod_cast hw)) d) ?_
  have l (a b : Real) (hb : 0 < b) : r < a / b <-> r * b < a := by
    have e := (eq_div_iff hb.ne').mp (rfl : a / b = a / b)
    constructor
    next =>
      intro h
      exact (mul_lt_mul_of_pos_right h hb).trans_eq e
    next =>
      intro h
      apply lt_of_not_ge
      intro hn
      exact (not_le.mpr h) (e.symm.trans_le (mul_le_mul_of_nonneg_right hn hb.le))
  have g (a b : Real) (hb : 0 < b) : a / b < r <-> a < r * b := by
    have e := (eq_div_iff hb.ne').mp (rfl : a / b = a / b)
    constructor
    next =>
      intro h
      exact e.symm.trans_lt (mul_lt_mul_of_pos_right h hb)
    next =>
      intro h
      apply lt_of_not_ge
      intro hn
      exact (not_le.mpr h) ((mul_le_mul_of_nonneg_right hn hb.le).trans_eq e)
  rw [l _ _ d, eq_div_iff d.ne', g _ _ d]
  constructor
  next => constructor <;> intro h <;> linarith only [h]
  constructor <;> constructor <;> intro h <;> linarith only [h]

theorem strict (hp : 0 < p) (h : Anchors.Dom (fun k => (f k).1) (fun k => (f k).2) i j) :
    total f p i < total f p j := by
  have w : ((f i).1:Real) <= (f j).1 := by exact_mod_cast h.1
  have s : ((f i).2:Real) <= (f j).2 := by exact_mod_cast h.2.1
  unfold total
  rcases h.2.2 with a | b
  next => exact add_lt_add_of_lt_of_le (by exact_mod_cast a) (mul_le_mul_of_nonneg_left s hp.le)
  next => exact add_lt_add_of_le_of_lt w (mul_lt_mul_of_pos_left (by exact_mod_cast b) hp)

-- One screen preserves the frontier and every positive-price optimum.
theorem screen {pass keep anchor : Nat -> Prop}
    (good : forall a, anchor a -> pass a /\ keep a)
    (hide : forall y, pass y -> Not (keep y) -> exists a, anchor a /\ Dom f a y) :
    Anchors.Front (fun k => (f k).1) (fun k => (f k).2) pass =
      Anchors.Front (fun k => (f k).1) (fun k => (f k).2) (fun k => pass k /\ keep k) /\
    forall r : Real, 0 < r -> Optimal f pass r = Optimal f (fun k => pass k /\ keep k) r := by
  refine And.intro (Anchors.suppress good hide) ?_
  intro r hr
  funext k
  apply propext
  constructor
  next =>
    intro best
    refine And.intro (And.intro best.1 ?_) (fun y h => best.2 y h.1)
    by_contra hk
    apply Exists.elim (hide k best.1 hk)
    intro a hcut
    have ha := hcut.1
    have da := hcut.2
    exact (not_lt.mpr (best.2 a (good a ha).1)) (strict (f:=f) hr da)
  next =>
    intro best
    refine And.intro best.1.1 ?_
    intro y hy
    by_cases kept : keep y
    next => exact best.2 y (And.intro hy kept)
    next =>
      apply Exists.elim (hide y hy kept)
      intro a hcut
      have ha := hcut.1
      have da := hcut.2
      exact (best.2 a (good a ha)).trans (strict (f:=f) hr da).le

theorem crossings : crossing reduced 57 455 = 17 /\ crossing literal 57 455 = 176/9 := by
  unfold crossing
  rw [bills.1,bills.2.1,bills.2.2.1,bills.2.2.2]
  norm_num

theorem at18 {accepted : Nat -> Prop}
    (h : forall k : Nat, Membership.mem obligations k -> (accepted k <-> k = 57 \/ k = 455))
    (k : Nat) :
    (Optimal reduced accepted 18 k <-> k = 455) /\
    (Optimal literal accepted 18 k <-> k = 57) := by
  rw [(optima (p:=18) h (by norm_num) k).1, (optima (p:=18) h (by norm_num) k).2]
  norm_num
end
end PriceRule

#print axioms PriceRule.switch
#print axioms PriceRule.strict
#print axioms PriceRule.screen
#print axioms PriceRule.crossings
#print axioms PriceRule.at18
