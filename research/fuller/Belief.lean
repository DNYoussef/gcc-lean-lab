import Information

/-! Predictive distinctions, Bayesian ranking and binary decisions.
Use actual possible futures as labels. Frequency weights are separate
from the number of labels, and may depend on the earlier record. -/
set_option autoImplicit false
namespace Fuller.Belief
open Synergetics Synergetics.Vacancy Synergetics.Vacancy.Twist
open Fuller.Information

abbrev Packet (k : Nat) := Fin k -> Bool

/-- Fixed-length answer for a given prior record. Labels are the distinct
possible predictions in that record, not the underlying configurations. -/
def Enough (Y : Type) (k : Nat) : Prop :=
  Exists fun send : Y -> Packet k => Exists fun read : Packet k -> Y =>
    Function.LeftInverse read send

theorem capacity (Y : Type) [Fintype Y] [Nonempty Y] (k : Nat) :
    Enough Y k <-> Fintype.card Y <= 2^k := by
  have card : Fintype.card (Packet k) = 2^k := by simp [Packet]
  rw [<- card]
  constructor
  . intro h
    cases h
    rename_i send h
    cases h
    rename_i read inv
    exact Fintype.card_le_of_injective send inv.injective
  . intro h
    have inj := Function.Embedding.nonempty_of_card_le h
    cases inj
    rename_i f
    exact Exists.intro f (Exists.intro (Function.invFun f)
      (Function.leftInverse_invFun f.injective))

/-- With the old record available, one new bit is necessary and sufficient
to recover all rounds for compatible placements. The constructed decoder
uses predict_all and ignores its old-record argument. -/
theorem crystal_bits {m a s : Nat} (e : Valid m a s) (k : Nat) :
    (Exists fun send : FCC.Point -> FCC.Point -> Packet k =>
      Exists fun read : Prior m -> Packet k -> Nat -> Nat =>
        forall u v, Compatible m a u v ->
          read (prior m u v) (send u v) = deletedPair m u v) <-> 1 <= k := by
  constructor
  . intro h
    by_contra! small
    have z : k = 0 := by omega
    subst k
    cases h
    rename_i send h
    cases h
    rename_i read hr
    apply no_prediction e
    refine Exists.intro (fun r => read r (fun _ => false) (first m)) ?_
    intro u v huv
    have eq : send u v = fun _ => false := by funext i; exact Fin.elim0 i
    have ok := hr u v huv
    rw [eq] at ok
    exact congrFun ok (first m)
  . intro hk
    refine Exists.intro (fun u v _ => bit m a u v)
      (Exists.intro (fun _ b => forecast m a (b (Fin.mk 0 hk))) ?_)
    exact fun u v h => predict_all e h

/-- Normalize the two nonnegative joint masses. The theorems below
require positive evidence where the quotient is used as a probability. -/
noncomputable def share (x y : Real) := x / (x+y)

theorem rank (x y : Real) (h : 0 < x+y) :
    share y x < share x y <-> y < x := by
  unfold share
  rw [add_comm y x]
  exact div_lt_div_iff_of_pos_right h

theorem common_evidence (x y c : Real) (hc : 0 < c) :
    share (x*c) (y*c) = share x y := by
  unfold share
  rw [<- add_mul,mul_div_mul_right _ _ hc.ne']

theorem uncertain (x y : Real) (hx : 0 < x) (hy : 0 < y) :
    0 < share x y /\ share x y < 1 := by
  have h := add_pos hx hy
  unfold share
  exact And.intro (div_pos hx h) ((div_lt_one h).mpr (by linarith))

/-- For prior weights p and 1-p, evidence raises belief in the first
hypothesis exactly when its likelihood is greater under that hypothesis. -/
theorem update_direction (p x y : Real) (hp : 0 < p) (hq : p < 1)
    (h : 0 < p*x + (1-p)*y) :
    p < share (p*x) ((1-p)*y) <-> y < x := by
  unfold share
  have factor := mul_pos hp (sub_pos.mpr hq)
  have step : p < p*x / (p*x+(1-p)*y) <-> p*(p*x+(1-p)*y) < p*x := by
    have scaled : p*(p*x+(1-p)*y)/(p*x+(1-p)*y) < p*x/(p*x+(1-p)*y) <->
        p*(p*x+(1-p)*y) < p*x := div_lt_div_iff_of_pos_right h
    have cancel : p*(p*x+(1-p)*y) / (p*x+(1-p)*y) = p := by field_simp
    simpa only [cancel] using scaled
  rw [step]
  constructor
  . intro w
    by_contra! rev
    have b := mul_le_mul_of_nonneg_left rev factor.le
    linarith
  . intro w
    have b := mul_lt_mul_of_pos_left w factor
    linarith

/-- Error mass of a binary classifier. true means it chooses A.
The sensor says A with probability c under A and 1-c under B. -/
noncomputable def risk (p c : Real) (rule : Bool -> Bool) : Real :=
  (if rule true then (1-p)*(1-c) else p*c) +
  (if rule false then (1-p)*c else p*(1-c))

/-- A known prior can be more reliable than the reading. Under equal
misclassification costs, use whichever gives the smaller average error. -/
theorem decision_error (p c : Real) (hc : 1/2 <= c) :
    IsLeast (Set.range (risk p c)) (min (min p (1-p)) (1-c)) := by
  have alwaysA : risk p c (fun _ => true) = 1-p := by simp [risk]; ring
  have alwaysB : risk p c (fun _ => false) = p := by simp [risk]; ring
  have follow : risk p c id = 1-c := by simp [risk]; ring
  have opposite : risk p c Bool.not = c := by simp [risk]; ring
  constructor
  . rcases le_total (min p (1-p)) (1-c) with l|r
    . rw [min_eq_left l]
      rcases le_total p (1-p) with i|i
      . rw [min_eq_left i]
        exact Exists.intro _ alwaysB
      . rw [min_eq_right i]
        exact Exists.intro _ alwaysA
    . rw [min_eq_right r]
      exact Exists.intro _ follow
  . intro z hz
    cases hz
    rename_i f hf
    rw [<- hf]
    have c1 : 1-c <= c := by linarith
    have a := min_le_left (min p (1-p)) (1-c)
    have b := min_le_right (min p (1-p)) (1-c)
    cases t : f true <;> cases u : f false
    . have w : f = fun _ => false := by funext x; cases x <;> assumption
      rw [w,alwaysB]
      exact a.trans (min_le_left ..)
    . have w : f = Bool.not := by funext x; cases x <;> assumption
      rw [w,opposite]
      exact b.trans c1
    . have w : f = id := by funext x; cases x <;> assumption
      rw [w,follow]
      exact b
    . have w : f = fun _ => true := by funext x; cases x <;> assumption
      rw [w,alwaysA]
      exact a.trans (min_le_right ..)

/-- Sum evidence weights by forecast, even when one future has many
possible hidden causes. Any finite weighted subpopulation is allowed. -/
theorem pool {W : Type} (worlds : Finset W) (weight : W -> Real)
    {m a s : Nat} (e : Valid m a s) (u v : W -> FCC.Point)
    (h : forall i, Compatible m a (u i) (v i)) (b : Bool) :
    worlds.sum (fun i => if deletedPair m (u i) (v i) (first m) =
        forecast m a b (first m) then weight i else 0) =
    worlds.sum (fun i => if bit m a (u i) (v i) = b then weight i else 0) := by
  have ord : forecast m a false (first m) < forecast m a true (first m) := deleted_split e
  apply Finset.sum_congr rfl
  intro i _
  rw [<- predict_all e (h i)]
  cases b <;> cases bit m a (u i) (v i) <;> simp [ord.ne,ord.ne']

/-- For two fresh readings reporting B, the second likelihood factor
assumes independence given the hypothesis. Reusing the first record
contributes no such factor. The theorem checks the numbers. -/
theorem reversal :
    share ((1/10)*(4/5)) ((9/10)*(1/5)) = 4/13 /\
    share ((1/10)*(4/5)^2) ((9/10)*(1/5)^2) = 16/25 := by
  norm_num [share]

end Fuller.Belief

#print axioms Fuller.Belief.capacity
#print axioms Fuller.Belief.crystal_bits
#print axioms Fuller.Belief.rank
#print axioms Fuller.Belief.common_evidence
#print axioms Fuller.Belief.uncertain
#print axioms Fuller.Belief.update_direction
#print axioms Fuller.Belief.decision_error
#print axioms Fuller.Belief.pool
#print axioms Fuller.Belief.reversal
