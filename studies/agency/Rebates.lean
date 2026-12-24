import Revision
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Rebates
open Revision

-- A successful tick costs q marks before the proportional rebate of excess.
-- Failure earnings are p marks per tick, exactly as in Revision.gain.
def net (p q K V y b : Int) : Rat :=
  if K <= y + b then (V : Rat) - q * (K : Rat) * b / (y + (b : Rat))
  else (p*b : Int)

def optimal (p q K V total c : Int) : Prop :=
  0 <= c /\ c <= K /\ forall b, 0 <= b -> b <= K ->
    net p q K V (total - c) b <= net p q K V (total - c) c

-- Keep a failing bid, or trim a successful bid to its least successful value.
def trim (K y b : Int) := min b (max 0 (K-y))

theorem cheaper (q K V y a b : Rat) (pos : 0 < q) (goal : 0 < K)
    (other : 0 < y) (small : 0 <= a) (up : a < b) :
    V - q*K*b/(y+b) < V - q*K*a/(y+a) := by
  apply sub_lt_sub_left
  have h1 : 0 < y+a := by linarith
  have h2 : 0 < y+b := by linarith
  field_simp
  linarith [mul_pos other (sub_pos.mpr up)]

theorem exactCharge (p q K V y b : Int) (goal : 0 < K) (lo : 0 <= b) (eq : trim K y b = b) :
    net p q K V y b = gain p q K V y b := by
  unfold trim at eq
  unfold net gain
  split
  . rename_i ok
    push_cast
    by_cases z : b = 0
    . simp [z]
    have sum : (y : Rat) + b = K := by exact_mod_cast (show y+b = K by omega)
    have nk : Ne (K : Rat) 0 := by exact_mod_cast goal.ne'
    rw [sum]
    field_simp
  . rfl

theorem dominates (p q K V y b : Int) (goal : 0 < K) (pos : 0 < q)
    (lo : 0 <= b) (hi : b <= K) (over : trim K y b < b) :
    net p q K V y b < net p q K V y (trim K y b) /\
    gain p q K V y b < gain p q K V y (trim K y b) := by
  have ge : K <= y + trim K y b := by unfold trim at *; omega
  have nonneg : 0 <= trim K y b := by unfold trim; omega
  have other : 0 < y := by omega
  unfold net gain
  simp only [if_pos ge, if_pos (show K <= y + b by omega)]
  constructor
  . exact cheaper _ _ _ _ _ _ (by exact_mod_cast pos) (by exact_mod_cast goal)
      (by exact_mod_cast other) (by exact_mod_cast nonneg) (by exact_mod_cast over)
  . exact sub_lt_sub_left (mul_lt_mul_of_pos_left over pos) _

theorem sameBest (p q K V total c : Int) (goal : 0 < K) (pos : 0 < q) :
    optimal p q K V total c <-> best p q K V total c := by
  let y := total-c
  have le (b : Int) : trim K y b <= b := min_le_left _ _
  have nn (b : Int) (h : 0 <= b) : 0 <= trim K y b := by unfold trim; omega
  have paid (b : Int) (hb : 0 <= b) : net p q K V y (trim K y b) = gain p q K V y (trim K y b) :=
    exactCharge p q K V _ _ goal (nn b hb) (by unfold trim; omega)
  constructor
  . intro h
    refine And.intro h.1 (And.intro h.2.1 ?_)
    have same : trim K y c = c := by
      by_contra bad
      have better := dominates p q K V y c goal pos h.1 h.2.1 (lt_of_le_of_ne (le c) bad)
      exact better.1.not_ge (h.2.2 _ (nn _ h.1) ((le c).trans h.2.1))
    intro b lo hi
    have test : net p q K V y (trim K y b) <= net p q K V y c :=
      h.2.2 _ (nn _ lo) ((le b).trans hi)
    rw [paid b lo, exactCharge _ _ _ _ _ _ goal h.1 same] at test
    have step : gain p q K V y (trim K y b) <= gain p q K V y c := by exact_mod_cast test
    rcases (le b).eq_or_lt with eq | lt
    . rwa [eq] at step
    . exact (dominates p q K V y b goal pos lo hi lt).2.le.trans step
  . intro h
    refine And.intro h.1 (And.intro h.2.1 ?_)
    have same : trim K y c = c := by
      by_contra bad
      have better := dominates p q K V y c goal pos h.1 h.2.1 (lt_of_le_of_ne (le c) bad)
      exact better.2.not_ge (h.2.2 _ (nn _ h.1) ((le c).trans h.2.1))
    intro b lo hi
    have step : net p q K V y (trim K y b) <= net p q K V y c := by
      rw [paid b lo, exactCharge _ _ _ _ _ _ goal h.1 same]
      exact_mod_cast h.2.2 _ (nn _ lo) ((le b).trans hi)
    rcases (le b).eq_or_lt with eq | lt
    . rwa [eq] at step
    . exact (dominates p q K V y b goal pos lo hi lt).1.le.trans step


-- Two sponsors. Both randomize between zero and the full target (two ticks).
-- Value is three ticks. One tick costs five marks and earns one on failure.
def income (rebate : Bool) (y : Int) (b : Fin 3) : Rat :=
  if rebate then net 1 5 2 15 y b.val else gain 1 5 2 15 y b.val

def expected (rebate : Bool) (u : Rat) (b : Fin 3) :=
  (1-u)*income rebate 0 b + u*income rebate 2 b

-- The entire support is optimal, including deviations to the interior tick.
def bothBest (rebate : Bool) (u : Rat) :=
  0 < u /\ u < 1 /\ forall b : Fin 3,
    expected rebate u b <= expected rebate u 0 /\
    expected rebate u b <= expected rebate u 2

instance (rebate : Bool) (u : Rat) : Decidable (bothBest rebate u) := by
  unfold bothBest
  infer_instance

def provision (u : Rat) := 1 - (1-u)^2

theorem changesMix :
    bothBest false (1/3) /\ Not (bothBest true (1/3)) /\
    bothBest true (1/2) /\ Not (bothBest false (1/2)) /\
    provision (1/3) = 5/9 /\ provision (1/2) = 3/4 := by
  decide +kernel


-- Divide payoff differences by the target and by the probability that
-- nobody else subscribes. Weight j is the odds of j full subscriptions
-- relative to none. There is no independence hypothesis in this reduction.
section
variable (s : Finset Nat) (w : Nat -> Real)

noncomputable def burden (share : Bool) (j : Nat) (x : Real) :=
  if share then 1 / (j+x) else 1

noncomputable def penalty (share : Bool) (x : Real) :=
  s.sum (fun j => w j * burden share j x)

-- Gain from pledging a fraction x relative to abstaining.
noncomputable def change (share : Bool) (value r x : Real) :=
  (if x = 1 then value - 1 else x*r) -
    s.sum (fun j => w j * (x * burden share j x))

def noGain (share : Bool) (value r : Real) (menu : Real -> Prop) :=
  change s w share value r 1 = 0 /\
  forall x, menu x -> change s w share value r x <= 0

-- Best possible gain per unit among interior bids occurs at the largest one.
theorem cutoff (share : Bool) (value r h : Real) (menu : Real -> Prop)
    (index : forall j, Membership.mem s j -> 0 < j)
    (positive : forall j, Membership.mem s j -> 0 <= w j)
    (inside : menu h) (low : 0 < h) (high : h < 1)
    (cap : forall x, menu x -> 0 <= x /\ (x <= h \/ x = 1)) :
    noGain s w share value r menu <->
      value - 1 = penalty s w share 1 /\ r <= penalty s w share h := by
  have one : change s w share value r 1 = value - 1 - penalty s w share 1 := by
    simp [change, penalty]
  have partialBid (x : Real) (hx : x < 1) :
      change s w share value r x = x*(r - penalty s w share x) := by
    unfold change penalty
    rw [if_neg hx.ne, mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold noGain
  rw [one, sub_eq_zero]
  constructor
  . intro ok
    have middle := ok.2 h inside
    rw [partialBid h high] at middle
    refine And.intro ok.1 ?_
    by_contra! bad
    exact (mul_pos low (sub_pos.mpr bad)).not_ge middle
  . intro ok
    refine And.intro ok.1 ?_
    intro x hx
    rcases (cap x hx).2 with le | eq
    . rw [partialBid x (lt_of_le_of_lt le high)]
      apply mul_nonpos_of_nonneg_of_nonpos (cap x hx).1
      apply sub_nonpos.mpr
      apply ok.2.trans
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (positive j hj)
      unfold burden
      split
      . apply one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg
          (by exact_mod_cast index j hj) (cap x hx).1)
        linarith
      . exact le_rfl
    . rw [eq, one, ok.1, sub_self]

end

end Rebates
