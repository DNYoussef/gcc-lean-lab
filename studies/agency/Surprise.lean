import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace Sol.Surprise

-- On [0,1), doubling modulo one. Two seeds get arbitrarily close.
def step (x : Real) := if x < 1/2 then 2*x else 2*x-1
def small : Nat -> Real
  | 0 => 1/2
  | n+1 => small n / 2

theorem size (n : Nat) : 0 < small n /\ small n <= 1/2 /\
    small n * 2^(n+1) = 1 := by
  induction n with
  | zero => norm_num [small]
  | succ n h =>
    rw [small, pow_succ]
    exact And.intro (by linarith) (And.intro (by linarith) (by linarith))

def evolve : Nat -> Real -> Real
  | 0,x => x
  | n+1,x => evolve n (step x)

theorem separated (n : Nat) :
    evolve n 0 = 0 /\ evolve n (small n) = 1/2 := by
  induction n with
  | zero => exact And.intro rfl rfl
  | succ n h =>
    have hx : step (small (n+1)) = small n := by
      rw [small, step, if_pos (by linarith [(size n).2.1])]
      ring
    have hz : step 0 = 0 := by norm_num [step]
    rw [evolve, evolve, hz, hx]
    exact h

-- Both hidden states have the same observed record. An arbitrary
-- simulation using only that record returns the same point forecast.
theorem forecastLimit {R : Type} (n : Nat) (record : Real -> R)
    (same : record 0 = record (small n)) (predict : R -> Real) :
    1/4 <= max |predict (record 0) - evolve n 0|
      |predict (record (small n)) - evolve n (small n)| := by
  rw [same, (separated n).1, (separated n).2]
  apply le_max_iff.mpr
  rcases le_total (1/4) (predict (record (small n))) with h | h
  . left; exact le_trans (by linarith) (le_abs_self _)
  . right; exact le_trans (by linarith) (neg_le_abs _)

-- Two independently varying inputs. A reversal of the second
-- environmental input selects one of two hidden seeds.
def pairSeed (n : Nat) (a b : Bool) := if xor a b then small n else 0

theorem interaction (n : Nat) (a b : Bool) :
    evolve n (pairSeed n a b) = (if xor a b then 1/2 else 0) /\
    Ne (evolve n (pairSeed n a b)) (evolve n (pairSeed n a (!b))) /\
    Ne (evolve n (pairSeed n a b)) (evolve n (pairSeed n (!a) b)) := by
  cases a <;> cases b <;> norm_num [pairSeed, (separated n).1, (separated n).2]

-- Separate benchmark for finite reversible losses only.
-- A decision maker can take a precaution. Loss is L for missing
-- a shock, F for acting unnecessarily, zero for the correct action.
-- A and B are probability-weighted losses. No new evidence means
-- the action probability q is identical in both worlds.
def blind (A B q : Real) := (1-q)*A + q*B
def observe (A B miss falseAlarm cost : Real) := A*miss + B*falseAlarm + cost

theorem bestBlind (A B q : Real) (lo : 0 <= q) (hi : q <= 1) :
    min A B <= blind A B q /\ (blind A B 0 = A /\ blind A B 1 = B) := by
  unfold blind
  constructor
  . rcases le_total A B with h | h
    . rw [min_eq_left h]
      nlinarith
    . rw [min_eq_right h]
      nlinarith
  . simp

theorem preserveIff (A B miss falseAlarm cost : Real)
    (_ha : 0 <= A) (_hb : 0 <= B) (_hc : 0 <= cost)
    (_hm : 0 <= miss /\ miss <= 1) (_hf : 0 <= falseAlarm /\ falseAlarm <= 1) :
    (forall q : Real, 0 <= q -> q <= 1 ->
      observe A B miss falseAlarm cost < blind A B q) <->
      cost < min A B - A*miss - B*falseAlarm := by
  constructor
  . intro all
    have a := all 0 le_rfl zero_le_one
    have b := all 1 zero_le_one le_rfl
    unfold observe blind at a b
    rcases le_total A B with h | h
    . rw [min_eq_left h]; linarith
    . rw [min_eq_right h]; linarith
  . intro good q lo hi
    unfold observe
    linarith [(bestBlind A B q lo hi).1]

-- No prior. Minimize the worse of the two state-conditional losses.
theorem worstCase (L F : Real) (l : 0 < L) (f : 0 < F) :
    let q := L/(L+F)
    0 <= q /\ q <= 1 /\ (1-q)*L = q*F /\
      forall z : Real, q*F <= max ((1-z)*L) (z*F) := by
  have pos := add_pos l f
  have balance : (1-L/(L+F))*L = L/(L+F)*F := by field_simp; ring
  refine And.intro (div_nonneg l.le pos.le) (And.intro
    (by nlinarith [div_nonneg l.le pos.le]) (And.intro balance ?_))
  intro z
  rw [le_max_iff]
  rcases le_total z (L/(L+F)) with h | h
  . left; nlinarith
  . exact Or.inr (mul_le_mul_of_nonneg_right h f.le)

-- Negative control. Reusing this finite-loss optimum when a miss
-- ends play leaves a positive conditional chance of irreversible loss.
theorem minimaxCanFail (L F : Real) (l : 0 < L) (f : 0 < F) :
    0 < 1 - L/(L+F) := by
  apply sub_pos.mpr
  exact (div_lt_one (add_pos l f)).mpr (by linarith)

end Sol.Surprise
