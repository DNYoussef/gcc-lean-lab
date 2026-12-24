import Carse.Expansion
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace Papers.Financing
open Carse.Expansion

-- Full financing: peers forgo retained material in peace. Defenses
-- survive a deviation, and winning restores access to all material.
def effective (t f : Real) := f + t*(1-f)
def paid (m t f : Real) : Prop :=
  let p := 0.975*27 / (27 + (m*effective t f)^3)
  (p - (1-p)*1.2)/3 < (1-f)*(1-t)/3 + 0.04

theorem reduction (m t f : Real) :
    paid m t f <-> effective t f < cutoff m 0 (effective t f) := by
  have h := payoffIff m 0 (effective t f)
  unfold paid
  rw [show (1-f)*(1-t) = 1-effective t f by unfold effective; ring]
  simpa only [zero_mul, add_zero] using h

def throughout (m t : Real) :=
  forall f : Real, 0 <= f -> f <= 1 -> paid m t f

-- As f runs from 0 to 1 the charged share sweeps the entire tail [t,1].
theorem tail (m t : Real) (ht : t <= 1) :
    throughout m t <-> forall x : Real, t <= x -> x <= 1 -> x < cutoff m 0 x := by
  constructor
  . intro h x lo hi
    by_cases e : t = 1
    . have hx : x = 1 := by linarith
      subst x
      simpa [reduction, effective] using h 1 (by norm_num) le_rfl
    have hp : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht e)
    let f := (x-t)/(1-t)
    have f0 : 0 <= f := div_nonneg (sub_nonneg.mpr lo) hp.le
    have f1 : f <= 1 := by
      apply le_of_mul_le_mul_right _ hp
      have mul : f * (1-t) = x-t := by unfold f; field_simp
      linarith
    have eq : effective t f = x := by
      unfold effective f
      field_simp
      ring
    simpa only [eq] using (reduction m t f).mp (h f f0 f1)
  intro h f lo hi
  apply (reduction m t f).mpr
  unfold effective
  exact h _ (by nlinarith) (by nlinarith)

theorem chargedReversal :
    (0.10 : Real) < cutoff 2.8 0.35 0.10 /\ Not (paid 2.8 0.35 0.10) := by
  norm_num [paid, cutoff, effective]

-- Bounds bracket the infimum without assuming the infimum passes.
theorem tooLow (t : Real) (h : t <= 0.791811) :
    Not (throughout 2.8 t) := by
  intro ok
  have bad := (tail 2.8 t (by linarith)).mp ok 0.791811 h (by norm_num)
  norm_num [cutoff] at bad

theorem enough (t : Real) (lo : 0.791812 <= t) (hi : t <= 1) :
    throughout 2.8 t := by
  apply (tail 2.8 t hi).mpr
  intro x lx hx
  have lb : 0.791812 <= x := le_trans lo lx
  have h0 : 0 <= x := by linarith
  let d := x - 0.791812
  have d0 : 0 <= d := sub_nonneg.mpr lb
  have d1 : d <= 0.21 := by unfold d; linarith
  have bound3 : d^3 <= 0.21*d^2 := by nlinarith [mul_le_mul_of_nonneg_right d1 (sq_nonneg d)]
  have bound4 : d^4 <= 0.21*d^3 := by
    nlinarith [mul_le_mul_of_nonneg_right d1 (pow_nonneg d0 3)]
  have surplus : 0 < (2.32-x)*(2.8*x)^3 + 4.725 - 27*x := by
    have eq : x = d + 0.791812 := by unfold d; ring
    rw [eq]
    linarith only [bound3, bound4, sq_nonneg d, d0]
  have den : 0 < 27+(2.8*x)^3 := by positivity
  unfold cutoff
  simp only [zero_mul, add_zero]
  field_simp
  linarith only [surplus]

-- A tangent to the cube suffices for the entire lower segment.
theorem small (f : Real) (lo : 0 <= f) (hi : f <= 0.186) :
    paid 2.8 0 f := by
  rw [reduction]
  simp only [effective, zero_mul, add_zero]
  have tangent : 3*0.186^2*f - 2*0.186^3 <= f^3 := by
    linarith only [mul_nonneg (sq_nonneg (f-0.186)) (show 0 <= f+2*0.186 by linarith)]
  have surplus : 0 < (2.32-f)*(2.8*f)^3 + 4.725 - 27*f := by
    linarith only [hi, tangent, mul_le_mul_of_nonneg_right hi (pow_nonneg lo 3)]
  have den : 0 < 27+(2.8*f)^3 := by positivity
  unfold cutoff
  simp only [zero_mul, add_zero]
  field_simp
  linarith only [surplus]

open scoped Classical

def rate (f : Real) :=
  if f <= 0.186 then 0 else
  if f < 0.791812 then (0.791812-f)/(1-f) else 0

theorem adaptive (f : Real) (lo : 0 <= f) (hi : f <= 1) :
    0 <= rate f /\ rate f < 0.745 /\ paid 2.8 (rate f) f := by
  unfold rate
  split
  . rename_i low
    exact And.intro le_rfl (And.intro (by norm_num) (small f lo low))
  . rename_i low
    split
    . rename_i mid
      have pos : 0 < 1-f := by linarith
      have cancel : (0.791812-f)/(1-f)*(1-f) = 0.791812-f := by field_simp
      refine And.intro (div_nonneg (by linarith) pos.le) (And.intro ?_ ?_)
      . apply lt_of_mul_lt_mul_right _ pos.le
        linarith
      rw [reduction]
      unfold effective
      rw [cancel, show f + (0.791812-f) = 0.791812 by ring]
      norm_num [cutoff]
    . rename_i top
      refine And.intro le_rfl (And.intro (by norm_num) ?_)
      have tailOk := (tail 2.8 0.791812 (by norm_num)).mp
        (enough 0.791812 le_rfl (by norm_num)) f (le_of_not_gt top) hi
      simpa only [reduction, effective, zero_mul, add_zero] using tailOk

-- The funding identity also holds for every nonempty coalition size,
-- arbitrary win function, equal within-coalition sharing and fixed
-- normalized loss. The contest can depend on size and effective share.
def margin (N k : Nat) (win : Nat -> Real -> Real)
    (b loss f t : Real) :=
  (1-f)*(1-t)/N + b -
    (win k (effective t f)/k - (1-win k (effective t f))*loss)

theorem allSizes (N k : Nat) (win : Nat -> Real -> Real)
    (b loss f t : Real) :
    margin N k win b loss f t = margin N k win b loss (effective t f) 0 := by
  unfold margin
  have h : effective 0 (effective t f) = effective t f := by simp [effective]
  rw [h, show (1-f)*(1-t) = 1-effective t f by unfold effective; ring]
  simp

-- A continuous effective share cannot jump past the interior failure.
-- A continuous rate implies this hypothesis by arithmetic continuity.
theorem continuousBarrier (r : Real -> Real)
    (smooth : ContinuousOn (fun f => effective (r f) f) (Set.Icc 0 1))
    (works : forall f : Real, 0 <= f -> f <= 1 -> paid 2.8 (r f) f) :
    0.791811 < r 0 := by
  apply lt_of_not_ge
  intro low
  have ends : Membership.mem (Set.Icc (effective (r 0) 0) (effective (r 1) 1))
      (0.791811 : Real) := by
    constructor <;> unfold effective <;> linarith
  have hit := intermediate_value_Icc (show (0:Real) <= 1 by norm_num) smooth ends
  cases hit with
  | intro f h =>
    have bad := (reduction 2.8 (r f) f).mp (works f h.1.1 h.1.2)
    have eq : effective (r f) f = 0.791811 := h.2
    rw [eq] at bad
    norm_num [cutoff] at bad

-- In this extension k peers depart. a is a nonnegative addition to
-- defensive power supplied by those who remain, zero for the grand group.
def chance (k a x : Real) :=
  0.975*k^3/(k^3 + (2.8*x+a)^3)

def stays (k a x : Real) :=
  chance k a x / k - (1-chance k a x)*0.4 < (1-x)/3 + 0.04

theorem allThree (x a : Real) (low : 0.791812 <= x) (high : x <= 1)
    (extra : 0 <= a) : stays 1 a x /\ stays 2 a x /\ stays 3 0 x := by
  have pw : (2.2:Real)^3 <= (2.8*x+a)^3 :=
    by
      have h : 0 <= 2.8*x+a-2.2 := by linarith
      have h' : 0 <= (2.8*x+a)^2 + 2.2*(2.8*x+a) + 2.2^2 := by
        nlinarith [sq_nonneg (2.8*x+a)]
      linarith only [mul_nonneg h h']
  have d1 : 0 < (1:Real)^3 + (2.8*x+a)^3 := by linarith
  have d2 : 0 < (2:Real)^3 + (2.8*x+a)^3 := by linarith
  have h1 : chance 1 a x < 0.1 := by
    unfold chance
    field_simp
    linarith
  have h2 : chance 2 a x < 0.42 := by
    unfold chance
    field_simp
    linarith
  refine And.intro ?_ (And.intro ?_ ?_)
  . unfold stays
    linarith
  . unfold stays
    linarith
  have safe := (tail 2.8 0.791812 (by norm_num)).mp
    (enough 0.791812 le_rfl (by norm_num)) x low high
  have step := payoffIff 2.8 0 x
  dsimp only at step
  have ok := step.mpr safe
  unfold stays chance
  norm_num at ok
  norm_num
  linarith

theorem pairBlocks : paid 2.8 (rate 0) 0 /\ Not (stays 2 0.5 0) := by
  exact And.intro (adaptive 0 le_rfl (by norm_num)).2.2 (by norm_num [stays, chance])


-- When contributions vanish upon departure, increasing a nonnegative
-- rate cannot rescue the midpoint. The defense uses f alone.
theorem withdrawal (t : Real) (lo : 0 <= t) :
    let p : Real := 0.975*27 / (27 + (2.8*0.5)^3)
    (1-0.5)*(1-t)/3 + 0.04 < (p - (1-p)*1.2)/3 := by
  dsimp
  linarith

-- Sensitivity to reducing attacking power as contributions rise.
theorem scaledAttacker :
    let x := effective 0.35 0.10
    let w := (3*(1-x))^3
    let p := 0.975*w / (w + (2.8*x)^3)
    (p - (1-p)*1.2)/3 < (1-x)/3 + 0.04 := by
  norm_num [effective]

end Papers.Financing
