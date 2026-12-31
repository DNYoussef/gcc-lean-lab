import Observations.Moments
import GKResearchLab.MixtureTest

/-!
A worked example. At the threshold the error bounds force the five values.
Uniqueness then follows from known truncated moment theory. See R. E. Curto
and L. A. Fialkow, "Recursiveness, positivity, and truncated moment
problems", Houston J. Math. 17 (1991), Theorems 3.10(i) and 5.4. No
originality is claimed. Only the sequence is unique. Equal nodes can be split
among terms and terms of zero weight can be added.
-/

namespace Observations.Moments
open Finset Observations.Noise
open GK.MixtureTest (Model Fits data boundary boundary_model)
variable {I : Type*} {s : Finset I} {w r : I -> Real} {a b c : Real}

theorem active_root (hw : forall i, Membership.mem s i -> 0 <= w i)
    (hz : form (seq s w r) a b c = 0) {i : I} (hi : Membership.mem s i)
    (hn : Ne (w i) 0) : a + b*r i + c*(r i)^2 = 0 := by
  rw [expansion, sum_eq_zero_iff_of_nonneg
    (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))] at hz
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hz i hi)).resolve_left hn)

/-- Finite sums with nonnegative weights and any real nodes, including repeated
nodes. The number of terms is not bounded. -/
inductive Mixture : (Nat -> Real) -> Prop
  | powers {J : Type} (t : Finset J) (p q : J -> Real)
      (hp : forall i, Membership.mem t i -> 0 <= p i) : Mixture (seq t p q)

variable {x y : Nat -> Real}

theorem recurrence (hx : Mixture x) (hz : form x a b c = 0) (k : Nat) :
    a*x k + b*x (k+1) + c*x (k+2) = 0 := by
  cases hx with
  | powers t p q hp =>
    simp only [seq, mul_sum, <- sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    by_cases h : p i = 0
    . simp [h]
    . have hr := active_root hp hz hi h
      rw [pow_add, pow_add]
      linear_combination p i * q i ^ k * hr

theorem determined (hx : Mixture x) (hy : Mixture y) (hc : Ne c 0)
    (h : form x a b c = 0) (g : form y a b c = 0)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext k
  induction k using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more k ih jh =>
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show c * (x (k+2) - y (k+2)) = 0 from ?_)).resolve_left hc
    linear_combination recurrence hx h k - recurrence hy g k - a * ih - b * jh

theorem model_mixture : Mixture model := by
  rw [two_terms]
  apply Mixture.powers
  intro i _
  cases i <;> norm_num

theorem of_model (h : Model x) : Mixture x := by
  cases h with
  | intro n h =>
    cases h with
    | intro p h =>
      cases h with
      | intro q h =>
        rw [show x = seq univ p q from funext h.2.2]
        exact Mixture.powers _ _ _ (fun i _ => h.1 i)

theorem positive_form (hx : Mixture x) (d e f : Real) : 0 <= form x d e f := by
  cases hx with
  | powers t p q hp => exact necessary t p q hp d e f

/-- At 4 percent error, relative to the fitted value, exactly one mixture fits
samples zero through four. Nodes may be any real numbers. The whole sequence is
unique, not only its first five values. -/
theorem unique_four : ExistsUnique (fun x => Mixture x /\
    forall k, k <= 4 -> fits 0 (1/25) (x k) (sample k)) := by
  refine ExistsUnique.intro model (And.intro model_mixture attained.1) ?_
  intro x hf
  have hx := hf.1
  have h := positive_form hx 1 (-4) 3
  have h0 := (abs_le.mp (hf.2 0 (by decide))).1
  have h1 := (abs_le.mp (hf.2 1 (by decide))).2
  have h2 := (abs_le.mp (hf.2 2 (by decide))).1
  have h3 := (abs_le.mp (hf.2 3 (by decide))).2
  have h4 := (abs_le.mp (hf.2 4 (by decide))).1
  apply determined hx model_mixture (a := 1) (b := -4)
    (by norm_num : Ne (3 : Real) 0)
  all_goals norm_num [sample, model, form] at * <;> linarith

/-- At 10 percent error, relative to the datum, exactly one positive-node mixture
fits samples zero through four. The whole sequence is unique, not only its first
five values. -/
theorem unique_ten : ExistsUnique (fun x => Model x /\ Fits (1/10) x) := by
  have hb : Fits (1/10) boundary := by
    intro k hk
    rw [mem_range] at hk
    interval_cases k <;> norm_num [boundary, data, abs_le]
  refine ExistsUnique.intro boundary (And.intro boundary_model hb) ?_
  intro x hf
  have hx := of_model hf.1
  have h := positive_form hx 1 (-10) 9
  have h0 := (abs_le.mp (hf.2 0 (by decide))).2
  have h1 := (abs_le.mp (hf.2 1 (by decide))).1
  have h2 := (abs_le.mp (hf.2 2 (by decide))).2
  have h3 := (abs_le.mp (hf.2 3 (by decide))).1
  have h4 := (abs_le.mp (hf.2 4 (by decide))).2
  apply determined hx (of_model boundary_model) (a := 1) (b := -10)
    (by norm_num : Ne (9 : Real) 0)
  all_goals norm_num [data, boundary, form] at * <;> linarith

end Observations.Moments
