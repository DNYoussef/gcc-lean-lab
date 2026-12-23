import DualReading

/-! Two fixed timing hypotheses, equal bounded errors and one free offset
per explanation. A schedule may repeat settings or even use all of them.
Interpreting err as a physical tolerance requires 0 <= err. -/
set_option autoImplicit false
noncomputable section
namespace Observer.TimingDesign
open Observer.DualReading

variable {I J : Type} {err D : Real}

def Separates (x z : I -> Real) (err : Real) (a : J -> I) : Prop :=
  Not (Exists fun y => Fits (fun j => x (a j)) y (fun _ => err) /\ Fits (fun j => z (a j)) y (fun _ => err))

theorem single (x z : I -> Real) (he : 0 <= err) (i : I) :
    Not (Separates x z err (fun _ : Unit => i)) := by
  intro h
  apply h
  apply (overlap _ _ _).mpr
  intro u v
  linarith

/-- Even at equality there is a common report for any schedule. -/
theorem noise_floor (x z : I -> Real) (bound : forall i, abs (x i - z i) <= D)
    (h : D <= 2 * err) (a : J -> I) : Not (Separates x z err a) := by
  intro sep
  apply sep
  apply (overlap _ _ _).mpr
  intro u v
  linarith only [h, (abs_le.mp (bound (a u))).2, (abs_le.mp (bound (a v))).1]

def pair (p q : I) (b : Bool) := if b then p else q

/-- The indicated pair separates exactly above the noise floor, and any
successful schedule requires the same strict inequality. -/
theorem optimal (x z : I -> Real) (err : Real) (p q : I)
    (bound : forall i, abs (x i - z i) <= D)
    (hp : x p - z p = D) (hq : x q - z q = -D) :
    (Separates x z err (pair p q) <-> 2 * err < D) /\
    (forall {K : Type} (a : K -> I), Separates x z err a -> 2 * err < D) := by
  have need {K : Type} (a : K -> I) (s : Separates x z err a) : 2 * err < D :=
    lt_of_not_ge (fun h => noise_floor x z bound h a s)
  refine And.intro (Iff.intro (need _) ?_) need
  intro h common
  have bad := (overlap _ _ _).mp common true false
  simp only [pair, if_true, Bool.false_eq_true, if_false, hp, hq] at bad
  linarith

/-- Flux above the trough of an ideal symmetric transit. The flat bottom
has half-duration flat, each ramp lasts ramp and the depth is slope * ramp. -/
def flux (flat ramp slope t : Real) := slope * min (max (abs t - flat) 0) ramp

theorem trapezoid (flat ramp slope gap err : Real) (hf : 0 <= flat) (hr : 0 <= ramp)
    (hs : 0 <= slope) (hg : 0 <= gap) :
    let x := flux flat ramp slope
    let z := fun t => x (t - gap)
    let D := slope * min gap ramp
    (Separates x z err (pair (flat + gap) (-flat)) <-> 2 * err < D) /\
    (forall {K : Type} (a : K -> Real), Separates x z err a -> 2 * err < D) := by
  dsimp only
  apply optimal
  . intro t
    unfold flux
    rw [<- mul_sub, abs_mul, abs_of_nonneg hs]
    apply mul_le_mul_of_nonneg_left _ hs
    apply le_min
    . apply (abs_min_sub_min_le_max _ _ _ _).trans
      apply max_le _ (by simpa only [sub_self, abs_zero] using hg)
      apply (abs_max_sub_max_le_abs _ _ _).trans
      rw [sub_sub_sub_cancel_right]
      apply (abs_abs_sub_abs_le_abs_sub _ _).trans
      rw [sub_sub_cancel, abs_of_nonneg hg]
    . have bounds (u : Real) : 0 <= min (max u 0) ramp /\ min (max u 0) ramp <= ramp :=
        And.intro (le_min (le_max_right _ _) hr) (min_le_right _ _)
      apply abs_le.mpr
      constructor <;> linarith only [bounds (abs t - flat), bounds (abs (t - gap) - flat)]
  . simp [flux, abs_of_nonneg (add_nonneg hf hg), abs_of_nonneg hf, max_eq_left hg,
      min_eq_left hr]
  . unfold flux
    rw [show -flat - gap = -(flat + gap) by ring, abs_neg, abs_neg]
    simp [abs_of_nonneg (add_nonneg hf hg), abs_of_nonneg hf, max_eq_left hg,
      min_eq_left hr]

/-- Any symmetric placement on both common ramps reaches the same optimum.
Here offset is measured from the midpoint between the two central times. -/
theorem ramps (flat ramp slope gap err offset : Real)
    (hf : 0 <= flat) (hs : 0 <= slope) (hg : 0 <= gap)
    (lo : flat + gap / 2 <= offset) (hi : offset <= flat + ramp - gap / 2) :
    let x := flux flat ramp slope
    let z := fun t => x (t - gap)
    Separates x z err (pair (gap / 2 + offset) (gap / 2 - offset)) <->
      2 * err < slope * gap := by
  have hr : gap <= ramp := by linarith
  have h := (trapezoid flat ramp slope gap err hf (hg.trans hr) hs hg).2 (K := Bool)
  rw [min_eq_left hr] at h
  dsimp only
  refine Iff.intro (h _) ?_
  intro strict common
  have bad := (overlap _ _ _).mp common true false
  have line (t : Real) (a : flat <= abs t) (b : abs t <= flat + ramp) :
      flux flat ramp slope t = slope * (abs t - flat) := by
    rw [flux, max_eq_left (by linarith), min_eq_left (by linarith)]
  simp only [pair, if_true, Bool.false_eq_true, if_false] at bad
  have u : 0 <= gap / 2 + offset := by linarith
  have v : 0 <= gap / 2 + offset - gap := by linarith
  have w : gap / 2 - offset <= 0 := by linarith
  have y : gap / 2 - offset - gap <= 0 := by linarith
  rw [line _ (by rw [abs_of_nonneg u]; linarith) (by rw [abs_of_nonneg u]; linarith),
      line _ (by rw [abs_of_nonneg v]; linarith) (by rw [abs_of_nonneg v]; linarith),
      line _ (by rw [abs_of_nonpos w]; linarith) (by rw [abs_of_nonpos w]; linarith),
      line _ (by rw [abs_of_nonpos y]; linarith) (by rw [abs_of_nonpos y]; linarith),
      abs_of_nonneg u, abs_of_nonneg v, abs_of_nonpos w, abs_of_nonpos y] at bad
  linarith

end Observer.TimingDesign
