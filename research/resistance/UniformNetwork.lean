import PathFloor

/-!
A normalized field on a network with one spine of n edges of conductance n.
The two scalars R and Q aggregate energy and dissipation off the spine.
No restriction on the attached graph is needed once these aggregates and
the two entropy estimates have been verified.
-/

noncomputable section
namespace UniformNetwork
open Finset PathFloor
set_option autoImplicit false
set_option maxHeartbeats 1200000

def energy (n : Nat) (f : Nat -> Real) : Real :=
  (n : Real) * (range n).sum (fun i => (f i - f (i+1))^2)

def diss (n : Nat) (f : Nat -> Real) : Real :=
  (n : Real) * (range n).sum (fun i => cost (f i) (f (i+1)))

/-- No resistance-diameter estimate is needed along this path. -/
theorem excursion {n : Nat} {f : Nat -> Real} (he : energy n f <= 1)
    {i : Nat} (hi : i <= n) : (f 0 - f i)^2 <= 1 := by
  apply le_trans (two_moments i f).1
  apply le_trans _ he
  unfold energy
  apply mul_le_mul (Nat.cast_le.mpr hi) _ (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun _ _ _ => sq_nonneg _)

/-- Preserve the actual energy term, including energy lost by interpolating
    linearly between the two roots. -/
theorem spine {n : Nat} (hn : 0 < n) (f : Nat -> Real)
    (hf : forall i, i <= n -> 0 < f i)
    (he : energy n f <= 1) (h0 : f 0 <= 10)
    (hd : 1/4 <= (f 0 - f n)^2) :
    4 * energy n f + 1 / (5808 * (n : Real)^2) <= diss n f := by
  have cap (i : Nat) (hi : i <= n) : f i <= 11 := by
    nlinarith [excursion he hi, sq_nonneg (f 0 - f i + 1)]
  have edge (i : Nat) (hi : Membership.mem (range n) i) :
      4 * (f i - f (i+1))^2 + 1/(3*(11:Real)^2)*(f i - f (i+1))^4 <=
        cost (f i) (f (i+1)) :=
    bounded_edge (hf i (mem_range.mp hi).le) (hf _ (mem_range.mp hi))
      (cap i (mem_range.mp hi).le) (cap _ (mem_range.mp hi))
  have s := sum_le_sum edge
  rw [sum_add_distrib, <- mul_sum, <- mul_sum] at s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg n))
  rw [mul_add, energy, mul_left_comm]
  apply add_le_add le_rfl
  have fourth : 1/16 <= (f 0 - f n)^4 := by
    nlinarith only [hd, sq_nonneg ((f 0 - f n)^2 - 1/4)]
  have bound := fourth.trans (two_moments n f).2
  field_simp
  linarith only [bound]

theorem baseline {n : Nat} (f : Nat -> Real)
    (hf : forall i, i <= n -> 0 < f i) : 4 * energy n f <= diss n f := by
  rw [energy, mul_left_comm, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  exact le_trans (le_add_of_nonneg_right (by positivity))
    (EdgeRemainder.quadratic_lower (hf i h.le) (hf _ h))

/-- The collapse error can be as large as L0/6. The second estimate
    is the near-constant two-point entropy bound after the same error.
    It suffices to impose the ratio test at the first root only. -/
structure Estimates (n : Nat) (L L0 H R Q : Real) (f : Nat -> Real) : Prop where
  positive : forall i, i <= n -> 0 < f i
  rest : 0 <= R
  normalized : energy n f + R = 1
  attachments : 4 * R <= Q
  ordinary : H <= 4 * L
  collapse : H <= 4 * L0 * (f 0 - f n)^2 + L0 / 6
  contrast : (f 0 - f n)^2 <= (f 0)^2 / 100 ->
    H <= 10/3 * L0 * (f 0 - f n)^2 + L0 / 6

theorem pointwise {n : Nat} (hn : 0 < n) {L L0 H R Q : Real}
    (hp : 0 < L0) (hl : 23/24 * L0 <= L)
    {f : Nat -> Real} (h : Estimates n L L0 H R Q f) :
    H <= L / (1 + 1 / (23232 * (n : Real)^2)) * (diss n f + Q) := by
  cases h with
  | mk hf hR hE hQ hL hA hB =>
  let t := 1 / (23232 * (n : Real)^2)
  have tp : 0 < t := by unfold t; positivity
  have lp : 0 < L := by linarith
  have he : energy n f <= 1 := by linarith
  have hd := excursion he (le_refl n)
  have bound : 4 <= diss n f + Q := by linarith [baseline f hf]
  suffices H * (1+t) <= L * (diss n f + Q) by
    change H <= L / (1+t) * (diss n f + Q)
    rw [div_mul_eq_mul_div]
    have k : 0 < 1+t := by positivity
    field_simp
    linarith only [this]
  by_cases small : H <= 7/2 * L0
  case pos =>
    have tu : t <= 1/12 := by
      have m : (1 : Real) <= n := by exact_mod_cast hn
      unfold t
      field_simp
      nlinarith
    linarith only [hp, hl, mul_le_mul_of_nonneg_left bound lp.le,
      mul_le_mul_of_nonneg_right small (show 0 <= 1+t by positivity),
      mul_le_mul_of_nonneg_left tu hp.le]
  case neg =>
    have large : 1/4 <= (f 0 - f n)^2 := by
      by_contra hlt
      linarith only [small, hA, hp, mul_le_mul_of_nonneg_left (le_of_not_ge hlt) hp.le]
    have root : f 0 <= 10 := by
      by_contra hgt
      have near : (f 0 - f n)^2 <= (f 0)^2 / 100 := by nlinarith
      linarith only [small, hB near, mul_le_mul_of_nonneg_left hd hp.le]
    have d : 4 * (1+t) <= diss n f + Q := by
      have a := spine hn f hf he root large
      have eq : 4*t = 1 / (5808 * (n : Real)^2) := by unfold t; field_simp; ring
      linarith
    linarith only [mul_le_mul_of_nonneg_right hL (show 0 <= 1+t by positivity),
      mul_le_mul_of_nonneg_left d lp.le]

/-- A lower bound in the additive normalization used by Resistance.md. -/
theorem additive {n : Nat} (hn : 0 < n) {L L0 M : Real}
    (hp : 0 < L0) (hl : 23/24 * L0 <= L)
    (hm : M <= L / (1 + 1 / (23232 * (n : Real)^2))) :
    L0 / (25000 * (n : Real)^2) <= L - M := by
  have m : (1 : Real) <= n := by exact_mod_cast hn
  have lp : 0 < L := by linarith
  have eq : L - L / (1 + 1 / (23232 * (n : Real)^2)) =
      L / (23232 * (n : Real)^2 + 1) := by
    field_simp
    ring
  refine le_trans ?_ (sub_le_sub_left hm L)
  rw [eq]
  field_simp
  have ns : (1:Real) <= (n : Real)^2 := by nlinarith
  linarith only [hp, mul_le_mul_of_nonneg_right hl (sq_nonneg (n : Real)),
    mul_le_mul_of_nonneg_left ns hp.le]

theorem multiplier_gap {n : Nat} (hn : 0 < n) {L L0 M : Real}
    (hp : 0 < L0) (hl : 23/24 * L0 <= L)
    {A : Type} (f : A -> Nat -> Real) (H R Q : A -> Real)
    (h : forall a, Estimates n L L0 (H a) (R a) (Q a) (f a))
    (best : forall C : Real, 0 <= C ->
      (forall a, H a <= C * (diss n (f a) + Q a)) -> M <= C) :
    And (M <= L / (1 + 1 / (23232 * (n : Real)^2)))
      (L0 / (25000 * (n : Real)^2) <= L - M) := by
  have lp : 0 < L := by linarith
  have hm : M <= L / (1 + 1 / (23232 * (n : Real)^2)) :=
    best _ (by positivity) (fun a => pointwise hn hp hl (h a))
  exact And.intro hm (additive hn hp hl hm)

end UniformNetwork
#print axioms UniformNetwork.multiplier_gap
