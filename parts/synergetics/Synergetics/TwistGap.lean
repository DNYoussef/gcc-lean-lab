import Mathlib.Data.Nat.Choose.Basic

/-!
# Strict binomial gap for the delayed two-site examples

The correction for an excursion to a transverse wall is bounded by one
binomial coefficient. Compare successive product ratios after clearing
the positive denominators, keeping that entire extra term as a margin.

A mere ordering of the two products would leave a problem. One
endpoint can lose paths at the wall. In `binomial_margin` a common
decrease of the two indices opens a gap larger than a whole binomial
coefficient. The longer row starts at the smaller index, and both
indices must stay nonnegative.

For comparison, [DoslicVeljan2006], pp. 3-4, compare neighbors in
one row to show log-concavity. Here `descend` uses the adjacent
coefficient identity from [Mathlib2026] in two rows. A lower bound
on the shorter row pays for the extra summand. In `strict_gap` the
wall term fits inside that margin for either allowed value of a.

References
[DoslicVeljan2006] Tomislav Doslic and Darko Veljan.
Calculus proofs of some combinatorial inequalities.
Preprint, version 1, 2006. arxiv:math/0603405

[Mathlib2026] The mathlib community.
Mathlib.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist

/-- Binomial coefficients increase weakly up to the middle of a row. -/
private theorem choose_left {i j n : Nat} (le : i ≤ j) (half : j ≤ n/2) :
    n.choose i ≤ n.choose j := by
  -- Chain the adjacent comparisons only as far as the lower half of the row.
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]
    exact (ih (by omega) (by omega)).trans
      (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- One downward step in two binomial rows, starting from any upper
comparison at the next index. -/
private theorem descend {T L k h x y : Nat} (ht : L ≤ T) (hl : h < L) (hk : k < h)
    (hy : 0 < y) (upper : T.choose (k+1)*y ≤ x*L.choose (h+1)) :
    T.choose k * y + x < x * L.choose h := by
  -- Compare the two ratios after multiplying by the positive missing factor.
  have ratio : T.choose k*y * (h+1) < x*L.choose h * (k+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := L-h)
    calc
      _ = T.choose k * (L-h) * y * (h+1) := by ac_rfl
      -- The longer row has strictly more places left because its index is smaller.
      _ < T.choose k * (T-k) * y * (h+1) := by
        apply Nat.mul_lt_mul_of_pos_right _ (by omega)
        apply Nat.mul_lt_mul_of_pos_right _ hy
        exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
      -- Move both indices up by one so that the assumed product comparison applies.
      _ = T.choose (k+1)*y * (h+1) * (k+1) := by
        rw [← Nat.choose_succ_right_eq]
        ac_rfl
      _ ≤ x*L.choose (h+1) * (h+1) * (k+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ upper)
      _ = x*L.choose h * (k+1) * (L-h) := by
        rw [Nat.mul_assoc x, Nat.choose_succ_right_eq]
        ac_rfl
  -- Choosing h objects from h+1 already gives enough choices for the extra summand.
  have size : h+1 ≤ L.choose h := by
    have u := Nat.choose_le_choose h (show h+1 ≤ L by omega)
    rwa [Nat.choose_succ_self_right] at u
  -- The gap between indices leaves room for that summand after clearing h+1.
  apply Nat.lt_of_mul_lt_mul_right (a := h+1)
  rw [Nat.add_mul]
  calc
    _ < x*L.choose h * (k+1) + x*L.choose h :=
      Nat.add_lt_add_of_lt_of_le ratio (Nat.mul_le_mul_left _ size)
    _ = x*L.choose h * (k+2) := (Nat.mul_succ _ _).symm
    _ ≤ x*L.choose h * (h+1) := Nat.mul_le_mul_left _ (by omega)

/-- Any positive common descent of the two binomial indices creates a
strict margin larger than the original coefficient from the longer row. -/
theorem binomial_margin {T L K H j : Nat} (ht : L ≤ T) (hl : H < L)
    (hk : K < H) (hj : j < K) :
    T.choose (K-(j+1))*L.choose H + T.choose K <
    T.choose K * L.choose (H-(j+1)) := by
  -- Start from equal products and lower both indices together.
  induction j with
  | zero =>
    apply descend ht (by omega) (by omega) (Nat.choose_pos hl.le)
    rw [show K-(0+1)+1 = K by omega,show H-(0+1)+1 = H by omega]
  | succ j ih =>
    -- The previous strict bound supplies the weak hypothesis for another descent.
    apply descend ht (by omega) (by omega) (Nat.choose_pos hl.le)
    rw [show K-(j.succ+1)+1 = K-(j+1) by omega,
        show H-(j.succ+1)+1 = H-(j+1) by omega]
    exact le_trans (Nat.le_add_right _ _) (ih (by omega)).le

/-- The product for one endpoint is larger than the other product even
after subtracting the entire upper bound for exceptional walks. -/
theorem strict_gap (m a s : Nat) (hm : 7 ≤ m) (ha : a = 2 ∨ a = 3)
    (hs : 2*s+a = m+1) :
    (4*m-2+s).choose (2*m-1-s-a) * (4*m-2).choose (2*m-1-1) +
      (4*m-2+s).choose (2*s-2) <
    (4*m-2+s).choose (2*m-1-s-1) * (4*m-2).choose (2*m-1-a) := by
  -- For a equal to two or three the common descent has length one or two.
  have margin := binomial_margin (T := 4*m-2+s) (L := 4*m-2)
    (K := 2*m-1-s-1) (H := 2*m-1-1) (j := a-2)
    (by omega) (by omega) (by omega) (by omega)
  rw [show 2*m-1-s-1-(a-2+1) = 2*m-1-s-a by omega,
      show 2*m-1-1-(a-2+1) = 2*m-1-a by omega] at margin
  -- The correction index lies to the left of the larger reserve coefficient.
  exact lt_of_le_of_lt (Nat.add_le_add_left (choose_left (by omega) (by omega)) _) margin

end Synergetics.Vacancy.Twist
