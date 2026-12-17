import Mathlib

/-!
Kur.Base: the scalar functions behind the weight bound on grid-shaped states.

Here `b x = x*(1-x)`, `F l x = max 0 (1 + l*b(cos x))` and `grid q l`, the sum of `F l` over the
q equally spaced angles 0, 2pi/q, ..., 2pi(q-1)/q. The idea (used in Kur.Exclude): for an edge
weight a in [0,1] the quantity a*(1 + l*b(cos d)) is largest at a = 1 or a = 0, so it is at most
`F l d`, and `grid q l` adds these maxima over one copy of each grid angle. This file also
proves the Lipschitz (slope) bounds `bLip`, `maxLip`, `fLip`, which turn an error in the angle
into an error in `F`. Only elementary real analysis is used (triangle inequality, |cos x - cos y|
<= |x - y|); we did not look for a published source for these routine estimates.
Used by Kur.Small, Kur.Apply, Kur.Population, Kur.Tail and Kur.Exclude.
-/
noncomputable section
open Real Finset
namespace Kur

/-- `b x = x*(1-x)`, applied below to `x = cos(theta_i - theta_j)`. It vanishes at `x = 0, 1`
and equals `-2` at `x = -1`; at quarter-turn multiples this separates opposite clusters (`-2`)
from equal or adjacent ones (`0`), which the trace test in Kur.Exact uses. -/
def b (x : ℝ) := x * (1-x)
/-- `F l x = max 0 (1 + l*b(cos x))`: the largest value of `a*(1 + l*b(cos x))` over weights
`a` in `[0,1]` (take `a = 1` if the bracket is positive, `a = 0` otherwise). -/
def F (l x : ℝ) := max 0 (1+l*b (cos x))
/-- For `q > 0`, `2*pi/q` is the angle between successive points of the equally spaced q-grid. -/
def step (q : ℕ) := 2*π/q
/-- Sum of `F l` over the q grid angles `i*step q`, `i < q`. -/
def grid (q : ℕ) (l : ℝ) := ∑ i ∈ range q, F l (i * step q)

/-- `b` is 3-Lipschitz on `[-1,1]`: `b x - b y = (1-x-y)*(x-y)` and `|1-x-y| <= 3`. -/
theorem bLip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |b x - b y| ≤ 3 * |x-y| := by
  rw [show b x - b y = (1-x-y)*(x-y) by unfold b; ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le] at *
  constructor <;> linarith

/-- Taking `max 0 _` never increases distances: `|max 0 x - max 0 y| <= |x - y|`. Checked by
splitting on the signs of `x` and `y`; if `x >= 0 >= y` the two maxima are `x` and `0`, at
distance `x <= x - y = |x - y|`, and the other mixed case is symmetric. -/
theorem maxLip (x y : ℝ) : |max 0 x - max 0 y| ≤ |x-y| := by
  -- four sign cases for (x, y); in each, `max` is replaced by `0` or by the variable, and
  -- linarith compares the two sides using x - y <= |x - y| and y - x <= |x - y|
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with g|g <;>
    simp only [max_eq_left, max_eq_right, h,g] <;> rw [abs_le] <;>
    constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]

/-- For `0 <= l <= 4`, `F l` is 12-Lipschitz in the angle: `|F l x - F l y| <= 12*|x - y|`.
Chain: cos is 1-Lipschitz, `b` is 3-Lipschitz on `[-1,1]` (`bLip`), multiplying by `l <= 4`
gives 12, and `max 0` does not increase it (`maxLip`). -/
theorem fLip {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 4) (x y : ℝ) :
    |F l x - F l y| ≤ 12 * |x-y| := by
  -- step 1: |cos x - cos y| <= |x - y|, from cos x - cos y = -2 sin((x+y)/2) sin((x-y)/2),
  -- |sin| <= 1 for the first factor and |sin t| <= |t| for the second
  have h : |cos x - cos y| ≤ |x-y| := by
    rw [cos_sub_cos, abs_mul, abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hx := mul_le_mul_of_nonneg_left (abs_sin_le_one ((x+y)/2)) (by norm_num : (0:ℝ)≤2)
    have hy := abs_sin_le_abs (x := (x-y)/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hy
    nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg (sin ((x-y)/2)))]
  unfold F
  -- step 2: drop the outer `max 0` using `maxLip`
  apply (maxLip _ _).trans
  -- step 3: the difference of the brackets is l*(b(cos x) - b(cos y))
  rw [show 1+l*b (cos x)-(1+l*b (cos y))=l*(b (cos x)-b (cos y)) by ring,
    abs_mul,abs_of_nonneg hl]
  -- step 4: with B = |b(cos x) - b(cos y)| >= 0 we have l*B <= 4*B (supplied), B <= 3*|cos x - cos y|
  -- (bLip) and |cos x - cos y| <= |x - y| (step 1), so l*B <= 12*|x - y|
  nlinarith [bLip (abs_cos_le_one x) (abs_cos_le_one y),
    mul_le_mul_of_nonneg_right hu (abs_nonneg (b (cos x)-b (cos y)))]
end Kur
