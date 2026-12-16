import Mathlib
noncomputable section
open Real Finset
namespace Kur
def b (x : ℝ) := x * (1-x)
def F (l x : ℝ) := max 0 (1+l*b (cos x))
def step (q : ℕ) := 2*π/q
def grid (q : ℕ) (l : ℝ) := ∑ i ∈ range q, F l (i * step q)
theorem bLip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |b x - b y| ≤ 3 * |x-y| := by
  rw [show b x - b y = (1-x-y)*(x-y) by unfold b; ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le] at *
  constructor <;> linarith
theorem maxLip (x y : ℝ) : |max 0 x - max 0 y| ≤ |x-y| := by
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with g|g <;>
    simp only [max_eq_left, max_eq_right, h,g] <;> rw [abs_le] <;>
    constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]
theorem fLip {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 4) (x y : ℝ) :
    |F l x - F l y| ≤ 12 * |x-y| := by
  have h : |cos x - cos y| ≤ |x-y| := by
    rw [cos_sub_cos, abs_mul, abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hx := mul_le_mul_of_nonneg_left (abs_sin_le_one ((x+y)/2)) (by norm_num : (0:ℝ)≤2)
    have hy := abs_sin_le_abs (x := (x-y)/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hy
    nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg (sin ((x-y)/2)))]
  unfold F
  apply (maxLip _ _).trans
  rw [show 1+l*b (cos x)-(1+l*b (cos y))=l*(b (cos x)-b (cos y)) by ring,
    abs_mul,abs_of_nonneg hl]
  nlinarith [bLip (abs_cos_le_one x) (abs_cos_le_one y),
    mul_le_mul_of_nonneg_right hu (abs_nonneg (b (cos x)-b (cos y)))]
end Kur
