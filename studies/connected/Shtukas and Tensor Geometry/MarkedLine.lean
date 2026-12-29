import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Conditional algebra for a height inequality that counts each prime of
   contact once. Estimate has the shape of Theorem B in the preprint
   "The abc conjecture" (OpenAI, 11 December 2026, github.com/openai/math).
   The choice of slack in three_marks is the one made there for abc.
   Vojta (arXiv:math/9806171) relates abc to truncated counting on the line
   marked at 0, 1 and infinity.
   Here r counts the marks, including infinity only when it too is marked.
   The log heights, truncated contact and bounded terms are real variables,
   and the starting estimates and comparisons are hypotheses. Nothing here proves
   that such a bound exists or checks the preprint. -/
namespace MarkedLine

def Estimate (marks slack height contact cost : Real) : Prop :=
  (marks - 2 - slack) * height <= contact + cost

variable {r eta h n C H E B eps : Real}

/-- The same deficit of two survives the cancellation of the mark count.
    Assumes a nonnegative coefficient on height (at least three marks at
    small positive slack). For rational approximation H is the log denominator.
    E is the negative log approximation error. -/
theorem approximation (coeff : 0 <= r - 2 - eta)
    (line : Estimate r eta h n C) (height : H <= h)
    (count : n <= r*H - E + B) :
    E <= (2 + eta)*H + B + C := by
  unfold Estimate at line
  linarith only [line, count, mul_le_mul_of_nonneg_left height coeff]

/-- A bounded height discrepancy works for either sign, including two marks. -/
theorem bounded_height {R : Real} (line : Estimate r eta h n C)
    (height : abs (H - h) <= R) (count : n <= r*H - E + B) :
    E <= (2+eta)*H + B + C + abs (r-2-eta)*R := by
  have upper : (r-2-eta)*(H-h) <= abs (r-2-eta)*R := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left height (abs_nonneg _)
  unfold Estimate at line
  linarith only [line, upper, count]

/-- For fixed additive terms B and C, a stronger approximation exponent
    bounds the log denominator. -/
theorem cutoff (strict : eta < eps)
    (approx : E <= (2+eta)*H+B+C) (exceptional : (2+eps)*H <= E) :
    H <= (B+C)/(eps-eta) := by
  apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr strict)).mp
  have eq : (B+C)/(eps-eta)*(eps-eta) = B+C := by field_simp [ne_of_gt (sub_pos.mpr strict)]
  rw [eq]
  linarith only [approx, exceptional]

/-- Three marks. H is log c and B bounds the difference from log max(a,b).
    The chosen slack gives the requested coefficient on log radical n. -/
theorem three_marks (he : 0 < eps)
    (line : Estimate 3 (eps/(1+eps)) h n C) (height : H <= h+B) :
    H <= (1+eps)*n + ((1+eps)*C + B) := by
  have pos : 0 < 1 + eps := by linarith
  unfold Estimate at line
  have cancel : (1+eps)*((3-2-eps/(1+eps))*h) = h := by
    field_simp
    ring
  linarith only [height, cancel, mul_le_mul_of_nonneg_left line pos.le]

/-- If the log radical is at most three times log z, a fixed classical
    coefficient two bounds the common exponent p. The bound also uses a
    fixed additive term k and a fixed positive lower bound l on log z. -/
theorem powers {p z k l : Real}
    (positive : 0 < l) (minimum : l <= z) (rad : n <= 3*z)
    (abc : p*z <= 2*n+k) :
    p <= max 6 (6+k/l) := by
  by_cases small : p <= 6
  . exact small.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  apply (mul_le_mul_iff_of_pos_right positive).mp
  have eq : (6+k/l)*l = 6*l+k := by field_simp
  rw [eq]
  linarith only [rad, abc, mul_le_mul_of_nonneg_left minimum
    (sub_nonneg.mpr (le_of_not_ge small))]

#print axioms approximation
#print axioms bounded_height
#print axioms cutoff
#print axioms three_marks
#print axioms powers
end MarkedLine
