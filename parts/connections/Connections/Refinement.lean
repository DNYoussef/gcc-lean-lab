import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Error bounds for a single scalar answer in its original units. -/
namespace Connections.Refinement

private theorem stepTriangle (a b t : Real) : |a-t| <= |a-b| + |b-t| := by
  calc
    |a-t| = |(a-b)+(b-t)| := by ring_nf
    _ <= _ := abs_add_le _ _

/-- The fine error is at most q/(1-q) times the observed change,
provided q bounds the ratio of the two actual errors. -/
theorem pairBound {a b t q : Real} (hq : 0 <= q) (hlt : q < 1)
    (hs : |b-t| <= q * |a-t|) :
    |b-t| <= q * |b-a| / (1-q) := by
  have h := mul_le_mul_of_nonneg_left (stepTriangle a b t) hq
  rw [abs_sub_comm a b] at h
  have hp : 0 < 1-q := sub_pos.mpr hlt
  field_simp
  linarith

/-- Each of two last updates supplies an upper bound for the last error. -/
theorem tripleBound {a b c t q r : Real} (hq : 0 <= q) (hlq : q < 1)
    (hr : 0 <= r) (hlr : r < 1) (hab : |b-t| <= q*|a-t|)
    (hbc : |c-t| <= r*|b-t|) :
    |c-t| <= min (r * (q*|b-a|/(1-q))) (r*|c-b|/(1-r)) := by
  exact le_min (hbc.trans (mul_le_mul_of_nonneg_left (pairBound hq hlq hab) hr))
    (pairBound hr hlr hbc)

/-- Allow independent absolute errors on the coarse and fine readouts.
The contraction hypothesis concerns the underlying discretizations. -/
theorem roundedPair {a b x y t q u v : Real} (hq : 0 <= q) (hl : q < 1)
    (hs : |b-t| <= q*|a-t|) (hx : |a-x| <= u) (hy : |y-b| <= v) :
    |y-t| <= (q*(|y-x|+u)+v)/(1-q) := by
  have ha := stepTriangle a x t
  have hb := stepTriangle x y t
  rw [abs_sub_comm x y] at hb
  have he : |a-t| <= u + |y-x| + |y-t| := by linarith
  have hm := mul_le_mul_of_nonneg_left he hq
  have hf := stepTriangle y b t
  have hp : 0 < 1-q := sub_pos.mpr hl
  field_simp
  linarith

/-- A reference-free test in relative units, from an absolute certificate. -/
theorem relativeOfAbsolute {y t B tol : Real}
    (ht : 0 <= tol) (he : |y-t| <= B) (haccept : B <= tol * (|y|-B)) :
    |y-t| <= tol * |t| := by
  have h := abs_add_le (y-t) t
  rw [sub_add_cancel] at h
  have hlow : |y|-B <= |t| := by linarith
  exact he.trans (haccept.trans (mul_le_mul_of_nonneg_left hlow ht))

/-- A strictly decreasing pair of changes with apparent factor 1/4
is consistent with any prescribed lower bound on the last error. -/
theorem smallChanges {d B : Real} (hd : 0 < d) (hB : 0 <= B) :
    exists a b c t : Real, |b-a| = 4*d /\ |c-b| = d /\ B < |c-t| := by
  refine Exists.intro 0 (Exists.intro (4*d) (Exists.intro (5*d) (Exists.intro (5*d+B+1) ?_)))
  have h1 : 0 <= 4*d-0 := by linarith
  have h2 : 0 <= 5*d-4*d := by linarith
  have h3 : 5*d-(5*d+B+1) <= 0 := by linarith
  rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonpos h3]
  exact And.intro (by ring) (And.intro (by ring) (by linarith))

/-- With target zero and coarse reading one the constant is attained. -/
theorem pairSharp {q : Real} (hq : 0 <= q) (hlt : q < 1) :
    |q-0| = q*|(1:Real)-0| /\ |q-0| = q*|q-1|/(1-q) := by
  have hn : q-1 <= 0 := by linarith
  have hp : 0 < 1-q := sub_pos.mpr hlt
  simp only [sub_zero, abs_of_nonneg hq, abs_one, mul_one, abs_of_nonpos hn]
  constructor
  . trivial
  . field_simp
    ring

/-- Combining two-sided second-derivative midpoint error estimates:
D is the coarse common scale, and the fine scale is D/4. -/
theorem fromCurvatureBounds {a b t D : Real}
    (lo : (7/24)*D <= |a-t|) (hi : |b-t| <= (1/3)*(D/4)) :
    |b-t| <= (2/7)*|a-t| := by
  linarith

end Connections.Refinement
