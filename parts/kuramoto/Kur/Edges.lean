import Kur.Shear

/-!
Kur.Edges: the per-edge bound behind the "near a quarter-turn configuration" test.

Setting: phases `a i + u i`, where the `a i` differ pairwise by multiples of a quarter turn
(`cos(a i - a j)` is 1, 0 or -1) and the offsets `u i` are small (at most 0.005 in absolute
value). `edge` bounds the pair contribution `a*J d x y` of Kur.Shear, with `a` the edge weight
in `[0,1]`, `d` the quarter-turn difference and `x, y` the two offsets, by an explicit quadratic
`R a (cos d)*(x^2 + y^2) + correction (cos d) x y`. The proof is a case split on `cos d`
(same cluster, adjacent clusters, opposite clusters), using Taylor-type bounds on sin and cos
for angles of absolute value at most 0.01 (`smallSin`) and the identity `s^2 = 1` for `s = sin d`
in the adjacent case. In `Kur.Square.nearSquare` the row score is negative if at most
`0.255*n` vertices share the row vertex's reference cluster, at least `0.245*n` occupy the
opposite reference cluster and the row's edge weights sum to at least `0.692*n`. Both
cluster counts are unweighted and the first includes the row vertex itself.
The test direction adapts the bulk test function of [LepsveridzeZhang2026] (Section 4,
eq. (14)). This comparison concerns the direction only. Kur.FineEdge uses sharper constants.

References.
[LepsveridzeZhang2026] S. Lepsveridze and S. Zhang, "Graphs with connectivity 3/4 - epsilon are
globally synchronizing", arXiv:2608.20010, 2026 (unrefereed preprint).
-/
noncomputable section
namespace Kur
open Real
set_option maxHeartbeats 1000000

/-- The coefficient of `x^2 + y^2` in the edge bound, as a function of the weight `a` and of
`c = cos d`. In the three quarter-turn cases it equals `4.75 - 2.76a` (c = 1), `1.39 - 2.76a`
(c = 0) and `0.01 - 2.76a` (c = -1). -/
def R (a c : ℝ) := 1.39+0.99*c^2+2.37*c-2.76*a
/-- The cross term `x*y` of the edge bound. Its unweighted sum over all ordered pairs, diagonal
included, is nonpositive when the offsets sum to zero (`corr` in Kur.Square). -/
def correction (c x y : ℝ) := 2.76*x*y - 1.98*c*x*y - 4.74*c^2*x*y

/-- Adjacent-cluster estimate. For `s = sin d` with `s^2 = 1`, `|t| <= 0.01` and `w >= 0`:
`-s*sin t*(1 + 0.98w + 1.4*t*s) + s*cos t*t <= -1.38*t^2 + 0.01*w`.
Reason: after using `s^2 = 1` the left side is
`s*(t cos t - sin t) - 0.98*s*sin t*w - 1.4*t*sin t`. The first term is at most `0.007 t^2`
(`smallSin`), the second at most `0.0098 w` (as `|sin t| <= |t| <= 0.01`), and `t sin t` is at
least `0.999 t^2`, which gives the strongly negative `-1.4 t sin t`. -/
theorem adj (s t w : ℝ) (hs : s^2=1) (ht : |t| ≤ 0.01) (hw : 0 ≤ w) :
    -s*sin t*(1+0.98*w+1.4*t*s)+s*cos t*t ≤ -1.38*t^2+0.01*w := by
  -- small-angle facts: |t cos t - sin t| <= 0.007 t^2 (k) and 0.999 t^2 <= t sin t (l)
  obtain ⟨_,k,l,_⟩ := smallSin ht
  -- s^2 = 1 forces |s| = 1, so multiplying by s does not change absolute values
  have sa : |s|=1 := by nlinarith [sq_abs s,abs_nonneg s]
  have p := mul_le_mul_of_nonneg_left k (abs_nonneg s)
  rw [← abs_mul,sa,one_mul] at p
  -- |s sin t w| <= 0.01 w, from |sin t| <= |t| <= 0.01 and w >= 0
  have v := mul_le_mul_of_nonneg_right ((abs_sin_le_abs (x:=t)).trans ht) hw
  have e : |s*sin t*w| ≤ 0.01*w := by rw [abs_mul,abs_mul,sa,one_mul,abs_of_nonneg hw]; exact v
  -- algebraic regrouping of the left side, using s^2 = 1 for the term 1.4 t s^2 sin t
  have id : -s*sin t*(1+0.98*w+1.4*t*s)+s*cos t*t =
      s*(t*cos t-sin t)-0.98*(s*sin t*w)-1.4*(t*sin t) := by
    linear_combination -1.4*t*sin t*hs
  -- add the three bounds: 0.007 t^2 + 0.98*0.01 w - 1.4*0.999 t^2 <= -1.38 t^2 + 0.01 w
  rw [id]; linarith [abs_le.mp p,abs_le.mp e,sq_nonneg t]

/-- Edge bound. Let `a` in `[0,1]` be an edge weight, `d` a quarter-turn phase difference
(`cos d` is 1, 0 or -1) and `|x|, |y| <= 0.005` the two offsets. Then
`a*J d x y <= R a (cos d)*(x^2+y^2) + correction (cos d) x y`, where `J` is the pair term of
the Hessian test (Kur.Shear). Case `cos d = 1`: `J <= 1.98 (x-y)^2`. Case `cos d = 0`: `adj`
and `(1-a)*(x+y)^2 >= 0`. Case `cos d = -1`: `J <= -2.76 (x^2+y^2)`. -/
theorem edge {a d x y : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hc : cos d = 1 ∨ cos d = 0 ∨ cos d = -1) (hx : |x| ≤ 0.005) (hy : |y| ≤ 0.005) :
    a*J d x y ≤ R a (cos d)*(x^2+y^2) + correction (cos d) x y := by
  -- |x - y| <= |x| + |y| <= 0.01, so the small-angle bounds apply to x - y
  have h : |x-y| ≤ 0.01 := (abs_sub x y).trans (by linarith)
  have w : 0 ≤ x^2+y^2 := by positivity
  have u := mul_le_mul_of_nonneg_right ha.2 w
  have s := sin_sq_add_cos_sq d
  have v := smallSin h
  -- rewrite J with the addition formulas for cos(d + (x - y)) and sin(d + (x - y)); the
  -- first factor is cos or sin of d plus the offset difference, the second factor is bracketed
  have j : J d x y = (cos d*cos (x-y)-sin d*sin (x-y)) *
      (1+0.98*(x^2+y^2)-(1+1.96*x*y)*cos d+1.4*(x-y)*sin d) +
        (sin d*cos (x-y)+cos d*sin (x-y))*(x-y) := by rw [J,cos_add,sin_add]
  unfold R correction
  rcases hc with c|c|c
  -- same cluster: sin d = 0, cos d = 1, so J = 0.98 cos(x-y) (x-y)^2 + sin(x-y)(x-y)
  -- <= 1.98 (x-y)^2 using cos <= 1 and t sin t <= t^2. With w = x^2+y^2 the proposed bound exceeds
  -- a*1.98*(x-y)^2 by 1.98*(1-a)*(x-y)^2 + (2.76*(1-a)+0.01)*w, which is nonnegative
  · have b : sin d=0 := by nlinarith
    have f : J d x y ≤ 1.98*(x-y)^2 := by
      rw [j,c,b]
      linarith [mul_le_mul_of_nonneg_right (cos_le_one (x-y)) (sq_nonneg (x-y)),v.2.2.2]
    rw [c]
    linarith [mul_le_mul_of_nonneg_left f ha.1,mul_le_mul_of_nonneg_right ha.2 (sq_nonneg (x-y))]
  -- adjacent clusters: cos d = 0 and sin d = +-1; `adj` gives J <= -1.38 (x-y)^2 + 0.01 (x^2+y^2);
  -- the slack is (1-a)*(1.38 (x+y)^2 + 0.01 (x^2+y^2)) >= 0, which linarith checks
  · have f : J d x y ≤ -1.38*(x-y)^2+0.01*(x^2+y^2) := by
      rw [j,c]
      linarith [adj (sin d) (x-y) _ (by nlinarith) h w]
    rw [c]
    linarith [mul_le_mul_of_nonneg_left f ha.1,
      mul_nonneg (sub_nonneg.mpr ha.2) (sq_nonneg (x+y))]
  -- opposite clusters: for t = x - y, J = -cos t*(2 + 0.98 (x+y)^2) - t sin t; cos t >= 0.9
  -- and t sin t >= 0 give J <= -1.8, while x^2+y^2 <= 0.00005 gives -2.76 (x^2+y^2) >= -0.00014
  · have b : sin d=0 := by nlinarith
    have sq : x^2+y^2 ≤ 0.00005 := by nlinarith [sq_abs x,sq_abs y,abs_nonneg x,abs_nonneg y]
    have ct : 0.9 ≤ cos (x-y) := by
      nlinarith [one_sub_sq_div_two_le_cos (x:=x-y),sq_abs (x-y),abs_nonneg (x-y)]
    have f : J d x y ≤ -2.76*(x^2+y^2) := by
      rw [j,c,b]
      linarith [mul_nonneg (by linarith : 0 ≤ cos (x-y)) (sq_nonneg (x+y)),v.2.2.1,sq_nonneg (x-y)]
    rw [c]
    linarith [mul_le_mul_of_nonneg_left f ha.1]
