import Kur.Shear
noncomputable section
namespace Kur
open Real
set_option maxHeartbeats 1000000
def R (a c : ℝ) := 1.39+0.99*c^2+2.37*c-2.76*a
def correction (c x y : ℝ) := 2.76*x*y - 1.98*c*x*y - 4.74*c^2*x*y
theorem adj (s t w : ℝ) (hs : s^2=1) (ht : |t| ≤ 0.01) (hw : 0 ≤ w) :
    -s*sin t*(1+0.98*w+1.4*t*s)+s*cos t*t ≤ -1.38*t^2+0.01*w := by
  obtain ⟨_,k,l,_⟩ := smallSin ht
  have sa : |s|=1 := by nlinarith [sq_abs s,abs_nonneg s]
  have p := mul_le_mul_of_nonneg_left k (abs_nonneg s)
  rw [← abs_mul,sa,one_mul] at p
  have v := mul_le_mul_of_nonneg_right ((abs_sin_le_abs (x:=t)).trans ht) hw
  have e : |s*sin t*w| ≤ 0.01*w := by rw [abs_mul,abs_mul,sa,one_mul,abs_of_nonneg hw]; exact v
  have id : -s*sin t*(1+0.98*w+1.4*t*s)+s*cos t*t =
      s*(t*cos t-sin t)-0.98*(s*sin t*w)-1.4*(t*sin t) := by
    linear_combination -1.4*t*sin t*hs
  rw [id]; linarith [abs_le.mp p,abs_le.mp e,sq_nonneg t]

theorem edge {a d x y : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hc : cos d = 1 ∨ cos d = 0 ∨ cos d = -1) (hx : |x| ≤ 0.005) (hy : |y| ≤ 0.005) :
    a*J d x y ≤ R a (cos d)*(x^2+y^2) + correction (cos d) x y := by
  have h : |x-y| ≤ 0.01 := (abs_sub x y).trans (by linarith)
  have w : 0 ≤ x^2+y^2 := by positivity
  have u := mul_le_mul_of_nonneg_right ha.2 w
  have s := sin_sq_add_cos_sq d
  have v := smallSin h
  have j : J d x y = (cos d*cos (x-y)-sin d*sin (x-y)) *
      (1+0.98*(x^2+y^2)-(1+1.96*x*y)*cos d+1.4*(x-y)*sin d) +
        (sin d*cos (x-y)+cos d*sin (x-y))*(x-y) := by rw [J,cos_add,sin_add]
  unfold R correction
  rcases hc with c|c|c
  · have b : sin d=0 := by nlinarith
    have f : J d x y ≤ 1.98*(x-y)^2 := by
      rw [j,c,b]
      linarith [mul_le_mul_of_nonneg_right (cos_le_one (x-y)) (sq_nonneg (x-y)),v.2.2.2]
    rw [c]
    linarith [mul_le_mul_of_nonneg_left f ha.1,mul_le_mul_of_nonneg_right ha.2 (sq_nonneg (x-y))]
  · have f : J d x y ≤ -1.38*(x-y)^2+0.01*(x^2+y^2) := by
      rw [j,c]
      linarith [adj (sin d) (x-y) _ (by nlinarith) h w]
    rw [c]
    linarith [mul_le_mul_of_nonneg_left f ha.1,
      mul_nonneg (sub_nonneg.mpr ha.2) (sq_nonneg (x+y))]
  · have b : sin d=0 := by nlinarith
    have sq : x^2+y^2 ≤ 0.00005 := by nlinarith [sq_abs x,sq_abs y,abs_nonneg x,abs_nonneg y]
    have ct : 0.9 ≤ cos (x-y) := by
      nlinarith [one_sub_sq_div_two_le_cos (x:=x-y),sq_abs (x-y),abs_nonneg (x-y)]
    have f : J d x y ≤ -2.76*(x^2+y^2) := by
      rw [j,c,b]
      linarith [mul_nonneg (by linarith : 0 ≤ cos (x-y)) (sq_nonneg (x+y)),v.2.2.1,sq_nonneg (x-y)]
    rw [c]
    linarith [mul_le_mul_of_nonneg_left f ha.1]
