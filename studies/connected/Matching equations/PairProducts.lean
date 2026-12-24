import SeparateFrames
import Mathlib.Tactic.Ring

namespace PairProducts
open SeparateFrames

theorem pluecker (a b c d : Row) :
    det a b * det c d + det a d * det b c = det a c * det b d := by
  unfold det
  ring

private theorem balance (x y z : Real) (h : x + z = y) :
    (|x| + |y| + |z|) / 2 = max |x| (max |y| |z|) := by
  have h1 := le_max_left |x| (max |y| |z|)
  have h2 := (le_max_left |y| |z|).trans (le_max_right |x| _)
  have h3 := (le_max_right |y| |z|).trans (le_max_right |x| _)
  apply le_antisymm
  . have sign (v : Real) : |v| = v \/ |v| = -v := by
      rcases le_total 0 v with hv | hv
      . exact Or.inl (abs_of_nonneg hv)
      exact Or.inr (abs_of_nonpos hv)
    rcases sign x with hx | hx <;> rcases sign y with hy | hy <;>
      rcases sign z with hz | hz <;> linarith only [h, h1, h2, h3, hx, hy, hz]
  . apply max_le
    . have hx : |x| <= |y| + |z| := by
        rw [show x = y - z by linarith]
        exact abs_sub y z
      linarith only [hx]
    apply max_le
    . have hy : |y| <= |x| + |z| := by rw [<- h]; exact abs_add_le x z
      linarith only [hy]
    . have hz : |z| <= |y| + |x| := by
        rw [show z = y - x by linarith]
        exact abs_sub y x
      linarith only [hz]

theorem half_sum (a b c d : Row) :
    (|det a b * det c d| + |det a c * det b d| + |det a d * det b c|) / 2 =
      max |det a b * det c d| (max |det a c * det b d| |det a d * det b c|) :=
  balance _ _ _ (pluecker a b c d)

theorem canonical {a b : Real} (ha : 0 < a) (hb : 0 < b) :
    let u : Row := (1,0)
    let v : Row := (0,1)
    let w : Row := (1,1)
    let t : Row := (a+b,a)
    |det u v * det w t| = b /\ |det u w * det v t| = a+b /\ |det u t * det v w| = a := by
  dsimp only
  simp [det, abs_of_pos ha, abs_of_pos hb]
  rw [abs_of_nonpos (by linarith : -b + -a <= 0)]
  ring

def scale (s : Real) (a : Row) : Row := (s*a.1, s*a.2)

private theorem product (a b c d : Row) (r s t u : Real) :
    |det (scale r a) (scale s b) * det (scale t c) (scale u d)| =
      |r*s*t*u| * |det a b * det c d| := by
  rw [<- abs_mul]
  unfold scale det
  dsimp only
  ring_nf

theorem rescale (a b c d : Row) {r s t u : Real}
    (hr : Ne r 0) (hs : Ne s 0) (ht : Ne t 0) (hu : Ne u 0) :
    let k := |r*s*t*u|
    0 < k /\
    |det (scale r a) (scale s b) * det (scale t c) (scale u d)| = k * |det a b * det c d| /\
    |det (scale r a) (scale t c) * det (scale s b) (scale u d)| = k * |det a c * det b d| /\
    |det (scale r a) (scale u d) * det (scale s b) (scale t c)| = k * |det a d * det b c| := by
  dsimp only
  rw [product, product, product, show r*t*s*u = r*s*t*u by ring,
    show r*u*s*t = r*s*t*u by ring]
  exact And.intro (abs_pos.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) ht) hu))
    (And.intro rfl (And.intro rfl rfl))

#print axioms pluecker
#print axioms half_sum
#print axioms canonical
#print axioms rescale

end PairProducts
