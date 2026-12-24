import SharedFrame
import PairProducts

/- Volume I, Proposition 11.48. Squaring avoids accumulating roots.
   Separating the two pairs costs nothing only at simultaneous right angles. -/
namespace FourRows
open SharedFrame SeparateFrames

noncomputable section

def value (a b c d : Row) :=
  (|det a b * det c d| + |det a c * det b d| + |det a d * det b c|) / 2

def minimum (objective : Frame -> Real) (m : Real) : Prop :=
  (Exists fun g : Frame => det g.1 g.2 = 1 /\ objective g = m) /\
  forall g : Frame, det g.1 g.2 = 1 -> m <= objective g

private theorem opposite {x y : Real} (hx : Ne x 0) (hy : Ne y 0)
    (h : |x-y| = |x| + |y|) : x*y < 0 := by
  have hs := congrArg (fun t : Real => t^2) h
  dsimp only at hs
  rw [sq_abs, add_sq, sq_abs, sq_abs] at hs
  linarith only [hs, mul_pos (abs_pos.mpr hx) (abs_pos.mpr hy)]

private theorem leading_pair (a b c d : Row) (hab : Ne (det a b) 0)
    (p : Ne (det a c * det b d) 0) (q : Ne (det a d * det b c) 0)
    (h : value a b c d = |det a b * det c d|) :
    minimum (cost a b c d) (value a b c d ^ 2) := by
  have inc := PairProducts.pluecker a b c d
  have hs := opposite p q (by
    rw [show det a c * det b d - det a d * det b c = det a b * det c d by
      linarith only [inc]]
    unfold value at h
    linarith only [h])
  rw [h]
  exact And.intro (realize a b c d hab hs) (fun _ hg => SharedFrame.floor a b c d hg)

private theorem flip (x y : Row) : det x y = -det y x := by unfold det; ring

theorem attained (a b c d : Row) (ab : Ne (det a b) 0) (ac : Ne (det a c) 0)
    (ad : Ne (det a d) 0) (bc : Ne (det b c) 0) (bd : Ne (det b d) 0)
    (cd : Ne (det c d) 0) :
    minimum (cost a b c d) (value a b c d ^ 2) := by
  have h : value a b c d =
      max |det a b * det c d| (max |det a c * det b d| |det a d * det b c|) :=
    PairProducts.half_sum a b c d
  rcases le_total (max |det a c * det b d| |det a d * det b c|) |det a b * det c d|
    with h1 | h1
  . rw [max_eq_left h1] at h
    exact leading_pair a b c d ab (mul_ne_zero ac bd) (mul_ne_zero ad bc) h
  rw [max_eq_right h1] at h
  rcases le_total |det a d * det b c| |det a c * det b d| with h2 | h2
  . have hc : cost a b c d = cost a c b d := by funext g; unfold cost; ring
    have hv : value a b c d = value a c b d := by
      unfold value
      rw [flip c b, mul_neg, abs_neg]
      ring
    rw [hc, hv]
    apply leading_pair a c b d ac (mul_ne_zero ab cd)
      (mul_ne_zero ad (by rw [flip c b]; exact neg_ne_zero.mpr bc))
    rw [<- hv, h, max_eq_left h2]
  have hc : cost a b c d = cost a d b c := by funext g; unfold cost; ring
  have hv : value a b c d = value a d b c := by
    unfold value
    rw [flip d c, flip d b, mul_neg, mul_neg, abs_neg, abs_neg]
    ring
  rw [hc, hv]
  apply leading_pair a d b c ad (mul_ne_zero ab (by rw [flip d c]; exact neg_ne_zero.mpr cd))
    (mul_ne_zero ac (by rw [flip d b]; exact neg_ne_zero.mpr bd))
  rw [<- hv, h, max_eq_right h2]

theorem canonical_min {a b : Real} (ha : 0 < a) (hb : 0 < b) :
    minimum (cost (1,0) (0,1) (1,1) (a+b,a)) ((a+b)^2) := by
  have witness := attained (1,0) (0,1) (1,1) (a+b,a)
    (by norm_num [det]) (by norm_num [det]) (by simp [det, ha.ne'])
    (by norm_num [det]) (by simp [det]; linarith)
    (by simp [det, hb.ne'])
  have parts := PairProducts.canonical ha hb
  dsimp only at parts
  have hv : value (1,0) (0,1) (1,1) (a+b,a) = a+b := by
    unfold value
    rw [parts.1, parts.2.1, parts.2.2]
    ring
  rwa [hv] at witness

end
end FourRows
#print axioms FourRows.attained
#print axioms FourRows.canonical_min
