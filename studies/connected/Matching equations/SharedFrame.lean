import SeparateFrames
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- A direct four-row proof. All coordinates are real. The two rows of g
   specify one change of frame used for all four rows simultaneously. -/
namespace SharedFrame
open SeparateFrames Real

noncomputable section

def inner2 (x y : Row) := x.1*y.1 + x.2*y.2

def cost (a b c d : Row) (g : Frame) :=
  SeparateFrames.sq (act a g) * SeparateFrames.sq (act b g) * SeparateFrames.sq (act c g) * SeparateFrames.sq (act d g)

theorem area (a b : Row) {g : Frame} (one : det g.1 g.2 = 1) :
    SeparateFrames.sq (act a g) * SeparateFrames.sq (act b g) =
    det a b ^ 2 + inner2 (act a g) (act b g) ^ 2 := by
  have h : det (act a g) (act b g) = det a b := by
    calc
      _ = det a b * det g.1 g.2 := by unfold act det; ring
      _ = _ := by rw [one, mul_one]
  rw [<- h]
  unfold SeparateFrames.sq inner2 det
  ring

theorem floor (a b c d : Row) {g : Frame} (one : det g.1 g.2 = 1) :
    |det a b * det c d|^2 <= cost a b c d g := by
  unfold cost
  rw [mul_assoc (SeparateFrames.sq (act a g) * _), area a b one, area c d one, sq_abs, mul_pow]
  exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (by positivity)

private theorem scales (D A B : Real) (hD : Ne D 0) (hab : A*B < 0) :
    Exists fun t : Real => Exists fun u : Real =>
      D*t*u = 1 /\ A*t^2+B*u^2 = 0 := by
  have ha : Ne A 0 := by rintro rfl; simp at hab
  have hr : 0 < -(A*B)/(A*D)^2 := div_pos (neg_pos.mpr hab)
    (sq_pos_of_ne_zero (mul_ne_zero ha hD))
  let r := -(A*B)/(A*D)^2
  let t := sqrt (sqrt r)
  have ht : 0 < t := sqrt_pos.mpr (sqrt_pos.mpr hr)
  have eq : t^4 = -(A*B)/(A*D)^2 := by
    calc
      t^4 = (t^2)^2 := by ring
      _ = r := by unfold t; rw [sq_sqrt (sqrt_nonneg r), sq_sqrt hr.le]
  have hz : A*D^2*t^4+B = 0 := by
    rw [eq]
    field_simp
    ring
  refine Exists.intro t (Exists.intro (1/(D*t)) (And.intro ?_ ?_))
  . field_simp
  . field_simp
    linear_combination hz

theorem realize (a b c d : Row) (hab : Ne (det a b) 0)
    (opposite : (det a c * det b d) * (det a d * det b c) < 0) :
    Exists fun g : Frame => det g.1 g.2 = 1 /\
      cost a b c d g = |det a b * det c d|^2 := by
  have hs : (det c b * det d b) * (det a c * det a d) < 0 := by
    convert opposite using 1
    unfold det
    ring
  have witness := scales _ _ _ hab hs
  let t := witness.choose
  let u := witness.choose_spec.choose
  have hu : det a b * t * u = 1 := witness.choose_spec.choose_spec.1
  have he : det c b*det d b*t^2+det a c*det a d*u^2 = 0 :=
    witness.choose_spec.choose_spec.2
  let g : Frame := ((b.2*t,-a.2*u),(-b.1*t,a.1*u))
  have unpack (x : Row) : act x g = (det x b*t, det a x*u) := by
    apply Prod.ext <;> simp only [act, g, det] <;> ring
  have one : det g.1 g.2 = 1 := by
    rw [<-hu]
    simp only [g, det]
    ring
  have orth : inner2 (act a g) (act b g) = 0 := by
    rw [unpack, unpack]
    simp only [inner2, det]
    ring
  have orth' : inner2 (act c g) (act d g) = 0 := by
    rw [unpack, unpack]
    simp only [inner2]
    linear_combination he
  refine Exists.intro g (And.intro one ?_)
  unfold cost
  rw [mul_assoc (SeparateFrames.sq (act a g) * _), area a b one, area c d one,
    orth, orth', sq_abs, mul_pow]
  ring

end
end SharedFrame
#print axioms SharedFrame.area
#print axioms SharedFrame.floor
#print axioms SharedFrame.realize
