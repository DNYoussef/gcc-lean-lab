import Ordering

namespace StepValues
noncomputable section

def x (t : Real) : Real := (1+3*t/4)^((1:Real)/3)
def y (t : Real) : Real := (1+3*t/8)^((1:Real)/3)

def A (W d : Real) : Real :=
  W * (DirectionOrdering.baseA (d/W) ((1+3*(d/W)/4)^((1:Real)/3))) ^ ((2:Real)/3)

def B (W d : Real) : Real :=
  W * (DirectionOrdering.baseB (d/W) ((1+3*(d/W)/8)^((1:Real)/3))) ^ ((4:Real)/3)

structure Data (W d : Real) : Prop where
  xpos : 0 < x (d/W)
  ypos : 0 < y (d/W)
  hx : (x (d/W))^3 = 1+3*(d/W)/4
  hy : (y (d/W))^3 = 1+3*(d/W)/8
  ha : (A W d / W)^3 = (DirectionOrdering.baseA (d/W) (x (d/W)))^2
  hb : (B W d / W)^3 = (DirectionOrdering.baseB (d/W) (y (d/W)))^4
  apos : 0 < A W d
  bpos : 0 < B W d

private theorem cube {z : Real} (hz : 0 < z) (n : Nat) :
    (z^((n:Real)/3))^3 = z^n := by
  rw [<- Real.rpow_mul_natCast hz.le, show (n:Real)/3 * ((3:Nat):Real) = n by
    push_cast
    ring, Real.rpow_natCast]

theorem data {W d : Real} (hW : 0<W) (low : -W<d) (hn : Ne d 0) : Data W d := by
  have ht : -1 < d/W := by
    have h := div_pos (show 0 < d+W by linarith only [low]) hW
    rw [add_div, div_self hW.ne'] at h
    linarith only [h]
  have dn : Ne (d/W) 0 := div_ne_zero hn hW.ne'
  have rx : 0 < 1+3*(d/W)/4 := by linarith only [ht]
  have ry : 0 < 1+3*(d/W)/8 := by linarith only [ht]
  have hx : (x (d/W))^3 = 1+3*(d/W)/4 := by simpa [x] using cube rx 1
  have hy : (y (d/W))^3 = 1+3*(d/W)/8 := by simpa [y] using cube ry 1
  have cmp := DirectionOrdering.base_comparison (d/W) (x (d/W)) (y (d/W)) ht dn hx hy
  have pa := lt_of_le_of_lt (sq_nonneg _) cmp.2
  have pb := cmp.1
  refine { xpos := Real.rpow_pos_of_pos rx _, ypos := Real.rpow_pos_of_pos ry _,
           hx := hx, hy := hy, ha := ?_, hb := ?_,
           apos := mul_pos hW (Real.rpow_pos_of_pos pa _),
           bpos := mul_pos hW (Real.rpow_pos_of_pos pb _) }
  next =>
    have scale : A W d / W = (DirectionOrdering.baseA (d/W) (x (d/W))) ^ ((2:Real)/3) := by
      apply (div_eq_iff hW.ne').mpr
      exact mul_comm _ _
    rw [scale]
    simpa using cube pa 2
  next =>
    have scale : B W d / W = (DirectionOrdering.baseB (d/W) (y (d/W))) ^ ((4:Real)/3) := by
      apply (div_eq_iff hW.ne').mpr
      exact mul_comm _ _
    rw [scale]
    simpa using cube pb 4

end
end StepValues

#print axioms StepValues.data
