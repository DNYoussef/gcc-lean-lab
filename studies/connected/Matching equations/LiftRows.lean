import Points
import FourRows

namespace LiftRows
open Points
noncomputable section

def realRow (x : ZRow) : SeparateFrames.Row := (x.1, x.2)

private theorem cast_edge (x y : ZRow) :
    |SeparateFrames.det (realRow x) (realRow y)| = (edge x y : Real) := by
  simp [edge, Points.det, SeparateFrames.det, realRow]

private theorem nonzero {x y : ZRow} (h : 0 < edge x y) :
    Ne (SeparateFrames.det (realRow x) (realRow y)) 0 := by
  apply abs_pos.mp
  rw [cast_edge]
  exact_mod_cast h

private theorem value_eq (a b c d : ZRow) :
    FourRows.value (realRow a) (realRow b) (realRow c) (realRow d) =
      (height a b c d : Real) := by
  unfold FourRows.value
  rw [PairProducts.half_sum]
  simp only [abs_mul, cast_edge, height, X, Y, Z, Nat.cast_max, Nat.cast_mul]

theorem half_sum (a b c d : ZRow) :
    X a b c d + Y a b c d + Z a b c d = 2 * height a b c d := by
  have h := value_eq a b c d
  unfold FourRows.value at h
  simp only [abs_mul, cast_edge] at h
  rw [div_eq_iff (by norm_num : Ne (2 : Real) 0), mul_comm _ (2 : Real)] at h
  unfold X Y Z
  exact_mod_cast h

theorem attained {a b c d : ZRow} (h : Good a b c d) :
    FourRows.minimum (SharedFrame.cost (realRow a) (realRow b) (realRow c) (realRow d))
      ((height a b c d : Real)^2) := by
  rw [<- value_eq]
  exact FourRows.attained _ _ _ _ (nonzero h.ab) (nonzero h.ac) (nonzero h.ad)
    (nonzero h.bc) (nonzero h.bd) (nonzero h.cd)

end
end LiftRows

#print axioms LiftRows.half_sum
#print axioms LiftRows.attained
