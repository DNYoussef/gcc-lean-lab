import LogBound
import UniformNetwork

/- The gasket log bound sharpens the path dissipation estimate. -/
namespace EntropyBridge
open SGAttainment PathFloor
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem sixth_sorted {x y : Real} (hy : 0 < y) (h : y <= x) :
    4*(x-y)^2 + 4*(x-y)^4/(3*(x+y)^2) + 2*(x-y)^6/(5*x*(x+y)^3) <= cost x y := by
  have hx := hy.trans_le h
  have prod : 0 <= x^2-y^2 := by nlinarith
  have l := mul_le_mul_of_nonneg_left (log_bound (div_pos hx hy)) prod
  rw [Real.log_div hx.ne' hy.ne'] at l
  have exact_bound :
      4*(x-y)^2 + 4*(x-y)^4/(3*(x+y)^2) + 2*(x-y)^6/(5*x*(x+y)^3) =
        2 * ((x^2 - y^2) * bound (x/y)) := by
    unfold bound
    field_simp
    ring
  rw [exact_bound, cost, Real.log_pow, Real.log_pow]
  norm_num
  linarith only [l]

theorem sixth_edge {x y : Real} (hx : 0 < x) (hy : 0 < y) :
    4*(x-y)^2 + 4*(x-y)^4/(3*(x+y)^2) + 2*(x-y)^6/(5*max x y*(x+y)^3) <= cost x y := by
  rcases le_total x y with h | h
  case inl =>
    rw [max_eq_right h, cost_comm, add_comm x y]
    convert sixth_sorted hx h using 1
    ring
  case inr => rw [max_eq_left h]; exact sixth_sorted hy h

/-- One positive remainder for every nonconstant edge, with no global cap. -/
theorem spine_gain (n : Nat) (f : Nat -> Real)
    (hp : forall i, i <= n -> 0 < f i) :
    4 * UniformNetwork.energy n f + (n : Real) * (Finset.range n).sum (fun i =>
      4*(f i-f (i+1))^4/(3*(f i+f (i+1))^2) +
      2*(f i-f (i+1))^6/(5*max (f i) (f (i+1))*(f i+f (i+1))^3))
      <= UniformNetwork.diss n f := by
  unfold UniformNetwork.energy UniformNetwork.diss
  rw [mul_left_comm, <- mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  rw [Finset.mul_sum, <- Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i h
  rw [<- add_assoc]
  exact sixth_edge (hp i (Finset.mem_range.mp h).le) (hp (i+1) (Finset.mem_range.mp h))

end EntropyBridge
#print axioms EntropyBridge.spine_gain
