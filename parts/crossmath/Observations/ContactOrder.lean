import Observations.Joint

/-!
# Straight approaches have at most cubic contact. Curved ones can have
arbitrary order even with the same limiting displacement direction.
The order here concerns the local rigidity discriminant, not displacement
from a physical equilibrium or flexes at finite strain.
-/
noncomputable section
namespace Observations.Joint
open CrossMath CrossMath.Rigidity CrossMath.Struts Filter Topology Real

theorem transverse (u v w d : ℝ) :
    cubic (u*d) (v*d) (w*d) =
      72*(v-2*w)*d + (34*u^2 + 38*v^2 - 116*v*w - 10*w^2)*d^2 +
      (11*u^2*v + 23*u^2*w + 5*v^3 - 21*v^2*w - v*w^2 + w^3)*d^3 := by
  unfold cubic
  ring

theorem tangent (u w d : ℝ) :
    cubic (u*d) (2*w*d) (w*d) =
      (34*u^2-90*w^2)*d^2 + 45*w*(u^2-w^2)*d^3 := by
  unfold cubic
  ring

theorem third {u w : ℝ} (h : 17*u^2 = 45*w^2) (hw : w ≠ 0) :
    45*w*(u^2-w^2) ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (by norm_num) hw)
  intro he
  have hp := sq_pos_of_ne_zero hw
  linarith

theorem line_examples (d : ℝ) :
    cubic 0 d 0 = d*(72+38*d+5*d^2) ∧
    cubic d 0 0 = 34*d^2 ∧
    cubic (√(45/17)*d) (2*d) d = 1260/17*d^3 := by
  refine ⟨by unfold cubic; ring, by unfold cubic; ring, ?_⟩
  have h := tangent (√(45/17)) 1 d
  rw [mul_one,one_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 45/17)] at h
  rw [h]
  ring

def direction (k : ℕ) (c d : ℝ) := √((90 + 45*d + c*d^k)/(34 + 45*d))

theorem tangent_limit {k : ℕ} (hk : 0 < k) (c : ℝ) :
    Tendsto (direction k c) (𝓝 0) (𝓝 (√(45/17))) := by
  have h : ContinuousAt (direction k c) 0 := by
    unfold direction
    apply ContinuousAt.sqrt
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have e : direction k c 0 = √(45/17) := by
    unfold direction
    rw [zero_pow hk.ne']
    congr 1
    norm_num
  rw [← e]
  exact h

theorem prescribe (k : ℕ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cubic (direction k c d * d) (2*d) d = c*d^(k+2) := by
  have h := tangent (direction k c d) 1 d
  rw [mul_one,one_mul] at h
  rw [h, direction, Real.sq_sqrt (by positivity), pow_add]
  have hp : 0 < 34 + 45*d := by positivity
  field_simp <;> ring

theorem branch (k : ℕ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d) :
    SpaceRigid (shift (direction k c d * d) (2*d) d) bars ↔ 0 < c := by
  rw [rigid_iff, prescribe k hc hd.le, mul_ne_zero_iff]
  exact ⟨fun h => lt_of_le_of_ne hc h.1.symm, fun h => ⟨h.ne', pow_ne_zero _ hd.ne'⟩⟩

end Observations.Joint
