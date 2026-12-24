import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Algebra at a fixed instant. Positive q means extension in the signed
   separation x2 - x1. Positive force acts to the right on mass one. -/
namespace Stretch
noncomputable section

def center (m1 m2 x1 x2 : Real) := (m1*x1 + m2*x2) / (m1+m2)
def extension (r0 x1 x2 : Real) := x2 - x1 - r0
def reduced (m1 m2 : Real) := m1*m2 / (m1+m2)

def positions (m1 m2 r0 c q : Real) : Prod Real Real :=
  (c - m2*(q+r0)/(m1+m2), c + m1*(q+r0)/(m1+m2))

variable {m1 m2 : Real}

theorem recover_positions (h1 : 0 < m1) (h2 : 0 < m2) (r0 x1 x2 : Real) :
    positions m1 m2 r0 (center m1 m2 x1 x2) (extension r0 x1 x2) = (x1, x2) := by
  have h := ne_of_gt (add_pos h1 h2)
  apply Prod.ext <;> simp only [positions, center, extension] <;> field_simp <;> ring

theorem recover_coordinates (h1 : 0 < m1) (h2 : 0 < m2) (r0 c q : Real) :
    let x := positions m1 m2 r0 c q
    (center m1 m2 x.1 x.2, extension r0 x.1 x.2) = (c, q) := by
  have h := ne_of_gt (add_pos h1 h2)
  dsimp only [positions, center, extension]
  apply Prod.ext <;> simp only <;> field_simp <;> ring

variable {a1 a2 q k : Real} {force : Real -> Real}

theorem center_acceleration (e1 : m1*a1 = force q) (e2 : m2*a2 = -force q) :
    center m1 m2 a1 a2 = 0 := by
  simp [center, e1, e2]

theorem relative_mode (h1 : 0 < m1) (h2 : 0 < m2)
    (e1 : m1*a1 = force q) (e2 : m2*a2 = -force q) :
    reduced m1 m2 * (a2-a1) + force q = 0 := by
  have h := ne_of_gt (add_pos h1 h2)
  unfold reduced
  field_simp
  linear_combination m1 * e2 - m2 * e1

theorem oscillator (h1 : 0 < m1) (h2 : 0 < m2)
    (e1 : m1*a1 = k*q) (e2 : m2*a2 = -(k*q)) :
    reduced m1 m2 * (a2-a1) + k*q = 0 :=
  relative_mode (force := fun z => k*z) (q := q) h1 h2 e1 e2

theorem residual_bound (h1 : 0 < m1) (h2 : 0 < m2)
    (e1 : m1*a1 = force q) (e2 : m2*a2 = -force q)
    {C : Real} (err : |force q - k*q| <= C * |q|^2) :
    |reduced m1 m2 * (a2-a1) + k*q| <= C * |q|^2 := by
  rw [eq_neg_of_add_eq_zero_left (relative_mode h1 h2 e1 e2), neg_add_eq_sub, abs_sub_comm]
  exact err

theorem cubic_mismatch (h1 : 0 < m1) (h2 : 0 < m2)
    {beta : Real} (hb : Ne beta 0) (hq : Ne q 0)
    (e1 : m1*a1 = k*q + beta*q^3) (e2 : m2*a2 = -(k*q + beta*q^3)) :
    Ne (reduced m1 m2 * (a2-a1) + k*q) 0 := by
  have mode := relative_mode (force := fun z => k*z + beta*z^3) (q := q) h1 h2 e1 e2
  rw [eq_neg_of_add_eq_zero_left mode, neg_add_rev, add_assoc, neg_add_cancel, add_zero]
  exact neg_ne_zero.mpr (mul_ne_zero hb (pow_ne_zero 3 hq))

end
end Stretch

#print axioms Stretch.recover_positions
#print axioms Stretch.recover_coordinates
#print axioms Stretch.center_acceleration
#print axioms Stretch.relative_mode
#print axioms Stretch.oscillator
#print axioms Stretch.residual_bound
#print axioms Stretch.cubic_mismatch
