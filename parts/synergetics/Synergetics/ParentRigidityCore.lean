import Synergetics.ParentMetric
import Synergetics.RigiditySpace
import Synergetics.RationalTrig

/-!
# Infinitesimal rigidity of the parent FCC framework, the starting octahedron

A displacement field satisfying all contact constraints agrees with a
unique Euclidean infinitesimal motion on a reference octahedron.
The octahedron is centered at the origin on odd scales and at (1,0,0)
on even scales. Its six vertices always belong to the crystal.
-/

set_option autoImplicit false
noncomputable section
namespace Synergetics.Rigidity.Crystal
open Coxeter
open FCC (site Inside neighbors)

abbrev Velocity := FCC.Point → Point

def pos (p : FCC.Point) : Point := Lattice.embed (site p)
def motion (a : Fin 6 → ℝ) (p : FCC.Point) := translation a + cross3 (angular a) (pos p)

/-- Zero first derivative of squared length on every contact. -/
def Flex (m : ℕ) (u : Velocity) : Prop :=
  ∀ p q, Inside m p → q ∈ neighbors m p → dot3 (pos p - pos q) (u p - u q) = 0

theorem raw_quadrance (p q : FCC.Point) :
    RationalTrig.quadrance (pos p) (pos q) = (Frame.quadrance p q : ℝ) := by
  simp [RationalTrig.quadrance,RationalTrig.q,dotProduct,Fin.sum_univ_three,
    pos,Lattice.embed,site,Frame.quadrance,Matrix.cons_val_two,pow_two]

theorem dot_as_product (x y : Point) : dot3 x y = x ⬝ᵥ y := by
  rw [dotProduct,Fin.sum_univ_three]
  rfl

/-- Relate the infinitesimal condition to the actual quadrance of each
displaced pair. The constant and quadratic terms survive. -/
theorem flex_iff_quadrance (m : ℕ) (u : Velocity) :
    Flex m u ↔ ∀ p q, Inside m p → q ∈ neighbors m p → ∀ t : ℝ,
      RationalTrig.quadrance (pos p + t • u p) (pos q + t • u q) =
        2 + t^2 * RationalTrig.quadrance (u p) (u q) := by
  have expansion (p q : FCC.Point) (hq : q ∈ neighbors m p) (t : ℝ) :
      RationalTrig.quadrance (pos p + t • u p) (pos q + t • u q) =
        2 + 2*t*dot3 (pos p - pos q) (u p - u q) +
          t^2 * RationalTrig.quadrance (u p) (u q) := by
    have hc : RationalTrig.quadrance (pos p) (pos q) = 2 := by
      rw [raw_quadrance,(Frame.adjacent_iff.mp hq).2]
      norm_num
    conv => rhs; lhs; lhs; rw [← hc]
    simp only [RationalTrig.quadrance,RationalTrig.q,dotProduct,Fin.sum_univ_three,dot3,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · intro h p q hp hq t
    rw [expansion p q hq,h p q hp hq]
    ring
  · intro h p q hp hq
    have e := h p q hp hq 1
    rw [expansion p q hq] at e
    linarith only [e]

theorem motion_flex (m : ℕ) (a : Fin 6 → ℝ) : Flex m (motion a) := by
  intro p q _ _
  let P : Pose 2 3 := ![pos p,pos q]
  let B : Bars 2 1 := fun _ => (0,1)
  have h := space_motion_preserves P B (show spaceMotion P a ∈
      LinearMap.range (spaceMotion P) from ⟨_,rfl⟩)
  have z := congrFun (LinearMap.mem_ker.mp h) 0
  rw [rate_dot3] at z
  exact z

variable {m : ℕ} {u v : Velocity}

theorem Flex.sub (hu : Flex m u) (hv : Flex m v) : Flex m (u-v) := by
  intro p q hp hq
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,dot_as_product,dotProduct_sub,
    ← dot_as_product,← dot_as_product,hu _ _ hp hq,hv _ _ hp hq,sub_self]

theorem Flex.bar (hu : Flex m u) {p q : FCC.Point}
    (hp : Inside m p) (hq : Inside m q) (e : Frame.quadrance p q = 2) :
    dot3 (pos p - pos q) (u p - u q) = 0 := hu p q hp (Frame.adjacent_iff.mpr ⟨hq,e⟩)

def offset (m : ℕ) : ℤ := if m % 2 = 1 then 0 else 1

def Poles (r : ℤ) (u v : Velocity) : Prop :=
  u (r+1,0,0) = v (r+1,0,0) ∧ u (r-1,0,0) = v (r-1,0,0) ∧
  u (r,1,0) = v (r,1,0) ∧ u (r,-1,0) = v (r,-1,0) ∧
  u (r,0,1) = v (r,0,1) ∧ u (r,0,-1) = v (r,0,-1)

theorem poles_inside (hm : 0 < m) :
    let r := offset m
    Inside m (r+1,0,0) ∧ Inside m (r-1,0,0) ∧ Inside m (r,1,0) ∧
    Inside m (r,-1,0) ∧ Inside m (r,0,1) ∧ Inside m (r,0,-1) := by
  simp only [offset,Inside,FCC.peak,FCC.mass,Nat.max_le]
  split <;> omega

/-- Opposite pairs give the translation by averaging and the
angular velocity by taking differences. -/
def read (r : ℤ) (u : Velocity) : Fin 6 → ℝ :=
  let x := u (r+1,0,0)
  let X := u (r-1,0,0)
  let y := u (r,1,0)
  let Y := u (r,-1,0)
  let A := (y 2 - Y 2)/2
  let B := (X 2 - x 2)/2
  let C := (x 1 - X 1)/2
  ![(x 0 + X 0)/2,(x 1 + X 1)/2 - r*C,(x 2 + X 2)/2 + r*B,A,B,C]

theorem read_eq {r : ℤ} {a : Fin 6 → ℝ} (h : Poles r u (motion a)) : read r u = a := by
  funext i
  unfold read
  simp only [h.1,h.2.1,h.2.2.1,h.2.2.2.1]
  fin_cases i <;> norm_num [motion,translation,angular,pos,Lattice.embed,site,cross3,
    Matrix.cons_val_two] <;> ring_nf <;> rfl

theorem ext3 {a b : Point} (x : a 0 = b 0) (y : a 1 = b 1) (z : a 2 = b 2) :
    a = b := by
  funext i
  fin_cases i
  · exact x
  · exact y
  · exact z

private theorem last_six (a b c d e f : ℝ) :
    ![a,b,c,d,e,f] 5 = f := rfl

set_option maxHeartbeats 2400000 in
private theorem octahedron {r : ℤ} (hu : Flex m u)
    (xp : Inside m (r+1,0,0)) (xn : Inside m (r-1,0,0))
    (yp : Inside m (r,1,0)) (yn : Inside m (r,-1,0))
    (zp : Inside m (r,0,1)) (zn : Inside m (r,0,-1)) :
    Poles r u (motion (read r u)) := by
  have h₁ := hu.bar xp yp (by unfold Frame.quadrance; ring)
  have h₂ := hu.bar xp yn (by unfold Frame.quadrance; ring)
  have h₃ := hu.bar xp zp (by unfold Frame.quadrance; ring)
  have h₄ := hu.bar xp zn (by unfold Frame.quadrance; ring)
  have h₅ := hu.bar xn yp (by unfold Frame.quadrance; ring)
  have h₆ := hu.bar xn yn (by unfold Frame.quadrance; ring)
  have h₇ := hu.bar xn zp (by unfold Frame.quadrance; ring)
  have h₈ := hu.bar xn zn (by unfold Frame.quadrance; ring)
  have h₉ := hu.bar yp zp (by unfold Frame.quadrance; ring)
  have h₁₀ := hu.bar yp zn (by unfold Frame.quadrance; ring)
  have h₁₁ := hu.bar yn zp (by unfold Frame.quadrance; ring)
  have h₁₂ := hu.bar yn zn (by unfold Frame.quadrance; ring)
  norm_num [pos,Lattice.embed,site,dot3,Matrix.cons_val_two] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  unfold Poles
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply ext3 <;> norm_num [motion,translation,angular,pos,Lattice.embed,site,cross3,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,last_six,read] <;> linarith

theorem reference_motion (hm : 0 < m) (hu : Flex m u) :
    Poles (offset m) u (motion (read (offset m) u)) := by
  obtain ⟨xp,xn,yp,yn,zp,zn⟩ := poles_inside hm
  exact octahedron hu xp xn yp yn zp zn

end Synergetics.Rigidity.Crystal
end
