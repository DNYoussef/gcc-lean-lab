import Synergetics.ParentMetric
import Synergetics.RigiditySpace
import Synergetics.RationalTrig

/-!
# Infinitesimal rigidity of the parent FCC framework, the starting octahedron

At positive scale, a displacement field satisfying all contact constraints
agrees with a unique Euclidean infinitesimal motion on a reference octahedron.
The six vertices belong to the crystal at every such scale.

Take the six points at unit axial offsets from a reference
center. They form a regular octahedron with twelve bars. For
odd scale it is centered at the origin and for even scale the
center shifts one unit along the first axis. A flex preserves
the squared bar lengths to first order.

Infinitesimal rigidity of this octahedron follows from the
Legendre-Cauchy-Dehn theorem, see [Izmestiev2011], Theorem 3.4,
or the suspension theorem in [ConnellySchlenker2006], Theorem 1.5.
Here `read` extracts six motion parameters from the velocities.
At positive scale `reference_motion` verifies agreement on all
six poles and `read_eq` ensures the parameters are unique.
Extending the agreement to other sites is a separate step.

References
[Izmestiev2011] Ivan Izmestiev.
Infinitesimal rigidity of convex surfaces through the second derivative of the Hilbert-Einstein
functional I: Polyhedral case.
Preprint, version 1, 2011. arxiv:1105.5066

[ConnellySchlenker2006] Robert Connelly and Jean-Marc Schlenker.
On the infinitesimal rigidity of weakly convex polyhedra.
Preprint, version 2, 2006. arxiv:math/0606681
-/

set_option autoImplicit false
noncomputable section
namespace Synergetics.Rigidity.Crystal
open Coxeter
open FCC (site Inside neighbors)

/-- Assign a three-dimensional displacement rate to each lattice point. -/
abbrev Velocity := FCC.Point → Point

/-- Embed the integer site coordinates in the real ambient space. -/
def pos (p : FCC.Point) : Point := Lattice.embed (site p)
/-- Evaluate a translation plus a rotation rate crossed with the position vector. -/
def motion (a : Fin 6 → ℝ) (p : FCC.Point) := translation a + cross3 (angular a) (pos p)

/-- Zero first derivative of squared length on every contact. -/
def Flex (m : ℕ) (u : Velocity) : Prop :=
  ∀ p q, Inside m p → q ∈ neighbors m p → dot3 (pos p - pos q) (u p - u q) = 0

/-- Real squared distance at embedded sites agrees with the integer calculation. -/
theorem raw_quadrance (p q : FCC.Point) :
    RationalTrig.quadrance (pos p) (pos q) = (Frame.quadrance p q : ℝ) := by
  simp [RationalTrig.quadrance,RationalTrig.q,dotProduct,Fin.sum_univ_three,
    pos,Lattice.embed,site,Frame.quadrance,Matrix.cons_val_two,pow_two]

/-- The three-coordinate product sum agrees with the finite vector dot product. -/
theorem dot_as_product (x y : Point) : dot3 x y = x ⬝ᵥ y := by
  rw [dotProduct,Fin.sum_univ_three]
  rfl

/-- Relate the infinitesimal condition to the actual quadrance of each
displaced pair. The constant and quadratic terms survive. -/
theorem flex_iff_quadrance (m : ℕ) (u : Velocity) :
    Flex m u ↔ ∀ p q, Inside m p → q ∈ neighbors m p → ∀ t : ℝ,
      RationalTrig.quadrance (pos p + t • u p) (pos q + t • u q) =
        2 + t^2 * RationalTrig.quadrance (u p) (u q) := by
  -- Separate the constant, linear and quadratic terms of the squared bar length.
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

/-- A common infinitesimal Euclidean motion satisfies every edge constraint. -/
theorem motion_flex (m : ℕ) (a : Fin 6 → ℝ) : Flex m (motion a) := by
  intro p q _ _
  -- Apply the general motion calculation to just this one bar.
  let P : Pose 2 3 := ![pos p,pos q]
  let B : Bars 2 1 := fun _ => (0,1)
  have h := space_motion_preserves P B (show spaceMotion P a ∈
      LinearMap.range (spaceMotion P) from ⟨_,rfl⟩)
  have z := congrFun (LinearMap.mem_ker.mp h) 0
  rw [rate_dot3] at z
  exact z

variable {m : ℕ} {u v : Velocity}

/-- Subtracting two flexes gives a flex because the edge constraints are linear. -/
theorem Flex.sub (hu : Flex m u) (hv : Flex m v) : Flex m (u-v) := by
  intro p q hp hq
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,dot_as_product,dotProduct_sub,
    ← dot_as_product,← dot_as_product,hu _ _ hp hq,hv _ _ hp hq,sub_self]

/-- Apply a flex equation using membership and squared distance two to recognize a bar. -/
theorem Flex.bar (hu : Flex m u) {p q : FCC.Point}
    (hp : Inside m p) (hq : Inside m q) (e : Frame.quadrance p q = 2) :
    dot3 (pos p - pos q) (u p - u q) = 0 := hu p q hp (Frame.adjacent_iff.mpr ⟨hq,e⟩)

/-- Shift the reference octahedron by one in the first coordinate at even scale. -/
def offset (m : ℕ) : ℤ := if m % 2 = 1 then 0 else 1

/-- Require the two velocity assignments to agree at the six reference vertices. -/
def Poles (r : ℤ) (u v : Velocity) : Prop :=
  u (r+1,0,0) = v (r+1,0,0) ∧ u (r-1,0,0) = v (r-1,0,0) ∧
  u (r,1,0) = v (r,1,0) ∧ u (r,-1,0) = v (r,-1,0) ∧
  u (r,0,1) = v (r,0,1) ∧ u (r,0,-1) = v (r,0,-1)

/-- Positive scale guarantees that all six reference vertices are sites. -/
theorem poles_inside (hm : 0 < m) :
    let r := offset m
    Inside m (r+1,0,0) ∧ Inside m (r-1,0,0) ∧ Inside m (r,1,0) ∧
    Inside m (r,-1,0) ∧ Inside m (r,0,1) ∧ Inside m (r,0,-1) := by
  simp only [offset,Inside,FCC.peak,FCC.mass,Nat.max_le]
  split <;> omega

/-- For a rigid motion, differences across opposite poles give the angular
velocity. The first pair's average gives velocity at (r,0,0). Subtract
the rotational term there to recover translation at the origin. -/
def read (r : ℤ) (u : Velocity) : Fin 6 → ℝ :=
  let x := u (r+1,0,0)
  let X := u (r-1,0,0)
  let y := u (r,1,0)
  let Y := u (r,-1,0)
  let A := (y 2 - Y 2)/2
  let B := (X 2 - x 2)/2
  let C := (x 1 - X 1)/2
  ![(x 0 + X 0)/2,(x 1 + X 1)/2 - r*C,(x 2 + X 2)/2 + r*B,A,B,C]

/-- Agreement with a motion at the poles recovers that motion's six parameters exactly. -/
theorem read_eq {r : ℤ} {a : Fin 6 → ℝ} (h : Poles r u (motion a)) : read r u = a := by
  funext i
  unfold read
  simp only [h.1,h.2.1,h.2.2.1,h.2.2.2.1]
  fin_cases i <;> norm_num [motion,translation,angular,pos,Lattice.embed,site,cross3,
    Matrix.cons_val_two] <;> ring_nf <;> rfl

/-- Equality in all three coordinates gives equality of the vectors. -/
theorem ext3 {a b : Point} (x : a 0 = b 0) (y : a 1 = b 1) (z : a 2 = b 2) :
    a = b := by
  funext i
  fin_cases i
  · exact x
  · exact y
  · exact z

/-- Read the last entry of an explicit six-vector. -/
private theorem last_six (a b c d e f : ℝ) :
    ![a,b,c,d,e,f] 5 = f := rfl

set_option maxHeartbeats 2400000 in
/-- Twelve bar constraints force the six pole velocities to match the extracted motion. -/
private theorem octahedron {r : ℤ} (hu : Flex m u)
    (xp : Inside m (r+1,0,0)) (xn : Inside m (r-1,0,0))
    (yp : Inside m (r,1,0)) (yn : Inside m (r,-1,0))
    (zp : Inside m (r,0,1)) (zn : Inside m (r,0,-1)) :
    Poles r u (motion (read r u)) := by
  -- Write the constraints for all pairs of nonopposite poles.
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
  -- Solve for each component using the six extracted parameters.
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply ext3 <;> norm_num [motion,translation,angular,pos,Lattice.embed,site,cross3,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,last_six,read] <;> linarith

/-- At positive scale every flex agrees with its extracted Euclidean motion on the reference octahedron.
-/
theorem reference_motion (hm : 0 < m) (hu : Flex m u) :
    Poles (offset m) u (motion (read (offset m) u)) := by
  obtain ⟨xp,xn,yp,yn,zp,zn⟩ := poles_inside hm
  exact octahedron hu xp xn yp yn zp zn

end Synergetics.Rigidity.Crystal
end
