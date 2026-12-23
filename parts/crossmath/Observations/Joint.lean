import CrossMath.Endpoints

/-!
# The singular placements when one joint moves

Start at the singular member frame 0. Move joint 0 by (u,v,w), keeping
the other eleven joints in place and keeping the incidence list fixed.
This is a family of placements with their own lengths. To remove rigid
motions, fix three velocity components at joint 3, two at joint 1 and one
at joint 2. These six scalar constraints use only unmoved joints.

Which positions of joint zero admit a nontrivial first-order motion? At the singular
placement in Example 2.16 of [Izmestiev2017], the other eleven joints determine a
convenient reference frame. They stay put when defining a new placement. They may
still have velocities in the rigidity test.

The general determinant criterion and the degree are classical. Theorem 3.13 and
Corollary 3.14 of [WhiteWhiteley1983], p. 495, give the pure condition and its
factorization with constraints removing rigid motion. Lemma 4.3 on p. 501 gives
degree three in homogeneous coordinates at a five-valent joint in space. Here the
30 bars have full row rank at a positive frame parameter, so this graph meets the
generic independence and count assumptions. Specialization could lower the degree.

For these coordinates `rigid_iff` computes the actual condition over all real
displacements. Eliminating 25 rows leaves five equations. Their last two have
determinant `cubic` divided by ten, with a nonzero cubic term. No separation or
genericity assumption excludes coincidences. The result concerns instantaneous
velocities at each placement. It makes no claim of a finite motion with fixed lengths.

References
[Izmestiev2017] I. Izmestiev, Statics and kinematics of frameworks in Euclidean and
non-Euclidean geometry, preprint, 2017, arXiv:1707.02172.
[WhiteWhiteley1983] N. L. White and W. Whiteley, The Algebraic Geometry of Stresses in
Frameworks, SIAM J. Algebraic Discrete Methods 4, 1983, doi:10.1137/0604049.
-/
noncomputable section
namespace Observations.Joint
open CrossMath CrossMath.Rigidity CrossMath.Struts LinearMap

/-- Move label zero from (0,2,1) and keep the other eleven positions unchanged. -/
def shift (u v w : ℝ) : Sites 12 3 :=
  ![
    ![u, v + 2, w + 1],
    ![0, 2, -1],
    ![0, -2, 1],
    ![0, -2, -1],
    ![2, 1, 0],
    ![2, -1, 0],
    ![-2, 1, 0],
    ![-2, -1, 0],
    ![1, 0, 2],
    ![1, 0, -2],
    ![-1, 0, 2],
    ![-1, 0, -2]]

/-- Zero displacement recovers the singular member of the imported family. -/
theorem origin : shift 0 0 0 = frame 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [shift,frame,Matrix.cons_val_two]

/-- Signed polynomial whose vanishing detects a nontrivial infinitesimal flex. -/
def cubic (u v w : ℝ) : ℝ :=
  11*u^2*v + 23*u^2*w + 34*u^2 + 5*v^3 - 21*v^2*w + 38*v^2 -
    v*w^2 - 116*v*w + 72*v + w^3 - 10*w^2 - 144*w

/-- Fix three velocity coordinates at joint 3, two at joint 1 and one at joint 2. -/
private def pinned (z : Sites 12 3) :=
  z 3 0 = 0 ∧ z 3 1 = 0 ∧ z 3 2 = 0 ∧ z 1 0 = 0 ∧ z 1 2 = 0 ∧ z 2 0 = 0

variable (u v w : ℝ)

/-- Each infinitesimal motion has a unique representative satisfying the six pins after
subtracting translations and rotations. Rigidity means that representative vanishes. -/
private theorem reduce :
    SpaceRigid (shift u v w) bars ↔
    ∀ z ∈ ker (rigidity (shift u v w) bars), pinned z → z = 0 := by
  constructor
  · intro h z hz hp
    obtain ⟨q,rfl⟩ := h hz
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp
    change q 0 + q 4 * (-1) - q 5 * (-2) = 0 at h0
    change q 1 + q 5 * 0 - q 3 * (-1) = 0 at h1
    change q 2 + q 3 * (-2) - q 4 * 0 = 0 at h2
    change q 0 + q 4 * (-1) - q 5 * 2 = 0 at h3
    change q 2 + q 3 * 2 - q 4 * 0 = 0 at h4
    change q 0 + q 4 * 1 - q 5 * (-2) = 0 at h5
    have hq : q = 0 := by
      funext i
      fin_cases i <;> simp <;> linarith
    rw [hq,map_zero]
  · intro h z hz
    -- Match the selected velocities using differences at the three unchanged joints.
    let A := (z 1 2 - z 3 2)/4
    let B := (z 2 0 - z 3 0)/2
    let C := (z 3 0 - z 1 0)/4
    let q : Fin 6 → ℝ := ![z 3 0 + B - 2*C,z 3 1 - A,z 3 2 + 2*A,A,B,C]
    have hm : spaceMotion (shift u v w) q ∈ ker (rigidity (shift u v w) bars) :=
      spaceMotion_flex _ _ ⟨q,rfl⟩
    refine ⟨q, Eq.symm (sub_eq_zero.mp (h _ ((ker _).sub_mem hz hm) ?_))⟩
    unfold pinned
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change z 3 0 - (z 3 0 + B - 2*C + B*(-1) - C*(-2)) = 0
      ring
    · change z 3 1 - (z 3 1 - A + C*0 - A*(-1)) = 0
      ring
    · change z 3 2 - (z 3 2 + 2*A + A*(-2) - B*0) = 0
      ring
    · change z 1 0 - (z 3 0 + B - 2*C + B*(-1) - C*2) = 0
      unfold C
      ring
    · change z 1 2 - (z 3 2 + 2*A + A*2 - B*0) = 0
      unfold A
      ring
    · change z 2 0 - (z 3 0 + B - 2*C + B*1 - C*(-2)) = 0
      unfold B
      ring

/-- Encode three velocity components at joint zero and two free components at joints 10 and 11. -/
private def mode (a b c r t : ℝ) : Sites 12 3 :=
  ![
    ![a, b, c],
    ![0, 0, 0],
    ![0, 0, r + 2*t],
    ![0, 0, 0],
    ![0, r + t, r + t],
    ![r/2, -3*r/2 - t, r/2 + t],
    ![0, t, t],
    ![r/2, r/2 - t, r/2 + t],
    ![2*r + t, -r, r + t],
    ![r + t, 0, r + t],
    ![r - t, r, t],
    ![-t, 0, t]]

set_option maxHeartbeats 18000000
set_option maxRecDepth 6000

/- The 25 fixed rows reduce the pinned velocity to five parameters. -/
/-- The pins and the rows missing joint zero force every flex into the five-parameter family. -/
private theorem remaining (z : Sites 12 3)
    (hz : z ∈ ker (rigidity (shift u v w) bars)) (hp : pinned z) :
    z = mode (z 0 0) (z 0 1) (z 0 2) (z 10 1) (z 11 2) := by
  rw [flex_iff] at hz
  simp only [rate, Fin.sum_univ_three] at hz
  obtain ⟨p0,p1,p2,p3,p4,p5⟩ := hp
  have e1 : ((0) - (2))*(z 1 0 - z 4 0) + ((2) - (1))*(z 1 1 - z 4 1) + ((-1) - (0))*(z 1 2 - z 4 2) = 0 := hz 1
  have e2 : ((0) - (2))*(z 2 0 - z 5 0) + ((-2) - (-1))*(z 2 1 - z 5 1) + ((1) - (0))*(z 2 2 - z 5 2) = 0 := hz 2
  have e3 : ((0) - (2))*(z 3 0 - z 5 0) + ((-2) - (-1))*(z 3 1 - z 5 1) + ((-1) - (0))*(z 3 2 - z 5 2) = 0 := hz 3
  have e5 : ((0) - (-2))*(z 1 0 - z 6 0) + ((2) - (1))*(z 1 1 - z 6 1) + ((-1) - (0))*(z 1 2 - z 6 2) = 0 := hz 5
  have e6 : ((0) - (-2))*(z 2 0 - z 7 0) + ((-2) - (-1))*(z 2 1 - z 7 1) + ((1) - (0))*(z 2 2 - z 7 2) = 0 := hz 6
  have e7 : ((0) - (-2))*(z 3 0 - z 7 0) + ((-2) - (-1))*(z 3 1 - z 7 1) + ((-1) - (0))*(z 3 2 - z 7 2) = 0 := hz 7
  have e8 : ((2) - (1))*(z 4 0 - z 8 0) + ((1) - (0))*(z 4 1 - z 8 1) + ((0) - (2))*(z 4 2 - z 8 2) = 0 := hz 8
  have e9 : ((2) - (1))*(z 4 0 - z 9 0) + ((1) - (0))*(z 4 1 - z 9 1) + ((0) - (-2))*(z 4 2 - z 9 2) = 0 := hz 9
  have e10 : ((2) - (1))*(z 5 0 - z 8 0) + ((-1) - (0))*(z 5 1 - z 8 1) + ((0) - (2))*(z 5 2 - z 8 2) = 0 := hz 10
  have e11 : ((2) - (1))*(z 5 0 - z 9 0) + ((-1) - (0))*(z 5 1 - z 9 1) + ((0) - (-2))*(z 5 2 - z 9 2) = 0 := hz 11
  have e12 : ((-2) - (-1))*(z 6 0 - z 10 0) + ((1) - (0))*(z 6 1 - z 10 1) + ((0) - (2))*(z 6 2 - z 10 2) = 0 := hz 12
  have e13 : ((-2) - (-1))*(z 6 0 - z 11 0) + ((1) - (0))*(z 6 1 - z 11 1) + ((0) - (-2))*(z 6 2 - z 11 2) = 0 := hz 13
  have e14 : ((-2) - (-1))*(z 7 0 - z 10 0) + ((-1) - (0))*(z 7 1 - z 10 1) + ((0) - (2))*(z 7 2 - z 10 2) = 0 := hz 14
  have e15 : ((-2) - (-1))*(z 7 0 - z 11 0) + ((-1) - (0))*(z 7 1 - z 11 1) + ((0) - (-2))*(z 7 2 - z 11 2) = 0 := hz 15
  have e17 : ((0) - (1))*(z 1 0 - z 9 0) + ((2) - (0))*(z 1 1 - z 9 1) + ((-1) - (-2))*(z 1 2 - z 9 2) = 0 := hz 17
  have e18 : ((0) - (1))*(z 2 0 - z 8 0) + ((-2) - (0))*(z 2 1 - z 8 1) + ((1) - (2))*(z 2 2 - z 8 2) = 0 := hz 18
  have e19 : ((0) - (1))*(z 3 0 - z 9 0) + ((-2) - (0))*(z 3 1 - z 9 1) + ((-1) - (-2))*(z 3 2 - z 9 2) = 0 := hz 19
  have e21 : ((0) - (-1))*(z 1 0 - z 11 0) + ((2) - (0))*(z 1 1 - z 11 1) + ((-1) - (-2))*(z 1 2 - z 11 2) = 0 := hz 21
  have e22 : ((0) - (-1))*(z 2 0 - z 10 0) + ((-2) - (0))*(z 2 1 - z 10 1) + ((1) - (2))*(z 2 2 - z 10 2) = 0 := hz 22
  have e23 : ((0) - (-1))*(z 3 0 - z 11 0) + ((-2) - (0))*(z 3 1 - z 11 1) + ((-1) - (-2))*(z 3 2 - z 11 2) = 0 := hz 23
  have e25 : ((0) - (0))*(z 1 0 - z 3 0) + ((2) - (-2))*(z 1 1 - z 3 1) + ((-1) - (-1))*(z 1 2 - z 3 2) = 0 := hz 25
  have e26 : ((2) - (-2))*(z 4 0 - z 6 0) + ((1) - (1))*(z 4 1 - z 6 1) + ((0) - (0))*(z 4 2 - z 6 2) = 0 := hz 26
  have e27 : ((2) - (-2))*(z 5 0 - z 7 0) + ((-1) - (-1))*(z 5 1 - z 7 1) + ((0) - (0))*(z 5 2 - z 7 2) = 0 := hz 27
  have e28 : ((1) - (1))*(z 8 0 - z 9 0) + ((0) - (0))*(z 8 1 - z 9 1) + ((2) - (-2))*(z 8 2 - z 9 2) = 0 := hz 28
  have e29 : ((-1) - (-1))*(z 10 0 - z 11 0) + ((0) - (0))*(z 10 1 - z 11 1) + ((2) - (-2))*(z 10 2 - z 11 2) = 0 := hz 29
  funext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · change z 1 0 = 0
    linear_combination (1)*p3
  · change z 1 1 = 0
    linear_combination (1/4)*e25 + (1)*p1
  · change z 1 2 = 0
    linear_combination (1)*p4
  · change z 2 0 = 0
    linear_combination (1)*p5
  · change z 2 1 = 0
    linear_combination (-1/3)*e1 + (-1/6)*e2 + (1/6)*e3 + (-1/3)*e5 + (-1/6)*e6 + (1/6)*e7 + (-1/4)*e8 + (-1/12)*e9 + (1/12)*e10 + (-1/12)*e11 + (-1/4)*e12 + (-1/12)*e13 + (1/12)*e14 + (-1/12)*e15 + (-1/12)*e17 + (-1/6)*e18 + (-1/12)*e19 + (-1/12)*e21 + (-1/6)*e22 + (-1/12)*e23 + (1/4)*e25 + (1/4)*e26 + (1/8)*e28 + (1/8)*e29 + (1)*p1 + (1/2)*p2 + (-1/2)*p4
  · change z 2 2 = (z 10 1) + 2*(z 11 2)
    linear_combination (2/3)*e6 + (-2/3)*e7 + (-1/3)*e14 + (1/3)*e15 + (1/4)*e21 + (-1/3)*e22 + (1/12)*e23 + (-1/8)*e25 + (1/4)*e29 + (5/4)*p0 + (-1)*p1 + (-3/4)*p2 + (-1/4)*p3 + (-1/4)*p4 + (-1)*p5
  · change z 3 0 = 0
    linear_combination (1)*p0
  · change z 3 1 = 0
    linear_combination (1)*p1
  · change z 3 2 = 0
    linear_combination (1)*p2
  · change z 4 0 = 0
    linear_combination (1/6)*e1 + (1/12)*e2 + (-1/12)*e3 + (-1/6)*e5 + (-1/12)*e6 + (1/12)*e7 + (1/8)*e8 + (1/24)*e9 + (-1/24)*e10 + (1/24)*e11 + (-1/8)*e12 + (-1/24)*e13 + (1/24)*e14 + (-1/24)*e15 + (1/24)*e17 + (1/12)*e18 + (1/24)*e19 + (-1/24)*e21 + (-1/12)*e22 + (-1/24)*e23 + (1/8)*e26 + (-1/16)*e28 + (1/16)*e29 + (-1/4)*p0 + (3/4)*p3 + (1/2)*p5
  · change z 4 1 = (z 10 1) + (z 11 2)
    linear_combination (-1/6)*e1 + (-1/4)*e2 + (-1/12)*e3 + (1/6)*e5 + (1/4)*e6 + (-7/12)*e7 + (3/8)*e8 + (11/24)*e9 + (-1/8)*e10 + (-5/24)*e11 + (1/8)*e12 + (1/24)*e13 + (-3/8)*e14 + (1/24)*e15 + (-1/24)*e17 + (1/4)*e18 + (7/24)*e19 + (1/24)*e21 + (-1/4)*e22 + (1/24)*e23 + (-1/8)*e26 + (1/4)*e27 + (-3/16)*e28 + (3/16)*e29 + (5/4)*p0 + (-1)*p2 + (-3/4)*p3 + (-1/2)*p5
  · change z 4 2 = (z 10 1) + (z 11 2)
    linear_combination (1/2)*e1 + (-5/12)*e2 + (1/12)*e3 + (1/2)*e5 + (5/12)*e6 + (-3/4)*e7 + (1/8)*e8 + (3/8)*e9 + (-1/24)*e10 + (-7/24)*e11 + (3/8)*e12 + (1/8)*e13 + (-11/24)*e14 + (1/8)*e15 + (-1/8)*e17 + (1/12)*e18 + (5/24)*e19 + (1/8)*e21 + (-1/12)*e22 + (1/8)*e23 + (-1/4)*e25 + (-3/8)*e26 + (1/4)*e27 + (-1/16)*e28 + (1/16)*e29 + (7/4)*p0 + (-1)*p1 + (-1)*p2 + (-1/4)*p3 + (1)*p4 + (-3/2)*p5
  · change z 5 0 = (z 10 1)/2
    linear_combination (1/6)*e1 + (1/12)*e2 + (-1/12)*e3 + (1/6)*e5 + (-1/12)*e6 + (-1/4)*e7 + (1/8)*e8 + (1/24)*e9 + (-1/24)*e10 + (1/24)*e11 + (1/8)*e12 + (1/24)*e13 + (-5/24)*e14 + (-1/8)*e15 + (1/24)*e17 + (1/12)*e18 + (1/24)*e19 + (-1/12)*e21 + (-1/12)*e22 + (-1/16)*e25 + (-1/8)*e26 + (1/4)*e27 + (-1/16)*e28 + (1/16)*e29 + (3/8)*p0 + (-1/2)*p1 + (-3/8)*p2 + (1/8)*p3 + (3/8)*p4 + (1/2)*p5
  · change z 5 1 = -3*(z 10 1)/2 - (z 11 2)
    linear_combination (-1/2)*e1 + (1/4)*e2 + (3/4)*e3 + (-1/2)*e5 + (-1/4)*e6 + (11/12)*e7 + (-3/8)*e8 + (-1/8)*e9 + (1/8)*e10 + (-1/8)*e11 + (-3/8)*e12 + (-1/8)*e13 + (5/8)*e14 + (1/24)*e15 + (-1/8)*e17 + (-1/4)*e18 + (-1/8)*e19 + (1/4)*e22 + (-1/12)*e23 + (5/16)*e25 + (3/8)*e26 + (-1/2)*e27 + (3/16)*e28 + (-3/16)*e29 + (-3/8)*p0 + (5/2)*p1 + (15/8)*p2 + (-1/8)*p3 + (-7/8)*p4 + (1/2)*p5
  · change z 5 2 = (z 10 1)/2 + (z 11 2)
    linear_combination (1/6)*e1 + (-5/12)*e2 + (5/12)*e3 + (1/6)*e5 + (5/12)*e6 + (-5/12)*e7 + (1/8)*e8 + (1/24)*e9 + (-1/24)*e10 + (1/24)*e11 + (1/8)*e12 + (1/24)*e13 + (-5/24)*e14 + (5/24)*e15 + (1/24)*e17 + (1/12)*e18 + (1/24)*e19 + (1/6)*e21 + (-1/12)*e22 + (1/12)*e23 + (-3/16)*e25 + (-1/8)*e26 + (-1/16)*e28 + (1/16)*e29 + (13/8)*p0 + (-1/2)*p1 + (-1/8)*p2 + (-1/8)*p3 + (1/8)*p4 + (-3/2)*p5
  · change z 6 0 = 0
    linear_combination (1/6)*e1 + (1/12)*e2 + (-1/12)*e3 + (-1/6)*e5 + (-1/12)*e6 + (1/12)*e7 + (1/8)*e8 + (1/24)*e9 + (-1/24)*e10 + (1/24)*e11 + (-1/8)*e12 + (-1/24)*e13 + (1/24)*e14 + (-1/24)*e15 + (1/24)*e17 + (1/12)*e18 + (1/24)*e19 + (-1/24)*e21 + (-1/12)*e22 + (-1/24)*e23 + (-1/8)*e26 + (-1/16)*e28 + (1/16)*e29 + (-1/4)*p0 + (3/4)*p3 + (1/2)*p5
  · change z 6 1 = (z 11 2)
    linear_combination (-1/6)*e1 + (-1/12)*e2 + (1/12)*e3 + (-1/2)*e5 + (1/12)*e6 + (-1/12)*e7 + (-1/8)*e8 + (-1/24)*e9 + (1/24)*e10 + (-1/24)*e11 + (1/8)*e12 + (3/8)*e13 + (-1/24)*e14 + (1/24)*e15 + (-1/24)*e17 + (-1/12)*e18 + (-1/24)*e19 + (1/8)*e21 + (1/12)*e22 + (7/24)*e23 + (1/8)*e25 + (1/8)*e26 + (1/16)*e28 + (-1/16)*e29 + (1)*p1 + (-1/4)*p2 + (1/2)*p3 + (-3/4)*p4 + (-1/2)*p5
  · change z 6 2 = (z 11 2)
    linear_combination (1/6)*e1 + (1/12)*e2 + (-1/12)*e3 + (1/6)*e5 + (-1/12)*e6 + (1/12)*e7 + (1/8)*e8 + (1/24)*e9 + (-1/24)*e10 + (1/24)*e11 + (-1/8)*e12 + (7/24)*e13 + (1/24)*e14 + (-1/24)*e15 + (1/24)*e17 + (1/12)*e18 + (1/24)*e19 + (1/24)*e21 + (-1/12)*e22 + (5/24)*e23 + (-1/8)*e25 + (-1/8)*e26 + (-1/16)*e28 + (1/16)*e29 + (-1/2)*p0 + (-1/4)*p2 + (1/4)*p4 + (1/2)*p5
  · change z 7 0 = (z 10 1)/2
    linear_combination (1/6)*e1 + (1/12)*e2 + (-1/12)*e3 + (1/6)*e5 + (-1/12)*e6 + (-1/4)*e7 + (1/8)*e8 + (1/24)*e9 + (-1/24)*e10 + (1/24)*e11 + (1/8)*e12 + (1/24)*e13 + (-5/24)*e14 + (-1/8)*e15 + (1/24)*e17 + (1/12)*e18 + (1/24)*e19 + (-1/12)*e21 + (-1/12)*e22 + (-1/16)*e25 + (-1/8)*e26 + (-1/16)*e28 + (1/16)*e29 + (3/8)*p0 + (-1/2)*p1 + (-3/8)*p2 + (1/8)*p3 + (3/8)*p4 + (1/2)*p5
  · change z 7 1 = (z 10 1)/2 - (z 11 2)
    linear_combination (1/6)*e1 + (1/12)*e2 + (-1/12)*e3 + (1/6)*e5 + (-1/12)*e6 + (5/12)*e7 + (1/8)*e8 + (1/24)*e9 + (-1/24)*e10 + (1/24)*e11 + (1/8)*e12 + (1/24)*e13 + (-5/24)*e14 + (-11/24)*e15 + (1/24)*e17 + (1/12)*e18 + (1/24)*e19 + (-1/3)*e21 + (-1/12)*e22 + (-1/12)*e23 + (1/16)*e25 + (-1/8)*e26 + (-1/16)*e28 + (1/16)*e29 + (-7/8)*p0 + (1/2)*p1 + (3/8)*p2 + (3/8)*p3 + (5/8)*p4 + (1/2)*p5
  · change z 7 2 = (z 10 1)/2 + (z 11 2)
    linear_combination (1/6)*e1 + (1/12)*e2 + (-1/12)*e3 + (1/6)*e5 + (-1/12)*e6 + (1/12)*e7 + (1/8)*e8 + (1/24)*e9 + (-1/24)*e10 + (1/24)*e11 + (1/8)*e12 + (1/24)*e13 + (-5/24)*e14 + (5/24)*e15 + (1/24)*e17 + (1/12)*e18 + (1/24)*e19 + (1/6)*e21 + (-1/12)*e22 + (1/12)*e23 + (-3/16)*e25 + (-1/8)*e26 + (-1/16)*e28 + (1/16)*e29 + (-3/8)*p0 + (-1/2)*p1 + (-1/8)*p2 + (-1/8)*p3 + (1/8)*p4 + (1/2)*p5
  · change z 8 0 = 2*(z 10 1) + (z 11 2)
    linear_combination (1/3)*e1 + (-1)*e3 + (1/3)*e5 + (-1)*e7 + (1/4)*e8 + (1/12)*e9 + (-3/4)*e10 + (-1/4)*e11 + (1/4)*e12 + (1/12)*e13 + (-3/4)*e14 + (-1/4)*e15 + (-1/6)*e17 + (1/2)*e18 + (-1/6)*e21 + (-1/2)*e22 + (-1/4)*e26 + (3/4)*e27 + (1/8)*e28 + (3/8)*e29 + (-2)*p1 + (-2)*p2 + (1)*p4 + (1)*p5
  · change z 8 1 = -(z 10 1)
    linear_combination (-2/3)*e1 + (2/3)*e3 + (-2/3)*e5 + (2/3)*e7 + (-1/2)*e8 + (-1/6)*e9 + (1/2)*e10 + (1/6)*e11 + (-1/2)*e12 + (-1/6)*e13 + (1/2)*e14 + (1/6)*e15 + (1/12)*e17 + (-1/12)*e19 + (1/12)*e21 + (-1/12)*e23 + (1/4)*e25 + (1/2)*e26 + (-1/2)*e27 + (2)*p1 + (3/2)*p2 + (-3/2)*p4
  · change z 8 2 = (z 10 1) + (z 11 2)
    linear_combination (1/3)*e1 + (-1/3)*e2 + (1/3)*e5 + (1/3)*e6 + (-2/3)*e7 + (1/4)*e8 + (1/12)*e9 + (-1/12)*e10 + (-1/4)*e11 + (1/4)*e12 + (1/12)*e13 + (-5/12)*e14 + (1/12)*e15 + (-1/6)*e17 + (1/6)*e18 + (1/12)*e21 + (-1/6)*e22 + (1/12)*e23 + (-1/8)*e25 + (-1/4)*e26 + (1/4)*e27 + (1/8)*e28 + (1/8)*e29 + (5/4)*p0 + (-1)*p1 + (-3/4)*p2 + (-1/4)*p3 + (3/4)*p4 + (-1)*p5
  · change z 9 0 = (z 10 1) + (z 11 2)
    linear_combination (1/3)*e1 + (-1/3)*e2 + (1/3)*e5 + (1/3)*e6 + (-2/3)*e7 + (1/4)*e8 + (1/12)*e9 + (-1/12)*e10 + (-1/4)*e11 + (1/4)*e12 + (1/12)*e13 + (-5/12)*e14 + (1/12)*e15 + (1/3)*e17 + (1/6)*e18 + (1/2)*e19 + (1/12)*e21 + (-1/6)*e22 + (1/12)*e23 + (-3/8)*e25 + (-1/4)*e26 + (1/4)*e27 + (-1/8)*e28 + (1/8)*e29 + (7/4)*p0 + (-1)*p1 + (-5/4)*p2 + (1/4)*p3 + (1/4)*p4 + (-1)*p5
  · change z 9 1 = 0
    linear_combination (-1/4)*e17 + (1/4)*e19 + (1/8)*e25 + (1/4)*p0 + (1)*p1 + (-1/4)*p2 + (-1/4)*p3 + (1/4)*p4
  · change z 9 2 = (z 10 1) + (z 11 2)
    linear_combination (1/3)*e1 + (-1/3)*e2 + (1/3)*e5 + (1/3)*e6 + (-2/3)*e7 + (1/4)*e8 + (1/12)*e9 + (-1/12)*e10 + (-1/4)*e11 + (1/4)*e12 + (1/12)*e13 + (-5/12)*e14 + (1/12)*e15 + (-1/6)*e17 + (1/6)*e18 + (1/12)*e21 + (-1/6)*e22 + (1/12)*e23 + (-1/8)*e25 + (-1/4)*e26 + (1/4)*e27 + (-1/8)*e28 + (1/8)*e29 + (5/4)*p0 + (-1)*p1 + (-3/4)*p2 + (-1/4)*p3 + (3/4)*p4 + (-1)*p5
  · change z 10 0 = (z 10 1) - (z 11 2)
    linear_combination (2/3)*e1 + (1/3)*e2 + (-1/3)*e3 + (2/3)*e5 + (-1/3)*e6 + (1/3)*e7 + (1/2)*e8 + (1/6)*e9 + (-1/6)*e10 + (1/6)*e11 + (1/2)*e12 + (1/6)*e13 + (1/6)*e14 + (-1/6)*e15 + (1/6)*e17 + (1/3)*e18 + (1/6)*e19 + (-1/12)*e21 + (-1/3)*e22 + (1/12)*e23 + (-3/8)*e25 + (-1/2)*e26 + (-1/4)*e28 + (-1/4)*e29 + (-5/4)*p0 + (-1)*p1 + (-1/4)*p2 + (1/4)*p3 + (5/4)*p4 + (2)*p5
  · rfl
  · change z 10 2 = (z 11 2)
    linear_combination (1/4)*e29
  · change z 11 0 = -(z 11 2)
    linear_combination (-1/2)*e21 + (-1/2)*e23 + (1/4)*e25 + (1/2)*p0 + (1/2)*p2 + (1/2)*p3 + (1/2)*p4
  · change z 11 1 = 0
    linear_combination (-1/4)*e21 + (1/4)*e23 + (1/8)*e25 + (-1/4)*p0 + (1)*p1 + (-1/4)*p2 + (1/4)*p3 + (1/4)*p4
  · rfl

/-- A triangular system for three components followed by a homogeneous pair in two unknowns. -/
private def reduced (u v w a b c r t : ℝ) :=
  a + ((v + w + 2)/4)*r + (0)*t = 0 ∧
  b + ((8*u - 3*v - 3*w - 18)/20)*r + ((u + v - 2*w)/5)*t = 0 ∧
  c + ((24*u - 19*v + w - 74)/20)*r + ((3*u - 2*v - w - 10)/5)*t = 0 ∧
  ((2*u - 5*v + w - 18)/2)*r + (2*u)*t = 0 ∧
  (-(13*u*v + 29*u*w + 42*u - 3*v^2 - 22*v*w - 30*v + w^2 - 66*w - 72)/20)*r + (-(u*v + 3*u*w + 4*u + v^2 - 4*v*w + 4*v - w^2 - 8*w)/5)*t = 0

/-- On a candidate velocity, the full bar test is equivalent to the five reduced equations. -/
private theorem five (a b c r t : ℝ) :
    mode a b c r t ∈ ker (rigidity (shift u v w) bars) ↔ reduced u v w a b c r t := by
  rw [flex_iff]
  simp only [rate,Fin.sum_univ_three]
  constructor
  · intro hz
    -- Only bars 0, 4, 16, 20 and 24 touch the displaced joint.
    have e0 : ((u) - (2))*((a) - (0)) + ((v + 2) - (1))*((b) - (r + t)) + ((w + 1) - (0))*((c) - (r + t)) = 0 := hz 0
    have e1 : ((u) - (-2))*((a) - (0)) + ((v + 2) - (1))*((b) - (t)) + ((w + 1) - (0))*((c) - (t)) = 0 := hz 4
    have e2 : ((u) - (1))*((a) - (2*r + t)) + ((v + 2) - (0))*((b) - (-r)) + ((w + 1) - (2))*((c) - (r + t)) = 0 := hz 16
    have e3 : ((u) - (-1))*((a) - (r - t)) + ((v + 2) - (0))*((b) - (r)) + ((w + 1) - (2))*((c) - (t)) = 0 := hz 20
    have e4 : ((u) - (0))*((a) - (0)) + ((v + 2) - (-2))*((b) - (0)) + ((w + 1) - (1))*((c) - (r + 2*t)) = 0 := hz 24
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination (-1/4)*e0 + (1/4)*e1
    · linear_combination (-1/20)*e0 + (-3/20)*e1 + (-1/5)*e2 + (2/5)*e4
    · linear_combination (7/20)*e0 + (1/20)*e1 + (-3/5)*e2 + (1/5)*e4
    · linear_combination (1/2)*e0 + (-1/2)*e1 + (-1)*e2 + (1)*e3
    · linear_combination ((5*u + v - 7*w + 4)/20)*e0 + (-(5*u - 3*v + w - 12)/20)*e1 + ((v + 3*w + 4)/5)*e2 + (-(2*v + w + 3)/5)*e4
  · rintro ⟨e0,e1,e2,e3,e4⟩ k
    fin_cases k
    · change ((u) - (2))*((a) - (0)) + ((v + 2) - (1))*((b) - (r + t)) + ((w + 1) - (0))*((c) - (r + t)) = 0
      linear_combination (u - 2)*e0 + (v + 1)*e1 + (w + 1)*e2 + (1)*e4
    · change ((0) - (2))*((0) - (0)) + ((2) - (1))*((0) - (r + t)) + ((-1) - (0))*((0) - (r + t)) = 0
      ring
    · change ((0) - (2))*((0) - (r/2)) + ((-2) - (-1))*((0) - (-3*r/2 - t)) + ((1) - (0))*((r + 2*t) - (r/2 + t)) = 0
      ring
    · change ((0) - (2))*((0) - (r/2)) + ((-2) - (-1))*((0) - (-3*r/2 - t)) + ((-1) - (0))*((0) - (r/2 + t)) = 0
      ring
    · change ((u) - (-2))*((a) - (0)) + ((v + 2) - (1))*((b) - (t)) + ((w + 1) - (0))*((c) - (t)) = 0
      linear_combination (u + 2)*e0 + (v + 1)*e1 + (w + 1)*e2 + (1)*e4
    · change ((0) - (-2))*((0) - (0)) + ((2) - (1))*((0) - (t)) + ((-1) - (0))*((0) - (t)) = 0
      ring
    · change ((0) - (-2))*((0) - (r/2)) + ((-2) - (-1))*((0) - (r/2 - t)) + ((1) - (0))*((r + 2*t) - (r/2 + t)) = 0
      ring
    · change ((0) - (-2))*((0) - (r/2)) + ((-2) - (-1))*((0) - (r/2 - t)) + ((-1) - (0))*((0) - (r/2 + t)) = 0
      ring
    · change ((2) - (1))*((0) - (2*r + t)) + ((1) - (0))*((r + t) - (-r)) + ((0) - (2))*((r + t) - (r + t)) = 0
      ring
    · change ((2) - (1))*((0) - (r + t)) + ((1) - (0))*((r + t) - (0)) + ((0) - (-2))*((r + t) - (r + t)) = 0
      ring
    · change ((2) - (1))*((r/2) - (2*r + t)) + ((-1) - (0))*((-3*r/2 - t) - (-r)) + ((0) - (2))*((r/2 + t) - (r + t)) = 0
      ring
    · change ((2) - (1))*((r/2) - (r + t)) + ((-1) - (0))*((-3*r/2 - t) - (0)) + ((0) - (-2))*((r/2 + t) - (r + t)) = 0
      ring
    · change ((-2) - (-1))*((0) - (r - t)) + ((1) - (0))*((t) - (r)) + ((0) - (2))*((t) - (t)) = 0
      ring
    · change ((-2) - (-1))*((0) - (-t)) + ((1) - (0))*((t) - (0)) + ((0) - (-2))*((t) - (t)) = 0
      ring
    · change ((-2) - (-1))*((r/2) - (r - t)) + ((-1) - (0))*((r/2 - t) - (r)) + ((0) - (2))*((r/2 + t) - (t)) = 0
      ring
    · change ((-2) - (-1))*((r/2) - (-t)) + ((-1) - (0))*((r/2 - t) - (0)) + ((0) - (-2))*((r/2 + t) - (t)) = 0
      ring
    · change ((u) - (1))*((a) - (2*r + t)) + ((v + 2) - (0))*((b) - (-r)) + ((w + 1) - (2))*((c) - (r + t)) = 0
      linear_combination (u - 1)*e0 + (v + 2)*e1 + (w - 1)*e2 + (1)*e4
    · change ((0) - (1))*((0) - (r + t)) + ((2) - (0))*((0) - (0)) + ((-1) - (-2))*((0) - (r + t)) = 0
      ring
    · change ((0) - (1))*((0) - (2*r + t)) + ((-2) - (0))*((0) - (-r)) + ((1) - (2))*((r + 2*t) - (r + t)) = 0
      ring
    · change ((0) - (1))*((0) - (r + t)) + ((-2) - (0))*((0) - (0)) + ((-1) - (-2))*((0) - (r + t)) = 0
      ring
    · change ((u) - (-1))*((a) - (r - t)) + ((v + 2) - (0))*((b) - (r)) + ((w + 1) - (2))*((c) - (t)) = 0
      linear_combination (u + 1)*e0 + (v + 2)*e1 + (w - 1)*e2 + (1)*e3 + (1)*e4
    · change ((0) - (-1))*((0) - (-t)) + ((2) - (0))*((0) - (0)) + ((-1) - (-2))*((0) - (t)) = 0
      ring
    · change ((0) - (-1))*((0) - (r - t)) + ((-2) - (0))*((0) - (r)) + ((1) - (2))*((r + 2*t) - (t)) = 0
      ring
    · change ((0) - (-1))*((0) - (-t)) + ((-2) - (0))*((0) - (0)) + ((-1) - (-2))*((0) - (t)) = 0
      ring
    · change ((u) - (0))*((a) - (0)) + ((v + 2) - (-2))*((b) - (0)) + ((w + 1) - (1))*((c) - (r + 2*t)) = 0
      linear_combination (u)*e0 + (v + 4)*e1 + (w)*e2 + (1)*e4
    · change ((0) - (0))*((0) - (0)) + ((2) - (-2))*((0) - (0)) + ((-1) - (-1))*((0) - (0)) = 0
      ring
    · change ((2) - (-2))*((0) - (0)) + ((1) - (1))*((r + t) - (t)) + ((0) - (0))*((r + t) - (t)) = 0
      ring
    · change ((2) - (-2))*((r/2) - (r/2)) + ((-1) - (-1))*((-3*r/2 - t) - (r/2 - t)) + ((0) - (0))*((r/2 + t) - (r/2 + t)) = 0
      ring
    · change ((1) - (1))*((2*r + t) - (r + t)) + ((0) - (0))*((-r) - (0)) + ((2) - (-2))*((r + t) - (r + t)) = 0
      ring
    · change ((-1) - (-1))*((r - t) - (-t)) + ((0) - (0))*((r) - (0)) + ((2) - (-2))*((t) - (t)) = 0
      ring

/-- The two homogeneous equations have only the zero solution exactly when their determinant is
nonzero. -/
private theorem two (A B C D : ℝ) :
    (∀ r t : ℝ, A*r+B*t = 0 → C*r+D*t = 0 → r = 0 ∧ t = 0) ↔ A*D-B*C ≠ 0 := by
  constructor
  · intro h h0
    -- Test perpendiculars to both rows first. The last test covers two zero rows as well.
    have h1 := h B (-A) (by ring) (by nlinarith)
    have h2 := h D (-C) (by nlinarith) (by ring)
    have ha : A = 0 := neg_eq_zero.mp h1.2
    have hc : C = 0 := neg_eq_zero.mp h2.2
    exact one_ne_zero (h 1 0 (by simp [ha]) (by simp [hc])).1
  · intro h r t f g
    constructor
    · apply mul_left_cancel₀ h
      linear_combination D*f - B*g
    · apply mul_left_cancel₀ h
      linear_combination A*g - C*f

/-- The shifted placement is infinitesimally rigid exactly off the zero set of the displayed
polynomial. -/
theorem rigid_iff : SpaceRigid (shift u v w) bars ↔ cubic u v w ≠ 0 := by
  let A : ℝ := (2*u - 5*v + w - 18)/2
  let B : ℝ := 2*u
  let C : ℝ := -(13*u*v + 29*u*w + 42*u - 3*v^2 - 22*v*w - 30*v + w^2 - 66*w - 72)/20
  let D : ℝ := -(u*v + 3*u*w + 4*u + v^2 - 4*v*w + 4*v - w^2 - 8*w)/5
  have ed : A*D-B*C = cubic u v w / 10 := by
    unfold A B C D cubic
    ring
  have e : A*D-B*C ≠ 0 ↔ cubic u v w ≠ 0 := by rw [ed]; simp
  rw [reduce,← e, ← two]
  constructor
  · intro hz r t h1 h2
    -- The first three equations have unit pivots, even at a coincidence.
    let a := -(((v + w + 2)/4)*r + (0)*t)
    let b := -(((8*u - 3*v - 3*w - 18)/20)*r + ((u + v - 2*w)/5)*t)
    let c := -(((24*u - 19*v + w - 74)/20)*r + ((3*u - 2*v - w - 10)/5)*t)
    have hr : reduced u v w a b c r t := by
      refine ⟨?_,?_,?_,h1,h2⟩ <;> simp only [a,b,c] <;> ring
    have hm := hz _ ((five u v w a b c r t).mpr hr) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨congrFun (congrFun hm 10) 1, congrFun (congrFun hm 11) 2⟩
  · intro h z hz hp
    have he := remaining u v w z hz hp
    have hm := hz
    rw [he] at hm
    have hh := (five u v w (z 0 0) (z 0 1) (z 0 2) (z 10 1) (z 11 2)).mp hm
    obtain ⟨ha,hb,hc,h1,h2⟩ := hh
    obtain ⟨hr,ht⟩ := h _ _ h1 h2
    simp only [hr,ht,mul_zero,add_zero] at ha hb hc
    rw [he,hr,ht,ha,hb,hc]
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [mode,Matrix.cons_val_two]
end Observations.Joint
