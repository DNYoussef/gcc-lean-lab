import Synergetics.OrigamiNet

/-!
# A continuous three-hinge motion of the triangular A-module net

The second panel VM₁O stays fixed as vMC. During the first third of the
motion the last two panels rotate together around vC. During the middle
third M₂ turns around CF. During the final third F₁ turns around vM.
All points are in the original three-dimensional coordinates. The flat
drawing uses the length scale of `Net.face_matches`.

Read the joins in [Fuller1997], Figure 913.01 C, in the order
CE, EF, CD. The first turn carries the last panel along with
its neighbor. At the handoff its tip has reached exactly the
starting point of its own turn. Three clipped parameters make
this a single continuous path for the moving vertices.

`initial` and `final` check the two ends. `continuous_vertices`
does not by itself test intersections or preserve all lengths.
[DemaineORourke2026], Theorem 2, proves the existence of a
monotone unfolding for a solid prismatoid, which can include a
tetrahedron with a point lid. This file fixes the starting net
and specifies its particular path in the folding direction.

References
[Fuller1997] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Estate of R. Buckminster Fuller, electronic edition, 1997.

[DemaineORourke2026] Erik D. Demaine and Joseph O'Rourke.
Edge Unfolding and Continuous Blooming of Convex Prismatoids.
Preprint, version 1, 2026. arxiv:2612.32785
-/
set_option autoImplicit false
namespace Synergetics.Origami.Net.Motion
noncomputable section

/-- The three moving corners. Shared vertices v, M and C are fixed. -/
structure Pose where
  left : Point
  right : Point
  tip : Point

/-- The original drawing embedded in the plane of the second face. -/
def embed (p : XY) : Point := ![1/2 + √6*p.1/12, 1/2 - √6*p.1/12, -√3*p.2/6]

/-- The planar squared distance is twenty-four times `edgeSq` of the embedded
points. The latter is half the ordinary squared coordinate distance. -/
theorem embed_metric (p q : XY) : sq p q = 24*edgeSq (embed p) (embed q) := by
  have e₃ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have e₆ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  norm_num [sq,edgeSq,embed,Matrix.cons_val_two]
  linear_combination -(p.1 - q.1)^2 / 6 * e₆ - (p.2 - q.2)^2 / 3 * e₃

/-- A unit-time parameter for a rotation arc of 120 degrees. -/
def arc (u : ℝ) : ℝ := √(4*u - 3*u^2)

/-- Position of F₂ during the first turn. -/
def spin (u : ℝ) : Point :=
  ![(4-u-arc u)/6, (2+u-arc u)/6, (2-u)/3]

/-- Position of M₂ while panels three and four stay coplanar. -/
def carried (u : ℝ) : Point :=
  ![(2-u-arc u)/4, (2+u-arc u)/4, 1-u/2]

/-- Position of M₂ during the second turn. -/
def closeTip (u : ℝ) : Point :=
  ![u/2, (2-u+arc u)/4, (2-u-arc u)/4]

/-- Interpolate the scaled height for the final turn from minus the square root of six to two. -/
def height (u : ℝ) : ℝ := -√6 + (2+√6)*u
/-- The nonnegative radial term completes the fixed squared length of the final turn. -/
def radial (u : ℝ) : ℝ := √((6 - (height u)^2)/2)

/-- Position of F₁ during the last turn. -/
def closeLeft (u : ℝ) : Point :=
  ![(3-radial u)/6, (3-radial u)/6, height u / 6]

/-- Clip a real parameter to the closed interval from zero to one. -/
def unit (u : ℝ) : ℝ := min 1 (max 0 u)

/-- The whole path, extended constantly beyond [0,1]. -/
def motion (t : ℝ) : Pose :=
  let u := unit (3*t)
  let s := unit (3*t-1)
  let r := unit (3*t-2)
  ⟨closeLeft r, spin u, carried u + closeTip s - closeTip 0⟩

/-- The square identity and weak bounds for the arc term on the unit interval,
with strict positivity when the parameter is positive. -/
theorem arc_facts {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    arc u ^ 2 = 4*u - 3*u^2 ∧ 0 ≤ arc u ∧
    (0 < u → 0 < arc u) ∧ u + arc u ≤ 2 ∧ 3*u-2 ≤ arc u := by
  obtain ⟨h₁,h₂⟩ := hu
  -- On the unit interval the radicand is nonnegative, so squaring recovers the polynomial.
  have e : arc u ^ 2 = 4*u - 3*u^2 :=
    Real.sq_sqrt (by nlinarith)
  have n : 0 ≤ arc u := Real.sqrt_nonneg _
  refine ⟨e,n,?_,?_,?_⟩
  · intro h
    exact Real.sqrt_pos.2 (by nlinarith)
  · nlinarith [sq_nonneg (1-u)]
  -- Split where the proposed linear lower bound changes sign.
  · by_cases b : u ≤ 2/3
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ 3*u-1 by linarith) (sub_nonneg.mpr h₂)]

/-- The radial identity gives a weak height bound with strictness before the last endpoint. -/
theorem radial_facts {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    2 * radial u ^ 2 + height u ^ 2 = 6 ∧
    height u ≤ 2 * radial u ∧ (u < 1 → height u < 2 * radial u) := by
  obtain ⟨h₁,h₂⟩ := hu
  have p : 0 < √6 := Real.sqrt_pos.2 (by norm_num)
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have w : 2 < √6 := by nlinarith
  -- First enclose the height between the two endpoint values.
  have lo : -√6 ≤ height u := by unfold height; nlinarith
  have hi : height u ≤ 2 := by unfold height; nlinarith
  have n : 0 ≤ radial u := Real.sqrt_nonneg _
  have e : radial u ^ 2 = (6 - (height u)^2)/2 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg (show 0 ≤ √6-height u by linarith) (show 0 ≤ √6+height u by linarith)])
  refine ⟨by linarith,?_,?_⟩
  -- The comparison is immediate at nonpositive height and can be squared otherwise.
  · by_cases g : height u ≤ 0
    · linarith
    · nlinarith
  · intro h
    have k : height u < 2 := by unfold height; nlinarith
    by_cases g : height u < 0
    · linarith
    · nlinarith

/-- Every clipped time belongs to the unit interval. -/
theorem unit_mem (t : ℝ) : unit t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

/-- Times before or at the start clip to zero. -/
theorem unit_zero {t : ℝ} (h : t ≤ 0) : unit t = 0 := by
  rw [unit,max_eq_left h,min_eq_right (by norm_num)]

/-- Times after or at the end clip to one. -/
theorem unit_one {t : ℝ} (h : 1 ≤ t) : unit t = 1 := by
  rw [unit,min_eq_left (le_trans h (le_max_right 0 t))]

/-- The common arc term vanishes at the start. -/
theorem arc_zero : arc 0 = 0 := by simp [arc]
/-- The arc term equals one at the end. -/
theorem arc_one : arc 1 = 1 := by norm_num [arc]

/-- At the first handoff the right corner reaches the spatial face center. -/
theorem spin_one : spin 1 = F := by
  ext i
  fin_cases i <;> norm_num [spin,arc_one,F,Mite.diag,Matrix.cons_val_two]

/-- The end of the carried motion is the start of the tip's own turn. -/
theorem carried_one : carried 1 = closeTip 0 := by
  ext i
  fin_cases i <;> norm_num [carried,closeTip,arc_one,arc_zero,Matrix.cons_val_two]

/-- At the end of the second turn the tip reaches the edge midpoint. -/
theorem tip_one : closeTip 1 = M := by
  ext i
  fin_cases i <;> norm_num [closeTip,arc_one,M,Mite.m,Flags.mid,v,w,Matrix.cons_val_two]

/-- The last moving corner finishes at the face center. -/
theorem left_one : closeLeft 1 = F := by
  have h : height 1 = 2 := by unfold height; ring
  have r : radial 1 = 1 := by norm_num [radial,h]
  ext i
  fin_cases i <;> norm_num [closeLeft,r,h,F,Mite.diag,Matrix.cons_val_two]

/-- At time zero the three fixed and three moving corners agree with the embedded drawing. -/
theorem initial : embed V = v ∧ embed M₁ = M ∧ embed O = C ∧
    (motion 0).left = embed F₁ ∧ (motion 0).right = embed F₂ ∧
    (motion 0).tip = embed M₂ := by
  have h : height 0 = -√6 := by simp [height]
  have s₃ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have s₆ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have z₃ := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have z₆ := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 6)
  -- At the flat end the radial term vanishes.
  have r : radial 0 = 0 := by simp [radial,h,s₆]
  have m : √3*√2 = √6 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  simp only [motion,unit_zero (show 3*(0:ℝ) ≤ 0 by norm_num),
    unit_zero (show 3*(0:ℝ)-1 ≤ 0 by norm_num),unit_zero (show 3*(0:ℝ)-2 ≤ 0 by norm_num),
    add_sub_cancel_right]
  -- Check the three fixed corners before the three moving ones.
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ext i
  all_goals fin_cases i <;>
    norm_num [embed,V,M₁,O,F₁,F₂,M₂,v,M,Mite.m,Flags.mid,w,C,Mite.diag,closeLeft,r,
      spin,carried,arc_zero,h,Matrix.cons_val_two]
  all_goals nlinarith

/-- At time one both copies of each cut vertex coincide in space. -/
theorem final : (motion 1).left = F ∧ (motion 1).right = F ∧ (motion 1).tip = M := by
  simp only [motion,unit_one (show (1:ℝ) ≤ 3*1 by norm_num),
    unit_one (show (1:ℝ) ≤ 3*1-1 by norm_num),unit_one (show (1:ℝ) ≤ 3*1-2 by norm_num),
    left_one,spin_one,tip_one,carried_one,add_sub_cancel_left,and_self]

set_option maxHeartbeats 600000 in
/-- Each of the three moving corners varies continuously with real time. -/
theorem continuous_vertices : Continuous (fun t => (motion t).left) ∧
    Continuous (fun t => (motion t).right) ∧ Continuous (fun t => (motion t).tip) := by
  -- Clipping and the real square root both preserve continuity.
  refine ⟨?_,?_,?_⟩
  all_goals
    apply continuous_pi
    intro i
    fin_cases i <;>
      norm_num [motion,closeLeft,radial,height,carried,spin,closeTip,unit,arc,Matrix.cons_val_two] <;> fun_prop

end
end Synergetics.Origami.Net.Motion
