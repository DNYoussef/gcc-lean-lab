import Synergetics.OrigamiNet

/-!
# A continuous three-hinge motion of the triangular A-module net

The second panel VM₁O stays fixed as vMC. During the first third of the
motion the last two panels rotate together around vC. During the middle
third M₂ turns around CF. During the final third F₁ turns around vM.
All points are in the original three-dimensional coordinates. The flat
drawing uses the length scale of `Net.face_matches`.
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

def height (u : ℝ) : ℝ := -√6 + (2+√6)*u
def radial (u : ℝ) : ℝ := √((6 - (height u)^2)/2)

/-- Position of F₁ during the last turn. -/
def closeLeft (u : ℝ) : Point :=
  ![(3-radial u)/6, (3-radial u)/6, height u / 6]

def unit (u : ℝ) : ℝ := min 1 (max 0 u)

/-- The whole path, extended constantly beyond [0,1]. -/
def motion (t : ℝ) : Pose :=
  let u := unit (3*t)
  let s := unit (3*t-1)
  let r := unit (3*t-2)
  ⟨closeLeft r, spin u, carried u + closeTip s - closeTip 0⟩

/-- Arc bounds including strictness away from the endpoints. -/
theorem arc_facts {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    arc u ^ 2 = 4*u - 3*u^2 ∧ 0 ≤ arc u ∧
    (0 < u → 0 < arc u) ∧ u + arc u ≤ 2 ∧ 3*u-2 ≤ arc u := by
  obtain ⟨h₁,h₂⟩ := hu
  have e : arc u ^ 2 = 4*u - 3*u^2 :=
    Real.sq_sqrt (by nlinarith)
  have n : 0 ≤ arc u := Real.sqrt_nonneg _
  refine ⟨e,n,?_,?_,?_⟩
  · intro h
    exact Real.sqrt_pos.2 (by nlinarith)
  · nlinarith [sq_nonneg (1-u)]
  · by_cases b : u ≤ 2/3
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ 3*u-1 by linarith) (sub_nonneg.mpr h₂)]

theorem radial_facts {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    2 * radial u ^ 2 + height u ^ 2 = 6 ∧
    height u ≤ 2 * radial u ∧ (u < 1 → height u < 2 * radial u) := by
  obtain ⟨h₁,h₂⟩ := hu
  have p : 0 < √6 := Real.sqrt_pos.2 (by norm_num)
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have w : 2 < √6 := by nlinarith
  have lo : -√6 ≤ height u := by unfold height; nlinarith
  have hi : height u ≤ 2 := by unfold height; nlinarith
  have n : 0 ≤ radial u := Real.sqrt_nonneg _
  have e : radial u ^ 2 = (6 - (height u)^2)/2 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg (show 0 ≤ √6-height u by linarith) (show 0 ≤ √6+height u by linarith)])
  refine ⟨by linarith,?_,?_⟩
  · by_cases g : height u ≤ 0
    · linarith
    · nlinarith
  · intro h
    have k : height u < 2 := by unfold height; nlinarith
    by_cases g : height u < 0
    · linarith
    · nlinarith

theorem unit_mem (t : ℝ) : unit t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

theorem unit_zero {t : ℝ} (h : t ≤ 0) : unit t = 0 := by
  rw [unit,max_eq_left h,min_eq_right (by norm_num)]

theorem unit_one {t : ℝ} (h : 1 ≤ t) : unit t = 1 := by
  rw [unit,min_eq_left (le_trans h (le_max_right 0 t))]

theorem arc_zero : arc 0 = 0 := by simp [arc]
theorem arc_one : arc 1 = 1 := by norm_num [arc]

theorem spin_one : spin 1 = F := by
  ext i
  fin_cases i <;> norm_num [spin,arc_one,F,Mite.diag,Matrix.cons_val_two]

theorem carried_one : carried 1 = closeTip 0 := by
  ext i
  fin_cases i <;> norm_num [carried,closeTip,arc_one,arc_zero,Matrix.cons_val_two]

theorem tip_one : closeTip 1 = M := by
  ext i
  fin_cases i <;> norm_num [closeTip,arc_one,M,Mite.m,Flags.mid,v,w,Matrix.cons_val_two]

theorem left_one : closeLeft 1 = F := by
  have h : height 1 = 2 := by unfold height; ring
  have r : radial 1 = 1 := by norm_num [radial,h]
  ext i
  fin_cases i <;> norm_num [closeLeft,r,h,F,Mite.diag,Matrix.cons_val_two]

theorem initial : embed V = v ∧ embed M₁ = M ∧ embed O = C ∧
    (motion 0).left = embed F₁ ∧ (motion 0).right = embed F₂ ∧
    (motion 0).tip = embed M₂ := by
  have h : height 0 = -√6 := by simp [height]
  have s₃ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have s₆ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have z₃ := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have z₆ := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have r : radial 0 = 0 := by simp [radial,h,s₆]
  have m : √3*√2 = √6 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  simp only [motion,unit_zero (show 3*(0:ℝ) ≤ 0 by norm_num),
    unit_zero (show 3*(0:ℝ)-1 ≤ 0 by norm_num),unit_zero (show 3*(0:ℝ)-2 ≤ 0 by norm_num),
    add_sub_cancel_right]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ext i
  all_goals fin_cases i <;>
    norm_num [embed,V,M₁,O,F₁,F₂,M₂,v,M,Mite.m,Flags.mid,w,C,Mite.diag,closeLeft,r,
      spin,carried,arc_zero,h,Matrix.cons_val_two]
  all_goals nlinarith

theorem final : (motion 1).left = F ∧ (motion 1).right = F ∧ (motion 1).tip = M := by
  simp only [motion,unit_one (show (1:ℝ) ≤ 3*1 by norm_num),
    unit_one (show (1:ℝ) ≤ 3*1-1 by norm_num),unit_one (show (1:ℝ) ≤ 3*1-2 by norm_num),
    left_one,spin_one,tip_one,carried_one,add_sub_cancel_left,and_self]

set_option maxHeartbeats 600000 in
theorem continuous_vertices : Continuous (fun t => (motion t).left) ∧
    Continuous (fun t => (motion t).right) ∧ Continuous (fun t => (motion t).tip) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply continuous_pi
    intro i
    fin_cases i <;>
      norm_num [motion,closeLeft,radial,height,carried,spin,closeTip,unit,arc,Matrix.cons_val_two] <;> fun_prop

end
end Synergetics.Origami.Net.Motion
