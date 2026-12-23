import Synergetics.FoldMotion

/-!
# Rigidity and continuity of the panels during the A-module fold

Use the four panels in [Fuller1997], Figure 913.01 C. During
the first turn two panels move together. The next two turns
each move a single panel. At every time `rigid_paths` gives a
continuous trajectory for every fixed affine combination of
vertices and the stated scale factor of 24 for the squared
distance comparison. `hinges` identifies corresponding points
along the three shared edges for any pose.

For isometry of moving faces compare [DemaineORourke2026],
p. 9, Theorem 2 and its preceding definition. The present
calculation fixes a particular path. Separation and contacts
require further tests.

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

/-- Matches use the same drawing, scale, and corner labels at every time. -/
def Rigid (P : Pose) : Prop :=
  Matches V F₁ M₁ v P.left M ∧ Matches V M₁ O v M C ∧
  Matches O F₂ V C P.right v ∧ Matches O M₂ F₂ C P.tip P.right

/-- At every real time the clipped motion belongs to one of three explicit stages. -/
theorem stages (t : ℝ) :
    (∃ u ∈ Set.Icc (0:ℝ) 1, motion t = ⟨closeLeft 0,spin u,carried u⟩) ∨
    (∃ s ∈ Set.Icc (0:ℝ) 1, 0 < s ∧ motion t = ⟨closeLeft 0,F,closeTip s⟩) ∨
    (∃ r ∈ Set.Icc (0:ℝ) 1, motion t = ⟨closeLeft r,F,M⟩) := by
  -- In the first third only the initial turn can vary.
  by_cases h : 3*t ≤ 1
  · left
    refine ⟨_,unit_mem (3*t),?_⟩
    simp only [motion,unit_zero (show 3*t-1 ≤ 0 by linarith),
      unit_zero (show 3*t-2 ≤ 0 by linarith),add_sub_cancel_right]
  right
  simp only [motion,unit_one (show 1 ≤ 3*t by linarith),spin_one,carried_one,add_sub_cancel_left]
  -- After that turn the tip or the left vertex is the remaining moving part.
  by_cases k : 3*t ≤ 2
  · left
    refine ⟨_,unit_mem (3*t-1),?_,?_⟩
    · exact lt_min (by norm_num) (lt_of_lt_of_le (by linarith) (le_max_right 0 (3*t-1)))
    · rw [unit_zero (show 3*t-2 ≤ 0 by linarith)]
  · right
    refine ⟨_,unit_mem (3*t-2),?_⟩
    rw [unit_one (show 1 ≤ 3*t-1 by linarith),tip_one]

/-- The turning left panel keeps its three prescribed squared lengths. -/
theorem rigid_left {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Matches V F₁ M₁ v (closeLeft r) M := by
  obtain ⟨h₁,h₂,h₃⟩ := face_matches.1
  unfold Matches
  rw [h₁,h₂,h₃]
  norm_num [edgeSq,F,M,Mite.m,Mite.diag,Flags.mid,v,w,closeLeft,Matrix.cons_val_two]
  all_goals repeat' first | apply And.intro | linarith only [(radial_facts hr).1]

set_option maxHeartbeats 700000 in
/-- During the first turn the right panel and its carried neighbor both keep their lengths. -/
theorem rigid_pair {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Matches O F₂ V C (spin u) v ∧ Matches O M₂ F₂ C (carried u) (spin u) := by
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,_,h₆⟩ := face_matches.2.2
  unfold Matches
  rw [h₁,h₂,h₃,h₄,h₆]
  norm_num [edgeSq,F,M,C,Mite.m,Mite.diag,Flags.mid,v,w,spin,carried,Matrix.cons_val_two]
  all_goals repeat' first | apply And.intro | linarith only [(arc_facts hu).1]

/-- The last panel keeps its three lengths as its tip turns around the shared edge. -/
theorem rigid_tip {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Matches O M₂ F₂ C (closeTip s) F := by
  obtain ⟨h₁,h₂,h₃⟩ := face_matches.2.2.2
  unfold Matches
  rw [h₁,h₂,h₃]
  norm_num [edgeSq,F,M,C,Mite.m,Mite.diag,Flags.mid,v,w,closeTip,Matrix.cons_val_two]
  all_goals repeat' first | apply And.intro | linarith only [(arc_facts hs).1]

/-- All four sets of edge equalities hold throughout the motion. -/
theorem rigid (t : ℝ) : Rigid (motion t) := by
  have h := rigid_left (r := 0) (by constructor <;> norm_num)
  -- Use the metric calculation for each active turn and the fixed endpoints for the others.
  rcases stages t with ⟨u,hu,e⟩|⟨s,hs,_,e⟩|⟨r,hr,e⟩ <;> rw [e]
  · exact ⟨h,face_matches.2.1,rigid_pair hu⟩
  · exact ⟨h,face_matches.2.1,face_matches.2.2.1,rigid_tip hs⟩
  · exact ⟨rigid_left hr,face_matches.2⟩

/-- Every material point moves continuously, and every pair of material
points of one panel keeps its distance throughout the motion.
The formula holds even for the affine extension beyond the triangle. -/
def RigidPath (a b c : XY) (x y z : ℝ → Point) : Prop :=
  (∀ u s, Continuous (fun t => blend (x t) (y t) (z t) u s)) ∧
  (∀ t u s i j, sq (blend a b c u s) (blend a b c i j) =
    24 * edgeSq (blend (x t) (y t) (z t) u s) (blend (x t) (y t) (z t) i j))

/-- Continuous vertex paths and the edge equalities give the metric identity for all affine blends. -/
theorem rigidPath_of {a b c : XY} {x y z : ℝ → Point} (hx : Continuous x)
    (hy : Continuous y) (hz : Continuous z) (h : ∀ t, Matches a b c (x t) (y t) (z t)) :
    RigidPath a b c x y z := by
  -- Extend the edge calculation to affine coordinates and use continuity of the three corners.
  refine ⟨?_,fun t => panel_metric (h t)⟩
  intro u s
  unfold blend
  exact (hx.add ((hy.sub hx).const_smul u)).add ((hz.sub hx).const_smul s)

/-- Each of the four panels satisfies the distance comparison throughout the motion.
The second panel stays fixed, with constant corners. -/
theorem rigid_paths :
    RigidPath V F₁ M₁ (fun _ => v) (fun t => (motion t).left) (fun _ => M) ∧
    RigidPath V M₁ O (fun _ => v) (fun _ => M) (fun _ => C) ∧
    RigidPath O F₂ V (fun _ => C) (fun t => (motion t).right) (fun _ => v) ∧
    RigidPath O M₂ F₂ (fun _ => C) (fun t => (motion t).tip) (fun t => (motion t).right) := by
  obtain ⟨h₁,h₂,h₃⟩ := continuous_vertices
  exact ⟨rigidPath_of continuous_const h₁ continuous_const (fun t => (rigid t).1),
    rigidPath_of continuous_const continuous_const continuous_const (fun t => (rigid t).2.1),
    rigidPath_of continuous_const h₂ continuous_const (fun t => (rigid t).2.2.1),
    rigidPath_of continuous_const h₃ h₂ (fun t => (rigid t).2.2.2)⟩

/-- Both parameterizations of every shared crease agree pointwise. -/
theorem hinges (P : Pose) (r : ℝ) :
    blend v P.left M 0 r = blend v M C r 0 ∧
    blend v M C 0 r = blend C P.right v 0 (1-r) ∧
    blend C P.right v r 0 = blend C P.tip P.right 0 r := by
  unfold blend
  constructor
  · module
  constructor <;> module

end
end Synergetics.Origami.Net.Motion
