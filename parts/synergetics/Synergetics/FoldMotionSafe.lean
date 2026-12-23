import Synergetics.FoldMotionMetric
import Synergetics.FoldMotionPlanes

/-!
# Separation through the three turns

A static plane separates the first panel until the final instant.
During the first turn, the plane between the last two panels follows
their common edge. The remaining pairs use fixed supporting planes.

Take the four panels of the A-module net in [Fuller1997],
Figure 913.01 C. During the first turn a separating plane moves
with the hinge. At the closed pose several vertices coincide,
so that pose has a separate check. The result `collision_free`
says that at every real time each panel's relative interior
misses every other panel. Boundaries may touch.

For comparison, [DemaineORourke2026], Theorem 2, gives a monotone
blooming of some net for each solid prismatoid. Here the net and
motion are fixed. The check compares panels at a single time and
doesn't impose monotonicity or track contacts between times.

References
[DemaineORourke2026] Erik D. Demaine and Joseph O'Rourke.
Edge Unfolding and Continuous Blooming of Convex Prismatoids.
Preprint, version 1, 2026. arxiv:2612.32785

[Fuller1997] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Estate of R. Buckminster Fuller, electronic edition, 1997.
-/
set_option autoImplicit false
namespace Synergetics.Origami.Net.Motion
noncomputable section

/-- All six pairs, with contact permitted only on both boundaries. -/
def Safe (P : Pose) : Prop :=
  Clear (panel v P.left M) (panel v M C) ∧
  Clear (panel v P.left M) (panel C P.right v) ∧
  Clear (panel v P.left M) (panel C P.tip P.right) ∧
  Clear (panel v M C) (panel C P.right v) ∧
  Clear (panel v M C) (panel C P.tip P.right) ∧
  Clear (panel C P.right v) (panel C P.tip P.right)

/-- Require all three pairs among the panels other than the left one to be clear. -/
private def far (R T : Point) : Prop :=
  Clear (panel v M C) (panel C R v) ∧
  Clear (panel v M C) (panel C T R) ∧
  Clear (panel C R v) (panel C T R)

/-- Separate the left panel using the coordinate sum and use `far` for the rest. -/
private theorem near {A R T : Point}
    (a : A 0 + A 1 + A 2 < 1)
    (r : 1 ≤ R 0 + R 1 + R 2)
    (t : 1 ≤ T 0 + T 1 + T 2)
    (h : far R T) : Safe ⟨A,R,T⟩ := by
  refine ⟨?_,?_,?_,h⟩
  all_goals
    apply separate (1,1,1,-1) <;>
      norm_num [value,v,M,C,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two] <;> linarith

/-- Check the three pairs involving the left panel at the fully closed pose. -/
private theorem closed (h : far F M) : Safe ⟨F,F,M⟩ := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,h⟩
  · apply avoid (1,1,0,-1) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]
  · apply avoid (-1,-1,-1,1) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]
  · apply avoid (0,-1,1,0) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]
  · apply avoid (-1,-1,-1,1) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]
  · apply avoid (-1,1,0,0) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]
  · apply avoid (-1,-1,-1,1) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]

/-- When both moving panels turn as a pair, the vector from F₂ to v
is normal to a separating plane through the hinge C–F₂. -/
private def normal (R : Point) : Plane :=
  (R 0 - 1,R 1,R 2,(1 - R 0 - R 1 - R 2)/2)

set_option maxHeartbeats 500000 in
/-- Separate the last two moving panels by a plane through their common hinge. -/
private theorem pair_normal {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Clear (panel C (spin u) v) (panel C (carried u) (spin u)) := by
  have e := (arc_facts hu).1
  -- Evaluate the moving normal on the hinge and the two opposite vertices.
  have h₁ : value (normal (spin u)) C = 0 := by
    norm_num [value,normal,C,Mite.diag,Matrix.cons_val_two]
    ring
  have h₂ : value (normal (spin u)) (spin u) = 0 := by
    norm_num [value,normal,spin,Matrix.cons_val_two]
    linarith only [e]
  have h₃ : value (normal (spin u)) v = -2/3 := by
    norm_num [value,normal,spin,v,Matrix.cons_val_two]
    ring
  have h₄ : value (normal (spin u)) (carried u) = 1/3 := by
    norm_num [value,normal,spin,carried,Matrix.cons_val_two]
    linarith only [e]
  apply separate (normal (spin u)) <;> norm_num [h₁,h₂,h₃,h₄]

/-- During the first turn, use the coordinate bounds to separate the middle panel from the last two. -/
private theorem first_far {R T : Point}
    (r : R 1 ≤ R 2) (t : T 1 ≤ T 2)
    (d : (R 1 < R 2 ∧ T 1 < T 2) ∨ (R 0 + R 1 < 1 ∧ T 0 + T 1 < 1))
    (h : Clear (panel C R v) (panel C T R)) : far R T := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,h⟩
  · apply avoid (0,-1,1,0) <;>
      norm_num [value,v,M,C,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]
    linarith
  · rcases d with ⟨u,_⟩|⟨u,_⟩
    · apply avoid (0,1,-1,0) <;>
        norm_num [value,v,M,C,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two] <;> linarith
    · apply avoid (1,1,0,-1) <;>
        norm_num [value,v,M,C,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two] <;> linarith
  · apply avoid (0,-1,1,0) <;>
      norm_num [value,v,M,C,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two] <;> linarith
  · rcases d with ⟨u,z⟩|⟨u,z⟩
    · apply avoid (0,1,-1,0) <;>
        norm_num [value,v,M,C,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two] <;> linarith
    · apply avoid (1,1,0,-1) <;>
        norm_num [value,v,M,C,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two] <;> linarith

/-- After the first turn, bounds on the tip suffice to separate the three panels. -/
private theorem later_far {T : Point}
    (x : T 0 ≤ T 1) (y : T 2 < T 1) (z : T 0 + T 1 ≤ 1) : far F T := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · apply avoid (0,-1,1,0) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]
  · apply avoid (1,1,0,-1) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]
  · apply avoid (-1,1,0,0) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]
    linarith
  · apply avoid (1,1,0,-1) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two] <;> linarith
  · apply avoid (-1,1,0,0) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two]
    linarith
  · apply avoid (0,-1,1,0) <;>
      norm_num [value,v,M,C,F,Mite.diag,Mite.m,Flags.mid,w,Matrix.cons_val_two] <;> linarith

/-- The moving left vertex stays strictly below the coordinate-sum plane until closure. -/
private theorem left_lt {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (k : r < 1) :
    closeLeft r 0 + closeLeft r 1 + closeLeft r 2 < 1 := by
  norm_num [closeLeft,Matrix.cons_val_two]
  linarith only [(radial_facts hr).2.2 k]

/-- The spin and its carried tip keep all panel pairs clear on the first stage. -/
theorem first_safe {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Safe ⟨closeLeft 0,spin u,carried u⟩ := by
  obtain ⟨_,_,hp,hs,hk⟩ := arc_facts hu
  apply near (left_lt (by constructor <;> norm_num) (by norm_num))
  · norm_num [spin,Matrix.cons_val_two]
    linarith
  · norm_num [carried,Matrix.cons_val_two]
    linarith
  -- Check the bounds on the moving vertices and use the hinge plane for the last pair.
  apply first_far _ _ _ (pair_normal hu)
  · norm_num [spin,Matrix.cons_val_two]
    linarith
  · norm_num [carried,Matrix.cons_val_two]
    linarith
  · rcases eq_or_lt_of_le hu.1 with e|p
    · left
      rw [← e]
      norm_num [spin,carried,arc_zero,Matrix.cons_val_two]
    · right
      have h := hp p
      norm_num [spin,carried,Matrix.cons_val_two]
      constructor <;> linarith

/-- The positive part of the second turn keeps the tip in the region needed for separation. -/
theorem second_safe {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (p : 0 < s) :
    Safe ⟨closeLeft 0,F,closeTip s⟩ := by
  obtain ⟨_,_,hp,hw,hk⟩ := arc_facts hs
  have h := hp p
  apply near (left_lt (by constructor <;> norm_num) (by norm_num))
  · norm_num [F,Mite.diag,Matrix.cons_val_two]
  · norm_num [closeTip,Matrix.cons_val_two]
    linarith
  apply later_far <;> norm_num [closeTip,Matrix.cons_val_two] <;> linarith

/-- The final turn is clear both before closure and at the endpoint. -/
theorem third_safe {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Safe ⟨closeLeft r,F,M⟩ := by
  have h : far F M := by
    apply later_far <;> norm_num [M,Mite.m,Flags.mid,v,w,Matrix.cons_val_two]
  -- At the last instant the strict sum bound disappears. Use the closed-pose planes there.
  rcases eq_or_lt_of_le hr.2 with e|k
  · rw [e,left_one]
    exact closed h
  exact near (left_lt hr k) (by norm_num [F,Mite.diag,Matrix.cons_val_two])
    (by norm_num [M,Mite.m,Flags.mid,v,w,Matrix.cons_val_two]) h

/-- Continuous collision avoidance, including the fully flat and
fully closed configurations and both stage junctions. -/
theorem collision_free (t : ℝ) : Safe (motion t) := by
  rcases stages t with ⟨u,hu,e⟩|⟨s,hs,hp,e⟩|⟨r,hr,e⟩ <;> rw [e]
  · exact first_safe hu
  · exact second_safe hs hp
  · exact third_safe hr

end
end Synergetics.Origami.Net.Motion
