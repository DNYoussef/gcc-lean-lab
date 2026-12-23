import Synergetics.FoldMotionSafe

/-!
# A single continuous map from the entire sheet into three-space

The positive part of each crease equation vanishes on one side of the
crease. Combining three such functions with the three corner displacements
gives a single formula for the motion, including on every hinge.

A crease has a signed affine equation. Take its positive part
and use it to weight a moving corner's displacement. In this
net the right corner needs a difference of two positive parts.
The formula `place` combines all three displacements. It is
continuous across the creases and affine on each panel, as
`continuous_fold` and `place_blend` show.

The net follows [Fuller1997], Figure 913.01 C. The scalar maximum
is a hinge function in the sense of [Breiman1993], p. 999.
The geometric coefficients come from the net. For the extra
conditions on a rigid folding motion, compare [HeGuest2021],
Definitions 5-6. This map alone doesn't track layer order.

References
[Breiman1993] Leo Breiman.
Hinging Hyperplanes for Regression, Classification, and Function Approximation.
IEEE Transactions on Information Theory 39(3), 999-1013, 1993. doi:10.1109/18.256506

[Fuller1997] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Estate of R. Buckminster Fuller, electronic edition, 1997.

[HeGuest2021] Zeyuan He and Simon D. Guest.
On Rigid Origami I: Piecewise-planar Paper with Straight-line Creases.
Preprint, version 3, 2021. arxiv:1803.01430
-/
set_option autoImplicit false
namespace Synergetics.Origami.Net.Motion
noncomputable section

/-- Store two linear coefficients and the constant term of an affine crease equation. -/
abbrev Line := ℝ × ℝ × ℝ

/-- Evaluate a crease equation at a planar point. -/
def eval (l : Line) (p : XY) : ℝ := l.1*p.1 + l.2.1*p.2 + l.2.2
/-- Take the positive part of a crease value. -/
def plus (l : Line) (p : XY) : ℝ := max 0 (eval l p)

/-- Choose the upper crease equation with value one at the moving left corner. -/
def upper : Line := (0,√2/2,0)
/-- Choose the oblique crease equation used to position the right corner. -/
def diagonal : Line := (√6/6,-√3/3,-1)
/-- Choose the lower crease equation with value one at the moving tip. -/
def lower : Line := (-√6/6,-√3/3,-1)

/-- Add the three weighted corner displacements to the initial embedding of the point. -/
def place (P : Pose) (p : XY) : Point :=
  embed p + plus upper p • (P.left - embed F₁) +
    ((3/2)*(plus diagonal p - plus lower p)) • (P.right - embed F₂) +
    plus lower p • (P.tip - embed M₂)

/-- One formula for every point of the sheet, extended to all times. -/
def fold (t : ℝ) (p : XY) : Point := place (motion t) p

/-- At time zero the three displacements vanish everywhere on the plane. -/
theorem fold_zero (p : XY) : fold 0 p = embed p := by
  obtain ⟨_,_,_,e₁,e₂,e₃⟩ := initial
  simp [fold,place,e₁,e₂,e₃]

/-- The position varies continuously in time and in the planar point together. -/
theorem continuous_fold : Continuous (fun z : ℝ × XY => fold z.1 z.2) := by
  have ge : Continuous embed := by
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num [embed,Matrix.cons_val_two] <;> fun_prop
  -- Combine continuity of the crease weights with continuity of the three moving vertices.
  have gp (l : Line) : Continuous (plus l) := by
    unfold plus eval
    fun_prop
  obtain ⟨h₁,h₂,h₃⟩ := continuous_vertices
  exact (((ge.comp continuous_snd).add (((gp upper).comp continuous_snd).smul
    ((h₁.comp continuous_fst).sub continuous_const))).add
    ((continuous_const.mul (((gp diagonal).comp continuous_snd).sub
      ((gp lower).comp continuous_snd))).smul ((h₂.comp continuous_fst).sub
        continuous_const))).add (((gp lower).comp continuous_snd).smul
          ((h₃.comp continuous_fst).sub continuous_const))

/-- The three vertices lie on one closed side of the supplied line. -/
def SameSide (l : Line) (a b c : XY) : Prop :=
  (eval l a ≤ 0 ∧ eval l b ≤ 0 ∧ eval l c ≤ 0) ∨
  (0 ≤ eval l a ∧ 0 ≤ eval l b ∧ 0 ≤ eval l c)

/-- Require the three corners to stay on one closed side of each crease. -/
def Cell (a b c : XY) : Prop :=
  SameSide upper a b c ∧ SameSide diagonal a b c ∧ SameSide lower a b c

/-- On a single closed side, taking the positive part commutes with a convex blend. -/
theorem plus_blend {l : Line} {a b c : XY} (h : SameSide l a b c)
    {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hk : u+s ≤ 1) :
    plus l (blend a b c u s) = blend (plus l a) (plus l b) (plus l c) u s := by
  -- First commute the affine crease equation with the blend.
  have he : eval l (blend a b c u s) =
      (1-u-s) * eval l a + u * eval l b + s * eval l c := by
    simp only [eval,blend,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h₀ : 0 ≤ 1-u-s := by linarith
  unfold plus
  rw [he]
  -- On one side all positive parts vanish. On the other they equal the original values.
  rcases h with ⟨x,y,z⟩|⟨x,y,z⟩
  · have e := add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₀ x)
      (mul_nonpos_of_nonneg_of_nonpos hu y)) (mul_nonpos_of_nonneg_of_nonpos hs z)
    rw [max_eq_left e,max_eq_left x,max_eq_left y,max_eq_left z]
    simp [blend]
  · have e := add_nonneg (add_nonneg (mul_nonneg h₀ x) (mul_nonneg hu y)) (mul_nonneg hs z)
    rw [max_eq_right e,max_eq_right x,max_eq_right y,max_eq_right z]
    simp only [blend,smul_eq_mul]
    ring

/-- The initial embedding preserves affine blends. -/
theorem embed_blend (a b c : XY) (u s : ℝ) :
    embed (blend a b c u s) = blend (embed a) (embed b) (embed c) u s := by
  ext i
  fin_cases i <;> norm_num [embed,blend,Matrix.cons_val_two] <;> ring

set_option maxHeartbeats 600000 in
/-- Suppose that for each crease the vertices lie in a common closed half-plane.
Placing any convex blend, including a boundary point, gives the blend of the placed corners. -/
theorem place_blend (P : Pose) {a b c : XY} (h : Cell a b c)
    {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hk : u+s ≤ 1) :
    place P (blend a b c u s) = blend (place P a) (place P b) (place P c) u s := by
  unfold place
  rw [embed_blend,plus_blend h.1 hu hs hk,plus_blend h.2.1 hu hs hk,
    plus_blend h.2.2 hu hs hk]
  unfold blend
  simp only [smul_eq_mul]
  module

/-- Evaluate all three crease equations at the six labeled planar points. -/
private theorem coords :
    eval upper V = 0 ∧ eval upper F₁ = 1 ∧ eval upper M₁ = 0 ∧
    eval upper O ≤ 0 ∧ eval upper F₂ ≤ 0 ∧ eval upper M₂ ≤ 0 ∧
    eval diagonal V = 0 ∧ eval diagonal F₁ ≤ 0 ∧ eval diagonal M₁ ≤ 0 ∧
    eval diagonal O = 0 ∧ eval diagonal F₂ = 2/3 ∧ eval diagonal M₂ = 1 ∧
    eval lower V ≤ 0 ∧ eval lower F₁ ≤ 0 ∧ eval lower M₁ ≤ 0 ∧
    eval lower O = 0 ∧ eval lower F₂ = 0 ∧ eval lower M₂ = 1 := by
  -- Reduce the corner evaluations to products of the square roots in the line coefficients.
  have x := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have y := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have z := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have a := mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg 2)
  norm_num [eval,upper,diagonal,lower,V,F₁,M₁,O,F₂,M₂]
  all_goals repeat' first | apply And.intro | linarith only [x,y,z,a]

/-- Each of the four triangles occupies one closed side of each line. -/
theorem cells : Cell V F₁ M₁ ∧ Cell V M₁ O ∧ Cell O F₂ V ∧ Cell O M₂ F₂ := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r⟩ := coords
  refine ⟨⟨Or.inr ?_,Or.inl ?_,Or.inl ?_⟩,⟨Or.inl ?_,Or.inl ?_,Or.inl ?_⟩,
    ⟨Or.inl ?_,Or.inr ?_,Or.inl ?_⟩,⟨Or.inl ?_,Or.inr ?_,Or.inr ?_⟩⟩
  all_goals norm_num [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r]

/-- The placement fixes the three stationary vertices and sends the moving corners to the specified
pose. -/
theorem corners (P : Pose) :
    place P V = v ∧ place P M₁ = M ∧ place P O = C ∧
    place P F₁ = P.left ∧ place P F₂ = P.right ∧ place P M₂ = P.tip := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r⟩ := coords
  obtain ⟨u,w,z,_⟩ := initial
  norm_num [place,plus,a,b,c,max_eq_left d,max_eq_left e,max_eq_left f,g,max_eq_left h,
    max_eq_left i,j,k,l,max_eq_left m,max_eq_left n,max_eq_left o,p,q,r,u,w,z]

end
end Synergetics.Origami.Net.Motion
