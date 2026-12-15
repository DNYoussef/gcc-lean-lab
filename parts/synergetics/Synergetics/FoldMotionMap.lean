import Synergetics.FoldMotionSafe

/-!
# A single continuous map from the entire sheet into three-space

The positive part of each crease equation vanishes on one side of the
crease. Combining three such functions with the three corner displacements
gives a single formula for the motion, including on every hinge.
-/
set_option autoImplicit false
namespace Synergetics.Origami.Net.Motion
noncomputable section

abbrev Line := ℝ × ℝ × ℝ

def eval (l : Line) (p : XY) : ℝ := l.1*p.1 + l.2.1*p.2 + l.2.2
def plus (l : Line) (p : XY) : ℝ := max 0 (eval l p)

def upper : Line := (0,√2/2,0)
def diagonal : Line := (√6/6,-√3/3,-1)
def lower : Line := (-√6/6,-√3/3,-1)

def place (P : Pose) (p : XY) : Point :=
  embed p + plus upper p • (P.left - embed F₁) +
    ((3/2)*(plus diagonal p - plus lower p)) • (P.right - embed F₂) +
    plus lower p • (P.tip - embed M₂)

/-- One formula for every point of the sheet, extended to all times. -/
def fold (t : ℝ) (p : XY) : Point := place (motion t) p

theorem fold_zero (p : XY) : fold 0 p = embed p := by
  obtain ⟨_,_,_,e₁,e₂,e₃⟩ := initial
  simp [fold,place,e₁,e₂,e₃]

theorem continuous_fold : Continuous (fun z : ℝ × XY => fold z.1 z.2) := by
  have ge : Continuous embed := by
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num [embed,Matrix.cons_val_two] <;> fun_prop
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

/-- Each of the three affine functions has constant weak sign on
the given triangle. -/
def SameSide (l : Line) (a b c : XY) : Prop :=
  (eval l a ≤ 0 ∧ eval l b ≤ 0 ∧ eval l c ≤ 0) ∨
  (0 ≤ eval l a ∧ 0 ≤ eval l b ∧ 0 ≤ eval l c)

def Cell (a b c : XY) : Prop :=
  SameSide upper a b c ∧ SameSide diagonal a b c ∧ SameSide lower a b c

theorem plus_blend {l : Line} {a b c : XY} (h : SameSide l a b c)
    {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hk : u+s ≤ 1) :
    plus l (blend a b c u s) = blend (plus l a) (plus l b) (plus l c) u s := by
  have he : eval l (blend a b c u s) =
      (1-u-s) * eval l a + u * eval l b + s * eval l c := by
    simp only [eval,blend,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h₀ : 0 ≤ 1-u-s := by linarith
  unfold plus
  rw [he]
  rcases h with ⟨x,y,z⟩|⟨x,y,z⟩
  · have e := add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₀ x)
      (mul_nonpos_of_nonneg_of_nonpos hu y)) (mul_nonpos_of_nonneg_of_nonpos hs z)
    rw [max_eq_left e,max_eq_left x,max_eq_left y,max_eq_left z]
    simp [blend]
  · have e := add_nonneg (add_nonneg (mul_nonneg h₀ x) (mul_nonneg hu y)) (mul_nonneg hs z)
    rw [max_eq_right e,max_eq_right x,max_eq_right y,max_eq_right z]
    simp only [blend,smul_eq_mul]
    ring

theorem embed_blend (a b c : XY) (u s : ℝ) :
    embed (blend a b c u s) = blend (embed a) (embed b) (embed c) u s := by
  ext i
  fin_cases i <;> norm_num [embed,blend,Matrix.cons_val_two] <;> ring

set_option maxHeartbeats 600000 in
theorem place_blend (P : Pose) {a b c : XY} (h : Cell a b c)
    {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hk : u+s ≤ 1) :
    place P (blend a b c u s) = blend (place P a) (place P b) (place P c) u s := by
  unfold place
  rw [embed_blend,plus_blend h.1 hu hs hk,plus_blend h.2.1 hu hs hk,
    plus_blend h.2.2 hu hs hk]
  unfold blend
  simp only [smul_eq_mul]
  module

private theorem coords :
    eval upper V = 0 ∧ eval upper F₁ = 1 ∧ eval upper M₁ = 0 ∧
    eval upper O ≤ 0 ∧ eval upper F₂ ≤ 0 ∧ eval upper M₂ ≤ 0 ∧
    eval diagonal V = 0 ∧ eval diagonal F₁ ≤ 0 ∧ eval diagonal M₁ ≤ 0 ∧
    eval diagonal O = 0 ∧ eval diagonal F₂ = 2/3 ∧ eval diagonal M₂ = 1 ∧
    eval lower V ≤ 0 ∧ eval lower F₁ ≤ 0 ∧ eval lower M₁ ≤ 0 ∧
    eval lower O = 0 ∧ eval lower F₂ = 0 ∧ eval lower M₂ = 1 := by
  have x := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have y := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have z := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have a := mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg 2)
  norm_num [eval,upper,diagonal,lower,V,F₁,M₁,O,F₂,M₂]
  all_goals repeat' first | apply And.intro | linarith only [x,y,z,a]

theorem cells : Cell V F₁ M₁ ∧ Cell V M₁ O ∧ Cell O F₂ V ∧ Cell O M₂ F₂ := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r⟩ := coords
  refine ⟨⟨Or.inr ?_,Or.inl ?_,Or.inl ?_⟩,⟨Or.inl ?_,Or.inl ?_,Or.inl ?_⟩,
    ⟨Or.inl ?_,Or.inr ?_,Or.inl ?_⟩,⟨Or.inl ?_,Or.inr ?_,Or.inr ?_⟩⟩
  all_goals norm_num [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r]

theorem corners (P : Pose) :
    place P V = v ∧ place P M₁ = M ∧ place P O = C ∧
    place P F₁ = P.left ∧ place P F₂ = P.right ∧ place P M₂ = P.tip := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r⟩ := coords
  obtain ⟨u,w,z,_⟩ := initial
  norm_num [place,plus,a,b,c,max_eq_left d,max_eq_left e,max_eq_left f,g,max_eq_left h,
    max_eq_left i,j,k,l,max_eq_left m,max_eq_left n,max_eq_left o,p,q,r,u,w,z]

end
end Synergetics.Origami.Net.Motion
