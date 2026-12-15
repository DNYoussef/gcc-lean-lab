import Synergetics.FoldMotionMap

/-!
# Continuous folding of the A-module net

The theorem `continuous_sheet_fold` concerns one map on the entire sheet,
not separate motions of unrelated triangles. Time is normalized to [0,1].
The panels have zero thickness. Boundaries may meet, including along
hinges and at the final closure, but a relative interior never meets any
other panel, even at its boundary.
-/
set_option autoImplicit false
namespace Synergetics.Origami.Net.Motion
noncomputable section

/-- The map preserves every pair of distances on a given panel up to
the fixed change of units of the original drawing. -/
def IsometricOn (g : XY → Point) (S : Set XY) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, sq p q = 24 * edgeSq (g p) (g q)

private theorem realization (P : Pose) {a b c : XY} {x y z : Point}
    (h : Cell a b c) (hx : place P a = x) (hy : place P b = y) (hz : place P c = z)
    (hm : Matches a b c x y z) :
    place P '' tri a b c = panel x y z ∧ IsometricOn (place P) (tri a b c) := by
  have e {u s : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      place P (blend a b c (u*(1-s)) (u*s)) = blend x y z (u*(1-s)) (u*s) := by
    rw [place_blend P h (mul_nonneg hu.1 (sub_nonneg.mpr hs.2)) (mul_nonneg hu.1 hs.1)
      (by linarith only [hu.2]),hx,hy,hz]
  constructor
  · ext p
    rw [Set.mem_image,panel,face_parameters]
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨u,hu,s,hs,rfl⟩ := (face_parameters _ _ _ _).mp hq
      exact ⟨u,hu,s,hs,(e hu hs).symm⟩
    · rintro ⟨u,hu,s,hs,rfl⟩
      exact ⟨_,(face_parameters a b c _).mpr ⟨u,hu,s,hs,rfl⟩,e hu hs⟩
  · intro p hp q hq
    obtain ⟨u,hu,s,hs,rfl⟩ := (face_parameters _ _ _ _).mp hp
    obtain ⟨i,hi,j,hj,rfl⟩ := (face_parameters _ _ _ _).mp hq
    rw [e hu hs,e hi hj]
    exact panel_metric hm _ _ _ _

/-- Exact images including all creases and boundary segments. -/
theorem moving_faces (t : ℝ) :
    (fold t '' face₁ = panel v (motion t).left M ∧ IsometricOn (fold t) face₁) ∧
    (fold t '' face₂ = panel v M C ∧ IsometricOn (fold t) face₂) ∧
    (fold t '' face₃ = panel C (motion t).right v ∧ IsometricOn (fold t) face₃) ∧
    (fold t '' face₄ = panel C (motion t).tip (motion t).right ∧ IsometricOn (fold t) face₄) := by
  obtain ⟨a,b,c,d⟩ := cells
  obtain ⟨e,f,g,i,j,k⟩ := corners (motion t)
  obtain ⟨p,q,r,s⟩ := rigid t
  exact ⟨realization _ a e i f p,realization _ b e f g q,
    realization _ c g j e r,realization _ d g k j s⟩

def CollisionFree (g : XY → Point) : Prop :=
  Clear (g '' face₁) (g '' face₂) ∧
  Clear (g '' face₁) (g '' face₃) ∧
  Clear (g '' face₁) (g '' face₄) ∧
  Clear (g '' face₂) (g '' face₃) ∧
  Clear (g '' face₂) (g '' face₄) ∧
  Clear (g '' face₃) (g '' face₄)

theorem clear_images (t : ℝ) : CollisionFree (fold t) := by
  obtain ⟨a,b,c,d⟩ := moving_faces t
  rw [CollisionFree,a.1,b.1,c.1,d.1]
  exact collision_free t

theorem closed_surface :
    fold 1 '' sheet = panel v F M ∪ (panel v M C ∪ (panel C F v ∪ panel C M F)) := by
  obtain ⟨a,b,c,d⟩ := moving_faces 1
  obtain ⟨l,r,k⟩ := final
  rw [sheet_partition,Set.image_union,Set.image_union,Set.image_union,a.1,b.1,c.1,d.1,l,r,k]

/-- A single jointly continuous folding of the A-module net, with exact
initial and terminal positions and collision avoidance for every time. -/
theorem continuous_sheet_fold :
    Continuous (fun z : ℝ × XY => fold z.1 z.2) ∧
    (∀ p, fold 0 p = embed p) ∧
    (∀ t, IsometricOn (fold t) face₁ ∧ IsometricOn (fold t) face₂ ∧
      IsometricOn (fold t) face₃ ∧ IsometricOn (fold t) face₄ ∧ CollisionFree (fold t)) ∧
    fold 1 '' sheet = panel v F M ∪ (panel v M C ∪ (panel C F v ∪ panel C M F)) ∧
    hull v M F C = Mite.A₂ ∧ relativeVolume Mite.A₂ = 1/24 := by
  refine ⟨continuous_fold,fold_zero,?_,closed_surface,spatial_module⟩
  intro t
  obtain ⟨a,b,c,d⟩ := moving_faces t
  exact ⟨a.2,b.2,c.2,d.2,clear_images t⟩

end
end Synergetics.Origami.Net.Motion
