import Synergetics.FoldMotionMap

/-!
# Continuous folding of the A-module net

The theorem `continuous_sheet_fold` concerns one map on the entire sheet,
not separate motions of unrelated triangles. Time is normalized to [0,1].
The panels have zero thickness. Boundaries may meet, including along
hinges and at the final closure, but a relative interior never meets any
other panel, even at its boundary.

In [Fuller1997], Figure 913.01 C, the four triangles form a
chain. Their successive hinges are CD, CE and EF. This makes
the drawing a serpentine unfolding of the tetrahedron. The
existence of a continuous motion back to the solid follows
by reversing a blooming from [DemaineEtAl2011], Section 2,
Theorem 1 in the authors' article.

Here `continuous_sheet_fold` verifies one particular motion.
Its three turns start with CE, then EF, then CD. The formulas
extend to every real time. The squared distances in the
drawing use a scale factor of 24. The final equality for
the hull identifies the solid independently of the equality
for the image of the sheet.

References
[DemaineEtAl2011] E. D. Demaine, M. L. Demaine, V. Hart, J. Iacono, S. Langerman and J.
O'Rourke.
Continuous Blooming of Convex Polyhedra.
Graphs and Combinatorics 27, 363-376, 2011. doi:10.1007/s00373-011-1024-3

[Fuller1997] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Estate of R. Buckminster Fuller, electronic edition, 1997.
-/
set_option autoImplicit false
namespace Synergetics.Origami.Net.Motion
noncomputable section

/-- The map preserves every pair of distances on a given panel up to
the fixed change of units of the original drawing. -/
def IsometricOn (g : XY → Point) (S : Set XY) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, sq p q = 24 * edgeSq (g p) (g q)

/-- Matching three corners and their edge lengths gives the exact panel image and its metric. -/
private theorem realization (P : Pose) {a b c : XY} {x y z : Point}
    (h : Cell a b c) (hx : place P a = x) (hy : place P b = y) (hz : place P c = z)
    (hm : Matches a b c x y z) :
    place P '' tri a b c = panel x y z ∧ IsometricOn (place P) (tri a b c) := by
  have e {u s : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      place P (blend a b c (u*(1-s)) (u*s)) = blend x y z (u*(1-s)) (u*s) := by
    rw [place_blend P h (mul_nonneg hu.1 (sub_nonneg.mpr hs.2)) (mul_nonneg hu.1 hs.1)
      (by linarith only [hu.2]),hx,hy,hz]
  -- Use the same two parameters in both directions of the image equality.
  constructor
  · ext p
    rw [Set.mem_image,panel,face_parameters]
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨u,hu,s,hs,rfl⟩ := (face_parameters _ _ _ _).mp hq
      exact ⟨u,hu,s,hs,(e hu hs).symm⟩
    · rintro ⟨u,hu,s,hs,rfl⟩
      exact ⟨_,(face_parameters a b c _).mpr ⟨u,hu,s,hs,rfl⟩,e hu hs⟩
  -- Parameterize the two source points independently to compare their distance.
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

/-- Each panel's relative interior misses the whole of every other panel. -/
def CollisionFree (g : XY → Point) : Prop :=
  Clear (g '' face₁) (g '' face₂) ∧
  Clear (g '' face₁) (g '' face₃) ∧
  Clear (g '' face₁) (g '' face₄) ∧
  Clear (g '' face₂) (g '' face₃) ∧
  Clear (g '' face₂) (g '' face₄) ∧
  Clear (g '' face₃) (g '' face₄)

/-- Transfer the six separation checks from the moving triangles to the images of the four faces. -/
theorem clear_images (t : ℝ) : CollisionFree (fold t) := by
  obtain ⟨a,b,c,d⟩ := moving_faces t
  rw [CollisionFree,a.1,b.1,c.1,d.1]
  exact collision_free t

/-- At time one the sheet covers exactly the four triangular faces with vertices among v, M, F and C. -/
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
