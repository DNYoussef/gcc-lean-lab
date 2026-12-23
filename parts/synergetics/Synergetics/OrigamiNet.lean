import Synergetics.Origami
import Synergetics.Mite
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Module

/-!
# One triangular development of the A module

Claim ids (ledger/status.tsv): explainer_03-C23, syn1_09-C41. A zigzag of three hinges gives a
triangular net for the A module. This is a metric development of the four
faces. It does not prescribe a collision-free folding trajectory.

Coordinates on the sheet are enlarged by √24 compared with unit-edge
tetrahedral coordinates. Hence the factor 24 on squared distances.

Use Figure 913.01 C of [Fuller1997] as a key to the drawing.
Its vertex C is `V` here and its tetrahedron center E is `O`.
D and B are the two copies of the edge midpoint. A and F
are the two copies of the face center. The three internal
joins in the drawing are CD, CE and EF.

The four closed panels cover the sheet and have pairwise disjoint interiors.
For a matched pair of faces, `metric_correspondence` uses the
same two parameters on each side and controls distances between
any two corresponding points on that panel. This conclusion
concerns the geometry of each face separately.

References
[Fuller1997] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Estate of R. Buckminster Fuller, electronic edition, 1997.
-/

set_option autoImplicit false
namespace Synergetics.Origami.Net
noncomputable section

/-- A closed triangular panel including its edges. -/
def tri (a b c : XY) : Set XY := convexHull ℝ {a,b,c}

/-- For positive t, a point at parameter s between zero and t lies on the
segment from the start to the point at parameter t. -/
private theorem portion (a b : XY) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (h : s ≤ t) :
    a+s • (b-a) ∈ segment ℝ a (a+t • (b-a)) := by
  rw [segment_eq_image']
  refine ⟨s/t,⟨div_nonneg hs ht.le,(div_le_one ht).mpr h⟩,?_⟩
  simp only [add_sub_cancel_left,smul_smul,div_mul_cancel₀ s ht.ne']

/-- Reversing the endpoints replaces the interpolation parameter by its complement. -/
private theorem swap_line (a b : XY) (s : ℝ) : b+(1-s) • (a-b) = a+s • (b-a) := by
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> ring

/-- A strictly intermediate point splits a segment into two closed pieces. -/
private theorem segment_cut (a b c : XY) (t : ℝ) (ht : 0 < t) (hu : t < 1)
    (hc : c = a+t • (b-a)) :
    segment ℝ a b = segment ℝ a c ∪ segment ℝ c b := by
  have h : c ∈ segment ℝ a b := by
    rw [segment_eq_image']
    exact ⟨t,⟨ht.le,hu.le⟩,hc.symm⟩
  refine Set.Subset.antisymm ?_ (Set.union_subset
    ((convex_segment (𝕜 := ℝ) a b).segment_subset (left_mem_segment ..) h)
    ((convex_segment (𝕜 := ℝ) a b).segment_subset h (right_mem_segment ..)))
  intro p hp
  rw [segment_eq_image'] at hp
  obtain ⟨s,⟨hs,hb⟩,rfl⟩ := hp
  -- Choose the subsegment by comparing the point parameter with the cut parameter.
  rcases le_total s t with hst|hst
  · left
    rw [hc]
    exact portion a b ht hs hst
  · right
    change a + s • (b-a) ∈ _
    rw [hc,segment_symm,← swap_line a b t,← swap_line a b s]
    exact portion b a (by linarith) (by linarith) (by linarith)

/-- Joining a vertex to a cut point on the opposite side splits the triangle into two. -/
private theorem tri_cut (v a b c : XY) (t : ℝ) (ht : 0 < t) (hu : t < 1)
    (hc : c = a+t • (b-a)) :
    tri v a b = tri v a c ∪ tri v c b := by
  -- View each triangle as the join of the fixed vertex with its opposite segment.
  have e (x y : XY) : tri v x y = convexJoin ℝ {v} (segment ℝ x y) := by
    rw [tri,convexHull_insert (Set.insert_nonempty _ _),convexHull_pair]
  rw [e,e,e,segment_cut a b c t ht hu hc,convexJoin_union_right]

/-- Test the sign of an affine equation for a line. -/
private def side (d c s : ℝ) (p : XY) : Prop := 0 ≤ s * (p.2 - d * p.1 + c)

/-- A triangle lies in a closed half-plane containing its three vertices. -/
private theorem tri_side {d c s : ℝ} {p q r : XY}
    (hp : side d c s p) (hq : side d c s q) (hr : side d c s r) :
    tri p q r ⊆ {x | side d c s x} := by
  apply convexHull_min
  · intro x hx
    rcases hx with rfl|rfl|hx
    · exact hp
    · exact hq
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hr
  -- Check that convex combinations preserve the signed half-plane inequality.
  intro x hx y hy u v hu hv h
  change side d c s x at hx
  change side d c s y at hy
  change side d c s _
  simp only [side, Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  have e : s * (u*x.2 + v*y.2 - d*(u*x.1+v*y.1) + c) =
      u * (s*(x.2-d*x.1+c)) + v*(s*(y.2-d*y.1+c)) := by
    linear_combination -s*c*h
  rw [e]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

/-- Sets on opposite sides of the same line have disjoint interiors. -/
private theorem separated {s t : Set XY} (d c : ℝ)
    (hs : s ⊆ {p | side d c 1 p}) (ht : t ⊆ {p | side d c (-1) p}) :
    Disjoint (interior s) (interior t) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  -- Move slightly downward inside a ball about the alleged common interior point.
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hn : (p.1,p.2-ε/2) ∈ Metric.ball p ε := by
    simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
    constructor <;> constructor <;> linarith
  have low := hs (interior_subset (hb hn))
  have high := ht (interior_subset hq)
  simp only [Set.mem_setOf_eq,side] at low high
  linarith

/-- V is the tetrahedral vertex. O is the tetrahedral center.
M and F each appear twice, along the cut edges. -/
def V : XY := (√6,0)
/-- The point E in the diagram represents the tetrahedron center. -/
def O : XY := (0,-√3)
/-- The copy of the edge midpoint at the foot of the first join, labeled D. -/
def M₁ : XY := (0,0)
/-- The second copy of the edge midpoint, at corner B. -/
def M₂ : XY := (0,-2*√3)
/-- The copy of the face center at corner A. -/
def F₁ : XY := (0,√2)
/-- The second copy of the face center, labeled F. -/
def F₂ : XY := (√6/3,-4*√3/3)

/-- The entire unfolded triangle before any cuts. -/
def sheet := tri V F₁ M₂
/-- The panel ACD in the source drawing. -/
def face₁ := tri V F₁ M₁
/-- The panel CDE between the first two joins. -/
def face₂ := tri V M₁ O
/-- The panel CEF between the second and third joins. -/
def face₃ := tri O F₂ V
/-- The final panel BEF. -/
def face₄ := tri O M₂ F₂

/-- Split off the panel at A by joining C to D. -/
private theorem cut₁ : sheet = face₁ ∪ tri V M₁ M₂ := by
  have r : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have s : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h : 0 < √2+2*√3 := by linarith
  apply tri_cut V F₁ M₂ M₁ (√2/(√2+2*√3)) (div_pos r h) ((div_lt_one h).mpr (by linarith))
  ext <;> simp [F₁,M₁,M₂]
  field_simp <;> ring

/-- Split off the second panel by joining C to E. -/
private theorem cut₂ : tri V M₁ M₂ = face₂ ∪ tri V O M₂ := by
  apply tri_cut V M₁ M₂ O (1/2) (by norm_num) (by norm_num)
  ext <;> simp [M₁,M₂,O]

/-- Split the remaining triangle along EF. -/
private theorem cut₃ : tri V O M₂ = face₃ ∪ face₄ := by
  -- Change the common vertex for the last cut.
  have e : tri V O M₂ = tri O M₂ V := by
    unfold tri
    congr 1
    ext p
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  rw [e,Set.union_comm]
  apply tri_cut O M₂ V F₂ (1/3) (by norm_num) (by norm_num)
  ext <;> simp [F₂,V,M₂] <;> ring

/-- All four closed faces together cover precisely one triangle. -/
theorem sheet_partition : sheet = face₁ ∪ (face₂ ∪ (face₃ ∪ face₄)) := by
  rw [cut₁,cut₂,cut₃]

/-- All six pairs of panels have disjoint interiors. -/
theorem disjoint_panels :
    Disjoint (interior face₁) (interior face₂) ∧
    Disjoint (interior face₁) (interior face₃) ∧
    Disjoint (interior face₁) (interior face₄) ∧
    Disjoint (interior face₂) (interior face₃) ∧
    Disjoint (interior face₂) (interior face₄) ∧
    Disjoint (interior face₃) (interior face₄) := by
  have r := Real.sqrt_nonneg 2
  have s := Real.sqrt_nonneg 3
  let d := √3 / √6
  have g : d * √6 = √3 := div_mul_cancel₀ _ (Real.sqrt_pos.2 (by norm_num)).ne'
  -- Separate each next face from the rest by the corresponding cut line.
  have p : Disjoint (interior face₁) (interior (tri V M₁ M₂)) := by
    apply separated 0 0 <;> apply tri_side <;>
      simp only [side,V,M₁,M₂,F₁] <;> linarith
  have q : Disjoint (interior face₂) (interior (tri V O M₂)) := by
    apply separated d (√3) <;> apply tri_side <;>
      simp only [side,V,M₁,M₂,O] <;> linarith
  have u : Disjoint (interior face₃) (interior face₄) := by
    apply separated (-d) (√3) <;> apply tri_side <;>
      simp only [side,V,O,M₂,F₂] <;> linarith
  -- Restrict the three separations to obtain all six panel comparisons.
  rw [cut₂,cut₃] at p
  rw [cut₃] at q
  exact ⟨p.mono_right (interior_mono Set.subset_union_left),
    p.mono_right (interior_mono (Set.subset_union_left.trans Set.subset_union_right)),
    p.mono_right (interior_mono (Set.subset_union_right.trans Set.subset_union_right)),
    q.mono_right (interior_mono Set.subset_union_left),
    q.mono_right (interior_mono Set.subset_union_right),u⟩


/-- Spatial vertices of the A chamber from the existing tetravolume proof. -/
def M : Point := Mite.m
/-- The spatial face center common to the two planar copies. -/
def F : Point := Mite.diag (1/3)
/-- The spatial tetrahedron center, shown as E on the sheet. -/
def C : Point := Mite.diag (1/2)

/-- These four spatial vertices form the A chamber of relative volume one twenty-fourth. -/
theorem spatial_module : hull v M F C = Mite.A₂ ∧ relativeVolume Mite.A₂ = 1/24 :=
  ⟨rfl,Mite.volumes.2.2.1⟩

/-- Matching all three squared edge lengths after rescaling. -/
def Matches (a b c : XY) (x y z : Point) : Prop :=
  sq a b = 24*edgeSq x y ∧ sq a c = 24*edgeSq x z ∧ sq b c = 24*edgeSq y z

/-- The three squared lengths of each panel agree with those of its spatial face after scaling. -/
theorem face_matches :
    Matches V F₁ M₁ v F M ∧ Matches V M₁ O v M C ∧
    Matches O F₂ V C F v ∧ Matches O M₂ F₂ C M F := by
  -- Reduce the twelve length checks to the squared values of three radicals.
  have s₂ : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have s₃ : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have s₆ : (√6)^2 = 6 := Real.sq_sqrt (by norm_num)
  norm_num [Matches,sq,V,F₁,M₁,O,F₂,M₂,edgeSq,F,M,C,Mite.m,Mite.diag,Flags.mid,v,w,
    Matrix.cons_val_two]
  all_goals repeat' first | apply And.intro | (linarith only [s₂,s₃,s₆])

/-- Affine coordinates in one triangular face. -/
def blend {E : Type} [AddCommGroup E] [Module ℝ E] (a b c : E) (u s : ℝ) :=
  a + u • (b-a) + s • (c-a)

/-- Squared distance in two affine parameters as a function of the triangle's three squared side
lengths. -/
private def form (u s i j e f g : ℝ) :=
  (u-i)^2 * e + (s-j)^2 * f + (u-i)*(s-j)*(e+f-g)

/-- The planar squared distance expands in the common three-edge expression. -/
private theorem flat_form (a b c : XY) (u s i j : ℝ) :
    sq (blend a b c u s) (blend a b c i j) = form u s i j (sq a b) (sq a c) (sq b c) := by
  simp only [sq,blend,form,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

set_option maxHeartbeats 1200000 in
/-- The scaled spatial distance squared expands in the same expression. -/
private theorem spatial_form (x y z : Point) (u s i j : ℝ) :
    24 * edgeSq (blend x y z u s) (blend x y z i j) =
      form u s i j (24*edgeSq x y) (24*edgeSq x z) (24*edgeSq y z) := by
  simp only [edgeSq,blend,form,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The matching applies to every pair of points on a face. -/
theorem panel_metric {a b c : XY} {x y z : Point} (h : Matches a b c x y z)
    (u s i j : ℝ) :
    sq (blend a b c u s) (blend a b c i j) =
      24 * edgeSq (blend x y z u s) (blend x y z i j) := by
  rw [flat_form,spatial_form,h.1,h.2.1,h.2.2]

/-- Parameterizing first the opposite edge and then the segment to
the apex gives all points of a triangular convex hull. -/
theorem face_parameters {E : Type} [AddCommGroup E] [Module ℝ E] (a b c p : E) :
    p ∈ convexHull ℝ {a,b,c} ↔
      ∃ u ∈ Set.Icc (0:ℝ) 1, ∃ s ∈ Set.Icc (0:ℝ) 1,
        blend a b c (u*(1-s)) (u*s) = p := by
  -- Interpolate along one edge and then toward it from the opposite vertex.
  have e (u s : ℝ) : blend a b c (u*(1-s)) (u*s) =
      a + u • (b + s • (c-b) - a) := by
    unfold blend
    module
  rw [convexHull_insert (Set.insert_nonempty _ _),convexHull_pair,mem_convexJoin]
  constructor
  · rintro ⟨x,hx,y,hy,hp⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [segment_eq_image'] at hy hp
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨u,hu,rfl⟩ := hp
    exact ⟨u,hu,s,hs,e u s⟩
  · rintro ⟨u,hu,s,hs,rfl⟩
    refine ⟨a,rfl,b+s • (c-b),?_,?_⟩
    · rw [segment_eq_image']
      exact ⟨s,hs,rfl⟩
    · rw [segment_eq_image']
      exact ⟨u,hu,(e u s).symm⟩

/-- The same barycentric coefficients on a matched 3D face preserve
every pairwise distance up to the fixed scale. -/
def Corresponds (a b c : XY) (x y z : Point) (p : XY) (q : Point) : Prop :=
  ∃ u ∈ Set.Icc (0:ℝ) 1, ∃ s ∈ Set.Icc (0:ℝ) 1,
    blend a b c (u*(1-s)) (u*s) = p ∧ blend x y z (u*(1-s)) (u*s) = q

/-- Every point of either matched face has a partner and all corresponding pairs respect the scale. -/
theorem metric_correspondence {a b c : XY} {x y z : Point} (h : Matches a b c x y z) :
    (∀ p, p ∈ tri a b c ↔ ∃ q, Corresponds a b c x y z p q) ∧
    (∀ q, q ∈ convexHull ℝ {x,y,z} ↔ ∃ p, Corresponds a b c x y z p q) ∧
    (∀ p q p' q', Corresponds a b c x y z p q → Corresponds a b c x y z p' q' →
      sq p p' = 24 * edgeSq q q') := by
  -- Build partners using the same parameters in each direction.
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [tri,face_parameters]
    constructor
    · rintro ⟨u,hu,s,hs,e⟩
      exact ⟨_,u,hu,s,hs,e,rfl⟩
    · rintro ⟨_,u,hu,s,hs,e,_⟩
      exact ⟨u,hu,s,hs,e⟩
  · intro q
    rw [face_parameters]
    constructor
    · rintro ⟨u,hu,s,hs,e⟩
      exact ⟨_,u,hu,s,hs,rfl,e⟩
    · rintro ⟨_,u,hu,s,hs,_,e⟩
      exact ⟨u,hu,s,hs,e⟩
  -- Apply the metric identity to the two sets of shared parameters.
  · rintro _ _ _ _ ⟨_,_,_,_,rfl,rfl⟩ ⟨_,_,_,_,rfl,rfl⟩
    exact panel_metric h _ _ _ _

end
end Synergetics.Origami.Net

