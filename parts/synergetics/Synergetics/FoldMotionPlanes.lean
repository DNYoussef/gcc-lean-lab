import Synergetics.FoldMotion
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Certificates for separation of triangular panels in three dimensions

A closed triangle can have empty ambient interior. All statements here
use the interior in its own affine span. A supporting plane with a single
strict vertex on a panel is strict throughout its intrinsic interior.

For two closed triangles, `Clear` requires each interior taken
in its own affine span to miss the entire other triangle. The
boundaries can still touch. See [MathlibInterior2026], lines
61-77, for the underlying definition.

It suffices to exhibit one affine functional with the vertices
on opposite weak sides and one strict vertex on each side.
`support_strict` extends a short distance past a proposed interior
point, away from a strict witness. This argument works for any set
in the given space. The stronger contact condition in
[DemaineORourke2026], p. 9, concerns a whole motion.

References
[MathlibInterior2026] The mathlib community.
Mathlib, Analysis/Convex/Intrinsic.lean.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.

[DemaineORourke2026] Erik D. Demaine and Joseph O'Rourke.
Edge Unfolding and Continuous Blooming of Convex Prismatoids.
Preprint, version 1, 2026. arxiv:2612.32785
-/
set_option autoImplicit false
namespace Synergetics.Origami.Net.Motion
noncomputable section

/-- Three linear coefficients and a constant for an affine test. -/
abbrev Plane := ℝ × ℝ × ℝ × ℝ
/-- Evaluate the affine test at a spatial point. -/
def value (l : Plane) (p : Point) : ℝ :=
  l.1 * p 0 + l.2.1 * p 1 + l.2.2.1 * p 2 + l.2.2.2

/-- Negating all coefficients reverses the sign of the test. -/
theorem value_neg (l : Plane) (p : Point) : value (-l) p = -value l p := by
  simp only [value,Prod.fst_neg,Prod.snd_neg]
  ring

/-- The closed convex hull of the three corners. -/
abbrev panel (a b c : Point) : Set Point := convexHull ℝ {a,b,c}

/-- The relative interior of each panel misses even the boundary of
the other. Boundary-to-boundary contacts are allowed. -/
def Clear (S T : Set Point) : Prop :=
  Disjoint (intrinsicInterior ℝ S) T ∧ Disjoint (intrinsicInterior ℝ T) S

/-- Mutual clearance implies disjoint relative interiors. -/
theorem Clear.interiors {S T : Set Point} (h : Clear S T) :
    Disjoint (intrinsicInterior ℝ S) (intrinsicInterior ℝ T) :=
  h.1.mono_right intrinsicInterior_subset

/-- One strict value and a weak upper bound force strictness throughout the relative interior. -/
theorem support_strict (l : Plane) {S : Set Point} {x : Point}
    (hx : x ∈ intrinsicInterior ℝ S) (hS : ∀ p ∈ S, value l p ≤ 0)
    (ha : ∃ a ∈ S, value l a < 0) : value l x < 0 := by
  obtain ⟨y,hy,rfl⟩ := mem_intrinsicInterior.mp hx
  obtain ⟨a,ha,hs⟩ := ha
  -- Extend the line from the strict witness through the interior point.
  let g : ℝ → affineSpan ℝ S := fun t =>
    ⟨AffineMap.lineMap (↑y : Point) a (-t),
      AffineMap.lineMap_mem (-t) y.property (subset_affineSpan ℝ S ha)⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hz : g 0 = y := by
    apply Subtype.ext
    simp [g]
  have h0 : (0 : ℝ) ∈ g ⁻¹' interior ((↑) ⁻¹' S : Set (affineSpan ℝ S)) := by
    rw [Set.mem_preimage,hz]
    exact hy
  -- A small step stays inside the set by openness in its affine span.
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hg) 0 h0
  have ht : 0 < ε/2 := by linarith
  have hb : ε/2 ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    linarith
  have h := hS ↑(g (ε/2)) (interior_subset (s := ((↑) ⁻¹' S : Set (affineSpan ℝ S))) (hball hb))
  -- Compute the affine value beyond the point and contradict a zero there.
  have eq (t : ℝ) : value l ↑(g t) = (1+t)*value l ↑y - t * value l a := by
    simp only [g,AffineMap.lineMap_apply_module,value,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq] at h
  apply lt_of_not_ge
  intro hn
  have h₁ := mul_nonneg (show 0 ≤ 1+ε/2 by linarith) hn
  have h₂ := mul_neg_of_pos_of_neg ht hs
  linarith

/-- A weak upper bound at all three vertices holds on the entire panel. -/
theorem support_weak (l : Plane) {a b c : Point}
    (ha : value l a ≤ 0) (hb : value l b ≤ 0) (hc : value l c ≤ 0) :
    ∀ p ∈ panel a b c, value l p ≤ 0 := by
  intro p hp
  -- Write each panel point as a convex combination of the three corners.
  obtain ⟨u,⟨hu,hu'⟩,s,⟨hs,hs'⟩,rfl⟩ := (face_parameters _ _ _ _).mp hp
  have e : value l (blend a b c (u*(1-s)) (u*s)) =
      (1-u)*value l a + (u*(1-s))*value l b + (u*s)*value l c := by
    simp only [value,blend,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [e]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu') ha)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu (sub_nonneg.mpr hs')) hb))
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hs) hc)

/-- Strictness on the first panel keeps its interior off the second panel. -/
theorem avoid (l : Plane) {a b c d e f : Point}
    (ha : value l a ≤ 0) (hb : value l b ≤ 0) (hc : value l c ≤ 0)
    (hk : value l a + value l b + value l c < 0)
    (hd : 0 ≤ value l d) (he : 0 ≤ value l e) (hf : 0 ≤ value l f) :
    Disjoint (intrinsicInterior ℝ (panel a b c)) (panel d e f) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  -- The other panel puts the same point on the opposite weak side.
  have pos : value (-l) x ≤ 0 := support_weak (-l)
    (by rw [value_neg]; exact neg_nonpos.mpr hd)
    (by rw [value_neg]; exact neg_nonpos.mpr he)
    (by rw [value_neg]; exact neg_nonpos.mpr hf) _ hy
  rw [value_neg] at pos
  apply (not_lt.mpr (neg_nonpos.mp pos))
  apply support_strict l hx (support_weak l ha hb hc)
  -- Extract a strict witness from the strict sum.
  by_cases u : value l a < 0
  · exact ⟨a,subset_convexHull ℝ _ (by simp),u⟩
  by_cases w : value l b < 0
  · exact ⟨b,subset_convexHull ℝ _ (by simp),w⟩
  exact ⟨c,subset_convexHull ℝ _ (by simp),by linarith⟩

/-- Opposite vertex bounds and strict sums certify clearance in both directions. -/
theorem separate (l : Plane) {a b c d e f : Point}
    (ha : value l a ≤ 0) (hb : value l b ≤ 0) (hc : value l c ≤ 0)
    (hk : value l a + value l b + value l c < 0)
    (hd : 0 ≤ value l d) (he : 0 ≤ value l e) (hf : 0 ≤ value l f)
    (hj : 0 < value l d + value l e + value l f) :
    Clear (panel a b c) (panel d e f) := by
  refine ⟨avoid l ha hb hc hk hd he hf,?_⟩
  apply avoid (-l) <;> simp only [value_neg] <;> linarith

end
end Synergetics.Origami.Net.Motion
