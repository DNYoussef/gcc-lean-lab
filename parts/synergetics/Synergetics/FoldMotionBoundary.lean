import Synergetics.FoldMotionTheorem

/-!
# The terminal image is the topological boundary of the A module

The four affine weights of a point in vMFC are x-y, 2(y-z),
3(1-x-y), and 2(x+y+z-1). Vanishing of one weight selects a face.

In a simplex, a point is on a facet exactly when its
corresponding barycentric coordinate is zero. See
[GallierQuaintance2017], Section 6.1, pp. 107-108.

Here `weights` reconstructs the point from four explicit
affine functions. Positive weights place it in an open
subset of the solid. A supporting plane puts each entire
panel on the frontier. Together these facts identify the
ambient topological boundary, so `a_module_fold` ends
exactly on that boundary. The net is [Fuller1997],
Figure 913.01 C.

References
[GallierQuaintance2017] Jean Gallier and Jocelyn Quaintance.
Notes on Convex Sets, Polytopes, Polyhedra, Combinatorial Topology, Voronoi Diagrams and
Delaunay Triangulations.
University of Pennsylvania, 2017.

[Fuller1997] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Estate of R. Buckminster Fuller, electronic edition, 1997.
-/
set_option autoImplicit false
namespace Synergetics.Origami.Net.Motion
noncomputable section

/-- An affine functional nonpositive at all four corners remains nonpositive on their convex hull. -/
private theorem hull_side (l : Plane) {a b c d : Point}
    (ha : value l a ≤ 0) (hb : value l b ≤ 0)
    (hc : value l c ≤ 0) (hd : value l d ≤ 0) :
    ∀ p ∈ hull a b c d, value l p ≤ 0 := by
  change hull a b c d ⊆ {p | value l p ≤ 0}
  apply convexHull_min
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  intro x hx y hy r s hr hs h
  change value l x ≤ 0 at hx
  change value l y ≤ 0 at hy
  change value l _ ≤ 0
  have e : value l (r • x + s • y) = r * value l x + s * value l y := by
    simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -l.2.2.2*h
  rw [e]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr hx) (mul_nonpos_of_nonneg_of_nonpos hs hy)

/-- Three zero values and a strictly negative fourth put the whole triangular panel on the frontier. -/
private theorem exposed (l : Plane) {a b c d : Point}
    (ha : value l a = 0) (hb : value l b = 0)
    (hc : value l c = 0) (hd : value l d < 0) :
    panel a b c ⊆ frontier (hull a b c d) := by
  intro p hp
  refine ⟨subset_closure (convexHull_mono ?_ hp),?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
    tauto
  intro hi
  -- An interior point must give a strict inequality because the fourth vertex does.
  have hs := support_strict l (interior_subset_intrinsicInterior hi)
    (hull_side l ha.le hb.le hc.le hd.le) ⟨d,subset_convexHull ℝ _ (by simp),hd⟩
  have hn := support_weak (-l) (a := a) (b := b) (c := c)
    (by rw [value_neg,ha,neg_zero]) (by rw [value_neg,hb,neg_zero])
    (by rw [value_neg,hc,neg_zero]) p hp
  rw [value_neg] at hn
  linarith

/-- A convex combination of three vertices belongs to their closed triangle. -/
private theorem panel_of_combo {x y z p : Point} (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c = 1)
    (e : a • x + b • y + c • z = p) : p ∈ panel x y z := by
  apply mem_convexHull_of_exists_fintype ![a,b,c] ![x,y,z]
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · rw [Fin.sum_univ_three]
    exact h
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    exact e

/-- Affine weight of the vertex v. -/
private def av (p : Point) := p 0-p 1
/-- Affine weight of the midpoint M. -/
private def am (p : Point) := 2*(p 1-p 2)
/-- Affine weight of the face center F. -/
private def af (p : Point) := 3*(1-p 0-p 1)
/-- Affine weight of the center C. -/
private def ac (p : Point) := 2*(p 0+p 1+p 2-1)

/-- The four weights sum to one and their weighted average is the original point. -/
private theorem weights (p : Point) :
    av p + am p + af p + ac p = 1 ∧
    av p • v + am p • M + af p • F + ac p • C = p := by
  constructor
  · unfold av am af ac
    ring
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;>
    norm_num [av,am,af,ac,v,M,F,C,Mite.m,Flags.mid,w,Mite.diag,Matrix.cons_val_two] <;> ring_nf
  rfl

/-- All four weights are nonnegative on the tetrahedral hull. -/
private theorem weights_nonneg {p : Point} (hp : p ∈ hull v M F C) :
    0 ≤ av p ∧ 0 ≤ am p ∧ 0 ≤ af p ∧ 0 ≤ ac p := by
  have aux (l : Plane) (ha : value l v ≤ 0) (hb : value l M ≤ 0)
      (hc : value l F ≤ 0) (hd : value l C ≤ 0) := hull_side l ha hb hc hd p hp
  -- Apply the half-space test to the negative of each weight up to a positive scale.
  refine ⟨?_,?_,?_,?_⟩
  · have h : value (-1,1,0,0) p ≤ 0 := by
      apply aux <;> norm_num [value,v,M,F,C,Mite.m,Flags.mid,w,Mite.diag,Matrix.cons_val_two]
    unfold av
    norm_num [value] at h
    linarith
  · have h : value (0,-1,1,0) p ≤ 0 := by
      apply aux <;> norm_num [value,v,M,F,C,Mite.m,Flags.mid,w,Mite.diag,Matrix.cons_val_two]
    unfold am
    norm_num [value] at h
    linarith
  · have h : value (1,1,0,-1) p ≤ 0 := by
      apply aux <;> norm_num [value,v,M,F,C,Mite.m,Flags.mid,w,Mite.diag,Matrix.cons_val_two]
    unfold af
    norm_num [value] at h
    linarith
  · have h : value (-1,-1,-1,1) p ≤ 0 := by
      apply aux <;> norm_num [value,v,M,F,C,Mite.m,Flags.mid,w,Mite.diag,Matrix.cons_val_two]
    unfold ac
    norm_num [value] at h
    linarith

/-- Strictly positive weights place the point in the ambient interior. -/
private theorem weights_pos {p : Point} (hp : 0 < av p ∧ 0 < am p ∧ 0 < af p ∧ 0 < ac p) :
    p ∈ interior (hull v M F C) := by
  let U := {q : Point | 0 < av q ∧ 0 < am q ∧ 0 < af q ∧ 0 < ac q}
  have ho : IsOpen U := by
    have h₁ : Continuous av := by unfold av; fun_prop
    have h₂ : Continuous am := by unfold am; fun_prop
    have h₃ : Continuous af := by unfold af; fun_prop
    have h₄ : Continuous ac := by unfold ac; fun_prop
    exact (isOpen_lt continuous_const h₁).inter ((isOpen_lt continuous_const h₂).inter
      ((isOpen_lt continuous_const h₃).inter (isOpen_lt continuous_const h₄)))
  -- Every point of this open set is reconstructed by a convex combination of the vertices.
  refine interior_maximal (t := U) ?_ ho hp
  rintro q ⟨a,b,c,d⟩
  apply mem_convexHull_of_exists_fintype ![av q,am q,af q,ac q] ![v,M,F,C]
  · intro i
    fin_cases i
    · exact a.le
    · exact b.le
    · exact c.le
    · exact d.le
  · rw [Fin.sum_univ_four]
    exact (weights q).1
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_four]
    exact (weights q).2

/-- Every frontier point lies on at least one of the four closed triangular panels. -/
private theorem boundary_subset :
    frontier (hull v M F C) ⊆ panel v F M ∪ (panel v M C ∪ (panel C F v ∪ panel C M F)) := by
  have hclosed : IsClosed (hull v M F C) :=
    Set.Finite.isClosed_convexHull ((((Set.finite_singleton C).insert F).insert M).insert v)
  rintro p ⟨hp,hn⟩
  rw [hclosed.closure_eq] at hp
  obtain ⟨a,b,c,d⟩ := weights_nonneg hp
  obtain ⟨s,e⟩ := weights p
  -- Test each possible missing vertex. If none is missing, positivity contradicts frontier membership.
  rcases eq_or_lt_of_le d with u|u
  · left
    apply panel_of_combo _ _ _ a c b (by linarith)
    rw [← u,zero_smul,add_zero] at e
    exact (by abel : av p • v + af p • F + am p • M = av p • v + am p • M + af p • F).trans e
  right
  rcases eq_or_lt_of_le c with r|r
  · left
    apply panel_of_combo _ _ _ a b d (by linarith)
    rwa [← r,zero_smul,add_zero] at e
  right
  rcases eq_or_lt_of_le b with k|k
  · left
    apply panel_of_combo _ _ _ d c a (by linarith)
    rw [← k,zero_smul,add_zero] at e
    exact (by abel : ac p • C + af p • F + av p • v = av p • v + af p • F + ac p • C).trans e
  right
  rcases eq_or_lt_of_le a with g|g
  · apply panel_of_combo _ _ _ d b c (by linarith)
    rw [← g,zero_smul,zero_add] at e
    exact (by abel : ac p • C + am p • M + af p • F = am p • M + af p • F + ac p • C).trans e
  exact (hn (weights_pos ⟨g,k,r,u⟩)).elim

/-- The fully folded net covers precisely the ambient topological
boundary of the same A₂ whose relative volume is one twenty-fourth. -/
theorem final_frontier : fold 1 '' sheet = frontier Mite.A₂ := by
  rw [closed_surface,← spatial_module.1]
  refine Set.Subset.antisymm ?_ boundary_subset
  -- Reorder the hull for each panel to put its omitted vertex last in the supporting-plane test.
  apply Set.union_subset
  · have h : hull v M F C = hull v F M C := by
      unfold hull
      congr 1
      ext p
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rw [h]
    apply exposed (-1,-1,-1,1) <;>
      norm_num [value,v,M,F,C,Mite.m,Flags.mid,w,Mite.diag,Matrix.cons_val_two]
  apply Set.union_subset
  · have h : hull v M F C = hull v M C F := by
      unfold hull
      congr 1
      ext p
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rw [h]
    apply exposed (1,1,0,-1) <;>
      norm_num [value,v,M,F,C,Mite.m,Flags.mid,w,Mite.diag,Matrix.cons_val_two]
  apply Set.union_subset
  · have h : hull v M F C = hull C F v M := by
      unfold hull
      congr 1
      ext p
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rw [h]
    apply exposed (0,-1,1,0) <;>
      norm_num [value,v,M,F,C,Mite.m,Flags.mid,w,Mite.diag,Matrix.cons_val_two]
  · have h : hull v M F C = hull C M F v := by
      unfold hull
      congr 1
      ext p
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rw [h]
    apply exposed (-1,1,0,0) <;>
      norm_num [value,v,M,F,C,Mite.m,Flags.mid,w,Mite.diag,Matrix.cons_val_two]

/-- The complete folding certificate for this particular A-module net.
Time runs from 0 to 1. The same map with time reversed unfolds it. -/
theorem a_module_fold :
    Continuous (fun z : ℝ × XY => fold z.1 z.2) ∧
    (∀ p, fold 0 p = embed p) ∧
    (∀ p q, sq p q = 24 * edgeSq (embed p) (embed q)) ∧
    (∀ t, IsometricOn (fold t) face₁ ∧ IsometricOn (fold t) face₂ ∧
      IsometricOn (fold t) face₃ ∧ IsometricOn (fold t) face₄ ∧ CollisionFree (fold t)) ∧
    fold 1 '' sheet = frontier Mite.A₂ ∧ relativeVolume Mite.A₂ = 1/24 :=
  ⟨continuous_fold,fold_zero,embed_metric,continuous_sheet_fold.2.2.1,
    final_frontier,spatial_module.2⟩

end
end Synergetics.Origami.Net.Motion
