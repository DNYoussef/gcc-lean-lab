import Synergetics.FoamAreaOptimal

/-!
# Boundary charts and affine honeycombs

The fourteen one-to-one affine parametrizations cover exactly the topological
boundary of the cell. Every nonsingular affine map transports the earlier
BCC dissection of space to a dissection by equal-volume affine images.

The origin satisfies every defining inequality strictly.
At any interior point the ray from the origin can be
extended slightly inside the cell. This gives the forward
direction of `interior_iff`, as in [ChambertLoir2021],
Proposition 1.3.13. Conversely, the strict inequalities define
an open subset of the cell. A boundary point saturates a
coordinate bound or the bound on the sum of absolute coordinates.

For the general coverage of a full-dimensional polytope's
boundary by facets see [ETH2022], Corollary 9.15, p. 136.
Here `unitCell_boundary` identifies the union of the fourteen
specific faces directly.

For a nonsingular linear part, `image_boundary` carries
the fourteen faces through the affine map. For the tiling,
`affine_tiling` starts with `tiling` from KelvinTiling.lean
at scale one. The homeomorphism transports the frontier and
interiors by [MathlibHomeomorph2026], lines 284-294.
Faces may meet along their edges.

References
[ETH2022] ETH Zurich, Geometry C&A, Chapter 9, Convex Polytopes, 2022.

[ChambertLoir2021] Antoine Chambert-Loir.
Topics in Tropical Geometry.
Universite de Paris, lecture notes, 2021.

[MathlibHomeomorph2026] The mathlib community.
Mathlib, Topology/Homeomorph/Defs.lean.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.
-/

set_option autoImplicit false
namespace Synergetics.Kelvin.Area
open MeasureTheory Set Topology Filter
noncomputable section

/-- The two coordinates transverse to the square normal determine both parameters. -/
theorem square_injective (i : Fin 3) (b : Bool) :
    Function.Injective (squareChart i b).param := by
  intro x y h
  have a := congrFun h (i+1)
  have c := congrFun h (i+2)
  rw [(square_param i b x).2.1,(square_param i b y).2.1] at a
  rw [(square_param i b x).2.2,(square_param i b y).2.2] at c
  funext j
  fin_cases j
  · change x 0 = y 0
    linarith
  · change x 1 = y 1
    linarith

/-- Recover both parameters from the first two coordinates by undoing their signs. -/
theorem hex_injective (b c d : Bool) : Function.Injective (hexChart b c d).param := by
  intro x y h
  rw [hex_param,hex_param] at h
  have a := congrArg (fun p : Point => sign b * p 0) h
  have e := congrArg (fun p : Point => sign c * p 1) h
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,sign_mul] at a e
  funext j
  fin_cases j
  · exact a
  · exact e

/-- The weak coordinate and absolute-sum inequalities define closed sets. -/
theorem unitCell_closed : IsClosed unitCell := by
  have he : unitCell = (⋂ i, {x : Point | |x i| ≤ 2}) ∩
      {x : Point | |x 0|+|x 1|+|x 2| ≤ 3} := by
    ext x
    simp [unitCell,Cell]
  rw [he]
  refine (isClosed_iInter (fun i => isClosed_le
    (continuous_apply i).abs continuous_const)).inter ?_
  exact isClosed_le (((continuous_apply 0).abs.add (continuous_apply 1).abs).add
    (continuous_apply 2).abs) continuous_const

/-- A point is interior exactly when every bound is strict. -/
theorem interior_iff {x : Point} : x ∈ interior unitCell ↔
    (∀ i, |x i| < 2) ∧ |x 0|+|x 1|+|x 2| < 3 := by
  constructor
  · intro h
    -- Dilate the point a little while remaining in the cell.
    let y := fun t : ℝ => (1+t) • x
    have cont : Continuous y := (continuous_const.add continuous_id).smul continuous_const
    have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), y t ∈ unitCell := by
      apply mem_nhdsWithin_of_mem_nhds
      apply cont.continuousAt.preimage_mem_nhds
      simpa [y] using mem_interior_iff_mem_nhds.mp h
    have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,hy⟩ := (pos.and ev).exists
    change Cell 1 (y t) at hy
    simp only [Cell,y,Pi.smul_apply,smul_eq_mul,mul_one,abs_mul,
      abs_of_pos (show 0 < 1+t by linarith)] at hy
    have lt {u v : ℝ} (hv : 0 < v) (hu : (1+t)*u ≤ v) : u < v := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+t by linarith)
      nlinarith
    exact ⟨fun i => lt (by norm_num) (hy.1 i),lt (by norm_num) (by linarith [hy.2])⟩
  · intro h
    -- The strict inequalities give an open neighborhood by finite intersection.
    let s := (⋂ i, {p : Point | |p i| < 2}) ∩ {p : Point | |p 0|+|p 1|+|p 2| < 3}
    have hs : IsOpen s := by
      refine (isOpen_iInter_of_finite fun i => isOpen_lt
        (continuous_apply i).abs continuous_const).inter ?_
      exact isOpen_lt (((continuous_apply 0).abs.add (continuous_apply 1).abs).add
        (continuous_apply 2).abs) continuous_const
    refine interior_maximal (show s ⊆ unitCell from ?_) hs ⟨mem_iInter.mpr h.1,h.2⟩
    · rintro y ⟨hy,he⟩
      change Cell 1 y
      rw [Cell,mul_one,mul_one]
      exact ⟨fun i => le_of_lt (mem_iInter.mp hy i),le_of_lt he⟩

/-- Choose a sign that sends a real number to its absolute value. -/
private theorem sign_choice (a : ℝ) : ∃ b, sign b * a = |a| := by
  rcases le_total 0 a with e|e
  · exact ⟨true,by simp [abs_of_nonneg e,sign]⟩
  · exact ⟨false,by simp [abs_of_nonpos e,sign]⟩

/-- The six axial and eight diagonal faces together cover exactly the boundary. -/
theorem unitCell_boundary : frontier unitCell =
    (⋃ i, ⋃ b, squareFace i b) ∪ (⋃ b, ⋃ c, ⋃ d, hexFace b c d) := by
  ext x
  rw [frontier,unitCell_closed.closure_eq,mem_diff,interior_iff,mem_union]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨hx,h⟩
    have hh : Cell 1 x := hx
    simp only [Cell,mul_one] at hh
    -- If all axial bounds are strict, the absolute-sum bound must be tight.
    by_cases a : ∀ i, |x i| < 2
    · have he : |x 0|+|x 1|+|x 2| = 3 := hh.2.eq_or_lt.resolve_right (fun k => h ⟨a,k⟩)
      obtain ⟨b,hb⟩ := sign_choice (x 0)
      obtain ⟨c,hc⟩ := sign_choice (x 1)
      obtain ⟨d,hd⟩ := sign_choice (x 2)
      exact Or.inr ⟨b,c,d,hx,by rw [height,hb,hc,hd,he]⟩
    · push_neg at a
      obtain ⟨i,hi⟩ := a
      obtain ⟨b,hb⟩ := sign_choice (x i)
      refine Or.inl ⟨i,b,hx,?_⟩
      rw [← sign_mul b (x i),hb,le_antisymm (hh.1 i) hi,mul_comm]
  -- Conversely a supporting equality rules out strictness.
  · rintro (⟨i,b,hx,he⟩|⟨b,c,d,hx,he⟩)
    · refine ⟨hx,fun h => ?_⟩
      have a := h.1 i
      rw [he,abs_mul,abs_sign] at a
      norm_num at a
    · refine ⟨hx,fun h => ?_⟩
      unfold height at he
      linarith [h.2,le_abs_sign b (x 0),le_abs_sign c (x 1),le_abs_sign d (x 2)]

/-- A nonzero determinant makes the linear map invertible, and translation preserves that property. -/
def affineHomeo (p : Point) (f : Point →ₗ[ℝ] Point) (hf : LinearMap.det f ≠ 0) :
    Point ≃ₜ Point :=
  (f.equivOfDetNeZero hf).toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft p)

/-- Apply the linear part first and then translate. -/
theorem affineHomeo_apply (p : Point) (f : Point →ₗ[ℝ] Point) (hf : LinearMap.det f ≠ 0)
    (x : Point) : affineHomeo p f hf x = p + f x := rfl

/-- The transformed charts cover exactly the frontier when the determinant is nonzero. -/
theorem image_boundary (p : Point) (f : Point →ₗ[ℝ] Point) (hf : LinearMap.det f ≠ 0) :
    frontier (imageCell p f) =
      (⋃ i, ⋃ b, ((squareChart i b).transform p f).face) ∪
      (⋃ b, ⋃ c, ⋃ d, ((hexChart b c d).transform p f).face) := by
  change frontier (affineHomeo p f hf '' unitCell) = _
  rw [← Homeomorph.image_frontier, unitCell_boundary,image_union]
  simp only [Chart.transformed_face, square_chart_exact, hex_chart_exact,image_iUnion]
  rfl

/-- Apply the same nonsingular affine transformation to the whole tiling. -/
theorem affine_tiling (p : Point) (f : Point →ₗ[ℝ] Point) (hf : LinearMap.det f ≠ 0) :
    Dissection univ (fun a : Index => imageCell (p + f (center 1 a.val)) f) := by
  let e := affineHomeo p f hf
  -- First identify every new tile with the affine image of its original translate.
  have he : (fun a : Index => imageCell (p + f (center 1 a.val)) f) =
      (fun a : Index => e '' tile 1 a) := by
    funext a
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨center 1 a.val + y,?_,?_⟩
      · change Cell 1 _
        rw [add_sub_cancel_left]
        exact hy
      · change e _ = p + f (center 1 a.val) + f y
        rw [show e _ = _ from affineHomeo_apply _ _ _ _, map_add,add_assoc]
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y-center 1 a.val,hy,?_⟩
      change p + f (center 1 a.val) + f (y - center 1 a.val) = _
      rw [show e _ = _ from affineHomeo_apply _ _ _ _,map_sub]
      abel
  rw [he]
  -- Surjectivity gives the cover and injectivity separates the transported interiors.
  have h := tiling (r := 1) (by norm_num)
  constructor
  · rw [← image_iUnion,h.cover,image_univ,e.surjective.range_eq]
  · intro a b hab
    rw [← Homeomorph.image_interior,← Homeomorph.image_interior]
    exact (Set.disjoint_image_iff e.injective).mpr (h.separate a b hab)

end
end Synergetics.Kelvin.Area

