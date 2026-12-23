import CrossMath.FrameMotion

/-!
# Equal shell polynomials, unequal first-order mechanics

Identify two members of the coordinate family with the FCC shell and
the regular icosahedron from the volume proof. The integer checks below
establish the precise edge list used at each endpoint.

The first FCC shell is the cuboctahedron in equation (3.1) of [FlatleyTheil2014]. Here
`all_contacts` tests all increasing pairs of indices. The 24 contacts give an equality case in
[FlatleyEtAl2013]. Each of the six braces crosses a square face and is longer than a contact.
Figure 2 in [TrombachSchwerdtfeger2018] shows the same graph relation. Removing a matching of
six edges from the icosahedral graph leaves the FCC outer graph. Their rigid cluster includes a
central sphere. Here `ve_flex` concerns the twelve outer vertices alone.

For the regular icosahedron, `all_edges` matches all thirty bars with the face list. Compare the
coordinate and incidence tables of [Gray2007]. The model fixes the edge length using the
reference tetrahedron. The thirty bars describe edges at this scale. They cannot be interpreted
as thirty contacts among the outer spheres when thirteen congruent spheres form a cluster
with all twelve outer spheres touching the center sphere.

The two rescalings link these lists to one family of frames. Compare Example 2.16 of
[Izmestiev2017] and the convex case in [IzmestievSchlenker2007]. First-order rigidity and the
count of internal motions use the rank criteria of [Whiteley2004] and the subtraction in
[PellegrinoCalladine1986]. In `distinction` the common shell counts of [FullerShells1997]
coexist with different volumes and different choices of bars.

References
[FlatleyTheil2014] L. Flatley and F. Theil, Face-centered cubic crystallization of atomistic
configurations, preprint v1, 2014, arXiv:1407.0692.
[FlatleyEtAl2013] L. Flatley, A. Tarasov, M. Taylor and F. Theil, Packing twelve spherical caps
to maximize tangencies, Journal of Computational and Applied Mathematics 254, 220-225, 2013,
doi:10.1016/j.cam.2013.03.036.
[Gray2007] R. W. Gray, Icosahedron, Encyclopedia Polyhedra, 2007.
[Izmestiev2017] I. Izmestiev, Statics and kinematics of frameworks in Euclidean and
non-Euclidean geometry, preprint, 2017, arXiv:1707.02172.
[IzmestievSchlenker2007] I. Izmestiev and J.-M. Schlenker, On the infinitesimal rigidity of
polyhedra with vertices in convex position, preprint v1, 2007, arXiv:0711.1981.
[Whiteley2004] W. Whiteley, Rigidity and Scene Analysis, Handbook of Discrete and Computational
Geometry, 2nd ed., Ch. 60, CRC Press, 2004, isbn:1584883014.
[PellegrinoCalladine1986] S. Pellegrino and C. R. Calladine, Matrix analysis of statically and
kinematically indeterminate frameworks, International Journal of Solids and Structures 22, 1986,
doi:10.1016/0020-7683(86)90014-4.
[FullerShells1997] R. Buckminster Fuller with E. J. Applewhite, Synergetics, Explorations in the
Geometry of Thinking, Estate electronic edition, 1997.
[TrombachSchwerdtfeger2018] L. Trombach and P. Schwerdtfeger, The Gregory-Newton Problem for
Kissing Sticky Spheres, Physical Review E 98, 033311, 2018, doi:10.1103/PhysRevE.98.033311.
-/
noncomputable section
namespace CrossMath.Struts
open Rigidity Synergetics Synergetics.Lattice Icosa Real

/-- The twelve signed coordinate triples with one zero and two entries of magnitude one. -/
def fccVertex : Fin 12 → Site :=
  ![![0,1,1],![0,1,-1],![0,-1,1],![0,-1,-1],
    ![1,1,0],![1,-1,0],![-1,1,0],![-1,-1,0],
    ![1,0,1],![1,0,-1],![-1,0,1],![-1,0,-1]]

/-- Match each joint to the corresponding signed vertex label of the icosahedron. -/
def icoLabel : Fin 12 → Vertex :=
  ![.a true true,.a true false,.a false true,.a false false,
    .b true true,.b true false,.b false true,.b false false,
    .c true true,.c true false,.c false true,.c false false]

/-- Embed the ordered FCC sites into real three-space. -/
def vectorEq : Sites 12 3 := embed ∘ fccVertex
/-- Locate the same twelve joint indices on the scaled regular icosahedron. -/
def regular : Sites 12 3 := vertex ∘ icoLabel

/-- These twelve distinct integer sites exhaust the first lattice shell. -/
theorem first_shell : Set.range fccVertex = shell 1 := by
  have hn : (shell 1).ncard = 12 := by rw [shell_count (by decide : 0 < 1)]; norm_num
  have hi : Function.Injective fccVertex := by
    have h : ∀ i j, fccVertex i = fccVertex j → i = j := by decide
    exact fun _ _ => h _ _
  have hb : ∀ i, fccVertex i ∈ shell 1 := by
    simp only [shell, Set.mem_setOf_eq, fcc]
    decide
  -- Membership and injectivity suffice because the shell count is already known.
  refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hb) ?_
    (Set.finite_of_ncard_pos (by rw [hn]; decide))
  rw [hn, ← Set.image_univ, Set.ncard_image_of_injective _ hi]
  simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Ordinary squared distance in the raw integer coordinates, before normalizing by the
reference edge. -/
def intSq (a b : Site) : ℤ := (b 0-a 0)^2 + (b 1-a 1)^2 + (b 2-a 2)^2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
/-- Among increasing pairs, unit normalized distance is equivalent to appearing in the list of
24 unbraced bars. -/
theorem all_contacts {i j : Fin 12} (h : i < j) :
    edgeSq (vectorEq i) (vectorEq j) = 1 ↔ ∃ k, unbraced k = (i,j) := by
  -- Check squared distance two in integer coordinates before translating to normalized squared
  -- distance one.
  have e : ∀ a b : Fin 12, a < b →
      (intSq (fccVertex a) (fccVertex b) = 2 ↔ ∃ k, unbraced k = (a,b)) := by decide
  rw [← e i j h, edgeSq, div_eq_iff (by norm_num : (2:ℝ) ≠ 0), one_mul]
  simp only [vectorEq, Function.comp_apply, embed, intSq]
  norm_cast

/-- Every icosahedral label occurs once in this ordering of the joints. -/
theorem all_labels : Function.Bijective icoLabel := by
  have h : (∀ i j, icoLabel i = icoLabel j → i = j) ∧ (∀ v, ∃ i, icoLabel i = v) := by decide
  exact ⟨fun _ _ => h.1 _ _, h.2⟩

/-- Forget orientation and replace the endpoints of a bar by their icosahedral labels. -/
def edge (b : Fin 30) : Finset Vertex := {icoLabel (bars b).1,icoLabel (bars b).2}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- The unordered pairs from all thirty bars are exactly the edges of the listed triangular
faces. -/
theorem all_edges : Finset.univ.image edge = Boundary.edges faceFamily := by
  -- Each bar belongs to a triangle. Distinct unordered pairs then account for all thirty
  -- edges.
  have he : ∀ b, ∃ f : Face, edge b ⊆ labels f ∧ (edge b).card = 2 := by decide
  have hi : ∀ b c, edge b = edge c → b = c := by decide
  apply Finset.eq_of_subset_of_card_le
  · intro e ht
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨f,hf⟩ := he b
    exact Finset.mem_biUnion.mpr
      ⟨labels f, Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩,mem_pairs.mpr hf⟩
  · rw [edge_count, Finset.card_image_of_injective _ (show Function.Injective edge from
      fun _ _ => hi _ _), Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 1800000 in
/-- At parameter one, halving all coordinates gives the first FCC shell in its prescribed order. -/
theorem fcc_match : vectorEq = rescale (frame 1) (1/2) 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [vectorEq, fccVertex, embed, rescale, frame, Matrix.cons_val]

set_option maxHeartbeats 1800000 in
/-- Choose the parameter so half the sum of it and one is the golden ratio. The remaining scale
matches the reference edge. -/
theorem ico_match : regular = rescale (frame (2*goldenRatio-1)) (scale/2) 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [regular, icoLabel, vertex, pt, rescale, frame, Matrix.cons_val] <;> ring

/-- The regular icosahedron with all its edge bars has only rigid infinitesimal motions. -/
theorem regular_rigid : SpaceRigid regular bars := by
  -- The scale is nonzero, so the rigidity test can be made on the original member of the
  -- family.
  rw [ico_match,rescale_rigid_iff _ _ (div_pos scale_pos (by norm_num : (0:ℝ)<2)).ne']
  exact rigid (by linarith [one_lt_gold])

/-- The regular framework has thirty independent bar equations and six dimensions of rigid
motions. -/
theorem regular_rank :
    Module.finrank ℝ (LinearMap.range (rigidity regular bars)) = 30 ∧
    Module.finrank ℝ (LinearMap.ker (rigidity regular bars)) = 6 :=
  space_isostatic _ _ regular_rigid rfl

/-- Twenty-four contact bars cannot constrain twelve spatial joints to rigid motions alone. -/
theorem ve_flex : ¬ SpaceRigid vectorEq unbraced := by
  intro h; have := space_bar_count _ _ h; omega

/-- Adding the six specified diagonal bars makes the cuboctahedral frame infinitesimally rigid. -/
theorem ve_braced : SpaceRigid vectorEq bars := by
  rw [fcc_match,rescale_rigid_iff _ _ (by norm_num : (1/2:ℝ) ≠ 0)]
  exact rigid one_pos

/-- The unbraced shell has six independent infinitesimal motions after quotienting out rigid
motions of space. -/
theorem ve_internal :
    Module.finrank ℝ ((LinearMap.ker (rigidity vectorEq unbraced)) ⧸
      (LinearMap.range (spaceMotion vectorEq)).comap
        (LinearMap.ker (rigidity vectorEq unbraced)).subtype) = 6 := by
  -- Rescaling preserves the bar kernel and the rigid-motion subspace separately, hence the
  -- quotient dimension.
  rw [fcc_match, rescale_spaceMotion _ (by norm_num : (1/2:ℝ) ≠ 0),
    rescale_ker _ _ (by norm_num : (1/2:ℝ) ≠ 0)]
  exact internal one_pos

/-- Equal mesh counts at each frequency coexist with unequal volumes. The regular edge frame is
rigid, and the flexible shell becomes rigid with the braces. -/
theorem distinction (k : ℕ) :
    Fintype.card (Shells.Icosa k) = Fintype.card (Shells.VE k) ∧
    relativeVolume Icosa.solid ≠ relativeVolume Solids.ve ∧
    SpaceRigid regular bars ∧ ¬ SpaceRigid vectorEq unbraced ∧ SpaceRigid vectorEq bars :=
  ⟨(Euler.icosa_ve k).1,(Euler.icosa_ve k).2,regular_rigid,ve_flex,ve_braced⟩

/-- All 24 unbraced bars have squared length one in normalized coordinates.
Increasing endpoint order lets us apply the contact test. -/
theorem ve_contacts (k : Fin 24) :
    edgeSq (vectorEq (unbraced k).1) (vectorEq (unbraced k).2) = 1 := by
  have h : ∀ b, (unbraced b).1 < (unbraced b).2 := by decide
  exact (all_contacts (h k)).mpr ⟨k,rfl⟩

/-- One extra diagonal in each of the six planes with one coordinate fixed to ±1. -/
theorem ve_diagonals :
    ∀ j : Fin 3, ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∃ k : Fin 6, let b := bars (Fin.natAdd 24 k)
      fccVertex b.1 j = s ∧ fccVertex b.2 j = s ∧
        intSq (fccVertex b.1) (fccVertex b.2) = 4 := by
  intro j s hs
  rcases hs with rfl | rfl <;> revert j <;> decide

end CrossMath.Struts
